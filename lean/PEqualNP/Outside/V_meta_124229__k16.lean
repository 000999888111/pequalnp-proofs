import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_124229__k16_aux
def NR:ℕ:=6
def NC:ℕ:=6
def a8:ℕ:=36
def FULL:ℕ:=0xfffffffff
def T:ℕ:=6019683242
def rawInputs:List (ℕ×ℕ) :=
 [(1,0x3f),(2,0xfc0),(3,0x3f000),(4,0xfc0000),(5,0x3f000000),(6,0xfc0000000),
  (7,0x41041041),(8,0x82082082),(9,0x104104104),(10,0x208208208),(11,0x410410410),(12,0x820820820)]
def rawP:List ℕ:=rawInputs.map Prod.snd
def rankP:List ℕ:=[0x3f,0xfc0,0x3f000,0xfc0000,0x3f000000,0xfc0000000,0x41041041,0x82082082,0x104104104,0x208208208,0x410410410,0x820820820]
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
lemma E5 (d:Bool) (a b:ℕ):Al Z0 d a b:=Or.inl rfl
def gkey (ra rb:ℕ) (d:Bool):ℕ :=
 bif Nat.ble ra rb then ra * 32 + rb * 2 + (bif d then 1 else 0)
 else rb * 32 + ra * 2 + (bif d then 1 else 0)
lemma n8 (ra rb:ℕ) (d:Bool):gkey ra rb d=gkey rb ra d:=by
 unfold gkey
 cases h1:Nat.ble ra rb <;> cases h2:Nat.ble rb ra
 · have:rb < ra:=by by_contra hc;rw [Nat.ble_eq_true_of_le (by omega)] at h1;simp at h1
   have:ra < rb:=by by_contra hc;rw [Nat.ble_eq_true_of_le (by omega)] at h2;simp at h2
   omega
 · simp
 · simp
 · have:ra=rb:=le_antisymm (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2)
   subst this;simp
lemma M5 {ra rb ra' rb':ℕ} {d d':Bool} (ha:ra ≤ 15) (hb:rb ≤ 15) (ha':ra' ≤ 15) (hb':rb' ≤ 15) (he:gkey ra rb d=gkey ra' rb' d'):d=d'/\((ra=ra'/\rb=rb')\/(ra=rb'/\rb=ra')):=by
 unfold gkey at he
 cases d <;> cases d' <;> cases h1:Nat.ble ra rb <;> cases h2:Nat.ble ra' rb' <;>
  simp only [h1,h2,Bool.cond_true,Bool.cond_false] at he
 all_goals first
  | (have q1:=Nat.le_of_ble_eq_true h1;have q2:=Nat.le_of_ble_eq_true h2;refine ⟨rfl,Or.inl ⟨by omega,by omega⟩⟩)
  | (have q1:rb < ra:=by by_contra hc;rw [Nat.ble_eq_true_of_le (by omega)] at h1;simp at h1
     have q2:=Nat.le_of_ble_eq_true h2;refine ⟨rfl,Or.inr ⟨by omega,by omega⟩⟩)
  | (have q1:=Nat.le_of_ble_eq_true h1
     have q2:rb' < ra':=by by_contra hc;rw [Nat.ble_eq_true_of_le (by omega)] at h2;simp at h2
     refine ⟨rfl,Or.inr ⟨by omega,by omega⟩⟩)
  | (have q1:rb < ra:=by by_contra hc;rw [Nat.ble_eq_true_of_le (by omega)] at h1;simp at h1
     have q2:rb' < ra':=by by_contra hc;rw [Nat.ble_eq_true_of_le (by omega)] at h2;simp at h2
     refine ⟨rfl,Or.inl ⟨by omega,by omega⟩⟩)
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
lemma Sol.rel {R':ℕ->ℕ} {m tg q:ℕ} {S:Set ℕ} (h:Sol R m tg q S) (hR:∀ d a b,Al R d a b->Al R' d a b):Sol R' m tg q S:=by
 induction h with
 | done h=>exact .done h
 | bi h1 h2 ha _ ih=>exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m tg q:ℕ} {S:Set ℕ} (h:Sol R m tg q S):Sol Z0 m tg q S :=
 h.rel fun d a b _=>E5 d a b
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
lemma LiveL.ofZ0 {R:ℕ->ℕ} {m tg k:ℕ} {S:Finset ℕ} (h:Live Z0 m tg k S):LiveL R 0 m tg k S:=by
 induction h with
 | stop=>exact .stop
 | bi hab _ _ ih=>exact .bi hab (Or.inr (Or.inr (Nat.zero_le _))) ih
lemma LiveL.ofR {R:ℕ->ℕ} {lb m tg k:ℕ} {S:Finset ℕ} (h:Live R m tg k S):LiveL R lb m tg k S:=by
 induction h with
 | stop=>exact .stop
 | bi hab hal _ ih=>exact .bi hab (hal.imp id Or.inl) ih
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
    refine ⟨k + 1,by omega,insert a (insert b (S1.erase (op d a b))),?_,.bi hab hal (by rwa [Finset.insert_erase hg])⟩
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
 exact ⟨hab.symm,U,Finset.insert_comm _ _ _,by rw [o0],hal.symm⟩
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
   · exact Or.inl rfl
   · exact Or.inr (Or.inl h')
 · exact Or.inr (Or.inr hx)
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
 · exact Or.inl h'
lemma Min.size {m tg:ℕ}:∀ {k:ℕ} {S:Finset ℕ},Min R m tg k S->S.card ≤ k + 1:=by
 intro k S ⟨hl,hm⟩
 induction hl with
 | stop=>simp
 | @bi k d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  have ih:=ih (hu.min hl hm).2
  have hf:op d a b∉U:=fun h=>hu.fresh hl hm (k8 _ _ (by simp [h]))
  have h1:=Finset.card_insert_le a (insert b U)
  have h2:=Finset.card_insert_le b U
  rw [Finset.card_insert_of_notMem hf] at ih;omega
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
  simp only [Finset.mem_insert] at ho1S1
  rcases ho1S1 with h | h | h
  · exact absurd h.symm hc
  · exact absurd h.symm he
  · exact h
 set U:=U2.erase (op d1 a b) with hU
 have hU2:U2=insert (op d1 a b) U:=(Finset.insert_erase ho1U2).symm
 have ho1U:op d1 a b∉U:=Finset.notMem_erase _ _
 have hU1_eq:U1=insert c (insert e U):=by
  have h1:(insert (op d1 a b) U1).erase (op d1 a b)=(insert c (insert e U2)).erase (op d1 a b):=congrArg (·.erase (op d1 a b)) e1
  rw [Finset.erase_insert ho1U1,hU2] at h1
  rw [h1];ext x;simp only [Finset.mem_erase,Finset.mem_insert]
  constructor
  · rintro ⟨hne,rfl | rfl | rfl | hx⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd rfl hne
    · exact Or.inr (Or.inr hx)
  · rintro (rfl | rfl | hx)
    · exact ⟨hc,Or.inl rfl⟩
    · exact ⟨he,Or.inr (Or.inl rfl)⟩
    · exact ⟨fun h=>ho1U (h▸hx),Or.inr (Or.inr (Or.inr hx))⟩
 refine ⟨insert (op d2 c e) (insert a (insert b U)),⟨hce,insert a (insert b U),?_,rfl,hal2⟩,
  ⟨hab,insert (op d2 c e) U,?_,?_,hal1⟩⟩
 · rw [hU1_eq];ext x;simp only [Finset.mem_insert];tauto
 · ext x;simp only [Finset.mem_insert];tauto
 · rw [hU2];ext x;simp only [Finset.mem_insert];tauto
def X9 (R:ℕ->ℕ) (m tg ls k:ℕ) (S:Finset ℕ):Prop :=
 ∀ k0 d a b S1,k=k0 + 1->Bi R d a b S S1->Live R m tg k0 S1->(ls=0\/a=ls\/b=ls\/ls < op d a b)
lemma zb0 (R:ℕ->ℕ) (m tg k:ℕ) (S:Finset ℕ):X9 R m tg 0 k S :=
 fun _ _ _ _ _ _ _ _=>Or.inl rfl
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
     · exact Or.inr (Or.inl hc)
     · by_cases he:e=op d a b
       · exact Or.inr (Or.inr (Or.inl he))
       · subst hk0
         obtain ⟨S1',hb2',hb1'⟩:=T5 hb hb2 hl2 hm.2 hc he
         have hle:op d a b ≤ op d2 c e:=by
          rw [ho0]
          exact Nat.find_min' hEx ⟨k1 + 1,d2,c,e,S1',rfl,hb2',hb1'.live hl2,rfl⟩
         have hne:op d2 c e≠op d a b:=by
          intro heq
          have hmem:op d a b∈S1:=by obtain ⟨_,U,_,rfl,_⟩:=hb;simp
          exact hb2.fresh hl2 (hb.min (hb2.live hl2) hm.2).2 (heq▸k8 _ _ hmem)
         exact Or.inr (Or.inr (Or.inr (by omega)))
    exact .bi hb hpor (ih k0 (by omega) R (op d a b) S1 (hb.min hl1 hm.2) hok1)
  · exact .stop (by omega) hm.1.toZ0
lemma T7 {R:ℕ->ℕ} (hRle:∀ x,R x ≤ 15) (hRinj:∀ x y,R x≠0->R x=R y->x=y) {m tg lb k:ℕ} {S:Finset ℕ} (hl:LiveL R lb m tg k S) (hm:∀ q < k,¬ Sol Z0 m tg q (C m ({x | R x≠0} ∪ (S:Set ℕ)))):Live R m tg k S\/∃ k0 d a b S1,k=k0 + 1/\R a≠0/\R b≠0/\lb ≤ gkey (R a) (R b) d/\Bi Z0 d a b S S1/\LiveL R (gkey (R a) (R b) d + 1) m tg k0 S1:=by
 induction hl with
 | stop=>exact Or.inl .stop
 | @bi k d0 a b U hab hal0 hl ih =>
  set Q:Set ℕ:={x | R x≠0} with hQ
  have hfr:op d0 a b∉C m (Q ∪ ((insert a (insert b U):Finset ℕ):Set ℕ)):=by
   intro hg
   apply hm k (by omega)
   refine hl.toZ0.sol.mono le_rfl fun x hx=>?_
   simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
   rcases hx with rfl | hx
   · exact hg
   · exact Or.inl (Or.inr (by simp [hx]))
  have hfU:op d0 a b∉U:=fun h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR:R (op d0 a b)=0:=by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm':∀ q < k,¬ Sol Z0 m tg q (C m (Q ∪ ((insert (op d0 a b) U:Finset ℕ):Set ℕ))):=by
   intro q hq hs
   refine hm (q + 1) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (E5 _ _ _) (hs.mono le_rfl ?_))
   rintro x ((hx | hx) | hx)
   · exact Or.inr (Or.inl (Or.inl hx))
   · simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
     rcases hx with rfl | hx
     · exact Or.inl rfl
     · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
   · exact Or.inr (Or.inr hx)
  rcases ih hm' with h | ⟨k0,d,x,y,S1,rfl,hx,hy,hlb_xy,⟨hxy,V,e1,rfl,_⟩,hl1⟩
  · by_cases hW:R a≠0/\R b≠0
    · have hlb0:lb ≤ gkey (R a) (R b) d0:=by
       rcases hal0 with h' | h' | h'
       · exact absurd h' hW.1
       · exact absurd h' hW.2
       · exact h'
      refine Or.inr ⟨k,d0,a,b,_,rfl,hW.1,hW.2,hlb0,⟨hab,U,rfl,rfl,E5 _ _ _⟩,LiveL.ofR h⟩
    · have har:Al R d0 a b:=by
       by_contra hc;simp only [Al,not_or] at hc;exact hW hc
      exact Or.inl (.bi hab har h)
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
        simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
        exact this
     refine ⟨k0 + 1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hlb_xy,
      ⟨hxy,insert a (insert b (V.erase o)),?_,?_,E5 _ _ _⟩,?_⟩
     · rw [eU];ext z;simp only [Finset.mem_insert]
       constructor <;> (rintro (h | h | h | h | h) <;> simp only [h,true_or,or_true])
     · ext z;simp only [Finset.mem_insert]
       constructor <;> (rintro (h | h | h | h) <;> simp only [h,true_or,or_true])
     · refine .bi hab hal_next ?_
       have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by
        rw [Finset.insert_comm,← ho,Finset.insert_erase hmV]
       rw [this];exact hl1
    by_cases hW:R a≠0/\R b≠0
    · have hlb0:lb ≤ gkey (R a) (R b) d0:=by
       rcases hal0 with h' | h' | h'
       · exact absurd h' hW.1
       · exact absurd h' hW.2
       · exact h'
      rcases Nat.lt_trichotomy (gkey (R a) (R b) d0) (gkey (R x) (R y) d) with hlt | heq | hgt
      · refine Or.inr ⟨k0 + 1,d0,a,b,_,rfl,hW.1,hW.2,hlb0,⟨hab,U,rfl,rfl,E5 _ _ _⟩,?_⟩
        rw [e1]
        exact .bi hxy (Or.inr (Or.inr (Nat.succ_le_of_lt hlt))) (hl1.rel (by omega))
      · exfalso
        obtain ⟨rfl,⟨e1',e2'⟩ | ⟨e1',e2'⟩⟩:=M5 (hRle a) (hRle b) (hRle x) (hRle y) heq
        · have e1a:a=x:=hRinj a x hW.1 e1'
          have e2b:b=y:=hRinj b y hW.2 e2'
          subst e1a e2b
          refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun z hz=>?_)
          simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hz
          rcases hz with rfl | hz
          · exact Or.inl (Or.inr (by simp))
          · have:z∈insert a (insert b V):=Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
            rw [← e1] at this;exact Or.inl (Or.inr this)
        · have e1a:a=y:=hRinj a y hW.1 e1'
          have e2b:b=x:=hRinj b x hW.2 e2'
          subst e1a e2b
          rw [o0 d0 b a] at hl1
          refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun z hz=>?_)
          simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hz
          rcases hz with rfl | hz
          · exact Or.inl (Or.inr (by simp))
          · have:z∈insert b (insert a V):=Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
            rw [← e1] at this;exact Or.inl (Or.inr this)
      · exact Or.inr (swap_xy (Or.inr (Or.inr (Nat.succ_le_of_lt hgt))))
    · have har:R a=0\/R b=0:=by by_contra hc;push Not at hc;exact hW hc
      exact Or.inr (swap_xy (har.imp id Or.inl))
lemma r7 (d:Bool) (a b n:ℕ):op d a b&&&n=op d (a&&&n) (b&&&n):=by
 apply Nat.eq_of_testBit_eq;intro i
 cases d <;> simp [F7] <;> grind
abbrev Cst (n x:ℕ):Prop:=x&&&n=0\/x&&&n=n
def Im (n:ℕ) (S:Finset ℕ):Set ℕ:=(fun x=>x&&&n) '' (S:Set ℕ)
lemma D5 {n x:ℕ} {S:Finset ℕ} (h:x∈S):x&&&n∈C n (Im n S):=Or.inl ⟨x,by simpa using h,rfl⟩
lemma O4 {n a b:ℕ} (d:Bool) (ha:Cst n a):op d a b&&&n=0\/op d a b&&&n=n\/op d a b&&&n=b&&&n:=by
 rw [r7]
 rcases ha with h | h <;> rw [h] <;> cases d
 · left;simp [op]
 · right;right;simp [op]
 · right;right;apply Nat.eq_of_testBit_eq;intro i;simp [op]
 · right;left;apply Nat.eq_of_testBit_eq;intro i;simp [op]
lemma Z6 {n a b:ℕ} (d:Bool) (ha:Cst n a) (hb:Cst n b):Cst n (op d a b):=by
 rcases O4 (b:=b) d ha with h | h | h
 · exact Or.inl h
 · exact Or.inr h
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
 · exact hQ (Or.inr hx)
lemma Bi.im {tg n a b q:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hs:Sol Z0 n (tg&&&n) q (C n (Im n S'))):Sol Z0 n (tg&&&n) (q + 1) (C n (Im n S)):=by
 obtain ⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (D5 ha) (D5 hb) (E5 _ _ _) (hs.mono le_rfl (N3 hsub ?_ (Set.subset_insert _ _)))
 rw [r7];exact Or.inl rfl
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
  have ca:=Finset.card_insert_le a (U.filter (Cst n))
  have cb:=Finset.card_insert_le b (U.filter (Cst n))
  by_cases hca:Cst n a
  · refine ⟨q,?_,hu.kill (Or.inl hca) hs⟩
    rw [Finset.filter_insert,ite_eq_left hca,Finset.filter_insert]
    by_cases hcb:Cst n b
    · rw [ite_eq_left hcb]
      rw [Finset.filter_insert,ite_eq_left (Z6 d hca hcb),Finset.card_insert_of_notMem (by simp [hf])] at hq
      have:=Finset.card_insert_le a (insert b (U.filter (Cst n)));omega
    · rw [ite_eq_right hcb];omega
  · rw [Finset.filter_insert,ite_eq_right hca,Finset.filter_insert]
    by_cases hcb:Cst n b
    · refine ⟨q,?_,hu.kill (Or.inr hcb) hs⟩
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
 exact ⟨fun h0=>key 0 h0 (Or.inl (by simp)),fun h1=>key m h1 (Or.inr (by simp))⟩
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
  simp only [Finset.mem_insert] at hw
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
lemma Ht.symm {tm fm:ℕ} {S:Finset ℕ} {a b:ℕ} (h:Ht tm fm S a b):Ht tm fm S b a:=by
 obtain ⟨⟨t,f1,f2,tf1,tf2,u1,u2⟩,⟨f,t1,t2,tf3,tf4,u3,u4⟩⟩:=h
 exact ⟨⟨t,f2,f1,tf2,tf1,u2,u1⟩,⟨f,t2,t1,tf4,tf3,u4,u3⟩⟩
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
lemma bi_no_ht {m tg tm fm k a b:ℕ} {d:Bool} {U:Finset ℕ} (htm:∀ t,tm.testBit t=true->tg.testBit t=true) (hfm:∀ f,fm.testBit f=true->tg.testBit f=false) (hab:a≠b) (ha:a∉U) (hl:Live R m tg k (insert (op d a b) U)) (hh:Ht tm fm (insert a (insert b U)) a b):False:=by
 cases d
 · obtain ⟨_,f,t1,t2,tf1,tf2,u1,u2⟩:=hh
   obtain ⟨w,hw,hs⟩:=hl.cov (htm t1 tf1.1) (hfm f tf1.2)
   simp only [Finset.mem_insert] at hw
   rcases hw with rfl | hw
   · have hnb:¬ l9 b t1 f:=u1.2 b (by simp) hab.symm
     have hbf:b.testBit f=false:=u2.1.2
     have hbt:b.testBit t1=false:=by
      cases h:b.testBit t1
      · rfl
      · exact absurd ⟨h,hbf⟩ hnb
     have:=hs.1;simp [op,hbt] at this
   · exact u1.2 w (by simp [hw]) (fun e=>ha (e▸hw)) hs
 · obtain ⟨⟨t,f1,f2,tf1,tf2,u1,u2⟩,_⟩:=hh
   obtain ⟨w,hw,hs⟩:=hl.cov (htm t tf1.1) (hfm f1 tf1.2)
   simp only [Finset.mem_insert] at hw
   rcases hw with rfl | hw
   · have hnb:¬ l9 b t f1:=u1.2 b (by simp) hab.symm
     have hbt:b.testBit t=true:=u2.1.1
     have hbf:b.testBit f1=true:=by
      cases h:b.testBit f1
      · exact absurd ⟨hbt,h⟩ hnb
      · rfl
     have:=hs.2;simp [op,hbf] at this
   · exact u1.2 w (by simp [hw]) (fun e=>ha (e▸hw)) hs
def Dom (tm fm u o:ℕ):Prop :=
 (∀ t,tm.testBit t=true->o.testBit t=true->u.testBit t=true) /\
 (∀ f,fm.testBit f=true->o.testBit f=false->u.testBit f=false)
lemma Dom.refl (tm fm x:ℕ):Dom tm fm x x:=⟨fun _ _ h=>h,fun _ _ h=>h⟩
lemma Dom.op {tm fm a a' b b':ℕ} (d:Bool) (ha:Dom tm fm a' a) (hb:Dom tm fm b' b):Dom tm fm (op d a' b') (op d a b):=by
 constructor
 · intro t ht h
   rw [F7] at h ⊢
   cases d
   · simp only [Bool.cond_false,Bool.and_eq_true] at h ⊢
     exact ⟨ha.1 t ht h.1,hb.1 t ht h.2⟩
   · simp only [Bool.cond_true,Bool.or_eq_true] at h ⊢
     exact h.imp (ha.1 t ht) (hb.1 t ht)
 · intro f hf h
   rw [F7] at h ⊢
   cases d
   · simp only [Bool.cond_false,Bool.and_eq_false_iff] at h ⊢
     exact h.imp (ha.2 f hf) (hb.2 f hf)
   · simp only [Bool.cond_true,Bool.or_eq_false_iff] at h ⊢
     exact ⟨ha.2 f hf h.1,hb.2 f hf h.2⟩
lemma T8 {mz tm fm y:ℕ} (htm:tm=T&&&mz) (hfm:fm=mz^^^tm) (hy:y&&&mz=y) (hd:Dom tm fm y tm):y=tm:=by
 apply Nat.eq_of_testBit_eq;intro i
 have hymz:y.testBit i=true->mz.testBit i=true:=fun h=>by
  rw [← hy,Nat.testBit_and,Bool.and_eq_true] at h;exact h.2
 have htm_mz:tm.testBit i=true->mz.testBit i=true:=fun h=>by
  rw [htm,Nat.testBit_and,Bool.and_eq_true] at h;exact h.2
 cases ht:tm.testBit i with
 | true=>exact hd.1 i ht ht
 | false =>
  cases hmz:mz.testBit i with
  | false =>
   cases hyi:y.testBit i with
   | false=>rfl
   | true=>exact absurd (hymz hyi) (by simp [hmz])
  | true =>
   have hf:fm.testBit i=true:=by rw [hfm,Nat.testBit_xor,hmz,ht];rfl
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
   rw [Finset.mem_insert] at hsub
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
 · rw [ite_eq_left h0];exact Or.inl ⟨h0,rfl⟩
 · rw [ite_eq_right h0];exact Or.inr ⟨by omega,rfl⟩
lemma KS.promote {tm fm:ℕ} {D:Finset ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (h:KS tm fm D j f env c Pi) (x:ℕ) (hxD:x∈D):KS tm fm D (j + 1) f (fun y t i=>(y=x/\l9 x t i)\/(y≠x/\env y t i)) (k5 c x) (fun n t i=>(n=1/\l9 x t i)\/(2 ≤ n/\Pi (n - 1) t i)):=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro t i htf
   obtain ⟨h1,h2⟩:=h.own t i htf
   refine ⟨h1,?_⟩
   by_cases hx:f t i=x
   · exact Or.inl ⟨hx,hx▸h.envP _ h1 t i h2⟩
   · exact Or.inr ⟨hx,h2⟩
 · intro y hy t i t' i' h1 h2
   rcases h1 with ⟨hx,h1⟩ | ⟨hx,h1⟩ <;> rcases h2 with ⟨hx',h2⟩ | ⟨hx',h2⟩
   · exact Or.inl ⟨hx,F1 x t i t' i' h1 h2⟩
   · exact absurd hx hx'
   · exact absurd hx' hx
   · exact Or.inr ⟨hx,h.envR y hy t i t' i' h1 h2⟩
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
   · rw [hx,e9];exact Or.inl ⟨rfl,h1⟩
   · rcases d5 c x y hx with ⟨_,h3⟩ | ⟨h4,h3⟩
     · omega
     · rw [h3];refine Or.inr ⟨by omega,?_⟩;rw [Nat.add_sub_cancel];exact h.s2 y hy h4 t i h1
 · intro n t i t' i' h1 h2
   rcases h1 with ⟨hn,h1⟩ | ⟨hn,h1⟩ <;> rcases h2 with ⟨hn',h2⟩ | ⟨hn',h2⟩
   · exact Or.inl ⟨hn,F1 x t i t' i' h1 h2⟩
   · omega
   · omega
   · exact Or.inr ⟨hn,h.piR _ t i t' i' h1 h2⟩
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
 ⟨fun _ _ h=>Or.inl ⟨rfl,h⟩,by rw [e9],fun h=>by rw [e9];exact h⟩
lemma F3 (env:ℕ->ℕ->ℕ->Prop) (c:ℕ->ℕ) (w x y:ℕ) (hyx:y≠x) (hwx:w≠x) (h:D4 env c w y):D4 (fun y t i=>(y=x/\l9 x t i)\/(y≠x/\env y t i)) (k5 c x) w y:=by
 obtain ⟨h1,h2,h3⟩:=h
 refine ⟨fun t i hp=>Or.inr ⟨hyx,h1 t i hp⟩,?_,?_⟩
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
       · exact Or.inl ⟨hvD,(hkv hvD).1 t i (hcv t i hpw hcc)⟩
       · exact Or.inr ⟨hvD,h2,Or.inr ⟨trivial,trivial⟩⟩
     · simp only [Bool.cond_true]
       refine ⟨hu,?_⟩
       by_cases huD:u∈D'
       · exact Or.inl ⟨huD,(hku huD).1 t i (hcu t i hpw hcc)⟩
       · exact Or.inr ⟨huD,h2,Or.inl ⟨trivial,trivial⟩⟩
   · rw [ite_eq_right hfw]
     exact ⟨hD' _ h1 hfw,Or.inl ⟨h1,h2⟩⟩
 · intro x _ t i t' i' h1 h2
   rcases h1 with ⟨hx,h1⟩ | ⟨hx,h1,h1c⟩ <;> rcases h2 with ⟨hx',h2⟩ | ⟨hx',h2,h2c⟩
   · exact Or.inl ⟨hx,h.envR x hx t i t' i' h1 h2⟩
   · exact absurd hx hx'
   · exact absurd hx' hx
   · refine Or.inr ⟨hx,h.envR w hw t i t' i' h1 h2,?_⟩
     rcases h1c with ⟨hxu,hc1⟩ | ⟨hxv,hc1⟩ <;> rcases h2c with ⟨hxu',hc2⟩ | ⟨hxv',hc2⟩
     · exact Or.inl ⟨hxu,hcr true t i t' i' hc1 hc2⟩
     · exact absurd (hxu.symm.trans hxv') huv
     · exact absurd (hxu'.symm.trans hxv) huv
     · exact Or.inr ⟨hxv,hcr false t i t' i' hc1 hc2⟩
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
  rw [Finset.card_insert_of_notMem hwU] at hj
  set ka:=decide (a∈U)
  set kb:=decide (b∈U)
  have hua:a∈insert (op d a b) U ↔ ka=true:=by
   simp only [Finset.mem_insert,hwa,false_or,ka,decide_eq_true_eq]
  have hvb:b∈insert (op d a b) U ↔ kb=true:=by
   simp only [Finset.mem_insert,hwb,false_or,kb,decide_eq_true_eq]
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
       simp only [op,l9,Bool.cond_false,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_false_iff] at hsep
       exact ⟨hsep.1.1,by cases h:a.testBit i <;> simp_all⟩
     · intro t i hsep hcc
       simp only [op,l9,Bool.cond_false,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_false_iff] at hsep
       have ha1:a.testBit i=true:=by cases h:a.testBit i <;> simp_all
       exact ⟨hsep.1.2,hsep.2.resolve_left (by simp [ha1])⟩
   · refine hK2.step a b (op true a b) (by simp) (by simp) hab hwS (Finset.mem_insert_self _ _) hD'
      (fun t _=>a.testBit t) ?_ ?_ (fun _ _ _ _ _ h1 _=>h1) hpu hpv
     · intro t i hsep hcc
       simp only [op,l9,Bool.cond_true,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_false_iff] at hsep
       exact ⟨hcc,hsep.2.1⟩
     · intro t i hsep hcc
       simp only [op,l9,Bool.cond_true,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_false_iff] at hsep
       exact ⟨hsep.1.resolve_left (by simp [hcc]),hsep.2.2⟩
  obtain ⟨f2,env3,c3,hK3⟩:=hfin
  refine ⟨j2,f2,env3,c3,Pi2,hK3,?_⟩
  by_cases haU:a∈U <;> by_cases hbU:b∈U
  · have hka:ka=true:=by simp [ka,haU]
    have hkb:kb=true:=by simp [kb,hbU]
    have eS:insert a (insert b U)=U:=by rw [Finset.insert_eq_of_mem hbU,Finset.insert_eq_of_mem haU]
    rw [eS];rw [hka,hkb] at hj2;simp at hj2;omega
  · have hka:ka=true:=by simp [ka,haU]
    have hkb:kb=false:=by simp [kb,hbU]
    have eS:insert a (insert b U)=insert b U:=by rw [Finset.insert_comm,Finset.insert_eq_of_mem haU]
    rw [eS,Finset.card_insert_of_notMem hbU];rw [hka,hkb] at hj2;simp at hj2;omega
  · have hka:ka=false:=by simp [ka,haU]
    have hkb:kb=true:=by simp [kb,hbU]
    have eS:insert a (insert b U)=insert a U:=by rw [Finset.insert_eq_of_mem hbU]
    rw [eS,Finset.card_insert_of_notMem haU];rw [hka,hkb] at hj2;simp at hj2;omega
  · have hka:ka=false:=by simp [ka,haU]
    have hkb:kb=false:=by simp [kb,hbU]
    have ha':a∉insert b U:=by simp [hab,haU]
    rw [Finset.card_insert_of_notMem ha',Finset.card_insert_of_notMem hbU];rw [hka,hkb] at hj2;simp at hj2;omega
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
      simp only [op,l9,Bool.cond_false,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_false_iff] at hsep
      exact ⟨hsep.1.1,by cases h:a.testBit i <;> simp_all⟩)
     (fun t i hsep hcc=>by
      simp only [op,l9,Bool.cond_false,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_false_iff] at hsep
      have ha1:a.testBit i=true:=by cases h:a.testBit i <;> simp_all
      exact ⟨hsep.1.2,hsep.2.resolve_left (by simp [ha1])⟩)
     (fun _ _ _ _ _ _ h2=>h2) hpu hpv
  · exact hK2.step_c a b (op true a b) haS hbS hab hwS hwS' hD'
     (fun t _=>a.testBit t)
     (fun t i hsep hcc=>by
      simp only [op,l9,Bool.cond_true,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_false_iff] at hsep
      exact ⟨hcc,hsep.2.1⟩)
     (fun t i hsep hcc=>by
      simp only [op,l9,Bool.cond_true,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_false_iff] at hsep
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
     · exact Or.inl h1
     · rcases d5 c a x hxa with ⟨_,h2⟩ | ⟨_,h2⟩ <;> omega
   · rw [ite_eq_right hx']
     rcases d5 (k5 c a) b (op d a b) (Ne.symm hwb) with ⟨_,h1⟩ | ⟨_,h1⟩
     · exact Or.inl h1
     · rcases d5 c a (op d a b) (Ne.symm hwa) with ⟨_,h2⟩ | ⟨_,h2⟩ <;> omega
 · have hK2:=hK.promote a ha'
   obtain ⟨f3,env3,hK3⟩:=hstep hK2 (fun _=>m0 env c (op d a b) a) (fun h=>absurd h hb')
   refine ⟨j,f,env,c,Pi,j + 1,f3,env3,_,_,hj,hK,by simp [ha',hb'],hK3,
    fun _ _ x _ hxa=>?_,fun _ hbb=>absurd hbb hb'⟩
   by_cases hx':x∈S'
   · rw [ite_eq_left hx']
     rcases d5 c a x hxa with ⟨_,h1⟩ | ⟨_,h1⟩
     · exact Or.inl h1
     · exact Or.inr (by omega)
   · rw [ite_eq_right hx']
     rcases d5 c a (op d a b) (Ne.symm hwa) with ⟨_,h1⟩ | ⟨_,h1⟩
     · exact Or.inl h1
     · exact Or.inr (by omega)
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
 have haU:a∈U:=by rw [e2,Finset.mem_insert] at ha';exact ha'.resolve_left hwa
 have hbU:b∉U:=fun h=>hb' (by rw [e2];simp [h])
 have hS'card:S'.card=S.card:=by
  have eS:S=insert b U:=by rw [e1,Finset.insert_comm,Finset.insert_eq_of_mem haU]
  rw [e2,eS,Finset.card_insert_of_notMem hwU,Finset.card_insert_of_notMem hbU]
 obtain ⟨j,_,_,_,_,j2,f2,env2,c2,Pi2,hj,_,hj2,hK2,hk1,_⟩:=m7 htm hfm hm hb hl
 simp only [ha',hb',decide_true,decide_false,Bool.cond_true,Bool.cond_false] at hj2
 have hj2_1:j2=1:=by omega
 subst hj2_1
 refine ⟨f2,env2,c2,Pi2,hK2,fun h=>Bool.noConfusion h,fun x hx hxa=>?_⟩
 have hne:x≠a:=fun e=>hxa (by simp [e])
 have hle:=hK2.lab x hx
 rcases hk1 ha' hb' x hx hne with h0 | hge
 · exact Or.inl h0
 · omega
lemma z4 {m tg tm fm k0:ℕ} {d:Bool} {a b:ℕ} {S S':Finset ℕ} (htm:∀ t,tm.testBit t=true->tg.testBit t=true) (hfm:∀ i,fm.testBit i=true->tg.testBit i=false) (hm:Min R m tg (k0 + 1) S) (hb:Bi R d a b S S') (hl:Live R m tg k0 S') (hcard:k0 ≤ S.card) (ha':a∈S') (hb':b∉S'):∃ f env c Pi,k7 tm fm S {a} true 2 f env c Pi:=by
 obtain ⟨_,U,e1,e2,_⟩:=id hb
 have hwS:op d a b∉S:=fun h=>hb.fresh hl hm.2 (k8 _ _ (by simpa using h))
 have hwU:op d a b∉U:=fun h=>hwS (by rw [e1];simp [h])
 have hwa:a≠op d a b:=fun e=>hwS (by rw [← e,e1];simp)
 have haU:a∈U:=by rw [e2,Finset.mem_insert] at ha';exact ha'.resolve_left hwa
 have hbU:b∉U:=fun h=>hb' (by rw [e2];simp [h])
 have hS'card:S'.card=S.card:=by
  have eS:S=insert b U:=by rw [e1,Finset.insert_comm,Finset.insert_eq_of_mem haU]
  rw [e2,eS,Finset.card_insert_of_notMem hwU,Finset.card_insert_of_notMem hbU]
 obtain ⟨j,_,_,_,_,j2,f2,env2,c2,Pi2,hj,_,hj2,hK2,hk1,_⟩:=m7 htm hfm hm hb hl
 simp only [ha',hb',decide_true,decide_false,Bool.cond_true,Bool.cond_false] at hj2
 have hj2_le:j2 ≤ 2:=by omega
 have hKS2:KS tm fm S 2 f2 env2 c2 Pi2 :=
  ⟨hK2.own,hK2.envR,hK2.envP,hK2.s1,hK2.s2,hK2.piR,hK2.s3,fun x hx=>le_trans (hK2.lab x hx) hj2_le⟩
 refine ⟨f2,env2,c2,Pi2,hKS2,fun _=>by omega,fun x hx hxa=>?_⟩
 have hne:x≠a:=fun e=>hxa (by simp [e])
 have hle:=hKS2.lab x hx
 rcases hk1 ha' hb' x hx hne with h0 | hge
 · exact Or.inl h0
 · exact Or.inr ⟨rfl,by omega⟩
lemma H5 {m tg tm fm k0:ℕ} {d:Bool} {a b:ℕ} {S S':Finset ℕ} (htm:∀ t,tm.testBit t=true->tg.testBit t=true) (hfm:∀ i,fm.testBit i=true->tg.testBit i=false) (hm:Min R m tg (k0 + 1) S) (hb:Bi R d a b S S') (hl:Live R m tg k0 S') (hcard:S.card=k0) (ha':a∈S') (hb':b∈S'):∃ f env c Pi,k7 tm fm S ({a,b}:Finset ℕ) false 2 f env c Pi:=by
 obtain ⟨_,U,e1,e2,_⟩:=id hb
 have hwS:op d a b∉S:=fun h=>hb.fresh hl hm.2 (k8 _ _ (by simpa using h))
 have hwU:op d a b∉U:=fun h=>hwS (by rw [e1];simp [h])
 have hwa:a≠op d a b:=fun e=>hwS (by rw [← e,e1];simp)
 have hwb:b≠op d a b:=fun e=>hwS (by rw [← e,e1];simp)
 have haU:a∈U:=by rw [e2,Finset.mem_insert] at ha';exact ha'.resolve_left hwa
 have hbU:b∈U:=by rw [e2,Finset.mem_insert] at hb';exact hb'.resolve_left hwb
 have hS'card:S'.card=S.card + 1:=by
  have eS:S=U:=by rw [e1,Finset.insert_eq_of_mem hbU,Finset.insert_eq_of_mem haU]
  rw [e2,eS,Finset.card_insert_of_notMem hwU]
 obtain ⟨j,_,_,_,_,j2,f2,env2,c2,Pi2,hj,_,hj2,hK2,_,hk2⟩:=m7 htm hfm hm hb hl
 simp only [ha',hb',decide_true,Bool.cond_true] at hj2
 have hj2_2:j2=2:=by omega
 subst hj2_2
 refine ⟨f2,env2,c2,Pi2,hK2,fun h=>Bool.noConfusion h,fun x hx hxab=>?_⟩
 have hxa:x≠a:=fun e=>hxab (by simp [e])
 have hxb:x≠b:=fun e=>hxab (by simp [e])
 have hle:=hK2.lab x hx
 rcases hk2 ha' hb' x hx hxa hxb with h0 | hge
 · exact Or.inl h0
 · omega
lemma H4 {m tg tm fm k0:ℕ} {d:Bool} {a b:ℕ} {S S':Finset ℕ} (htm:∀ t,tm.testBit t=true->tg.testBit t=true) (hfm:∀ i,fm.testBit i=true->tg.testBit i=false) (hm:Min R m tg (k0 + 1) S) (hb:Bi R d a b S S') (hl:Live R m tg k0 S') (hcard:k0 ≤ S.card + 1) (ha':a∈S') (hb':b∈S'):∃ f env c Pi,k7 tm fm S ({a,b}:Finset ℕ) true 3 f env c Pi:=by
 obtain ⟨_,U,e1,e2,_⟩:=id hb
 have hwS:op d a b∉S:=fun h=>hb.fresh hl hm.2 (k8 _ _ (by simpa using h))
 have hwU:op d a b∉U:=fun h=>hwS (by rw [e1];simp [h])
 have hwa:a≠op d a b:=fun e=>hwS (by rw [← e,e1];simp)
 have hwb:b≠op d a b:=fun e=>hwS (by rw [← e,e1];simp)
 have haU:a∈U:=by rw [e2,Finset.mem_insert] at ha';exact ha'.resolve_left hwa
 have hbU:b∈U:=by rw [e2,Finset.mem_insert] at hb';exact hb'.resolve_left hwb
 have hS'card:S'.card=S.card + 1:=by
  have eS:S=U:=by rw [e1,Finset.insert_eq_of_mem hbU,Finset.insert_eq_of_mem haU]
  rw [e2,eS,Finset.card_insert_of_notMem hwU]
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
 · exact Or.inl h0
 · exact Or.inr ⟨rfl,by omega⟩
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
    refine .bi hab (Or.inr (Or.inr (hlb _ (by simp)))) (ih fun g hg=>hlb g (by simp [hg]))
  · rw [ite_eq_right hW] at hlb
    have har:R a=0\/R b=0:=by by_contra hc;push Not at hc;exact hW hc
    exact .bi hab (har.imp id Or.inl) (ih hlb)
lemma LiveG.mem_lt {m tg k:ℕ} {S G:Finset ℕ} (hRle:∀ x,R x ≤ 15) (h:LiveG R m tg k S G):∀ g∈G,g < 512:=by
 induction h with
 | stop=>simp
 | @bi k d a b U G' hab hl ih =>
  intro g hg
  by_cases hW:R a≠0/\R b≠0
  · rw [ite_eq_left hW,Finset.mem_insert] at hg
    rcases hg with rfl | hg
    · unfold gkey;have:=hRle a;have:=hRle b;cases d <;> cases Nat.ble (R a) (R b) <;> simp <;> omega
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
   simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
   rcases hx with rfl | hx;exact hg;exact Or.inl (Or.inr (by simp [hx]))
  have hfU:op d0 a b∉U:=fun h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR:R (op d0 a b)=0:=by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm':∀ q < k,¬ Sol Z0 m tg q (C m (Q ∪ ((insert (op d0 a b) U:Finset ℕ):Set ℕ))):=by
   intro q hq hs
   refine hm (q + 1) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (E5 _ _ _) (hs.mono le_rfl ?_))
   rintro x ((hx | hx) | hx)
   · exact Or.inr (Or.inl (Or.inl hx))
   · simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
     rcases hx with rfl | hx;exact Or.inl rfl;exact Or.inr (Or.inl (Or.inr (by simp [hx])))
   · exact Or.inr (Or.inr hx)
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
      simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
      exact this
   refine ⟨insert a (insert b (insert (op d x y) (V.erase o))),
    ⟨hxy,insert a (insert b (V.erase o)),?_,?_,E5 _ _ _⟩,?_⟩
   · rw [eU];ext z;simp only [Finset.mem_insert]
     constructor <;> (rintro (h | h | h | h | h) <;> simp only [h,true_or,or_true])
   · ext z;simp only [Finset.mem_insert]
     constructor <;> (rintro (h | h | h | h) <;> simp only [h,true_or,or_true])
   · refine .bi hab ?_
     have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by
      rw [Finset.insert_comm,← ho,Finset.insert_erase hmV]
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
         · exact Finset.min'_le _ _ (by simp)
         · exact Finset.le_min' _ _ _ fun z hz=>by
            rcases Finset.mem_insert.1 hz with rfl | hz
            · exact le_rfl
            · exact le_trans (le_of_lt hlt) (Finset.min'_le _ _ hz)
        have hnot:g0∉G':=fun hm=>by have:=Finset.min'_le G' g0 hm;omega
        refine ⟨k,d0,a,b,insert (op d0 a b) U,rfl,hW.1,hW.2,hmin.symm,⟨hab,U,rfl,rfl,E5 _ _ _⟩,?_⟩
        rw [hmin,Finset.erase_insert hnot];exact hl
      · exfalso
        obtain ⟨k0,d,x,y,S1,rfl,hx,hy,hgx,⟨hxy,V,e1,rfl,_⟩,hl1⟩:=ih hm' hG'
        obtain ⟨rfl,⟨e1',e2'⟩ | ⟨e1',e2'⟩⟩:=M5 (hRle a) (hRle b) (hRle x) (hRle y) (heq.trans hgx.symm)
        · have e1a:a=x:=hRinj a x hW.1 e1'
          have e2b:b=y:=hRinj b y hW.2 e2'
          subst e1a e2b
          refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun z hz=>?_)
          simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hz
          rcases hz with rfl | hz
          · exact Or.inl (Or.inr (by simp))
          · have:z∈insert a (insert b V):=Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
            rw [← e1] at this;exact Or.inl (Or.inr this)
        · have e1a:a=y:=hRinj a y hW.1 e1'
          have e2b:b=x:=hRinj b x hW.2 e2'
          subst e1a e2b
          rw [o0 d0 b a] at hl1
          refine hm' k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun z hz=>?_)
          simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hz
          rcases hz with rfl | hz
          · exact Or.inl (Or.inr (by simp))
          · have:z∈insert b (insert a V):=Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
            rw [← e1] at this;exact Or.inl (Or.inr this)
      · have hmin:(insert g0 G').min' hG=g':=by
         apply le_antisymm
         · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.min'_mem _ _))
         · exact Finset.le_min' _ _ _ fun z hz=>by
            rcases Finset.mem_insert.1 hz with rfl | hz
            · exact le_of_lt hgt
            · exact Finset.min'_le _ _ hz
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
 apply Nat.eq_of_testBit_eq;intro i
 rw [Nat.testBit_and,e6 hf,e6 hg,e6 (fun j hj=>lt_of_le_of_lt Nat.and_le_left (hf j hj))]
 split_ifs <;> simp
lemma pk_or_bit {n:ℕ} {f g:ℕ->ℕ} (hf:∀ j < n,f j < 16) (hg:∀ j < n,g j < 16):pk n f|||pk n g=pk n (fun j=>f j|||g j):=by
 apply Nat.eq_of_testBit_eq;intro i
 rw [Nat.testBit_or,e6 hf,e6 hg,e6 (fun j hj =>
  Nat.or_lt_two_pow (n:=4) (hf j hj) (hg j hj))]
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
   simp only [Nat.testBit_and] at hb
   have h8:(8:ℕ).testBit 3=true:=by decide
   rw [h8,Bool.and_true] at hb
   have hlt:=hf j hj
   have hdiv:(f j) / 8 % 2=1:=by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hb
    simpa using hb
   omega
 · intro h
   apply Nat.eq_of_testBit_eq;intro i
   rw [e6 (fun k hk=>lt_of_le_of_lt Nat.and_le_left (hf k hk)),
    e6 (fun _ _=>by omega)]
   split_ifs with hi
   · rw [Nat.testBit_and]
     have hge:=h (i / 4) hi
     have hlt:=hf (i / 4) hi
     cases hm:(8:ℕ).testBit (i % 4)
     · simp
     · have h3:i % 4=3:=I9 (Nat.mod_lt _ (by omega)) hm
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
 @Bool.rec (fun _=>ℕ)
  (Nat.add (Nat.add (Nat.mul rb 32) (Nat.mul ra 2)) (@Bool.rec (fun _=>ℕ) 0 1 d))
  (Nat.add (Nat.add (Nat.mul ra 32) (Nat.mul rb 2)) (@Bool.rec (fun _=>ℕ) 0 1 d))
  (Nat.ble ra rb)
def hb (H k:ℕ):Bool:=Nat.beq (Nat.land (Nat.shiftRight H k) 1) 1
def o7 (tb:ℕ) (v:List W) (z1 z2:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 @List.rec _ (fun _=>ℕ->ℕ->Bool) k
  (fun w _ ih z1 z2 =>
   @Bool.rec (fun _=>Bool)
    (st (Nat.lor z2 (Nat.land z1 w.aux)) fun z2' =>
     st (Nat.lor z1 w.aux) fun z1' =>
     ih z1' z2')
    (ih z1 z2)
    (Nat.beq (Nat.land w.tt tb) 0))
  v z1 z2
def i6 (fm:ℕ) (tBits:List ℕ) (v:List W) (acc:List UF) (k:List UF->Bool):Bool :=
 @List.rec _ (fun _=>List UF->Bool) k
  (fun tb _ ih acc =>
   o7 tb v 0 0 fun z1 z2 =>
    @Bool.rec (fun _=>Bool)
     false
     (st (Nat.xor fm z2) fun uf =>
      @Bool.rec (fun _=>Bool)
       (ih (⟨tb,uf⟩::acc))
       (ih acc)
       (Nat.beq uf 0))
     (Nat.beq z1 fm))
  tBits acc
def l6 (tt aux:ℕ) (ufs:List UF) (x y:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 @List.rec _ (fun _=>ℕ->ℕ->Bool) k
  (fun u _ ih x y =>
   @Bool.rec (fun _=>Bool)
    (st (Nat.land u.uf aux) fun uniq =>
     @Bool.rec (fun _=>Bool)
      (st (Nat.lor x u.tb) fun x'=>st (Nat.lor y uniq) fun y'=>ih x' y')
      (ih x y)
      (Nat.beq uniq 0))
    (ih x y)
    (Nat.beq (Nat.land tt u.tb) 0))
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
    (stA (Nat.lor z2 (Nat.land z1 w.aux)) fun z2' =>
     @Bool.rec (fun _=>P2)
      (stA (Nat.lor z1 w.aux) fun z1'=>ih z1' z2')
      ⟨fm,fm⟩
      (Nat.beq z2' fm))
    (ih z1 z2)
    (Nat.beq (Nat.land w.tt tb) 0))
  v
def r5 (fm:ℕ) (tBits:List ℕ) (v:List W):List UF->Option (List UF) :=
 @List.rec _ (fun _=>List UF->Option (List UF)) some
  (fun tb _ ih acc =>
   P2.rec (motive:=fun _=>Option (List UF)) (fun z1 z2 =>
    @Bool.rec (fun _=>Option (List UF))
     none
     (stA (Nat.xor fm z2) fun uf =>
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
    (stA (Nat.land u.uf aux) fun uniq =>
     @Bool.rec (fun _=>P2)
      (stA (Nat.lor x u.tb) fun x'=>stA (Nat.lor y uniq) fun y'=>ih x' y')
      (ih x y)
      (Nat.beq uniq 0))
    (ih x y)
    (Nat.beq (Nat.land tt u.tb) 0))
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
 @Bool.rec (fun _=>Bool)
  (@Bool.rec (fun _=>Bool) true false (Nat.beq (Nat.land a.y b.y) 0))
  false
  (Nat.beq (Nat.land a.x b.x) 0)
def g3 (f:X) (m:List X):Bool :=
 @List.rec _ (fun _=>Bool) false (fun e _ ih=>@Bool.rec (fun _=>Bool) ih true (j8 f e)) m
def S9 (xs:List X):List X->Bool :=
 @List.rec _ (fun _=>List X->Bool) (fun _=>false)
  (fun f _ ih m =>
   @Bool.rec (fun _=>Bool)
    (@Bool.rec (fun _=>Bool) (ih (f::m)) true (g3 f m))
    (ih m)
    (Nat.beq f.x 0))
  xs
def b4 (x y:List X):List X :=
 @List.rec _ (fun _=>List X) y (fun e _ ih=>e::ih) x
def D8 (k:List Cm->Bool) (f:X) (cs:List Cm):List X->List X->List Cm->Bool :=
 @List.rec _ (fun _=>List X->List X->List Cm->Bool) (fun S O R=>k (⟨S,O⟩::R))
  (fun c _ ih S O R=>@Bool.rec (fun _=>Bool)
   (@Bool.rec (fun _=>Bool) (ih S O (c::R)) (ih (b4 c.a S) (b4 c.b O) R) (g3 f c.b))
   (@Bool.rec (fun _=>Bool) (ih (b4 c.b S) (b4 c.a O) R) false (g3 f c.b)) (g3 f c.a)) cs
def X8 (m:List X):Bool :=
 @List.rec _ (fun _=>Bool) false (fun f t ih =>
  @List.rec _ (fun _=>Bool) false (fun _ _ _=>@Bool.rec (fun _=>Bool) ih true (g3 f t)) t) m
def B8 (f:X) (m:List X):(List X->Bool)->Bool :=
 @List.rec _ (fun _=>(List X->Bool)->Bool) (fun k=>k [])
  (fun e _ ih k=>@Bool.rec (fun _=>Bool) (ih k) (ih (fun r=>k (e::r))) (j8 f e)) m
def za6 (m:List X):Bool :=
 @List.rec _ (fun _=>Bool) false (fun f t ih =>
  @List.rec _ (fun _=>Bool) false (fun _ t1 _ =>
   @List.rec _ (fun _=>Bool) false (fun _ _ _=>@Bool.rec (fun _=>Bool) ih true (B8 f t X8)) t1) t) m
def hasK4Inc_unused:Bool:=false
def M7 (f:X) (m:List X):ℕ :=
 @List.rec _ (fun _=>ℕ) 0
  (fun e _ ih=>@Bool.rec (fun _=>ℕ)
   (@Bool.rec (fun _=>ℕ) ih (Nat.succ ih) (j8 f e)) ih (Nat.beq f.w.tt e.w.tt)) m
def b5 (tb:ℕ) (cov:List X):ℕ :=
 @List.rec _ (fun _=>ℕ) 0
  (fun e _ ih=>@Bool.rec (fun _=>ℕ) (Nat.lor e.w.aux ih) ih (Nat.beq (Nat.land e.w.tt tb) 0))
  cov
def e7 (bits:List ℕ) (Xm Ym:ℕ) (cov:List X):Bool :=
 @Bool.rec (fun _=>Bool)
  (@List.rec _ (fun _=>Bool) true
   (fun tb _ ih =>
    @Bool.rec (fun _=>Bool)
     (@Bool.rec (fun _=>Bool) false ih (Nat.beq (Nat.land Ym (b5 tb cov)) Ym))
     ih
     (Nat.beq (Nat.land Xm tb) 0))
   bits)
  true (Nat.beq Xm 0)
def n9 (_mode:Bool) (bits:List ℕ) (Xm Ym:ℕ) (cov:List X):Bool :=
 e7 bits Xm Ym cov
def Q0 (l:List X):ℕ:=@List.rec _ (fun _=>ℕ) 0 (fun e _ ih=>Nat.lor e.x ih) l
def P8 (l:List X):ℕ:=@List.rec _ (fun _=>ℕ) 0 (fun e _ ih=>Nat.lor e.y ih) l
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
     (e7 bits (Nat.lor Xh e.x) (Nat.lor Yh e.y) cov))
    (ih (e::fr) d0 ch)
    (Nat.beq e.x 0))
  freeM [] def0 false
def r9 (ett wx wy:ℕ) (def0:List X) (cand:ℕ):ℕ :=
 @List.rec _ (fun _=>ℕ->ℕ) (fun c=>c)
  (fun u _ ih c =>
   @Bool.rec (fun _=>ℕ)
    (@Bool.rec (fun _=>ℕ)
     (@Bool.rec (fun _=>ℕ)
      (@Bool.rec (fun _=>ℕ)
       (@Bool.rec (fun _=>ℕ)
        0
        (stA (Nat.xor c (Nat.land c u.y)) fun c'=>ih c')
        (Nat.beq (Nat.land u.y wy) 0))
       (ih c)
       (Nat.beq (Nat.land u.x wx) 0))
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
   @Bool.rec (fun _=>ℕ)
    (@Bool.rec (fun _=>ℕ)
     (stA (Nat.land r e.w.aux) fun cand =>
      @Bool.rec (fun _=>ℕ)
       (stA (r9 e.w.tt (Nat.lor e.x tb) e.y def0 cand) fun okf =>
        stA (Nat.xor r (Nat.land r okf)) fun r'=>ih r')
       (ih r)
       (Nat.beq cand 0))
     (ih r)
     (Nat.beq (Nat.land e.w.tt tb) 0))
    0
    (Nat.beq r 0))
  poss0 uncov
def i5 (dom:ℕ) (prom def0 poss0 possHi covAll:List X) (hasHi:Bool) (allBits:List ℕ) :
 List ℕ->ℕ->ℕ->Bool :=
 @List.rec _ (fun _=>ℕ->ℕ->Bool)
  (fun Xh Yh=>@Bool.rec (fun _=>Bool) true (e7 allBits Xh Yh covAll) hasHi)
  (fun tb _ ih Xh Yh =>
   stA (Nat.xor dom (Nat.land dom (b5 tb prom))) fun rem =>
    @Bool.rec (fun _=>Bool)
     (stA (g4 tb def0 poss0 rem) fun mustHi =>
      @Bool.rec (fun _=>Bool)
       (@Bool.rec (fun _=>Bool) false
        (stA (b5 tb possHi) fun hiCov =>
         @Bool.rec (fun _=>Bool) false
          (stA (Nat.lor Xh tb) fun Xh'=>stA (Nat.lor Yh mustHi) fun Yh'=>ih Xh' Yh')
          (Nat.beq (Nat.land mustHi hiCov) mustHi))
        hasHi)
       (ih Xh Yh)
       (Nat.beq mustHi 0))
     (ih Xh Yh)
     (Nat.beq rem 0))
def x6 (dom:ℕ) (bits:List ℕ) (prom sHi fr d0:List X) (ch:Bool) (Xh Yh:ℕ):Bool :=
 (fun pHi=>(fun cov1 =>
  @Bool.rec (fun _=>Bool)
   (i5 dom prom d0 (b4 d0 fr) pHi cov1 true bits bits Xh Yh)
   (@Bool.rec (fun _=>Bool) false
    (i5 dom prom d0 (b4 d0 fr) pHi cov1 true bits bits Xh Yh)
    (e7 bits Xh Yh cov1))
   ch) (b4 prom pHi)) (b4 sHi fr)
def y9 (dom:ℕ) (bits:List ℕ) (prom def0 sHi freeM:List X) (Xh Yh:ℕ) (cov0:List X):Bool :=
 @Bool.rec (fun _=>Bool) false
  (let r:=M3 bits cov0 Xh Yh freeM def0
   x6 dom bits prom sHi r.1 r.2.1 r.2.2 Xh Yh)
  (e7 bits Xh Yh cov0)
def f4 (dom:ℕ) (bits:List ℕ) (prom def0 sHi freeM:List X) (Xh Yh:ℕ) (hasHi:Bool):Bool :=
 @Bool.rec (fun _=>Bool)
  (i5 dom prom def0 def0 [] [] false bits bits 0 0)
  (y9 dom bits prom def0 sHi freeM Xh Yh (b4 prom (b4 sHi freeM)))
  hasHi
def y8 (mode:Bool) (dom:ℕ) (bits:List ℕ) (prom def0:List X):Bool :=
 @Bool.rec (fun _=>Bool) (f4 dom bits prom def0 [] [] 0 0 false) true mode
def c5 (mode:Bool) (dom:ℕ) (bits:List ℕ) (prom freeM:List X) (nt:List Cm) :
 ℕ->ℕ->List X->List X->Bool :=
 @List.rec _ (fun _=>ℕ->ℕ->List X->List X->Bool)
  (fun x1 y1 sHi d0 =>
   @Bool.rec (fun _=>Bool)
    (f4 dom bits prom d0 sHi freeM x1 y1 true)
    true
    mode)
  (fun c _ ih =>
   stA (Q0 c.a) fun xa=>stA (P8 c.a) fun ya =>
   stA (Q0 c.b) fun xb=>stA (P8 c.b) fun yb =>
   fun x1 y1 sHi d0 =>
    @Bool.rec (fun _=>Bool)
     (stA (Nat.lor x1 xb) fun x1'=>stA (Nat.lor y1 yb) fun y1'=>ih x1' y1' (b4 c.b sHi) (b4 c.a d0))
     true
     (stA (Nat.lor x1 xa) fun x1'=>stA (Nat.lor y1 ya) fun y1'=>ih x1' y1' (b4 c.a sHi) (b4 c.b d0)))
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
def u9 (nt:List Cm):ℕ×ℕ :=
 match nt with
 | []=>(1,1)
 | [c] =>
  match c.a,c.b with
  | [a0],[b0]=>(a0.w.tt,b0.w.tt)
  | [a0],_::_::_=>(a0.w.tt,0)
  | _::_::_,[b0]=>(b0.w.tt,0)
  | _,_=>(0,0)
 | _::_::_=>(0,0)
def E8 (mode:Bool) (dom:ℕ) (bits:List ℕ) (xs:List X) (F:ℕ->ℕ->Bool):List X->List Cm->Bool :=
 @List.rec _ (fun _=>List Cm->Bool)
  (fun cs =>
   let pr:=A9 cs (e5 xs) []
   @List.rec _ (fun _=>Bool) (F 1 1)
    (fun _ _ _ =>
     @Bool.rec (fun _=>Bool) false
      (let vc:=u9 pr.2;F vc.1 vc.2)
      (c5 mode dom bits [] pr.1 pr.2 0 0 [] []))
    pr.2)
  (fun f _ ih cs =>
   @Bool.rec (fun _=>Bool)
    (D8 ih f cs [f] [] [])
    (ih cs)
    (Nat.beq f.x 0))
def u0 (mode:Bool) (dom:ℕ) (bits:List ℕ) (prom rem:List X):List X->List Cm->Bool :=
 @List.rec _ (fun _=>List Cm->Bool)
  (fun cs =>
   let pr:=A9 cs (e5 rem) []
   @List.rec _ (fun _=>Bool) true
    (fun _ _ _=>c5 mode dom bits prom pr.1 pr.2 0 0 [] [])
    pr.2)
  (fun f _ ih cs =>
   @Bool.rec (fun _=>Bool)
    (D8 ih f cs [f] [] [])
    (ih cs)
    (Nat.beq f.x 0))
def c9 (mode:Bool) (dom:ℕ) (bits:List ℕ) (a:ℕ) (xs:List X):Bool :=
 @Bool.rec (fun _=>Bool)
  (let pr:=d7 a xs;f4 dom bits pr.1 pr.2 [] [] 0 0 false) true mode
def k4 (mode:Bool) (dom:ℕ) (bits:List ℕ) (a c':ℕ) (xs:List X):Bool :=
 @Bool.rec (fun _=>Bool)
  (let pr:=d4 a c' xs;f4 dom bits pr.1 pr.2 [] [] 0 0 false) true mode
def c8 (mode:Bool) (dom:ℕ) (bits:List ℕ) (a:ℕ) (xs:List X):Bool :=
 let pr:=d7 a xs;u0 mode dom bits pr.1 pr.2 pr.2 []
def j9 (mode:Bool) (dom:ℕ) (bits:List ℕ) (a c':ℕ) (xs:List X):Bool :=
 let pr:=d4 a c' xs;u0 mode dom bits pr.1 pr.2 pr.2 []
def o8 (l:List X):Bool :=
 @List.rec _ (fun _=>Bool) false (fun _ _ _=>true) l
def D1 (l:List X):Bool :=
 @List.rec _ (fun _=>Bool) false (fun _ t _=>o8 t) l
def c7 (bits:List ℕ) (Xm Ym:ℕ) (a b c:List X):Bool :=
 @Bool.rec (fun _=>Bool)
  (@List.rec _ (fun _=>Bool) true
   (fun tb _ ih =>
    @Bool.rec (fun _=>Bool)
     (@Bool.rec (fun _=>Bool) false ih
      (Nat.beq (Nat.land Ym (Nat.lor (b5 tb a) (Nat.lor (b5 tb b) (b5 tb c)))) Ym))
     ih (Nat.beq (Nat.land Xm tb) 0))
   bits)
  true (Nat.beq Xm 0)
def e0 (bits:List ℕ) (Xm Ym:ℕ) (a b c d:List X):Bool :=
 @Bool.rec (fun _=>Bool)
  (@List.rec _ (fun _=>Bool) true
   (fun tb _ ih =>
    @Bool.rec (fun _=>Bool)
     (@Bool.rec (fun _=>Bool) false ih
      (Nat.beq (Nat.land Ym (Nat.lor (b5 tb a) (Nat.lor (b5 tb b) (Nat.lor (b5 tb c) (b5 tb d))))) Ym))
     ih (Nat.beq (Nat.land Xm tb) 0))
   bits)
  true (Nat.beq Xm 0)
def o2 (bits:List ℕ) (Xm Ym:ℕ) (a b c d e:List X):Bool :=
 @Bool.rec (fun _=>Bool)
  (@List.rec _ (fun _=>Bool) true
   (fun tb _ ih =>
    @Bool.rec (fun _=>Bool)
     (@Bool.rec (fun _=>Bool) false ih
      (Nat.beq (Nat.land Ym (Nat.lor (b5 tb a) (Nat.lor (b5 tb b) (Nat.lor (b5 tb c) (Nat.lor (b5 tb d) (b5 tb e)))))) Ym))
     ih (Nat.beq (Nat.land Xm tb) 0))
   bits)
  true (Nat.beq Xm 0)
def j6 (js:List (ℕ×X)):(ℕ×X)->List (ℕ×X)->(X×List (ℕ×X)) :=
 @List.rec _ (fun _=>(ℕ×X)->List (ℕ×X)->X×List (ℕ×X))
  (fun best acc=>(best.2,acc))
  (fun cur _ ih best acc =>
   @Bool.rec (fun _=>X×List (ℕ×X))
    (ih cur (best::acc)) (ih best (cur::acc)) (Nat.ble cur.1 best.1))
  js
def C2 (u:X) (js:List (ℕ×X)):List (ℕ×X) :=
 @List.rec _ (fun _=>List (ℕ×X)) []
  (fun p _ ih=>@Bool.rec (fun _=>List (ℕ×X)) (p::ih) ((Nat.add p.1 32,p.2)::ih) (j8 u p.2))
  js
def A3 (fuel:List (ℕ×X)):List (ℕ×X)->List X :=
 @List.rec _ (fun _=>List (ℕ×X)->List X) (fun _=>[])
  (fun _ _ ih rem =>
   @List.rec _ (fun _=>List X) []
    (fun h t _ =>
     Prod.rec (motive:=fun _=>List X)
      (fun best rest=>best::ih (C2 best rest))
      (j6 t h []))
    rem)
  fuel
def p5 (xs:List X) (all:List X):List (ℕ×X)->List X->(List X×List X) :=
 @List.rec _ (fun _=>List (ℕ×X)->List X->List X×List X)
  (fun js fr=>(A3 js js,fr))
  (fun e _ ih js fr =>
   @Bool.rec (fun _=>List X×List X)
    (stA (M7 e all) fun d =>
     @Bool.rec (fun _=>List X×List X)
      (ih ((d,e)::js) fr)
      (ih js (e::fr))
      (Nat.beq d 0))
    (ih js (e::fr))
    (Nat.beq e.x 0))
  xs
def m8 (a:X) (xm ym:ℕ) (l:List X):Bool :=
 @Bool.rec (fun _=>Bool)
  (@Bool.rec (fun _=>Bool) (g3 a l) false (Nat.beq (Nat.land a.y ym) 0))
  false (Nat.beq (Nat.land a.x xm) 0)
def d8 (a:X) (xm ym:ℕ):Bool :=
 @Bool.rec (fun _=>Bool)
  (Nat.beq (Nat.land a.w.aux ym) 0)
  true (Nat.beq (Nat.land a.w.tt xm) 0)
def z8 (_mode:Bool) (bits:List ℕ) (free:List X) (jobs:List X) :
 List X->List X->ℕ->ℕ->List X->ℕ->ℕ->Bool :=
 @List.rec _ (fun _=>List X->List X->ℕ->ℕ->List X->ℕ->ℕ->Bool)
  (fun _ _ _ _ _ _ _=>true)
  (fun a rest ih l0 l1 x1 y1 l2 x2 y2 =>
   @Bool.rec (fun _=>Bool)
    (@Bool.rec (fun _=>Bool)
     (@Bool.rec (fun _=>Bool)
      (@Bool.rec (fun _=>Bool) false
       (@Bool.rec (fun _=>Bool) false
        (ih (a::l0) l1 x1 y1 l2 x2 y2)
        (@Bool.rec (fun _=>Bool)
         (@Bool.rec (fun _=>Bool) true (e0 bits x2 y2 l2 l1 rest free) (D1 l2))
         true (d8 a x2 y2)))
       (@Bool.rec (fun _=>Bool)
        (@Bool.rec (fun _=>Bool) true (c7 bits x1 y1 l1 rest free) (D1 l1))
        true (d8 a x1 y1)))
      false (g3 a l0))
     true
     (@Bool.rec (fun _=>Bool)
      (stA (Nat.lor x1 a.x) fun nx1=>stA (Nat.lor y1 a.y) fun ny1 =>
       @Bool.rec (fun _=>Bool) false
        (ih l0 (a::l1) nx1 ny1 l2 x2 y2)
        (@Bool.rec (fun _=>Bool) true (c7 bits nx1 ny1 (a::l1) rest free) (o8 l1)))
      false (m8 a x1 y1 l1)))
    true
    (@Bool.rec (fun _=>Bool)
     (stA (Nat.lor x2 a.x) fun nx2=>stA (Nat.lor y2 a.y) fun ny2 =>
      @Bool.rec (fun _=>Bool) false
       (@Bool.rec (fun _=>Bool) false
        (ih l0 l1 x1 y1 (a::l2) nx2 ny2)
        (@Bool.rec (fun _=>Bool)
         (@Bool.rec (fun _=>Bool) true (c7 bits x1 y1 l1 rest free) (D1 l1))
         true (d8 a x1 y1)))
       (@Bool.rec (fun _=>Bool) true (e0 bits nx2 ny2 (a::l2) l1 rest free) (o8 l2)))
     false (m8 a x2 y2 l2)))
  jobs
def w5 (_mode:Bool) (bits:List ℕ) (free:List X) (jobs:List X) :
 List X->List X->ℕ->ℕ->List X->ℕ->ℕ->List X->ℕ->ℕ->Bool :=
 @List.rec _ (fun _=>List X->List X->ℕ->ℕ->List X->ℕ->ℕ->List X->ℕ->ℕ->Bool)
  (fun _ _ _ _ _ _ _ _ _ _=>true)
  (fun a rest ih l0 l1 x1 y1 l2 x2 y2 l3 x3 y3 =>
   @Bool.rec (fun _=>Bool)
    (@Bool.rec (fun _=>Bool)
     (@Bool.rec (fun _=>Bool)
      (@Bool.rec (fun _=>Bool)
       (stA (Nat.lor x3 a.x) fun nx3=>stA (Nat.lor y3 a.y) fun ny3 =>
        @Bool.rec (fun _=>Bool) false
         (@Bool.rec (fun _=>Bool) false
          (@Bool.rec (fun _=>Bool) false
           (ih l0 l1 x1 y1 l2 x2 y2 (a::l3) nx3 ny3)
           (@Bool.rec (fun _=>Bool)
            (@Bool.rec (fun _=>Bool) true (c7 bits x1 y1 l1 rest free) (D1 l1))
            true (d8 a x1 y1)))
          (@Bool.rec (fun _=>Bool)
           (@Bool.rec (fun _=>Bool) true (e0 bits x2 y2 l2 l1 rest free) (D1 l2))
           true (d8 a x2 y2)))
         (@Bool.rec (fun _=>Bool) true (o2 bits nx3 ny3 (a::l3) l2 l1 rest free) (o8 l3)))
       false (m8 a x3 y3 l3))
      true
      (@Bool.rec (fun _=>Bool)
       (stA (Nat.lor x2 a.x) fun nx2=>stA (Nat.lor y2 a.y) fun ny2 =>
        @Bool.rec (fun _=>Bool) false
         (@Bool.rec (fun _=>Bool) false
          (ih l0 l1 x1 y1 (a::l2) nx2 ny2 l3 x3 y3)
          (@Bool.rec (fun _=>Bool)
           (@Bool.rec (fun _=>Bool) true (c7 bits x1 y1 l1 rest free) (D1 l1))
           true (d8 a x1 y1)))
         (@Bool.rec (fun _=>Bool) true (e0 bits nx2 ny2 (a::l2) l1 rest free) (o8 l2)))
       false (m8 a x2 y2 l2)))
     true
     (@Bool.rec (fun _=>Bool)
      (stA (Nat.lor x1 a.x) fun nx1=>stA (Nat.lor y1 a.y) fun ny1 =>
       @Bool.rec (fun _=>Bool) false
        (ih l0 (a::l1) nx1 ny1 l2 x2 y2 l3 x3 y3)
        (@Bool.rec (fun _=>Bool) true (c7 bits nx1 ny1 (a::l1) rest free) (o8 l1)))
      false (m8 a x1 y1 l1)))
    true
    (@Bool.rec (fun _=>Bool)
     (@Bool.rec (fun _=>Bool) false
      (@Bool.rec (fun _=>Bool) false
       (@Bool.rec (fun _=>Bool) false
        (ih (a::l0) l1 x1 y1 l2 x2 y2 l3 x3 y3)
        (@Bool.rec (fun _=>Bool)
         (@Bool.rec (fun _=>Bool) true (o2 bits x3 y3 l3 l2 l1 rest free) (D1 l3))
         true (d8 a x3 y3)))
       (@Bool.rec (fun _=>Bool)
        (@Bool.rec (fun _=>Bool) true (e0 bits x2 y2 l2 l1 rest free) (D1 l2))
        true (d8 a x2 y2)))
      (@Bool.rec (fun _=>Bool)
       (@Bool.rec (fun _=>Bool) true (c7 bits x1 y1 l1 rest free) (D1 l1))
       true (d8 a x1 y1)))
     false (g3 a l0)))
  jobs
def G4 (mode:Bool) (bits:List ℕ) (xs:List X):Bool :=
 let pr:=p5 xs xs [] []
 z8 mode bits pr.2 pr.1 [] [] 0 0 [] 0 0
def G3 (mode:Bool) (bits:List ℕ) (xs:List X):Bool :=
 let pr:=p5 xs xs [] []
 w5 mode bits pr.2 pr.1 [] [] 0 0 [] 0 0 [] 0 0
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
def b8 (v1 v2 t:ℕ):Bool :=
 @Bool.rec (fun _=>Bool)
  (@Bool.rec (fun _=>Bool) (Nat.beq t v2) true (Nat.beq t v1))
  true (Nat.beq v1 1)
def v0 (mode:Bool) (dom:ℕ) (bits:List ℕ) (e n:ℕ) (xs:List X) (F:ℕ->ℕ->ℕ->Bool):Bool :=
 @Bool.rec (fun _=>Bool)
  (@Bool.rec (fun _=>Bool)
   (@Bool.rec (fun _=>Bool)
    (@Bool.rec (fun _=>Bool)
     (F 0 1 1)
     (@Bool.rec (fun _=>Bool) false (F 0 1 1) (G3 mode bits xs))
     (Nat.beq (Nat.add n 3) e))
    (@Bool.rec (fun _=>Bool) false (F 0 1 1) (G4 mode bits xs))
    (Nat.beq (Nat.add n 2) e))
   (E8 mode dom bits xs (fun v1 v2=>F (@Bool.rec (fun _=>ℕ) 0 1 (Nat.beq v1 0)) v1 v2) xs [])
   (Nat.beq (Nat.succ n) e))
  (@Bool.rec (fun _=>Bool) (@Bool.rec (fun _=>Bool) false (F 0 1 1) (y8 mode dom bits [] xs)) false (S9 xs []))
  (Nat.beq n e)
def r6 (ttT ttF:ℕ) (v:List W):Bool :=
 @List.rec _ (fun _=>Bool) false
  (fun w _ ih =>
   @Bool.rec (fun _=>Bool) ih
    (@Bool.rec (fun _=>Bool) ih true
     (Nat.beq (Nat.land ttF w.aux) ttF))
    (Nat.beq (Nat.land ttT w.tt) ttT))
  v
def V9 (ls a b s:ℕ):Bool :=
 @Bool.rec (fun _=>Bool)
  (@Bool.rec (fun _=>Bool)
   (@Bool.rec (fun _=>Bool)
    (@Bool.rec (fun _=>Bool) true false (Nat.ble s ls))
    true (Nat.beq b ls))
   true (Nat.beq a ls))
  true (Nat.beq ls 0)
def rm (x y:ℕ) (v:List W):(List W->Bool)->Bool :=
 @List.rec _ (fun _=>(List W->Bool)->Bool) (fun h=>h [])
  (fun w _ ih h=>@Bool.rec (fun _=>Bool) (@Bool.rec (fun _=>Bool) (ih (fun r=>h (w::r))) (ih h) (Nat.beq w.tt y)) (ih h) (Nat.beq w.tt x)) v
def ins (o:W) (v:List W):(List W->Bool)->Bool :=
 @List.rec _ (fun _=>(List W->Bool)->Bool) (fun h=>h [o])
  (fun w t ih h=>@Bool.rec (fun _=>Bool) (ih (fun r=>h (w::r))) (@Bool.rec (fun _=>Bool) (h (o::w::t)) false (Nat.beq o.tt w.tt)) (Nat.ble w.tt o.tt)) v
def M9 (f:ℕ->List W->Bool) (g:ℕ) (mk:(List W->Bool)->Bool) (z:ℕ):Bool :=
 @Bool.rec (fun _=>Bool) false (st z (fun z=>mk (f z))) (Nat.beq (Nat.land z g) g)
def G9 (f:ℕ->List W->Bool) (g:ℕ) (cond:Bool) (mk:(List W->Bool)->Bool) (z:ℕ):Bool :=
 @Bool.rec (fun _=>Bool) false (@Bool.rec (fun _=>Bool) false (st z (fun z=>mk (f z))) cond) (Nat.beq (Nat.land z g) g)
def c6 (mode:Bool) (dom tt:ℕ):ℕ :=
 @Bool.rec (fun _=>ℕ) (Nat.xor dom (Nat.land tt dom)) (Nat.land tt dom) mode
def put (tt aux x y w:ℕ) (v:List W) (h:List W->Bool):Bool :=
 st x fun x1=>st y fun y1=>ins ⟨tt,aux,x1,y1,w,0⟩ v h
def W8 (c:Bool->((List W->Bool)->Bool)->ℕ->Bool) (mode:Bool) (dom:ℕ) (bits:List ℕ) (e n v1 v2 z x y a c':ℕ) (oa oc:Bool) (xs:List X) (mk:(List W->Bool)->Bool):Bool :=
 @Bool.rec (fun _=>Bool)
  (@Bool.rec (fun _=>Bool)
   (@Bool.rec (fun _=>Bool) false
    (c (@Bool.rec (fun _=>Bool)
     (@Bool.rec (fun _=>Bool) true (j9 mode dom bits a c' xs) (Nat.beq (Nat.add n 2) e))
     (Bool.and (e4 a c' xs []) (k4 mode dom bits a c' xs))
     (Nat.beq (Nat.succ n) e))
     mk (Nat.sub (Nat.sub z x) y))
    (Nat.ble (Nat.succ n) e))
   true
   (@Bool.rec (fun _=>Bool) false
    (@Bool.rec (fun _=>Bool)
     (@Bool.rec (fun _=>Bool) false
      (c (@Bool.rec (fun _=>Bool)
       (@Bool.rec (fun _=>Bool) true (c8 mode dom bits c' xs) (Nat.beq (Nat.succ n) e))
       (Bool.and (b8 v1 v2 c') (c9 mode dom bits c' xs))
       (Nat.beq n e))
       (fun h=>mk (fun r=>rm a a r h)) (Nat.sub z y)) oa)
     true
     (@Bool.rec (fun _=>Bool) false
      (c (@Bool.rec (fun _=>Bool)
       (@Bool.rec (fun _=>Bool) true (c8 mode dom bits a xs) (Nat.beq (Nat.succ n) e))
       (Bool.and (b8 v1 v2 a) (c9 mode dom bits a xs))
       (Nat.beq n e))
       (fun h=>mk (fun r=>rm c' c' r h)) (Nat.sub z x)) oc))
    (Nat.ble n e)))
  true
  (@Bool.rec (fun _=>Bool) false (@Bool.rec (fun _=>Bool) false (c true (fun h=>mk (fun r=>rm a c' r h)) z) oc) oa)
def Y0 (mode:Bool) (dom tm fm:ℕ) (bits:List ℕ) (f:ℕ->List W->Bool) (g e n v1 v2 z:ℕ) (v:List W) (xs:List X) (a c:W) (oa oc:Bool) (tt x y:ℕ):Bool :=
 st tt fun tt =>
  @Bool.rec (fun _=>Bool)
   (@Bool.rec (fun _=>Bool)
    (st (Nat.lor x y) fun wxy =>
     st (Nat.sub (Nat.add z (Nat.land a.c c.c)) wxy) fun z' =>
      @Bool.rec (fun _=>Bool) false
       (st (Nat.land tt tm) fun ttT =>
        @Bool.rec (fun _=>Bool)
         (st (Nat.xor fm (Nat.land tt fm)) fun ttF =>
          @Bool.rec (fun _=>Bool)
           (@Bool.rec (fun _=>Bool)
            (W8 (G9 f g) mode dom bits e n v1 v2 z' a.c c.c a.tt c.tt oa oc xs (put tt ttF x y wxy v))
            false (r6 ttT ttF v))
           false (Nat.beq ttF 0))
         false (Nat.beq ttT 0))
       (Nat.beq (Nat.land z' g) g))
    false (Nat.beq tt c.tt))
   false (Nat.beq tt a.tt)
def W7 (mode:Bool) (dom tm fm:ℕ) (bits:List ℕ) (ls:ℕ) (f:ℕ->ℕ->List W->Bool) (g e n v1 v2 z:ℕ) (v:List W) (xs:List X) (a c:W) (oa oc:Bool) (tt x y:ℕ):Bool :=
 st tt fun tt =>
  @Bool.rec (fun _=>Bool) false
   (@Bool.rec (fun _=>Bool)
    (@Bool.rec (fun _=>Bool)
     (st (Nat.lor x y) fun wxy =>
      st (Nat.sub (Nat.add z (Nat.land a.c c.c)) wxy) fun z' =>
       @Bool.rec (fun _=>Bool) false
        (st (Nat.land tt tm) fun ttT =>
         @Bool.rec (fun _=>Bool)
          (st (Nat.xor fm (Nat.land tt fm)) fun ttF =>
           @Bool.rec (fun _=>Bool)
            (@Bool.rec (fun _=>Bool)
             (W8 (G9 (f tt) g) mode dom bits e n v1 v2 z' a.c c.c a.tt c.tt oa oc xs (put tt ttF x y wxy v))
             false (r6 ttT ttF v))
            false (Nat.beq ttF 0))
          false (Nat.beq ttT 0))
        (Nat.beq (Nat.land z' g) g))
     false (Nat.beq tt c.tt))
    false (Nat.beq tt a.tt))
   (V9 ls a.tt c.tt tt)
def f0 (h:W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool) (a c:W) (oa oc:Bool) (tt x y:ℕ):Bool :=
 @Bool.rec (fun _=>Bool) false (@Bool.rec (fun _=>Bool) false (h a c true true tt x y) oc) oa
def f1 (h:W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool) (a c:W) (oa oc:Bool) (tt x y:ℕ):Bool :=
 @Bool.rec (fun _=>Bool) (@Bool.rec (fun _=>Bool) false (h a c false true tt x y) oc) (h a c true oc tt x y) oa
def f2 (h:W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool) (a c:W) (oa oc:Bool) (tt x y:ℕ):Bool :=
 h a c oa oc tt x y
def T2 (h:W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool) (ax cx:X):Bool :=
 X.rec (motive:=fun _=>Bool) (fun a xa ya=>X.rec (motive:=fun _=>Bool) (fun c xc yc =>
  @Bool.rec (fun _=>Bool)
   (h a c (Nat.beq (Nat.land ya c.tt) 0) (Nat.beq (Nat.land yc a.tt) 0) (Nat.lor a.tt c.tt) (Nat.land a.a c.a) (Nat.lor a.b c.b))
   true
   (h a c (Nat.beq (Nat.land xa c.tt) xa) (Nat.beq (Nat.land xc a.tt) xc) (Nat.land a.tt c.tt) (Nat.lor a.a c.a) (Nat.land a.b c.b))) cx) ax
def I2 (lb:ℕ) (h:ℕ->W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool) (ax cx:X):Bool :=
 X.rec (motive:=fun _=>Bool) (fun a xa ya=>X.rec (motive:=fun _=>Bool) (fun c xc yc =>
  @Bool.rec (fun _=>Bool)
   (st (I3 a.r c.r true) fun gk =>
    @Bool.rec (fun _=>Bool) false
     (h (Nat.succ gk) a c (Nat.beq (Nat.land ya c.tt) 0) (Nat.beq (Nat.land yc a.tt) 0) (Nat.lor a.tt c.tt) (Nat.land a.a c.a) (Nat.lor a.b c.b))
     (Nat.ble lb gk))
   true
   (st (I3 a.r c.r false) fun gk =>
    @Bool.rec (fun _=>Bool) false
     (h (Nat.succ gk) a c (Nat.beq (Nat.land xa c.tt) xa) (Nat.beq (Nat.land xc a.tt) xc) (Nat.land a.tt c.tt) (Nat.lor a.a c.a) (Nat.land a.b c.b))
     (Nat.ble lb gk))) cx) ax
def C9 (lb H:ℕ) (h:ℕ->W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool) (ax cx:X):Bool :=
 X.rec (motive:=fun _=>Bool) (fun a xa ya=>X.rec (motive:=fun _=>Bool) (fun c xc yc =>
  @Bool.rec (fun _=>Bool)
   (st (I3 a.r c.r true) fun gk =>
    @Bool.rec (fun _=>Bool) false
     (@Bool.rec (fun _=>Bool) false
      (h (Nat.succ gk) a c (Nat.beq (Nat.land ya c.tt) 0) (Nat.beq (Nat.land yc a.tt) 0) (Nat.lor a.tt c.tt) (Nat.land a.a c.a) (Nat.lor a.b c.b))
      (hb H gk))
     (Nat.ble lb gk))
   true
   (st (I3 a.r c.r false) fun gk =>
    @Bool.rec (fun _=>Bool) false
     (@Bool.rec (fun _=>Bool) false
      (h (Nat.succ gk) a c (Nat.beq (Nat.land xa c.tt) xa) (Nat.beq (Nat.land xc a.tt) xc) (Nat.land a.tt c.tt) (Nat.lor a.a c.a) (Nat.land a.b c.b))
      (hb H gk))
     (Nat.ble lb gk))) cx) ax
def K8 (p:X->Bool) (xs:List X):Bool :=
 @List.rec _ (fun _=>Bool) false (fun c _ jh=>@Bool.rec (fun _=>Bool) jh true (p c)) xs
def F5 (h:X->X->Bool) (xs:List X):Bool :=
 @List.rec _ (fun _=>Bool) false (fun a r ih=>@Bool.rec (fun _=>Bool) ih true (K8 (h a) r)) xs
def fr (xs:List X):List X :=
 @List.rec _ (fun _=>List X) [] (fun a _ ih=>@Bool.rec (fun _=>List X) ih (a::ih) (Nat.beq a.w.r 0)) xs
def fs (xs:List X):List X :=
 @List.rec _ (fun _=>List X) [] (fun a _ ih=>@Bool.rec (fun _=>List X) (a::ih) ih (Nat.beq a.w.r 0)) xs
def C8 (h:X->X->Bool) (xs:List X):Bool :=
 (fun r=>@Bool.rec (fun _=>Bool) ((fun s=>K8 (fun a=>K8 (h a) s) r) (fs xs)) true (F5 h r)) (fr xs)
def y0 (h:X->X->Bool) (xs:List X):Bool:=F5 h (fs xs)
def t3 (mode:Bool) (dom tm fm:ℕ) (bits:List ℕ) (ls0:ℕ) (f:ℕ->ℕ->List W->Bool) (g e n v1 v2 z:ℕ) (v:List W) (xs:List X):Bool :=
 (fun h=>@Bool.rec (fun _=>Bool) (C8 (T2 (f0 h)) xs)
  (@Bool.rec (fun _=>Bool) (C8 (T2 (f1 h)) xs) (C8 (T2 (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
 (W7 mode dom tm fm bits ls0 f g e n v1 v2 z v xs)
def M1 (mode:Bool) (dom tm fm:ℕ) (bits:List ℕ) (lb:ℕ) (f:ℕ->ℕ->List W->Bool) (g e n v1 v2 z:ℕ) (v:List W) (xs:List X):Bool :=
 (fun h=>@Bool.rec (fun _=>Bool) (y0 (I2 lb (fun nl=>f0 (h nl))) xs)
  (@Bool.rec (fun _=>Bool) (y0 (I2 lb (fun nl=>f1 (h nl))) xs) (y0 (I2 lb (fun nl=>f2 (h nl))) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
 (fun nl=>Y0 mode dom tm fm bits (f nl) g e n v1 v2 z v xs)
def o6 (mode:Bool) (dom tm fm:ℕ) (bits:List ℕ) (lb H:ℕ) (f:ℕ->ℕ->List W->Bool) (g e n v1 v2 z:ℕ) (v:List W) (xs:List X):Bool :=
 (fun h=>@Bool.rec (fun _=>Bool) (y0 (C9 lb H (fun nl=>f0 (h nl))) xs)
  (@Bool.rec (fun _=>Bool) (y0 (C9 lb H (fun nl=>f1 (h nl))) xs) (y0 (C9 lb H (fun nl=>f2 (h nl))) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
 (fun nl=>Y0 mode dom tm fm bits (f nl) g e n v1 v2 z v xs)
def E2 (v:List W):ℕ:=@List.rec _ (fun _=>ℕ) 0 (fun _ _ ih=>Nat.succ ih) v
def E1 (mode:Bool) (dom tm fm g:ℕ) (bits:List ℕ) (fuel:ℕ):ℕ->ℕ->ℕ->List W->Bool :=
 Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->List W->Bool) (fun _ _ _ _=>true)
  (fun _ ih k ls0 z v =>
   st (E2 v) fun n =>
    @Bool.rec (fun _=>Bool)
     (i7 mode dom bits v fun xs =>
      v0 mode dom bits (Nat.succ k) n xs fun y v1 v2 =>
       st (Nat.sub k 1) fun k1 =>
       st (Nat.sub k y) fun e =>
        t3 mode dom tm fm bits ls0 (ih k1) g e n v1 v2 z v xs)
     true (Nat.ble n 1))
  fuel
def A0 (mode:Bool) (dom tm fm g K:ℕ) (bits:List ℕ) (fuel:ℕ):ℕ->ℕ->ℕ->List W->Bool :=
 Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->List W->Bool) (fun _ _ _ _=>true)
  (fun _ ih k lb z v =>
   st (E2 v) fun n =>
    @Bool.rec (fun _=>Bool)
     (i7 mode dom bits v fun xs =>
      v0 mode dom bits (Nat.succ k) n xs fun y v1 v2 =>
       st (Nat.sub k 1) fun k1 =>
       st (Nat.sub k y) fun e =>
        @Bool.rec (fun _=>Bool)
         (t3 mode dom tm fm bits 0 (E1 mode dom tm fm g bits K k1) g e n v1 v2 z v xs)
         true
         (M1 mode dom tm fm bits lb (ih k1) g e n v1 v2 z v xs))
     true (Nat.ble n 1))
  fuel
def K6 (mode:Bool) (dom tm fm g K H3 ph3:ℕ) (bits:List ℕ) (k lb z:ℕ) (v:List W):Bool :=
 st (E2 v) fun n =>
  @Bool.rec (fun _=>Bool)
   (i7 mode dom bits v fun xs =>
    v0 mode dom bits (Nat.succ k) n xs fun y v1 v2 =>
     st (Nat.sub k 1) fun k1 =>
     st (Nat.sub k y) fun e =>
      @Bool.rec (fun _=>Bool)
       (@Bool.rec (fun _=>Bool) false
        (t3 mode dom tm fm bits 0 (E1 mode dom tm fm g bits K k1) g e n v1 v2 z v xs)
        (Nat.beq ph3 1))
       true
       (o6 mode dom tm fm bits lb H3 (A0 mode dom tm fm g K bits K k1) g e n v1 v2 z v xs))
   true (Nat.ble n 1)
def K7 (mode:Bool) (dom tm fm g K H2 ph2 H3 ph3:ℕ) (bits:List ℕ) (k lb z:ℕ) (v:List W):Bool :=
 st (E2 v) fun n =>
  @Bool.rec (fun _=>Bool)
   (i7 mode dom bits v fun xs =>
    v0 mode dom bits (Nat.succ k) n xs fun y v1 v2 =>
     st (Nat.sub k 1) fun k1 =>
     st (Nat.sub k y) fun e =>
      @Bool.rec (fun _=>Bool)
       (@Bool.rec (fun _=>Bool) false
        (t3 mode dom tm fm bits 0 (E1 mode dom tm fm g bits K k1) g e n v1 v2 z v xs)
        (Nat.beq ph2 1))
       true
       (o6 mode dom tm fm bits lb H2
        (@Bool.rec (fun _=>ℕ->ℕ->List W->Bool)
         (K6 mode dom tm fm g K H3 ph3 bits k1)
         (A0 mode dom tm fm g K bits K k1)
         (Bool.and (Nat.beq H3 FF) (Nat.beq ph3 1)))
        g e n v1 v2 z v xs))
   true (Nat.ble n 1)
def Y4 (mode:Bool) (dom tm fm g K H1 H2 ph2 H3 ph3:ℕ) (bits:List ℕ) (z:ℕ) (v:List W):Bool :=
 st (E2 v) fun n =>
  @Bool.rec (fun _=>Bool)
   (i7 mode dom bits v fun xs =>
    v0 mode dom bits (Nat.succ K) n xs fun y v1 v2 =>
     st (Nat.sub K 1) fun k1 =>
     st (Nat.sub K y) fun e =>
      o6 mode dom tm fm bits 0 H1 (K7 mode dom tm fm g K H2 ph2 H3 ph3 bits k1) g e n v1 v2 z v xs)
   true (Nat.ble n 1)
def pL (L:List ℕ):ℕ :=
 @List.rec _ (fun _=>ℕ) 0 (fun d _ ih=>Nat.add (Nat.shiftLeft ih 4) d) L
def I5 (b:Bool):ℕ:=@Bool.rec (fun _=>ℕ) 0 1 b
def f9 (P:List ℕ) (m s k:ℕ):ℕ:=match P with
 | []=>0
 | w::ws=>bif Nat.beq (Nat.land w m) s then k else f9 ws m s (k + 1)
def g9 (m s:ℕ):ℕ:=f9 rankP m s 1
def mkW (mode:Bool) (dom:ℕ) (P:List ℕ) (mz tt:ℕ):W :=
 let a:=pL (P.map fun n=>I5 (Nat.beq (Nat.land tt n) 0))
 let b:=pL (P.map fun n=>I5 (Nat.beq (Nat.land tt n) n))
 ⟨tt,c6 mode dom tt,a,b,Nat.lor a b,g9 mz tt⟩
def E6 (o:W) (v:List W):List W :=
 @List.rec _ (fun _=>List W) [o]
  (fun w t ih=>@Bool.rec (fun _=>List W) (w::ih)
   (@Bool.rec (fun _=>List W) (o::w::t) (w::t) (Nat.beq o.tt w.tt))
   (Nat.ble w.tt o.tt)) v
def Q5 (mode:Bool) (dom:ℕ) (P:List ℕ) (mz:ℕ) (L:List ℕ):List W :=
 @List.rec _ (fun _=>List W) []
  (fun w _ ih =>
   @Bool.rec (fun _=>List W)
    (@Bool.rec (fun _=>List W) (E6 (mkW mode dom P mz (Nat.land w mz)) ih) ih (Nat.beq (Nat.land w mz) mz))
    ih (Nat.beq (Nat.land w mz) 0)) L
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
  (fun n z h=>@Bool.rec (fun _=>Bool) false (h z []) (Nat.ble 2 n))
  (fun e _ ih n z h =>
   @Bool.rec (fun _=>Bool)
    (@Bool.rec (fun _=>Bool) false (ih n z h) (Nat.beq e.x 0))
    (st (Nat.sub z e.w.c) fun z' =>
     @Bool.rec (fun _=>Bool)
      (@Bool.rec (fun _=>Bool) false (ih n z h) (Nat.beq e.x 0))
      (@Bool.rec (fun _=>Bool)
       (@Bool.rec (fun _=>Bool) false (ih n z h) (Nat.beq e.x 0))
       true
       (ih (Nat.succ n) z' (fun z0 r=>h z0 (e.w::r))))
      (Nat.beq (Nat.land z' g) g))
    (Nat.ble (Nat.succ n) (Nat.succ K)))
  xs n z h
def u7 (L:List ℕ) (mz tm:ℕ):Bool :=
 @List.rec _ (fun _=>Bool) false
  (fun w _ ih=>@Bool.rec (fun _=>Bool) ih true (Nat.beq (Nat.land w mz) tm)) L
def chk (Q:List (ℕ×ℕ)) (mz K H1 H2 ph2 H3 ph3:ℕ):Bool :=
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
       g6 g K xs 0 B (fun z acc=>Y4 mode dom tm fm g K H1 H2 ph2 H3 ph3 bits z acc))
    true (u7 rawP mz tm))
   true (Nat.beq tm mz))
  true (Nat.beq tm 0)
end FastEval
def allKeys:List ℕ :=
 ((List.range MAXR).flatMap fun i =>
  (List.range MAXR).flatMap fun j =>
   if i < j then [gkey (i + 1) (j + 1) false,gkey (i + 1) (j + 1) true] else [])
def symKey (π:ℕ->ℕ) (k:ℕ):ℕ :=
 gkey (π (k / 32)) (π ((k % 32) / 2)) (Nat.beq (k % 2) 1)
def n4 (k1:ℕ) (M:List Shard):ℕ :=
 @List.rec _ (fun _=>ℕ) 0
  (fun p _ ih=>@Bool.rec (fun _=>ℕ) ih
   (@Bool.rec (fun _=>ℕ) ih (Nat.lor p.h2 ih) (Bool.and (Nat.beq p.h3 FF) (Nat.beq p.ph3 1)))
   (hb p.h1 k1)) M
def F9 (k1 k2:ℕ) (M:List Shard):ℕ :=
 @List.rec _ (fun _=>ℕ) 0
  (fun p _ ih=>@Bool.rec (fun _=>ℕ) ih
   (@Bool.rec (fun _=>ℕ) ih (Nat.lor p.h3 ih) (hb p.h2 k2))
   (hb p.h1 k1)) M
def mFullSym (π:ℕ->ℕ) (M:List Shard):Bool :=
 allKeys.all fun k1 =>
  Nat.blt (symKey π k1) k1 ||
  M.any (fun p=>hb p.h1 k1 && Nat.beq p.h2 FF && Nat.beq p.ph2 1 && Nat.beq p.h3 FF && Nat.beq p.ph3 1) ||
  (M.any (fun p=>hb p.h1 k1 && Nat.beq p.ph2 1) &&
   st (n4 k1 M) fun u2 =>
    allKeys.all fun k2 =>
     Nat.ble k2 k1 ||
     (Nat.beq (symKey π k1) k1 && Nat.blt (symKey π k2) k2) ||
     hb u2 k2 ||
     (M.any (fun p=>hb p.h1 k1 && hb p.h2 k2 && Nat.beq p.ph3 1) &&
      st (F9 k1 k2 M) fun u3 =>
       allKeys.all fun k3=>Nat.ble k3 k2 || hb u3 k3))
def mFull (M:List Shard):Bool:=mFullSym id M
section Soundness
lemma bR (c e t:Bool):(@Bool.rec (fun _=>Bool) e t c:Bool)=bif c then t else e:=by
 cases c <;> rfl
lemma nl (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma no (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma nx (a b:ℕ):Nat.xor a b=a^^^b:=rfl
lemma d9 (n:ℕ) (f:ℕ->Bool):st n f=f n:=by
 cases n <;> rfl
lemma M6 (ra rb:ℕ) (d:Bool):I3 ra rb d=gkey ra rb d:=by
 cases d <;> unfold I3 gkey <;> cases Nat.ble ra rb <;> rfl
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
 simp only [Nat.testBit_xor,Nat.testBit_and]
 cases fm.testBit f <;> cases tt.testBit f <;> rfl
lemma auxOf_true_bit (tm tt t:ℕ):(c6 true tm tt).testBit t=(tt.testBit t && tm.testBit t):=by
 change (tt&&&tm).testBit t=_
 simp only [Nat.testBit_and]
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
lemma d6 (x i:ℕ):Nat.beq (Nat.land x (1<<<i)) 0=!x.testBit i:=by
 rw [nl]
 cases h:x.testBit i
 · simp only [Bool.not_false]
   rw [Nat.beq_eq]
   apply Nat.eq_of_testBit_eq;intro j
   rw [Nat.testBit_and,b9,Nat.zero_testBit]
   by_cases hj:j=i
   · subst hj;simp [h]
   · simp [hj]
 · simp only [Bool.not_true]
   rw [Bool.eq_false_iff]
   intro he
   have he':=Nat.eq_of_beq_eq_true he
   have:=congrArg (fun n=>n.testBit i) he'
   rw [Nat.testBit_and,b9,Nat.zero_testBit] at this
   simp [h] at this
lemma t5 (m:ℕ) (b:ℕ):b∈a6 m ↔ ∃ i < a8,m.testBit i=true/\b=1<<<i:=by
 have aux:∀ (L:List ℕ) (x:ℕ),x∈L.foldr (fun i acc=>if Nat.testBit m i then (1<<<i)::acc else acc) [] ↔
  ∃ i∈L,m.testBit i=true/\x=1<<<i:=by
  intro L
  induction L with
  | nil=>simp
  | cons a as ih =>
   intro x;simp only [List.foldr_cons]
   split_ifs with h
   · simp only [List.mem_cons,ih,exists_eq_or_imp]
     constructor
     · rintro (rfl | ⟨i,hi,hm',rfl⟩)
       · exact Or.inl ⟨h,rfl⟩
       · exact Or.inr ⟨i,hi,hm',rfl⟩
     · rintro (⟨_,rfl⟩ | ⟨i,hi,hm',rfl⟩)
       · exact Or.inl rfl
       · exact Or.inr ⟨i,hi,hm',rfl⟩
   · simp only [ih,List.mem_cons,exists_eq_or_imp]
     constructor
     · rintro ⟨i,hi,hm',rfl⟩;exact Or.inr ⟨i,hi,hm',rfl⟩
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
 rw [← h.2,List.mem_toFinset,List.mem_map]
lemma Rep.card {v:List W} {S:Finset ℕ} (h:Rep v S):S.card=v.length:=by
 rw [← h.2,List.toFinset_card_of_nodup h.1,List.length_map]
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
  rw [List.map_cons,List.nodup_cons] at hnd
  have haux_w:w.aux=c6 false fm w.tt:=haux w (by simp)
  have haux_ws:∀ u∈ws,u.aux=c6 false fm u.tt:=fun u hu=>haux u (by simp [hu])
  have hstep:o7 (1<<<t) (w::ws) z1 z2 k =
   @Bool.rec (fun _=>Bool)
    (st (Nat.lor z2 (Nat.land z1 w.aux)) fun z2' =>
     st (Nat.lor z1 w.aux) fun z1'=>o7 (1<<<t) ws z1' z2' k)
    (o7 (1<<<t) ws z1 z2 k)
    (Nat.beq (Nat.land w.tt (1<<<t)) 0):=rfl
  simp only [hstep,bR,d6]
  cases hwt:w.tt.testBit t with
  | false =>
   simp only [Bool.not_false,Bool.cond_true]
   obtain ⟨z1',z2',heq,hz1,hz2⟩:=ih haux_ws hnd.2 z1 z2 k
   refine ⟨z1',z2',heq,fun f=>?_,fun f=>?_⟩
   · rw [hz1];constructor
     · rintro (h | ⟨hf,u,hu,hs⟩)
       · exact Or.inl h
       · exact Or.inr ⟨hf,u,by simp [hu],hs⟩
     · rintro (h | ⟨hf,u,hu,hs⟩)
       · exact Or.inl h
       · rcases List.mem_cons.1 hu with rfl | hu
         · exact absurd hs.1 (by simp [hwt])
         · exact Or.inr ⟨hf,u,hu,hs⟩
   · rw [hz2];constructor
     · rintro (h | ⟨h1,hf,u,hu,hs⟩ | ⟨hf,u1,hu1,u2,hu2,hne,hs1,hs2⟩)
       · exact Or.inl h
       · exact Or.inr (Or.inl ⟨h1,hf,u,by simp [hu],hs⟩)
       · exact Or.inr (Or.inr ⟨hf,u1,by simp [hu1],u2,by simp [hu2],hne,hs1,hs2⟩)
     · rintro (h | ⟨h1,hf,u,hu,hs⟩ | ⟨hf,u1,hu1,u2,hu2,hne,hs1,hs2⟩)
       · exact Or.inl h
       · rcases List.mem_cons.1 hu with rfl | hu
         · exact absurd hs.1 (by simp [hwt])
         · exact Or.inr (Or.inl ⟨h1,hf,u,hu,hs⟩)
       · rcases List.mem_cons.1 hu1 with rfl | hu1
         · exact absurd hs1.1 (by simp [hwt])
         · rcases List.mem_cons.1 hu2 with rfl | hu2
           · exact absurd hs2.1 (by simp [hwt])
           · exact Or.inr (Or.inr ⟨hf,u1,hu1,u2,hu2,hne,hs1,hs2⟩)
  | true =>
   simp only [Bool.not_true,Bool.cond_false,d9]
   obtain ⟨z1',z2',heq,hz1,hz2⟩:=ih haux_ws hnd.2 (Nat.lor z1 w.aux) (Nat.lor z2 (Nat.land z1 w.aux)) k
   have hwaux:∀ f,w.aux.testBit f=true ↔ fm.testBit f=true/\l9 w.tt t f:=by
    intro f;rw [haux_w,l8];simp [l9,hwt]
   refine ⟨z1',z2',heq,fun f=>?_,fun f=>?_⟩
   · rw [hz1];change (z1|||w.aux).testBit f=true\/_ ↔ _
     rw [Nat.testBit_or,Bool.or_eq_true,hwaux]
     constructor
     · rintro ((h | ⟨hf,hs⟩) | ⟨hf,u,hu,hs⟩)
       · exact Or.inl h
       · exact Or.inr ⟨hf,w,by simp,hs⟩
       · exact Or.inr ⟨hf,u,by simp [hu],hs⟩
     · rintro (h | ⟨hf,u,hu,hs⟩)
       · exact Or.inl (Or.inl h)
       · rcases List.mem_cons.1 hu with rfl | hu
         · exact Or.inl (Or.inr ⟨hf,hs⟩)
         · exact Or.inr ⟨hf,u,hu,hs⟩
   · rw [hz2]
     change (z2|||(z1&&&w.aux)).testBit f=true\/((z1|||w.aux).testBit f=true/\_)\/_ ↔ _
     simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,hwaux]
     constructor
     · rintro ((h | ⟨h1,hf,hs⟩) | ⟨(h1 | ⟨hf,hsw⟩),hf',u,hu,hsu⟩ | ⟨hf,u1,hu1,u2,hu2,hne,hs1,hs2⟩)
       · exact Or.inl h
       · exact Or.inr (Or.inl ⟨h1,hf,w,by simp,hs⟩)
       · exact Or.inr (Or.inl ⟨h1,hf',u,by simp [hu],hsu⟩)
       · have hne:w.tt≠u.tt:=fun e=>hnd.1 (List.mem_map.2 ⟨u,hu,e.symm⟩)
         exact Or.inr (Or.inr ⟨hf,w,by simp,u,by simp [hu],hne,hsw,hsu⟩)
       · exact Or.inr (Or.inr ⟨hf,u1,by simp [hu1],u2,by simp [hu2],hne,hs1,hs2⟩)
     · rintro (h | ⟨h1,hf,u,hu,hs⟩ | ⟨hf,u1,hu1,u2,hu2,hne,hs1,hs2⟩)
       · exact Or.inl (Or.inl h)
       · rcases List.mem_cons.1 hu with rfl | hu
         · exact Or.inl (Or.inr ⟨h1,hf,hs⟩)
         · exact Or.inr (Or.inl ⟨Or.inl h1,hf,u,hu,hs⟩)
       · rcases List.mem_cons.1 hu1 with e1 | hu1'
         · subst e1
           rcases List.mem_cons.1 hu2 with e2 | hu2'
           · subst e2;exact absurd rfl hne
           · exact Or.inr (Or.inl ⟨Or.inr ⟨hf,hs1⟩,hf,u2,hu2',hs2⟩)
         · rcases List.mem_cons.1 hu2 with e2 | hu2'
           · subst e2;exact Or.inr (Or.inl ⟨Or.inr ⟨hf,hs2⟩,hf,u1,hu1',hs1⟩)
           · exact Or.inr (Or.inr ⟨hf,u1,hu1',u2,hu2',hne,hs1,hs2⟩)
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
   @Bool.rec (fun _=>Bool) false
    (st (Nat.xor fm z2) fun uf =>
     @Bool.rec (fun _=>Bool)
      (i6 fm rest v (⟨1<<<t,uf⟩::acc) k)
      (i6 fm rest v acc k)
      (Nat.beq uf 0))
    (Nat.beq z1 fm)):=rfl
  obtain ⟨z1',z2',hsc,hz1,hz2⟩:=N5 fm t v haux hrep.1 0 0 (fun z1 z2 =>
   @Bool.rec (fun _=>Bool) false
    (st (Nat.xor fm z2) fun uf =>
     @Bool.rec (fun _=>Bool)
      (i6 fm rest v (⟨1<<<t,uf⟩::acc) k)
      (i6 fm rest v acc k)
      (Nat.beq uf 0))
    (Nat.beq z1 fm))
  simp only [hstep,hsc]
  have hz1_eq:z1'=fm:=by
   apply Nat.eq_of_testBit_eq;intro f
   cases hf:fm.testBit f
   · cases h:z1'.testBit f
     · rfl
     · have:=(hz1 f).1 h;simp [hf] at this
   · apply (hz1 f).2;right;refine ⟨hf,?_⟩
     obtain ⟨x,hxS,hsep⟩:=hcov t f ⟨ht,hf⟩
     obtain ⟨w,hw,rfl⟩:=hrep.mem.1 hxS
     exact ⟨w,hw,hsep⟩
  have hbeq:Nat.beq z1' fm=true:=hz1_eq▸Nat.beq_refl fm
  rw [bR,hbeq,Bool.cond_true,d9,bR]
  set uf:=Nat.xor fm z2' with huf
  have huf_bit:∀ f,uf.testBit f=true ↔ fm.testBit f=true/\∃ w∈S,Uq S w t f:=by
   intro f
   have hz2':z2'.testBit f=true ↔ fm.testBit f=true/\∃ w1∈S,∃ w2∈S,w1≠w2/\l9 w1 t f/\l9 w2 t f:=by
    rw [hz2];simp only [Nat.zero_testBit,Bool.false_eq_true,false_and,false_or]
    constructor
    · rintro ⟨hf,w1,hw1,w2,hw2,hne,hs1,hs2⟩
      exact ⟨hf,w1.tt,hrep.mem.2 ⟨w1,hw1,rfl⟩,w2.tt,hrep.mem.2 ⟨w2,hw2,rfl⟩,hne,hs1,hs2⟩
    · rintro ⟨hf,x1,hx1,x2,hx2,hne,hs1,hs2⟩
      obtain ⟨w1,hw1,rfl⟩:=hrep.mem.1 hx1
      obtain ⟨w2,hw2,rfl⟩:=hrep.mem.1 hx2
      exact ⟨hf,w1,hw1,w2,hw2,hne,hs1,hs2⟩
   change (fm^^^z2').testBit f=true ↔ _
   rw [Nat.testBit_xor]
   cases hf:fm.testBit f
   · simp only [Bool.false_xor]
     constructor
     · intro h;exact absurd ((hz2'.1 h).1) (by simp [hf])
     · rintro ⟨h,_⟩;exact absurd h (by simp)
   · simp only [Bool.true_xor,Bool.not_eq_true']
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
   ext x;simp only [Set.mem_union,Set.mem_singleton_iff,Set.mem_ofPred_eq,List.mem_cons]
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
   have huf0:uf=0:=Nat.eq_of_beq_eq_true h0
   simp only [Bool.cond_true]
   have hacc':H6 tm fm S (T0 ∪ {t}) acc:=by
    refine ⟨fun u hu=>?_,fun t' ht' w hw f hf huq=>?_⟩
    · obtain ⟨t',ht0,htm',htb,hspec⟩:=hacc.1 u hu
      exact ⟨t',Or.inl ht0,htm',htb,hspec⟩
    · rcases ht' with ht0 | rfl
      · exact hacc.2 t' ht0 w hw f hf huq
      · have:=(huf_bit f).2 ⟨hf,w,hw,huq⟩
        rw [huf0,Nat.zero_testBit] at this;simp at this
   obtain ⟨ufs,heq,hok⟩:=ih (T0 ∪ {t}) acc k hrest_bits hacc'
   exact ⟨ufs,heq,hunion▸hok⟩
  | false =>
   simp only [Bool.cond_false]
   have hacc':H6 tm fm S (T0 ∪ {t}) (⟨1<<<t,uf⟩::acc):=by
    refine ⟨fun u hu=>?_,fun t' ht' w hw f hf huq=>?_⟩
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨t,Or.inr rfl,ht,rfl,huf_bit⟩
      · obtain ⟨t',ht0,htm',htb,hspec⟩:=hacc.1 u hu
        exact ⟨t',Or.inl ht0,htm',htb,hspec⟩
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
  have hstep:l6 w.tt w.aux (u::us) x y k=@Bool.rec (fun _=>Bool)
   (st (Nat.land u.uf w.aux) fun uniq =>
    @Bool.rec (fun _=>Bool)
     (st (Nat.lor x u.tb) fun x'=>st (Nat.lor y uniq) fun y'=>l6 w.tt w.aux us x' y' k)
     (l6 w.tt w.aux us x y k)
     (Nat.beq uniq 0))
   (l6 w.tt w.aux us x y k)
   (Nat.beq (Nat.land w.tt u.tb) 0):=rfl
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
     · rintro (h | ⟨u',hu',htb',hsep⟩);exacts [Or.inl h,Or.inr ⟨u',by simp [hu'],htb',hsep⟩]
     · rintro (h | ⟨u',hu',htb',f,huf,hsep⟩)
       · exact Or.inl h
       · rcases List.mem_cons.1 hu' with rfl | hu'
         · rw [hutb,inj_shl] at htb';subst htb';exact absurd hsep.1 (by simp [hwt])
         · exact Or.inr ⟨u',hu',htb',f,huf,hsep⟩
   · rw [hy];constructor
     · rintro (h | ⟨u',hu',t',htb',huf,hsep⟩);exacts [Or.inl h,Or.inr ⟨u',by simp [hu'],t',htb',huf,hsep⟩]
     · rintro (h | ⟨u',hu',t',htb',huf,hsep⟩)
       · exact Or.inl h
       · rcases List.mem_cons.1 hu' with rfl | hu'
         · rw [hutb,inj_shl] at htb';subst htb';exact absurd hsep.1 (by simp [hwt])
         · exact Or.inr ⟨u',hu',t',htb',huf,hsep⟩
  | true =>
   simp only [Bool.not_true,Bool.cond_false,d9]
   set uniq:=Nat.land u.uf w.aux
   have huniq_bit:∀ f,uniq.testBit f=true ↔ u.uf.testBit f=true/\l9 w.tt tu f:=by
    intro f;change (u.uf&&&w.aux).testBit f=true ↔ _
    rw [Nat.testBit_and,haux,l8]
    simp only [Bool.and_eq_true,Bool.not_eq_true',l9,hwt,true_and]
    constructor
    · rintro ⟨h1,_,h3⟩;exact ⟨h1,h3⟩
    · rintro ⟨h1,h3⟩;exact ⟨h1,(huspec f).1 h1 |>.1,h3⟩
   cases h0:Nat.beq uniq 0 with
   | true =>
    have hu0:uniq=0:=Nat.eq_of_beq_eq_true h0
    simp only [Bool.cond_true]
    obtain ⟨x',y',heq,hx,hy⟩:=ih x y k hrest
    refine ⟨x',y',heq,fun t=>?_,fun f=>?_⟩
    · rw [hx];constructor
      · rintro (h | ⟨u',hu',htb',hsep⟩);exacts [Or.inl h,Or.inr ⟨u',by simp [hu'],htb',hsep⟩]
      · rintro (h | ⟨u',hu',htb',f,huf,hsep⟩)
        · exact Or.inl h
        · rcases List.mem_cons.1 hu' with rfl | hu'
          · rw [hutb,inj_shl] at htb';subst htb'
            have:=(huniq_bit f).2 ⟨huf,hsep⟩;rw [hu0,Nat.zero_testBit] at this;simp at this
          · exact Or.inr ⟨u',hu',htb',f,huf,hsep⟩
    · rw [hy];constructor
      · rintro (h | ⟨u',hu',t',htb',huf,hsep⟩);exacts [Or.inl h,Or.inr ⟨u',by simp [hu'],t',htb',huf,hsep⟩]
      · rintro (h | ⟨u',hu',t',htb',huf,hsep⟩)
        · exact Or.inl h
        · rcases List.mem_cons.1 hu' with rfl | hu'
          · rw [hutb,inj_shl] at htb';subst htb'
            have:=(huniq_bit f).2 ⟨huf,hsep⟩;rw [hu0,Nat.zero_testBit] at this;simp at this
          · exact Or.inr ⟨u',hu',t',htb',huf,hsep⟩
   | false =>
    have hne0:uniq≠0:=fun e=>by rw [e,Nat.beq_refl] at h0;simp at h0
    have hexF:∃ f,uniq.testBit f=true:=by
     by_contra hc;push Not at hc
     apply hne0;apply Nat.eq_of_testBit_eq;intro f
     rw [Nat.zero_testBit];cases h:uniq.testBit f
     · rfl
     · exact absurd h (hc f)
    simp only [Bool.cond_false]
    obtain ⟨x',y',heq,hx,hy⟩:=ih (Nat.lor x (1<<<tu)) (Nat.lor y uniq) k hrest
    refine ⟨x',y',heq,fun t=>?_,fun f=>?_⟩
    · rw [hx];change (x|||(1<<<tu)).testBit t=true\/_ ↔ _
      rw [Nat.testBit_or,Bool.or_eq_true,b9,decide_eq_true_eq]
      constructor
      · rintro ((h | rfl) | ⟨u',hu',htb',hsep⟩)
        · exact Or.inl h
        · obtain ⟨f,hf⟩:=hexF
          exact Or.inr ⟨u,by simp,hutb,f,(huniq_bit f).1 hf⟩
        · exact Or.inr ⟨u',by simp [hu'],htb',hsep⟩
      · rintro (h | ⟨u',hu',htb',f,huf,hsep⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.1 hu' with rfl | hu'
          · rw [hutb,inj_shl] at htb';exact Or.inl (Or.inr htb'.symm)
          · exact Or.inr ⟨u',hu',htb',f,huf,hsep⟩
    · rw [hy];change (y|||uniq).testBit f=true\/_ ↔ _
      rw [Nat.testBit_or,Bool.or_eq_true,huniq_bit]
      constructor
      · rintro ((h | ⟨huf,hsep⟩) | ⟨u',hu',t',htb',huf,hsep⟩)
        · exact Or.inl h
        · exact Or.inr ⟨u,by simp,tu,hutb,huf,hsep⟩
        · exact Or.inr ⟨u',by simp [hu'],t',htb',huf,hsep⟩
      · rintro (h | ⟨u',hu',t',htb',huf,hsep⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.1 hu' with rfl | hu'
          · rw [hutb,inj_shl] at htb';subst htb';exact Or.inl (Or.inr ⟨huf,hsep⟩)
          · exact Or.inr ⟨u',hu',t',htb',huf,hsep⟩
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
    · intro t;rw [hx];simp only [Nat.zero_testBit,Bool.false_eq_true,false_or]
      constructor
      · rintro ⟨u,hu,htb,f,huf,hsep⟩
        obtain ⟨t',_,htm',htb',hsp⟩:=hufs.1 u hu
        rw [htb',inj_shl] at htb;subst htb
        obtain ⟨hf,hz⟩:=(hsp f).1 huf
        exact ⟨f,⟨htm',hf⟩,huniq_w hz hsep⟩
      · rintro ⟨f,⟨ht,hf⟩,huq⟩
        obtain ⟨u,hu,htb,huf⟩:=hufs.2 t ht w.tt hw0.1 f hf huq
        exact ⟨u,hu,htb,f,huf,huq.1⟩
    · intro f;rw [hy];simp only [Nat.zero_testBit,Bool.false_eq_true,false_or]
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
lemma K4 {mz tm fm:ℕ} (hmz:mz < 2 ^ a8) (htm_eq:tm=Nat.land T mz) (hfm_eq:fm=Nat.xor mz tm) (mode:Bool) (hmode:mode=false) {v:List W} {S:Finset ℕ} (hrep:Rep v S) (haux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt) (hcov:∀ t f,TF tm fm t f->∃ w∈S,l9 w t f) (k:List X->Bool):∃ xs,N4 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) v k=k xs/\xs.map X.w=v/\∀ a∈xs,w7 tm fm S a:=by
 subst hmode
 have htm_lt:tm < 2 ^ a8:=by rw [htm_eq];exact lt_of_le_of_lt Nat.and_le_right hmz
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
lemma O7 (i:ℕ):(0xfffffffff:ℕ).testBit i=decide (i < 36):=by
 have heq:(0xfffffffff:ℕ)=2 ^ 36 - 1:=by decide
 rw [heq,Nat.testBit_two_pow_sub_one]
lemma unpack_lo36 {z1 z2:ℕ} (h1:z1 < 2 ^ 36):Nat.land (Nat.lor z1 (Nat.shiftLeft z2 36)) 0xfffffffff=z1:=by
 apply Nat.eq_of_testBit_eq;intro i
 change ((z1|||(z2<<<36))&&&0xfffffffff).testBit i=z1.testBit i
 rw [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,O7]
 by_cases hi:i < 36
 · have hge:¬ (36 ≤ i):=by omega
   simp [hi,hge]
 · have hge:36 ≤ i:=by omega
   have hz1:z1.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hge))
   simp [hi,hz1]
lemma unpack_hi36 {z1 z2:ℕ} (h1:z1 < 2 ^ 36):Nat.shiftRight (Nat.lor z1 (Nat.shiftLeft z2 36)) 36=z2:=by
 apply Nat.eq_of_testBit_eq;intro i
 change ((z1|||(z2<<<36))>>>36).testBit i=z2.testBit i
 rw [Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_shiftLeft]
 have hge:36 ≤ 36 + i:=by omega
 have hz1:z1.testBit (36 + i)=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hge))
 have hsub:36 + i - 36=i:=by omega
 simp [hz1,hge,hsub]
lemma t6 {a b n:ℕ} (hb:b < 2 ^ n):(a&&&b) < 2 ^ n :=
 lt_of_le_of_lt Nat.and_le_right hb
lemma auxOf_lt36 {mode:Bool} {dom tt:ℕ} (hd:dom < 2 ^ 36):c6 mode dom tt < 2 ^ 36:=by
 cases mode
 · change (dom^^^(tt&&&dom)) < 2 ^ 36
   exact Nat.xor_lt_two_pow hd (t6 hd)
 · change (tt&&&dom) < 2 ^ 36
   exact t6 hd
lemma N6 (fm tb:ℕ):∀ (v:List W),(∀ w∈v,∀ f,w.aux.testBit f=true->fm.testBit f=true)->∀ (k:ℕ->ℕ->Bool),o7 tb v fm fm k=k fm fm:=by
 intro v
 induction v with
 | nil=>intro _ _;rfl
 | cons w ws ih =>
  intro haux k
  have hws:∀ u∈ws,∀ f,u.aux.testBit f=true->fm.testBit f=true:=fun u hu=>haux u (by simp [hu])
  have hw:∀ f,w.aux.testBit f=true->fm.testBit f=true:=haux w (by simp)
  change @Bool.rec (fun _=>Bool)
   (st (Nat.lor fm (Nat.land fm w.aux)) fun z2' =>
    st (Nat.lor fm w.aux) fun z1'=>o7 tb ws z1' z2' k)
   (o7 tb ws fm fm k) (Nat.beq (Nat.land w.tt tb) 0)=k fm fm
  cases Nat.beq (Nat.land w.tt tb) 0 with
  | true=>exact ih hws k
  | false =>
   simp only [d9]
   have h1:Nat.lor fm w.aux=fm:=Nat.eq_of_testBit_eq fun f=>by
    change (fm|||w.aux).testBit f=fm.testBit f
    rw [Nat.testBit_or];cases h:w.aux.testBit f;simp;simp [hw f h]
   have h2:Nat.lor fm (Nat.land fm w.aux)=fm:=Nat.eq_of_testBit_eq fun f=>by
    change (fm|||(fm&&&w.aux)).testBit f=fm.testBit f
    rw [Nat.testBit_or,Nat.testBit_and];cases fm.testBit f <;> simp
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
    (stA (Nat.lor z2 (Nat.land z1 w.aux)) fun z2' =>
     @Bool.rec (fun _=>P2)
      (stA (Nat.lor z1 w.aux) fun z1'=>F2 fm tb ws z1' z2')
      ⟨fm,fm⟩
      (Nat.beq z2' fm))
    (F2 fm tb ws z1 z2) (Nat.beq (Nat.land w.tt tb) 0)=⟨z1',z2'⟩/\_
  cases hb:Nat.beq (Nat.land w.tt tb) 0 with
  | true =>
   obtain ⟨z1',z2',heq,hk⟩:=ih hws z1 z2 h1 h2
   refine ⟨z1',z2',heq,fun k=>?_⟩
   change @Bool.rec (fun _=>Bool) _ (o7 tb ws z1 z2 k) (Nat.beq (Nat.land w.tt tb) 0)=_
   rw [hb];exact hk k
  | false =>
   simp only [m5]
   have hz1':∀ f,(Nat.lor z1 w.aux).testBit f=true->fm.testBit f=true:=fun f hf=>by
    change (z1|||w.aux).testBit f=true at hf
    rw [Nat.testBit_or,Bool.or_eq_true] at hf;exact hf.elim (h1 f) (hw f)
   have hz2':∀ f,(Nat.lor z2 (Nat.land z1 w.aux)).testBit f=true->(Nat.lor z1 w.aux).testBit f=true:=fun f hf=>by
    change (z2|||(z1&&&w.aux)).testBit f=true at hf
    change (z1|||w.aux).testBit f=true
    simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at hf ⊢
    exact hf.elim (fun q=>Or.inl (h2 f q)) (fun q=>Or.inl q.1)
   cases hzeq:Nat.beq (Nat.lor z2 (Nat.land z1 w.aux)) fm with
   | true =>
    have h2eq:Nat.lor z2 (Nat.land z1 w.aux)=fm:=Nat.eq_of_beq_eq_true hzeq
    have h1eq:Nat.lor z1 w.aux=fm:=Nat.eq_of_testBit_eq fun f=>by
     cases hf:fm.testBit f
     · cases h':(Nat.lor z1 w.aux).testBit f;rfl;exact absurd (hz1' f h') (by simp [hf])
     · exact hz2' f (h2eq.symm▸hf)
    refine ⟨fm,fm,rfl,fun k=>?_⟩
    change @Bool.rec (fun _=>Bool)
     (st (Nat.lor z2 (Nat.land z1 w.aux)) fun z2' =>
      st (Nat.lor z1 w.aux) fun z1'=>o7 tb ws z1' z2' k)
     (o7 tb ws z1 z2 k) (Nat.beq (Nat.land w.tt tb) 0)=_
    rw [hb];simp only [d9,h1eq,h2eq];exact N6 fm tb ws hws k
   | false =>
    obtain ⟨z1',z2',heq,hk⟩:=ih hws (Nat.lor z1 w.aux) (Nat.lor z2 (Nat.land z1 w.aux)) hz1' hz2'
    refine ⟨z1',z2',heq,fun k=>?_⟩
    change @Bool.rec (fun _=>Bool)
     (st (Nat.lor z2 (Nat.land z1 w.aux)) fun z2' =>
      st (Nat.lor z1 w.aux) fun z1'=>o7 tb ws z1' z2' k)
     (o7 tb ws z1 z2 k) (Nat.beq (Nat.land w.tt tb) 0)=_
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
     (stA (Nat.xor fm z2) fun uf =>
      @Bool.rec (fun _=>Option (List UF))
       (r5 fm rest v (⟨tb,uf⟩::acc))
       (r5 fm rest v acc)
       (Nat.beq uf 0))
     (Nat.beq z1 fm))
    (F2 fm tb v 0 0)) =
   o7 tb v 0 0 fun z1 z2 =>
    @Bool.rec (fun _=>Bool)
     false
     (st (Nat.xor fm z2) fun uf =>
      @Bool.rec (fun _=>Bool)
       (i6 fm rest v (⟨tb,uf⟩::acc) k)
       (i6 fm rest v acc k)
       (Nat.beq uf 0))
     (Nat.beq z1 fm)
  rw [heq,hsc];dsimp only
  cases Nat.beq z1' fm with
  | false=>rfl
  | true =>
   simp only [m5,d9]
   cases Nat.beq (Nat.xor fm z2') 0 with
   | false=>exact ih (⟨tb,Nat.xor fm z2'⟩::acc) k
   | true=>exact ih acc k
lemma K5 (tt aux:ℕ):∀ (ufs:List UF) (x y:ℕ),∃ x' y',u8 tt aux ufs x y=⟨x',y'⟩/\∀ k,l6 tt aux ufs x y k=k x' y':=by
 intro ufs
 induction ufs with
 | nil=>intro x y;exact ⟨x,y,rfl,fun _=>rfl⟩
 | cons u us ih =>
  intro x y
  change ∃ x' y',
   @Bool.rec (fun _=>P2)
    (stA (Nat.land u.uf aux) fun uniq =>
     @Bool.rec (fun _=>P2)
      (stA (Nat.lor x u.tb) fun x'=>stA (Nat.lor y uniq) fun y'=>u8 tt aux us x' y')
      (u8 tt aux us x y)
      (Nat.beq uniq 0))
    (u8 tt aux us x y) (Nat.beq (Nat.land tt u.tb) 0)=⟨x',y'⟩/\_
  cases hb:Nat.beq (Nat.land tt u.tb) 0 with
  | true =>
   obtain ⟨x',y',heq,hk⟩:=ih x y
   refine ⟨x',y',heq,fun k=>?_⟩
   change @Bool.rec (fun _=>Bool) _ (l6 tt aux us x y k) (Nat.beq (Nat.land tt u.tb) 0)=_
   rw [hb];exact hk k
  | false =>
   simp only [m5]
   cases hu:Nat.beq (Nat.land u.uf aux) 0 with
   | true =>
    obtain ⟨x',y',heq,hk⟩:=ih x y
    refine ⟨x',y',heq,fun k=>?_⟩
    change @Bool.rec (fun _=>Bool)
     (st (Nat.land u.uf aux) fun uniq =>
      @Bool.rec (fun _=>Bool) _ (l6 tt aux us x y k) (Nat.beq uniq 0))
     _ (Nat.beq (Nat.land tt u.tb) 0)=_
    rw [hb];simp only [d9,hu];exact hk k
   | false =>
    obtain ⟨x',y',heq,hk⟩:=ih (Nat.lor x u.tb) (Nat.lor y (Nat.land u.uf aux))
    refine ⟨x',y',heq,fun k=>?_⟩
    change @Bool.rec (fun _=>Bool)
     (st (Nat.land u.uf aux) fun uniq =>
      @Bool.rec (fun _=>Bool)
       (st (Nat.lor x u.tb) fun x'=>st (Nat.lor y uniq) fun y'=>l6 tt aux us x' y' k)
       _ (Nat.beq uniq 0))
     _ (Nat.beq (Nat.land tt u.tb) 0)=_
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
lemma j0 {mz tm fm:ℕ} (hmz:mz < 2 ^ a8) (htm_eq:tm=Nat.land T mz) (hfm_eq:fm=Nat.xor mz tm) (mode:Bool) (hmode:mode=false) {v:List W} {S:Finset ℕ} (hrep:Rep v S) (haux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt) (hcov:∀ t f,TF tm fm t f->∃ w∈S,l9 w t f) (k:List X->Bool):∃ xs,i7 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) v k=k xs/\xs.map X.w=v/\∀ a∈xs,w7 tm fm S a:=by
 subst hmode
 obtain ⟨xs,heq,hmap,hok⟩:=K4 hmz htm_eq hfm_eq false rfl hrep haux hcov k
 refine ⟨xs,?_,hmap,hok⟩
 rw [← heq]
 simp only [i7,N4,Bool.cond_false]
 have haux_sub:∀ w∈v,∀ f,w.aux.testBit f=true->fm.testBit f=true:=fun w hw f hf=>by
  rw [haux w hw,l8] at hf;simp only [Bool.cond_false,Bool.and_eq_true] at hf;exact hf.1
 have heq1:=I1 fm v haux_sub (a6 tm) [] (fun ufs=>B3 ufs v k)
 rw [← heq1]
 cases r5 fm (a6 tm) v [] with
 | none=>rfl
 | some ufs=>dsimp only;exact T4 ufs v k
lemma n6 {tm fm:ℕ} {S:Finset ℕ} {a b:X} (ha:w7 tm fm S a) (hb:w7 tm fm S b) (h:j8 a b=true):Ht tm fm S a.w.tt b.w.tt:=by
 unfold j8 at h;rw [bR,bR] at h
 cases hx:Nat.beq (Nat.land a.x b.x) 0
 · rw [hx,Bool.cond_false] at h
   cases hy:Nat.beq (Nat.land a.y b.y) 0
   · have hnx:a.x&&&b.x≠0:=fun e=>by rw [nl,e,Nat.beq_refl] at hx;simp at hx
     have hny:a.y&&&b.y≠0:=fun e=>by rw [nl,e,Nat.beq_refl] at hy;simp at hy
     have hexX:∃ t,(a.x&&&b.x).testBit t=true:=by
      by_contra hc;push Not at hc;apply hnx;apply Nat.eq_of_testBit_eq;intro t
      rw [Nat.zero_testBit];cases h':(a.x&&&b.x).testBit t
      · rfl
      · exact absurd h' (hc t)
     have hexY:∃ f,(a.y&&&b.y).testBit f=true:=by
      by_contra hc;push Not at hc;apply hny;apply Nat.eq_of_testBit_eq;intro f
      rw [Nat.zero_testBit];cases h':(a.y&&&b.y).testBit f
      · rfl
      · exact absurd h' (hc f)
     obtain ⟨t,ht⟩:=hexX;rw [Nat.testBit_and,Bool.and_eq_true] at ht
     obtain ⟨f1,tf1,u1⟩:=(ha.1 t).1 ht.1
     obtain ⟨f2,tf2,u2⟩:=(hb.1 t).1 ht.2
     obtain ⟨f,hf⟩:=hexY;rw [Nat.testBit_and,Bool.and_eq_true] at hf
     obtain ⟨t1,tf3,u3⟩:=(ha.2 f).1 hf.1
     obtain ⟨t2,tf4,u4⟩:=(hb.2 f).1 hf.2
     exact ⟨⟨t,f1,f2,tf1,tf2,u1,u2⟩,⟨f,t1,t2,tf3,tf4,u3,u4⟩⟩
   · rw [hy] at h;simp at h
 · rw [hx] at h;simp at h
lemma l4 (a b:X):j8 a b=j8 b a:=by
 unfold j8;simp only [nl,Nat.and_comm]
lemma M4 {tm fm:ℕ} {S:Finset ℕ} {a:X} (ha:w7 tm fm S a) (hne:a.x≠0):j8 a a=true:=by
 have hexX:∃ t,a.x.testBit t=true:=by
  by_contra hc;push Not at hc;apply hne;apply Nat.eq_of_testBit_eq;intro t
  rw [Nat.zero_testBit];cases h:a.x.testBit t
  · rfl
  · exact absurd h (hc t)
 obtain ⟨t,ht⟩:=hexX
 obtain ⟨f,tf,hu⟩:=(ha.1 t).1 ht
 have hf:a.y.testBit f=true:=(ha.2 f).2 ⟨t,tf,hu⟩
 have hny:a.y≠0:=fun e=>by rw [e,Nat.zero_testBit] at hf;simp at hf
 have hx0:Nat.beq (Nat.land a.x a.x) 0=false:=by
  cases h:Nat.beq (Nat.land a.x a.x) 0
  · rfl
  · have:=Nat.eq_of_beq_eq_true h;change a.x&&&a.x=0 at this;rw [Nat.and_self] at this;exact absurd this hne
 have hy0:Nat.beq (Nat.land a.y a.y) 0=false:=by
  cases h:Nat.beq (Nat.land a.y a.y) 0
  · rfl
  · have:=Nat.eq_of_beq_eq_true h;change a.y&&&a.y=0 at this;rw [Nat.and_self] at this;exact absurd this hny
 unfold j8;rw [bR,bR,hx0,hy0];rfl
lemma v9 {f:X} {m:List X} (h:∀ e∈m,j8 f e=false):g3 f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>
  change (@Bool.rec (fun _=>Bool) (g3 f m) true (j8 f e))=false
  rw [bR,h e (by simp),Bool.cond_false]
  exact ih fun e' he'=>h e' (by simp [he'])
lemma j7 {f:X} {m:List X}:g3 f m=true ↔ ∃ e∈m,j8 f e=true:=by
 induction m with
 | nil=>simp [g3]
 | cons e m ih =>
  change (@Bool.rec (fun _=>Bool) (g3 f m) true (j8 f e))=true ↔ _
  rw [bR]
  cases h:j8 f e <;> simp [ih,h]
lemma N7 {xs:List X}:∀ {m:List X},xs.Pairwise (fun a b=>a.x≠0->b.x≠0->j8 b a=false)->(∀ a∈xs,a.x≠0->∀ e∈m,j8 a e=false)->S9 xs m=false:=by
 induction xs with
 | nil=>intros;rfl
 | cons f xs ih =>
  intro m hp hm
  rw [List.pairwise_cons] at hp
  change (@Bool.rec (fun _=>Bool)
   (@Bool.rec (fun _=>Bool) (S9 xs (f::m)) true (g3 f m))
   (S9 xs m) (Nat.beq f.x 0))=false
  rw [bR]
  cases h0:Nat.beq f.x 0 with
  | true=>exact ih hp.2 fun a ha=>hm a (by simp [ha])
  | false =>
   have hne:f.x≠0:=fun e=>by rw [e,Nat.beq_refl] at h0;simp at h0
   simp only [Bool.cond_false,v9 (hm f (by simp) hne)]
   refine ih hp.2 fun a ha ha0 e he=>?_
   rcases List.mem_cons.1 he with rfl | he
   · exact hp.1 a ha hne ha0
   · exact hm a (by simp [ha]) ha0 e he
lemma a7 {x y:List X} {e:X}:e∈b4 x y ↔ e∈x\/e∈y:=by
 induction x with
 | nil=>simp [b4]
 | cons a x ih=>change e∈a::b4 x y ↔ _;simp only [List.mem_cons,ih,or_assoc]
lemma k9 {α β:Type} {f:α->β} {L:List α} (h:(L.map f).Nodup):∀ a∈L,∀ b∈L,f a=f b->a=b:=by
 induction L with
 | nil=>simp
 | cons x xs ih =>
  rw [List.map_cons,List.nodup_cons] at h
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
  rw [List.nodup_cons] at hx
  change (a::b4 x y).Nodup
  rw [List.nodup_cons]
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
def o9 (r:List X):Prop :=
 ∃ w1 w2 w3 w4,w1∈r/\w2∈r/\w3∈r/\w4∈r /\
  w1.x≠0/\w2.x≠0/\w3.x≠0/\w4.x≠0 /\
  j8 w1 w2=true/\j8 w3 w4=true /\
  w1.w.tt≠w2.w.tt/\w3.w.tt≠w4.w.tt /\
  w1.w.tt≠w3.w.tt/\w1.w.tt≠w4.w.tt/\w2.w.tt≠w3.w.tt/\w2.w.tt≠w4.w.tt
lemma O9 (f:X) (m:List X):∀ k,B8 f m k=k (m.filter (j8 f)):=by
 induction m with
 | nil=>intro k;rfl
 | cons e m ih =>
  intro k
  change (@Bool.rec (fun _=>Bool) (B8 f m k) (B8 f m (fun r=>k (e::r))) (j8 f e))=_
  rw [bR,ih,ih,List.filter_cons]
  cases j8 f e <;> rfl
lemma P3 {m:List X} (hp:m.Pairwise (fun a b=>j8 a b=false)):X8 m=false:=by
 induction m with
 | nil=>rfl
 | cons f t ih =>
  rw [List.pairwise_cons] at hp
  cases t with
  | nil=>rfl
  | cons f1 t1 =>
   change (@Bool.rec (fun _=>Bool) (X8 (f1::t1)) true (g3 f (f1::t1)))=false
   rw [bR,v9 hp.1,Bool.cond_false]
   exact ih hp.2
lemma hasK3_false {col:X->ℕ} {c0:ℕ} (hc0:c0 < 3):∀ {m:List X},(∀ a∈m,col a < 3/\col a≠c0)->m.Pairwise (fun a b=>j8 a b=true->col a≠col b)->za6 m=false:=by
 intro m
 induction m with
 | nil=>intros;rfl
 | cons f t ih =>
  intro hc hpw
  rw [List.pairwise_cons] at hpw
  have hc_t:∀ x∈t,col x < 3/\col x≠c0:=fun x hx=>hc x (by simp [hx])
  have hcf:=hc f (by simp)
  cases t with
  | nil=>rfl
  | cons f1 t1 =>
   cases t1 with
   | nil=>rfl
   | cons f2 t2 =>
    change (@Bool.rec (fun _=>Bool) (za6 (f1::f2::t2)) true (B8 f (f1::f2::t2) X8))=false
    have ha:X8 ((f1::f2::t2).filter (j8 f))=false:=by
     refine P3 ((hpw.2.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb hab=>?_)
     have ha':=List.mem_filter.1 ha
     have hb':=List.mem_filter.1 hb
     have hca:=hc_t a ha'.1
     have hcb:=hc_t b hb'.1
     have hfa:col f≠col a:=hpw.1 a ha'.1 ha'.2
     have hfb:col f≠col b:=hpw.1 b hb'.1 hb'.2
     cases hh:j8 a b with
     | false=>rfl
     | true=>have:=hab hh;omega
    rw [bR,O9,ha,Bool.cond_false]
    exact ih hc_t hpw.2
lemma b7 {mz tm:ℕ} (htm:tm=T&&&mz) {f:ℕ} (hf:(mz^^^tm).testBit f=true):tm.testBit f=false:=by
 rw [Nat.testBit_xor] at hf
 cases h:tm.testBit f
 · rfl
 · have hmz:mz.testBit f=true:=by rw [htm,Nat.testBit_and,Bool.and_eq_true] at h;exact h.2
   rw [hmz,h] at hf;simp at hf
def NK (R:ℕ->ℕ) (m tg k':ℕ) (S:Finset ℕ):Prop :=
 ∀ d a b S1 k0,k'=k0 + 1->Bi R d a b S S1->Live R m tg k0 S1->S1.card < S.card
lemma zb7 {mz tm fm k':ℕ} (htm:tm=T&&&mz) (hfm:fm=mz^^^tm) {v:List W} {xs:List X} {S:Finset ℕ} (hrep:Rep v S) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (hm:Min R mz tm k' S) (hx:k' ≤ S.card) (htwo:o9 xs):NK R mz tm k' S:=by
 have hfm_f:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf =>
  b7 htm (hfm▸hf)
 have hmemS:∀ a∈xs,a.w.tt∈S:=fun a ha =>
  hrep.mem.2 ⟨a.w,hmap▸List.mem_map_of_mem ha,rfl⟩
 obtain ⟨w1,w2,w3,w4,hw1,hw2,hw3,hw4,_,_,_,_,hh12,hh34,n12,n34,n13,n14,n23,n24⟩:=htwo
 have av:∀ a:ℕ,a∈S->∃ p q:ℕ,p∈S/\q∈S/\p≠q/\p≠a/\q≠a/\Ht tm fm S p q:=by
  intro a _
  by_cases h1:a=w1.w.tt\/a=w2.w.tt
  · have ha3:w3.w.tt≠a:=by rcases h1 with rfl | rfl;exacts [n13.symm,n23.symm]
    have ha4:w4.w.tt≠a:=by rcases h1 with rfl | rfl;exacts [n14.symm,n24.symm]
    exact ⟨w3.w.tt,w4.w.tt,hmemS w3 hw3,hmemS w4 hw4,n34,ha3,ha4,n6 (hxok w3 hw3) (hxok w4 hw4) hh34⟩
  · push Not at h1
    exact ⟨w1.w.tt,w2.w.tt,hmemS w1 hw1,hmemS w2 hw2,n12,h1.1.symm,h1.2.symm,n6 (hxok w1 hw1) (hxok w2 hw2) hh12⟩
 have kb:∀ d a b S1 k0,k'=k0 + 1->Bi R d a b S S1->Live R mz tm k0 S1 ->
  ∀ U,S=insert a (insert b U)->S1=insert (op d a b) U->a∈U->b∉U->False:=by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
  have hfS:op d a b∉insert a (insert b U):=fun h=>hb.fresh hl hm.2 (k8 _ _ (by simpa using h))
  have hf:op d a b∉U:=fun h=>hfS (by simp [h])
  have eS:insert a (insert b U)=insert b U:=Finset.insert_eq_of_mem (by simp [ha])
  obtain ⟨x,f,h1,h2,h3⟩:=Q4 (fun _ h=>h) hfm_f hl (hb.min hl hm.2).2
  rw [Finset.card_insert_of_notMem hf] at h1
  rw [eS,Finset.card_insert_of_notMem hbU] at hx
  obtain ⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=av a (by simp)
  have mapU:∀ {u t0 f0},u≠a->TF tm fm t0 f0->Uq (insert a (insert b U)) u t0 f0 ->
   Uq (insert (op d a b) U) (if u=b then op d a b else u) t0 f0:=by
   intro u t0 f0 hua htf hu
   have hres:=X6 htf.1 (hfm_f f0 htf.2) hl (fun e=>absurd e hua) (fun _=>hbU) hu
   have eif:(if u=a\/u=b then op d a b else u)=(if u=b then op d a b else u):=by
    by_cases hub:u=b <;> simp [hua,hub]
   rwa [eif] at hres
  have hht':Ht tm fm (insert (op d a b) U) (if p=b then op d a b else p) (if q=b then op d a b else q):=by
   obtain ⟨⟨t,f1,f2,tf1,tf2,u1,u2⟩,⟨f0,t1,t2,tf3,tf4,u3,u4⟩⟩:=hh
   exact ⟨⟨t,f1,f2,tf1,tf2,mapU hpa tf1 u1,mapU hqa tf2 u2⟩,
    ⟨f0,t1,t2,tf3,tf4,mapU hpa tf3 u3,mapU hqa tf4 u4⟩⟩
  have mp:(if p=b then op d a b else p)∈insert (op d a b) U:=by
   rw [eS,Finset.mem_insert] at hp;split_ifs with hpb
   · simp
   · exact Finset.mem_insert_of_mem (hp.resolve_left hpb)
  have mq:(if q=b then op d a b else q)∈insert (op d a b) U:=by
   rw [eS,Finset.mem_insert] at hq;split_ifs with hqb
   · simp
   · exact Finset.mem_insert_of_mem (hq.resolve_left hqb)
  have hne:(if p=b then op d a b else p)≠(if q=b then op d a b else q):=by
   rw [eS,Finset.mem_insert] at hp hq
   split_ifs with r s s
   · exact absurd (r.trans s.symm) hpq
   · intro e;exact hf (e▸hq.resolve_left s)
   · intro e;exact hf (e.symm▸hp.resolve_left r)
   · exact hpq
  have k1:=h3 _ mp _ mq hne hht';have c1:=h2 _ mp;have c2:=h2 _ mq;omega
 intro d a b S1 k0 hk' hb hl
 by_contra hc
 obtain ⟨hab,U,e1,e2,_⟩:=id hb
 have hfS:op d a b∉S:=fun h=>hb.fresh hl (by rw [← hk'];exact hm.2) (k8 _ _ (by simpa using h))
 have hf:op d a b∉U:=fun h=>hfS (by rw [e1];simp [h])
 have hs1:=(hb.min hl (by rw [← hk'];exact hm.2)).size
 have hcS1:S1.card=U.card + 1:=by rw [e2,Finset.card_insert_of_notMem hf]
 by_cases ha:a∈U
 · by_cases hbU:b∈U
   · have:S=U:=by rw [e1,Finset.insert_eq_of_mem hbU,Finset.insert_eq_of_mem ha]
     rw [this] at hx;omega
   · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
 · by_cases hbU:b∈U
   · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1,Finset.insert_comm]) (by rw [e2,o0]) hbU ha
   · have:S.card=U.card + 2:=by rw [e1,Finset.card_insert_of_notMem (by simp [hab,ha]),Finset.card_insert_of_notMem hbU]
     omega
def b6 (tm fm:ℕ) (S:Finset ℕ) (x:ℕ):Prop :=
 ∃ p q,p∈S/\q∈S/\p≠q/\p≠x/\q≠x/\Ht tm fm S p q
def A2 (tm fm:ℕ) (S:Finset ℕ) (x y:ℕ):Prop :=
 ∃ p q,p∈S/\q∈S/\p≠q/\p≠x/\q≠x/\p≠y/\q≠y/\Ht tm fm S p q
lemma M2 {mz tm fm k0:ℕ} (htm:tm=T&&&mz) (hfm:fm=mz^^^tm) {d:Bool} {a b:ℕ} {S S1:Finset ℕ} (hm:Min R mz tm (k0 + 1) S) (hb:Bi R d a b S S1) (hl:Live R mz tm k0 S1) (hcard:S.card=k0 + 1) (haS1:a∈S1) (hbS1:b∉S1) (hav:b6 tm fm S a):False:=by
 have hfm_f:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>b7 htm (hfm▸hf)
 obtain ⟨hab,U,e1,e2,_⟩:=id hb
 have hfS:op d a b∉S:=fun h=>hb.fresh hl hm.2 (k8 _ _ (by simpa using h))
 have hf:op d a b∉U:=fun h=>hfS (by rw [e1];simp [h])
 have hba:op d a b≠a:=fun e=>hfS (by rw [e,e1];simp)
 have haU:a∈U:=by rw [e2,Finset.mem_insert] at haS1;exact haS1.resolve_left hba.symm
 have hbU:b∉U:=fun h=>hbS1 (by rw [e2];simp [h])
 have eS:S=insert b U:=by rw [e1,Finset.insert_comm,Finset.insert_eq_of_mem haU]
 obtain ⟨x,f,h1,h2,h3⟩:=Q4 (fun _ h=>h) hfm_f hl (hb.min hl hm.2).2
 rw [e2,Finset.card_insert_of_notMem hf] at h1
 rw [eS,Finset.card_insert_of_notMem hbU] at hcard
 obtain ⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=hav
 have mapU:∀ {u t0 f0},u≠a->TF tm fm t0 f0->Uq (insert a (insert b U)) u t0 f0 ->
  Uq (insert (op d a b) U) (if u=b then op d a b else u) t0 f0:=by
  intro u t0 f0 hua htf hu
  have hres:=X6 htf.1 (hfm_f f0 htf.2) (e2▸hl) (fun e=>absurd e hua) (fun _=>hbU) hu
  have eif:(if u=a\/u=b then op d a b else u)=(if u=b then op d a b else u):=by
   by_cases hub:u=b <;> simp [hua,hub]
  rwa [eif] at hres
 have hht':Ht tm fm S1 (if p=b then op d a b else p) (if q=b then op d a b else q):=by
  rw [e2];rw [e1] at hh
  obtain ⟨⟨t,f1,f2,tf1,tf2,u1,u2⟩,⟨f0,t1,t2,tf3,tf4,u3,u4⟩⟩:=hh
  exact ⟨⟨t,f1,f2,tf1,tf2,mapU hpa tf1 u1,mapU hqa tf2 u2⟩,
   ⟨f0,t1,t2,tf3,tf4,mapU hpa tf3 u3,mapU hqa tf4 u4⟩⟩
 have mp:(if p=b then op d a b else p)∈S1:=by
  rw [e2];rw [eS,Finset.mem_insert] at hp;split_ifs with hpb
  · simp
  · exact Finset.mem_insert_of_mem (hp.resolve_left hpb)
 have mq:(if q=b then op d a b else q)∈S1:=by
  rw [e2];rw [eS,Finset.mem_insert] at hq;split_ifs with hqb
  · simp
  · exact Finset.mem_insert_of_mem (hq.resolve_left hqb)
 have hne:(if p=b then op d a b else p)≠(if q=b then op d a b else q):=by
  rw [eS,Finset.mem_insert] at hp hq
  split_ifs with r s s
  · exact absurd (r.trans s.symm) hpq
  · intro e;exact hf (e▸hq.resolve_left s)
  · intro e;exact hf (e.symm▸hp.resolve_left r)
  · exact hpq
 have k1:=h3 _ mp _ mq hne hht';have c1:=h2 _ mp;have c2:=h2 _ mq;omega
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
  change (@Bool.rec (fun _=>ℕ) (Nat.lor e.w.aux (b5 (1<<<t) es)) (b5 (1<<<t) es)
   (Nat.beq (Nat.land e.w.tt (1<<<t)) 0)).testBit f=true ↔ _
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
   rw [Nat.testBit_or,Bool.or_eq_true,haux_e,l8,ih']
   simp only [Bool.and_eq_true,Bool.not_eq_true']
   constructor
   · rintro (⟨hf,hef⟩ | ⟨hf,e',he',hs⟩)
     · exact ⟨hf,e,by simp,het,hef⟩
     · exact ⟨hf,e',by simp [he'],hs⟩
   · rintro ⟨hf,e',he',hs⟩
     rcases List.mem_cons.1 he' with rfl | he'
     · exact Or.inl ⟨hf,hs.2⟩
     · exact Or.inr ⟨hf,e',he',hs⟩
lemma P9 {l:List X} {t:ℕ}:(Q0 l).testBit t=true ↔ ∃ e∈l,e.x.testBit t=true:=by
 induction l with
 | nil=>simp [Q0]
 | cons e es ih =>
  change (e.x|||Q0 es).testBit t=true ↔ _
  rw [Nat.testBit_or,Bool.or_eq_true,ih]
  simp
lemma P7 {l:List X} {f:ℕ}:(P8 l).testBit f=true ↔ ∃ e∈l,e.y.testBit f=true:=by
 induction l with
 | nil=>simp [P8]
 | cons e es ih =>
  change (e.y|||P8 es).testBit f=true ↔ _
  rw [Nat.testBit_or,Bool.or_eq_true,ih]
  simp
lemma m4 (a b i:ℕ):(Nat.xor a (Nat.land a b)).testBit i=(a.testBit i && !b.testBit i):=by
 change (a^^^(a&&&b)).testBit i=_
 rw [Nat.testBit_xor,Nat.testBit_and]
 cases a.testBit i <;> cases b.testBit i <;> rfl
lemma k6 {a:ℕ} (h:a≠0):∃ i,a.testBit i=true:=by
 by_contra hc
 push_neg at hc
 exact h (Nat.eq_of_testBit_eq fun i=>by rw [Nat.zero_testBit];cases hi:a.testBit i with | false=>rfl | true=>exact absurd hi (hc i))
lemma v4 {a b:ℕ} (h:∀ i,a.testBit i=true->b.testBit i=true):Nat.beq (Nat.land a b) a=true:=by
 have heq:Nat.land a b=a:=Nat.eq_of_testBit_eq fun i=>by
  change (a&&&b).testBit i=a.testBit i
  rw [Nat.testBit_and]
  cases hi:a.testBit i with
  | false=>simp
  | true=>simp [h i hi]
 rw [heq];exact Nat.beq_refl a
lemma w9 (a:ℕ) (xs:List X):(∀ e∈(d7 a xs).1,e∈xs/\e.w.tt=a)/\(∀ e∈(d7 a xs).2,e∈xs/\e.w.tt≠a)/\(∀ e∈xs,e.w.tt=a->e∈(d7 a xs).1)/\(∀ e∈xs,e.w.tt≠a->e∈(d7 a xs).2)/\((d7 a xs).2.map (fun e=>e.w.tt)).Sublist (xs.map (fun e=>e.w.tt)):=by
 induction xs with
 | nil=>simp [d7]
 | cons e rest ih =>
  obtain ⟨h1,h2,h3,h4,h5⟩:=ih
  have hsp:d7 a (e::rest)=@Bool.rec (fun _=>List X×List X) ((d7 a rest).1,e::(d7 a rest).2) (e::(d7 a rest).1,(d7 a rest).2) (Nat.beq e.w.tt a):=rfl
  rw [hsp]
  cases hq:Nat.beq e.w.tt a with
  | true =>
   have heq:=Nat.eq_of_beq_eq_true hq
   dsimp only
   refine ⟨fun u hu=>?_,fun u hu=>?_,fun u hu hua=>?_,fun u hu hua=>?_,by simp only [List.map_cons];exact List.Sublist.cons _ h5⟩
   · rcases List.mem_cons.1 hu with rfl | hu;exact ⟨by simp,heq⟩;exact ⟨by simp [(h1 u hu).1],(h1 u hu).2⟩
   · exact ⟨by simp [(h2 u hu).1],(h2 u hu).2⟩
   · rcases List.mem_cons.1 hu with rfl | hu;simp;exact List.mem_cons_of_mem _ (h3 u hu hua)
   · rcases List.mem_cons.1 hu with rfl | hu;exact absurd heq hua;exact h4 u hu hua
  | false =>
   have hne:e.w.tt≠a:=fun h=>by rw [h,Nat.beq_refl] at hq;simp at hq
   dsimp only
   refine ⟨fun u hu=>?_,fun u hu=>?_,fun u hu hua=>?_,fun u hu hua=>?_,by simp only [List.map_cons];exact List.Sublist.cons_cons _ h5⟩
   · exact ⟨by simp [(h1 u hu).1],(h1 u hu).2⟩
   · rcases List.mem_cons.1 hu with rfl | hu;exact ⟨by simp,hne⟩;exact ⟨by simp [(h2 u hu).1],(h2 u hu).2⟩
   · rcases List.mem_cons.1 hu with rfl | hu;exact absurd hua hne;exact h3 u hu hua
   · rcases List.mem_cons.1 hu with rfl | hu;simp;exact List.mem_cons_of_mem _ (h4 u hu hua)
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
   have heq:=Nat.eq_of_beq_eq_true ha
   dsimp only
   refine ⟨fun u hu=>?_,fun u hu=>?_,fun u hu huab=>?_,fun u hu hua hub=>?_,by simp only [List.map_cons];exact List.Sublist.cons _ h5⟩
   · rcases List.mem_cons.1 hu with rfl | hu;exact ⟨by simp,Or.inl heq⟩;exact ⟨by simp [(h1 u hu).1],(h1 u hu).2⟩
   · exact ⟨by simp [(h2 u hu).1],(h2 u hu).2⟩
   · rcases List.mem_cons.1 hu with rfl | hu;simp;exact List.mem_cons_of_mem _ (h3 u hu huab)
   · rcases List.mem_cons.1 hu with rfl | hu;exact absurd heq hua;exact h4 u hu hua hub
  | false =>
   have hnea:e.w.tt≠a:=fun h=>by rw [h,Nat.beq_refl] at ha;simp at ha
   dsimp only
   cases hb:Nat.beq e.w.tt b with
   | true =>
    have heq:=Nat.eq_of_beq_eq_true hb
    dsimp only
    refine ⟨fun u hu=>?_,fun u hu=>?_,fun u hu huab=>?_,fun u hu hua hub=>?_,by simp only [List.map_cons];exact List.Sublist.cons _ h5⟩
    · rcases List.mem_cons.1 hu with rfl | hu;exact ⟨by simp,Or.inr heq⟩;exact ⟨by simp [(h1 u hu).1],(h1 u hu).2⟩
    · exact ⟨by simp [(h2 u hu).1],(h2 u hu).2⟩
    · rcases List.mem_cons.1 hu with rfl | hu;simp;exact List.mem_cons_of_mem _ (h3 u hu huab)
    · rcases List.mem_cons.1 hu with rfl | hu;exact absurd heq hub;exact h4 u hu hua hub
   | false =>
    have hneb:e.w.tt≠b:=fun h=>by rw [h,Nat.beq_refl] at hb;simp at hb
    dsimp only
    refine ⟨fun u hu=>?_,fun u hu=>?_,fun u hu huab=>?_,fun u hu hua hub=>?_,by simp only [List.map_cons];exact List.Sublist.cons_cons _ h5⟩
    · exact ⟨by simp [(h1 u hu).1],(h1 u hu).2⟩
    · rcases List.mem_cons.1 hu with rfl | hu;exact ⟨by simp,hnea,hneb⟩;exact ⟨by simp [(h2 u hu).1],(h2 u hu).2⟩
    · rcases List.mem_cons.1 hu with rfl | hu;exact huab.elim (fun h=>absurd h hnea) (fun h=>absurd h hneb);exact h3 u hu huab
    · rcases List.mem_cons.1 hu with rfl | hu;simp;exact List.mem_cons_of_mem _ (h4 u hu hua hub)
lemma g5 {tm fm:ℕ} {S:Finset ℕ} {j hi:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hKS:KS tm fm S j f env c Pi) (hhi:1 ≤ hi) {Xm Ym:ℕ} {cov:List X} (haux:∀ e∈cov,e.w.aux=c6 false fm e.w.tt) (hX:∀ t,Xm.testBit t=true->tm.testBit t=true/\∃ i,Pi hi t i) (hY:∀ i,Ym.testBit i=true->fm.testBit i=true/\∃ t,Pi hi t i) (hcov:∀ y∈S,1 ≤ c y->c y ≤ hi->∃ e∈cov,e.w.tt=y):e7 (a6 tm) Xm Ym cov=true:=by
 unfold e7;rw [bR]
 cases Nat.beq Xm 0 with
 | true=>rfl
 | false =>
  simp only [Bool.cond_false]
  have aux:∀ bs:List ℕ,(∀ b∈bs,∃ t,b=1<<<t) ->
   @List.rec _ (fun _=>Bool) true
    (fun tb _ ih=>@Bool.rec (fun _=>Bool)
     (@Bool.rec (fun _=>Bool) false ih (Nat.beq (Nat.land Ym (b5 tb cov)) Ym))
     ih (Nat.beq (Nat.land Xm tb) 0)) bs=true:=by
   intro bs hbs
   induction bs with
   | nil=>rfl
   | cons tb rest ih =>
    obtain ⟨t,rfl⟩:=hbs tb (by simp)
    change @Bool.rec (fun _=>Bool)
     (@Bool.rec (fun _=>Bool) false _ (Nat.beq (Nat.land Ym (b5 (1<<<t) cov)) Ym))
     _ (Nat.beq (Nat.land Xm (1<<<t)) 0)=true
    rw [d6]
    cases hxt:Xm.testBit t with
    | false=>exact ih fun b hb=>hbs b (by simp [hb])
    | true =>
     have heq:Nat.land Ym (b5 (1<<<t) cov)=Ym:=by
      apply Nat.eq_of_testBit_eq;intro i
      change (Ym&&&b5 (1<<<t) cov).testBit i=Ym.testBit i
      rw [Nat.testBit_and]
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
     rw [heq,Nat.beq_refl];exact ih fun b hb=>hbs b (by simp [hb])
  exact aux (a6 tm) fun b hb=>by obtain ⟨t,_,_,rfl⟩:=(t5 tm b).1 hb;exact ⟨t,rfl⟩
lemma f8 {tm fm:ℕ} {S:Finset ℕ} {j n:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hKS:KS tm fm S j f env c Pi) (hn:1 ≤ n) {mode:Bool} (hmode:mode=false) {Xm Ym:ℕ} {cov:List X} (haux:∀ e∈cov,e.w.aux=c6 mode (bif mode then tm else fm) e.w.tt) (hX:∀ t,Xm.testBit t=true->∃ a∈S,c a=n/\∃ i,TF tm fm t i/\Uq S a t i) (hY:∀ i,Ym.testBit i=true->∃ b∈S,c b=n/\∃ t,TF tm fm t i/\Uq S b t i) (hcov:∀ y∈S,1 ≤ c y->c y ≤ n->∃ e∈cov,e.w.tt=y):n9 mode (bif mode then a6 fm else a6 tm) Xm Ym cov=true:=by
 subst hmode
 have hX':∀ t,Xm.testBit t=true->tm.testBit t=true/\∃ i,Pi n t i:=fun t ht=>by
  obtain ⟨a,haS,hca,i1,tf1,u1⟩:=hX t ht
  exact ⟨tf1.1,i1,hca▸hKS.s2 a haS (by omega) t i1 (hKS.uq_env tf1 u1)⟩
 have hY':∀ i,Ym.testBit i=true->fm.testBit i=true/\∃ t,Pi n t i:=fun i hi=>by
  obtain ⟨b,hbS,hcb,t1,tf2,u2⟩:=hY i hi
  exact ⟨tf2.2,t1,hcb▸hKS.s2 b hbS (by omega) t1 i (hKS.uq_env tf2 u2)⟩
 simp only [n9,Bool.cond_false]
 exact g5 hKS hn haux hX' hY' hcov
lemma v3 (b:Bool) {c:Bool} (hc:c=true):@Bool.rec (fun _=>Bool) true c b=true:=by
 cases b <;> simp [hc]
lemma e8 (tb:ℕ):∀ (a b:List X),b5 tb (b4 a b)=Nat.lor (b5 tb a) (b5 tb b):=by
 intro a b
 induction a with
 | nil=>simp [b4,b5]
 | cons e t ih =>
  change @Bool.rec (fun _=>ℕ) (Nat.lor e.w.aux (b5 tb (b4 t b))) (b5 tb (b4 t b)) (Nat.beq (Nat.land e.w.tt tb) 0) =
   Nat.lor (@Bool.rec (fun _=>ℕ) (Nat.lor e.w.aux (b5 tb t)) (b5 tb t) (Nat.beq (Nat.land e.w.tt tb) 0)) (b5 tb b)
  cases Nat.beq (Nat.land e.w.tt tb) 0 with
  | true=>exact ih
  | false =>
   change Nat.lor e.w.aux (b5 tb (b4 t b))=Nat.lor (Nat.lor e.w.aux (b5 tb t)) (b5 tb b)
   rw [ih];exact (Nat.or_assoc _ _ _).symm
lemma i8 (bits:List ℕ) (Xm Ym:ℕ) (a b c:List X):c7 bits Xm Ym a b c=e7 bits Xm Ym (b4 a (b4 b c)):=by
 unfold c7 e7
 cases Nat.beq Xm 0 with
 | true=>rfl
 | false =>
  dsimp only
  induction bits with
  | nil=>rfl
  | cons tb t ih =>
   change @Bool.rec (fun _=>Bool) (@Bool.rec (fun _=>Bool) false _ (Nat.beq (Nat.land Ym _) Ym)) _ _ =
    @Bool.rec (fun _=>Bool) (@Bool.rec (fun _=>Bool) false _ (Nat.beq (Nat.land Ym (b5 tb (b4 a (b4 b c)))) Ym)) _ _
   rw [e8,e8,ih]
lemma o3 (bits:List ℕ) (Xm Ym:ℕ) (a b c d:List X):e0 bits Xm Ym a b c d=e7 bits Xm Ym (b4 a (b4 b (b4 c d))):=by
 unfold e0 e7
 cases Nat.beq Xm 0 with
 | true=>rfl
 | false =>
  dsimp only
  induction bits with
  | nil=>rfl
  | cons tb t ih =>
   change @Bool.rec (fun _=>Bool) (@Bool.rec (fun _=>Bool) false _ (Nat.beq (Nat.land Ym _) Ym)) _ _ =
    @Bool.rec (fun _=>Bool) (@Bool.rec (fun _=>Bool) false _ (Nat.beq (Nat.land Ym (b5 tb (b4 a (b4 b (b4 c d))))) Ym)) _ _
   rw [e8,e8,e8,ih]
lemma D6 (bits:List ℕ) (Xm Ym:ℕ) (a b c d e:List X):o2 bits Xm Ym a b c d e=e7 bits Xm Ym (b4 a (b4 b (b4 c (b4 d e)))):=by
 unfold o2 e7
 cases Nat.beq Xm 0 with
 | true=>rfl
 | false =>
  dsimp only
  induction bits with
  | nil=>rfl
  | cons tb t ih =>
   change @Bool.rec (fun _=>Bool) (@Bool.rec (fun _=>Bool) false _ (Nat.beq (Nat.land Ym _) Ym)) _ _ =
    @Bool.rec (fun _=>Bool) (@Bool.rec (fun _=>Bool) false _ (Nat.beq (Nat.land Ym (b5 tb (b4 a (b4 b (b4 c (b4 d e)))))) Ym)) _ _
   rw [e8,e8,e8,e8,ih]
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
      (e7 (a6 tm) (Nat.lor Xh e.x) (Nat.lor Yh e.y) cov))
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
  exact ⟨hfr,hd0,fun e he=>Or.inl he,fun e he=>he,fun e he _=>he⟩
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
   cases hrc:e7 (a6 tm) (Nat.lor Xh e.x) (Nat.lor Yh e.y) cov with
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
       have hX':∀ t,(Nat.lor Xh e.x).testBit t=true->tm.testBit t=true/\∃ i,Pi hi t i:=by
        intro t ht;change (Xh|||e.x).testBit t=true at ht;rw [Nat.testBit_or,Bool.or_eq_true] at ht
        rcases ht with ht | ht
        · exact hX t ht
        · obtain ⟨i,htf,huq⟩:=(hxok e hexs).1 t |>.1 ht
          exact ⟨htf.1,i,hhi▸hKP.1.s2 e.w.tt (hmemS e hexs) (by omega) t i (hKP.1.uq_env htf huq)⟩
       have hY':∀ i,(Nat.lor Yh e.y).testBit i=true->fm.testBit i=true/\∃ t,Pi hi t i:=by
        intro i hi';change (Yh|||e.y).testBit i=true at hi';rw [Nat.testBit_or,Bool.or_eq_true] at hi'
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
      · exact Or.inr (a4 u (by simp))
      · exact a3 u hu
    · rcases List.mem_cons.1 hu with rfl | hu
      · have:=hKP.2.1 rfl;omega
      · exact a5 u hu hc
lemma L9 {tm fm:ℕ} {S:Finset ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hKS:KS tm fm S j f env c Pi) {xs:List X} (hmemS:∀ u∈xs,u.w.tt∈S) (hxok:∀ u∈xs,w7 tm fm S u) {e:X} (hexs:e∈xs) (hce:c e.w.tt=0) {t i:ℕ} (henv:env e.w.tt t i):∀ (def0:List X) (cand:ℕ),(∀ u∈def0,u∈xs/\c u.w.tt=0)->cand.testBit i=true->(r9 e.w.tt (Nat.lor e.x (1<<<t)) e.y def0 cand).testBit i=true:=by
 intro def0
 induction def0 with
 | nil=>intro cand _ hci;exact hci
 | cons u rest ih =>
  intro cand hd0 hci
  have huxs:=(hd0 u (by simp)).1
  have hcu:=(hd0 u (by simp)).2
  have hrest:∀ u'∈rest,u'∈xs/\c u'.w.tt=0:=fun u' hu'=>hd0 u' (by simp [hu'])
  have hcne0:Nat.beq cand 0=false:=Bool.eq_false_iff.2 fun h=>by
   have h0:=Nat.eq_of_beq_eq_true h;rw [h0,Nat.zero_testBit] at hci;exact Bool.noConfusion hci
  change (@Bool.rec (fun _=>ℕ)
   (@Bool.rec (fun _=>ℕ)
    (@Bool.rec (fun _=>ℕ)
     (@Bool.rec (fun _=>ℕ)
      (@Bool.rec (fun _=>ℕ)
       0
       (stA (Nat.xor cand (Nat.land cand u.y)) fun c'=>r9 e.w.tt (Nat.lor e.x (1<<<t)) e.y rest c')
       (Nat.beq (Nat.land u.y e.y) 0))
      (r9 e.w.tt (Nat.lor e.x (1<<<t)) e.y rest cand)
      (Nat.beq (Nat.land u.x (Nat.lor e.x (1<<<t))) 0))
     (r9 e.w.tt (Nat.lor e.x (1<<<t)) e.y rest cand)
     (Nat.beq u.x 0))
    (r9 e.w.tt (Nat.lor e.x (1<<<t)) e.y rest cand)
    (Nat.beq u.w.tt e.w.tt))
   0
   (Nat.beq cand 0)).testBit i=true
  rw [hcne0];simp only [bR,Bool.cond_false]
  cases hueq:Nat.beq u.w.tt e.w.tt with
  | true=>exact ih cand hrest hci
  | false =>
   have hune:u.w.tt≠e.w.tt:=fun h=>by rw [h,Nat.beq_refl] at hueq;simp at hueq
   cases hux0:Nat.beq u.x 0 with
   | true=>exact ih cand hrest hci
   | false =>
    cases hxov:Nat.beq (Nat.land u.x (Nat.lor e.x (1<<<t))) 0 with
    | true=>exact ih cand hrest hci
    | false =>
     have hne0:Nat.land u.x (Nat.lor e.x (1<<<t))≠0:=fun h=>by rw [h,Nat.beq_refl] at hxov;simp at hxov
     obtain ⟨t',ht'⟩:=k6 hne0
     change (u.x&&&(e.x|||(1<<<t))).testBit t'=true at ht'
     rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true] at ht'
     obtain ⟨f1,htf1,huq1⟩:=(hxok u huxs).1 t' |>.1 ht'.1
     have h_u_t':env u.w.tt t' f1:=hKS.uq_env htf1 huq1
     have h_e_t':env e.w.tt t' i:=by
      rcases ht'.2 with he' | hshl
      · obtain ⟨f2,htf2,huq2⟩:=(hxok e hexs).1 t' |>.1 he'
        exact hKS.envR e.w.tt (hmemS e hexs) t' f2 t i (hKS.uq_env htf2 huq2) henv
      · rw [b9,decide_eq_true_eq] at hshl
        exact hshl▸henv
     have hyv:Nat.beq (Nat.land u.y e.y) 0=true:=by
      cases hy:Nat.beq (Nat.land u.y e.y) 0 with
      | true=>rfl
      | false =>
       exfalso
       have hyne0:Nat.land u.y e.y≠0:=fun h=>by rw [h,Nat.beq_refl] at hy;simp at hy
       obtain ⟨f',hf'⟩:=k6 hyne0
       change (u.y&&&e.y).testBit f'=true at hf'
       rw [Nat.testBit_and,Bool.and_eq_true] at hf'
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
  change (@Bool.rec (fun _=>ℕ)
   (@Bool.rec (fun _=>ℕ)
    (stA (Nat.land r e.w.aux) fun cand =>
     @Bool.rec (fun _=>ℕ)
      (stA (r9 e.w.tt (Nat.lor e.x tb) e.y def0 cand) fun okf =>
       stA (Nat.xor r (Nat.land r okf)) fun r'=>g4 tb def0 rest r')
      (g4 tb def0 rest r) (Nat.beq cand 0))
    (g4 tb def0 rest r) (Nat.beq (Nat.land e.w.tt tb) 0))
   0 (Nat.beq r 0)).testBit i=true at h
  simp only [bR,m5] at h
  cases hr:Nat.beq r 0 with
  | true=>rw [hr] at h;simp at h
  | false =>
   rw [hr] at h;simp only [Bool.cond_false] at h
   cases ht:Nat.beq (Nat.land e.w.tt tb) 0 with
   | true=>rw [ht] at h;exact ih r i h
   | false =>
    rw [ht] at h;simp only [Bool.cond_false] at h
    cases hc:Nat.beq (Nat.land r e.w.aux) 0 with
    | true=>rw [hc] at h;exact ih r i h
    | false =>
     rw [hc] at h;simp only [Bool.cond_false] at h
     have h':=ih _ i h
     rw [m4,Bool.and_eq_true] at h'
     exact h'.1
lemma E0 {tm fm:ℕ} {S:Finset ℕ} {j:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hKS:KS tm fm S j f env c Pi) {xs def0:List X} (hmemS:∀ u∈xs,u.w.tt∈S) (hxok:∀ u∈xs,w7 tm fm S u) (haux:∀ u∈xs,u.w.aux=c6 false fm u.w.tt) (hd0:∀ u∈def0,u∈xs/\c u.w.tt=0) {e:X} (hexs:e∈xs) (hce:c e.w.tt=0) {t i:ℕ} (htf:TF tm fm t i) (henv:env e.w.tt t i):∀ (poss0:List X) (r:ℕ),e∈poss0->(g4 (1<<<t) def0 poss0 r).testBit i=false:=by
 intro poss0
 induction poss0 with
 | nil=>intro r h;simp at h
 | cons u rest ih =>
  intro r he
  change (@Bool.rec (fun _=>ℕ)
   (@Bool.rec (fun _=>ℕ)
    (stA (Nat.land r u.w.aux) fun cand =>
     @Bool.rec (fun _=>ℕ)
      (stA (r9 u.w.tt (Nat.lor u.x (1<<<t)) u.y def0 cand) fun okf =>
       stA (Nat.xor r (Nat.land r okf)) fun r'=>g4 (1<<<t) def0 rest r')
      (g4 (1<<<t) def0 rest r) (Nat.beq cand 0))
    (g4 (1<<<t) def0 rest r) (Nat.beq (Nat.land u.w.tt (1<<<t)) 0))
   0 (Nat.beq r 0)).testBit i=false
  simp only [bR,m5]
  cases hr:Nat.beq r 0 with
  | true=>simp
  | false =>
   simp only [Bool.cond_false]
   rcases List.mem_cons.1 he with rfl | he
   · have hsep:=hKS.envP e.w.tt (hmemS e hexs) t i henv
     have htb:Nat.beq (Nat.land e.w.tt (1<<<t)) 0=false:=by
      rw [d6,hsep.1];rfl
     rw [htb];simp only [Bool.cond_false]
     have hauxi:e.w.aux.testBit i=true:=by
      rw [haux e hexs];simp only [c6,Bool.cond_false]
      change (fm^^^(e.w.tt&&&fm)).testBit i=true
      rw [Nat.testBit_xor,Nat.testBit_and,htf.2,hsep.2];rfl
     cases hri:r.testBit i with
     | false =>
      cases hcand:Nat.beq (Nat.land r e.w.aux) 0 with
      | true =>
       by_contra hne;simp only [Bool.not_eq_false] at hne
       have:=m3 (1<<<t) def0 rest r i hne;rw [hri] at this;exact Bool.noConfusion this
      | false =>
       by_contra hne;simp only [Bool.not_eq_false] at hne
       have:=m3 (1<<<t) def0 rest _ i hne
       rw [m4,hri] at this;simp at this
     | true =>
      have hci:(Nat.land r e.w.aux).testBit i=true:=by
       change (r&&&e.w.aux).testBit i=true;rw [Nat.testBit_and,hri,hauxi];rfl
      have hcne0:Nat.beq (Nat.land r e.w.aux) 0=false:=Bool.eq_false_iff.2 fun h=>by
       have h0:=Nat.eq_of_beq_eq_true h;rw [h0,Nat.zero_testBit] at hci;exact Bool.noConfusion hci
      rw [hcne0];simp only [Bool.cond_false]
      have hok:=L9 hKS hmemS hxok hexs hce henv def0 (Nat.land r e.w.aux) hd0 hci
      by_contra hne;simp only [Bool.not_eq_false] at hne
      have h1:=m3 (1<<<t) def0 rest _ i hne
      rw [m4,hok] at h1;simp at h1
   · cases Nat.beq (Nat.land u.w.tt (1<<<t)) 0 with
     | true=>exact ih r he
     | false =>
      cases Nat.beq (Nat.land r u.w.aux) 0 with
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
  change (stA (Nat.xor fm (Nat.land fm (b5 (1<<<t) prom))) fun rem =>
   @Bool.rec (fun _=>Bool)
    (stA (g4 (1<<<t) def0 poss0 rem) fun mustHi =>
     @Bool.rec (fun _=>Bool)
      (@Bool.rec (fun _=>Bool) false
       (stA (b5 (1<<<t) possHi) fun hiCov =>
        @Bool.rec (fun _=>Bool) false
         (stA (Nat.lor Xh (1<<<t)) fun Xh'=>stA (Nat.lor Yh mustHi) fun Yh'=>i5 fm prom def0 poss0 possHi covAll hasHi (a6 tm) rest Xh' Yh')
         (Nat.beq (Nat.land mustHi hiCov) mustHi))
       hasHi)
      (i5 fm prom def0 poss0 possHi covAll hasHi (a6 tm) rest Xh Yh)
      (Nat.beq mustHi 0))
    (i5 fm prom def0 poss0 possHi covAll hasHi (a6 tm) rest Xh Yh)
    (Nat.beq rem 0))=true
  simp only [m5,bR]
  set rem:=Nat.xor fm (Nat.land fm (b5 (1<<<t) prom))
  cases hrem:Nat.beq rem 0 with
  | true=>exact ih Xh Yh hrest hX hY
  | false =>
   simp only [Bool.cond_false]
   set mustHi:=g4 (1<<<t) def0 poss0 rem
   cases hmh:Nat.beq mustHi 0 with
   | true=>exact ih Xh Yh hrest hX hY
   | false =>
    simp only [Bool.cond_false]
    have hmh_ne:mustHi≠0:=fun h=>by rw [h,Nat.beq_refl] at hmh;simp at hmh
    have hbit:∀ i,mustHi.testBit i=true ->
     fm.testBit i=true/\hasHi=true/\c (f t i)=hi/\f t i∉P/\f t i∈S/\env (f t i) t i:=by
     intro i hi_m
     have hri:=m3 (1<<<t) def0 poss0 rem i hi_m
     rw [m4,Bool.and_eq_true] at hri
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
    have hcovH:Nat.beq (Nat.land mustHi (b5 (1<<<t) possHi)) mustHi=true:=by
     refine v4 fun i hi_m=>?_
     obtain ⟨hfm_i,_,hchi,hnotP,hfS,hfe⟩:=hbit i hi_m
     obtain ⟨u,huH,hueq⟩:=hpHiCov rfl (f t i) hfS hnotP hchi
     exact (y7 hauxH i).2 ⟨hfm_i,u,huH,hueq.symm▸hKP.1.envP _ hfS t i hfe⟩
    rw [hcovH];simp only [Bool.cond_true]
    refine ih (Nat.lor Xh (1<<<t)) (Nat.lor Yh mustHi) hrest ?_ ?_
    · intro _ t' ht'
      change (Xh|||(1<<<t)).testBit t'=true at ht';rw [Nat.testBit_or,Bool.or_eq_true] at ht'
      rcases ht' with ht' | hshl
      · exact hX rfl t' ht'
      · rw [b9,decide_eq_true_eq] at hshl
        rw [hshl]
        obtain ⟨_,_,hchi,_,hfS,hfe⟩:=hbit i0 hi0
        exact ⟨htm_t,i0,hchi▸hKP.1.s2 (f t i0) hfS (by omega) t i0 hfe⟩
    · intro _ i' hi'
      change (Yh|||mustHi).testBit i'=true at hi';rw [Nat.testBit_or,Bool.or_eq_true] at hi'
      rcases hi' with hi' | hi_m
      · exact hY rfl i' hi'
      · obtain ⟨hfm_i,_,hchi,_,hfS,hfe⟩:=hbit i' hi_m
        exact ⟨hfm_i,t,hchi▸hKP.1.s2 (f t i') hfS (by omega) t i' hfe⟩
lemma q9 {tm fm:ℕ} {S P:Finset ℕ} {hasHi:Bool} {hi:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hKP:k7 tm fm S P hasHi hi f env c Pi) {xs prom def0 sHi freeM:List X} (hmemS:∀ u∈xs,u.w.tt∈S) (hxok:∀ u∈xs,w7 tm fm S u) (haux:∀ u∈xs,u.w.aux=c6 false fm u.w.tt) (hpromSub:∀ u∈prom,u∈xs) (hpromCov:∀ y∈S,y∈P->∃ u∈prom,u.w.tt=y) (hd0:∀ u∈def0,u∈xs/\c u.w.tt=0) (hsHi:hasHi=true->∀ u∈sHi,u∈xs/\c u.w.tt=hi) (hfr:hasHi=true->∀ u∈freeM,u∈xs/\(c u.w.tt=0\/c u.w.tt=hi)) (hremCov0:∀ y∈S,y∉P->c y=0->∃ u∈def0++(bif hasHi then freeM else []),u.w.tt=y) (hremCovH:hasHi=true->∀ y∈S,y∉P->c y=hi->∃ u∈sHi++freeM,u.w.tt=y) {Xh Yh:ℕ} (hX:hasHi=true->∀ t,Xh.testBit t=true->tm.testBit t=true/\∃ i,Pi hi t i) (hY:hasHi=true->∀ i,Yh.testBit i=true->fm.testBit i=true/\∃ t,Pi hi t i):f4 fm (a6 tm) prom def0 sHi freeM Xh Yh hasHi=true:=by
 have hbs:∀ b∈a6 tm,∃ t,tm.testBit t=true/\b=1<<<t:=fun b hb=>by
  obtain ⟨t,_,htm_t,rfl⟩:=(t5 tm b).1 hb;exact ⟨t,htm_t,rfl⟩
 cases hasHi with
 | false =>
  unfold f4;simp only [bR,Bool.cond_false]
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
   · obtain ⟨u,hu,heq⟩:=hpromCov y hyS hyP;exact ⟨u,a7.2 (Or.inl hu),heq⟩
   · rcases hKP.2.2 y hyS hyP with hc0 | ⟨_,hchi⟩
     · omega
     · obtain ⟨u,hu,heq⟩:=hremCovH rfl y hyS hyP hchi
       rcases List.mem_append.1 hu with hs | hf
       · exact ⟨u,a7.2 (Or.inr (a7.2 (Or.inl hs))),heq⟩
       · exact ⟨u,a7.2 (Or.inr (a7.2 (Or.inr hf))),heq⟩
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
   simp only [Bool.cond_true,List.mem_append] at hu
   rcases hu with hd | hf
   · exact ⟨u,a7.2 (Or.inl (hr4 u hd)),heq⟩
   · rcases hr3 u (by simp [hf]) with h1 | h2
     · exact ⟨u,a7.2 (Or.inr h1),heq⟩
     · exact ⟨u,a7.2 (Or.inl h2),heq⟩
  have hpHiSub:∀ u∈b4 sHi r.1,u∈xs:=fun u hu=>by
   rcases a7.1 hu with h1 | h2;exact (hsHi rfl u h1).1;exact (hr1 u h2).1
  have hpHiCov:∀ y∈S,y∉P->c y=hi->∃ u∈b4 sHi r.1,u.w.tt=y:=fun y hyS hnotP hchi=>by
   obtain ⟨u,hu,heq⟩:=hremCovH rfl y hyS hnotP hchi
   rcases List.mem_append.1 hu with hs | hf
   · exact ⟨u,a7.2 (Or.inl hs),heq⟩
   · exact ⟨u,a7.2 (Or.inr (hr5 u (by simp [hf]) (heq.symm▸hchi))),heq⟩
  have hcov1Sub:∀ u∈b4 prom (b4 sHi r.1),u∈xs:=fun u hu=>by
   rcases a7.1 hu with h1 | h2;exact hpromSub u h1;exact hpHiSub u h2
  have hcov1All:∀ y∈S,1 ≤ c y->c y ≤ hi->∃ u∈b4 prom (b4 sHi r.1),u.w.tt=y:=fun y hyS hc1 _=>by
   by_cases hyP:y∈P
   · obtain ⟨u,hu,heq⟩:=hpromCov y hyS hyP;exact ⟨u,a7.2 (Or.inl hu),heq⟩
   · rcases hKP.2.2 y hyS hyP with hc0 | ⟨_,hchi⟩
     · omega
     · obtain ⟨u,hu,heq⟩:=hpHiCov y hyS hyP hchi;exact ⟨u,a7.2 (Or.inr hu),heq⟩
  have hloop:=t7 hKP hmemS hxok haux hpromSub hpromCov hr2 hp0Sub hp0Cov hpHiSub (fun _=>hpHiCov) hcov1Sub (fun _=>hcov1All) (a6 tm) Xh Yh hbs hX hY
  unfold x6;dsimp only;rw [bR]
  cases r.2.2 with
  | false=>exact hloop
  | true =>
   have hrc1:=g5 hKP.1 (hKP.2.1 rfl) (fun u hu=>haux u (hcov1Sub u hu)) (hX rfl) (hY rfl) hcov1All
   rw [bR,hrc1];exact hloop
lemma m2 {tm fm:ℕ} {S P:Finset ℕ} {hi:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hKP:k7 tm fm S P true hi f env c Pi) {mode:Bool} {v:List W} {xs prom rem freeM:List X} (hrep:Rep v S) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (haux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt) (hpromSub:∀ u∈prom,u∈xs) (hpromCov:∀ y∈S,y∈P->∃ u∈prom,u.w.tt=y) (hremSub:∀ u∈rem,u∈xs/\u.w.tt∉P) (hfrSub:∀ u∈freeM,u∈rem):∀ (nt:List Cm) (x1 y1:ℕ) (sHi d0:List X),(∀ cm∈nt,v6 rem (fun z=>if c z=0 then 0 else 1) cm)->(∀ e∈sHi,e∈rem/\c e.w.tt=hi)->(∀ e∈d0,e∈rem/\c e.w.tt=0)->(∀ e∈rem,e∈freeM\/e∈sHi\/e∈d0\/∃ cm∈nt,e∈cm.a\/e∈cm.b)->(∀ y∈S,y∉P->∃ e∈rem,e.w.tt=y)->(∀ t,x1.testBit t=true->∃ a∈S,c a=hi/\∃ i,TF tm fm t i/\Uq S a t i)->(∀ i,y1.testBit i=true->∃ a∈S,c a=hi/\∃ t,TF tm fm t i/\Uq S a t i)->c5 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) prom freeM nt x1 y1 sHi d0=true:=by
 have hauxX:∀ e∈xs,e.w.aux=c6 mode (bif mode then tm else fm) e.w.tt:=fun e he =>
  haux e.w (hmap▸List.mem_map_of_mem he)
 have hmemS:∀ e∈xs,e.w.tt∈S:=fun e he=>hrep.mem.2 ⟨e.w,hmap▸List.mem_map_of_mem he,rfl⟩
 have hhi1:1 ≤ hi:=hKP.2.1 rfl
 intro nt
 induction nt with
 | nil =>
  intro x1 y1 sHi d0 _ hsHi hd0 hall hremAll hx1 hy1
  change @Bool.rec (fun _=>Bool)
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
    (fun _ u hu=>⟨(hremSub u (hfrSub u hu)).1,by rcases hKP.2.2 u.w.tt (hmemS u (hremSub u (hfrSub u hu)).1) (hremSub u (hfrSub u hu)).2 with h0 | ⟨_,h1⟩;exact Or.inl h0;exact Or.inr h1⟩)
    (fun y hyS hnotP hc0=>by
     obtain ⟨e,her,rfl⟩:=hremAll y hyS hnotP
     rcases hall e her with hf | hs | hd | ⟨_,hcm,_⟩
     · exact ⟨e,List.mem_append.2 (Or.inr hf),rfl⟩
     · have:=(hsHi e hs).2;omega
     · exact ⟨e,List.mem_append.2 (Or.inl hd),rfl⟩
     · simp at hcm)
    (fun _ y hyS hnotP hchi=>by
     obtain ⟨e,her,rfl⟩:=hremAll y hyS hnotP
     rcases hall e her with hf | hs | hd | ⟨_,hcm,_⟩
     · exact ⟨e,List.mem_append.2 (Or.inr hf),rfl⟩
     · exact ⟨e,List.mem_append.2 (Or.inl hs),rfl⟩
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
    @Bool.rec (fun _=>Bool)
     (stA (Nat.lor x1 xb) fun x1'=>stA (Nat.lor y1 yb) fun y1'=>c5 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) prom freeM rest x1' y1' (b4 cm.b sHi) (b4 cm.a d0))
     true
     (stA (Nat.lor x1 xa) fun x1'=>stA (Nat.lor y1 ya) fun y1'=>c5 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) prom freeM rest x1' y1' (b4 cm.a sHi) (b4 cm.b d0))) x1 y1 sHi d0=true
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
     (Nat.lor x1 (Q0 cm.b)) (Nat.lor y1 (P8 cm.b)) (b4 cm.b sHi) (b4 cm.a d0)=true:=by
     refine ih (Nat.lor x1 (Q0 cm.b)) (Nat.lor y1 (P8 cm.b)) (b4 cm.b sHi) (b4 cm.a d0) hrest
      (fun e he=>by rcases a7.1 he with hb | hs;exact ⟨hsubb e hb,hc_of_1 e (hsubb e hb) (by simpa using (hcb e hb).2.2)⟩;exact hsHi e hs)
      (fun e he=>by rcases a7.1 he with ha | hd;exact ⟨hsuba e ha,hc_of_0 e (hsuba e ha) (hca e ha).2.2⟩;exact hd0 e hd)
      (fun e he=>by
       rcases hall e he with hf | hs | hd | ⟨cm',hcm',hmem⟩
       · exact Or.inl hf
       · exact Or.inr (Or.inl (a7.2 (Or.inr hs)))
       · exact Or.inr (Or.inr (Or.inl (a7.2 (Or.inr hd))))
       · rcases List.mem_cons.1 hcm' with rfl | hcm'
         · rcases hmem with ha | hb
           · exact Or.inr (Or.inr (Or.inl (a7.2 (Or.inl ha))))
           · exact Or.inr (Or.inl (a7.2 (Or.inl hb)))
         · exact Or.inr (Or.inr (Or.inr ⟨cm',hcm',hmem⟩)))
      hremAll
      (fun t ht=>by
       change (x1|||Q0 cm.b).testBit t=true at ht;rw [Nat.testBit_or,Bool.or_eq_true] at ht
       rcases ht with ht | hb
       · exact hx1 t ht
       · obtain ⟨e,heb,het⟩:=P9.1 hb
         exact ⟨e.w.tt,hmemS e (hremSub e (hsubb e heb)).1,hc_of_1 e (hsubb e heb) (by simpa using (hcb e heb).2.2),(hxok e (hremSub e (hsubb e heb)).1).1 t |>.1 het⟩)
      (fun i hi'=>by
       change (y1|||P8 cm.b).testBit i=true at hi';rw [Nat.testBit_or,Bool.or_eq_true] at hi'
       rcases hi' with hi' | hb
       · exact hy1 i hi'
       · obtain ⟨e,heb,hei⟩:=P7.1 hb
         exact ⟨e.w.tt,hmemS e (hremSub e (hsubb e heb)).1,hc_of_1 e (hsubb e heb) (by simpa using (hcb e heb).2.2),(hxok e (hremSub e (hsubb e heb)).1).2 i |>.1 hei⟩)
    rw [hsec];cases c5 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) prom freeM rest
     (Nat.lor x1 (Q0 cm.a)) (Nat.lor y1 (P8 cm.a)) (b4 cm.a sHi) (b4 cm.b d0) <;> rfl
  ·
    have hfst:c5 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) prom freeM rest
     (Nat.lor x1 (Q0 cm.a)) (Nat.lor y1 (P8 cm.a)) (b4 cm.a sHi) (b4 cm.b d0)=true:=by
     refine ih (Nat.lor x1 (Q0 cm.a)) (Nat.lor y1 (P8 cm.a)) (b4 cm.a sHi) (b4 cm.b d0) hrest
      (fun e he=>by rcases a7.1 he with ha | hs;exact ⟨hsuba e ha,hc_of_1 e (hsuba e ha) (hca e ha).2.2⟩;exact hsHi e hs)
      (fun e he=>by rcases a7.1 he with hb | hd;exact ⟨hsubb e hb,hc_of_0 e (hsubb e hb) (by simpa using (hcb e hb).2.2)⟩;exact hd0 e hd)
      (fun e he=>by
       rcases hall e he with hf | hs | hd | ⟨cm',hcm',hmem⟩
       · exact Or.inl hf
       · exact Or.inr (Or.inl (a7.2 (Or.inr hs)))
       · exact Or.inr (Or.inr (Or.inl (a7.2 (Or.inr hd))))
       · rcases List.mem_cons.1 hcm' with rfl | hcm'
         · rcases hmem with ha | hb
           · exact Or.inr (Or.inl (a7.2 (Or.inl ha)))
           · exact Or.inr (Or.inr (Or.inl (a7.2 (Or.inl hb))))
         · exact Or.inr (Or.inr (Or.inr ⟨cm',hcm',hmem⟩)))
      hremAll
      (fun t ht=>by
       change (x1|||Q0 cm.a).testBit t=true at ht;rw [Nat.testBit_or,Bool.or_eq_true] at ht
       rcases ht with ht | ha
       · exact hx1 t ht
       · obtain ⟨e,hea,het⟩:=P9.1 ha
         exact ⟨e.w.tt,hmemS e (hremSub e (hsuba e hea)).1,hc_of_1 e (hsuba e hea) (hca e hea).2.2,(hxok e (hremSub e (hsuba e hea)).1).1 t |>.1 het⟩)
      (fun i hi'=>by
       change (y1|||P8 cm.a).testBit i=true at hi';rw [Nat.testBit_or,Bool.or_eq_true] at hi'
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
   have ha0:a.x=0:=Nat.eq_of_beq_eq_true h0
   simp only [List.mem_cons,ih]
   constructor
   · rintro (rfl | ⟨h1,h2⟩);exact ⟨Or.inl rfl,ha0⟩;exact ⟨Or.inr h1,h2⟩
   · rintro ⟨rfl | h1,h2⟩;exact Or.inl rfl;exact Or.inr ⟨h1,h2⟩
  | false =>
   have ha0:a.x≠0:=fun h=>by rw [h,Nat.beq_refl] at h0;simp at h0
   simp only [ih,List.mem_cons]
   constructor
   · rintro ⟨h1,h2⟩;exact ⟨Or.inr h1,h2⟩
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
  rw [g7,List.pairwise_cons] at hcsd
  rcases c with ⟨ca,cb⟩
  cases cb with
  | nil =>
   have hfr':∀ e∈b4 ca free,e∈r:=fun e he=>by
    rcases a7.1 he with h1 | h2
    · obtain ⟨⟨_,_,hca,_⟩,_⟩:=hc;exact (hca e h1).1
    · exact hfr e h2
   obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩:=ih (b4 ca free) nt hfr' hrest hcsd.2 hnt hntd
    (fun c1 hc1 c2 hc2=>hcross c1 (by simp [hc1]) c2 hc2)
   refine ⟨q1,fun e he=>q2 e (a7.2 (Or.inr he)),?_,?_,q5,q6,q7⟩
   · intro c' hc' hc'b e he
     rcases List.mem_cons.1 hc' with rfl | hc'
     · exact q2 e (a7.2 (Or.inl he))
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
lemma E9 {tm fm:ℕ} {S:Finset ℕ} {xs:List X} {col:ℕ->ℕ} {nt:List Cm}
 (hmemS:∀ e∈xs,e.w.tt∈S)
 (h0S:0∉S)
 (hinj:∀ e1∈xs,∀ e2∈xs,e1.w.tt=e2.w.tt->e1=e2)
 (hrefl:∀ e∈xs,e.x≠0->j8 e e=true)
 (hxok:∀ a∈xs,w7 tm fm S a)
 (hnt:∀ c∈nt,v6 xs col c/\c.b≠[]) (hntd:g7 nt) :
 let vc:=u9 nt
 (vc.1=0/\o9 xs) \/
 (vc.1≠0/\∀ x∈S,b8 vc.1 vc.2 x=false->b6 tm fm S x):=by
 have hne_col:∀ {κ:ℕ} {w1 w2:X},κ ≤ 1->col w1.w.tt=κ->col w2.w.tt=1 - κ->w1.w.tt≠w2.w.tt :=
  fun {_ w1 w2} hκ c1 c2 e=>by rw [e] at c1;omega
 have hne_f:∀ {w1 w2:X},w1∈xs->w2∈xs->w1≠w2->w1.w.tt≠w2.w.tt :=
  fun {w1 w2} hw1 hw2 hne e=>hne (hinj w1 hw1 w2 hw2 e)
 cases nt with
 | nil =>
  right;refine ⟨by decide,fun x _ hf=>?_⟩
  simp [u9,b8] at hf
 | cons c rest =>
  cases rest with
  | cons c2 t =>
   left;refine ⟨rfl,?_⟩
   obtain ⟨⟨⟨κ1,hκ1,ha1,hb1⟩,⟨_,hconn1⟩,_,_⟩,hne1⟩:=hnt c (by simp)
   obtain ⟨⟨⟨κ2,hκ2,ha2,hb2⟩,⟨_,hconn2⟩,_,_⟩,hne2⟩:=hnt c2 (by simp)
   obtain ⟨b1,hb1m⟩:=List.exists_mem_of_ne_nil c.b hne1
   obtain ⟨a1,ha1m,hh1⟩:=(hconn1 hne1).2 b1 hb1m
   obtain ⟨b2,hb2m⟩:=List.exists_mem_of_ne_nil c2.b hne2
   obtain ⟨a2,ha2m,hh2⟩:=(hconn2 hne2).2 b2 hb2m
   obtain ⟨ra1,xa1,ca1⟩:=ha1 a1 ha1m
   obtain ⟨rb1,xb1,cb1⟩:=hb1 b1 hb1m
   obtain ⟨ra2,xa2,ca2⟩:=ha2 a2 ha2m
   obtain ⟨rb2,xb2,cb2⟩:=hb2 b2 hb2m
   rw [g7,List.pairwise_cons] at hntd
   have hdis:=hntd.1 c2 (by simp)
   have mkNe:∀ {e1 e2:X},e1∈c.a++c.b->e2∈c2.a++c2.b->e1∈xs->e2∈xs->e1.x≠0->e1.w.tt≠e2.w.tt:=by
    intro e1 e2 hm1 hm2 hr1 hr2 hx1
    have hnh:=hdis e1 hm1 e2 hm2
    have hne:e1≠e2:=fun e=>by rw [← e,hrefl e1 hr1 hx1] at hnh;simp at hnh
    exact hne_f hr1 hr2 hne
   exact ⟨a1,b1,a2,b2,ra1,rb1,ra2,rb2,xa1,xb1,xa2,xb2,hh1,hh2,
    hne_col hκ1 ca1 cb1,hne_col hκ2 ca2 cb2,
    mkNe (List.mem_append_left _ ha1m) (List.mem_append_left _ ha2m) ra1 ra2 xa1,
    mkNe (List.mem_append_left _ ha1m) (List.mem_append_right _ hb2m) ra1 rb2 xa1,
    mkNe (List.mem_append_right _ hb1m) (List.mem_append_left _ ha2m) rb1 ra2 xb1,
    mkNe (List.mem_append_right _ hb1m) (List.mem_append_right _ hb2m) rb1 rb2 xb1⟩
  | nil =>
   obtain ⟨⟨⟨κ,hκ,hca,hcb⟩,⟨_,hconn⟩,hnda,hndb⟩,hcne⟩:=hnt c (by simp)
   obtain ⟨hconnA,hconnB⟩:=hconn hcne
   rcases c with ⟨ca,cb⟩
   dsimp only at hca hcb hconnA hconnB hnda hndb hcne
   cases ca with
   | nil =>
    obtain ⟨b1,hb1⟩:=List.exists_mem_of_ne_nil cb hcne
    obtain ⟨a1,ha1,_⟩:=hconnB b1 hb1
    simp at ha1
   | cons a1 ta =>
    cases cb with
    | nil=>exact absurd rfl hcne
    | cons b1 tb =>
     have ha1m:a1∈a1::ta:=by simp
     have hb1m:b1∈b1::tb:=by simp
     obtain ⟨ra1,xa1,ca1⟩:=hca a1 ha1m
     obtain ⟨rb1,xb1,cb1⟩:=hcb b1 hb1m
     have ha1ne0:a1.w.tt≠0:=fun e=>h0S (e▸hmemS a1 ra1)
     have hb1ne0:b1.w.tt≠0:=fun e=>h0S (e▸hmemS b1 rb1)
     cases ta with
     | nil =>
      cases tb with
      | nil =>
       right
       change a1.w.tt≠0/\∀ x∈S,b8 a1.w.tt b1.w.tt x=false->b6 tm fm S x
       refine ⟨ha1ne0,fun x _ hfa=>?_⟩
       have hne_ab:a1.w.tt≠b1.w.tt:=hne_col hκ ca1 cb1
       obtain ⟨b',hb',hh⟩:=hconnA a1 ha1m
       rw [List.mem_singleton] at hb';rw [hb'] at hh
       unfold b8 at hfa;simp only [bR] at hfa
       have hxa:x≠a1.w.tt:=by
        intro e;subst e
        cases h1:Nat.beq a1.w.tt 1 <;> simp [h1] at hfa
       have hxb:x≠b1.w.tt:=by
        intro e;subst e
        cases h1:Nat.beq a1.w.tt 1 <;> cases h2:Nat.beq b1.w.tt a1.w.tt <;> simp [h1,h2] at hfa
       exact ⟨a1.w.tt,b1.w.tt,hmemS a1 ra1,hmemS b1 rb1,hne_ab,hxa.symm,hxb.symm,
        n6 (hxok a1 ra1) (hxok b1 rb1) hh⟩
      | cons b2 tb2 =>
       right
       change a1.w.tt≠0/\∀ x∈S,b8 a1.w.tt 0 x=false->b6 tm fm S x
       refine ⟨ha1ne0,fun x _ hfa=>?_⟩
       have hb2m:b2∈b1::b2::tb2:=by simp
       obtain ⟨rb2,xb2,cb2⟩:=hcb b2 hb2m
       have hnb12:b1≠b2:=by rw [List.nodup_cons] at hndb;intro e;exact hndb.1 (by simp [e])
       have hnb12t:b1.w.tt≠b2.w.tt:=hne_f rb1 rb2 hnb12
       have hxa:x≠a1.w.tt:=by
        unfold b8 at hfa;simp only [bR] at hfa
        intro e;subst e;cases h1:Nat.beq a1.w.tt 1 <;> simp [h1] at hfa
       obtain ⟨a',ha',hh1⟩:=hconnB b1 hb1m
       rw [List.mem_singleton] at ha';rw [ha'] at hh1
       obtain ⟨a'',ha'',hh2⟩:=hconnB b2 hb2m
       rw [List.mem_singleton] at ha'';rw [ha''] at hh2
       by_cases hxb1:x=b1.w.tt
       · exact ⟨a1.w.tt,b2.w.tt,hmemS a1 ra1,hmemS b2 rb2,hne_col hκ ca1 cb2,hxa.symm,
          fun e=>hnb12t (hxb1.symm.trans e.symm),n6 (hxok a1 ra1) (hxok b2 rb2) hh2⟩
       · exact ⟨a1.w.tt,b1.w.tt,hmemS a1 ra1,hmemS b1 rb1,hne_col hκ ca1 cb1,hxa.symm,
          fun e=>hxb1 e.symm,n6 (hxok a1 ra1) (hxok b1 rb1) hh1⟩
     | cons a2 ta2 =>
      have ha2m:a2∈a1::a2::ta2:=by simp
      obtain ⟨ra2,xa2,ca2⟩:=hca a2 ha2m
      have hna12:a1≠a2:=by rw [List.nodup_cons] at hnda;intro e;exact hnda.1 (by simp [e])
      have hna12t:a1.w.tt≠a2.w.tt:=hne_f ra1 ra2 hna12
      cases tb with
      | nil =>
       right
       change b1.w.tt≠0/\∀ x∈S,b8 b1.w.tt 0 x=false->b6 tm fm S x
       refine ⟨hb1ne0,fun x _ hfa=>?_⟩
       have hxb:x≠b1.w.tt:=by
        unfold b8 at hfa;simp only [bR] at hfa
        intro e;subst e;cases h1:Nat.beq b1.w.tt 1 <;> simp [h1] at hfa
       obtain ⟨b',hb',hh1⟩:=hconnA a1 ha1m
       rw [List.mem_singleton] at hb';rw [hb'] at hh1
       obtain ⟨b'',hb'',hh2⟩:=hconnA a2 ha2m
       rw [List.mem_singleton] at hb'';rw [hb''] at hh2
       by_cases hxa1:x=a1.w.tt
       · exact ⟨a2.w.tt,b1.w.tt,hmemS a2 ra2,hmemS b1 rb1,hne_col hκ ca2 cb1,
          fun e=>hna12t (hxa1.symm.trans e.symm),hxb.symm,n6 (hxok a2 ra2) (hxok b1 rb1) hh2⟩
       · exact ⟨a1.w.tt,b1.w.tt,hmemS a1 ra1,hmemS b1 rb1,hne_col hκ ca1 cb1,
          fun e=>hxa1 e.symm,hxb.symm,n6 (hxok a1 ra1) (hxok b1 rb1) hh1⟩
      | cons b2 tb2 =>
       left
       change (0:ℕ)=0/\o9 xs
       refine ⟨rfl,?_⟩
       have hb2m:b2∈b1::b2::tb2:=by simp
       have hnb12:b1≠b2:=by rw [List.nodup_cons] at hndb;intro e;exact hndb.1 (by simp [e])
       obtain ⟨y1,hy1,h1⟩:=hconnA a1 ha1m
       obtain ⟨y2,hy2,h2⟩:=hconnA a2 ha2m
       have mkPair:∀ {p1 p2 q1 q2:X},p1∈a1::a2::ta2->p2∈a1::a2::ta2->q1∈b1::b2::tb2->q2∈b1::b2::tb2 ->
        p1≠p2->q1≠q2->j8 p1 q1=true->j8 p2 q2=true->o9 xs:=by
        intro p1 p2 q1 q2 hp1 hp2 hq1 hq2 hnp hnq hh1 hh2
        obtain ⟨r1,x1,c1⟩:=hca p1 hp1
        obtain ⟨r2,x2,c2⟩:=hcb q1 hq1
        obtain ⟨r3,x3,c3⟩:=hca p2 hp2
        obtain ⟨r4,x4,c4⟩:=hcb q2 hq2
        exact ⟨p1,q1,p2,q2,r1,r2,r3,r4,x1,x2,x3,x4,hh1,hh2,
         hne_col hκ c1 c2,hne_col hκ c3 c4,hne_f r1 r3 hnp,hne_col hκ c1 c4,
         (hne_col hκ c3 c2).symm,hne_f r2 r4 hnq⟩
       by_cases hy12:y1=y2
       · obtain ⟨y3,hy3,hne_y13⟩:∃ y3∈b1::b2::tb2,y1≠y3:=by
          by_cases e:y1=b1
          · exact ⟨b2,hb2m,by rw [e];exact hnb12⟩
          · exact ⟨b1,hb1m,e⟩
         obtain ⟨x3,hx3,h3⟩:=hconnB y3 hy3
         by_cases hx13:a1=x3
         · subst hx13;exact mkPair ha1m ha2m hy3 hy2 hna12 (by rw [← hy12];exact hne_y13.symm) h3 h2
         · exact mkPair ha1m hx3 hy1 hy3 hx13 hne_y13 h1 h3
       · exact mkPair ha1m ha2m hy1 hy2 hna12 hy12 h1 h2
lemma A1 {col:ℕ->ℕ}:∀ (xs r:List X) (cs:List Cm),(∀ w∈xs,col w.w.tt ≤ 1)->(∀ e1∈xs++r,∀ e2∈xs++r,e1.w.tt=e2.w.tt->e1=e2)->(∀ e∈xs++r,e.x≠0->j8 e e=true)->(∀ c∈cs,v6 r col c)->g7 cs->(∀ e∈r,e.x≠0->∃ c∈cs,e∈c.a\/e∈c.b)->(∀ w∈xs,∀ w'∈r,w.x≠0->w'.x≠0->j8 w w'=true->col w.w.tt≠col w'.w.tt)->xs.Pairwise (fun a b=>a.x≠0->b.x≠0->j8 b a=true->col b.w.tt≠col a.w.tt)->∃ cs',(∀ k:List Cm->Bool,@List.rec _ (fun _=>List Cm->Bool) k (fun f _ ih cs=>@Bool.rec (fun _=>Bool) (D8 ih f cs [f] [] []) (ih cs) (Nat.beq f.x 0)) xs cs=k cs')/\(∀ c∈cs',v6 (xs++r) col c)/\g7 cs'/\(∀ e∈xs++r,e.x≠0->∃ c∈cs',e∈c.a\/e∈c.b):=by
 intro xs
 induction xs with
 | nil=>intro r cs _ _ _ h2 h2d hcov _ _;exact ⟨cs,fun _=>rfl,h2,h2d,hcov⟩
 | cons f xs ih =>
  intro r cs h1 hinj hrefl h2 h2d hcov h3 h4
  rw [List.pairwise_cons] at h4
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
   have hfx0:f.x=0:=Nat.eq_of_beq_eq_true h0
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
     simp only [List.mem_cons] at hw';rcases hw' with rfl | hw'
     · intro _ hfx;exact absurd hfx0 hfx
     · exact h3 x (by simp [hx]) w' hw') h4.2
   refine ⟨cs',fun k=>?_,fun c hc=>liftCm (hcm c hc),hd,fun e he hex=>hcov2 e ((mv e).2 he) hex⟩
   change @Bool.rec (fun _=>Bool) _ _ (Nat.beq f.x 0)=_
   rw [h0];exact hk k
  | false =>
   have hfx:f.x≠0:=fun e=>by rw [e,Nat.beq_refl] at h0;simp at h0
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
     · rw [g7,List.pairwise_cons]
       exact ⟨fun c2 hc2 e1 he1 e2 he2=>by rw [l4];exact hQSO c2 hc2 e2 he2 e1 he1,hQd⟩
     · intro e he hex
       rcases hcov0 e he hex with h | h | ⟨c,hc,_⟩ | ⟨c,hc,hce⟩
       · exact ⟨⟨S,O⟩,by simp,Or.inl h⟩
       · exact ⟨⟨S,O⟩,by simp,Or.inr h⟩
       · simp at hc
       · exact ⟨c,by simp [hc],hce⟩
    | cons c cs0 ih0 =>
     intro S O Q hcs0 hcsd0 hQ hQd hcsQ hS hO hSnd hOnd hfS hO0 hO1 hcsSO hQSO hcov0
     have hc:=hcs0 c (by simp)
     have hcs':∀ c'∈cs0,v6 r col c':=fun c' h'=>hcs0 c' (by simp [h'])
     rw [g7,List.pairwise_cons] at hcsd0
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
      intro e he;rw [List.mem_append] at he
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
         exact ⟨e',a7.2 (Or.inl he'),by rw [l4];exact hh⟩
       · exact (hconn_old (S':=b4 c.b S) (O':=b4 c.a O) (fun e' h=>a7.2 (Or.inr h)) (fun e' h=>a7.2 (Or.inr h)) ⟨x0,a7.2 (Or.inl hx0),hfx0⟩).1 e h2'
      have hS_ne:∀ e'∈b4 c.a O,∃ e∈b4 c.b S,j8 e e'=true:=by
       intro e' he'
       rcases a7.1 he' with h1' | h2'
       · by_cases hne:c.b=[]
         · obtain ⟨u,hu⟩:=hcb0 hne
           rw [hu,List.mem_singleton] at h1' hx0
           subst h1' hx0
           exact ⟨f,a7.2 (Or.inr hfS),hfx0⟩
         · obtain ⟨e,he,hh⟩:=(hc_ne hne).1 e' h1'
           exact ⟨e,a7.2 (Or.inl he),by rw [l4];exact hh⟩
       · exact (hconn_old (S':=b4 c.b S) (O':=b4 c.a O) (fun e' h=>a7.2 (Or.inr h)) (fun e' h=>a7.2 (Or.inr h)) ⟨x0,a7.2 (Or.inl hx0),hfx0⟩).2 e' h2'
      obtain ⟨cs',hk,hcm',hd',hcov'⟩:=ih0 (b4 c.b S) (b4 c.a O) Q hcs' hcsd0.2 hQ hQd
       (fun c1 hc1 c2 hc2=>hcsQ c1 (by simp [hc1]) c2 hc2)
       (fun e he=>(a7.1 he).elim (fun h=>by rw [← h1k];exact up hb e h) (hS e))
       (fun e he=>(a7.1 he).elim (fun h=>by rw [← hκe];exact up ha e h) (hO e))
       (w6 hndb hSnd (hdisjS_of_nohit (fun e h=>List.mem_append_right _ h) hhb))
       (w6 hnda hOnd (fun e h=>hdisjO e (List.mem_append_left _ h)))
       (a7.2 (Or.inr hfS))
       (fun h=>by exfalso;have:x0∈b4 c.a O:=a7.2 (Or.inl hx0);rw [h] at this;simp at this)
       (fun _=>⟨hO_ne,hS_ne⟩)
       (fun c' hc' e1 he1=>⟨fun e2 he2=>(a7.1 he2).elim
        (fun h=>hcs_so c' hc' e1 he1 e2 (List.mem_append_left _ h))
        ((hcsSO c' (by simp [hc']) e1 he1).1 e2),
        fun e2 he2 hne=>(a7.1 he2).elim
         (fun h=>hcs_so c' hc' e1 he1 e2 (List.mem_append_right _ h))
         (fun h=>(hcsSO c' (by simp [hc']) e1 he1).2 e2 h hne)⟩)
       (fun c' hc' e1 he1 e2 he2=>by
        rw [List.mem_append] at he2
        rcases he2 with h | h <;> rcases a7.1 h with h1' | h2'
        · rw [l4];exact hcsQ c (by simp) c' hc' e2 (List.mem_append_right _ h1') e1 he1
        · exact hQSO c' hc' e1 he1 e2 (List.mem_append_left _ h2')
        · rw [l4];exact hcsQ c (by simp) c' hc' e2 (List.mem_append_left _ h1') e1 he1
        · exact hQSO c' hc' e1 he1 e2 (List.mem_append_right _ h2'))
       (fun e he hex=>by
        rcases hcov0 e he hex with h | h | ⟨c',hc',hce⟩ | ⟨c',hc',hce⟩
        · exact Or.inl (a7.2 (Or.inr h))
        · exact Or.inr (Or.inl (a7.2 (Or.inr h)))
        · rcases List.mem_cons.1 hc' with rfl | hc'
          · rcases hce with h1' | h2'
            · exact Or.inr (Or.inl (a7.2 (Or.inl h1')))
            · exact Or.inl (a7.2 (Or.inl h2'))
          · exact Or.inr (Or.inr (Or.inl ⟨c',hc',hce⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨c',hc',hce⟩)))
      refine ⟨cs',fun k=>?_,hcm',hd',hcov'⟩
      change @Bool.rec (fun _=>Bool) _
       (@Bool.rec (fun _=>Bool) (D8 k f cs0 (b4 c.b S) (b4 c.a O) Q) false (g3 f c.b))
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
          exact ⟨e',a7.2 (Or.inl he'),hh⟩
        · exact (hconn_old (S':=b4 c.a S) (O':=b4 c.b O) (fun e' h=>a7.2 (Or.inr h)) (fun e' h=>a7.2 (Or.inr h)) ⟨x0,a7.2 (Or.inl hx0),hfx0⟩).1 e h2'
       have hS_ne:∀ e'∈b4 c.b O,∃ e∈b4 c.a S,j8 e e'=true:=by
        intro e' he'
        rcases a7.1 he' with h1' | h2'
        · obtain ⟨e,he,hh⟩:=(hcb1 hne).2 e' h1'
          exact ⟨e,a7.2 (Or.inl he),hh⟩
        · exact (hconn_old (S':=b4 c.a S) (O':=b4 c.b O) (fun e' h=>a7.2 (Or.inr h)) (fun e' h=>a7.2 (Or.inr h)) ⟨x0,a7.2 (Or.inl hx0),hfx0⟩).2 e' h2'
       obtain ⟨cs',hk,hcm',hd',hcov'⟩:=ih0 (b4 c.a S) (b4 c.b O) Q hcs' hcsd0.2 hQ hQd
        (fun c1 hc1 c2 hc2=>hcsQ c1 (by simp [hc1]) c2 hc2)
        (fun e he=>(a7.1 he).elim (fun h=>by rw [← hκe];exact up ha e h) (hS e))
        (fun e he=>(a7.1 he).elim (fun h=>by rw [← h1k];exact up hb e h) (hO e))
        (w6 hnda hSnd (hdisjS_of_nohit (fun e h=>List.mem_append_left _ h) hha))
        (w6 hndb hOnd (fun e h=>hdisjO e (List.mem_append_right _ h)))
        (a7.2 (Or.inr hfS))
        (fun h=>by exfalso;have:x0∈b4 c.b O:=a7.2 (Or.inl hx0);rw [h] at this;simp at this)
        (fun _=>⟨hO_ne,hS_ne⟩)
        (fun c' hc' e1 he1=>⟨fun e2 he2=>(a7.1 he2).elim
         (fun h=>hcs_so c' hc' e1 he1 e2 (List.mem_append_right _ h))
         ((hcsSO c' (by simp [hc']) e1 he1).1 e2),
         fun e2 he2 hne=>(a7.1 he2).elim
          (fun h=>hcs_so c' hc' e1 he1 e2 (List.mem_append_left _ h))
          (fun h=>(hcsSO c' (by simp [hc']) e1 he1).2 e2 h hne)⟩)
        (fun c' hc' e1 he1 e2 he2=>by
         rw [List.mem_append] at he2
         rcases he2 with h | h <;> rcases a7.1 h with h1' | h2'
         · rw [l4];exact hcsQ c (by simp) c' hc' e2 (List.mem_append_left _ h1') e1 he1
         · exact hQSO c' hc' e1 he1 e2 (List.mem_append_left _ h2')
         · rw [l4];exact hcsQ c (by simp) c' hc' e2 (List.mem_append_right _ h1') e1 he1
         · exact hQSO c' hc' e1 he1 e2 (List.mem_append_right _ h2'))
        (fun e he hex=>by
         rcases hcov0 e he hex with h | h | ⟨c',hc',hce⟩ | ⟨c',hc',hce⟩
         · exact Or.inl (a7.2 (Or.inr h))
         · exact Or.inr (Or.inl (a7.2 (Or.inr h)))
         · rcases List.mem_cons.1 hc' with rfl | hc'
           · rcases hce with h1' | h2'
             · exact Or.inl (a7.2 (Or.inl h1'))
             · exact Or.inr (Or.inl (a7.2 (Or.inl h2')))
           · exact Or.inr (Or.inr (Or.inl ⟨c',hc',hce⟩))
         · exact Or.inr (Or.inr (Or.inr ⟨c',hc',hce⟩)))
       refine ⟨cs',fun k=>?_,hcm',hd',hcov'⟩
       change @Bool.rec (fun _=>Bool)
        (@Bool.rec (fun _=>Bool) _ (D8 k f cs0 (b4 c.a S) (b4 c.b O) Q) (g3 f c.b))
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
        · rw [List.mem_append] at he2
          rcases he2 with hS' | hO'
          · by_cases hef:e2=f
            · subst hef;rw [l4]
              rw [List.mem_append] at he1
              exact he1.elim (hnohit_mem hha e1) (hnohit_mem hhb e1)
            · exact (hcsSO c' (by simp) e1 he1).2 e2 hS' hef
          · exact (hcsSO c' (by simp) e1 he1).1 e2 hO'
        · exact hQSO c' hc' e1 he1 e2 he2
       obtain ⟨cs',hk,hcm',hd',hcov'⟩:=ih0 S O (c::Q) hcs' hcsd0.2 hQ' hQd' hcsQ' hS hO hSnd hOnd hfS hO0 hO1
        (fun c' hc'=>hcsSO c' (by simp [hc'])) hQSO'
        (fun e he hex=>by
         rcases hcov0 e he hex with h | h | ⟨c',hc',hce⟩ | ⟨c',hc',hce⟩
         · exact Or.inl h
         · exact Or.inr (Or.inl h)
         · rcases List.mem_cons.1 hc' with rfl | hc'
           · exact Or.inr (Or.inr (Or.inr ⟨c',by simp,hce⟩))
           · exact Or.inr (Or.inr (Or.inl ⟨c',hc',hce⟩))
         · exact Or.inr (Or.inr (Or.inr ⟨c',by simp [hc'],hce⟩)))
       refine ⟨cs',fun k=>?_,hcm',hd',hcov'⟩
       change @Bool.rec (fun _=>Bool)
        (@Bool.rec (fun _=>Bool) (D8 k f cs0 S O (c::Q)) _ (g3 f c.b))
        _ (g3 f c.a)=k cs'
       rw [hha,hhb];exact hk k
   obtain ⟨cs1,hk1,hcm1,hd1,hcov1⟩:=hstep cs [f] [] [] h2 h2d (by simp) (by simp [g7]) (by simp)
    (fun e he=>by simp at he;subst he;exact ⟨by simp,hfx,rfl⟩)
    (by simp) (by simp) (by simp) (by simp) (fun _=>rfl) (by simp)
    (fun c hc e1 he1=>⟨by simp,fun e2 he2 hne=>by simp at he2;exact absurd he2 hne⟩)
    (by simp)
    (fun e he hex=>by
     rcases List.mem_cons.1 he with rfl | he
     · exact Or.inl (by simp)
     · exact Or.inr (Or.inr (Or.inl (hcov e he hex))))
   obtain ⟨cs2,hk2,hcm2,hd2,hcov2⟩:=ih (f::r) cs1 (fun x hx=>h1 x (by simp [hx])) hinj' hrefl' hcm1 hd1 hcov1
    (fun x hx w' hw' hxx hwx hh=>by
     rcases List.mem_cons.1 hw' with rfl | hw'
     · exact h4.1 x hx hfx hxx hh
     · exact h3 x (by simp [hx]) w' hw' hxx hwx hh) h4.2
   refine ⟨cs2,fun k=>?_,fun c hc=>liftCm (hcm2 c hc),hd2,fun e he hex=>hcov2 e ((mv e).2 he) hex⟩
   change @Bool.rec (fun _=>Bool) (D8 _ f cs [f] [] []) _ (Nat.beq f.x 0)=_
   rw [h0,hk1];exact hk2 k
lemma v5 {tm fm:ℕ} {S P:Finset ℕ} {hi:ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hKP:k7 tm fm S P true hi f env c Pi) {mode:Bool} {v:List W} {xs prom rem:List X} (hrep:Rep v S) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (haux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt) (hpromSub:∀ u∈prom,u∈xs) (hpromCov:∀ y∈S,y∈P->∃ u∈prom,u.w.tt=y) (hremSub:∀ u∈rem,u∈xs/\u.w.tt∉P) (hremAll:∀ y∈S,y∉P->∃ e∈rem,e.w.tt=y) (hndR:(rem.map (fun e=>e.w.tt)).Nodup):u0 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) prom rem rem []=true:=by
 have hmemS:∀ e∈xs,e.w.tt∈S:=fun e he=>hrep.mem.2 ⟨e.w,hmap▸List.mem_map_of_mem he,rfl⟩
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
  · exact Or.inl (q2 e (l7.2 ⟨he,hx0⟩))
  · obtain ⟨cm,hcm,hecm⟩:=hcs_cov' e he hx0
    by_cases hcb:cm.b=[]
    · rcases hecm with ha | hb
      · exact Or.inl (q3 cm hcm hcb e ha)
      · rw [hcb] at hb;simp at hb
    · exact Or.inr (Or.inr (Or.inr ⟨cm,q4 cm hcm hcb,hecm⟩))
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
 have hmemS:∀ e∈xs,e.w.tt∈S:=fun e he=>hrep.mem.2 ⟨e.w,hmap▸List.mem_map_of_mem he,rfl⟩
 cases mode with
 | true=>rfl
 | false =>
  unfold y8;simp only [bR,Bool.cond_false]
  have hauxX:∀ e∈xs,e.w.aux=c6 false fm e.w.tt:=fun e he=>haux e.w (hmap▸List.mem_map_of_mem he)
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
  have:xs.map (fun u=>u.w.tt)=v.map W.tt:=by rw [← hmap,List.map_map];rfl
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
  have:xs.map (fun u=>u.w.tt)=v.map W.tt:=by rw [← hmap,List.map_map];rfl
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
lemma J3:∀ (js:List (ℕ×X)) (best:ℕ×X) (acc:List (ℕ×X)),
 let pr:=j6 js best acc
 pr.2.length=js.length + acc.length /\
 ((pr.1::pr.2.map Prod.snd).Perm (best.2::(js++acc).map Prod.snd)):=by
 intro js
 induction js with
 | nil =>
  intro best acc
  exact ⟨by simp [j6],List.Perm.refl _⟩
 | cons cur rest ih =>
  intro best acc
  have hstep:j6 (cur::rest) best acc =
   @Bool.rec (fun _=>X×List (ℕ×X))
    (j6 rest cur (best::acc)) (j6 rest best (cur::acc)) (Nat.ble cur.1 best.1):=rfl
  dsimp only;rw [hstep]
  cases Nat.ble cur.1 best.1 with
  | true =>
   obtain ⟨hl,hp⟩:=ih best (cur::acc)
   refine ⟨by dsimp only;rw [hl];simp;omega,hp.trans ?_⟩
   simp only [List.cons_append,List.map_append,List.map_cons]
   exact List.Perm.cons _ List.perm_middle
  | false =>
   obtain ⟨hl,hp⟩:=ih cur (best::acc)
   refine ⟨by dsimp only;rw [hl];simp;omega,hp.trans ?_⟩
   simp only [List.cons_append,List.map_append,List.map_cons]
   exact (List.Perm.cons _ List.perm_middle).trans (List.Perm.swap _ _ _)
lemma I4 (u:X):∀ (js:List (ℕ×X)),(C2 u js).length=js.length/\(C2 u js).map Prod.snd=js.map Prod.snd:=by
 intro js
 induction js with
 | nil=>exact ⟨rfl,rfl⟩
 | cons p t ih =>
  change (@Bool.rec (fun _=>List (ℕ×X)) (p::C2 u t) ((Nat.add p.1 32,p.2)::C2 u t) (j8 u p.2)).length=(p::t).length /\
   (@Bool.rec (fun _=>List (ℕ×X)) (p::C2 u t) ((Nat.add p.1 32,p.2)::C2 u t) (j8 u p.2)).map Prod.snd=(p::t).map Prod.snd
  cases j8 u p.2 <;> simp [ih.1,ih.2]
lemma E3:∀ (fuel rem:List (ℕ×X)),fuel.length=rem.length->(A3 fuel rem).Perm (rem.map Prod.snd):=by
 intro fuel
 induction fuel with
 | nil =>
  intro rem hlen
  cases rem with
  | nil=>exact List.Perm.refl _
  | cons _ _=>simp at hlen
 | cons _ ft ih =>
  intro rem hlen
  cases rem with
  | nil=>simp at hlen
  | cons h t =>
   simp only [List.length_cons,Nat.succ.injEq] at hlen
   change (j6 t h []).1::A3 ft (C2 (j6 t h []).1 (j6 t h []).2) |>.Perm ((h::t).map Prod.snd)
   obtain ⟨hpl,hpp⟩:=J3 t h []
   have hlen':ft.length=(C2 (j6 t h []).1 (j6 t h []).2).length:=by
    rw [(I4 _ _).1,hpl,List.length_nil,Nat.add_zero,hlen]
   have hrec:=ih _ hlen'
   rw [(I4 _ _).2] at hrec
   have hp2:((j6 t h []).1::(j6 t h []).2.map Prod.snd).Perm (h.2::t.map Prod.snd):=by
    simpa using hpp
   exact (List.Perm.cons _ hrec).trans hp2
lemma z9 (all:List X) :
 ∀ (xs:List X) (js:List (ℕ×X)) (fr:List X),
  xs.Nodup->(js.map Prod.snd).Nodup ->
  (∀ e∈xs,e∉js.map Prod.snd) ->
  let pr:=p5 xs all js fr
  pr.1.Nodup /\
  (∀ e∈pr.1,e∈xs\/e∈js.map Prod.snd) /\
  (∀ e∈pr.2,e∈xs\/e∈fr) /\
  (∀ e∈xs,e∈pr.1\/e∈pr.2) /\
  (∀ e∈js.map Prod.snd,e∈pr.1) /\
  (∀ e∈fr,e∈pr.2):=by
 intro xs
 induction xs with
 | nil =>
  intro js fr _ hjs _
  have hp:=E3 js js rfl
  exact ⟨hp.nodup_iff.2 hjs,fun _ h=>Or.inr (hp.subset h),fun _ h=>Or.inr h,by simp,fun _ h=>hp.symm.subset h,fun _ h=>h⟩
 | cons a rest ih =>
  intro js fr hnd hjs hdisj
  rw [List.nodup_cons] at hnd
  have hrest_disj:∀ e∈rest,e∉js.map Prod.snd:=fun e he=>hdisj e (by simp [he])
  have go_fr:let pr:=p5 rest all js (a::fr)
   pr.1.Nodup/\(∀ e∈pr.1,e∈a::rest\/e∈js.map Prod.snd) /\
   (∀ e∈pr.2,e∈a::rest\/e∈fr)/\(∀ e∈a::rest,e∈pr.1\/e∈pr.2) /\
   (∀ e∈js.map Prod.snd,e∈pr.1)/\(∀ e∈fr,e∈pr.2):=by
   obtain ⟨q1,q2,q3,q4,q5,q6⟩:=ih js (a::fr) hnd.2 hjs hrest_disj
   refine ⟨q1,fun e he=>(q2 e he).imp (fun h=>by simp [h]) id,?_,?_,q5,fun e he=>q6 e (by simp [he])⟩
   · intro e he;rcases q3 e he with h | h
     · exact Or.inl (by simp [h])
     · rcases List.mem_cons.1 h with rfl | h;exact Or.inl (by simp);exact Or.inr h
   · intro e he;rcases List.mem_cons.1 he with rfl | he
     · exact Or.inr (q6 e (by simp))
     · exact q4 e he
  dsimp only [p5]
  cases Nat.beq a.x 0 with
  | true=>exact go_fr
  | false =>
   rw [m5]
   cases Nat.beq (M7 a all) 0 with
   | true=>exact go_fr
   | false =>
    have ha_not:a∉js.map Prod.snd:=hdisj a (by simp)
    have hjs':(((M7 a all,a)::js).map Prod.snd).Nodup:=List.nodup_cons.2 ⟨ha_not,hjs⟩
    have hdisj':∀ e∈rest,e∉((M7 a all,a)::js).map Prod.snd:=fun e he hm=>by
     rcases List.mem_cons.1 hm with rfl | hmj
     · exact hnd.1 he
     · exact hrest_disj e he hmj
    obtain ⟨q1,q2,q3,q4,q5,q6⟩:=ih ((M7 a all,a)::js) fr hnd.2 hjs' hdisj'
    refine ⟨q1,?_,fun e he=>(q3 e he).imp (fun h=>by simp [h]) id,?_,?_,q6⟩
    · intro e he;rcases q2 e he with h | h
      · exact Or.inl (by simp [h])
      · rcases List.mem_cons.1 h with rfl | hmj
        · exact Or.inl (by simp)
        · exact Or.inr hmj
    · intro e he;rcases List.mem_cons.1 he with rfl | he
      · exact Or.inl (q5 e (by simp))
      · exact q4 e he
    · intro e he;exact q5 e (by simp [he])
lemma o5 (a:X) (xm ym:ℕ) (l:List X) (h:g3 a l=false):m8 a xm ym l=false:=by
 unfold m8;cases Nat.beq (Nat.land a.x xm) 0 <;> cases Nat.beq (Nat.land a.y ym) 0 <;> simp [h]
lemma f7 (s b:Bool) {r:Bool} (hr:r=true):@Bool.rec (fun _=>Bool) (@Bool.rec (fun _=>Bool) true r b) true s=true:=by
 cases s <;> cases b <;> simp [hr]
lemma K2 {tm fm:ℕ} {S:Finset ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hKS:KS tm fm S 2 f env c Pi) {mode:Bool} (hmode:mode=false) {v:List W} {xs free:List X} (hrep:Rep v S) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (haux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt) (hfrsub:∀ e∈free,e∈xs):∀ (jobs l0 l1:List X) (x1 y1:ℕ) (l2:List X) (x2 y2:ℕ),jobs.Nodup->(∀ e∈jobs,e∈xs)->(∀ e∈jobs,e∉l0/\e∉l1/\e∉l2)->(∀ e∈l0,e∈xs/\c e.w.tt=0)->(∀ e∈l1,e∈xs/\c e.w.tt=1)->(∀ e∈l2,e∈xs/\c e.w.tt=2)->(∀ e∈xs,c e.w.tt=1->e∈l1\/e∈jobs\/e∈free)->(∀ e∈xs,c e.w.tt=2->e∈l2\/e∈jobs\/e∈free)->(∀ t,x1.testBit t=true->∃ a∈S,c a=1/\∃ i,TF tm fm t i/\Uq S a t i)->(∀ i,y1.testBit i=true->∃ a∈S,c a=1/\∃ t,TF tm fm t i/\Uq S a t i)->(∀ t,x2.testBit t=true->∃ a∈S,c a=2/\∃ i,TF tm fm t i/\Uq S a t i)->(∀ i,y2.testBit i=true->∃ a∈S,c a=2/\∃ t,TF tm fm t i/\Uq S a t i)->z8 mode (bif mode then a6 fm else a6 tm) free jobs l0 l1 x1 y1 l2 x2 y2=true:=by
 intro jobs
 have hauxX:∀ e∈xs,e.w.aux=c6 mode (bif mode then tm else fm) e.w.tt:=fun e he =>
  haux e.w (hmap▸List.mem_map_of_mem he)
 have hmemS:∀ e∈xs,e.w.tt∈S:=fun e he=>hrep.mem.2 ⟨e.w,hmap▸List.mem_map_of_mem he,rfl⟩
 have hndX:(xs.map (fun a=>a.w.tt)).Nodup:=by
  have:xs.map (fun a=>a.w.tt)=v.map W.tt:=by rw [← hmap,List.map_map];rfl
  rw [this];exact hrep.1
 have hinj:∀ e1∈xs,∀ e2∈xs,e1.w.tt=e2.w.tt->e1=e2:=k9 hndX
 have noHit:∀ {a:X} {L:List X} {k:ℕ},a∈xs->a∉L->c a.w.tt=k ->
  (∀ e∈L,e∈xs/\c e.w.tt=k)->g3 a L=false:=by
  intro a L k haxs haL hca hL
  refine v9 fun e he=>?_
  cases hh:j8 a e with
  | false=>rfl
  | true =>
   exfalso
   obtain ⟨hexs,hce⟩:=hL e he
   have hne:a.w.tt≠e.w.tt:=fun eq=>haL (hinj a haxs e hexs eq▸he)
   exact hKS.ht_ne (hmemS a haxs) (hmemS e hexs) hne (n6 (hxok a haxs) (hxok e hexs) hh) (hca.trans hce.symm)
 induction jobs with
 | nil=>intros;rfl
 | cons a rest ih =>
  intro l0 l1 x1 y1 l2 x2 y2 hnd hsub hdisj hl0 hl1 hl2 hc1 hc2 hx1 hy1 hx2 hy2
  rw [List.nodup_cons] at hnd
  have haxs:a∈xs:=hsub a (by simp)
  have hrest:∀ e∈rest,e∈xs:=fun e he=>hsub e (by simp [he])
  have ha_c:=hKS.lab a.w.tt (hmemS a haxs)
  have hbase:∀ e∈b4 rest free,e∈xs:=fun e he=>(a7.1 he).elim (hrest e) (hfrsub e)
  have hcov1:∀ {L1:List X},(∀ e∈L1,e∈xs)->(∀ e∈xs,c e.w.tt=1->e∈L1\/e∈rest\/e∈free) ->
   ∀ y∈S,1 ≤ c y->c y ≤ 1->∃ e∈b4 L1 (b4 rest free),e.w.tt=y:=by
   intro L1 _ hL1 y hyS hc_lo hc_hi
   have hcy:c y=1:=by omega
   obtain ⟨w,hwv,rfl⟩:=hrep.mem.1 hyS
   obtain ⟨e,hexs,rfl⟩:=List.mem_map.1 (hmap.symm▸hwv)
   rcases hL1 e hexs hcy with h1 | h2 | h3
   · exact ⟨e,a7.2 (Or.inl h1),rfl⟩
   · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inl h2))),rfl⟩
   · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inr h3))),rfl⟩
  have hcov2:∀ {L1 L2:List X},(∀ e∈L1,e∈xs)->(∀ e∈L2,e∈xs) ->
   (∀ e∈xs,c e.w.tt=1->e∈L1\/e∈rest\/e∈free) ->
   (∀ e∈xs,c e.w.tt=2->e∈L2\/e∈rest\/e∈free) ->
   ∀ y∈S,1 ≤ c y->c y ≤ 2->∃ e∈b4 L2 (b4 L1 (b4 rest free)),e.w.tt=y:=by
   intro L1 L2 _ _ hL1 hL2 y hyS hc_lo hc_hi
   obtain ⟨w,hwv,rfl⟩:=hrep.mem.1 hyS
   obtain ⟨e,hexs,rfl⟩:=List.mem_map.1 (hmap.symm▸hwv)
   have hcy:c e.w.tt=1\/c e.w.tt=2:=by omega
   rcases hcy with hcy | hcy
   · rcases hL1 e hexs hcy with h1 | h2 | h3
     · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inl h1))),rfl⟩
     · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inr (a7.2 (Or.inl h2))))),rfl⟩
     · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inr (a7.2 (Or.inr h3))))),rfl⟩
   · rcases hL2 e hexs hcy with h1 | h2 | h3
     · exact ⟨e,a7.2 (Or.inl h1),rfl⟩
     · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inr (a7.2 (Or.inl h2))))),rfl⟩
     · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inr (a7.2 (Or.inr h3))))),rfl⟩
  have liftX:∀ {xm:ℕ} {k:ℕ},c a.w.tt=k ->
   (∀ t,xm.testBit t=true->∃ u∈S,c u=k/\∃ i,TF tm fm t i/\Uq S u t i) ->
   ∀ t,(Nat.lor xm a.x).testBit t=true->∃ u∈S,c u=k/\∃ i,TF tm fm t i/\Uq S u t i:=by
   intro xm k hca' hxm t ht
   change (xm|||a.x).testBit t=true at ht
   rw [Nat.testBit_or,Bool.or_eq_true] at ht
   rcases ht with ht | ht
   · exact hxm t ht
   · exact ⟨a.w.tt,hmemS a haxs,hca',((hxok a haxs).1 t).1 ht⟩
  have liftY:∀ {ym:ℕ} {k:ℕ},c a.w.tt=k ->
   (∀ i,ym.testBit i=true->∃ u∈S,c u=k/\∃ t,TF tm fm t i/\Uq S u t i) ->
   ∀ i,(Nat.lor ym a.y).testBit i=true->∃ u∈S,c u=k/\∃ t,TF tm fm t i/\Uq S u t i:=by
   intro ym k hca' hym i hi
   change (ym|||a.y).testBit i=true at hi
   rw [Nat.testBit_or,Bool.or_eq_true] at hi
   rcases hi with hi | hi
   · exact hym i hi
   · exact ⟨a.w.tt,hmemS a haxs,hca',((hxok a haxs).2 i).1 hi⟩
  have hdisj_rest:∀ e∈rest,e∉l0/\e∉l1/\e∉l2:=fun e he=>hdisj e (by simp [he])
  have hc1_not_a:c a.w.tt≠1->∀ e∈xs,c e.w.tt=1->e∈l1\/e∈rest\/e∈free:=fun hne e he hce=>by
   rcases hc1 e he hce with h1 | h2 | h3
   · exact Or.inl h1
   · rcases List.mem_cons.1 h2 with rfl | h2;exact absurd hce hne;exact Or.inr (Or.inl h2)
   · exact Or.inr (Or.inr h3)
  have hc2_not_a:c a.w.tt≠2->∀ e∈xs,c e.w.tt=2->e∈l2\/e∈rest\/e∈free:=fun hne e he hce=>by
   rcases hc2 e he hce with h1 | h2 | h3
   · exact Or.inl h1
   · rcases List.mem_cons.1 h2 with rfl | h2;exact absurd hce hne;exact Or.inr (Or.inl h2)
   · exact Or.inr (Or.inr h3)
  have hcases:c a.w.tt=0\/c a.w.tt=1\/c a.w.tt=2:=by omega
  rcases hcases with hca0 | hca1 | hca2
  · have hh0:g3 a l0=false:=noHit haxs (hdisj a (by simp)).1 hca0 hl0
    have hc1':=hc1_not_a (by omega)
    have hc2':=hc2_not_a (by omega)
    have hr1:n9 mode (bif mode then a6 fm else a6 tm) x1 y1 (b4 l1 (b4 rest free))=true :=
     f8 hKS (by omega) hmode (fun e he=>hauxX e ((a7.1 he).elim (fun h=>(hl1 e h).1) (hbase e)))
      hx1 hy1 (hcov1 (fun e h=>(hl1 e h).1) hc1')
    have hr2:n9 mode (bif mode then a6 fm else a6 tm) x2 y2 (b4 l2 (b4 l1 (b4 rest free)))=true :=
     f8 hKS (by omega) hmode (fun e he=>hauxX e ((a7.1 he).elim (fun h=>(hl2 e h).1)
      (fun h=>(a7.1 h).elim (fun h'=>(hl1 e h').1) (hbase e))))
      hx2 hy2 (hcov2 (fun e h=>(hl1 e h).1) (fun e h=>(hl2 e h).1) hc1' hc2')
    have hrec:=ih (a::l0) l1 x1 y1 l2 x2 y2 hnd.2 hrest
     (fun e he=>⟨fun hm=>(List.mem_cons.1 hm).elim (fun eq=>hnd.1 (eq▸he)) (hdisj_rest e he).1,
      (hdisj_rest e he).2.1,(hdisj_rest e he).2.2⟩)
     (fun e he=>(List.mem_cons.1 he).elim (fun eq=>eq▸⟨haxs,hca0⟩) (hl0 e)) hl1 hl2
     hc1' hc2' hx1 hy1 hx2 hy2
    have hr1':c7 (bif mode then a6 fm else a6 tm) x1 y1 l1 rest free=true:=by
     rw [i8];exact hr1
    have hr2':e0 (bif mode then a6 fm else a6 tm) x2 y2 l2 l1 rest free=true:=by
     rw [o3];exact hr2
    change @Bool.rec (fun _=>Bool)
     (@Bool.rec (fun _=>Bool)
      (@Bool.rec (fun _=>Bool)
       (@Bool.rec (fun _=>Bool) false
        (@Bool.rec (fun _=>Bool) false
         (z8 mode (bif mode then a6 fm else a6 tm) free rest (a::l0) l1 x1 y1 l2 x2 y2)
         (@Bool.rec (fun _=>Bool)
          (@Bool.rec (fun _=>Bool) true (e0 _ x2 y2 l2 l1 rest free) (D1 l2))
          true (d8 a x2 y2)))
        (@Bool.rec (fun _=>Bool)
         (@Bool.rec (fun _=>Bool) true (c7 _ x1 y1 l1 rest free) (D1 l1))
         true (d8 a x1 y1)))
       false (g3 a l0))
      true _)
     true _=true
    rw [hh0,f7 (d8 a x1 y1) (D1 l1) hr1',f7 (d8 a x2 y2) (D1 l2) hr2',hrec]
    cases @Bool.rec (fun _=>Bool) _ false (m8 a x2 y2 l2) <;>
     cases @Bool.rec (fun _=>Bool) _ false (m8 a x1 y1 l1) <;> rfl
  · have hh1:g3 a l1=false:=noHit haxs (hdisj a (by simp)).2.1 hca1 hl1
    have hc1':∀ e∈xs,c e.w.tt=1->e∈a::l1\/e∈rest\/e∈free:=fun e he hce=>by
     rcases hc1 e he hce with h1 | h2 | h3
     · exact Or.inl (by simp [h1])
     · rcases List.mem_cons.1 h2 with rfl | h2;exact Or.inl (by simp);exact Or.inr (Or.inl h2)
     · exact Or.inr (Or.inr h3)
    have hc2':=hc2_not_a (by omega)
    have hl1':∀ e∈a::l1,e∈xs/\c e.w.tt=1:=fun e he=>(List.mem_cons.1 he).elim (fun eq=>eq▸⟨haxs,hca1⟩) (hl1 e)
    have hx1':=liftX hca1 hx1
    have hy1':=liftY hca1 hy1
    have hr1:n9 mode (bif mode then a6 fm else a6 tm) (Nat.lor x1 a.x) (Nat.lor y1 a.y)
     (b4 (a::l1) (b4 rest free))=true :=
     f8 hKS (by omega) hmode (fun e he=>hauxX e ((a7.1 he).elim (fun h=>(hl1' e h).1) (hbase e)))
      hx1' hy1' (hcov1 (fun e h=>(hl1' e h).1) hc1')
    have hrec:=ih l0 (a::l1) (Nat.lor x1 a.x) (Nat.lor y1 a.y) l2 x2 y2 hnd.2 hrest
     (fun e he=>⟨(hdisj_rest e he).1,
      fun hm=>(List.mem_cons.1 hm).elim (fun eq=>hnd.1 (eq▸he)) (hdisj_rest e he).2.1,
      (hdisj_rest e he).2.2⟩)
     hl0 hl1' hl2 hc1' hc2' hx1' hy1' hx2 hy2
    have hr1':c7 (bif mode then a6 fm else a6 tm) (Nat.lor x1 a.x) (Nat.lor y1 a.y) (a::l1) rest free=true:=by
     rw [i8];exact hr1
    change @Bool.rec (fun _=>Bool)
     (@Bool.rec (fun _=>Bool) _ true
      (@Bool.rec (fun _=>Bool)
       (stA (Nat.lor x1 a.x) fun nx1=>stA (Nat.lor y1 a.y) fun ny1 =>
        @Bool.rec (fun _=>Bool) false
         (z8 mode (bif mode then a6 fm else a6 tm) free rest l0 (a::l1) nx1 ny1 l2 x2 y2)
         (@Bool.rec (fun _=>Bool) true (c7 _ nx1 ny1 (a::l1) rest free) (o8 l1)))
       false (m8 a x1 y1 l1)))
     true _=true
    rw [o5 a x1 y1 l1 hh1];simp only [m5]
    rw [v3 (o8 l1) hr1',hrec]
    cases @Bool.rec (fun _=>Bool) _ false (m8 a x2 y2 l2) <;> rfl
  · have hh2:g3 a l2=false:=noHit haxs (hdisj a (by simp)).2.2 hca2 hl2
    have hc1':=hc1_not_a (by omega)
    have hc2':∀ e∈xs,c e.w.tt=2->e∈a::l2\/e∈rest\/e∈free:=fun e he hce=>by
     rcases hc2 e he hce with h1 | h2 | h3
     · exact Or.inl (by simp [h1])
     · rcases List.mem_cons.1 h2 with rfl | h2;exact Or.inl (by simp);exact Or.inr (Or.inl h2)
     · exact Or.inr (Or.inr h3)
    have hl2':∀ e∈a::l2,e∈xs/\c e.w.tt=2:=fun e he=>(List.mem_cons.1 he).elim (fun eq=>eq▸⟨haxs,hca2⟩) (hl2 e)
    have hx2':=liftX hca2 hx2
    have hy2':=liftY hca2 hy2
    have hr1:n9 mode (bif mode then a6 fm else a6 tm) x1 y1 (b4 l1 (b4 rest free))=true :=
     f8 hKS (by omega) hmode (fun e he=>hauxX e ((a7.1 he).elim (fun h=>(hl1 e h).1) (hbase e)))
      hx1 hy1 (hcov1 (fun e h=>(hl1 e h).1) hc1')
    have hr2:n9 mode (bif mode then a6 fm else a6 tm) (Nat.lor x2 a.x) (Nat.lor y2 a.y)
     (b4 (a::l2) (b4 l1 (b4 rest free)))=true :=
     f8 hKS (by omega) hmode (fun e he=>hauxX e ((a7.1 he).elim (fun h=>(hl2' e h).1)
      (fun h=>(a7.1 h).elim (fun h'=>(hl1 e h').1) (hbase e))))
      hx2' hy2' (hcov2 (fun e h=>(hl1 e h).1) (fun e h=>(hl2' e h).1) hc1' hc2')
    have hrec:=ih l0 l1 x1 y1 (a::l2) (Nat.lor x2 a.x) (Nat.lor y2 a.y) hnd.2 hrest
     (fun e he=>⟨(hdisj_rest e he).1,(hdisj_rest e he).2.1,
      fun hm=>(List.mem_cons.1 hm).elim (fun eq=>hnd.1 (eq▸he)) (hdisj_rest e he).2.2⟩)
     hl0 hl1 hl2' hc1' hc2' hx1 hy1 hx2' hy2'
    have hr1':c7 (bif mode then a6 fm else a6 tm) x1 y1 l1 rest free=true:=by
     rw [i8];exact hr1
    have hr2':e0 (bif mode then a6 fm else a6 tm) (Nat.lor x2 a.x) (Nat.lor y2 a.y) (a::l2) l1 rest free=true:=by
     rw [o3];exact hr2
    change @Bool.rec (fun _=>Bool) _ true
     (@Bool.rec (fun _=>Bool)
      (stA (Nat.lor x2 a.x) fun nx2=>stA (Nat.lor y2 a.y) fun ny2 =>
       @Bool.rec (fun _=>Bool) false
        (@Bool.rec (fun _=>Bool) false
         (z8 mode (bif mode then a6 fm else a6 tm) free rest l0 l1 x1 y1 (a::l2) nx2 ny2)
         (@Bool.rec (fun _=>Bool)
          (@Bool.rec (fun _=>Bool) true (c7 _ x1 y1 l1 rest free) (D1 l1))
          true (d8 a x1 y1)))
        (@Bool.rec (fun _=>Bool) true (e0 _ nx2 ny2 (a::l2) l1 rest free) (o8 l2)))
      false (m8 a x2 y2 l2))=true
    rw [o5 a x2 y2 l2 hh2];simp only [m5]
    rw [v3 (o8 l2) hr2',f7 (d8 a x1 y1) (D1 l1) hr1',hrec]
lemma K1 {tm fm:ℕ} {S:Finset ℕ} {f:ℕ->ℕ->ℕ} {env:ℕ->ℕ->ℕ->Prop} {c:ℕ->ℕ} {Pi:ℕ->ℕ->ℕ->Prop} (hKS:KS tm fm S 3 f env c Pi) {mode:Bool} (hmode:mode=false) {v:List W} {xs free:List X} (hrep:Rep v S) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (haux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt) (hfrsub:∀ e∈free,e∈xs):∀ (jobs l0 l1:List X) (x1 y1:ℕ) (l2:List X) (x2 y2:ℕ) (l3:List X) (x3 y3:ℕ),jobs.Nodup->(∀ e∈jobs,e∈xs)->(∀ e∈jobs,e∉l0/\e∉l1/\e∉l2/\e∉l3)->(∀ e∈l0,e∈xs/\c e.w.tt=0)->(∀ e∈l1,e∈xs/\c e.w.tt=1)->(∀ e∈l2,e∈xs/\c e.w.tt=2)->(∀ e∈l3,e∈xs/\c e.w.tt=3)->(∀ e∈xs,c e.w.tt=1->e∈l1\/e∈jobs\/e∈free)->(∀ e∈xs,c e.w.tt=2->e∈l2\/e∈jobs\/e∈free)->(∀ e∈xs,c e.w.tt=3->e∈l3\/e∈jobs\/e∈free)->(∀ t,x1.testBit t=true->∃ a∈S,c a=1/\∃ i,TF tm fm t i/\Uq S a t i)->(∀ i,y1.testBit i=true->∃ a∈S,c a=1/\∃ t,TF tm fm t i/\Uq S a t i)->(∀ t,x2.testBit t=true->∃ a∈S,c a=2/\∃ i,TF tm fm t i/\Uq S a t i)->(∀ i,y2.testBit i=true->∃ a∈S,c a=2/\∃ t,TF tm fm t i/\Uq S a t i)->(∀ t,x3.testBit t=true->∃ a∈S,c a=3/\∃ i,TF tm fm t i/\Uq S a t i)->(∀ i,y3.testBit i=true->∃ a∈S,c a=3/\∃ t,TF tm fm t i/\Uq S a t i)->w5 mode (bif mode then a6 fm else a6 tm) free jobs l0 l1 x1 y1 l2 x2 y2 l3 x3 y3=true:=by
 intro jobs
 have hauxX:∀ e∈xs,e.w.aux=c6 mode (bif mode then tm else fm) e.w.tt:=fun e he =>
  haux e.w (hmap▸List.mem_map_of_mem he)
 have hmemS:∀ e∈xs,e.w.tt∈S:=fun e he=>hrep.mem.2 ⟨e.w,hmap▸List.mem_map_of_mem he,rfl⟩
 have hndX:(xs.map (fun a=>a.w.tt)).Nodup:=by
  have:xs.map (fun a=>a.w.tt)=v.map W.tt:=by rw [← hmap,List.map_map];rfl
  rw [this];exact hrep.1
 have hinj:∀ e1∈xs,∀ e2∈xs,e1.w.tt=e2.w.tt->e1=e2:=k9 hndX
 have noHit:∀ {a:X} {L:List X} {k:ℕ},a∈xs->a∉L->c a.w.tt=k ->
  (∀ e∈L,e∈xs/\c e.w.tt=k)->g3 a L=false:=by
  intro a L k haxs haL hca hL
  refine v9 fun e he=>?_
  cases hh:j8 a e with
  | false=>rfl
  | true =>
   exfalso
   obtain ⟨hexs,hce⟩:=hL e he
   have hne:a.w.tt≠e.w.tt:=fun eq=>haL (hinj a haxs e hexs eq▸he)
   exact hKS.ht_ne (hmemS a haxs) (hmemS e hexs) hne (n6 (hxok a haxs) (hxok e hexs) hh) (hca.trans hce.symm)
 induction jobs with
 | nil=>intros;rfl
 | cons a rest ih =>
  intro l0 l1 x1 y1 l2 x2 y2 l3 x3 y3 hnd hsub hdisj hl0 hl1 hl2 hl3 hc1 hc2 hc3 hx1 hy1 hx2 hy2 hx3 hy3
  rw [List.nodup_cons] at hnd
  have haxs:a∈xs:=hsub a (by simp)
  have hrest:∀ e∈rest,e∈xs:=fun e he=>hsub e (by simp [he])
  have ha_c:=hKS.lab a.w.tt (hmemS a haxs)
  have hbase:∀ e∈b4 rest free,e∈xs:=fun e he=>(a7.1 he).elim (hrest e) (hfrsub e)
  have hrc1:∀ {L1:List X} {X1 Y1:ℕ},(∀ e∈L1,e∈xs) ->
   (∀ e∈xs,c e.w.tt=1->e∈L1\/e∈rest\/e∈free) ->
   (∀ t,X1.testBit t=true->∃ u∈S,c u=1/\∃ i,TF tm fm t i/\Uq S u t i) ->
   (∀ i,Y1.testBit i=true->∃ u∈S,c u=1/\∃ t,TF tm fm t i/\Uq S u t i) ->
   n9 mode (bif mode then a6 fm else a6 tm) X1 Y1 (b4 L1 (b4 rest free))=true:=by
   intro L1 X1 Y1 h1s h1c hX1 hY1
   have c1sub:∀ e∈b4 L1 (b4 rest free),e∈xs:=fun e he=>(a7.1 he).elim (h1s e) (hbase e)
   refine f8 hKS (by omega) hmode (fun e he=>hauxX e (c1sub e he)) hX1 hY1 fun y hyS lo hi=>?_
   obtain ⟨w,hwv,rfl⟩:=hrep.mem.1 hyS
   obtain ⟨e,hexs,rfl⟩:=List.mem_map.1 (hmap.symm▸hwv)
   rcases h1c e hexs (by omega) with h | h | h
   · exact ⟨e,a7.2 (Or.inl h),rfl⟩
   · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inl h))),rfl⟩
   · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inr h))),rfl⟩
  have hrc2:∀ {L1 L2:List X} {X2 Y2:ℕ},(∀ e∈L1,e∈xs)->(∀ e∈L2,e∈xs) ->
   (∀ e∈xs,c e.w.tt=1->e∈L1\/e∈rest\/e∈free) ->
   (∀ e∈xs,c e.w.tt=2->e∈L2\/e∈rest\/e∈free) ->
   (∀ t,X2.testBit t=true->∃ u∈S,c u=2/\∃ i,TF tm fm t i/\Uq S u t i) ->
   (∀ i,Y2.testBit i=true->∃ u∈S,c u=2/\∃ t,TF tm fm t i/\Uq S u t i) ->
   n9 mode (bif mode then a6 fm else a6 tm) X2 Y2 (b4 L2 (b4 L1 (b4 rest free)))=true:=by
   intro L1 L2 X2 Y2 h1s h2s h1c h2c hX2 hY2
   have c1sub:∀ e∈b4 L1 (b4 rest free),e∈xs:=fun e he=>(a7.1 he).elim (h1s e) (hbase e)
   have c2sub:∀ e∈b4 L2 (b4 L1 (b4 rest free)),e∈xs:=fun e he=>(a7.1 he).elim (h2s e) (c1sub e)
   refine f8 hKS (by omega) hmode (fun e he=>hauxX e (c2sub e he)) hX2 hY2 fun y hyS lo hi=>?_
   obtain ⟨w,hwv,rfl⟩:=hrep.mem.1 hyS
   obtain ⟨e,hexs,rfl⟩:=List.mem_map.1 (hmap.symm▸hwv)
   have:c e.w.tt=1\/c e.w.tt=2:=by omega
   rcases this with hcy | hcy
   · rcases h1c e hexs hcy with h | h | h
     · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inl h))),rfl⟩
     · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inr (a7.2 (Or.inl h))))),rfl⟩
     · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inr (a7.2 (Or.inr h))))),rfl⟩
   · rcases h2c e hexs hcy with h | h | h
     · exact ⟨e,a7.2 (Or.inl h),rfl⟩
     · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inr (a7.2 (Or.inl h))))),rfl⟩
     · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inr (a7.2 (Or.inr h))))),rfl⟩
  have hrc3:∀ {L1 L2 L3:List X} {X3 Y3:ℕ},(∀ e∈L1,e∈xs)->(∀ e∈L2,e∈xs)->(∀ e∈L3,e∈xs) ->
   (∀ e∈xs,c e.w.tt=1->e∈L1\/e∈rest\/e∈free) ->
   (∀ e∈xs,c e.w.tt=2->e∈L2\/e∈rest\/e∈free) ->
   (∀ e∈xs,c e.w.tt=3->e∈L3\/e∈rest\/e∈free) ->
   (∀ t,X3.testBit t=true->∃ u∈S,c u=3/\∃ i,TF tm fm t i/\Uq S u t i) ->
   (∀ i,Y3.testBit i=true->∃ u∈S,c u=3/\∃ t,TF tm fm t i/\Uq S u t i) ->
   n9 mode (bif mode then a6 fm else a6 tm) X3 Y3 (b4 L3 (b4 L2 (b4 L1 (b4 rest free))))=true:=by
   intro L1 L2 L3 X3 Y3 h1s h2s h3s h1c h2c h3c hX3 hY3
   have c1sub:∀ e∈b4 L1 (b4 rest free),e∈xs:=fun e he=>(a7.1 he).elim (h1s e) (hbase e)
   have c2sub:∀ e∈b4 L2 (b4 L1 (b4 rest free)),e∈xs:=fun e he=>(a7.1 he).elim (h2s e) (c1sub e)
   have c3sub:∀ e∈b4 L3 (b4 L2 (b4 L1 (b4 rest free))),e∈xs:=fun e he=>(a7.1 he).elim (h3s e) (c2sub e)
   refine f8 hKS (by omega) hmode (fun e he=>hauxX e (c3sub e he)) hX3 hY3 fun y hyS lo hi=>?_
   obtain ⟨w,hwv,rfl⟩:=hrep.mem.1 hyS
   obtain ⟨e,hexs,rfl⟩:=List.mem_map.1 (hmap.symm▸hwv)
   have:c e.w.tt=1\/c e.w.tt=2\/c e.w.tt=3:=by omega
   rcases this with hcy | hcy | hcy
   · rcases h1c e hexs hcy with h | h | h
     · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inr (a7.2 (Or.inl h))))),rfl⟩
     · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inr (a7.2 (Or.inr (a7.2 (Or.inl h))))))),rfl⟩
     · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inr (a7.2 (Or.inr (a7.2 (Or.inr h))))))),rfl⟩
   · rcases h2c e hexs hcy with h | h | h
     · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inl h))),rfl⟩
     · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inr (a7.2 (Or.inr (a7.2 (Or.inl h))))))),rfl⟩
     · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inr (a7.2 (Or.inr (a7.2 (Or.inr h))))))),rfl⟩
   · rcases h3c e hexs hcy with h | h | h
     · exact ⟨e,a7.2 (Or.inl h),rfl⟩
     · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inr (a7.2 (Or.inr (a7.2 (Or.inl h))))))),rfl⟩
     · exact ⟨e,a7.2 (Or.inr (a7.2 (Or.inr (a7.2 (Or.inr (a7.2 (Or.inr h))))))),rfl⟩
  have liftX:∀ {xm:ℕ} {k:ℕ},c a.w.tt=k ->
   (∀ t,xm.testBit t=true->∃ u∈S,c u=k/\∃ i,TF tm fm t i/\Uq S u t i) ->
   ∀ t,(Nat.lor xm a.x).testBit t=true->∃ u∈S,c u=k/\∃ i,TF tm fm t i/\Uq S u t i:=by
   intro xm k hca' hxm t ht
   change (xm|||a.x).testBit t=true at ht
   rw [Nat.testBit_or,Bool.or_eq_true] at ht
   rcases ht with ht | ht;exact hxm t ht;exact ⟨a.w.tt,hmemS a haxs,hca',((hxok a haxs).1 t).1 ht⟩
  have liftY:∀ {ym:ℕ} {k:ℕ},c a.w.tt=k ->
   (∀ i,ym.testBit i=true->∃ u∈S,c u=k/\∃ t,TF tm fm t i/\Uq S u t i) ->
   ∀ i,(Nat.lor ym a.y).testBit i=true->∃ u∈S,c u=k/\∃ t,TF tm fm t i/\Uq S u t i:=by
   intro ym k hca' hym i hi
   change (ym|||a.y).testBit i=true at hi
   rw [Nat.testBit_or,Bool.or_eq_true] at hi
   rcases hi with hi | hi;exact hym i hi;exact ⟨a.w.tt,hmemS a haxs,hca',((hxok a haxs).2 i).1 hi⟩
  have hdisj_rest:∀ e∈rest,e∉l0/\e∉l1/\e∉l2/\e∉l3:=fun e he=>hdisj e (by simp [he])
  have hc1_na:c a.w.tt≠1->∀ e∈xs,c e.w.tt=1->e∈l1\/e∈rest\/e∈free:=fun hne e he hce=>by
   rcases hc1 e he hce with h1 | h2 | h3;exact Or.inl h1
   · rcases List.mem_cons.1 h2 with rfl | h2;exact absurd hce hne;exact Or.inr (Or.inl h2)
   · exact Or.inr (Or.inr h3)
  have hc2_na:c a.w.tt≠2->∀ e∈xs,c e.w.tt=2->e∈l2\/e∈rest\/e∈free:=fun hne e he hce=>by
   rcases hc2 e he hce with h1 | h2 | h3;exact Or.inl h1
   · rcases List.mem_cons.1 h2 with rfl | h2;exact absurd hce hne;exact Or.inr (Or.inl h2)
   · exact Or.inr (Or.inr h3)
  have hc3_na:c a.w.tt≠3->∀ e∈xs,c e.w.tt=3->e∈l3\/e∈rest\/e∈free:=fun hne e he hce=>by
   rcases hc3 e he hce with h1 | h2 | h3;exact Or.inl h1
   · rcases List.mem_cons.1 h2 with rfl | h2;exact absurd hce hne;exact Or.inr (Or.inl h2)
   · exact Or.inr (Or.inr h3)
  have hcases:c a.w.tt=0\/c a.w.tt=1\/c a.w.tt=2\/c a.w.tt=3:=by omega
  rcases hcases with hca0 | hca1 | hca2 | hca3
  · have hh0:=noHit haxs (hdisj a (by simp)).1 hca0 hl0
    have hc1':=hc1_na (by omega);have hc2':=hc2_na (by omega);have hc3':=hc3_na (by omega)
    have r1:=hrc1 (fun e h=>(hl1 e h).1) hc1' hx1 hy1
    have r2:=hrc2 (fun e h=>(hl1 e h).1) (fun e h=>(hl2 e h).1) hc1' hc2' hx2 hy2
    have r3:=hrc3 (fun e h=>(hl1 e h).1) (fun e h=>(hl2 e h).1) (fun e h=>(hl3 e h).1) hc1' hc2' hc3' hx3 hy3
    have hrec:=ih (a::l0) l1 x1 y1 l2 x2 y2 l3 x3 y3 hnd.2 hrest
     (fun e he=>⟨fun hm=>(List.mem_cons.1 hm).elim (fun eq=>hnd.1 (eq▸he)) (hdisj_rest e he).1,
      (hdisj_rest e he).2.1,(hdisj_rest e he).2.2.1,(hdisj_rest e he).2.2.2⟩)
     (fun e he=>(List.mem_cons.1 he).elim (fun eq=>eq▸⟨haxs,hca0⟩) (hl0 e)) hl1 hl2 hl3
     hc1' hc2' hc3' hx1 hy1 hx2 hy2 hx3 hy3
    have r1':c7 (bif mode then a6 fm else a6 tm) x1 y1 l1 rest free=true:=by rw [i8];exact r1
    have r2':e0 (bif mode then a6 fm else a6 tm) x2 y2 l2 l1 rest free=true:=by rw [o3];exact r2
    have r3':o2 (bif mode then a6 fm else a6 tm) x3 y3 l3 l2 l1 rest free=true:=by rw [D6];exact r3
    change @Bool.rec (fun _=>Bool) _ true
     (@Bool.rec (fun _=>Bool)
      (@Bool.rec (fun _=>Bool) false
       (@Bool.rec (fun _=>Bool) false
        (@Bool.rec (fun _=>Bool) false
         (w5 mode (bif mode then a6 fm else a6 tm) free rest (a::l0) l1 x1 y1 l2 x2 y2 l3 x3 y3)
         (@Bool.rec (fun _=>Bool)
          (@Bool.rec (fun _=>Bool) true (o2 _ x3 y3 l3 l2 l1 rest free) (D1 l3))
          true (d8 a x3 y3)))
        (@Bool.rec (fun _=>Bool)
         (@Bool.rec (fun _=>Bool) true (e0 _ x2 y2 l2 l1 rest free) (D1 l2))
         true (d8 a x2 y2)))
       (@Bool.rec (fun _=>Bool)
        (@Bool.rec (fun _=>Bool) true (c7 _ x1 y1 l1 rest free) (D1 l1))
        true (d8 a x1 y1)))
      false (g3 a l0))=true
    rw [hh0,f7 (d8 a x1 y1) (D1 l1) r1',f7 (d8 a x2 y2) (D1 l2) r2',f7 (d8 a x3 y3) (D1 l3) r3',hrec]
  · have hh1:=noHit haxs (hdisj a (by simp)).2.1 hca1 hl1
    have hc1':∀ e∈xs,c e.w.tt=1->e∈a::l1\/e∈rest\/e∈free:=fun e he hce=>by
     rcases hc1 e he hce with h1 | h2 | h3;exact Or.inl (by simp [h1])
     · rcases List.mem_cons.1 h2 with rfl | h2;exact Or.inl (by simp);exact Or.inr (Or.inl h2)
     · exact Or.inr (Or.inr h3)
    have hc2':=hc2_na (by omega);have hc3':=hc3_na (by omega)
    have hl1':∀ e∈a::l1,e∈xs/\c e.w.tt=1:=fun e he=>(List.mem_cons.1 he).elim (fun eq=>eq▸⟨haxs,hca1⟩) (hl1 e)
    have hx1':=liftX hca1 hx1;have hy1':=liftY hca1 hy1
    have r1:=hrc1 (fun e h=>(hl1' e h).1) hc1' hx1' hy1'
    have hrec:=ih l0 (a::l1) (Nat.lor x1 a.x) (Nat.lor y1 a.y) l2 x2 y2 l3 x3 y3 hnd.2 hrest
     (fun e he=>⟨(hdisj_rest e he).1,
      fun hm=>(List.mem_cons.1 hm).elim (fun eq=>hnd.1 (eq▸he)) (hdisj_rest e he).2.1,
      (hdisj_rest e he).2.2.1,(hdisj_rest e he).2.2.2⟩)
     hl0 hl1' hl2 hl3 hc1' hc2' hc3' hx1' hy1' hx2 hy2 hx3 hy3
    have r1':c7 (bif mode then a6 fm else a6 tm) (Nat.lor x1 a.x) (Nat.lor y1 a.y) (a::l1) rest free=true:=by rw [i8];exact r1
    change @Bool.rec (fun _=>Bool)
     (@Bool.rec (fun _=>Bool) _ true
      (@Bool.rec (fun _=>Bool)
       (stA (Nat.lor x1 a.x) fun nx1=>stA (Nat.lor y1 a.y) fun ny1 =>
        @Bool.rec (fun _=>Bool) false
         (w5 mode (bif mode then a6 fm else a6 tm) free rest l0 (a::l1) nx1 ny1 l2 x2 y2 l3 x3 y3)
         (@Bool.rec (fun _=>Bool) true (c7 _ nx1 ny1 (a::l1) rest free) (o8 l1)))
       false (m8 a x1 y1 l1))) true _=true
    rw [o5 a x1 y1 l1 hh1];simp only [m5]
    rw [v3 (o8 l1) r1',hrec]
    cases @Bool.rec (fun _=>Bool) _ false (g3 a l0) <;> rfl
  · have hh2:=noHit haxs (hdisj a (by simp)).2.2.1 hca2 hl2
    have hc1':=hc1_na (by omega);have hc3':=hc3_na (by omega)
    have hc2':∀ e∈xs,c e.w.tt=2->e∈a::l2\/e∈rest\/e∈free:=fun e he hce=>by
     rcases hc2 e he hce with h1 | h2 | h3;exact Or.inl (by simp [h1])
     · rcases List.mem_cons.1 h2 with rfl | h2;exact Or.inl (by simp);exact Or.inr (Or.inl h2)
     · exact Or.inr (Or.inr h3)
    have hl2':∀ e∈a::l2,e∈xs/\c e.w.tt=2:=fun e he=>(List.mem_cons.1 he).elim (fun eq=>eq▸⟨haxs,hca2⟩) (hl2 e)
    have hx2':=liftX hca2 hx2;have hy2':=liftY hca2 hy2
    have r1:=hrc1 (fun e h=>(hl1 e h).1) hc1' hx1 hy1
    have r2:=hrc2 (fun e h=>(hl1 e h).1) (fun e h=>(hl2' e h).1) hc1' hc2' hx2' hy2'
    have hrec:=ih l0 l1 x1 y1 (a::l2) (Nat.lor x2 a.x) (Nat.lor y2 a.y) l3 x3 y3 hnd.2 hrest
     (fun e he=>⟨(hdisj_rest e he).1,(hdisj_rest e he).2.1,
      fun hm=>(List.mem_cons.1 hm).elim (fun eq=>hnd.1 (eq▸he)) (hdisj_rest e he).2.2.1,
      (hdisj_rest e he).2.2.2⟩)
     hl0 hl1 hl2' hl3 hc1' hc2' hc3' hx1 hy1 hx2' hy2' hx3 hy3
    have r1':c7 (bif mode then a6 fm else a6 tm) x1 y1 l1 rest free=true:=by rw [i8];exact r1
    have r2':e0 (bif mode then a6 fm else a6 tm) (Nat.lor x2 a.x) (Nat.lor y2 a.y) (a::l2) l1 rest free=true:=by rw [o3];exact r2
    change @Bool.rec (fun _=>Bool)
     (@Bool.rec (fun _=>Bool)
      (@Bool.rec (fun _=>Bool) _ true
       (@Bool.rec (fun _=>Bool)
        (stA (Nat.lor x2 a.x) fun nx2=>stA (Nat.lor y2 a.y) fun ny2 =>
         @Bool.rec (fun _=>Bool) false
          (@Bool.rec (fun _=>Bool) false
           (w5 mode (bif mode then a6 fm else a6 tm) free rest l0 l1 x1 y1 (a::l2) nx2 ny2 l3 x3 y3)
           (@Bool.rec (fun _=>Bool)
            (@Bool.rec (fun _=>Bool) true (c7 _ x1 y1 l1 rest free) (D1 l1))
            true (d8 a x1 y1)))
          (@Bool.rec (fun _=>Bool) true (e0 _ nx2 ny2 (a::l2) l1 rest free) (o8 l2)))
        false (m8 a x2 y2 l2))) true _) true _=true
    rw [o5 a x2 y2 l2 hh2];simp only [m5]
    rw [v3 (o8 l2) r2',f7 (d8 a x1 y1) (D1 l1) r1',hrec]
    cases @Bool.rec (fun _=>Bool) _ false (g3 a l0) <;>
     cases @Bool.rec (fun _=>Bool) _ false (m8 a x1 y1 l1) <;> rfl
  · have hh3:=noHit haxs (hdisj a (by simp)).2.2.2 hca3 hl3
    have hc1':=hc1_na (by omega);have hc2':=hc2_na (by omega)
    have hc3':∀ e∈xs,c e.w.tt=3->e∈a::l3\/e∈rest\/e∈free:=fun e he hce=>by
     rcases hc3 e he hce with h1 | h2 | h3;exact Or.inl (by simp [h1])
     · rcases List.mem_cons.1 h2 with rfl | h2;exact Or.inl (by simp);exact Or.inr (Or.inl h2)
     · exact Or.inr (Or.inr h3)
    have hl3':∀ e∈a::l3,e∈xs/\c e.w.tt=3:=fun e he=>(List.mem_cons.1 he).elim (fun eq=>eq▸⟨haxs,hca3⟩) (hl3 e)
    have hx3':=liftX hca3 hx3;have hy3':=liftY hca3 hy3
    have r1:=hrc1 (fun e h=>(hl1 e h).1) hc1' hx1 hy1
    have r2:=hrc2 (fun e h=>(hl1 e h).1) (fun e h=>(hl2 e h).1) hc1' hc2' hx2 hy2
    have r3:=hrc3 (fun e h=>(hl1 e h).1) (fun e h=>(hl2 e h).1) (fun e h=>(hl3' e h).1) hc1' hc2' hc3' hx3' hy3'
    have hrec:=ih l0 l1 x1 y1 l2 x2 y2 (a::l3) (Nat.lor x3 a.x) (Nat.lor y3 a.y) hnd.2 hrest
     (fun e he=>⟨(hdisj_rest e he).1,(hdisj_rest e he).2.1,(hdisj_rest e he).2.2.1,
      fun hm=>(List.mem_cons.1 hm).elim (fun eq=>hnd.1 (eq▸he)) (hdisj_rest e he).2.2.2⟩)
     hl0 hl1 hl2 hl3' hc1' hc2' hc3' hx1 hy1 hx2 hy2 hx3' hy3'
    have r1':c7 (bif mode then a6 fm else a6 tm) x1 y1 l1 rest free=true:=by rw [i8];exact r1
    have r2':e0 (bif mode then a6 fm else a6 tm) x2 y2 l2 l1 rest free=true:=by rw [o3];exact r2
    have r3':o2 (bif mode then a6 fm else a6 tm) (Nat.lor x3 a.x) (Nat.lor y3 a.y) (a::l3) l2 l1 rest free=true:=by rw [D6];exact r3
    change @Bool.rec (fun _=>Bool)
     (@Bool.rec (fun _=>Bool)
      (@Bool.rec (fun _=>Bool)
       (@Bool.rec (fun _=>Bool)
        (stA (Nat.lor x3 a.x) fun nx3=>stA (Nat.lor y3 a.y) fun ny3 =>
         @Bool.rec (fun _=>Bool) false
          (@Bool.rec (fun _=>Bool) false
           (@Bool.rec (fun _=>Bool) false
            (w5 mode (bif mode then a6 fm else a6 tm) free rest l0 l1 x1 y1 l2 x2 y2 (a::l3) nx3 ny3)
            (@Bool.rec (fun _=>Bool)
             (@Bool.rec (fun _=>Bool) true (c7 _ x1 y1 l1 rest free) (D1 l1))
             true (d8 a x1 y1)))
           (@Bool.rec (fun _=>Bool)
            (@Bool.rec (fun _=>Bool) true (e0 _ x2 y2 l2 l1 rest free) (D1 l2))
            true (d8 a x2 y2)))
          (@Bool.rec (fun _=>Bool) true (o2 _ nx3 ny3 (a::l3) l2 l1 rest free) (o8 l3)))
        false (m8 a x3 y3 l3)) true _) true _) true _=true
    rw [o5 a x3 y3 l3 hh3];simp only [m5]
    rw [v3 (o8 l3) r3',f7 (d8 a x2 y2) (D1 l2) r2',f7 (d8 a x1 y1) (D1 l1) r1',hrec]
    cases @Bool.rec (fun _=>Bool) _ false (g3 a l0) <;>
     cases @Bool.rec (fun _=>Bool) _ false (m8 a x1 y1 l1) <;>
     cases @Bool.rec (fun _=>Bool) _ false (m8 a x2 y2 l2) <;> rfl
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
lemma o1 {mode:Bool} (hmode:mode=false) {mz tm fm k k':ℕ} (htm:tm=T&&&mz) (hfm:fm=mz^^^tm) (hT0:tm≠0) (hT1:tm≠mz) {v:List W} {xs:List X} {S:Finset ℕ} (hrep:Rep v S) (hsub:∀ w∈v,w.tt&&&mz=w.tt) (haux:∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (hm:Min R mz tm k' S) (hk:k' ≤ k):∃ y v1 v2,(∀ F:ℕ->ℕ->ℕ->Bool,v0 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) (k + 1) v.length xs F=F y v1 v2)/\(y=0\/(y=1/\v.length=k/\NK R mz tm k' S))/\(v.length=k->y=0->∀ x∈S,b8 v1 v2 x=false->b6 tm fm S x):=by
 have hfm_f:∀ f,fm.testBit f=true->tm.testBit f=false:=fun f hf=>b7 htm (hfm▸hf)
 have hsz:=hm.size
 have hcard:=hrep.card
 have hndX:(xs.map (fun a=>a.w.tt)).Nodup:=by
  have:xs.map (fun a=>a.w.tt)=v.map W.tt:=by rw [← hmap,List.map_map];rfl
  rw [this];exact hrep.1
 have hxs_nd:xs.Nodup:=List.Nodup.of_map _ hndX
 have hpwX:xs.Pairwise (fun a b=>a.w.tt≠b.w.tt):=List.pairwise_map.1 hndX
 have hmemS:∀ a∈xs,a.w.tt∈S:=fun a ha=>hrep.mem.2 ⟨a.w,hmap▸List.mem_map_of_mem ha,rfl⟩
 have hSsub:∀ x∈S,x&&&mz=x:=fun x hx=>by
  obtain ⟨w,hwv,rfl⟩:=hrep.mem.1 hx;exact hsub w hwv
 have hTmz:tm&&&mz=tm:=by rw [htm,Nat.and_assoc,Nat.and_self]
 have h0S:0∉S:=(Min.proper hTmz hT0 hT1 hSsub hm).1
 have e:∀ F:ℕ->ℕ->ℕ->Bool,v0 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) (k + 1) v.length xs F =
  bif Nat.beq v.length (k + 1) then (bif S9 xs [] then false else bif y8 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) [] xs then F 0 1 1 else false) else
  bif Nat.beq (v.length + 1) (k + 1) then
   E8 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) xs
    (fun v1 v2=>F (@Bool.rec (fun _=>ℕ) 0 1 (Nat.beq v1 0)) v1 v2) xs [] else
  bif Nat.beq (v.length + 2) (k + 1) then
   (bif G4 mode (bif mode then a6 fm else a6 tm) xs then F 0 1 1 else false) else
  bif Nat.beq (v.length + 3) (k + 1) then
   (bif G3 mode (bif mode then a6 fm else a6 tm) xs then F 0 1 1 else false) else
  F 0 1 1:=by
  intro F;unfold v0;simp only [bR]
 have triv_vc:∀ x∈S,b8 1 1 x=false->b6 tm fm S x:=fun x _ h=>by simp [b8] at h
 cases h1:Nat.beq v.length (k + 1) with
 | true =>
  have h1':=Nat.eq_of_beq_eq_true h1
  have hrect:S9 xs []=false:=by
   obtain ⟨x,f,q1,q2,q3⟩:=Q4 (fun _ h=>h) hfm_f hm.1 hm.2
   refine N7 (hpwX.imp_of_mem fun {a b} ha hb hab _ _=>?_) (by simp)
   cases hh:j8 b a with
   | false=>rfl
   | true =>
    have hcol:=q3 b.w.tt (hmemS b hb) a.w.tt (hmemS a ha) hab.symm (n6 (hxok b hb) (hxok a ha) hh)
    have ca:=q2 a.w.tt (hmemS a ha);have cb:=q2 b.w.tt (hmemS b hb);omega
  have hj0t:y8 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) [] xs=true:=by
   obtain ⟨j,f,env,col,Pi,hKS,hj⟩:=Min.ks (fun _ h=>h) hfm_f hm.1 hm.2
   have hj0:j=0:=by omega
   subst hj0
   have hKP0:k7 tm fm S ∅ false 0 f env col Pi :=
    ⟨hKS,fun h=>Bool.noConfusion h,fun x hx _=>Or.inl (Nat.eq_zero_of_le_zero (hKS.lab x hx))⟩
   exact u6 hKP0 hrep hmap hxok haux (by simp) (by simp) (fun u hu=>⟨hu,by simp⟩)
    (fun y hy _=>by obtain ⟨w,hw,rfl⟩:=hrep.mem.1 hy;obtain ⟨u,hu,rfl⟩:=List.mem_map.1 (hmap.symm▸hw);exact ⟨u,hu,rfl⟩)
  exact ⟨0,1,1,fun F=>by rw [e,h1,hrect,hj0t];rfl,Or.inl rfl,fun _ _=>triv_vc⟩
 | false =>
  cases h2:Nat.beq (v.length + 1) (k + 1) with
  | true =>
   have h2':=Nat.eq_of_beq_eq_true h2
   obtain ⟨j,f,env,col,Pi,hKS,hj⟩:=Min.ks (fun _ h=>h) hfm_f hm.1 hm.2
   have hj1:j ≤ 1:=by omega
   have hKS1:KS tm fm S 1 f env col Pi :=
    ⟨hKS.own,hKS.envR,hKS.envP,hKS.s1,hKS.s2,hKS.piR,hKS.s3,fun x hx=>le_trans (hKS.lab x hx) hj1⟩
   have hinj:∀ e1∈xs,∀ e2∈xs,e1.w.tt=e2.w.tt->e1=e2:=k9 hndX
   have hrefl:∀ e∈xs,e.x≠0->j8 e e=true:=fun e he=>M4 (hxok e he)
   obtain ⟨cs,hcs_eq,hcs_ok,hcs_disj,hcs_cov⟩:=A1 (col:=col) xs [] []
    (fun w hw=>hKS1.lab w.w.tt (hmemS w hw))
    (fun e1 h1 e2 h2=>hinj e1 (by simpa using h1) e2 (by simpa using h2))
    (fun e he=>hrefl e (by simpa using he))
    (by simp) (by simp [g7]) (by simp) (by simp)
    (hpwX.imp_of_mem fun {a b} ha hb hab _ _ hh =>
     hKS1.ht_ne (hmemS b hb) (hmemS a ha) hab.symm (n6 (hxok b hb) (hxok a ha) hh))
   rw [List.append_nil] at hcs_ok hcs_cov
   have hfr_sub:∀ e∈e5 xs,e∈xs:=fun e he=>(l7.1 he).1
   obtain ⟨q1,q2,q3,q4,_,q6,q7⟩:=A8 cs (e5 xs) [] hfr_sub hcs_ok hcs_disj (by simp) (by simp [g7]) (by simp)
   set pr:=A9 cs (e5 xs) []
   have hall1:∀ e∈xs,e∈pr.1\/e∈([]:List X)\/e∈([]:List X)\/∃ cm∈pr.2,e∈cm.a\/e∈cm.b:=by
    intro e he
    by_cases hx0:e.x=0
    · exact Or.inl (q2 e (l7.2 ⟨he,hx0⟩))
    · obtain ⟨cm,hcm,hecm⟩:=hcs_cov e he hx0
      by_cases hcb:cm.b=[]
      · rcases hecm with ha | hb
        · exact Or.inl (q3 cm hcm hcb e ha)
        · rw [hcb] at hb;simp at hb
      · exact Or.inr (Or.inr (Or.inr ⟨cm,q4 cm hcm hcb,hecm⟩))
   have hKP1:k7 tm fm S ∅ true 1 f env col Pi :=
    ⟨hKS1,fun _=>le_rfl,fun x hx _=>by
     have:=hKS1.lab x hx;by_cases h0:col x=0;exact Or.inl h0;exact Or.inr ⟨rfl,by omega⟩⟩
   have hcm_eq:∀ cm∈pr.2,v6 xs (fun z=>if col z=0 then 0 else 1) cm:=fun cm hcm=>by
    obtain ⟨⟨κ,hκ,hca,hcb⟩,ha,hb⟩:=(q6 cm hcm).1
    refine ⟨⟨κ,hκ,fun e he=>?_,fun e he=>?_⟩,ha,hb⟩
    · refine ⟨(hca e he).1,(hca e he).2.1,?_⟩
      have:=hKS1.lab e.w.tt (hmemS e (hca e he).1);have:=(hca e he).2.2;dsimp only;split_ifs <;> omega
    · refine ⟨(hcb e he).1,(hcb e he).2.1,?_⟩
      have:=hKS1.lab e.w.tt (hmemS e (hcb e he).1);have:=(hcb e he).2.2;dsimp only;split_ifs <;> omega
   have hbip:c5 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) [] pr.1 pr.2 0 0 [] []=true :=
    m2 hKP1 hrep hmap hxok haux (by simp) (by simp)
     (fun u hu=>⟨hu,by simp⟩) q1 pr.2 0 0 [] [] hcm_eq (by simp) (by simp) hall1
     (fun y hy _=>by obtain ⟨w,hw,rfl⟩:=hrep.mem.1 hy;obtain ⟨u,hu,rfl⟩:=List.mem_map.1 (hmap.symm▸hw);exact ⟨u,hu,rfl⟩)
     (fun _ h=>by simp at h) (fun _ h=>by simp at h)
   have hvc_spec:=E9 hmemS h0S hinj hrefl hxok q6 q7
   set vc:=u9 pr.2
   have hbh:∀ F:ℕ->ℕ->ℕ->Bool,
    E8 mode (bif mode then tm else fm) (bif mode then a6 fm else a6 tm) xs
     (fun v1 v2=>F (@Bool.rec (fun _=>ℕ) 0 1 (Nat.beq v1 0)) v1 v2) xs [] =
    F (@Bool.rec (fun _=>ℕ) 0 1 (Nat.beq vc.1 0)) vc.1 vc.2:=fun F=>by
    unfold E8
    rw [hcs_eq]
    dsimp only [pr]
    cases hpr2:pr.2 with
    | nil=>simp only [vc,hpr2,u9]
    | cons _ _ =>
     dsimp only
     rw [← hpr2,hbip]
   rcases hvc_spec with ⟨hvc0,htwo⟩ | ⟨hvcne0,hav⟩
   · refine ⟨1,vc.1,vc.2,fun F=>?_,Or.inr ⟨rfl,by omega,zb7 htm hfm hrep hmap hxok hm (by omega) htwo⟩,fun _ h=>by omega⟩
     rw [e,h1,h2];simp only [Bool.cond_false,Bool.cond_true,hbh,hvc0];rfl
   · have hbeq0:Nat.beq vc.1 0=false:=Bool.eq_false_iff.2 fun h=>hvcne0 (Nat.eq_of_beq_eq_true h)
     refine ⟨0,vc.1,vc.2,fun F=>?_,Or.inl rfl,fun _ _=>hav⟩
     rw [e,h1,h2];simp only [Bool.cond_false,Bool.cond_true,hbh,hbeq0]
  | false =>
   cases h3:Nat.beq (v.length + 2) (k + 1) with
   | true =>
    have h3':=Nat.eq_of_beq_eq_true h3
    obtain ⟨j,f,env,col,Pi,hKS,hj⟩:=Min.ks (fun _ h=>h) hfm_f hm.1 hm.2
    have hj2:j ≤ 2:=by omega
    have hKS2:KS tm fm S 2 f env col Pi :=
     ⟨hKS.own,hKS.envR,hKS.envP,hKS.s1,hKS.s2,hKS.piR,hKS.s3,fun x hx=>le_trans (hKS.lab x hx) hj2⟩
    obtain ⟨sj1,sj2,sj3,sj4,_,_⟩:=z9 xs xs [] [] hxs_nd List.nodup_nil (by simp)
    set pr:=p5 xs xs [] []
    have ha3:z8 mode (bif mode then a6 fm else a6 tm) pr.2 pr.1 [] [] 0 0 [] 0 0=true :=
     K2 hKS2 hmode hrep hmap hxok haux (fun e he=>(sj3 e he).elim id (by simp))
      pr.1 [] [] 0 0 [] 0 0 sj1 (fun e he=>(sj2 e he).elim id (by simp))
      (by simp) (by simp) (by simp) (by simp)
      (fun e he _=>Or.inr (sj4 e he)) (fun e he _=>Or.inr (sj4 e he))
      (fun _ h=>by simp at h) (fun _ h=>by simp at h)
      (fun _ h=>by simp at h) (fun _ h=>by simp at h)
    have hkw3:G4 mode (bif mode then a6 fm else a6 tm) xs=true:=ha3
    exact ⟨0,1,1,fun F=>by rw [e,h1,h2,h3,hkw3];rfl,Or.inl rfl,fun _ _=>triv_vc⟩
   | false =>
    cases h4:Nat.beq (v.length + 3) (k + 1) with
    | false=>exact ⟨0,1,1,fun F=>by rw [e,h1,h2,h3,h4];rfl,Or.inl rfl,fun _ _=>triv_vc⟩
    | true =>
     have h4':=Nat.eq_of_beq_eq_true h4
     obtain ⟨j,f,env,col,Pi,hKS,hj⟩:=Min.ks (fun _ h=>h) hfm_f hm.1 hm.2
     have hj3:j ≤ 3:=by omega
     have hKS3:KS tm fm S 3 f env col Pi :=
      ⟨hKS.own,hKS.envR,hKS.envP,hKS.s1,hKS.s2,hKS.piR,hKS.s3,fun x hx=>le_trans (hKS.lab x hx) hj3⟩
     obtain ⟨sj1,sj2,sj3,sj4,_,_⟩:=z9 xs xs [] [] hxs_nd List.nodup_nil (by simp)
     set pr:=p5 xs xs [] []
     have ha4:w5 mode (bif mode then a6 fm else a6 tm) pr.2 pr.1 [] [] 0 0 [] 0 0 [] 0 0=true :=
      K1 hKS3 hmode hrep hmap hxok haux (fun e he=>(sj3 e he).elim id (by simp))
       pr.1 [] [] 0 0 [] 0 0 [] 0 0 sj1 (fun e he=>(sj2 e he).elim id (by simp))
       (by simp) (by simp) (by simp) (by simp) (by simp)
       (fun e he _=>Or.inr (sj4 e he)) (fun e he _=>Or.inr (sj4 e he)) (fun e he _=>Or.inr (sj4 e he))
       (fun _ h=>by simp at h) (fun _ h=>by simp at h)
       (fun _ h=>by simp at h) (fun _ h=>by simp at h)
       (fun _ h=>by simp at h) (fun _ h=>by simp at h)
     have hkw4:G3 mode (bif mode then a6 fm else a6 tm) xs=true:=ha4
     exact ⟨0,1,1,fun F=>by rw [e,h1,h2,h3,h4,hkw4];rfl,Or.inl rfl,fun _ _=>triv_vc⟩
def I0 (n x:ℕ):Prop:=∀ i,x.testBit i=true->i % 4=0/\i / 4 < n
lemma za4 {n:ℕ} {x:ℕ} (h:I0 n x):x=pk n (fun j=>(x.testBit (4 * j)).toNat):=by
 apply Nat.eq_of_testBit_eq;intro i
 rw [e6 (fun j _=>by cases x.testBit (4 * j) <;> simp)]
 split_ifs with hi
 · by_cases hm:i % 4=0
   · have he:4 * (i / 4)=i:=by omega
     rw [hm,he];cases x.testBit i <;> simp
   · cases hx:x.testBit i
     · cases x.testBit (4 * (i / 4))
       · simp [Nat.zero_testBit]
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
 fun i hi=>hx i (by rw [Nat.testBit_and,Bool.and_eq_true] at hi;exact hi.1)
lemma J7 {n x y:ℕ} (hx:I0 n x) (hy:I0 n y):I0 n (x|||y) :=
 fun i hi=>by rw [Nat.testBit_or,Bool.or_eq_true] at hi;exact hi.elim (hx i) (hy i)
lemma P5 (n:ℕ):pk n (fun _=>0)=0:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp [pk,ih]
lemma W2 {L:List ℕ} (h:∀ d∈L,d ≤ 1) (i:ℕ):(pL L).testBit i=true ↔ (i % 4=0/\i / 4 < L.length/\L.getD (i / 4) 0=1):=by
 have hlt:∀ j < L.length,L.getD j 0 ≤ 1:=fun j hj=>by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];exact h _ (List.getElem_mem hj)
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
 rw [h.ec,Nat.testBit_or,Bool.or_eq_true] at hf
 exact hf.elim (fun h1=>Or.inl (h.ca j hj h1)) (fun h1=>Or.inr (h.cb j hj h1))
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
    rw [l5,ih,List.filter_cons,fl]
    cases w.c.testBit (4 * j) <;> simp;omega
  rw [e,← List.length_map W.tt,← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
  apply Finset.card_le_card
  intro x hx
  simp only [List.mem_toFinset,List.mem_map,List.mem_filter] at hx
  obtain ⟨w,⟨h1,h2⟩,rfl⟩:=hx
  rw [Finset.mem_filter]
  exact ⟨hr.mem.2 ⟨w,h1,rfl⟩,(hw w h1).cst hj h2⟩
 obtain ⟨q,hq,hs⟩:=hm.const p2 p3
 have hqb:¬ q + b j < k:=fun h=>hc j hj q h hs
 omega
lemma X4 {mode:Bool} {dom mz tm fm g k k' z:ℕ} {P:List ℕ} {v:List W} {S:Finset ℕ} (X:Ctx mode dom mz tm fm g P) (hr:p4 mode dom mz P tm k z v S) (hm:Min R mz tm k' S) (hk:k' ≤ k):Nat.beq (Nat.land z g) g=true:=by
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
    simp only [h9,Bool.cond_false,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · rw [ha.ca j hj h];simp [op]
    · rw [hc.ca j hj h];simp [op]
  · change op false a.tt c.tt&&&P.getD j 0=P.getD j 0
    rw [r7]
    simp only [h9,Bool.cond_false,Nat.testBit_and,Bool.and_eq_true] at h
    rw [ha.cb j hj h.1,hc.cb j hj h.2];simp [op]
 | true =>
  refine ⟨G5 ha.pa,J7 ha.pb hc.pb,rfl,fun j hj h=>?_,fun j hj h=>?_⟩
  · change op true a.tt c.tt&&&P.getD j 0=0
    rw [r7]
    simp only [h9,Bool.cond_true,Nat.testBit_and,Bool.and_eq_true] at h
    rw [ha.ca j hj h.1,hc.ca j hj h.2];simp [op]
  · change op true a.tt c.tt&&&P.getD j 0=P.getD j 0
    rw [r7]
    simp only [h9,Bool.cond_true,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · rw [ha.cb j hj h];apply Nat.eq_of_testBit_eq;intro i;simp [op]
    · rw [hc.cb j hj h];apply Nat.eq_of_testBit_eq;intro i;simp [op]
lemma V7 (x y:ℕ) (v:List W):∀ h,rm x y v h=h (v.filter (fun w=>!(Nat.beq w.tt x || Nat.beq w.tt y))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h
  change (@Bool.rec (fun _=>Bool) (@Bool.rec (fun _=>Bool) (rm x y v (fun r=>h (w::r)))
   (rm x y v h) (Nat.beq w.tt y)) (rm x y v h) (Nat.beq w.tt x):Bool)=_
  rw [bR,bR,ih,ih,List.filter_cons]
  cases Nat.beq w.tt x <;> cases Nat.beq w.tt y <;> simp
lemma W9 (o:W) (v:List W) (hv:∀ w∈v,w.tt≠o.tt):∃ r:List W,r.Perm (o::v)/\∀ h,ins o v h=h r:=by
 induction v with
 | nil=>exact ⟨[o],List.Perm.refl _,fun _=>rfl⟩
 | cons w v ih =>
  obtain ⟨r,hp,hr⟩:=ih fun w' hw'=>hv w' (by simp [hw'])
  have e:∀ h,ins o (w::v) h=bif Nat.ble w.tt o.tt then (bif Nat.beq o.tt w.tt then false else h (o::w::v)) else ins o v (fun r=>h (w::r)):=by
   intro h
   change (@Bool.rec (fun _=>Bool) (ins o v (fun r=>h (w::r)))
    (@Bool.rec (fun _=>Bool) (h (o::w::v)) false (Nat.beq o.tt w.tt)) (Nat.ble w.tt o.tt):Bool)=_
   rw [bR,bR]
  cases hb:Nat.ble w.tt o.tt with
  | true =>
   refine ⟨o::w::v,List.Perm.refl _,fun h=>?_⟩
   have:Nat.beq o.tt w.tt=false:=Bool.eq_false_iff.2 fun h=>hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
   rw [e,hb,this];rfl
  | false =>
   refine ⟨w::r,(List.Perm.cons w hp).trans (List.Perm.swap _ _ _),fun h=>?_⟩
   rw [e,hb,hr];rfl
lemma p9 {v:List W} (hv:(v.map W.tt).Nodup) {a:W} (ha:a∈v):(a::v.filter (fun w=>!Nat.beq w.tt a.tt)).Perm v:=by
 induction v with
 | nil=>simp at ha
 | cons w v ih =>
  simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and] at hv
  have hne:∀ x y:ℕ,x≠y->Nat.beq x y=false:=fun x y h=>Bool.eq_false_iff.2 fun h'=>h (Nat.eq_of_beq_eq_true h')
  simp only [List.mem_cons] at ha
  rcases ha with rfl | ha
  · have:v.filter (fun w=>!Nat.beq w.tt a.tt)=v:=by
     rw [List.filter_eq_self]
     intro w' hw'
     rw [hne _ _ (hv.1 w' hw')];rfl
    rw [List.filter_cons,this];simp
  · have httne:w.tt≠a.tt:=fun e=>hv.1 a ha e.symm
    rw [List.filter_cons,hne w.tt a.tt httne]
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
  simp only [List.map_cons,List.nodup_cons]
  refine ⟨fun hm=>ho ?_,hr.1⟩
  rw [← hr.2];simpa using hm
 have hvS:∀ x,x∈v.map W.tt ↔ x∈S:=fun x=>by rw [← hr.2];simp
 have hm:∀ x,x∈(o::v).map W.tt ↔ x=o.tt\/x∈S:=fun x=>by simp only [List.map_cons,List.mem_cons,hvS]
 have haS:=(hvS a.tt).1 (List.mem_map_of_mem ha)
 have hcS:=(hvS c.tt).1 (List.mem_map_of_mem hc)
 have hao:a.tt≠o.tt:=fun e=>ho (e▸haS)
 have hco:c.tt≠o.tt:=fun e=>ho (e▸hcS)
 cases h with
 | ff h =>
  have hn:=(h.map W.tt).nodup_iff.2 hov
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at hn
  refine ⟨hn.2.2,Finset.ext fun x=>?_⟩
  have hx:=(h.map W.tt).mem_iff (a:=x)
  rw [hm] at hx;simp only [List.map_cons,List.mem_cons] at hx
  rw [List.mem_toFinset,hS]
  constructor
  · intro h1
    have n1:x≠a.tt:=fun e=>hn.1.2 (e▸h1)
    have n2:x≠c.tt:=fun e=>hn.2.1 (e▸h1)
    rcases hx.1 (Or.inr (Or.inr h1)) with e | e
    · exact Or.inl e
    · exact Or.inr ⟨e,fun e=>absurd e n1,fun e=>absurd e n2⟩
  · rintro (e | ⟨e,f1,f2⟩)
    · rcases hx.2 (Or.inl e) with e' | e' | e'
      · exact absurd (e'.symm.trans e) hao
      · exact absurd (e'.symm.trans e) hco
      · exact e'
    · rcases hx.2 (Or.inr e) with e' | e' | e'
      · exact absurd (f1 e') (by simp)
      · exact absurd (f2 e') (by simp)
      · exact e'
 | tf h =>
  have hn:=(h.map W.tt).nodup_iff.2 hov
  simp only [List.map_cons,List.nodup_cons] at hn
  refine ⟨hn.2,Finset.ext fun x=>?_⟩
  have hx:=(h.map W.tt).mem_iff (a:=x)
  rw [hm] at hx;simp only [List.map_cons,List.mem_cons] at hx
  rw [List.mem_toFinset,hS]
  constructor
  · intro h1
    have n2:x≠c.tt:=fun e=>hn.1 (e▸h1)
    rcases hx.1 (Or.inr h1) with e | e
    · exact Or.inl e
    · exact Or.inr ⟨e,fun _=>rfl,fun e=>absurd e n2⟩
  · rintro (e | ⟨e,_,f2⟩)
    · exact (hx.2 (Or.inl e)).resolve_left fun e'=>hco (e'.symm.trans e)
    · exact (hx.2 (Or.inr e)).resolve_left fun e'=>by simpa using f2 e'
 | ft h =>
  have hn:=(h.map W.tt).nodup_iff.2 hov
  simp only [List.map_cons,List.nodup_cons] at hn
  refine ⟨hn.2,Finset.ext fun x=>?_⟩
  have hx:=(h.map W.tt).mem_iff (a:=x)
  rw [hm] at hx;simp only [List.map_cons,List.mem_cons] at hx
  rw [List.mem_toFinset,hS]
  constructor
  · intro h1
    have n2:x≠a.tt:=fun e=>hn.1 (e▸h1)
    rcases hx.1 (Or.inr h1) with e | e
    · exact Or.inl e
    · exact Or.inr ⟨e,fun e=>absurd e n2,fun _=>rfl⟩
  · rintro (e | ⟨e,f1,_⟩)
    · exact (hx.2 (Or.inl e)).resolve_left fun e'=>hao (e'.symm.trans e)
    · exact (hx.2 (Or.inr e)).resolve_left fun e'=>by simpa using f1 e'
 | tt h =>
  have hn:=(h.map W.tt).nodup_iff.2 hov
  refine ⟨hn,Finset.ext fun x=>?_⟩
  have hx:=(h.map W.tt).mem_iff (a:=x)
  rw [hm] at hx
  rw [List.mem_toFinset,hS,hx];simp
lemma J1 {o a c:W} {v r:List W} (ho:∀ w∈v,w.tt≠o.tt) (hp:r.Perm (o::v)) (hv:(v.map W.tt).Nodup) (ha:a∈v) (hc:c∈v) (hac:a.tt≠c.tt):Shape o a c v false false (r.filter (fun w=>!(Nat.beq w.tt a.tt || Nat.beq w.tt c.tt)))/\Shape o a c v true false (r.filter (fun w=>!(Nat.beq w.tt c.tt || Nat.beq w.tt c.tt)))/\Shape o a c v false true (r.filter (fun w=>!(Nat.beq w.tt a.tt || Nat.beq w.tt a.tt)))/\Shape o a c v true true r:=by
 have hnd:(r.map W.tt).Nodup:=by
  refine (hp.map W.tt).nodup_iff.2 ?_
  simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
  exact ⟨fun w hw=>ho w hw,hv⟩
 have har:a∈r:=hp.symm.subset (by simp [ha])
 have hcr:c∈r:=hp.symm.subset (by simp [hc])
 have p1:=p9 hnd har
 have p2:=p9 hnd hcr
 have hcr':c∈r.filter (fun w=>!Nat.beq w.tt a.tt):=by
  rw [List.mem_filter];refine ⟨hcr,?_⟩
  have:Nat.beq c.tt a.tt=false:=Bool.eq_false_iff.2 fun h=>hac (Nat.eq_of_beq_eq_true h).symm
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
 unfold fl;rw [Nat.testBit_and]
 cases a.c.testBit (4 * j) <;> cases c.c.testBit (4 * j) <;> rfl
lemma cnt_one {v:List W} {a:W} (ha:a∈v) (j:ℕ):fl a j ≤ cnt v j:=by
 classical
 have e:=((List.perm_cons_erase ha).map (fun w=>fl w j)).sum_eq
 change cnt v j=fl a j + _ at e;omega
lemma Q3 {v:List W} {a c:W} (ha:a∈v) (hc:c∈v) (hne:a.tt≠c.tt) (j:ℕ):fl a j + fl c j ≤ cnt v j:=by
 classical
 have hne':c≠a:=fun e=>hne (by rw [e])
 have hc':c∈v.erase a:=(List.mem_erase_of_ne hne').2 hc
 have e:=((List.perm_cons_erase ha).trans ((List.perm_cons_erase hc').cons a)).map (fun w=>fl w j) |>.sum_eq
 change cnt v j=fl a j + (fl c j + _) at e;omega
lemma D9 {mz tm fm k':ℕ} (htm:tm=T&&&mz) (hfm:fm=mz^^^tm) {S S':Finset ℕ} {ax:X} {c:W} (hax:w7 tm fm S ax) (hb:Bi R false ax.w.tt c.tt S S') (hl:Live R mz tm k' S') (hk:ax.w.tt∉S'):Nat.beq (Nat.land ax.x c.tt) ax.x=true:=by
 change (ax.x&&&c.tt == ax.x)=true
 rw [beq_iff_eq]
 apply Nat.eq_of_testBit_eq;intro t
 rw [Nat.testBit_and]
 cases hx:ax.x.testBit t
 · simp
 · simp only [Bool.true_and]
   obtain ⟨f,htf,huq⟩:=(hax.1 t).1 hx
   obtain ⟨w,hwS',hsep⟩:=hl.cov htf.1 (b7 htm (hfm▸htf.2))
   have hsub:=hb.sub.2.2 hwS'
   rw [Finset.mem_insert] at hsub
   rcases hsub with rfl | hwS
   · have h1:=hsep.1
     change (ax.w.tt&&&c.tt).testBit t=true at h1
     rw [Nat.testBit_and,Bool.and_eq_true] at h1;exact h1.2
   · exact absurd hsep (huq.2 w hwS (fun e=>hk (e▸hwS')))
lemma G8 {mz tm fm k':ℕ} (htm:tm=T&&&mz) (hfm:fm=mz^^^tm) {S S':Finset ℕ} {ax:X} {c:W} (hax:w7 tm fm S ax) (hb:Bi R true ax.w.tt c.tt S S') (hl:Live R mz tm k' S') (hk:ax.w.tt∉S'):Nat.beq (Nat.land ax.y c.tt) 0=true:=by
 change (ax.y&&&c.tt == 0)=true
 rw [beq_iff_eq]
 apply Nat.eq_of_testBit_eq;intro f
 rw [Nat.testBit_and,Nat.zero_testBit]
 cases hy:ax.y.testBit f
 · simp
 · simp only [Bool.true_and]
   obtain ⟨t,htf,huq⟩:=(hax.2 f).1 hy
   obtain ⟨w,hwS',hsep⟩:=hl.cov htf.1 (b7 htm (hfm▸htf.2))
   have hsub:=hb.sub.2.2 hwS'
   rw [Finset.mem_insert] at hsub
   rcases hsub with rfl | hwS
   · have h2:=hsep.2
     change (ax.w.tt|||c.tt).testBit f=false at h2
     rw [Nat.testBit_or,Bool.or_eq_false_iff] at h2;exact h2.2
   · exact absurd hsep (huq.2 w hwS (fun e=>hk (e▸hwS')))
def x5 (e n:ℕ) (h:W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool) :
 W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool :=
 bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 h else f1 h) else f0 h
lemma t4 {e n:ℕ} {h:W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool} {a c:W} {oa oc:Bool} {tt x y:ℕ} (hp:x5 e n h a c oa oc tt x y=false) (h0:¬ (n ≤ e)->oa=true/\oc=true) (h1:¬ (n + 1 ≤ e)->oa=true\/oc=true):h a c oa oc tt x y=false:=by
 unfold x5 at hp
 cases b1:Nat.ble n e with
 | false =>
  rw [b1,Bool.cond_false] at hp
  have hle:¬ (n ≤ e):=fun h'=>by rw [Nat.ble_eq_true_of_le h'] at b1;simp at b1
  obtain ⟨rfl,rfl⟩:=h0 hle
  unfold f0 at hp;exact hp
 | true =>
  rw [b1,Bool.cond_true] at hp
  cases b2:Nat.ble (Nat.succ n) e with
  | true=>rw [b2,Bool.cond_true] at hp;exact hp
  | false =>
   rw [b2,Bool.cond_false] at hp
   have hle:¬ (n + 1 ≤ e):=fun h'=>by rw [Nat.ble_eq_true_of_le h'] at b2;simp at b2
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
 · have hble:Nat.ble s ls=false:=by
    cases hb:Nat.ble s ls with
    | true=>have:=Nat.le_of_ble_eq_true hb;omega
    | false=>rfl
   cases Nat.beq ls 0 <;> cases Nat.beq a ls <;> cases Nat.beq b ls <;> simp [hble]
lemma p8 {mode:Bool} {dom tm fm:ℕ} {bits:List ℕ} {ls0:ℕ} {f:ℕ->ℕ->List W->Bool} {g e n v1 v2 z:ℕ} {v:List W} {xs:List X} {a c:W} {oa oc:Bool} {tt x y:ℕ} (hp:W7 mode dom tm fm bits ls0 f g e n v1 v2 z v xs a c oa oc tt x y=false) (hpor:ls0=0\/a.tt=ls0\/c.tt=ls0\/ls0 < tt):Y0 mode dom tm fm bits (f tt) g e n v1 v2 z v xs a c oa oc tt x y=false:=by
 unfold W7 at hp;unfold Y0
 rw [d9,bR,N8 hpor,Bool.cond_true] at hp
 rw [d9];exact hp
lemma F8 {mode:Bool} {dom tm fm:ℕ} {bits:List ℕ} {ls0:ℕ} {f:ℕ->ℕ->List W->Bool} {g e n v1 v2 z:ℕ} {v:List W} {xs:List X} {a c:W} {oa oc:Bool} {tt x y:ℕ} (hp:x5 e n (W7 mode dom tm fm bits ls0 f g e n v1 v2 z v xs) a c oa oc tt x y=false) (hpor:ls0=0\/a.tt=ls0\/c.tt=ls0\/ls0 < tt):x5 e n (Y0 mode dom tm fm bits (f tt) g e n v1 v2 z v xs) a c oa oc tt x y=false:=by
 unfold x5 at hp ⊢
 revert hp
 cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> intro hp <;> simp only [Bool.cond_false,Bool.cond_true] at hp ⊢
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
lemma D3 {tm fm tt:ℕ}:∀ {v:List W},(∀ w∈v,w.aux=c6 false fm w.tt)->(∀ w∈v,¬ Dom tm fm w.tt tt)->r6 (Nat.land tt tm) (Nat.xor fm (Nat.land tt fm)) v=false:=by
 intro v
 induction v with
 | nil=>intro _ _;rfl
 | cons w rest ih =>
  intro haux hnd
  change @Bool.rec (fun _=>Bool) (r6 (Nat.land tt tm) (Nat.xor fm (Nat.land tt fm)) rest)
   (@Bool.rec (fun _=>Bool) (r6 (Nat.land tt tm) (Nat.xor fm (Nat.land tt fm)) rest) true
    (Nat.beq (Nat.land (Nat.xor fm (Nat.land tt fm)) w.aux) (Nat.xor fm (Nat.land tt fm))))
   (Nat.beq (Nat.land (Nat.land tt tm) w.tt) (Nat.land tt tm))=false
  cases h1:Nat.beq (Nat.land (Nat.land tt tm) w.tt) (Nat.land tt tm) with
  | false=>exact ih (fun u hu=>haux u (by simp [hu])) (fun u hu=>hnd u (by simp [hu]))
  | true =>
   cases h2:Nat.beq (Nat.land (Nat.xor fm (Nat.land tt fm)) w.aux) (Nat.xor fm (Nat.land tt fm)) with
   | false=>exact ih (fun u hu=>haux u (by simp [hu])) (fun u hu=>hnd u (by simp [hu]))
   | true =>
    exfalso
    have e1:(tt&&&tm)&&&w.tt=tt&&&tm:=Nat.eq_of_beq_eq_true h1
    have e2:(fm^^^(tt&&&fm))&&&w.aux=fm^^^(tt&&&fm):=Nat.eq_of_beq_eq_true h2
    have hwa:w.aux=fm^^^(w.tt&&&fm):=haux w (by simp)
    refine hnd w (by simp) ⟨fun t ht htt=>?_,fun f hf htf=>?_⟩
    · have hb:=congrArg (fun n=>n.testBit t) e1
      simp only [Nat.testBit_and,ht,htt,Bool.and_true] at hb
      exact hb
    · have hb:=congrArg (fun n=>n.testBit f) e2
      rw [hwa] at hb
      simp only [Nat.testBit_and,Nat.testBit_xor,hf,htf,Bool.false_and,Bool.xor_false,Bool.true_and,Bool.and_true] at hb
      cases hwf:w.tt.testBit f <;> simp [hwf] at hb ⊢
lemma za8 {dom:ℕ} {d:Bool} {a c:W} {v:List W} (h:List W->Bool):put (h9 false dom d a c).tt (Nat.xor dom (Nat.land (h9 false dom d a c).tt dom)) (h9 false dom d a c).a (h9 false dom d a c).b (h9 false dom d a c).c v h=ins (h9 false dom d a c) v h:=by
 simp only [put,d9]
 cases d <;> rfl
lemma z7 {mode:Bool} {dom mz tm fm:ℕ} {bits:List ℕ} {f:ℕ->List W->Bool} {g e n v1 v2 z:ℕ} {v r0:List W} {xs:List X} {a c:W} {oa oc:Bool} {d':Bool} (hmode:mode=false) (hdom:dom=bif mode then tm else fm) (htm:tm=T&&&mz) (h:Y0 mode dom tm fm bits f g e n v1 v2 z v xs a c oa oc (h9 mode dom d' a c).tt (h9 mode dom d' a c).a (h9 mode dom d' a c).b=false) (hnea:(h9 mode dom d' a c).tt≠a.tt) (hnec:(h9 mode dom d' a c).tt≠c.tt) (hg:Nat.beq (Nat.land (z + (a.c&&&c.c) - (h9 mode dom d' a c).c) g) g=true) (hd0:¬ Dom tm fm 0 (h9 mode dom d' a c).tt) (hdm:¬ Dom tm fm mz (h9 mode dom d' a c).tt) (haux:∀ w∈v,w.aux=c6 mode dom w.tt) (hdv:∀ w∈v,¬ Dom tm fm w.tt (h9 mode dom d' a c).tt) (hins:∀ h,ins (h9 mode dom d' a c) v h=h r0):W8 (G9 f g) mode dom bits e n v1 v2 (z + (a.c&&&c.c) - (h9 mode dom d' a c).c) a.c c.c a.tt c.tt oa oc xs (fun h=>h r0)=false:=by
 subst hmode;simp only [Bool.cond_false] at hdom;subst dom
 have ec:Nat.lor (h9 false fm d' a c).a (h9 false fm d' a c).b=(h9 false fm d' a c).c:=by cases d' <;> rfl
 have hba:Nat.beq (h9 false fm d' a c).tt a.tt=false:=Bool.eq_false_iff.2 fun q=>hnea (Nat.eq_of_beq_eq_true q)
 have hbc:Nat.beq (h9 false fm d' a c).tt c.tt=false:=Bool.eq_false_iff.2 fun q=>hnec (Nat.eq_of_beq_eq_true q)
 have hb0:Nat.beq (Nat.land (h9 false fm d' a c).tt tm) 0=false:=by
  refine Bool.eq_false_iff.2 fun h'=>hd0 ⟨fun t ht htt=>?_,fun _ _ _=>Nat.zero_testBit _⟩
  have e:=congrArg (fun n=>n.testBit t) (Nat.eq_of_beq_eq_true h')
  change ((h9 false fm d' a c).tt&&&tm).testBit t=(0:ℕ).testBit t at e
  rw [Nat.testBit_and,Nat.zero_testBit,ht,htt] at e;simp at e
 have hbm:Nat.beq (Nat.xor fm (Nat.land (h9 false fm d' a c).tt fm)) 0=false:=by
  refine Bool.eq_false_iff.2 fun h'=>hdm ⟨fun t ht _=>?_,fun f hf htf=>?_⟩
  · rw [htm,Nat.testBit_and,Bool.and_eq_true] at ht;exact ht.2
  · have e:=congrArg (fun n=>n.testBit f) (Nat.eq_of_beq_eq_true h')
    change (fm^^^((h9 false fm d' a c).tt&&&fm)).testBit f=(0:ℕ).testBit f at e
    rw [Nat.testBit_xor,Nat.testBit_and,Nat.zero_testBit,hf,htf] at e;simp at e
 have hdv':=D3 haux hdv
 have hput:put (h9 false fm d' a c).tt (Nat.xor fm (Nat.land (h9 false fm d' a c).tt fm))
  (h9 false fm d' a c).a (h9 false fm d' a c).b (h9 false fm d' a c).c v=fun h=>h r0 :=
  funext fun hh=>(za8 hh).trans (hins hh)
 unfold Y0 at h;simp only [d9,bR,hba,hbc,ec,Bool.cond_false] at h
 have hg':Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (h9 false fm d' a c).c) g) g=true:=hg
 rw [hg',Bool.cond_true,hb0,Bool.cond_false,hbm,Bool.cond_false,hdv',Bool.cond_false,hput] at h
 exact h
lemma m6 (f:ℕ->List W->Bool) (g:ℕ) (mk:(List W->Bool)->Bool) (z:ℕ):G9 f g true mk z=M9 f g mk z:=by
 unfold G9 M9;simp only [bR]
lemma v8 {ch:Bool->((List W->Bool)->Bool)->ℕ->Bool} {mode:Bool} {dom:ℕ} {bits:List ℕ} {e n v1 v2 z x y a c:ℕ} {oa oc:Bool} {xs:List X} {mk:(List W->Bool)->Bool} (h:W8 ch mode dom bits e n v1 v2 z x y a c oa oc xs mk=false):(oa=true->oc=true->ch true (fun h=>mk (fun r=>rm a c r h)) z=false)/\(oc=true->n ≤ e->(n=e->b8 v1 v2 a=true/\c9 mode dom bits a xs=true)->(n + 1=e->c8 mode dom bits a xs=true)->ch true (fun h=>mk (fun r=>rm c c r h)) (z - x)=false)/\(oa=true->n ≤ e->(n=e->b8 v1 v2 c=true/\c9 mode dom bits c xs=true)->(n + 1=e->c8 mode dom bits c xs=true)->ch true (fun h=>mk (fun r=>rm a a r h)) (z - y)=false)/\(n + 1 ≤ e->(n + 1=e->e4 a c xs []=true/\k4 mode dom bits a c xs=true)->(n + 2=e->j9 mode dom bits a c xs=true)->ch true mk (z - x - y)=false):=by
 simp only [W8,bR] at h
 have b1:n ≤ e->Nat.ble n e=true:=fun h=>Nat.ble_eq_true_of_le h
 have b2:n + 1 ≤ e->Nat.ble (Nat.succ n) e=true:=fun h=>Nat.ble_eq_true_of_le h
 refine ⟨?_,?_,?_,?_⟩
 · intro h1 h2;subst h1 h2
   revert h;simp only [Bool.cond_true];cases ch true (fun h=>mk (fun r=>rm a c r h)) z <;> simp
 · intro h1 h2 hvc hj1;subst h1;rw [b1 h2] at h
   have hcond:(bif Nat.beq n e then Bool.and (b8 v1 v2 a) (c9 mode dom bits a xs)
    else bif Nat.beq (Nat.succ n) e then c8 mode dom bits a xs else true)=true:=by
    cases heq:Nat.beq n e with
    | true =>
     obtain ⟨q1,q2⟩:=hvc (Nat.eq_of_beq_eq_true heq)
     simp [q1,q2]
    | false =>
     cases heq2:Nat.beq (Nat.succ n) e with
     | false=>rfl
     | true=>exact hj1 (Nat.eq_of_beq_eq_true heq2)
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
     obtain ⟨q1,q2⟩:=hvc (Nat.eq_of_beq_eq_true heq)
     simp [q1,q2]
    | false =>
     cases heq2:Nat.beq (Nat.succ n) e with
     | false=>rfl
     | true=>exact hj1 (Nat.eq_of_beq_eq_true heq2)
   rw [hcond] at h
   revert h;simp only [Bool.cond_true]
   change _->ch true (fun h=>mk (fun r=>rm a a r h)) (Nat.sub z y)=false
   cases ch true (fun h=>mk (fun r=>rm a a r h)) (Nat.sub z y) <;>
    cases (if oc=true then ch true (fun h=>mk (fun r=>rm a c r h)) z else false) <;>
    cases (if oc=true then ch (if Nat.beq n e=true then Bool.and (b8 v1 v2 a) (c9 mode dom bits a xs) else if Nat.beq (Nat.succ n) e=true then c8 mode dom bits a xs else true) (fun h=>mk (fun r=>rm c c r h)) (Nat.sub z x) else false) <;> simp
 · intro h2 hne2 hj1;rw [b2 h2] at h
   have hcond:(bif Nat.beq (Nat.succ n) e then Bool.and (e4 a c xs []) (k4 mode dom bits a c xs)
    else bif Nat.beq (Nat.add n 2) e then j9 mode dom bits a c xs else true)=true:=by
    cases heq:Nat.beq (Nat.succ n) e with
    | true =>
     obtain ⟨q1,q2⟩:=hne2 (Nat.eq_of_beq_eq_true heq)
     simp [q1,q2]
    | false =>
     cases heq2:Nat.beq (Nat.add n 2) e with
     | false=>rfl
     | true=>exact hj1 (Nat.eq_of_beq_eq_true heq2)
   rw [hcond] at h
   revert h;simp only [Bool.cond_true]
   change _->ch true mk (Nat.sub (Nat.sub z x) y)=false
   cases ch true mk (Nat.sub (Nat.sub z x) y) <;>
    cases (if oa=true then if oc=true then ch true (fun h=>mk (fun r=>rm a c r h)) z else false else false) <;>
    cases (if Nat.ble n e=true then if (if oc=true then ch (if Nat.beq n e=true then Bool.and (b8 v1 v2 a) (c9 mode dom bits a xs) else if Nat.beq (Nat.succ n) e=true then c8 mode dom bits a xs else true) (fun h=>mk (fun r=>rm c c r h)) (Nat.sub z x) else false)=true then true else if oa=true then ch (if Nat.beq n e=true then Bool.and (b8 v1 v2 c) (c9 mode dom bits c xs) else if Nat.beq (Nat.succ n) e=true then c8 mode dom bits c xs else true) (fun h=>mk (fun r=>rm a a r h)) (Nat.sub z y) else false else false) <;> simp
lemma F6 {h:W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool} {ax cx:X} (hp:T2 h ax cx=false) (d':Bool) (mode:Bool) (dom:ℕ):h ax.w cx.w (bif d' then Nat.beq (Nat.land ax.y cx.w.tt) 0 else Nat.beq (Nat.land ax.x cx.w.tt) ax.x) (bif d' then Nat.beq (Nat.land cx.y ax.w.tt) 0 else Nat.beq (Nat.land cx.x ax.w.tt) cx.x) (h9 mode dom d' ax.w cx.w).tt (h9 mode dom d' ax.w cx.w).a (h9 mode dom d' ax.w cx.w).b=false:=by
 rcases ax with ⟨a,xa,ya⟩;rcases cx with ⟨c,xc,yc⟩
 simp only [T2,bR] at hp
 rw [Bool.cond_eq_ite] at hp
 split_ifs at hp with h1
 rw [Bool.not_eq_true] at h1
 cases d'
 · exact h1
 · exact hp
lemma D7 {lb:ℕ} {h:ℕ->W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool} {ax cx:X} (hp:I2 lb h ax cx=false) (d':Bool) (mode:Bool) (dom:ℕ) (hlb:lb ≤ gkey ax.w.r cx.w.r d'):h (gkey ax.w.r cx.w.r d' + 1) ax.w cx.w (bif d' then Nat.beq (Nat.land ax.y cx.w.tt) 0 else Nat.beq (Nat.land ax.x cx.w.tt) ax.x) (bif d' then Nat.beq (Nat.land cx.y ax.w.tt) 0 else Nat.beq (Nat.land cx.x ax.w.tt) cx.x) (h9 mode dom d' ax.w cx.w).tt (h9 mode dom d' ax.w cx.w).a (h9 mode dom d' ax.w cx.w).b=false:=by
 rcases ax with ⟨a,xa,ya⟩;rcases cx with ⟨c,xc,yc⟩
 simp only [I2,bR,d9,M6] at hp
 rw [Bool.cond_eq_ite] at hp
 split_ifs at hp with h1
 rw [Bool.not_eq_true] at h1
 have hb:=Nat.ble_eq_true_of_le hlb
 cases d'
 · rw [hb,Bool.cond_true] at h1;exact h1
 · rw [hb,Bool.cond_true] at hp;exact hp
lemma B1 {lb H:ℕ} {h:ℕ->W->W->Bool->Bool->ℕ->ℕ->ℕ->Bool} {ax cx:X} (hp:C9 lb H h ax cx=false) (d':Bool) (mode:Bool) (dom:ℕ) (hlb:lb ≤ gkey ax.w.r cx.w.r d') (hhb:hb H (gkey ax.w.r cx.w.r d')=true):h (gkey ax.w.r cx.w.r d' + 1) ax.w cx.w (bif d' then Nat.beq (Nat.land ax.y cx.w.tt) 0 else Nat.beq (Nat.land ax.x cx.w.tt) ax.x) (bif d' then Nat.beq (Nat.land cx.y ax.w.tt) 0 else Nat.beq (Nat.land cx.x ax.w.tt) cx.x) (h9 mode dom d' ax.w cx.w).tt (h9 mode dom d' ax.w cx.w).a (h9 mode dom d' ax.w cx.w).b=false:=by
 rcases ax with ⟨a,xa,ya⟩;rcases cx with ⟨c,xc,yc⟩
 simp only [C9,bR,d9,M6] at hp
 rw [Bool.cond_eq_ite] at hp
 split_ifs at hp with h1
 rw [Bool.not_eq_true] at h1
 have hble:=Nat.ble_eq_true_of_le hlb
 cases d'
 · rw [hble,Bool.cond_true,hhb,Bool.cond_true] at h1;exact h1
 · rw [hble,Bool.cond_true,hhb,Bool.cond_true] at hp;exact hp
lemma p6 {p:X->Bool} {xs:List X} (h:K8 p xs=false):∀ c∈xs,p c=false:=by
 induction xs with
 | nil=>simp
 | cons a r ih =>
  change (@Bool.rec (fun _=>Bool) (K8 p r) true (p a):Bool)=false at h
  rw [bR] at h;intro c hc;simp only [List.mem_cons] at hc
  rcases hc with rfl | hc
  · revert h;cases p c <;> simp
  · refine ih ?_ c hc;revert h;cases K8 p r <;> simp
lemma L8 {h:X->X->Bool} {xs:List X} (hp:F5 h xs=false):xs.Pairwise (fun a c=>h a c=false):=by
 induction xs with
 | nil=>simp
 | cons a r ih =>
  change (@Bool.rec (fun _=>Bool) (F5 h r) true (K8 (h a) r):Bool)=false at hp
  rw [bR] at hp;rw [List.pairwise_cons]
  constructor
  · apply p6;revert hp;cases K8 (h a) r <;> simp
  · apply ih;revert hp;cases F5 h r <;> simp
lemma C7 {h:X->X->Bool} {xs:List X} (hp:F5 h xs=false) {a c:X} (ha:a∈xs) (hc:c∈xs) (hne:a≠c):h a c=false\/h c a=false:=by
 have hpw:=L8 hp
 have:Std.Symm (fun a c:X=>h a c=false\/h c a=false):=⟨fun _ _ h=>h.symm⟩
 exact (hpw.imp (S:=fun a c=>h a c=false\/h c a=false) fun h=>Or.inl h).forall ha hc hne
lemma I6 {x y:ℕ} (h:x≠y):Nat.beq x y=false :=
 Bool.eq_false_iff.2 fun h'=>h (Nat.eq_of_beq_eq_true h')
lemma J9 {xs:List X} {a:X} (ha:a∈xs) (h:a.w.r=0):a∈fr xs:=by
 induction xs with
 | nil=>simp at ha
 | cons x xs ih =>
  change a∈@Bool.rec (fun _=>List X) (fr xs) (x::fr xs) (Nat.beq x.w.r 0)
  simp only [List.mem_cons] at ha
  rcases ha with rfl | ha
  · rw [h];simp
  · cases Nat.beq x.w.r 0
    · exact ih ha
    · exact List.mem_cons_of_mem _ (ih ha)
lemma D2 {xs:List X} {a:X} (ha:a∈xs) (h:a.w.r≠0):a∈fs xs:=by
 induction xs with
 | nil=>simp at ha
 | cons x xs ih =>
  change a∈@Bool.rec (fun _=>List X) (x::fs xs) (fs xs) (Nat.beq x.w.r 0)
  simp only [List.mem_cons] at ha
  rcases ha with rfl | ha
  · rw [I6 h];simp
  · cases Nat.beq x.w.r 0
    · exact List.mem_cons_of_mem _ (ih ha)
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
    · exact Or.inl (p6 (p6 hp a (J9 ha hra)) c (D2 hc hrc))
  · have hrc:=hr.resolve_left hra
    exact Or.inr (p6 (p6 hp c (J9 hc hrc)) a (D2 ha hra))
lemma W4 (mode:Bool) (dom tm fm:ℕ) (bits:List ℕ) (ls0:ℕ) (f:ℕ->ℕ->List W->Bool) (g e n v1 v2 z:ℕ) (v:List W) (xs:List X):t3 mode dom tm fm bits ls0 f g e n v1 v2 z v xs=C8 (T2 (x5 e n (W7 mode dom tm fm bits ls0 f g e n v1 v2 z v xs))) xs:=by
 unfold t3 x5;cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma W5 (mode:Bool) (dom tm fm:ℕ) (bits:List ℕ) (lb:ℕ) (f:ℕ->ℕ->List W->Bool) (g e n v1 v2 z:ℕ) (v:List W) (xs:List X):M1 mode dom tm fm bits lb f g e n v1 v2 z v xs=y0 (I2 lb (fun nl=>x5 e n (Y0 mode dom tm fm bits (f nl) g e n v1 v2 z v xs))) xs:=by
 unfold M1 x5;cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma T3 (mode:Bool) (dom tm fm:ℕ) (bits:List ℕ) (lb H:ℕ) (f:ℕ->ℕ->List W->Bool) (g e n v1 v2 z:ℕ) (v:List W) (xs:List X):o6 mode dom tm fm bits lb H f g e n v1 v2 z v xs=y0 (C9 lb H (fun nl=>x5 e n (Y0 mode dom tm fm bits (f nl) g e n v1 v2 z v xs))) xs:=by
 unfold o6 x5;cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma NK.sizeB {m tg k k':ℕ} {S S1:Finset ℕ} {d:Bool} {a b n y:ℕ} (hn:S.card=n) (hm:Min R m tg (k' + 1) S) (hk:k' + 1 ≤ k) (hb:Bi R d a b S S1) (hl:Live R m tg k' S1) (hy:y=0\/(y=1/\n=k/\NK R m tg (k' + 1) S)):S1.card ≤ k - y:=by
 have hs:=(hb.min hl hm.2).size
 rcases hy with rfl | ⟨rfl,h1,h2⟩
 · omega
 · have:=h2 d a b S1 k' rfl hb hl;omega
def Cod (R:ℕ->ℕ) (v:List W):Prop:=∀ w∈v,w.r=0\/w.r=R w.tt
def RR (R:ℕ->ℕ):Prop:=∀ d a b,R a≠0->R b≠0->¬ Al R d a b
lemma Live.rel {R':ℕ->ℕ} {m tg k:ℕ} {S:Finset ℕ} (h:Live R m tg k S) (hR:∀ d a b,Al R d a b->Al R' d a b):Live R' m tg k S:=by
 induction h with
 | stop=>exact .stop
 | bi hab hal _ ih=>exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R':ℕ->ℕ} {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hR:∀ d a b,Al R d a b->Al R' d a b):Bi R' d a b S S':=by
 obtain ⟨hab,U,e1,e2,hal⟩:=h;exact ⟨hab,U,e1,e2,hR _ _ _ hal⟩
lemma Min.Z {m tg k:ℕ} {S:Finset ℕ} (h:Min R m tg k S):Min Z0 m tg k S:=⟨h.1.toZ0,h.2⟩
lemma or_false' {a b:Bool} (h:(@Bool.rec (fun _=>Bool) b true a:Bool)=false):a=false/\b=false:=by
 cases a <;> simp_all
lemma n7 {ra rb:ℕ} {d:Bool} (ha1:1 ≤ ra) (ham:ra ≤ MAXR) (hb1:1 ≤ rb) (hbm:rb ≤ MAXR) (hne:ra≠rb):gkey ra rb d∈allKeys:=by
 have aux:∀ {a b:ℕ} {d':Bool},1 ≤ a->a < b->b ≤ MAXR->gkey a b d'∈allKeys:=by
  intro a b d' ha hab hb
  unfold allKeys
  rw [List.mem_flatMap]
  refine ⟨a - 1,List.mem_range.2 (by omega),?_⟩
  rw [List.mem_flatMap]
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
 refine hmW (q + 1) (by omega) (.bi (d:=d) (a:=a) (b:=b) (Or.inl (Or.inr hbi.sub.1)) (Or.inl (Or.inr hbi.sub.2.1)) (E5 _ _ _) (hs'.mono le_rfl ?_))
 rintro x ((hx | hx) | hx)
 · exact Or.inr (Or.inl (Or.inl hx))
 · have hx':=hbi.sub.2.2 hx;simp only [Finset.mem_insert] at hx'
   rcases hx' with rfl | hx';exacts [Or.inl rfl,Or.inr (Or.inl (Or.inr hx'))]
 · exact Or.inr (Or.inr hx)
section SoundSearch
variable {mode:Bool} {dom mz tm fm g:ℕ} {P:List ℕ} (Xctx:Ctx mode dom mz tm fm g P)
include Xctx
lemma N0 {k k' z:ℕ} {v r:List W} {S S':Finset ℕ} {d':Bool} {a c:W} {ka kc:Bool} (hs:p4 mode dom mz P tm (k + 1) z v S) (hm:Min R mz tm (k' + 1) S) (hk:k' ≤ k) (hb:Bi R d' a.tt c.tt S S') (hl:Live R mz tm k' S') (ha:a∈v) (hc:c∈v) (hka:ka=decide (a.tt∈S')) (hkc:kc=decide (c.tt∈S')) (hsh:Shape (h9 mode dom d' a c) a c v ka kc r):p4 mode dom mz P tm k (z + (a.c&&&c.c) - (h9 mode dom d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S'/\Nat.beq (Nat.land (z + (a.c&&&c.c) - (h9 mode dom d' a c).c) g) g=true:=by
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
  rw [e2,Finset.mem_insert]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr ⟨by rw [e1];simp [h],?_,?_⟩
      · rintro rfl;rw [hka,e2];simp [h]
      · rintro rfl;rw [hkc,e2];simp [h]
  · rintro (h | ⟨h,f1,f2⟩)
    · exact Or.inl h
    · rw [e1] at h;simp only [Finset.mem_insert] at h
      rcases h with h | h | h
      · have:=f1 h;rw [hka,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      · have:=f2 h;rw [hkc,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      · exact Or.inr h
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
lemma f5 {f:ℕ->List W->Bool} {e n v1 v2 z k k':ℕ} {v:List W} {xs:List X} {S S':Finset ℕ} {ax cx:X} {d':Bool} (hs:p4 mode dom mz P tm (k + 1) z v S) (hm:Min R mz tm (k' + 1) S) (hk:k' ≤ k) (hn:n=v.length) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (hSe:S'.card ≤ e) (hk1:n=e->n=k + 1/\∀ x∈S,b8 v1 v2 x=false->b6 tm fm S x) (hk2:n < e->e=k + 1) (hb:Bi R d' ax.w.tt cx.w.tt S S') (hl:Live R mz tm k' S') (ha:ax.w∈v) (hc:cx.w∈v) (hax:w7 tm fm S ax) (hcx:w7 tm fm S cx) (hp:x5 e n (Y0 mode dom tm fm (bif mode then a6 fm else a6 tm) f g e n v1 v2 z v xs) ax.w cx.w (bif d' then Nat.beq (Nat.land ax.y cx.w.tt) 0 else Nat.beq (Nat.land ax.x cx.w.tt) ax.x) (bif d' then Nat.beq (Nat.land cx.y ax.w.tt) 0 else Nat.beq (Nat.land cx.x ax.w.tt) cx.x) (h9 mode dom d' ax.w cx.w).tt (h9 mode dom d' ax.w cx.w).a (h9 mode dom d' ax.w cx.w).b=false):∃ z' r,f z' r=false/\p4 mode dom mz P tm k z' r S'/\∀ w∈r,w=h9 mode dom d' ax.w cx.w\/w∈v:=by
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
 set oa:=bif d' then Nat.beq (Nat.land ax.y c.tt) 0 else Nat.beq (Nat.land ax.x c.tt) ax.x
 set oc:=bif d' then Nat.beq (Nat.land cx.y a.tt) 0 else Nat.beq (Nat.land cx.x a.tt) cx.x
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
 have hguard:Nat.beq (Nat.land (z + (a.c&&&c.c) - (h9 mode dom d' a c).c) g) g=true:=by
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
  have:xs.map (fun u=>u.w.tt)=v.map W.tt:=by rw [← hmap,List.map_map];rfl
  rw [this];exact hs.rep.1
 have hxsS:∀ u∈xs,u.w.tt∈S/\w7 tm fm S u:=fun u hu =>
  ⟨hs.rep.mem.2 ⟨u.w,hmap▸List.mem_map_of_mem hu,rfl⟩,hxok u hu⟩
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
   have hmid:=z7 Xctx.hmode Xctx.hdom Xctx.htm (t4 hp (fun h=>by omega) (fun h=>Or.inr (fc q2))) hnea hnec hguard hd0 hdm hs.aux hdv hins
   have hvca:v.length=e->b8 v1 v2 a.tt=true /\
    c9 mode dom (bif mode then a6 fm else a6 tm) a.tt xs=true:=by
    intro heq
    obtain ⟨hlenk,havF⟩:=hk1 heq
    have hcardS:S.card=k' + 1:=by have:=hs.rep.card;have:=hmin.size;omega
    refine ⟨?_,?_⟩
    · cases hvc:b8 v1 v2 a.tt with
      | true=>rfl
      | false =>
       exfalso
       exact M2 Xctx.htm Xctx.hfm hm hb hl hcardS q1 q2 (havF a.tt (hs.rep.mem.2 ⟨a,ha,rfl⟩) hvc)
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
   have hmid:=z7 Xctx.hmode Xctx.hdom Xctx.htm (t4 hp (fun h=>by omega) (fun h=>Or.inl (fa q1))) hnea hnec hguard hd0 hdm hs.aux hdv hins
   have hvcc:v.length=e->b8 v1 v2 c.tt=true /\
    c9 mode dom (bif mode then a6 fm else a6 tm) c.tt xs=true:=by
    intro heq
    obtain ⟨hlenk,havF⟩:=hk1 heq
    have hcardS:S.card=k' + 1:=by have:=hs.rep.card;have:=hmin.size;omega
    refine ⟨?_,?_⟩
    · cases hvc:b8 v1 v2 c.tt with
      | true=>rfl
      | false =>
       exfalso
       exact M2 Xctx.htm Xctx.hfm hm hb.symm hl hcardS q2 q1 (havF c.tt (hs.rep.mem.2 ⟨c,hc,rfl⟩) hvc)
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
   have hmid:=z7 Xctx.hmode Xctx.hdom Xctx.htm (t4 hp (fun h=>⟨fa q1,fc q2⟩) (fun h=>Or.inl (fa q1))) hnea hnec hguard hd0 hdm hs.aux hdv hins
   exact fin (fun h=>V7 _ _ _ _) (by simpa using c3) c4 (by rw [← m6];exact (v8 hmid).1 (fa q1) (fc q2))
lemma M0 {R:ℕ->ℕ} {ls0:ℕ} {f:ℕ->ℕ->List W->Bool} {e n v1 v2 z k k':ℕ} {v:List W} {xs:List X} {S S':Finset ℕ} {x y:ℕ} {d':Bool} (hs:p4 mode dom mz P tm (k + 1) z v S) (hm:Min Z0 mz tm (k' + 1) S) (hk:k' ≤ k) (hn:n=v.length) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (hSe:S'.card ≤ e) (hk1:n=e->n=k + 1/\∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u) (hk2:n < e->e=k + 1) (hbi:Bi R d' x y S S') (hl:Live Z0 mz tm k' S') (hcod:Cod R v) (hpor:ls0=0\/x=ls0\/y=ls0\/ls0 < op d' x y) (hp:t3 mode dom tm fm (bif mode then a6 fm else a6 tm) ls0 f g e n v1 v2 z v xs=false):∃ z' r,f (op d' x y) z' r=false/\p4 mode dom mz P tm k z' r S'/\∀ w∈r,(w.tt=op d' x y/\w.r=0)\/w∈v:=by
 rw [W4] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hbi.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hbi.sub.2.1
 obtain ⟨ax,haxm,rfl⟩:=List.mem_map.1 (hmap.symm▸ha)
 obtain ⟨cx,hcxm,rfl⟩:=List.mem_map.1 (hmap.symm▸hc)
 have hbi0:Bi Z0 d' ax.w.tt cx.w.tt S S':=hbi.rel fun _ _ _ _=>E5 _ _ _
 have hr0:ax.w.r=0\/cx.w.r=0:=by
  obtain ⟨_,_,_,_,hal⟩:=hbi
  rcases hal with h1 | h1
  · rcases hcod ax.w ha with h2 | h2;exact Or.inl h2;exact Or.inl (h2.trans h1)
  · rcases hcod cx.w hc with h2 | h2;exact Or.inr h2;exact Or.inr (h2.trans h1)
 have hne:ax≠cx:=fun e'=>hbi.1 (congrArg (fun u:X=>u.w.tt) e')
 rcases J5 hp haxm hcxm hne hr0 with h | h
 · have h1:=F8 (F6 h d' mode dom) hpor
   obtain ⟨z',r,hf,hst,hmem⟩:=f5 Xctx hs hm hk hn hmap hxok hSe hk1 hk2 hbi0 hl ha hc (hxok ax haxm) (hxok cx hcxm) h1
   exact ⟨z',r,hf,hst,fun w hw=>(hmem w hw).imp (fun e'=>⟨by rw [e'];rfl,by rw [e'];rfl⟩) id⟩
 · have hpor':ls0=0\/cx.w.tt=ls0\/ax.w.tt=ls0\/ls0 < op d' cx.w.tt ax.w.tt:=by
    rw [o0];rcases hpor with h1 | h1 | h1 | h1;exacts [Or.inl h1,Or.inr (Or.inr (Or.inl h1)),Or.inr (Or.inl h1),Or.inr (Or.inr (Or.inr h1))]
   have h1:=F8 (F6 h d' mode dom) hpor'
   obtain ⟨z',r,hf,hst,hmem⟩:=f5 Xctx hs hm hk hn hmap hxok hSe hk1 hk2 hbi0.symm hl hc ha (hxok cx hcxm) (hxok ax haxm) h1
   change f (op d' cx.w.tt ax.w.tt) z' r=false at hf
   rw [o0] at hf
   exact ⟨z',r,hf,hst,fun w hw=>(hmem w hw).imp (fun e'=>⟨by rw [e'];exact o0 d' cx.w.tt ax.w.tt,by rw [e'];rfl⟩) id⟩
lemma W6 {R:ℕ->ℕ} {lb:ℕ} {f:ℕ->ℕ->List W->Bool} {e n v1 v2 z k k':ℕ} {v:List W} {xs:List X} {S S':Finset ℕ} {x y:ℕ} {d':Bool} (hs:p4 mode dom mz P tm (k + 1) z v S) (hm:Min Z0 mz tm (k' + 1) S) (hk:k' ≤ k) (hn:n=v.length) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (hSe:S'.card ≤ e) (hk1:n=e->n=k + 1/\∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u) (hk2:n < e->e=k + 1) (hbi:Bi Z0 d' x y S S') (hl:Live Z0 mz tm k' S') (hcod:∀ w∈v,w.r=R w.tt) (hxR:R x≠0) (hyR:R y≠0) (hlb:lb ≤ gkey (R x) (R y) d') (hp:M1 mode dom tm fm (bif mode then a6 fm else a6 tm) lb f g e n v1 v2 z v xs=false):∃ z' r,f (gkey (R x) (R y) d' + 1) z' r=false/\p4 mode dom mz P tm k z' r S'/\∀ w∈r,(w.tt=op d' x y/\w.r=0)\/w∈v:=by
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
lemma D0 {R:ℕ->ℕ} {lb H:ℕ} {f:ℕ->ℕ->List W->Bool} {e n v1 v2 z k k':ℕ} {v:List W} {xs:List X} {S S':Finset ℕ} {x y:ℕ} {d':Bool} (hs:p4 mode dom mz P tm (k + 1) z v S) (hm:Min Z0 mz tm (k' + 1) S) (hk:k' ≤ k) (hn:n=v.length) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) (hSe:S'.card ≤ e) (hk1:n=e->n=k + 1/\∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u) (hk2:n < e->e=k + 1) (hbi:Bi Z0 d' x y S S') (hl:Live Z0 mz tm k' S') (hcod:∀ w∈v,w.r=R w.tt) (hxR:R x≠0) (hyR:R y≠0) (hlb:lb ≤ gkey (R x) (R y) d') (hhb:hb H (gkey (R x) (R y) d')=true) (hp:o6 mode dom tm fm (bif mode then a6 fm else a6 tm) lb H f g e n v1 v2 z v xs=false):∃ z' r,f (gkey (R x) (R y) d' + 1) z' r=false/\p4 mode dom mz P tm k z' r S'/\∀ w∈r,(w.tt=op d' x y/\w.r=0)\/w∈v:=by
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
theorem O8:∀ (fuel:ℕ) (R:ℕ->ℕ) (k ls0 z:ℕ) (v:List W) (S:Finset ℕ),E1 mode dom tm fm g (bif mode then a6 fm else a6 tm) fuel k ls0 z v=false->p4 mode dom mz P tm k z v S->Cod R v->∀ k' ≤ k,Canon mz tm R ls0 k' S->(∀ q < k',¬ Sol Z0 mz tm q (C mz S))->False:=by
 intro fuel
 induction fuel with
 | zero=>intro R k ls0 z v S h;simp [E1] at h
 | succ fuel ih =>
  intro R k ls0 z v S h hs hcod k' hk hc hmin
  change st (E2 v) (fun n=>@Bool.rec (fun _=>Bool)
   (i7 mode dom (bif mode then a6 fm else a6 tm) v fun xs =>
    v0 mode dom (bif mode then a6 fm else a6 tm) (Nat.succ k) n xs fun y v1 v2 =>
     st (Nat.sub k 1) fun k1=>st (Nat.sub k y) fun e =>
      t3 mode dom tm fm (bif mode then a6 fm else a6 tm) ls0 (E1 mode dom tm fm g (bif mode then a6 fm else a6 tm) fuel k1) g e n v1 v2 z v xs)
   true (Nat.ble n 1))=false at h
  rw [d9,B4,bR] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,Bool.cond_false] at h
   have hlen:2 ≤ v.length:=by by_contra hc';rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   have hcov:∀ t f,TF tm fm t f->∃ w∈S,l9 w t f:=fun t f htf =>
    hc.live.cov htf.1 (b7 Xctx.htm (Xctx.hfm▸htf.2))
   have haux':∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt:=fun w hw =>
    Xctx.hdom▸hs.aux w hw
   rw [Xctx.hdom] at h
   obtain ⟨xs,hxs,hmap,hxok⟩:=j0 Xctx.hmz Xctx.htm Xctx.hfm mode Xctx.hmode hs.rep haux' hcov _
   rw [hxs] at h
   obtain ⟨y,v1,v2,hFy,hyk,hvc⟩:=o1 Xctx.hmode Xctx.htm Xctx.hfm Xctx.hT0 Xctx.hT1 hs.rep hs.sub haux' hmap hxok ⟨hc.live,hmin⟩ hk
   have hy:=(hFy _).symm.trans h
   simp only [d9] at hy
   cases hc with
   | stop hcard1 _ =>
    have:=hs.rep.card;omega
   | @bi ls0' k0 d a b S S1 hbi hpor hc1 =>
    obtain ⟨k,rfl⟩:∃ j,k=j + 1:=⟨k - 1,by omega⟩
    have hbi0:Bi Z0 d a b S S1:=hbi.rel fun _ _ _ _=>E5 _ _ _
    have hSe:=NK.sizeB hs.rep.card ⟨hbi0.live hc1.live,hmin⟩ hk hbi0 hc1.live hyk
    have hk1:v.length=k + 1 - y->v.length=k + 1/\∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u:=fun heq=>by
     rcases hyk with rfl | ⟨rfl,hvk,_⟩
     · exact ⟨by omega,hvc (by omega) rfl⟩
     · omega
    have hk2:v.length < k + 1 - y->k + 1 - y=k + 1:=fun heq=>by
     rcases hyk with rfl | ⟨rfl,hvk,_⟩ <;> omega
    rw [← Xctx.hdom] at hy
    obtain ⟨z',r,hf,hst,hmem⟩:=M0 Xctx hs ⟨hbi0.live hc1.live,hmin⟩ (by omega) rfl hmap hxok hSe hk1 hk2 hbi hc1.live hcod hpor hy
    have hcod':Cod R r:=fun w hw=>(hmem w hw).elim (fun e=>Or.inl e.2) (hcod w)
    exact ih R k (op d a b) z' r S1 hf hst hcod' k0 (by omega) hc1 (hbi0.min hc1.live hmin).2
lemma n5 {R:ℕ->ℕ} {K k z y v1 v2:ℕ} {v:List W} {xs:List X} {S:Finset ℕ} (hs:p4 mode dom mz P tm k z v S) (hcod:∀ w∈v,w.r=R w.tt) (hlen:2 ≤ v.length) (hmap:xs.map X.w=v) (hxok:∀ a∈xs,w7 tm fm S a) {k':ℕ} (hk:k' ≤ k) (hkK:k' ≤ K) (hlR:Live R mz tm k' S) (hmW:∀ q < k',¬ Sol Z0 mz tm q (C mz ({x | R x≠0} ∪ (S:Set ℕ)))) (hy:y=0\/(y=1/\v.length=k/\NK Z0 mz tm k' S)) (hvc:v.length=k->y=0->∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u) (hnp:t3 mode dom tm fm (bif mode then a6 fm else a6 tm) 0 (E1 mode dom tm fm g (bif mode then a6 fm else a6 tm) K (k - 1)) g (k - y) v.length v1 v2 z v xs=false):False:=by
 have hmin2:∀ q < k',¬ Sol Z0 mz tm q (C mz S):=fun q hq hs'=>hmW q hq (hs'.mono le_rfl (z6 Set.subset_union_right))
 have hcanon:=J6 k' R 0 S ⟨hlR,hmin2⟩ (zb0 R mz tm k' S)
 cases hcanon with
 | stop hcard1 _ =>
  have:=hs.rep.card;omega
 | @bi ls0' k0 d a b S S1 hbi hpor hc1 =>
  obtain ⟨k,rfl⟩:∃ j,k=j + 1:=⟨k - 1,by omega⟩
  have hbi0:Bi Z0 d a b S S1:=hbi.rel fun _ _ _ _=>E5 _ _ _
  have hSe:=NK.sizeB hs.rep.card ⟨hbi0.live hc1.live,hmin2⟩ hk hbi0 hc1.live hy
  have hk1:v.length=k + 1 - y->v.length=k + 1/\∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u:=fun heq=>by
   rcases hy with rfl | ⟨rfl,hvk,_⟩
   · exact ⟨by omega,hvc (by omega) rfl⟩
   · omega
  have hk2:v.length < k + 1 - y->k + 1 - y=k + 1:=fun heq=>by
   rcases hy with rfl | ⟨rfl,hvk,_⟩ <;> omega
  obtain ⟨z',r,hf,hst,hmem⟩:=M0 Xctx hs ⟨hbi0.live hc1.live,hmin2⟩ (by omega) rfl hmap hxok hSe hk1 hk2 hbi hc1.live (fun w hw=>Or.inr (hcod w hw)) hpor hnp
  have hcod':Cod R r:=fun w hw=>(hmem w hw).elim (fun e=>Or.inl e.2) (fun h=>Or.inr (hcod w h))
  exact O8 Xctx K R k (op d a b) z' r S1 hf hst hcod' k0 (by omega) hc1 (hbi0.min hc1.live hmin2).2
theorem y4 {R:ℕ->ℕ} (hRle:∀ x,R x ≤ 15) (hRinj:∀ x y,R x≠0->R x=R y->x=y) {K:ℕ}:∀ (fuel k lb z:ℕ) (v:List W) (S:Finset ℕ),A0 mode dom tm fm g K (bif mode then a6 fm else a6 tm) fuel k lb z v=false->p4 mode dom mz P tm k z v S->(∀ w∈v,w.r=R w.tt)->∀ k' ≤ k,k' ≤ K->LiveL R lb mz tm k' S->(∀ q < k',¬ Sol Z0 mz tm q (C mz ({x | R x≠0} ∪ (S:Set ℕ))))->False:=by
 intro fuel
 induction fuel with
 | zero=>intro k lb z v S h;simp [A0] at h
 | succ fuel ih =>
  intro k lb z v S h hs hcod k' hk hkK hl hmW
  change st (E2 v) (fun n=>@Bool.rec (fun _=>Bool)
   (i7 mode dom (bif mode then a6 fm else a6 tm) v fun xs =>
    v0 mode dom (bif mode then a6 fm else a6 tm) (Nat.succ k) n xs fun y v1 v2 =>
     st (Nat.sub k 1) fun k1=>st (Nat.sub k y) fun e =>
      @Bool.rec (fun _=>Bool)
       (t3 mode dom tm fm (bif mode then a6 fm else a6 tm) 0 (E1 mode dom tm fm g (bif mode then a6 fm else a6 tm) K k1) g e n v1 v2 z v xs)
       true
       (M1 mode dom tm fm (bif mode then a6 fm else a6 tm) lb (A0 mode dom tm fm g K (bif mode then a6 fm else a6 tm) fuel k1) g e n v1 v2 z v xs))
   true (Nat.ble n 1))=false at h
  rw [d9,B4,bR] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,Bool.cond_false] at h
   have hlen:2 ≤ v.length:=by by_contra hc';rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   have hmin:Min Z0 mz tm k' S:=⟨hl.toZ0,fun q hq hs'=>hmW q hq (hs'.mono le_rfl (z6 Set.subset_union_right))⟩
   have hcov:∀ t f,TF tm fm t f->∃ w∈S,l9 w t f:=fun t f htf =>
    hl.toZ0.cov htf.1 (b7 Xctx.htm (Xctx.hfm▸htf.2))
   have haux':∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt:=fun w hw =>
    Xctx.hdom▸hs.aux w hw
   rw [Xctx.hdom] at h
   obtain ⟨xs,hxs,hmap,hxok⟩:=j0 Xctx.hmz Xctx.htm Xctx.hfm mode Xctx.hmode hs.rep haux' hcov _
   rw [hxs] at h
   obtain ⟨y,v1,v2,hFy,hyk,hvc⟩:=o1 Xctx.hmode Xctx.htm Xctx.hfm Xctx.hT0 Xctx.hT1 hs.rep hs.sub haux' hmap hxok hmin hk
   have hy:=(hFy _).symm.trans h
   simp only [d9] at hy
   obtain ⟨hyO,hyP⟩:=or_false' hy
   rw [← Xctx.hdom] at hyO hyP
   rcases T7 hRle hRinj hl hmW with hlR | ⟨k0,d,a,b,S1,rfl,ha,hb',hlb,hbi,hl1⟩
   · exact n5 Xctx hs hcod hlen hmap hxok hk hkK hlR hmW hyk hvc hyP
   · obtain ⟨k,rfl⟩:∃ j,k=j + 1:=⟨k - 1,by omega⟩
     have hSe:=NK.sizeB hs.rep.card hmin hk hbi hl1.toZ0 hyk
     have hk1:v.length=k + 1 - y->v.length=k + 1/\∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u:=fun heq=>by
      rcases hyk with rfl | ⟨rfl,hvk,_⟩
      · exact ⟨by omega,hvc (by omega) rfl⟩
      · omega
     have hk2:v.length < k + 1 - y->k + 1 - y=k + 1:=fun heq=>by
      rcases hyk with rfl | ⟨rfl,hvk,_⟩ <;> omega
     obtain ⟨z',r,hf,hst,hmem⟩:=W6 Xctx hs hmin (by omega) rfl hmap hxok hSe hk1 hk2 hbi hl1.toZ0 hcod ha hb' hlb hyO
     have hfr:R (op d a b)=0:=by
      by_contra hne
      refine hmW k0 (by omega) (hl1.toZ0.sol.mono le_rfl fun x hx=>?_)
      have hx':=hbi.sub.2.2 hx;simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx';exacts [Or.inl (Or.inl hne),Or.inl (Or.inr hx')]
     have hcod':∀ w∈r,w.r=R w.tt:=fun w hw=>by
      rcases hmem w hw with ⟨e1,e2⟩ | h'
      · rw [e1,e2,hfr]
      · exact hcod w h'
     exact ih k (gkey (R a) (R b) d + 1) z' r S1 hf hst hcod' k0 (by omega) (by omega) hl1 (B5 hbi hmW)
lemma A6 {K H3 ph3 k lb z:ℕ} {v:List W} {S:Finset ℕ} {k':ℕ} (htc:K6 mode dom tm fm g K H3 ph3 (bif mode then a6 fm else a6 tm) k lb z v=false) (hs:p4 mode dom mz P tm k z v S) (hk:k' ≤ k) (hmin:Min Z0 mz tm k' S):∃ xs y v1 v2,2 ≤ v.length/\xs.map X.w=v/\(∀ a∈xs,w7 tm fm S a)/\(y=0\/(y=1/\v.length=k/\NK Z0 mz tm k' S))/\(v.length=k->y=0->∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u)/\o6 mode dom tm fm (bif mode then a6 fm else a6 tm) lb H3 (A0 mode dom tm fm g K (bif mode then a6 fm else a6 tm) K (k - 1)) g (k - y) v.length v1 v2 z v xs=false/\(Nat.beq ph3 1=true->t3 mode dom tm fm (bif mode then a6 fm else a6 tm) 0 (E1 mode dom tm fm g (bif mode then a6 fm else a6 tm) K (k - 1)) g (k - y) v.length v1 v2 z v xs=false):=by
 change st (E2 v) (fun n=>@Bool.rec (fun _=>Bool)
  (i7 mode dom (bif mode then a6 fm else a6 tm) v fun xs =>
   v0 mode dom (bif mode then a6 fm else a6 tm) (Nat.succ k) n xs fun y v1 v2 =>
    st (Nat.sub k 1) fun k1=>st (Nat.sub k y) fun e =>
     @Bool.rec (fun _=>Bool)
      (@Bool.rec (fun _=>Bool) false
       (t3 mode dom tm fm (bif mode then a6 fm else a6 tm) 0 (E1 mode dom tm fm g (bif mode then a6 fm else a6 tm) K k1) g e n v1 v2 z v xs)
       (Nat.beq ph3 1))
      true
      (o6 mode dom tm fm (bif mode then a6 fm else a6 tm) lb H3 (A0 mode dom tm fm g K (bif mode then a6 fm else a6 tm) K k1) g e n v1 v2 z v xs))
  true (Nat.ble n 1))=false at htc
 rw [d9,B4,bR] at htc
 cases h0:Nat.ble v.length 1 with
 | true=>rw [h0] at htc;simp at htc
 | false =>
  rw [h0,Bool.cond_false] at htc
  have hlen:2 ≤ v.length:=by by_contra hc';rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
  have hcov:∀ t f,TF tm fm t f->∃ w∈S,l9 w t f:=fun t f htf =>
   hmin.1.cov htf.1 (b7 Xctx.htm (Xctx.hfm▸htf.2))
  have haux':∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt:=fun w hw =>
   Xctx.hdom▸hs.aux w hw
  rw [Xctx.hdom] at htc
  obtain ⟨xs,hxs,hmap,hxok⟩:=j0 Xctx.hmz Xctx.htm Xctx.hfm mode Xctx.hmode hs.rep haux' hcov _
  rw [hxs] at htc
  obtain ⟨y,v1,v2,hFy,hyk,hvc⟩:=o1 Xctx.hmode Xctx.htm Xctx.hfm Xctx.hT0 Xctx.hT1 hs.rep hs.sub haux' hmap hxok hmin hk
  have hy:=(hFy _).symm.trans htc
  simp only [d9] at hy
  obtain ⟨h1,h2⟩:=or_false' hy
  rw [← Xctx.hdom] at h1 h2
  refine ⟨xs,y,v1,v2,hlen,hmap,hxok,hyk,hvc,h1,fun hph=>?_⟩
  rw [bR,hph,Bool.cond_true] at h2;exact h2
lemma A7 {K H2 ph2 H3 ph3 k lb z:ℕ} {v:List W} {S:Finset ℕ} {k':ℕ} (htc:K7 mode dom tm fm g K H2 ph2 H3 ph3 (bif mode then a6 fm else a6 tm) k lb z v=false) (hs:p4 mode dom mz P tm k z v S) (hk:k' ≤ k) (hmin:Min Z0 mz tm k' S):∃ xs y v1 v2,2 ≤ v.length/\xs.map X.w=v/\(∀ a∈xs,w7 tm fm S a)/\(y=0\/(y=1/\v.length=k/\NK Z0 mz tm k' S))/\(v.length=k->y=0->∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u)/\o6 mode dom tm fm (bif mode then a6 fm else a6 tm) lb H2 (@Bool.rec (fun _=>ℕ->ℕ->List W->Bool) (K6 mode dom tm fm g K H3 ph3 (bif mode then a6 fm else a6 tm) (k - 1)) (A0 mode dom tm fm g K (bif mode then a6 fm else a6 tm) K (k - 1)) (Bool.and (Nat.beq H3 FF) (Nat.beq ph3 1))) g (k - y) v.length v1 v2 z v xs=false/\(Nat.beq ph2 1=true->t3 mode dom tm fm (bif mode then a6 fm else a6 tm) 0 (E1 mode dom tm fm g (bif mode then a6 fm else a6 tm) K (k - 1)) g (k - y) v.length v1 v2 z v xs=false):=by
 change st (E2 v) (fun n=>@Bool.rec (fun _=>Bool)
  (i7 mode dom (bif mode then a6 fm else a6 tm) v fun xs =>
   v0 mode dom (bif mode then a6 fm else a6 tm) (Nat.succ k) n xs fun y v1 v2 =>
    st (Nat.sub k 1) fun k1=>st (Nat.sub k y) fun e =>
     @Bool.rec (fun _=>Bool)
      (@Bool.rec (fun _=>Bool) false
       (t3 mode dom tm fm (bif mode then a6 fm else a6 tm) 0 (E1 mode dom tm fm g (bif mode then a6 fm else a6 tm) K k1) g e n v1 v2 z v xs)
       (Nat.beq ph2 1))
      true
      (o6 mode dom tm fm (bif mode then a6 fm else a6 tm) lb H2
       (@Bool.rec (fun _=>ℕ->ℕ->List W->Bool)
        (K6 mode dom tm fm g K H3 ph3 (bif mode then a6 fm else a6 tm) k1)
        (A0 mode dom tm fm g K (bif mode then a6 fm else a6 tm) K k1)
        (Bool.and (Nat.beq H3 FF) (Nat.beq ph3 1)))
       g e n v1 v2 z v xs))
  true (Nat.ble n 1))=false at htc
 rw [d9,B4,bR] at htc
 cases h0:Nat.ble v.length 1 with
 | true=>rw [h0] at htc;simp at htc
 | false =>
  rw [h0,Bool.cond_false] at htc
  have hlen:2 ≤ v.length:=by by_contra hc';rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
  have hcov:∀ t f,TF tm fm t f->∃ w∈S,l9 w t f:=fun t f htf =>
   hmin.1.cov htf.1 (b7 Xctx.htm (Xctx.hfm▸htf.2))
  have haux':∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt:=fun w hw =>
   Xctx.hdom▸hs.aux w hw
  rw [Xctx.hdom] at htc
  obtain ⟨xs,hxs,hmap,hxok⟩:=j0 Xctx.hmz Xctx.htm Xctx.hfm mode Xctx.hmode hs.rep haux' hcov _
  rw [hxs] at htc
  obtain ⟨y,v1,v2,hFy,hyk,hvc⟩:=o1 Xctx.hmode Xctx.htm Xctx.hfm Xctx.hT0 Xctx.hT1 hs.rep hs.sub haux' hmap hxok hmin hk
  have hy:=(hFy _).symm.trans htc
  simp only [d9] at hy
  obtain ⟨h1,h2⟩:=or_false' hy
  rw [← Xctx.hdom] at h1 h2
  refine ⟨xs,y,v1,v2,hlen,hmap,hxok,hyk,hvc,h1,fun hph=>?_⟩
  rw [bR,hph,Bool.cond_true] at h2;exact h2
end SoundSearch
lemma u5 (L:List ℕ) (m s k:ℕ):f9 L m s k=0\/(k ≤ f9 L m s k/\f9 L m s k < k + L.length):=by
 induction L generalizing k with
 | nil=>simp [f9]
 | cons w ws ih =>
  unfold f9
  cases Nat.beq (Nat.land w m) s
  · simp only [Bool.cond_false,List.length_cons]
    rcases ih (k + 1) with h | ⟨h1,h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨by omega,by omega⟩
  · simp only [Bool.cond_true,List.length_cons];exact Or.inr ⟨le_rfl,by omega⟩
lemma L6 (L:List ℕ) (m:ℕ):∀ {s s' k:ℕ},1 ≤ k->f9 L m s k≠0->f9 L m s k=f9 L m s' k->s=s':=by
 induction L with
 | nil=>intro s s' k _ h1;simp [f9] at h1
 | cons w ws ih =>
  intro s s' k hk h1 he
  unfold f9 at h1 he
  cases c1:Nat.beq (Nat.land w m) s <;> cases c2:Nat.beq (Nat.land w m) s' <;> simp only [c1,c2,Bool.cond_true,Bool.cond_false] at h1 he
  · exact ih (by omega) h1 he
  · rcases u5 ws m s (k + 1) with h0 | ⟨hb,_⟩
    · exact absurd h0 h1
    · omega
  · rcases u5 ws m s' (k + 1) with h0 | ⟨hb,_⟩
    · rw [he] at h1;exact absurd h0 h1
    · omega
  · exact (Nat.eq_of_beq_eq_true c1).symm.trans (Nat.eq_of_beq_eq_true c2)
lemma L4 (L:List ℕ) (m s:ℕ):∀ {k:ℕ},1 ≤ k->(∃ w∈L,w&&&m=s)->f9 L m s k≠0:=by
 induction L with
 | nil=>rintro k _ ⟨w,hw,_⟩;simp at hw
 | cons w ws ih =>
  intro k hk ⟨w',hw',he⟩
  unfold f9
  cases c1:Nat.beq (Nat.land w m) s
  · simp only [Bool.cond_false]
    refine ih (by omega) ⟨w',?_,he⟩
    simp only [List.mem_cons] at hw'
    rcases hw' with rfl | hw'
    · rw [nl,he,Nat.beq_refl] at c1;simp at c1
    · exact hw'
  · simp only [Bool.cond_true];omega
lemma L5 (L:List ℕ) (m s:ℕ):∀ {k:ℕ},f9 L m s k≠0->∃ w∈L,w&&&m=s:=by
 induction L with
 | nil=>intro k h;simp [f9] at h
 | cons w ws ih =>
  intro k h
  unfold f9 at h
  cases c1:Nat.beq (Nat.land w m) s <;> simp only [c1,Bool.cond_true,Bool.cond_false] at h
  · obtain ⟨w',hw',he⟩:=ih h;exact ⟨w',by simp [hw'],he⟩
  · exact ⟨w,by simp,Nat.eq_of_beq_eq_true c1⟩
lemma T1:rankP.length=MAXR:=by decide
lemma C6:∀ x,x∈rankP ↔ x∈rawP:=by
 have h1:∀ x∈rankP,x∈rawP:=by decide
 have h2:∀ x∈rawP,x∈rankP:=by decide
 exact fun x=>⟨h1 x,h2 x⟩
lemma E7 (m s:ℕ):g9 m s ≤ MAXR:=by
 rcases u5 rankP m s 1 with h | ⟨_,h⟩
 · change g9 m s=0 at h;omega
 · have hlen:rankP.length=MAXR:=T1
   change g9 m s < 1 + rankP.length at h;omega
lemma V8 (m x y:ℕ) (hx:g9 m x≠0) (he:g9 m x=g9 m y):x=y :=
 L6 rankP m (by omega) hx he
lemma x8 (m s:ℕ):g9 m s≠0 ↔ ∃ w∈rawP,w&&&m=s:=by
 constructor
 · intro h;obtain ⟨w,hw,e⟩:=L5 rankP m s h;exact ⟨w,(C6 w).1 hw,e⟩
 · rintro ⟨w,hw,e⟩;exact L4 rankP m s (by omega) ⟨w,(C6 w).2 hw,e⟩
lemma zb1 (mode:Bool) (dom:ℕ) (P:List ℕ) (mz s:ℕ):WOk P (mkW mode dom P mz s):=by
 have h01:∀ f:ℕ->Bool,∀ d∈P.map (fun n=>I5 (f n)),d ≤ 1:=by
  intro f d hd;simp only [List.mem_map] at hd;obtain ⟨n,_,rfl⟩:=hd;cases f n <;> simp [I5]
 have bt:∀ f:ℕ->Bool,∀ j < P.length,(pL (P.map fun n=>I5 (f n))).testBit (4 * j)=true->f (P.getD j 0)=true:=by
  intro f j hj h
  have h:=((W2 (h01 f) _).1 h).2.2
  rw [show 4 * j / 4=j by omega,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj] at h
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
  simp at h ⊢;cases hf:f P[j] <;> simp [I5,hf] at h ⊢
 refine ⟨?_,?_,rfl,fun j hj h=>?_,fun j hj h=>?_⟩
 · have:=P6 (h01 fun n=>Nat.beq (Nat.land s n) 0);rwa [List.length_map] at this
 · have:=P6 (h01 fun n=>Nat.beq (Nat.land s n) n);rwa [List.length_map] at this
 · exact Nat.eq_of_beq_eq_true (bt (fun n=>Nat.beq (Nat.land s n) 0) j hj h)
 · exact Nat.eq_of_beq_eq_true (bt (fun n=>Nat.beq (Nat.land s n) n) j hj h)
lemma U4 (o w:W) (t:List W):E6 o (w::t)=bif Nat.ble w.tt o.tt then (bif Nat.beq o.tt w.tt then w::t else o::w::t) else w::E6 o t:=by
 change @Bool.rec (fun _=>List W) (w::E6 o t) (@Bool.rec (fun _=>List W) (o::w::t) (w::t) (Nat.beq o.tt w.tt)) (Nat.ble w.tt o.tt)=_
 cases Nat.ble w.tt o.tt <;> cases Nat.beq o.tt w.tt <;> rfl
def Srt (v:List W):Prop:=v.Pairwise (fun a b=>b.tt < a.tt)
lemma U3 {o:W} {v:List W} (hv:Srt v):Srt (E6 o v)/\(∀ w∈E6 o v,w=o\/w∈v)/\(∃ w∈E6 o v,w.tt=o.tt)/\∀ w∈v,w∈E6 o v:=by
 induction v with
 | nil=>exact ⟨List.pairwise_singleton _ _,by simp [E6],⟨o,by simp [E6],rfl⟩,by simp⟩
 | cons x t ih =>
  have hp:=List.pairwise_cons.1 hv
  obtain ⟨i1,i2,i3,i4⟩:=ih hp.2
  rw [U4]
  cases h1:Nat.ble x.tt o.tt with
  | true =>
   have hle:=Nat.le_of_ble_eq_true h1
   cases h2:Nat.beq o.tt x.tt with
   | true=>exact ⟨hv,fun w hw=>Or.inr hw,⟨x,by simp,(Nat.eq_of_beq_eq_true h2).symm⟩,fun w hw=>hw⟩
   | false =>
    have hne:o.tt≠x.tt:=fun e=>by rw [e,Nat.beq_refl] at h2;simp at h2
    refine ⟨List.pairwise_cons.2 ⟨fun w hw=>?_,hv⟩,fun w hw=>by simpa using hw,⟨o,by simp,rfl⟩,fun w hw=>by simp at hw ⊢;tauto⟩
    simp only [List.mem_cons] at hw;rcases hw with rfl | hw
    · omega
    · have:=hp.1 w hw;omega
  | false =>
   have hlt:o.tt < x.tt:=by by_contra hc;rw [Nat.ble_eq_true_of_le (by omega)] at h1;simp at h1
   refine ⟨List.pairwise_cons.2 ⟨fun w hw=>?_,i1⟩,fun w hw=>?_,?_,fun w hw=>?_⟩
   · rcases i2 w hw with rfl | h
     · exact hlt
     · exact hp.1 w h
   · simp only [Bool.cond_false,List.mem_cons] at hw ⊢
     rcases hw with rfl | hw
     · simp
     · rcases i2 w hw with h | h <;> simp [h]
   · obtain ⟨w,hw,e⟩:=i3;exact ⟨w,by simp [hw],e⟩
   · simp only [Bool.cond_false,List.mem_cons] at hw ⊢
     rcases hw with rfl | hw
     · simp
     · exact Or.inr (i4 w hw)
lemma X7 (mode:Bool) (dom:ℕ) (P:List ℕ) (m:ℕ) (L:List ℕ):Srt (Q5 mode dom P m L)/\(∀ w∈Q5 mode dom P m L,∃ x∈L,w=mkW mode dom P m (x&&&m))/\∀ x∈L,x&&&m≠0->x&&&m≠m->∃ w∈Q5 mode dom P m L,w.tt=x&&&m:=by
 induction L with
 | nil=>exact ⟨List.Pairwise.nil,by simp [Q5],by simp⟩
 | cons y L ih =>
  obtain ⟨i1,i2,i3⟩:=ih
  have e:Q5 mode dom P m (y::L) =
   bif Nat.beq (Nat.land y m) 0 then Q5 mode dom P m L
   else bif Nat.beq (Nat.land y m) m then Q5 mode dom P m L
   else E6 (mkW mode dom P m (Nat.land y m)) (Q5 mode dom P m L):=by
   change @Bool.rec (fun _=>List W)
    (@Bool.rec (fun _=>List W) (E6 (mkW mode dom P m (Nat.land y m)) (Q5 mode dom P m L)) (Q5 mode dom P m L) (Nat.beq (Nat.land y m) m))
    (Q5 mode dom P m L) (Nat.beq (Nat.land y m) 0)=_
   cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
  have old:∀ w∈Q5 mode dom P m L,∃ x∈y::L,w=mkW mode dom P m (x&&&m):=fun w hw=>by
   obtain ⟨x,hx,e'⟩:=i2 w hw;exact ⟨x,by simp [hx],e'⟩
  rw [e]
  cases h1:Nat.beq (Nat.land y m) 0 with
  | true =>
   refine ⟨i1,old,fun x hx h2 h3=>?_⟩
   simp only [List.mem_cons] at hx;rcases hx with rfl | hx
   · exact absurd (Nat.eq_of_beq_eq_true h1) h2
   · exact i3 x hx h2 h3
  | false =>
   cases h1':Nat.beq (Nat.land y m) m with
   | true =>
    refine ⟨i1,old,fun x hx h2 h3=>?_⟩
    simp only [List.mem_cons] at hx;rcases hx with rfl | hx
    · exact absurd (Nat.eq_of_beq_eq_true h1') h3
    · exact i3 x hx h2 h3
   | false =>
    obtain ⟨j1,j2,j3,j4⟩:=U3 (o:=mkW mode dom P m (Nat.land y m)) i1
    refine ⟨j1,fun w hw=>?_,fun x hx h2 h3=>?_⟩
    · rcases j2 w hw with rfl | h
      · exact ⟨y,by simp,rfl⟩
      · exact old w h
    · simp only [List.mem_cons] at hx;rcases hx with rfl | hx
      · exact j3
      · obtain ⟨w,hw,e'⟩:=i3 x hx h2 h3;exact ⟨w,j4 w hw,e'⟩
lemma K3 {L:List ℕ} {mz tm:ℕ} (h:u7 L mz tm=false):∀ w∈L,w&&&mz≠tm:=by
 induction L with
 | nil=>simp
 | cons a t ih =>
  change (@Bool.rec (fun _=>Bool) (u7 t mz tm) true (Nat.beq (Nat.land a mz) tm))=false at h
  rw [bR] at h
  intro w hw
  rcases List.mem_cons.1 hw with rfl | hw
  · intro he;rw [nl,he,Nat.beq_refl] at h;simp at h
  · refine ih ?_ w hw
    revert h;cases Nat.beq (Nat.land a mz) tm <;> simp
lemma N1 {L:List ℕ} {mz tm:ℕ} (h:u7 L mz tm=true):∃ w∈L,w&&&mz=tm:=by
 induction L with
 | nil=>simp [u7] at h
 | cons a t ih =>
  change (@Bool.rec (fun _=>Bool) (u7 t mz tm) true (Nat.beq (Nat.land a mz) tm))=true at h
  rw [bR] at h
  cases ha:Nat.beq (Nat.land a mz) tm
  · rw [ha,Bool.cond_false] at h;obtain ⟨w,hw,he⟩:=ih h;exact ⟨w,by simp [hw],he⟩
  · exact ⟨a,by simp,Nat.eq_of_beq_eq_true ha⟩
def WZ (m:ℕ):Set ℕ:=(fun w=>w&&&m) '' {w | w∈rawP}
def Imp (m L:ℕ):Prop :=
 T&&&m≠0/\T&&&m≠m/\∀ q < L,¬ Sol Z0 m (T&&&m) q (C m (WZ m))
lemma Sol.project {m n tg q:ℕ} {S:Set ℕ} (hnm:n&&&m=n) (h:Sol Z0 m tg q (C m S)):Sol Z0 n (tg&&&n) q (C n ((fun x=>x&&&n) '' S)):=by
 have sub_C_img:∀ {A:Set ℕ} {x:ℕ},x∈C m A->x&&&n∈C n ((fun y=>y&&&n) '' A):=by
  intro A x hx
  rcases hx with hx | (rfl | rfl)
  · exact Or.inl ⟨x,hx,rfl⟩
  · simp [C]
  · rw [Nat.and_comm,hnm];simp [C]
 have aux:∀ {q:ℕ} {U:Set ℕ},Sol Z0 m tg q U->Sol Z0 n (tg&&&n) q ((fun x=>x&&&n) '' U):=by
  intro q U hs
  induction hs with
  | done h=>exact .done ⟨tg,h,rfl⟩
  | @bi q U d a b ha hb _ _ ih =>
   refine .bi (d:=d) ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ (E5 _ _ _) (ih.mono le_rfl ?_)
   rintro y ⟨x,hx,rfl⟩
   rcases Set.mem_insert_iff.1 hx with rfl | hx
   · dsimp only;rw [r7];exact Or.inl rfl
   · exact Or.inr ⟨x,hx,rfl⟩
 exact (aux h).mono le_rfl (by rintro y ⟨x,hx,rfl⟩;exact sub_C_img hx)
lemma imp_inherit {m m' L:ℕ} (hm':m'&&&m=m') (h0:T&&&m≠0) (h1:T&&&m≠m) (hi:Imp m' L):Imp m L:=by
 refine ⟨h0,h1,fun q hq hs=>?_⟩
 have hp:=hs.project hm'
 have hT:(T&&&m)&&&m'=T&&&m':=by rw [Nat.and_assoc,Nat.and_comm m m',hm']
 have hW:(fun x=>x&&&m') '' WZ m=WZ m':=by
  ext y;simp only [Set.mem_image,WZ,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩;exact ⟨w,hw,by rw [Nat.and_assoc,Nat.and_comm m m',hm']⟩
  · rintro ⟨w,hw,rfl⟩;exact ⟨w&&&m,⟨w,hw,rfl⟩,by rw [Nat.and_assoc,Nat.and_comm m m',hm']⟩
 rw [hT,hW] at hp
 exact hi.2.2 q hq hp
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
  · rw [ite_eq_left ha,Nat.testBit_or,Bool.or_eq_true,b9]
    constructor
    · rintro ((h | h) | ⟨i,hi,hxi,hsi⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a,by simp,ha,(of_decide_eq_true h).symm⟩
      · exact Or.inr ⟨i,by simp [hi],hxi,hsi⟩
    · rintro (h | ⟨i,hi,hxi,hsi⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.1 hi with rfl | hi
        · exact Or.inl (Or.inr (by simp [hsi]))
        · exact Or.inr ⟨i,hi,hxi,hsi⟩
  · rw [ite_eq_right ha]
    constructor
    · rintro (h | ⟨i,hi,hxi,hsi⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i,by simp [hi],hxi,hsi⟩
    · rintro (h | ⟨i,hi,hxi,hsi⟩)
      · exact Or.inl h
      · rcases List.mem_cons.1 hi with rfl | hi
        · exact absurd hxi ha
        · exact Or.inr ⟨i,hi,hxi,hsi⟩
lemma e3 {σ:ℕ->ℕ} (hσ_lt:∀ i < a8,σ i < a8) (hσ_inv:∀ i < a8,σ (σ i)=i) (x k:ℕ):(a9 σ x).testBit k=if k < a8 then x.testBit (σ k) else false:=by
 by_cases hk:k < a8
 · rw [ite_eq_left hk]
   cases hx:x.testBit (σ k) with
   | true =>
    exact (n0 σ x (List.range a8) 0 k).2
     (Or.inr ⟨σ k,List.mem_range.2 (hσ_lt k hk),hx,hσ_inv k hk⟩)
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
 apply Nat.eq_of_testBit_eq;intro k
 rw [e3 hσ_lt hσ_inv]
 by_cases hk:k < a8
 · rw [ite_eq_left hk,e3 hσ_lt hσ_inv,ite_eq_left (hσ_lt k hk),hσ_inv k hk]
 · rw [ite_eq_right hk]
   exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))).symm
lemma permNat_lt {σ:ℕ->ℕ} (hσ_lt:∀ i < a8,σ i < a8) (hσ_inv:∀ i < a8,σ (σ i)=i) (x:ℕ):a9 σ x < 2 ^ a8:=by
 have heq:a9 σ x=a9 σ x&&&FULL:=by
  apply Nat.eq_of_testBit_eq;intro k
  rw [Nat.testBit_and,e3 hσ_lt hσ_inv]
  by_cases hk:k < a8
  · have hf:FULL.testBit k=true:=by
     have h:∀ j:Fin a8,FULL.testBit j.val=true:=by decide
     exact h ⟨k,hk⟩
    rw [ite_eq_left hk,hf,Bool.and_true]
  · rw [ite_eq_right hk,Bool.false_and]
 rw [heq];exact lt_of_le_of_lt Nat.and_le_right (by decide)
lemma L7 {σ:ℕ->ℕ} (hσ_lt:∀ i < a8,σ i < a8) (hσ_inv:∀ i < a8,σ (σ i)=i) {x y:ℕ} (hx:x < 2 ^ a8) (hy:y < 2 ^ a8) (heq:a9 σ x=a9 σ y):x=y:=by
 have:=congrArg (a9 σ) heq
 rwa [o4 hσ_lt hσ_inv hx,o4 hσ_lt hσ_inv hy] at this
lemma B0 {σ:ℕ->ℕ} (hσ_lt:∀ i < a8,σ i < a8) (hσ_inv:∀ i < a8,σ (σ i)=i):a9 σ 0=0:=by
 apply Nat.eq_of_testBit_eq;intro k
 rw [e3 hσ_lt hσ_inv];split_ifs <;> simp
lemma r8 {σ:ℕ->ℕ} (hσ_lt:∀ i < a8,σ i < a8) (hσ_inv:∀ i < a8,σ (σ i)=i) (x y:ℕ):a9 σ (x&&&y)=a9 σ x&&&a9 σ y:=by
 apply Nat.eq_of_testBit_eq;intro k
 rw [Nat.testBit_and,e3 hσ_lt hσ_inv,e3 hσ_lt hσ_inv,e3 hσ_lt hσ_inv]
 by_cases hk:k < a8
 · simp [hk,Nat.testBit_and]
 · simp [hk]
lemma O0 {σ:ℕ->ℕ} (hσ_lt:∀ i < a8,σ i < a8) (hσ_inv:∀ i < a8,σ (σ i)=i) (x y:ℕ):a9 σ (x|||y)=a9 σ x|||a9 σ y:=by
 apply Nat.eq_of_testBit_eq;intro k
 rw [Nat.testBit_or,e3 hσ_lt hσ_inv,e3 hσ_lt hσ_inv,e3 hσ_lt hσ_inv]
 by_cases hk:k < a8
 · simp [hk,Nat.testBit_or]
 · simp [hk]
lemma F4 {σ:ℕ->ℕ} (hσ_lt:∀ i < a8,σ i < a8) (hσ_inv:∀ i < a8,σ (σ i)=i) (d:Bool) (x y:ℕ):a9 σ (op d x y)=op d (a9 σ x) (a9 σ y):=by
 cases d
 · exact r8 hσ_lt hσ_inv x y
 · exact O0 hσ_lt hσ_inv x y
lemma Sol.perm {σ:ℕ->ℕ} (hσ_lt:∀ i < a8,σ i < a8) (hσ_inv:∀ i < a8,σ (σ i)=i) {m m' tg q:ℕ} {U:Set ℕ} (h:Sol Z0 m tg q U):Sol Z0 m' (a9 σ tg) q ((a9 σ) '' U):=by
 induction h with
 | done ht=>exact .done ⟨tg,ht,rfl⟩
 | @bi q U d a b ha hb _ _ ih =>
  refine .bi (d:=d) ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ (E5 _ _ _) (ih.mono le_rfl ?_)
  rintro y ⟨x,hx,rfl⟩
  rcases Set.mem_insert_iff.1 hx with rfl | hx
  · rw [F4 hσ_lt hσ_inv];exact Or.inl rfl
  · exact Or.inr ⟨x,hx,rfl⟩
theorem imp_sym {σ:ℕ->ℕ} {mz mz' L:ℕ} (hσ_lt:∀ i:Fin a8,σ i.val < a8) (hσ_inv:∀ i:Fin a8,σ (σ i.val)=i.val) (hmz:mz < 2 ^ a8) (hmz':mz' < 2 ^ a8) (heqm:a9 σ mz=mz') (heqT:a9 σ (T&&&mz)=T&&&mz') (hraw:∀ w∈rawP,a9 σ w∈rawP) (hi:Imp mz L):Imp mz' L:=by
 have hlt:∀ i < a8,σ i < a8:=fun i h=>hσ_lt ⟨i,h⟩
 have hinv:∀ i < a8,σ (σ i)=i:=fun i h=>hσ_inv ⟨i,h⟩
 have heqm':a9 σ mz'=mz:=by rw [← heqm,o4 hlt hinv hmz]
 have hTmz_lt:T&&&mz < 2 ^ a8:=lt_of_le_of_lt Nat.and_le_right hmz
 have heqT':a9 σ (T&&&mz')=T&&&mz:=by rw [← heqT,o4 hlt hinv hTmz_lt]
 refine ⟨?_,?_,fun q hq hsol=>?_⟩
 · intro h0;apply hi.1
   rw [← heqT',h0,B0 hlt hinv]
 · intro h1;apply hi.2.1
   rw [← heqT',h1,heqm']
 · have hsp:=hsol.perm (m':=mz) hlt hinv
   rw [heqT'] at hsp
   refine hi.2.2 q hq (hsp.mono le_rfl ?_)
   rintro y ⟨x,hx,rfl⟩
   rcases hx with ⟨w,hw,rfl⟩ | (rfl | rfl)
   · rw [r8 hlt hinv,heqm']
     exact Or.inl ⟨a9 σ w,hraw w hw,rfl⟩
   · rw [B0 hlt hinv];exact Or.inr (Or.inl rfl)
   · rw [heqm'];exact Or.inr (Or.inr rfl)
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
 cases hle:Nat.ble ra rb with
 | true=>simp only [Bool.cond_true];exact aux (Nat.le_of_ble_eq_true hle) hb
 | false =>
  have hgt:rb < ra:=by by_contra hc;rw [Nat.ble_eq_true_of_le (by omega)] at hle;simp at hle
  simp only [Bool.cond_false]
  exact (aux (by omega) ha).trans (n8 (π rb) (π ra) d)
lemma LiveG.perm {σ π:ℕ->ℕ} {mz tm:ℕ} (hσ_lt:∀ i < a8,σ i < a8) (hσ_inv:∀ i < a8,σ (σ i)=i) (hmz:mz < 2 ^ a8) (heqT:a9 σ tm=tm) (hRle:∀ x,g9 mz x ≤ 12) (hπ0:π 0=0) (hπ_inv:∀ i ≤ 12,π (π i)=i) (hσR:∀ x,x&&&mz=x->g9 mz (a9 σ x)=π (g9 mz x)):∀ {k:ℕ} {S G:Finset ℕ},(∀ x∈S,x&&&mz=x)->LiveG (g9 mz) mz tm k S G->LiveG (g9 mz) mz tm k (S.image (a9 σ)) (G.image (symKey π)):=by
 classical
 have hsub_lt:∀ {x:ℕ},x&&&mz=x->x < 2 ^ a8:=fun {x} hx =>
  lt_of_le_of_lt (by rw [← hx];exact Nat.and_le_right) hmz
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
   (by rwa [← F4 hσ_lt hσ_inv,← Finset.image_insert])
  rw [Finset.image_insert,Finset.image_insert]
  have hRa:g9 mz (a9 σ a)=π (g9 mz a):=hσR a haS
  have hRb:g9 mz (a9 σ b)=π (g9 mz b):=hσR b hbS
  have hiff:(g9 mz (a9 σ a)≠0/\g9 mz (a9 σ b)≠0) ↔ (g9 mz a≠0/\g9 mz b≠0):=by
   rw [hRa,hRb,hπ_ne0 (hRle a),hπ_ne0 (hRle b)]
  by_cases hW:g9 mz a≠0/\g9 mz b≠0
  · have hW':g9 mz (a9 σ a)≠0/\g9 mz (a9 σ b)≠0:=hiff.2 hW
    rw [ite_eq_left hW'] at hstep
    rw [ite_eq_left hW,Finset.image_insert,x7 (hRle a) (hRle b),← hRa,← hRb]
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
  change (@Bool.rec (fun _=>Bool) false (h (pk P.length (fun j=>8 + b j - cnt acc j)) []) (Nat.ble 2 n))=false at hh
  rw [bR,Nat.ble_eq_true_of_le (by simpa using h2),Bool.cond_true] at hh
  simpa [cnt] using hh
 | cons e xs ih =>
  intro n b acc h hwok hb hh r hr hess hnd h2 hK hcnt
  rw [List.map_cons,List.nodup_cons] at hnd
  have hww:=hwok e (by simp)
  have hvw:∀ u∈xs,WOk P u.w:=fun u hu=>hwok u (by simp [hu])
  change (@Bool.rec (fun _=>Bool)
   (@Bool.rec (fun _=>Bool) false (g6 g K xs n (pk P.length (fun j=>8 + b j - cnt acc j)) h) (Nat.beq e.x 0))
   (st (Nat.sub (pk P.length (fun j=>8 + b j - cnt acc j)) e.w.c) fun z' =>
    @Bool.rec (fun _=>Bool)
     (@Bool.rec (fun _=>Bool) false (g6 g K xs n (pk P.length (fun j=>8 + b j - cnt acc j)) h) (Nat.beq e.x 0))
     (@Bool.rec (fun _=>Bool)
      (@Bool.rec (fun _=>Bool) false (g6 g K xs n (pk P.length (fun j=>8 + b j - cnt acc j)) h) (Nat.beq e.x 0))
      true
      (g6 g K xs (Nat.succ n) z' (fun z0 r=>h z0 (e.w::r))))
     (Nat.beq (Nat.land z' g) g))
   (Nat.ble (Nat.succ n) (Nat.succ K)))=false at hh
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
    cases hble:Nat.ble (Nat.succ n) (Nat.succ K)
    · rw [hble,Bool.cond_false,bR,hbeq0,Bool.cond_true] at hh;exact hh
    · rw [hble,Bool.cond_true,d9,bR] at hh
      cases hgd:Nat.beq (Nat.land _ g) g
      · rw [hgd,Bool.cond_false,bR,hbeq0,Bool.cond_true] at hh;exact hh
      · rw [hgd,Bool.cond_true,bR] at hh
        revert hh;cases g6 g K xs (Nat.succ n) _ _ <;> simp [hbeq0]
   exact ih n b acc h hvw hb hskip r hr' (fun u hu hux=>hess u (by simp [hu]) hux) hnd.2 h2 hK hcnt
  | cons_cons _ hr' =>
   rename_i r'
   have hn1:Nat.ble (Nat.succ n) (Nat.succ K)=true:=Nat.ble_eq_true_of_le (by simp at hK;omega)
   rw [hn1,Bool.cond_true,d9,bR] at hh
   have hsub_z:Nat.sub (pk P.length (fun j=>8 + b j - cnt acc j)) e.w.c =
    pk P.length (fun j=>8 + b j - cnt (e.w::acc) j):=by
    change pk P.length (fun j=>8 + b j - cnt acc j) - e.w.c=_
    rw [Q2 hww,J2]
    · refine p7 fun j hj=>?_
      have hc:=hcnt j hj;simp only [l5] at hc ⊢;omega
    · intro j hj;have hc:=hcnt j hj;simp only [l5] at hc;omega
   have hgd:Nat.beq (Nat.land (pk P.length (fun j=>8 + b j - cnt (e.w::acc) j)) g) g=true:=by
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
  (y=0\/(y=1/\v.length=K/\NK Z0 mz tm k' S)) /\
  (v.length=K->y=0->∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u) /\
  o6 mode dom tm fm (bif mode then a6 fm else a6 tm) 0 p.h1 (K7 mode dom tm fm g K p.h2 p.ph2 p.h3 p.ph3 (bif mode then a6 fm else a6 tm) (K - 1)) g (K - y) v.length v1 v2 z v xs=false:=by
  intro p hp
  have hp':=h p hp
  change st (E2 v) (fun n=>@Bool.rec (fun _=>Bool)
   (i7 mode dom (bif mode then a6 fm else a6 tm) v fun xs =>
    v0 mode dom (bif mode then a6 fm else a6 tm) (Nat.succ K) n xs fun y v1 v2 =>
     st (Nat.sub K 1) fun k1=>st (Nat.sub K y) fun e =>
      o6 mode dom tm fm (bif mode then a6 fm else a6 tm) 0 p.h1 (K7 mode dom tm fm g K p.h2 p.ph2 p.h3 p.ph3 (bif mode then a6 fm else a6 tm) k1) g e n v1 v2 z v xs)
   true (Nat.ble n 1))=false at hp'
  rw [d9,B4,bR] at hp'
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at hp';simp at hp'
  | false =>
   rw [h0,Bool.cond_false] at hp'
   have hlen:2 ≤ v.length:=by by_contra hc';rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   have hcov:∀ t f,TF tm fm t f->∃ w∈S,l9 w t f:=fun t f htf =>
    hl.cov htf.1 (b7 Xctx.htm (Xctx.hfm▸htf.2))
   have haux':∀ w∈v,w.aux=c6 mode (bif mode then tm else fm) w.tt:=fun w hw =>
    Xctx.hdom▸hs.aux w hw
   rw [Xctx.hdom] at hp'
   obtain ⟨xs,hxs,hmap,hxok⟩:=j0 Xctx.hmz Xctx.htm Xctx.hfm mode Xctx.hmode hs.rep haux' hcov _
   rw [hxs] at hp'
   obtain ⟨y,v1,v2,hFy,hyk,hvc⟩:=o1 Xctx.hmode Xctx.htm Xctx.hfm Xctx.hT0 Xctx.hT1 hs.rep hs.sub haux' hmap hxok hmin hk
   have hy:=(hFy _).symm.trans hp'
   simp only [d9] at hy
   rw [← Xctx.hdom] at hy
   exact ⟨xs,y,v1,v2,hlen,hmap,hxok,hyk,hvc,hy⟩
 by_cases hGe:G=∅
 · cases hlG.toR hGe with
   | stop =>
    have ⟨p0,hp0⟩:∃ p,p∈M:=by cases M with | nil=>exact absurd rfl hM_ne | cons p _=>exact ⟨p,by simp⟩
    obtain ⟨_,_,_,_,hlen,_,_,_,_,_⟩:=un p0 hp0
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
    have hx':=hbi1.sub.2.2 hx;simp only [Finset.mem_insert] at hx'
    rcases hx' with rfl | hx';exacts [Or.inl (Or.inl hne),Or.inl (Or.inr hx')]
   have hmW1:=B5 hbi1 hmW
   have hmin1:Min Z0 mz tm k0 S1:=⟨hlG1.toZ0,fun q hq hs'=>hmW1 q hq (hs'.mono le_rfl (z6 Set.subset_union_right))⟩
   have step1:∀ p∈M,hb p.h1 (gkey (R a1) (R b1) d1)=true ->
    ∃ z1 r1,K7 mode dom tm fm g (K + 1) p.h2 p.ph2 p.h3 p.ph3 (bif mode then a6 fm else a6 tm) K (gkey (R a1) (R b1) d1 + 1) z1 r1=false /\
     p4 mode dom mz P tm K z1 r1 S1/\∀ w∈r1,w.r=R w.tt:=by
    intro p hp hhb1
    obtain ⟨xs,y,v1,v2,_,hmap,hxok,hyk,hvc,hnode⟩:=un p hp
    have hSe:=NK.sizeB hs.rep.card hmin hk hbi1 hlG1.toZ0 hyk
    have hk1:v.length=K + 1 - y->v.length=K + 1/\∀ u∈S,b8 v1 v2 u=false->b6 tm fm S u:=fun heq=>by
     rcases hyk with rfl | ⟨rfl,hvk,_⟩
     · exact ⟨by omega,hvc (by omega) rfl⟩
     · omega
    have hk2:v.length < K + 1 - y->K + 1 - y=K + 1:=fun heq=>by
     rcases hyk with rfl | ⟨rfl,hvk,_⟩ <;> omega
    obtain ⟨z1,r1,hf1,hst1,hmem1⟩:=D0 Xctx hs hmin (by omega) rfl hmap hxok hSe hk1 hk2 hbi1 hlG1.toZ0 hcod ha1 hb1 (Nat.zero_le _) hhb1 hnode
    refine ⟨z1,r1,hf1,hst1,fun w hw=>?_⟩
    rcases hmem1 w hw with ⟨e1,e2⟩ | h'
    · rw [e1,e2,hfr1]
    · exact hcod w h'
   by_cases hG1e:G.erase (G.min' hG)=∅
   · obtain ⟨p,hpM,hhb1,hph2⟩:=hM_ph2 _ hk1_mem ⟨hG,hg1⟩
     obtain ⟨z1,r1,htc2,hst1,hcod1⟩:=step1 p hpM hhb1
     obtain ⟨xs1,y1,v1',v2',hlen1,hmap1,hxok1,hyk1,hvc1,_,hnp1⟩:=A7 Xctx htc2 hst1 (by omega) hmin1
     exact n5 Xctx hst1 hcod1 hlen1 hmap1 hxok1 (by omega) (by omega) (hlG1.toR hG1e) hmW1 hyk1 hvc1 (hnp1 hph2)
   · have hG1:(G.erase (G.min' hG)).Nonempty:=Finset.nonempty_iff_ne_empty.2 hG1e
     obtain ⟨k1,d2,a2,b2,S2,rfl,ha2,hb2,hg2,hbi2,hlG2⟩:=y6 hRle15 hRinj hlG1 hmW1 hG1
     have hg1_lt_g2:gkey (R a1) (R b1) d1 < gkey (R a2) (R b2) d2:=by
      have hmem:=Finset.min'_mem _ hG1
      rw [Finset.mem_erase] at hmem
      have hle:=Finset.min'_le G _ hmem.2
      omega
     have hne2:R a2≠R b2:=fun e=>hbi2.1 (hRinj a2 b2 ha2 e)
     have hk2_mem:gkey (R a2) (R b2) d2∈allKeys :=
      n7 (by omega) (hRle a2) (by omega) (hRle b2) hne2
     obtain ⟨K',rfl⟩:∃ j,K=j + 1:=⟨K - 1,by omega⟩
     have hfr2:R (op d2 a2 b2)=0:=by
      by_contra hne
      refine hmW1 k1 (by omega) (hlG2.toZ0.sol.mono le_rfl fun x hx=>?_)
      have hx':=hbi2.sub.2.2 hx;simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx';exacts [Or.inl (Or.inl hne),Or.inl (Or.inr hx')]
     have hmW2:=B5 hbi2 hmW1
     have hmin2:Min Z0 mz tm k1 S2:=⟨hlG2.toZ0,fun q hq hs'=>hmW2 q hq (hs'.mono le_rfl (z6 Set.subset_union_right))⟩
     have hlb2:∀ g∈(G.erase (G.min' hG)).erase ((G.erase (G.min' hG)).min' hG1),gkey (R a2) (R b2) d2 + 1 ≤ g:=by
      intro g hg;rw [Finset.mem_erase] at hg;have hle:=Finset.min'_le _ g hg.2;omega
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
      obtain ⟨xs1,y1,v1',v2',_,hmap1,hxok1,hyk1,hvc1,hnode2,_⟩:=A7 Xctx htc2 hst1 (by omega) hmin1
      have hSe2:=NK.sizeB hst1.rep.card hmin1 (by omega) hbi2 hlG2.toZ0 hyk1
      have hk1':r1.length=K' + 1 - y1->r1.length=K' + 1/\∀ u∈S1,b8 v1' v2' u=false->b6 tm fm S1 u:=fun heq=>by
       rcases hyk1 with rfl | ⟨rfl,hvk,_⟩
       · exact ⟨by omega,hvc1 (by omega) rfl⟩
       · omega
      have hk2':r1.length < K' + 1 - y1->K' + 1 - y1=K' + 1:=fun heq=>by
       rcases hyk1 with rfl | ⟨rfl,hvk,_⟩ <;> omega
      obtain ⟨z2,r2,hf2,hst2,hmem2⟩:=D0 Xctx hst1 hmin1 (by omega) rfl hmap1 hxok1 hSe2 hk1' hk2' hbi2 hlG2.toZ0 hcod1 ha2 hb2 (by omega) hhb2 hnode2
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
        obtain ⟨xs2,y2,v1'',v2'',hlen2,hmap2,hxok2,hyk2,hvc2,_,hnp2⟩:=A6 Xctx hf2 hst2 (by omega) hmin2
        exact n5 Xctx hst2 hcod2 hlen2 hmap2 hxok2 (by omega) (by omega) (hlG2.toR hG2e) hmW2 hyk2 hvc2 (hnp2 hph3)
     · have hG2:G2.Nonempty:=Finset.nonempty_iff_ne_empty.2 hG2e
       obtain ⟨k2,d3,a3,b3,S3,rfl,ha3,hb3,hg3,hbi3,hlG3⟩:=y6 hRle15 hRinj hlG2 hmW2 hG2
       have hg2_lt_g3:gkey (R a2) (R b2) d2 < gkey (R a3) (R b3) d3:=by
        have hmem:=Finset.min'_mem _ hG2
        rw [Finset.mem_erase] at hmem
        have hle:=Finset.min'_le _ _ hmem.2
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
        obtain ⟨xs2,y2,v1'',v2'',_,hmap2,hxok2,hyk2,hvc2,hnode3,_⟩:=A6 Xctx hf2 hst2 (by omega) hmin2
        obtain ⟨K'',rfl⟩:∃ j,K'=j + 1:=⟨K' - 1,by omega⟩
        have hSe3:=NK.sizeB hst2.rep.card hmin2 (by omega) hbi3 hlG3.toZ0 hyk2
        have hk1'':r2.length=K'' + 1 - y2->r2.length=K'' + 1/\∀ u∈S2,b8 v1'' v2'' u=false->b6 tm fm S2 u:=fun heq=>by
         rcases hyk2 with rfl | ⟨rfl,hvk,_⟩
         · exact ⟨by omega,hvc2 (by omega) rfl⟩
         · omega
        have hk2'':r2.length < K'' + 1 - y2->K'' + 1 - y2=K'' + 1:=fun heq=>by
         rcases hyk2 with rfl | ⟨rfl,hvk,_⟩ <;> omega
        obtain ⟨z3,r3,hf3,hst3,hmem3⟩:=D0 Xctx hst2 hmin2 (by omega) rfl hmap2 hxok2 hSe3 hk1'' hk2'' hbi3 hlG3.toZ0 hcod2 ha3 hb3 (by omega) hhb3 hnode3
        have hfr3:R (op d3 a3 b3)=0:=by
         by_contra hne
         refine hmW2 k2 (by omega) (hlG3.toZ0.sol.mono le_rfl fun x hx=>?_)
         have hx':=hbi3.sub.2.2 hx;simp only [Finset.mem_insert] at hx'
         rcases hx' with rfl | hx';exacts [Or.inl (Or.inl hne),Or.inl (Or.inr hx')]
        have hcod3:∀ w∈r3,w.r=R w.tt:=fun w hw=>by
         rcases hmem3 w hw with ⟨e1,e2⟩ | h'
         · rw [e1,e2,hfr3]
         · exact hcod2 w h'
        have hlb3:∀ g∈G2.erase (G2.min' hG2),gkey (R a3) (R b3) d3 + 1 ≤ g:=by
         intro g hg;rw [Finset.mem_erase] at hg;have hle:=Finset.min'_le _ g hg.2;omega
        exact y4 Xctx hRle15 hRinj (K'' + 3) K'' (gkey (R a3) (R b3) d3 + 1) z3 r3 S3 hf3 hst3 hcod3 k2 (by omega) (by omega) (hlG3.toLiveL hlb3) (B5 hbi3 hmW2)
lemma i9 (x k:ℕ):hb x k=x.testBit k:=by
 unfold hb
 change ((x>>>k)&&&1 == 1)=x.testBit k
 rw [Nat.and_one_is_mod,Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]
 cases h:(x / 2 ^ k) % 2 with
 | zero=>rfl
 | succ m =>
  have hlt:(x / 2 ^ k) % 2 < 2:=Nat.mod_lt _ (by omega)
  have hm:m=0:=by omega
  subst hm;rfl
lemma B6 {k1 k2:ℕ}:∀ {M:List Shard},hb (n4 k1 M) k2=true->∃ p∈M,hb p.h1 k1=true/\hb p.h2 k2=true/\Nat.beq p.h3 FF=true/\Nat.beq p.ph3 1=true:=by
 intro M
 induction M with
 | nil=>intro h;rw [n4,i9,Nat.zero_testBit] at h;simp at h
 | cons p ps ih =>
  intro h
  change hb (@Bool.rec (fun _=>ℕ) (n4 k1 ps)
   (@Bool.rec (fun _=>ℕ) (n4 k1 ps) (Nat.lor p.h2 (n4 k1 ps)) (Bool.and (Nat.beq p.h3 FF) (Nat.beq p.ph3 1)))
   (hb p.h1 k1)) k2=true at h
  cases h1:hb p.h1 k1 with
  | false=>rw [h1] at h;obtain ⟨q,hq,hr⟩:=ih h;exact ⟨q,by simp [hq],hr⟩
  | true =>
   rw [h1] at h
   cases h3:Bool.and (Nat.beq p.h3 FF) (Nat.beq p.ph3 1) with
   | false=>rw [h3] at h;obtain ⟨q,hq,hr⟩:=ih h;exact ⟨q,by simp [hq],hr⟩
   | true =>
    rw [h3] at h;simp only [Bool.and_eq_true] at h3
    rw [i9] at h;change (p.h2|||n4 k1 ps).testBit k2=true at h
    rw [Nat.testBit_or,Bool.or_eq_true,← i9,← i9] at h
    rcases h with hp2 | hps
    · exact ⟨p,by simp,h1,hp2,h3.1,h3.2⟩
    · obtain ⟨q,hq,hr⟩:=ih hps;exact ⟨q,by simp [hq],hr⟩
lemma X0 {k1 k2 k3:ℕ}:∀ {M:List Shard},hb (F9 k1 k2 M) k3=true->∃ p∈M,hb p.h1 k1=true/\hb p.h2 k2=true/\hb p.h3 k3=true:=by
 intro M
 induction M with
 | nil=>intro h;rw [F9,i9,Nat.zero_testBit] at h;simp at h
 | cons p ps ih =>
  intro h
  change hb (@Bool.rec (fun _=>ℕ) (F9 k1 k2 ps)
   (@Bool.rec (fun _=>ℕ) (F9 k1 k2 ps) (Nat.lor p.h3 (F9 k1 k2 ps)) (hb p.h2 k2))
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
    rw [Nat.testBit_or,Bool.or_eq_true,← i9,← i9] at h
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
 have hT0:tm≠0:=by intro e;change T&&&mz=0 at e;rw [nl,e,Nat.beq_refl] at hchk0;simp at hchk0
 have hT1:tm≠mz:=by
  intro e;change T&&&mz=mz at e
  have hb0:Nat.beq (T&&&mz) 0=false:=I6 hT0
  rw [nl,hb0,Bool.cond_false,e,Nat.beq_refl] at hchk0;simp at hchk0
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
    have hxlt:x < 2 ^ a8:=lt_of_le_of_lt (by rw [← hx];exact Nat.and_le_right) hmz
    have hx':a9 σ w&&&mz=x:=by
     rw [← heqm,← r8 hlt hinv,he,o4 hlt hinv hxlt]
    exact ((x8 mz x).2 ⟨a9 σ w,hrawP_sym w hw,hx'⟩) h0
  · obtain ⟨w,hw,rfl⟩:=(x8 mz x).1 h0
    exact hσR_raw w ((C6 w).2 hw)
 have hsymKey_inv:∀ k∈allKeys,symKey π (symKey π k)=k:=by
  intro k hk
  unfold allKeys at hk
  rw [List.mem_flatMap] at hk;obtain ⟨i,hi,hk⟩:=hk
  rw [List.mem_flatMap] at hk;obtain ⟨j,hj,hk⟩:=hk
  rw [List.mem_range] at hi hj
  by_cases hij:i < j
  · rw [ite_eq_left hij] at hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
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
   hk0_min r hr (hs'.mono le_rfl (by rintro x (hx | hx);exact hS1sub hx;exact Or.inr hx))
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
  intro y hy;rw [Finset.mem_coe,Finset.mem_image] at hy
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
  have hle_gs1:gs1 ≤ symKey π g1:=Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem _ hG))
  have hg1_lt:g1 < 512:=hG0_lt g1 (Finset.min'_mem _ hG)
  have hgs1_lt:gs1 < 512:=hG0s_lt gs1 (Finset.min'_mem _ hGs)
  unfold y5 at hsc_sym
  rw [dite_eq_left hG,dite_eq_left hGs] at hsc_sym
  dsimp only at hsc_sym
  change g1 * 1024 + (if h2:(G0.erase g1).Nonempty then (G0.erase g1).min' h2 else 1023) ≤
   gs1 * 1024 + (if h2:((G0.image (symKey π)).erase gs1).Nonempty then ((G0.image (symKey π)).erase gs1).min' h2 else 1023) at hsc_sym
  have h2_le:(if h2:(G0.erase g1).Nonempty then (G0.erase g1).min' h2 else 1023) < 1024:=by
   split_ifs with h2
   · have:=hG0_lt _ (Finset.mem_of_mem_erase (Finset.min'_mem _ h2));omega
   · omega
  have h2s_le:(if h2:((G0.image (symKey π)).erase gs1).Nonempty then ((G0.image (symKey π)).erase gs1).min' h2 else 1023) < 1024:=by
   split_ifs with h2
   · have:=hG0s_lt _ (Finset.mem_of_mem_erase (Finset.min'_mem _ h2));omega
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
  have hgs1_le:gs1 ≤ g1:=by rw [← hfp];exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem _ hG))
  have h2_lt:g2 < 512:=hG0_lt _ (Finset.mem_of_mem_erase (Finset.min'_mem _ hG2))
  have h2s_le:(if h2:((G0.image (symKey π)).erase gs1).Nonempty then ((G0.image (symKey π)).erase gs1).min' h2 else 1023) < 1024:=by
   split_ifs with h2
   · have:=hG0s_lt _ (Finset.mem_of_mem_erase (Finset.min'_mem _ h2));omega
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
   have hm:=Finset.min'_mem _ hG2;rw [Finset.mem_erase] at hm;exact ⟨hm.2,hm.1⟩
  have hsg2_ne:symKey π g2≠gs1:=by
   rw [hgs1_eq];intro eq
   have:=congrArg (symKey π) eq
   rw [hsymKey_inv g2 hg2_all,hfp] at this
   exact hg2_mem.2 this
  have hsg2_mem:symKey π g2∈(G0.image (symKey π)).erase gs1 :=
   Finset.mem_erase.2 ⟨hsg2_ne,Finset.mem_image_of_mem _ hg2_mem.1⟩
  have hGs2:((G0.image (symKey π)).erase gs1).Nonempty:=⟨symKey π g2,hsg2_mem⟩
  rw [dite_eq_left hGs2] at hsc_sym
  have hle_gs2:=Finset.min'_le _ _ hsg2_mem
  omega
 simp only [mFullSym,d9,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true] at hM
 have hM_ph2:∀ k1∈allKeys,(∃ hG:G0.Nonempty,k1=G0.min' hG)->∃ p∈M,hb p.h1 k1=true/\Nat.beq p.ph2 1=true:=by
  rintro k1 hk1 ⟨hG,rfl⟩
  have hle:=hmin1_sym hG
  rcases hM _ hk1 with (hblt | ⟨p,hpM,⟨⟨⟨h1,_⟩,h2⟩,_⟩,_⟩) | ⟨⟨p,hpM,h1,h2⟩,_⟩
  · have:=Nat.le_of_ble_eq_true hblt;omega
  · exact ⟨p,hpM,h1,h2⟩
  · exact ⟨p,hpM,h1,h2⟩
 have hM_k2_ph3:∀ k1∈allKeys,∀ k2∈allKeys,k1 < k2 ->
  (∃ hG:G0.Nonempty,k1=G0.min' hG/\∃ hG2:(G0.erase k1).Nonempty,k2=(G0.erase k1).min' hG2) ->
  ∃ p∈M,hb p.h1 k1=true/\hb p.h2 k2=true/\Nat.beq p.ph3 1=true:=by
  rintro k1 hk1 k2 hk2 hlt12 ⟨hG,rfl,hG2,rfl⟩
  have hle1:=hmin1_sym hG
  rcases hM _ hk1 with (hblt | ⟨p,hpM,⟨⟨⟨h1,h2⟩,_⟩,_⟩,h4⟩) | ⟨_,h2⟩
  · have:=Nat.le_of_ble_eq_true hblt;omega
  · exact ⟨p,hpM,h1,by rw [Nat.eq_of_beq_eq_true h2];exact za5 _ hk2,h4⟩
  · rcases h2 _ hk2 with ((hble | ⟨hfpb,hblt2⟩) | hu2) | ⟨⟨p,hpM,⟨h1,h2'⟩,h4⟩,_⟩
    · have:=Nat.le_of_ble_eq_true hble;omega
    · have hfp:=Nat.eq_of_beq_eq_true hfpb
      have hlt2:=Nat.le_of_ble_eq_true hblt2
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
  · have:=Nat.le_of_ble_eq_true hblt;omega
  · exact ⟨p,hpM,h1,by rw [Nat.eq_of_beq_eq_true h2];exact za5 _ hk2,Or.inl ⟨h3,h4⟩⟩
  · rcases h2 _ hk2 with ((hble | ⟨hfpb,hblt2⟩) | hu2) | ⟨_,h3⟩
    · have:=Nat.le_of_ble_eq_true hble;omega
    · have hfp:=Nat.eq_of_beq_eq_true hfpb
      have hlt2:=Nat.le_of_ble_eq_true hblt2
      have hle2:=hmin2_sym hG hG2 hfp hk2
      omega
    · obtain ⟨p,hpM,h1,h2',h3,h4⟩:=B6 hu2
      exact ⟨p,hpM,h1,h2',Or.inl ⟨h3,h4⟩⟩
    · rcases h3 _ hk3 with hble3 | hu3
      · have:=Nat.le_of_ble_eq_true hble3;omega
      · obtain ⟨p,hpM,h1,h2',h3'⟩:=X0 hu3
        exact ⟨p,hpM,h1,h2',Or.inr h3'⟩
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
  · intro j hj;rw [List.length_map] at hj
    have hget:P.getD j 0=(Q[j]).1:=by rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
    rw [hget];have hmem:Q[j]∈Q:=List.getElem_mem hj
    have hsub:=(hQsub _ hmem).1;have himp:=hQimp _ hmem
    have hTeq:tm&&&(Q[j]).1=T&&&(Q[j]).1:=by change (T&&&mz)&&&(Q[j]).1=_;rw [Nat.and_assoc,Nat.and_comm mz,hsub]
    rw [hTeq];exact ⟨hsub,himp.1,himp.2.1⟩
  · change pL (Q.map fun _=>8)=_
    rw [W1,List.length_map,List.length_map]
    refine p7 fun j hj=>?_
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 obtain ⟨hv_srt,hv_mem,hv_cov⟩:=X7 mode dom P mz rawP
 have hv_nd:(v.map W.tt).Nodup:=by
  change (v.map W.tt).Pairwise (·≠·);rw [List.pairwise_map];exact hv_srt.imp fun h=>ne_of_gt h
 let r:=v.filter (fun w=>decide (w.tt∈S0))
 have hr_sub:r.Sublist v:=List.filter_sublist
 have hr_rep:Rep r S0:=by
  refine ⟨hv_nd.sublist (hr_sub.map _),Finset.ext fun x=>?_⟩
  simp only [r,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨w,⟨_,hS⟩,rfl⟩;exact hS
  · intro hx;obtain ⟨w0,hw0,rfl⟩:=hS0_WZ hx
    have h0:w0&&&mz≠0:=fun e=>hprop.1 (e▸hx)
    have h1:w0&&&mz≠mz:=fun e=>hprop.2 (e▸hx)
    obtain ⟨w,hwv,htt⟩:=hv_cov w0 hw0 h0 h1
    exact ⟨w,⟨hwv,htt.symm▸hx⟩,htt⟩
 let b:ℕ->ℕ:=fun j=>K - (Q.getD j (0,0)).2
 have hb31:∀ j < P.length,b j ≤ 7:=fun j hj=>by
  rw [List.length_map] at hj
  have hgetQ:(Q.getD j (0,0)).2=(Q[j]).2:=by rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];rfl
  simp only [b,hgetQ];exact (hQsub _ (List.getElem_mem hj)).2
 have hcl:Cl P tm K b S0:=by
  intro j hj q hq hsol'
  rw [List.length_map] at hj
  have hgetP:P.getD j 0=(Q[j]).1:=by rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
  have hgetQ:(Q.getD j (0,0)).2=(Q[j]).2:=by rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];rfl
  rw [hgetP] at hsol';simp only [b,hgetQ] at hq
  have hmem:Q[j]∈Q:=List.getElem_mem hj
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
  rw [W1,List.length_map,List.length_map];refine p7 fun j hj=>?_
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
  simp only [b,cnt,List.map_nil,List.sum_nil,Nat.sub_zero]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];rfl
 have hS0_sub_V:S0 ⊆ (v.map W.tt).toFinset:=fun x hx=>by
  obtain ⟨w,hwr,rfl⟩:=hr_rep.mem.1 hx
  exact List.mem_toFinset.2 (List.mem_map_of_mem (hr_sub.subset hwr))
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
  change @Bool.rec (fun _=>Bool)
   (@Bool.rec (fun _=>Bool)
    (@Bool.rec (fun _=>Bool)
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
   have:xsV.map (fun e=>e.w.tt)=v.map W.tt:=by rw [← hmapV,List.map_map];rfl
   rw [this];exact hv_nd
  have hessV:∀ e∈xsV,e.x≠0->e.w∈r:=fun e he hex=>by
   have hex_bit:∃ t,e.x.testBit t=true:=by
    by_contra hall;push Not at hall
    exact hex (Nat.eq_of_testBit_eq fun t=>by rw [Nat.zero_testBit];cases h:e.x.testBit t;rfl;exact absurd h (hall t))
   obtain ⟨t,ht⟩:=hex_bit
   obtain ⟨i,htf,huq⟩:=((hxokV e he).1 t).1 ht
   obtain ⟨u,huS,hsep⟩:=hl0.cov htf.1 (b7 hXctx.htm (hXctx.hfm▸htf.2))
   have hue:u=e.w.tt:=by by_contra hne;exact huq.2 u (hS0_sub_V huS) hne hsep
   obtain ⟨w,hwr,hwt⟩:=hr_rep.mem.1 (hue▸huS)
   have hev:e.w∈v:=hmapV▸List.mem_map_of_mem he
   have hwv:w∈v:=hr_sub.subset hwr
   have hwe:w=e.w:=k9 hv_nd w hwv e.w hev hwt
   exact hwe▸hwr
  have hsz:=Min.size ⟨hl0,hS0_min⟩
  have hres:=E4 hXctx.hg xsV 0 b [] _ (fun e he=>hv_wok e.w (hmapV▸List.mem_map_of_mem he)) hb31 hc r
   (hmapV.symm▸hr_sub) hessV hxsV_nd (by omega) (by omega) (fun j hj=>by simpa [cnt] using hr_cnt j hj)
  simpa [cnt] using hres
 exact I8 hXctx (E7 mz) (by decide) (V8 mz) hM_ne hM_ph2 hM_k2_ph3 hM_k3 htop hr_st hr_cod hallR hk0_le hlG0 hmW
lemma Z4:∀ w∈rawP,w < 2 ^ a8:=by decide
lemma v7 {x:ℕ} (hx:x < 2 ^ a8):a9 id x=x:=by
 apply Nat.eq_of_testBit_eq;intro k
 rw [e3 (σ:=id) (fun _ h=>h) (fun _ _=>rfl)]
 by_cases hk:k < a8
 · rw [ite_eq_left hk];rfl
 · rw [ite_eq_right hk]
   exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))).symm
theorem imp_of_chk {Q:List (ℕ×ℕ)} {mz K:ℕ} {M:List Shard} (hmz:mz < 2 ^ a8) (hK31:K ≤ 31) (hQsub:∀ e∈Q,e.1&&&mz=e.1/\K - e.2 ≤ 7) (hQimp:∀ e∈Q,Imp e.1 e.2) (hM:mFull M=true) (hchk:∀ p∈M,chk Q mz K p.h1 p.h2 p.ph2 p.h3 p.ph3=false):Imp mz (K + 1):=by
 have hMne:M≠[]:=by rintro rfl;exact absurd hM (by decide)
 exact imp_of_chk_sym (σ:=id) (π:=id) (fun i=>i.isLt) (fun _=>rfl) hmz hK31
  (v7 hmz) (v7 (lt_of_le_of_lt Nat.and_le_right hmz))
  (fun w hw=>by rw [v7 (Z4 w hw)];exact hw)
  rfl (fun _=>rfl) (fun i=>Nat.le_of_lt_succ i.isLt)
  (fun w _=>by rw [v7 (lt_of_le_of_lt Nat.and_le_right hmz)];rfl)
  hQsub hQimp hMne hM hchk
end Soundness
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
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)];simp
 obtain ⟨op,args⟩:=g;obtain ⟨hop,cap⟩:=hg
 change op=.and\/op=.or at hop;change args.length ≤ 2 at cap
 rcases args with _ | ⟨i,_ | ⟨j,_ | ⟨u,tail⟩⟩⟩ <;> simp at cap
 all_goals rcases hop with rfl | rfl <;> simp only [A4,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,Nat.or_zero,Nat.zero_and,Nat.and_self]
 · rw [hget i,hget i]
 · exact hget i
 · apply Nat.eq_of_testBit_eq;intro k
   have hi:=congrArg (fun n=>n.testBit k) (hget i)
   have hj:=congrArg (fun n=>n.testBit k) (hget j)
   simp only [Nat.testBit_and] at hi hj ⊢;cases FULL.testBit k <;> simp_all
 · exact (r7 true (w.getD i 0) (w.getD j 0) FULL).trans (by rw [hget i,hget j];rfl)
lemma N2 (w:List ℕ) (g:Gate) (hg:Q1 g) (k:ℕ) (hk:k < a8):step (w.map (X5 k)) g=(w++[A4 w g]).map (X5 k):=by
 obtain ⟨op,args⟩:=g;obtain ⟨hop,cap⟩:=hg
 change op=.and\/op=.or at hop;change args.length ≤ 2 at cap
 rcases args with _ | ⟨i,_ | ⟨j,_ | ⟨u,tail⟩⟩⟩ <;> simp at cap
 all_goals rcases hop with rfl | rfl <;>
  simp only [step,List.map_cons,List.map_nil,K9,List.map_append] <;>
  simp only [A4,GateOp.eval,List.foldr_cons,List.foldr_nil,List.all_cons,List.all_nil,
   List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,Bool.and_true,
   Bool.or_false,X5,Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit,J8 k hk]
lemma za3 (gs:List Gate) (out:ℕ) (hg:∀ g∈gs,Q1 g) (hTsub:T&&&FULL=T) (w:List ℕ) (S:Set ℕ) (h0:0∈S) (hF:FULL∈S) (hw:∀ u∈w,u∈S/\u&&&FULL=u) (he:∀ k < a8,(gs.foldl step (w.map (X5 k))).getD out false=T.testBit k):Sol Z0 FULL T gs.length S:=by
 induction gs generalizing w S with
 | nil =>
  have hv:w.getD out 0=T:=by
   have hout_sub:w.getD out 0&&&FULL=w.getD out 0:=by
    by_cases h:out < w.length
    · exact (hw _ (by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h])).2
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)];simp
   apply Nat.eq_of_testBit_eq;intro k
   by_cases hk:k < a8
   · simpa only [List.foldl_nil,K9,X5] using he k hk
   · have h1:(w.getD out 0).testBit k=false:=by
      rw [← hout_sub,Nat.testBit_and,B7 k (by omega),Bool.and_false]
     have h2:T.testBit k=false:=by
      rw [← hTsub,Nat.testBit_and,B7 k (by omega),Bool.and_false]
     rw [h1,h2]
  refine .done ?_
  rw [← hv]
  by_cases h:out < w.length
  · exact (hw _ (by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h])).1
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)];exact h0
 | cons g gs ih =>
  let z:=A4 w g
  have hgl:=hg g (by simp)
  have hget:∀ i,w.getD i 0∈S/\w.getD i 0&&&FULL=w.getD i 0:=fun i=>by
   by_cases h:i < w.length
   · exact hw _ (by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h])
   · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)];exact ⟨h0,by simp⟩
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
    · exact (cont subset_rfl hF).mono (Nat.le_succ _) subset_rfl
    · exact (cont subset_rfl h0).mono (Nat.le_succ _) subset_rfl
  · rcases hop with rfl | rfl
    · have hz_eq:z=w.getD i 0:=by
       change w.getD i 0&&&FULL=w.getD i 0;exact (hget i).2
      exact (cont subset_rfl (hz_eq▸(hget i).1)).mono (Nat.le_succ _) subset_rfl
    · have hz_eq:z=w.getD i 0:=by
       change w.getD i 0|||0=w.getD i 0;simp
      exact (cont subset_rfl (hz_eq▸(hget i).1)).mono (Nat.le_succ _) subset_rfl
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
  have hv:k % NC < NC:=Nat.mod_lt k (by decide)
  have hidx:NC * (k / NC) + k % NC=k:=by unfold NC at *;omega
  have h:=hrep ⟨k / NC,hu⟩ ⟨k % NC,hv⟩
  rw [← H8 ⟨k / NC,hu⟩ ⟨k % NC,hv⟩] at h
  dsimp only at h
  rw [hidx] at h
  exact h
 have hw:∀ u∈rawP,u∈C FULL (WZ FULL)/\u&&&FULL=u:=fun u hu =>
  ⟨Or.inl ⟨u,hu,L0 u hu⟩,L0 u hu⟩
 have hsol:=za3 Cir.gates Cir.output hg za7 rawP (C FULL (WZ FULL)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hw he
 have himp:=hi.2.2 Cir.gates.length (by change Cir.gates.length ≤ s at hsize;omega)
 rw [za7] at himp
 exact himp hsol
end Bridge
def n3:List Shard:=[⟨FF,FF,1,FF,1⟩]
theorem m1:mFull n3=true:=by decide +kernel
def plq_0:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_0_0:chk plq_0 0xac0aeb 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_0:Imp 0xac0aeb 8:=
 imp_of_chk (Q:=plq_0) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_0_0)
def plq_1:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_1_0:chk plq_1 0xb40b6d 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_1:Imp 0xb40b6d 8:=
 imp_of_chk (Q:=plq_1) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_1_0)
def plq_2:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_2_0:chk plq_2 0xb80bae 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_2:Imp 0xb80bae 8:=
 imp_of_chk (Q:=plq_2) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_2_0)
def plq_3:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_3_0:chk plq_3 0xd34034d 6 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_3:Imp 0xd34034d 7:=
 imp_of_chk (Q:=plq_3) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_3_0)
def plq_4:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_4_0:chk plq_4 0xf3c03c0 6 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_4:Imp 0xf3c03c0 7:=
 imp_of_chk (Q:=plq_4) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_4_0)
def plq_5:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_5_0:chk plq_5 0x25940965 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_5:Imp 0x25940965 8:=
 imp_of_chk (Q:=plq_5) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_5_0)
def plq_6:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_6_0:chk plq_6 0x279c09c0 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_6:Imp 0x279c09c0 8:=
 imp_of_chk (Q:=plq_6) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_6_0)
def plq_7:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_7_0:chk plq_7 0x29a40a69 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_7:Imp 0x29a40a69 8:=
 imp_of_chk (Q:=plq_7) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_7_0)
def plq_8:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_8_0:chk plq_8 0x2cb00b2c 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_8:Imp 0x2cb00b2c 8:=
 imp_of_chk (Q:=plq_8) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_8_0)
def plq_9:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_9_0:chk plq_9 0x2d000b6d 6 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_9:Imp 0x2d000b6d 7:=
 imp_of_chk (Q:=plq_9) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_9_0)
def plq_10:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_10_0:chk plq_10 0x2db40b40 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_10:Imp 0x2db40b40 8:=
 imp_of_chk (Q:=plq_10) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_10_0)
def plq_11:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_11_0:chk plq_11 0x2e000bae 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_11:Imp 0x2e000bae 8:=
 imp_of_chk (Q:=plq_11) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_11_0)
def plq_12:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_12_0:chk plq_12 0x2eb80b80 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_12:Imp 0x2eb80b80 8:=
 imp_of_chk (Q:=plq_12) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_12_0)
def plq_13:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_13_0:chk plq_13 0x1c01c01c7 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_13:Imp 0x1c01c01c7 8:=
 imp_of_chk (Q:=plq_13) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_13_0)
def plq_14:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_14_0:chk plq_14 0x1c70001c7 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_14:Imp 0x1c70001c7 8:=
 imp_of_chk (Q:=plq_14) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_14_0)
def plq_15:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_15_0:chk plq_15 0x1c71c0007 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_15:Imp 0x1c71c0007 8:=
 imp_of_chk (Q:=plq_15) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_15_0)
def plq_16:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_16_0:chk plq_16 0x1c71c01c0 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_16:Imp 0x1c71c01c0 8:=
 imp_of_chk (Q:=plq_16) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_16_0)
def plq_17:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_17_0:chk plq_17 0x2c02c02cb 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_17:Imp 0x2c02c02cb 8:=
 imp_of_chk (Q:=plq_17) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_17_0)
def plq_18:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_18_0:chk plq_18 0x2cb0002cb 6 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_18:Imp 0x2cb0002cb 7:=
 imp_of_chk (Q:=plq_18) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_18_0)
def plq_19:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_19_0:chk plq_19 0x2cb2c000b 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_19:Imp 0x2cb2c000b 8:=
 imp_of_chk (Q:=plq_19) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_19_0)
def plq_20:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_20_0:chk plq_20 0x2cb2c02c0 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_20:Imp 0x2cb2c02c0 8:=
 imp_of_chk (Q:=plq_20) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_20_0)
def plq_21:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_21_0:chk plq_21 0x34034034d 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_21:Imp 0x34034034d 8:=
 imp_of_chk (Q:=plq_21) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_21_0)
def plq_22:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_22_0:chk plq_22 0x34d00034d 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_22:Imp 0x34d00034d 8:=
 imp_of_chk (Q:=plq_22) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_22_0)
def plq_23:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_23_0:chk plq_23 0x34d34000d 6 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_23:Imp 0x34d34000d 7:=
 imp_of_chk (Q:=plq_23) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_23_0)
def plq_24:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_24_0:chk plq_24 0x34d340340 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_24:Imp 0x34d340340 8:=
 imp_of_chk (Q:=plq_24) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_24_0)
def plq_25:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_25_0:chk plq_25 0x38038038e 6 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_25:Imp 0x38038038e 7:=
 imp_of_chk (Q:=plq_25) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_25_0)
def plq_26:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_26_0:chk plq_26 0x38e00038e 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_26:Imp 0x38e00038e 8:=
 imp_of_chk (Q:=plq_26) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_26_0)
def plq_27:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_27_0:chk plq_27 0x38e38000e 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_27:Imp 0x38e38000e 8:=
 imp_of_chk (Q:=plq_27) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_27_0)
def plq_28:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_28_0:chk plq_28 0x3c00003cf 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_28:Imp 0x3c00003cf 8:=
 imp_of_chk (Q:=plq_28) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_28_0)
def plq_29:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_29_0:chk plq_29 0x3c03c000f 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_29:Imp 0x3c03c000f 8:=
 imp_of_chk (Q:=plq_29) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_29_0)
def plq_30:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_30_0:chk plq_30 0x3c03c03c0 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_30:Imp 0x3c03c03c0 8:=
 imp_of_chk (Q:=plq_30) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_30_0)
def plq_31:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_31_0:chk plq_31 0x3cf00000f 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_31:Imp 0x3cf00000f 8:=
 imp_of_chk (Q:=plq_31) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_31_0)
def plq_32:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_32_0:chk plq_32 0x3cf0003c0 6 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_32:Imp 0x3cf0003c0 7:=
 imp_of_chk (Q:=plq_32) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_32_0)
def plq_33:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_33_0:chk plq_33 0x3cf3c0000 6 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_33:Imp 0x3cf3c0000 7:=
 imp_of_chk (Q:=plq_33) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_33_0)
def plq_34:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_34_0:chk plq_34 0x8c08c08e3 6 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_34:Imp 0x8c08c08e3 7:=
 imp_of_chk (Q:=plq_34) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_34_0)
def plq_35:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_35_0:chk plq_35 0x8e30008e3 6 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_35:Imp 0x8e30008e3 7:=
 imp_of_chk (Q:=plq_35) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_35_0)
def plq_36:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_36_0:chk plq_36 0x8e38c08c0 6 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_36:Imp 0x8e38c08c0 7:=
 imp_of_chk (Q:=plq_36) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_36_0)
def plq_37:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_37_0:chk plq_37 0x940940965 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_37:Imp 0x940940965 8:=
 imp_of_chk (Q:=plq_37) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_37_0)
def plq_38:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_38_0:chk plq_38 0x965000965 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_38:Imp 0x965000965 8:=
 imp_of_chk (Q:=plq_38) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_38_0)
def plq_39:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_39_0:chk plq_39 0x965940025 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_39:Imp 0x965940025 8:=
 imp_of_chk (Q:=plq_39) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_39_0)
def plq_40:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_40_0:chk plq_40 0x965940940 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_40:Imp 0x965940940 8:=
 imp_of_chk (Q:=plq_40) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_40_0)
def plq_41:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_41_0:chk plq_41 0x9809809a6 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_41:Imp 0x9809809a6 8:=
 imp_of_chk (Q:=plq_41) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_41_0)
def plq_42:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_42_0:chk plq_42 0x9a60009a6 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_42:Imp 0x9a60009a6 8:=
 imp_of_chk (Q:=plq_42) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_42_0)
def plq_43:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_43_0:chk plq_43 0x9a6980980 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_43:Imp 0x9a6980980 8:=
 imp_of_chk (Q:=plq_43) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_43_0)
def plq_44:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_44_0:chk plq_44 0x9c00009e7 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_44:Imp 0x9c00009e7 8:=
 imp_of_chk (Q:=plq_44) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_44_0)
def plq_45:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_45_0:chk plq_45 0x9c09c09c0 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_45:Imp 0x9c09c09c0 8:=
 imp_of_chk (Q:=plq_45) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_45_0)
def plq_46:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_46_0:chk plq_46 0x9e7000027 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_46:Imp 0x9e7000027 8:=
 imp_of_chk (Q:=plq_46) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_46_0)
def plq_47:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_47_0:chk plq_47 0x9e70009c0 6 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_47:Imp 0x9e70009c0 7:=
 imp_of_chk (Q:=plq_47) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_47_0)
def plq_48:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_48_0:chk plq_48 0x9e79c0000 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_48:Imp 0x9e79c0000 8:=
 imp_of_chk (Q:=plq_48) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_48_0)
def plq_49:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_49_0:chk plq_49 0xa40a40a69 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_49:Imp 0xa40a40a69 8:=
 imp_of_chk (Q:=plq_49) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_49_0)
def plq_50:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_50_0:chk plq_50 0xa69000a69 6 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_50:Imp 0xa69000a69 7:=
 imp_of_chk (Q:=plq_50) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_50_0)
def plq_51:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_51_0:chk plq_51 0xa69a40029 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_51:Imp 0xa69a40029 8:=
 imp_of_chk (Q:=plq_51) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_51_0)
def plq_52:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_52_0:chk plq_52 0xa69a40a40 6 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_52:Imp 0xa69a40a40 7:=
 imp_of_chk (Q:=plq_52) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_52_0)
def plq_53:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_53_0:chk plq_53 0xac0000aeb 6 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_53:Imp 0xac0000aeb 7:=
 imp_of_chk (Q:=plq_53) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_53_0)
def plq_54:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_54_0:chk plq_54 0xac0ac002b 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_54:Imp 0xac0ac002b 8:=
 imp_of_chk (Q:=plq_54) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_54_0)
def plq_55:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_55_0:chk plq_55 0xac0ac0ac0 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_55:Imp 0xac0ac0ac0 8:=
 imp_of_chk (Q:=plq_55) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_55_0)
def plq_56:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_56_0:chk plq_56 0xb00b00b2c 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_56:Imp 0xb00b00b2c 8:=
 imp_of_chk (Q:=plq_56) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_56_0)
def plq_57:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_57_0:chk plq_57 0xb2c000b2c 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_57:Imp 0xb2c000b2c 8:=
 imp_of_chk (Q:=plq_57) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_57_0)
def plq_58:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_58_0:chk plq_58 0xb2cb0002c 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_58:Imp 0xb2cb0002c 8:=
 imp_of_chk (Q:=plq_58) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_58_0)
def plq_59:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_59_0:chk plq_59 0xb2cb00b00 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_59:Imp 0xb2cb00b00 8:=
 imp_of_chk (Q:=plq_59) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_59_0)
def plq_60:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_60_0:chk plq_60 0xb40000b6d 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_60:Imp 0xb40000b6d 8:=
 imp_of_chk (Q:=plq_60) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_60_0)
def plq_61:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_61_0:chk plq_61 0xb40b4002d 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_61:Imp 0xb40b4002d 8:=
 imp_of_chk (Q:=plq_61) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_61_0)
def plq_62:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_62_0:chk plq_62 0xb40b40b40 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_62:Imp 0xb40b40b40 8:=
 imp_of_chk (Q:=plq_62) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_62_0)
def plq_63:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_63_0:chk plq_63 0xb6d00002d 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_63:Imp 0xb6d00002d 8:=
 imp_of_chk (Q:=plq_63) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_63_0)
def plq_64:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_64_0:chk plq_64 0xb6db40000 6 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_64:Imp 0xb6db40000 7:=
 imp_of_chk (Q:=plq_64) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_64_0)
def plq_65:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_65_0:chk plq_65 0xb80000bae 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_65:Imp 0xb80000bae 8:=
 imp_of_chk (Q:=plq_65) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_65_0)
def plq_66:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_66_0:chk plq_66 0xb80b8002e 6 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_66:Imp 0xb80b8002e 7:=
 imp_of_chk (Q:=plq_66) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_66_0)
def plq_67:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_67_0:chk plq_67 0xb80b80b80 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_67:Imp 0xb80b80b80 8:=
 imp_of_chk (Q:=plq_67) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_67_0)
def plq_68:List (Nat×Nat):=[]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_68_0:chk plq_68 0xbae00002e 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_68:Imp 0xbae00002e 8:=
 imp_of_chk (Q:=plq_68) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;cases he) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_68_0)
def plq_69:List (Nat×Nat):=[(0x279c09c0,8)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_69_0:chk plq_69 0x2fbc0bc0 8 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_69:Imp 0x2fbc0bc0 9:=
 imp_of_chk (Q:=plq_69) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;simp only [plq_69,List.mem_cons,List.not_mem_nil,or_false] at he;rcases he with rfl;exact plp_6) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_69_0)
def plq_70:List (Nat×Nat):=[(0x1c01c01c7,8)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_70_0:chk plq_70 0x1c71c01c7 8 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_70:Imp 0x1c71c01c7 9:=
 imp_of_chk (Q:=plq_70) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;simp only [plq_70,List.mem_cons,List.not_mem_nil,or_false] at he;rcases he with rfl;exact plp_13) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_70_0)
def plq_71:List (Nat×Nat):=[(0x2c02c02cb,8)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_71_0:chk plq_71 0x2cb2c02cb 8 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_71:Imp 0x2cb2c02cb 9:=
 imp_of_chk (Q:=plq_71) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;simp only [plq_71,List.mem_cons,List.not_mem_nil,or_false] at he;rcases he with rfl;exact plp_17) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_71_0)
def plq_72:List (Nat×Nat):=[(0x34034034d,8)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_72_0:chk plq_72 0x34d34034d 8 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_72:Imp 0x34d34034d 9:=
 imp_of_chk (Q:=plq_72) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;simp only [plq_72,List.mem_cons,List.not_mem_nil,or_false] at he;rcases he with rfl;exact plp_21) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_72_0)
def plq_73:List (Nat×Nat):=[(0x38e00038e,8)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_73_0:chk plq_73 0x38e38038e 8 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_73:Imp 0x38e38038e 9:=
 imp_of_chk (Q:=plq_73) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;simp only [plq_73,List.mem_cons,List.not_mem_nil,or_false] at he;rcases he with rfl;exact plp_26) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_73_0)
def plq_74:List (Nat×Nat):=[(0x3c03c03c0,8)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_74_0:chk plq_74 0xbc0bc0bc0 8 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_74:Imp 0xbc0bc0bc0 9:=
 imp_of_chk (Q:=plq_74) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;simp only [plq_74,List.mem_cons,List.not_mem_nil,or_false] at he;rcases he with rfl;exact plp_30) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_74_0)
def plq_75:List (Nat×Nat):=[(0x3cf0003c0,7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_75_0:chk plq_75 0xbef000bc0 7 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_75:Imp 0xbef000bc0 8:=
 imp_of_chk (Q:=plq_75) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;simp only [plq_75,List.mem_cons,List.not_mem_nil,or_false] at he;rcases he with rfl;exact plp_32) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_75_0)
def plq_76:List (Nat×Nat):=[(0xb40b6d,8),(0x25940965,8),(0x29a40a69,8),(0x2cb00b2c,8),(0x2db40b40,8),(0xd34034d,7),(0x2d000b6d,7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_76_0:chk plq_76 0x2db40b6d 9 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_76:Imp 0x2db40b6d 10:=
 imp_of_chk (Q:=plq_76) (M:=n3) (by decide) (by decide) (by decide)
  (by
    intro e he; simp only [plq_76, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plp_1
    · exact plp_5
    · exact plp_7
    · exact plp_8
    · exact plp_10
    · exact plp_3
    · exact plp_9
  ) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_76_0)
def plq_77:List (Nat×Nat):=[(0x1c01c01c7,8)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_77_0:chk plq_77 0x3c03c03cf 8 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_77:Imp 0x3c03c03cf 9:=
 imp_of_chk (Q:=plq_77) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;simp only [plq_77,List.mem_cons,List.not_mem_nil,or_false] at he;rcases he with rfl;exact plp_13) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_77_0)
def plq_78:List (Nat×Nat):=[(0x1c70001c7,8),(0x34d00034d,8),(0x38e00038e,8),(0x3c00003cf,8),(0x3cf00000f,8),(0x2cb0002cb,7),(0x3cf0003c0,7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_78_0:chk plq_78 0x3cf0003cf 9 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_78:Imp 0x3cf0003cf 10:=
 imp_of_chk (Q:=plq_78) (M:=n3) (by decide) (by decide) (by decide)
  (by
    intro e he; simp only [plq_78, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plp_14
    · exact plp_22
    · exact plp_26
    · exact plp_28
    · exact plp_31
    · exact plp_18
    · exact plp_32
  ) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_78_0)
def plq_79:List (Nat×Nat):=[(0x1c71c0007,8),(0x2cb2c000b,8),(0x38e38000e,8),(0x3c03c000f,8),(0x3cf00000f,8),(0x34d34000d,7),(0x3cf3c0000,7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_79_0:chk plq_79 0x3cf3c000f 9 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_79:Imp 0x3cf3c000f 10:=
 imp_of_chk (Q:=plq_79) (M:=n3) (by decide) (by decide) (by decide)
  (by
    intro e he; simp only [plq_79, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plp_15
    · exact plp_19
    · exact plp_27
    · exact plp_29
    · exact plp_31
    · exact plp_23
    · exact plp_33
  ) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_79_0)
def plq_80:List (Nat×Nat):=[(0x1c71c01c0,8),(0x2cb2c02c0,8),(0x34d340340,8),(0x3c03c03c0,8),(0xf3c03c0,7),(0x3cf0003c0,7),(0x3cf3c0000,7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_80_0:chk plq_80 0x3cf3c03c0 9 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_80:Imp 0x3cf3c03c0 10:=
 imp_of_chk (Q:=plq_80) (M:=n3) (by decide) (by decide) (by decide)
  (by
    intro e he; simp only [plq_80, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plp_16
    · exact plp_20
    · exact plp_24
    · exact plp_30
    · exact plp_4
    · exact plp_32
    · exact plp_33
  ) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_80_0)
def plq_81:List (Nat×Nat):=[(0x1c70001c7,8),(0x965000965,8),(0x9a60009a6,8),(0x9c00009e7,8),(0x9e7000027,8),(0x8e30008e3,7),(0x9e70009c0,7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_81_0:chk plq_81 0x9e70009e7 9 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_81:Imp 0x9e70009e7 10:=
 imp_of_chk (Q:=plq_81) (M:=n3) (by decide) (by decide) (by decide)
  (by
    intro e he; simp only [plq_81, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plp_14
    · exact plp_38
    · exact plp_42
    · exact plp_44
    · exact plp_46
    · exact plp_35
    · exact plp_47
  ) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_81_0)
def plq_82:List (Nat×Nat):=[(0x279c09c0,8),(0x1c71c01c0,8),(0x965940940,8),(0x9a6980980,8),(0x9c09c09c0,8),(0x9e79c0000,8),(0x8e38c08c0,7),(0x9e70009c0,7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_82_0:chk plq_82 0x9e79c09c0 9 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_82:Imp 0x9e79c09c0 10:=
 imp_of_chk (Q:=plq_82) (M:=n3) (by decide) (by decide) (by decide)
  (by
    intro e he; simp only [plq_82, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plp_6
    · exact plp_16
    · exact plp_40
    · exact plp_43
    · exact plp_45
    · exact plp_48
    · exact plp_36
    · exact plp_47
  ) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_82_0)
def plq_83:List (Nat×Nat):=[(0xac0aeb,8),(0x2c02c02cb,8),(0xa40a40a69,8),(0xac0ac002b,8),(0xac0ac0ac0,8),(0x8c08c08e3,7),(0xac0000aeb,7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_83_0:chk plq_83 0xac0ac0aeb 9 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_83:Imp 0xac0ac0aeb 10:=
 imp_of_chk (Q:=plq_83) (M:=n3) (by decide) (by decide) (by decide)
  (by
    intro e he; simp only [plq_83, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plp_0
    · exact plp_17
    · exact plp_49
    · exact plp_54
    · exact plp_55
    · exact plp_34
    · exact plp_53
  ) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_83_0)
def plq_84:List (Nat×Nat):=[(0x2cb2c02c0,8)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_84_0:chk plq_84 0xaebac0ac0 8 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_84:Imp 0xaebac0ac0 9:=
 imp_of_chk (Q:=plq_84) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;simp only [plq_84,List.mem_cons,List.not_mem_nil,or_false] at he;rcases he with rfl;exact plp_20) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_84_0)
def plq_85:List (Nat×Nat):=[(0xb40b6d,8),(0x34034034d,8),(0x940940965,8),(0xa40a40a69,8),(0xb00b00b2c,8),(0xb40000b6d,8),(0xb40b4002d,8),(0xb40b40b40,8)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_85_0:chk plq_85 0xb40b40b6d 10 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_85:Imp 0xb40b40b6d 11:=
 imp_of_chk (Q:=plq_85) (M:=n3) (by decide) (by decide) (by decide)
  (by
    intro e he; simp only [plq_85, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plp_1
    · exact plp_21
    · exact plp_37
    · exact plp_49
    · exact plp_56
    · exact plp_60
    · exact plp_61
    · exact plp_62
  ) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_85_0)
def plq_86:List (Nat×Nat):=[(0x34d00034d,8),(0x965000965,8),(0xb2c000b2c,8),(0xb40000b6d,8),(0xb6d00002d,8),(0x2d000b6d,7),(0xa69000a69,7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_86_0:chk plq_86 0xb6d000b6d 9 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_86:Imp 0xb6d000b6d 10:=
 imp_of_chk (Q:=plq_86) (M:=n3) (by decide) (by decide) (by decide)
  (by
    intro e he; simp only [plq_86, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plp_22
    · exact plp_38
    · exact plp_57
    · exact plp_60
    · exact plp_63
    · exact plp_9
    · exact plp_50
  ) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_86_0)
def plq_87:List (Nat×Nat):=[(0x965940025,8),(0xa69a40029,8),(0xb2cb0002c,8),(0xb40b4002d,8),(0xb6d00002d,8),(0x34d34000d,7),(0xb6db40000,7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_87_0:chk plq_87 0xb6db4002d 9 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_87:Imp 0xb6db4002d 10:=
 imp_of_chk (Q:=plq_87) (M:=n3) (by decide) (by decide) (by decide)
  (by
    intro e he; simp only [plq_87, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plp_39
    · exact plp_51
    · exact plp_58
    · exact plp_61
    · exact plp_63
    · exact plp_23
    · exact plp_64
  ) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_87_0)
def plq_88:List (Nat×Nat):=[(0x2db40b40,8),(0x34d340340,8),(0x965940940,8),(0xb2cb00b00,8),(0xb40b40b40,8),(0xa69a40a40,7),(0xb6db40000,7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_88_0:chk plq_88 0xb6db40b40 9 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_88:Imp 0xb6db40b40 10:=
 imp_of_chk (Q:=plq_88) (M:=n3) (by decide) (by decide) (by decide)
  (by
    intro e he; simp only [plq_88, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plp_10
    · exact plp_24
    · exact plp_40
    · exact plp_59
    · exact plp_62
    · exact plp_52
    · exact plp_64
  ) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_88_0)
def plq_89:List (Nat×Nat):=[(0xb80bae,8),(0x9809809a6,8),(0xb00b00b2c,8),(0xb80000bae,8),(0xb80b80b80,8),(0x38038038e,7),(0xb80b8002e,7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_89_0:chk plq_89 0xb80b80bae 9 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_89:Imp 0xb80b80bae 10:=
 imp_of_chk (Q:=plq_89) (M:=n3) (by decide) (by decide) (by decide)
  (by
    intro e he; simp only [plq_89, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plp_2
    · exact plp_41
    · exact plp_56
    · exact plp_65
    · exact plp_67
    · exact plp_25
    · exact plp_66
  ) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_89_0)
def plq_90:List (Nat×Nat):=[(0x2e000bae,8),(0x38e00038e,8),(0x9a60009a6,8),(0xb2c000b2c,8),(0xb80000bae,8),(0xbae00002e,8)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_90_0:chk plq_90 0xbae000bae 10 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_90:Imp 0xbae000bae 11:=
 imp_of_chk (Q:=plq_90) (M:=n3) (by decide) (by decide) (by decide)
  (by
    intro e he; simp only [plq_90, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact plp_11
    · exact plp_26
    · exact plp_42
    · exact plp_57
    · exact plp_65
    · exact plp_68
  ) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_90_0)
def plq_91:List (Nat×Nat):=[(0x2eb80b80,8),(0x9a6980980,8),(0xb2cb00b00,8),(0xb80b80b80,8)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_91_0:chk plq_91 0xbaeb80b80 9 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_91:Imp 0xbaeb80b80 10:=
 imp_of_chk (Q:=plq_91) (M:=n3) (by decide) (by decide) (by decide)
  (by
    intro e he; simp only [plq_91, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact plp_12
    · exact plp_43
    · exact plp_59
    · exact plp_67
  ) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_91_0)
def plq_92:List (Nat×Nat):=[(0x2db40b6d,10)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_92_0:chk plq_92 0x2fbc0bef 10 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_92:Imp 0x2fbc0bef 11:=
 imp_of_chk (Q:=plq_92) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;simp only [plq_92,List.mem_cons,List.not_mem_nil,or_false] at he;rcases he with rfl;exact plp_76) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_92_0)
def plq_93:List (Nat×Nat):=[(0x3cf0003cf,10),(0x3cf3c000f,10),(0x3cf3c03c0,10),(0x1c71c01c7,9),(0x2cb2c02cb,9),(0x34d34034d,9),(0x38e38038e,9),(0x3c03c03cf,9),(0x1c01c01c7,8),(0x1c70001c7,8),(0x1c71c0007,8),(0x1c71c01c0,8),(0x2c02c02cb,8),(0x2cb2c000b,8),(0x2cb2c02c0,8),(0x34034034d,8),(0x34d00034d,8),(0x34d340340,8),(0x38e00038e,8),(0x38e38000e,8),(0x3c00003cf,8),(0x3c03c000f,8),(0x3c03c03c0,8),(0x3cf00000f,8)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_93_0:chk plq_93 0x3cf3c03cf 11 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_93:Imp 0x3cf3c03cf 12:=
 imp_of_chk (Q:=plq_93) (M:=n3) (by decide) (by decide) (by decide)
  (by
    intro e he; simp only [plq_93, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plp_78
    · exact plp_79
    · exact plp_80
    · exact plp_70
    · exact plp_71
    · exact plp_72
    · exact plp_73
    · exact plp_77
    · exact plp_13
    · exact plp_14
    · exact plp_15
    · exact plp_16
    · exact plp_17
    · exact plp_19
    · exact plp_20
    · exact plp_21
    · exact plp_22
    · exact plp_24
    · exact plp_26
    · exact plp_27
    · exact plp_28
    · exact plp_29
    · exact plp_30
    · exact plp_31
  ) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_93_0)
def plq_94:List (Nat×Nat):=[(0x9e70009e7,10)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_94_0:chk plq_94 0x9e79c09e7 10 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_94:Imp 0x9e79c09e7 11:=
 imp_of_chk (Q:=plq_94) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;simp only [plq_94,List.mem_cons,List.not_mem_nil,or_false] at he;rcases he with rfl;exact plp_81) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_94_0)
def plq_95:List (Nat×Nat):=[(0xac0ac0aeb,10)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_95_0:chk plq_95 0xaebac0aeb 10 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_95:Imp 0xaebac0aeb 11:=
 imp_of_chk (Q:=plq_95) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;simp only [plq_95,List.mem_cons,List.not_mem_nil,or_false] at he;rcases he with rfl;exact plp_83) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_95_0)
def plq_96:List (Nat×Nat):=[(0xb40b40b6d,11)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_96_0:chk plq_96 0xb6db40b6d 11 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_96:Imp 0xb6db40b6d 12:=
 imp_of_chk (Q:=plq_96) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;simp only [plq_96,List.mem_cons,List.not_mem_nil,or_false] at he;rcases he with rfl;exact plp_85) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_96_0)
def plq_97:List (Nat×Nat):=[(0xbae000bae,11)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_97_0:chk plq_97 0xbaeb80bae 11 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_97:Imp 0xbaeb80bae 12:=
 imp_of_chk (Q:=plq_97) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;simp only [plq_97,List.mem_cons,List.not_mem_nil,or_false] at he;rcases he with rfl;exact plp_90) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_97_0)
def plq_98:List (Nat×Nat):=[(0xb40b40b6d,11)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_98_0:chk plq_98 0xbc0bc0bef 11 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_98:Imp 0xbc0bc0bef 12:=
 imp_of_chk (Q:=plq_98) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;simp only [plq_98,List.mem_cons,List.not_mem_nil,or_false] at he;rcases he with rfl;exact plp_85) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_98_0)
def plq_99:List (Nat×Nat):=[(0xbae000bae,11)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_99_0:chk plq_99 0xbef000bef 11 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_99:Imp 0xbef000bef 12:=
 imp_of_chk (Q:=plq_99) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;simp only [plq_99,List.mem_cons,List.not_mem_nil,or_false] at he;rcases he with rfl;exact plp_90) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_99_0)
def plq_100:List (Nat×Nat):=[(0x3cf3c000f,10)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_100_0:chk plq_100 0xbefbc002f 10 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_100:Imp 0xbefbc002f 11:=
 imp_of_chk (Q:=plq_100) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;simp only [plq_100,List.mem_cons,List.not_mem_nil,or_false] at he;rcases he with rfl;exact plp_79) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_100_0)
def plq_101:List (Nat×Nat):=[(0x3cf3c03c0,10),(0x9e79c09c0,10),(0xb6db40b40,10),(0xbaeb80b80,10),(0x2fbc0bc0,9),(0xbc0bc0bc0,9),(0xaebac0ac0,9),(0x279c09c0,8),(0x2db40b40,8),(0x2eb80b80,8),(0x1c71c01c0,8),(0x2cb2c02c0,8),(0x34d340340,8),(0x3c03c03c0,8),(0x965940940,8),(0x9a6980980,8),(0x9c09c09c0,8),(0x9e79c0000,8),(0xac0ac0ac0,8),(0xb2cb00b00,8),(0xb40b40b40,8),(0xb80b80b80,8),(0xbef000bc0,8),(0xf3c03c0,7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_101_0:chk plq_101 0xbefbc0bc0 11 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_101:Imp 0xbefbc0bc0 12:=
 imp_of_chk (Q:=plq_101) (M:=n3) (by decide) (by decide) (by decide)
  (by
    intro e he; simp only [plq_101, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plp_80
    · exact plp_82
    · exact plp_88
    · exact plp_91
    · exact plp_69
    · exact plp_74
    · exact plp_84
    · exact plp_6
    · exact plp_10
    · exact plp_12
    · exact plp_16
    · exact plp_20
    · exact plp_24
    · exact plp_30
    · exact plp_40
    · exact plp_43
    · exact plp_45
    · exact plp_48
    · exact plp_55
    · exact plp_59
    · exact plp_62
    · exact plp_67
    · exact plp_75
    · exact plp_4
  ) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_101_0)
def plq_102:List (Nat×Nat):=[(0x3cf3c03cf,12),(0xb6db40b6d,12),(0xbaeb80bae,12),(0xbc0bc0bef,12),(0xbef000bef,12),(0xbefbc0bc0,12),(0xb40b40b6d,11),(0xbae000bae,11),(0x2fbc0bef,11),(0x9e79c09e7,11),(0xaebac0aeb,11),(0xbefbc002f,11),(0x2db40b6d,10),(0x3cf0003cf,10),(0x3cf3c000f,10),(0x3cf3c03c0,10),(0x9e70009e7,10),(0x9e79c09c0,10),(0xac0ac0aeb,10),(0xb6d000b6d,10),(0xb6db4002d,10),(0xb6db40b40,10),(0xb80b80bae,10),(0xbaeb80b80,10)]
def pls_102_0:Shard:=⟨0x2000000000000000000000020a0000000080000000000000000000000820000008000000000000,FF,1,FF,1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_102_0:chk plq_102 0xbefbc0bef 13 pls_102_0.h1 pls_102_0.h2 pls_102_0.ph2 pls_102_0.h3 pls_102_0.ph3=false:=by decide +kernel
def pls_102_1:Shard:=⟨0x300000003c0000003d0000003fc000003ff000001f5c00003ff700003fffc0003ffff0003f7dfc003f7fff000000000,FF,1,FF,1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_102_1:chk plq_102 0xbefbc0bef 13 pls_102_1.h1 pls_102_1.h2 pls_102_1.ph2 pls_102_1.h3 pls_102_1.ph3=false:=by decide +kernel
def plM_102:List Shard:=[pls_102_0,pls_102_1]
theorem plf_102:mFull plM_102=true:=by decide +kernel
theorem plp_102:Imp 0xbefbc0bef 14:=
 imp_of_chk (Q:=plq_102) (M:=plM_102) (by decide) (by decide) (by decide)
  (by
    intro e he; simp only [plq_102, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plp_93
    · exact plp_96
    · exact plp_97
    · exact plp_98
    · exact plp_99
    · exact plp_101
    · exact plp_85
    · exact plp_90
    · exact plp_92
    · exact plp_94
    · exact plp_95
    · exact plp_100
    · exact plp_76
    · exact plp_78
    · exact plp_79
    · exact plp_80
    · exact plp_81
    · exact plp_82
    · exact plp_83
    · exact plp_86
    · exact plp_87
    · exact plp_88
    · exact plp_89
    · exact plp_91
  ) plf_102
  (by
    intro e he; simp only [plM_102, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact plc_102_0
    · exact plc_102_1
  )
def plq_103:List (Nat×Nat):=[(0xbefbc0bef,14)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_103_0:chk plq_103 0xbefbefbef 14 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_103:Imp 0xbefbefbef 15:=
 imp_of_chk (Q:=plq_103) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;simp only [plq_103,List.mem_cons,List.not_mem_nil,or_false] at he;rcases he with rfl;exact plp_102) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_103_0)
def plq_104:List (Nat×Nat):=[(0xbefbefbef,15)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem plc_104_0:chk plq_104 0xfffffffff 15 FF FF 1 FF 1=false:=by decide +kernel
theorem plp_104:Imp 0xfffffffff 16:=
 imp_of_chk (Q:=plq_104) (M:=n3) (by decide) (by decide) (by decide)
  (by intro e he;simp only [plq_104,List.mem_cons,List.not_mem_nil,or_false] at he;rcases he with rfl;exact plp_103) m1
  (by intro e he;simp only [n3,List.mem_cons,List.not_mem_nil,or_false] at he;subst he;exact plc_104_0)
theorem lower : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C →
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
    PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6019683242 (6 * i.val + j.val)) C →
    16 ≤ C.size := by
  intro C h1 _ h3
  by_contra hlt
  exact no_rep 15 plp_104 ⟨C, h1, by omega, h3⟩

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [23, 24]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 26]⟩], 27⟩

theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 16 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6019683242 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

end PEqualNP.Outside.V_meta_124229__k16_aux

theorem PEqualNP.Outside.V_meta_124229__k16 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6019683242 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6019683242 (6 * i.val + j.val)) C →
  16 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_124229__k16_aux.upper, PEqualNP.Outside.V_meta_124229__k16_aux.lower⟩
