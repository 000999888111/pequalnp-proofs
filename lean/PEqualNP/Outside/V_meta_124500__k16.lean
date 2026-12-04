import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124500__k16
namespace GraphSearch
def a8:ℕ:=36
def FULL:ℕ:=0xfffffffff
class TargetWord where
  word : Nat

variable [cfg : TargetWord]

abbrev T : Nat := cfg.word
def rawInputs:List (ℕ×ℕ):=[(1,0xff),(2,0x7f02),(3,0x1f8204),(4,0x3e10408),(5,0x3c420810),(6,0x1c8841020),(7,0x691082040),(8,0xd22104080)]
def rawP:List ℕ:=rawInputs.map Prod.snd
def rankP:List ℕ:=[0xff,0x7f02,0x1f8204,0x3e10408,0x3c420810,0x1c8841020,0x691082040,0xd22104080]
def MAXR:ℕ:=8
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
def c9 (mode:Bool) (dom:ℕ) (bits:List ℕ) (a:ℕ) (xs:List X):Bool := true
def k4 (mode:Bool) (dom:ℕ) (bits:List ℕ) (a c':ℕ) (xs:List X):Bool := true
def c8 (mode:Bool) (dom:ℕ) (bits:List ℕ) (a:ℕ) (xs:List X):Bool := true
def j9 (mode:Bool) (dom:ℕ) (bits:List ℕ) (a c':ℕ) (xs:List X):Bool := true
def e4 (a c:ℕ) (xs:List X):List X->Bool := fun _=>true
def b8 (v1 v2 t:ℕ):Bool := true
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
def paint (colors : Nat) : List X → (Nat → List X) → Bool
 | [], _ => true
 | a :: xs, bins =>
   if a.x = 0 then paint colors xs bins
   else (List.range colors).any fun j =>
     !g3 a (bins j) && paint colors xs (fun k => if k = j then a :: bins j else bins k)

def v0 (mode:Bool) (dom:ℕ) (bits:List ℕ) (e n:ℕ) (xs:List X) (F:ℕ->ℕ->ℕ->Bool):Bool := if n = e then if S9 xs [] then false else F 0 1 1
 else if n+1 = e then if paint 2 xs (fun _ => []) then F 0 1 1 else false
 else if n+2 = e then if paint 3 xs (fun _ => []) then F 0 1 1 else false
 else F 0 1 1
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
lemma b7 {mz tm:ℕ} (htm:tm=T&&&mz) {f:ℕ} (hf:(mz^^^tm).testBit f=true):tm.testBit f=false:=by
 rw [Nat.testBit_xor] at hf
 cases h:tm.testBit f
 · rfl
 · have hmz:mz.testBit f=true:=by rw [htm,Nat.testBit_and,Bool.and_eq_true] at h;exact h.2
   rw [hmz,h] at hf;simp at hf
def NK (R:ℕ->ℕ) (m tg k':ℕ) (S:Finset ℕ):Prop :=
 ∀ d a b S1 k0,k'=k0 + 1->Bi R d a b S S1->Live R m tg k0 S1->S1.card < S.card
def b6 (tm fm:ℕ) (S:Finset ℕ) (x:ℕ):Prop :=
 ∃ p q,p∈S/\q∈S/\p≠q/\p≠x/\q≠x/\Ht tm fm S p q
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
lemma v9 {f:X} {m:List X} (h:∀ e∈m,j8 f e=false):g3 f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>
  change (@Bool.rec (fun _=>Bool) (g3 f m) true (j8 f e))=false
  rw [bR,h e (by simp),Bool.cond_false]
  exact ih fun e' he'=>h e' (by simp [he'])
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
theorem paint_of_coloring {colors : Nat} (c : X → Nat) {xs : List X}
    (bounded : ∀ a ∈ xs, c a < colors)
    (apart : xs.Pairwise (fun a b => c b = c a → j8 b a = false)) :
    ∀ bins : Nat → List X, (∀ a ∈ xs, ∀ b ∈ bins (c a), j8 a b = false) →
      paint colors xs bins = true := by
 induction xs with
 | nil => intros; rfl
 | cons a xs ih =>
   intro bins prev
   have tailBound : ∀ x ∈ xs, c x < colors := fun x hx => bounded x (by simp [hx])
   have pw := List.pairwise_cons.mp apart
   rw [paint]
   split
   · exact ih tailBound pw.2 bins fun x hx => prev x (by simp [hx])
   · apply List.any_eq_true.mpr
     refine ⟨c a, List.mem_range.mpr (bounded a (by simp)), Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
     · simp [v9 (prev a (by simp))]
     · apply ih tailBound pw.2
       intro x hx b hb
       split at hb
       · next eq =>
           rcases List.mem_cons.mp hb with rfl | old
           · exact pw.1 x hx eq
           · exact prev x (by simp [hx]) b (eq ▸ old)
       · exact prev x (by simp [hx]) b hb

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
 obtain ⟨extra,col,card,clim,separated⟩ := Q4 (fun _ h=>h) hfm_f hm.1 hm.2
 have colorable (n : Nat) (q : extra < n) : paint n xs (fun _ => []) = true := by
   apply paint_of_coloring (fun a => col a.w.tt)
   · intro a ha
     exact lt_of_le_of_lt (clim _ (hmemS a ha)) q
   · refine hpwX.imp_of_mem fun {a b} ha hb hab eq => ?_
     cases hh : j8 b a with
     | false => rfl
     | true => exact False.elim ((separated _ (hmemS b hb) _ (hmemS a ha) hab.symm
           (n6 (hxok b hb) (hxok a ha) hh)) eq)
   · simp
 refine ⟨0,1,1,?_,Or.inl rfl,fun _ _ _ _ h=>Bool.noConfusion h⟩
 intro F
 unfold v0
 by_cases h1' : v.length = k + 1
 · have hrect:S9 xs []=false:=by
    obtain ⟨x,f,q1,q2,q3⟩:=Q4 (fun _ h=>h) hfm_f hm.1 hm.2
    refine N7 (hpwX.imp_of_mem fun {a b} ha hb hab _ _=>?_) (by simp)
    cases hh:j8 b a with
    | false=>rfl
    | true =>
     have hcol:=q3 b.w.tt (hmemS b hb) a.w.tt (hmemS a ha) hab.symm (n6 (hxok b hb) (hxok a ha) hh)
     have ca:=q2 a.w.tt (hmemS a ha);have cb:=q2 b.w.tt (hmemS b hb);omega
   simp [h1',hrect]
 · by_cases two : v.length+1 = k+1
   · simp [h1',two,colorable 2 (by omega)]
   · have lenne : v.length ≠ k := by omega
     by_cases three : v.length+2 = k+1
     · simp [h1',lenne,two,three,colorable 3 (by omega)]
     · simp [h1',lenne,two,three]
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
lemma Bi.rel {R':ℕ->ℕ} {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hR:∀ d a b,Al R d a b->Al R' d a b):Bi R' d a b S S':=by
 obtain ⟨hab,U,e1,e2,hal⟩:=h;exact ⟨hab,U,e1,e2,hR _ _ _ hal⟩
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
 by_cases q1:a.tt∈S' <;> by_cases q2:c.tt∈S'
 · obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s4
   have hlen:=s4.len;simp at hlen
   have hmid:=z7 Xctx.hmode Xctx.hdom Xctx.htm (t4 hp (fun h=>by omega) (fun h=>by omega)) hnea hnec hguard hd0 hdm hs.aux hdv hins
   have hne2:v.length + 1=e->e4 a.tt c.tt xs []=true /\
    k4 mode dom (bif mode then a6 fm else a6 tm) a.tt c.tt xs=true:=by
    intro _; exact ⟨rfl,rfl⟩
   have hj12:v.length + 2=e->j9 mode dom (bif mode then a6 fm else a6 tm) a.tt c.tt xs=true:=by
    intro _; rfl
   exact fin (fun _=>rfl) c3 c4 (by rw [← m6];exact (v8 hmid).2.2.2 (by omega) hne2 hj12)
 · obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s2
   have hlen:=s2.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hmid:=z7 Xctx.hmode Xctx.hdom Xctx.htm (t4 hp (fun h=>by omega) (fun h=>Or.inr (fc q2))) hnea hnec hguard hd0 hdm hs.aux hdv hins
   have hvca:v.length=e->b8 v1 v2 a.tt=true /\
    c9 mode dom (bif mode then a6 fm else a6 tm) a.tt xs=true:=by
    intro _; exact ⟨rfl,rfl⟩
   have hj1a:v.length + 1=e->c8 mode dom (bif mode then a6 fm else a6 tm) a.tt xs=true:=by
    intro _; rfl
   exact fin (fun h=>V7 _ _ _ _) (by simpa using c3) c4 (by rw [← m6];exact (v8 hmid).2.1 (fc q2) (by omega) hvca hj1a)
 · obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s3
   have hlen:=s3.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hmid:=z7 Xctx.hmode Xctx.hdom Xctx.htm (t4 hp (fun h=>by omega) (fun h=>Or.inl (fa q1))) hnea hnec hguard hd0 hdm hs.aux hdv hins
   have hvcc:v.length=e->b8 v1 v2 c.tt=true /\
    c9 mode dom (bif mode then a6 fm else a6 tm) c.tt xs=true:=by
    intro _; exact ⟨rfl,rfl⟩
   have hj1c:v.length + 1=e->c8 mode dom (bif mode then a6 fm else a6 tm) c.tt xs=true:=by
    intro _; rfl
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
theorem imp_of_chk {Q:List (ℕ×ℕ)} {mz K:ℕ} {M:List Shard} (hmz:mz < 2 ^ a8) (hK31:K ≤ 31) (hQsub:∀ e∈Q,e.1&&&mz=e.1/\K - e.2 ≤ 7) (hQimp:∀ e∈Q,Imp e.1 e.2) (hM:mFull M=true) (hchk:∀ p∈M,chk Q mz K p.h1 p.h2 p.ph2 p.h3 p.ph3=false):Imp mz (K + 1):=by
 classical
 have hM_ne:M≠[]:=by rintro rfl;exact absurd hM (by decide)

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
 refine ⟨hT0,hT1,fun q hq hsol=>?_⟩
 obtain ⟨k',hk',S_init,hSsub_init,hl_init⟩:=hsol.live
 have hk'K:k' ≤ K:=by omega
 have hex0:∃ r,Sol Z0 mz tm r (C mz (WZ mz)):=⟨k',hl_init.sol.mono le_rfl hSsub_init⟩
 obtain ⟨k0,hk0_le,hk0_sol,hk0_min⟩:∃ k0 ≤ K,Sol Z0 mz tm k0 (C mz (WZ mz))/\∀ r < k0,¬ Sol Z0 mz tm r (C mz (WZ mz)) :=
  ⟨Nat.find hex0,le_trans (Nat.find_min' hex0 (hl_init.sol.mono le_rfl hSsub_init)) hk'K,Nat.find_spec hex0,fun r hr=>Nat.find_min hex0 hr⟩
 have ⟨S0,G0,hS0_WZ,hlG0⟩:∃ (S0 G0:Finset ℕ),(S0:Set ℕ) ⊆ WZ mz/\LiveG (g9 mz) mz tm k0 S0 G0:=by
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
  exact ⟨S1,G1,hS1_WZ,hG1⟩
 have hS0_sub_mz:∀ x∈S0,x&&&mz=x:=fun x hx=>by
  obtain ⟨w,_,rfl⟩:=hS0_WZ hx;rw [Nat.and_assoc,Nat.and_self]
 have keyId : ∀ k ∈ allKeys, symKey id k = k := by exact List.all_eq_true.mp (show allKeys.all (fun k => decide (symKey id k = k)) = true by decide) |> fun all k hk => of_decide_eq_true (all k hk)
 simp only [mFull,mFullSym,d9,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true] at hM
 have hM_ph2:∀ k1∈allKeys,(∃ hG:G0.Nonempty,k1=G0.min' hG)->∃ p∈M,hb p.h1 k1=true/\Nat.beq p.ph2 1=true:=by
  rintro k1 hk1 ⟨hG,rfl⟩
  have hle:=le_of_eq (keyId _ hk1).symm
  rcases hM _ hk1 with (hblt | ⟨p,hpM,⟨⟨⟨h1,_⟩,h2⟩,_⟩,_⟩) | ⟨⟨p,hpM,h1,h2⟩,_⟩
  · have:=Nat.le_of_ble_eq_true hblt;omega
  · exact ⟨p,hpM,h1,h2⟩
  · exact ⟨p,hpM,h1,h2⟩
 have hM_k2_ph3:∀ k1∈allKeys,∀ k2∈allKeys,k1 < k2 ->
  (∃ hG:G0.Nonempty,k1=G0.min' hG/\∃ hG2:(G0.erase k1).Nonempty,k2=(G0.erase k1).min' hG2) ->
  ∃ p∈M,hb p.h1 k1=true/\hb p.h2 k2=true/\Nat.beq p.ph3 1=true:=by
  rintro k1 hk1 k2 hk2 hlt12 ⟨hG,rfl,hG2,rfl⟩
  have hle1:=le_of_eq (keyId _ hk1).symm
  rcases hM _ hk1 with (hblt | ⟨p,hpM,⟨⟨⟨h1,h2⟩,_⟩,_⟩,h4⟩) | ⟨_,h2⟩
  · have:=Nat.le_of_ble_eq_true hblt;omega
  · exact ⟨p,hpM,h1,by rw [Nat.eq_of_beq_eq_true h2];exact za5 _ hk2,h4⟩
  · rcases h2 _ hk2 with ((hble | ⟨hfpb,hblt2⟩) | hu2) | ⟨⟨p,hpM,⟨h1,h2'⟩,h4⟩,_⟩
    · have:=Nat.le_of_ble_eq_true hble;omega
    · have hfp:=Nat.eq_of_beq_eq_true hfpb
      have hlt2:=Nat.le_of_ble_eq_true hblt2
      have hle2:=le_of_eq (keyId _ hk2).symm
      omega
    · obtain ⟨p,hpM,h1,h2',_,h4⟩:=B6 hu2
      exact ⟨p,hpM,h1,h2',h4⟩
    · exact ⟨p,hpM,h1,h2',h4⟩
 have hM_k3:∀ k1∈allKeys,∀ k2∈allKeys,∀ k3∈allKeys,k1 < k2->k2 < k3 ->
  (∃ hG:G0.Nonempty,k1=G0.min' hG/\∃ hG2:(G0.erase k1).Nonempty,k2=(G0.erase k1).min' hG2) ->
  ∃ p∈M,hb p.h1 k1=true/\hb p.h2 k2=true/\((Nat.beq p.h3 FF=true/\Nat.beq p.ph3 1=true)\/hb p.h3 k3=true):=by
  rintro k1 hk1 k2 hk2 k3 hk3 hlt12 hlt23 ⟨hG,rfl,hG2,rfl⟩
  have hle1:=le_of_eq (keyId _ hk1).symm
  rcases hM _ hk1 with (hblt | ⟨p,hpM,⟨⟨⟨h1,h2⟩,_⟩,h3⟩,h4⟩) | ⟨_,h2⟩
  · have:=Nat.le_of_ble_eq_true hblt;omega
  · exact ⟨p,hpM,h1,by rw [Nat.eq_of_beq_eq_true h2];exact za5 _ hk2,Or.inl ⟨h3,h4⟩⟩
  · rcases h2 _ hk2 with ((hble | ⟨hfpb,hblt2⟩) | hu2) | ⟨_,h3⟩
    · have:=Nat.le_of_ble_eq_true hble;omega
    · have hfp:=Nat.eq_of_beq_eq_true hfpb
      have hlt2:=Nat.le_of_ble_eq_true hblt2
      have hle2:=le_of_eq (keyId _ hk2).symm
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
end Soundness
end GraphSearch
end PEqualNP.Outside.V_meta_124500__k16
namespace PEqualNP.Outside.V_meta_124500__k16.GraphSearch
variable [cfg : TargetWord]

structure SearchStep where
  mask : Nat
  budget : Nat
  lowerBounds : List (Nat × Nat)
  pieces : List Shard

def SearchStep.entry (s : SearchStep) : Nat × Nat := (s.mask,s.budget+1)

def SearchStep.usable (s : SearchStep) (before : List (Nat × Nat)) : Bool :=
  decide (s.mask < 2 ^ a8 ∧ s.budget ≤ 31 ∧
    ∀ e ∈ s.lowerBounds, e ∈ before ∧ e.1 &&& s.mask = e.1 ∧ s.budget - e.2 ≤ 7) &&
    mFull s.pieces

noncomputable def SearchStep.test (s : SearchStep) (p : Shard) : Bool :=
  !(chk s.lowerBounds s.mask s.budget p.h1 p.h2 p.ph2 p.h3 p.ph3)

noncomputable def SearchStep.valid (s : SearchStep) : Bool := s.pieces.all s.test

def planRun (known : List (Nat × Nat)) : List SearchStep → List (Nat × Nat)
  | [] => known
  | s :: ss => if s.usable known then planRun (s.entry :: known) ss else []

theorem planRun_sound (known : List (Nat × Nat)) (steps : List SearchStep)
    (prior : ∀ e ∈ known, Imp e.1 e.2)
    (verified : steps.all SearchStep.valid = true) :
    ∀ e ∈ planRun known steps, Imp e.1 e.2 := by
  induction steps generalizing known with
  | nil => exact prior
  | cons s ss ih =>
    rw [planRun]
    split
    · rename_i h
      have hh := Bool.and_eq_true_iff.mp h
      obtain ⟨hm,hk,children⟩ := of_decide_eq_true hh.1
      have ht := List.all_eq_true.mp verified s (by simp)
      have bound : Imp s.entry.1 s.entry.2 :=
        imp_of_chk (cfg := cfg) (mz := s.mask) (K := s.budget) (M := s.pieces) hm hk (fun e he => (children e he).2)
          (fun e he => prior e (children e he).1) hh.2 (by
            intro p hp
            have he := List.all_eq_true.mp ht p hp
            simpa [SearchStep.test, SearchStep.entry] using he)
      apply ih (s.entry :: known)
      · intro e he
        rcases List.mem_cons.mp he with rfl | old
        · exact bound
        · exact prior e old
      · exact List.all_eq_true.mpr fun e he =>
          List.all_eq_true.mp verified e (List.mem_cons_of_mem _ he)
    · simp

theorem finishPlan (steps : List SearchStep) (k : Nat)
    (contains : (FULL,k) ∈ planRun [] steps)
    (checks : steps.all SearchStep.valid = true) : Imp FULL k :=
  planRun_sound [] steps (by simp) checks _ contains

private def keys (chunks : List Nat) : Nat :=
  chunks.foldl (fun w c => (List.range 6).foldl (fun v j =>
    let k := (c >>> (9*j)) % 512
    if k = 0 then v else v ||| (1 <<< (k-1))) w) 0

private def negKeys (chunks : List Nat) := FF ^^^ keys chunks

private def maskBank : Array Nat := #[
  FF,
  (1 <<< 43),
  (1 <<< 45),
  (1 <<< 47),
  keys [24616],
  (1 <<< 49),
  (1 <<< 75),
  keys [39980],
  (1 <<< 79),
  (1 <<< 107),
  (1 <<< 111),
  keys [57452],
  (1 <<< 141),
  keys [37265484],
  keys [9776985577546],
  (1 <<< 145),
  keys [19625189424],
  keys [89228],
  keys [89230],
  keys [90252],
  keys [90256],
  keys [46212236],
  keys [90286],
  keys [46751918],
  keys [28232458382],
  keys [14459054152848],
  keys [7330605122003084,210],
  (1 <<< 241),
  keys [63545518],
  keys [16658353693840],
  keys [32535847090],
  keys [16658353710226],
  negKeys [4933523182477356,6274936251949198,63546576],
  negKeys [4931319863729196,6274936251949198,63546576],
  negKeys [7330605129344144,124114],
  negKeys [8529077099651246],
  negKeys [16649738559536],
  negKeys [5146833025294444,14459054153902],
  negKeys [5146833025278028,14459054153902],
  negKeys [2749613647878184,37296240]]

def decodeShard (w : Nat) : Shard :=
  ⟨maskBank.getD (w % 512) 0, maskBank.getD ((w >>> 9) % 512) 0,
    1 - ((w >>> 27) % 2), maskBank.getD ((w >>> 18) % 512) 0, 1 - ((w >>> 28) % 2)⟩

private def graphEntry (d : Nat) : Nat × Nat :=
  let v := d / 16
  let absent := (List.range 8).foldl (fun s i =>
    if v.testBit i then s else s ||| rawP.getD i 0) 0
  (FULL ^^^ absent, d % 16)

def graphStep (d : Nat) (prior pieces : List Nat) : SearchStep :=
  ⟨(graphEntry d).1, (graphEntry d).2 - 1, prior.map graphEntry, pieces.map decodeShard⟩

def baseStep (d : Nat) := graphStep d [] [0]
def priorStep (d : Nat) (prior : List Nat) := graphStep d prior [0]

end PEqualNP.Outside.V_meta_124500__k16.GraphSearch
namespace PEqualNP.Outside.V_meta_124500__k16.Cert0
open GraphSearch
private def cfg : TargetWord := ⟨24458844296⟩
private def part0 : List SearchStep := [
  baseStep 3449,
  baseStep 3561,
  baseStep 2552,
  baseStep 3320,
  baseStep 3512,
  baseStep 3544,
  baseStep 1527,
  baseStep 3431,
  baseStep 3495,
  baseStep 3527,
  baseStep 2422,
  baseStep 3190,
  baseStep 1462,
  baseStep 2486,
  baseStep 3382,
  baseStep 1494,
  priorStep 3579 [3449,3561,2552,3320,3512,3544,1527,3431,3495,3527,2422,3190,1462,2486,3382,1494],
  baseStep 3705,
  baseStep 3801,
  baseStep 3817,
  baseStep 1784,
  baseStep 3768,
  baseStep 3672,
  baseStep 3688,
  priorStep 3835 [3705,3801,3817,1784,3320,3768,3672,3688],
  baseStep 3946,
  priorStep 3963 [3946],
  baseStep 4042,
  priorStep 4059 [4042],
  priorStep 4075 [3946],
  baseStep 2042,
  baseStep 3066,
  baseStep 4025,
  baseStep 2937,
  baseStep 2009,
  baseStep 3929,
  graphStep 4093 [3579,3835,3963,4059,4075,2042,3066,3946,4042,4025,2937,3449,3705,2009,3801,3929,3561,3817,2552,1784,3320,3512,3768,3544] [16,27,36]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem part0_ok : part0.all (@SearchStep.valid cfg) = true := by
  simp only [part0, SearchStep.valid, SearchStep.test, baseStep, priorStep, graphStep, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
private def plan := part0
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem bound : @Imp cfg FULL 13 := by
  apply @finishPlan cfg plan 13 (by decide +kernel)
  simp only [plan, List.all_append, part0_ok, Bool.and_self]
end PEqualNP.Outside.V_meta_124500__k16.Cert0
namespace PEqualNP.Outside.V_meta_124500__k16.Cert1
open GraphSearch
private def cfg : TargetWord := ⟨24617689632⟩
private def part0 : List SearchStep := [
  baseStep 3864,
  baseStep 3976,
  baseStep 1943,
  baseStep 2967,
  priorStep 3994 [3864,3976,1943,2967],
  baseStep 4042,
  baseStep 3033,
  baseStep 3801,
  baseStep 3929,
  baseStep 2008,
  baseStep 3544,
  baseStep 3528,
  baseStep 3912,
  baseStep 3479,
  baseStep 3735,
  baseStep 1991,
  baseStep 3015,
  baseStep 3783,
  baseStep 3463,
  baseStep 3847,
  baseStep 2774,
  baseStep 1878,
  baseStep 2902,
  baseStep 3670,
  baseStep 981,
  baseStep 2517,
  baseStep 1749,
  baseStep 3285,
  baseStep 3413,
  baseStep 2645,
  baseStep 1813,
  baseStep 2837,
  graphStep 4060 [3994,4042,3033,3801,3929,2008,3544,3864,3528,3912,3976,1943,2967,3479,3735,1991,3015,3783,3463,3847,2774,1878,2902,3670,981,2517,1749,3285,3413,2645,1813,2837] [134226949,134223365,134231045,18949,134229516,134232588,17420,10,9,1,3,20,17,31,32],
  baseStep 2025,
  baseStep 1912,
  baseStep 1976,
  baseStep 1015,
  baseStep 1527,
  baseStep 1783,
  graphStep 2043 [2025,1912,1976,2008,1015,1527,1783,1943] [4,7,14,39]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem part0_ok : part0.all (@SearchStep.valid cfg) = true := by
  simp only [part0, SearchStep.valid, SearchStep.test, baseStep, priorStep, graphStep, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
private def part1 : List SearchStep := [
  priorStep 4027 [3994],
  priorStep 4075 [4042],
  baseStep 3066,
  baseStep 3834,
  baseStep 3962,
  baseStep 3577,
  baseStep 3897,
  baseStep 3049,
  baseStep 3561,
  baseStep 3945,
  baseStep 4009,
  baseStep 2936,
  baseStep 3512,
  baseStep 3768,
  priorStep 4093 [4060,2043,4027,4075,3066,3834,3962,3994,4042,3577,3897,3033,3801,3929,2025,3049,3561,3945,4009,1912,2936,1976,3512,3768]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem part1_ok : part1.all (@SearchStep.valid cfg) = true := by
  simp only [part1, SearchStep.valid, SearchStep.test, baseStep, priorStep, graphStep, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
private def plan := part0 ++ part1
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem bound : @Imp cfg FULL 13 := by
  apply @finishPlan cfg plan 13 (by decide +kernel)
  simp only [plan, List.all_append, part0_ok, part1_ok, Bool.and_self]
end PEqualNP.Outside.V_meta_124500__k16.Cert1
namespace PEqualNP.Outside.V_meta_124500__k16.Cert2
open GraphSearch
private def cfg : TargetWord := ⟨24592863360⟩
private def part0 : List SearchStep := [
  baseStep 3864,
  baseStep 3976,
  baseStep 1943,
  baseStep 2967,
  priorStep 3994 [3864,3976,1943,2967],
  baseStep 4010,
  baseStep 3001,
  baseStep 3769,
  baseStep 3897,
  baseStep 1976,
  baseStep 3512,
  baseStep 1960,
  baseStep 3880,
  baseStep 3479,
  baseStep 3735,
  baseStep 2983,
  baseStep 3495,
  baseStep 3751,
  baseStep 1927,
  baseStep 3847,
  baseStep 2742,
  baseStep 2870,
  baseStep 3382,
  baseStep 3638,
  baseStep 949,
  baseStep 2485,
  baseStep 1717,
  baseStep 3253,
  baseStep 1845,
  baseStep 2613,
  baseStep 2837,
  baseStep 3349,
  graphStep 4028 [3994,4010,3001,3769,3897,1976,3512,3864,1960,3880,3976,1943,2967,3479,3735,2983,3495,3751,1927,3847,2742,2870,3382,3638,949,2485,1717,3253,1845,2613,2837,3349] [134228482,134224386,134230530,19458,134229007,134233103,17935,6,8,1,3,28,19,24,33],
  baseStep 3705,
  baseStep 3817,
  baseStep 2808,
  priorStep 3835 [3705,3769,3817,2808],
  baseStep 3929,
  baseStep 3945,
  priorStep 3963 [3705,3897,3929,3945]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem part0_ok : part0.all (@SearchStep.valid cfg) = true := by
  simp only [part0, SearchStep.valid, SearchStep.test, baseStep, priorStep, graphStep, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
private def part1 : List SearchStep := [
  priorStep 4059 [3994],
  priorStep 4075 [4010],
  baseStep 3066,
  baseStep 2041,
  baseStep 3577,
  baseStep 2025,
  baseStep 4041,
  baseStep 3320,
  baseStep 2008,
  priorStep 4093 [4028,3835,3963,4059,4075,3066,3994,4010,2041,3577,3705,3001,3769,3897,3929,2025,3817,3945,4041,2808,3320,1976,3512,2008]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem part1_ok : part1.all (@SearchStep.valid cfg) = true := by
  simp only [part1, SearchStep.valid, SearchStep.test, baseStep, priorStep, graphStep, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
private def plan := part0 ++ part1
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem bound : @Imp cfg FULL 13 := by
  apply @finishPlan cfg plan 13 (by decide +kernel)
  simp only [plan, List.all_append, part0_ok, part1_ok, Bool.and_self]
end PEqualNP.Outside.V_meta_124500__k16.Cert2

namespace PEqualNP.Outside.V_meta_124500__k16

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

theorem path_le {v w : Fin N} (h : D.orPath v w) : v ≤ w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact Nat.le_trans ih (Nat.le_of_lt (D.successor_lt hs))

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
    · exact Or.inl h.symm
    · exact False.elim (stop ⟨b, wb⟩)
  | head hst _ ih =>
    intro a pa
    rcases pa.cases_head with rfl | ⟨b, hb, ba⟩
    · exact Or.inr ⟨_, hst⟩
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

theorem gate_true {P : Finset (Fin N)} {w : Fin N} (hw : w ∉ D.input)
    (ha : ∃ v ∈ D.parents w, D.value P v = true)
    (hall : D.isOr w = false → ∀ v ∈ D.parents w, D.value P v = true) :
    D.value P w = true := by
  rw [D.gateValue P w hw]
  cases hwop : D.isOr w
  · simpa [hwop] using hall hwop
  · simpa [hwop] using ha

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
  spare : Fin N
  spareInput : spare ∈ D.input
  everyWireUsed : ∀ w, w ≠ output → w ≠ spare → 0 < D.outdeg w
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

theorem end_not_output {x} (hx : x ∈ D.input) : D.endWire x ≠ S.output :=
  fun he => S.no_output_path hx (he ▸ (D.end_spec x).1)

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

theorem path_support_dominates {x y w} (hx : x ∈ D.input)
    (pending : D.orPath x w) (signal : D.value {y} w = true) :
    ∀ z, S.Adj x z → S.Adj y z :=
  S.support_dominates hx (D.good_or_path (D.suffix_to_end (D.end_spec x) w pending) signal)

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

theorem getD_lt (l : List Bool) (b : Bool) (t : ℕ) (h : t < l.length) :
    (l ++ [b]).getD t false = l.getD t false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_at (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp [List.getD_eq_getElem?_getD]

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

def rowLift (C : Circuit) (r : Fin 6) : Wire 12 C := inputLift C (Fin.castAdd 6 r)

def colLift (C : Circuit) (r : Fin 6) : Wire 12 C := inputLift C (Fin.natAdd 6 r)

theorem same_pair (C : Circuit) (i j : Fin 6) :
    fromInputs 12 C {rowLift C i, colLift C j} = oneEach i j := by
  unfold fromInputs oneEach
  rw [List.ofFn_add (n := 6) (m := 6)]
  congr 1
  · congr 1
    funext a
    have hn : (a : Nat) ≠ j.val + 6 := by omega
    simp [rowLift,colLift,inputLift,Fin.ext_iff,hn]
  · congr 1
    funext a
    have hn : (a.val + 6) ≠ i.val := by omega
    simp [rowLift,colLift,inputLift,Fin.ext_iff,hn]

theorem output_on_pair {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (ho : C.output < 12+C.size) (r c : Fin 6) :
    (toOrdered 12 C hm hs).value {rowLift C r, colLift C c} ⟨C.output,ho⟩ =
      C.eval (oneEach r c) := by
  change (C.wires (fromInputs 12 C {rowLift C r, colLift C c})).getD C.output false = _
  rw [same_pair, Circuit.eval]

theorem output_singleton_false {A : Fin 6 → Fin 6 → Bool} {C : Circuit}
    (hm : Monotone2 C) (hs : earlierBinary 12 C) (ho : C.output < 12 + C.size)
    (rep : Represents A C) (nfullRow : ∀ r, ∃ c, A r c = false)
    (nfullCol : ∀ c, ∃ r, A r c = false) :
    ∀ v ∈ (toOrdered 12 C hm hs).input,
      (toOrdered 12 C hm hs).value {v} ⟨C.output,ho⟩ = false := by
  let D := toOrdered 12 C hm hs
  intro v hv
  have hv12 := raw_iff.mp hv
  by_contra bad
  have on : D.value {v} ⟨C.output,ho⟩ = true := by
    cases e : D.value {v} ⟨C.output,ho⟩
    · exact False.elim (bad e)
    · rfl
  by_cases h : v.val < 6
  · let r : Fin 6 := ⟨v.val,h⟩
    obtain ⟨c, hc⟩ := nfullRow r
    have eq : v = rowLift C r := Fin.ext rfl
    have onPair := D.value_mono (P := {v}) (Q := {rowLift C r, colLift C c})
      (singleton_subset_iff.mpr (by simp [eq])) _ on
    have e := output_on_pair hm hs ho r c
    rw [rep, hc] at e
    exact Bool.false_ne_true (e.symm.trans onPair)
  · let c : Fin 6 := ⟨v.val-6,by omega⟩
    obtain ⟨r, hr⟩ := nfullCol c
    have eq : v = colLift C c := Fin.ext (by simp [c,colLift,inputLift]; omega)
    have onPair := D.value_mono (P := {v}) (Q := {rowLift C r, colLift C c})
      (singleton_subset_iff.mpr (by simp [eq])) _ on
    have e := output_on_pair hm hs ho r c
    rw [rep, hr] at e
    exact Bool.false_ne_true (e.symm.trans onPair)

def toSparse {A : Fin 6 → Fin 6 → Bool} {C : Circuit} (hm : Monotone2 C)
    (hs : earlierBinary 12 C) (last : C.output + 1 = 12 + C.size)
    (used : ∀ w < 12 + C.size, w ≠ C.output → w ≠ 10 →
      ∃ j < C.gates.length, w ∈ (gateAt C j).inputs)
    (rep : Represents A C) (nfullRow : ∀ r, ∃ c, A r c = false)
    (nfullCol : ∀ c, ∃ r, A r c = false) :
    (toOrdered 12 C hm hs).Sparse where
  output := ⟨C.output, by omega⟩
  outputNoUsers := by
    apply eq_empty_of_forall_notMem
    intro v hp
    have p := (OrderedCircuit.mem_users _).mp hp
    have q := (toOrdered 12 C hm hs).earlier p
    change C.output < v.val at q
    have w := v.isLt
    omega
  spare := inputLift C (10 : Fin 12)
  spareInput := by
    change inputLift C (10 : Fin 12) ∈ univ.filter (fun x : Wire 12 C => x.val < 12)
    exact mem_filter.mpr ⟨mem_univ _, (show (10 : Fin 12).val < 12 from Fin.isLt _)⟩
  everyWireUsed := by
    intro v h hsp
    have hne : v.val ≠ C.output := fun eq => h (Fin.ext eq)
    obtain ⟨j,hj,hread⟩ := used v.val v.isLt hne (fun e => hsp (Fin.ext e))
    let t : Wire 12 C := ⟨12+j,by simp [Circuit.size]; omega⟩
    apply card_pos.mpr
    refine ⟨t, (OrderedCircuit.mem_users _).mpr ?_⟩
    change v ∈ parents 12 C t
    simp [parents, actualGate, t, hread]
  singletonFalse := output_singleton_false hm hs (by omega) rep nfullRow nfullCol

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

theorem available_getD {p ws : List (BitVec width)} (h : ∀ w ∈ p, Available ws w) (i : Nat) :
    Available ws (p.getD i 0) := by
  by_cases hi : i < p.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
    exact Or.inl rfl

theorem available_and {ws : List (BitVec width)} {a b : (BitVec width)}
    (ha : Available ws a) (hb : Available ws b) :
    Available ws (a &&& b) ∨ BuildStep ws (a &&& b) := by
  rcases ha with rfl | rfl | ha
  · rw [show (0 : (BitVec width)) &&& b = 0 from BitVec.zero_and]
    exact Or.inl (Or.inl rfl)
  · rw [show oneWord &&& b = b from BitVec.allOnes_and]
    exact Or.inl hb
  · rcases hb with rfl | rfl | hb
    · rw [show a &&& (0 : (BitVec width)) = 0 from BitVec.and_zero]
      exact Or.inl (Or.inl rfl)
    · rw [show a &&& oneWord = a from BitVec.and_allOnes]
      exact Or.inl (Or.inr (Or.inr ha))
    · exact Or.inr (.conj ha hb)

theorem available_or {ws : List (BitVec width)} {a b : (BitVec width)}
    (ha : Available ws a) (hb : Available ws b) :
    Available ws (a ||| b) ∨ BuildStep ws (a ||| b) := by
  rcases ha with rfl | rfl | ha
  · rw [show (0 : (BitVec width)) ||| b = b from BitVec.zero_or]
    exact Or.inl hb
  · rw [show oneWord ||| b = oneWord from BitVec.allOnes_or]
    exact Or.inl (Or.inr (Or.inl rfl))
  · rcases hb with rfl | rfl | hb
    · rw [show a ||| (0 : (BitVec width)) = a from BitVec.or_zero]
      exact Or.inl (Or.inr (Or.inr ha))
    · rw [show a ||| oneWord = oneWord from BitVec.or_allOnes]
      exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inr (.disj ha hb)

theorem gateWord_available {p ws : List (BitVec width)} (h : ∀ w ∈ p, Available ws w)
    (g : Gate) :
    Available ws (gateWord p g) ∨ BuildStep ws (gateWord p g) := by
  have hi (i : Nat) := available_getD h i
  obtain ⟨o, l⟩ := g
  cases o
  · rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (hi a)
    · exact available_and (hi a) (hi b)
  · rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (hi a)
    · exact available_or (hi a) (hi b)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)

theorem available_append {ws : List (BitVec width)} {x w : (BitVec width)} (h : Available ws x) :
    Available (ws ++ [w]) x := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (List.mem_append_left _ h))

theorem wordRun_available (gs : List Gate) (p ws : List (BitVec width)) (n : Nat)
    (hb : Built roots n ws) (h : ∀ w ∈ p, Available ws w) :
    ∃ (k : Nat) (ys : List (BitVec width)), k ≤ n + gs.length ∧ Built roots k ys ∧
      ∀ w ∈ wordRun gs p, Available ys w := by
  induction gs generalizing p ws n with
  | nil => exact ⟨n, ws, by simp, hb, h⟩
  | cons g gs ih =>
    have finish {k : Nat} {ys : List (BitVec width)} (hn : k ≤ n + 1) (hy : Built roots k ys)
        (hay : ∀ w ∈ p ++ [gateWord p g], Available ys w) :
        ∃ (t : Nat) (zs : List (BitVec width)), t ≤ n + (g :: gs).length ∧ Built roots t zs ∧
          ∀ w ∈ wordRun (g :: gs) p, Available zs w := by
      obtain ⟨t, zs, ht, hz, hzmem⟩ := ih _ _ _ hy hay
      exact ⟨t, zs, by simp [List.length_cons] at *; omega, hz, hzmem⟩
    by_cases ha : Available ws (gateWord p g)
    · apply finish (k := n) (ys := ws) (by omega) hb
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact h w hw
      · simpa only [List.mem_singleton.mp hw] using ha
    · have hs := (gateWord_available h g).resolve_left ha
      apply finish (k := n+1) (ys := ws ++ [gateWord p g]) (by omega) (.add hb hs ha)
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact available_append (h w hw)
      · exact Or.inr (Or.inr (List.mem_append_right _ hw))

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
      exact fresh (Or.inr (Or.inr (eqW.symm ▸ am)))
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

private theorem lastInMinimum {k : Nat} {ws : List (BitVec width)}
    (program : Built roots k ws) {target : (BitVec width)} (hits : target ∈ ws) (fresh : target ∉ roots)
    (minimal : ∀ j < k, ¬∃ ys, Built roots j ys ∧ target ∈ ys) :
    0 < k ∧ ws.getD (roots.length+k-1) 0 = target := by
  cases program with
  | base => exact False.elim (fresh hits)
  | @add k starting w run _ _ =>
    have hlen := builtLength run
    have onlyLast : target = w := by
      rcases List.mem_append.mp hits with older | new
      · exact False.elim (minimal k (by omega) ⟨starting,run,older⟩)
      · exact List.mem_singleton.mp new
    refine ⟨by omega, ?_⟩
    have ix : roots.length+(k+1)-1 = starting.length := by omega
    rw [ix, getD_at']
    exact onlyLast.symm

def represents {n : Nat} (input : Fin width → Fin n → Bool) (target : (BitVec width)) (C : Circuit) : Prop :=
  ∀ p : Fin width, C.eval (List.ofFn (input p)) = readBit p.val target

theorem normalizeSamples {n : Nat} (input : Fin width → Fin n → Bool)
    (roots : List (BitVec width)) (length : roots.length = n)
    (real : ∀ p : Fin width, roots.map (readBit p.val) = List.ofFn (input p))
    (target : (BitVec width)) (proper : target ≠ 0 ∧ target ≠ oneWord ∧ target ∉ roots)
    {C : Circuit} (mono : Monotone2 C) (correct : represents input target C) :
    ∃ D : Circuit, Monotone2 D ∧ represents input target D ∧ D.size ≤ C.size ∧
      earlierBinary n D ∧ D.output + 1 = n+D.size ∧
      ∀ E : Circuit, Monotone2 E → represents input target E → D.size ≤ E.size := by
  classical
  have reaches (F : Circuit) (ok : Monotone2 F) (samples : represents input target F) :
      ∃ k ≤ F.size, ∃ ys, Built roots k ys ∧ target ∈ ys := by
    have output : (wordRun F.gates roots).getD F.output 0 = target := by
      apply BitVec.eq_of_getLsbD_eq
      intro p hp
      let i : Fin width := ⟨p,hp⟩
      change readBit p ((wordRun F.gates roots).getD F.output 0) = readBit p target
      rw [read_getD, wordRunBit F.gates i roots ok, real i]
      exact samples i
    obtain ⟨k,ys,upper,run,h⟩ := wordRun_available F.gates roots roots 0
      (Built.base : Built roots 0 roots) (fun _ mem => Or.inr (Or.inr mem))
    have avail := available_getD h F.output
    rw [output] at avail
    exact ⟨k,by simpa [Circuit.size] using upper,ys,run,
      (avail.resolve_left proper.1).resolve_left proper.2.1⟩
  obtain ⟨k,cap,ys,run,hit⟩ := reaches C mono correct
  let good (k : Nat) := ∃ ys, Built roots k ys ∧ target ∈ ys
  have goodSome : ∃ k, good k := ⟨k,ys,run,hit⟩
  let k₀ := Nat.find goodSome
  have kCap : k₀ ≤ C.size := (Nat.find_min' goodSome (show good k from ⟨ys,run,hit⟩)).trans cap
  obtain ⟨ys,run,hit⟩ := Nat.find_spec goodSome
  have last := lastInMinimum run hit proper.2.2 (fun _ small => Nat.find_min goodSome small)
  obtain ⟨A,len,tab,mono,binary⟩ := realizeBuilt run
  let D : Circuit := ⟨A.gates,n+k₀-1⟩
  have dlen : D.size = k₀ := len
  have kpos : 0 < k₀ := last.1
  have dOut : D.output+1 = n+D.size := by
    change n+k₀-1+1 = _
    omega
  have same (i : Fin width) : D.eval (List.ofFn (input i)) = readBit i.val target := by
    have eq := wordRunBit A.gates i roots mono
    rw [tab,real i] at eq
    have value := congrArg (fun ls : List Bool => ls.getD (n+k₀-1) false) eq
    have hitLast : ys.getD (n+k₀-1) 0 = target := by simpa only [length] using last.2
    rw [← read_getD,hitLast] at value
    exact value.symm
  refine ⟨D,mono,same,?_,?_,dOut,?_⟩
  · rw [dlen]; exact kCap
  · intro j hj
    obtain ⟨a,b,inputs,ha,hb,distinct⟩ := binary j hj
    exact ⟨a,b,inputs,by simpa only [length] using ha,by simpa only [length] using hb,distinct⟩
  · intro E allows answer
    obtain ⟨q,upper,words,trace,found⟩ := reaches E allows answer
    have smaller : k₀ ≤ q := Nat.find_min' goodSome (show good q from ⟨words,trace,found⟩)
    rw [dlen]
    exact smaller.trans upper

end Group4.Sized

namespace PEqualNP.CircuitMoves

open PEqualNP.CircuitLowerBounds

def eraseRedirect (n m p i : ℕ) : ℕ :=
  if i = n + m then p else if n + m < i then i - 1 else i

def eraseGate (n : ℕ) (C : Circuit) (m p : ℕ) : Circuit :=
  if m < C.gates.length then
    { gates := C.gates.take m ++
        (C.gates.drop (m + 1)).map (fun g => ⟨g.op, g.inputs.map (eraseRedirect n m p)⟩)
      output := eraseRedirect n m p C.output }
  else C

end PEqualNP.CircuitMoves

namespace Group4.Fanout.NoDeadWire

open PEqualNP.CircuitLowerBounds PEqualNP.CircuitMoves
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open OrderedBridge Finset

private def renamed (n m : ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (eraseRedirect n m 0)⟩

private theorem drop_gates (n m : ℕ) (C : Circuit) (hm : m < C.gates.length) :
    (eraseGate n C m 0).gates =
      C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m) := by
  unfold eraseGate
  rw [ite_eq_left hm]
  rfl

private theorem drop_size (n m : ℕ) (C : Circuit) (hm : m < C.gates.length) :
    (eraseGate n C m 0).size + 1 = C.size := by
  simp only [Circuit.size, drop_gates n m C hm, List.length_append, List.length_take,
    List.length_map, List.length_drop]
  omega

private theorem drop_mono (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
    (hc : Monotone2 C) : Monotone2 (eraseGate n C m 0) := by
  intro g hg
  rw [drop_gates n m C hm, List.mem_append, List.mem_map] at hg
  rcases hg with l | ⟨u, hu, rfl⟩
  · exact hc g (List.mem_of_mem_take l)
  · have h := hc u (List.mem_of_mem_drop hu)
    exact ⟨h.1, by simpa [renamed] using h.2⟩

private theorem read_append (w : List Bool) (b : Bool) (i : ℕ) :
    (w ++ [b]).getD i false =
      if i < w.length then w.getD i false else if i = w.length then b else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2
    simp
  · have : 1 ≤ i - w.length := by omega
    rw [List.getElem?_eq_none (by simpa using this)]
    rfl

private theorem unread_suffix (n m : ℕ) (gs : List Gate)
    (no : ∀ g ∈ gs, n + m ∉ g.inputs) (before after : List Bool)
    (lengths : before.length = after.length + 1) (loc : n + m ≤ after.length)
    (agree : ∀ i, i ≠ n + m → before.getD i false =
      after.getD (eraseRedirect n m 0 i) false) :
    ∀ i, i ≠ n + m → (run gs before).getD i false =
      (run (gs.map (renamed n m)) after).getD (eraseRedirect n m 0 i) false := by
  induction gs generalizing before after with
  | nil => exact agree
  | cons g gs ih =>
    let b := g.op.eval (g.inputs.map fun j => before.getD j false)
    let c := (renamed n m g).op.eval ((renamed n m g).inputs.map fun j => after.getD j false)
    change ∀ i, i ≠ n + m → (run gs (before ++ [b])).getD i false =
      (run (gs.map (renamed n m)) (after ++ [c])).getD (eraseRedirect n m 0 i) false
    apply ih (fun g hg => no g (List.mem_cons_of_mem _ hg)) _ _ (by simp [lengths])
      (by simp; omega)
    have bc : b = c := by
      simp only [b, c, renamed, List.map_map]
      congr 1
      exact List.map_congr_left fun j hj =>
        agree j (fun h => no g List.mem_cons_self (h ▸ hj))
    intro i hi
    have he := agree i hi
    have er : eraseRedirect n m 0 i = (if n + m < i then i - 1 else i) := by
      simp [eraseRedirect, hi]
    rw [read_append, read_append]
    by_cases early : i < before.length
    · have ee : eraseRedirect n m 0 i < after.length := by
        rw [er]
        split_ifs <;> omega
      simpa only [ite_eq_left early, ite_eq_left ee] using he
    · by_cases here : i = before.length
      · have ee : eraseRedirect n m 0 i = after.length := by
          rw [er]
          split_ifs <;> omega
        rw [ite_eq_right early, ite_eq_left here, ite_eq_right (by omega), ite_eq_left ee]
        exact bc
      · have ee : after.length < eraseRedirect n m 0 i := by
          rw [er]
          split_ifs <;> omega
        rw [ite_eq_right early, ite_eq_right here, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] :=
  List.getD_eq_getElem _ _ hj

private theorem drop_eval (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
    (ho : C.output ≠ n + m)
    (no : ∀ j < C.gates.length, n + m ∉ (gateAt C j).inputs)
    (xs : List Bool) (len : xs.length = n) :
    C.eval xs = (eraseGate n C m 0).eval xs := by
  let pre := C.gates.take m
  let gs := C.gates.drop (m + 1)
  let a := run pre xs
  let b := C.gates[m].op.eval (C.gates[m].inputs.map fun i => a.getD i false)
  have alen : a.length = n + m := by
    simp [a, pre, run_length, len, Nat.min_eq_left hm.le]
  have gc : C.gates = (pre ++ [C.gates[m]]) ++ gs := by
    simp [pre, gs]
  have old : run C.gates xs = run gs (a ++ [b]) := by
    rw [gc]
    have happ (l r : List Gate) : run (l ++ r) xs = run r (run l xs) := by
      simp [run, List.foldl_append]
    rw [happ, run_snoc]
  have new : run (eraseGate n C m 0).gates xs = run (gs.map (renamed n m)) a := by
    simp [drop_gates n m C hm, run, List.foldl_append, gs, a, pre]
  have out : (eraseGate n C m 0).output = eraseRedirect n m 0 C.output := by
    simp [eraseGate, hm]
  have noSuffix : ∀ g ∈ gs, n + m ∉ g.inputs := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
    have small : m + 1 + j < C.gates.length := by
      change j < (C.gates.drop (m + 1)).length at hj
      rw [List.length_drop] at hj
      omega
    have no' := no (m + 1 + j) small
    rw [gateAt_eq small] at no'
    simpa only [gs, List.getElem_drop] using no'
  have inputAgree : ∀ i, i ≠ n + m → (a ++ [b]).getD i false =
      a.getD (eraseRedirect n m 0 i) false := by
    intro i hi
    rw [read_append, alen]
    by_cases h : i < n + m
    · simp [h, hi, eraseRedirect, show ¬n + m < i by omega]
    · rw [ite_eq_right h, ite_eq_right hi, eraseRedirect, ite_eq_right hi, ite_eq_left (by omega)]
      exact (List.getD_eq_default _ _ (by omega)).symm
  change (run C.gates xs).getD C.output false =
    (run (eraseGate n C m 0).gates xs).getD (eraseGate n C m 0).output false
  rw [old, new, out]
  exact unread_suffix n m gs noSuffix _ _ (by simp) alen.ge inputAgree _ ho

private theorem drop_binary (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
    (shape : earlierBinary n C)
    (no : ∀ j < C.gates.length, n + m ∉ (gateAt C j).inputs) :
    earlierBinary n (eraseGate n C m 0) := by
  let D := eraseGate n C m 0
  have len : D.gates.length + 1 = C.gates.length := drop_size n m C hm
  have gs : D.gates = C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m) :=
    drop_gates n m C hm
  intro j hj
  change j < D.gates.length at hj
  by_cases pre : j < m
  · have old : j < C.gates.length := by omega
    have eq : gateAt D j = gateAt C j := by
      have all : j < (C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m)).length := by
        rwa [← gs]
      change D.gates.getD j ⟨.or, []⟩ = gateAt C j
      rw [gs, List.getD_eq_getElem _ _ all,
        List.getElem_append_left (by simpa [List.length_take, Nat.min_eq_left hm.le] using pre),
        List.getElem_take, gateAt_eq old]
    rw [eq]
    exact shape j old
  · have old : j + 1 < C.gates.length := by omega
    have eq : gateAt D j = renamed n m (gateAt C (j+1)) := by
      have after : (C.gates.take m).length ≤ j := by simp [List.length_take]; omega
      have all : j < (C.gates.take m ++ (C.gates.drop (m + 1)).map (renamed n m)).length := by
        rwa [← gs]
      change D.gates.getD j ⟨.or, []⟩ = renamed n m (gateAt C (j+1))
      rw [gs, List.getD_eq_getElem _ _ all, List.getElem_append_right after,
        List.getElem_map, List.getElem_drop, gateAt_eq old]
      congr 2
      simp only [List.length_take, Nat.min_eq_left hm.le]
      omega
    obtain ⟨a,b,hp,ha,hb,hab⟩ := shape (j+1) old
    have an : a ≠ n+m := fun e => no _ old (by simp [hp, ← e])
    have bn : b ≠ n+m := fun e => no _ old (by simp [hp, ← e])
    refine ⟨eraseRedirect n m 0 a,eraseRedirect n m 0 b,?_ ,?_ ,?_ ,?_⟩
    · change (gateAt D j).inputs = _
      rw [eq]
      change ((gateAt C (j+1)).inputs.map _) = _
      rw [hp]
      rfl
    · unfold eraseRedirect
      split_ifs <;> omega
    · unfold eraseRedirect
      split_ifs <;> omega
    · unfold eraseRedirect
      split_ifs <;> omega

theorem erase_unused_at {n : ℕ} {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary n C)
    (last : C.output + 1 = n + C.size) (m : ℕ) (bound : m < C.gates.length)
    (notOutput : C.output ≠ n + m)
    (unused : ∀ j < C.gates.length, n + m ∉ (gateAt C j).inputs) :
    ∃ D : Circuit, D.size + 1 = C.size ∧ Monotone2 D ∧ earlierBinary n D ∧
      D.output + 1 = n + D.size ∧ ∀ xs : List Bool, xs.length = n → C.eval xs = D.eval xs := by
  let D := eraseGate n C m 0
  have sizes : D.size + 1 = C.size := drop_size n m C bound
  have above : n + m < C.output := by
    change m < C.size at bound
    omega
  refine ⟨D, sizes, drop_mono n m C bound hm, drop_binary n m C bound hs unused, ?_, ?_⟩
  · have output : D.output = C.output - 1 := by
      simp [D, eraseGate, bound, eraseRedirect, notOutput, above]
    omega
  · exact drop_eval n m C bound notOutput unused

theorem erase_unused {C : Circuit} (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (last : C.output + 1 = 12 + C.size) (m : ℕ) (bound : m < C.gates.length)
    (notOutput : C.output ≠ 12 + m)
    (unused : ∀ j < C.gates.length, 12 + m ∉ (gateAt C j).inputs) :
    ∃ D : Circuit, D.size + 1 = C.size ∧ Monotone2 D ∧ earlierBinary 12 D ∧
      D.output + 1 = 12 + D.size ∧ ∀ xs : List Bool, xs.length = 12 → C.eval xs = D.eval xs :=
  erase_unused_at hm hs last m bound notOutput unused

private theorem run_ignores (gs : List Gate) (w : ℕ)
    (no : ∀ g ∈ gs, w ∉ g.inputs) (x y : List Bool)
    (lengths : x.length = y.length)
    (agree : ∀ j, j ≠ w → x.getD j false = y.getD j false) :
    ∀ j, j ≠ w → (run gs x).getD j false = (run gs y).getD j false := by
  induction gs generalizing x y with
  | nil => exact agree
  | cons g gs ih =>
    let a := g.op.eval (g.inputs.map fun j => x.getD j false)
    let b := g.op.eval (g.inputs.map fun j => y.getD j false)
    have same : a = b := congrArg g.op.eval (List.map_congr_left fun j hj =>
      agree j (fun eq => no g List.mem_cons_self (eq ▸ hj)))
    change ∀ j, j ≠ w → (run gs (x ++ [a])).getD j false =
      (run gs (y ++ [b])).getD j false
    apply ih (fun g hg => no g (List.mem_cons_of_mem _ hg)) _ _ (by simp [lengths])
    intro j ne
    rw [read_append, read_append, lengths, same]
    split_ifs <;> first | exact agree j ne | rfl

theorem unread_input_eval {n : ℕ} {C : Circuit} {i : Fin n}
    (out : C.output ≠ i.val)
    (no : ∀ j < C.gates.length, i.val ∉ (gateAt C j).inputs)
    {x y : Fin n → Bool} (agree : ∀ j, j ≠ i → x j = y j) :
    C.eval (List.ofFn x) = C.eval (List.ofFn y) := by
  have noGate : ∀ g ∈ C.gates, i.val ∉ g.inputs := by
    intro g hg
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg
    simpa only [gateAt_eq hj] using no j hj
  have same : ∀ j, j ≠ i.val →
      (List.ofFn x).getD j false = (List.ofFn y).getD j false := by
    intro j ne
    by_cases small : j < n
    · have hx : j < (List.ofFn x).length := by simpa using small
      have hy : j < (List.ofFn y).length := by simpa using small
      rw [List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy,
        List.getElem_ofFn, List.getElem_ofFn]
      exact agree ⟨j,small⟩ (fun eq => ne (congrArg Fin.val eq))
    · rw [List.getD_eq_default _ _ (by simp; omega),
        List.getD_eq_default _ _ (by simp; omega)]
  exact run_ignores C.gates i.val noGate _ _ (by simp) same _ out

theorem all_used_of_minimal {n : ℕ} {C : Circuit} {P : Circuit → Prop}
    (hm : Monotone2 C) (hs : earlierBinary n C)
    (last : C.output + 1 = n + C.size)
    (inUse : ∀ w < n, w ≠ C.output → w ≠ 10 → ∃ j < C.gates.length, w ∈ (gateAt C j).inputs)
    (preserve : ∀ D : Circuit, (∀ xs : List Bool, xs.length = n → C.eval xs = D.eval xs) → P D)
    (minimal : ∀ D : Circuit, Monotone2 D → earlierBinary n D →
      D.output + 1 = n + D.size → P D → C.size ≤ D.size) :
    ∀ w < n + C.size, w ≠ C.output → w ≠ 10 → ∃ j < C.gates.length, w ∈ (gateAt C j).inputs := by
  intro w hw hne hsp
  by_cases h : w < n
  · exact inUse w h hne hsp
  · by_contra! no
    let m := w-n
    have eq : n+m=w := by dsimp [m]; omega
    have small : m < C.gates.length := by change m < C.size; omega
    obtain ⟨D, ds, dm, db, dl, same⟩ :=
      erase_unused_at hm hs last m small (by omega) (by simpa [eq] using no)
    have mc := minimal D dm db dl (preserve D same)
    omega

private theorem value_ignore {N : ℕ} (D : OrderedCircuit N) {v : Fin N}
    (no : ∀ t, v ∉ D.parents t) {P Q : Finset (Fin N)}
    (same : ∀ w, w ≠ v → (w ∈ P ↔ w ∈ Q)) :
    ∀ w, w ≠ v → D.value P w = D.value Q w := by
  intro w
  induction w using (measure (fun v : Fin N => v.val)).wf.induction with
  | h w ih =>
    intro ne
    by_cases h : w ∈ D.input
    · rw [D.inputValue _ _ h, D.inputValue _ _ h, decide_eq_decide]
      exact same w ne
    · apply D.gate_congr h
      intro u hu
      exact ih u (D.earlier hu) (fun e => no w (e ▸ hu))

private theorem raw_mem {C : Circuit} {hm : Monotone2 C} {hs : earlierBinary 12 C}
    (w : Wire 12 C) (small : w.val < 12) : w ∈ (toOrdered 12 C hm hs).input := by
  change w ∈ Finset.univ.filter (fun t : Wire 12 C => t.val < 12)
  simp [small]

private theorem physical_parent {C : Circuit} {hm : Monotone2 C} {hs : earlierBinary 12 C}
    {w t : Wire 12 C} (h : w ∈ (toOrdered 12 C hm hs).parents t) :
    w.val ∈ (gateAt C (t.val - 12)).inputs := by
  change w ∈ (if t.val < 12 then ∅
    else Finset.univ.filter (fun v : Wire 12 C => v.val ∈ (gateAt C (t.val - 12)).inputs)) at h
  split at h
  · simp at h
  · simpa using h

private theorem every_input {A : Fin 6 → Fin 6 → Bool} {C : Circuit}
    (hm : Monotone2 C) (hs : earlierBinary 12 C)
    (ho : C.output < 12 + C.size)
    (rep : Represents A C)
    (rowOff : ∀ r, ∃ c, A r c = false) (colOff : ∀ c, ∃ r, A r c = false)
    (rowOn : ∀ r : Fin 6, r.val ≠ 10 → ∃ c, A r c = true) (colOn : ∀ c : Fin 6, 6 + c.val ≠ 10 → ∃ r, A r c = true)
    (w : ℕ) (small : w < 12) (wo : w ≠ C.output) (good : w ≠ 10) :
    ∃ j < C.gates.length, w ∈ (gateAt C j).inputs := by
  let D := toOrdered 12 C hm hs
  let v : Wire 12 C := ⟨w,by omega⟩
  let o : Wire 12 C := ⟨C.output,ho⟩
  have ne : o ≠ v := fun e => wo (congrArg Fin.val e).symm
  have one := output_singleton_false hm hs ho rep rowOff colOff
  by_contra! hn
  have no : ∀ t, v ∉ D.parents t := by
    intro t hit
    have ht : ¬ t.val < 12 := by
      intro h
      rw [D.inputParents _ (raw_mem t h)] at hit
      simp at hit
    have hit' := physical_parent (hm := hm) (hs := hs) hit
    have lim := t.isLt
    change t.val < 12 + C.gates.length at lim
    exact hn _ (by omega) hit'
  have compare (a b : Wire 12 C) (h1 : v = a) :
      D.value {a,b} o = D.value {b} o := by
    apply value_ignore D no _ o ne
    intro u hu
    have ux : u ≠ a := fun eq => hu (eq.trans h1.symm)
    simp [ux]
  by_cases r : w < 6
  · let i : Fin 6 := ⟨w,r⟩
    obtain ⟨j,yes⟩ := rowOn i (by exact good)
    have val := output_on_pair hm hs ho i j
    rw [rep,yes] at val
    have sing := one (colLift C j) (raw_mem _ (by simp [colLift,inputLift]; omega))
    have same := compare (rowLift C i) (colLift C j) (Fin.ext rfl)
    exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)
  · let j : Fin 6 := ⟨w-6,by omega⟩
    obtain ⟨i,yes⟩ := colOn j (by dsimp [j]; omega)
    have val := output_on_pair hm hs ho i j
    rw [rep,yes] at val
    have sing := one (rowLift C i) (raw_mem _ (by simp [rowLift,inputLift]; omega))
    have e : v = colLift C j := Fin.ext (by simp [v,colLift,inputLift,j]; omega)
    have same := compare (colLift C j) (rowLift C i) e
    have perm : ({colLift C j, rowLift C i} : Finset (Wire 12 C)) =
        {rowLift C i, colLift C j} := by rw [Finset.pair_comm]
    rw [perm] at same
    exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)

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
    S.excess + (N - 1) ≤ 2 * (N - D.input.card) + 1 := by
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
  have hs : (∑ x ∈ nonoutput, (D.outdeg x - 1)) + nonoutput.card ≤
      (∑ x ∈ nonoutput, D.outdeg x) + 1 := by
    calc
      _ ≤ ∑ x ∈ nonoutput, (D.outdeg x + if x = S.spare then 1 else 0) := by
        rw [card_eq_sum_ones nonoutput, ← sum_add_distrib]
        apply sum_le_sum
        intro w hw
        by_cases h : w = S.spare
        · simp only [h, if_true]; omega
        · have pos := S.everyWireUsed w (ne_of_mem_erase hw) h
          simp only [if_neg h]; omega
      _ ≤ _ := by
        rw [sum_add_distrib]
        simp only [sum_ite_eq', Pi.one_apply]
        split <;> omega
  have hnon : nonoutput.card = N - 1 := by simp [nonoutput]
  unfold excess
  rw [←hrem1, ←hnon, ←totalOut, ←hrem2]
  exact hs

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

def consume (bits : List Bool) (p chosen : Nat) : Nat :=
  match bits with
  | [] => chosen
  | use :: rest => consume rest (p+1) (if use then chosen ||| (1 <<< p) else chosen)

def validSteps (g bad : Graph) (bits : List Bool) (p chosen : Nat) : Prop :=
  match bits with
  | [] => True
  | use :: rest =>
    if use then
      canAdd g bad p chosen = true ∧ validSteps g bad rest (p+1) (chosen ||| (1 <<< p))
    else validSteps g bad rest (p+1) chosen

theorem grow_complete (g bad : Graph) (bits : List Bool) (p chosen skip : Nat)
    (budget : bits.count false ≤ skip)
    (follows : validSteps g bad bits p chosen) :
    consume bits p chosen ∈ grow g bad bits.length p skip chosen := by
  induction bits generalizing p chosen skip with
  | nil => simp [consume, grow]
  | cons x xs ih =>
    cases x
    · have positive : skip ≠ 0 := by simp at budget; omega
      simp only [List.count_cons_self, List.length_cons] at budget ⊢
      simp only [consume, grow, Bool.false_eq_true, ↓reduceIte, if_neg positive]
      apply List.mem_append_right
      apply ih
      · omega
      · simpa [validSteps] using follows
    · have h : canAdd g bad p chosen = true ∧
          validSteps g bad xs (p+1) (chosen ||| (1 <<< p)) := by
        simpa [validSteps] using follows
      simp only [List.count_cons, Bool.false_eq_true, beq_false, List.length_cons] at budget ⊢
      simp only [consume, grow, ↓reduceIte, if_pos h.1]
      apply List.mem_append_left
      apply ih
      · simpa using budget
      · exact h.2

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

def selectedIndices : Nat → List Bool → List Nat
  | _, [] => []
  | p, b::bs => if b then p :: selectedIndices (p+1) bs else selectedIndices (p+1) bs

theorem maskOf_append (a b : List Nat) : maskOf (a++b) = maskOf a ||| maskOf b := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [maskOf_bit]

theorem maskOf_singleton (p : Nat) : maskOf [p] = 1 <<< p := by
  simp [maskOf]

theorem mask_append_single (l : List Nat) (p : Nat) : maskOf (l++[p]) = maskOf l ||| (1 <<< p) := by
  rw [maskOf_append,maskOf_singleton]

theorem consume_selected (bits : List Bool) (p : Nat) (prior : List Nat) :
    consume bits p (maskOf prior) = maskOf (prior ++ selectedIndices p bits) := by
  induction bits generalizing p prior with
  | nil => simp [consume,selectedIndices]
  | cons b tail ih =>
    cases b
    · simp [consume,selectedIndices,ih]
    · simp only [consume,selectedIndices,ite_true,← mask_append_single,ih]
      rw [List.append_assoc]
      rfl

theorem valid_selected_steps (g bad : Graph) (bits : List Bool) (p : Nat) (prior : List Nat)
    (R : Nat → Prop) (prev : ∀ q ∈ prior, q < p ∧ R q)
    (future : ∀ q ∈ selectedIndices p bits, R q)
    (can : ∀ r, R r → ∀ known : List Nat, (∀ q ∈ known, q < r ∧ R q) →
      canAdd g bad r (maskOf known) = true) :
    validSteps g bad bits p (maskOf prior) := by
  induction bits generalizing p prior with
  | nil => trivial
  | cons b tail ih =>
    cases b
    · change validSteps g bad tail (p+1) (maskOf prior)
      apply ih
      · intro q hq
        obtain ⟨hq',hRq⟩ := prev q hq
        exact ⟨by omega,hRq⟩
      · exact future
    · change canAdd g bad p (maskOf prior) = true ∧
        validSteps g bad tail (p+1) (maskOf prior ||| (1 <<< p))
      have hp : R p := future p (by simp [selectedIndices])
      refine ⟨can p hp prior prev,?_⟩
      rw [← mask_append_single]
      apply ih
      · intro q hq
        rcases List.mem_append.mp hq with h | h
        · obtain ⟨h0,hR⟩ := prev q h
          exact ⟨by omega,hR⟩
        · obtain rfl := List.mem_singleton.mp h
          exact ⟨Nat.lt_succ_self _,hp⟩
      · exact fun q hq => future q (by simp [selectedIndices,hq])

theorem grow_of_selected (g bad : Graph) (bits : List Bool) (cap : Nat)
    (R : Nat → Prop) (budget : bits.count false ≤ cap)
    (future : ∀ q ∈ selectedIndices 0 bits, R q)
    (can : ∀ p, R p → ∀ prior : List Nat, (∀ q ∈ prior, q < p ∧ R q) →
      canAdd g bad p (maskOf prior) = true) :
    maskOf (selectedIndices 0 bits) ∈ grow g bad bits.length 0 cap 0 := by
  have steps := valid_selected_steps g bad bits 0 [] R (by simp) future can
  have yes := grow_complete g bad bits 0 (maskOf []) cap budget steps
  rw [consume_selected] at yes
  simpa [maskOf] using yes

theorem selectedIndices_filter (p count : Nat) (f : Nat → Bool) :
    selectedIndices p ((List.range' p count).map f) = (List.range' p count).filter f := by
  induction count generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [List.range', List.map_cons, List.filter_cons]
    by_cases h : f p = true <;> simp [selectedIndices,h,ih]

theorem branch_count_false (n u : Nat) :
    ((List.range n).map u.testBit).count false = countBits n (full n ^^^ u) := by
  simp only [List.count_eq_countP,List.countP_map,countBits]
  apply List.countP_congr
  intro j hj
  have lt := List.mem_range.mp hj
  have fullBit : (full n).testBit j = true := by simp [full,Nat.shiftLeft_eq,lt]
  rw [Nat.testBit_xor,fullBit,Bool.true_xor]
  change (u.testBit j == false) = true ↔ (!u.testBit j) = true
  cases u.testBit j <;> decide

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
  let n := g.length
  let bs := (List.range n).map u.testBit
  have hselected : selectedIndices 0 bs = members n u := by
    simp only [bs,members,List.range_eq_range']
    exact selectedIndices_filter 0 n u.testBit
  have hfuel : bs.count false ≤ cap := by
    exact (branch_count_false n u).trans_le budget
  have selection : ∀ q ∈ selectedIndices 0 bs, q<n ∧ u.testBit q = true := by
    intro q hq
    rw [hselected] at hq
    exact members_mem.mp hq
  have h := grow_of_selected g (conflictMasks g z) bs cap
    (fun q => q<n ∧ u.testBit q = true) hfuel selection
    (fun p hp known prev => can p hp.1 hp.2 known prev)
  have length : bs.length = g.length := by simp [bs,n]
  rw [hselected,maskOf_members outside,length] at h
  exact List.mem_filter.mpr ⟨h,payment⟩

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
  classWire_not_spare : ∀ q, classWire q ≠ S.spare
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

set_option maxHeartbeats 1500000 in
theorem actual_passing {cap : Nat} (bound : S.excess ≤ cap) :
    K.unbranchMask ∈ passingFast K.actualGraph (complement K.actualGraph) cap := by
  apply K.passing_of_arcs K.graph_length _ _ _ bound (K.actual_pays bound)
  · intro v j hj
    rw [K.graph_length] at hj
    exact K.graph_off_scope v j hj
  · intro v w h
    exact (K.graph_bit v w).mp h
  · intro v w h
    exact (K.complement_graph_bit v w).mp h

end Numbered

end Group4.Fanout

namespace Target

open Group4.Fanout
open Group4.Finite (Matching Graph locate arcMasks neighborhoods arcs_testBit
  arc passingFast conflictMasks pays_relax complement)
open Finset

def certificateCap : Nat := 5

def table : Nat := 505891685

def bitEdge (r c : Nat) : Bool := table.testBit (5*r+c)

def rowRange : List Nat := List.range 6

def colRange : List Nat := List.range 5

def range12 : List Nat := List.range 11

def matchingExtension (m : Matching) (r c : Nat) : Bool :=
  !bitEdge r c && m.all (fun (p,q) => c != q && (bitEdge p c == bitEdge r q))

def matchingsFrom : Nat → Nat → Matching → List Matching
  | 0, _, m => [m]
  | k+1, r, m =>
    matchingsFrom k (r+1) m ++ colRange.flatMap (fun c =>
      if matchingExtension m r c then matchingsFrom k (r+1) (m ++ [(r,c)]) else [])

def matchings : List Matching := matchingsFrom 6 0 []

def classes (m : Matching) : List Nat :=
  let paired := m.map (fun (i,j) => (1 <<< i) ||| (1 <<< (6+j)))
  let used := paired.foldl (· ||| ·) 0
  paired ++ ((range12.filter (fun r => !used.testBit r)).map (fun r => 1 <<< r))

def forcedArcs (m : Matching) (label : Bool) : List (Nat × Nat) :=
  let reps := classes m
  rowRange.flatMap (fun r => colRange.filterMap (fun c =>
    if bitEdge r c == label then some (locate reps r,locate reps (6+c)) else none))

def forcedGraph (m : Matching) (label : Bool) : Graph :=
  arcMasks (classes m).length (forcedArcs m label)

def possible (cap : Nat) : List Matching :=
  matchings.filter fun m => !(passingFast (forcedGraph m true) (forcedGraph m false) cap).isEmpty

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

theorem allMatchings {pairs : Matching} (valid : ready 0 6 [] pairs) : pairs ∈ matchings := by
  simpa [matchings] using matchingsFrom_complete 6 0 [] pairs valid

def representativeIndex (m : Matching) (q : Nat) : Nat :=
  (range12.find? (fun x => locate (classes m) x == q)).getD 0

def listedTogether (m : Matching) (v w : Nat) : Bool :=
  v == w || m.any fun p => (v == p.1 && w == 6+p.2) || (w == p.1 && v == 6+p.2)

private def classCheck (m : Matching) : Bool :=
  (range12.all fun v => decide (locate (classes m) v < (classes m).length)) &&
  (range12.all fun v => range12.all fun w =>
    (locate (classes m) v == locate (classes m) w) == listedTogether m v w) &&
  ((List.range (classes m).length).all fun q =>
    decide (representativeIndex m q < 11) &&
      (locate (classes m) (representativeIndex m q) == q))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem classes_certified : matchings.all classCheck = true := by
  decide +kernel

private theorem checked {m : Matching} (hm : m ∈ matchings) : classCheck m = true :=
  List.all_eq_true.mp classes_certified m hm

theorem class_index_lt {m : Matching} (hm : m ∈ matchings) {v : Nat} (hv : v < 11) :
    locate (classes m) v < (classes m).length := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked hm)).1).1
  exact of_decide_eq_true (List.all_eq_true.mp h v (List.mem_range.mpr hv))

theorem class_index_eq {m : Matching} (hm : m ∈ matchings) {v w : Nat}
    (hv : v < 11) (hw : w < 11) :
    locate (classes m) v = locate (classes m) w ↔
      v = w ∨ ∃ p ∈ m, (v = p.1 ∧ w = 6+p.2) ∨ (w = p.1 ∧ v = 6+p.2) := by
  have h₁ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked hm)).1).2
  have h₂ := List.all_eq_true.mp (List.all_eq_true.mp h₁ v (List.mem_range.mpr hv)) w
    (List.mem_range.mpr hw)
  have h := beq_iff_eq.mp h₂
  calc
    _ ↔ ((locate (classes m) v == locate (classes m) w) = true) := beq_iff_eq.symm
    _ ↔ _ := by rw [h]; simp [listedTogether, Bool.and_eq_true]

theorem representative_index_spec {m : Matching} (hm : m ∈ matchings) {q : Nat}
    (hq : q < (classes m).length) :
    representativeIndex m q < 11 ∧ locate (classes m) (representativeIndex m q) = q := by
  have h₁ := (Bool.and_eq_true_iff.mp (checked hm)).2
  have h₂ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₁ q (List.mem_range.mpr hq))
  exact ⟨of_decide_eq_true h₂.1, beq_iff_eq.mp h₂.2⟩

theorem forcedArcs_mem {m : Matching} {label : Bool} {a b : Nat} :
    (a,b) ∈ forcedArcs m label ↔ ∃ r < 6, ∃ c < 5, bitEdge r c = label ∧
      locate (classes m) r = a ∧ locate (classes m) (6+c) = b := by
  unfold forcedArcs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r,hr,hm⟩
    obtain ⟨c,hc,he⟩ := List.mem_filterMap.mp hm
    have rr := List.mem_range.mp hr
    have cc := List.mem_range.mp hc
    by_cases h : bitEdge r c = label
    · have ec : locate (classes m) r = a ∧ locate (classes m) (6+c) = b := by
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
    have idx : locate (classes m) (6+c) < (classes m).length :=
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

noncomputable def mateInEnds (left : Fin 6 → α) (right : Fin 5 → α) (r : Fin 6) : Option (Fin 5) := by
  classical
  exact if h : ∃ c, left r = right c then some (Classical.choose h) else none

private noncomputable def entryFromEnds (left : Fin 6 → α) (right : Fin 5 → α) (r : Fin 6) : Option (Nat × Nat) :=
  (mateInEnds left right r).map fun c => (r.val,c.val)

noncomputable def matchingFromEnds (left : Fin 6 → α) (right : Fin 5 → α) : Matching :=
  (List.finRange 6).filterMap (entryFromEnds left right)

private theorem mate_sound {left : Fin 6 → α} {right : Fin 5 → α} {r c}
    (h : mateInEnds left right r = some c) : left r = right c := by
  unfold mateInEnds at h
  split_ifs at h with has
  · have eq := Option.some.inj h
    rw [←eq]
    exact Classical.choose_spec has

private theorem mate_complete {left : Fin 6 → α} {right : Fin 5 → α} {r c}
    (inj : Function.Injective right) (eq : left r = right c) :
    mateInEnds left right r = some c := by
  have has : ∃ c', left r = right c' := ⟨c,eq⟩
  unfold mateInEnds
  rw [dif_pos has]
  exact congrArg some (inj ((Classical.choose_spec has).symm.trans eq))

private theorem entry_sound {left : Fin 6 → α} {right : Fin 5 → α} {r p}
    (h : entryFromEnds left right r = some p) :
    ∃ c : Fin 5, p = (r.val,c.val) ∧ left r = right c := by
  cases eq : mateInEnds left right r with
  | none => simp [entryFromEnds, eq] at h
  | some c =>
    have pe : (r.val,c.val) = p := by simpa [entryFromEnds, eq] using h
    exact ⟨c,pe.symm,mate_sound eq⟩

theorem matching_mem_iff {left : Fin 6 → α} {right : Fin 5 → α} (inj : Function.Injective right)
    (r : Fin 6) (c : Fin 5) : (r.val,c.val) ∈ matchingFromEnds left right ↔ left r = right c := by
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

theorem matching_ready {left : Fin 6 → α} {right : Fin 5 → α}
    (rowInj : Function.Injective left)
    (zero : ∀ r c, left r = right c → bitEdge r.val c.val = false)
    (cross : ∀ r r' c c', left r = right c → left r' = right c' →
      bitEdge r.val c'.val = bitEdge r'.val c.val) :
    ready 0 6 [] (matchingFromEnds left right) := by
  refine ⟨?_,?_,by simp⟩
  · intro p hp
    obtain ⟨r,_,ok⟩ := List.mem_filterMap.mp hp
    obtain ⟨c,rfl,eq⟩ := entry_sound ok
    exact ⟨Nat.zero_le _, by simpa using r.isLt, c.isLt, zero _ _ eq⟩
  · unfold matchingFromEnds
    refine List.Pairwise.filterMap _ ?_ (List.pairwise_lt_finRange 6)
    intro r r' strict p hp p' hp'
    obtain ⟨c,rfl,eq⟩ := entry_sound hp
    obtain ⟨c',rfl,eq'⟩ := entry_sound hp'
    refine ⟨strict,?_,cross _ _ _ _ eq eq'⟩
    intro same
    have hh : c' = c := Fin.ext same
    have rr := rowInj (eq.trans ((congrArg right hh.symm).trans eq'.symm))
    exact (ne_of_lt strict) rr

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
variable {left : Fin 6 → Fin N} {right : Fin 5 → Fin N}
variable (leftInput : ∀ r, left r ∈ D.input) (rightInput : ∀ c, right c ∈ D.input)
variable (agreesPairs : ∀ r c, S.Adj (left r) (right c) ↔ bitEdge r.val c.val = true)

private theorem rows_distinct :
    ∀ r r' : Fin 6, r ≠ r' → ∃ c : Fin 5, bitEdge r.val c.val ≠ bitEdge r'.val c.val := by
  decide +kernel

private theorem cols_distinct :
    ∀ c c' : Fin 5, c ≠ c' → ∃ r : Fin 6, bitEdge r.val c.val ≠ bitEdge r.val c'.val := by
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
theorem end_match_zero (r : Fin 6) (c : Fin 5) (eq : D.endWire (left r) = D.endWire (right c)) :
    bitEdge r.val c.val = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact S.pos_distinct_ends (leftInput r) (rightInput c) ((agreesPairs r c).mpr yes) eq

include leftInput rightInput agreesPairs in
theorem end_match_cross (r r' : Fin 6) (c c' : Fin 5)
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
theorem ends_ready : ready 0 6 [] (matchingFromEnds (D.endWire ∘ left) (D.endWire ∘ right)) :=
  matching_ready (end_rows_injective S leftInput agreesPairs)
    (end_match_zero S leftInput rightInput agreesPairs)
    (end_match_cross S leftInput rightInput agreesPairs)

include rightInput agreesPairs in
theorem end_matching_mem (r : Fin 6) (c : Fin 5) :
    (r.val,c.val) ∈ matchingFromEnds (D.endWire ∘ left) (D.endWire ∘ right) ↔
      D.endWire (left r) = D.endWire (right c) :=
  matching_mem_iff (end_cols_injective S rightInput agreesPairs) r c

end EndMatching

structure Realization {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) where
  wire : Fin 11 → Fin N
  wire_input : ∀ v, wire v ∈ D.input
  wire_not_spare : ∀ v, wire v ≠ S.spare
  table_agreement : ∀ (r : Fin 6) (c : Fin 5),
    S.Adj (wire (Fin.castAdd 5 r)) (wire (Fin.natAdd 6 c)) ↔ bitEdge r.val c.val = true

namespace Realization

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

abbrev row (r : Fin 6) : Fin N := K.wire (Fin.castAdd 5 r)
abbrev col (c : Fin 5) : Fin N := K.wire (Fin.natAdd 6 c)

noncomputable def matching : Matching :=
  matchingFromEnds (D.endWire ∘ K.row) (D.endWire ∘ K.col)

theorem matching_ready : ready 0 6 [] K.matching :=
  ends_ready S (fun r => K.wire_input _) (fun c => K.wire_input _) K.table_agreement

theorem matching_mem (r : Fin 6) (c : Fin 5) :
    (r.val,c.val) ∈ K.matching ↔ D.endWire (K.row r) = D.endWire (K.col c) :=
  end_matching_mem S (fun c => K.wire_input _) K.table_agreement r c

theorem endpoints_rows_injective : Function.Injective (D.endWire ∘ K.row) :=
  end_rows_injective S (fun r => K.wire_input _) K.table_agreement

theorem endpoints_cols_injective : Function.Injective (D.endWire ∘ K.col) :=
  end_cols_injective S (fun r => K.wire_input _) K.table_agreement

theorem matching_listed : K.matching ∈ matchings := allMatchings K.matching_ready

private theorem row_of_raw (v : Fin 11) (hv : v.val < 6) :
    v = Fin.castAdd 5 (⟨v.val,hv⟩ : Fin 6) := Fin.ext rfl

private theorem col_of_raw (v : Fin 11) (hv : ¬ v.val < 6) :
    v = Fin.natAdd 6 (⟨v.val-6,by have := v.isLt; omega⟩ : Fin 5) := by
  apply Fin.ext
  simp
  omega

theorem endpoints_same_raw_iff (v w : Fin 11) :
    D.endWire (K.wire v) = D.endWire (K.wire w) ↔
      v = w ∨ ∃ p ∈ K.matching,
        (v.val = p.1 ∧ w.val = 6+p.2) ∨ (w.val = p.1 ∧ v.val = 6+p.2) := by
  constructor
  · intro eq
    by_cases vR : v.val < 6 <;> by_cases wR : w.val < 6
    · left
      rw [row_of_raw v vR, row_of_raw w wR] at eq
      apply Fin.ext
      exact congrArg (fun q : Fin 6 => q.val) (K.endpoints_rows_injective eq)
    · right
      rw [row_of_raw v vR, col_of_raw w wR] at eq
      have hw := w.isLt
      have yes := (K.matching_mem ⟨v.val,vR⟩ ⟨w.val-6,by omega⟩).mpr eq
      exact ⟨(v.val,w.val-6),yes,Or.inl ⟨rfl,by omega⟩⟩
    · right
      rw [col_of_raw v vR, row_of_raw w wR] at eq
      have hv := v.isLt
      have yes := (K.matching_mem ⟨w.val,wR⟩ ⟨v.val-6,by omega⟩).mpr eq.symm
      exact ⟨(w.val,v.val-6),yes,Or.inr ⟨rfl,by omega⟩⟩
    · left
      rw [col_of_raw v vR, col_of_raw w wR] at eq
      have h : v.val - 6 = w.val - 6 := congrArg Fin.val (K.endpoints_cols_injective eq)
      exact Fin.ext (by omega)
  · rintro (rfl | ⟨p,hp,hpair⟩)
    · rfl
    · obtain ⟨_,pr,pc,_⟩ := K.matching_ready.1 p hp
      let r : Fin 6 := ⟨p.1, by simpa using pr⟩
      let c : Fin 5 := ⟨p.2, pc⟩
      have same := (K.matching_mem r c).mp hp
      rcases hpair with ⟨rv,wv⟩ | ⟨wv,rv⟩
      · have eq1 : v = Fin.castAdd 5 r := Fin.ext rv
        have eq2 : w = Fin.natAdd 6 c := Fin.ext (by simpa [c,Nat.add_comm] using wv)
        simpa only [eq1,eq2] using same
      · have eq1 : w = Fin.castAdd 5 r := Fin.ext wv
        have eq2 : v = Fin.natAdd 6 c := Fin.ext (by simpa [c,Nat.add_comm] using rv)
        simpa only [eq1,eq2] using same.symm

theorem endpoints_class_eq (v w : Fin 11) :
    D.endWire (K.wire v) = D.endWire (K.wire w) ↔
      locate (classes K.matching) v.val = locate (classes K.matching) w.val := by
  rw [K.endpoints_same_raw_iff, class_index_eq K.matching_listed v.isLt w.isLt]
  simp only [Fin.ext_iff]

abbrev Class := Fin (classes K.matching).length

noncomputable def classIndex (v : Fin 11) : K.Class :=
  ⟨locate (classes K.matching) v.val, class_index_lt K.matching_listed v.isLt⟩

noncomputable def classRaw (q : K.Class) : Fin 11 :=
  ⟨representativeIndex K.matching q.val,
    (representative_index_spec K.matching_listed q.isLt).1⟩

theorem classIndex_raw (q : K.Class) : K.classIndex (K.classRaw q) = q :=
  Fin.ext (representative_index_spec K.matching_listed q.isLt).2

theorem classRaw_end (v : Fin 11) :
    D.endWire (K.wire (K.classRaw (K.classIndex v))) = D.endWire (K.wire v) := by
  apply (K.endpoints_class_eq _ _).mpr
  exact congrArg Fin.val (K.classIndex_raw (K.classIndex v))

noncomputable def numbered : Numbered S (classes K.matching).length where
  classWire q := K.wire (K.classRaw q)
  classWire_raw q := K.wire_input (K.classRaw q)
  classWire_not_spare q := K.wire_not_spare (K.classRaw q)
  classWire_end_injective := by
    intro p q eq
    have same := (K.endpoints_class_eq _ _).mp eq
    have idx : K.classIndex (K.classRaw p) = K.classIndex (K.classRaw q) := Fin.ext same
    rwa [K.classIndex_raw, K.classIndex_raw] at idx

theorem class_adj_on_original (v w : Fin 11) :
    K.numbered.classAdj (K.classIndex v) (K.classIndex w) ↔
      S.Adj (K.wire v) (K.wire w) := by
  have first := S.same_end_twins (K.numbered.classWire_raw _) (K.wire_input v) (K.classRaw_end v)
    (K.numbered.classWire (K.classIndex w))
  have second := S.same_end_twins (K.numbered.classWire_raw _) (K.wire_input w) (K.classRaw_end w)
    (K.wire v)
  exact first.trans ⟨fun h => S.adj_symm (second.mp (S.adj_symm h)),
    fun h => S.adj_symm (second.mpr (S.adj_symm h))⟩

theorem graph_sample_bit (r : Fin 6) (c : Fin 5) :
    (neighborhoods K.numbered.actualGraph (K.classIndex (Fin.castAdd 5 r)).val).testBit
        (K.classIndex (Fin.natAdd 6 c)).val = bitEdge r.val c.val := by
  apply Bool.eq_iff_iff.mpr
  rw [K.numbered.graph_bit]
  exact (K.class_adj_on_original _ _).trans (K.table_agreement r c)

theorem forced_arc_correct {label : Bool} {v w : K.Class}
    (h : (neighborhoods (forcedGraph K.matching label) v.val).testBit w.val = true) :
    (neighborhoods K.numbered.actualGraph v.val).testBit w.val = label := by
  obtain ⟨e,he,side⟩ := (arcs_testBit (forcedArcs K.matching label) v.isLt).mp h
  rcases e with ⟨a,b⟩
  obtain ⟨r,hr,c,hc,entry,ea,eb⟩ := forcedArcs_mem.mp he
  let rr : Fin 6 := ⟨r,hr⟩
  let cc : Fin 5 := ⟨c,hc⟩
  have aidx : (K.classIndex (Fin.castAdd 5 rr)).val = a := ea
  have bidx : (K.classIndex (Fin.natAdd 6 cc)).val = b := eb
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

end Target

namespace Target

open Group4.Fanout OrderedCircuit
open Group4.Finite

def Extends {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Numbered S n)
    (g z : Graph) : Prop :=
  g.length = n ∧ z.length = n ∧
  (∀ i j, arc g i j = true → arc K.actualGraph i j = true) ∧
  (∀ i j, arc z i j = true → arc (complement K.actualGraph) i j = true)

section PartialGraph

variable {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse} {K : Numbered S n}
variable {g z : Graph}

theorem Extends.on (fit : Extends K g z) (v w : Fin n) (hit : arc g v.val w.val = true) :
    K.classAdj v w :=
  (K.graph_bit v w).mp (fit.2.2.1 _ _ hit)

theorem Extends.off (fit : Extends K g z) (v w : Fin n) (hit : arc z v.val w.val = true) :
    ¬ K.classAdj v w :=
  (K.complement_graph_bit v w).mp (fit.2.2.2 _ _ hit)

theorem Extends.outside (fit : Extends K g z) (v : Fin n) (j : Nat) (hj : g.length ≤ j) :
    arc g v.val j = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have h := fit.2.2.1 _ _ hit
  have out := K.graph_off_scope v j (fit.1 ▸ hj)
  rw [show arc K.actualGraph v.val j = false from out] at h
  contradiction

theorem Extends.payment (fit : Extends K g z) {cap : Nat} (bound : S.excess ≤ cap) :
    pays g z K.unbranchMask cap = true :=
  pays_relax (fit.1.trans K.graph_length.symm) fit.2.2.1 fit.2.2.2 (K.actual_pays bound)

private theorem classExit_unique (K : Numbered S n) {v w r : Fin n}
    (hv : ¬ S.Branch (K.classWire v)) (hw : ¬ S.Branch (K.classWire w))
    (hr : ¬ S.Branch (K.classWire r)) (hvw : K.classAdj v w) (hvr : K.classAdj v r) :
    w = r := by
  obtain ⟨_, vg⟩ := S.find_and_exit (K.classWire_raw v) hv (K.classWire_raw w) hvw
  obtain ⟨_, wg⟩ := S.find_and_exit (K.classWire_raw w) hw (K.classWire_raw v) (S.adj_symm hvw)
  obtain ⟨_, rg⟩ := S.find_and_exit (K.classWire_raw r) hr (K.classWire_raw v) (S.adj_symm hvr)
  apply K.classWire_end_injective
  exact S.unbranch_neighbors_same_end (K.classWire_raw v) (K.classWire_raw w)
    (K.classWire_raw r) hvw hvr vg wg rg

private theorem classExit_cross (K : Numbered S n) {v w a b : Fin n}
    (hv : ¬ S.Branch (K.classWire v)) (hw : ¬ S.Branch (K.classWire w))
    (hvw : K.classAdj v w) (hva : K.classAdj v a) (hwb : K.classAdj w b) :
    K.classAdj a b := by
  obtain ⟨_, vg⟩ := S.find_and_exit (K.classWire_raw v) hv (K.classWire_raw w) hvw
  obtain ⟨_, wg⟩ := S.find_and_exit (K.classWire_raw w) hw (K.classWire_raw v) (S.adj_symm hvw)
  exact S.unbranch_neighbors_cross (K.classWire_raw v) (K.classWire_raw w) hvw vg wg
    (K.classWire_raw a) (K.classWire_raw b) hva hwb

def singleSpill (g z : Graph) (u : Nat) : Bool :=
  let us := members g.length u
  us.all fun a => us.all fun b =>
    !pairConflict g z a b &&
      (!arc g a b || us.all fun c => !arc g a c || c == b)

theorem Extends.spill (fit : Extends K g z) : singleSpill g z K.unbranchMask = true := by
  unfold singleSpill
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨ha, ua⟩ := members_mem.mp ha
  let A : Fin n := ⟨a,fit.1 ▸ ha⟩
  have AUn := (K.unbranch_mask_bit A).mp ua
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨hb, ub⟩ := members_mem.mp hb
  let B : Fin n := ⟨b,fit.1 ▸ hb⟩
  have BUn := (K.unbranch_mask_bit B).mp ub
  apply Bool.and_eq_true_iff.mpr
  constructor
  · rw [Bool.not_eq_true']
    apply pairConflict_false (fit.outside B)
    intro hit i j hi hj hai hbj
    let I : Fin n := ⟨i,fit.1 ▸ hi⟩
    let J : Fin n := ⟨j,fit.1 ▸ hj⟩
    have cross := classExit_cross K AUn BUn (fit.on A B hit) (fit.on A I hai) (fit.on B J hbj)
    constructor
    · exact Bool.eq_false_iff.mpr fun off => fit.off I J off cross
    · intro same
      have eq : I = J := Fin.ext same
      exact K.not_class_loop J (eq ▸ cross)
  · by_cases hit : arc g a b = true
    · simp only [hit,Bool.not_true,Bool.false_or]
      apply List.all_eq_true.mpr
      intro c hc
      obtain ⟨hc, uc⟩ := members_mem.mp hc
      let C : Fin n := ⟨c,fit.1 ▸ hc⟩
      have CUn := (K.unbranch_mask_bit C).mp uc
      by_cases other : arc g a c = true
      · have same := classExit_unique K AUn BUn CUn (fit.on A B hit) (fit.on A C other)
        have eq : c = b := congrArg Fin.val same.symm
        simp [other, eq]
      · simp [Bool.eq_false_iff.mpr other]
    · simp [Bool.eq_false_iff.mpr hit]

def addEdge (g : Graph) (a b : Nat) : Graph :=
  g.zipWith (· ||| ·) (arcMasks g.length [(a,b)])

@[simp] theorem addEdge_length (g : Graph) (a b : Nat) :
    (addEdge g a b).length = g.length := by
  simp [addEdge,arcMasks]

private theorem arc_add_cases {a b i j : Nat} (hit : arc (addEdge g a b) i j = true) :
    arc g i j = true ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  let h := arcMasks g.length [(a,b)]
  have len : h.length = g.length := by simp [h,arcMasks]
  have domain : i < g.length := by
    by_contra! out
    unfold arc neighborhoods at hit
    rw [List.getD_eq_default _ _ (n := i) (by simpa using out),
      Nat.zero_testBit] at hit
    contradiction
  have bit : arc g i j = true ∨ arc h i j = true := by
    unfold arc neighborhoods at hit ⊢
    change ((g.zipWith (· ||| ·) h).getD i 0).testBit j = true at hit
    rw [List.getD_eq_getElem _ _ (by simp [len, domain]), List.getElem_zipWith,
      Nat.testBit_or, Bool.or_eq_true] at hit
    rwa [List.getD_eq_getElem _ _ domain, List.getD_eq_getElem _ _ (by simpa [len] using domain)]
  rcases bit with yes | added
  · exact Or.inl yes
  · have ⟨e, mem, same⟩ := (arcs_testBit [(a,b)] domain).mp added
    obtain rfl := List.mem_singleton.mp mem
    exact Or.inr (same.imp (fun p => ⟨p.1.symm,p.2.symm⟩)
      (fun p => ⟨p.1.symm,p.2.symm⟩))

theorem Extends.split (fit : Extends K g z) {a b : Nat} (ha : a < g.length) (hb : b < g.length) :
    Extends K g (addEdge z a b) ∨ Extends K (addEdge g a b) z := by
  let A : Fin n := ⟨a,fit.1 ▸ ha⟩
  let B : Fin n := ⟨b,fit.1 ▸ hb⟩
  by_cases e : K.classAdj A B
  · apply Or.inr
    refine ⟨by simp [fit.1],fit.2.1,?_,fit.2.2.2⟩
    intro i j h
    rcases arc_add_cases h with yes | ⟨hia,hjb⟩ | ⟨hib,hja⟩
    · exact fit.2.2.1 _ _ yes
    · rw [hia,hjb]
      exact (K.graph_bit A B).mpr e
    · rw [hib,hja]
      exact (K.graph_bit B A).mpr ((K.class_adj_symm _ _).mp e)
  · apply Or.inl
    refine ⟨fit.1,by simp [fit.2.1],fit.2.2.1,?_⟩
    intro i j h
    rcases arc_add_cases h with no | ⟨hia,hjb⟩ | ⟨hib,hja⟩
    · exact fit.2.2.2 _ _ no
    · rw [hia,hjb]
      exact (K.complement_graph_bit A B).mpr e
    · rw [hib,hja]
      exact (K.complement_graph_bit B A).mpr (fun h' => e ((K.class_adj_symm _ _).mp h'))

end PartialGraph

theorem Realization.extends_forced {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) : Extends K.numbered (forcedGraph K.matching true)
      (forcedGraph K.matching false) := by
  refine ⟨forcedGraph_length _ _,forcedGraph_length _ _,?_,?_⟩
  · intro a b h
    obtain ⟨ha,hb⟩ := forcedGraph_scope K.matching_listed h
    exact K.forced_arc_correct (v := ⟨a,ha⟩) (w := ⟨b,hb⟩) h
  · intro a b h
    obtain ⟨ha,hb⟩ := forcedGraph_scope K.matching_listed h
    let v : K.Class := ⟨a,ha⟩
    let w : K.Class := ⟨b,hb⟩
    apply (K.numbered.complement_graph_bit v w).mpr
    intro adj
    have no := K.forced_arc_correct (v := v) (w := w) h
    have yes := (K.numbered.graph_bit v w).mpr adj
    rw [no] at yes
    contradiction

end Target

namespace Group4.Fanout.OrderedCircuit.Sparse

open Finset

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

def OnSide (_ : D.Sparse) (gate vertex parent : Fin N) : Prop :=
  D.isOr gate = false ∧ parent ∈ D.parents gate ∧ D.value {vertex} parent = true ∧
    ∀ other ∈ D.parents gate, other ≠ parent → D.value {vertex} other = false

theorem side_unique {g v a b : Fin N} (ha : S.OnSide g v a) (hb : S.OnSide g v b) : a = b := by
  by_contra ne
  have notB := ha.2.2.2 b hb.2.1 (Ne.symm ne)
  exact Bool.false_ne_true (notB.symm.trans hb.2.2.1)

private theorem side_of_parents {g v a b : Fin N} (hg : D.isOr g = false)
    (ha : a ∈ D.parents g) (hb : b ∈ D.parents g) (neq : a ≠ b)
    (yes : D.value {v} a = true) (no : D.value {v} b = false) :
    S.OnSide g v a := by
  refine ⟨hg,ha,yes,?_⟩
  intro w hw hn
  rw [parent_pair_of_card ha hb neq, mem_insert, mem_singleton] at hw
  exact (hw.resolve_left hn) ▸ no

theorem pair_crosses {v w : Fin N} (hv : v ∈ D.input) (hw : w ∈ D.input) (h : S.Adj v w) :
    ∃ g a b, a ≠ b ∧ S.OnSide g v a ∧ S.OnSide g w b := by
  obtain ⟨g,op,_,_,a,ha,b,hb,ne,vA,wA,vB,wB⟩ := S.first_meet hv hw h
  exact ⟨g,a,b,ne,S.side_of_parents op ha hb ne vA vB,
    S.side_of_parents op hb ha ne.symm wB wA⟩

theorem pin_occupies_side {u g : Fin N} (hu : u ∈ D.input) (exit : D.AndExit u g) :
    S.OnSide g u (D.endWire u) := by
  refine ⟨exit.2,D.exit_parent exit,S.own_end hu,?_⟩
  intro w hw hne
  apply Bool.eq_false_iff.mpr
  intro yes
  exact D.no_path_to_partner exit hw hne ((D.unbranch_singleton hu exit w).mp yes)

theorem pin_neighbors_cross {u v g : Fin N} (hu : u ∈ D.input) (hv : v ∈ D.input)
    (edge : S.Adj u v) (exit : D.AndExit u g) :
    ∃ parent, parent ≠ D.endWire u ∧ S.OnSide g v parent := by
  obtain ⟨z,hz,ne⟩ := D.other_parent exit
  have zero : D.value {v} (D.endWire u) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact (S.support_not_adj hu hv yes) edge
  exact ⟨z,ne,S.side_of_parents exit.2 hz (D.exit_parent exit) ne
    (S.exit_guard hu hv edge exit hz ne) zero⟩

theorem pin_own_side_dominates {u v g : Fin N} (hu : u ∈ D.input)
    (h : S.OnSide g v (D.endWire u)) :
    ∀ w, S.Adj u w → S.Adj v w := S.support_dominates hu h.2.2.1

theorem onSide_boundary {g v a : Fin N} (side : S.OnSide g v a) :
    g ∈ leaving D.parents (S.active v) := by
  rcases side with ⟨op,ha,active,other⟩
  have gi : g ∉ D.input := by
    intro gi
    simp [D.inputParents _ gi] at ha
  have ne : ∃ b ∈ D.parents g, b ≠ a := by
    have card := D.parentsCard _ gi
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((D.parents g).erase a).card by
      rw [card_erase_of_mem ha,card]
      decide)
    exact ⟨b,mem_of_mem_erase hb,ne_of_mem_erase hb⟩
  obtain ⟨b,hb,bne⟩ := ne
  have off : g ∉ S.active v := by
    intro live
    have yes := S.active_eq.mp live
    rw [D.gateValue _ _ gi, if_neg (by simp [op]), decide_eq_true_eq] at yes
    exact Bool.false_ne_true ((other b hb bne).symm.trans (yes b hb))
  simp only [leaving, mem_filter, mem_univ, true_and]
  exact ⟨off,a,S.active_eq.mpr active,ha⟩

theorem cut_budget {v : Fin N} (hv : v ∈ D.input) (branch : Finset (Fin N))
    (eachBranch : ∀ w ∈ branch, 2 ≤ D.outdeg w) (gates : Finset (Fin N))
    (counted : ∀ g ∈ gates, ∃ parent, S.OnSide g v parent) :
    gates.card ≤ 1 + (S.active v ∩ branch).card + (S.excess - branch.card) := by
  apply Nat.le_trans _ (S.boundary_le_branch_excess hv branch eachBranch)
  apply card_le_card
  intro g hg
  obtain ⟨p,hp⟩ := counted g hg
  exact S.onSide_boundary hp

end Group4.Fanout.OrderedCircuit.Sparse

namespace Group4.CutCheck

structure Cut where
  posA : Nat
  posB : Nat
  negA : Nat
  negB : Nat
  pinA : Nat
  pinB : Nat
deriving DecidableEq

def flip (c : Cut) : Cut :=
  ⟨c.posB,c.posA,c.negB,c.negA,c.pinB,c.pinA⟩

def aligned (v : Nat) (c : Cut) : Cut :=
  if c.posA.testBit v then c else flip c

def touches (v : Nat) (c : Cut) : Bool := (c.posA ||| c.posB).testBit v

def merge (a b : Cut) : Option Cut :=
  let r : Cut := ⟨a.posA ||| b.posA, a.posB ||| b.posB, a.negA ||| b.negA,
    a.negB ||| b.negB, a.pinA ||| b.pinA, a.pinB ||| b.pinB⟩
  if (r.posA &&& r.posB) != 0 || (r.posA &&& r.negA) != 0 || (r.posB &&& r.negB) != 0 ||
      (a.pinA != 0 && b.pinA != 0) || (a.pinB != 0 && b.pinB != 0)
  then none else some r

def selectEach {α : Type} : List α → List (α × List α)
  | [] => []
  | h :: t => (h,t) :: (selectEach t).map fun (x, rest) => (x,h :: rest)

def selectPairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest =>
    (selectEach rest).map (fun (b, others) => (a,b,others)) ++
    (selectPairs rest).map (fun (b,c,others) => (b,c,a :: others))

def next (v : Nat) (cuts : List Cut) : List (List Cut) :=
  let used := cuts.filter (touches v)
  let other := cuts.filter (fun c => !touches v c)
  (selectPairs used).filterMap fun (a,b,rest) =>
    (merge (aligned v a) (aligned v b)).map fun output => output :: (rest ++ other)

def excessAt (cap : List Nat) (cuts : List Cut) (v : Nat) : Nat :=
  ((cuts.filter (touches v)).length - cap.getD v 0)

def maxVertex (cap : List Nat) (cuts : List Cut) : Nat :=
  (List.range cap.length).foldl (fun best u =>
    if excessAt cap cuts best < excessAt cap cuts u then u else best) 0

def rejects (cap : List Nat) : Nat → List Cut → Bool
  | 0, _ => false
  | steps + 1, cuts =>
    let v := maxVertex cap cuts
    if excessAt cap cuts v == 0 then false
    else (next v cuts).all (rejects cap steps)

theorem selectEach_complete {α : Type} (prior after : List α) (chosen : α) :
    (chosen,prior ++ after) ∈ selectEach (prior ++ chosen :: after) := by
  induction prior with
  | nil => simp [selectEach]
  | cons a rest ih =>
    rw [List.cons_append, List.cons_append, selectEach]
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨(chosen,rest ++ after),ih,rfl⟩

theorem selectPairs_complete {α : Type} (prior between after : List α) (a b : α) :
    (a,b,prior ++ between ++ after) ∈
      selectPairs (prior ++ a :: (between ++ b :: after)) := by
  induction prior with
  | nil =>
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨(b,between ++ after),selectEach_complete between after b,rfl⟩
  | cons x rest ih =>
    rw [List.cons_append, List.cons_append, List.cons_append, selectPairs]
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨(a,b,rest ++ between ++ after),ih,rfl⟩

theorem rejects_sound {P : List Cut → Prop} {cap : List Nat}
    (cover : ∀ {cuts v}, P cuts → 0 < excessAt cap cuts v → ∃ child ∈ next v cuts, P child)
    {fuel : Nat} {cuts : List Cut} (rejection : rejects cap fuel cuts = true) : ¬ P cuts := by
  induction fuel generalizing cuts with
  | zero => simp [rejects] at rejection
  | succ fuel ih =>
    intro possible
    let vertex := maxVertex cap cuts
    by_cases exhausted : excessAt cap cuts vertex = 0
    · simp [rejects,vertex,exhausted] at rejection
    · have ready : 0 < excessAt cap cuts vertex := Nat.pos_of_ne_zero exhausted
      obtain ⟨child,inChild,good⟩ := cover possible ready
      have children : (next vertex cuts).all (rejects cap fuel) = true := by
        simpa [rejects,vertex,exhausted] using rejection
      exact ih (List.all_eq_true.mp children child inChild) good

end Group4.CutCheck

namespace Group4.CutCheck

def noLater (a b : Cut) : Bool :=
  if a.posA ≠ b.posA then decide (a.posA < b.posA)
  else if a.posB ≠ b.posB then decide (a.posB < b.posB)
  else if a.negA ≠ b.negA then decide (a.negA < b.negA)
  else decide (a.negB ≤ b.negB)

def insert (x : Cut) : List Cut → List Cut
  | [] => [x]
  | y :: ys => if noLater x y then x :: y :: ys else y :: insert x ys

def canonical (cuts : List Cut) : List Cut :=
  cuts.foldr (fun c rest => let d := flip c; insert (if noLater c d then c else d) rest) []

def walkChildren (step : List Cut → List Nat → Option (List Nat)) :
    List (List Cut) → List Nat → Option (List Nat)
  | [], history => some history
  | current :: rest, history => (step current history).bind (walkChildren step rest)

def check (cap : List Nat) : Nat → List Cut → List Nat → Option (List Nat)
  | 0, _, _ => none
  | _+1, _, [] => none
  | fuel+1, board, v :: history =>
    if excessAt cap board v == 0 then none
    else walkChildren (check cap fuel) ((next v board).map canonical) history

private theorem anyChecked {step : List Cut → List Nat → Option (List Nat)}
    {all : List (List Cut)} {input output : List Nat}
    (checked : walkChildren step all input = some output) {want : List Cut} (hw : want ∈ all) :
    ∃ before after, step want before = some after := by
  induction all generalizing input with
  | nil => cases hw
  | cons top rest ih =>
    simp only [walkChildren] at checked
    cases hs : step top input with
    | none => simp [hs] at checked
    | some mid =>
      rw [hs] at checked
      rcases List.mem_cons.mp hw with same | tail
      · subst want
        exact ⟨input,mid,hs⟩
      · exact ih checked tail

theorem check_sound {P : List Cut → Prop} {cap : List Nat}
    (cover : ∀ {board v}, P board → 0 < excessAt cap board v →
      ∃ child ∈ next v board, P (canonical child))
    {fuel : Nat} {board : List Cut} {trace remainder : List Nat}
    (checked : check cap fuel board trace = some remainder) : ¬ P board := by
  induction fuel generalizing board trace remainder with
  | zero => simp [check] at checked
  | succ fuel ih =>
    intro possible
    cases trace with
    | nil => simp [check] at checked
    | cons vertex past =>
      by_cases empty : excessAt cap board vertex = 0
      · simp [check,empty] at checked
      · have over : 0 < excessAt cap board vertex := Nat.pos_of_ne_zero empty
        obtain ⟨child,mem,yes⟩ := cover possible over
        have ok : walkChildren (check cap fuel) ((next vertex board).map canonical) past = some remainder := by
          simpa [check,empty] using checked
        obtain ⟨front,back,run⟩ := anyChecked ok (List.mem_map_of_mem mem)
        exact ih run yes

end Group4.CutCheck

namespace Group4.CutCheck

structure Model (cap : List Nat) where
  side : Nat → Nat → Bool → Bool
  opposite : ∀ gate v, side gate v false = true → side gate v true = false
  capacity : ∀ (v : Nat) (gates : List Nat), gates.Nodup →
    (∀ g ∈ gates, ∃ b, side g v b = true) → gates.length ≤ cap.getD v 0

structure Paints {cap : List Nat} (M : Model cap) (c : Cut) (g : Nat) (o : Bool) : Prop where
  left : ∀ v, c.posA.testBit v = true → M.side g v o = true
  right : ∀ v, c.posB.testBit v = true → M.side g v (!o) = true
  forbidsLeft : ∀ v, c.negA.testBit v = true → M.side g v o = false
  forbidsRight : ∀ v, c.negB.testBit v = true → M.side g v (!o) = false

def Bare (c : Cut) : Prop := c.pinA = 0 ∧ c.pinB = 0

def Feasible {cap : List Nat} (M : Model cap) (board : List Cut) : Prop :=
  ∀ c ∈ board, Bare c ∧ ∃ code : Nat × Bool, Paints M c code.1 code.2

private theorem noDouble {cap : List Nat} (M : Model cap)
    {g v : Nat} {o : Bool} (a : M.side g v o = true)
    (b : M.side g v (!o) = true) : False := by
  cases o
  · exact Bool.false_ne_true ((M.opposite g v a).symm.trans b)
  · exact Bool.false_ne_true ((M.opposite g v b).symm.trans a)

private theorem paintedFlip {cap : List Nat} {M : Model cap} {g : Nat} {o : Bool}
    {c : Cut} (h : Paints M c g o) : Paints M (flip c) g (!o) := by
  refine ⟨h.right,?_,h.forbidsRight,?_⟩
  · simpa [flip] using h.left
  · simpa [flip] using h.forbidsLeft

private theorem paintedAlign {cap : List Nat} {M : Model cap} {g v : Nat} {o : Bool}
    {c : Cut} (h : Paints M c g o) (touch : touches v c = true) :
    ∃ color : Bool, Paints M (aligned v c) g color ∧ M.side g v color = true := by
  rw [touches, Nat.testBit_or, Bool.or_eq_true] at touch
  by_cases yes : c.posA.testBit v = true
  · exact ⟨o,by simpa [aligned,yes] using h,h.left _ yes⟩
  · have other := touch.resolve_left yes
    exact ⟨!o,by simpa [aligned,yes] using paintedFlip h,h.right _ other⟩

private theorem bareAlign {c : Cut} (base : Bare c) (v : Nat) : Bare (aligned v c) := by
  rcases base with ⟨a,b⟩
  by_cases has : c.posA.testBit v = true <;> simp [aligned,has,Bare,flip,a,b]

private theorem noOverlap {p q : Nat}
    (separate : ∀ v, p.testBit v = true → q.testBit v = true → False) :
    p &&& q = 0 := by
  apply Nat.eq_of_testBit_eq
  intro v
  simp only [Nat.testBit_and, Nat.zero_testBit]
  cases hp : p.testBit v <;> cases hq : q.testBit v <;> first
  | rfl
  | exact False.elim (separate v hp hq)

private theorem paintedMerge {cap : List Nat} {M : Model cap} {g : Nat} {o : Bool}
    {a b : Cut} (ha : Paints M a g o) (hb : Paints M b g o)
    (pa : Bare a) (pb : Bare b) : ∃ r, merge a b = some r ∧ Bare r ∧ Paints M r g o := by
  let r : Cut := ⟨a.posA ||| b.posA, a.posB ||| b.posB, a.negA ||| b.negA,
    a.negB ||| b.negB, a.pinA ||| b.pinA, a.pinB ||| b.pinB⟩
  have all : Paints M r g o := by
    constructor
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.left v) (hb.left v)
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.right v) (hb.right v)
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.forbidsLeft v) (hb.forbidsLeft v)
    · intro v h
      simp only [r, Nat.testBit_or, Bool.or_eq_true] at h
      exact h.elim (ha.forbidsRight v) (hb.forbidsRight v)
  have cross : r.posA &&& r.posB = 0 := noOverlap
    (fun v x y => noDouble M (all.left v x) (all.right v y))
  have absentA : r.posA &&& r.negA = 0 := noOverlap
    (fun v x y => Bool.false_ne_true ((all.forbidsLeft v y).symm.trans (all.left v x)))
  have absentB : r.posB &&& r.negB = 0 := noOverlap
    (fun v x y => Bool.false_ne_true ((all.forbidsRight v y).symm.trans (all.right v x)))
  refine ⟨r,?_,?_,all⟩
  · change
      (if (r.posA &&& r.posB) != 0 || (r.posA &&& r.negA) != 0 || (r.posB &&& r.negB) != 0 ||
        (a.pinA != 0 && b.pinA != 0) || (a.pinB != 0 && b.pinB != 0)
      then none else some r) = some r
    simp [cross,absentA,absentB,pa.1,pa.2]
  · simp [r,Bare,pa.1,pa.2,pb.1,pb.2]

private theorem insert_mem {x a : Cut} {board : List Cut}
    (h : x ∈ insert a board) : x = a ∨ x ∈ board := by
  induction board with
  | nil => simpa [insert] using h
  | cons y ys ih =>
    unfold insert at h
    split at h
    · exact List.mem_cons.mp h
    · rcases List.mem_cons.mp h with same | later
      · exact Or.inr (same ▸ List.mem_cons_self)
      · rcases ih later with head | rest
        · exact Or.inl head
        · exact Or.inr (List.mem_cons_of_mem _ rest)

theorem feasible_canonical {cap : List Nat} {M : Model cap} {board : List Cut}
    (h : Feasible M board) : Feasible M (canonical board) := by
  induction board with
  | nil => intro x hx; cases hx
  | cons a list ih =>
    have tail : Feasible M list := fun c hc => h c (List.mem_cons_of_mem _ hc)
    intro c hc
    change c ∈ insert (if noLater a (flip a) then a else flip a) (canonical list) at hc
    rcases insert_mem hc with new | old
    · obtain ⟨pins,s,actual⟩ := h a List.mem_cons_self
      rw [new]
      by_cases earlier : noLater a (flip a) = true
      · simpa [earlier] using h a List.mem_cons_self
      · simp only [earlier, ite_false]
        exact ⟨⟨pins.2,pins.1⟩,⟨s.1,!s.2⟩,paintedFlip actual⟩
    · exact ih tail c old

private theorem collision {α β : Type} [DecidableEq β] (f : α → β) (l : List α)
    (duplicated : ¬(l.map f).Nodup) :
    ∃ pre mid post a b, l = pre ++ a :: (mid ++ b :: post) ∧ f a = f b := by
  induction l with
  | nil => exact False.elim (duplicated List.nodup_nil)
  | cons a old ih =>
    by_cases ha : f a ∈ old.map f
    · obtain ⟨b,inB,eq⟩ := List.mem_map.mp ha
      obtain ⟨mid,post,form⟩ := List.append_of_mem inB
      exact ⟨[],mid,post,a,b,by simp [form],eq.symm⟩
    · have rest : ¬List.Nodup (old.map f) := by
        intro yes
        exact duplicated (List.nodup_cons.mpr ⟨ha,yes⟩)
      obtain ⟨pre,mid,post,b,c,form,eq⟩ := ih rest
      exact ⟨a::pre,mid,post,b,c,by simp [form],eq⟩

theorem stepCovers {cap : List Nat} (M : Model cap) {board : List Cut} {v : Nat}
    (possible : Feasible M board) (over : 0 < excessAt cap board v) :
    ∃ child ∈ next v board, Feasible M child := by
  classical
  let used := board.filter (touches v)
  let code (c : Cut) : Nat × Bool :=
    if h : c ∈ board then Classical.choose (possible c h).2 else (0,false)
  have paint (c : Cut) (hc : c ∈ board) : Paints M c (code c).1 (code c).2 := by
    have chosen := Classical.choose_spec (possible c hc).2
    simpa [code,hc] using chosen
  have isOn (c : Cut) (hc : c ∈ used) : ∃ o, M.side (code c).1 v o = true := by
    have test := List.mem_filter.mp hc
    obtain ⟨color,_,positive⟩ := paintedAlign (paint c test.1) test.2
    exact ⟨color,positive⟩
  let batch := used.map (fun c => (code c).1)
  have duplicate : ¬batch.Nodup := by
    intro no
    have less := M.capacity v batch no (by
      intro g hg
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hg
      exact isOn c hc)
    have hf : batch.length = used.length := by simp [batch]
    change 0 < used.length - cap.getD v 0 at over
    omega
  obtain ⟨pre,mid,post,a,b,shape,same⟩ := collision (fun c => (code c).1) used duplicate
  have ha : a ∈ used := by simp [shape]
  have hb : b ∈ used := by simp [shape]
  have aTest := List.mem_filter.mp ha
  have bTest := List.mem_filter.mp hb
  obtain ⟨oa,pa,ta⟩ := paintedAlign (paint a aTest.1) aTest.2
  obtain ⟨ob,pb,tb⟩ := paintedAlign (paint b bTest.1) bTest.2
  rw [← same] at pb tb
  have color : oa = ob := by
    cases oa <;> cases ob
    · rfl
    · exact False.elim (noDouble M (o := false) ta tb)
    · exact False.elim (noDouble M (o := true) ta tb)
    · rfl
  rw [← color] at pb
  obtain ⟨out,existsMerge,outZero,outPainted⟩ := paintedMerge pa pb
    (bareAlign (possible a aTest.1).1 v) (bareAlign (possible b bTest.1).1 v)
  let other := board.filter (fun c => !touches v c)
  let tail := pre ++ mid ++ post
  refine ⟨out :: (tail ++ other),?_,?_⟩
  · apply List.mem_filterMap.mpr
    refine ⟨(a,b,tail),?_,?_⟩
    · change (a,b,tail) ∈ selectPairs used
      rw [shape]
      exact selectPairs_complete pre mid post a b
    · change ((merge (aligned v a) (aligned v b)).map (fun c => c :: (tail ++ other))) =
        some (out :: (tail ++ other))
      rw [existsMerge]
      rfl
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | rest
    · exact ⟨outZero,⟨(code a).1,oa⟩,outPainted⟩
    · apply possible
      rcases List.mem_append.mp rest with before | elsewhere
      · have enters : c ∈ used := by
          change c ∈ (pre ++ mid) ++ post at before
          rw [shape]
          rcases List.mem_append.mp before with earlier | later
          · rcases List.mem_append.mp earlier with first | middle
            · exact List.mem_append_left _ first
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ middle))
          · exact List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ later)))
        exact (List.mem_filter.mp enters).1
      · exact (List.mem_filter.mp elsewhere).1

theorem model_excluded {cap : List Nat} {fuel : Nat} {board : List Cut} {recipe : List Nat}
    (checked : check cap fuel board recipe = some []) (M : Model cap) : ¬Feasible M board := by
  apply check_sound (P := Feasible M) ?_ checked
  intro board v possible over
  obtain ⟨child,listed,good⟩ := stepCovers M possible over
  exact ⟨child,listed,feasible_canonical good⟩

end Group4.CutCheck

namespace Group4.CutCheck

open Finset
open Group4.Finite
open Group4.Fanout
open OrderedCircuit

def rootMask (n : Nat) (p : Nat → Bool) : Nat :=
  maskOf ((List.range n).filter p)

theorem rootMask_bit {n v : Nat} {p : Nat → Bool} :
    (rootMask n p).testBit v = true ↔ v < n ∧ p v = true := by
  simp [rootMask, maskOf_bit]

def rootEdge (graph : Graph) (a b : Nat) : Bool :=
  (neighborhoods graph a).testBit b

def branchPair (graph : Graph) (u : Nat) (a b : Nat) : Bool :=
  decide (a < b) && (!u.testBit a && (!u.testBit b && rootEdge graph a b))

def pairCut (a b : Nat) : Cut := ⟨1 <<< a, 1 <<< b, 0, 0, 0, 0⟩

def knownZero (zeros : Graph) (a b : Nat) : Bool :=
  (a == b) || rootEdge zeros a b

def pinBlocked (n : Nat) (graph zeros : Graph) (u a b : Nat) : Bool :=
  (u.testBit b && decide (b ≠ a)) ||
    (List.range n).any (fun z => rootEdge graph a z && knownZero zeros b z)

def pairedPin (n : Nat) (graph : Graph) (u a : Nat) : Bool :=
  (List.range n).any fun b => u.testBit b && rootEdge graph a b

def pinCut (n : Nat) (graph zeros : Graph) (u a : Nat) : Cut :=
  ⟨1 <<< a, rootMask n (rootEdge graph a), rootMask n (pinBlocked n graph zeros u a),
    if pairedPin n graph u a then rootMask n (knownZero zeros a) else 0, 0, 0⟩

def rootCuts (n : Nat) (graph zeros : Graph) (u : Nat) : List Cut :=
  ((List.range n).flatMap fun a =>
    (List.range n).filterMap fun b =>
      if branchPair graph u a b then some (pairCut a b) else none) ++
    ((List.range n).filterMap fun a =>
      if u.testBit a then some (pinCut n graph zeros u a) else none)

theorem rootCuts_cases {n u : Nat} {graph zeros : Graph} {c : Cut}
    (member : c ∈ rootCuts n graph zeros u) :
    (∃ a b : Fin n, branchPair graph u a.val b.val = true ∧ c = pairCut a.val b.val) ∨
      (∃ a : Fin n, u.testBit a.val = true ∧ c = pinCut n graph zeros u a.val) := by
  rcases List.mem_append.mp member with edge | pin
  · obtain ⟨a,ha,hit⟩ := List.mem_flatMap.mp edge
    obtain ⟨b,hb,found⟩ := List.mem_filterMap.mp hit
    have aLt : a < n := List.mem_range.mp ha
    have bLt : b < n := List.mem_range.mp hb
    by_cases h : branchPair graph u a b = true
    · exact Or.inl ⟨⟨a,aLt⟩,⟨b,bLt⟩,h,by simpa [h,eq_comm] using found⟩
    · simp [h] at found
  · obtain ⟨a,ha,found⟩ := List.mem_filterMap.mp pin
    have aLt : a < n := List.mem_range.mp ha
    by_cases h : u.testBit a = true
    · exact Or.inr ⟨⟨a,aLt⟩,h,by simpa [h,eq_comm] using found⟩
    · simp [h] at found

def rootBranchCount (n u : Nat) : Nat :=
  (List.range n).countP (fun w => !u.testBit w)

def rootEligible (n : Nat) (graph zeros : Graph) (u v w : Nat) : Bool :=
  !u.testBit w && (List.range n).all (fun z => !rootEdge graph w z || !knownZero zeros v z)

def rootCap (n maxExcess : Nat) (graph zeros : Graph) (u v : Nat) : Nat :=
  if u.testBit v then 1 else
    1 + (maxExcess - rootBranchCount n u) + (List.range n).countP (rootEligible n graph zeros u v)

def rootCaps (n maxExcess : Nat) (graph zeros : Graph) (u : Nat) : List Nat :=
  (List.range n).map (rootCap n maxExcess graph zeros u)

theorem rootCaps_get {n v : Nat} (maxExcess : Nat) (graph zeros : Graph) (u : Nat) (h : v < n) :
    (rootCaps n maxExcess graph zeros u).getD v 0 = rootCap n maxExcess graph zeros u v := by
  rw [List.getD_eq_getElem _ _ (by simpa [rootCaps] using h)]
  simp [rootCaps]

private theorem count_range_mask (n : Nat) (p : Nat → Bool) :
    (List.range n).countP p = ((univ : Finset (Fin n)).filter (fun v => p v.val = true)).card := by
  let marks := (List.range n).filter p
  let indices := (univ : Finset (Fin n)).filter (fun v => p v.val = true)
  have eq : marks.toFinset = indices.image Fin.val := by
    ext j
    rw [List.mem_toFinset, mem_image]
    constructor
    · intro h
      obtain ⟨h1,h2⟩ : j < n ∧ p j = true := by simpa [marks] using h
      exact ⟨⟨j,h1⟩, by simp [indices,h2], rfl⟩
    · rintro ⟨j,h,rfl⟩
      have k : p j.val = true := (mem_filter.mp h).2
      simp [marks,j.isLt,k]
  have unique : marks.Nodup := (List.nodup_range (n := n)).filter _
  calc
    (List.range n).countP p = marks.length := by simp [marks,List.countP_eq_length_filter]
    _ = marks.toFinset.card := (List.toFinset_card_of_nodup unique).symm
    _ = (indices.image Fin.val).card := by rw [eq]
    _ = indices.card := card_image_of_injective _ Fin.val_injective

section Actual

variable {N n : Nat} {D : OrderedCircuit N} (S : D.Sparse)

noncomputable def wireColor (D : OrderedCircuit N) (g p : Fin N) : Bool := by
  classical
  exact decide (∃ a ∈ D.parents g, a < p)

theorem wireColor_other {g p q : Fin N} (hp : p ∈ D.parents g)
    (hq : q ∈ D.parents g) (ne : p ≠ q) : wireColor D g q = !wireColor D g p := by
  classical
  unfold wireColor
  rw [parent_pair_of_card hp hq ne]
  by_cases less : p < q
  · have notLess : ¬ q < p := not_lt_of_ge (le_of_lt less)
    simp [less,notLess]
  · have reverse : q < p := lt_of_le_of_ne (le_of_not_gt less) ne.symm
    simp [less,reverse]

noncomputable def actualSide (rep : Fin n → Fin N) (g v : Nat) (b : Bool) : Bool := by
  classical
  exact if hg : g < N then
    if hv : v < n then
      decide (∃ p, S.OnSide ⟨g,hg⟩ (rep ⟨v,hv⟩) p ∧ wireColor D ⟨g,hg⟩ p = b)
    else false
  else false

theorem actualSide_iff (rep : Fin n → Fin N) (g : Fin N) (v : Fin n) (b : Bool) :
    actualSide S rep g.val v.val b = true ↔
      ∃ p, S.OnSide g (rep v) p ∧ wireColor D g p = b := by
  simp [actualSide,g.isLt,v.isLt]

theorem actualSide_bounds (rep : Fin n → Fin N) {g v : Nat} {b : Bool}
    (h : actualSide S rep g v b = true) : g < N ∧ v < n := by
  by_cases gOk : g < N
  · by_cases vOk : v < n
    · exact ⟨gOk,vOk⟩
    · simp [actualSide,gOk,vOk] at h
  · simp [actualSide,gOk] at h

theorem actualSide_opposite (rep : Fin n → Fin N) (g v : Nat)
    (h : actualSide S rep g v false = true) : actualSide S rep g v true = false := by
  obtain ⟨gOk,vOk⟩ := actualSide_bounds S rep h
  let g' : Fin N := ⟨g,gOk⟩
  let v' : Fin n := ⟨v,vOk⟩
  obtain ⟨a,sideA,colorA⟩ := (actualSide_iff S rep g' v' false).mp h
  apply Bool.eq_false_iff.mpr
  intro both
  obtain ⟨b,sideB,colorB⟩ := (actualSide_iff S rep g' v' true).mp both
  have e := S.side_unique sideA sideB
  rw [← e,colorA] at colorB
  contradiction

theorem unbranch_onSide_gate {v ex g p : Fin N} (vi : v ∈ D.input)
    (exit : D.AndExit v ex) (on : S.OnSide g v p) : g = ex := by
  have path := (D.unbranch_singleton vi exit p).mp on.2.2.1
  rcases D.end_or_follow (D.end_spec v) p path with last | ⟨next,hnext⟩
  · rw [last] at on
    exact D.unique_user exit.1 on.2.1
  · have eq := D.unique_user hnext.1 on.2.1
    have op := on.1
    rw [eq,hnext.2] at op
    contradiction

theorem root_capacity (rep : Fin n → Fin N) (input : ∀ v, rep v ∈ D.input)
    (separate : Function.Injective (fun v => D.endWire (rep v)))
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, S.Adj (rep a) (rep b))
    (graph zeros : Graph) (u maxExcess : Nat)
    (edgeSpec : ∀ a b : Fin n, rootEdge graph a.val b.val = true → S.Adj (rep a) (rep b))
    (noEdge : ∀ a b : Fin n, rootEdge zeros a.val b.val = true → ¬ S.Adj (rep a) (rep b))
    (unbranchSpec : ∀ a : Fin n, u.testBit a.val = true ↔ ¬ S.Branch (rep a))
    (excessBound : S.excess ≤ maxExcess) (v : Fin n) (gates : Finset (Fin N))
    (counted : ∀ g ∈ gates, ∃ p, S.OnSide g (rep v) p) :
    gates.card ≤ (rootCaps n maxExcess graph zeros u).getD v.val 0 := by
  classical
  rw [rootCaps_get _ _ _ _ v.isLt]
  by_cases noFork : u.testBit v.val = true
  · obtain ⟨w,adj⟩ := neighbors v
    obtain ⟨ex,hex⟩ := S.find_and_exit (input v) ((unbranchSpec v).mp noFork) (input w) adj
    have sub : gates ⊆ {ex} := by
      intro g hg
      obtain ⟨p,hp⟩ := counted g hg
      exact Finset.mem_singleton.mpr (unbranch_onSide_gate S (input v) hex hp)
    have count := card_le_card sub
    simpa [rootCap,noFork] using count
  · let forked := (univ : Finset (Fin n)).filter (fun w => !u.testBit w.val = true)
    let terminal (w : Fin n) := D.endWire (rep w)
    let branch := forked.image terminal
    have cardBranch : branch.card = rootBranchCount n u := by
      rw [card_image_of_injective forked separate]
      exact (count_range_mask n (fun w => !u.testBit w)).symm
    have each : ∀ w ∈ branch, 2 ≤ D.outdeg w := by
      intro w hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
      have off : !u.testBit j.val = true := (mem_filter.mp hj).2
      have warm : S.Branch (rep j) := by
        by_contra no
        rw [(unbranchSpec j).mpr no] at off
        contradiction
      exact warm
    let sources := (univ : Finset (Fin n)).filter (fun w => rootEligible n graph zeros u v.val w.val = true)
    have inclusion : S.active (rep v) ∩ branch ⊆ sources.image terminal := by
      intro w hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_inter.mp hw).2
      have sig := S.active_eq.mp (mem_inter.mp hw).1
      have dominates (z : Fin n) (edge : rootEdge graph j.val z.val = true) :
          (!knownZero zeros v.val z.val) = true := by
        cases off : knownZero zeros v.val z.val
        · rfl
        exfalso
        have on := S.support_dominates (input j) sig (rep z) (edgeSpec j z edge)
        rcases Bool.or_eq_true_iff.mp off with same | known
        · have eq : v = z := Fin.ext (beq_iff_eq.mp same)
          exact S.not_loop (input z) (eq ▸ on)
        · exact noEdge v z known on
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, by
        unfold rootEligible
        rw [Bool.and_eq_true]
        refine ⟨(mem_filter.mp hj).2, List.all_eq_true.mpr ?_⟩
        intro z hz
        let z' : Fin n := ⟨z,List.mem_range.mp hz⟩
        by_cases alt : rootEdge graph j.val z = true
        · exact Bool.or_eq_true_iff.mpr (Or.inr (dominates z' alt))
        · simp [Bool.eq_false_iff.mpr alt]⟩, rfl⟩
    have sigCount : (S.active (rep v) ∩ branch).card ≤ (List.range n).countP (rootEligible n graph zeros u v.val) := by
      exact (card_le_card inclusion).trans ((card_image_le).trans
        ((count_range_mask n (rootEligible n graph zeros u v.val)).symm.le))
    have spend := S.cut_budget (input v) branch each gates counted
    have extra : S.excess - branch.card ≤ maxExcess - rootBranchCount n u := by
      rw [cardBranch]
      exact Nat.sub_le_sub_right excessBound _
    simp only [rootCap,noFork,Bool.false_eq_true,ite_false]
    omega

end Actual

end Group4.CutCheck

namespace Group4.CutCheck

open Finset
open Group4.Finite
open Group4.Fanout
open OrderedCircuit

section Actual

variable {N n : Nat} {D : OrderedCircuit N} (S : D.Sparse)

theorem actualSide_capacity (rep : Fin n → Fin N) (cap : List Nat)
    (bound : ∀ v : Fin n, ∀ gates : Finset (Fin N),
      (∀ g ∈ gates, ∃ p, S.OnSide g (rep v) p) → gates.card ≤ cap.getD v.val 0)
    (v : Nat) (gates : List Nat) (unique : gates.Nodup)
    (hit : ∀ g ∈ gates, ∃ b, actualSide S rep g v b = true) :
    gates.length ≤ cap.getD v 0 := by
  classical
  by_cases vOk : v < n
  · let j : Fin n := ⟨v,vOk⟩
    have bounded (g : Nat) (hg : g ∈ gates) : g < N := by
      obtain ⟨b,hb⟩ := hit g hg
      exact (actualSide_bounds S rep hb).1
    let actual := (univ : Finset (Fin N)).filter fun g => g.val ∈ gates
    have mapEq : actual.image Fin.val = gates.toFinset := by
      ext k
      rw [mem_image,List.mem_toFinset]
      constructor
      · rintro ⟨g,hg,rfl⟩
        exact (mem_filter.mp hg).2
      · intro hk
        let g : Fin N := ⟨k,bounded k hk⟩
        exact ⟨g,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩
    have count : actual.card = gates.length := by
      rw [← List.toFinset_card_of_nodup unique, ← mapEq,
        card_image_of_injective actual Fin.val_injective]
    have used := bound j actual (by
      intro g hg
      obtain ⟨b,ok⟩ := hit g.val (mem_filter.mp hg).2
      obtain ⟨p,on,_⟩ := (actualSide_iff S rep g j b).mp ok
      exact ⟨p,on⟩)
    simpa [count,j] using used
  · cases gates with
    | nil => exact Nat.zero_le _
    | cons g gates =>
      obtain ⟨b,ok⟩ := hit g List.mem_cons_self
      exact (vOk (actualSide_bounds S rep ok).2).elim

noncomputable def numberedRootModel (rep : Fin n → Fin N) (input : ∀ v, rep v ∈ D.input)
    (separate : Function.Injective (fun v => D.endWire (rep v)))
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, S.Adj (rep a) (rep b))
    (graph zeros : Graph) (u maxExcess : Nat)
    (edgeSpec : ∀ a b : Fin n, rootEdge graph a.val b.val = true → S.Adj (rep a) (rep b))
    (noEdge : ∀ a b : Fin n, rootEdge zeros a.val b.val = true → ¬ S.Adj (rep a) (rep b))
    (unbranchSpec : ∀ a : Fin n, u.testBit a.val = true ↔ ¬ S.Branch (rep a))
    (excessBound : S.excess ≤ maxExcess) : Model (rootCaps n maxExcess graph zeros u) where
  side := actualSide S rep
  opposite := actualSide_opposite S rep
  capacity := actualSide_capacity S rep _
    (root_capacity S rep input separate neighbors graph zeros u maxExcess edgeSpec noEdge unbranchSpec excessBound)

private theorem oneBit_hit {a v : Nat} (h : (1 <<< a).testBit v = true) : v = a := by
  rw [one_shift_test] at h
  exact of_decide_eq_true h

theorem rootCuts_feasible (rep : Fin n → Fin N) (input : ∀ v, rep v ∈ D.input)
    (separate : Function.Injective (fun v => D.endWire (rep v)))
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, S.Adj (rep a) (rep b))
    (graph zeros : Graph) (u maxExcess : Nat)
    (edgeSpec : ∀ a b : Fin n, rootEdge graph a.val b.val = true → S.Adj (rep a) (rep b))
    (noEdge : ∀ a b : Fin n, rootEdge zeros a.val b.val = true → ¬ S.Adj (rep a) (rep b))
    (unbranchSpec : ∀ a : Fin n, u.testBit a.val = true ↔ ¬ S.Branch (rep a))
    (excessBound : S.excess ≤ maxExcess) :
    Feasible (numberedRootModel S rep input separate neighbors graph zeros u maxExcess edgeSpec noEdge unbranchSpec
      excessBound) (rootCuts n graph zeros u) := by
  intro cut member
  rcases rootCuts_cases member with ⟨a,b,yes,rfl⟩ | ⟨a,unbranched,rfl⟩
  · have on : rootEdge graph a.val b.val = true := by
      simp only [branchPair,Bool.and_eq_true] at yes
      exact yes.2.2.2
    obtain ⟨g,x,y,ne,hx,hy⟩ := S.pair_crosses (input a) (input b) (edgeSpec a b on)
    refine ⟨⟨rfl,rfl⟩,⟨g.val,wireColor D g x⟩,⟨?_,?_,?_,?_⟩⟩
    · intro v vbit
      have same : v = a.val := oneBit_hit vbit
      subst v
      exact (actualSide_iff S rep g a _).mpr ⟨x,hx,rfl⟩
    · intro v vbit
      have same : v = b.val := oneBit_hit vbit
      subst v
      exact (actualSide_iff S rep g b _).mpr ⟨y,hy,wireColor_other hx.2.1 hy.2.1 ne⟩
    · intro v absent
      simp [pairCut] at absent
    · intro v absent
      simp [pairCut] at absent
  · obtain ⟨w,adj⟩ := neighbors a
    obtain ⟨g,exit⟩ := S.find_and_exit (input a) ((unbranchSpec a).mp unbranched) (input w) adj
    let endParent := D.endWire (rep a)
    have own : S.OnSide g (rep a) endParent := S.pin_occupies_side (input a) exit
    refine ⟨⟨rfl,rfl⟩,⟨g.val,wireColor D g endParent⟩,⟨?_,?_,?_,?_⟩⟩
    · intro v vbit
      have same : v = a.val := oneBit_hit vbit
      subst v
      exact (actualSide_iff S rep g a _).mpr ⟨endParent,own,rfl⟩
    · intro v vbit
      obtain ⟨vlt,neighbor⟩ := rootMask_bit.mp vbit
      let b : Fin n := ⟨v,vlt⟩
      obtain ⟨p,other,on⟩ := S.pin_neighbors_cross (input a) (input b)
        (edgeSpec a b neighbor) exit
      exact (actualSide_iff S rep g b _).mpr ⟨p,on,wireColor_other own.2.1 on.2.1 other.symm⟩
    · intro v vbit
      obtain ⟨vlt,forbidden⟩ := rootMask_bit.mp vbit
      let b : Fin n := ⟨v,vlt⟩
      apply Bool.eq_false_iff.mpr
      intro pos
      obtain ⟨p,active,color⟩ := (actualSide_iff S rep g b (wireColor D g endParent)).mp pos
      have equality : p = endParent := by
        by_contra nonsame
        have reverse : endParent ≠ p := fun same => nonsame same.symm
        have oth := wireColor_other own.2.1 active.2.1 reverse
        have impossible : wireColor D g endParent = !wireColor D g endParent :=
          color.symm.trans oth
        cases eval : wireColor D g endParent <;> simp [eval] at impossible
      have onEnd : S.OnSide g (rep b) (D.endWire (rep a)) := by
        rw [equality] at active
        exact active
      unfold pinBlocked at forbidden
      rw [Bool.or_eq_true] at forbidden
      rcases forbidden with alt | alt
      · rw [Bool.and_eq_true] at alt
        have noBranch : u.testBit b.val = true := alt.1
        have neVal : b.val ≠ a.val := of_decide_eq_true alt.2
        obtain ⟨w',adj'⟩ := neighbors b
        obtain ⟨gb,exitb⟩ := S.find_and_exit (input b) ((unbranchSpec b).mp noBranch) (input w') adj'
        have path := (D.unbranch_singleton (input b) exitb (D.endWire (rep a))).mp onEnd.2.2.1
        have ends := D.paths_join_at_end (D.end_spec (rep a)).1 path
        exact neVal (congrArg Fin.val (separate ends).symm)
      · obtain ⟨w,wmem,collision⟩ := List.any_eq_true.mp alt
        let c : Fin n := ⟨w,List.mem_range.mp wmem⟩
        rw [Bool.and_eq_true] at collision
        obtain ⟨aEdge,bAbsent⟩ := collision
        have reached := S.pin_own_side_dominates (input a) onEnd (rep c) (edgeSpec a c aEdge)
        rcases Bool.or_eq_true_iff.mp bAbsent with same | known
        · have eq : b = c := Fin.ext (beq_iff_eq.mp same)
          exact S.not_loop (input c) (eq ▸ reached)
        · exact noEdge b c known reached
    · intro v absent
      change (if pairedPin n graph u a.val then rootMask n (knownZero zeros a.val)
        else 0).testBit v = true at absent
      by_cases paired : pairedPin n graph u a.val = true
      · rw [if_pos paired] at absent
        obtain ⟨vlt, off⟩ := rootMask_bit.mp absent
        let c : Fin n := ⟨v,vlt⟩
        obtain ⟨j, mem, hit⟩ := List.any_eq_true.mp paired
        let b : Fin n := ⟨j,List.mem_range.mp mem⟩
        have edge := edgeSpec a b (Bool.and_eq_true_iff.mp hit).2
        obtain ⟨gb, otherExit⟩ := S.find_and_exit (input b)
          ((unbranchSpec b).mp (Bool.and_eq_true_iff.mp hit).1) (input a) (S.adj_symm edge)
        have sameGate := S.matching_exits (input a) (input b) edge exit otherExit
        subst gb
        have ends := S.pos_distinct_ends (input a) (input b) edge
        apply Bool.eq_false_iff.mpr
        intro on
        obtain ⟨p, active, color⟩ := (actualSide_iff S rep g c _).mp on
        have otherParent : p ≠ endParent := by
          intro eq
          rw [eq] at color
          cases val : wireColor D g endParent <;> simp [val] at color
        have memP := active.2.1
        rw [Sparse.parents_pair (D := D) exit otherExit ends, mem_insert, mem_singleton] at memP
        have sameParent := memP.resolve_left otherParent
        have signal : D.value {rep c} (D.endWire (rep b)) = true := sameParent ▸ active.2.2.1
        have adj := S.support_dominates (input b) signal (rep a) (S.adj_symm edge)
        rcases Bool.or_eq_true_iff.mp off with same | known
        · have eq : a = c := Fin.ext (beq_iff_eq.mp same)
          exact S.not_loop (input c) (eq ▸ adj)
        · exact noEdge a c known (S.adj_symm adj)
      · simp [paired] at absent

end Actual

def widenActualModel {cap wider : List Nat} (M : Model cap)
    (more : ∀ v, cap.getD v 0 ≤ wider.getD v 0) : Model wider where
  side := M.side
  opposite := M.opposite
  capacity := fun v gates hd hp => (M.capacity v gates hd hp).trans (more v)

theorem feasible_subboard {cap wider : List Nat} {M : Model cap} {full board : List Cut}
    (possible : Feasible M full) (subset : ∀ c ∈ board, c ∈ full)
    (more : ∀ v, cap.getD v 0 ≤ wider.getD v 0) :
    Feasible (widenActualModel M more) board := by
  intro c hc
  obtain ⟨hBare,k,painted⟩ := possible c (subset c hc)
  exact ⟨hBare,k,⟨painted.left,painted.right,painted.forbidsLeft,painted.forbidsRight⟩⟩

end Group4.CutCheck

namespace Group4.Fanout.OrderedCircuit.Sparse

open Finset
open scoped BigOperators

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

def activeExcess (x : Fin N) : Nat :=
  ∑ w ∈ S.active x, (D.outdeg w - 1)

def TightBoundary (x : Fin N) : Prop :=
  (leaving D.parents (S.active x)).card = 1 + S.activeExcess x

private theorem edge_count (A : Finset (Fin N)) (used : ∀ w ∈ A, 1 ≤ D.outdeg w) :
    (∑ g : Fin N, (D.parents g ∩ A).card) =
      (∑ w ∈ A, (D.outdeg w - 1)) + A.card := by
  rw [← sum_uses D.parents A]
  change (∑ w ∈ A, D.outdeg w) = _
  rw [card_eq_sum_ones A, ← sum_add_distrib]
  exact sum_congr rfl fun w hw => (Nat.sub_add_cancel (used w hw)).symm

private def LiveInput (_shape : D.Sparse) (x : Fin N) : Prop :=
  x ∈ D.input ∧ x ≠ _shape.spare

private theorem live_is_input {x : Fin N} (hx : S.LiveInput x) : x ∈ D.input :=
  hx.1

theorem active_used {x : Fin N} (hx : S.LiveInput x) {w : Fin N}
    (hw : w ∈ S.active x) : 1 ≤ D.outdeg w := by
  have hn : w ≠ S.output := by
    intro eq
    have on := S.active_eq.mp hw
    rw [eq, S.singletonFalse x (S.live_is_input hx)] at on
    contradiction
  have different : w ≠ S.spare := by
    intro eq
    subst w
    have on := S.active_eq.mp hw
    rw [D.inputValue _ _ S.spareInput, decide_eq_true_eq, mem_singleton] at on
    exact hx.2 on.symm
  exact S.everyWireUsed w hn different

private theorem leaving_parent {A : Finset (Fin N)} {g : Fin N}
    (h : g ∈ leaving D.parents A) : g ∉ A ∧ ∃ p ∈ A, p ∈ D.parents g := by
  simpa only [leaving,mem_filter,mem_univ,true_and] using h

theorem tight_parent_count {x g : Fin N} (hx : S.LiveInput x)
    (t : S.TightBoundary x) (hg : g ∈ S.active x) :
    (D.parents g ∩ S.active x).card ≤ 1 := by
  classical
  by_cases eq : g = x
  · subst g
    simp [D.inputParents _ (S.live_is_input hx)]
  let A := S.active x
  let B := leaving D.parents A
  let f (w : Fin N) := (D.parents w ∩ A).card
  have xIn : x ∈ A := S.active_eq.mpr (by simp [D.inputValue _ _ (S.live_is_input hx)])
  have takeA (w : Fin N) (hw : w ∈ A.erase x) : 1 ≤ f w :=
    card_pos.mpr (S.active_parent (S.live_is_input hx) w (mem_of_mem_erase hw) (ne_of_mem_erase hw))
  have takeB (w : Fin N) (hw : w ∈ B) : 1 ≤ f w := by
    obtain ⟨_,p,hp,hread⟩ := leaving_parent (D := D) hw
    exact card_pos.mpr ⟨p,mem_inter.mpr ⟨hread,hp⟩⟩
  have dis : Disjoint (A.erase x) B := by
    rw [Finset.disjoint_left]
    intro w ha hb
    exact (leaving_parent (D := D) hb).1 (mem_of_mem_erase ha)
  by_contra! failure
  have strict : A.card - 1 < ∑ w ∈ A.erase x, f w := by
    have grow := Finset.sum_lt_sum (s := A.erase x) (f := fun _ => 1) (g := f)
      takeA ⟨g,mem_erase.mpr ⟨eq,hg⟩,failure⟩
    simpa [card_erase_of_mem xIn] using grow
  have bCount : B.card ≤ ∑ w ∈ B, f w := by
    simpa using Finset.sum_le_sum (s := B) (f := fun _ => 1) (g := f) takeB
  have fit := Finset.sum_le_sum_of_subset (f := f) (subset_univ (A.erase x ∪ B))
  rw [sum_union dis] at fit
  have total : ∑ w : Fin N, f w = S.activeExcess x + A.card :=
    edge_count A (fun w hw => S.active_used hx hw)
  have budget : B.card = 1 + S.activeExcess x := t
  have Apos : 0 < A.card := card_pos.mpr ⟨x,xIn⟩
  omega

private theorem gate_not_input {g p : Fin N} (read : p ∈ D.parents g) : g ∉ D.input := by
  intro h
  simpa [D.inputParents _ h] using read

theorem active_or_of_tight {x g : Fin N} (hx : S.LiveInput x) (t : S.TightBoundary x)
    (gInput : g ∉ D.input) (on : g ∈ S.active x) : D.isOr g = true := by
  by_contra! hop
  have no : D.isOr g = false := Bool.eq_false_iff.mpr hop
  have all : D.parents g ⊆ S.active x := by
    have value := S.active_eq.mp on
    rw [D.gateValue _ _ gInput] at value
    intro p hp
    exact S.active_eq.mpr ((by simpa [no] using value :
      ∀ q ∈ D.parents g, D.value {x} q = true) p hp)
  have one := S.tight_parent_count hx t on
  rw [inter_eq_left.mpr all, D.parentsCard _ gInput] at one
  omega

theorem tight_onSide {x g p : Fin N} (hx : S.LiveInput x) (t : S.TightBoundary x)
    (op : D.isOr g = false) (read : p ∈ D.parents g) (active : p ∈ S.active x) :
    S.OnSide g x p := by
  refine ⟨op,read,S.active_eq.mp active,?_⟩
  intro q hq diff
  apply Bool.eq_false_iff.mpr
  intro qon
  have inputs := parent_pair_of_card read hq diff.symm
  have gInput := gate_not_input read
  have on : D.value {x} g = true := D.gate_true gInput ⟨p,read,S.active_eq.mp active⟩ (by
    intro _
    rw [inputs]
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact S.active_eq.mp active
    · have eq : w = q := mem_singleton.mp hw
      subst w
      exact qon)
  exact Bool.false_ne_true (op.symm.trans (S.active_or_of_tight hx t gInput (S.active_eq.mpr on)))

theorem onSide_transfer {v w g p : Fin N} (live : S.LiveInput v)
    (tight : S.TightBoundary v) (support : D.value {v} (D.endWire w) = true)
    (side : S.OnSide g w p) : S.OnSide g v p := by
  apply S.tight_onSide live tight side.1 side.2.1
  apply S.active_eq.mpr
  by_cases path : D.orPath w p
  · rcases D.end_or_follow (D.end_spec w) p path with rfl | ⟨next, step⟩
    · exact support
    · have same := D.unique_user step.1 side.2.1
      exact False.elim (Bool.false_ne_true (side.1.symm.trans (same ▸ step.2)))
  · have on := D.value_mono (P := {w}) (Q := {v,w}) (by simp) p side.2.2.1
    have endOn := D.value_mono (P := {v}) (Q := {v,w}) (by simp) (D.endWire w) support
    have stable := D.stable_off_end (D.end_spec w) (P := {v}) (Q := {v,w})
      (fun x _ ne => by simp [ne]) (support.trans endOn.symm) path
    exact stable.trans on

theorem tight_common_boundary_two {x y z p : Fin N}
    (hx : S.LiveInput x) (hy : S.LiveInput y) (hz : S.LiveInput z)
    (tx : S.TightBoundary x) (ty : S.TightBoundary y) (tz : S.TightBoundary z)
    (px : p ∈ S.active x) (py : p ∈ S.active y) (pz : p ∈ S.active z)
    (branch : 2 ≤ D.outdeg p) :
    ∃ g h, g ≠ h ∧
      (∃ a, S.OnSide g x a ∧ S.OnSide g y a ∧ S.OnSide g z a) ∧
      (∃ a, S.OnSide h x a ∧ S.OnSide h y a ∧ S.OnSide h z a) := by
  classical
  let A := S.active x ∩ (S.active y ∩ S.active z)
  let B := leaving D.parents A
  let f (w : Fin N) := (D.parents w ∩ A).card
  have pIn : p ∈ A := mem_inter.mpr ⟨px,mem_inter.mpr ⟨py,pz⟩⟩
  have parts {w : Fin N} (hw : w ∈ A) :
      w ∈ S.active x ∧ w ∈ S.active y ∧ w ∈ S.active z := by
    simpa only [A,mem_inter] using hw
  have f_le_one (g : Fin N) : f g ≤ 1 := by
    by_contra! big
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < f g by omega)
    have others : 0 < ((D.parents g ∩ A).erase a).card := by
      rw [card_erase_of_mem ha]
      exact Nat.sub_pos_of_lt big
    obtain ⟨b,hb⟩ := card_pos.mp others
    have hA := mem_inter.mp ha
    have hB := mem_inter.mp (mem_of_mem_erase hb)
    have pair := parent_pair_of_card hA.1 hB.1 (ne_of_mem_erase hb).symm
    have gInput := gate_not_input hA.1
    have gOn : g ∈ S.active x := S.active_eq.mpr (D.gate_true gInput
      ⟨a,hA.1,S.active_eq.mp (parts hA.2).1⟩ (by
        intro _
        rw [pair]
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact S.active_eq.mp (parts hA.2).1
        · have eq : w = b := mem_singleton.mp hw
          subst w
          exact S.active_eq.mp (parts hB.2).1))
    have small := S.tight_parent_count hx tx gOn
    have subsets : D.parents g ∩ A ⊆ D.parents g ∩ S.active x := by
      intro v hv
      exact mem_inter.mpr ⟨(mem_inter.mp hv).1,(parts (mem_inter.mp hv).2).1⟩
    exact (not_lt_of_ge ((card_le_card subsets).trans small)) big
  let least := A.min' ⟨p,pIn⟩
  have leastIn : least ∈ A := A.min'_mem _
  have zero : f least = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro w hw
    have fine := mem_inter.mp hw
    have le : least ≤ w := A.min'_le _ fine.2
    exact (not_lt_of_ge le) (D.earlier fine.1)
  have dis : Disjoint (A.erase least) B := by
    rw [Finset.disjoint_left]
    intro w wa wb
    exact (leaving_parent (D := D) wb).1 (mem_of_mem_erase wa)
  have sub := subset_univ (A.erase least ∪ B)
  have sumSub : (∑ w ∈ A.erase least ∪ B, f w) = ∑ w : Fin N, f w := by
    apply sum_subset sub
    intro w _ hn
    by_cases wIn : w ∈ A
    · have eq : w = least := by
        by_contra different
        exact hn (mem_union_left _ (mem_erase.mpr ⟨different,wIn⟩))
      simpa [eq] using zero
    · apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro v hv
      have edge := mem_inter.mp hv
      apply hn
      exact mem_union_right _ (by
        simpa only [B,leaving,mem_filter,mem_univ,true_and] using
          (show w ∉ A ∧ ∃ y ∈ A, y ∈ D.parents w from ⟨wIn,v,edge.2,edge.1⟩))
  have upper := Finset.sum_le_sum (s := A.erase least ∪ B) (f := f) (g := fun _ => 1)
    (fun w _ => f_le_one w)
  rw [sumSub, ← card_eq_sum_ones, card_union_of_disjoint dis, card_erase_of_mem leastIn] at upper
  have expense : 1 ≤ ∑ w ∈ A, (D.outdeg w - 1) := by
    have paid := single_le_sum (s := A) (f := fun v => D.outdeg v - 1) (fun _ _ => Nat.zero_le _) pIn
    omega
  have total := edge_count A (fun w hw => S.active_used hx (parts hw).1)
  change (∑ g : Fin N, f g) = _ at total
  have positive : 0 < A.card := card_pos.mpr ⟨p,pIn⟩
  have many : 2 ≤ B.card := by omega
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨h,hh⟩ := card_pos.mp (show 0 < (B.erase g).card by rw [card_erase_of_mem hg]; omega)
  have onSide (v : Fin N) (hv : v ∈ B) :
      ∃ a, S.OnSide v x a ∧ S.OnSide v y a ∧ S.OnSide v z a := by
    obtain ⟨out,a,inside,read⟩ := leaving_parent (D := D) hv
    obtain ⟨ax,ay,az⟩ := parts inside
    have vInput := gate_not_input read
    have isAnd : D.isOr v = false := by
      apply Bool.eq_false_iff.mpr
      intro isOr
      have orPass {k : Fin N} (kOn : a ∈ S.active k) : v ∈ S.active k := by
        apply S.active_eq.mpr
        apply D.gate_true vInput ⟨a,read,S.active_eq.mp kOn⟩
        intro conflict
        rw [isOr] at conflict
        contradiction
      exact out (mem_inter.mpr ⟨orPass ax,mem_inter.mpr ⟨orPass ay,orPass az⟩⟩)
    exact ⟨a,S.tight_onSide hx tx isAnd read ax,S.tight_onSide hy ty isAnd read ay,
      S.tight_onSide hz tz isAnd read az⟩
  exact ⟨g,h,(ne_of_mem_erase hh).symm,onSide g hg,onSide h (mem_of_mem_erase hh)⟩

end Group4.Fanout.OrderedCircuit.Sparse

namespace Group4.Fanout.OrderedCircuit.Sparse

open Finset
open scoped BigOperators

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

private def otherExcess (D : OrderedCircuit N) (T : Finset (Fin N)) (w : Fin N) : Nat :=
  D.outdeg w - 1 - (if w ∈ T then 1 else 0)

private theorem split_excess (A T : Finset (Fin N)) (hT : ∀ w ∈ T, 2 ≤ D.outdeg w) :
    (∑ w ∈ A, (D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A, otherExcess D T w := by
  have split (w : Fin N) : (D.outdeg w - 1) =
      (if w ∈ T then 1 else 0) + otherExcess D T w := by
    by_cases hit : w ∈ T
    · have pos := hT w hit
      simp only [otherExcess,hit,ite_true]
      omega
    · simp [otherExcess,hit]
  simp_rw [split]
  rw [sum_add_distrib]
  simp

theorem boundary_le_active_excess {x : Fin N} (hx : x ∈ D.input) :
    (leaving D.parents (S.active x)).card ≤ 1 + S.activeExcess x := by
  have xIn : x ∈ S.active x := S.active_eq.mpr (by simp [D.inputValue _ _ hx])
  exact leaving_le D.parents (S.active x) xIn (S.active_parent hx)

set_option maxHeartbeats 1500000 in
theorem saturated_boundary (T allowed : Finset (Fin N)) {cap : Nat}
    (within : S.excess ≤ cap) (hT : ∀ w ∈ T, 2 ≤ D.outdeg w)
    {v : Fin N} (input : v ∈ D.input)
    (limited : S.active v ∩ T ⊆ allowed)
    (enough : 1 + allowed.card + (cap - T.card) ≤ (leaving D.parents (S.active v)).card) :
    S.TightBoundary v ∧ allowed ⊆ S.active v ∧
      ∑ w ∈ S.active v, otherExcess D T w = cap - T.card := by
  have globalSplit := split_excess univ T hT
  rw [univ_inter] at globalSplit
  change S.excess = _ at globalSplit
  have localSplit : S.activeExcess v = (S.active v ∩ T).card +
      ∑ w ∈ S.active v, otherExcess D T w := split_excess (S.active v) T hT
  have fees := sum_le_sum_of_subset (f := otherExcess D T) (subset_univ (S.active v))
  have counts := card_le_card limited
  have boundary := S.boundary_le_active_excess input
  have exactCount : (S.active v ∩ T).card = allowed.card := by omega
  have equal : S.active v ∩ T = allowed := eq_of_subset_of_card_le limited exactCount.ge
  refine ⟨by unfold TightBoundary; omega, ?_, by omega⟩
  intro w hw
  rw [← equal] at hw
  exact (mem_inter.mp hw).1

theorem common_residual_branch (T X : Finset (Fin N)) {cap : Nat} (count : T.card < cap)
    (within : S.excess ≤ cap) (hT : ∀ w ∈ T, 2 ≤ D.outdeg w)
    (nonempty : X.Nonempty)
    (each : ∀ v ∈ X, S.TightBoundary v ∧
      ∑ w ∈ S.active v, otherExcess D T w = cap - T.card) :
    ∃ p, 2 ≤ D.outdeg p ∧ ∀ v ∈ X, p ∈ S.active v ∧ S.TightBoundary v := by
  obtain ⟨a, ha⟩ := nonempty
  have globalSplit := split_excess univ T hT
  rw [univ_inter] at globalSplit
  change S.excess = _ at globalSplit
  have paid : ∃ p ∈ S.active a, 0 < otherExcess D T p := by
    by_contra! none
    have zero : ∑ w ∈ S.active a, otherExcess D T w = 0 :=
      sum_eq_zero fun w hw => Nat.eq_zero_of_le_zero (none w hw)
    have := (each a ha).2
    omega
  obtain ⟨p, _, positive⟩ := paid
  refine ⟨p, by unfold otherExcess at positive; omega, ?_⟩
  intro v hv
  refine ⟨?_, (each v hv).1⟩
  by_contra absent
  have spent := sum_le_sum_of_subset (f := otherExcess D T)
    (subset_univ (insert p (S.active v)))
  rw [sum_insert absent, (each v hv).2] at spent
  omega

end Group4.Fanout.OrderedCircuit.Sparse

namespace Group4.Fanout.OrderedCircuit.Sparse

open Finset
open scoped BigOperators

variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)

theorem tight_group_boundaries (X : Finset (Fin N)) (p : Fin N)
    (nonempty : X.Nonempty) (input : ∀ x ∈ X, S.LiveInput x)
    (branch : 2 ≤ D.outdeg p)
    (each : ∀ x ∈ X, p ∈ S.active x ∧ S.TightBoundary x) :
    ∃ g h, g ≠ h ∧
      (∃ a, ∀ x ∈ X, S.OnSide g x a) ∧
      (∃ a, ∀ x ∈ X, S.OnSide h x a) := by
  classical
  obtain ⟨seed,seedIn⟩ := nonempty
  let A : Finset (Fin N) := univ.filter fun w => ∀ x ∈ X, w ∈ S.active x
  let B := leaving D.parents A
  let f (w : Fin N) := (D.parents w ∩ A).card
  have parts {w : Fin N} (hw : w ∈ A) (x : Fin N) (hx : x ∈ X) :
      w ∈ S.active x := (mem_filter.mp hw).2 x hx
  have pIn : p ∈ A := mem_filter.mpr ⟨mem_univ _,fun x hx => (each x hx).1⟩
  have f_le_one (g : Fin N) : f g ≤ 1 := by
    by_contra! big
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < f g by omega)
    have others : 0 < ((D.parents g ∩ A).erase a).card := by
      rw [card_erase_of_mem ha]
      exact Nat.sub_pos_of_lt big
    obtain ⟨b,hb⟩ := card_pos.mp others
    have hA := mem_inter.mp ha
    have hB := mem_inter.mp (mem_of_mem_erase hb)
    have pair := parent_pair_of_card hA.1 hB.1 (ne_of_mem_erase hb).symm
    have gInput := gate_not_input hA.1
    have gOn : g ∈ S.active seed := S.active_eq.mpr (D.gate_true gInput
      ⟨a,hA.1,S.active_eq.mp (parts hA.2 seed seedIn)⟩ (by
        intro _
        rw [pair]
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact S.active_eq.mp (parts hA.2 seed seedIn)
        · have eq : w = b := mem_singleton.mp hw
          subst w
          exact S.active_eq.mp (parts hB.2 seed seedIn)))
    have small := S.tight_parent_count (input seed seedIn) (each seed seedIn).2 gOn
    have subsets : D.parents g ∩ A ⊆ D.parents g ∩ S.active seed := by
      intro z hz
      exact mem_inter.mpr ⟨(mem_inter.mp hz).1,parts (mem_inter.mp hz).2 seed seedIn⟩
    exact (not_lt_of_ge ((card_le_card subsets).trans small)) big
  let least := A.min' ⟨p,pIn⟩
  have leastIn : least ∈ A := A.min'_mem _
  have zero : f least = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro w hw
    have fine := mem_inter.mp hw
    have le : least ≤ w := A.min'_le _ fine.2
    exact (not_lt_of_ge le) (D.earlier fine.1)
  have dis : Disjoint (A.erase least) B := by
    rw [Finset.disjoint_left]
    intro w wa wb
    exact (leaving_parent (D := D) wb).1 (mem_of_mem_erase wa)
  have sub := subset_univ (A.erase least ∪ B)
  have sumSub : (∑ w ∈ A.erase least ∪ B, f w) = ∑ w : Fin N, f w := by
    apply sum_subset sub
    intro w _ hn
    by_cases wIn : w ∈ A
    · have eq : w = least := by
        by_contra different
        exact hn (mem_union_left _ (mem_erase.mpr ⟨different,wIn⟩))
      simpa [eq] using zero
    · apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro v hv
      have edge := mem_inter.mp hv
      apply hn
      exact mem_union_right _ (by
        simpa only [B,leaving,mem_filter,mem_univ,true_and] using
          (show w ∉ A ∧ ∃ y ∈ A, y ∈ D.parents w from ⟨wIn,v,edge.2,edge.1⟩))
  have upper := Finset.sum_le_sum (s := A.erase least ∪ B) (f := f) (g := fun _ => 1)
    (fun w _ => f_le_one w)
  rw [sumSub, ← card_eq_sum_ones, card_union_of_disjoint dis, card_erase_of_mem leastIn] at upper
  have expense : 1 ≤ ∑ w ∈ A, (D.outdeg w - 1) := by
    have paid := single_le_sum (s := A) (f := fun v => D.outdeg v - 1) (fun _ _ => Nat.zero_le _) pIn
    omega
  have total := edge_count A (fun w hw => S.active_used (input seed seedIn) (parts hw seed seedIn))
  change (∑ g : Fin N, f g) = _ at total
  have positive : 0 < A.card := card_pos.mpr ⟨p,pIn⟩
  have many : 2 ≤ B.card := by omega
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨h,hh⟩ := card_pos.mp (show 0 < (B.erase g).card by rw [card_erase_of_mem hg]; omega)
  have onSide (v : Fin N) (hv : v ∈ B) :
      ∃ a, ∀ x ∈ X, S.OnSide v x a := by
    obtain ⟨out,a,inside,read⟩ := leaving_parent (D := D) hv
    have vInput := gate_not_input read
    have isAnd : D.isOr v = false := by
      apply Bool.eq_false_iff.mpr
      intro isOr
      apply out
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro x hx
      apply S.active_eq.mpr
      apply D.gate_true vInput ⟨a,read,S.active_eq.mp (parts inside x hx)⟩
      intro conflict
      rw [isOr] at conflict
      contradiction
    exact ⟨a,fun x hx => S.tight_onSide (input x hx) (each x hx).2 isAnd read (parts inside x hx)⟩
  exact ⟨g,h,(ne_of_mem_erase hh).symm,onSide g hg,onSide h (mem_of_mem_erase hh)⟩

end Group4.Fanout.OrderedCircuit.Sparse

namespace Target

open Group4.Fanout
open Group4.Finite Group4.CutCheck
open OrderedCircuit Finset
open scoped BigOperators

def capOverride (n : Nat) (caps : List Nat) (v replacement : Nat) : List Nat :=
  (List.range n).map fun i => if i = v then replacement else caps.getD i 0

theorem getCapOverride {n i : Nat} (caps : List Nat) (v replacement : Nat) (inside : i < n) :
    (capOverride n caps v replacement).getD i 0 =
      if i = v then replacement else caps.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa [capOverride] using inside)]
  simp [capOverride]

private noncomputable def actualModel {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} {g z : Graph} (fit : Extends K g z)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (within : S.excess ≤ certificateCap) :=
  numberedRootModel S K.classWire K.classWire_raw K.classWire_end_injective neighbors
    g z K.unbranchMask certificateCap fit.on fit.off K.unbranch_mask_bit within

private theorem actualFeasible {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} {g z : Graph} (fit : Extends K g z)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (within : S.excess ≤ certificateCap) :
    Feasible (actualModel fit neighbors within) (rootCuts n g z K.unbranchMask) :=
  rootCuts_feasible S K.classWire K.classWire_raw K.classWire_end_injective neighbors
    g z K.unbranchMask certificateCap fit.on fit.off K.unbranch_mask_bit within

private theorem demand_from_cut {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} {g z : Graph} (fit : Extends K g z)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b) (within : S.excess ≤ certificateCap) (v : Fin n) (trace : List Nat)
    (replay :
      let board := canonical (rootCuts n g z K.unbranchMask)
      let caps := rootCaps n certificateCap g z K.unbranchMask
      Group4.CutCheck.check (capOverride n caps v.val ((caps.getD v.val 0) - 1)) (board.length+1) board trace = some []) :
    (rootCaps n certificateCap g z K.unbranchMask).getD v.val 0 ≤
      (leaving D.parents (S.active (K.classWire v))).card := by
  by_contra! small
  let caps := rootCaps n certificateCap g z K.unbranchMask
  let model : Model (capOverride n caps v.val ((caps.getD v.val 0) - 1)) := {
    side := actualSide S K.classWire
    opposite := actualSide_opposite S K.classWire
    capacity := actualSide_capacity S K.classWire _ (by
      intro w gates counted
      rw [getCapOverride caps _ _ w.isLt]
      by_cases equal : w.val = v.val
      · have same : w = v := Fin.ext equal
        subst w
        rw [if_pos rfl]
        have sub : gates ⊆ leaving D.parents (S.active (K.classWire v)) := by
          intro g hg
          obtain ⟨a, on⟩ := counted g hg
          exact S.onSide_boundary on
        have small' : (leaving D.parents (S.active (K.classWire v))).card < caps.getD v.val 0 := small
        exact (card_le_card sub).trans (by omega)
      · rw [if_neg equal]
        exact root_capacity S K.classWire K.classWire_raw
          K.classWire_end_injective neighbors g z K.unbranchMask
          certificateCap fit.on fit.off K.unbranch_mask_bit within w gates counted)
  }
  have possible : Feasible model (rootCuts n g z K.unbranchMask) := by
    intro cut member
    obtain ⟨bare, witness, paint⟩ := actualFeasible fit neighbors within cut member
    exact ⟨bare,witness,⟨paint.left,paint.right,paint.forbidsLeft,paint.forbidsRight⟩⟩
  exact model_excluded replay model (feasible_canonical possible)

private theorem tagged_caps {cap : List Nat} (i : Nat) :
    cap.getD i 0 ≤ (cap ++ [1]).getD i 0 := by
  by_cases h : i < cap.length
  · rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _
      (by simp; omega : i < (cap ++ [1]).length)]
    rw [List.getElem_append_left h]
  · rw [List.getD_eq_default _ _ (by omega : cap.length ≤ i)]
    exact Nat.zero_le _

private theorem tagged_cap {cap : List Nat} :
    (cap ++ [1]).getD cap.length 0 = 1 := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp [List.getElem_append_right]

private def taggedModel {cap : List Nat} (M : Model cap) (gate : Nat) (color : Bool) :
    Model (cap ++ [1]) where
  side := fun g v b => if v = cap.length then decide (g = gate ∧ b = color) else M.side g v b
  opposite := by
    intro g v on
    by_cases h : v = cap.length
    · simp [h] at on ⊢
      simp [on.2.symm]
    · simpa [h] using M.opposite g v (by simpa [h] using on)
  capacity := by
    intro v gates unique hit
    by_cases last : v = cap.length
    · rw [last,tagged_cap]
      have subset : gates.toFinset ⊆ {gate} := by
        intro g hg
        obtain ⟨b,on⟩ := hit g (List.mem_toFinset.mp hg)
        simp [last] at on
        simpa using on.1
      simpa [List.toFinset_card_of_nodup unique] using card_le_card subset
    · exact (M.capacity v gates unique (by simpa [last] using hit)).trans (tagged_caps v)

private theorem rootCutInRange {n : Nat} {graph zeros : Graph} {u : Nat} {c : Cut}
    (h : c ∈ rootCuts n graph zeros u) (v : Nat) (out : n ≤ v) :
    c.posA.testBit v = false ∧ c.posB.testBit v = false ∧
      c.negA.testBit v = false ∧ c.negB.testBit v = false := by
  rcases rootCuts_cases h with ⟨a,b,_,rfl⟩ | ⟨a,_,rfl⟩
  · have neA : v ≠ a.val := by have := a.isLt; omega
    have neB : v ≠ b.val := by have := b.isLt; omega
    have hA : (1 <<< a.val).testBit v = false := Bool.eq_false_iff.mpr (neA ∘ oneBit_hit)
    have hB : (1 <<< b.val).testBit v = false := Bool.eq_false_iff.mpr (neB ∘ oneBit_hit)
    exact ⟨hA,hB,Nat.zero_testBit v,Nat.zero_testBit v⟩
  · have neA : v ≠ a.val := by have := a.isLt; omega
    have masks (p : Nat → Bool) : (rootMask n p).testBit v = false :=
      Bool.eq_false_iff.mpr (fun yes => (not_lt_of_ge out) (rootMask_bit.mp yes).1)
    have hA : (1 <<< a.val).testBit v = false := Bool.eq_false_iff.mpr (neA ∘ oneBit_hit)
    refine ⟨hA, masks _, masks _, ?_⟩
    by_cases paired : pairedPin n graph u a.val = true <;> simp [pinCut, paired, masks]

private theorem taggedFeasible {n : Nat} {graph zeros : Graph} {u : Nat} {caps : List Nat}
    (M : Model caps) (size : caps.length = n) (gate : Nat) (color : Bool)
    (positive : Feasible M (rootCuts n graph zeros u)) :
    Feasible (taggedModel M gate color) (rootCuts n graph zeros u) := by
  intro c hc
  obtain ⟨bare, witness, paint⟩ := positive c hc
  have noTag := rootCutInRange hc caps.length (by omega)
  refine ⟨bare,witness,⟨?_,?_,?_,?_⟩⟩
  · intro v h
    have ne : v ≠ caps.length := fun eq => Bool.false_ne_true (noTag.1.symm.trans (eq ▸ h))
    simpa [taggedModel,ne] using paint.left v h
  · intro v h
    have ne : v ≠ caps.length := fun eq => Bool.false_ne_true (noTag.2.1.symm.trans (eq ▸ h))
    simpa [taggedModel,ne] using paint.right v h
  · intro v h
    have ne : v ≠ caps.length := fun eq => Bool.false_ne_true (noTag.2.2.1.symm.trans (eq ▸ h))
    simpa [taggedModel,ne] using paint.forbidsLeft v h
  · intro v h
    have ne : v ≠ caps.length := fun eq => Bool.false_ne_true (noTag.2.2.2.symm.trans (eq ▸ h))
    simpa [taggedModel,ne] using paint.forbidsRight v h

def positiveTag (n mask : Nat) : Cut := ⟨mask ||| (1 <<< n),0,0,0,0,0⟩
def negativeTag (n mask : Nat) : Cut := ⟨mask,0,1 <<< n,0,0,0⟩

private theorem sharedCuts_feasible {n mask : Nat} {graph zeros : Graph} {u : Nat} {caps : List Nat}
    (M : Model caps) (size : caps.length = n)
    (scope : ∀ v, mask.testBit v = true → v < n)
    (positive : Feasible M (rootCuts n graph zeros u)) {g h : Nat} (different : g ≠ h)
    {colorG colorH : Bool}
    (sharedG : ∀ v, mask.testBit v = true → M.side g v colorG = true)
    (sharedH : ∀ v, mask.testBit v = true → M.side h v colorH = true) :
    Feasible (taggedModel M g colorG)
      (positiveTag n mask :: negativeTag n mask :: rootCuts n graph zeros u) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | tail
  · refine ⟨⟨rfl,rfl⟩,⟨g,colorG⟩,⟨?_,?_,?_,?_⟩⟩
    · intro v bit
      rw [positiveTag,Nat.testBit_or,Bool.or_eq_true] at bit
      rcases bit with original | tag
      · have ne : v ≠ caps.length := by have := scope v original; omega
        simpa [taggedModel,ne] using sharedG v original
      · have equal : v = n := oneBit_hit tag
        simp [taggedModel,equal,size]
    · simp [positiveTag]
    · simp [positiveTag]
    · simp [positiveTag]
  · rcases List.mem_cons.mp tail with rfl | rest
    · refine ⟨⟨rfl,rfl⟩,⟨h,colorH⟩,⟨?_,?_,?_,?_⟩⟩
      · intro v bit
        have ne : v ≠ caps.length := by have := scope v bit; omega
        simpa [taggedModel,ne] using sharedH v bit
      · simp [negativeTag]
      · intro v bit
        have equal : v = n := oneBit_hit bit
        simp [taggedModel,equal,size,Ne.symm different]
      · simp [negativeTag]
    · exact taggedFeasible M size g colorG positive c rest

structure DemandTrace where
  vertex : Nat
  trace : List Nat

structure SharedCore where
  source : Nat
  demands : List DemandTrace
  omitted : List Cut
  trace : List Nat

def SharedCore.mask (c : SharedCore) : Nat := maskOf (c.demands.map DemandTrace.vertex)

private def transferMask (n : Nat) (g z : Graph) (u : Nat)
    (demands : List DemandTrace) (original : Nat) : Nat :=
  original ||| maskOf ((demands.filter fun e =>
    (List.range n).any fun j => original.testBit j && rootEligible n g z u e.vertex j).map
      DemandTrace.vertex)

private def transferCut (n : Nat) (g z : Graph) (u : Nat)
    (demands : List DemandTrace) (cut : Cut) : Cut :=
  ⟨transferMask n g z u demands cut.posA, transferMask n g z u demands cut.posB,
    cut.negA, cut.negB, cut.pinA, cut.pinB⟩

private theorem transferFeasible {n : Nat} {g z : Graph} {u : Nat} {caps : List Nat}
    {M : Model caps} {board : List Cut} {demands : List DemandTrace}
    (positive : Feasible M board)
    (move : ∀ e ∈ demands, ∀ j < n, rootEligible n g z u e.vertex j = true →
      ∀ gate side, M.side gate j side = true → M.side gate e.vertex side = true) :
    Feasible M (board.map (transferCut n g z u demands)) := by
  intro c hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
  obtain ⟨bare, key, paint⟩ := positive b hb
  have extra {mask gate : Nat} {side : Bool}
      (base : ∀ v, mask.testBit v = true → M.side gate v side = true)
      (v : Nat) (on : (transferMask n g z u demands mask).testBit v = true) :
      M.side gate v side = true := by
    rw [transferMask, Nat.testBit_or, Bool.or_eq_true] at on
    rcases on with hit | hit
    · exact base v hit
    · rw [maskOf_bit, decide_eq_true_eq] at hit
      obtain ⟨e, he, eq⟩ := List.mem_map.mp hit
      subst v
      obtain ⟨j, hj, ok⟩ := List.any_eq_true.mp (List.mem_filter.mp he).2
      exact move e (List.mem_filter.mp he).1 j (List.mem_range.mp hj)
        (Bool.and_eq_true_iff.mp ok).2 gate side (base j (Bool.and_eq_true_iff.mp ok).1)
  exact ⟨bare, key, ⟨extra paint.left, extra paint.right, paint.forbidsLeft, paint.forbidsRight⟩⟩

private def consistent (cut : Cut) : Bool :=
  (cut.posA &&& cut.posB == 0) && (cut.posA &&& cut.negA == 0) &&
    (cut.posB &&& cut.negB == 0)

private theorem all_consistent {caps : List Nat} {M : Model caps} {board : List Cut}
    (feasible : Feasible M board) : board.all consistent = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨_, ⟨g,side⟩, paint⟩ := feasible c hc
  simp only [consistent, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨noOverlap (fun v l r => noDouble M (paint.left v l) (paint.right v r)),
    noOverlap (fun v l r => Bool.false_ne_true ((paint.forbidsLeft v r).symm.trans (paint.left v l)))⟩,
    noOverlap (fun v l r => Bool.false_ne_true ((paint.forbidsRight v r).symm.trans (paint.right v l)))⟩

def SharedCore.check (g z : Graph) (u : Nat) (c : SharedCore) : Bool :=
  let n := g.length
  let board := rootCuts n g z u
  let caps := rootCaps n certificateCap g z u
  let basic := canonical board
  let tagged := (canonical (positiveTag n c.mask :: negativeTag n c.mask :: board)).filter fun k => !c.omitted.contains k
  (if c.source = n then decide (rootBranchCount n u < certificateCap)
    else decide (c.source < n ∨ c.source = n + 1)) &&
    !c.demands.isEmpty &&
    c.demands.all (fun e => decide (e.vertex < n) && !u.testBit e.vertex &&
      (decide (n ≤ c.source) || rootEligible n g z u e.vertex c.source) &&
      Group4.CutCheck.check (capOverride n caps e.vertex (caps.getD e.vertex 0 - 1))
        (basic.length+1) basic e.trace == some []) &&
    (if c.source = n + 1 then
      let moved := canonical (board.map (transferCut n g z u c.demands))
      !moved.all consistent ||
        Group4.CutCheck.check caps (moved.length+1) moved c.trace == some []
    else Group4.CutCheck.check (caps ++ [1]) (tagged.length+1) tagged c.trace == some [])

set_option maxHeartbeats 1500000 in
theorem SharedCore.excluded {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (c : SharedCore) {K : Numbered S n} {G Z : Graph} (fit : Extends K G Z)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (within : S.excess ≤ certificateCap)
    (good : c.check G Z K.unbranchMask = true) : False := by
  classical
  have width := fit.1
  subst n
  cases c with
  | mk source demands omitted trace =>
    dsimp only [SharedCore.check] at good
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at good
    obtain ⟨⟨⟨sourceOk,nonempty⟩,tests⟩,done⟩ := good
    let B : Finset (Fin G.length) := univ.filter fun a => !K.unbranchMask.testBit a.val = true
    let terminal (a : Fin G.length) := D.endWire (K.classWire a)
    let T := B.image terminal
    let mask := maskOf (demands.map DemandTrace.vertex)
    let indices : Finset (Fin G.length) := univ.filter fun a => mask.testBit a.val = true
    let X : Finset (Fin N) := indices.image K.classWire
    have inj : Function.Injective terminal := fun a b same => K.classWire_end_injective same
    have cardT : T.card = rootBranchCount G.length K.unbranchMask := by
      change (B.image terminal).card = _
      rw [card_image_of_injective B inj]
      exact (count_range_mask G.length (fun a => !K.unbranchMask.testBit a)).symm
    have branch (q : Fin N) (hq : q ∈ T) : 2 ≤ D.outdeg q := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
      have no : !K.unbranchMask.testBit a.val = true := (mem_filter.mp ha).2
      by_contra! small
      have un : ¬ S.Branch (K.classWire a) := by
        unfold Sparse.Branch
        exact not_le.mpr small
      rw [(K.unbranch_mask_bit a).mpr un] at no
      contradiction
    let eligible (x : Fin G.length) := rootEligible G.length G Z K.unbranchMask x.val
    let choices (x : Fin G.length) := (univ : Finset (Fin G.length)).filter fun a => eligible x a.val = true
    have limited (x : Fin G.length) :
        S.active (K.classWire x) ∩ T ⊆ (choices x).image terminal := by
      intro q hq
      obtain ⟨active,hit⟩ := mem_inter.mp hq
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hit
      have on := S.active_eq.mp active
      apply mem_image.mpr
      refine ⟨a, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      unfold eligible rootEligible
      apply Bool.and_eq_true_iff.mpr
      refine ⟨(mem_filter.mp ha).2,List.all_eq_true.mpr ?_⟩
      intro j hj
      let y : Fin G.length := ⟨j,List.mem_range.mp hj⟩
      by_cases edge : rootEdge G a.val y.val = true
      · apply Bool.or_eq_true_iff.mpr
        right
        cases off : knownZero Z x.val y.val
        · rfl
        exfalso
        have hit := S.support_dominates (K.classWire_raw a) on _ (fit.on a y edge)
        rcases Bool.or_eq_true_iff.mp off with same | known
        · have eq : x = y := Fin.ext (beq_iff_eq.mp same)
          exact S.not_loop (K.classWire_raw y) (eq ▸ hit)
        · exact fit.off x y known hit
      · simp [show rootEdge G a.val j = false from Bool.eq_false_iff.mpr edge]
    have demandInfo (e : DemandTrace) (he : e ∈ demands) :
        e.vertex < G.length ∧ K.unbranchMask.testBit e.vertex = false ∧
        (G.length ≤ source ∨ rootEligible G.length G Z K.unbranchMask e.vertex source = true) ∧
        let board := canonical (rootCuts G.length G Z K.unbranchMask)
        let caps := rootCaps G.length certificateCap G Z K.unbranchMask
        Group4.CutCheck.check (capOverride G.length caps e.vertex (caps.getD e.vertex 0 - 1))
          (board.length+1) board e.trace = some [] := by
      have he' := List.all_eq_true.mp tests e he
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
        Bool.or_eq_true] at he'
      rcases he' with ⟨⟨⟨inside,forked⟩,origin⟩,replay⟩
      exact ⟨inside,forked,origin,replay⟩
    have toDemand (v : Nat) (h : mask.testBit v = true) :
        ∃ e ∈ demands, e.vertex = v := by
      change (maskOf (demands.map DemandTrace.vertex)).testBit v = true at h
      rw [maskOf_bit,decide_eq_true_eq] at h
      exact List.mem_map.mp h
    have nonemptyX : X.Nonempty := by
      cases demands with
      | nil => simp at nonempty
      | cons head tail =>
        have h : head ∈ head :: tail := List.mem_cons_self
        let a : Fin G.length := ⟨head.vertex,(demandInfo head h).1⟩
        refine ⟨K.classWire a,mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩⟩
        change (maskOf ((head :: tail).map DemandTrace.vertex)).testBit head.vertex = true
        rw [maskOf_bit,decide_eq_true_eq]
        exact List.mem_map_of_mem h
    have hasDemand (a : Fin G.length) (ha : a ∈ indices) :
        ∃ e ∈ demands, e.vertex = a.val := toDemand _ (mem_filter.mp ha).2
    have input : ∀ x ∈ X, S.LiveInput x := by
      intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact ⟨K.classWire_raw a, K.classWire_not_spare a⟩

    have saturated (a : Fin G.length) (ha : a ∈ indices) :
        S.TightBoundary (K.classWire a) ∧
        (choices a).image terminal ⊆ S.active (K.classWire a) ∧
        ∑ w ∈ S.active (K.classWire a), Sparse.otherExcess D T w = certificateCap - T.card := by
      obtain ⟨e,he,equal⟩ := hasDemand a ha
      obtain ⟨_, forked, _, replay⟩ := demandInfo e he
      have enough := demand_from_cut fit neighbors within a e.trace (equal ▸ replay)
      rw [rootCaps_get _ _ _ _ a.isLt] at enough
      have forkedAt : K.unbranchMask.testBit a.val = false := equal ▸ forked
      simp only [rootCap, forkedAt, Bool.false_eq_true, if_false] at enough
      have size : ((choices a).image terminal).card =
          (List.range G.length).countP (eligible a) := by
        rw [card_image_of_injective _ inj]
        exact (count_range_mask G.length (eligible a)).symm
      apply S.saturated_boundary T _ within branch (K.classWire_raw a) (limited a)
      rw [size, cardT]
      simpa only [eligible, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using enough
    by_cases transfer : source = G.length + 1
    · rw [if_pos transfer] at done
      let M := actualModel fit neighbors within
      have moved := feasible_canonical (transferFeasible (actualFeasible fit neighbors within)
        (demands := demands) (fun e he j hj permitted gate side on => by
          let a : Fin G.length := ⟨e.vertex, (demandInfo e he).1⟩
          let b : Fin G.length := ⟨j,hj⟩
          have aIn : a ∈ indices := by
            apply mem_filter.mpr
            refine ⟨mem_univ _, ?_⟩
            simp only [mask, maskOf_bit, decide_eq_true_eq]
            exact List.mem_map_of_mem he
          have supported := (saturated a aIn).2.1
            (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, permitted⟩ : b ∈ choices a))
          have gOk := (actualSide_bounds S K.classWire on).1
          let g' : Fin N := ⟨gate,gOk⟩
          obtain ⟨p, paints, color⟩ := (actualSide_iff S K.classWire g' b side).mp on
          have live := input _ (mem_image_of_mem _ aIn)
          have shifted := S.onSide_transfer live (saturated a aIn).1 (S.active_eq.mp supported) paints
          exact (actualSide_iff S K.classWire g' a side).mpr ⟨p,shifted,color⟩))
      rcases Bool.or_eq_true_iff.mp done with impossible | checked
      · simp [all_consistent moved] at impossible
      · exact model_excluded (beq_iff_eq.mp checked) M moved
    rw [if_neg transfer] at done
    have origin : ∃ p, 2 ≤ D.outdeg p ∧ ∀ x ∈ X, p ∈ S.active x ∧ S.TightBoundary x := by
      by_cases extra : source = G.length
      · have count : T.card < certificateCap := by
          rw [cardT]
          simpa [extra] using sourceOk
        apply S.common_residual_branch T X count within branch nonemptyX
        intro x hx
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
        exact ⟨(saturated a ha).1,(saturated a ha).2.2⟩
      · have sourceValid : source < G.length ∨ source = G.length + 1 := by
          simpa [extra] using sourceOk
        have inside := sourceValid.resolve_right transfer
        let j : Fin G.length := ⟨source, inside⟩
        have select (a : Fin G.length) (ha : a ∈ indices) : j ∈ choices a := by
          obtain ⟨e,he,equal⟩ := hasDemand a ha
          have hit := ((demandInfo e he).2.2.1).resolve_left (by omega)
          rw [equal] at hit
          exact mem_filter.mpr ⟨mem_univ _, hit⟩
        obtain ⟨x,hx⟩ := nonemptyX
        obtain ⟨a,ha,_⟩ := mem_image.mp hx
        have jB : j ∈ B := mem_filter.mpr ⟨mem_univ _, (Bool.and_eq_true_iff.mp (mem_filter.mp (select a ha)).2).1⟩
        refine ⟨terminal j, branch _ (mem_image_of_mem _ jB), ?_⟩
        intro v hv
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
        have info := saturated b hb
        exact ⟨info.2.1 (mem_image_of_mem _ (select b hb)),info.1⟩
    obtain ⟨shared,big,each⟩ := origin
    obtain ⟨g,h,different,⟨a,onG⟩,⟨b,onH⟩⟩ :=
      S.tight_group_boundaries X shared nonemptyX input big each
    let M := actualModel fit neighbors within
    let caps := rootCaps G.length certificateCap G Z K.unbranchMask
    have size : caps.length = G.length := by simp [caps,rootCaps]
    have scope (v : Nat) (bit : mask.testBit v = true) : v < G.length := by
      obtain ⟨e,he,rfl⟩ := toDemand v bit
      exact (demandInfo e he).1
    let colorG := wireColor D g a
    let colorH := wireColor D h b
    have sharedG (v : Nat) (bit : mask.testBit v = true) : M.side g.val v colorG = true := by
      let q : Fin G.length := ⟨v,scope v bit⟩
      have hit : K.classWire q ∈ X := mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,bit⟩,rfl⟩
      exact (actualSide_iff S K.classWire g q colorG).mpr ⟨a,onG _ hit,rfl⟩
    have sharedH (v : Nat) (bit : mask.testBit v = true) : M.side h.val v colorH = true := by
      let q : Fin G.length := ⟨v,scope v bit⟩
      have hit : K.classWire q ∈ X := mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,bit⟩,rfl⟩
      exact (actualSide_iff S K.classWire h q colorH).mpr ⟨b,onH _ hit,rfl⟩
    have positive := sharedCuts_feasible M size scope (actualFeasible fit neighbors within)
      (fun eq => different (Fin.ext eq)) sharedG sharedH
    exact model_excluded (by simpa only [beq_iff_eq, SharedCore.mask, mask] using done)
      _ (fun k hk => feasible_canonical positive k (List.mem_filter.mp hk).1)

end Target

namespace Target

open Group4.Fanout Group4.Finite Group4.CutCheck

private theorem line_neighbors_row : ∀ r : Fin 6, ∃ c : Fin 5,
    bitEdge r.val c.val = true := by decide +kernel

private theorem line_neighbors_col : ∀ c : Fin 5, ∃ r : Fin 6,
    bitEdge r.val c.val = true := by decide +kernel

private theorem Realization.neighbors {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) (a : K.Class) : ∃ b : K.Class, K.numbered.classAdj a b := by
  let v := K.classRaw a
  have eq : K.classIndex v = a := K.classIndex_raw a
  by_cases isRow : v.val < 6
  · let r : Fin 6 := ⟨v.val,isRow⟩
    have vr : v = Fin.castAdd 5 r := Fin.ext rfl
    obtain ⟨c,edge⟩ := line_neighbors_row r
    refine ⟨K.classIndex (Fin.natAdd 6 c), ?_⟩
    rw [← eq, vr]
    exact (K.class_adj_on_original _ _).mpr ((K.table_agreement r c).mpr edge)
  · let c : Fin 5 := ⟨v.val-6,by have := v.isLt; omega⟩
    have vc : v = Fin.natAdd 6 c := by
      apply Fin.ext
      simp [c]
      omega
    obtain ⟨r,edge⟩ := line_neighbors_col c
    refine ⟨K.classIndex (Fin.castAdd 5 r), ?_⟩
    rw [← eq, vc]
    exact (K.class_adj_on_original _ _).mpr (S.adj_symm ((K.table_agreement r c).mpr edge))

private def selectedCuts (m : Nat) : List Cut → List Cut
  | [] => []
  | c :: cs => if m % 2 = 1 then c :: selectedCuts (m/2) cs else selectedCuts (m/2) cs

private theorem selected_mem {c : Cut} {cs : List Cut} {m : Nat}
    (h : c ∈ selectedCuts m cs) : c ∈ cs := by
  induction cs generalizing m with
  | nil => simp [selectedCuts] at h
  | cons a cs ih =>
    rw [selectedCuts] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | old
      · simp
      · exact List.mem_cons_of_mem _ (ih old)
    · exact List.mem_cons_of_mem _ (ih h)

structure CutCore where
  mask : Nat
  trace : List Nat

def CutCore.check (g z : Graph) (u : Nat) (c : CutCore) : Bool :=
  let cs := selectedCuts c.mask (canonical (rootCuts g.length g z u))
  Group4.CutCheck.check (rootCaps g.length certificateCap g z u)
    (cs.length + 1) cs c.trace == some []

theorem CutCore.excludes {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} {g z : Graph} (fit : Extends K g z)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (bound : S.excess ≤ certificateCap) {core : CutCore}
    (checked : core.check g z K.unbranchMask = true) : False := by
  have width := fit.1
  subst n
  let separate := K.classWire_end_injective
  let pos := fun a b h => fit.on a b h
  let neg := fun a b h => fit.off a b h
  let label := fun a => K.unbranch_mask_bit a
  let model := numberedRootModel S K.classWire K.classWire_raw separate neighbors g z
    K.unbranchMask certificateCap pos neg label bound
  have good : Feasible model (rootCuts g.length g z K.unbranchMask) :=
    rootCuts_feasible S K.classWire K.classWire_raw separate neighbors g z
      K.unbranchMask certificateCap pos neg label bound
  exact model_excluded (beq_iff_eq.mp checked) model
    (fun c hc => feasible_canonical good c (selected_mem hc))

end Target
end PEqualNP.Outside.V_meta_124500__k16
namespace PEqualNP.Outside.V_meta_124500__k16
open Group4.Fanout OrderedCircuit
open Group4.Finite Finset GraphSearch
open scoped BigOperators
namespace ReducedGraph

section Packing
variable [cfg : TargetWord]
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) (f : Fin N → Nat)
def onW : Finset (Fin N) := univ.filter fun v => f v ≠ 0
def expensive : Finset (Fin N) := (onW f).filter fun v => (D.parents v ∩ onW f).card = 2
theorem countExp (fout : f S.output ≠ 0)
    (parentOn : ∀ v ∈ onW f, v ∉ D.input → 0 < (D.parents v ∩ onW f).card) :
    (expensive (D:=D) f).card + 1 ≤ (onW f ∩ D.input).card + S.excess := by
  classical
  let A := onW f
  let E := expensive (D:=D) f
  let G := A \ D.input
  have out : S.output ∈ A := mem_filter.mpr ⟨mem_univ _,fout⟩
  have paid : G.card + E.card ≤ ∑ w : Fin N, (D.parents w ∩ A).card := by
    have low := sum_le_sum (s:=univ) (f:=fun w : Fin N => (if w ∈ G then 1 else 0) + (if w ∈ E then 1 else 0))
      (g:=fun w => (D.parents w ∩ A).card) (by
        intro w _
        by_cases he : w ∈ E
        · have two := (mem_filter.mp he).2
          change (D.parents w ∩ A).card = 2 at two
          by_cases hg : w ∈ G <;> simp [he,hg,two]
        · by_cases hg : w ∈ G
          · have h := mem_sdiff.mp hg
            simpa [hg,he] using parentOn w h.1 h.2
          · simp [hg,he])
    simpa [sum_add_distrib,sum_boole] using low
  have total := sum_uses D.parents A
  change (∑ w ∈ A, D.outdeg w) = _ at total
  have hout : D.outdeg S.output = 0 := by simp [outdeg,S.outputNoUsers]
  have er := sum_erase_add A D.outdeg out
  rw [hout, Nat.add_zero] at er
  have spend : (∑ w ∈ A.erase S.output, D.outdeg w) ≤ (A.erase S.output).card + S.excess := by
    have low := sum_le_sum (s:=A.erase S.output) (f:=D.outdeg) (g:=fun w => 1+(D.outdeg w-1)) (by intro w _; omega)
    have hi := sum_le_sum_of_subset (f:=fun w => D.outdeg w-1) (subset_univ (A.erase S.output))
    unfold Sparse.excess
    simp only [sum_add_distrib,sum_const_nat,Nat.mul_one] at low
    omega
  rw [←total,←er] at paid
  have part := card_sdiff_add_card_inter A D.input
  have ecard := card_erase_add_one out
  change G.card + (A ∩ D.input).card = A.card at part
  change E.card + 1 ≤ (A ∩ D.input).card + S.excess
  omega

theorem produce {target m : Nat} {base : Set Nat}
    (hz : 0 ∈ base) (raw : ∀ v ∈ D.input, f v ∈ base)
    (binary : ∀ v, v ∉ D.input → ∃ a b, a ≠ b ∧ D.parents v = {a,b} ∧ f v = op (D.isOr v) (f a) (f b))
    (finish : f S.output = target) :
    Sol Z0 m target (expensive (D:=D) f).card base := by
  classical
  let E := expensive (D:=D) f
  let after (i : Nat) := E.filter fun w => i ≤ w.val
  have go : ∀ k i : Nat, N = i+k → ∀ pool : Set Nat, base ⊆ pool →
      (∀ w : Fin N, w.val < i → f w ∈ pool) → Sol Z0 m target (after i).card pool := by
    intro k
    induction k with
    | zero =>
      intro i range pool _ haveOld
      exact .done (finish ▸ haveOld S.output (by omega))
    | succ k ih =>
      intro i hLen pool inc old
      let w : Fin N := ⟨i,by omega⟩
      have nextLen : N = i+1+k := by omega
      have split (g : Fin N) (hg : g.val < i+1) : g.val < i ∨ g = w := by
        by_cases lt : g.val < i
        · exact Or.inl lt
        · exact Or.inr (Fin.ext (by dsimp [w]; omega))
      have skip (hmem : f w ∈ pool) : Sol Z0 m target (after i).card pool := by
        apply (ih (i+1) nextLen pool inc (fun g hg => (split g hg).elim (old g) (fun e => e ▸ hmem))).mono _ (Set.Subset.rfl)
        apply card_le_card
        intro x hx
        exact mem_filter.mpr ⟨(mem_filter.mp hx).1,by have := (mem_filter.mp hx).2; omega⟩
      by_cases input : w ∈ D.input
      · exact skip (inc (raw w input))
      obtain ⟨a,b,ab,hp,hf⟩ := binary w input
      have ha := D.earlier (w:=w) (v:=a) (hp ▸ (mem_insert_self _ _))
      have hb := D.earlier (w:=w) (v:=b) (hp ▸ (by simp : b ∈ ({a,b}:Finset _)))
      have hA := old a ha
      have hB := old b hb
      by_cases zer : f w = 0
      · exact skip (zer ▸ inc hz)
      by_cases za : f a = 0
      · cases d : D.isOr w <;> simp [op, d,za] at hf
        · exact (zer hf).elim
        · exact skip (hf ▸ hB)
      by_cases zb : f b = 0
      · cases d : D.isOr w <;> simp [op,d,zb] at hf
        · exact (zer hf).elim
        · exact skip (hf ▸ hA)
      have e : w ∈ E := by
        apply mem_filter.mpr; refine ⟨mem_filter.mpr ⟨mem_univ _,zer⟩,?_⟩
        have sub : ({a,b}:Finset _) ⊆ onW f := by
          intro x hx
          rcases (by simpa only [mem_insert,mem_singleton] using hx : x=a ∨ x=b) with rfl | rfl
          · exact mem_filter.mpr ⟨mem_univ _,za⟩
          · exact mem_filter.mpr ⟨mem_univ _,zb⟩
        rw [hp,inter_eq_left.mpr sub]; simp [ab]
      have eq : after i = insert w (after (i+1)) := by
        ext x
        simp only [after,mem_filter,mem_insert]
        constructor
        · intro ⟨hx,h⟩
          by_cases same : x = w
          · exact Or.inl same
          · exact Or.inr ⟨hx,by
              have ne : x.val ≠ i := fun he => same (Fin.ext he)
              omega⟩
        · rintro (rfl | ⟨hx,h⟩)
          · exact ⟨e,le_rfl⟩
          · exact ⟨hx,by omega⟩
      have off : w ∉ after (i+1) := by simp [after,w]
      rw [eq,card_insert_of_notMem off]
      apply Sol.bi hA hB (E5 (D.isOr w) _ _)
      apply ih (i+1) nextLen _ (fun x hx => Or.inr (inc hx))
      intro g hg
      rcases split g hg with before | rfl
      · exact Or.inr (old g before)
      · exact Or.inl hf
  have ans := go N 0 (by omega) base Set.Subset.rfl (by simp)
  simpa [after,E] using ans
end Packing
end ReducedGraph
open Group4.Fanout OrderedCircuit
open Group4.Finite Finset GraphSearch
namespace ReducedGraph

def points (q : Fin 36) : Fin 8 × Fin 8 :=
  ([(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),
    (1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),
    (2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(3,3),(3,4),(3,5),(3,6),(3,7),
    (4,4),(4,5),(4,6),(4,7),(5,5),(5,6),(5,7),(6,6),(6,7),(7,7)] :
    List (Fin 8 × Fin 8)).getD q.val (0,0)

def pack (b : Fin 36 → Bool) : Nat := maskOf (((List.finRange 36).filter b).map Fin.val)

private theorem pack_bit (b : Fin 36 → Bool) (i : Nat) :
    (pack b).testBit i = if h : i < 36 then b ⟨i,h⟩ else false := by
  rw [pack,maskOf_bit]
  by_cases h : i < 36
  · simp only [dif_pos h]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,List.mem_map,List.mem_filter,List.mem_finRange,true_and]
    constructor
    · rintro ⟨⟨_,hi⟩,on,rfl⟩; exact on
    · exact fun on => ⟨⟨i,h⟩,on,rfl⟩
  · simp only [dif_neg h,decide_eq_false_iff_not,List.mem_map]
    exact fun ⟨q,_,eq⟩ => h (eq ▸ q.isLt)

private theorem inputs_ok (k : Fin 8) :
    ∃ x ∈ rawP, x &&& FULL = pack (fun q => decide (k=(points q).1 ∨ k=(points q).2)) := by
  have all : ∀ j : Fin 8, rawP.any (fun x =>
      x &&& FULL == pack (fun q => decide (j=(points q).1 ∨ j=(points q).2))) = true := by decide
  obtain ⟨x,hx,h⟩ := List.any_eq_true.mp (all k)
  exact ⟨x,hx,beq_iff_eq.mp h⟩

theorem residual_impossible {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Numbered S 8) (gg : Graph) (word : Nat)
    (samples_ok : pack (fun q => arc gg (points q).1.val (points q).2.val) = word)
    (nonzero : word ≠ 0) (restricted : word &&& FULL = word)
    (graph : ∀ a b : Fin 8, K.classAdj a b ↔ arc gg a.val b.val = true)
    (within : S.excess ≤ 5) (lb : @Imp ⟨word⟩ FULL 13) : False := by
  classical
  letI : TargetWord := ⟨word⟩
  let P (q : Fin 36) : Finset (Fin N) := {K.classWire (points q).1,K.classWire (points q).2}
  let f (w : Fin N) := pack (fun q => D.value (P q) w)
  have out : f S.output = word := by
    rw [←samples_ok]
    apply congrArg pack
    funext q
    apply Bool.eq_iff_iff.mpr
    exact graph (points q).1 (points q).2
  have inj : Function.Injective K.classWire :=
    fun _ _ eq => K.classWire_end_injective (congrArg D.endWire eq)
  have inputForm (w : Fin N) (hw : w ∈ D.input) :
      (f w = 0 ∨ ∃ x ∈ rawP, x &&& FULL = f w) ∧ (f w ≠ 0 → w ∈ K.classBank) := by
    by_cases rep : w ∈ K.classBank
    · refine ⟨Or.inr ?_,fun _ => rep⟩
      obtain ⟨k,_,rfl⟩ := mem_image.mp rep
      have eq : f (K.classWire k) = pack (fun q => decide (k=(points q).1 ∨ k=(points q).2)) := by
        apply congrArg pack; funext q
        simp only [D.inputValue _ _ hw,P,mem_insert,mem_singleton,inj.eq_iff]
      rw [eq]; exact inputs_ok k
    · have vanish : f w = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        change (pack _).testBit _ = _
        rw [pack_bit,Nat.zero_testBit]
        split
        · next hi =>
            rw [D.inputValue _ _ hw,decide_eq_false_iff_not]
            intro h
            apply rep
            rcases mem_insert.mp h with h | h
            · rw [h]; exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
            · rw [mem_singleton.mp h]; exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
        · rfl
      exact ⟨Or.inl vanish,fun nz => (nz vanish).elim⟩
  have binary (w : Fin N) (hw : w ∉ D.input) :
      ∃ a b, a ≠ b ∧ D.parents w = {a,b} ∧ f w = op (D.isOr w) (f a) (f b) := by
    obtain ⟨a,b,ne,parents⟩ := card_eq_two.mp (D.parentsCard w hw)
    refine ⟨a,b,ne,parents,Nat.eq_of_testBit_eq (fun i => ?_)⟩
    simp only [f,F7,pack_bit]
    split
    · next hi =>
        rw [D.gateValue _ _ hw,parents]
        cases hop : D.isOr w <;> simp [hop,Bool.cond_eq_ite]
    · cases D.isOr w <;> rfl
  have parentsOn (v : Fin N) (active : v ∈ onW f) (hw : v ∉ D.input) :
      0 < (D.parents v ∩ onW f).card := by
    obtain ⟨a,b,_,parents,hf⟩ := binary v hw
    have nonzero := (mem_filter.mp active).2
    have witnesses : f a ≠ 0 ∨ f b ≠ 0 := by
      by_contra! both
      apply nonzero
      rw [hf,both.1,both.2]; cases D.isOr v <;> rfl
    rw [parents]
    apply card_pos.mpr
    rcases witnesses with ha | hb
    · exact ⟨a,mem_inter.mpr ⟨by simp,mem_filter.mpr ⟨mem_univ _,ha⟩⟩⟩
    · exact ⟨b,mem_inter.mpr ⟨by simp,mem_filter.mpr ⟨mem_univ _,hb⟩⟩⟩
  have count := countExp S f (out ▸ nonzero) parentsOn
  have sub : onW f ∩ D.input ⊆ K.classBank := by
    intro w hw
    obtain ⟨on,raw⟩ := mem_inter.mp hw
    exact (inputForm w raw).2 (mem_filter.mp on).2
  have bank : K.classBank.card ≤ 8 := by
    exact card_image_le.trans (by simp)
  have c := (card_le_card sub).trans bank
  have cap : (expensive (D:=D) f).card ≤ 12 := by omega
  have raw (w : Fin N) (hw : w ∈ D.input) : f w ∈ C FULL (WZ FULL) := by
    rcases (inputForm w hw).1 with zero | ⟨x,hx,h⟩
    · simp [zero,C]
    · exact Or.inl ⟨x,hx,h⟩
  have sol := produce S f (m:=FULL) (by simp [C] : 0 ∈ C FULL (WZ FULL)) raw binary out
  have targetEq : word &&& FULL = word := restricted
  apply lb.2.2 12 (by decide)
  change Sol Z0 FULL (word &&& FULL) 12 (C FULL (WZ FULL))
  rw [targetEq]
  exact sol.mono cap Set.Subset.rfl
end ReducedGraph

def coreGraph0 : Graph := [136, 176, 224, 113, 202, 206, 188, 119]

def coreGraph1 : Graph := [32, 68, 162, 208, 232, 213, 186, 124]

def coreGraph2 : Graph := [128, 160, 200, 116, 232, 218, 188, 119]

def coreGraph : Nat → Graph
  | 0 => coreGraph0
  | 1 => coreGraph1
  | _ => coreGraph2

def indexMap (p : List Nat) (v : Fin 8) := p.getD v.val 0

def coreChecked (g z : Graph) (tag : Nat) (p : List Nat) : Bool :=
  decide ((∀ a : Fin 8, indexMap p a < g.length) ∧
    (∀ a b : Fin 8, indexMap p a = indexMap p b → a = b) ∧
    (∀ a b : Fin 8,
      if arc (coreGraph tag) a.val b.val then
        arc g (indexMap p a) (indexMap p b) = true
      else a = b ∨ arc z (indexMap p a) (indexMap p b) = true))

theorem excludeCore {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} {g z : Graph} (fit : Target.Extends K g z)
    (bound : S.excess ≤ 5) {tag : Nat} {p : List Nat}
    (checked : coreChecked g z tag p = true) : False := by
  obtain ⟨inside, inj, table⟩ := of_decide_eq_true checked
  let embed (a : Fin 8) : Fin n := ⟨indexMap p a, fit.1 ▸ inside a⟩
  let Q : Numbered S 8 := ⟨K.classWire ∘ embed, fun v => K.classWire_raw _, fun v => K.classWire_not_spare _,
    fun _ _ h => inj _ _ (congrArg Fin.val (K.classWire_end_injective h))⟩
  have agree (a b : Fin 8) : Q.classAdj a b ↔ arc (coreGraph tag) a.val b.val = true := by
    have entry := table a b
    change K.classAdj (embed a) (embed b) ↔ _
    cases h : arc (coreGraph tag) a.val b.val <;> simp [h] at entry ⊢
    · rcases entry with rfl | off
      · exact K.not_class_loop _
      · exact fit.off _ _ off
    · exact fit.on _ _ entry
  cases tag with
  | zero =>
    exact ReducedGraph.residual_impossible Q coreGraph0 24458844296 (by decide +kernel) (by decide) (by decide) agree bound Cert0.bound
  | succ tag =>
    cases tag with
    | zero =>
      exact ReducedGraph.residual_impossible Q coreGraph1 24617689632 (by decide +kernel) (by decide) (by decide) agree bound Cert1.bound
    | succ tag =>
      exact ReducedGraph.residual_impossible Q coreGraph2 24592863360 (by decide +kernel) (by decide) (by decide) agree bound Cert2.bound

end PEqualNP.Outside.V_meta_124500__k16

namespace PEqualNP.Outside.V_meta_124500__k16
namespace Target
open Group4.Fanout Group4.Finite Group4.CutCheck
inductive Coverage where
  | blocked
  | cut (core : CutCore)
  | shared (core : SharedCore)
  | residual (tag : Nat) (p : List Nat)
  | split (a b : Nat) (negative positive : Coverage)

def Coverage.check (g z : Graph) (u : Nat) : Coverage → Bool
  | .blocked => !(singleSpill g z u && pays g z u certificateCap)
  | .cut core => core.check g z u
  | .shared core => core.check g z u
  | .residual tag p => coreChecked g z tag p
  | .split a b no yes =>
    decide (a < g.length ∧ b < g.length) &&
      (no.check g (addEdge z a b) u && yes.check (addEdge g a b) z u)

theorem Coverage.excludes {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    {K : Numbered S n} (bound : S.excess ≤ certificateCap)
    (neighbors : ∀ a : Fin n, ∃ b : Fin n, K.classAdj a b)
    (tree : Coverage) {g z : Graph} (fit : Extends K g z)
    (checked : tree.check g z K.unbranchMask = true) : False := by
  induction tree generalizing g z with
  | blocked => simp [Coverage.check,fit.spill,fit.payment bound] at checked
  | cut core => exact CutCore.excludes fit neighbors bound checked
  | shared core => exact core.excluded fit neighbors bound checked
  | residual tag p => exact excludeCore fit bound checked
  | split a b no yes noSound yesSound =>
    simp only [Coverage.check,Bool.and_eq_true,decide_eq_true_eq] at checked
    rcases fit.split checked.1.1 checked.1.2 with left | right
    · exact noSound left checked.2.1
    · exact yesSound right checked.2.2

structure ScreenRow where
  matching : Matching
  positive : Graph
  negative : Graph
  conflict : Graph
  trees : List (Nat × Coverage)

def ScreenRow.check (r : ScreenRow) : Bool :=
  decide (forcedGraph r.matching true = r.positive ∧
    forcedGraph r.matching false = r.negative ∧
    conflictMasks r.positive r.negative = r.conflict ∧
    (grow r.positive r.conflict r.positive.length 0 certificateCap 0).filter
      (fun u => pays r.positive r.negative u certificateCap) = r.trees.map Prod.fst) &&
    r.trees.all (fun (u, tree) => tree.check r.positive r.negative u)

theorem ScreenRow.excludes {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) (bound : S.excess ≤ certificateCap) {r : ScreenRow}
    (same : r.matching = K.matching) (checked : r.check = true) : False := by
  have both := Bool.and_eq_true_iff.mp checked
  obtain ⟨positive, negative, incompatible, remaining⟩ :=
    of_decide_eq_true (show decide _ = true from both.1)
  rw [same] at positive negative
  have hit := K.forced_passing bound
  unfold passingFast at hit
  rw [positive, negative, incompatible, remaining] at hit
  obtain ⟨pair, member, label⟩ := List.mem_map.mp hit
  have fit := K.extends_forced
  rw [positive, negative] at fit
  have cert := List.all_eq_true.mp both.2 pair member
  change pair.2.check r.positive r.negative pair.1 = true at cert
  rw [label] at cert
  exact pair.2.excludes bound K.neighbors fit cert

private def unpackTrace (bits width count : Nat) (words : List Nat) : List Nat :=
  ((words.flatMap fun w => (List.range width).map fun i =>
    (w >>> (bits*i)) % (2^bits))).take count

private def trace0 : List Nat := unpackTrace 3 20 100 [63, 30786325577728, 0, 14680064, 0]
private def trace1 : List Nat := unpackTrace 3 20 27 [26394415258515, 23407]
private def trace2 : List Nat := unpackTrace 3 20 26 [812231691073411987, 187247]
private def trace3 : List Nat := unpackTrace 3 20 25 [95878003, 0]
private def trace4 : List Nat := unpackTrace 3 20 47 [90072035497106107, 2748780544000, 5]
private def trace5 : List Nat := unpackTrace 3 20 68 [35192962028203, 18019483750760448, 16781312, 0]
private def trace6 : List Nat := unpackTrace 3 20 62 [1227133611, 162169797296300032, 146684274322707009, 9]
private def trace7 : List Nat := unpackTrace 2 30 71 [9, 0, 0]
private def trace8 : List Nat := unpackTrace 2 30 144 [47287796624261289, 2748779200512, 2251800518328328, 576460889742417920, 184717955563520]
private def trace9 : List Nat := unpackTrace 3 20 51 [29274335108963194, 813362431410571840, 85989889]
private def trace10 : List Nat := unpackTrace 3 20 40 [164844118813743994, 164844118879933295]
private def trace11 : List Nat := unpackTrace 3 20 33 [828001367799290746, 388387756909]
private def trace12 : List Nat := unpackTrace 2 30 60 [13576821383676157, 1135119040200585279]
private def trace13 : List Nat := unpackTrace 3 20 38 [830104896750488435, 1442565296753157]
private def trace14 : List Nat := unpackTrace 3 20 38 [831252855610674035, 2590524155628037]
private def trace15 : List Nat := unpackTrace 3 20 35 [830112086527052659, 24856145353581]
private def trace16 : List Nat := unpackTrace 3 20 397 [164703072086692458, 9, 0, 0, 0, 2251799813980160, 18014398509481984, 0, 0, 0, 0, 0, 2251799813685248, 0, 0, 0, 2097152, 0, 0, 0]
private def trace17 : List Nat := unpackTrace 3 20 498 [164703072086692458, 164667887714598921, 144436873763263049, 164703071952474697, 164703063496757832, 164702453611401801, 164667887714599497, 164703072086430281, 20587883991962185, 164703071012950601, 164703072086692417, 164698674040180745, 164421597109949001, 144436873763525193, 164703071952474697, 164703063496757832, 164702453611401801, 164667887714599497, 164703072086430281, 20587883991962185, 164703072086692425, 164703072086692424, 164703072086692417, 164703072086692361, 2573485501354569]
private def trace18 : List Nat := unpackTrace 3 20 38 [164703063496757803, 2573485501354569]
private def trace19 : List Nat := unpackTrace 2 30 38 [384307168198088011, 21845]
private def trace20 : List Nat := unpackTrace 3 20 110 [164703106446430803, 741163824390115913, 164703072086692425, 164703072086692361, 164843809575047753, 153391689]
private def trace21 : List Nat := unpackTrace 3 20 74 [164703355554536083, 164703063496757866, 164703346964616265, 628292358665]
private def trace22 : List Nat := unpackTrace 3 20 94 [823374622944924243, 174997014092110657, 164843814406888009, 146690872600465989, 3140848226889]
private def trace23 : List Nat := unpackTrace 3 20 83 [19, 0, 102773565587194432, 720776602017071424, 0]
private def trace24 : List Nat := unpackTrace 3 20 130 [164667887580385299, 234227391317447240, 164667879124423497, 162169797304816232, 164421597109948993, 164703072086692424, 153391689]
private def trace25 : List Nat := unpackTrace 3 20 216 [814507843283882003, 20607984323562349, 814310249077316425, 164582434911060845, 164863910098686785, 236745586487253568, 823495019458632301, 723310264361341769, 823321842092006253, 733425775691619181, 201053554793325]
private def trace26 : List Nat := unpackTrace 3 20 97 [164703106446430803, 741163824390115913, 164703072086692425, 164703003232735241, 321685687669577]
private def trace27 : List Nat := unpackTrace 3 20 66 [164703355554536083, 308536707876426346, 2573485568463437, 36937]
private def trace28 : List Nat := unpackTrace 3 20 78 [721058434465665619, 164843810188614504, 146684000661181289, 12864905745044073]
private def trace29 : List Nat := unpackTrace 3 20 110 [164703072086692691, 164703077455401545, 236760666124620361, 164703072086692425, 164703072086692681, 153391689]
private def trace30 : List Nat := unpackTrace 3 20 60 [759178222899600019, 164720664272736841, 164703355554536073]
private def trace31 : List Nat := unpackTrace 3 20 68 [236762865147878227, 247034816844044873, 164863914393656169, 10785385]
private def trace32 : List Nat := unpackTrace 3 20 111 [254775064644590995, 164703072088003465, 164703072086692425, 175962457702175305, 164881227339829873, 1772395081]
private def trace33 : List Nat := unpackTrace 3 20 221 [238029508525333907, 822424644378614389, 174996734851994221, 247054608131087213, 823515360567679853, 174997014092241741, 247054608666909622, 823515910188228022, 166306474186431597, 823374858648214129, 823497454177932173, 1]
private def trace34 : List Nat := unpackTrace 3 20 110 [966368937452989843, 967951572761537398, 975551705089006454, 267639742690422126, 988218389570444717, 920350134]
private def trace35 : List Nat := unpackTrace 3 20 95 [164703072086692691, 254777818781880905, 164703072086694473, 164703072095081033, 5026338869833]

private def certifiedRow (m : Matching) (trees : List (Nat × Coverage)) : ScreenRow :=
  let g := forcedGraph m true
  let z := forcedGraph m false
  ⟨m, g, z, conflictMasks g z, trees⟩

private def row11 := certifiedRow [(2,0), (5,4)] [(60, (.cut ⟨241, [0, 1, 8]⟩))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem row11_ok : row11.check = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · decide +kernel
  · simp only [row11, certifiedRow, Coverage.check, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' apply And.intro
    all_goals as_aux_lemma => decide +kernel
private def row15 := certifiedRow [(2,2), (5,4)] [(60, (.cut ⟨244, [1, 6, 8]⟩))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem row15_ok : row15.check = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · decide +kernel
  · simp only [row15, certifiedRow, Coverage.check, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' apply And.intro
    all_goals as_aux_lemma => decide +kernel
private def row27 := certifiedRow [(1,2), (5,4)] [(54, (.shared ⟨10, [⟨0, trace0⟩, ⟨3, [3]⟩, ⟨6, [6]⟩, ⟨7, [7, 7, 7, 7, 7, 7, 7]⟩, ⟨8, [8]⟩], [], [8]⟩)), (60, (.split 2 3 (.split 2 4 (.split 2 5 (.split 3 4 (.split 3 5 (.split 4 5 (.split 6 7 .blocked (.split 6 8 .blocked (.split 7 8 (.residual 2 [5, 3, 4, 8, 6, 1, 0, 7]) .blocked))) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem row27_ok : row27.check = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · decide +kernel
  · simp only [row27, certifiedRow, Coverage.check, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' apply And.intro
    all_goals as_aux_lemma => decide +kernel
private def row31 := certifiedRow [(0,1), (4,0)] [(282, (.shared ⟨10, [⟨0, trace1⟩, ⟨2, [3, 2, 2, 2]⟩, ⟨5, trace2⟩, ⟨6, [3, 2, 6, 6, 6, 6, 6, 6]⟩, ⟨7, [3, 2, 6, 5, 5, 5, 7, 7, 7, 6, 0, 0, 5, 5, 0, 5, 5, 7, 7, 7]⟩], [], trace3⟩))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem row31_ok : row31.check = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · decide +kernel
  · simp only [row31, certifiedRow, Coverage.check, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' apply And.intro
    all_goals as_aux_lemma => decide +kernel
private def row33 := certifiedRow [(0,1), (3,0)] [(282, (.shared ⟨10, [⟨0, trace4⟩, ⟨2, [3, 7, 2, 2, 2]⟩, ⟨5, [3, 7, 2, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]⟩, ⟨6, [3, 6, 7, 2, 5, 5, 5, 5, 5]⟩, ⟨7, [3, 7, 7]⟩], [], [3, 7, 5, 5, 5]⟩)), (312, (.cut ⟨1232, [1, 7]⟩)), (472, (.shared ⟨9, [⟨0, trace5⟩, ⟨1, trace6⟩, ⟨2, [3, 5, 2, 2, 2, 2, 2, 2, 2, 2]⟩, ⟨5, [3, 5, 5, 5]⟩], [], [3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]⟩)), (344, (.cut ⟨3168, [1, 5]⟩)), (408, (.cut ⟨3264, [1, 5]⟩))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem row33_ok : row33.check = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · decide +kernel
  · simp only [row33, certifiedRow, Coverage.check, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' apply And.intro
    all_goals as_aux_lemma => decide +kernel
private def row36 := certifiedRow [(0,1), (2,2)] [(466, (.shared ⟨9, [⟨0, trace7⟩, ⟨2, [1, 2, 2, 2]⟩], [], trace8⟩)), (344, (.shared ⟨10, [⟨0, trace9⟩, ⟨1, trace10⟩, ⟨2, [2, 2, 2]⟩, ⟨5, trace11⟩, ⟨7, [2, 7, 7, 7, 7, 7, 7]⟩], [], [7, 5, 5, 5, 5, 5, 1, 2, 2, 2, 5, 1, 2, 2, 2, 1, 5, 2, 2, 2]⟩)), (464, (.split 2 3 .blocked (.split 2 4 (.split 2 5 .blocked (.split 3 5 (.split 3 4 (.split 4 5 (.split 6 7 (.split 6 8 (.split 7 8 (.residual 0 [8, 7, 6, 1, 3, 5, 0, 2]) .blocked) .blocked) .blocked) .blocked) .blocked) .blocked)) .blocked)))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem row36_ok : row36.check = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · decide +kernel
  · simp only [row36, certifiedRow, Coverage.check, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' apply And.intro
    all_goals as_aux_lemma => decide +kernel
private def row37 := certifiedRow [(0,1), (2,2), (4,0)] [(198, (.shared ⟨8, [⟨0, [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨3, [1, 3, 3, 3]⟩], [], trace12⟩)), (148, (.shared ⟨9, [⟨0, trace13⟩, ⟨1, trace14⟩, ⟨3, [3, 3, 3]⟩, ⟨5, trace15⟩, ⟨6, [3, 6, 6, 6, 6, 6, 6]⟩], [], [6, 5, 5, 5, 5, 5, 1, 0, 0, 0, 5, 1, 0, 0, 0, 1, 5, 0, 0, 0]⟩)), (196, (.split 3 4 .blocked (.split 3 5 .blocked (.split 4 5 (.split 6 7 (.residual 0 [7, 6, 2, 1, 4, 5, 0, 3]) .blocked) .blocked))))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem row37_ok : row37.check = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · decide +kernel
  · simp only [row37, certifiedRow, Coverage.check, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' apply And.intro
    all_goals as_aux_lemma => decide +kernel
private def row38 := certifiedRow [(0,1), (1,2)] [(468, (.split 2 4 (.split 2 5 .blocked (.shared ⟨9, [⟨0, trace16⟩, ⟨1, trace17⟩], [⟨1, 2, 0, 0, 0, 0⟩, ⟨1, 8, 0, 0, 0, 0⟩, ⟨1, 32, 0, 0, 0, 0⟩, ⟨2, 8, 0, 0, 0, 0⟩, ⟨2, 32, 0, 0, 0, 0⟩], [2, 0, 0, 1, 0, 1, 0, 1, 0, 1]⟩)) .blocked)), (464, (.split 2 4 (.split 2 5 .blocked (.split 3 5 (.split 2 3 .blocked (.split 3 4 (.split 4 5 (.split 6 7 (.split 6 8 (.split 7 8 (.residual 0 [8, 7, 6, 2, 3, 5, 0, 1]) .blocked) .blocked) .blocked) .blocked) .blocked)) .blocked)) .blocked))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem row38_ok : row38.check = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · decide +kernel
  · simp only [row38, certifiedRow, Coverage.check, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' apply And.intro
    all_goals as_aux_lemma => decide +kernel
private def row39 := certifiedRow [(0,1), (1,2), (3,0)] [(209, (.cut ⟨94, [2, 5]⟩)), (145, (.cut ⟨354, [2, 5]⟩)), (193, (.cut ⟨47, [2, 5]⟩)), (26, (.cut ⟨184, [2, 6]⟩)), (156, (.split 3 4 (.split 6 7 (.split 3 5 (.shared ⟨8, [⟨1, trace18⟩, ⟨5, [3, 5, 5, 1, 1, 1, 5, 1, 1, 1, 5, 1, 1, 1]⟩, ⟨6, [3, 6, 5, 1, 1, 1, 1, 1, 1, 1]⟩], [], [3, 6, 6, 5, 5, 5, 5, 6, 5, 5, 5, 5, 6, 5, 5, 5, 5, 5, 5, 5, 5]⟩) (.split 4 5 (.residual 1 [4, 7, 3, 6, 2, 0, 1, 5]) .blocked)) .blocked) .blocked)), (28, (.cut ⟨344, [1, 6]⟩)), (140, (.split 3 4 (.split 6 7 (.split 3 5 (.cut ⟨440, [1, 6]⟩) (.split 4 5 (.residual 1 [4, 7, 3, 6, 2, 0, 1, 5]) .blocked)) .blocked) .blocked)), (148, (.cut ⟨368, [5, 6]⟩)), (184, (.shared ⟨8, [⟨1, trace19⟩, ⟨2, [3, 2, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1]⟩, ⟨6, [3, 6, 2, 1, 1, 1, 1, 1, 1, 1]⟩], [], [3, 6, 6, 2, 2, 2, 2, 6, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 2]⟩)), (56, (.cut ⟨344, [1, 2]⟩)), (216, (.split 3 4 (.split 6 7 (.split 3 5 (.shared ⟨8, [⟨1, trace20⟩, ⟨2, trace21⟩, ⟨5, trace22⟩], [⟨1, 2, 0, 0, 0, 0⟩, ⟨38, 64, 0, 190, 0, 0⟩], [1, 1]⟩) (.split 4 5 (.residual 1 [4, 7, 3, 6, 2, 0, 1, 5]) (.shared ⟨8, [⟨0, trace23⟩, ⟨1, trace24⟩, ⟨5, trace25⟩], [⟨1, 4, 0, 0, 0, 0⟩, ⟨16, 33, 233, 0, 0, 0⟩], [3, 0, 0, 0]⟩))) .blocked) .blocked)), (88, (.cut ⟨688, [1, 2]⟩)), (152, (.split 3 4 (.split 6 7 (.split 3 5 (.cut ⟨3568, [1, 1, 2, 5, 1, 2, 5, 1, 2, 5]⟩) (.split 4 5 (.residual 1 [4, 7, 3, 6, 2, 0, 1, 5]) .blocked)) .blocked) .blocked)), (168, (.cut ⟨440, [1, 6]⟩)), (200, (.split 3 4 (.split 6 7 (.split 3 5 (.shared ⟨4, [⟨1, trace26⟩, ⟨2, trace27⟩, ⟨5, trace28⟩], [⟨1, 2, 0, 0, 0, 0⟩, ⟨38, 64, 0, 190, 0, 0⟩], [1, 1]⟩) (.split 4 5 (.residual 1 [4, 7, 3, 6, 2, 0, 1, 5]) .blocked)) .blocked) .blocked)), (176, (.cut ⟨368, [2, 6]⟩)), (208, (.cut ⟨736, [2, 5]⟩))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem row39_ok : row39.check = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · decide +kernel
  · simp only [row39, certifiedRow, Coverage.check, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' apply And.intro
    all_goals as_aux_lemma => decide +kernel
private def row42 := certifiedRow [(0,3), (3,0)] [(281, (.cut ⟨1045, [1, 5]⟩)), (282, (.cut ⟨526, [0, 5]⟩)), (312, (.cut ⟨1061, [0, 1]⟩)), (408, (.cut ⟨3120, [1, 5]⟩))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem row42_ok : row42.check = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · decide +kernel
  · simp only [row42, certifiedRow, Coverage.check, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' apply And.intro
    all_goals as_aux_lemma => decide +kernel
private def row45 := certifiedRow [(0,3), (1,2), (3,0)] [(153, (.split 3 4 (.split 6 7 (.split 3 5 (.shared ⟨8, [⟨1, trace29⟩, ⟨2, trace30⟩, ⟨5, trace31⟩], [⟨2, 64, 0, 0, 0, 0⟩], [3, 1, 1, 1, 1, 1, 1, 1, 1]⟩) (.split 4 5 (.residual 1 [4, 7, 3, 0, 2, 6, 1, 5]) (.shared ⟨8, [⟨1, trace32⟩, ⟨5, trace33⟩, ⟨6, trace34⟩], [⟨4, 64, 0, 0, 0, 0⟩, ⟨16, 96, 233, 0, 0, 0⟩], [3, 6, 6, 6]⟩))) .blocked) .blocked)), (25, (.cut ⟨39, [1, 2]⟩)), (137, (.split 3 4 (.split 6 7 (.split 3 5 (.shared ⟨4, [⟨1, trace35⟩, ⟨2, trace30⟩, ⟨5, trace31⟩], [⟨2, 64, 0, 0, 0, 0⟩], [3, 1, 1, 1, 1, 1, 1, 1, 1]⟩) (.split 4 5 (.residual 1 [4, 7, 3, 0, 2, 6, 1, 5]) .blocked)) .blocked) .blocked)), (209, (.cut ⟨79, [2, 5]⟩)), (145, (.cut ⟨23, [2, 5]⟩)), (193, (.cut ⟨47, [2, 5]⟩)), (26, (.cut ⟨15, [0, 2]⟩)), (156, (.split 3 4 (.split 6 7 (.split 3 5 (.shared ⟨8, [⟨0, [0, 3, 5, 1, 1, 1, 1, 1, 1, 1]⟩, ⟨1, [3, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]⟩, ⟨5, [3, 5, 5, 1, 1, 1, 5, 1, 1, 1, 5, 1, 1, 1]⟩], [], [3, 0, 0, 5, 5, 5, 5, 0, 5, 5, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5]⟩) (.split 4 5 (.residual 1 [4, 7, 3, 0, 2, 6, 1, 5]) .blocked)) .blocked) .blocked)), (28, (.cut ⟨39, [0, 1]⟩)), (140, (.split 3 4 (.split 6 7 (.split 3 5 (.cut ⟨87, [0, 1]⟩) (.split 4 5 (.residual 1 [4, 7, 3, 0, 2, 6, 1, 5]) .blocked)) .blocked) .blocked)), (148, (.cut ⟨23, [0, 5]⟩)), (184, (.shared ⟨8, [⟨0, [0, 3, 2, 1, 1, 1, 1, 1, 1, 1]⟩, ⟨1, [3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]⟩, ⟨2, [3, 2, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1]⟩], [], [3, 0, 0, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2]⟩)), (56, (.cut ⟨300, [1, 2]⟩)), (152, (.split 3 4 (.split 6 7 (.split 3 5 (.cut ⟨607, [0, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 5, 1, 1]⟩) (.split 4 5 (.residual 1 [4, 7, 3, 0, 2, 6, 1, 5]) .blocked)) .blocked) .blocked)), (168, (.cut ⟨327, [0, 1]⟩)), (176, (.cut ⟨263, [0, 2]⟩)), (208, (.cut ⟨312, [2, 5]⟩))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem row45_ok : row45.check = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · decide +kernel
  · simp only [row45, certifiedRow, Coverage.check, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
    repeat' apply And.intro
    all_goals as_aux_lemma => decide +kernel
private def rows : List ScreenRow := [certifiedRow [] [], certifiedRow [(5,4)] [], certifiedRow [(4,0)] [], certifiedRow [(4,2)] []] ++
  [certifiedRow [(4,3)] [], certifiedRow [(4,4)] [], certifiedRow [(3,0)] [], certifiedRow [(3,0), (4,4)] []] ++
  [certifiedRow [(3,4)] [], certifiedRow [(3,4), (4,0)] [], certifiedRow [(2,0)] [], row11] ++
  [certifiedRow [(2,0), (4,2)] [], certifiedRow [(2,0), (4,3)] [], certifiedRow [(2,2)] [], row15] ++
  [certifiedRow [(2,2), (4,0)] [], certifiedRow [(2,2), (4,3)] [], certifiedRow [(2,2), (3,4)] [], certifiedRow [(2,2), (3,4), (4,0)] []] ++
  [certifiedRow [(2,3)] [], certifiedRow [(2,3), (5,4)] [], certifiedRow [(2,3), (4,0)] [], certifiedRow [(2,3), (4,2)] []] ++
  [certifiedRow [(2,3), (3,4)] [], certifiedRow [(2,3), (3,4), (4,0)] [], certifiedRow [(1,2)] [], row27] ++
  [certifiedRow [(1,2), (3,0)] [], certifiedRow [(1,2), (3,4)] [], certifiedRow [(0,1)] [], row31] ++
  [certifiedRow [(0,1), (4,2)] [], row33, certifiedRow [(0,1), (2,0)] [], certifiedRow [(0,1), (2,0), (4,2)] []] ++
  [row36, row37, row38, row39] ++
  [certifiedRow [(0,3)] [], certifiedRow [(0,3), (4,4)] [], row42, certifiedRow [(0,3), (3,0), (4,4)] []] ++
  [certifiedRow [(0,3), (1,2)] [], row45, certifiedRow [(0,4)] [], certifiedRow [(0,4), (4,3)] []] ++
  [certifiedRow [(0,4), (2,0)] [], certifiedRow [(0,4), (2,0), (4,3)] [], certifiedRow [(0,4), (2,2)] [], certifiedRow [(0,4), (2,2), (4,3)] []] ++
  [certifiedRow [(0,4), (1,2)] []]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem matching_certificate : matchings = rows.map ScreenRow.matching := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
private theorem rows_checked : rows.all ScreenRow.check = true := by
  simp only [rows, List.all_append, List.all_cons, List.all_nil, row11_ok, row15_ok, row27_ok, row31_ok, row33_ok, row36_ok, row37_ok, row38_ok, row39_ok, row42_ok, row45_ok, Bool.and_eq_true, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

theorem Realization.excess_gt_cap {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) : certificateCap < S.excess := by
  by_contra! bound
  have hit := K.matching_listed
  rw [matching_certificate] at hit
  obtain ⟨row, member, same⟩ := List.mem_map.mp hit
  exact row.excludes K bound same (List.all_eq_true.mp rows_checked row member)

end Target

namespace Target

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout OrderedBridge Finset

abbrev Table (i j : Fin 6) : Bool := Nat.testBit 16143493829 (6 * i.val + j.val)

private theorem raw_iff {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 12 C}
    {w : Wire 12 C} : w ∈ (toOrdered 12 C mono binary).input ↔ w.val < 12 := by
  change w ∈ univ.filter (fun x : Wire 12 C => x.val < 12) ↔ _
  simp

private theorem lifted_input {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 12 C}
    (v : Fin 12) : inputLift C v ∈ (toOrdered 12 C mono binary).input :=
  raw_iff.mpr v.isLt

private theorem raw_inputs_count {C : Circuit} {mono : Monotone2 C} {binary : earlierBinary 12 C} :
    (toOrdered 12 C mono binary).input.card = 12 := by
  have e : (toOrdered 12 C mono binary).input = (univ : Finset (Fin 12)).image (inputLift C) := by
    ext w
    rw [raw_iff, mem_image]
    simp only [mem_univ, true_and]
    exact ⟨fun h => ⟨⟨w.val,h⟩,Fin.ext rfl⟩, fun ⟨v,eq⟩ => eq ▸ v.isLt⟩
  rw [e,card_image_of_injective]
  · simp
  · exact fun _ _ eq => Fin.ext (congrArg (fun w : Wire 12 C => w.val) eq)

private def targetWord : BitVec 36 := 16143493829

private def roots : List (BitVec 36) :=
  [63, 4032, 258048, 16515072, 1056964608, 67645734912,
    1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

private def atSample (p : Fin 36) (i : Fin 12) : Bool :=
  decide (i.val = p.val / 6 ∨ i.val = 6 + p.val % 6)

private def sample (r c : Fin 6) : Fin 36 :=
  ⟨6*r.val+c.val,by omega⟩

private theorem reprBit : ∀ (r c : Fin 6),
    Group4.Sized.readBit (sample r c).val targetWord = Table r c := by decide +kernel

private theorem filters_at : ∀ (r c : Fin 6), List.ofFn (atSample (sample r c)) = oneEach r c := by
  decide +kernel

private theorem rootsRead : ∀ p : Fin 36,
    roots.map (Group4.Sized.readBit p.val) = List.ofFn (atSample p) := by decide +kernel

private theorem sampleHits (p : Fin 36) : ∃ (r c : Fin 6), sample r c = p := by
  let r : Fin 6 := ⟨p.val / 6,by omega⟩
  let c : Fin 6 := ⟨p.val % 6,by omega⟩
  refine ⟨r,c,Fin.ext ?_⟩
  change 6*(p.val/6)+p.val % 6 = p.val
  omega

private theorem exactSamples {C : Circuit} :
    Group4.Sized.represents atSample targetWord C ↔ Represents Table C := by
  constructor
  · intro good r c
    have value := good (sample r c)
    rwa [filters_at,reprBit] at value
  · intro good p
    obtain ⟨r,c,rfl⟩ := sampleHits p
    rw [filters_at,reprBit]
    exact good r c

private theorem normal {C : Circuit} (h : Monotone2 C) (correct : Represents Table C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents Table D ∧ D.size ≤ C.size ∧
      earlierBinary 12 D ∧ D.output + 1 = 12+D.size ∧
      ∀ E : Circuit, Monotone2 E → Represents Table E → D.size ≤ E.size := by
  obtain ⟨D,legal,answer,budget,binary,last,best⟩ :=
    Group4.Sized.normalizeSamples atSample roots (by decide +kernel) rootsRead targetWord
      (by decide +kernel) h (exactSamples.mpr correct)
  exact ⟨D,legal,exactSamples.mp answer,budget,binary,last,
    fun E hm hr => best E hm (exactSamples.mpr hr)⟩

private def rowMap (i : Fin 6) : Fin 6 := ([0, 1, 2, 3, 4, 5] : List (Fin 6)).getD i.val 0

private def colMap (i : Fin 5) : Fin 6 := ([0, 1, 2, 3, 5] : List (Fin 6)).getD i.val 0

private def projected (v : Fin 11) : Fin 12 :=
  if h : v.val < 6 then Fin.castAdd 6 (rowMap ⟨v.val,h⟩)
  else Fin.natAdd 6 (colMap ⟨v.val - 6,by have := v.isLt; omega⟩)

private theorem projected_row (r : Fin 6) :
    projected (Fin.castAdd 5 r) = Fin.castAdd 6 (rowMap r) := by
  simp [projected, r.isLt]

private theorem projected_col (c : Fin 5) :
    projected (Fin.natAdd 6 c) = Fin.natAdd 6 (colMap c) := by
  simp [projected]

private theorem projection_agrees : ∀ (r : Fin 6) (c : Fin 5),
    Table (rowMap r) (colMap c) = bitEdge r.val c.val := by decide +kernel

set_option maxHeartbeats 800000 in
theorem lower {C : Circuit} (mono : Monotone2 C) (rep : Represents Table C) : 16 ≤ C.size := by
  obtain ⟨D, legal, answer, size, binary, last, minimal⟩ := normal mono rep
  have used : ∀ w < 12 + D.size, w ≠ D.output → w ≠ 10 →
      ∃ j < D.gates.length, w ∈ (gateAt D j).inputs := by
    refine NoDeadWire.all_used_of_minimal legal binary last (P := Represents Table) ?_ ?_ ?_
    · exact NoDeadWire.every_input legal binary (by omega) answer
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · intro E same r c
      exact (same _ (by simp [oneEach])).symm.trans (answer r c)
    · intro E hm _ _ hE
      exact minimal E hm hE
  let S := toSparse legal binary last used answer (by decide +kernel) (by decide +kernel)
  let K : Realization S := {
    wire := fun v => inputLift D (projected v)
    wire_input := fun v => lifted_input (projected v)
    wire_not_spare := by
      have distinct : ∀ v : Fin 11, projected v ≠ (10 : Fin 12) := by decide +kernel
      intro v eq
      exact distinct v (Fin.ext (congrArg (fun w : Wire 12 D => w.val) eq))
    table_agreement := by
      intro r c
      simp only [projected_row, projected_col]
      change (toOrdered 12 D legal binary).value {rowLift D (rowMap r),colLift D (colMap c)}
        ⟨D.output,by omega⟩ = true ↔ bitEdge r.val c.val = true
      rw [output_on_pair legal binary, answer (rowMap r) (colMap c), projection_agrees]
  }
  have bound := K.excess_gt_cap
  have count := S.excess_count (by omega : 0 < 12 + D.size)
  rw [raw_inputs_count] at count
  unfold certificateCap at bound
  omega

end Target
end PEqualNP.Outside.V_meta_124500__k16
namespace PEqualNP.Outside.V_meta_124500__k16

private def candidate : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [2, 8]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [7, 18]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [19, 16]⟩, ⟨.and, [22, 20]⟩, ⟨.or, [23, 24]⟩, ⟨.and, [17, 21]⟩, ⟨.or, [25, 26]⟩], 27⟩

end PEqualNP.Outside.V_meta_124500__k16

theorem PEqualNP.Outside.V_meta_124500__k16 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16143493829 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16143493829 (6 * i.val + j.val)) C →
  16 ≤ C.size)) := by
  constructor
  · refine ⟨PEqualNP.Outside.V_meta_124500__k16.candidate, ?_, ?_, by decide, ?_⟩
    · simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.V_meta_124500__k16.candidate]
    · decide +kernel
    · decide +kernel
  · intro C mono _ rep
    exact PEqualNP.Outside.V_meta_124500__k16.Target.lower mono rep
