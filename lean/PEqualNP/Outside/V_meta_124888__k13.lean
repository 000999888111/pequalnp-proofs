import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket
namespace PEqualNP.Outside.V_meta_124888__k13
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def TARGET : Nat := 10388492428
def ALL36 : Nat := 68719476735
def rawWires : List Nat := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

def op (d : Bool) (a b : Nat) : Nat:=bif d then a ||| b else a &&& b
theorem yx (d : Bool) (a b : Nat) : op d a b=op d b a:=by
 cases d <;> simp [op,Nat.and_comm,Nat.or_comm]
theorem zP (d : Bool) (a b i : Nat) : (op d a b).testBit i =
 bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i:=by
 cases d <;> simp [op]
theorem rF (d : Bool) (a : Nat) : op d a a=a:=by
 cases d <;> simp [op]
def yh (m T : Nat) : Nat → Nat → Set Nat → Prop
 | 0,_,S => T∈S
 | q + 1,n,S => yh m T q n S ∨
   (∃ n',n=n' + 1∧∃ a∈S,yh m T q n' (insert (a ^^^ m) S)) ∨
   (∃ d : Bool,∃ a∈S,∃ b∈S,yh m T q n (insert (op d a b) S))
theorem ux {m T : Nat} {S : Set Nat} (h : T∈S) : ∀ q n,yh m T q n S
 | 0,_ => h
 | q + 1,n => Or.inl (ux h q n)
theorem zf {m T : Nat} : ∀ {q q' n n' : Nat} {S S' : Set Nat},
   yh m T q n S → q ≤ q' → n ≤ n' → S⊆S' → yh m T q' n' S'
 | 0,q',_,n',_,_,h,_,_,hs => ux (hs h) q' n'
 | q + 1,q',n,n',S,S',h,hq,hn,hs => by
   obtain ⟨r,rfl⟩ : ∃ r,q'=r + 1:=⟨q' - 1,by omega⟩
   rcases h with h1 | ⟨m0,rfl,a,ha,h2⟩ | ⟨d,a,ha,b,hb,h3⟩
   · exact Or.inl (zf h1 (by omega) hn hs)
   · obtain ⟨m1,rfl⟩ : ∃ m1,n'=m1 + 1:=⟨n' - 1,by omega⟩
     exact Or.inr (Or.inl ⟨m1,rfl,a,hs ha,zf h2 (by omega) (by omega) (Set.insert_subset_insert hs)⟩)
   · exact Or.inr (Or.inr ⟨d,a,hs ha,b,hs hb,zf h3 (by omega) hn (Set.insert_subset_insert hs)⟩)
def zC (m T : Nat) : Nat → Nat → Finset Nat → Prop
 | 0,t,S => t=0∧S={T}
 | k + 1,t,S =>
   (∃ t',t=t' + 1∧∃ a U,S=insert a U∧zC m T k t' (insert (a ^^^ m) U)) ∨
   (∃ d : Bool,∃ a b U,a≠b∧S=insert a (insert b U)∧zC m T k t (insert (op d a b) U))
theorem vu {m T : Nat} : ∀ {k t : Nat} {S : Finset Nat},zC m T k t S → t ≤ k
 | 0,_,_,⟨ht,_⟩ => by omega
 | k + 1,_,_,Or.inl ⟨t',rfl,_,_,_,hl⟩ => by have:=vu hl;omega
 | k + 1,_,_,Or.inr ⟨_,_,_,_,_,_,hl⟩ => by have:=vu hl;omega
theorem zQ {m T : Nat} : ∀ {k t : Nat} {S : Finset Nat},zC m T k t S → yh m T k t (S : Set Nat)
 | 0,_,_,⟨_,rfl⟩ => by simp [yh]
 | k + 1,_,_,Or.inl ⟨t',rfl,a,U,rfl,hl⟩ => by
   refine Or.inr (Or.inl ⟨t',rfl,a,by simp,zf (zQ hl) le_rfl le_rfl ?_⟩)
   intro x hx;simp at hx ⊢;tauto
 | k + 1,_,_,Or.inr ⟨d,a,b,U,_,rfl,hl⟩ => by
   refine Or.inr (Or.inr ⟨d,a,by simp,b,by simp,zf (zQ hl) le_rfl le_rfl ?_⟩)
   intro x hx;simp at hx ⊢;tauto
theorem vK {m T : Nat} : ∀ {q n : Nat} {S : Set Nat},
   yh m T q n S → ∃ k ≤ q,∃ t ≤ n,∃ S0 : Finset Nat,(S0 : Set Nat)⊆S∧zC m T k t S0
 | 0,n,S,h => ⟨0,le_rfl,0,Nat.zero_le n,{T},by simpa [yh] using h,rfl,rfl⟩
 | q + 1,n,S,h => by
   rcases h with h1 | ⟨n',rfl,a,ha,h2⟩ | ⟨d,a,ha,b,hb,h3⟩
   · obtain ⟨k,hk,t,ht,S0,hs,hl⟩:=vK h1
     exact ⟨k,by omega,t,ht,S0,hs,hl⟩
   · obtain ⟨k,hk,t,ht,S1,hs,hl⟩:=vK h2
     by_cases hg : a ^^^ m∈S1
     · refine ⟨k + 1,by omega,t + 1,by omega,insert a (S1.erase (a ^^^ m)),?_,Or.inl ⟨t,rfl,a,S1.erase (a ^^^ m),rfl,by rwa [Finset.insert_erase hg]⟩⟩
       intro x hx;simp at hx
       rcases hx with rfl | ⟨h1,h2⟩
       · exact ha
       · exact (hs h1).resolve_left h2
     · exact ⟨k,by omega,t,by omega,S1,fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)),hl⟩
   · obtain ⟨k,hk,t,ht,S1,hs,hl⟩:=vK h3
     by_cases hg : op d a b∈S1
     · by_cases hab : a=b
       · subst hab;rw [rF] at hs
         exact ⟨k,by omega,t,ht,S1,fun x hx => (hs hx).elim (fun e => e ▸ ha) id,hl⟩
       · refine ⟨k + 1,by omega,t,ht,insert a (insert b (S1.erase (op d a b))),?_,Or.inr ⟨d,a,b,S1.erase (op d a b),hab,rfl,by rwa [Finset.insert_erase hg]⟩⟩
         intro x hx;simp at hx
         rcases hx with rfl | rfl | ⟨h1,h2⟩
         · exact ha
         · exact hb
         · exact (hs h1).resolve_left h2
     · exact ⟨k,by omega,t,ht,S1,fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)),hl⟩
def C (m : Nat) (S : Set Nat) : Set Nat:=S∪{0,m}
theorem zq (m : Nat) (S : Set Nat) : S⊆C m S:=Set.subset_union_left
abbrev vB (n x : Nat) : Prop:=x &&& n=0∨x &&& n=n
def Im (n : Nat) (S : Finset Nat) : Set Nat:=(fun x => x &&& n) '' (S : Set Nat)
def Un (m a : Nat) (S S' : Finset Nat) : Prop := ∃ U,S=insert a U∧S'=insert (a ^^^ m) U
def Bi (d : Bool) (a b : Nat) (S S' : Finset Nat) : Prop :=
 a≠b∧∃ U,S=insert a (insert b U)∧S'=insert (op d a b) U
theorem mU {m T a b k t : Nat} {d : Bool} {S S' : Finset Nat} (h : Bi d a b S S') (hl : zC m T k t S') :
 zC m T (k + 1) t S:=by
 obtain ⟨hab,U,rfl,rfl⟩:=h
 exact Or.inr ⟨d,a,b,U,hab,rfl,hl⟩
theorem mn {m a : Nat} {S S' : Finset Nat} (h : Un m a S S') : a∈S∧S'⊆insert (a ^^^ m) S:=by
 obtain ⟨U,rfl,rfl⟩:=h
 exact ⟨by simp,Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
theorem ub {a b : Nat} {d : Bool} {S S' : Finset Nat} (h : Bi d a b S S') :
 a∈S∧b∈S∧S'⊆insert (op d a b) S:=by
 obtain ⟨_,U,rfl,rfl⟩:=h
 refine ⟨by simp,by simp,Finset.insert_subset_insert _ ?_⟩
 intro x hx;simp [hx]
def vL (m T k t : Nat) (S : Finset Nat) : Prop :=
 zC m T k t S∧∀ q < k,¬ yh m T q t (C m S)
theorem kc {m T a q n : Nat} {S S' : Finset Nat} (h : Un m a S S') (hs : yh m T q n (C m S')) :
 yh m T (q + 1) (n + 1) (C m S):=by
 obtain ⟨ha,hsub⟩:=mn h
 refine Or.inr (Or.inl ⟨n,rfl,a,zq _ _ (by simpa using ha),zf hs le_rfl le_rfl ?_⟩)
 intro x hx
 rcases hx with hx | hx
 · have:=hsub hx;simp at this
   rcases this with rfl | h'
   · exact Or.inl rfl
   · exact Or.inr (Or.inl h')
 · exact Or.inr (Or.inr hx)
theorem kd {m T a b q n : Nat} {d : Bool} {S S' : Finset Nat} (h : Bi d a b S S') (hs : yh m T q n (C m S')) :
 yh m T (q + 1) n (C m S):=by
 obtain ⟨ha,hb,hsub⟩:=ub h
 refine Or.inr (Or.inr ⟨d,a,zq _ _ (by simpa using ha),b,zq _ _ (by simpa using hb),zf hs le_rfl le_rfl ?_⟩)
 intro x hx
 rcases hx with hx | hx
 · have:=hsub hx;simp at this
   rcases this with rfl | h'
   · exact Or.inl rfl
   · exact Or.inr (Or.inl h')
 · exact Or.inr (Or.inr hx)
theorem vc {m T a k t : Nat} {S S' : Finset Nat} (h : Un m a S S') (hl : zC m T k t S')
 (hm : ∀ q < k + 1,¬ yh m T q (t + 1) (C m S)) : vL m T k t S' :=
 ⟨hl,fun q hq hs => hm (q + 1) (by omega) (kc h hs)⟩
theorem yj {m T a b k t : Nat} {d : Bool} {S S' : Finset Nat} (h : Bi d a b S S') (hl : zC m T k t S')
 (hm : ∀ q < k + 1,¬ yh m T q t (C m S)) : vL m T k t S' :=
 ⟨hl,fun q hq hs => hm (q + 1) (by omega) (kd h hs)⟩
theorem yR {m T a k t : Nat} {S S' : Finset Nat} (h : Un m a S S') (hl : zC m T k t S')
 (hm : ∀ q < k + 1,¬ yh m T q (t + 1) (C m S)) : a ^^^ m∉C m S:=by
 intro hg
 apply hm k (by omega)
 refine zf (zQ hl) le_rfl (by omega) fun x hx => ?_
 have:=(mn h).2 hx;simp at this
 rcases this with rfl | h'
 · exact hg
 · exact Or.inl h'
theorem zI {m T a b k t : Nat} {d : Bool} {S S' : Finset Nat} (h : Bi d a b S S') (hl : zC m T k t S')
 (hm : ∀ q < k + 1,¬ yh m T q t (C m S)) : op d a b∉C m S:=by
 intro hg
 apply hm k (by omega)
 refine zf (zQ hl) le_rfl le_rfl fun x hx => ?_
 have:=(ub h).2.2 hx;simp at this
 rcases this with rfl | h'
 · exact hg
 · exact Or.inl h'
theorem mo {m T n : Nat} {A : Set Nat} : ∀ {q : Nat},
   yh m T q n (C m A) → ∃ k ≤ q,∃ t ≤ n,∃ S0 : Finset Nat,(S0 : Set Nat)⊆C m A∧vL m T k t S0:=by
 intro q
 induction q using Nat.strong_induction_on with
 | _ q ih =>
   intro h;by_cases hlt : ∃ q' < q,yh m T q' n (C m A)
   · obtain ⟨q',hq',hs'⟩:=hlt
     obtain ⟨k,hk,t,ht,S0,hsub,hmin⟩:=ih q' hq' hs'
     exact ⟨k,by omega,t,ht,S0,hsub,hmin⟩
   · push Not at hlt
     obtain ⟨k,hk,t,ht,S0,hsub,hl⟩:=vK h
     have hmin : ∀ r < k,¬ yh m T r t (C m (S0 : Set Nat)):=by
       intro r hr hrs
       apply hlt r (by omega)
       refine zf hrs le_rfl ht ?_
       rintro x (hx | hx)
       · exact hsub hx
       · exact Or.inr hx
     exact ⟨k,hk,t,ht,S0,hsub,hl,hmin⟩
theorem yS {m T : Nat} : ∀ {k t : Nat} {S : Finset Nat},
   vL m T k t S → S.card + t ≤ k + 1∧t ≤ k:=by
 intro k
 induction k with
 | zero =>
   intro t S ⟨⟨ht,hS⟩,_⟩;subst ht;subst hS;simp
 | succ k ih =>
   intro t S ⟨hl,hm⟩
   rcases hl with ⟨t',rfl,a,U,rfl,hl⟩ | ⟨d,a,b,U,hab,rfl,hl⟩
   · have hu : Un m a (insert a U) (insert (a ^^^ m) U):=⟨U,rfl,rfl⟩
     have hih:=ih (vc hu hl hm)
     have hf : a ^^^ m∉U:=fun h => yR hu hl hm (zq _ _ (by simp [h]))
     have h1:=Finset.card_insert_le a U
     rw [Finset.card_insert_of_notMem hf] at hih;omega
   · have hu : Bi d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl⟩
     have hih:=ih (yj hu hl hm)
     have hf : op d a b∉U:=fun h => zI hu hl hm (zq _ _ (by simp [h]))
     have h1:=Finset.card_insert_le a (insert b U)
     have h2:=Finset.card_insert_le b U
     rw [Finset.card_insert_of_notMem hf] at hih;omega
theorem mq {m T k t x : Nat} (hx : x &&& m=x) (hT0 : T≠0) (hTm : T≠m)
   (h : vL m T k t {x}) : (k=0∧t=0∧x=T)∨(k=1∧t=1∧x ^^^ m=T):=by
 have hx_or_m : x ||| m=m:=by
   apply Nat.eq_of_testBit_eq;intro i
   have:=congrArg (fun z => z.testBit i) hx
   simp only [Nat.testBit_and,Nat.testBit_or] at this ⊢;grind
 have hmx_and : m &&& x=x:=by rw [Nat.and_comm];exact hx
 have hmx_or : m ||| x=m:=by rw [Nat.or_comm];exact hx_or_m
 have hcl0 : ∀ q S',S'⊆({0,m,x} : Set Nat) → yh m T q 0 S' → T∈({0,m,x} : Set Nat):=by
   intro q;induction q with
   | zero => intro S' hsub hs;exact hsub hs
   | succ q ih =>
     intro S' hsub hs
     rcases hs with h1 | ⟨n',hn',_⟩ | ⟨d,u,hu,v,hv,h3⟩
     · exact ih S' hsub h1
     · omega
     · refine ih _ (Set.insert_subset ?_ hsub) h3
       have hu':=hsub hu;have hv':=hsub hv
       simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu' hv' ⊢
       rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;> cases d <;>
         simp [op,hx,hx_or_m,hmx_and,hmx_or]
 have hcl : ∀ q n S',S'⊆({0,m,x,x ^^^ m} : Set Nat) → yh m T q n S' → T∈({0,m,x,x ^^^ m} : Set Nat):=by
   intro q;induction q with
   | zero => intro n S' hsub hs;exact hsub hs
   | succ q ih =>
     intro n S' hsub hs
     rcases hs with h1 | ⟨n',rfl,u,hu,h2⟩ | ⟨d,u,hu,v,hv,h3⟩
     · exact ih n S' hsub h1
     · refine ih n' _ (Set.insert_subset ?_ hsub) h2
       have hu':=hsub hu
       simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu' ⊢
       rcases hu' with rfl | rfl | rfl | rfl
       · exact Or.inr (Or.inl (by simp))
       · exact Or.inl (by simp)
       · exact Or.inr (Or.inr (Or.inr rfl))
       · exact Or.inr (Or.inr (Or.inl (by simp)))
     · refine ih n _ (Set.insert_subset ?_ hsub) h3
       have hu':=hsub hu;have hv':=hsub hv
       have hxm_and : (x ^^^ m) &&& m=x ^^^ m:=by
         apply Nat.eq_of_testBit_eq;intro i
         have:=congrArg (fun z => z.testBit i) hx
         simp only [Nat.testBit_and,Nat.testBit_xor] at this ⊢;grind
       have hxm_or_m : (x ^^^ m) ||| m=m:=by
         apply Nat.eq_of_testBit_eq;intro i
         have:=congrArg (fun z => z.testBit i) hx
         simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor] at this ⊢;grind
       have hx_and_xm : x &&& (x ^^^ m)=0:=by
         apply Nat.eq_of_testBit_eq;intro i
         have:=congrArg (fun z => z.testBit i) hx
         simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at this ⊢;grind
       have hx_or_xm : x ||| (x ^^^ m)=m:=by
         apply Nat.eq_of_testBit_eq;intro i
         have:=congrArg (fun z => z.testBit i) hx
         simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor] at this ⊢;grind
       have hmxm_and : m &&& (x ^^^ m)=x ^^^ m:=by rw [Nat.and_comm];exact hxm_and
       have hmxm_or : m ||| (x ^^^ m)=m:=by rw [Nat.or_comm];exact hxm_or_m
       have hxmx_and : (x ^^^ m) &&& x=0:=by rw [Nat.and_comm];exact hx_and_xm
       have hxmx_or : (x ^^^ m) ||| x=m:=by rw [Nat.or_comm];exact hx_or_xm
       simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu' hv' ⊢
       rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl <;> cases d <;>
         simp [op,hx,hxm_and,hxm_or_m,hx_or_m,hx_and_xm,hx_or_xm,hmx_and,hmxm_and,hmx_or,hmxm_or,hxmx_and,hxmx_or]
 have hTmem : T∈({0,m,x,x ^^^ m} : Set Nat):=by
   refine hcl k t (C m (({x} : Finset Nat) : Set Nat)) ?_ (zf (zQ h.1) le_rfl le_rfl (zq _ _))
   rintro y (hy | (hy | hy))
   · simp only [Finset.coe_singleton,Set.mem_singleton_iff] at hy;subst hy;simp
   · rw [hy];simp
   · rw [hy];simp
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hTmem
 rcases hTmem with h0 | hm | hTx | hTxm
 · exact False.elim (hT0 h0)
 · exact False.elim (hTm hm)
 · rcases k with _ | k
   · exact Or.inl ⟨rfl,h.1.1,hTx.symm⟩
   · exfalso;exact h.2 0 (by omega) (Or.inl (by simp [hTx]))
 · cases t with
   | zero =>
     have hT0m : T∈({0,m,x} : Set Nat):=by
       refine hcl0 k (C m (({x} : Finset Nat) : Set Nat)) ?_ (zf (zQ h.1) le_rfl le_rfl (zq _ _))
       rintro y (hy | (hy | hy))
       · simp only [Finset.coe_singleton,Set.mem_singleton_iff] at hy;subst hy;simp
       · rw [hy];simp
       · rw [hy];simp
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hT0m
     rcases hT0m with h0 | hm | hTx
     · exact False.elim (hT0 h0)
     · exact False.elim (hTm hm)
     · rcases k with _ | k
       · exact Or.inl ⟨rfl,rfl,hTx.symm⟩
       · exfalso;exact h.2 0 (by omega) (Or.inl (by simp [hTx]))
   | succ t' =>
     rcases k with _ | k
     · rcases h.1 with ⟨ht,_⟩;omega
     · rcases k with _ | k
       · rcases h.1 with ⟨t0,ht0,a,U,hS,hl⟩ | ⟨d,a,b,U,hab,hS,_⟩
         · exact Or.inr ⟨rfl,by rcases hl with ⟨rfl,_⟩;omega,hTxm.symm⟩
         · exfalso
           have ha' : a∈({x} : Finset Nat):=by rw [hS];simp
           have hb' : b∈({x} : Finset Nat):=by rw [hS];simp
           have ha : a=x:=by simpa using ha'
           have hb : b=x:=by simpa using hb'
           exact hab (ha.trans hb.symm)
       · exfalso
         refine h.2 1 (by omega) (Or.inr (Or.inl ⟨t',rfl,x,Or.inl (by simp),?_⟩))
         simp [yh,hTxm]
def kp (a n : Nat) (X : Finset Nat) : Finset Nat:=insert a (X.erase n)
theorem ke {a n b c : Nat} {d : Bool} {X X' : Finset Nat} (h : Bi d b c X X') (h1 : b≠n) (h2 : c≠n)
 (h3 : op d b c≠n) : Bi d b c (kp a n X) (kp a n X'):=by
 obtain ⟨hab,U,rfl,rfl⟩:=h
 refine ⟨hab,insert a (U.erase n),?_,?_⟩ <;> ext x <;> simp [kp] <;> grind
theorem rl {m a : Nat} {X : Finset Nat} (h : a ^^^ m∈X) : Un m a (kp a (a ^^^ m) X) X :=
 ⟨X.erase (a ^^^ m),rfl,by rw [Finset.insert_erase h]⟩
theorem rb {m a : Nat} {S S' : Finset Nat} (h : Un m a S S') (hn : a ^^^ m∉S) : kp a (a ^^^ m) S'=S:=by
 obtain ⟨U,rfl,rfl⟩:=h
 simp at hn
 simp [kp,hn.2]
theorem rG {b c n : Nat} {d : Bool} {X X' : Finset Nat} (h : Bi d b c X X') (hn : n∈X) (h1 : b≠n)
 (h2 : c≠n) : n∈X':=by
 obtain ⟨_,U,rfl,rfl⟩:=h
 simp at hn ⊢;rcases hn with h | h | h
 · exact absurd h.symm h1
 · exact absurd h.symm h2
 · exact Or.inr h
theorem uc (d : Bool) (a b n : Nat) : op d a b &&& n=op d (a &&& n) (b &&& n):=by
 apply Nat.eq_of_testBit_eq;intro i
 cases d <;> simp [zP] <;> grind
theorem vd {m n : Nat} (hn : n &&& m=n) (a : Nat) : (a ^^^ m) &&& n=(a &&& n) ^^^ n:=by
 apply Nat.eq_of_testBit_eq;intro i
 have:=congrArg (fun x => x.testBit i) hn
 simp at this ⊢;grind
theorem vE {n x : Nat} {S : Finset Nat} (h : x∈S) : x &&& n∈C n (Im n S):=Or.inl ⟨x,by simpa using h,rfl⟩
theorem rH {n x : Nat} {S : Set Nat} (h : vB n x) : x &&& n∈C n S:=by rcases h with h | h <;> simp [C,h]
theorem rI {m n a : Nat} (hn : n &&& m=n) : vB n (a ^^^ m) ↔ vB n a:=by
 unfold vB;rw [vd hn];constructor
 · rintro (h | h)
   · right;have:=congrArg (· ^^^ n) h;simpa using this
   · left;have:=congrArg (· ^^^ n) h;simpa using this
 · rintro (h | h) <;> simp [h]
theorem mL {n a b : Nat} (d : Bool) (ha : vB n a) :
 op d a b &&& n=0∨op d a b &&& n=n∨op d a b &&& n=b &&& n:=by
 rw [uc]
 rcases ha with h | h <;> rw [h] <;> cases d
 · left;simp [op]
 · right;right;simp [op]
 · right;right;apply Nat.eq_of_testBit_eq;intro i;simp [op]
 · right;left;apply Nat.eq_of_testBit_eq;intro i;simp [op]
theorem rJ {n a b : Nat} (d : Bool) (ha : vB n a) (hb : vB n b) : vB n (op d a b):=by
 rcases mL (b:=b) d ha with h | h | h
 · exact Or.inl h
 · exact Or.inr h
 · unfold vB at hb ⊢;rw [h];exact hb
theorem mM {n a b : Nat} {S : Finset Nat} (d : Bool) (h : vB n a∨vB n b) (ha : a∈S) (hb : b∈S) :
 op d a b &&& n∈C n (Im n S):=by
 rcases h with h | h
 · rcases mL (b:=b) d h with e | e | e <;> rw [e]
   · simp [C]
   · simp [C]
   · exact vE hb
 · rw [yx]
   rcases mL (b:=a) d h with e | e | e <;> rw [e]
   · simp [C]
   · simp [C]
   · exact vE ha
theorem vM {n g : Nat} {S S' : Finset Nat} {Q : Set Nat} (h : S'⊆insert g S) (hg : g &&& n∈Q)
 (hQ : C n (Im n S)⊆Q) : C n (Im n S')⊆Q:=by
 rintro x (⟨y,hy,rfl⟩ | hx)
 · have:=h hy;simp at this
   rcases this with rfl | h'
   · exact hg
   · exact hQ (vE h')
 · exact hQ (Or.inr hx)
theorem rU {m T n a q r : Nat} {S S' : Finset Nat} (hn : n &&& m=n) (h : Un m a S S')
 (hs : yh n (T &&& n) q r (C n (Im n S'))) : yh n (T &&& n) (q + 1) (r + 1) (C n (Im n S)):=by
 obtain ⟨ha,hsub⟩:=mn h
 refine Or.inr (Or.inl ⟨r,rfl,a &&& n,vE ha,zf hs le_rfl le_rfl (vM hsub ?_ (Set.subset_insert _ _))⟩)
 rw [vd hn];exact Or.inl rfl
theorem rV {T n a b q r : Nat} {d : Bool} {S S' : Finset Nat} (h : Bi d a b S S')
 (hs : yh n (T &&& n) q r (C n (Im n S'))) : yh n (T &&& n) (q + 1) r (C n (Im n S)):=by
 obtain ⟨ha,hb,hsub⟩:=ub h
 refine Or.inr (Or.inr ⟨d,a &&& n,vE ha,b &&& n,vE hb,zf hs le_rfl le_rfl (vM hsub ?_ (Set.subset_insert _ _))⟩)
 rw [uc];exact Or.inl rfl
theorem mV {m T n a q r : Nat} {S S' : Finset Nat} (hn : n &&& m=n) (h : Un m a S S') (hc : vB n a)
 (hs : yh n (T &&& n) q r (C n (Im n S'))) : yh n (T &&& n) q (r + 1) (C n (Im n S)) :=
 zf hs le_rfl (by omega) (vM (mn h).2 (rH ((rI hn).mpr hc)) subset_rfl)
theorem mr {T n a b q r : Nat} {d : Bool} {S S' : Finset Nat} (h : Bi d a b S S') (hc : vB n a∨vB n b)
 (hs : yh n (T &&& n) q r (C n (Im n S'))) : yh n (T &&& n) q r (C n (Im n S)) :=
 zf hs le_rfl le_rfl (vM (ub h).2.2 (mM d hc (ub h).1 (ub h).2.1) subset_rfl)
theorem yO {m T n : Nat} (hn : n &&& m=n) (hT0 : T &&& n≠0) (hT1 : T &&& n≠n) :
   ∀ {k t : Nat} {S : Finset Nat},vL m T k t S →
     ∃ q,q + (S.filter (vB n)).card ≤ k∧yh n (T &&& n) q t (C n (Im n S)):=by
 intro k
 induction k with
 | zero =>
   intro t S ⟨⟨ht,hS⟩,_⟩;subst ht;subst hS
   refine ⟨0,?_,vE (by simp)⟩
   rw [Finset.filter_eq_empty_iff.mpr]
   · simp
   intro x hx;simp at hx;subst hx
   rintro (h | h);exacts [hT0 h,hT1 h]
 | succ k ih =>
   intro t S ⟨hl,hm⟩;classical
   rcases hl with ⟨t',rfl,a,U,rfl,hl⟩ | ⟨d,a,b,U,hab,rfl,hl⟩
   · have hu : Un m a (insert a U) (insert (a ^^^ m) U):=⟨U,rfl,rfl⟩
     obtain ⟨q,hq,hs⟩:=ih (vc hu hl hm)
     have h1 : (U.filter (vB n)).card ≤ ((insert (a ^^^ m) U).filter (vB n)).card :=
       Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
     by_cases hc : vB n a
     · refine ⟨q,?_,mV hn hu hc hs⟩
       rw [Finset.filter_insert,if_pos hc]
       have:=Finset.card_insert_le a (U.filter (vB n));omega
     · refine ⟨q + 1,?_,rU hn hu hs⟩
       rw [Finset.filter_insert,if_neg hc];omega
   · have hu : Bi d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl⟩
     obtain ⟨q,hq,hs⟩:=ih (yj hu hl hm)
     have hf : op d a b∉U:=fun h => zI hu hl hm (zq _ _ (by simp [h]))
     have h1 : (U.filter (vB n)).card ≤ ((insert (op d a b) U).filter (vB n)).card :=
       Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
     have ca:=Finset.card_insert_le a (U.filter (vB n))
     have cb:=Finset.card_insert_le b (U.filter (vB n))
     by_cases hca : vB n a
     · refine ⟨q,?_,mr hu (Or.inl hca) hs⟩
       rw [Finset.filter_insert,if_pos hca,Finset.filter_insert];by_cases hcb : vB n b
       · rw [if_pos hcb]
         rw [Finset.filter_insert,if_pos (rJ d hca hcb),Finset.card_insert_of_notMem (by simp [hf])] at hq
         have:=Finset.card_insert_le a (insert b (U.filter (vB n)));omega
       · rw [if_neg hcb];omega
     · rw [Finset.filter_insert,if_neg hca,Finset.filter_insert]
       by_cases hcb : vB n b
       · refine ⟨q,?_,mr hu (Or.inr hcb) hs⟩
         rw [if_pos hcb];omega
       · refine ⟨q + 1,?_,rV hu hs⟩
         rw [if_neg hcb];omega
theorem mN {m T k t : Nat} (hT : T &&& m=T) (hT0 : T≠0) (hT1 : T≠m) {S : Finset Nat}
 (hS : ∀ x∈S,x &&& m=x) (h : vL m T k t S) : 0∉S∧m∉S:=by
 obtain ⟨q,hq,hs⟩:=yO (Nat.and_self m) (by rwa [hT]) (by rwa [hT]) h
 have hi : Im m S=(S : Set Nat):=by
   ext x;constructor
   · rintro ⟨y,hy,rfl⟩;simp only;rw [hS y hy];exact hy
   · intro hx;exact ⟨x,hx,hS x hx⟩
 rw [hi,hT] at hs
 have key : ∀ x∈S,¬ vB m x:=by
   intro x hx hc
   have : 0 < (S.filter (vB m)).card:=Finset.card_pos.mpr ⟨x,by simp [hx,hc]⟩
   exact h.2 q (by omega) hs
 exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)),fun h1 => key m h1 (Or.inr (by simp))⟩
def zy (N : Nat) (d : Bool) (w i : Nat) : Bool :=
 bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : Nat) : Bool:=decide (0 < t)
theorem vv {N w i : Nat} (e : Bool) (h : zy N e w i=true) : zy N true w i=true:=by
 revert h;cases e <;> simp [zy] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
theorem uy {N m T i : Nat} (m1 : m.testBit i=true) (m2 : m.testBit (N + i)=true)
   (t1 : T.testBit i=true) (t2 : T.testBit (N + i)=false) :
   ∀ {k t : Nat} {S : Finset Nat},zC m T k t S → ∃ w∈S,zy N (pos' t) w i=true:=by
 intro k
 induction k with
 | zero =>
   intro t S ⟨ht,hS⟩;subst ht;subst hS
   exact ⟨T,by simp,by simp [zy,pos',t1,t2]⟩
 | succ k ih =>
   intro t S hl
   rcases hl with ⟨t',rfl,a,U,rfl,hl⟩ | ⟨d,a,b,U,_,rfl,hl⟩
   · obtain ⟨w,hw,hs⟩:=ih hl
     have weak : zy N true w i=true:=vv _ hs
     simp at hw
     rcases hw with rfl | hw
     · refine ⟨a,by simp,?_⟩
       revert weak;simp [zy,pos',m1,m2]
     · exact ⟨w,by simp [hw],by simpa [pos'] using weak⟩
   · obtain ⟨w,hw,hs⟩:=ih hl
     simp at hw
     rcases hw with rfl | hw
     · by_cases ha : zy N (pos' t) a i=true
       · exact ⟨a,by simp,ha⟩
       · refine ⟨b,by simp,?_⟩
         revert hs ha
         unfold zy;simp only [zP]
         cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
           cases b.testBit (N + i) <;> simp
     · exact ⟨w,by simp [hw],hs⟩
def Uq (N : Nat) (e : Bool) (S : Finset Nat) (a i : Nat) : Prop :=
 zy N e a i=true∧∀ c∈S,c≠a → zy N e c i=false
def Lg (N m T i : Nat) : Prop :=
 m.testBit i=true∧m.testBit (N + i)=true∧T.testBit i=true∧T.testBit (N + i)=false
theorem mW {N m T a b k t c i : Nat} {d e : Bool} {U : Finset Nat}
 (he : e=true∨e=pos' t) (hl : zC m T k t (insert (op d a b) U))
 (ha : a∉U) (hb : b∉U) (hi : Lg N m T i)
 (hc : c∈insert a (insert b U)) (h : Uq N e (insert a (insert b U)) c i) :
 Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain ⟨w,hw,hs⟩:=uy hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 hl
 have hs : zy N e w i=true:=by
   rcases he with rfl | rfl
   · exact vv _ hs
   · exact hs
 by_cases hcc : c=a∨c=b
 · rw [if_pos hcc]
   have hU : ∀ x∈U,zy N e x i=false:=by
     intro x hx
     refine h.2 x (by simp [hx]) ?_
     rintro rfl
     rcases hcc with rfl | rfl;exacts [ha hx,hb hx]
   simp at hw
   rcases hw with rfl | hw
   · refine ⟨hs,fun x hx hne => ?_⟩
     simp at hx;exact hU x (hx.resolve_left hne)
   · rw [hU w hw] at hs;simp at hs
 · rw [if_neg hcc]
   push Not at hcc
   refine ⟨h.1,fun x hx hne => ?_⟩
   simp at hx
   rcases hx with rfl | hx
   · have h1:=h.2 a (by simp) (Ne.symm hcc.1)
     have h2:=h.2 b (by simp) (Ne.symm hcc.2)
     revert h1 h2;unfold zy;simp only [zP]
     cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
       cases b.testBit (N + i) <;> simp
   · exact h.2 x (by simp [hx]) hne
theorem vC {N m T a c i : Nat} {U : Finset Nat} (hi : Lg N m T i) (ha : a∉U)
 (hc : c∈insert a U) (h : Uq N true (insert a U) c i) :
 Uq N true (insert (a ^^^ m) U) (if c=a then a ^^^ m else c) i:=by
 have hn : zy N true (a ^^^ m) i=zy N true a i:=by simp [zy,hi.1,hi.2.1]
 by_cases hcc : c=a
 · rw [if_pos hcc];subst hcc
   refine ⟨by rw [hn];exact h.1,fun x hx hne => ?_⟩
   simp at hx
   exact h.2 x (by simp [hx.resolve_left hne]) (fun e => ha (e ▸ hx.resolve_left hne))
 · rw [if_neg hcc]
   refine ⟨h.1,fun x hx hne => ?_⟩
   simp at hx
   rcases hx with rfl | hx
   · rw [hn];exact h.2 a (by simp) (Ne.symm hcc)
   · exact h.2 x (by simp [hx]) hne
theorem vw {x y g c : Nat} {U : Finset Nat} (hc : c∈insert x (insert y U)) :
 (if c=x∨c=y then g else c)∈insert g U:=by
 split_ifs with h
 · simp
 · simp only [Finset.mem_insert] at hc ⊢;tauto
theorem mO {x y g a b : Nat} {U : Finset Nat} (hg : g∉U) (ha : a∈insert x (insert y U)) (hb : b∈insert x (insert y U))
 (hab : a≠b) (h : ¬ ((a=x∨a=y)∧(b=x∨b=y))) :
 (if a=x∨a=y then g else a)≠(if b=x∨b=y then g else b):=by
 simp only [Finset.mem_insert] at ha hb
 split_ifs with p q q
 · exact absurd ⟨p,q⟩ h
 · rintro rfl;tauto
 · rintro rfl;tauto
 · exact hab
theorem uz {m T a b k t : Nat} {d : Bool} {U : Finset Nat} (hab : a≠b) (hl : zC m T k t (insert (op d a b) U))
 (hm : ∀ q < k + 1,¬ yh m T q t (C m ((insert a (insert b U) : Finset Nat) : Set Nat)))
 (hc : (insert a (insert b U)).card + t=k + 2) :
 a∉U∧b∉U∧op d a b∉U∧(insert (op d a b) U).card + t=k + 1∧vL m T k t (insert (op d a b) U):=by
 have hu : Bi d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl⟩
 have hf : op d a b∉U:=fun h => zI hu hl hm (zq _ _ (by simp [h]))
 have hmin:=yj hu hl hm
 have hs:=(yS hmin).1
 rw [Finset.card_insert_of_notMem hf] at hs ⊢
 have h1:=Finset.card_insert_le a (insert b U)
 have h2:=Finset.card_insert_le b U
 have ha : a∉insert b U:=fun h => by rw [Finset.insert_eq_of_mem h] at hc;omega
 have hb : b∉U:=fun h => by rw [Finset.insert_eq_of_mem h] at hc h1;omega
 exact ⟨fun h => ha (by simp [h]),hb,hf,by omega,hmin⟩
theorem mC {m T a k t : Nat} {U : Finset Nat} (hl : zC m T k t (insert (a ^^^ m) U))
 (hm : ∀ q < k + 1,¬ yh m T q (t + 1) (C m ((insert a U : Finset Nat) : Set Nat)))
 (hc : (insert a U).card + (t + 1)=k + 2) :
 a∉U∧a ^^^ m∉U∧(insert (a ^^^ m) U).card + t=k + 1∧vL m T k t (insert (a ^^^ m) U):=by
 have hu : Un m a (insert a U) (insert (a ^^^ m) U):=⟨U,rfl,rfl⟩
 have hf : a ^^^ m∉U:=fun h => yR hu hl hm (zq _ _ (by simp [h]))
 have hmin:=vc hu hl hm
 have hs:=(yS hmin).1
 rw [Finset.card_insert_of_notMem hf] at hs ⊢
 have h1:=Finset.card_insert_le a U
 have ha : a∉U:=fun h => by rw [Finset.insert_eq_of_mem h] at hc;omega
 exact ⟨ha,hf,by omega,hmin⟩
theorem kr {N m T : Nat} : ∀ {k : Nat} {S : Finset Nat},
   zC m T k 0 S → (∀ q < k,¬ yh m T q 0 (C m (S : Set Nat))) →
   S.card=k + 1 → ∀ {i1 i2 j1 j2 : Nat},Lg N m T i1 → Lg N m T i2 → Lg N m T j1 → Lg N m T j2 →
   ∀ {a b : Nat},a∈S → b∈S → a≠b →
   (∀ w∈S,w.testBit i1=w.testBit i2) → (∀ w∈S,w.testBit (N + j1)=w.testBit (N + j2)) →
   Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False:=by
 intro k
 induction k with
 | zero =>
   intro S ⟨_,hS⟩ _ _ _ _ _ _ _ _ _ _ a b ha hb hab _ _ _ _ _ _;subst hS;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | succ k ih =>
   intro S hl hm hc i1 i2 j1 j2 h1 h2 h3 h4 a b ha hb hab r1 r2 u1 u2 u3 u4
   rcases hl with ⟨t',ht',_⟩ | ⟨d,x,y,U,hxy,rfl,hl⟩
   · omega
   · obtain ⟨hx,hy,hg,hc',hmin⟩:=uz hxy hl hm (by simpa using hc)
     have tr : ∀ {c i},Lg N m T i → c∈insert x (insert y U) → Uq N false (insert x (insert y U)) c i →
         Uq N false (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
       fun hi hcm h => mW (Or.inr (by simp [pos'])) hl hx hy hi hcm h
     by_cases hab' : (a=x∨a=y)∧(b=x∨b=y)
     · have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4
       rw [if_pos hab'.1] at v1 v3;rw [if_pos hab'.2] at v2 v4
       have hop : op d x y=op d a b:=by
         rcases hab' with ⟨rfl | rfl,rfl | rfl⟩
         · exact absurd rfl hab
         · rfl
         · exact yx _ _ _
         · exact absurd rfl hab
       rw [hop] at v1 v2 v3 v4
       have e1:=r1 b hb;have e2:=r2 b hb
       have n1:=u1.2 b hb (Ne.symm hab);have n3:=u3.2 b hb (Ne.symm hab)
       have s1:=v1.1;have s3:=v3.1;have s2:=u2.1;have s4:=u4.1
       revert e1 e2 n1 n3 s1 s3 s2 s4
       unfold zy;simp only [zP]
       cases d <;> simp <;> grind
     · refine ih hl hmin.2 (by simpa using hc') h1 h2 h3 h4 (vw ha) (vw hb) (mO hg ha hb hab hab') ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
       · intro w hw;simp at hw
         rcases hw with rfl | hw
         · simp only [zP,r1 x (by simp),r1 y (by simp)]
         · exact r1 w (by simp [hw])
       · intro w hw;simp at hw
         rcases hw with rfl | hw
         · simp only [zP,r2 x (by simp),r2 y (by simp)]
         · exact r2 w (by simp [hw])
theorem rW {N m T : Nat} : ∀ {k t : Nat} {S : Finset Nat},
   zC m T k t S → (∀ q < k,¬ yh m T q t (C m (S : Set Nat))) →
   S.card + t=k + 1 → ∀ {i j : Nat},Lg N m T i → Lg N m T j →
   ∀ {a : Nat},a∈S → Uq N true S a i → Uq N true S a j → a.testBit i=a.testBit j:=by
 intro k
 induction k with
 | zero =>
   intro t S ⟨_,hS⟩ _ _ i j h1 h2 a ha _ _;subst hS;simp at ha;subst ha;rw [h1.2.2.1,h2.2.2.1]
 | succ k ih =>
   intro t S hl hm hc i j h1 h2 a ha u1 u2
   rcases hl with ⟨t',rfl,x,U,rfl,hl⟩ | ⟨d,x,y,U,hxy,rfl,hl⟩
   · obtain ⟨hx,hg,hc',hmin⟩:=mC hl hm (by omega)
     have:=ih hl hmin.2 hc' h1 h2 (a:=if a=x then x ^^^ m else a) (by split_ifs with h <;> simp at ha ⊢;tauto)
       (vC h1 hx ha u1) (vC h2 hx ha u2)
     split_ifs at this with h
     · subst h;simpa [h1.1,h2.1] using this
     · exact this
   · obtain ⟨hx,hy,hg,hc',hmin⟩:=uz hxy hl hm (by omega)
     have v1:=mW (Or.inl rfl) hl hx hy h1 ha u1
     have v2:=mW (Or.inl rfl) hl hx hy h2 ha u2
     have:=ih hl hmin.2 hc' h1 h2 (vw ha) v1 v2
     split_ifs at this v1 v2 with h
     · obtain ⟨b,hb,hab,hop⟩ : ∃ b∈insert x (insert y U),b≠a∧op d x y=op d a b:=by
         rcases h with rfl | rfl
         · exact ⟨y,by simp,Ne.symm hxy,rfl⟩
         · exact ⟨x,by simp,hxy,yx _ _ _⟩
       rw [hop] at this v1 v2
       have n1:=u1.2 b hb hab;have n2:=u2.2 b hb hab
       have s1:=v1.1;have s2:=v2.1;have p1:=u1.1;have p2:=u2.1
       revert this n1 n2 s1 s2 p1 p2
       unfold zy;simp only [zP]
       cases d <;> simp <;> grind
     · exact this
theorem ks {N m T : Nat} : ∀ {k t : Nat} {S : Finset Nat},
   zC m T k t S → (∀ q < k,¬ yh m T q t (C m (S : Set Nat))) →
   S.card + t=k + 1 → ∀ {i1 i2 j1 j2 : Nat},Lg N m T i1 → Lg N m T i2 → Lg N m T j1 → Lg N m T j2 →
   ∀ {a b : Nat},a∈S → b∈S → a≠b →
   (∀ w∈S,w.testBit i1=w.testBit i2) → (∀ w∈S,w.testBit (N + j1)=w.testBit (N + j2)) →
   Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False:=by
 intro k
 induction k with
 | zero =>
   intro t S ⟨_,hS⟩ _ _ _ _ _ _ _ _ _ _ a b ha hb hab _ _ _ _ _ _;subst hS;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | succ k ih =>
   intro t S hl hm hc i1 i2 j1 j2 h1 h2 h3 h4 a b ha hb hab r1 r2 u1 u2 u3 u4
   rcases hl with ⟨t',rfl,x,U,rfl,hl⟩ | ⟨d,x,y,U,hxy,rfl,hl⟩
   · obtain ⟨hx,hg,hc',hmin⟩:=mC hl hm (by omega)
     refine ih hl hmin.2 hc' h1 h2 h3 h4 ?_ ?_ ?_ ?_ ?_ (vC h1 hx ha u1) (vC h2 hx hb u2) (vC h3 hx ha u3) (vC h4 hx hb u4)
     · split_ifs with h <;> simp at ha ⊢;tauto
     · split_ifs with h <;> simp at hb ⊢;tauto
     · split_ifs with p q q
       · exact absurd (p.trans q.symm) hab
       · intro e;simp at hb;rw [← e] at hb;rcases hb with h | h
         · exact q (by rw [← e,h])
         · exact hg h
       · intro e;simp at ha;rw [e] at ha;rcases ha with h | h
         · exact p (by rw [e,h])
         · exact hg h
       · exact hab
     · intro w hw;simp at hw
       rcases hw with rfl | hw
       · simp [r1 x (by simp),h1.1,h2.1]
       · exact r1 w (by simp [hw])
     · intro w hw;simp at hw
       rcases hw with rfl | hw
       · simp [r2 x (by simp),h3.2.1,h4.2.1]
       · exact r2 w (by simp [hw])
   · obtain ⟨hx,hy,hg,hc',hmin⟩:=uz hxy hl hm (by omega)
     have tr : ∀ {c i},Lg N m T i → c∈insert x (insert y U) → Uq N true (insert x (insert y U)) c i →
         Uq N true (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
       fun hi hcm h => mW (Or.inl rfl) hl hx hy hi hcm h
     by_cases hab' : (a=x∨a=y)∧(b=x∨b=y)
     · have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4
       rw [if_pos hab'.1] at v1 v3;rw [if_pos hab'.2] at v2 v4
       have hpol:=rW hl hmin.2 hc' h1 h3 (by simp) v1 v3
       have hop : op d x y=op d a b:=by
         rcases hab' with ⟨rfl | rfl,rfl | rfl⟩
         · exact absurd rfl hab
         · rfl
         · exact yx _ _ _
         · exact absurd rfl hab
       rw [hop] at v1 v2 v3 v4 hpol
       have e1:=r1 a ha;have e2:=r2 a ha;have e1b:=r1 b hb;have e2b:=r2 b hb
       have n1:=u1.2 b hb (Ne.symm hab);have n3:=u3.2 b hb (Ne.symm hab)
       have n2:=u2.2 a ha hab;have n4:=u4.2 a ha hab
       have s1:=v1.1;have s3:=v3.1;have s2:=v2.1;have s4:=v4.1
       have p1:=u1.1;have p2:=u2.1;have p3:=u3.1;have p4:=u4.1
       revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
       unfold zy;simp only [zP]
       cases d <;> simp <;> grind
     · refine ih hl hmin.2 hc' h1 h2 h3 h4 (vw ha) (vw hb) (mO hg ha hb hab hab') ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
       · intro w hw;simp at hw
         rcases hw with rfl | hw
         · simp only [zP,r1 x (by simp),r1 y (by simp)]
         · exact r1 w (by simp [hw])
       · intro w hw;simp at hw
         rcases hw with rfl | hw
         · simp only [zP,r2 x (by simp),r2 y (by simp)]
         · exact r2 w (by simp [hw])
def Ht (N m T : Nat) (e : Bool) (S : Finset Nat) (a b : Nat) : Prop :=
 ∃ i1 i2 j1 j2,Lg N m T i1∧Lg N m T i2∧Lg N m T j1∧Lg N m T j2 ∧
 (∀ w∈S,w.testBit i1=w.testBit i2)∧(∀ w∈S,w.testBit (N + j1)=w.testBit (N + j2)) ∧
 Uq N e S a i1∧Uq N e S b i2∧Uq N e S a j1∧Uq N e S b j2 ∧
 a.testBit i1=a.testBit j1∧b.testBit i2=b.testBit j2
theorem rK {N m T : Nat} {e : Bool} {S : Finset Nat} {a b : Nat} (h : Ht N m T e S a b) : Ht N m T e S b a:=by
 obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 exact ⟨i2,i1,j2,j1,l2,l1,l4,l3,fun w hw => (r1 w hw).symm,fun w hw => (r2 w hw).symm,u2,u1,u4,u3,p2,p1⟩
theorem vk {N m T a b k t c i : Nat} {d e : Bool} {U : Finset Nat}
 (he : e=true∨e=pos' t) (hl : zC m T k t (insert (op d a b) U))
 (hi : Lg N m T i) (hc : c∈insert a (insert b U)) (h1 : c=a → a∉U) (h2 : c=b → b∉U)
 (h : Uq N e (insert a (insert b U)) c i) :
 Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain ⟨w,hw,hs⟩:=uy hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 hl
 have hs : zy N e w i=true:=by
   rcases he with rfl | rfl
   · exact vv _ hs
   · exact hs
 by_cases hcc : c=a∨c=b
 · rw [if_pos hcc]
   have hcU : c∉U:=by rcases hcc with rfl | rfl;exacts [h1 rfl,h2 rfl]
   have hU : ∀ x∈U,zy N e x i=false:=by
     intro x hx
     refine h.2 x (by simp [hx]) ?_
     rintro rfl;exact hcU hx
   simp at hw
   rcases hw with rfl | hw
   · refine ⟨hs,fun x hx hne => ?_⟩
     simp at hx;exact hU x (hx.resolve_left hne)
   · rw [hU w hw] at hs;simp at hs
 · rw [if_neg hcc]
   push Not at hcc
   refine ⟨h.1,fun x hx hne => ?_⟩
   simp at hx
   rcases hx with rfl | hx
   · have h1:=h.2 a (by simp) (Ne.symm hcc.1)
     have h2:=h.2 b (by simp) (Ne.symm hcc.2)
     revert h1 h2;unfold zy;simp only [zP]
     cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
       cases b.testBit (N + i) <;> simp
   · exact h.2 x (by simp [hx]) hne
theorem rn {N a b i : Nat} {d e : Bool} (ha : zy N e a i=true) (hb : zy N e b i=false) (ho : zy N e (op d a b) i=true) :
 (op d a b).testBit i=a.testBit i:=by
 revert ha hb ho;unfold zy;simp only [zP]
 cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
   cases b.testBit (N + i) <;> simp
theorem uu {N a b c i : Nat} {d e : Bool} {U : Finset Nat} (hab : a≠b) (h : Uq N e (insert a (insert b U)) c i)
 (hu : Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i) :
 (if c=a∨c=b then op d a b else c).testBit i=c.testBit i:=by
 by_cases hcc : c=a∨c=b
 · rw [if_pos hcc] at hu ⊢
   rcases hcc with rfl | rfl
   · exact rn h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
   · rw [yx] at hu ⊢
     exact rn h.1 (h.2 a (by simp) hab) hu.1
 · rw [if_neg hcc]
theorem mX {N m T a b k t c1 c2 : Nat} {d e : Bool} {U : Finset Nat}
 (hab : a≠b) (he : e=true∨e=pos' t) (hl : zC m T k t (insert (op d a b) U))
 (hc1 : c1∈insert a (insert b U)) (hc2 : c2∈insert a (insert b U))
 (h1 : c1=a → a∉U) (h1' : c1=b → b∉U) (h2 : c2=a → a∉U) (h2' : c2=b → b∉U)
 (h : Ht N m T e (insert a (insert b U)) c1 c2) :
 Ht N m T e (insert (op d a b) U) (if c1=a∨c1=b then op d a b else c1) (if c2=a∨c2=b then op d a b else c2):=by
 obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have v1:=vk he hl l1 hc1 h1 h1' u1
 have v2:=vk he hl l2 hc2 h2 h2' u2
 have v3:=vk he hl l3 hc1 h1 h1' u3
 have v4:=vk he hl l4 hc2 h2 h2' u4
 refine ⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,v1,v2,v3,v4,?_,?_⟩
 · intro w hw;simp at hw
   rcases hw with rfl | hw
   · simp only [zP,r1 a (by simp),r1 b (by simp)]
   · exact r1 w (by simp [hw])
 · intro w hw;simp at hw
   rcases hw with rfl | hw
   · simp only [zP,r2 a (by simp),r2 b (by simp)]
   · exact r2 w (by simp [hw])
 · rw [uu hab u1 v1,uu hab u3 v3,p1]
 · rw [uu hab u2 v2,uu hab u4 v4,p2]
theorem ro {N m T a b k t : Nat} {d e : Bool} {U : Finset Nat}
 (hab : a≠b) (he : e=true∨e=pos' t) (hl : zC m T k t (insert (op d a b) U))
 (ha : a∉U) (hb : b∉U) (h : Ht N m T e (insert a (insert b U)) a b) : False:=by
 obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have v1:=(vk he hl l1 (by simp) (fun _ => ha) (fun _ => hb) u1).1
 have v2:=(vk he hl l2 (by simp) (fun _ => ha) (fun _ => hb) u2).1
 have v3:=(vk he hl l3 (by simp) (fun _ => ha) (fun _ => hb) u3).1
 have v4:=(vk he hl l4 (by simp) (fun _ => ha) (fun _ => hb) u4).1
 simp only [true_or,or_true,if_true] at v1 v2 v3 v4
 have e1:=r1 a (by simp);have e2:=r2 a (by simp);have e1b:=r1 b (by simp);have e2b:=r2 b (by simp)
 have n1:=u1.2 b (by simp) (Ne.symm hab);have n3:=u3.2 b (by simp) (Ne.symm hab)
 have n2:=u2.2 a (by simp) hab;have n4:=u4.2 a (by simp) hab
 have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1
 revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
 unfold zy;simp only [zP]
 cases e <;> cases d <;> simp <;> grind
theorem kt {N m T : Nat} {e : Bool} : ∀ {k t : Nat} {S : Finset Nat},
   zC m T k t S → (∀ q < k,¬ yh m T q t (C m (S : Set Nat))) → (e=true∨t=0) →
   ∃ (x : Nat) (f : Nat → Nat),S.card + t + x=k + 1∧(∀ a∈S,f a ≤ x) ∧
     ∀ a∈S,∀ b∈S,a≠b → Ht N m T e S a b → f a≠f b:=by
 intro k
 induction k with
 | zero =>
   intro t S ⟨ht,hS⟩ _ _;subst ht;subst hS
   refine ⟨0,fun _ => 0,by simp,by simp,?_⟩
   intro a ha b hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | succ k ih =>
   intro t S hl hm he
   rcases hl with ⟨t,rfl,a,U,rfl,hl⟩ | ⟨d,a,b,U,hab,rfl,hl⟩
   · have he1 : e=true:=he.resolve_right (by omega)
     subst he1
     have hu : Un m a (insert a U) (insert (a ^^^ m) U):=⟨U,rfl,rfl⟩
     have hf : a ^^^ m∉U:=fun h => yR hu hl hm (zq _ _ (by simp [h]))
     have hmin:=vc hu hl hm
     obtain ⟨x,f,hx,hfx,hc⟩:=ih hl hmin.2 (Or.inl rfl)
     rw [Finset.card_insert_of_notMem hf] at hx
     have sm : ∀ {i1 i2 : Nat},m.testBit i1=true → m.testBit i2=true → (∀ w∈insert a U,w.testBit i1=w.testBit i2) →
         ∀ w∈insert (a ^^^ m) U,w.testBit i1=w.testBit i2:=by
       intro i1 i2 m1 m2 r w hw;simp at hw
       rcases hw with rfl | hw
       · simp [r a (by simp),m1,m2]
       · exact r w (by simp [hw])
     by_cases ha : a∈U
     · have eS : insert a U=U:=Finset.insert_eq_of_mem ha
       refine ⟨x + 1,fun c => if c=a then x + 1 else f c,by rw [eS];omega,?_,?_⟩
       · intro c hcS;rw [eS] at hcS
         by_cases hca : c=a
         · simp [hca]
         · simp only [hca,if_false];have:=hfx c (by simp [hcS]);omega
       · intro c1 h1 c2 h2 h12 hh;rw [eS] at h1 h2
         by_cases q1 : c1=a
         · have q2 : c2≠a:=fun e => h12 (q1.trans e.symm)
           have:=hfx c2 (by simp [h2]);simp only [q1,q2,if_true,if_false];omega
         · by_cases q2 : c2=a
           · have:=hfx c1 (by simp [h1]);simp only [q1,q2,if_true,if_false];omega
           · simp only [q1,q2,if_false]
             refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
             obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hh
             have tr : ∀ {c i : Nat},c≠a → Lg N m T i → Uq N true (insert a U) c i → Uq N true (insert (a ^^^ m) U) c i:=by
               intro c i hca hi h
               refine ⟨h.1,fun y hy hne => ?_⟩
               simp at hy
               rcases hy with rfl | hy
               · have hn : zy N true (a ^^^ m) i=zy N true a i:=by simp [zy,hi.1,hi.2.1]
                 rw [hn];exact h.2 a (by simp) (Ne.symm hca)
               · exact h.2 y (by simp [hy]) hne
             exact ⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,tr q1 l1 u1,tr q2 l2 u2,tr q1 l3 u3,tr q2 l4 u4,p1,p2⟩
     · rw [Finset.card_insert_of_notMem ha]
       have mem : ∀ {c : Nat},c∈insert a U → (if c=a then a ^^^ m else c)∈insert (a ^^^ m) U:=by
         intro c hcS;split_ifs with h <;> simp at hcS ⊢;tauto
       refine ⟨x,fun c => f (if c=a then a ^^^ m else c),by omega,fun c hcS => hfx _ (mem hcS),?_⟩
       intro c1 h1 c2 h2 h12 hh;refine hc _ (mem h1) _ (mem h2) ?_ ?_
       · split_ifs with p q q
         · exact absurd (p.trans q.symm) h12
         · intro e;simp at h2;rw [← e] at h2;rcases h2 with h | h
           · exact q (by rw [← e,h])
           · exact hf h
         · intro e;simp at h1;rw [e] at h1;rcases h1 with h | h
           · exact p (by rw [e,h])
           · exact hf h
         · exact h12
       · obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hh
         have pp : ∀ {c i j : Nat},m.testBit i=true → m.testBit j=true → c.testBit i=c.testBit j →
             (if c=a then a ^^^ m else c).testBit i=(if c=a then a ^^^ m else c).testBit j:=by
           intro c i j m1 m2 p
           split_ifs with h
           · subst h;simp [m1,m2,p]
           · exact p
         exact ⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,vC l1 ha h1 u1,vC l2 ha h2 u2,vC l3 ha h1 u3,vC l4 ha h2 u4,
           pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
   · have hu : Bi d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl⟩
     have hfS : op d a b∉insert a (insert b U):=fun h => zI hu hl hm (zq _ _ (by simpa using h))
     have hf : op d a b∉U:=fun h => hfS (by simp [h])
     have hmin:=yj hu hl hm
     have he2 : e=true∨e=pos' t:=by
       rcases he with h | h
       · exact Or.inl h
       · subst h;cases e <;> simp [pos']
     obtain ⟨x,f,hx,hfx,hc⟩:=ih hl hmin.2 he
     rw [Finset.card_insert_of_notMem hf] at hx
     have mem : ∀ {c : Nat},c∈insert a (insert b U) → (if c=a∨c=b then op d a b else c)∈insert (op d a b) U:=fun h => vw h
     by_cases ha : a∈U
     · by_cases hb : b∈U
       · have eS : insert a (insert b U)=U:=by rw [Finset.insert_eq_of_mem hb,Finset.insert_eq_of_mem ha]
         refine ⟨x + 2,fun c => if c=a then x + 2 else if c=b then x + 1 else f c,by rw [eS];omega,?_,?_⟩
         · intro c hcS;rw [eS] at hcS;have:=hfx c (by simp [hcS]);dsimp only;split_ifs <;> omega
         · intro c1 h1 c2 h2 h12 hh;have k1:=h1;have k2:=h2;rw [eS] at h1 h2
           have f1:=hfx c1 (by simp [h1]);have f2:=hfx c2 (by simp [h2])
           by_cases q1 : c1=a
           · have q2 : c2≠a:=fun e => h12 (q1.trans e.symm);simp only [q1,q2,if_true,if_false];split_ifs <;> omega
           · by_cases q2 : c2=a
             · simp only [q1,q2,if_true,if_false];split_ifs <;> omega
             · by_cases q3 : c1=b
               · have q4 : c2≠b:=fun e => h12 (q3.trans e.symm);simp only [q1,q2,q3,q4,if_true,if_false];rw [if_neg (Ne.symm hab)];omega
               · by_cases q4 : c2=b
                 · simp only [q1,q2,q3,q4,if_true,if_false];rw [if_neg (Ne.symm hab)];omega
                 · simp only [q1,q2,q3,q4,if_false]
                   have:=mX hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                   simp only [q1,q2,q3,q4,or_self,if_false] at this
                   exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
       · have eS : insert a (insert b U)=insert b U:=Finset.insert_eq_of_mem (by simp [ha])
         refine ⟨x + 1,fun c => if c=a then x + 1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
         · rw [eS,Finset.card_insert_of_notMem hb];omega
         · intro c hcS;have:=hfx _ (mem hcS);dsimp only
           by_cases hca : c=a
           · simp [hca]
           · simp only [hca,if_false,false_or] at this ⊢;omega
         · intro c1 h1 c2 h2 h12 hh
           have f1:=hfx _ (mem h1);have f2:=hfx _ (mem h2)
           by_cases q1 : c1=a
           · have q2 : c2≠a:=fun e => h12 (q1.trans e.symm);simp only [q1,q2,if_true,if_false,false_or] at f2 ⊢;omega
           · by_cases q2 : c2=a
             · simp only [q1,q2,if_true,if_false,false_or] at f1 ⊢;omega
             · have:=mX hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
               simp only [q1,q2,if_false,false_or] at this f1 f2 ⊢
               refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
               have h1' : c1=b∨c1∈U:=by simp at h1;tauto
               have h2' : c2=b∨c2∈U:=by simp at h2;tauto
               split_ifs with p q q
               · exact absurd (p.trans q.symm) h12
               · intro e;exact hf (e ▸ h2'.resolve_left q)
               · intro e;exact hf (e ▸ h1'.resolve_left p)
               · exact h12
     · by_cases hb : b∈U
       · have eS : insert a (insert b U)=insert a U:=by rw [Finset.insert_eq_of_mem hb]
         refine ⟨x + 1,fun c => if c=b then x + 1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
         · rw [eS,Finset.card_insert_of_notMem ha];omega
         · intro c hcS;have:=hfx _ (mem hcS);dsimp only
           by_cases hca : c=b
           · simp [hca]
           · simp only [hca,if_false,or_false] at this ⊢;omega
         · intro c1 h1 c2 h2 h12 hh
           have f1:=hfx _ (mem h1);have f2:=hfx _ (mem h2)
           by_cases q1 : c1=b
           · have q2 : c2≠b:=fun e => h12 (q1.trans e.symm);simp only [q1,q2,if_true,if_false,or_false] at f2 ⊢;omega
           · by_cases q2 : c2=b
             · simp only [q1,q2,if_true,if_false,or_false] at f1 ⊢;omega
             · have:=mX hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
               simp only [q1,q2,if_false,or_false] at this f1 f2 ⊢
               refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
               have h1' : c1=a∨c1∈U:=by simp at h1;tauto
               have h2' : c2=a∨c2∈U:=by simp at h2;tauto
               split_ifs with p q q
               · exact absurd (p.trans q.symm) h12
               · intro e;exact hf (e ▸ h2'.resolve_left q)
               · intro e;exact hf (e ▸ h1'.resolve_left p)
               · exact h12
       · refine ⟨x,fun c => f (if c=a∨c=b then op d a b else c),?_,fun c hcS => hfx _ (mem hcS),?_⟩
         · rw [Finset.card_insert_of_notMem (by simp [hab,ha]),Finset.card_insert_of_notMem hb];omega
         · intro c1 h1 c2 h2 h12 hh
           by_cases hab' : (c1=a∨c1=b)∧(c2=a∨c2=b)
           · exfalso
             have : Ht N m T e (insert a (insert b U)) a b:=by
               rcases hab' with ⟨rfl | rfl,rfl | rfl⟩
               · exact absurd rfl h12
               · exact hh
               · exact rK hh
               · exact absurd rfl h12
             exact ro hab he2 hl ha hb this
           · exact hc _ (mem h1) _ (mem h2) (mO hf h1 h2 h12 hab')
               (mX hab he2 hl h1 h2 (fun _ => ha) (fun _ => hb) (fun _ => ha) (fun _ => hb) hh)
def za (NN : Nat) (w : Nat × Nat) : Nat:=w.1 ||| (w.2 <<< NN)
theorem zx (NN : Nat) (w : Nat × Nat) (h1 : w.1 < 2 ^ NN) (i : Nat) :
 (za NN w).testBit i=if i < NN then w.1.testBit i else w.2.testBit (i - NN):=by
 simp only [za,Nat.testBit_or,Nat.testBit_shiftLeft];by_cases hi : i < NN
 · simp [hi,show ¬ (NN ≤ i) by omega]
 · have hlt : w.1.testBit i=false :=
     Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega)))
   simp [hi,hlt,show NN ≤ i by omega]
theorem zt (NN : Nat) (w : Nat × Nat) (h1 : w.1 < 2 ^ NN) {i : Nat} (hi : i < NN) :
 (za NN w).testBit i=w.1.testBit i:=by
 rw [zx NN w h1 i,if_pos hi]
theorem zp (NN : Nat) (w : Nat × Nat) (h1 : w.1 < 2 ^ NN) (i : Nat) :
 (za NN w).testBit (NN + i)=w.2.testBit i:=by
 rw [zx NN w h1 (NN + i),if_neg (by omega),show NN + i - NN=i by omega]
theorem uA (NN : Nat) {a b : Nat × Nat} (ha : a.1 < 2 ^ NN) (hb : b.1 < 2 ^ NN)
 (h : za NN a=za NN b) : a=b:=by
 apply Prod.ext
 · apply Nat.eq_of_testBit_eq;intro i
   by_cases hi : i < NN
   · have:=congrArg (fun z => z.testBit i) h
     rwa [zt NN a ha hi,zt NN b hb hi] at this
   · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))),
         Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))]
 · apply Nat.eq_of_testBit_eq;intro i
   have:=congrArg (fun z => z.testBit (NN + i)) h
   rwa [zp NN a ha i,zp NN b hb i] at this
theorem zh {x AA NN : Nat} (hA : AA < 2 ^ NN) (h : x &&& AA=x) : x < 2 ^ NN:=by
 have : x &&& AA ≤ AA:=Nat.and_le_right
 omega
theorem zZ (NN : Nat) (a b : Nat × Nat) (ha : a.1 < 2 ^ NN) (hb : b.1 < 2 ^ NN) :
 za NN (a.1 &&& b.1,a.2 &&& b.2)=za NN a &&& za NN b:=by
 have hab : a.1 &&& b.1 < 2 ^ NN:=lt_of_le_of_lt Nat.and_le_left ha
 apply Nat.eq_of_testBit_eq;intro i
 simp only [zx NN (a.1 &&& b.1,a.2 &&& b.2) hab i,zx NN a ha i,zx NN b hb i,Nat.testBit_and];split_ifs <;> rfl
theorem uv (NN : Nat) (a b : Nat × Nat) : za NN (a.1 ||| b.1,a.2 ||| b.2)=za NN a ||| za NN b:=by
 apply Nat.eq_of_testBit_eq;intro i
 simp only [za,Nat.testBit_or,Nat.testBit_shiftLeft];by_cases hi : NN ≤ i
 · simp [hi];cases a.1.testBit i <;> cases b.1.testBit i <;> cases a.2.testBit (i - NN) <;> cases b.2.testBit (i - NN) <;> rfl
 · simp [hi]
theorem yT (NN : Nat) (a b : Nat × Nat) (ha : a.1 < 2 ^ NN) (hb : b.1 < 2 ^ NN) :
 za NN (a.1 ^^^ b.1,a.2 ^^^ b.2)=za NN a ^^^ za NN b:=by
 have hx : a.1 ^^^ b.1 < 2 ^ NN:=Nat.xor_lt_two_pow ha hb
 apply Nat.eq_of_testBit_eq;intro i
 simp only [zx NN (a.1 ^^^ b.1,a.2 ^^^ b.2) hx i,zx NN a ha i,zx NN b hb i,Nat.testBit_xor];split_ifs <;> rfl
theorem mD (NN AA : Nat) (hA : AA < 2 ^ NN) : AA &&& za NN (AA,AA)=AA:=by
 apply Nat.eq_of_testBit_eq;intro i
 rw [Nat.testBit_and,zx NN (AA,AA) hA i];by_cases hi : i < NN
 · simp [hi]
 · have h0 : AA.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) (by omega)))
   simp [hi,h0]
theorem vF (NN AA : Nat) (hA : AA < 2 ^ NN) (hA0 : AA≠0) : AA≠za NN (AA,AA):=by
 intro heq
 obtain ⟨i,hi⟩:=Nat.exists_testBit_of_ne_zero hA0
 have:=congrArg (fun z => z.testBit (NN + i)) heq
 rw [zp NN (AA,AA) hA i,hi] at this
 have hlt : AA.testBit (NN + i)=false :=
   Nat.testBit_lt_two_pow (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) (by omega)))
 rw [hlt] at this;exact Bool.noConfusion this
theorem mi (NN : Nat) : za NN (0,0)=0:=by simp [za]
theorem yU (NN AA : Nat) : za NN (AA,0)=AA:=by simp [za]
def zB : List Nat → Bool
 | [] => true
 | [_] => true
 | a :: b :: t => decide (a < b) && zB (b :: t)
theorem yz : ∀ {a : Nat} {l : List Nat},zB (a :: l)=true → ∀ x∈l,a < x
 | _,[],_,_,hx => by simp at hx
 | a,b :: t,h,x,hx => by
   simp only [zB,Bool.and_eq_true,decide_eq_true_eq] at h;simp only [List.mem_cons] at hx
   rcases hx with rfl | hx
   · exact h.1
   · exact Nat.lt_trans h.1 (yz h.2 x hx)
theorem ya : ∀ {l : List Nat},zB l=true → l.Nodup
 | [],_ => List.nodup_nil
 | [_],_ => List.nodup_singleton _
 | a :: b :: t,h => by
   have hlt:=yz h
   simp only [zB,Bool.and_eq_true,decide_eq_true_eq] at h
   exact List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl a (hlt a hm),ya h.2⟩
def yp (bps : List (Nat × Nat × Nat)) (w : Nat) : Nat × Nat :=
 bps.foldl (fun acc t =>
 (bif w.testBit t.2.1 then acc.1 ||| (1 <<< t.1) else acc.1,
 bif w.testBit t.2.2 then acc.2 ||| (1 <<< t.1) else acc.2)) (0,0)
def yq (NN : Nat) (bps : List (Nat × Nat × Nat)) (w : Nat) : Nat:=za NN (yp bps w)
def zD (dom T NN AA : Nat) (bps : List (Nat × Nat × Nat)) : Bool :=
 bps.all (fun t => decide (t.1 < NN) && AA.testBit t.1 && dom.testBit t.2.1 && dom.testBit t.2.2 && T.testBit t.2.1 && !T.testBit t.2.2) &&
 Nat.beq (bps.foldl (fun acc t => acc ||| (1 <<< t.1)) 0) AA
theorem ul (bps : List (Nat × Nat × Nat)) (w : Nat) (a0 : Nat × Nat) (i : Nat) :
   ((bps.foldl (fun acc t =>
     (bif w.testBit t.2.1 then acc.1 ||| (1 <<< t.1) else acc.1,
      bif w.testBit t.2.2 then acc.2 ||| (1 <<< t.1) else acc.2)) a0).1.testBit i =
     (a0.1.testBit i || bps.any (fun t => decide (t.1=i) && w.testBit t.2.1))) ∧
   ((bps.foldl (fun acc t =>
     (bif w.testBit t.2.1 then acc.1 ||| (1 <<< t.1) else acc.1,
      bif w.testBit t.2.2 then acc.2 ||| (1 <<< t.1) else acc.2)) a0).2.testBit i =
     (a0.2.testBit i || bps.any (fun t => decide (t.1=i) && w.testBit t.2.2))):=by
 induction bps generalizing a0 with
 | nil => simp
 | cons t ts ih =>
   simp only [List.foldl_cons,List.any_cons]
   obtain ⟨h1,h2⟩:=ih (bif w.testBit t.2.1 then a0.1 ||| (1 <<< t.1) else a0.1,
                         bif w.testBit t.2.2 then a0.2 ||| (1 <<< t.1) else a0.2)
   constructor
   · rw [h1];cases hb : w.testBit t.2.1
     · simp [Bool.or_assoc]
     · simp only [Bool.cond_true,Bool.and_true,Nat.testBit_or,Nat.testBit_shiftLeft]
       by_cases hti : t.1=i
       · subst hti;simp [Bool.or_assoc]
       · simp only [hti,decide_false,Bool.false_or]
         by_cases hle : t.1 ≤ i
         · have h1 : (1 : Nat).testBit (i - t.1)=false :=
             Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ i - t.1)))
           simp [hle,h1]
         · simp [hle]
   · rw [h2];cases hb : w.testBit t.2.2
     · simp [Bool.or_assoc]
     · simp only [Bool.cond_true,Bool.and_true,Nat.testBit_or,Nat.testBit_shiftLeft]
       by_cases hti : t.1=i
       · subst hti;simp [Bool.or_assoc]
       · simp only [hti,decide_false,Bool.false_or]
         by_cases hle : t.1 ≤ i
         · have h1 : (1 : Nat).testBit (i - t.1)=false :=
             Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ i - t.1)))
           simp [hle,h1]
         · simp [hle]
theorem ms (bps : List (Nat × Nat × Nat)) (a0 i : Nat) :
   (bps.foldl (fun acc t => acc ||| (1 <<< t.1)) a0).testBit i =
     (a0.testBit i || bps.any (fun t => decide (t.1=i))):=by
 induction bps generalizing a0 with
 | nil => simp
 | cons t ts ih =>
   simp only [List.foldl_cons,List.any_cons];rw [ih];simp only [Nat.testBit_or,Nat.testBit_shiftLeft];by_cases hti : t.1=i
   · subst hti;simp
   · simp only [hti,decide_false,Bool.false_or]
     by_cases hle : t.1 ≤ i
     · have h1 : (1 : Nat).testBit (i - t.1)=false :=
         Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ i - t.1)))
       simp [hle,h1]
     · simp [hle]
theorem zj (bps : List (Nat × Nat × Nat)) (w i : Nat) :
 (yp bps w).1.testBit i=bps.any (fun t => decide (t.1=i) && w.testBit t.2.1) ∧
 (yp bps w).2.testBit i=bps.any (fun t => decide (t.1=i) && w.testBit t.2.2):=by
 have:=ul bps w (0,0) i
 simpa [yp] using this
theorem zR {dom T NN AA : Nat} {bps : List (Nat × Nat × Nat)} (h : zD dom T NN AA bps=true) :
 ∀ t∈bps,t.1 < NN∧AA.testBit t.1=true∧dom.testBit t.2.1=true∧dom.testBit t.2.2=true∧T.testBit t.2.1=true∧T.testBit t.2.2=false:=by
 simp only [zD,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h;intro t ht
 have ht':=h.1 t ht
 exact ⟨ht'.1.1.1.1.1,ht'.1.1.1.1.2,ht'.1.1.1.2,ht'.1.1.2,ht'.1.2,ht'.2⟩
theorem zJ {dom T NN AA : Nat} {bps : List (Nat × Nat × Nat)} (h : zD dom T NN AA bps=true) (i : Nat) :
 AA.testBit i=bps.any (fun t => decide (t.1=i)):=by
 simp only [zD,Bool.and_eq_true] at h
 have heq:=Nat.eq_of_beq_eq_true h.2
 rw [← heq,ms];simp
theorem vx {NN AA : Nat} {bps : List (Nat × Nat × Nat)}
 (hb : ∀ t∈bps,t.1 < NN∧AA.testBit t.1=true∧True) (w : Nat) :
 (yp bps w).1 &&& AA=(yp bps w).1∧(yp bps w).2 &&& AA=(yp bps w).2:=by
 constructor <;> (apply Nat.eq_of_testBit_eq;intro i;rw [Nat.testBit_and])
 · rw [(zj bps w i).1]
   cases h : bps.any (fun t => decide (t.1=i) && w.testBit t.2.1)
   · simp
   · simp only [Bool.true_and]
     obtain ⟨t,ht,hti⟩:=List.any_eq_true.mp h
     simp only [Bool.and_eq_true,decide_eq_true_eq] at hti;rw [← hti.1];exact (hb t ht).2.1
 · rw [(zj bps w i).2]
   cases h : bps.any (fun t => decide (t.1=i) && w.testBit t.2.2)
   · simp
   · simp only [Bool.true_and]
     obtain ⟨t,ht,hti⟩:=List.any_eq_true.mp h
     simp only [Bool.and_eq_true,decide_eq_true_eq] at hti;rw [← hti.1];exact (hb t ht).2.1
theorem rp (dom T NN AA : Nat) (bps : List (Nat × Nat × Nat)) (hA : AA < 2 ^ NN)
 (hb : ∀ t∈bps,t.1 < NN∧AA.testBit t.1=true∧dom.testBit t.2.1=true∧dom.testBit t.2.2=true∧T.testBit t.2.1=true∧T.testBit t.2.2=false) (w : Nat) :
 yq NN bps w &&& za NN (AA,AA)=yq NN bps w:=by
 have hsub:=vx (NN:=NN) (AA:=AA) (fun t ht => ⟨(hb t ht).1,(hb t ht).2.1,trivial⟩) w
 have hw1 : (yp bps w).1 < 2 ^ NN:=zh hA hsub.1
 rw [yq,← zZ NN (yp bps w) (AA,AA) hw1 hA,hsub.1,hsub.2]
theorem rc (NN : Nat) (bps : List (Nat × Nat × Nat)) : yq NN bps 0=0:=by
 rw [yq]
 have hz : yp bps 0=(0,0):=by
   apply Prod.ext <;> (apply Nat.eq_of_testBit_eq;intro i)
   · rw [(zj bps 0 i).1];simp
   · rw [(zj bps 0 i).2];simp
 rw [hz,mi]
theorem rq {dom T NN AA : Nat} {bps : List (Nat × Nat × Nat)} (hv : zD dom T NN AA bps=true) :
 yq NN bps dom=za NN (AA,AA):=by
 simp only [yq];congr 1
 have hb:=zR hv
 apply Prod.ext <;> (apply Nat.eq_of_testBit_eq;intro i)
 · rw [(zj bps dom i).1,zJ hv i]
   cases h : bps.any (fun t => decide (t.1=i))
   · simp only [List.any_eq_false] at h ⊢;intro t ht;simp [h t ht]
   · obtain ⟨t,ht,hti⟩:=List.any_eq_true.mp h
     exact List.any_eq_true.mpr ⟨t,ht,by simp [hti,(hb t ht).2.2.1]⟩
 · rw [(zj bps dom i).2,zJ hv i]
   cases h : bps.any (fun t => decide (t.1=i))
   · simp only [List.any_eq_false] at h ⊢;intro t ht;simp [h t ht]
   · obtain ⟨t,ht,hti⟩:=List.any_eq_true.mp h
     exact List.any_eq_true.mpr ⟨t,ht,by simp [hti,(hb t ht).2.2.2.1]⟩
theorem kf {dom T NN AA : Nat} {bps : List (Nat × Nat × Nat)} (hv : zD dom T NN AA bps=true) :
 yq NN bps T=AA:=by
 rw [← yU NN AA];simp only [yq];congr 1
 have hb:=zR hv
 apply Prod.ext <;> (apply Nat.eq_of_testBit_eq;intro i)
 · rw [(zj bps T i).1,zJ hv i]
   cases h : bps.any (fun t => decide (t.1=i))
   · simp only [List.any_eq_false] at h ⊢;intro t ht;simp [h t ht]
   · obtain ⟨t,ht,hti⟩:=List.any_eq_true.mp h
     exact List.any_eq_true.mpr ⟨t,ht,by simp [hti,(hb t ht).2.2.2.2.1]⟩
 · rw [(zj bps T i).2];simp only [Nat.zero_testBit,List.any_eq_false];intro t ht;simp [(hb t ht).2.2.2.2.2]
theorem vl {bps : List (Nat × Nat × Nat)} (hnd : (bps.map Prod.fst).Nodup)
 {t1 t2 : Nat × Nat × Nat} (h1 : t1∈bps) (h2 : t2∈bps) (he : t1.1=t2.1) : t1=t2 :=
 List.inj_on_of_nodup_map hnd h1 h2 he
theorem yV {bps : List (Nat × Nat × Nat)} (hnd : (bps.map Prod.fst).Nodup) (i : Nat)
 (f g : Nat × Nat × Nat → Bool) :
 bps.any (fun t => decide (t.1=i) && (f t && g t)) =
 (bps.any (fun t => decide (t.1=i) && f t) && bps.any (fun t => decide (t.1=i) && g t)):=by
 cases h : bps.any (fun t => decide (t.1=i) && (f t && g t))
 · symm;rw [Bool.and_eq_false_iff]
   by_contra hc;push Not at hc
   simp only [ne_eq,Bool.not_eq_false] at hc
   obtain ⟨t1,ht1,e1⟩:=List.any_eq_true.mp hc.1
   obtain ⟨t2,ht2,e2⟩:=List.any_eq_true.mp hc.2
   simp only [Bool.and_eq_true,decide_eq_true_eq] at e1 e2
   have heq:=vl hnd ht1 ht2 (e1.1.trans e2.1.symm)
   subst heq
   have : bps.any (fun t => decide (t.1=i) && (f t && g t))=true :=
     List.any_eq_true.mpr ⟨t1,ht1,by simp [e1.1,e1.2,e2.2]⟩
   rw [this] at h;exact Bool.noConfusion h
 · obtain ⟨t,ht,e⟩:=List.any_eq_true.mp h
   simp only [Bool.and_eq_true,decide_eq_true_eq] at e;symm;rw [Bool.and_eq_true]
   exact ⟨List.any_eq_true.mpr ⟨t,ht,by simp [e.1,e.2.1]⟩,List.any_eq_true.mpr ⟨t,ht,by simp [e.1,e.2.2]⟩⟩
theorem rr (bps : List (Nat × Nat × Nat)) (i : Nat) (f g : Nat × Nat × Nat → Bool) :
   bps.any (fun t => decide (t.1=i) && (f t || g t)) =
     (bps.any (fun t => decide (t.1=i) && f t) || bps.any (fun t => decide (t.1=i) && g t)):=by
 induction bps with
 | nil => simp
 | cons t ts ih =>
   simp only [List.any_cons,ih]
   cases decide (t.1=i) <;> cases f t <;> cases g t <;> cases ts.any (fun t => decide (t.1=i) && f t) <;> cases ts.any (fun t => decide (t.1=i) && g t) <;> rfl
theorem yW {bps : List (Nat × Nat × Nat)} (hnd : (bps.map Prod.fst).Nodup) (i : Nat)
 (f : Nat × Nat × Nat → Bool) :
 bps.any (fun t => decide (t.1=i) && !(f t)) =
 xor (bps.any (fun t => decide (t.1=i) && f t)) (bps.any (fun t => decide (t.1=i))):=by
 cases ha : bps.any (fun t => decide (t.1=i))
 · have h1 : bps.any (fun t => decide (t.1=i) && !(f t))=false:=by
     simp only [List.any_eq_false] at ha ⊢;intro t ht;simp [ha t ht]
   have h2 : bps.any (fun t => decide (t.1=i) && f t)=false:=by
     simp only [List.any_eq_false] at ha ⊢;intro t ht;simp [ha t ht]
   rw [h1,h2];rfl
 · obtain ⟨t0,ht0,hti0⟩:=List.any_eq_true.mp ha
   simp only [decide_eq_true_eq] at hti0
   have hval : ∀ g : Nat × Nat × Nat → Bool,bps.any (fun t => decide (t.1=i) && g t)=g t0:=by
     intro g
     cases hg : g t0
     · simp only [List.any_eq_false];intro t ht
       by_cases e : t.1=i
       · have:=vl hnd ht ht0 (e.trans hti0.symm);subst this;simp [hg]
       · simp [e]
     · exact List.any_eq_true.mpr ⟨t0,ht0,by simp [hti0,hg]⟩
   rw [hval (fun t => !(f t)),hval f]
   cases f t0 <;> rfl
theorem rL {dom T NN AA : Nat} {bps : List (Nat × Nat × Nat)} (hA : AA < 2 ^ NN)
 (hv : zD dom T NN AA bps=true) (hnd : (bps.map Prod.fst).Nodup)
 (d : Bool) (a b : Nat) : yq NN bps (op d a b)=op d (yq NN bps a) (yq NN bps b):=by
 have hb:=zR hv
 have ha1 : (yp bps a).1 < 2 ^ NN:=zh hA (vx (NN:=NN) (AA:=AA) (fun t ht => ⟨(hb t ht).1,(hb t ht).2.1,trivial⟩) a).1
 have hb1 : (yp bps b).1 < 2 ^ NN:=zh hA (vx (NN:=NN) (AA:=AA) (fun t ht => ⟨(hb t ht).1,(hb t ht).2.1,trivial⟩) b).1
 cases d
 · simp only [op,Bool.cond_false,yq,← zZ NN (yp bps a) (yp bps b) ha1 hb1]
   congr 1;apply Prod.ext <;> (apply Nat.eq_of_testBit_eq;intro i)
   · rw [(zj bps (a &&& b) i).1,Nat.testBit_and,(zj bps a i).1,(zj bps b i).1]
     simpa only [Nat.testBit_and] using yV hnd i (fun t => a.testBit t.2.1) (fun t => b.testBit t.2.1)
   · rw [(zj bps (a &&& b) i).2,Nat.testBit_and,(zj bps a i).2,(zj bps b i).2]
     simpa only [Nat.testBit_and] using yV hnd i (fun t => a.testBit t.2.2) (fun t => b.testBit t.2.2)
 · simp only [op,Bool.cond_true,yq,← uv]
   congr 1;apply Prod.ext <;> (apply Nat.eq_of_testBit_eq;intro i)
   · rw [(zj bps (a ||| b) i).1,Nat.testBit_or,(zj bps a i).1,(zj bps b i).1]
     simpa only [Nat.testBit_or] using rr bps i (fun t => a.testBit t.2.1) (fun t => b.testBit t.2.1)
   · rw [(zj bps (a ||| b) i).2,Nat.testBit_or,(zj bps a i).2,(zj bps b i).2]
     simpa only [Nat.testBit_or] using rr bps i (fun t => a.testBit t.2.2) (fun t => b.testBit t.2.2)
theorem rt {dom T NN AA : Nat} {bps : List (Nat × Nat × Nat)} (hA : AA < 2 ^ NN)
 (hv : zD dom T NN AA bps=true) (hnd : (bps.map Prod.fst).Nodup) (a : Nat) :
 yq NN bps (a ^^^ dom)=yq NN bps a ^^^ za NN (AA,AA):=by
 have hb:=zR hv
 have hsub:=vx (NN:=NN) (AA:=AA) (fun t ht => ⟨(hb t ht).1,(hb t ht).2.1,trivial⟩) a
 have ha1 : (yp bps a).1 < 2 ^ NN:=zh hA hsub.1
 simp only [yq,← yT NN (yp bps a) (AA,AA) ha1 hA];congr 1;apply Prod.ext <;> (apply Nat.eq_of_testBit_eq;intro i)
 · rw [(zj bps (a ^^^ dom) i).1,Nat.testBit_xor,(zj bps a i).1,zJ hv i]
   have hcongr : bps.any (fun t => decide (t.1=i) && (a ^^^ dom).testBit t.2.1) =
       bps.any (fun t => decide (t.1=i) && !(a.testBit t.2.1)):=by
     apply Bool.eq_iff_iff.mpr
     simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
     constructor <;> (rintro ⟨t,ht,h1,h2⟩;refine ⟨t,ht,h1,?_⟩;rw [Nat.testBit_xor,(hb t ht).2.2.1] at *;cases h : a.testBit t.2.1 <;> simp [h] at h2 ⊢)
   rw [hcongr];exact yW hnd i (fun t => a.testBit t.2.1)
 · rw [(zj bps (a ^^^ dom) i).2,Nat.testBit_xor,(zj bps a i).2,zJ hv i]
   have hcongr : bps.any (fun t => decide (t.1=i) && (a ^^^ dom).testBit t.2.2) =
       bps.any (fun t => decide (t.1=i) && !(a.testBit t.2.2)):=by
     apply Bool.eq_iff_iff.mpr
     simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
     constructor <;> (rintro ⟨t,ht,h1,h2⟩;refine ⟨t,ht,h1,?_⟩;rw [Nat.testBit_xor,(hb t ht).2.2.2.1] at *;cases h : a.testBit t.2.2 <;> simp [h] at h2 ⊢)
   rw [hcongr];exact yW hnd i (fun t => a.testBit t.2.2)
theorem ud (dom T NN AA : Nat) (bps : List (Nat × Nat × Nat)) (hA : AA < 2 ^ NN)
   (hv : zD dom T NN AA bps=true) (hnd : (bps.map Prod.fst).Nodup) :
   ∀ {q n : Nat} {S : Set Nat},yh dom T q n S →
     yh (za NN (AA,AA)) AA q n (yq NN bps '' S):=by
 intro q;induction q with
 | zero =>
   intro n S h;exact ⟨T,h,kf hv⟩
 | succ q ih =>
   intro n S h
   rcases h with h1 | ⟨n',rfl,a,ha,h2⟩ | ⟨d,a,ha,b,hb,h3⟩
   · exact Or.inl (ih h1)
   · refine Or.inr (Or.inl ⟨n',rfl,yq NN bps a,⟨a,ha,rfl⟩,zf (ih h2) le_rfl le_rfl ?_⟩)
     rintro y ⟨x,hx,rfl⟩
     rcases hx with rfl | hx
     · exact Or.inl (rt hA hv hnd a)
     · exact Or.inr ⟨x,hx,rfl⟩
   · refine Or.inr (Or.inr ⟨d,yq NN bps a,⟨a,ha,rfl⟩,yq NN bps b,⟨b,hb,rfl⟩,zf (ih h3) le_rfl le_rfl ?_⟩)
     rintro y ⟨x,hx,rfl⟩
     rcases hx with rfl | hx
     · exact Or.inl (rL hA hv hnd d a b)
     · exact Or.inr ⟨x,hx,rfl⟩
theorem mt (dom T NN AA : Nat) (bps : List (Nat × Nat × Nat)) (hA : AA < 2 ^ NN)
 (hv : zD dom T NN AA bps=true) (hnd : (bps.map Prod.fst).Nodup) (avail : List Nat) {q n : Nat}
 (h : yh dom T q n (C dom (avail.toFinset : Set Nat))) :
 yh (za NN (AA,AA)) AA q n (C (za NN (AA,AA)) ((avail.map (yq NN bps)).toFinset : Set Nat)):=by
 refine zf (ud dom T NN AA bps hA hv hnd h) le_rfl le_rfl ?_
 rintro y ⟨x,hx,rfl⟩
 rcases hx with hx | (hx | hx)
 · exact Or.inl (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,List.mem_toFinset.mp hx,rfl⟩))
 · rw [hx,rc];exact Or.inr (Or.inl rfl)
 · rw [hx,rq hv];exact Or.inr (Or.inr rfl)
def vj (dmap : List (Nat × Nat)) (y : Nat) : Nat :=
 dmap.foldl (fun acc t => bif y.testBit t.2 then acc ||| (1 <<< t.1) else acc) 0
def yb (dom T NN AAr : Nat) (dmap : List (Nat × Nat)) : Bool :=
 dmap.all (fun t => (za NN (AAr,AAr)).testBit t.2 && (AAr.testBit t.2 == T.testBit t.1)) &&
 Nat.beq (dmap.foldl (fun acc t => acc ||| (1 <<< t.1)) 0) dom
theorem uB (dmap : List (Nat × Nat)) (y a0 i : Nat) :
   (dmap.foldl (fun acc t => bif y.testBit t.2 then acc ||| (1 <<< t.1) else acc) a0).testBit i =
     (a0.testBit i || dmap.any (fun t => decide (t.1=i) && y.testBit t.2)):=by
 induction dmap generalizing a0 with
 | nil => simp
 | cons t ts ih =>
   simp only [List.foldl_cons,List.any_cons];rw [ih]
   cases hb : y.testBit t.2
   · simp [Bool.or_assoc]
   · simp only [Bool.cond_true,Bool.and_true,Nat.testBit_or,Nat.testBit_shiftLeft]
     by_cases hti : t.1=i
     · subst hti;simp [Bool.or_assoc]
     · simp only [hti,decide_false,Bool.false_or]
       by_cases hle : t.1 ≤ i
       · have h1 : (1 : Nat).testBit (i - t.1)=false :=
           Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ i - t.1)))
         simp [hle,h1]
       · simp [hle]
theorem yA (dmap : List (Nat × Nat)) (y i : Nat) :
 (vj dmap y).testBit i=dmap.any (fun t => decide (t.1=i) && y.testBit t.2):=by
 have:=uB dmap y 0 i
 simpa [vj] using this
theorem uU (dmap : List (Nat × Nat)) (a0 i : Nat) :
   (dmap.foldl (fun acc t => acc ||| (1 <<< t.1)) a0).testBit i =
     (a0.testBit i || dmap.any (fun t => decide (t.1=i))):=by
 induction dmap generalizing a0 with
 | nil => simp
 | cons t ts ih =>
   simp only [List.foldl_cons,List.any_cons];rw [ih];simp only [Nat.testBit_or,Nat.testBit_shiftLeft];by_cases hti : t.1=i
   · subst hti;simp
   · simp only [hti,decide_false,Bool.false_or]
     by_cases hle : t.1 ≤ i
     · have h1 : (1 : Nat).testBit (i - t.1)=false :=
         Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ i - t.1)))
       simp [hle,h1]
     · simp [hle]
theorem vN {l : List (Nat × Nat)} (hnd : (l.map Prod.fst).Nodup) (i : Nat)
 (f g : Nat × Nat → Bool) :
 l.any (fun t => decide (t.1=i) && (f t && g t)) =
 (l.any (fun t => decide (t.1=i) && f t) && l.any (fun t => decide (t.1=i) && g t)):=by
 apply Bool.eq_iff_iff.mpr
 simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq];constructor
 · rintro ⟨t,ht,h1,h2,h3⟩;exact ⟨⟨t,ht,h1,h2⟩,⟨t,ht,h1,h3⟩⟩
 · rintro ⟨⟨t1,ht1,h11,h12⟩,⟨t2,ht2,h21,h22⟩⟩
   have heq : t1=t2:=List.inj_on_of_nodup_map hnd ht1 ht2 (h11.trans h21.symm)
   subst heq;exact ⟨t1,ht1,h11,h12,h22⟩
theorem rM (l : List (Nat × Nat)) (i : Nat) (f g : Nat × Nat → Bool) :
 l.any (fun t => decide (t.1=i) && (f t || g t)) =
 (l.any (fun t => decide (t.1=i) && f t) || l.any (fun t => decide (t.1=i) && g t)):=by
 apply Bool.eq_iff_iff.mpr
 simp only [List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq];constructor
 · rintro ⟨t,ht,h1,h2 | h2⟩
   · exact Or.inl ⟨t,ht,h1,h2⟩
   · exact Or.inr ⟨t,ht,h1,h2⟩
 · rintro (⟨t,ht,h1,h2⟩ | ⟨t,ht,h1,h2⟩)
   · exact ⟨t,ht,h1,Or.inl h2⟩
   · exact ⟨t,ht,h1,Or.inr h2⟩
theorem vO {l : List (Nat × Nat)} (hnd : (l.map Prod.fst).Nodup) (i : Nat)
 (f : Nat × Nat → Bool) :
 l.any (fun t => decide (t.1=i) && !(f t)) =
 (l.any (fun t => decide (t.1=i) && f t) ^^ l.any (fun t => decide (t.1=i))):=by
 by_cases hex : ∃ t∈l,t.1=i
 · obtain ⟨t0,ht0,hti0⟩:=hex
   have huniq : ∀ t∈l,t.1=i → t=t0:=fun t ht hti => List.inj_on_of_nodup_map hnd ht ht0 (hti.trans hti0.symm)
   have hall : l.any (fun t => decide (t.1=i))=true:=List.any_eq_true.mpr ⟨t0,ht0,by simp [hti0]⟩
   rw [hall]
   have hval : ∀ g : Nat × Nat → Bool,l.any (fun t => decide (t.1=i) && g t)=g t0:=by
     intro g;cases hg : g t0
     · rw [Bool.eq_false_iff];intro h
       obtain ⟨t,ht,h1⟩:=List.any_eq_true.mp h
       simp only [Bool.and_eq_true,decide_eq_true_eq] at h1
       have e:=huniq t ht h1.1;subst e;rw [hg] at h1;exact Bool.noConfusion h1.2
     · exact List.any_eq_true.mpr ⟨t0,ht0,by simp [hti0,hg]⟩
   rw [hval (fun t => !(f t)),hval f]
   cases f t0 <;> rfl
 · push Not at hex
   have h0 : ∀ g : Nat × Nat → Bool,l.any (fun t => decide (t.1=i) && g t)=false:=by
     intro g;rw [Bool.eq_false_iff];intro h
     obtain ⟨t,ht,h1⟩:=List.any_eq_true.mp h
     simp only [Bool.and_eq_true,decide_eq_true_eq] at h1;exact hex t ht h1.1
   have h1 : l.any (fun t => decide (t.1=i))=false:=by
     rw [Bool.eq_false_iff];intro h
     obtain ⟨t,ht,h2⟩:=List.any_eq_true.mp h
     exact hex t ht (of_decide_eq_true h2)
   rw [h0,h0,h1];rfl
theorem yP {dom T NN AAr : Nat} {dmap : List (Nat × Nat)} (hv : yb dom T NN AAr dmap=true) :
 (∀ t∈dmap,(za NN (AAr,AAr)).testBit t.2=true∧AAr.testBit t.2=T.testBit t.1) ∧
 (∀ i,dom.testBit i=dmap.any (fun t => decide (t.1=i))):=by
 simp only [yb,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at hv
 refine ⟨hv.1,fun i => ?_⟩
 have heq:=Nat.eq_of_beq_eq_true hv.2
 rw [← heq,uU];simp
theorem re (dmap : List (Nat × Nat)) : vj dmap 0=0:=by
 apply Nat.eq_of_testBit_eq;intro i;rw [yA];simp
theorem ru {dom T NN AAr : Nat} {dmap : List (Nat × Nat)} (hv : yb dom T NN AAr dmap=true) :
 vj dmap (za NN (AAr,AAr))=dom:=by
 obtain ⟨hb,hcov⟩:=yP hv
 apply Nat.eq_of_testBit_eq;intro i
 rw [yA,hcov i];apply Bool.eq_iff_iff.mpr;simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq];constructor
 · rintro ⟨t,ht,h1,_⟩;exact ⟨t,ht,h1⟩
 · rintro ⟨t,ht,h1⟩;exact ⟨t,ht,h1,(hb t ht).1⟩
theorem kg {dom T NN AAr : Nat} {dmap : List (Nat × Nat)} (hv : yb dom T NN AAr dmap=true)
 (hTd : T &&& dom=T) : vj dmap AAr=T:=by
 obtain ⟨hb,hcov⟩:=yP hv
 apply Nat.eq_of_testBit_eq;intro i
 rw [yA]
 cases hTi : T.testBit i
 · rw [Bool.eq_false_iff];intro h
   obtain ⟨t,ht,h1⟩:=List.any_eq_true.mp h
   simp only [Bool.and_eq_true,decide_eq_true_eq] at h1
   have:=(hb t ht).2;rw [h1.1,hTi] at this;rw [this] at h1;exact Bool.noConfusion h1.2
 · have hdi : dom.testBit i=true:=by
     have:=congrArg (fun z => z.testBit i) hTd
     simp only [Nat.testBit_and,hTi,Bool.true_and] at this;exact this
   rw [hcov i] at hdi
   obtain ⟨t,ht,hti⟩:=List.any_eq_true.mp hdi
   have hti' : t.1=i:=of_decide_eq_true hti
   refine List.any_eq_true.mpr ⟨t,ht,?_⟩
   simp only [Bool.and_eq_true,decide_eq_true_eq]
   exact ⟨hti',by rw [(hb t ht).2,hti',hTi]⟩
theorem rN {dmap : List (Nat × Nat)} (hnd : (dmap.map Prod.fst).Nodup) (d : Bool) (a b : Nat) :
 vj dmap (op d a b)=op d (vj dmap a) (vj dmap b):=by
 apply Nat.eq_of_testBit_eq;intro i
 cases d
 · simp only [op,Bool.cond_false,yA,Nat.testBit_and]
   exact vN hnd i (fun t => a.testBit t.2) (fun t => b.testBit t.2)
 · simp only [op,Bool.cond_true,yA,Nat.testBit_or]
   exact rM dmap i (fun t => a.testBit t.2) (fun t => b.testBit t.2)
theorem rv {dom T NN AAr : Nat} {dmap : List (Nat × Nat)} (hv : yb dom T NN AAr dmap=true)
 (hnd : (dmap.map Prod.fst).Nodup) (a : Nat) :
 vj dmap (a ^^^ za NN (AAr,AAr))=vj dmap a ^^^ dom:=by
 obtain ⟨hb,hcov⟩:=yP hv
 apply Nat.eq_of_testBit_eq;intro i
 rw [yA,Nat.testBit_xor,yA,hcov i]
 have hcongr : dmap.any (fun t => decide (t.1=i) && (a ^^^ za NN (AAr,AAr)).testBit t.2) =
     dmap.any (fun t => decide (t.1=i) && !(a.testBit t.2)):=by
   apply Bool.eq_iff_iff.mpr
   simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
   constructor <;> (rintro ⟨t,ht,h1,h2⟩;refine ⟨t,ht,h1,?_⟩;rw [Nat.testBit_xor,(hb t ht).1] at *;cases h : a.testBit t.2 <;> simp [h] at h2 ⊢)
 rw [hcongr];exact vO hnd i (fun t => a.testBit t.2)
theorem ue {dom T NN AAr : Nat} {dmap : List (Nat × Nat)} (hv : yb dom T NN AAr dmap=true)
   (hnd : (dmap.map Prod.fst).Nodup) (hTd : T &&& dom=T) :
   ∀ {q n : Nat} {S : Set Nat},yh (za NN (AAr,AAr)) AAr q n S →
     yh dom T q n (vj dmap '' S):=by
 intro q;induction q with
 | zero =>
   intro n S h;exact ⟨AAr,h,kg hv hTd⟩
 | succ q ih =>
   intro n S h
   rcases h with h1 | ⟨n',rfl,a,ha,h2⟩ | ⟨d,a,ha,b,hb,h3⟩
   · exact Or.inl (ih h1)
   · refine Or.inr (Or.inl ⟨n',rfl,vj dmap a,⟨a,ha,rfl⟩,zf (ih h2) le_rfl le_rfl ?_⟩)
     rintro y ⟨x,hx,rfl⟩
     rcases hx with rfl | hx
     · exact Or.inl (rv hv hnd a)
     · exact Or.inr ⟨x,hx,rfl⟩
   · refine Or.inr (Or.inr ⟨d,vj dmap a,⟨a,ha,rfl⟩,vj dmap b,⟨b,hb,rfl⟩,zf (ih h3) le_rfl le_rfl ?_⟩)
     rintro y ⟨x,hx,rfl⟩
     rcases hx with rfl | hx
     · exact Or.inl (rN hnd d a b)
     · exact Or.inr ⟨x,hx,rfl⟩
def pk (n : Nat) (f : Nat → Nat) : Nat := ∑ j∈Finset.range n,f j * 2 ^ (5 * j)
theorem vP (n : Nat) (f : Nat → Nat) : pk (n + 1) f=2 ^ (5 * n) * f n + pk n f:=by
 rw [pk,Finset.sum_range_succ,← pk];ring
theorem rx {n : Nat} {f : Nat → Nat} (h : ∀ j < n,f j < 32) : pk n f < 2 ^ (5 * n):=by
 induction n with
 | zero => simp [pk]
 | succ n ih =>
   have:=ih (fun j hj => h j (by omega))
   have h2:=h n (by omega)
   rw [vP,show 5 * (n + 1)=5 * n + 5 by ring,pow_add]
   have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31:=Nat.mul_le_mul_left _ (by omega)
   omega
theorem ry (n : Nat) (f g : Nat → Nat) : pk n f + pk n g=pk n (fun j => f j + g j):=by
 simp [pk,← Finset.sum_add_distrib,add_mul]
theorem zK {n : Nat} {f g : Nat → Nat} (h : ∀ j < n,f j=g j) : pk n f=pk n g :=
 Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
theorem ve {n : Nat} {f g : Nat → Nat} (h : ∀ j < n,g j ≤ f j) : pk n f - pk n g=pk n (fun j => f j - g j):=by
 have : pk n (fun j => f j - g j) + pk n g=pk n f:=by
   rw [ry];exact zK fun j hj => Nat.sub_add_cancel (h j hj)
 omega
theorem yr {n : Nat} {f : Nat → Nat} (h : ∀ j < n,16 ≤ f j∧f j < 32) :
   pk n f &&& pk n (fun _ => 16)=pk n (fun _ => 16):=by
 induction n with
 | zero => simp [pk]
 | succ n ih =>
   have ih:=ih (fun j hj => h j (by omega))
   have h1 : pk n f < 2 ^ (5 * n):=rx fun j hj => (h j (by omega)).2
   have h2 : pk n (fun _ => 16) < 2 ^ (5 * n):=rx fun _ _ => by omega
   have h3 : f n &&& 16=16:=by
     obtain ⟨a,b⟩:=h n (by omega)
     generalize f n=x at *
     interval_cases x <;> rfl
   rw [vP,vP];apply Nat.eq_of_testBit_eq;intro i;rw [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ h1,Nat.testBit_two_pow_mul_add _ h2]
   split_ifs with hi
   · rw [← Nat.testBit_and,ih]
   · rw [← Nat.testBit_and,h3]
def uC (n x : Nat) : Prop := ∀ i,x.testBit i=true → i % 5=0∧i / 5 < n
theorem mP (n i : Nat) : (pk n (fun _ => 1)).testBit i=true → i % 5=0∧i / 5 < n:=by
 induction n generalizing i with
 | zero => simp [pk]
 | succ n ih =>
   intro h;rw [vP] at h
   have hlt : pk n (fun _ => 1) < 2 ^ (5 * n):=rx fun _ _ => by omega
   rw [Nat.testBit_two_pow_mul_add _ hlt] at h
   split_ifs at h with hi
   · have:=ih i h;exact ⟨this.1,by omega⟩
   · have h0 : i - 5 * n=0:=by
       by_contra hne
       have : (1 : Nat).testBit (i - 5 * n)=false :=
         Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega)))
       rw [this] at h;exact Bool.noConfusion h
     omega
theorem vh {n x : Nat} (h : x &&& pk n (fun _ => 1)=x) : uC n x:=by
 intro i hi
 have:=congrArg (fun z => z.testBit i) h
 rw [Nat.testBit_and,hi,Bool.true_and] at this;exact mP n i this
theorem rX {n : Nat} : ∀ {x : Nat},uC n x → x=pk n (fun j => (x.testBit (5 * j)).toNat):=by
 induction n with
 | zero =>
   intro x h;simp only [pk,Finset.range_zero,Finset.sum_empty];apply Nat.eq_of_testBit_eq;intro i;by_contra hc
   have:=h i (by simpa using hc);omega
 | succ n ih =>
   intro x h
   have hm : uC n (x % 2 ^ (5 * n)):=by
     intro i hi;simp only [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at hi
     exact ⟨(h i hi.2).1,by omega⟩
   have e:=ih hm
   have hd : x / 2 ^ (5 * n)=(x.testBit (5 * n)).toNat:=by
     apply Nat.eq_of_testBit_eq;intro i
     rw [Nat.testBit_div_two_pow]
     cases i with
     | zero => cases hb : x.testBit (5 * n) <;> simp [hb]
     | succ i =>
       have e1 : x.testBit (i + 1 + 5 * n)=false:=by
         by_contra hc
         have:=h _ (by simpa using hc);omega
       rw [e1]
       cases x.testBit (5 * n) <;> simp [Nat.testBit_succ]
   rw [vP,← hd]
   have e2 : pk n (fun j => (x.testBit (5 * j)).toNat)=x % 2 ^ (5 * n):=by
     conv_rhs => rw [e]
     refine zK fun j hj => ?_
     rw [Nat.testBit_mod_two_pow];simp [show 5 * j < 5 * n by omega]
   rw [e2];exact (Nat.div_add_mod x _).symm
theorem uD {n x y : Nat} (hx : uC n x) : uC n (x &&& y) :=
 fun i hi => hx i (by simp at hi;exact hi.1)
theorem mu {n x y : Nat} (hx : uC n x) (hy : uC n y) : uC n (x ||| y) :=
 fun i hi => by simp at hi;exact hi.elim (hx i) (hy i)
def pL (L : List Nat) : Nat :=
 L.foldr (fun x acc => x + acc * 32) 0
theorem rY (L : List Nat) : pL L=pk L.length (fun j => L.getD j 0):=by
 induction L with
 | nil => simp [pL,pk]
 | cons a L ih =>
   change a + pL L * 32=pk (L.length + 1) (fun j => (a :: L).getD j 0)
   rw [ih];unfold pk;rw [Finset.sum_range_succ'];simp only [Nat.mul_zero,Nat.pow_zero,Nat.mul_one,List.getD_cons_zero,List.getD_cons_succ];rw [Nat.add_comm];congr 1;rw [Finset.sum_mul]
   refine Finset.sum_congr rfl fun j _ => ?_
   have : 2 ^ (5 * (j + 1))=2 ^ (5 * j) * 32:=by rw [show 5 * (j + 1)=5 * j + 5 by ring,pow_add];norm_num
   rw [this];ring
theorem vQ (n c : Nat) : pL (List.replicate n c)=pk n (fun _ => c):=by
 rw [rY,List.length_replicate]
 refine zK fun j hj => ?_
 rw [List.getD_eq_getElem?_getD,List.getElem?_replicate];simp [hj]
abbrev W:=((Nat × Nat) × Nat) × ((Nat × Nat × Nat) × (Bool × Nat))
def fl (w : W) (j : Nat) : Nat:=(w.2.1.2.2.testBit (5 * j)).toNat
theorem uE (w : W) (j : Nat) : fl w j ≤ 1:=by unfold fl;cases w.2.1.2.2.testBit (5 * j) <;> simp
def yi (v : List W) (j : Nat) : Nat:=(v.map (fun w => fl w j)).sum
theorem zl (w : W) (v : List W) (j : Nat) : yi (w :: v) j=fl w j + yi v j:=by simp [yi]
theorem yt {v v' : List W} (h : v.Perm v') (j : Nat) : yi v j=yi v' j:=(h.map _).sum_eq
theorem mY (j : Nat) : yi [] j=0:=rfl
def ua (NN : Nat) (P : List Nat) (w : W) : Prop :=
 uC P.length w.2.1.1 ∧
 uC P.length w.2.1.2.1 ∧
 w.2.1.2.2=(w.2.1.1 ||| w.2.1.2.1) ∧
 (∀ j < P.length,w.2.1.1.testBit (5 * j)=true → za NN w.1.1 &&& P.getD j 0=0) ∧
 (∀ j < P.length,w.2.1.2.1.testBit (5 * j)=true → za NN w.1.1 &&& P.getD j 0=P.getD j 0)
theorem rz {NN : Nat} {P : List Nat} {w : W} (h : ua NN P w) : uC P.length w.2.1.2.2:=by
 rw [h.2.2.1];exact mu h.1 h.2.1
theorem uw {NN : Nat} {P : List Nat} {w : W} (h : ua NN P w) {j : Nat} (hj : j < P.length)
 (hf : w.2.1.2.2.testBit (5 * j)=true) : vB (P.getD j 0) (za NN w.1.1):=by
 rw [h.2.2.1,Nat.testBit_or,Bool.or_eq_true] at hf
 exact hf.elim (fun h1 => Or.inl (h.2.2.2.1 j hj h1)) (fun h1 => Or.inr (h.2.2.2.2 j hj h1))
theorem kh {NN : Nat} {P : List Nat} {a c : W} (ha : ua NN P a) :
 a.2.1.2.2 &&& c.2.1.2.2=pk P.length (fun j => fl a j * fl c j):=by
 rw [rX (uD (y:=c.2.1.2.2) (rz ha))]
 refine zK fun j _ => ?_
 rw [Nat.testBit_and];unfold fl;cases a.2.1.2.2.testBit (5 * j) <;> cases c.2.1.2.2.testBit (5 * j) <;> rfl
theorem vR {NN : Nat} {P : List Nat} {a : W} (ha : ua NN P a) :
 a.2.1.2.2=pk P.length (fl a):=rX (rz ha)
theorem rO {NN : Nat} {P : List Nat} {a c : W} (ha1 : a.1.1.1 < 2 ^ NN) (hc1 : c.1.1.1 < 2 ^ NN)
 (ha : ua NN P a) (hc : ua NN P c) (s : Nat) (fr : Bool) (idx : Nat) :
 let fa:=a.2.1.1 ||| c.2.1.1
 let fb:=a.2.1.2.1 &&& c.2.1.2.1
 ua NN P (((a.1.1.1 &&& c.1.1.1,a.1.1.2 &&& c.1.1.2),s),((fa,fb,fa ||| fb),(fr,idx))):=by
 refine ⟨mu ha.1 hc.1,uD ha.2.1,rfl,fun j hj h => ?_,fun j hj h => ?_⟩
 · have h' : (a.2.1.1 ||| c.2.1.1).testBit (5 * j)=true:=h
   rw [Nat.testBit_or,Bool.or_eq_true] at h';rw [zZ NN a.1.1 c.1.1 ha1 hc1]
   have e : za NN a.1.1 &&& za NN c.1.1 &&& P.getD j 0=(za NN a.1.1 &&& P.getD j 0) &&& (za NN c.1.1 &&& P.getD j 0) :=
     uc false _ _ _
   rw [e]
   rcases h' with h1 | h1
   · rw [ha.2.2.2.1 j hj h1];simp
   · rw [hc.2.2.2.1 j hj h1];simp
 · have h' : (a.2.1.2.1 &&& c.2.1.2.1).testBit (5 * j)=true:=h
   rw [Nat.testBit_and,Bool.and_eq_true] at h';rw [zZ NN a.1.1 c.1.1 ha1 hc1]
   have e : za NN a.1.1 &&& za NN c.1.1 &&& P.getD j 0=(za NN a.1.1 &&& P.getD j 0) &&& (za NN c.1.1 &&& P.getD j 0) :=
     uc false _ _ _
   rw [e,ha.2.2.2.2 j hj h'.1,hc.2.2.2.2 j hj h'.2,Nat.and_self]
theorem ki {NN : Nat} {P : List Nat} {a c : W}
 (ha : ua NN P a) (hc : ua NN P c) (s : Nat) (fr : Bool) (idx : Nat) :
 let fa:=a.2.1.1 &&& c.2.1.1
 let fb:=a.2.1.2.1 ||| c.2.1.2.1
 ua NN P (((a.1.1.1 ||| c.1.1.1,a.1.1.2 ||| c.1.1.2),s),((fa,fb,fa ||| fb),(fr,idx))):=by
 refine ⟨uD ha.1,mu ha.2.1 hc.2.1,rfl,fun j hj h => ?_,fun j hj h => ?_⟩
 · have h' : (a.2.1.1 &&& c.2.1.1).testBit (5 * j)=true:=h
   rw [Nat.testBit_and,Bool.and_eq_true] at h';rw [uv NN a.1.1 c.1.1]
   have e : (za NN a.1.1 ||| za NN c.1.1) &&& P.getD j 0=(za NN a.1.1 &&& P.getD j 0) ||| (za NN c.1.1 &&& P.getD j 0) :=
     uc true _ _ _
   rw [e,ha.2.2.2.1 j hj h'.1,hc.2.2.2.1 j hj h'.2];simp
 · have h' : (a.2.1.2.1 ||| c.2.1.2.1).testBit (5 * j)=true:=h
   rw [Nat.testBit_or,Bool.or_eq_true] at h';rw [uv NN a.1.1 c.1.1]
   have e : (za NN a.1.1 ||| za NN c.1.1) &&& P.getD j 0=(za NN a.1.1 &&& P.getD j 0) ||| (za NN c.1.1 &&& P.getD j 0) :=
     uc true _ _ _
   rw [e]
   rcases h' with h1 | h1
   · rw [ha.2.2.2.2 j hj h1];apply Nat.eq_of_testBit_eq;intro i;simp
   · rw [hc.2.2.2.2 j hj h1];apply Nat.eq_of_testBit_eq;intro i;simp
theorem rP {NN AA : Nat} {P : List Nat} (hA : AA < 2 ^ NN)
 (hP : ∀ j < P.length,P.getD j 0 &&& za NN (AA,AA)=P.getD j 0)
 {a : W} (ha1 : a.1.1.1 < 2 ^ NN) (ha : ua NN P a) (s : Nat) (fr : Bool) (idx : Nat) :
 ua NN P (((a.1.1.1 ^^^ AA,a.1.1.2 ^^^ AA),s),((a.2.1.2.1,a.2.1.1,a.2.1.2.2),(fr,idx))):=by
 refine ⟨ha.2.1,ha.1,by rw [ha.2.2.1,Nat.or_comm],fun j hj h => ?_,fun j hj h => ?_⟩
 · rw [yT NN a.1.1 (AA,AA) ha1 hA,vd (hP j hj),ha.2.2.2.2 j hj h];simp
 · rw [yT NN a.1.1 (AA,AA) ha1 hA,vd (hP j hj),ha.2.2.2.1 j hj h];simp
def Cl (P : List Nat) (T k n : Nat) (b : Nat → Nat) (S : Finset Nat) : Prop :=
 ∀ j < P.length,∀ q,q + b j < k → ¬ yh (P.getD j 0) (T &&& P.getD j 0) q n (C (P.getD j 0) (Im (P.getD j 0) S))
theorem uf {NN AA : Nat} {P : List Nat}
   (hP : ∀ j < P.length,P.getD j 0 &&& za NN (AA,AA)=P.getD j 0∧AA &&& P.getD j 0≠0∧AA &&& P.getD j 0≠P.getD j 0)
   {k k' t n : Nat} {ws : List W} {S : Finset Nat} {b : Nat → Nat}
   (hnd : (ws.map (fun w => za NN w.1.1)).Nodup)
   (hmem : ∀ x,x∈S ↔ ∃ w∈ws,za NN w.1.1=x)
   (hw : ∀ w∈ws,ua NN P w) (hcl : Cl P AA k n b S)
   (hm : vL (za NN (AA,AA)) AA k' t S) (hk : k' ≤ k) (htn : t ≤ n) :
   ∀ j < P.length,yi ws j ≤ b j:=by
 intro j hj
 obtain ⟨p1,p2,p3⟩:=hP j hj
 obtain ⟨q,hq,hs⟩:=yO p1 p2 p3 hm
 have hqb : ¬ q + b j < k:=fun h => hcl j hj q h (zf hs le_rfl htn subset_rfl)
 have hle : yi ws j ≤ (S.filter (vB (P.getD j 0))).card:=by
   have e : yi ws j=(ws.filter (fun w => w.2.1.2.2.testBit (5 * j))).length:=by
     clear hnd hmem hw
     induction ws with
     | nil => rfl
     | cons w ws ih =>
       rw [zl,ih,List.filter_cons,fl]
       cases w.2.1.2.2.testBit (5 * j) <;> simp;omega
   rw [e,← List.length_map (fun w : W => za NN w.1.1),
       ← List.toFinset_card_of_nodup (hnd.sublist (List.filter_sublist.map _))]
   apply Finset.card_le_card
   intro x hx;simp only [List.mem_toFinset,List.mem_map,List.mem_filter] at hx
   obtain ⟨w,⟨h1,h2⟩,rfl⟩:=hx
   rw [Finset.mem_filter];exact ⟨(hmem _).mpr ⟨w,h1,rfl⟩,uw (hw w h1) hj h2⟩
 omega
def yH (NN : Nat) (P : List Nat) (ws : List W) : Bool :=
 let m1:=pL (List.replicate P.length 1)
 ws.all (fun w =>
   Nat.beq (Nat.land w.2.1.1 m1) w.2.1.1 &&
   Nat.beq (Nat.land w.2.1.2.1 m1) w.2.1.2.1 &&
   Nat.beq w.2.1.2.2 (Nat.lor w.2.1.1 w.2.1.2.1) &&
   (List.range P.length).all (fun j =>
     (!(w.2.1.1.testBit (5 * j)) || Nat.beq (Nat.land (za NN w.1.1) (P.getD j 0)) 0) &&
     (!(w.2.1.2.1.testBit (5 * j)) || Nat.beq (Nat.land (za NN w.1.1) (P.getD j 0)) (P.getD j 0))))
theorem mv {NN : Nat} {P : List Nat} {ws : List W} (h : yH NN P ws=true) :
 ∀ w∈ws,ua NN P w:=by
 simp only [yH,List.all_eq_true,Bool.and_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true'] at h;intro w hw
 obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=h w hw
 have hm1 : pL (List.replicate P.length 1)=pk P.length (fun _ => 1):=vQ P.length 1
 refine ⟨vh (by rw [← hm1];exact Nat.eq_of_beq_eq_true h1),
         vh (by rw [← hm1];exact Nat.eq_of_beq_eq_true h2),
         Nat.eq_of_beq_eq_true h3,fun j hj hbit => ?_,fun j hj hbit => ?_⟩
 · rcases (h4 j hj).1 with h0 | heq
   · rw [h0] at hbit;exact Bool.noConfusion hbit
   · exact Nat.eq_of_beq_eq_true heq
 · rcases (h4 j hj).2 with h0 | heq
   · rw [h0] at hbit;exact Bool.noConfusion hbit
   · exact Nat.eq_of_beq_eq_true heq
def zG (d : Bool) (i j : Nat) : Nat :=
 let lo:=bif Nat.ble i j then i else j
 let hi:=bif Nat.ble i j then j else i
 1 + lo * 32 + hi * 2 + (bif d then 1 else 0)
theorem rf (d : Bool) (i j : Nat) : 0 < zG d i j:=by unfold zG;dsimp only;omega
theorem mQ (d : Bool) (i j : Nat) : zG d i j=zG d j i:=by
 unfold zG;by_cases h1 : i ≤ j
 · by_cases h2 : j ≤ i
   · have : i=j:=by omega
     subst this;rfl
   · rw [Nat.ble_eq_true_of_le h1,Bool.eq_false_iff.mpr (fun h => h2 (Nat.le_of_ble_eq_true h))];simp
 · have h2 : j ≤ i:=by omega
   rw [Nat.ble_eq_true_of_le h2,Bool.eq_false_iff.mpr (fun h => h1 (Nat.le_of_ble_eq_true h))];simp
theorem rg {d1 d2 : Bool} {i1 j1 i2 j2 : Nat}
   (hi1 : i1 < 16) (hj1 : j1 < 16) (hi2 : i2 < 16) (hj2 : j2 < 16)
   (heq : zG d1 i1 j1=zG d2 i2 j2) :
   d1=d2∧((i1=i2∧j1=j2)∨(i1=j2∧j1=i2)):=by
 unfold zG at heq
 cases h1 : Nat.ble i1 j1 <;> cases h2 : Nat.ble i2 j2 <;> cases d1 <;> cases d2 <;>
   simp only [h1,h2,Bool.cond_true,Bool.cond_false] at heq
 all_goals first
   | (have:=Nat.le_of_ble_eq_true h1;omega)
   | (have:=Nat.le_of_ble_eq_true h2;omega)
   | omega
   | (exact ⟨rfl,Or.inl ⟨by omega,by omega⟩⟩)
   | (exact ⟨rfl,Or.inr ⟨by omega,by omega⟩⟩)
def vm (keyOf : Bool → Nat → Nat → Nat) (pkey m T : Nat) : Nat → Nat → Finset Nat → Finset Nat → Prop
 | 0,t,S,_ => t=0∧S={T}
 | k + 1,t,S,St =>
     (∃ t',t=t' + 1∧∃ a U,S=insert a U∧vm keyOf pkey m T k t' (insert (a ^^^ m) U) (St∩U)) ∨
     (∃ d a b U,a≠b∧S=insert a (insert b U)∧(a∈St → b∈St → pkey < keyOf d a b) ∧
       vm keyOf pkey m T k t (insert (op d a b) U) (St∩U))
def yI (keyOf : Bool → Nat → Nat → Nat) (m T : Nat) : Nat → Nat → Finset Nat → Finset Nat → Bool → Nat → Prop
 | 0,t,S,_,_,_ => t=0∧S={T}
 | k + 1,t,S,St,phase,pkey =>
     (∃ t',t=t' + 1∧∃ a U,S=insert a U∧yI keyOf m T k t' (insert (a ^^^ m) U) (St∩U) true 0) ∨
     (∃ d a b U,a≠b∧S=insert a (insert b U) ∧
       ((a∈St∧b∈St∧phase=false∧pkey < keyOf d a b ∧
         yI keyOf m T k t (insert (op d a b) U) (St∩U) false (keyOf d a b)) ∨
        (¬(a∈St∧b∈St)∧yI keyOf m T k t (insert (op d a b) U) (St∩U) true 0)))
theorem yB {keyOf : Bool → Nat → Nat → Nat} {pkey m T : Nat} : ∀ {k t : Nat} {S St : Finset Nat},
   vm keyOf pkey m T k t S St → zC m T k t S:=by
 intro k;induction k with
 | zero => intro t S St h;exact h
 | succ k ih =>
   intro t S St h
   rcases h with ⟨t',rfl,a,U,rfl,h1⟩ | ⟨d,a,b,U,hab,rfl,_,h1⟩
   · exact Or.inl ⟨t',rfl,a,U,rfl,ih h1⟩
   · exact Or.inr ⟨d,a,b,U,hab,rfl,ih h1⟩
theorem zv {keyOf : Bool → Nat → Nat → Nat} {m T : Nat} : ∀ {k t : Nat} {S St : Finset Nat} {ph : Bool} {pk0 : Nat},
   yI keyOf m T k t S St ph pk0 → zC m T k t S:=by
 intro k;induction k with
 | zero => intro t S St ph pk0 h;exact h
 | succ k ih =>
   intro t S St ph pk0 h
   rcases h with ⟨t',rfl,a,U,rfl,h1⟩ | ⟨d,a,b,U,hab,rfl,⟨_,_,_,_,h1⟩ | ⟨_,h1⟩⟩
   · exact Or.inl ⟨t',rfl,a,U,rfl,ih h1⟩
   · exact Or.inr ⟨d,a,b,U,hab,rfl,ih h1⟩
   · exact Or.inr ⟨d,a,b,U,hab,rfl,ih h1⟩
theorem yC {keyOf : Bool → Nat → Nat → Nat} {m T : Nat} : ∀ {k t : Nat} {S St : Finset Nat} {ph : Bool} {pk0 : Nat},
   yI keyOf m T k t S St ph pk0 → ∀ pk1,(ph=false → pk1 ≤ pk0) → vm keyOf pk1 m T k t S St:=by
 intro k;induction k with
 | zero => intro t S St ph pk0 h _ _;exact h
 | succ k ih =>
   intro t S St ph pk0 h pk1 hle
   rcases h with ⟨t',rfl,a,U,rfl,h1⟩ | ⟨d,a,b,U,hab,rfl,⟨ha,hb,hph,hlt,h1⟩ | ⟨hns,h1⟩⟩
   · exact Or.inl ⟨t',rfl,a,U,rfl,ih h1 pk1 (fun hf => Bool.noConfusion hf)⟩
   · have hle':=hle hph
     refine Or.inr ⟨d,a,b,U,hab,rfl,fun _ _ => by omega,ih h1 pk1 (fun _ => by omega)⟩
   · refine Or.inr ⟨d,a,b,U,hab,rfl,fun ha hb => absurd ⟨ha,hb⟩ hns,ih h1 pk1 (fun hf => Bool.noConfusion hf)⟩
theorem uV {keyOf : Bool → Nat → Nat → Nat} {m T : Nat} (hpos : ∀ d a b,0 < keyOf d a b) :
   ∀ {k t : Nat} {S St : Finset Nat},zC m T k t S → vm keyOf 0 m T k t S St:=by
 intro k;induction k with
 | zero => intro t S St h;exact h
 | succ k ih =>
   intro t S St h
   rcases h with ⟨t',rfl,a,U,rfl,h1⟩ | ⟨d,a,b,U,hab,rfl,h1⟩
   · exact Or.inl ⟨t',rfl,a,U,rfl,ih h1⟩
   · exact Or.inr ⟨d,a,b,U,hab,rfl,fun _ _ => hpos d a b,ih h1⟩
theorem vn {keyOf : Bool → Nat → Nat → Nat} {pkey m T : Nat} {k t : Nat} {S St1 St2 : Finset Nat}
    (h : St1=St2) (ha : vm keyOf pkey m T k t S St1) : vm keyOf pkey m T k t S St2:=by
  subst h;exact ha
set_option maxHeartbeats 800000 in
theorem uF {keyOf : Bool → Nat → Nat → Nat} {m T : Nat} :
    ∀ (k : Nat) (t pkey : Nat) (S St : Finset Nat),
      (∀ d1 d2 a1 b1 a2 b2,a1∈St → b1∈St → a2∈St → b2∈St → a1≠b1 → a2≠b2 →
        keyOf d1 a1 b1=keyOf d2 a2 b2 → op d1 a1 b1=op d2 a2 b2) →
      vL m T k t S → St⊆S → vm keyOf pkey m T k t S St →
      yI keyOf m T k t S St false pkey:=by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t pkey S St hkey_inj hmin hStS hgt
  have hkey_sub : ∀ {St' : Finset Nat},St'⊆St →
      ∀ d1 d2 a1 b1 a2 b2,a1∈St' → b1∈St' → a2∈St' → b2∈St' → a1≠b1 → a2≠b2 →
        keyOf d1 a1 b1=keyOf d2 a2 b2 → op d1 a1 b1=op d2 a2 b2 :=
    fun hs d1 d2 a1 b1 a2 b2 ha1 hb1 ha2 hb2 => hkey_inj d1 d2 a1 b1 a2 b2 (hs ha1) (hs hb1) (hs ha2) (hs hb2)
  rcases k with _ | k
  · exact hgt
  · rcases hgt with ⟨t',rfl,c,U0,rfl,hgt1⟩ | ⟨d0,x,y,U0,hxy,rfl,hgt0,hgt1⟩
    · have hu : Un m c (insert c U0) (insert (c ^^^ m) U0):=⟨U0,rfl,rfl⟩
      have hl1:=yB hgt1
      have hmin1:=vc hu hl1 hmin.2
      have hSt1 : St∩U0⊆insert (c ^^^ m) U0:=fun z hz => Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).2
      have hq1:=ih k (by omega) t' pkey (insert (c ^^^ m) U0) (St∩U0) (hkey_sub Finset.inter_subset_left) hmin1 hSt1 hgt1
      cases k with
      | zero => exact Or.inl ⟨t',rfl,c,U0,rfl,hq1⟩
      | succ k' =>
        rcases hq1 with ⟨t'',rfl,a1,U1,hS1,hq2⟩ | ⟨d,a,b,U1,hab,hS1,⟨ha,hb,_,hlt,hq2⟩ | ⟨hns,hq2⟩⟩
        · exact Or.inl ⟨t'' + 1,rfl,c,U0,rfl,Or.inl ⟨t'',rfl,a1,U1,hS1,hq2⟩⟩
        · have haSt : a∈St:=(Finset.mem_inter.mp ha).1
          have hbSt : b∈St:=(Finset.mem_inter.mp hb).1
          have haU0 : a∈U0:=(Finset.mem_inter.mp ha).2
          have hbU0 : b∈U0:=(Finset.mem_inter.mp hb).2
          have hcm_notS : c ^^^ m∉insert c U0:=fun h => yR hu hl1 hmin.2 (zq _ _ (by simpa using h))
          have hcm_ne_a : c ^^^ m≠a:=fun e => hcm_notS (by rw [e];exact Finset.mem_insert_of_mem haU0)
          have hcm_ne_b : c ^^^ m≠b:=fun e => hcm_notS (by rw [e];exact Finset.mem_insert_of_mem hbU0)
          have hcm_U1 : c ^^^ m∈U1:=by
            have h1 : c ^^^ m∈insert a (insert b U1):=by rw [← hS1];simp
            simp only [Finset.mem_insert] at h1;exact (h1.resolve_left hcm_ne_a).resolve_left hcm_ne_b
          have hg_notS1 : op d a b∉insert (c ^^^ m) U0:=by
            have hb_step : Bi d a b (insert (c ^^^ m) U0) (insert (op d a b) U1):=⟨hab,U1,hS1,rfl⟩
            exact fun h => zI hb_step (zv hq2) hmin1.2 (zq _ _ (by simpa using h))
          have hg_ne_c : op d a b≠c:=by
            intro e
            apply hmin.2 (k' + 1) (by omega)
            refine Or.inr (Or.inl ⟨t',rfl,c,zq _ _ (by simp),zf (zQ (zv hq2)) le_rfl le_rfl fun z hz => ?_⟩)
            simp only [Finset.mem_coe,Finset.mem_insert] at hz
            rcases hz with rfl | hz
            · rw [e];exact Or.inr (zq _ _ (by simp))
            · have h1 : z∈insert (c ^^^ m) U0:=by rw [hS1];simp [hz]
              simp only [Finset.mem_insert] at h1
              rcases h1 with rfl | h1
              · exact Or.inl rfl
              · exact Or.inr (zq _ _ (by simp [h1]))
          set Umid : Finset Nat:=insert c (U1.erase (c ^^^ m))
          have hS_eq : insert c U0=insert a (insert b Umid):=by
            ext z;simp only [Umid,Finset.mem_insert,Finset.mem_erase];constructor
            · rintro (rfl | hz)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · by_cases hza : z=a
                · exact Or.inl hza
                · by_cases hzb : z=b
                  · exact Or.inr (Or.inl hzb)
                  · have h1 : z∈insert a (insert b U1):=by rw [← hS1];exact Finset.mem_insert_of_mem hz
                    simp only [Finset.mem_insert] at h1
                    have hU1 : z∈U1:=(h1.resolve_left hza).resolve_left hzb
                    have hne : z≠c ^^^ m:=fun e => hcm_notS (by rw [← e];exact Finset.mem_insert_of_mem hz)
                    exact Or.inr (Or.inr (Or.inr ⟨hne,hU1⟩))
            · rintro (rfl | rfl | rfl | ⟨hne,hz⟩)
              · exact Or.inr haU0
              · exact Or.inr hbU0
              · exact Or.inl rfl
              · have h1 : z∈insert (c ^^^ m) U0:=by rw [hS1];simp [hz]
                simp only [Finset.mem_insert] at h1;exact Or.inr (h1.resolve_left hne)
          set U2 : Finset Nat:=insert (op d a b) (U1.erase (c ^^^ m))
          have hS'_eq : insert (op d a b) Umid=insert c U2:=by
            ext z;simp only [Umid,U2,Finset.mem_insert];tauto
          have hS2_eq : insert (c ^^^ m) U2=insert (op d a b) U1:=by
            ext z;simp only [U2,Finset.mem_insert,Finset.mem_erase];constructor
            · rintro (rfl | rfl | ⟨_,hz⟩);exact Or.inr hcm_U1;exact Or.inl rfl;exact Or.inr hz
            · rintro (rfl | hz)
              · exact Or.inr (Or.inl rfl)
              · by_cases hzc : z=c ^^^ m
                · exact Or.inl hzc
                · exact Or.inr (Or.inr ⟨hzc,hz⟩)
          have hSt_mid : St∩Umid∩U2=St∩U0∩U1:=by
            ext z;simp only [Umid,U2,Finset.mem_inter,Finset.mem_insert,Finset.mem_erase];constructor
            · rintro ⟨⟨hzSt,_⟩,(rfl | ⟨hne,hzU1⟩)⟩
              · have hzS : op d a b∈insert c U0:=hStS hzSt
                simp only [Finset.mem_insert] at hzS
                rcases hzS with h1 | h1
                · exact absurd h1 hg_ne_c
                · exact absurd (Finset.mem_insert_of_mem h1) hg_notS1
              · have h1 : z∈insert (c ^^^ m) U0:=by rw [hS1];simp [hzU1]
                simp only [Finset.mem_insert] at h1;exact ⟨⟨hzSt,h1.resolve_left hne⟩,hzU1⟩
            · rintro ⟨⟨hzSt,hzU0⟩,hzU1⟩
              have hne : z≠c ^^^ m:=fun e => hcm_notS (by rw [← e];exact Finset.mem_insert_of_mem hzU0)
              exact ⟨⟨hzSt,Or.inr ⟨hne,hzU1⟩⟩,Or.inr ⟨hne,hzU1⟩⟩
          have hgt_tail : vm keyOf (keyOf d a b) m T (k' + 1) (t' + 1) (insert (op d a b) Umid) (St∩Umid):=by
            rw [hS'_eq];refine Or.inl ⟨t',rfl,c,U2,rfl,?_⟩;rw [hS2_eq]
            exact vn hSt_mid.symm (yC hq2 (keyOf d a b) (fun _ => le_rfl))
          have hmin_mid : vL m T (k' + 1) (t' + 1) (insert (op d a b) Umid) :=
            yj ⟨hab,Umid,hS_eq,rfl⟩ (yB hgt_tail) hmin.2
          have hSt_sub : St∩Umid⊆insert (op d a b) Umid:=fun z hz => Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).2
          have hq_mid:=ih (k' + 1) (by omega) (t' + 1) (keyOf d a b) (insert (op d a b) Umid) (St∩Umid) (hkey_sub Finset.inter_subset_left) hmin_mid hSt_sub hgt_tail
          exact Or.inr ⟨d,a,b,Umid,hab,hS_eq,Or.inl ⟨haSt,hbSt,rfl,hlt,hq_mid⟩⟩
        · exact Or.inl ⟨t',rfl,c,U0,rfl,Or.inr ⟨d,a,b,U1,hab,hS1,Or.inr ⟨hns,hq2⟩⟩⟩
    · have hb0 : Bi d0 x y (insert x (insert y U0)) (insert (op d0 x y) U0):=⟨hxy,U0,rfl,rfl⟩
      have hl1:=yB hgt1
      have hmin1:=yj hb0 hl1 hmin.2
      have hSt1 : St∩U0⊆insert (op d0 x y) U0:=fun z hz => Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).2
      have hq1:=ih k (by omega) t pkey (insert (op d0 x y) U0) (St∩U0) (hkey_sub Finset.inter_subset_left) hmin1 hSt1 hgt1
      by_cases hxySt : x∈St∧y∈St
      · cases k with
        | zero => exact Or.inr ⟨d0,x,y,U0,hxy,rfl,Or.inl ⟨hxySt.1,hxySt.2,rfl,hgt0 hxySt.1 hxySt.2,hq1⟩⟩
        | succ k' =>
          rcases hq1 with ⟨t'',rfl,a1,U1,hS1,hq2⟩ | ⟨d,a,b,U1,hab,hS1,⟨ha,hb,_,hlt,hq2⟩ | ⟨hns,hq2⟩⟩
          · exact Or.inr ⟨d0,x,y,U0,hxy,rfl,Or.inl ⟨hxySt.1,hxySt.2,rfl,hgt0 hxySt.1 hxySt.2,Or.inl ⟨t'',rfl,a1,U1,hS1,hq2⟩⟩⟩
          · by_cases hord : keyOf d0 x y < keyOf d a b
            · have hq1' : yI keyOf m T (k' + 1) t (insert (op d0 x y) U0) (St∩U0) false (keyOf d0 x y) :=
                Or.inr ⟨d,a,b,U1,hab,hS1,Or.inl ⟨ha,hb,rfl,hord,hq2⟩⟩
              exact Or.inr ⟨d0,x,y,U0,hxy,rfl,Or.inl ⟨hxySt.1,hxySt.2,rfl,hgt0 hxySt.1 hxySt.2,hq1'⟩⟩
            · have haSt : a∈St:=(Finset.mem_inter.mp ha).1
              have hbSt : b∈St:=(Finset.mem_inter.mp hb).1
              have haU0 : a∈U0:=(Finset.mem_inter.mp ha).2
              have hbU0 : b∈U0:=(Finset.mem_inter.mp hb).2
              have hg0_notS : op d0 x y∉insert x (insert y U0):=fun h => zI hb0 hl1 hmin.2 (zq _ _ (by simpa using h))
              have hg_notS1 : op d a b∉insert (op d0 x y) U0:=by
                have hb_step : Bi d a b (insert (op d0 x y) U0) (insert (op d a b) U1):=⟨hab,U1,hS1,rfl⟩
                exact fun h => zI hb_step (zv hq2) hmin1.2 (zq _ _ (by simpa using h))
              have hkey_ne : keyOf d0 x y≠keyOf d a b:=by
                intro e
                have heq:=hkey_inj d0 d x y a b hxySt.1 hxySt.2 haSt hbSt hxy hab e
                exact hg_notS1 (by rw [← heq];simp)
              have hlt_swap : keyOf d a b < keyOf d0 x y:=by omega
              have hg0_ne_a : op d0 x y≠a:=fun e => hg0_notS (by rw [e];simp [haU0])
              have hg0_ne_b : op d0 x y≠b:=fun e => hg0_notS (by rw [e];simp [hbU0])
              have hg0_U1 : op d0 x y∈U1:=by
                have h1 : op d0 x y∈insert a (insert b U1):=by rw [← hS1];simp
                simp only [Finset.mem_insert] at h1;exact (h1.resolve_left hg0_ne_a).resolve_left hg0_ne_b
              have hg_notS : op d a b∉insert x (insert y U0):=by
                intro hmem
                apply hmin.2 (k' + 1) (by omega)
                refine Or.inr (Or.inr ⟨d0,x,zq _ _ (by simp),y,zq _ _ (by simp),
                  zf (zQ (zv hq2)) le_rfl le_rfl fun z hz => ?_⟩)
                simp only [Finset.mem_coe,Finset.mem_insert] at hz
                rcases hz with rfl | hz
                · exact Or.inr (zq _ _ (by simpa using hmem))
                · have h1 : z∈insert (op d0 x y) U0:=by rw [hS1];simp [hz]
                  simp only [Finset.mem_insert] at h1
                  rcases h1 with rfl | h1
                  · exact Or.inl rfl
                  · exact Or.inr (zq _ _ (by simp [h1]))
              set Umid : Finset Nat:=insert x (insert y (U1.erase (op d0 x y)))
              have hS_eq : insert x (insert y U0)=insert a (insert b Umid):=by
                ext z;simp only [Umid,Finset.mem_insert,Finset.mem_erase];constructor
                · rintro (rfl | rfl | hz)
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                  · by_cases hza : z=a
                    · exact Or.inl hza
                    · by_cases hzb : z=b
                      · exact Or.inr (Or.inl hzb)
                      · have h1 : z∈insert a (insert b U1):=by rw [← hS1];exact Finset.mem_insert_of_mem hz
                        simp only [Finset.mem_insert] at h1
                        have hU1 : z∈U1:=(h1.resolve_left hza).resolve_left hzb
                        have hne : z≠op d0 x y:=fun e => hg0_notS (by rw [← e];simp [hz])
                        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hne,hU1⟩)))
                · rintro (rfl | rfl | rfl | rfl | ⟨hne,hz⟩)
                  · exact Or.inr (Or.inr haU0)
                  · exact Or.inr (Or.inr hbU0)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · have h1 : z∈insert (op d0 x y) U0:=by rw [hS1];simp [hz]
                    simp only [Finset.mem_insert] at h1;exact Or.inr (Or.inr (h1.resolve_left hne))
              set U2 : Finset Nat:=insert (op d a b) (U1.erase (op d0 x y))
              have hS'_eq : insert (op d a b) Umid=insert x (insert y U2):=by
                ext z;simp only [Umid,U2,Finset.mem_insert];tauto
              have hS2_eq : insert (op d0 x y) U2=insert (op d a b) U1:=by
                ext z;simp only [U2,Finset.mem_insert,Finset.mem_erase];constructor
                · rintro (rfl | rfl | ⟨_,hz⟩);exact Or.inr hg0_U1;exact Or.inl rfl;exact Or.inr hz
                · rintro (rfl | hz)
                  · exact Or.inr (Or.inl rfl)
                  · by_cases hzg : z=op d0 x y
                    · exact Or.inl hzg
                    · exact Or.inr (Or.inr ⟨hzg,hz⟩)
              have hSt_mid : St∩Umid∩U2=St∩U0∩U1:=by
                ext z;simp only [Umid,U2,Finset.mem_inter,Finset.mem_insert,Finset.mem_erase];constructor
                · rintro ⟨⟨hzSt,_⟩,(rfl | ⟨hne,hzU1⟩)⟩
                  · exact absurd (hStS hzSt) hg_notS
                  · have h1 : z∈insert (op d0 x y) U0:=by rw [hS1];simp [hzU1]
                    simp only [Finset.mem_insert] at h1;exact ⟨⟨hzSt,h1.resolve_left hne⟩,hzU1⟩
                · rintro ⟨⟨hzSt,hzU0⟩,hzU1⟩
                  have hne : z≠op d0 x y:=fun e => hg0_notS (by rw [← e];simp [hzU0])
                  exact ⟨⟨hzSt,Or.inr (Or.inr ⟨hne,hzU1⟩)⟩,Or.inr ⟨hne,hzU1⟩⟩
              have hgt_tail : vm keyOf (keyOf d a b) m T (k' + 1) t (insert (op d a b) Umid) (St∩Umid):=by
                rw [hS'_eq]
                refine Or.inr ⟨d0,x,y,U2,hxy,rfl,fun _ _ => hlt_swap,?_⟩
                rw [hS2_eq]
                exact vn hSt_mid.symm (yC hq2 (keyOf d a b) (fun _ => le_rfl))
              have hmin_mid : vL m T (k' + 1) t (insert (op d a b) Umid) :=
                yj ⟨hab,Umid,hS_eq,rfl⟩ (yB hgt_tail) hmin.2
              have hSt_sub : St∩Umid⊆insert (op d a b) Umid:=fun z hz => Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).2
              have hq_mid:=ih (k' + 1) (by omega) t (keyOf d a b) (insert (op d a b) Umid) (St∩Umid) (hkey_sub Finset.inter_subset_left) hmin_mid hSt_sub hgt_tail
              exact Or.inr ⟨d,a,b,Umid,hab,hS_eq,Or.inl ⟨haSt,hbSt,rfl,hlt,hq_mid⟩⟩
          · exact Or.inr ⟨d0,x,y,U0,hxy,rfl,Or.inl ⟨hxySt.1,hxySt.2,rfl,hgt0 hxySt.1 hxySt.2,
              Or.inr ⟨d,a,b,U1,hab,hS1,Or.inr ⟨hns,hq2⟩⟩⟩⟩
      · cases k with
        | zero => exact Or.inr ⟨d0,x,y,U0,hxy,rfl,Or.inr ⟨hxySt,hq1⟩⟩
        | succ k' =>
          rcases hq1 with ⟨t'',rfl,a1,U1,hS1,hq2⟩ | ⟨d,a,b,U1,hab,hS1,⟨ha,hb,_,hlt,hq2⟩ | ⟨hns,hq2⟩⟩
          · exact Or.inr ⟨d0,x,y,U0,hxy,rfl,Or.inr ⟨hxySt,Or.inl ⟨t'',rfl,a1,U1,hS1,hq2⟩⟩⟩
          · have haSt : a∈St:=(Finset.mem_inter.mp ha).1
            have hbSt : b∈St:=(Finset.mem_inter.mp hb).1
            have haU0 : a∈U0:=(Finset.mem_inter.mp ha).2
            have hbU0 : b∈U0:=(Finset.mem_inter.mp hb).2
            have hg0_notS : op d0 x y∉insert x (insert y U0):=fun h => zI hb0 hl1 hmin.2 (zq _ _ (by simpa using h))
            have hg0_ne_a : op d0 x y≠a:=fun e => hg0_notS (by rw [e];simp [haU0])
            have hg0_ne_b : op d0 x y≠b:=fun e => hg0_notS (by rw [e];simp [hbU0])
            have hg0_U1 : op d0 x y∈U1:=by
              have h1 : op d0 x y∈insert a (insert b U1):=by rw [← hS1];simp
              simp only [Finset.mem_insert] at h1;exact (h1.resolve_left hg0_ne_a).resolve_left hg0_ne_b
            have hg_notS : op d a b∉insert x (insert y U0):=by
              intro hmem
              apply hmin.2 (k' + 1) (by omega)
              refine Or.inr (Or.inr ⟨d0,x,zq _ _ (by simp),y,zq _ _ (by simp),
                zf (zQ (zv hq2)) le_rfl le_rfl fun z hz => ?_⟩)
              simp only [Finset.mem_coe,Finset.mem_insert] at hz
              rcases hz with rfl | hz
              · exact Or.inr (zq _ _ (by simpa using hmem))
              · have h1 : z∈insert (op d0 x y) U0:=by rw [hS1];simp [hz]
                simp only [Finset.mem_insert] at h1
                rcases h1 with rfl | h1
                · exact Or.inl rfl
                · exact Or.inr (zq _ _ (by simp [h1]))
            set Umid : Finset Nat:=insert x (insert y (U1.erase (op d0 x y)))
            have hS_eq : insert x (insert y U0)=insert a (insert b Umid):=by
              ext z;simp only [Umid,Finset.mem_insert,Finset.mem_erase];constructor
              · rintro (rfl | rfl | hz)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · by_cases hza : z=a
                  · exact Or.inl hza
                  · by_cases hzb : z=b
                    · exact Or.inr (Or.inl hzb)
                    · have h1 : z∈insert a (insert b U1):=by rw [← hS1];exact Finset.mem_insert_of_mem hz
                      simp only [Finset.mem_insert] at h1
                      have hU1 : z∈U1:=(h1.resolve_left hza).resolve_left hzb
                      have hne : z≠op d0 x y:=fun e => hg0_notS (by rw [← e];simp [hz])
                      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hne,hU1⟩)))
              · rintro (rfl | rfl | rfl | rfl | ⟨hne,hz⟩)
                · exact Or.inr (Or.inr haU0)
                · exact Or.inr (Or.inr hbU0)
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · have h1 : z∈insert (op d0 x y) U0:=by rw [hS1];simp [hz]
                  simp only [Finset.mem_insert] at h1;exact Or.inr (Or.inr (h1.resolve_left hne))
            set U2 : Finset Nat:=insert (op d a b) (U1.erase (op d0 x y))
            have hS'_eq : insert (op d a b) Umid=insert x (insert y U2):=by
              ext z;simp only [Umid,U2,Finset.mem_insert];tauto
            have hS2_eq : insert (op d0 x y) U2=insert (op d a b) U1:=by
              ext z;simp only [U2,Finset.mem_insert,Finset.mem_erase];constructor
              · rintro (rfl | rfl | ⟨_,hz⟩);exact Or.inr hg0_U1;exact Or.inl rfl;exact Or.inr hz
              · rintro (rfl | hz)
                · exact Or.inr (Or.inl rfl)
                · by_cases hzg : z=op d0 x y
                  · exact Or.inl hzg
                  · exact Or.inr (Or.inr ⟨hzg,hz⟩)
            have hSt_mid : St∩Umid∩U2=St∩U0∩U1:=by
              ext z;simp only [Umid,U2,Finset.mem_inter,Finset.mem_insert,Finset.mem_erase];constructor
              · rintro ⟨⟨hzSt,_⟩,(rfl | ⟨hne,hzU1⟩)⟩
                · exact absurd (hStS hzSt) hg_notS
                · have h1 : z∈insert (op d0 x y) U0:=by rw [hS1];simp [hzU1]
                  simp only [Finset.mem_insert] at h1;exact ⟨⟨hzSt,h1.resolve_left hne⟩,hzU1⟩
              · rintro ⟨⟨hzSt,hzU0⟩,hzU1⟩
                have hne : z≠op d0 x y:=fun e => hg0_notS (by rw [← e];simp [hzU0])
                exact ⟨⟨hzSt,Or.inr (Or.inr ⟨hne,hzU1⟩)⟩,Or.inr ⟨hne,hzU1⟩⟩
            have hgt_tail : vm keyOf (keyOf d a b) m T (k' + 1) t (insert (op d a b) Umid) (St∩Umid):=by
              rw [hS'_eq]
              refine Or.inr ⟨d0,x,y,U2,hxy,rfl,fun hx hy => absurd ⟨(Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hy).1⟩ hxySt,?_⟩
              rw [hS2_eq]
              exact vn hSt_mid.symm (yC hq2 (keyOf d a b) (fun _ => le_rfl))
            have hmin_mid : vL m T (k' + 1) t (insert (op d a b) Umid) :=
              yj ⟨hab,Umid,hS_eq,rfl⟩ (yB hgt_tail) hmin.2
            have hSt_sub : St∩Umid⊆insert (op d a b) Umid:=fun z hz => Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).2
            have hq_mid:=ih (k' + 1) (by omega) t (keyOf d a b) (insert (op d a b) Umid) (St∩Umid) (hkey_sub Finset.inter_subset_left) hmin_mid hSt_sub hgt_tail
            exact Or.inr ⟨d,a,b,Umid,hab,hS_eq,Or.inl ⟨haSt,hbSt,rfl,hlt,hq_mid⟩⟩
          · exact Or.inr ⟨d0,x,y,U0,hxy,rfl,Or.inr ⟨hxySt,Or.inr ⟨d,a,b,U1,hab,hS1,Or.inr ⟨hns,hq2⟩⟩⟩⟩
theorem vG {keyOf : Bool → Nat → Nat → Nat} {m T : Nat} : ∀ {k t : Nat} {S St1 St2 : Finset Nat},
   St2⊆St1 → yI keyOf m T k t S St1 true 0 → yI keyOf m T k t S St2 true 0:=by
 intro k;induction k with
 | zero => intro t S St1 St2 _ h;exact h
 | succ k ih =>
   intro t S St1 St2 hsub h
   rcases h with ⟨t',rfl,a,U,rfl,h1⟩ | ⟨d,a,b,U,hab,rfl,⟨_,_,hph,_,_⟩ | ⟨hns,h1⟩⟩
   · exact Or.inl ⟨t',rfl,a,U,rfl,ih (Finset.inter_subset_inter_right hsub) h1⟩
   · exact Bool.noConfusion hph
   · exact Or.inr ⟨d,a,b,U,hab,rfl,Or.inr ⟨fun ⟨ha,hb⟩ => hns ⟨hsub ha,hsub hb⟩,ih (Finset.inter_subset_inter_right hsub) h1⟩⟩
theorem uW {keyOf : Bool → Nat → Nat → Nat} {m T : Nat} :
   ∀ (k t : Nat) (S St : Finset Nat),
     t ≤ 1 → vL m T k t S → St⊆S → 2 ≤ S.card → yI keyOf m T k t S St true 0 →
     (∃ k0 d a b U,k=k0 + 1∧a≠b∧S=insert a (insert b U)∧¬(a∈St∧b∈St) ∧
       yI keyOf m T k0 t (insert (op d a b) U) (St∩U) true 0) ∨
     (∃ k0 a U1 d c U2,k=k0 + 2∧t=1∧S=insert a U1 ∧
       a ^^^ m≠c∧insert (a ^^^ m) U1=insert (a ^^^ m) (insert c U2) ∧
       yI keyOf m T k0 0 (insert (op d (a ^^^ m) c) U2) (St∩U1∩U2) true 0):=by
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih =>
 intro t S St ht1 hmin hStS hc hq
 rcases k with _ | k
 · rcases hq with ⟨_,rfl⟩;simp at hc
 · rcases hq with ⟨t0,rfl,a,U,rfl,hq1⟩ | ⟨d,a,b,U,hab,rfl,⟨_,_,hph,_,_⟩ | ⟨hns,hq1⟩⟩
   · have ht0 : t0=0:=by omega
     subst ht0
     have hu : Un m a (insert a U) (insert (a ^^^ m) U):=⟨U,rfl,rfl⟩
     have hl1:=zv hq1
     have hf:=yR hu hl1 hmin.2
     have hn : a ^^^ m∉insert a U:=fun h => hf (zq _ _ (by simpa using h))
     have hmin1:=vc hu hl1 hmin.2
     have hSt1 : St∩U⊆insert (a ^^^ m) U:=fun z hz => Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).2
     have hc' : 2 ≤ (insert (a ^^^ m) U).card:=by
       have h1:=Finset.card_insert_le a U
       rw [Finset.card_insert_of_notMem (fun h => hn (by simp [h]))];omega
     have hnS1 : a ^^^ m∈insert (a ^^^ m) U:=by simp
     have hst:=rb hu hn
     have hmem_st : ∀ {z : Nat},z∈insert (a ^^^ m) U → (z∈St∩U ↔ z∈St):=by
       intro z hz;simp only [Finset.mem_inter,and_iff_left_iff_imp];intro hzSt;simp only [Finset.mem_insert] at hz
       exact hz.resolve_left (fun e => hn (e ▸ hStS hzSt))
     rcases ih k (by omega) 0 (insert (a ^^^ m) U) (St∩U) (by omega) hmin1 hSt1 hc' hq1 with
       ⟨k0,d,x,y,U2,rfl,hxy,hS1,hns2,hq2⟩ | ⟨_,_,_,_,_,_,_,ht01,_⟩
     · have hb : Bi d x y (insert (a ^^^ m) U) (insert (op d x y) U2):=⟨hxy,U2,hS1,rfl⟩
       by_cases hx : x=a ^^^ m
       · subst hx;exact Or.inr ⟨k0,a,U,d,y,U2,rfl,rfl,rfl,hxy,hS1,hq2⟩
       by_cases hy : y=a ^^^ m
       · subst hy
         have hS1' : insert (a ^^^ m) U=insert (a ^^^ m) (insert x U2):=by rw [hS1];ext z;simp;tauto
         rw [yx] at hq2;exact Or.inr ⟨k0,a,U,d,x,U2,rfl,rfl,rfl,Ne.symm hxy,hS1',hq2⟩
       have hg : op d x y≠a ^^^ m:=fun e => zI hb (zv hq2) hmin1.2 (zq _ _ (by rw [e];simpa using hnS1))
       have hns' : ¬(x∈St∧y∈St):=by
         intro ⟨hxSt,hySt⟩
         have hxS1 : x∈insert (a ^^^ m) U:=by rw [hS1];simp
         have hyS1 : y∈insert (a ^^^ m) U:=by rw [hS1];simp
         exact hns2 ⟨(hmem_st hxS1).mpr hxSt,(hmem_st hyS1).mpr hySt⟩
       have hbi_p:=ke (a:=a) hb hx hy hg
       rw [hst] at hbi_p
       obtain ⟨_,Up,hSp,hS2p⟩:=hbi_p
       have hkeep:=rG hb hnS1 hx hy
       have hback:=rl hkeep
       obtain ⟨Ub,hUb1,hUb2⟩:=hback
       have hSt_sub : St∩Up∩Ub⊆St∩U∩U2:=by
         intro z hz
         have hzSt:=(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1
         have hzUb:=(Finset.mem_inter.mp hz).2
         have hzS2 : z∈insert (op d x y) U2:=by rw [hUb2];exact Finset.mem_insert_of_mem hzUb
         have hz_ne_g : z≠op d x y:=fun e => zI hb (zv hq2) hmin1.2 (zq _ _ (by
           rw [← e]
           have h1 : z∈insert a U:=hStS hzSt
           simp only [Finset.mem_insert] at h1
           have : z∈insert (a ^^^ m) U:=by
             rcases h1 with hza | h1
             · exfalso
               have ha_not_S2 : op d x y≠a:=fun e' => by
                 apply hmin.2 (k0 + 1) (by omega)
                 refine Or.inr (Or.inl ⟨0,rfl,a,zq _ _ (by simp),zf (zQ (zv hq2)) le_rfl le_rfl fun w hw => ?_⟩)
                 simp only [Finset.mem_coe,Finset.mem_insert] at hw
                 rcases hw with rfl | hw
                 · rw [e'];exact Or.inr (zq _ _ (by simp))
                 · have h3 : w∈insert (a ^^^ m) U:=by rw [hS1];simp [hw]
                   simp only [Finset.mem_insert] at h3
                   rcases h3 with rfl | h3
                   · exact Or.inl rfl
                   · exact Or.inr (zq _ _ (by simp [h3]))
               exact ha_not_S2 (e.symm.trans hza)
             · exact Finset.mem_insert_of_mem h1
           simpa using this))
         have hzU2 : z∈U2:=(Finset.mem_insert.mp hzS2).resolve_left hz_ne_g
         have hzS1 : z∈insert (a ^^^ m) U:=by rw [hS1];simp [hzU2]
         exact Finset.mem_inter.mpr ⟨(hmem_st hzS1).mpr hzSt,hzU2⟩
       refine Or.inl ⟨k0 + 1,d,x,y,Up,rfl,hxy,hSp,hns',?_⟩
       rw [← hS2p]
       exact Or.inl ⟨0,rfl,a,Ub,hUb1,by rw [← hUb2];exact vG hSt_sub hq2⟩
     · omega
   · exact Bool.noConfusion hph
   · exact Or.inl ⟨k,d,a,b,U,rfl,hab,rfl,hns,hq1⟩
def st (n : Nat) (f : Nat → Bool) : Bool :=
 Nat.rec (motive:=fun _ => Bool) (f 0) (fun k _ => f (Nat.succ k)) n
theorem ze (n : Nat) (f : Nat → Bool) : st n f=f n:=by cases n <;> rfl
theorem bR (c e t : Bool) : (Bool.rec (motive:=fun _ => Bool) e t c : Bool)=bif c then t else e:=by cases c <;> rfl
theorem nl (a b : Nat) : Nat.land a b=a &&& b:=rfl
theorem no (a b : Nat) : Nat.lor a b=a ||| b:=rfl
theorem nx (a b : Nat) : Nat.xor a b=a ^^^ b:=rfl
theorem rh (a b : Nat) : Nat.sub a b=a - b:=rfl
theorem rQ (a b : Nat) : Nat.add a b=a + b:=rfl
def yw (AA : Nat) (s : Nat × Nat) : Bool :=
 decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1)=2 ^ s.2 + AA % 2 ^ s.1) &&
 !AA.testBit s.1 && !AA.testBit s.2
def zz (L : List (Nat × Nat)) : Nat:=L.foldr (fun s x => 2 ^ s.2 ||| x) 0
theorem uG {L : List (Nat × Nat)} {h : Nat} (hh : (zz L).testBit h=true) : ∃ s∈L,s.2=h:=by
 induction L with
 | nil => simp [zz] at hh
 | cons s L ih =>
   change (2 ^ s.2 ||| zz L).testBit h=true at hh
   rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at hh
   rcases hh with hh | hh
   · exact ⟨s,by simp,by simpa using hh⟩
   · obtain ⟨s',hs',e⟩:=ih hh;exact ⟨s',by simp [hs'],e⟩
theorem ku {u A p h : Nat} (hp : p < h) (hA : A % 2 ^ h + 2 ^ (p + 1)=2 ^ h + A % 2 ^ p) (hAh : A.testBit h=false)
 (huh : u.testBit h=false) (hup : u.testBit p=false) (hs : (u + A).testBit h=true) :
 ∃ i,p < i∧i < h∧u.testBit i=true:=by
 by_contra hno
 push Not at hno
 have e1 : u % 2 ^ h=u % 2 ^ p:=by
   apply Nat.eq_of_testBit_eq;intro i
   simp only [Nat.testBit_mod_two_pow];by_cases h1 : i < p
   · simp [h1,show i < h by omega]
   · by_cases h2 : i < h
     · rcases Nat.lt_or_ge p i with h3 | h3
       · simp [h1,hno i h3 h2]
       · obtain rfl : i=p:=by omega
         simp [hup]
     · simp [h1,h2]
 have l1:=Nat.mod_lt u (Nat.two_pow_pos p)
 have l2:=Nat.mod_lt A (Nat.two_pow_pos p)
 have hlt : u % 2 ^ h + A % 2 ^ h < 2 ^ h:=by rw [e1];have:=Nat.pow_succ 2 p;omega
 have e2 : (u + A).testBit h=(u / 2 ^ h + A / 2 ^ h).testBit 0:=by
   have : u + A=2 ^ h * (u / 2 ^ h + A / 2 ^ h) + (u % 2 ^ h + A % 2 ^ h):=by
     have a1:=Nat.div_add_mod u (2 ^ h);have a2:=Nat.div_add_mod A (2 ^ h)
     rw [Nat.mul_add];omega
   rw [this,Nat.testBit_two_pow_mul_add _ hlt];simp
 have b1 : (u / 2 ^ h).testBit 0=false:=by rw [← huh,Nat.testBit_div_two_pow];simp
 have b2 : (A / 2 ^ h).testBit 0=false:=by rw [← hAh,Nat.testBit_div_two_pow];simp
 rw [e2] at hs;simp [Nat.testBit_zero] at hs b1 b2;omega
def rR (L : List (Nat × Nat)) (i j : Nat) : Prop := ∃ s∈L,s.1 < i∧i < s.2∧s.1 < j∧j < s.2
def um (segsX segsY : List (Nat × Nat)) (NN AA : Nat) (w : Nat × Nat) : Prop :=
 (w.1 &&& AA=w.1∧w.2 &&& AA=w.2) ∧
 (∀ i j,rR segsX i j → AA.testBit i=true → AA.testBit j=true → w.1.testBit i=w.1.testBit j) ∧
 (∀ i j,rR segsY i j → AA.testBit i=true → AA.testBit j=true → w.2.testBit i=w.2.testBit j)
def vS (AA v : Nat) (s : Nat × Nat) : Bool :=
 (List.range (s.2 - s.1 - 1)).all (fun d =>
   let i:=s.1 + 1 + d
   !AA.testBit i || (v.testBit i == v.testBit (s.1 + 1)))
def uH (AA : Nat) (segsX segsY : List (Nat × Nat)) (w : Nat × Nat) : Bool :=
 Nat.beq (Nat.land w.1 AA) w.1 && Nat.beq (Nat.land w.2 AA) w.2 &&
 segsX.all (vS AA w.1) && segsY.all (vS AA w.2)
theorem vD {AA v : Nat} {s : Nat × Nat} (h : vS AA v s=true)
 {i j : Nat} (hi1 : s.1 < i) (hi2 : i < s.2) (hj1 : s.1 < j) (hj2 : j < s.2)
 (hAi : AA.testBit i=true) (hAj : AA.testBit j=true) : v.testBit i=v.testBit j:=by
 simp only [vS,List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at h
 have h1:=(h (i - (s.1 + 1)) (by omega)).resolve_left (by rw [show s.1 + 1 + (i - (s.1 + 1))=i by omega,hAi];simp)
 have h2:=(h (j - (s.1 + 1)) (by omega)).resolve_left (by rw [show s.1 + 1 + (j - (s.1 + 1))=j by omega,hAj];simp)
 rw [show s.1 + 1 + (i - (s.1 + 1))=i by omega] at h1
 rw [show s.1 + 1 + (j - (s.1 + 1))=j by omega] at h2
 exact h1.trans h2.symm
theorem uX {NN AA : Nat} {segsX segsY : List (Nat × Nat)} {w : Nat × Nat}
 (h : uH AA segsX segsY w=true) : um segsX segsY NN AA w:=by
 simp only [uH,Bool.and_eq_true,List.all_eq_true] at h;refine ⟨⟨Nat.eq_of_beq_eq_true h.1.1.1,Nat.eq_of_beq_eq_true h.1.1.2⟩,?_,?_⟩
 · intro i j ⟨s,hs,a1,a2,b1,b2⟩ hAi hAj;exact vD (h.1.2 s hs) a1 a2 b1 b2 hAi hAj
 · intro i j ⟨s,hs,a1,a2,b1,b2⟩ hAi hAj;exact vD (h.2 s hs) a1 a2 b1 b2 hAi hAj
theorem rA {segsX segsY : List (Nat × Nat)} {NN AA : Nat} {a b : Nat × Nat}
 (ha : um segsX segsY NN AA a) (hb : um segsX segsY NN AA b) :
 um segsX segsY NN AA (a.1 &&& b.1,a.2 &&& b.2):=by
 refine ⟨⟨by rw [Nat.and_assoc,hb.1.1],by rw [Nat.and_assoc,hb.1.2]⟩,?_,?_⟩
 · intro i j hs hAi hAj;simp only [Nat.testBit_and,ha.2.1 i j hs hAi hAj,hb.2.1 i j hs hAi hAj]
 · intro i j hs hAi hAj;simp only [Nat.testBit_and,ha.2.2 i j hs hAi hAj,hb.2.2 i j hs hAi hAj]
theorem rS {segsX segsY : List (Nat × Nat)} {NN AA : Nat} {a b : Nat × Nat}
 (ha : um segsX segsY NN AA a) (hb : um segsX segsY NN AA b) :
 um segsX segsY NN AA (a.1 ||| b.1,a.2 ||| b.2):=by
 refine ⟨⟨by rw [Nat.and_or_distrib_right,ha.1.1,hb.1.1],by rw [Nat.and_or_distrib_right,ha.1.2,hb.1.2]⟩,?_,?_⟩
 · intro i j hs hAi hAj;simp only [Nat.testBit_or,ha.2.1 i j hs hAi hAj,hb.2.1 i j hs hAi hAj]
 · intro i j hs hAi hAj;simp only [Nat.testBit_or,ha.2.2 i j hs hAi hAj,hb.2.2 i j hs hAi hAj]
theorem rB {segsX segsY : List (Nat × Nat)} {NN AA : Nat} {a : Nat × Nat}
 (ha : um segsX segsY NN AA a) :
 um segsX segsY NN AA (a.1 ^^^ AA,a.2 ^^^ AA):=by
 refine ⟨⟨by rw [vd (Nat.and_self AA),ha.1.1],by rw [vd (Nat.and_self AA),ha.1.2]⟩,?_,?_⟩
 · intro i j hs hAi hAj;simp only [Nat.testBit_xor,ha.2.1 i j hs hAi hAj,hAi,hAj]
 · intro i j hs hAi hAj;simp only [Nat.testBit_xor,ha.2.2 i j hs hAi hAj,hAi,hAj]
theorem zE {AA : Nat} {L : List (Nat × Nat)} (hL : L.all (yw AA)=true) {u : Nat}
 (hu : ∀ i,u.testBit i=true → AA.testBit i=true) {s : Nat × Nat} (hs : s∈L)
 (hb : (u + AA).testBit s.2=true) : ∃ i,s.1 < i∧i < s.2∧u.testBit i=true:=by
 have h:=List.all_eq_true.mp hL s hs
 simp only [yw,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h;refine ku h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
 · by_contra hc;have:=hu _ (by simpa using hc);rw [h.2] at this;simp at this
 · by_contra hc;have:=hu _ (by simpa using hc);rw [h.1.2] at this;simp at this
def un (HX HY f e : Nat) : Bool :=
 Bool.rec (motive:=fun _ => Bool)
 (Bool.rec (motive:=fun _ => Bool) true false (Nat.beq (Nat.land (Nat.land f e) HY) 0))
 false (Nat.beq (Nat.land (Nat.land f e) HX) 0)
def mw (HX HY : Nat) (f e : Nat × Nat) : Bool :=
 Bool.rec (motive:=fun _ => Bool)
 (Bool.rec (motive:=fun _ => Bool)
 (Bool.rec (motive:=fun _ => Bool)
 (un HX HY f.2 e.2) true (un HX HY f.2 e.1))
 true (un HX HY f.1 e.2))
 true (un HX HY f.1 e.1)
def zO {α : Type} (edge : α → α → Bool) (f : α) (m : List α) : Bool :=
 List.rec (motive:=fun _ => Bool) false (fun e _ ih => Bool.rec (motive:=fun _ => Bool) ih true (edge f e)) m
theorem uI {HX HY : Nat} {segsX segsY : List (Nat × Nat)} (hX : HX=zz segsX) (hY : HY=zz segsY)
   {f e : Nat} (h : un HX HY f e=true) :
   (∃ s∈segsX,f.testBit s.2=true∧e.testBit s.2=true) ∧
   (∃ s∈segsY,f.testBit s.2=true∧e.testBit s.2=true):=by
 have aux : ∀ H,Nat.beq (Nat.land (Nat.land f e) H) 0=false → ∃ i,f.testBit i=true∧e.testBit i=true∧H.testBit i=true:=by
   intro H hH
   have hne : (f &&& e &&& H)≠0:=fun h0 => by rw [nl,nl,h0] at hH;simp at hH
   obtain ⟨i,hi⟩:=Nat.exists_testBit_of_ne_zero hne
   simp at hi;exact ⟨i,hi.1.1,hi.1.2,hi.2⟩
 simp only [un,bR] at h
 cases h1 : Nat.beq (Nat.land (Nat.land f e) HX) 0 with
 | true => rw [h1] at h;simp at h
 | false =>
   cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
   | true => rw [h1,h2] at h;simp at h
   | false =>
     obtain ⟨i,a1,a2,a3⟩:=aux _ h1
     obtain ⟨j,b1,b2,b3⟩:=aux _ h2
     rw [hX] at a3;rw [hY] at b3
     obtain ⟨s,hs,rfl⟩:=uG a3
     obtain ⟨s',hs',rfl⟩:=uG b3
     exact ⟨⟨s,hs,a1,a2⟩,⟨s',hs',b1,b2⟩⟩
theorem uk {α : Type} {edge : α → α → Bool} {f : α} {m : List α} (h : ∀ e∈m,edge f e=false) :
   zO edge f m=false:=by
 induction m with
 | nil => rfl
 | cons e m ih =>
   change (Bool.rec (motive:=fun _ => Bool) (zO edge f m) true (edge f e) : Bool)=false
   rw [bR,h e (by simp),ih (fun x hx => h x (by simp [hx]))];rfl
theorem uJ {α : Type} {edge : α → α → Bool} {f : α} {m : List α} (h : zO edge f m=true) :
 ∃ e∈m,edge f e=true:=by
 by_contra hc;push Not at hc
 rw [uk fun e he => by simpa using hc e he] at h;simp at h
def zi (AA : Nat) (a : Nat × Nat) : Nat:=Nat.land a.1 (Nat.xor a.2 AA)
def yc (AA : Nat) (a : Nat × Nat) : Nat:=Nat.land (Nat.xor a.1 AA) a.2
def rC (a : Nat × Nat) : Nat:=Nat.xor a.1 a.2
def uo (isNot : Bool) (AA : Nat) (a : Nat × Nat) : Nat :=
 Bool.rec (motive:=fun _ => Nat) (zi AA a) (rC a) isNot
theorem zL {NN AA : Nat} (hA : AA < 2 ^ NN) (isNot : Bool) {a : Nat × Nat}
 (ha1 : a.1 &&& AA=a.1) (ha2 : a.2 &&& AA=a.2) (i : Nat) :
 (uo isNot AA a).testBit i=(AA.testBit i && zy NN isNot (za NN a) i):=by
 have h1lt : a.1 < 2 ^ NN:=zh hA ha1
 by_cases hAi : AA.testBit i=true
 · have hi : i < NN:=by
     by_contra hge
     have hge' : NN ≤ i:=by omega
     have:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) hge'))
     rw [this] at hAi;exact Bool.noConfusion hAi
   cases isNot
   · simp only [uo,zi,nl,nx,Nat.testBit_and,Nat.testBit_xor,hAi,Bool.true_and,zy,Bool.cond_false,
       zt NN a h1lt hi,zp NN a h1lt i]
     cases a.1.testBit i <;> cases a.2.testBit i <;> rfl
   · simp only [uo,rC,nx,Nat.testBit_xor,hAi,Bool.true_and,zy,Bool.cond_true,
       zt NN a h1lt hi,zp NN a h1lt i]
 · simp only [Bool.not_eq_true] at hAi
   have hb1 : a.1.testBit i=false:=by
     have:=congrArg (fun z => z.testBit i) ha1;simp [hAi] at this;exact this
   have hb2 : a.2.testBit i=false:=by
     have:=congrArg (fun z => z.testBit i) ha2;simp [hAi] at this;exact this
   cases isNot <;> simp [uo,zi,rC,nl,nx,hb1,hb2,hAi]
theorem mR {NN AA : Nat} (hA : AA < 2 ^ NN) {a : Nat × Nat}
 (ha1 : a.1 &&& AA=a.1) (ha2 : a.2 &&& AA=a.2) (i : Nat) :
 (yc AA a).testBit i=(AA.testBit i && !(za NN a).testBit i && (za NN a).testBit (NN + i)):=by
 have h1lt : a.1 < 2 ^ NN:=zh hA ha1
 by_cases hAi : AA.testBit i=true
 · have hi : i < NN:=by
     by_contra hge
     have:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) (by omega : NN ≤ i)))
     rw [this] at hAi;exact Bool.noConfusion hAi
   simp only [yc,nl,nx,Nat.testBit_and,Nat.testBit_xor,hAi,Bool.true_and,
     zt NN a h1lt hi,zp NN a h1lt i]
   cases a.1.testBit i <;> cases a.2.testBit i <;> rfl
 · simp only [Bool.not_eq_true] at hAi
   have hb2 : a.2.testBit i=false:=by
     have:=congrArg (fun z => z.testBit i) ha2;simp [hAi] at this;exact this
   simp [yc,nl,nx,hb2,hAi]
def vH (ws : List ((Nat × Nat) × Nat)) : Nat :=
 List.rec (motive:=fun _ => Nat) 0 (fun w _ ih => Nat.lor w.2 ih) ws
def zo (ws : List ((Nat × Nat) × Nat)) : Nat :=
 List.rec (motive:=fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land w.2 (vH t)) ih) ws
theorem uK (i : Nat) (ws : List ((Nat × Nat) × Nat)) :
   (vH ws).testBit i=true ↔ ∃ w∈ws,w.2.testBit i=true:=by
 induction ws with
 | nil => simp [vH]
 | cons w t ih => change (Nat.lor w.2 (vH t)).testBit i=true ↔ _;simp [no,ih]
theorem mS (i : Nat) (ws : List ((Nat × Nat) × Nat)) (h : (zo ws).testBit i=false) :
   ws.Pairwise (fun a b => ¬ (a.2.testBit i=true∧b.2.testBit i=true)):=by
 induction ws with
 | nil => simp
 | cons w t ih =>
   change (Nat.lor (Nat.land w.2 (vH t)) (zo t)).testBit i=false at h;simp only [no,nl,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_false_iff] at h
   refine List.pairwise_cons.mpr ⟨fun w' hw' ⟨h1,h2⟩ => ?_,ih h.2⟩
   have:=(uK i t).mpr ⟨w',hw',h2⟩
   simp [h1,this] at h
def yd (NN AA : Nat) (segsX segsY : List (Nat × Nat)) (isNot : Bool)
 (ws : List ((Nat × Nat) × Nat)) (S : Finset Nat) : Prop :=
 (ws.map (fun p => za NN p.1)).Nodup ∧
 (ws.map (fun p => za NN p.1)).toFinset=S ∧
 (∀ p∈ws,um segsX segsY NN AA p.1∧p.2=uo isNot AA p.1)
theorem zw {NN AA : Nat} {segsX segsY : List (Nat × Nat)} {isNot : Bool}
 {ws : List ((Nat × Nat) × Nat)} {S : Finset Nat} (h : yd NN AA segsX segsY isNot ws S) :
 S.card=ws.length:=by
 rw [← h.2.1,List.toFinset_card_of_nodup h.1,List.length_map]
theorem zd {NN AA : Nat} {segsX segsY : List (Nat × Nat)} {isNot : Bool}
 {ws : List ((Nat × Nat) × Nat)} {S : Finset Nat} (h : yd NN AA segsX segsY isNot ws S) {x : Nat} :
 x∈S ↔ ∃ p∈ws,za NN p.1=x:=by
 rw [← h.2.1];simp
theorem zn {NN AA : Nat} (hA : AA < 2 ^ NN) {i : Nat} (hAi : AA.testBit i=true) :
 Lg NN (za NN (AA,AA)) AA i:=by
 have hi : i < NN:=by
   by_contra hge
   have hge' : NN ≤ i:=by omega
   have:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) hge'))
   rw [this] at hAi;exact Bool.noConfusion hAi
 refine ⟨?_,?_,hAi,?_⟩
 · rw [zt NN (AA,AA) hA hi];exact hAi
 · rw [zp NN (AA,AA) hA i];exact hAi
 · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) (by omega : NN ≤ NN + i)))
theorem ye {NN AA : Nat} {segsX segsY : List (Nat × Nat)} {isNot : Bool}
 (hA : AA < 2 ^ NN) {ws : List ((Nat × Nat) × Nat)} {S : Finset Nat}
 (hr : yd NN AA segsX segsY isNot ws S) {p : (Nat × Nat) × Nat} (hp : p∈ws) {i : Nat}
 (hu : (p.2 &&& (AA ^^^ zo ws)).testBit i=true) :
 AA.testBit i=true∧Uq NN isNot S (za NN p.1) i:=by
 simp only [Nat.testBit_and,Nat.testBit_xor,Bool.and_eq_true] at hu
 have hpg:=hr.2.2 p hp
 rw [hpg.2,zL hA isNot hpg.1.1.1 hpg.1.1.2] at hu;simp only [Bool.and_eq_true] at hu
 have hAi : AA.testBit i=true:=hu.1.1
 have ht : (zo ws).testBit i=false:=by simpa [hAi] using hu.2
 refine ⟨hAi,hu.1.2,fun c hc hne => ?_⟩
 obtain ⟨q,hq,rfl⟩:=(zd hr).mp hc
 have hpw:=mS i ws ht
 have hsym : Std.Symm (fun a b : (Nat × Nat) × Nat => ¬ (a.2.testBit i=true∧b.2.testBit i=true)) :=
   ⟨fun a b h h' => h ⟨h'.2,h'.1⟩⟩
 have hpq : p≠q:=fun e => hne (by rw [e])
 have hnot:=hpw.forall hp hq hpq
 have hqg:=hr.2.2 q hq
 rw [hpg.2,zL hA isNot hpg.1.1.1 hpg.1.1.2,hqg.2,zL hA isNot hqg.1.1.1 hqg.1.1.2] at hnot;simp only [hAi,Bool.true_and,hu.1.2,true_and,Bool.not_eq_true] at hnot;exact hnot
def zA (AA HX HY o : Nat) (ws : List ((Nat × Nat) × Nat)) : List Nat → Bool :=
 List.rec (motive:=fun _ => List Nat → Bool) (fun _ => false)
 (fun w _ ih m =>
 st (Nat.add (Nat.land w.2 o) AA) (fun f =>
 Bool.rec (motive:=fun _ => Bool) (ih (f :: m)) true (zO (un HX HY) f m))) ws
def zS (AA o : Nat) (ws : List ((Nat × Nat) × Nat)) : Bool :=
 List.rec (motive:=fun _ => Bool) false
 (fun w _ ih =>
 st (Nat.land w.2 o) (fun u =>
 st (Nat.land u (zi AA w.1)) (fun up =>
 Bool.rec (motive:=fun _ => Bool)
 (Bool.rec (motive:=fun _ => Bool) true ih (Nat.beq up u))
 ih (Nat.beq up 0)))) ws
def vI {α : Type} (x y : List α) : List α :=
 List.rec (motive:=fun _ => List α) y (fun e _ ih => e :: ih) x
def zF {α : Type} (edge : α → α → Bool) (k : List (List α × List α) → Bool) (f : α)
 (cs : List (List α × List α)) : List α → List α → List (List α × List α) → Bool :=
 List.rec (motive:=fun _ => List α → List α → List (List α × List α) → Bool)
 (fun S O R => k ((S,O) :: R))
 (fun c _ ih S O R =>
 Bool.rec (motive:=fun _ => Bool)
 (Bool.rec (motive:=fun _ => Bool) (ih S O (c :: R)) (ih (vI c.1 S) (vI c.2 O) R) (zO edge f c.2))
 (Bool.rec (motive:=fun _ => Bool) (ih (vI c.2 S) (vI c.1 O) R) true (zO edge f c.2))
 (zO edge f c.1)) cs
def zW (AA HX HY o : Nat) (ws : List ((Nat × Nat) × Nat)) : List (List Nat × List Nat) → Bool :=
 List.rec (motive:=fun _ => List (List Nat × List Nat) → Bool) (fun _ => false)
 (fun w _ ih cs =>
 st (Nat.add (Nat.land w.2 o) AA) (fun f =>
 zF (un HX HY) ih f cs [f] [] [])) ws
def zX (AA HX HY o : Nat) (ws : List ((Nat × Nat) × Nat)) : List (List (Nat × Nat) × List (Nat × Nat)) → Bool :=
 List.rec (motive:=fun _ => List (List (Nat × Nat) × List (Nat × Nat)) → Bool) (fun _ => false)
 (fun w _ ih cs =>
 st (Nat.add (Nat.land (zi AA w.1) o) AA) (fun fp =>
 st (Nat.add (Nat.land (yc AA w.1) o) AA) (fun fn =>
 zF (mw HX HY) ih (fp,fn) cs [(fp,fn)] [] []))) ws
def rD (AA HX HY : Nat) (isNot : Bool) (ex : Nat) (ws : List ((Nat × Nat) × Nat)) : Bool :=
 Nat.rec (motive:=fun _ => Bool)
 (st (Nat.xor AA (zo ws)) (fun o =>
 Bool.rec (motive:=fun _ => Bool)
 (zA AA HX HY o ws [])
 (Bool.rec (motive:=fun _ => Bool) (zA AA HX HY o ws []) true (zS AA o ws))
 isNot))
 (fun ex' _ =>
 Nat.rec (motive:=fun _ => Bool)
 (st (Nat.xor AA (zo ws)) (fun o =>
 Bool.rec (motive:=fun _ => Bool) (zW AA HX HY o ws []) (zX AA HX HY o ws []) isNot))
 (fun _ _ => false) ex')
 ex
theorem ur {AA HX HY o : Nat} {ws : List ((Nat × Nat) × Nat)} :
   ∀ {m : List Nat},ws.Pairwise (fun a b => un HX HY ((b.2 &&& o) + AA) ((a.2 &&& o) + AA)=false) →
     (∀ w∈ws,∀ e∈m,un HX HY ((w.2 &&& o) + AA) e=false) → zA AA HX HY o ws m=false:=by
 induction ws with
 | nil => intros;rfl
 | cons w t ih =>
   intro m hp hm
   change st (Nat.add (Nat.land w.2 o) AA) (fun f => Bool.rec (motive:=fun _ => Bool) (zA AA HX HY o t (f :: m)) true (zO (un HX HY) f m))=false
   rw [List.pairwise_cons] at hp
   rw [ze,bR,nl,show Nat.add (w.2 &&& o) AA=(w.2 &&& o) + AA from rfl,uk (hm w (by simp)),Bool.cond_false]
   refine ih hp.2 fun w' hw' e he => ?_
   simp at he
   rcases he with rfl | he
   · exact hp.1 w' hw'
   · exact hm w' (by simp [hw']) e he
theorem uL {AA o : Nat} {ws : List ((Nat × Nat) × Nat)}
   (h : ∀ w∈ws,(w.2 &&& o) &&& zi AA w.1=0∨(w.2 &&& o) &&& zi AA w.1=w.2 &&& o) :
   zS AA o ws=false:=by
 induction ws with
 | nil => rfl
 | cons w t ih =>
   change st (Nat.land w.2 o) (fun u => st (Nat.land u (zi AA w.1)) (fun up =>
     Bool.rec (motive:=fun _ => Bool)
       (Bool.rec (motive:=fun _ => Bool) true (zS AA o t) (Nat.beq up u))
       (zS AA o t) (Nat.beq up 0)))=false
   rw [ze,ze,bR,bR]
   have hih:=ih (fun x hx => h x (by simp [hx]))
   rcases h w (by simp) with h0 | he
   · rw [nl,nl,h0,Nat.beq_refl];exact hih
   · rw [nl,nl,he,Nat.beq_refl];cases Nat.beq (w.2 &&& o) 0 <;> exact hih
theorem vT {α : Type} {x y : List α} {e : α} : e∈vI x y ↔ e∈x∨e∈y:=by
 induction x with
 | nil => simp [vI]
 | cons a x ih => change e∈a :: vI x y ↔ _;simp only [List.mem_cons,ih,or_assoc]
def ri {α : Type} (NN : Nat) (F : (Nat × Nat) × Nat → α) (r : List ((Nat × Nat) × Nat)) (col : Nat → Nat)
 (c : List α × List α) : Prop :=
 ∃ κ ≤ 1,(∀ e∈c.1,∃ w∈r,F w=e∧col (za NN w.1) = κ) ∧
 ∀ e∈c.2,∃ w∈r,F w=e∧col (za NN w.1)=1 - κ
theorem vU {α : Type} {NN : Nat} {edge : α → α → Bool} {F : (Nat × Nat) × Nat → α}
   {r : List ((Nat × Nat) × Nat)} {col : Nat → Nat} {k : List (List α × List α) → Bool}
   {w : (Nat × Nat) × Nat} (hw1 : col (za NN w.1) ≤ 1)
   (hh : ∀ w'∈r,edge (F w) (F w')=true → col (za NN w.1)≠col (za NN w'.1))
   (hk : ∀ cs,(∀ c∈cs,ri NN F (w :: r) col c) → k cs=false) :
   ∀ (cs : List (List α × List α)) (S O : List α) (Q : List (List α × List α)),
   (∀ c∈cs,ri NN F r col c) → (∀ c∈Q,ri NN F (w :: r) col c) →
   (∀ e∈S,∃ w'∈w :: r,F w'=e∧col (za NN w'.1)=col (za NN w.1)) →
   (∀ e∈O,∃ w'∈w :: r,F w'=e∧col (za NN w'.1)=1 - col (za NN w.1)) →
   zF edge k (F w) cs S O Q=false:=by
 intro cs
 induction cs with
 | nil =>
   intro S O Q _ hQ hS hO
   refine hk _ fun c hc => ?_
   simp only [List.mem_cons] at hc
   rcases hc with rfl | hc
   · exact ⟨col (za NN w.1),hw1,hS,hO⟩
   · exact hQ c hc
 | cons c cs ih =>
   intro S O Q hcs hQ hS hO
   have hc:=hcs c (by simp)
   have hcs' : ∀ c'∈cs,ri NN F r col c':=fun c' h => hcs c' (by simp [h])
   obtain ⟨κ,hκ,ha,hb⟩:=hc
   have e : zF edge k (F w) (c :: cs) S O Q =
       bif zO edge (F w) c.1 then (bif zO edge (F w) c.2 then true else zF edge k (F w) cs (vI c.2 S) (vI c.1 O) Q)
       else (bif zO edge (F w) c.2 then zF edge k (F w) cs (vI c.1 S) (vI c.2 O) Q else zF edge k (F w) cs S O (c :: Q)):=by
     change (Bool.rec (motive:=fun _ => Bool)
       (Bool.rec (motive:=fun _ => Bool) (zF edge k (F w) cs S O (c :: Q)) (zF edge k (F w) cs (vI c.1 S) (vI c.2 O) Q) (zO edge (F w) c.2))
       (Bool.rec (motive:=fun _ => Bool) (zF edge k (F w) cs (vI c.2 S) (vI c.1 O) Q) true (zO edge (F w) c.2)) (zO edge (F w) c.1) : Bool)=_
     rw [bR,bR,bR]
   rw [e]
   have hA : zO edge (F w) c.1=true → κ = 1 - col (za NN w.1):=by
     intro h;obtain ⟨x,hx,hhx⟩:=uJ h;obtain ⟨w',hw',e1,e2⟩:=ha x hx
     have:=hh w' hw' (by rw [e1];exact hhx);omega
   have hB : zO edge (F w) c.2=true → κ = col (za NN w.1):=by
     intro h;obtain ⟨x,hx,hhx⟩:=uJ h;obtain ⟨w',hw',e1,e2⟩:=hb x hx
     have:=hh w' hw' (by rw [e1];exact hhx);omega
   have up : ∀ {κ' : Nat} {L : List α},(∀ e∈L,∃ w'∈r,F w'=e∧col (za NN w'.1) = κ') →
       ∀ e∈L,∃ w'∈w :: r,F w'=e∧col (za NN w'.1) = κ':=by
     intro κ' L h e he;obtain ⟨w',h1,h2⟩:=h e he;exact ⟨w',by simp [h1],h2⟩
   cases h1 : zO edge (F w) c.1 with
   | true =>
     have k1:=hA h1
     cases h2 : zO edge (F w) c.2 with
     | true => have k2:=hB h2;omega
     | false =>
       simp only [Bool.cond_true,Bool.cond_false];refine ih _ _ _ hcs' hQ ?_ ?_
       · intro e he;rcases vT.mp he with h | h
         · obtain ⟨w',q1,q2,q3⟩:=up hb e h;exact ⟨w',q1,q2,by omega⟩
         · exact hS e h
       · intro e he;rcases vT.mp he with h | h
         · obtain ⟨w',q1,q2,q3⟩:=up ha e h;exact ⟨w',q1,q2,by omega⟩
         · exact hO e h
   | false =>
     cases h2 : zO edge (F w) c.2 with
     | true =>
       have k2:=hB h2
       simp only [Bool.cond_true,Bool.cond_false];refine ih _ _ _ hcs' hQ ?_ ?_
       · intro e he;rcases vT.mp he with h | h
         · obtain ⟨w',q1,q2,q3⟩:=up ha e h;exact ⟨w',q1,q2,by omega⟩
         · exact hS e h
       · intro e he;rcases vT.mp he with h | h
         · obtain ⟨w',q1,q2,q3⟩:=up hb e h;exact ⟨w',q1,q2,by omega⟩
         · exact hO e h
     | false =>
       simp only [Bool.cond_false];refine ih _ _ _ hcs' ?_ hS hO;intro c' hc';simp only [List.mem_cons] at hc'
       rcases hc' with rfl | hc'
       · exact ⟨κ,hκ,up ha,up hb⟩
       · exact hQ c' hc'
theorem uY {NN AA HX HY o : Nat} {col : Nat → Nat} :
   ∀ (v r : List ((Nat × Nat) × Nat)) (cs : List (List Nat × List Nat)),
   let F:=fun w : (Nat × Nat) × Nat => (w.2 &&& o) + AA
   (∀ w∈v,col (za NN w.1) ≤ 1) → (∀ c∈cs,ri NN F r col c) →
   (∀ w∈v,∀ w'∈r,un HX HY (F w) (F w')=true → col (za NN w.1)≠col (za NN w'.1)) →
   v.Pairwise (fun a b => un HX HY (F b) (F a)=true → col (za NN b.1)≠col (za NN a.1)) →
   zW AA HX HY o v cs=false:=by
 intro v
 induction v with
 | nil => intros;rfl
 | cons w v ih =>
   intro r cs F h1 h2 h3 h4;rw [List.pairwise_cons] at h4
   change st (Nat.add (Nat.land w.2 o) AA) (fun f => zF (un HX HY) (zW AA HX HY o v) f cs [f] [] [])=false
   rw [ze]
   refine vU (NN:=NN) (edge:=un HX HY) (F:=F) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
   · intro cs' hcs'
     refine ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs' ?_ h4.2
     intro x hx w' hw';simp only [List.mem_cons] at hw'
     rcases hw' with rfl | hw'
     · exact h4.1 x hx
     · exact h3 x (by simp [hx]) w' hw'
   · intro e he;simp only [List.mem_singleton] at he;exact ⟨w,by simp,he.symm,rfl⟩
theorem uZ {NN AA HX HY o : Nat} {col : Nat → Nat} :
   ∀ (v r : List ((Nat × Nat) × Nat)) (cs : List (List (Nat × Nat) × List (Nat × Nat))),
   let F:=fun w : (Nat × Nat) × Nat => ((zi AA w.1 &&& o) + AA,(yc AA w.1 &&& o) + AA)
   (∀ w∈v,col (za NN w.1) ≤ 1) → (∀ c∈cs,ri NN F r col c) →
   (∀ w∈v,∀ w'∈r,mw HX HY (F w) (F w')=true → col (za NN w.1)≠col (za NN w'.1)) →
   v.Pairwise (fun a b => mw HX HY (F b) (F a)=true → col (za NN b.1)≠col (za NN a.1)) →
   zX AA HX HY o v cs=false:=by
 intro v
 induction v with
 | nil => intros;rfl
 | cons w v ih =>
   intro r cs F h1 h2 h3 h4;rw [List.pairwise_cons] at h4
   change st (Nat.add (Nat.land (zi AA w.1) o) AA) (fun fp =>
     st (Nat.add (Nat.land (yc AA w.1) o) AA) (fun fn =>
       zF (mw HX HY) (zX AA HX HY o v) (fp,fn) cs [(fp,fn)] [] []))=false
   rw [ze,ze]
   refine vU (NN:=NN) (edge:=mw HX HY) (F:=F) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
   · intro cs' hcs'
     refine ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs' ?_ h4.2
     intro x hx w' hw';simp only [List.mem_cons] at hw'
     rcases hw' with rfl | hw'
     · exact h4.1 x hx
     · exact h3 x (by simp [hx]) w' hw'
   · intro e he;simp only [List.mem_singleton] at he;exact ⟨w,by simp,he.symm,rfl⟩
theorem vV {NN AA HX HY : Nat} {segsX segsY : List (Nat × Nat)}
   (hSX : segsX.all (yw AA)=true) (hSY : segsY.all (yw AA)=true)
   (hX : HX=zz segsX) (hY : HY=zz segsY) (hA : AA < 2 ^ NN)
   {k k' t ex : Nat} {ws : List ((Nat × Nat) × Nat)} {S : Finset Nat}
   (hr : yd NN AA segsX segsY (pos' t) ws S)
   (hm : vL (za NN (AA,AA)) AA k' t S) (hk : k' ≤ k) (hex : S.card + t + ex=k + 1) :
   rD AA HX HY (pos' t) ex ws=false:=by
 have hsz:=(yS hm).1
 have hcard:=zw hr
 have hGoodPack : ∀ {w : Nat},w∈S →
     (∀ i j,rR segsX i j → AA.testBit i=true → AA.testBit j=true → w.testBit i=w.testBit j) ∧
     (∀ i j,rR segsY i j → AA.testBit i=true → AA.testBit j=true → w.testBit (NN + i)=w.testBit (NN + j)):=by
   intro w hw
   obtain ⟨p,hp,rfl⟩:=(zd hr).mp hw
   have hg:=(hr.2.2 p hp).1
   have hlt:=zh hA hg.1.1
   constructor
   · intro i j hs hAi hAj
     have hi : i < NN:=by
       by_contra hge
       have:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) (by omega : NN ≤ i)))
       rw [this] at hAi;exact Bool.noConfusion hAi
     have hj : j < NN:=by
       by_contra hge
       have:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) (by omega : NN ≤ j)))
       rw [this] at hAj;exact Bool.noConfusion hAj
     rw [zt NN p.1 hlt hi,zt NN p.1 hlt hj];exact hg.2.1 i j hs hAi hAj
   · intro i j hs hAi hAj;rw [zp NN p.1 hlt i,zp NN p.1 hlt j];exact hg.2.2 i j hs hAi hAj
 cases ex with
 | zero =>
   change st (Nat.xor AA (zo ws)) (fun o =>
     Bool.rec (motive:=fun _ => Bool)
       (zA AA HX HY o ws [])
       (Bool.rec (motive:=fun _ => Bool) (zA AA HX HY o ws []) true (zS AA o ws))
       (pos' t))=false
   rw [ze,bR,nx]
   have hkt : S.card + t=k' + 1:=by omega
   have hrect : zA AA HX HY (AA ^^^ zo ws) ws []=false:=by
     refine ur ?_ (by simp)
     refine List.pairwise_iff_forall_sublist.mpr fun {a b} hab => ?_
     by_contra hh;rw [Bool.not_eq_false] at hh
     have ha : a∈ws:=hab.subset (by simp)
     have hb : b∈ws:=hab.subset (by simp)
     have hne : za NN a.1≠za NN b.1:=by
       have hnd:=hr.1.sublist (hab.map (fun p => za NN p.1))
       simp at hnd;exact hnd
     have huA : ∀ x∈ws,∀ i,(x.2 &&& (AA ^^^ zo ws)).testBit i=true → AA.testBit i=true:=by
       intro x hx i hi
       have hxg:=hr.2.2 x hx
       simp only [Nat.testBit_and,Bool.and_eq_true] at hi;rw [hxg.2,zL hA (pos' t) hxg.1.1.1 hxg.1.1.2] at hi
       exact (Bool.and_eq_true _ _ |>.mp hi.1).1
     obtain ⟨⟨s1,hs1,bx1,ax1⟩,⟨s2,hs2,by1,ay1⟩⟩:=uI hX hY hh
     obtain ⟨i1,a1,a2,a3⟩:=zE hSX (huA a ha) hs1 ax1
     obtain ⟨i2,b1,b2,b3⟩:=zE hSX (huA b hb) hs1 bx1
     obtain ⟨j1,c1,c2,c3⟩:=zE hSY (huA a ha) hs2 ay1
     obtain ⟨j2,d1,d2,d3⟩:=zE hSY (huA b hb) hs2 by1
     obtain ⟨l1,u1⟩:=ye hA hr ha a3
     obtain ⟨l2,u2⟩:=ye hA hr hb b3
     obtain ⟨l3,u3⟩:=ye hA hr ha c3
     obtain ⟨l4,u4⟩:=ye hA hr hb d3
     have haS:=(zd hr).mpr ⟨a,ha,rfl⟩
     have hbS:=(zd hr).mpr ⟨b,hb,rfl⟩
     have hr1 : ∀ w∈S,w.testBit i1=w.testBit i2:=fun w hw => (hGoodPack hw).1 i1 i2 ⟨s1,hs1,a1,a2,b1,b2⟩ l1 l2
     have hr2 : ∀ w∈S,w.testBit (NN + j1)=w.testBit (NN + j2):=fun w hw => (hGoodPack hw).2 j1 j2 ⟨s2,hs2,c1,c2,d1,d2⟩ l3 l4
     cases ht : pos' t
     · rw [ht] at u1 u2 u3 u4
       have ht0 : t=0:=by simp [pos'] at ht;exact ht
       subst ht0
       exact kr hm.1 hm.2 (by omega) (zn hA l1) (zn hA l2) (zn hA l3) (zn hA l4) haS hbS hne hr1 hr2 u1 u2 u3 u4
     · rw [ht] at u1 u2 u3 u4;exact ks hm.1 hm.2 hkt (zn hA l1) (zn hA l2) (zn hA l3) (zn hA l4) haS hbS hne hr1 hr2 u1 u2 u3 u4
   cases ht : pos' t
   · simp [hrect]
   · simp only [Bool.cond_true,bR]
     have hpol : zS AA (AA ^^^ zo ws) ws=false:=by
       refine uL fun w hw => ?_
       by_contra hne;push Not at hne
       obtain ⟨i,hi⟩:=Nat.exists_testBit_of_ne_zero hne.1
       have hdiff : ∃ j,((w.2 &&& (AA ^^^ zo ws)) &&& zi AA w.1).testBit j≠(w.2 &&& (AA ^^^ zo ws)).testBit j:=by
         by_contra hall;push Not at hall;exact hne.2 (Nat.eq_of_testBit_eq hall)
       obtain ⟨j,hj⟩:=hdiff
       have hwg:=hr.2.2 w hw
       have hi_u : (w.2 &&& (AA ^^^ zo ws)).testBit i=true:=by
         simp only [Nat.testBit_and,Bool.and_eq_true] at hi ⊢;exact hi.1
       have hi_m : (zi AA w.1).testBit i=true:=by
         simp only [Nat.testBit_and,Bool.and_eq_true] at hi;exact hi.2
       have hj_u : (w.2 &&& (AA ^^^ zo ws)).testBit j=true:=by
         cases hju : (w.2 &&& (AA ^^^ zo ws)).testBit j
         · simp [Nat.testBit_and,hju] at hj
         · rfl
       have hj_m : (zi AA w.1).testBit j=false:=by
         simp only [Nat.testBit_and,hj_u,Bool.true_and] at hj;simpa using hj
       obtain ⟨l1,u1⟩:=ye hA hr hw hi_u
       obtain ⟨l2,u2⟩:=ye hA hr hw hj_u
       rw [ht] at u1 u2
       have hp:=rW hm.1 hm.2 hkt (zn hA l1) (zn hA l2) ((zd hr).mpr ⟨w,hw,rfl⟩) u1 u2
       have hm1 : (zi AA w.1).testBit i=(AA.testBit i && zy NN false (za NN w.1) i) :=
         zL hA false hwg.1.1.1 hwg.1.1.2 i
       have hm2 : (zi AA w.1).testBit j=(AA.testBit j && zy NN false (za NN w.1) j) :=
         zL hA false hwg.1.1.1 hwg.1.1.2 j
       rw [hm1,l1,Bool.true_and] at hi_m;rw [hm2,l2,Bool.true_and] at hj_m
       have hbi : (za NN w.1).testBit i=true:=by
         unfold zy at hi_m;simp at hi_m;exact hi_m.1
       have hbj : (za NN w.1).testBit j=false:=by
         have h1:=u2.1;unfold zy at h1 hj_m;simp at h1 hj_m
         cases hbt : (za NN w.1).testBit j
         · rfl
         · cases hbt2 : (za NN w.1).testBit (NN + j) <;> simp [hbt,hbt2] at h1 hj_m
       rw [hbi,hbj] at hp;exact Bool.noConfusion hp
     rw [hpol,Bool.cond_false];exact hrect
 | succ ex' =>
   cases ex' with
   | succ _ => rfl
   | zero =>
     change st (Nat.xor AA (zo ws)) (fun o =>
       Bool.rec (motive:=fun _ => Bool) (zW AA HX HY o ws []) (zX AA HX HY o ws []) (pos' t))=false
     rw [ze,nx,bR]
     have he : pos' t=true∨t=0:=by cases t <;> simp [pos']
     obtain ⟨x,col,hx,hcol,hht⟩:=kt (N:=NN) (e:=pos' t) hm.1 hm.2 he
     have hx1 : x ≤ 1:=by omega
     cases ht : pos' t
     · rw [Bool.cond_false]
       refine uY (NN:=NN) (col:=col) ws [] [] (fun w hw => le_trans (hcol _ ((zd hr).mpr ⟨w,hw,rfl⟩)) hx1) (by simp) (by simp) ?_
       refine List.pairwise_iff_forall_sublist.mpr fun {a b} hab hh => ?_
       have ha : a∈ws:=hab.subset (by simp)
       have hb : b∈ws:=hab.subset (by simp)
       have hne : za NN b.1≠za NN a.1:=by
         have hnd:=hr.1.sublist (hab.map (fun p => za NN p.1))
         simp at hnd;exact Ne.symm hnd
       refine hht _ ((zd hr).mpr ⟨b,hb,rfl⟩) _ ((zd hr).mpr ⟨a,ha,rfl⟩) hne ?_
       rw [ht]
       have hu0 : ∀ x∈ws,∀ i,(x.2 &&& (AA ^^^ zo ws)).testBit i=true →
           AA.testBit i=true∧Uq NN false S (za NN x.1) i∧(za NN x.1).testBit i=true:=by
         intro x hx i hi
         obtain ⟨hAi,uq⟩:=ye hA hr hx hi
         rw [ht] at uq
         have hbit : (za NN x.1).testBit i=true:=by
           have:=uq.1;unfold zy at this;simp at this;exact this.1
         exact ⟨hAi,uq,hbit⟩
       obtain ⟨⟨s1,hs1,bx1,ax1⟩,⟨s2,hs2,by1,ay1⟩⟩:=uI hX hY hh
       obtain ⟨i1,a1,a2,a3⟩:=zE hSX (fun i hi => (hu0 b hb i hi).1) hs1 bx1
       obtain ⟨i2,b1,b2,b3⟩:=zE hSX (fun i hi => (hu0 a ha i hi).1) hs1 ax1
       obtain ⟨j1,c1,c2,c3⟩:=zE hSY (fun i hi => (hu0 b hb i hi).1) hs2 by1
       obtain ⟨j2,d1,d2,d3⟩:=zE hSY (fun i hi => (hu0 a ha i hi).1) hs2 ay1
       obtain ⟨l1,u1,p1⟩:=hu0 b hb i1 a3
       obtain ⟨l2,u2,p2⟩:=hu0 a ha i2 b3
       obtain ⟨l3,u3,p3⟩:=hu0 b hb j1 c3
       obtain ⟨l4,u4,p4⟩:=hu0 a ha j2 d3
       exact ⟨i1,i2,j1,j2,zn hA l1,zn hA l2,zn hA l3,zn hA l4,
         fun w hw => (hGoodPack hw).1 i1 i2 ⟨s1,hs1,a1,a2,b1,b2⟩ l1 l2,
         fun w hw => (hGoodPack hw).2 j1 j2 ⟨s2,hs2,c1,c2,d1,d2⟩ l3 l4,
         u1,u2,u3,u4,by rw [p1,p3],by rw [p2,p4]⟩
     · rw [Bool.cond_true]
       refine uZ (NN:=NN) (col:=col) ws [] [] (fun w hw => le_trans (hcol _ ((zd hr).mpr ⟨w,hw,rfl⟩)) hx1) (by simp) (by simp) ?_
       refine List.pairwise_iff_forall_sublist.mpr fun {a b} hab hh => ?_
       have ha : a∈ws:=hab.subset (by simp)
       have hb : b∈ws:=hab.subset (by simp)
       have hne : za NN b.1≠za NN a.1:=by
         have hnd:=hr.1.sublist (hab.map (fun p => za NN p.1))
         simp at hnd;exact Ne.symm hnd
       refine hht _ ((zd hr).mpr ⟨b,hb,rfl⟩) _ ((zd hr).mpr ⟨a,ha,rfl⟩) hne ?_
       rw [ht]
       have huPol : ∀ (pol : Bool),∀ x∈ws,∀ i,
           ((bif pol then zi AA x.1 else yc AA x.1) &&& (AA ^^^ zo ws)).testBit i=true →
           AA.testBit i=true∧Uq NN true S (za NN x.1) i∧(za NN x.1).testBit i=pol:=by
         intro pol x hx i hi
         have hxg:=hr.2.2 x hx
         simp only [Nat.testBit_and,Bool.and_eq_true] at hi
         cases pol
         · simp only [Bool.cond_false] at hi
           rw [mR hA hxg.1.1.1 hxg.1.1.2 i,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at hi
           have hAi:=hi.1.1.1
           have hbit : (za NN x.1).testBit i=false:=hi.1.1.2
           have hhi : (za NN x.1).testBit (NN + i)=true:=hi.1.2
           have hsb : zy NN true (za NN x.1) i=true:=by simp [zy,hbit,hhi]
           have hu1 : (x.2 &&& (AA ^^^ zo ws)).testBit i=true:=by
             rw [Nat.testBit_and,hxg.2,ht,zL hA true hxg.1.1.1 hxg.1.1.2 i];simp [hAi,hsb,hi.2]
           obtain ⟨_,uq⟩:=ye hA hr hx hu1
           rw [ht] at uq;exact ⟨hAi,uq,hbit⟩
         · simp only [Bool.cond_true] at hi
           have hmbit:=zL hA false hxg.1.1.1 hxg.1.1.2 i
           change (zi AA x.1).testBit i=_ at hmbit;rw [hmbit,Bool.and_eq_true] at hi
           have hAi:=hi.1.1
           have hsb : zy NN true (za NN x.1) i=true:=vv false hi.1.2
           have hu1 : (x.2 &&& (AA ^^^ zo ws)).testBit i=true:=by
             rw [Nat.testBit_and,hxg.2,ht,zL hA true hxg.1.1.1 hxg.1.1.2 i];simp [hAi,hsb,hi.2]
           obtain ⟨_,uq⟩:=ye hA hr hx hu1
           rw [ht] at uq
           have hbit : (za NN x.1).testBit i=true:=by
             have:=hi.1.2;unfold zy at this;simp at this;exact this.1
           exact ⟨hAi,uq,hbit⟩
       have mkHt : ∀ (pb pa : Bool),
           un HX HY (((bif pb then zi AA b.1 else yc AA b.1) &&& (AA ^^^ zo ws)) + AA)
                     (((bif pa then zi AA a.1 else yc AA a.1) &&& (AA ^^^ zo ws)) + AA)=true →
           Ht NN (za NN (AA,AA)) AA true S (za NN b.1) (za NN a.1):=by
         intro pb pa hhit
         obtain ⟨⟨s1,hs1,bx1,ax1⟩,⟨s2,hs2,by1,ay1⟩⟩:=uI hX hY hhit
         obtain ⟨i1,a1,a2,a3⟩:=zE hSX (fun i hi => (huPol pb b hb i hi).1) hs1 bx1
         obtain ⟨i2,b1,b2,b3⟩:=zE hSX (fun i hi => (huPol pa a ha i hi).1) hs1 ax1
         obtain ⟨j1,c1,c2,c3⟩:=zE hSY (fun i hi => (huPol pb b hb i hi).1) hs2 by1
         obtain ⟨j2,d1,d2,d3⟩:=zE hSY (fun i hi => (huPol pa a ha i hi).1) hs2 ay1
         obtain ⟨l1,u1,p1⟩:=huPol pb b hb i1 a3
         obtain ⟨l2,u2,p2⟩:=huPol pa a ha i2 b3
         obtain ⟨l3,u3,p3⟩:=huPol pb b hb j1 c3
         obtain ⟨l4,u4,p4⟩:=huPol pa a ha j2 d3
         exact ⟨i1,i2,j1,j2,zn hA l1,zn hA l2,zn hA l3,zn hA l4,
           fun w hw => (hGoodPack hw).1 i1 i2 ⟨s1,hs1,a1,a2,b1,b2⟩ l1 l2,
           fun w hw => (hGoodPack hw).2 j1 j2 ⟨s2,hs2,c1,c2,d1,d2⟩ l3 l4,
           u1,u2,u3,u4,by rw [p1,p3],by rw [p2,p4]⟩
       simp only [mw,bR] at hh
       cases h11 : un HX HY ((zi AA b.1 &&& (AA ^^^ zo ws)) + AA) ((zi AA a.1 &&& (AA ^^^ zo ws)) + AA)
       · rw [h11] at hh;simp only [Bool.cond_false] at hh
         cases h12 : un HX HY ((zi AA b.1 &&& (AA ^^^ zo ws)) + AA) ((yc AA a.1 &&& (AA ^^^ zo ws)) + AA)
         · rw [h12] at hh;simp only [Bool.cond_false] at hh
           cases h21 : un HX HY ((yc AA b.1 &&& (AA ^^^ zo ws)) + AA) ((zi AA a.1 &&& (AA ^^^ zo ws)) + AA)
           · rw [h21] at hh;simp only [Bool.cond_false] at hh;exact mkHt false false hh
           · exact mkHt false true h21
         · exact mkHt true false h12
       · exact mkHt true true h11
def us (n : Nat) : Bool:=Nat.rec (motive:=fun _ => Bool) false (fun _ _ => true) n
theorem mx (n : Nat) : us n=pos' n:=by cases n <;> simp [us,pos']
theorem yk {NN AA : Nat} {segsX segsY : List (Nat × Nat)} {isNot : Bool}
 (hA : AA < 2 ^ NN) {ws : List ((Nat × Nat) × Nat)} {S : Finset Nat}
 (hr : yd NN AA segsX segsY isNot ws S) {k t : Nat} (hl : zC (za NN (AA,AA)) AA k t S)
 (he : isNot=pos' t) : vH ws=AA:=by
 apply Nat.eq_of_testBit_eq;intro i
 cases hAi : AA.testBit i
 · rw [Bool.eq_false_iff];intro hc
   obtain ⟨p,hp,hpi⟩:=(uK i ws).mp hc
   have hpg:=hr.2.2 p hp
   rw [hpg.2,zL hA isNot hpg.1.1.1 hpg.1.1.2 i,hAi] at hpi;simp at hpi
 · obtain ⟨w,hw,hs⟩:=uy (zn hA hAi).1 (zn hA hAi).2.1 (zn hA hAi).2.2.1 (zn hA hAi).2.2.2 hl
   obtain ⟨p,hp,rfl⟩:=(zd hr).mp hw
   have hpg:=hr.2.2 p hp
   refine (uK i ws).mpr ⟨p,hp,?_⟩
   rw [hpg.2,zL hA isNot hpg.1.1.1 hpg.1.1.2 i,hAi,Bool.true_and,he];exact hs
theorem vf {NN AA : Nat} {segsX segsY : List (Nat × Nat)} {isNot : Bool}
 {xs ys : List ((Nat × Nat) × Nat)} {S : Finset Nat}
 (hp : xs.Perm ys) (hr : yd NN AA segsX segsY isNot ys S) :
 yd NN AA segsX segsY isNot xs S:=by
 refine ⟨(hp.map _).nodup_iff.mpr hr.1,?_,fun p hpm => hr.2.2 p (hp.subset hpm)⟩
 rw [← hr.2.1];ext z;simp [(hp.map _).mem_iff]
theorem my {NN AA : Nat} {segsX segsY : List (Nat × Nat)}
 {ws : List ((Nat × Nat) × Nat)} {S : Finset Nat}
 (hr : yd NN AA segsX segsY true ws S) :
 yd NN AA segsX segsY false (ws.map (fun p => (p.1,zi AA p.1))) S:=by
 refine ⟨by simpa [List.map_map,Function.comp_def] using hr.1,by simpa [List.map_map,Function.comp_def] using hr.2.1,?_⟩
 intro p hp;obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
 exact ⟨(hr.2.2 q hq).1,rfl⟩
def zg (ws : List W) : Nat :=
 List.rec (motive:=fun _ => Nat) 0 (fun w _ ih => Nat.lor w.1.2 ih) ws
def vy (ws : List W) : Nat :=
 List.rec (motive:=fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land w.1.2 (zg t)) ih) ws
def yl (AA HX HY o : Nat) (ws : List W) : List Nat → Bool :=
 List.rec (motive:=fun _ => List Nat → Bool) (fun _ => false)
 (fun w _ ih m =>
 st (Nat.add (Nat.land w.1.2 o) AA) (fun f =>
 Bool.rec (motive:=fun _ => Bool) (ih (f :: m)) true (zO (un HX HY) f m))) ws
def yX (AA o : Nat) (ws : List W) : Bool :=
 List.rec (motive:=fun _ => Bool) false
 (fun w _ ih =>
 st (Nat.land w.1.2 o) (fun u =>
 st (Nat.land u (zi AA w.1.1)) (fun up =>
 Bool.rec (motive:=fun _ => Bool)
 (Bool.rec (motive:=fun _ => Bool) true ih (Nat.beq up u))
 ih (Nat.beq up 0)))) ws
def yD (AA HX HY o : Nat) (ws : List W) : List (List Nat × List Nat) → Bool :=
 List.rec (motive:=fun _ => List (List Nat × List Nat) → Bool) (fun _ => false)
 (fun w _ ih cs =>
 st (Nat.add (Nat.land w.1.2 o) AA) (fun f =>
 zF (un HX HY) ih f cs [f] [] [])) ws
def yE (AA HX HY o : Nat) (ws : List W) : List (List (Nat × Nat) × List (Nat × Nat)) → Bool :=
 List.rec (motive:=fun _ => List (List (Nat × Nat) × List (Nat × Nat)) → Bool) (fun _ => false)
 (fun w _ ih cs =>
 st (Nat.add (Nat.land (zi AA w.1.1) o) AA) (fun fp =>
 st (Nat.add (Nat.land (yc AA w.1.1) o) AA) (fun fn =>
 zF (mw HX HY) ih (fp,fn) cs [(fp,fn)] [] []))) ws
def yJ (AA HX HY : Nat) (isNot : Bool) (ex : Nat) (ws : List W) : Bool :=
 Nat.rec (motive:=fun _ => Bool)
 (st (Nat.xor AA (vy ws)) (fun o =>
 Bool.rec (motive:=fun _ => Bool)
 (yl AA HX HY o ws [])
 (Bool.rec (motive:=fun _ => Bool) (yl AA HX HY o ws []) true (yX AA o ws))
 isNot))
 (fun ex' _ =>
 Nat.rec (motive:=fun _ => Bool)
 (st (Nat.xor AA (vy ws)) (fun o =>
 Bool.rec (motive:=fun _ => Bool) (yD AA HX HY o ws []) (yE AA HX HY o ws []) isNot))
 (fun _ _ => false) ex')
 ex
theorem yF (ws : List W) : zg ws=vH (ws.map Prod.fst):=by
 induction ws with
 | nil => rfl
 | cons w t ih => change Nat.lor w.1.2 (zg t)=Nat.lor w.1.2 (vH (t.map Prod.fst));rw [ih]
theorem uM (ws : List W) : vy ws=zo (ws.map Prod.fst):=by
 induction ws with
 | nil => rfl
 | cons w t ih =>
   change Nat.lor (Nat.land w.1.2 (zg t)) (vy t)=Nat.lor (Nat.land w.1.2 (vH (t.map Prod.fst))) (zo (t.map Prod.fst));rw [yF,ih]
theorem ma (AA HX HY o : Nat) (ws : List W) (m : List Nat) :
   yl AA HX HY o ws m=zA AA HX HY o (ws.map Prod.fst) m:=by
 induction ws generalizing m with
 | nil => rfl
 | cons w t ih =>
   change st (Nat.add (Nat.land w.1.2 o) AA) (fun f => Bool.rec (motive:=fun _ => Bool) (yl AA HX HY o t (f :: m)) true (zO (un HX HY) f m)) =
     st (Nat.add (Nat.land w.1.2 o) AA) (fun f => Bool.rec (motive:=fun _ => Bool) (zA AA HX HY o (t.map Prod.fst) (f :: m)) true (zO (un HX HY) f m))
   rw [ze,ze,ih]
theorem mz (AA o : Nat) (ws : List W) : yX AA o ws=zS AA o (ws.map Prod.fst):=by
 induction ws with
 | nil => rfl
 | cons w t ih =>
   change st (Nat.land w.1.2 o) (fun u => st (Nat.land u (zi AA w.1.1)) (fun up =>
     Bool.rec (motive:=fun _ => Bool) (Bool.rec (motive:=fun _ => Bool) true (yX AA o t) (Nat.beq up u)) (yX AA o t) (Nat.beq up 0))) =
     st (Nat.land w.1.2 o) (fun u => st (Nat.land u (zi AA w.1.1)) (fun up =>
     Bool.rec (motive:=fun _ => Bool) (Bool.rec (motive:=fun _ => Bool) true (zS AA o (t.map Prod.fst)) (Nat.beq up u)) (zS AA o (t.map Prod.fst)) (Nat.beq up 0)))
   rw [ze,ze,ze,ze,ih]
theorem mb (AA HX HY o : Nat) (ws : List W) (cs : List (List Nat × List Nat)) :
   yD AA HX HY o ws cs=zW AA HX HY o (ws.map Prod.fst) cs:=by
 induction ws generalizing cs with
 | nil => rfl
 | cons w t ih =>
   change st (Nat.add (Nat.land w.1.2 o) AA) (fun f => zF (un HX HY) (yD AA HX HY o t) f cs [f] [] []) =
     st (Nat.add (Nat.land w.1.2 o) AA) (fun f => zF (un HX HY) (zW AA HX HY o (t.map Prod.fst)) f cs [f] [] [])
   rw [ze,ze,show yD AA HX HY o t=zW AA HX HY o (t.map Prod.fst) from funext ih]
theorem mc (AA HX HY o : Nat) (ws : List W) (cs : List (List (Nat × Nat) × List (Nat × Nat))) :
   yE AA HX HY o ws cs=zX AA HX HY o (ws.map Prod.fst) cs:=by
 induction ws generalizing cs with
 | nil => rfl
 | cons w t ih =>
   change st (Nat.add (Nat.land (zi AA w.1.1) o) AA) (fun fp =>
     st (Nat.add (Nat.land (yc AA w.1.1) o) AA) (fun fn =>
       zF (mw HX HY) (yE AA HX HY o t) (fp,fn) cs [(fp,fn)] [] [])) =
     st (Nat.add (Nat.land (zi AA w.1.1) o) AA) (fun fp =>
     st (Nat.add (Nat.land (yc AA w.1.1) o) AA) (fun fn =>
       zF (mw HX HY) (zX AA HX HY o (t.map Prod.fst)) (fp,fn) cs [(fp,fn)] [] []))
   rw [ze,ze,ze,ze,show yE AA HX HY o t=zX AA HX HY o (t.map Prod.fst) from funext ih]
theorem uN (AA HX HY : Nat) (isNot : Bool) (ex : Nat) (ws : List W) :
   yJ AA HX HY isNot ex ws=rD AA HX HY isNot ex (ws.map Prod.fst):=by
 cases ex with
 | zero =>
   change st (Nat.xor AA (vy ws)) (fun o => Bool.rec (motive:=fun _ => Bool) (yl AA HX HY o ws [])
     (Bool.rec (motive:=fun _ => Bool) (yl AA HX HY o ws []) true (yX AA o ws)) isNot) =
     st (Nat.xor AA (zo (ws.map Prod.fst))) (fun o => Bool.rec (motive:=fun _ => Bool) (zA AA HX HY o (ws.map Prod.fst) [])
     (Bool.rec (motive:=fun _ => Bool) (zA AA HX HY o (ws.map Prod.fst) []) true (zS AA o (ws.map Prod.fst))) isNot)
   rw [uM,ze,ze,ma,mz]
 | succ ex' =>
   cases ex' with
   | zero =>
     change st (Nat.xor AA (vy ws)) (fun o => Bool.rec (motive:=fun _ => Bool) (yD AA HX HY o ws []) (yE AA HX HY o ws []) isNot) =
       st (Nat.xor AA (zo (ws.map Prod.fst))) (fun o => Bool.rec (motive:=fun _ => Bool) (zW AA HX HY o (ws.map Prod.fst) []) (zX AA HX HY o (ws.map Prod.fst) []) isNot)
     rw [uM,ze,ze,mb,mc]
   | succ _ => rfl
def vo (lo hi : Nat) (ws : List W) : Bool :=
 List.rec (motive:=fun _ => Bool) false
 (fun p _ ih => Bool.rec (motive:=fun _ => Bool) ih true
 (Bool.rec (motive:=fun _ => Bool) false (Nat.beq p.1.1.2 hi) (Nat.beq p.1.1.1 lo))) ws
def zc (xs ys : List W) : List W :=
 List.rec (motive:=fun _ => List W → List W) (fun acc => acc)
 (fun x _ ih acc => ih (x :: acc)) xs ys
def vp (AA : Nat) (ws : List W) : (List W → Nat → Bool) → Bool :=
 List.rec (motive:=fun _ => (List W → Nat → Bool) → Bool)
 (fun k => k [] 0)
 (fun w _ ih k =>
 st (zi AA w.1.1) (fun sm =>
 ih (fun rs acc => st (Nat.lor sm acc) (fun acc' => k (((w.1.1,sm),w.2) :: rs) acc')))) ws
def vg (AA g : Nat) (isNot : Bool) (next : Nat → Nat → List W → Bool) (ex z : Nat)
   (ws r : List W) (a b : W) (base : Nat) (wlo whi wfa wfb : Nat) : Bool :=
 Bool.rec (motive:=fun _ => Bool)
   (Bool.rec (motive:=fun _ => Bool)
     (Bool.rec (motive:=fun _ => Bool)
       (st wfa (fun wfa => st wfb (fun wfb =>
         st (Nat.lor wfa wfb) (fun wfc =>
           st (Nat.sub (Nat.add z (Nat.land a.2.1.2.2 b.2.1.2.2)) wfc) (fun z0 =>
             Bool.rec (motive:=fun _ => Bool) false
               (st (uo isNot AA (wlo,whi)) (fun sw =>
                 st (Nat.lor sw base) (fun v =>
                   let nw : W:=(((wlo,whi),sw),((wfa,wfb,wfc),(true,15)))
                   Bool.rec (motive:=fun _ => Bool)
                     (Nat.rec (motive:=fun _ => Bool) false (fun ex1 _ =>
                       Bool.rec (motive:=fun _ => Bool)
                         (Bool.rec (motive:=fun _ => Bool)
                           (Nat.rec (motive:=fun _ => Bool) false (fun ex2 _ =>
                             Bool.rec (motive:=fun _ => Bool) false
                               (st (Nat.sub (Nat.sub z0 a.2.1.2.2) b.2.1.2.2) (fun z2 =>
                                 Bool.rec (motive:=fun _ => Bool) false (next ex2 z2 (nw :: a :: b :: r)) (Nat.beq (Nat.land z2 g) g)))
                               (Nat.beq (Nat.lor (Nat.lor v a.1.2) b.1.2) AA)) ex1)
                           true
                           (Bool.rec (motive:=fun _ => Bool) false
                             (st (Nat.sub z0 b.2.1.2.2) (fun z1 =>
                               Bool.rec (motive:=fun _ => Bool) false (next ex1 z1 (nw :: b :: r)) (Nat.beq (Nat.land z1 g) g)))
                             (Nat.beq (Nat.lor v b.1.2) AA)))
                         true
                         (Bool.rec (motive:=fun _ => Bool) false
                           (st (Nat.sub z0 a.2.1.2.2) (fun z1 =>
                             Bool.rec (motive:=fun _ => Bool) false (next ex1 z1 (nw :: a :: r)) (Nat.beq (Nat.land z1 g) g)))
                           (Nat.beq (Nat.lor v a.1.2) AA))) ex)
                     true
                     (Bool.rec (motive:=fun _ => Bool) false
                       (next ex z0 (nw :: r))
                       (Nat.beq v AA)))))
               (Nat.beq (Nat.land z0 g) g))))))
       false (vo wlo whi ws))
     false (Bool.rec (motive:=fun _ => Bool) false (Nat.beq whi AA) (Nat.beq wlo AA)))
   false (Bool.rec (motive:=fun _ => Bool) false (Nat.beq whi 0) (Nat.beq wlo 0))
def yu (AA g : Nat) (isNot : Bool) (next : Nat → Nat → List W → Bool) (ex z : Nat)
 (ws r : List W) (a b : W) (base : Nat) : Bool :=
 Bool.rec (motive:=fun _ => Bool)
 (st (Nat.lor a.1.1.1 b.1.1.1) (fun olo => st (Nat.lor a.1.1.2 b.1.1.2) (fun ohi =>
 vg AA g isNot next ex z ws r a b base olo ohi (Nat.land a.2.1.1 b.2.1.1) (Nat.lor a.2.1.2.1 b.2.1.2.1))))
 true
 (st (Nat.land a.1.1.1 b.1.1.1) (fun alo => st (Nat.land a.1.1.2 b.1.1.2) (fun ahi =>
 vg AA g isNot next ex z ws r a b base alo ahi (Nat.lor a.2.1.1 b.2.1.1) (Nat.land a.2.1.2.1 b.2.1.2.1))))
def zT (AA g : Nat) (isNot : Bool) (nextK : Nat → Nat → Nat → List W → Bool) (ex z pkey : Nat)
 (ws r : List W) (a b : W) (base : Nat) : Bool :=
 Bool.rec (motive:=fun _ => Bool)
 (st (zG true a.2.2.2 b.2.2.2) (fun k1 =>
 Bool.rec (motive:=fun _ => Bool)
 (st (Nat.lor a.1.1.1 b.1.1.1) (fun olo => st (Nat.lor a.1.1.2 b.1.1.2) (fun ohi =>
 vg AA g isNot (nextK k1) ex z ws r a b base olo ohi (Nat.land a.2.1.1 b.2.1.1) (Nat.lor a.2.1.2.1 b.2.1.2.1))))
 false (Nat.ble k1 pkey)))
 true
 (st (zG false a.2.2.2 b.2.2.2) (fun k0 =>
 Bool.rec (motive:=fun _ => Bool)
 (st (Nat.land a.1.1.1 b.1.1.1) (fun alo => st (Nat.land a.1.1.2 b.1.1.2) (fun ahi =>
 vg AA g isNot (nextK k0) ex z ws r a b base alo ahi (Nat.lor a.2.1.1 b.2.1.1) (Nat.land a.2.1.2.1 b.2.1.2.1))))
 false (Nat.ble k0 pkey)))
def yK (AA g : Nat) (isNot : Bool) (nextK : Nat → Nat → Nat → List W → Bool) (ex z pkey : Nat)
 (ws : List W) (a : W) (pre : List W) (preC : Nat) (rem : List W) : List W → Nat → Bool :=
 List.rec (motive:=fun _ => List W → Nat → Bool) (fun _ _ => false)
 (fun b tail ih mid midC =>
 Bool.rec (motive:=fun _ => Bool)
 (st (Nat.lor midC b.1.2) (fun midC' => ih (b :: mid) midC'))
 true
 (Bool.rec (motive:=fun _ => Bool)
 (st (Nat.lor (Nat.lor preC midC) (zg tail)) (fun base =>
 zT AA g isNot nextK ex z pkey ws (zc pre (zc mid tail)) a b base))
 false b.2.2.1)) rem
def yv (AA g : Nat) (isNot : Bool) (nextK : Nat → Nat → Nat → List W → Bool) (ex z pkey : Nat)
 (ws cur : List W) : List W → Nat → Bool :=
 List.rec (motive:=fun _ => List W → Nat → Bool) (fun _ _ => false)
 (fun a rest ih pre preC =>
 Bool.rec (motive:=fun _ => Bool)
 (st (Nat.lor preC a.1.2) (fun preC' => ih (a :: pre) preC'))
 true
 (Bool.rec (motive:=fun _ => Bool)
 (yK AA g isNot nextK ex z pkey ws a pre preC rest [] 0)
 false a.2.2.1)) cur
def yL (AA g : Nat) (isNot : Bool) (next : Nat → Nat → List W → Bool) (ex z : Nat)
 (ws : List W) (a : W) (pre : List W) (preC : Nat) (rem : List W) : List W → Nat → Bool :=
 List.rec (motive:=fun _ => List W → Nat → Bool) (fun _ _ => false)
 (fun b tail ih mid midC =>
 Bool.rec (motive:=fun _ => Bool)
 (st (Nat.lor midC b.1.2) (fun midC' => ih (b :: mid) midC'))
 true
 (Bool.rec (motive:=fun _ => Bool) false
 (st (Nat.lor (Nat.lor preC midC) (zg tail)) (fun base =>
 yu AA g isNot next ex z ws (zc pre (zc mid tail)) a b base))
 (Bool.rec (motive:=fun _ => Bool) b.2.2.1 true a.2.2.1))) rem
def zY (AA g : Nat) (isNot : Bool) (next : Nat → Nat → List W → Bool) (ex z : Nat)
 (ws cur : List W) : List W → Nat → Bool :=
 List.rec (motive:=fun _ => List W → Nat → Bool) (fun _ _ => false)
 (fun a rest ih pre preC =>
 Bool.rec (motive:=fun _ => Bool)
 (st (Nat.lor preC a.1.2) (fun preC' => ih (a :: pre) preC'))
 true
 (yL AA g isNot next ex z ws a pre preC rest [] 0)) cur
def yY (AA g : Nat) (isNot : Bool) (next : Nat → Nat → List W → Bool) (ex z : Nat)
 (ws : List W) (a : W) (cur : List W) : List W → Nat → Bool :=
 List.rec (motive:=fun _ => List W → Nat → Bool) (fun _ _ => false)
 (fun b tail ih mid midC =>
 Bool.rec (motive:=fun _ => Bool)
 (st (Nat.lor midC b.1.2) (fun midC' => ih (b :: mid) midC'))
 true
 (st (Nat.lor midC (zg tail)) (fun base =>
 yu AA g isNot next ex z ws (zc mid tail) a b base))) cur
def vq (AA HX HY g : Nat) (next2 : Nat → Nat → List W → Bool)
   (ex z : Nat) (ws cur : List W) : List W → Bool :=
 List.rec (motive:=fun _ => List W → Bool) (fun _ => false)
   (fun a rest ih pre =>
     Bool.rec (motive:=fun _ => Bool)
       (ih (a :: pre))
       true
       (st (Nat.xor a.1.1.1 AA) (fun nlo => st (Nat.xor a.1.1.2 AA) (fun nhi =>
         Bool.rec (motive:=fun _ => Bool)
           (st (Nat.sub z a.2.1.2.2) (fun zu =>
             Bool.rec (motive:=fun _ => Bool) false
               (let naBase : W:=(((nlo,nhi),a.1.2),((a.2.1.2.1,a.2.1.1,a.2.1.2.2),(true,15)))
                let doState (ex1 z1 : Nat) (s1rest : List W) : Bool :=
                  st (zi AA (nlo,nhi)) (fun sna =>
                    let naM : W:=(((nlo,nhi),sna),naBase.2)
                    vp AA s1rest (fun rs acc =>
                      Bool.rec (motive:=fun _ => Bool) false
                        (Bool.rec (motive:=fun _ => Bool)
                          (yY AA g false next2 ex1 z1 (naM :: rs) naM rs [] 0)
                          false (yJ AA HX HY false ex1 (naM :: rs)))
                        (Nat.beq (Nat.lor sna acc) AA)))
                Bool.rec (motive:=fun _ => Bool)
                  (Nat.rec (motive:=fun _ => Bool) false (fun ex1 _ =>
                    st (Nat.sub zu a.2.1.2.2) (fun zk =>
                      Bool.rec (motive:=fun _ => Bool) false (doState ex1 zk (a :: zc pre rest)) (Nat.beq (Nat.land zk g) g))) ex)
                  true (doState ex zu (zc pre rest)))
               (Nat.beq (Nat.land zu g) g)))
           false (vo nlo nhi ws))))) cur
def zM (AA HX HY g : Nat) : Nat → Nat → Nat → Nat → Nat → Bool → Nat → List W → Bool
 | 0,_,_,_,_,_,_,ws =>
     List.rec (motive:=fun _ => Bool) false
       (fun p t _ =>
         List.rec (motive:=fun _ => Bool)
           (Bool.rec (motive:=fun _ => Bool) false (Nat.beq p.1.1.2 0) (Nat.beq p.1.1.1 AA))
           (fun _ _ _ => false) t) ws
 | Nat.succ fuel,k,kn,ex,z,phase,pkey,ws =>
     List.rec (motive:=fun _ => Bool) false
       (fun p t _ =>
         List.rec (motive:=fun _ => Bool)
           (Bool.rec (motive:=fun _ => Bool)
             (Bool.rec (motive:=fun _ => Bool) false (Nat.beq p.1.1.2 0) (Nat.beq p.1.1.1 AA))
             (Bool.rec (motive:=fun _ => Bool)
               (Bool.rec (motive:=fun _ => Bool) false (Nat.beq p.1.1.2 AA) (Nat.beq p.1.1.1 0))
               true
               (Bool.rec (motive:=fun _ => Bool) false (Nat.beq p.1.1.2 0) (Nat.beq p.1.1.1 AA)))
             (us kn))
           (fun q t' _ =>
             Nat.rec (motive:=fun _ => Bool) false (fun k1 _ =>
               Bool.rec (motive:=fun _ => Bool)
                 (let ws0:=p :: q :: t'
                  let isNot:=us kn
                  let tryStale : Bool :=
                    Bool.rec (motive:=fun _ => Bool)
                      (Bool.rec (motive:=fun _ => Bool) false
                        (yv AA g isNot (fun pk' ex' z' ws' => zM AA HX HY g fuel k1 kn ex' z' false pk' ws') ex z pkey ws0 ws0 [] 0)
                        (Nat.ble kn k1))
                      false phase
                  let tryFresh : Bool :=
                    Bool.rec (motive:=fun _ => Bool) false
                      (zY AA g isNot (fun ex' z' ws' => zM AA HX HY g fuel k1 kn ex' z' true 0 ws') ex z ws0 ws0 [] 0)
                      (Nat.ble kn k1)
                  let tryNot : Bool :=
                    Nat.rec (motive:=fun _ => Bool) false (fun _ _ =>
                      Nat.rec (motive:=fun _ => Bool) false (fun k2 _ =>
                        vq AA HX HY g
                          (fun ex' z' ws' => zM AA HX HY g fuel k2 0 ex' z' true 0 ws')
                          ex z ws0 ws0 []) k1) kn
                  Bool.rec (motive:=fun _ => Bool)
                    (Bool.rec (motive:=fun _ => Bool) tryNot true tryFresh)
                    true tryStale)
                 false (yJ AA HX HY (us kn) ex (p :: q :: t'))) k) t) ws
def zr (AA HX HY g q kn : Nat) : List W → Nat → Nat → Nat → List W → Bool
 | [],ex,acc,z,ws =>
     Bool.rec (motive:=fun _ => Bool) false (zM AA HX HY g q q kn ex z false 0 ws) (Nat.beq acc AA)
 | w :: tail,ex,acc,z,ws =>
     Bool.rec (motive:=fun _ => Bool)
       (Nat.rec (motive:=fun _ => Bool) false (fun ex' _ =>
         st (Nat.sub z w.2.1.2.2) (fun z' =>
           Bool.rec (motive:=fun _ => Bool) false
             (zr AA HX HY g q kn tail ex' (Nat.lor acc w.1.2) z' (w :: ws))
             (Nat.beq (Nat.land z' g) g))) ex)
       true (zr AA HX HY g q kn tail ex acc z ws)
def ym (AA HX HY g B q kn : Nat) (avail : List W) : Bool :=
 Nat.rec (motive:=fun _ => Bool)
 (zr AA HX HY g q kn avail (q + 1 - kn) 0 B [])
 (fun _ _ => false) (kn - q)
theorem zm (xs ys : List W) : zc xs ys=xs.reverse ++ ys:=by
 induction xs generalizing ys with
 | nil => rfl
 | cons x xs ih =>
   change zc xs (x :: ys)=_;rw [ih];simp [List.reverse_cons,List.append_assoc]
theorem zN (xs ys : List W) : zg (xs ++ ys)=Nat.lor (zg xs) (zg ys):=by
 induction xs with
 | nil => change zg ys=Nat.lor 0 (zg ys);simp [no]
 | cons x xs ih =>
   change Nat.lor x.1.2 (zg (xs ++ ys))=Nat.lor (Nat.lor x.1.2 (zg xs)) (zg ys);rw [ih];simp [no,Nat.or_assoc]
theorem zU (xs : List W) : zg xs.reverse=zg xs:=by
 induction xs with
 | nil => rfl
 | cons x xs ih =>
   rw [List.reverse_cons,zN,ih];change Nat.lor (zg xs) (Nat.lor x.1.2 0)=Nat.lor x.1.2 (zg xs);simp [no,Nat.or_comm]
theorem mj (lo hi : Nat) (ws : List W) : vo lo hi ws=true ↔ ∃ w∈ws,w.1.1=(lo,hi):=by
 induction ws with
 | nil => simp [vo]
 | cons p t ih =>
   change (Bool.rec (motive:=fun _ => Bool) (vo lo hi t) true
     (Bool.rec (motive:=fun _ => Bool) false (Nat.beq p.1.1.2 hi) (Nat.beq p.1.1.1 lo)) : Bool)=true ↔ _
   rw [bR,bR]
   cases h1 : Nat.beq p.1.1.1 lo
   · simp only [Bool.cond_false,ih,List.mem_cons]
     constructor
     · rintro ⟨w,hw,heq⟩;exact ⟨w,Or.inr hw,heq⟩
     · rintro ⟨w,rfl | hw,heq⟩
       · have:=congrArg Prod.fst heq;rw [this,Nat.beq_refl] at h1;exact Bool.noConfusion h1
       · exact ⟨w,hw,heq⟩
   · cases h2 : Nat.beq p.1.1.2 hi
     · simp only [Bool.cond_true,Bool.cond_false,ih,List.mem_cons]
       constructor
       · rintro ⟨w,hw,heq⟩;exact ⟨w,Or.inr hw,heq⟩
       · rintro ⟨w,rfl | hw,heq⟩
         · have:=congrArg Prod.snd heq;rw [this,Nat.beq_refl] at h2;exact Bool.noConfusion h2
         · exact ⟨w,hw,heq⟩
     · simp only [Bool.cond_true,true_iff,List.mem_cons];exact ⟨p,Or.inl rfl,Prod.ext (Nat.eq_of_beq_eq_true h1) (Nat.eq_of_beq_eq_true h2)⟩
theorem mE (AA : Nat) (ws : List W) (k : List W → Nat → Bool) :
   vp AA ws k=k (ws.map (fun p => ((p.1.1,zi AA p.1.1),p.2))) (zg (ws.map (fun p => ((p.1.1,zi AA p.1.1),p.2)))):=by
 induction ws generalizing k with
 | nil => rfl
 | cons w t ih =>
   change st (zi AA w.1.1) (fun sm => vp AA t (fun rs acc => st (Nat.lor sm acc) (fun acc' => k (((w.1.1,sm),w.2) :: rs) acc')))=_
   rw [ze,ih,ze];rfl
theorem zb {a b : Bool} (h : a=true∨b=true) :
 (Bool.rec (motive:=fun _ => Bool) b true a : Bool)=true:=by
 rw [bR];rcases h with rfl | rfl
 · rfl
 · cases a <;> rfl
def zH (NN AA : Nat) (segsX segsY : List (Nat × Nat)) (P : List Nat) (idxOf : Nat → Nat)
 (isNot : Bool) (k n z : Nat) (ws : List W) (S St : Finset Nat) : Prop :=
 yd NN AA segsX segsY isNot (ws.map Prod.fst) S ∧
 (∀ w∈ws,ua NN P w) ∧
 (∀ w∈ws,w.2.2.1=false ↔ za NN w.1.1∈St) ∧
 (∀ w∈ws,w.2.2.1=false → w.2.2.2=idxOf (za NN w.1.1)) ∧
 (∃ b : Nat → Nat,(∀ j < P.length,b j ≤ 15)∧Cl P AA k n b S∧z=pk P.length (fun j => 16 + b j - yi ws j))
theorem rj {NN : Nat} {ws : List W} {a c : W} (ha : a∈ws) (hc : c∈ws)
 (hnd : (ws.map (fun w => za NN w.1.1)).Nodup) (hac : za NN a.1.1≠za NN c.1.1) (j : Nat) :
 fl a j + fl c j ≤ yi ws j:=by
 obtain ⟨l1,l2,rfl⟩:=List.append_of_mem ha
 have h1 : (l1 ++ a :: l2).Perm (a :: (l1 ++ l2)):=List.perm_middle
 have hnd1:=(h1.map (fun w => za NN w.1.1)).nodup_iff.mp hnd
 simp only [List.map_cons,List.nodup_cons] at hnd1
 have hc1 : c∈l1 ++ l2:=by
   have:=h1.subset hc;simp only [List.mem_cons] at this
   exact this.resolve_left (fun e => hac (by rw [e]))
 obtain ⟨m1,m2,hm⟩:=List.append_of_mem hc1
 have h2 : (l1 ++ l2).Perm (c :: (m1 ++ m2)):=by rw [hm];exact List.perm_middle
 have h3:=h1.trans (h2.cons a)
 rw [yt h3 j,zl,zl];omega
theorem ml {ws : List W} {a : W} (ha : a∈ws) (j : Nat) : fl a j ≤ yi ws j:=by
 obtain ⟨l1,l2,rfl⟩:=List.append_of_mem ha
 rw [yt List.perm_middle j,zl];omega
theorem vz {NN AA g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
 (hA : AA < 2 ^ NN)
 (hP : ∀ j < P.length,P.getD j 0 &&& za NN (AA,AA)=P.getD j 0∧AA &&& P.getD j 0≠0∧AA &&& P.getD j 0≠P.getD j 0)
 (hg : g=pk P.length (fun _ => 16))
 {isNot : Bool} {k k0 t z : Nat} {ws r : List W} {S S1 St U : Finset Nat}
 {a b nw : W} {d : Bool} {ka kb : Bool} {ws1 : List W}
 (hs : zH NN AA segsX segsY P idxOf isNot (k + 1) t z ws S St)
 (hperm : ws.Perm (a :: b :: r))
 (hm : vL (za NN (AA,AA)) AA (k0 + 1) t S) (hk : k0 ≤ k)
 (hab : za NN a.1.1≠za NN b.1.1)
 (hSU : S=insert (za NN a.1.1) (insert (za NN b.1.1) U))
 (hS1U : S1=insert (op d (za NN a.1.1) (za NN b.1.1)) U)
 (hl1 : zC (za NN (AA,AA)) AA k0 t S1)
 (_hnw_pack : za NN nw.1.1=op d (za NN a.1.1) (za NN b.1.1))
 (hnw_wok : ua NN P nw)
 (hrep1 : yd NN AA segsX segsY isNot (ws1.map Prod.fst) S1)
 (hcnt_eq : ∀ j,yi ws1 j + (bif ka then 0 else fl a j) + (bif kb then 0 else fl b j)=fl nw j + yi ws j)
 (hwok1 : ∀ w∈ws1,ua NN P w)
 (hst1 : ∀ w∈ws1,w.2.2.1=false ↔ za NN w.1.1∈St∩U)
 (hidx1 : ∀ w∈ws1,w.2.2.1=false → w.2.2.2=idxOf (za NN w.1.1)) :
 let z0:=z + (a.2.1.2.2 &&& b.2.1.2.2) - nw.2.1.2.2
 let z1:=z0 - (bif ka then a.2.1.2.2 else 0)
 let z2:=z1 - (bif kb then b.2.1.2.2 else 0)
 Nat.beq (Nat.land z0 g) g=true ∧
 (ka=true → Nat.beq (Nat.land z1 g) g=true) ∧
 (kb=true → Nat.beq (Nat.land (z0 - b.2.1.2.2) g) g=true) ∧
 Nat.beq (Nat.land z2 g) g=true ∧
 zH NN AA segsX segsY P idxOf isNot k t z2 ws1 S1 (St∩U):=by
 intro z0 z1 z2
 have hb : Bi d (za NN a.1.1) (za NN b.1.1) S S1:=⟨hab,U,hSU,hS1U⟩
 obtain ⟨hrep,hwok,_,_,bud,hb15,hcl,hz⟩:=hs
 have ha_ws : a∈ws:=hperm.symm.subset (by simp)
 have hb_ws : b∈ws:=hperm.symm.subset (by simp)
 have wa:=hwok a ha_ws;have wb:=hwok b hb_ws
 have hnd_ws : (ws.map (fun w => za NN w.1.1)).Nodup:=by simpa [List.map_map,Function.comp_def] using hrep.1
 have hmem_ws : ∀ x,x∈S ↔ ∃ w∈ws,za NN w.1.1=x:=by
   intro x;rw [zd hrep];simp only [List.mem_map];constructor
   · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩;exact ⟨w,hw,rfl⟩
   · rintro ⟨w,hw,rfl⟩;exact ⟨w.1,⟨w,hw,rfl⟩,rfl⟩
 have hle:=uf hP hnd_ws hmem_ws hwok hcl hm (by omega) le_rfl
 let bud' : Nat → Nat:=fun j => bud j - max (fl a j) (fl b j)
 have hcl' : Cl P AA k t bud' S1:=by
   intro j hj q hq hsol;simp only [bud'] at hq;by_cases hkill : a.2.1.2.2.testBit (5 * j)=true∨b.2.1.2.2.testBit (5 * j)=true
   · refine hcl j hj q ?_ (mr hb (hkill.imp (uw wa hj) (uw wb hj)) hsol)
     have : 1 ≤ max (fl a j) (fl b j):=by rcases hkill with h | h <;> simp [fl,h]
     have:=uE a j;have:=uE b j;omega
   · push Not at hkill
     refine hcl j hj (q + 1) ?_ (rV hb hsol)
     have e1 : fl a j=0:=by simp [fl,hkill.1]
     have e2 : fl b j=0:=by simp [fl,hkill.2]
     rw [e1,e2] at hq;simp at hq;omega
 have hmin1:=yj hb hl1 hm.2
 have hnd1 : (ws1.map (fun w => za NN w.1.1)).Nodup:=by simpa [List.map_map,Function.comp_def] using hrep1.1
 have hmem1 : ∀ x,x∈S1 ↔ ∃ w∈ws1,za NN w.1.1=x:=by
   intro x;rw [zd hrep1];simp only [List.mem_map];constructor
   · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩;exact ⟨w,hw,rfl⟩
   · rintro ⟨w,hw,rfl⟩;exact ⟨w.1,⟨w,hw,rfl⟩,rfl⟩
 have hle':=uf hP hnd1 hmem1 hwok1 hcl' hmin1 hk le_rfl
 have num : ∀ j < P.length,
     let v0:=16 + bud j - yi ws j + fl a j * fl b j - fl nw j
     fl nw j ≤ 16 + bud j - yi ws j + fl a j * fl b j ∧
     16 ≤ v0∧v0 < 32 ∧
     (ka=true → 16 ≤ v0 - fl a j∧v0 - fl a j < 32∧fl a j ≤ v0) ∧
     (kb=true → 16 ≤ v0 - fl b j∧v0 - fl b j < 32∧fl b j ≤ v0) ∧
     (bif ka then fl a j else 0) ≤ v0 ∧
     (bif kb then fl b j else 0) ≤ v0 - (bif ka then fl a j else 0) ∧
     16 ≤ 16 + bud' j - yi ws1 j∧16 + bud' j - yi ws1 j < 32 ∧
     v0 - (bif ka then fl a j else 0) - (bif kb then fl b j else 0)=16 + bud' j - yi ws1 j:=by
   intro j hj
   have q1:=hle j hj;have q2:=hle' j hj;have q3:=rj ha_ws hb_ws hnd_ws hb.1 j;have q4:=hb15 j hj
   have q5:=hcnt_eq j;have q6:=uE a j;have q7:=uE b j;have q8:=uE nw j
   simp only [bud'] at q2 ⊢
   generalize fl a j=fa at *;generalize fl b j=fb at *;generalize fl nw j=fo at *
   interval_cases fa <;> interval_cases fb <;> cases ka <;> cases kb <;> simp at q2 q3 q5 ⊢ <;> omega
 have ez0 : z0=pk P.length (fun j => 16 + bud j - yi ws j + fl a j * fl b j - fl nw j):=by
   simp only [z0];rw [hz,kh wa,vR hnw_wok,ry,ve];intro j hj;exact (num j hj).1
 have ez0_ok : Nat.beq (Nat.land z0 g) g=true:=by
   rw [ez0,nl,hg,yr (fun j hj => ⟨(num j hj).2.1,(num j hj).2.2.1⟩)];simp
 have eka : (bif ka then a.2.1.2.2 else 0)=pk P.length (fun j => bif ka then fl a j else 0):=by
   cases ka
   · simp [pk]
   · exact vR wa
 have ekb : (bif kb then b.2.1.2.2 else 0)=pk P.length (fun j => bif kb then fl b j else 0):=by
   cases kb
   · simp [pk]
   · exact vR wb
 have ez2 : z2=pk P.length (fun j => 16 + bud' j - yi ws1 j):=by
   simp only [z2,z1];rw [ez0,eka,ekb,ve,ve]
   · exact zK fun j hj => (num j hj).2.2.2.2.2.2.2.2.2
   · intro j hj;exact (num j hj).2.2.2.2.2.2.1
   · intro j hj;exact (num j hj).2.2.2.2.2.1
 refine ⟨ez0_ok,?_,?_,?_,hrep1,hwok1,hst1,hidx1,bud',fun j hj => by have:=hb15 j hj;simp only [bud'];omega,hcl',ez2⟩
 · intro hka;subst hka;simp only [z1,Bool.cond_true];rw [ez0,vR wa,ve]
   · rw [nl,hg,yr (fun j hj => ⟨((num j hj).2.2.2.1 rfl).1,((num j hj).2.2.2.1 rfl).2.1⟩)];simp
   · intro j hj;exact ((num j hj).2.2.2.1 rfl).2.2
 · intro hkb;subst hkb;rw [ez0,vR wb,ve]
   · rw [nl,hg,yr (fun j hj => ⟨((num j hj).2.2.2.2.1 rfl).1,((num j hj).2.2.2.2.1 rfl).2.1⟩)];simp
   · intro j hj;exact ((num j hj).2.2.2.2.1 rfl).2.2
 · rw [ez2,nl,hg,yr (fun j hj => ⟨(num j hj).2.2.2.2.2.2.2.1,(num j hj).2.2.2.2.2.2.2.2.1⟩)];simp
theorem rk {NN AA g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
 (hA : AA < 2 ^ NN)
 (hP : ∀ j < P.length,P.getD j 0 &&& za NN (AA,AA)=P.getD j 0∧AA &&& P.getD j 0≠0∧AA &&& P.getD j 0≠P.getD j 0)
 (hg : g=pk P.length (fun _ => 16))
 {k k1 z : Nat} {ws rest : List W} {S S1 St : Finset Nat}
 {a : W} {U : Finset Nat}
 (hs : zH NN AA segsX segsY P idxOf true (k + 1) 1 z ws S St)
 (hperm : ws.Perm (a :: rest))
 (hm : vL (za NN (AA,AA)) AA (k1 + 1) 1 S) (hk : k1 ≤ k)
 (hSU : S=insert (za NN a.1.1) U)
 (hS1U : S1=insert (za NN a.1.1 ^^^ za NN (AA,AA)) U)
 (hl1 : zC (za NN (AA,AA)) AA k1 0 S1) :
 let naLH:=(a.1.1.1 ^^^ AA,a.1.1.2 ^^^ AA)
 let naW : W:=((naLH,a.1.2),((a.2.1.2.1,a.2.1.1,a.2.1.2.2),(true,15)))
 let zu:=z - a.2.1.2.2
 vo naLH.1 naLH.2 ws=false ∧
 Nat.beq (Nat.land zu g) g=true ∧
 ((za NN a.1.1∉U∧zH NN AA segsX segsY P idxOf true k 0 zu (naW :: rest) S1 (St∩U)) ∨
 (za NN a.1.1∈U∧Nat.beq (Nat.land (zu - a.2.1.2.2) g) g=true ∧
 zH NN AA segsX segsY P idxOf true k 0 (zu - a.2.1.2.2) (naW :: a :: rest) S1 (St∩U))):=by
 intro naLH naW zu
 obtain ⟨hrep,hwok,hst,hidx,bud,hb15,hcl,hz⟩:=hs
 have hu : Un (za NN (AA,AA)) (za NN a.1.1) S S1:=⟨U,hSU,hS1U⟩
 have ha_ws : a∈ws:=hperm.symm.subset (by simp)
 have haG:=(hrep.2.2 a.1 (List.mem_map_of_mem ha_ws)).1
 have ha_lt:=zh hA haG.1.1
 have hnaG : um segsX segsY NN AA naLH:=rB haG
 have hna_pack : za NN naLH=za NN a.1.1 ^^^ za NN (AA,AA):=yT NN a.1.1 (AA,AA) ha_lt hA
 have hfr : za NN naLH∉C (za NN (AA,AA)) (S : Set Nat):=by rw [hna_pack];exact yR hu hl1 hm.2
 have hmem : vo naLH.1 naLH.2 ws=false:=by
   rw [Bool.eq_false_iff];intro h
   obtain ⟨w,hw,heq⟩:=(mj naLH.1 naLH.2 ws).mp h
   exact hfr (zq _ _ ((zd hrep).mpr ⟨w.1,List.mem_map_of_mem hw,by rw [heq]⟩))
 have wa:=hwok a ha_ws
 have hna_wok : ua NN P naW:=rP hA (fun j hj => (hP j hj).1) ha_lt wa a.1.2 true 15
 have hsa_eq : a.1.2=uo true AA naLH:=by
   have h1 : a.1.2=uo true AA a.1.1:=(hrep.2.2 a.1 (List.mem_map_of_mem ha_ws)).2
   rw [h1];change Nat.xor a.1.1.1 a.1.1.2=Nat.xor (a.1.1.1 ^^^ AA) (a.1.1.2 ^^^ AA);apply Nat.eq_of_testBit_eq;intro i;simp only [nx,Nat.testBit_xor]
   cases a.1.1.1.testBit i <;> cases a.1.1.2.testBit i <;> cases AA.testBit i <;> rfl
 have hrep_p:=vf (hperm.symm.map Prod.fst) hrep
 have hnd_p:=hrep_p.1
 simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and] at hnd_p
 have ha_not_r : ∀ w∈rest,za NN w.1.1≠za NN a.1.1:=fun w hw e => hnd_p.1 w.1 ⟨w,hw,rfl⟩ e
 have hna_not_ws : ∀ w∈ws,za NN w.1.1≠za NN naLH:=fun w hw e => hfr (zq _ _ ((zd hrep).mpr ⟨w.1,List.mem_map_of_mem hw,e⟩))
 have hUsub : ∀ w∈rest,za NN w.1.1∈U:=by
   intro w hw
   have : za NN w.1.1∈S:=(zd hrep).mpr ⟨w.1,List.mem_map_of_mem (hperm.symm.subset (by simp [hw])),rfl⟩
   rw [hSU] at this;simp at this;exact this.resolve_left (ha_not_r w hw)
 have hUmem : ∀ x∈U,x=za NN a.1.1∨∃ w∈rest,za NN w.1.1=x:=by
   intro x hx
   have : x∈S:=by rw [hSU];simp [hx]
   obtain ⟨p,hp,rfl⟩:=(zd hrep_p).mp this
   simp only [List.map_cons,List.mem_cons,List.mem_map] at hp
   rcases hp with rfl | ⟨w,hw,rfl⟩;exact Or.inl rfl;exact Or.inr ⟨w,hw,rfl⟩
 have hnd_ws : (ws.map (fun w => za NN w.1.1)).Nodup:=by simpa [List.map_map,Function.comp_def] using hrep.1
 have hmem_ws : ∀ x,x∈S ↔ ∃ w∈ws,za NN w.1.1=x:=by
   intro x;rw [zd hrep];simp only [List.mem_map];constructor
   · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩;exact ⟨w,hw,rfl⟩
   · rintro ⟨w,hw,rfl⟩;exact ⟨w.1,⟨w,hw,rfl⟩,rfl⟩
 have hle:=uf hP hnd_ws hmem_ws hwok hcl hm (by omega) le_rfl
 let bud' : Nat → Nat:=fun j => bud j - fl a j
 have hcl' : Cl P AA k 0 bud' S1:=by
   intro j hj q hq hsol;simp only [bud'] at hq;by_cases hkill : a.2.1.2.2.testBit (5 * j)=true
   · refine hcl j hj q ?_ (mV (hP j hj).1 hu (uw wa hj hkill) hsol)
     have : fl a j=1:=by simp [fl,hkill]
     omega
   · push Not at hkill
     refine hcl j hj (q + 1) ?_ (rU (hP j hj).1 hu hsol)
     have : fl a j=0:=by simp [fl,hkill]
     omega
 have hmin1:=vc hu hl1 hm.2
 by_cases haU : za NN a.1.1∈U
 · have hrep1 : yd NN AA segsX segsY true ((naW :: a :: rest).map Prod.fst) S1:=by
     refine ⟨?_,?_,?_⟩
     · simp only [List.map_cons,List.nodup_cons,List.mem_cons,List.mem_map,not_or,not_exists,not_and]
       refine ⟨⟨hna_not_ws a ha_ws ∘ Eq.symm,fun p hp e => by
         obtain ⟨w,hw,rfl⟩:=hp;exact hna_not_ws w (hperm.symm.subset (by simp [hw])) e⟩,hnd_p⟩
     · ext x;rw [hS1U,← hna_pack];simp only [List.mem_toFinset,List.mem_map,List.mem_cons,Finset.mem_insert]
       constructor
       · rintro ⟨_,⟨w,rfl | rfl | hw,rfl⟩,rfl⟩;exact Or.inl rfl;exact Or.inr haU;exact Or.inr (hUsub w hw)
       · rintro (rfl | hx)
         · exact ⟨naW.1,⟨naW,Or.inl rfl,rfl⟩,rfl⟩
         · rcases hUmem x hx with rfl | ⟨w,hw,rfl⟩
           · exact ⟨a.1,⟨a,Or.inr (Or.inl rfl),rfl⟩,rfl⟩
           · exact ⟨w.1,⟨w,Or.inr (Or.inr hw),rfl⟩,rfl⟩
     · intro p hp;simp only [List.map_cons,List.mem_cons] at hp
       rcases hp with rfl | rfl | hp
       · exact ⟨hnaG,hsa_eq⟩
       · exact hrep.2.2 a.1 (List.mem_map_of_mem ha_ws)
       · obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hp
         exact hrep.2.2 w.1 (List.mem_map_of_mem (hperm.symm.subset (by simp [hw])))
   have hwok1 : ∀ w∈naW :: a :: rest,ua NN P w:=by
     intro w hw;simp only [List.mem_cons] at hw
     rcases hw with rfl | rfl | hw
     · exact hna_wok
     · exact wa
     · exact hwok w (hperm.symm.subset (by simp [hw]))
   have hnd1 : ((naW :: a :: rest).map (fun w => za NN w.1.1)).Nodup:=by simpa [List.map_map,Function.comp_def] using hrep1.1
   have hmem1 : ∀ x,x∈S1 ↔ ∃ w∈naW :: a :: rest,za NN w.1.1=x:=by
     intro x;rw [zd hrep1];simp only [List.mem_map];constructor
     · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩;exact ⟨w,hw,rfl⟩
     · rintro ⟨w,hw,rfl⟩;exact ⟨w.1,⟨w,hw,rfl⟩,rfl⟩
   have hle':=uf hP hnd1 hmem1 hwok1 hcl' hmin1 hk le_rfl
   have hcnt1 : ∀ j,yi (naW :: a :: rest) j=fl a j + yi ws j:=by
     intro j;rw [zl,yt hperm j,zl];rfl
   have hnum : ∀ j < P.length,
       fl a j ≤ 16 + bud j - yi ws j ∧
       16 ≤ 16 + bud j - yi ws j - fl a j∧16 + bud j - yi ws j - fl a j < 32 ∧
       fl a j ≤ 16 + bud j - yi ws j - fl a j ∧
       16 ≤ 16 + bud' j - yi (naW :: a :: rest) j∧16 + bud' j - yi (naW :: a :: rest) j < 32 ∧
       16 + bud j - yi ws j - fl a j - fl a j=16 + bud' j - yi (naW :: a :: rest) j:=by
     intro j hj
     have q1:=hle j hj;have q2:=hle' j hj;have q3:=ml ha_ws j;have q4:=hb15 j hj
     have q5:=hcnt1 j;have q6:=uE a j
     simp only [bud'] at q2 ⊢;omega
   have ezu : zu=pk P.length (fun j => 16 + bud j - yi ws j - fl a j):=by
     simp only [zu];rw [hz,vR wa,ve];intro j hj;exact (hnum j hj).1
   have ezu_ok : Nat.beq (Nat.land zu g) g=true:=by
     rw [ezu,nl,hg,yr (fun j hj => ⟨(hnum j hj).2.1,(hnum j hj).2.2.1⟩)];simp
   have ezk : zu - a.2.1.2.2=pk P.length (fun j => 16 + bud' j - yi (naW :: a :: rest) j):=by
     rw [ezu,vR wa,ve]
     · exact zK fun j hj => (hnum j hj).2.2.2.2.2.2
     · intro j hj;exact (hnum j hj).2.2.2.1
   have ezk_ok : Nat.beq (Nat.land (zu - a.2.1.2.2) g) g=true:=by
     rw [ezk,nl,hg,yr (fun j hj => ⟨(hnum j hj).2.2.2.2.1,(hnum j hj).2.2.2.2.2.1⟩)];simp
   refine ⟨hmem,ezu_ok,Or.inr ⟨haU,ezk_ok,hrep1,hwok1,?_,?_,bud',fun j hj => by have:=hb15 j hj;simp only [bud'];omega,hcl',ezk⟩⟩
   · intro w hw;simp only [List.mem_cons] at hw
     rcases hw with rfl | rfl | hw
     · simp only [naW,Bool.true_eq_false,false_iff,Finset.mem_inter]
       intro ⟨_,hnaU⟩;exact hfr (zq _ _ (by rw [hSU];exact Finset.mem_insert_of_mem hnaU))
     · rw [hst _ ha_ws];simp [haU]
     · rw [hst w (hperm.symm.subset (by simp [hw]))];simp [hUsub w hw]
   · intro w hw hfrw;simp only [List.mem_cons] at hw
     rcases hw with rfl | rfl | hw
     · exact Bool.noConfusion hfrw
     · exact hidx _ ha_ws hfrw
     · exact hidx w (hperm.symm.subset (by simp [hw])) hfrw
 · have hrep1 : yd NN AA segsX segsY true ((naW :: rest).map Prod.fst) S1:=by
     refine ⟨?_,?_,?_⟩
     · simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
       refine ⟨fun p hp e => by obtain ⟨w,hw,rfl⟩:=hp;exact hna_not_ws w (hperm.symm.subset (by simp [hw])) e,hnd_p.2⟩
     · ext x;rw [hS1U,← hna_pack];simp only [List.mem_toFinset,List.mem_map,List.mem_cons,Finset.mem_insert]
       constructor
       · rintro ⟨_,⟨w,rfl | hw,rfl⟩,rfl⟩;exact Or.inl rfl;exact Or.inr (hUsub w hw)
       · rintro (rfl | hx)
         · exact ⟨naW.1,⟨naW,Or.inl rfl,rfl⟩,rfl⟩
         · rcases hUmem x hx with rfl | ⟨w,hw,rfl⟩
           · exact absurd hx haU
           · exact ⟨w.1,⟨w,Or.inr hw,rfl⟩,rfl⟩
     · intro p hp;simp only [List.map_cons,List.mem_cons] at hp
       rcases hp with rfl | hp
       · exact ⟨hnaG,hsa_eq⟩
       · obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hp
         exact hrep.2.2 w.1 (List.mem_map_of_mem (hperm.symm.subset (by simp [hw])))
   have hwok1 : ∀ w∈naW :: rest,ua NN P w:=by
     intro w hw;simp only [List.mem_cons] at hw
     rcases hw with rfl | hw
     · exact hna_wok
     · exact hwok w (hperm.symm.subset (by simp [hw]))
   have hnd1 : ((naW :: rest).map (fun w => za NN w.1.1)).Nodup:=by simpa [List.map_map,Function.comp_def] using hrep1.1
   have hmem1 : ∀ x,x∈S1 ↔ ∃ w∈naW :: rest,za NN w.1.1=x:=by
     intro x;rw [zd hrep1];simp only [List.mem_map];constructor
     · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩;exact ⟨w,hw,rfl⟩
     · rintro ⟨w,hw,rfl⟩;exact ⟨w.1,⟨w,hw,rfl⟩,rfl⟩
   have hle':=uf hP hnd1 hmem1 hwok1 hcl' hmin1 hk le_rfl
   have hcnt1 : ∀ j,yi (naW :: rest) j=yi ws j:=by
     intro j;rw [zl,yt hperm j,zl];rfl
   have hnum : ∀ j < P.length,
       fl a j ≤ 16 + bud j - yi ws j ∧
       16 ≤ 16 + bud' j - yi (naW :: rest) j∧16 + bud' j - yi (naW :: rest) j < 32 ∧
       16 + bud j - yi ws j - fl a j=16 + bud' j - yi (naW :: rest) j:=by
     intro j hj
     have q1:=hle j hj;have q2:=hle' j hj;have q3:=ml ha_ws j;have q4:=hb15 j hj
     have q5:=hcnt1 j;have q6:=uE a j
     simp only [bud'] at q2 ⊢;omega
   have ezu : zu=pk P.length (fun j => 16 + bud' j - yi (naW :: rest) j):=by
     simp only [zu];rw [hz,vR wa,ve]
     · exact zK fun j hj => (hnum j hj).2.2.2
     · intro j hj;exact (hnum j hj).1
   have ezu_ok : Nat.beq (Nat.land zu g) g=true:=by
     rw [ezu,nl,hg,yr (fun j hj => ⟨(hnum j hj).2.1,(hnum j hj).2.2.1⟩)];simp
   refine ⟨hmem,ezu_ok,Or.inl ⟨haU,hrep1,hwok1,?_,?_,bud',fun j hj => by have:=hb15 j hj;simp only [bud'];omega,hcl',ezu⟩⟩
   · intro w hw;simp only [List.mem_cons] at hw
     rcases hw with rfl | hw
     · simp only [naW,Bool.true_eq_false,false_iff,Finset.mem_inter]
       intro ⟨_,hnaU⟩;exact hfr (zq _ _ (by rw [hSU];exact Finset.mem_insert_of_mem hnaU))
     · rw [hst w (hperm.symm.subset (by simp [hw]))];simp [hUsub w hw]
   · intro w hw hfrw;simp only [List.mem_cons] at hw
     rcases hw with rfl | hw
     · exact Bool.noConfusion hfrw
     · exact hidx w (hperm.symm.subset (by simp [hw])) hfrw
theorem vi {NN AA g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
 (hA : AA < 2 ^ NN)
 (hP : ∀ j < P.length,P.getD j 0 &&& za NN (AA,AA)=P.getD j 0∧AA &&& P.getD j 0≠0∧AA &&& P.getD j 0≠P.getD j 0)
 (hg : g=pk P.length (fun _ => 16))
 {isNot : Bool} {next : Nat → Nat → List W → Bool}
 {ex k k0 t z : Nat} {ws r : List W} {S S1 St U : Finset Nat}
 {a b : W} {base : Nat} {d : Bool}
 (hs : zH NN AA segsX segsY P idxOf isNot (k + 1) t z ws S St)
 (hperm : ws.Perm (a :: b :: r)) (hbase : base=zg r)
 (hm : vL (za NN (AA,AA)) AA (k0 + 1) t S) (hk : k0 ≤ k) (he : isNot=pos' t)
 (hab : za NN a.1.1≠za NN b.1.1)
 (hSU : S=insert (za NN a.1.1) (insert (za NN b.1.1) U))
 (hS1U : S1=insert (op d (za NN a.1.1) (za NN b.1.1)) U)
 (hl1 : zC (za NN (AA,AA)) AA k0 t S1) (hsize : S.card + t + ex=k + 2)
 (hnext : ∀ ex' z' ws',zH NN AA segsX segsY P idxOf isNot k t z' ws' S1 (St∩U) → S1.card + t + ex'=k + 1 → next ex' z' ws'=true) :
 let wlo:=op d a.1.1.1 b.1.1.1
 let whi:=op d a.1.1.2 b.1.1.2
 let wfa:=bif d then a.2.1.1 &&& b.2.1.1 else a.2.1.1 ||| b.2.1.1
 let wfb:=bif d then a.2.1.2.1 ||| b.2.1.2.1 else a.2.1.2.1 &&& b.2.1.2.1
 vg AA g isNot next ex z ws r a b base wlo whi wfa wfb=true:=by
 intro wlo whi wfa wfb
 have ⟨hrep,hwok,hst,hidx,_,_,_,_⟩:=hs
 have ha_ws : a∈ws:=hperm.symm.subset (by simp)
 have hb_ws : b∈ws:=hperm.symm.subset (by simp)
 have haG:=(hrep.2.2 a.1 (List.mem_map_of_mem ha_ws)).1
 have hbG:=(hrep.2.2 b.1 (List.mem_map_of_mem hb_ws)).1
 have ha_lt:=zh hA haG.1.1
 have hb_lt:=zh hA hbG.1.1
 set w : Nat × Nat:=(wlo,whi)
 have hwG : um segsX segsY NN AA w:=by cases d;exact rA haG hbG;exact rS haG hbG
 have hw_pack : za NN w=op d (za NN a.1.1) (za NN b.1.1):=by
   cases d
   · exact zZ NN a.1.1 b.1.1 ha_lt hb_lt
   · exact uv NN a.1.1 b.1.1
 have hbi : Bi d (za NN a.1.1) (za NN b.1.1) S S1:=⟨hab,U,hSU,hS1U⟩
 have hsz1:=(yS (yj hbi hl1 hm.2)).1
 have hfr : za NN w∉C (za NN (AA,AA)) (S : Set Nat):=by rw [hw_pack];exact zI hbi hl1 hm.2
 have hw_ne0 : w≠(0,0):=fun e => hfr (Or.inr (Or.inl (by rw [e,mi])))
 have hw_neA : w≠(AA,AA):=fun e => hfr (Or.inr (Or.inr (by rw [e];rfl)))
 have hw_not_mem : vo wlo whi ws=false:=by
   rw [Bool.eq_false_iff];intro h
   obtain ⟨q,hq,hqw⟩:=(mj wlo whi ws).mp h
   exact hfr (zq _ _ ((zd hrep).mpr ⟨q.1,List.mem_map_of_mem hq,by rw [hqw]⟩))
 have hbe0 : (Bool.rec (motive:=fun _ => Bool) false (Nat.beq whi 0) (Nat.beq wlo 0) : Bool)=false:=by
   rw [bR];cases h1 : Nat.beq wlo 0
   · rfl
   · cases h2 : Nat.beq whi 0
     · rfl
     · exact absurd (Prod.ext (Nat.eq_of_beq_eq_true h1) (Nat.eq_of_beq_eq_true h2)) hw_ne0
 have hbeA : (Bool.rec (motive:=fun _ => Bool) false (Nat.beq whi AA) (Nat.beq wlo AA) : Bool)=false:=by
   rw [bR];cases h1 : Nat.beq wlo AA
   · rfl
   · cases h2 : Nat.beq whi AA
     · rfl
     · exact absurd (Prod.ext (Nat.eq_of_beq_eq_true h1) (Nat.eq_of_beq_eq_true h2)) hw_neA
 set wfc : Nat:=wfa ||| wfb
 set sw : Nat:=uo isNot AA w
 set v : Nat:=Nat.lor sw base
 set nw : W:=((w,sw),((wfa,wfb,wfc),(true,15)))
 have hnw_wok : ua NN P nw:=by
   cases d
   · exact rO ha_lt hb_lt (hwok _ ha_ws) (hwok _ hb_ws) sw true 15
   · exact ki (hwok _ ha_ws) (hwok _ hb_ws) sw true 15
 have hrep_p:=vf (hperm.symm.map Prod.fst) hrep
 have hnd_p:=hrep_p.1
 simp only [List.map_cons,List.nodup_cons,List.mem_cons,List.mem_map,not_or,not_exists,not_and] at hnd_p
 have ha_not_r : ∀ q∈r,za NN q.1.1≠za NN a.1.1:=fun q hq e => hnd_p.1.2 q.1 ⟨q,hq,rfl⟩ e
 have hb_not_r : ∀ q∈r,za NN q.1.1≠za NN b.1.1:=fun q hq e => hnd_p.2.1 q.1 ⟨q,hq,rfl⟩ e
 have hw_not_ws : ∀ q∈ws,za NN q.1.1≠za NN w:=fun q hq e => hfr (zq _ _ ((zd hrep).mpr ⟨q.1,List.mem_map_of_mem hq,e⟩))
 have hUsub : ∀ q∈r,za NN q.1.1∈U:=by
   intro q hq
   have : za NN q.1.1∈S:=(zd hrep).mpr ⟨q.1,List.mem_map_of_mem (hperm.symm.subset (by simp [hq])),rfl⟩
   rw [hSU] at this;simp at this;exact (this.resolve_left (ha_not_r q hq)).resolve_left (hb_not_r q hq)
 have hUmem : ∀ x∈U,x=za NN a.1.1∨x=za NN b.1.1∨∃ q∈r,za NN q.1.1=x:=by
   intro x hx
   have : x∈S:=by rw [hSU];simp [hx]
   obtain ⟨p,hp,rfl⟩:=(zd hrep_p).mp this
   simp only [List.map_cons,List.mem_cons,List.mem_map] at hp
   rcases hp with rfl | rfl | ⟨q,hq,rfl⟩
   · exact Or.inl rfl
   · exact Or.inr (Or.inl rfl)
   · exact Or.inr (Or.inr ⟨q,hq,rfl⟩)
 have hcard_ws : S.card=r.length + 2:=by have:=zw hrep_p;simp at this;exact this
 have hnw_not_U : za NN w∉U:=fun h => hfr (zq _ _ (by rw [hSU];simp [h]))
 change (Bool.rec (motive:=fun _ => Bool)
   (Bool.rec (motive:=fun _ => Bool)
     (Bool.rec (motive:=fun _ => Bool)
       (st wfa (fun wfa' => st wfb (fun wfb' =>
         st (Nat.lor wfa' wfb') (fun wfc' =>
           st (Nat.sub (Nat.add z (Nat.land a.2.1.2.2 b.2.1.2.2)) wfc') (fun z0' =>
             Bool.rec (motive:=fun _ => Bool) false
               (st (uo isNot AA w) (fun sw' =>
                 st (Nat.lor sw' base) (fun v' =>
                   let nw' : W:=((w,sw'),((wfa',wfb',wfc'),(true,15)))
                   Bool.rec (motive:=fun _ => Bool)
                     (Nat.rec (motive:=fun _ => Bool) false (fun ex1 _ =>
                       Bool.rec (motive:=fun _ => Bool)
                         (Bool.rec (motive:=fun _ => Bool)
                           (Nat.rec (motive:=fun _ => Bool) false (fun ex2 _ =>
                             Bool.rec (motive:=fun _ => Bool) false
                               (st (Nat.sub (Nat.sub z0' a.2.1.2.2) b.2.1.2.2) (fun z2 =>
                                 Bool.rec (motive:=fun _ => Bool) false (next ex2 z2 (nw' :: a :: b :: r)) (Nat.beq (Nat.land z2 g) g)))
                               (Nat.beq (Nat.lor (Nat.lor v' a.1.2) b.1.2) AA)) ex1)
                           true
                           (Bool.rec (motive:=fun _ => Bool) false
                             (st (Nat.sub z0' b.2.1.2.2) (fun z1 =>
                               Bool.rec (motive:=fun _ => Bool) false (next ex1 z1 (nw' :: b :: r)) (Nat.beq (Nat.land z1 g) g)))
                             (Nat.beq (Nat.lor v' b.1.2) AA)))
                         true
                         (Bool.rec (motive:=fun _ => Bool) false
                           (st (Nat.sub z0' a.2.1.2.2) (fun z1 =>
                             Bool.rec (motive:=fun _ => Bool) false (next ex1 z1 (nw' :: a :: r)) (Nat.beq (Nat.land z1 g) g)))
                           (Nat.beq (Nat.lor v' a.1.2) AA))) ex)
                     true
                     (Bool.rec (motive:=fun _ => Bool) false
                       (next ex z0' (nw' :: r))
                       (Nat.beq v' AA)))))
               (Nat.beq (Nat.land z0' g) g))))))
       false (vo wlo whi ws))
     false (Bool.rec (motive:=fun _ => Bool) false (Nat.beq whi AA) (Nat.beq wlo AA)))
   false (Bool.rec (motive:=fun _ => Bool) false (Nat.beq whi 0) (Nat.beq wlo 0)) : Bool)=true
 rw [bR,hbe0,Bool.cond_false,bR,hbeA,Bool.cond_false,bR,hw_not_mem,Bool.cond_false,ze,ze,ze,ze];by_cases haU : za NN a.1.1∈U
 · by_cases hbU : za NN b.1.1∈U
   · have hrep1 : yd NN AA segsX segsY isNot ((nw :: a :: b :: r).map Prod.fst) S1:=by
       refine ⟨?_,?_,?_⟩
       · simp only [List.map_cons,List.nodup_cons,List.mem_cons,List.mem_map,not_or,not_exists,not_and]
         refine ⟨⟨hw_not_ws a ha_ws ∘ Eq.symm,hw_not_ws b hb_ws ∘ Eq.symm,
           fun p hp e => by obtain ⟨q,hq,rfl⟩:=hp;exact hw_not_ws q (hperm.symm.subset (by simp [hq])) e⟩,hnd_p⟩
       · ext x;rw [hS1U,← hw_pack];simp only [List.mem_toFinset,List.mem_map,List.mem_cons,Finset.mem_insert]
         constructor
         · rintro ⟨_,⟨q,rfl | rfl | rfl | hq,rfl⟩,rfl⟩;exact Or.inl rfl;exact Or.inr haU;exact Or.inr hbU;exact Or.inr (hUsub q hq)
         · rintro (rfl | hx)
           · exact ⟨nw.1,⟨nw,Or.inl rfl,rfl⟩,rfl⟩
           · rcases hUmem x hx with rfl | rfl | ⟨q,hq,rfl⟩
             · exact ⟨a.1,⟨a,Or.inr (Or.inl rfl),rfl⟩,rfl⟩
             · exact ⟨b.1,⟨b,Or.inr (Or.inr (Or.inl rfl)),rfl⟩,rfl⟩
             · exact ⟨q.1,⟨q,Or.inr (Or.inr (Or.inr hq)),rfl⟩,rfl⟩
       · intro p hp;simp only [List.map_cons,List.mem_cons] at hp
         rcases hp with rfl | rfl | rfl | hp
         · exact ⟨hwG,rfl⟩
         · exact hrep.2.2 a.1 (List.mem_map_of_mem ha_ws)
         · exact hrep.2.2 b.1 (List.mem_map_of_mem hb_ws)
         · obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
           exact hrep.2.2 q.1 (List.mem_map_of_mem (hperm.symm.subset (by simp [hq])))
     have hwok1 : ∀ p∈nw :: a :: b :: r,ua NN P p:=by
       intro p hp;simp only [List.mem_cons] at hp
       rcases hp with rfl | rfl | rfl | hp;exact hnw_wok;exact hwok _ ha_ws;exact hwok _ hb_ws;exact hwok p (hperm.symm.subset (by simp [hp]))
     have hst1 : ∀ p∈nw :: a :: b :: r,p.2.2.1=false ↔ za NN p.1.1∈St∩U:=by
       intro p hp;simp only [List.mem_cons] at hp
       rcases hp with rfl | rfl | rfl | hp
       · simp [nw,hnw_not_U]
       · rw [hst _ ha_ws];simp [haU]
       · rw [hst _ hb_ws];simp [hbU]
       · rw [hst p (hperm.symm.subset (by simp [hp]))];simp [hUsub p hp]
     have hidx1 : ∀ p∈nw :: a :: b :: r,p.2.2.1=false → p.2.2.2=idxOf (za NN p.1.1):=by
       intro p hp hf;simp only [List.mem_cons] at hp
       rcases hp with rfl | rfl | rfl | hp
       · exact Bool.noConfusion hf
       · exact hidx _ ha_ws hf
       · exact hidx _ hb_ws hf
       · exact hidx p (hperm.symm.subset (by simp [hp])) hf
     have hcnt : ∀ j,yi (nw :: a :: b :: r) j + 0 + 0=fl nw j + yi ws j:=by
       intro j;rw [zl,yt hperm j];simp [zl]
     have hzstep:=vz (ka:=true) (kb:=true) hA hP hg hs hperm hm hk hab hSU hS1U hl1 hw_pack hnw_wok hrep1 hcnt hwok1 hst1 hidx1
     rw [no wfa wfb];simp only [rQ,nl,rh]
     rw [bR,show Nat.beq ((z + (a.2.1.2.2 &&& b.2.1.2.2) - wfc) &&& g) g=true from by simpa [nl,nw,wfc] using hzstep.1,Bool.cond_true,ze,ze]
     have hcard1 : S1.card=r.length + 3:=by have:=zw hrep1;simp at this;exact this
     obtain ⟨ex1,rfl⟩ : ∃ e1,ex=e1 + 1:=⟨ex - 1,by omega⟩
     obtain ⟨ex2,rfl⟩ : ∃ e2,ex1=e2 + 1:=⟨ex1 - 1,by omega⟩
     have hcov:=yk hA hrep1 hl1 he
     have hvab : Nat.lor (Nat.lor v a.1.2) b.1.2=AA:=by
       rw [← hcov];simp only [v,hbase,yF]
       change Nat.lor (Nat.lor (Nat.lor sw (vH (r.map Prod.fst))) a.1.2) b.1.2 =
         Nat.lor sw (Nat.lor a.1.2 (Nat.lor b.1.2 (vH (r.map Prod.fst))))
       simp only [no];grind
     refine zb (Or.inr (zb (Or.inr (zb (Or.inr ?_)))))
     dsimp only
     rw [bR,hvab,Nat.beq_refl,Bool.cond_true,ze,bR,
       show Nat.beq ((z + (a.2.1.2.2 &&& b.2.1.2.2) - wfc - a.2.1.2.2 - b.2.1.2.2) &&& g) g=true from by simpa [nl,nw,wfc] using hzstep.2.2.2.1,Bool.cond_true]
     exact hnext ex2 _ (nw :: a :: b :: r) (by simpa [nw,wfc] using hzstep.2.2.2.2) (by omega)
   · have hrep1 : yd NN AA segsX segsY isNot ((nw :: a :: r).map Prod.fst) S1:=by
       refine ⟨?_,?_,?_⟩
       · simp only [List.map_cons,List.nodup_cons,List.mem_cons,List.mem_map,not_or,not_exists,not_and]
         refine ⟨⟨hw_not_ws a ha_ws ∘ Eq.symm,
           fun p hp e => by obtain ⟨q,hq,rfl⟩:=hp;exact hw_not_ws q (hperm.symm.subset (by simp [hq])) e⟩,
           fun p hp e => by obtain ⟨q,hq,rfl⟩:=hp;exact ha_not_r q hq e,hnd_p.2.2⟩
       · ext x;rw [hS1U,← hw_pack];simp only [List.mem_toFinset,List.mem_map,List.mem_cons,Finset.mem_insert]
         constructor
         · rintro ⟨_,⟨q,rfl | rfl | hq,rfl⟩,rfl⟩;exact Or.inl rfl;exact Or.inr haU;exact Or.inr (hUsub q hq)
         · rintro (rfl | hx)
           · exact ⟨nw.1,⟨nw,Or.inl rfl,rfl⟩,rfl⟩
           · rcases hUmem x hx with rfl | rfl | ⟨q,hq,rfl⟩
             · exact ⟨a.1,⟨a,Or.inr (Or.inl rfl),rfl⟩,rfl⟩
             · exact absurd hx hbU
             · exact ⟨q.1,⟨q,Or.inr (Or.inr hq),rfl⟩,rfl⟩
       · intro p hp;simp only [List.map_cons,List.mem_cons] at hp
         rcases hp with rfl | rfl | hp
         · exact ⟨hwG,rfl⟩
         · exact hrep.2.2 a.1 (List.mem_map_of_mem ha_ws)
         · obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
           exact hrep.2.2 q.1 (List.mem_map_of_mem (hperm.symm.subset (by simp [hq])))
     have hwok1 : ∀ p∈nw :: a :: r,ua NN P p:=by
       intro p hp;simp only [List.mem_cons] at hp
       rcases hp with rfl | rfl | hp;exact hnw_wok;exact hwok _ ha_ws;exact hwok p (hperm.symm.subset (by simp [hp]))
     have hst1 : ∀ p∈nw :: a :: r,p.2.2.1=false ↔ za NN p.1.1∈St∩U:=by
       intro p hp;simp only [List.mem_cons] at hp
       rcases hp with rfl | rfl | hp
       · simp [nw,hnw_not_U]
       · rw [hst _ ha_ws];simp [haU]
       · rw [hst p (hperm.symm.subset (by simp [hp]))];simp [hUsub p hp]
     have hidx1 : ∀ p∈nw :: a :: r,p.2.2.1=false → p.2.2.2=idxOf (za NN p.1.1):=by
       intro p hp hf;simp only [List.mem_cons] at hp
       rcases hp with rfl | rfl | hp
       · exact Bool.noConfusion hf
       · exact hidx _ ha_ws hf
       · exact hidx p (hperm.symm.subset (by simp [hp])) hf
     have hcnt : ∀ j,yi (nw :: a :: r) j + 0 + fl b j=fl nw j + yi ws j:=by
       intro j;rw [zl,zl,yt hperm j,zl,zl];omega
     have hzstep:=vz (ka:=true) (kb:=false) hA hP hg hs hperm hm hk hab hSU hS1U hl1 hw_pack hnw_wok hrep1 hcnt hwok1 hst1 hidx1
     rw [no wfa wfb];simp only [rQ,nl,rh]
     rw [bR,show Nat.beq ((z + (a.2.1.2.2 &&& b.2.1.2.2) - wfc) &&& g) g=true from by simpa [nl,nw,wfc] using hzstep.1,Bool.cond_true,ze,ze]
     have hcard1 : S1.card=r.length + 2:=by have:=zw hrep1;simp at this;exact this
     obtain ⟨ex1,rfl⟩ : ∃ e1,ex=e1 + 1:=⟨ex - 1,by omega⟩
     have hcov:=yk hA hrep1 hl1 he
     have hva : Nat.lor v a.1.2=AA:=by
       rw [← hcov];simp only [v,hbase,yF];change Nat.lor (Nat.lor sw (vH (r.map Prod.fst))) a.1.2=Nat.lor sw (Nat.lor a.1.2 (vH (r.map Prod.fst)));simp only [no];grind
     refine zb (Or.inr (zb (Or.inl ?_)))
     rw [bR,hva,Nat.beq_refl,Bool.cond_true,ze,bR,
       show Nat.beq ((z + (a.2.1.2.2 &&& b.2.1.2.2) - wfc - a.2.1.2.2) &&& g) g=true from by simpa [nl,nw,wfc] using hzstep.2.1 rfl,Bool.cond_true]
     exact hnext ex1 _ (nw :: a :: r) (by simpa [nw,wfc] using hzstep.2.2.2.2) (by omega)
 · by_cases hbU : za NN b.1.1∈U
   · have hrep1 : yd NN AA segsX segsY isNot ((nw :: b :: r).map Prod.fst) S1:=by
       refine ⟨?_,?_,?_⟩
       · simp only [List.map_cons,List.nodup_cons,List.mem_cons,List.mem_map,not_or,not_exists,not_and]
         refine ⟨⟨hw_not_ws b hb_ws ∘ Eq.symm,
           fun p hp e => by obtain ⟨q,hq,rfl⟩:=hp;exact hw_not_ws q (hperm.symm.subset (by simp [hq])) e⟩,
           hnd_p.2.1,hnd_p.2.2⟩
       · ext x;rw [hS1U,← hw_pack];simp only [List.mem_toFinset,List.mem_map,List.mem_cons,Finset.mem_insert]
         constructor
         · rintro ⟨_,⟨q,rfl | rfl | hq,rfl⟩,rfl⟩;exact Or.inl rfl;exact Or.inr hbU;exact Or.inr (hUsub q hq)
         · rintro (rfl | hx)
           · exact ⟨nw.1,⟨nw,Or.inl rfl,rfl⟩,rfl⟩
           · rcases hUmem x hx with rfl | rfl | ⟨q,hq,rfl⟩
             · exact absurd hx haU
             · exact ⟨b.1,⟨b,Or.inr (Or.inl rfl),rfl⟩,rfl⟩
             · exact ⟨q.1,⟨q,Or.inr (Or.inr hq),rfl⟩,rfl⟩
       · intro p hp;simp only [List.map_cons,List.mem_cons] at hp
         rcases hp with rfl | rfl | hp
         · exact ⟨hwG,rfl⟩
         · exact hrep.2.2 b.1 (List.mem_map_of_mem hb_ws)
         · obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
           exact hrep.2.2 q.1 (List.mem_map_of_mem (hperm.symm.subset (by simp [hq])))
     have hwok1 : ∀ p∈nw :: b :: r,ua NN P p:=by
       intro p hp;simp only [List.mem_cons] at hp
       rcases hp with rfl | rfl | hp;exact hnw_wok;exact hwok _ hb_ws;exact hwok p (hperm.symm.subset (by simp [hp]))
     have hst1 : ∀ p∈nw :: b :: r,p.2.2.1=false ↔ za NN p.1.1∈St∩U:=by
       intro p hp;simp only [List.mem_cons] at hp
       rcases hp with rfl | rfl | hp
       · simp [nw,hnw_not_U]
       · rw [hst _ hb_ws];simp [hbU]
       · rw [hst p (hperm.symm.subset (by simp [hp]))];simp [hUsub p hp]
     have hidx1 : ∀ p∈nw :: b :: r,p.2.2.1=false → p.2.2.2=idxOf (za NN p.1.1):=by
       intro p hp hf;simp only [List.mem_cons] at hp
       rcases hp with rfl | rfl | hp
       · exact Bool.noConfusion hf
       · exact hidx _ hb_ws hf
       · exact hidx p (hperm.symm.subset (by simp [hp])) hf
     have hcnt : ∀ j,yi (nw :: b :: r) j + fl a j + 0=fl nw j + yi ws j:=by
       intro j;rw [zl,zl,yt hperm j,zl,zl];omega
     have hzstep:=vz (ka:=false) (kb:=true) hA hP hg hs hperm hm hk hab hSU hS1U hl1 hw_pack hnw_wok hrep1 hcnt hwok1 hst1 hidx1
     rw [no wfa wfb];simp only [rQ,nl,rh]
     rw [bR,show Nat.beq ((z + (a.2.1.2.2 &&& b.2.1.2.2) - wfc) &&& g) g=true from by simpa [nl,nw,wfc] using hzstep.1,Bool.cond_true,ze,ze]
     have hcard1 : S1.card=r.length + 2:=by have:=zw hrep1;simp at this;exact this
     obtain ⟨ex1,rfl⟩ : ∃ e1,ex=e1 + 1:=⟨ex - 1,by omega⟩
     have hcov:=yk hA hrep1 hl1 he
     have hvb : Nat.lor v b.1.2=AA:=by
       rw [← hcov];simp only [v,hbase,yF];change Nat.lor (Nat.lor sw (vH (r.map Prod.fst))) b.1.2=Nat.lor sw (Nat.lor b.1.2 (vH (r.map Prod.fst)));simp only [no];grind
     refine zb (Or.inr (zb (Or.inr (zb (Or.inl ?_)))))
     rw [bR,hvb,Nat.beq_refl,Bool.cond_true,ze,bR,
       show Nat.beq ((z + (a.2.1.2.2 &&& b.2.1.2.2) - wfc - b.2.1.2.2) &&& g) g=true from by simpa [nl,nw,wfc] using hzstep.2.2.1 rfl,Bool.cond_true]
     exact hnext ex1 _ (nw :: b :: r) (by simpa [nw,wfc] using hzstep.2.2.2.2) (by omega)
   · have hrep1 : yd NN AA segsX segsY isNot ((nw :: r).map Prod.fst) S1:=by
       refine ⟨?_,?_,?_⟩
       · simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
         exact ⟨fun p hp e => by obtain ⟨q,hq,rfl⟩:=hp;exact hw_not_ws q (hperm.symm.subset (by simp [hq])) e,hnd_p.2.2⟩
       · ext x;rw [hS1U,← hw_pack];simp only [List.mem_toFinset,List.mem_map,List.mem_cons,Finset.mem_insert]
         constructor
         · rintro ⟨_,⟨q,rfl | hq,rfl⟩,rfl⟩;exact Or.inl rfl;exact Or.inr (hUsub q hq)
         · rintro (rfl | hx)
           · exact ⟨nw.1,⟨nw,Or.inl rfl,rfl⟩,rfl⟩
           · rcases hUmem x hx with rfl | rfl | ⟨q,hq,rfl⟩
             · exact absurd hx haU
             · exact absurd hx hbU
             · exact ⟨q.1,⟨q,Or.inr hq,rfl⟩,rfl⟩
       · intro p hp;simp only [List.map_cons,List.mem_cons] at hp
         rcases hp with rfl | hp
         · exact ⟨hwG,rfl⟩
         · obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
           exact hrep.2.2 q.1 (List.mem_map_of_mem (hperm.symm.subset (by simp [hq])))
     have hwok1 : ∀ p∈nw :: r,ua NN P p:=by
       intro p hp;simp only [List.mem_cons] at hp
       rcases hp with rfl | hp;exact hnw_wok;exact hwok p (hperm.symm.subset (by simp [hp]))
     have hst1 : ∀ p∈nw :: r,p.2.2.1=false ↔ za NN p.1.1∈St∩U:=by
       intro p hp;simp only [List.mem_cons] at hp
       rcases hp with rfl | hp
       · simp [nw,hnw_not_U]
       · rw [hst p (hperm.symm.subset (by simp [hp]))];simp [hUsub p hp]
     have hidx1 : ∀ p∈nw :: r,p.2.2.1=false → p.2.2.2=idxOf (za NN p.1.1):=by
       intro p hp hf;simp only [List.mem_cons] at hp
       rcases hp with rfl | hp
       · exact Bool.noConfusion hf
       · exact hidx p (hperm.symm.subset (by simp [hp])) hf
     have hcnt : ∀ j,yi (nw :: r) j + fl a j + fl b j=fl nw j + yi ws j:=by
       intro j;rw [zl,yt hperm j,zl,zl];omega
     have hzstep:=vz (ka:=false) (kb:=false) hA hP hg hs hperm hm hk hab hSU hS1U hl1 hw_pack hnw_wok hrep1 hcnt hwok1 hst1 hidx1
     rw [no wfa wfb];simp only [rQ,nl,rh]
     rw [bR,show Nat.beq ((z + (a.2.1.2.2 &&& b.2.1.2.2) - wfc) &&& g) g=true from by simpa [nl,nw,wfc] using hzstep.1,Bool.cond_true,ze,ze]
     have hcard1 : S1.card=r.length + 1:=by have:=zw hrep1;simp at this;exact this
     have hcov:=yk hA hrep1 hl1 he
     have hv0 : v=AA:=by rw [← hcov];simp only [v,hbase,yF];rfl
     refine zb (Or.inl ?_)
     rw [bR,show Nat.lor (uo isNot AA w) base=AA from hv0,Nat.beq_refl,Bool.cond_true]
     exact hnext ex _ (nw :: r) (by simpa [nw,wfc] using hzstep.2.2.2.2) (by omega)
theorem yf {NN AA g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
 (hA : AA < 2 ^ NN)
 (hP : ∀ j < P.length,P.getD j 0 &&& za NN (AA,AA)=P.getD j 0∧AA &&& P.getD j 0≠0∧AA &&& P.getD j 0≠P.getD j 0)
 (hg : g=pk P.length (fun _ => 16))
 {isNot : Bool} {next : Nat → Nat → List W → Bool}
 {ex k k0 t z : Nat} {ws r : List W} {S S1 St U : Finset Nat}
 {a b : W} {base : Nat} {d : Bool}
 (hs : zH NN AA segsX segsY P idxOf isNot (k + 1) t z ws S St)
 (hperm : ws.Perm (a :: b :: r)) (hbase : base=zg r)
 (hm : vL (za NN (AA,AA)) AA (k0 + 1) t S) (hk : k0 ≤ k) (he : isNot=pos' t)
 (hab : za NN a.1.1≠za NN b.1.1)
 (hSU : S=insert (za NN a.1.1) (insert (za NN b.1.1) U))
 (hS1U : S1=insert (op d (za NN a.1.1) (za NN b.1.1)) U)
 (hl1 : zC (za NN (AA,AA)) AA k0 t S1) (hsize : S.card + t + ex=k + 2)
 (hnext : ∀ ex' z' ws',zH NN AA segsX segsY P idxOf isNot k t z' ws' S1 (St∩U) → S1.card + t + ex'=k + 1 → next ex' z' ws'=true) :
 yu AA g isNot next ex z ws r a b base=true:=by
 have h:=vi hA hP hg hs hperm hbase hm hk he hab hSU hS1U hl1 hsize hnext
 change (Bool.rec (motive:=fun _ => Bool)
   (st (Nat.lor a.1.1.1 b.1.1.1) (fun olo => st (Nat.lor a.1.1.2 b.1.1.2) (fun ohi =>
     vg AA g isNot next ex z ws r a b base olo ohi (Nat.land a.2.1.1 b.2.1.1) (Nat.lor a.2.1.2.1 b.2.1.2.1))))
   true
   (st (Nat.land a.1.1.1 b.1.1.1) (fun alo => st (Nat.land a.1.1.2 b.1.1.2) (fun ahi =>
     vg AA g isNot next ex z ws r a b base alo ahi (Nat.lor a.2.1.1 b.2.1.1) (Nat.land a.2.1.2.1 b.2.1.2.1)))) : Bool)=true
 cases d
 · exact zb (Or.inl (by rw [ze,ze];exact h))
 · exact zb (Or.inr (by rw [ze,ze];exact h))
theorem yg {NN AA g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
 (hA : AA < 2 ^ NN)
 (hP : ∀ j < P.length,P.getD j 0 &&& za NN (AA,AA)=P.getD j 0∧AA &&& P.getD j 0≠0∧AA &&& P.getD j 0≠P.getD j 0)
 (hg : g=pk P.length (fun _ => 16))
 {isNot : Bool} {nextK : Nat → Nat → Nat → List W → Bool}
 {ex k k0 t z pkey : Nat} {ws r : List W} {S S1 St U : Finset Nat}
 {a b : W} {base : Nat} {d : Bool}
 (hs : zH NN AA segsX segsY P idxOf isNot (k + 1) t z ws S St)
 (hperm : ws.Perm (a :: b :: r)) (hbase : base=zg r)
 (hm : vL (za NN (AA,AA)) AA (k0 + 1) t S) (hk : k0 ≤ k) (he : isNot=pos' t)
 (hab : za NN a.1.1≠za NN b.1.1)
 (hSU : S=insert (za NN a.1.1) (insert (za NN b.1.1) U))
 (hS1U : S1=insert (op d (za NN a.1.1) (za NN b.1.1)) U)
 (hl1 : zC (za NN (AA,AA)) AA k0 t S1) (hsize : S.card + t + ex=k + 2)
 (hkey_gt : pkey < zG d a.2.2.2 b.2.2.2)
 (hnext : ∀ ex' z' ws',zH NN AA segsX segsY P idxOf isNot k t z' ws' S1 (St∩U) → S1.card + t + ex'=k + 1 →
 nextK (zG d a.2.2.2 b.2.2.2) ex' z' ws'=true) :
 zT AA g isNot nextK ex z pkey ws r a b base=true:=by
 have h:=vi (next:=nextK (zG d a.2.2.2 b.2.2.2)) hA hP hg hs hperm hbase hm hk he hab hSU hS1U hl1 hsize hnext
 have hble : Nat.ble (zG d a.2.2.2 b.2.2.2) pkey=false:=by
   rw [Bool.eq_false_iff];intro h1;have:=Nat.le_of_ble_eq_true h1;omega
 change (Bool.rec (motive:=fun _ => Bool)
   (st (zG true a.2.2.2 b.2.2.2) (fun k1 =>
     Bool.rec (motive:=fun _ => Bool)
       (st (Nat.lor a.1.1.1 b.1.1.1) (fun olo => st (Nat.lor a.1.1.2 b.1.1.2) (fun ohi =>
         vg AA g isNot (nextK k1) ex z ws r a b base olo ohi (Nat.land a.2.1.1 b.2.1.1) (Nat.lor a.2.1.2.1 b.2.1.2.1))))
       false (Nat.ble k1 pkey)))
   true
   (st (zG false a.2.2.2 b.2.2.2) (fun k0 =>
     Bool.rec (motive:=fun _ => Bool)
       (st (Nat.land a.1.1.1 b.1.1.1) (fun alo => st (Nat.land a.1.1.2 b.1.1.2) (fun ahi =>
         vg AA g isNot (nextK k0) ex z ws r a b base alo ahi (Nat.lor a.2.1.1 b.2.1.1) (Nat.land a.2.1.2.1 b.2.1.2.1))))
       false (Nat.ble k0 pkey))) : Bool)=true
 cases d
 · refine zb (Or.inl ?_);rw [ze,bR,hble,Bool.cond_false,ze,ze];exact h
 · refine zb (Or.inr ?_);rw [ze,bR,hble,Bool.cond_false,ze,ze];exact h
theorem ug {AA g : Nat} {isNot : Bool} {nextK : Nat → Nat → Nat → List W → Bool}
   {ex z pkey : Nat} {ws : List W} {a : W} {pre : List W} {preC : Nat} (hpre : preC=zg pre) :
   ∀ (rem mid : List W) (midC : Nat),midC=zg mid →
     ∀ (q : W) (l1 l2 : List W),rem=l1 ++ q :: l2 → q.2.2.1=false →
     zT AA g isNot nextK ex z pkey ws (zc pre (zc (l1.reverse ++ mid) l2)) a q
       (Nat.lor (Nat.lor preC (zg (l1.reverse ++ mid))) (zg l2))=true →
     yK AA g isNot nextK ex z pkey ws a pre preC rem mid midC=true:=by
 intro rem;induction rem with
 | nil => intro _ _ _ _ l1 _ heq;cases l1 <;> simp at heq
 | cons x tail ih =>
   intro mid midC hmid q l1 l2 heq hqfr htry
   change (Bool.rec (motive:=fun _ => Bool)
     (st (Nat.lor midC x.1.2) (fun midC' => yK AA g isNot nextK ex z pkey ws a pre preC tail (x :: mid) midC'))
     true
     (Bool.rec (motive:=fun _ => Bool)
       (st (Nat.lor (Nat.lor preC midC) (zg tail)) (fun base =>
         zT AA g isNot nextK ex z pkey ws (zc pre (zc mid tail)) a x base))
       false x.2.2.1) : Bool)=true
   cases l1 with
   | nil =>
     simp only [List.nil_append,List.cons.injEq] at heq;obtain ⟨rfl,rfl⟩:=heq
     refine zb (Or.inl ?_);rw [bR,hqfr,Bool.cond_false,ze,hmid];simpa using htry
   | cons y l1' =>
     simp only [List.cons_append,List.cons.injEq] at heq;obtain ⟨rfl,rfl⟩:=heq
     refine zb (Or.inr ?_);rw [ze]
     refine ih (x :: mid) (Nat.lor midC x.1.2) (by rw [hmid];change Nat.lor (zg mid) x.1.2=Nat.lor x.1.2 (zg mid);simp [no,Nat.or_comm]) q l1' l2 rfl hqfr ?_
     simpa [List.reverse_cons,List.append_assoc] using htry
theorem yZ {AA g : Nat} {isNot : Bool} {nextK : Nat → Nat → Nat → List W → Bool}
   {ex z pkey : Nat} {ws : List W} :
   ∀ (cur pre : List W) (preC : Nat),preC=zg pre →
     ∀ (p q : W) (l0 l1 l2 : List W),cur=l0 ++ p :: l1 ++ q :: l2 → p.2.2.1=false → q.2.2.1=false →
     zT AA g isNot nextK ex z pkey ws (zc (l0.reverse ++ pre) (zc l1.reverse l2)) p q
       (zg (zc (l0.reverse ++ pre) (zc l1.reverse l2)))=true →
     yv AA g isNot nextK ex z pkey ws cur pre preC=true:=by
 intro cur;induction cur with
 | nil => intro _ _ _ _ _ l0 _ _ heq;cases l0 <;> simp at heq
 | cons x rest ih =>
   intro pre preC hpre p q l0 l1 l2 heq hpfr hqfr htry
   change (Bool.rec (motive:=fun _ => Bool)
     (st (Nat.lor preC x.1.2) (fun preC' => yv AA g isNot nextK ex z pkey ws rest (x :: pre) preC'))
     true
     (Bool.rec (motive:=fun _ => Bool)
       (yK AA g isNot nextK ex z pkey ws x pre preC rest [] 0)
       false x.2.2.1) : Bool)=true
   cases l0 with
   | nil =>
     simp only [List.nil_append,List.cons_append,List.cons.injEq] at heq;obtain ⟨rfl,rfl⟩:=heq
     refine zb (Or.inl ?_);rw [bR,hpfr,Bool.cond_false]
     refine ug hpre (l1 ++ q :: l2) [] 0 rfl q l1 l2 rfl hqfr ?_
     have hr : zg (zc pre (zc (l1.reverse ++ []) l2))=Nat.lor (Nat.lor preC (zg (l1.reverse ++ []))) (zg l2):=by
       rw [zm,zm,zN,zN,zU,zU,hpre];simp [no,Nat.or_assoc]
     rw [← hr];simpa using htry
   | cons y l0' =>
     simp only [List.cons_append,List.cons.injEq] at heq;obtain ⟨rfl,rfl⟩:=heq
     refine zb (Or.inr ?_);rw [ze]
     refine ih (x :: pre) (Nat.lor preC x.1.2) (by rw [hpre];change Nat.lor (zg pre) x.1.2=Nat.lor x.1.2 (zg pre);simp [no,Nat.or_comm]) p q l0' l1 l2 rfl hpfr hqfr ?_
     simpa [List.reverse_cons,List.append_assoc] using htry
theorem uh {AA g : Nat} {isNot : Bool} {next : Nat → Nat → List W → Bool}
   {ex z : Nat} {ws : List W} {a : W} {pre : List W} {preC : Nat} (hpre : preC=zg pre) :
   ∀ (rem mid : List W) (midC : Nat),midC=zg mid →
     ∀ (q : W) (l1 l2 : List W),rem=l1 ++ q :: l2 → (a.2.2.1=true∨q.2.2.1=true) →
     yu AA g isNot next ex z ws (zc pre (zc (l1.reverse ++ mid) l2)) a q
       (Nat.lor (Nat.lor preC (zg (l1.reverse ++ mid))) (zg l2))=true →
     yL AA g isNot next ex z ws a pre preC rem mid midC=true:=by
 intro rem;induction rem with
 | nil => intro _ _ _ _ l1 _ heq;cases l1 <;> simp at heq
 | cons x tail ih =>
   intro mid midC hmid q l1 l2 heq hfr htry
   change (Bool.rec (motive:=fun _ => Bool)
     (st (Nat.lor midC x.1.2) (fun midC' => yL AA g isNot next ex z ws a pre preC tail (x :: mid) midC'))
     true
     (Bool.rec (motive:=fun _ => Bool) false
       (st (Nat.lor (Nat.lor preC midC) (zg tail)) (fun base =>
         yu AA g isNot next ex z ws (zc pre (zc mid tail)) a x base))
       (Bool.rec (motive:=fun _ => Bool) x.2.2.1 true a.2.2.1)) : Bool)=true
   cases l1 with
   | nil =>
     simp only [List.nil_append,List.cons.injEq] at heq;obtain ⟨rfl,rfl⟩:=heq
     refine zb (Or.inl ?_)
     have hcond : (Bool.rec (motive:=fun _ => Bool) x.2.2.1 true a.2.2.1 : Bool)=true:=by
       rw [bR];rcases hfr with h | h
       · rw [h];rfl
       · rw [h];cases a.2.2.1 <;> rfl
     rw [bR,hcond,Bool.cond_true,ze,hmid];simpa using htry
   | cons y l1' =>
     simp only [List.cons_append,List.cons.injEq] at heq;obtain ⟨rfl,rfl⟩:=heq
     refine zb (Or.inr ?_);rw [ze]
     refine ih (x :: mid) (Nat.lor midC x.1.2) (by rw [hmid];change Nat.lor (zg mid) x.1.2=Nat.lor x.1.2 (zg mid);simp [no,Nat.or_comm]) q l1' l2 rfl hfr ?_
     simpa [List.reverse_cons,List.append_assoc] using htry
theorem va {AA g : Nat} {isNot : Bool} {next : Nat → Nat → List W → Bool}
   {ex z : Nat} {ws : List W} :
   ∀ (cur pre : List W) (preC : Nat),preC=zg pre →
     ∀ (p q : W) (l0 l1 l2 : List W),cur=l0 ++ p :: l1 ++ q :: l2 → (p.2.2.1=true∨q.2.2.1=true) →
     yu AA g isNot next ex z ws (zc (l0.reverse ++ pre) (zc l1.reverse l2)) p q
       (zg (zc (l0.reverse ++ pre) (zc l1.reverse l2)))=true →
     zY AA g isNot next ex z ws cur pre preC=true:=by
 intro cur;induction cur with
 | nil => intro _ _ _ _ _ l0 _ _ heq;cases l0 <;> simp at heq
 | cons x rest ih =>
   intro pre preC hpre p q l0 l1 l2 heq hfr htry
   change (Bool.rec (motive:=fun _ => Bool)
     (st (Nat.lor preC x.1.2) (fun preC' => zY AA g isNot next ex z ws rest (x :: pre) preC'))
     true
     (yL AA g isNot next ex z ws x pre preC rest [] 0) : Bool)=true
   cases l0 with
   | nil =>
     simp only [List.nil_append,List.cons_append,List.cons.injEq] at heq;obtain ⟨rfl,rfl⟩:=heq
     refine zb (Or.inl ?_)
     refine uh hpre (l1 ++ q :: l2) [] 0 rfl q l1 l2 rfl hfr ?_
     have hr : zg (zc pre (zc (l1.reverse ++ []) l2))=Nat.lor (Nat.lor preC (zg (l1.reverse ++ []))) (zg l2):=by
       rw [zm,zm,zN,zN,zU,zU,hpre];simp [no,Nat.or_assoc]
     rw [← hr];simpa using htry
   | cons y l0' =>
     simp only [List.cons_append,List.cons.injEq] at heq;obtain ⟨rfl,rfl⟩:=heq
     refine zb (Or.inr ?_);rw [ze]
     refine ih (x :: pre) (Nat.lor preC x.1.2) (by rw [hpre];change Nat.lor (zg pre) x.1.2=Nat.lor x.1.2 (zg pre);simp [no,Nat.or_comm]) p q l0' l1 l2 rfl hfr ?_
     simpa [List.reverse_cons,List.append_assoc] using htry
theorem md {AA g : Nat} {isNot : Bool} {next : Nat → Nat → List W → Bool}
   {ex z : Nat} {ws : List W} {a : W} :
   ∀ (cur mid : List W) (midC : Nat),midC=zg mid →
     ∀ (q : W) (l1 l2 : List W),cur=l1 ++ q :: l2 →
     yu AA g isNot next ex z ws (zc (l1.reverse ++ mid) l2) a q
       (zg (zc (l1.reverse ++ mid) l2))=true →
     yY AA g isNot next ex z ws a cur mid midC=true:=by
 intro cur;induction cur with
 | nil => intro _ _ _ _ l1 _ heq;cases l1 <;> simp at heq
 | cons x tail ih =>
   intro mid midC hmid q l1 l2 heq htry
   change (Bool.rec (motive:=fun _ => Bool)
     (st (Nat.lor midC x.1.2) (fun midC' => yY AA g isNot next ex z ws a tail (x :: mid) midC'))
     true
     (st (Nat.lor midC (zg tail)) (fun base =>
       yu AA g isNot next ex z ws (zc mid tail) a x base)) : Bool)=true
   cases l1 with
   | nil =>
     simp only [List.nil_append,List.cons.injEq] at heq;obtain ⟨rfl,rfl⟩:=heq
     refine zb (Or.inl ?_);rw [ze]
     have hr : zg (zc mid tail)=Nat.lor midC (zg tail):=by rw [zm,zN,zU,hmid]
     rw [← hr];simpa using htry
   | cons y l1' =>
     simp only [List.cons_append,List.cons.injEq] at heq;obtain ⟨rfl,rfl⟩:=heq
     refine zb (Or.inr ?_);rw [ze]
     refine ih (x :: mid) (Nat.lor midC x.1.2) (by rw [hmid];change Nat.lor (zg mid) x.1.2=Nat.lor x.1.2 (zg mid);simp [no,Nat.or_comm]) q l1' l2 rfl ?_
     simpa [List.reverse_cons,List.append_assoc] using htry
theorem uO {xs : List W} {x y : W} (hx : x∈xs) (hy : y∈xs) (hne : x≠y) :
 (∃ l0 l1 l2,xs=l0 ++ x :: l1 ++ y :: l2)∨(∃ l0 l1 l2,xs=l0 ++ y :: l1 ++ x :: l2):=by
 obtain ⟨l0,r,rfl⟩:=List.append_of_mem hx
 simp only [List.mem_append,List.mem_cons] at hy
 rcases hy with hy | rfl | hy
 · obtain ⟨a,b,rfl⟩:=List.append_of_mem hy;exact Or.inr ⟨a,b,r,by simp [List.append_assoc]⟩
 · exact absurd rfl hne.symm
 · obtain ⟨a,b,rfl⟩:=List.append_of_mem hy;exact Or.inl ⟨l0,a,b,by simp [List.append_assoc]⟩
theorem yy (l0 l1 l2 : List W) (x y : W) :
 (l0 ++ x :: l1 ++ y :: l2).Perm (x :: y :: (l0.reverse ++ l1.reverse ++ l2)):=by
 have h1 : (l0 ++ x :: l1 ++ y :: l2).Perm (x :: (l0 ++ l1 ++ y :: l2)):=by
   simpa [List.append_assoc] using List.perm_middle (l₁ := l0) (l₂ := l1 ++ y :: l2) (a:=x)
 have h2 : (l0 ++ l1 ++ y :: l2).Perm (y :: (l0 ++ l1 ++ l2)):=by
   simpa [List.append_assoc] using List.perm_middle (l₁ := l0 ++ l1) (l₂ := l2) (a:=y)
 have h3 : (l0 ++ l1 ++ l2).Perm (l0.reverse ++ l1.reverse ++ l2) :=
   ((List.reverse_perm l0).symm.append (List.reverse_perm l1).symm).append_right l2
 exact h1.trans ((h2.trans (h3.cons y)).cons x)
theorem vr {NN AA g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
 (hA : AA < 2 ^ NN)
 (hP : ∀ j < P.length,P.getD j 0 &&& za NN (AA,AA)=P.getD j 0∧AA &&& P.getD j 0≠0∧AA &&& P.getD j 0≠P.getD j 0)
 (hg : g=pk P.length (fun _ => 16))
 {isNot : Bool} {nextK : Nat → Nat → Nat → List W → Bool}
 {ex k k0 t z pkey : Nat} {ws : List W} {S S1 St U : Finset Nat}
 {x y : Nat} {d : Bool}
 (hs : zH NN AA segsX segsY P idxOf isNot (k + 1) t z ws S St)
 (hm : vL (za NN (AA,AA)) AA (k0 + 1) t S) (hk : k0 ≤ k) (he : isNot=pos' t)
 (hxy : x≠y) (hSU : S=insert x (insert y U)) (hS1U : S1=insert (op d x y) U)
 (hxSt : x∈St) (hySt : y∈St) (hkey_gt : pkey < zG d (idxOf x) (idxOf y))
 (hl1 : zC (za NN (AA,AA)) AA k0 t S1) (hsize : S.card + t + ex=k + 2)
 (hnext : ∀ ex' z' ws',zH NN AA segsX segsY P idxOf isNot k t z' ws' S1 (St∩U) → S1.card + t + ex'=k + 1 →
 nextK (zG d (idxOf x) (idxOf y)) ex' z' ws'=true) :
 yv AA g isNot nextK ex z pkey ws ws [] 0=true:=by
 have hxS : x∈S:=by rw [hSU];simp
 have hyS : y∈S:=by rw [hSU];simp
 obtain ⟨_,hp',rfl⟩:=(zd hs.1).mp hxS
 obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hp'
 obtain ⟨_,hq',rfl⟩:=(zd hs.1).mp hyS
 obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hq'
 have hpq : p≠q:=fun e => hxy (by rw [e])
 have hpfr : p.2.2.1=false:=(hs.2.2.1 p hp).mpr hxSt
 have hqfr : q.2.2.1=false:=(hs.2.2.1 q hq).mpr hySt
 have hpidx : p.2.2.2=idxOf (za NN p.1.1):=hs.2.2.2.1 p hp hpfr
 have hqidx : q.2.2.2=idxOf (za NN q.1.1):=hs.2.2.2.1 q hq hqfr
 rcases uO hp hq hpq with ⟨l0,l1,l2,hws⟩ | ⟨l0,l1,l2,hws⟩
 · refine yZ ws [] 0 rfl p q l0 l1 l2 hws hpfr hqfr ?_
   have hperm : ws.Perm (p :: q :: zc (l0.reverse ++ []) (zc l1.reverse l2)):=by
     rw [hws,zm,zm,List.append_nil,List.reverse_reverse,List.reverse_reverse]
     have h1 : (l0 ++ p :: l1 ++ q :: l2).Perm (p :: q :: (l0 ++ l1 ++ l2)) :=
       (yy l0 l1 l2 p q).trans ((((List.reverse_perm l0).append (List.reverse_perm l1)).append_right l2).cons q |>.cons p)
     simpa [List.append_assoc] using h1
   rw [← hpidx,← hqidx] at hkey_gt hnext;exact yg hA hP hg hs hperm rfl hm hk he hxy hSU hS1U hl1 hsize hkey_gt hnext
 · refine yZ ws [] 0 rfl q p l0 l1 l2 hws hqfr hpfr ?_
   have hperm : ws.Perm (q :: p :: zc (l0.reverse ++ []) (zc l1.reverse l2)):=by
     rw [hws,zm,zm,List.append_nil,List.reverse_reverse,List.reverse_reverse]
     have h1 : (l0 ++ q :: l1 ++ p :: l2).Perm (q :: p :: (l0 ++ l1 ++ l2)) :=
       (yy l0 l1 l2 q p).trans ((((List.reverse_perm l0).append (List.reverse_perm l1)).append_right l2).cons p |>.cons q)
     simpa [List.append_assoc] using h1
   have hSU' : S=insert (za NN q.1.1) (insert (za NN p.1.1) U):=by rw [hSU];ext w;simp;tauto
   have hS1U' : S1=insert (op d (za NN q.1.1) (za NN p.1.1)) U:=by rw [hS1U,yx]
   rw [← hpidx,← hqidx,mQ d p.2.2.2 q.2.2.2] at hkey_gt hnext;exact yg hA hP hg hs hperm rfl hm hk he (Ne.symm hxy) hSU' hS1U' hl1 hsize hkey_gt hnext
theorem vs {NN AA g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
 (hA : AA < 2 ^ NN)
 (hP : ∀ j < P.length,P.getD j 0 &&& za NN (AA,AA)=P.getD j 0∧AA &&& P.getD j 0≠0∧AA &&& P.getD j 0≠P.getD j 0)
 (hg : g=pk P.length (fun _ => 16))
 {isNot : Bool} {next : Nat → Nat → List W → Bool}
 {ex k k0 t z : Nat} {ws : List W} {S S1 St U : Finset Nat}
 {x y : Nat} {d : Bool}
 (hs : zH NN AA segsX segsY P idxOf isNot (k + 1) t z ws S St)
 (hm : vL (za NN (AA,AA)) AA (k0 + 1) t S) (hk : k0 ≤ k) (he : isNot=pos' t)
 (hxy : x≠y) (hSU : S=insert x (insert y U)) (hS1U : S1=insert (op d x y) U)
 (hns : ¬(x∈St∧y∈St))
 (hl1 : zC (za NN (AA,AA)) AA k0 t S1) (hsize : S.card + t + ex=k + 2)
 (hnext : ∀ ex' z' ws',zH NN AA segsX segsY P idxOf isNot k t z' ws' S1 (St∩U) → S1.card + t + ex'=k + 1 → next ex' z' ws'=true) :
 zY AA g isNot next ex z ws ws [] 0=true:=by
 have hxS : x∈S:=by rw [hSU];simp
 have hyS : y∈S:=by rw [hSU];simp
 obtain ⟨_,hp',rfl⟩:=(zd hs.1).mp hxS
 obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hp'
 obtain ⟨_,hq',rfl⟩:=(zd hs.1).mp hyS
 obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hq'
 have hpq : p≠q:=fun e => hxy (by rw [e])
 have hfr : p.2.2.1=true∨q.2.2.1=true:=by
   by_contra hc;push Not at hc
   have h1 : p.2.2.1=false:=by cases h : p.2.2.1;rfl;exact absurd h hc.1
   have h2 : q.2.2.1=false:=by cases h : q.2.2.1;rfl;exact absurd h hc.2
   exact hns ⟨(hs.2.2.1 p hp).mp h1,(hs.2.2.1 q hq).mp h2⟩
 rcases uO hp hq hpq with ⟨l0,l1,l2,hws⟩ | ⟨l0,l1,l2,hws⟩
 · refine va ws [] 0 rfl p q l0 l1 l2 hws hfr ?_
   have hperm : ws.Perm (p :: q :: zc (l0.reverse ++ []) (zc l1.reverse l2)):=by
     rw [hws,zm,zm,List.append_nil,List.reverse_reverse,List.reverse_reverse]
     have h1 : (l0 ++ p :: l1 ++ q :: l2).Perm (p :: q :: (l0 ++ l1 ++ l2)) :=
       (yy l0 l1 l2 p q).trans ((((List.reverse_perm l0).append (List.reverse_perm l1)).append_right l2).cons q |>.cons p)
     simpa [List.append_assoc] using h1
   exact yf hA hP hg hs hperm rfl hm hk he hxy hSU hS1U hl1 hsize hnext
 · refine va ws [] 0 rfl q p l0 l1 l2 hws hfr.symm ?_
   have hperm : ws.Perm (q :: p :: zc (l0.reverse ++ []) (zc l1.reverse l2)):=by
     rw [hws,zm,zm,List.append_nil,List.reverse_reverse,List.reverse_reverse]
     have h1 : (l0 ++ q :: l1 ++ p :: l2).Perm (q :: p :: (l0 ++ l1 ++ l2)) :=
       (yy l0 l1 l2 q p).trans ((((List.reverse_perm l0).append (List.reverse_perm l1)).append_right l2).cons p |>.cons q)
     simpa [List.append_assoc] using h1
   have hSU' : S=insert (za NN q.1.1) (insert (za NN p.1.1) U):=by rw [hSU];ext w;simp;tauto
   have hS1U' : S1=insert (op d (za NN q.1.1) (za NN p.1.1)) U:=by rw [hS1U,yx]
   exact yf hA hP hg hs hperm rfl hm hk he (Ne.symm hxy) hSU' hS1U' hl1 hsize hnext
theorem vW {NN AA g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
 (hA : AA < 2 ^ NN)
 (hP : ∀ j < P.length,P.getD j 0 &&& za NN (AA,AA)=P.getD j 0∧AA &&& P.getD j 0≠0∧AA &&& P.getD j 0≠P.getD j 0)
 (hg : g=pk P.length (fun _ => 16))
 {isNot : Bool} {next : Nat → Nat → List W → Bool}
 {ex k k0 t z : Nat} {a : W} {rest : List W} {S S1 St U : Finset Nat}
 {y : Nat} {d : Bool}
 (hs : zH NN AA segsX segsY P idxOf isNot (k + 1) t z (a :: rest) S St)
 (hm : vL (za NN (AA,AA)) AA (k0 + 1) t S) (hk : k0 ≤ k) (he : isNot=pos' t)
 (hab : za NN a.1.1≠y) (hSU : S=insert (za NN a.1.1) (insert y U)) (hS1U : S1=insert (op d (za NN a.1.1) y) U)
 (hl1 : zC (za NN (AA,AA)) AA k0 t S1) (hsize : S.card + t + ex=k + 2)
 (hnext : ∀ ex' z' ws',zH NN AA segsX segsY P idxOf isNot k t z' ws' S1 (St∩U) → S1.card + t + ex'=k + 1 → next ex' z' ws'=true) :
 yY AA g isNot next ex z (a :: rest) a rest [] 0=true:=by
 have hyS : y∈S:=by rw [hSU];simp
 obtain ⟨_,hq',rfl⟩:=(zd hs.1).mp hyS
 obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hq'
 simp only [List.mem_cons] at hq
 have hqr : q∈rest:=hq.resolve_left (fun e => hab (by rw [e]))
 obtain ⟨l1,l2,hrest⟩:=List.append_of_mem hqr
 refine md rest [] 0 rfl q l1 l2 hrest ?_
 have hperm : (a :: rest).Perm (a :: q :: zc (l1.reverse ++ []) l2):=by
   rw [hrest,zm,List.append_nil,List.reverse_reverse]
   exact (List.perm_middle (l₁ := l1) (l₂ := l2) (a:=q)).cons a
 exact yf hA hP hg hs hperm rfl hm hk he hab hSU hS1U hl1 hsize hnext
theorem mA {NN AA : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
 {k n z : Nat} {ws : List W} {S St : Finset Nat}
 (hs : zH NN AA segsX segsY P idxOf true k n z ws S St) :
 zH NN AA segsX segsY P idxOf false k n z (ws.map (fun p => ((p.1.1,zi AA p.1.1),p.2))) S St:=by
 obtain ⟨hrep,hwok,hst,hidx,bud,hb15,hcl,hz⟩:=hs
 refine ⟨?_,?_,?_,?_,bud,hb15,hcl,?_⟩
 · have h1:=my hrep
   simpa [List.map_map,Function.comp_def] using h1
 · intro w hw;obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hw;exact hwok q hq
 · intro w hw;obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hw;exact hst q hq
 · intro w hw;obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hw;exact hidx q hq
 · rw [hz];exact zK fun j _ => by
     congr 1;simp only [yi,List.map_map,Function.comp_def,fl]
theorem me {NN AA HX HY g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
   (hSX : segsX.all (yw AA)=true) (hSY : segsY.all (yw AA)=true)
   (hX : HX=zz segsX) (hY : HY=zz segsY) (hA : AA < 2 ^ NN)
   (hP : ∀ j < P.length,P.getD j 0 &&& za NN (AA,AA)=P.getD j 0∧AA &&& P.getD j 0≠0∧AA &&& P.getD j 0≠P.getD j 0)
   (hg : g=pk P.length (fun _ => 16))
   {next2 : Nat → Nat → List W → Bool}
   {ex z k k0 : Nat} {ws : List W} {S St : Finset Nat} :
   ∀ cur pre,ws=pre.reverse ++ cur →
     ∀ (p : W) (l1 l2 : List W),cur=l1 ++ p :: l2 →
     zH NN AA segsX segsY P idxOf true (k + 2) 1 z ws S St →
     ∀ (d : Bool) (c : Nat) (U1 U2 : Finset Nat),
       vL (za NN (AA,AA)) AA (k0 + 2) 1 S → k0 ≤ k →
       S=insert (za NN p.1.1) U1 →
       za NN p.1.1 ^^^ za NN (AA,AA)≠c →
       insert (za NN p.1.1 ^^^ za NN (AA,AA)) U1=insert (za NN p.1.1 ^^^ za NN (AA,AA)) (insert c U2) →
       zC (za NN (AA,AA)) AA k0 0 (insert (op d (za NN p.1.1 ^^^ za NN (AA,AA)) c) U2) →
       S.card + 1 + ex=k + 3 →
       (∀ ex' z' ws',zH NN AA segsX segsY P idxOf false k 0 z' ws' (insert (op d (za NN p.1.1 ^^^ za NN (AA,AA)) c) U2) (St∩U1∩U2) →
         (insert (op d (za NN p.1.1 ^^^ za NN (AA,AA)) c) U2).card + 0 + ex'=k + 1 → next2 ex' z' ws'=true) →
     vq AA HX HY g next2 ex z ws cur pre=true:=by
 intro cur;induction cur with
 | nil => intro _ _ _ l1 _ heq;cases l1 <;> simp at heq
 | cons x rest ih =>
   intro pre hws p l1 l2 heq hst d c U1 U2 hm hk hSU1 hne_c hS1U2 hl2 hsize hnext2
   change (Bool.rec (motive:=fun _ => Bool)
     (vq AA HX HY g next2 ex z ws rest (x :: pre))
     true
     (st (Nat.xor x.1.1.1 AA) (fun nlo => st (Nat.xor x.1.1.2 AA) (fun nhi =>
       Bool.rec (motive:=fun _ => Bool)
         (st (Nat.sub z x.2.1.2.2) (fun zu =>
           Bool.rec (motive:=fun _ => Bool) false
             (let naBase : W:=(((nlo,nhi),x.1.2),((x.2.1.2.1,x.2.1.1,x.2.1.2.2),(true,15)))
              let doState (ex1 z1 : Nat) (s1rest : List W) : Bool :=
                st (zi AA (nlo,nhi)) (fun sna =>
                  let naM : W:=(((nlo,nhi),sna),naBase.2)
                  vp AA s1rest (fun rs acc =>
                    Bool.rec (motive:=fun _ => Bool) false
                      (Bool.rec (motive:=fun _ => Bool)
                        (yY AA g false next2 ex1 z1 (naM :: rs) naM rs [] 0)
                        false (yJ AA HX HY false ex1 (naM :: rs)))
                      (Nat.beq (Nat.lor sna acc) AA)))
              Bool.rec (motive:=fun _ => Bool)
                (Nat.rec (motive:=fun _ => Bool) false (fun ex1 _ =>
                  st (Nat.sub zu x.2.1.2.2) (fun zk =>
                    Bool.rec (motive:=fun _ => Bool) false (doState ex1 zk (x :: zc pre rest)) (Nat.beq (Nat.land zk g) g))) ex)
                true (doState ex zu (zc pre rest)))
             (Nat.beq (Nat.land zu g) g)))
         false (vo nlo nhi ws)))) : Bool)=true
   cases l1 with
   | cons y l1' =>
     simp only [List.cons_append,List.cons.injEq] at heq;obtain ⟨rfl,rfl⟩:=heq
     refine zb (Or.inr ?_)
     exact ih (x :: pre) (by rw [hws];simp [List.reverse_cons,List.append_assoc]) p l1' l2 rfl hst d c U1 U2 hm hk hSU1 hne_c hS1U2 hl2 hsize hnext2
   | nil =>
     simp only [List.nil_append,List.cons.injEq] at heq;obtain ⟨hpx,hl2r⟩:=heq;subst hpx;subst hl2r
     refine zb (Or.inl ?_)
     rw [ze,ze]
     have hperm : ws.Perm (x :: zc pre rest):=by rw [hws,zm];exact List.perm_middle
     set naLH : Nat × Nat:=(x.1.1.1 ^^^ AA,x.1.1.2 ^^^ AA)
     set naBase : W:=((naLH,x.1.2),((x.2.1.2.1,x.2.1.1,x.2.1.2.2),(true,15)))
     have hxG:=(hst.1.2.2 x.1 (List.mem_map_of_mem (hperm.symm.subset (by simp)))).1
     have hna_pack : za NN naLH=za NN x.1.1 ^^^ za NN (AA,AA):=yT NN x.1.1 (AA,AA) (zh hA hxG.1.1) hA
     have hcard_ws : S.card=(zc pre rest).length + 1:=by
       have:=zw (vf (hperm.symm.map Prod.fst) hst.1);simp at this;exact this
     set S1:=insert (za NN x.1.1 ^^^ za NN (AA,AA)) U1
     set S2:=insert (op d (za NN x.1.1 ^^^ za NN (AA,AA)) c) U2
     have hb : Bi d (za NN x.1.1 ^^^ za NN (AA,AA)) c S1 S2:=⟨hne_c,U2,hS1U2,rfl⟩
     have hl1:=mU hb hl2
     have hu : Un (za NN (AA,AA)) (za NN x.1.1) S S1:=⟨U1,hSU1,rfl⟩
     have hm1:=vc hu hl1 hm.2
     have hsz1:=(yS hm1).1
     obtain ⟨hmem_p,hzu_ok,hcases⟩:=rk hA hP hg hst hperm hm (by omega) hSU1 rfl hl1
     change vo (x.1.1.1 ^^^ AA) (x.1.1.2 ^^^ AA) ws=false at hmem_p;rw [nx,nx,bR,hmem_p,Bool.cond_false,ze,bR,rh,hzu_ok,Bool.cond_true]
     have hdo : ∀ (ex1 z1 : Nat) (s1rest : List W),
         zH NN AA segsX segsY P idxOf true (k + 1) 0 z1 (naBase :: s1rest) S1 (St∩U1) → S1.card + 0 + ex1=k + 2 →
         st (zi AA naLH) (fun sna =>
           let naM : W:=((naLH,sna),naBase.2)
           vp AA s1rest (fun rs acc =>
             Bool.rec (motive:=fun _ => Bool) false
               (Bool.rec (motive:=fun _ => Bool)
                 (yY AA g false next2 ex1 z1 (naM :: rs) naM rs [] 0)
                 false (yJ AA HX HY false ex1 (naM :: rs)))
               (Nat.beq (Nat.lor sna acc) AA)))=true:=by
       intro ex1 z1 s1rest hst1 hs1;rw [ze,mE]
       have hst1M:=mA hst1;simp only [List.map_cons] at hst1M
       have hcov1:=yk hA hst1M.1 hl1 rfl
       have hpr1 : yJ AA HX HY false ex1 (((naLH,zi AA naLH),naBase.2) :: s1rest.map (fun p => ((p.1.1,zi AA p.1.1),p.2)))=false:=by
         rw [uN];exact vV hSX hSY hX hY hA (t:=0) hst1M.1 hm1 (by omega) hs1
       rw [bR,show Nat.lor (zi AA naLH) (zg (s1rest.map (fun p => ((p.1.1,zi AA p.1.1),p.2))))=AA by
         rw [yF];exact hcov1,Nat.beq_refl,Bool.cond_true,bR,hpr1,Bool.cond_false]
       exact vW hA hP hg hst1M hm1 hk rfl
         (by rw [← hna_pack] at hne_c;exact hne_c) (by rw [← hna_pack] at hS1U2;exact hS1U2) (by rw [hna_pack])
         hl2 hs1 hnext2
     rcases hcases with ⟨_,hst1⟩ | ⟨_,hzk_ok,hst1⟩
     · have hcard1 : S1.card=(zc pre rest).length + 1:=by have:=zw hst1.1;simp at this;exact this
       exact zb (Or.inl (hdo ex _ (zc pre rest) hst1 (by omega)))
     · have hcard1 : S1.card=(zc pre rest).length + 2:=by have:=zw hst1.1;simp at this;exact this
       obtain ⟨ex1,rfl⟩ : ∃ e1,ex=e1 + 1:=⟨ex - 1,by omega⟩
       refine zb (Or.inr ?_)
       dsimp only;rw [ze,bR,rh,hzk_ok,Bool.cond_true]
       exact hdo ex1 _ (x :: zc pre rest) hst1 (by omega)
theorem vX {NN AA HX HY g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
   (hSX : segsX.all (yw AA)=true) (hSY : segsY.all (yw AA)=true)
   (hX : HX=zz segsX) (hY : HY=zz segsY) (hA : AA < 2 ^ NN) (hA0 : AA≠0)
   (hP : ∀ j < P.length,P.getD j 0 &&& za NN (AA,AA)=P.getD j 0∧AA &&& P.getD j 0≠0∧AA &&& P.getD j 0≠P.getD j 0)
   (hg : g=pk P.length (fun _ => 16)) :
   ∀ (fuel k k' kn ex z : Nat) (phase : Bool) (pkey : Nat) (ws : List W) (S St : Finset Nat),
     k ≤ fuel → k' ≤ k → kn ≤ 1 → St⊆S →
     zH NN AA segsX segsY P idxOf (pos' kn) k kn z ws S St →
     vL (za NN (AA,AA)) AA k' kn S →
     yI (fun d a b => zG d (idxOf a) (idxOf b)) (za NN (AA,AA)) AA k' kn S St phase pkey →
     S.card + kn + ex=k + 1 →
     zM AA HX HY g fuel k kn ex z phase pkey ws=true:=by
 intro fuel;induction fuel with
 | zero =>
   intro k k' kn ex z phase pkey ws S St hkf hk _ _ hst hm _ _
   have hk0 : k=0:=by omega
   have hk'0 : k'=0:=by omega
   subst hk0;subst hk'0
   rcases hm.1 with ⟨rfl,hS⟩
   have hcard:=zw hst.1;rw [hS] at hcard;simp at hcard
   cases ws with
   | nil => simp at hcard
   | cons p t =>
     cases t with
     | cons _ _ => simp at hcard
     | nil =>
       have hpT : za NN p.1.1=AA:=by
         have : za NN p.1.1∈({AA} : Finset Nat):=by rw [← hS];exact (zd hst.1).mpr ⟨p.1,by simp,rfl⟩
         simpa using this
       have hpG:=(hst.1.2.2 p.1 (by simp)).1
       have hp_eq : p.1.1=(AA,0):=uA NN (zh hA hpG.1.1) hA (by rw [hpT,yU])
       change (Bool.rec (motive:=fun _ => Bool) false (Nat.beq p.1.1.2 0) (Nat.beq p.1.1.1 AA) : Bool)=true
       rw [hp_eq];simp
 | succ fuel ih =>
   intro k k' kn ex z phase pkey ws S St hkf hk hkn1 hStS hst hm hlq hsize
   have hcard:=zw hst.1
   cases ws with
   | nil =>
     have h0 : S.card=0:=by simpa using hcard
     have hne : S.Nonempty:=by
       rcases k' with _ | k''
       · rw [hm.1.2];exact Finset.singleton_nonempty _
       · rcases hm.1 with ⟨_,_,a,U,rfl,_⟩ | ⟨_,a,b,U,_,rfl,_⟩ <;> exact Finset.insert_nonempty _ _
     exact absurd h0 (Finset.card_ne_zero.mpr hne)
   | cons p t =>
     cases t with
     | nil =>
       have hS1 : S={za NN p.1.1}:=by rw [← hst.1.2.1];simp
       have hpG:=(hst.1.2.2 p.1 (by simp)).1
       have hp_sub : za NN p.1.1 &&& za NN (AA,AA)=za NN p.1.1:=by
         rw [← zZ NN p.1.1 (AA,AA) (zh hA hpG.1.1) hA,hpG.1.1,hpG.1.2]
       have h1:=mq hp_sub hA0 (vF NN AA hA hA0) (by rw [← hS1];exact hm)
       change (Bool.rec (motive:=fun _ => Bool)
         (Bool.rec (motive:=fun _ => Bool) false (Nat.beq p.1.1.2 0) (Nat.beq p.1.1.1 AA))
         (Bool.rec (motive:=fun _ => Bool)
           (Bool.rec (motive:=fun _ => Bool) false (Nat.beq p.1.1.2 AA) (Nat.beq p.1.1.1 0))
           true
           (Bool.rec (motive:=fun _ => Bool) false (Nat.beq p.1.1.2 0) (Nat.beq p.1.1.1 AA)))
         (us kn) : Bool)=true
       rcases h1 with ⟨_,rfl,hpT⟩ | ⟨_,rfl,hpNT⟩
       · have hp_eq : p.1.1=(AA,0):=uA NN (zh hA hpG.1.1) hA (by rw [hpT,yU])
         rw [hp_eq];simp [us]
       · have hlt_n:=zh hA hpG.1.1
         have hxor:=yT NN p.1.1 (AA,AA) hlt_n hA
         rw [hpNT] at hxor
         have h2 : (p.1.1.1 ^^^ AA,p.1.1.2 ^^^ AA)=(AA,0) :=
           uA NN (Nat.xor_lt_two_pow hlt_n hA) hA (by rw [hxor,yU])
         have h1eq : p.1.1.1=0:=by have:=congrArg Prod.fst h2;simp at this;have:=congrArg (· ^^^ AA) this;simpa using this
         have h2eq : p.1.1.2=AA:=by have:=congrArg Prod.snd h2;simp at this;have:=congrArg (· ^^^ AA) this;simpa using this
         rw [show p.1.1=(0,AA) from Prod.ext h1eq h2eq];simp [us]
         cases (Bool.rec (motive:=fun _ => Bool) false (Nat.beq AA 0) (Nat.beq 0 AA)) <;> rfl
     | cons q t' =>
       have hSc2 : 2 ≤ S.card:=by rw [hcard];simp
       have hk'_pos : 1 ≤ k':=by
         rcases k' with _ | k''
         · rw [hm.1.2] at hSc2;simp at hSc2
         · omega
       obtain ⟨k1,rfl⟩ : ∃ j,k=j + 1:=⟨k - 1,by omega⟩
       have hpr : yJ AA HX HY (us kn) ex (p :: q :: t')=false:=by
         rw [uN,mx];exact vV hSX hSY hX hY hA hst.1 hm hk hsize
       set ws0:=p :: q :: t'
       change (Bool.rec (motive:=fun _ => Bool)
         (let isNot:=us kn
          let tryStale : Bool :=
            Bool.rec (motive:=fun _ => Bool)
              (Bool.rec (motive:=fun _ => Bool) false
                (yv AA g isNot (fun pk' ex' z' ws' => zM AA HX HY g fuel k1 kn ex' z' false pk' ws') ex z pkey ws0 ws0 [] 0)
                (Nat.ble kn k1))
              false phase
          let tryFresh : Bool :=
            Bool.rec (motive:=fun _ => Bool) false
              (zY AA g isNot (fun ex' z' ws' => zM AA HX HY g fuel k1 kn ex' z' true 0 ws') ex z ws0 ws0 [] 0)
              (Nat.ble kn k1)
          let tryNot : Bool :=
            Nat.rec (motive:=fun _ => Bool) false (fun _ _ =>
              Nat.rec (motive:=fun _ => Bool) false (fun k2 _ =>
                vq AA HX HY g
                  (fun ex' z' ws' => zM AA HX HY g fuel k2 0 ex' z' true 0 ws')
                  ex z ws0 ws0 []) k1) kn
          Bool.rec (motive:=fun _ => Bool)
            (Bool.rec (motive:=fun _ => Bool) tryNot true tryFresh)
            true tryStale)
         false (yJ AA HX HY (us kn) ex ws0) : Bool)=true
       rw [bR,hpr,Bool.cond_false]
       obtain ⟨k'1,rfl⟩ : ∃ j,k'=j + 1:=⟨k' - 1,by omega⟩
       have h_true_case : yI (fun d a b => zG d (idxOf a) (idxOf b)) (za NN (AA,AA)) AA (k'1 + 1) kn S St true 0 →
           (Bool.rec (motive:=fun _ => Bool)
             (Nat.rec (motive:=fun _ => Bool) false (fun _ _ =>
               Nat.rec (motive:=fun _ => Bool) false (fun k2 _ =>
                 vq AA HX HY g
                   (fun ex' z' ws' => zM AA HX HY g fuel k2 0 ex' z' true 0 ws')
                   ex z ws0 ws0 []) k1) kn)
             true
             (Bool.rec (motive:=fun _ => Bool) false
               (zY AA g (us kn) (fun ex' z' ws' => zM AA HX HY g fuel k1 kn ex' z' true 0 ws') ex z ws0 ws0 [] 0)
               (Nat.ble kn k1)) : Bool)=true:=by
         intro hlqT
         rcases uW (k'1 + 1) kn S St hkn1 hm hStS hSc2 hlqT with
           ⟨k0,d,a,b,U,hk0,hab,hSU,hns,hq1⟩ |
           ⟨k0,a,U1,d,c,U2,hk0,rfl,hSU1,hne_c,hS1U2,hq2⟩
         · refine zb (Or.inl ?_)
           have hk0_eq : k0=k'1:=by omega
           subst hk0_eq
           have hl1:=zv hq1
           have hm1:=yj ⟨hab,U,hSU,rfl⟩ hl1 hm.2
           have htle:=vu hl1
           rw [bR,Nat.ble_eq_true_of_le (by omega),Bool.cond_true,mx]
           exact vs hA hP hg hst hm (by omega) rfl hab hSU rfl hns hl1 hsize
             (fun ex' z' ws' hst1 hs1 => ih k1 k0 kn ex' z' true 0 ws' _ (St∩U) (by omega) (by omega) hkn1
               (fun w hw => Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).2) hst1 hm1 hq1 hs1)
         · refine zb (Or.inr ?_)
           obtain ⟨k2,rfl⟩ : ∃ j,k1=j + 1:=⟨k1 - 1,by omega⟩
           have haS : a∈S:=by rw [hSU1];simp
           obtain ⟨_,hp',rfl⟩:=(zd hst.1).mp haS
           obtain ⟨pa,hpa,hpeq⟩:=List.mem_map.mp hp'
           rw [← hpeq] at hSU1 hne_c hS1U2 hq2
           obtain ⟨l1,l2,hsplit⟩:=List.append_of_mem hpa
           have hl2:=zv hq2
           have hb : Bi d (za NN pa.1.1 ^^^ za NN (AA,AA)) c (insert (za NN pa.1.1 ^^^ za NN (AA,AA)) U1) (insert (op d (za NN pa.1.1 ^^^ za NN (AA,AA)) c) U2):=⟨hne_c,U2,hS1U2,rfl⟩
           have hk'1_eq : k'1=k0 + 1:=by omega
           subst hk'1_eq
           have hm1:=vc ⟨U1,hSU1,rfl⟩ (mU hb hl2) hm.2
           have hm2:=yj hb hl2 hm1.2
           exact me hSX hSY hX hY hA hP hg ws0 [] (by simp) pa l1 l2 hsplit hst
             d c U1 U2 hm (by omega) hSU1 hne_c hS1U2 hl2 hsize
             (fun ex' z' ws' hst2 hs2 => ih k2 k0 0 ex' z' true 0 ws' _ (St∩U1∩U2) (by omega) (by omega) (by omega)
               (fun w hw => Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).2) hst2 hm2 hq2 hs2)
       rcases hlq with ⟨t',rfl,a,U,hSU,hq1⟩ | ⟨d,a,b,U,hab,hSU,⟨haSt,hbSt,hph,hlt,hq1⟩ | ⟨hns,hq1⟩⟩
       · exact zb (Or.inr (h_true_case (Or.inl ⟨t',rfl,a,U,hSU,hq1⟩)))
       · refine zb (Or.inl ?_)
         subst hph
         have hl1:=zv hq1
         have hm1:=yj ⟨hab,U,hSU,rfl⟩ hl1 hm.2
         have htle:=vu hl1
         rw [bR,Nat.ble_eq_true_of_le (by omega),Bool.cond_true,mx]
         exact vr hA hP hg hst hm (by omega) rfl hab hSU rfl haSt hbSt hlt hl1 hsize
           (fun ex' z' ws' hst1 hs1 => ih k1 k'1 kn ex' z' false (zG d (idxOf a) (idxOf b)) ws' _ (St∩U) (by omega) (by omega) hkn1
             (fun w hw => Finset.mem_insert_of_mem (Finset.mem_inter.mp hw).2) hst1 hm1 hq1 hs1)
       · exact zb (Or.inr (h_true_case (Or.inr ⟨d,a,b,U,hab,hSU,Or.inr ⟨hns,hq1⟩⟩)))
theorem vJ {NN AA HX HY g : Nat} {segsX segsY : List (Nat × Nat)} {P : List Nat} {idxOf : Nat → Nat}
   (hSX : segsX.all (yw AA)=true) (hSY : segsY.all (yw AA)=true)
   (hX : HX=zz segsX) (hY : HY=zz segsY) (hA : AA < 2 ^ NN) (hA0 : AA≠0)
   (hP : ∀ j < P.length,P.getD j 0 &&& za NN (AA,AA)=P.getD j 0∧AA &&& P.getD j 0≠0∧AA &&& P.getD j 0≠P.getD j 0)
   (hg : g=pk P.length (fun _ => 16))
   (q kn : Nat) (hkn1 : kn ≤ 1) (bud : Nat → Nat) (hb15 : ∀ j < P.length,bud j ≤ 15) :
   ∀ (avail : List W) (ex acc z : Nat) (ws sub : List W) (S : Finset Nat) (k' : Nat),
     sub.Sublist avail →
     acc=zg ws →
     z=pk P.length (fun j => 16 + bud j - yi ws j) →
     (∀ j < P.length,yi ws j ≤ bud j) →
     ex ≥ sub.length →
     yd NN AA segsX segsY (pos' kn) ((sub ++ ws).map Prod.fst) S →
     (∀ w∈sub ++ ws,ua NN P w) →
     (∀ w∈sub ++ ws,w.2.2.1=false∧w.2.2.2=idxOf (za NN w.1.1)∧w.2.2.2 < 16) →
     (∀ a∈sub ++ ws,∀ b∈sub ++ ws,a.2.2.2=b.2.2.2 → za NN a.1.1=za NN b.1.1) →
     Cl P AA q kn bud S →
     vL (za NN (AA,AA)) AA k' kn S → k' ≤ q →
     S.card + kn + (ex - sub.length)=q + 1 →
     zr AA HX HY g q kn avail ex acc z ws=true:=by
 intro avail;induction avail with
 | nil =>
   intro ex acc z ws sub S k' hsub hacc hz _ hex hrep hwok hfr hidx_inj hcl hm hk hsize
   have hnil : sub=[]:=List.eq_nil_of_sublist_nil hsub
   subst hnil;simp only [List.nil_append,List.length_nil,Nat.sub_zero] at hrep hwok hfr hidx_inj hsize
   change (Bool.rec (motive:=fun _ => Bool) false (zM AA HX HY g q q kn ex z false 0 ws) (Nat.beq acc AA) : Bool)=true
   have hcov:=yk hA hrep hm.1 rfl
   rw [bR,hacc,yF,hcov,Nat.beq_refl,Bool.cond_true]
   have hst : zH NN AA segsX segsY P idxOf (pos' kn) q kn z ws S S :=
     ⟨hrep,hwok,fun w hw => ⟨fun _ => (zd hrep).mpr ⟨w.1,List.mem_map_of_mem hw,rfl⟩,fun _ => (hfr w hw).1⟩,
      fun w hw _ => (hfr w hw).2.1,bud,hb15,hcl,hz⟩
   have hkey_inj : ∀ d1 d2 a1 b1 a2 b2,a1∈S → b1∈S → a2∈S → b2∈S → a1≠b1 → a2≠b2 →
       zG d1 (idxOf a1) (idxOf b1)=zG d2 (idxOf a2) (idxOf b2) → op d1 a1 b1=op d2 a2 b2:=by
     intro d1 d2 a1 b1 a2 b2 ha1 hb1 ha2 hb2 _ _ heq
     obtain ⟨_,hp1',rfl⟩:=(zd hrep).mp ha1;obtain ⟨p1,hp1,rfl⟩:=List.mem_map.mp hp1'
     obtain ⟨_,hq1',rfl⟩:=(zd hrep).mp hb1;obtain ⟨q1,hq1,rfl⟩:=List.mem_map.mp hq1'
     obtain ⟨_,hp2',rfl⟩:=(zd hrep).mp ha2;obtain ⟨p2,hp2,rfl⟩:=List.mem_map.mp hp2'
     obtain ⟨_,hq2',rfl⟩:=(zd hrep).mp hb2;obtain ⟨q2,hq2,rfl⟩:=List.mem_map.mp hq2'
     rw [← (hfr p1 hp1).2.1,← (hfr q1 hq1).2.1,← (hfr p2 hp2).2.1,← (hfr q2 hq2).2.1] at heq
     obtain ⟨rfl,⟨e1,e2⟩ | ⟨e1,e2⟩⟩:=rg (hfr p1 hp1).2.2 (hfr q1 hq1).2.2 (hfr p2 hp2).2.2 (hfr q2 hq2).2.2 heq
     · rw [hidx_inj p1 hp1 p2 hp2 e1,hidx_inj q1 hq1 q2 hq2 e2]
     · rw [hidx_inj p1 hp1 q2 hq2 e1,hidx_inj q1 hq1 p2 hp2 e2,yx]
   have hlq:=uF (keyOf:=fun d a b => zG d (idxOf a) (idxOf b)) k' kn 0 S S hkey_inj hm subset_rfl
     (uV (fun d a b => rf d (idxOf a) (idxOf b)) hm.1)
   exact vX hSX hSY hX hY hA hA0 hP hg q q k' kn ex z false 0 ws S S le_rfl hk hkn1 subset_rfl hst hm hlq hsize
 | cons w tail ih =>
   intro ex acc z ws sub S k' hsub hacc hz hle_ws hex hrep hwok hfr hidx_inj hcl hm hk hsize
   change (Bool.rec (motive:=fun _ => Bool)
     (Nat.rec (motive:=fun _ => Bool) false (fun ex' _ =>
       st (Nat.sub z w.2.1.2.2) (fun z' =>
         Bool.rec (motive:=fun _ => Bool) false
           (zr AA HX HY g q kn tail ex' (Nat.lor acc w.1.2) z' (w :: ws))
           (Nat.beq (Nat.land z' g) g))) ex)
     true (zr AA HX HY g q kn tail ex acc z ws) : Bool)=true
   cases hsub with
   | cons _ hsub' =>
     exact zb (Or.inl (ih ex acc z ws sub S k' hsub' hacc hz hle_ws hex hrep hwok hfr hidx_inj hcl hm hk hsize))
   | cons_cons _ hsub' =>
     rename_i l1
     refine zb (Or.inr ?_)
     simp only [List.length_cons] at hex hsize
     obtain ⟨ex',rfl⟩ : ∃ e',ex=e' + 1:=⟨ex - 1,by omega⟩
     dsimp only;rw [ze]
     have hperm : (w :: l1 ++ ws).Perm (l1 ++ w :: ws):=List.perm_middle.symm
     have hrep':=vf (hperm.symm.map Prod.fst) hrep
     have hwok' : ∀ x∈l1 ++ w :: ws,ua NN P x:=fun x hx => hwok x (hperm.symm.subset hx)
     have hfr' : ∀ x∈l1 ++ w :: ws,x.2.2.1=false∧x.2.2.2=idxOf (za NN x.1.1)∧x.2.2.2 < 16 :=
       fun x hx => hfr x (hperm.symm.subset hx)
     have hidx' : ∀ a∈l1 ++ w :: ws,∀ b∈l1 ++ w :: ws,a.2.2.2=b.2.2.2 → za NN a.1.1=za NN b.1.1 :=
       fun a ha b hb => hidx_inj a (hperm.symm.subset ha) b (hperm.symm.subset hb)
     have hnd_all : ((l1 ++ w :: ws).map (fun x => za NN x.1.1)).Nodup:=by simpa [List.map_map,Function.comp_def] using hrep'.1
     have hmem_all : ∀ x,x∈S ↔ ∃ u∈l1 ++ w :: ws,za NN u.1.1=x:=by
       intro x;rw [zd hrep'];simp only [List.mem_map];constructor
       · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩;exact ⟨u,hu,rfl⟩
       · rintro ⟨u,hu,rfl⟩;exact ⟨u.1,⟨u,hu,rfl⟩,rfl⟩
     have hle_all:=uf hP hnd_all hmem_all hwok' hcl hm hk le_rfl
     have hle_wws : ∀ j < P.length,yi (w :: ws) j ≤ bud j:=by
       intro j hj
       have h1 : yi (l1 ++ w :: ws) j=yi l1 j + yi (w :: ws) j:=by simp [yi,List.map_append,List.sum_append]
       have:=hle_all j hj;omega
     have hww : ua NN P w:=hwok w (by simp)
     have hz' : z - w.2.1.2.2=pk P.length (fun j => 16 + bud j - yi (w :: ws) j):=by
       rw [hz,vR hww,ve]
       · refine zK fun j hj => ?_;rw [zl];have:=hle_wws j hj;rw [zl] at this;omega
       · intro j hj;have:=hle_wws j hj;rw [zl] at this;omega
     have hz'_ok : Nat.beq (Nat.land (Nat.sub z w.2.1.2.2) g) g=true:=by
       change Nat.beq (Nat.land (z - w.2.1.2.2) g) g=true
       rw [hz',nl,hg,yr (fun j hj => by have:=hb15 j hj;have:=hle_wws j hj;omega)];simp
     rw [bR,hz'_ok,Bool.cond_true]
     have hacc' : Nat.lor acc w.1.2=zg (w :: ws):=by
       rw [hacc];change Nat.lor (zg ws) w.1.2=Nat.lor w.1.2 (zg ws);simp [no,Nat.or_comm]
     exact ih ex' (Nat.lor acc w.1.2) (Nat.sub z w.2.1.2.2) (w :: ws) l1 S k' hsub' hacc' hz' hle_wws (by omega) hrep' hwok' hfr' hidx' hcl hm hk (by omega)
theorem mF {AA HX HY g q kn ex acc z : Nat} {w : W} {tail ws : List W}
 (h0 : zr AA HX HY g q kn tail ex acc z ws=false)
 (h1 : Nat.rec (motive:=fun _ => Bool) false (fun ex' _ =>
 st (Nat.sub z w.2.1.2.2) (fun z' =>
 Bool.rec (motive:=fun _ => Bool) false
 (zr AA HX HY g q kn tail ex' (Nat.lor acc w.1.2) z' (w :: ws))
 (Nat.beq (Nat.land z' g) g))) ex=false) :
 zr AA HX HY g q kn (w :: tail) ex acc z ws=false:=by
 change (Bool.rec (motive:=fun _ => Bool) _ true (zr AA HX HY g q kn tail ex acc z ws) : Bool)=false
 rw [bR,h0,Bool.cond_false,h1]
def yM (isNot : Bool) (AA : Nat) (ws : List W) : Bool :=
 ws.all (fun p =>
 Nat.beq (Nat.land p.1.1.1 AA) p.1.1.1 && Nat.beq (Nat.land p.1.1.2 AA) p.1.1.2 &&
 Nat.beq p.1.2 (uo isNot AA p.1.1) && !p.2.2.1 && decide (p.2.2.2 < 16))
def yn (AA : Nat) (segsX segsY : List (Nat × Nat)) (ws : List W) : Bool :=
 ws.all (fun p => uH AA segsX segsY p.1.1)
def vb (AA : Nat) (ws : List W) : List W :=
 ws.map (fun w => ((w.1.1,zi AA w.1.1),w.2))
theorem mf {AA : Nat} {ws : List W} (h : yM true AA ws=true) :
 yM false AA (vb AA ws)=true:=by
 simp only [yM,vb,List.all_map,List.all_eq_true,Bool.and_eq_true,Function.comp_def] at h ⊢
 intro p hp;obtain ⟨⟨⟨⟨h1,h2⟩,_⟩,h4⟩,h5⟩:=h p hp
 exact ⟨⟨⟨⟨h1,h2⟩,Nat.beq_refl _⟩,h4⟩,h5⟩
theorem ut {AA : Nat} {sX sY : List (Nat × Nat)} {ws : List W} :
 yn AA sX sY (vb AA ws)=yn AA sX sY ws:=by
 simp [yn,vb,List.all_map,Function.comp_def]
theorem mg {NN AA : Nat} {P : List Nat} {ws : List W} :
 yH NN P (vb AA ws)=yH NN P ws:=by
 simp [yH,vb,List.all_map,Function.comp_def]
theorem vt {NN AA : Nat} {ws : List W} :
 (vb AA ws).map (fun w => za NN w.1.1)=ws.map (fun w => za NN w.1.1):=by
 simp [vb,List.map_map,Function.comp_def]
theorem mh {AA : Nat} {ws : List W} :
 (vb AA ws).map (fun w => w.2.2.2)=ws.map (fun w => w.2.2.2):=by
 simp [vb,List.map_map,Function.comp_def]
theorem vA (NN AA HX HY g B : Nat) (segsX segsY : List (Nat × Nat)) (P : List Nat)
   (hSX : segsX.all (yw AA)=true) (hSY : segsY.all (yw AA)=true)
   (hX : HX=zz segsX) (hY : HY=zz segsY) (hA : AA < 2 ^ NN) (hA0 : AA≠0)
   (hP : ∀ j < P.length,P.getD j 0 &&& za NN (AA,AA)=P.getD j 0∧AA &&& P.getD j 0≠0∧AA &&& P.getD j 0≠P.getD j 0)
   (hg : g=pk P.length (fun _ => 16))
   (q kn : Nat) (hkn1 : kn ≤ 1) (bud : Nat → Nat) (hb15 : ∀ j < P.length,bud j ≤ 15)
   (hB : B=pk P.length (fun j => 16 + bud j))
   (avail : List W)
   (hav_ok : yM (pos' kn) AA avail=true)
   (hav_good : yn AA segsX segsY avail=true)
   (hav_p : yH NN P avail=true)
   (hav_nd : (avail.map (fun w => za NN w.1.1)).Nodup)
   (hav_idx_nd : (avail.map (fun w => w.2.2.2)).Nodup)
   {k' : Nat} {S : Finset Nat}
   (hcl : Cl P AA q kn bud S)
   (hm : vL (za NN (AA,AA)) AA k' kn S) (hk : k' ≤ q)
   (hSsub : S⊆(avail.map (fun w => za NN w.1.1)).toFinset) :
   ym AA HX HY g B q kn avail=true:=by
 have hsz:=yS hm
 have hkn_le : kn ≤ q:=by omega
 have hkn_sub : kn - q=0:=by omega
 unfold ym;rw [hkn_sub];classical
 let idxOf : Nat → Nat:=fun x =>
   match avail.find? (fun w => decide (za NN w.1.1=x)) with
   | some w => w.2.2.2
   | none => 0
 have hidx_eq : ∀ w∈avail,w.2.2.2=idxOf (za NN w.1.1):=by
   intro w hw;simp only [idxOf]
   cases hf : avail.find? (fun u => decide (za NN u.1.1=za NN w.1.1)) with
   | none =>
     have:=List.find?_eq_none.mp hf w hw;simp at this
   | some u =>
     have hu_mem:=List.mem_of_find?_eq_some hf
     have hu_eq : za NN u.1.1=za NN w.1.1 :=
       of_decide_eq_true (@List.find?_some W (fun u : W => decide (za NN u.1.1=za NN w.1.1)) _ _ hf)
     have huw : u=w:=List.inj_on_of_nodup_map hav_nd hu_mem hw hu_eq
     rw [huw]
 have hidx_inj : ∀ a∈avail,∀ b∈avail,a.2.2.2=b.2.2.2 → za NN a.1.1=za NN b.1.1:=by
   intro a ha b hb heq;rw [List.inj_on_of_nodup_map hav_idx_nd ha hb heq]
 let sub:=avail.filter (fun w => decide (za NN w.1.1∈S))
 have hsub : sub.Sublist avail:=List.filter_sublist
 have hrep : yd NN AA segsX segsY (pos' kn) ((sub ++ []).map Prod.fst) S:=by
   rw [List.append_nil];refine ⟨?_,?_,?_⟩
   · have hnd_sub:=hav_nd.sublist (hsub.map _)
     simpa [List.map_map,Function.comp_def] using hnd_sub
   · ext x;simp only [List.map_map,Function.comp_def,List.mem_toFinset,List.mem_map,sub,List.mem_filter,decide_eq_true_eq]
     constructor
     · rintro ⟨w,⟨_,hwS⟩,rfl⟩;exact hwS
     · intro hx
       have:=List.mem_map.mp (List.mem_toFinset.mp (hSsub hx))
       obtain ⟨w,hw,rfl⟩:=this
       exact ⟨w,⟨hw,hx⟩,rfl⟩
   · intro p hp
     simp only [List.mem_map,sub,List.mem_filter] at hp
     obtain ⟨w,⟨hw,_⟩,rfl⟩:=hp
     simp only [yM,List.all_eq_true,Bool.and_eq_true] at hav_ok;simp only [yn,List.all_eq_true] at hav_good;exact ⟨uX (hav_good w hw),Nat.eq_of_beq_eq_true (hav_ok w hw).1.1.2⟩
 have hcard : S.card=sub.length:=by have:=zw hrep;simpa using this
 have hok_all:=mv hav_p
 refine vJ hSX hSY hX hY hA hA0 hP hg q kn hkn1 bud hb15 avail (q + 1 - kn) 0 B [] sub S k' hsub rfl
   (by rw [hB];exact zK fun j _ => by simp [mY]) (fun _ _ => by simp [mY]) (by omega)
   hrep (fun w hw => hok_all w (hsub.subset (by simpa using hw)))
   (fun w hw => by
     have hwa : w∈avail:=hsub.subset (by simpa using hw)
     simp only [yM,List.all_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hav_ok
     exact ⟨(hav_ok w hwa).1.2,hidx_eq w hwa,(hav_ok w hwa).2⟩)
   (fun a ha b hb => hidx_inj a (hsub.subset (by simpa using ha)) b (hsub.subset (by simpa using hb)))
   hcl hm hk (by omega)
def rE (dom T : Nat) : List Nat :=
 (List.range 36).filter (fun p => dom.testBit p && T.testBit p)
def ra (dom T : Nat) : List Nat :=
 (List.range 36).filter (fun p => dom.testBit p && !T.testBit p)
def uP (zeros : List Nat) : List Nat → Nat → List (Nat × Nat) × List (Nat × Nat × Nat) × Nat
 | [],rm => ([],[],rm)
 | p :: ps,rm =>
     let s1:=rm
     let bps1:=(zeros.zipIdx (rm + 1)).map (fun t => (t.2,p,t.1))
     let pos':=rm + 1 + zeros.length
     let res:=uP zeros ps pos'
     ((s1,pos') :: res.1,bps1 ++ res.2.1,res.2.2)
def uQ (ones : List Nat) : List Nat → Nat → List (Nat × Nat) × List (Nat × Nat × Nat) × Nat
 | [],rm => ([],[],rm)
 | z :: zs,rm =>
     let s1:=rm
     let bps1:=(ones.zipIdx (rm + 1)).map (fun t => (t.2,t.1,z))
     let pos':=rm + 1 + ones.length
     let res:=uQ ones zs pos'
     ((s1,pos') :: res.1,bps1 ++ res.2.1,res.2.2)
def mG (dom T : Nat) : Nat × List (Nat × Nat) × List (Nat × Nat) × List (Nat × Nat × Nat) :=
 let ones:=rE dom T
 let zeros:=ra dom T
 let r1:=uP zeros ones 0
 let r2:=uQ ones zeros r1.2.2
 (r2.2.2 + 1,r1.1,r2.1,r1.2.1 ++ r2.2.1)
def mH (x : Nat) : List Nat → Nat
 | [] => 0
 | y :: ys => bif Nat.beq x y then 0 else 1 + mH x ys
def yo (dom T NN : Nat) (bps : List (Nat × Nat × Nat)) (dom_i : Nat) : Nat × List (Nat × Nat) :=
 let ones:=rE dom T
 let zeros:=ra dom T
 let mZ:=zeros.length
 let ones_i:=ones.filter (fun p => dom_i.testBit p)
 let zeros_i:=zeros.filter (fun z => dom_i.testBit z)
 let ip0:=mH (ones_i.headD 0) ones
 let iz0:=mH (zeros_i.headD 0) zeros
 let AAr:=bps.foldl (fun acc t => bif dom_i.testBit t.2.1 && dom_i.testBit t.2.2 then acc ||| (1 <<< t.1) else acc) 0
 let dmap:=(List.range 36).filterMap (fun p =>
   bif dom_i.testBit p then
     (bif T.testBit p then some (p,mH p ones * (mZ + 1) + 1 + iz0)
      else some (p,NN + ip0 * (mZ + 1) + 1 + mH p zeros))
   else none)
 (AAr,dmap)
def yN (dom_i : Nat) (avail_i : List Nat) (NN AAr : Nat) (dmap : List (Nat × Nat)) (avS : List W) : Bool :=
 avS.all (fun w =>
   let v:=vj dmap (Nat.land (za NN w.1.1) (za NN (AAr,AAr)))
   Nat.beq v 0 || Nat.beq v dom_i || avail_i.any (Nat.beq v))
def yG (l : List Nat) : Bool :=
 match l with
 | [] => true
 | x :: xs => !(xs.any (Nat.beq x)) && yG xs
theorem yQ : ∀ {l : List Nat},yG l=true → l.Nodup
 | [],_ => List.nodup_nil
 | x :: xs,h => by
   simp only [yG,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_false] at h
   refine List.nodup_cons.mpr ⟨fun hm => ?_,yQ h.2⟩
   have:=h.1 x hm;simp at this
def uR (dom T q NN AA : Nat) (bps : List (Nat × Nat × Nat)) (avS : List W)
   (s : Nat × Nat × Nat × List Nat) : Bool :=
 let dom_i:=s.1
 let T_i:=s.2.1
 let L_i:=s.2.2.1
 let avail_i:=s.2.2.2
 let info:=yo dom T NN bps dom_i
 let AAr:=info.1
 let dmap:=info.2
 decide (L_i ≤ q) && decide (q - L_i ≤ 15) &&
 Nat.beq (Nat.land T_i dom_i) T_i &&
 Nat.beq (Nat.land AAr AA) AAr && !Nat.beq AAr 0 &&
 yb dom_i T_i NN AAr dmap &&
 zB (dmap.map Prod.fst) &&
 yN dom_i avail_i NN AAr dmap avS
def ui (dom T q NN AA HX HY g B : Nat) (avail : List Nat)
   (subs : List (Nat × Nat × Nat × List Nat)) (avS : List W) : Bool :=
 let lay:=mG dom T
 let segsX:=lay.2.1
 let segsY:=lay.2.2.1
 let bps:=lay.2.2.2
 let P:=subs.map (fun s => let AAr:=(yo dom T NN bps s.1).1;za NN (AAr,AAr))
 let bud:=subs.map (fun s => q - s.2.2.1)
 Nat.beq lay.1 NN &&
 segsX.all (yw AA) &&
 segsY.all (yw AA) &&
 Nat.beq HX (zz segsX) &&
 Nat.beq HY (zz segsY) &&
 decide (AA < 2 ^ NN) && !Nat.beq AA 0 &&
 zD dom T NN AA bps &&
 zB (bps.map Prod.fst) &&
 yM true AA avS &&
 yn AA segsX segsY avS &&
 yH NN P avS &&
 yG (avS.map (fun w => za NN w.1.1)) &&
 yG (avS.map (fun w => w.2.2.2)) &&
 decide ((avS.map (fun w => za NN w.1.1))=avail.map (yq NN bps)) &&
 Nat.beq g (pL (List.replicate P.length 16)) &&
 Nat.beq B (pL (bud.map (16 + ·))) &&
 subs.all (uR dom T q NN AA bps avS)
theorem uj {dom_i T_i NN AA AAr : Nat} {avail_i : List Nat} {avS : List W}
 {dmap : List (Nat × Nat)}
 (hA : AA < 2 ^ NN) (hAr : AAr &&& AA=AAr)
 (hv : yb dom_i T_i NN AAr dmap=true) (hnd : (dmap.map Prod.fst).Nodup) (hTd : T_i &&& dom_i=T_i)
 (hok : yN dom_i avail_i NN AAr dmap avS=true)
 {S : Finset Nat} (hS : S⊆(avS.map (fun w => za NN w.1.1)).toFinset)
 {q n : Nat} (hsol : yh (za NN (AAr,AAr)) (AA &&& za NN (AAr,AAr)) q n (C (za NN (AAr,AAr)) (Im (za NN (AAr,AAr)) S))) :
 yh dom_i T_i q n (C dom_i (avail_i.toFinset : Set Nat)):=by
 have hAr_lt : AAr < 2 ^ NN:=zh hA hAr
 have hAA_Pr : AA &&& za NN (AAr,AAr)=AAr:=by
   rw [← yU NN AA,← zZ NN (AA,0) (AAr,AAr) hA hAr_lt];rw [Nat.and_comm AA AAr,hAr];simp [za]
 rw [hAA_Pr] at hsol;refine zf (ue hv hnd hTd hsol) le_rfl le_rfl ?_;rintro y ⟨x,hx,rfl⟩
 rcases hx with ⟨z,hz,rfl⟩ | (rfl | rfl)
 · have hz':=hS hz
   rw [List.mem_toFinset,List.mem_map] at hz'
   obtain ⟨w,hw,rfl⟩:=hz'
   simp only [yN,List.all_eq_true,Bool.or_eq_true,List.any_eq_true] at hok
   rcases hok w hw with (h0 | hd) | ⟨u,hu,huq⟩
   · rw [show vj dmap (za NN w.1.1 &&& za NN (AAr,AAr))=0 from Nat.eq_of_beq_eq_true h0];exact Or.inr (Or.inl rfl)
   · rw [show vj dmap (za NN w.1.1 &&& za NN (AAr,AAr))=dom_i from Nat.eq_of_beq_eq_true hd];exact Or.inr (Or.inr rfl)
   · rw [show vj dmap (za NN w.1.1 &&& za NN (AAr,AAr))=u from Nat.eq_of_beq_eq_true huq];exact Or.inl (List.mem_toFinset.mpr hu)
 · rw [re];exact Or.inr (Or.inl rfl)
 · rw [ru hv];exact Or.inr (Or.inr rfl)
theorem mI (dom T q NN AA HX HY g B : Nat) (avail : List Nat)
 (subs : List (Nat × Nat × Nat × List Nat)) (avS : List W)
 (hchk : ui dom T q NN AA HX HY g B avail subs avS=true)
 (hsubs : ∀ s∈subs,yh s.1 s.2.1 (s.2.2.1 - 1) 1 (C s.1 (s.2.2.2.toFinset : Set Nat)) → False)
 (hkn0 : ym AA HX HY g B q 0 (vb AA avS)=false)
 (hkn1 : ym AA HX HY g B q 1 avS=false)
 (h : yh dom T q 1 (C dom (avail.toFinset : Set Nat))) : False:=by
 set lay:=mG dom T
 set segsX:=lay.2.1
 set segsY:=lay.2.2.1
 set bps:=lay.2.2.2
 set P:=subs.map (fun s => let AAr:=(yo dom T NN bps s.1).1;za NN (AAr,AAr))
 set bud:=subs.map (fun s => q - s.2.2.1)
 have hchk' :
     Nat.beq lay.1 NN=true ∧
     segsX.all (yw AA)=true ∧
     segsY.all (yw AA)=true ∧
     Nat.beq HX (zz segsX)=true ∧
     Nat.beq HY (zz segsY)=true ∧
     decide (AA < 2 ^ NN)=true ∧
     !Nat.beq AA 0=true ∧
     zD dom T NN AA bps=true ∧
     zB (bps.map Prod.fst)=true ∧
     yM true AA avS=true ∧
     yn AA segsX segsY avS=true ∧
     yH NN P avS=true ∧
     yG (avS.map (fun w => za NN w.1.1))=true ∧
     yG (avS.map (fun w => w.2.2.2))=true ∧
     decide ((avS.map (fun w => za NN w.1.1))=avail.map (yq NN bps))=true ∧
     Nat.beq g (pL (List.replicate P.length 16))=true ∧
     Nat.beq B (pL (bud.map (16 + ·)))=true ∧
     subs.all (uR dom T q NN AA bps avS)=true:=by
   unfold ui at hchk;simp only [Bool.and_eq_true] at hchk
   obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1,c2⟩,c3⟩,c4⟩,c5⟩,c6⟩,c7⟩,c8⟩,c9⟩,c10⟩,c11⟩,c12⟩,c13⟩,c14⟩,c15⟩,c16⟩,c17⟩,c18⟩:=hchk
   exact ⟨c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18⟩
 obtain ⟨_,hSX,hSY,hHXb,hHYb,hAAb,hAA0b,hbps,hbpsInc,havSok,havSgood,havSp,havSndB,havSidxB,havSeqB,hgb,hBb,hsubAll⟩:=hchk'
 have hHX : HX=zz segsX:=Nat.eq_of_beq_eq_true hHXb
 have hHY : HY=zz segsY:=Nat.eq_of_beq_eq_true hHYb
 have hAA : AA < 2 ^ NN:=of_decide_eq_true hAAb
 have hAA0 : AA≠0:=fun h0 => by rw [h0] at hAA0b;simp at hAA0b
 have hbpsnd : (bps.map Prod.fst).Nodup:=ya hbpsInc
 have havSnd : (avS.map (fun w => za NN w.1.1)).Nodup:=yQ havSndB
 have havSidx : (avS.map (fun w => w.2.2.2)).Nodup:=yQ havSidxB
 have havSeq : (avS.map (fun w => za NN w.1.1))=avail.map (yq NN bps):=of_decide_eq_true havSeqB
 have hsubAll':=List.all_eq_true.mp hsubAll
 have hsubInfo : ∀ j (hj : j < subs.length),
     let s:=subs[j]
     let info:=yo dom T NN bps s.1
     let AAr:=info.1
     let dmap:=info.2
     s.2.2.1 ≤ q∧q - s.2.2.1 ≤ 15 ∧
     s.2.1 &&& s.1=s.2.1∧AAr &&& AA=AAr∧AAr≠0 ∧
     yb s.1 s.2.1 NN AAr dmap=true∧(dmap.map Prod.fst).Nodup ∧
     yN s.1 s.2.2.2 NN AAr dmap avS=true:=by
   intro j hj
   have hsj:=hsubAll' subs[j] (List.getElem_mem hj)
   unfold uR at hsj;simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hsj
   obtain ⟨⟨⟨⟨⟨⟨⟨a1,a2⟩,a3⟩,a4⟩,a5⟩,a6⟩,a7⟩,a8⟩:=hsj
   exact ⟨a1,a2,Nat.eq_of_beq_eq_true a3,Nat.eq_of_beq_eq_true a4,
     fun h0 => by rw [h0,Nat.beq_refl] at a5;exact Bool.noConfusion a5,
     a6,ya a7,a8⟩
 have hP_len : P.length=subs.length:=List.length_map _
 have hP_get : ∀ j (hj : j < P.length),P.getD j 0=za NN ((yo dom T NN bps subs[j].1).1,(yo dom T NN bps subs[j].1).1):=by
   intro j hj
   have hj' : j < subs.length:=by omega
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];simp [P]
 have hbud_get : ∀ j (hj : j < P.length),bud.getD j 0=q - subs[j].2.2.1:=by
   intro j hj
   have hj' : j < subs.length:=by omega
   have hbl : j < bud.length:=by simp [bud];omega
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hbl];simp [bud]
 have hP : ∀ j < P.length,P.getD j 0 &&& za NN (AA,AA)=P.getD j 0∧AA &&& P.getD j 0≠0∧AA &&& P.getD j 0≠P.getD j 0:=by
   intro j hj
   have hj' : j < subs.length:=by omega
   rw [hP_get j hj]
   obtain ⟨_,_,_,hAr_sub,hAr0,_,_,_⟩:=hsubInfo j hj'
   set AAr:=(yo dom T NN bps subs[j].1).1
   have hAr_lt : AAr < 2 ^ NN:=zh hAA hAr_sub
   have hPsub : za NN (AAr,AAr) &&& za NN (AA,AA)=za NN (AAr,AAr):=by
     rw [← zZ NN _ _ hAr_lt hAA,hAr_sub]
   have hAA_P : AA &&& za NN (AAr,AAr)=AAr:=by
     rw [← yU NN AA,← zZ NN (AA,0) (AAr,AAr) hAA hAr_lt,Nat.and_comm AA AAr,hAr_sub];simp [za]
   exact ⟨hPsub,by rw [hAA_P];exact hAr0,by rw [hAA_P];exact vF NN AAr hAr_lt hAr0⟩
 have hg : g=pk P.length (fun _ => 16):=by
   rw [Nat.eq_of_beq_eq_true hgb,vQ]
 have hB : B=pk P.length (fun j => 16 + bud.getD j 0):=by
   rw [Nat.eq_of_beq_eq_true hBb,rY,List.length_map,show bud.length=P.length by simp [bud,P]]
   refine zK fun j hj => ?_
   have hbl : j < bud.length:=by simp [bud];omega
   rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hbl];rfl
 have hb15 : ∀ j < P.length,bud.getD j 0 ≤ 15:=by
   intro j hj
   have hj' : j < subs.length:=by omega
   rw [hbud_get j hj];exact (hsubInfo j hj').2.1
 have hsolE : yh (za NN (AA,AA)) AA q 1
     (C (za NN (AA,AA)) ((avail.map (yq NN bps)).toFinset : Set Nat)) :=
   mt dom T NN AA bps hAA hbps hbpsnd avail h
 obtain ⟨k',hk',t',ht1,S',hS'sub,hmin'⟩:=mo hsolE
 have hS'm : ∀ x∈S',x &&& za NN (AA,AA)=x:=by
   intro x hx
   rcases hS'sub hx with h1 | h2
   · obtain ⟨w,_,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp h1)
     exact rp dom T NN AA bps hAA (zR hbps) w
   · rcases h2 with h20 | h2m
     · rw [h20];simp
     · rw [h2m];exact Nat.and_self _
 have hprop:=mN (mD NN AA hAA) hAA0 (vF NN AA hAA hAA0) hS'm hmin'
 have hS'av : S'⊆(avS.map (fun w => za NN w.1.1)).toFinset:=by
   rw [havSeq];intro x hx
   rcases hS'sub hx with h1 | h2
   · exact h1
   · rcases h2 with h20 | h2m
     · rw [h20] at hx;exact False.elim (hprop.1 hx)
     · rw [h2m] at hx;exact False.elim (hprop.2 hx)
 have hcl : Cl P AA q t' (fun j => bud.getD j 0) S':=by
   intro j hj q' hq' hsol_sub
   have hj' : j < subs.length:=by omega
   rw [hP_get j hj] at hsol_sub;dsimp only at hq';rw [hbud_get j hj] at hq'
   obtain ⟨hLq,_,hTd,hAr_sub,_,hdv,hdnd,hdav⟩:=hsubInfo j hj'
   have hsol_orig:=uj hAA hAr_sub hdv hdnd hTd hdav hS'av hsol_sub
   exact hsubs subs[j] (List.getElem_mem hj') (zf hsol_orig (by omega) ht1 subset_rfl)
 have hgo:=vA NN AA HX HY g B segsX segsY P hSX hSY hHX hHY hAA hAA0 hP hg q
 interval_cases t'
 · exact Bool.noConfusion (hkn0.symm.trans (hgo 0 (by omega) (fun j => bud.getD j 0) hb15 hB
     (vb AA avS) (mf havSok) (by rw [ut];exact havSgood)
     (by rw [mg];exact havSp) (by rw [vt];exact havSnd)
     (by rw [mh];exact havSidx) hcl hmin' hk' (by rw [vt];exact hS'av)))
 · exact Bool.noConfusion (hkn1.symm.trans (hgo 1 (by omega) (fun j => bud.getD j 0) hb15 hB
     avS havSok havSgood havSp havSnd havSidx hcl hmin' hk' hS'av))
def zV : Gate → Bool
 | ⟨.not,_⟩ => true
 | _ => false
theorem mJ (C : Circuit) : PEqualNP.NotBracket.notCount C=(C.gates.filter zV).length:=by
 unfold PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g with | mk op ins => cases op <;> rfl
section circuit
variable (m : Nat)
def gv (w : List Nat) (g : Gate) : Nat:=match g.op,g.inputs with
 | .and,[] => m
 | .and,[i] => w.getD i 0
 | .and,i :: j :: _ => w.getD i 0 &&& w.getD j 0
 | .or,[] => 0
 | .or,[i] => w.getD i 0
 | .or,i :: j :: _ => w.getD i 0 ||| w.getD j 0
 | .not,[] => m
 | .not,i :: _ => w.getD i 0 ^^^ m
 | _,_ => 0
def ex (gs : List Gate) (w : List Nat) : List Nat:=gs.foldl (fun w g => w ++ [gv m w g]) w
theorem vY {S : Set Nat} {w : List Nat} (hw : ∀ x∈w,x∈S) (h0 : 0∈S) (i : Nat) : w.getD i 0∈S:=by
 rw [List.getD_eq_getElem?_getD];by_cases h : i < w.length
 · rw [List.getElem?_eq_getElem h];exact hw _ (List.getElem_mem h)
 · rw [List.getElem?_eq_none (by omega)];exact h0
theorem kj {T : Nat} (gs : List Gate) : ∀ (w : List Nat) (S : Set Nat),(∀ x∈w,x∈S) → 0∈S → m∈S →
   (∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length ≤ 2) →
   (∃ i,(ex m gs w).getD i 0=T) → yh m T gs.length (gs.filter zV).length S:=by
 induction gs with
 | nil =>
   rintro w S hw h0 _ _ ⟨i,rfl⟩;exact ux (vY hw h0 i) 0 0
 | cons g gs ih =>
   intro w S hw h0 hm hg hT
   have hgs:=fun x hx => hg x (List.mem_cons_of_mem _ hx)
   have rd:=fun i => vY hw h0 i
   have stay : ∀ n',(gs.filter zV).length ≤ n' → gv m w g∈S → yh m T (g :: gs).length n' S:=fun n' hn' h =>
     zf (ih (w ++ [gv m w g]) S (fun x hx => by
       simp only [List.mem_append,List.mem_singleton] at hx
       rcases hx with hx | rfl
       · exact hw x hx
       · exact h) h0 hm hgs hT) (by simp) hn' subset_rfl
   have go : yh m T gs.length (gs.filter zV).length (insert (gv m w g) S):=ih (w ++ [gv m w g]) _ (fun x hx => by
       simp only [List.mem_append,List.mem_singleton] at hx
       rcases hx with hx | rfl
       · exact Or.inr (hw x hx)
       · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
   obtain ⟨hop,_⟩:=hg g List.mem_cons_self
   obtain ⟨o,l⟩:=g
   simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
   rcases hop with rfl | rfl | rfl
   · have hfn : ((⟨GateOp.and,l⟩ :: gs).filter zV).length=(gs.filter zV).length:=by simp [zV]
     rw [hfn]
     match l with
     | [] => exact stay _ le_rfl hm
     | [i] => exact stay _ le_rfl (rd i)
     | i :: j :: _ => exact Or.inr (Or.inr ⟨false,_,rd i,_,rd j,go⟩)
   · have hfn : ((⟨GateOp.or,l⟩ :: gs).filter zV).length=(gs.filter zV).length:=by simp [zV]
     rw [hfn]
     match l with
     | [] => exact stay _ le_rfl h0
     | [i] => exact stay _ le_rfl (rd i)
     | i :: j :: _ => exact Or.inr (Or.inr ⟨true,_,rd i,_,rd j,go⟩)
   · have hfn : ((⟨GateOp.not,l⟩ :: gs).filter zV).length=(gs.filter zV).length + 1:=by simp [List.filter_cons,zV]
     rw [hfn]
     match l with
     | [] => exact stay _ (by omega) hm
     | i :: _ => exact Or.inr (Or.inl ⟨(gs.filter zV).length,rfl,_,rd i,go⟩)
theorem kk {w : List Nat} (hw : ∀ x∈w,x &&& m=x) (g : Gate) : gv m w g &&& m=gv m w g:=by
 have rd : ∀ i,w.getD i 0 &&& m=w.getD i 0:=fun i => vY (S:={x | x &&& m=x}) hw (by simp) i
 unfold gv;split
 · simp
 · exact rd _
 · rw [Nat.and_assoc,rd]
 · simp
 · exact rd _
 · rw [Nat.and_or_distrib_right,rd,rd]
 · simp
 · rw [vd (Nat.and_self m),rd]
 · simp
theorem kl {gs : List Gate} : ∀ {w : List Nat},(∀ x∈w,x &&& m=x) → ∀ x∈ex m gs w,x &&& m=x:=by
 induction gs with
 | nil => intro w hw;exact hw
 | cons g gs ih =>
   intro w hw
   refine ih (w:=w ++ [gv m w g]) fun x hx => ?_
   simp only [List.mem_append,List.mem_singleton] at hx
   rcases hx with hx | rfl
   · exact hw x hx
   · exact kk m hw g
theorem mK (w : List Nat) (b i : Nat) : (w.map (fun x => x.testBit b)).getD i false=(w.getD i 0).testBit b:=by
 rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
 cases w[i]? <;> simp
theorem km {b : Nat} (hb : m.testBit b=true) (w : List Nat) (g : Gate)
   (hg : g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length ≤ 2) :
   (gv m w g).testBit b=g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false):=by
 have e1 : ∀ l,GateOp.and.eval l=l.all id:=fun _ => rfl
 have e2 : ∀ l,GateOp.or.eval l=l.any id:=fun _ => rfl
 have e3 : ∀ l,GateOp.not.eval l=!(l.headD false):=fun _ => rfl
 obtain ⟨o,l⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [mK];simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop;simp only at hlen
 rcases hop with rfl | rfl | rfl
 · match l,hlen with
   | [],_ => simp [gv,e1,hb]
   | [i],_ => simp [gv,e1]
   | [i,j],_ => simp [gv,e1]
 · match l,hlen with
   | [],_ => simp [gv,e2]
   | [i],_ => simp [gv,e2]
   | [i,j],_ => simp [gv,e2]
 · match l,hlen with
   | [],_ => simp [gv,e3,hb]
   | [i],_ => simp [gv,e3,hb]
   | [i,j],_ => simp [gv,e3,hb]
theorem ko {b : Nat} (hb : m.testBit b=true) (gs : List Gate) : ∀ (w : List Nat),
   (∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length ≤ 2) →
   (ex m gs w).map (fun x => x.testBit b) =
     gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)):=by
 induction gs with
 | nil => intro w _;rfl
 | cons g gs ih =>
   intro w hg;rw [List.foldl_cons,← km m hb w g (hg g List.mem_cons_self)]
   have:=ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
   rw [List.map_append] at this;exact this
end circuit
theorem mB : ∀ x∈rawWires,x &&& ALL36=x:=by decide
theorem vZ : ∀ x∈rawWires,∃ i < 12,x=rawWires.getD i 0:=by decide
theorem uS (i j : Fin 6) :
 rawWires.map (fun x => x.testBit (6 * i.val + j.val)) =
 List.ofFn (fun r : Fin 6 => decide (r=i)) ++ List.ofFn (fun c : Fin 6 => decide (c=j)):=by
 revert i j;decide
theorem kv (D : Circuit) (hD : FanInTwo D) (hN : PEqualNP.NotBracket.notCount D ≤ 1)
 (hrep : Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit TARGET (6 * i.val + j.val)) D) :
 yh ALL36 TARGET D.size 1 (C ALL36 (rawWires.toFinset : Set Nat)):=by
 obtain ⟨gates,out⟩:=D
 have hout : (ex ALL36 gates rawWires).getD out 0=TARGET:=by
   have hsub:=kl ALL36 (gs:=gates) mB
   have hsub':=vY (S:={x | x &&& ALL36=x}) hsub (by simp) out
   apply Nat.eq_of_testBit_eq;intro k
   by_cases hk : k < 36
   · have hA : ALL36.testBit k=true:=by revert k hk;decide
     rw [← mK,ko ALL36 hA gates rawWires hD]
     have hi : k / 6 < 6:=by omega
     have hj : k % 6 < 6:=by omega
     have hdiv : 6 * (k / 6) + k % 6=k:=by omega
     have hrw:=uS ⟨k / 6,hi⟩ ⟨k % 6,hj⟩
     simp only [hdiv] at hrw;rw [hrw]
     have hval:=hrep ⟨k / 6,hi⟩ ⟨k % 6,hj⟩
     simp only [hdiv] at hval;exact hval
   · have hA : ALL36.testBit k=false :=
       Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : ALL36 < 2 ^ 36) (Nat.pow_le_pow_right (by norm_num) (by omega)))
     have hT : TARGET.testBit k=false :=
       Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : TARGET < 2 ^ 36) (Nat.pow_le_pow_right (by norm_num) (by omega)))
     have e1:=congrArg (fun x => x.testBit k) hsub'
     simp only [Nat.testBit_and,hA,Bool.and_false] at e1;rw [← e1,hT]
 have hnc : (gates.filter zV).length ≤ 1:=by rw [← mJ ⟨gates,out⟩];exact hN
 exact zf (kj ALL36 gates rawWires (C ALL36 (rawWires.toFinset : Set Nat))
   (fun x hx => Or.inl (List.mem_toFinset.mpr hx))
   (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
   hD ⟨out,hout⟩) le_rfl hnc subset_rfl
def mm (d : Nat) (F : List Nat) (dom T_sub : Nat) (avail : List Nat) : Bool :=
 decide (d < 12) &&
 Nat.beq (Nat.land dom ALL36) dom &&
 Nat.beq (Nat.land TARGET dom) T_sub &&
 !Nat.beq T_sub 0 && !Nat.beq T_sub dom &&
 Nat.beq (Nat.land (rawWires.getD d 0) dom) 0 &&
 (List.range 12).all (fun j =>
   F.any (Nat.beq j) ||
   (let v:=Nat.land (rawWires.getD j 0) dom
    Nat.beq v 0 || Nat.beq v dom || avail.any (Nat.beq v)))
theorem kq {k t q : Nat} {S0 : Finset Nat}
 (hmin : vL ALL36 TARGET k t S0) (hk : k ≤ q) (ht : t ≤ 1) (hS0 : S0⊆rawWires.toFinset)
 (F : List Nat) (hF : ∀ i∈F,rawWires.getD i 0∉S0)
 (d dom T_sub : Nat) (avail : List Nat)
 (hchk : mm d F dom T_sub avail=true)
 (href : yh dom T_sub (q - 1) 1 (C dom (avail.toFinset : Set Nat)) → False) :
 rawWires.getD d 0∉S0:=by
 intro hd;unfold mm at hchk
 simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true,List.mem_range,
   Bool.or_eq_true,List.any_eq_true] at hchk
 obtain ⟨⟨⟨⟨⟨⟨_,hdmB⟩,hTdB⟩,hT0B⟩,hT1B⟩,hd0B⟩,hall⟩:=hchk
 have hdm : dom &&& ALL36=dom:=Nat.eq_of_beq_eq_true hdmB
 have hTd : TARGET &&& dom=T_sub:=Nat.eq_of_beq_eq_true hTdB
 have hT0 : T_sub≠0:=fun h0 => by rw [h0,Nat.beq_refl] at hT0B;exact Bool.noConfusion hT0B
 have hT1 : T_sub≠dom:=fun h1 => by rw [h1,Nat.beq_refl] at hT1B;exact Bool.noConfusion hT1B
 have hd0 : rawWires.getD d 0 &&& dom=0:=Nat.eq_of_beq_eq_true hd0B
 obtain ⟨q',hq',hsol⟩:=yO hdm (by rw [hTd];exact hT0) (by rw [hTd];exact hT1) hmin
 rw [hTd] at hsol
 have hpos : 0 < (S0.filter (vB dom)).card:=Finset.card_pos.mpr ⟨rawWires.getD d 0,Finset.mem_filter.mpr ⟨hd,Or.inl hd0⟩⟩
 have him : C dom (Im dom S0)⊆C dom (avail.toFinset : Set Nat):=by
   rintro y (⟨x,hx,rfl⟩ | hy)
   · obtain ⟨j,hj,rfl⟩:=vZ x (List.mem_toFinset.mp (hS0 hx))
     dsimp only
     rcases hall j hj with ⟨f,hf,hfj⟩ | ((h0 | h1) | ⟨u,hu,huv⟩)
     · rw [← Nat.eq_of_beq_eq_true hfj] at hf;exact False.elim (hF j hf hx)
     · rw [show rawWires.getD j 0 &&& dom=0 from Nat.eq_of_beq_eq_true h0];exact Or.inr (Or.inl rfl)
     · rw [show rawWires.getD j 0 &&& dom=dom from Nat.eq_of_beq_eq_true h1];exact Or.inr (Or.inr rfl)
     · rw [show rawWires.getD j 0 &&& dom=u from Nat.eq_of_beq_eq_true huv];exact Or.inl (List.mem_toFinset.mpr hu)
   · exact Or.inr hy
 exact href (zf hsol (by omega) ht him)
theorem mT {m T p q : Nat} (hp : m.testBit p=true) (hq : m.testBit q=true) :
   ∀ {k t : Nat} {S : Finset Nat},zC m T k t S → (∀ w∈S,w.testBit p=w.testBit q) → T.testBit p=T.testBit q:=by
 intro k;induction k with
 | zero =>
   intro t S ⟨_,hS⟩ hag;subst hS;exact hag T (by simp)
 | succ k ih =>
   intro t S hl hag
   rcases hl with ⟨t',rfl,a,U,rfl,hl⟩ | ⟨d,a,b,U,_,rfl,hl⟩
   · refine ih hl fun w hw => ?_
     simp only [Finset.mem_insert] at hw
     rcases hw with rfl | hw
     · simp [hp,hq,hag a (by simp)]
     · exact hag w (by simp [hw])
   · refine ih hl fun w hw => ?_
     simp only [Finset.mem_insert] at hw
     rcases hw with rfl | hw
     · simp [zP,hag a (by simp),hag b (by simp)]
     · exact hag w (by simp [hw])
def uT (F : List Nat) (p q : Nat) : Bool :=
 ALL36.testBit p && ALL36.testBit q && TARGET.testBit p && !TARGET.testBit q &&
 (List.range 12).all (fun j =>
 F.any (Nat.beq j) || ((rawWires.getD j 0).testBit p == (rawWires.getD j 0).testBit q))
theorem rZ {k t : Nat} {S0 : Finset Nat}
 (hl : zC ALL36 TARGET k t S0) (hS0 : S0⊆rawWires.toFinset)
 (F : List Nat) (hF : ∀ i∈F,rawWires.getD i 0∉S0)
 (p q : Nat) (hchk : uT F p q=true) : False:=by
 unfold uT at hchk
 simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,List.mem_range,Bool.or_eq_true,
   List.any_eq_true,beq_iff_eq] at hchk
 obtain ⟨⟨⟨⟨hp,hq⟩,hTp⟩,hTq⟩,hall⟩:=hchk
 have hag:=mT hp hq hl fun w hw => by
   obtain ⟨j,hj,rfl⟩:=vZ w (List.mem_toFinset.mp (hS0 hw))
   rcases hall j hj with ⟨f,hf,hfj⟩ | heq
   · rw [← Nat.eq_of_beq_eq_true hfj] at hf;exact False.elim (hF j hf hw)
   · exact heq
 rw [hTp,hTq] at hag;exact Bool.noConfusion hag
def kw : Nat → List (Nat × Nat) → List W
 | _,[] => []
 | i,(l,h) :: t => (((l,h),Nat.xor l h),((0,0,0),(false,i))) :: kw (i + 1) t
def kx : Nat → List (Nat × Nat × Nat × Nat) → List W
 | _,[] => []
 | i,(l,h,a,b) :: t => (((l,h),Nat.xor l h),((a,b,Nat.lor a b),(false,i))) :: kx (i + 1) t
theorem rT (dom T q NN AA HX HY : Nat) (avail : List Nat) (avS : List W)
 (hchk : ui dom T q NN AA HX HY 0 0 avail [] avS=true)
 (hkn0 : ym AA HX HY 0 0 q 0 (vb AA avS)=false)
 (hkn1 : ym AA HX HY 0 0 q 1 avS=false) :
 yh dom T q 1 (C dom (avail.toFinset : Set Nat)) → False :=
 mI dom T q NN AA HX HY 0 0 avail [] avS hchk (by simp) hkn0 hkn1

def d0 : Nat := 58902405120
def t0 : Nat := 571686912
def a0 : List Nat := [221184,14155776,905969664,57982058496,2181570560,4363141120,17452564480,34905128960]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q0 : yh d0 t0 6 1 (C d0 (a0.toFinset : Set Nat)) → False :=
 rT d0 t0 6 137 0xfdfbf7efdfbf7efdfbff7feffdffbff7fe 0x40080100200400800 0x10204081020408102000000000000000000 a0 (kw 0 [(0x1c3870e1c3870e1c3800000001ffbff7fe,0x1f80100200400801002),(0x20408102040810204000000ffc00000000,0x3f7efc000e01c0380700e01c),(0xc183060c183060c183ff7fe00000000000,0xfdf80000000300600c018030060),(0,0xfdfbf7e00000000003c0780f01e03c0780),(0x408102040810204080007fe00000000000,0x7e0000000fdf84308610c21843086),(0x24489122448912244800000ffc000007fe,0x3f0001f800000009012024048090120),(0x8102040810204081000000000003ff000,0x1f8000fc0007e00012424849092124248),(0x912244891224489123ff000001ff800000,0xfc000000003f0000020841082104208410)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d1 : Nat := 920350080
def t1 : Nat := 571687040
def a1 : List Nat := [3456,221184,14155776,905969664,34087040,68174080,272696320,545392640]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q1 : yh d1 t1 7 1 (C d1 (a1.toFinset : Set Nat)) → False :=
 rT d1 t1 7 143 0x3fbfbfbfbfbfbfbfbfbfeffbfeffbfeffbfe 0x401004010040100400 0x404040404040404040000000000000000000 a1 (kw 0 [(0x80808080808080808000000000000003fe,0x3fbfbf80e0380e0380e0380e),(0x7070707070707070700000000ffbfeff800,0x3f800000010040100401004010),(0x80808080808080808000003fe0000000000,0x3fbfbf800000000e0380e0380e0380e0),(0x3030303030303030303feff8000000000000,0x3fbf80000000000000300c0300c0300c0300),(0x109090909090909090800ff80000000003fe,0x3fbf8000000300c0300c0300c030),(0x90909090909090909000003fe00000ff800,0x3f8000000000003f902409024090240902),(0x2020202020202020200000000003fe00000,0x3f80003f8000003f80244912449124491244),(0x2424242424242424243fe00000ff80000000,0x3f8000003f8000088220882208822088)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d2 : Nat := 57811619840
def t2 : Nat := 1628655616
def a2 : List Nat := [217088,13893632,889192448,56908316672,1090785280,4363141120,17452564480,34905128960]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q2 : yh d2 t2 6 1 (C d2 (a2.toFinset : Set Nat)) → False :=
 rT d2 t2 6 145 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe 0x1008040201008040200 0x1008040201008040200000000000000000000 a2 (kw 0 [(0xf0783c1e0f0783c1e000000000ff7fbfdfe,0),(0x1008040201008040200000001fe000000000,0x7fbfdfe070381c0e070381c0e),(0x6030180c06030180c0007fbfc00000000000,0x1feff0000000180c06030180c06030),(0x804020100804020100ff0000000000000000,0xff7fbfc00000000000e070381c0e070381c0),(0xa150a8542a150a8542ff003fc000000001fe,0x1fe010080402010080402),(0x1209048241209048240000001fe00003fc00,0x3fc00ff000000028140a05028140a050),(0x40201008040201008000000000007f80000,0x7f801fe00003fc005229148a45229148a4),(0x482412090482412090007f80000ff0000000,0xff0000000007f80000844221108844221108)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d3 : Nat := 55630049280
def t3 : Nat := 1661145088
def a3 : List Nat := [208896,13369344,855638016,54760833024,1090785280,2181570560,17452564480,34905128960]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q3 : yh d3 t3 6 1 (C d3 (a3.toFinset : Set Nat)) → False :=
 rT d3 t3 6 143 0x3fbfbfbfbfbfbfbfbfbfeffbfeffbfeffbfe 0x401004010040100400 0x404040404040404040000000000000000000 a3 (kw 0 [(0x3838383838383838380000000003feffbfe,0x3f802008020080200802),(0,0x3fbfbfbf8003c0f03c0f03c0f03c),(0x1c1c1c1c1c1c1c1c1c000ffbfeff80000000,0x3f8000000000040100401004010040),(0x2020202020202020203fe000000000000000,0x3fbfbf800000000000380e0380e0380e0380),(0x24a4a4a4a4a4a4a4a4bfe00000ff800003fe,0x3f80004010040100401004),(0x80808080808080808000003fe0000000000,0x3f8000003f803f88a2288a2288a2288a),(0x101010101010101010000000000000ff800,0x3f803f803f800000150541505415054150),(0x121212121212121212000ff800003fe00000,0x3f8000003f80000000220882208822088220)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d4 : Nat := 55616683200
def t4 : Nat := 1661145216
def a4 : List Nat := [3264,208896,855638016,54760833024,1090523200,2181046400,17448371200,34896742400]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q4 : yh d4 t4 7 1 (C d4 (a4.toFinset : Set Nat)) → False :=
 rT d4 t4 7 145 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe 0x1008040201008040200 0x1008040201008040200000000000000000000 a4 (kw 0 [(0x100804020100804020000000000000001fe,0x7fbfdfe070381c0e070381c0e),(0xe070381c0e070381c000000000ff7fbfc00,0xff0000000080402010080402010),(0x70381c0e070381c0e0007fbfdfe000000000,0x1fe000000000100804020100804020),(0x804020100804020100ff0000000000000000,0xff7fbfc00000000000e070381c0e070381c0),(0x924924924924924924ff00001fe00003fc00,0x1fe010080402010080402),(0x21108844221108844200003fc000000001fe,0x3fc00ff000000028140a05028140a050),(0x40201008040201008000000000007f80000,0x7f801fe00003fc005229148a45229148a4),(0x482412090482412090007f80000ff0000000,0xff0000000007f80000844221108844221108)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d5 : Nat := 51254587392
def t5 : Nat := 10385281024
def a5 : List Nat := [192512,788529152,50465865728,1090523136,2181046272,4362092544,8724185088,34896740352]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q5 : yh d5 t5 6 1 (C d5 (a5.toFinset : Set Nat)) → False :=
 rT d5 t5 6 116 0x7feffdffbff7fefbefbefbefbefbe 0x1041041041041040 0x80100200400800000000000000000 a5 (kw 0 [(0x1e03c0780f01e000000000fbefbe,0x7fe082082082082082),(0x1e03c0780f01e0000fbefbe000000,0x3ff000104104104104104),(0x600c0180300600fbe000000000000,0x7feffdff800000e38e38e38e38e38),(0x2224448891122203e00003e00003e,0),(0x4008010020040000000f80000000,0x1ff8007fe28a28a28a28a28a),(0x400801002004000000000000f80,0xffc003ff000514514514514514),(0x48891122244488f8003e00003e000,0),(0x11022044088110000f80000f80000,0x7fe00000000000820820820820820)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d6 : Nat := 51254397888
def t6 : Nat := 10385096832
def a6 : List Nat := [3008,788529152,50465865728,1090519104,2181038208,4362076416,8724152832,34896611328]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q6 : yh d6 t6 6 1 (C d6 (a6.toFinset : Set Nat)) → False :=
 rT d6 t6 6 128 0x7f7f7f7f7f7f7f7f7fbfdfeff7fbfdfe 0x8040201008040200 0x80808080808080800000000000000000 a6 (kw 0 [(0x10101010101010100000000000001fe,0x7f7f7f7f0783c1e0f0783c1e),(0x1e1e1e1e1e1e1e1e00001feff7fbfc00,0x7f000000000804020100804020),(0x60606060606060607fbfc00000000000,0x7f7f7f000000000070381c0e070381c0),(0x2222222222222222003fc0000003fc00,0x7f0080402010080402),(0x5050505050505050000000007f801fe,0x7f00000000001008040201008040),(0,0x7f007f00007f0029148a45229148a4),(0x48484848484848487f80000ff0000000,0x7f00000201008040201008),(0x101010101010101000001fe000000000,0x7f0000007f0000004422110884422110)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d7 : Nat := 50466061248
def t7 : Nat := 9663860864
def a7 : List Nat := [3008,192512,50465865728,1073745984,2147491968,4294983936,8589967872,34359871488]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q7 : yh d7 t7 6 1 (C d7 (a7.toFinset : Set Nat)) → False :=
 rT d7 t7 6 128 0x7f7f7f7f7f7f7f7f7fbfdfeff7fbfdfe 0x8040201008040200 0x80808080808080800000000000000000 a7 (kw 0 [(0x10101010101010100000000000001fe,0x7f7f7f7f0783c1e0f0783c1e),(0x1e1e1e1e1e1e1e1e00001feff7fbfc00,0x7f000000000804020100804020),(0x60606060606060607fbfc00000000000,0x7f7f7f000000000070381c0e070381c0),(0x2222222222222222003fc0000003fc00,0x7f0080402010080402),(0x10101010101010100000000000001fe,0x7f7f00000000180c06030180c060),(0x4040404040404040000000007f80000,0x7f000000007f002110884422110884),(0x48484848484848487f80000ff0000000,0x7f00000201008040201008),(0x101010101010101000001fe000000000,0x7f0000007f0000004422110884422110)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d8 : Nat := 50175937408
def t8 : Nat := 9297723520
def a8 : List Nat := [2944,12058624,771751936,49392123904,2181562496,4363124992,8726249984,34904999936]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q8 : yh d8 t8 6 1 (C d8 (a8.toFinset : Set Nat)) → False :=
 rT d8 t8 6 143 0x3fbfbfbfbfbfbfbfbfbfeffbfeffbfeffbfe 0x401004010040100400 0x404040404040404040000000000000000000 a8 (kw 0 [(0x80808080808080808000000000000003fe,0x3fbfbf80e0380e0380e0380e),(0x3030303030303030300000000003feff800,0x3fbf8000000300c0300c0300c030),(0x1c1c1c1c1c1c1c1c1c000ffbfeff80000000,0x3f8000000000040100401004010040),(0x2020202020202020203fe000000000000000,0x3fbfbf800000000000380e0380e0380e0380),(0x4848484848484848480000000ff800003fe,0x3f80003f800000090240902409024090),(0x101010101010101010000000000000ff800,0x3f803f800000003f942509425094250942),(0x2a2a2a2a2a2a2a2a2a3fe003fe003fe00000,0x3f80004010040100401004),(0x101010101010101010000ff8000000000000,0x3f8000003f803f80002288a2288a2288a228)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d9 : Nat := 47994555136
def t9 : Nat := 9264349184
def a9 : List Nat := [2816,180224,11534336,738197504,47244640256,4363141376,8726282752,34905131008]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q9 : yh d9 t9 6 1 (C d9 (a9.toFinset : Set Nat)) → False :=
 rT d9 t9 6 128 0x7fbfdfeff7fbfdfefefefefefefefefe 0x10101010101010100 0x80402010080402000000000000000000 a9 (kw 0 [(0,0x7fbfdfe0e0e0e0e0e0e0e0e),(0x381c0e070381c0e0000000000fefefe,0),(0xc06030180c06030000000fefe000000,0xff00000001010101010101010),(0x30180c06030180c000fefe0000000000,0x1fe0000000002020202020202020),(0x4020100804020100fe00000000000000,0x7fbfc00000000000c0c0c0c0c0c0c0c0),(0x48241209048241200000000fe0000fe,0x3fdfe0000001fe6262626262626262),(0x592c964b2592c964fe00fefe0000fe00,0x3fc000404040404040404),(0x221108844221108800fe000000fe0000,0x7f80000ff7f800009898989898989898)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d10 : Nat := 46892497600
def t10 : Nat := 10385264768
def a10 : List Nat := [2752,176128,721420288,46170898432,1090523200,2181046400,8724185600,34896742400]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q10 : yh d10 t10 6 1 (C d10 (a10.toFinset : Set Nat)) → False :=
 rT d10 t10 6 137 0xffdffbff7feffdffbf7efdfbf7efdfbf7e 0x408102040810204080 0x10020040080100200000000000000000000 a10 (kw 0 [(0x4008010020040080000000000000007e,0x7feffdff870e1c3870e1c3870e),(0x380700e01c0380700000000000fdfbf00,0x3ff00000000081020408102040810),(0x3c0780f01e03c0780000fdfbf7e0000000,0),(0xc0180300600c01803f7e00000000000000,0xffdff800000000003060c183060c183060),(0x4488911222444889007e000007e0003f00,0x1ff810204081020408102),(0x84108210420841080000003f00000007e,0x1ffbff00000000183060c183060c1830),(0x91122244488911223f0001f800001f8000,0xffc00020408102040810204),(0x22044088110220440000fc00000fc00000,0xffc000007fe00000244891224489122448)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d11 : Nat := 45812984448
def t11 : Nat := 9296838784
def a11 : List Nat := [2688,172032,11010048,704643072,45097156608,2181570688,8726282752,34905131008]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q11 : yh d11 t11 6 1 (C d11 (a11.toFinset : Set Nat)) → False :=
 rT d11 t11 6 128 0x7fbfdfeff7fbfdfefefefefefefefefe 0x10101010101010100 0x80402010080402000000000000000000 a11 (kw 0 [(0x8040201008040200000000000000fe,0x3fdfe0606060606060606),(0x30180c06030180c0000000000fefe00,0x7f800000808080808080808),(0x40201008040201000000000fe000000,0x1feff00000003030303030303030),(0x381c0e070381c0e000fefefe00000000,0),(0x4020100804020100fe00000000000000,0x7fbfc00000000000c0c0c0c0c0c0c0c0),(0x884422110884422000000fe000000fe,0x3fc00ff7f800005858585858585858),(0x552a954aa552a954fe00fe00fe00fe00,0x1fe0202020202020202),(0x221108844221108800fe000000fe0000,0x7f801fe00003fc00a4a4a4a4a4a4a4a4)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d12 : Nat := 42540625920
def t12 : Nat := 1662144512
def a12 : List Nat := [159744,10223616,654311424,41875931136,1090785280,2181570560,4363141120,34905128960]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q12 : yh d12 t12 7 1 (C d12 (a12.toFinset : Set Nat)) → False :=
 rT d12 t12 7 145 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe 0x1008040201008040200 0x1008040201008040200000000000000000000 a12 (kw 0 [(0x70381c0e070381c0e000000000007fbfdfe,0x1fe010080402010080402),(0x80402010080402010000000000ff0000000,0xff7fbfc000e070381c0e070381c),(0x70381c0e070381c0e0007fbfdfe000000000,0x1fe000000000100804020100804020),(0x804020100804020100ff0000000000000000,0xff7fbfc00000000000e070381c0e070381c0),(0x9148a45229148a4522ff00001fe0000001fe,0x3fc00020100804020100804),(0x20100804020100804000003fc00000000000,0x3fc00007f801fe25128944a25128944a),(0xa05028140a0502814000000000ff003fc00,0x7f801fe0000000005028140a05028140a0),(0x442211088442211088007f80000007f80000,0xff0000000ff0000000884422110884422110)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d13 : Nat := 42540468672
def t13 : Nat := 1661993088
def a13 : List Nat := [2496,10223616,654311424,41875931136,1090781248,2181562496,4363124992,34904999936]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q13 : yh d13 t13 7 1 (C d13 (a13.toFinset : Set Nat)) → False :=
 rT d13 t13 7 137 0xfdfbf7efdfbf7efdfbff7feffdffbff7fe 0x40080100200400800 0x10204081020408102000000000000000000 a13 (kw 0 [(0x4081020408102040800000000000007fe,0x7efdf80700e01c0380700e),(0x8102040810204081000000000003ff000,0xfdfbf000000380700e01c038070),(0x70e1c3870e1c3870e0007feffdff800000,0x7e000000000004008010020040080),(0x810204081020408103ff00000000000000,0xfdfbf000000000000380700e01c0380700),(0x912244891224489123ff000001ff800000,0x3f0001f80901202404809012),(0x24489122448912244800000ffc000007fe,0x3f0001f800000009012024048090120),(0x8102040810204081000000000003ff000,0x1f807e0000000fc0142284508a1142284),(0x408102040810204080007fe00000000000,0xfc00000fc0007e00022444889112224448)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d14 : Nat := 42530404800
def t14 : Nat := 1661096064
def a14 : List Nat := [2496,159744,654311424,41875931136,1090523200,2181046400,4362092800,34896742400]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q14 : yh d14 t14 7 1 (C d14 (a14.toFinset : Set Nat)) → False :=
 rT d14 t14 7 145 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe 0x1008040201008040200 0x1008040201008040200000000000000000000 a14 (kw 0 [(0x100804020100804020000000000000001fe,0x7fbfdfe070381c0e070381c0e),(0xe070381c0e070381c000000000ff7fbfc00,0xff0000000080402010080402010),(0x70381c0e070381c0e0007fbfdfe000000000,0x1fe000000000100804020100804020),(0x804020100804020100ff0000000000000000,0xff7fbfc00000000000e070381c0e070381c0),(0x924924924924924924ff00001fe00003fc00,0x1fe010080402010080402),(0x21108844221108844200003fc000000001fe,0x3fc00ff000000028140a05028140a050),(0x40201008040201008000000000007f80000,0x7f801fe00003fc005229148a45229148a4),(0x482412090482412090007f80000ff0000000,0xff0000000007f80000844221108844221108)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d15 : Nat := 41886316992
def t15 : Nat := 1074942080
def a15 : List Nat := [2496,159744,10223616,41875931136,1074008128,2148016256,4296032512,34368260096]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q15 : yh d15 t15 7 1 (C d15 (a15.toFinset : Set Nat)) → False :=
 rT d15 t15 7 137 0xfdfbf7efdfbf7efdfbff7feffdffbff7fe 0x40080100200400800 0x10204081020408102000000000000000000 a15 (kw 0 [(0x4081020408102040800000000000007fe,0x7efdf80700e01c0380700e),(0x3870e1c3870e1c387000000ffdffbff000,0x3f0000000801002004008010),(0x408102040810204080007fe00000000000,0x7efdf80000000700e01c0380700e0),(0x810204081020408103ff00000000000000,0xfdfbf000000000000380700e01c0380700),(0x891224489122448913ff000000003ff000,0x1f800001f81102204408811022),(0x4081020408102040800000000000007fe,0x3f00fc03f000000a81502a0540a8150),(0x50a142850a142850a0007fe001ff800000,0x1f80000000000fc010220440881102204),(0x20408102040810204000000ffc00000000,0xfc0007e000007e00024448891122244488)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d16 : Nat := 664697280
def t16 : Nat := 588402816
def a16 : List Nat := [2496,159744,10223616,654311424,17043520,34087040,68174080,545392640]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q16 : yh d16 t16 7 1 (C d16 (a16.toFinset : Set Nat)) → False :=
 rT d16 t16 7 145 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe 0x1008040201008040200 0x1008040201008040200000000000000000000 a16 (kw 0 [(0x100804020100804020000000000000001fe,0x7fbfdfe070381c0e070381c0e),(0xe070381c0e070381c000000000ff7fbfc00,0xff0000000080402010080402010),(0x1008040201008040200000001fe000000000,0x7fbfdfe00000000070381c0e070381c0e0),(0xe070381c0e070381c0ff7fbfc00000000000,0xff0000000000000000804020100804020100),(0x22110884422110884400003fc0000003fc00,0x1fe0000001fe110884422110884422),(0x412090482412090482007f800000000001fe,0x3fc00ff000000028140a05028140a050),(0x140a05028140a050280000001fe007f80000,0xff000000000003fc00824120904824120904),(0x884422110884422110ff0000000ff0000000,0x7f80000007f80000442211088442211088)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d17 : Nat := 41449843072
def t17 : Nat := 571621504
def a17 : List Nat := [2432,155648,9961472,637534208,40802189312,2181570688,4363141376,34905131008]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q17 : yh d17 t17 7 1 (C d17 (a17.toFinset : Set Nat)) → False :=
 rT d17 t17 7 124 0x7efdfbf7efdfbf7effbfeffbfeffbfe 0x1004010040100400 0x8102040810204080000000000000000 a17 (kw 0 [(0x2040810204081020000000000003fe,0x3f7e018060180601806),(0xc183060c183060c00000003feff800,0x1f8000020080200802008),(0x102040810204081000000ff80000000,0x7efc000000c0300c0300c030),(0x60c183060c183060ffbfe0000000000,0x3f000000000100401004010040),(0,0x7efdf80000000000e0380e0380e0380),(0x2244891224489122003fe00000003fe,0x1f8000fdf8000260982609826098),(0x142850a142850a1400000ff800ff800,0xfc03f00000007e509425094250942),(0x4891224489122448ff800003fe00000,0x7e000007e0003f00892248922489224)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d18 : Nat := 40359057728
def t18 : Nat := 1628590080
def a18 : List Nat := [2368,151552,9699328,620756992,39728447488,1090785344,4363141376,34905131008]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q18 : yh d18 t18 6 1 (C d18 (a18.toFinset : Set Nat)) → False :=
 rT d18 t18 6 128 0x7f7f7f7f7f7f7f7f7fbfdfeff7fbfdfe 0x8040201008040200 0x80808080808080800000000000000000 a18 (kw 0 [(0,0x7f7f7f0381c0e070381c0e),(0x7070707070707070000000007fbfdfe,0),(0x8080808080808080000000ff0000000,0x7f7f0000000c06030180c06030),(0x3030303030303030003fdfe000000000,0x7f00000000001008040201008040),(0x40404040404040407f80000000000000,0x7f7f0000000000006030180c06030180),(0x51515151515151517f801fe0000001fe,0x7f00007f0482412090482412),(0xa0a0a0a0a0a0a0a0000000ff003fc00,0x7f7f0000007f0031188c46231188c4),(0x2424242424242424003fc00007f80000,0x7f00007f007f00004a25128944a25128)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d19 : Nat := 38177487040
def t19 : Nat := 1661079680
def a19 : List Nat := [2240,143360,9175040,587202560,37580963840,1090785344,2181570688,34905131008]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q19 : yh d19 t19 6 1 (C d19 (a19.toFinset : Set Nat)) → False :=
 rT d19 t19 6 128 0x7f7f7f7f7f7f7f7f7fbfdfeff7fbfdfe 0x8040201008040200 0x80808080808080800000000000000000 a19 (kw 0 [(0x10101010101010100000000000001fe,0x7f7f0180c06030180c06),(0x6060606060606060000000007fbfc00,0x7f00000201008040201008),(0,0x7f7f7f0000001c0e070381c0e070),(0x3838383838383838003fdfeff0000000,0),(0x40404040404040407f80000000000000,0x7f7f0000000000006030180c06030180),(0x4a4a4a4a4a4a4a4a7f80000ff003fc00,0x7f00007f0482412090482412),(0x111111111111111100001fe0000001fe,0x7f007f007f00002a150a8542a150a8),(0x2424242424242424003fc00007f80000,0x7f007f0000007f005128944a25128944)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d20 : Nat := 25088061440
def t20 : Nat := 1125208064
def a20 : List Nat := [94208,6029312,385875968,24696061952,1090785280,2181570560,4363141120,17452564480]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q20 : yh d20 t20 6 1 (C d20 (a20.toFinset : Set Nat)) → False :=
 rT d20 t20 6 143 0x3fbfbfbfbfbfbfbfbfbfeffbfeffbfeffbfe 0x401004010040100400 0x404040404040404040000000000000000000 a20 (kw 0 [(0x3838383838383838380000000003feffbfe,0x3f802008020080200802),(0x4040404040404040400000000ff80000000,0x3fbfbf8001c0701c0701c0701c),(0x181818181818181818000ffbfe0000000000,0x3fbf80000000060180601806018060),(0x2020202020202020203fe000000000000000,0x3fbfbf800000000000380e0380e0380e0380),(0x28a8a8a8a8a8a8a8a8bfe003fe00000003fe,0x3f80004010040100401004),(0x101010101010101010000ff8000000000000,0x3f8000003f803f88a2288a2288a2288a),(0x5050505050505050500000000ff800ff800,0x3f80003f80000000120481204812048120),(0x2020202020202020200000000003fe00000,0x3f80003f803f800000250942509425094250)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d21 : Nat := 25087968704
def t21 : Nat := 1125122176
def a21 : List Nat := [1472,6029312,385875968,24696061952,1090781248,2181562496,4363124992,17452499968]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q21 : yh d21 t21 6 1 (C d21 (a21.toFinset : Set Nat)) → False :=
 rT d21 t21 6 127 0x3efbefbefbefbefbeffeffeffeffeffe 0x1001001001001000 0x41041041041041040000000000000000 a21 (kw 0 [(0x2082082082082082000000000000ffe,0x3efbe00e00e00e00e00e),(0x4104104104104104000000000ffe000,0xfbef80000070070070070070),(0x18618618618618618000ffeffe000000,0xfbe000000000180180180180180),(0x20820820820820820ffe000000000000,0x3efbe000000000000e00e00e00e00e00),(0x28a28a28a28a28a28ffe000ffe000000,0xf8003e012012012012012),(0x12492492492492492000ffe000000ffe,0x3e00003e000000220220220220220),(0x4104104104104104000000000ffe000,0xf8003e000000f80484484484484484),(0,0x3e000f80f8003e000948948948948948)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d22 : Nat := 24702186944
def t22 : Nat := 1074876544
def a22 : List Nat := [1472,94208,6029312,24696061952,1074008128,2148016256,4296032512,17184130048]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q22 : yh d22 t22 7 1 (C d22 (a22.toFinset : Set Nat)) → False :=
 rT d22 t22 7 137 0xfdfbf7efdfbf7efdfbff7feffdffbff7fe 0x40080100200400800 0x10204081020408102000000000000000000 a22 (kw 0 [(0x4081020408102040800000000000007fe,0x7efdf80700e01c0380700e),(0x3870e1c3870e1c387000000ffdffbff000,0x3f0000000801002004008010),(0x408102040810204080007fe00000000000,0x7efdf80000000700e01c0380700e0),(0x810204081020408103ff00000000000000,0xfdfbf000000000000380700e01c0380700),(0x891224489122448913ff000000003ff000,0x1f800001f81102204408811022),(0x4081020408102040800000000000007fe,0x3f00fc03f000000a81502a0540a8150),(0x50a142850a142850a0007fe001ff800000,0x1f80000000000fc010220440881102204),(0x20408102040810204000000ffc00000000,0xfc0007e000007e00024448891122244488)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d23 : Nat := 16361779200
def t23 : Nat := 9851424768
def a23 : List Nat := [61440,3932160,251658240,16106127360,1090785280,2181570560,4363141120,8726282240]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q23 : yh d23 t23 7 1 (C d23 (a23.toFinset : Set Nat)) → False :=
 rT d23 t23 7 137 0xffdffbff7feffdffbf7efdfbf7efdfbf7e 0x408102040810204080 0x10020040080100200000000000000000000 a23 (kw 0 [(0x1c0380700e01c038000000000001fbf7e,0x1ff810204081020408102),(0x600c0180300600c0000000007efc00000,0x7feffc00060c183060c183060c),(0x380700e01c0380700000fdfbf000000000,0x3ff00000000081020408102040810),(0xc0180300600c01803f7e00000000000000,0xffdff800000000003060c183060c183060),(0x4849092124248490807e0003f00000007e,0xffc00020408102040810204),(0x1002004008010020000001f80000000000,0x1ff8007fe001ff952a54a952a54a952a),(0x280500a0140280500000000000fc03f00,0xffc003ff000000002850a142850a142850),(0xa514a294528a514a3f00fc0007e01f8000,0)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d24 : Nat := 16361718720
def t24 : Nat := 9851371648
def a24 : List Nat := [960,3932160,251658240,16106127360,1090781248,2181562496,4363124992,8726249984]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q24 : yh d24 t24 7 1 (C d24 (a24.toFinset : Set Nat)) → False :=
 rT d24 t24 7 145 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe 0x1008040201008040200 0x1008040201008040200000000000000000000 a24 (kw 0 [(0x100804020100804020000000000000001fe,0x7fbfdfe070381c0e070381c0e),(0x6030180c06030180c000000000007fbfc00,0x1feff0000000180c06030180c06030),(0x381c0e070381c0e07000003fdfeff0000000,0x3fc00000000000201008040201008040),(0xc06030180c06030180ff7f80000000000000,0xff7f80000000000000c06030180c06030180),(0x482412090482412090007f80000ff0000000,0xff00001fe090482412090482412),(0x1108844221108844220000001fe0000001fe,0x7f801fe0000000005028140a05028140a0),(0x2010080402010080400000000000003fc00,0xff003fc0000003fc00a25128944a25128944),(0xa45229148a45229148ff003fc00007f80000,0x7f80000040201008040201008)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d25 : Nat := 16357848000
def t25 : Nat := 9848279168
def a25 : List Nat := [960,61440,251658240,16106127360,1090523200,2181046400,4362092800,8724185600]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q25 : yh d25 t25 6 1 (C d25 (a25.toFinset : Set Nat)) → False :=
 rT d25 t25 6 143 0x3feffbfeffbfeffbfefefefefefefefefefe 0x1010101010101010100 0x401004010040100400000000000000000000 a25 (kw 0 [(0x20080200802008020000000000000000fe,0x3feffbfe0e0e0e0e0e0e0e0e0e),(0x1c0701c0701c0701c0000000000fefefe00,0xff80000000101010101010101010),(0xe0380e0380e0380e00000fefefe00000000,0x3fe0000000000202020202020202020),(0x300c0300c0300c0300fefe00000000000000,0x3feff8000000000000c0c0c0c0c0c0c0c0c0),(0x12449124491244912400fe0000fe0000fe00,0x3fe020202020202020202),(0x42108421084210842000000fe00000000fe,0xff800ff80000000505050505050505050),(0x8020080200802008000000000000fe0000,0x3fe003fe00000ff800a4a4a4a4a4a4a4a4a4),(0x290a4290a4290a4290fe00fe0000fe000000,0x3fe00000080808080808080808)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d26 : Nat := 16110121920
def t26 : Nat := 9666875520
def a26 : List Nat := [960,61440,3932160,16106127360,1074008128,2148016256,4296032512,8592065024]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q26 : yh d26 t26 7 1 (C d26 (a26.toFinset : Set Nat)) → False :=
 rT d26 t26 7 145 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe 0x1008040201008040200 0x1008040201008040200000000000000000000 a26 (kw 0 [(0x100804020100804020000000000000001fe,0x7fbfdfe070381c0e070381c0e),(0xe070381c0e070381c000000000ff7fbfc00,0xff0000000080402010080402010),(0x30180c06030180c06000003fdfe000000000,0x3fdfe00000000030180c06030180c060),(0xc06030180c06030180ff7f80000000000000,0xff7f80000000000000c06030180c06030180),(0x422110884422110884007f8000000003fc00,0x1fe0000001fe110884422110884422),(0x100804020100804020000000000000001fe,0x7fbfc00ff000000068341a0d068341a0d0),(0x140a05028140a050280000001fe007f80000,0xff000000000003fc00824120904824120904),(0xa8542a150a8542a150ff003fc00ff0000000,0x7f80000040201008040201008)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d27 : Nat := 255652800
def t27 : Nat := 187748480
def a27 : List Nat := [960,61440,3932160,251658240,17043520,34087040,68174080,136348160]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q27 : yh d27 t27 7 1 (C d27 (a27.toFinset : Set Nat)) → False :=
 rT d27 t27 7 143 0x3feffbfeffbfeffbfefefefefefefefefefe 0x1010101010101010100 0x401004010040100400000000000000000000 a27 (kw 0 [(0x20080200802008020000000000000000fe,0x3feffbfe0e0e0e0e0e0e0e0e0e),(0x1c0701c0701c0701c0000000000fefefe00,0xff80000000101010101010101010),(0x60180601806018060000000fefe00000000,0xffbfe0000000000606060606060606060),(0x380e0380e0380e0380fefefe000000000000,0x3fe000000000000000808080808080808080),(0x842108421084210840000fe00000000fe00,0x3fe00000003fe222222222222222222),(0x10240902409024090200fe000000000000fe,0xff800ff80000000505050505050505050),(0x280a0280a0280a02800000000fe00fe0000,0x3fe0000000000ff800848484848484848484),(0x250942509425094250fe0000fe00fe000000,0x3fe00000080808080808080808)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d28 : Nat := 7635497408
def t28 : Nat := 1125142656
def a28 : List Nat := [448,28672,1835008,117440512,7516192768,1090785344,2181570688,4363141376]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q28 : yh d28 t28 7 1 (C d28 (a28.toFinset : Set Nat)) → False :=
 rT d28 t28 7 128 0x7f7f7f7f7f7f7f7f7fbfdfeff7fbfdfe 0x8040201008040200 0x80808080808080800000000000000000 a28 (kw 0 [(0x10101010101010100000000000001fe,0x7f7f0180c06030180c06),(0x6060606060606060000000007fbfc00,0x7f00000201008040201008),(0x8080808080808080000000ff0000000,0x7f7f0000000c06030180c06030),(0x3030303030303030003fdfe000000000,0x7f00000000001008040201008040),(0x40404040404040407f80000000000000,0x7f7f0000000000006030180c06030180),(0x52525252525252527f801fe00003fc00,0x7f00007f0482412090482412),(0x2121212121212121003fc000000001fe,0x7f007f007f00002a150a8542a150a8),(0xc0c0c0c0c0c0c0c0000000ff7f80000,0x7f007f0000007f005128944a25128944)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d29 : Nat := 59992968640
def t29 : Nat := 1661993088
def a29 : List Nat := [3520,14417920,922746880,59055800320,1090781248,2181562496,4363124992,17452499968,34904999936]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q29 : yh d29 t29 8 1 (C d29 (a29.toFinset : Set Nat)) → False :=
 mI d29 t29 8 189 0xfdfbf7efdfbf7efdfbf7efdfbfff7ffefffdfffbfff7ffe 0x40008001000200040008000 0x102040810204081020408102000000000000000000000000 528 560 a29 [(d13,t13,8,a13),(d21,t21,7,a21)] (kx 0 [(0x4081020408102040810204080000000000000000007ffe,0x3f7efdf800f001e003c007800f001e,0,0),(0x810204081020408102040810000000000000003fff0000,0x3f7efdf800000000f001e003c007800f001e0,0,0),(0x70e1c3870e1c3870e1c3870e00007ffefffdfff80000000,0xfdf80000000000000030006000c0018003000600,0,0),(0x8102040810204081020408103fff0000000000000000000,0xfdfbf7e000000000000000003c007800f001e003c007800,0,0),(0x9122448912244891224489123fff00000001fff80000000,0x1f800001f80110022004400880110022,0,0),(0x24489122448912244891224480000000fffc00000007ffe,0x7e0000000fc0000000004200840108021004200840,0,0),(0x810204081020408102040810000000000000003fff0000,0x3f0001f80000000000fc009021204240848109021204,0,0),(0,0x1f8000fc0007e000007e00012442488491092212442488,1,0),(0x40810204081020408102040800007ffe000000000000000,0xfc000000003f000003f0000020884110822104420884110,32,0)]) (by decide +kernel) (by intro s hs;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs;rcases hs with rfl|rfl;exacts [q13,q21]) (by decide +kernel) (by decide +kernel)
def d30 : Nat := 58902408576
def t30 : Nat := 571687040
def a30 : List Nat := [3456,221184,14155776,905969664,57982058496,2181570688,4363141376,17452565504,34905131008]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q30 : yh d30 t30 8 1 (C d30 (a30.toFinset : Set Nat)) → False :=
 mI d30 t30 8 203 0x3fbfbfbfbfbfbfbfbfbfbfbfbfbffefffbffefffbffefffbffe 0x4001000400100040010004000 0x404040404040404040404040400000000000000000000000000 16912 17936 a30 [(d17,t17,8,a17),(d1,t1,8,a1),(d0,t0,7,a0)] (kx 0 [(0x8080808080808080808080808000000000000000000003ffe,0x3fbfbf800e003800e003800e003800e,1024,0),(0x707070707070707070707070700000000000fffbffefff8000,0x3f8000000010004001000400100040010,0,0),(0x808080808080808080808080800000003ffe00000000000000,0x3fbfbf8000000000e003800e003800e003800e0,0,0),(0x303030303030303030303030303ffefff800000000000000000,0x3fbf8000000000000003000c003000c003000c00300,0,0),(0,0x3fbfbfbf8000000000000000003c00f003c00f003c00f003c00,32,0),(0x109090909090909090909090908000fff800000000000003ffe,0x3f800000003fbf800000043010c043010c043010c0430,0,0),(0x909090909090909090909090900000003ffe0000000fff8000,0x3f80003f8000000000003f8902240890224089022408902,0,0),(0x2020202020202020202020202000000000000003ffe0000000,0x3f80003f80003f8000003f801244491124449112444911244,1,0),(0x242424242424242424242424243ffe0000000fff80000000000,0x3f80000000003f8000003f80002088822208882220888222088,0,0)]) (by decide +kernel) (by intro s hs;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs;rcases hs with rfl|rfl|rfl;exacts [q17,q1,q0]) (by decide +kernel) (by decide +kernel)
def d31 : Nat := 51254590400
def t31 : Nat := 10385281152
def a31 : List Nat := [3008,192512,788529152,50465865728,1090523200,2181046400,4362092800,8724185600,34896742400]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q31 : yh d31 t31 8 1 (C d31 (a31.toFinset : Set Nat)) → False :=
 mI d31 t31 8 219 0x3ffbffbffbffbffbffbffbffbffbfeffbfeffbfeffbfeffbfeffbfe 0x4010040100401004010040100400 0x4004004004004004004004004000000000000000000000000000000 554189328 588826160 a31 [(d14,t14,8,a14),(d5,t5,7,a5),(d25,t25,7,a25),(d6,t6,7,a6),(d10,t10,7,a10),(d7,t7,7,a7)] (kx 0 [(0x80080080080080080080080080000000000000000000000003fe,0x3ffbffbffbff81e0781e0781e0781e0781e0781e,32,0),(0xf00f00f00f00f00f00f00f00f0000000000000003feffbfeff800,0x3ff8000000000000200802008020080200802008020,32768,0),(0xf00f00f00f00f00f00f00f00f0000003feffbfeff8000000000000,0x3ff8000000000000000401004010040100401004010040,33554432,0),(0x3003003003003003003003003003feff80000000000000000000000,0x3ffbffbff800000000000000000380e0380e0380e0380e0380e0380,0,0),(0x111111111111111111111111111000ff80000000ff80000000ff800,0x3ff8020080200802008020080200802,0,0),(0x2082082082082082082082082080000000003fe0000000000003fe,0x3ff8003ff8000000000000a0280a0280a0280a0280a0280a0,0,0),(0x2002002002002002002002002000000000000000000003fe00000,0x3ff8003ff8000000003ff8001445114451144511445114451144,1048576,0),(0x2442442442442442442442442443fe00000ff80000000ff80000000,0x3ff8000000080200802008020080200802008,1,0),(0x88088088088088088088088088000003fe00000003fe0000000000,0x3ff8000000000003ff8000000002108421084210842108421084210,1024,0)]) (by decide +kernel) (by intro s hs;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs;rcases hs with rfl|rfl|rfl|rfl|rfl|rfl;exacts [q14,q5,q25,q6,q10,q7]) (by decide +kernel) (by decide +kernel)
def d32 : Nat := 42540628416
def t32 : Nat := 1662144640
def a32 : List Nat := [2496,159744,10223616,654311424,41875931136,1090785344,2181570688,4363141376,34905131008]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q32 : yh d32 t32 9 1 (C d32 (a32.toFinset : Set Nat)) → False :=
 mI d32 t32 9 219 0x3feffbfeffbfeffbfeffbfeffbfeffeffeffeffeffeffeffeffeffe 0x1001001001001001001001001000 0x4010040100401004010040100400000000000000000000000000000 18159675916816 20428527027761 a32 [(d28,t28,8,a28),(d17,t17,8,a17),(d14,t14,8,a14),(d12,t12,8,a12),(d15,t15,8,a15),(d13,t13,8,a13),(d16,t16,8,a16),(d18,t18,7,a18),(d19,t19,7,a19)] (kx 0 [(0x20080200802008020080200802000000000000000000000000ffe,0x3feffbfe00e00e00e00e00e00e00e00e00e,32768,0),(0x1c0701c0701c0701c0701c0701c000000000000000ffeffeffe000,0xff80000000010010010010010010010010010,33554432,0),(0x200802008020080200802008020000000000000ffe000000000000,0x3feffbfe00000000000e00e00e00e00e00e00e00e00e0,1024,0),(0x1c0701c0701c0701c0701c0701c0000ffeffeffe000000000000000,0xff800000000000000000100100100100100100100100100,1048576,0),(0x2008020080200802008020080200ffe000000000000000000000000,0x3feffbfe00000000000000000000e00e00e00e00e00e00e00e00e00,1073741824,0),(0x2449124491244912449124491244ffe000000ffe000000000ffe000,0x3fe00000003fe022022022022022022022022022,32,0),(0x822088220882208822088220882000000ffe000000000000000ffe,0x3fe00000ff800ff80000000250250250250250250250250250,34359738368,0),(0x280a0280a0280a0280a0280a028000000000000ffe000ffe000000,0xff800ff8000000000000ff800504504504504504504504504504,1099511627776,0),(0x1104411044110441104411044110000ffe000000000ffe000000000,0x3fe00000003fe00000003fe00000888888888888888888888888888,1,0)]) (by decide +kernel) (by intro s hs;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs;rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl;exacts [q28,q17,q14,q12,q15,q13,q16,q18,q19]) (by decide +kernel) (by decide +kernel)
def d33 : Nat := 59993193920
def t33 : Nat := 1662210176
def a33 : List Nat := [3520,225280,14417920,922746880,59055800320,1090785344,2181570688,4363141376,17452565504,34905131008]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q33 : yh d33 t33 10 1 (C d33 (a33.toFinset : Set Nat)) → False :=
 mI d33 t33 10 326 0x1ffbff7feffdffbff7feffdffbff7feffdffbff7fefffefffefffefffefffefffefffefffefffefffe 0x10001000100010001000100010001000100010000 0x2004008010020040080100200400801002004008000000000000000000000000000000000000000000 0x8421084210842108421084210 0x9ce739ce7294a5294a5294630 a33 [(d32,t32,10,a32),(d30,t30,9,a30),(d29,t29,9,a29),(d28,t28,8,a28),(d17,t17,8,a17),(d1,t1,8,a1),(d4,t4,8,a4),(d14,t14,8,a14),(d12,t12,8,a12),(d15,t15,8,a15),(d22,t22,8,a22),(d13,t13,8,a13),(d16,t16,8,a16),(d18,t18,7,a18),(d19,t19,7,a19),(d20,t20,7,a20),(d0,t0,7,a0),(d2,t2,7,a2),(d21,t21,7,a21),(d3,t3,7,a3)] (kx 0 [(0x801002004008010020040080100200400801002000000000000000000000000000000000000fffe,0xffdffbff7fe001e001e001e001e001e001e001e001e001e001e,0x802108000000010000000000,0),(0xf01e03c0780f01e03c0780f01e03c0780f01e03c00000000000000000000fffefffefffefffe0000,0x7fe000000000000020002000200020002000200020002000200020,0x40000000080000000000400,0),(0x100200400801002004008010020040080100200400000000000000000fffe00000000000000000000,0x7feffdffbff0000000000000003c003c003c003c003c003c003c003c003c003c0,35433480192,0),(0xe01c0380700e01c0380700e01c0380700e01c03800000fffefffefffe000000000000000000000000,0x1ffbff00000000000000000000000000c000c000c000c000c000c000c000c000c000c00,0x4200000000000,0),(0x100200400801002004008010020040080100200400fffe000000000000000000000000000000000000,0x1ffbff7feffc000000000000000000000000000000f000f000f000f000f000f000f000f000f000f000,0x1000000002000000,0),(0x121242484909212424849092124248490921242484fffe00000000fffe0000000000000000fffe0000,0x3ff000000000007fe0042004200420042004200420042004200420042,0x100000000000002100020,0),(0x4088110220440881102204408811022044088110200000000fffe000000000000000000000000fffe,0xffc00000000001ff8007fe0000000000010a010a010a010a010a010a010a010a010a010a0,0x2000020000000000000000,0),(0x120240480901202404809012024048090120240480000000000000000fffe00000000fffe00000000,0x7fe000003ff00000000000000000003ff0002404240424042404240424042404240424042404,0x800000400000000040000000,0),(0x4008010020040080100200400801002004008010000000000000000000000000fffe000000000000,0x3ff000001ff800000ffc00000000001ff8000004908490849084908490849084908490849084908,0x421080210800108001,0),(0x881102204408811022044088110220440881102200000fffe000000000000fffe0000000000000000,0x1ff800000000000007fe00000000000ffc000000008210821082108210821082108210821082108210,0x40008000004000000008000,0)]) (by decide +kernel) (by intro s hs;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs;rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl;exacts [q32,q30,q29,q28,q17,q1,q4,q14,q12,q15,q22,q13,q16,q18,q19,q20,q0,q2,q21,q3]) (by decide +kernel) (by decide +kernel)
def d34 : Nat := 51266911168
def t34 : Nat := 10388426880
def a34 : List Nat := [3008,192512,12320768,788529152,50465865728,1090785344,2181570688,4363141376,8726282752,34905131008]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q34 : yh d34 t34 10 1 (C d34 (a34.toFinset : Set Nat)) → False :=
 mI d34 t34 10 338 0x1fff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffe 0x2001000800400200100080040020010008004002000 0x2000800200080020008002000800200080020008000000000000000000000000000000000000000000000 0x42108421084210842108421084210 0x4e739ce739ce7294a5294a5294a30 a34 [(d32,t32,10,a32),(d31,t31,9,a31),(d28,t28,8,a28),(d27,t27,8,a27),(d17,t17,8,a17),(d24,t24,8,a24),(d14,t14,8,a14),(d12,t12,8,a12),(d15,t15,8,a15),(d13,t13,8,a13),(d26,t26,8,a26),(d23,t23,8,a23),(d16,t16,8,a16),(d8,t8,7,a8),(d18,t18,7,a18),(d19,t19,7,a19),(d9,t9,7,a9),(d11,t11,7,a11),(d5,t5,7,a5),(d25,t25,7,a25),(d6,t6,7,a6),(d10,t10,7,a10),(d7,t7,7,a7)] (kx 0 [(0x1000400100040010004001000400100040010004000000000000000000000000000000000000001ffe,0x1fff7ffdfff7ffc01e00f007803c01e00f007803c01e00f007803c01e,0x40000000080000800000000,0),(0x1e007801e007801e007801e007801e007801e007800000000000000000000000001ffefff7ffbffc000,0x7ffc00000000000000020010008004002001000800400200100080040020,0x10000000020000200002000000,0),(0x6001800600180060018006001800600180060018000000000000000000007ffbffc0000000000000000,0x1fff7ffdfff0000000000000000001c00e007003801c00e007003801c00e007003801c0,0x4210840000000000000040000020,0),(0x7801e007801e007801e007801e007801e007801e000000007ffbffdffefff00000000000000000000000,0x7ffc0000000000000000000000000000200100080040020010008004002001000800400200,0x4000000000000004010000000000,0),(0x1800600180060018006001800600180060018006001ffefff000000000000000000000000000000000000,0x1fff7ffdfff00000000000000000000000000000001c00e007003801c00e007003801c00e007003801c00,0x1000000000008000,0),(0x882220888222088822208882220888222088822208000fff0000000000fff00000000000000003ffc000,0x1fff000000000000007ffc042021010808404202101080840420210108084042,0x2100020000000000100000,0),(0x1010404101040410104041010404101040410104040000000000001ffe00000000000000000000001ffe,0x1fff00000007ffc0007ffc000000000000004a025012809404a025012809404a025012809404a0,0x100400000000000000000,0),(0x2400900240090024009002400900240090024009000000000000000000000003ffc0000007ff8000000,0x7ffc0007ffc000000000000000000001fff0000a045022811408a045022811408a045022811408a04,0x200002008000000000000000000,0),(0x1248492124849212484921248492124849212484921ffe0000003ffc0000007ff8000000fff0000000000,0x7ffc0000000008004002001000800400200100080040020010008,0x8401000210840100401,0),(0x4101040410104041010404101040410104041010400000007ff80000000000000001ffe0000000000000,0x1fff00000000001fff00000000001fff00000000001110888444222111088844422211108884442221110,0x800000000084000002008400,0)]) (by decide +kernel) (by intro s hs;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs;rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl;exacts [q32,q31,q28,q27,q17,q24,q14,q12,q15,q13,q26,q23,q16,q8,q18,q19,q9,q11,q5,q25,q6,q10,q7]) (by decide +kernel) (by decide +kernel)
def d35 : Nat := 68719476672
def t35 : Nat := 10388492416
def a35 : List Nat := [4032,258048,16515072,1056964608,67645734912,1090785344,2181570688,4363141376,8726282752,17452565504,34905131008]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q35 : yh d35 t35 11 1 (C d35 (a35.toFinset : Set Nat)) → False :=
 mI d35 t35 11 479 0x3fff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffe 0x400020001000080004000200010000800040002000100008000400020000 0x400080010002000400080010002000400080010002000400080010002000000000000000000000000000000000000000000000000000000000000000 0x842108421084210842108421084210 0xa52949ce739ce739ce739ce5294610 a35 [(d34,t34,11,a34),(d33,t33,11,a33),(d32,t32,10,a32),(d30,t30,9,a30),(d31,t31,9,a31),(d29,t29,9,a29),(d28,t28,8,a28),(d27,t27,8,a27),(d17,t17,8,a17),(d24,t24,8,a24),(d1,t1,8,a1),(d4,t4,8,a4),(d14,t14,8,a14),(d12,t12,8,a12),(d15,t15,8,a15),(d22,t22,8,a22),(d13,t13,8,a13),(d26,t26,8,a26),(d23,t23,8,a23),(d16,t16,8,a16),(d8,t8,7,a8),(d18,t18,7,a18),(d19,t19,7,a19),(d20,t20,7,a20)] (kx 0 [(0x10002000400080010002000400080010002000400080010002000400080000000000000000000000000000000000000000000000000000001fffe,0x1fffbfff7ffefffdfff8007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e,0x80000040000020000000000000000,0),(0x3e007c00f801f003e007c00f801f003e007c00f801f003e007c00f801f00000000000000000000000000000000003fffdfffeffff7fffbfffc0000,0xfffc000000000000000000000800040002000100008000400020001000080004000200010000800040,0x10000100000000200002000000,0),(0xc00180030006000c00180030006000c00180030006000c00180030006000000000000000000000000000ffff7fff80000000000000000000000000,0xfffdfffbfff7ffe000000000000000000000000f00078003c001e000f00078003c001e000f00078003c001e000f000780,0x1080000000100000,0),(0xf001e003c007800f001e003c007800f001e003c007800f001e003c00780000000000ffff7fffbfffdfffe0000000000000000000000000000000000,0x3fff7ffe00000000000000000000000000000000000000300018000c0006000300018000c0006000300018000c000600030001800,0x2008400000000000000000,0),(0x30006000c00180030006000c00180030006000c00180030006000c0018003fffdfffe000000000000000000000000000000000000000000000000000,0x3fff7ffefffdfff8000000000000000000000000000000000000000000003c001e000f00078003c001e000f00078003c001e000f00078003c001e000,0x800000000004000800000000,0),(0x11022204440888111022204440888111022204440888111022204440888100001fffe0000000000001fffe00000000000000000000000003fffc0000,0x7ffe0000000000000000001fff801040082004100208010400820041002080104008200410020801040082,0x10000000000004010000008000,0),(0x20104020804100820104020804100820104020804100820104020804100800000000000000003fffc0000000000000000000000000000000001fffe,0x1fff8000000000000003fff0000fffc00000000000000000004280214010a0085004280214010a0085004280214010a00850042802140,0x200000000000000000000000000,0),(0x44008801100220044008801100220044008801100220044008801100220000000000000000000000000000007fff80000000000007fff800000000,0xfffc00000007ffe000000000000000000000000000000fffc000090084804240212010900848042402120109008480424021201090084804,0x4000000000000080000000000000,0),(0x2488491092212442488491092212442488491092212442488491092212443fffc000000007fff800000000ffff0000000000000ffff0000000000000,0x7ffe0000000000100008000400020001000080004000200010000800040002000100008,0x84200800108421084010042008420,0),(0x1000200040008001000200040008001000200040008001000200040008000000000000000000000000000000000000001fffe00000000000000000,0x7ffe00000003fff00000001fff8000000000000003fff00000000000124209210490824841242092104908248412420921049082484124209210,0x4210842100421000210840100401,0),(0x82010402080410082010402080410082010402080410082010402080410000000000ffff0000000000000000000003fffc000000000000000000000,0x3fff0000000000000000000fffc000000000000001fff800000000000000208410420821041082084104208210410820841042082104108208410420,0x80000042008000000200840000000,0)]) (by decide +kernel) (by intro s hs;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs;rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl;exacts [q34,q33,q32,q30,q31,q29,q28,q27,q17,q24,q1,q4,q14,q12,q15,q22,q13,q26,q23,q16,q8,q18,q19,q20]) (by decide +kernel) (by decide +kernel)
def d36 : Nat := 58888249398
def t36 : Nat := 570638340
def a36 : List Nat := [221184,905969664,57982058496,2181046274,4362092548,17448370192,34896740384]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q36 : yh d36 t36 6 1 (C d36 (a36.toFinset : Set Nat)) → False :=
 rT d36 t36 6 137 0xfdfbf7efdfbf7efdfbff7feffdffbff7fe 0x40080100200400800 0x10204081020408102000000000000000000 a36 (kw 0 [(0x3870e1c3870e1c387000000ffdffbff000,0x3f0000000801002004008010),(0xc183060c183060c183ff7fe00000000000,0xfdf80000000300600c018030060),(0,0xfdfbf7e00000000003c0780f01e03c0780),(0x408102040810204080007fe00000000000,0x7e0003f0001f84909212424849092),(0xc183060c183060c1800000000003ff7fe,0x3f0001f800000009012024048090120),(0x10204081020408102000000001ff800000,0x1f8000fc00000fc012224448891122244),(0xa142850a142850a143ff000ffc00000000,0xfc00000000007e00020440881102204408)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d37 : Nat := 906194358
def t37 : Nat := 570638468
def a37 : List Nat := [3456,221184,905969664,33562754,67125508,268502032,537004064]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q37 : yh d37 t37 7 1 (C d37 (a37.toFinset : Set Nat)) → False :=
 rT d37 t37 7 143 0x3fbfbfbfbfbfbfbfbfbfeffbfeffbfeffbfe 0x401004010040100400 0x404040404040404040000000000000000000 a37 (kw 0 [(0x101010101010101010000000000000ff800,0x3fbfbf8000000701c0701c0701c070),(0xe0e0e0e0e0e0e0e0e000003feffbfe00000,0x3f800000000000080200802008020080),(0x3030303030303030303feff8000000000000,0x3fbf80000000000000300c0300c0300c0300),(0x111111111111111111000ff80000000ff800,0x3f80000000003f882208822088220882),(0x2828282828282828280000000003fe003fe,0x3f8000003f800000110441104411044110),(0x4040404040404040400000000ff80000000,0x3f8000003f80003f80224892248922489224),(0x2828282828282828283fe003fe0000000000,0x3f80003f8000048120481204812048)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d38 : Nat := 57797726261
def t38 : Nat := 1627607044
def a38 : List Nat := [217088,889192448,56908316672,1090523137,4362092548,17448370192,34896740384]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q38 : yh d38 t38 6 1 (C d38 (a38.toFinset : Set Nat)) → False :=
 rT d38 t38 6 145 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe 0x1008040201008040200 0x1008040201008040200000000000000000000 a38 (kw 0 [(0x1e0f0783c1e0f0783c0000001feff7fbfc00,0),(0x6030180c06030180c0007fbfc00000000000,0x1feff0000000180c06030180c06030),(0x804020100804020100ff0000000000000000,0xff7fbfc00000000000e070381c0e070381c0),(0xa25128944a25128944ff003fc0000003fc00,0x1fe010080402010080402),(0x5028140a05028140a000000000007f801fe,0x3fc00ff000000028140a05028140a050),(0x80402010080402010000000000ff0000000,0x7f801fe00003fc005229148a45229148a4),(0x5028140a05028140a0007f801fe000000000,0xff0000000007f80000844221108844221108)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d39 : Nat := 55616679987
def t39 : Nat := 1661145088
def a39 : List Nat := [208896,855638016,54760833024,1090523137,2181046274,17448370192,34896740384]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q39 : yh d39 t39 6 1 (C d39 (a39.toFinset : Set Nat)) → False :=
 rT d39 t39 6 143 0x3fbfbfbfbfbfbfbfbfbfeffbfeffbfeffbfe 0x401004010040100400 0x404040404040404040000000000000000000 a39 (kw 0 [(0x3838383838383838380000000003feffbfe,0x3f80000000020080200802008020),(0x1c1c1c1c1c1c1c1c1c000ffbfeff80000000,0x3f8000000000040100401004010040),(0x2020202020202020203fe000000000000000,0x3fbfbf800000000000380e0380e0380e0380),(0x24a4a4a4a4a4a4a4a4bfe00000ff800003fe,0x3f802008020080200802),(0x80808080808080808000003fe0000000000,0x3f803f80003f800a4290a4290a4290a4),(0x101010101010101010000000000000ff800,0x3f803f80003f8000148521485214852148),(0x121212121212121212000ff800003fe00000,0x3f800000003f800000210842108421084210)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d40 : Nat := 47983020844
def t40 : Nat := 9261203468
def a40 : List Nat := [2816,180224,738197504,47244640256,4362092804,8724185608,34896742432]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q40 : yh d40 t40 6 1 (C d40 (a40.toFinset : Set Nat)) → False :=
 rT d40 t40 6 128 0x7fbfdfeff7fbfdfefefefefefefefefe 0x10101010101010100 0x80402010080402000000000000000000 a40 (kw 0 [(0,0xff7fbfc001c1c1c1c1c1c1c1c),(0xe070381c0e07038000000fefefe0000,0),(0x30180c06030180c000fefe0000000000,0x1fe0000000002020202020202020),(0x4020100804020100fe00000000000000,0x7fbfc00000000000c0c0c0c0c0c0c0c0),(0x28140a05028140a0000000000fe00fe,0x3fdfe00003fc006464646464646464),(0x552a954aa552a954fe00fe00fe00fe00,0x7f800000808080808080808),(0x28140a05028140a000fe00fe00000000,0x7f80000ff00001fe9292929292929292)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d41 : Nat := 46892321515
def t41 : Nat := 10385096840
def a41 : List Nat := [2752,721420288,46170898432,1090519105,2181038210,8724152840,34896611360]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q41 : yh d41 t41 6 1 (C d41 (a41.toFinset : Set Nat)) → False :=
 rT d41 t41 6 145 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe 0x1008040201008040200 0x1008040201008040200000000000000000000 a41 (kw 0 [(0x2010080402010080400000000000003fc00,0x3fdfeff0000000381c0e070381c0e070),(0x3c1e0f0783c1e0f07800003fdfeff7f80000,0),(0xc06030180c06030180ff7f80000000000000,0xff7f80000000000000c06030180c06030180),(0x442211088442211088007f80000007f80000,0xff00001fe090482412090482412),(0xa05028140a0502814000000000ff003fc00,0x7f8000000003fc00422110884422110884),(0x9148a45229148a4522ff00001fe0000001fe,0x1fe000000000100804020100804020),(0x20100804020100804000003fc00000000000,0xff003fc00007f80000a45229148a45229148)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d42 : Nat := 42530402343
def t42 : Nat := 1661095940
def a42 : List Nat := [159744,654311424,41875931136,1090523137,2181046274,4362092548,34896740384]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q42 : yh d42 t42 7 1 (C d42 (a42.toFinset : Set Nat)) → False :=
 rT d42 t42 7 145 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe 0x1008040201008040200 0x1008040201008040200000000000000000000 a42 (kw 0 [(0xe070381c0e070381c000000000ff7fbfc00,0xff0000000080402010080402010),(0x70381c0e070381c0e0007fbfdfe000000000,0x1fe000000000100804020100804020),(0x804020100804020100ff0000000000000000,0xff7fbfc00000000000e070381c0e070381c0),(0x924924924924924924ff00001fe00003fc00,0x1fe010080402010080402),(0x20100804020100804000003fc00000000000,0x3fc00ff003fc002a150a8542a150a854),(0x5028140a05028140a000000000007f801fe,0x7f801fe0000000005028140a05028140a0),(0x482412090482412090007f80000ff0000000,0xff0000000007f80000844221108844221108)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d43 : Nat := 42530245095
def t43 : Nat := 1660944516
def a43 : List Nat := [2496,654311424,41875931136,1090519105,2181038210,4362076420,34896611360]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q43 : yh d43 t43 7 1 (C d43 (a43.toFinset : Set Nat)) → False :=
 rT d43 t43 7 137 0xfdfbf7efdfbf7efdfbff7feffdffbff7fe 0x40080100200400800 0x10204081020408102000000000000000000 a43 (kw 0 [(0x8102040810204081000000000003ff000,0xfdfbf000000380700e01c038070),(0x70e1c3870e1c3870e0007feffdff800000,0x7e000000000004008010020040080),(0x810204081020408103ff00000000000000,0xfdfbf000000000000380700e01c0380700),(0x912244891224489123ff000001ff800000,0x3f0001f80901202404809012),(0x2850a142850a14285000000ffc003ff000,0x3f000000000fc008210420841082104),(0x4081020408102040800000000000007fe,0x1f807e01f80000001502a0540a81502a0),(0x408102040810204080007fe00000000000,0xfc00000fc0007e00022444889112224448)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d44 : Nat := 41876093415
def t44 : Nat := 1073893508
def a44 : List Nat := [2496,159744,41875931136,1073745985,2147491970,4294983940,34359871520]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q44 : yh d44 t44 7 1 (C d44 (a44.toFinset : Set Nat)) → False :=
 rT d44 t44 7 137 0xfdfbf7efdfbf7efdfbff7feffdffbff7fe 0x40080100200400800 0x10204081020408102000000000000000000 a44 (kw 0 [(0x8102040810204081000000000003ff000,0xfdfbf000000380700e01c038070),(0x70e1c3870e1c3870e0007feffdff800000,0x7e000000000004008010020040080),(0x810204081020408103ff00000000000000,0xfdfbf000000000000380700e01c0380700),(0x912244891224489123ff000001ff800000,0x3f0001f80901202404809012),(0x8102040810204081000000000003ff000,0x3f7e0000000fc00c2184308610c2184),(0x24489122448912244800000ffc000007fe,0x1f800001f800000011022044088110220),(0x408102040810204080007fe00000000000,0xfc00000fc0007e00022444889112224448)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d45 : Nat := 654473703
def t45 : Nat := 587354244
def a45 : List Nat := [2496,159744,654311424,16781377,33562754,67125508,537004064]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q45 : yh d45 t45 7 1 (C d45 (a45.toFinset : Set Nat)) → False :=
 rT d45 t45 7 145 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe 0x1008040201008040200 0x1008040201008040200000000000000000000 a45 (kw 0 [(0x2010080402010080400000000000003fc00,0x3fdfeff0000000381c0e070381c0e070),(0x1c0e070381c0e070380000001feff7f80000,0x7f80000000000000402010080402010080),(0xe070381c0e070381c0ff7fbfc00000000000,0xff0000000000000000804020100804020100),(0x24120904824120904800003fc00007f80000,0xff00001fe090482412090482412),(0x422110884422110884007f8000000003fc00,0x7f8000000003fc00422110884422110884),(0x90482412090482412000000000ff00001fe,0xff00001fe000000000904824120904824120),(0x904824120904824120ff00001fe000000000,0x3fc00007f80000241209048241209048)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d46 : Nat := 41439881638
def t46 : Nat := 570572932
def a46 : List Nat := [2432,155648,637534208,40802189312,2181046402,4362092804,34896742432]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q46 : yh d46 t46 7 1 (C d46 (a46.toFinset : Set Nat)) → False :=
 rT d46 t46 7 124 0x7efdfbf7efdfbf7effbfeffbfeffbfe 0x1004010040100400 0x8102040810204080000000000000000 a46 (kw 0 [(0x4081020408102040000000000ff800,0xfdf8000060180601806018),(0x183060c183060c1800000ffbfe00000,0x7e0000000080200802008020),(0x60c183060c183060ffbfe0000000000,0x3f000000000100401004010040),(0,0x7efdf80000000000e0380e0380e0380),(0x2448912244891224003fe00000ff800,0x1f807e000007e288a2288a2288a2),(0xa142850a142850a00000003fe003fe,0xfc03f0001f8000521485214852148),(0x50a142850a142850ff800ff80000000,0x7e0000000fc03f00852148521485214)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d47 : Nat := 40349358437
def t47 : Nat := 1627541508
def a47 : List Nat := [2368,151552,620756992,39728447488,1090523201,4362092804,34896742432]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q47 : yh d47 t47 6 1 (C d47 (a47.toFinset : Set Nat)) → False :=
 rT d47 t47 6 128 0x7f7f7f7f7f7f7f7f7fbfdfeff7fbfdfe 0x8040201008040200 0x80808080808080800000000000000000 a47 (kw 0 [(0,0x7f7f7f00000e070381c0e07038),(0xe0e0e0e0e0e0e0e0000000ff7fbfc00,0),(0x3030303030303030003fdfe000000000,0x7f00000000001008040201008040),(0x40404040404040407f80000000000000,0x7f7f0000000000006030180c06030180),(0x52525252525252527f801fe00003fc00,0x7f007f028140a05028140a),(0x5050505050505050000000007f801fe,0x7f7f007f000000341a0d068341a0d0),(0x2828282828282828003fc00ff0000000,0x7f00007f00007f004924924924924924)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d48 : Nat := 38168312035
def t48 : Nat := 1661079680
def a48 : List Nat := [2240,143360,587202560,37580963840,1090523201,2181046402,34896742432]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q48 : yh d48 t48 6 1 (C d48 (a48.toFinset : Set Nat)) → False :=
 rT d48 t48 6 128 0x7f7f7f7f7f7f7f7f7fbfdfeff7fbfdfe 0x8040201008040200 0x80808080808080800000000000000000 a48 (kw 0 [(0x10101010101010100000000000001fe,0x7f7f0000000c06030180c06030),(0x6060606060606060000000007fbfc00,0x7f00000000001008040201008040),(0x3838383838383838003fdfeff0000000,0),(0x40404040404040407f80000000000000,0x7f7f0000000000006030180c06030180),(0x4a4a4a4a4a4a4a4a7f80000ff003fc00,0x7f00007f0482412090482412),(0x111111111111111100001fe0000001fe,0x7f7f0000007f0031188c46231188c4),(0x2424242424242424003fc00007f80000,0x7f00007f007f00004a25128944a25128)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d49 : Nat := 25082032151
def t49 : Nat := 1124159492
def a49 : List Nat := [94208,385875968,24696061952,1090523137,2181046274,4362092548,17448370192]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q49 : yh d49 t49 6 1 (C d49 (a49.toFinset : Set Nat)) → False :=
 rT d49 t49 6 143 0x3fbfbfbfbfbfbfbfbfbfeffbfeffbfeffbfe 0x401004010040100400 0x404040404040404040000000000000000000 a49 (kw 0 [(0x7070707070707070700000000ffbfeff800,0x3f800000010040100401004010),(0x181818181818181818000ffbfe0000000000,0x3fbf80000000060180601806018060),(0x2020202020202020203fe000000000000000,0x3fbfbf800000000000380e0380e0380e0380),(0x2929292929292929293fe003fe00000ff800,0x3f802008020080200802),(0x101010101010101010000ff8000000000000,0x3f80003f803f80094250942509425094),(0x2828282828282828280000000003fe003fe,0x3f80003f80000000120481204812048120),(0x4040404040404040400000000ff80000000,0x3f80003f80003f8000248922489224892248)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d50 : Nat := 25081939415
def t50 : Nat := 1124073604
def a50 : List Nat := [1472,385875968,24696061952,1090519105,2181038210,4362076420,17448305680]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q50 : yh d50 t50 6 1 (C d50 (a50.toFinset : Set Nat)) → False :=
 rT d50 t50 6 127 0x3efbefbefbefbefbeffeffeffeffeffe 0x1001001001001000 0x41041041041041040000000000000000 a50 (kw 0 [(0x4104104104104104000000000ffe000,0xfbef80000070070070070070),(0x18618618618618618000ffeffe000000,0xfbe000000000180180180180180),(0x20820820820820820ffe000000000000,0x3efbe000000000000e00e00e00e00e00),(0x28a28a28a28a28a28ffe000ffe000000,0xf8003e012012012012012),(0x14514514514514514000ffe000ffe000,0x3e000000000f80204204204204204),(0x2082082082082082000000000000ffe,0xf8003e03e0000004a04a04a04a04a0),(0,0x3e000f80f8003e000948948948948948)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d51 : Nat := 24696157655
def t51 : Nat := 1073827972
def a51 : List Nat := [1472,94208,24696061952,1073745985,2147491970,4294983940,17179935760]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q51 : yh d51 t51 7 1 (C d51 (a51.toFinset : Set Nat)) → False :=
 rT d51 t51 7 137 0xfdfbf7efdfbf7efdfbff7feffdffbff7fe 0x40080100200400800 0x10204081020408102000000000000000000 a51 (kw 0 [(0x8102040810204081000000000003ff000,0xfdfbf000000380700e01c038070),(0x70e1c3870e1c3870e0007feffdff800000,0x7e000000000004008010020040080),(0x810204081020408103ff00000000000000,0xfdfbf000000000000380700e01c0380700),(0x912244891224489123ff000001ff800000,0x3f0001f80901202404809012),(0x8102040810204081000000000003ff000,0x3f7e0000000fc00c2184308610c2184),(0x24489122448912244800000ffc000007fe,0x1f800001f800000011022044088110220),(0x408102040810204080007fe00000000000,0xfc00000fc0007e00022444889112224448)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d52 : Nat := 16357847055
def t52 : Nat := 9848279052
def a52 : List Nat := [61440,251658240,16106127360,1090523137,2181046274,4362092548,8724185096]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q52 : yh d52 t52 7 1 (C d52 (a52.toFinset : Set Nat)) → False :=
 rT d52 t52 7 137 0xffdffbff7feffdffbf7efdfbf7efdfbf7e 0x408102040810204080 0x10020040080100200000000000000000000 a52 (kw 0 [(0x700e01c0380700e0000000007efdf8000,0x7fe00000040810204081020408),(0x380700e01c0380700000fdfbf000000000,0x3ff00000000081020408102040810),(0xc0180300600c01803f7e00000000000000,0xffdff800000000003060c183060c183060),(0x4909212424849092007e0003f0001f8000,0x1ff810204081020408102),(0x1002004008010020000001f80000000000,0x1ff8007feffc00162c58b162c58b162c),(0x24048090120240480000000000fc0007e,0xffc003ff000000002850a142850a142850),(0xa4949292524a49493f00fc0007e0003f00,0)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d53 : Nat := 16357786575
def t53 : Nat := 9848225932
def a53 : List Nat := [960,251658240,16106127360,1090519105,2181038210,4362076420,8724152840]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q53 : yh d53 t53 7 1 (C d53 (a53.toFinset : Set Nat)) → False :=
 rT d53 t53 7 145 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe 0x1008040201008040200 0x1008040201008040200000000000000000000 a53 (kw 0 [(0x40201008040201008000000000007f80000,0x1feff7f800001c0e070381c0e07038),(0x381c0e070381c0e07000003fdfeff0000000,0x3fc00000000000201008040201008040),(0xc06030180c06030180ff7f80000000000000,0xff7f80000000000000c06030180c06030180),(0x482412090482412090007f80000ff0000000,0x7f801fe05028140a05028140a),(0x140a05028140a050280000001fe007f80000,0x7f8000000003fc00422110884422110884),(0x100804020100804020000000000000001fe,0xff003fc00ff0000000a8542a150a8542a150),(0xa25128944a25128944ff003fc0000003fc00,0x1fe000000000100804020100804020)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d54 : Nat := 16106189775
def t54 : Nat := 9663729804
def a54 : List Nat := [960,61440,16106127360,1073745985,2147491970,4294983940,8589967880]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q54 : yh d54 t54 7 1 (C d54 (a54.toFinset : Set Nat)) → False :=
 rT d54 t54 7 145 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe 0x1008040201008040200 0x1008040201008040200000000000000000000 a54 (kw 0 [(0x40201008040201008000000000007f80000,0x1feff7f800001c0e070381c0e07038),(0x381c0e070381c0e07000003fdfeff0000000,0x3fc00000000000201008040201008040),(0xc06030180c06030180ff7f80000000000000,0xff7f80000000000000c06030180c06030180),(0x482412090482412090007f80000ff0000000,0x7f801fe05028140a05028140a),(0x40201008040201008000000000007f80000,0x7fbfc0000003fc006231188c46231188c4),(0x1108844221108844220000001fe0000001fe,0xff0000000ff0000000884422110884422110),(0xa25128944a25128944ff003fc0000003fc00,0x1fe000000000100804020100804020)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d55 : Nat := 251720655
def t55 : Nat := 184602764
def a55 : List Nat := [960,61440,251658240,16781377,33562754,67125508,134251016]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q55 : yh d55 t55 7 1 (C d55 (a55.toFinset : Set Nat)) → False :=
 rT d55 t55 7 143 0x3feffbfeffbfeffbfefefefefefefefefefe 0x1010101010101010100 0x401004010040100400000000000000000000 a55 (kw 0 [(0x8020080200802008000000000000fe0000,0x3feffbfe00000383838383838383838),(0x701c0701c0701c070000000fefefe000000,0xff8000000000000404040404040404040),(0x380e0380e0380e0380fefefe000000000000,0x3fe000000000000000808080808080808080),(0x902409024090240900000fe0000fe000000,0x3fe003fe0a0a0a0a0a0a0a0a0a),(0x10842108421084210800fe00000000fe0000,0xff80000000ff800444444444444444444),(0x2208822088220882200000000fe000000fe,0x3fe00000ff80000000909090909090909090),(0x244912449124491244fe0000fe000000fe00,0x3fe0000000000202020202020202020)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d56 : Nat := 11995755211
def t56 : Nat := 9848262792
def a56 : List Nat := [704,45056,184549376,11811160064,1090523201,2181046402,8724185608]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q56 : yh d56 t56 6 1 (C d56 (a56.toFinset : Set Nat)) → False :=
 rT d56 t56 6 124 0x7fdff7fdff7fdff7efdfbf7efdfbf7e 0x8102040810204080 0x8020080200802000000000000000000 a56 (kw 0 [(0x80200802008020000000000003f00,0x7fdff00000183060c183060c18),(0x300c0300c0300c000000000fdf8000,0x1ff00000000002040810204081020),(0x1c0701c0701c0700001fbf7e0000000,0),(0x6018060180601807efc000000000000,0x7fc0000000000004081020408102040),(0x25094250942509400fc0007e01f8000,0x1ff001ff0a142850a142850a),(0x88220882208822000003f000003f00,0x7fdff000007fc0064c993264c993264),(0x5254952549525497e01f8000fc0007e,0x7fc00000001020408102040810)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d57 : Nat := 7633662407
def t57 : Nat := 1124094084
def a57 : List Nat := [448,28672,117440512,7516192768,1090523201,2181046402,4362092804]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q57 : yh d57 t57 7 1 (C d57 (a57.toFinset : Set Nat)) → False :=
 rT d57 t57 7 128 0x7f7f7f7f7f7f7f7f7fbfdfeff7fbfdfe 0x8040201008040200 0x80808080808080800000000000000000 a57 (kw 0 [(0x202020202020202000000000003fc00,0x7f7f000006030180c0603018),(0xc0c0c0c0c0c0c0c0000000ff7f80000,0x7f000000000804020100804020),(0x3030303030303030003fdfe000000000,0x7f00000000001008040201008040),(0x40404040404040407f80000000000000,0x7f7f0000000000006030180c06030180),(0x54545454545454547f801fe007f80000,0x7f007f028140a05028140a),(0x2222222222222222003fc0000003fc00,0x7f007f00007f0029148a45229148a4),(0x9090909090909090000000ff00001fe,0x7f007f007f000000542a150a8542a150)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d58 : Nat := 59978550775
def t58 : Nat := 1660944516
def a58 : List Nat := [3520,922746880,59055800320,1090519105,2181038210,4362076420,17448305680,34896611360]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q58 : yh d58 t58 8 1 (C d58 (a58.toFinset : Set Nat)) → False :=
 mI d58 t58 8 189 0xfdfbf7efdfbf7efdfbf7efdfbfff7ffefffdfffbfff7ffe 0x40008001000200040008000 0x102040810204081020408102000000000000000000000000 528 560 a58 [(d43,t43,8,a43),(d50,t50,7,a50)] (kx 0 [(0x810204081020408102040810000000000000003fff0000,0x3f7efdf800000000f001e003c007800f001e0,0,0),(0x70e1c3870e1c3870e1c3870e00007ffefffdfff80000000,0xfdf80000000000000030006000c0018003000600,0,0),(0x8102040810204081020408103fff0000000000000000000,0xfdfbf7e000000000000000003c007800f001e003c007800,0,0),(0x9122448912244891224489123fff00000001fff80000000,0x1f800001f80110022004400880110022,0,0),(0x2850a142850a142850a1428500000000fffc0003fff0000,0x7e00000000000000fc004020804100820104020804,0,0),(0x4081020408102040810204080000000000000000007ffe,0x3f0001f8000fc0000000009201240248049009201240,0,0),(0,0x1f8000fc0007e000007e00012442488491092212442488,1,0),(0x40810204081020408102040800007ffe000000000000000,0xfc000000003f000003f0000020884110822104420884110,32,0)]) (by decide +kernel) (by intro s hs;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs;rcases hs with rfl|rfl;exacts [q43,q50]) (by decide +kernel) (by decide +kernel)
def d59 : Nat := 42530404839
def t59 : Nat := 1661096068
def a59 : List Nat := [2496,159744,654311424,41875931136,1090523201,2181046402,4362092804,34896742432]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q59 : yh d59 t59 9 1 (C d59 (a59.toFinset : Set Nat)) → False :=
 mI d59 t59 9 219 0x3feffbfeffbfeffbfeffbfeffbfeffeffeffeffeffeffeffeffeffe 0x1001001001001001001001001000 0x4010040100401004010040100400000000000000000000000000000 567489872400 638391469617 a59 [(d57,t57,8,a57),(d46,t46,8,a46),(d42,t42,8,a42),(d43,t43,8,a43),(d44,t44,8,a44),(d45,t45,8,a45),(d47,t47,7,a47),(d48,t48,7,a48)] (kx 0 [(0x40100401004010040100401004000000000000000000000ffe000,0xffbfeff80000000070070070070070070070070070,1024,0),(0x380e0380e0380e0380e0380e038000000000000ffeffeffe000000,0x3fe000000000000000080080080080080080080080080,32768,0),(0x1c0701c0701c0701c0701c0701c0000ffeffeffe000000000000000,0xff800000000000000000100100100100100100100100100,1048576,0),(0x2008020080200802008020080200ffe000000000000000000000000,0x3feffbfe00000000000000000000e00e00e00e00e00e00e00e00e00,33554432,0),(0x2489224892248922489224892248ffe000000ffe000000ffe000000,0xff800003fe012012012012012012012012012,32,0),(0x842108421084210842108421084000000ffe000000000000ffe000,0x3fe003fe0000000000ff800284284284284284284284284284,1073741824,0),(0x120481204812048120481204812000000000000000ffe000000ffe,0xff800ff800003fe0000000000520520520520520520520520520,34359738368,0),(0x1204812048120481204812048120000ffe000000ffe000000000000,0x3fe0000000000ff800003fe00000848848848848848848848848848,1,0)]) (by decide +kernel) (by intro s hs;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs;rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl;exacts [q57,q46,q42,q43,q44,q45,q47,q48]) (by decide +kernel) (by decide +kernel)
def d60 : Nat := 59978776055
def t60 : Nat := 1661161604
def a60 : List Nat := [3520,225280,922746880,59055800320,1090523201,2181046402,4362092804,17448371216,34896742432]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q60 : yh d60 t60 10 1 (C d60 (a60.toFinset : Set Nat)) → False :=
 mI d60 t60 10 326 0x1ffbff7feffdffbff7feffdffbff7feffdffbff7fefffefffefffefffefffefffefffefffefffefffe 0x10001000100010001000100010001000100010000 0x2004008010020040080100200400801002004008000000000000000000000000000000000000000000 0x1084210842108421084210 0x139ce739ce5294a5294a30 a60 [(d59,t59,10,a59),(d58,t58,9,a58),(d57,t57,8,a57),(d46,t46,8,a46),(d42,t42,8,a42),(d43,t43,8,a43),(d37,t37,8,a37),(d44,t44,8,a44),(d51,t51,8,a51),(d45,t45,8,a45),(d47,t47,7,a47),(d36,t36,7,a36),(d38,t38,7,a38),(d48,t48,7,a48),(d49,t49,7,a49),(d50,t50,7,a50),(d39,t39,7,a39)] (kx 0 [(0x100200400801002004008010020040080100200400000000000000000000000000000000fffe0000,0xffdffbff7fe0000000000001e001e001e001e001e001e001e001e001e001e0,0x100401080000000100000,0),(0x1e03c0780f01e03c0780f01e03c0780f01e03c0780000000000000000fffefffefffefffe00000000,0x7fe00000000000000000000000200020002000200020002000200020002000200,0x8000000000002000020,0),(0xe01c0380700e01c0380700e01c0380700e01c03800000fffefffefffe000000000000000000000000,0x1ffbff00000000000000000000000000c000c000c000c000c000c000c000c000c000c00,1133871366144,0),(0x100200400801002004008010020040080100200400fffe000000000000000000000000000000000000,0x1ffbff7feffc000000000000000000000000000000f000f000f000f000f000f000f000f000f000f000,35185445830656,0),(0x122244488911222444889112224448891122244488fffe00000000fffe000000000000fffe00000000,0x7fe000000007fe0022002200220022002200220022002200220022,0x80000040008000,0),(0x4108210420841082104208410821042084108210400000000fffe00000000000000000000fffe0000,0xffc000007fe00000000000000003ff0001204120412041204120412041204120412041204,0x1004000000000000,0),(0x4809012024048090120240480901202404809012000000000000000000000000fffe00000000fffe,0x7fe000003ff000000003ff000000000000002440244024402440244024402440244024402440,0x100020000000000000000,0),(0x801002004008010020040080100200400801002000000000000000000000fffe0000000000000000,0x3ff000001ff800000001ff800000001ff8000004888488848884888488848884888488848884888,0x20004200802108401,0),(0x901202404809012024048090120240480901202400000fffe00000000fffe00000000000000000000,0x1ff80000000000000000ffc00000000ffc000000008110811081108110811081108110811081108110,0x8400000010000000400,0)]) (by decide +kernel) (by intro s hs;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs;rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl;exacts [q59,q58,q57,q46,q42,q43,q37,q44,q51,q45,q47,q36,q38,q48,q49,q50,q39]) (by decide +kernel) (by decide +kernel)
def d61 : Nat := 51254590447
def t61 : Nat := 10385281164
def a61 : List Nat := [3008,192512,788529152,50465865728,1090523201,2181046402,4362092804,8724185608,34896742432]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q61 : yh d61 t61 10 1 (C d61 (a61.toFinset : Set Nat)) → False :=
 mI d61 t61 10 338 0x1fff7ffdfff7ffdfff7ffdfff7ffdfff7ffdfff7ffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffe 0x2001000800400200100080040020010008004002000 0x2000800200080020008002000800200080020008000000000000000000000000000000000000000000000 0x84210842108421084210 0x9ce739ca5294a5294a50 a61 [(d59,t59,10,a59),(d57,t57,8,a57),(d46,t46,8,a46),(d53,t53,8,a53),(d42,t42,8,a42),(d43,t43,8,a43),(d55,t55,8,a55),(d52,t52,8,a52),(d54,t54,8,a54),(d44,t44,8,a44),(d45,t45,8,a45),(d40,t40,7,a40),(d47,t47,7,a47),(d56,t56,7,a56),(d41,t41,7,a41),(d48,t48,7,a48)] (kx 0 [(0x4001000400100040010004001000400100040010000000000000000000000000000000007ff8000000,0x7ffdfff7ffdfff000000000000f007803c01e00f007803c01e00f007803c01e00f0,34360786944,0),(0x7801e007801e007801e007801e007801e007801e000000000000000000007ffbffdffefff0000000000,0x1fff0000000000000000000000000100080040020010008004002001000800400200100,0x400000000002008000,0),(0x7801e007801e007801e007801e007801e007801e000000007ffbffdffefff00000000000000000000000,0x7ffc0000000000000000000000000000200100080040020010008004002001000800400200,36283883716608,0),(0x1800600180060018006001800600180060018006001ffefff000000000000000000000000000000000000,0x1fff7ffdfff00000000000000000000000000000001c00e007003801c00e007003801c00e007003801c00,0x4000040000000,0),(0x888222088822208882220888222088822208882220000fff0000000000fff0000000000fff0000000000,0x1fff00000007ffc012009004802401200900480240120090048024012,0x80000000000400,0),(0x1040410104041010404101040410104041010404100000000000001ffe00000000000000007ff8000000,0x1fff0001fff000000000000000001fff00005042821410a085042821410a085042821410a08504,0x1080000000000000,0),(0x1100440110044011004401100440110044011004400000000000000000000000001ffe0000000001ffe,0x7ffc0007ffc00000000007ffc00000000000000a205102881440a205102881440a205102881440a20,0x8420000000000000000,0),(0x1222488922248892224889222488922248892224889ffe0000003ffc0000000003ffc0000000003ffc000,0x1fff000000000000000000040020010008004002001000800400200100080040,0x8001004200002100421,0),(0x4401100440110044011004401100440110044011000000007ff80000000007ff80000000000000000000,0x1fff000000000000007ffc00000000007ffc0000001088844422211108884442221110888444222111088,0x20000010840008020,0)]) (by decide +kernel) (by intro s hs;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs;rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl;exacts [q59,q57,q46,q53,q42,q43,q55,q52,q54,q44,q45,q40,q47,q56,q41,q48]) (by decide +kernel) (by decide +kernel)
def d62 : Nat := 68702961663
def t62 : Nat := 10385346700
def a62 : List Nat := [4032,258048,1056964608,67645734912,1090523201,2181046402,4362092804,8724185608,17448371216,34896742432]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q62 : yh d62 t62 11 1 (C d62 (a62.toFinset : Set Nat)) → False :=
 mI d62 t62 11 479 0x3fff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffefffdfffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffe 0x400020001000080004000200010000800040002000100008000400020000 0x400080010002000400080010002000400080010002000400080010002000000000000000000000000000000000000000000000000000000000000000 0x842108421084210842108421084210 0xa5294a52949ce739ce739ce7394610 a62 [(d61,t61,11,a61),(d60,t60,11,a60),(d59,t59,10,a59),(d58,t58,9,a58),(d57,t57,8,a57),(d46,t46,8,a46),(d53,t53,8,a53),(d42,t42,8,a42),(d43,t43,8,a43),(d37,t37,8,a37),(d55,t55,8,a55),(d52,t52,8,a52),(d54,t54,8,a54),(d44,t44,8,a44),(d51,t51,8,a51),(d45,t45,8,a45),(d40,t40,7,a40),(d47,t47,7,a47),(d56,t56,7,a56),(d36,t36,7,a36),(d38,t38,7,a38),(d41,t41,7,a41),(d48,t48,7,a48),(d49,t49,7,a49)] (kx 0 [(0x400080010002000400080010002000400080010002000400080010002000000000000000000000000000000000000000000000007fff800000000,0x1fffbfff7ffefffdfff800000000000000007c003e001f000f8007c003e001f000f8007c003e001f000f8007c003e0,0x80010800000000080000800000000,0),(0xf801f003e007c00f801f003e007c00f801f003e007c00f801f003e007c00000000000000000000000000ffff7fffbfffdfffeffff0000000000000,0xfffc000000000000000000000000000000000008000400020001000080004000200010000800040002000100008000400,0x200000000000000010040008000,0),(0xf001e003c007800f001e003c007800f001e003c007800f001e003c00780000000000ffff7fffbfffdfffe0000000000000000000000000000000000,0x3fff7ffe00000000000000000000000000000000000000300018000c0006000300018000c0006000300018000c000600030001800,0x421000000000000000,0),(0x30006000c00180030006000c00180030006000c00180030006000c0018003fffdfffe000000000000000000000000000000000000000000000000000,0x3fff7ffefffdfff8000000000000000000000000000000000000000000003c001e000f00078003c001e000f00078003c001e000f00078003c001e000,0x8000004200000000000,0),(0x11082210442088411082210442088411082210442088411082210442088400001fffe0000000000001fffe00000000000000000ffff0000000000000,0x1fff800000000001fff800440022001100088004400220011000880044002200110008800440022,0x800100000000200002000000,0),(0x20404080810102020404080810102020404080810102020404080810102000000000000000003fffc00000000000000000000000007fff800000000,0x1fff80000000fffc00000000000000000000000000fffc000048082404120209010480824041202090104808240412020901048082404,0x10002100000000000000000000,0),(0x1100220044008801100220044008801100220044008801100220044008800000000000000000000000000000000000001fffe0000000000001fffe,0xfffc00000007ffe000000000000000fffc000000000000000000090804840242012100908048402420121009080484024201210090804840,0x4200040000000000000000000000,0),(0x2422484490892112422484490892112422484490892112422484490892113fffc000000007fff800000000000000003fffc0000000000003fffc0000,0x7ffe0000000000000000000000001000080004000200010000800040002000100008000400020001000080,0x84010802008420000210802108420,0),(0x40008001000200040008001000200040008001000200040008001000200000000000000000000000000000007fff80000000000000000000000000,0x7ffe00000003fff000000000003fff0000000000000007ffe0000000122109108488424421221091084884244212210910848842442122109108,0x4200042108021084010842100401,0),(0x88011002200440088011002200440088011002200440088011002200440000000000ffff0000000000000ffff000000000000000000000000000000,0x3fff00000000000000000000001fff8000000000000003fff00000000000204210210810840842042102108108408420421021081084084204210210,0x80000040000401084000040100000,0)]) (by decide +kernel) (by intro s hs;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs;rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl;exacts [q61,q60,q59,q58,q57,q46,q53,q42,q43,q37,q55,q52,q54,q44,q51,q45,q40,q47,q56,q36,q38,q41,q48,q49]) (by decide +kernel) (by decide +kernel)
def d63 : Nat := 50466058287
def t63 : Nat := 9663860748
def a63 : List Nat := [192512,50465865728,1073745921,2147491842,4294983684,8589967368,34359869472]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q63 : yh d63 t63 6 1 (C d63 (a63.toFinset : Set Nat)) → False :=
 rT d63 t63 6 128 0x7fbfdfeff7fbfdfefefefefefefefefe 0x10101010101010100 0x80402010080402000000000000000000 a63 (kw 0 [(0x1e0f0783c1e0f0780000fefefefe0000,0xff00000001010101010101010),(0x6030180c06030180fefe000000000000,0x7fbfdfe000000000e0e0e0e0e0e0e0e0),(0x221108844221108800fe000000fe0000,0x1fe0202020202020202),(0,0x1feff003fc003434343434343434),(0x48241209048241200000000fe0000fe,0x3fc000000000004040404040404040),(0x4924924924924924fe0000fe0000fe00,0),(0x10080402010080400000fe0000000000,0x7f80000007f800008888888888888888)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d64 : Nat := 195567
def t64 : Nat := 184460
def a64 : List Nat := [3008,192512,4161,8322,16644,33288,133152]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q64 : yh d64 t64 6 1 (C d64 (a64.toFinset : Set Nat)) → False :=
 rT d64 t64 6 128 0x7f7f7f7f7f7f7f7f7fbfdfeff7fbfdfe 0x8040201008040200 0x80808080808080800000000000000000 a64 (kw 0 [(0x4040404040404040000000007f80000,0x7f7f7f7f0000003c1e0f0783c1e0f0),(0x78787878787878787fbfdfeff0000000,0x7f000000000000004020100804020100),(0x8080808080808080000000ff0000000,0x7f00007f0482412090482412),(0x4040404040404040000000007f80000,0x7f00000000007f004120904824120904),(0x111111111111111100001fe0000001fe,0x7f000000000804020100804020),(0x2222222222222222003fc0000003fc00,0x7f00000000001008040201008040),(0x40404040404040407f80000000000000,0x7f0000007f00002211088442211088)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d65 : Nat := 49404185518
def t65 : Nat := 8593080460
def a65 : List Nat := [2944,49392123904,2148008066,4296016132,8592032264,34368129056]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q65 : yh d65 t65 6 1 (C d65 (a65.toFinset : Set Nat)) → False :=
 rT d65 t65 6 137 0xfdfbf7efdfbf7efdfbff7feffdffbff7fe 0x40080100200400800 0x10204081020408102000000000000000000 a65 (kw 0 [(0x10204081020408102000000001ff800000,0x1fbf7e00001c0380700e01c038),(0x810204081020408103ff00000000000000,0xfdfbf000000000000380700e01c0380700),(0x10204081020408102000000001ff800000,0x3f00fc0000001f8a1142284508a1142),(0x24489122448912244800000ffc000007fe,0x1f8000000007e00010420841082104208),(0xc993264c993264c993ff7fe000003ff000,0x3f0000000801002004008010),(0,0xfc0007e01f8000fc02524a4949292524a4)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d66 : Nat := 783813550
def t66 : Nat := 707788940
def a66 : List Nat := [2944,771751936,34078850,68157700,136315400,545261600]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q66 : yh d66 t66 7 1 (C d66 (a66.toFinset : Set Nat)) → False :=
 rT d66 t66 7 145 0xff7fbfdfeff7fbfdfeff7fbfdfeff7fbfdfe 0x1008040201008040200 0x1008040201008040200000000000000000000 a66 (kw 0 [(0x40201008040201008000000000007f80000,0x1feff7f800001c0e070381c0e07038),(0xe070381c0e070381c0ff7fbfc00000000000,0xff0000000000000000804020100804020100),(0x24120904824120904800003fc00007f80000,0x3fc000000001fe211088442211088442),(0x90482412090482412000000000ff00001fe,0xff0000000007f80000844221108844221108),(0x5229148a45229148a4007f801fe00003fc00,0xff0000000080402010080402010),(0x804020100804020100ff0000000000000000,0x7f801fe00003fc005229148a45229148a4)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d67 : Nat := 49085153325
def t67 : Nat := 10354688012
def a67 : List Nat := [754974720,48318382080,1090781185,4363124740,8726249480,34904997920]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q67 : yh d67 t67 7 1 (C d67 (a67.toFinset : Set Nat)) → False :=
 rT d67 t67 7 143 0x3feffbfeffbfeffbfefefefefefefefefefe 0x1010101010101010100 0x401004010040100400000000000000000000 a67 (kw 0 [(0xe0380e0380e0380e00000fefefe00000000,0x3fe0000000000202020202020202020),(0x300c0300c0300c0300fefe00000000000000,0x3feff8000000000000c0c0c0c0c0c0c0c0c0),(0x12048120481204812000fe0000fe00000000,0x3fe003fe0a0a0a0a0a0a0a0a0a),(0xa0280a0280a0280a000000000000fe00fe,0xffbfe0000000000606060606060606060),(0x254952549525495254fe0000fe00fe00fe00,0),(0x802008020080200800000fe000000000000,0x3fe00000ff800ff800949494949494949494)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d68 : Nat := 715827882
def t68 : Nat := 706904200
def a68 : List Nat := [2688,172032,704643072,34087042,136348168,545392672]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q68 : yh d68 t68 6 1 (C d68 (a68.toFinset : Set Nat)) → False :=
 rT d68 t68 6 128 0x7fbfdfeff7fbfdfefefefefefefefefe 0x10101010101010100 0x80402010080402000000000000000000 a68 (kw 0 [(0x100804020100804000000000000fe00,0xff7f800001818181818181818),(0x6030180c060301800000000fefe0000,0x1fe0000000002020202020202020),(0x70381c0e070381c0fefefe0000000000,0),(0x11088442211088440000fe000000fe00,0x3fdfe0000001fe6262626262626262),(0x2a954aa552a954aa00fe00fe00fe00fe,0x7f800000808080808080808),(0x4422110884422110fe000000fe000000,0x7f80000ff003fc009494949494949494)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d69 : Nat := 42540466215
def t69 : Nat := 1661992964
def a69 : List Nat := [654311424,41875931136,1090781185,2181562370,4363124740,34904997920]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q69 : yh d69 t69 6 1 (C d69 (a69.toFinset : Set Nat)) → False :=
 rT d69 t69 6 137 0xfdfbf7efdfbf7efdfbff7feffdffbff7fe 0x40080100200400800 0x10204081020408102000000000000000000 a69 (kw 0 [(0x70e1c3870e1c3870e0007feffdff800000,0x7e000000000004008010020040080),(0x810204081020408103ff00000000000000,0xfdfbf000000000000380700e01c0380700),(0x912244891224489123ff000001ff800000,0x3f0001f80901202404809012),(0x20408102040810204000000ffc00000000,0x3f0001f8000fc009212424849092124),(0xc183060c183060c1800000000003ff7fe,0x1f807e0000000000140280500a0140280),(0x408102040810204080007fe00000000000,0xfc00000fc0007e00022444889112224448)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d70 : Nat := 664537575
def t70 : Nat := 588251268
def a70 : List Nat := [2496,654311424,17039425,34078850,68157700,545261600]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q70 : yh d70 t70 6 1 (C d70 (a70.toFinset : Set Nat)) → False :=
 rT d70 t70 6 137 0xfdfbf7efdfbf7efdfbff7feffdffbff7fe 0x40080100200400800 0x10204081020408102000000000000000000 a70 (kw 0 [(0x8102040810204081000000000003ff000,0xfdfbf000000380700e01c038070),(0xe1c3870e1c3870e1c3ff7feffc00000000,0xfc00000000000000020040080100200400),(0x20408102040810204000000ffc00000000,0x7e0003f0001f84909212424849092),(0x489122448912244890007fe000003ff000,0x3f000000000fc008210420841082104),(0x142850a142850a142800000001ff8007fe,0xfc0000001f800000021042084108210420),(0x810204081020408103ff00000000000000,0x1f8000fc0007e00012424849092124248)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d71 : Nat := 41449840678
def t71 : Nat := 571621380
def a71 : List Nat := [155648,637534208,40802189312,2181570562,4363141124,34905128992]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q71 : yh d71 t71 6 1 (C d71 (a71.toFinset : Set Nat)) → False :=
 rT d71 t71 6 124 0x7efdfbf7efdfbf7effbfeffbfeffbfe 0x1004010040100400 0x8102040810204080000000000000000 a71 (kw 0 [(0xc183060c183060c00000003feff800,0x1f8000020080200802008),(0x60c183060c183060ffbfe0000000000,0x3f000000000100401004010040),(0,0x7efdf80000000000e0380e0380e0380),(0x2040810204081020003fe0000000000,0x1f8000fdf807e2689a2689a2689a),(0x162c58b162c58b1600000ff800ffbfe,0xfc03f000000000501405014050140),(0x4891224489122448ff800003fe00000,0x7e000007e0003f00892248922489224)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d72 : Nat := 41449687462
def t72 : Nat := 571474052
def a72 : List Nat := [2432,637534208,40802189312,2181562498,4363124996,34904999968]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q72 : yh d72 t72 6 1 (C d72 (a72.toFinset : Set Nat)) → False :=
 rT d72 t72 6 116 0x7df7df7df7df7df7feffdffbff7fe 0x80100200400800 0x82082082082082000000000000000 a72 (kw 0 [(0x82082082082082000000003ff000,0x7df0000180300600c018),(0x6186186186186187feffc00000000,0x1f00000000008010020040080),(0,0x7df7c0000000000700e01c0380700),(0x28a28a28a28a28a000ffc003ff000,0x7c001f00001f12224448891122),(0x145145145145145000001ff8007fe,0x1f01f00001f000288510a2144288),(0x4104104104104107fe00000000000,0x7c00007c07c07c04548a91522a454)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d73 : Nat := 40812308902
def t73 : Nat := 1196164
def a73 : List Nat := [2432,155648,40802189312,2148016258,4296032516,34368260128]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q73 : yh d73 t73 6 1 (C d73 (a73.toFinset : Set Nat)) → False :=
 rT d73 t73 6 116 0x7df7df7df7df7df7feffdffbff7fe 0x80100200400800 0x82082082082082000000000000000 a73 (kw 0 [(0x82082082082082000000003ff000,0x7df0000180300600c018),(0x30c30c30c30c30c000ffdff800000,0x1f00000002004008010020),(0,0x7df7c0000000000700e01c0380700),(0x82082082082082000000003ff000,0x7c07df00001f1622c4588b1162),(0x5555555555555557fe001ff8007fe,0x1f00000001f00020841082104208),(0x208208208208208000ffc00000000,0x7c001f0007c07c04949292524a494)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d74 : Nat := 40358906213
def t74 : Nat := 1628438532
def a74 : List Nat := [2368,620756992,39728447488,1090781249,4363124996,34904999968]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q74 : yh d74 t74 6 1 (C d74 (a74.toFinset : Set Nat)) → False :=
 rT d74 t74 6 116 0x7df7df7df7df7df7feffdffbff7fe 0x80100200400800 0x82082082082082000000000000000 a74 (kw 0 [(0,0x1f7df0000380700e01c038),(0x30c30c30c30c30c000ffdff800000,0x7c000000000010020040080100),(0x4104104104104107fe00000000000,0x7df000000000000600c0180300600),(0x5145145145145147fe001ff800000,0x7c001f01f04a0941282504a),(0xc30c30c30c30c3000000003ff7fe,0x1f7c00007c0000310620c4188310),(0x208208208208208000ffc00000000,0x7c001f01f0007c04a4949292524a4)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d75 : Nat := 16110060495
def t75 : Nat := 9666822284
def a75 : List Nat := [960,16106127360,1074004033,2148008066,4296016132,8592032264]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q75 : yh d75 t75 6 1 (C d75 (a75.toFinset : Set Nat)) → False :=
 rT d75 t75 6 143 0x3fbfbfbfbfbfbfbfbfbfeffbfeffbfeffbfe 0x401004010040100400 0x404040404040404040000000000000000000 a75 (kw 0 [(0x2020202020202020200000000003fe00000,0x3fbfbf80000380e0380e0380e038),(0x3030303030303030303feff8000000000000,0x3fbf80000000000000300c0300c0300c0300),(0x101010101010101010000ff8000000000000,0x3f80003f803f84a1284a1284a1284a),(0x2020202020202020200000000003fe00000,0x3fbf800000003f80184611846118461184),(0x4848484848484848480000000ff800003fe,0x3f800000003f800000210842108421084210),(0x2929292929292929293fe003fe00000ff800,0x3f80000000020080200802008020)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d76 : Nat := 11998638784
def t76 : Nat := 9850359936
def a76 : List Nat := [704,45056,184549376,11811160064,1090785344,2181570688,8726282752]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q76 : yh d76 t76 6 1 (C d76 (a76.toFinset : Set Nat)) → False :=
 rT d76 t76 6 124 0x7fdff7fdff7fdff7efdfbf7efdfbf7e 0x8102040810204080 0x8020080200802000000000000000000 a76 (kw 0 [(0x4010040100401000000000000007e,0x7fdff060c183060c18306),(0x1806018060180600000000001fbf00,0x1ff000000810204081020408),(0x1c0701c0701c0700001fbf7e0000000,0),(0x6018060180601807efc000000000000,0x7fc0000000000004081020408102040),(0x24892248922489200fc0007e0003f00,0x7fc00001ff1224489122448912),(0x84210842108421000003f00000007e,0x7fdff001ff0000068d1a3468d1a3468),(0x5314c5314c5314c7e01f8000fdf8000,0x7fc000408102040810204)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d77 : Nat := 11998593739
def t77 : Nat := 9850323080
def a77 : List Nat := [704,184549376,11811160064,1090781249,2181562498,8726249992]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q77 : yh d77 t77 6 1 (C d77 (a77.toFinset : Set Nat)) → False :=
 rT d77 t77 6 128 0x7fbfdfeff7fbfdfefefefefefefefefe 0x10101010101010100 0x80402010080402000000000000000000 a77 (kw 0 [(0x100804020100804000000000000fe00,0xff7f800001818181818181818),(0x1c0e070381c0e0700000fefefe000000,0),(0x6030180c06030180fefe000000000000,0x7f800000000000008080808080808080),(0x241209048241209000fe0000fe000000,0x1fe007f801fe2a2a2a2a2a2a2a2a),(0x904824120904824000000fe0000fe00,0x7fbfc0000003fc00c4c4c4c4c4c4c4c4),(0x52a954aa552a954afe00fe0000fe00fe,0xff00000001010101010101010)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d78 : Nat := 11814089419
def t78 : Nat := 9665810568
def a78 : List Nat := [704,45056,11811160064,1074008129,2148016258,8592065032]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q78 : yh d78 t78 6 1 (C d78 (a78.toFinset : Set Nat)) → False :=
 rT d78 t78 6 128 0x7f7f7f7f7f7f7f7f7fbfdfeff7fbfdfe 0x8040201008040200 0x80808080808080800000000000000000 a78 (kw 0 [(0x202020202020202000000000003fc00,0x7f7f000006030180c0603018),(0xc0c0c0c0c0c0c0c0000000ff7f80000,0x7f000000000804020100804020),(0x60606060606060607fbfc00000000000,0x7f000000000000004020100804020100),(0x2424242424242424003fc00007f80000,0x7f00007f007f128944a25128944a),(0x202020202020202000000000003fc00,0x7f7f007f00007f0069349a4d269349a4),(0x59595959595959597f801feff00001fe,0x7f0000000402010080402010)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d79 : Nat := 187478731
def t79 : Nat := 186683528
def a79 : List Nat := [704,45056,184549376,17043521,34087042,136348168]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q79 : yh d79 t79 6 1 (C d79 (a79.toFinset : Set Nat)) → False :=
 rT d79 t79 6 128 0x7fbfdfeff7fbfdfefefefefefefefefe 0x10101010101010100 0x80402010080402000000000000000000 a79 (kw 0 [(0x100804020100804000000000000fe00,0xff7f800001818181818181818),(0x6030180c060301800000000fefe0000,0x1fe0000000002020202020202020),(0x70381c0e070381c0fefefe0000000000,0),(0x12090482412090480000fe0000fe0000,0x3fc00007f801fe4a4a4a4a4a4a4a4a),(0x211088442211088400fe00000000fe00,0x7f801fe00003fc00a4a4a4a4a4a4a4a4),(0x4ca6532994ca6532fe0000fefe0000fe,0xff00000001010101010101010)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d80 : Nat := 7635496967
def t80 : Nat := 1125142532
def a80 : List Nat := [28672,117440512,7516192768,1090785281,2181570562,4363141124]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q80 : yh d80 t80 7 1 (C d80 (a80.toFinset : Set Nat)) → False :=
 rT d80 t80 7 128 0x7f7f7f7f7f7f7f7f7fbfdfeff7fbfdfe 0x8040201008040200 0x80808080808080800000000000000000 a80 (kw 0 [(0x6060606060606060000000007fbfc00,0x7f00000201008040201008),(0x3030303030303030003fdfe000000000,0x7f00000000001008040201008040),(0x40404040404040407f80000000000000,0x7f7f0000000000006030180c06030180),(0x52525252525252527f801fe00003fc00,0x7f00007f0482412090482412),(0x2020202020202020003fc00000000000,0x7f007f007f7f002b158ac562b158ac),(0xd0d0d0d0d0d0d0d0000000ff7f801fe,0x7f007f00000000005028140a05028140)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d81 : Nat := 7518056903
def t81 : Nat := 1074811012
def a81 : List Nat := [448,28672,7516192768,1074008129,2148016258,4296032516]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q81 : yh d81 t81 6 1 (C d81 (a81.toFinset : Set Nat)) → False :=
 rT d81 t81 6 124 0x7efdfbf7efdfbf7effbfeffbfeffbfe 0x1004010040100400 0x8102040810204080000000000000000 a81 (kw 0 [(0x4081020408102040000000000ff800,0xfdf8000060180601806018),(0x183060c183060c1800000ffbfe00000,0x7e0000000080200802008020),(0x4081020408102040ff8000000000000,0x7efc000000000000c0300c0300c0300),(0x4891224489122448ff800003fe00000,0x3f0001f807e1284a1284a1284a),(0x4081020408102040000000000ff800,0xfdf807e0003f00691a4691a4691a4),(0x3264c993264c9932003feff800003fe,0x7e0000000fc00000842108421084210)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d82 : Nat := 42540468711
def t82 : Nat := 1661993092
def a82 : List Nat := [2496,654311424,41875931136,1090781249,2181562498,4363124996,34904999968]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q82 : yh d82 t82 8 1 (C d82 (a82.toFinset : Set Nat)) → False :=
 mI d82 t82 8 203 0x3fbfbfbfbfbfbfbfbfbfbfbfbfbffefffbffefffbffefffbffe 0x4001000400100040010004000 0x404040404040404040404040400000000000000000000000000 541200 575025 a82 [(d72,t72,7,a72),(d74,t74,7,a74),(d69,t69,7,a69),(d70,t70,7,a70)] (kx 0 [(0x1010101010101010101010101000000000000000000fff8000,0x3fbfbf800000007001c007001c007001c0070,1024,0),(0x1c1c1c1c1c1c1c1c1c1c1c1c1c0000fffbffefff80000000000,0x3f8000000000000000000400100040010004001000400,0,0),(0x202020202020202020202020203ffe000000000000000000000,0x3fbfbf800000000000000000003800e003800e003800e003800,32768,0),(0x242424242424242424242424243ffe0000000fff80000000000,0x3f80003f80003f8092024809202480920248092,1,0),(0x909090909090909090909090900000003ffe0000000fff8000,0x3f80003f80000000003f800904241090424109042410904,32,0),(0x2828282828282828282828282800000000000003ffe0003ffe,0x3f803f800000003f800000001420508142050814205081420,0,0),(0x101010101010101010101010100000fff800000000000000000,0x3f8000003f80003f80003f80002248892224889222488922248,0,0)]) (by decide +kernel) (by intro s hs;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs;rcases hs with rfl|rfl|rfl|rfl;exacts [q72,q74,q69,q70]) (by decide +kernel) (by decide +kernel)
def d83 : Nat := 50478382063
def t83 : Nat := 9667006604
def a83 : List Nat := [3008,192512,50465865728,1074008129,2148016258,4296032516,8592065032,34368260128]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q83 : yh d83 t83 9 1 (C d83 (a83.toFinset : Set Nat)) → False :=
 mI d83 t83 9 334 0x1ffdffdffdffdffdffdffdffdffdffdffdffdffdffdfffbfff7ffefffdfffbfff7ffefffdfffbfff7ffe 0x200040008001000200040008001000200040008000 0x200200200200200200200200200200200200200200000000000000000000000000000000000000000000 17734058512 19950815826 a83 [(d81,t81,7,a81),(d75,t75,7,a75),(d73,t73,7,a73),(d78,t78,7,a78),(d65,t65,7,a65),(d63,t63,7,a63),(d64,t64,7,a64)] (kx 0 [(0x10010010010010010010010010010010010010010000000000000000000000000000001fff80000000,0x1ffdffdffdffc00000000003c007800f001e003c007800f001e003c007800f0,33554432,0),(0x1e01e01e01e01e01e01e01e01e01e01e01e01e01e0000000000000001fffbfff7ffefffc00000000000,0x1ffc00000000000000000000004000800100020004000800100020004000800100,1048608,0),(0x1801801801801801801801801801801801801801801fffbfff0000000000000000000000000000000000,0x1ffdffdffc000000000000000000000000000000001c0038007000e001c0038007000e001c0038007000,1073741824,0),(0x8208208208208208208208208208208208208208200003fff0000000000000000000fffc00000000000,0x1ffc000000000001ffc000001ffc08481090212042408481090212042408481090212,1049600,0),(0x10010010010010010010010010010010010010010000000000000000000000000000001fff80000000,0x1ffc001ffc001ffc000000000000001ffc0005410a8215042a085410a8215042a085410a821504,0,0),(0x24424424424424424424424424424424424424424400000000000fffc00000007ffe000000000007ffe,0x1ffc000000000000000000001ffc00000000000080810102020404080810102020404080810102020,32768,0),(0x1489489489489489489489489489489489489489489fff80007ffe00000003fff000000000003fff0000,0x1ffc00000000000000001000200040008001000200040008001000200040,1025,0),(0x100100100100100100100100100100100100100100000000000000001fff80000000000000000000000,0x1ffc000001ffc000000001ffc000000001ffc00000122224444888911122224444888911122224444888,32801,0)]) (by decide +kernel) (by intro s hs;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs;rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl;exacts [q81,q75,q73,q78,q65,q63,q64]) (by decide +kernel) (by decide +kernel)
def d84 : Nat := 51266911215
def t84 : Nat := 10388426892
def a84 : List Nat := [3008,192512,788529152,50465865728,1090785345,2181570690,4363141380,8726282760,34905131040]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q84 : yh d84 t84 11 1 (C d84 (a84.toFinset : Set Nat)) → False :=
 mI d84 t84 11 481 0xfffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffe 0x1000100010001000100010001000100010001000100010001000100010000 0x1000100010001000100010001000100010001000100010001000100010000000000000000000000000000000000000000000000000000000000000000 0x2108421084210842108421084210 0x294a5294a5294a5294a52939ce51 a84 [(d83,t83,10,a83),(d82,t82,9,a82),(d80,t80,8,a80),(d66,t66,8,a66),(d67,t67,8,a67),(d81,t81,7,a81),(d72,t72,7,a72),(d68,t68,7,a68),(d79,t79,7,a79),(d77,t77,7,a77),(d74,t74,7,a74),(d75,t75,7,a75),(d73,t73,7,a73),(d71,t71,7,a71),(d78,t78,7,a78),(d65,t65,7,a65),(d69,t69,7,a69),(d70,t70,7,a70),(d76,t76,7,a76),(d56,t56,7,a56),(d63,t63,7,a63),(d64,t64,7,a64)] (kx 0 [(0x800080008000800080008000800080008000800080008000800080008000000000000000000000000000000000000000000000000fffe00000000,0xfffefffefffefffe00000000000000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,0x10000100020000000000100400,0),(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000000000000000000000000000000000fffefffefffefffe000000000000,0xfffe0000000000000000000000000000010001000100010001000100010001000100010001000100010001000100,0x2108000084200040108020,0),(0x3c003c003c003c003c003c003c003c003c003c003c003c003c003c003c0000000000fffefffefffefffe000000000000000000000000000000000000,0xfffe00000000000000000000000000000000000000000000100010001000100010001000100010001000100010001000100010001000,0x210000008401080000002000001,0),(0xc000c000c000c000c000c000c000c000c000c000c000c000c000c000c000fffefffe0000000000000000000000000000000000000000000000000000,0xfffefffefffe000000000000000000000000000000000000000000000000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000,0x200002000000000010800008000,0),(0x4410441044104410441044104410441044104410441044104410441044100000fffe000000000000fffe00000000000000000000fffe000000000000,0xfffe0000000000000000fffe00000000fffe021202120212021202120212021202120212021202120212021202120212,0x8021000000840008000,0),(0x808080808080808080808080808080808080808080808080808080808080000000000000000fffe0000000000000000000000000000fffe00000000,0xfffe00000000fffe0000fffe00000000000000000000fffe0000250425042504250425042504250425042504250425042504250425042504,0x4000000100000,0),(0x122012201220122012201220122012201220122012201220122012201220000000000000000000000000000fffe00000000fffe000000000000fffe,0xfffe0000fffe000000000000000000000000fffe0000000000000000502050205020502050205020502050205020502050205020502050205020,0x840000400000210800000000,0),(0x924492449244924492449244924492449244924492449244924492449244fffe00000000fffe00000000fffe00000000fffe000000000000fffe0000,0xfffe00000000000000000000004000400040004000400040004000400040004000400040004000400040,0x2100021004000042000420,0),(0x20802080208020802080208020802080208020802080208020802080208000000000fffe00000000000000000000fffe000000000000000000000000,0xfffe000000000000fffe000000000000fffe000000000000fffe00000000888888888888888888888888888888888888888888888888888888888888,0x840000400080210002000400,0)]) (by decide +kernel) (by intro s hs;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs;rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl;exacts [q83,q82,q80,q66,q67,q81,q72,q68,q79,q77,q74,q75,q73,q71,q78,q65,q69,q70,q76,q56,q63,q64]) (by decide +kernel) (by decide +kernel)
def d85 : Nat := 1022365500
def t85 : Nat := 674234380
def a85 : List Nat := [3840,1006632960,68157700,136315400,545261600]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q85 : yh d85 t85 6 1 (C d85 (a85.toFinset : Set Nat)) → False :=
 rT d85 t85 6 137 0xfdfbf7efdfbf7efdfbff7feffdffbff7fe 0x40080100200400800 0x10204081020408102000000000000000000 a85 (kw 0 [(0,0xfdfbf7e00003c0780f01e03c078),(0xc183060c183060c183ff7fe00000000000,0xfdf80000000000000300600c0180300600),(0x142850a142850a142800000001ff8007fe,0x1f8000000007e00010420841082104208),(0x68d1a3468d1a3468d0007feffc003ff000,0x3f0000000801002004008010),(0x810204081020408103ff00000000000000,0x3f00fc00000fc00a2144288510a2144)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d86 : Nat := 988286650
def t86 : Nat := 706740360
def a86 : List Nat := [3712,973078528,34078850,136315400,545261600]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q86 : yh d86 t86 6 1 (C d86 (a86.toFinset : Set Nat)) → False :=
 rT d86 t86 6 137 0xfdfbf7efdfbf7efdfbff7feffdffbff7fe 0x40080100200400800 0x10204081020408102000000000000000000 a86 (kw 0 [(0x8102040810204081000000000003ff000,0xfdfbf000000380700e01c038070),(0xe1c3870e1c3870e1c3ff7feffc00000000,0xfc00000000000000020040080100200400),(0x2850a142850a14285000000ffc003ff000,0x7e000000001f84108210420841082),(0x54a952a54a952a54a8007fe001ff8007fe,0x3f0000000801002004008010),(0x810204081020408103ff00000000000000,0x1f8000fc0007e00012424849092124248)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d87 : Nat := 57811402805
def t87 : Nat := 1628438532
def a87 : List Nat := [889192448,56908316672,1090781185,4363124740,34904997920]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q87 : yh d87 t87 6 1 (C d87 (a87.toFinset : Set Nat)) → False :=
 rT d87 t87 6 127 0x3efbefbefbefbefbeffeffeffeffeffe 0x1001001001001000 0x41041041041041040000000000000000 a87 (kw 0 [(0x18618618618618618000ffeffe000000,0xfbe000000000180180180180180),(0x20820820820820820ffe000000000000,0x3efbe000000000000e00e00e00e00e00),(0x28a28a28a28a28a28ffe000ffe000000,0xf8003e012012012012012),(0x6186186186186186000000000ffeffe,0x3e03e000000000280280280280280),(0x10410410410410410000ffe000000000,0x3e000000f8003e000848848848848848)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d88 : Nat := 32220120990
def t88 : Nat := 8593080460
def a88 : List Nat := [1920,32212254720,2148008066,4296016132,8592032264]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q88 : yh d88 t88 6 1 (C d88 (a88.toFinset : Set Nat)) → False :=
 rT d88 t88 6 137 0xfdfbf7efdfbf7efdfbff7feffdffbff7fe 0x40080100200400800 0x10204081020408102000000000000000000 a88 (kw 0 [(0x10204081020408102000000001ff800000,0x1fbf7e00001c0380700e01c038),(0x810204081020408103ff00000000000000,0xfdfbf000000000000380700e01c0380700),(0x10204081020408102000000001ff800000,0x3f00fc0000001f8a1142284508a1142),(0x24489122448912244800000ffc000007fe,0x1f8000000007e00010420841082104208),(0xc993264c993264c993ff7fe000003ff000,0x3f0000000801002004008010)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d89 : Nat := 511182750
def t89 : Nat := 170918028
def a89 : List Nat := [1920,503316480,34078850,68157700,136315400]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q89 : yh d89 t89 7 1 (C d89 (a89.toFinset : Set Nat)) → False :=
 rT d89 t89 7 143 0x3fbfbfbfbfbfbfbfbfbfeffbfeffbfeffbfe 0x401004010040100400 0x404040404040404040000000000000000000 a89 (kw 0 [(0x2020202020202020200000000003fe00000,0x3fbfbf80000380e0380e0380e038),(0x3030303030303030303feff8000000000000,0x3fbf80000000000000300c0300c0300c0300),(0x121212121212121212000ff800003fe00000,0x3f800000003f842108421084210842),(0x4848484848484848480000000ff800003fe,0x3f800000003f8000108421084210842108),(0x2929292929292929293fe003fe00000ff800,0x3f800000010040100401004010)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d90 : Nat := 31146116957
def t90 : Nat := 9666822156
def a90 : List Nat := [1856,31138512896,1074004033,4296016132,8592032264]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q90 : yh d90 t90 6 1 (C d90 (a90.toFinset : Set Nat)) → False :=
 rT d90 t90 6 137 0xfdfbf7efdfbf7efdfbff7feffdffbff7fe 0x40080100200400800 0x10204081020408102000000000000000000 a90 (kw 0 [(0,0xfdfbf7e00003c0780f01e03c078),(0xc183060c183060c183ff7fe00000000000,0xfdf80000000000000300600c0180300600),(0x408102040810204080007fe00000000000,0x7e000007e01f84508a1142284508a),(0x142850a142850a142800000001ff8007fe,0x1f80000003f0000010821042084108210),(0xa952a54a952a54a953ff000ffc003ff000,0x1f800000001002004008010020)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d91 : Nat := 494143325
def t91 : Nat := 154140684
def a91 : List Nat := [1856,486539264,17039425,68157700,136315400]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q91 : yh d91 t91 6 1 (C d91 (a91.toFinset : Set Nat)) → False :=
 rT d91 t91 6 137 0xfdfbf7efdfbf7efdfbff7feffdffbff7fe 0x40080100200400800 0x10204081020408102000000000000000000 a91 (kw 0 [(0,0xfdfbf7e00003c0780f01e03c078),(0xc183060c183060c183ff7fe00000000000,0xfdf80000000000000300600c0180300600),(0x408102040810204080007fe00000000000,0x7e000007e01f84508a1142284508a),(0x142850a142850a142800000001ff8007fe,0x1f80000003f0000010821042084108210),(0xa952a54a952a54a953ff000ffc003ff000,0x1f800000001002004008010020)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d92 : Nat := 460064475
def t92 : Nat := 186646664
def a92 : List Nat := [1728,452984832,17039425,34078850,136315400]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q92 : yh d92 t92 6 1 (C d92 (a92.toFinset : Set Nat)) → False :=
 rT d92 t92 6 137 0xfdfbf7efdfbf7efdfbff7feffdffbff7fe 0x40080100200400800 0x10204081020408102000000000000000000 a92 (kw 0 [(0x8102040810204081000000000003ff000,0xfdfbf000000380700e01c038070),(0xe1c3870e1c3870e1c3ff7feffc00000000,0xfc00000000000000020040080100200400),(0x20408102040810204000000ffc00000000,0x7e0003f0001f84909212424849092),(0x489122448912244890007fe000003ff000,0x3f000000000fc008210420841082104),(0x952a54a952a54a952bff000001ff8007fe,0x1f800000001002004008010020)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d93 : Nat := 25087967255
def t93 : Nat := 1125122052
def a93 : List Nat := [385875968,24696061952,1090781185,2181562370,4363124740]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q93 : yh d93 t93 6 1 (C d93 (a93.toFinset : Set Nat)) → False :=
 rT d93 t93 6 127 0x3efbefbefbefbefbeffeffeffeffeffe 0x1001001001001000 0x41041041041041040000000000000000 a93 (kw 0 [(0x18618618618618618000ffeffe000000,0xfbe000000000180180180180180),(0x20820820820820820ffe000000000000,0x3efbe000000000000e00e00e00e00e00),(0x28a28a28a28a28a28ffe000ffe000000,0xf8003e012012012012012),(0x10410410410410410000ffe000000000,0x3e00003e000f80224224224224224),(0x6186186186186186000000000ffeffe,0xf8003e000000000480480480480480)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d94 : Nat := 24702092759
def t94 : Nat := 1074790532
def a94 : List Nat := [1472,24696061952,1074004033,2148008066,4296016132]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q94 : yh d94 t94 6 1 (C d94 (a94.toFinset : Set Nat)) → False :=
 rT d94 t94 6 113 0xf7bdef7bdef7bdefff7ffbffdffe 4504149450301440 0x10842108421084200000000000000 a94 (kw 0 [(0x2108421084210840000003ffc000,0x3def000003801c00e0070),(0x842108421084210fff0000000000,0xf7bc00000000000e007003801c00),(0x842108421084210fff0000000000,0x7800f001e0490248124092),(0x2108421084210840000003ffc000,0x3c0f0000003c02821410a08504),(0x5294a5294a5294a0007ff8001ffe,0x78000001e000004102081040820)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d95 : Nat := 391906775
def t95 : Nat := 51380356
def a95 : List Nat := [1472,385875968,17039425,34078850,68157700]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q95 : yh d95 t95 6 1 (C d95 (a95.toFinset : Set Nat)) → False :=
 rT d95 t95 6 127 0x3efbefbefbefbefbeffeffeffeffeffe 0x1001001001001000 0x41041041041041040000000000000000 a95 (kw 0 [(0x4104104104104104000000000ffe000,0xfbef80000070070070070070),(0x30c30c30c30c30c30ffeffe000000000,0x3ef80000000000000c00c00c00c00c00),(0x10410410410410410000ffe000000000,0x3e000f8003e092092092092092),(0x24924924924924924ffe000000ffe000,0xf80000000f80104104104104104),(0xa28a28a28a28a28a000000ffe000ffe,0xf8000003e000000420420420420420)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def d96 : Nat := 33294125023
def t96 : Nat := 9666822284
def a96 : List Nat := [1984,33285996544,1074004033,2148008066,4296016132,8592032264]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q96 : yh d96 t96 8 1 (C d96 (a96.toFinset : Set Nat)) → False :=
 mI d96 t96 8 203 0x3fbfbfbfbfbfbfbfbfbfbfbfbfbffefffbffefffbffefffbffe 0x4001000400100040010004000 0x404040404040404040404040400000000000000000000000000 16912 17969 a96 [(d90,t90,7,a90),(d88,t88,7,a88),(d94,t94,7,a94)] (kx 0 [(0x2020202020202020202020202000000000000003ffe0000000,0x3fbfbfbf80000000f003c00f003c00f003c00f0,0,0),(0x303030303030303030303030303ffefff800000000000000000,0x3fbfbf800000000000000000003800e003800e003800e003800,0,0),(0x101010101010101010101010100000fff800000000000000000,0x3f8000003f80003f8112044811204481120448112,32,0),(0x2020202020202020202020202000000000000003ffe0000000,0x3f803f8000000000003f800a042810a042810a042810a04,1,0),(0x484848484848484848484848480000000000fff80000003ffe,0x3f8000000000003f800000001020408102040810204081020,0,0),(0x292929292929292929292929293ffe0003ffe0000000fff8000,0x3f80000000000040010004001000400100040,1024,0)]) (by decide +kernel) (by intro s hs;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs;rcases hs with rfl|rfl|rfl;exacts [q90,q88,q94]) (by decide +kernel) (by decide +kernel)
def d97 : Nat := 25087968727
def t97 : Nat := 1125122180
def a97 : List Nat := [1472,385875968,24696061952,1090781249,2181562498,4363124996]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q97 : yh d97 t97 8 1 (C d97 (a97.toFinset : Set Nat)) → False :=
 mI d97 t97 8 189 0xfdfbf7efdfbf7efdfbf7efdfbfff7ffefffdfffbfff7ffe 0x40008001000200040008000 0x102040810204081020408102000000000000000000000000 16912 17969 a97 [(d93,t93,7,a93),(d95,t95,7,a95),(d94,t94,7,a94)] (kx 0 [(0x810204081020408102040810000000000000003fff0000,0xfdfbf000000038007000e001c00380070,1,0),(0x60c183060c183060c183060c00007ffefffc00000000000,0x7efc00000000000000006000c00180030006000c00,1024,0),(0x8102040810204081020408103fff0000000000000000000,0xfdfbf000000000000000000038007000e001c0038007000,32,0),(0xa142850a142850a142850a143fff0000fffc00000000000,0x7e0003f0001f80490092012402480490092,0,0),(0x48912244891224489122448900007ffe00000003fff0000,0x3f000003f000000000fc008821104220844108821104,0,0),(0x142850a142850a142850a142800000000001fff80007ffe,0x1f8000fc0000001f800000012102420484090812102420,0,0)]) (by decide +kernel) (by intro s hs;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs;rcases hs with rfl|rfl|rfl;exacts [q93,q95,q94]) (by decide +kernel) (by decide +kernel)
def d98 : Nat := 66537656189
def t98 : Nat := 10354688012
def a98 : List Nat := [3904,1023410176,65498251264,1090781249,4363124996,8726249992,34904999968]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q98 : yh d98 t98 9 1 (C d98 (a98.toFinset : Set Nat)) → False :=
 mI d98 t98 9 314 0x1ff7fdff7fdff7fdff7fdff7fdff7fdff7fdff7fdfffeffff7fffbfffdfffeffff7fffbfffdfffe 0x200010000800040002000100008000400020000 0x2008020080200802008020080200802008020080000000000000000000000000000000000000000 541200 608850 a98 [(d87,t87,7,a87),(d85,t85,7,a85),(d90,t90,7,a90),(d91,t91,7,a91)] (kx 0 [(0,0x1ff7fdff7fdff0000000001f000f8007c003e001f000f8007c003e001f0,1,0),(0x701c0701c0701c0701c0701c0701c0701c0701c0000000007fffbfffdfffe00000000000000000,0x7fdff0000000000000000000000000000300018000c0006000300018000c00060003000,1024,0),(0x18060180601806018060180601806018060180601fffeffff000000000000000000000000000000,0x1ff7fdff000000000000000000000000000000001c000e000700038001c000e000700038001c000,32800,0),(0x90240902409024090240902409024090240902400000ffff000000001fffe00000000000000000,0x7fc0000000001ff000007fc02120109008480424021201090084804240212,32,0),(0x50140501405014050140501405014050140501400000000000000000000000007fff80001fffe,0x1ff001ff0000000000000007fc00000000005020281014080a0405020281014080a0405020,0,0),(0x12a4a92a4a92a4a92a4a92a4a92a4a92a4a92a4a9fffe000000003fffc0000ffff00003fffc0000,0x1ff000000000000000400020001000080004000200010000800040,1,0),(0x4010040100401004010040100401004010040100000000007fff80000000000000000000000000,0x1ff00000000007fc00001ff00000000007fc0000109088484424221211090884844242212110908,33792,0)]) (by decide +kernel) (by intro s hs;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs;rcases hs with rfl|rfl|rfl|rfl;exacts [q87,q85,q90,q91]) (by decide +kernel) (by decide +kernel)
def d99 : Nat := 64356093691
def t99 : Nat := 10387193992
def a99 : List Nat := [3776,989855744,63350767616,1090781249,2181562498,8726249992,34904999968]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q99 : yh d99 t99 9 1 (C d99 (a99.toFinset : Set Nat)) → False :=
 mI d99 t99 9 314 0x1ff7fdff7fdff7fdff7fdff7fdff7fdff7fdff7fdfffeffff7fffbfffdfffeffff7fffbfffdfffe 0x200010000800040002000100008000400020000 0x2008020080200802008020080200802008020080000000000000000000000000000000000000000 528 594 a99 [(d86,t86,7,a86),(d92,t92,7,a92)] (kx 0 [(0x200802008020080200802008020080200802008000000000000000000000000000003fffc0000,0x1ff7fdff7fc000000000001e000f00078003c001e000f00078003c001e0,0,0),(0x781e0781e0781e0781e0781e0781e0781e0781e0000000007fffbfffdfffeffff0000000000000,0x7fc00000000000000000000000000000020001000080004000200010000800040002000,0,0),(0x18060180601806018060180601806018060180601fffeffff000000000000000000000000000000,0x1ff7fdff000000000000000000000000000000001c000e000700038001c000e000700038001c000,33,0),(0x88220882208822088220882208822088220882200000ffff0000000000000ffff0000000000000,0x7fc00000007fc00000007fc02220111008880444022201110088804440222,1,0),(0x120481204812048120481204812048120481204800000000000000001fffe000000003fffc0000,0x1ff00000001ff000000000000000001ff00044042202110108808440422021101088084404,0,0),(0x12549525495254952549525495254952549525495fffe000000003fffc000000007fff80001fffe,0x1ff000000000000000400020001000080004000200010000800040,0,0),(0x4010040100401004010040100401004010040100000000007fff80000000000000000000000000,0x1ff00000001ff00000001ff00000001ff0000000111108888444422221111088884444222211110,32,0)]) (by decide +kernel) (by intro s hs;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs;rcases hs with rfl|rfl;exacts [q86,q92]) (by decide +kernel) (by decide +kernel)
def d100 : Nat := 68719218687
def t100 : Nat := 10388242572
def a100 : List Nat := [4032,1056964608,67645734912,1090781249,2181562498,4363124996,8726249992,34904999968]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem q100 : yh d100 t100 11 1 (C d100 (a100.toFinset : Set Nat)) → False :=
 mI d100 t100 11 449 0xffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffeffffeffffeffffeffffeffffeffffeffffeffffeffffeffffeffffe 0x10000100001000010000100001000010000100001000010000100000 0x10010010010010010010010010010010010010010010010010010010000000000000000000000000000000000000000000000000000000000 0x4210842108421084210 0x5294a5294a529394a31 a100 [(d98,t98,10,a98),(d99,t99,10,a99),(d97,t97,9,a97),(d96,t96,9,a96),(d89,t89,8,a89),(d87,t87,7,a87),(d93,t93,7,a93),(d95,t95,7,a95),(d86,t86,7,a86),(d92,t92,7,a92),(d85,t85,7,a85),(d90,t90,7,a90),(d91,t91,7,a91),(d88,t88,7,a88),(d94,t94,7,a94)] (kx 0 [(0x80080080080080080080080080080080080080080080080080080080000000000000000000000000000000000000000ffffe0000000000,0xffeffeffeffeffe000000000000003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0003e0,1107296256,0),(0x3c03c03c03c03c03c03c03c03c03c03c03c03c03c03c03c03c03c03c00000000000ffffeffffeffffeffffe0000000000000000000000000,0xffeffe0000000000000000000000000000000000000000c0000c0000c0000c0000c0000c0000c0000c0000c0000c0000c000,0x420080000000008000,0),(0xc00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00ffffeffffe000000000000000000000000000000000000000000000,0xffeffeffeffe000000000000000000000000000000000000000000000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000f0000,0x1004210800100000,0),(0x44044044044044044044044044044044044044044044044044044044000000ffffe000000000000000ffffe0000000000000000000000000,0xffe000000000000ffe000000000ffe0042200422004220042200422004220042200422004220042200422,0x20004010000100000,0),(0x8808808808808808808808808808808808808808808808808808808800000000000000000000ffffe000000000000000ffffe0000000000,0xffe000000000000ffe000000000000000000000000ffe0001080410804108041080410804108041080410804108041080410804,0x1084000002000001,0),(0x1201201201201201201201201201201201201201201201201201201200000000000000000000000000000000000ffffe0000000000ffffe,0xffe000000ffe000000000000000000000ffe0000000000000002404024040240402404024040240402404024040240402404024040,36283883716640,0),(0x924924924924924924924924924924924924924924924924924924924ffffe0000000000ffffe0000000000ffffe0000000000ffffe00000,0xffe0000000000000000000008000080000800008000080000800008000080000800008000080,0x400000000842000400,0),(0x2002002002002002002002002002002002002002002002002002002000000000000ffffe0000000000000000000000000000000000000000,0xffe000000000000000ffe000000000ffe000000000000ffe0000000008221082210822108221082210822108221082210822108221082210,0x421080200840108400,0)]) (by decide +kernel) (by intro s hs;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs;rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl;exacts [q98,q99,q97,q96,q89,q87,q93,q95,q86,q92,q85,q90,q91,q88,q94]) (by decide +kernel) (by decide +kernel)
theorem lower_bound (cir : Circuit) (hF : FanInTwo cir) (hN : PEqualNP.NotBracket.notCount cir ≤ 1)
  (hR : Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit TARGET (6 * i.val + j.val)) cir) :
  13 ≤ cir.size := by
 by_contra hlt
 have hq : cir.size ≤ 12 := by omega
 have hsol := zf (kv cir hF hN hR) hq le_rfl subset_rfl
 obtain ⟨k',hk',t',ht',S0,hS0sub,hmin⟩ := mo hsol
 have hS0m : ∀ x ∈ S0,x &&& ALL36 = x := by
  intro x hx
  rcases hS0sub hx with h1|(h0|hm)
  · exact mB x (List.mem_toFinset.mp h1)
  · rw [h0];simp
  · rw [hm];exact Nat.and_self _
 have hprop := mN (by decide : TARGET &&& ALL36 = TARGET) (by decide : TARGET ≠ 0) (by decide : TARGET ≠ ALL36) hS0m hmin
 have hS0 : S0 ⊆ rawWires.toFinset := by
  intro x hx
  rcases hS0sub hx with h1|(h0|hm)
  · exact h1
  · rw [h0] at hx;exact False.elim (hprop.1 hx)
  · rw [hm] at hx;exact False.elim (hprop.2 hx)
 have hF0 : rawWires.getD 0 0 ∉ S0 := kq hmin hk' ht' hS0 [] (by simp) 0 d35 t35 a35 (by decide) q35
 have hF1 : rawWires.getD 3 0 ∉ S0 := kq hmin hk' ht' hS0 [0] (by intro i hi;simp only [List.mem_singleton] at hi;subst hi;exact hF0) 3 d62 t62 a62 (by decide) q62
 have hF2 : rawWires.getD 10 0 ∉ S0 := kq hmin hk' ht' hS0 [0,3] (by intro i hi;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi;rcases hi with rfl|rfl;exacts [hF0,hF1]) 10 d84 t84 a84 (by decide) q84
 have hF3 : rawWires.getD 2 0 ∉ S0 := kq hmin hk' ht' hS0 [0,3,10] (by intro i hi;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi;rcases hi with rfl|rfl|rfl;exacts [hF0,hF1,hF2]) 2 d100 t100 a100 (by decide) q100
 exact rZ hmin.1 hS0 [0,3,10,2] (by intro i h;simp only [List.mem_cons,List.mem_nil_iff,or_false] at h;rcases h with rfl|rfl|rfl|rfl;exacts [hF0,hF1,hF2,hF3]) 12 0 (by decide)
def witness : Circuit := ⟨[⟨.or,[2,8]⟩,⟨.or,[5,7]⟩,⟨.or,[4,9]⟩,⟨.or,[4,13]⟩,⟨.or,[14,12]⟩,⟨.or,[12,10]⟩,⟨.and,[17,15]⟩,⟨.or,[18,1]⟩,⟨.not,[19]⟩,⟨.and,[20,16]⟩,⟨.or,[1,6]⟩,⟨.and,[22,15]⟩,⟨.or,[23,21]⟩],24⟩
theorem witness_fanInTwo : FanInTwo witness := by simp [FanInTwo,witness]
theorem witness_readsBack : ReadsBack 12 witness := by decide
theorem witness_notCount : PEqualNP.NotBracket.notCount witness ≤ 1 := by rw [mJ];decide
theorem witness_size : witness.size ≤ 13 := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem witness_represents : Represents (fun (i j : Fin 6) => Nat.testBit TARGET (6 * i.val + j.val)) witness := by decide +kernel
theorem upper_bound : ∃ C : Circuit,FanInTwo C ∧ ReadsBack 12 C ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 13 ∧ Represents (fun (i j : Fin 6) => Nat.testBit TARGET (6 * i.val + j.val)) C :=
 ⟨witness,witness_fanInTwo,witness_readsBack,witness_notCount,witness_size,witness_represents⟩
end PEqualNP.Outside.V_meta_124888__k13
theorem PEqualNP.Outside.V_meta_124888__k13 :
 (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 10388492428 (6 * i.val + j.val)) C) ∧
 (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 10388492428 (6 * i.val + j.val)) C →
  13 ≤ C.size) :=
 ⟨PEqualNP.Outside.V_meta_124888__k13.upper_bound,fun C hF _ hN hR => PEqualNP.Outside.V_meta_124888__k13.lower_bound C hF hN hR⟩
