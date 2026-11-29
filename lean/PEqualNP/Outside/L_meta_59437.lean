import PEqualNP.Defs
-- Adapted from lean/PEqualNP/Outside/L_meta_52274.lean (Apache-2.0).
namespace PEqualNP.Outside.L_meta_59437
abbrev lGD:=@List.getD_eq_getElem?_getD
abbrev lGE:=@List.getElem?_eq_getElem
abbrev lMC:=@List.mem_cons
abbrev lAE:=@List.all_eq_true
abbrev bAT:=@Bool.and_eq_true
abbrev bOT:=@Bool.or_eq_true
abbrev nBE:=@Nat.beq_eq
abbrev mF:=@List.mem_of_mem_filter
abbrev lMR:=@List.mem_range
abbrev lMM:=@List.mem_map
abbrev lLM:=@List.length_map
abbrev nLT:=@Nat.blt_eq
abbrev lAN:=@List.any_eq_true
abbrev tBA:=@Nat.testBit_and
abbrev tBO:=@Nat.testBit_or
abbrev tBX:=@Nat.testBit_xor
abbrev fMI:=@Finset.mem_image
abbrev lMF:=@List.mem_filter
abbrev lMT:=@List.mem_toFinset
abbrev lNM:=@List.not_mem_nil
variable {R:ℕ->ℕ}
def op (d:Bool) (a b:ℕ):ℕ:=bif d then a|||b else a&&&b
lemma op_comm (d:Bool) (a b:ℕ):op d a b=op d b a:=by
 cases d<;>simp[op,Nat.and_comm,Nat.or_comm]
lemma op_bit (d:Bool) (a b i:ℕ):(op d a b).testBit i =
   bif d then a.testBit i||b.testBit i else a.testBit i&&b.testBit i:=by
 cases d<;>simp[op]
lemma op_self (d:Bool) (a:ℕ):op d a a=a:=by cases d<;>simp[op]
def Al (R:ℕ->ℕ) (d:Bool) (a b:ℕ):Prop:=(R a&&&R b) ≤ (bif d then 1 else 0)
lemma Al.symm {d:Bool} {a b:ℕ} (h:Al R d a b):Al R d b a:=by unfold Al at *;rwa[Nat.and_comm]
def Z0:ℕ->ℕ:=fun _=>0
lemma al0 (d:Bool) (a b:ℕ):Al Z0 d a b:=by simp[Al,Z0]
inductive Sol (R:ℕ->ℕ) (m T:ℕ):ℕ->Set ℕ->Prop
 | done {q:ℕ} {S:Set ℕ}:T ∈ S->Sol R m T q S
 | un {q:ℕ} {S:Set ℕ} {a:ℕ}:a ∈ S->Sol R m T q (insert (a^^^m) S)->Sol R m T (q+1) S
 | bi {q:ℕ} {S:Set ℕ} {d:Bool} {a b:ℕ}:a ∈ S->b ∈ S->Al R d a b ->
     Sol R m T q (insert (op d a b) S)->Sol R m T (q+1) S
lemma Sol.mono {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S) :
   ∀ {q':ℕ} {S':Set ℕ},q ≤ q'->S ⊆ S'->Sol R m T q' S':=by
 induction h with
 | done h=>intro q' S' _ hs;exact .done (hs h)
 | un h _ ih =>
   intro q' S' hq hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
 | bi h1 h2 ha _ ih =>
   intro q' S' hq hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
lemma Sol.rel {R':ℕ->ℕ} {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S) (hR:∀ d a b,Al R d a b->Al R' d a b):Sol R' m T q S:=by
 induction h with
 | done h=>exact .done h
 | un h _ ih=>exact .un h ih
 | bi h1 h2 ha _ ih=>exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S):Sol Z0 m T q S:=h.rel fun d a b _=>al0 d a b
inductive Live (R:ℕ->ℕ) (m T:ℕ):ℕ->ℕ->Finset ℕ->Prop
 | stop:Live R m T 0 0 {T}
 | un {k t:ℕ} {a:ℕ} {U:Finset ℕ}:Live R m T k t (insert (a^^^m) U) ->
     Live R m T (k+1) (t+1) (insert a U)
 | bi {k t:ℕ} {d:Bool} {a b:ℕ} {U:Finset ℕ}:a≠b->Al R d a b->Live R m T k t (insert (op d a b) U) ->
     Live R m T (k+1) t (insert a (insert b U))
lemma Live.sol {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):Sol Z0 m T k (S:Set ℕ):=by
 induction h with
 | stop=>exact .done (by simp)
 | @un k t a U _ ih =>
   refine .un (a:=a) (by simp) (ih.mono le_rfl ?_)
   intro x hx;simp at hx ⊢;tauto
 | @bi k t d a b U _ _ _ ih =>
   refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
   intro x hx;simp at hx ⊢;tauto
lemma Sol.live {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S) :
   ∃ k ≤ q,∃ t,∃ S0:Finset ℕ,(S0:Set ℕ) ⊆ S/\Live R m T k t S0:=by
 induction h with
 | @done q S h=>exact⟨0,by omega,0,{T},by simpa using h,.stop⟩
 | @un q S a ha _ ih =>
   obtain⟨k,hk,t,S1,hs,hl⟩:=ih
   by_cases hg:a^^^m ∈ S1
   · refine⟨k+1,by omega,t+1,insert a (S1.erase (a^^^m)),?_,.un (by rwa[Finset.insert_erase hg])⟩
     intro x hx;simp at hx
     rcases hx with rfl|⟨h1,h2⟩
     · exact ha
     · exact (hs h1).resolve_left h2
   · exact⟨k,by omega,t,S1,fun x hx=>(hs hx).resolve_left (fun e=>hg (e ▸ hx)),hl⟩
 | @bi q S d a b ha hb hal _ ih =>
   obtain⟨k,hk,t,S1,hs,hl⟩:=ih
   by_cases hg:op d a b ∈ S1
   · by_cases hab:a=b
     · subst hab;rw[op_self]at hs
       exact⟨k,by omega,t,S1,fun x hx=>(hs hx).elim (fun e=>e ▸ ha) id,hl⟩
     refine⟨k+1,by omega,t,insert a (insert b (S1.erase (op d a b))),?_,.bi hab hal (by rwa[Finset.insert_erase hg])⟩
     intro x hx;simp at hx
     rcases hx with rfl|rfl|⟨h1,h2⟩
     · exact ha
     · exact hb
     · exact (hs h1).resolve_left h2
   · exact⟨k,by omega,t,S1,fun x hx=>(hs hx).resolve_left (fun e=>hg (e ▸ hx)),hl⟩
def C (m:ℕ) (S:Set ℕ):Set ℕ:=S ∪ {0,m}
lemma C_mono {m:ℕ} {S S':Set ℕ} (h:S ⊆ S'):C m S ⊆ C m S':=Set.union_subset_union_left _ h
lemma sub_C (m:ℕ) (S:Set ℕ):S ⊆ C m S:=Set.subset_union_left
def Un (m a:ℕ) (S S':Finset ℕ):Prop:=∃ U,S=insert a U/\S'=insert (a^^^m) U
def Bi (R:ℕ->ℕ) (d:Bool) (a b:ℕ) (S S':Finset ℕ):Prop :=
 a≠b/\∃ U,S=insert a (insert b U)/\S'=insert (op d a b) U/\Al R d a b
lemma Un.live {m T a k t:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hl:Live R m T k t S') :
   Live R m T (k+1) (t+1) S:=by obtain⟨U,rfl,rfl⟩:=h;exact .un hl
lemma Bi.live {m T a b k t:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hl:Live R m T k t S') :
   Live R m T (k+1) t S:=by obtain⟨hab,U,rfl,rfl,hal⟩:=h;exact .bi hab hal hl
lemma Bi.symm {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S'):Bi R d b a S S':=by
 obtain⟨hab,U,rfl,rfl,hal⟩:=h;exact⟨hab.symm,U,Finset.insert_comm _ _ _,by rw[op_comm],hal.symm⟩
lemma Un.sub {m a:ℕ} {S S':Finset ℕ} (h:Un m a S S'):a ∈ S/\S' ⊆ insert (a^^^m) S:=by
 obtain⟨U,rfl,rfl⟩:=h;exact⟨by simp,Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') :
   a ∈ S/\b ∈ S/\S' ⊆ insert (op d a b) S:=by
 obtain⟨_,U,rfl,rfl,_⟩:=h
 refine⟨by simp,by simp,Finset.insert_subset_insert _ ?_⟩
 intro x hx;simp[hx]
def Min (R:ℕ->ℕ) (m T k t:ℕ) (S:Finset ℕ):Prop:=Live R m T k t S/\∀ q < k,¬ Sol Z0 m T q (C m S)
lemma Un.sol {m T a q:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hs:Sol Z0 m T q (C m S')) :
   Sol Z0 m T (q+1) (C m S):=by
 obtain⟨ha,hsub⟩:=h.sub
 refine .un (a:=a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl ?_)
 intro x hx
 rcases hx with hx|hx
 · have:=hsub hx;simp at this
   rcases this with rfl|h'
   · exact Or.inl rfl
   · exact Or.inr (Or.inl h')
 · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hs:Sol Z0 m T q (C m S')) :
   Sol Z0 m T (q+1) (C m S):=by
 obtain⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (a:=a) (b:=b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
 intro x hx
 rcases hx with hx|hx
 · have:=hsub hx;simp at this
   rcases this with rfl|h'
   · exact Or.inl rfl
   · exact Or.inr (Or.inl h')
 · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hl:Live R m T k t S')
   (hm:∀ q < k+1,¬ Sol Z0 m T q (C m S)):Min R m T k t S' :=
 ⟨hl,fun q hq hs=>hm (q+1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hl:Live R m T k t S')
   (hm:∀ q < k+1,¬ Sol Z0 m T q (C m S)):Min R m T k t S' :=
 ⟨hl,fun q hq hs=>hm (q+1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hl:Live R m T k t S')
   (hm:∀ q < k+1,¬ Sol Z0 m T q (C m S)):a^^^m ∉ C m S:=by
 intro hg;apply hm k (by omega)
 refine hl.sol.mono le_rfl fun x hx=>?_
 have:=h.sub.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact Or.inl h'
lemma Bi.fresh {m T a b k t:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hl:Live R m T k t S')
   (hm:∀ q < k+1,¬ Sol Z0 m T q (C m S)):op d a b ∉ C m S:=by
 intro hg;apply hm k (by omega)
 refine hl.sol.mono le_rfl fun x hx=>?_
 have:=h.sub.2.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact Or.inl h'
lemma Min.size {m T:ℕ}:∀ {k t:ℕ} {S:Finset ℕ},Min R m T k t S->S.card+t ≤ k+1/\t ≤ k:=by
 intro k t S ⟨hl,hm⟩
 induction hl with
 | stop=>simp
 | @un k t a U hl ih =>
   have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have ih:=ih (hu.min hl hm).2;have hf:a^^^m ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp[h]));have h1:=Finset.card_insert_le a U;rw[Finset.card_insert_of_notMem hf]at ih;omega
 | @bi k t d a b U hab hal hl ih =>
   have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have ih:=ih (hu.min hl hm).2;have hf:op d a b ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp[h]));have h1:=Finset.card_insert_le a (insert b U);have h2:=Finset.card_insert_le b U;rw[Finset.card_insert_of_notMem hf]at ih;omega
def phi (a n:ℕ) (X:Finset ℕ):Finset ℕ:=insert a (X.erase n)
lemma phi_un {m a n c:ℕ} {X X':Finset ℕ} (h:Un m c X X') (h1:c≠n) (h2:c^^^m≠n) :
   Un m c (phi a n X) (phi a n X'):=by
 obtain⟨U,rfl,rfl⟩:=h
 refine⟨insert a (U.erase n),?_,?_⟩<;>ext x<;>simp[phi]<;>grind
lemma phi_bi {a n b c:ℕ} {d:Bool} {X X':Finset ℕ} (h:Bi R d b c X X') (h1:b≠n) (h2:c≠n)
   (h3:op d b c≠n):Bi R d b c (phi a n X) (phi a n X'):=by
 obtain⟨hab,U,rfl,rfl,hal⟩:=h
 refine⟨hab,insert a (U.erase n),?_,?_,hal⟩<;>ext x<;>simp[phi]<;>grind
lemma phi_back {m a:ℕ} {X:Finset ℕ} (h:a^^^m ∈ X):Un m a (phi a (a^^^m) X) X :=
 ⟨X.erase (a^^^m),rfl,by rw[Finset.insert_erase h]⟩
lemma phi_start {m a:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hn:a^^^m ∉ S):phi a (a^^^m) S'=S:=by
 obtain⟨U,rfl,rfl⟩:=h;simp at hn;simp[phi,hn.2]
lemma un_keep {m c n:ℕ} {X X':Finset ℕ} (h:Un m c X X') (hn:n ∈ X) (h1:c≠n):n ∈ X':=by
 obtain⟨U,rfl,rfl⟩:=h;simp at hn ⊢;exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n:ℕ} {d:Bool} {X X':Finset ℕ} (h:Bi R d b c X X') (hn:n ∈ X) (h1:b≠n)
   (h2:c≠n):n ∈ X':=by
 obtain⟨_,U,rfl,rfl,_⟩:=h;simp at hn ⊢;rcases hn with h|h|h
 · exact absurd h.symm h1
 · exact absurd h.symm h2
 · exact Or.inr h
lemma first_move {m T:ℕ}:∀ (k t:ℕ) (S:Finset ℕ),Min R m T k t S->2 ≤ S.card ->
   (∃ k0 d a b S1,k=k0+1/\Bi R d a b S S1/\Live R m T k0 t S1) \/
   (∃ k0 t0 a d c S1 S2,k=k0+2/\t=t0+1/\Un m a S S1/\Bi R d (a^^^m) c S1 S2/\Live R m T k0 t0 S2) \/
   (∃ k0 t0 a a' d S1 S2 S3,k=k0+3/\t=t0+2/\Un m a S S1/\a'≠a^^^m/\Un m a' S1 S2 /\
     Bi R d (a^^^m) (a'^^^m) S2 S3/\Live R m T k0 t0 S3):=by
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih =>
 intro t S hS hc;obtain⟨hl,hm⟩:=hS
 cases hl with
 | stop=>simp at hc
 | @bi k t d a b U hab hal hl=>exact Or.inl ⟨k,d,a,b,_,rfl,⟨hab,U,rfl,rfl,hal⟩,hl⟩
 | @un k t a U hl =>
   have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:=hu.fresh hl hm;have hn:a^^^m ∉ insert a U:=fun h=>hf (sub_C _ _ (by simpa using h));have hmin:=hu.min hl hm;have hxx:∀ c:ℕ,c^^^m^^^m=c:=fun c=>by simp
   have hc':2 ≤ (insert (a^^^m) U).card:=by
     have h1:=Finset.card_insert_le a U;rw[Finset.card_insert_of_notMem (fun h=>hn (by simp[h]))];omega
   generalize hS1:insert (a^^^m) U=S1 at *
   have hnS1:a^^^m ∈ S1:=by rw[← hS1];simp
   have hst:=phi_start hu hn;have dbl:∀ {c k2 t2 S2},Un m c S1 S2->Live R m T k2 t2 S2->k=k2+1->c≠a^^^m/\c^^^m≠a^^^m:=by
     intro c k2 t2 S2 h2 hl2 hk
     constructor
     · rintro rfl
       have hsub:=h2.sub.2;rw[hxx]at hsub;apply hm (k2+1) (by omega)
       refine .un (a:=a) (sub_C _ _ (by simp)) (hl2.sol.mono le_rfl fun x hx=>?_)
       have h3:=hsub hx;have h4:x ∈ insert a (insert (a^^^m) U):=by rw[hS1];exact h3
       simp at h4
       rcases h4 with rfl|rfl|h4
       · exact Or.inr (sub_C _ _ (by simp))
       · exact Or.inl rfl
       · exact Or.inr (sub_C _ _ (by simp[h4]))
     · intro e
       exact h2.fresh hl2 (by rw[← hk];exact hmin.2) (sub_C _ _ (by rw[e];simpa using hnS1))
   rcases ih k (by omega) t S1 hmin hc' with
     ⟨k0,d,x,y,S2,rfl,hb,hl2⟩|⟨k0,t0,c,d,y,S2,S3,rfl,rfl,h1,hb,hl2⟩ |
     ⟨k0,t0,c,c',d,S2,S3,S4,rfl,rfl,h1,hne,h2,hb,hl2⟩
   · by_cases hx:x=a^^^m
     · subst hx;exact Or.inr (Or.inl ⟨k0,t,a,d,y,S1,S2,rfl,rfl,hu,hb,hl2⟩)
     by_cases hy:y=a^^^m
     · subst hy;exact Or.inr (Or.inl ⟨k0,t,a,d,x,S1,S2,rfl,rfl,hu,hb.symm,hl2⟩)
     have hg:op d x y≠a^^^m:=fun e=>hb.fresh hl2 hmin.2 (sub_C _ _ (by rw[e];simpa using hnS1))
     refine Or.inl ⟨k0+1,d,x,y,phi a (a^^^m) S2,rfl,?_,?_⟩
     · rw[← hst];exact phi_bi hb hx hy hg
     · exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
   · have hb1:=hb.live hl2
     obtain⟨n1,n2⟩:=dbl h1 hb1 rfl;have hm2:=h1.min hb1 hmin.2
     by_cases hy:y=a^^^m
     · subst hy
       exact Or.inr (Or.inr ⟨k0,t0,a,c,d,S1,S2,S3,rfl,rfl,hu,n1,h1,hb.symm,hl2⟩)
     have hk2:=un_keep h1 hnS1 n1;have hg:op d (c^^^m) y≠a^^^m:=fun e=>hb.fresh hl2 hm2.2 (sub_C _ _ (by rw[e];simpa using hk2))
     refine Or.inr (Or.inl ⟨k0+1,t0+1,c,d,y,phi a (a^^^m) S2,phi a (a^^^m) S3,rfl,rfl,?_,phi_bi hb n2 hy hg,?_⟩)
     · rw[← hst];exact phi_un h1 n1 n2
     · exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
   · have hb1:=hb.live hl2
     have hb2:=h2.live hb1;obtain⟨n1,n2⟩:=dbl h1 hb2 rfl;have hm2:=h1.min hb2 hmin.2;have hk2:=un_keep h1 hnS1 n1;have hm3:=h2.min hb1 hm2.2;have n3:c'≠a^^^m:=by
       rintro rfl
       have hsub:=h2.sub.2;rw[hxx]at hsub;obtain⟨hcS,hsub1⟩:=h1.sub;have hcS':c ∈ insert a U:=by
         have:c ∈ insert (a^^^m) U:=by rw[hS1];exact hcS
         simp at this ⊢;exact Or.inr (this.resolve_left n1)
       apply hm (k0+1+1+1) (by omega)
       refine .un (a:=a) (sub_C _ _ (by simp)) (.un (a:=c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.sol.mono le_rfl fun x hx=>?_))
       have h3:x=a\/x=c^^^m\/x ∈ S1:=by
         have:=hsub hx;simp at this
         rcases this with h|h
         · exact Or.inl h
         · have:=hsub1 h;simp at this;exact Or.inr this
       rcases h3 with rfl|rfl|h3
       · exact Or.inr (Or.inr (sub_C _ _ (by simp)))
       · exact Or.inl rfl
       · rw[← hS1]at h3;simp at h3
         rcases h3 with rfl|h3
         · exact Or.inr (Or.inl rfl)
         · exact Or.inr (Or.inr (sub_C _ _ (by simp[h3])))
     have n4:c'^^^m≠a^^^m:=fun e=>h2.fresh hb1 hm2.2 (sub_C _ _ (by rw[e];simpa using hk2));have hk3:=un_keep h2 hk2 n3;have hg:op d (c^^^m) (c'^^^m)≠a^^^m:=fun e=>hb.fresh hl2 hm3.2 (sub_C _ _ (by rw[e];simpa using hk3))
     refine Or.inr (Or.inr ⟨k0+1,t0+1,c,c',d,phi a (a^^^m) S2,phi a (a^^^m) S3,phi a (a^^^m) S4,rfl,rfl,?_,hne,
       phi_un h2 n3 n4,phi_bi hb n2 n4 hg,?_⟩)
     · rw[← hst];exact phi_un h1 n1 n2
     · exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
lemma and_op (d:Bool) (a b n:ℕ):op d a b&&&n=op d (a&&&n) (b&&&n):=by
 apply Nat.eq_of_testBit_eq;intro i
 cases d<;>simp[op_bit]<;>grind
lemma and_neg {m n:ℕ} (hn:n&&&m=n) (a:ℕ):(a^^^m)&&&n=(a&&&n)^^^n:=by
 apply Nat.eq_of_testBit_eq;intro i
 have:=congrArg (fun x=>x.testBit i) hn
 simp at this ⊢
 grind
abbrev Cst (n x:ℕ):Prop:=x&&&n=0\/x&&&n=n
def Im (n:ℕ) (S:Finset ℕ):Set ℕ:=(fun x=>x&&&n) '' (S:Set ℕ)
lemma Im_mem {n x:ℕ} {S:Finset ℕ} (h:x ∈ S):x&&&n ∈ C n (Im n S):=Or.inl ⟨x,by simpa using h,rfl⟩
lemma Cst_mem {n x:ℕ} {S:Set ℕ} (h:Cst n x):x&&&n ∈ C n S:=by
 rcases h with h|h<;>simp[C,h]
lemma Cst_neg {m n a:ℕ} (hn:n&&&m=n):Cst n (a^^^m)<->Cst n a:=by
 unfold Cst;rw[and_neg hn]
 constructor
 · rintro (h|h)
   · right;have:=congrArg (·^^^n) h;simpa using this
   · left;have:=congrArg (·^^^n) h;simpa using this
 · rintro (h|h)<;>simp[h]
lemma op_cst {n a b:ℕ} (d:Bool) (ha:Cst n a) :
   op d a b&&&n=0\/op d a b&&&n=n\/op d a b&&&n=b&&&n:=by
 rw[and_op]
 rcases ha with h|h<;>rw[h]<;>cases d
 · left;simp[op]
 · right;right;simp[op]
 · right;right;apply Nat.eq_of_testBit_eq;intro i;simp[op]
 · right;left;apply Nat.eq_of_testBit_eq;intro i;simp[op]
lemma op_cst2 {n a b:ℕ} (d:Bool) (ha:Cst n a) (hb:Cst n b):Cst n (op d a b):=by
 rcases op_cst (b:=b) d ha with h|h|h
 · exact Or.inl h
 · exact Or.inr h
 · unfold Cst at hb ⊢;rw[h];exact hb
lemma op_cst_mem {n a b:ℕ} {S:Finset ℕ} (d:Bool) (h:Cst n a\/Cst n b) (ha:a ∈ S) (hb:b ∈ S) :
   op d a b&&&n ∈ C n (Im n S):=by
 rcases h with h|h
 · rcases op_cst (b:=b) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact Im_mem hb
 · rw[op_comm]
   rcases op_cst (b:=a) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact Im_mem ha
lemma C_Im_sub {n g:ℕ} {S S':Finset ℕ} {Q:Set ℕ} (h:S' ⊆ insert g S) (hg:g&&&n ∈ Q)
   (hQ:C n (Im n S) ⊆ Q):C n (Im n S') ⊆ Q:=by
 rintro x (⟨y,hy,rfl⟩|hx)
 · have:=h hy;simp at this
   rcases this with rfl|h'
   · exact hg
   · exact hQ (Im_mem h')
 · exact hQ (Or.inr hx)
section proj
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.im {a q:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))) :
   Sol Z0 n (T&&&n) (q+1) (C n (Im n S)):=by
 obtain⟨ha,hsub⟩:=h.sub
 refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
 rw[and_neg hn];exact Or.inl rfl
omit hn in
lemma Bi.im {a b q:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))) :
   Sol Z0 n (T&&&n) (q+1) (C n (Im n S)):=by
 obtain⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
 rw[and_op];exact Or.inl rfl
lemma Un.kill {a q:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hc:Cst n a) (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))) :
   Sol Z0 n (T&&&n) q (C n (Im n S)) :=
 hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hc:Cst n a\/Cst n b)
   (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))):Sol Z0 n (T&&&n) q (C n (Im n S)) :=
 hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0:T&&&n≠0) (hT1:T&&&n≠n) {k t:ℕ} {S:Finset ℕ} (h:Min R m T k t S) :
   ∃ q,q+(S.filter (Cst n)).card ≤ k/\Sol Z0 n (T&&&n) q (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
   refine⟨0,?_,.done (Im_mem (by simp))⟩
   rw[Finset.filter_eq_empty_iff.2];· simp
   intro x hx;simp at hx;subst hx
   rintro (h|h);exacts [hT0 h,hT1 h]
 | @un k t a U hl ih =>
   have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2;have h1:(U.filter (Cst n)).card ≤ ((insert (a^^^m) U).filter (Cst n)).card :=
     Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
   by_cases hc:Cst n a
   · refine⟨q,?_,hu.kill hn hc hs⟩
     rw[Finset.filter_insert,ite_eq_left hc]
     have:=Finset.card_insert_le a (U.filter (Cst n));omega
   · refine⟨q+1,?_,hu.im hn hs⟩
     rw[Finset.filter_insert,ite_eq_right hc];omega
 | @bi k t d a b U hab hal hl ih =>
   have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp[h]));have h1:(U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
     Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
   have ca:=Finset.card_insert_le a (U.filter (Cst n));have cb:=Finset.card_insert_le b (U.filter (Cst n))
   by_cases hca:Cst n a
   · refine⟨q,?_,hu.kill (Or.inl hca) hs⟩
     rw[Finset.filter_insert,ite_eq_left hca,Finset.filter_insert]
     by_cases hcb:Cst n b
     · rw[ite_eq_left hcb]
       rw[Finset.filter_insert,ite_eq_left (op_cst2 d hca hcb),Finset.card_insert_of_notMem (by simp[hf])]at hq
       have:=Finset.card_insert_le a (insert b (U.filter (Cst n)));omega
     · rw[ite_eq_right hcb];omega
   · rw[Finset.filter_insert,ite_eq_right hca,Finset.filter_insert]
     by_cases hcb:Cst n b
     · refine⟨q,?_,hu.kill (Or.inr hcb) hs⟩
       rw[ite_eq_left hcb];omega
     · refine⟨q+1,?_,hu.im hs⟩
       rw[ite_eq_right hcb];omega
end proj
lemma Min.proper {m T k t:ℕ} (hT:T&&&m=T) (hT0:T≠0) (hT1:T≠m) {S:Finset ℕ} (hS:∀ x ∈ S,x&&&m=x)
   (h:Min R m T k t S):0 ∉ S/\m ∉ S:=by
 obtain⟨q,hq,hs⟩:=h.const (n:=m) (by simp) (by rwa[hT]) (by rwa[hT]);have hi:Im m S=(S:Set ℕ):=by
   ext x;constructor
   · rintro⟨y,hy,rfl⟩;have:=hS y hy;simp only;rw[this];exact hy
   · intro hx;exact⟨x,hx,hS x hx⟩
 rw[hi,hT]at hs;have key:∀ x ∈ S,¬ Cst m x:=by
   intro x hx hc
   have:0 < (S.filter (Cst m)).card:=Finset.card_pos.2 ⟨x,by simp[hx,hc]⟩
   exact h.2 q (by omega) hs
 exact⟨fun h0=>key 0 h0 (Or.inl (by simp)),fun h1=>key m h1 (Or.inr (by simp))⟩
def sepb (N:ℕ) (d:Bool) (w i:ℕ):Bool :=
 bif d then xor (w.testBit i) (w.testBit (N+i)) else w.testBit i&&!w.testBit (N+i)
def pos' (t:ℕ):Bool:=decide (0 < t)
section cov
variable {N m T i:ℕ} (m1:m.testBit i=true) (m2:m.testBit (N+i)=true)
 (t1:T.testBit i=true) (t2:T.testBit (N+i)=false)
include t1 t2 m1 m2
lemma Live.cov {k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):∃ w ∈ S,sepb N (pos' t) w i=true:=by
 induction h with
 | stop=>exact⟨T,by simp,by simp[sepb,pos',t1,t2]⟩
 | @un k t a U _ ih =>
   obtain⟨w,hw,hs⟩:=ih;have weak:sepb N true w i=true:=by
     revert hs;cases pos' t<;>simp[sepb]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
   simp at hw
   rcases hw with rfl|hw
   · refine⟨a,by simp,?_⟩
     revert weak;simp[sepb,pos',m1,m2]
   · exact⟨w,by simp[hw],by simpa[pos'] using weak⟩
 | @bi k t d a b U _ _ _ ih =>
   obtain⟨w,hw,hs⟩:=ih;simp at hw
   rcases hw with rfl|hw
   · by_cases ha:sepb N (pos' t) a i=true
     · exact⟨a,by simp,ha⟩
     · refine⟨b,by simp,?_⟩
       revert hs ha
       unfold sepb;simp only[op_bit]
       cases pos' t<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
         cases b.testBit (N+i)<;>simp
   · exact⟨w,by simp[hw],hs⟩
end cov
def Uq (N:ℕ) (e:Bool) (S:Finset ℕ) (a i:ℕ):Prop :=
 sepb N e a i=true/\∀ c ∈ S,c≠a->sepb N e c i=false
lemma sepb_weak {N w i:ℕ} (e:Bool) (h:sepb N e w i=true):sepb N true w i=true:=by
 revert h;cases e<;>simp[sepb]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
section rect
variable {N m T:ℕ}
def Lg (N m T i:ℕ):Prop:=m.testBit i=true/\m.testBit (N+i)=true/\T.testBit i=true/\T.testBit (N+i)=false
lemma bi_uq {a b k t c i:ℕ} {d e:Bool} {U:Finset ℕ} (he:e=true\/e=pos' t) (hl:Live R m T k t (insert (op d a b) U))
   (ha:a ∉ U) (hb:b ∉ U) (hi:Lg N m T i)
   (hc:c ∈ insert a (insert b U)) (h:Uq N e (insert a (insert b U)) c i) :
   Uq N e (insert (op d a b) U) (if c=a\/c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2;have hs:sepb N e w i=true:=by
   rcases he with rfl|rfl
   · exact sepb_weak _ hs
   · exact hs
 by_cases hcc:c=a\/c=b
 · rw[ite_eq_left hcc]
   have hU:∀ x ∈ U,sepb N e x i=false:=by
     intro x hx
     refine h.2 x (by simp[hx]) ?_
     rintro rfl
     rcases hcc with rfl|rfl;exacts [ha hx,hb hx]
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,fun x hx hne=>?_⟩
     simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw]at hs;simp at hs
 · rw[ite_eq_right hcc]
   push Not at hcc
   refine⟨h.1,fun x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl|hx
   · have h1:=h.2 a (by simp) (Ne.symm hcc.1)
     have h2:=h.2 b (by simp) (Ne.symm hcc.2)
     revert h1 h2;unfold sepb;simp only[op_bit]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
         cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma un_uq {a c i:ℕ} {U:Finset ℕ} (hi:Lg N m T i) (ha:a ∉ U)
   (hc:c ∈ insert a U) (h:Uq N true (insert a U) c i) :
   Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 have hn:sepb N true (a^^^m) i=sepb N true a i:=by simp[sepb,hi.1,hi.2.1]
 by_cases hcc:c=a
 · rw[ite_eq_left hcc];subst hcc
   refine⟨by rw[hn];exact h.1,fun x hx hne=>?_⟩
   simp at hx;exact h.2 x (by simp[hx.resolve_left hne]) (fun e=>ha (e ▸ hx.resolve_left hne))
 · rw[ite_eq_right hcc]
   refine⟨h.1,fun x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (Ne.symm hcc)
   · exact h.2 x (by simp[hx]) hne
lemma phi_mem {x y g c:ℕ} {U:Finset ℕ} (hc:c ∈ insert x (insert y U)) :
   (if c=x\/c=y then g else c) ∈ insert g U:=by
 split_ifs with h
 · simp
 · simp only[Finset.mem_insert]at hc ⊢;tauto
lemma phi_ne {x y g a b:ℕ} {U:Finset ℕ} (hg:g ∉ U) (ha:a ∈ insert x (insert y U)) (hb:b ∈ insert x (insert y U))
   (hab:a≠b) (h:¬ ((a=x\/a=y)/\(b=x\/b=y))) :
   (if a=x\/a=y then g else a)≠(if b=x\/b=y then g else b):=by
 simp only[Finset.mem_insert]at ha hb
 split_ifs with p q q
 · exact absurd ⟨p,q⟩ h
 · rintro rfl;tauto
 · rintro rfl;tauto
 · exact hab
lemma bi_tight {a b k t:ℕ} {d:Bool} {U:Finset ℕ} (hab:a≠b) (hal:Al R d a b) (hl:Live R m T k t (insert (op d a b) U))
   (hm:∀ q < k+1,¬ Sol Z0 m T q (C m ((insert a (insert b U):Finset ℕ):Set ℕ)))
   (hc:(insert a (insert b U)).card+t=k+2) :
   a ∉ U/\b ∉ U/\op d a b ∉ U/\(insert (op d a b) U).card+t=k+1/\Min R m T k t (insert (op d a b) U):=by
 have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have hf:op d a b ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp[h]));have hmin:=hu.min hl hm;have hs:=hmin.size.1;rw[Finset.card_insert_of_notMem hf]at hs ⊢;have h1:=Finset.card_insert_le a (insert b U);have h2:=Finset.card_insert_le b U;have ha:a ∉ insert b U:=fun h=>by rw[Finset.insert_eq_of_mem h]at hc;omega
 have hb:b ∉ U:=fun h=>by rw[Finset.insert_eq_of_mem h]at hc h1;omega
 exact⟨fun h=>ha (by simp[h]),hb,hf,by omega,hmin⟩
lemma un_tight {a k t:ℕ} {U:Finset ℕ} (hl:Live R m T k t (insert (a^^^m) U))
   (hm:∀ q < k+1,¬ Sol Z0 m T q (C m ((insert a U:Finset ℕ):Set ℕ)))
   (hc:(insert a U).card+(t+1)=k+2) :
   a ∉ U/\a^^^m ∉ U/\(insert (a^^^m) U).card+t=k+1/\Min R m T k t (insert (a^^^m) U):=by
 have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp[h]));have hmin:=hu.min hl hm;have hs:=hmin.size.1;rw[Finset.card_insert_of_notMem hf]at hs ⊢;have h1:=Finset.card_insert_le a U;have ha:a ∉ U:=fun h=>by rw[Finset.insert_eq_of_mem h]at hc;omega
 exact⟨ha,hf,by omega,hmin⟩
lemma rect0 {k:ℕ} {S:Finset ℕ} (hl:Live R m T k 0 S) (hm:∀ q < k,¬ Sol Z0 m T q (C m (S:Set ℕ)))
   (hc:S.card=k+1) {i1 i2 j1 j2:ℕ} (h1:Lg N m T i1) (h2:Lg N m T i2) (h3:Lg N m T j1) (h4:Lg N m T j2) :
   ∀ {a b:ℕ},a ∈ S->b ∈ S->a≠b ->
   (∀ w ∈ S,w.testBit i1=w.testBit i2)->(∀ w ∈ S,w.testBit (N+j1)=w.testBit (N+j2)) ->
   Uq N false S a i1->Uq N false S b i2->Uq N false S a j1->Uq N false S b j2->False:=by
 generalize ht:0=t at hl
 induction hl with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | un=>omega
 | @bi k t d x y U hxy hal hl ih =>
   subst ht;intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',hmin⟩:=bi_tight hxy hal hl hm (by simpa using hc);have tr:∀ {c i},Lg N m T i->c ∈ insert x (insert y U)->Uq N false (insert x (insert y U)) c i ->
       Uq N false (insert (op d x y) U) (if c=x\/c=y then op d x y else c) i :=
     fun hi hc h=>bi_uq (Or.inr (by simp[pos'])) hl hx hy hi hc h
   by_cases hab':(a=x\/a=y)/\(b=x\/b=y)
   · have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4
     rw[ite_eq_left hab'.1]at v1 v3;rw[ite_eq_left hab'.2]at v2 v4;have hop:op d x y=op d a b:=by
       rcases hab' with ⟨rfl|rfl,rfl|rfl⟩
       · exact absurd rfl hab
       · rfl
       · exact op_comm _ _ _
       · exact absurd rfl hab
     rw[hop]at v1 v2 v3 v4;have e1:=r1 b hb;have e2:=r2 b hb;have n1:=u1.2 b hb (Ne.symm hab);have n3:=u3.2 b hb (Ne.symm hab);have s1:=v1.1;have s3:=v3.1;have s2:=u2.1;have s4:=u4.1
     revert e1 e2 n1 n3 s1 s3 s2 s4
     unfold sepb;simp only[op_bit]
     cases d<;>simp<;>grind
   · refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
     · exact phi_mem ha
     · exact phi_mem hb
     · exact phi_ne hg ha hb hab hab'
     · intro w hw;simp at hw
       rcases hw with rfl|hw
       · simp only[op_bit,r1 x (by simp),r1 y (by simp)]
       · exact r1 w (by simp[hw])
     · intro w hw;simp at hw
       rcases hw with rfl|hw
       · simp only[op_bit,r2 x (by simp),r2 y (by simp)]
       · exact r2 w (by simp[hw])
lemma polar {k t:ℕ} {S:Finset ℕ} (hl:Live R m T k t S) (hm:∀ q < k,¬ Sol Z0 m T q (C m (S:Set ℕ)))
   (hc:S.card+t=k+1) {i j:ℕ} (h1:Lg N m T i) (h2:Lg N m T j) :
   ∀ {a:ℕ},a ∈ S->Uq N true S a i->Uq N true S a j->a.testBit i=a.testBit j:=by
 induction hl with
 | stop=>intro a ha _ _;simp at ha;subst ha;rw[h1.2.2.1,h2.2.2.1]
 | @un k t x U hl ih =>
   intro a ha u1 u2;obtain⟨hx,hg,hc',hmin⟩:=un_tight hl hm (by omega)
   have:=ih hmin.2 hc' (a:=if a=x then x^^^m else a) (by split_ifs with h<;>simp at ha ⊢;tauto)
     (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
   split_ifs at this with h
   · subst h;simpa[h1.1,h2.1] using this
   · exact this
 | @bi k t d x y U hxy hal hl ih =>
   intro a ha u1 u2;obtain⟨hx,hy,hg,hc',hmin⟩:=bi_tight hxy hal hl hm (by omega);have v1:=bi_uq (Or.inl rfl) hl hx hy h1 ha u1;have v2:=bi_uq (Or.inl rfl) hl hx hy h2 ha u2
   have:=ih hmin.2 hc' (phi_mem ha) v1 v2
   split_ifs at this v1 v2 with h
   · obtain⟨b,hb,hab,hop⟩:∃ b ∈ insert x (insert y U),b≠a/\op d x y=op d a b:=by
       rcases h with rfl|rfl
       · exact⟨y,by simp,Ne.symm hxy,rfl⟩
       · exact⟨x,by simp,hxy,op_comm _ _ _⟩
     rw[hop]at this v1 v2;have n1:=u1.2 b hb hab;have n2:=u2.2 b hb hab;have s1:=v1.1;have s2:=v2.1;have p1:=u1.1;have p2:=u2.1
     revert this n1 n2 s1 s2 p1 p2
     unfold sepb;simp only[op_bit]
     cases d<;>simp<;>grind
   · exact this
lemma rect1 {k t:ℕ} {S:Finset ℕ} (hl:Live R m T k t S) (hm:∀ q < k,¬ Sol Z0 m T q (C m (S:Set ℕ)))
   (hc:S.card+t=k+1) {i1 i2 j1 j2:ℕ} (h1:Lg N m T i1) (h2:Lg N m T i2) (h3:Lg N m T j1) (h4:Lg N m T j2) :
   ∀ {a b:ℕ},a ∈ S->b ∈ S->a≠b ->
   (∀ w ∈ S,w.testBit i1=w.testBit i2)->(∀ w ∈ S,w.testBit (N+j1)=w.testBit (N+j2)) ->
   Uq N true S a i1->Uq N true S b i2->Uq N true S a j1->Uq N true S b j2->False:=by
 induction hl with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t x U hl ih =>
   intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hg,hc',hmin⟩:=un_tight hl hm (by omega)
   refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
   · split_ifs with h<;>simp at ha ⊢;tauto
   · split_ifs with h<;>simp at hb ⊢;tauto
   · split_ifs with p q q
     · exact absurd (p.trans q.symm) hab
     · intro e;simp at hb;rw[← e]at hb;rcases hb with h|h
       · exact q (by rw[← e,h])
       · exact hg h
     · intro e;simp at ha;rw[e]at ha;rcases ha with h|h
       · exact p (by rw[e,h])
       · exact hg h
     · exact hab
   · intro w hw;simp at hw
     rcases hw with rfl|hw
     · simp[r1 x (by simp),h1.1,h2.1]
     · exact r1 w (by simp[hw])
   · intro w hw;simp at hw
     rcases hw with rfl|hw
     · simp[r2 x (by simp),h3.2.1,h4.2.1]
     · exact r2 w (by simp[hw])
 | @bi k t d x y U hxy hal hl ih =>
   intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',hmin⟩:=bi_tight hxy hal hl hm (by omega);have tr:∀ {c i},Lg N m T i->c ∈ insert x (insert y U)->Uq N true (insert x (insert y U)) c i ->
       Uq N true (insert (op d x y) U) (if c=x\/c=y then op d x y else c) i :=
     fun hi hc h=>bi_uq (Or.inl rfl) hl hx hy hi hc h
   by_cases hab':(a=x\/a=y)/\(b=x\/b=y)
   · have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4
     rw[ite_eq_left hab'.1]at v1 v3;rw[ite_eq_left hab'.2]at v2 v4;have hpol:=polar hl hmin.2 hc' h1 h3 (by simp) v1 v3;have hop:op d x y=op d a b:=by
       rcases hab' with ⟨rfl|rfl,rfl|rfl⟩
       · exact absurd rfl hab
       · rfl
       · exact op_comm _ _ _
       · exact absurd rfl hab
     rw[hop]at v1 v2 v3 v4 hpol;have e1:=r1 a ha;have e2:=r2 a ha;have e1b:=r1 b hb;have e2b:=r2 b hb;have n1:=u1.2 b hb (Ne.symm hab);have n3:=u3.2 b hb (Ne.symm hab);have n2:=u2.2 a ha hab;have n4:=u4.2 a ha hab;have s1:=v1.1;have s3:=v3.1;have s2:=v2.1;have s4:=v4.1;have p1:=u1.1;have p2:=u2.1;have p3:=u3.1;have p4:=u4.1
     revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
     unfold sepb;simp only[op_bit]
     cases d<;>simp<;>grind
   · refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
     · exact phi_mem ha
     · exact phi_mem hb
     · exact phi_ne hg ha hb hab hab'
     · intro w hw;simp at hw
       rcases hw with rfl|hw
       · simp only[op_bit,r1 x (by simp),r1 y (by simp)]
       · exact r1 w (by simp[hw])
     · intro w hw;simp at hw
       rcases hw with rfl|hw
       · simp only[op_bit,r2 x (by simp),r2 y (by simp)]
       · exact r2 w (by simp[hw])
end rect
section chrom
variable {N m T:ℕ}
def Ht (N m T:ℕ) (e:Bool) (S:Finset ℕ) (a b:ℕ):Prop:=∃ i1 i2 j1 j2,Lg N m T i1/\Lg N m T i2/\Lg N m T j1/\Lg N m T j2 /\
 (∀ w ∈ S,w.testBit i1=w.testBit i2)/\(∀ w ∈ S,w.testBit (N+j1)=w.testBit (N+j2)) /\
 Uq N e S a i1/\Uq N e S b i2/\Uq N e S a j1/\Uq N e S b j2/\a.testBit i1=a.testBit j1/\b.testBit i2=b.testBit j2
lemma Ht.symm {e:Bool} {S:Finset ℕ} {a b:ℕ} (h:Ht N m T e S a b):Ht N m T e S b a:=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;exact⟨i2,i1,j2,j1,l2,l1,l4,l3,fun w hw=>(r1 w hw).symm,fun w hw=>(r2 w hw).symm,u2,u1,u4,u3,p2,p1⟩
lemma bi_uq2 {a b k t c i:ℕ} {d e:Bool} {U:Finset ℕ} (he:e=true\/e=pos' t) (hl:Live R m T k t (insert (op d a b) U))
   (hi:Lg N m T i) (hc:c ∈ insert a (insert b U)) (h1:c=a->a ∉ U) (h2:c=b->b ∉ U)
   (h:Uq N e (insert a (insert b U)) c i) :
   Uq N e (insert (op d a b) U) (if c=a\/c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2;have hs:sepb N e w i=true:=by
   rcases he with rfl|rfl
   · exact sepb_weak _ hs
   · exact hs
 by_cases hcc:c=a\/c=b
 · rw[ite_eq_left hcc]
   have hcU:c ∉ U:=by
     rcases hcc with rfl|rfl;exacts [h1 rfl,h2 rfl]
   have hU:∀ x ∈ U,sepb N e x i=false:=by
     intro x hx
     refine h.2 x (by simp[hx]) ?_
     rintro rfl;exact hcU hx
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,fun x hx hne=>?_⟩
     simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw]at hs;simp at hs
 · rw[ite_eq_right hcc]
   push Not at hcc
   refine⟨h.1,fun x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl|hx
   · have h1:=h.2 a (by simp) (Ne.symm hcc.1)
     have h2:=h.2 b (by simp) (Ne.symm hcc.2)
     revert h1 h2;unfold sepb;simp only[op_bit]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
         cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma pol_op {a b i:ℕ} {d e:Bool} (ha:sepb N e a i=true) (hb:sepb N e b i=false) (ho:sepb N e (op d a b) i=true) :
   (op d a b).testBit i=a.testBit i:=by
 revert ha hb ho;unfold sepb;simp only[op_bit]
 cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
   cases b.testBit (N+i)<;>simp
lemma pol_phi {a b c i:ℕ} {d e:Bool} {U:Finset ℕ} (hab:a≠b) (h:Uq N e (insert a (insert b U)) c i)
   (hu:Uq N e (insert (op d a b) U) (if c=a\/c=b then op d a b else c) i) :
   (if c=a\/c=b then op d a b else c).testBit i=c.testBit i:=by
 by_cases hcc:c=a\/c=b
 · rw[ite_eq_left hcc]at hu ⊢
   rcases hcc with rfl|rfl
   · exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
   · rw[op_comm]at hu ⊢
     exact pol_op h.1 (h.2 a (by simp) hab) hu.1
 · rw[ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2:ℕ} {d e:Bool} {U:Finset ℕ} (hab:a≠b) (he:e=true\/e=pos' t) (hl:Live R m T k t (insert (op d a b) U))
   (hc1:c1 ∈ insert a (insert b U)) (hc2:c2 ∈ insert a (insert b U))
   (h1:c1=a->a ∉ U) (h1':c1=b->b ∉ U) (h2:c2=a->a ∉ U) (h2':c2=b->b ∉ U)
   (h:Ht N m T e (insert a (insert b U)) c1 c2) :
   Ht N m T e (insert (op d a b) U) (if c1=a\/c1=b then op d a b else c1) (if c2=a\/c2=b then op d a b else c2):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=bi_uq2 he hl l1 hc1 h1 h1' u1;have v2:=bi_uq2 he hl l2 hc2 h2 h2' u2;have v3:=bi_uq2 he hl l3 hc1 h1 h1' u3;have v4:=bi_uq2 he hl l4 hc2 h2 h2' u4
 refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,v1,v2,v3,v4,?_,?_⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[op_bit,r1 a (by simp),r1 b (by simp)]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[op_bit,r2 a (by simp),r2 b (by simp)]
   · exact r2 w (by simp[hw])
 · rw[pol_phi hab u1 v1,pol_phi hab u3 v3,p1]
 · rw[pol_phi hab u2 v2,pol_phi hab u4 v4,p2]
lemma ht_merge {a b k t:ℕ} {d e:Bool} {U:Finset ℕ} (hab:a≠b) (he:e=true\/e=pos' t) (hl:Live R m T k t (insert (op d a b) U))
   (ha:a ∉ U) (hb:b ∉ U) (h:Ht N m T e (insert a (insert b U)) a b):False:=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=(bi_uq2 he hl l1 (by simp) (fun _=>ha) (fun _=>hb) u1).1;have v2:=(bi_uq2 he hl l2 (by simp) (fun _=>ha) (fun _=>hb) u2).1;have v3:=(bi_uq2 he hl l3 (by simp) (fun _=>ha) (fun _=>hb) u3).1;have v4:=(bi_uq2 he hl l4 (by simp) (fun _=>ha) (fun _=>hb) u4).1;simp only[true_or,or_true,if_true]at v1 v2 v3 v4;have e1:=r1 a (by simp);have e2:=r2 a (by simp);have e1b:=r1 b (by simp);have e2b:=r2 b (by simp);have n1:=u1.2 b (by simp) (Ne.symm hab);have n3:=u3.2 b (by simp) (Ne.symm hab);have n2:=u2.2 a (by simp) hab;have n4:=u4.2 a (by simp) hab;have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1
 revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
 unfold sepb;simp only[op_bit]
 cases e<;>cases d<;>simp<;>grind
lemma un_uq2 {a c i:ℕ} {U:Finset ℕ} (hi:Lg N m T i) (h1:c=a->a ∉ U) (hc:c ∈ insert a U) (h:Uq N true (insert a U) c i) :
   Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 by_cases hca:c=a
 · exact un_uq hi (h1 hca) hc h
 · rw[ite_eq_right hca]
   have hn:sepb N true (a^^^m) i=sepb N true a i:=by simp[sepb,hi.1,hi.2.1]
   refine⟨h.1,fun x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (Ne.symm hca)
   · exact h.2 x (by simp[hx]) hne
lemma ht_un {a c1 c2:ℕ} {U:Finset ℕ} (hc1:c1 ∈ insert a U) (hc2:c2 ∈ insert a U) (h1:c1=a->a ∉ U) (h2:c2=a->a ∉ U)
   (h:Ht N m T true (insert a U) c1 c2) :
   Ht N m T true (insert (a^^^m) U) (if c1=a then a^^^m else c1) (if c2=a then a^^^m else c2):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have pp:∀ {c i j:ℕ},m.testBit i=true->m.testBit j=true->c.testBit i=c.testBit j ->
     (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:=by
   intro c i j m1 m2 p
   split_ifs with h
   · subst h;simp[m1,m2,p]
   · exact p
 refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,un_uq2 l1 h1 hc1 u1,un_uq2 l2 h2 hc2 u2,un_uq2 l3 h1 hc1 u3,un_uq2 l4 h2 hc2 u4,
   pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r1 a (by simp),l1.1,l2.1]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r2 a (by simp),l3.2.1,l4.2.1]
   · exact r2 w (by simp[hw])
lemma chrom {e:Bool} {k t:ℕ} {S:Finset ℕ} (hl:Live R m T k t S) (hm:∀ q < k,¬ Sol Z0 m T q (C m (S:Set ℕ)))
   (he:e=true\/t=0) :
   ∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k+1/\(∀ a ∈ S,f a ≤ x)/\∀ a ∈ S,∀ b ∈ S,a≠b->Ht N m T e S a b->f a≠f b:=by
 induction hl with
 | stop =>
   refine⟨0,fun _=>0,by simp,by simp,?_⟩
   intro a ha b hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U hl ih =>
   have he1:e=true:=he.resolve_right (by omega);subst he1;have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp[h]));have hmin:=hu.min hl hm;obtain⟨x,f,hx,hfx,hc⟩:=ih hmin.2 (Or.inl rfl);rw[Finset.card_insert_of_notMem hf]at hx;have sm:∀ {i1 i2:ℕ},m.testBit i1=true->m.testBit i2=true->(∀ w ∈ insert a U,w.testBit i1=w.testBit i2) ->
       ∀ w ∈ insert (a^^^m) U,w.testBit i1=w.testBit i2:=by
     intro i1 i2 m1 m2 r w hw;simp at hw
     rcases hw with rfl|hw
     · simp[r a (by simp),m1,m2]
     · exact r w (by simp[hw])
   by_cases ha:a ∈ U
   · have eS:insert a U=U:=Finset.insert_eq_of_mem ha
     refine⟨x+1,fun c=>if c=a then x+1 else f c,by rw[eS];omega,?_,?_⟩
     · intro c hcS
       rw[eS]at hcS
       by_cases hca:c=a
       · simp[hca]
       · simp only[hca,if_false]
         have:=hfx c (by simp[hcS]);omega
     · intro c1 h1 c2 h2 h12 hh
       rw[eS]at h1 h2
       by_cases q1:c1=a
       · have q2:c2≠a:=fun e=>h12 (q1.trans e.symm)
         have:=hfx c2 (by simp[h2])
         simp only[q1,q2,if_true,if_false];omega
       · by_cases q2:c2=a
         · have:=hfx c1 (by simp[h1])
           simp only[q1,q2,if_true,if_false];omega
         · simp only[q1,q2,if_false]
           refine hc c1 (by simp[h1]) c2 (by simp[h2]) h12 ?_
           obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hh;have tr:∀ {c i:ℕ},c≠a->Lg N m T i->Uq N true (insert a U) c i->Uq N true (insert (a^^^m) U) c i:=by
             intro c i hca hi h
             refine⟨h.1,fun y hy hne=>?_⟩
             simp at hy
             rcases hy with rfl|hy
             · have hn:sepb N true (a^^^m) i=sepb N true a i:=by simp[sepb,hi.1,hi.2.1]
               rw[hn];exact h.2 a (by simp) (Ne.symm hca)
             · exact h.2 y (by simp[hy]) hne
           exact⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,tr q1 l1 u1,tr q2 l2 u2,tr q1 l3 u3,tr q2 l4 u4,p1,p2⟩
   · rw[Finset.card_insert_of_notMem ha]
     have mem:∀ {c:ℕ},c ∈ insert a U->(if c=a then a^^^m else c) ∈ insert (a^^^m) U:=by
       intro c hcS;split_ifs with h<;>simp at hcS ⊢;tauto
     refine⟨x,fun c=>f (if c=a then a^^^m else c),by omega,fun c hcS=>hfx _ (mem hcS),?_⟩
     intro c1 h1 c2 h2 h12 hh
     refine hc _ (mem h1) _ (mem h2) ?_ ?_
     · split_ifs with p q q
       · exact absurd (p.trans q.symm) h12
       · intro e;simp at h2;rw[← e]at h2;rcases h2 with h|h
         · exact q (by rw[← e,h])
         · exact hf h
       · intro e;simp at h1;rw[e]at h1;rcases h1 with h|h
         · exact p (by rw[e,h])
         · exact hf h
       · exact h12
     · obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hh
       have pp:∀ {c i j:ℕ},m.testBit i=true->m.testBit j=true->c.testBit i=c.testBit j ->
           (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:=by
         intro c i j m1 m2 p
         split_ifs with h
         · subst h;simp[m1,m2,p]
         · exact p
       exact⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,un_uq l1 ha h1 u1,un_uq l2 ha h2 u2,un_uq l3 ha h1 u3,un_uq l4 ha h2 u4,
         pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 | @bi k t d a b U hab hal hl ih =>
   have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have hfS:op d a b ∉ insert a (insert b U):=fun h=>hu.fresh hl hm (sub_C _ _ (by simpa using h));have hf:op d a b ∉ U:=fun h=>hfS (by simp[h]);have hmin:=hu.min hl hm;have he2:e=true\/e=pos' t:=by
     rcases he with h|h
     · exact Or.inl h
     · subst h;cases e<;>simp[pos']
   obtain⟨x,f,hx,hfx,hc⟩:=ih hmin.2 he;rw[Finset.card_insert_of_notMem hf]at hx;have mem:∀ {c:ℕ},c ∈ insert a (insert b U)->(if c=a\/c=b then op d a b else c) ∈ insert (op d a b) U:=fun h=>phi_mem h
   by_cases ha:a ∈ U
   · by_cases hb:b ∈ U
     · have eS:insert a (insert b U)=U:=by rw[Finset.insert_eq_of_mem hb,Finset.insert_eq_of_mem ha]
       refine⟨x+2,fun c=>if c=a then x+2 else if c=b then x+1 else f c,by rw[eS];omega,?_,?_⟩
       · intro c hcS
         rw[eS]at hcS
         have:=hfx c (by simp[hcS])
         dsimp only;split_ifs<;>omega
       · intro c1 h1 c2 h2 h12 hh
         have k1:=h1;have k2:=h2;rw[eS]at h1 h2;have f1:=hfx c1 (by simp[h1]);have f2:=hfx c2 (by simp[h2])
         by_cases q1:c1=a
         · have q2:c2≠a:=fun e=>h12 (q1.trans e.symm)
           simp only[q1,q2,if_true,if_false];split_ifs<;>omega
         · by_cases q2:c2=a
           · simp only[q1,q2,if_true,if_false];split_ifs<;>omega
           · by_cases q3:c1=b
             · have q4:c2≠b:=fun e=>h12 (q3.trans e.symm)
               simp only[q1,q2,q3,q4,if_true,if_false];rw[if_neg (Ne.symm hab)];omega
             · by_cases q4:c2=b
               · simp only[q1,q2,q3,q4,if_true,if_false];rw[if_neg (Ne.symm hab)];omega
               · simp only[q1,q2,q3,q4,if_false]
                 have:=ht_bi hab he2 hl k1 k2 (fun e=>absurd e q1) (fun e=>absurd e q3) (fun e=>absurd e q2) (fun e=>absurd e q4) hh
                 simp only[q1,q2,q3,q4,or_self,if_false]at this;exact hc c1 (by simp[h1]) c2 (by simp[h2]) h12 this
     · have eS:insert a (insert b U)=insert b U:=Finset.insert_eq_of_mem (by simp[ha])
       refine⟨x+1,fun c=>if c=a then x+1 else f (if c=a\/c=b then op d a b else c),?_,?_,?_⟩
       · rw[eS,Finset.card_insert_of_notMem hb];omega
       · intro c hcS
         have:=hfx _ (mem hcS)
         dsimp only;by_cases hca:c=a
         · simp[hca]
         · simp only[hca,if_false,false_or]at this ⊢;omega
       · intro c1 h1 c2 h2 h12 hh
         have f1:=hfx _ (mem h1);have f2:=hfx _ (mem h2)
         by_cases q1:c1=a
         · have q2:c2≠a:=fun e=>h12 (q1.trans e.symm)
           simp only[q1,q2,if_true,if_false,false_or]at f2 ⊢;omega
         · by_cases q2:c2=a
           · simp only[q1,q2,if_true,if_false,false_or]at f1 ⊢;omega
           · have:=ht_bi hab he2 hl h1 h2 (fun e=>absurd e q1) (fun _=>hb) (fun e=>absurd e q2) (fun _=>hb) hh
             simp only[q1,q2,if_false,false_or]at this f1 f2 ⊢
             refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ this
             have h1':c1=b\/c1 ∈ U:=by simp at h1;tauto
             have h2':c2=b\/c2 ∈ U:=by simp at h2;tauto
             split_ifs with p q q
             · exact absurd (p.trans q.symm) h12
             · intro e;exact hf (e ▸ h2'.resolve_left q)
             · intro e;exact hf (e ▸ h1'.resolve_left p)
             · exact h12
   · by_cases hb:b ∈ U
     · have eS:insert a (insert b U)=insert a U:=by rw[Finset.insert_eq_of_mem hb]
       refine⟨x+1,fun c=>if c=b then x+1 else f (if c=a\/c=b then op d a b else c),?_,?_,?_⟩
       · rw[eS,Finset.card_insert_of_notMem ha];omega
       · intro c hcS
         have:=hfx _ (mem hcS)
         dsimp only;by_cases hca:c=b
         · simp[hca]
         · simp only[hca,if_false,or_false]at this ⊢;omega
       · intro c1 h1 c2 h2 h12 hh
         have f1:=hfx _ (mem h1);have f2:=hfx _ (mem h2)
         by_cases q1:c1=b
         · have q2:c2≠b:=fun e=>h12 (q1.trans e.symm)
           simp only[q1,q2,if_true,if_false,or_false]at f2 ⊢;omega
         · by_cases q2:c2=b
           · simp only[q1,q2,if_true,if_false,or_false]at f1 ⊢;omega
           · have:=ht_bi hab he2 hl h1 h2 (fun _=>ha) (fun e=>absurd e q1) (fun _=>ha) (fun e=>absurd e q2) hh
             simp only[q1,q2,if_false,or_false]at this f1 f2 ⊢
             refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ this
             have h1':c1=a\/c1 ∈ U:=by simp at h1;tauto
             have h2':c2=a\/c2 ∈ U:=by simp at h2;tauto
             split_ifs with p q q
             · exact absurd (p.trans q.symm) h12
             · intro e;exact hf (e ▸ h2'.resolve_left q)
             · intro e;exact hf (e ▸ h1'.resolve_left p)
             · exact h12
     · refine⟨x,fun c=>f (if c=a\/c=b then op d a b else c),?_,fun c hcS=>hfx _ (mem hcS),?_⟩
       · rw[Finset.card_insert_of_notMem (by simp[hab,ha]),Finset.card_insert_of_notMem hb];omega
       · intro c1 h1 c2 h2 h12 hh
         by_cases hab':(c1=a\/c1=b)/\(c2=a\/c2=b)
         · exfalso
           have:Ht N m T e (insert a (insert b U)) a b:=by
             rcases hab' with ⟨rfl|rfl,rfl|rfl⟩
             · exact absurd rfl h12
             · exact hh
             · exact hh.symm
             · exact absurd rfl h12
           exact ht_merge hab he2 hl ha hb this
         · exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
             (ht_bi hab he2 hl h1 h2 (fun _=>ha) (fun _=>hb) (fun _=>ha) (fun _=>hb) hh)
end chrom
structure W where
 s:Nat
 a:Nat
 b:Nat
 c:Nat
 r:Nat
structure X where
 w:W
 s:Nat
 q:Nat
 u:Nat
structure Cm where
 a:List Nat
 b:List Nat
def NN:Nat:=907
def AA:Nat:=0x3fffff7ffffefbfffff7ffffef7ffffefffffdf7ffffefffffddfffffbefffffbefb7def7fffad6b5bffeabffedfff5b5fff7ffdabffed6d5fff56fffb7ffdb6b7ffd6d7ffdfff6d5afffb7ffd6d7ffdfff0000000000000000000000000000000000000000000000000000000000000000
def HX:Nat:=0x5294a4001540012000a4a000800254001292a000a900048002494800292800200092a5000480029280020000000000000000000000000000000000000000000000000000000000000000000
def HY:Nat:=0x40000080000104000008000010800001000002080000100000220000041000004104821080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable section core
def st (n:Nat) (f:Nat->Bool):Bool:=Nat.rec (motive:=fun _=>Bool) (f 0) (fun m _=>f m) (Nat.succ n)
def sp (d:Bool) (l s:Nat):Nat :=
 Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive:=fun _=>Nat) (Nat.land s l) l d)
def cov (d:Bool) (l:Nat) (v:List W):Nat :=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ ih=>Nat.lor (sp d l w.s) ih) v
def twice (d:Bool) (l:Nat) (v:List W):Nat :=
 List.rec (motive:=fun _=>Nat) 0 (fun w t ih=>Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e:Nat):Bool:=(Bool.rec (motive:=fun _=>Bool) ((Bool.rec (motive:=fun _=>Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f:Nat) (m:List Nat):Bool:=(List.rec (motive:=fun _=>Bool) (false) (fun e _ ih=>(Bool.rec (motive:=fun _=>Bool) (ih) (true) (hit f e))) (m))
def flag (d:Bool) (l o:Nat) (w:W):Nat:=Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d:Bool) (l o:Nat) (v:List W):List Nat->Bool :=
 List.rec (motive:=fun _=>List Nat->Bool) (fun _=>false)
   (fun w _ ih m=>(Bool.rec (motive:=fun _=>Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y:List Nat):List Nat:=List.rec (motive:=fun _=>List Nat) y (fun e _ ih=>e :: ih) x
def join (k:List Cm->Bool) (f:Nat) (cs:List Cm):List Nat->List Nat->List Cm->Bool :=
 List.rec (motive:=fun _=>List Nat->List Nat->List Cm->Bool) (fun S O R=>k (⟨S,O⟩ :: R))
   (fun c _ ih S O R=>Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
     (Bool.rec (motive:=fun _=>Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (l o:Nat) (v:List W):List Cm->Bool :=
 List.rec (motive:=fun _=>List Cm->Bool) (fun _=>false)
   (fun w _ ih cs=>(fun f=>join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m:List Nat):Bool:=List.rec (motive:=fun _=>Bool) false (fun f t ih=>Bool.rec (motive:=fun _=>Bool) ih true (hits f t)) m
def rmF (f:Nat) (m:List Nat):List Nat :=
 List.rec (motive:=fun _=>List Nat) [] (fun e t ih=>Bool.rec (motive:=fun _=>List Nat) (e :: ih) t (hit f e)) m
def star (m:List Nat):Bool:=List.rec (motive:=fun _=>Bool) true (fun f t ih=>Bool.rec (motive:=fun _=>Bool) ih
 (Bool.rec (motive:=fun _=>Bool) true (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (l o:Nat) (v:List W):(List Nat->Bool)->Bool :=
 List.rec (motive:=fun _=>(List Nat->Bool)->Bool) (fun k=>k []) (fun w _ ih k=>(fun f=>ih (fun r=>k (f :: r))) (flag false l o w)) v
def mkX (d:Bool) (l o:Nat) (v:List W):List X :=
 List.rec (motive:=fun _=>List X) [] (fun w _ ih=>⟨w,w.s,Nat.shiftRight w.s NN,Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y:Nat) (v:List W):(List W->Bool)->Bool :=
 List.rec (motive:=fun _=>(List W->Bool)->Bool) (fun h=>h []) (fun w _ ih h=>Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih (fun r=>h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o:W) (v:List W):(List W->Bool)->Bool :=
 List.rec (motive:=fun _=>(List W->Bool)->Bool) (fun h=>h [o]) (fun w t ih h=>Bool.rec (motive:=fun _=>Bool) (ih (fun r=>h (w :: r))) (Bool.rec (motive:=fun _=>Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f:Nat->List W->Bool) (g:Nat) (mk:(List W->Bool)->Bool) (z:Nat):Bool :=
 Bool.rec (motive:=fun _=>Bool) false (st z (fun z=>mk (f z))) (Nat.beq (Nat.land z g) g)
def put (m s x y:Nat) (v:List W) (h:List W->Bool):Bool :=
 (st (s) (fun s=>(Bool.rec (motive:=fun _=>Bool) ((Bool.rec (motive:=fun _=>Bool) ((st (x) (fun x1=>(st (y) (fun y1=>(st (Nat.lor x y) (fun w=>ins ⟨s,x1,y1,w,0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c:((List W->Bool)->Bool)->Nat->Bool) (e n z x y a c':Nat) (oa oc:Bool) (mk:(List W->Bool)->Bool):Bool :=
 (Bool.rec (motive:=fun _=>Bool) ((Bool.rec (motive:=fun _=>Bool) ((Bool.rec (motive:=fun _=>Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive:=fun _=>Bool) (false) ((Bool.rec (motive:=fun _=>Bool) ((Bool.rec (motive:=fun _=>Bool) (false) (c (fun h=>mk (fun r=>rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive:=fun _=>Bool) (false) (c (fun h=>mk (fun r=>rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive:=fun _=>Bool) (false) ((Bool.rec (motive:=fun _=>Bool) (false) (c (fun h=>mk (fun r=>rm a c' r h)) z) (oc))) (oa))))
def mid (f:Nat->List W->Bool) (m g e n z:Nat) (v:List W) (a c:W) (da dc s x y:Nat):Bool :=
 (Bool.rec (motive:=fun _=>Bool) (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z=>kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
def f0 (h:W->W->Nat->Nat->Nat->Nat->Nat->Bool) (a c:W) (da dc s x y:Nat):Bool :=
 (Bool.rec (motive:=fun _=>Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
def f1 (h:W->W->Nat->Nat->Nat->Nat->Nat->Bool) (a c:W) (da dc s x y:Nat):Bool :=
 (Bool.rec (motive:=fun _=>Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.mul da dc) 0))
def f2 (h:W->W->Nat->Nat->Nat->Nat->Nat->Bool) (a c:W) (da dc s x y:Nat):Bool:=h a c da dc s x y
def pair (h:W->W->Nat->Nat->Nat->Nat->Nat->Bool) (a c:X):Bool :=
 X.rec (motive:=fun _=>Bool) (fun a s q u=>X.rec (motive:=fun _=>Bool) (fun c s' q' u'=>(Bool.rec (motive:=fun _=>Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p:X->Bool) (xs:List X):Bool:=(List.rec (motive:=fun _=>Bool) (false) (fun c _ jh=>(Bool.rec (motive:=fun _=>Bool) (jh) (true) (p c))) (xs))
def pairs (h:X->X->Bool) (xs:List X):Bool :=
 (List.rec (motive:=fun _=>Bool) (false) (fun a r ih=>(Bool.rec (motive:=fun _=>Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q:Nat) (h:X->X->Bool) (xs:List X):Bool :=
 scan (fun a=>(Bool.rec (motive:=fun _=>Bool) (false) (scan (fun c=>(Bool.rec (motive:=fun _=>Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q':Nat) (h:X->X->Bool) (xs:List X):Bool :=
 scan (fun a=>(Bool.rec (motive:=fun _=>Bool) (false) (scan (fun c=>(Bool.rec (motive:=fun _=>Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs:List X):List X:=List.rec (motive:=fun _=>List X) [] (fun a _ ih=>Bool.rec (motive:=fun _=>List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs:List X):List X:=List.rec (motive:=fun _=>List X) [] (fun a _ ih=>Bool.rec (motive:=fun _=>List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h:X->X->Bool) (xs:List X):Bool :=
 Bool.rec (motive:=fun _=>Bool) (scan (fun a=>scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h:X->X->Bool) (xs:List X):Bool:=pairs h (fs xs)
def nots (f:Nat->Nat->List W->Bool) (m g e n z q:Nat) (v r:List W):Bool :=
 (List.rec (motive:=fun _=>Bool) (false) (fun a _ ih=>(Bool.rec (motive:=fun _=>Bool) (ih) (true) ((Bool.rec (motive:=fun _=>Bool) ((st (Nat.xor a.s m) (fun s=>(st (Nat.sub z a.c) (fun z=>ins ⟨s,a.b,a.a,a.c,0⟩ v (fun v=>(Bool.rec (motive:=fun _=>Bool) ((Bool.rec (motive:=fun _=>Bool) (false) (child (f s) g (fun h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive:=fun _=>Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def pos (t:Nat):Bool:=Nat.rec (motive:=fun _=>Bool) false (fun _ _=>true) t
def wst (d:Bool) (l:Nat) (v:List W):Nat:=Nat.xor l (twice d l v)
def node (f:Nat->List W->Bool) (d:Bool) (l m g e n z:Nat) (v:List W) (go:(X->X->Bool)->List X->Bool):Bool :=
 (fun h=>(fun xs=>Bool.rec (motive:=fun _=>Bool) (go (pair (f0 h)) xs)
   (Bool.rec (motive:=fun _=>Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
   (mkX d l (wst d l v) v))
 (mid f m g e (Nat.pred n) z v)
def prd (t:Nat) (h:Nat->Bool):Bool:=Nat.rec (motive:=fun _=>Bool) false (fun s _=>h s) t
def cv (d:Bool) (l:Nat) (v:List W) (b:Bool):Bool :=
 Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false b (Nat.beq (cov d l v) l)) b d
def tst (d:Bool) (l e:Nat) (v:List W) (F:Nat->Bool):Bool :=
 (fun n=>Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (F 0) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
     (Nat.beq (Nat.succ n) e))
   (Bool.rec (motive:=fun _=>Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def mv (F:Nat->Nat->Nat->List W->Bool) (l m g k t z:Nat) (v:List W) (y:Nat):Bool :=
 (fun n=>Bool.rec (motive:=fun _=>Bool) (prd t (fun s=>nots (fun q z v=>cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
     Bool.rec (motive:=fun _=>Bool) (prd s (fun s=>nots (fun q' z v=>cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
         node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
         m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
       (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
     m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
   (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g:Nat) (fuel:Nat):Nat->Nat->Nat->List W->Bool :=
 Nat.rec (motive:=fun _=>Nat->Nat->Nat->List W->Bool) (fun _ _ _ _=>true)
   (fun _ ih k t z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y=>mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K:Nat) (fuel:Nat):Nat->Nat->Nat->List W->Bool :=
 Nat.rec (motive:=fun _=>Nat->Nat->Nat->List W->Bool) (fun _ _ _ _=>true)
   (fun _ ih k t z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
     Bool.rec (motive:=fun _=>Bool) (mv (look l m g K) l m g k t z v y) true
       (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
lemma bR (c e t:Bool):(Bool.rec (motive:=fun _=>Bool) e t c:Bool)=bif c then t else e:=by cases c<;>rfl
lemma st_eq (n:ℕ) (f:ℕ->Bool):st n f=f n:=by cases n<;>rfl
lemma nl (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma no (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma nx (a b:ℕ):Nat.xor a b=a^^^b:=rfl
lemma nsr (a b:ℕ):Nat.shiftRight a b=a>>>b:=rfl
lemma sp_bit (d:Bool) (l s i:ℕ):(sp d l s).testBit i=(l.testBit i&&sepb NN d s i):=by
 cases d<;>simp[sp,sepb,nl,nx,nsr,Nat.testBit_shiftRight] <;>
   cases l.testBit i<;>cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma cov_bit (d:Bool) (l i:ℕ) (v:List W):(cov d l v).testBit i=true<->∃ w ∈ v,(sp d l w.s).testBit i=true:=by
 induction v with
 | nil=>simp[cov]
 | cons w v ih =>
   change (Nat.lor (sp d l w.s) (cov d l v)).testBit i=true<->_;simp[no,ih]
lemma twice_bit (d:Bool) (l i:ℕ) (v:List W) (h:(twice d l v).testBit i=false) :
   v.Pairwise (fun w w'=>¬ ((sp d l w.s).testBit i=true/\(sp d l w'.s).testBit i=true)):=by
 induction v with
 | nil=>simp
 | cons w v ih =>
   change (Nat.lor (Nat.land (sp d l w.s) (cov d l v)) (twice d l v)).testBit i=false at h;simp only[no,nl,tBO,tBA,Bool.or_eq_false_iff]at h
   refine List.pairwise_cons.2 ⟨fun w' hw' ⟨h1,h2⟩=>?_,ih h.2⟩
   have:=(cov_bit d l i v).2 ⟨w',hw',h2⟩
   simp[h1,this]at h
def Rep (v:List W) (S:Finset ℕ):Prop:=(v.map W.s).Nodup/\(v.map W.s).toFinset=S
lemma Rep.mem {v:List W} {S:Finset ℕ} (h:Rep v S) {x:ℕ}:x ∈ S<->∃ w ∈ v,w.s=x:=by
 rw[← h.2];simp
lemma Rep.inj {v:List W} {S:Finset ℕ} (h:Rep v S) {w w':W} (hw:w ∈ v) (hw':w' ∈ v) (e:w.s=w'.s):w=w' :=
 List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v:List W} {S:Finset ℕ} (h:Rep v S):S.card=v.length:=by
 rw[← h.2,List.toFinset_card_of_nodup h.1,lLM]
lemma uq_of {d:Bool} {l i:ℕ} {v:List W} {S:Finset ℕ} (h:Rep v S) {w:W} (hw:w ∈ v)
   (hu:(Nat.land (sp d l w.s) (wst d l v)).testBit i=true):l.testBit i=true/\Uq NN d S w.s i:=by
 simp only[nl,wst,nx,tBA,tBX,bAT,sp_bit]at hu;obtain⟨⟨hl,hs⟩,ht⟩:=hu;have ht:(twice d l v).testBit i=false:=by simpa[hl] using ht
 refine⟨hl,hs,fun c hc hne=>?_⟩
 obtain⟨w',hw',rfl⟩:=h.mem.1 hc;have hp:=twice_bit d l i v ht
 haveI:Std.Symm (fun w w':W=>¬ ((sp d l w.s).testBit i=true/\(sp d l w'.s).testBit i=true)) :=
   ⟨fun a b h h'=>h h'.symm⟩
 have:=hp.forall hw hw' (fun e=>hne (by rw[e]))
 simp only[sp_bit,hl,hs,Bool.true_and,true_and]at this;simpa using this
def segsX:List (ℕ × ℕ):=[(255,269),(269,283),(283,285),(285,288),(288,291),(291,293),(293,307),(307,310),(310,324),(324,326),(326,329),(329,331),(331,333),(333,336),(336,339),(339,353),(353,367),(367,369),(369,372),(372,375),(375,377),(377,391),(391,394),(394,396),(396,399),(399,402),(402,405),(405,419),(419,422),(422,436),(436,439),(439,441),(441,443),(443,457),(457,459),(459,461),(461,464),(464,467),(467,469),(469,472),(472,486),(486,488),(488,490),(490,493),(493,507),(507,521),(521,523),(523,526),(526,529),(529,531),(531,545),(545,548),(548,562),(562,564),(564,566),(566,568),(568,582),(582,585),(585,587),(587,590),(590,592),(592,595),(595,597),(597,600),(600,602)]
def segsY:List (ℕ × ℕ):=[(602,619),(619,624),(624,629),(629,635),(635,638),(638,644),(644,650),(650,672),(672,678),(678,701),(701,705),(705,728),(728,751),(751,757),(757,780),(780,803),(803,808),(808,831),(831,854),(854,860),(860,883),(883,906)]
def segOk (s:ℕ × ℕ):Bool:=decide (s.1 < s.2)&&decide (AA % 2 ^ s.2+2 ^ (s.1+1)=2 ^ s.2+AA % 2 ^ s.1) &&
 !AA.testBit s.1&&!AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok:segsX.all segOk=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok:segsY.all segOk=true:=by decide +kernel
def bitsOf (L:List (ℕ × ℕ)):ℕ:=L.foldr (fun s x=>2 ^ s.2|||x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq:HX=bitsOf segsX:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq:HY=bitsOf segsY:=by decide +kernel
lemma bitsOf_bit {L:List (ℕ × ℕ)} {h:ℕ} (hh:(bitsOf L).testBit h=true):∃ s ∈ L,s.2=h:=by
 induction L with
 | nil=>simp[bitsOf]at hh
 | cons s L ih =>
   change (2 ^ s.2|||bitsOf L).testBit h=true at hh;rw[tBO,Nat.testBit_two_pow,bOT]at hh
   rcases hh with hh|hh
   · exact⟨s,by simp,by simpa using hh⟩
   · obtain⟨s',hs',e⟩:=ih hh;exact⟨s',by simp[hs'],e⟩
lemma carry {u A p h:ℕ} (hp:p < h) (hA:A % 2 ^ h+2 ^ (p+1)=2 ^ h+A % 2 ^ p) (hAh:A.testBit h=false)
   (huh:u.testBit h=false) (hup:u.testBit p=false) (hs:(u+A).testBit h=true) :
   ∃ i,p < i/\i < h/\u.testBit i=true:=by
 by_contra hno
 push Not at hno
 have e1:u % 2 ^ h=u % 2 ^ p:=by
   apply Nat.eq_of_testBit_eq;intro i;simp only[Nat.testBit_mod_two_pow]
   by_cases h1:i < p
   · simp[h1,show i < h by omega]
   · by_cases h2:i < h
     · rcases Nat.lt_or_ge p i with h3|h3
       · simp[h1,hno i h3 h2]
       · obtain rfl:i=p:=by omega
         simp[hup]
     · simp[h1,h2]
 have l1:=Nat.mod_lt u (Nat.two_pow_pos p);have l2:=Nat.mod_lt A (Nat.two_pow_pos p);have hlt:u % 2 ^ h+A % 2 ^ h < 2 ^ h:=by rw[e1];have:=Nat.pow_succ 2 p;omega
 have e2:(u+A).testBit h=(u / 2 ^ h+A / 2 ^ h).testBit 0:=by
   have:u+A=2 ^ h*(u / 2 ^ h+A / 2 ^ h)+(u % 2 ^ h+A % 2 ^ h):=by
     have a1:=Nat.div_add_mod u (2 ^ h);have a2:=Nat.div_add_mod A (2 ^ h);rw[Nat.mul_add];omega
   rw[this,Nat.testBit_two_pow_mul_add _ hlt];simp
 have b1:(u / 2 ^ h).testBit 0=false:=by rw[← huh,Nat.testBit_div_two_pow];simp
 have b2:(A / 2 ^ h).testBit 0=false:=by rw[← hAh,Nat.testBit_div_two_pow];simp
 rw[e2]at hs;simp[Nat.testBit_zero]at hs b1 b2;omega
def Same (L:List (ℕ × ℕ)) (i j:ℕ):Prop:=∃ s ∈ L,s.1 < i/\i < s.2/\s.1 < j/\j < s.2
def Good (l s:ℕ):Prop:=(∀ i j,Same segsX i j->l.testBit i=true->l.testBit j=true->s.testBit i=s.testBit j) /\
 (∀ i j,Same segsY i j->l.testBit i=true->l.testBit j=true->s.testBit (NN+i)=s.testBit (NN+j))
lemma flag_seg {L:List (ℕ × ℕ)} (hL:L.all segOk=true) {u:ℕ} (hu:∀ i,u.testBit i=true->AA.testBit i=true)
   {s:ℕ × ℕ} (hs:s ∈ L) (hb:(u+AA).testBit s.2=true):∃ i,s.1 < i/\i < s.2/\u.testBit i=true:=by
 have h:=lAE.1 hL s hs;simp only[segOk,bAT,decide_eq_true_eq,Bool.not_eq_true']at h
 refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
 · by_contra hc;have:=hu _ (by simpa using hc);rw[h.2]at this;simp at this
 · by_contra hc;have:=hu _ (by simpa using hc);rw[h.1.2]at this;simp at this
lemma hit_spec {f e:ℕ} (h:hit f e=true) :
   (∃ s ∈ segsX,f.testBit s.2=true/\e.testBit s.2=true)/\(∃ s ∈ segsY,f.testBit s.2=true/\e.testBit s.2=true):=by
 have aux:∀ H,Nat.beq (Nat.land (Nat.land f e) H) 0=false->∃ i,f.testBit i=true/\e.testBit i=true/\H.testBit i=true:=by
   intro H hH;have hne:(f&&&e&&&H)≠0:=fun h0=>by rw[nl,nl,h0]at hH;simp at hH
   obtain⟨i,hi⟩:=Nat.exists_testBit_of_ne_zero hne;simp at hi;exact⟨i,hi.1.1,hi.1.2,hi.2⟩
 simp only[hit,bR]at h
 cases h1:Nat.beq (Nat.land (Nat.land f e) HX) 0 with
 | true=>rw[h1]at h;simp only[cond_true,Bool.false_eq_true]at h
 | false =>
   cases h2:Nat.beq (Nat.land (Nat.land f e) HY) 0 with
   | true=>rw[h1,h2]at h;simp only[cond_true,cond_false,Bool.false_eq_true]at h
   | false =>
     obtain⟨i,a1,a2,a3⟩:=aux _ h1;obtain⟨j,b1,b2,b3⟩:=aux _ h2;rw[HX_eq]at a3;rw[HY_eq]at b3;obtain⟨s,hs,rfl⟩:=bitsOf_bit a3;obtain⟨s',hs',rfl⟩:=bitsOf_bit b3;exact⟨⟨s,hs,a1,a2⟩,⟨s',hs',b1,b2⟩⟩
lemma hits_false {f:ℕ} {m:List ℕ} (h:∀ e ∈ m,hit f e=false):hits f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>
   change (Bool.rec (motive:=fun _=>Bool) (hits f m) true (hit f e):Bool)=false;rw[bR,h e (by simp),ih (fun x hx=>h x (by simp[hx]))];rfl
lemma rect_false {d:Bool} {l o:ℕ} {v:List W}:∀ {m:List ℕ},v.Pairwise (fun a b=>hit (flag d l o b) (flag d l o a)=false) ->
   (∀ w ∈ v,∀ e ∈ m,hit (flag d l o w) e=false)->rect d l o v m=false:=by
 induction v with
 | nil=>intros;rfl
 | cons w v ih =>
   intro m hp hm;change (Bool.rec (motive:=fun _=>Bool) (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m):Bool)=false;rw[List.pairwise_cons]at hp;rw[bR,hits_false (hm w (by simp)),ih hp.2];· rfl
   intro w' hw' e he;simp at he
   rcases he with rfl|he
   · exact hp.1 w' hw'
   · exact hm w' (by simp[hw']) e he
lemma Live.pos {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):0 < S.card:=by
 cases h with
 | stop=>simp
 | un=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
 | bi=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n:ℕ) (f:ℕ->ℕ):ℕ:=∑ j ∈ Finset.range n,f j*2 ^ (5*j)
lemma pk_succ (n:ℕ) (f:ℕ->ℕ):pk (n+1) f=2 ^ (5*n)*f n+pk n f:=by
 rw[pk,Finset.sum_range_succ,← pk];ring
lemma pk_lt {n:ℕ} {f:ℕ->ℕ} (h:∀ j < n,f j < 32):pk n f < 2 ^ (5*n):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>
   have:=ih (fun j hj=>h j (by omega))
   have h2:=h n (by omega);rw[pk_succ,show 5*(n+1)=5*n+5 by ring,pow_add]
   have:2 ^ (5*n)*f n ≤ 2 ^ (5*n)*31:=Nat.mul_le_mul_left _ (by omega)
   omega
lemma pk_add (n:ℕ) (f g:ℕ->ℕ):pk n f+pk n g=pk n (fun j=>f j+g j):=by
 simp[pk,← Finset.sum_add_distrib,add_mul]
lemma pk_congr {n:ℕ} {f g:ℕ->ℕ} (h:∀ j < n,f j=g j):pk n f=pk n g :=
 Finset.sum_congr rfl fun j hj=>by rw[h j (by simpa using hj)]
lemma pk_sub {n:ℕ} {f g:ℕ->ℕ} (h:∀ j < n,g j ≤ f j):pk n f - pk n g=pk n (fun j=>f j - g j):=by
 have:pk n (fun j=>f j - g j)+pk n g=pk n f:=by
   rw[pk_add];exact pk_congr fun j hj=>Nat.sub_add_cancel (h j hj)
 omega
lemma pk_guard {n:ℕ} {f:ℕ->ℕ} (h:∀ j < n,16 ≤ f j/\f j < 32) :
   pk n f&&&pk n (fun _=>16)=pk n (fun _=>16):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>
   have ih:=ih (fun j hj=>h j (by omega));have h1:pk n f < 2 ^ (5*n):=pk_lt fun j hj=>(h j (by omega)).2;have h2:pk n (fun _=>16) < 2 ^ (5*n):=pk_lt fun _ _=>by omega
   have h3:f n&&&16=16:=by
     obtain⟨a,b⟩:=h n (by omega)
     generalize f n=x at *
     interval_cases x<;>rfl
   rw[pk_succ,pk_succ];apply Nat.eq_of_testBit_eq;intro i;rw[tBA,Nat.testBit_two_pow_mul_add _ h1,Nat.testBit_two_pow_mul_add _ h2]
   split_ifs with hi
   · rw[← tBA,ih]
   · rw[← tBA,h3]
def isPk (n x:ℕ):Prop:=∀ i,x.testBit i=true->i % 5=0/\i / 5 < n
lemma pk_of {n:ℕ}:∀ {x:ℕ},isPk n x->x=pk n (fun j=>(x.testBit (5*j)).toNat):=by
 induction n with
 | zero =>
   intro x h;simp only[pk,Finset.range_zero,Finset.sum_empty];apply Nat.eq_of_testBit_eq;intro i
   by_contra hc
   have:=h i (by simpa using hc);omega
 | succ n ih =>
   intro x h;have hm:isPk n (x % 2 ^ (5*n)):=by
     intro i hi;simp only[Nat.testBit_mod_two_pow,bAT,decide_eq_true_eq]at hi;exact⟨(h i hi.2).1,by omega⟩
   have e:=ih hm;have hd:x / 2 ^ (5*n)=(x.testBit (5*n)).toNat:=by
     apply Nat.eq_of_testBit_eq;intro i;rw[Nat.testBit_div_two_pow]
     cases i with
     | zero=>cases hb:x.testBit (5*n)<;>simp[hb]
     | succ i =>
       have e1:x.testBit (i+1+5*n)=false:=by
         by_contra hc
         have:=h _ (by simpa using hc);omega
       rw[e1]
       cases x.testBit (5*n)<;>simp[Nat.testBit_succ]
   rw[pk_succ,← hd];have e2:pk n (fun j=>(x.testBit (5*j)).toNat)=x % 2 ^ (5*n):=by
     conv_rhs=>rw[e]
     refine pk_congr fun j hj=>?_
     rw[Nat.testBit_mod_two_pow];simp[show 5*j < 5*n by omega]
   rw[e2];exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y:ℕ} (hx:isPk n x):isPk n (x&&&y):=fun i hi=>hx i (by simp at hi;exact hi.1)
lemma isPk_or {n x y:ℕ} (hx:isPk n x) (hy:isPk n y):isPk n (x|||y):=fun i hi=>by
 simp at hi;exact hi.elim (hx i) (hy i)
def fl (w:W) (j:ℕ):ℕ:=(w.c.testBit (5*j)).toNat
lemma fl_le (w:W) (j:ℕ):fl w j ≤ 1:=by unfold fl;cases w.c.testBit (5*j)<;>simp
def cnt (v:List W) (j:ℕ):ℕ:=(v.map (fun w=>fl w j)).sum
lemma cnt_cons (w:W) (v:List W) (j:ℕ):cnt (w :: v) j=fl w j+cnt v j:=by simp[cnt]
lemma cnt_perm {v v':List W} (h:v.Perm v') (j:ℕ):cnt v j=cnt v' j:=(h.map _).sum_eq
structure WOk (P:List ℕ) (w:W):Prop where
 pa:isPk P.length w.a
 pb:isPk P.length w.b
 ec:w.c=w.a|||w.b
 ca:∀ j < P.length,w.a.testBit (5*j)=true->w.s&&&P.getD j 0=0
 cb:∀ j < P.length,w.b.testBit (5*j)=true->w.s&&&P.getD j 0=P.getD j 0
lemma WOk.pc {P:List ℕ} {w:W} (h:WOk P w):isPk P.length w.c:=by rw[h.ec];exact isPk_or h.pa h.pb
lemma WOk.cst {P:List ℕ} {w:W} (h:WOk P w) {j:ℕ} (hj:j < P.length) (hf:w.c.testBit (5*j)=true) :
   Cst (P.getD j 0) w.s:=by
 rw[h.ec,tBO,bOT]at hf;exact hf.elim (fun h1=>Or.inl (h.ca j hj h1)) (fun h1=>Or.inr (h.cb j hj h1))
def Cl (P:List ℕ) (T k:ℕ) (b:ℕ->ℕ) (S:Finset ℕ):Prop:=∀ j < P.length,∀ q,q+b j < k ->
 ¬ Sol Z0 (P.getD j 0) (T&&&P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P:List ℕ) (T l k z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:Rep v S
 wok:∀ w ∈ v,WOk P w
 good:∀ w ∈ v,Good l w.s
 bud:∃ b:ℕ->ℕ,(∀ j < P.length,b j ≤ 15)/\Cl P T k b S/\z=pk P.length (fun j=>16+b j - cnt v j)
structure Ctx (P:List ℕ) (l m g T:ℕ):Prop where
 lg:∀ i,l.testBit i=true->Lg NN m T i/\AA.testBit i=true
 hP:∀ j < P.length,P.getD j 0&&&m=P.getD j 0/\T&&&P.getD j 0≠0/\T&&&P.getD j 0≠P.getD j 0
 hg:g=pk P.length (fun _=>16)
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma cnt_le {k k' t:ℕ} {v:List W} {S:Finset ℕ} {b:ℕ->ℕ} (hr:Rep v S) (hw:∀ w ∈ v,WOk P w)
   (hc:Cl P T k b S) (hm:Min R m T k' t S) (hk:k' ≤ k):∀ j < P.length,cnt v j ≤ b j:=by
 intro j hj;obtain⟨p1,p2,p3⟩:=X.hP j hj;obtain⟨q,hq,hs⟩:=hm.const p1 p2 p3;have hqb:¬ q+b j < k:=fun h=>hc j hj q h hs
 have:cnt v j ≤ (S.filter (Cst (P.getD j 0))).card:=by
   have e:cnt v j=(v.filter (fun w=>w.c.testBit (5*j))).length:=by
     clear hr hw
     induction v with
     | nil=>rfl
     | cons w v ih =>
       rw[cnt_cons,ih,List.filter_cons,fl]
       cases w.c.testBit (5*j)<;>simp;omega
   rw[e,← lLM W.s,← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))];apply Finset.card_le_card;intro x hx;simp only[lMT,lMM,lMF]at hx;obtain⟨w,⟨h1,h2⟩,rfl⟩:=hx;rw[Finset.mem_filter];exact⟨hr.mem.2 ⟨w,h1,rfl⟩,(hw w h1).cst hj h2⟩
 omega
lemma guard_ok {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hr:StOk P T l k z v S) (hm:Min R m T k' t S) (hk:k' ≤ k) :
   Nat.beq (Nat.land z g) g=true:=by
 obtain⟨b,hb,hc,hz⟩:=hr.bud;have hle:=cnt_le X hr.rep hr.wok hc hm hk;rw[nl,hz,X.hg,pk_guard];· simp
 intro j hj
 have:=hb j hj;have:=hle j hj;omega
lemma child_sound {f:ℕ->List W->Bool} {z t k k':ℕ} {r:List W} {S:Finset ℕ}
   {mk:(List W->Bool)->Bool} (hmk:∀ h,mk h=h r)
   (hr:StOk P T l k z r S) (hm:Min R m T k' t S) (hk:k' ≤ k) (h:child f g mk z=false):f z r=false:=by
 simp only[child,bR,st_eq,guard_ok X hr hm hk,cond_true,hmk]at h;exact h
end sound
lemma rm_eq (x y:ℕ) (v:List W):∀ h,rm x y v h=h (v.filter (fun w=>!(Nat.beq w.s x||Nat.beq w.s y))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
   intro h;change (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (rm x y v (fun r=>h (w :: r)))
     (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x):Bool)=_
   rw[bR,bR,ih,ih,List.filter_cons]
   cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>simp
lemma ins_spec (o:W) (v:List W) (hv:∀ w ∈ v,w.s≠o.s):∃ r:List W,r.Perm (o :: v)/\∀ h,ins o v h=h r:=by
 induction v with
 | nil=>exact⟨[o],List.Perm.refl _,fun h=>rfl⟩
 | cons w v ih =>
   obtain⟨r,hp,hr⟩:=ih fun w' hw'=>hv w' (by simp[hw']);have e:∀ h,ins o (w :: v) h=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r=>h (w :: r)):=by
     intro h;change (Bool.rec (motive:=fun _=>Bool) (ins o v (fun r=>h (w :: r)))
       (Bool.rec (motive:=fun _=>Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s):Bool)=_
     rw[bR,bR]
   cases hb:Nat.ble w.s o.s with
   | true =>
     refine⟨o :: w :: v,List.Perm.refl _,fun h=>?_⟩
     have:Nat.beq o.s w.s=false:=Bool.eq_false_iff.2 fun h=>hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
     rw[e,hb,this];rfl
   | false =>
     refine⟨w :: r,(List.Perm.cons w hp).trans (List.Perm.swap _ _ _),fun h=>?_⟩
     rw[e,hb,hr];rfl
lemma filter_perm {v:List W} (hv:(v.map W.s).Nodup) {a:W} (ha:a ∈ v) :
   (a :: v.filter (fun w=>!Nat.beq w.s a.s)).Perm v:=by
 induction v with
 | nil=>simp at ha
 | cons w v ih =>
   simp only[List.map_cons,List.nodup_cons,lMM,not_exists,not_and]at hv;have hne:∀ x y:ℕ,x≠y->Nat.beq x y=false:=fun x y h=>Bool.eq_false_iff.2 fun h'=>h (Nat.eq_of_beq_eq_true h');simp only[lMC]at ha
   rcases ha with rfl|ha
   · have:v.filter (fun w=>!Nat.beq w.s a.s)=v:=by
       rw[List.filter_eq_self];intro w' hw';rw[hne _ _ (hv.1 w' hw')];rfl
     rw[List.filter_cons,this];simp
   · rw[List.filter_cons,hne w.s a.s (fun e=>hv.1 a ha e.symm)]
     simp only[Bool.not_false,if_true];exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v:List W} {x y:ℕ}:v.filter (fun w=>!(Nat.beq w.s x||Nat.beq w.s y)) =
   (v.filter (fun w=>!Nat.beq w.s x)).filter (fun w=>!Nat.beq w.s y):=by
 rw[List.filter_filter];congr 1;funext w;cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>rfl
lemma filter1 {v:List W} {x:ℕ}:v.filter (fun w=>!(Nat.beq w.s x||Nat.beq w.s x))=v.filter (fun w=>!Nat.beq w.s x):=by
 congr 1;funext w;cases Nat.beq w.s x<;>rfl
inductive Shape (o a c:W) (v:List W):Bool->Bool->List W->Prop
 | ff {r}:(a :: c :: r).Perm (o :: v)->Shape o a c v false false r
 | tf {r}:(c :: r).Perm (o :: v)->Shape o a c v true false r
 | ft {r}:(a :: r).Perm (o :: v)->Shape o a c v false true r
 | tt {r}:r.Perm (o :: v)->Shape o a c v true true r
lemma Shape.cnt {o a c:W} {v r:List W} {ka kc:Bool} (h:Shape o a c v ka kc r) (j:ℕ) :
   cnt r j+(bif ka then 0 else fl a j)+(bif kc then 0 else fl c j)=fl o j+cnt v j:=by
 cases h with
 | ff h=>have:=cnt_perm h j;simp only[cnt_cons]at this;simp;omega
 | tf h=>have:=cnt_perm h j;simp only[cnt_cons]at this;simp;omega
 | ft h=>have:=cnt_perm h j;simp only[cnt_cons]at this;simp;omega
 | tt h=>have:=cnt_perm h j;simp only[cnt_cons]at this;simp;omega
lemma Shape.mem {o a c:W} {v r:List W} {ka kc:Bool} (h:Shape o a c v ka kc r) {w:W} (hw:w ∈ r):w=o\/w ∈ v:=by
 have:w ∈ o :: v:=by
   cases h with
   | ff h=>exact h.subset (by simp[hw])
   | tf h=>exact h.subset (by simp[hw])
   | ft h=>exact h.subset (by simp[hw])
   | tt h=>exact h.subset (by simp[hw])
 simpa using this
lemma Shape.len {o a c:W} {v r:List W} {ka kc:Bool} (h:Shape o a c v ka kc r) :
   r.length+(bif ka then 0 else 1)+(bif kc then 0 else 1)=v.length+1:=by
 cases h with
 | ff h=>have:=h.length_eq;simp at this ⊢;omega
 | tf h=>have:=h.length_eq;simp at this ⊢;omega
 | ft h=>have:=h.length_eq;simp at this ⊢;omega
 | tt h=>have:=h.length_eq;simp at this ⊢;omega
lemma Shape.rep {o a c:W} {v r:List W} {ka kc:Bool} (h:Shape o a c v ka kc r) {S S':Finset ℕ} (hr:Rep v S)
   (ha:a ∈ v) (hc:c ∈ v) (hac:a.s≠c.s) (ho:o.s ∉ S)
   (hS:∀ x,x ∈ S'<->x=o.s\/(x ∈ S/\(x=a.s->ka=true)/\(x=c.s->kc=true))):Rep r S':=by
 have hov:((o :: v).map W.s).Nodup:=by
   simp only[List.map_cons,List.nodup_cons]
   refine⟨fun hm=>ho ?_,hr.1⟩
   rw[← hr.2];simpa using hm
 have hvS:∀ x,x ∈ v.map W.s<->x ∈ S:=fun x=>by rw[← hr.2];simp
 have hm:∀ x,x ∈ (o :: v).map W.s<->x=o.s\/x ∈ S:=fun x=>by simp only[List.map_cons,lMC,hvS]
 have haS:=(hvS a.s).1 (List.mem_map_of_mem ha);have hcS:=(hvS c.s).1 (List.mem_map_of_mem hc);have hao:a.s≠o.s:=fun e=>ho (e ▸ haS);have hco:c.s≠o.s:=fun e=>ho (e ▸ hcS)
 cases h with
 | ff h =>
   have hn:=(h.map W.s).nodup_iff.2 hov;simp only[List.map_cons,List.nodup_cons,lMC,not_or]at hn
   refine⟨hn.2.2,Finset.ext fun x=>?_⟩
   have hx:=(h.map W.s).mem_iff (a:=x);rw[hm]at hx;simp only[List.map_cons,lMC]at hx;rw[lMT,hS]
   constructor
   · intro h1
     have n1:x≠a.s:=fun e=>hn.1.2 (e ▸ h1);have n2:x≠c.s:=fun e=>hn.2.1 (e ▸ h1)
     rcases hx.1 (Or.inr (Or.inr h1)) with e|e
     · exact Or.inl e
     · exact Or.inr ⟨e,fun e=>absurd e n1,fun e=>absurd e n2⟩
   · rintro (e|⟨e,f1,f2⟩)
     · rcases hx.2 (Or.inl e) with e'|e'|e'
       · exact absurd (e'.symm.trans e) hao
       · exact absurd (e'.symm.trans e) hco
       · exact e'
     · rcases hx.2 (Or.inr e) with e'|e'|e'
       · exact absurd (f1 e') (by simp)
       · exact absurd (f2 e') (by simp)
       · exact e'
 | tf h =>
   have hn:=(h.map W.s).nodup_iff.2 hov;simp only[List.map_cons,List.nodup_cons]at hn
   refine⟨hn.2,Finset.ext fun x=>?_⟩
   have hx:=(h.map W.s).mem_iff (a:=x);rw[hm]at hx;simp only[List.map_cons,lMC]at hx;rw[lMT,hS]
   constructor
   · intro h1
     have n2:x≠c.s:=fun e=>hn.1 (e ▸ h1)
     rcases hx.1 (Or.inr h1) with e|e
     · exact Or.inl e
     · exact Or.inr ⟨e,fun _=>rfl,fun e=>absurd e n2⟩
   · rintro (e|⟨e,f1,f2⟩)
     · exact (hx.2 (Or.inl e)).resolve_left fun e'=>hco (e'.symm.trans e)
     · exact (hx.2 (Or.inr e)).resolve_left fun e'=>by simpa using f2 e'
 | ft h =>
   have hn:=(h.map W.s).nodup_iff.2 hov;simp only[List.map_cons,List.nodup_cons]at hn
   refine⟨hn.2,Finset.ext fun x=>?_⟩
   have hx:=(h.map W.s).mem_iff (a:=x);rw[hm]at hx;simp only[List.map_cons,lMC]at hx;rw[lMT,hS]
   constructor
   · intro h1
     have n2:x≠a.s:=fun e=>hn.1 (e ▸ h1)
     rcases hx.1 (Or.inr h1) with e|e
     · exact Or.inl e
     · exact Or.inr ⟨e,fun e=>absurd e n2,fun _=>rfl⟩
   · rintro (e|⟨e,f1,f2⟩)
     · exact (hx.2 (Or.inl e)).resolve_left fun e'=>hao (e'.symm.trans e)
     · exact (hx.2 (Or.inr e)).resolve_left fun e'=>by simpa using f1 e'
 | tt h =>
   have hn:=(h.map W.s).nodup_iff.2 hov
   refine⟨hn,Finset.ext fun x=>?_⟩
   have hx:=(h.map W.s).mem_iff (a:=x);rw[hm]at hx;rw[lMT,hS,hx];simp
lemma shape_all {o a c:W} {v r:List W} (ho:∀ w ∈ v,w.s≠o.s) (hp:r.Perm (o :: v)) (hv:(v.map W.s).Nodup)
   (ha:a ∈ v) (hc:c ∈ v) (hac:a.s≠c.s) :
   Shape o a c v false false (r.filter (fun w=>!(Nat.beq w.s a.s||Nat.beq w.s c.s))) /\
   Shape o a c v true false (r.filter (fun w=>!(Nat.beq w.s c.s||Nat.beq w.s c.s))) /\
   Shape o a c v false true (r.filter (fun w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s)))/\Shape o a c v true true r:=by
 have hnd:(r.map W.s).Nodup:=by
   refine (hp.map W.s).nodup_iff.2 ?_
   simp only[List.map_cons,List.nodup_cons,lMM,not_exists,not_and];exact⟨fun w hw=>ho w hw,hv⟩
 have har:a ∈ r:=hp.symm.subset (by simp[ha]);have hcr:c ∈ r:=hp.symm.subset (by simp[hc])
 refine⟨.ff ?_,.tf ?_,.ft ?_,.tt hp⟩
 · rw[filter2]
   have h1:=filter_perm hnd har;have h2:c ∈ r.filter (fun w=>!Nat.beq w.s a.s):=by
     rw[lMF];refine⟨hcr,?_⟩;rw[Bool.eq_false_iff.2 fun h=>hac (Nat.eq_of_beq_eq_true h).symm];rfl
   exact ((filter_perm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
 · rw[filter1];exact (filter_perm hnd hcr).trans hp
 · rw[filter1];exact (filter_perm hnd har).trans hp
lemma cnt_two {v:List W} {a c:W} (ha:a ∈ v) (hc:c ∈ v) (hv:(v.map W.s).Nodup) (hac:a.s≠c.s) (j:ℕ) :
   fl a j+fl c j ≤ cnt v j:=by
 have h1:=cnt_perm (filter_perm hv ha) j;have h2:c ∈ v.filter (fun w=>!Nat.beq w.s a.s):=by
   rw[lMF];refine⟨hc,?_⟩;rw[Bool.eq_false_iff.2 fun h=>hac (Nat.eq_of_beq_eq_true h).symm];rfl
 have h3:=cnt_perm (filter_perm (hv.sublist (List.filter_sublist.map _)) h2) j;simp only[cnt_cons]at h1 h3;omega
lemma cnt_one {v:List W} {a:W} (ha:a ∈ v) (hv:(v.map W.s).Nodup) (j:ℕ):fl a j ≤ cnt v j:=by
 have h1:=cnt_perm (filter_perm hv ha) j;simp only[cnt_cons]at h1;omega
def opW (d:Bool) (a c:W):W:=bif d then ⟨a.s|||c.s,a.a&&&c.a,a.b|||c.b,(a.a&&&c.a)|||(a.b|||c.b),0⟩
 else ⟨a.s&&&c.s,a.a|||c.a,a.b&&&c.b,(a.a|||c.a)|||(a.b&&&c.b),0⟩
lemma opW_s (d:Bool) (a c:W):(opW d a c).s=op d a.s c.s:=by cases d<;>rfl
lemma opW_ok {P:List ℕ} {a c:W} (d:Bool) (ha:WOk P a) (hc:WOk P c):WOk P (opW d a c):=by
 cases d
 · refine⟨isPk_or ha.pa hc.pa,isPk_and ha.pb,rfl,fun j hj h=>?_,fun j hj h=>?_⟩
   · have h:(a.a|||c.a).testBit (5*j)=true:=h
     rw[tBO,bOT]at h;rw[opW_s,and_op]
     rcases h with h|h
     · rw[ha.ca j hj h];simp[op]
     · rw[hc.ca j hj h];simp[op]
   · have h:(a.b&&&c.b).testBit (5*j)=true:=h
     rw[tBA,bAT]at h;rw[opW_s,and_op,ha.cb j hj h.1,hc.cb j hj h.2,op_self]
 · refine⟨isPk_and ha.pa,isPk_or ha.pb hc.pb,rfl,fun j hj h=>?_,fun j hj h=>?_⟩
   · have h:(a.a&&&c.a).testBit (5*j)=true:=h
     rw[tBA,bAT]at h;rw[opW_s,and_op,ha.ca j hj h.1,hc.ca j hj h.2,op_self]
   · have h:(a.b|||c.b).testBit (5*j)=true:=h
     rw[tBO,bOT]at h;rw[opW_s,and_op]
     rcases h with h|h
     · rw[ha.cb j hj h];apply Nat.eq_of_testBit_eq;intro i;simp[op]
     · rw[hc.cb j hj h];apply Nat.eq_of_testBit_eq;intro i;simp[op]
lemma op_good {l x y:ℕ} (d:Bool) (hx:Good l x) (hy:Good l y):Good l (op d x y):=by
 refine⟨fun i j h h1 h2=>?_,fun i j h h1 h2=>?_⟩
 · rw[op_bit,op_bit,hx.1 i j h h1 h2,hy.1 i j h h1 h2]
 · rw[op_bit,op_bit,hx.2 i j h h1 h2,hy.2 i j h h1 h2]
lemma fl_and {P:List ℕ} {a c:W} (ha:WOk P a):a.c&&&c.c=pk P.length (fun j=>fl a j*fl c j):=by
 rw[pk_of (isPk_and (y:=c.c) ha.pc)]
 refine pk_congr fun j _=>?_
 rw[tBA];unfold fl;cases a.c.testBit (5*j)<;>cases c.c.testBit (5*j)<;>rfl
lemma fl_pk {P:List ℕ} {a:W} (ha:WOk P a):a.c=pk P.length (fl a):=pk_of ha.pc
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma bi_st {k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {d':Bool} {a c:W} {ka kc:Bool}
   (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hb:Bi R d' a.s c.s S S')
   (hl:Live R m T k' t S') (ha:a ∈ v) (hc:c ∈ v) (hka:ka=decide (a.s ∈ S')) (hkc:kc=decide (c.s ∈ S'))
   (hsh:Shape (opW d' a c) a c v ka kc r) :
   StOk P T l k (z+(a.c&&&c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' /\
   Nat.beq (Nat.land (z+(a.c&&&c.c) - (opW d' a c).c) g) g=true:=by
 obtain⟨b,hb15,hcl,hz⟩:=hs.bud;have hle:=cnt_le X hs.rep hs.wok hcl hm (by omega);have hab:a.s≠c.s:=hb.1;have hfr:=hb.fresh hl hm.2;have hfS:(opW d' a c).s ∉ S:=by rw[opW_s];exact fun h=>hfr (sub_C _ _ (by simpa using h))
 have wa:=hs.wok a ha;have wc:=hs.wok c hc;have wo:=opW_ok d' wa wc;have hrep:Rep r S':=by
   refine hsh.rep hs.rep ha hc hab hfS fun x=>?_
   obtain⟨_,U,e1,e2,_⟩:=hb;rw[opW_s]at hfS ⊢;rw[e2,Finset.mem_insert]
   constructor
   · rintro (h|h)
     · exact Or.inl h
     · refine Or.inr ⟨by rw[e1];simp[h],?_,?_⟩
       · rintro rfl;rw[hka,e2];simp[h]
       · rintro rfl;rw[hkc,e2];simp[h]
   · rintro (h|⟨h,f1,f2⟩)
     · exact Or.inl h
     · rw[e1]at h;simp only[Finset.mem_insert]at h
       rcases h with h|h|h
       · have:=f1 h;rw[hka,decide_eq_true_eq,e2,Finset.mem_insert]at this;rw[h];exact this
       · have:=f2 h;rw[hkc,decide_eq_true_eq,e2,Finset.mem_insert]at this;rw[h];exact this
       · exact Or.inr h
 have hwok:∀ w ∈ r,WOk P w:=fun w hw=>(hsh.mem hw).elim (fun e=>e ▸ wo) (hs.wok w);have hgood:∀ w ∈ r,Good l w.s:=fun w hw=>by
   rcases hsh.mem hw with rfl|h
   · rw[opW_s];exact op_good _ (hs.good a ha) (hs.good c hc)
   · exact hs.good w h
 let b':ℕ->ℕ:=fun j=>b j - max (fl a j) (fl c j)
 have hcl':Cl P T k b' S':=by
   intro j hj q hq hsol;have hl1:=hle j hj;have h2:=cnt_two ha hc hs.rep.1 hab j;simp only[b']at hq
   by_cases hkill:a.c.testBit (5*j)=true\/c.c.testBit (5*j)=true
   · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
     have:1 ≤ max (fl a j) (fl c j):=by
       rcases hkill with h|h<;>simp[fl,h]
     have:=fl_le a j;have:=fl_le c j;omega
   · push Not at hkill
     refine hcl j hj (q+1) ?_ (hb.im hsol)
     have e1:fl a j=0:=by simp[fl,hkill.1]
     have e2:fl c j=0:=by simp[fl,hkill.2]
     rw[e1,e2]at hq;simp at hq;omega
 have hmin:=hb.min hl hm.2;have hle':=cnt_le X hrep hwok hcl' hmin hk;have num:∀ j < P.length,1 ≤ 16+b j - cnt v j+fl a j*fl c j/\fl (opW d' a c) j ≤ 1 /\
     16 ≤ 16+b j - cnt v j+fl a j*fl c j - fl (opW d' a c) j/\16+b j - cnt v j+fl a j*fl c j - fl (opW d' a c) j < 32 /\
     16+b j - cnt v j+fl a j*fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0)=16+b' j - cnt r j:=by
   intro j hj;have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_two ha hc hs.rep.1 hab j;have q4:=hb15 j hj;have q5:=hsh.cnt j;have q6:=fl_le a j;have q7:=fl_le c j;have q8:=fl_le (opW d' a c) j;simp only[b']at q2 ⊢
   generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (opW d' a c) j=fo at *
   interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5 ⊢<;>omega
 have e1:z+(a.c&&&c.c) - (opW d' a c).c=pk P.length (fun j=>16+b j - cnt v j+fl a j*fl c j - fl (opW d' a c) j):=by
   rw[hz,fl_and wa,fl_pk wo,pk_add,pk_sub];intro j hj;have:=num j hj;omega
 refine⟨⟨hrep,hwok,hgood,b',fun j hj=>?_,hcl',?_⟩,?_⟩
 · have:=hb15 j hj;simp only[b'];omega
 · rw[e1]
   have ea:(bif ka then a.c else 0)=pk P.length (fun j=>bif ka then fl a j else 0):=by
     cases ka
     · simp[pk]
     · exact fl_pk wa
   have ec:(bif kc then c.c else 0)=pk P.length (fun j=>bif kc then fl c j else 0):=by
     cases kc
     · simp[pk]
     · exact fl_pk wc
   have le1:∀ j,(bif ka then fl a j else 0) ≤ 1:=fun j=>by cases ka<;>simp[fl_le]
   have le2:∀ j,(bif kc then fl c j else 0) ≤ 1:=fun j=>by cases kc<;>simp[fl_le]
   rw[ea,ec,pk_sub,pk_sub]
   · exact pk_congr fun j hj=>(num j hj).2.2.2.2
   · intro j hj;have:=num j hj;have:=le1 j;have:=le2 j;omega
   · intro j hj;have:=num j hj;have:=le1 j;omega
 · rw[e1,nl,X.hg,pk_guard];· simp
   intro j hj;have:=num j hj;omega
lemma drop_ok {k' t:ℕ} {v:List W} {S S':Finset ℕ} {d':Bool} {a c:W} {i:ℕ} (hr:Rep v S)
   (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S')
   (ha:a ∈ v) (hk:a.s ∉ S')
   (hu:(Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i=true) :
   bif d' then c.s.testBit (NN+i)=false else c.s.testBit i=true:=by
 obtain⟨hli,u1,u2⟩:=uq_of hr ha hu;obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i hli;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;have hac:c.s≠a.s:=hb.1.symm;have hsub:=hb.sub.2.2 hw;rw[Finset.mem_insert]at hsub;have hg:sepb NN (pos' t) (op d' a.s c.s) i=true:=by
   rcases hsub with rfl|h
   · exact hs
   · have:=u2 w h (fun e=>hk (e ▸ hw))
     rw[this]at hs;simp at hs
 have hcn:=u2 c.s hb.sub.2.1 hac
 revert hg hcn u1
 unfold sepb;simp only[op_bit]
 cases pos' t<;>cases d'<;>cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>cases c.s.testBit i <;>
   cases c.s.testBit (NN+i)<;>simp
end sound
def mkx (d:Bool) (l o:ℕ) (w:W):X:=⟨w,w.s,Nat.shiftRight w.s NN,Nat.land (sp d l w.s) o⟩
lemma mkX_eq (d:Bool) (l o:ℕ) (v:List W):mkX d l o v=v.map (mkx d l o):=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change _ :: mkX d l o v=_;rw[ih];rfl
def modeF (n e:ℕ):(W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool)->W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool :=
 bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (f:ℕ->List W->Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (go:(X->X->Bool)->List X->Bool) :
   node f d l m g e n z v go=go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))):=by
 rw[← mkX_eq];unfold node modeF
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma modeF_false {n e:ℕ} {h:W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool} {a c:W} {da dc:ℕ} {s x y:ℕ}
   (hf:modeF n e h a c da dc s x y=false) (h0:¬ n ≤ e->da=0/\dc=0) (h1:¬ n+1 ≤ e->da=0\/dc=0) :
   h a c da dc s x y=false:=by
 unfold modeF at hf
 cases b1:Nat.ble n e with
 | false =>
   have:=h0 (fun h=>by rw[Nat.ble_eq_true_of_le h]at b1;simp at b1)
   rw[b1,this.1,this.2]at hf;rw[this.1,this.2];exact hf
 | true =>
   cases b2:Nat.ble (Nat.succ n) e with
   | false =>
     have:=h1 (fun h=>by rw[Nat.ble_eq_true_of_le h]at b2;simp at b2)
     have h3:Nat.beq (Nat.mul da dc) 0=true:=by
       change Nat.beq (da*dc) 0=true
       rcases this with h|h<;>simp[h]
     rw[b1,b2]at hf;simp only[Bool.cond_true,Bool.cond_false,f1,h3]at hf;exact hf
   | true=>rw[b1,b2]at hf;exact hf
def dfc (d d':Bool) (l o:ℕ) (a c:W):ℕ:=bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
 else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma pair_false {h:W->W->ℕ->ℕ->ℕ->ℕ->ℕ->Bool} {d:Bool} {l o:ℕ} {a c:W}
   (hp:pair h (mkx d l o a) (mkx d l o c)=false) (d':Bool) :
   h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b=false:=by
 simp only[pair,mkx,bR]at hp;rw[Bool.cond_eq_ite]at hp
 split_ifs at hp with h1
 · cases d'
   · rw[Bool.not_eq_true]at h1;exact h1
   · exact hp
lemma put_eq {m:ℕ} {o:W} {v:List W} (ho:Nat.lor o.a o.b=o.c) (hr:o.r=0) (h0:o.s≠0) (h1:o.s≠m) (h:List W->Bool) :
   put m o.s o.a o.b v h=ins o v h:=by
 have hb0:Nat.beq o.s 0=false:=Bool.eq_false_iff.2 fun h=>h0 (Nat.eq_of_beq_eq_true h);have hb1:Nat.beq o.s m=false:=Bool.eq_false_iff.2 fun h=>h1 (Nat.eq_of_beq_eq_true h);simp only[put,st_eq,hb0,hb1,ho];rw[← hr]
lemma mid_false {f:ℕ->List W->Bool} {m g e n z:ℕ} {v:List W} {a c:W} {da dc:ℕ} {d':Bool}
   (h:mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b=false)
   (hg:Nat.beq (Nat.land (z+(a.c&&&c.c) - (opW d' a c).c) g) g=true) :
   kids (child f g) e n (z+(a.c&&&c.c) - (opW d' a c).c) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
     (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v)=false:=by
 have ec:Nat.lor (opW d' a c).a (opW d' a c).b=(opW d' a c).c:=by cases d'<;>rfl
 simp only[mid,st_eq,ec]at h;have hg':Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g=true:=hg;rw[hg']at h;exact h
lemma kids_false {ch:((List W->Bool)->Bool)->ℕ->Bool} {e n z x y a c:ℕ} {oa oc:Bool} {mk:(List W->Bool)->Bool}
   (h:kids ch e n z x y a c oa oc mk=false) :
   (oa=true->oc=true->ch (fun h=>mk (fun r=>rm a c r h)) z=false) /\
   (oc=true->n+1 ≤ e->ch (fun h=>mk (fun r=>rm c c r h)) (z - x)=false) /\
   (oa=true->n+1 ≤ e->ch (fun h=>mk (fun r=>rm a a r h)) (z - y)=false) /\
   (n+2 ≤ e->ch mk (z - x - y)=false):=by
 simp only[kids,bR]at h;have b1:n+1 ≤ e->Nat.ble (Nat.succ n) e=true:=fun h=>Nat.ble_eq_true_of_le h;have b2:n+2 ≤ e->Nat.ble (Nat.succ (Nat.succ n)) e=true:=fun h=>Nat.ble_eq_true_of_le h
 refine⟨?_,?_,?_,?_⟩
 · intro h1 h2;subst h1 h2
   revert h;simp only[Bool.cond_true];cases ch (fun h=>mk (fun r=>rm a c r h)) z<;>simp
 · intro h1 h2;subst h1;rw[b1 h2]at h
   revert h;simp only[Bool.cond_true]
   change _->ch (fun h=>mk (fun r=>rm c c r h)) (Nat.sub z x)=false
   cases ch (fun h=>mk (fun r=>rm c c r h)) (Nat.sub z x)<;>simp
 · intro h1 h2;subst h1;rw[b1 h2]at h
   revert h;simp only[Bool.cond_true]
   change _->ch (fun h=>mk (fun r=>rm a a r h)) (Nat.sub z y)=false
   cases ch (fun h=>mk (fun r=>rm a a r h)) (Nat.sub z y)<;>simp
 · intro h2;rw[b2 h2]at h
   revert h;simp only[Bool.cond_true]
   change _->ch mk (Nat.sub (Nat.sub z x) y)=false
   cases ch mk (Nat.sub (Nat.sub z x) y)<;>simp
lemma Live.rel {R':ℕ->ℕ} {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S) (hR:∀ d a b,Al R d a b->Al R' d a b):Live R' m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab hal _ ih=>exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R':ℕ->ℕ} {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hR:∀ d a b,Al R d a b->Al R' d a b):Bi R' d a b S S':=by
 obtain⟨hab,U,e1,e2,hal⟩:=h;exact⟨hab,U,e1,e2,hR _ _ _ hal⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma rect_ok {t k k' z:ℕ} {r:List W} {S:Finset ℕ} (hr:StOk P T l k z r S) (hm:Min R m T k' t S) (hk:k' ≤ k)
   (hn:r.length+t=k+1):rect (pos' t) l (wst (pos' t) l r) r []=false:=by
 cases hrect:rect (pos' t) l (wst (pos' t) l r) r [] with
 | false=>rfl
 | true =>
     exfalso
     have hs:=hm.size;have hcard:=hr.rep.card;have hpos:0 < S.card:=hm.1.pos;have htight:S.card+t=k'+1:=by omega
     rw[rect_false (o:=wst (pos' t) l r)]at hrect;· simp at hrect
     · have hnd:r.Pairwise (fun a b=>a.s≠b.s):=List.pairwise_map.1 hr.rep.1
       refine hnd.imp_of_mem fun {a b} ha hb' hab=>?_
       by_contra hhit
       rw[Bool.not_eq_false]at hhit;obtain⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hit_spec hhit;have hu:∀ w,∀ i,(Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i=true->AA.testBit i=true:=by
         intro w i hi;simp only[nl,tBA,sp_bit,bAT]at hi;exact (X.lg i hi.1.1).2
       obtain⟨i2,b1,b2,b3⟩:=flag_seg segX_ok (hu b.s) hs1 x1;obtain⟨i1,a1,a2,a3⟩:=flag_seg segX_ok (hu a.s) hs1 x2;obtain⟨j2,d1,d2,d3⟩:=flag_seg segY_ok (hu b.s) hs2 y1;obtain⟨j1,c1,c2,c3⟩:=flag_seg segY_ok (hu a.s) hs2 y2;obtain⟨l1,u1⟩:=uq_of hr.rep ha a3;obtain⟨l2,u2⟩:=uq_of hr.rep hb' b3;obtain⟨l3,u3⟩:=uq_of hr.rep ha c3;obtain⟨l4,u4⟩:=uq_of hr.rep hb' d3;have g1:∀ w ∈ S,w.testBit i1=w.testBit i2:=by
         intro w hw;obtain⟨w',hw',rfl⟩:=hr.rep.mem.1 hw;exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
       have g2:∀ w ∈ S,w.testBit (NN+j1)=w.testBit (NN+j2):=by
         intro w hw;obtain⟨w',hw',rfl⟩:=hr.rep.mem.1 hw;exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
       have ma:=hr.rep.mem.2 ⟨a,ha,rfl⟩;have mb:=hr.rep.mem.2 ⟨b,hb',rfl⟩
       rcases Nat.eq_zero_or_pos t with rfl|htp
       · have hd':pos' 0=false:=by simp[pos']
         rw[hd']at u1 u2 u3 u4;exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
           ma mb hab g1 g2 u1 u2 u3 u4
       · have hd':pos' t=true:=by simp[pos',htp]
         rw[hd']at u1 u2 u3 u4;exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
           ma mb hab g1 g2 u1 u2 u3 u4
     · simp
lemma hit_ht {k z:ℕ} {r:List W} {S:Finset ℕ} {d:Bool} (hr:StOk P T l k z r S) {a b:W} (ha:a ∈ r) (hb:b ∈ r)
   (h:hit (flag false l (wst d l r) a) (flag false l (wst d l r) b)=true):Ht NN m T d S a.s b.s:=by
 obtain⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hit_spec h;have hu:∀ w,∀ i,(Nat.land (sp false l w) (wst d l r)).testBit i=true->AA.testBit i=true:=by
   intro w i hi;simp only[nl,tBA,sp_bit,bAT]at hi;exact (X.lg i hi.1.1).2
 have uq:∀ {w:W} {i:ℕ},w ∈ r->(Nat.land (sp false l w.s) (wst d l r)).testBit i=true ->
     l.testBit i=true/\Uq NN d S w.s i/\w.s.testBit i=true:=by
   intro w i hw hi;have hi2:=hi;simp only[nl,tBA,sp_bit,bAT]at hi2;obtain⟨⟨hl,hs⟩,ho⟩:=hi2;have hsd:sepb NN d w.s i=true:=by
     cases d
     · exact hs
     · exact sepb_weak _ hs
   obtain⟨q1,q2⟩:=uq_of hr.rep hw (d:=d) (l:=l) (i:=i) (by
     simp only[nl,tBA,sp_bit,bAT];exact⟨⟨hl,hsd⟩,ho⟩)
   refine⟨q1,q2,?_⟩
   revert hs;simp only[sepb,cond_false];cases w.s.testBit i<;>simp
 obtain⟨i1,a1,a2,a3⟩:=flag_seg segX_ok (hu a.s) hs1 x1;obtain⟨i2,b1,b2,b3⟩:=flag_seg segX_ok (hu b.s) hs1 x2;obtain⟨j1,c1,c2,c3⟩:=flag_seg segY_ok (hu a.s) hs2 y1;obtain⟨j2,d1,d2,d3⟩:=flag_seg segY_ok (hu b.s) hs2 y2;obtain⟨l1,u1,p1⟩:=uq ha a3;obtain⟨l2,u2,p2⟩:=uq hb b3;obtain⟨l3,u3,p3⟩:=uq ha c3;obtain⟨l4,u4,p4⟩:=uq hb d3
 refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
   exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
   exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
end sound
lemma hits_true {f:ℕ} {m:List ℕ} (h:hits f m=true):∃ e ∈ m,hit f e=true:=by
 by_contra hc
 push Not at hc
 rw[hits_false fun e he=>by simpa using hc e he]at h;simp at h
lemma app_mem {x y:List ℕ} {e:ℕ}:e ∈ app x y<->e ∈ x\/e ∈ y:=by
 induction x with
 | nil=>simp[app]
 | cons a x ih =>
   change e ∈ a :: app x y<->_;simp only[lMC,ih,or_assoc]
def CmOk (F:W->ℕ) (r:List W) (col:ℕ->ℕ) (c:Cm):Prop:=∃ κ ≤ 1,(∀ e ∈ c.a,∃ w ∈ r,F w=e/\col w.s=κ) /\
 ∀ e ∈ c.b,∃ w ∈ r,F w=e/\col w.s=1 - κ
lemma join_false {F:W->ℕ} {r:List W} {col:ℕ->ℕ} {k:List Cm->Bool} {w:W} (hw1:col w.s ≤ 1)
   (hh:∀ w' ∈ r,hit (F w) (F w')=true->col w.s≠col w'.s)
   (hk:∀ cs,(∀ c ∈ cs,CmOk F (w :: r) col c)->k cs=false):∀ (cs:List Cm) (S O:List ℕ) (Q:List Cm),
   (∀ c ∈ cs,CmOk F r col c)->(∀ c ∈ Q,CmOk F (w :: r) col c)->(∀ e ∈ S,∃ w' ∈ w :: r,F w'=e/\col w'.s=col w.s) ->
   (∀ e ∈ O,∃ w' ∈ w :: r,F w'=e/\col w'.s=1 - col w.s)->join k (F w) cs S O Q=false:=by
 intro cs
 induction cs with
 | nil =>
   intro S O Q _ hQ hS hO
   refine hk _ fun c hc=>?_
   simp only[lMC]at hc
   rcases hc with rfl|hc
   · exact⟨col w.s,hw1,hS,hO⟩
   · exact hQ c hc
 | cons c cs ih =>
   intro S O Q hcs hQ hS hO;have hc:=hcs c (by simp);have hcs':∀ c ∈ cs,CmOk F r col c:=fun c' h=>hcs c' (by simp[h]);obtain⟨κ,hκ,ha,hb⟩:=hc;have e:join k (F w) (c :: cs) S O Q=bif hits (F w) c.a then (bif hits (F w) c.b then true else join k (F w) cs (app c.b S) (app c.a O) Q)
       else (bif hits (F w) c.b then join k (F w) cs (app c.a S) (app c.b O) Q else join k (F w) cs S O (c :: Q)):=by
     change (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) (join k (F w) cs S O (c :: Q)) (join k (F w) cs (app c.a S) (app c.b O) Q) (hits (F w) c.b))
       (Bool.rec (motive:=fun _=>Bool) (join k (F w) cs (app c.b S) (app c.a O) Q) true (hits (F w) c.b)) (hits (F w) c.a):Bool)=_
     rw[bR,bR,bR]
   rw[e];have hA:hits (F w) c.a=true->κ=1 - col w.s:=by
     intro h;obtain⟨x,hx,hhx⟩:=hits_true h;obtain⟨w',hw',e1,e2⟩:=ha x hx
     have:=hh w' hw' (by rw[e1];exact hhx)
     omega
   have hB:hits (F w) c.b=true->κ=col w.s:=by
     intro h;obtain⟨x,hx,hhx⟩:=hits_true h;obtain⟨w',hw',e1,e2⟩:=hb x hx
     have:=hh w' hw' (by rw[e1];exact hhx)
     omega
   have up:∀ {κ':ℕ} {L:List ℕ},(∀ e ∈ L,∃ w' ∈ r,F w'=e/\col w'.s=κ')->∀ e ∈ L,∃ w' ∈ w :: r,F w'=e/\col w'.s=κ':=by
     intro κ' L h e he;obtain⟨w',h1,h2⟩:=h e he;exact⟨w',by simp[h1],h2⟩
   cases h1:hits (F w) c.a with
   | true =>
     have k1:=hA h1
     cases h2:hits (F w) c.b with
     | true=>have k2:=hB h2;omega
     | false =>
       simp only[cond_true,cond_false]
       refine ih _ _ _ hcs' hQ ?_ ?_
       · intro e he
         rcases app_mem.1 he with h|h
         · obtain⟨w',q1,q2,q3⟩:=up hb e h;exact⟨w',q1,q2,by omega⟩
         · exact hS e h
       · intro e he
         rcases app_mem.1 he with h|h
         · obtain⟨w',q1,q2,q3⟩:=up ha e h;exact⟨w',q1,q2,by omega⟩
         · exact hO e h
   | false =>
     cases h2:hits (F w) c.b with
     | true =>
       have k2:=hB h2;simp only[cond_true,cond_false]
       refine ih _ _ _ hcs' hQ ?_ ?_
       · intro e he
         rcases app_mem.1 he with h|h
         · obtain⟨w',q1,q2,q3⟩:=up ha e h;exact⟨w',q1,q2,by omega⟩
         · exact hS e h
       · intro e he
         rcases app_mem.1 he with h|h
         · obtain⟨w',q1,q2,q3⟩:=up hb e h;exact⟨w',q1,q2,by omega⟩
         · exact hO e h
     | false =>
       simp only[cond_false]
       refine ih _ _ _ hcs' ?_ hS hO
       intro c' hc';simp only[lMC]at hc'
       rcases hc' with rfl|hc'
       · exact⟨κ,hκ,up ha,up hb⟩
       · exact hQ c' hc'
lemma bip_aux {l o:ℕ} {col:ℕ->ℕ}:∀ (v r:List W) (cs:List Cm),(∀ w ∈ v,col w.s ≤ 1)->(∀ c ∈ cs,CmOk (flag false l o) r col c) ->
   (∀ w ∈ v,∀ w' ∈ r,hit (flag false l o w) (flag false l o w')=true->col w.s≠col w'.s) ->
   v.Pairwise (fun a b=>hit (flag false l o b) (flag false l o a)=true->col b.s≠col a.s)->bip l o v cs=false:=by
 intro v
 induction v with
 | nil=>intros;rfl
 | cons w v ih =>
   intro r cs h1 h2 h3 h4;rw[List.pairwise_cons]at h4;change join (bip l o v) (flag false l o w) cs [flag false l o w] [] []=false
   refine join_false (F:=flag false l o) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
   · intro cs' hcs'
     refine ih (w :: r) cs' (fun x hx=>h1 x (by simp[hx])) hcs' ?_ h4.2
     intro x hx w' hw';simp only[lMC]at hw'
     rcases hw' with rfl|hw'
     · exact h4.1 x hx
     · exact h3 x (by simp[hx]) w' hw'
   · intro e he
     simp only[List.mem_singleton]at he;exact⟨w,by simp,he.symm,rfl⟩
lemma anyE_false:∀ {m:List ℕ},m.Pairwise (fun p q=>hit p q=false)->anyE m=false:=by
 intro m
 induction m with
 | nil=>intro _;rfl
 | cons f t ih =>
   intro h;rw[List.pairwise_cons]at h;change (Bool.rec (motive:=fun _=>Bool) (anyE t) true (hits f t):Bool)=false;rw[bR,hits_false h.1,ih h.2];rfl
lemma rmF_eq (F:W->ℕ) (f:ℕ) (t:List W):rmF f (t.map F)=(t.eraseP (fun q=>hit f (F q))).map F:=by
 induction t with
 | nil=>rfl
 | cons x t ih =>
   change (Bool.rec (motive:=fun _=>List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)):List ℕ)=_;rw[List.eraseP_cons]
   cases h:hit f (F x)
   · simp[ih]
   · simp
lemma eraseP_not {α:Type} {p:α->Bool} {a:α}:∀ {t:List α},t.Nodup->a ∈ t->p a=true->(∀ x ∈ t,p x=true->x=a)->a ∉ t.eraseP p:=by
 intro t
 induction t with
 | nil=>intro _ h;simp at h
 | cons x t ih =>
   intro hn ha hp hx;rw[List.nodup_cons]at hn;rw[List.eraseP_cons]
   cases h:p x
   · have hax:a≠x:=fun e=>by rw[← e,hp]at h;simp at h
     simp only[Bool.false_eq_true,if_false,lMC,not_or];simp only[lMC]at ha;exact⟨hax,ih hn.2 (ha.resolve_left hax) hp fun y hy=>hx y (by simp[hy])⟩
   · have:=hx x (by simp) h
     subst this;simpa using hn.1
lemma star_false {F:W->ℕ} {a:W}:∀ {v:List W},v.Nodup->star (v.map F)=false ->
   ∃ p q:W,[p,q].Sublist v/\hit (F p) (F q)=true/\p≠a/\q≠a:=by
 intro v hn hst
 by_contra hno
 push Not at hno
 have bad:∀ p q:W,[p,q].Sublist v->hit (F p) (F q)=true->p=a\/q=a:=by
   intro p q h1 h2
   by_cases h:p=a
   · exact Or.inl h
   · exact Or.inr (hno p q h1 h2 h)
 clear hno
 have key:star (v.map F)=true:=by
   clear hst
   induction v with
   | nil=>rfl
   | cons w t ih =>
     rw[List.nodup_cons]at hn;have bt:∀ p q:W,[p,q].Sublist t->hit (F p) (F q)=true->p=a\/q=a:=fun p q h=>bad p q (h.cons w);have e:star ((w :: t).map F)=bif hits (F w) (t.map F) then (bif anyE (t.map F) then (bif hits (F w) (rmF (F w) (t.map F)) then false else
         (bif anyE (rmF (F w) (t.map F)) then false else true)) else true) else star (t.map F):=by
       change (Bool.rec (motive:=fun _=>Bool) (star (t.map F)) (Bool.rec (motive:=fun _=>Bool) true (Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool) true false (anyE (rmF (F w) (t.map F)))) false (hits (F w) (rmF (F w) (t.map F)))) (anyE (t.map F))) (hits (F w) (t.map F)):Bool)=_
       rw[bR,bR,bR,bR]
     rw[e];have edge:∀ u:List W,u.Sublist t->a ∉ u->anyE (u.map F)=false:=by
       intro u hu ha
       refine anyE_false ?_
       rw[List.pairwise_map,List.pairwise_iff_forall_sublist];intro p q hpq
       by_contra hc
       rw[Bool.not_eq_false]at hc;have hm:∀ x ∈ [p,q],x ∈ u:=fun x hx=>hpq.subset hx
       rcases bt p q (hpq.trans hu) hc with rfl|rfl
       · exact ha (hm p (by simp))
       · exact ha (hm q (by simp))
     cases h1:hits (F w) (t.map F) with
     | false=>rw[cond_false];exact ih hn.2 bt
     | true =>
       rw[cond_true];have part:∀ q ∈ t,hit (F w) (F q)=true->w=a\/q=a:=fun q hq h=>bad w q ((List.singleton_sublist.2 hq).cons_cons w) h
       by_cases hwa:w=a
       · subst hwa
         rw[edge t (List.Sublist.refl t) hn.1];rfl
       · have pa:∀ q ∈ t,hit (F w) (F q)=true->q=a:=fun q hq h=>(part q hq h).resolve_left hwa
         obtain⟨x,hx,hhx⟩:=hits_true h1;obtain⟨q,hq,rfl⟩:=lMM.1 hx;have hqa:=pa q hq hhx;subst hqa;have hna:q ∉ t.eraseP (fun q=>hit (F w) (F q)):=eraseP_not hn.2 hq hhx pa;rw[rmF_eq,edge _ List.eraseP_sublist hna]
         have:hits (F w) ((t.eraseP (fun q=>hit (F w) (F q))).map F)=false:=by
           refine hits_false fun e he=>?_
           obtain⟨y,hy,rfl⟩:=lMM.1 he
           by_contra hc
           rw[Bool.not_eq_false]at hc;have hyt:y ∈ t:=List.eraseP_sublist.subset hy;exact hna (pa y hyt hc ▸ hy)
         rw[this]
         cases anyE (t.map F)<;>rfl
 rw[key]at hst;simp at hst
lemma flk_eq (l o:ℕ) (v:List W):∀ k,flk l o v k=k (v.map (flag false l o)):=by
 induction v with
 | nil=>intro k;rfl
 | cons w v ih =>
   intro k;change flk l o v (fun r=>k (flag false l o w :: r))=_;rw[ih];rfl
def NK (R:ℕ->ℕ) (m T k' t:ℕ) (S:Finset ℕ):Prop :=
 (∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->S1.card < S.card) /\
 ∀ a S1 k0 t0,k'=k0+1->t=t0+1->Un m a S S1->Live R m T k0 t0 S1->S1.card ≤ S.card
lemma Rep.nodup {v:List W} {S:Finset ℕ} (h:Rep v S):v.Nodup:=List.Nodup.of_map _ h.1
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma nk_ok {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k z v S) (hm:Min R m T k' t S)
   (hx:k' ≤ S.card+t) (hst:flk l (wst (pos' t) l v) v star=false):NK R m T k' t S:=by
 rw[flk_eq]at hst;have hsz:=hm.size;have av:∀ a:ℕ,a ∈ S->∃ p q:ℕ,p ∈ S/\q ∈ S/\p≠q/\p≠a/\q≠a/\Ht NN m T (pos' t) S p q:=by
   intro a ha;obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 ha;obtain⟨p,q,hpq,hh,h1,h2⟩:=star_false (F:=flag false l (wst (pos' t) l v)) (a:=wa) hs.rep.nodup hst;have hp:p ∈ v:=hpq.subset (by simp);have hq:q ∈ v:=hpq.subset (by simp);have hne:p≠q:=by
     have:=hs.rep.nodup.sublist hpq
     simpa using this
   refine⟨p.s,q.s,hs.rep.mem.2 ⟨p,hp,rfl⟩,hs.rep.mem.2 ⟨q,hq,rfl⟩,fun e=>hne (hs.rep.inj hp hq e),fun e=>h1 (hs.rep.inj hp hwa e),
     fun e=>h2 (hs.rep.inj hq hwa e),hit_ht X hs hp hq hh⟩
 have he:∀ t',pos' t=true\/t=t'->pos' t=true\/t'=0:=by
   intro t' h
   rcases h with h|h
   · exact Or.inl h
   · subst h
     rcases Nat.eq_zero_or_pos t with h|h
     · exact Or.inr h
     · exact Or.inl (by simp[pos',h])
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U)->S1=insert (op d a b) U->a ∈ U->b ∉ U->False:=by
   rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
   have hab:=hb.1;have hfS:op d a b ∉ insert a (insert b U):=fun h=>hb.fresh hl hm.2 (sub_C _ _ (by simpa using h));have hf:op d a b ∉ U:=fun h=>hfS (by simp[h]);have eS:insert a (insert b U)=insert b U:=Finset.insert_eq_of_mem (by simp[ha]);obtain⟨x,f,h1,h2,h3⟩:=chrom (N:=NN) (e:=pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl));rw[Finset.card_insert_of_notMem hf]at h1;rw[eS,Finset.card_insert_of_notMem hbU]at hx;obtain⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=av a (by simp)
   have:=ht_bi hab (Or.inr rfl) hl hp hq (fun e=>absurd e hpa) (fun _=>hbU) (fun e=>absurd e hqa) (fun _=>hbU) hh
   have m1:=phi_mem (g:=op d a b) hp;have m2:=phi_mem (g:=op d a b) hq;have hne:(if p=a\/p=b then op d a b else p)≠(if q=a\/q=b then op d a b else q):=by
     simp only[hpa,hqa,false_or];have h1':p=b\/p ∈ U:=by simp at hp;tauto
     have h2':q=b\/q ∈ U:=by simp at hq;tauto
     split_ifs with r s s
     · exact absurd (r.trans s.symm) hpq
     · intro e;exact hf (e ▸ h2'.resolve_left s)
     · intro e;exact hf (e ▸ h1'.resolve_left r)
     · exact hpq
   have k1:=h3 _ m1 _ m2 hne this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
 constructor
 · intro d a b S1 k0 hk' hb hl
   by_contra hc
   obtain⟨hab,U,e1,e2,hal⟩:=id hb;have hfS:op d a b ∉ S:=fun h=>hb.fresh hl (by rw[← hk'];exact hm.2) (sub_C _ _ (by simpa using h));have hf:op d a b ∉ U:=fun h=>hfS (by rw[e1];simp[h]);have hs1:=(hb.min hl (by rw[← hk'];exact hm.2)).size.1;have hcS1:S1.card=U.card+1:=by rw[e2,Finset.card_insert_of_notMem hf]
   by_cases ha:a ∈ U
   · by_cases hbU:b ∈ U
     · have:S=U:=by rw[e1,Finset.insert_eq_of_mem hbU,Finset.insert_eq_of_mem ha]
       rw[this]at hx;omega
     · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
   · by_cases hbU:b ∈ U
     · exact kb d b a S1 k0 hk' hb.symm hl U (by rw[e1,Finset.insert_comm]) (by rw[e2,op_comm]) hbU ha
     · have:S.card=U.card+2:=by
         rw[e1,Finset.card_insert_of_notMem (by simp[hab,ha]),Finset.card_insert_of_notMem hbU]
       omega
 · rintro a S1 k0 t0 rfl rfl hu hl
   by_contra hc
   obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m ∉ U:=fun h=>hu.fresh hl hm.2 (sub_C _ _ (by simp[h]));have ha:a ∈ U:=by
     by_contra ha
     rw[Finset.card_insert_of_notMem hf,Finset.card_insert_of_notMem ha]at hc;omega
   have eS:insert a U=U:=Finset.insert_eq_of_mem ha;obtain⟨x,f,h1,h2,h3⟩:=chrom (N:=NN) (e:=true) hl (hu.min hl hm.2).2 (Or.inl rfl);rw[Finset.card_insert_of_notMem hf]at h1;rw[eS]at hx;obtain⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=av a (by simp);have hpos:pos' (t0+1)=true:=by simp[pos']
   rw[hpos]at hh
   have:=ht_un hp hq (fun e=>absurd e hpa) (fun e=>absurd e hqa) hh
   simp only[hpa,hqa,if_false]at this;have m1:p ∈ insert (a^^^m) U:=by rw[eS]at hp;simp[hp]
   have m2:q ∈ insert (a^^^m) U:=by rw[eS]at hq;simp[hq]
   have k1:=h3 _ m1 _ m2 hpq this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
lemma tst_sound {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k z v S) (hm:Min R m T k' t S) (hk:k' ≤ k) :
   ∃ y,(∀ F:ℕ->Bool,tst (pos' t) l (k+1 - t) v F=F y)/\(y=0\/(y=1/\v.length+t=k/\NK R m T k' t S)):=by
 have hsz:=hm.size;have hcard:=hs.rep.card;have e:∀ F:ℕ->Bool,tst (pos' t) l (k+1 - t) v F=bif Nat.beq v.length (k+1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
     (bif Nat.beq (v.length+1) (k+1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
       (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0):=by
   intro F;change (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (F 0) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
       (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length+1) (k+1 - t)))
     (Bool.rec (motive:=fun _=>Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k+1 - t)):Bool)=_
   rw[bR,bR,bR,bR,bR]
 cases h1:Nat.beq v.length (k+1 - t) with
 | true =>
   have h1':=Nat.eq_of_beq_eq_true h1;have hr:=rect_ok X hs hm hk (by omega);exact⟨0,fun F=>by rw[e,h1,hr];rfl,Or.inl rfl⟩
 | false =>
   cases h2:Nat.beq (v.length+1) (k+1 - t) with
   | false=>exact⟨0,fun F=>by rw[e,h1,h2];rfl,Or.inl rfl⟩
   | true =>
     have h2':=Nat.eq_of_beq_eq_true h2;have hbip:bip l (wst (pos' t) l v) v []=false:=by
       obtain⟨x,f,q1,q2,q3⟩:=chrom (N:=NN) (e:=pos' t) hm.1 hm.2 (by
         rcases Nat.eq_zero_or_pos t with h|h
         · exact Or.inr h
         · exact Or.inl (by simp[pos',h]))
       refine bip_aux (col:=f) v [] [] ?_ (by simp) (by simp) ?_
       · intro w hw
         have:=q2 w.s (hs.rep.mem.2 ⟨w,hw,rfl⟩);omega
       · have hnd:v.Pairwise (fun a b=>a.s≠b.s):=List.pairwise_map.1 hs.rep.1
         refine hnd.imp_of_mem fun {a b} ha hb hab hh=>?_
         exact q3 b.s (hs.rep.mem.2 ⟨b,hb,rfl⟩) a.s (hs.rep.mem.2 ⟨a,ha,rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
     cases h3:flk l (wst (pos' t) l v) v star with
     | true=>exact⟨0,fun F=>by rw[e,h1,h2,hbip,h3];rfl,Or.inl rfl⟩
     | false=>exact⟨1,fun F=>by rw[e,h1,h2,hbip,h3];rfl,Or.inr ⟨rfl,by omega,nk_ok X hs hm (by omega) h3⟩⟩
lemma cv_ok {t k k' z:ℕ} {v:List W} {S:Finset ℕ} {b:Bool} (hs:StOk P T l k z v S) (hl:Live R m T k' t S)
   (h:cv (pos' t) l v b=false):b=false:=by
 have hcov:Nat.beq (cov (pos' t) l v) l=true:=by
   rw[nBE];apply Nat.eq_of_testBit_eq;intro i
   cases hli:l.testBit i with
   | false =>
     by_contra hc
     obtain⟨w,_,hw⟩:=(cov_bit _ _ _ _).1 (by simpa using hc);rw[sp_bit,hli]at hw;simp at hw
   | true =>
     rw[cov_bit];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i hli;obtain⟨w,hw,hs1⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=hs.rep.mem.1 hw;exact⟨w',hw',by rw[sp_bit,hli,hs1];rfl⟩
 simp only[cv,bR,hcov,cond_true]at h
 cases hp:pos' t<;>rw[hp]at h<;>simpa using h
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma gate_sound {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
   (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hd:d=pos' t) (hn:n=v.length)
   (hSe:S'.card ≤ e) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a ∈ v) (hc:c ∈ v)
   (hp:pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false) :
   ∃ z' r,f z' r=false/\StOk P T l k z' r S'/\∀ w ∈ r,w=opW d' a c\/w ∈ v:=by
 subst hd hn;have hmin:=hb.min hl hm.2;have hpos:=hl.pos;have hfr:=hb.fresh hl hm.2;have hosS:∀ w ∈ v,w.s≠(opW d' a c).s:=fun w hw e=>hfr (by
   rw[← opW_s,← e];exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have ho0:(opW d' a c).s≠0:=fun e=>hfr (by rw[← opW_s,e];simp[C]);have ho1:(opW d' a c).s≠m:=fun e=>hfr (by rw[← opW_s,e];simp[C]);obtain⟨r0,hr0,hins⟩:=ins_spec (opW d' a c) v hosS;obtain⟨s1,s2,s3,s4⟩:=shape_all hosS hr0 hs.rep.1 ha hc hb.1;have hp:=pair_false hp d'
 generalize hoa:dfc (pos' t) d' l (wst (pos' t) l v) a c=da at hp
 generalize hoc:dfc (pos' t) d' l (wst (pos' t) l v) c a=dc at hp
 have filt:∀ {x y:W},(∀ i,(Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i=true->bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) ->
     dfc (pos' t) d' l (wst (pos' t) l v) x y=0:=by
   intro x y hu;unfold dfc
   generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)=u at *
   cases d'
   · simp only[Bool.cond_false,nl,nx]at hu ⊢
     apply Nat.eq_of_testBit_eq;intro i
     have:=hu i
     rw[tBX,tBA];cases h1:u.testBit i<;>simp_all
   · simp only[Bool.cond_true,nl,nsr]at hu ⊢
     apply Nat.eq_of_testBit_eq;intro i
     have:=hu i
     rw[tBA,Nat.testBit_shiftRight];cases h1:u.testBit i<;>simp_all
 have fa:a.s ∉ S'->da=0:=fun h=>by
   rw[← hoa];exact filt fun i hi=>drop_ok X hs.rep hb hl ha h hi
 have fc:c.s ∉ S'->dc=0:=fun h=>by
   rw[← hoc];exact filt fun i hi=>drop_ok X hs.rep hb.symm hl hc h hi
 have b0:∀ {q:ℕ},q=0->Nat.beq q 0=true:=fun h=>by rw[h];rfl
 have hput:∀ h,put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h=h r0:=fun h=>by
   rw[put_eq (by cases d'<;>rfl) (by cases d'<;>rfl) ho0 ho1,hins]
 have hv2:2 ≤ v.length:=by
   rw[← hs.rep.card]
   have:({a.s,c.s}:Finset ℕ) ⊆ S:=by
     intro x hx;simp at hx;rcases hx with rfl|rfl;exacts [hb.sub.1,hb.sub.2.1]
   have h2:=Finset.card_le_card this;rwa[Finset.card_pair hb.1]at h2
 have hpr:Nat.pred v.length+1=v.length:=by simp[Nat.pred_eq_sub_one];omega
 have main:∀ {ka kc:Bool} {r:List W},ka=decide (a.s ∈ S')->kc=decide (c.s ∈ S')->Shape (opW d' a c) a c v ka kc r ->
     r.length=S'.card/\StOk P T l k (z+(a.c&&&c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' /\
     ∀ w ∈ r,w=opW d' a c\/w ∈ v:=by
   intro ka kc r h1 h2 h3
   have:=(bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
   exact⟨this.rep.card.symm,this,fun w hw=>h3.mem hw⟩
 have hguard:Nat.beq (Nat.land (z+(a.c&&&c.c) - (opW d' a c).c) g) g=true:=by
   by_cases q1:a.s ∈ S'<;>by_cases q2:c.s ∈ S'
   · exact (bi_st X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s4).2
   · exact (bi_st X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s2).2
   · exact (bi_st X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s3).2
   · exact (bi_st X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s1).2
 have fin:∀ {z':ℕ} {r:List W} {mk:(List W->Bool)->Bool},(∀ h,mk h=h r)->StOk P T l k z' r S'->(∀ w ∈ r,w=opW d' a c\/w ∈ v) ->
     child f g mk z'=false->∃ z' r,f z' r=false/\StOk P T l k z' r S'/\∀ w ∈ r,w=opW d' a c\/w ∈ v :=
   fun {z' r mk} h1 h2 h3 h4=>⟨z',r,child_sound X h1 h2 hmin hk h4,h2,h3⟩
 by_cases q1:a.s ∈ S'<;>by_cases q2:c.s ∈ S'
 · obtain⟨c1,c3,c4⟩:=main (by simp[q1]) (by simp[q2]) s4
   have hlen:=s4.len;simp at hlen;have hmid:=mid_false (modeF_false hp (fun h=>by omega) (fun h=>by omega)) hguard
   exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
 · obtain⟨c1,c3,c4⟩:=main (by simp[q1]) (by simp[q2]) s2
   have hlen:=s2.len;simp only[Bool.cond_true,Bool.cond_false]at hlen;have hmid:=mid_false (modeF_false hp (fun h=>by omega) (fun h=>Or.inr (fc q2))) hguard
   exact fin (fun h=>by rw[hput,rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
 · obtain⟨c1,c3,c4⟩:=main (by simp[q1]) (by simp[q2]) s3
   have hlen:=s3.len;simp only[Bool.cond_true,Bool.cond_false]at hlen;have hmid:=mid_false (modeF_false hp (fun h=>by omega) (fun h=>Or.inl (fa q1))) hguard
   exact fin (fun h=>by rw[hput,rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
 · obtain⟨c1,c3,c4⟩:=main (by simp[q1]) (by simp[q2]) s1
   have hlen:=s1.len;simp only[Bool.cond_false]at hlen;have hmid:=mid_false (modeF_false hp (fun h=>⟨fa q1,fc q2⟩) (fun h=>Or.inl (fa q1))) hguard;exact fin (fun h=>by rw[hput,rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
def notW (m:ℕ) (a:W):W:=⟨a.s^^^m,a.b,a.a,a.c,0⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma un_st {k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {a:W} {ka:Bool}
   (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k' ≤ k) (hb:Un m a.s S S')
   (hl:Live R m T k' t S') (ha:a ∈ v) (hka:ka=decide (a.s ∈ S'))
   (hsh:bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
   StOk P T l k (z - a.c - (bif ka then a.c else 0)) r S':=by
 obtain⟨b,hb15,hcl,hz⟩:=hs.bud;have hle:=cnt_le X hs.rep hs.wok hcl hm (by omega);have hfr:=hb.fresh hl hm.2;have hfS:a.s^^^m ∉ S:=fun h=>hfr (sub_C _ _ (by simpa using h));have wa:=hs.wok a ha;have haS:a.s ∈ S:=hb.sub.1;have wo:WOk P (notW m a):=by
   refine⟨wa.pb,wa.pa,by rw[Nat.or_comm];exact wa.ec,fun j hj h=>?_,fun j hj h=>?_⟩
   · change (a.s^^^m)&&&_=_
     rw[and_neg (X.hP j hj).1,wa.cb j hj h];simp
   · change (a.s^^^m)&&&_=_
     rw[and_neg (X.hP j hj).1,wa.ca j hj h];simp
 have hov:((notW m a :: v).map W.s).Nodup:=by
   simp only[List.map_cons,List.nodup_cons]
   refine⟨fun hm=>hfS ?_,hs.rep.1⟩
   rw[← hs.rep.2];simpa[notW] using hm
 have hov2:∀ x,x ∈ (notW m a :: v).map W.s<->x=a.s^^^m\/x ∈ S:=fun x=>by
   rw[← hs.rep.2];simp[notW]
 have hS':∀ x,x ∈ S'<->x=a.s^^^m\/(x ∈ S/\(x=a.s->ka=true)):=by
   intro x;obtain⟨U,e1,e2⟩:=hb;rw[e2,Finset.mem_insert]
   constructor
   · rintro (h|h)
     · exact Or.inl h
     · refine Or.inr ⟨by rw[e1];simp[h],?_⟩
       rintro rfl;rw[hka,e2];simp[h]
   · rintro (h|⟨h,f1⟩)
     · exact Or.inl h
     · rw[e1]at h;simp only[Finset.mem_insert]at h
       rcases h with h|h
       · have:=f1 h;rw[hka,decide_eq_true_eq,e2,Finset.mem_insert]at this;rw[h];exact this
       · exact Or.inr h
 have hne:a.s≠a.s^^^m:=fun e=>hfS (e ▸ haS);have hrep:Rep r S':=by
   cases hkk:ka with
   | true =>
     rw[hkk]at hsh hS';have hn:=(hsh.map W.s).nodup_iff.2 hov
     refine⟨hn,Finset.ext fun x=>?_⟩
     rw[lMT,(hsh.map W.s).mem_iff,hov2,hS'];simp
   | false =>
     rw[hkk]at hsh hS';have hn:=(hsh.map W.s).nodup_iff.2 hov;simp only[List.map_cons,List.nodup_cons]at hn
     refine⟨hn.2,Finset.ext fun x=>?_⟩
     have hx:=(hsh.map W.s).mem_iff (a:=x);rw[hov2]at hx;simp only[List.map_cons,lMC]at hx;rw[lMT,hS']
     constructor
     · intro h1
       rcases hx.1 (Or.inr h1) with e|e
       · exact Or.inl e
       · exact Or.inr ⟨e,fun e=>absurd (e ▸ h1) hn.1⟩
     · rintro (e|⟨e,f1⟩)
       · exact (hx.2 (Or.inl e)).resolve_left fun e'=>hne (e'.symm.trans e)
       · exact (hx.2 (Or.inr e)).resolve_left fun e'=>by simpa using f1 e'
 have hmem:∀ w ∈ r,w=notW m a\/w ∈ v:=by
   intro w hw
   have:w ∈ notW m a :: v:=by
     cases hkk:ka<;>rw[hkk]at hsh
     · exact List.Perm.subset hsh (by simp[hw])
     · exact List.Perm.subset hsh hw
   simpa using this
 have hcnt:∀ j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:=by
   intro j;have ef:fl (notW m a) j=fl a j:=rfl
   cases hkk:ka<;>rw[hkk]at hsh
   · have:=cnt_perm hsh j;simp only[cnt_cons,ef]at this;simp;omega
   · have:=cnt_perm hsh j;simp only[cnt_cons,ef]at this;simp;omega
 have hwok:∀ w ∈ r,WOk P w:=fun w hw=>(hmem w hw).elim (fun e=>e ▸ wo) (hs.wok w);have hgood:∀ w ∈ r,Good l w.s:=fun w hw=>by
   rcases hmem w hw with rfl|h
   · have hg:=hs.good a ha
     refine⟨fun i j h h1 h2=>?_,fun i j h h1 h2=>?_⟩
     · change (a.s^^^m).testBit i=(a.s^^^m).testBit j
       rw[tBX,tBX,hg.1 i j h h1 h2,(X.lg i h1).1.1,(X.lg j h2).1.1]
     · change (a.s^^^m).testBit (NN+i)=(a.s^^^m).testBit (NN+j)
       rw[tBX,tBX,hg.2 i j h h1 h2,(X.lg i h1).1.2.1,(X.lg j h2).1.2.1]
   · exact hs.good w h
 let b':ℕ->ℕ:=fun j=>b j - fl a j
 have hcl':Cl P T k b' S':=by
   intro j hj q hq hsol;have hl1:=hle j hj;have h2:=cnt_one ha hs.rep.1 j;simp only[b']at hq
   by_cases hkill:a.c.testBit (5*j)=true
   · refine hcl j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol)
     have:fl a j=1:=by simp[fl,hkill]
     omega
   · refine hcl j hj (q+1) ?_ (hb.im (X.hP j hj).1 hsol)
     have e1:fl a j=0:=by simp[fl,hkill]
     omega
 have hle':=cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
 refine⟨hrep,hwok,hgood,b',fun j hj=>?_,hcl',?_⟩
 · have:=hb15 j hj;simp only[b'];omega
 · have ea:(bif ka then a.c else 0)=pk P.length (fun j=>bif ka then fl a j else 0):=by
     cases ka
     · simp[pk]
     · exact fl_pk wa
   have le1:∀ j,(bif ka then fl a j else 0) ≤ 1:=fun j=>by cases ka<;>simp[fl_le]
   rw[ea,hz]
   conv_lhs=>rw[fl_pk wa]
   rw[pk_sub,pk_sub]
   · refine pk_congr fun j hj=>?_
     have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_one ha hs.rep.1 j;have q4:=hb15 j hj;have q5:=hcnt j;have q6:=fl_le a j;simp only[b']at q2 ⊢
     cases ka<;>simp at q5 ⊢<;>omega
   · intro j hj;have:=hle j hj;have:=le1 j;have:=fl_le a j;omega
   · intro j hj;have:=hle j hj;have:=fl_le a j;omega
end sound
lemma nots_false {f:ℕ->ℕ->List W->Bool} {m g e n z q:ℕ} {v r:List W} (h:nots f m g e n z q v r=false)
   {a:W} (ha:a ∈ r) (hq:a.s+1≠q):ins (notW m a) v (fun v =>
     (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm a.s a.s v) (z - a.c) else false) then true else
     (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c - a.c) else false)))=false:=by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
   change (Bool.rec (motive:=fun _=>Bool) (nots f m g e n z q v r) true (Bool.rec (motive:=fun _=>Bool)
     (st (Nat.xor w.s m) (fun s=>st (Nat.sub z w.c) (fun z=>ins ⟨s,w.b,w.a,w.c,0⟩ v (fun v =>
       Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false
         (child (f s) g (fun h=>h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
         (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)):Bool)=false at h
   rw[bR,bR]at h;simp only[st_eq,bR]at h;simp only[lMC]at ha
   rcases ha with rfl|ha
   · rw[Bool.eq_false_iff.2 fun h=>hq (Nat.eq_of_beq_eq_true h),Bool.cond_false]at h
     cases hh:ins (notW m a) v (fun v =>
       (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm a.s a.s v) (z - a.c) else false) then true else
       (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c - a.c) else false))) with
     | false=>rfl
     | true =>
       have h:(bif ins (notW m a) v (fun v =>
         (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm a.s a.s v) (z - a.c) else false) then true else
         (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c - a.c) else false))) then true
         else nots f m g e n z q v r)=false:=h
       rw[hh]at h;simp at h
   · refine ih ?_ ha
     revert h
     cases nots f m g e n z q v r<;>simp
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma nots_sound {f:ℕ->ℕ->List W->Bool} {e n z q t k k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
   (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k' ≤ k) (hn:n=v.length)
   (hSe:S'.card ≤ e) (hb:Un m a.s S S') (hl:Live R m T k' t S') (ha:a ∈ v) (hq:a.s+1≠q) {rr:List W} (har':a ∈ rr)
   (hp:nots f m g e n z q v rr=false):∃ z' r,f (a.s^^^m) z' r=false/\StOk P T l k z' r S'/\∀ w ∈ r,w=notW m a\/w ∈ v:=by
 subst hn;have hmin:=hb.min hl hm.2;have hfr:=hb.fresh hl hm.2;have hosS:∀ w ∈ v,w.s≠(notW m a).s:=fun w hw e=>hfr (by
   change a.s^^^m ∈ _
   have:w.s=a.s^^^m:=e
   rw[← this];exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain⟨r0,hr0,hins⟩:=ins_spec (notW m a) v hosS;have h:=nots_false hp har' hq;rw[hins]at h;have hl0:r0.length=v.length+1:=by rw[hr0.length_eq];simp
 have hnd:(r0.map W.s).Nodup:=by
   refine (hr0.map W.s).nodup_iff.2 ?_
   simp only[List.map_cons,List.nodup_cons,lMM,not_exists,not_and];exact⟨fun w hw=>hosS w hw,hs.rep.1⟩
 have har:a ∈ r0:=hr0.symm.subset (by simp[ha]);have hmem:∀ w ∈ r0,w=notW m a\/w ∈ v:=fun w hw=>by simpa using hr0.subset hw
 by_cases q1:a.s ∈ S'
 · have hst:=un_st X hs hm hk hb hl ha (ka:=true) (by simp[q1]) hr0
   have hc:=hst.rep.card;have hb1:Nat.ble (v.length+1) e=true:=Nat.ble_eq_true_of_le (by omega);rw[hb1]at h;have h:child (f (a.s^^^m)) g (fun h=>h r0) (z - a.c - a.c)=false:=by
     revert h;simp only[Bool.cond_true]
     cases child (f (a.s^^^m)) g (fun h=>h r0) (z - a.c - a.c)<;>simp
   exact⟨_,_,child_sound X (fun h=>rfl) hst hmin hk h,hst,hmem⟩
 · have hperm:(a :: r0.filter (fun w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (notW m a :: v):=by
     rw[filter1];exact (filter_perm hnd har).trans hr0
   have hst:=un_st X hs hm hk hb hl ha (ka:=false) (by simp[q1]) hperm;simp only[Bool.cond_false,Nat.sub_zero]at hst;have hc:=hst.rep.card;have hlen:=hperm.length_eq;simp only[List.length_cons]at hlen;have hb1:Nat.ble v.length e=true:=Nat.ble_eq_true_of_le (by omega);rw[hb1]at h;have h:child (f (a.s^^^m)) g (rm a.s a.s r0) (z - a.c)=false:=by
     revert h;simp only[Bool.cond_true]
     cases child (f (a.s^^^m)) g (rm a.s a.s r0) (z - a.c)<;>simp
   exact⟨_,_,child_sound X (rm_eq _ _ _) hst hmin hk h,hst,fun w hw=>hmem w (mF hw)⟩
end sound
lemma scan_false {p:X->Bool} {xs:List X} (h:scan p xs=false):∀ c ∈ xs,p c=false:=by
 induction xs with
 | nil=>simp
 | cons a r ih =>
   change (Bool.rec (motive:=fun _=>Bool) (scan p r) true (p a):Bool)=false at h;rw[bR]at h;intro c hc;simp only[lMC]at hc
   rcases hc with rfl|hc
   · revert h;cases p c<;>simp
   · refine ih ?_ c hc
     revert h;cases scan p r<;>simp
lemma pairs_false {h:X->X->Bool} {xs:List X} (hp:pairs h xs=false):xs.Pairwise (fun a c=>h a c=false):=by
 induction xs with
 | nil=>simp
 | cons a r ih =>
   change (Bool.rec (motive:=fun _=>Bool) (pairs h r) true (scan (h a) r):Bool)=false at hp;rw[bR]at hp;rw[List.pairwise_cons]
   constructor
   · apply scan_false;revert hp;cases scan (h a) r<;>simp
   · apply ih;revert hp;cases pairs h r<;>simp
lemma beq_f {x y:ℕ} (h:x≠y):Nat.beq x y=false:=Bool.eq_false_iff.2 fun h'=>h (Nat.eq_of_beq_eq_true h')
lemma pairsP_false {h:X->X->Bool} {xs:List X} {q:ℕ} {a c:X} (hp:pairsP q h xs=false) (ha:a ∈ xs) (hq:a.s=q)
   (hc:c ∈ xs) (hcq:c.s≠q):h a c=false:=by
 have h1:=scan_false hp a ha;simp only[bR]at h1;rw[hq,Nat.beq_refl,Bool.cond_true]at h1;have h2:=scan_false h1 c hc
 beta_reduce at h2
 rwa[beq_f hcq,Bool.cond_false]at h2
lemma pairsQ_false {h:X->X->Bool} {xs:List X} {q q':ℕ} {a c:X} (hp:pairsQ q q' h xs=false) (ha:a ∈ xs) (hq:a.s=q)
   (hc:c ∈ xs) (hcq:c.s=q'):h a c=false:=by
 have h1:=scan_false hp a ha;simp only[bR]at h1;rw[hq,Nat.beq_refl,Bool.cond_true]at h1;have h2:=scan_false h1 c hc
 beta_reduce at h2
 rwa[hcq,Nat.beq_refl,Bool.cond_true]at h2
lemma pos_eq (t:ℕ):pos t=pos' t:=by cases t<;>simp[pos,pos']
lemma fr_mem {xs:List X} {a:X} (ha:a ∈ xs) (h:a.w.r=0):a ∈ fr xs:=by
 induction xs with
 | nil=>simp at ha
 | cons x xs ih =>
   change a ∈ Bool.rec (motive:=fun _=>List X) (fr xs) (x :: fr xs) (Nat.beq x.w.r 0);simp only[lMC]at ha
   rcases ha with rfl|ha
   · rw[h];simp
   · cases Nat.beq x.w.r 0
     · exact ih ha
     · exact List.mem_cons_of_mem _ (ih ha)
lemma fs_mem {xs:List X} {a:X} (ha:a ∈ xs) (h:a.w.r≠0):a ∈ fs xs:=by
 induction xs with
 | nil=>simp at ha
 | cons x xs ih =>
   change a ∈ Bool.rec (motive:=fun _=>List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0);simp only[lMC]at ha
   rcases ha with rfl|ha
   · rw[beq_f h];simp
   · cases Nat.beq x.w.r 0
     · exact List.mem_cons_of_mem _ (ih ha)
     · exact ih ha
lemma pairs_any {h:X->X->Bool} {xs:List X} (hp:pairs h xs=false) {a c:X} (ha:a ∈ xs) (hc:c ∈ xs) (hne:a≠c) :
   h a c=false\/h c a=false:=by
 have hpw:=pairs_false hp
 have:Std.Symm (fun a c:L_meta_59437.X=>h a c=false\/h c a=false):=⟨fun a b h=>h.symm⟩
 exact (hpw.imp (S:=fun a c=>h a c=false\/h c a=false) fun h=>Or.inl h).forall ha hc hne
lemma pairsN_false {h:X->X->Bool} {xs:List X} (hp:pairsN h xs=false) {a c:X} (ha:a ∈ xs) (hc:c ∈ xs) (hne:a≠c)
   (hr:a.w.r=0\/c.w.r=0):h a c=false\/h c a=false:=by
 simp only[pairsN,bR]at hp
 cases h1:pairs h (fr xs) with
 | true=>rw[h1]at hp;simp at hp
 | false =>
   rw[h1,cond_false]at hp
   by_cases hra:a.w.r=0
   · by_cases hrc:c.w.r=0
     · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
     · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
   · have hrc:=hr.resolve_left hra
     exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
def Cod (R:ℕ->ℕ) (v:List W):Prop:=∀ w ∈ v,w.r=0\/w.r=R w.s
def RR (R:ℕ->ℕ):Prop:=∀ d a b,R a≠0->R b≠0->¬ Al R d a b
lemma opW_r (d:Bool) (a c:W):(opW d a c).r=0:=by cases d<;>rfl
lemma mv_false (F:ℕ->ℕ->ℕ->List W->Bool) (l m g k t z:ℕ) (v:List W) (y:ℕ) (h:mv F l m g k t z v y=false) :
   node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN=false /\
   ∀ s,t=s+1->nots (fun q z v=>cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
     bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
     else prd s (fun s=>nots (fun q' z v=>cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
       node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
       m g (k - 1 - s - y) v.length z (q+1) v v)))) m g (k - s - y) v.length z 0 v v=false:=by
 change (Bool.rec (motive:=fun _=>Bool) (prd t (fun s=>nots (fun q z v=>cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
     (Bool.rec (motive:=fun _=>Bool) (prd s (fun s=>nots (fun q' z v=>cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
       node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
       m g (k - 1 - s - y) v.length z (q+1) v v)) true
       (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)):Bool)))) m g (k - s - y) v.length z 0 v v)) true
     (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN):Bool)=false at h
 simp only[bR,pos_eq]at h
 cases h1:node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
 | true=>rw[h1]at h;simp at h
 | false =>
   rw[h1,Bool.cond_false]at h
   refine⟨rfl,?_⟩
   rintro s rfl
   exact h
lemma NK.sizeB {m T k k' t:ℕ} {S S1:Finset ℕ} {d:Bool} {a b n y:ℕ} (hn:S.card=n) (hm:Min R m T (k'+1) t S) (hk:k'+1 ≤ k)
   (hb:Bi R d a b S S1) (hl:Live R m T k' t S1) (hy:y=0\/(y=1/\n+t=k/\NK R m T (k'+1) t S)):S1.card ≤ k - t - y:=by
 have hs:=(hb.min hl hm.2).size.1
 rcases hy with rfl|⟨rfl,h1,h2⟩
 · omega
 · have:=h2.1 d a b S1 k' rfl hb hl;omega
lemma NK.sizeU {m T k k' t:ℕ} {S S1:Finset ℕ} {a n y:ℕ} (hn:S.card=n) (hm:Min R m T (k'+1) (t+1) S) (hk:k'+1 ≤ k)
   (hb:Un m a S S1) (hl:Live R m T k' t S1) (hy:y=0\/(y=1/\n+(t+1)=k/\NK R m T (k'+1) (t+1) S)):S1.card ≤ k - t - y:=by
 have hs:=(hb.min hl hm.2).size.1
 rcases hy with rfl|⟨rfl,h1,h2⟩
 · omega
 · have:=h2.2 a S1 k' t rfl rfl hb hl;omega
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma node_bi {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
   {go:(L_meta_59437.X->L_meta_59437.X->Bool)->List L_meta_59437.X->Bool}
   (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hd:d=pos' t) (hn:n=v.length)
   (hSe:S'.card ≤ e) (hb:Bi R d' x y S S') (hl:Live R m T k' t S')
   (hgo:∀ h xs,go h xs=false->∀ a c:W,a ∈ v->c ∈ v->a.s=x->c.s=y->xs=v.map (mkx d l (wst d l v)) ->
     h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false\/h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
   (hp:node f d l m g e n z v go=false):∃ z' r,f z' r=false/\StOk P T l k z' r S'/\∀ w ∈ r,(w.s=op d' x y/\w.r=0)\/w ∈ v:=by
 rw[node_eq]at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=gate_sound X hs hm hk hd hn hSe hb hl ha hc h
   exact⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw[e,opW_s],by rw[e,opW_r]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
   exact⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw[e,opW_s,op_comm],by rw[e,opW_r]⟩) id⟩
lemma mv_sound (hR:RR R) {F:ℕ->ℕ->ℕ->List W->Bool}
   (hF:∀ (k t z:ℕ) (v:List W) (S:Finset ℕ),F k t z v=false->StOk P T l k z v S->Cod R v->∀ k' ≤ k,¬ Min R m T k' t S)
   {k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k z v S) (hcod:Cod R v) (hlen:2 ≤ v.length)
   (h:mv F l m g k t z v y=false):∀ k' ≤ k,Min R m T k' t S->(y=0\/(y=1/\v.length+t=k/\NK R m T k' t S))->False:=by
 intro k' hk hm hy;obtain⟨hA,hN⟩:=mv_false F l m g k t z v y h;have hcard:=hs.rep.card;have codB:∀ {v r:List W} {o:ℕ},Cod R v->(∀ w ∈ r,(w.s=o/\w.r=0)\/w ∈ v)->Cod R r:=by
   intro v r o hv hr w hw
   rcases hr w hw with ⟨_,h⟩|h
   · exact Or.inl h
   · exact hv w h
 have codU:∀ {v r:List W} {a:W},Cod R v->(∀ w ∈ r,w=notW m a\/w ∈ v)->Cod R r:=by
   intro v r o hv hr w hw
   rcases hr w hw with h|h
   · exact Or.inl (by rw[h];rfl)
   · exact hv w h
 rcases first_move k' t S hm (by omega) with
   ⟨k0,d,a,b,S1,rfl,hb,hl⟩|⟨k0,t0,a,d,c,S1,S2,rfl,rfl,hu,hb,hl⟩ |
   ⟨k0,t0,a,a',d,S1,S2,S3,rfl,rfl,hu,hne,hu',hb,hl⟩
 · obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
   obtain⟨z',r,hf,hst,hmem⟩:=node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs=>by
     subst hxs
     refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
     · intro e
       have:a.s=c.s:=congrArg L_meta_59437.X.s e
       exact hb.1 (by rw[← hax,← hcy,this])
     · by_contra hc'
       push Not at hc'
       obtain⟨_,U,_,_,hal⟩:=hb;have h1:a.r=R a.s:=(hcod a ha).resolve_left hc'.1;have h2:c.r=R c.s:=(hcod c hc).resolve_left hc'.2;have g1:a.r≠0:=hc'.1;have g2:c.r≠0:=hc'.2;rw[← hax,← hcy]at hal;exact hR _ _ _ (by rw[← h1];exact g1) (by rw[← h2];exact g2) hal) hA
   exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
 · obtain⟨k,rfl⟩:∃ j,k=j+2:=⟨k - 2,by omega⟩
   have hl1:=hb.live hl;obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hu.sub.1;have h2:=hN t0 rfl;obtain⟨z1,r1,hf1,hst1,hmem1⟩:=nots_sound X (k:=k+1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2;have hm1:=hu.min hl1 hm.2;have hf1:=cv_ok X hst1 hl1 hf1;obtain⟨y1,hF1,hy1⟩:=tst_sound X hst1 hm1 (by omega);have hf1:=(hF1 _).symm.trans hf1
   beta_reduce at hf1
   rw[Bool.cond_eq_ite]at hf1
   split_ifs at hf1 with hf2
   rw[Bool.not_eq_true]at hf2;obtain⟨z',r,hf,hst,hmem⟩:=node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs=>by
     subst hxs;exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e=>hb.1 (by rw[← hcy,← e];rfl)))) hf2
   exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
 · obtain⟨k,rfl⟩:∃ j,k=j+3:=⟨k - 3,by omega⟩
   have hl1:=hb.live hl;have hl2:=hu'.live hl1;obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hu.sub.1;have h2:=hN (t0+1) rfl;obtain⟨z1,r1,hf1,hst1,hmem1⟩:=nots_sound X (k:=k+2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2;have hm1:=hu.min hl2 hm.2;have hf1:=cv_ok X hst1 hl2 hf1;obtain⟨y1,hF1,hy1⟩:=tst_sound X hst1 hm1 (by omega);have hf1:=(hF1 _).symm.trans hf1
   beta_reduce at hf1
   rw[Bool.cond_eq_ite]at hf1
   split_ifs at hf1 with hf2
   obtain⟨wa',hwa',rfl⟩:=hst1.rep.mem.1 hu'.sub.1;obtain⟨z2,r2,hf3,hst2,hmem2⟩:=nots_sound X (k:=k+1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1;have hm2:=hu'.min hl1 hm1.2;have hf3:=cv_ok X hst2 hl1 hf3;obtain⟨y2,hF3,hy2⟩:=tst_sound X hst2 hm2 (by omega);have hf3:=(hF3 _).symm.trans hf3
   beta_reduce at hf3
   obtain⟨z',r,hf,hst,hmem⟩:=node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs=>by
     subst hxs;exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
   exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR:RR R):∀ (fuel k t z:ℕ) (v:List W) (S:Finset ℕ),look l m g fuel k t z v=false->StOk P T l k z v S->Cod R v ->
   ∀ k' ≤ k,¬ Min R m T k' t S:=by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;simp[look]at h
 | succ fuel ih =>
   intro k t z v S h hs hcod k' hk hm;change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y=>mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1):Bool)=false at h;rw[bR,pos_eq]at h
   cases h0:Nat.ble v.length 1 with
   | true=>rw[h0]at h;simp at h
   | false =>
     rw[h0,cond_false]at h;have hlen:2 ≤ v.length:=by
       by_contra hc
       rw[Nat.ble_eq_true_of_le (by omega)]at h0;simp at h0
     obtain⟨y,hFy,hyk⟩:=tst_sound X hs hm hk;have hy:=(hFy _).symm.trans h
     beta_reduce at hy
     exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
lemma Live.W {m T k t:ℕ} {S:Finset ℕ} {Q:Set ℕ} (hl:Live R m T k t S) (hQ:(S:Set ℕ) ⊆ Q):Sol Z0 m T k Q:=hl.sol.mono le_rfl hQ
lemma front {m T:ℕ} (hR:∀ d a b,(R a=0\/R b=0)->Al R d a b) {k t:ℕ} {S:Finset ℕ} (hl:Live Z0 m T k t S)
   (hm:∀ q < k,¬ Sol Z0 m T q (C m ({x|R x≠0} ∪ (S:Set ℕ)))) :
   Live R m T k t S\/∃ k0 d a b S1,k=k0+1/\R a≠0/\R b≠0/\Bi Z0 d a b S S1/\Live Z0 m T k0 t S1:=by
 induction hl with
 | stop=>exact Or.inl .stop
 | @un k t a U hl ih =>
   set Q:Set ℕ:={x|R x≠0} with hQ;have hfr:a^^^m ∉ C m (Q ∪ ((insert a U:Finset ℕ):Set ℕ)):=by
     intro hg;apply hm k (by omega)
     refine hl.sol.mono le_rfl fun x hx=>?_
     simp only[Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe]at hx
     rcases hx with rfl|hx
     · exact hg
     · exact Or.inl (Or.inr (by simp[hx]))
   have hfU:a^^^m ∉ U:=fun h=>hfr (Or.inl (Or.inr (by simp[h])));have hfR:R (a^^^m)=0:=by
     by_contra h;exact hfr (Or.inl (Or.inl h))
   have hm':∀ q < k,¬ Sol Z0 m T q (C m (Q ∪ ((insert (a^^^m) U:Finset ℕ):Set ℕ))):=by
     intro q hq hs
     refine hm (q+1) (by omega) (.un (a:=a) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl ?_))
     rintro x ((hx|hx)|hx)
     · exact Or.inr (Or.inl (Or.inl hx))
     · simp only[Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe]at hx
       rcases hx with rfl|hx
       · exact Or.inl rfl
       · exact Or.inr (Or.inl (Or.inr (by simp[hx])))
     · exact Or.inr (Or.inr hx)
   rcases ih hm' with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal⟩,hl1⟩
   · exact Or.inl (.un h)
   · have nx:x≠a^^^m:=fun e=>hx (e ▸ hfR)
     have ny:y≠a^^^m:=fun e=>hy (e ▸ hfR);have hmV:a^^^m ∈ V:=by
       have:a^^^m ∈ insert x (insert y V):=by rw[← e1];simp
       simp at this
       rcases this with h|h|h
       · exact absurd h.symm nx
       · exact absurd h.symm ny
       · exact h
     have eU:U=insert x (insert y (V.erase (a^^^m))):=by
       ext z
       by_cases hz:z=a^^^m
       · subst hz
         simp[hfU,Ne.symm nx,Ne.symm ny]
       · have:z ∈ insert (a^^^m) U<->z ∈ insert x (insert y V):=by rw[e1]
         simp only[Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and]at this ⊢;exact this
     refine Or.inr ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,
       ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,hal⟩,?_⟩
     · rw[eU];ext z;simp only[Finset.mem_insert];tauto
     · ext z;simp only[Finset.mem_insert];tauto
     · refine .un ?_
       have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by
         rw[Finset.insert_comm,Finset.insert_erase hmV]
       rw[this];exact hl1
 | @bi k t d0 a b U hab hal0 hl ih =>
   set Q:Set ℕ:={x|R x≠0} with hQ;have hb0:Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,hal0⟩
   by_cases hW:R a≠0/\R b≠0
   · exact Or.inr ⟨k,d0,a,b,_,rfl,hW.1,hW.2,hb0,hl⟩
   have hal:Al R d0 a b:=hR _ _ _ (by
     by_contra hc;push Not at hc;exact hW hc)
   have hfr:op d0 a b ∉ C m (Q ∪ ((insert a (insert b U):Finset ℕ):Set ℕ)):=by
     intro hg;apply hm k (by omega)
     refine hl.sol.mono le_rfl fun x hx=>?_
     simp only[Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe]at hx
     rcases hx with rfl|hx
     · exact hg
     · exact Or.inl (Or.inr (by simp[hx]))
   have hfU:op d0 a b ∉ U:=fun h=>hfr (Or.inl (Or.inr (by simp[h])));have hfa:op d0 a b≠a:=fun h=>hfr (Or.inl (Or.inr (by simp[h])));have hfb:op d0 a b≠b:=fun h=>hfr (Or.inl (Or.inr (by simp[h])));have hfR:R (op d0 a b)=0:=by
     by_contra h;exact hfr (Or.inl (Or.inl h))
   have hm':∀ q < k,¬ Sol Z0 m T q (C m (Q ∪ ((insert (op d0 a b) U:Finset ℕ):Set ℕ))):=by
     intro q hq hs
     refine hm (q+1) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl ?_))
     rintro x ((hx|hx)|hx)
     · exact Or.inr (Or.inl (Or.inl hx))
     · simp only[Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe]at hx
       rcases hx with rfl|hx
       · exact Or.inl rfl
       · exact Or.inr (Or.inl (Or.inr (by simp[hx])))
     · exact Or.inr (Or.inr hx)
   rcases ih hm' with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
   · exact Or.inl (.bi hab hal h)
   · set o:=op d0 a b with ho
     have nx:x≠o:=fun e=>hx (e ▸ hfR);have ny:y≠o:=fun e=>hy (e ▸ hfR);have hmV:o ∈ V:=by
       have:o ∈ insert x (insert y V):=by rw[← e1];simp
       simp at this
       rcases this with h|h|h
       · exact absurd h.symm nx
       · exact absurd h.symm ny
       · exact h
     have eU:U=insert x (insert y (V.erase o)):=by
       ext z
       by_cases hz:z=o
       · subst hz
         simp[hfU,Ne.symm nx,Ne.symm ny]
       · have:z ∈ insert o U<->z ∈ insert x (insert y V):=by rw[e1]
         simp only[Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and]at this ⊢;exact this
     refine Or.inr ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
       ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
     · rw[eU];ext z;simp only[Finset.mem_insert]
       constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
     · ext z;simp only[Finset.mem_insert]
       constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
     · refine .bi hab hal0 ?_
       have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by
         rw[Finset.insert_comm,← ho,Finset.insert_erase hmV]
       rw[this];exact hl1
lemma Min.Z {m T k t:ℕ} {S:Finset ℕ} (h:Min R m T k t S):Min Z0 m T k t S:=⟨h.1.rel fun d a b _=>al0 d a b,h.2⟩
lemma NK.toR {m T k t:ℕ} {S:Finset ℕ} (h:NK Z0 m T k t S):NK R m T k t S :=
 ⟨fun d a b S1 k0 e hb hl=>h.1 d a b S1 k0 e (hb.rel fun d a b _=>al0 d a b) (hl.rel fun d a b _=>al0 d a b),
   fun a S1 k0 t0 e e' hu hl=>h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _=>al0 d a b)⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma one_sound (hR:RR R) (hR2:∀ d a b,(R a=0\/R b=0)->Al R d a b) {K:ℕ} {f:ℕ->ℕ->ℕ->List W->Bool}
   (hF:∀ (k t z:ℕ) (v:List W) (S:Finset ℕ),f k t z v=false->StOk P T l k z v S->(∀ w ∈ v,w.r=R w.s) ->
     ∀ k' ≤ k,Live Z0 m T k' t S->(∀ q < k',¬ Sol Z0 m T q (C m ({x|R x≠0} ∪ (S:Set ℕ))))->False)
   {k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k z v S) (hcod:∀ w ∈ v,w.r=R w.s) (hlen:2 ≤ v.length)
   {k':ℕ} (hk:k' ≤ k) (hl:Live Z0 m T k' t S) (hmW:∀ q < k',¬ Sol Z0 m T q (C m ({x|R x≠0} ∪ (S:Set ℕ))))
   (hy:y=0\/(y=1/\v.length+t=k/\NK Z0 m T k' t S))
   (h2:mv (look l m g K) l m g k t z v y=false)
   (h1:∀ a ∈ v,∀ c ∈ v,a.s≠c.s->a.r≠0->c.r≠0->∃ go:(L_meta_59437.X->L_meta_59437.X->Bool)->List L_meta_59437.X->Bool,
     node (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go=false /\
     ∀ h,go h (v.map (mkx (pos' t) l (wst (pos' t) l v)))=false ->
       h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c)=false \/
       h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a)=false):False:=by
 have hmin:Min Z0 m T k' t S:=⟨hl,fun q hq hs=>hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩;have hcard:=hs.rep.card
 rcases front hR2 hl hmW with hlR|⟨k0,d,a,b,S1,rfl,ha,hb',hb,hl1⟩
 · exact mv_sound X hR (look_sound X hR K) hs (fun w hw=>Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR,hmin.2⟩ (hy.imp id fun⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 · obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
   obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨wb,hwb,rfl⟩:=hs.rep.mem.1 hb.sub.2.1;obtain⟨go,hg1,hg2⟩:=h1 wa hwa wb hwb hb.1 (by rw[hcod wa hwa];exact ha) (by rw[hcod wb hwb];exact hb');obtain⟨z',r,hf,hst,hmem⟩:=node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs=>by
     subst hxs;rw[hs.rep.inj ha hwa hax,hs.rep.inj hc hwb hcy];exact hg2 h hp) hg1
   have hfr:R (op d wa.s wb.s)=0:=by
     by_contra hne
     refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx=>?_)
     have hx':=hb.sub.2.2 hx;simp only[Finset.mem_insert]at hx'
     rcases hx' with rfl|hx'
     · exact Or.inl (Or.inl hne)
     · exact Or.inl (Or.inr hx')
   refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
   · intro w hw
     rcases hmem w hw with ⟨e1,e2⟩|h
     · rw[e1,e2,hfr]
     · exact hcod w h
   · intro q hq hs'
     refine hmW (q+1) (by omega) (.bi (d:=d) (a:=wa.s) (b:=wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
     rintro x ((hx|hx)|hx)
     · exact Or.inr (Or.inl (Or.inl hx))
     · have hx':=hb.sub.2.2 hx
       simp only[Finset.mem_insert]at hx'
       rcases hx' with rfl|hx'
       · exact Or.inl rfl
       · exact Or.inr (Or.inl (Or.inr hx'))
     · exact Or.inr (Or.inr hx)
lemma or_false' {a b:Bool} (h:(Bool.rec (motive:=fun _=>Bool) b true a:Bool)=false):a=false/\b=false:=by
 clear X
 cases a<;>simp_all
theorem look1_sound (hR:RR R) (hR2:∀ d a b,(R a=0\/R b=0)->Al R d a b) {K:ℕ}:∀ (fuel k t z:ℕ) (v:List W) (S:Finset ℕ),
   look1 l m g K fuel k t z v=false->StOk P T l k z v S->(∀ w ∈ v,w.r=R w.s) ->
     ∀ k' ≤ k,Live Z0 m T k' t S->(∀ q < k',¬ Sol Z0 m T q (C m ({x|R x≠0} ∪ (S:Set ℕ))))->False:=by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;simp[look1]at h
 | succ fuel ih =>
   intro k t z v S h hs hcod k' hk hl hmW;change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y=>Bool.rec (motive:=fun _=>Bool) (mv (look l m g K) l m g k t z v y) true
       (node (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1):Bool)=false at h
   rw[bR,pos_eq]at h
   cases h0:Nat.ble v.length 1 with
   | true=>rw[h0]at h;simp at h
   | false =>
     rw[h0,cond_false]at h;have hlen:2 ≤ v.length:=by
       by_contra hc
       rw[Nat.ble_eq_true_of_le (by omega)]at h0;simp at h0
     have hmin:Min Z0 m T k' t S:=⟨hl,fun q hq hs=>hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩;obtain⟨y,hFy,hyk⟩:=tst_sound X hs hmin hk;have hy:=(hFy _).symm.trans h
     beta_reduce at hy
     obtain⟨hy1,hy2⟩:=or_false' X hy
     refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr=>⟨pairsS,hy1,fun h hp=>?_⟩
     exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e=>hne (congrArg L_meta_59437.X.s e))
end sound
def rawP:List ℕ:=[0x3fffff00000000000000000000000000000000007ffffc07c3e07800000008010200102008120a082020c0420200221012308118408000040482840810300210810840c828408103000000000000000000000000000000000000000000000000000000000000000001081500502a0810415436a2a002012a040154102012a04023440804a82148b680f87c0f040a8003000000000000004340007ffc0800000c4000460003000000800010d0001fff014200037ffd0d0001fffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x7ffffe000000007ffffdf003ef0000000000000a04012000924200b00280000a0100009280050802c010002490802c00a022c0091804890804c01200000000000000000000000000000000000000000000000000000000000000000210a200a14410208a2040344104124408228820412444935a80104850418ad33e007de00851000800000080000000585fff00000000006000005000037ffc0600001617ffc0000c5800030001617ffc000cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3fffff000000000000000000007ffffe00000000000000fffffc07ffffdf7d8000000000100c8461084664252d8426109810846000842529213810980819114b61118446102522381118b6112844a00000000000000000000000000000000000000000000000000000000000000000401086ac2100001108000c102002410825b2000020900040c0842a360010c9a3efb0000008400601800020000c0005b0000000020000101000056fff8000030300016c0000000605afff800016c0000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x3fffff0000000fffffdf0000000000000000000000001440024201600001400500001420080160000a0005040080580000500143480012000902400b002c000000000000000000000000000000000000000000000000000000000000000008224303048620422430830864084886108c0c428cce610890c063327be2110382080421112181000000080000dfff000000000000000c015fff00000000018037ffc0000000006d00000000016d7ffdfffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x1fffff80000003fffff00000003fffff7ffffee000000000000000000000000020020298442b801580001580560c04986b402580012c00960d340a60000a60298268815c10ae0000ac02b0000000000000000000000000000000000000000000000000000000000000000010400c0c0018428bc0c1040180510f1820103003088f86111f1c80038004001c0411080220060c0040000abffe0000000000000180000d6c00000000000001b6800000000000006d5afffb7ffc000000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3fffff7ffffef80000000000000000000000000000000000000000240e0000c000600000600180500e0000006000030001809a503802403800e00000060003000003000c000000000000000000000000000000000000000000000000000000000000000002084703008e0810c0702180e08618fe0c31fc1f410f00821e001043c008821e008201044423820005bffe0000000000000000001abffe00000000000000001b6b7ffd6d7ffdfff000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1fffff80000001fffffbfffff78000000000000000000000000000000000000000000000000016a5813000130009800009802600857004a62b80025c012e000002c00002c00b00000058002c00002c00b0000000000000000000000000000000000000000000000000000000000000000003f0780400f00020ff8041ff00f01f00003e000801f00003e000007c001003e001042208003c02d6b000000000000000000000001abffed6d5fff56fffb7ffc0000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0x1fffffbfffff7c0000000000000000000000000000000000000000000000000000000000000014b509c0011c004e00090e003800018000000c0000600030000003000003000c00000060003000003000c0000000000000000000000000000000000000000000000000000000000000000003ff8007ff000fbf00007e000007e0000fc000107e0000fc00011f800020fc000208041087c002d6b5bffeabffedfff5b5fff7ffc00000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000]
def xw (e:ℕ × ℕ):ℕ:=rawP.getD e.1 0|||rawP.getD e.2 0
def rawL (E:List (ℕ × ℕ)):List ℕ:=rawP ++ E.map xw
def six:List (ℕ × ℕ):=[]
def rawG:List ℕ:=rawL six
def FPM:ℕ:=2 ^ 256 - 1
def FULL:ℕ:=2 ^ NN - 1
def TG:ℕ:=0x3fffff7ffffefbfffff7ffffef7ffffefffffdf7ffffefffffddfffffbefffffbefb7def7fffad6b5bffeabffedfff5b5fff7ffdabffed6d5fff56fffb7ffdb6b7ffd6d7ffdfff6d5afffb7ffd6d7ffdffffffffffffffffffeffffffffffffffeefffffffffffefffcfffeffeefefaee00
def kz (Z:ℕ):ℕ:=(List.range 8).foldr (fun i x=>bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0
def lz (Z:ℕ):ℕ:=Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z:ℕ):ℕ:=Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z:ℕ):ℕ:=Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z:ℕ):ℕ:=Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG:AA&&&TG=AA:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt:TG < 2 ^ NN:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_lt:AA < 2 ^ NN:=by decide +kernel
lemma lz_lg (Z i:ℕ) (h:(lz Z).testBit i=true):Lg NN (mz Z) (tz Z) i/\AA.testBit i=true:=by
 have hA:AA.testBit i=true:=by
   simp only[lz,nl,tBA,bAT]at h;exact h.1
 have hT:TG.testBit i=true:=by
   have:=congrArg (fun x=>x.testBit i) AA_TG
   simp[hA]at this;exact this
 have m1:(mz Z).testBit i=true:=by simp[mz,no,h]
 have m2:(mz Z).testBit (NN+i)=true:=by
   simp only[mz,no,tBO,Nat.shiftLeft_eq,bOT]
   right
   change (lz Z<<<NN).testBit (NN+i)=true;rw[Nat.testBit_shiftLeft];simp[h]
 refine⟨⟨m1,m2,?_,?_⟩,hA⟩
 · simp only[tz,nl,tBA,hT,m1];rfl
 · simp only[tz,nl,tBA]
   rw[Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))];rfl
def segGood (w o:ℕ) (s:ℕ × ℕ):Bool :=
 Nat.beq ((w>>>(o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) 0||Nat.beq ((w>>>(o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good:rawG.all (fun w=>segsX.all (segGood w 0)&&segsY.all (segGood w NN))=true:=by decide +kernel
lemma segGood_eq {w o:ℕ} {s:ℕ × ℕ} (h:segGood w o s=true) {i j:ℕ} (h1:s.1 < i) (h2:i < s.2) (h3:s.1 < j) (h4:j < s.2) :
   w.testBit (o+i)=w.testBit (o+j):=by
 have key:∀ i,s.1 < i->i < s.2->w.testBit (o+i)=((w>>>(o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1):=by
   intro i h1 h2;rw[Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,show o+s.1+1+(i - s.1 - 1)=o+i by omega]
   simp[show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
 rw[key i h1 h2,key j h3 h4];simp only[segGood,bOT,nBE]at h
 rcases h with h|h<;>rw[h]
 · simp
 · rw[Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
   simp[show i - s.1 - 1 < s.2 - s.1 - 1 by omega,show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
lemma wire_good {w:ℕ} (hw:w ∈ rawG) (Z:ℕ):Good (lz Z) (w&&&mz Z):=by
 have h:=lAE.1 raw_good w hw;simp only[bAT,lAE]at h
 refine⟨fun i j hij h1 h2=>?_,fun i j hij h1 h2=>?_⟩<;>obtain⟨s,hs,a1,a2,a3,a4⟩:=hij
 · have:=segGood_eq (h.1 s hs) a1 a2 a3 a4
   simp only[Nat.zero_add]at this;rw[tBA,tBA,this,(lz_lg Z i h1).1.1,(lz_lg Z j h2).1.1]
 · have:=segGood_eq (h.2 s hs) a1 a2 a3 a4
   rw[tBA,tBA,this,(lz_lg Z i h1).1.2.1,(lz_lg Z j h2).1.2.1]
noncomputable section
def pL (L:List ℕ):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun d _ ih=>Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma pL_cons (d:ℕ) (L:List ℕ):pL (d :: L)=2 ^ 5*pL L+d:=by
 change (pL L<<<5)+d=_;rw[Nat.shiftLeft_eq];ring
lemma pL_pk (L:List ℕ):pL L=pk L.length (fun j=>L.getD j 0):=by
 induction L with
 | nil=>simp[pL,pk]
 | cons d L ih =>
   rw[pL_cons,ih,pk,pk,List.length_cons,Finset.sum_range_succ',Finset.mul_sum];simp only[Nat.mul_zero,pow_zero,mul_one,List.getD_cons_zero,List.getD_cons_succ]
   congr 1
   refine Finset.sum_congr rfl fun j _=>?_
   rw[show 5*(j+1)=5*j+5 by ring,pow_add];ring
lemma pL_bit {L:List ℕ} (h:∀ d ∈ L,d ≤ 1):∀ i,(pL L).testBit i=true<->(i % 5=0/\i / 5 < L.length/\L.getD (i / 5) 0=1):=by
 induction L with
 | nil=>intro i;simp[pL]
 | cons d L ih =>
   intro i;have hd:=h d (by simp);have ih:=ih fun x hx=>h x (by simp[hx]);rw[pL_cons,Nat.testBit_two_pow_mul_add _ (by omega)]
   split_ifs with hi
   · have:i / 5=0:=by omega
     rw[this]
     rcases Nat.eq_zero_or_pos i with rfl|hp
     · interval_cases d<;>simp
     · constructor
       · intro hb
         have:d.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
         rw[this]at hb;simp at hb
       · intro hb;omega
   · rw[ih,show i / 5=(i - 5) / 5+1 by omega]
     simp only[List.length_cons,List.getD_cons_succ]
     constructor
     · rintro⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
     · rintro⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
lemma pL_isPk {L:List ℕ} (h:∀ d ∈ L,d ≤ 1):isPk L.length (pL L):=fun i hi=>by
 have:=(pL_bit h i).1 hi;exact⟨this.1,this.2.1⟩
def bit01 (b:Bool):ℕ:=bif b then 1 else 0
def mkW (P:List ℕ) (s:ℕ):W:=⟨s,pL (P.map fun n=>bit01 (Nat.beq (Nat.land s n) 0)),pL (P.map fun n=>bit01 (Nat.beq (Nat.land s n) n)),
 Nat.lor (pL (P.map fun n=>bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n=>bit01 (Nat.beq (Nat.land s n) n))),3⟩
lemma mkW_ok (P:List ℕ) (s:ℕ):WOk P (mkW P s):=by
 have h01:∀ f:ℕ->Bool,∀ d ∈ P.map (fun n=>bit01 (f n)),d ≤ 1:=by
   intro f d hd;simp only[lMM]at hd;obtain⟨n,_,rfl⟩:=hd;cases f n<;>simp[bit01]
 have bt:∀ f:ℕ->Bool,∀ j < P.length,(pL (P.map fun n=>bit01 (f n))).testBit (5*j)=true->f (P.getD j 0)=true:=by
   intro f j hj h;have h:=((pL_bit (h01 f) _).1 h).2.2;rw[show 5*j / 5=j by omega,lGD,List.getElem?_map,lGE hj]at h
   rw[lGD,lGE hj];simp at h ⊢
   cases hf:f P[j]<;>simp[bit01,hf]at h ⊢
 refine⟨?_,?_,rfl,fun j hj h=>?_,fun j hj h=>?_⟩
 · have:=pL_isPk (h01 fun n=>Nat.beq (Nat.land s n) 0);rwa[lLM]at this
 · have:=pL_isPk (h01 fun n=>Nat.beq (Nat.land s n) n);rwa[lLM]at this
 · exact Nat.eq_of_beq_eq_true (bt (fun n=>Nat.beq (Nat.land s n) 0) j hj h)
 · exact Nat.eq_of_beq_eq_true (bt (fun n=>Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def addS (o:W) (v:List W):List W:=List.rec (motive:=fun _=>List W) [o]
 (fun w t ih=>Bool.rec (motive:=fun _=>List W) (w :: ih) (Bool.rec (motive:=fun _=>List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (P:List ℕ) (m:ℕ) (L:List ℕ):List W:=List.rec (motive:=fun _=>List W) []
 (fun w _ ih=>Bool.rec (motive:=fun _=>List W) (Bool.rec (motive:=fun _=>List W) (addS (mkW P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v:List W):(List W->Bool)->Bool:=List.rec (motive:=fun _=>(List W->Bool)->Bool) (fun h=>h [])
 (fun w _ ih h=>st w.s fun s=>st w.a fun a=>st w.b fun b=>st w.c fun c=>ih fun r=>h (⟨s,a,b,c,w.r⟩ :: r)) v
def anySub (d:Bool) (l:ℕ) (v:List W):ℕ->(List W->Bool)->Bool:=List.rec (motive:=fun _=>ℕ->(List W->Bool)->Bool) (fun _ h=>h [])
 (fun w t ih c h=>Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
   (st (Nat.lor c (sp d l w.s)) fun c=>ih c fun r=>h (w :: r))) v
def sumc (v:List W):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.add w.c ih) v
def MM:ℕ:=214
def hb (H x:ℕ):Bool:=Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H:ℕ) (h:X->X->Bool) (xs:List X):Bool :=
 List.rec (motive:=fun _=>Bool) false (fun a r ih=>Bool.rec (motive:=fun _=>Bool) ih true
   (scan (fun x=>Bool.rec (motive:=fun _=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
   Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
     (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs=>pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def hasP (p:ℕ) (v:List W):Bool:=Bool.rec (motive:=fun _=>Bool)
 (List.rec (motive:=fun _=>Bool) false (fun w _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def startv (l m g B K t p H ph:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false
   (child (fun z r=>topC l m g K H ph K t z r) g (fun h=>h v) (Nat.sub B (sumc v)))
   (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
lemma frc_eq (v:List W):∀ h,frc v h=h v:=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
   intro h;change st w.s (fun s=>st w.a fun a=>st w.b fun b=>st w.c fun c=>frc v fun r=>h (⟨s,a,b,c,w.r⟩ :: r))=_;simp only[st_eq];rw[ih]
lemma anySub_false {d:Bool} {l:ℕ} {v:List W}:∀ {c:ℕ} {h:List W->Bool},(∀ i,c.testBit i=true->l.testBit i=true)->anySub d l v c h=false ->
   ∀ r,r.Sublist v->(∀ i,l.testBit i=true->c.testBit i=true\/(cov d l r).testBit i=true)->h r=false:=by
 induction v with
 | nil=>intro c h _ hh r hr _;rw[List.sublist_nil.1 hr];exact hh
 | cons w v ih =>
   intro c h hcl hh r hr hcov;change (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
     (st (Nat.lor c (sp d l w.s)) fun c=>anySub d l v c fun r=>h (w :: r)):Bool)=false at hh
   rw[bR,bR,st_eq]at hh
   cases h1:anySub d l v (Nat.lor c (sp d l w.s)) (fun r=>h (w :: r)) with
   | true=>rw[h1]at hh;simp at hh
   | false =>
     rw[h1,Bool.cond_false]at hh;have hc2:∀ i,(cov d l v).testBit i=true->l.testBit i=true:=by
       intro i hi;obtain⟨w',_,hw'⟩:=(cov_bit _ _ _ _).1 hi;rw[sp_bit,bAT]at hw';exact hw'.1
     cases hr with
     | cons _ hr =>
       have:Nat.beq (Nat.lor c (cov d l v)) l=true:=by
         rw[nBE];apply Nat.eq_of_testBit_eq;intro i;rw[no,tBO]
         cases hli:l.testBit i with
         | false =>
           by_contra hc
           rw[Bool.not_eq_false,bOT]at hc
           rcases hc with h|h
           · rw[hcl i h]at hli;simp at hli
           · rw[hc2 i h]at hli;simp at hli
         | true =>
           rcases hcov i hli with h|h
           · rw[h];rfl
           · obtain⟨w',hw',h2⟩:=(cov_bit _ _ _ _).1 h
             rw[(cov_bit d l i v).2 ⟨w',hr.subset hw',h2⟩];simp
       rw[this,Bool.cond_true]at hh;exact ih hcl hh r hr hcov
     | cons_cons _ hr =>
       rename_i r'
       refine ih (c:=Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
       · intro i hi
         rw[no,tBO,bOT]at hi
         rcases hi with h|h
         · exact hcl i h
         · rw[sp_bit,bAT]at h;exact h.1
       · intro i hi
         rw[no,tBO,bOT]
         rcases hcov i hi with h|h
         · exact Or.inl (Or.inl h)
         · change (Nat.lor (sp d l w.s) (cov d l r')).testBit i=true at h
           rw[no,tBO,bOT]at h
           rcases h with h|h
           · exact Or.inl (Or.inr h)
           · exact Or.inr h
lemma addS_cons (o w:W) (t:List W):addS o (w :: t)=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t:=by
 change Bool.rec (motive:=fun _=>List W) (w :: addS o t) (Bool.rec (motive:=fun _=>List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)=_
 cases Nat.ble w.s o.s<;>cases Nat.beq o.s w.s<;>rfl
def Srt (v:List W):Prop:=v.Pairwise (fun a b=>b.s < a.s)
lemma addS_spec {o:W} {v:List W} (hv:Srt v):Srt (addS o v)/\(∀ w ∈ addS o v,w=o\/w ∈ v) /\
   (∃ w ∈ addS o v,w.s=o.s)/\∀ w ∈ v,w ∈ addS o v:=by
 induction v with
 | nil=>exact⟨List.pairwise_singleton _ _,by simp[addS],⟨o,by simp[addS],rfl⟩,by simp⟩
 | cons x t ih =>
   have hp:=List.pairwise_cons.1 hv;obtain⟨i1,i2,i3,i4⟩:=ih hp.2;rw[addS_cons]
   cases h1:Nat.ble x.s o.s with
   | true =>
     have hle:=Nat.le_of_ble_eq_true h1
     cases h2:Nat.beq o.s x.s with
     | true=>exact⟨hv,fun w hw=>Or.inr hw,⟨x,by simp,(Nat.eq_of_beq_eq_true h2).symm⟩,fun w hw=>hw⟩
     | false =>
       have hne:o.s≠x.s:=fun e=>by rw[e,Nat.beq_refl]at h2;simp at h2
       refine⟨List.pairwise_cons.2 ⟨fun w hw=>?_,hv⟩,fun w hw=>by simpa using hw,⟨o,by simp,rfl⟩,fun w hw=>by simp at hw ⊢;tauto⟩
       simp only[lMC]at hw
       rcases hw with rfl|hw
       · omega
       · have:=hp.1 w hw;omega
   | false =>
     have hlt:o.s < x.s:=by
       by_contra hc;rw[Nat.ble_eq_true_of_le (by omega)]at h1;simp at h1
     refine⟨List.pairwise_cons.2 ⟨fun w hw=>?_,i1⟩,fun w hw=>?_,?_,fun w hw=>?_⟩
     · rcases i2 w hw with rfl|h
       · exact hlt
       · exact hp.1 w h
     · simp only[Bool.cond_false,lMC]at hw ⊢
       rcases hw with rfl|hw
       · simp
       · rcases i2 w hw with h|h<;>simp[h]
     · obtain⟨w,hw,e⟩:=i3;exact⟨w,by simp[hw],e⟩
     · simp only[Bool.cond_false,lMC]at hw ⊢
       rcases hw with rfl|hw
       · simp
       · exact Or.inr (i4 w hw)
lemma avl_spec (P:List ℕ) (m:ℕ) (L:List ℕ):Srt (avl P m L)/\(∀ w ∈ avl P m L,∃ x ∈ L,w=mkW P (x&&&m)) /\
   ∀ x ∈ L,x&&&m≠0->x&&&m≠m->∃ w ∈ avl P m L,w.s=x&&&m:=by
 induction L with
 | nil=>exact⟨List.Pairwise.nil,by simp[avl],by simp⟩
 | cons y L ih =>
   obtain⟨i1,i2,i3⟩:=ih;have e:avl P m (y :: L)=bif Nat.beq (Nat.land y m) 0 then avl P m L else bif Nat.beq (Nat.land y m) m then avl P m L else addS (mkW P (Nat.land y m)) (avl P m L):=by
     change Bool.rec (motive:=fun _=>List W) (Bool.rec (motive:=fun _=>List W) (addS (mkW P (Nat.land y m)) (avl P m L)) (avl P m L) (Nat.beq (Nat.land y m) m)) (avl P m L) (Nat.beq (Nat.land y m) 0)=_
     cases Nat.beq (Nat.land y m) 0<;>cases Nat.beq (Nat.land y m) m<;>rfl
   have old:∀ w ∈ avl P m L,∃ x ∈ y :: L,w=mkW P (x&&&m):=fun w hw=>by
     obtain⟨x,hx,e⟩:=i2 w hw;exact⟨x,by simp[hx],e⟩
   rw[e]
   cases h1:Nat.beq (Nat.land y m) 0 with
   | true =>
     refine⟨i1,old,fun x hx h2 h3=>?_⟩
     simp only[lMC]at hx
     rcases hx with rfl|hx
     · exact absurd (Nat.eq_of_beq_eq_true h1) h2
     · exact i3 x hx h2 h3
   | false =>
     cases h1':Nat.beq (Nat.land y m) m with
     | true =>
       refine⟨i1,old,fun x hx h2 h3=>?_⟩
       simp only[lMC]at hx
       rcases hx with rfl|hx
       · exact absurd (Nat.eq_of_beq_eq_true h1') h3
       · exact i3 x hx h2 h3
     | false =>
       obtain⟨j1,j2,j3,j4⟩:=addS_spec (o:=mkW P (Nat.land y m)) i1
       refine⟨j1,fun w hw=>?_,fun x hx h2 h3=>?_⟩
       · rcases j2 w hw with rfl|h
         · exact⟨y,by simp,rfl⟩
         · exact old w h
       · simp only[lMC]at hx
         rcases hx with rfl|hx
         · exact j3
         · obtain⟨w,hw,e⟩:=i3 x hx h2 h3;exact⟨w,j4 w hw,e⟩
lemma pairsC_false {H:ℕ} {h:X->X->Bool} {xs:List X} (hp:pairsC H h xs=false) :
   xs.Pairwise (fun a b=>hb H (a.s+b.s)=true->h a b=false):=by
 induction xs with
 | nil=>simp
 | cons a r ih =>
   change (Bool.rec (motive:=fun _=>Bool) (pairsC H h r) true
     (scan (fun x=>Bool.rec (motive:=fun _=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r):Bool)=false at hp
   rw[bR]at hp;rw[List.pairwise_cons]
   constructor
   · intro b hbm hi
     have h1:scan (fun x=>Bool.rec (motive:=fun _=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r=false:=by
       revert hp
       cases scan (fun x=>Bool.rec (motive:=fun _=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r<;>simp
     have h2:=scan_false h1 b hbm
     beta_reduce at h2
     rw[bR]at h2;have h3:hb H (Nat.add a.s b.s)=true:=hi;rwa[h3,Bool.cond_true]at h2
   · apply ih;revert hp;cases pairsC H h r<;>simp
def mFull (M:List (ℕ × ℕ)):Bool:=(List.range MM).all (fun r=>M.any (fun p=>hb p.1 r))&&M.any (fun p=>Nat.beq p.2 1)
lemma hb_mod (H x:ℕ):hb H x=hb H (x % MM):=by
 unfold hb;change Nat.beq ((H>>>(x % MM))&&&1) 1=Nat.beq ((H>>>(x % MM % MM))&&&1) 1;rw[Nat.mod_mod]
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma topC_sound (hR:RR R) (hR2:∀ d a b,(R a=0\/R b=0)->Al R d a b) {K k t z:ℕ} {v:List W} {S:Finset ℕ} {M:List (ℕ × ℕ)}
   (hM:mFull M=true) (h:∀ p ∈ M,topC l m g K p.1 p.2 k t z v=false) (hs:StOk P T l k z v S) (hcod:∀ w ∈ v,w.r=R w.s)
   {k':ℕ} (hk:k' ≤ k) (hl:Live Z0 m T k' t S) (hmW:∀ q < k',¬ Sol Z0 m T q (C m ({x|R x≠0} ∪ (S:Set ℕ)))):False:=by
 simp only[mFull,bAT,lAE,lMR,lAN]at hM;obtain⟨hM1,p0,hp0,hp1⟩:=hM;have un:∀ p ∈ M,2 ≤ v.length/\tst (pos' t) l (k+1 - t) v (fun y =>
     Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
     (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs=>pairsC p.1 h (fs xs))))=false:=by
   intro p hp;have h:=h p hp;change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y =>
     Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
     (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs=>pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1):Bool)=false at h
   rw[bR,pos_eq]at h
   cases h0:Nat.ble v.length 1 with
   | true=>rw[h0]at h;simp at h
   | false =>
     rw[h0,cond_false]at h
     refine⟨?_,h⟩
     by_contra hc
     rw[Nat.ble_eq_true_of_le (by omega)]at h0;simp at h0
 have hmin:Min Z0 m T k' t S:=⟨hl,fun q hq hs=>hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩;obtain⟨y,hFy,hyk⟩:=tst_sound X hs hmin hk;have un2:=fun p hp=>(hFy _).symm.trans (un p hp).2
 refine one_sound X hR hR2 (K:=K) (f:=look1 l m g K K) (look1_sound X hR hR2 (K:=K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk ?_ ?_
 · have:=(or_false' X (un2 p0 hp0)).2
   rw[bR,hp1,cond_true]at this;exact this
 · intro a ha c hc hne har hcr
   obtain⟨p,hpM,hpb⟩:=hM1 ((a.s+c.s) % MM) (Nat.mod_lt _ (by decide));rw[← hb_mod]at hpb
   refine⟨_,(or_false' X (un2 p hpM)).1,fun h hp=>?_⟩
   have hpw:=pairsC_false hp
   have:Std.Symm (fun a b:L_meta_59437.X=>hb p.1 (a.s+b.s)=true->(h a b=false\/h b a=false)) :=
     ⟨fun a b h e=>(h (by rw[Nat.add_comm];exact e)).symm⟩
   exact (hpw.imp (S:=fun a b=>hb p.1 (a.s+b.s)=true->(h a b=false\/h b a=false)) fun h e=>Or.inl (h e)).forall
     (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e=>hne (congrArg L_meta_59437.X.s e)) hpb
end sound
def WZ (E:List (ℕ × ℕ)) (Z:ℕ):Set ℕ:={x|∃ w ∈ rawL E,x=w&&&mz Z}
def Imp (E:List (ℕ × ℕ)) (Z L:ℕ):Prop:=∀ q < L,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q:List (ℕ × ℕ)):List ℕ:=Q.map (fun e=>mz e.1)
def pOk (Z:ℕ) (Q:List (ℕ × ℕ)):Bool:=!Nat.beq (tz Z) 0&&!Nat.beq (tz Z) (mz Z)&&Q.all (fun e=>Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
 !Nat.beq (tz e.1) 0&&!Nat.beq (tz e.1) (mz e.1))
def pwr (E:List (ℕ × ℕ)) (Z:ℕ):ℕ:=(E.map fun e=>Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q:List (ℕ × ℕ)) (Z K t H ph:ℕ):Bool :=
 (fun l=>(fun m=>(fun P=>(fun g=>(fun B=>(fun p =>
   frc (avl P m (rawL E)) (fun v=>st l fun l=>st m fun m=>st g fun g=>st B fun B=>st p fun p =>
     anySub (pos t) l v 0 (fun r=>startv l m g B K t p H ph r)))
   (pwr E Z)) (pL (Q.map fun e=>16+(K - e.2)))) (pL (Q.map fun _=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma tz_sub {Z Z':ℕ} (h:mz Z'&&&mz Z=mz Z'):tz Z&&&mz Z'=tz Z':=by
 simp only[tz,nl,Nat.and_assoc];rw[Nat.and_comm (mz Z),h]
lemma Im_WZ {E:List (ℕ × ℕ)} {Z Z':ℕ} (h:mz Z'&&&mz Z=mz Z') {S:Finset ℕ} (hS:(S:Set ℕ) ⊆ WZ E Z):Im (mz Z') S ⊆ WZ E Z':=by
 rintro x ⟨y,hy,rfl⟩
 obtain⟨w,hw,rfl⟩:=hS hy;exact⟨w,hw,by simp only[Nat.and_assoc];rw[Nat.and_comm (mz Z),h]⟩
lemma sumc_eq {P:List ℕ} {v:List W} (hw:∀ w ∈ v,WOk P w):sumc v=pk P.length (cnt v):=by
 induction v with
 | nil=>simp[sumc,pk,cnt]
 | cons w v ih =>
   change w.c+sumc v=_;rw[ih fun x hx=>hw x (by simp[hx]),fl_pk (hw w (by simp)),pk_add];exact pk_congr fun j _=>by rw[cnt_cons]
lemma pk16 (Q:List (ℕ × ℕ)) (K:ℕ):pL (Q.map fun e=>16+(K - e.2))=pk (PZ Q).length (fun j=>16+(K - (Q.getD j (0,K)).2)):=by
 rw[pL_pk,PZ,lLM,lLM]
 refine pk_congr fun j hj=>?_
 simp only[lGD,List.getElem?_map,lGE hj];rfl
open Classical in
noncomputable def RZ (E:List (ℕ × ℕ)) (Z:ℕ):ℕ->ℕ:=fun s=>if s ∈ WZ E Z then 3 else 0
lemma RZ_set (E:List (ℕ × ℕ)) (Z:ℕ):{x|RZ E Z x≠0}=WZ E Z:=by
 ext x;simp only[RZ,Set.mem_setOf_eq];split_ifs with h<;>simp[h]
lemma RZ_R (E:List (ℕ × ℕ)) (Z:ℕ):RR (RZ E Z):=by
 intro d a b ha hb h;have h3:∀ x,RZ E Z x≠0->RZ E Z x=3:=by
   intro x hx;unfold RZ at hx ⊢;split_ifs at hx ⊢ with h
   · rfl
   · simp at hx
 unfold Al at h;rw[h3 a ha,h3 b hb]at h
 cases d<;>simp at h
lemma RZ_R2 (E:List (ℕ × ℕ)) (Z:ℕ):∀ d a b,(RZ E Z a=0\/RZ E Z b=0)->Al (RZ E Z) d a b:=by
 intro d a b h;unfold Al
 rcases h with h|h<;>rw[h]<;>simp
lemma hasP_ok {p:ℕ} {v:List W} (h:p=0\/∃ w ∈ v,w.s=p):hasP p v=true:=by
 unfold hasP;rw[bR]
 rcases h with rfl|⟨w,hw,rfl⟩
 · rfl
 · have:(List.rec (motive:=fun _=>Bool) false (fun w' _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq w'.s w.s)) v:Bool)=true:=by
     induction v with
     | nil=>simp at hw
     | cons x v ih =>
       change (Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>Bool) false (fun w' _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq w'.s w.s)) v:Bool) true (Nat.beq x.s w.s):Bool)=true;rw[bR];simp only[lMC]at hw
       rcases hw with rfl|hw
       · rw[Nat.beq_refl];rfl
       · rw[ih hw];cases Nat.beq x.s w.s<;>rfl
   rw[this];cases Nat.beq w.s 0<;>rfl
lemma rawL_sub {E:List (ℕ × ℕ)} (hE:∀ e ∈ E,e ∈ six) {w:ℕ} (hw:w ∈ rawL E):w ∈ rawG:=by
 simp only[rawG,rawL,List.mem_append,lMM]at hw ⊢
 rcases hw with h|⟨e,he,rfl⟩
 · exact Or.inl h
 · exact Or.inr ⟨e,hE e he,rfl⟩
theorem imp_of {E Q:List (ℕ × ℕ)} {Z L:ℕ} (hE:E=[]\/∃ e ∈ six,E=[e]/\Imp [] Z L) (hp:pOk Z Q=true) (hL:L ≤ 15) (hI:∀ e ∈ Q,Imp E e.1 e.2)
   (hb:(∃ e ∈ Q,L ≤ e.2)\/∀ t < L,∃ M:List (ℕ × ℕ),mFull M=true/\∀ p ∈ M,chk E Q Z (L - 1) t p.1 p.2=false):Imp E Z L:=by
 intro q hq hsol;simp only[pOk,bAT,Bool.not_eq_true',lAE]at hp;obtain⟨⟨hp0,hp1⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=fun h e=>by rw[e,Nat.beq_refl]at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,Nat.and_assoc,Nat.and_self]
 have hE6:∀ e ∈ E,e ∈ six:=by
   rcases hE with rfl|⟨e,he,rfl,_⟩
   · simp
   · intro e' he';simp only[List.mem_singleton]at he';rw[he'];exact he
 classical
 have hex:∃ q,Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)):=⟨q,hsol⟩;have hqL:Nat.find hex < L:=lt_of_le_of_lt (Nat.find_min' hex hsol) hq;obtain⟨k,hk,t,S,hS,hl⟩:=(Nat.find_spec hex).live;have hCS:C (mz Z) (S:Set ℕ) ⊆ C (mz Z) (WZ E Z):=by
   rintro x (hx|hx)
   · exact hS hx
   · exact Or.inr hx
 have hkeq:k=Nat.find hex:=le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS));have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,fun q' hq' hs=>Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩;have hbd:∀ x ∈ S,x&&&mz Z=x:=by
   intro x hx
   rcases hS hx with ⟨w,_,rfl⟩|h
   · rw[Nat.and_assoc,Nat.and_self]
   · simp at h;rcases h with rfl|rfl<;>simp
 obtain⟨h0,h1⟩:=hm.proper hT (nb hp0) (nb hp1) hbd;have hSW:(S:Set ℕ) ⊆ WZ E Z:=by
   intro x hx
   rcases hS hx with h|h
   · exact h
   · simp at h;rcases h with rfl|rfl
     · exact absurd hx h0
     · exact absurd hx h1
 have hproj:∀ e ∈ Q,mz e.1&&&mz Z=mz e.1/\tz e.1≠0/\tz e.1≠mz e.1:=by
   intro e he;obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
 have hno:∀ e ∈ Q,∀ q < e.2,¬ Sol Z0 (mz e.1) (tz Z&&&mz e.1) q (C (mz e.1) (Im (mz e.1) S)):=by
   intro e he q hq hs;have h3:=(hproj e he).1;rw[tz_sub h3]at hs;exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
 have htk:=hm.size.2
 rcases hb with ⟨e,he,hle⟩|hb
 · have h3:=hproj e he
   obtain⟨q',hq',hs'⟩:=hm.const h3.1 (by rw[tz_sub h3.1];exact h3.2.1) (by rw[tz_sub h3.1];exact h3.2.2);exact hno e he q' (by omega) hs'
 have hpw:pwr E Z=0\/pwr E Z ∈ S:=by
   rcases hE with rfl|⟨e,he,rfl,hraw⟩
   · exact Or.inl rfl
   · by_contra hc
     push Not at hc
     refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
     intro x hx;obtain⟨w,hw,rfl⟩:=hSW hx;simp only[rawL,List.mem_append,List.map_cons,List.map_nil,List.mem_singleton]at hw
     rcases hw with hw|rfl
     · exact Or.inl ⟨w,by simp[rawL,hw],rfl⟩
     · have hx:xw e&&&mz Z ∈ S:=by simpa using hx
       exact absurd (show pwr [e] Z ∈ S from hx) hc.2
 obtain⟨M,hMf,hchk⟩:=hb t (by omega);obtain⟨a1,a2,a3⟩:=avl_spec (PZ Q) (mz Z) (rawL E);set v:=(avl (PZ Q) (mz Z) (rawL E)).filter (fun w=>decide (w.s ∈ S)) with hv;have hsub:v.Sublist (avl (PZ Q) (mz Z) (rawL E)):=List.filter_sublist;have hnd:(v.map W.s).Nodup:=by
   rw[List.Nodup,List.pairwise_map];exact (a1.sublist hsub).imp fun h=>Nat.ne_of_gt h
 have hrep:Rep v S:=by
   refine⟨hnd,Finset.ext fun x=>?_⟩
   rw[lMT,lMM]
   constructor
   · rintro⟨w,hw,rfl⟩
     rw[hv,lMF]at hw;simpa using hw.2
   · intro hx
     obtain⟨w,hw,rfl⟩:=hSW hx;obtain⟨w',hw',e⟩:=a3 w hw (fun e=>h0 (e ▸ hx)) (fun e=>h1 (e ▸ hx));exact⟨w',by rw[hv,lMF];exact⟨hw',by simpa[e] using hx⟩,e⟩
 have hwok:∀ w ∈ v,WOk (PZ Q) w:=by
   intro w hw;obtain⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact mkW_ok _ _
 have hcod:∀ w ∈ v,w.r=RZ E Z w.s:=by
   intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (hsub.subset hw)
   have:x&&&mz Z ∈ WZ E Z:=⟨x,hx,rfl⟩
   change 3=RZ E Z (x&&&mz Z);rw[RZ,if_pos this]
 have hgood:∀ w ∈ v,Good (lz Z) w.s:=by
   intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact wire_good (rawL_sub hE6 hx) Z
 have hPlen:(PZ Q).length=Q.length:=by simp[PZ]
 have hPget:∀ j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1/\Q.getD j (0,L - 1) ∈ Q:=by
   intro j hj;rw[hPlen]at hj;simp[PZ,lGD,List.getElem?_map,lGE hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z):=by
   refine⟨fun i hi=>lz_lg Z i hi,fun j hj=>?_,?_⟩
   · obtain⟨e1,e2⟩:=hPget j hj
     have h3:=hproj _ e2;rw[e1,tz_sub h3.1];exact h3
   · rw[pL_pk,lLM,hPlen]
     refine pk_congr fun j hj=>?_
     rw[lGD,List.getElem?_map,lGE hj];rfl
 have hcl:Cl (PZ Q) (tz Z) (L - 1) (fun j=>L - 1 - (Q.getD j (0,L - 1)).2) S:=by
   intro j hj q hq;obtain⟨e1,e2⟩:=hPget j hj;have hq':q+(L - 1 - (Q.getD j (0,L - 1)).2) < L - 1:=hq;rw[e1];exact hno _ e2 q (by omega)
 have hle:=cnt_le X hrep hwok hcl hm (by omega);have hst:StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v) v S:=by
   refine⟨hrep,hwok,hgood,_,fun j _=>by omega,hcl,?_⟩
   rw[sumc_eq hwok,pk16,pk_sub];intro j hj;have:=hle j hj;omega
 have hcov:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true\/(cov (pos t) (lz Z) v).testBit i=true:=by
   intro i hli
   right
   rw[cov_bit];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=lz_lg Z i hli;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=hrep.mem.1 hw;exact⟨w',hw',by rw[sp_bit,hli,pos_eq,hs];rfl⟩
 have hsz:=hm.size.1;have hcard:=hrep.card;have hble:Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=Nat.ble_eq_true_of_le (by
   change v.length ≤ L - 1+1 - t;omega)
 have hhas:hasP (pwr E Z) v=true:=hasP_ok (hpw.imp id fun h=>hrep.mem.1 h);have all:∀ p ∈ M,topC (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v) v=false:=by
   intro p hpM;have h2:=hchk p hpM;simp only[chk,frc_eq,st_eq]at h2;have h3:=anySub_false (by simp) h2 v hsub hcov;simp only[startv,bR,hhas,hble,Bool.cond_true]at h3;exact child_sound X (f:=fun z r=>topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h=>rfl) hst hm (by omega) h3
 refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod (by omega) hl ?_
 intro q hq hs;rw[RZ_set]at hs
 refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ?_)
 rintro x ((hx|hx)|hx)
 · exact Or.inl hx
 · exact Or.inl (hSW hx)
 · exact Or.inr hx
def FF:ℕ:=2 ^ MM - 1
lemma ffull:mFull [(FF,1)]=true:=by decide +kernel
noncomputable def okT (E Q:List (ℕ × ℕ)) (Z L:ℕ) (ts:List ℕ):Bool:=ts.all (fun t=>!chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q:List (ℕ × ℕ)) (e:ℕ × ℕ):Bool:=pOk e.1 Q&&Nat.ble e.2 15&&(Q.any (fun x=>Nat.ble e.2 x.2)||okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q:List (ℕ × ℕ)} {e:ℕ × ℕ} (hE:E=[]\/∃ e' ∈ six,E=[e']/\Imp [] e.1 e.2) (h:okE E Q e=true) (hI:∀ e' ∈ Q,Imp E e'.1 e'.2):Imp E e.1 e.2:=by
 simp only[okE,okT,bAT,bOT,lAN,lAE,lMR,Bool.not_eq_true']at h
 refine imp_of hE h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI (h.2.imp (fun⟨x,hx,hx2⟩=>⟨x,hx,Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
   ⟨[(FF,1)],ffull,fun p hp=>?_⟩)
 simp only[List.mem_singleton]at hp;subst hp;exact h t ht
def pr (T:List (ℕ × ℕ)) (Z:ℕ):List (ℕ × ℕ):=T.filter (fun e=>Nat.beq (Nat.land Z e.1) Z&&!Nat.beq Z e.1)
def selT (M:List (ℕ × ℕ × ℕ)) (t:ℕ):List (ℕ × ℕ):=(M.filter (fun p=>Nat.beq p.1 t)).map Prod.snd
lemma one1 {Z L:ℕ} (h:Imp [] Z L):∀ e ∈ [(Z,L)],Imp [] e.1 e.2:=fun e he=>by
 simp only[List.mem_singleton]at he;subst he;exact h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m:ℕ)
def gv (w:List ℕ) (g:Gate):ℕ:=match g.op,g.inputs with
 | .and,[]=>m
 | .and,[i]=>w.getD i 0
 | .and,i :: j :: _=>w.getD i 0&&&w.getD j 0
 | .or,[]=>0
 | .or,[i]=>w.getD i 0
 | .or,i :: j :: _=>w.getD i 0|||w.getD j 0
 | .not,[]=>m
 | .not,i :: _=>w.getD i 0^^^m
 | _,_=>0
def ex (gs:List Gate) (w:List ℕ):List ℕ:=gs.foldl (fun w g=>w ++ [gv m w g]) w
lemma getD_mem {S:Set ℕ} {w:List ℕ} (hw:∀ x ∈ w,x ∈ S) (h0:0 ∈ S) (i:ℕ):w.getD i 0 ∈ S:=by
 rw[lGD]
 by_cases h:i < w.length
 · rw[lGE h];exact hw _ (List.getElem_mem h)
 · rw[List.getElem?_eq_none (by omega)];exact h0
lemma gv_sub {w:List ℕ} (hw:∀ x ∈ w,x&&&m=x) (g:Gate):gv m w g&&&m=gv m w g:=by
 have rd:∀ i,w.getD i 0&&&m=w.getD i 0:=fun i=>getD_mem (S:={x|x&&&m=x}) hw (by simp) i;unfold gv
 split
 · simp
 · exact rd _
 · rw[Nat.and_assoc,rd]
 · simp
 · exact rd _
 · rw[Nat.and_or_distrib_right,rd,rd]
 · simp
 · rw[and_neg (Nat.and_self m),rd]
 · simp
lemma ex_sub {gs:List Gate}:∀ {w:List ℕ},(∀ x ∈ w,x&&&m=x)->∀ x ∈ ex m gs w,x&&&m=x:=by
 induction gs with
 | nil=>intro w hw;exact hw
 | cons g gs ih =>
   intro w hw
   refine ih (w:=w ++ [gv m w g]) fun x hx=>?_
   simp only[List.mem_append,List.mem_singleton]at hx
   rcases hx with hx|rfl
   · exact hw x hx
   · exact gv_sub m hw g
lemma getD_map (w:List ℕ) (b i:ℕ):(w.map (fun x=>x.testBit b)).getD i false=(w.getD i 0).testBit b:=by
 rw[lGD,lGD,List.getElem?_map]
 cases w[i]?<;>simp
lemma gv_bit {b:ℕ} (hb:m.testBit b=true) (w:List ℕ) (g:Gate)
   (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2) :
   (gv m w g).testBit b=g.op.eval (g.inputs.map fun i=>(w.map (fun x=>x.testBit b)).getD i false):=by
 have e1:∀ l,GateOp.and.eval l=l.all id:=fun _=>rfl;have e2:∀ l,GateOp.or.eval l=l.any id:=fun _=>rfl;have e3:∀ l,GateOp.not.eval l=!(l.headD false):=fun _=>rfl;obtain⟨o,l⟩:=g;obtain⟨hop,hlen⟩:=hg;simp only[getD_map];simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hop;simp only at hlen
 rcases hop with rfl|rfl|rfl
 · match l,hlen with
   | [],_=>simp[gv,e1,hb]
   | [i],_=>simp[gv,e1]
   | [i,j],_=>simp[gv,e1]
 · match l,hlen with
   | [],_=>simp[gv,e2]
   | [i],_=>simp[gv,e2]
   | [i,j],_=>simp[gv,e2]
 · match l,hlen with
   | [],_=>simp[gv,e3,hb]
   | [i],_=>simp[gv,e3,hb]
   | [i,j],_=>simp[gv,e3,hb]
lemma ex_bit {b:ℕ} (hb:m.testBit b=true) (gs:List Gate):∀ (w:List ℕ),
   (∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2) ->
   (ex m gs w).map (fun x=>x.testBit b) =
     gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)]) (w.map (fun x=>x.testBit b)):=by
 induction gs with
 | nil=>intro w _;rfl
 | cons g gs ih =>
   intro w hg;rw[List.foldl_cons,← gv_bit m hb w g (hg g List.mem_cons_self)]
   have:=ih (w ++ [gv m w g]) (fun x hx=>hg x (List.mem_cons_of_mem _ hx))
   rw[List.map_append]at this;exact this
end circuit
def f (x:Fin 8->Bool):Bool:=(x 0&&x 3)||(x 1&&x 3)||(x 0&&x 4)||(x 2&&x 4)||(x 0&&x 5)||(x 1&&x 5)||(x 3&&x 5)||(x 1&&x 6)||(x 2&&x 6)||(x 3&&x 6)||(x 5&&x 6)||(x 0&&x 7)||(x 1&&x 7)||(x 3&&x 7)||(x 4&&x 7)||(x 5&&x 7)
def EF:ℕ:=(rawP.getD 0 0&&&rawP.getD 3 0)|||(rawP.getD 1 0&&&rawP.getD 3 0)|||(rawP.getD 0 0&&&rawP.getD 4 0)|||(rawP.getD 2 0&&&rawP.getD 4 0)|||(rawP.getD 0 0&&&rawP.getD 5 0)|||(rawP.getD 1 0&&&rawP.getD 5 0)|||(rawP.getD 3 0&&&rawP.getD 5 0)|||(rawP.getD 1 0&&&rawP.getD 6 0)|||(rawP.getD 2 0&&&rawP.getD 6 0)|||(rawP.getD 3 0&&&rawP.getD 6 0)|||(rawP.getD 5 0&&&rawP.getD 6 0)|||(rawP.getD 0 0&&&rawP.getD 7 0)|||(rawP.getD 1 0&&&rawP.getD 7 0)|||(rawP.getD 3 0&&&rawP.getD 7 0)|||(rawP.getD 4 0&&&rawP.getD 7 0)|||(rawP.getD 5 0&&&rawP.getD 7 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok:EF&&&mz 0=tz 0:=by decide +kernel
lemma rawP_len:rawP.length=8:=rfl
lemma row_list (b:ℕ):List.ofFn (fun v:Fin 8=>(rawP.getD v.val 0).testBit b)=rawP.map (fun x=>x.testBit b):=by
 apply List.ext_getElem
 · simp[rawP_len]
 · intro i h1 h2
   have:i < rawP.length:=by simpa using h2
   rw[List.getElem_ofFn,List.getElem_map,lGD,lGE this];rfl
lemma f_bit (k:ℕ):EF.testBit k=f (fun v:Fin 8=>(rawP.getD v.val 0).testBit k):=by
 simp only[f,EF,tBO,tBA];rfl
def CC:List PEqualNP.CircuitLowerBounds.Gate:=[⟨.or,[5,3]⟩,⟨.or,[7,0]⟩,⟨.or,[8,7]⟩,⟨.and,[3,5]⟩,⟨.or,[11,9]⟩,⟨.or,[2,1]⟩,⟨.or,[12,2]⟩,⟨.or,[1,0]⟩,⟨.or,[6,12]⟩,⟨.and,[8,16]⟩,⟨.and,[14,4]⟩,⟨.and,[6,13]⟩,⟨.or,[18,19]⟩,⟨.and,[15,10]⟩,⟨.or,[20,17]⟩,⟨.or,[22,21]⟩]
set_option maxRecDepth 100000 in
lemma dec_f:∀ x:Fin 8->Bool,decide (∃ i < ([0,3,1,3,0,4,2,4,0,5,1,5,3,5,1,6,2,6,3,6,5,6,0,7,1,7,3,7,4,7,5,7]:List ℕ).length / 2,(List.ofFn x).getD (([0,3,1,3,0,4,2,4,0,5,1,5,3,5,1,6,2,6,3,6,5,6,0,7,1,7,3,7,4,7,5,7]:List ℕ).getD (2*i) 0) false=true/\(List.ofFn x).getD (([0,3,1,3,0,4,2,4,0,5,1,5,3,5,1,6,2,6,3,6,5,6,0,7,1,7,3,7,4,7,5,7]:List ℕ).getD (2*i+1) 0) false=true)=f x:=by decide +kernel
set_option maxRecDepth 100000 in
lemma CC_f:∀ x:Fin 8->Bool,PEqualNP.CircuitLowerBounds.Circuit.eval ⟨CC,23⟩ (List.ofFn x)=f x:=by decide +kernel
open PEqualNP.CircuitLowerBounds
def rowIndex (x:Fin 8->Bool):ℕ:=1*(x 0).toNat+2*(x 1).toNat+4*(x 2).toNat+8*(x 3).toNat+16*(x 4).toNat+32*(x 5).toNat+64*(x 6).toNat+128*(x 7).toNat
abbrev ordered (positive a b:Bool):Prop:=(bif positive then a&&!b else b&&!a)=false
lemma inputOrder:∀ (x:Fin 8->Bool) (i:Fin 8),ordered (f x)
   (((rawP.getD i.val 0)&&&mz 0).testBit (rowIndex x)) (x i):=by
 set_option maxRecDepth 100000 in
 set_option maxHeartbeats 0 in
 decide +kernel
lemma targetRow:∀ x:Fin 8->Bool,(tz 0).testBit (rowIndex x)=f x:=by
 set_option maxRecDepth 100000 in
 set_option maxHeartbeats 0 in
 decide +kernel
lemma orderOp:∀ p d a b c e:Bool,ordered p a c->ordered p b e ->
   ordered p (bif d then a||b else a&&b) (bif d then c||e else c&&e):=by decide
lemma orderTarget (a b:Bool) (h:ordered a a b):b=a:=by
 cases a<;>cases b<;>simp_all [ordered]
def monoGates (gs:List Gate):Prop :=
 ∀ g ∈ gs,(g.op=GateOp.and\/g.op=GateOp.or)/\g.inputs.length ≤ 2
def wires (gs:List Gate) (x:Fin 8->Bool):List Bool :=
 gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)]) (List.ofFn x)
lemma wires_add (gs:List Gate) (g:Gate) (x:Fin 8->Bool) :
   wires (gs ++ [g]) x=wires gs x ++ [g.op.eval (g.inputs.map fun i=>(wires gs x).getD i false)]:=by
 simp[wires,List.foldl_append]
lemma wires_len (gs:List Gate) (x:Fin 8->Bool):(wires gs x).length=8+gs.length:=by
 induction gs using List.reverseRecOn with
 | nil=>simp[wires]
 | append_singleton gs g ih=>simp[wires_add,ih,Nat.add_assoc]
def realizes (gs:List Gate) (w:ℕ):Prop :=
 ∃ i < 8+gs.length,∀ x:Fin 8->Bool,
   ordered (f x) (w.testBit (rowIndex x)) ((wires gs x).getD i false)
lemma realizes_keep {gs:List Gate} {w:ℕ} (h:realizes gs w) (g:Gate) :
   realizes (gs ++ [g]) w:=by
 obtain⟨i,hi,hr⟩:=h
 refine⟨i,by simp;omega,fun x=>?_⟩
 rw[wires_add,List.getD_append _ _ _ _ (by rw[wires_len];exact hi)];exact hr x
def binaryGate (d:Bool) (i j:ℕ):Gate:=⟨bif d then GateOp.or else GateOp.and,[i,j]⟩
lemma realizes_op {gs:List Gate} {a b:ℕ} (ha:realizes gs a) (hb:realizes gs b) (d:Bool) :
   ∃ g:Gate,((g.op=GateOp.and\/g.op=GateOp.or)/\g.inputs.length ≤ 2) /\
     realizes (gs ++ [g]) (op d a b):=by
 obtain⟨i,_,hi⟩:=ha;obtain⟨j,_,hj⟩:=hb
 refine⟨binaryGate d i j,by cases d<;>simp[binaryGate],8+gs.length,by simp,fun x=>?_⟩
 rw[wires_add,List.getD_append_right _ _ _ _ (by rw[wires_len]),wires_len,Nat.sub_self,op_bit];have h:=orderOp (f x) d _ _ _ _ (hi x) (hj x)
 cases d<;>simpa[binaryGate,GateOp.eval] using h
def monoResult (q:ℕ):Prop :=
 ∃ (gs:List Gate) (o:ℕ),monoGates gs/\gs.length ≤ q /\
   ∀ x:Fin 8->Bool,(wires gs x).getD o false=f x
lemma liveMono {k t:ℕ} {S:Finset ℕ} (h:Live Z0 (mz 0) (tz 0) k t S) :
   t=0->∀ gs:List Gate,monoGates gs->(∀ a ∈ S,realizes gs a)->monoResult (gs.length+k):=by
 induction h with
 | stop =>
   intro _ gs hg hr;obtain⟨i,_,hi⟩:=hr (tz 0) (by simp)
   refine⟨gs,i,hg,by omega,fun x=>?_⟩
   exact orderTarget _ _ (targetRow x ▸ hi x)
 | un _ ih=>intro h;omega
 | @bi k t d a b U _ _ _ ih =>
   intro ht gs hg hr;obtain⟨g,hg',hw⟩:=realizes_op (hr a (by simp)) (hr b (by simp)) d;have hnext:monoGates (gs ++ [g]):=by
     intro y hy
     rcases List.mem_append.1 hy with h|h
     · exact hg y h
     · obtain rfl:=List.mem_singleton.1 h
       exact hg'
   have finish:=ih ht (gs ++ [g]) hnext (by
     intro w hw'
     rcases Finset.mem_insert.1 hw' with e|e
     · exact e ▸ hw
     · exact realizes_keep (hr w (by simp[e])) g)
   convert finish using 1
   simp;omega
lemma initialMono {k:ℕ} {S:Finset ℕ} (hs:(S:Set ℕ) ⊆ WZ [] 0)
   (hl:Live Z0 (mz 0) (tz 0) k 0 S):monoResult k:=by
 have h:=liveMono hl rfl [] (by simp[monoGates]) (by
   intro a ha;obtain⟨w,hw,rfl⟩:=hs ha;simp only[rawL,List.map_nil,List.append_nil]at hw;obtain⟨i,hi,he⟩:=List.mem_iff_getElem.1 hw
   let j:Fin 8:=⟨i,by simpa only[rawP_len] using hi⟩
   refine⟨i,by simpa only[List.length_nil,Nat.add_zero] using j.isLt,fun x=>?_⟩
   have hget:rawP.getD i 0=w:=by rw[lGD,lGE hi];exact he
   have ht:=inputOrder x j;change ordered (f x) (((rawP.getD i 0)&&&mz 0).testBit (rowIndex x)) (x j) at ht;rw[hget]at ht;change ordered _ _ ((List.ofFn x).getD i false);rw[lGD,lGE (show i < (List.ofFn x).length by simpa only[List.length_ofFn] using j.isLt)]
   simpa only[Option.getD_some,List.getElem_ofFn] using ht)
 simpa using h
inductive Steps (m T:ℕ):ℕ->ℕ->Set ℕ->Prop
 | done {S}:T ∈ S->Steps m T 0 0 S
 | un {q u S a}:a ∈ S->Steps m T q u (insert (a^^^m) S)->Steps m T (q+1) (u+1) S
 | bi {q u S d a b}:a ∈ S->b ∈ S->Steps m T q u (insert (op d a b) S)->Steps m T (q+1) u S
lemma Steps.widen {m T q u S} (h:Steps m T q u S) :
   ∀ {S'},S ⊆ S'->Steps m T q u S':=by
 induction h with
 | done h=>intro _ hs;exact .done (hs h)
 | un ha _ ih=>intro _ hs;exact .un (hs ha) (ih (Set.insert_subset_insert hs))
 | bi ha hb _ ih=>intro _ hs;exact .bi (hs ha) (hs hb) (ih (Set.insert_subset_insert hs))
lemma Steps.liveCount {m T q u S} (h:Steps m T q u S) :
   ∃ k t,∃ S0:Finset ℕ,k ≤ q/\t ≤ u/\u+k ≤ q+t /\
     (S0:Set ℕ) ⊆ S/\Live Z0 m T k t S0:=by
 induction h with
 | @done S h=>exact⟨0,0,{T},le_rfl,le_rfl,le_rfl,by simpa using h,.stop⟩
 | @un q u S a ha _ ih =>
   obtain⟨k,t,S1,hk,ht,hc,hs,hl⟩:=ih
   by_cases hg:a^^^m ∈ S1
   · refine⟨k+1,t+1,insert a (S1.erase (a^^^m)),by omega,by omega,by omega,?_,.un (by rwa[Finset.insert_erase hg])⟩
     intro x hx;simp at hx
     rcases hx with rfl|⟨h1,h2⟩
     · exact ha
     · exact (hs h1).resolve_left h2
   · exact⟨k,t,S1,by omega,by omega,by omega,fun x hx=>(hs hx).resolve_left (fun e=>hg (e ▸ hx)),hl⟩
 | @bi q u S d a b ha hb _ ih =>
   obtain⟨k,t,S1,hk,ht,hc,hs,hl⟩:=ih
   by_cases hg:op d a b ∈ S1
   · by_cases hab:a=b
     · subst hab;rw[op_self]at hs
       exact⟨k,t,S1,by omega,by omega,by omega,fun x hx=>(hs hx).elim (fun e=>e ▸ ha) id,hl⟩
     refine⟨k+1,t,insert a (insert b (S1.erase (op d a b))),by omega,by omega,by omega,?_,.bi hab (al0 _ _ _) (by rwa[Finset.insert_erase hg])⟩
     intro x hx;simp at hx
     rcases hx with rfl|rfl|⟨h1,h2⟩
     · exact ha
     · exact hb
     · exact (hs h1).resolve_left h2
   · exact⟨k,t,S1,by omega,by omega,by omega,fun x hx=>(hs hx).resolve_left (fun e=>hg (e ▸ hx)),hl⟩
section countProjection
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.stepIm {a q u:ℕ} {S S':Finset ℕ} (h:Un m a S S')
   (hs:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) (u+1) (C n (Im n S)):=by
 obtain⟨ha,hsub⟩:=h.sub
 refine .un (Im_mem ha) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
 rw[and_neg hn];exact Or.inl rfl
omit hn in
lemma Bi.stepIm {a b q u:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S')
   (hs:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) u (C n (Im n S)):=by
 obtain⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (Im_mem ha) (Im_mem hb) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
 rw[and_op];exact Or.inl rfl
lemma Un.stepKill {a q u:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hc:Cst n a)
   (hs:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 hs.widen (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.stepKill {a b q u:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hc:Cst n a\/Cst n b)
   (hs:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 hs.widen (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.projectCount (hT0:T&&&n≠0) (hT1:T&&&n≠n) {k t:ℕ} {S:Finset ℕ} (h:Min R m T k t S) :
   ∃ q u,u ≤ t/\q+(S.filter (Cst n)).card+t ≤ k+u/\Steps n (T&&&n) q u (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
   refine⟨0,0,le_rfl,?_,.done (Im_mem (by simp))⟩
   rw[Finset.filter_eq_empty_iff.2];· simp
   intro x hx;simp at hx;subst hx
   rintro (h|h);exacts [hT0 h,hT1 h]
 | @un k t a U hl ih =>
   have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:a^^^m ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp[h]));have h1:(U.filter (Cst n)).card ≤ ((insert (a^^^m) U).filter (Cst n)).card :=
     Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
   by_cases hc:Cst n a
   · refine⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩
     rw[Finset.filter_insert,ite_eq_left ((Cst_neg hn).2 hc),Finset.card_insert_of_notMem (by simp[hf])]at hq;rw[Finset.filter_insert,ite_eq_left hc]
     have:=Finset.card_insert_le a (U.filter (Cst n));omega
   · refine⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩
     rw[Finset.filter_insert,ite_eq_right hc];omega
 | @bi k t d a b U hab hal hl ih =>
   have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp[h]));have h1:(U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
     Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
   have ca:=Finset.card_insert_le a (U.filter (Cst n));have cb:=Finset.card_insert_le b (U.filter (Cst n))
   by_cases hca:Cst n a
   · refine⟨q,u,hu',?_,hu.stepKill (Or.inl hca) hs⟩
     rw[Finset.filter_insert,ite_eq_left hca,Finset.filter_insert]
     by_cases hcb:Cst n b
     · rw[ite_eq_left hcb]
       rw[Finset.filter_insert,ite_eq_left (op_cst2 d hca hcb),Finset.card_insert_of_notMem (by simp[hf])]at hq
       have:=Finset.card_insert_le a (insert b (U.filter (Cst n)));omega
     · rw[ite_eq_right hcb];omega
   · rw[Finset.filter_insert,ite_eq_right hca,Finset.filter_insert]
     by_cases hcb:Cst n b
     · refine⟨q,u,hu',?_,hu.stepKill (Or.inr hcb) hs⟩
       rw[ite_eq_left hcb];omega
     · refine⟨q+1,u,hu',?_,hu.stepIm hs⟩
       rw[ite_eq_right hcb];omega
end countProjection
lemma minimumInputLive {Z q:ℕ}
   (h0:tz Z≠0) (h1:tz Z≠mz Z)
   (hs:Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z))) :
   ∃ k ≤ q,∃ t,∃ S:Finset ℕ,(S:Set ℕ) ⊆ WZ [] Z /\
     Live Z0 (mz Z) (tz Z) k t S /\
     ∀ j < k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)):=by
 classical
 have hex:∃ j,Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)):=⟨q,hs⟩;obtain⟨k,hk,t,S,hS,hl⟩:=(Nat.find_spec hex).live;have heq:=le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS));have lower:∀ j < k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) :=
   fun j hj=>Nat.find_min hex (by omega)
 have hCS:C (mz Z) (S:Set ℕ) ⊆ C (mz Z) (WZ [] Z):=by
   rintro x (hx|hx)
   · exact hS hx
   · exact Or.inr hx
 have hm:Min Z0 (mz Z) (tz Z) k t S :=
   ⟨hl,fun j hj h=>lower j hj (h.mono le_rfl hCS)⟩
 have hbd:∀ x ∈ S,x&&&mz Z=x:=by
   intro x hx
   rcases hS hx with ⟨w,_,rfl⟩|h
   · rw[Nat.and_assoc,Nat.and_self]
   · simp at h;rcases h with rfl|rfl<;>simp
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,Nat.and_assoc,Nat.and_self]
 obtain⟨hz,ho⟩:=hm.proper hT h0 h1 hbd
 refine⟨k,hk.trans (Nat.find_min' hex hs),t,S,?_,hl,lower⟩
 intro x hx
 rcases hS hx with h|h
 · exact h
 · simp at h;rcases h with rfl|rfl
   · exact absurd hx hz
   · exact absurd hx ho
namespace BinarySearch
noncomputable section core
def nots (f:Nat->Nat->List W->Bool) (m g e n z q:Nat) (v r:List W):Bool :=
 (List.rec (motive:=fun _=>Bool) (false) (fun a _ ih=>(Bool.rec (motive:=fun _=>Bool) (ih) (true) ((Bool.rec (motive:=fun _=>Bool) ((st (Nat.xor a.s m) (fun s=>(st z (fun z=>ins ⟨s,a.b,a.a,a.c,0⟩ v (fun v=>(Bool.rec (motive:=fun _=>Bool) ((Bool.rec (motive:=fun _=>Bool) (false) (child (f s) g (fun h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive:=fun _=>Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def mv (F:Nat->Nat->Nat->List W->Bool) (l m g k t z:Nat) (v:List W) (y:Nat):Bool :=
 (fun n=>Bool.rec (motive:=fun _=>Bool) (prd t (fun s=>nots (fun q z v=>cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
     Bool.rec (motive:=fun _=>Bool) (prd s (fun s=>nots (fun q' z v=>cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
         node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
         m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
       (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
     m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
   (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g:Nat) (fuel:Nat):Nat->Nat->Nat->List W->Bool :=
 Nat.rec (motive:=fun _=>Nat->Nat->Nat->List W->Bool) (fun _ _ _ _=>true)
   (fun _ ih k t z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y=>mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K:Nat) (fuel:Nat):Nat->Nat->Nat->List W->Bool :=
 Nat.rec (motive:=fun _=>Nat->Nat->Nat->List W->Bool) (fun _ _ _ _=>true)
   (fun _ ih k t z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
     Bool.rec (motive:=fun _=>Bool) (mv (look l m g K) l m g k t z v y) true
       (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
def Cl (P:List ℕ) (T k t:ℕ) (b:ℕ->ℕ) (S:Finset ℕ):Prop :=
 ∀ j < P.length,∀ q u,u ≤ t->q+b j+t < k+u ->
   ¬ Steps (P.getD j 0) (T&&&P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P:List ℕ) (T l k t z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:Rep v S
 wok:∀ w ∈ v,WOk P w
 good:∀ w ∈ v,Good l w.s
 bud:∃ b:ℕ->ℕ,(∀ j < P.length,b j ≤ 15)/\Cl P T k t b S/\z=pk P.length (fun j=>16+b j - cnt v j)
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma cnt_le {k k' t:ℕ} {v:List W} {S:Finset ℕ} {b:ℕ->ℕ} (hr:Rep v S) (hw:∀ w ∈ v,WOk P w)
   (hc:Cl P T k t b S) (hm:Min R m T k' t S) (hk:k' ≤ k):∀ j < P.length,cnt v j ≤ b j:=by
 intro j hj;obtain⟨p1,p2,p3⟩:=X.hP j hj;obtain⟨q,u,hu,hq,hs⟩:=hm.projectCount p1 p2 p3;have hqb:¬ q+b j+t < k+u:=fun h=>hc j hj q u hu h hs
 have:cnt v j ≤ (S.filter (Cst (P.getD j 0))).card:=by
   have e:cnt v j=(v.filter (fun w=>w.c.testBit (5*j))).length:=by
     clear hr hw
     induction v with
     | nil=>rfl
     | cons w v ih =>
       rw[cnt_cons,ih,List.filter_cons,fl]
       cases w.c.testBit (5*j)<;>simp;omega
   rw[e,← lLM W.s,← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))];apply Finset.card_le_card;intro x hx;simp only[lMT,lMM,lMF]at hx;obtain⟨w,⟨h1,h2⟩,rfl⟩:=hx;rw[Finset.mem_filter];exact⟨hr.mem.2 ⟨w,h1,rfl⟩,(hw w h1).cst hj h2⟩
 omega
lemma guard_ok {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hr:StOk P T l k t z v S) (hm:Min R m T k' t S) (hk:k' ≤ k) :
   Nat.beq (Nat.land z g) g=true:=by
 obtain⟨b,hb,hc,hz⟩:=hr.bud;have hle:=cnt_le X hr.rep hr.wok hc hm hk;rw[nl,hz,X.hg,pk_guard];· simp
 intro j hj
 have:=hb j hj;have:=hle j hj;omega
lemma child_sound {f:ℕ->List W->Bool} {z t k k':ℕ} {r:List W} {S:Finset ℕ}
   {mk:(List W->Bool)->Bool} (hmk:∀ h,mk h=h r)
   (hr:StOk P T l k t z r S) (hm:Min R m T k' t S) (hk:k' ≤ k) (h:child f g mk z=false):f z r=false:=by
 simp only[child,bR,st_eq,guard_ok X hr hm hk,cond_true,hmk]at h;exact h
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma bi_st {k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {d':Bool} {a c:W} {ka kc:Bool}
   (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hb:Bi R d' a.s c.s S S')
   (hl:Live R m T k' t S') (ha:a ∈ v) (hc:c ∈ v) (hka:ka=decide (a.s ∈ S')) (hkc:kc=decide (c.s ∈ S'))
   (hsh:Shape (opW d' a c) a c v ka kc r) :
   StOk P T l k t (z+(a.c&&&c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' /\
   Nat.beq (Nat.land (z+(a.c&&&c.c) - (opW d' a c).c) g) g=true:=by
 obtain⟨b,hb15,hcl,hz⟩:=hs.bud;have hle:=cnt_le X hs.rep hs.wok hcl hm (by omega);have hab:a.s≠c.s:=hb.1;have hfr:=hb.fresh hl hm.2;have hfS:(opW d' a c).s ∉ S:=by rw[opW_s];exact fun h=>hfr (sub_C _ _ (by simpa using h))
 have wa:=hs.wok a ha;have wc:=hs.wok c hc;have wo:=opW_ok d' wa wc;have hrep:Rep r S':=by
   refine hsh.rep hs.rep ha hc hab hfS fun x=>?_
   obtain⟨_,U,e1,e2,_⟩:=hb;rw[opW_s]at hfS ⊢;rw[e2,Finset.mem_insert]
   constructor
   · rintro (h|h)
     · exact Or.inl h
     · refine Or.inr ⟨by rw[e1];simp[h],?_,?_⟩
       · rintro rfl;rw[hka,e2];simp[h]
       · rintro rfl;rw[hkc,e2];simp[h]
   · rintro (h|⟨h,f1,f2⟩)
     · exact Or.inl h
     · rw[e1]at h;simp only[Finset.mem_insert]at h
       rcases h with h|h|h
       · have:=f1 h;rw[hka,decide_eq_true_eq,e2,Finset.mem_insert]at this;rw[h];exact this
       · have:=f2 h;rw[hkc,decide_eq_true_eq,e2,Finset.mem_insert]at this;rw[h];exact this
       · exact Or.inr h
 have hwok:∀ w ∈ r,WOk P w:=fun w hw=>(hsh.mem hw).elim (fun e=>e ▸ wo) (hs.wok w);have hgood:∀ w ∈ r,Good l w.s:=fun w hw=>by
   rcases hsh.mem hw with rfl|h
   · rw[opW_s];exact op_good _ (hs.good a ha) (hs.good c hc)
   · exact hs.good w h
 let b':ℕ->ℕ:=fun j=>b j - max (fl a j) (fl c j)
 have hcl':Cl P T k t b' S':=by
   intro j hj q u hu hq hsol;have hl1:=hle j hj;have h2:=cnt_two ha hc hs.rep.1 hab j;simp only[b']at hq
   by_cases hkill:a.c.testBit (5*j)=true\/c.c.testBit (5*j)=true
   · refine hcl j hj q u hu ?_ (hb.stepKill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
     have:1 ≤ max (fl a j) (fl c j):=by
       rcases hkill with h|h<;>simp[fl,h]
     have:=fl_le a j;have:=fl_le c j;omega
   · push Not at hkill
     refine hcl j hj (q+1) u hu ?_ (hb.stepIm hsol)
     have e1:fl a j=0:=by simp[fl,hkill.1]
     have e2:fl c j=0:=by simp[fl,hkill.2]
     rw[e1,e2]at hq;simp at hq;omega
 have hmin:=hb.min hl hm.2;have hle':=cnt_le X hrep hwok hcl' hmin hk;have num:∀ j < P.length,1 ≤ 16+b j - cnt v j+fl a j*fl c j/\fl (opW d' a c) j ≤ 1 /\
     16 ≤ 16+b j - cnt v j+fl a j*fl c j - fl (opW d' a c) j/\16+b j - cnt v j+fl a j*fl c j - fl (opW d' a c) j < 32 /\
     16+b j - cnt v j+fl a j*fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0)=16+b' j - cnt r j:=by
   intro j hj;have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_two ha hc hs.rep.1 hab j;have q4:=hb15 j hj;have q5:=hsh.cnt j;have q6:=fl_le a j;have q7:=fl_le c j;have q8:=fl_le (opW d' a c) j;simp only[b']at q2 ⊢
   generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (opW d' a c) j=fo at *
   interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5 ⊢<;>omega
 have e1:z+(a.c&&&c.c) - (opW d' a c).c=pk P.length (fun j=>16+b j - cnt v j+fl a j*fl c j - fl (opW d' a c) j):=by
   rw[hz,fl_and wa,fl_pk wo,pk_add,pk_sub];intro j hj;have:=num j hj;omega
 refine⟨⟨hrep,hwok,hgood,b',fun j hj=>?_,hcl',?_⟩,?_⟩
 · have:=hb15 j hj;simp only[b'];omega
 · rw[e1]
   have ea:(bif ka then a.c else 0)=pk P.length (fun j=>bif ka then fl a j else 0):=by
     cases ka
     · simp[pk]
     · exact fl_pk wa
   have ec:(bif kc then c.c else 0)=pk P.length (fun j=>bif kc then fl c j else 0):=by
     cases kc
     · simp[pk]
     · exact fl_pk wc
   have le1:∀ j,(bif ka then fl a j else 0) ≤ 1:=fun j=>by cases ka<;>simp[fl_le]
   have le2:∀ j,(bif kc then fl c j else 0) ≤ 1:=fun j=>by cases kc<;>simp[fl_le]
   rw[ea,ec,pk_sub,pk_sub]
   · exact pk_congr fun j hj=>(num j hj).2.2.2.2
   · intro j hj;have:=num j hj;have:=le1 j;have:=le2 j;omega
   · intro j hj;have:=num j hj;have:=le1 j;omega
 · rw[e1,nl,X.hg,pk_guard];· simp
   intro j hj;have:=num j hj;omega
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma rect_ok {t k k' z:ℕ} {r:List W} {S:Finset ℕ} (hr:StOk P T l k t z r S) (hm:Min R m T k' t S) (hk:k' ≤ k)
   (hn:r.length+t=k+1):rect (pos' t) l (wst (pos' t) l r) r []=false:=by
 cases hrect:rect (pos' t) l (wst (pos' t) l r) r [] with
 | false=>rfl
 | true =>
     exfalso
     have hs:=hm.size;have hcard:=hr.rep.card;have hpos:0 < S.card:=hm.1.pos;have htight:S.card+t=k'+1:=by omega
     rw[rect_false (o:=wst (pos' t) l r)]at hrect;· simp at hrect
     · have hnd:r.Pairwise (fun a b=>a.s≠b.s):=List.pairwise_map.1 hr.rep.1
       refine hnd.imp_of_mem fun {a b} ha hb' hab=>?_
       by_contra hhit
       rw[Bool.not_eq_false]at hhit;obtain⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hit_spec hhit;have hu:∀ w,∀ i,(Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i=true->AA.testBit i=true:=by
         intro w i hi;simp only[nl,tBA,sp_bit,bAT]at hi;exact (X.lg i hi.1.1).2
       obtain⟨i2,b1,b2,b3⟩:=flag_seg segX_ok (hu b.s) hs1 x1;obtain⟨i1,a1,a2,a3⟩:=flag_seg segX_ok (hu a.s) hs1 x2;obtain⟨j2,d1,d2,d3⟩:=flag_seg segY_ok (hu b.s) hs2 y1;obtain⟨j1,c1,c2,c3⟩:=flag_seg segY_ok (hu a.s) hs2 y2;obtain⟨l1,u1⟩:=uq_of hr.rep ha a3;obtain⟨l2,u2⟩:=uq_of hr.rep hb' b3;obtain⟨l3,u3⟩:=uq_of hr.rep ha c3;obtain⟨l4,u4⟩:=uq_of hr.rep hb' d3;have g1:∀ w ∈ S,w.testBit i1=w.testBit i2:=by
         intro w hw;obtain⟨w',hw',rfl⟩:=hr.rep.mem.1 hw;exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
       have g2:∀ w ∈ S,w.testBit (NN+j1)=w.testBit (NN+j2):=by
         intro w hw;obtain⟨w',hw',rfl⟩:=hr.rep.mem.1 hw;exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
       have ma:=hr.rep.mem.2 ⟨a,ha,rfl⟩;have mb:=hr.rep.mem.2 ⟨b,hb',rfl⟩
       rcases Nat.eq_zero_or_pos t with rfl|htp
       · have hd':pos' 0=false:=by simp[pos']
         rw[hd']at u1 u2 u3 u4;exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
           ma mb hab g1 g2 u1 u2 u3 u4
       · have hd':pos' t=true:=by simp[pos',htp]
         rw[hd']at u1 u2 u3 u4;exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
           ma mb hab g1 g2 u1 u2 u3 u4
     · simp
lemma hit_ht {k t z:ℕ} {r:List W} {S:Finset ℕ} {d:Bool} (hr:StOk P T l k t z r S) {a b:W} (ha:a ∈ r) (hb:b ∈ r)
   (h:hit (flag false l (wst d l r) a) (flag false l (wst d l r) b)=true):Ht NN m T d S a.s b.s:=by
 obtain⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hit_spec h;have hu:∀ w,∀ i,(Nat.land (sp false l w) (wst d l r)).testBit i=true->AA.testBit i=true:=by
   intro w i hi;simp only[nl,tBA,sp_bit,bAT]at hi;exact (X.lg i hi.1.1).2
 have uq:∀ {w:W} {i:ℕ},w ∈ r->(Nat.land (sp false l w.s) (wst d l r)).testBit i=true ->
     l.testBit i=true/\Uq NN d S w.s i/\w.s.testBit i=true:=by
   intro w i hw hi;have hi2:=hi;simp only[nl,tBA,sp_bit,bAT]at hi2;obtain⟨⟨hl,hs⟩,ho⟩:=hi2;have hsd:sepb NN d w.s i=true:=by
     cases d
     · exact hs
     · exact sepb_weak _ hs
   obtain⟨q1,q2⟩:=uq_of hr.rep hw (d:=d) (l:=l) (i:=i) (by
     simp only[nl,tBA,sp_bit,bAT];exact⟨⟨hl,hsd⟩,ho⟩)
   refine⟨q1,q2,?_⟩
   revert hs;simp only[sepb,cond_false];cases w.s.testBit i<;>simp
 obtain⟨i1,a1,a2,a3⟩:=flag_seg segX_ok (hu a.s) hs1 x1;obtain⟨i2,b1,b2,b3⟩:=flag_seg segX_ok (hu b.s) hs1 x2;obtain⟨j1,c1,c2,c3⟩:=flag_seg segY_ok (hu a.s) hs2 y1;obtain⟨j2,d1,d2,d3⟩:=flag_seg segY_ok (hu b.s) hs2 y2;obtain⟨l1,u1,p1⟩:=uq ha a3;obtain⟨l2,u2,p2⟩:=uq hb b3;obtain⟨l3,u3,p3⟩:=uq ha c3;obtain⟨l4,u4,p4⟩:=uq hb d3
 refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
   exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
   exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma nk_ok {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S) (hm:Min R m T k' t S)
   (hx:k' ≤ S.card+t) (hst:flk l (wst (pos' t) l v) v star=false):NK R m T k' t S:=by
 rw[flk_eq]at hst;have hsz:=hm.size;have av:∀ a:ℕ,a ∈ S->∃ p q:ℕ,p ∈ S/\q ∈ S/\p≠q/\p≠a/\q≠a/\Ht NN m T (pos' t) S p q:=by
   intro a ha;obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 ha;obtain⟨p,q,hpq,hh,h1,h2⟩:=star_false (F:=flag false l (wst (pos' t) l v)) (a:=wa) hs.rep.nodup hst;have hp:p ∈ v:=hpq.subset (by simp);have hq:q ∈ v:=hpq.subset (by simp);have hne:p≠q:=by
     have:=hs.rep.nodup.sublist hpq
     simpa using this
   refine⟨p.s,q.s,hs.rep.mem.2 ⟨p,hp,rfl⟩,hs.rep.mem.2 ⟨q,hq,rfl⟩,fun e=>hne (hs.rep.inj hp hq e),fun e=>h1 (hs.rep.inj hp hwa e),
     fun e=>h2 (hs.rep.inj hq hwa e),hit_ht X hs hp hq hh⟩
 have he:∀ t',pos' t=true\/t=t'->pos' t=true\/t'=0:=by
   intro t' h
   rcases h with h|h
   · exact Or.inl h
   · subst h
     rcases Nat.eq_zero_or_pos t with h|h
     · exact Or.inr h
     · exact Or.inl (by simp[pos',h])
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U)->S1=insert (op d a b) U->a ∈ U->b ∉ U->False:=by
   rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
   have hab:=hb.1;have hfS:op d a b ∉ insert a (insert b U):=fun h=>hb.fresh hl hm.2 (sub_C _ _ (by simpa using h));have hf:op d a b ∉ U:=fun h=>hfS (by simp[h]);have eS:insert a (insert b U)=insert b U:=Finset.insert_eq_of_mem (by simp[ha]);obtain⟨x,f,h1,h2,h3⟩:=chrom (N:=NN) (e:=pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl));rw[Finset.card_insert_of_notMem hf]at h1;rw[eS,Finset.card_insert_of_notMem hbU]at hx;obtain⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=av a (by simp)
   have:=ht_bi hab (Or.inr rfl) hl hp hq (fun e=>absurd e hpa) (fun _=>hbU) (fun e=>absurd e hqa) (fun _=>hbU) hh
   have m1:=phi_mem (g:=op d a b) hp;have m2:=phi_mem (g:=op d a b) hq;have hne:(if p=a\/p=b then op d a b else p)≠(if q=a\/q=b then op d a b else q):=by
     simp only[hpa,hqa,false_or];have h1':p=b\/p ∈ U:=by simp at hp;tauto
     have h2':q=b\/q ∈ U:=by simp at hq;tauto
     split_ifs with r s s
     · exact absurd (r.trans s.symm) hpq
     · intro e;exact hf (e ▸ h2'.resolve_left s)
     · intro e;exact hf (e ▸ h1'.resolve_left r)
     · exact hpq
   have k1:=h3 _ m1 _ m2 hne this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
 constructor
 · intro d a b S1 k0 hk' hb hl
   by_contra hc
   obtain⟨hab,U,e1,e2,hal⟩:=id hb;have hfS:op d a b ∉ S:=fun h=>hb.fresh hl (by rw[← hk'];exact hm.2) (sub_C _ _ (by simpa using h));have hf:op d a b ∉ U:=fun h=>hfS (by rw[e1];simp[h]);have hs1:=(hb.min hl (by rw[← hk'];exact hm.2)).size.1;have hcS1:S1.card=U.card+1:=by rw[e2,Finset.card_insert_of_notMem hf]
   by_cases ha:a ∈ U
   · by_cases hbU:b ∈ U
     · have:S=U:=by rw[e1,Finset.insert_eq_of_mem hbU,Finset.insert_eq_of_mem ha]
       rw[this]at hx;omega
     · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
   · by_cases hbU:b ∈ U
     · exact kb d b a S1 k0 hk' hb.symm hl U (by rw[e1,Finset.insert_comm]) (by rw[e2,op_comm]) hbU ha
     · have:S.card=U.card+2:=by
         rw[e1,Finset.card_insert_of_notMem (by simp[hab,ha]),Finset.card_insert_of_notMem hbU]
       omega
 · rintro a S1 k0 t0 rfl rfl hu hl
   by_contra hc
   obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m ∉ U:=fun h=>hu.fresh hl hm.2 (sub_C _ _ (by simp[h]));have ha:a ∈ U:=by
     by_contra ha
     rw[Finset.card_insert_of_notMem hf,Finset.card_insert_of_notMem ha]at hc;omega
   have eS:insert a U=U:=Finset.insert_eq_of_mem ha;obtain⟨x,f,h1,h2,h3⟩:=chrom (N:=NN) (e:=true) hl (hu.min hl hm.2).2 (Or.inl rfl);rw[Finset.card_insert_of_notMem hf]at h1;rw[eS]at hx;obtain⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=av a (by simp);have hpos:pos' (t0+1)=true:=by simp[pos']
   rw[hpos]at hh
   have:=ht_un hp hq (fun e=>absurd e hpa) (fun e=>absurd e hqa) hh
   simp only[hpa,hqa,if_false]at this;have m1:p ∈ insert (a^^^m) U:=by rw[eS]at hp;simp[hp]
   have m2:q ∈ insert (a^^^m) U:=by rw[eS]at hq;simp[hq]
   have k1:=h3 _ m1 _ m2 hpq this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
lemma tst_sound {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S) (hm:Min R m T k' t S) (hk:k' ≤ k) :
   ∃ y,(∀ F:ℕ->Bool,tst (pos' t) l (k+1 - t) v F=F y)/\(y=0\/(y=1/\v.length+t=k/\NK R m T k' t S)):=by
 have hsz:=hm.size;have hcard:=hs.rep.card;have e:∀ F:ℕ->Bool,tst (pos' t) l (k+1 - t) v F=bif Nat.beq v.length (k+1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
     (bif Nat.beq (v.length+1) (k+1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
       (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0):=by
   intro F;change (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (F 0) (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
       (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length+1) (k+1 - t)))
     (Bool.rec (motive:=fun _=>Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k+1 - t)):Bool)=_
   rw[bR,bR,bR,bR,bR]
 cases h1:Nat.beq v.length (k+1 - t) with
 | true =>
   have h1':=Nat.eq_of_beq_eq_true h1;have hr:=rect_ok X hs hm hk (by omega);exact⟨0,fun F=>by rw[e,h1,hr];rfl,Or.inl rfl⟩
 | false =>
   cases h2:Nat.beq (v.length+1) (k+1 - t) with
   | false=>exact⟨0,fun F=>by rw[e,h1,h2];rfl,Or.inl rfl⟩
   | true =>
     have h2':=Nat.eq_of_beq_eq_true h2;have hbip:bip l (wst (pos' t) l v) v []=false:=by
       obtain⟨x,f,q1,q2,q3⟩:=chrom (N:=NN) (e:=pos' t) hm.1 hm.2 (by
         rcases Nat.eq_zero_or_pos t with h|h
         · exact Or.inr h
         · exact Or.inl (by simp[pos',h]))
       refine bip_aux (col:=f) v [] [] ?_ (by simp) (by simp) ?_
       · intro w hw
         have:=q2 w.s (hs.rep.mem.2 ⟨w,hw,rfl⟩);omega
       · have hnd:v.Pairwise (fun a b=>a.s≠b.s):=List.pairwise_map.1 hs.rep.1
         refine hnd.imp_of_mem fun {a b} ha hb hab hh=>?_
         exact q3 b.s (hs.rep.mem.2 ⟨b,hb,rfl⟩) a.s (hs.rep.mem.2 ⟨a,ha,rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
     cases h3:flk l (wst (pos' t) l v) v star with
     | true=>exact⟨0,fun F=>by rw[e,h1,h2,hbip,h3];rfl,Or.inl rfl⟩
     | false=>exact⟨1,fun F=>by rw[e,h1,h2,hbip,h3];rfl,Or.inr ⟨rfl,by omega,nk_ok X hs hm (by omega) h3⟩⟩
lemma cv_ok {t k k' z:ℕ} {v:List W} {S:Finset ℕ} {b:Bool} (hs:StOk P T l k t z v S) (hl:Live R m T k' t S)
   (h:cv (pos' t) l v b=false):b=false:=by
 have hcov:Nat.beq (cov (pos' t) l v) l=true:=by
   rw[nBE];apply Nat.eq_of_testBit_eq;intro i
   cases hli:l.testBit i with
   | false =>
     by_contra hc
     obtain⟨w,_,hw⟩:=(cov_bit _ _ _ _).1 (by simpa using hc);rw[sp_bit,hli]at hw;simp at hw
   | true =>
     rw[cov_bit];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i hli;obtain⟨w,hw,hs1⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=hs.rep.mem.1 hw;exact⟨w',hw',by rw[sp_bit,hli,hs1];rfl⟩
 simp only[cv,bR,hcov,cond_true]at h
 cases hp:pos' t<;>rw[hp]at h<;>simpa using h
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma gate_sound {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
   (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hd:d=pos' t) (hn:n=v.length)
   (hSe:S'.card ≤ e) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a ∈ v) (hc:c ∈ v)
   (hp:pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false) :
   ∃ z' r,f z' r=false/\StOk P T l k t z' r S'/\∀ w ∈ r,w=opW d' a c\/w ∈ v:=by
 subst hd hn;have hmin:=hb.min hl hm.2;have hpos:=hl.pos;have hfr:=hb.fresh hl hm.2;have hosS:∀ w ∈ v,w.s≠(opW d' a c).s:=fun w hw e=>hfr (by
   rw[← opW_s,← e];exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have ho0:(opW d' a c).s≠0:=fun e=>hfr (by rw[← opW_s,e];simp[C]);have ho1:(opW d' a c).s≠m:=fun e=>hfr (by rw[← opW_s,e];simp[C]);obtain⟨r0,hr0,hins⟩:=ins_spec (opW d' a c) v hosS;obtain⟨s1,s2,s3,s4⟩:=shape_all hosS hr0 hs.rep.1 ha hc hb.1;have hp:=pair_false hp d'
 generalize hoa:dfc (pos' t) d' l (wst (pos' t) l v) a c=da at hp
 generalize hoc:dfc (pos' t) d' l (wst (pos' t) l v) c a=dc at hp
 have filt:∀ {x y:W},(∀ i,(Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i=true->bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) ->
     dfc (pos' t) d' l (wst (pos' t) l v) x y=0:=by
   intro x y hu;unfold dfc
   generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)=u at *
   cases d'
   · simp only[Bool.cond_false,nl,nx]at hu ⊢
     apply Nat.eq_of_testBit_eq;intro i
     have:=hu i
     rw[tBX,tBA];cases h1:u.testBit i<;>simp_all
   · simp only[Bool.cond_true,nl,nsr]at hu ⊢
     apply Nat.eq_of_testBit_eq;intro i
     have:=hu i
     rw[tBA,Nat.testBit_shiftRight];cases h1:u.testBit i<;>simp_all
 have fa:a.s ∉ S'->da=0:=fun h=>by
   rw[← hoa];exact filt fun i hi=>drop_ok X hs.rep hb hl ha h hi
 have fc:c.s ∉ S'->dc=0:=fun h=>by
   rw[← hoc];exact filt fun i hi=>drop_ok X hs.rep hb.symm hl hc h hi
 have b0:∀ {q:ℕ},q=0->Nat.beq q 0=true:=fun h=>by rw[h];rfl
 have hput:∀ h,put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h=h r0:=fun h=>by
   rw[put_eq (by cases d'<;>rfl) (by cases d'<;>rfl) ho0 ho1,hins]
 have hv2:2 ≤ v.length:=by
   rw[← hs.rep.card]
   have:({a.s,c.s}:Finset ℕ) ⊆ S:=by
     intro x hx;simp at hx;rcases hx with rfl|rfl;exacts [hb.sub.1,hb.sub.2.1]
   have h2:=Finset.card_le_card this;rwa[Finset.card_pair hb.1]at h2
 have hpr:Nat.pred v.length+1=v.length:=by simp[Nat.pred_eq_sub_one];omega
 have main:∀ {ka kc:Bool} {r:List W},ka=decide (a.s ∈ S')->kc=decide (c.s ∈ S')->Shape (opW d' a c) a c v ka kc r ->
     r.length=S'.card/\StOk P T l k t (z+(a.c&&&c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' /\
     ∀ w ∈ r,w=opW d' a c\/w ∈ v:=by
   intro ka kc r h1 h2 h3
   have:=(bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
   exact⟨this.rep.card.symm,this,fun w hw=>h3.mem hw⟩
 have hguard:Nat.beq (Nat.land (z+(a.c&&&c.c) - (opW d' a c).c) g) g=true:=by
   by_cases q1:a.s ∈ S'<;>by_cases q2:c.s ∈ S'
   · exact (bi_st X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s4).2
   · exact (bi_st X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s2).2
   · exact (bi_st X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s3).2
   · exact (bi_st X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s1).2
 have fin:∀ {z':ℕ} {r:List W} {mk:(List W->Bool)->Bool},(∀ h,mk h=h r)->StOk P T l k t z' r S'->(∀ w ∈ r,w=opW d' a c\/w ∈ v) ->
     child f g mk z'=false->∃ z' r,f z' r=false/\StOk P T l k t z' r S'/\∀ w ∈ r,w=opW d' a c\/w ∈ v :=
   fun {z' r mk} h1 h2 h3 h4=>⟨z',r,child_sound X h1 h2 hmin hk h4,h2,h3⟩
 by_cases q1:a.s ∈ S'<;>by_cases q2:c.s ∈ S'
 · obtain⟨c1,c3,c4⟩:=main (by simp[q1]) (by simp[q2]) s4
   have hlen:=s4.len;simp at hlen;have hmid:=mid_false (modeF_false hp (fun h=>by omega) (fun h=>by omega)) hguard
   exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
 · obtain⟨c1,c3,c4⟩:=main (by simp[q1]) (by simp[q2]) s2
   have hlen:=s2.len;simp only[Bool.cond_true,Bool.cond_false]at hlen;have hmid:=mid_false (modeF_false hp (fun h=>by omega) (fun h=>Or.inr (fc q2))) hguard
   exact fin (fun h=>by rw[hput,rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
 · obtain⟨c1,c3,c4⟩:=main (by simp[q1]) (by simp[q2]) s3
   have hlen:=s3.len;simp only[Bool.cond_true,Bool.cond_false]at hlen;have hmid:=mid_false (modeF_false hp (fun h=>by omega) (fun h=>Or.inl (fa q1))) hguard
   exact fin (fun h=>by rw[hput,rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
 · obtain⟨c1,c3,c4⟩:=main (by simp[q1]) (by simp[q2]) s1
   have hlen:=s1.len;simp only[Bool.cond_false]at hlen;have hmid:=mid_false (modeF_false hp (fun h=>⟨fa q1,fc q2⟩) (fun h=>Or.inl (fa q1))) hguard;exact fin (fun h=>by rw[hput,rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma un_st {k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {a:W} {ka:Bool}
   (hs:StOk P T l (k+1) (t+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k' ≤ k) (hb:Un m a.s S S')
   (hl:Live R m T k' t S') (ha:a ∈ v) (hka:ka=decide (a.s ∈ S'))
   (hsh:bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
   StOk P T l k t (z - (bif ka then a.c else 0)) r S':=by
 obtain⟨b,hb15,hcl,hz⟩:=hs.bud;have hle:=cnt_le X hs.rep hs.wok hcl hm (by omega);have hfr:=hb.fresh hl hm.2;have hfS:a.s^^^m ∉ S:=fun h=>hfr (sub_C _ _ (by simpa using h));have wa:=hs.wok a ha;have haS:a.s ∈ S:=hb.sub.1;have wo:WOk P (notW m a):=by
   refine⟨wa.pb,wa.pa,by rw[Nat.or_comm];exact wa.ec,fun j hj h=>?_,fun j hj h=>?_⟩
   · change (a.s^^^m)&&&_=_
     rw[and_neg (X.hP j hj).1,wa.cb j hj h];simp
   · change (a.s^^^m)&&&_=_
     rw[and_neg (X.hP j hj).1,wa.ca j hj h];simp
 have hov:((notW m a :: v).map W.s).Nodup:=by
   simp only[List.map_cons,List.nodup_cons]
   refine⟨fun hm=>hfS ?_,hs.rep.1⟩
   rw[← hs.rep.2];simpa[notW] using hm
 have hov2:∀ x,x ∈ (notW m a :: v).map W.s<->x=a.s^^^m\/x ∈ S:=fun x=>by
   rw[← hs.rep.2];simp[notW]
 have hS':∀ x,x ∈ S'<->x=a.s^^^m\/(x ∈ S/\(x=a.s->ka=true)):=by
   intro x;obtain⟨U,e1,e2⟩:=hb;rw[e2,Finset.mem_insert]
   constructor
   · rintro (h|h)
     · exact Or.inl h
     · refine Or.inr ⟨by rw[e1];simp[h],?_⟩
       rintro rfl;rw[hka,e2];simp[h]
   · rintro (h|⟨h,f1⟩)
     · exact Or.inl h
     · rw[e1]at h;simp only[Finset.mem_insert]at h
       rcases h with h|h
       · have:=f1 h;rw[hka,decide_eq_true_eq,e2,Finset.mem_insert]at this;rw[h];exact this
       · exact Or.inr h
 have hne:a.s≠a.s^^^m:=fun e=>hfS (e ▸ haS);have hrep:Rep r S':=by
   cases hkk:ka with
   | true =>
     rw[hkk]at hsh hS';have hn:=(hsh.map W.s).nodup_iff.2 hov
     refine⟨hn,Finset.ext fun x=>?_⟩
     rw[lMT,(hsh.map W.s).mem_iff,hov2,hS'];simp
   | false =>
     rw[hkk]at hsh hS';have hn:=(hsh.map W.s).nodup_iff.2 hov;simp only[List.map_cons,List.nodup_cons]at hn
     refine⟨hn.2,Finset.ext fun x=>?_⟩
     have hx:=(hsh.map W.s).mem_iff (a:=x);rw[hov2]at hx;simp only[List.map_cons,lMC]at hx;rw[lMT,hS']
     constructor
     · intro h1
       rcases hx.1 (Or.inr h1) with e|e
       · exact Or.inl e
       · exact Or.inr ⟨e,fun e=>absurd (e ▸ h1) hn.1⟩
     · rintro (e|⟨e,f1⟩)
       · exact (hx.2 (Or.inl e)).resolve_left fun e'=>hne (e'.symm.trans e)
       · exact (hx.2 (Or.inr e)).resolve_left fun e'=>by simpa using f1 e'
 have hmem:∀ w ∈ r,w=notW m a\/w ∈ v:=by
   intro w hw
   have:w ∈ notW m a :: v:=by
     cases hkk:ka<;>rw[hkk]at hsh
     · exact List.Perm.subset hsh (by simp[hw])
     · exact List.Perm.subset hsh hw
   simpa using this
 have hcnt:∀ j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:=by
   intro j;have ef:fl (notW m a) j=fl a j:=rfl
   cases hkk:ka<;>rw[hkk]at hsh
   · have:=cnt_perm hsh j;simp only[cnt_cons,ef]at this;simp;omega
   · have:=cnt_perm hsh j;simp only[cnt_cons,ef]at this;simp;omega
 have hwok:∀ w ∈ r,WOk P w:=fun w hw=>(hmem w hw).elim (fun e=>e ▸ wo) (hs.wok w);have hgood:∀ w ∈ r,Good l w.s:=fun w hw=>by
   rcases hmem w hw with rfl|h
   · have hg:=hs.good a ha
     refine⟨fun i j h h1 h2=>?_,fun i j h h1 h2=>?_⟩
     · change (a.s^^^m).testBit i=(a.s^^^m).testBit j
       rw[tBX,tBX,hg.1 i j h h1 h2,(X.lg i h1).1.1,(X.lg j h2).1.1]
     · change (a.s^^^m).testBit (NN+i)=(a.s^^^m).testBit (NN+j)
       rw[tBX,tBX,hg.2 i j h h1 h2,(X.lg i h1).1.2.1,(X.lg j h2).1.2.1]
   · exact hs.good w h
 let b':ℕ->ℕ:=b
 have hcl':Cl P T k t b' S':=by
   intro j hj q u hu hq hsol
   by_cases hkill:a.c.testBit (5*j)=true
   · exact hcl j hj q u (by omega) (by dsimp[b']at hq;omega)
       (hb.stepKill (X.hP j hj).1 (wa.cst hj hkill) hsol)
   · exact hcl j hj (q+1) (u+1) (by omega) (by dsimp[b']at hq;omega)
       (hb.stepIm (X.hP j hj).1 hsol)
 have hle':=cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
 refine⟨hrep,hwok,hgood,b',fun j hj=>?_,hcl',?_⟩
 · have:=hb15 j hj;simp only[b'];omega
 · have ea:(bif ka then a.c else 0)=pk P.length (fun j=>bif ka then fl a j else 0):=by
     cases ka
     · simp[pk]
     · exact fl_pk wa
   have le1:∀ j,(bif ka then fl a j else 0) ≤ 1:=fun j=>by cases ka<;>simp[fl_le]
   rw[ea,hz];rw[pk_sub]
   · refine pk_congr fun j hj=>?_
     have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_one ha hs.rep.1 j;have q4:=hb15 j hj;have q5:=hcnt j;have q6:=fl_le a j;simp only[b']at q2 ⊢
     cases ka<;>simp at q5 ⊢<;>omega
   · intro j hj;have:=hle j hj;have:=le1 j;omega
end sound
lemma nots_false {f:ℕ->ℕ->List W->Bool} {m g e n z q:ℕ} {v r:List W} (h:nots f m g e n z q v r=false)
   {a:W} (ha:a ∈ r) (hq:a.s+1≠q):ins (notW m a) v (fun v =>
     (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm a.s a.s v) z else false) then true else
     (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c) else false)))=false:=by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
   change (Bool.rec (motive:=fun _=>Bool) (nots f m g e n z q v r) true (Bool.rec (motive:=fun _=>Bool)
     (st (Nat.xor w.s m) (fun s=>st z (fun z=>ins ⟨s,w.b,w.a,w.c,0⟩ v (fun v =>
       Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false
         (child (f s) g (fun h=>h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
         (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)):Bool)=false at h
   rw[bR,bR]at h;simp only[st_eq,bR]at h;simp only[lMC]at ha
   rcases ha with rfl|ha
   · rw[Bool.eq_false_iff.2 fun h=>hq (Nat.eq_of_beq_eq_true h),Bool.cond_false]at h
     cases hh:ins (notW m a) v (fun v =>
       (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm a.s a.s v) z else false) then true else
       (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c) else false))) with
     | false=>rfl
     | true =>
       have h:(bif ins (notW m a) v (fun v =>
         (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm a.s a.s v) z else false) then true else
         (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c) else false))) then true
         else nots f m g e n z q v r)=false:=h
       rw[hh]at h;simp at h
   · refine ih ?_ ha
     revert h
     cases nots f m g e n z q v r<;>simp
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma nots_sound {f:ℕ->ℕ->List W->Bool} {e n z q t k k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
   (hs:StOk P T l (k+1) (t+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k' ≤ k) (hn:n=v.length)
   (hSe:S'.card ≤ e) (hb:Un m a.s S S') (hl:Live R m T k' t S') (ha:a ∈ v) (hq:a.s+1≠q) {rr:List W} (har':a ∈ rr)
   (hp:nots f m g e n z q v rr=false):∃ z' r,f (a.s^^^m) z' r=false/\StOk P T l k t z' r S'/\∀ w ∈ r,w=notW m a\/w ∈ v:=by
 subst hn;have hmin:=hb.min hl hm.2;have hfr:=hb.fresh hl hm.2;have hosS:∀ w ∈ v,w.s≠(notW m a).s:=fun w hw e=>hfr (by
   change a.s^^^m ∈ _
   have:w.s=a.s^^^m:=e
   rw[← this];exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain⟨r0,hr0,hins⟩:=ins_spec (notW m a) v hosS;have h:=nots_false hp har' hq;rw[hins]at h;have hl0:r0.length=v.length+1:=by rw[hr0.length_eq];simp
 have hnd:(r0.map W.s).Nodup:=by
   refine (hr0.map W.s).nodup_iff.2 ?_
   simp only[List.map_cons,List.nodup_cons,lMM,not_exists,not_and];exact⟨fun w hw=>hosS w hw,hs.rep.1⟩
 have har:a ∈ r0:=hr0.symm.subset (by simp[ha]);have hmem:∀ w ∈ r0,w=notW m a\/w ∈ v:=fun w hw=>by simpa using hr0.subset hw
 by_cases q1:a.s ∈ S'
 · have hst:=un_st X hs hm hk hb hl ha (ka:=true) (by simp[q1]) hr0
   have hc:=hst.rep.card;have hb1:Nat.ble (v.length+1) e=true:=Nat.ble_eq_true_of_le (by omega);rw[hb1]at h;have h:child (f (a.s^^^m)) g (fun h=>h r0) (z - a.c)=false:=by
     revert h;simp only[Bool.cond_true]
     cases child (f (a.s^^^m)) g (fun h=>h r0) (z - a.c)<;>simp
   exact⟨_,_,child_sound X (fun h=>rfl) hst hmin hk h,hst,hmem⟩
 · have hperm:(a :: r0.filter (fun w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (notW m a :: v):=by
     rw[filter1];exact (filter_perm hnd har).trans hr0
   have hst:=un_st X hs hm hk hb hl ha (ka:=false) (by simp[q1]) hperm;simp only[Bool.cond_false,Nat.sub_zero]at hst;have hc:=hst.rep.card;have hlen:=hperm.length_eq;simp only[List.length_cons]at hlen;have hb1:Nat.ble v.length e=true:=Nat.ble_eq_true_of_le (by omega);rw[hb1]at h;have h:child (f (a.s^^^m)) g (rm a.s a.s r0) z=false:=by
     revert h;simp only[Bool.cond_true]
     cases child (f (a.s^^^m)) g (rm a.s a.s r0) z<;>simp
   exact⟨_,_,child_sound X (rm_eq _ _ _) hst hmin hk h,hst,fun w hw=>hmem w (mF hw)⟩
end sound
lemma mv_false (F:ℕ->ℕ->ℕ->List W->Bool) (l m g k t z:ℕ) (v:List W) (y:ℕ) (h:mv F l m g k t z v y=false) :
   node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN=false /\
   ∀ s,t=s+1->nots (fun q z v=>cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
     bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
     else prd s (fun s=>nots (fun q' z v=>cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
       node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
       m g (k - 1 - s - y) v.length z (q+1) v v)))) m g (k - s - y) v.length z 0 v v=false:=by
 change (Bool.rec (motive:=fun _=>Bool) (prd t (fun s=>nots (fun q z v=>cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
     (Bool.rec (motive:=fun _=>Bool) (prd s (fun s=>nots (fun q' z v=>cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
       node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
       m g (k - 1 - s - y) v.length z (q+1) v v)) true
       (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)):Bool)))) m g (k - s - y) v.length z 0 v v)) true
     (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN):Bool)=false at h
 simp only[bR,pos_eq]at h
 cases h1:node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
 | true=>rw[h1]at h;simp at h
 | false =>
   rw[h1,Bool.cond_false]at h
   refine⟨rfl,?_⟩
   rintro s rfl
   exact h
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma node_bi {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
   {go:(L_meta_59437.X->L_meta_59437.X->Bool)->List L_meta_59437.X->Bool}
   (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k' ≤ k) (hd:d=pos' t) (hn:n=v.length)
   (hSe:S'.card ≤ e) (hb:Bi R d' x y S S') (hl:Live R m T k' t S')
   (hgo:∀ h xs,go h xs=false->∀ a c:W,a ∈ v->c ∈ v->a.s=x->c.s=y->xs=v.map (mkx d l (wst d l v)) ->
     h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false\/h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
   (hp:node f d l m g e n z v go=false):∃ z' r,f z' r=false/\StOk P T l k t z' r S'/\∀ w ∈ r,(w.s=op d' x y/\w.r=0)\/w ∈ v:=by
 rw[node_eq]at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=gate_sound X hs hm hk hd hn hSe hb hl ha hc h
   exact⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw[e,opW_s],by rw[e,opW_r]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
   exact⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw[e,opW_s,op_comm],by rw[e,opW_r]⟩) id⟩
lemma mv_sound (hR:RR R) {F:ℕ->ℕ->ℕ->List W->Bool}
   (hF:∀ (k t z:ℕ) (v:List W) (S:Finset ℕ),F k t z v=false->StOk P T l k t z v S->Cod R v->∀ k' ≤ k,¬ Min R m T k' t S)
   {k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S) (hcod:Cod R v) (hlen:2 ≤ v.length)
   (h:mv F l m g k t z v y=false):∀ k' ≤ k,Min R m T k' t S->(y=0\/(y=1/\v.length+t=k/\NK R m T k' t S))->False:=by
 intro k' hk hm hy;obtain⟨hA,hN⟩:=mv_false F l m g k t z v y h;have hcard:=hs.rep.card;have codB:∀ {v r:List W} {o:ℕ},Cod R v->(∀ w ∈ r,(w.s=o/\w.r=0)\/w ∈ v)->Cod R r:=by
   intro v r o hv hr w hw
   rcases hr w hw with ⟨_,h⟩|h
   · exact Or.inl h
   · exact hv w h
 have codU:∀ {v r:List W} {a:W},Cod R v->(∀ w ∈ r,w=notW m a\/w ∈ v)->Cod R r:=by
   intro v r o hv hr w hw
   rcases hr w hw with h|h
   · exact Or.inl (by rw[h];rfl)
   · exact hv w h
 rcases first_move k' t S hm (by omega) with
   ⟨k0,d,a,b,S1,rfl,hb,hl⟩|⟨k0,t0,a,d,c,S1,S2,rfl,rfl,hu,hb,hl⟩ |
   ⟨k0,t0,a,a',d,S1,S2,S3,rfl,rfl,hu,hne,hu',hb,hl⟩
 · obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
   obtain⟨z',r,hf,hst,hmem⟩:=node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs=>by
     subst hxs
     refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
     · intro e
       have:a.s=c.s:=congrArg L_meta_59437.X.s e
       exact hb.1 (by rw[← hax,← hcy,this])
     · by_contra hc'
       push Not at hc'
       obtain⟨_,U,_,_,hal⟩:=hb;have h1:a.r=R a.s:=(hcod a ha).resolve_left hc'.1;have h2:c.r=R c.s:=(hcod c hc).resolve_left hc'.2;have g1:a.r≠0:=hc'.1;have g2:c.r≠0:=hc'.2;rw[← hax,← hcy]at hal;exact hR _ _ _ (by rw[← h1];exact g1) (by rw[← h2];exact g2) hal) hA
   exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
 · obtain⟨k,rfl⟩:∃ j,k=j+2:=⟨k - 2,by omega⟩
   have hl1:=hb.live hl;obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hu.sub.1;have h2:=hN t0 rfl;obtain⟨z1,r1,hf1,hst1,hmem1⟩:=nots_sound X (k:=k+1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2;have hm1:=hu.min hl1 hm.2;have hf1:=cv_ok X hst1 hl1 hf1;obtain⟨y1,hF1,hy1⟩:=tst_sound X hst1 hm1 (by omega);have hf1:=(hF1 _).symm.trans hf1
   beta_reduce at hf1
   rw[Bool.cond_eq_ite]at hf1
   split_ifs at hf1 with hf2
   rw[Bool.not_eq_true]at hf2;obtain⟨z',r,hf,hst,hmem⟩:=node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs=>by
     subst hxs;exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e=>hb.1 (by rw[← hcy,← e];rfl)))) hf2
   exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
 · obtain⟨k,rfl⟩:∃ j,k=j+3:=⟨k - 3,by omega⟩
   have hl1:=hb.live hl;have hl2:=hu'.live hl1;obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hu.sub.1;have h2:=hN (t0+1) rfl;obtain⟨z1,r1,hf1,hst1,hmem1⟩:=nots_sound X (k:=k+2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2;have hm1:=hu.min hl2 hm.2;have hf1:=cv_ok X hst1 hl2 hf1;obtain⟨y1,hF1,hy1⟩:=tst_sound X hst1 hm1 (by omega);have hf1:=(hF1 _).symm.trans hf1
   beta_reduce at hf1
   rw[Bool.cond_eq_ite]at hf1
   split_ifs at hf1 with hf2
   obtain⟨wa',hwa',rfl⟩:=hst1.rep.mem.1 hu'.sub.1;obtain⟨z2,r2,hf3,hst2,hmem2⟩:=nots_sound X (k:=k+1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1;have hm2:=hu'.min hl1 hm1.2;have hf3:=cv_ok X hst2 hl1 hf3;obtain⟨y2,hF3,hy2⟩:=tst_sound X hst2 hm2 (by omega);have hf3:=(hF3 _).symm.trans hf3
   beta_reduce at hf3
   obtain⟨z',r,hf,hst,hmem⟩:=node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs=>by
     subst hxs;exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
   exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR:RR R):∀ (fuel k t z:ℕ) (v:List W) (S:Finset ℕ),look l m g fuel k t z v=false->StOk P T l k t z v S->Cod R v ->
   ∀ k' ≤ k,¬ Min R m T k' t S:=by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;simp[look]at h
 | succ fuel ih =>
   intro k t z v S h hs hcod k' hk hm;change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y=>mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1):Bool)=false at h;rw[bR,pos_eq]at h
   cases h0:Nat.ble v.length 1 with
   | true=>rw[h0]at h;simp at h
   | false =>
     rw[h0,cond_false]at h;have hlen:2 ≤ v.length:=by
       by_contra hc
       rw[Nat.ble_eq_true_of_le (by omega)]at h0;simp at h0
     obtain⟨y,hFy,hyk⟩:=tst_sound X hs hm hk;have hy:=(hFy _).symm.trans h
     beta_reduce at hy
     exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma one_sound (hR:RR R) (hR2:∀ d a b,(R a=0\/R b=0)->Al R d a b) {K:ℕ} {f:ℕ->ℕ->ℕ->List W->Bool}
   (hF:∀ (k t z:ℕ) (v:List W) (S:Finset ℕ),f k t z v=false->StOk P T l k t z v S->(∀ w ∈ v,w.r=R w.s) ->
     ∀ k' ≤ k,Live Z0 m T k' t S->(∀ q < k',¬ Sol Z0 m T q (C m ({x|R x≠0} ∪ (S:Set ℕ))))->False)
   {k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S) (hcod:∀ w ∈ v,w.r=R w.s) (hlen:2 ≤ v.length)
   {k':ℕ} (hk:k' ≤ k) (hl:Live Z0 m T k' t S) (hmW:∀ q < k',¬ Sol Z0 m T q (C m ({x|R x≠0} ∪ (S:Set ℕ))))
   (hy:y=0\/(y=1/\v.length+t=k/\NK Z0 m T k' t S))
   (h2:mv (look l m g K) l m g k t z v y=false)
   (h1:∀ a ∈ v,∀ c ∈ v,a.s≠c.s->a.r≠0->c.r≠0->∃ go:(L_meta_59437.X->L_meta_59437.X->Bool)->List L_meta_59437.X->Bool,
     node (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go=false /\
     ∀ h,go h (v.map (mkx (pos' t) l (wst (pos' t) l v)))=false ->
       h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c)=false \/
       h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a)=false):False:=by
 have hmin:Min Z0 m T k' t S:=⟨hl,fun q hq hs=>hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩;have hcard:=hs.rep.card
 rcases front hR2 hl hmW with hlR|⟨k0,d,a,b,S1,rfl,ha,hb',hb,hl1⟩
 · exact mv_sound X hR (look_sound X hR K) hs (fun w hw=>Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR,hmin.2⟩ (hy.imp id fun⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 · obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
   obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨wb,hwb,rfl⟩:=hs.rep.mem.1 hb.sub.2.1;obtain⟨go,hg1,hg2⟩:=h1 wa hwa wb hwb hb.1 (by rw[hcod wa hwa];exact ha) (by rw[hcod wb hwb];exact hb');obtain⟨z',r,hf,hst,hmem⟩:=node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs=>by
     subst hxs;rw[hs.rep.inj ha hwa hax,hs.rep.inj hc hwb hcy];exact hg2 h hp) hg1
   have hfr:R (op d wa.s wb.s)=0:=by
     by_contra hne
     refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx=>?_)
     have hx':=hb.sub.2.2 hx;simp only[Finset.mem_insert]at hx'
     rcases hx' with rfl|hx'
     · exact Or.inl (Or.inl hne)
     · exact Or.inl (Or.inr hx')
   refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
   · intro w hw
     rcases hmem w hw with ⟨e1,e2⟩|h
     · rw[e1,e2,hfr]
     · exact hcod w h
   · intro q hq hs'
     refine hmW (q+1) (by omega) (.bi (d:=d) (a:=wa.s) (b:=wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
     rintro x ((hx|hx)|hx)
     · exact Or.inr (Or.inl (Or.inl hx))
     · have hx':=hb.sub.2.2 hx
       simp only[Finset.mem_insert]at hx'
       rcases hx' with rfl|hx'
       · exact Or.inl rfl
       · exact Or.inr (Or.inl (Or.inr hx'))
     · exact Or.inr (Or.inr hx)
theorem look1_sound (hR:RR R) (hR2:∀ d a b,(R a=0\/R b=0)->Al R d a b) {K:ℕ}:∀ (fuel k t z:ℕ) (v:List W) (S:Finset ℕ),
   look1 l m g K fuel k t z v=false->StOk P T l k t z v S->(∀ w ∈ v,w.r=R w.s) ->
     ∀ k' ≤ k,Live Z0 m T k' t S->(∀ q < k',¬ Sol Z0 m T q (C m ({x|R x≠0} ∪ (S:Set ℕ))))->False:=by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;simp[look1]at h
 | succ fuel ih =>
   intro k t z v S h hs hcod k' hk hl hmW;change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y=>Bool.rec (motive:=fun _=>Bool) (mv (look l m g K) l m g k t z v y) true
       (node (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1):Bool)=false at h
   rw[bR,pos_eq]at h
   cases h0:Nat.ble v.length 1 with
   | true=>rw[h0]at h;simp at h
   | false =>
     rw[h0,cond_false]at h;have hlen:2 ≤ v.length:=by
       by_contra hc
       rw[Nat.ble_eq_true_of_le (by omega)]at h0;simp at h0
     have hmin:Min Z0 m T k' t S:=⟨hl,fun q hq hs=>hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩;obtain⟨y,hFy,hyk⟩:=tst_sound X hs hmin hk;have hy:=(hFy _).symm.trans h
     beta_reduce at hy
     obtain⟨hy1,hy2⟩:=or_false' X hy
     refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr=>⟨pairsS,hy1,fun h hp=>?_⟩
     exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e=>hne (congrArg L_meta_59437.X.s e))
end sound
noncomputable section
end
noncomputable section
def topC (l m g K H ph k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
   Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
     (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs=>pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def startv (l m g B K t p H ph:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false
   (child (fun z r=>topC l m g K H ph K t z r) g (fun h=>h v) (Nat.sub B (sumc v)))
   (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma topC_sound (hR:RR R) (hR2:∀ d a b,(R a=0\/R b=0)->Al R d a b) {K k t z:ℕ} {v:List W} {S:Finset ℕ} {M:List (ℕ × ℕ)}
   (hM:mFull M=true) (h:∀ p ∈ M,topC l m g K p.1 p.2 k t z v=false) (hs:StOk P T l k t z v S) (hcod:∀ w ∈ v,w.r=R w.s)
   {k':ℕ} (hk:k' ≤ k) (hl:Live Z0 m T k' t S) (hmW:∀ q < k',¬ Sol Z0 m T q (C m ({x|R x≠0} ∪ (S:Set ℕ)))):False:=by
 simp only[mFull,bAT,lAE,lMR,lAN]at hM;obtain⟨hM1,p0,hp0,hp1⟩:=hM;have un:∀ p ∈ M,2 ≤ v.length/\tst (pos' t) l (k+1 - t) v (fun y =>
     Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
     (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs=>pairsC p.1 h (fs xs))))=false:=by
   intro p hp;have h:=h p hp;change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y =>
     Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
     (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs=>pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1):Bool)=false at h
   rw[bR,pos_eq]at h
   cases h0:Nat.ble v.length 1 with
   | true=>rw[h0]at h;simp at h
   | false =>
     rw[h0,cond_false]at h
     refine⟨?_,h⟩
     by_contra hc
     rw[Nat.ble_eq_true_of_le (by omega)]at h0;simp at h0
 have hmin:Min Z0 m T k' t S:=⟨hl,fun q hq hs=>hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩;obtain⟨y,hFy,hyk⟩:=tst_sound X hs hmin hk;have un2:=fun p hp=>(hFy _).symm.trans (un p hp).2
 refine one_sound X hR hR2 (K:=K) (f:=look1 l m g K K) (look1_sound X hR hR2 (K:=K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk ?_ ?_
 · have:=(or_false' X (un2 p0 hp0)).2
   rw[bR,hp1,cond_true]at this;exact this
 · intro a ha c hc hne har hcr
   obtain⟨p,hpM,hpb⟩:=hM1 ((a.s+c.s) % MM) (Nat.mod_lt _ (by decide));rw[← hb_mod]at hpb
   refine⟨_,(or_false' X (un2 p hpM)).1,fun h hp=>?_⟩
   have hpw:=pairsC_false hp
   have:Std.Symm (fun a b:L_meta_59437.X=>hb p.1 (a.s+b.s)=true->(h a b=false\/h b a=false)) :=
     ⟨fun a b h e=>(h (by rw[Nat.add_comm];exact e)).symm⟩
   exact (hpw.imp (S:=fun a b=>hb p.1 (a.s+b.s)=true->(h a b=false\/h b a=false)) fun h e=>Or.inl (h e)).forall
     (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e=>hne (congrArg L_meta_59437.X.s e)) hpb
end sound
noncomputable def chk (E Q:List (ℕ × ℕ)) (Z K t H ph:ℕ):Bool :=
 (fun l=>(fun m=>(fun P=>(fun g=>(fun B=>(fun p =>
   frc (avl P m (rawL E)) (fun v=>st l fun l=>st m fun m=>st g fun g=>st B fun B=>st p fun p =>
     anySub (pos t) l v 0 (fun r=>startv l m g B K t p H ph r)))
   (pwr E Z)) (pL (Q.map fun e=>16+(K - t - e.2)))) (pL (Q.map fun _=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma rejectMinimum {Q:List (ℕ × ℕ)} {Z L k t:ℕ} {S:Finset ℕ}
   (hp:pOk Z Q=true) (hL:L ≤ 16) (hk:k < L)
   (hI:∀ e ∈ Q,∀ q u,u ≤ t->q < e.2+u->¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW:(S:Set ℕ) ⊆ WZ [] Z)
   (hl:Live Z0 (mz Z) (tz Z) k t S)
   (lower:∀ j < k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
   (M:List (ℕ × ℕ)) (hMf:mFull M=true)
   (hchk:∀ p ∈ M,chk [] Q Z (L-1) t p.1 p.2=false):False:=by
 classical
 simp only[pOk,bAT,Bool.not_eq_true',lAE]at hp;obtain⟨⟨hp0,hp1⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=fun h e=>by rw[e,Nat.beq_refl]at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,Nat.and_assoc,Nat.and_self]
 have hE6:∀ e ∈ ([]:List (ℕ × ℕ)),e ∈ six:=by simp
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,fun j hj hs=>lower j hj (hs.mono le_rfl (C_mono hSW))⟩;have hbd:∀ x ∈ S,x&&&mz Z=x:=by
   intro x hx;obtain⟨w,_,rfl⟩:=hSW hx;rw[Nat.and_assoc,Nat.and_self]
 obtain⟨h0,h1⟩:=hm.proper hT (nb hp0) (nb hp1) hbd;have hproj:∀ e ∈ Q,mz e.1&&&mz Z=mz e.1/\tz e.1≠0/\tz e.1≠mz e.1:=by
   intro e he;obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
 have hno:∀ e ∈ Q,∀ q u,u ≤ t->q < e.2+u ->
     ¬ Steps (mz e.1) (tz Z&&&mz e.1) q u (C (mz e.1) (Im (mz e.1) S)):=by
   intro e he q u hu hq hs;have h3:=(hproj e he).1;rw[tz_sub h3]at hs;exact hI e he q u hu hq (hs.widen (C_mono (Im_WZ h3 hSW)))
 have htk:=hm.size.2;have hpw:pwr [] Z=0\/pwr [] Z ∈ S:=Or.inl rfl;obtain⟨a1,a2,a3⟩:=avl_spec (PZ Q) (mz Z) (rawL []);set v:=(avl (PZ Q) (mz Z) (rawL [])).filter (fun w=>decide (w.s ∈ S)) with hv;have hsub:v.Sublist (avl (PZ Q) (mz Z) (rawL [])):=List.filter_sublist;have hnd:(v.map W.s).Nodup:=by
   rw[List.Nodup,List.pairwise_map];exact (a1.sublist hsub).imp fun h=>Nat.ne_of_gt h
 have hrep:Rep v S:=by
   refine⟨hnd,Finset.ext fun x=>?_⟩
   rw[lMT,lMM]
   constructor
   · rintro⟨w,hw,rfl⟩
     rw[hv,lMF]at hw;simpa using hw.2
   · intro hx
     obtain⟨w,hw,rfl⟩:=hSW hx;obtain⟨w',hw',e⟩:=a3 w hw (fun e=>h0 (e ▸ hx)) (fun e=>h1 (e ▸ hx));exact⟨w',by rw[hv,lMF];exact⟨hw',by simpa[e] using hx⟩,e⟩
 have hwok:∀ w ∈ v,WOk (PZ Q) w:=by
   intro w hw;obtain⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact mkW_ok _ _
 have hcod:∀ w ∈ v,w.r=RZ [] Z w.s:=by
   intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (hsub.subset hw)
   have:x&&&mz Z ∈ WZ [] Z:=⟨x,hx,rfl⟩
   change 3=RZ [] Z (x&&&mz Z);rw[RZ,if_pos this]
 have hgood:∀ w ∈ v,Good (lz Z) w.s:=by
   intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact wire_good (rawL_sub hE6 hx) Z
 have hPlen:(PZ Q).length=Q.length:=by simp[PZ]
 have hPget:∀ j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1/\Q.getD j (0,L - 1) ∈ Q:=by
   intro j hj;rw[hPlen]at hj;simp[PZ,lGD,List.getElem?_map,lGE hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z):=by
   refine⟨fun i hi=>lz_lg Z i hi,fun j hj=>?_,?_⟩
   · obtain⟨e1,e2⟩:=hPget j hj
     have h3:=hproj _ e2;rw[e1,tz_sub h3.1];exact h3
   · rw[pL_pk,lLM,hPlen]
     refine pk_congr fun j hj=>?_
     rw[lGD,List.getElem?_map,lGE hj];rfl
 have hcl:Cl (PZ Q) (tz Z) (L - 1) t (fun j=>L - 1 - t - (Q.getD j (0,L - 1 - t)).2) S:=by
   intro j hj q u hu hq;obtain⟨e1,e2⟩:=hPget j hj;have memj:j < Q.length:=by simpa[PZ] using hj
   have eqj:Q.getD j (0,L-1-t)=Q.getD j (0,L-1):=by
     simp[lGD,lGE memj]
   change q+(L-1-t-(Q.getD j (0,L-1-t)).2)+t < L-1+u at hq;rw[eqj]at hq;rw[e1];exact hno _ e2 q u hu (by omega)
 have hle:=cnt_le X hrep hwok hcl hm (by omega);have hst:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v) v S:=by
   refine⟨hrep,hwok,hgood,_,fun j _=>by omega,hcl,?_⟩
   rw[sumc_eq hwok,pk16,pk_sub];intro j hj;have:=hle j hj;omega
 have hcov:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true\/(cov (pos t) (lz Z) v).testBit i=true:=by
   intro i hli
   right
   rw[cov_bit];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=lz_lg Z i hli;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=hrep.mem.1 hw;exact⟨w',hw',by rw[sp_bit,hli,pos_eq,hs];rfl⟩
 have hsz:=hm.size.1;have hcard:=hrep.card;have hble:Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=Nat.ble_eq_true_of_le (by
   change v.length ≤ L - 1+1 - t;omega)
 have hhas:hasP (pwr [] Z) v=true:=hasP_ok (hpw.imp id fun h=>hrep.mem.1 h);have all:∀ p ∈ M,topC (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v) v=false:=by
   intro p hpM;have h2:=hchk p hpM;simp only[chk,frc_eq,st_eq]at h2;have h3:=anySub_false (by simp) h2 v hsub hcov;simp only[startv,bR,hhas,hble,Bool.cond_true]at h3;exact child_sound X (f:=fun z r=>topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h=>rfl) hst hm (by omega) h3
 refine topC_sound X (RZ_R [] Z) (RZ_R2 [] Z) hMf all hst hcod (by omega) hl ?_
 intro q hq hs;rw[RZ_set]at hs
 refine lower q hq (hs.mono le_rfl ?_)
 rintro x ((hx|hx)|hx)
 · exact Or.inl hx
 · exact Or.inl (hSW hx)
 · exact Or.inr hx
end BinarySearch
lemma Steps.signCount {m T q u S} (h:Steps m T q u S):u ≤ q:=by
 induction h<;>omega
def gradedRow (t:ℕ) (e:ℕ × ℕ):ℕ × ℕ:=(e.1,e.2+1-t)
def HasGrade (t:ℕ) (g:ℕ × ℕ):Prop :=
 ∀ q u,u ≤ t->q < g.2+u->¬ Steps (mz g.1) (tz g.1) q u (C (mz g.1) (WZ [] g.1))
lemma gradeFromFloor {z h t:ℕ} (floor:Imp [] z h) (h0:tz z≠0) (h1:tz z≠mz z)
   (no:∀ S:Finset ℕ,(S:Set ℕ) ⊆ WZ [] z->Live Z0 (mz z) (tz z) h t S->False) :
   HasGrade t (gradedRow t (z,h)):=by
 intro q u hu hq steps;change q < h+1-t+u at hq;change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at steps;have huq:=steps.signCount
 by_cases cap:t ≤ h+1
 · obtain⟨k,v,S,hk,hv,count,hS,hl⟩:=steps.liveCount
   have hlow:h ≤ k:=by
     by_contra short
     exact floor k (by omega) (hl.sol.mono le_rfl hS)
   have ek:k=h:=by omega
   have ev:v=t:=by omega
   subst k v;have hm:Min Z0 (mz z) (tz z) h t S:=by
     refine⟨hl,fun j hj hs=>floor j hj (hs.mono le_rfl ?_)⟩
     rintro x (hx|hx)
     · exact hS hx
     · exact Or.inr hx
   have hbd:∀ x ∈ S,x&&&mz z=x:=by
     intro x hx
     rcases hS hx with ⟨w,_,rfl⟩|c
     · rw[Nat.and_assoc,Nat.and_self]
     · simp at c;rcases c with rfl|rfl<;>simp
   obtain⟨ha,hb⟩:=hm.proper (by simp only[tz,nl,Nat.and_assoc,Nat.and_self]) h0 h1 hbd;apply no S _ hl;intro x hx
   rcases hS hx with h|c
   · exact h
   · simp at c;rcases c with rfl|rfl
     · exact absurd hx ha
     · exact absurd hx hb
 · omega
noncomputable def gradeTest (t:ℕ) (before:List (ℕ × ℕ)) (e:ℕ × ℕ):Bool :=
 let Q:=pr (before.map (gradedRow t)) e.1
 pOk e.1 Q&&(e.2+1 ≤ 16) &&
   (e.2 < t||!BinarySearch.chk [] Q e.1 e.2 t FF 1)
lemma checkedGrade {t:ℕ} {before:List (ℕ × ℕ)} {e:ℕ × ℕ}
   (floor:Imp [] e.1 e.2)
   (prior:∀ x ∈ before,HasGrade t (gradedRow t x))
   (tested:gradeTest t before e=true):HasGrade t (gradedRow t e):=by
 rcases e with ⟨z,h⟩
 let Q:=pr (before.map (gradedRow t)) z
 change pOk z Q&&decide (h+1 ≤ 16)&&(decide (h < t)||!BinarySearch.chk [] Q z h t FF 1)=true at tested;simp only[bAT,decide_eq_true_eq,bOT,Bool.not_eq_true']at tested;obtain⟨⟨hp,hlim⟩,branch⟩:=tested;have pn:=hp;simp only[pOk,bAT,Bool.not_eq_true',lAE]at pn;obtain⟨⟨p0,p1⟩,_⟩:=pn;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=fun h e=>by rw[e,Nat.beq_refl]at h;simp at h
 apply gradeFromFloor floor (nb p0) (nb p1);intro S sw hl;have hm:Min Z0 (mz z) (tz z) h t S :=
   ⟨hl,fun j hj hs=>floor j hj (hs.mono le_rfl (C_mono sw))⟩
 rcases branch with lt|chk
 · have:=hm.size.2;omega
 · refine BinarySearch.rejectMinimum (Q:=Q) (L:=h+1) hp hlim (by omega) ?_ sw hl floor [(FF,1)] ffull ?_
   · intro x hx
     obtain⟨y,hy,rfl⟩:=lMM.1 (mF hx);exact prior y hy
   · intro p hp
     simp only[List.mem_singleton]at hp;subst p;simpa using chk
lemma gradeWeak {z h t:ℕ} (floor:Imp [] z h):HasGrade t (z,h-t):=by
 intro q u hu hq st;change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at st;change q < h-t+u at hq;have huq:=st.signCount;obtain⟨k,v,S,hk,_,_,hS,hl⟩:=st.liveCount;exact floor k (by omega) (hl.sol.mono le_rfl hS)
open PEqualNP.CircuitLowerBounds
open scoped Classical in
noncomputable def countNot:List Gate->ℕ
 | []=>0
 | g :: gs=>(if g.op=GateOp.not then 1 else 0)+countNot gs
lemma countNotZero (gs:List Gate) (h:∀ i:Fin gs.length,(gs.get i).op≠GateOp.not):countNot gs=0:=by
 induction gs with
 | nil=>rfl
 | cons g gs ih =>
   have hn:g.op≠GateOp.not:=h ⟨0,by simp⟩;have tail:∀ i:Fin gs.length,(gs.get i).op≠GateOp.not:=fun i=>h i.succ;simp[countNot,hn,ih tail]
lemma countNotAtMostOne (gs:List Gate)
   (h:∀ i j:Fin gs.length,(gs.get i).op=GateOp.not->(gs.get j).op=GateOp.not->i=j) :
   countNot gs ≤ 1:=by
 induction gs with
 | nil=>decide
 | cons g gs ih =>
   by_cases hg:g.op=GateOp.not
   · have tail:∀ i:Fin gs.length,(gs.get i).op≠GateOp.not:=by
       intro i hi;have he:=h ⟨0,by simp⟩ i.succ hg hi;have hv:=congrArg Fin.val he;simp at hv
     simp[countNot,hg,countNotZero gs tail]
   · have tail:∀ i j:Fin gs.length,(gs.get i).op=GateOp.not->(gs.get j).op=GateOp.not->i=j:=by
       intro i j hi hj;exact Fin.succ_inj.mp (h i.succ j.succ hi hj)
     simpa[countNot,hg] using ih tail
lemma exSteps (m T:ℕ) (gs:List Gate):∀ (w:List ℕ) (S:Set ℕ),
   (∀ x ∈ w,x ∈ S)->0 ∈ S->m ∈ S ->
   (∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2) ->
   (∃ i,(ex m gs w).getD i 0=T) ->
   ∃ k u,k ≤ gs.length/\u ≤ countNot gs/\Steps m T k u S:=by
 induction gs with
 | nil =>
   rintro w S hw h0 _ _ ⟨i,rfl⟩
   exact⟨0,0,le_rfl,le_rfl,.done (getD_mem hw h0 i)⟩
 | cons g gs ih =>
   intro w S hw h0 hm hg hT;have hgs:=fun x hx=>hg x (List.mem_cons_of_mem _ hx);have rd:=fun i=>getD_mem hw h0 i;have stay:gv m w g ∈ S->∃ k u,k ≤ (g::gs).length/\u ≤ countNot (g::gs)/\Steps m T k u S:=by
     intro h;obtain⟨k,u,hk,hu,st⟩:=ih (w ++ [gv m w g]) S (fun x hx=>by
       simp only[List.mem_append,List.mem_singleton]at hx;exact hx.elim (hw x) (fun e=>e ▸ h)) h0 hm hgs hT
     exact⟨k,u,by simp;omega,by simp only[countNot];omega,st⟩
   obtain⟨k,u,hk,hu,go⟩:=ih (w ++ [gv m w g]) (insert (gv m w g) S) (fun x hx=>by
     simp only[List.mem_append,List.mem_singleton]at hx
     rcases hx with hx|rfl
     · exact Or.inr (hw x hx)
     · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
   obtain⟨hop,_⟩:=hg g List.mem_cons_self;obtain⟨o,l⟩:=g;simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hop
   rcases hop with rfl|rfl|rfl
   · match l with
     | []=>exact stay hm
     | [i]=>exact stay (rd i)
     | i :: j :: _=>exact⟨k+1,u,by simpa using hk,by simpa[countNot] using hu,.bi (d:=false) (rd i) (rd j) go⟩
   · match l with
     | []=>exact stay h0
     | [i]=>exact stay (rd i)
     | i :: j :: _=>exact⟨k+1,u,by simpa using hk,by simpa[countNot] using hu,.bi (d:=true) (rd i) (rd j) go⟩
   · match l with
     | []=>exact stay hm
     | i :: _=>exact⟨k+1,u+1,by simpa using hk,by simp[countNot];omega,.un (rd i) go⟩
theorem stepsBridge (D:PEqualNP.CircuitLowerBounds.Circuit) (hD:PEqualNP.MetaComplexity.FanInTwo D)
   (hf:∀ y:Fin 8->Bool,D.eval (List.ofFn y)=f y) :
   ∃ k u,k ≤ D.size/\u ≤ countNot D.gates/\Steps (mz 0) (tz 0) k u (C (mz 0) (WZ [] 0)):=by
 obtain⟨gates,out⟩:=D
 let row:ℕ->Fin 8->Bool:=fun k v=>(rawP.getD v.val 0).testBit k
 let init:List ℕ:=rawP.map (·&&&mz 0)
 have hinit_sub:∀ x ∈ init,x&&&mz 0=x:=by
   intro x hx;simp only[init,lMM]at hx;obtain⟨w,_,rfl⟩:=hx;rw[Nat.and_assoc,Nat.and_self]
 have hinit_mem:∀ x ∈ init,x ∈ C (mz 0) (WZ [] 0):=by
   intro x hx;simp only[init,lMM]at hx;obtain⟨w,hw,rfl⟩:=hx;exact Or.inl ⟨w,by simp[rawL,hw],rfl⟩
 have hinit_bits:∀ k,(mz 0).testBit k=true->init.map (fun x=>x.testBit k)=List.ofFn (row k):=by
   intro k hk;simp only[init,List.map_map,Function.comp_def,tBA,hk,Bool.and_true];rw[row_list]
 have hout:(ex (mz 0) gates init).getD out 0=tz 0:=by
   rw[← EF_ok];have hsub:∀ x ∈ ex (mz 0) gates init,x&&&mz 0=x:=ex_sub (mz 0) hinit_sub;have hsub':=getD_mem (S:={x|x&&&mz 0=x}) hsub (by simp) out;apply Nat.eq_of_testBit_eq;intro k;have e1:=congrArg (fun x=>x.testBit k) hsub';simp only[tBA]at e1;rw[← e1,tBA]
   cases hk:(mz 0).testBit k with
   | false=>simp
   | true =>
     simp only[Bool.and_true];rw[← getD_map,ex_bit (mz 0) hk gates init hD,hinit_bits k hk];have h:=hf (row k);change (gates.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)])
       (List.ofFn (row k))).getD out false=f (row k) at h
     rw[h];exact (f_bit k).symm
 exact exSteps (mz 0) (tz 0) gates init (C (mz 0) (WZ [] 0))
   hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
   hD ⟨out,hout⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma compareShort {q u budget:ℕ} (hbudget:budget < 16) (hq:q ≤ budget) (hu:u ≤ 1)
   (st:Steps (mz 0) (tz 0) q u (C (mz 0) (WZ [] 0))) (floor:Imp [] 0 15)
   (no:∀ S:Finset ℕ,(S:Set ℕ) ⊆ WZ [] 0->Live Z0 (mz 0) (tz 0) 15 1 S->False):monoResult budget:=by
 obtain⟨k,t,S,hk,ht,_,hS,hl⟩:=st.liveCount;have hlow:15 ≤ k:=by
   by_contra bad
   exact floor k (by omega) (hl.sol.mono le_rfl hS)
 have he:k=15:=by omega
 subst k;have hm:Min Z0 (mz 0) (tz 0) 15 t S:=by
   refine⟨hl,fun j hj hs=>floor j hj (hs.mono le_rfl ?_)⟩
   rintro x (hx|hx)
   · exact hS hx
   · exact Or.inr hx
 have hT:tz 0&&&mz 0=tz 0:=by simp only[tz,nl,Nat.and_assoc,Nat.and_self]
 have hbd:∀ x ∈ S,x&&&mz 0=x:=by
   intro x hx
   rcases hS hx with ⟨w,_,rfl⟩|c
   · rw[Nat.and_assoc,Nat.and_self]
   · simp at c;rcases c with rfl|rfl<;>simp
 obtain⟨h0,h1⟩:=hm.proper hT (by decide +kernel) (by decide +kernel) hbd;have sw:(S:Set ℕ) ⊆ WZ [] 0:=by
   intro x hx
   rcases hS hx with h|c
   · exact h
   · simp at c;rcases c with rfl|rfl
     · exact absurd hx h0
     · exact absurd hx h1
 by_cases hz:t=0
 · subst t
   obtain⟨gs,out,hg,hlen,valid⟩:=initialMono sw hl;exact⟨gs,out,hg,by omega,valid⟩
 · have he:t=1:=by omega
   exact False.elim (no S sw (he ▸ hl))
def sigV:List ℕ:=[0,1,2,5,4,3,6,7]
def sigZ (Z:ℕ):ℕ :=
 (List.range 8).foldr (fun i acc=>bif Z.testBit i then acc|||(1<<<sigV.getD i i) else acc) 0
def permPack:ℕ:=0x38ae1f88e2786e1784e0782e0f80dff7ddfb7cdef7add774ddf76de778dcf72db76cdbf6edc770daf6ada768d9b67d9764d8f5ed7760d7f62d875cd675ad6f58d5f56d5752d4f54d4750d3749d3f4cd2f4ad3b48d1f46d0740d0f42d1744cff3ecef3ccf73ace735cd336ce337ccf32cc730cbf2aca72ccaf2ecb728c9b27c9724c8eedbaeecbbaeaba6e7b9ae8b96e4b8edfb7addb8adab66dcb6ee1b830caeab9aeebcae2b7ad6b4adab3acaadac6b0aaaa9aa2a7ab2ababeaebd6a5a92a3a8aa1bbf1fc8b20c871ec771ac731bc6718c5f13c3b0dc5b15c5310c3f12c46d8b52d6b56d7b4ed2b3ed0b46ceb36c8b2ec3b0accb1ec6b16c4b2ac9b06c0afebeaf708c270bc2b07c1b03c1704c0b01bfefebdef6c02f9be2fdbf2fbbeaa6bd2f3bcaf1bc2a0a769ea7e9ca6e9aa6299a5e96a5694a368ca2e90a3e8ea4e92a468aa2688a1686a1e84a0e829fe80a067e9f67c9ee7a9e6769de789d6749ce719ca709be6c9b66e9ae689a66a99e669926598e629865c96e5e9766097e5a9525895e569565994e529465093e4e9364c92e379262388a468821f87a1d8721985e1686e1886a158523892a368d6348ce328c6308be2e8b62a89e2c8a6288ae268962492247886459124390a418f63b9023c8fe3e8ea3984e128461083e0e8360c82e0a8260881e0681604805ff80e00809fe7f5fc7edfa7e5f87ddf67cdf17d5f27d1f07bdee7b5d7759ea731e8729e6721c7719c5711c16fdbe70dc0709bd6f1d87b1eb755d474dd2745d073dce735e972de7725e5791e3789e1775db781dc77dde769d96edba6e5b86ddb66d5b46cdb26c5b06bdac6a9ae6adad6a5a869da6695a468da2685a067d9e66d996759a6719865d9665593651925495163d4f5398c5318a6218961d866158460d7f5f57c6097e605805ed7a5e5245dd224857447d1e5c51c5bd1a4651845d1444911459134551043d0e5850c42d0a42506411034210541d024050054d91641506398d5358b52d4a5254851d465154450d42505404f53a4fd3c4ed3e4e5384dd364d5344cd324c5304bd2c4a52e4ad2a4b52849d264957848d765d5205cd724757046d6e5b56c5ad675956a599695a16458d624356057d5e5755955d5c5615b56956555543fcfe3f4fc3ecfa3e4f837cde374dc36cda364d83bcee3b4ec3acea3a4e833cce334cc32cca324c83dcf63d4f43ccf23c4f035cd6354d434cd2344d039ce6394e438ce2384e031cc6314c430cc2304c02fcbe2f4bc2ecba2e4b827c9e2749c26c9a264982bcae2b4ac2acaa2a4a823c8e2348c22c8a224882dcb62d4b42ccb22c4b025c962549424c922449029ca6294a428ca2284a021c862148420c82204801fc7e1f47c1ec7a1e47817c5e1745c16c5a164581bc6e1b46c1ac6a1a46813c4e1344c12c4a124481dc761d4741cc721c47015c561545414c521445019c661946418c621846011c461144410c42104400fc3e0f43c0ec3a0e43807c1e0741c06c1a064180bc2e0b42c0ac2a0a42803c0e0340c02c0a024080dc360d4340cc320c43005c160541404c120441009c260942408c220842001c060140400c0200400
def permAt (i:ℕ):ℕ:=Nat.land (Nat.shiftRight permPack (Nat.mul 10 i)) 1023
def permBit (i:ℕ):ℕ :=
 if i < NN then permAt i
 else if i < 2*NN then NN+permAt (i - NN)
 else i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma permAt_inv:(List.range NN).all (fun i =>
   let j:=permAt i
   Nat.blt j NN&&Nat.beq (permAt j) i)=true:=by decide +kernel
lemma permAt_lt {i:ℕ} (hi:i < NN):permAt i < NN:=by
 have h:=lAE.1 permAt_inv i (lMR.2 hi);simp only[bAT,nLT,nBE]at h;exact h.1
lemma permAt_invol {i:ℕ} (hi:i < NN):permAt (permAt i)=i:=by
 have h:=lAE.1 permAt_inv i (lMR.2 hi);simp only[bAT,nLT,nBE]at h;exact h.2
lemma permBit_lt_NN {i:ℕ} (hi:i < NN):permBit i < NN:=by
 simp only[permBit,hi,↓reduceIte];exact permAt_lt hi
lemma permBit_shift {i:ℕ} (hi:i < NN):permBit (NN+i)=NN+permBit i:=by
 have h1:¬ (NN+i < NN):=by omega
 have h2:NN+i < 2*NN:=by omega
 simp only[permBit,hi,h1,h2,↓reduceIte,Nat.add_sub_cancel_left]
lemma permBit_invol (i:ℕ):permBit (permBit i)=i:=by
 by_cases h1:i < NN
 · have hlt:=permAt_lt h1
   simp only[permBit,h1,hlt,↓reduceIte];exact permAt_invol h1
 · by_cases h2:i < 2*NN
   · have hsub:i - NN < NN:=by omega
     have hlt:=permAt_lt hsub;have ha1:¬ (NN+permAt (i - NN) < NN):=by omega
     have ha2:NN+permAt (i - NN) < 2*NN:=by omega
     simp only[permBit,h1,h2,ha1,ha2,↓reduceIte,Nat.add_sub_cancel_left];rw[permAt_invol hsub];omega
   · simp only[permBit,h1,h2,↓reduceIte]
lemma permBit_ge {i:ℕ} (hi:2*NN ≤ i):permBit i=i:=by
 have h1:¬ i < NN:=by omega
 have h2:¬ i < 2*NN:=by omega
 simp only[permBit,h1,h2,↓reduceIte]
lemma permBit_lt2 {i:ℕ} (hi:i < 2*NN):permBit i < 2*NN:=by
 by_cases h1:i < NN
 · have:=permBit_lt_NN h1;omega
 · have hsub:i - NN < NN:=by omega
   have hlt:=permAt_lt hsub;simp only[permBit,h1,hi,↓reduceIte];omega
lemma sum_pow_lt (n:ℕ) (f:ℕ->Bool):(∑ i ∈ Finset.range n,if f i then 2 ^ i else 0) < 2 ^ n:=by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw[Finset.sum_range_succ,pow_succ]
   split_ifs<;>omega
lemma sum_pow_bit (n:ℕ) (f:ℕ->Bool) (k:ℕ) :
   (∑ i ∈ Finset.range n,if f i then 2 ^ i else 0).testBit k=(decide (k < n)&&f k):=by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw[Finset.sum_range_succ];set s:=∑ i ∈ Finset.range n,if f i then 2 ^ i else 0;have hs:s < 2 ^ n:=sum_pow_lt n f
   cases hfn:f n with
   | false =>
     simp only[Bool.false_eq_true,↓reduceIte,Nat.add_zero];rw[ih]
     by_cases hk:k < n
     · simp[hk,show k < n+1 by omega]
     · by_cases heq:k=n
       · subst heq;simp[hfn]
       · simp[hk,show ¬ (k < n+1) by omega]
   | true =>
     simp only[↓reduceIte];have hadd:s+2 ^ n=2 ^ n*1+s:=by omega
     rw[hadd,Nat.testBit_two_pow_mul_add _ hs]
     split_ifs with hk
     · rw[ih];simp[hk,show k < n+1 by omega]
     · by_cases heq:k=n
       · subst heq;simp[hfn]
       · have hne:k - n≠0:=by omega
         have h0:(1:ℕ).testBit (k - n)=false:=by
           cases hkn:k - n with
           | zero=>exact absurd hkn hne
           | succ m=>simp[Nat.testBit_succ]
         rw[h0];simp[show ¬ (k < n+1) by omega]
noncomputable def mapS (a:ℕ):ℕ :=
 (a>>>(2*NN)<<<(2*NN))|||∑ i ∈ Finset.range (2*NN),if a.testBit (permBit i) then 2 ^ i else 0
lemma mapS_bit (a i:ℕ):(mapS a).testBit i=a.testBit (permBit i):=by
 unfold mapS;rw[tBO,sum_pow_bit,Nat.testBit_shiftLeft]
 by_cases hi:i < 2*NN
 · have hge:¬ (2*NN ≤ i):=by omega
   simp[hi,hge]
 · have hge:2*NN ≤ i:=by omega
   rw[permBit_ge hge];simp[hi,hge,Nat.testBit_shiftRight,show 2*NN+(i - 2*NN)=i by omega]
lemma mapS_invol (a:ℕ):mapS (mapS a)=a:=by
 apply Nat.eq_of_testBit_eq;intro i;rw[mapS_bit,mapS_bit,permBit_invol]
lemma mapS_inj:Function.Injective mapS:=fun a b h=>by
 have:=congrArg mapS h;rwa[mapS_invol,mapS_invol]at this
lemma mapS_zero:mapS 0=0:=by
 apply Nat.eq_of_testBit_eq;intro i;simp[mapS_bit]
lemma mapS_and (a b:ℕ):mapS (a&&&b)=mapS a&&&mapS b:=by
 apply Nat.eq_of_testBit_eq;intro i;simp[mapS_bit]
lemma mapS_or (a b:ℕ):mapS (a|||b)=mapS a|||mapS b:=by
 apply Nat.eq_of_testBit_eq;intro i;simp[mapS_bit]
lemma mapS_xor (a b:ℕ):mapS (a^^^b)=mapS a^^^mapS b:=by
 apply Nat.eq_of_testBit_eq;intro i;simp[mapS_bit]
lemma mapS_op (d:Bool) (a b:ℕ):mapS (op d a b)=op d (mapS a) (mapS b):=by
 cases d<;>simp[op,mapS_and,mapS_or]
def checkMapS (a b:ℕ):Bool :=
 Nat.beq (Nat.shiftRight a (2*NN)) 0&&Nat.beq (Nat.shiftRight b (2*NN)) 0 &&
 (List.range NN).all (fun i =>
   let j:=permAt i
   (b.testBit i == a.testBit j)&&(b.testBit (NN+i) == a.testBit (NN+j)))
lemma shr_zero_bit {a n i:ℕ} (h:a>>>n=0) (hi:n ≤ i):a.testBit i=false:=by
 have:=congrArg (fun x=>x.testBit (i - n)) h
 rw[Nat.testBit_shiftRight,show n+(i - n)=i by omega]at this
 simpa using this
lemma checkMapS_ok {a b:ℕ} (h:checkMapS a b=true):mapS a=b:=by
 simp only[checkMapS,bAT,nBE,lAE,lMR,beq_iff_eq]at h;obtain⟨⟨ha,hb⟩,hall⟩:=h;apply Nat.eq_of_testBit_eq;intro i;rw[mapS_bit]
 by_cases h1:i < NN
 · simp only[permBit,h1,↓reduceIte];exact (hall i h1).1.symm
 · by_cases h2:i < 2*NN
   · have hsub:i - NN < NN:=by omega
     simp only[permBit,h1,h2,↓reduceIte];have hres:=(hall (i - NN) hsub).2.symm;rwa[show NN+(i - NN)=i by omega]at hres
   · have hge:2*NN ≤ i:=by omega
     rw[permBit_ge hge,shr_zero_bit ha hge,shr_zero_bit hb hge]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkMapS_rawP:(List.range 8).all (fun i =>
   checkMapS (rawP.getD i 0) (rawP.getD (sigV.getD i i) 0))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkMapS_AA:checkMapS AA AA=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkMapS_FPM:checkMapS FPM FPM=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkMapS_TG:checkMapS TG TG=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sigZ_invol_chk:(List.range 256).all (fun Z =>
   Nat.blt (sigZ Z) 256&&Nat.beq (sigZ (sigZ Z)) Z)=true:=by decide +kernel
lemma sigZ_lt {Z:ℕ} (hZ:Z < 256):sigZ Z < 256:=by
 have h:=lAE.1 sigZ_invol_chk Z (lMR.2 hZ);simp only[bAT,nLT]at h;exact h.1
lemma sigZ_invol {Z:ℕ} (hZ:Z < 256):sigZ (sigZ Z)=Z:=by
 have h:=lAE.1 sigZ_invol_chk Z (lMR.2 hZ);simp only[bAT,nBE]at h;exact h.2
lemma mapS_rawP {i:ℕ} (hi:i < 8):mapS (rawP.getD i 0)=rawP.getD (sigV.getD i i) 0 :=
 checkMapS_ok (lAE.1 checkMapS_rawP i (lMR.2 hi))
lemma mapS_AA:mapS AA=AA:=checkMapS_ok checkMapS_AA
lemma mapS_FPM:mapS FPM=FPM:=checkMapS_ok checkMapS_FPM
lemma mapS_TG:mapS TG=TG:=checkMapS_ok checkMapS_TG
lemma mapS_FULL:mapS FULL=FULL:=by
 apply Nat.eq_of_testBit_eq;intro i;rw[mapS_bit];unfold FULL;rw[Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
 by_cases hi:i < NN
 · simp[hi,permBit_lt_NN hi]
 · have hge:¬ (permBit i < NN):=fun h=>hi (by have:=permBit_lt_NN h;rwa[permBit_invol]at this)
   simp[hi,hge]
lemma sigV_lt {i:ℕ} (hi:i < 8):sigV.getD i i < 8:=by
 interval_cases i<;>decide
lemma sigV_invol {i:ℕ} (hi:i < 8):sigV.getD (sigV.getD i i) (sigV.getD i i)=i:=by
 interval_cases i<;>decide
lemma sigZ_bit {Z j:ℕ} (hj:j < 8):(sigZ Z).testBit j=Z.testBit (sigV.getD j j):=by
 have aux:∀ (l:List ℕ) (acc:ℕ),
     (l.foldr (fun i a=>bif Z.testBit i then a|||(1<<<sigV.getD i i) else a) acc).testBit j =
     (acc.testBit j||decide (∃ i ∈ l,Z.testBit i=true/\sigV.getD i i=j)):=by
   intro l
   induction l with
   | nil=>intro acc;simp
   | cons a l ih =>
     intro acc;simp only[List.foldr_cons]
     cases hza:Z.testBit a with
     | false =>
       simp only[Bool.cond_false,ih]
       congr 1;simp[hza]
     | true =>
       simp only[Bool.cond_true];rw[tBO,ih,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
       cases h1:acc.testBit j<;>by_cases h2:sigV.getD a a=j <;>
         by_cases h3:∃ i ∈ l,Z.testBit i=true/\sigV.getD i i=j<;>simp[h1,h2,h3,hza,Bool.or_comm]
 unfold sigZ;rw[aux];simp only[Nat.zero_testBit,Bool.false_or]
 cases hz:Z.testBit (sigV.getD j j)
 · simp only[decide_eq_false_iff_not];rintro⟨i,hi,hzi,hij⟩
   have:i=sigV.getD j j:=by rw[← hij,sigV_invol (lMR.1 hi)]
   rw[this,hz]at hzi;exact Bool.noConfusion hzi
 · exact decide_eq_true ⟨sigV.getD j j,lMR.2 (sigV_lt hj),hz,sigV_invol hj⟩
lemma kz_bit (Z k:ℕ):(kz Z).testBit k =
   (FULL.testBit k&&decide (∃ i ∈ List.range 8,Z.testBit i=true /\
     ((rawP.getD i 0).testBit k=true\/(rawP.getD i 0).testBit (NN+k)=true))):=by
 have aux:∀ (l:List ℕ) (acc:ℕ),
     (l.foldr (fun i x=>bif Z.testBit i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) acc).testBit k =
     (acc.testBit k||(FULL.testBit k&&decide (∃ i ∈ l,Z.testBit i=true /\
       ((rawP.getD i 0).testBit k=true\/(rawP.getD i 0).testBit (NN+k)=true)))):=by
   intro l
   induction l with
   | nil=>intro acc;simp
   | cons a l ih =>
     intro acc;simp only[List.foldr_cons]
     cases hza:Z.testBit a with
     | false =>
       simp only[Bool.cond_false,ih]
       congr 2;simp[hza]
     | true =>
       simp only[Bool.cond_true];rw[no,tBO,ih,nl,tBA,no,tBO,nsr,Nat.testBit_shiftRight];have hd:decide (∃ i ∈ a :: l,Z.testBit i=true/\((rawP.getD i 0).testBit k=true\/(rawP.getD i 0).testBit (NN+k)=true)) =
           (((rawP.getD a 0).testBit k||(rawP.getD a 0).testBit (NN+k)) ||
            decide (∃ i ∈ l,Z.testBit i=true/\((rawP.getD i 0).testBit k=true\/(rawP.getD i 0).testBit (NN+k)=true))):=by
         apply Bool.eq_iff_iff.2;simp[hza]
       rw[hd]
       cases acc.testBit k<;>cases FULL.testBit k<;>cases (rawP.getD a 0).testBit k <;>
         cases (rawP.getD a 0).testBit (NN+k) <;>
         cases decide (∃ i ∈ l,Z.testBit i=true/\((rawP.getD i 0).testBit k=true\/(rawP.getD i 0).testBit (NN+k)=true))<;>rfl
 unfold kz;rw[aux];simp
lemma mapS_kz (Z:ℕ):mapS (kz Z)=kz (sigZ Z):=by
 apply Nat.eq_of_testBit_eq;intro k;rw[mapS_bit,kz_bit,kz_bit];have hF:FULL.testBit (permBit k)=FULL.testBit k:=by rw[← mapS_bit,mapS_FULL]
 rw[hF]
 cases hFk:FULL.testBit k with
 | false=>rfl
 | true =>
   have hkNN:k < NN:=by
     by_contra hc
     have:FULL.testBit k=false:=by
       unfold FULL;rw[Nat.testBit_two_pow_sub_one];simp[show ¬ (k < NN) by omega]
     rw[this]at hFk;exact Bool.noConfusion hFk
   simp only[Bool.true_and,decide_eq_decide]
   constructor
   · rintro⟨i,hi,hzi,hbit⟩
     have hi8:i < 8:=lMR.1 hi
     refine⟨sigV.getD i i,lMR.2 (sigV_lt hi8),?_,?_⟩
     · rw[sigZ_bit (sigV_lt hi8),sigV_invol hi8];exact hzi
     · rw[← mapS_rawP hi8,mapS_bit,mapS_bit,permBit_shift hkNN];exact hbit
   · rintro⟨j,hj,hzj,hbit⟩
     have hj8:j < 8:=lMR.1 hj;rw[sigZ_bit hj8]at hzj
     refine⟨sigV.getD j j,lMR.2 (sigV_lt hj8),hzj,?_⟩
     have heq:=mapS_rawP (sigV_lt hj8);rw[sigV_invol hj8]at heq;rw[← heq,mapS_bit,mapS_bit,permBit_shift hkNN]at hbit;exact hbit
lemma mapS_lz (Z:ℕ):mapS (lz Z)=lz (sigZ Z):=by
 simp only[lz,nl,nx,mapS_and,mapS_xor,mapS_AA,mapS_FULL,mapS_kz]
lemma mapS_fz (Z:ℕ):mapS (fz Z)=fz (sigZ Z):=by
 simp only[fz,nl,nx,mapS_and,mapS_xor,mapS_FPM,mapS_FULL,mapS_kz]
lemma mapS_shl_NN {a:ℕ} (ha:∀ i,NN ≤ i->a.testBit i=false):mapS (a<<<NN)=(mapS a)<<<NN:=by
 apply Nat.eq_of_testBit_eq;intro k;rw[mapS_bit,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
 by_cases h1:k < NN
 · have hlt:=permBit_lt_NN h1
   simp[show ¬ (NN ≤ k) by omega,show ¬ (NN ≤ permBit k) by omega]
 · by_cases h2:k < 2*NN
   · have hk:k - NN < NN:=by omega
     have hsh:=permBit_shift hk;rw[show NN+(k - NN)=k by omega]at hsh
     rw[hsh,mapS_bit];simp[show NN ≤ k by omega,show NN ≤ NN+permBit (k - NN) by omega]
   · rw[permBit_ge (by omega),mapS_bit]
     simp only[show NN ≤ k by omega,decide_true,Bool.true_and]
     have hge:NN ≤ k - NN:=by omega
     rw[ha (k - NN) hge,ha (permBit (k - NN)) (by
       by_cases hlt:k - NN < 2*NN
       · have hlt1:¬ (k - NN < NN):=by omega
         simp only[permBit,hlt1,hlt,↓reduceIte];omega
       · rw[permBit_ge (by omega)];exact hge)]
lemma lz_hi_zero (Z i:ℕ) (hi:NN ≤ i):(lz Z).testBit i=false:=by
 simp only[lz,nl,tBA]
 have:AA.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le AA_lt (Nat.pow_le_pow_right (by omega) hi))
 simp[this]
lemma nsl (a b:ℕ):Nat.shiftLeft a b=a<<<b:=rfl
lemma mapS_mz (Z:ℕ):mapS (mz Z)=mz (sigZ Z):=by
 unfold mz;rw[no,no,nsl,mapS_or,mapS_or,mapS_lz,mapS_fz,mapS_shl_NN (lz_hi_zero Z),mapS_lz];rfl
lemma mapS_tz (Z:ℕ):mapS (tz Z)=tz (sigZ Z):=by
 simp only[tz,nl,mapS_and,mapS_TG,mapS_mz]
lemma mapS_WZ (Z:ℕ) {x:ℕ} (hx:x ∈ WZ [] Z):mapS x ∈ WZ [] (sigZ Z):=by
 obtain⟨w,hw,rfl⟩:=hx;simp only[rawL,List.map_nil,List.append_nil]at hw;obtain⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hw;have hi8:i < 8:=by simpa[rawP] using hi
 rw[mapS_and,show rawP[i]=rawP.getD i 0 from by rw[lGD,lGE hi];rfl,mapS_rawP hi8,mapS_mz]
 refine⟨rawP.getD (sigV.getD i i) 0,?_,rfl⟩
 simp only[rawL,List.map_nil,List.append_nil];have hlt:sigV.getD i i < rawP.length:=by simpa[rawP] using sigV_lt hi8
 rw[lGD,lGE hlt];exact List.getElem_mem hlt
lemma mapS_RZ {Z:ℕ} (hZ:sigZ Z=Z) (x:ℕ):RZ [] Z (mapS x)=RZ [] Z x:=by
 unfold RZ;have hiff:mapS x ∈ WZ [] Z<->x ∈ WZ [] Z:=by
   constructor
   · intro h;have:=mapS_WZ Z h;rwa[hZ,mapS_invol]at this
   · intro h;have:=mapS_WZ Z h;rwa[hZ]at this
 by_cases hx:x ∈ WZ [] Z
 · simp[hx,hiff.2 hx]
 · simp[hx,show mapS x ∉ WZ [] Z from fun h=>hx (hiff.1 h)]
lemma mapS_C (Z:ℕ) {S:Set ℕ} {x:ℕ} (hx:x ∈ C (mz Z) S) :
   mapS x ∈ C (mz (sigZ Z)) (mapS '' S):=by
 rcases hx with hx|hx
 · exact Or.inl ⟨x,hx,rfl⟩
 · simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hx
   rcases hx with rfl|rfl
   · exact Or.inr (by simp[mapS_zero])
   · exact Or.inr (by simp[mapS_mz])
lemma Sol.mapS {m T q:ℕ} {S:Set ℕ} (h:Sol Z0 m T q S) :
   Sol Z0 (mapS m) (mapS T) q (mapS '' S):=by
 induction h with
 | done h=>exact .done ⟨_,h,rfl⟩
 | un ha _ ih =>
   refine .un ⟨_,ha,rfl⟩ (ih.mono le_rfl ?_)
   rintro _ ⟨y,rfl|hy,rfl⟩
   · exact Or.inl (mapS_xor _ _)
   · exact Or.inr ⟨y,hy,rfl⟩
 | @bi q S d a b ha hb _ _ ih =>
   refine .bi (d:=d) ⟨_,ha,rfl⟩ ⟨_,hb,rfl⟩ (al0 d _ _) (ih.mono le_rfl ?_)
   rintro _ ⟨y,rfl|hy,rfl⟩
   · exact Or.inl (mapS_op d _ _)
   · exact Or.inr ⟨y,hy,rfl⟩
lemma Steps.mapS {m T q u:ℕ} {S:Set ℕ} (h:Steps m T q u S) :
   Steps (mapS m) (mapS T) q u (mapS '' S):=by
 induction h with
 | done h=>exact .done ⟨_,h,rfl⟩
 | un ha _ ih =>
   refine .un ⟨_,ha,rfl⟩ (ih.widen ?_)
   rintro _ ⟨y,rfl|hy,rfl⟩
   · exact Or.inl (mapS_xor _ _)
   · exact Or.inr ⟨y,hy,rfl⟩
 | @bi q u S d a b ha hb _ ih =>
   refine .bi (d:=d) ⟨_,ha,rfl⟩ ⟨_,hb,rfl⟩ (ih.widen ?_)
   rintro _ ⟨y,rfl|hy,rfl⟩
   · exact Or.inl (mapS_op d _ _)
   · exact Or.inr ⟨y,hy,rfl⟩
lemma Live.mapS {R R':ℕ->ℕ} {m T k t:ℕ} {S:Finset ℕ}
   (hR:∀ d a b,Al R d a b->Al R' d (mapS a) (mapS b))
   (h:Live R m T k t S):Live R' (mapS m) (mapS T) k t (S.image mapS):=by
 classical
 induction h with
 | stop=>simpa using Live.stop
 | @un k t a U _ ih =>
   rw[Finset.image_insert]at ih ⊢;rw[mapS_xor]at ih;exact .un ih
 | @bi k t d a b U hab hal _ ih =>
   rw[Finset.image_insert,Finset.image_insert];rw[Finset.image_insert,mapS_op]at ih;exact .bi (fun e=>hab (mapS_inj e)) (hR d a b hal) ih
lemma sym_imp {Z L:ℕ} (hZ:Z < 256) (h:Imp [] Z L):Imp [] (sigZ Z) L:=by
 intro q hq hs;have hs':=hs.mapS;rw[mapS_mz,mapS_tz,sigZ_invol hZ]at hs'
 refine h q hq (hs'.mono le_rfl ?_)
 rintro _ ⟨y,hy|hy,rfl⟩
 · have:=mapS_WZ (sigZ Z) hy;rw[sigZ_invol hZ]at this;exact Or.inl this
 · simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hy
   rcases hy with rfl|rfl
   · exact Or.inr (by simp[mapS_zero])
   · exact Or.inr (by simp[mapS_mz,sigZ_invol hZ])
lemma sym_grade {Z L:ℕ} (hZ:Z < 256) (h:HasGrade 1 (Z,L)):HasGrade 1 (sigZ Z,L):=by
 intro q u hu hq st;have st':=st.mapS;rw[mapS_mz,mapS_tz,sigZ_invol hZ]at st'
 refine h q u hu hq (st'.widen ?_)
 rintro _ ⟨y,hy|hy,rfl⟩
 · have:=mapS_WZ (sigZ Z) hy;rw[sigZ_invol hZ]at this;exact Or.inl this
 · simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hy
   rcases hy with rfl|rfl
   · exact Or.inr (by simp[mapS_zero])
   · exact Or.inr (by simp[mapS_mz,sigZ_invol hZ])
def segsPermOk (L:List (ℕ × ℕ)):Bool :=
 L.all (fun s=>L.any (fun s' =>
   (List.range (s.2 - s.1 - 1)).all (fun d =>
     let j:=permAt (s.1+1+d)
     Nat.blt s'.1 j&&Nat.blt j s'.2)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segsX_perm:segsPermOk segsX=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segsY_perm:segsPermOk segsY=true:=by decide +kernel
lemma same_perm {L:List (ℕ × ℕ)} (hL:segsPermOk L=true) (hLlt:∀ s ∈ L,s.2 ≤ NN)
   {i j:ℕ} (h:Same L i j):Same L (permBit i) (permBit j):=by
 obtain⟨s,hs,h1,h2,h3,h4⟩:=h;have hsNN:=hLlt s hs;have hall:=lAE.1 hL s hs;obtain⟨s',hs',hok⟩:=lAN.1 hall;have hi:permBit i=permAt (s.1+1+(i - s.1 - 1)):=by
   have hlt:i < NN:=by omega
   simp only[permBit,hlt,↓reduceIte,show s.1+1+(i - s.1 - 1)=i by omega]
 have hj:permBit j=permAt (s.1+1+(j - s.1 - 1)):=by
   have hlt:j < NN:=by omega
   simp only[permBit,hlt,↓reduceIte,show s.1+1+(j - s.1 - 1)=j by omega]
 have hpi:=lAE.1 hok (i - s.1 - 1) (lMR.2 (by omega));have hpj:=lAE.1 hok (j - s.1 - 1) (lMR.2 (by omega));simp only[bAT,nLT]at hpi hpj;exact⟨s',hs',by rw[hi];exact hpi.1,by rw[hi];exact hpi.2,by rw[hj];exact hpj.1,by rw[hj];exact hpj.2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segsX_lt:segsX.all (fun s=>Nat.ble s.2 NN)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segsY_lt:segsY.all (fun s=>Nat.ble s.2 NN)=true:=by decide +kernel
lemma mapS_Good {Z s:ℕ} (hZ:sigZ Z=Z) (h:Good (lz Z) (mapS s)):Good (lz Z) s:=by
 have hXlt:∀ p ∈ segsX,p.2 ≤ NN:=fun p hp=>Nat.le_of_ble_eq_true (lAE.1 segsX_lt p hp);have hYlt:∀ p ∈ segsY,p.2 ≤ NN:=fun p hp=>Nat.le_of_ble_eq_true (lAE.1 segsY_lt p hp);have hl:∀ i,(lz Z).testBit i=true->(lz Z).testBit (permBit i)=true:=fun i hi=>by
   rw[← mapS_bit,mapS_lz,hZ];exact hi
 refine⟨fun i j hij hi hj=>?_,fun i j hij hi hj=>?_⟩
 · have h1:=h.1 (permBit i) (permBit j) (same_perm segsX_perm hXlt hij) (hl i hi) (hl j hj)
   rwa[mapS_bit,mapS_bit,permBit_invol,permBit_invol]at h1
 · have hiNN:i < NN:=by obtain⟨p,hp,_,h2,_,_⟩:=hij;have:=hYlt p hp;omega
   have hjNN:j < NN:=by obtain⟨p,hp,_,_,_,h4⟩:=hij;have:=hYlt p hp;omega
   have h1:=h.2 (permBit i) (permBit j) (same_perm segsY_perm hYlt hij) (hl i hi) (hl j hj);rw[mapS_bit,mapS_bit,permBit_shift (permBit_lt_NN hiNN),permBit_shift (permBit_lt_NN hjNN),
       permBit_invol,permBit_invol]at h1
   exact h1
def w0:W:=⟨0,0,0,0,0⟩
lemma pk_bit {n:ℕ} {f:ℕ->ℕ} (hf:∀ j < n,f j < 32) {j r:ℕ} (hj:j < n) (hr:r < 5) :
   (pk n f).testBit (5*j+r)=(f j).testBit r:=by
 induction n with
 | zero=>omega
 | succ n ih =>
   rw[pk_succ];have hlt:pk n f < 2 ^ (5*n):=pk_lt fun i hi=>hf i (by omega);rw[Nat.testBit_two_pow_mul_add _ hlt]
   by_cases hjn:j < n
   · have h1:5*j+r < 5*n:=by omega
     simp only[h1,↓reduceIte];exact ih (fun i hi=>hf i (by omega)) hjn
   · have hjeq:j=n:=by omega
     subst hjeq;have h1:¬ (5*j+r < 5*j):=by omega
     simp only[h1,↓reduceIte,Nat.add_sub_cancel_left]
lemma pk_inj {n:ℕ} {f g:ℕ->ℕ} (hf:∀ j < n,f j < 32) (hg:∀ j < n,g j < 32)
   (heq:pk n f=pk n g):∀ j < n,f j=g j:=by
 intro j hj;apply Nat.eq_of_testBit_eq;intro r
 by_cases hr:r < 5
 · rw[← pk_bit hf hj hr,← pk_bit hg hj hr,heq]
 · have hpow:32 ≤ 2 ^ r:=Nat.pow_le_pow_right (by omega:1 ≤ 2) (by omega:5 ≤ r)
   have h1:f j < 2 ^ r:=lt_of_lt_of_le (hf j hj) hpow;have h2:g j < 2 ^ r:=lt_of_lt_of_le (hg j hj) hpow;rw[Nat.testBit_lt_two_pow h1,Nat.testBit_lt_two_pow h2]
lemma pk_ge16 {n:ℕ} {f:ℕ->ℕ} (hf:∀ j < n,f j < 32)
   (hg:pk n f&&&pk n (fun _=>16)=pk n (fun _=>16)):∀ j < n,16 ≤ f j:=by
 intro j hj;have h16:∀ i < n,(16:ℕ) < 32:=fun _ _=>by omega
 have hb:=congrArg (fun x=>x.testBit (5*j+4)) hg;rw[tBA,pk_bit hf hj (by omega),pk_bit h16 hj (by omega)]at hb;have h4:(f j).testBit 4=true:=by simpa[show Nat.testBit 16 4=true by decide] using hb
 by_contra hc
 have hlt16:f j < 2 ^ 4:=by omega
 rw[Nat.testBit_lt_two_pow hlt16]at h4;exact Bool.noConfusion h4
def qPermOk (Q:List (ℕ × ℕ)) (qp:List ℕ):Bool :=
 Nat.beq qp.length Q.length &&
 (List.range Q.length).all (fun j =>
   let j2:=qp.getD j j
   Nat.blt j2 Q.length&&Nat.beq (qp.getD j2 j2) j &&
   Nat.beq (Q.getD j2 (0,0)).1 (sigZ (Q.getD j (0,0)).1) &&
   Nat.beq (Q.getD j2 (0,0)).2 (Q.getD j (0,0)).2)
lemma qPermOk_spec {Q:List (ℕ × ℕ)} {qp:List ℕ} (h:qPermOk Q qp=true) :
   qp.length=Q.length /\
   ∀ j < Q.length,
     qp.getD j j < Q.length /\
     qp.getD (qp.getD j j) (qp.getD j j)=j /\
     (Q.getD (qp.getD j j) (0,0)).1=sigZ (Q.getD j (0,0)).1 /\
     (Q.getD (qp.getD j j) (0,0)).2=(Q.getD j (0,0)).2:=by
 simp only[qPermOk,bAT,nBE,lAE,lMR,nLT]at h
 refine⟨h.1,fun j hj=>?_⟩
 obtain⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=h.2 j hj;exact⟨h1,h2,h3,h4⟩
lemma PZ_getD (Q:List (ℕ × ℕ)) {j:ℕ} (hj:j < Q.length) :
   (PZ Q).getD j 0=mz (Q.getD j (0,0)).1:=by
 simp only[PZ,lGD,List.getElem?_map,lGE hj];rfl
lemma bit01_testBit0 (b:Bool):(bit01 b).testBit 0=b:=by cases b<;>rfl
def permQ (qp:List ℕ) (x:ℕ):ℕ :=
 pk qp.length (fun j=>(x.testBit (5*qp.getD j j)).toNat)
lemma isPk_pk01 (n:ℕ) (f:ℕ->Bool):isPk n (pk n (fun j=>(f j).toNat)):=by
 intro i hi;have hlt:∀ j < n,(f j).toNat < 32:=fun j _=>by cases f j<;>simp
 have hbound:pk n (fun j=>(f j).toNat) < 2 ^ (5*n):=pk_lt hlt;have hi5:i < 5*n:=by
   by_contra hc
   have hpow:pk n (fun j=>(f j).toNat) < 2 ^ i:=lt_of_lt_of_le hbound (Nat.pow_le_pow_right (by omega) (by omega));rw[Nat.testBit_lt_two_pow hpow]at hi;simp at hi
 have hj:i / 5 < n:=by omega
 have hr:i % 5 < 5:=Nat.mod_lt _ (by omega);have heq:5*(i / 5)+i % 5=i:=by omega
 rw[← heq,pk_bit hlt hj hr]at hi
 refine⟨?_,hj⟩
 by_contra hne
 have hlt2:(f (i / 5)).toNat < 2 ^ (i % 5):=by
   have:2 ^ 1 ≤ 2 ^ (i % 5):=Nat.pow_le_pow_right (by omega) (by omega)
   cases f (i / 5)<;>simp<;>omega
 rw[Nat.testBit_lt_two_pow hlt2]at hi;simp at hi
lemma permQ_isPk (qp:List ℕ) (x:ℕ):isPk qp.length (permQ qp x) :=
 isPk_pk01 qp.length (fun j=>x.testBit (5*qp.getD j j))
lemma permQ_bit {qp:List ℕ} {x j:ℕ} (hj:j < qp.length) :
   (permQ qp x).testBit (5*j)=x.testBit (5*qp.getD j j):=by
 unfold permQ;have hlt:∀ i < qp.length,(x.testBit (5*qp.getD i i)).toNat < 32:=fun i _=>by
   cases x.testBit (5*qp.getD i i)<;>simp
 have hb:=pk_bit hlt hj (r:=0) (by omega);rw[Nat.add_zero]at hb;rw[hb]
 cases x.testBit (5*qp.getD j j)<;>decide
lemma permQ_zero (qp:List ℕ):permQ qp 0=0:=by
 apply Nat.eq_of_testBit_eq;intro i
 by_cases hi:i % 5=0/\i / 5 < qp.length
 · have heq:5*(i / 5)=i:=by omega
   rw[← heq,permQ_bit hi.2];simp
 · cases h:(permQ qp 0).testBit i with
   | false=>simp
   | true=>exact absurd (permQ_isPk qp 0 i h) hi
lemma permQ_and (qp:List ℕ) (x y:ℕ):permQ qp (x&&&y)=permQ qp x&&&permQ qp y:=by
 apply Nat.eq_of_testBit_eq;intro i;rw[tBA]
 by_cases hi:i % 5=0/\i / 5 < qp.length
 · have heq:5*(i / 5)=i:=by omega
   rw[← heq,permQ_bit hi.2,permQ_bit hi.2,permQ_bit hi.2,tBA]
 · have h0:∀ z,(permQ qp z).testBit i=false:=fun z=>by
     by_contra h;exact hi (permQ_isPk qp z i (by simpa using h))
   rw[h0,h0,h0];rfl
lemma permQ_or (qp:List ℕ) (x y:ℕ):permQ qp (x|||y)=permQ qp x|||permQ qp y:=by
 apply Nat.eq_of_testBit_eq;intro i;rw[tBO]
 by_cases hi:i % 5=0/\i / 5 < qp.length
 · have heq:5*(i / 5)=i:=by omega
   rw[← heq,permQ_bit hi.2,permQ_bit hi.2,permQ_bit hi.2,tBO]
 · have h0:∀ z,(permQ qp z).testBit i=false:=fun z=>by
     by_contra h;exact hi (permQ_isPk qp z i (by simpa using h))
   rw[h0,h0,h0];rfl
noncomputable def permW (qp:List ℕ) (w:W):W :=
 ⟨mapS w.s,permQ qp w.a,permQ qp w.b,permQ qp w.c,w.r⟩
lemma permW_w0 (qp:List ℕ):permW qp w0=w0:=by
 simp[permW,w0,mapS_zero,permQ_zero]
lemma WOk_w0 (P:List ℕ):WOk P w0:=by
 refine⟨fun i hi=>by simp[w0]at hi,fun i hi=>by simp[w0]at hi,by simp[w0],
   fun j _ h=>by simp[w0]at h,fun j _ h=>by simp[w0]at h⟩
lemma permW_mkW {Q:List (ℕ × ℕ)} {qp:List ℕ} (hQ:qPermOk Q qp=true) (s:ℕ) :
   permW qp (mkW (PZ Q) s)=mkW (PZ Q) (mapS s):=by
 obtain⟨hlen,hqp⟩:=qPermOk_spec hQ;have hmk:∀ t:ℕ,WOk (PZ Q) (mkW (PZ Q) t):=fun t=>mkW_ok (PZ Q) t;have hlenP:(PZ Q).length=Q.length:=by simp[PZ]
 have hlt01:∀ b:Bool,bit01 b < 32:=fun b=>by cases b<;>decide
 have hbit:∀ t:ℕ,∀ j < Q.length,
     (mkW (PZ Q) t).a.testBit (5*j)=decide (t&&&mz (Q.getD j (0,0)).1=0) /\
     (mkW (PZ Q) t).b.testBit (5*j)=decide (t&&&mz (Q.getD j (0,0)).1=mz (Q.getD j (0,0)).1):=by
   intro t j hj;have hjP:j < (PZ Q).length:=by rw[hlenP];exact hj
   have hPget:=PZ_getD Q hj;have hPel:(PZ Q)[j]'hjP=(PZ Q).getD j 0:=by
     rw[lGD,lGE hjP];rfl
   constructor
   · change (pL ((PZ Q).map fun n=>bit01 (Nat.beq (Nat.land t n) 0))).testBit (5*j)=_
     rw[pL_pk,lLM,hlenP,← Nat.add_zero (5*j),pk_bit (fun i hi=>by
         have hiP:i < (PZ Q).length:=by rw[hlenP];exact hi
         simp only[lGD,List.getElem?_map,lGE hiP,Option.map_some,Option.getD_some];exact hlt01 _) hj (r:=0) (by omega)]
     rw[lGD,List.getElem?_map,lGE hjP,Option.map_some,Option.getD_some,hPel,hPget,bit01_testBit0,nl];exact Bool.eq_iff_iff.2 (by simp[nBE])
   · change (pL ((PZ Q).map fun n=>bit01 (Nat.beq (Nat.land t n) n))).testBit (5*j)=_
     rw[pL_pk,lLM,hlenP,← Nat.add_zero (5*j),pk_bit (fun i hi=>by
         have hiP:i < (PZ Q).length:=by rw[hlenP];exact hi
         simp only[lGD,List.getElem?_map,lGE hiP,Option.map_some,Option.getD_some];exact hlt01 _) hj (r:=0) (by omega)]
     rw[lGD,List.getElem?_map,lGE hjP,Option.map_some,Option.getD_some,hPel,hPget,bit01_testBit0,nl];exact Bool.eq_iff_iff.2 (by simp[nBE])
 have h1:permQ qp (mkW (PZ Q) s).a=(mkW (PZ Q) (mapS s)).a:=by
   apply Nat.eq_of_testBit_eq;intro i
   by_cases hi:i % 5=0/\i / 5 < Q.length
   · have heq:5*(i / 5)=i:=by omega
     have hj:i / 5 < qp.length:=by rw[hlen];exact hi.2
     rw[← heq,permQ_bit hj];obtain⟨h2lt,_,h2z,_⟩:=hqp (i / 5) hi.2;rw[(hbit s _ h2lt).1,(hbit (mapS s) _ hi.2).1,h2z,← mapS_mz];simp only[decide_eq_decide]
     constructor
     · intro h0;have:=congrArg mapS h0;rwa[mapS_and,mapS_invol,mapS_zero]at this
     · intro h0;have:=congrArg mapS h0;rwa[mapS_and,mapS_invol,mapS_zero]at this
   · have hl:(permQ qp (mkW (PZ Q) s).a).testBit i=false:=by
       by_contra h;have:=permQ_isPk qp _ i (by simpa using h);rw[hlen]at this;exact hi this
     have hr:(mkW (PZ Q) (mapS s)).a.testBit i=false:=by
       by_contra h;have:=(hmk (mapS s)).pa i (by simpa using h);simp[PZ]at this;exact hi this
     rw[hl,hr]
 have h2:permQ qp (mkW (PZ Q) s).b=(mkW (PZ Q) (mapS s)).b:=by
   apply Nat.eq_of_testBit_eq;intro i
   by_cases hi:i % 5=0/\i / 5 < Q.length
   · have heq:5*(i / 5)=i:=by omega
     have hj:i / 5 < qp.length:=by rw[hlen];exact hi.2
     rw[← heq,permQ_bit hj];obtain⟨h2lt,_,h2z,_⟩:=hqp (i / 5) hi.2;rw[(hbit s _ h2lt).2,(hbit (mapS s) _ hi.2).2,h2z,← mapS_mz];simp only[decide_eq_decide]
     constructor
     · intro h0;have:=congrArg mapS h0;rwa[mapS_and,mapS_invol]at this
     · intro h0;have:=congrArg mapS h0;rwa[mapS_and,mapS_invol]at this
   · have hl:(permQ qp (mkW (PZ Q) s).b).testBit i=false:=by
       by_contra h;have:=permQ_isPk qp _ i (by simpa using h);rw[hlen]at this;exact hi this
     have hr:(mkW (PZ Q) (mapS s)).b.testBit i=false:=by
       by_contra h;have:=(hmk (mapS s)).pb i (by simpa using h);simp[PZ]at this;exact hi this
     rw[hl,hr]
 have h3:permQ qp (mkW (PZ Q) s).c=(mkW (PZ Q) (mapS s)).c:=by
   rw[(hmk s).ec,permQ_or,h1,h2,← (hmk (mapS s)).ec]
 show W.mk (mapS s) (permQ qp (mkW (PZ Q) s).a) (permQ qp (mkW (PZ Q) s).b) (permQ qp (mkW (PZ Q) s).c) 3 =
      W.mk (mapS s) (mkW (PZ Q) (mapS s)).a (mkW (PZ Q) (mapS s)).b (mkW (PZ Q) (mapS s)).c 3
 rw[h1,h2,h3]
lemma permW_WOk {Q:List (ℕ × ℕ)} {qp:List ℕ} (hQ:qPermOk Q qp=true) {w:W} (hw:WOk (PZ Q) w) :
   WOk (PZ Q) (permW qp w):=by
 obtain⟨hlen,hqp⟩:=qPermOk_spec hQ;have hlenP:(PZ Q).length=Q.length:=by simp[PZ]
 refine⟨?_,?_,?_,?_,?_⟩
 · rw[hlenP,← hlen];exact permQ_isPk qp w.a
 · rw[hlenP,← hlen];exact permQ_isPk qp w.b
 · simp only[permW,hw.ec,permQ_or]
 · intro j hj hb
   rw[hlenP]at hj;have hj':j < qp.length:=by rw[hlen];exact hj
   simp only[permW]at hb ⊢;rw[permQ_bit hj']at hb;obtain⟨h2lt,_,h2z,_⟩:=hqp j hj;have hP2:=PZ_getD Q h2lt;have hPj:=PZ_getD Q hj;have hca:=hw.ca (qp.getD j j) (by rw[hlenP];exact h2lt) hb;rw[hP2,h2z,← mapS_mz]at hca
   have:=congrArg mapS hca
   rw[mapS_and,mapS_invol,mapS_zero,← hPj]at this;exact this
 · intro j hj hb
   rw[hlenP]at hj;have hj':j < qp.length:=by rw[hlen];exact hj
   simp only[permW]at hb ⊢;rw[permQ_bit hj']at hb;obtain⟨h2lt,_,h2z,_⟩:=hqp j hj;have hP2:=PZ_getD Q h2lt;have hPj:=PZ_getD Q hj;have hcb:=hw.cb (qp.getD j j) (by rw[hlenP];exact h2lt) hb;rw[hP2,h2z,← mapS_mz]at hcb
   have:=congrArg mapS hcb
   rw[mapS_and,mapS_invol,← hPj]at this;exact this
lemma fl_permW {qp:List ℕ} {w:W} {j:ℕ} (hj:j < qp.length) :
   fl (permW qp w) j=fl w (qp.getD j j):=by
 simp only[fl,permW,permQ_bit hj]
lemma cnt_permW {qp:List ℕ} {v:List W} {j:ℕ} (hj:j < qp.length) :
   cnt (v.map (permW qp)) j=cnt v (qp.getD j j):=by
 induction v with
 | nil=>simp[cnt]
 | cons w v ih =>
   simp only[List.map_cons,cnt_cons,fl_permW hj,ih]
lemma WOk_notW {P:List ℕ} {m:ℕ} (hm:∀ j < P.length,P.getD j 0&&&m=P.getD j 0) {w:W} (hw:WOk P w) :
   WOk P ⟨w.s^^^m,w.b,w.a,w.c,0⟩:=by
 refine⟨hw.pb,hw.pa,by rw[hw.ec,Nat.or_comm],?_,?_⟩
 · intro j hj hb
   have hcb:=hw.cb j hj hb;have hpm:=hm j hj;apply Nat.eq_of_testBit_eq;intro i;have h1:=congrArg (fun x=>x.testBit i) hcb;have h2:=congrArg (fun x=>x.testBit i) hpm;simp only[tBA,tBX,Nat.zero_testBit]at h1 h2 ⊢
   cases hP:(P.getD j 0).testBit i<;>cases hws:w.s.testBit i<;>cases hm':m.testBit i<;>simp_all
 · intro j hj ha
   have hca:=hw.ca j hj ha;have hpm:=hm j hj;apply Nat.eq_of_testBit_eq;intro i;have h1:=congrArg (fun x=>x.testBit i) hca;have h2:=congrArg (fun x=>x.testBit i) hpm;simp only[tBA,tBX,Nat.zero_testBit]at h1 h2 ⊢
   cases hP:(P.getD j 0).testBit i<;>cases hws:w.s.testBit i<;>cases hm':m.testBit i<;>simp_all
lemma WOk_andW {P:List ℕ} {a b:W} (ha:WOk P a) (hb:WOk P b) :
   WOk P ⟨a.s&&&b.s,a.a|||b.a,a.b&&&b.b,(a.a|||b.a)|||(a.b&&&b.b),0⟩:=by
 refine⟨isPk_or ha.pa hb.pa,isPk_and ha.pb,rfl,?_,?_⟩
 · intro j hj h
   rw[tBO,bOT]at h
   rcases h with h1|h1
   · rw[Nat.and_assoc,Nat.and_comm b.s,← Nat.and_assoc,ha.ca j hj h1,Nat.zero_and]
   · rw[Nat.and_assoc,hb.ca j hj h1,Nat.and_zero]
 · intro j hj h
   rw[tBA,bAT]at h;rw[Nat.and_assoc,hb.cb j hj h.2,ha.cb j hj h.1]
lemma WOk_orW {P:List ℕ} {a b:W} (ha:WOk P a) (hb:WOk P b) :
   WOk P ⟨a.s|||b.s,a.a&&&b.a,a.b|||b.b,(a.a&&&b.a)|||(a.b|||b.b),0⟩:=by
 refine⟨isPk_and ha.pa,isPk_or ha.pb hb.pb,rfl,?_,?_⟩
 · intro j hj h
   rw[tBA,bAT]at h;rw[Nat.and_or_distrib_right,ha.ca j hj h.1,hb.ca j hj h.2,Nat.zero_or]
 · intro j hj h
   rw[tBO,bOT]at h;rw[Nat.and_or_distrib_right]
   rcases h with h1|h1
   · rw[ha.cb j hj h1]
     apply Nat.eq_of_testBit_eq;intro i;simp only[tBO,tBA]
     cases (P.getD j 0).testBit i<;>simp
   · rw[hb.cb j hj h1]
     apply Nat.eq_of_testBit_eq;intro i;simp only[tBO,tBA]
     cases (P.getD j 0).testBit i<;>simp
lemma fl_and_le_op {P:List ℕ} {a b:W} (ha:WOk P a) (hb:WOk P b) (j:ℕ) :
   ((a.c&&&b.c).testBit (5*j)).toNat ≤
     (((a.a|||b.a)|||(a.b&&&b.b)).testBit (5*j)).toNat /\
   ((a.c&&&b.c).testBit (5*j)).toNat ≤
     (((a.a&&&b.a)|||(a.b|||b.b)).testBit (5*j)).toNat:=by
 rw[ha.ec,hb.ec];simp only[tBA,tBO]
 cases a.a.testBit (5*j)<;>cases a.b.testBit (5*j) <;>
   cases b.a.testBit (5*j)<;>cases b.b.testBit (5*j)<;>simp
lemma StOk_mapS {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z k z1 z2:ℕ} {v1 v2:List W} {S2:Finset ℕ}
   (hZ:sigZ Z=Z) (hQ:qPermOk Q qp=true)
   (hf:∃ f:ℕ->ℕ,(∀ j < Q.length,f j < 32)/\z1=pk Q.length f/\z2=pk Q.length (fun j=>f (qp.getD j j)))
   (hv:v2.Perm (v1.map (permW qp)))
   (hw1:∀ w ∈ v1,WOk (PZ Q) w)
   (hs2:StOk (PZ Q) (tz Z) (lz Z) k z2 v2 S2) :
   StOk (PZ Q) (tz Z) (lz Z) k z1 v1 (S2.image mapS):=by
 obtain⟨hlen,hqp⟩:=qPermOk_spec hQ;have hlenP:(PZ Q).length=Q.length:=by simp[PZ]
 obtain⟨f,hflt,hz1,hz2⟩:=hf;have hv_s:(v2.map W.s).Perm ((v1.map W.s).map mapS):=by
   have:=hv.map W.s
   simpa only[List.map_map,Function.comp_def,permW] using this
 have hrep1:Rep v1 (S2.image mapS):=by
   refine⟨?_,?_⟩
   · have hnd2:((v1.map W.s).map mapS).Nodup:=hv_s.nodup_iff.1 hs2.rep.1
     exact List.Nodup.of_map mapS hnd2
   · ext x
     simp only[lMT,fMI,lMM]
     constructor
     · rintro⟨w,hw,rfl⟩
       refine⟨mapS w.s,?_,mapS_invol w.s⟩
       rw[← hs2.rep.2,lMT];exact hv_s.mem_iff.2 (lMM.2 ⟨w.s,lMM.2 ⟨w,hw,rfl⟩,rfl⟩)
     · rintro⟨y,hy,rfl⟩
       rw[← hs2.rep.2,lMT]at hy;obtain⟨s,hs,hsy⟩:=lMM.1 (hv_s.mem_iff.1 hy);obtain⟨w,hw,rfl⟩:=lMM.1 hs;exact⟨w,hw,by rw[← hsy,mapS_invol]⟩
 have hgood1:∀ w ∈ v1,Good (lz Z) w.s:=fun w hw =>
   mapS_Good hZ (hs2.good (permW qp w) (hv.mem_iff.2 (lMM.2 ⟨w,hw,rfl⟩)))
 obtain⟨b2,hb2le,hcl2,hzb2⟩:=hs2.bud;rw[hlenP]at hzb2;have hb2lt:∀ j < Q.length,16+b2 j - cnt v2 j < 32:=fun j hj=>by
   have:=hb2le j (by rw[hlenP];exact hj);omega
 have hf_eq:∀ j < Q.length,f (qp.getD j j)=16+b2 j - cnt v2 j :=
   pk_inj (fun j hj=>hflt _ (hqp j hj).1) hb2lt (hz2.symm.trans hzb2)
 have hcnt:∀ j < Q.length,cnt v2 (qp.getD j j)=cnt v1 j:=fun j hj=>by
   rw[cnt_perm hv,cnt_permW (by rw[hlen];exact (hqp j hj).1),(hqp j hj).2.1]
 refine⟨hrep1,hw1,hgood1,fun j=>b2 (qp.getD j j),?_,?_,?_⟩
 · intro j hj;rw[hlenP]at hj;exact hb2le _ (by rw[hlenP];exact (hqp j hj).1)
 · intro j hj q hq hsol
   rw[hlenP]at hj;obtain⟨h2lt,_,h2z,_⟩:=hqp j hj;have hP2:=PZ_getD Q h2lt;have hPj:=PZ_getD Q hj;have hsol':=hsol.mapS;rw[hPj,mapS_and,mapS_tz,hZ,mapS_mz,← h2z,← hP2]at hsol'
   refine hcl2 (qp.getD j j) (by rw[hlenP];exact h2lt) q hq (hsol'.mono le_rfl ?_)
   rintro _ ⟨x,hx|hx,rfl⟩
   · rcases hx with ⟨y,hy,rfl⟩
     rcases fMI.1 hy with ⟨y2,hy2,rfl⟩
     exact Or.inl ⟨y2,hy2,by simp only[hPj,hP2,h2z,mapS_and,mapS_invol,mapS_mz]⟩
   · simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hx
     rcases hx with rfl|rfl
     · exact Or.inr (Or.inl mapS_zero)
     · exact Or.inr (Or.inr (by simp only[hPj,hP2,mapS_mz,← h2z,Set.mem_singleton_iff]))
 · rw[hlenP,hz1]
   refine pk_congr fun j hj=>?_
   have h1:=hf_eq (qp.getD j j) (hqp j hj).1;rw[(hqp j hj).2.1,hcnt j hj]at h1;exact h1
abbrev SfcE:=ℕ × ℕ × ℕ × ℕ × List W
abbrev SfcT:=List (List (List SfcE))
abbrev SfcP:=ℕ × ℕ × ℕ × ℕ × List ℕ
section sfc_core
def sfcEqW (a b:W):Bool:=Nat.beq a.s b.s&&Nat.beq a.a b.a&&Nat.beq a.b b.b&&Nat.beq a.c b.c&&Nat.beq a.r b.r
lemma sfcEqW_sound {a b:W} (h:sfcEqW a b=true):a=b:=by
 cases a;cases b
 simp only[sfcEqW,bAT,nBE]at h
 rcases h with ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩;rfl
def sfcEqV (u:List W):List W->Bool :=
 List.rec (motive:=fun _=>List W->Bool)
   (fun v=>List.rec (motive:=fun _=>Bool) true (fun _ _ _=>false) v)
   (fun a _ ih v=>List.rec (motive:=fun _=>Bool) false (fun b t _=>Bool.rec (motive:=fun _=>Bool) false (ih t) (sfcEqW a b)) v) u
lemma sfcEqV_sound:∀ (u v:List W),sfcEqV u v=true->u=v:=by
 intro u
 induction u with
 | nil=>intro v h;cases v with|nil=>rfl|cons b t=>exact Bool.noConfusion h
 | cons a u ih =>
   intro v h
   cases v with
   | nil=>exact Bool.noConfusion h
   | cons b t =>
     change Bool.rec (motive:=fun _=>Bool) false (sfcEqV u t) (sfcEqW a b)=true at h
     cases hab:sfcEqW a b with
     | false=>rw[hab]at h;exact Bool.noConfusion h
     | true=>rw[hab]at h;rw[sfcEqW_sound hab,ih t h]
def sfcEqE (e:SfcE) (a k t z:ℕ) (v:List W):Bool :=
 Nat.beq e.1 a&&Nat.beq e.2.1 k&&Nat.beq e.2.2.1 t&&Nat.beq e.2.2.2.1 z&&sfcEqV e.2.2.2.2 v
lemma sfcEqE_sound {e:SfcE} {a k t z:ℕ} {v:List W} (h:sfcEqE e a k t z v=true):e=(a,k,t,z,v):=by
 rcases e with ⟨ea,ek,et,ez,ev⟩
 simp only[sfcEqE,bAT,nBE]at h
 rcases h with ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,h5⟩
 rw[sfcEqV_sound ev v h5]
def sfcHit (T:List SfcE) (a k t z:ℕ) (v:List W):Bool :=
 List.rec (motive:=fun _=>Bool) false (fun e _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (sfcEqE e a k t z v)) T
lemma sfcHit_sound {T:List SfcE} {a k t z:ℕ} {v:List W} (h:sfcHit T a k t z v=true):(a,k,t,z,v) ∈ T:=by
 induction T with
 | nil=>exact Bool.noConfusion h
 | cons e T ih =>
   change Bool.rec (motive:=fun _=>Bool) (sfcHit T a k t z v) true (sfcEqE e a k t z v)=true at h
   cases he:sfcEqE e a k t z v with
   | true=>exact (sfcEqE_sound he) ▸ List.mem_cons_self
   | false=>rw[he]at h;exact List.mem_cons_of_mem _ (ih h)
def sfcGet (L:List (List SfcE)) (i:ℕ):List SfcE :=
 List.rec (motive:=fun _=>ℕ->List SfcE) (fun _=>[]) (fun B _ ih i=>Nat.rec (motive:=fun _=>List SfcE) B (fun j _=>ih j) i) L i
lemma sfcGet_mem:∀ (L:List (List SfcE)) (i:ℕ) (x:SfcE),x ∈ sfcGet L i->∃ B ∈ L,x ∈ B:=by
 intro L
 induction L with
 | nil=>intro i x hx;exact absurd hx lNM
 | cons B L ih =>
   intro i x hx
   cases i with
   | zero=>exact⟨B,List.mem_cons_self,hx⟩
   | succ j=>obtain⟨B',hB',hx'⟩:=ih j x hx;exact⟨B',List.mem_cons_of_mem _ hB',hx'⟩
def sfcGetT (L:SfcT) (i:ℕ):List (List SfcE) :=
 List.rec (motive:=fun _=>ℕ->List (List SfcE)) (fun _=>[]) (fun B _ ih i=>Nat.rec (motive:=fun _=>List (List SfcE)) B (fun j _=>ih j) i) L i
lemma sfcGetT_mem:∀ (L:SfcT) (i:ℕ) (x:List SfcE),x ∈ sfcGetT L i->∃ B ∈ L,x ∈ B:=by
 intro L
 induction L with
 | nil=>intro i x hx;exact absurd hx lNM
 | cons B L ih =>
   intro i x hx
   cases i with
   | zero=>exact⟨B,List.mem_cons_self,hx⟩
   | succ j=>obtain⟨B',hB',hx'⟩:=ih j x hx;exact⟨B',List.mem_cons_of_mem _ hB',hx'⟩
def sfcKey (k z:ℕ):ℕ:=Nat.mod (Nat.add z k) 251
def sfcW (L:SfcT) (a:ℕ) (F:ℕ->ℕ->ℕ->List W->Bool) (k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) (F k t z v) false
   (st (sfcKey k z) fun key=>sfcHit (sfcGet (sfcGetT L (Nat.div key 16)) (Nat.mod key 16)) a k t z v)
def sfcFrc (v:List W):(List W->Bool)->Bool:=List.rec (motive:=fun _=>(List W->Bool)->Bool) (fun h=>h [])
 (fun w _ ih h=>st w.s fun s=>st w.a fun a=>st w.b fun b=>st w.c fun c=>st w.r fun r=>ih fun t=>h (⟨s,a,b,c,r⟩ :: t)) v
lemma sfcFrc_eq (v:List W):∀ h,sfcFrc v h=h v:=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
   intro h;change st w.s (fun s=>st w.a fun a=>st w.b fun b=>st w.c fun c=>st w.r fun r=>sfcFrc v fun t=>h (⟨s,a,b,c,r⟩ :: t))=_;simp only[st_eq];rw[ih]
def sfcFrcB (B:List SfcE):(List SfcE->Bool)->Bool :=
 List.rec (motive:=fun _=>(List SfcE->Bool)->Bool) (fun h=>h [])
   (fun e _ ih h=>st e.1 fun a=>st e.2.1 fun k=>st e.2.2.1 fun t=>st e.2.2.2.1 fun z=>sfcFrc e.2.2.2.2 fun v=>ih fun t'=>h ((a,k,t,z,v) :: t')) B
lemma sfcFrcB_eq (B:List SfcE):∀ h,sfcFrcB B h=h B:=by
 induction B with
 | nil=>intro h;rfl
 | cons e B ih =>
   intro h;change st e.1 (fun a=>st e.2.1 fun k=>st e.2.2.1 fun t=>st e.2.2.2.1 fun z=>sfcFrc e.2.2.2.2 fun v=>sfcFrcB B fun t'=>h ((a,k,t,z,v) :: t'))=_;simp only[st_eq,sfcFrc_eq];rw[ih]
def sfcFrcR (R:List (List SfcE)):(List (List SfcE)->Bool)->Bool :=
 List.rec (motive:=fun _=>(List (List SfcE)->Bool)->Bool) (fun h=>h [])
   (fun B _ ih h=>sfcFrcB B fun B'=>ih fun R'=>h (B' :: R')) R
lemma sfcFrcR_eq (R:List (List SfcE)):∀ h,sfcFrcR R h=h R:=by
 induction R with
 | nil=>intro h;rfl
 | cons B R ih =>
   intro h;change sfcFrcB B (fun B'=>sfcFrcR R fun R'=>h (B' :: R'))=_;rw[sfcFrcB_eq,ih]
def sfcFrcT (L:SfcT):(SfcT->Bool)->Bool :=
 List.rec (motive:=fun _=>(SfcT->Bool)->Bool) (fun h=>h [])
   (fun R _ ih h=>sfcFrcR R fun R'=>ih fun L'=>h (R' :: L')) L
lemma sfcFrcT_eq (L:SfcT):∀ h,sfcFrcT L h=h L:=by
 induction L with
 | nil=>intro h;rfl
 | cons R L ih =>
   intro h;change sfcFrcR R (fun R'=>sfcFrcT L fun L'=>h (R' :: L'))=_;rw[sfcFrcR_eq,ih]
def sfcE0:SfcT:=List.replicate 16 (List.replicate 16 [])
def sfcPut (e:SfcE) (L:List (List SfcE)) (i:ℕ):List (List SfcE) :=
 List.rec (motive:=fun _=>ℕ->List (List SfcE)) (fun _=>[])
   (fun B t ih i=>Nat.rec (motive:=fun _=>List (List SfcE)) ((e :: B) :: t) (fun j _=>B :: ih j) i) L i
def sfcPut2 (e:SfcE) (L:SfcT) (key:ℕ):SfcT :=
 (fun q r=>List.rec (motive:=fun _=>ℕ->SfcT) (fun _=>[])
   (fun T t ih i=>Nat.rec (motive:=fun _=>SfcT) (sfcPut e T r :: t) (fun j _=>T :: ih j) i) L q)
   (Nat.div key 16) (Nat.mod key 16)
def sfcPut_mem_aux {P:SfcE->Prop} {e:SfcE} (he:P e):∀ (L:List (List SfcE)) (i:ℕ),
   (∀ B ∈ L,∀ x ∈ B,P x)->∀ B ∈ sfcPut e L i,∀ x ∈ B,P x:=by
 intro L
 induction L with
 | nil=>intro i _ B hB;exact absurd hB lNM
 | cons B0 t ih =>
   intro i h B hB x hx
   cases i with
   | zero =>
     rcases lMC.1 hB with rfl|h2
     · rcases lMC.1 hx with rfl|hx2
       · exact he
       · exact h B0 List.mem_cons_self x hx2
     · exact h B (List.mem_cons_of_mem _ h2) x hx
   | succ j =>
     rcases lMC.1 hB with rfl|h2
     · exact h _ List.mem_cons_self x hx
     · exact ih j (fun B' hB'=>h B' (List.mem_cons_of_mem _ hB')) B h2 x hx
lemma sfcPut2_pres {P:SfcE->Prop} {e:SfcE} (he:P e) (L:SfcT) (key:ℕ)
   (h:∀ T ∈ L,∀ B ∈ T,∀ x ∈ B,P x):∀ T ∈ sfcPut2 e L key,∀ B ∈ T,∀ x ∈ B,P x:=by
 unfold sfcPut2
 generalize Nat.div key 16=q
 generalize Nat.mod key 16=r
 induction L generalizing q with
 | nil=>intro T hT;exact absurd hT lNM
 | cons T0 t ih =>
   intro T hT
   cases q with
   | zero =>
     rcases lMC.1 hT with rfl|h2
     · exact sfcPut_mem_aux he T0 r (h T0 List.mem_cons_self)
     · exact h T (List.mem_cons_of_mem _ h2)
   | succ j =>
     rcases lMC.1 hT with rfl|h2
     · exact h _ List.mem_cons_self
     · exact ih (fun T' hT'=>h T' (List.mem_cons_of_mem _ hT')) j T h2
lemma sfcE0_pres {P:SfcE->Prop}:∀ T ∈ sfcE0,∀ B ∈ T,∀ x ∈ B,P x:=by
 intro T hT B hB x hx;rw[List.eq_of_mem_replicate hT]at hB;rw[List.eq_of_mem_replicate hB]at hx;exact absurd hx lNM
def sMv (len:ℕ) (w:ℕ):List ℕ :=
 Nat.rec (motive:=fun _=>ℕ->List ℕ) (fun _=>[]) (fun _ ih w=>Nat.mod w 4096 :: ih (Nat.div w 4096)) len w
def sDc (mask:ℕ) (ws:List ℕ):List (SfcP) :=
 List.rec (motive:=fun _=>List (SfcP)) []
   (fun w _ ih =>
     (Nat.mod w 2,Nat.mod (Nat.div w 2) 16,Nat.mod (Nat.div w 32) 4,mask,
      sMv (Nat.mod (Nat.div w 128) 8) (Nat.div w 1024)) :: ih) ws
def sNW (v:List W) (i:ℕ):W :=
 List.rec (motive:=fun _=>ℕ->W) (fun _=>w0) (fun w _ ih i=>Nat.rec (motive:=fun _=>W) w (fun j _=>ih j) i) v i
def sfcNthP (v:List (W × W)) (i:ℕ):W × W :=
 List.rec (motive:=fun _=>ℕ->W × W) (fun _=>(w0,w0)) (fun w _ ih i=>Nat.rec (motive:=fun _=>W × W) w (fun j _=>ih j) i) v i
def sfcSelSym (av:List W) (avP:List ℕ) (mask:ℕ):List (W × W) :=
 (List.rec (motive:=fun _=>ℕ->ℕ->List (W × W)) (fun _ _=>[])
   (fun w _ ih i m =>
     Bool.rec (motive:=fun _=>List (W × W)) (ih (Nat.succ i) (Nat.div m 2))
       ((w,sNW av (avP.getD i i)) :: ih (Nat.succ i) (Nat.div m 2))
       (Nat.beq (Nat.mod m 2) 1)) av) 0 mask
def sfcInsP (o:W × W) (v:List (W × W)):List (W × W) :=
 List.rec (motive:=fun _=>List (W × W)) [o]
   (fun w t ih=>Bool.rec (motive:=fun _=>List (W × W)) (w :: ih)
     (Bool.rec (motive:=fun _=>List (W × W)) (o :: w :: t) (w :: t) (Nat.beq o.1.s w.1.s))
     (Nat.ble w.1.s o.1.s)) v
def sfcRm2P (x y:ℕ) (v:List (W × W)):List (W × W) :=
 List.rec (motive:=fun _=>List (W × W)) []
   (fun w _ ih=>Bool.rec (motive:=fun _=>List (W × W)) (w :: ih) ih (Nat.beq w.1.s x||Nat.beq w.1.s y)) v
def sfcInsW (o:W) (v:List W):List W :=
 List.rec (motive:=fun _=>List W) [o]
   (fun w t ih=>Bool.rec (motive:=fun _=>List W) (w :: ih) (o :: w :: t) (Nat.ble w.s o.s)) v
def sfcSortW (v:List W):List W :=
 List.rec (motive:=fun _=>List W) [] (fun w _ ih=>sfcInsW w ih) v
lemma sfcInsW_perm (o:W) (v:List W):(sfcInsW o v).Perm (o :: v):=by
 induction v with
 | nil=>exact List.Perm.refl _
 | cons w t ih =>
   change (Bool.rec (motive:=fun _=>List W) (w :: sfcInsW o t) (o :: w :: t) (Nat.ble w.s o.s)).Perm (o :: w :: t)
   cases Nat.ble w.s o.s with
   | true=>exact List.Perm.refl _
   | false=>exact (ih.cons w).trans (List.Perm.swap o w t)
lemma sfcSortW_perm (v:List W):(sfcSortW v).Perm v:=by
 induction v with
 | nil=>exact List.Perm.refl _
 | cons w t ih=>exact (sfcInsW_perm w (sfcSortW t)).trans (ih.cons w)
def sfcMkNot (m:ℕ) (a:W):W:=⟨Nat.xor a.s m,a.b,a.a,a.c,0⟩
def sfcMkAnd (a b:W):W:=⟨Nat.land a.s b.s,Nat.lor a.a b.a,Nat.land a.b b.b,Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b),0⟩
def sfcMkOr (a b:W):W:=⟨Nat.lor a.s b.s,Nat.land a.a b.a,Nat.lor a.b b.b,Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b),0⟩
def sMS (isBin:Bool) (m g:ℕ) (st0:Bool × ℕ × ℕ × List (W × W)) (c:ℕ):Bool × ℕ × ℕ × List (W × W) :=
 let ok:=st0.1&&Nat.beq (Nat.land st0.2.1 g) g
 let z1:=st0.2.1;let z2:=st0.2.2.1;let ps:=st0.2.2.2
 let pa:=sfcNthP ps (Nat.mod c 16)
 let pb:=sfcNthP ps (Nat.mod (Nat.div c 16) 16)
 let op:=Nat.mod (Nat.div c 256) 4
 let var:=Nat.mod (Nat.div c 1024) 4
 Bool.rec (motive:=fun _=>Bool × ℕ × ℕ × List (W × W))
   (let nw1:=Bool.rec (motive:=fun _=>W) (sfcMkOr pa.1 pb.1) (sfcMkAnd pa.1 pb.1) (Nat.beq op 0)
    let nw2:=Bool.rec (motive:=fun _=>W) (sfcMkOr pa.2 pb.2) (sfcMkAnd pa.2 pb.2) (Nat.beq op 0)
    let ps1:=sfcInsP (nw1,nw2) ps
    let nz1:=Nat.sub (Nat.add z1 (Nat.land pa.1.c pb.1.c)) nw1.c
    let nz2:=Nat.sub (Nat.add z2 (Nat.land pa.2.c pb.2.c)) nw2.c
    Bool.rec (motive:=fun _=>Bool × ℕ × ℕ × List (W × W))
      (Bool.rec (motive:=fun _=>Bool × ℕ × ℕ × List (W × W))
        (Bool.rec (motive:=fun _=>Bool × ℕ × ℕ × List (W × W))
          (ok,Nat.sub (Nat.sub nz1 pa.1.c) pb.1.c,Nat.sub (Nat.sub nz2 pa.2.c) pb.2.c,ps1)
          (ok,Nat.sub nz1 pb.1.c,Nat.sub nz2 pb.2.c,sfcRm2P pa.1.s pa.1.s ps1) (Nat.beq var 2))
        (ok,Nat.sub nz1 pa.1.c,Nat.sub nz2 pa.2.c,sfcRm2P pb.1.s pb.1.s ps1) (Nat.beq var 1))
      (ok,nz1,nz2,sfcRm2P pa.1.s pb.1.s ps1) (Nat.beq var 0))
   (let nw1:=sfcMkNot m pa.1;let nw2:=sfcMkNot m pa.2
    let ps1:=sfcInsP (nw1,nw2) ps
    let nz1:=Bool.rec (motive:=fun _=>ℕ) (Nat.sub z1 pa.1.c) z1 isBin
    let nz2:=Bool.rec (motive:=fun _=>ℕ) (Nat.sub z2 pa.2.c) z2 isBin
    Bool.rec (motive:=fun _=>Bool × ℕ × ℕ × List (W × W))
      (ok,Nat.sub nz1 pa.1.c,Nat.sub nz2 pa.2.c,ps1)
      (ok,nz1,nz2,sfcRm2P pa.1.s pa.1.s ps1) (Nat.beq var 0))
   (Nat.beq op 2)
def sfcRunSym (isBin:Bool) (m g:ℕ) (st0:Bool × ℕ × ℕ × List (W × W)) (cs:List ℕ):Bool × ℕ × ℕ × List (W × W) :=
 List.rec (motive:=fun _=>(Bool × ℕ × ℕ × List (W × W))->Bool × ℕ × ℕ × List (W × W))
   (fun s=>s) (fun c _ ih s=>ih (sMS isBin m g s c)) cs st0
def sfcSumc1 (ps:List (W × W)):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun p _ ih=>Nat.add p.1.c ih) ps
def sfcSumc2 (ps:List (W × W)):ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun p _ ih=>Nat.add p.2.c ih) ps
def sSS (isBin:Bool) (av:List W) (avP:List ℕ) (m g B:ℕ) (p:SfcP):Bool × SfcE × SfcE :=
 let ps0:=sfcSelSym av avP p.2.2.2.1
 let res:=sfcRunSym isBin m g (true,Nat.sub B (sfcSumc1 ps0),Nat.sub B (sfcSumc2 ps0),ps0) p.2.2.2.2
 let v1:=res.2.2.2.map Prod.fst
 let v2:=sfcSortW (res.2.2.2.map Prod.snd)
 (res.1,(p.1,p.2.1,p.2.2.1,res.2.1,v1),(p.1,p.2.1,p.2.2.1,res.2.2.1,v2))
def sfcAdd (isBin:Bool) (av:List W) (avP:List ℕ) (m g B:ℕ)
   (L:SfcT) (P:List (SfcP)):SfcT :=
 List.rec (motive:=fun _=>SfcT->SfcT) (fun L=>L)
   (fun p _ ih L =>
     let r:=sSS isBin av avP m g B p
     Bool.rec (motive:=fun _=>SfcT) (ih L)
       (ih (sfcPut2 r.2.2 (sfcPut2 r.2.1 L (sfcKey r.2.1.2.1 r.2.1.2.2.2.1)) (sfcKey r.2.2.2.1 r.2.2.2.2.2.1))) r.1) P L
def sfcAddF (isBin:Bool) (av:List W) (avP:List ℕ) (m g B:ℕ)
   (L:SfcT) (P:List (SfcP))
   (cont:SfcT->Bool):Bool :=
 List.rec (motive:=fun _=>SfcT->Bool) cont
   (fun p _ ih L =>
     (fun r=>Bool.rec (motive:=fun _=>Bool) (ih L)
       (let e1:=r.2.1;let e2:=r.2.2
        st e1.1 fun a1=>st e1.2.1 fun k1=>st e1.2.2.1 fun t1=>st e1.2.2.2.1 fun z1=>sfcFrc e1.2.2.2.2 fun v1 =>
        st e2.1 fun a2=>st e2.2.1 fun k2=>st e2.2.2.1 fun t2=>st e2.2.2.2.1 fun z2=>sfcFrc e2.2.2.2.2 fun v2 =>
        st (sfcKey k1 z1) fun key1=>st (sfcKey k2 z2) fun key2 =>
          ih (sfcPut2 (a2,k2,t2,z2,v2) (sfcPut2 (a1,k1,t1,z1,v1) L key1) key2)) r.1)
     (sSS isBin av avP m g B p)) P L
lemma sfcAddF_eq (isBin:Bool) (av:List W) (avP:List ℕ) (m g B:ℕ) (P:List (SfcP)) :
   ∀ L cont,sfcAddF isBin av avP m g B L P cont=cont (sfcAdd isBin av avP m g B L P):=by
 induction P with
 | nil=>intro L cont;rfl
 | cons p P ih =>
   intro L cont;have hstep:∀ (r:Bool × SfcE × SfcE),
       Bool.rec (motive:=fun _=>Bool) (sfcAddF isBin av avP m g B L P cont)
         (let e1:=r.2.1;let e2:=r.2.2
          st e1.1 fun a1=>st e1.2.1 fun k1=>st e1.2.2.1 fun t1=>st e1.2.2.2.1 fun z1=>sfcFrc e1.2.2.2.2 fun v1 =>
          st e2.1 fun a2=>st e2.2.1 fun k2=>st e2.2.2.1 fun t2=>st e2.2.2.2.1 fun z2=>sfcFrc e2.2.2.2.2 fun v2 =>
          st (sfcKey k1 z1) fun key1=>st (sfcKey k2 z2) fun key2 =>
            sfcAddF isBin av avP m g B (sfcPut2 (a2,k2,t2,z2,v2) (sfcPut2 (a1,k1,t1,z1,v1) L key1) key2) P cont) r.1 =
       cont (Bool.rec (motive:=fun _=>SfcT) (sfcAdd isBin av avP m g B L P)
         (sfcAdd isBin av avP m g B (sfcPut2 r.2.2 (sfcPut2 r.2.1 L (sfcKey r.2.1.2.1 r.2.1.2.2.2.1)) (sfcKey r.2.2.2.1 r.2.2.2.2.2.1)) P) r.1):=by
     rintro⟨b,e1,e2⟩
     cases b
     · exact ih L cont
     · simp only[st_eq,sfcFrc_eq];exact ih _ cont
   exact hstep (sSS isBin av avP m g B p)
def sfcTab (isBin:Bool) (av:List W) (avP:List ℕ) (m g B:ℕ) (bs:List (ℕ × List ℕ)):SfcT :=
 List.rec (motive:=fun _=>SfcT) sfcE0
   (fun b _ ih=>sfcAdd isBin av avP m g B ih (sDc b.1 b.2)) bs
def sfcTabF (isBin:Bool) (av:List W) (avP:List ℕ) (m g B:ℕ) (bs:List (ℕ × List ℕ))
   (cont:SfcT->Bool):Bool :=
 List.rec (motive:=fun _=>(SfcT->Bool)->Bool) (fun c=>c sfcE0)
   (fun b _ ih c=>ih fun L=>sfcAddF isBin av avP m g B L (sDc b.1 b.2) c) bs (fun L=>sfcFrcT L cont)
lemma sfcTabF_aux (isBin:Bool) (av:List W) (avP:List ℕ) (m g B:ℕ) (bs:List (ℕ × List ℕ)) :
   ∀ c,List.rec (motive:=fun _=>(SfcT->Bool)->Bool) (fun c=>c sfcE0)
     (fun b _ ih c=>ih fun L=>sfcAddF isBin av avP m g B L (sDc b.1 b.2) c) bs c =
     c (sfcTab isBin av avP m g B bs):=by
 induction bs with
 | nil=>intro c;rfl
 | cons b bs ih=>intro c;exact (ih _).trans (sfcAddF_eq _ _ _ _ _ _ _ _ _)
lemma sfcTabF_eq (isBin:Bool) (av:List W) (avP:List ℕ) (m g B:ℕ) (bs:List (ℕ × List ℕ)) (cont) :
   sfcTabF isBin av avP m g B bs cont=cont (sfcTab isBin av avP m g B bs):=by
 unfold sfcTabF;rw[sfcTabF_aux,sfcFrcT_eq]
def avPermOk (av:List W) (avP:List ℕ):Bool :=
 Nat.beq avP.length av.length &&
 (List.range av.length).all (fun i =>
   let j:=avP.getD i i
   Nat.blt j av.length&&Nat.beq (avP.getD j j) i &&
   checkMapS (sNW av i).s (sNW av j).s)
lemma sfcNthW_eq_getD (av:List W) (i:ℕ):sNW av i=av.getD i w0:=by
 induction av generalizing i with
 | nil=>rfl
 | cons w t ih =>
   cases i with
   | zero=>rfl
   | succ j=>exact ih j
lemma avPermOk_spec {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z:ℕ} {avP:List ℕ}
   (hQ:qPermOk Q qp=true) (hA:avPermOk (avl (PZ Q) (mz Z) (rawL [])) avP=true) :
   avP.length=(avl (PZ Q) (mz Z) (rawL [])).length /\
   ∀ i < (avl (PZ Q) (mz Z) (rawL [])).length,
     let av:=avl (PZ Q) (mz Z) (rawL [])
     avP.getD i i < av.length/\avP.getD (avP.getD i i) (avP.getD i i)=i /\
     sNW av (avP.getD i i)=permW qp (sNW av i):=by
 set av:=avl (PZ Q) (mz Z) (rawL []);simp only[avPermOk,bAT,nBE,lAE,lMR,nLT]at hA
 refine⟨hA.1,fun i hi=>?_⟩
 obtain⟨⟨h1,h2⟩,h3⟩:=hA.2 i hi;have hms:mapS (sNW av i).s=(sNW av (avP.getD i i)).s:=checkMapS_ok h3;have hmem:∀ k < av.length,sNW av k ∈ av:=fun k hk=>by
   rw[sfcNthW_eq_getD,lGD,lGE hk];exact List.getElem_mem hk
 obtain⟨_,ha2,_⟩:=avl_spec (PZ Q) (mz Z) (rawL []);obtain⟨x1,_,hx1⟩:=ha2 _ (hmem i hi);obtain⟨x2,_,hx2⟩:=ha2 _ (hmem (avP.getD i i) h1);have hs1:(sNW av i).s=x1&&&mz Z:=by rw[hx1];rfl
 have hs2:(sNW av (avP.getD i i)).s=x2&&&mz Z:=by rw[hx2];rfl
 refine⟨h1,h2,?_⟩
 rw[hx1,hx2,permW_mkW hQ,← hs1,hms,hs2]
def SymStInv (Q:List (ℕ × ℕ)) (qp:List ℕ) (st0:Bool × ℕ × ℕ × List (W × W)):Prop :=
 st0.1=true ->
   (∃ f:ℕ->ℕ,(∀ j < Q.length,f j < 32)/\st0.2.1=pk Q.length f/\st0.2.2.1=pk Q.length (fun j=>f (qp.getD j j))) /\
   (∀ p ∈ st0.2.2.2,WOk (PZ Q) p.1/\p.2=permW qp p.1)
lemma sfcNthP_inv {Q:List (ℕ × ℕ)} {qp:List ℕ} {ps:List (W × W)}
   (hps:∀ p ∈ ps,WOk (PZ Q) p.1/\p.2=permW qp p.1) (i:ℕ) :
   WOk (PZ Q) (sfcNthP ps i).1/\(sfcNthP ps i).2=permW qp (sfcNthP ps i).1:=by
 induction ps generalizing i with
 | nil=>exact⟨WOk_w0 (PZ Q),(permW_w0 qp).symm⟩
 | cons p t ih =>
   cases i with
   | zero=>exact hps p List.mem_cons_self
   | succ j=>exact ih (fun x hx=>hps x (List.mem_cons_of_mem _ hx)) j
lemma sfcInsP_inv {P:W × W->Prop} {o:W × W} (ho:P o) {ps:List (W × W)} (hps:∀ p ∈ ps,P p) :
   ∀ p ∈ sfcInsP o ps,P p:=by
 induction ps with
 | nil=>intro p hp;simp[sfcInsP]at hp;exact hp ▸ ho
 | cons w t ih =>
   intro p hp;change p ∈ (Bool.rec (motive:=fun _=>List (W × W)) (w :: sfcInsP o t)
     (Bool.rec (motive:=fun _=>List (W × W)) (o :: w :: t) (w :: t) (Nat.beq o.1.s w.1.s))
     (Nat.ble w.1.s o.1.s)) at hp
   cases h1:Nat.ble w.1.s o.1.s with
   | true =>
     rw[h1]at hp;dsimp only at hp
     cases h2:Nat.beq o.1.s w.1.s with
     | true=>rw[h2]at hp;exact hps p hp
     | false=>rw[h2]at hp;rcases lMC.1 hp with rfl|hp';exact ho;exact hps p hp'
   | false =>
     rw[h1]at hp;dsimp only at hp
     rcases lMC.1 hp with rfl|hp'
     · exact hps _ List.mem_cons_self
     · exact ih (fun x hx=>hps x (List.mem_cons_of_mem _ hx)) p hp'
lemma sfcRm2P_inv {P:W × W->Prop} {x y:ℕ} {ps:List (W × W)} (hps:∀ p ∈ ps,P p) :
   ∀ p ∈ sfcRm2P x y ps,P p:=by
 induction ps with
 | nil=>intro p hp;exact absurd hp lNM
 | cons w t ih =>
   intro p hp;change p ∈ (Bool.rec (motive:=fun _=>List (W × W)) (w :: sfcRm2P x y t) (sfcRm2P x y t) (Nat.beq w.1.s x||Nat.beq w.1.s y)) at hp
   cases h1:(Nat.beq w.1.s x||Nat.beq w.1.s y) with
   | true=>rw[h1]at hp;exact ih (fun z hz=>hps z (List.mem_cons_of_mem _ hz)) p hp
   | false =>
     rw[h1]at hp;dsimp only at hp
     rcases lMC.1 hp with rfl|hp'
     · exact hps _ List.mem_cons_self
     · exact ih (fun z hz=>hps z (List.mem_cons_of_mem _ hz)) p hp'
lemma sfcMoveSym_inv {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z:ℕ}
   (hZ:sigZ Z=Z) (hQ:qPermOk Q qp=true)
   (hmP:∀ j < (PZ Q).length,(PZ Q).getD j 0&&&mz Z=(PZ Q).getD j 0)
   (isBin:Bool) {st0:Bool × ℕ × ℕ × List (W × W)} (hinv:SymStInv Q qp st0) (c:ℕ) :
   SymStInv Q qp (sMS isBin (mz Z) (pL (Q.map fun _=>16)) st0 c):=by
 obtain⟨hlen,hqp⟩:=qPermOk_spec hQ;have hlenP:(PZ Q).length=Q.length:=by simp[PZ]
 have hg_eq:pL (Q.map fun _=>16)=pk Q.length (fun _=>16):=by
   rw[pL_pk,lLM];refine pk_congr fun j hj=>?_;simp only[lGD,List.getElem?_map,lGE hj];rfl
 unfold SymStInv sMS;dsimp only;set ok:=st0.1&&Nat.beq (Nat.land st0.2.1 (pL (Q.map fun _=>16))) (pL (Q.map fun _=>16));set pa:=sfcNthP st0.2.2.2 (Nat.mod c 16);set pb:=sfcNthP st0.2.2.2 (Nat.mod (Nat.div c 16) 16);have hok_split:ok=true->st0.1=true/\st0.2.1&&&pk Q.length (fun _=>16)=pk Q.length (fun _=>16):=by
   intro h;simp only[ok,bAT,nBE,nl,hg_eq]at h;exact h
 have hsub_c:∀ (f:ℕ->ℕ) (w:W),WOk (PZ Q) w->(∀ j < Q.length,1 ≤ f j) ->
     pk Q.length f - w.c=pk Q.length (fun j=>f j - fl w j) /\
     pk Q.length (fun j=>f (qp.getD j j)) - (permW qp w).c=pk Q.length (fun j=>f (qp.getD j j) - fl w (qp.getD j j)):=by
   intro f w hw hf1;have hwpc:isPk Q.length w.c:=by rw[← hlenP];exact hw.pc
   have hwpc2:isPk Q.length (permW qp w).c:=by rw[← hlen];exact permQ_isPk qp w.c
   have hwc1:w.c=pk Q.length (fun j=>fl w j):=pk_of hwpc;have hwc2:(permW qp w).c=pk Q.length (fun j=>fl w (qp.getD j j)):=by
     rw[pk_of hwpc2];refine pk_congr fun j hj=>?_;exact fl_permW (by rw[hlen];exact hj)
   constructor
   · rw[hwc1,pk_sub];intro j hj;exact le_trans (fl_le w j) (hf1 j hj)
   · rw[hwc2,pk_sub];intro j hj;exact le_trans (fl_le w _) (hf1 _ (hqp j hj).1)
 cases hop2:Nat.beq (Nat.mod (Nat.div c 256) 4) 2 with
 | true =>
   dsimp only
   cases hvar0:Nat.beq (Nat.mod (Nat.div c 1024) 4) 0 with
   | true =>
     dsimp only;intro hok;obtain⟨hst1,hgd⟩:=hok_split hok;obtain⟨⟨f,hflt,hz1,hz2⟩,hps⟩:=hinv hst1;have hf16:∀ j < Q.length,16 ≤ f j:=pk_ge16 hflt (hz1 ▸ hgd);obtain⟨hwa,hpa2⟩:=sfcNthP_inv hps (Nat.mod c 16);have hnw_ok:WOk (PZ Q) (sfcMkNot (mz Z) pa.1):=WOk_notW hmP hwa;have hnw_eq:sfcMkNot (mz Z) pa.2=permW qp (sfcMkNot (mz Z) pa.1):=by
       rw[hpa2];simp only[sfcMkNot,permW,nx,mapS_xor,mapS_mz,hZ];rfl
     refine⟨?_,sfcRm2P_inv (sfcInsP_inv ⟨hnw_ok,hnw_eq⟩ hps)⟩
     cases isBin with
     | true=>exact⟨f,hflt,hz1,hz2⟩
     | false =>
       obtain⟨hs1,hs2⟩:=hsub_c f pa.1 hwa (fun j hj=>by have:=hf16 j hj;omega)
       refine⟨fun j=>f j - fl pa.1 j,fun j hj=>by dsimp only;have:=hflt j hj;omega,?_,?_⟩
       · change st0.2.1 - pa.1.c=_;rw[hz1];exact hs1
       · change st0.2.2.1 - pa.2.c=_;rw[hz2,hpa2];exact hs2
   | false =>
     dsimp only;intro hok;obtain⟨hst1,hgd⟩:=hok_split hok;obtain⟨⟨f,hflt,hz1,hz2⟩,hps⟩:=hinv hst1;have hf16:∀ j < Q.length,16 ≤ f j:=pk_ge16 hflt (hz1 ▸ hgd);obtain⟨hwa,hpa2⟩:=sfcNthP_inv hps (Nat.mod c 16);have hnw_ok:WOk (PZ Q) (sfcMkNot (mz Z) pa.1):=WOk_notW hmP hwa;have hnw_eq:sfcMkNot (mz Z) pa.2=permW qp (sfcMkNot (mz Z) pa.1):=by
       rw[hpa2];simp only[sfcMkNot,permW,nx,mapS_xor,mapS_mz,hZ];rfl
     refine⟨?_,sfcInsP_inv ⟨hnw_ok,hnw_eq⟩ hps⟩
     cases isBin with
     | true =>
       obtain⟨hs1,hs2⟩:=hsub_c f pa.1 hwa (fun j hj=>by have:=hf16 j hj;omega)
       refine⟨fun j=>f j - fl pa.1 j,fun j hj=>by dsimp only;have:=hflt j hj;omega,?_,?_⟩
       · change st0.2.1 - pa.1.c=_;rw[hz1];exact hs1
       · change st0.2.2.1 - pa.2.c=_;rw[hz2,hpa2];exact hs2
     | false =>
       obtain⟨hs1,hs2⟩:=hsub_c f pa.1 hwa (fun j hj=>by have:=hf16 j hj;omega)
       obtain⟨hs1',hs2'⟩:=hsub_c (fun j=>f j - fl pa.1 j) pa.1 hwa (fun j hj=>by have:=hf16 j hj;have:=fl_le pa.1 j;omega)
       refine⟨fun j=>f j - fl pa.1 j - fl pa.1 j,fun j hj=>by dsimp only;have:=hflt j hj;omega,?_,?_⟩
       · change st0.2.1 - pa.1.c - pa.1.c=_;rw[hz1,hs1];exact hs1'
       · change st0.2.2.1 - pa.2.c - pa.2.c=_;rw[hz2,hpa2,hs2];exact hs2'
 | false =>
   dsimp only;set nw1:=Bool.rec (motive:=fun _=>W) (sfcMkOr pa.1 pb.1) (sfcMkAnd pa.1 pb.1) (Nat.beq (Nat.mod (Nat.div c 256) 4) 0);set nw2:=Bool.rec (motive:=fun _=>W) (sfcMkOr pa.2 pb.2) (sfcMkAnd pa.2 pb.2) (Nat.beq (Nat.mod (Nat.div c 256) 4) 0);have hbin_step:∀ (f:ℕ->ℕ),(∀ j < Q.length,f j < 32)->(∀ j < Q.length,16 ≤ f j) ->
       WOk (PZ Q) pa.1->WOk (PZ Q) pb.1->pa.2=permW qp pa.1->pb.2=permW qp pb.1 ->
       WOk (PZ Q) nw1/\nw2=permW qp nw1 /\
       (∀ j < Q.length,f j+((pa.1.c&&&pb.1.c).testBit (5*j)).toNat - fl nw1 j < 32) /\
       (∀ j < Q.length,15 ≤ f j+((pa.1.c&&&pb.1.c).testBit (5*j)).toNat - fl nw1 j) /\
       Nat.sub (Nat.add (pk Q.length f) (Nat.land pa.1.c pb.1.c)) nw1.c =
         pk Q.length (fun j=>f j+((pa.1.c&&&pb.1.c).testBit (5*j)).toNat - fl nw1 j) /\
       Nat.sub (Nat.add (pk Q.length (fun j=>f (qp.getD j j))) (Nat.land pa.2.c pb.2.c)) nw2.c =
         pk Q.length (fun j=>f (qp.getD j j)+((pa.1.c&&&pb.1.c).testBit (5*qp.getD j j)).toNat - fl nw1 (qp.getD j j)):=by
     intro f hflt hf16 hwa hwb hpa2 hpb2;have hnw_ok:WOk (PZ Q) nw1:=by
       cases h0:Nat.beq (Nat.mod (Nat.div c 256) 4) 0<;>simp only[nw1,h0]
       · exact WOk_orW hwa hwb
       · exact WOk_andW hwa hwb
     have hnw_eq:nw2=permW qp nw1:=by
       cases h0:Nat.beq (Nat.mod (Nat.div c 256) 4) 0 <;>
         simp only[nw1,nw2,h0,hpa2,hpb2,sfcMkAnd,sfcMkOr,permW,mapS_and,mapS_or,permQ_and,permQ_or,nl,no]
     have hle_fl:∀ j,((pa.1.c&&&pb.1.c).testBit (5*j)).toNat ≤ fl nw1 j:=fun j=>by
       cases h0:Nat.beq (Nat.mod (Nat.div c 256) 4) 0<;>simp only[nw1,h0,fl,sfcMkAnd,sfcMkOr,nl,no]
       · exact (fl_and_le_op hwa hwb j).2
       · exact (fl_and_le_op hwa hwb j).1
     have hpk_and1:isPk Q.length (pa.1.c&&&pb.1.c):=isPk_and (by rw[← hlenP];exact hwa.pc);have hand1:pa.1.c&&&pb.1.c=pk Q.length (fun j=>((pa.1.c&&&pb.1.c).testBit (5*j)).toNat):=pk_of hpk_and1;have hpk_and2:isPk Q.length (permQ qp (pa.1.c&&&pb.1.c)):=by rw[← hlen];exact permQ_isPk qp _
     have hand2:pa.2.c&&&pb.2.c=pk Q.length (fun j=>((pa.1.c&&&pb.1.c).testBit (5*qp.getD j j)).toNat):=by
       rw[hpa2,hpb2];simp only[permW,← permQ_and];rw[pk_of hpk_and2]
       refine pk_congr fun j hj=>?_;rw[permQ_bit (by rw[hlen];exact hj)]
     have hpk_wc1:isPk Q.length nw1.c:=by rw[← hlenP];exact hnw_ok.pc
     have hwc1:nw1.c=pk Q.length (fun j=>fl nw1 j):=pk_of hpk_wc1;have hpk_wc2:isPk Q.length (permW qp nw1).c:=by rw[← hlen];exact permQ_isPk qp nw1.c
     have hwc2:nw2.c=pk Q.length (fun j=>fl nw1 (qp.getD j j)):=by
       rw[hnw_eq,pk_of hpk_wc2]
       refine pk_congr fun j hj=>?_;exact fl_permW (by rw[hlen];exact hj)
     refine⟨hnw_ok,hnw_eq,fun j hj=>?_,fun j hj=>?_,?_,?_⟩
     · have:=hflt j hj;have:=hle_fl j;omega
     · have:=hf16 j hj;have:=fl_le nw1 j;omega
     · rw[nl];change pk Q.length f+(pa.1.c&&&pb.1.c) - nw1.c=_
       conv_lhs=>rw[hand1,pk_add,hwc1,pk_sub (fun j hj=>by have:=hf16 j hj;have:=fl_le nw1 j;omega)]
     · rw[nl];change pk Q.length (fun j=>f (qp.getD j j))+(pa.2.c&&&pb.2.c) - nw2.c=_
       conv_lhs=>rw[hand2,pk_add,hwc2,pk_sub (fun j hj=>by have:=hf16 _ (hqp j hj).1;have:=fl_le nw1 (qp.getD j j);omega)]
   cases hv0:Nat.beq (Nat.mod (Nat.div c 1024) 4) 0 with
   | true =>
     dsimp only;intro hok;obtain⟨hst1,hgd⟩:=hok_split hok;obtain⟨⟨f,hflt,hz1,hz2⟩,hps⟩:=hinv hst1;obtain⟨hwa,hpa2⟩:=sfcNthP_inv hps (Nat.mod c 16);obtain⟨hwb,hpb2⟩:=sfcNthP_inv hps (Nat.mod (Nat.div c 16) 16);obtain⟨hnw_ok,hnw_eq,hflt',_,hnz1,hnz2⟩:=hbin_step f hflt (pk_ge16 hflt (hz1 ▸ hgd)) hwa hwb hpa2 hpb2;exact⟨⟨_,hflt',hz1 ▸ hnz1,hz2 ▸ hnz2⟩,sfcRm2P_inv (sfcInsP_inv ⟨hnw_ok,hnw_eq⟩ hps)⟩
   | false =>
     dsimp only
     cases hv1:Nat.beq (Nat.mod (Nat.div c 1024) 4) 1 with
     | true =>
       dsimp only;intro hok;obtain⟨hst1,hgd⟩:=hok_split hok;obtain⟨⟨f,hflt,hz1,hz2⟩,hps⟩:=hinv hst1;obtain⟨hwa,hpa2⟩:=sfcNthP_inv hps (Nat.mod c 16);obtain⟨hwb,hpb2⟩:=sfcNthP_inv hps (Nat.mod (Nat.div c 16) 16);obtain⟨hnw_ok,hnw_eq,hflt',hf15',hnz1,hnz2⟩:=hbin_step f hflt (pk_ge16 hflt (hz1 ▸ hgd)) hwa hwb hpa2 hpb2;obtain⟨hs1,hs2⟩:=hsub_c (fun j=>f j+((pa.1.c&&&pb.1.c).testBit (5*j)).toNat - fl nw1 j) pa.1 hwa (fun j hj=>by have:=hf15' j hj;omega)
       refine⟨⟨fun j=>f j+((pa.1.c&&&pb.1.c).testBit (5*j)).toNat - fl nw1 j - fl pa.1 j,fun j hj=>by dsimp only;have:=hflt' j hj;omega,?_,?_⟩,sfcRm2P_inv (sfcInsP_inv ⟨hnw_ok,hnw_eq⟩ hps)⟩
       · change _ - pa.1.c=_;rw[hz1,hnz1];exact hs1
       · change _ - pa.2.c=_;rw[hz2,hnz2,hpa2];exact hs2
     | false =>
       dsimp only
       cases hv2:Nat.beq (Nat.mod (Nat.div c 1024) 4) 2 with
       | true =>
         dsimp only;intro hok;obtain⟨hst1,hgd⟩:=hok_split hok;obtain⟨⟨f,hflt,hz1,hz2⟩,hps⟩:=hinv hst1;obtain⟨hwa,hpa2⟩:=sfcNthP_inv hps (Nat.mod c 16);obtain⟨hwb,hpb2⟩:=sfcNthP_inv hps (Nat.mod (Nat.div c 16) 16);obtain⟨hnw_ok,hnw_eq,hflt',hf15',hnz1,hnz2⟩:=hbin_step f hflt (pk_ge16 hflt (hz1 ▸ hgd)) hwa hwb hpa2 hpb2;obtain⟨hs1,hs2⟩:=hsub_c (fun j=>f j+((pa.1.c&&&pb.1.c).testBit (5*j)).toNat - fl nw1 j) pb.1 hwb (fun j hj=>by have:=hf15' j hj;omega)
         refine⟨⟨fun j=>f j+((pa.1.c&&&pb.1.c).testBit (5*j)).toNat - fl nw1 j - fl pb.1 j,fun j hj=>by dsimp only;have:=hflt' j hj;omega,?_,?_⟩,sfcRm2P_inv (sfcInsP_inv ⟨hnw_ok,hnw_eq⟩ hps)⟩
         · change _ - pb.1.c=_;rw[hz1,hnz1];exact hs1
         · change _ - pb.2.c=_;rw[hz2,hnz2,hpb2];exact hs2
       | false =>
         dsimp only;intro hok;obtain⟨hst1,hgd⟩:=hok_split hok;obtain⟨⟨f,hflt,hz1,hz2⟩,hps⟩:=hinv hst1;obtain⟨hwa,hpa2⟩:=sfcNthP_inv hps (Nat.mod c 16);obtain⟨hwb,hpb2⟩:=sfcNthP_inv hps (Nat.mod (Nat.div c 16) 16);obtain⟨hnw_ok,hnw_eq,hflt',hf15',hnz1,hnz2⟩:=hbin_step f hflt (pk_ge16 hflt (hz1 ▸ hgd)) hwa hwb hpa2 hpb2;obtain⟨hs1,hs2⟩:=hsub_c (fun j=>f j+((pa.1.c&&&pb.1.c).testBit (5*j)).toNat - fl nw1 j) pa.1 hwa (fun j hj=>by have:=hf15' j hj;omega)
         obtain⟨hs1',hs2'⟩:=hsub_c (fun j=>f j+((pa.1.c&&&pb.1.c).testBit (5*j)).toNat - fl nw1 j - fl pa.1 j) pb.1 hwb (fun j hj=>by have:=hf15' j hj;have:=fl_le pa.1 j;omega)
         refine⟨⟨fun j=>f j+((pa.1.c&&&pb.1.c).testBit (5*j)).toNat - fl nw1 j - fl pa.1 j - fl pb.1 j,fun j hj=>by dsimp only;have:=hflt' j hj;omega,?_,?_⟩,sfcInsP_inv ⟨hnw_ok,hnw_eq⟩ hps⟩
         · change _ - pa.1.c - pb.1.c=_;rw[hz1,hnz1,hs1];exact hs1'
         · change _ - pa.2.c - pb.2.c=_;rw[hz2,hnz2,hpa2,hs2,hpb2];exact hs2'
lemma sfcRunSym_inv {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z:ℕ}
   (hZ:sigZ Z=Z) (hQ:qPermOk Q qp=true)
   (hmP:∀ j < (PZ Q).length,(PZ Q).getD j 0&&&mz Z=(PZ Q).getD j 0)
   (isBin:Bool) (cs:List ℕ) :
   ∀ st0,SymStInv Q qp st0->SymStInv Q qp (sfcRunSym isBin (mz Z) (pL (Q.map fun _=>16)) st0 cs):=by
 induction cs with
 | nil=>intro st0 h;exact h
 | cons c cs ih=>intro st0 h;exact ih _ (sfcMoveSym_inv hZ hQ hmP isBin h c)
lemma sfcSelSym_inv {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z:ℕ} {avP:List ℕ}
   (hQ:qPermOk Q qp=true) (hA:avPermOk (avl (PZ Q) (mz Z) (rawL [])) avP=true) (mask:ℕ) :
   let av:=avl (PZ Q) (mz Z) (rawL [])
   (sfcSelSym av avP mask).length ≤ av.length /\
   ∀ p ∈ sfcSelSym av avP mask,WOk (PZ Q) p.1/\p.2=permW qp p.1:=by
 set av:=avl (PZ Q) (mz Z) (rawL []);obtain⟨_,hA2⟩:=avPermOk_spec hQ hA;obtain⟨_,ha2,_⟩:=avl_spec (PZ Q) (mz Z) (rawL []);have hgo:∀ (L:List W) (i m:ℕ),
     (∀ k < L.length,i+k < av.length/\L.getD k w0=sNW av (i+k)) ->
     let res:=(List.rec (motive:=fun _=>ℕ->ℕ->List (W × W)) (fun _ _=>[])
       (fun w _ ih i m =>
         Bool.rec (motive:=fun _=>List (W × W)) (ih (Nat.succ i) (Nat.div m 2))
           ((w,sNW av (avP.getD i i)) :: ih (Nat.succ i) (Nat.div m 2))
           (Nat.beq (Nat.mod m 2) 1)) L) i m
     res.length ≤ L.length/\∀ p ∈ res,WOk (PZ Q) p.1/\p.2=permW qp p.1:=by
   intro L
   induction L with
   | nil=>intro i m _;exact⟨le_rfl,fun _ h=>absurd h lNM⟩
   | cons w t ih =>
     intro i m hL;have h0:=hL 0 (by simp);have hi:i < av.length:=by omega
     have ht:∀ k < t.length,i+1+k < av.length/\t.getD k w0=sNW av (i+1+k):=fun k hk=>by
       have:=hL (k+1) (by simp;omega)
       simpa[Nat.add_assoc,Nat.add_comm 1 k] using this
     obtain⟨ih1,ih2⟩:=ih (i+1) (m / 2) ht;have hw_eq:w=sNW av i:=by simpa using h0.2
     have hmem:sNW av i ∈ av:=by
       rw[sfcNthW_eq_getD,lGD,lGE hi];exact List.getElem_mem hi
     obtain⟨x,_,hx⟩:=ha2 _ hmem;have hwok:WOk (PZ Q) w:=by rw[hw_eq,hx];exact mkW_ok _ _
     have hp2:sNW av (avP.getD i i)=permW qp w:=by rw[hw_eq];exact (hA2 i hi).2.2
     dsimp only
     cases hm:Nat.beq (Nat.mod m 2) 1 with
     | false=>exact⟨Nat.le_trans ih1 (Nat.le_succ _),ih2⟩
     | true =>
       refine⟨Nat.succ_le_succ ih1,fun p hp=>?_⟩
       rcases lMC.1 hp with rfl|hp'
       · exact⟨hwok,hp2⟩
       · exact ih2 p hp'
 exact hgo av 0 mask (fun k hk=>⟨by omega,by simp[sfcNthW_eq_getD]⟩)
lemma sfcStSym_mirror {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z K0:ℕ} {avP:List ℕ}
   (hZ:sigZ Z=Z) (hQ:qPermOk Q qp=true)
   (hA:avPermOk (avl (PZ Q) (mz Z) (rawL [])) avP=true)
   (hmP:∀ j < (PZ Q).length,(PZ Q).getD j 0&&&mz Z=(PZ Q).getD j 0)
   (hK:K0 ≤ 15) (hBlen:(avl (PZ Q) (mz Z) (rawL [])).length ≤ 15)
   (isBin:Bool) (p:SfcP) :
   let r:=sSS isBin (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
              (pL (Q.map fun e=>16+(K0 - e.2))) p
   r.1=true ->
     r.2.2.1=r.2.1.1/\r.2.2.2.1=r.2.1.2.1/\r.2.2.2.2.1=r.2.1.2.2.1 /\
     (∃ f:ℕ->ℕ,(∀ j < Q.length,f j < 32)/\r.2.1.2.2.2.1=pk Q.length f /\
       r.2.2.2.2.2.1=pk Q.length (fun j=>f (qp.getD j j))) /\
     r.2.2.2.2.2.2.Perm (r.2.1.2.2.2.2.map (permW qp)) /\
     (∀ w ∈ r.2.1.2.2.2.2,WOk (PZ Q) w):=by
 obtain⟨hlen,hqp⟩:=qPermOk_spec hQ;set av:=avl (PZ Q) (mz Z) (rawL []);have hav15:av.length ≤ 15:=hBlen;set B:=pL (Q.map fun e=>16+(K0 - e.2));set ps0:=sfcSelSym av avP p.2.2.2.1;obtain⟨hlen0,hps0⟩:=sfcSelSym_inv hQ hA p.2.2.2.1;have hB_pk:B=pk Q.length (fun j=>16+(K0 - (Q.getD j (0,0)).2)):=by
   dsimp only[B];rw[pL_pk,lLM];refine pk_congr fun j hj=>?_;simp only[lGD,List.getElem?_map,lGE hj];rfl
 have hsum1:sfcSumc1 ps0=sumc (ps0.map Prod.fst):=by
   induction ps0 with|nil=>rfl|cons x t ih=>exact congrArg (Nat.add x.1.c) ih
 have hsum2:sfcSumc2 ps0=sumc (ps0.map Prod.snd):=by
   induction ps0 with|nil=>rfl|cons x t ih=>exact congrArg (Nat.add x.2.c) ih
 have hw1_0:∀ w ∈ ps0.map Prod.fst,WOk (PZ Q) w:=fun w hw=>by
   obtain⟨x,hx,rfl⟩:=lMM.1 hw;exact (hps0 x hx).1
 have hmap2:ps0.map Prod.snd=(ps0.map Prod.fst).map (permW qp):=by
   rw[List.map_map];exact List.map_congr_left fun x hx=>(hps0 x hx).2
 have hw2_0:∀ w ∈ ps0.map Prod.snd,WOk (PZ Q) w:=fun w hw=>by
   rw[hmap2]at hw;obtain⟨x,hx,rfl⟩:=lMM.1 hw;exact permW_WOk hQ (hw1_0 x hx)
 have hlen0':ps0.length ≤ 15:=le_trans hlen0 hav15;have hcnt_le:∀ (v:List W) (j:ℕ),cnt v j ≤ v.length:=fun v j=>by
   induction v with|nil=>simp[cnt]|cons w t ih=>rw[cnt_cons,List.length_cons];have:=fl_le w j;omega
 have hlenP:(PZ Q).length=Q.length:=by simp[PZ]
 have hinit:SymStInv Q qp (true,Nat.sub B (sfcSumc1 ps0),Nat.sub B (sfcSumc2 ps0),ps0):=by
   intro _
   refine⟨⟨fun j=>16+(K0 - (Q.getD j (0,0)).2) - cnt (ps0.map Prod.fst) j,?_,?_,?_⟩,hps0⟩
   · intro j _;dsimp only;omega
   · change B - sfcSumc1 ps0=_
     rw[hB_pk,hsum1,sumc_eq hw1_0,hlenP,pk_sub];intro j _;have:=hcnt_le (ps0.map Prod.fst) j;rw[lLM]at this;omega
   · change B - sfcSumc2 ps0=_
     rw[hB_pk,hsum2,sumc_eq hw2_0,hlenP,pk_sub (fun j _=>by have:=hcnt_le (ps0.map Prod.snd) j;rw[lLM]at this;omega)]
     refine pk_congr fun j hj=>?_;dsimp only
     rw[(hqp j hj).2.2.2,hmap2,cnt_permW (by rw[hlen];exact hj)]
 have hrun:=sfcRunSym_inv hZ hQ hmP isBin p.2.2.2.2 _ hinit;dsimp only[sSS];intro hok;obtain⟨hf,hps⟩:=hrun hok
 refine⟨rfl,rfl,rfl,hf,?_,fun w hw=>?_⟩
 · have hmap_res:(sfcRunSym isBin (mz Z) (pL (Q.map fun _=>16)) (true,Nat.sub B (sfcSumc1 ps0),Nat.sub B (sfcSumc2 ps0),ps0) p.2.2.2.2).2.2.2.map Prod.snd =
       ((sfcRunSym isBin (mz Z) (pL (Q.map fun _=>16)) (true,Nat.sub B (sfcSumc1 ps0),Nat.sub B (sfcSumc2 ps0),ps0) p.2.2.2.2).2.2.2.map Prod.fst).map (permW qp):=by
     rw[List.map_map];exact List.map_congr_left fun x hx=>(hps x hx).2
   rw[← hmap_res];exact sfcSortW_perm _
 · obtain⟨x,hx,rfl⟩:=lMM.1 hw;exact (hps x hx).1
noncomputable section
def sL (L:SfcT) (l m g:ℕ) (fuel:ℕ):ℕ->ℕ->ℕ->List W->Bool :=
 Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->List W->Bool) (fun _ _ _ _=>true)
   (fun _ ih=>sfcW L 0 fun k t z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y=>mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def sL1 (L:SfcT) (l m g K:ℕ) (fuel:ℕ):ℕ->ℕ->ℕ->List W->Bool :=
 Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->List W->Bool) (fun _ _ _ _=>true)
   (fun _ ih=>sfcW L 1 fun k t z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
     Bool.rec (motive:=fun _=>Bool) (mv (sL L l m g K) l m g k t z v y) true
       (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
def sfcOk (Q:List (ℕ × ℕ)) (Z:ℕ) (e:SfcE):Prop :=
 (e.1=0->∀ S:Finset ℕ,StOk (PZ Q) (tz Z) (lz Z) e.2.1 e.2.2.2.1 e.2.2.2.2 S ->
   Cod (RZ [] Z) e.2.2.2.2->∀ k' ≤ e.2.1,¬ Min (RZ [] Z) (mz Z) (tz Z) k' e.2.2.1 S) /\
 (e.1=1->∀ S:Finset ℕ,StOk (PZ Q) (tz Z) (lz Z) e.2.1 e.2.2.2.1 e.2.2.2.2 S ->
   (∀ w ∈ e.2.2.2.2,w.r=RZ [] Z w.s)->∀ k' ≤ e.2.1,Live Z0 (mz Z) (tz Z) k' e.2.2.1 S ->
   (∀ q < k',¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z ∪ (S:Set ℕ))))->False)
def sfcTV (Q:List (ℕ × ℕ)) (Z:ℕ) (L:SfcT):Prop :=
 ∀ T ∈ L,∀ B ∈ T,∀ e ∈ B,sfcOk Q Z e
lemma sfcOk_mirror {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z:ℕ} {e1 e2:SfcE}
   (hZ:sigZ Z=Z) (hQ:qPermOk Q qp=true)
   (ha:e2.1=e1.1) (hk:e2.2.1=e1.2.1) (ht:e2.2.2.1=e1.2.2.1)
   (hf:∃ f:ℕ->ℕ,(∀ j < Q.length,f j < 32)/\e1.2.2.2.1=pk Q.length f/\e2.2.2.2.1=pk Q.length (fun j=>f (qp.getD j j)))
   (hv:e2.2.2.2.2.Perm (e1.2.2.2.2.map (permW qp)))
   (hw1:∀ w ∈ e1.2.2.2.2,WOk (PZ Q) w)
   (h1:sfcOk Q Z e1):sfcOk Q Z e2:=by
 have hRZ_eq:∀ x,RZ [] Z (mapS x)=RZ [] Z x:=mapS_RZ hZ;have hAl_eq:∀ d a b,Al (RZ [] Z) d a b->Al (RZ [] Z) d (mapS a) (mapS b):=fun d a b hal=>by
   unfold Al at hal ⊢;rwa[hRZ_eq,hRZ_eq]
 constructor
 · intro he2 S2 hs2 hcod2 k' hk' hm2
   rw[ha]at he2;rw[hk]at hk' hs2;rw[ht]at hm2;have hs1:=StOk_mapS hZ hQ hf hv hw1 hs2;have hcod1:Cod (RZ [] Z) e1.2.2.2.2:=fun w hw=>by
     have h2:=hcod2 (permW qp w) (hv.mem_iff.2 (lMM.2 ⟨w,hw,rfl⟩));simpa only[permW,hRZ_eq] using h2
   have hm1:Min (RZ [] Z) (mz Z) (tz Z) k' e1.2.2.1 (S2.image mapS):=by
     refine⟨?_,fun q hq hs=>?_⟩
     · have hl:=hm2.1.mapS hAl_eq
       rwa[mapS_mz,mapS_tz,hZ]at hl
     · have hs':=hs.mapS
       rw[mapS_mz,mapS_tz,hZ]at hs'
       refine hm2.2 q hq (hs'.mono le_rfl ?_)
       rintro _ ⟨y,hy|hy,rfl⟩
       · obtain⟨z,hz,rfl⟩:=fMI.1 hy
         exact Or.inl (by rwa[mapS_invol])
       · simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hy
         rcases hy with rfl|rfl
         · exact Or.inr (by simp[mapS_zero])
         · exact Or.inr (by simp[mapS_mz,hZ])
   exact h1.1 he2 (S2.image mapS) hs1 hcod1 k' hk' hm1
 · intro he2 S2 hs2 hcod2 k' hk' hl2 hmW2
   rw[ha]at he2;rw[hk]at hk' hs2;rw[ht]at hl2;have hs1:=StOk_mapS hZ hQ hf hv hw1 hs2;have hcod1:∀ w ∈ e1.2.2.2.2,w.r=RZ [] Z w.s:=fun w hw=>by
     have h2:=hcod2 (permW qp w) (hv.mem_iff.2 (lMM.2 ⟨w,hw,rfl⟩));simpa only[permW,hRZ_eq] using h2
   have hl1:Live Z0 (mz Z) (tz Z) k' e1.2.2.1 (S2.image mapS):=by
     have hl:=hl2.mapS (fun _ _ _ _=>al0 _ _ _);rwa[mapS_mz,mapS_tz,hZ]at hl
   have hmW1:∀ q < k',¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z ∪ ((S2.image mapS:Finset ℕ):Set ℕ))):=by
     intro q hq hs;have hs':=hs.mapS;rw[mapS_mz,mapS_tz,hZ]at hs'
     refine hmW2 q hq (hs'.mono le_rfl ?_)
     rintro _ ⟨y,(hy|hy)|hy,rfl⟩
     · have:=mapS_WZ Z hy;rw[hZ]at this;exact Or.inl (Or.inl this)
     · obtain⟨z,hz,rfl⟩:=fMI.1 hy
       exact Or.inl (Or.inr (by rwa[mapS_invol]))
     · simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hy
       rcases hy with rfl|rfl
       · exact Or.inr (by simp[mapS_zero])
       · exact Or.inr (by simp[mapS_mz,hZ])
   exact h1.2 he2 (S2.image mapS) hs1 hcod1 k' hk' hl1 hmW1
lemma sfcLook_sound {Q:List (ℕ × ℕ)} {Z:ℕ} {L:SfcT}
   (X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z)) (hT:sfcTV Q Z L) :
   ∀ (fuel k t z:ℕ) (v:List W) (S:Finset ℕ),
     sL L (lz Z) (mz Z) (pL (Q.map fun _=>16)) fuel k t z v=false ->
     StOk (PZ Q) (tz Z) (lz Z) k z v S->Cod (RZ [] Z) v->∀ k' ≤ k,¬ Min (RZ [] Z) (mz Z) (tz Z) k' t S:=by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;exact Bool.noConfusion h
 | succ fuel ih =>
   intro k t z v S h hs hcod k' hk hm;change (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (tst (pos t) (lz Z) (Nat.sub (Nat.succ k) t) v (fun y=>mv (sL L (lz Z) (mz Z) (pL (Q.map fun _=>16)) fuel) (lz Z) (mz Z) (pL (Q.map fun _=>16)) k t z v y)) true (Nat.ble v.length 1))
     false (st (sfcKey k z) fun key=>sfcHit (sfcGet (sfcGetT L (Nat.div key 16)) (Nat.mod key 16)) 0 k t z v):Bool)=false at h
   rw[st_eq]at h
   cases hh:sfcHit (sfcGet (sfcGetT L (Nat.div (sfcKey k z) 16)) (Nat.mod (sfcKey k z) 16)) 0 k t z v with
   | true =>
     obtain⟨B,hB,he⟩:=sfcGet_mem _ _ _ (sfcHit_sound hh);obtain⟨T,hT1,hB1⟩:=sfcGetT_mem _ _ _ hB;exact (hT T hT1 B hB1 _ he).1 rfl S hs hcod k' hk hm
   | false =>
     rw[hh]at h;dsimp only at h;rw[bR,pos_eq]at h
     cases h0:Nat.ble v.length 1 with
     | true=>rw[h0]at h;simp at h
     | false =>
       rw[h0,cond_false]at h;have hlen:2 ≤ v.length:=by by_contra hc;rw[Nat.ble_eq_true_of_le (by omega)]at h0;simp at h0
       obtain⟨y,hFy,hyk⟩:=tst_sound X hs hm hk;have hy:=(hFy _).symm.trans h;beta_reduce at hy;exact mv_sound X (RZ_R [] Z) ih hs hcod hlen hy k' hk hm hyk
lemma sfcLook1_sound {Q:List (ℕ × ℕ)} {Z K:ℕ} {L:SfcT}
   (X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z)) (hT:sfcTV Q Z L) :
   ∀ (fuel k t z:ℕ) (v:List W) (S:Finset ℕ),
     sL1 L (lz Z) (mz Z) (pL (Q.map fun _=>16)) K fuel k t z v=false ->
     StOk (PZ Q) (tz Z) (lz Z) k z v S->(∀ w ∈ v,w.r=RZ [] Z w.s) ->
     ∀ k' ≤ k,Live Z0 (mz Z) (tz Z) k' t S ->
     (∀ q < k',¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z ∪ (S:Set ℕ))))->False:=by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;exact Bool.noConfusion h
 | succ fuel ih =>
   intro k t z v S h hs hcod k' hk hl hmW;change (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (tst (pos t) (lz Z) (Nat.sub (Nat.succ k) t) v (fun y =>
       Bool.rec (motive:=fun _=>Bool) (mv (sL L (lz Z) (mz Z) (pL (Q.map fun _=>16)) K) (lz Z) (mz Z) (pL (Q.map fun _=>16)) k t z v y) true
         (node (sL1 L (lz Z) (mz Z) (pL (Q.map fun _=>16)) K fuel (Nat.sub k 1) t) (pos t) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1))
     false (st (sfcKey k z) fun key=>sfcHit (sfcGet (sfcGetT L (Nat.div key 16)) (Nat.mod key 16)) 1 k t z v):Bool)=false at h
   rw[st_eq]at h
   cases hh:sfcHit (sfcGet (sfcGetT L (Nat.div (sfcKey k z) 16)) (Nat.mod (sfcKey k z) 16)) 1 k t z v with
   | true =>
     obtain⟨B,hB,he⟩:=sfcGet_mem _ _ _ (sfcHit_sound hh);obtain⟨T,hT1,hB1⟩:=sfcGetT_mem _ _ _ hB;exact (hT T hT1 B hB1 _ he).2 rfl S hs hcod k' hk hl hmW
   | false =>
     rw[hh]at h;dsimp only at h;rw[bR,pos_eq]at h
     cases h0:Nat.ble v.length 1 with
     | true=>rw[h0]at h;simp at h
     | false =>
       rw[h0,cond_false]at h;have hlen:2 ≤ v.length:=by by_contra hc;rw[Nat.ble_eq_true_of_le (by omega)]at h0;simp at h0
       have hmin:Min Z0 (mz Z) (tz Z) k' t S:=⟨hl,fun q hq hs=>hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩;obtain⟨y,hFy,hyk⟩:=tst_sound X hs hmin hk;have hy:=(hFy _).symm.trans h;beta_reduce at hy;obtain⟨hy1,hy2⟩:=or_false' X hy;have hmW':∀ q < k',¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) ({x|RZ [] Z x≠0} ∪ (S:Set ℕ))):=by rwa[RZ_set]
       rcases front (RZ_R2 [] Z) hl hmW' with hlR|⟨k0,d,a,b,S1,rfl,ha',hb',hb,hl1⟩
       · exact mv_sound X (RZ_R [] Z) (sfcLook_sound X hT K) hs (fun w hw=>Or.inr (hcod w hw)) hlen hy2 k' hk ⟨hlR,hmin.2⟩ (hyk.imp id fun⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
       · obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
         obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨wb,hwb,rfl⟩:=hs.rep.mem.1 hb.sub.2.1;obtain⟨z',r,hf,hst,hmem⟩:=node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hs.rep.card hmin hk hb hl1 hyk) hb hl1 (fun h xs hp a c ha hc hax hcy hxs=>by
           subst hxs;rw[hs.rep.inj ha hwa hax,hs.rep.inj hc hwb hcy];exact pairs_any hp (fs_mem (List.mem_map_of_mem hwa) (by change wa.r≠0;rw[hcod wa hwa];exact ha'))
             (fs_mem (List.mem_map_of_mem hwb) (by change wb.r≠0;rw[hcod wb hwb];exact hb')) (fun e=>hb.1 (congrArg L_meta_59437.X.s e))) hy1
         have hfr:RZ [] Z (op d wa.s wb.s)=0:=by
           by_contra hne
           refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx=>?_)
           have hx':=hb.sub.2.2 hx;simp only[Finset.mem_insert]at hx'
           rcases hx' with rfl|hx'
           · exact Or.inl (Or.inl (by rw[← RZ_set];exact hne))
           · exact Or.inl (Or.inr hx')
         refine ih _ _ _ _ _ hf hst (fun w hw=>?_) k0 (by simpa using hk) hl1 (fun q hq hs'=>?_)
         · rcases hmem w hw with ⟨e1,e2⟩|h
           · rw[e1,e2,hfr]
           · exact hcod w h
         · refine hmW (q+1) (by omega) (.bi (d:=d) (a:=wa.s) (b:=wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
           rintro x ((hx|hx)|hx)
           · exact Or.inr (Or.inl (Or.inl hx))
           · have hx':=hb.sub.2.2 hx;simp only[Finset.mem_insert]at hx'
             rcases hx' with rfl|hx'
             · exact Or.inl rfl
             · exact Or.inr (Or.inl (Or.inr hx'))
           · exact Or.inr (Or.inr hx)
def sfcOne (L:SfcT) (l m g K:ℕ) (e:SfcE):Bool :=
 Bool.rec (motive:=fun _=>Bool) (sL1 L l m g K (Nat.succ e.2.1) e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)
   (sL L l m g (Nat.succ e.2.1) e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) (Nat.beq e.1 0)
def sfcAnyP (L:SfcT) (av:List W) (avP:List ℕ) (m g B l K:ℕ) (P:List (SfcP)):Bool :=
 List.rec (motive:=fun _=>Bool) false
   (fun p _ ih =>
     (fun r=>Bool.rec (motive:=fun _=>Bool) true
       (Bool.rec (motive:=fun _=>Bool) ih true (sfcOne L l m g K r.2.1)) r.1)
     (sSS false av avP m g B p)) P
def sBV (Q:List (ℕ × ℕ)) (Z K:ℕ) (avP:List ℕ) (b:ℕ × List ℕ):Prop :=
 ∀ p ∈ sDc b.1 b.2,
   let r:=sSS false (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
              (pL (Q.map fun e=>16+(K - e.2))) p
   r.1=true->sfcOk Q Z r.2.1/\sfcOk Q Z r.2.2
lemma sfcAdd_tv {Q:List (ℕ × ℕ)} {Z K:ℕ} {avP:List ℕ} (P:List (SfcP)) :
   ∀ L0,sfcTV Q Z L0 ->
     (∀ p ∈ P,
       let r:=sSS false (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
         (pL (Q.map fun e=>16+(K - e.2))) p
       r.1=true->sfcOk Q Z r.2.1/\sfcOk Q Z r.2.2) ->
     sfcTV Q Z (sfcAdd false (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
       (pL (Q.map fun e=>16+(K - e.2))) L0 P):=by
 induction P with
 | nil=>intro L0 hL _;exact hL
 | cons p P ih =>
   intro L0 hL hP;have hp:=hP p List.mem_cons_self;have hP':=fun p' hp'=>hP p' (List.mem_cons_of_mem _ hp');change sfcTV Q Z (Bool.rec (motive:=fun _=>SfcT) _ _ (sSS false _ _ _ _ _ p).1)
   cases hr:(sSS false (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
       (pL (Q.map fun e=>16+(K - e.2))) p).1 with
   | false=>exact ih L0 hL hP'
   | true =>
     obtain⟨h1,h2⟩:=hp hr;exact ih _ (sfcPut2_pres h2 _ _ (sfcPut2_pres h1 _ _ hL)) hP'
lemma sfcTab_tv {Q:List (ℕ × ℕ)} {Z K:ℕ} {avP:List ℕ} :
   ∀ bs:List (ℕ × List ℕ),(∀ b ∈ bs,sBV Q Z K avP b) ->
   sfcTV Q Z (sfcTab false (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
     (pL (Q.map fun e=>16+(K - e.2))) bs):=by
 intro bs
 induction bs with
 | nil=>intro _;exact sfcE0_pres
 | cons b bs ih =>
   intro h;exact sfcAdd_tv (sDc b.1 b.2) _ (ih fun b' hb'=>h b' (List.mem_cons_of_mem _ hb')) (h b List.mem_cons_self)
def sfcAllB (bs:List (ℕ × List ℕ)) (Q:List (ℕ × ℕ)) (Z K:ℕ) (avP:List ℕ) (b:ℕ × List ℕ):Bool :=
 st (lz Z) fun l=>st (mz Z) fun m=>st (pL (Q.map fun _=>16)) fun g =>
 st (pL (Q.map fun e=>16+(K - e.2))) fun B =>
 frc (avl (PZ Q) m (rawL [])) fun av =>
   sfcTabF false av avP m g B bs fun L=>sfcAnyP L av avP m g B l K (sDc b.1 b.2)
lemma mkCtx {Q:List (ℕ × ℕ)} {Z:ℕ} (hp:pOk Z Q=true) :
   Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z):=by
 simp only[pOk,bAT,Bool.not_eq_true',lAE]at hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=fun h e=>by rw[e,Nat.beq_refl]at h;simp at h
 have hPlen:(PZ Q).length=Q.length:=by simp[PZ]
 refine⟨fun i hi=>lz_lg Z i hi,fun j hj=>?_,?_⟩
 · rw[hPlen]at hj
   have he:Q.getD j (0,0) ∈ Q:=by simp[lGD,lGE hj]
   have hP:(PZ Q).getD j 0=mz (Q.getD j (0,0)).1:=by simp[PZ,lGD,List.getElem?_map,lGE hj]
   obtain⟨⟨a,b⟩,c⟩:=hp.2 _ he;have ha:=Nat.eq_of_beq_eq_true a;rw[hP,tz_sub ha];exact⟨ha,nb b,nb c⟩
 · rw[pL_pk,lLM,hPlen];refine pk_congr fun j hj=>?_
   rw[lGD,List.getElem?_map,lGE hj];rfl
lemma sAV {bs:List (ℕ × List ℕ)} {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z K:ℕ} {avP:List ℕ} {b:ℕ × List ℕ}
   (X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z))
   (hZ:sigZ Z=Z) (hQ:qPermOk Q qp=true)
   (hA:avPermOk (avl (PZ Q) (mz Z) (rawL [])) avP=true)
   (hK:K ≤ 15) (hBlen:(avl (PZ Q) (mz Z) (rawL [])).length ≤ 15)
   (hT:∀ b' ∈ bs,sBV Q Z K avP b')
   (h:sfcAllB bs Q Z K avP b=false):sBV Q Z K avP b:=by
 simp only[sfcAllB,st_eq,frc_eq,sfcTabF_eq]at h;have hTV:=sfcTab_tv bs hT;have hmP:∀ j < (PZ Q).length,(PZ Q).getD j 0&&&mz Z=(PZ Q).getD j 0:=fun j hj=>(X.hP j hj).1;set L:=sfcTab false (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
   (pL (Q.map fun e=>16+(K - e.2))) bs
 intro p hp;dsimp only;intro hok;have hone:sfcOne L (lz Z) (mz Z) (pL (Q.map fun _=>16)) K
     (sSS false (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
       (pL (Q.map fun e=>16+(K - e.2))) p).2.1=false:=by
   generalize sDc b.1 b.2=P at hp h
   induction P with
   | nil=>exact absurd hp lNM
   | cons a P ih =>
     change (Bool.rec (motive:=fun _=>Bool) true
       (Bool.rec (motive:=fun _=>Bool) (sfcAnyP L _ _ _ _ _ _ _ P) true
         (sfcOne L _ _ _ _ (sSS false _ _ _ _ _ a).2.1)) (sSS false _ _ _ _ _ a).1:Bool)=false at h
     cases ha1:(sSS false _ _ _ _ _ a).1 with
     | false=>rw[ha1]at h;exact Bool.noConfusion h
     | true =>
       rw[ha1]at h;dsimp only at h
       cases ha2:sfcOne L _ _ _ _ (sSS false _ _ _ _ _ a).2.1 with
       | true=>rw[ha2]at h;exact Bool.noConfusion h
       | false =>
         rw[ha2]at h;dsimp only at h
         rcases lMC.1 hp with rfl|hp'
         · exact ha2
         · exact ih hp' h
 set r:=sSS false (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
   (pL (Q.map fun e=>16+(K - e.2))) p
 have h1:sfcOk Q Z r.2.1:=by
   unfold sfcOne at hone
   constructor
   · intro ha0 S hs hcod k' hk' hm
     rw[ha0]at hone;exact sfcLook_sound X hTV _ _ _ _ _ S hone hs hcod k' hk' hm
   · intro ha1 S hs hcod k' hk' hl hmW
     rw[ha1]at hone;exact sfcLook1_sound X hTV _ _ _ _ _ S hone hs hcod k' hk' hl hmW
 obtain⟨e1,e2,e3,hf,hv,hw1⟩:=sfcStSym_mirror hZ hQ hA hmP hK hBlen false p hok;exact⟨h1,sfcOk_mirror hZ hQ e1 e2 e3 hf hv hw1 h1⟩
lemma sBn {Q:List (ℕ × ℕ)} {Z K:ℕ} {avP:List ℕ} :
   ∀ b ∈ ([]:List (ℕ × List ℕ)),sBV Q Z K avP b:=fun _ h=>absurd h lNM
lemma sBc {Q:List (ℕ × ℕ)} {Z K:ℕ} {avP:List ℕ} {b:ℕ × List ℕ} {bs:List (ℕ × List ℕ)}
   (h:sBV Q Z K avP b) (hs:∀ b' ∈ bs,sBV Q Z K avP b') :
   ∀ b' ∈ b :: bs,sBV Q Z K avP b':=fun b' hb'=>(lMC.1 hb').elim (fun e=>e ▸ h) (hs b')
def notsSym (allow:List ℕ) (f:ℕ->ℕ->List W->Bool) (m g e n z:ℕ) (v r:List W):Bool :=
 List.rec (motive:=fun _=>Bool) false
   (fun a _ ih=>Bool.rec (motive:=fun _=>Bool) ih true
     (Bool.rec (motive:=fun _=>Bool) false
       (st (Nat.xor a.s m) fun s=>st (Nat.sub z a.c) fun z =>
         ins ⟨s,a.b,a.a,a.c,0⟩ v fun v =>
           Bool.rec (motive:=fun _=>Bool)
             (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (fun h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))
             true
             (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))
       (allow.any (Nat.beq a.s)))) r
lemma notsSym_eq_nots (allow:List ℕ) (f:ℕ->ℕ->List W->Bool) (m g e n z:ℕ) (v r:List W) :
   notsSym allow f m g e n z v r=nots f m g e n z 0 v (r.filter (fun a=>allow.any (Nat.beq a.s))):=by
 induction r with
 | nil=>rfl
 | cons a r ih =>
   change Bool.rec (motive:=fun _=>Bool) (notsSym allow f m g e n z v r) true _=_;simp only[List.filter_cons]
   cases ha:allow.any (Nat.beq a.s) with
   | false =>
     simp only[ha,Bool.false_eq_true,↓reduceIte];exact ih
   | true =>
     simp only[ha,↓reduceIte];change Bool.rec (motive:=fun _=>Bool) (notsSym allow f m g e n z v r) true _ =
       Bool.rec (motive:=fun _=>Bool) (nots f m g e n z 0 v (r.filter (fun a=>allow.any (Nat.beq a.s)))) true
         (Bool.rec (motive:=fun _=>Bool) _ false (Nat.beq (Nat.succ a.s) 0))
     rw[ih];rfl
def sfcTopSym (L:SfcT) (allow:List ℕ) (l m g K H ph k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool)
   (tst (pos t) l (Nat.sub (Nat.succ k) t) v fun y =>
     Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) false
         (prd t fun s=>notsSym allow (fun q z1 v1 =>
           cv (pos s) l v1 (tst (pos s) l (Nat.sub k s) v1 fun y1 =>
             node (sL L l m g K (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y1) v1.length z1 v1 (pairsP q)))
           m g (Nat.sub (Nat.sub k s) y) v.length z v v) (Nat.beq ph 1))
       true
       (node (sL1 L l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs=>pairsC H h (fs xs))))
   true (Nat.ble v.length 1)
def sfcStartSym (L:SfcT) (allow:List ℕ) (l m g B K t H ph:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) false
   (child (fun z r=>sfcTopSym L allow l m g K H ph K t z r) g (fun h=>h v) (Nat.sub B (sumc v)))
   (Nat.ble v.length (Nat.sub (Nat.succ K) t))
def sCB (bs:List (ℕ × List ℕ)) (Q:List (ℕ × ℕ)) (Z K t H ph:ℕ) (avP allowIdx:List ℕ):Bool :=
 st (lz Z) fun l=>st (mz Z) fun m=>st (pL (Q.map fun _=>16)) fun g =>
 st (pL (Q.map fun e=>16+(K - e.2))) fun B =>
 frc (avl (PZ Q) m (rawL [])) fun av =>
   sfcTabF false av avP m g B bs fun L =>
     let allow:=allowIdx.map (fun i=>(sNW av i).s)
     anySub (pos t) l av 0 (fun r=>sfcStartSym L allow l m g B K t H ph r)
def mSymFull (av:List W) (avP:List ℕ) (M:List (ℕ × ℕ)):Bool :=
 (List.range av.length).all (fun i =>
   (List.range av.length).all (fun j =>
     Nat.beq i j ||
     let s1:=(sNW av i).s;let s2:=(sNW av j).s
     let t1:=(sNW av (avP.getD i i)).s;let t2:=(sNW av (avP.getD j j)).s
     M.any (fun p=>hb p.1 (Nat.add s1 s2)||hb p.1 (Nat.add t1 t2))))
def notSymFull (av:List W) (avP allowIdx:List ℕ) (M:List (ℕ × ℕ)):Bool :=
 M.any (fun p=>Nat.beq p.2 1) &&
 (List.range av.length).all (fun i =>
   allowIdx.any (Nat.beq i)||allowIdx.any (Nat.beq (avP.getD i i)))
lemma sfc_imp_t {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z L t:ℕ} {avP allowIdx:List ℕ}
   {bs:List (ℕ × List ℕ)} {M:List (ℕ × ℕ)}
   (ht:t ≤ 1) (hp:pOk Z Q=true) (hL:L ≤ 16) (hZ:sigZ Z=Z)
   (hQ:qPermOk Q qp=true) (hA:avPermOk (avl (PZ Q) (mz Z) (rawL [])) avP=true)
   (hI:∀ e ∈ Q,Imp [] e.1 e.2)
   (hB:∀ b ∈ bs,sBV Q Z (L - 1) avP b)
   (hMne:M≠[]) (hM:mSymFull (avl (PZ Q) (mz Z) (rawL [])) avP M=true)
   (hN:t=0\/notSymFull (avl (PZ Q) (mz Z) (rawL [])) avP allowIdx M=true)
   (hchk:∀ p ∈ M,sCB bs Q Z (L - 1) t p.1 p.2 avP allowIdx=false) :
   ∀ k < L,∀ S:Finset ℕ,(S:Set ℕ) ⊆ WZ [] Z ->
     Live Z0 (mz Z) (tz Z) k t S->(∀ q < k,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z)))->False:=by
 intro k hkL S hSW hl lower
 classical
 simp only[pOk,bAT,Bool.not_eq_true',lAE]at hp;obtain⟨⟨hp0,hp1⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=fun h e=>by rw[e,Nat.beq_refl]at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,Nat.and_assoc,Nat.and_self]
 have hproj:∀ e ∈ Q,mz e.1&&&mz Z=mz e.1/\tz e.1≠0/\tz e.1≠mz e.1:=fun e he=>by
   obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
 set av:=avl (PZ Q) (mz Z) (rawL []);set Ltab:=sfcTab false av avP (mz Z) (pL (Q.map fun _=>16))
   (pL (Q.map fun e=>16+(L - 1 - e.2))) bs
 set allow:=allowIdx.map (fun i=>(sNW av i).s);have hTV:sfcTV Q Z Ltab:=sfcTab_tv bs hB;obtain⟨a1,a2,a3⟩:=avl_spec (PZ Q) (mz Z) (rawL []);have hPlen:(PZ Q).length=Q.length:=by simp[PZ]
 have hPget:∀ j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1/\Q.getD j (0,L - 1) ∈ Q:=fun j hj=>by
   rw[hPlen]at hj;simp[PZ,lGD,List.getElem?_map,lGE hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z):=by
   refine⟨fun i hi=>lz_lg Z i hi,fun j hj=>?_,?_⟩
   · obtain⟨e1,e2⟩:=hPget j hj;have h3:=hproj _ e2;rw[e1,tz_sub h3.1];exact h3
   · rw[pL_pk,lLM,hPlen];refine pk_congr fun j hj=>?_
     rw[lGD,List.getElem?_map,lGE hj];rfl
 have mk_setup:∀ (S':Finset ℕ),(S':Set ℕ) ⊆ WZ [] Z->Live Z0 (mz Z) (tz Z) k t S' ->
     ∃ v':List W,v'.Sublist av/\2 ≤ v'.length /\
       StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v' S' /\
       (∀ w ∈ v',w.r=RZ [] Z w.s) /\
       ∀ p ∈ M,sfcTopSym Ltab allow (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t
         (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v'=false:=by
   intro S' hSW' hl';have hm':Min Z0 (mz Z) (tz Z) k t S':=⟨hl',fun j hj hs=>lower j hj (hs.mono le_rfl (C_mono hSW'))⟩;have hbd':∀ x ∈ S',x&&&mz Z=x:=fun x hx=>by
     obtain⟨w,_,rfl⟩:=hSW' hx;rw[Nat.and_assoc,Nat.and_self]
   obtain⟨h0,h1⟩:=hm'.proper hT (nb hp0) (nb hp1) hbd';have hno':∀ e ∈ Q,∀ q < e.2,¬ Sol Z0 (mz e.1) (tz Z&&&mz e.1) q (C (mz e.1) (Im (mz e.1) S')):=fun e he q hq hs=>by
     have h3:=(hproj e he).1;rw[tz_sub h3]at hs;exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW')))
   set v':=av.filter (fun w=>decide (w.s ∈ S')) with hv';have hsub:v'.Sublist av:=List.filter_sublist;have hnd:(v'.map W.s).Nodup:=by
     rw[List.Nodup,List.pairwise_map];exact (a1.sublist hsub).imp fun h=>Nat.ne_of_gt h
   have hrep:Rep v' S':=by
     refine⟨hnd,Finset.ext fun x=>?_⟩
     rw[lMT,lMM]
     constructor
     · rintro⟨w,hw,rfl⟩;rw[hv',lMF]at hw;simpa using hw.2
     · intro hx;obtain⟨w,hw,rfl⟩:=hSW' hx
       obtain⟨w',hw',e⟩:=a3 w hw (fun e=>h0 (e ▸ hx)) (fun e=>h1 (e ▸ hx));exact⟨w',by rw[hv',lMF];exact⟨hw',by simpa[e] using hx⟩,e⟩
   have hwok:∀ w ∈ v',WOk (PZ Q) w:=fun w hw=>by obtain⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact mkW_ok _ _
   have hcod:∀ w ∈ v',w.r=RZ [] Z w.s:=fun w hw=>by
     obtain⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);change 3=RZ [] Z (x&&&mz Z);rw[RZ,if_pos ⟨x,hx,rfl⟩]
   have hgood:∀ w ∈ v',Good (lz Z) w.s:=fun w hw=>by
     obtain⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact wire_good (rawL_sub (by simp) hx) Z
   have hcl:Cl (PZ Q) (tz Z) (L - 1) (fun j=>L - 1 - (Q.getD j (0,L - 1)).2) S':=by
     intro j hj q hq;change q+(L - 1 - (Q.getD j (0,L - 1)).2) < L - 1 at hq;obtain⟨e1,e2⟩:=hPget j hj;rw[e1];exact hno' _ e2 q (by omega)
   have hcnt':∀ j < (PZ Q).length,cnt v' j ≤ L - 1 - (Q.getD j (0,L - 1)).2:=by
     have htk:=hm'.size.2
     have:=cnt_le X hrep hwok hcl hm' (by omega)
     intro j hj;exact this j hj
   have hz_eq:pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v' =
       pk (PZ Q).length (fun j=>16+(L - 1 - (Q.getD j (0,L - 1)).2) - cnt v' j):=by
     rw[sumc_eq hwok,pk16,pk_sub];intro j hj;have:=hcnt' j hj;omega
   have hst:StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v' S' :=
     ⟨hrep,hwok,hgood,_,fun j _=>by omega,hcl,hz_eq⟩
   have hcov:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true\/(cov (pos t) (lz Z) v').testBit i=true:=by
     intro i hli;right;rw[cov_bit];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=lz_lg Z i hli;obtain⟨w,hw,hs⟩:=hl'.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=hrep.mem.1 hw;exact⟨w',hw',by rw[sp_bit,hli,pos_eq,hs];rfl⟩
   have htop:∀ p ∈ M,sfcTopSym Ltab allow (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t
       (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v'=false:=by
     intro p hpM;have hc:=hchk p hpM;simp only[sCB,st_eq,frc_eq,sfcTabF_eq]at hc;have hst0:=anySub_false (by simp) hc v' hsub hcov;change (Bool.rec (motive:=fun _=>Bool) false
       (child (fun z r=>sfcTopSym Ltab allow (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t z r)
         (pL (Q.map fun _=>16)) (fun h=>h v') (Nat.sub (pL (Q.map fun e=>16+(L - 1 - e.2))) (sumc v')))
       (Nat.ble v'.length (Nat.sub (Nat.succ (L - 1)) t)):Bool)=false at hst0
     have hble:Nat.ble v'.length (Nat.sub (Nat.succ (L - 1)) t)=true :=
       Nat.ble_eq_true_of_le (by change v'.length ≤ L - 1+1 - t;have:=hm'.size;have:=hrep.card;omega)
     rw[hble]at hst0;dsimp only at hst0;have hguard:(pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v')&&&pL (Q.map fun _=>16)=pL (Q.map fun _=>16):=by
       rw[hz_eq,X.hg];exact pk_guard fun j hj=>by have:=hcnt' j hj;omega
     unfold child at hst0;rw[st_eq]at hst0;change Bool.rec (motive:=fun _=>Bool) false _ (Nat.beq _ _)=false at hst0;have hgb:Nat.beq (Nat.land (Nat.sub (pL (Q.map fun e=>16+(L - 1 - e.2))) (sumc v')) (pL (Q.map fun _=>16))) (pL (Q.map fun _=>16))=true:=by
       simp only[nBE,nl];exact hguard
     rw[hgb]at hst0;exact hst0
   have hlen2:2 ≤ v'.length:=by
     obtain⟨p0,hp0⟩:=List.exists_mem_of_ne_nil M hMne;have ht0:=htop p0 hp0;unfold sfcTopSym at ht0
     cases hbl:Nat.ble v'.length 1 with
     | true=>rw[hbl]at ht0;exact Bool.noConfusion ht0
     | false=>by_contra hc;rw[Nat.ble_eq_true_of_le (by omega)]at hbl;simp at hbl
   exact⟨v',hsub,hlen2,hst,hcod,htop⟩
 have elim_bi:∀ {S':Finset ℕ} {v':List W} {k0:ℕ} {d:Bool} {a b:ℕ} {S1:Finset ℕ} {p:ℕ × ℕ},
     k=k0+1 ->
     StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v' S' ->
     (∀ w ∈ v',w.r=RZ [] Z w.s)->2 ≤ v'.length ->
     Live Z0 (mz Z) (tz Z) k t S'->(S':Set ℕ) ⊆ WZ [] Z ->
     Bi Z0 d a b S' S1->Live Z0 (mz Z) (tz Z) k0 t S1 ->
     hb p.1 (a+b)=true ->
     sfcTopSym Ltab allow (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t
       (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v'=false->False:=by
   intro S' v' k0 d a b S1 p hk0 hst hcod hlen hl' hSW' hb' hl1 hpb htop;subst hk0;have hmW':∀ q < k0+1,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z ∪ (S':Set ℕ))):=fun q hq hs =>
     lower q hq (hs.mono le_rfl (C_mono (Set.union_subset Set.Subset.rfl hSW')))
   have hmin':Min Z0 (mz Z) (tz Z) (k0+1) t S':=⟨hl',fun q hq hs=>lower q hq (hs.mono le_rfl (C_mono hSW'))⟩;have hbl:Nat.ble v'.length 1=false:=by
     cases h:Nat.ble v'.length 1 with|false=>rfl|true=>have:=Nat.le_of_ble_eq_true h;omega
   unfold sfcTopSym at htop;rw[hbl]at htop;dsimp only at htop;rw[pos_eq]at htop;obtain⟨y,hFy,hyk⟩:=tst_sound X hst hmin' (by omega);have hy:=(hFy _).symm.trans htop;beta_reduce at hy;have hy1:=(or_false' X hy).1;obtain⟨K0,hK0⟩:∃ j,L - 1=j+1:=⟨L - 2,by omega⟩;obtain⟨wa,hwa,rfl⟩:=hst.rep.mem.1 hb'.sub.1;obtain⟨wb,hwb,rfl⟩:=hst.rep.mem.1 hb'.sub.2.1;have har:wa.r≠0:=by rw[hcod wa hwa,RZ,if_pos (hSW' hb'.sub.1)];decide
   have hbr:wb.r≠0:=by rw[hcod wb hwb,RZ,if_pos (hSW' hb'.sub.2.1)];decide
   have hstK:StOk (PZ Q) (tz Z) (lz Z) (K0+1) (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v' S':=by
     rw[← hK0];exact hst
   have hy1':node (sL1 Ltab (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) (L - 1) K0 t) (pos' t) (lz Z) (mz Z)
       (pL (Q.map fun _=>16)) (K0+1 - t - y) v'.length (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v'
       (fun h xs=>pairsC p.1 h (fs xs))=false:=by
     rw[← hK0];simpa[show L - 1 - 1=K0 by omega] using hy1
   obtain⟨z',r,hf,hst1,hmem⟩:=node_bi X hstK hmin' (by omega) rfl rfl
     (NK.sizeB hst.rep.card hmin' (by omega) hb' hl1 (by rw[← hK0];exact hyk)) hb' hl1 (fun h xs hp a c ha hc hax hcy hxs=>by
       subst hxs;rw[hst.rep.inj ha hwa hax,hst.rep.inj hc hwb hcy];have hpw:=pairsC_false hp;have hsym:Std.Symm (fun x y:L_meta_59437.X=>hb p.1 (x.s+y.s)=true->(h x y=false\/h y x=false)) :=
         ⟨fun x y h' e=>(h' (by rw[Nat.add_comm];exact e)).symm⟩
       exact (hpw.imp (S:=fun x y=>hb p.1 (x.s+y.s)=true->(h x y=false\/h y x=false)) fun h' e=>Or.inl (h' e)).forall
         (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwb) hbr)
         (fun e=>hb'.1 (congrArg L_meta_59437.X.s e)) hpb) hy1'
   have hfr:RZ [] Z (op d wa.s wb.s)=0:=by
     by_contra hne
     refine hmW' k0 (by omega) (hl1.sol.mono le_rfl fun x hx=>?_)
     have hx':=hb'.sub.2.2 hx;simp only[Finset.mem_insert]at hx'
     rcases hx' with rfl|hx'
     · exact Or.inl (Or.inl (by rw[← RZ_set];exact hne))
     · exact Or.inl (Or.inr hx')
   refine sfcLook1_sound X hTV (L - 1) K0 t z' r S1 hf hst1
     (fun w hw=>?_) k0 (by omega) hl1 (fun q hq hs'=>?_)
   · rcases hmem w hw with ⟨e1,e2⟩|h;rw[e1,e2,hfr];exact hcod w h
   · refine hmW' (q+1) (by omega) (.bi (d:=d) (a:=wa.s) (b:=wb.s) (Or.inl (Or.inr hb'.sub.1)) (Or.inl (Or.inr hb'.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
     rintro x ((hx|hx)|hx)
     · exact Or.inr (Or.inl (Or.inl hx))
     · have hx':=hb'.sub.2.2 hx;simp only[Finset.mem_insert]at hx'
       rcases hx' with rfl|hx';exact Or.inl rfl;exact Or.inr (Or.inl (Or.inr hx'))
     · exact Or.inr (Or.inr hx)
 have elim_not:∀ {S':Finset ℕ} {v':List W} {k0:ℕ} {a c:ℕ} {d:Bool} {S1 S2:Finset ℕ} {p0:ℕ × ℕ},
     k=k0+2->t=1 ->
     StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v' S' ->
     (∀ w ∈ v',w.r=RZ [] Z w.s)->2 ≤ v'.length ->
     Min (RZ [] Z) (mz Z) (tz Z) k t S'->(S':Set ℕ) ⊆ WZ [] Z ->
     Un (mz Z) a S' S1->Bi (RZ [] Z) d (a^^^mz Z) c S1 S2->Live (RZ [] Z) (mz Z) (tz Z) k0 0 S2 ->
     allow.any (Nat.beq a)=true->p0.2=1 ->
     sfcTopSym Ltab allow (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p0.1 p0.2 (L - 1) t
       (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v'=false->False:=by
   intro S' v' k0 a c d S1 S2 p0 hk0 ht1 hst hcod hlen hm' hSW' hu hb' hl2 hall hp02 htop;subst hk0 ht1;have hbl:Nat.ble v'.length 1=false:=by
     cases h:Nat.ble v'.length 1 with|false=>rfl|true=>have:=Nat.le_of_ble_eq_true h;omega
   unfold sfcTopSym at htop;rw[hbl]at htop;dsimp only at htop;rw[pos_eq]at htop;obtain⟨y,hFy,hyk⟩:=tst_sound X hst hm' (by omega);have hy:=(hFy _).symm.trans htop;beta_reduce at hy;have hy2:=(or_false' X hy).2;have hp02b:Nat.beq p0.2 1=true:=by simp[nBE,hp02]
   rw[bR,hp02b,cond_true]at hy2;change notsSym allow _ (mz Z) (pL (Q.map fun _=>16)) (L - 1 - 0 - y) v'.length _ v' v'=false at hy2;rw[notsSym_eq_nots]at hy2;have hl1:=hb'.live hl2;obtain⟨wa,hwa,rfl⟩:=hst.rep.mem.1 hu.sub.1;have hwa_f:wa ∈ v'.filter (fun w=>allow.any (Nat.beq w.s)):=lMF.2 ⟨hwa,hall⟩;obtain⟨K0,hK0⟩:∃ j,L - 1=j+2:=⟨L - 3,by omega⟩;have hstK:StOk (PZ Q) (tz Z) (lz Z) (K0+2) (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') v' S':=by
     rw[← hK0];exact hst
   have hy2':nots (fun q z1 v1=>cv (pos 0) (lz Z) v1 (tst (pos 0) (lz Z) (K0+2 - 0) v1 fun y1 =>
       node (sL Ltab (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) (K0+2 - 2) 0) (pos 0) (lz Z) (mz Z)
         (pL (Q.map fun _=>16)) (K0+2 - 1 - 0 - y1) v1.length z1 v1 (pairsP q)))
       (mz Z) (pL (Q.map fun _=>16)) (K0+2 - 0 - y) v'.length (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v') 0 v'
       (v'.filter (fun w=>allow.any (Nat.beq w.s)))=false:=by
     rw[← hK0];exact hy2
   have hm'1:Min (RZ [] Z) (mz Z) (tz Z) (k0+2) 1 S':=hm';have hyk1:y=0\/(y=1/\v'.length+1=K0+2/\NK (RZ [] Z) (mz Z) (tz Z) (k0+2) 1 S'):=by
     rw[← hK0];exact hyk
   obtain⟨z1,r1,hf1,hst1,hmem1⟩:=nots_sound X (k:=K0+1) hstK hm'1 (by omega) rfl
     (NK.sizeU hst.rep.card hm'1 (by omega) hu hl1 hyk1) hu hl1 hwa (by omega) hwa_f hy2'
   have hm1:=hu.min hl1 hm'1.2;have hf1:=cv_ok X hst1 hl1 hf1;obtain⟨y1,hF1,hy1⟩:=tst_sound X hst1 hm1 (by omega);have hf1:=(hF1 _).symm.trans hf1;beta_reduce at hf1;obtain⟨z',r,hf,hst2,hmem2⟩:=node_bi X hst1 hm1 (by omega) rfl (by omega)
     (NK.sizeB hst1.rep.card hm1 (by omega) hb' hl2 hy1) hb' hl2 (fun h xs hp a c ha hc hax hcy hxs=>by
       subst hxs;exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e=>hb'.1 (by rw[← hcy,← e];rfl)))) hf1
   have hcod1:Cod (RZ [] Z) r1:=fun w hw=>by
     rcases hmem1 w hw with h|h;exact Or.inl (by rw[h];rfl);exact Or.inr (hcod w h)
   have hcod2:Cod (RZ [] Z) r:=fun w hw=>by
     rcases hmem2 w hw with ⟨_,h⟩|h;exact Or.inl h;exact hcod1 w h
   exact sfcLook_sound X hTV (L - 1) K0 0 z' r S2 hf hst2 hcod2 k0 (by omega) (hb'.min hl2 hm1.2)
 have hSW2:((S.image mapS:Finset ℕ):Set ℕ) ⊆ WZ [] Z:=by
   intro x hx;obtain⟨y,hy,rfl⟩:=fMI.1 hx
   have:=mapS_WZ Z (hSW hy);rwa[hZ]at this
 have hl2:Live Z0 (mz Z) (tz Z) k t (S.image mapS):=by
   have:=hl.mapS (fun _ _ _ _=>al0 _ _ _);rwa[mapS_mz,mapS_tz,hZ]at this
 obtain⟨v1,hsub1,hlen1,hst1,hcod1,htop1⟩:=mk_setup S hSW hl;obtain⟨v2,hsub2,hlen2,hst2,hcod2,htop2⟩:=mk_setup (S.image mapS) hSW2 hl2;have hmW:∀ q < k,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) ({x|RZ [] Z x≠0} ∪ (S:Set ℕ))):=by
   rw[RZ_set];exact fun q hq hs=>lower q hq (hs.mono le_rfl (C_mono (Set.union_subset Set.Subset.rfl hSW)))
 obtain⟨_,hA2⟩:=avPermOk_spec hQ hA
 rcases front (RZ_R2 [] Z) hl hmW with hlR|⟨k0,d,a,b,S1,hk0,_,_,hb',hl1⟩
 · have hmR:Min (RZ [] Z) (mz Z) (tz Z) k t S:=⟨hlR,fun q hq hs=>lower q hq (hs.mono le_rfl (C_mono hSW))⟩
   rcases first_move k t S hmR (by rw[hst1.rep.card];exact hlen1) with
     ⟨k0,d,a,b,S1,_,hb',_⟩|⟨k0,t0,a,d,c,S1,S2,hk0,ht0,hu,hb',hl2'⟩|⟨_,t0,_,_,_,_,_,_,_,ht0,_,_,_,_,_⟩
   · have ha3:RZ [] Z a≠0:=by rw[RZ,if_pos (hSW hb'.sub.1)];decide
     have hb3:RZ [] Z b≠0:=by rw[RZ,if_pos (hSW hb'.sub.2.1)];decide
     obtain⟨_,_,_,_,hal⟩:=hb';exact RZ_R [] Z d a b ha3 hb3 hal
   · have ht1:t=1:=by omega
     have ht00:t0=0:=by omega
     subst ht00
     rcases hN with ht0'|hNf
     · omega
     simp only[notSymFull,bAT,lAN,nBE,lAE,lMR,bOT]at hNf;obtain⟨⟨p0,hp0M,hp02⟩,hall_i⟩:=hNf;obtain⟨wa,hwa,rfl⟩:=hst1.rep.mem.1 hu.sub.1;obtain⟨i,hi,heqi⟩:=List.mem_iff_getElem.1 (hsub1.subset hwa);have hwa_nth:sNW av i=wa:=by rw[sfcNthW_eq_getD,lGD,lGE hi];exact heqi
     rcases hall_i i hi with ⟨j,hj,hji⟩|⟨j,hj,hji⟩
     · have hall:allow.any (Nat.beq wa.s)=true:=lAN.2 ⟨(sNW av j).s,lMM.2 ⟨j,hj,rfl⟩,by simp[nBE,← hji,hwa_nth]⟩
       exact elim_not hk0 ht1 hst1 hcod1 hlen1 hmR hSW hu hb' hl2' hall hp02 (htop1 p0 hp0M)
     · have hall:allow.any (Nat.beq (mapS wa.s))=true:=by
         refine lAN.2 ⟨(sNW av j).s,lMM.2 ⟨j,hj,rfl⟩,?_⟩
         simp only[nBE];rw[← hji,(hA2 i hi).2.2,hwa_nth];rfl
       have hAl_eq:∀ d x y,Al (RZ [] Z) d x y->Al (RZ [] Z) d (mapS x) (mapS y):=fun d x y h=>by
         unfold Al at h ⊢;rwa[mapS_RZ hZ,mapS_RZ hZ]
       have hmR2:Min (RZ [] Z) (mz Z) (tz Z) k t (S.image mapS):=by
         refine⟨?_,fun q hq hs=>lower q hq (hs.mono le_rfl (C_mono hSW2))⟩
         have:=hmR.1.mapS hAl_eq;rwa[mapS_mz,mapS_tz,hZ]at this
       have hu2:Un (mz Z) (mapS wa.s) (S.image mapS) (S1.image mapS):=by
         obtain⟨U,e1,e2⟩:=hu
         refine⟨U.image mapS,by rw[e1,Finset.image_insert],by rw[e2,Finset.image_insert,mapS_xor,mapS_mz,hZ]⟩
       have hb2:Bi (RZ [] Z) d (mapS wa.s^^^mz Z) (mapS c) (S1.image mapS) (S2.image mapS):=by
         obtain⟨hne,U,e1,e2,hal⟩:=hb'
         refine⟨fun e=>hne (mapS_inj (by rwa[mapS_xor,mapS_mz,hZ])),U.image mapS,?_,?_,?_⟩
         · rw[e1,Finset.image_insert,Finset.image_insert,mapS_xor,mapS_mz,hZ]
         · rw[e2,Finset.image_insert,mapS_op,mapS_xor,mapS_mz,hZ]
         · have h1:=hAl_eq d (wa.s^^^mz Z) c hal;rwa[mapS_xor,mapS_mz,hZ]at h1
       have hl2'':Live (RZ [] Z) (mz Z) (tz Z) k0 0 (S2.image mapS):=by
         have:=hl2'.mapS hAl_eq;rwa[mapS_mz,mapS_tz,hZ]at this
       exact elim_not hk0 ht1 hst2 hcod2 hlen2 hmR2 hSW2 hu2 hb2 hl2'' hall hp02 (htop2 p0 hp0M)
   · omega
 · obtain⟨wa,hwa,rfl⟩:=hst1.rep.mem.1 hb'.sub.1
   obtain⟨wb,hwb,rfl⟩:=hst1.rep.mem.1 hb'.sub.2.1;obtain⟨i,hi,heqi⟩:=List.mem_iff_getElem.1 (hsub1.subset hwa);obtain⟨j,hj,heqj⟩:=List.mem_iff_getElem.1 (hsub1.subset hwb);have hwa_nth:sNW av i=wa:=by rw[sfcNthW_eq_getD,lGD,lGE hi];exact heqi
   have hwb_nth:sNW av j=wb:=by rw[sfcNthW_eq_getD,lGD,lGE hj];exact heqj
   have hij:i≠j:=fun e=>hb'.1 (by rw[← hwa_nth,← hwb_nth,e]);simp only[mSymFull,lAE,lMR,bOT,nBE,lAN]at hM
   rcases hM i hi j hj with heq|⟨p,hpM,hpb|hpb⟩
   · exact absurd heq hij
   · rw[hwa_nth,hwb_nth]at hpb
     exact elim_bi hk0 hst1 hcod1 hlen1 hl hSW hb' hl1 hpb (htop1 p hpM)
   · rw[(hA2 i hi).2.2,(hA2 j hj).2.2,hwa_nth,hwb_nth]at hpb
     have hb2:Bi Z0 d (mapS wa.s) (mapS wb.s) (S.image mapS) (S1.image mapS):=by
       obtain⟨hne,U,e1,e2,_⟩:=hb';exact⟨fun e=>hne (mapS_inj e),U.image mapS,by rw[e1,Finset.image_insert,Finset.image_insert],
         by rw[e2,Finset.image_insert,mapS_op],al0 _ _ _⟩
     have hl1':Live Z0 (mz Z) (tz Z) k0 t (S1.image mapS):=by
       have:=hl1.mapS (fun _ _ _ _=>al0 _ _ _);rwa[mapS_mz,mapS_tz,hZ]at this
     exact elim_bi hk0 hst2 hcod2 hlen2 hl2 hSW2 hb2 hl1' hpb (htop2 p hpM)
lemma imp_of_sym {Q:List (ℕ × ℕ)} {Z L:ℕ} (hp:pOk Z Q=true) (hL:L ≤ 16) (hI:∀ e ∈ Q,Imp [] e.1 e.2)
   (h01:∀ t < L,t ≤ 1->∀ k < L,∀ S:Finset ℕ,(S:Set ℕ) ⊆ WZ [] Z ->
     Live Z0 (mz Z) (tz Z) k t S->(∀ q < k,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z)))->False)
   (h2:∀ t < L,2 ≤ t->∃ M:List (ℕ × ℕ),mFull M=true/\∀ p ∈ M,chk [] Q Z (L - 1) t p.1 p.2=false) :
   Imp [] Z L:=by
 intro q hq hsol
 classical
 have hex:∃ q,Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z)):=⟨q,hsol⟩;have hqL:Nat.find hex < L:=lt_of_le_of_lt (Nat.find_min' hex hsol) hq;obtain⟨k,hk,t,S,hS,hl⟩:=(Nat.find_spec hex).live;have hkeq:k=Nat.find hex:=le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS));have hCS:C (mz Z) (S:Set ℕ) ⊆ C (mz Z) (WZ [] Z):=fun x hx=>hx.elim (fun h=>hS h) Or.inr;have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,fun q' hq' hs=>Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩;simp only[pOk,bAT,Bool.not_eq_true',lAE]at hp;obtain⟨⟨hp0,hp1⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=fun h e=>by rw[e,Nat.beq_refl]at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,Nat.and_assoc,Nat.and_self]
 have hbd:∀ x ∈ S,x&&&mz Z=x:=fun x hx=>by
   rcases hS hx with ⟨w,_,rfl⟩|h
   · rw[Nat.and_assoc,Nat.and_self]
   · simp at h;rcases h with rfl|rfl<;>simp
 obtain⟨h0,h1⟩:=hm.proper hT (nb hp0) (nb hp1) hbd;have hSW:(S:Set ℕ) ⊆ WZ [] Z:=fun x hx=>by
   rcases hS hx with h|h;exact h
   simp at h;rcases h with rfl|rfl;exact absurd hx h0;exact absurd hx h1
 have htk:=hm.size.2
 by_cases ht1:t ≤ 1
 · exact h01 t (by omega) ht1 k (by omega) S hSW hl (fun j hj hs=>Nat.find_min hex (by omega) hs)
 · obtain⟨M,hMf,hchk⟩:=h2 t (by omega) (by omega)
   have hproj:∀ e ∈ Q,mz e.1&&&mz Z=mz e.1/\tz e.1≠0/\tz e.1≠mz e.1:=fun e he=>by
     obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
   have hno:∀ e ∈ Q,∀ q < e.2,¬ Sol Z0 (mz e.1) (tz Z&&&mz e.1) q (C (mz e.1) (Im (mz e.1) S)):=fun e he q hq hs=>by
     have h3:=(hproj e he).1;rw[tz_sub h3]at hs;exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
   obtain⟨a1,a2,a3⟩:=avl_spec (PZ Q) (mz Z) (rawL []);set v:=(avl (PZ Q) (mz Z) (rawL [])).filter (fun w=>decide (w.s ∈ S)) with hv;have hsub:v.Sublist (avl (PZ Q) (mz Z) (rawL [])):=List.filter_sublist;have hnd:(v.map W.s).Nodup:=by
     rw[List.Nodup,List.pairwise_map];exact (a1.sublist hsub).imp fun h=>Nat.ne_of_gt h
   have hrep:Rep v S:=by
     refine⟨hnd,Finset.ext fun x=>?_⟩
     rw[lMT,lMM]
     constructor
     · rintro⟨w,hw,rfl⟩;rw[hv,lMF]at hw;simpa using hw.2
     · intro hx;obtain⟨w,hw,rfl⟩:=hSW hx
       obtain⟨w',hw',e⟩:=a3 w hw (fun e=>h0 (e ▸ hx)) (fun e=>h1 (e ▸ hx));exact⟨w',by rw[hv,lMF];exact⟨hw',by simpa[e] using hx⟩,e⟩
   have hwok:∀ w ∈ v,WOk (PZ Q) w:=fun w hw=>by obtain⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact mkW_ok _ _
   have hcod:∀ w ∈ v,w.r=RZ [] Z w.s:=fun w hw=>by
     obtain⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);change 3=RZ [] Z (x&&&mz Z);rw[RZ,if_pos ⟨x,hx,rfl⟩]
   have hgood:∀ w ∈ v,Good (lz Z) w.s:=fun w hw=>by
     obtain⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact wire_good (rawL_sub (by simp) hx) Z
   have hPlen:(PZ Q).length=Q.length:=by simp[PZ]
   have hPget:∀ j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1/\Q.getD j (0,L - 1) ∈ Q:=fun j hj=>by
     rw[hPlen]at hj;simp[PZ,lGD,List.getElem?_map,lGE hj]
   have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z):=by
     refine⟨fun i hi=>lz_lg Z i hi,fun j hj=>?_,?_⟩
     · obtain⟨e1,e2⟩:=hPget j hj;have h3:=hproj _ e2;rw[e1,tz_sub h3.1];exact h3
     · rw[pL_pk,lLM,hPlen];refine pk_congr fun j hj=>?_
       rw[lGD,List.getElem?_map,lGE hj];rfl
   have hcl:Cl (PZ Q) (tz Z) (L - 1) (fun j=>L - 1 - (Q.getD j (0,L - 1)).2) S:=by
     intro j hj q hq;change q+(L - 1 - (Q.getD j (0,L - 1)).2) < L - 1 at hq;obtain⟨e1,e2⟩:=hPget j hj;rw[e1];exact hno _ e2 q (by omega)
   have hle:=cnt_le X hrep hwok hcl hm (by omega);have hst:StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v) v S:=by
     refine⟨hrep,hwok,hgood,_,fun j _=>by omega,hcl,?_⟩
     rw[sumc_eq hwok,pk16,pk_sub];intro j hj;have:=hle j hj;omega
   have hcov:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true\/(cov (pos t) (lz Z) v).testBit i=true:=by
     intro i hli;right;rw[cov_bit];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=lz_lg Z i hli;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=hrep.mem.1 hw;exact⟨w',hw',by rw[sp_bit,hli,pos_eq,hs];rfl⟩
   have hsz:=hm.size.1;have hcard:=hrep.card;have hble:Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=Nat.ble_eq_true_of_le (by change v.length ≤ L - 1+1 - t;omega);have hhas:hasP (pwr [] Z) v=true:=hasP_ok (Or.inl rfl);have all:∀ p ∈ M,topC (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v) v=false:=by
     intro p hpM;have h2':=hchk p hpM;simp only[chk,frc_eq,st_eq]at h2';have h3:=anySub_false (by simp) h2' v hsub hcov;simp only[startv,bR,hhas,hble,Bool.cond_true]at h3;exact child_sound X (f:=fun z r=>topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h=>rfl) hst hm (by omega) h3
   refine topC_sound X (RZ_R [] Z) (RZ_R2 [] Z) hMf all hst hcod (by omega) hl ?_
   intro q' hq' hs;rw[RZ_set]at hs
   refine Nat.find_min hex (show q' < Nat.find hex by omega) (hs.mono le_rfl ?_)
   rintro x ((hx|hx)|hx)
   · exact Or.inl hx
   · exact Or.inl (hSW hx)
   · exact Or.inr hx
end
end sfc_core
namespace BinarySearch
section sfc_bin
lemma StOk_mapS {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z k t z1 z2:ℕ} {v1 v2:List W} {S2:Finset ℕ}
   (hZ:sigZ Z=Z) (hQ:qPermOk Q qp=true)
   (hf:∃ f:ℕ->ℕ,(∀ j < Q.length,f j < 32)/\z1=pk Q.length f/\z2=pk Q.length (fun j=>f (qp.getD j j)))
   (hv:v2.Perm (v1.map (permW qp)))
   (hw1:∀ w ∈ v1,WOk (PZ Q) w)
   (hs2:StOk (PZ Q) (tz Z) (lz Z) k t z2 v2 S2) :
   StOk (PZ Q) (tz Z) (lz Z) k t z1 v1 (S2.image mapS):=by
 obtain⟨hlen,hqp⟩:=qPermOk_spec hQ;have hlenP:(PZ Q).length=Q.length:=by simp[PZ]
 obtain⟨f,hflt,hz1,hz2⟩:=hf;have hv_s:(v2.map W.s).Perm ((v1.map W.s).map mapS):=by
   have:=hv.map W.s;simpa only[List.map_map,Function.comp_def,permW] using this
 have hrep1:Rep v1 (S2.image mapS):=by
   refine⟨?_,?_⟩
   · exact List.Nodup.of_map mapS (hv_s.nodup_iff.1 hs2.rep.1)
   · ext x
     simp only[lMT,fMI,lMM]
     constructor
     · rintro⟨w,hw,rfl⟩
       refine⟨mapS w.s,?_,mapS_invol w.s⟩
       rw[← hs2.rep.2,lMT];exact hv_s.mem_iff.2 (lMM.2 ⟨w.s,lMM.2 ⟨w,hw,rfl⟩,rfl⟩)
     · rintro⟨y,hy,rfl⟩
       rw[← hs2.rep.2,lMT]at hy;obtain⟨s,hs,hsy⟩:=lMM.1 (hv_s.mem_iff.1 hy);obtain⟨w,hw,rfl⟩:=lMM.1 hs;exact⟨w,hw,by rw[← hsy,mapS_invol]⟩
 have hgood1:∀ w ∈ v1,Good (lz Z) w.s:=fun w hw =>
   mapS_Good hZ (hs2.good (permW qp w) (hv.mem_iff.2 (lMM.2 ⟨w,hw,rfl⟩)))
 obtain⟨b2,hb2le,hcl2,hzb2⟩:=hs2.bud;rw[hlenP]at hzb2;have hb2lt:∀ j < Q.length,16+b2 j - cnt v2 j < 32:=fun j hj=>by
   have:=hb2le j (by rw[hlenP];exact hj);omega
 have hf_eq:∀ j < Q.length,f (qp.getD j j)=16+b2 j - cnt v2 j :=
   pk_inj (fun j hj=>hflt _ (hqp j hj).1) hb2lt (hz2.symm.trans hzb2)
 have hcnt:∀ j < Q.length,cnt v2 (qp.getD j j)=cnt v1 j:=fun j hj=>by
   rw[cnt_perm hv,cnt_permW (by rw[hlen];exact (hqp j hj).1),(hqp j hj).2.1]
 refine⟨hrep1,hw1,hgood1,fun j=>b2 (qp.getD j j),?_,?_,?_⟩
 · intro j hj;rw[hlenP]at hj;exact hb2le _ (by rw[hlenP];exact (hqp j hj).1)
 · intro j hj q u hu hq hst
   rw[hlenP]at hj;obtain⟨h2lt,_,h2z,_⟩:=hqp j hj;have hP2:=PZ_getD Q h2lt;have hPj:=PZ_getD Q hj;have hst':=hst.mapS;rw[hPj,mapS_and,mapS_tz,hZ,mapS_mz,← h2z,← hP2]at hst'
   refine hcl2 (qp.getD j j) (by rw[hlenP];exact h2lt) q u hu hq (hst'.widen ?_)
   rintro _ ⟨x,hx|hx,rfl⟩
   · rcases hx with ⟨y,hy,rfl⟩
     rcases fMI.1 hy with ⟨y2,hy2,rfl⟩
     exact Or.inl ⟨y2,hy2,by simp only[hPj,hP2,h2z,mapS_and,mapS_invol,mapS_mz]⟩
   · simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hx
     rcases hx with rfl|rfl
     · exact Or.inr (by simp[mapS_zero])
     · exact Or.inr (Or.inr (by simp only[hPj,hP2,mapS_mz,← h2z,Set.mem_singleton_iff]))
 · rw[hlenP,hz1]
   refine pk_congr fun j hj=>?_
   have h1:=hf_eq (qp.getD j j) (hqp j hj).1;rw[(hqp j hj).2.1,hcnt j hj]at h1;exact h1
noncomputable section
def sL (L:SfcT) (l m g:ℕ) (fuel:ℕ):ℕ->ℕ->ℕ->List W->Bool :=
 Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->List W->Bool) (fun _ _ _ _=>true)
   (fun _ ih=>sfcW L 0 fun k t z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y=>mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def sL1 (L:SfcT) (l m g K:ℕ) (fuel:ℕ):ℕ->ℕ->ℕ->List W->Bool :=
 Nat.rec (motive:=fun _=>ℕ->ℕ->ℕ->List W->Bool) (fun _ _ _ _=>true)
   (fun _ ih=>sfcW L 1 fun k t z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
     Bool.rec (motive:=fun _=>Bool) (mv (sL L l m g K) l m g k t z v y) true
       (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
def sfcOk (Q:List (ℕ × ℕ)) (Z:ℕ) (e:SfcE):Prop :=
 (e.1=0->∀ S:Finset ℕ,StOk (PZ Q) (tz Z) (lz Z) e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 S ->
   Cod (RZ [] Z) e.2.2.2.2->∀ k' ≤ e.2.1,¬ Min (RZ [] Z) (mz Z) (tz Z) k' e.2.2.1 S) /\
 (e.1=1->∀ S:Finset ℕ,StOk (PZ Q) (tz Z) (lz Z) e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 S ->
   (∀ w ∈ e.2.2.2.2,w.r=RZ [] Z w.s)->∀ k' ≤ e.2.1,Live Z0 (mz Z) (tz Z) k' e.2.2.1 S ->
   (∀ q < k',¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z ∪ (S:Set ℕ))))->False)
def sfcTV (Q:List (ℕ × ℕ)) (Z:ℕ) (L:SfcT):Prop :=
 ∀ T ∈ L,∀ B ∈ T,∀ e ∈ B,sfcOk Q Z e
lemma sfcOk_mirror {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z:ℕ} {e1 e2:SfcE}
   (hZ:sigZ Z=Z) (hQ:qPermOk Q qp=true)
   (ha:e2.1=e1.1) (hk:e2.2.1=e1.2.1) (ht:e2.2.2.1=e1.2.2.1)
   (hf:∃ f:ℕ->ℕ,(∀ j < Q.length,f j < 32)/\e1.2.2.2.1=pk Q.length f/\e2.2.2.2.1=pk Q.length (fun j=>f (qp.getD j j)))
   (hv:e2.2.2.2.2.Perm (e1.2.2.2.2.map (permW qp)))
   (hw1:∀ w ∈ e1.2.2.2.2,WOk (PZ Q) w)
   (h1:sfcOk Q Z e1):sfcOk Q Z e2:=by
 have hRZ_eq:∀ x,RZ [] Z (mapS x)=RZ [] Z x:=mapS_RZ hZ;have hAl_eq:∀ d a b,Al (RZ [] Z) d a b->Al (RZ [] Z) d (mapS a) (mapS b):=fun d a b hal=>by
   unfold Al at hal ⊢;rwa[hRZ_eq,hRZ_eq]
 constructor
 · intro he2 S2 hs2 hcod2 k' hk' hm2
   rw[ha]at he2;rw[hk]at hk' hs2;rw[ht]at hm2 hs2;have hs1:=StOk_mapS hZ hQ hf hv hw1 hs2;have hcod1:Cod (RZ [] Z) e1.2.2.2.2:=fun w hw=>by
     have h2:=hcod2 (permW qp w) (hv.mem_iff.2 (lMM.2 ⟨w,hw,rfl⟩));simpa only[permW,hRZ_eq] using h2
   have hm1:Min (RZ [] Z) (mz Z) (tz Z) k' e1.2.2.1 (S2.image mapS):=by
     refine⟨?_,fun q hq hs=>?_⟩
     · have hl:=hm2.1.mapS hAl_eq;rwa[mapS_mz,mapS_tz,hZ]at hl
     · have hs':=hs.mapS;rw[mapS_mz,mapS_tz,hZ]at hs'
       refine hm2.2 q hq (hs'.mono le_rfl ?_)
       rintro _ ⟨y,hy|hy,rfl⟩
       · obtain⟨z,hz,rfl⟩:=fMI.1 hy;exact Or.inl (by rwa[mapS_invol])
       · simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hy
         rcases hy with rfl|rfl
         · exact Or.inr (by simp[mapS_zero])
         · exact Or.inr (by simp[mapS_mz,hZ])
   exact h1.1 he2 (S2.image mapS) hs1 hcod1 k' hk' hm1
 · intro he2 S2 hs2 hcod2 k' hk' hl2 hmW2
   rw[ha]at he2;rw[hk]at hk' hs2;rw[ht]at hl2 hs2;have hs1:=StOk_mapS hZ hQ hf hv hw1 hs2;have hcod1:∀ w ∈ e1.2.2.2.2,w.r=RZ [] Z w.s:=fun w hw=>by
     have h2:=hcod2 (permW qp w) (hv.mem_iff.2 (lMM.2 ⟨w,hw,rfl⟩));simpa only[permW,hRZ_eq] using h2
   have hl1:Live Z0 (mz Z) (tz Z) k' e1.2.2.1 (S2.image mapS):=by
     have hl:=hl2.mapS (fun _ _ _ _=>al0 _ _ _);rwa[mapS_mz,mapS_tz,hZ]at hl
   have hmW1:∀ q < k',¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z ∪ ((S2.image mapS:Finset ℕ):Set ℕ))):=by
     intro q hq hs;have hs':=hs.mapS;rw[mapS_mz,mapS_tz,hZ]at hs'
     refine hmW2 q hq (hs'.mono le_rfl ?_)
     rintro _ ⟨y,(hy|hy)|hy,rfl⟩
     · have:=mapS_WZ Z hy;rw[hZ]at this;exact Or.inl (Or.inl this)
     · obtain⟨z,hz,rfl⟩:=fMI.1 hy;exact Or.inl (Or.inr (by rwa[mapS_invol]))
     · simp only[Set.mem_insert_iff,Set.mem_singleton_iff]at hy
       rcases hy with rfl|rfl
       · exact Or.inr (by simp[mapS_zero])
       · exact Or.inr (by simp[mapS_mz,hZ])
   exact h1.2 he2 (S2.image mapS) hs1 hcod1 k' hk' hl1 hmW1
lemma sfcLook_sound {Q:List (ℕ × ℕ)} {Z:ℕ} {L:SfcT}
   (X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z)) (hT:sfcTV Q Z L) :
   ∀ (fuel k t z:ℕ) (v:List W) (S:Finset ℕ),
     sL L (lz Z) (mz Z) (pL (Q.map fun _=>16)) fuel k t z v=false ->
     StOk (PZ Q) (tz Z) (lz Z) k t z v S->Cod (RZ [] Z) v->∀ k' ≤ k,¬ Min (RZ [] Z) (mz Z) (tz Z) k' t S:=by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;exact Bool.noConfusion h
 | succ fuel ih =>
   intro k t z v S h hs hcod k' hk hm;change (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (tst (pos t) (lz Z) (Nat.sub (Nat.succ k) t) v (fun y=>mv (sL L (lz Z) (mz Z) (pL (Q.map fun _=>16)) fuel) (lz Z) (mz Z) (pL (Q.map fun _=>16)) k t z v y)) true (Nat.ble v.length 1))
     false (st (sfcKey k z) fun key=>sfcHit (sfcGet (sfcGetT L (Nat.div key 16)) (Nat.mod key 16)) 0 k t z v):Bool)=false at h
   rw[st_eq]at h
   cases hh:sfcHit (sfcGet (sfcGetT L (Nat.div (sfcKey k z) 16)) (Nat.mod (sfcKey k z) 16)) 0 k t z v with
   | true =>
     obtain⟨B,hB,he⟩:=sfcGet_mem _ _ _ (sfcHit_sound hh);obtain⟨T,hT1,hB1⟩:=sfcGetT_mem _ _ _ hB;exact (hT T hT1 B hB1 _ he).1 rfl S hs hcod k' hk hm
   | false =>
     rw[hh]at h;dsimp only at h;rw[bR,pos_eq]at h
     cases h0:Nat.ble v.length 1 with
     | true=>rw[h0]at h;simp at h
     | false =>
       rw[h0,cond_false]at h;have hlen:2 ≤ v.length:=by by_contra hc;rw[Nat.ble_eq_true_of_le (by omega)]at h0;simp at h0
       obtain⟨y,hFy,hyk⟩:=tst_sound X hs hm hk;have hy:=(hFy _).symm.trans h;beta_reduce at hy;exact mv_sound X (RZ_R [] Z) ih hs hcod hlen hy k' hk hm hyk
lemma sfcLook1_sound {Q:List (ℕ × ℕ)} {Z K:ℕ} {L:SfcT}
   (X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z)) (hT:sfcTV Q Z L) :
   ∀ (fuel k t z:ℕ) (v:List W) (S:Finset ℕ),
     sL1 L (lz Z) (mz Z) (pL (Q.map fun _=>16)) K fuel k t z v=false ->
     StOk (PZ Q) (tz Z) (lz Z) k t z v S->(∀ w ∈ v,w.r=RZ [] Z w.s) ->
     ∀ k' ≤ k,Live Z0 (mz Z) (tz Z) k' t S ->
     (∀ q < k',¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z ∪ (S:Set ℕ))))->False:=by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;exact Bool.noConfusion h
 | succ fuel ih =>
   intro k t z v S h hs hcod k' hk hl hmW;change (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (tst (pos t) (lz Z) (Nat.sub (Nat.succ k) t) v (fun y =>
       Bool.rec (motive:=fun _=>Bool) (mv (sL L (lz Z) (mz Z) (pL (Q.map fun _=>16)) K) (lz Z) (mz Z) (pL (Q.map fun _=>16)) k t z v y) true
         (node (sL1 L (lz Z) (mz Z) (pL (Q.map fun _=>16)) K fuel (Nat.sub k 1) t) (pos t) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1))
     false (st (sfcKey k z) fun key=>sfcHit (sfcGet (sfcGetT L (Nat.div key 16)) (Nat.mod key 16)) 1 k t z v):Bool)=false at h
   rw[st_eq]at h
   cases hh:sfcHit (sfcGet (sfcGetT L (Nat.div (sfcKey k z) 16)) (Nat.mod (sfcKey k z) 16)) 1 k t z v with
   | true =>
     obtain⟨B,hB,he⟩:=sfcGet_mem _ _ _ (sfcHit_sound hh);obtain⟨T,hT1,hB1⟩:=sfcGetT_mem _ _ _ hB;exact (hT T hT1 B hB1 _ he).2 rfl S hs hcod k' hk hl hmW
   | false =>
     rw[hh]at h;dsimp only at h;rw[bR,pos_eq]at h
     cases h0:Nat.ble v.length 1 with
     | true=>rw[h0]at h;simp at h
     | false =>
       rw[h0,cond_false]at h;have hlen:2 ≤ v.length:=by by_contra hc;rw[Nat.ble_eq_true_of_le (by omega)]at h0;simp at h0
       have hmin:Min Z0 (mz Z) (tz Z) k' t S:=⟨hl,fun q hq hs=>hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩;obtain⟨y,hFy,hyk⟩:=tst_sound X hs hmin hk;have hy:=(hFy _).symm.trans h;beta_reduce at hy;obtain⟨hy1,hy2⟩:=or_false' X hy;have hmW':∀ q < k',¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) ({x|RZ [] Z x≠0} ∪ (S:Set ℕ))):=by rwa[RZ_set]
       rcases front (RZ_R2 [] Z) hl hmW' with hlR|⟨k0,d,a,b,S1,rfl,ha',hb',hb,hl1⟩
       · exact mv_sound X (RZ_R [] Z) (sfcLook_sound X hT K) hs (fun w hw=>Or.inr (hcod w hw)) hlen hy2 k' hk ⟨hlR,hmin.2⟩ (hyk.imp id fun⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
       · obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
         obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨wb,hwb,rfl⟩:=hs.rep.mem.1 hb.sub.2.1;obtain⟨z',r,hf,hst,hmem⟩:=node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hs.rep.card hmin hk hb hl1 hyk) hb hl1 (fun h xs hp a c ha hc hax hcy hxs=>by
           subst hxs;rw[hs.rep.inj ha hwa hax,hs.rep.inj hc hwb hcy];exact pairs_any hp (fs_mem (List.mem_map_of_mem hwa) (by change wa.r≠0;rw[hcod wa hwa];exact ha'))
             (fs_mem (List.mem_map_of_mem hwb) (by change wb.r≠0;rw[hcod wb hwb];exact hb')) (fun e=>hb.1 (congrArg L_meta_59437.X.s e))) hy1
         have hfr:RZ [] Z (op d wa.s wb.s)=0:=by
           by_contra hne
           refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx=>?_)
           have hx':=hb.sub.2.2 hx;simp only[Finset.mem_insert]at hx'
           rcases hx' with rfl|hx'
           · exact Or.inl (Or.inl (by rw[← RZ_set];exact hne))
           · exact Or.inl (Or.inr hx')
         refine ih _ _ _ _ _ hf hst (fun w hw=>?_) k0 (by simpa using hk) hl1 (fun q hq hs'=>?_)
         · rcases hmem w hw with ⟨e1,e2⟩|h
           · rw[e1,e2,hfr]
           · exact hcod w h
         · refine hmW (q+1) (by omega) (.bi (d:=d) (a:=wa.s) (b:=wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
           rintro x ((hx|hx)|hx)
           · exact Or.inr (Or.inl (Or.inl hx))
           · have hx':=hb.sub.2.2 hx;simp only[Finset.mem_insert]at hx'
             rcases hx' with rfl|hx'
             · exact Or.inl rfl
             · exact Or.inr (Or.inl (Or.inr hx'))
           · exact Or.inr (Or.inr hx)
def sfcOne (L:SfcT) (l m g K:ℕ) (e:SfcE):Bool :=
 Bool.rec (motive:=fun _=>Bool) (sL1 L l m g K (Nat.succ e.2.1) e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)
   (sL L l m g (Nat.succ e.2.1) e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) (Nat.beq e.1 0)
def sfcAnyP (L:SfcT) (av:List W) (avP:List ℕ) (m g B l K:ℕ) (P:List (SfcP)):Bool :=
 List.rec (motive:=fun _=>Bool) false
   (fun p _ ih =>
     (fun r=>Bool.rec (motive:=fun _=>Bool) true
       (Bool.rec (motive:=fun _=>Bool) ih true (sfcOne L l m g K r.2.1)) r.1)
     (sSS true av avP m g B p)) P
def sBV (Q:List (ℕ × ℕ)) (Z K t0:ℕ) (avP:List ℕ) (b:ℕ × List ℕ):Prop :=
 ∀ p ∈ sDc b.1 b.2,
   let r:=sSS true (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
              (pL (Q.map fun e=>16+(K - t0 - e.2))) p
   r.1=true->sfcOk Q Z r.2.1/\sfcOk Q Z r.2.2
lemma sfcAdd_tv {Q:List (ℕ × ℕ)} {Z K t0:ℕ} {avP:List ℕ} (P:List (SfcP)) :
   ∀ L0,sfcTV Q Z L0 ->
     (∀ p ∈ P,
       let r:=sSS true (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
         (pL (Q.map fun e=>16+(K - t0 - e.2))) p
       r.1=true->sfcOk Q Z r.2.1/\sfcOk Q Z r.2.2) ->
     sfcTV Q Z (sfcAdd true (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
       (pL (Q.map fun e=>16+(K - t0 - e.2))) L0 P):=by
 induction P with
 | nil=>intro L0 hL _;exact hL
 | cons p P ih =>
   intro L0 hL hP;have hp:=hP p List.mem_cons_self;have hP':=fun p' hp'=>hP p' (List.mem_cons_of_mem _ hp');change sfcTV Q Z (Bool.rec (motive:=fun _=>SfcT) _ _ (sSS true _ _ _ _ _ p).1)
   cases hr:(sSS true (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
       (pL (Q.map fun e=>16+(K - t0 - e.2))) p).1 with
   | false=>exact ih L0 hL hP'
   | true =>
     obtain⟨h1,h2⟩:=hp hr;exact ih _ (sfcPut2_pres h2 _ _ (sfcPut2_pres h1 _ _ hL)) hP'
lemma sfcTab_tv {Q:List (ℕ × ℕ)} {Z K t0:ℕ} {avP:List ℕ} :
   ∀ bs:List (ℕ × List ℕ),(∀ b ∈ bs,sBV Q Z K t0 avP b) ->
   sfcTV Q Z (sfcTab true (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
     (pL (Q.map fun e=>16+(K - t0 - e.2))) bs):=by
 intro bs
 induction bs with
 | nil=>intro _;exact sfcE0_pres
 | cons b bs ih =>
   intro h;exact sfcAdd_tv (sDc b.1 b.2) _ (ih fun b' hb'=>h b' (List.mem_cons_of_mem _ hb')) (h b List.mem_cons_self)
def sfcAllB (bs:List (ℕ × List ℕ)) (Q:List (ℕ × ℕ)) (Z K t0:ℕ) (avP:List ℕ) (b:ℕ × List ℕ):Bool :=
 st (lz Z) fun l=>st (mz Z) fun m=>st (pL (Q.map fun _=>16)) fun g =>
 st (pL (Q.map fun e=>16+(K - t0 - e.2))) fun B =>
 frc (avl (PZ Q) m (rawL [])) fun av =>
   sfcTabF true av avP m g B bs fun L=>sfcAnyP L av avP m g B l K (sDc b.1 b.2)
lemma mkCtx {Q:List (ℕ × ℕ)} {Z:ℕ} (hp:pOk Z Q=true) :
   Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z):=by
 simp only[pOk,bAT,Bool.not_eq_true',lAE]at hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=fun h e=>by rw[e,Nat.beq_refl]at h;simp at h
 have hPlen:(PZ Q).length=Q.length:=by simp[PZ]
 refine⟨fun i hi=>lz_lg Z i hi,fun j hj=>?_,?_⟩
 · rw[hPlen]at hj
   have he:Q.getD j (0,0) ∈ Q:=by simp[lGD,lGE hj]
   have hP:(PZ Q).getD j 0=mz (Q.getD j (0,0)).1:=by simp[PZ,lGD,List.getElem?_map,lGE hj]
   obtain⟨⟨a,b⟩,c⟩:=hp.2 _ he;have ha:=Nat.eq_of_beq_eq_true a;rw[hP,tz_sub ha];exact⟨ha,nb b,nb c⟩
 · rw[pL_pk,lLM,hPlen];refine pk_congr fun j hj=>?_
   rw[lGD,List.getElem?_map,lGE hj];rfl
lemma sAV {bs:List (ℕ × List ℕ)} {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z K t0:ℕ} {avP:List ℕ} {b:ℕ × List ℕ}
   (X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z))
   (hZ:sigZ Z=Z) (hQ:qPermOk Q qp=true)
   (hA:avPermOk (avl (PZ Q) (mz Z) (rawL [])) avP=true)
   (hK:K - t0 ≤ 15) (hBlen:(avl (PZ Q) (mz Z) (rawL [])).length ≤ 15)
   (hT:∀ b' ∈ bs,sBV Q Z K t0 avP b')
   (h:sfcAllB bs Q Z K t0 avP b=false):sBV Q Z K t0 avP b:=by
 simp only[sfcAllB,st_eq,frc_eq,sfcTabF_eq]at h;have hTV:=sfcTab_tv bs hT;have hmP:∀ j < (PZ Q).length,(PZ Q).getD j 0&&&mz Z=(PZ Q).getD j 0:=fun j hj=>(X.hP j hj).1;set L:=sfcTab true (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
   (pL (Q.map fun e=>16+(K - t0 - e.2))) bs
 intro p hp;dsimp only;intro hok;have hone:sfcOne L (lz Z) (mz Z) (pL (Q.map fun _=>16)) K
     (sSS true (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
       (pL (Q.map fun e=>16+(K - t0 - e.2))) p).2.1=false:=by
   generalize sDc b.1 b.2=P at hp h
   induction P with
   | nil=>exact absurd hp lNM
   | cons a P ih =>
     change (Bool.rec (motive:=fun _=>Bool) true
       (Bool.rec (motive:=fun _=>Bool) (sfcAnyP L _ _ _ _ _ _ _ P) true
         (sfcOne L _ _ _ _ (sSS true _ _ _ _ _ a).2.1)) (sSS true _ _ _ _ _ a).1:Bool)=false at h
     cases ha1:(sSS true _ _ _ _ _ a).1 with
     | false=>rw[ha1]at h;exact Bool.noConfusion h
     | true =>
       rw[ha1]at h;dsimp only at h
       cases ha2:sfcOne L _ _ _ _ (sSS true _ _ _ _ _ a).2.1 with
       | true=>rw[ha2]at h;exact Bool.noConfusion h
       | false =>
         rw[ha2]at h;dsimp only at h
         rcases lMC.1 hp with rfl|hp'
         · exact ha2
         · exact ih hp' h
 set r:=sSS true (avl (PZ Q) (mz Z) (rawL [])) avP (mz Z) (pL (Q.map fun _=>16))
   (pL (Q.map fun e=>16+(K - t0 - e.2))) p
 have h1:sfcOk Q Z r.2.1:=by
   unfold sfcOne at hone
   constructor
   · intro ha0 S hs hcod k' hk' hm
     rw[ha0]at hone;exact sfcLook_sound X hTV _ _ _ _ _ S hone hs hcod k' hk' hm
   · intro ha1 S hs hcod k' hk' hl hmW
     rw[ha1]at hone;exact sfcLook1_sound X hTV _ _ _ _ _ S hone hs hcod k' hk' hl hmW
 obtain⟨e1,e2,e3,hf,hv,hw1⟩:=sfcStSym_mirror hZ hQ hA hmP hK hBlen true p hok;exact⟨h1,sfcOk_mirror hZ hQ e1 e2 e3 hf hv hw1 h1⟩
lemma sBn {Q:List (ℕ × ℕ)} {Z K t0:ℕ} {avP:List ℕ} :
   ∀ b ∈ ([]:List (ℕ × List ℕ)),sBV Q Z K t0 avP b:=fun _ h=>absurd h lNM
lemma sBc {Q:List (ℕ × ℕ)} {Z K t0:ℕ} {avP:List ℕ} {b:ℕ × List ℕ} {bs:List (ℕ × List ℕ)}
   (h:sBV Q Z K t0 avP b) (hs:∀ b' ∈ bs,sBV Q Z K t0 avP b') :
   ∀ b' ∈ b :: bs,sBV Q Z K t0 avP b':=fun b' hb'=>(lMC.1 hb').elim (fun e=>e ▸ h) (hs b')
def notsSym (allow:List ℕ) (f:ℕ->ℕ->List W->Bool) (m g e n z:ℕ) (v r:List W):Bool :=
 List.rec (motive:=fun _=>Bool) false
   (fun a _ ih=>Bool.rec (motive:=fun _=>Bool) ih true
     (Bool.rec (motive:=fun _=>Bool) false
       (st (Nat.xor a.s m) fun s=>st z fun z =>
         ins ⟨s,a.b,a.a,a.c,0⟩ v fun v =>
           Bool.rec (motive:=fun _=>Bool)
             (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (fun h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))
             true
             (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))
       (allow.any (Nat.beq a.s)))) r
lemma notsSym_eq_nots (allow:List ℕ) (f:ℕ->ℕ->List W->Bool) (m g e n z:ℕ) (v r:List W) :
   notsSym allow f m g e n z v r=nots f m g e n z 0 v (r.filter (fun a=>allow.any (Nat.beq a.s))):=by
 induction r with
 | nil=>rfl
 | cons a r ih =>
   change Bool.rec (motive:=fun _=>Bool) (notsSym allow f m g e n z v r) true _=_;simp only[List.filter_cons]
   cases ha:allow.any (Nat.beq a.s) with
   | false=>simp only[ha,Bool.false_eq_true,↓reduceIte];exact ih
   | true =>
     simp only[ha,↓reduceIte];change Bool.rec (motive:=fun _=>Bool) (notsSym allow f m g e n z v r) true _ =
       Bool.rec (motive:=fun _=>Bool) (nots f m g e n z 0 v (r.filter (fun a=>allow.any (Nat.beq a.s)))) true
         (Bool.rec (motive:=fun _=>Bool) _ false (Nat.beq (Nat.succ a.s) 0))
     rw[ih];rfl
def sfcTopSym (L:SfcT) (allow:List ℕ) (l m g K H ph k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool)
   (tst (pos t) l (Nat.sub (Nat.succ k) t) v fun y =>
     Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) false
         (prd t fun s=>notsSym allow (fun q z1 v1 =>
           cv (pos s) l v1 (tst (pos s) l (Nat.sub k s) v1 fun y1 =>
             node (sL L l m g K (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y1) v1.length z1 v1 (pairsP q)))
           m g (Nat.sub (Nat.sub k s) y) v.length z v v) (Nat.beq ph 1))
       true
       (node (sL1 L l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs=>pairsC H h (fs xs))))
   true (Nat.ble v.length 1)
def sfcStartSym (L:SfcT) (allow:List ℕ) (l m g B K t H ph:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=fun _=>Bool) false
   (child (fun z r=>sfcTopSym L allow l m g K H ph K t z r) g (fun h=>h v) (Nat.sub B (sumc v)))
   (Nat.ble v.length (Nat.sub (Nat.succ K) t))
def sCB (bs:List (ℕ × List ℕ)) (Q:List (ℕ × ℕ)) (Z K t H ph:ℕ) (avP allowIdx:List ℕ):Bool :=
 st (lz Z) fun l=>st (mz Z) fun m=>st (pL (Q.map fun _=>16)) fun g =>
 st (pL (Q.map fun e=>16+(K - t - e.2))) fun B =>
 frc (avl (PZ Q) m (rawL [])) fun av =>
   sfcTabF true av avP m g B bs fun L =>
     let allow:=allowIdx.map (fun i=>(sNW av i).s)
     anySub (pos t) l av 0 (fun r=>sfcStartSym L allow l m g B K t H ph r)
lemma rejectMinimum_sym {Q:List (ℕ × ℕ)} {qp:List ℕ} {Z L k t:ℕ} {S:Finset ℕ}
   {avP allowIdx:List ℕ} {bs:List (ℕ × List ℕ)} {M:List (ℕ × ℕ)}
   (ht:t=1) (hp:pOk Z Q=true) (hL:L ≤ 16) (hk:k < L) (hZ:sigZ Z=Z)
   (hQ:qPermOk Q qp=true) (hA:avPermOk (avl (PZ Q) (mz Z) (rawL [])) avP=true)
   (hI:∀ e ∈ Q,∀ q u,u ≤ t->q < e.2+u->¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1)))
   (hSW:(S:Set ℕ) ⊆ WZ [] Z)
   (hl:Live Z0 (mz Z) (tz Z) k t S)
   (lower:∀ j < k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
   (hB:∀ b ∈ bs,sBV Q Z (L - 1) t avP b)
   (hMne:M≠[]) (hM:mSymFull (avl (PZ Q) (mz Z) (rawL [])) avP M=true)
   (hN:notSymFull (avl (PZ Q) (mz Z) (rawL [])) avP allowIdx M=true)
   (hchk:∀ p ∈ M,sCB bs Q Z (L - 1) t p.1 p.2 avP allowIdx=false):False:=by
 classical
 simp only[pOk,bAT,Bool.not_eq_true',lAE]at hp;obtain⟨⟨hp0,hp1⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=fun h e=>by rw[e,Nat.beq_refl]at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,Nat.and_assoc,Nat.and_self]
 have hproj:∀ e ∈ Q,mz e.1&&&mz Z=mz e.1/\tz e.1≠0/\tz e.1≠mz e.1:=fun e he=>by
   obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
 set av:=avl (PZ Q) (mz Z) (rawL []);set Ltab:=sfcTab true av avP (mz Z) (pL (Q.map fun _=>16))
   (pL (Q.map fun e=>16+(L - 1 - t - e.2))) bs
 set allow:=allowIdx.map (fun i=>(sNW av i).s);have hTV:sfcTV Q Z Ltab:=sfcTab_tv bs hB;obtain⟨a1,a2,a3⟩:=avl_spec (PZ Q) (mz Z) (rawL []);have hPlen:(PZ Q).length=Q.length:=by simp[PZ]
 have hPget:∀ j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1/\Q.getD j (0,L - 1) ∈ Q:=fun j hj=>by
   rw[hPlen]at hj;simp[PZ,lGD,List.getElem?_map,lGE hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z):=by
   refine⟨fun i hi=>lz_lg Z i hi,fun j hj=>?_,?_⟩
   · obtain⟨e1,e2⟩:=hPget j hj;have h3:=hproj _ e2;rw[e1,tz_sub h3.1];exact h3
   · rw[pL_pk,lLM,hPlen];refine pk_congr fun j hj=>?_
     rw[lGD,List.getElem?_map,lGE hj];rfl
 have mk_setup:∀ (S':Finset ℕ),(S':Set ℕ) ⊆ WZ [] Z->Live Z0 (mz Z) (tz Z) k t S' ->
     ∃ v':List W,v'.Sublist av/\2 ≤ v'.length /\
       StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v') v' S' /\
       (∀ w ∈ v',w.r=RZ [] Z w.s) /\
       ∀ p ∈ M,sfcTopSym Ltab allow (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t
         (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v') v'=false:=by
   intro S' hSW' hl';have hm':Min Z0 (mz Z) (tz Z) k t S':=⟨hl',fun j hj hs=>lower j hj (hs.mono le_rfl (C_mono hSW'))⟩;have hbd':∀ x ∈ S',x&&&mz Z=x:=fun x hx=>by
     obtain⟨w,_,rfl⟩:=hSW' hx;rw[Nat.and_assoc,Nat.and_self]
   obtain⟨h0,h1⟩:=hm'.proper hT (nb hp0) (nb hp1) hbd';have hno':∀ e ∈ Q,∀ q u,u ≤ t->q < e.2+u->¬ Steps (mz e.1) (tz Z&&&mz e.1) q u (C (mz e.1) (Im (mz e.1) S')):=fun e he q u hu hq hs=>by
     have h3:=(hproj e he).1;rw[tz_sub h3]at hs;exact hI e he q u hu hq (hs.widen (C_mono (Im_WZ h3 hSW')))
   set v':=av.filter (fun w=>decide (w.s ∈ S')) with hv';have hsub:v'.Sublist av:=List.filter_sublist;have hnd:(v'.map W.s).Nodup:=by
     rw[List.Nodup,List.pairwise_map];exact (a1.sublist hsub).imp fun h=>Nat.ne_of_gt h
   have hrep:Rep v' S':=by
     refine⟨hnd,Finset.ext fun x=>?_⟩
     rw[lMT,lMM]
     constructor
     · rintro⟨w,hw,rfl⟩;rw[hv',lMF]at hw;simpa using hw.2
     · intro hx;obtain⟨w,hw,rfl⟩:=hSW' hx
       obtain⟨w',hw',e⟩:=a3 w hw (fun e=>h0 (e ▸ hx)) (fun e=>h1 (e ▸ hx));exact⟨w',by rw[hv',lMF];exact⟨hw',by simpa[e] using hx⟩,e⟩
   have hwok:∀ w ∈ v',WOk (PZ Q) w:=fun w hw=>by obtain⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact mkW_ok _ _
   have hcod:∀ w ∈ v',w.r=RZ [] Z w.s:=fun w hw=>by
     obtain⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);change 3=RZ [] Z (x&&&mz Z);rw[RZ,if_pos ⟨x,hx,rfl⟩]
   have hgood:∀ w ∈ v',Good (lz Z) w.s:=fun w hw=>by
     obtain⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact wire_good (rawL_sub (by simp) hx) Z
   have hcl:Cl (PZ Q) (tz Z) (L - 1) t (fun j=>L - 1 - t - (Q.getD j (0,L - 1 - t)).2) S':=by
     intro j hj q u hu hq;obtain⟨e1,e2⟩:=hPget j hj;have memj:j < Q.length:=by simpa[PZ] using hj
     have eqj:Q.getD j (0,L - 1 - t)=Q.getD j (0,L - 1):=by
       simp[lGD,lGE memj]
     change q+(L - 1 - t - (Q.getD j (0,L - 1 - t)).2)+t < L - 1+u at hq;rw[eqj]at hq;rw[e1];exact hno' _ e2 q u hu (by omega)
   have hcnt':∀ j < (PZ Q).length,cnt v' j ≤ L - 1 - t - (Q.getD j (0,L - 1 - t)).2 :=
     cnt_le X hrep hwok hcl hm' (by omega)
   have hz_eq:pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v' =
       pk (PZ Q).length (fun j=>16+(L - 1 - t - (Q.getD j (0,L - 1 - t)).2) - cnt v' j):=by
     rw[sumc_eq hwok,pk16,pk_sub];intro j hj;have:=hcnt' j hj;omega
   have hst:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v') v' S' :=
     ⟨hrep,hwok,hgood,_,fun j _=>by omega,hcl,hz_eq⟩
   have hcov:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true\/(cov (pos t) (lz Z) v').testBit i=true:=by
     intro i hli;right;rw[cov_bit];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=lz_lg Z i hli;obtain⟨w,hw,hs⟩:=hl'.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=hrep.mem.1 hw;exact⟨w',hw',by rw[sp_bit,hli,pos_eq,hs];rfl⟩
   have htop:∀ p ∈ M,sfcTopSym Ltab allow (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t
       (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v') v'=false:=by
     intro p hpM;have hc:=hchk p hpM;simp only[sCB,st_eq,frc_eq,sfcTabF_eq]at hc;have hst0:=anySub_false (by simp) hc v' hsub hcov;change (Bool.rec (motive:=fun _=>Bool) false
       (child (fun z r=>sfcTopSym Ltab allow (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t z r)
         (pL (Q.map fun _=>16)) (fun h=>h v') (Nat.sub (pL (Q.map fun e=>16+(L - 1 - t - e.2))) (sumc v')))
       (Nat.ble v'.length (Nat.sub (Nat.succ (L - 1)) t)):Bool)=false at hst0
     have hble:Nat.ble v'.length (Nat.sub (Nat.succ (L - 1)) t)=true :=
       Nat.ble_eq_true_of_le (by change v'.length ≤ L - 1+1 - t;have:=hm'.size;have:=hrep.card;omega)
     rw[hble]at hst0;dsimp only at hst0;have hguard:(pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v')&&&pL (Q.map fun _=>16)=pL (Q.map fun _=>16):=by
       rw[hz_eq,X.hg];exact pk_guard fun j hj=>by have:=hcnt' j hj;omega
     unfold child at hst0;rw[st_eq]at hst0;change Bool.rec (motive:=fun _=>Bool) false _ (Nat.beq _ _)=false at hst0;have hgb:Nat.beq (Nat.land (Nat.sub (pL (Q.map fun e=>16+(L - 1 - t - e.2))) (sumc v')) (pL (Q.map fun _=>16))) (pL (Q.map fun _=>16))=true:=by
       simp only[nBE,nl];exact hguard
     rw[hgb]at hst0;exact hst0
   have hlen2:2 ≤ v'.length:=by
     obtain⟨p0,hp0⟩:=List.exists_mem_of_ne_nil M hMne;have ht0:=htop p0 hp0;unfold sfcTopSym at ht0
     cases hbl:Nat.ble v'.length 1 with
     | true=>rw[hbl]at ht0;exact Bool.noConfusion ht0
     | false=>by_contra hc;rw[Nat.ble_eq_true_of_le (by omega)]at hbl;simp at hbl
   exact⟨v',hsub,hlen2,hst,hcod,htop⟩
 have elim_bi:∀ {S':Finset ℕ} {v':List W} {k0:ℕ} {d:Bool} {a b:ℕ} {S1:Finset ℕ} {p:ℕ × ℕ},
     k=k0+1 ->
     StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v') v' S' ->
     (∀ w ∈ v',w.r=RZ [] Z w.s)->2 ≤ v'.length ->
     Live Z0 (mz Z) (tz Z) k t S'->(S':Set ℕ) ⊆ WZ [] Z ->
     Bi Z0 d a b S' S1->Live Z0 (mz Z) (tz Z) k0 t S1 ->
     hb p.1 (a+b)=true ->
     sfcTopSym Ltab allow (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t
       (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v') v'=false->False:=by
   intro S' v' k0 d a b S1 p hk0 hst hcod hlen hl' hSW' hb' hl1 hpb htop;subst hk0;have hmW':∀ q < k0+1,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z ∪ (S':Set ℕ))):=fun q hq hs =>
     lower q hq (hs.mono le_rfl (C_mono (Set.union_subset Set.Subset.rfl hSW')))
   have hmin':Min Z0 (mz Z) (tz Z) (k0+1) t S':=⟨hl',fun q hq hs=>lower q hq (hs.mono le_rfl (C_mono hSW'))⟩;have hbl:Nat.ble v'.length 1=false:=by
     cases h:Nat.ble v'.length 1 with|false=>rfl|true=>have:=Nat.le_of_ble_eq_true h;omega
   unfold sfcTopSym at htop;rw[hbl]at htop;dsimp only at htop;rw[pos_eq]at htop;obtain⟨y,hFy,hyk⟩:=tst_sound X hst hmin' (by omega);have hy:=(hFy _).symm.trans htop;beta_reduce at hy;have hy1:=(or_false' X hy).1;obtain⟨K0,hK0⟩:∃ j,L - 1=j+1:=⟨L - 2,by omega⟩;obtain⟨wa,hwa,rfl⟩:=hst.rep.mem.1 hb'.sub.1;obtain⟨wb,hwb,rfl⟩:=hst.rep.mem.1 hb'.sub.2.1;have har:wa.r≠0:=by rw[hcod wa hwa,RZ,if_pos (hSW' hb'.sub.1)];decide
   have hbr:wb.r≠0:=by rw[hcod wb hwb,RZ,if_pos (hSW' hb'.sub.2.1)];decide
   have hstK:StOk (PZ Q) (tz Z) (lz Z) (K0+1) t (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v') v' S':=by
     rw[← hK0];exact hst
   have hy1':node (sL1 Ltab (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) (L - 1) K0 t) (pos' t) (lz Z) (mz Z)
       (pL (Q.map fun _=>16)) (K0+1 - t - y) v'.length (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v') v'
       (fun h xs=>pairsC p.1 h (fs xs))=false:=by
     rw[← hK0];simpa[show L - 1 - 1=K0 by omega] using hy1
   obtain⟨z',r,hf,hst1,hmem⟩:=node_bi X hstK hmin' (by omega) rfl rfl
     (NK.sizeB hst.rep.card hmin' (by omega) hb' hl1 (by rw[← hK0];exact hyk)) hb' hl1 (fun h xs hp a c ha hc hax hcy hxs=>by
       subst hxs;rw[hst.rep.inj ha hwa hax,hst.rep.inj hc hwb hcy];have hpw:=pairsC_false hp;have hsym:Std.Symm (fun x y:L_meta_59437.X=>hb p.1 (x.s+y.s)=true->(h x y=false\/h y x=false)) :=
         ⟨fun x y h' e=>(h' (by rw[Nat.add_comm];exact e)).symm⟩
       exact (hpw.imp (S:=fun x y=>hb p.1 (x.s+y.s)=true->(h x y=false\/h y x=false)) fun h' e=>Or.inl (h' e)).forall
         (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwb) hbr)
         (fun e=>hb'.1 (congrArg L_meta_59437.X.s e)) hpb) hy1'
   have hfr:RZ [] Z (op d wa.s wb.s)=0:=by
     by_contra hne
     refine hmW' k0 (by omega) (hl1.sol.mono le_rfl fun x hx=>?_)
     have hx':=hb'.sub.2.2 hx;simp only[Finset.mem_insert]at hx'
     rcases hx' with rfl|hx'
     · exact Or.inl (Or.inl (by rw[← RZ_set];exact hne))
     · exact Or.inl (Or.inr hx')
   refine sfcLook1_sound X hTV (L - 1) K0 t z' r S1 hf hst1
     (fun w hw=>?_) k0 (by omega) hl1 (fun q hq hs'=>?_)
   · rcases hmem w hw with ⟨e1,e2⟩|h;rw[e1,e2,hfr];exact hcod w h
   · refine hmW' (q+1) (by omega) (.bi (d:=d) (a:=wa.s) (b:=wb.s) (Or.inl (Or.inr hb'.sub.1)) (Or.inl (Or.inr hb'.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
     rintro x ((hx|hx)|hx)
     · exact Or.inr (Or.inl (Or.inl hx))
     · have hx':=hb'.sub.2.2 hx;simp only[Finset.mem_insert]at hx'
       rcases hx' with rfl|hx';exact Or.inl rfl;exact Or.inr (Or.inl (Or.inr hx'))
     · exact Or.inr (Or.inr hx)
 have elim_not:∀ {S':Finset ℕ} {v':List W} {k0:ℕ} {a c:ℕ} {d:Bool} {S1 S2:Finset ℕ} {p0:ℕ × ℕ},
     k=k0+2 ->
     StOk (PZ Q) (tz Z) (lz Z) (L - 1) 1 (pL (Q.map fun e=>16+(L - 1 - 1 - e.2)) - sumc v') v' S' ->
     (∀ w ∈ v',w.r=RZ [] Z w.s)->2 ≤ v'.length ->
     Min (RZ [] Z) (mz Z) (tz Z) k 1 S'->(S':Set ℕ) ⊆ WZ [] Z ->
     Un (mz Z) a S' S1->Bi (RZ [] Z) d (a^^^mz Z) c S1 S2->Live (RZ [] Z) (mz Z) (tz Z) k0 0 S2 ->
     allow.any (Nat.beq a)=true->p0.2=1 ->
     sfcTopSym Ltab allow (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p0.1 p0.2 (L - 1) 1
       (pL (Q.map fun e=>16+(L - 1 - 1 - e.2)) - sumc v') v'=false->False:=by
   intro S' v' k0 a c d S1 S2 p0 hk0 hst hcod hlen hm' hSW' hu hb' hl2 hall hp02 htop;have hbl:Nat.ble v'.length 1=false:=by
     cases h:Nat.ble v'.length 1 with|false=>rfl|true=>have:=Nat.le_of_ble_eq_true h;omega
   unfold sfcTopSym at htop;rw[hbl]at htop;dsimp only at htop;rw[pos_eq]at htop;obtain⟨y,hFy,hyk⟩:=tst_sound X hst hm' (by omega);have hy:=(hFy _).symm.trans htop;beta_reduce at hy;have hy2:=(or_false' X hy).2;have hp02b:Nat.beq p0.2 1=true:=by simp[nBE,hp02]
   rw[bR,hp02b,cond_true]at hy2;change notsSym allow _ (mz Z) (pL (Q.map fun _=>16)) (L - 1 - 0 - y) v'.length _ v' v'=false at hy2;rw[notsSym_eq_nots]at hy2;have hl1:=hb'.live hl2;obtain⟨wa,hwa,rfl⟩:=hst.rep.mem.1 hu.sub.1;have hwa_f:wa ∈ v'.filter (fun w=>allow.any (Nat.beq w.s)):=lMF.2 ⟨hwa,hall⟩;obtain⟨K0,hK0⟩:∃ j,L - 1=j+2:=⟨L - 3,by omega⟩;have hstK:StOk (PZ Q) (tz Z) (lz Z) (K0+2) 1 (pL (Q.map fun e=>16+(L - 1 - 1 - e.2)) - sumc v') v' S':=by
     rw[← hK0];exact hst
   have hy2':nots (fun q z1 v1=>cv (pos 0) (lz Z) v1 (tst (pos 0) (lz Z) (K0+2 - 0) v1 fun y1 =>
       node (sL Ltab (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) (K0+2 - 2) 0) (pos 0) (lz Z) (mz Z)
         (pL (Q.map fun _=>16)) (K0+2 - 1 - 0 - y1) v1.length z1 v1 (pairsP q)))
       (mz Z) (pL (Q.map fun _=>16)) (K0+2 - 0 - y) v'.length (pL (Q.map fun e=>16+(L - 1 - 1 - e.2)) - sumc v') 0 v'
       (v'.filter (fun w=>allow.any (Nat.beq w.s)))=false:=by
     rw[← hK0];exact hy2
   have hm'1:Min (RZ [] Z) (mz Z) (tz Z) (k0+2) 1 S':=by rw[← hk0];exact hm'
   have hyk1:y=0\/(y=1/\v'.length+1=K0+2/\NK (RZ [] Z) (mz Z) (tz Z) (k0+2) 1 S'):=by
     rw[← hK0,← hk0];exact hyk
   obtain⟨z1,r1,hf1,hst1,hmem1⟩:=nots_sound X (k:=K0+1) hstK hm'1 (by omega) rfl
     (NK.sizeU hst.rep.card hm'1 (by omega) hu hl1 hyk1) hu hl1 hwa (by omega) hwa_f hy2'
   have hm1:=hu.min hl1 hm'1.2;have hf1:=cv_ok X hst1 hl1 hf1;obtain⟨y1,hF1,hy1⟩:=tst_sound X hst1 hm1 (by omega);have hf1:=(hF1 _).symm.trans hf1;beta_reduce at hf1;obtain⟨z',r,hf,hst2,hmem2⟩:=node_bi X hst1 hm1 (by omega) rfl rfl
     (NK.sizeB hst1.rep.card hm1 (by omega) hb' hl2 hy1) hb' hl2 (fun h xs hp a c ha hc hax hcy hxs=>by
       subst hxs;exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e=>hb'.1 (by rw[← hcy,← e];rfl)))) hf1
   have hcod1:Cod (RZ [] Z) r1:=fun w hw=>by
     rcases hmem1 w hw with h|h;exact Or.inl (by rw[h];rfl);exact Or.inr (hcod w h)
   have hcod2:Cod (RZ [] Z) r:=fun w hw=>by
     rcases hmem2 w hw with ⟨_,h⟩|h;exact Or.inl h;exact hcod1 w h
   exact sfcLook_sound X hTV (L - 1) K0 0 z' r S2 hf hst2 hcod2 k0 (by omega) (hb'.min hl2 hm1.2)
 have hSW2:((S.image mapS:Finset ℕ):Set ℕ) ⊆ WZ [] Z:=by
   intro x hx;obtain⟨y,hy,rfl⟩:=fMI.1 hx
   have:=mapS_WZ Z (hSW hy);rwa[hZ]at this
 have hl2:Live Z0 (mz Z) (tz Z) k t (S.image mapS):=by
   have:=hl.mapS (fun _ _ _ _=>al0 _ _ _);rwa[mapS_mz,mapS_tz,hZ]at this
 obtain⟨v1,hsub1,hlen1,hst1,hcod1,htop1⟩:=mk_setup S hSW hl;obtain⟨v2,hsub2,hlen2,hst2,hcod2,htop2⟩:=mk_setup (S.image mapS) hSW2 hl2;have hmW:∀ q < k,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) ({x|RZ [] Z x≠0} ∪ (S:Set ℕ))):=by
   rw[RZ_set];exact fun q hq hs=>lower q hq (hs.mono le_rfl (C_mono (Set.union_subset Set.Subset.rfl hSW)))
 obtain⟨_,hA2⟩:=avPermOk_spec hQ hA
 rcases front (RZ_R2 [] Z) hl hmW with hlR|⟨k0,d,a,b,S1,hk0,_,_,hb',hl1⟩
 · have hmR:Min (RZ [] Z) (mz Z) (tz Z) k t S:=⟨hlR,fun q hq hs=>lower q hq (hs.mono le_rfl (C_mono hSW))⟩
   rcases first_move k t S hmR (by rw[hst1.rep.card];exact hlen1) with
     ⟨k0,d,a,b,S1,_,hb',_⟩|⟨k0,t0,a,d,c,S1,S2,hk0,ht0,hu,hb',hl2'⟩|⟨_,t0,_,_,_,_,_,_,_,ht0,_,_,_,_,_⟩
   · have ha3:RZ [] Z a≠0:=by rw[RZ,if_pos (hSW hb'.sub.1)];decide
     have hb3:RZ [] Z b≠0:=by rw[RZ,if_pos (hSW hb'.sub.2.1)];decide
     obtain⟨_,_,_,_,hal⟩:=hb';exact RZ_R [] Z d a b ha3 hb3 hal
   · have ht00:t0=0:=by omega
     subst ht00;simp only[notSymFull,bAT,lAN,nBE,lAE,lMR,bOT]at hN;obtain⟨⟨p0,hp0M,hp02⟩,hall_i⟩:=hN;obtain⟨wa,hwa,rfl⟩:=hst1.rep.mem.1 hu.sub.1;obtain⟨i,hi,heqi⟩:=List.mem_iff_getElem.1 (hsub1.subset hwa);have hwa_nth:sNW av i=wa:=by rw[sfcNthW_eq_getD,lGD,lGE hi];exact heqi
     rcases hall_i i hi with ⟨j,hj,hji⟩|⟨j,hj,hji⟩
     · have hall:allow.any (Nat.beq wa.s)=true:=lAN.2 ⟨(sNW av j).s,lMM.2 ⟨j,hj,rfl⟩,by simp[nBE,← hji,hwa_nth]⟩
       exact elim_not hk0 (ht ▸ hst1) hcod1 hlen1 (ht ▸ hmR) hSW hu hb' hl2' hall hp02 (ht ▸ htop1 p0 hp0M)
     · have hall:allow.any (Nat.beq (mapS wa.s))=true:=by
         refine lAN.2 ⟨(sNW av j).s,lMM.2 ⟨j,hj,rfl⟩,?_⟩
         simp only[nBE];rw[← hji,(hA2 i hi).2.2,hwa_nth];rfl
       have hAl_eq:∀ d x y,Al (RZ [] Z) d x y->Al (RZ [] Z) d (mapS x) (mapS y):=fun d x y h=>by
         unfold Al at h ⊢;rwa[mapS_RZ hZ,mapS_RZ hZ]
       have hmR2:Min (RZ [] Z) (mz Z) (tz Z) k t (S.image mapS):=by
         refine⟨?_,fun q hq hs=>lower q hq (hs.mono le_rfl (C_mono hSW2))⟩
         have:=hmR.1.mapS hAl_eq;rwa[mapS_mz,mapS_tz,hZ]at this
       have hu2:Un (mz Z) (mapS wa.s) (S.image mapS) (S1.image mapS):=by
         obtain⟨U,e1,e2⟩:=hu
         refine⟨U.image mapS,by rw[e1,Finset.image_insert],by rw[e2,Finset.image_insert,mapS_xor,mapS_mz,hZ]⟩
       have hb2:Bi (RZ [] Z) d (mapS wa.s^^^mz Z) (mapS c) (S1.image mapS) (S2.image mapS):=by
         obtain⟨hne,U,e1,e2,hal⟩:=hb'
         refine⟨fun e=>hne (mapS_inj (by rwa[mapS_xor,mapS_mz,hZ])),U.image mapS,?_,?_,?_⟩
         · rw[e1,Finset.image_insert,Finset.image_insert,mapS_xor,mapS_mz,hZ]
         · rw[e2,Finset.image_insert,mapS_op,mapS_xor,mapS_mz,hZ]
         · have h1:=hAl_eq d (wa.s^^^mz Z) c hal;rwa[mapS_xor,mapS_mz,hZ]at h1
       have hl2'':Live (RZ [] Z) (mz Z) (tz Z) k0 0 (S2.image mapS):=by
         have:=hl2'.mapS hAl_eq;rwa[mapS_mz,mapS_tz,hZ]at this
       exact elim_not hk0 (ht ▸ hst2) hcod2 hlen2 (ht ▸ hmR2) hSW2 hu2 hb2 hl2'' hall hp02 (ht ▸ htop2 p0 hp0M)
   · omega
 · obtain⟨wa,hwa,rfl⟩:=hst1.rep.mem.1 hb'.sub.1
   obtain⟨wb,hwb,rfl⟩:=hst1.rep.mem.1 hb'.sub.2.1;obtain⟨i,hi,heqi⟩:=List.mem_iff_getElem.1 (hsub1.subset hwa);obtain⟨j,hj,heqj⟩:=List.mem_iff_getElem.1 (hsub1.subset hwb);have hwa_nth:sNW av i=wa:=by rw[sfcNthW_eq_getD,lGD,lGE hi];exact heqi
   have hwb_nth:sNW av j=wb:=by rw[sfcNthW_eq_getD,lGD,lGE hj];exact heqj
   have hij:i≠j:=fun e=>hb'.1 (by rw[← hwa_nth,← hwb_nth,e]);simp only[mSymFull,lAE,lMR,bOT,nBE,lAN]at hM
   rcases hM i hi j hj with heq|⟨p,hpM,hpb|hpb⟩
   · exact absurd heq hij
   · rw[hwa_nth,hwb_nth]at hpb
     exact elim_bi hk0 hst1 hcod1 hlen1 hl hSW hb' hl1 hpb (htop1 p hpM)
   · rw[(hA2 i hi).2.2,(hA2 j hj).2.2,hwa_nth,hwb_nth]at hpb
     have hb2:Bi Z0 d (mapS wa.s) (mapS wb.s) (S.image mapS) (S1.image mapS):=by
       obtain⟨hne,U,e1,e2,_⟩:=hb';exact⟨fun e=>hne (mapS_inj e),U.image mapS,by rw[e1,Finset.image_insert,Finset.image_insert],
         by rw[e2,Finset.image_insert,mapS_op],al0 _ _ _⟩
     have hl1':Live Z0 (mz Z) (tz Z) k0 t (S1.image mapS):=by
       have:=hl1.mapS (fun _ _ _ _=>al0 _ _ _);rwa[mapS_mz,mapS_tz,hZ]at this
     exact elim_bi hk0 hst2 hcod2 hlen2 hl2 hSW2 hb2 hl1' hpb (htop2 p hpM)
end
end sfc_bin
end BinarySearch
def sU1 (w mk:ℕ):ℕ->ℕ->List ℕ->List ℕ
 | 0,_,acc=>acc
 | n+1,x,acc=>sU1 w mk n (Nat.shiftRight x w) (Nat.land x mk :: acc)
def sU (bs:List (ℕ × ℕ × ℕ)):List ℕ :=
 bs.foldr (fun t acc=>sU1 t.1 (Nat.sub (Nat.shiftLeft 1 t.1) 1) t.2.1 t.2.2 acc) []
lemma imp_batch {P:List (ℕ × ℕ)} (hP:∀ e ∈ P,Imp [] e.1 e.2)
   (S:List (ℕ × ℕ)) (hS:S.all (fun e=>okE [] (pr P e.1) e)=true) :
   ∀ e ∈ S,Imp [] e.1 e.2:=fun e he =>
 imp_okE (Or.inl rfl) (lAE.1 hS e he) (fun x hx=>hP x (mF hx))
lemma grade_batch {G:List (ℕ × ℕ)} (hG:∀ e ∈ G,HasGrade 1 e)
   (S:List (ℕ × ℕ)) (hI:∀ e ∈ S,Imp [] e.1 e.2)
   (hS:S.all (fun e=>gradeTest 1 G e)=true) :
   ∀ e ∈ S,HasGrade 1 e:=fun e he =>
 checkedGrade (hI e he) (fun x hx=>by simpa[gradedRow] using hG x hx) (lAE.1 hS e he)
lemma sym_imp_batch {S T:List (ℕ × ℕ)} (hS:∀ e ∈ S,Imp [] e.1 e.2)
   (hT:T.all (fun e=>S.any (fun s=>Nat.beq s.1 e.1&&Nat.beq s.2 e.2) ||
     (Nat.blt e.1 256&&S.any (fun s=>Nat.beq s.1 (sigZ e.1)&&Nat.beq s.2 e.2)))=true) :
   ∀ e ∈ T,Imp [] e.1 e.2:=by
 intro e he;have h:=lAE.1 hT e he;simp only[bOT,bAT,lAN,nBE,nLT]at h
 rcases h with ⟨s,hs,h1,h2⟩|⟨hlt,s,hs,h1,h2⟩
 · have hi:=hS s hs;rwa[h1,h2]at hi
 · have hi:=hS s hs;rw[h1,h2]at hi
   have:=sym_imp (sigZ_lt hlt) hi;rwa[sigZ_invol hlt]at this
lemma sym_grade_batch {S T:List (ℕ × ℕ)} (hS:∀ e ∈ S,HasGrade 1 e)
   (hT:T.all (fun e=>S.any (fun s=>Nat.beq s.1 e.1&&Nat.beq s.2 e.2) ||
     (Nat.blt e.1 256&&S.any (fun s=>Nat.beq s.1 (sigZ e.1)&&Nat.beq s.2 e.2)))=true) :
   ∀ e ∈ T,HasGrade 1 e:=by
 intro e he;have h:=lAE.1 hT e he;simp only[bOT,bAT,lAN,nBE,nLT]at h
 rcases h with ⟨s,hs,h1,h2⟩|⟨hlt,s,hs,h1,h2⟩
 · have hi:=hS s hs;cases e;cases s;simp only at h1 h2;subst h1 h2;exact hi
 · have hi:=hS s hs;cases s;simp only at h1 h2;subst h1 h2
   have:=sym_grade (sigZ_lt hlt) hi;rwa[sigZ_invol hlt]at this
lemma chk_t2_batch {Q:List (ℕ × ℕ)} {Z L:ℕ}
   (h:(List.range (L - 2)).all (fun d=>chk [] Q Z (L - 1) (d+2) FF 1 == false)=true) :
   ∀ t < L,2 ≤ t->∃ M:List (ℕ × ℕ),mFull M=true/\∀ p ∈ M,chk [] Q Z (L - 1) t p.1 p.2=false:=by
 intro t ht h2;have hc:=lAE.1 h (t - 2) (lMR.2 (by omega));simp only[beq_iff_eq,show t - 2+2=t by omega]at hc
 exact⟨[(FF,1)],ffull,fun p hp=>by simp only[List.mem_singleton]at hp;subst hp;exact hc⟩
def P5:List (ℕ × ℕ):=[]
abbrev G5:=P5
lemma P5ok:∀ e ∈ P5,Imp [] e.1 e.2:=by simp [P5]
lemma G5ok:∀ e ∈ G5,HasGrade 1 e:=by simp [G5,P5]
def P3c:List (ℕ × ℕ):=[(7,7),(11,7),(13,7),(14,7),(19,7),(21,8),(22,8),(25,7),(26,7),(28,7),(41,7),(42,7),(44,7),(56,5),(67,7),(69,8),(70,8),(73,7),(74,7),(76,7),(81,7),(82,7),(84,8),(88,5),(104,6),(131,7),(133,7),(134,7),(137,7),(138,7),(140,7),(145,8),(146,7),(148,8),(152,6),(168,5),(193,6),(194,7),(196,7),(200,5),(208,5)]
set_option maxHeartbeats 0 in
lemma P3cok:∀ e ∈ P3c,Imp [] e.1 e.2:=imp_batch P5ok P3c (by decide +kernel)
set_option maxHeartbeats 0 in
lemma G3cok:∀ e ∈ P3c,HasGrade 1 e:=grade_batch G5ok P3c P3cok (by decide +kernel)
def P3:List (ℕ × ℕ):=[(7,7),(11,7),(13,7),(14,7),(19,7),(21,8),(22,8),(25,7),(26,7),(28,7),(35,7),(37,7),(38,7),(41,7),(42,7),(44,7),(49,7),(50,7),(52,7),(56,5),(67,7),(69,8),(70,8),(73,7),(74,7),(76,7),(81,7),(82,7),(84,8),(88,5),(97,7),(98,7),(100,7),(104,6),(112,5),(131,7),(133,7),(134,7),(137,7),(138,7),(140,7),(145,8),(146,7),(148,8),(152,6),(161,7),(162,7),(164,7),(168,5),(176,6),(193,6),(194,7),(196,7),(200,5),(208,5),(224,5)]
abbrev G3:=P3
set_option maxHeartbeats 0 in
lemma P3ok:∀ e ∈ P3,Imp [] e.1 e.2:=sym_imp_batch P3cok (by decide +kernel)
set_option maxHeartbeats 0 in
lemma G3ok:∀ e ∈ G3,HasGrade 1 e:=sym_grade_batch G3cok (by decide +kernel)
def P2a:List (ℕ × ℕ):=[(3,10),(5,10),(6,10),(9,10),(10,10),(12,10),(17,10),(18,10),(20,10),(24,9),(40,9)]
def P2b:List (ℕ × ℕ):=[(65,10),(66,10),(68,10),(72,9),(80,8),(129,10),(130,10),(132,10),(136,9),(144,9),(192,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma P2aok:∀ e ∈ P2a,Imp [] e.1 e.2:=imp_batch P3ok P2a (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma P2bok:∀ e ∈ P2b,Imp [] e.1 e.2:=imp_batch P3ok P2b (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma G2aok:∀ e ∈ P2a,HasGrade 1 e:=grade_batch G3ok P2a P2aok (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma G2bok:∀ e ∈ P2b,HasGrade 1 e:=grade_batch G3ok P2b P2bok (by decide +kernel)
def P2:List (ℕ × ℕ):=[(3,10),(5,10),(6,10),(9,10),(10,10),(12,10),(17,10),(18,10),(20,10),(24,9),(33,10),(34,10),(36,10),(40,9),(48,9),(65,10),(66,10),(68,10),(72,9),(80,8),(96,9),(129,10),(130,10),(132,10),(136,9),(144,9),(160,9),(192,8)] ++ P3
abbrev G2:=P2
set_option maxHeartbeats 0 in
lemma P2ok:∀ e ∈ P2,Imp [] e.1 e.2:=by
 intro e he;rcases List.mem_append.1 he with h|h
 · exact sym_imp_batch (S:=P2a++P2b) (fun x hx=>by rcases List.mem_append.1 hx with h1|h2;exact P2aok x h1;exact P2bok x h2) (by decide +kernel) e h
 · exact P3ok e h
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma G2ok:∀ e ∈ G2,HasGrade 1 e:=by
 intro e he;rcases List.mem_append.1 he with h|h
 · exact sym_grade_batch (S:=P2a++P2b) (fun x hx=>by rcases List.mem_append.1 hx with h1|h2;exact G2aok x h1;exact G2bok x h2) (by decide +kernel) e h
 · exact G3ok e h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_4:Imp [] 4 12:=imp_okE (e:=(4,12)) (Q:=pr P2 4) (Or.inl rfl) (by decide +kernel) (fun e he=>P2ok e (mF he))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_4:HasGrade 1 (4,12):=checkedGrade (before:=G2) (e:=(4,12)) p_4 (fun e he=>by simpa [gradedRow] using G2ok e he) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_8:Imp [] 8 12:=imp_okE (e:=(8,12)) (Q:=pr P2 8) (Or.inl rfl) (by decide +kernel) (fun e he=>P2ok e (mF he))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_8:HasGrade 1 (8,12):=checkedGrade (before:=G2) (e:=(8,12)) p_8 (fun e he=>by simpa [gradedRow] using G2ok e he) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_64:Imp [] 64 12:=imp_okE (e:=(64,12)) (Q:=pr P2 64) (Or.inl rfl) (by decide +kernel) (fun e he=>P2ok e (mF he))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_64:HasGrade 1 (64,12):=checkedGrade (before:=G2) (e:=(64,12)) p_64 (fun e he=>by simpa [gradedRow] using G2ok e he) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_128:Imp [] 128 12:=imp_okE (e:=(128,12)) (Q:=pr P2 128) (Or.inl rfl) (by decide +kernel) (fun e he=>P2ok e (mF he))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_128:HasGrade 1 (128,12):=checkedGrade (before:=G2) (e:=(128,12)) p_128 (fun e he=>by simpa [gradedRow] using G2ok e he) (by decide +kernel)
abbrev Q16:=pr P2 16
def avP16:List ℕ:=[0,1,2,3,5,4,6]
def qp16:List ℕ:=[0,1,2,4,3,5,6,7,8,9,13,14,15,10,11,12,16,17,18,19,21,20,22,23,24,26,25,27]
def alN16:List ℕ:=[0,1,2,3,4,6]
lemma hZ16:sigZ 16=16:=by decide
set_option maxHeartbeats 0 in
lemma hp16:pOk 16 Q16=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hQ16:qPermOk Q16 qp16=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hA16:avPermOk (avl (PZ Q16) (mz 16) (rawL [])) avP16=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hB16:(avl (PZ Q16) (mz 16) (rawL [])).length ≤ 15:=by decide +kernel
lemma xP16:Ctx (PZ Q16) (lz 16) (mz 16) (pL (Q16.map fun _=>16)) (tz 16):=mkCtx hp16
def b_a_0:ℕ × List ℕ:=(127,sU [(36,1,0x254f54113),(44,5,0x59658b505915965475419154e58b5059154e54b441915db54b54191),(48,3,0x259654b44191259654744191254c54f50590)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_a_0:sBV (Q16) 16 11 avP16 b_a_0:=sAV xP16 hZ16 hQ16 hA16 (by decide) hB16 (sBn) (by decide +kernel)
def b_a_1:ℕ × List ℕ:=(127,sU [(32,1,0x54f50513),(36,7,0x359744113259750513254744113254f44113254b44113354b54113159754113)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_a_1:sBV (Q16) 16 11 avP16 b_a_1:=sAV xP16 hZ16 hQ16 hA16 (by decide) hB16 (sBc v_a_0 (sBn)) (by decide +kernel)
def bs_a:List (ℕ × List ℕ):=[b_a_0,b_a_1]
lemma bsOk_a:∀ b ∈ bs_a,sBV (Q16) 16 11 avP16 b:=sBc v_a_0 (sBc v_a_1 (sBn))
def M_a:List (ℕ × ℕ):=[(0x40100000010401040000000000404000010000000004004010100,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_a_0:sCB bs_a (Q16) 16 11 0 0x40100000010401040000000000404000010000000004004010100 0 avP16 alN16=false:=by decide +kernel
lemma rAll_a:∀ p ∈ M_a,sCB bs_a (Q16) 16 11 0 p.1 p.2 avP16 alN16=false:=fun p hp=>by simp only [M_a,List.mem_singleton] at hp;subst hp;exact r_a_0
def b_b_0:ℕ × List ℕ:=(127,sU [(36,5,0x259750533359744133159754133254b44133254744133)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_b_0:sBV (Q16) 16 11 avP16 b_b_0:=sAV xP16 hZ16 hQ16 hA16 (by decide) hB16 (sBn) (by decide +kernel)
def bs_b:List (ℕ × List ℕ):=[b_b_0]
lemma bsOk_b:∀ b ∈ bs_b,sBV (Q16) 16 11 avP16 b:=sBc v_b_0 (sBn)
def M_b:List (ℕ × ℕ):=[(0x40100000010401040000000000404000010000000004004010100,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_b_0:sCB bs_b (Q16) 16 11 1 0x40100000010401040000000000404000010000000004004010100 1 avP16 alN16=false:=by decide +kernel
lemma rAll_b:∀ p ∈ M_b,sCB bs_b (Q16) 16 11 1 p.1 p.2 avP16 alN16=false:=fun p hp=>by simp only [M_b,List.mem_singleton] at hp;subst hp;exact r_b_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_16:Imp [] 16 12:=by
 refine imp_of_sym (Q:=pr P2 16) (Z:=16) (L:=12) hp16 (by decide) (fun e he=>P2ok e (mF he)) (fun t _ ht1=>?_) (chk_t2_batch (by decide +kernel))
 interval_cases t
 · exact sfc_imp_t (by decide) hp16 (by decide) hZ16 hQ16 hA16 (fun e he=>P2ok e (mF he)) bsOk_a (by decide) (by decide +kernel) (Or.inl rfl) rAll_a
 · exact sfc_imp_t (by decide) hp16 (by decide) hZ16 hQ16 hA16 (fun e he=>P2ok e (mF he)) bsOk_b (by decide) (by decide +kernel) (Or.inr (by decide +kernel)) rAll_b
def b_c_0:ℕ × List ℕ:=(127,sU [(36,2,0x250a54934254344134),(44,1,0x596547541b3),(48,2,0x258e54b441b3254c54f505b2),(56,3,0x54c54e58b5063058e58a5474423159658a54744231)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_c_0:BinarySearch.sBV (Q16) 16 12 1 avP16 b_c_0:=BinarySearch.sAV xP16 hZ16 hQ16 hA16 (by decide) hB16 (BinarySearch.sBn) (by decide +kernel)
def b_c_1:ℕ × List ℕ:=(127,sU [(44,5,0x59658b505b354e54b441b354e58b505b35db54b541b359354b541b3),(48,3,0x259654b441b3258a547441b32596547441b3)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_c_1:BinarySearch.sBV (Q16) 16 12 1 avP16 b_c_1:=BinarySearch.sAV xP16 hZ16 hQ16 hA16 (by decide) hB16 (BinarySearch.sBc v_c_0 (BinarySearch.sBn)) (by decide +kernel)
def b_c_2:ℕ × List ℕ:=(127,sU [(32,1,0x54f50535),(36,8,0x359744135254b44135159754135254744135259750535254f44135254f54135258f50535)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_c_2:BinarySearch.sBV (Q16) 16 12 1 avP16 b_c_2:=BinarySearch.sAV xP16 hZ16 hQ16 hA16 (by decide) hB16 (BinarySearch.sBc v_c_0 (BinarySearch.sBc v_c_1 (BinarySearch.sBn))) (by decide +kernel)
def bs_c:List (ℕ × List ℕ):=[b_c_0,b_c_1,b_c_2]
lemma bsOk_c:∀ b ∈ bs_c,BinarySearch.sBV (Q16) 16 12 1 avP16 b:=BinarySearch.sBc v_c_0 (BinarySearch.sBc v_c_1 (BinarySearch.sBc v_c_2 (BinarySearch.sBn)))
def M_c:List (ℕ × ℕ):=[(0x40100000010401040000000000404000010000000004004010100,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_c_0:BinarySearch.sCB bs_c (Q16) 16 12 1 0x40100000010401040000000000404000010000000004004010100 1 avP16 alN16=false:=by decide +kernel
lemma rAll_c:∀ p ∈ M_c,BinarySearch.sCB bs_c (Q16) 16 12 1 p.1 p.2 avP16 alN16=false:=fun p hp=>by simp only [M_c,List.mem_singleton] at hp;subst hp;exact r_c_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_16:HasGrade 1 (16,12):=by
 apply gradeFromFloor (t:=1) p_16 (by decide +kernel) (by decide +kernel)
 intro S sw hl
 exact BinarySearch.rejectMinimum_sym (Q:=pr G2 16) (L:=13) rfl hp16 (by decide) (by decide) hZ16 hQ16 hA16 (fun e he=>G2ok e (mF he)) sw hl p_16 bsOk_c (by decide) (by decide +kernel) (by decide +kernel) rAll_c
abbrev Q1:=pr P2 1
def avP1:List ℕ:=[0,1,2,3,5,4,6]
def qp1:List ℕ:=[0,1,4,3,2,5,6,7,13,14,10,11,16,8,9,15,12,17,18,21,20,19,22,23,26,25,24,27]
def alN1:List ℕ:=[0,1,2,3,4,6]
lemma hZ1:sigZ 1=1:=by decide
set_option maxHeartbeats 0 in
lemma hp1:pOk 1 Q1=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hQ1:qPermOk Q1 qp1=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hA1:avPermOk (avl (PZ Q1) (mz 1) (rawL [])) avP1=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hB1:(avl (PZ Q1) (mz 1) (rawL [])).length ≤ 15:=by decide +kernel
lemma xP1:Ctx (PZ Q1) (lz 1) (mz 1) (pL (Q1.map fun _=>16)) (tz 1):=mkCtx hp1
def b_d_0:ℕ × List ℕ:=(127,sU [(36,4,0x35475851435435811435434811435474c514),(44,42,0x543553441925035cf441925435d34419250354f44192583597441925835d7441926035d744192613553581925d3553541925835d7541926035d75419260f54f585926075db5059258754f4c592583553481926035d3481926075cf4c5925475d74c5924c354f4419258f5db50d9258b5db509924c35cf441925435d744192503553441925475974c5925035d344192543597481925435d748192543597441925475d7485925435d7541925435d74c1925035d348192507553485925875db50592503553481925435974c1925075d3485924c350f4419254b5974c99254b5d74c99254759748592),(48,78,0x354250b4419235424c74419215835974419225db54b5819335965cf4819335da54f4819335da5534c59335965d34c59325ca50b44192254a50b4419225c64c74419225464c74419225c65474419225425cf4819225ca54b44192258654744192258a54b44192258254f4819225c254f48192258e54f4819225865534c59225c65534c59225925534c59225465d34c592350e5cb44193161b50f5859335db50f44193361b50f4419325ce59350d9225ca58f5099225825534c19225c25534c19225465cf4859225c654f48592258654f4859226075434419225425d34c19225c254b4419225cd50f4c592254d50f4c59225425c74419225425cb4419225c25475419225c25474419225c658b5059225825474419225d65975059225ce50f48192254e50f48192258254b4419225d55975419225cd54f50592254f59758d9225d159354192258f5db50d9225c159754192254b59758992258b5db5099225865d750592258d54f5059225c65975059225024c74419224c250b4419235db5cf4c19335db5d348593361f55348593361f54f4c19316135cb5419315d754b54193159354b54193159354b58193161754b5819325ce54f48592354e5c74419335d254b4419335ce5474419325d25534c192261b5974c993),(56,61,0x54e54a4c7442115ce5ca4c7442115d250a5c74421155250a547442115d55525cf50a1159555258f50a1159658a5474421150e50a4c7442115815d65cb442105d654a5c7442115d65ca547442115da5d658b50611595552547542115da5d6547542115d55925c7542115d95965c7542115c55da5d7506105c65da597506105c25d95975421058061f5d7542105da5965cb506115d154e5cb5061159154e58b5061161a60f54b482115815d65c7442105c25d654b442105da5cf54b4821158259654b442105825965474421061f50a5c7542115db50a547542115c25d6547442105ca5d658b506105db5ca547542115815d65c7542105c65d65475421061e61b5974c21161e61b5974861161f5525c7542115db5ce58b5061161b58e5cb5061155254e50b4861155254e507482115d25ce507482115d65965cb506105db5d2547542115d25ce50b48611591552547542105d55965c7542105d15925c75421058d54e58b506105cd54e5cb5061061b5965cb4421161b5965c74421161d5db5cb5421161b5ca5475421161f54a5c75421165f5db5cb4821161a60f54b542116635975cb5421161a5cf54b58211),(60,49,0x34d45da5d75521034945da5d755210259650a54744211258459658b5061015d650a5c74421125d650a5474421125845d65cb50610259654a4c74421125805965475421015d65ca4c74421125d654a4c74421115835964c744210158359650b44210359650a5c74421135da54a4c74421135da50a54744211259459654754210259459658b5061035965ca4c74421115525ca5474421125965ca5474421115da5d65474421125da5965474421125da59654b4421115da5d654b4421135d954e54b4421135d95d25c74421135d95525474421135d95ce5cb4421115d954e5cb50611261a5cf54b48211161b50a5c754211161e60f54b4821115db50a5c75421125da60f54b48211261b50a54754211161f54e5cb44211161d5d75cb5421125db5d254744211261b59254744211161f5525c74421115975ca5475421135925ca5474421125db5ce54b44211261b58e54b44211261b59650748211261b59650b4861125480c65534c610254810254f48210),(68,2,0x61e61b59650b4428f61e61b5964c74428f)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_d_0:sBV (Q1) 1 12 avP1 b_d_0:=sAV xP1 hZ1 hQ1 hA1 (by decide) hB1 (sBn) (by decide +kernel)
def b_d_1:ℕ × List ℕ:=(127,sU [(36,23,0x354f54115359350515354f5811535cf5411535d35051534cb5411535d74c91534cb5811535434411435cb4c115354b4c115350f58115350f54115350f5051535974c915350f5851534cb4c11525034411424c34411425c74c51425474c51425c348114254348114),(44,23,0x59658b505935d65cb505935da5c754193596547541935db54b5419361f5cb5419361f5d75419361b5975819361b5975859361b54b581936135cb4819361750b5819359354b481935d750b541936175535899359754f4c5936175cf4c59361354f585935d7553541936175535819355350b481936175cf4c19359754f4c193),(48,122,0x15d65cb44193154e54b4419315ce5cb4419315d25c744193254a4c74419325ca4c744193250a54744193155254744193250a5c74419325da5975059315da5d75059325d959754193250a4c744193255250b4419325ce4c744193254e4c74419325d250b44193254a5c74419335da54744193258a5474419325d55535099325955535099315d25cf5099315525cf50993155258f5099325ca5474419325d65474419315d65c744193259654b4419325d654b4419325965474419325965cb5059315d65c75419315965c75419335da54b44193154e58b5059335965c74419315d25c75419315925c75419315ce5cb5059315525475419315da5cb5059335965cb44193155254f48193154e5cb5059335d95cf5859315db5cb5419315d25cf4819335d95d35819325d154f50593358e54b4419335db50b5819325d658b5059335d25474419335d959354193361b50b5419325d559354193354e5cb4419335525c744193259154f5059325d654754193361f54b48193161b5cb5419335ce54b4419335925474419335d954f5059335db5cb4819335525cb44193261b54b48193161b50b58193261f50b5419315db50b5419325db54b4819335d65074819335d650b48593161b5cb4819325db5cf50593161f55358593255250748193261b58f50593161f5d74c19335d254754193161f55358193261f54b5419325d250748193254e50b4859325ce50b4859335525c754193358e5cb5059315db5d35419335ce58b50593261b54b54193161f5d74859315d25cf48593155254f4859335db5cf44193361f54f4419325ce50748193361f55344193261f5535419335db5d344193250e4c744193254e5074819325d250b48593255250b48593150e50b44193350a5c754193260f54b48193350a5475419315d75cb5419325cf54b48193260f54b54193354a5c754193161f54f5859325ce54f4819225d25534c592359650b4859335965074819335975cb54193161f54b58193261b5974c193261b59748593),(56,3,0x61e61b5974c61161e61b5974821161e61b59744211),(60,4,0x161f5d64c744211261b5964c744211161f5d650b44211261b59650b44211)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_d_1:sBV (Q1) 1 12 avP1 b_d_1:=sAV xP1 hZ1 hQ1 hA1 (by decide) hB1 (sBc v_d_0 (sBn)) (by decide +kernel)
def b_d_2:ℕ × List ℕ:=(127,sU [(36,69,0x254744115254b4411515d75851525c74411535975851525cb44115359758115359758d1535975891515d75811535db5051535d75411535db50915354f4411535534411525c75411535db50d1525cb5051535cb54115354b5811535535851525d75051525975051515975411525db5411535cf4411535d34411535974c11535974851515d35811515cf58515159354115154f5051525d350d1525cf5091535cf4c515355348115354b54115354f58515350b4811535d34811535535811535cf50515358f5051535d354115354f4c515355354115350b54115355358915354b48115350b5811535d35091535935091535cb4811535d74851535d74c115350f4411525534c515254f48115254f4851525534c11525cf4811515535091515d35891525d34c51535534851535d34851535cf4c115354f4c115),(44,1,0x5da5d755193),(48,10,0x35d64c74419335d650b44193359650b4419335964c744193161f5d74c593161f5d748193261b5974c593261b59744193261b59748193161f5d744193)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_d_2:sBV (Q1) 1 12 avP1 b_d_2:=sAV xP1 hZ1 hQ1 hA1 (by decide) hB1 (sBc v_d_0 (sBc v_d_1 (sBn))) (by decide +kernel)
def b_d_3:ℕ × List ℕ:=(127,sU [(36,9,0x35d74411535974411535974c51524c744115250b4411525d75511535974811535d74811535d74c515)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_d_3:sBV (Q1) 1 12 avP1 b_d_3:=sAV xP1 hZ1 hQ1 hA1 (by decide) hB1 (sBc v_d_0 (sBc v_d_1 (sBc v_d_2 (sBn)))) (by decide +kernel)
def bs_d:List (ℕ × List ℕ):=[b_d_0,b_d_1,b_d_2,b_d_3]
lemma bsOk_d:∀ b ∈ bs_d,sBV (Q1) 1 12 avP1 b:=sBc v_d_0 (sBc v_d_1 (sBc v_d_2 (sBc v_d_3 (sBn))))
def M_d:List (ℕ × ℕ):=[(0x1000000400000004000401000500400100050040010001014,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_d_0:sCB bs_d (Q1) 1 12 0 0x1000000400000004000401000500400100050040010001014 0 avP1 alN1=false:=by decide +kernel
lemma rAll_d:∀ p ∈ M_d,sCB bs_d (Q1) 1 12 0 p.1 p.2 avP1 alN1=false:=fun p hp=>by simp only [M_d,List.mem_singleton] at hp;subst hp;exact r_d_0
def b_e_0:ℕ × List ℕ:=(127,sU [(36,53,0x250b4413524c74413525d34c53525534c535254f4813525cf4813535db50d3535db50935355358535359350535354f58135354f5413525d350d3515d35893515535093525cf50935159354135154f5053515d35813515cf5853525434813425c34813425474c53425034413424c34413425c74c53425034813425074853425074813525534c13525d34c13525cf48535254f48535250b4853525d35513425434c13425cf50d34258f50d3425c75053425875053425435413425c35413425cb4c93425434413425c344134258b5093425cb5093425c74853425474853425c34c134254b4c934150f4c535250f48135),(44,10,0x5da5c7541b3596547541b35d65cb505b359658b505b361b597581b361f5d7541b361b597585b361f5cb541b361b54b581b35db54b541b3),(48,27,0x25d6547541b32596547441b315965c7541b325d6547441b3254a5c7441b315d65c7441b325d658b505b325965cb505b315d65c7541b315da5cb505b325ca547441b315d65cb441b3258a547441b325d654b441b3259654b441b325da597505b315da5d7505b325d9597541b3261b5974c9b325db5d3505b3260f54b4c1b325db54b4c1b3161b5cb4c1b334ca5c7541b315db4cb541b315db5cf541b3161b4cb581b3),(56,2,0x61e61b5974823161e61b5974c631)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_e_0:sBV (Q1) 1 12 avP1 b_e_0:=sAV xP1 hZ1 hQ1 hA1 (by decide) hB1 (sBn) (by decide +kernel)
def b_e_1:ℕ × List ℕ:=(127,sU [(36,34,0x35974813535d74c53535974c53535d74813525db5413525d75053525c75413525cb5053525474413525cb4413535974413525c744135254b4413535d74413515d75813535cf54135354b4c13535d35053534cb5413515d75853535d75413535975813535db50535359758535354b5813535d74853535cb54135354b5413535d74c93535d74c135159754135259750535359758935359758d35),(44,1,0x5da5d7551b3)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_e_1:sBV (Q1) 1 12 avP1 b_e_1:=sAV xP1 hZ1 hQ1 hA1 (by decide) hB1 (sBc v_e_0 (sBn)) (by decide +kernel)
def b_e_2:ℕ × List ℕ:=(127,sU [(36,1,0x25d755135)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_e_2:sBV (Q1) 1 12 avP1 b_e_2:=sAV xP1 hZ1 hQ1 hA1 (by decide) hB1 (sBc v_e_0 (sBc v_e_1 (sBn))) (by decide +kernel)
def bs_e:List (ℕ × List ℕ):=[b_e_0,b_e_1,b_e_2]
lemma bsOk_e:∀ b ∈ bs_e,sBV (Q1) 1 12 avP1 b:=sBc v_e_0 (sBc v_e_1 (sBc v_e_2 (sBn)))
def M_e:List (ℕ × ℕ):=[(0x1000000400000004000401000500400100050040010001014,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_e_0:sCB bs_e (Q1) 1 12 1 0x1000000400000004000401000500400100050040010001014 1 avP1 alN1=false:=by decide +kernel
lemma rAll_e:∀ p ∈ M_e,sCB bs_e (Q1) 1 12 1 p.1 p.2 avP1 alN1=false:=fun p hp=>by simp only [M_e,List.mem_singleton] at hp;subst hp;exact r_e_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_1:Imp [] 1 13:=by
 refine imp_of_sym (Q:=pr P2 1) (Z:=1) (L:=13) hp1 (by decide) (fun e he=>P2ok e (mF he)) (fun t _ ht1=>?_) (chk_t2_batch (by decide +kernel))
 interval_cases t
 · exact sfc_imp_t (by decide) hp1 (by decide) hZ1 hQ1 hA1 (fun e he=>P2ok e (mF he)) bsOk_d (by decide) (by decide +kernel) (Or.inl rfl) rAll_d
 · exact sfc_imp_t (by decide) hp1 (by decide) hZ1 hQ1 hA1 (fun e he=>P2ok e (mF he)) bsOk_e (by decide) (by decide +kernel) (Or.inr (by decide +kernel)) rAll_e
def b_f_0:ℕ × List ℕ:=(127,sU [(36,4,0x35434813635474c536354b58936354f58d36),(44,49,0x418174419408181758594041817581940818174c59410181758d940c181758994041817481944c350f441b45435d3441b4543553441b450354f441b45035cf441b45475974c5b4543597441b458b5db509b45475d74c5b458f5db50db45435d7441b45435d7481b4543597481b45035d3441b4503553441b44c35cf441b44c354f441b4503553481b45035d3481b4507553485b45075d3485b454b5d74c9b454b5974c9b45435d74c1b45435974c1b45875db505b45475d7485b4547597485b45435d7541b4583597441b45835d7441b46035d7441b45835d7541b45d3553541b4613553581b460f54f585b46075db505b46035d7541b46075cf4c5b458754f4c5b4583553481b46035d3481b4),(48,92,0x259580344194354250b441b435424c7441b41583597441b435965cf481b535da54f481b535965d34c5b535da5534c5b51587597585b41583597581b425464c7441b4254a50b441b425c64c7441b425ca50b441b434915d3595b434d15d3595b425865534c5b425465d34c5b42586547441b425ca54b441b425c6547441b425d354f581b535425cb441b4261354f541b5258254f481b425c254f481b4258e54f481b434115d3595b425425cf481b434515d3595b425d7553585b52617593505b525c65534c5b425925534c5b4258a54b441b435c2547541b4354a5cb441b435c658b505b435425c7441b435465c7441b424c3597441b42503597441b424c35d7441b425035d7441b425ca58f509b425ce59350db425465cf485b42607543441b4258b407585b42587483581b425425d34c1b425c25534c1b4258654f485b425c654f485b425825534c1b4254e50f481b4254d50f4c5b425425cb441b425cd50f4c5b425c2547541b4258254b441b425d6597505b425c254b441b425c658b505b4260f54f541b425425c7441b42613593505b42582547441b425d5597541b425c2547441b425ce50f481b425c1597541b4258d54f505b425d1593541b425cd54f505b4258b5db509b4254b597589b4254f59758db425c6597505b425865d7505b4258f5db50db425cb5d74c9b424c250b441b4260b5974c9b425024c7441b4361f54f4c1b535db5cf4c1b535db5d3485b5361f553485b525ce54f485b425d25534c1b4361b4cb4c1b5),(56,88,0x54e54a4c7442335d250a5c7442335ce5ca4c74423355250a5474423359555258f50a335d55525cf50a335d654a5c74423359658a547442335d65ca547442335da5d6547542335da5d658b50633595552547542335d55925c75423359154e58b506335d154e5cb5063361e61b5974ca3361f50a5c7542335db50a5475423361a60f54b482335da5cf54b48233582596547442325c25d65474423250e50a4c7442335d55965c7542325815d65cb442325c25d654b4423258259654b442325d65965cb506325815d65c7442325ca5d658b506325815d65c7542325c65d65475423258d54e58b50632591552547542325d15925c7542325cd54e5cb506325c25d95975423258061f5d7542325c55da5d7506325c65da5975063255254e507482335d25ce50b4863355254e50b486335d25ce507482335da5cf54b4c2335db5ce58b5063361f5525c7542335db5d25475423361b58e5cb506335db4ca5475423361e61b5974c2335818125d35521261e61b5974863358d8065875061258180e58f50e125918025435421258580a58b50a125db50e5475423366361b50b5423361b50e5cb506335db50e58b5063361f50e5c75423361b5965cb4423361b5965c74423361a5cf54b5823361b5ca547542335db54a5c75423361b54a5c75423361e5db54b5823361d5db5cb5423361e61b54b5423361e60f54b542335da60f54b5423365f5db5cb4c2336635535cb5423366361b4cb5423365f5db50f5863365f5db50f5823361f55354b5423365f55354b5823365f5db4cb5823366361b50f542336635935cb542336635975cb5423361f61754b5423361f61354b5423365f5d354b5823365f5d754b58233),(60,106,0x25d654a4c74423315d650a5c744233259654a4c74423325d650a54744233259650a5474423315d65ca4c74423334d45da5d75523234945da5d755232259459654754232259459658b5063225805965475423225845d65cb50632258459658b50632348059654754232340459658b50632358059654754232358459658b5063234545da5d75523234145da5d755232158359650b4423215835964c74423235da54a4c744233261a5cf54b4823335965ca4c744233261b50a54754233359650a5c74423335da50a5474423315ce5ca5474423335d95ce5cb44233158e58a5474423315525ca54744233154e54a5c74423335d954e54b44233161e61b54b4823335d95525474423315d254a5c74423335d95d25c744233155258a5474423315da54a5c74423325da58a54744233259654a5c74423325965ca5474423315da5ca5474423325d658a5474423315da5d65474423325da5965474423315da5d654b4423325da59654b4423315d954e5cb5063325d954e58b5063325d95ce5cb5063315d95925c75423325d95525475423315d95d25c754233159260f54b5423315975ca54754233261b58e54b44233358e5ca54744233359254a5c74423335ce58a54744233161f54e5cb4423325db5d25474423315925cf54b58233358e54a5c74423325db5ce54b4423335925ca54744233161754a5c75423315d754a5c754233261b59254744233161f5525c744233161260f54b5423335d258a54744233161f50e5cb5063315db4ca5c754233161b4ca5c754233261b50e58b5063315db50e5c75423325db50e54b44233261e5db50f50633161e61b50f50633261a5cf54b4c233261b50e54b4423325da60f54b4c233161e60f54b4c233161b50e5c754233261e5db54b4c233161e61b54b4c233161b50e5c744233261d5db4cb5423325db50e54744233261b50e54744233261b50e54754233261b4ca54754233161b50e5cb44233261d5db50f5423325db50e5cb5063315da6134cb54233261b59650b48633261b59550f4c63325da61754b4c233261b59650748233261b59650f48233350e54a5c744233350e5ca54744233254810254f4823225480c65534c632),(68,10,0x61e61b5964c7442b161e61b59650b442b161d59354a5c7542b161d5d660f54b542b161d6165cf54b582b161d6135ca547542b161d5db50a5c7542b161e5da60f54b482b161a5d660f54b4c2b161e5934ca5c7542b1)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_f_0:BinarySearch.sBV (Q1) 1 13 1 avP1 b_f_0:=BinarySearch.sAV xP1 hZ1 hQ1 hA1 (by decide) hB1 (BinarySearch.sBn) (by decide +kernel)
def b_f_1:ℕ × List ℕ:=(127,sU [(36,29,0x24c34413625034413625434813625c34813625c74c53625474c53635434413625074853625034813625cf50d3625cb5093625434413625c34413625cb4c936254b4c93625c35413625c74853625c75053625434c13625474853625c34c13625d355136258b50936258f50d3625435413625875053635435813635475853634cb4c137),(44,17,0x61f5cb541b55db54b541b561b54b581b561f5d7541b561750b581b56135cb481b559354b481b55d750b541b5617553589b559754f4c5b56175cf4c5b5617553581b561354f585b55d7553541b555350b481b56175cf4c1b559754f4c1b5),(48,148,0x15d65cb441b515d65c7441b525d6547441b52596547441b5259654b441b525d654b441b515da5d7505b525d6547541b525d658b505b525ca547441b525ca4c7441b5254a4c7441b5250a547441b5250a5c7441b51552547441b515ce5cb441b515d25c7441b5154e54b441b5254e4c7441b525d250b441b5255250b441b525ce4c7441b5258a547441b5250a4c7441b5155258f509b515525cf509b515d25cf509b52595553509b5254a5c7441b525d5553509b51552547541b515925c7541b515ce5cb505b5154e5cb505b5154e58b505b515d25c7541b5155254f481b515d25cf481b5259154f505b535965cb441b535da54b441b535da547441b525d154f505b525d5593541b535965c7441b5161f5d74c9b535525c7441b53592547441b535d2547441b5354e5cb441b5358e54b441b535ce54b441b535525cb441b5361f553441b535ce547441b5359254b441b5354e5c7441b535d254b441b535db5d3441b5361f54f441b535db5cf441b5358e547441b5261f50b541b5261b54b481b525ce50b485b5254e50b485b52552507481b525d2507481b5350a547541b535d650b485b535d6507481b525cf54b481b535d2547541b5358e5cb505b535525c7541b535ce58b505b525cf54b4c1b5150e50b441b5350e547441b535d650f481b535d550f4c5b5350e54b441b525ce507481b515d25cf485b5155254f485b5254e507481b525d250b485b5255250b485b526134cb541b534ca547541b5250e4c7441b5261754b4c1b5161f5d74c1b5161f5d7485b515db5d3541b525d754b4c1b5261f553541b525934cb541b535da54f485b525975cb4c1b5161f54f585b5161f553581b535da5534c1b525db5cf505b525934cb581b5261b58f505b525d25534c5b425ce54f481b4359650b485b535d754b581b53596507481b5361354b541b535d354b581b5361754b541b535935cb541b535975cb541b5355354b541b5261b5974c9b5350e5c7441b5350e5cb441b535965cf485b515db4cb541b5350e5c7541b535db50f441b5359550f4c5b535965d34c1b5361b50f441b5350e5cb505b5359650f481b525db54b4c1b5261b5974c1b5261b50f505b5361f54b4c1b525db50f505b535db4cb581b5261b597485b535db5cb4c1b5261f50f541b515db50f541b5161b50f585b5361b4cb541b5161b50f581b535db50f581b535db50f585b5361f50f505b5361b50f541b5355354b581b535535cb541b5),(56,17,0x61e61b5974c63361e61b597482335da5965cb506335d95965c75423361e61b597442335db5ce547542335db5d258b5063361f54e5c75423361b5925cb5063361a60f54b542335da5cf54b582335db5ca5475423361f54a5c75423361f4ca5c75423361a60f54b4c23365f5db50b5823365f5db5cb48233),(60,16,0x161e60f54b4823315db50a5c754233161b50a5c75423325da60f54b48233261b5964c744233261b59650b44233161f5d650b44233161f5d64c744233261d5db50b54233261e5db54b48233261d61754b58233161d59354b58233261d59354b54233261d5d754b54233161d6135cb54233161d5d75cb54233)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_f_1:BinarySearch.sBV (Q1) 1 13 1 avP1 b_f_1:=BinarySearch.sAV xP1 hZ1 hQ1 hA1 (by decide) hB1 (BinarySearch.sBc v_f_0 (BinarySearch.sBn)) (by decide +kernel)
def b_f_2:ℕ × List ℕ:=(127,sU [(36,47,0x254744137254b4413725cb4413725c74413725534c537254f4813725d34c53725cf5093725cf4813725d350d3735d34413735534413735cf44137354f44137350b4813735535893735d35093735935093735d34813735cf4c537354f4c537355348137358f5053735535813735cf50537354f5853735d35413735535413735974c137359748537350f4413715535093715d35893735974c93735d74c937350f50537350f54137354f4c13735cf4c13735d34853735534853725534c137254f48537350f58537350f5813725d34c13725cf48537),(44,7,0x5d65cb505b55da5c7541b559658b505b5596547541b55da5d7551b561b597585b561b597581b5),(48,62,0x35d650b441b535d64c7441b525da597505b525d9597541b525965cb505b515d65c7541b515965c7541b515da5cb505b5161f5d74c5b5161f5d7481b535964c7441b5359650b441b5261b597481b5261b5974c5b535d258b505b535ce547541b5261b597441b5161f5d7441b5260f54b541b535db5cb481b515d754b541b5361f54b481b5161b5cb481b5159354b581b5354a5c7541b525cf54b581b516135cb541b5161b50b581b535db50b581b525db54b481b5159354b541b515db50b541b535ca547541b515d75cb541b5361b50b541b5161754b581b535925cb505b5354e5c7541b5161b5cb541b515db5cb541b5350a5c7541b5261f54b541b5261b54b541b5260f54b481b5161f54b581b525db54b581b5261f54f541b5261b593505b5161f553585b5161f54f581b535d95cf585b535d954f505b535d95d3581b535d9593541b525db5d3505b515db5cf541b5260f54b4c1b5261b54b4c1b5161b5cb4c1b5161b4cb581b5261f4cb541b534ca5c7541b5)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_f_2:BinarySearch.sBV (Q1) 1 13 1 avP1 b_f_2:=BinarySearch.sAV xP1 hZ1 hQ1 hA1 (by decide) hB1 (BinarySearch.sBc v_f_0 (BinarySearch.sBc v_f_1 (BinarySearch.sBn))) (by decide +kernel)
def b_f_3:ℕ × List ℕ:=(127,sU [(36,48,0x35d74413735974413725d75513735d75413735db5053735975853735975813715d75853715d75813724c744137250b4413725d75053715975413725db5413725975053725cb5053725c75413735974c53735974813735d74c53735d748137359758d3735975893735db50d3735db50937354b5413735cb54137354b58137355358537354f5813735935053735cf54137354f5413735d350537354b48137350b5813735cb48137350b54137154f5053715935413715cf5853715d35813735d74853734cb5413735d74c137354b4c13734cb5813735cb4c137)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_f_3:BinarySearch.sBV (Q1) 1 13 1 avP1 b_f_3:=BinarySearch.sAV xP1 hZ1 hQ1 hA1 (by decide) hB1 (BinarySearch.sBc v_f_0 (BinarySearch.sBc v_f_1 (BinarySearch.sBc v_f_2 (BinarySearch.sBn)))) (by decide +kernel)
def bs_f:List (ℕ × List ℕ):=[b_f_0,b_f_1,b_f_2,b_f_3]
lemma bsOk_f:∀ b ∈ bs_f,BinarySearch.sBV (Q1) 1 13 1 avP1 b:=BinarySearch.sBc v_f_0 (BinarySearch.sBc v_f_1 (BinarySearch.sBc v_f_2 (BinarySearch.sBc v_f_3 (BinarySearch.sBn))))
def M_f:List (ℕ × ℕ):=[(0x1000000400000004000401000500400100050040010001014,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_f_0:BinarySearch.sCB bs_f (Q1) 1 13 1 0x1000000400000004000401000500400100050040010001014 1 avP1 alN1=false:=by decide +kernel
lemma rAll_f:∀ p ∈ M_f,BinarySearch.sCB bs_f (Q1) 1 13 1 p.1 p.2 avP1 alN1=false:=fun p hp=>by simp only [M_f,List.mem_singleton] at hp;subst hp;exact r_f_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_1:HasGrade 1 (1,13):=by
 apply gradeFromFloor (t:=1) p_1 (by decide +kernel) (by decide +kernel)
 intro S sw hl
 exact BinarySearch.rejectMinimum_sym (Q:=pr G2 1) (L:=14) rfl hp1 (by decide) (by decide) hZ1 hQ1 hA1 (fun e he=>G2ok e (mF he)) sw hl p_1 bsOk_f (by decide) (by decide +kernel) (by decide +kernel) rAll_f
abbrev Q2:=pr P2 2
def avP2:List ℕ:=[0,1,2,3,4,6,5]
def qp2:List ℕ:=[0,1,4,3,2,5,6,7,13,14,10,11,16,8,9,15,12,17,18,21,20,19,22,23,26,25,24,27]
def alN2:List ℕ:=[0,1,2,3,4,5]
lemma hZ2:sigZ 2=2:=by decide
set_option maxHeartbeats 0 in
lemma hp2:pOk 2 Q2=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hQ2:qPermOk Q2 qp2=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hA2:avPermOk (avl (PZ Q2) (mz 2) (rawL [])) avP2=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hB2:(avl (PZ Q2) (mz 2) (rawL [])).length ≤ 15:=by decide +kernel
lemma xP2:Ctx (PZ Q2) (lz 2) (mz 2) (pL (Q2.map fun _=>16)) (tz 2):=mkCtx hp2
def b_j_0:ℕ × List ℕ:=(127,sU [(36,1,0x35874c514),(44,43,0x5435934419250358f44192583597441925c359350192613593581925c35db50192613553581925c75db505925c35974c1925c3593481925c35db441925c359758192617597581925cb5935099258754f4c5925c758f4c59260f58f58592583553481925475974c59258b5db4c9925835db48192543597481925435974419258b5db509925875db4c59250355344192503593441925835db4c19258f5db50d924c354f44192507553485925875db50592503553481925035934819254b5974c9925875db4859254759748592507593485924c358f441924c350f441925835db501925435974c1925835db44192),(48,73,0x361f55348193361f54f4c19335da5074819335d95535099325ce58f5099225ce58f48192254258f48192258654b4c59225465934c592261358f5019335da54f48193258a50b44192251b4975959225435db48192260f58f50192250748350192254250b4419225d25934c59225c65934c592250254b44192254a50b4419225db50f5059325db50f5019325d755348593254658f4859225c258f48192258e54f4819225c748350192258254f4819225425934c19225c25934c192258e50f48192258a54f4c99225ca58f5099225ce59350d92258254b44192254258b44192258a54b4419225ca58b50592254258744192254e50f4819225c658f4859225c258b44192250254f4819225825534c19225cd59754d9225925534c19225c25875019225c25975019225915535019235d65934c19325c659750592258d54f5059235ca5875019335db50f4419324c250b4419225864c744192359650b44193258f50b5819325cf54b58193258d50f4c59225c25874419225825474c192261b58b5019335d658b44193254650b48592261f5974c19325024c744192254650748192161b58b58193359254b4419325db54b4c19325d754b4c193),(56,53,0x54e54a4c7442115d559258f58a1159659254b4c61159250a5874421158e58a4c74421159555258f50a1159258e5074821159154e58b506115d95965d354e1159654a587442115d5592587582115da5ca587442115965925474c211595552587502115da5d658b5061155254e5074821161e61b5974c6115d95965875821161f50a587582115d158e58b586115db50a5875021161f54a587582115db5d25875021161e61b59744211591552587502105c25da58b442105c25da587502105c25da597502105825965474c2105ca5da58b506105c25da587442105c65da597506105ce5d959754e105815965874421050e50a4c74421155150e54b4c61159258e50b486115d15925875821061f5525875821161e60f58b502115465525074821059758e5474c21161f54e58b5861161e60f58b4821161e5db54b5821161f5d65874421161b5d2587502115db54a5875821161f5d754b5821161d5db593582115d75525875821165f5d754b582115d750a58758211),(60,19,0x25845965875021025945965875021025505525474c21025405525474c21035945525474c21125805965875021025d95925875021125d95965874421115d95925875821135d959258744211261d61754b58211161b5d25874421115db5d258744211261d5db5934421115d754a58758211261f5525874421126175525874421115d260f58b5021125d95965934c611),(68,1,0x61e61b50a5875028f)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_j_0:sBV (Q2) 2 12 avP2 b_j_0:=sAV xP2 hZ2 hQ2 hA2 (by decide) hB2 (sBn) (by decide +kernel)
def b_j_1:ℕ × List ℕ:=(127,sU [(36,23,0x359358515359758915359748115354f58115358f58115355358515358b4c11535db4851535db4c915359748515350f5811534cb58115354b4c11534cb50115350f5011535974c91534cb4c115350f5851535534851525034411425434811425474c51425874c514),(44,25,0x5da597591935da58758193596587501935db593505935da58b5859361f5975859361f58b5819361b5975819361750b581935525474c1936175935899359354b481935db593501935d358b4819361354f5859359754f4c1935d758f4c5936175935819361b54b58193617553589935d758f4c1936175535819361358f5859355350b4819359350f50593),(48,90,0x15925874419315525875019325965474c193259654b4c593250a58744193158e58b58593159658758193259250b44193259254b4c59315965934c593254a4c744193154e54b44193259250748193254e4c744193158e58b50593159258f58993259555350993158e58b4419325da59750593159258750193155258f50993258e5074819325da5874419315965874419325da58b4419315db59344193254a5874419325925474c193161754b58193261b5935059325525074819325955535019315965d354d93259654b44193250a4c744193154e54b4c59325da58b50593261b59350193161f54b58193259154f50593261f59744193159258f48193258e4c744193161b50b5819335d258744193159258f5099335d258750193154e58b5059325ca5874419325d658b50593258a4c74419315965934c193261f58b5019335da5474c19335d955350193155254f4819325d959754d9335da5534c193254e5074819325d75535819315925875819315db5935819335d95d35819335d65874419325db54b5819325d755344193355258744193361358b50193350a58758193261b5974c593250e4c744193255150f4c59315d358b50193150e54b4c593161f55358193159258f48593259250b48593150e50b44193258e50b48593161b59358193354a5875819335d754b58193261b59744193361b59344193358e5474c193361f55344193161f54f58593261f58b48193159758f50193259758f4c193),(56,2,0x5da5d6587502116635db50b58211),(60,3,0x261b50a58750211261f50a58750211261e5db50b50211)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_j_1:sBV (Q2) 2 12 avP2 b_j_1:=sAV xP2 hZ2 hQ2 hA2 (by decide) hB2 (sBc v_j_0 (sBn)) (by decide +kernel)
def b_j_2:ℕ × List ℕ:=(127,sU [(36,69,0x35db50d1535db4c11535db5051535db44115358b5011515535011525874411535535811535935051535934411535db48115259750515358f50115354b4811535db50915159754d1515d358115359358915359350115358b48115354f4411535974c115354f58515258b50515359758515258b4411535d754d15358b58115359358115354b5811525934c11525934c515355344115359350915359348115358f50515355358915359744115358f44115358f4c515354f4c515350b48115259350d15358f4c11515d758115355348115358f58515354f4c115350f44115359348515350f5051524c744115154f5051515d35891515cf5851515535091525074811515db5851525474c115254b4c515250b44115258f4851525534c115254f4c915258f50915258f48115250f48115254b44115254f48115),(44,1,0x61f59758193),(48,9,0x25d65875019325da5975019325da5875019335db50b58193361f50b50193261f5974c593161f50b5819325db50b50193350a58750193)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_j_2:sBV (Q2) 2 12 avP2 b_j_2:=sAV xP2 hZ2 hQ2 hA2 (by decide) hB2 (sBc v_j_0 (sBc v_j_1 (sBn))) (by decide +kernel)
def b_j_3:ℕ × List ℕ:=(127,sU [(36,10,0x35db5011525875011525975011515db5811515db59115359758115350b5811535974c515350b5011535db4c515)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_j_3:sBV (Q2) 2 12 avP2 b_j_3:=sAV xP2 hZ2 hQ2 hA2 (by decide) hB2 (sBc v_j_0 (sBc v_j_1 (sBc v_j_2 (sBn)))) (by decide +kernel)
def bs_j:List (ℕ × List ℕ):=[b_j_0,b_j_1,b_j_2,b_j_3]
lemma bsOk_j:∀ b ∈ bs_j,sBV (Q2) 2 12 avP2 b:=sBc v_j_0 (sBc v_j_1 (sBc v_j_2 (sBc v_j_3 (sBn))))
def M_j:List (ℕ × ℕ):=[(0x1500010000110000400001004040100400000001040104,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_j_0:sCB bs_j (Q2) 2 12 0 0x1500010000110000400001004040100400000001040104 0 avP2 alN2=false:=by decide +kernel
lemma rAll_j:∀ p ∈ M_j,sCB bs_j (Q2) 2 12 0 p.1 p.2 avP2 alN2=false:=fun p hp=>by simp only [M_j,List.mem_singleton] at hp;subst hp;exact r_j_0
def b_k_0:ℕ × List ℕ:=(127,sU [(36,51,0x359358535250b44135254b4c53525934c535358f50135359758935358f58135254b4413515d358935154f50535258b5053525934c135259350d3524c744135258b44135254f48135258f48135258f5093525074813515535093515cf5853525434813425874c53425474c534250344134258b58934250748534259359134254344134258350134254f4c93525875853425cf54d34258b4c934250348134258f50d34250f48135258348134258b50934258750534258358134250b48535258f4853525834413425474853425874853424c344134150f4c53525834c13425434c134254b4c934),(44,9,0x5da587581b35da597591b3596587501b35da58b585b361f597581b361b597581b361b54b581b361f597585b361f58b581b3),(48,19,0x25d6587501b325da597501b325da587501b31596587441b325d959754db31596587581b31592587581b325965474c1b31552587501b3261f5974c9b3261f597481b3161f553585b325db54b4c1b3261f58b4c1b334ca587501b3161f50f581b325db4cb501b33552587441b3161f54f581b3),(56,1,0x59758a5474c231)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_k_0:sBV (Q2) 2 12 avP2 b_k_0:=sAV xP2 hZ2 hQ2 hA2 (by decide) hB2 (sBn) (by decide +kernel)
def b_k_1:ℕ × List ℕ:=(127,sU [(36,35,0x159754d3515d75813515d358135355358535358b4c135258750135359758535358b58135259750135258744135359748135354f5813525975053535d754d3535db50135355344135354b58135359744135359358135354b4c135359758135358b5013515db5913515db58135359748535355358135350f5813535974c13515db5853535974c93534cb5813535db5093535db4813535db50d3535db4c135),(44,1,0x5525474c1b3)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_k_1:sBV (Q2) 2 12 avP2 b_k_1:=sAV xP2 hZ2 hQ2 hA2 (by decide) hB2 (sBc v_k_0 (sBn)) (by decide +kernel)
def b_k_2:ℕ × List ℕ:=(127,sU [(36,3,0x25534c13525474c135155350135)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_k_2:sBV (Q2) 2 12 avP2 b_k_2:=sAV xP2 hZ2 hQ2 hA2 (by decide) hB2 (sBc v_k_0 (sBc v_k_1 (sBn))) (by decide +kernel)
def bs_k:List (ℕ × List ℕ):=[b_k_0,b_k_1,b_k_2]
lemma bsOk_k:∀ b ∈ bs_k,sBV (Q2) 2 12 avP2 b:=sBc v_k_0 (sBc v_k_1 (sBc v_k_2 (sBn)))
def M_k:List (ℕ × ℕ):=[(0x1500010000110000400001004040100400000001040104,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_k_0:sCB bs_k (Q2) 2 12 1 0x1500010000110000400001004040100400000001040104 1 avP2 alN2=false:=by decide +kernel
lemma rAll_k:∀ p ∈ M_k,sCB bs_k (Q2) 2 12 1 p.1 p.2 avP2 alN2=false:=fun p hp=>by simp only [M_k,List.mem_singleton] at hp;subst hp;exact r_k_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_2:Imp [] 2 13:=by
 refine imp_of_sym (Q:=pr P2 2) (Z:=2) (L:=13) hp2 (by decide) (fun e he=>P2ok e (mF he)) (fun t _ ht1=>?_) (chk_t2_batch (by decide +kernel))
 interval_cases t
 · exact sfc_imp_t (by decide) hp2 (by decide) hZ2 hQ2 hA2 (fun e he=>P2ok e (mF he)) bsOk_j (by decide) (by decide +kernel) (Or.inl rfl) rAll_j
 · exact sfc_imp_t (by decide) hp2 (by decide) hZ2 hQ2 hA2 (fun e he=>P2ok e (mF he)) bsOk_k (by decide) (by decide +kernel) (Or.inr (by decide +kernel)) rAll_k
def b_l_0:ℕ × List ℕ:=(127,sU [(36,7,0x35874c53635834c136358f50d36358b50936358348136358750536358344136),(44,51,0x4181b4419408181b5059404181b5019408181b4c59404181b4c19404181b481940c181b5099410181b50d945835db4c1b45875db4c5b458b5db4c9b4543597481b45835db481b44c354f441b458b5db509b4503553441b4503593441b4543597441b458f5db50db45475974c5b4543593441b45875db485b4507593485b4507553485b44c350f441b4503553481b44c358f441b450358f441b45835db441b45435974c1b4503593481b45835db501b4547597485b454b5974c9b45875db505b4613593581b45c35db501b45c3593501b4583597441b4617597581b45c35db441b45c3593481b45cb593509b45c75db505b45c35974c1b4613553581b45c3597581b460f58f585b45c758f4c5b458754f4c5b4583553481b4),(48,78,0x15c35db501b425ce58f481b4350e587441b525db50f505b525ce58f509b4254258f481b425465934c5b4258654b4c5b4261358f501b535da54f481b525d354f581b535d658f481b5258a50b441b4251b497595b43412597591b43542587581b425435db481b42507483501b4260f58f501b425d25934c5b425c65934c5b4250254b441b4254a50b441b4254250b441b435db50f441b5355354b581b5350e58b505b525d74cb4c1b525d7553485b5350e58b441b535db50f585b5258254b441b425ca58f509b425c25934c1b425425934c1b4258e54f481b425c258f481b4355358b581b5258a54b441b425c7483501b4254258b441b4258a54f4c9b4254658f485b425ce59350db4258e50f481b4258254f481b4250254f481b4254e50f481b425c658f485b425925534c1b425ca58b505b425825534c1b425cd59754db425c258b441b42542587441b424c250b441b4258f50b581b525c2587501b425825474c1b4258d50f4c5b4359650b441b52591553501b425c2597501b425864c7441b4258d54f505b425c6597505b425c2587441b4254650b485b4258b4cb581b42546507481b424c3597441b425cf50f581b4260b5974c9b4359254b441b525024c7441b4258b5db4c9b414834cb501b4355358b501b5),(56,79,0x54e54a4c7442335d559258f58a3359659254b4c63359250a5874423359258e5074823358e58a4c74423359154e58b5063359555258f50a335d9596587582335d95965d354e335d55925875823359654a587442335da5ca587442335965925474c233595552587502335da5d658b5063355254e507482335d158e58b586335db50a5875023361f50a5875823361e61b5974c6335d1592587582325ce5d959754e32581596587442325c25da587502325db5d2587502335ca5da58b506325c25da5975023261e61b5974423361f54a587582335c25da58b442325d5596587582325825965474c23250e50a4c7442335c25da5874423255150e54b4c6335915525875023259258e50b486335c65da597506325c061b597582325465525074823261f50e5875823361e61b5974ca335cd58e58b586325c180e5cf54e125c580a58b58a125c1812593592125d1802583582125cd8065875861261e60f58b4823365f5db50b5823361f54e58b5863359758e5474c23361e61b5974863361f50e58b586335974ca5474c2335db50e5875023361f4ca5875823361f5d754b5823361e5db54b5823361f5d65874423361b5d25875023361d5db593582335db54a5875823365f5d754b582335d75525875823361f5ca5875023361a5cf54b5823361e61b58b502336635db50f5823365f61758b5023365f5db50f582336635db4cb5823365f5db4cb5823366359358b5823366359758b5823366361b58b4c23366361b58b482335d750a58758233),(60,53,0x25845965875023225945965875023225505525474c23225405525474c23225805965875023235445525474c23234105da5975923235405da5875823235005da5875823234d05da5975923215db50a5875823335d95925874423325d95925875023315d95925875823325d959658744233261d61754b5823325d95525875023315db5d25874423325da5965474c23315965ca58744233161b5d25874423315d754a58758233261d5db5934423325d95965934c233261b4ca58750233261f4ca58750233261f5525874423315d75ca58750233261b50e58750233261f50e58750233261e5db54b4c233261e5db4cb50233261e5db50f5023315db4ca5875823315db50e5875823326175525874423315d260f58b5023335da55250748233261b58a5474c233261b58e5474c23316165cf54b58233261a5d754b4c23335d859754f4c23315975ce58750233161e59350f58233261f59650f48233161b5d258b4423315975ca5875023325db4ca5474c233261d5db5934863315974ca5875023315d74ca5875823325d95965934c633),(68,7,0x61e61b50a587502b161d59754e587582b161e61b596507482b161d6135ca587502b161a6165cf54b4c2b15d75525ca587442b15da6134ca587502b1),(92,1,0x5d859660f58a5474c32f)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_l_0:BinarySearch.sBV (Q2) 2 13 1 avP2 b_l_0:=BinarySearch.sAV xP2 hZ2 hQ2 hA2 (by decide) hB2 (BinarySearch.sBn) (by decide +kernel)
def b_l_1:ℕ × List ℕ:=(127,sU [(36,26,0x25434813625874c53625034413625474c536258b58936250748536254344136258b4c936254b4c93625434c13625874853625474853625034813624c34413625834813625875053625834c136258b50936258f50d3625835013625834413625cf54d36258758536259359136258358136358350136),(44,18,0x61b597581b561f58b581b561f597585b561b54b581b55db593501b5617593589b561750b581b559354b481b561354f585b55d758f4c5b55d358b481b5617593581b55d758f4c1b559754f4c1b5617553589b561358f585b555350b481b559350f505b5),(48,122,0x1596587581b51596587441b51552587501b525965474c1b525da587441b51592587501b525da597505b5259654b4c5b5250a587441b525d959754db51592587581b5259250b441b5259254b4c5b5154e54b441b5254a4c7441b515965934c5b52595553509b5158e58b441b52592507481b5158e58b505b5254e4c7441b5159258f589b525925474c1b525da58b441b525da58b505b52595553501b5258e507481b5154e54b4c5b5155258f509b5250a4c7441b5254a587441b5259654b441b515965d354db5159258f509b5258e4c7441b5159258f481b5259154f505b5154e58b505b5258a4c7441b5158e58b585b52552507481b5155254f481b5161f54b581b5261b593501b535d2587501b5254e507481b5261f597441b535d95cf585b515db593441b5261b593505b515d358b581b5161754b581b5161b50b581b535d2587441b515d358b501b5161f50f585b525d7553581b535d65934c1b535d754b581b5361b593441b525cf54b581b535d658b441b5258e50b485b5255150f4c5b535d6587441b535d95d3581b525db54b581b515db593581b5361f553481b5361358b501b5161b50f581b5361f54f4c1b5354a587581b5261f5974c9b5161b593581b5261b597441b5161f50f581b5150e50b441b5261b5974c9b5250e4c7441b5261b5974c5b5350a587581b5259250b485b5159258f485b5350e587581b5150e54b4c5b5359650f481b5259350f581b525d34cb501b5361f54b4c1b5361f553441b5361758b501b516174cb581b5261f58b481b525d34cb581b515db593485b535d658f485b5358e5474c1b5159758f501b5161f54f585b5361b58b481b5361b58f4c1b5259758f4c1b5359358b581b5359758f581b515974cb501b534ca5474c1b525974cb4c1b535da54f4c9b535da50f481b5261f597485b5350e587501b5161f4cb581b525db50f501b5361b593485b535d74cb581b5361f50f501b5361f4cb501b535db50f581b535db4cb581b535db4cb4c1b535974cb581b5),(56,16,0x5da5d65875023361e60f58b5023361e60f58b4c23361f55258b5863361e61b5974823361f54e587582335db5ce587502335db4ca5875023361e61b5974c2335db5ca5875023361f552587582336635db50b582335d75525874423361b5d258b506335da5d754b4c23365b59758b58233),(60,12,0x260f58a5474c233259660f58b4c233159660f58b50233261f50a58750233261e5db50b50233261b50a5875023315925ca58744233261a5cf54b4c23335525ca58744233161a61758b4c233161d59754f58233261f59650748233),(72,1,0x25d859758a5474c2b1)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_l_1:BinarySearch.sBV (Q2) 2 13 1 avP2 b_l_1:=BinarySearch.sAV xP2 hZ2 hQ2 hA2 (by decide) hB2 (BinarySearch.sBc v_l_0 (BinarySearch.sBn)) (by decide +kernel)
def b_l_2:ℕ × List ℕ:=(127,sU [(36,51,0x35db5053735d754d3735935813735db44137359744137354b5813725934c537354f44137354b48137359358937258f50937258f48137354f58537254b44137358b48137254b4c537250b44137254f48137359350137350b48137354f4c537358f4c537355358937359350937358f44137359348137358f50537358f4c13724c74413715d358937154f50537354f4c137355348137358f5853735db4853735db4c93715cf58537350f58537350f5013734cb4c137355348537350f50537350f4413735934853735974c937350f58137258f48537254f4c937250f48137150f4c537250b48537),(44,7,0x596587501b55da597591b55da587581b55da58b585b561f597581b55db593505b5617553581b5),(48,48,0x25d6587501b525da597501b525da587501b51592587441b525d658b505b5261b597481b5354e587581b515965934c1b525ca587441b525db50b501b5361f50b501b5261f5974c5b5350a587501b535db50b581b5161f50b581b5159754f581b53596507481b5261b58f501b5161b58f581b525d754b4c1b535d258b441b535ce587501b535d258b505b525d7553441b5161b58b581b5261b5974c1b53552587581b525db54b4c1b525cf54b4c1b53552587441b5161758b581b5355258b441b5261758b4c1b525d7553585b515db593585b535ca587501b5261b58b501b525db4cb501b534ca587501b535d9553509b535da507481b5161f54f581b5261f597481b5261f5974c1b5161b4cb581b5161f553581b5361b58b4c1b5359758b581b5),(56,1,0x59758a5474c233),(60,4,0x35945525474c233261d59758b50233261f58a5474c233261e59758b4c233)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_l_2:BinarySearch.sBV (Q2) 2 13 1 avP2 b_l_2:=BinarySearch.sAV xP2 hZ2 hQ2 hA2 (by decide) hB2 (BinarySearch.sBc v_l_0 (BinarySearch.sBc v_l_1 (BinarySearch.sBn))) (by decide +kernel)
def b_l_3:ℕ × List ℕ:=(127,sU [(36,39,0x25875013725975013715db5813735975813715db5913715d75813735db5093735db48137358f5013735974c537350b58137359758937359748137358f58137354f58137258744137259750537359350537359344137159754d3715d358137258b50537259350d37258b4413725934c137350b5013735db4c53735535813735974c137358b58137359758537355344137354b4c13735935853715535093725074813734cb5013735974853734cb58137),(44,1,0x5525474c1b5),(48,9,0x35da5474c1b535d9553501b5261f58b501b5358a5474c1b5161f553585b5261f58b4c1b5159758b501b5259758b4c1b535da5534c1b5)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_l_3:BinarySearch.sBV (Q2) 2 13 1 avP2 b_l_3:=BinarySearch.sAV xP2 hZ2 hQ2 hA2 (by decide) hB2 (BinarySearch.sBc v_l_0 (BinarySearch.sBc v_l_1 (BinarySearch.sBc v_l_2 (BinarySearch.sBn)))) (by decide +kernel)
def b_l_4:ℕ × List ℕ:=(127,sU [(36,10,0x35db5013735db4c13735db50d37358b50137358b4c13735535853725474c13715535013715db5853725534c137)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_l_4:BinarySearch.sBV (Q2) 2 13 1 avP2 b_l_4:=BinarySearch.sAV xP2 hZ2 hQ2 hA2 (by decide) hB2 (BinarySearch.sBc v_l_0 (BinarySearch.sBc v_l_1 (BinarySearch.sBc v_l_2 (BinarySearch.sBc v_l_3 (BinarySearch.sBn))))) (by decide +kernel)
def bs_l:List (ℕ × List ℕ):=[b_l_0,b_l_1,b_l_2,b_l_3,b_l_4]
lemma bsOk_l:∀ b ∈ bs_l,BinarySearch.sBV (Q2) 2 13 1 avP2 b:=BinarySearch.sBc v_l_0 (BinarySearch.sBc v_l_1 (BinarySearch.sBc v_l_2 (BinarySearch.sBc v_l_3 (BinarySearch.sBc v_l_4 (BinarySearch.sBn)))))
def M_l:List (ℕ × ℕ):=[(0x1500010000110000400001004040100400000001040104,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_l_0:BinarySearch.sCB bs_l (Q2) 2 13 1 0x1500010000110000400001004040100400000001040104 1 avP2 alN2=false:=by decide +kernel
lemma rAll_l:∀ p ∈ M_l,BinarySearch.sCB bs_l (Q2) 2 13 1 p.1 p.2 avP2 alN2=false:=fun p hp=>by simp only [M_l,List.mem_singleton] at hp;subst hp;exact r_l_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_2:HasGrade 1 (2,13):=by
 apply gradeFromFloor (t:=1) p_2 (by decide +kernel) (by decide +kernel)
 intro S sw hl
 exact BinarySearch.rejectMinimum_sym (Q:=pr G2 2) (L:=14) rfl hp2 (by decide) (by decide) hZ2 hQ2 hA2 (fun e he=>G2ok e (mF he)) sw hl p_2 bsOk_l (by decide) (by decide +kernel) (by decide +kernel) rAll_l
def P1:List (ℕ × ℕ):=[(1,13),(2,13),(4,12),(8,12),(16,12),(32,12),(64,12),(128,12)] ++ P2
abbrev G1:=P1
set_option maxHeartbeats 0 in
lemma P1ok:∀ e ∈ P1,Imp [] e.1 e.2:=by
 intro e he;rcases List.mem_append.1 he with h|h
 · refine sym_imp_batch (S:=[(1,13),(2,13),(16,12),(4,12),(8,12),(64,12),(128,12)]) ?_ (by decide +kernel) e h
   intro x hx;simp only [lMC,lNM,or_false] at hx
   rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact p_1
   · exact p_2
   · exact p_16
   · exact p_4
   · exact p_8
   · exact p_64
   · exact p_128
 · exact P2ok e h
set_option maxHeartbeats 0 in
set_option maxHeartbeats 0 in
lemma G1ok:∀ e ∈ G1,HasGrade 1 e:=by
 intro e he;rcases List.mem_append.1 he with h|h
 · refine sym_grade_batch (S:=[(1,13),(2,13),(16,12),(4,12),(8,12),(64,12),(128,12)]) ?_ (by decide +kernel) e h
   intro x hx;simp only [lMC,lNM,or_false] at hx
   rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact g_1
   · exact g_2
   · exact g_16
   · exact g_4
   · exact g_8
   · exact g_64
   · exact g_128
 · exact G2ok e h
abbrev Q0:=pr P1 0
def avP0:List ℕ:=[0,1,2,3,4,6,5,7]
def qp0:List ℕ:=[0,1,2,5,4,3,6,7,8,9,10,18,19,20,14,15,16,22,11,12,13,21,17,23,24,25,28,27,26,29,30,31,34,33,32,35,36,46,47,48,40,41,42,52,53,54,37,38,39,49,50,51,43,44,45,55,56,57,58,66,67,68,62,63,64,70,59,60,61,69,65,71,72,73,81,82,83,77,78,79,85,74,75,76,84,80,86,87,88,91,90,89]
def alN0:List ℕ:=[0,1,2,3,4,5,7]
lemma hZ0:sigZ 0=0:=by decide
set_option maxHeartbeats 0 in
lemma hp0:pOk 0 Q0=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hQ0:qPermOk Q0 qp0=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hA0:avPermOk (avl (PZ Q0) (mz 0) (rawL [])) avP0=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma hB0:(avl (PZ Q0) (mz 0) (rawL [])).length ≤ 15:=by decide +kernel
lemma xP0:Ctx (PZ Q0) (lz 0) (mz 0) (pL (Q0.map fun _=>16)) (tz 0):=mkCtx hp0
def b_g_0:ℕ × List ℕ:=(255,sU [(44,1,0x5c35db44196),(48,51,0x15c35db44196261344f54d96254b4075859625c750344196251b41759596249340f54d9625cb50758596358250b44196260748354196344e5d354d96358a50b44196251b45759596254748354196350658b5859626075035419625cb40758596261340f54d9635025c75419634825c754196249b4175959626134cb5419725cb4074c59635da50748197340e5d354d96358250344196340658b5859636174cb5419735535cb5419725c74834c19615d358b4c19725c25874419625d15935419625c74c344196361350b54197358a50748197361f50b4819725c258b4419625d74cb4c19715035934419625075935859615075935859625875db4c596250359344196248358b4c196148350b5419625d34cb4c19714c35cf5419625450c74c59625835db48196248350b5419614c358f44196),(56,21,0x5c25da5874421461e60f58b4821561f4ca5c75421561e60f58b4c21561f50e5c7542155c25da58b4421461f50e58b586155d55925c7542155da5ca5874421550e50a4c7442155d260f58b482155d661358f4c61558b5da50b442145c2617593482145c75924c74421459258e50b4861559258e50748215502617593442145d654f4cb542155875da4c7442145d661358f4c215),(60,38,0x34805da5c75421435005da5c75421435045da58b5861434045da58b5861434c05da5c754214251945b5db4421425d15925874421425ca50a5874421415d461358f5861525ca59250b4421425d45d750b5421425c85d750b5421425d05435934421425c15925874421425cd58e58b4421425c658a4c74421415d75ce5874421525d559258f48615250e58a4c74421535d558e58b4421516196135cb54215150e50a5874421535d258a4c744215258a50a4c744214258650a4c74421416175ce5874421516175ce58b44215261e54f4cb5421535da50e4c744215261e55358b4821525c05035934421425cc50358f44214261d55350b54215261f50e58b4421525c45075934861425c04c358f4421425804c350f4421425c050359348214),(68,5,0x5d45d750a5c7542925c25d559258f4829258659250a4c7442926174415925c75429259258e50a4c744293),(72,5,0x258859250a58744292259059250a58744292258c58e58a4c744292255f5805da5c754292258458e58a4c744292)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_g_0:sBV (Q0) 0 14 avP0 b_g_0:=sAV xP0 hZ0 hQ0 hA0 (by decide) hB0 (sBn) (by decide +kernel)
def b_g_1:ℕ × List ℕ:=(255,sU [(36,5,0x35834411825c35411825cb5491835874c51835834c118),(44,11,0x5da58b5859761f5cb54197543593441965d758f4c19755350b48197503593441965875db4c59650759348596503593481964c358f441964c350f44196),(48,53,0x158e58b58597258a50b4419625925074819725c65934c596159258f4859715d758f5859734ca5c754197261359344196361f50f44197261f50f54197261758f4c597350e5c75419725c65874419625d25934c596258e5074819725035db4419615d74cb54197261f58b4c197350e58744197259250b48597161f50f58597350e58b44197258e50b48597150e50b4419735d55cf58597261f4cb54197254f4cb54197261758b4c197260359344196260b50b54196250e4c74419735d258f4859735da50b48597361758f44197261758f4c19724c35db44196260358b4c196361758b48197260359348196260759348596260b4cb54196260358b4819625cf50f4419625cf50f5859624c35934419625c25934c19635d950f4c597260f50f5419635da50f48197260358f44196255358b48197155350b5419725864c744196),(56,9,0x61f50a5c75421559250a587442155d750a5c7542155d15925c7542145d55925cf54a1558e58a4c7442155d65d350b482155d758e50b442156195d75cf54215),(60,13,0x25da50a5874421525d250a5874421515925ca58744215159258e4c744215258e50a4c74421535805da5c75421425d559258744215259250a4c74421515ce5ca5874421525da58a4c74421525d559258f4821525ce58a4c74421525d158e58b44215)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_g_1:sBV (Q0) 0 14 avP0 b_g_1:=sAV xP0 hZ0 hQ0 hA0 (by decide) hB0 (sBc v_g_0 (sBn)) (by decide +kernel)
def b_g_2:ℕ × List ℕ:=(255,sU [(36,23,0x35db4c11925934c11925874c518358b4c11935db48519350f5851925875851825cf54d1835db4c91925834411825834c118359348519350f54119358f4c11934cb4c11934cb54119258748518258348118258b4c918350f4411924c344118250344118258f48519),(44,5,0x5da5c7541975d750b541975d358b481975d758f4c59761358f58597),(48,37,0x25da5874419715925874419715925c75419735da50b4419725da58b44197250a58744197259250b44197350a5c754197261f50b5419725d750b4819716175cf5419715d758f4419735d258744197158e58b4419735da4c74419735924c744197261750b5419725d559354997358e50b4419715925cf5499735d258b44197258e4c74419716135cb5419715d75cb54197261358f4419726175934419715d75cf5419735d258f4819735ce58744197159258f4819725ca5874419725d350b48197261f58b48197261358b4819735ce58b4419725d559354197258a4c744197)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_g_2:sBV (Q0) 0 14 avP0 b_g_2:=sAV xP0 hZ0 hQ0 hA0 (by decide) hB0 (sBc v_g_0 (sBc v_g_1 (sBn))) (by decide +kernel)
def b_g_3:ℕ × List ℕ:=(255,sU [(36,27,0x35db44119258b4411925db5411925934c51925874411915db5851915935411935db4c51935934411935cb54119250b4411935d35411935934811935db48119350b54119358f4c519358b48119359358519358f5851915935491915cf5851924c744119358f4411935cf54119350b4811935d354919258f48119)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_g_3:sBV (Q0) 0 14 avP0 b_g_3:=sAV xP0 hZ0 hQ0 hA0 (by decide) hB0 (sBc v_g_0 (sBc v_g_1 (sBc v_g_2 (sBn)))) (by decide +kernel)
def bs_g:List (ℕ × List ℕ):=[b_g_0,b_g_1,b_g_2,b_g_3]
lemma bsOk_g:∀ b ∈ bs_g,sBV (Q0) 0 14 avP0 b:=sBc v_g_0 (sBc v_g_1 (sBc v_g_2 (sBc v_g_3 (sBn))))
def M_g:List (ℕ × ℕ):=[(0x14141000010144000000100010400004101400004041000000,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_g_0:sCB bs_g (Q0) 0 14 0 0x14141000010144000000100010400004101400004041000000 0 avP0 alN0=false:=by decide +kernel
lemma rAll_g:∀ p ∈ M_g,sCB bs_g (Q0) 0 14 0 p.1 p.2 avP0 alN0=false:=fun p hp=>by simp only [M_g,List.mem_singleton] at hp;subst hp;exact r_g_0
def b_h_0:ℕ × List ℕ:=(255,sU [(36,2,0x35834413835874c538),(44,16,0x5d758f4c5b761358f585b75875db4c5b6503593441b6543593441b65835db441b64c350f441b6507593485b65d758f4c1b75835db4c1b65835db481b6503593481b65875db485b64c358f441b658b5db4c9b65c35db441b6),(48,18,0x25d5593549b715925cf549b7258a50b441b6159258f481b72592507481b7159258f485b7259250b485b735535cb541b725c65934c5b6258e507481b7261758b4c1b7258e50b485b725c25934c1b6261f58b481b725d1593541b625c258b441b625c2587441b625864c7441b6),(56,14,0x5da5ca5874423559250a587442355d55925c7542355d15925c7542345c25da587442345c25da58b442345cd58e58b5863461e60f58b4c23561f50a5c75423561f50e58b5863561f4ca5c75423561f50e5c75423558e58a4c74423550e50a4c744235),(60,1,0x15925ca58744235)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_h_0:sBV (Q0) 0 14 avP0 b_h_0:=sAV xP0 hZ0 hQ0 hA0 (by decide) hB0 (sBn) (by decide +kernel)
def b_h_1:ℕ × List ℕ:=(255,sU [(36,15,0x25874c53825034413825cf54d3825834413825c35413835934813935cf5413935db48139258f4853925934c139358f4c53915935493925834c138359348539358f4c139),(44,5,0x5da5c7541b75da58b585b761f5cb541b75d750b541b75d358b481b7),(48,21,0x25da587441b7259250b441b725da58b441b7250a587441b71592587441b715925c7541b725ca587441b725d5593541b7158e58b585b715d75cb541b7261f50f541b7158e58b441b7161f50f585b7258a4c7441b7250a4c7441b7258e4c7441b7261f50b541b7261f58b4c1b7261f4cb541b7150e50b441b7250e4c7441b7)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_h_1:sBV (Q0) 0 14 avP0 b_h_1:=sAV xP0 hZ0 hQ0 hA0 (by decide) hB0 (sBc v_h_0 (sBn)) (by decide +kernel)
def b_h_2:ℕ × List ℕ:=(255,sU [(36,29,0x35db4413925874413935934413935db4c13935db4c539258b4413925934c53925db54139350b5413935d35413915db58539359358539358b4c139250b4413935cb54139159354139358f58539350f44139258f48139358b4813934cb54139350f54139350f58539350b48139358f4413935db4853915cf58539250f48139150f4c539)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_h_2:sBV (Q0) 0 14 avP0 b_h_2:=sAV xP0 hZ0 hQ0 hA0 (by decide) hB0 (sBc v_h_0 (sBc v_h_1 (sBn))) (by decide +kernel)
def bs_h:List (ℕ × List ℕ):=[b_h_0,b_h_1,b_h_2]
lemma bsOk_h:∀ b ∈ bs_h,sBV (Q0) 0 14 avP0 b:=sBc v_h_0 (sBc v_h_1 (sBc v_h_2 (sBn)))
def M_h:List (ℕ × ℕ):=[(0x14141000010144000000100010400004101400004041000000,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_h_0:sCB bs_h (Q0) 0 14 1 0x14141000010144000000100010400004101400004041000000 1 avP0 alN0=false:=by decide +kernel
lemma rAll_h:∀ p ∈ M_h,sCB bs_h (Q0) 0 14 1 p.1 p.2 avP0 alN0=false:=fun p hp=>by simp only [M_h,List.mem_singleton] at hp;subst hp;exact r_h_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma baseFloor:Imp [] 0 15:=by
 refine imp_of_sym (Q:=pr P1 0) (Z:=0) (L:=15) hp0 (by decide) (fun e he=>P1ok e (mF he)) (fun t _ ht1=>?_) (chk_t2_batch (by decide +kernel))
 interval_cases t
 · exact sfc_imp_t (by decide) hp0 (by decide) hZ0 hQ0 hA0 (fun e he=>P1ok e (mF he)) bsOk_g (by decide) (by decide +kernel) (Or.inl rfl) rAll_g
 · exact sfc_imp_t (by decide) hp0 (by decide) hZ0 hQ0 hA0 (fun e he=>P1ok e (mF he)) bsOk_h (by decide) (by decide +kernel) (Or.inr (by decide +kernel)) rAll_h
def b_i_0:ℕ × List ℕ:=(255,sU [(44,3,0x4181b4419860f58f585b85c3593481b8),(48,78,0x2607483541b825c7503441b8254b407585b8261344f54db8249340f54db825cb507585b815c35db441b82607503541b8249b417595b82547483541b8251b457595b825cb407585b8261340f54db8350658b585b81503593441b815835db441b8344e5d354db825c74834c1b8261348f54db8250b407585b8148350b541b825875db4c5b8340658b585b8251b497595b82507483541b81507593585b815035d3541b814c350f441b82507593485b8248358b4c1b814c750f585b82507593585b835824c3441b825035d3541b825835db4c1b825835db441b82503593441b825474c3441b824835cb541b814835cb541b814c35cf541b8254b4c7585b824d344f54db824db417595b8258b5db4c9b825835db481b825c74c3441b826074c3541b814834cb541b8250b5d3549b8248358b481b814c350f541b814c358f441b82503593481b825875db485b814c758f585b8340e5d354db815835db4c1b834c25c7541b824d340f54db825cb4c7585b824db457595b835824c7441b825474c3541b8148358b4c1b8204181b4419826134cb541b9348e5d354db8581f50344216361350b541b9361f50b481b9361f4cb4c1b925d74cb4c1b925d34cb4c1b925c658f485b8258d50f4c5b8258e50f481b825c258f481b8),(56,24,0x5d55925c7542375d18025c35421649945b5db442365cd58e58b58636611803417596164dd807503442161845da58b586361805da5c7542365d260f58b4823749d8075034421604d813583442165c2617593482365d661358f4c63758b5da50b4423610f58250b442365c75924c74423659258e50b4863759258e5074823710a48350b54236502617593442361095875db4c6365d654f4cb542375875da4c7442365d661358f4c237),(60,55,0x35045da58b5863634045da58b5863615d18025c354216255f4195db5863625d259250b4423625480c65934c636251945b5db4423625ca50a5874423625d159258744236259c8034074c61615c080f4d75961634c45da58b5863625c05035934423625cd58e58b4423625c85d750b5423615d461358f5863725c15925874423625ca59250b4423625d45d750b5423624d88075834421625d05435934423625490ca50b4423625ce61f50f5423615d74ca5c75423725c658a4c74423625d880750344216254f4ca5c754237261e55358b4823725804c350f4423625c45075934863625ca61f50b54236148261f50b54236261e54f4cb5423725c159258f4823625c05035934823625810c25034423625c04c358f4423615d75ce5874423716196135cb54237150e50a5874423735d558e58b4423725d559258f48637250e58a4c74423735d258a4c74423715d260f58b4c237148350a5c754236261d55350b5423716175ce58b44237258e50e4c74423635da50e4c744237258d50e50b4423616175ce58744237258a50a4c744236258650a4c74423625cc50358f44236),(68,40,0x5d45d750a5c7542b45c18125d25934c6945c554180e5cf54e944998025c65874429460181251b4175969450c80f58a50b442944058125d25934c29445980258a50b442945c25d559258f482b44818125d25934c6944598025ca58b4429461c8026075834429451d8005435934429450c80660b5874c6944dc8025cb4074c6946174415925c7542b44418125d1593542944118065c65874429440d80a58a50b4429458659250a4c7442b44598025c25874429450d8045c758f4c69454d8065c65934c6944dc807582503442944998025c258b4429445d8025024c74429459d8005c35db4429461e60f58a507482b56058185c35db4429461f50e5ca587442b545c803502587442945c5810543593442944ca00980e58b4429459258e50a4c7442b550c80a48350b542945c18125c65934c6940c44e1803583442940844a18035834429450c80a5c350b482944998025864c744294),(72,14,0x255f4185da58b586b4259059250a587442b4258859250a587442b425cc61f50e5c7542b425cc61f50e58b586b4258c58e58a4c7442b4255f5805da5c7542b425c061e60f58b4c2b425c861f50a5c7542b4258458e58a4c7442b4148061f50a5c7542b414c061f50e5c7542b4148061f4ca5c7542b4254c50e50a4c7442b4),(92,5,0x45d8005c25da5874431200049d8005c25da58b443120004418105d15925c7543120004408135185da5c7543120004808135185da58b58712)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_i_0:BinarySearch.sBV (Q0) 0 15 1 avP0 b_i_0:=BinarySearch.sAV xP0 hZ0 hQ0 hA0 (by decide) hB0 (BinarySearch.sBn) (by decide +kernel)
def b_i_1:ℕ × List ℕ:=(255,sU [(36,1,0x35834c13a),(44,18,0x543593441b85835db4c1b85835db441b85875db4c5b8503593441b85c35db441b84c350f441b8507593485b85875db485b8503593481b858b5db4c9b85835db481b84c358f441b85c758f4c5b810b4074c5b85d758f4c1b955350b481b950358f441b8),(48,83,0x251b417595b8258a50b441b83582503441b825c65934c5b825c6587441b834825c7541b825cb4074c5b825c2587441b825c258b441b825d1593541b8358250b441b825ca58b441b835025c7541b825d25934c1b825d25934c5b8358a50b441b825d9803441982613593441b825c25934c1b825035db441b8260b50b541b8260350b541b82603593441b815875db4c5b825024c7441b8261758b4c1b9260358b4c1b8248350b541b82592507481b915d758f585b9260f58f441b8158e58b585b924c35db441b82607593485b825cf50f441b824c3593441b8159258f485b9260b58b4c1b82603593481b8260f50f541b825450c74c5b8260b4cb541b825cf50f585b8260358b481b8260758f4c5b8259250b485b92613593481b8254358f441b825cb50b481b835d55cf585b9260358f441b8261758f4c5b915d74cb541b936174cb541b9260358f4c1b815d358b4c1b9258e507481b92613593485b8260b58b481b8260f58f4c5b825c350f441b825c34cb4c1b8361358b4c1b925864c7441b8258e50b485b935d258f485b925075db485b8261758f4c1b935da50b485b9254b4cb541b835da50f481b9361758f441b9361758b481b9255358b481b925035db481b8155350b541b935d950f4c5b9150e50b441b925cb4cb4c1b825c350b481b8250e4c7441b9254358b481b8254f4cb541b9),(56,23,0x61f50a5c75423759250a5874423761e60f58b4c2375c25da587442365d15925c7542365c25da58b442365da5ca5874423761f4ca5c75423761f50e5c75423761e60f58b4823761f50e58b586375c180e5cf54e1660180f4d7596165d750a5c7542375d55925cf54a376635535cb542374dd8075834421650c80b5874c61658e58a4c7442375d758e50b442375d65d350b4823749d807583442166195d75cf54237),(60,22,0x34805da5c75423635805da5c75423635005da5c754236259c8035034421634c05da5c754236259d8025034421615925ca5874423715c180e5cf54e1625da50a5874423725d250a58744237159258e4c74423725d55925874423715ce5ca58744237261f50e58b44237261f50e5874423725da58a4c744237258e50a4c744237259250a4c74423725d559258f4823725d158e58b4423725ce58a4c744237261f58a50748237)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_i_1:BinarySearch.sBV (Q0) 0 15 1 avP0 b_i_1:=BinarySearch.sAV xP0 hZ0 hQ0 hA0 (by decide) hB0 (BinarySearch.sBc v_i_0 (BinarySearch.sBn)) (by decide +kernel)
def b_i_2:ℕ × List ℕ:=(255,sU [(36,18,0x25874c53a25834413a25cf54d3a35834413a25c35413a25034413a25875853a25834c13a35874c53a25934c13b258b4c93a25874853a25cb5493a25834813a24c34413a35934853b358f4c13b258f4853b),(44,7,0x5da5c7541b95da58b585b961f5cb541b95d750b541b95d358b481b961358f585b95d758f4c5b9),(48,53,0x25da587441b91592587441b925da58b441b915925c7541b9250a587441b9259250b441b925ca587441b9261f50b541b9350a5c7541b915d75cb541b935da50b441b935d2587441b935d258b441b9261f58b4c1b9350e5c7541b925d5593541b925d5593549b9260f58b4c1b9258a4c7441b9261f4cb541b9158e58b441b92617593441b916135cb541b915d758f441b925d750b481b9261750b541b934ca5c7541b935da4c7441b9261f50f541b9350e587441b916175cf541b9258e4c7441b915925cf549b935535cb541b9260f58b481b9350e58b441b935d258f481b915d75cf541b9261358f441b9350e58b585b9161f50f585b935924c7441b9361f50f441b935ce587441b9261f58b481b935da507481b9358e50b441b9358a507481b9159258f481b925d350b481b9261358b481b935ce58b441b9250a4c7441b9)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_i_2:BinarySearch.sBV (Q0) 0 15 1 avP0 b_i_2:=BinarySearch.sAV xP0 hZ0 hQ0 hA0 (by decide) hB0 (BinarySearch.sBc v_i_0 (BinarySearch.sBc v_i_1 (BinarySearch.sBn))) (by decide +kernel)
def b_i_3:ℕ × List ℕ:=(255,sU [(36,34,0x35db4413b25874413b25db5413b258b4413b35934413b25934c53b15db5853b35cb5413b15935413b35db4c53b35d35413b35935853b35db4c13b250b4413b350b5413b358b4c13b35db4853b35db4813b35db4c93b15935493b15cf5853b350f5413b35cf5413b34cb5413b35934813b350f5853b358f4413b358f5853b24c74413b350f4413b358b4813b35d35493b358f4c53b258f4813b)])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v_i_3:BinarySearch.sBV (Q0) 0 15 1 avP0 b_i_3:=BinarySearch.sAV xP0 hZ0 hQ0 hA0 (by decide) hB0 (BinarySearch.sBc v_i_0 (BinarySearch.sBc v_i_1 (BinarySearch.sBc v_i_2 (BinarySearch.sBn)))) (by decide +kernel)
def bs_i:List (ℕ × List ℕ):=[b_i_0,b_i_1,b_i_2,b_i_3]
lemma bsOk_i:∀ b ∈ bs_i,BinarySearch.sBV (Q0) 0 15 1 avP0 b:=BinarySearch.sBc v_i_0 (BinarySearch.sBc v_i_1 (BinarySearch.sBc v_i_2 (BinarySearch.sBc v_i_3 (BinarySearch.sBn))))
def M_i:List (ℕ × ℕ):=[(0x14141000010144000000100010400004101400004041000000,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r_i_0:BinarySearch.sCB bs_i (Q0) 0 15 1 0x14141000010144000000100010400004101400004041000000 1 avP0 alN0=false:=by decide +kernel
lemma rAll_i:∀ p ∈ M_i,BinarySearch.sCB bs_i (Q0) 0 15 1 p.1 p.2 avP0 alN0=false:=fun p hp=>by simp only [M_i,List.mem_singleton] at hp;subst hp;exact r_i_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma signedImpossible (S:Finset ℕ) (sw:(S:Set ℕ) ⊆ WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 15 1 S):False:=
 BinarySearch.rejectMinimum_sym (Q:=pr G1 0) (L:=16) rfl hp0 (by decide) (by decide) hZ0 hQ0 hA0 (fun e he=>G1ok e (mF he)) sw hl baseFloor bsOk_i (by decide) (by decide +kernel) (by decide +kernel) rAll_i
end PEqualNP.Outside.L_meta_59437

open PEqualNP.Outside.L_meta_59437 in
theorem PEqualNP.Outside.L_meta_59437 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 2, 4, 0, 5, 1, 5, 3, 5, 1, 6, 2, 6, 3, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
 intro gates o hg one hf
 by_cases size : 16 ≤ gates.length
 · exact ⟨CC,23,by simp [CC],size,fun x=>(CC_f x).trans (dec_f x).symm⟩
 · have hD : PEqualNP.MetaComplexity.FanInTwo ⟨gates,o⟩ := by
    intro g h
    refine ⟨?_,(hg g h).2⟩
    rcases (hg g h).1 with e|e|e <;> simp [e]
   obtain ⟨q,u,hq,hu,st⟩ := stepsBridge ⟨gates,o⟩ hD (fun x=>(hf x).trans (dec_f x))
   change q ≤ gates.length at hq
   change u ≤ countNot gates at hu
   obtain ⟨gs,out,hm,hlen,eval⟩ := compareShort (by omega) hq (hu.trans (countNotAtMostOne gates one)) st baseFloor signedImpossible
   exact ⟨gs,out,hm,hlen,fun x=>(eval x).trans (dec_f x).symm⟩
