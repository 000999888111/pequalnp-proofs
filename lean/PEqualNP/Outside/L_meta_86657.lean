import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_86657
section D
namespace OD
variable {R : ℕ -> ℕ}
def op (d:Bool) (a b:ℕ):ℕ:=bif d then a|||b else a&&&b
lemma opC (d:Bool) (a b:ℕ):op d a b=op d b a:= by
 cases d<;>simp [op,Nat.and_comm,Nat.or_comm]
lemma opB (d:Bool) (a b i:ℕ):(op d a b).testBit i =
 bif d then a.testBit i||b.testBit i else a.testBit i&&b.testBit i:= by
 cases d<;>simp [op]
lemma oSf (d:Bool) (a:ℕ):op d a a=a:= by cases d<;>simp [op]
def Al (R:ℕ->ℕ) (d:Bool) (a b:ℕ):Prop:=(R a&&&R b)≤(bif d then 1 else 0)
lemma Al.symm {d:Bool} {a b:ℕ} (h:Al R d a b):Al R d b a:= by unfold Al at *;rwa [Nat.and_comm]
def Z0:ℕ->ℕ:=λ _=>0
lemma al0 (d:Bool) (a b:ℕ):Al Z0 d a b:= by simp [Al,Z0]
inductive Sol (R:ℕ->ℕ) (m T:ℕ):ℕ->Set ℕ->Prop
 | done {q:ℕ} {S:Set ℕ}:T∈S->Sol R m T q S
 | un {q:ℕ} {S:Set ℕ} {a:ℕ}:a∈S->Sol R m T q (insert (a^^^m) S)->Sol R m T (q+1) S
 | bi {q:ℕ} {S:Set ℕ} {d:Bool} {a b:ℕ}:a∈S->b∈S->Al R d a b →
  Sol R m T q (insert (op d a b) S)->Sol R m T (q+1) S
lemma Sol.mono {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S) :
 ∀{q':ℕ} {S':Set ℕ},q≤q'->S⊆S'->Sol R m T q' S':= by
 induction h with
 | done h=>intro q' S' _ hs;exact .done (hs h)
 | un h _ ih =>
  intro q' S' hq hs
  obtain ⟨r,rfl⟩:∃r,q'=r+1:=⟨q'-1,by omega⟩
  exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
 | bi h1 h2 ha _ ih =>
  intro q' S' hq hs
  obtain ⟨r,rfl⟩:∃r,q'=r+1:=⟨q'-1,by omega⟩
  exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
lemma Sol.rel {R':ℕ->ℕ} {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S) (hR:∀d a b,Al R d a b->Al R' d a b):Sol R' m T q S:= by
 induction h with
 | done h=>exact .done h
 | un h _ ih=>exact .un h ih
 | bi h1 h2 ha _ ih=>exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S):Sol Z0 m T q S:=h.rel λ d a b _=>al0 d a b
inductive Stp (m T:ℕ):ℕ->ℕ->Set ℕ->Prop
 | done {S}:T∈S->Stp m T 0 0 S
 | un {q u S a}:a∈S->Stp m T q u (insert (a^^^m) S)->Stp m T (q+1) (u+1) S
 | bi {q u S d a b}:a∈S->b∈S->Stp m T q u (insert (op d a b) S)->Stp m T (q+1) u S
lemma Stp.widen {m T q u S} (h:Stp m T q u S) :
 ∀{S'},S⊆S'->Stp m T q u S':= by
 induction h with
 | done h=>intro _ hs;exact .done (hs h)
 | un ha _ ih=>intro _ hs;exact .un (hs ha) (ih (Set.insert_subset_insert hs))
 | bi ha hb _ ih=>intro _ hs;exact .bi (hs ha) (hs hb) (ih (Set.insert_subset_insert hs))
lemma Stp.sol {m T q u S} (h:Stp m T q u S):Sol Z0 m T q S:= by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb (al0 _ _ _) ih
def NSh (m T k t:ℕ) (S:Set ℕ):Prop :=
 ∀q u,u≤t->q < k->q+t≤k+u->¬ Stp m T q u S
lemma NSh.of_sol {m T k t:ℕ} {S:Set ℕ} (h:∀q < k,¬ Sol Z0 m T q S):NSh m T k t S :=
 λ q _ _ hq _ hs=>h q hq hs.sol
lemma NSh.mono {m T k t:ℕ} {S S':Set ℕ} (h:NSh m T k t S') (hs:S⊆S'):NSh m T k t S :=
 λ q u hu hq hqt st=>h q u hu hq hqt (st.widen hs)
inductive Live (R:ℕ->ℕ) (m T:ℕ):ℕ->ℕ->Finset ℕ->Prop
 | stop:Live R m T 0 0 {T}
 | un {k t:ℕ} {a:ℕ} {U:Finset ℕ}:Live R m T k t (insert (a^^^m) U) →
  Live R m T (k+1) (t+1) (insert a U)
 | bi {k t:ℕ} {d:Bool} {a b:ℕ} {U:Finset ℕ}:a≠b->Al R d a b->Live R m T k t (insert (op d a b) U) →
  Live R m T (k+1) t (insert a (insert b U))
lemma Live.sol {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):Sol Z0 m T k (S:Set ℕ):= by
 induction h with
 | stop=>exact .done (by simp)
 | @un k t a U _ ih =>
  refine .un (a:=a) (by simp) (ih.mono le_rfl ?_)
  intro x hx;simp at hx ⊢;tauto
 | @bi k t d a b U _ _ _ ih =>
  refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
  intro x hx;simp at hx ⊢;tauto
lemma Live.steps {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):Stp m T k t (S:Set ℕ):= by
 induction h with
 | stop=>exact .done (by simp)
 | @un k t a U _ ih =>
  refine .un (a:=a) (by simp) (ih.widen ?_)
  intro x hx;simp at hx ⊢;tauto
 | @bi k t d a b U _ _ _ ih =>
  refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (ih.widen ?_)
  intro x hx;simp at hx ⊢;tauto
lemma Sol.live {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S) :
 ∃k≤q,∃t,∃S0:Finset ℕ,(S0:Set ℕ)⊆S∧Live R m T k t S0:= by
 induction h with
 | @done q S h=>exact ⟨0,by omega,0,{T},by simpa using h,.stop⟩
 | @un q S a ha _ ih =>
  obtain ⟨k,hk,t,S1,hs,hl⟩:=ih
  by_cases hg:a^^^m∈S1
  . refine ⟨k+1,by omega,t+1,insert a (S1.erase (a^^^m)),?_,.un (by rwa [Finset.insert_erase hg])⟩
    intro x hx
    simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    . exact ha
    . exact (hs h1).resolve_left h2
  . exact ⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e▸hx)),hl⟩
 | @bi q S d a b ha hb hal _ ih =>
  obtain ⟨k,hk,t,S1,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  . by_cases hab:a=b
    . subst hab;rw [oSf] at hs
      exact ⟨k,by omega,t,S1,λ x hx=>(hs hx).elim (λ e=>e▸ha) id,hl⟩
    refine ⟨k+1,by omega,t,insert a (insert b (S1.erase (op d a b))),?_,.bi hab hal (by rwa [Finset.insert_erase hg])⟩
    intro x hx
    simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    . exact ha
    . exact hb
    . exact (hs h1).resolve_left h2
  . exact ⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e▸hx)),hl⟩
def C (m:ℕ) (S:Set ℕ):Set ℕ:=S∪{0,m}
lemma CMn {m:ℕ} {S S':Set ℕ} (h:S⊆S'):C m S⊆C m S':=Set.union_subset_union_left _ h
lemma sC (m:ℕ) (S:Set ℕ):S⊆C m S:=Set.subset_union_left
def Un (m a:ℕ) (S S':Finset ℕ):Prop:=∃U,S=insert a U∧S'=insert (a^^^m) U
def Bi (R:ℕ->ℕ) (d:Bool) (a b:ℕ) (S S':Finset ℕ):Prop :=
 a≠b∧∃U,S=insert a (insert b U)∧S'=insert (op d a b) U∧Al R d a b
lemma Un.live {m T a k t:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hl:Live R m T k t S') :
 Live R m T (k+1) (t+1) S:= by obtain ⟨U,rfl,rfl⟩:=h;exact .un hl
lemma Bi.live {m T a b k t:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hl:Live R m T k t S') :
 Live R m T (k+1) t S:= by obtain ⟨hab,U,rfl,rfl,hal⟩:=h;exact .bi hab hal hl
lemma Bi.symm {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S'):Bi R d b a S S':= by
 obtain ⟨hab,U,rfl,rfl,hal⟩:=h
 exact ⟨hab.symm,U,Finset.insert_comm _ _ _,by rw [opC],hal.symm⟩
lemma Un.sub {m a:ℕ} {S S':Finset ℕ} (h:Un m a S S'):a∈S∧S'⊆insert (a^^^m) S:= by
 obtain ⟨U,rfl,rfl⟩:=h
 exact ⟨by simp,Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') :
 a∈S∧b∈S∧S'⊆insert (op d a b) S:= by
 obtain ⟨_,U,rfl,rfl,_⟩:=h
 refine ⟨by simp,by simp,Finset.insert_subset_insert _ ?_⟩
 intro x hx;simp [hx]
def Min (R:ℕ->ℕ) (m T k t:ℕ) (S:Finset ℕ):Prop:=Live R m T k t S∧NSh m T k t (C m S)
lemma Un.steps {m T a q u:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hs:Stp m T q u (C m S')) :
 Stp m T (q+1) (u+1) (C m S):= by
 obtain ⟨ha,hsub⟩:=h.sub
 refine .un (a:=a) (sC _ _ (by simpa using ha)) (hs.widen ?_)
 intro x hx
 rcases hx with hx|hx
 . have:=hsub hx;simp at this
   rcases this with rfl|h'
   . exact Or.inl rfl
   . exact Or.inr (Or.inl h')
 . exact Or.inr (Or.inr hx)
lemma Bi.steps {m T a b q u:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hs:Stp m T q u (C m S')) :
 Stp m T (q+1) u (C m S):= by
 obtain ⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (a:=a) (b:=b) (sC _ _ (by simpa using ha)) (sC _ _ (by simpa using hb)) (hs.widen ?_)
 intro x hx
 rcases hx with hx|hx
 . have:=hsub hx;simp at this
   rcases this with rfl|h'
   . exact Or.inl rfl
   . exact Or.inr (Or.inl h')
 . exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hl:Live R m T k t S')
 (hm:NSh m T (k+1) (t+1) (C m S)):Min R m T k t S' :=
 ⟨hl,λ q u hu hq hqt hs=>hm (q+1) (u+1) (by omega) (by omega) (by omega) (h.steps hs)⟩
lemma Bi.min {m T a b k t:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hl:Live R m T k t S')
 (hm:NSh m T (k+1) t (C m S)):Min R m T k t S' :=
 ⟨hl,λ q u hu hq hqt hs=>hm (q+1) u hu (by omega) (by omega) (h.steps hs)⟩
lemma Un.fresh {m T a k t:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hl:Live R m T k t S')
 (hm:NSh m T (k+1) (t+1) (C m S)):a^^^m∉C m S:= by
 intro hg
 apply hm k t (by omega) (by omega) (by omega)
 refine hl.steps.widen λ x hx=>?_
 have:=h.sub.2 hx;simp at this
 rcases this with rfl|h'
 . exact hg
 . exact Or.inl h'
lemma Bi.fresh {m T a b k t:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hl:Live R m T k t S')
 (hm:NSh m T (k+1) t (C m S)):op d a b∉C m S:= by
 intro hg
 apply hm k t le_rfl (by omega) (by omega)
 refine hl.steps.widen λ x hx=>?_
 have:=h.sub.2.2 hx;simp at this
 rcases this with rfl|h'
 . exact hg
 . exact Or.inl h'
lemma Min.size {m T:ℕ}:∀{k t:ℕ} {S:Finset ℕ},Min R m T k t S->S.card+t≤k+1∧t≤k:= by
 intro k t S ⟨hl,hm⟩
 induction hl with
 | stop=>simp
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  have ih:=ih (hu.min hl hm).2
  have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
  have h1:=Finset.card_insert_le a U
  rw [Finset.card_insert_of_notMem hf] at ih;omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  have ih:=ih (hu.min hl hm).2
  have hf:op d a b∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
  have h1:=Finset.card_insert_le a (insert b U)
  have h2:=Finset.card_insert_le b U
  rw [Finset.card_insert_of_notMem hf] at ih;omega
def phi (a n:ℕ) (X:Finset ℕ):Finset ℕ:=insert a (X.erase n)
lemma phi_un {m a n c:ℕ} {X X':Finset ℕ} (h:Un m c X X') (h1:c≠n) (h2:c^^^m≠n) :
 Un m c (phi a n X) (phi a n X'):= by
 obtain ⟨U,rfl,rfl⟩:=h
 refine ⟨insert a (U.erase n),?_,?_⟩<;>ext x<;>simp [phi]<;>grind
lemma phi_bi {a n b c:ℕ} {d:Bool} {X X':Finset ℕ} (h:Bi R d b c X X') (h1:b≠n) (h2:c≠n)
 (h3:op d b c≠n):Bi R d b c (phi a n X) (phi a n X'):= by
 obtain ⟨hab,U,rfl,rfl,hal⟩:=h
 refine ⟨hab,insert a (U.erase n),?_,?_,hal⟩<;>ext x<;>simp [phi]<;>grind
lemma phi_back {m a:ℕ} {X:Finset ℕ} (h:a^^^m∈X):Un m a (phi a (a^^^m) X) X :=
 ⟨X.erase (a^^^m),rfl,by rw [Finset.insert_erase h]⟩
lemma phi_start {m a:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hn:a^^^m∉S):phi a (a^^^m) S'=S:= by
 obtain ⟨U,rfl,rfl⟩:=h
 simp at hn
 simp [phi,hn.2]
lemma un_keep {m c n:ℕ} {X X':Finset ℕ} (h:Un m c X X') (hn:n∈X) (h1:c≠n):n∈X':= by
 obtain ⟨U,rfl,rfl⟩:=h
 simp at hn ⊢;exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n:ℕ} {d:Bool} {X X':Finset ℕ} (h:Bi R d b c X X') (hn:n∈X) (h1:b≠n)
 (h2:c≠n):n∈X':= by
 obtain ⟨_,U,rfl,rfl,_⟩:=h
 simp at hn ⊢;rcases hn with h|h|h
 . exact absurd h.symm h1
 . exact absurd h.symm h2
 . exact Or.inr h
lemma fMv {m T:ℕ}:∀(k t:ℕ) (S:Finset ℕ),Min R m T k t S->2≤S.card →
 (∃k0 d a b S1,k=k0+1∧Bi R d a b S S1∧Live R m T k0 t S1) ∨
 (∃k0 t0 a d c S1 S2,k=k0+2∧t=t0+1∧Un m a S S1∧Bi R d (a^^^m) c S1 S2∧Live R m T k0 t0 S2) ∨
 (∃k0 t0 a a' d S1 S2 S3,k=k0+3∧t=t0+2∧Un m a S S1∧a'≠a^^^m∧Un m a' S1 S2 ∧
  Bi R d (a^^^m) (a'^^^m) S2 S3∧Live R m T k0 t0 S3):= by
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih =>
 intro t S hS hc
 obtain ⟨hl,hm⟩:=hS
 cases hl with
 | stop=>simp at hc
 | @bi k t d a b U hab hal hl=>exact Or.inl ⟨k,d,a,b,_,rfl,⟨hab,U,rfl,rfl,hal⟩,hl⟩
 | @un k t a U hl =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  have hf:=hu.fresh hl hm
  have hn:a^^^m∉insert a U:=λ h=>hf (sC _ _ (by simpa using h))
  have hmin:=hu.min hl hm
  have hxx:∀c:ℕ,c^^^m^^^m=c:=λ c=>by simp
  have hc':2≤(insert (a^^^m) U).card:= by
   have h1:=Finset.card_insert_le a U
   rw [Finset.card_insert_of_notMem (λ h=>hn (by simp [h]))];omega
  generalize hS1:insert (a^^^m) U=S1 at *
  have hnS1:a^^^m∈S1:= by rw [← hS1];simp
  have hst:=phi_start hu hn
  have dbl:∀{c k2 t2 S2},Un m c S1 S2->Live R m T k2 t2 S2->k=k2+1->t=t2+1->c≠a^^^m∧c^^^m≠a^^^m:= by
   intro c k2 t2 S2 h2 hl2 hk ht'
   constructor
   . rintro rfl
     have hsub:=h2.sub.2
     rw [hxx] at hsub
     apply hm (k2+1) (t2+1) (by omega) (by omega) (by omega)
     refine .un (a:=a) (sC _ _ (by simp)) (hl2.steps.widen λ x hx=>?_)
     have h3:=hsub hx
     have h4:x∈insert a (insert (a^^^m) U):= by rw [hS1];exact h3
     simp at h4
     rcases h4 with rfl|rfl|h4
     . exact Or.inr (sC _ _ (by simp))
     . exact Or.inl rfl
     . exact Or.inr (sC _ _ (by simp [h4]))
   . intro e
     exact h2.fresh hl2 (by rw [← hk,← ht'];exact hmin.2) (sC _ _ (by rw [e];simpa using hnS1))
  rcases ih k (by omega) t S1 hmin hc' with
   ⟨k0,d,x,y,S2,rfl,hb,hl2⟩|⟨k0,t0,c,d,y,S2,S3,rfl,rfl,h1,hb,hl2⟩ |
   ⟨k0,t0,c,c',d,S2,S3,S4,rfl,rfl,h1,hne,h2,hb,hl2⟩
  . by_cases hx:x=a^^^m
    . subst hx;exact Or.inr (Or.inl ⟨k0,t,a,d,y,S1,S2,rfl,rfl,hu,hb,hl2⟩)
    by_cases hy:y=a^^^m
    . subst hy;exact Or.inr (Or.inl ⟨k0,t,a,d,x,S1,S2,rfl,rfl,hu,hb.symm,hl2⟩)
    have hg:op d x y≠a^^^m:=λ e=>hb.fresh hl2 hmin.2 (sC _ _ (by rw [e];simpa using hnS1))
    refine Or.inl ⟨k0+1,d,x,y,phi a (a^^^m) S2,rfl,?_,?_⟩
    . rw [← hst];exact phi_bi hb hx hy hg
    . exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
  . have hb1:=hb.live hl2
    obtain ⟨n1,n2⟩:=dbl h1 hb1 rfl rfl
    have hm2:=h1.min hb1 hmin.2
    by_cases hy:y=a^^^m
    . subst hy
      exact Or.inr (Or.inr ⟨k0,t0,a,c,d,S1,S2,S3,rfl,rfl,hu,n1,h1,hb.symm,hl2⟩)
    have hk2:=un_keep h1 hnS1 n1
    have hg:op d (c^^^m) y≠a^^^m:=λ e=>hb.fresh hl2 hm2.2 (sC _ _ (by rw [e];simpa using hk2))
    refine Or.inr (Or.inl ⟨k0+1,t0+1,c,d,y,phi a (a^^^m) S2,phi a (a^^^m) S3,rfl,rfl,?_,phi_bi hb n2 hy hg,?_⟩)
    . rw [← hst];exact phi_un h1 n1 n2
    . exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
  . have hb1:=hb.live hl2
    have hb2:=h2.live hb1
    obtain ⟨n1,n2⟩:=dbl h1 hb2 rfl rfl
    have hm2:=h1.min hb2 hmin.2
    have hk2:=un_keep h1 hnS1 n1
    have hm3:=h2.min hb1 hm2.2
    have n3:c'≠a^^^m:= by
     rintro rfl
     have hsub:=h2.sub.2
     rw [hxx] at hsub
     obtain ⟨hcS,hsub1⟩:=h1.sub
     have hcS':c∈insert a U:= by
      have:c∈insert (a^^^m) U:= by rw [hS1];exact hcS
      simp at this ⊢;exact Or.inr (this.resolve_left n1)
     apply hm (k0+1+1+1) (t0+2) (by omega) (by omega) (by omega)
     refine .un (a:=a) (sC _ _ (by simp)) (.un (a:=c) (Or.inr (sC _ _ (by simpa using hcS'))) (hb1.steps.widen λ x hx=>?_))
     have h3:x=a∨x=c^^^m∨x∈S1:= by
      have:=hsub hx;simp at this
      rcases this with h|h
      . exact Or.inl h
      . have:=hsub1 h;simp at this;exact Or.inr this
     rcases h3 with rfl|rfl|h3
     . exact Or.inr (Or.inr (sC _ _ (by simp)))
     . exact Or.inl rfl
     . rw [← hS1] at h3;simp at h3
       rcases h3 with rfl|h3
       . exact Or.inr (Or.inl rfl)
       . exact Or.inr (Or.inr (sC _ _ (by simp [h3])))
    have n4:c'^^^m≠a^^^m:=λ e=>h2.fresh hb1 hm2.2 (sC _ _ (by rw [e];simpa using hk2))
    have hk3:=un_keep h2 hk2 n3
    have hg:op d (c^^^m) (c'^^^m)≠a^^^m:=λ e=>hb.fresh hl2 hm3.2 (sC _ _ (by rw [e];simpa using hk3))
    refine Or.inr (Or.inr ⟨k0+1,t0+1,c,c',d,phi a (a^^^m) S2,phi a (a^^^m) S3,phi a (a^^^m) S4,rfl,rfl,?_,hne,
     phi_un h2 n3 n4,phi_bi hb n2 n4 hg,?_⟩)
    . rw [← hst];exact phi_un h1 n1 n2
    . exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
lemma and_op (d:Bool) (a b n:ℕ):op d a b&&&n=op d (a&&&n) (b&&&n):= by
 apply Nat.eq_of_testBit_eq;intro i
 cases d<;>simp [opB]<;>grind
lemma aNg {m n:ℕ} (hn:n&&&m=n) (a:ℕ):(a^^^m)&&&n=(a&&&n)^^^n:= by
 apply Nat.eq_of_testBit_eq;intro i
 have:=congrArg (λ x=>x.testBit i) hn
 simp at this ⊢
 grind
abbrev Cst (n x:ℕ):Prop:=x&&&n=0∨x&&&n=n
def Im (n:ℕ) (S:Finset ℕ):Set ℕ:=(λ x=>x&&&n) '' (S:Set ℕ)
lemma IMm {n x:ℕ} {S:Finset ℕ} (h:x∈S):x&&&n∈C n (Im n S):=Or.inl ⟨x,by simpa using h,rfl⟩
lemma Cst_mem {n x:ℕ} {S:Set ℕ} (h:Cst n x):x&&&n∈C n S:= by
 rcases h with h|h<;>simp [C,h]
lemma Cst_neg {m n a:ℕ} (hn:n&&&m=n):Cst n (a^^^m)↔Cst n a:= by
 unfold Cst;rw [aNg hn]
 constructor
 . rintro (h|h)
   . right;have:=congrArg (·^^^n) h;simpa using this
   . left;have:=congrArg (·^^^n) h;simpa using this
 . rintro (h|h)<;>simp [h]
lemma op_cst {n a b:ℕ} (d:Bool) (ha:Cst n a) :
 op d a b&&&n=0∨op d a b&&&n=n∨op d a b&&&n=b&&&n:= by
 rw [and_op]
 rcases ha with h|h<;>rw [h]<;>cases d
 . left;simp [op]
 . right;right;simp [op]
 . right;right;apply Nat.eq_of_testBit_eq;intro i;simp [op]
 . right;left;apply Nat.eq_of_testBit_eq;intro i;simp [op]
lemma op_cst2 {n a b:ℕ} (d:Bool) (ha:Cst n a) (hb:Cst n b):Cst n (op d a b):= by
 rcases op_cst (b:=b) d ha with h|h|h
 . exact Or.inl h
 . exact Or.inr h
 . unfold Cst at hb ⊢;rw [h];exact hb
lemma op_cst_mem {n a b:ℕ} {S:Finset ℕ} (d:Bool) (h:Cst n a∨Cst n b) (ha:a∈S) (hb:b∈S) :
 op d a b&&&n∈C n (Im n S):= by
 rcases h with h|h
 . rcases op_cst (b:=b) d h with e|e|e<;>rw [e]
   . simp [C]
   . simp [C]
   . exact IMm hb
 . rw [opC]
   rcases op_cst (b:=a) d h with e|e|e<;>rw [e]
   . simp [C]
   . simp [C]
   . exact IMm ha
lemma CIs {n g:ℕ} {S S':Finset ℕ} {Q:Set ℕ} (h:S'⊆insert g S) (hg:g&&&n∈Q)
 (hQ:C n (Im n S)⊆Q):C n (Im n S')⊆Q:= by
 rintro x (⟨y,hy,rfl⟩|hx)
 . have:=h hy;simp at this
   rcases this with rfl|h'
   . exact hg
   . exact hQ (IMm h')
 . exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n&&&m=n)
include hn
lemma Un.im {a q:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))) :
 Sol Z0 n (T&&&n) (q+1) (C n (Im n S)):= by
 obtain ⟨ha,hsub⟩:=h.sub
 refine .un (IMm ha) (hs.mono le_rfl (CIs hsub ?_ (Set.subset_insert _ _)))
 rw [aNg hn];exact Or.inl rfl
omit hn in
lemma Bi.im {a b q:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))) :
 Sol Z0 n (T&&&n) (q+1) (C n (Im n S)):= by
 obtain ⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (IMm ha) (IMm hb) (al0 _ _ _) (hs.mono le_rfl (CIs hsub ?_ (Set.subset_insert _ _)))
 rw [and_op];exact Or.inl rfl
lemma Un.kill {a q:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hc:Cst n a) (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))) :
 Sol Z0 n (T&&&n) q (C n (Im n S)) :=
 hs.mono le_rfl (CIs h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hc:Cst n a∨Cst n b)
 (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))):Sol Z0 n (T&&&n) q (C n (Im n S)) :=
 hs.mono le_rfl (CIs h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0:T&&&n≠0) (hT1:T&&&n≠n) {k t:ℕ} {S:Finset ℕ} (h:Min R m T k t S) :
 ∃q,q+(S.filter (Cst n)).card≤k∧Sol Z0 n (T&&&n) q (C n (Im n S)):= by
 obtain ⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine ⟨0,?_,.done (IMm (by simp))⟩
  rw [Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx
  rintro (h|h);exacts [hT0 h,hT1 h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  obtain ⟨q,hq,hs⟩:=ih (hu.min hl hm).2
  have h1:(U.filter (Cst n)).card≤((insert (a^^^m) U).filter (Cst n)).card :=
   Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  by_cases hc:Cst n a
  . refine ⟨q,?_,hu.kill hn hc hs⟩
    rw [Finset.filter_insert,ite_eq_left hc]
    have:=Finset.card_insert_le a (U.filter (Cst n));omega
  . refine ⟨q+1,?_,hu.im hn hs⟩
    rw [Finset.filter_insert,ite_eq_right hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  obtain ⟨q,hq,hs⟩:=ih (hu.min hl hm).2
  have hf:op d a b∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
  have h1:(U.filter (Cst n)).card≤((insert (op d a b) U).filter (Cst n)).card :=
   Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  have ca:=Finset.card_insert_le a (U.filter (Cst n))
  have cb:=Finset.card_insert_le b (U.filter (Cst n))
  by_cases hca:Cst n a
  . refine ⟨q,?_,hu.kill (Or.inl hca) hs⟩
    rw [Finset.filter_insert,ite_eq_left hca,Finset.filter_insert]
    by_cases hcb:Cst n b
    . rw [ite_eq_left hcb]
      rw [Finset.filter_insert,ite_eq_left (op_cst2 d hca hcb),Finset.card_insert_of_notMem (by simp [hf])] at hq
      have:=Finset.card_insert_le a (insert b (U.filter (Cst n)));omega
    . rw [ite_eq_right hcb];omega
  . rw [Finset.filter_insert,ite_eq_right hca,Finset.filter_insert]
    by_cases hcb:Cst n b
    . refine ⟨q,?_,hu.kill (Or.inr hcb) hs⟩
      rw [ite_eq_left hcb];omega
    . refine ⟨q+1,?_,hu.im hs⟩
      rw [ite_eq_right hcb];omega
end proj
section countProjection
variable {m T n : ℕ} (hn : n&&&m=n)
include hn
lemma Un.stepIm {a q u:ℕ} {S S':Finset ℕ} (h:Un m a S S')
 (hs:Stp n (T&&&n) q u (C n (Im n S'))):Stp n (T&&&n) (q+1) (u+1) (C n (Im n S)):= by
 obtain ⟨ha,hsub⟩:=h.sub
 refine .un (IMm ha) (hs.widen (CIs hsub ?_ (Set.subset_insert _ _)))
 rw [aNg hn];exact Or.inl rfl
omit hn in
lemma Bi.stepIm {a b q u:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S')
 (hs:Stp n (T&&&n) q u (C n (Im n S'))):Stp n (T&&&n) (q+1) u (C n (Im n S)):= by
 obtain ⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (IMm ha) (IMm hb) (hs.widen (CIs hsub ?_ (Set.subset_insert _ _)))
 rw [and_op];exact Or.inl rfl
lemma Un.stepKill {a q u:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hc:Cst n a)
 (hs:Stp n (T&&&n) q u (C n (Im n S'))):Stp n (T&&&n) q u (C n (Im n S)) :=
 hs.widen (CIs h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.stepKill {a b q u:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hc:Cst n a∨Cst n b)
 (hs:Stp n (T&&&n) q u (C n (Im n S'))):Stp n (T&&&n) q u (C n (Im n S)) :=
 hs.widen (CIs h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.projectCount (hT0:T&&&n≠0) (hT1:T&&&n≠n) {k t:ℕ} {S:Finset ℕ} (h:Min R m T k t S) :
 ∃q u,u≤t∧q+(S.filter (Cst n)).card+t≤k+u∧Stp n (T&&&n) q u (C n (Im n S)):= by
 obtain ⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine ⟨0,0,le_rfl,?_,.done (IMm (by simp))⟩
  rw [Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx
  rintro (h|h);exacts [hT0 h,hT1 h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  obtain ⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2
  have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
  have h1:(U.filter (Cst n)).card≤((insert (a^^^m) U).filter (Cst n)).card :=
   Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  by_cases hc:Cst n a
  . refine ⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩
    rw [Finset.filter_insert,ite_eq_left ((Cst_neg hn).2 hc),Finset.card_insert_of_notMem (by simp [hf])] at hq
    rw [Finset.filter_insert,ite_eq_left hc]
    have:=Finset.card_insert_le a (U.filter (Cst n));omega
  . refine ⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩
    rw [Finset.filter_insert,ite_eq_right hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  obtain ⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2
  have hf:op d a b∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
  have h1:(U.filter (Cst n)).card≤((insert (op d a b) U).filter (Cst n)).card :=
   Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  have ca:=Finset.card_insert_le a (U.filter (Cst n))
  have cb:=Finset.card_insert_le b (U.filter (Cst n))
  by_cases hca:Cst n a
  . refine ⟨q,u,hu',?_,hu.stepKill (Or.inl hca) hs⟩
    rw [Finset.filter_insert,ite_eq_left hca,Finset.filter_insert]
    by_cases hcb:Cst n b
    . rw [ite_eq_left hcb]
      rw [Finset.filter_insert,ite_eq_left (op_cst2 d hca hcb),Finset.card_insert_of_notMem (by simp [hf])] at hq
      have:=Finset.card_insert_le a (insert b (U.filter (Cst n)));omega
    . rw [ite_eq_right hcb];omega
  . rw [Finset.filter_insert,ite_eq_right hca,Finset.filter_insert]
    by_cases hcb:Cst n b
    . refine ⟨q,u,hu',?_,hu.stepKill (Or.inr hcb) hs⟩
      rw [ite_eq_left hcb];omega
    . refine ⟨q+1,u,hu',?_,hu.stepIm hs⟩
      rw [ite_eq_right hcb];omega
end countProjection
lemma Min.proper {m T k t:ℕ} (hT:T&&&m=T) (hT0:T≠0) (hT1:T≠m) {S:Finset ℕ} (hS:∀x∈S,x&&&m=x)
 (h:Min R m T k t S):0∉S∧m∉S:= by
 obtain ⟨q,u,hu,hq,hs⟩:=h.projectCount (n:=m) (by simp) (by rwa [hT]) (by rwa [hT])
 have hi:Im m S=(S:Set ℕ):= by
  ext x;constructor
  . rintro ⟨y,hy,rfl⟩;have:=hS y hy;simp only;rw [this];exact hy
  . intro hx;exact ⟨x,hx,hS x hx⟩
 rw [hi,hT] at hs
 have key:∀x∈S,¬ Cst m x:= by
  intro x hx hc
  have:0 < (S.filter (Cst m)).card:=Finset.card_pos.2 ⟨x,by simp [hx,hc]⟩
  exact h.2 q u hu (by omega) (by omega) hs
 exact ⟨λ h0=>key 0 h0 (Or.inl (by simp)),λ h1=>key m h1 (Or.inr (by simp))⟩
def sepb (N:ℕ) (d:Bool) (w i:ℕ):Bool :=
 bif d then xor (w.testBit i) (w.testBit (N+i)) else w.testBit i&&!w.testBit (N+i)
def pos' (t:ℕ):Bool:=decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i=true) (m2 : m.testBit (N+i)=true)
 (t1:T.testBit i=true) (t2:T.testBit (N+i)=false)
include t1 t2 m1 m2
lemma Live.cov {k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):∃w∈S,sepb N (pos' t) w i=true:= by
 induction h with
 | stop=>exact ⟨T,by simp,by simp [sepb,pos',t1,t2]⟩
 | @un k t a U _ ih =>
  obtain ⟨w,hw,hs⟩:=ih
  have weak:sepb N true w i=true:= by
   revert hs;cases pos' t<;>simp [sepb]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
  simp at hw
  rcases hw with rfl|hw
  . refine ⟨a,by simp,?_⟩
    revert weak;simp [sepb,pos',m1,m2]
  . exact ⟨w,by simp [hw],by simpa [pos'] using weak⟩
 | @bi k t d a b U _ _ _ ih =>
  obtain ⟨w,hw,hs⟩:=ih
  simp at hw
  rcases hw with rfl|hw
  . by_cases ha:sepb N (pos' t) a i=true
    . exact ⟨a,by simp,ha⟩
    . refine ⟨b,by simp,?_⟩
      revert hs ha
      unfold sepb;simp only [opB]
      cases pos' t<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
  . exact ⟨w,by simp [hw],hs⟩
end cov
def Uq (N:ℕ) (e:Bool) (S:Finset ℕ) (a i:ℕ):Prop :=
 sepb N e a i=true∧∀c∈S,c≠a->sepb N e c i=false
lemma sepb_weak {N w i:ℕ} (e:Bool) (h:sepb N e w i=true):sepb N true w i=true:= by
 revert h;cases e<;>simp [sepb]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
section rect
variable {N m T : ℕ}
def Lg (N m T i:ℕ):Prop:=m.testBit i=true∧m.testBit (N+i)=true∧T.testBit i=true∧T.testBit (N+i)=false
lemma bi_uq {a b k t c i:ℕ} {d e:Bool} {U:Finset ℕ} (he:e=true∨e=pos' t) (hl:Live R m T k t (insert (op d a b) U))
 (ha:a∉U) (hb:b∉U) (hi:Lg N m T i)
 (hc:c∈insert a (insert b U)) (h:Uq N e (insert a (insert b U)) c i) :
 Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:= by
 obtain ⟨w,hw,hs⟩:=hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
 have hs:sepb N e w i=true:= by
  rcases he with rfl|rfl
  . exact sepb_weak _ hs
  . exact hs
 by_cases hcc:c=a∨c=b
 . rw [ite_eq_left hcc]
   have hU:∀x∈U,sepb N e x i=false:= by
    intro x hx
    refine h.2 x (by simp [hx]) ?_
    rintro rfl
    rcases hcc with rfl|rfl;exacts [ha hx,hb hx]
   simp at hw
   rcases hw with rfl|hw
   . refine ⟨hs,λ x hx hne=>?_⟩
     simp at hx;exact hU x (hx.resolve_left hne)
   . rw [hU w hw] at hs;simp at hs
 . rw [ite_eq_right hcc]
   push Not at hcc
   refine ⟨h.1,λ x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl|hx
   . have h1:=h.2 a (by simp) (Ne.symm hcc.1)
     have h2:=h.2 b (by simp) (Ne.symm hcc.2)
     revert h1 h2;unfold sepb;simp only [opB]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
      cases b.testBit (N+i)<;>simp
   . exact h.2 x (by simp [hx]) hne
lemma un_uq {a c i:ℕ} {U:Finset ℕ} (hi:Lg N m T i) (ha:a∉U)
 (hc:c∈insert a U) (h:Uq N true (insert a U) c i) :
 Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:= by
 have hn:sepb N true (a^^^m) i=sepb N true a i:= by simp [sepb,hi.1,hi.2.1]
 by_cases hcc:c=a
 . rw [ite_eq_left hcc];subst hcc
   refine ⟨by rw [hn];exact h.1,λ x hx hne=>?_⟩
   simp at hx
   exact h.2 x (by simp [hx.resolve_left hne]) (λ e=>ha (e▸hx.resolve_left hne))
 . rw [ite_eq_right hcc]
   refine ⟨h.1,λ x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl|hx
   . rw [hn];exact h.2 a (by simp) (Ne.symm hcc)
   . exact h.2 x (by simp [hx]) hne
lemma pMm {x y g c:ℕ} {U:Finset ℕ} (hc:c∈insert x (insert y U)) :
 (if c=x∨c=y then g else c)∈insert g U:= by
 split_ifs with h
 . simp
 . simp only [Finset.mem_insert] at hc ⊢;tauto
lemma phi_ne {x y g a b:ℕ} {U:Finset ℕ} (hg:g∉U) (ha:a∈insert x (insert y U)) (hb:b∈insert x (insert y U))
 (hab:a≠b) (h:¬ ((a=x∨a=y)∧(b=x∨b=y))) :
 (if a=x∨a=y then g else a)≠(if b=x∨b=y then g else b):= by
 simp only [Finset.mem_insert] at ha hb
 split_ifs with p q q
 . exact absurd ⟨p,q⟩ h
 . rintro rfl;tauto
 . rintro rfl;tauto
 . exact hab
lemma bi_tight {a b k t:ℕ} {d:Bool} {U:Finset ℕ} (hab:a≠b) (hal:Al R d a b) (hl:Live R m T k t (insert (op d a b) U))
 (hm:NSh m T (k+1) t (C m ((insert a (insert b U):Finset ℕ):Set ℕ)))
 (hc:(insert a (insert b U)).card+t=k+2) :
 a∉U∧b∉U∧op d a b∉U∧(insert (op d a b) U).card+t=k+1∧Min R m T k t (insert (op d a b) U):= by
 have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
 have hf:op d a b∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
 have hmin:=hu.min hl hm
 have hs:=hmin.size.1
 rw [Finset.card_insert_of_notMem hf] at hs ⊢
 have h1:=Finset.card_insert_le a (insert b U)
 have h2:=Finset.card_insert_le b U
 have ha:a∉insert b U:=λ h=>by rw [Finset.insert_eq_of_mem h] at hc;omega
 have hb:b∉U:=λ h=>by rw [Finset.insert_eq_of_mem h] at hc h1;omega
 exact ⟨λ h=>ha (by simp [h]),hb,hf,by omega,hmin⟩
lemma un_tight {a k t:ℕ} {U:Finset ℕ} (hl:Live R m T k t (insert (a^^^m) U))
 (hm:NSh m T (k+1) (t+1) (C m ((insert a U:Finset ℕ):Set ℕ)))
 (hc:(insert a U).card+(t+1)=k+2) :
 a∉U∧a^^^m∉U∧(insert (a^^^m) U).card+t=k+1∧Min R m T k t (insert (a^^^m) U):= by
 have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
 have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
 have hmin:=hu.min hl hm
 have hs:=hmin.size.1
 rw [Finset.card_insert_of_notMem hf] at hs ⊢
 have h1:=Finset.card_insert_le a U
 have ha:a∉U:=λ h=>by rw [Finset.insert_eq_of_mem h] at hc;omega
 exact ⟨ha,hf,by omega,hmin⟩
lemma rect0 {k:ℕ} {S:Finset ℕ} (hl:Live R m T k 0 S) (hm:NSh m T k 0 (C m (S:Set ℕ)))
 (hc:S.card=k+1) {i1 i2 j1 j2:ℕ} (h1:Lg N m T i1) (h2:Lg N m T i2) (h3:Lg N m T j1) (h4:Lg N m T j2) :
 ∀{a b:ℕ},a∈S->b∈S->a≠b →
 (∀w∈S,w.testBit i1=w.testBit i2)->(∀w∈S,w.testBit (N+j1)=w.testBit (N+j2)) →
 Uq N false S a i1->Uq N false S b i2->Uq N false S a j1->Uq N false S b j2->False:= by
 generalize ht:0=t at hl
 induction hl with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | un=>omega
 | @bi k t d x y U hxy hal hl ih =>
  subst ht
  intro a b ha hb hab r1 r2 u1 u2 u3 u4
  obtain ⟨hx,hy,hg,hc',hmin⟩:=bi_tight hxy hal hl hm (by simpa using hc)
  have tr:∀{c i},Lg N m T i->c∈insert x (insert y U)->Uq N false (insert x (insert y U)) c i →
   Uq N false (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi hc h=>bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hc h
  by_cases hab':(a=x∨a=y)∧(b=x∨b=y)
  . have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4
    rw [ite_eq_left hab'.1] at v1 v3;rw [ite_eq_left hab'.2] at v2 v4
    have hop:op d x y=op d a b:= by
     rcases hab' with ⟨rfl|rfl,rfl|rfl⟩
     . exact absurd rfl hab
     . rfl
     . exact opC _ _ _
     . exact absurd rfl hab
    rw [hop] at v1 v2 v3 v4
    have e1:=r1 b hb;have e2:=r2 b hb
    have n1:=u1.2 b hb (Ne.symm hab);have n3:=u3.2 b hb (Ne.symm hab)
    have s1:=v1.1;have s3:=v3.1;have s2:=u2.1;have s4:=u4.1
    revert e1 e2 n1 n3 s1 s3 s2 s4
    unfold sepb;simp only [opB]
    cases d<;>simp<;>grind
  . refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    . exact pMm ha
    . exact pMm hb
    . exact phi_ne hg ha hb hab hab'
    . intro w hw;simp at hw
      rcases hw with rfl|hw
      . simp only [opB,r1 x (by simp),r1 y (by simp)]
      . exact r1 w (by simp [hw])
    . intro w hw;simp at hw
      rcases hw with rfl|hw
      . simp only [opB,r2 x (by simp),r2 y (by simp)]
      . exact r2 w (by simp [hw])
lemma polar {k t:ℕ} {S:Finset ℕ} (hl:Live R m T k t S) (hm:NSh m T k t (C m (S:Set ℕ)))
 (hc:S.card+t=k+1) {i j:ℕ} (h1:Lg N m T i) (h2:Lg N m T j) :
 ∀{a:ℕ},a∈S->Uq N true S a i->Uq N true S a j->a.testBit i=a.testBit j:= by
 induction hl with
 | stop=>intro a ha _ _;simp at ha;subst ha;rw [h1.2.2.1,h2.2.2.1]
 | @un k t x U hl ih =>
  intro a ha u1 u2
  obtain ⟨hx,hg,hc',hmin⟩:=un_tight hl hm (by omega)
  have:=ih hmin.2 hc' (a:=if a=x then x^^^m else a) (by split_ifs with h<;>simp at ha ⊢;tauto)
   (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
  split_ifs at this with h
  . subst h;simpa [h1.1,h2.1] using this
  . exact this
 | @bi k t d x y U hxy hal hl ih =>
  intro a ha u1 u2
  obtain ⟨hx,hy,hg,hc',hmin⟩:=bi_tight hxy hal hl hm (by omega)
  have v1:=bi_uq (Or.inl rfl) hl hx hy h1 ha u1
  have v2:=bi_uq (Or.inl rfl) hl hx hy h2 ha u2
  have:=ih hmin.2 hc' (pMm ha) v1 v2
  split_ifs at this v1 v2 with h
  . obtain ⟨b,hb,hab,hop⟩:∃b∈insert x (insert y U),b≠a∧op d x y=op d a b:= by
     rcases h with rfl|rfl
     . exact ⟨y,by simp,Ne.symm hxy,rfl⟩
     . exact ⟨x,by simp,hxy,opC _ _ _⟩
    rw [hop] at this v1 v2
    have n1:=u1.2 b hb hab;have n2:=u2.2 b hb hab
    have s1:=v1.1;have s2:=v2.1;have p1:=u1.1;have p2:=u2.1
    revert this n1 n2 s1 s2 p1 p2
    unfold sepb;simp only [opB]
    cases d<;>simp<;>grind
  . exact this
lemma rect1 {k t:ℕ} {S:Finset ℕ} (hl:Live R m T k t S) (hm:NSh m T k t (C m (S:Set ℕ)))
 (hc:S.card+t=k+1) {i1 i2 j1 j2:ℕ} (h1:Lg N m T i1) (h2:Lg N m T i2) (h3:Lg N m T j1) (h4:Lg N m T j2) :
 ∀{a b:ℕ},a∈S->b∈S->a≠b →
 (∀w∈S,w.testBit i1=w.testBit i2)->(∀w∈S,w.testBit (N+j1)=w.testBit (N+j2)) →
 Uq N true S a i1->Uq N true S b i2->Uq N true S a j1->Uq N true S b j2->False:= by
 induction hl with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t x U hl ih =>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4
  obtain ⟨hx,hg,hc',hmin⟩:=un_tight hl hm (by omega)
  refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
  . split_ifs with h<;>simp at ha ⊢;tauto
  . split_ifs with h<;>simp at hb ⊢;tauto
  . split_ifs with p q q
    . exact absurd (p.trans q.symm) hab
    . intro e;simp at hb;rw [← e] at hb;rcases hb with h|h
      . exact q (by rw [← e,h])
      . exact hg h
    . intro e;simp at ha;rw [e] at ha;rcases ha with h|h
      . exact p (by rw [e,h])
      . exact hg h
    . exact hab
  . intro w hw;simp at hw
    rcases hw with rfl|hw
    . simp [r1 x (by simp),h1.1,h2.1]
    . exact r1 w (by simp [hw])
  . intro w hw;simp at hw
    rcases hw with rfl|hw
    . simp [r2 x (by simp),h3.2.1,h4.2.1]
    . exact r2 w (by simp [hw])
 | @bi k t d x y U hxy hal hl ih =>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4
  obtain ⟨hx,hy,hg,hc',hmin⟩:=bi_tight hxy hal hl hm (by omega)
  have tr:∀{c i},Lg N m T i->c∈insert x (insert y U)->Uq N true (insert x (insert y U)) c i →
   Uq N true (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi hc h=>bi_uq (Or.inl rfl) hl hx hy hi hc h
  by_cases hab':(a=x∨a=y)∧(b=x∨b=y)
  . have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4
    rw [ite_eq_left hab'.1] at v1 v3;rw [ite_eq_left hab'.2] at v2 v4
    have hpol:=polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
    have hop:op d x y=op d a b:= by
     rcases hab' with ⟨rfl|rfl,rfl|rfl⟩
     . exact absurd rfl hab
     . rfl
     . exact opC _ _ _
     . exact absurd rfl hab
    rw [hop] at v1 v2 v3 v4 hpol
    have e1:=r1 a ha;have e2:=r2 a ha;have e1b:=r1 b hb;have e2b:=r2 b hb
    have n1:=u1.2 b hb (Ne.symm hab);have n3:=u3.2 b hb (Ne.symm hab)
    have n2:=u2.2 a ha hab;have n4:=u4.2 a ha hab
    have s1:=v1.1;have s3:=v3.1;have s2:=v2.1;have s4:=v4.1
    have p1:=u1.1;have p2:=u2.1;have p3:=u3.1;have p4:=u4.1
    revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
    unfold sepb;simp only [opB]
    cases d<;>simp<;>grind
  . refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    . exact pMm ha
    . exact pMm hb
    . exact phi_ne hg ha hb hab hab'
    . intro w hw;simp at hw
      rcases hw with rfl|hw
      . simp only [opB,r1 x (by simp),r1 y (by simp)]
      . exact r1 w (by simp [hw])
    . intro w hw;simp at hw
      rcases hw with rfl|hw
      . simp only [opB,r2 x (by simp),r2 y (by simp)]
      . exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T : ℕ}
def Ht (N m T:ℕ) (e:Bool) (S:Finset ℕ) (a b:ℕ):Prop:=∃i1 i2 j1 j2,Lg N m T i1∧Lg N m T i2∧Lg N m T j1∧Lg N m T j2 ∧
 (∀w∈S,w.testBit i1=w.testBit i2)∧(∀w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧
 Uq N e S a i1∧Uq N e S b i2∧Uq N e S a j1∧Uq N e S b j2∧a.testBit i1=a.testBit j1∧b.testBit i2=b.testBit j2
lemma Ht.symm {e:Bool} {S:Finset ℕ} {a b:ℕ} (h:Ht N m T e S a b):Ht N m T e S b a:= by
 obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 exact ⟨i2,i1,j2,j1,l2,l1,l4,l3,λ w hw=>(r1 w hw).symm,λ w hw=>(r2 w hw).symm,u2,u1,u4,u3,p2,p1⟩
lemma bi_uq2 {a b k t c i:ℕ} {d e:Bool} {U:Finset ℕ} (he:e=true∨e=pos' t) (hl:Live R m T k t (insert (op d a b) U))
 (hi:Lg N m T i) (hc:c∈insert a (insert b U)) (h1:c=a->a∉U) (h2:c=b->b∉U)
 (h:Uq N e (insert a (insert b U)) c i) :
 Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:= by
 obtain ⟨w,hw,hs⟩:=hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
 have hs:sepb N e w i=true:= by
  rcases he with rfl|rfl
  . exact sepb_weak _ hs
  . exact hs
 by_cases hcc:c=a∨c=b
 . rw [ite_eq_left hcc]
   have hcU:c∉U:= by
    rcases hcc with rfl|rfl;exacts [h1 rfl,h2 rfl]
   have hU:∀x∈U,sepb N e x i=false:= by
    intro x hx
    refine h.2 x (by simp [hx]) ?_
    rintro rfl;exact hcU hx
   simp at hw
   rcases hw with rfl|hw
   . refine ⟨hs,λ x hx hne=>?_⟩
     simp at hx;exact hU x (hx.resolve_left hne)
   . rw [hU w hw] at hs;simp at hs
 . rw [ite_eq_right hcc]
   push Not at hcc
   refine ⟨h.1,λ x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl|hx
   . have h1:=h.2 a (by simp) (Ne.symm hcc.1)
     have h2:=h.2 b (by simp) (Ne.symm hcc.2)
     revert h1 h2;unfold sepb;simp only [opB]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
      cases b.testBit (N+i)<;>simp
   . exact h.2 x (by simp [hx]) hne
lemma pol_op {a b i:ℕ} {d e:Bool} (ha:sepb N e a i=true) (hb:sepb N e b i=false) (ho:sepb N e (op d a b) i=true) :
 (op d a b).testBit i=a.testBit i:= by
 revert ha hb ho;unfold sepb;simp only [opB]
 cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
  cases b.testBit (N+i)<;>simp
lemma pol_phi {a b c i:ℕ} {d e:Bool} {U:Finset ℕ} (hab:a≠b) (h:Uq N e (insert a (insert b U)) c i)
 (hu:Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i) :
 (if c=a∨c=b then op d a b else c).testBit i=c.testBit i:= by
 by_cases hcc:c=a∨c=b
 . rw [ite_eq_left hcc] at hu ⊢
   rcases hcc with rfl|rfl
   . exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
   . rw [opC] at hu ⊢
     exact pol_op h.1 (h.2 a (by simp) hab) hu.1
 . rw [ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2:ℕ} {d e:Bool} {U:Finset ℕ} (hab:a≠b) (he:e=true∨e=pos' t) (hl:Live R m T k t (insert (op d a b) U))
 (hc1:c1∈insert a (insert b U)) (hc2:c2∈insert a (insert b U))
 (h1:c1=a->a∉U) (h1':c1=b->b∉U) (h2:c2=a->a∉U) (h2':c2=b->b∉U)
 (h:Ht N m T e (insert a (insert b U)) c1 c2) :
 Ht N m T e (insert (op d a b) U) (if c1=a∨c1=b then op d a b else c1) (if c2=a∨c2=b then op d a b else c2):= by
 obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have v1:=bi_uq2 he hl l1 hc1 h1 h1' u1
 have v2:=bi_uq2 he hl l2 hc2 h2 h2' u2
 have v3:=bi_uq2 he hl l3 hc1 h1 h1' u3
 have v4:=bi_uq2 he hl l4 hc2 h2 h2' u4
 refine ⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,v1,v2,v3,v4,?_,?_⟩
 . intro w hw;simp at hw
   rcases hw with rfl|hw
   . simp only [opB,r1 a (by simp),r1 b (by simp)]
   . exact r1 w (by simp [hw])
 . intro w hw;simp at hw
   rcases hw with rfl|hw
   . simp only [opB,r2 a (by simp),r2 b (by simp)]
   . exact r2 w (by simp [hw])
 . rw [pol_phi hab u1 v1,pol_phi hab u3 v3,p1]
 . rw [pol_phi hab u2 v2,pol_phi hab u4 v4,p2]
lemma ht_merge {a b k t:ℕ} {d e:Bool} {U:Finset ℕ} (hab:a≠b) (he:e=true∨e=pos' t) (hl:Live R m T k t (insert (op d a b) U))
 (ha:a∉U) (hb:b∉U) (h:Ht N m T e (insert a (insert b U)) a b):False:= by
 obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have v1:=(bi_uq2 he hl l1 (by simp) (λ _=>ha) (λ _=>hb) u1).1
 have v2:=(bi_uq2 he hl l2 (by simp) (λ _=>ha) (λ _=>hb) u2).1
 have v3:=(bi_uq2 he hl l3 (by simp) (λ _=>ha) (λ _=>hb) u3).1
 have v4:=(bi_uq2 he hl l4 (by simp) (λ _=>ha) (λ _=>hb) u4).1
 simp only [true_or,or_true,if_true] at v1 v2 v3 v4
 have e1:=r1 a (by simp);have e2:=r2 a (by simp);have e1b:=r1 b (by simp);have e2b:=r2 b (by simp)
 have n1:=u1.2 b (by simp) (Ne.symm hab);have n3:=u3.2 b (by simp) (Ne.symm hab)
 have n2:=u2.2 a (by simp) hab;have n4:=u4.2 a (by simp) hab
 have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1
 revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
 unfold sepb;simp only [opB]
 cases e<;>cases d<;>simp<;>grind
lemma un_uq2 {a c i:ℕ} {U:Finset ℕ} (hi:Lg N m T i) (h1:c=a->a∉U) (hc:c∈insert a U) (h:Uq N true (insert a U) c i) :
 Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:= by
 by_cases hca:c=a
 . exact un_uq hi (h1 hca) hc h
 . rw [ite_eq_right hca]
   have hn:sepb N true (a^^^m) i=sepb N true a i:= by simp [sepb,hi.1,hi.2.1]
   refine ⟨h.1,λ x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl|hx
   . rw [hn];exact h.2 a (by simp) (Ne.symm hca)
   . exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2:ℕ} {U:Finset ℕ} (hc1:c1∈insert a U) (hc2:c2∈insert a U) (h1:c1=a->a∉U) (h2:c2=a->a∉U)
 (h:Ht N m T true (insert a U) c1 c2) :
 Ht N m T true (insert (a^^^m) U) (if c1=a then a^^^m else c1) (if c2=a then a^^^m else c2):= by
 obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have pp:∀{c i j:ℕ},m.testBit i=true->m.testBit j=true->c.testBit i=c.testBit j →
  (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:= by
  intro c i j m1 m2 p
  split_ifs with h
  . subst h;simp [m1,m2,p]
  . exact p
 refine ⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,un_uq2 l1 h1 hc1 u1,un_uq2 l2 h2 hc2 u2,un_uq2 l3 h1 hc1 u3,un_uq2 l4 h2 hc2 u4,
  pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 . intro w hw;simp at hw
   rcases hw with rfl|hw
   . simp [r1 a (by simp),l1.1,l2.1]
   . exact r1 w (by simp [hw])
 . intro w hw;simp at hw
   rcases hw with rfl|hw
   . simp [r2 a (by simp),l3.2.1,l4.2.1]
   . exact r2 w (by simp [hw])
lemma chrom {e:Bool} {k t:ℕ} {S:Finset ℕ} (hl:Live R m T k t S) (hm:NSh m T k t (C m (S:Set ℕ)))
 (he:e=true∨t=0) :
 ∃(x:ℕ) (f:ℕ->ℕ),S.card+t+x=k+1∧(∀a∈S,f a≤x)∧∀a∈S,∀b∈S,a≠b->Ht N m T e S a b->f a≠f b:= by
 induction hl with
 | stop =>
  refine ⟨0,λ _=>0,by simp,by simp,?_⟩
  intro a ha b hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U hl ih =>
  have he1:e=true:=he.resolve_right (by omega)
  subst he1
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
  have hmin:=hu.min hl hm
  obtain ⟨x,f,hx,hfx,hc⟩:=ih hmin.2 (Or.inl rfl)
  rw [Finset.card_insert_of_notMem hf] at hx
  have sm:∀{i1 i2:ℕ},m.testBit i1=true->m.testBit i2=true->(∀w∈insert a U,w.testBit i1=w.testBit i2) →
   ∀w∈insert (a^^^m) U,w.testBit i1=w.testBit i2:= by
   intro i1 i2 m1 m2 r w hw
   simp at hw
   rcases hw with rfl|hw
   . simp [r a (by simp),m1,m2]
   . exact r w (by simp [hw])
  by_cases ha:a∈U
  . have eS:insert a U=U:=Finset.insert_eq_of_mem ha
    refine ⟨x+1,λ c=>if c=a then x+1 else f c,by rw [eS];omega,?_,?_⟩
    . intro c hcS
      rw [eS] at hcS
      by_cases hca:c=a
      . simp [hca]
      . simp only [hca,if_false]
        have:=hfx c (by simp [hcS]);omega
    . intro c1 h1 c2 h2 h12 hh
      rw [eS] at h1 h2
      by_cases q1:c1=a
      . have q2:c2≠a:=λ e=>h12 (q1.trans e.symm)
        have:=hfx c2 (by simp [h2])
        simp only [q1,q2,if_true,if_false];omega
      . by_cases q2:c2=a
        . have:=hfx c1 (by simp [h1])
          simp only [q1,q2,if_true,if_false];omega
        . simp only [q1,q2,if_false]
          refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
          obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hh
          have tr:∀{c i:ℕ},c≠a->Lg N m T i->Uq N true (insert a U) c i->Uq N true (insert (a^^^m) U) c i:= by
           intro c i hca hi h
           refine ⟨h.1,λ y hy hne=>?_⟩
           simp at hy
           rcases hy with rfl|hy
           . have hn:sepb N true (a^^^m) i=sepb N true a i:= by simp [sepb,hi.1,hi.2.1]
             rw [hn];exact h.2 a (by simp) (Ne.symm hca)
           . exact h.2 y (by simp [hy]) hne
          exact ⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,tr q1 l1 u1,tr q2 l2 u2,tr q1 l3 u3,tr q2 l4 u4,p1,p2⟩
  . rw [Finset.card_insert_of_notMem ha]
    have mem:∀{c:ℕ},c∈insert a U->(if c=a then a^^^m else c)∈insert (a^^^m) U:= by
     intro c hcS;split_ifs with h<;>simp at hcS ⊢;tauto
    refine ⟨x,λ c=>f (if c=a then a^^^m else c),by omega,λ c hcS=>hfx _ (mem hcS),?_⟩
    intro c1 h1 c2 h2 h12 hh
    refine hc _ (mem h1) _ (mem h2) ?_ ?_
    . split_ifs with p q q
      . exact absurd (p.trans q.symm) h12
      . intro e;simp at h2;rw [← e] at h2;rcases h2 with h|h
        . exact q (by rw [← e,h])
        . exact hf h
      . intro e;simp at h1;rw [e] at h1;rcases h1 with h|h
        . exact p (by rw [e,h])
        . exact hf h
      . exact h12
    . obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hh
      have pp:∀{c i j:ℕ},m.testBit i=true->m.testBit j=true->c.testBit i=c.testBit j →
       (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:= by
       intro c i j m1 m2 p
       split_ifs with h
       . subst h;simp [m1,m2,p]
       . exact p
      exact ⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,un_uq l1 ha h1 u1,un_uq l2 ha h2 u2,un_uq l3 ha h1 u3,un_uq l4 ha h2 u4,
       pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  have hfS:op d a b∉insert a (insert b U):=λ h=>hu.fresh hl hm (sC _ _ (by simpa using h))
  have hf:op d a b∉U:=λ h=>hfS (by simp [h])
  have hmin:=hu.min hl hm
  have he2:e=true∨e=pos' t:= by
   rcases he with h|h
   . exact Or.inl h
   . subst h;cases e<;>simp [pos']
  obtain ⟨x,f,hx,hfx,hc⟩:=ih hmin.2 he
  rw [Finset.card_insert_of_notMem hf] at hx
  have mem:∀{c:ℕ},c∈insert a (insert b U)->(if c=a∨c=b then op d a b else c)∈insert (op d a b) U:=λ h=>pMm h
  by_cases ha:a∈U
  . by_cases hb:b∈U
    . have eS:insert a (insert b U)=U:= by rw [Finset.insert_eq_of_mem hb,Finset.insert_eq_of_mem ha]
      refine ⟨x+2,λ c=>if c=a then x+2 else if c=b then x+1 else f c,by rw [eS];omega,?_,?_⟩
      . intro c hcS
        rw [eS] at hcS
        have:=hfx c (by simp [hcS])
        dsimp only;split_ifs<;>omega
      . intro c1 h1 c2 h2 h12 hh
        have k1:=h1;have k2:=h2
        rw [eS] at h1 h2
        have f1:=hfx c1 (by simp [h1]);have f2:=hfx c2 (by simp [h2])
        by_cases q1:c1=a
        . have q2:c2≠a:=λ e=>h12 (q1.trans e.symm)
          simp only [q1,q2,if_true,if_false];split_ifs<;>omega
        . by_cases q2:c2=a
          . simp only [q1,q2,if_true,if_false];split_ifs<;>omega
          . by_cases q3:c1=b
            . have q4:c2≠b:=λ e=>h12 (q3.trans e.symm)
              simp only [q1,q2,q3,q4,if_true,if_false];rw [if_neg (Ne.symm hab)];omega
            . by_cases q4:c2=b
              . simp only [q1,q2,q3,q4,if_true,if_false];rw [if_neg (Ne.symm hab)];omega
              . simp only [q1,q2,q3,q4,if_false]
                have:=ht_bi hab he2 hl k1 k2 (λ e=>absurd e q1) (λ e=>absurd e q3) (λ e=>absurd e q2) (λ e=>absurd e q4) hh
                simp only [q1,q2,q3,q4,or_self,if_false] at this
                exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
    . have eS:insert a (insert b U)=insert b U:=Finset.insert_eq_of_mem (by simp [ha])
      refine ⟨x+1,λ c=>if c=a then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      . rw [eS,Finset.card_insert_of_notMem hb];omega
      . intro c hcS
        have:=hfx _ (mem hcS)
        dsimp only;by_cases hca:c=a
        . simp [hca]
        . simp only [hca,if_false,false_or] at this ⊢;omega
      . intro c1 h1 c2 h2 h12 hh
        have f1:=hfx _ (mem h1);have f2:=hfx _ (mem h2)
        by_cases q1:c1=a
        . have q2:c2≠a:=λ e=>h12 (q1.trans e.symm)
          simp only [q1,q2,if_true,if_false,false_or] at f2 ⊢;omega
        . by_cases q2:c2=a
          . simp only [q1,q2,if_true,if_false,false_or] at f1 ⊢;omega
          . have:=ht_bi hab he2 hl h1 h2 (λ e=>absurd e q1) (λ _=>hb) (λ e=>absurd e q2) (λ _=>hb) hh
            simp only [q1,q2,if_false,false_or] at this f1 f2 ⊢
            refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
            have h1':c1=b∨c1∈U:= by simp at h1;tauto
            have h2':c2=b∨c2∈U:= by simp at h2;tauto
            split_ifs with p q q
            . exact absurd (p.trans q.symm) h12
            . intro e;exact hf (e▸h2'.resolve_left q)
            . intro e;exact hf (e▸h1'.resolve_left p)
            . exact h12
  . by_cases hb:b∈U
    . have eS:insert a (insert b U)=insert a U:= by rw [Finset.insert_eq_of_mem hb]
      refine ⟨x+1,λ c=>if c=b then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      . rw [eS,Finset.card_insert_of_notMem ha];omega
      . intro c hcS
        have:=hfx _ (mem hcS)
        dsimp only;by_cases hca:c=b
        . simp [hca]
        . simp only [hca,if_false,or_false] at this ⊢;omega
      . intro c1 h1 c2 h2 h12 hh
        have f1:=hfx _ (mem h1);have f2:=hfx _ (mem h2)
        by_cases q1:c1=b
        . have q2:c2≠b:=λ e=>h12 (q1.trans e.symm)
          simp only [q1,q2,if_true,if_false,or_false] at f2 ⊢;omega
        . by_cases q2:c2=b
          . simp only [q1,q2,if_true,if_false,or_false] at f1 ⊢;omega
          . have:=ht_bi hab he2 hl h1 h2 (λ _=>ha) (λ e=>absurd e q1) (λ _=>ha) (λ e=>absurd e q2) hh
            simp only [q1,q2,if_false,or_false] at this f1 f2 ⊢
            refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
            have h1':c1=a∨c1∈U:= by simp at h1;tauto
            have h2':c2=a∨c2∈U:= by simp at h2;tauto
            split_ifs with p q q
            . exact absurd (p.trans q.symm) h12
            . intro e;exact hf (e▸h2'.resolve_left q)
            . intro e;exact hf (e▸h1'.resolve_left p)
            . exact h12
    . refine ⟨x,λ c=>f (if c=a∨c=b then op d a b else c),?_,λ c hcS=>hfx _ (mem hcS),?_⟩
      . rw [Finset.card_insert_of_notMem (by simp [hab,ha]),Finset.card_insert_of_notMem hb];omega
      . intro c1 h1 c2 h2 h12 hh
        by_cases hab':(c1=a∨c1=b)∧(c2=a∨c2=b)
        . exfalso
          have:Ht N m T e (insert a (insert b U)) a b:= by
           rcases hab' with ⟨rfl|rfl,rfl|rfl⟩
           . exact absurd rfl h12
           . exact hh
           . exact hh.symm
           . exact absurd rfl h12
          exact ht_merge hab he2 hl ha hb this
        . exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
           (ht_bi hab he2 hl h1 h2 (λ _=>ha) (λ _=>hb) (λ _=>ha) (λ _=>hb) hh)
end chrom
structure W where
 s:Nat
 a:Nat
 b:Nat
 c:Nat
 r:Nat
 p:Nat
 q:Nat
 sp0:Nat
 spN:Nat
structure X where
 w:W
 s:Nat
 p:Nat
 q:Nat
 u:Nat
structure Cm where
 a:List Nat
 b:List Nat
def NN:Nat:=0x1a2
def AA:Nat:=0x1fff7ffdfff5fff7ffd7ffd6eefffb77777ff7ff6affddd6ebffedafff5ffed7ffdfff7ffafff6fff7ffb6fff0000000000000000
def HX:Nat:=0x22291400125000a0012800200080050009000800490000000000000000000
def HY:Nat:=0x20008002000a000800280029110004888880080095000000000000000000000000000000000000000000000000000000000000000
noncomputable section core
def mkWC (l s a b c r:Nat):W :=
 (λ p=>(λ q=>(λ pq=>⟨s,a,b,c,r,p,q,Nat.xor p pq,Nat.xor q pq⟩) (Nat.land p q)) (Nat.land (Nat.shiftRight s NN) l)) (Nat.land s l)
def spW (d:Bool) (w:W):Nat:=Bool.rec (motive:=λ _=>Nat) w.sp0 (Nat.lor w.sp0 w.spN) d
def tGW (d:Bool) (v:List W):Nat->Nat->Nat :=
 List.rec (motive:=λ _=>Nat->Nat->Nat) (λ _ b=>b)
  (λ w _ ih a b=>(λ u=>ih (Nat.lor a u) (Nat.lor b (Nat.land a u))) (spW d w)) v
def wW0 (d:Bool) (l:Nat) (v:List W):Nat:=Nat.xor l (tGW d v 0 0)
def st (n:Nat) (f:Nat->Bool):Bool:=f n
def sp (d:Bool) (l s:Nat):Nat :=
 Bool.rec (motive:=λ _=>Nat) ((λ x=>Nat.xor x (Nat.land x (Nat.shiftRight s NN))) (Nat.land s l))
  (Nat.land (Nat.xor s (Nat.shiftRight s NN)) l) d
def cov (d:Bool) (l:Nat) (v:List W):Nat :=
 List.rec (motive:=λ _=>Nat) 0 (λ w _ ih=>Nat.lor (sp d l w.s) ih) v
def tGo (d:Bool) (l:Nat) (v:List W):Nat->Nat->Nat :=
 List.rec (motive:=λ _=>Nat->Nat->Nat) (λ _ b=>b)
  (λ w _ ih a b=>(λ u=>ih (Nat.lor a u) (Nat.lor b (Nat.land a u))) (sp d l w.s)) v
def twice (d:Bool) (l:Nat) (v:List W):Nat:=tGo d l v 0 0
def hit (f e:Nat):Bool:=Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) true false (Nat.beq (Nat.land (Nat.land f e) HY) 0)) false (Nat.beq (Nat.land (Nat.land f HX) e) 0)
def hits (f:Nat) (m:List Nat):Bool:=(List.rec (motive:=λ _=>Bool) (false) (λ e _ ih=>(Bool.rec (motive:=λ _=>Bool) (ih) (true) (hit f e))) (m))
def flag (d:Bool) (l o:Nat) (w:W):Nat:=Nat.add (Nat.land (sp d l w.s) o) AA
def flag2 (d:Bool) (l o:Nat) (w:W):Nat :=
 (λ u=>Bool.rec (motive:=λ _=>Nat) (Nat.add u AA)
  (Bool.rec (motive:=λ _=>Nat) (Nat.add u AA) (flag true l o w) (Nat.beq u 0)) d) (Nat.land (sp false l w.s) o)
def app (x y:List Nat):List Nat:=List.rec (motive:=λ _=>List Nat) y (λ e _ ih=>e :: ih) x
def anyE (m:List Nat):Bool:=List.rec (motive:=λ _=>Bool) false (λ f t ih=>Bool.rec (motive:=λ _=>Bool) ih true (hits f t)) m
def fhit (f:Nat) (m:List Nat):List Nat :=
 List.rec (motive:=λ _=>List Nat) [] (λ e _ ih=>Bool.rec (motive:=λ _=>List Nat) ih (e :: ih) (hit f e)) m
def clq3 (m:List Nat):Bool :=
 List.rec (motive:=λ _=>Bool) false (λ f t ih =>
  List.rec (motive:=λ _=>Bool) false (λ _ t1 _ =>
   List.rec (motive:=λ _=>Bool) false (λ _ _ _=>Bool.rec (motive:=λ _=>Bool) ih true (anyE (fhit f t))) t1) t) m
def clq4 (m:List Nat):Bool :=
 List.rec (motive:=λ _=>Bool) false (λ f t ih =>
  List.rec (motive:=λ _=>Bool) false (λ _ t1 _ =>
   List.rec (motive:=λ _=>Bool) false (λ _ t2 _ =>
    List.rec (motive:=λ _=>Bool) false (λ _ _ _=>Bool.rec (motive:=λ _=>Bool) ih true (clq3 (fhit f t))) t2) t1) t) m
def clq5 (m:List Nat):Bool :=
 List.rec (motive:=λ _=>Bool) false (λ f t ih =>
  List.rec (motive:=λ _=>Bool) false (λ _ t1 _ =>
   List.rec (motive:=λ _=>Bool) false (λ _ t2 _ =>
    List.rec (motive:=λ _=>Bool) false (λ _ t3 _ =>
     List.rec (motive:=λ _=>Bool) false (λ _ _ _=>Bool.rec (motive:=λ _=>Bool) ih true (clq4 (fhit f t))) t3) t2) t1) t) m
def clq6 (m:List Nat):Bool :=
 List.rec (motive:=λ _=>Bool) false (λ f t ih =>
  List.rec (motive:=λ _=>Bool) false (λ _ t1 _ =>
   List.rec (motive:=λ _=>Bool) false (λ _ t2 _ =>
    List.rec (motive:=λ _=>Bool) false (λ _ t3 _ =>
     List.rec (motive:=λ _=>Bool) false (λ _ t4 _ =>
      List.rec (motive:=λ _=>Bool) false (λ _ _ _=>Bool.rec (motive:=λ _=>Bool) ih true (clq5 (fhit f t))) t4) t3) t2) t1) t) m
def rmF (f:Nat) (m:List Nat):List Nat :=
 List.rec (motive:=λ _=>List Nat) [] (λ e t ih=>Bool.rec (motive:=λ _=>List Nat) (e :: ih) t (hit f e)) m
def iN0 (xs:List Nat):Bool:=List.rec (motive:=λ _=>Bool) true (λ _ _ _=>false) xs
def iL1 (xs:List Nat):Bool:=List.rec (motive:=λ _=>Bool) true (λ _ t _=>iN0 t) xs
def iL2 (xs:List Nat):Bool:=List.rec (motive:=λ _=>Bool) true (λ _ t _=>iL1 t) xs
def sNG (cs:List Cm):Bool->Bool :=
 List.rec (motive:=λ _=>Bool->Bool) (λ _=>true)
  (λ c _ ih s=>Bool.rec (motive:=λ _=>Bool)
   (Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (ih true) (iL1 c.b)) (ih true) (iL1 c.a))
    false s)
   (ih s) (iN0 c.b)) cs
def jRN (k:List Cm->Nat) (f:Nat) (cs:List Cm):List Nat->List Nat->List Cm->Nat :=
 List.rec (motive:=λ _=>List Nat->List Nat->List Cm->Nat) (λ S O R=>k (⟨S,O⟩ :: R))
  (λ c _ ih S O R=>Bool.rec (motive:=λ _=>Nat)
   (Bool.rec (motive:=λ _=>Nat) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
   (Bool.rec (motive:=λ _=>Nat) (ih (app c.b S) (app c.a O) R) 0 (hits f c.b)) (hits f c.a)) cs
def bRN (m:List Nat):List Cm->Nat :=
 List.rec (motive:=λ _=>List Cm->Nat) (λ cs=>Bool.rec (motive:=λ _=>Nat) 2 1 (sNG cs false))
  (λ f _ ih cs=>jRN ih f cs [f] [] []) m
def rUW (d:Bool) (o:Nat) (v:List W):List Nat->Bool :=
 List.rec (motive:=λ _=>List Nat->Bool) (λ _=>false)
  (λ w _ ih m=>(λ u=>Bool.rec (motive:=λ _=>Bool)
   ((λ f=>Bool.rec (motive:=λ _=>Bool) (ih (f :: m)) true (hits f m)) (Nat.add u AA))
   (ih m) (Nat.beq u 0)) (Nat.land (spW d w) o)) v
def fLW (d:Bool) (o:Nat) (v:List W):List Nat :=
 List.rec (motive:=λ _=>List Nat) []
  (λ w _ ih=>(λ u0 =>
   Bool.rec (motive:=λ _=>List Nat) (Nat.add u0 AA :: ih)
    (Bool.rec (motive:=λ _=>List Nat) ih
     ((λ u1=>Bool.rec (motive:=λ _=>List Nat) (Nat.add u1 AA :: ih) ih (Nat.beq u1 0)) (Nat.land w.spN o)) d)
    (Nat.beq u0 0)) (Nat.land w.sp0 o)) v
def mkX (d:Bool) (_l o:Nat) (v:List W):List X :=
 List.rec (motive:=λ _=>List X) [] (λ w _ ih=>⟨w,w.s,w.p,w.q,Nat.land (spW d w) o⟩ :: ih) v
def rm (x y:Nat) (v:List W):(List W->Bool)->Bool :=
 List.rec (motive:=λ _=>(List W->Bool)->Bool) (λ h=>h []) (λ w _ ih h=>Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) (ih (λ r=>h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def rm1 (x:Nat) (v:List W):(List W->Bool)->Bool :=
 List.rec (motive:=λ _=>(List W->Bool)->Bool) (λ h=>h []) (λ w _ ih h=>Bool.rec (motive:=λ _=>Bool) (ih (λ r=>h (w :: r))) (ih h) (Nat.beq w.s x)) v
def ins (o:W) (v:List W):(List W->Bool)->Bool :=
 List.rec (motive:=λ _=>(List W->Bool)->Bool) (λ h=>h [o]) (λ w t ih h=>Bool.rec (motive:=λ _=>Bool) (ih (λ r=>h (w :: r))) (Bool.rec (motive:=λ _=>Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def chd (f:Nat->List W->Bool) (g:Nat) (mk:(List W->Bool)->Bool) (z:Nat):Bool :=
 Bool.rec (motive:=λ _=>Bool) false (st z (λ z=>mk (f z))) (Nat.beq (Nat.land z g) g)
def kids (f:Nat->List W->Bool) (g e n z x y a c':Nat) (oa oc:Bool) (r0:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool)
  (Bool.rec (motive:=λ _=>Bool) false
   ((λ za =>
    Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool) false (chd f g (rm1 a r0) (Nat.sub z y)) oa)
     (Bool.rec (motive:=λ _=>Bool)
      (Bool.rec (motive:=λ _=>Bool)
       (Bool.rec (motive:=λ _=>Bool) false (chd f g (λ h=>h r0) (Nat.sub za y)) (Nat.ble (Nat.succ (Nat.succ n)) e))
       true
       (Bool.rec (motive:=λ _=>Bool) false (chd f g (rm1 a r0) (Nat.sub z y)) oa))
      true
      (Bool.rec (motive:=λ _=>Bool) false (rm1 c' r0 (f za)) oc))
     (Nat.beq (Nat.land za g) g))
    (Nat.sub z x))
   (Nat.ble (Nat.succ n) e))
  true
  (Bool.rec (motive:=λ _=>Bool) false (Bool.rec (motive:=λ _=>Bool) false (rm a c' r0 (f z)) oc) oa)
def mR_ (nr:Nat) (f:Nat->List W->Bool) (m g e n z:Nat) (v:List W) (a c:W) (oa oc:Bool) (s p q x y:Nat):Bool :=
 (λ w=>(λ z0=>(λ zb =>
  Bool.rec (motive:=λ _=>Bool) false
   (Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool)
     ((λ pq=>ins ⟨s,x,y,w,nr,p,q,Nat.xor p pq,Nat.xor q pq⟩ v (kids f g e n z0 a.c c.c a.s c.s oa oc)) (Nat.land p q))
     false (Nat.beq s m))
    false (Nat.beq s 0))
   (Nat.beq (Nat.land zb g) g))
  (Bool.rec (motive:=λ _=>Nat) (Bool.rec (motive:=λ _=>Nat) (Nat.sub (Nat.sub z0 a.c) c.c) (Nat.sub z0 a.c) oc) (Bool.rec (motive:=λ _=>Nat) (Nat.sub z0 c.c) z0 oc) oa))
  (Nat.sub (Nat.add z (Nat.land a.c c.c)) w))
  (Nat.lor x y)
def mid (f:Nat->List W->Bool) (m g e n z:Nat) (v:List W) (a c:W) (oa oc:Bool) (s p q x y:Nat):Bool :=
 mR_ 0 f m g e n z v a c oa oc s p q x y
def oaF (u s':Nat):Bool:=Bool.rec (motive:=λ _=>Bool) (Nat.beq (Nat.land u s') u) true (Nat.beq u 0)
def oaT (u q':Nat):Bool:=Bool.rec (motive:=λ _=>Bool) (Nat.beq (Nat.land u q') 0) true (Nat.beq u 0)
def f0 (h:W->W->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool) (a c:W) (oa oc:Bool) (s p q x y:Nat):Bool :=
 Bool.rec (motive:=λ _=>Bool) false (Bool.rec (motive:=λ _=>Bool) false (h a c true true s p q x y) oc) oa
def f1 (h:W->W->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool) (a c:W) (oa oc:Bool) (s p q x y:Nat):Bool :=
 Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (h a c false true s p q x y) oc) (h a c true oc s p q x y) oa
def f2 (h:W->W->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool) (a c:W) (oa oc:Bool) (s p q x y:Nat):Bool:=h a c oa oc s p q x y
def pair (h:W->W->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool) (a c:X):Bool :=
 X.rec (motive:=λ _=>Bool) (λ a s p q u=>X.rec (motive:=λ _=>Bool) (λ c s' p' q' u'=>(Bool.rec (motive:=λ _=>Bool) (h a c (oaT u q') (oaT u' q) (Nat.lor s s') (Nat.lor p p') (Nat.lor q q') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (oaF u p') (oaF u' p) (Nat.land s s') (Nat.land p p') (Nat.land q q') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p:X->Bool) (xs:List X):Bool:=(List.rec (motive:=λ _=>Bool) (false) (λ c _ jh=>(Bool.rec (motive:=λ _=>Bool) (jh) (true) (p c))) (xs))
def pairs (h:X->X->Bool) (xs:List X):Bool :=
 (List.rec (motive:=λ _=>Bool) (false) (λ a r ih=>(Bool.rec (motive:=λ _=>Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q:Nat) (h:X->X->Bool) (xs:List X):Bool :=
 List.rec (motive:=λ _=>Bool) false
  (λ a _ ih=>Bool.rec (motive:=λ _=>Bool) ih (scan (λ c=>Bool.rec (motive:=λ _=>Bool) (h a c) false (Nat.beq c.s q)) xs) (Nat.beq a.s q)) xs
def pairsQ (q q':Nat) (h:X->X->Bool) (xs:List X):Bool :=
 List.rec (motive:=λ _=>Bool) false
  (λ a _ ih=>Bool.rec (motive:=λ _=>Bool) ih
   (List.rec (motive:=λ _=>Bool) false (λ c _ jh=>Bool.rec (motive:=λ _=>Bool) jh (h a c) (Nat.beq c.s q')) xs)
   (Nat.beq a.s q)) xs
def fs (xs:List X):List X:=List.rec (motive:=λ _=>List X) [] (λ a _ ih=>Bool.rec (motive:=λ _=>List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h:X->X->Bool) (xs:List X):Bool :=
 List.rec (motive:=λ _=>List X->Bool) (λ _=>false)
  (λ a r ih zs=>Bool.rec (motive:=λ _=>Bool) (ih (a :: zs))
   (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) (ih zs) true (scan (h a) zs)) true (scan (h a) r))
   (Nat.beq a.w.r 0)) xs []
def pairsS (h:X->X->Bool) (xs:List X):Bool:=pairs h (fs xs)
def nots (f:Nat->Nat->List W->Bool) (l m g e n z q:Nat) (v r:List W):Bool :=
 (List.rec (motive:=λ _=>Bool) (false) (λ a _ ih=>(Bool.rec (motive:=λ _=>Bool) (ih) (true) ((Bool.rec (motive:=λ _=>Bool) ((st (Nat.xor a.s m) (λ s=>(st (Nat.sub z a.c) (λ z=>ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v=>(Bool.rec (motive:=λ _=>Bool) ((Bool.rec (motive:=λ _=>Bool) (false) (chd (f s) g (λ h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive:=λ _=>Bool) (false) (chd (f s) g (rm1 a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def cGW (l:Nat) (v:List W):Nat->Nat->(Nat->Nat->Bool)->Bool :=
 List.rec (motive:=λ _=>Nat->Nat->(Nat->Nat->Bool)->Bool)
  (λ a b k=>k a (Nat.xor l b))
  (λ w _ ih a b k=>ih (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k) v
def n0G (f:Nat->Nat->List W->Bool) (l m g e n z q miss o0:Nat) (v r:List W):Bool :=
 List.rec (motive:=λ _=>Bool) false (λ a _ ih=>Bool.rec (motive:=λ _=>Bool) ih true
  (Bool.rec (motive:=λ _=>Bool)
   (Bool.rec (motive:=λ _=>Bool) false
    ((λ okRm=>(λ okKp =>
     Bool.rec (motive:=λ _=>Bool) false
      (st (Nat.xor a.s m) (λ s=>st (Nat.sub z a.c) (λ z1 =>
       ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v' =>
        Bool.rec (motive:=λ _=>Bool)
         (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (λ h=>h v') (Nat.sub z1 a.c)) okKp)
         true
         (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (rm1 a.s v') z1) okRm)))))
      (Bool.rec (motive:=λ _=>Bool) okKp true okRm))
     (Nat.ble (Nat.succ n) e))
     (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)))
    (Nat.beq (Nat.land a.spN miss) miss))
   false (Nat.beq (Nat.succ a.s) q))) r
def nt0 (f:Nat->Nat->List W->Bool) (l m g e n z q:Nat) (v:List W):Bool :=
 cGW l v 0 0 (λ c0 o0=>n0G f l m g e n z q (Nat.xor l c0) o0 v v)
def pos (t:Nat):Bool:=match t with|0=>false|_+1=>true
def wst (d:Bool) (l:Nat) (v:List W):Nat:=Nat.xor l (twice d l v)
def node (f:Nat->List W->Bool) (d:Bool) (l m g e n z:Nat) (v:List W) (go:(X->X->Bool)->List X->Bool):Bool :=
 (λ h=>(λ xs=>Bool.rec (motive:=λ _=>Bool) (go (pair (f0 h)) xs)
  (Bool.rec (motive:=λ _=>Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
  (mkX d l (wW0 d l v) v))
 (mid f m g e (Nat.pred n) z v)
def frz (v:List W):List W :=
 List.rec (motive:=λ _=>List W) [] (λ w _ ih=>⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN⟩ :: ih) v
def max0 (v:List W):Nat :=
 List.rec (motive:=λ _=>Nat) 0 (λ w _ ih=>Bool.rec (motive:=λ _=>Nat) ih (Bool.rec (motive:=λ _=>Nat) w.s ih (Nat.ble w.s ih)) (Nat.beq w.r 0)) v
def midO (thr:Nat) (f:Nat->List W->Bool) (m g e n z:Nat) (v:List W) (a c:W) (oa oc:Bool) (s p q x y:Nat):Bool :=
 Bool.rec (motive:=λ _=>Bool) (mid f m g e n z v a c oa oc s p q x y) false (Nat.ble s thr)
def nodeO (thr:Nat) (f:Nat->List W->Bool) (d:Bool) (l m g e n z:Nat) (v:List W) (go:(X->X->Bool)->List X->Bool):Bool :=
 (λ h=>(λ xs=>Bool.rec (motive:=λ _=>Bool) (go (pair (f0 h)) xs)
  (Bool.rec (motive:=λ _=>Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
  (mkX d l (wW0 d l v) v))
 (midO thr f m g e (Nat.pred n) z v)
def prd (t:Nat) (h:Nat->Bool):Bool:=match t with|0=>false|n+1=>h n
def cv (d:Bool) (l:Nat) (v:List W) (b:Bool):Bool :=
 Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false b (Nat.beq (cov d l v) l)) b d
def tst (d:Bool) (l e:Nat) (v:List W) (F:Nat->Bool):Bool :=
 (λ n=>Bool.rec (motive:=λ _=>Bool)
  (Bool.rec (motive:=λ _=>Bool)
   (Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool) (F 0)
      (Bool.rec (motive:=λ _=>Bool) (F 0) (Bool.rec (motive:=λ _=>Bool) (F 0) false (clq6 (fLW d (wW0 d l v) v))) (Nat.ble 6 n))
      (Nat.beq (Nat.succ (Nat.succ (Nat.succ (Nat.succ n)))) e))
     (Bool.rec (motive:=λ _=>Bool) (F 0) (Bool.rec (motive:=λ _=>Bool) (F 0) false (clq5 (fLW d (wW0 d l v) v))) (Nat.ble 5 n))
     (Nat.beq (Nat.succ (Nat.succ (Nat.succ n))) e))
    (Bool.rec (motive:=λ _=>Bool) (F 0) (Bool.rec (motive:=λ _=>Bool) (F 0) false (clq4 (fLW d (wW0 d l v) v))) (Nat.ble 4 n))
    (Nat.beq (Nat.succ (Nat.succ n)) e))
   ((λ m=>Bool.rec (motive:=λ _=>Bool)
    ((λ r=>Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) (F 1) (F 0) (Nat.beq r 1)) false (Nat.beq r 0)) (bRN m []))
    (F 0) (iL2 m)) (fLW d (wW0 d l v) v))
   (Nat.beq (Nat.succ n) e))
  (Bool.rec (motive:=λ _=>Bool) (F 0) false (rUW d (wW0 d l v) v [])) (Nat.beq n e)) v.length
def ntC (d:Bool) (l:Nat) (f:Nat->Nat->List W->Bool) (m g e n z q:Nat) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool) (nt0 f l m g e n z q v) (nots (λ q z v=>cv true l v (f q z v)) l m g e n z q v v) d
def mv (F:Nat->Nat->Nat->List W->Bool) (l m g k t z:Nat) (v:List W) (y:Nat):Bool :=
 (λ n=>Bool.rec (motive:=λ _=>Bool) (prd t (λ s=>(λ v'=>ntC (pos s) l (λ q z v=>tst (pos s) l (Nat.sub k s) v (λ y =>
  Bool.rec (motive:=λ _=>Bool) (prd s (λ s=>ntC (pos s) l (λ q' z v=>tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (λ y =>
   node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q')))
   m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v)) true
   (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q))))
  m g (Nat.sub (Nat.sub k s) y) n z 0 v') (frz v))) true
  (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g:Nat) (fuel:Nat):Nat->Nat->Nat->List W->Bool :=
 Nat.rec (motive:=λ _=>Nat->Nat->Nat->List W->Bool) (λ _ _ _ _=>true)
  (λ _ ih k t z v=>Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y=>mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def lk1 (l m g K:Nat) (fuel:Nat):Nat->Nat->Nat->List W->Bool :=
 Nat.rec (motive:=λ _=>Nat->Nat->Nat->List W->Bool) (λ _ _ _ _=>true)
  (λ _ ih k t z v=>Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y =>
   Bool.rec (motive:=λ _=>Bool) (mv (look l m g K) l m g k t z v y) true
    (nodeO (max0 v) (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
lemma bR (c e t:Bool):(Bool.rec (motive:=λ _=>Bool) e t c:Bool)=bif c then t else e:= by cases c<;>rfl
lemma st_eq (n:ℕ) (f:ℕ->Bool):st n f=f n:= by cases n<;>rfl
lemma nl (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma no (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma nx (a b:ℕ):Nat.xor a b=a^^^b:=rfl
lemma nsr (a b:ℕ):Nat.shiftRight a b=a >>> b:=rfl
lemma spB (d:Bool) (l s i:ℕ):(sp d l s).testBit i=(l.testBit i&&sepb NN d s i):= by
 cases d<;>simp [sp,sepb,nl,nx,nsr,Nat.testBit_shiftRight] <;>
  cases l.testBit i<;>cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma cvB (d:Bool) (l i:ℕ) (v:List W):(cov d l v).testBit i=true↔∃w∈v,(sp d l w.s).testBit i=true:= by
 induction v with
 | nil=>simp [cov]
 | cons w v ih =>
  change (Nat.lor (sp d l w.s) (cov d l v)).testBit i=true↔_
  simp [no,ih]
lemma twiceGo_bit (d:Bool) (l i:ℕ) (v:List W) :
 ∀a b,(tGo d l v a b).testBit i=false →
  b.testBit i=false ∧
  (∀w∈v,¬ (a.testBit i=true∧(sp d l w.s).testBit i=true)) ∧
  v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)):= by
 induction v with
 | nil=>intro a b h;exact ⟨h,by simp,by simp⟩
 | cons w v ih =>
  intro a b h
  change (tGo d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)))).testBit i=false at h
  obtain ⟨hb,ha,hp⟩:=ih _ _ h
  simp only [no,nl,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at hb
  refine ⟨hb.1,?_,List.pairwise_cons.2 ⟨λ w' hw' ⟨h1,h2⟩=>?_,hp⟩⟩
  . intro x hx ⟨hax,hsx⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl|hx
    . rcases hb.2 with h1|h1<;>simp_all
    . exact ha x hx ⟨by simp [no,hax],hsx⟩
  . exact ha w' hw' ⟨by simp [no,h1],h2⟩
lemma twice_bit (d:Bool) (l i:ℕ) (v:List W) (h:(twice d l v).testBit i=false) :
 v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
 (twiceGo_bit d l i v 0 0 h).2.2
def Rep (v:List W) (S:Finset ℕ):Prop:=(v.map W.s).Nodup∧(v.map W.s).toFinset=S
lemma Rep.mem {v:List W} {S:Finset ℕ} (h:Rep v S) {x:ℕ}:x∈S↔∃w∈v,w.s=x:= by
 rw [← h.2];simp
lemma Rep.inj {v:List W} {S:Finset ℕ} (h:Rep v S) {w w':W} (hw:w∈v) (hw':w'∈v) (e:w.s=w'.s):w=w' :=
 List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v:List W} {S:Finset ℕ} (h:Rep v S):S.card=v.length:= by
 rw [← h.2,List.toFinset_card_of_nodup h.1,List.length_map]
lemma uq_of {d:Bool} {l i:ℕ} {v:List W} {S:Finset ℕ} (h:Rep v S) {w:W} (hw:w∈v)
 (hu:(Nat.land (sp d l w.s) (wst d l v)).testBit i=true):l.testBit i=true∧Uq NN d S w.s i:= by
 simp only [nl,wst,nx,Nat.testBit_and,Nat.testBit_xor,Bool.and_eq_true,spB] at hu
 obtain ⟨⟨hl,hs⟩,ht⟩:=hu
 have ht:(twice d l v).testBit i=false:= by simpa [hl] using ht
 refine ⟨hl,hs,λ c hc hne=>?_⟩
 obtain ⟨w',hw',rfl⟩:=h.mem.1 hc
 have hp:=twice_bit d l i v ht
 haveI:Std.Symm (λ w w':W=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
  ⟨λ a b h h'=>h h'.symm⟩
 have:=hp.forall hw hw' (λ e=>hne (by rw [e]))
 simp only [spB,hl,hs,Bool.true_and,true_and] at this
 simpa using this
lemma f2p {r:List W} {S:Finset ℕ} {d:Bool} {l:ℕ} (hr:Rep r S) {w:W} (hw:w∈r) :
 ∃u p,flag2 d l (wst d l r) w=u+AA ∧
  (∀i,u.testBit i=true->l.testBit i=true∧Uq NN d S w.s i∧w.s.testBit i=p):= by
 cases d
 . refine ⟨Nat.land (sp false l w.s) (wst false l r),true,rfl,λ i hi=>?_⟩
   obtain ⟨q1,q2⟩:=uq_of hr hw (d:=false) hi
   refine ⟨q1,q2,?_⟩
   simp only [nl,Nat.testBit_and,spB,Bool.and_eq_true] at hi
   have hs:=hi.1.2;revert hs;simp only [sepb,cond_false];cases w.s.testBit i<;>simp
 . change ∃u p,(Bool.rec (motive:=λ _=>ℕ) (flag false l (wst true l r) w) (flag true l (wst true l r) w)
    (Nat.beq (Nat.land (sp false l w.s) (wst true l r)) 0):ℕ)=u+AA∧_
   cases h0:Nat.beq (Nat.land (sp false l w.s) (wst true l r)) 0
   . refine ⟨Nat.land (sp false l w.s) (wst true l r),true,rfl,λ i hi=>?_⟩
     have hi2:=hi
     simp only [nl,Nat.testBit_and,spB,Bool.and_eq_true] at hi2
     obtain ⟨q1,q2⟩:=uq_of hr hw (d:=true) (by
      simp only [nl,Nat.testBit_and,spB,Bool.and_eq_true]
      exact ⟨⟨hi2.1.1,sepb_weak _ hi2.1.2⟩,hi2.2⟩)
     refine ⟨q1,q2,?_⟩
     have hs:=hi2.1.2;revert hs;simp only [sepb,cond_false];cases w.s.testBit i<;>simp
   . refine ⟨Nat.land (sp true l w.s) (wst true l r),false,rfl,λ i hi=>?_⟩
     obtain ⟨q1,q2⟩:=uq_of hr hw (d:=true) hi
     refine ⟨q1,q2,?_⟩
     have hz:Nat.land (sp false l w.s) (wst true l r)=0:=Nat.eq_of_beq_eq_true h0
     by_contra hwt
     have hwt':w.s.testBit i=true:= by cases h:w.s.testBit i<;>simp_all
     have hi2:=hi
     simp only [nl,Nat.testBit_and,spB,Bool.and_eq_true] at hi2
     have hsp:(Nat.land (sp false l w.s) (wst true l r)).testBit i=true:= by
      simp only [nl,Nat.testBit_and,spB,Bool.and_eq_true]
      refine ⟨⟨hi2.1.1,?_⟩,hi2.2⟩
      have hs:=hi2.1.2;revert hs;simp only [sepb,cond_true,cond_false,hwt'];cases w.s.testBit (NN+i)<;>simp
     rw [hz] at hsp;simp at hsp
def segsX:List (ℕ×ℕ):=[(63,76),(76,79),(79,82),(82,95),(95,108),(108,111),(111,124),(124,126),(126,139),(139,153),(153,167),(167,169),(169,172),(172,185),(185,187),(187,200),(200,202),(202,205),(205,208),(208,222),(222,224),(224,228),(228,231),(231,233),(233,237),(237,241)]
def segsY:List (ℕ×ℕ):=[(241,252),(252,254),(254,256),(256,259),(259,271),(271,283),(283,287),(287,291),(291,295),(295,299),(299,302),(302,316),(316,320),(320,324),(324,327),(327,329),(329,343),(343,345),(345,359),(359,373),(373,375),(375,389),(389,403),(403,417)]
def segOk (s:ℕ×ℕ):Bool:=decide (s.1 < s.2)&&decide (AA % 2^s.2+2^(s.1+1)=2^s.2+AA % 2^s.1) &&
 !AA.testBit s.1&&!AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sXo:segsX.all segOk=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sYo:segsY.all segOk=true:= by decide +kernel
def bitsOf (L:List (ℕ×ℕ)):ℕ:=L.foldr (λ s x=>2^s.2|||x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq:HX=bitsOf segsX:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq:HY=bitsOf segsY:= by decide +kernel
lemma bitsOf_bit {L:List (ℕ×ℕ)} {h:ℕ} (hh:(bitsOf L).testBit h=true):∃s∈L,s.2=h:= by
 induction L with
 | nil=>simp [bitsOf] at hh
 | cons s L ih =>
  change (2^s.2|||bitsOf L).testBit h=true at hh
  rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at hh
  rcases hh with hh|hh
  . exact ⟨s,by simp,by simpa using hh⟩
  . obtain ⟨s',hs',e⟩:=ih hh;exact ⟨s',by simp [hs'],e⟩
lemma carry {u A p h:ℕ} (hp:p < h) (hA:A % 2^h+2^(p+1)=2^h+A % 2^p) (hAh:A.testBit h=false)
 (huh:u.testBit h=false) (hup:u.testBit p=false) (hs:(u+A).testBit h=true) :
 ∃i,p < i∧i < h∧u.testBit i=true:= by
 by_contra hno
 push Not at hno
 have e1:u % 2^h=u % 2^p:= by
  apply Nat.eq_of_testBit_eq;intro i
  simp only [Nat.testBit_mod_two_pow]
  by_cases h1:i < p
  . simp [h1,show i < h by omega]
  . by_cases h2:i < h
    . rcases Nat.lt_or_ge p i with h3|h3
      . simp [h1,hno i h3 h2]
      . obtain rfl:i=p:= by omega
        simp [hup]
    . simp [h1,h2]
 have l1:=Nat.mod_lt u (Nat.two_pow_pos p)
 have l2:=Nat.mod_lt A (Nat.two_pow_pos p)
 have hlt:u % 2^h+A % 2^h < 2^h:= by rw [e1];have:=Nat.pow_succ 2 p;omega
 have e2:(u+A).testBit h=(u / 2^h+A / 2^h).testBit 0:= by
  have:u+A=2^h*(u / 2^h+A / 2^h)+(u % 2^h+A % 2^h):= by
   have a1:=Nat.div_add_mod u (2^h);have a2:=Nat.div_add_mod A (2^h)
   rw [Nat.mul_add];omega
  rw [this,Nat.testBit_two_pow_mul_add _ hlt];simp
 have b1:(u / 2^h).testBit 0=false:= by rw [← huh,Nat.testBit_div_two_pow];simp
 have b2:(A / 2^h).testBit 0=false:= by rw [← hAh,Nat.testBit_div_two_pow];simp
 rw [e2] at hs
 simp [Nat.testBit_zero] at hs b1 b2
 omega
def Same (L:List (ℕ×ℕ)) (i j:ℕ):Prop:=∃s∈L,s.1 < i∧i < s.2∧s.1 < j∧j < s.2
def Good (l s:ℕ):Prop:=(∀i j,Same segsX i j->l.testBit i=true->l.testBit j=true->s.testBit i=s.testBit j) ∧
 (∀i j,Same segsY i j->l.testBit i=true->l.testBit j=true->s.testBit (NN+i)=s.testBit (NN+j))
lemma flS {L:List (ℕ×ℕ)} (hL:L.all segOk=true) {u:ℕ} (hu:∀i,u.testBit i=true->AA.testBit i=true)
 {s:ℕ×ℕ} (hs:s∈L) (hb:(u+AA).testBit s.2=true):∃i,s.1 < i∧i < s.2∧u.testBit i=true:= by
 have h:=List.all_eq_true.1 hL s hs
 simp only [segOk,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
 refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
 . by_contra hc;have:=hu _ (by simpa using hc);rw [h.2] at this;simp at this
 . by_contra hc;have:=hu _ (by simpa using hc);rw [h.1.2] at this;simp at this
lemma hSy (a b:ℕ):hit a b=hit b a:= by
 have h1:Nat.land (Nat.land a HX) b=Nat.land (Nat.land b HX) a:= by
  apply Nat.eq_of_testBit_eq;intro i;simp only [nl,Nat.testBit_and];cases a.testBit i<;>cases b.testBit i<;>cases HX.testBit i<;>rfl
 have h2:Nat.land a b=Nat.land b a:=Nat.and_comm a b
 simp only [hit,h1,h2]
lemma hit_spec {f e:ℕ} (h:hit f e=true) :
 (∃s∈segsX,f.testBit s.2=true∧e.testBit s.2=true)∧(∃s∈segsY,f.testBit s.2=true∧e.testBit s.2=true):= by
 have aux:∀H,Nat.beq (Nat.land (Nat.land f e) H) 0=false->∃i,f.testBit i=true∧e.testBit i=true∧H.testBit i=true:= by
  intro H hH
  have hne:(f&&&e&&&H)≠0:=λ h0=>by rw [nl,nl,h0] at hH;simp at hH
  obtain ⟨i,hi⟩:=Nat.exists_testBit_of_ne_zero hne
  simp at hi;exact ⟨i,hi.1.1,hi.1.2,hi.2⟩
 have hfx:Nat.land (Nat.land f HX) e=Nat.land (Nat.land f e) HX:= by
  apply Nat.eq_of_testBit_eq;intro i;simp only [nl,Nat.testBit_and];cases f.testBit i<;>cases e.testBit i<;>cases HX.testBit i<;>rfl
 simp only [hit,hfx,bR] at h
 cases h1:Nat.beq (Nat.land (Nat.land f e) HX) 0 with
 | true=>rw [h1] at h;simp only [cond_true,Bool.false_eq_true] at h
 | false =>
  cases h2:Nat.beq (Nat.land (Nat.land f e) HY) 0 with
  | true=>rw [h1,h2] at h;simp only [cond_true,cond_false,Bool.false_eq_true] at h
  | false =>
   obtain ⟨i,a1,a2,a3⟩:=aux _ h1
   obtain ⟨j,b1,b2,b3⟩:=aux _ h2
   rw [HX_eq] at a3;rw [HY_eq] at b3
   obtain ⟨s,hs,rfl⟩:=bitsOf_bit a3
   obtain ⟨s',hs',rfl⟩:=bitsOf_bit b3
   exact ⟨⟨s,hs,a1,a2⟩,⟨s',hs',b1,b2⟩⟩
lemma hits_false {f:ℕ} {m:List ℕ} (h:∀e∈m,hit f e=false):hits f m=false:= by
 induction m with
 | nil=>rfl
 | cons e m ih =>
  change (Bool.rec (motive:=λ _=>Bool) (hits f m) true (hit f e):Bool)=false
  rw [bR,h e (by simp),ih (λ x hx=>h x (by simp [hx]))];rfl
lemma Live.pos {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):0 < S.card:= by
 cases h with
 | stop=>simp
 | un=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
 | bi=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n:ℕ) (f:ℕ->ℕ):ℕ:=∑ j∈Finset.range n,f j*2^(5*j)
lemma pk_succ (n:ℕ) (f:ℕ->ℕ):pk (n+1) f=2^(5*n)*f n+pk n f:= by
 rw [pk,Finset.sum_range_succ,← pk];ring
lemma pk_lt {n:ℕ} {f:ℕ->ℕ} (h:∀j < n,f j < 32):pk n f < 2^(5*n):= by
 induction n with
 | zero=>simp [pk]
 | succ n ih =>
  have:=ih (λ j hj=>h j (by omega))
  have h2:=h n (by omega)
  rw [pk_succ,show 5*(n+1)=5*n+5 by ring,pow_add]
  have:2^(5*n)*f n≤2^(5*n)*31:=Nat.mul_le_mul_left _ (by omega)
  omega
lemma pk_add (n:ℕ) (f g:ℕ->ℕ):pk n f+pk n g=pk n (λ j=>f j+g j):= by
 simp [pk,← Finset.sum_add_distrib,add_mul]
lemma pCg {n:ℕ} {f g:ℕ->ℕ} (h:∀j < n,f j=g j):pk n f=pk n g :=
 Finset.sum_congr rfl λ j hj=>by rw [h j (by simpa using hj)]
lemma pSb {n:ℕ} {f g:ℕ->ℕ} (h:∀j < n,g j≤f j):pk n f-pk n g=pk n (λ j=>f j-g j):= by
 have:pk n (λ j=>f j-g j)+pk n g=pk n f:= by
  rw [pk_add];exact pCg λ j hj=>Nat.sub_add_cancel (h j hj)
 omega
lemma pk_guard {n:ℕ} {f:ℕ->ℕ} (h:∀j < n,16≤f j∧f j < 32) :
 pk n f&&&pk n (λ _=>16)=pk n (λ _=>16):= by
 induction n with
 | zero=>simp [pk]
 | succ n ih =>
  have ih:=ih (λ j hj=>h j (by omega))
  have h1:pk n f < 2^(5*n):=pk_lt λ j hj=>(h j (by omega)).2
  have h2:pk n (λ _=>16) < 2^(5*n):=pk_lt λ _ _=>by omega
  have h3:f n&&&16=16:= by
   obtain ⟨a,b⟩:=h n (by omega)
   generalize f n=x at *
   interval_cases x<;>rfl
  rw [pk_succ,pk_succ]
  apply Nat.eq_of_testBit_eq;intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ h1,Nat.testBit_two_pow_mul_add _ h2]
  split_ifs with hi
  . rw [← Nat.testBit_and,ih]
  . rw [← Nat.testBit_and,h3]
def isPk (n x:ℕ):Prop:=∀i,x.testBit i=true->i % 5=0∧i / 5 < n
lemma pk_of {n:ℕ}:∀{x:ℕ},isPk n x->x=pk n (λ j=>(x.testBit (5*j)).toNat):= by
 induction n with
 | zero =>
  intro x h
  simp only [pk,Finset.range_zero,Finset.sum_empty]
  apply Nat.eq_of_testBit_eq;intro i
  by_contra hc
  have:=h i (by simpa using hc);omega
 | succ n ih =>
  intro x h
  have hm:isPk n (x % 2^(5*n)):= by
   intro i hi
   simp only [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at hi
   exact ⟨(h i hi.2).1,by omega⟩
  have e:=ih hm
  have hd:x / 2^(5*n)=(x.testBit (5*n)).toNat:= by
   apply Nat.eq_of_testBit_eq;intro i
   rw [Nat.testBit_div_two_pow]
   cases i with
   | zero=>cases hb:x.testBit (5*n)<;>simp [hb]
   | succ i =>
    have e1:x.testBit (i+1+5*n)=false:= by
     by_contra hc
     have:=h _ (by simpa using hc);omega
    rw [e1]
    cases x.testBit (5*n)<;>simp [Nat.testBit_succ]
  rw [pk_succ,← hd]
  have e2:pk n (λ j=>(x.testBit (5*j)).toNat)=x % 2^(5*n):= by
   conv_rhs=>rw [e]
   refine pCg λ j hj=>?_
   rw [Nat.testBit_mod_two_pow];simp [show 5*j < 5*n by omega]
  rw [e2];exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y:ℕ} (hx:isPk n x):isPk n (x&&&y):=λ i hi=>hx i (by simp at hi;exact hi.1)
lemma isPk_or {n x y:ℕ} (hx:isPk n x) (hy:isPk n y):isPk n (x|||y):=λ i hi=>by
 simp at hi;exact hi.elim (hx i) (hy i)
def fl (w:W) (j:ℕ):ℕ:=(w.c.testBit (5*j)).toNat
lemma flL (w:W) (j:ℕ):fl w j≤1:= by unfold fl;cases w.c.testBit (5*j)<;>simp
def cnt (v:List W) (j:ℕ):ℕ:=(v.map (λ w=>fl w j)).sum
lemma cCs (w:W) (v:List W) (j:ℕ):cnt (w :: v) j=fl w j+cnt v j:= by simp [cnt]
lemma cPm {v v':List W} (h:v.Perm v') (j:ℕ):cnt v j=cnt v' j:=(h.map _).sum_eq
structure WOk (P:List ℕ) (w:W):Prop where
 pa:isPk P.length w.a
 pb:isPk P.length w.b
 ec:w.c=w.a|||w.b
 ca:∀j < P.length,w.a.testBit (5*j)=true->w.s&&&P.getD j 0=0
 cb:∀j < P.length,w.b.testBit (5*j)=true->w.s&&&P.getD j 0=P.getD j 0
lemma WOk.pc {P:List ℕ} {w:W} (h:WOk P w):isPk P.length w.c:= by rw [h.ec];exact isPk_or h.pa h.pb
lemma WOk.cst {P:List ℕ} {w:W} (h:WOk P w) {j:ℕ} (hj:j < P.length) (hf:w.c.testBit (5*j)=true) :
 Cst (P.getD j 0) w.s:= by
 rw [h.ec,Nat.testBit_or,Bool.or_eq_true] at hf
 exact hf.elim (λ h1=>Or.inl (h.ca j hj h1)) (λ h1=>Or.inr (h.cb j hj h1))
def Cl (P:List ℕ) (T k:ℕ) (b:ℕ->ℕ) (S:Finset ℕ):Prop:=∀j < P.length,∀q,q+b j < k →
 ¬ Sol Z0 (P.getD j 0) (T&&&P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure SpOk (l:ℕ) (w:W):Prop where
 ep:w.p=Nat.land w.s l
 eq:w.q=Nat.land (Nat.shiftRight w.s NN) l
 es0:w.sp0=sp false l w.s
 esN:w.spN=Nat.xor w.q (Nat.land w.p w.q)
lemma mWs (l s a b c r:ℕ):SpOk l (mkWC l s a b c r):= by
 refine ⟨rfl,rfl,?_,rfl⟩
 apply Nat.eq_of_testBit_eq;intro i
 simp only [mkWC,spB,nl,nx,nsr,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight]
 cases l.testBit i
 . simp
 . simp only [Bool.and_true,Bool.true_and,sepb,Bool.cond_false]
   cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma spW_eq {l:ℕ} {w:W} (h:SpOk l w) (d:Bool):spW d w=sp d l w.s:= by
 cases d
 . exact h.es0
 . apply Nat.eq_of_testBit_eq;intro i
   have he0:=congrArg (λ n=>n.testBit i) h.es0
   have heN:=congrArg (λ n=>n.testBit i) h.esN
   have hep:=congrArg (λ n=>n.testBit i) h.ep
   have heq:=congrArg (λ n=>n.testBit i) h.eq
   change (w.sp0|||w.spN).testBit i=(sp true l w.s).testBit i
   simp only [Nat.testBit_or,he0,heN,hep,heq,spB,nl,nx,nsr,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight]
   cases l.testBit i
   . simp
   . simp only [Bool.and_true,Bool.true_and,sepb,Bool.cond_false,Bool.cond_true]
     cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
lemma spN_eq {l m:ℕ} {w:W} (hlm:∀i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true) (h:SpOk l w) :
 w.spN=sp false l (w.s^^^m):= by
 rw [h.esN,h.ep,h.eq]
 apply Nat.eq_of_testBit_eq;intro i
 simp only [nl,nx,nsr,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,spB]
 cases hli:l.testBit i
 . simp
 . obtain ⟨hm1,hm2⟩:=hlm i hli
   simp only [hli,Bool.true_and,Bool.and_true,sepb,Bool.cond_false,Nat.testBit_xor,hm1,hm2]
   cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
lemma tWe {d:Bool} {l:ℕ} {v:List W} (hv:∀w∈v,SpOk l w) :
 ∀a b,tGW d v a b=tGo d l v a b:= by
 induction v with
 | nil=>intro a b;rfl
 | cons w v ih =>
  intro a b
  change tGW d v (Nat.lor a (spW d w)) (Nat.lor b (Nat.land a (spW d w)))=tGo d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)))
  rw [spW_eq (hv w (by simp)),ih (λ u hu=>hv u (by simp [hu]))]
lemma wWe {d:Bool} {l:ℕ} {v:List W} (hv:∀w∈v,SpOk l w):wW0 d l v=wst d l v:= by
 unfold wW0 wst twice;rw [tWe hv]
structure StOk (P:List ℕ) (T l k z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:Rep v S
 wok:∀w∈v,WOk P w
 good:∀w∈v,Good l w.s
 spok:∀w∈v,SpOk l w
 bud:∃b:ℕ->ℕ,(∀j < P.length,b j≤15)∧Cl P T k b S∧z=pk P.length (λ j=>16+b j-cnt v j)
structure Ctx (P:List ℕ) (l m g T:ℕ):Prop where
 lg:∀i,l.testBit i=true->Lg NN m T i∧AA.testBit i=true
 hP:∀j < P.length,P.getD j 0&&&m=P.getD j 0∧T&&&P.getD j 0≠0∧T&&&P.getD j 0≠P.getD j 0
 hg:g=pk P.length (λ _=>16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cLe {k k' t:ℕ} {v:List W} {S:Finset ℕ} {b:ℕ->ℕ} (hr:Rep v S) (hw:∀w∈v,WOk P w)
 (hc:Cl P T k b S) (hm:Min R m T k' t S) (hk:k'≤k):∀j < P.length,cnt v j≤b j:= by
 intro j hj
 obtain ⟨p1,p2,p3⟩:=X.hP j hj
 obtain ⟨q,hq,hs⟩:=hm.const p1 p2 p3
 have hqb:¬ q+b j < k:=λ h=>hc j hj q h hs
 have:cnt v j≤(S.filter (Cst (P.getD j 0))).card:= by
  have e:cnt v j=(v.filter (λ w=>w.c.testBit (5*j))).length:= by
   clear hr hw
   induction v with
   | nil=>rfl
   | cons w v ih =>
    rw [cCs,ih,List.filter_cons,fl]
    cases w.c.testBit (5*j)<;>simp;omega
  rw [e,← List.length_map W.s,← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
  apply Finset.card_le_card
  intro x hx
  simp only [List.mem_toFinset,List.mem_map,List.mem_filter] at hx
  obtain ⟨w,⟨h1,h2⟩,rfl⟩:=hx
  rw [Finset.mem_filter]
  exact ⟨hr.mem.2 ⟨w,h1,rfl⟩,(hw w h1).cst hj h2⟩
 omega
lemma gOk {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hr:StOk P T l k z v S) (hm:Min R m T k' t S) (hk:k'≤k) :
 Nat.beq (Nat.land z g) g=true:= by
 obtain ⟨b,hb,hc,hz⟩:=hr.bud
 have hle:=cLe X hr.rep hr.wok hc hm hk
 rw [nl,hz,X.hg,pk_guard];· simp
 intro j hj
 have:=hb j hj;have:=hle j hj;omega
lemma chS {f:ℕ->List W->Bool} {z t k k':ℕ} {r:List W} {S:Finset ℕ}
 {mk:(List W->Bool)->Bool} (hmk:∀h,mk h=h r)
 (hr:StOk P T l k z r S) (hm:Min R m T k' t S) (hk:k'≤k) (h:chd f g mk z=false):f z r=false:= by
 simp only [chd,bR,st_eq,gOk X hr hm hk,cond_true,hmk] at h
 exact h
end sound
lemma rm_eq (x y:ℕ) (v:List W):∀h,rm x y v h=h (v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s y))):= by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h
  change (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) (rm x y v (λ r=>h (w :: r)))
   (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x):Bool)=_
  rw [bR,bR,ih,ih,List.filter_cons]
  cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>simp
lemma rm1_eq (x:ℕ) (v:List W):∀h,rm1 x v h=h (v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s x))):= by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h
  change (Bool.rec (motive:=λ _=>Bool) (rm1 x v (λ r=>h (w :: r))) (rm1 x v h) (Nat.beq w.s x):Bool)=_
  rw [bR,ih,ih,List.filter_cons]
  cases Nat.beq w.s x<;>simp
lemma iSp (o:W) (v:List W) (hv:∀w∈v,w.s≠o.s):∃r:List W,r.Perm (o :: v)∧∀h,ins o v h=h r:= by
 induction v with
 | nil=>exact ⟨[o],List.Perm.refl _,λ h=>rfl⟩
 | cons w v ih =>
  obtain ⟨r,hp,hr⟩:=ih λ w' hw'=>hv w' (by simp [hw'])
  have e:∀h,ins o (w :: v) h=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (λ r=>h (w :: r)):= by
   intro h
   change (Bool.rec (motive:=λ _=>Bool) (ins o v (λ r=>h (w :: r)))
    (Bool.rec (motive:=λ _=>Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s):Bool)=_
   rw [bR,bR]
  cases hb:Nat.ble w.s o.s with
  | true =>
   refine ⟨o :: w :: v,List.Perm.refl _,λ h=>?_⟩
   have:Nat.beq o.s w.s=false:=Bool.eq_false_iff.2 λ h=>hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
   rw [e,hb,this];rfl
  | false =>
   refine ⟨w :: r,(List.Perm.cons w hp).trans (List.Perm.swap _ _ _),λ h=>?_⟩
   rw [e,hb,hr];rfl
lemma fPm {v:List W} (hv:(v.map W.s).Nodup) {a:W} (ha:a∈v) :
 (a :: v.filter (λ w=>!Nat.beq w.s a.s)).Perm v:= by
 induction v with
 | nil=>simp at ha
 | cons w v ih =>
  simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and] at hv
  have hne:∀x y:ℕ,x≠y->Nat.beq x y=false:=λ x y h=>Bool.eq_false_iff.2 λ h'=>h (Nat.eq_of_beq_eq_true h')
  simp only [List.mem_cons] at ha
  rcases ha with rfl|ha
  . have:v.filter (λ w=>!Nat.beq w.s a.s)=v:= by
     rw [List.filter_eq_self]
     intro w' hw'
     rw [hne _ _ (hv.1 w' hw')];rfl
    rw [List.filter_cons,this];simp
  . rw [List.filter_cons,hne w.s a.s (λ e=>hv.1 a ha e.symm)]
    simp only [Bool.not_false,if_true]
    exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v:List W} {x y:ℕ}:v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s y)) =
 (v.filter (λ w=>!Nat.beq w.s x)).filter (λ w=>!Nat.beq w.s y):= by
 rw [List.filter_filter];congr 1;funext w;cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>rfl
lemma filter1 {v:List W} {x:ℕ}:v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s x))=v.filter (λ w=>!Nat.beq w.s x):= by
 congr 1;funext w;cases Nat.beq w.s x<;>rfl
inductive Shp (o a c:W) (v:List W):Bool->Bool->List W->Prop
 | ff {r}:(a :: c :: r).Perm (o :: v)->Shp o a c v false false r
 | tf {r}:(c :: r).Perm (o :: v)->Shp o a c v true false r
 | ft {r}:(a :: r).Perm (o :: v)->Shp o a c v false true r
 | tt {r}:r.Perm (o :: v)->Shp o a c v true true r
lemma Shp.cnt {o a c:W} {v r:List W} {ka kc:Bool} (h:Shp o a c v ka kc r) (j:ℕ) :
 cnt r j+(bif ka then 0 else fl a j)+(bif kc then 0 else fl c j)=fl o j+cnt v j:= by
 cases h with
 | ff h=>have:=cPm h j;simp only [cCs] at this;simp;omega
 | tf h=>have:=cPm h j;simp only [cCs] at this;simp;omega
 | ft h=>have:=cPm h j;simp only [cCs] at this;simp;omega
 | tt h=>have:=cPm h j;simp only [cCs] at this;simp;omega
lemma Shp.mem {o a c:W} {v r:List W} {ka kc:Bool} (h:Shp o a c v ka kc r) {w:W} (hw:w∈r):w=o∨w∈v:= by
 have:w∈o :: v:= by
  cases h with
  | ff h=>exact h.subset (by simp [hw])
  | tf h=>exact h.subset (by simp [hw])
  | ft h=>exact h.subset (by simp [hw])
  | tt h=>exact h.subset (by simp [hw])
 simpa using this
lemma Shp.len {o a c:W} {v r:List W} {ka kc:Bool} (h:Shp o a c v ka kc r) :
 r.length+(bif ka then 0 else 1)+(bif kc then 0 else 1)=v.length+1:= by
 cases h with
 | ff h=>have:=h.length_eq;simp at this ⊢;omega
 | tf h=>have:=h.length_eq;simp at this ⊢;omega
 | ft h=>have:=h.length_eq;simp at this ⊢;omega
 | tt h=>have:=h.length_eq;simp at this ⊢;omega
lemma Shp.rep {o a c:W} {v r:List W} {ka kc:Bool} (h:Shp o a c v ka kc r) {S S':Finset ℕ} (hr:Rep v S)
 (ha:a∈v) (hc:c∈v) (hac:a.s≠c.s) (ho:o.s∉S)
 (hS:∀x,x∈S'↔x=o.s∨(x∈S∧(x=a.s->ka=true)∧(x=c.s->kc=true))):Rep r S':= by
 have hov:((o :: v).map W.s).Nodup:= by
  simp only [List.map_cons,List.nodup_cons]
  refine ⟨λ hm=>ho ?_,hr.1⟩
  rw [← hr.2];simpa using hm
 have hvS:∀x,x∈v.map W.s↔x∈S:=λ x=>by rw [← hr.2];simp
 have hm:∀x,x∈(o :: v).map W.s↔x=o.s∨x∈S:=λ x=>by simp only [List.map_cons,List.mem_cons,hvS]
 have haS:=(hvS a.s).1 (List.mem_map_of_mem ha)
 have hcS:=(hvS c.s).1 (List.mem_map_of_mem hc)
 have hao:a.s≠o.s:=λ e=>ho (e▸haS)
 have hco:c.s≠o.s:=λ e=>ho (e▸hcS)
 cases h with
 | ff h =>
  have hn:=(h.map W.s).nodup_iff.2 hov
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at hn
  refine ⟨hn.2.2,Finset.ext λ x=>?_⟩
  have hx:=(h.map W.s).mem_iff (a:=x)
  rw [hm] at hx;simp only [List.map_cons,List.mem_cons] at hx
  rw [List.mem_toFinset,hS]
  constructor
  . intro h1
    have n1:x≠a.s:=λ e=>hn.1.2 (e▸h1)
    have n2:x≠c.s:=λ e=>hn.2.1 (e▸h1)
    rcases hx.1 (Or.inr (Or.inr h1)) with e|e
    . exact Or.inl e
    . exact Or.inr ⟨e,λ e=>absurd e n1,λ e=>absurd e n2⟩
  . rintro (e|⟨e,f1,f2⟩)
    . rcases hx.2 (Or.inl e) with e'|e'|e'
      . exact absurd (e'.symm.trans e) hao
      . exact absurd (e'.symm.trans e) hco
      . exact e'
    . rcases hx.2 (Or.inr e) with e'|e'|e'
      . exact absurd (f1 e') (by simp)
      . exact absurd (f2 e') (by simp)
      . exact e'
 | tf h =>
  have hn:=(h.map W.s).nodup_iff.2 hov
  simp only [List.map_cons,List.nodup_cons] at hn
  refine ⟨hn.2,Finset.ext λ x=>?_⟩
  have hx:=(h.map W.s).mem_iff (a:=x)
  rw [hm] at hx;simp only [List.map_cons,List.mem_cons] at hx
  rw [List.mem_toFinset,hS]
  constructor
  . intro h1
    have n2:x≠c.s:=λ e=>hn.1 (e▸h1)
    rcases hx.1 (Or.inr h1) with e|e
    . exact Or.inl e
    . exact Or.inr ⟨e,λ _=>rfl,λ e=>absurd e n2⟩
  . rintro (e|⟨e,f1,f2⟩)
    . exact (hx.2 (Or.inl e)).resolve_left λ e'=>hco (e'.symm.trans e)
    . exact (hx.2 (Or.inr e)).resolve_left λ e'=>by simpa using f2 e'
 | ft h =>
  have hn:=(h.map W.s).nodup_iff.2 hov
  simp only [List.map_cons,List.nodup_cons] at hn
  refine ⟨hn.2,Finset.ext λ x=>?_⟩
  have hx:=(h.map W.s).mem_iff (a:=x)
  rw [hm] at hx;simp only [List.map_cons,List.mem_cons] at hx
  rw [List.mem_toFinset,hS]
  constructor
  . intro h1
    have n2:x≠a.s:=λ e=>hn.1 (e▸h1)
    rcases hx.1 (Or.inr h1) with e|e
    . exact Or.inl e
    . exact Or.inr ⟨e,λ e=>absurd e n2,λ _=>rfl⟩
  . rintro (e|⟨e,f1,f2⟩)
    . exact (hx.2 (Or.inl e)).resolve_left λ e'=>hao (e'.symm.trans e)
    . exact (hx.2 (Or.inr e)).resolve_left λ e'=>by simpa using f1 e'
 | tt h =>
  have hn:=(h.map W.s).nodup_iff.2 hov
  refine ⟨hn,Finset.ext λ x=>?_⟩
  have hx:=(h.map W.s).mem_iff (a:=x)
  rw [hm] at hx
  rw [List.mem_toFinset,hS,hx];simp
lemma shA {o a c:W} {v r:List W} (ho:∀w∈v,w.s≠o.s) (hp:r.Perm (o :: v)) (hv:(v.map W.s).Nodup)
 (ha:a∈v) (hc:c∈v) (hac:a.s≠c.s) :
 Shp o a c v false false (r.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s c.s))) ∧
 Shp o a c v true false (r.filter (λ w=>!(Nat.beq w.s c.s||Nat.beq w.s c.s))) ∧
 Shp o a c v false true (r.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s)))∧Shp o a c v true true r:= by
 have hnd:(r.map W.s).Nodup:= by
  refine (hp.map W.s).nodup_iff.2 ?_
  simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
  exact ⟨λ w hw=>ho w hw,hv⟩
 have har:a∈r:=hp.symm.subset (by simp [ha])
 have hcr:c∈r:=hp.symm.subset (by simp [hc])
 refine ⟨.ff ?_,.tf ?_,.ft ?_,.tt hp⟩
 . rw [filter2]
   have h1:=fPm hnd har
   have h2:c∈r.filter (λ w=>!Nat.beq w.s a.s):= by
    rw [List.mem_filter];refine ⟨hcr,?_⟩
    rw [Bool.eq_false_iff.2 λ h=>hac (Nat.eq_of_beq_eq_true h).symm];rfl
   exact ((fPm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
 . rw [filter1];exact (fPm hnd hcr).trans hp
 . rw [filter1];exact (fPm hnd har).trans hp
lemma cnt_two {v:List W} {a c:W} (ha:a∈v) (hc:c∈v) (hv:(v.map W.s).Nodup) (hac:a.s≠c.s) (j:ℕ) :
 fl a j+fl c j≤cnt v j:= by
 have h1:=cPm (fPm hv ha) j
 have h2:c∈v.filter (λ w=>!Nat.beq w.s a.s):= by
  rw [List.mem_filter];refine ⟨hc,?_⟩
  rw [Bool.eq_false_iff.2 λ h=>hac (Nat.eq_of_beq_eq_true h).symm];rfl
 have h3:=cPm (fPm (hv.sublist (List.filter_sublist.map _)) h2) j
 simp only [cCs] at h1 h3;omega
lemma cnt_one {v:List W} {a:W} (ha:a∈v) (hv:(v.map W.s).Nodup) (j:ℕ):fl a j≤cnt v j:= by
 have h1:=cPm (fPm hv ha) j
 simp only [cCs] at h1;omega
def oWR (nr:ℕ) (d:Bool) (a c:W):W :=
 bif d then
  (λ p q=>(λ pq=>⟨a.s|||c.s,a.a&&&c.a,a.b|||c.b,(a.a&&&c.a)|||(a.b|||c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq⟩) (Nat.land p q)) (Nat.lor a.p c.p) (Nat.lor a.q c.q)
 else
  (λ p q=>(λ pq=>⟨a.s&&&c.s,a.a|||c.a,a.b&&&c.b,(a.a|||c.a)|||(a.b&&&c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq⟩) (Nat.land p q)) (Nat.land a.p c.p) (Nat.land a.q c.q)
def opW (d:Bool) (a c:W):W:=oWR 0 d a c
lemma oWRs (nr:ℕ) (d:Bool) (a c:W):(oWR nr d a c).s=op d a.s c.s:= by cases d<;>rfl
lemma oWRr (nr:ℕ) (d:Bool) (a c:W):(oWR nr d a c).r=nr:= by cases d<;>rfl
lemma oWRc (nr:ℕ) (d:Bool) (a c:W):(oWR nr d a c).c=(opW d a c).c:= by cases d<;>rfl
lemma oWs {l:ℕ} {a c:W} (d:Bool) (ha:SpOk l a) (hc:SpOk l c):SpOk l (opW d a c):= by
 have ep:(opW d a c).p=Nat.land (opW d a c).s l:= by
  cases d<;>(apply Nat.eq_of_testBit_eq;intro i;simp only [opW,oWR,Bool.cond_false,Bool.cond_true,nl,no,Nat.testBit_and,Nat.testBit_or,ha.ep,hc.ep];cases a.s.testBit i<;>cases c.s.testBit i<;>cases l.testBit i<;>rfl)
 have eq:(opW d a c).q=Nat.land (Nat.shiftRight (opW d a c).s NN) l:= by
  cases d<;>(apply Nat.eq_of_testBit_eq;intro i;simp only [opW,oWR,Bool.cond_false,Bool.cond_true,nl,no,nsr,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,ha.eq,hc.eq];cases a.s.testBit (NN+i)<;>cases c.s.testBit (NN+i)<;>cases l.testBit i<;>rfl)
 refine ⟨ep,eq,?_,by cases d<;>rfl⟩
 have hsp:(opW d a c).sp0=Nat.xor (opW d a c).p (Nat.land (opW d a c).p (opW d a c).q):= by cases d<;>rfl
 rw [hsp,ep,eq];apply Nat.eq_of_testBit_eq;intro i
 simp only [nl,nx,nsr,spB,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight]
 cases l.testBit i
 . simp
 . simp only [Bool.and_true,Bool.true_and,sepb,Bool.cond_false]
   cases (opW d a c).s.testBit i<;>cases (opW d a c).s.testBit (NN+i)<;>rfl
lemma oWRk {l:ℕ} {a c:W} (nr:ℕ) (d:Bool) (ha:SpOk l a) (hc:SpOk l c):SpOk l (oWR nr d a c):= by
 have h:=oWs d ha hc;cases d<;>exact ⟨h.ep,h.eq,h.es0,h.esN⟩
lemma oWs2 (d:Bool) (a c:W):(opW d a c).s=op d a.s c.s:=oWRs 0 d a c
lemma oWRo {P:List ℕ} {a c:W} (nr:ℕ) (d:Bool) (ha:WOk P a) (hc:WOk P c):WOk P (oWR nr d a c):= by
 cases d
 . refine ⟨isPk_or ha.pa hc.pa,isPk_and ha.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   . have h:(a.a|||c.a).testBit (5*j)=true:=h
     rw [Nat.testBit_or,Bool.or_eq_true] at h
     rw [oWRs nr,and_op]
     rcases h with h|h
     . rw [ha.ca j hj h];simp [op]
     . rw [hc.ca j hj h];simp [op]
   . have h:(a.b&&&c.b).testBit (5*j)=true:=h
     rw [Nat.testBit_and,Bool.and_eq_true] at h
     rw [oWRs nr,and_op,ha.cb j hj h.1,hc.cb j hj h.2,oSf]
 . refine ⟨isPk_and ha.pa,isPk_or ha.pb hc.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   . have h:(a.a&&&c.a).testBit (5*j)=true:=h
     rw [Nat.testBit_and,Bool.and_eq_true] at h
     rw [oWRs nr,and_op,ha.ca j hj h.1,hc.ca j hj h.2,oSf]
   . have h:(a.b|||c.b).testBit (5*j)=true:=h
     rw [Nat.testBit_or,Bool.or_eq_true] at h
     rw [oWRs nr,and_op]
     rcases h with h|h
     . rw [ha.cb j hj h];apply Nat.eq_of_testBit_eq;intro i;simp [op]
     . rw [hc.cb j hj h];apply Nat.eq_of_testBit_eq;intro i;simp [op]
lemma opW_ok {P:List ℕ} {a c:W} (d:Bool) (ha:WOk P a) (hc:WOk P c):WOk P (opW d a c):=oWRo 0 d ha hc
lemma op_good {l x y:ℕ} (d:Bool) (hx:Good l x) (hy:Good l y):Good l (op d x y):= by
 refine ⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
 . rw [opB,opB,hx.1 i j h h1 h2,hy.1 i j h h1 h2]
 . rw [opB,opB,hx.2 i j h h1 h2,hy.2 i j h h1 h2]
lemma fl_and {P:List ℕ} {a c:W} (ha:WOk P a):a.c&&&c.c=pk P.length (λ j=>fl a j*fl c j):= by
 rw [pk_of (isPk_and (y:=c.c) ha.pc)]
 refine pCg λ j _=>?_
 rw [Nat.testBit_and];unfold fl;cases a.c.testBit (5*j)<;>cases c.c.testBit (5*j)<;>rfl
lemma fl_pk {P:List ℕ} {a:W} (ha:WOk P a):a.c=pk P.length (fl a):=pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {d':Bool} {a c:W} {ka kc:Bool}
 (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hb:Bi R d' a.s c.s S S')
 (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v) (hka:ka=decide (a.s∈S')) (hkc:kc=decide (c.s∈S'))
 (hsh:Shp (opW d' a c) a c v ka kc r) :
 StOk P T l k (z+(a.c&&&c.c)-(opW d' a c).c-(bif ka then a.c else 0)-(bif kc then c.c else 0)) r S' ∧
 (∀da dc:Bool,(da=false->ka=true)->(dc=false->kc=true) →
  Nat.beq (Nat.land (z+(a.c&&&c.c)-(opW d' a c).c-(bif da then 0 else a.c)-(bif dc then 0 else c.c)) g) g=true):= by
 obtain ⟨b,hb15,hcl,hz⟩:=hs.bud
 have hle:=cLe X hs.rep hs.wok hcl hm (by omega)
 have hab:a.s≠c.s:=hb.1
 have hfr:=hb.fresh hl hm.2
 have hfS:(opW d' a c).s∉S:= by rw [oWs2];exact λ h=>hfr (sC _ _ (by simpa using h))
 have wa:=hs.wok a ha;have wc:=hs.wok c hc
 have wo:=opW_ok d' wa wc
 have hrep:Rep r S':= by
  refine hsh.rep hs.rep ha hc hab hfS λ x=>?_
  obtain ⟨_,U,e1,e2,_⟩:=hb
  rw [oWs2] at hfS ⊢
  rw [e2,Finset.mem_insert]
  constructor
  . rintro (h|h)
    . exact Or.inl h
    . refine Or.inr ⟨by rw [e1];simp [h],?_,?_⟩
      . rintro rfl;rw [hka,e2];simp [h]
      . rintro rfl;rw [hkc,e2];simp [h]
  . rintro (h|⟨h,f1,f2⟩)
    . exact Or.inl h
    . rw [e1] at h;simp only [Finset.mem_insert] at h
      rcases h with h|h|h
      . have:=f1 h;rw [hka,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      . have:=f2 h;rw [hkc,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      . exact Or.inr h
 have hwok:∀w∈r,WOk P w:=λ w hw=>(hsh.mem hw).elim (λ e=>e▸wo) (hs.wok w)
 have hgood:∀w∈r,Good l w.s:=λ w hw=>by
  rcases hsh.mem hw with rfl|h
  . rw [oWs2];exact op_good _ (hs.good a ha) (hs.good c hc)
  . exact hs.good w h
 let b':ℕ->ℕ:=λ j=>b j-max (fl a j) (fl c j)
 have hcl':Cl P T k b' S':= by
  intro j hj q hq hsol
  have hl1:=hle j hj
  have h2:=cnt_two ha hc hs.rep.1 hab j
  simp only [b'] at hq
  by_cases hkill:a.c.testBit (5*j)=true∨c.c.testBit (5*j)=true
  . refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
    have:1≤max (fl a j) (fl c j):= by
     rcases hkill with h|h<;>simp [fl,h]
    have:=flL a j;have:=flL c j;omega
  . push Not at hkill
    refine hcl j hj (q+1) ?_ (hb.im hsol)
    have e1:fl a j=0:= by simp [fl,hkill.1]
    have e2:fl c j=0:= by simp [fl,hkill.2]
    rw [e1,e2] at hq;simp at hq;omega
 have hmin:=hb.min hl hm.2
 have hle':=cLe X hrep hwok hcl' hmin hk
 have num:∀j < P.length,1≤16+b j-cnt v j+fl a j*fl c j∧fl (opW d' a c) j≤1 ∧
  16≤16+b j-cnt v j+fl a j*fl c j-fl (opW d' a c) j∧16+b j-cnt v j+fl a j*fl c j-fl (opW d' a c) j < 32 ∧
  16+b j-cnt v j+fl a j*fl c j-fl (opW d' a c) j-(bif ka then fl a j else 0)-(bif kc then fl c j else 0)=16+b' j-cnt r j:= by
  intro j hj
  have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_two ha hc hs.rep.1 hab j;have q4:=hb15 j hj
  have q5:=hsh.cnt j;have q6:=flL a j;have q7:=flL c j;have q8:=flL (opW d' a c) j
  simp only [b'] at q2 ⊢
  generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (opW d' a c) j=fo at *
  interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5 ⊢<;>omega
 have e1:z+(a.c&&&c.c)-(opW d' a c).c=pk P.length (λ j=>16+b j-cnt v j+fl a j*fl c j-fl (opW d' a c) j):= by
  rw [hz,fl_and wa,fl_pk wo,pk_add,pSb]
  intro j hj;have:=num j hj;omega
 have hspok:∀w∈r,SpOk l w:=λ w hw=>by
  rcases hsh.mem hw with rfl|hw;exact oWs d' (hs.spok a ha) (hs.spok c hc);exact hs.spok w hw
 refine ⟨⟨hrep,hwok,hgood,hspok,b',λ j hj=>?_,hcl',?_⟩,?_⟩
 . have:=hb15 j hj;simp only [b'];omega
 . rw [e1]
   have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):= by
    cases ka
    . simp [pk]
    . exact fl_pk wa
   have ec:(bif kc then c.c else 0)=pk P.length (λ j=>bif kc then fl c j else 0):= by
    cases kc
    . simp [pk]
    . exact fl_pk wc
   have le1:∀j,(bif ka then fl a j else 0)≤1:=λ j=>by cases ka<;>simp [flL]
   have le2:∀j,(bif kc then fl c j else 0)≤1:=λ j=>by cases kc<;>simp [flL]
   rw [ea,ec,pSb,pSb]
   . exact pCg λ j hj=>(num j hj).2.2.2.2
   . intro j hj;have:=num j hj;have:=le1 j;have:=le2 j;omega
   . intro j hj;have:=num j hj;have:=le1 j;omega
 . intro da dc hda hdc
   have e2:(bif da then 0 else a.c)=pk P.length (λ j=>bif da then 0 else fl a j):= by cases da with|false=>exact fl_pk wa|true=>simp [pk]
   have e3:(bif dc then 0 else c.c)=pk P.length (λ j=>bif dc then 0 else fl c j):= by cases dc with|false=>exact fl_pk wc|true=>simp [pk]
   rw [e1,e2,e3,pSb,pSb,nl,X.hg,pk_guard];· simp
   . intro j hj;have q2:=hle' j hj;have q4:=hb15 j hj;have q6:=flL a j;have q7:=flL c j
     have hn:=num j hj;simp only [b'] at q2 hn
     cases da<;>cases dc<;>cases ka<;>cases kc<;>simp at hda hdc hn ⊢<;>omega
   . intro j hj;have:=num j hj;have:=flL a j;have:=flL c j;cases da<;>cases dc<;>simp<;>omega
   . intro j hj;have:=num j hj;have:=flL a j;cases da<;>simp<;>omega
lemma drop_ok {k' t:ℕ} {v:List W} {S S':Finset ℕ} {d':Bool} {a c:W} {i:ℕ} (hr:Rep v S)
 (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S')
 (ha:a∈v) (hk:a.s∉S')
 (hu:(Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i=true) :
 bif d' then c.s.testBit (NN+i)=false else c.s.testBit i=true:= by
 obtain ⟨hli,u1,u2⟩:=uq_of hr ha hu
 obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i hli
 obtain ⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2
 have hac:c.s≠a.s:=hb.1.symm
 have hsub:=hb.sub.2.2 hw
 rw [Finset.mem_insert] at hsub
 have hg:sepb NN (pos' t) (op d' a.s c.s) i=true:= by
  rcases hsub with rfl|h
  . exact hs
  . have:=u2 w h (λ e=>hk (e▸hw))
    rw [this] at hs;simp at hs
 have hcn:=u2 c.s hb.sub.2.1 hac
 revert hg hcn u1
 unfold sepb;simp only [opB]
 cases pos' t<;>cases d'<;>cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>cases c.s.testBit i <;>
  cases c.s.testBit (NN+i)<;>simp
end sound
lemma tGs (d:Bool) (l:ℕ) (v:List W) (i:ℕ) (hl:l.testBit i=false) :
 ∀a b,a.testBit i=false->b.testBit i=false->(tGo d l v a b).testBit i=false:= by
 induction v with
 | nil=>intro a b _ hb;exact hb
 | cons w v ih =>
  intro a b ha hb
  change (tGo d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)))).testBit i=false
  have hsp:(sp d l w.s).testBit i=false:= by rw [spB,hl];rfl
  exact ih _ _ (by simp [no,ha,hsp]) (by simp [no,nl,hb,ha])
def mkx (d:Bool) (l o:ℕ) (w:W):X:=⟨w,w.s,w.p,w.q,Nat.land (sp d l w.s) o⟩
lemma mXo {d:Bool} {l o:ℕ} {v:List W} (hv:∀w∈v,SpOk l w) :
 mkX d l o v=v.map (mkx d l o):= by
 induction v with
 | nil=>rfl
 | cons w t ih =>
  change ⟨w,w.s,w.p,w.q,Nat.land (spW d w) o⟩ :: mkX d l o t=mkx d l o w :: t.map (mkx d l o)
  rw [ih (λ u hu=>hv u (by simp [hu])),spW_eq (hv w (by simp))];rfl
lemma mkX_eq {d:Bool} {l:ℕ} {v:List W} (hv:∀w∈v,SpOk l w) :
 mkX d l (wW0 d l v) v=v.map (mkx d l (wst d l v)):= by
 rw [wWe hv];exact mXo hv
lemma f2N {l o:ℕ} {w:W} (hw:SpOk l w) (h0:Nat.beq (Nat.land w.sp0 o) 0=true) :
 Nat.add (Nat.land w.spN o) AA=flag2 true l o w:= by
 have he0:Nat.land (sp false l w.s) o=0:= by rw [← hw.es0];exact Nat.eq_of_beq_eq_true h0
 unfold flag2;dsimp only;rw [he0,Nat.beq_refl];dsimp only;unfold flag
 congr 1;rw [← spW_eq hw true]
 apply Nat.eq_of_testBit_eq;intro i
 have b0:=congrArg (λ n=>n.testBit i) he0;rw [← hw.es0] at b0
 simp only [spW,nl,no,Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit] at b0 ⊢
 cases hb0:w.sp0.testBit i<;>cases hb1:w.spN.testBit i<;>cases ho:o.testBit i<;>simp_all
lemma fWe {d:Bool} {l o:ℕ} {v:List W} (hv:∀w∈v,SpOk l w) :
 fLW d o v=(v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0))).map (λ w=>flag2 d l o w):= by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  have hw:=hv w (by simp)
  have ih':=ih (λ u hu=>hv u (by simp [hu]))
  change Bool.rec (motive:=λ _=>List Nat) (Nat.add (Nat.land w.sp0 o) AA :: fLW d o v)
   (Bool.rec (motive:=λ _=>List Nat) (fLW d o v)
    (Bool.rec (motive:=λ _=>List Nat) (Nat.add (Nat.land w.spN o) AA :: fLW d o v) (fLW d o v) (Nat.beq (Nat.land w.spN o) 0)) d)
   (Nat.beq (Nat.land w.sp0 o) 0)=_
  rw [ih']
  cases h0:Nat.beq (Nat.land w.sp0 o) 0 with
  | false =>
   simp only [List.filter_cons,h0,Bool.not_false,Bool.true_or,Bool.cond_true,List.map_cons]
   congr 1;dsimp only;unfold flag2;dsimp only;rw [← hw.es0,h0];cases d<;>rfl
  | true =>
   cases d with
   | false=>simp only [List.filter_cons,h0,Bool.not_true,Bool.false_and,Bool.or_self,Bool.cond_false];rfl
   | true =>
    cases h1:Nat.beq (Nat.land w.spN o) 0 with
    | true=>simp only [List.filter_cons,h0,h1,Bool.not_true,Bool.and_false,Bool.or_self,Bool.cond_false];rfl
    | false =>
     simp only [List.filter_cons,h0,h1,Bool.not_true,Bool.not_false,Bool.true_and,Bool.false_or,Bool.cond_true,List.map_cons]
     congr 1;exact f2N hw h0
lemma rWf {d:Bool} {l o:ℕ} {v:List W} {m:List ℕ} (hv:∀w∈v,SpOk l w)
 (hr:v.Pairwise (λ a b=>hit (flag d l o b) (flag d l o a)=false))
 (hm:∀f∈m,∀w∈v,hit f (flag d l o w)=false) :
 rUW d o v m=false:= by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw [List.pairwise_cons] at hr
  have hw:=hv w (by simp)
  have hv':∀u∈v,SpOk l u:=λ u hu=>hv u (by simp [hu])
  change Bool.rec (motive:=λ _=>Bool)
   (Bool.rec (motive:=λ _=>Bool) (rUW d o v (Nat.add (Nat.land (spW d w) o) AA :: m)) true (hits (Nat.add (Nat.land (spW d w) o) AA) m))
   (rUW d o v m) (Nat.beq (Nat.land (spW d w) o) 0)=false
  cases hu:Nat.beq (Nat.land (spW d w) o) 0 with
  | true=>exact ih hv' hr.2 (λ f hf u hu'=>hm f hf u (by simp [hu']))
  | false =>
   have ef:Nat.add (Nat.land (spW d w) o) AA=flag d l o w:= by rw [spW_eq hw];rfl
   rw [ef,hits_false (λ f hf=>by rw [hSy];exact hm f hf w (by simp))]
   exact ih hv' hr.2 (λ f hf u hu'=>by
    simp only [List.mem_cons] at hf
    rcases hf with rfl|hf
    . rw [hSy];exact hr.1 u hu'
    . exact hm f hf u (by simp [hu']))
lemma htK {f:ℕ} {m:List ℕ} (h:hits f m=true):∃e∈m,hit f e=true:= by
 induction m with
 | nil=>simp [hits] at h
 | cons e m ih =>
  change (Bool.rec (motive:=λ _=>Bool) (hits f m) true (hit f e):Bool)=true at h
  cases h1:hit f e with
  | true=>exact ⟨e,by simp,h1⟩
  | false=>rw [h1] at h;obtain ⟨x,hx,hh⟩:=ih h;exact ⟨x,by simp [hx],hh⟩
lemma iNf {xs:List ℕ} (h:iN0 xs=false):xs≠[]:= by cases xs<;>simp [iN0] at h ⊢
lemma i1f {xs:List ℕ} (h:iL1 xs=false):2≤xs.length:= by
 rcases xs with _|⟨_,_|_⟩<;>simp [iL1,iN0] at h ⊢
lemma app_eq (x y:List ℕ):app x y=x++y:= by
 induction x with|nil=>rfl|cons a r ih=>change a :: app r y=a :: (r++y);rw [ih]
def CWo (F0:W->ℕ) (col:ℕ->ℕ) (c:Cm) (A B:List W):Prop :=
 c.a=A.map F0∧c.b=B.map F0 ∧
 (∃κ:ℕ,κ≤1∧(∀u∈A,col u.s=κ)∧(∀u∈B,col u.s=1-κ)) ∧
 (B=[]->A.length=1) ∧
 (B≠[]->(∀u∈A,∃v∈B,hit (F0 u) (F0 v)=true)∧(∀v∈B,∃u∈A,hit (F0 u) (F0 v)=true))
def CLo (F0:W->ℕ) (r:List W) (col:ℕ->ℕ) (cs:List Cm):Prop :=
 ∃ws:List (List W×List W),
  List.Forall₂ (λ c p=>CWo F0 col c p.1 p.2) cs ws ∧
  (ws.flatMap (λ p=>p.1++p.2)).Nodup ∧
  (∀w∈ws.flatMap (λ p=>p.1++p.2),w∈r)
lemma jRs {F0:W->ℕ} {r:List W} {col:ℕ->ℕ} {w:W}
 (hwc:col w.s≤1) (hwr:∀w'∈r,hit (F0 w) (F0 w')=true->col w.s≠col w'.s) :
 ∀(cs:List Cm) (S O:List ℕ) (Q:List Cm) (A0 B0:List W) (wsC wsQ:List (List W×List W)),
 List.Forall₂ (λ c p=>CWo F0 col c p.1 p.2) cs wsC →
 List.Forall₂ (λ c p=>CWo F0 col c p.1 p.2) Q wsQ →
 S=A0.map F0->O=B0.map F0 →
 (∀u∈A0,col u.s=col w.s)->(∀u∈B0,col u.s=1-col w.s) →
 w∈A0->(B0=[]->A0=[w]) →
 (B0≠[]->(∀u∈A0,∃v∈B0,hit (F0 u) (F0 v)=true)∧(∀v∈B0,∃u∈A0,hit (F0 u) (F0 v)=true)) →
 (A0++B0++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup →
 (∀u∈A0++B0,u∈w :: r) →
 (∀u∈wsC.flatMap (λ p=>p.1++p.2),u∈r) →
 (∀u∈wsQ.flatMap (λ p=>p.1++p.2),u∈r) →
 ∃cs',CLo F0 (w :: r) col cs'∧∀k,jRN k (F0 w) cs S O Q=k cs':= by
 classical
 intro cs;induction cs with
 | nil =>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW
  refine ⟨⟨S,O⟩ :: Q,⟨(A0,B0) :: wsQ,List.Forall₂.cons ⟨hS,hO,⟨col w.s,hwc,hAc,hBc⟩,λ h=>by rw [hB0eq h];rfl,hAB⟩ hqW,?_,?_⟩,λ k=>rfl⟩
  . simpa [List.flatMap_cons,List.append_assoc] using hnd
  . intro u hu;simp only [List.flatMap_cons,List.mem_append] at hu
    rcases hu with (h|h)|h
    . exact hABr u (by simp [h])
    . exact hABr u (by simp [h])
    . exact List.mem_cons_of_mem _ (hQr u h)
 | cons c cs ih =>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW with
  | cons hc0 hcsW =>
   rename_i p0 wsC
   rcases p0 with ⟨Ca,Cb⟩
   obtain ⟨hca,hcb,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩:=hc0
   have hCar:∀u∈Ca,u∈r:=λ u hu=>hCr u (by simp [List.flatMap_cons,hu])
   have hCbr:∀u∈Cb,u∈r:=λ u hu=>hCr u (by simp [List.flatMap_cons,hu])
   have hA_col:hits (F0 w) c.a=true->∃(k1:ℕ),∃u0∈Ca,hit (F0 w) (F0 u0)=true:= by
    intro h;rw [hca] at h;obtain ⟨e,he,hhit⟩:=htK h
    obtain ⟨u0,hu0,rfl⟩:=List.mem_map.1 he
    exact ⟨col u0.s,u0,hu0,hhit⟩
   have hB_col:hits (F0 w) c.b=true->∃(k2:ℕ),∃u0∈Cb,hit (F0 w) (F0 u0)=true:= by
    intro h;rw [hcb] at h;obtain ⟨e,he,hhit⟩:=htK h
    obtain ⟨u0,hu0,rfl⟩:=List.mem_map.1 he
    exact ⟨col u0.s,u0,hu0,hhit⟩
   have hstep:∀k,jRN k (F0 w) (c :: cs) S O Q =
    Bool.rec (motive:=λ _=>Nat)
     (Bool.rec (motive:=λ _=>Nat) (jRN k (F0 w) cs S O (c :: Q)) (jRN k (F0 w) cs (app c.a S) (app c.b O) Q) (hits (F0 w) c.b))
     (Bool.rec (motive:=λ _=>Nat) (jRN k (F0 w) cs (app c.b S) (app c.a O) Q) 0 (hits (F0 w) c.b)) (hits (F0 w) c.a):=λ _=>rfl
   set rest:=wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)
   have hnd0:(A0++B0++Ca++Cb++rest).Nodup:= by simpa [rest,List.flatMap_cons,List.append_assoc] using hnd
   cases h1:hits (F0 w) c.a with
   | true =>
    obtain ⟨k1,u0,hu0,hwu0⟩:=hA_col h1
    have hκne:col w.s≠κ:= by have:=hwr u0 (hCar u0 hu0) hwu0;rwa [hκa u0 hu0] at this
    cases h2:hits (F0 w) c.b with
    | true =>
     obtain ⟨k2,u1,hu1,hwu1⟩:=hB_col h2
     have:=hwr u1 (hCbr u1 hu1) hwu1;rw [hκb u1 hu1] at this;omega
    | false =>
     have hperm1:(A0++B0++Ca++Cb++rest).Perm ((Cb++A0)++(Ca++B0)++rest):= by
      have p1:(A0++B0++Ca++Cb).Perm ((Cb++A0)++(Ca++B0)):= by
       rw [List.perm_iff_count];intro x;simp [List.count_append];omega
      exact p1.append_right rest
     have hnd':((Cb++A0)++(Ca++B0)++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup:= by
      have:=hperm1.nodup_iff.1 hnd0;simpa [rest,List.append_assoc] using this
     obtain ⟨cs',hok,heq⟩:=ih (app c.b S) (app c.a O) Q (Cb++A0) (Ca++B0) wsC wsQ hcsW hqW
      (by rw [app_eq,hcb,hS,List.map_append]) (by rw [app_eq,hca,hO,List.map_append])
      (λ u hu=>by simp only [List.mem_append] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only [List.mem_append] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hBc u hu)
      (by simp [hwA])
      (λ hnil=>absurd (List.mem_append_left B0 hu0) (by rw [hnil];simp))
      (λ _=>⟨λ u hu=>by
       simp only [List.mem_append] at hu
       rcases hu with hu|hu
       . obtain ⟨v,hv,hhv⟩:=(hCab (List.ne_nil_of_mem hu)).2 u hu
         exact ⟨v,by simp [hv],by rwa [hSy]⟩
       . by_cases hB0:B0=[]
         . have huw:u=w:= by rw [hB0eq hB0] at hu;simpa using hu
           exact ⟨u0,by simp [hu0],huw▸hwu0⟩
         . obtain ⟨v,hv,hhv⟩:=(hAB hB0).1 u hu;exact ⟨v,by simp [hv],hhv⟩,
       λ v hv=>by
        simp only [List.mem_append] at hv
        rcases hv with hv|hv
        . by_cases hCb:Cb=[]
          . have hCa1:=hCb0 hCb
            rcases Ca with _|⟨x,_|_⟩
            . simp at hCa1
            . have hvx:v=x:= by simpa using hv
              have hu0x:u0=x:= by simpa using hu0
              exact ⟨w,by simp [hwA],by rw [hvx,← hu0x];exact hwu0⟩
            . simp at hCa1
          . obtain ⟨u,hu,hhu⟩:=(hCab hCb).1 v hv
            exact ⟨u,by simp [hu],by rwa [hSy]⟩
        . obtain ⟨u,hu,hhu⟩:=(hAB (List.ne_nil_of_mem hv)).2 v hv
          exact ⟨u,by simp [hu],hhu⟩⟩)
      hnd'
      (λ u hu=>by simp only [List.mem_append] at hu;rcases hu with (h|h)|(h|h);exact List.mem_cons_of_mem _ (hCbr u h);exact hABr u (by simp [h]);exact List.mem_cons_of_mem _ (hCar u h);exact hABr u (by simp [h]))
      (λ u hu=>hCr u (by simp [List.flatMap_cons,hu])) hQr
     exact ⟨cs',hok,λ k=>by rw [hstep,h1,h2];exact heq k⟩
   | false =>
    cases h2:hits (F0 w) c.b with
    | true =>
     obtain ⟨k2,u0,hu0,hwu0⟩:=hB_col h2
     have hCbne:Cb≠[]:=List.ne_nil_of_mem hu0
     have hκeq:col w.s=κ:= by have:=hwr u0 (hCbr u0 hu0) hwu0;rw [hκb u0 hu0] at this;omega
     have hperm2:(A0++B0++Ca++Cb++rest).Perm ((Ca++A0)++(Cb++B0)++rest):= by
      have p2:(A0++B0++Ca++Cb).Perm ((Ca++A0)++(Cb++B0)):= by
       rw [List.perm_iff_count];intro x;simp [List.count_append];omega
      exact p2.append_right rest
     have hnd':((Ca++A0)++(Cb++B0)++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup:= by
      have:=hperm2.nodup_iff.1 hnd0;simpa [rest,List.append_assoc] using this
     obtain ⟨cs',hok,heq⟩:=ih (app c.a S) (app c.b O) Q (Ca++A0) (Cb++B0) wsC wsQ hcsW hqW
      (by rw [app_eq,hca,hS,List.map_append]) (by rw [app_eq,hcb,hO,List.map_append])
      (λ u hu=>by simp only [List.mem_append] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only [List.mem_append] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hBc u hu)
      (by simp [hwA])
      (λ hnil=>absurd (List.mem_append_left B0 hu0) (by rw [hnil];simp))
      (λ _=>⟨λ u hu=>by
       simp only [List.mem_append] at hu
       rcases hu with hu|hu
       . obtain ⟨v,hv,hhv⟩:=(hCab hCbne).1 u hu;exact ⟨v,by simp [hv],hhv⟩
       . by_cases hB0:B0=[]
         . have huw:u=w:= by rw [hB0eq hB0] at hu;simpa using hu
           exact ⟨u0,by simp [hu0],huw▸hwu0⟩
         . obtain ⟨v,hv,hhv⟩:=(hAB hB0).1 u hu;exact ⟨v,by simp [hv],hhv⟩,
       λ v hv=>by
        simp only [List.mem_append] at hv
        rcases hv with hv|hv
        . obtain ⟨u,hu,hhu⟩:=(hCab hCbne).2 v hv;exact ⟨u,by simp [hu],hhu⟩
        . obtain ⟨u,hu,hhu⟩:=(hAB (List.ne_nil_of_mem hv)).2 v hv;exact ⟨u,by simp [hu],hhu⟩⟩)
      hnd'
      (λ u hu=>by simp only [List.mem_append] at hu;rcases hu with (h|h)|(h|h);exact List.mem_cons_of_mem _ (hCar u h);exact hABr u (by simp [h]);exact List.mem_cons_of_mem _ (hCbr u h);exact hABr u (by simp [h]))
      (λ u hu=>hCr u (by simp [List.flatMap_cons,hu])) hQr
     exact ⟨cs',hok,λ k=>by rw [hstep,h1,h2];exact heq k⟩
    | false =>
     have hperm3:(A0++B0++Ca++Cb++rest).Perm (A0++B0++wsC.flatMap (λ p=>p.1++p.2)++(Ca++Cb)++wsQ.flatMap (λ p=>p.1++p.2)):= by
      rw [List.perm_iff_count];intro x;simp [rest,List.count_append];omega
     have hnd':(A0++B0++wsC.flatMap (λ p=>p.1++p.2)++((Ca,Cb) :: wsQ).flatMap (λ p=>p.1++p.2)).Nodup:= by
      have:=hperm3.nodup_iff.1 hnd0;simpa [List.flatMap_cons,List.append_assoc] using this
     obtain ⟨cs',hok,heq⟩:=ih S O (c :: Q) A0 B0 wsC ((Ca,Cb) :: wsQ) hcsW
      (List.Forall₂.cons ⟨hca,hcb,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩ hqW)
      hS hO hAc hBc hwA hB0eq hAB hnd' hABr
      (λ u hu=>hCr u (by simp [List.flatMap_cons,hu]))
      (λ u hu=>by simp only [List.flatMap_cons,List.mem_append] at hu;rcases hu with (h|h)|h;exact hCar u h;exact hCbr u h;exact hQr u h)
     exact ⟨cs',hok,λ k=>by rw [hstep,h1,h2];exact heq k⟩
lemma bRs {F0:W->ℕ} {col:ℕ->ℕ}:∀(v r:List W) (cs:List Cm),
 (∀w∈v,col w.s≤1)->CLo F0 r col cs →
 (v++r).Nodup →
 (∀w∈v,∀w'∈r,hit (F0 w) (F0 w')=true->col w.s≠col w'.s) →
 v.Pairwise (λ a b=>hit (F0 b) (F0 a)=true->col b.s≠col a.s) →
 ∃cs',CLo F0 (v++r) col cs'∧bRN (v.map F0) cs=(bif sNG cs' false then 1 else 2):= by
 intro v;induction v with
 | nil=>intro r cs _ hok _ _ _;exact ⟨cs,hok,by simp only [List.map_nil,bRN];cases sNG cs false<;>rfl⟩
 | cons w v ih =>
  intro r cs h1 hok hnd h3 h4
  rw [List.pairwise_cons] at h4
  obtain ⟨ws,hcw,hwsnd,hwsr⟩:=hok
  have hnd_vr:w∉v∧w∉r∧(v++r).Nodup:= by
   have h1':=List.nodup_cons.1 hnd
   exact ⟨λ hv=>h1'.1 (List.mem_append_left r hv),λ hr=>h1'.1 (List.mem_append_right v hr),h1'.2⟩
  have hw_not_ws:w∉ws.flatMap (λ p:List W×List W=>p.1++p.2):=λ h=>hnd_vr.2.1 (hwsr w h)
  have hnd_j:([w]++[]++ws.flatMap (λ p:List W×List W=>p.1++p.2)++([]:List (List W×List W)).flatMap (λ p:List W×List W=>p.1++p.2)).Nodup:= by
   simpa using List.nodup_cons.2 ⟨hw_not_ws,hwsnd⟩
  obtain ⟨cs1,hok1,heq1⟩:=jRs (F0:=F0) (r:=r) (col:=col) (w:=w) (h1 w (by simp)) (h3 w (by simp))
   cs [F0 w] [] [] [w] [] ws [] hcw List.Forall₂.nil rfl rfl
   (by simp) (by simp) (by simp) (λ _=>rfl) (by simp) hnd_j (by simp) hwsr (by simp)
  have hnd2:(v++(w :: r)).Nodup:=(List.perm_middle (l₁:=v) (l₂:=r) (a:=w)).symm.nodup_iff.1 hnd
  obtain ⟨cs2,hok2,heq2⟩:=ih (w :: r) cs1 (λ x hx=>h1 x (by simp [hx])) hok1 hnd2
   (λ x hx w' hw'=>by
    simp only [List.mem_cons] at hw';rcases hw' with rfl|hw'
    . exact h4.1 x hx
    . exact h3 x (by simp [hx]) w' hw') h4.2
  obtain ⟨ws2,hcw2,hndws2,hmem2⟩:=hok2
  refine ⟨cs2,⟨ws2,hcw2,hndws2,λ u hu=>by
   have:=hmem2 u hu;simp only [List.mem_append,List.mem_cons] at this ⊢
   rcases this with h|rfl|h;exact Or.inl (Or.inr h);exact Or.inl (Or.inl rfl);exact Or.inr h⟩,?_⟩
  change jRN (bRN (v.map F0)) (F0 w) cs [F0 w] [] []=_
  rw [heq1,heq2]
lemma sCEa {F0:W->ℕ} {col:ℕ->ℕ} {c:Cm} {A B:List W}
 (hok:CWo F0 col c A B) (hB:B≠[]) (wa:W) (hnot:wa∉A++B) :
 ∃p q:W,p∈A++B∧q∈A++B∧p≠q∧p≠wa∧q≠wa∧hit (F0 p) (F0 q)=true:= by
 obtain ⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=hok
 obtain ⟨y,hy⟩:=List.exists_mem_of_ne_nil B hB
 obtain ⟨x,hx,hxy⟩:=(hAB hB).2 y hy
 have hne:x≠y:=λ e=>by have h1:=hκa x hx;have h2:=hκb y hy;rw [e] at h1;omega
 exact ⟨x,y,by simp [hx],by simp [hy],hne,λ e=>hnot (by simp [e▸hx]),λ e=>hnot (by simp [e▸hy]),hxy⟩
lemma sCE2 {F0:W->ℕ} {col:ℕ->ℕ} {c:Cm} {A B:List W}
 (hok:CWo F0 col c A B) (hnd:(A++B).Nodup) (hA2:2≤A.length) (hB2:2≤B.length) (wa:W) :
 ∃p q:W,p∈A++B∧q∈A++B∧p≠q∧p≠wa∧q≠wa∧hit (F0 p) (F0 q)=true:= by
 obtain ⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=hok
 have hBne:B≠[]:= by intro e;rw [e] at hB2;simp at hB2
 have hndA:A.Nodup:=(List.nodup_append.1 hnd).1
 have hndB:B.Nodup:=(List.nodup_append.1 hnd).2.1
 have hdisj:∀x∈A,x∉B:=λ x hx hB=>(List.nodup_append.1 hnd).2.2 x hx x hB rfl
 by_cases hwa:wa∈A
 . rcases A with _|⟨x1,_|⟨x2,At⟩⟩
   . simp at hA2
   . simp at hA2
   . have h12:x1≠x2:=λ e=>(List.nodup_cons.1 hndA).1 (by simp [e])
     obtain ⟨x,hx,hxw⟩:∃x∈x1 :: x2 :: At,x≠wa:= by
      by_cases h:x1=wa;exact ⟨x2,by simp,λ e=>h12 (h.trans e.symm)⟩;exact ⟨x1,by simp,h⟩
     obtain ⟨y,hy,hxy⟩:=(hAB hBne).1 x hx
     exact ⟨x,y,List.mem_append_left _ hx,List.mem_append_right _ hy,λ e=>hdisj x hx (e▸hy),hxw,λ e=>hdisj wa hwa (e▸hy),hxy⟩
 . rcases B with _|⟨y1,_|⟨y2,Bt⟩⟩
   . simp at hB2
   . simp at hB2
   . have h12:y1≠y2:=λ e=>(List.nodup_cons.1 hndB).1 (by simp [e])
     obtain ⟨y,hy,hyw⟩:∃y∈y1 :: y2 :: Bt,y≠wa:= by
      by_cases h:y1=wa;exact ⟨y2,by simp,λ e=>h12 (h.trans e.symm)⟩;exact ⟨y1,by simp,h⟩
     obtain ⟨x,hx,hxy⟩:=(hAB hBne).2 y hy
     exact ⟨x,y,List.mem_append_left _ hx,List.mem_append_right _ hy,λ e=>hdisj x hx (e▸hy),λ e=>hwa (e▸hx),hyw,hxy⟩
lemma sNGf {F0:W->ℕ} {r:List W} {col:ℕ->ℕ} :
 ∀(cs:List Cm) (ws:List (List W×List W)) (s:Bool) (wa:W),
 List.Forall₂ (λ c p=>CWo F0 col c p.1 p.2) cs ws →
 (ws.flatMap (λ p=>p.1++p.2)).Nodup →
 (∀w∈ws.flatMap (λ p=>p.1++p.2),w∈r) →
 (s=true->∃c0 A0 B0,CWo F0 col c0 A0 B0∧B0≠[]∧(∀u∈A0++B0,u∈r)∧(∀u∈A0++B0,u∉ws.flatMap (λ p=>p.1++p.2))) →
 sNG cs s=false →
 ∃p q:W,p∈r∧q∈r∧p≠q∧p≠wa∧q≠wa∧hit (F0 p) (F0 q)=true:= by
 intro cs;induction cs with
 | nil=>intro _ s _ _ _ _ _ h;simp [sNG] at h
 | cons c cs ih =>
  intro ws s wa hcw hnd hr hs hst
  cases hcw with
  | cons hc0 hcsW =>
   rename_i p ws
   rcases p with ⟨A,B⟩
   rw [List.flatMap_cons] at hnd
   have hnd_sp:=List.nodup_append.1 hnd
   have hABr:∀u∈A++B,u∈r:=λ u hu=>hr u (by rw [List.flatMap_cons];exact List.mem_append_left _ hu)
   have hwsr:∀u∈ws.flatMap (λ p=>p.1++p.2),u∈r:=λ u hu=>hr u (by rw [List.flatMap_cons];exact List.mem_append_right _ hu)
   have hdisjAB:∀u∈A++B,u∉ws.flatMap (λ p=>p.1++p.2) :=
    λ u hu hmem=>hnd_sp.2.2 u hu u hmem rfl
   change (Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (sNG cs true) (iL1 c.b)) (sNG cs true) (iL1 c.a))
     false s)
    (sNG cs s) (iN0 c.b):Bool)=false at hst
   cases hnil:iN0 c.b with
   | true =>
    rw [hnil] at hst
    exact ih ws s wa hcsW hnd_sp.2.1 hwsr (λ hs1=>by
     obtain ⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs hs1
     exact ⟨c0,A0,B0,h1,h2,h3,λ u hu hmem=>h4 u hu (by rw [List.flatMap_cons];exact List.mem_append_right _ hmem)⟩) hst
   | false =>
    have hBne:B≠[]:= by intro e;have:=iNf hnil;rw [hc0.2.1,e] at this;exact this rfl
    rw [hnil] at hst
    cases s with
    | true =>
     obtain ⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs rfl
     by_cases hwa0:wa∈A0++B0
     . have hwa1:wa∉A++B:=λ h=>h4 wa hwa0 (by rw [List.flatMap_cons];exact List.mem_append_left _ h)
       obtain ⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=sCEa hc0 hBne wa hwa1
       exact ⟨p,q,hABr p hp,hABr q hq,hpq,hpw,hqw,hh⟩
     . obtain ⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=sCEa h1 h2 wa hwa0
       exact ⟨p,q,h3 p hp,h3 q hq,hpq,hpw,hqw,hh⟩
    | false =>
     dsimp only at hst
     cases ha1:iL1 c.a with
     | true =>
      rw [ha1] at hst
      exact ih ws true wa hcsW hnd_sp.2.1 hwsr (λ _=>⟨c,A,B,hc0,hBne,hABr,hdisjAB⟩) hst
     | false =>
      rw [ha1] at hst;dsimp only at hst
      cases hb1:iL1 c.b with
      | true =>
       rw [hb1] at hst
       exact ih ws true wa hcsW hnd_sp.2.1 hwsr (λ _=>⟨c,A,B,hc0,hBne,hABr,hdisjAB⟩) hst
      | false =>
       have hA2:2≤A.length:= by have:=i1f ha1;rw [hc0.1,List.length_map] at this;exact this
       have hB2:2≤B.length:= by have:=i1f hb1;rw [hc0.2.1,List.length_map] at this;exact this
       obtain ⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=sCE2 hc0 hnd_sp.1 hA2 hB2 wa
       exact ⟨p,q,hABr p hp,hABr q hq,hpq,hpw,hqw,hh⟩
lemma oFe (u s':ℕ):oaF u s'=Nat.beq (Nat.xor (Nat.land u s') u) 0:= by
 unfold oaF;rw [bR]
 cases hu:Nat.beq u 0 with
 | true=>have e:=Nat.eq_of_beq_eq_true hu;subst e;simp [nl,nx]
 | false =>
  simp only [Bool.cond_false]
  cases h:Nat.beq (Nat.land u s') u with
  | true =>
   have e:u&&&s'=u:=Nat.eq_of_beq_eq_true h
   symm;change Nat.beq ((u&&&s')^^^u) 0=true;rw [e,Nat.xor_self];rfl
  | false =>
   symm;apply Bool.eq_false_iff.2;intro h0
   have e0:(u&&&s')^^^u=0:=Nat.eq_of_beq_eq_true h0
   have eq1:u&&&s'=u:= by
    apply Nat.eq_of_testBit_eq;intro i
    have:=congrArg (λ n=>n.testBit i) e0
    simp only [Nat.testBit_xor,Nat.zero_testBit] at this
    cases h1:(u&&&s').testBit i<;>cases h2:u.testBit i<;>simp_all
   rw [show Nat.land u s'=u from eq1,Nat.beq_refl] at h;simp at h
lemma oTe (u q':ℕ):oaT u q'=Nat.beq (Nat.land u q') 0:= by
 unfold oaT;rw [bR]
 cases hu:Nat.beq u 0 with
 | true=>have e:=Nat.eq_of_beq_eq_true hu;subst e;simp [nl]
 | false=>rfl
def mF (n e:ℕ):(W->W->Bool->Bool->ℕ->ℕ->ℕ->ℕ->ℕ->Bool)->W->W->Bool->Bool->ℕ->ℕ->ℕ->ℕ->ℕ->Bool :=
 bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (f:ℕ->List W->Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (hv:∀w∈v,SpOk l w) (go:(X->X->Bool)->List X->Bool) :
 node f d l m g e n z v go=go (pair (mF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))):= by
 rw [← mkX_eq hv];unfold node mF
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma mFf {n e:ℕ} {h:W->W->Bool->Bool->ℕ->ℕ->ℕ->ℕ->ℕ->Bool} {a c:W} {da dc:Bool} {s p q x y:ℕ}
 (hf:mF n e h a c da dc s p q x y=false) (h0:¬ n≤e->da=true∧dc=true) (h1:¬ n+1≤e->da=true∨dc=true) :
 h a c da dc s p q x y=false:= by
 unfold mF at hf
 cases b1:Nat.ble n e with
 | false =>
  have:=h0 (λ h=>by rw [Nat.ble_eq_true_of_le h] at b1;simp at b1)
  rw [b1,this.1,this.2] at hf;rw [this.1,this.2];exact hf
 | true =>
  cases b2:Nat.ble (Nat.succ n) e with
  | false =>
   have:=h1 (λ h=>by rw [Nat.ble_eq_true_of_le h] at b2;simp at b2)
   rw [b1,b2] at hf
   rcases this with rfl|rfl
   . exact hf
   . cases da<;>exact hf
  | true=>rw [b1,b2] at hf;exact hf
def dfc (d d':Bool) (l o:ℕ) (a c:W):ℕ:=bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
 else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma lsp {d:Bool} {l o:ℕ} {a c:W} (hc:SpOk l c) :
 Nat.land (Nat.land (sp d l a.s) o) c.p=Nat.land (Nat.land (sp d l a.s) o) c.s:= by
 rw [hc.ep];apply Nat.eq_of_testBit_eq;intro i
 simp only [nl,spB,Nat.testBit_and];cases l.testBit i<;>simp
lemma lsq {d:Bool} {l o:ℕ} {a c:W} (hc:SpOk l c) :
 Nat.land (Nat.land (sp d l a.s) o) c.q=Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):= by
 rw [hc.eq];apply Nat.eq_of_testBit_eq;intro i
 simp only [nl,nsr,spB,Nat.testBit_and];cases l.testBit i<;>simp
lemma oFp {d:Bool} {l o:ℕ} {a c:W} (hc:SpOk l c) :
 oaF (Nat.land (sp d l a.s) o) c.p=oaF (Nat.land (sp d l a.s) o) c.s:= by
 unfold oaF;rw [lsp hc]
lemma oTq {d:Bool} {l o:ℕ} {a c:W} (hc:SpOk l c) :
 oaT (Nat.land (sp d l a.s) o) c.q=oaT (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):= by
 unfold oaT;rw [lsq hc]
lemma pF0 {h:W->W->Bool->Bool->ℕ->ℕ->ℕ->ℕ->ℕ->Bool} {d:Bool} {l o:ℕ} {a c:W}
 (ha:SpOk l a) (hc:SpOk l c)
 (hp:pair h (mkx d l o a) (mkx d l o c)=false) (d':Bool) :
 h a c (Nat.beq (dfc d d' l o a c) 0) (Nat.beq (dfc d d' l o c a) 0) (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b=false:= by
 simp only [pair,mkx,bR] at hp
 rw [Bool.cond_eq_ite] at hp
 split_ifs at hp with h1
 . cases d'
   . rw [Bool.not_eq_true,oFp hc,oFp ha,oFe,oFe] at h1;exact h1
   . rw [oTq hc,oTq ha,oTe,oTe] at hp;exact hp
lemma mRf {nr:ℕ} {f:ℕ->List W->Bool} {m g e n z:ℕ} {v r0:List W} {a c:W} {da dc:Bool} {d':Bool}
 (h:mR_ nr f m g e n z v a c da dc (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b=false)
 (ho0:(opW d' a c).s≠0) (ho1:(opW d' a c).s≠m)
 (hgb:Nat.beq (Nat.land (z+(a.c&&&c.c)-(opW d' a c).c-(bif da then 0 else a.c)-(bif dc then 0 else c.c)) g) g=true)
 (hins:∀h',ins (oWR nr d' a c) v h'=h' r0) :
 kids f g e n (z+(a.c&&&c.c)-(opW d' a c).c) a.c c.c a.s c.s da dc r0=false:= by
 have hb0:Nat.beq (opW d' a c).s 0=false:=Bool.eq_false_iff.2 λ h0=>ho0 (Nat.eq_of_beq_eq_true h0)
 have hb1:Nat.beq (opW d' a c).s m=false:=Bool.eq_false_iff.2 λ h1=>ho1 (Nat.eq_of_beq_eq_true h1)
 have heq:(⟨(opW d' a c).s,(opW d' a c).a,(opW d' a c).b,(opW d' a c).c,nr,(opW d' a c).p,(opW d' a c).q,Nat.xor (opW d' a c).p (Nat.land (opW d' a c).p (opW d' a c).q),Nat.xor (opW d' a c).q (Nat.land (opW d' a c).p (opW d' a c).q)⟩:W)=oWR nr d' a c:= by
  cases d'<;>rfl
 have hoc:Nat.lor (opW d' a c).a (opW d' a c).b=(opW d' a c).c:= by cases d'<;>rfl
 have hzb:(Bool.rec (motive:=λ _=>Nat) (Bool.rec (motive:=λ _=>Nat) (Nat.sub (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) a.c) c.c) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) a.c) dc) (Bool.rec (motive:=λ _=>Nat) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) c.c) (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) dc) da) =
  z+(a.c&&&c.c)-(opW d' a c).c-(bif da then 0 else a.c)-(bif dc then 0 else c.c):= by
  cases da<;>cases dc<;>simp
 unfold mR_ at h;simp only [hoc,hzb,bR] at h
 have hgb':Nat.beq (Nat.land (z+(a.c&&&c.c)-(opW d' a c).c-(bif da then 0 else a.c)-(bif dc then 0 else c.c)) g) g=true:=hgb
 rw [hgb'] at h;simp only [Bool.cond_true,hb0,hb1,Bool.cond_false] at h
 rw [heq,hins] at h;exact h
lemma mF0 {f:ℕ->List W->Bool} {m g e n z:ℕ} {v r0:List W} {a c:W} {da dc:Bool} {d':Bool}
 (h:mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b=false)
 (ho0:(opW d' a c).s≠0) (ho1:(opW d' a c).s≠m)
 (hgb:Nat.beq (Nat.land (z+(a.c&&&c.c)-(opW d' a c).c-(bif da then 0 else a.c)-(bif dc then 0 else c.c)) g) g=true)
 (hins:∀h',ins (opW d' a c) v h'=h' r0) :
 kids f g e n (z+(a.c&&&c.c)-(opW d' a c).c) a.c c.c a.s c.s da dc r0=false :=
 mRf h ho0 ho1 hgb hins
lemma kF0 {f:ℕ->List W->Bool} {g e n z x y a c:ℕ} {oa oc:Bool} {r0:List W}
 (h:kids f g e n z x y a c oa oc r0=false) :
 (oa=true->oc=true->rm a c r0 (f z)=false) ∧
 (oc=true->n+1≤e->Nat.beq (Nat.land (z-x) g) g=true->rm1 c r0 (f (z-x))=false) ∧
 (oa=true->n+1≤e->chd f g (rm1 a r0) (z-y)=false) ∧
 (n+2≤e->Nat.beq (Nat.land (z-x) g) g=true->chd f g (λ h=>h r0) (z-x-y)=false):= by
 simp only [kids,bR] at h
 have b1:n+1≤e->Nat.ble (Nat.succ n) e=true:=λ h=>Nat.ble_eq_true_of_le h
 have b2:n+2≤e->Nat.ble (Nat.succ (Nat.succ n)) e=true:=λ h=>Nat.ble_eq_true_of_le h
 refine ⟨?_,?_,?_,?_⟩
 . intro h1 h2;subst h1 h2
   revert h;simp only [Bool.cond_true];cases rm a c r0 (f z)<;>simp
 . intro h1 h2 hg;subst h1;rw [b1 h2] at h
   have hg':Nat.beq (Nat.land (Nat.sub z x) g) g=true:=hg
   rw [hg'] at h;revert h;simp only [Bool.cond_true]
   cases rm1 c r0 (f (Nat.sub z x))<;>simp
 . intro h1 h2;subst h1;rw [b1 h2] at h
   cases hg':Nat.beq (Nat.land (Nat.sub z x) g) g<;>rw [hg'] at h<;>revert h<;>simp only [Bool.cond_true,Bool.cond_false]
   . cases chd f g (rm1 a r0) (Nat.sub z y)<;>simp
   . cases chd f g (rm1 a r0) (Nat.sub z y)<;>simp
 . intro h2 hg;rw [b1 (by omega),b2 h2] at h
   have hg':Nat.beq (Nat.land (Nat.sub z x) g) g=true:=hg
   rw [hg'] at h;revert h;simp only [Bool.cond_true]
   cases chd f g (λ h=>h r0) (Nat.sub (Nat.sub z x) y)<;>simp
lemma Live.rel {R':ℕ->ℕ} {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S) (hR:∀d a b,Al R d a b->Al R' d a b):Live R' m T k t S:= by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab hal _ ih=>exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R':ℕ->ℕ} {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hR:∀d a b,Al R d a b->Al R' d a b):Bi R' d a b S S':= by
 obtain ⟨hab,U,e1,e2,hal⟩:=h;exact ⟨hab,U,e1,e2,hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z:ℕ} {r:List W} {S:Finset ℕ} (hr:StOk P T l k z r S) (hm:Min R m T k' t S) (hk:k'≤k)
 (hn:r.length+t=k+1):rUW (pos' t) (wst (pos' t) l r) r []=false:= by
 cases hrect:rUW (pos' t) (wst (pos' t) l r) r [] with
 | false=>rfl
 | true =>
  exfalso
  have hs:=hm.size
  have hcard:=hr.rep.card
  have hpos:0 < S.card:=hm.1.pos
  have htight:S.card+t=k'+1:= by omega
  rw [rWf hr.spok] at hrect;· simp at hrect
  . have hnd:r.Pairwise (λ a b=>a.s≠b.s):=List.pairwise_map.1 hr.rep.1
    refine hnd.imp_of_mem λ {a b} ha hb' hab=>?_
    by_contra hhit
    rw [Bool.not_eq_false] at hhit
    obtain ⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hit_spec hhit
    have hu:∀w,∀i,(Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i=true->AA.testBit i=true:= by
     intro w i hi
     simp only [nl,Nat.testBit_and,spB,Bool.and_eq_true] at hi
     exact (X.lg i hi.1.1).2
    obtain ⟨i2,b1,b2,b3⟩:=flS sXo (hu b.s) hs1 x1
    obtain ⟨i1,a1,a2,a3⟩:=flS sXo (hu a.s) hs1 x2
    obtain ⟨j2,d1,d2,d3⟩:=flS sYo (hu b.s) hs2 y1
    obtain ⟨j1,c1,c2,c3⟩:=flS sYo (hu a.s) hs2 y2
    obtain ⟨l1,u1⟩:=uq_of hr.rep ha a3
    obtain ⟨l2,u2⟩:=uq_of hr.rep hb' b3
    obtain ⟨l3,u3⟩:=uq_of hr.rep ha c3
    obtain ⟨l4,u4⟩:=uq_of hr.rep hb' d3
    have g1:∀w∈S,w.testBit i1=w.testBit i2:= by
     intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
     exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
    have g2:∀w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):= by
     intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
     exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
    have ma:=hr.rep.mem.2 ⟨a,ha,rfl⟩
    have mb:=hr.rep.mem.2 ⟨b,hb',rfl⟩
    rcases Nat.eq_zero_or_pos t with rfl|htp
    . have hd':pos' 0=false:= by simp [pos']
      rw [hd'] at u1 u2 u3 u4
      exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
       ma mb hab g1 g2 u1 u2 u3 u4
    . have hd':pos' t=true:= by simp [pos',htp]
      rw [hd'] at u1 u2 u3 u4
      exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
       ma mb hab g1 g2 u1 u2 u3 u4
  . simp
lemma hit_ht {k z:ℕ} {r:List W} {S:Finset ℕ} {d:Bool} (hr:StOk P T l k z r S) {a b:W} (ha:a∈r) (hb:b∈r)
 (h:hit (flag2 d l (wst d l r) a) (flag2 d l (wst d l r) b)=true):Ht NN m T d S a.s b.s:= by
 obtain ⟨ua,pa,efa,hua⟩:=f2p hr.rep ha
 obtain ⟨ub,pb,efb,hub⟩:=f2p hr.rep hb
 rw [efa,efb] at h
 obtain ⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hit_spec h
 have hAa:∀i,ua.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (hua i hi).1).2
 have hAb:∀i,ub.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (hub i hi).1).2
 obtain ⟨i1,a1,a2,a3⟩:=flS sXo hAa hs1 x1
 obtain ⟨i2,b1,b2,b3⟩:=flS sXo hAb hs1 x2
 obtain ⟨j1,c1,c2,c3⟩:=flS sYo hAa hs2 y1
 obtain ⟨j2,d1,d2,d3⟩:=flS sYo hAb hs2 y2
 obtain ⟨l1,u1,p1⟩:=hua i1 a3
 obtain ⟨l2,u2,p2⟩:=hub i2 b3
 obtain ⟨l3,u3,p3⟩:=hua j1 c3
 obtain ⟨l4,u4,p4⟩:=hub j2 d3
 refine ⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw [p1,p3],by rw [p2,p4]⟩
 . intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
   exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
 . intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
   exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
end sound
lemma anyE_false:∀{m:List ℕ},m.Pairwise (λ p q=>hit p q=false)->anyE m=false:= by
 intro m
 induction m with
 | nil=>intro _;rfl
 | cons f t ih =>
  intro h
  rw [List.pairwise_cons] at h
  change (Bool.rec (motive:=λ _=>Bool) (anyE t) true (hits f t):Bool)=false
  rw [bR,hits_false h.1,ih h.2];rfl
lemma fhit_eq (F:W->ℕ) (f:ℕ) (t:List W):fhit f (t.map F)=(t.filter (λ q=>hit f (F q))).map F:= by
 induction t with
 | nil=>rfl
 | cons x t ih =>
  change (Bool.rec (motive:=λ _=>List ℕ) (fhit f (t.map F)) (F x :: fhit f (t.map F)) (hit f (F x)):List ℕ)=_
  rw [List.filter_cons]
  cases hit f (F x)<;>simp [ih]
lemma anyE_col {F:W->ℕ} {col:ℕ->ℕ} {v:List W} (hc:∀w∈v,col w.s≤0)
 (hp:v.Pairwise (λ a b=>hit (F a) (F b)=true->col a.s≠col b.s)):anyE (v.map F)=false:= by
 refine anyE_false ?_
 rw [List.pairwise_map]
 refine hp.imp_of_mem λ {a b} ha hb h=>?_
 cases hh:hit (F a) (F b)
 . rfl
 . exfalso;have:=h hh;have:=hc a ha;have:=hc b hb;omega
lemma clq_step {f_rec g:List ℕ->Bool} {c:ℕ}
 (hf0:f_rec []=false)
 (hfc:∀a t,f_rec (a :: t)=false∨f_rec (a :: t)=Bool.rec (motive:=λ _=>Bool) (f_rec t) true (g (fhit a t)))
 (hg:∀{F:W->ℕ} {col:ℕ->ℕ} {v:List W},(∀w∈v,col w.s≤c) →
  v.Pairwise (λ a b=>hit (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false)
 {F:W->ℕ} {col:ℕ->ℕ}:∀{v:List W},(∀w∈v,col w.s≤c+1) →
 v.Pairwise (λ a b=>hit (F a) (F b)=true->col a.s≠col b.s) →
 f_rec (v.map F)=false:= by
 intro v
 induction v with
 | nil=>intros;exact hf0
 | cons w t ih =>
  intro hc hp
  rw [List.pairwise_cons] at hp
  rcases hfc (F w) (t.map F) with h0|h1
  . exact h0
  . rw [List.map_cons,h1,bR,fhit_eq]
    have hsub:g ((t.filter (λ q=>hit (F w) (F q))).map F)=false:= by
     let col':ℕ->ℕ:=λ x=>if col x < col w.s then col x else col x-1
     refine hg (col:=col') ?_ ?_
     . intro u hu;rw [List.mem_filter] at hu
       have h0:=hc w (by simp);have h1:=hc u (by simp [hu.1]);have h2:=hp.1 u hu.1 hu.2
       dsimp only [col'];split_ifs<;>omega
     . refine (hp.2.sublist List.filter_sublist).imp_of_mem λ {a b} ha hb hab hh=>?_
       rw [List.mem_filter] at ha hb
       have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh
       dsimp only [col'];split_ifs<;>omega
    rw [hsub,Bool.cond_false]
    exact ih (λ u hu=>hc u (by simp [hu])) hp.2
lemma clq3_col {F:W->ℕ} {col:ℕ->ℕ} {v:List W} (hc:∀w∈v,col w.s≤1)
 (hp:v.Pairwise (λ a b=>hit (F a) (F b)=true->col a.s≠col b.s)):clq3 (v.map F)=false :=
 clq_step (c:=0) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>anyE_col h1 h2) hc hp
lemma clq4_col {F:W->ℕ} {col:ℕ->ℕ} {v:List W} (hc:∀w∈v,col w.s≤2)
 (hp:v.Pairwise (λ a b=>hit (F a) (F b)=true->col a.s≠col b.s)):clq4 (v.map F)=false :=
 clq_step (c:=1) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>clq3_col h1 h2) hc hp
lemma clq5_col {F:W->ℕ} {col:ℕ->ℕ} {v:List W} (hc:∀w∈v,col w.s≤3)
 (hp:v.Pairwise (λ a b=>hit (F a) (F b)=true->col a.s≠col b.s)):clq5 (v.map F)=false :=
 clq_step (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩<;>[left;left;left;left;right]<;>rfl) (λ h1 h2=>clq4_col h1 h2) hc hp
lemma clq6_col {F:W->ℕ} {col:ℕ->ℕ} {v:List W} (hc:∀w∈v,col w.s≤4)
 (hp:v.Pairwise (λ a b=>hit (F a) (F b)=true->col a.s≠col b.s)):clq6 (v.map F)=false :=
 clq_step (c:=3) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩⟩<;>[left;left;left;left;left;right]<;>rfl) (λ h1 h2=>clq5_col h1 h2) hc hp
def NK (R:ℕ->ℕ) (m T k' t:ℕ) (S:Finset ℕ):Prop :=
 (∀d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->S1.card < S.card) ∧
 ∀a S1 k0 t0,k'=k0+1->t=t0+1->Un m a S S1->Live R m T k0 t0 S1->S1.card≤S.card
lemma Rep.nodup {v:List W} {S:Finset ℕ} (h:Rep v S):v.Nodup:=List.Nodup.of_map _ h.1
lemma nka {R:ℕ->ℕ} {m T k' t:ℕ} {S:Finset ℕ} (hm:Min R m T k' t S)
 (hx:k'≤S.card+t)
 (av:∀a:ℕ,a∈S->∃p q:ℕ,p∈S∧q∈S∧p≠q∧p≠a∧q≠a∧Ht NN m T (pos' t) S p q):NK R m T k' t S:= by
 have he:∀t',pos' t=true∨t=t'->pos' t=true∨t'=0:= by
  intro t' h;rcases h with h|h;exact Or.inl h;subst h
  rcases Nat.eq_zero_or_pos t with h|h;exact Or.inr h;exact Or.inl (by simp [pos',h])
 have kb:∀d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀U,S=insert a (insert b U)->S1=insert (op d a b) U->a∈U->b∉U->False:= by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
  have hab:=hb.1
  have hfS:op d a b∉insert a (insert b U):=λ h=>hb.fresh hl hm.2 (sC _ _ (by simpa using h))
  have hf:op d a b∉U:=λ h=>hfS (by simp [h])
  have eS:insert a (insert b U)=insert b U:=Finset.insert_eq_of_mem (by simp [ha])
  obtain ⟨x,f,h1,h2,h3⟩:=chrom (N:=NN) (e:=pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
  rw [Finset.card_insert_of_notMem hf] at h1
  rw [eS,Finset.card_insert_of_notMem hbU] at hx
  obtain ⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=av a (by simp)
  have:=ht_bi hab (Or.inr rfl) hl hp hq (λ e=>absurd e hpa) (λ _=>hbU) (λ e=>absurd e hqa) (λ _=>hbU) hh
  have m1:=pMm (g:=op d a b) hp;have m2:=pMm (g:=op d a b) hq
  have hne:(if p=a∨p=b then op d a b else p)≠(if q=a∨q=b then op d a b else q):= by
   simp only [hpa,hqa,false_or]
   have h1':p=b∨p∈U:= by simp at hp;tauto
   have h2':q=b∨q∈U:= by simp at hq;tauto
   split_ifs with r s s
   . exact absurd (r.trans s.symm) hpq
   . intro e;exact hf (e▸h2'.resolve_left s)
   . intro e;exact hf (e▸h1'.resolve_left r)
   . exact hpq
  have k1:=h3 _ m1 _ m2 hne this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
 constructor
 . intro d a b S1 k0 hk' hb hl;by_contra hc
   obtain ⟨hab,U,e1,e2,hal⟩:=id hb
   have hfS:op d a b∉S:=λ h=>hb.fresh hl (by rw [← hk'];exact hm.2) (sC _ _ (by simpa using h))
   have hf:op d a b∉U:=λ h=>hfS (by rw [e1];simp [h])
   have hs1:=(hb.min hl (by rw [← hk'];exact hm.2)).size.1
   have hcS1:S1.card=U.card+1:= by rw [e2,Finset.card_insert_of_notMem hf]
   by_cases ha:a∈U
   . by_cases hbU:b∈U
     . have:S=U:= by rw [e1,Finset.insert_eq_of_mem hbU,Finset.insert_eq_of_mem ha]
       rw [this] at hx;omega
     . exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
   . by_cases hbU:b∈U
     . exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1,Finset.insert_comm]) (by rw [e2,opC]) hbU ha
     . have:S.card=U.card+2:= by rw [e1,Finset.card_insert_of_notMem (by simp [hab,ha]),Finset.card_insert_of_notMem hbU]
       omega
 . rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc
   obtain ⟨U,rfl,rfl⟩:=id hu
   have hf:a^^^m∉U:=λ h=>hu.fresh hl hm.2 (sC _ _ (by simp [h]))
   have ha:a∈U:= by by_contra ha;rw [Finset.card_insert_of_notMem hf,Finset.card_insert_of_notMem ha] at hc;omega
   have eS:insert a U=U:=Finset.insert_eq_of_mem ha
   obtain ⟨x,f,h1,h2,h3⟩:=chrom (N:=NN) (e:=true) hl (hu.min hl hm.2).2 (Or.inl rfl)
   rw [Finset.card_insert_of_notMem hf] at h1;rw [eS] at hx
   obtain ⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=av a (by simp)
   have hpos:pos' (t0+1)=true:= by simp [pos']
   rw [hpos] at hh
   have:=ht_un hp hq (λ e=>absurd e hpa) (λ e=>absurd e hqa) hh
   simp only [hpa,hqa,if_false] at this
   have m1:p∈insert (a^^^m) U:= by rw [eS] at hp;simp [hp]
   have m2:q∈insert (a^^^m) U:= by rw [eS] at hq;simp [hq]
   have k1:=h3 _ m1 _ m2 hpq this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma tsS {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k z v S) (hm:Min R m T k' t S) (hk:k'≤k) :
 ∃y,(∀F:ℕ->Bool,tst (pos' t) l (k+1-t) v F=F y)∧(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):= by
 have hsz:=hm.size;have hcard:=hs.rep.card
 let d:=pos' t;let o:=wst d l v
 let v':=v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0))
 let F0:W->ℕ:=λ w=>flag2 d l o w
 have hv'_sub:v'.Sublist v:=List.filter_sublist
 have hchr:∃(x:ℕ) (f:ℕ->ℕ),S.card+t+x=k'+1∧(∀a∈S,f a≤x) ∧
  v'.Pairwise (λ a b=>hit (F0 a) (F0 b)=true->f a.s≠f b.s):= by
  obtain ⟨x,f,q1,q2,q3⟩:=chrom (N:=NN) (e:=d) hm.1 hm.2 (by
   rcases Nat.eq_zero_or_pos t with h|h;exact Or.inr h;exact Or.inl (by simp [d,pos',h]))
  have hnd:v.Pairwise (λ a b=>a.s≠b.s):=List.pairwise_map.1 hs.rep.1
  refine ⟨x,f,q1,q2,(hnd.sublist hv'_sub).imp_of_mem λ {a b} ha hb hab hh=>?_⟩
  exact q3 a.s (hs.rep.mem.2 ⟨a,hv'_sub.subset ha,rfl⟩) b.s (hs.rep.mem.2 ⟨b,hv'_sub.subset hb,rfl⟩) hab (hit_ht X hs (hv'_sub.subset ha) (hv'_sub.subset hb) hh)
 have e:∀F:ℕ->Bool,tst (pos' t) l (k+1-t) v F =
  bif Nat.beq v.length (k+1-t) then (bif rUW (pos' t) o v [] then false else F 0) else
  (bif Nat.beq (v.length+1) (k+1-t) then
   (bif iL2 (v'.map F0) then F 0 else
    (λ r=>bif Nat.beq r 0 then false else bif Nat.beq r 1 then F 0 else F 1) (bRN (v'.map F0) [])) else
  (bif Nat.beq (v.length+2) (k+1-t) then (bif Nat.ble 4 v.length then (bif clq4 (v'.map F0) then false else F 0) else F 0) else
  (bif Nat.beq (v.length+3) (k+1-t) then (bif Nat.ble 5 v.length then (bif clq5 (v'.map F0) then false else F 0) else F 0) else
  (bif Nat.beq (v.length+4) (k+1-t) then (bif Nat.ble 6 v.length then (bif clq6 (v'.map F0) then false else F 0) else F 0) else F 0)))):= by
  intro F;unfold tst;simp only [wWe hs.spok,fWe hs.spok,bR];rfl
 cases h1:Nat.beq v.length (k+1-t) with
 | true =>
  have h1':=Nat.eq_of_beq_eq_true h1
  have hr:=rect_ok X hs hm hk (by omega)
  exact ⟨0,λ F=>by rw [e,h1,hr];rfl,Or.inl rfl⟩
 | false =>
  cases h2:Nat.beq (v.length+1) (k+1-t) with
  | true =>
   have h2':=Nat.eq_of_beq_eq_true h2
   cases hle2:iL2 (v'.map F0) with
   | true=>exact ⟨0,λ F=>by rw [e,h1,h2,hle2];rfl,Or.inl rfl⟩
   | false =>
    obtain ⟨x,f,q1,q2,q3⟩:=hchr
    have hpw_rev:v'.Pairwise (λ a b=>hit (F0 b) (F0 a)=true->f b.s≠f a.s) :=
     q3.imp λ h hh=>Ne.symm (h (by rwa [hSy]))
    have hnd':(v'++[]).Nodup:= by simpa using hs.rep.nodup.sublist hv'_sub
    obtain ⟨cs,hcsOk,hbip⟩:=bRs (F0:=F0) (col:=f) v' [] [] (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega)
     ⟨[],List.Forall₂.nil,List.nodup_nil,by simp⟩ hnd' (by simp) hpw_rev
    cases hst:sNG cs false with
    | true=>exact ⟨0,λ F=>by rw [e,h1,h2,hle2,hbip,hst];rfl,Or.inl rfl⟩
    | false =>
     refine ⟨1,λ F=>by rw [e,h1,h2,hle2,hbip,hst];rfl,Or.inr ⟨rfl,by omega,nka hm (by omega) λ a ha=>?_⟩⟩
     obtain ⟨wa,hwa,rfl⟩:=hs.rep.mem.1 ha
     obtain ⟨ws,hcw,hndws,hrws⟩:=hcsOk
     obtain ⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=sNGf cs ws false wa hcw hndws hrws (by simp) hst
     have hpv:p∈v:=hv'_sub.subset (by simpa using hp)
     have hqv:q∈v:=hv'_sub.subset (by simpa using hq)
     exact ⟨p.s,q.s,hs.rep.mem.2 ⟨p,hpv,rfl⟩,hs.rep.mem.2 ⟨q,hqv,rfl⟩,
      λ eq=>hpq (hs.rep.inj hpv hqv eq),λ eq=>hpw (hs.rep.inj hpv hwa eq),
      λ eq=>hqw (hs.rep.inj hqv hwa eq),hit_ht X hs hpv hqv hh⟩
  | false =>
   cases h3:Nat.beq (v.length+2) (k+1-t) with
   | true =>
    have h3':=Nat.eq_of_beq_eq_true h3;obtain ⟨x,f,q1,q2,q3⟩:=hchr
    have hcl:clq4 (v'.map F0)=false:=clq4_col (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega) q3
    exact ⟨0,λ F=>by rw [e,h1,h2,h3];cases Nat.ble 4 v.length<;>simp [hcl],Or.inl rfl⟩
   | false =>
    cases h4:Nat.beq (v.length+3) (k+1-t) with
    | true =>
     have h4':=Nat.eq_of_beq_eq_true h4;obtain ⟨x,f,q1,q2,q3⟩:=hchr
     have hcl:clq5 (v'.map F0)=false:=clq5_col (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega) q3
     exact ⟨0,λ F=>by rw [e,h1,h2,h3,h4];cases Nat.ble 5 v.length<;>simp [hcl],Or.inl rfl⟩
    | false =>
     cases h5:Nat.beq (v.length+4) (k+1-t) with
     | true =>
      have h5':=Nat.eq_of_beq_eq_true h5;obtain ⟨x,f,q1,q2,q3⟩:=hchr
      have hcl:clq6 (v'.map F0)=false:=clq6_col (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega) q3
      exact ⟨0,λ F=>by rw [e,h1,h2,h3,h4,h5];cases Nat.ble 6 v.length<;>simp [hcl],Or.inl rfl⟩
     | false=>exact ⟨0,λ F=>by rw [e,h1,h2,h3,h4,h5];rfl,Or.inl rfl⟩
lemma cv_ok {t k k' z:ℕ} {v:List W} {S:Finset ℕ} {b:Bool} (hs:StOk P T l k z v S) (hl:Live R m T k' t S)
 (h:cv (pos' t) l v b=false):b=false:= by
 have hcov:Nat.beq (cov (pos' t) l v) l=true:= by
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq;intro i
  cases hli:l.testBit i with
  | false =>
   by_contra hc
   obtain ⟨w,_,hw⟩:=(cvB _ _ _ _).1 (by simpa using hc)
   rw [spB,hli] at hw;simp at hw
  | true =>
   rw [cvB]
   obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i hli
   obtain ⟨w,hw,hs1⟩:=hl.cov m1 m2 t1 t2
   obtain ⟨w',hw',rfl⟩:=hs.rep.mem.1 hw
   exact ⟨w',hw',by rw [spB,hli,hs1];rfl⟩
 simp only [cv,bR,hcov,cond_true] at h
 cases hp:pos' t<;>rw [hp] at h<;>simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gSm {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
 (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v)
 (hp:mF n e (mid f m g e (Nat.pred n) z v) a c (Nat.beq (dfc d d' l (wst d l v) a c) 0) (Nat.beq (dfc d d' l (wst d l v) c a) 0) (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b=false) :
 ∃z' r,f z' r=false∧StOk P T l k z' r S'∧∀w∈r,w=opW d' a c∨w∈v:= by
 subst hd hn
 have hmin:=hb.min hl hm.2
 have hpos:=hl.pos
 have hfr:=hb.fresh hl hm.2
 have hosS:∀w∈v,w.s≠(opW d' a c).s:=λ w hw e=>hfr (by
  rw [← oWs2,← e];exact sC _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have ho0:(opW d' a c).s≠0:=λ e=>hfr (by rw [← oWs2,e];simp [C])
 have ho1:(opW d' a c).s≠m:=λ e=>hfr (by rw [← oWs2,e];simp [C])
 obtain ⟨r0,hr0,hins⟩:=iSp (opW d' a c) v hosS
 obtain ⟨s1,s2,s3,s4⟩:=shA hosS hr0 hs.rep.1 ha hc hb.1
 generalize hoa:Nat.beq (dfc (pos' t) d' l (wst (pos' t) l v) a c) 0=da at hp
 generalize hoc:Nat.beq (dfc (pos' t) d' l (wst (pos' t) l v) c a) 0=dc at hp
 have filt:∀{x y:W},(∀i,(Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i=true->bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) →
  dfc (pos' t) d' l (wst (pos' t) l v) x y=0:= by
  intro x y hu
  unfold dfc
  generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)=u at *
  cases d'
  . simp only [Bool.cond_false,nl,nx] at hu ⊢
    apply Nat.eq_of_testBit_eq;intro i
    have:=hu i
    rw [Nat.testBit_xor,Nat.testBit_and];cases h1:u.testBit i<;>simp_all
  . simp only [Bool.cond_true,nl,nsr] at hu ⊢
    apply Nat.eq_of_testBit_eq;intro i
    have:=hu i
    rw [Nat.testBit_and,Nat.testBit_shiftRight];cases h1:u.testBit i<;>simp_all
 have fa:a.s∉S'->da=true:=λ h=>by
  rw [← hoa,filt λ i hi=>drop_ok X hs.rep hb hl ha h hi];rfl
 have fc:c.s∉S'->dc=true:=λ h=>by
  rw [← hoc,filt λ i hi=>drop_ok X hs.rep hb.symm hl hc h hi];rfl
 have hv2:2≤v.length:= by
  rw [← hs.rep.card]
  have:({a.s,c.s}:Finset ℕ)⊆S:= by
   intro x hx;simp at hx;rcases hx with rfl|rfl;exacts [hb.sub.1,hb.sub.2.1]
  have h2:=Finset.card_le_card this
  rwa [Finset.card_pair hb.1] at h2
 have hpr:Nat.pred v.length+1=v.length:= by simp [Nat.pred_eq_sub_one];omega
 have main:∀{ka kc:Bool} {r:List W},ka=decide (a.s∈S')->kc=decide (c.s∈S')->Shp (opW d' a c) a c v ka kc r →
  r.length=S'.card∧StOk P T l k (z+(a.c&&&c.c)-(opW d' a c).c-(bif ka then a.c else 0)-(bif kc then c.c else 0)) r S' ∧
  ∀w∈r,w=opW d' a c∨w∈v:= by
  intro ka kc r h1 h2 h3
  have:=(bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
  exact ⟨this.rep.card.symm,this,λ w hw=>h3.mem hw⟩
 have fin:∀{z':ℕ} {r:List W} {mk:(List W->Bool)->Bool},(∀h,mk h=h r)->StOk P T l k z' r S'->(∀w∈r,w=opW d' a c∨w∈v) →
  chd f g mk z'=false->∃z' r,f z' r=false∧StOk P T l k z' r S'∧∀w∈r,w=opW d' a c∨w∈v :=
  λ {z' r mk} h1 h2 h3 h4=>⟨z',r,chS X h1 h2 hmin hk h4,h2,h3⟩
 by_cases q1:a.s∈S'<;>by_cases q2:c.s∈S'
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s4;have hlen:=s4.len;simp at hlen
   have hg_:=(bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
   have hza:Nat.beq (Nat.land (z+(a.c&&&c.c)-(opW d' a c).c-a.c) g) g=true:= by simpa using hg_ false true (λ _=>rfl) (λ h=>by simp at h)
   have hmid:=mF0 (mFf hp (λ h=>by omega) (λ h=>by omega)) ho0 ho1 (hg_ da dc (λ _=>rfl) (λ _=>rfl)) hins
   exact fin (λ _=>rfl) c3 c4 ((kF0 hmid).2.2.2 (by omega) hza)
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s2;have hlen:=s2.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hg_:=(bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
   have hza:Nat.beq (Nat.land (z+(a.c&&&c.c)-(opW d' a c).c-a.c) g) g=true:= by simpa using hg_ false true (λ _=>rfl) (λ h=>by simp at h)
   have hmid:=mF0 (mFf hp (λ h=>by omega) (λ h=>Or.inr (fc q2))) ho0 ho1 (hg_ da dc (λ _=>rfl) (λ h=>by rw [fc q2] at h;simp at h)) hins
   have hk1:=(kF0 hmid).2.1 (fc q2) (by omega) hza
   rw [rm1_eq] at hk1
   exact ⟨_,_,hk1,by simpa using c3,c4⟩
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s3;have hlen:=s3.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hg_:=(bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
   have hmid:=mF0 (mFf hp (λ h=>by omega) (λ h=>Or.inl (fa q1))) ho0 ho1 (hg_ da dc (λ h=>by rw [fa q1] at h;simp at h) (λ _=>rfl)) hins
   exact fin (λ h=>rm1_eq _ _ h) (by simpa using c3) c4 ((kF0 hmid).2.2.1 (fa q1) (by omega))
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s1;have hlen:=s1.len;simp only [Bool.cond_false] at hlen
   have hg_:=(bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
   have hmid:=mF0 (mFf hp (λ h=>⟨fa q1,fc q2⟩) (λ h=>Or.inl (fa q1))) ho0 ho1 (hg_ da dc (λ h=>by rw [fa q1] at h;simp at h) (λ h=>by rw [fc q2] at h;simp at h)) hins
   have hk1:=(kF0 hmid).1 (fa q1) (fc q2)
   rw [rm_eq] at hk1
   exact ⟨_,_,hk1,by simpa using c3,c4⟩
lemma gSd {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
 (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v)
 (hp:pair (mF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false) :
 ∃z' r,f z' r=false∧StOk P T l k z' r S'∧∀w∈r,w=opW d' a c∨w∈v:= by
 exact gSm X hs hm hk hd hn hSe hb hl ha hc (pF0 (hs.spok a ha) (hs.spok c hc) hp d')
end sound
def notW (l m:ℕ) (a:W):W:=⟨a.s^^^m,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩
lemma nWs {l m:ℕ} {a:W} (hlm:∀i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true) (ha:SpOk l a) :
 SpOk l (notW l m a):= by
 have ep:(notW l m a).p=Nat.land (notW l m a).s l:= by
  change Nat.xor a.p l=Nat.land (a.s^^^m) l;rw [ha.ep]
  apply Nat.eq_of_testBit_eq;intro i;simp only [nl,nx,Nat.testBit_xor,Nat.testBit_and]
  cases hli:l.testBit i;· simp
  . simp [(hlm i hli).1]
 have eq:(notW l m a).q=Nat.land (Nat.shiftRight (notW l m a).s NN) l:= by
  change Nat.xor a.q l=Nat.land (Nat.shiftRight (a.s^^^m) NN) l;rw [ha.eq]
  apply Nat.eq_of_testBit_eq;intro i;simp only [nl,nx,nsr,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight]
  cases hli:l.testBit i;· simp
  . simp [(hlm i hli).2]
 refine ⟨ep,eq,spN_eq hlm ha,?_⟩
 change a.sp0=Nat.xor (Nat.xor a.q l) (Nat.land (Nat.xor a.p l) (Nat.xor a.q l))
 rw [ha.es0,ha.ep,ha.eq]
 apply Nat.eq_of_testBit_eq;intro i
 simp only [nl,nx,nsr,spB,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight]
 cases l.testBit i
 . simp
 . simp only [Bool.and_true,Bool.true_and,sepb,Bool.cond_false]
   cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>rfl
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {a:W} {ka:Bool}
 (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k'≤k) (hb:Un m a.s S S')
 (hl:Live R m T k' t S') (ha:a∈v) (hka:ka=decide (a.s∈S'))
 (hsh:bif ka then r.Perm (notW l m a :: v) else (a :: r).Perm (notW l m a :: v)) :
 StOk P T l k (z-a.c-(bif ka then a.c else 0)) r S':= by
 obtain ⟨b,hb15,hcl,hz⟩:=hs.bud
 have hle:=cLe X hs.rep hs.wok hcl hm (by omega)
 have hfr:=hb.fresh hl hm.2
 have hfS:a.s^^^m∉S:=λ h=>hfr (sC _ _ (by simpa using h))
 have wa:=hs.wok a ha
 have haS:a.s∈S:=hb.sub.1
 have wo:WOk P (notW l m a):= by
  refine ⟨wa.pb,wa.pa,by rw [Nat.or_comm];exact wa.ec,λ j hj h=>?_,λ j hj h=>?_⟩
  . change (a.s^^^m)&&&_=_
    rw [aNg (X.hP j hj).1,wa.cb j hj h];simp
  . change (a.s^^^m)&&&_=_
    rw [aNg (X.hP j hj).1,wa.ca j hj h];simp
 have hov:((notW l m a :: v).map W.s).Nodup:= by
  simp only [List.map_cons,List.nodup_cons]
  refine ⟨λ hm=>hfS ?_,hs.rep.1⟩
  rw [← hs.rep.2];simpa [notW] using hm
 have hov2:∀x,x∈(notW l m a :: v).map W.s↔x=a.s^^^m∨x∈S:=λ x=>by
  rw [← hs.rep.2];simp [notW]
 have hS':∀x,x∈S'↔x=a.s^^^m∨(x∈S∧(x=a.s->ka=true)):= by
  intro x
  obtain ⟨U,e1,e2⟩:=hb
  rw [e2,Finset.mem_insert]
  constructor
  . rintro (h|h)
    . exact Or.inl h
    . refine Or.inr ⟨by rw [e1];simp [h],?_⟩
      rintro rfl;rw [hka,e2];simp [h]
  . rintro (h|⟨h,f1⟩)
    . exact Or.inl h
    . rw [e1] at h;simp only [Finset.mem_insert] at h
      rcases h with h|h
      . have:=f1 h;rw [hka,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      . exact Or.inr h
 have hne:a.s≠a.s^^^m:=λ e=>hfS (e▸haS)
 have hrep:Rep r S':= by
  cases hkk:ka with
  | true =>
   rw [hkk] at hsh hS'
   have hn:=(hsh.map W.s).nodup_iff.2 hov
   refine ⟨hn,Finset.ext λ x=>?_⟩
   rw [List.mem_toFinset,(hsh.map W.s).mem_iff,hov2,hS'];simp
  | false =>
   rw [hkk] at hsh hS'
   have hn:=(hsh.map W.s).nodup_iff.2 hov
   simp only [List.map_cons,List.nodup_cons] at hn
   refine ⟨hn.2,Finset.ext λ x=>?_⟩
   have hx:=(hsh.map W.s).mem_iff (a:=x)
   rw [hov2] at hx;simp only [List.map_cons,List.mem_cons] at hx
   rw [List.mem_toFinset,hS']
   constructor
   . intro h1
     rcases hx.1 (Or.inr h1) with e|e
     . exact Or.inl e
     . exact Or.inr ⟨e,λ e=>absurd (e▸h1) hn.1⟩
   . rintro (e|⟨e,f1⟩)
     . exact (hx.2 (Or.inl e)).resolve_left λ e'=>hne (e'.symm.trans e)
     . exact (hx.2 (Or.inr e)).resolve_left λ e'=>by simpa using f1 e'
 have hmem:∀w∈r,w=notW l m a∨w∈v:= by
  intro w hw
  have:w∈notW l m a :: v:= by
   cases hkk:ka<;>rw [hkk] at hsh
   . exact List.Perm.subset hsh (by simp [hw])
   . exact List.Perm.subset hsh hw
  simpa using this
 have hcnt:∀j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:= by
  intro j
  have ef:fl (notW l m a) j=fl a j:=rfl
  cases hkk:ka<;>rw [hkk] at hsh
  . have:=cPm hsh j;simp only [cCs,ef] at this;simp;omega
  . have:=cPm hsh j;simp only [cCs,ef] at this;simp;omega
 have hwok:∀w∈r,WOk P w:=λ w hw=>(hmem w hw).elim (λ e=>e▸wo) (hs.wok w)
 have hgood:∀w∈r,Good l w.s:=λ w hw=>by
  rcases hmem w hw with rfl|h
  . have hg:=hs.good a ha
    refine ⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
    . change (a.s^^^m).testBit i=(a.s^^^m).testBit j
      rw [Nat.testBit_xor,Nat.testBit_xor,hg.1 i j h h1 h2,(X.lg i h1).1.1,(X.lg j h2).1.1]
    . change (a.s^^^m).testBit (NN+i)=(a.s^^^m).testBit (NN+j)
      rw [Nat.testBit_xor,Nat.testBit_xor,hg.2 i j h h1 h2,(X.lg i h1).1.2.1,(X.lg j h2).1.2.1]
  . exact hs.good w h
 let b':ℕ->ℕ:=λ j=>b j-fl a j
 have hcl':Cl P T k b' S':= by
  intro j hj q hq hsol
  have hl1:=hle j hj
  have h2:=cnt_one ha hs.rep.1 j
  simp only [b'] at hq
  by_cases hkill:a.c.testBit (5*j)=true
  . refine hcl j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol)
    have:fl a j=1:= by simp [fl,hkill]
    omega
  . refine hcl j hj (q+1) ?_ (hb.im (X.hP j hj).1 hsol)
    have e1:fl a j=0:= by simp [fl,hkill]
    omega
 have hle':=cLe X hrep hwok hcl' (hb.min hl hm.2) hk
 have hspok:∀w∈r,SpOk l w:=λ w hw=>by
  rcases hmem w hw with rfl|hw;exact nWs (λ i hi=>⟨(X.lg i hi).1.1,(X.lg i hi).1.2.1⟩) (hs.spok a ha);exact hs.spok w hw
 refine ⟨hrep,hwok,hgood,hspok,b',λ j hj=>?_,hcl',?_⟩
 . have:=hb15 j hj;simp only [b'];omega
 . have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):= by
    cases ka
    . simp [pk]
    . exact fl_pk wa
   have le1:∀j,(bif ka then fl a j else 0)≤1:=λ j=>by cases ka<;>simp [flL]
   rw [ea,hz]
   conv_lhs=>rw [fl_pk wa]
   rw [pSb,pSb]
   . refine pCg λ j hj=>?_
     have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_one ha hs.rep.1 j;have q4:=hb15 j hj
     have q5:=hcnt j;have q6:=flL a j
     simp only [b'] at q2 ⊢
     cases ka<;>simp at q5 ⊢<;>omega
   . intro j hj;have:=hle j hj;have:=le1 j;have:=flL a j;omega
   . intro j hj;have:=hle j hj;have:=flL a j;omega
end sound
lemma nf0 {f:ℕ->ℕ->List W->Bool} {l m g e n z q:ℕ} {v r:List W} (h:nots f l m g e n z q v r=false)
 {a:W} (ha:a∈r) (hq:a.s+1≠q):ins (notW l m a) v (λ v =>
  (bif (bif Nat.ble n e then chd (f (a.s^^^m)) g (rm1 a.s v) (z-a.c) else false) then true else
  (bif Nat.ble (n+1) e then chd (f (a.s^^^m)) g (λ h=>h v) (z-a.c-a.c) else false)))=false:= by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change (Bool.rec (motive:=λ _=>Bool) (nots f l m g e n z q v r) true (Bool.rec (motive:=λ _=>Bool)
   (st (Nat.xor w.s m) (λ s=>st (Nat.sub z w.c) (λ z=>ins ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (λ v =>
    Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false
     (chd (f s) g (λ h=>h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
     (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (rm1 w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)):Bool)=false at h
  rw [bR,bR] at h
  simp only [st_eq,bR] at h
  simp only [List.mem_cons] at ha
  rcases ha with rfl|ha
  . rw [Bool.eq_false_iff.2 λ h=>hq (Nat.eq_of_beq_eq_true h),Bool.cond_false] at h
    cases hh:ins (notW l m a) v (λ v =>
     (bif (bif Nat.ble n e then chd (f (a.s^^^m)) g (rm1 a.s v) (z-a.c) else false) then true else
     (bif Nat.ble (n+1) e then chd (f (a.s^^^m)) g (λ h=>h v) (z-a.c-a.c) else false))) with
    | false=>rfl
    | true =>
     have h:(bif ins (notW l m a) v (λ v =>
      (bif (bif Nat.ble n e then chd (f (a.s^^^m)) g (rm1 a.s v) (z-a.c) else false) then true else
      (bif Nat.ble (n+1) e then chd (f (a.s^^^m)) g (λ h=>h v) (z-a.c-a.c) else false))) then true
      else nots f l m g e n z q v r)=false:=h
     rw [hh] at h;simp at h
  . refine ih ?_ ha
    revert h
    cases nots f l m g e n z q v r<;>simp
lemma cWe {l:ℕ} {v:List W} (hv:∀w∈v,SpOk l w) :
 ∀a b k,cGW l v a b k=k (Nat.lor a (cov false l v)) (Nat.xor l (tGo false l v a b)):= by
 induction v with
 | nil=>intro a b k;change k a (Nat.xor l b)=k (Nat.lor a 0) (Nat.xor l b);simp [no]
 | cons w v ih =>
  intro a b k
  have hw:=(hv w (by simp)).es0
  change cGW l v (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k=_
  rw [hw,ih (λ u hu=>hv u (by simp [hu]))];congr 1
  change Nat.lor (Nat.lor a (sp false l w.s)) (cov false l v)=Nat.lor a (Nat.lor (sp false l w.s) (cov false l v))
  simp [no,Nat.or_assoc]
lemma cWz {l:ℕ} {v:List W} (hv:∀w∈v,SpOk l w) (k:ℕ->ℕ->Bool) :
 cGW l v 0 0 k=k (cov false l v) (wst false l v):= by
 rw [cWe hv];simp [no,wst,twice]
lemma n0m {R:ℕ->ℕ} {l m T k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
 (hlg:∀i,l.testBit i=true->Lg NN m T i) (hsp:SpOk l a)
 (hrep:Rep v S) (hb:Un m a.s S S') (hl:Live R m T k' 0 S') :
 Nat.beq (Nat.land a.spN (Nat.xor l (cov false l v))) (Nat.xor l (cov false l v))=true:= by
 have hlm:∀i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true:=λ i hi=>⟨(hlg i hi).1,(hlg i hi).2.1⟩
 rw [spN_eq hlm hsp,Nat.beq_eq]
 apply Nat.eq_of_testBit_eq;intro i
 simp only [nl,nx,Nat.testBit_and,Nat.testBit_xor]
 cases hli:l.testBit i
 . have hc0:(cov false l v).testBit i=false:= by
    cases hc:(cov false l v).testBit i;rfl
    obtain ⟨w,_,hw⟩:=(cvB false l i v).1 hc;rw [spB,hli] at hw;simp at hw
   simp [hc0]
 . cases hc:(cov false l v).testBit i
   . simp only [Bool.bne_false,Bool.and_true]
     obtain ⟨m1,m2,t1,t2⟩:=hlg i hli
     obtain ⟨w,hw,hs1⟩:=hl.cov m1 m2 t1 t2
     change sepb NN false w i=true at hs1
     have hw':=hb.sub.2 hw;simp only [Finset.mem_insert] at hw'
     rcases hw' with rfl|hwS
     . rw [spB,hli,hs1];rfl
     . obtain ⟨w',hw',rfl⟩:=hrep.mem.1 hwS
       have hc1:(cov false l v).testBit i=true:=(cvB false l i v).2 ⟨w',hw',by rw [spB,hli,hs1];rfl⟩
       rw [hc1] at hc;simp at hc
   . simp
lemma n0r {R:ℕ->ℕ} {l m T k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
 (hlg:∀i,l.testBit i=true->Lg NN m T i) (hsp:SpOk l a)
 (hrep:Rep v S) (hb:Un m a.s S S') (hl:Live R m T k' 0 S') (ha:a∈v) (hna:a.s∉S') :
 Nat.beq (Nat.land a.sp0 (wst false l v)) 0=true:= by
 rw [hsp.es0,Nat.beq_eq]
 apply Nat.eq_of_testBit_eq;intro i
 simp only [Nat.zero_testBit]
 cases hu:(Nat.land (sp false l a.s) (wst false l v)).testBit i
 . rfl
 . exfalso
   obtain ⟨hli,hsep_a,huq⟩:=uq_of hrep ha hu
   obtain ⟨m1,m2,t1,t2⟩:=hlg i hli
   obtain ⟨w,hw,hs1⟩:=hl.cov m1 m2 t1 t2
   change sepb NN false w i=true at hs1
   have hw':=hb.sub.2 hw;simp only [Finset.mem_insert] at hw'
   rcases hw' with rfl|hwS
   . simp only [sepb,Bool.cond_false,Nat.testBit_xor,m1,m2] at hsep_a hs1
     cases h1:a.s.testBit i<;>cases h2:a.s.testBit (NN+i)<;>simp [h1,h2] at hsep_a hs1
   . exact absurd hs1 (by rw [huq w hwS (λ e=>hna (e▸hw))];simp)
lemma iMn {o:W}:∀{u:List W} {P1 P2:List W->Bool},
 (∀x,P1 x=true->P2 x=true)->ins o u P1=true->ins o u P2=true:= by
 intro u;induction u with
 | nil=>intro P1 P2 hi h;exact hi _ h
 | cons x t ihu =>
  intro P1 P2 hi h
  change (Bool.rec (motive:=λ _=>Bool) (ins o t (λ r=>P1 (x :: r)))
   (Bool.rec (motive:=λ _=>Bool) (P1 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s):Bool)=true at h
  change (Bool.rec (motive:=λ _=>Bool) (ins o t (λ r=>P2 (x :: r)))
   (Bool.rec (motive:=λ _=>Bool) (P2 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s):Bool)=true
  cases hble:Nat.ble x.s o.s with
  | false=>rw [hble] at h;exact ihu (λ r hr=>hi _ hr) h
  | true =>
   rw [hble] at h
   cases hbeq:Nat.beq o.s x.s with
   | true=>rw [hbeq] at h;exact h
   | false=>rw [hbeq] at h;exact hi _ h
lemma n0Gf {f:ℕ->ℕ->List W->Bool} {l m g e n z q miss o0:ℕ} {v r:List W}
 (h:n0G f l m g e n z q miss o0 v r=false) {a:W} (ha:a∈r) (hq:a.s+1≠q)
 (hmiss:Nat.beq (Nat.land a.spN miss) miss=true) :
 (Nat.ble n e=true->Nat.beq (Nat.land a.sp0 o0) 0=true →
  ins (notW l m a) v (λ v'=>chd (f (a.s^^^m)) g (rm1 a.s v') (z-a.c))=false) ∧
 (Nat.ble (n+1) e=true →
  ins (notW l m a) v (λ v'=>chd (f (a.s^^^m)) g (λ h=>h v') (z-a.c-a.c))=false):= by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change (Bool.rec (motive:=λ _=>Bool) (n0G f l m g e n z q miss o0 v r) true
   (Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool) false
     ((λ okRm=>(λ okKp =>
      Bool.rec (motive:=λ _=>Bool) false
       (st (Nat.xor w.s m) (λ s=>st (Nat.sub z w.c) (λ z1 =>
        ins ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (λ v' =>
         Bool.rec (motive:=λ _=>Bool)
          (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (λ h=>h v') (Nat.sub z1 w.c)) okKp)
          true
          (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (rm1 w.s v') z1) okRm)))))
       (Bool.rec (motive:=λ _=>Bool) okKp true okRm))
      (Nat.ble (Nat.succ n) e))
      (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land w.sp0 o0) 0) (Nat.ble n e)))
     (Nat.beq (Nat.land w.spN miss) miss))
    false (Nat.beq (Nat.succ w.s) q)):Bool)=false at h
  rw [bR] at h;simp only [List.mem_cons] at ha
  rcases ha with rfl|ha
  . have hq0:Nat.beq (Nat.succ a.s) q=false:=Bool.eq_false_iff.2 λ e=>hq (Nat.eq_of_beq_eq_true e)
    have h1:(Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool) false
      ((λ okRm=>(λ okKp =>
       Bool.rec (motive:=λ _=>Bool) false
        (st (Nat.xor a.s m) (λ s=>st (Nat.sub z a.c) (λ z1 =>
         ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v' =>
          Bool.rec (motive:=λ _=>Bool)
           (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (λ h=>h v') (Nat.sub z1 a.c)) okKp)
           true
           (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (rm1 a.s v') z1) okRm)))))
        (Bool.rec (motive:=λ _=>Bool) okKp true okRm))
       (Nat.ble (Nat.succ n) e))
       (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)))
      (Nat.beq (Nat.land a.spN miss) miss))
     false (Nat.beq (Nat.succ a.s) q):Bool)=false:= by revert h;cases n0G f l m g e n z q miss o0 v r<;>simp
    rw [hq0] at h1;dsimp only at h1;rw [hmiss] at h1;dsimp only at h1
    constructor
    . intro hne hrm
      rw [hne] at h1;dsimp only at h1;rw [hrm] at h1;dsimp only [st_eq] at h1
      by_contra hc
      have hbad:=iMn (P2:=λ v'=>Bool.rec (motive:=λ _=>Bool)
       (Bool.rec (motive:=λ _=>Bool) false (chd (f (a.s^^^m)) g (λ h=>h v') (z-a.c-a.c)) (Nat.ble (Nat.succ n) e))
       true (chd (f (a.s^^^m)) g (rm1 a.s v') (z-a.c)))
       (λ v' hv'=>by rw [bR,hv',Bool.cond_true]) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (hbad.symm.trans h1)
    . intro hkp
      have hkp':Nat.ble (Nat.succ n) e=true:=hkp
      rw [hkp'] at h1;dsimp only at h1
      have hor:Bool.rec (motive:=λ _=>Bool) true true (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))=true:= by
       cases Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)<;>rfl
      rw [hor] at h1;dsimp only [st_eq] at h1
      by_contra hc
      have hbad:=iMn (P2:=λ v'=>Bool.rec (motive:=λ _=>Bool)
       (chd (f (a.s^^^m)) g (λ h=>h v') (z-a.c-a.c)) true
       (Bool.rec (motive:=λ _=>Bool) false (chd (f (a.s^^^m)) g (rm1 a.s v') (z-a.c))
        (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))))
       (λ v' hv'=>by
        rw [hv']
        cases Bool.rec (motive:=λ _=>Bool) false (chd (f (a.s^^^m)) g (rm1 a.s v') (z-a.c))
         (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))<;>rfl) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (hbad.symm.trans h1)
  . refine ih ?_ ha
    revert h;cases n0G f l m g e n z q miss o0 v r<;>simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma ns0 {f:ℕ->ℕ->List W->Bool} {e n z q t k k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
 (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k'≤k) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Un m a.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hq:a.s+1≠q) {rr:List W} (har':a∈rr)
 (hp:nots f l m g e n z q v rr=false):∃z' r,f (a.s^^^m) z' r=false∧StOk P T l k z' r S'∧∀w∈r,w=notW l m a∨w∈v:= by
 subst hn
 have hmin:=hb.min hl hm.2
 have hfr:=hb.fresh hl hm.2
 have hosS:∀w∈v,w.s≠(notW l m a).s:=λ w hw e=>hfr (by
  change a.s^^^m∈_
  have:w.s=a.s^^^m:=e
  rw [← this];exact sC _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain ⟨r0,hr0,hins⟩:=iSp (notW l m a) v hosS
 have h:=nf0 hp har' hq
 rw [hins] at h
 have hl0:r0.length=v.length+1:= by rw [hr0.length_eq];simp
 have hnd:(r0.map W.s).Nodup:= by
  refine (hr0.map W.s).nodup_iff.2 ?_
  simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
  exact ⟨λ w hw=>hosS w hw,hs.rep.1⟩
 have har:a∈r0:=hr0.symm.subset (by simp [ha])
 have hmem:∀w∈r0,w=notW l m a∨w∈v:=λ w hw=>by simpa using hr0.subset hw
 by_cases q1:a.s∈S'
 . have hst:=un_st X hs hm hk hb hl ha (ka:=true) (by simp [q1]) hr0
   have hc:=hst.rep.card
   have hb1:Nat.ble (v.length+1) e=true:=Nat.ble_eq_true_of_le (by omega)
   rw [hb1] at h
   have h:chd (f (a.s^^^m)) g (λ h=>h r0) (z-a.c-a.c)=false:= by
    revert h;simp only [Bool.cond_true]
    cases chd (f (a.s^^^m)) g (λ h=>h r0) (z-a.c-a.c)<;>simp
   exact ⟨_,_,chS X (λ h=>rfl) hst hmin hk h,hst,hmem⟩
 . have hperm:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (notW l m a :: v):= by
    rw [filter1];exact (fPm hnd har).trans hr0
   have hst:=un_st X hs hm hk hb hl ha (ka:=false) (by simp [q1]) hperm
   simp only [Bool.cond_false,Nat.sub_zero] at hst
   have hc:=hst.rep.card
   have hlen:=hperm.length_eq
   simp only [List.length_cons] at hlen
   have hb1:Nat.ble v.length e=true:=Nat.ble_eq_true_of_le (by omega)
   rw [hb1] at h
   have h:chd (f (a.s^^^m)) g (rm1 a.s r0) (z-a.c)=false:= by
    revert h;simp only [Bool.cond_true]
    cases chd (f (a.s^^^m)) g (rm1 a.s r0) (z-a.c)<;>simp
   exact ⟨_,_,chS X (rm1_eq _ _) hst hmin hk h,hst,λ w hw=>hmem w (List.mem_of_mem_filter hw)⟩
lemma nCs {f:ℕ->ℕ->List W->Bool} {e n z q t k k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
 (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k'≤k) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Un m a.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hq:a.s+1≠q)
 (hp:ntC (pos' t) l f m g e n z q v=false) :
 ∃z' r,f (a.s^^^m) z' r=false∧StOk P T l k z' r S'∧∀w∈r,w=notW l m a∨w∈v:= by
 cases t with
 | succ t0 =>
  obtain ⟨z',r,hf,hst,hmem⟩:=ns0 X hs hm hk hn hSe hb hl ha hq ha hp
  exact ⟨z',r,cv_ok X hst hl hf,hst,hmem⟩
 | zero =>
  subst hn
  change nt0 f l m g e v.length z q v=false at hp
  unfold nt0 at hp;rw [cWz hs.spok] at hp
  have hmin:=hb.min hl hm.2
  have hfr:=hb.fresh hl hm.2
  have hosS:∀w∈v,w.s≠(notW l m a).s:=λ w hw e=>hfr (by
   change a.s^^^m∈_;have:w.s=a.s^^^m:=e
   rw [← this];exact sC _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
  obtain ⟨r0,hr0,hins⟩:=iSp (notW l m a) v hosS
  have hmiss:=n0m (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl
  obtain ⟨hRm,hKp⟩:=n0Gf hp ha hq hmiss
  have hl0:r0.length=v.length+1:= by rw [hr0.length_eq];simp
  have hnd:(r0.map W.s).Nodup:= by
   refine (hr0.map W.s).nodup_iff.2 ?_
   simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
   exact ⟨λ w hw=>hosS w hw,hs.rep.1⟩
  have har:a∈r0:=hr0.symm.subset (by simp [ha])
  have hmem:∀w∈r0,w=notW l m a∨w∈v:=λ w hw=>by simpa using hr0.subset hw
  by_cases q1:a.s∈S'
  . have hst:=un_st X hs hm hk hb hl ha (ka:=true) (by simp [q1]) hr0
    have hc:=hst.rep.card
    have h:=hKp (Nat.ble_eq_true_of_le (by omega))
    rw [hins] at h
    exact ⟨_,_,chS X (λ h=>rfl) hst hmin hk h,hst,hmem⟩
  . have hperm:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (notW l m a :: v):= by
     rw [filter1];exact (fPm hnd har).trans hr0
    have hst:=un_st X hs hm hk hb hl ha (ka:=false) (by simp [q1]) hperm
    simp only [Bool.cond_false,Nat.sub_zero] at hst
    have hc:=hst.rep.card;have hlen:=hperm.length_eq;simp only [List.length_cons] at hlen
    have h:=hRm (Nat.ble_eq_true_of_le (by omega)) (n0r (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl ha q1)
    rw [hins] at h
    exact ⟨_,_,chS X (rm1_eq _ _) hst hmin hk h,hst,λ w hw=>hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma sF0 {p:X->Bool} {xs:List X} (h:scan p xs=false):∀c∈xs,p c=false:= by
 induction xs with
 | nil=>simp
 | cons a r ih =>
  change (Bool.rec (motive:=λ _=>Bool) (scan p r) true (p a):Bool)=false at h
  rw [bR] at h
  intro c hc
  simp only [List.mem_cons] at hc
  rcases hc with rfl|hc
  . revert h;cases p c<;>simp
  . refine ih ?_ c hc
    revert h;cases scan p r<;>simp
lemma pairs_false {h:X->X->Bool} {xs:List X} (hp:pairs h xs=false):xs.Pairwise (λ a c=>h a c=false):= by
 induction xs with
 | nil=>simp
 | cons a r ih =>
  change (Bool.rec (motive:=λ _=>Bool) (pairs h r) true (scan (h a) r):Bool)=false at hp
  rw [bR] at hp
  rw [List.pairwise_cons]
  constructor
  . apply sF0;revert hp;cases scan (h a) r<;>simp
  . apply ih;revert hp;cases pairs h r<;>simp
lemma beq_f {x y:ℕ} (h:x≠y):Nat.beq x y=false:=Bool.eq_false_iff.2 λ h'=>h (Nat.eq_of_beq_eq_true h')
lemma pPf {h:X->X->Bool} {xs:List X} {q:ℕ} {a c:X} (hnd:(xs.map X.s).Nodup) (hp:pairsP q h xs=false) (ha:a∈xs) (hq:a.s=q)
 (hc:c∈xs) (hcq:c.s≠q):h a c=false:= by
 have aux:∀ys,(ys.map X.s).Nodup->a∈ys →
  List.rec (motive:=λ _=>Bool) false (λ u _ ih=>Bool.rec (motive:=λ _=>Bool) ih (scan (λ c=>Bool.rec (motive:=λ _=>Bool) (h u c) false (Nat.beq c.s q)) xs) (Nat.beq u.s q)) ys=false →
  scan (λ c=>Bool.rec (motive:=λ _=>Bool) (h a c) false (Nat.beq c.s q)) xs=false:= by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp'
   simp only [List.map_cons,List.nodup_cons,List.mem_map] at hnd'
   change Bool.rec (motive:=λ _=>Bool) _ _ (Nat.beq u.s q)=false at hp'
   simp only [List.mem_cons] at ha'
   rcases ha' with rfl|ha'
   . rw [hq,Nat.beq_refl] at hp';exact hp'
   . have hne:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',hq.trans e.symm⟩
     rw [beq_f hne] at hp';exact ih hnd'.2 ha' hp'
 have h2:=sF0 (aux xs hnd ha hp) c hc
 beta_reduce at h2;rw [bR,beq_f hcq,Bool.cond_false] at h2;exact h2
lemma pQf {h:X->X->Bool} {xs:List X} {q q':ℕ} {a c:X} (hnd:(xs.map X.s).Nodup) (hp:pairsQ q q' h xs=false) (ha:a∈xs) (hq:a.s=q)
 (hc:c∈xs) (hcq:c.s=q'):h a c=false:= by
 have aux1:∀ys,(ys.map X.s).Nodup->a∈ys →
  List.rec (motive:=λ _=>Bool) false (λ u _ ih=>Bool.rec (motive:=λ _=>Bool) ih (List.rec (motive:=λ _=>Bool) false (λ c _ jh=>Bool.rec (motive:=λ _=>Bool) jh (h u c) (Nat.beq c.s q')) xs) (Nat.beq u.s q)) ys=false →
  List.rec (motive:=λ _=>Bool) false (λ c _ jh=>Bool.rec (motive:=λ _=>Bool) jh (h a c) (Nat.beq c.s q')) xs=false:= by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp'
   simp only [List.map_cons,List.nodup_cons,List.mem_map] at hnd'
   change Bool.rec (motive:=λ _=>Bool) _ _ (Nat.beq u.s q)=false at hp'
   simp only [List.mem_cons] at ha'
   rcases ha' with rfl|ha'
   . rw [hq,Nat.beq_refl] at hp';exact hp'
   . have hne:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',hq.trans e.symm⟩
     rw [beq_f hne] at hp';exact ih hnd'.2 ha' hp'
 have aux2:∀ys,(ys.map X.s).Nodup->c∈ys →
  List.rec (motive:=λ _=>Bool) false (λ u _ jh=>Bool.rec (motive:=λ _=>Bool) jh (h a u) (Nat.beq u.s q')) ys=false->h a c=false:= by
  intro ys;induction ys with
  | nil=>intro _ hc';simp at hc'
  | cons u ys ih =>
   intro hnd' hc' hp'
   simp only [List.map_cons,List.nodup_cons,List.mem_map] at hnd'
   change Bool.rec (motive:=λ _=>Bool) _ _ (Nat.beq u.s q')=false at hp'
   simp only [List.mem_cons] at hc'
   rcases hc' with rfl|hc'
   . rw [hcq,Nat.beq_refl] at hp';exact hp'
   . have hne:u.s≠q':=λ e=>hnd'.1 ⟨c,hc',hcq.trans e.symm⟩
     rw [beq_f hne] at hp';exact ih hnd'.2 hc' hp'
 exact aux2 xs hnd hc (aux1 xs hnd ha hp)
lemma pEq (t:ℕ):pos t=pos' t:= by cases t<;>simp [pos,pos']
lemma fs_mem {xs:List X} {a:X} (ha:a∈xs) (h:a.w.r≠0):a∈fs xs:= by
 induction xs with
 | nil=>simp at ha
 | cons x xs ih =>
  change a∈Bool.rec (motive:=λ _=>List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
  simp only [List.mem_cons] at ha
  rcases ha with rfl|ha
  . rw [beq_f h];simp
  . cases Nat.beq x.w.r 0
    . exact List.mem_cons_of_mem _ (ih ha)
    . exact ih ha
lemma pAny {h:X->X->Bool} {xs:List X} (hp:pairs h xs=false) {a c:X} (ha:a∈xs) (hc:c∈xs) (hne:a≠c) :
 h a c=false∨h c a=false:= by
 have hpw:=pairs_false hp
 have:Std.Symm (λ a c:OD.X=>h a c=false∨h c a=false):=⟨λ a b h=>h.symm⟩
 exact (hpw.imp (S:=λ a c=>h a c=false∨h c a=false) λ h=>Or.inl h).forall ha hc hne
lemma pNa {h:X->X->Bool}:∀(xs zs:List X),
 List.rec (motive:=λ _=>List X->Bool) (λ _=>false)
  (λ a r ih zs=>Bool.rec (motive:=λ _=>Bool) (ih (a :: zs))
   (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) (ih zs) true (scan (h a) zs)) true (scan (h a) r))
   (Nat.beq a.w.r 0)) xs zs=false →
 (∀a∈xs,a.w.r=0->∀c∈zs,h a c=false) ∧
 (∀a∈xs,∀c∈xs,a≠c->(a.w.r=0∨c.w.r=0)->h a c=false∨h c a=false):= by
 intro xs;induction xs with
 | nil=>intro zs _;exact ⟨by simp,by simp⟩
 | cons u r ih =>
  intro zs hp
  change Bool.rec (motive:=λ _=>Bool) _ _ (Nat.beq u.w.r 0)=false at hp
  cases hu:Nat.beq u.w.r 0 with
  | false =>
   rw [hu] at hp;dsimp only at hp
   obtain ⟨h1,h2⟩:=ih (u :: zs) hp
   have hu0:u.w.r≠0:=λ e=>by rw [e,Nat.beq_refl] at hu;simp at hu
   refine ⟨λ a ha ha0 c hc=>?_,λ a ha c hc hne hr=>?_⟩
   . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact absurd ha0 hu0;exact h1 a ha ha0 c (by simp [hc])
   . simp only [List.mem_cons] at ha hc
     rcases ha with rfl|ha<;>rcases hc with rfl|hc
     . exact absurd rfl hne
     . exact Or.inr (h1 c hc (hr.resolve_left hu0) a (by simp))
     . exact Or.inl (h1 a ha (hr.resolve_right hu0) c (by simp))
     . exact h2 a ha c hc hne hr
  | true =>
   rw [hu] at hp;dsimp only at hp
   cases hsr:scan (h u) r with
   | true=>rw [hsr] at hp;simp at hp
   | false =>
    rw [hsr] at hp;dsimp only at hp
    cases hsz:scan (h u) zs with
    | true=>rw [hsz] at hp;simp at hp
    | false =>
     rw [hsz] at hp;dsimp only at hp
     obtain ⟨h1,h2⟩:=ih zs hp
     refine ⟨λ a ha ha0 c hc=>?_,λ a ha c hc hne hr=>?_⟩
     . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact sF0 hsz c hc;exact h1 a ha ha0 c hc
     . simp only [List.mem_cons] at ha hc
       rcases ha with rfl|ha<;>rcases hc with rfl|hc
       . exact absurd rfl hne
       . exact Or.inl (sF0 hsr c hc)
       . exact Or.inr (sF0 hsr a ha)
       . exact h2 a ha c hc hne hr
lemma pNf {h:X->X->Bool} {xs:List X} (hp:pairsN h xs=false) {a c:X} (ha:a∈xs) (hc:c∈xs) (hne:a≠c)
 (hr:a.w.r=0∨c.w.r=0):h a c=false∨h c a=false :=
 (pNa xs [] hp).2 a ha c hc hne hr
def Cod (R:ℕ->ℕ) (v:List W):Prop:=∀w∈v,w.r=0∨w.r=R w.s
def RR (R:ℕ->ℕ):Prop:=∀d a b,R a≠0->R b≠0->¬ Al R d a b
lemma opW_r (d:Bool) (a c:W):(opW d a c).r=0:= by cases d<;>rfl
lemma frz_map_s (v:List W):(frz v).map W.s=v.map W.s:= by
 induction v with
 | nil=>rfl
 | cons w v ih=>change w.s :: (frz v).map W.s=_;rw [ih];rfl
lemma fLn (v:List W):(frz v).length=v.length:= by
 have:=congrArg List.length (frz_map_s v);simpa using this
lemma fMm {v:List W} {w:W} (hw:w∈frz v):∃w0∈v,w=⟨w0.s,w0.a,w0.b,w0.c,3,w0.p,w0.q,w0.sp0,w0.spN⟩:= by
 induction v with
 | nil=>simp [frz] at hw
 | cons u v ih =>
  change w∈(⟨u.s,u.a,u.b,u.c,3,u.p,u.q,u.sp0,u.spN⟩ :: frz v) at hw
  simp only [List.mem_cons] at hw
  rcases hw with rfl|hw
  . exact ⟨u,by simp,rfl⟩
  . obtain ⟨w0,h1,h2⟩:=ih hw;exact ⟨w0,by simp [h1],h2⟩
lemma frz_cnt (v:List W) (j:ℕ):cnt (frz v) j=cnt v j:= by
 induction v with
 | nil=>rfl
 | cons w v ih=>change fl ⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN⟩ j+cnt (frz v) j=_;rw [ih];rfl
lemma frz_rep {v:List W} {S:Finset ℕ} (h:Rep v S):Rep (frz v) S:= by
 refine ⟨?_,?_⟩<;>rw [frz_map_s];exact h.1;exact h.2
lemma frz_wok {P:List ℕ} {v:List W} (h:∀w∈v,WOk P w):∀w∈frz v,WOk P w:= by
 intro w hw;obtain ⟨w0,hw0,rfl⟩:=fMm hw
 have h0:=h w0 hw0;exact ⟨h0.pa,h0.pb,h0.ec,h0.ca,h0.cb⟩
lemma frz_good {l:ℕ} {v:List W} (h:∀w∈v,Good l w.s):∀w∈frz v,Good l w.s:= by
 intro w hw;obtain ⟨w0,hw0,rfl⟩:=fMm hw;exact h w0 hw0
lemma fWs {l:ℕ} {v:List W} (h:∀w∈v,SpOk l w):∀w∈frz v,SpOk l w:= by
 intro w hw;obtain ⟨w0,hw0,rfl⟩:=fMm hw;have h0:=h w0 hw0;exact ⟨h0.ep,h0.eq,h0.es0,h0.esN⟩
lemma max0_le {v:List W} {thr:ℕ} (h:∀w∈v,w.r=0->w.s≤thr):max0 v≤thr:= by
 induction v with
 | nil=>simp [max0]
 | cons w v ih =>
  change (Bool.rec (motive:=λ _=>ℕ) (max0 v) (Bool.rec (motive:=λ _=>ℕ) w.s (max0 v) (Nat.ble w.s (max0 v))) (Nat.beq w.r 0):ℕ)≤thr
  have ih':=ih λ u hu=>h u (by simp [hu])
  cases hr:Nat.beq w.r 0 with
  | false=>exact ih'
  | true =>
   have hw:=h w (by simp) (Nat.eq_of_beq_eq_true hr)
   cases Nat.ble w.s (max0 v)<;>simpa using (by omega:_)
lemma max0_mem_le {v:List W} {w:W} (hw:w∈v) (hr:w.r=0):w.s≤max0 v:= by
 induction v with
 | nil=>simp at hw
 | cons u v ih =>
  change w.s≤Bool.rec (motive:=λ _=>ℕ) (max0 v) (Bool.rec (motive:=λ _=>ℕ) u.s (max0 v) (Nat.ble u.s (max0 v))) (Nat.beq u.r 0)
  simp only [List.mem_cons] at hw
  rcases hw with rfl|hw
  . rw [hr,Nat.beq_refl]
    cases hb:Nat.ble w.s (max0 v)
    . exact le_rfl
    . exact Nat.le_of_ble_eq_true hb
  . have ih':=ih hw
    cases Nat.beq u.r 0
    . exact ih'
    . cases hb:Nat.ble u.s (max0 v)
      . have:max0 v < u.s:= by by_contra hc;rw [Nat.ble_eq_true_of_le (by omega)] at hb;simp at hb
        change w.s≤u.s;omega
      . exact ih'
lemma max0_zero {v:List W} (h:∀w∈v,w.r≠0):max0 v=0 :=
 Nat.eq_zero_of_le_zero (max0_le λ w hw hr=>absurd hr (h w hw))
lemma nodeO_eq (thr:ℕ) (f:ℕ->List W->Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (hv:∀w∈v,SpOk l w) (go:(X->X->Bool)->List X->Bool) :
 nodeO thr f d l m g e n z v go=go (pair (mF n e (midO thr f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))):= by
 rw [← mkX_eq hv];unfold nodeO mF
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma midO_eq {thr:ℕ} {f:ℕ->List W->Bool} {m g e n z:ℕ} {v:List W} {a c:W} {da dc:Bool} {s p q x y:ℕ} (hlt:thr < s) :
 midO thr f m g e n z v a c da dc s p q x y=mid f m g e n z v a c da dc s p q x y:= by
 have hb:Nat.ble s thr=false:=Bool.eq_false_iff.2 λ h=>by have:=Nat.le_of_ble_eq_true h;omega
 unfold midO;rw [hb]
lemma mFmO {thr n e:ℕ} {f:ℕ->List W->Bool} {m g n' z:ℕ} {v:List W} {a c:W} {da dc:Bool} {s p q x y:ℕ}
 (hlt:thr < s) (h:mF n e (midO thr f m g e n' z v) a c da dc s p q x y=false) :
 mF n e (mid f m g e n' z v) a c da dc s p q x y=false:= by
 unfold mF at h ⊢
 cases b1:Nat.ble n e<;>cases b2:Nat.ble (Nat.succ n) e<;>simp only [b1,b2,Bool.cond_false,Bool.cond_true,f0,f1,f2,bR,midO_eq hlt] at h ⊢<;>exact h
lemma fR0 {R0 R1:ℕ->ℕ} {m T:ℕ} (hR1:∀d a b,(R1 a=0∨R1 b=0)->Al R1 d a b) {k t:ℕ} {S:Finset ℕ}
 (hl:Live R0 m T k t S) (hm:NSh m T k t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) :
 Live R1 m T k t S∨∃k0 d a b S1,k=k0+1∧R1 a≠0∧R1 b≠0∧Bi R0 d a b S S1∧Live R0 m T k0 t S1:= by
 induction hl with
 | stop=>exact Or.inl .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ
  have hfr:a^^^m∉C m (Q∪((insert a U:Finset ℕ):Set ℕ)):= by
   intro hg;apply hm k t (by omega) (by omega) (by omega)
   refine hl.steps.widen λ x hx=>?_
   simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
   rcases hx with rfl|hx
   . exact hg
   . exact Or.inl (Or.inr (by simp [hx]))
  have hfU:a^^^m∉U:=λ h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR:R1 (a^^^m)=0:= by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm':NSh m T k t (C m (Q∪((insert (a^^^m) U:Finset ℕ):Set ℕ))):= by
   intro q u hu hq hqt hs
   refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
   rintro x ((hx|hx)|hx)
   . exact Or.inr (Or.inl (Or.inl hx))
   . simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
     rcases hx with rfl|hx
     . exact Or.inl rfl
     . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
   . exact Or.inr (Or.inr hx)
  rcases ih hm' with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal⟩,hl1⟩
  . exact Or.inl (.un h)
  . have nx:x≠a^^^m:=λ e=>hx (e▸hfR)
    have ny:y≠a^^^m:=λ e=>hy (e▸hfR)
    have hmV:a^^^m∈V:= by
     have:a^^^m∈insert x (insert y V):= by rw [← e1];simp
     simp at this;rcases this with h|h|h
     . exact absurd h.symm nx
     . exact absurd h.symm ny
     . exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):= by
     ext z;by_cases hz:z=a^^^m
     . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
     . have:z∈insert (a^^^m) U↔z∈insert x (insert y V):= by rw [e1]
       simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
       exact this
    refine Or.inr ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,hal⟩,?_⟩
    . rw [eU];ext z;simp only [Finset.mem_insert];tauto
    . ext z;simp only [Finset.mem_insert];tauto
    . refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:= by
       rw [Finset.insert_comm,Finset.insert_erase hmV]
      rw [this];exact hl1
 | @bi k t d0 a b U hab hal0 hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ
  have hb0:Bi R0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,hal0⟩
  by_cases hW:R1 a≠0∧R1 b≠0
  . exact Or.inr ⟨k,d0,a,b,_,rfl,hW.1,hW.2,hb0,hl⟩
  have hal:Al R1 d0 a b:=hR1 _ _ _ (by by_contra hc;push Not at hc;exact hW hc)
  have hfr:op d0 a b∉C m (Q∪((insert a (insert b U):Finset ℕ):Set ℕ)):= by
   intro hg;apply hm k t (by omega) (by omega) (by omega)
   refine hl.steps.widen λ x hx=>?_
   simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
   rcases hx with rfl|hx
   . exact hg
   . exact Or.inl (Or.inr (by simp [hx]))
  have hfU:op d0 a b∉U:=λ h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR:R1 (op d0 a b)=0:= by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm':NSh m T k t (C m (Q∪((insert (op d0 a b) U:Finset ℕ):Set ℕ))):= by
   intro q u hu hq hqt hs
   refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
   rintro x ((hx|hx)|hx)
   . exact Or.inr (Or.inl (Or.inl hx))
   . simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
     rcases hx with rfl|hx
     . exact Or.inl rfl
     . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
   . exact Or.inr (Or.inr hx)
  rcases ih hm' with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
  . exact Or.inl (.bi hab hal h)
  . set o:=op d0 a b with ho
    have nx:x≠o:=λ e=>hx (e▸hfR)
    have ny:y≠o:=λ e=>hy (e▸hfR)
    have hmV:o∈V:= by
     have:o∈insert x (insert y V):= by rw [← e1];simp
     simp at this;rcases this with h|h|h
     . exact absurd h.symm nx
     . exact absurd h.symm ny
     . exact h
    have eU:U=insert x (insert y (V.erase o)):= by
     ext z;by_cases hz:z=o
     . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
     . have:z∈insert o U↔z∈insert x (insert y V):= by rw [e1]
       simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
       exact this
    refine Or.inr ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
     ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
    . rw [eU];ext z;simp only [Finset.mem_insert]
      constructor<;>(rintro (h|h|h|h|h)<;>simp only [h,true_or,or_true])
    . ext z;simp only [Finset.mem_insert]
      constructor<;>(rintro (h|h|h|h)<;>simp only [h,true_or,or_true])
    . refine .bi hab hal0 ?_
      have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:= by
       rw [Finset.insert_comm,← ho,Finset.insert_erase hmV]
      rw [this];exact hl1
inductive LGt (R:ℕ->ℕ) (thr m T:ℕ):ℕ->ℕ->Finset ℕ->Prop
 | stop:LGt R thr m T 0 0 {T}
 | un {k t a:ℕ} {U:Finset ℕ}:LGt R thr m T k t (insert (a^^^m) U)->LGt R thr m T (k+1) (t+1) (insert a U)
 | bi {k t:ℕ} {d:Bool} {a b:ℕ} {U:Finset ℕ}:a≠b->((R a=0∨R b=0)∨thr < op d a b) →
  LGt R thr m T k t (insert (op d a b) U)->LGt R thr m T (k+1) t (insert a (insert b U))
lemma LGt.toZ0 {R:ℕ->ℕ} {thr m T k t:ℕ} {S:Finset ℕ} (h:LGt R thr m T k t S):Live Z0 m T k t S:= by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab _ _ ih=>exact .bi hab (al0 _ _ _) ih
lemma LGt.mono {R:ℕ->ℕ} {t1 t2 m T k t:ℕ} {S:Finset ℕ} (h:LGt R t2 m T k t S) (hle:t1≤t2):LGt R t1 m T k t S:= by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi _ _ d _ _ _ hab hg _ ih=>exact .bi (d:=d) hab (hg.imp id λ hh=>by omega) ih
lemma Live.toGt {R:ℕ->ℕ} (hR:RR R) {thr m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):LGt R thr m T k t S:= by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi k t d a b U hab hal _ ih =>
  refine .bi hab (Or.inl ?_) ih
  by_contra hc;push Not at hc;exact hR d a b hc.1 hc.2 hal
lemma Live.toGt0 {R:ℕ->ℕ} {m T k t:ℕ} {S:Finset ℕ} (hl:Live Z0 m T k t S)
 (hm:NSh m T k t (C m S)):LGt R 0 m T k t S:= by
 induction hl with
 | stop=>exact .stop
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  exact .un (ih (hu.min hl hm).2)
 | @bi k t d a b U hab hal hl ih =>
  have hb:Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  have h0:op d a b≠0:=λ e=>hb.fresh hl hm (by rw [e];simp [C])
  exact .bi hab (Or.inr (by omega)) (ih (hb.min hl hm).2)
lemma fGt {R:ℕ->ℕ} (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0)->Al R d a b) {thr m T:ℕ}
 {k t:ℕ} {S:Finset ℕ} (hl:LGt R thr m T k t S)
 (hm:NSh m T k t (C m ({x|R x≠0}∪(S:Set ℕ)))) :
 Live R m T k t S∨∃k0 d a b S1,k=k0+1∧R a≠0∧R b≠0∧thr < op d a b ∧
  Bi Z0 d a b S S1∧LGt R (op d a b) m T k0 t S1:= by
 induction hl with
 | stop=>exact Or.inl .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ
  have hfr:a^^^m∉C m (Q∪((insert a U:Finset ℕ):Set ℕ)):= by
   intro hg;apply hm k t (by omega) (by omega) (by omega)
   refine hl.toZ0.steps.widen λ x hx=>?_
   simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
   rcases hx with rfl|hx
   . exact hg
   . exact Or.inl (Or.inr (by simp [hx]))
  have hfU:a^^^m∉U:=λ h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR:R (a^^^m)=0:= by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm':NSh m T k t (C m (Q∪((insert (a^^^m) U:Finset ℕ):Set ℕ))):= by
   intro q u hu hq hqt hs
   refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
   rintro x ((hx|hx)|hx)
   . exact Or.inr (Or.inl (Or.inl hx))
   . simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
     rcases hx with rfl|hx
     . exact Or.inl rfl
     . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
   . exact Or.inr (Or.inr hx)
  rcases ih hm' with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt,⟨hxy,V,e1,rfl,hal⟩,hl1⟩
  . exact Or.inl (.un h)
  . have nx:x≠a^^^m:=λ e=>hx (e▸hfR)
    have ny:y≠a^^^m:=λ e=>hy (e▸hfR)
    have hmV:a^^^m∈V:= by
     have:a^^^m∈insert x (insert y V):= by rw [← e1];simp
     simp at this;rcases this with h|h|h
     . exact absurd h.symm nx
     . exact absurd h.symm ny
     . exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):= by
     ext z;by_cases hz:z=a^^^m
     . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
     . have:z∈insert (a^^^m) U↔z∈insert x (insert y V):= by rw [e1]
       simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
       exact this
    refine Or.inr ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,hgt,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,hal⟩,?_⟩
    . rw [eU];ext z;simp only [Finset.mem_insert];tauto
    . ext z;simp only [Finset.mem_insert];tauto
    . refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:= by
       rw [Finset.insert_comm,Finset.insert_erase hmV]
      rw [this];exact hl1
 | @bi k t d0 a b U hab hgt0 hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ
  have hb0:Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,al0 _ _ _⟩
  have hfr:op d0 a b∉C m (Q∪((insert a (insert b U):Finset ℕ):Set ℕ)):= by
   intro hg;apply hm k t (by omega) (by omega) (by omega)
   refine hl.toZ0.steps.widen λ x hx=>?_
   simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
   rcases hx with rfl|hx
   . exact hg
   . exact Or.inl (Or.inr (by simp [hx]))
  have hfU:op d0 a b∉U:=λ h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR:R (op d0 a b)=0:= by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm':NSh m T k t (C m (Q∪((insert (op d0 a b) U:Finset ℕ):Set ℕ))):= by
   intro q u hu hq hqt hs
   refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
   rintro x ((hx|hx)|hx)
   . exact Or.inr (Or.inl (Or.inl hx))
   . simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
     rcases hx with rfl|hx
     . exact Or.inl rfl
     . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
   . exact Or.inr (Or.inr hx)
  by_cases hW:R a≠0∧R b≠0
  . have hlt0:thr < op d0 a b:=hgt0.resolve_left (by push Not;exact hW)
    rcases ih hm' with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    . exact Or.inr ⟨k,d0,a,b,_,rfl,hW.1,hW.2,hlt0,hb0,h.toGt hR⟩
    . have hne_o:op d x y≠op d0 a b:= by
       intro e
       have hb1:Bi Z0 d x y (insert (op d0 a b) U) (insert (op d x y) V):=⟨hxy,V,e1,rfl,hal'⟩
       exact hb1.fresh hl1.toZ0 (hm'.mono (CMn Set.subset_union_right)) (sC _ _ (by rw [e];simp))
      rcases lt_or_gt_of_ne hne_o with hlt|hgt
      . set o:=op d0 a b with ho
        have nx:x≠o:=λ e=>hx (e▸hfR)
        have ny:y≠o:=λ e=>hy (e▸hfR)
        have hmV:o∈V:= by
         have:o∈insert x (insert y V):= by rw [← e1];simp
         simp at this;rcases this with h|h|h
         . exact absurd h.symm nx
         . exact absurd h.symm ny
         . exact h
        have eU:U=insert x (insert y (V.erase o)):= by
         ext z;by_cases hz:z=o
         . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
         . have:z∈insert o U↔z∈insert x (insert y V):= by rw [e1]
           simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
           exact this
        refine Or.inr ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
         ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
        . rw [eU];ext z;simp only [Finset.mem_insert]
          constructor<;>(rintro (h|h|h|h|h)<;>simp only [h,true_or,or_true])
        . ext z;simp only [Finset.mem_insert]
          constructor<;>(rintro (h|h|h|h)<;>simp only [h,true_or,or_true])
        . refine .bi (d:=d0) hab (Or.inr hlt) ?_
          have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:= by
           rw [Finset.insert_comm,← ho,Finset.insert_erase hmV]
          rw [this];exact hl1
      . refine Or.inr ⟨k0+1,d0,a,b,insert (op d0 a b) U,rfl,hW.1,hW.2,hlt0,hb0,?_⟩
        rw [e1]
        exact .bi (d:=d) hxy (Or.inr hgt) (hl1.mono (le_of_lt hgt))
  . have hW':R a=0∨R b=0:= by by_contra hc;push Not at hc;exact hW hc
    have hal:Al R d0 a b:=hR2 _ _ _ hW'
    rcases ih hm' with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    . exact Or.inl (.bi hab hal h)
    . set o:=op d0 a b with ho
      have nx:x≠o:=λ e=>hx (e▸hfR)
      have ny:y≠o:=λ e=>hy (e▸hfR)
      have hmV:o∈V:= by
       have:o∈insert x (insert y V):= by rw [← e1];simp
       simp at this;rcases this with h|h|h
       . exact absurd h.symm nx
       . exact absurd h.symm ny
       . exact h
      have eU:U=insert x (insert y (V.erase o)):= by
       ext z;by_cases hz:z=o
       . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
       . have:z∈insert o U↔z∈insert x (insert y V):= by rw [e1]
         simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
         exact this
      refine Or.inr ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
       ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
      . rw [eU];ext z;simp only [Finset.mem_insert]
        constructor<;>(rintro (h|h|h|h|h)<;>simp only [h,true_or,or_true])
      . ext z;simp only [Finset.mem_insert]
        constructor<;>(rintro (h|h|h|h)<;>simp only [h,true_or,or_true])
      . refine .bi (d:=d0) hab (Or.inl hW') ?_
        have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:= by
         rw [Finset.insert_comm,← ho,Finset.insert_erase hmV]
        rw [this];exact hl1
lemma fRb {R0 R1:ℕ->ℕ} {m T:ℕ} (hR1:∀d a b,(R1 a=0∨R1 b=0)->Al R1 d a b)
 {k t:ℕ} {d0:Bool} {a b:ℕ} {S S1:Finset ℕ}
 (hba:R1 a=0∨R1 b=0) (hb:Bi R0 d0 a b S S1) (hl:Live R0 m T k t S1)
 (hm:NSh m T (k+1) t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) :
 Live R1 m T k t S1∨∃k0 d x y S',k+1=k0+1∧R1 x≠0∧R1 y≠0∧Bi R0 d x y S S'∧Live R0 m T k0 t S':= by
 obtain ⟨hab,U,rfl,rfl,hal0⟩:=hb
 set Q:Set ℕ:={x|R1 x≠0} with hQ
 have hfr:op d0 a b∉C m (Q∪((insert a (insert b U):Finset ℕ):Set ℕ)):= by
  intro hg;apply hm k t (by omega) (by omega) (by omega)
  refine hl.steps.widen λ x hx=>?_
  simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
  rcases hx with rfl|hx
  . exact hg
  . exact Or.inl (Or.inr (by simp [hx]))
 have hfU:op d0 a b∉U:=λ h=>hfr (Or.inl (Or.inr (by simp [h])))
 have hfR:R1 (op d0 a b)=0:= by by_contra h;exact hfr (Or.inl (Or.inl h))
 have hm':NSh m T k t (C m (Q∪((insert (op d0 a b) U:Finset ℕ):Set ℕ))):= by
  intro q u hu hq hqt hs
  refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
  rintro x ((hx|hx)|hx)
  . exact Or.inr (Or.inl (Or.inl hx))
  . simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
    rcases hx with rfl|hx
    . exact Or.inl rfl
    . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
  . exact Or.inr (Or.inr hx)
 rcases fR0 hR1 hl hm' with h|⟨k0,d,x,y,S2,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
 . exact Or.inl h
 . set o:=op d0 a b with ho
   have nx:x≠o:=λ e=>hx (e▸hfR)
   have ny:y≠o:=λ e=>hy (e▸hfR)
   have hmV:o∈V:= by
    have:o∈insert x (insert y V):= by rw [← e1];simp
    simp at this;rcases this with h|h|h
    . exact absurd h.symm nx
    . exact absurd h.symm ny
    . exact h
   have eU:U=insert x (insert y (V.erase o)):= by
    ext z;by_cases hz:z=o
    . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
    . have:z∈insert o U↔z∈insert x (insert y V):= by rw [e1]
      simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
      exact this
   refine Or.inr ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
    ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
   . rw [eU];ext z;simp only [Finset.mem_insert]
     constructor<;>(rintro (h|h|h|h|h)<;>simp only [h,true_or,or_true])
   . ext z;simp only [Finset.mem_insert]
     constructor<;>(rintro (h|h|h|h)<;>simp only [h,true_or,or_true])
   . refine .bi hab hal0 ?_
     have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:= by
      rw [Finset.insert_comm,← ho,Finset.insert_erase hmV]
     rw [this];exact hl1
lemma cUB {R0:ℕ->ℕ} {m T a k t:ℕ} {d':Bool} {x y:ℕ} {S S1 S2:Finset ℕ}
 (hu:Un m a S S1) (hfS:a^^^m∉S) (nx:x≠a^^^m) (ny:y≠a^^^m)
 (hb:Bi R0 d' x y S1 S2) (hl:Live R0 m T k t S2) :
 ∃S',Bi R0 d' x y S S'∧Live R0 m T (k+1) (t+1) S':= by
 obtain ⟨U,eS,eS1⟩:=hu
 obtain ⟨hxy,V,e1,e2,hal'⟩:=hb
 have hfU:a^^^m∉U:=λ h=>hfS (by rw [eS];simp [h])
 have hmV:a^^^m∈V:= by
  have:a^^^m∈insert x (insert y V):= by rw [← e1,eS1];simp
  simp at this;rcases this with h|h|h
  . exact absurd h.symm nx
  . exact absurd h.symm ny
  . exact h
 have eU:U=insert x (insert y (V.erase (a^^^m))):= by
  ext z;by_cases hz:z=a^^^m
  . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
  . have:z∈insert (a^^^m) U↔z∈insert x (insert y V):= by rw [← eS1,e1]
    simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
    exact this
 refine ⟨insert a (insert (op d' x y) (V.erase (a^^^m))),
  ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,hal'⟩,?_⟩
 . rw [eS,eU];ext z;simp only [Finset.mem_insert];tauto
 . ext z;simp only [Finset.mem_insert];tauto
 . refine .un ?_
   have:insert (a^^^m) (insert (op d' x y) (V.erase (a^^^m)))=insert (op d' x y) V:= by
    rw [Finset.insert_comm,Finset.insert_erase hmV]
   rw [this,← e2];exact hl
lemma StOk.frz {k z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k z v S):StOk P T l k z (frz v) S:= by
 obtain ⟨b,h1,h2,h3⟩:=hs.bud
 refine ⟨frz_rep hs.rep,frz_wok hs.wok,frz_good hs.good,fWs hs.spok,b,h1,h2,?_⟩
 rw [h3];exact pCg λ j _=>by rw [frz_cnt]
lemma mvf (F:ℕ->ℕ->ℕ->List W->Bool) (l m g k t z:ℕ) (v:List W) (y:ℕ) (h:mv F l m g k t z v y=false) :
 node (F (k-1) t) (pos' t) l m g (k-t-y) v.length z v pairsN=false ∧
 ∀s,t=s+1->ntC (pos' s) l (λ q z v=>tst (pos' s) l (k-s) v (λ y =>
  bif node (F (k-2) s) (pos' s) l m g (k-1-s-y) v.length z v (pairsP q) then true
  else prd s (λ s=>ntC (pos' s) l (λ q' z v=>tst (pos' s) l (k-1-s) v (λ y =>
   node (F (k-3) s) (pos' s) l m g (k-2-s-y) v.length z v (pairsQ q q')))
   m g (k-1-s-y) v.length z (q+1) v))) m g (k-s-y) v.length z 0 (frz v)=false:= by
 change (Bool.rec (motive:=λ _=>Bool) (prd t (λ s=>(λ v'=>ntC (pos s) l (λ q z v=>tst (pos s) l (k-s) v (λ y =>
  (Bool.rec (motive:=λ _=>Bool) (prd s (λ s=>ntC (pos s) l (λ q' z v=>tst (pos s) l (k-1-s) v (λ y =>
   node (F (k-3) s) (pos s) l m g (k-2-s-y) v.length z v (pairsQ q q')))
   m g (k-1-s-y) v.length z (q+1) v)) true
   (node (F (k-2) s) (pos s) l m g (k-1-s-y) v.length z v (pairsP q)):Bool))) m g (k-s-y) v.length z 0 v')
  (frz v))) true
  (node (F (k-1) t) (pos t) l m g (k-t-y) v.length z v pairsN):Bool)=false at h
 simp only [bR,pEq] at h
 cases h1:node (F (k-1) t) (pos' t) l m g (k-t-y) v.length z v pairsN with
 | true=>rw [h1] at h;simp at h
 | false =>
  rw [h1,Bool.cond_false] at h
  refine ⟨rfl,?_⟩
  rintro s rfl
  dsimp only [prd] at h
  cases hp:pos' s<;>simp only [hp,cond_true,cond_false] at h ⊢<;>exact h
lemma NK.sizeB {m T k k' t:ℕ} {S S1:Finset ℕ} {d:Bool} {a b n y:ℕ} (hn:S.card=n) (hm:Min R m T (k'+1) t S) (hk:k'+1≤k)
 (hb:Bi R d a b S S1) (hl:Live R m T k' t S1) (hy:y=0∨(y=1∧n+t=k∧NK R m T (k'+1) t S)):S1.card≤k-t-y:= by
 have hs:=(hb.min hl hm.2).size.1
 rcases hy with rfl|⟨rfl,h1,h2⟩
 . omega
 . have:=h2.1 d a b S1 k' rfl hb hl;omega
lemma NK.sizeU {m T k k' t:ℕ} {S S1:Finset ℕ} {a n y:ℕ} (hn:S.card=n) (hm:Min R m T (k'+1) (t+1) S) (hk:k'+1≤k)
 (hb:Un m a S S1) (hl:Live R m T k' t S1) (hy:y=0∨(y=1∧n+(t+1)=k∧NK R m T (k'+1) (t+1) S)):S1.card≤k-t-y:= by
 have hs:=(hb.min hl hm.2).size.1
 rcases hy with rfl|⟨rfl,h1,h2⟩
 . omega
 . have:=h2.2 a S1 k' t rfl rfl hb hl;omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nB {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
 {go:(OD.X->OD.X->Bool)->List OD.X->Bool}
 (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' x y S S') (hl:Live R m T k' t S')
 (hgo:∀h xs,go h xs=false->∀a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (mkx d l (wst d l v)) →
  h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false∨h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
 (hp:node f d l m g e n z v go=false):∃z' r,f z' r=false∧StOk P T l k z' r S'∧∀w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:= by
 rw [node_eq _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h|h
 . obtain ⟨z',r,h1,h2,h3⟩:=gSd X hs hm hk hd hn hSe hb hl ha hc h
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWs2],by rw [e,opW_r]⟩) id⟩
 . obtain ⟨z',r,h1,h2,h3⟩:=gSd X hs hm hk hd hn hSe hb.symm hl hc ha h
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWs2,opC],by rw [e,opW_r]⟩) id⟩
lemma gSO {thr:ℕ} {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
 (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v)
 (hlt:thr < (opW d' a c).s)
 (hp:pair (mF n e (midO thr f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false) :
 ∃z' r,f z' r=false∧StOk P T l k z' r S'∧∀w∈r,w=opW d' a c∨w∈v:= by
 exact gSm X hs hm hk hd hn hSe hb hl ha hc (mFmO hlt (pF0 (hs.spok a ha) (hs.spok c hc) hp d'))
lemma nOb {thr:ℕ} {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
 {go:(OD.X->OD.X->Bool)->List OD.X->Bool}
 (hs:StOk P T l (k+1) z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' x y S S') (hl:Live R m T k' t S') (hlt:thr < op d' x y)
 (hgo:∀h xs,go h xs=false->∀a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (mkx d l (wst d l v)) →
  h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false∨h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
 (hp:nodeO thr f d l m g e n z v go=false):∃z' r,f z' r=false∧StOk P T l k z' r S'∧∀w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:= by
 rw [nodeO_eq _ _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h|h
 . obtain ⟨z',r,h1,h2,h3⟩:=gSO X hs hm hk hd hn hSe hb hl ha hc (by rw [oWs2];exact hlt) h
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWs2],by rw [e,opW_r]⟩) id⟩
 . obtain ⟨z',r,h1,h2,h3⟩:=gSO X hs hm hk hd hn hSe hb.symm hl hc ha (by rw [oWs2,opC];exact hlt) h
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWs2,opC],by rw [e,opW_r]⟩) id⟩
lemma mvs {R:ℕ->ℕ} (hR:RR R) {F:ℕ->ℕ->ℕ->List W->Bool}
 (hF:∀{R':ℕ->ℕ},RR R'->∀(k t z:ℕ) (v:List W) (S:Finset ℕ),F k t z v=false->StOk P T l k z v S->Cod R' v->∀k'≤k,¬ Min R' m T k' t S)
 {k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k z v S) (hcod:Cod R v) (hlen:2≤v.length)
 (h:mv F l m g k t z v y=false):∀k'≤k,Min R m T k' t S->(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S))->False:= by
 intro k' hk hm hy
 obtain ⟨hA,hN⟩:=mvf F l m g k t z v y h
 have hcard:=hs.rep.card
 have codB:∀{R':ℕ->ℕ} {v r:List W} {o:ℕ},Cod R' v->(∀w∈r,(w.s=o∧w.r=0)∨w∈v)->Cod R' r:= by
  intro R' v r o hv hr w hw
  rcases hr w hw with ⟨_,h⟩|h
  . exact Or.inl h
  . exact hv w h
 have codU:∀{R':ℕ->ℕ} {v r:List W} {a:W},Cod R' v->(∀w∈r,w=notW l m a∨w∈v)->Cod R' r:= by
  intro R' v r o hv hr w hw
  rcases hr w hw with h|h
  . exact Or.inl (by rw [h];rfl)
  . exact hv w h
 have hnoBi:∀{k0:ℕ} {d:Bool} {a b:ℕ} {S1:Finset ℕ},k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->False:= by
  intro k0 d a b S1 hk' hb hl
  subst hk'
  obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
  obtain ⟨z',r,hf,hst,hmem⟩:=nB X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (λ h xs hp a c ha hc hax hcy hxs=>by
   subst hxs
   refine pNf hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
   . intro e
     have:a.s=c.s:=congrArg OD.X.s e
     exact hb.1 (by rw [← hax,← hcy,this])
   . by_contra hc'
     push Not at hc'
     obtain ⟨_,U,_,_,hal⟩:=hb
     have h1:a.r=R a.s:=(hcod a ha).resolve_left hc'.1
     have h2:c.r=R c.s:=(hcod c hc).resolve_left hc'.2
     have g1:a.r≠0:=hc'.1
     have g2:c.r≠0:=hc'.2
     rw [← hax,← hcy] at hal
     exact hR _ _ _ (by rw [← h1];exact g1) (by rw [← h2];exact g2) hal) hA
  exact hF hR _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
 classical
 let R1:ℕ->ℕ:=λ x=>if x∈S then 3 else 0
 have hR1:RR R1:= by
  intro d' x y hx hy hal
  have hx':x∈S:= by by_contra h';simp [R1,h'] at hx
  have hy':y∈S:= by by_contra h';simp [R1,h'] at hy
  simp only [Al,R1,if_pos hx',if_pos hy'] at hal
  cases d'<;>simp at hal
 have hR1_2:∀d' x y,(R1 x=0∨R1 y=0)->Al R1 d' x y:= by
  intro d' x y hxy;unfold Al;rcases hxy with h|h<;>rw [h]<;>cases d'<;>simp
 have hcodF:Cod R1 (frz v):= by
  intro w hw;right;obtain ⟨w0,hw0,rfl⟩:=fMm hw
  have hws:w0.s∈S:=hs.rep.mem.2 ⟨w0,hw0,rfl⟩
  simp [R1,hws]
 rcases fMv k' t S hm (by omega) with
  ⟨k0,d,a,b,S1,rfl,hb,hl⟩|⟨k0,t0,a,d,c,S1,S2,rfl,rfl,hu,hb,hl⟩ |
  ⟨k0,t0,a,a',d,S1,S2,S3,rfl,rfl,hu,hne,hu',hb,hl⟩
 . exact hnoBi rfl hb hl
 . obtain ⟨k,rfl⟩:∃j,k=j+2:=⟨k-2,by omega⟩
   have hl1:=hb.live hl
   have hfS:a^^^m∉S:=λ h=>hu.fresh hl1 hm.2 (sC _ _ (by simpa using h))
   have hmW1:NSh m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S1:Set ℕ))):= by
    intro q u hu' hq hqt hsol
    refine hm.2 (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (sC _ _ (by simpa using hu.sub.1)) (hsol.widen ?_))
    rintro x ((hx|hx)|hx)
    . have hxS:x∈S:= by by_contra h';simp [R1,h'] at hx
      exact Or.inr (Or.inl hxS)
    . have hsub:=hu.sub.2 hx;simp only [Finset.mem_insert] at hsub
      rcases hsub with rfl|hsub
      . exact Or.inl rfl
      . exact Or.inr (Or.inl hsub)
    . exact Or.inr (Or.inr hx)
   have hba:R1 (a^^^m)=0∨R1 c=0:=Or.inl (by simp [R1,hfS])
   rcases fRb hR1_2 hba hb hl hmW1 with hl'|⟨k1,d',x,y,S1',hk1,hx,hy',hb1,hl1'⟩
   . have hb1:Bi R1 d (a^^^m) c S1 S2:= by
      obtain ⟨hab,U,e1,e2,_⟩:=hb
      exact ⟨hab,U,e1,e2,hR1_2 _ _ _ (Or.inl (by simp [R1,hfS]))⟩
     have hsF:=hs.frz
     obtain ⟨wa,hwa,rfl⟩:=hsF.rep.mem.1 hu.sub.1
     have h2:=hN t0 rfl
     obtain ⟨z1,r1,hf1,hst1,hmem1⟩:=nCs X (k:=k+1) hsF hm (by omega) (fLn v).symm (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) h2
     have hm1:Min R1 m T (k0+1) t0 S1:=⟨hb1.live hl',(hu.min hl1 hm.2).2⟩
     obtain ⟨y1,hF1,hy1⟩:=tsS X hst1 hm1 (by omega)
     have hf1:=(hF1 _).symm.trans hf1
     beta_reduce at hf1
     rw [Bool.cond_eq_ite] at hf1
     split_ifs at hf1 with hf2
     rw [Bool.not_eq_true] at hf2
     obtain ⟨z',r,hf,hst,hmem⟩:=nB X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb1 hl' hy1) hb1 hl' (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact Or.inl (pPf (by rw [List.map_map];simpa [Function.comp_def,mkx] using hst1.rep.1) hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (λ e=>hb1.1 (by rw [← hcy,← e];rfl)))) hf2
     exact hF hR1 _ _ _ _ _ hf hst (codB (codU hcodF hmem1) hmem) k0 (by simpa using hk) (hb1.min hl' hm1.2)
   . have hxS:x∈S:= by by_contra h';simp [R1,h'] at hx
     have hyS:y∈S:= by by_contra h';simp [R1,h'] at hy'
     obtain ⟨S',hbC,hlC⟩:=cUB hu hfS (λ e=>hfS (e▸hxS)) (λ e=>hfS (e▸hyS)) hb1 hl1'
     exact hnoBi (by omega) hbC hlC
 . obtain ⟨k,rfl⟩:∃j,k=j+3:=⟨k-3,by omega⟩
   have hl1:=hb.live hl
   have hl2:=hu'.live hl1
   have hfS:a^^^m∉S:=λ h=>hu.fresh hl2 hm.2 (sC _ _ (by simpa using h))
   have hfS1:a'^^^m∉S1:=λ h=>hu'.fresh hl1 (hu.min hl2 hm.2).2 (sC _ _ (by simpa using h))
   have hfS':a'^^^m∉S:= by
    intro hmem
    have hne_a:a'^^^m≠a:= by
     intro eq;apply hne
     have:=congrArg (·^^^m) eq
     rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at this
     exact this
    obtain ⟨U,eS,eS1⟩:=hu
    rw [eS,Finset.mem_insert] at hmem
    rcases hmem with h1|h1
    . exact hne_a h1
    . exact hfS1 (by rw [eS1];simp [h1])
   have hmW2:NSh m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S2:Set ℕ))):= by
    intro q u hu1 hq hqt hsol
    refine hm.2 (q+2) (u+2) (by omega) (by omega) (by omega)
     (.un (a:=a) (sC _ _ (by simpa using hu.sub.1))
      (.un (a:=a') (by
       have h1:=hu.sub.2 hu'.sub.1;simp only [Finset.mem_insert] at h1
       rcases h1 with rfl|h1
       . exact Or.inl rfl
       . exact Or.inr (sC _ _ (by simpa using h1))) (hsol.widen ?_)))
    rintro x ((hx|hx)|hx)
    . have hxS:x∈S:= by by_contra h';simp [R1,h'] at hx
      exact Or.inr (Or.inr (Or.inl hxS))
    . have hsub2:=hu'.sub.2 hx;simp only [Finset.mem_insert] at hsub2
      rcases hsub2 with rfl|hsub2
      . exact Or.inl rfl
      . have hsub1:=hu.sub.2 hsub2;simp only [Finset.mem_insert] at hsub1
        rcases hsub1 with rfl|hsub1
        . exact Or.inr (Or.inl rfl)
        . exact Or.inr (Or.inr (Or.inl hsub1))
    . exact Or.inr (Or.inr (Or.inr hx))
   have hba:R1 (a^^^m)=0∨R1 (a'^^^m)=0:=Or.inl (by simp [R1,hfS])
   rcases fRb hR1_2 hba hb hl hmW2 with hl'|⟨k1,d',x,y,S2',hk1,hx,hy',hb2,hl2'⟩
   . have hb1:Bi R1 d (a^^^m) (a'^^^m) S2 S3:= by
      obtain ⟨hab,U,e1,e2,_⟩:=hb
      exact ⟨hab,U,e1,e2,hR1_2 _ _ _ (Or.inl (by simp [R1,hfS]))⟩
     have hsF:=hs.frz
     obtain ⟨wa,hwa,rfl⟩:=hsF.rep.mem.1 hu.sub.1
     have h2:=hN (t0+1) rfl
     obtain ⟨z1,r1,hf1,hst1,hmem1⟩:=nCs X (k:=k+2) hsF hm (by omega) (fLn v).symm (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) h2
     have hm1:Min R1 m T (k0+2) (t0+1) S1:=⟨hu'.live (hb1.live hl'),(hu.min hl2 hm.2).2⟩
     obtain ⟨y1,hF1,hy1⟩:=tsS X hst1 hm1 (by omega)
     have hf1:=(hF1 _).symm.trans hf1
     beta_reduce at hf1
     rw [Bool.cond_eq_ite] at hf1
     split_ifs at hf1 with hf2
     obtain ⟨wa',hwa',rfl⟩:=hst1.rep.mem.1 hu'.sub.1
     obtain ⟨z2,r2,hf3,hst2,hmem2⟩:=nCs X (k:=k+1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' (hb1.live hl') hy1) hu' (hb1.live hl') hwa' (by omega) hf1
     have hm2:Min R1 m T (k0+1) t0 S2:=⟨hb1.live hl',(hu'.min (hb1.live hl') hm1.2).2⟩
     obtain ⟨y2,hF3,hy2⟩:=tsS X hst2 hm2 (by omega)
     have hf3:=(hF3 _).symm.trans hf3
     beta_reduce at hf3
     obtain ⟨z',r,hf,hst,hmem⟩:=nB X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb1 hl' hy2) hb1 hl' (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact Or.inl (pQf (by rw [List.map_map];simpa [Function.comp_def,mkx] using hst2.rep.1) hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
     exact hF hR1 _ _ _ _ _ hf hst (codB (codU (codU hcodF hmem1) hmem2) hmem) k0 (by simpa using hk) (hb1.min hl' hm2.2)
   . have hxS:x∈S:= by by_contra h';simp [R1,h'] at hx
     have hyS:y∈S:= by by_contra h';simp [R1,h'] at hy'
     obtain ⟨S1',hb1',hl1'⟩:=cUB hu' hfS1 (λ e=>hfS' (e▸hxS)) (λ e=>hfS' (e▸hyS)) hb2 hl2'
     obtain ⟨S',hbC,hlC⟩:=cUB hu hfS (λ e=>hfS (e▸hxS)) (λ e=>hfS (e▸hyS)) hb1' hl1'
     exact hnoBi (by omega) hbC hlC
theorem ls0:∀(fuel:ℕ) {R:ℕ->ℕ},RR R->∀(k t z:ℕ) (v:List W) (S:Finset ℕ),look l m g fuel k t z v=false->StOk P T l k z v S->Cod R v →
 ∀k'≤k,¬ Min R m T k' t S:= by
 intro fuel
 induction fuel with
 | zero=>intro R _ k t z v S h;simp [look] at h
 | succ fuel ih =>
  intro R hR k t z v S h hs hcod k' hk hm
  change (Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (k+1-t) v (λ y=>mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1):Bool)=false at h
  rw [bR,pEq] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,cond_false] at h
   have hlen:2≤v.length:= by
    by_contra hc
    rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   obtain ⟨y,hFy,hyk⟩:=tsS X hs hm hk
   have hy:=(hFy _).symm.trans h
   beta_reduce at hy
   exact mvs X hR (λ hR'=>ih hR') hs hcod hlen hy k' hk hm hyk
end sound
lemma Live.W {m T k t:ℕ} {S:Finset ℕ} {Q:Set ℕ} (hl:Live R m T k t S) (hQ:(S:Set ℕ)⊆Q):Sol Z0 m T k Q:=hl.sol.mono le_rfl hQ
lemma Min.Z {m T k t:ℕ} {S:Finset ℕ} (h:Min R m T k t S):Min Z0 m T k t S:=⟨h.1.rel λ d a b _=>al0 d a b,h.2⟩
lemma NK.toR {m T k t:ℕ} {S:Finset ℕ} (h:NK Z0 m T k t S):NK R m T k t S :=
 ⟨λ d a b S1 k0 e hb hl=>h.1 d a b S1 k0 e (hb.rel λ d a b _=>al0 d a b) (hl.rel λ d a b _=>al0 d a b),
  λ a S1 k0 t0 e e' hu hl=>h.2 a S1 k0 t0 e e' hu (hl.rel λ d a b _=>al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma oSd {R:ℕ->ℕ} (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0)->Al R d a b) {K:ℕ} {f:ℕ->ℕ->ℕ->List W->Bool}
 (hF:∀(k t z:ℕ) (v:List W) (S:Finset ℕ),f k t z v=false->StOk P T l k z v S->(∀w∈v,w.r=R w.s) →
  ∀k'≤k,LGt R (max0 v) m T k' t S->NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))->False)
 {k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k z v S) (hcod:∀w∈v,w.r=R w.s) (hlen:2≤v.length)
 {k':ℕ} (hk:k'≤k) (hl:LGt R (max0 v) m T k' t S) (hmW:NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ))))
 (hy:y=0∨(y=1∧v.length+t=k∧NK Z0 m T k' t S))
 (h2:mv (look l m g K) l m g k t z v y=false)
 (h1:∀(k0:ℕ) (d:Bool) (a b:ℕ) (S1:Finset ℕ),k'=k0+1->R a≠0->R b≠0->max0 v < op d a b →
  Bi Z0 d a b S S1->Live Z0 m T k0 t S1 →
  ∃z' r,f (k-1) t z' r=false∧StOk P T l (k-1) z' r S1∧∀w∈r,(w.s=op d a b∧w.r=0)∨w∈v):False:= by
 have hmin:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (CMn Set.subset_union_right)⟩
 rcases fGt hR hR2 hl hmW with hlR|⟨k0,d,a,b,S1,rfl,ha,hb',hlt,hb,hl1⟩
 . exact mvs X hR (λ hR'=>ls0 X K hR') hs (λ w hw=>Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR,hmin.2⟩ (hy.imp id λ ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 . obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
   obtain ⟨z',r,hf,hst,hmem⟩:=h1 k0 d a b S1 rfl ha hb' hlt hb hl1.toZ0
   have hfr:R (op d a b)=0:= by
    by_contra hne
    refine hmW k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen λ x hx=>?_)
    have hx':=hb.sub.2.2 hx
    simp only [Finset.mem_insert] at hx'
    rcases hx' with rfl|hx'
    . exact Or.inl (Or.inl hne)
    . exact Or.inl (Or.inr hx')
   have hmaxr:max0 r≤op d a b:=max0_le λ w hw hr0=>by
    rcases hmem w hw with ⟨e1,_⟩|hwv
    . omega
    . have hle:w.s≤max0 v:=max0_mem_le hwv hr0
      omega
   refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) (hl1.mono hmaxr) ?_
   . intro w hw
     rcases hmem w hw with ⟨e1,e2⟩|h
     . rw [e1,e2,hfr]
     . exact hcod w h
   . intro q u hu' hq hqt hs'
     refine hmW (q+1) u hu' (by omega) (by omega) (.bi (d:=d) (a:=a) (b:=b) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (hs'.widen ?_))
     rintro x ((hx|hx)|hx)
     . exact Or.inr (Or.inl (Or.inl hx))
     . have hx':=hb.sub.2.2 hx
       simp only [Finset.mem_insert] at hx'
       rcases hx' with rfl|hx'
       . exact Or.inl rfl
       . exact Or.inr (Or.inl (Or.inr hx'))
     . exact Or.inr (Or.inr hx)
lemma or_false' {a b:Bool} (h:(Bool.rec (motive:=λ _=>Bool) b true a:Bool)=false):a=false∧b=false:= by
 clear X
 cases a<;>simp_all
theorem l1s {R:ℕ->ℕ} (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0)->Al R d a b) {K:ℕ}:∀(fuel k t z:ℕ) (v:List W) (S:Finset ℕ),
 lk1 l m g K fuel k t z v=false->StOk P T l k z v S->(∀w∈v,w.r=R w.s) →
  ∀k'≤k,LGt R (max0 v) m T k' t S->NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))->False:= by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;simp [lk1] at h
 | succ fuel ih =>
  intro k t z v S h hs hcod k' hk hl hmW
  change (Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (k+1-t) v (λ y=>Bool.rec (motive:=λ _=>Bool) (mv (look l m g K) l m g k t z v y) true
   (nodeO (max0 v) (lk1 l m g K fuel (k-1) t) (pos t) l m g (k-t-y) v.length z v pairsS))) true (Nat.ble v.length 1):Bool)=false at h
  rw [bR,pEq] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,cond_false] at h
   have hlen:2≤v.length:= by
    by_contra hc
    rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   have hmin:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (CMn Set.subset_union_right)⟩
   obtain ⟨y,hFy,hyk⟩:=tsS X hs hmin hk
   have hy:=(hFy _).symm.trans h
   beta_reduce at hy
   obtain ⟨hy1,hy2⟩:=or_false' X hy
   refine oSd X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 λ k0 d a b S1 hk' ha hb' hlt hb hl1=>?_
   subst hk'
   obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
   have hcard:=hs.rep.card
   exact nOb X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hyk) hb hl1 hlt (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs
    have har:wa.r≠0:= by rw [hcod wa hwa,hax];exact ha
    have hcr:wc.r≠0:= by rw [hcod wc hwc,hcy];exact hb'
    exact pAny hp (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwc) hcr) (λ e=>hb.1 (by rw [← hax,← hcy];exact congrArg OD.X.s e))) hy1
end sound
def rawP:List ℕ:=[0x1fff0383ffe01c01ffc00188000001803e0200f1026140a402900b8819081900d4481c800000000000000007131c4c7134b132c4d7c4c2e2e99817116276276ac4c010ebffe1afff4000d00000007ffa00060007ffb6fffaaaaaaaaaaaaaaaa,0x7ffc0001fff000018000001c01c001ffc200003082241108a081492050214685040a290a2850890a3000000000000000008ad22b5cad04ad5ab406b562412e9712715b15b2a2b41c608000c20005ffec0001fff0002fff6fff00036fffcccccccccccccccc,0x1fff00007ffc0001fff4003ffec01c0001ffd8000301384a92614a92b504aba2a88aa495c815c8aec195a000000000000000010ce73388ce16ce133857394089cf3207219c19e60339c06e0000d80005ffe17ffc0000002fff0fff7ff86000f0f0f0f0f0f0f0f0,0x7ffc00000007ffdfff40000038000001ddffc0000000554008c234a7104c20134c4d3134826102671330c26400000000000000001d7645d917617765dd919d804e2f3242772ee2ec405d9dd000000dafff000017ffdfff7ff80000fff7ffb0000ff00ff00ff00ff00,0x7ffdfff7ffd00000000000003bffeddc000000000000665aaf0c00382070405c7071c1c70b8e1b881c40038800000000000000001e7879e1e78587861e061e008ecfc377444f04f0009e1dd6ebffe00000000017ffdfff7ffafff600000000000ffff0000ffff0000,0x7ffdfff7ffd7ffdfff5fff5b80000000000000000000775b2ff036bfc17f831f807e01f803f003f01f8003f000000000000000001f807e01f805f807e017e016e0f000040070070000e01dd6ebffedafff5ffec00000000000000000000000000ffffffff00000000]
def xw (e:ℕ×ℕ):ℕ:=rawP.getD e.1 0|||rawP.getD e.2 0
def rawL (E:List (ℕ×ℕ)):List ℕ:=rawP++E.map xw
def six:List (ℕ×ℕ):=[]
def rawG:List ℕ:=rawL six
def FPM:ℕ:=2^64-1
def FULL:ℕ:=2^NN-1
def TG:ℕ:=0x1fff7ffdfff5fff7ffd7ffd6eefffb77777ff7ff6affddd6ebffedafff5ffed7ffdfff7ffafff6fff7ffb6ffffeeaeac8fec8e888
def kmG0:Array Nat:=#[0x0,0x7131c4c7134b132c4d7ffc2e2fff817117ff6276ac4c010ebffe1afff4098d02900a47ffa06460647ffb6fffaaaaaaaaaaaaaaaa,0x8ad22b5fff04ad7ffc06b562412e9712715b7ff2a2b41c608904c22825ffec1409fff1412fff6fff14236fffcccccccccccccccc,0x0,0x10ce7ffc8ce1fff13387ffd408fffb207219c7ff60339c06e12a4d852a5ffe17ffcaa22a92fff0fff7ff86568f0f0f0f0f0f0f0f0,0x0,0x18ef7ffdfff1fff7ffc7ffd62cfffb71771df7ff6a3bddc6e9ba4da7aa5ffed7ffdfff3e92fff6fff7ffb6ffffcfcfcfcfcfcfcfc,0x0,0x1fff45d91761fff7ffd19d804e2f3242777ff2ec405d9dd002308dafff130817ffdfff7ff89840fff7ffb0990ff00ff00ff00ff00,0x0,0x0,0x0,0x0,0x0,0x0]
def kmG1:Array Nat:=#[0x0,0x1fff7ffdfff587861e061e008efffb77444f04f0009e1dd6ebffe00e081c1017ffdfff7ffafff6e2071000e20ffff0000ffff0000,0x0,0x0,0x207f81fe07fa07f81fe81fe91fffffffffffffffffffe2293403f2500fa01f3ffffffffffffffffffffffffff00000000ffffffff,0x277f9dfe77feb7fadfffffebffffffffffffffffffffe239fffff3ffffe09ffffffffffffffffffffffffffffaaaaaaaaffffffff,0x28ffa3fffffa4fffffe87fff3fffffffffffffffffffe3ef3c93fe728ffffffffffffffffffffffffffffffffccccccccffffffff,0x3ffffffffffffffffff83b3f1f1667f8ff9d8fff9dffffff9ff07f7fc3bfffaffffffffd1dfffdffffcaedf8d5555555555555555,0x30fffffe8ffbfff93feffffd1ffffffffffffffffffffe2ff52bffd52fffff3fffffffffffffffffffffffffff0f0f0f0ffffffff,0x3ffffffffffffffffff87b7f3f16eff9ff9dbfffbfffffff9ff07f7fc3ffffeffffffffd1fffffffffcafffffdddddddddddddddd,0x0,0x3fffffffffffffffffffffff1ffffff8ff9dcffffdfffffffffa7fffebffffbfffffffff9ffffdffffffeffedf5f5f5f5f5f5f5f5,0x3fffc5ff17fbfffffff99fe95ffffffffffffffffffffff93633ffffffb31f3ffffffffffffffffffffffffffff00ff00ffffffff,0x3fffffffffffffffffffffff3ffffff9ff9dfffffffffffffffa7fffebffffffffffffff9fffffffffffffffffdfdfdfdfdfdfdfd,0x0]
def kmG2:Array Nat:=#[0x0,0x0,0x1fff7ffdfff5fff7ffd7ffd6e0f000040070070000e01dd6ebffedafff5ffec7e01f807e00fc00fc07e000fc0ffffffff00000000,0x1fff7ffdfff5fff7ffd7ffd6e2fff817117ff7276ae4ddd6ebffedafff5ffed7e91fa47ffafe46fe47ffb6fffffffffffaaaaaaaa,0x1fff7ffdfff5fff7ffd7ffd6e4f2e9752775b7ff2aeb5dd6ebffedafff5ffec7e09fff7e12fff6fff7e236fffffffffffcccccccc,0x3fffffffffff87fe1fee1fe99ffffffffffffffffffffffffffff25e0fbc1f3ffffffffffffffffffffffffffffff0000ffffffff,0x1fff7ffdfff5fff7ffd7ffd6e8fffb247279c7ff60f39dd6ebffedafff5ffed7ffdfa27e92fff0fff7ff86fe8fffffffff0f0f0f0,0x0,0x0,0x2289fffffffe889a226ffffff1ffffff88d11fffffffeaaffffff2d63bfffffb2cecb3b2dfffff663b33cffff00ff00ff00ff00ff,0x0,0x2aadfffffffecadfffeffffff5ffffffafd5bfffffffebeffffffef6bbfffffb6cffffb6dffffffffb73fffffccffccffccffccff,0x0,0x32cffffffffffffb33effffff9fffffffad9dffffffffeafffffffd73bffffffffeeb3badfffffffffffcfffff0fff0fff0fff0ff,0x3ffffffe352ffffa54bffff9ffffff8ff8fffea4f7ffff3df7fffbdffffadb7ffffae5ffffd75bd75fffdbd733333333333333333]
def kmG3:Array Nat:=#[0x3ffffffe753ffffad4fffffbffffff9ff9fffea7ffffff3dfffffbfffffadbfffffae5ffffd75fd75ffffffffbbbbbbbbbbbbbbbb,0x0,0x0,0x1fff7ffdfff5fff7ffd7ffd6eefffb77447f07f000fe1dd6ebffedafff5ffed7ffdfff7ffafff6fe07f000fe0ffffffffffff0000,0x0,0x0,0x0,0x0,0x0,0x0,0x3fffffffffff8f9e3e6fffffffffffffccdf1ffffffffffffffff2de3bffffffffffffffffffffe63f33cffffffff00ffffff00ff,0x0,0x0,0x22fffffffffe8ffa3fefffffffffffffffffffffffffeaaffffff2d63ffffffffffffffffffffffffffffffff00ff00ffffffffff,0x27fffffffffebffaffffffffffffffffffffffffffffeabffffff3fffffffffffffffffffffffffffffffffffaaffaaffffffffff]
def kmG4:Array Nat:=#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x3ffffffffffffffffffffffff1ffffff88f11fffffffffffffffffffffffffffecffb3fedffffffe3ff3cffffffffffff00ff00ff,0x3ffffffffffffffffffffffff3ffffff99ffffffffffffffffffffffffffffffedffb7fffffffffe7ffffffffffffffffaaffaaff,0x3ffffffffffffffffffffffff5ffffffaff5bfffffffffffffffffffffffffffecfffffedffffffffff3fffffffffffffccffccff,0x0]
def kmG5:Array Nat:=#[0x3ffffffffffffffffffffffff9fffffffaf9dfffffffffffffffffffffffffffffffb3fedfffffffffffcfffffffffffff0fff0ff,0x3fffffffffffffffffffffffffffff8ff8ffffa4f7ffffffffffffffffffffffffffe5ffffff5bff5fffdbff3ffffffff33333333,0x3fffffffffffffffffffffffffffff9ff9ffffa7ffffffffffffffffffffffffffffe5ffffff5fff5ffffffffffffffffbbbbbbbb,0x2187861e187bfffffffffffff1303c88ffffffffffffe669543cffffffffffe8e3e38f8e3d1c79fffffffffff0000ffff0000ffff,0x0,0x29afa6bffffbfffffffffffff532fdf9ffffffffffffe7ef5cbcffffffffffe9e3ffff9e3ffffffffffffffffccccffffccccffff,0x0,0x31cffffe9cfbfffffffffffff9ffffa8fffffffffffffe6ff53effffffffffffffebafaebffff9ffffffffffff0f0fffff0f0ffff,0x0,0x0,0x0,0x3fffc7df1f7bffffffffffffff3f3ecafffffffffffffff9563cfffffffffffffffffffffd9c79fffffffffffff00ffffff00ffff,0x3fffffffffffffffffffffffffffffffccff1ffffffffffffffffffffffffffffffffffffffffffe3ff3cffffffffffffffff00ff,0x3fff8cc7fffe931ffffa8c6fff630cff8ffffe619ffff3fb1ffff67fffb52bed517ffffffda8dfa8dd44f9fff0f0f0f0f0f0f0f0f,0x3fff9ccffffeb33fffffffeffffffcff9ffffe67fffff3fbfffff7fffff5bbfd797fffffffaedfaedffffffffafafafafafafafaf]
def kmG6:Array Nat:=#[0x3fffaef7fffedbdffffaef7fff73edffafffffffbffff3ff1ffffe7fffffffed51fffffffffffffffd46fffffcfcfcfcfcfcfcfcf,0x0,0x0,0x0,0x0,0x0,0x3fffcddffffffffffffb9defff6f3efffffffeeddffffffb1fffffffffb72bfffffffffffdb8dffffffff9fffff0fff0fff0fff0f,0x21ff87fe1ffbffffffffffffffffffffffffffffffffe669743ffffffffffffffffffffffffffffffffffffff0000ffffffffffff,0x27ff9ffe7fffffffffffffffffffffffffffffffffffe679fffffffffffffffffffffffffffffffffffffffffaaaaffffffffffff,0x0,0x0,0x0,0x0,0x0,0x3fffffffffff979ffffe9e6fffffffffcffffef19ffffffffffff67fffbd3bffffffffffffffffeadf54f9fffffff0f0fffff0f0f]
def kmG7:Array Nat:=#[0x0,0x0,0x3fff8dfffffe97fffffa9feffffffffffffffffffffff3fb3ffff67fffb53ffffffffffffffffffffffffffff0f0f0f0fffffffff,0x0,0x3fffaffffffedffffffafffffffffffffffffffffffff3ff3ffffe7ffffffffffffffffffffffffffffffffffcfcfcfcfffffffff,0x3ffffffffffffffffffffffff1f03c8cffffffffffffffffffffffffffffffefe3ff8ffe3dfc79fffffffffffffffffff0000ffff,0x3ffffffffffffffffffffffff3fffc9fffffffffffffffffffffffffffffffffebffaffffffe7ffffffffffffffffffffaaaaffff,0x0,0x0,0x3ffffffffffffffffffffffff9ffffacffffffffffffffffffffffffffffffffffffaffebffff9ffffffffffffffffffff0f0ffff,0x0,0x0,0x0,0x0,0x0]
def kmG8:Array Nat:=#[0x3ffffffffffffffffffffffffff30cff8fffff619fffffffffffffffffffffeff17ffffffdfcdffcdfe4f9fffffffffff0f0f0f0f,0x3ffffffffffffffffffffffffffffcff9fffff67fffffffffffffffffffffffff97ffffffffedffedffffffffffffffffafafafaf,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
def kmG9:Array Nat:=#[0x0,0x3fffffffffffffffffffffffffffffffcffffff19ffffffffffffffffffffffffffffffffffffffedff4f9fffffffffffffff0f0f]
def kmAll:Array (Array Nat):=#[kmG0,kmG1,kmG2,kmG3,kmG4,kmG5,kmG6,kmG7,kmG8,kmG9]
def kz (Z:Nat):Nat:=let h:=(Z % 64+22*(Z / 64)) % 137;(kmAll[h/15]?.getD #[])[h%15]?.getD 0
def lz (Z:ℕ):ℕ:=Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z:ℕ):ℕ:=Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z:ℕ):ℕ:=Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z:ℕ):ℕ:=Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG:AA&&&TG=AA:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt:TG < 2^NN:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_lt:AA < 2^NN:= by decide +kernel
lemma lz_lg (Z i:ℕ) (h:(lz Z).testBit i=true):Lg NN (mz Z) (tz Z) i∧AA.testBit i=true:= by
 have hA:AA.testBit i=true:= by
  simp only [lz,nl,Nat.testBit_and,Bool.and_eq_true] at h;exact h.1
 have hT:TG.testBit i=true:= by
  have:=congrArg (λ x=>x.testBit i) AA_TG
  simp [hA] at this;exact this
 have m1:(mz Z).testBit i=true:= by simp [mz,no,h]
 have m2:(mz Z).testBit (NN+i)=true:= by
  simp only [mz,no,Nat.testBit_or,Nat.shiftLeft_eq,Bool.or_eq_true]
  right
  change (lz Z <<< NN).testBit (NN+i)=true
  rw [Nat.testBit_shiftLeft];simp [h]
 refine ⟨⟨m1,m2,?_,?_⟩,hA⟩
 . simp only [tz,nl,Nat.testBit_and,hT,m1];rfl
 . simp only [tz,nl,Nat.testBit_and]
   rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))];rfl
def segGood (w o:ℕ) (s:ℕ×ℕ):Bool :=
 Nat.beq ((w >>> (o+s.1+1)) % 2^(s.2-s.1-1)) 0||Nat.beq ((w >>> (o+s.1+1)) % 2^(s.2-s.1-1)) (2^(s.2-s.1-1)-1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good:rawG.all (λ w=>segsX.all (segGood w 0)&&segsY.all (segGood w NN))=true:= by decide +kernel
lemma segGood_eq {w o:ℕ} {s:ℕ×ℕ} (h:segGood w o s=true) {i j:ℕ} (h1:s.1 < i) (h2:i < s.2) (h3:s.1 < j) (h4:j < s.2) :
 w.testBit (o+i)=w.testBit (o+j):= by
 have key:∀i,s.1 < i->i < s.2->w.testBit (o+i)=((w >>> (o+s.1+1)) % 2^(s.2-s.1-1)).testBit (i-s.1-1):= by
  intro i h1 h2
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,show o+s.1+1+(i-s.1-1)=o+i by omega]
  simp [show i-s.1-1 < s.2-s.1-1 by omega]
 rw [key i h1 h2,key j h3 h4]
 simp only [segGood,Bool.or_eq_true,Nat.beq_eq] at h
 rcases h with h|h<;>rw [h]
 . simp
 . rw [Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
   simp [show i-s.1-1 < s.2-s.1-1 by omega,show j-s.1-1 < s.2-s.1-1 by omega]
lemma wGd {w:ℕ} (hw:w∈rawG) (Z:ℕ):Good (lz Z) (w&&&mz Z):= by
 have h:=List.all_eq_true.1 raw_good w hw
 simp only [Bool.and_eq_true,List.all_eq_true] at h
 refine ⟨λ i j hij h1 h2=>?_,λ i j hij h1 h2=>?_⟩<;>obtain ⟨s,hs,a1,a2,a3,a4⟩:=hij
 . have:=segGood_eq (h.1 s hs) a1 a2 a3 a4
   simp only [Nat.zero_add] at this
   rw [Nat.testBit_and,Nat.testBit_and,this,(lz_lg Z i h1).1.1,(lz_lg Z j h2).1.1]
 . have:=segGood_eq (h.2 s hs) a1 a2 a3 a4
   rw [Nat.testBit_and,Nat.testBit_and,this,(lz_lg Z i h1).1.2.1,(lz_lg Z j h2).1.2.1]
noncomputable section
def pL (L:List ℕ):ℕ:=List.rec (motive:=λ _=>ℕ) 0 (λ d _ ih=>Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma pL_cons (d:ℕ) (L:List ℕ):pL (d :: L)=2^5*pL L+d:= by
 change (pL L <<< 5)+d=_;rw [Nat.shiftLeft_eq];ring
lemma pL_pk (L:List ℕ):pL L=pk L.length (λ j=>L.getD j 0):= by
 induction L with
 | nil=>simp [pL,pk]
 | cons d L ih =>
  rw [pL_cons,ih,pk,pk,List.length_cons,Finset.sum_range_succ',Finset.mul_sum]
  simp only [Nat.mul_zero,pow_zero,mul_one,List.getD_cons_zero,List.getD_cons_succ]
  congr 1
  refine Finset.sum_congr rfl λ j _=>?_
  rw [show 5*(j+1)=5*j+5 by ring,pow_add];ring
lemma pL_bit {L:List ℕ} (h:∀d∈L,d≤1):∀i,(pL L).testBit i=true↔(i % 5=0∧i / 5 < L.length∧L.getD (i / 5) 0=1):= by
 induction L with
 | nil=>intro i;simp [pL]
 | cons d L ih =>
  intro i
  have hd:=h d (by simp)
  have ih:=ih λ x hx=>h x (by simp [hx])
  rw [pL_cons,Nat.testBit_two_pow_mul_add _ (by omega)]
  split_ifs with hi
  . have:i / 5=0:= by omega
    rw [this]
    rcases Nat.eq_zero_or_pos i with rfl|hp
    . interval_cases d<;>simp
    . constructor
      . intro hb
        have:d.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
        rw [this] at hb;simp at hb
      . intro hb;omega
  . rw [ih,show i / 5=(i-5) / 5+1 by omega]
    simp only [List.length_cons,List.getD_cons_succ]
    constructor
    . rintro ⟨a,b,c⟩;exact ⟨by omega,by omega,c⟩
    . rintro ⟨a,b,c⟩;exact ⟨by omega,by omega,c⟩
lemma pL_isPk {L:List ℕ} (h:∀d∈L,d≤1):isPk L.length (pL L):=λ i hi=>by
 have:=(pL_bit h i).1 hi;exact ⟨this.1,this.2.1⟩
def bit01 (b:Bool):ℕ:=bif b then 1 else 0
def mkW (l:ℕ) (P:List ℕ) (s:ℕ):W:=mkWC l s (pL (P.map λ n=>bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map λ n=>bit01 (Nat.beq (Nat.land s n) n)))
 (Nat.lor (pL (P.map λ n=>bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map λ n=>bit01 (Nat.beq (Nat.land s n) n)))) 3
lemma kWs (l:ℕ) (P:List ℕ) (s:ℕ):SpOk l (mkW l P s):=mWs l _ _ _ _ _
lemma mkW_ok (l:ℕ) (P:List ℕ) (s:ℕ):WOk P (mkW l P s):= by
 have h01:∀f:ℕ->Bool,∀d∈P.map (λ n=>bit01 (f n)),d≤1:= by
  intro f d hd;simp only [List.mem_map] at hd
  obtain ⟨n,_,rfl⟩:=hd;cases f n<;>simp [bit01]
 have bt:∀f:ℕ->Bool,∀j < P.length,(pL (P.map λ n=>bit01 (f n))).testBit (5*j)=true->f (P.getD j 0)=true:= by
  intro f j hj h
  have h:=((pL_bit (h01 f) _).1 h).2.2
  rw [show 5*j / 5=j by omega,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj] at h
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
  simp at h ⊢
  cases hf:f P[j]<;>simp [bit01,hf] at h ⊢
 refine ⟨?_,?_,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
 . have:=pL_isPk (h01 λ n=>Nat.beq (Nat.land s n) 0);rwa [List.length_map] at this
 . have:=pL_isPk (h01 λ n=>Nat.beq (Nat.land s n) n);rwa [List.length_map] at this
 . exact Nat.eq_of_beq_eq_true (bt (λ n=>Nat.beq (Nat.land s n) 0) j hj h)
 . exact Nat.eq_of_beq_eq_true (bt (λ n=>Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def addS (o:W) (v:List W):List W:=List.rec (motive:=λ _=>List W) [o]
 (λ w t ih=>Bool.rec (motive:=λ _=>List W) (w :: ih) (Bool.rec (motive:=λ _=>List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (l:ℕ) (P:List ℕ) (m:ℕ) (L:List ℕ):List W:=List.rec (motive:=λ _=>List W) []
 (λ w _ ih=>Bool.rec (motive:=λ _=>List W) (Bool.rec (motive:=λ _=>List W) (addS (mkW l P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v:List W):(List W->Bool)->Bool:=List.rec (motive:=λ _=>(List W->Bool)->Bool) (λ h=>h [])
 (λ w _ ih h=>st w.s λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>ih λ r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN⟩ :: r)) v
def anySub (d:Bool) (l:ℕ) (v:List W):ℕ->(List W->Bool)->Bool:=List.rec (motive:=λ _=>ℕ->(List W->Bool)->Bool) (λ _ h=>h [])
 (λ w t ih c h=>Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
  (st (Nat.lor c (sp d l w.s)) λ c=>ih c λ r=>h (w :: r))) v
def sumc (v:List W):ℕ:=List.rec (motive:=λ _=>ℕ) 0 (λ w _ ih=>Nat.add w.c ih) v
def MM:ℕ:=31
def hb (H x:ℕ):Bool:=Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H:ℕ) (h:X->X->Bool) (xs:List X):Bool :=
 List.rec (motive:=λ _=>Bool) false (λ a r ih=>Bool.rec (motive:=λ _=>Bool) ih true
  (scan (λ x=>Bool.rec (motive:=λ _=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y =>
  Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
   (node (lk1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (λ h xs=>pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def hasP (p:ℕ) (v:List W):Bool:=Bool.rec (motive:=λ _=>Bool)
 (List.rec (motive:=λ _=>Bool) false (λ w _ ih=>Bool.rec (motive:=λ _=>Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def stV (l m g B K t p H ph:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool) false (Bool.rec (motive:=λ _=>Bool) false
  (chd (λ z r=>topC l m g K H ph K t z r) g (λ h=>h v) (Nat.sub B (sumc v)))
  (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
lemma frc_eq (v:List W):∀h,frc v h=h v:= by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h
  change st w.s (λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>frc v λ r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN⟩ :: r))=_
  simp only [st_eq];rw [ih]
lemma aSf {d:Bool} {l:ℕ} {v:List W}:∀{c:ℕ} {h:List W->Bool},(∀i,c.testBit i=true->l.testBit i=true)->anySub d l v c h=false →
 ∀r,r.Sublist v->(∀i,l.testBit i=true->c.testBit i=true∨(cov d l r).testBit i=true)->h r=false:= by
 induction v with
 | nil=>intro c h _ hh r hr _;rw [List.sublist_nil.1 hr];exact hh
 | cons w v ih =>
  intro c h hcl hh r hr hcov
  change (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
   (st (Nat.lor c (sp d l w.s)) λ c=>anySub d l v c λ r=>h (w :: r)):Bool)=false at hh
  rw [bR,bR,st_eq] at hh
  cases h1:anySub d l v (Nat.lor c (sp d l w.s)) (λ r=>h (w :: r)) with
  | true=>rw [h1] at hh;simp at hh
  | false =>
   rw [h1,Bool.cond_false] at hh
   have hc2:∀i,(cov d l v).testBit i=true->l.testBit i=true:= by
    intro i hi
    obtain ⟨w',_,hw'⟩:=(cvB _ _ _ _).1 hi
    rw [spB,Bool.and_eq_true] at hw';exact hw'.1
   cases hr with
   | cons _ hr =>
    have:Nat.beq (Nat.lor c (cov d l v)) l=true:= by
     rw [Nat.beq_eq]
     apply Nat.eq_of_testBit_eq;intro i
     rw [no,Nat.testBit_or]
     cases hli:l.testBit i with
     | false =>
      by_contra hc
      rw [Bool.not_eq_false,Bool.or_eq_true] at hc
      rcases hc with h|h
      . rw [hcl i h] at hli;simp at hli
      . rw [hc2 i h] at hli;simp at hli
     | true =>
      rcases hcov i hli with h|h
      . rw [h];rfl
      . obtain ⟨w',hw',h2⟩:=(cvB _ _ _ _).1 h
        rw [(cvB d l i v).2 ⟨w',hr.subset hw',h2⟩];simp
    rw [this,Bool.cond_true] at hh
    exact ih hcl hh r hr hcov
   | cons_cons _ hr =>
    rename_i r'
    refine ih (c:=Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
    . intro i hi
      rw [no,Nat.testBit_or,Bool.or_eq_true] at hi
      rcases hi with h|h
      . exact hcl i h
      . rw [spB,Bool.and_eq_true] at h;exact h.1
    . intro i hi
      rw [no,Nat.testBit_or,Bool.or_eq_true]
      rcases hcov i hi with h|h
      . exact Or.inl (Or.inl h)
      . change (Nat.lor (sp d l w.s) (cov d l r')).testBit i=true at h
        rw [no,Nat.testBit_or,Bool.or_eq_true] at h
        rcases h with h|h
        . exact Or.inl (Or.inr h)
        . exact Or.inr h
lemma addS_cons (o w:W) (t:List W):addS o (w :: t)=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t:= by
 change Bool.rec (motive:=λ _=>List W) (w :: addS o t) (Bool.rec (motive:=λ _=>List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)=_
 cases Nat.ble w.s o.s<;>cases Nat.beq o.s w.s<;>rfl
def Srt (v:List W):Prop:=v.Pairwise (λ a b=>b.s < a.s)
lemma addS_spec {o:W} {v:List W} (hv:Srt v):Srt (addS o v)∧(∀w∈addS o v,w=o∨w∈v) ∧
 (∃w∈addS o v,w.s=o.s)∧∀w∈v,w∈addS o v:= by
 induction v with
 | nil=>exact ⟨List.pairwise_singleton _ _,by simp [addS],⟨o,by simp [addS],rfl⟩,by simp⟩
 | cons x t ih =>
  have hp:=List.pairwise_cons.1 hv
  obtain ⟨i1,i2,i3,i4⟩:=ih hp.2
  rw [addS_cons]
  cases h1:Nat.ble x.s o.s with
  | true =>
   have hle:=Nat.le_of_ble_eq_true h1
   cases h2:Nat.beq o.s x.s with
   | true=>exact ⟨hv,λ w hw=>Or.inr hw,⟨x,by simp,(Nat.eq_of_beq_eq_true h2).symm⟩,λ w hw=>hw⟩
   | false =>
    have hne:o.s≠x.s:=λ e=>by rw [e,Nat.beq_refl] at h2;simp at h2
    refine ⟨List.pairwise_cons.2 ⟨λ w hw=>?_,hv⟩,λ w hw=>by simpa using hw,⟨o,by simp,rfl⟩,λ w hw=>by simp at hw ⊢;tauto⟩
    simp only [List.mem_cons] at hw
    rcases hw with rfl|hw
    . omega
    . have:=hp.1 w hw;omega
  | false =>
   have hlt:o.s < x.s:= by
    by_contra hc;rw [Nat.ble_eq_true_of_le (by omega)] at h1;simp at h1
   refine ⟨List.pairwise_cons.2 ⟨λ w hw=>?_,i1⟩,λ w hw=>?_,?_,λ w hw=>?_⟩
   . rcases i2 w hw with rfl|h
     . exact hlt
     . exact hp.1 w h
   . simp only [Bool.cond_false,List.mem_cons] at hw ⊢
     rcases hw with rfl|hw
     . simp
     . rcases i2 w hw with h|h<;>simp [h]
   . obtain ⟨w,hw,e⟩:=i3;exact ⟨w,by simp [hw],e⟩
   . simp only [Bool.cond_false,List.mem_cons] at hw ⊢
     rcases hw with rfl|hw
     . simp
     . exact Or.inr (i4 w hw)
lemma aSp (l:ℕ) (P:List ℕ) (m:ℕ) (L:List ℕ):Srt (avl l P m L)∧(∀w∈avl l P m L,∃x∈L,w=mkW l P (x&&&m)) ∧
 ∀x∈L,x&&&m≠0->x&&&m≠m->∃w∈avl l P m L,w.s=x&&&m:= by
 induction L with
 | nil=>exact ⟨List.Pairwise.nil,by simp [avl],by simp⟩
 | cons y L ih =>
  obtain ⟨i1,i2,i3⟩:=ih
  have e:avl l P m (y :: L)=bif Nat.beq (Nat.land y m) 0 then avl l P m L else bif Nat.beq (Nat.land y m) m then avl l P m L else addS (mkW l P (Nat.land y m)) (avl l P m L):= by
   change Bool.rec (motive:=λ _=>List W) (Bool.rec (motive:=λ _=>List W) (addS (mkW l P (Nat.land y m)) (avl l P m L)) (avl l P m L) (Nat.beq (Nat.land y m) m)) (avl l P m L) (Nat.beq (Nat.land y m) 0)=_
   cases Nat.beq (Nat.land y m) 0<;>cases Nat.beq (Nat.land y m) m<;>rfl
  have old:∀w∈avl l P m L,∃x∈y :: L,w=mkW l P (x&&&m):=λ w hw=>by
   obtain ⟨x,hx,e⟩:=i2 w hw;exact ⟨x,by simp [hx],e⟩
  rw [e]
  cases h1:Nat.beq (Nat.land y m) 0 with
  | true =>
   refine ⟨i1,old,λ x hx h2 h3=>?_⟩
   simp only [List.mem_cons] at hx
   rcases hx with rfl|hx
   . exact absurd (Nat.eq_of_beq_eq_true h1) h2
   . exact i3 x hx h2 h3
  | false =>
   cases h1':Nat.beq (Nat.land y m) m with
   | true =>
    refine ⟨i1,old,λ x hx h2 h3=>?_⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl|hx
    . exact absurd (Nat.eq_of_beq_eq_true h1') h3
    . exact i3 x hx h2 h3
   | false =>
    obtain ⟨j1,j2,j3,j4⟩:=addS_spec (o:=mkW l P (Nat.land y m)) i1
    refine ⟨j1,λ w hw=>?_,λ x hx h2 h3=>?_⟩
    . rcases j2 w hw with rfl|h
      . exact ⟨y,by simp,rfl⟩
      . exact old w h
    . simp only [List.mem_cons] at hx
      rcases hx with rfl|hx
      . exact j3
      . obtain ⟨w,hw,e⟩:=i3 x hx h2 h3;exact ⟨w,j4 w hw,e⟩
lemma pCf {H:ℕ} {h:X->X->Bool} {xs:List X} (hp:pairsC H h xs=false) :
 xs.Pairwise (λ a b=>hb H (a.s+b.s)=true->h a b=false):= by
 induction xs with
 | nil=>simp
 | cons a r ih =>
  change (Bool.rec (motive:=λ _=>Bool) (pairsC H h r) true
   (scan (λ x=>Bool.rec (motive:=λ _=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r):Bool)=false at hp
  rw [bR] at hp
  rw [List.pairwise_cons]
  constructor
  . intro b hbm hi
    have h1:scan (λ x=>Bool.rec (motive:=λ _=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r=false:= by
     revert hp
     cases scan (λ x=>Bool.rec (motive:=λ _=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r<;>simp
    have h2:=sF0 h1 b hbm
    beta_reduce at h2
    rw [bR] at h2
    have h3:hb H (Nat.add a.s b.s)=true:=hi
    rwa [h3,Bool.cond_true] at h2
  . apply ih;revert hp;cases pairsC H h r<;>simp
def mFl (M:List (ℕ×ℕ)):Bool:=(List.range MM).all (λ r=>M.any (λ p=>hb p.1 r))&&M.any (λ p=>Nat.beq p.2 1)
lemma hb_mod (H x:ℕ):hb H x=hb H (x % MM):= by
 unfold hb
 change Nat.beq ((H >>> (x % MM))&&&1) 1=Nat.beq ((H >>> (x % MM % MM))&&&1) 1
 rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma tCS (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0)->Al R d a b) {K k t z:ℕ} {v:List W} {S:Finset ℕ} {M:List (ℕ×ℕ)}
 (hM:mFl M=true) (h:∀p∈M,topC l m g K p.1 p.2 k t z v=false) (hs:StOk P T l k z v S) (hcod:∀w∈v,w.r=R w.s)
 (hmax0:max0 v=0)
 {k':ℕ} (hk:k'≤k) (hl:Live Z0 m T k' t S) (hmW:NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))):False:= by
 simp only [mFl,Bool.and_eq_true,List.all_eq_true,List.mem_range,List.any_eq_true] at hM
 obtain ⟨hM1,p0,hp0,hp1⟩:=hM
 have un:∀p∈M,2≤v.length∧tst (pos' t) l (k+1-t) v (λ y =>
  Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
  (node (lk1 l m g K K (k-1) t) (pos' t) l m g (k-t-y) v.length z v (λ h xs=>pairsC p.1 h (fs xs))))=false:= by
  intro p hp
  have h:=h p hp
  change (Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (k+1-t) v (λ y =>
   Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
   (node (lk1 l m g K K (k-1) t) (pos t) l m g (k-t-y) v.length z v (λ h xs=>pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1):Bool)=false at h
  rw [bR,pEq] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,cond_false] at h
   refine ⟨?_,h⟩
   by_contra hc
   rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
 have hmin:Min Z0 m T k' t S:=⟨hl,hmW.mono (CMn Set.subset_union_right)⟩
 obtain ⟨y,hFy,hyk⟩:=tsS X hs hmin hk
 have un2:=λ p hp=>(hFy _).symm.trans (un p hp).2
 have hlgt:LGt R (max0 v) m T k' t S:= by rw [hmax0];exact hl.toGt0 hmin.2
 refine oSd X hR hR2 (K:=K) (f:=lk1 l m g K K) (l1s X hR hR2 (K:=K) K) hs hcod (un p0 hp0).1 hk hlgt hmW hyk ?_ ?_
 . have:=(or_false' X (un2 p0 hp0)).2
   rw [bR,hp1,cond_true] at this;exact this
 . intro k0 d a b S1 hk' ha hb' _ hbi hl1
   subst hk'
   obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
   have hcard:=hs.rep.card
   obtain ⟨p,hpM,hpb⟩:=hM1 ((a+b) % MM) (Nat.mod_lt _ (by decide))
   rw [← hb_mod] at hpb
   exact nB X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hbi hl1 hyk) hbi hl1 (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs
    have har:wa.r≠0:= by rw [hcod wa hwa,hax];exact ha
    have hcr:wc.r≠0:= by rw [hcod wc hwc,hcy];exact hb'
    have hpw:=pCf hp
    have:Std.Symm (λ u w:OD.X=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)) :=
     ⟨λ u w h e=>(h (by rw [Nat.add_comm];exact e)).symm⟩
    exact (hpw.imp (S:=λ u w=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)) λ h e=>Or.inl (h e)).forall
     (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwc) hcr)
     (λ e=>hbi.1 (by rw [← hax,← hcy];exact congrArg OD.X.s e)) (by change hb p.1 (wa.s+wc.s)=true;rw [hax,hcy];exact hpb)) (or_false' X (un2 p hpM)).1
end sound
def WZ (E:List (ℕ×ℕ)) (Z:ℕ):Set ℕ:={x|∃w∈rawL E,x=w&&&mz Z}
def Imp (E:List (ℕ×ℕ)) (Z L:ℕ):Prop:=∀q < L,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q:List (ℕ×ℕ)):List ℕ:=Q.map (λ e=>mz e.1)
def pOk (Z:ℕ) (Q:List (ℕ×ℕ)):Bool:=!Nat.beq (tz Z) 0&&!Nat.beq (tz Z) (mz Z)&&Q.all (λ e=>Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
 !Nat.beq (tz e.1) 0&&!Nat.beq (tz e.1) (mz e.1))
def pwr (E:List (ℕ×ℕ)) (Z:ℕ):ℕ:=(E.map λ e=>Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q:List (ℕ×ℕ)) (Z K t H ph:ℕ):Bool :=
 (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p =>
  frc (avl l P m (rawL E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p =>
   anySub (pos t) l v 0 (λ r=>stV l m g B K t p H ph r)))
  (pwr E Z)) (pL (Q.map λ e=>16+(K-e.2)))) (pL (Q.map λ _=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma tz_sub {Z Z':ℕ} (h:mz Z'&&&mz Z=mz Z'):tz Z&&&mz Z'=tz Z':= by
 simp only [tz,nl,Nat.and_assoc];rw [Nat.and_comm (mz Z),h]
lemma Im_WZ {E:List (ℕ×ℕ)} {Z Z':ℕ} (h:mz Z'&&&mz Z=mz Z') {S:Finset ℕ} (hS:(S:Set ℕ)⊆WZ E Z):Im (mz Z') S⊆WZ E Z':= by
 rintro x ⟨y,hy,rfl⟩
 obtain ⟨w,hw,rfl⟩:=hS hy
 exact ⟨w,hw,by simp only [Nat.and_assoc];rw [Nat.and_comm (mz Z),h]⟩
lemma sEq {P:List ℕ} {v:List W} (hw:∀w∈v,WOk P w):sumc v=pk P.length (cnt v):= by
 induction v with
 | nil=>simp [sumc,pk,cnt]
 | cons w v ih =>
  change w.c+sumc v=_
  rw [ih λ x hx=>hw x (by simp [hx]),fl_pk (hw w (by simp)),pk_add]
  exact pCg λ j _=>by rw [cCs]
lemma pk16 (Q:List (ℕ×ℕ)) (K:ℕ):pL (Q.map λ e=>16+(K-e.2))=pk (PZ Q).length (λ j=>16+(K-(Q.getD j (0,K)).2)):= by
 rw [pL_pk,PZ,List.length_map,List.length_map]
 refine pCg λ j hj=>?_
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
open Classical in
noncomputable def RZ (E:List (ℕ×ℕ)) (Z:ℕ):ℕ->ℕ:=λ s=>if s∈WZ E Z then 3 else 0
lemma RZ_set (E:List (ℕ×ℕ)) (Z:ℕ):{x|RZ E Z x≠0}=WZ E Z:= by
 ext x;simp only [RZ,Set.mem_setOf_eq];split_ifs with h<;>simp [h]
lemma RZ_R (E:List (ℕ×ℕ)) (Z:ℕ):RR (RZ E Z):= by
 intro d a b ha hb h
 have h3:∀x,RZ E Z x≠0->RZ E Z x=3:= by
  intro x hx;unfold RZ at hx ⊢;split_ifs at hx ⊢ with h
  . rfl
  . simp at hx
 unfold Al at h
 rw [h3 a ha,h3 b hb] at h
 cases d<;>simp at h
lemma RZ_R2 (E:List (ℕ×ℕ)) (Z:ℕ):∀d a b,(RZ E Z a=0∨RZ E Z b=0)->Al (RZ E Z) d a b:= by
 intro d a b h
 unfold Al
 rcases h with h|h<;>rw [h]<;>simp
lemma hPk {p:ℕ} {v:List W} (h:p=0∨∃w∈v,w.s=p):hasP p v=true:= by
 unfold hasP
 rw [bR]
 rcases h with rfl|⟨w,hw,rfl⟩
 . rfl
 . have:(List.rec (motive:=λ _=>Bool) false (λ w' _ ih=>Bool.rec (motive:=λ _=>Bool) ih true (Nat.beq w'.s w.s)) v:Bool)=true:= by
    induction v with
    | nil=>simp at hw
    | cons x v ih =>
     change (Bool.rec (motive:=λ _=>Bool) (List.rec (motive:=λ _=>Bool) false (λ w' _ ih=>Bool.rec (motive:=λ _=>Bool) ih true (Nat.beq w'.s w.s)) v:Bool) true (Nat.beq x.s w.s):Bool)=true
     rw [bR]
     simp only [List.mem_cons] at hw
     rcases hw with rfl|hw
     . rw [Nat.beq_refl];rfl
     . rw [ih hw];cases Nat.beq x.s w.s<;>rfl
   rw [this];cases Nat.beq w.s 0<;>rfl
lemma rLs {E:List (ℕ×ℕ)} (hE:∀e∈E,e∈six) {w:ℕ} (hw:w∈rawL E):w∈rawG:= by
 simp only [rawG,rawL,List.mem_append,List.mem_map] at hw ⊢
 rcases hw with h|⟨e,he,rfl⟩
 . exact Or.inl h
 . exact Or.inr ⟨e,hE e he,rfl⟩
theorem iOL {E Q:List (ℕ×ℕ)} {Z L k t:ℕ} {S:Finset ℕ}
 (hE:E=[]∨∃e∈six,E=[e]∧Imp [] Z L) (hp:pOk Z Q=true) (hL:L≤15)
 (hI:∀e∈Q,Imp E e.1 e.2)
 (hk:k < L) (hS:(S:Set ℕ)⊆C (mz Z) (WZ E Z)) (hl:Live Z0 (mz Z) (tz Z) k t S)
 (hmin:∀q < k,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)))
 (hb:(∃e∈Q,L≤e.2)∨∃M:List (ℕ×ℕ),mFl M=true∧∀p∈M,chk E Q Z (L-1) t p.1 p.2=false):False:= by
 simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at hp
 obtain ⟨⟨hp0,hp1⟩,hp2⟩:=hp
 have nb:∀{x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw [e,Nat.beq_refl] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:= by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 have hE6:∀e∈E,e∈six:= by
  rcases hE with rfl|⟨e,he,rfl,_⟩
  . simp
  . intro e' he';simp only [List.mem_singleton] at he';rw [he'];exact he
 classical
 have hCS:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ E Z):= by
  rintro x (hx|hx)
  . exact hS hx
  . exact Or.inr hx
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,(NSh.of_sol hmin).mono hCS⟩
 have hbd:∀x∈S,x&&&mz Z=x:= by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩|h
  . rw [Nat.and_assoc,Nat.and_self]
  . simp at h;rcases h with rfl|rfl<;>simp
 obtain ⟨h0,h1⟩:=hm.proper hT (nb hp0) (nb hp1) hbd
 have hSW:(S:Set ℕ)⊆WZ E Z:= by
  intro x hx
  rcases hS hx with h|h
  . exact h
  . simp at h;rcases h with rfl|rfl
    . exact absurd hx h0
    . exact absurd hx h1
 have hproj:∀e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:= by
  intro e he
  obtain ⟨⟨a,b⟩,c⟩:=hp2 e he
  exact ⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
 have hno:∀e∈Q,∀q < e.2,¬ Sol Z0 (mz e.1) (tz Z&&&mz e.1) q (C (mz e.1) (Im (mz e.1) S)):= by
  intro e he q hq hs
  have h3:=(hproj e he).1
  rw [tz_sub h3] at hs
  exact hI e he q hq (hs.mono le_rfl (CMn (Im_WZ h3 hSW)))
 have htk:=hm.size.2
 rcases hb with ⟨e,he,hle⟩|hb
 . have h3:=hproj e he
   obtain ⟨q',hq',hs'⟩:=hm.const h3.1 (by rw [tz_sub h3.1];exact h3.2.1) (by rw [tz_sub h3.1];exact h3.2.2)
   exact hno e he q' (by omega) hs'
 have hpw:pwr E Z=0∨pwr E Z∈S:= by
  rcases hE with rfl|⟨e,he,rfl,hraw⟩
  . exact Or.inl rfl
  . by_contra hc
    push Not at hc
    refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
    intro x hx
    obtain ⟨w,hw,rfl⟩:=hSW hx
    simp only [rawL,List.mem_append,List.map_cons,List.map_nil,List.mem_singleton] at hw
    rcases hw with hw|rfl
    . exact Or.inl ⟨w,by simp [rawL,hw],rfl⟩
    . have hx:xw e&&&mz Z∈S:= by simpa using hx
      exact absurd (show pwr [e] Z∈S from hx) hc.2
 obtain ⟨M,hMf,hchk⟩:=hb
 obtain ⟨a1,a2,a3⟩:=aSp (lz Z) (PZ Q) (mz Z) (rawL E)
 set v:=(avl (lz Z) (PZ Q) (mz Z) (rawL E)).filter (λ w=>decide (w.s∈S)) with hv
 have hsub:v.Sublist (avl (lz Z) (PZ Q) (mz Z) (rawL E)):=List.filter_sublist
 have hnd:(v.map W.s).Nodup:= by
  rw [List.Nodup,List.pairwise_map]
  exact (a1.sublist hsub).imp λ h=>Nat.ne_of_gt h
 have hrep:Rep v S:= by
  refine ⟨hnd,Finset.ext λ x=>?_⟩
  rw [List.mem_toFinset,List.mem_map]
  constructor
  . rintro ⟨w,hw,rfl⟩
    rw [hv,List.mem_filter] at hw;simpa using hw.2
  . intro hx
    obtain ⟨w,hw,rfl⟩:=hSW hx
    obtain ⟨w',hw',e⟩:=a3 w hw (λ e=>h0 (e▸hx)) (λ e=>h1 (e▸hx))
    exact ⟨w',by rw [hv,List.mem_filter];exact ⟨hw',by simpa [e] using hx⟩,e⟩
 have hwok:∀w∈v,WOk (PZ Q) w:= by
  intro w hw
  obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact mkW_ok _ _ _
 have hcod:∀w∈v,w.r=RZ E Z w.s:= by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw)
  have:x&&&mz Z∈WZ E Z:=⟨x,hx,rfl⟩
  change 3=RZ E Z (x&&&mz Z)
  rw [RZ,if_pos this]
 have hgood:∀w∈v,Good (lz Z) w.s:= by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact wGd (rLs hE6 hx) Z
 have hPlen:(PZ Q).length=Q.length:= by simp [PZ]
 have hPget:∀j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L-1)).1∧Q.getD j (0,L-1)∈Q:= by
  intro j hj
  rw [hPlen] at hj
  simp [PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ _=>16)) (tz Z):= by
  refine ⟨λ i hi=>lz_lg Z i hi,λ j hj=>?_,?_⟩
  . obtain ⟨e1,e2⟩:=hPget j hj
    have h3:=hproj _ e2
    rw [e1,tz_sub h3.1];exact h3
  . rw [pL_pk,List.length_map,hPlen]
    refine pCg λ j hj=>?_
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have hcl:Cl (PZ Q) (tz Z) (L-1) (λ j=>L-1-(Q.getD j (0,L-1)).2) S:= by
  intro j hj q hq
  obtain ⟨e1,e2⟩:=hPget j hj
  have hq':q+(L-1-(Q.getD j (0,L-1)).2) < L-1:=hq
  rw [e1];exact hno _ e2 q (by omega)
 have hle:=cLe X hrep hwok hcl hm (by omega)
 have hst:StOk (PZ Q) (tz Z) (lz Z) (L-1) (pL (Q.map λ e=>16+(L-1-e.2))-sumc v) v S:= by
  have hspok:∀w∈v,SpOk (lz Z) w:=λ w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact kWs _ _ _
  refine ⟨hrep,hwok,hgood,hspok,_,λ j _=>by omega,hcl,?_⟩
  rw [sEq hwok,pk16,pSb]
  intro j hj;have:=hle j hj;omega
 have hcov:∀i,(lz Z).testBit i=true->(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:= by
  intro i hli
  right
  rw [cvB]
  obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=lz_lg Z i hli
  obtain ⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2
  obtain ⟨w',hw',rfl⟩:=hrep.mem.1 hw
  exact ⟨w',hw',by rw [spB,hli,pEq,hs];rfl⟩
 have hsz:=hm.size.1
 have hcard:=hrep.card
 have hble:Nat.ble v.length (Nat.sub (Nat.succ (L-1)) t)=true:=Nat.ble_eq_true_of_le (by
  change v.length≤L-1+1-t;omega)
 have hhas:hasP (pwr E Z) v=true:=hPk (hpw.imp id λ h=>hrep.mem.1 h)
 have all:∀p∈M,topC (lz Z) (mz Z) (pL (Q.map λ _=>16)) (L-1) p.1 p.2 (L-1) t (pL (Q.map λ e=>16+(L-1-e.2))-sumc v) v=false:= by
  intro p hpM
  have h2:=hchk p hpM
  simp only [chk,frc_eq,st_eq] at h2
  have h3:=aSf (by simp) h2 v hsub hcov
  simp only [stV,bR,hhas,hble,Bool.cond_true] at h3
  exact chS X (f:=λ z r=>topC (lz Z) (mz Z) _ (L-1) p.1 p.2 (L-1) t z r) (λ h=>rfl) hst hm (by omega) h3
 have hmax0:max0 v=0:=max0_zero λ w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);simp [mkW,mkWC]
 refine tCS X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod hmax0 (by omega) hl ?_
 intro q u _ hq _ hs
 rw [RZ_set] at hs
 refine hmin q hq (hs.sol.mono le_rfl ?_)
 rintro x ((hx|hx)|hx)
 . exact Or.inl hx
 . exact Or.inl (hSW hx)
 . exact Or.inr hx
theorem imp_of {E Q:List (ℕ×ℕ)} {Z L:ℕ} (hE:E=[]∨∃e∈six,E=[e]∧Imp [] Z L) (hp:pOk Z Q=true) (hL:L≤15) (hI:∀e∈Q,Imp E e.1 e.2)
 (hb:(∃e∈Q,L≤e.2)∨∀t < L,∃M:List (ℕ×ℕ),mFl M=true∧∀p∈M,chk E Q Z (L-1) t p.1 p.2=false):Imp E Z L:= by
 intro q hq hsol
 simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at hp
 obtain ⟨⟨hp0,hp1⟩,hp2⟩:=hp
 have nb:∀{x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw [e,Nat.beq_refl] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:= by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 have hE6:∀e∈E,e∈six:= by
  rcases hE with rfl|⟨e,he,rfl,_⟩
  . simp
  . intro e' he';simp only [List.mem_singleton] at he';rw [he'];exact he
 classical
 have hex:∃q,Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)):=⟨q,hsol⟩
 have hqL:Nat.find hex < L:=lt_of_le_of_lt (Nat.find_min' hex hsol) hq
 obtain ⟨k,hk,t,S,hS,hl⟩:=(Nat.find_spec hex).live
 have hCS:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ E Z):= by
  rintro x (hx|hx)
  . exact hS hx
  . exact Or.inr hx
 have hkeq:k=Nat.find hex:=le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,(NSh.of_sol λ q' hq'=>Nat.find_min hex (by omega)).mono hCS⟩
 have hbd:∀x∈S,x&&&mz Z=x:= by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩|h
  . rw [Nat.and_assoc,Nat.and_self]
  . simp at h;rcases h with rfl|rfl<;>simp
 obtain ⟨h0,h1⟩:=hm.proper hT (nb hp0) (nb hp1) hbd
 have hSW:(S:Set ℕ)⊆WZ E Z:= by
  intro x hx
  rcases hS hx with h|h
  . exact h
  . simp at h;rcases h with rfl|rfl
    . exact absurd hx h0
    . exact absurd hx h1
 have hproj:∀e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:= by
  intro e he
  obtain ⟨⟨a,b⟩,c⟩:=hp2 e he
  exact ⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
 have hno:∀e∈Q,∀q < e.2,¬ Sol Z0 (mz e.1) (tz Z&&&mz e.1) q (C (mz e.1) (Im (mz e.1) S)):= by
  intro e he q hq hs
  have h3:=(hproj e he).1
  rw [tz_sub h3] at hs
  exact hI e he q hq (hs.mono le_rfl (CMn (Im_WZ h3 hSW)))
 have htk:=hm.size.2
 rcases hb with ⟨e,he,hle⟩|hb
 . have h3:=hproj e he
   obtain ⟨q',hq',hs'⟩:=hm.const h3.1 (by rw [tz_sub h3.1];exact h3.2.1) (by rw [tz_sub h3.1];exact h3.2.2)
   exact hno e he q' (by omega) hs'
 have hpw:pwr E Z=0∨pwr E Z∈S:= by
  rcases hE with rfl|⟨e,he,rfl,hraw⟩
  . exact Or.inl rfl
  . by_contra hc
    push Not at hc
    refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
    intro x hx
    obtain ⟨w,hw,rfl⟩:=hSW hx
    simp only [rawL,List.mem_append,List.map_cons,List.map_nil,List.mem_singleton] at hw
    rcases hw with hw|rfl
    . exact Or.inl ⟨w,by simp [rawL,hw],rfl⟩
    . have hx:xw e&&&mz Z∈S:= by simpa using hx
      exact absurd (show pwr [e] Z∈S from hx) hc.2
 obtain ⟨M,hMf,hchk⟩:=hb t (by omega)
 obtain ⟨a1,a2,a3⟩:=aSp (lz Z) (PZ Q) (mz Z) (rawL E)
 set v:=(avl (lz Z) (PZ Q) (mz Z) (rawL E)).filter (λ w=>decide (w.s∈S)) with hv
 have hsub:v.Sublist (avl (lz Z) (PZ Q) (mz Z) (rawL E)):=List.filter_sublist
 have hnd:(v.map W.s).Nodup:= by
  rw [List.Nodup,List.pairwise_map]
  exact (a1.sublist hsub).imp λ h=>Nat.ne_of_gt h
 have hrep:Rep v S:= by
  refine ⟨hnd,Finset.ext λ x=>?_⟩
  rw [List.mem_toFinset,List.mem_map]
  constructor
  . rintro ⟨w,hw,rfl⟩
    rw [hv,List.mem_filter] at hw;simpa using hw.2
  . intro hx
    obtain ⟨w,hw,rfl⟩:=hSW hx
    obtain ⟨w',hw',e⟩:=a3 w hw (λ e=>h0 (e▸hx)) (λ e=>h1 (e▸hx))
    exact ⟨w',by rw [hv,List.mem_filter];exact ⟨hw',by simpa [e] using hx⟩,e⟩
 have hwok:∀w∈v,WOk (PZ Q) w:= by
  intro w hw
  obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact mkW_ok _ _ _
 have hcod:∀w∈v,w.r=RZ E Z w.s:= by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw)
  have:x&&&mz Z∈WZ E Z:=⟨x,hx,rfl⟩
  change 3=RZ E Z (x&&&mz Z)
  rw [RZ,if_pos this]
 have hgood:∀w∈v,Good (lz Z) w.s:= by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact wGd (rLs hE6 hx) Z
 have hPlen:(PZ Q).length=Q.length:= by simp [PZ]
 have hPget:∀j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L-1)).1∧Q.getD j (0,L-1)∈Q:= by
  intro j hj
  rw [hPlen] at hj
  simp [PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ _=>16)) (tz Z):= by
  refine ⟨λ i hi=>lz_lg Z i hi,λ j hj=>?_,?_⟩
  . obtain ⟨e1,e2⟩:=hPget j hj
    have h3:=hproj _ e2
    rw [e1,tz_sub h3.1];exact h3
  . rw [pL_pk,List.length_map,hPlen]
    refine pCg λ j hj=>?_
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have hcl:Cl (PZ Q) (tz Z) (L-1) (λ j=>L-1-(Q.getD j (0,L-1)).2) S:= by
  intro j hj q hq
  obtain ⟨e1,e2⟩:=hPget j hj
  have hq':q+(L-1-(Q.getD j (0,L-1)).2) < L-1:=hq
  rw [e1];exact hno _ e2 q (by omega)
 have hle:=cLe X hrep hwok hcl hm (by omega)
 have hst:StOk (PZ Q) (tz Z) (lz Z) (L-1) (pL (Q.map λ e=>16+(L-1-e.2))-sumc v) v S:= by
  have hspok:∀w∈v,SpOk (lz Z) w:=λ w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact kWs _ _ _
  refine ⟨hrep,hwok,hgood,hspok,_,λ j _=>by omega,hcl,?_⟩
  rw [sEq hwok,pk16,pSb]
  intro j hj;have:=hle j hj;omega
 have hcov:∀i,(lz Z).testBit i=true->(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:= by
  intro i hli
  right
  rw [cvB]
  obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=lz_lg Z i hli
  obtain ⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2
  obtain ⟨w',hw',rfl⟩:=hrep.mem.1 hw
  exact ⟨w',hw',by rw [spB,hli,pEq,hs];rfl⟩
 have hsz:=hm.size.1
 have hcard:=hrep.card
 have hble:Nat.ble v.length (Nat.sub (Nat.succ (L-1)) t)=true:=Nat.ble_eq_true_of_le (by
  change v.length≤L-1+1-t;omega)
 have hhas:hasP (pwr E Z) v=true:=hPk (hpw.imp id λ h=>hrep.mem.1 h)
 have all:∀p∈M,topC (lz Z) (mz Z) (pL (Q.map λ _=>16)) (L-1) p.1 p.2 (L-1) t (pL (Q.map λ e=>16+(L-1-e.2))-sumc v) v=false:= by
  intro p hpM
  have h2:=hchk p hpM
  simp only [chk,frc_eq,st_eq] at h2
  have h3:=aSf (by simp) h2 v hsub hcov
  simp only [stV,bR,hhas,hble,Bool.cond_true] at h3
  exact chS X (f:=λ z r=>topC (lz Z) (mz Z) _ (L-1) p.1 p.2 (L-1) t z r) (λ h=>rfl) hst hm (by omega) h3
 have hmax0:max0 v=0:=max0_zero λ w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);simp [mkW,mkWC]
 refine tCS X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod hmax0 (by omega) hl ?_
 intro q u _ hq _ hs
 rw [RZ_set] at hs
 refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.sol.mono le_rfl ?_)
 rintro x ((hx|hx)|hx)
 . exact Or.inl hx
 . exact Or.inl (hSW hx)
 . exact Or.inr hx
def FF:ℕ:=2^MM-1
lemma ffull:mFl [(FF,1)]=true:= by decide +kernel
noncomputable def okT (E Q:List (ℕ×ℕ)) (Z L:ℕ) (ts:List ℕ):Bool:=ts.all (λ t=>!chk E Q Z (L-1) t FF 1)
noncomputable def okE (E Q:List (ℕ×ℕ)) (e:ℕ×ℕ):Bool:=pOk e.1 Q&&Nat.ble e.2 15&&(Q.any (λ x=>Nat.ble e.2 x.2)||okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q:List (ℕ×ℕ)} {e:ℕ×ℕ} (hE:E=[]∨∃e'∈six,E=[e']∧Imp [] e.1 e.2) (h:okE E Q e=true) (hI:∀e'∈Q,Imp E e'.1 e'.2):Imp E e.1 e.2:= by
 simp only [okE,okT,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,List.all_eq_true,List.mem_range,Bool.not_eq_true'] at h
 refine imp_of hE h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI (h.2.imp (λ ⟨x,hx,hx2⟩=>⟨x,hx,Nat.le_of_ble_eq_true hx2⟩) λ h t ht =>
  ⟨[(FF,1)],ffull,λ p hp=>?_⟩)
 simp only [List.mem_singleton] at hp;subst hp;exact h t ht
def pr (T:List (ℕ×ℕ)) (Z:ℕ):List (ℕ×ℕ):=T.filter (λ e=>Nat.beq (Nat.land Z e.1) Z&&!Nat.beq Z e.1)
lemma okAll {T U:List (ℕ×ℕ)} (h:U.all (λ e=>okE [] (pr T e.1) e)=true)
 (hT:∀e∈T,Imp [] e.1 e.2):∀e∈U,Imp [] e.1 e.2:=λ e he=>imp_okE
 (Or.inl rfl) (List.all_eq_true.1 h e he) (λ e' h'=>hT e' (List.mem_of_mem_filter h'))
lemma apI {E A B:List (ℕ×ℕ)} (ha:∀e∈A,Imp E e.1 e.2) (hb:∀e∈B,Imp E e.1 e.2):∀e∈A++B,Imp E e.1 e.2:=λ e he =>
 (List.mem_append.1 he).elim (ha e) (hb e)
noncomputable def okS (T:List (ℕ×ℕ)) (Z K:ℕ) (p:ℕ×ℕ×ℕ):Bool:=!chk [] (pr T Z) Z K p.1 p.2.1 p.2.2
def selT (M:List (ℕ×ℕ×ℕ)) (t:ℕ):List (ℕ×ℕ):=(M.filter (λ p=>Nat.beq p.1 t)).map Prod.snd
def okP (T:List (ℕ×ℕ)) (Z L:ℕ) (M:List (ℕ×ℕ×ℕ)):Bool:=pOk Z (pr T Z)&&Nat.ble L 15&&(List.range L).all (λ t=>mFl (selT M t))
lemma imp_run {T:List (ℕ×ℕ)} {Z L:ℕ} (M:List (ℕ×ℕ×ℕ)) (hT:∀e∈T,Imp [] e.1 e.2) (hp:okP T Z L M=true) (h:M.all (okS T Z (L-1))=true):Imp [] Z L:= by
 simp only [okP,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hp
 refine imp_of (Or.inl rfl) hp.1.1 (Nat.le_of_ble_eq_true hp.1.2) (λ e he=>hT e (List.mem_of_mem_filter he)) (Or.inr λ t ht=>⟨selT M t,hp.2 t ht,λ p hq=>?_⟩)
 simp only [selT,List.mem_map,List.mem_filter] at hq
 obtain ⟨q,⟨hq1,hq2⟩,rfl⟩:=hq
 have h1:=List.all_eq_true.1 h q hq1
 have h2:q.1=t:=Nat.eq_of_beq_eq_true hq2
 simp only [okS,Bool.not_eq_true'] at h1
 rw [← h2];exact h1
def cut0:List (ℕ×ℕ):=[]
lemma bounds0:∀e∈cut0,Imp [] e.1 e.2:= by simp [cut0]
def f1p0:List (ℕ×ℕ):=[(70,4),(161,4),(289,4),(304,4),(545,4),(546,4),(548,4),(560,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f1p0Ts:f1p0.all (λ e=>okE [] (pr cut0 e.1) e)=true:= by decide +kernel
lemma f1p0Bd:∀e∈f1p0,Imp [] e.1 e.2:=okAll f1p0Ts bounds0
def f1p1:List (ℕ×ℕ):=[(1057,4),(1060,4),(2306,4),(2561,4),(3073,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f1p1Ts:f1p1.all (λ e=>okE [] (pr cut0 e.1) e)=true:= by decide +kernel
lemma f1p1Bd:∀e∈f1p1,Imp [] e.1 e.2:=okAll f1p1Ts bounds0
def cut1:=(f1p0++(f1p1))++cut0
lemma bn1:∀e∈cut1,Imp [] e.1 e.2:=apI (apI f1p0Bd (f1p1Bd)) bounds0
def f2p0:List (ℕ×ℕ):=[(33,7),(544,7),(6,5),(34,5),(36,5),(48,5),(66,5),(68,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f2p0Ts:f2p0.all (λ e=>okE [] (pr cut1 e.1) e)=true:= by decide +kernel
lemma f2p0Bd:∀e∈f2p0,Imp [] e.1 e.2:=okAll f2p0Ts bn1
def f2p1:List (ℕ×ℕ):=[(129,5),(160,5),(257,5),(258,5),(264,6),(272,5),(288,5),(514,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f2p1Ts:f2p1.all (λ e=>okE [] (pr cut1 e.1) e)=true:= by decide +kernel
lemma f2p1Bd:∀e∈f2p1,Imp [] e.1 e.2:=okAll f2p1Ts bn1
def f2p2:List (ℕ×ℕ):=[(516,5),(528,5),(1026,4),(1028,5),(1032,4),(1056,5),(2049,5),(2050,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f2p2Ts:f2p2.all (λ e=>okE [] (pr cut1 e.1) e)=true:= by decide +kernel
lemma f2p2Bd:∀e∈f2p2,Imp [] e.1 e.2:=okAll f2p2Ts bn1
def f2p3:List (ℕ×ℕ):=[(2052,6),(2056,4),(2064,4),(2304,5),(2560,5),(3072,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f2p3Ts:f2p3.all (λ e=>okE [] (pr cut1 e.1) e)=true:= by decide +kernel
lemma f2p3Bd:∀e∈f2p3,Imp [] e.1 e.2:=okAll f2p3Ts bn1
def cut2:=(f2p0++(f2p1++(f2p2++(f2p3))))++cut1
lemma bn2:∀e∈cut2,Imp [] e.1 e.2:=apI (apI f2p0Bd (apI f2p1Bd (apI f2p2Bd (f2p3Bd)))) bn1
def f3p0:List (ℕ×ℕ):=[(2048,9),(2,8),(256,8),(4,8),(16,8),(1024,7),(1,8),(8,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f3p0Ts:f3p0.all (λ e=>okE [] (pr cut2 e.1) e)=true:= by decide +kernel
lemma f3p0Bd:∀e∈f3p0,Imp [] e.1 e.2:=okAll f3p0Ts bn2
def f3p1:List (ℕ×ℕ):=[(32,8),(64,6),(128,6),(512,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f3p1Ts:f3p1.all (λ e=>okE [] (pr cut2 e.1) e)=true:= by decide +kernel
lemma f3p1Bd:∀e∈f3p1,Imp [] e.1 e.2:=okAll f3p1Ts bn2
def cut3:=(f3p0++(f3p1))++cut2
lemma bn3:∀e∈cut3,Imp [] e.1 e.2:=apI (apI f3p0Bd (f3p1Bd)) bn2
lemma Stp.lCt {m T q u S} (h:Stp m T q u S) :
 ∃k t,∃S0:Finset ℕ,k≤q∧t≤u∧u+k≤q+t ∧
  (S0:Set ℕ)⊆S∧Live Z0 m T k t S0:= by
 induction h with
 | @done S h=>exact ⟨0,0,{T},le_rfl,le_rfl,le_rfl,by simpa using h,.stop⟩
 | @un q u S a ha _ ih =>
  obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩:=ih
  by_cases hg:a^^^m∈S1
  . refine ⟨k+1,t+1,insert a (S1.erase (a^^^m)),by omega,by omega,by omega,?_,.un (by rwa [Finset.insert_erase hg])⟩
    intro x hx
    simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    . exact ha
    . exact (hs h1).resolve_left h2
  . exact ⟨k,t,S1,by omega,by omega,by omega,λ x hx=>(hs hx).resolve_left (λ e=>hg (e▸hx)),hl⟩
 | @bi q u S d a b ha hb _ ih =>
  obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  . by_cases hab:a=b
    . subst hab;rw [oSf] at hs
      exact ⟨k,t,S1,by omega,by omega,by omega,λ x hx=>(hs hx).elim (λ e=>e▸ha) id,hl⟩
    refine ⟨k+1,t,insert a (insert b (S1.erase (op d a b))),by omega,by omega,by omega,?_,.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hg])⟩
    intro x hx
    simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    . exact ha
    . exact hb
    . exact (hs h1).resolve_left h2
  . exact ⟨k,t,S1,by omega,by omega,by omega,λ x hx=>(hs hx).resolve_left (λ e=>hg (e▸hx)),hl⟩
namespace BS
noncomputable section core
def nots (f:Nat->Nat->List W->Bool) (l m g e n z q:Nat) (v r:List W):Bool :=
 (List.rec (motive:=λ _=>Bool) (false) (λ a _ ih=>(Bool.rec (motive:=λ _=>Bool) (ih) (true) ((Bool.rec (motive:=λ _=>Bool) ((st (Nat.xor a.s m) (λ s=>(st z (λ z=>ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v=>(Bool.rec (motive:=λ _=>Bool) ((Bool.rec (motive:=λ _=>Bool) (false) (chd (f s) g (λ h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive:=λ _=>Bool) (false) (chd (f s) g (rm1 a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def n0G (f:Nat->Nat->List W->Bool) (l m g e n z q miss o0:Nat) (v r:List W):Bool :=
 List.rec (motive:=λ _=>Bool) false (λ a _ ih=>Bool.rec (motive:=λ _=>Bool) ih true
  (Bool.rec (motive:=λ _=>Bool)
   (Bool.rec (motive:=λ _=>Bool) false
    ((λ okRm=>(λ okKp =>
     Bool.rec (motive:=λ _=>Bool) false
      (st (Nat.xor a.s m) (λ s=>st z (λ z =>
       ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v' =>
        Bool.rec (motive:=λ _=>Bool)
         (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (λ h=>h v') (Nat.sub z a.c)) okKp)
         true
         (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (rm1 a.s v') z) okRm)))))
      (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land (Nat.sub z a.c) g) g) okKp) true okRm))
     (Nat.ble (Nat.succ n) e))
     (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)))
    (Nat.beq (Nat.land a.spN miss) miss))
   false (Nat.beq (Nat.succ a.s) q))) r
def nt0 (f:Nat->Nat->List W->Bool) (l m g e n z q:Nat) (v:List W):Bool :=
 cGW l v 0 0 (λ c0 o0=>n0G f l m g e n z q (Nat.xor l c0) o0 v v)
def ntC (d:Bool) (l:Nat) (f:Nat->Nat->List W->Bool) (m g e n z q:Nat) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool) (nt0 f l m g e n z q v) (nots (λ q z v=>cv true l v (f q z v)) l m g e n z q v v) d
def d2W (w:W):W:=Bool.rec (motive:=λ _=>W) w ⟨w.s,w.a,w.b,w.c,0,w.p,w.q,w.sp0,w.spN⟩ (Nat.beq w.r 2)
def dem2 (v:List W):List W:=List.rec (motive:=λ _=>List W) [] (λ w _ ih=>d2W w :: ih) v
def ls2 (v:List W):Nat:=List.rec (motive:=λ _=>Nat) 0 (λ w _ ih=>Bool.rec (motive:=λ _=>Nat) ih w.s (Nat.beq w.r 2)) v
def mO2 (thr:Nat) (f:Nat->List W->Bool) (m g e n z:Nat) (v:List W) (a c:W) (oa oc:Bool) (s p q x y:Nat):Bool :=
 Bool.rec (motive:=λ _=>Bool) (mR_ 2 f m g e n z v a c oa oc s p q x y) false (Nat.ble s thr)
def n2_ (f:Nat->List W->Bool) (d:Bool) (l m g e n z:Nat) (v:List W) (go:(OD.X->OD.X->Bool)->List OD.X->Bool):Bool :=
 (λ h=>(λ xs=>Bool.rec (motive:=λ _=>Bool) (go (pair (f0 h)) xs)
  (Bool.rec (motive:=λ _=>Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
  (mkX d l (wW0 d l v) v))
 (mR_ 2 f m g e (Nat.pred n) z v)
def pNP (hf ho:OD.X->OD.X->Bool) (xs:List OD.X):Bool :=
 List.rec (motive:=λ _=>List OD.X->List OD.X->Bool) (λ _ _=>false)
  (λ a r ih z0 z3 =>
   Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool) (ih z0 (a :: z3)) true (scan (ho a) z0))
     (Bool.rec (motive:=λ _=>Bool)
      (Bool.rec (motive:=λ _=>Bool) (ih (a :: z0) z3) true (scan (ho a) z3))
      true (scan (ho a) z0))
     (Nat.beq a.w.r 0))
    (Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool)
      (Bool.rec (motive:=λ _=>Bool) (ih z0 z3) true (scan (hf a) z3))
      true (scan (hf a) z0))
     true (scan (hf a) r))
    (Nat.beq a.w.r 2)) xs [] []
def nNP (f:Nat->List W->Bool) (d:Bool) (l m g e n z:Nat) (v:List W):Bool :=
 (λ v1=>(λ thr=>(λ hf=>(λ ho=>(λ xs =>
  Bool.rec (motive:=λ _=>Bool) (pNP (pair (f0 hf)) (pair (f0 ho)) xs)
   (Bool.rec (motive:=λ _=>Bool) (pNP (pair (f1 hf)) (pair (f1 ho)) xs) (pNP (pair (f2 hf)) (pair (f2 ho)) xs) (Nat.ble (Nat.succ n) e))
   (Nat.ble n e))
  (mkX d l (wW0 d l v) v))
  (mO2 thr f m g e (Nat.pred n) z v1))
  (mR_ 2 f m g e (Nat.pred n) z v1))
  (ls2 v))
  (dem2 v)
def mv (F:Nat->Nat->Nat->List W->Bool) (l m g k t z:Nat) (v:List W) (y:Nat):Bool :=
 (λ n=>Bool.rec (motive:=λ _=>Bool) (prd t (λ s=>(λ v'=>ntC (pos s) l (λ q z v=>tst (pos s) l (Nat.sub k s) v (λ y =>
  Bool.rec (motive:=λ _=>Bool) (prd s (λ s=>ntC (pos s) l (λ q' z v=>tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (λ y =>
   node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q')))
   m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v)) true
   (n2_ (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q))))
  m g (Nat.sub (Nat.sub k s) y) n z 0 v') (frz v))) true
  (nNP (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v)) v.length
def look (l m g:Nat) (fuel:Nat):Nat->Nat->Nat->List W->Bool :=
 Nat.rec (motive:=λ _=>Nat->Nat->Nat->List W->Bool) (λ _ _ _ _=>true)
  (λ _ ih k t z v=>Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y=>mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def lk1 (l m g K:Nat) (fuel:Nat):Nat->Nat->Nat->List W->Bool :=
 Nat.rec (motive:=λ _=>Nat->Nat->Nat->List W->Bool) (λ _ _ _ _=>true)
  (λ _ ih k t z v=>Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y =>
   Bool.rec (motive:=λ _=>Bool) (mv (look l m g K) l m g k t z v y) true
    (nodeO (max0 v) (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
def Cl (P:List ℕ) (T k t:ℕ) (b:ℕ->ℕ) (S:Finset ℕ):Prop :=
 ∀j < P.length,∀q u,u≤t->q+b j+t < k+u →
  ¬ Stp (P.getD j 0) (T&&&P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P:List ℕ) (T l k t z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:Rep v S
 wok:∀w∈v,WOk P w
 good:∀w∈v,Good l w.s
 spok:∀w∈v,SpOk l w
 bud:∃b:ℕ->ℕ,(∀j < P.length,b j≤15)∧Cl P T k t b S∧z=pk P.length (λ j=>16+b j-cnt v j)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cLe {k k' t:ℕ} {v:List W} {S:Finset ℕ} {b:ℕ->ℕ} (hr:Rep v S) (hw:∀w∈v,WOk P w)
 (hc:Cl P T k t b S) (hm:Min R m T k' t S) (hk:k'≤k):∀j < P.length,cnt v j≤b j:= by
 intro j hj
 obtain ⟨p1,p2,p3⟩:=X.hP j hj
 obtain ⟨q,u,hu,hq,hs⟩:=hm.projectCount p1 p2 p3
 have hqb:¬ q+b j+t < k+u:=λ h=>hc j hj q u hu h hs
 have:cnt v j≤(S.filter (Cst (P.getD j 0))).card:= by
  have e:cnt v j=(v.filter (λ w=>w.c.testBit (5*j))).length:= by
   clear hr hw
   induction v with
   | nil=>rfl
   | cons w v ih =>
    rw [cCs,ih,List.filter_cons,fl]
    cases w.c.testBit (5*j)<;>simp;omega
  rw [e,← List.length_map W.s,← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
  apply Finset.card_le_card
  intro x hx
  simp only [List.mem_toFinset,List.mem_map,List.mem_filter] at hx
  obtain ⟨w,⟨h1,h2⟩,rfl⟩:=hx
  rw [Finset.mem_filter]
  exact ⟨hr.mem.2 ⟨w,h1,rfl⟩,(hw w h1).cst hj h2⟩
 omega
lemma gOk {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hr:StOk P T l k t z v S) (hm:Min R m T k' t S) (hk:k'≤k) :
 Nat.beq (Nat.land z g) g=true:= by
 obtain ⟨b,hb,hc,hz⟩:=hr.bud
 have hle:=cLe X hr.rep hr.wok hc hm hk
 rw [nl,hz,X.hg,pk_guard];· simp
 intro j hj
 have:=hb j hj;have:=hle j hj;omega
lemma chS {f:ℕ->List W->Bool} {z t k k':ℕ} {r:List W} {S:Finset ℕ}
 {mk:(List W->Bool)->Bool} (hmk:∀h,mk h=h r)
 (hr:StOk P T l k t z r S) (hm:Min R m T k' t S) (hk:k'≤k) (h:chd f g mk z=false):f z r=false:= by
 simp only [chd,bR,st_eq,gOk X hr hm hk,cond_true,hmk] at h
 exact h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {nr k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {d':Bool} {a c:W} {ka kc:Bool}
 (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hb:Bi R d' a.s c.s S S')
 (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v) (hka:ka=decide (a.s∈S')) (hkc:kc=decide (c.s∈S'))
 (hsh:Shp (oWR nr d' a c) a c v ka kc r) :
 StOk P T l k t (z+(a.c&&&c.c)-(opW d' a c).c-(bif ka then a.c else 0)-(bif kc then c.c else 0)) r S' ∧
 (∀da dc:Bool,(da=false->ka=true)->(dc=false->kc=true) →
  Nat.beq (Nat.land (z+(a.c&&&c.c)-(opW d' a c).c-(bif da then 0 else a.c)-(bif dc then 0 else c.c)) g) g=true):= by
 obtain ⟨b,hb15,hcl,hz⟩:=hs.bud
 have hle:=cLe X hs.rep hs.wok hcl hm (by omega)
 have hab:a.s≠c.s:=hb.1
 have hfr:=hb.fresh hl hm.2
 have hfS:(oWR nr d' a c).s∉S:= by rw [oWRs];exact λ h=>hfr (sC _ _ (by simpa using h))
 have wa:=hs.wok a ha;have wc:=hs.wok c hc
 have wo:=oWRo nr d' wa wc
 have hrep:Rep r S':= by
  refine hsh.rep hs.rep ha hc hab hfS λ x=>?_
  obtain ⟨_,U,e1,e2,_⟩:=hb
  rw [oWRs] at hfS ⊢
  rw [e2,Finset.mem_insert]
  constructor
  . rintro (h|h)
    . exact Or.inl h
    . refine Or.inr ⟨by rw [e1];simp [h],?_,?_⟩
      . rintro rfl;rw [hka,e2];simp [h]
      . rintro rfl;rw [hkc,e2];simp [h]
  . rintro (h|⟨h,f1,f2⟩)
    . exact Or.inl h
    . rw [e1] at h;simp only [Finset.mem_insert] at h
      rcases h with h|h|h
      . have:=f1 h;rw [hka,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      . have:=f2 h;rw [hkc,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      . exact Or.inr h
 have hwok:∀w∈r,WOk P w:=λ w hw=>(hsh.mem hw).elim (λ e=>e▸wo) (hs.wok w)
 have hgood:∀w∈r,Good l w.s:=λ w hw=>by
  rcases hsh.mem hw with rfl|h
  . rw [oWRs];exact op_good _ (hs.good a ha) (hs.good c hc)
  . exact hs.good w h
 let b':ℕ->ℕ:=λ j=>b j-max (fl a j) (fl c j)
 have hcl':Cl P T k t b' S':= by
  intro j hj q u hu hq hsol
  have hl1:=hle j hj
  have h2:=cnt_two ha hc hs.rep.1 hab j
  simp only [b'] at hq
  by_cases hkill:a.c.testBit (5*j)=true∨c.c.testBit (5*j)=true
  . refine hcl j hj q u hu ?_ (hb.stepKill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
    have:1≤max (fl a j) (fl c j):= by
     rcases hkill with h|h<;>simp [fl,h]
    have:=flL a j;have:=flL c j;omega
  . push Not at hkill
    refine hcl j hj (q+1) u hu ?_ (hb.stepIm hsol)
    have e1:fl a j=0:= by simp [fl,hkill.1]
    have e2:fl c j=0:= by simp [fl,hkill.2]
    rw [e1,e2] at hq;simp at hq;omega
 have hmin:=hb.min hl hm.2
 have hle':=cLe X hrep hwok hcl' hmin hk
 have num:∀j < P.length,1≤16+b j-cnt v j+fl a j*fl c j∧fl (opW d' a c) j≤1 ∧
  16≤16+b j-cnt v j+fl a j*fl c j-fl (opW d' a c) j∧16+b j-cnt v j+fl a j*fl c j-fl (opW d' a c) j < 32 ∧
  16+b j-cnt v j+fl a j*fl c j-fl (opW d' a c) j-(bif ka then fl a j else 0)-(bif kc then fl c j else 0)=16+b' j-cnt r j:= by
  intro j hj
  have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_two ha hc hs.rep.1 hab j;have q4:=hb15 j hj
  have q5:=hsh.cnt j;have q6:=flL a j;have q7:=flL c j;have q8:fl (oWR nr d' a c) j≤1:=flL (oWR nr d' a c) j
  have eflO:fl (oWR nr d' a c) j=fl (opW d' a c) j:= by simp [fl,oWRc]
  rw [eflO] at q5 q8
  simp only [b'] at q2 ⊢
  generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (opW d' a c) j=fo at *
  interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5 ⊢<;>omega
 have e1:z+(a.c&&&c.c)-(opW d' a c).c=pk P.length (λ j=>16+b j-cnt v j+fl a j*fl c j-fl (opW d' a c) j):= by
  rw [hz,fl_and wa,← oWRc nr,fl_pk wo,pk_add,pSb]
  . exact pCg λ j _=>by simp [fl,oWRc]
  . intro j hj;have:=num j hj;simp [fl,oWRc] at *;omega
 have hspok:∀w∈r,SpOk l w:=λ w hw=>by
  rcases hsh.mem hw with rfl|hw;exact oWRk nr d' (hs.spok a ha) (hs.spok c hc);exact hs.spok w hw
 refine ⟨⟨hrep,hwok,hgood,hspok,b',λ j hj=>?_,hcl',?_⟩,?_⟩
 . have:=hb15 j hj;simp only [b'];omega
 . rw [e1]
   have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):= by
    cases ka
    . simp [pk]
    . exact fl_pk wa
   have ec:(bif kc then c.c else 0)=pk P.length (λ j=>bif kc then fl c j else 0):= by
    cases kc
    . simp [pk]
    . exact fl_pk wc
   have le1:∀j,(bif ka then fl a j else 0)≤1:=λ j=>by cases ka<;>simp [flL]
   have le2:∀j,(bif kc then fl c j else 0)≤1:=λ j=>by cases kc<;>simp [flL]
   rw [ea,ec,pSb,pSb]
   . exact pCg λ j hj=>(num j hj).2.2.2.2
   . intro j hj;have:=num j hj;have:=le1 j;have:=le2 j;omega
   . intro j hj;have:=num j hj;have:=le1 j;omega
 . intro da dc hda hdc
   have e2:(bif da then 0 else a.c)=pk P.length (λ j=>bif da then 0 else fl a j):= by cases da with|false=>exact fl_pk wa|true=>simp [pk]
   have e3:(bif dc then 0 else c.c)=pk P.length (λ j=>bif dc then 0 else fl c j):= by cases dc with|false=>exact fl_pk wc|true=>simp [pk]
   rw [e1,e2,e3,pSb,pSb,nl,X.hg,pk_guard];· simp
   . intro j hj;have q2:=hle' j hj;have q4:=hb15 j hj;have q6:=flL a j;have q7:=flL c j
     have hn:=num j hj;simp only [b'] at q2 hn
     cases da<;>cases dc<;>cases ka<;>cases kc<;>simp at hda hdc hn ⊢<;>omega
   . intro j hj;have:=num j hj;have:=flL a j;have:=flL c j;cases da<;>cases dc<;>simp<;>omega
   . intro j hj;have:=num j hj;have:=flL a j;cases da<;>simp<;>omega
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z:ℕ} {r:List W} {S:Finset ℕ} (hr:StOk P T l k t z r S) (hm:Min R m T k' t S) (hk:k'≤k)
 (hn:r.length+t=k+1):rUW (pos' t) (wst (pos' t) l r) r []=false:= by
 cases hrect:rUW (pos' t) (wst (pos' t) l r) r [] with
 | false=>rfl
 | true =>
  exfalso
  have hs:=hm.size
  have hcard:=hr.rep.card
  have hpos:0 < S.card:=hm.1.pos
  have htight:S.card+t=k'+1:= by omega
  rw [rWf hr.spok] at hrect;· simp at hrect
  . have hnd:r.Pairwise (λ a b=>a.s≠b.s):=List.pairwise_map.1 hr.rep.1
    refine hnd.imp_of_mem λ {a b} ha hb' hab=>?_
    by_contra hhit
    rw [Bool.not_eq_false] at hhit
    obtain ⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hit_spec hhit
    have hu:∀w,∀i,(Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i=true->AA.testBit i=true:= by
     intro w i hi
     simp only [nl,Nat.testBit_and,spB,Bool.and_eq_true] at hi
     exact (X.lg i hi.1.1).2
    obtain ⟨i2,b1,b2,b3⟩:=flS sXo (hu b.s) hs1 x1
    obtain ⟨i1,a1,a2,a3⟩:=flS sXo (hu a.s) hs1 x2
    obtain ⟨j2,d1,d2,d3⟩:=flS sYo (hu b.s) hs2 y1
    obtain ⟨j1,c1,c2,c3⟩:=flS sYo (hu a.s) hs2 y2
    obtain ⟨l1,u1⟩:=uq_of hr.rep ha a3
    obtain ⟨l2,u2⟩:=uq_of hr.rep hb' b3
    obtain ⟨l3,u3⟩:=uq_of hr.rep ha c3
    obtain ⟨l4,u4⟩:=uq_of hr.rep hb' d3
    have g1:∀w∈S,w.testBit i1=w.testBit i2:= by
     intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
     exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
    have g2:∀w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):= by
     intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
     exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
    have ma:=hr.rep.mem.2 ⟨a,ha,rfl⟩
    have mb:=hr.rep.mem.2 ⟨b,hb',rfl⟩
    rcases Nat.eq_zero_or_pos t with rfl|htp
    . have hd':pos' 0=false:= by simp [pos']
      rw [hd'] at u1 u2 u3 u4
      exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
       ma mb hab g1 g2 u1 u2 u3 u4
    . have hd':pos' t=true:= by simp [pos',htp]
      rw [hd'] at u1 u2 u3 u4
      exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
       ma mb hab g1 g2 u1 u2 u3 u4
  . simp
lemma hit_ht {k t z:ℕ} {r:List W} {S:Finset ℕ} {d:Bool} (hr:StOk P T l k t z r S) {a b:W} (ha:a∈r) (hb:b∈r)
 (h:hit (flag2 d l (wst d l r) a) (flag2 d l (wst d l r) b)=true):Ht NN m T d S a.s b.s:= by
 obtain ⟨ua,pa,efa,hua⟩:=f2p hr.rep ha
 obtain ⟨ub,pb,efb,hub⟩:=f2p hr.rep hb
 rw [efa,efb] at h
 obtain ⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hit_spec h
 have hAa:∀i,ua.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (hua i hi).1).2
 have hAb:∀i,ub.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (hub i hi).1).2
 obtain ⟨i1,a1,a2,a3⟩:=flS sXo hAa hs1 x1
 obtain ⟨i2,b1,b2,b3⟩:=flS sXo hAb hs1 x2
 obtain ⟨j1,c1,c2,c3⟩:=flS sYo hAa hs2 y1
 obtain ⟨j2,d1,d2,d3⟩:=flS sYo hAb hs2 y2
 obtain ⟨l1,u1,p1⟩:=hua i1 a3
 obtain ⟨l2,u2,p2⟩:=hub i2 b3
 obtain ⟨l3,u3,p3⟩:=hua j1 c3
 obtain ⟨l4,u4,p4⟩:=hub j2 d3
 refine ⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw [p1,p3],by rw [p2,p4]⟩
 . intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
   exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
 . intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
   exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma tsS {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S) (hm:Min R m T k' t S) (hk:k'≤k) :
 ∃y,(∀F:ℕ->Bool,tst (pos' t) l (k+1-t) v F=F y)∧(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):= by
 have hsz:=hm.size;have hcard:=hs.rep.card
 let d:=pos' t;let o:=wst d l v
 let v':=v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0))
 let F0:W->ℕ:=λ w=>flag2 d l o w
 have hv'_sub:v'.Sublist v:=List.filter_sublist
 have hchr:∃(x:ℕ) (f:ℕ->ℕ),S.card+t+x=k'+1∧(∀a∈S,f a≤x) ∧
  v'.Pairwise (λ a b=>hit (F0 a) (F0 b)=true->f a.s≠f b.s):= by
  obtain ⟨x,f,q1,q2,q3⟩:=chrom (N:=NN) (e:=d) hm.1 hm.2 (by
   rcases Nat.eq_zero_or_pos t with h|h;exact Or.inr h;exact Or.inl (by simp [d,pos',h]))
  have hnd:v.Pairwise (λ a b=>a.s≠b.s):=List.pairwise_map.1 hs.rep.1
  refine ⟨x,f,q1,q2,(hnd.sublist hv'_sub).imp_of_mem λ {a b} ha hb hab hh=>?_⟩
  exact q3 a.s (hs.rep.mem.2 ⟨a,hv'_sub.subset ha,rfl⟩) b.s (hs.rep.mem.2 ⟨b,hv'_sub.subset hb,rfl⟩) hab (hit_ht X hs (hv'_sub.subset ha) (hv'_sub.subset hb) hh)
 have e:∀F:ℕ->Bool,tst (pos' t) l (k+1-t) v F =
  bif Nat.beq v.length (k+1-t) then (bif rUW (pos' t) o v [] then false else F 0) else
  (bif Nat.beq (v.length+1) (k+1-t) then
   (bif iL2 (v'.map F0) then F 0 else
    (λ r=>bif Nat.beq r 0 then false else bif Nat.beq r 1 then F 0 else F 1) (bRN (v'.map F0) [])) else
  (bif Nat.beq (v.length+2) (k+1-t) then (bif Nat.ble 4 v.length then (bif clq4 (v'.map F0) then false else F 0) else F 0) else
  (bif Nat.beq (v.length+3) (k+1-t) then (bif Nat.ble 5 v.length then (bif clq5 (v'.map F0) then false else F 0) else F 0) else
  (bif Nat.beq (v.length+4) (k+1-t) then (bif Nat.ble 6 v.length then (bif clq6 (v'.map F0) then false else F 0) else F 0) else F 0)))):= by
  intro F;unfold tst;simp only [wWe hs.spok,fWe hs.spok,bR];rfl
 cases h1:Nat.beq v.length (k+1-t) with
 | true =>
  have h1':=Nat.eq_of_beq_eq_true h1
  have hr:=rect_ok X hs hm hk (by omega)
  exact ⟨0,λ F=>by rw [e,h1,hr];rfl,Or.inl rfl⟩
 | false =>
  cases h2:Nat.beq (v.length+1) (k+1-t) with
  | true =>
   have h2':=Nat.eq_of_beq_eq_true h2
   cases hle2:iL2 (v'.map F0) with
   | true=>exact ⟨0,λ F=>by rw [e,h1,h2,hle2];rfl,Or.inl rfl⟩
   | false =>
    obtain ⟨x,f,q1,q2,q3⟩:=hchr
    have hpw_rev:v'.Pairwise (λ a b=>hit (F0 b) (F0 a)=true->f b.s≠f a.s) :=
     q3.imp λ h hh=>Ne.symm (h (by rwa [hSy]))
    have hnd':(v'++[]).Nodup:= by simpa using hs.rep.nodup.sublist hv'_sub
    obtain ⟨cs,hcsOk,hbip⟩:=bRs (F0:=F0) (col:=f) v' [] [] (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega)
     ⟨[],List.Forall₂.nil,List.nodup_nil,by simp⟩ hnd' (by simp) hpw_rev
    cases hst:sNG cs false with
    | true=>exact ⟨0,λ F=>by rw [e,h1,h2,hle2,hbip,hst];rfl,Or.inl rfl⟩
    | false =>
     refine ⟨1,λ F=>by rw [e,h1,h2,hle2,hbip,hst];rfl,Or.inr ⟨rfl,by omega,nka hm (by omega) λ a ha=>?_⟩⟩
     obtain ⟨wa,hwa,rfl⟩:=hs.rep.mem.1 ha
     obtain ⟨ws,hcw,hndws,hrws⟩:=hcsOk
     obtain ⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=sNGf cs ws false wa hcw hndws hrws (by simp) hst
     have hpv:p∈v:=hv'_sub.subset (by simpa using hp)
     have hqv:q∈v:=hv'_sub.subset (by simpa using hq)
     exact ⟨p.s,q.s,hs.rep.mem.2 ⟨p,hpv,rfl⟩,hs.rep.mem.2 ⟨q,hqv,rfl⟩,
      λ eq=>hpq (hs.rep.inj hpv hqv eq),λ eq=>hpw (hs.rep.inj hpv hwa eq),
      λ eq=>hqw (hs.rep.inj hqv hwa eq),hit_ht X hs hpv hqv hh⟩
  | false =>
   cases h3:Nat.beq (v.length+2) (k+1-t) with
   | true =>
    have h3':=Nat.eq_of_beq_eq_true h3;obtain ⟨x,f,q1,q2,q3⟩:=hchr
    have hcl:clq4 (v'.map F0)=false:=clq4_col (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega) q3
    exact ⟨0,λ F=>by rw [e,h1,h2,h3];cases Nat.ble 4 v.length<;>simp [hcl],Or.inl rfl⟩
   | false =>
    cases h4:Nat.beq (v.length+3) (k+1-t) with
    | true =>
     have h4':=Nat.eq_of_beq_eq_true h4;obtain ⟨x,f,q1,q2,q3⟩:=hchr
     have hcl:clq5 (v'.map F0)=false:=clq5_col (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega) q3
     exact ⟨0,λ F=>by rw [e,h1,h2,h3,h4];cases Nat.ble 5 v.length<;>simp [hcl],Or.inl rfl⟩
    | false =>
     cases h5:Nat.beq (v.length+4) (k+1-t) with
     | true =>
      have h5':=Nat.eq_of_beq_eq_true h5;obtain ⟨x,f,q1,q2,q3⟩:=hchr
      have hcl:clq6 (v'.map F0)=false:=clq6_col (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega) q3
      exact ⟨0,λ F=>by rw [e,h1,h2,h3,h4,h5];cases Nat.ble 6 v.length<;>simp [hcl],Or.inl rfl⟩
     | false=>exact ⟨0,λ F=>by rw [e,h1,h2,h3,h4,h5];rfl,Or.inl rfl⟩
lemma cv_ok {t k k' z:ℕ} {v:List W} {S:Finset ℕ} {b:Bool} (hs:StOk P T l k t z v S) (hl:Live R m T k' t S)
 (h:cv (pos' t) l v b=false):b=false:= by
 have hcov:Nat.beq (cov (pos' t) l v) l=true:= by
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq;intro i
  cases hli:l.testBit i with
  | false =>
   by_contra hc
   obtain ⟨w,_,hw⟩:=(cvB _ _ _ _).1 (by simpa using hc)
   rw [spB,hli] at hw;simp at hw
  | true =>
   rw [cvB]
   obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i hli
   obtain ⟨w,hw,hs1⟩:=hl.cov m1 m2 t1 t2
   obtain ⟨w',hw',rfl⟩:=hs.rep.mem.1 hw
   exact ⟨w',hw',by rw [spB,hli,hs1];rfl⟩
 simp only [cv,bR,hcov,cond_true] at h
 cases hp:pos' t<;>rw [hp] at h<;>simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gSm {nr:ℕ} {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
 (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v)
 (hp:mF n e (mR_ nr f m g e (Nat.pred n) z v) a c (Nat.beq (dfc d d' l (wst d l v) a c) 0) (Nat.beq (dfc d d' l (wst d l v) c a) 0) (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b=false) :
 ∃z' r,f z' r=false∧StOk P T l k t z' r S'∧∀w∈r,w=oWR nr d' a c∨w∈v:= by
 subst hd hn
 have hmin:=hb.min hl hm.2
 have hpos:=hl.pos
 have hfr:=hb.fresh hl hm.2
 have hosS:∀w∈v,w.s≠(oWR nr d' a c).s:=λ w hw e=>hfr (by rw [← oWRs nr,← e];exact sC _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have ho0:(opW d' a c).s≠0:=λ e=>hfr (by rw [← oWs2,e];simp [C])
 have ho1:(opW d' a c).s≠m:=λ e=>hfr (by rw [← oWs2,e];simp [C])
 obtain ⟨r0,hr0,hins⟩:=iSp (oWR nr d' a c) v hosS
 obtain ⟨s1,s2,s3,s4⟩:=shA hosS hr0 hs.rep.1 ha hc hb.1
 generalize hoa:Nat.beq (dfc (pos' t) d' l (wst (pos' t) l v) a c) 0=da at hp
 generalize hoc:Nat.beq (dfc (pos' t) d' l (wst (pos' t) l v) c a) 0=dc at hp
 have filt:∀{x y:W},(∀i,(Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i=true->bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) →
  dfc (pos' t) d' l (wst (pos' t) l v) x y=0:= by
  intro x y hu;unfold dfc;generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)=u at *
  cases d'
  . simp only [Bool.cond_false,nl,nx] at hu ⊢;apply Nat.eq_of_testBit_eq;intro i;have:=hu i;rw [Nat.testBit_xor,Nat.testBit_and];cases h1:u.testBit i<;>simp_all
  . simp only [Bool.cond_true,nl,nsr] at hu ⊢;apply Nat.eq_of_testBit_eq;intro i;have:=hu i;rw [Nat.testBit_and,Nat.testBit_shiftRight];cases h1:u.testBit i<;>simp_all
 have fa:a.s∉S'->da=true:=λ h=>by rw [← hoa,filt λ i hi=>drop_ok X hs.rep hb hl ha h hi];rfl
 have fc:c.s∉S'->dc=true:=λ h=>by rw [← hoc,filt λ i hi=>drop_ok X hs.rep hb.symm hl hc h hi];rfl
 have hv2:2≤v.length:= by
  rw [← hs.rep.card];have:({a.s,c.s}:Finset ℕ)⊆S:= by intro x hx;simp at hx;rcases hx with rfl|rfl;exacts [hb.sub.1,hb.sub.2.1]
  have h2:=Finset.card_le_card this;rwa [Finset.card_pair hb.1] at h2
 have hpr:Nat.pred v.length+1=v.length:= by simp [Nat.pred_eq_sub_one];omega
 have main:∀{ka kc:Bool} {r:List W},ka=decide (a.s∈S')->kc=decide (c.s∈S')->Shp (oWR nr d' a c) a c v ka kc r →
  r.length=S'.card∧StOk P T l k t (z+(a.c&&&c.c)-(opW d' a c).c-(bif ka then a.c else 0)-(bif kc then c.c else 0)) r S' ∧
  ∀w∈r,w=oWR nr d' a c∨w∈v:= by
  intro ka kc r h1 h2 h3;have:=(bi_st X hs hm hk hb hl ha hc h1 h2 h3).1;exact ⟨this.rep.card.symm,this,λ w hw=>h3.mem hw⟩
 have fin:∀{z':ℕ} {r:List W} {mk:(List W->Bool)->Bool},(∀h,mk h=h r)->StOk P T l k t z' r S'->(∀w∈r,w=oWR nr d' a c∨w∈v) →
  chd f g mk z'=false->∃z' r,f z' r=false∧StOk P T l k t z' r S'∧∀w∈r,w=oWR nr d' a c∨w∈v :=
  λ {z' r mk} h1 h2 h3 h4=>⟨z',r,chS X h1 h2 hmin hk h4,h2,h3⟩
 by_cases q1:a.s∈S'<;>by_cases q2:c.s∈S'
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s4;have hlen:=s4.len;simp at hlen
   have hg_:=(bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
   have hza:Nat.beq (Nat.land (z+(a.c&&&c.c)-(opW d' a c).c-a.c) g) g=true:= by simpa using hg_ false true (λ _=>rfl) (λ h=>by simp at h)
   have hmid:=mRf (mFf hp (λ h=>by omega) (λ h=>by omega)) ho0 ho1 (hg_ da dc (λ _=>rfl) (λ _=>rfl)) hins
   exact fin (λ _=>rfl) c3 c4 ((kF0 hmid).2.2.2 (by omega) hza)
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s2;have hlen:=s2.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hg_:=(bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
   have hza:Nat.beq (Nat.land (z+(a.c&&&c.c)-(opW d' a c).c-a.c) g) g=true:= by simpa using hg_ false true (λ _=>rfl) (λ h=>by simp at h)
   have hmid:=mRf (mFf hp (λ h=>by omega) (λ h=>Or.inr (fc q2))) ho0 ho1 (hg_ da dc (λ _=>rfl) (λ h=>by rw [fc q2] at h;simp at h)) hins
   have hk1:=(kF0 hmid).2.1 (fc q2) (by omega) hza;rw [rm1_eq] at hk1;exact ⟨_,_,hk1,by simpa using c3,c4⟩
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s3;have hlen:=s3.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hg_:=(bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
   have hmid:=mRf (mFf hp (λ h=>by omega) (λ h=>Or.inl (fa q1))) ho0 ho1 (hg_ da dc (λ h=>by rw [fa q1] at h;simp at h) (λ _=>rfl)) hins
   exact fin (λ h=>rm1_eq _ _ h) (by simpa using c3) c4 ((kF0 hmid).2.2.1 (fa q1) (by omega))
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s1;have hlen:=s1.len;simp only [Bool.cond_false] at hlen
   have hg_:=(bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
   have hmid:=mRf (mFf hp (λ h=>⟨fa q1,fc q2⟩) (λ h=>Or.inl (fa q1))) ho0 ho1 (hg_ da dc (λ h=>by rw [fa q1] at h;simp at h) (λ h=>by rw [fc q2] at h;simp at h)) hins
   have hk1:=(kF0 hmid).1 (fa q1) (fc q2);rw [rm_eq] at hk1;exact ⟨_,_,hk1,by simpa using c3,c4⟩
lemma gSd {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
 (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v)
 (hp:pair (mF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false) :
 ∃z' r,f z' r=false∧StOk P T l k t z' r S'∧∀w∈r,w=opW d' a c∨w∈v :=
 gSm X (nr:=0) hs hm hk hd hn hSe hb hl ha hc (pF0 (hs.spok a ha) (hs.spok c hc) hp d')
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {a:W} {ka:Bool}
 (hs:StOk P T l (k+1) (t+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k'≤k) (hb:Un m a.s S S')
 (hl:Live R m T k' t S') (ha:a∈v) (hka:ka=decide (a.s∈S'))
 (hsh:bif ka then r.Perm (notW l m a :: v) else (a :: r).Perm (notW l m a :: v)) :
 StOk P T l k t (z-(bif ka then a.c else 0)) r S':= by
 obtain ⟨b,hb15,hcl,hz⟩:=hs.bud
 have hle:=cLe X hs.rep hs.wok hcl hm (by omega)
 have hfr:=hb.fresh hl hm.2
 have hfS:a.s^^^m∉S:=λ h=>hfr (sC _ _ (by simpa using h))
 have wa:=hs.wok a ha
 have haS:a.s∈S:=hb.sub.1
 have wo:WOk P (notW l m a):= by
  refine ⟨wa.pb,wa.pa,by rw [Nat.or_comm];exact wa.ec,λ j hj h=>?_,λ j hj h=>?_⟩
  . change (a.s^^^m)&&&_=_
    rw [aNg (X.hP j hj).1,wa.cb j hj h];simp
  . change (a.s^^^m)&&&_=_
    rw [aNg (X.hP j hj).1,wa.ca j hj h];simp
 have hov:((notW l m a :: v).map W.s).Nodup:= by
  simp only [List.map_cons,List.nodup_cons]
  refine ⟨λ hm=>hfS ?_,hs.rep.1⟩
  rw [← hs.rep.2];simpa [notW] using hm
 have hov2:∀x,x∈(notW l m a :: v).map W.s↔x=a.s^^^m∨x∈S:=λ x=>by
  rw [← hs.rep.2];simp [notW]
 have hS':∀x,x∈S'↔x=a.s^^^m∨(x∈S∧(x=a.s->ka=true)):= by
  intro x
  obtain ⟨U,e1,e2⟩:=hb
  rw [e2,Finset.mem_insert]
  constructor
  . rintro (h|h)
    . exact Or.inl h
    . refine Or.inr ⟨by rw [e1];simp [h],?_⟩
      rintro rfl;rw [hka,e2];simp [h]
  . rintro (h|⟨h,f1⟩)
    . exact Or.inl h
    . rw [e1] at h;simp only [Finset.mem_insert] at h
      rcases h with h|h
      . have:=f1 h;rw [hka,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      . exact Or.inr h
 have hne:a.s≠a.s^^^m:=λ e=>hfS (e▸haS)
 have hrep:Rep r S':= by
  cases hkk:ka with
  | true =>
   rw [hkk] at hsh hS'
   have hn:=(hsh.map W.s).nodup_iff.2 hov
   refine ⟨hn,Finset.ext λ x=>?_⟩
   rw [List.mem_toFinset,(hsh.map W.s).mem_iff,hov2,hS'];simp
  | false =>
   rw [hkk] at hsh hS'
   have hn:=(hsh.map W.s).nodup_iff.2 hov
   simp only [List.map_cons,List.nodup_cons] at hn
   refine ⟨hn.2,Finset.ext λ x=>?_⟩
   have hx:=(hsh.map W.s).mem_iff (a:=x)
   rw [hov2] at hx;simp only [List.map_cons,List.mem_cons] at hx
   rw [List.mem_toFinset,hS']
   constructor
   . intro h1
     rcases hx.1 (Or.inr h1) with e|e
     . exact Or.inl e
     . exact Or.inr ⟨e,λ e=>absurd (e▸h1) hn.1⟩
   . rintro (e|⟨e,f1⟩)
     . exact (hx.2 (Or.inl e)).resolve_left λ e'=>hne (e'.symm.trans e)
     . exact (hx.2 (Or.inr e)).resolve_left λ e'=>by simpa using f1 e'
 have hmem:∀w∈r,w=notW l m a∨w∈v:= by
  intro w hw
  have:w∈notW l m a :: v:= by
   cases hkk:ka<;>rw [hkk] at hsh
   . exact List.Perm.subset hsh (by simp [hw])
   . exact List.Perm.subset hsh hw
  simpa using this
 have hcnt:∀j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:= by
  intro j
  have ef:fl (notW l m a) j=fl a j:=rfl
  cases hkk:ka<;>rw [hkk] at hsh
  . have:=cPm hsh j;simp only [cCs,ef] at this;simp;omega
  . have:=cPm hsh j;simp only [cCs,ef] at this;simp;omega
 have hwok:∀w∈r,WOk P w:=λ w hw=>(hmem w hw).elim (λ e=>e▸wo) (hs.wok w)
 have hgood:∀w∈r,Good l w.s:=λ w hw=>by
  rcases hmem w hw with rfl|h
  . have hg:=hs.good a ha
    refine ⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
    . change (a.s^^^m).testBit i=(a.s^^^m).testBit j
      rw [Nat.testBit_xor,Nat.testBit_xor,hg.1 i j h h1 h2,(X.lg i h1).1.1,(X.lg j h2).1.1]
    . change (a.s^^^m).testBit (NN+i)=(a.s^^^m).testBit (NN+j)
      rw [Nat.testBit_xor,Nat.testBit_xor,hg.2 i j h h1 h2,(X.lg i h1).1.2.1,(X.lg j h2).1.2.1]
  . exact hs.good w h
 let b':ℕ->ℕ:=b
 have hcl':Cl P T k t b' S':= by
  intro j hj q u hu hq hsol
  by_cases hkill:a.c.testBit (5*j)=true
  . exact hcl j hj q u (by omega) (by dsimp [b'] at hq;omega)
     (hb.stepKill (X.hP j hj).1 (wa.cst hj hkill) hsol)
  . exact hcl j hj (q+1) (u+1) (by omega) (by dsimp [b'] at hq;omega)
     (hb.stepIm (X.hP j hj).1 hsol)
 have hle':=cLe X hrep hwok hcl' (hb.min hl hm.2) hk
 have hspok:∀w∈r,SpOk l w:=λ w hw=>by
  rcases hmem w hw with rfl|hw;exact nWs (λ i hi=>⟨(X.lg i hi).1.1,(X.lg i hi).1.2.1⟩) (hs.spok a ha);exact hs.spok w hw
 refine ⟨hrep,hwok,hgood,hspok,b',λ j hj=>?_,hcl',?_⟩
 . have:=hb15 j hj;simp only [b'];omega
 . have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):= by
    cases ka
    . simp [pk]
    . exact fl_pk wa
   have le1:∀j,(bif ka then fl a j else 0)≤1:=λ j=>by cases ka<;>simp [flL]
   rw [ea,hz]
   rw [pSb]
   . refine pCg λ j hj=>?_
     have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_one ha hs.rep.1 j;have q4:=hb15 j hj
     have q5:=hcnt j;have q6:=flL a j
     simp only [b'] at q2 ⊢
     cases ka<;>simp at q5 ⊢<;>omega
   . intro j hj;have:=hle j hj;have:=le1 j;omega
end sound
lemma nf0 {f:ℕ->ℕ->List W->Bool} {l m g e n z q:ℕ} {v r:List W} (h:nots f l m g e n z q v r=false)
 {a:W} (ha:a∈r) (hq:a.s+1≠q):ins (notW l m a) v (λ v =>
  (bif (bif Nat.ble n e then chd (f (a.s^^^m)) g (rm1 a.s v) z else false) then true else
  (bif Nat.ble (n+1) e then chd (f (a.s^^^m)) g (λ h=>h v) (z-a.c) else false)))=false:= by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change (Bool.rec (motive:=λ _=>Bool) (nots f l m g e n z q v r) true (Bool.rec (motive:=λ _=>Bool)
   (st (Nat.xor w.s m) (λ s=>st z (λ z=>ins ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (λ v =>
    Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false
     (chd (f s) g (λ h=>h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
     (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (rm1 w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)):Bool)=false at h
  rw [bR,bR] at h
  simp only [st_eq,bR] at h
  simp only [List.mem_cons] at ha
  rcases ha with rfl|ha
  . rw [Bool.eq_false_iff.2 λ h=>hq (Nat.eq_of_beq_eq_true h),Bool.cond_false] at h
    cases hh:ins (notW l m a) v (λ v =>
     (bif (bif Nat.ble n e then chd (f (a.s^^^m)) g (rm1 a.s v) z else false) then true else
     (bif Nat.ble (n+1) e then chd (f (a.s^^^m)) g (λ h=>h v) (z-a.c) else false))) with
    | false=>rfl
    | true =>
     have h:(bif ins (notW l m a) v (λ v =>
      (bif (bif Nat.ble n e then chd (f (a.s^^^m)) g (rm1 a.s v) z else false) then true else
      (bif Nat.ble (n+1) e then chd (f (a.s^^^m)) g (λ h=>h v) (z-a.c) else false))) then true
      else nots f l m g e n z q v r)=false:=h
     rw [hh] at h;simp at h
  . refine ih ?_ ha
    revert h
    cases nots f l m g e n z q v r<;>simp
lemma n0Gf {f:ℕ->ℕ->List W->Bool} {l m g e n z q miss o0:ℕ} {v r:List W}
 (h:n0G f l m g e n z q miss o0 v r=false) {a:W} (ha:a∈r) (hq:a.s+1≠q)
 (hmiss:Nat.beq (Nat.land a.spN miss) miss=true) :
 (Nat.ble n e=true->Nat.beq (Nat.land a.sp0 o0) 0=true →
  ins (notW l m a) v (λ v'=>chd (f (a.s^^^m)) g (rm1 a.s v') z)=false) ∧
 (Nat.ble (n+1) e=true->Nat.beq (Nat.land (z-a.c) g) g=true →
  ins (notW l m a) v (λ v'=>chd (f (a.s^^^m)) g (λ h=>h v') (z-a.c))=false):= by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change (Bool.rec (motive:=λ _=>Bool) (n0G f l m g e n z q miss o0 v r) true
   (Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool) false
     ((λ okRm=>(λ okKp =>
      Bool.rec (motive:=λ _=>Bool) false
       (st (Nat.xor w.s m) (λ s=>st z (λ z =>
        ins ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (λ v' =>
         Bool.rec (motive:=λ _=>Bool)
          (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (λ h=>h v') (Nat.sub z w.c)) okKp)
          true
          (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (rm1 w.s v') z) okRm)))))
       (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land (Nat.sub z w.c) g) g) okKp) true okRm))
      (Nat.ble (Nat.succ n) e))
      (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land w.sp0 o0) 0) (Nat.ble n e)))
     (Nat.beq (Nat.land w.spN miss) miss))
    false (Nat.beq (Nat.succ w.s) q)):Bool)=false at h
  rw [bR] at h;simp only [List.mem_cons] at ha
  rcases ha with rfl|ha
  . have hq0:Nat.beq (Nat.succ a.s) q=false:=Bool.eq_false_iff.2 λ e=>hq (Nat.eq_of_beq_eq_true e)
    have h1:(Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool) false
      ((λ okRm=>(λ okKp =>
       Bool.rec (motive:=λ _=>Bool) false
        (st (Nat.xor a.s m) (λ s=>st z (λ z =>
         ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v' =>
          Bool.rec (motive:=λ _=>Bool)
           (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (λ h=>h v') (Nat.sub z a.c)) okKp)
           true
           (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (rm1 a.s v') z) okRm)))))
        (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land (Nat.sub z a.c) g) g) okKp) true okRm))
       (Nat.ble (Nat.succ n) e))
       (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)))
      (Nat.beq (Nat.land a.spN miss) miss))
     false (Nat.beq (Nat.succ a.s) q):Bool)=false:= by revert h;cases n0G f l m g e n z q miss o0 v r<;>simp
    rw [hq0] at h1;dsimp only at h1;rw [hmiss] at h1;dsimp only at h1
    constructor
    . intro hne hrm
      rw [hne] at h1;dsimp only at h1;rw [hrm] at h1;dsimp only [st_eq] at h1
      by_contra hc
      have hbad:=iMn (P2:=λ v'=>Bool.rec (motive:=λ _=>Bool)
       (Bool.rec (motive:=λ _=>Bool) false (chd (f (a.s^^^m)) g (λ h=>h v') (z-a.c)) (Nat.ble (Nat.succ n) e))
       true (chd (f (a.s^^^m)) g (rm1 a.s v') z))
       (λ v' hv'=>by rw [bR,hv',Bool.cond_true]) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (hbad.symm.trans h1)
    . intro hkp hgd
      have hkp':Nat.ble (Nat.succ n) e=true:=hkp
      have hgd':Nat.beq (Nat.land (Nat.sub z a.c) g) g=true:=hgd
      rw [hkp'] at h1;dsimp only at h1;rw [hgd'] at h1
      have hor:Bool.rec (motive:=λ _=>Bool) true true (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))=true:= by
       cases Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)<;>rfl
      rw [hor] at h1;dsimp only [st_eq] at h1
      by_contra hc
      have hbad:=iMn (P2:=λ v'=>Bool.rec (motive:=λ _=>Bool)
       (chd (f (a.s^^^m)) g (λ h=>h v') (z-a.c)) true
       (Bool.rec (motive:=λ _=>Bool) false (chd (f (a.s^^^m)) g (rm1 a.s v') z)
        (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))))
       (λ v' hv'=>by
        rw [hv']
        cases Bool.rec (motive:=λ _=>Bool) false (chd (f (a.s^^^m)) g (rm1 a.s v') z)
         (Bool.rec (motive:=λ _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))<;>rfl) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (hbad.symm.trans h1)
  . refine ih ?_ ha
    revert h;cases n0G f l m g e n z q miss o0 v r<;>simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma ns0 {f:ℕ->ℕ->List W->Bool} {e n z q t k k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
 (hs:StOk P T l (k+1) (t+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k'≤k) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Un m a.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hq:a.s+1≠q) {rr:List W} (har':a∈rr)
 (hp:nots f l m g e n z q v rr=false):∃z' r,f (a.s^^^m) z' r=false∧StOk P T l k t z' r S'∧∀w∈r,w=notW l m a∨w∈v:= by
 subst hn
 have hmin:=hb.min hl hm.2
 have hfr:=hb.fresh hl hm.2
 have hosS:∀w∈v,w.s≠(notW l m a).s:=λ w hw e=>hfr (by
  change a.s^^^m∈_
  have:w.s=a.s^^^m:=e
  rw [← this];exact sC _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain ⟨r0,hr0,hins⟩:=iSp (notW l m a) v hosS
 have h:=nf0 hp har' hq
 rw [hins] at h
 have hl0:r0.length=v.length+1:= by rw [hr0.length_eq];simp
 have hnd:(r0.map W.s).Nodup:= by
  refine (hr0.map W.s).nodup_iff.2 ?_
  simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
  exact ⟨λ w hw=>hosS w hw,hs.rep.1⟩
 have har:a∈r0:=hr0.symm.subset (by simp [ha])
 have hmem:∀w∈r0,w=notW l m a∨w∈v:=λ w hw=>by simpa using hr0.subset hw
 by_cases q1:a.s∈S'
 . have hst:=un_st X hs hm hk hb hl ha (ka:=true) (by simp [q1]) hr0
   have hc:=hst.rep.card
   have hb1:Nat.ble (v.length+1) e=true:=Nat.ble_eq_true_of_le (by omega)
   rw [hb1] at h
   have h:chd (f (a.s^^^m)) g (λ h=>h r0) (z-a.c)=false:= by
    revert h;simp only [Bool.cond_true]
    cases chd (f (a.s^^^m)) g (λ h=>h r0) (z-a.c)<;>simp
   exact ⟨_,_,chS X (λ h=>rfl) hst hmin hk h,hst,hmem⟩
 . have hperm:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (notW l m a :: v):= by
    rw [filter1];exact (fPm hnd har).trans hr0
   have hst:=un_st X hs hm hk hb hl ha (ka:=false) (by simp [q1]) hperm
   simp only [Bool.cond_false,Nat.sub_zero] at hst
   have hc:=hst.rep.card
   have hlen:=hperm.length_eq
   simp only [List.length_cons] at hlen
   have hb1:Nat.ble v.length e=true:=Nat.ble_eq_true_of_le (by omega)
   rw [hb1] at h
   have h:chd (f (a.s^^^m)) g (rm1 a.s r0) z=false:= by
    revert h;simp only [Bool.cond_true]
    cases chd (f (a.s^^^m)) g (rm1 a.s r0) z<;>simp
   exact ⟨_,_,chS X (rm1_eq _ _) hst hmin hk h,hst,λ w hw=>hmem w (List.mem_of_mem_filter hw)⟩
lemma nCs {f:ℕ->ℕ->List W->Bool} {e n z q t k k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
 (hs:StOk P T l (k+1) (t+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k'≤k) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Un m a.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hq:a.s+1≠q)
 (hp:ntC (pos' t) l f m g e n z q v=false) :
 ∃z' r,f (a.s^^^m) z' r=false∧StOk P T l k t z' r S'∧∀w∈r,w=notW l m a∨w∈v:= by
 cases t with
 | succ t0 =>
  obtain ⟨z',r,hf,hst,hmem⟩:=ns0 X hs hm hk hn hSe hb hl ha hq ha hp
  exact ⟨z',r,cv_ok X hst hl hf,hst,hmem⟩
 | zero =>
  subst hn
  change nt0 f l m g e v.length z q v=false at hp
  unfold nt0 at hp;rw [cWz hs.spok] at hp
  have hmin:=hb.min hl hm.2
  have hfr:=hb.fresh hl hm.2
  have hosS:∀w∈v,w.s≠(notW l m a).s:=λ w hw e=>hfr (by
   change a.s^^^m∈_;have:w.s=a.s^^^m:=e
   rw [← this];exact sC _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
  obtain ⟨r0,hr0,hins⟩:=iSp (notW l m a) v hosS
  have hmiss:=n0m (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl
  obtain ⟨hRm,hKp⟩:=n0Gf hp ha hq hmiss
  have hl0:r0.length=v.length+1:= by rw [hr0.length_eq];simp
  have hnd:(r0.map W.s).Nodup:= by
   refine (hr0.map W.s).nodup_iff.2 ?_
   simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
   exact ⟨λ w hw=>hosS w hw,hs.rep.1⟩
  have har:a∈r0:=hr0.symm.subset (by simp [ha])
  have hmem:∀w∈r0,w=notW l m a∨w∈v:=λ w hw=>by simpa using hr0.subset hw
  by_cases q1:a.s∈S'
  . have hst:=un_st X hs hm hk hb hl ha (ka:=true) (by simp [q1]) hr0
    have hc:=hst.rep.card
    have hgd:Nat.beq (Nat.land (z-a.c) g) g=true:=gOk X hst hmin hk
    have h:=hKp (Nat.ble_eq_true_of_le (by omega)) hgd
    rw [hins] at h
    exact ⟨_,_,chS X (λ h=>rfl) hst hmin hk h,hst,hmem⟩
  . have hperm:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (notW l m a :: v):= by
     rw [filter1];exact (fPm hnd har).trans hr0
    have hst:=un_st X hs hm hk hb hl ha (ka:=false) (by simp [q1]) hperm
    simp only [Bool.cond_false,Nat.sub_zero] at hst
    have hc:=hst.rep.card;have hlen:=hperm.length_eq;simp only [List.length_cons] at hlen
    have h:=hRm (Nat.ble_eq_true_of_le (by omega)) (n0r (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl ha q1)
    rw [hins] at h
    exact ⟨_,_,chS X (rm1_eq _ _) hst hmin hk h,hst,λ w hw=>hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma StOk.frz {k t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S):StOk P T l k t z (frz v) S:= by
 obtain ⟨b,h1,h2,h3⟩:=hs.bud
 refine ⟨frz_rep hs.rep,frz_wok hs.wok,frz_good hs.good,fWs hs.spok,b,h1,h2,?_⟩
 rw [h3];exact pCg λ j _=>by rw [frz_cnt]
lemma dws (w:W):(d2W w).s=w.s:= by unfold d2W;cases Nat.beq w.r 2<;>rfl
lemma dwa (w:W):(d2W w).a=w.a:= by unfold d2W;cases Nat.beq w.r 2<;>rfl
lemma dwb (w:W):(d2W w).b=w.b:= by unfold d2W;cases Nat.beq w.r 2<;>rfl
lemma dwc (w:W):(d2W w).c=w.c:= by unfold d2W;cases Nat.beq w.r 2<;>rfl
lemma dwp (w:W):(d2W w).p=w.p:= by unfold d2W;cases Nat.beq w.r 2<;>rfl
lemma dwq (w:W):(d2W w).q=w.q:= by unfold d2W;cases Nat.beq w.r 2<;>rfl
lemma dw0 (w:W):(d2W w).sp0=w.sp0:= by unfold d2W;cases Nat.beq w.r 2<;>rfl
lemma dwN (w:W):(d2W w).spN=w.spN:= by unfold d2W;cases Nat.beq w.r 2<;>rfl
lemma dw2 (w:W):(d2W w).r≠2:= by
 unfold d2W;cases h:Nat.beq w.r 2 with
 | true=>simp
 | false=>exact λ e=>by rw [e,Nat.beq_refl] at h;simp at h
lemma dwr (w:W):(d2W w).r=0∨(d2W w).r=w.r:= by
 unfold d2W;cases Nat.beq w.r 2<;>simp
lemma d2e (v:List W):dem2 v=v.map d2W:= by
 induction v with|nil=>rfl|cons w t ih=>change d2W w :: dem2 t=_;rw [ih];rfl
lemma d2m {v:List W} {w:W} (hw:w∈dem2 v):∃w0∈v,w=d2W w0:= by
 rw [d2e,List.mem_map] at hw;obtain ⟨w0,hw0,rfl⟩:=hw;exact ⟨w0,hw0,rfl⟩
lemma d2ms (v:List W):(dem2 v).map W.s=v.map W.s:= by
 rw [d2e,List.map_map];exact List.map_congr_left λ w _=>dws w
lemma d2l (v:List W):(dem2 v).length=v.length:= by
 have:=congrArg List.length (d2ms v);simpa using this
lemma d2c (v:List W) (j:ℕ):cnt (dem2 v) j=cnt v j:= by
 induction v with
 | nil=>rfl
 | cons w t ih=>change fl (d2W w) j+cnt (dem2 t) j=fl w j+cnt t j;simp only [fl,dwc,ih]
lemma d2w (d:Bool) (l:ℕ) (v:List W):wst d l (dem2 v)=wst d l v:= by
 have aux:∀a b,tGo d l (dem2 v) a b=tGo d l v a b:= by
  induction v with
  | nil=>intro a b;rfl
  | cons w t ih =>
   intro a b
   change tGo d l (dem2 t) (Nat.lor a (sp d l (d2W w).s)) (Nat.lor b (Nat.land a (sp d l (d2W w).s)))=_
   rw [dws,ih];rfl
 unfold wst twice;exact congrArg (Nat.xor l) (aux 0 0)
lemma StOk.d2o {P:List ℕ} {T l k t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S) :
 StOk P T l k t z (dem2 v) S:= by
 have hrep:Rep (dem2 v) S:=⟨by rw [d2ms];exact hs.rep.1,by rw [d2ms];exact hs.rep.2⟩
 have hwok:∀w∈dem2 v,WOk P w:=λ w hw=>by
  obtain ⟨w0,hw0,rfl⟩:=d2m hw;have h0:=hs.wok w0 hw0
  exact ⟨by rw [dwa];exact h0.pa,by rw [dwb];exact h0.pb,by rw [dwc,dwa,dwb];exact h0.ec,
   λ j hj h=>by rw [dws];exact h0.ca j hj (by rwa [dwa] at h),
   λ j hj h=>by rw [dws];exact h0.cb j hj (by rwa [dwb] at h)⟩
 have hgood:∀w∈dem2 v,Good l w.s:=λ w hw=>by
  obtain ⟨w0,hw0,rfl⟩:=d2m hw;rw [dws];exact hs.good w0 hw0
 have hspok:∀w∈dem2 v,SpOk l w:=λ w hw=>by
  obtain ⟨w0,hw0,rfl⟩:=d2m hw;have h0:=hs.spok w0 hw0
  exact ⟨by rw [dwp,dws];exact h0.ep,by rw [dwq,dws];exact h0.eq,
   by rw [dw0,dws];exact h0.es0,by rw [dwN,dwq,dwp];exact h0.esN⟩
 obtain ⟨b,hb1,hb2,hb3⟩:=hs.bud
 refine ⟨hrep,hwok,hgood,hspok,b,hb1,hb2,?_⟩
 rw [hb3];exact pCg λ j _=>by rw [d2c]
lemma l2z {v:List W} (h:∀w∈v,w.r≠2):ls2 v=0:= by
 induction v with
 | nil=>rfl
 | cons w t ih =>
  change Bool.rec (motive:=λ _=>Nat) (ls2 t) w.s (Nat.beq w.r 2)=0
  have hne:Nat.beq w.r 2=false:=beq_f (h w (by simp))
  rw [hne];exact ih (λ u hu=>h u (by simp [hu]))
lemma l2l {v:List W} {last:ℕ} (h:∀w∈v,w.r=2->w.s=last):ls2 v≤last:= by
 induction v with
 | nil=>simp [ls2]
 | cons w t ih =>
  change Bool.rec (motive:=λ _=>Nat) (ls2 t) w.s (Nat.beq w.r 2)≤last
  cases h2:Nat.beq w.r 2 with
  | true=>simp only [h w (by simp) (Nat.eq_of_beq_eq_true h2),le_rfl]
  | false=>exact ih (λ u hu=>h u (by simp [hu]))
lemma mRd {nr:ℕ} {f:ℕ->List W->Bool} {m g e n z:ℕ} {v1:List W} {a c:W} {da dc:Bool} {s p q x y:ℕ} :
 mR_ nr f m g e n z v1 (d2W a) (d2W c) da dc s p q x y=mR_ nr f m g e n z v1 a c da dc s p q x y:= by
 unfold mR_;simp only [dwc,dws]
lemma mFmd {nr n e:ℕ} {f:ℕ->List W->Bool} {m g n' z:ℕ} {v1:List W} {a c:W} {da dc:Bool} {s p q x y:ℕ} :
 mF n e (mR_ nr f m g e n' z v1) (d2W a) (d2W c) da dc s p q x y =
 mF n e (mR_ nr f m g e n' z v1) a c da dc s p q x y:= by
 unfold mF
 cases b1:Nat.ble n e<;>cases b2:Nat.ble (Nat.succ n) e<;>simp only [b1,b2,Bool.cond_false,Bool.cond_true,f0,f1,f2,bR,mRd]
lemma mO2e {thr:ℕ} {f:ℕ->List W->Bool} {m g e n z:ℕ} {v:List W} {a c:W} {da dc:Bool} {s p q x y:ℕ} (hlt:thr < s) :
 mO2 thr f m g e n z v a c da dc s p q x y=mR_ 2 f m g e n z v a c da dc s p q x y:= by
 have hb:Nat.ble s thr=false:=Bool.eq_false_iff.2 λ h=>by have:=Nat.le_of_ble_eq_true h;omega
 unfold mO2;rw [hb]
lemma mFm2 {thr n e:ℕ} {f:ℕ->List W->Bool} {m g n' z:ℕ} {v:List W} {a c:W} {da dc:Bool} {s p q x y:ℕ}
 (hlt:thr < s) (h:mF n e (mO2 thr f m g e n' z v) a c da dc s p q x y=false) :
 mF n e (mR_ 2 f m g e n' z v) a c da dc s p q x y=false:= by
 unfold mF at h ⊢
 cases b1:Nat.ble n e<;>cases b2:Nat.ble (Nat.succ n) e<;>simp only [b1,b2,Bool.cond_false,Bool.cond_true,f0,f1,f2,bR,mO2e hlt] at h ⊢<;>exact h
lemma n2e (f:ℕ->List W->Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (hv:∀w∈v,SpOk l w) (go:(OD.X->OD.X->Bool)->List OD.X->Bool) :
 n2_ f d l m g e n z v go=go (pair (mF n e (mR_ 2 f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))):= by
 rw [← mkX_eq hv];unfold n2_ mF
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma nNPe (f:ℕ->List W->Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (hv:∀w∈v,SpOk l w) :
 nNP f d l m g e n z v =
  pNP (pair (mF n e (mR_ 2 f m g e (Nat.pred n) z (dem2 v))))
   (pair (mF n e (mO2 (ls2 v) f m g e (Nat.pred n) z (dem2 v))))
   (v.map (mkx d l (wst d l v))):= by
 rw [← mkX_eq hv];unfold nNP mF
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma pNPa {hf ho:OD.X->OD.X->Bool}:∀(xs z0 z3:List OD.X),
 List.rec (motive:=λ _=>List OD.X->List OD.X->Bool) (λ _ _=>false)
  (λ a r ih z0 z3 =>
   Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool) (ih z0 (a :: z3)) true (scan (ho a) z0))
     (Bool.rec (motive:=λ _=>Bool)
      (Bool.rec (motive:=λ _=>Bool) (ih (a :: z0) z3) true (scan (ho a) z3))
      true (scan (ho a) z0))
     (Nat.beq a.w.r 0))
    (Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool)
      (Bool.rec (motive:=λ _=>Bool) (ih z0 z3) true (scan (hf a) z3))
      true (scan (hf a) z0))
     true (scan (hf a) r))
    (Nat.beq a.w.r 2)) xs z0 z3=false →
 (∀a∈xs,a.w.r=2->∀c∈z0,hf a c=false) ∧
 (∀a∈xs,a.w.r=2->∀c∈z3,hf a c=false) ∧
 (∀a∈xs,a.w.r=0->∀c∈z0,ho a c=false) ∧
 (∀a∈xs,a.w.r=0->∀c∈z3,ho a c=false) ∧
 (∀a∈xs,a.w.r≠2->a.w.r≠0->∀c∈z0,ho a c=false) ∧
 (∀a∈xs,∀c∈xs,a≠c->(a.w.r=2∨c.w.r=2)->hf a c=false∨hf c a=false) ∧
 (∀a∈xs,∀c∈xs,a≠c->a.w.r≠2->c.w.r≠2->(a.w.r=0∨c.w.r=0)->ho a c=false∨ho c a=false):= by
 intro xs;induction xs with
 | nil=>intro z0 z3 _;exact ⟨by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩
 | cons u r ih =>
  intro z0 z3 hp
  change Bool.rec (motive:=λ _=>Bool) _ _ (Nat.beq u.w.r 2)=false at hp
  cases hu2:Nat.beq u.w.r 2 with
  | true =>
   have eu2:u.w.r=2:=Nat.eq_of_beq_eq_true hu2
   rw [hu2] at hp;dsimp only at hp
   cases hsr:scan (hf u) r with
   | true=>rw [hsr] at hp;simp at hp
   | false =>
    rw [hsr] at hp;dsimp only at hp
    cases hs0:scan (hf u) z0 with
    | true=>rw [hs0] at hp;simp at hp
    | false =>
     rw [hs0] at hp;dsimp only at hp
     cases hs3:scan (hf u) z3 with
     | true=>rw [hs3] at hp;simp at hp
     | false =>
      rw [hs3] at hp;dsimp only at hp
      obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩:=ih z0 z3 hp
      refine ⟨λ a ha ha2 c hc=>?_,λ a ha ha2 c hc=>?_,λ a ha ha0 c hc=>?_,λ a ha ha0 c hc=>?_,λ a ha ha2 ha0 c hc=>?_,λ a ha c hc hne hr=>?_,λ a ha c hc hne ha2 hc2 hr=>?_⟩
      . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact sF0 hs0 c hc;exact q1 a ha ha2 c hc
      . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact sF0 hs3 c hc;exact q2 a ha ha2 c hc
      . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;omega;exact q3 a ha ha0 c hc
      . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;omega;exact q4 a ha ha0 c hc
      . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact absurd eu2 ha2;exact q5 a ha ha2 ha0 c hc
      . simp only [List.mem_cons] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
        . exact absurd rfl hne
        . exact Or.inl (sF0 hsr c hc)
        . exact Or.inr (sF0 hsr a ha)
        . exact q6 a ha c hc hne hr
      . simp only [List.mem_cons] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
        . exact absurd rfl hne
        . exact absurd eu2 ha2
        . exact absurd eu2 hc2
        . exact q7 a ha c hc hne ha2 hc2 hr
  | false =>
   have hu2ne:u.w.r≠2:=λ e=>by rw [e,Nat.beq_refl] at hu2;simp at hu2
   rw [hu2] at hp;dsimp only at hp
   cases hu0:Nat.beq u.w.r 0 with
   | true =>
    have eu0:u.w.r=0:=Nat.eq_of_beq_eq_true hu0
    rw [hu0] at hp;dsimp only at hp
    cases hs0:scan (ho u) z0 with
    | true=>rw [hs0] at hp;simp at hp
    | false =>
     rw [hs0] at hp;dsimp only at hp
     cases hs3:scan (ho u) z3 with
     | true=>rw [hs3] at hp;simp at hp
     | false =>
      rw [hs3] at hp;dsimp only at hp
      obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩:=ih (u :: z0) z3 hp
      refine ⟨λ a ha ha2 c hc=>?_,λ a ha ha2 c hc=>?_,λ a ha ha0 c hc=>?_,λ a ha ha0 c hc=>?_,λ a ha ha2 ha0 c hc=>?_,λ a ha c hc hne hr=>?_,λ a ha c hc hne ha2 hc2 hr=>?_⟩
      . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact absurd ha2 hu2ne;exact q1 a ha ha2 c (by simp [hc])
      . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact absurd ha2 hu2ne;exact q2 a ha ha2 c hc
      . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact sF0 hs0 c hc;exact q3 a ha ha0 c (by simp [hc])
      . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact sF0 hs3 c hc;exact q4 a ha ha0 c hc
      . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact absurd eu0 ha0;exact q5 a ha ha2 ha0 c (by simp [hc])
      . simp only [List.mem_cons] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
        . exact absurd rfl hne
        . exact Or.inr (q1 c hc (hr.resolve_left hu2ne) a (by simp))
        . exact Or.inl (q1 a ha (hr.resolve_right hu2ne) c (by simp))
        . exact q6 a ha c hc hne hr
      . simp only [List.mem_cons] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
        . exact absurd rfl hne
        . by_cases hc0:c.w.r=0
          . exact Or.inr (q3 c hc hc0 a (by simp))
          . exact Or.inr (q5 c hc hc2 hc0 a (by simp))
        . by_cases ha0:a.w.r=0
          . exact Or.inl (q3 a ha ha0 c (by simp))
          . exact Or.inl (q5 a ha ha2 ha0 c (by simp))
        . exact q7 a ha c hc hne ha2 hc2 hr
   | false =>
    have hu0ne:u.w.r≠0:=λ e=>by rw [e,Nat.beq_refl] at hu0;simp at hu0
    rw [hu0] at hp;dsimp only at hp
    cases hs0:scan (ho u) z0 with
    | true=>rw [hs0] at hp;simp at hp
    | false =>
     rw [hs0] at hp;dsimp only at hp
     obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩:=ih z0 (u :: z3) hp
     refine ⟨λ a ha ha2 c hc=>?_,λ a ha ha2 c hc=>?_,λ a ha ha0 c hc=>?_,λ a ha ha0 c hc=>?_,λ a ha ha2 ha0 c hc=>?_,λ a ha c hc hne hr=>?_,λ a ha c hc hne ha2 hc2 hr=>?_⟩
     . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact absurd ha2 hu2ne;exact q1 a ha ha2 c hc
     . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact absurd ha2 hu2ne;exact q2 a ha ha2 c (by simp [hc])
     . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact absurd ha0 hu0ne;exact q3 a ha ha0 c hc
     . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact absurd ha0 hu0ne;exact q4 a ha ha0 c (by simp [hc])
     . simp only [List.mem_cons] at ha;rcases ha with rfl|ha;exact sF0 hs0 c hc;exact q5 a ha ha2 ha0 c hc
     . simp only [List.mem_cons] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
       . exact absurd rfl hne
       . exact Or.inr (q2 c hc (hr.resolve_left hu2ne) a (by simp))
       . exact Or.inl (q2 a ha (hr.resolve_right hu2ne) c (by simp))
       . exact q6 a ha c hc hne hr
     . simp only [List.mem_cons] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
       . exact absurd rfl hne
       . exact Or.inr (q4 c hc (hr.resolve_left hu0ne) a (by simp))
       . exact Or.inl (q4 a ha (hr.resolve_right hu0ne) c (by simp))
       . exact q7 a ha c hc hne ha2 hc2 hr
lemma pNPf {hf ho:OD.X->OD.X->Bool} {xs:List OD.X} (hp:pNP hf ho xs=false)
 {a c:OD.X} (ha:a∈xs) (hc:c∈xs) (hne:a≠c) (hr:a.w.r=2∨c.w.r=2) :
 hf a c=false∨hf c a=false:=(pNPa xs [] [] hp).2.2.2.2.2.1 a ha c hc hne hr
lemma pNPo {hf ho:OD.X->OD.X->Bool} {xs:List OD.X} (hp:pNP hf ho xs=false)
 {a c:OD.X} (ha:a∈xs) (hc:c∈xs) (hne:a≠c) (ha2:a.w.r≠2) (hc2:c.w.r≠2) (hr:a.w.r=0∨c.w.r=0) :
 ho a c=false∨ho c a=false:=(pNPa xs [] [] hp).2.2.2.2.2.2 a ha c hc hne ha2 hc2 hr
def CP (R:ℕ->ℕ) (last:ℕ) (v:List W):Prop :=
 (∀w∈v,w.r=0∨w.r=2∨w.r=R w.s) ∧
 (∀w∈v,w.r=2->w.s=last∧last≠0) ∧
 (last≠0->∀w∈v,w.s=last->w.r=2)
inductive HR (R:ℕ->ℕ) (m T:ℕ):ℕ->ℕ->Finset ℕ->ℕ->Prop
 | zero {k t:ℕ} {S:Finset ℕ}:Live R m T k t S->HR R m T k t S 0
 | succ {k t r:ℕ} {d:Bool} {a b:ℕ} {S S1:Finset ℕ} :
  Bi R d a b S S1->HR R m T k t S1 r->HR R m T (k+1) t S (r+1)
lemma HR.live {R:ℕ->ℕ} {m T k t r:ℕ} {S:Finset ℕ} (h:HR R m T k t S r):Live R m T k t S:= by
 induction h with
 | zero hl=>exact hl
 | succ hb _ ih=>exact hb.live ih
lemma HR.le {R:ℕ->ℕ} {m T k t r:ℕ} {S:Finset ℕ} (h:HR R m T k t S r):r≤k:= by
 induction h with
 | zero _=>exact Nat.zero_le _
 | succ _ _ ih=>omega
lemma swB {R:ℕ->ℕ} {d1 d2:Bool} {u1 v1 a c:ℕ} {S S1 S2:Finset ℕ}
 (hb1:Bi R d1 u1 v1 S S1) (hb2:Bi R d2 a c S1 S2)
 (hg1S:op d1 u1 v1∉S) (hag:a≠op d1 u1 v1) (hcg:c≠op d1 u1 v1) :
 ∃S1',Bi R d2 a c S S1'∧Bi R d1 u1 v1 S1' S2:= by
 classical
 obtain ⟨huv,U1,eS,eS1,hal1⟩:=hb1
 obtain ⟨hac,U2,eS1',eS2,hal2⟩:=hb2
 set g1:=op d1 u1 v1;set g2:=op d2 a c
 have haS:a∈S:= by
  have ha1:a∈S1:= by rw [eS1'];simp
  rw [eS1,Finset.mem_insert] at ha1;have:=ha1.resolve_left hag
  rw [eS];simp [this]
 have hcS:c∈S:= by
  have hc1:c∈S1:= by rw [eS1'];simp
  rw [eS1,Finset.mem_insert] at hc1;have:=hc1.resolve_left hcg
  rw [eS];simp [this]
 have hg1U2:g1∈U2:= by
  have:g1∈S1:= by rw [eS1];simp
  rw [eS1',Finset.mem_insert,Finset.mem_insert] at this
  exact (this.resolve_left hag.symm).resolve_left hcg.symm
 let U1':Finset ℕ:=S.filter (λ x=>(x≠a∧x≠c)∨x∈S2∨x=u1∨x=v1)
 let S1':Finset ℕ:=insert g2 U1'
 let U2':Finset ℕ:=insert g2 (U2.erase g1)
 refine ⟨S1',⟨hac,U1',?_,rfl,hal2⟩,⟨huv,U2',?_,?_,hal1⟩⟩
 . ext x;simp only [Finset.mem_insert,U1',Finset.mem_filter]
   constructor
   . intro hx;rcases eq_or_ne x a with rfl|hxa;exact Or.inl rfl
     rcases eq_or_ne x c with rfl|hxc;exact Or.inr (Or.inl rfl)
     exact Or.inr (Or.inr ⟨hx,Or.inl ⟨hxa,hxc⟩⟩)
   . rintro (rfl|rfl|⟨hx,_⟩);exact haS;exact hcS;exact hx
 . ext x;simp only [S1',U1',U2',Finset.mem_insert,Finset.mem_filter,Finset.mem_erase]
   rcases eq_or_ne x g2 with rfl|hxg2
   . simp
   . rcases eq_or_ne x u1 with rfl|hxu
     . have:x∈S:= by rw [eS];simp
       simp [this]
     . rcases eq_or_ne x v1 with rfl|hxv
       . have:x∈S:= by rw [eS];simp
         simp [this]
       . simp only [hxg2,hxu,hxv,false_or,or_false]
         have hSU1:x∈S↔x∈U1:= by rw [eS];simp [hxu,hxv]
         constructor
         . rintro ⟨hxS,hcond⟩
           have hne1:x≠g1:=λ e=>hg1S (e▸hxS)
           have hxS1:x∈S1:= by rw [eS1];exact Finset.mem_insert_of_mem (hSU1.1 hxS)
           refine ⟨hne1,?_⟩
           rw [eS1',Finset.mem_insert,Finset.mem_insert] at hxS1
           rcases hcond with ⟨hxa,hxc⟩|hxS2
           . exact (hxS1.resolve_left hxa).resolve_left hxc
           . rw [eS2,Finset.mem_insert] at hxS2;exact hxS2.resolve_left hxg2
         . rintro ⟨hne1,hxU2⟩
           have hxS1:x∈S1:= by rw [eS1'];exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxU2)
           rw [eS1,Finset.mem_insert] at hxS1
           have hxS:x∈S:=hSU1.2 (hxS1.resolve_left hne1)
           exact ⟨hxS,Or.inr (by rw [eS2];exact Finset.mem_insert_of_mem hxU2)⟩
 . change S2=insert g1 U2'
   ext x;simp only [U2',Finset.mem_insert,Finset.mem_erase,eS2]
   rcases eq_or_ne x g1 with rfl|hne
   . simp [hg1U2]
   . simp [hne]
inductive RP (R:ℕ->ℕ) (m T:ℕ):ℕ->ℕ->ℕ->Finset ℕ->Prop
 | stop {last:ℕ}:RP R m T last 0 0 {T}
 | bi {last k t:ℕ} {d:Bool} {a b:ℕ} {S S1:Finset ℕ} :
  Bi R d a b S S1->(last=0∨a=last∨b=last∨last < op d a b) →
  RP R m T (op d a b) k t S1->RP R m T last (k+1) t S
 | un {last k t:ℕ} {a:ℕ} {S S1:Finset ℕ} :
  Un m a S S1 →
  (∀k0 d x y S',k+1=k0+1->Bi R d x y S S'->¬ Live R m T k0 (t+1) S') →
  Live R m T k t S1->RP R m T last (k+1) (t+1) S
lemma RP.live {R:ℕ->ℕ} {m T last k t:ℕ} {S:Finset ℕ} (h:RP R m T last k t S):Live R m T k t S:= by
 induction h with
 | stop=>exact .stop
 | bi hb _ _ ih=>exact hb.live ih
 | un hu _ hl=>exact hu.live hl
lemma h2rP {R:ℕ->ℕ} {m T:ℕ} :
 ∀(r k t last:ℕ) (S:Finset ℕ),
 HR R m T k t S r->¬ HR R m T k t S (r+1) →
 NSh m T k t (C m (S:Set ℕ)) →
 (last=0∨∀d a b S1,a≠last->b≠last->k≥1->r≥1->Bi R d a b S S1->HR R m T (k-1) t S1 (r-1)->last < op d a b) →
 RP R m T last k t S:= by
 classical
 intro r;induction r with
 | zero =>
  intro k t last S hr hmax _ _
  have hnoBi:∀k0 d x y S',k=k0+1->Bi R d x y S S'->¬ Live R m T k0 t S':= by
   rintro k0 d x y S' rfl hb hl;exact hmax (.succ hb (.zero hl))
  cases hl:hr.live with
  | stop=>exact .stop
  | bi hab hal hl1=>exact absurd hl1 (hnoBi _ _ _ _ _ rfl ⟨hab,_,rfl,rfl,hal⟩)
  | un hl1=>exact .un ⟨_,rfl,rfl⟩ hnoBi hl1
 | succ r ih =>
  intro k t last S hr hmax hns hmin
  have hex:∃g,∃d a b S1,op d a b=g∧Bi R d a b S S1∧HR R m T (k-1) t S1 r:= by
   cases hr with|succ hb hr1=>exact ⟨_,_,_,_,_,rfl,hb,hr1⟩
  let g1:=Nat.find hex
  obtain ⟨d1,u1,v1,S1,eg1,hb1,hr1⟩:=Nat.find_spec hex
  have hk1:k=(k-1)+1:= by cases hr;simp
  have hcond:last=0∨u1=last∨v1=last∨last < op d1 u1 v1:= by
   rcases hmin with rfl|hmin;· exact Or.inl rfl
   by_cases hu:u1=last;· exact Or.inr (Or.inl hu)
   by_cases hv:v1=last;· exact Or.inr (Or.inr (Or.inl hv))
   exact Or.inr (Or.inr (Or.inr (hmin d1 u1 v1 S1 hu hv (by omega) (by omega) hb1 hr1)))
  have hmax1:¬ HR R m T (k-1) t S1 (r+1):=λ h=>hmax (by rw [hk1];exact .succ hb1 h)
  have hns1:NSh m T (k-1) t (C m (S1:Set ℕ)):=(hb1.min hr1.live (by rw [← hk1];exact hns)).2
  have hg1S:op d1 u1 v1∉S:=λ h=>hb1.fresh hr1.live (by rw [← hk1];exact hns) (sC _ _ (by simpa using h))
  have hmin1:op d1 u1 v1=0∨∀d a b S2,a≠op d1 u1 v1->b≠op d1 u1 v1->k-1≥1->r≥1->Bi R d a b S1 S2->HR R m T (k-1-1) t S2 (r-1)->op d1 u1 v1 < op d a b:= by
   right;intro d2 a c S2 ha hc hk2 hr2 hb2 hr2'
   obtain ⟨S1',hb2',hb1'⟩:=swB hb1 hb2 hg1S ha hc
   have hrun':HR R m T (k-1) t S1' r:= by
    have e1:k-1=(k-1-1)+1:= by omega
    have e2:r=(r-1)+1:= by omega
    rw [e1,e2];exact .succ hb1' hr2'
   have hle:g1≤op d2 a c:=Nat.find_min' hex ⟨d2,a,c,S1',rfl,hb2',hrun'⟩
   have hne:op d1 u1 v1≠op d2 a c:= by
    intro eq
    have hmem1:op d1 u1 v1∈S1:= by obtain ⟨_,U,_,e2,_⟩:=hb1;rw [e2];simp
    have e1:k-1=(k-1-1)+1:= by omega
    have hfr2:op d2 a c∉S1:=λ h=>hb2.fresh hr2'.live (e1▸hns1) (sC _ _ (by simpa using h))
    exact hfr2 (eq▸hmem1)
   omega
  rw [hk1]
  exact .bi hb1 hcond (ih (k-1) t (op d1 u1 v1) S1 hr1 hmax1 hns1 hmin1)
lemma l2rP {R:ℕ->ℕ} {m T k t:ℕ} {S:Finset ℕ}
 (hl:Live R m T k t S) (hns:NSh m T k t (C m (S:Set ℕ))):RP R m T 0 k t S:= by
 classical
 have aux:∀n,HR R m T k t S (k-n)->∃r,HR R m T k t S r∧¬ HR R m T k t S (r+1):= by
  intro n;induction n with
  | zero=>intro h;exact ⟨k,by simpa using h,λ h1=>by have:=h1.le;omega⟩
  | succ n ih =>
   intro h
   by_cases h1:HR R m T k t S (k-n)
   . exact ih h1
   . by_cases hkn:k-(n+1)+1=k-n
     . exact ⟨k-(n+1),h,by rwa [hkn]⟩
     . exact ih (by have heq:k-(n+1)=k-n:=(by omega);rw [← heq];exact h)
 obtain ⟨r,hr,hmax⟩:=aux k (by simp;exact .zero hl)
 exact h2rP r k t 0 S hr hmax hns (Or.inl rfl)
lemma lb2r {R:ℕ->ℕ} {m T k0 t:ℕ} {d:Bool} {a b:ℕ} {S S1:Finset ℕ}
 (hb:Bi R d a b S S1) (hl:Live R m T k0 t S1) (hns:NSh m T (k0+1) t (C m (S:Set ℕ))) :
 ∃d1 x y S2,Bi R d1 x y S S2∧RP R m T (op d1 x y) k0 t S2:= by
 classical
 have aux:∀n,HR R m T (k0+1) t S (k0+1-n)->∃r,1≤r∧HR R m T (k0+1) t S r∧¬ HR R m T (k0+1) t S (r+1):= by
  intro n;induction n with
  | zero=>intro h;exact ⟨k0+1,by omega,by simpa using h,λ h1=>by have:=h1.le;omega⟩
  | succ n ih =>
   intro h
   by_cases h1:HR R m T (k0+1) t S (k0+1-n)
   . exact ih h1
   . by_cases hkn:k0+1-(n+1)+1=k0+1-n
     . have hge:1≤k0+1-(n+1):= by
        by_contra hc;have h0:k0+1-(n+1)=0:= by omega
        have h1':k0+1-n=1:= by omega
        exact h1 (by rw [h1'];exact .succ hb (.zero hl))
       exact ⟨k0+1-(n+1),hge,h,by rwa [hkn]⟩
     . exact ih (by have heq:k0+1-(n+1)=k0+1-n:=(by omega);rw [← heq];exact h)
 obtain ⟨r,hr1,hr,hmax⟩:=aux k0 (by simp;exact .succ hb (.zero hl))
 cases r with
 | zero=>omega
 | succ r =>
  have hp:=h2rP (r+1) (k0+1) t 0 S hr hmax hns (Or.inl rfl)
  cases hp with
  | bi hb' _ hr'=>exact ⟨_,_,_,_,hb',hr'⟩
  | un _ hnoBi _=>exact absurd hl (hnoBi k0 d a b S1 rfl hb)
lemma mvf (F:ℕ->ℕ->ℕ->List W->Bool) (l m g k t z:ℕ) (v:List W) (y:ℕ) (h:mv F l m g k t z v y=false) :
 nNP (F (k-1) t) (pos' t) l m g (k-t-y) v.length z v=false ∧
 ∀s,t=s+1->ntC (pos' s) l (λ q z v=>tst (pos' s) l (k-s) v (λ y =>
  bif n2_ (F (k-2) s) (pos' s) l m g (k-1-s-y) v.length z v (pairsP q) then true
  else prd s (λ s=>ntC (pos' s) l (λ q' z v=>tst (pos' s) l (k-1-s) v (λ y =>
   node (F (k-3) s) (pos' s) l m g (k-2-s-y) v.length z v (pairsQ q q')))
   m g (k-1-s-y) v.length z (q+1) v))) m g (k-s-y) v.length z 0 (frz v)=false:= by
 change (Bool.rec (motive:=λ _=>Bool) (prd t (λ s=>(λ v'=>ntC (pos s) l (λ q z v=>tst (pos s) l (k-s) v (λ y =>
  (Bool.rec (motive:=λ _=>Bool) (prd s (λ s=>ntC (pos s) l (λ q' z v=>tst (pos s) l (k-1-s) v (λ y =>
   node (F (k-3) s) (pos s) l m g (k-2-s-y) v.length z v (pairsQ q q')))
   m g (k-1-s-y) v.length z (q+1) v)) true
   (n2_ (F (k-2) s) (pos s) l m g (k-1-s-y) v.length z v (pairsP q)):Bool))) m g (k-s-y) v.length z 0 v')
  (frz v))) true
  (nNP (F (k-1) t) (pos t) l m g (k-t-y) v.length z v):Bool)=false at h
 simp only [bR,pEq] at h
 cases h1:nNP (F (k-1) t) (pos' t) l m g (k-t-y) v.length z v with
 | true=>rw [h1] at h;simp at h
 | false =>
  rw [h1,Bool.cond_false] at h
  refine ⟨rfl,?_⟩
  rintro s rfl
  dsimp only [prd] at h
  cases hp:pos' s<;>simp only [hp,cond_true,cond_false] at h ⊢<;>exact h
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nB {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
 {go:(OD.X->OD.X->Bool)->List OD.X->Bool}
 (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' x y S S') (hl:Live R m T k' t S')
 (hgo:∀h xs,go h xs=false->∀a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (mkx d l (wst d l v)) →
  h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false∨h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
 (hp:node f d l m g e n z v go=false):∃z' r,f z' r=false∧StOk P T l k t z' r S'∧∀w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:= by
 rw [node_eq _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h|h
 . obtain ⟨z',r,h1,h2,h3⟩:=gSd X hs hm hk hd hn hSe hb hl ha hc h
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWs2],by rw [e,opW_r]⟩) id⟩
 . obtain ⟨z',r,h1,h2,h3⟩:=gSd X hs hm hk hd hn hSe hb.symm hl hc ha h
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWs2,opC],by rw [e,opW_r]⟩) id⟩
lemma gSO {thr:ℕ} {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
 (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v)
 (hlt:thr < (opW d' a c).s)
 (hp:pair (mF n e (midO thr f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false) :
 ∃z' r,f z' r=false∧StOk P T l k t z' r S'∧∀w∈r,w=opW d' a c∨w∈v :=
 gSm X (nr:=0) hs hm hk hd hn hSe hb hl ha hc (mFmO hlt (pF0 (hs.spok a ha) (hs.spok c hc) hp d'))
lemma nOb {thr:ℕ} {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
 {go:(OD.X->OD.X->Bool)->List OD.X->Bool}
 (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' x y S S') (hl:Live R m T k' t S') (hlt:thr < op d' x y)
 (hgo:∀h xs,go h xs=false->∀a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (mkx d l (wst d l v)) →
  h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false∨h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
 (hp:nodeO thr f d l m g e n z v go=false):∃z' r,f z' r=false∧StOk P T l k t z' r S'∧∀w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:= by
 rw [nodeO_eq _ _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h|h
 . obtain ⟨z',r,h1,h2,h3⟩:=gSO X hs hm hk hd hn hSe hb hl ha hc (by rw [oWs2];exact hlt) h
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWs2],by rw [e,opW_r]⟩) id⟩
 . obtain ⟨z',r,h1,h2,h3⟩:=gSO X hs hm hk hd hn hSe hb.symm hl hc ha (by rw [oWs2,opC];exact hlt) h
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWs2,opC],by rw [e,opW_r]⟩) id⟩
lemma n2b {f:ℕ->List W->Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
 {go:(OD.X->OD.X->Bool)->List OD.X->Bool}
 (hs:StOk P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' x y S S') (hl:Live R m T k' t S')
 (hgo:∀h xs,go h xs=false->∀a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (mkx d l (wst d l v)) →
  h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false∨h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
 (hp:n2_ f d l m g e n z v go=false):∃z' r,f z' r=false∧StOk P T l k t z' r S'∧∀w∈r,(w.s=op d' x y∧w.r=2)∨w∈v:= by
 rw [n2e _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h|h
 . obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=2) hs hm hk hd hn hSe hb hl ha hc (pF0 (hs.spok a ha) (hs.spok c hc) h d')
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs],by rw [e,oWRr]⟩) id⟩
 . obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=2) hs hm hk hd hn hSe hb.symm hl hc ha (pF0 (hs.spok c hc) (hs.spok a ha) h d')
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs,opC],by rw [e,oWRr]⟩) id⟩
lemma nNPb {f:ℕ->List W->Bool} {d:Bool} {e n z t k k' last:ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
 (hR:RR R) (hs:StOk P T l (k+1) t z v S) (hcod:CP R last v)
 (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' x y S S') (hl:Live R m T k' t S')
 (hpor:last=0∨x=last∨y=last∨last < op d' x y)
 (hp:nNP f d l m g e n z v=false) :
 ∃z' r,f z' r=false∧StOk P T l k t z' r S'∧CP R (op d' x y) r:= by
 rw [nNPe _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 have hneX:mkx d l (wst d l v) a≠mkx d l (wst d l v) c:=λ e=>hb.1 (congrArg OD.X.s e)
 have hsD:=hs.d2o
 have haD:d2W a∈dem2 v:= by rw [d2e];exact List.mem_map_of_mem ha
 have hcD:d2W c∈dem2 v:= by rw [d2e];exact List.mem_map_of_mem hc
 have hnD:n=(dem2 v).length:= by rw [hn,d2l]
 have hfr:(opW d' a c).s≠0:=λ e=>hb.fresh hl hm.2 (by rw [← oWs2,e];simp [C])
 have hfr':op d' a.s c.s≠0:= by rwa [← oWs2]
 have hmem_cod:∀{r:List W},(∀w∈r,(w.s=op d' a.s c.s∧w.r=2)∨w∈dem2 v) →
  (∀w∈dem2 v,w.s≠op d' a.s c.s)->CP R (op d' a.s c.s) r:= by
  intro r hr hosD
  refine ⟨λ w hw=>?_,λ w hw hw2=>?_,λ _ w hw hws=>?_⟩
  . rcases hr w hw with ⟨_,e2⟩|hwD
    . exact Or.inr (Or.inl e2)
    . obtain ⟨w0,hw0,rfl⟩:=d2m hwD
      rcases dwr w0 with h0|h0
      . exact Or.inl h0
      . rw [h0,dws];exact hcod.1 w0 hw0
  . rcases hr w hw with ⟨e1,_⟩|hwD
    . exact ⟨e1,hfr'⟩
    . obtain ⟨w0,_,rfl⟩:=d2m hwD;exact absurd hw2 (dw2 w0)
  . rcases hr w hw with ⟨_,e2⟩|hwD
    . exact e2
    . exact absurd hws (hosD w hwD)
 have hosD:∀w∈dem2 v,w.s≠op d' a.s c.s:=λ w hw e=>hb.fresh hl hm.2 (by
  rw [← e];exact sC _ _ (by simpa using hsD.rep.mem.2 ⟨w,hw,rfl⟩))
 have finish_free:pair (mF n e (mR_ 2 f m g e (Nat.pred n) z (dem2 v))) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false ∨
  pair (mF n e (mR_ 2 f m g e (Nat.pred n) z (dem2 v))) (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false →
  ∃z' r,f z' r=false∧StOk P T l k t z' r S'∧CP R (op d' a.s c.s) r:= by
  rintro (h|h)
  . have hp':=pF0 (hs.spok a ha) (hs.spok c hc) h d'
    have eop:opW d' (d2W a) (d2W c)=opW d' a c:= by cases d'<;>simp [opW,oWR,dws,dwa,dwb,dwp,dwq]
    rw [← mFmd,← d2w,← eop] at hp'
    have hbd':Bi R d' (d2W a).s (d2W c).s S S':= by simpa [dws] using hb
    have hhp':mF n e (mR_ 2 f m g e (Nat.pred n) z (dem2 v)) (d2W a) (d2W c)
     (Nat.beq (dfc d d' l (wst d l (dem2 v)) (d2W a) (d2W c)) 0)
     (Nat.beq (dfc d d' l (wst d l (dem2 v)) (d2W c) (d2W a)) 0)
     (opW d' (d2W a) (d2W c)).s (opW d' (d2W a) (d2W c)).p (opW d' (d2W a) (d2W c)).q
     (opW d' (d2W a) (d2W c)).a (opW d' (d2W a) (d2W c)).b=false:= by
     simpa [dfc,dws,d2w] using hp'
    obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=2) hsD hm hk hd hnD hSe hbd' hl haD hcD hhp'
    exact ⟨z',r,h1,h2,hmem_cod (λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs,dws,dws],by rw [e,oWRr]⟩) id) hosD⟩
  . have hp':=pF0 (hs.spok c hc) (hs.spok a ha) h d'
    have eop:opW d' (d2W c) (d2W a)=opW d' c a:= by cases d'<;>simp [opW,oWR,dws,dwa,dwb,dwp,dwq]
    rw [← mFmd,← d2w,← eop] at hp'
    have hbd':Bi R d' (d2W c).s (d2W a).s S S':= by simpa [dws] using hb.symm
    have hhp':mF n e (mR_ 2 f m g e (Nat.pred n) z (dem2 v)) (d2W c) (d2W a)
     (Nat.beq (dfc d d' l (wst d l (dem2 v)) (d2W c) (d2W a)) 0)
     (Nat.beq (dfc d d' l (wst d l (dem2 v)) (d2W a) (d2W c)) 0)
     (opW d' (d2W c) (d2W a)).s (opW d' (d2W c) (d2W a)).p (opW d' (d2W c) (d2W a)).q
     (opW d' (d2W c) (d2W a)).a (opW d' (d2W c) (d2W a)).b=false:= by
     simpa [dfc,dws,d2w] using hp'
    obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=2) hsD hm hk hd hnD hSe hbd' hl hcD haD hhp'
    exact ⟨z',r,h1,h2,hmem_cod (λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs,dws,dws,opC],by rw [e,oWRr]⟩) id) hosD⟩
 by_cases h2:a.r=2∨c.r=2
 . exact finish_free (pNPf hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) hneX h2)
 . push Not at h2
   have hr0:a.r=0∨c.r=0:= by
    by_contra h0;push Not at h0
    have h1:a.r=R a.s:=((hcod.1 a ha).resolve_left h0.1).resolve_left h2.1
    have h2':c.r=R c.s:=((hcod.1 c hc).resolve_left h0.2).resolve_left h2.2
    exact hR _ _ _ (by rw [← h1];exact h0.1) (by rw [← h2'];exact h0.2) hb.2.choose_spec.2.2
   have hlt:ls2 v < op d' a.s c.s:= by
    rcases hpor with rfl|rfl|rfl|hlt
    . rw [l2z (λ w hw hw2=>(hcod.2.1 w hw hw2).2 rfl)];omega
    . by_cases hl0:a.s=0
      . rw [l2z (λ w hw hw2=>(hcod.2.1 w hw hw2).2 hl0)];omega
      . exact absurd (hcod.2.2 hl0 a ha rfl) h2.1
    . by_cases hl0:c.s=0
      . rw [l2z (λ w hw hw2=>(hcod.2.1 w hw hw2).2 hl0)];omega
      . exact absurd (hcod.2.2 hl0 c hc rfl) h2.2
    . have:=l2l (λ w hw hw2=>(hcod.2.1 w hw hw2).1);omega
   rcases pNPo hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) hneX h2.1 h2.2 hr0 with h|h
   . have hp':=mFm2 (by simpa [oWs2] using hlt) (pF0 (hs.spok a ha) (hs.spok c hc) h d')
     have eop:opW d' (d2W a) (d2W c)=opW d' a c:= by cases d'<;>simp [opW,oWR,dws,dwa,dwb,dwp,dwq]
     rw [← mFmd,← d2w,← eop] at hp'
     have hbd':Bi R d' (d2W a).s (d2W c).s S S':= by simpa [dws] using hb
     have hhp':mF n e (mR_ 2 f m g e (Nat.pred n) z (dem2 v)) (d2W a) (d2W c)
      (Nat.beq (dfc d d' l (wst d l (dem2 v)) (d2W a) (d2W c)) 0)
      (Nat.beq (dfc d d' l (wst d l (dem2 v)) (d2W c) (d2W a)) 0)
      (opW d' (d2W a) (d2W c)).s (opW d' (d2W a) (d2W c)).p (opW d' (d2W a) (d2W c)).q
      (opW d' (d2W a) (d2W c)).a (opW d' (d2W a) (d2W c)).b=false:= by
      simpa [dfc,dws,d2w] using hp'
     obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=2) hsD hm hk hd hnD hSe hbd' hl haD hcD hhp'
     exact ⟨z',r,h1,h2,hmem_cod (λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs,dws,dws],by rw [e,oWRr]⟩) id) hosD⟩
   . have hp':=mFm2 (by simpa [oWs2,opC] using hlt) (pF0 (hs.spok c hc) (hs.spok a ha) h d')
     have eop:opW d' (d2W c) (d2W a)=opW d' c a:= by cases d'<;>simp [opW,oWR,dws,dwa,dwb,dwp,dwq]
     rw [← mFmd,← d2w,← eop] at hp'
     have hbd':Bi R d' (d2W c).s (d2W a).s S S':= by simpa [dws] using hb.symm
     have hhp':mF n e (mR_ 2 f m g e (Nat.pred n) z (dem2 v)) (d2W c) (d2W a)
      (Nat.beq (dfc d d' l (wst d l (dem2 v)) (d2W c) (d2W a)) 0)
      (Nat.beq (dfc d d' l (wst d l (dem2 v)) (d2W a) (d2W c)) 0)
      (opW d' (d2W c) (d2W a)).s (opW d' (d2W c) (d2W a)).p (opW d' (d2W c) (d2W a)).q
      (opW d' (d2W c) (d2W a)).a (opW d' (d2W c) (d2W a)).b=false:= by
      simpa [dfc,dws,d2w] using hp'
     obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=2) hsD hm hk hd hnD hSe hbd' hl hcD haD hhp'
     exact ⟨z',r,h1,h2,hmem_cod (λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs,dws,dws,opC],by rw [e,oWRr]⟩) id) hosD⟩
lemma mvs {R:ℕ->ℕ} (hR:RR R) {F:ℕ->ℕ->ℕ->List W->Bool}
 (hF:∀{R':ℕ->ℕ} {last':ℕ},RR R'->∀(k t z:ℕ) (v:List W) (S:Finset ℕ),F k t z v=false->StOk P T l k t z v S->CP R' last' v->∀k'≤k,RP R' m T last' k' t S->NSh m T k' t (C m (S:Set ℕ))->False)
 {k t z y last:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S) (hcod:CP R last v) (hlen:2≤v.length)
 (h:mv F l m g k t z v y=false):∀k'≤k,RP R m T last k' t S->NSh m T k' t (C m (S:Set ℕ))->(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S))->False:= by
 intro k' hk hpor hns hy
 obtain ⟨hA,hN⟩:=mvf F l m g k t z v y h
 have hcard:=hs.rep.card
 cases hpor with
 | stop =>
  have:=hs.rep.card;simp at this;omega
 | bi hb hcond hpor1 =>
  rename_i k0 d a b S1
  have hl:=hpor1.live
  have hm:Min R m T (k0+1) t S:=⟨hb.live hl,hns⟩
  obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
  obtain ⟨z',r,hf,hst,hcod'⟩:=nNPb X hR hs hcod hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl hcond hA
  exact hF hR _ _ _ _ _ hf hst hcod' k0 (by simpa using hk) hpor1 (hb.min hl hns).2
 | un hu0 hnoBi hl0 =>
  rename_i k0_u t0_u a0_u S1_u
  have hm:Min R m T (k0_u+1) (t0_u+1) S:=⟨hu0.live hl0,hns⟩
  classical
  let R1:ℕ->ℕ:=λ x=>if x∈S then 3 else 0
  have hR1:RR R1:= by
   intro d' x y hx hy hal
   have hx':x∈S:= by by_contra h';simp [R1,h'] at hx
   have hy':y∈S:= by by_contra h';simp [R1,h'] at hy
   simp only [Al,R1,if_pos hx',if_pos hy'] at hal
   cases d'<;>simp at hal
  have hR1_2:∀d' x y,(R1 x=0∨R1 y=0)->Al R1 d' x y:= by
   intro d' x y hxy;unfold Al;rcases hxy with h|h<;>rw [h]<;>cases d'<;>simp
  have hcodF:∀w∈frz v,w.r=R1 w.s∧w.r≠2:= by
   intro w hw;obtain ⟨w0,hw0,rfl⟩:=fMm hw
   have hws:w0.s∈S:=hs.rep.mem.2 ⟨w0,hw0,rfl⟩
   exact ⟨by simp [R1,hws],by simp⟩
  rcases fMv (k0_u+1) (t0_u+1) S hm (by omega) with
   ⟨k0,d,a,b,S1,hk0,hb,hl⟩|⟨k0,t0,a,d,c,S1,S2,hk0,ht0,hu,hb,hl⟩ |
   ⟨k0,t0,a,a',d,S1,S2,S3,hk0,ht0,hu,hne,hu',hb,hl⟩
  . exact hnoBi k0 d a b S1 hk0 hb hl
  . have ek:k0_u=k0+1:= by omega
    have et:t0=t0_u:= by omega
    subst ek et
    obtain ⟨k,rfl⟩:∃j,k=j+2:=⟨k-2,by omega⟩
    have hl1:=hb.live hl
    have hfS:a^^^m∉S:=λ h=>hu.fresh hl1 hm.2 (sC _ _ (by simpa using h))
    have hmW1:NSh m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S1:Set ℕ))):= by
     intro q u hu' hq hqt hsol
     refine hm.2 (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (sC _ _ (by simpa using hu.sub.1)) (hsol.widen ?_))
     rintro x ((hx|hx)|hx)
     . have hxS:x∈S:= by by_contra h';simp [R1,h'] at hx
       exact Or.inr (Or.inl hxS)
     . have hsub:=hu.sub.2 hx;simp only [Finset.mem_insert] at hsub
       rcases hsub with rfl|hsub
       . exact Or.inl rfl
       . exact Or.inr (Or.inl hsub)
     . exact Or.inr (Or.inr hx)
    have hba:R1 (a^^^m)=0∨R1 c=0:=Or.inl (by simp [R1,hfS])
    rcases fRb hR1_2 hba hb hl hmW1 with hl'|⟨k1,d',x,y,S1',hk1,hx,hy',hb1,hl1'⟩
    . have hb1:Bi R1 d (a^^^m) c S1 S2:= by
       obtain ⟨hab,U,e1,e2,_⟩:=hb
       exact ⟨hab,U,e1,e2,hR1_2 _ _ _ (Or.inl (by simp [R1,hfS]))⟩
      obtain ⟨d1,x1,y1,S2',hb1',hpor2⟩:=lb2r hb1 hl' (hu.min hl1 hm.2).2
      have hhl2:=hpor2.live
      have hxy1:x1=a^^^m∨y1=a^^^m:= by
       by_contra hne'
       push Not at hne'
       have hxS:x1∈S:= by
        have:=hu.sub.2 hb1'.sub.1;simp only [Finset.mem_insert] at this;exact this.resolve_left hne'.1
       have hyS:y1∈S:= by
        have:=hu.sub.2 hb1'.sub.2.1;simp only [Finset.mem_insert] at this;exact this.resolve_left hne'.2
       exact hR1 d1 x1 y1 (by simp [R1,hxS]) (by simp [R1,hyS]) hb1'.2.choose_spec.2.2
      have hsF:=hs.frz
      obtain ⟨wa,hwa,rfl⟩:=hsF.rep.mem.1 hu.sub.1
      have h2:=hN t0 rfl
      obtain ⟨z1,r1,hf1,hst1,hmem1⟩:=nCs X (k:=k+1) hsF hm (by omega) (fLn v).symm (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) h2
      have hm1:Min R1 m T (k0+1) t0 S1:=⟨hb1'.live hhl2,(hu.min hl1 hm.2).2⟩
      obtain ⟨y1_,hF1,hy1⟩:=tsS X hst1 hm1 (by omega)
      have hf1:=(hF1 _).symm.trans hf1
      beta_reduce at hf1
      rw [Bool.cond_eq_ite] at hf1
      split_ifs at hf1 with hf2
      rw [Bool.not_eq_true] at hf2
      have hstep:∃z' r,F k t0 z' r=false∧StOk P T l k t0 z' r S2'∧∀w∈r,(w.s=op d1 x1 y1∧w.r=2)∨w∈r1:= by
       rcases hxy1 with rfl|rfl
       . exact n2b X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb1' hhl2 hy1) hb1' hhl2 (λ h xs hp a c ha hc hax hcy hxs=>by
          subst hxs
          exact Or.inl (pPf (by rw [List.map_map];simpa [Function.comp_def,mkx] using hst1.rep.1) hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (λ e=>hb1'.1 (by rw [← hcy,← e];rfl)))) hf2
       . obtain ⟨z',r,hf,hst,hmem⟩:=n2b X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb1'.symm hhl2 hy1) hb1'.symm hhl2 (λ h xs hp a c ha hc hax hcy hxs=>by
          subst hxs
          exact Or.inl (pPf (by rw [List.map_map];simpa [Function.comp_def,mkx] using hst1.rep.1) hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (λ e=>hb1'.symm.1 (by rw [← hcy,← e];rfl)))) hf2
         exact ⟨z',r,hf,hst,λ w hw=>(hmem w hw).imp (λ ⟨e1,e2⟩=>⟨by rw [e1,opC],e2⟩) id⟩
      obtain ⟨z',r,hf,hst,hmem⟩:=hstep
      have hfr1:op d1 x1 y1≠0:=λ e=>hb1'.fresh hhl2 hm1.2 (by rw [e];simp [C])
      have hos1:∀w∈r1,w.s≠op d1 x1 y1:=λ w hw e=>hb1'.fresh hhl2 hm1.2 (by
       rw [← e];exact sC _ _ (by simpa using hst1.rep.mem.2 ⟨w,hw,rfl⟩))
      have hr1_ne2:∀w∈r1,w.r≠2:=λ w hw=>by
       rcases hmem1 w hw with rfl|hwF
       . simp [notW]
       . exact (hcodF w hwF).2
      have hcod2:CP R1 (op d1 x1 y1) r:= by
       refine ⟨λ w hw=>?_,λ w hw hw2=>?_,λ _ w hw hws=>?_⟩
       . rcases hmem w hw with ⟨_,e2⟩|hw1
         . exact Or.inr (Or.inl e2)
         . rcases hmem1 w hw1 with rfl|hwF
           . exact Or.inl rfl
           . exact Or.inr (Or.inr (hcodF w hwF).1)
       . rcases hmem w hw with ⟨e1,_⟩|hw1
         . exact ⟨e1,hfr1⟩
         . exact absurd hw2 (hr1_ne2 w hw1)
       . rcases hmem w hw with ⟨_,e2⟩|hw1
         . exact e2
         . exact absurd hws (hos1 w hw1)
      exact hF hR1 _ _ _ _ _ hf hst hcod2 k0 (by simpa using hk) hpor2 (hb1'.min hhl2 hm1.2).2
    . have hxS:x∈S:= by by_contra h';simp [R1,h'] at hx
      have hyS:y∈S:= by by_contra h';simp [R1,h'] at hy'
      obtain ⟨S',hbC,hlC⟩:=cUB hu hfS (λ e=>hfS (e▸hxS)) (λ e=>hfS (e▸hyS)) hb1 hl1'
      exact hnoBi (k1+1) d' x y S' (by omega) hbC hlC
  . have ek:k0_u=k0+2:= by omega
    have et:t0_u=t0+1:= by omega
    subst ek et
    obtain ⟨k,rfl⟩:∃j,k=j+3:=⟨k-3,by omega⟩
    have hl1:=hb.live hl
    have hl2:=hu'.live hl1
    have hfS:a^^^m∉S:=λ h=>hu.fresh hl2 hm.2 (sC _ _ (by simpa using h))
    have hfS1:a'^^^m∉S1:=λ h=>hu'.fresh hl1 (hu.min hl2 hm.2).2 (sC _ _ (by simpa using h))
    have hfS':a'^^^m∉S:= by
     intro hmem
     have hne_a:a'^^^m≠a:= by
      intro eq;apply hne
      have:=congrArg (·^^^m) eq
      rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at this
      exact this
     obtain ⟨U,eS,eS1⟩:=hu
     rw [eS,Finset.mem_insert] at hmem
     rcases hmem with h1|h1
     . exact hne_a h1
     . exact hfS1 (by rw [eS1];simp [h1])
    have hmW2:NSh m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S2:Set ℕ))):= by
     intro q u hu1 hq hqt hsol
     refine hm.2 (q+2) (u+2) (by omega) (by omega) (by omega)
      (.un (a:=a) (sC _ _ (by simpa using hu.sub.1))
       (.un (a:=a') (by
        have h1:=hu.sub.2 hu'.sub.1;simp only [Finset.mem_insert] at h1
        rcases h1 with rfl|h1
        . exact Or.inl rfl
        . exact Or.inr (sC _ _ (by simpa using h1))) (hsol.widen ?_)))
     rintro x ((hx|hx)|hx)
     . have hxS:x∈S:= by by_contra h';simp [R1,h'] at hx
       exact Or.inr (Or.inr (Or.inl hxS))
     . have hsub2:=hu'.sub.2 hx;simp only [Finset.mem_insert] at hsub2
       rcases hsub2 with rfl|hsub2
       . exact Or.inl rfl
       . have hsub1:=hu.sub.2 hsub2;simp only [Finset.mem_insert] at hsub1
         rcases hsub1 with rfl|hsub1
         . exact Or.inr (Or.inl rfl)
         . exact Or.inr (Or.inr (Or.inl hsub1))
     . exact Or.inr (Or.inr (Or.inr hx))
    have hba:R1 (a^^^m)=0∨R1 (a'^^^m)=0:=Or.inl (by simp [R1,hfS])
    rcases fRb hR1_2 hba hb hl hmW2 with hl'|⟨k1,d',x,y,S2',hk1,hx,hy',hb2,hl2'⟩
    . have hb1:Bi R1 d (a^^^m) (a'^^^m) S2 S3:= by
       obtain ⟨hab,U,e1,e2,_⟩:=hb
       exact ⟨hab,U,e1,e2,hR1_2 _ _ _ (Or.inl (by simp [R1,hfS]))⟩
      have hsF:=hs.frz
      obtain ⟨wa,hwa,rfl⟩:=hsF.rep.mem.1 hu.sub.1
      have h2:=hN (t0+1) rfl
      obtain ⟨z1,r1,hf1,hst1,hmem1⟩:=nCs X (k:=k+2) hsF hm (by omega) (fLn v).symm (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) h2
      have hm1:Min R1 m T (k0+2) (t0+1) S1:=⟨hu'.live (hb1.live hl'),(hu.min hl2 hm.2).2⟩
      obtain ⟨y1,hF1,hy1⟩:=tsS X hst1 hm1 (by omega)
      have hf1:=(hF1 _).symm.trans hf1
      beta_reduce at hf1
      rw [Bool.cond_eq_ite] at hf1
      split_ifs at hf1 with hf2
      obtain ⟨wa',hwa',rfl⟩:=hst1.rep.mem.1 hu'.sub.1
      obtain ⟨z2,r2,hf3,hst2,hmem2⟩:=nCs X (k:=k+1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' (hb1.live hl') hy1) hu' (hb1.live hl') hwa' (by omega) hf1
      have hm2:Min R1 m T (k0+1) t0 S2:=⟨hb1.live hl',(hu'.min (hb1.live hl') hm1.2).2⟩
      obtain ⟨y2,hF3,hy2⟩:=tsS X hst2 hm2 (by omega)
      have hf3:=(hF3 _).symm.trans hf3
      beta_reduce at hf3
      obtain ⟨z',r,hf,hst,hmem⟩:=nB X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb1 hl' hy2) hb1 hl' (λ h xs hp a c ha hc hax hcy hxs=>by
       subst hxs
       exact Or.inl (pQf (by rw [List.map_map];simpa [Function.comp_def,mkx] using hst2.rep.1) hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
      have hcod3:CP R1 0 r:= by
       refine ⟨λ w hw=>?_,λ w hw hw2=>?_,λ h=>absurd rfl h⟩
       . rcases hmem w hw with ⟨_,e0⟩|hw2'
         . exact Or.inl e0
         . rcases hmem2 w hw2' with rfl|hw1
           . exact Or.inl rfl
           . rcases hmem1 w hw1 with rfl|hwF
             . exact Or.inl rfl
             . exact Or.inr (Or.inr (hcodF w hwF).1)
       . rcases hmem w hw with ⟨_,e0⟩|hw2'
         . omega
         . rcases hmem2 w hw2' with rfl|hw1
           . simp [notW] at hw2
           . rcases hmem1 w hw1 with rfl|hwF
             . simp [notW] at hw2
             . exact absurd hw2 (hcodF w hwF).2
      have hns3:=(hb1.min hl' hm2.2).2
      exact hF hR1 _ _ _ _ _ hf hst hcod3 k0 (by simpa using hk) (l2rP hl' hns3) hns3
    . have hxS:x∈S:= by by_contra h';simp [R1,h'] at hx
      have hyS:y∈S:= by by_contra h';simp [R1,h'] at hy'
      obtain ⟨S1',hb1',hl1'⟩:=cUB hu' hfS1 (λ e=>hfS' (e▸hxS)) (λ e=>hfS' (e▸hyS)) hb2 hl2'
      obtain ⟨S',hbC,hlC⟩:=cUB hu hfS (λ e=>hfS (e▸hxS)) (λ e=>hfS (e▸hyS)) hb1' hl1'
      exact hnoBi (k1+2) d' x y S' (by omega) hbC hlC
theorem ls0:∀(fuel:ℕ) {R:ℕ->ℕ} {last:ℕ},RR R->∀(k t z:ℕ) (v:List W) (S:Finset ℕ),
 look l m g fuel k t z v=false->StOk P T l k t z v S->CP R last v →
 ∀k'≤k,RP R m T last k' t S->NSh m T k' t (C m (S:Set ℕ))->False:= by
 intro fuel
 induction fuel with
 | zero=>intro R last _ k t z v S h;simp [look] at h
 | succ fuel ih =>
  intro R last hR k t z v S h hs hcod k' hk hpor hns
  change (Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (k+1-t) v (λ y=>mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1):Bool)=false at h
  rw [bR,pEq] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,cond_false] at h
   have hlen:2≤v.length:= by
    by_contra hc;rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   have hm:Min R m T k' t S:=⟨hpor.live,hns⟩
   obtain ⟨y,hFy,hyk⟩:=tsS X hs hm hk
   have hy:=(hFy _).symm.trans h
   beta_reduce at hy
   exact mvs X hR (λ hR'=>ih hR') hs hcod hlen hy k' hk hpor hns hyk
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma oSd {R:ℕ->ℕ} (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0)->Al R d a b) (hRne2:∀x,R x≠2) {K:ℕ} {f:ℕ->ℕ->ℕ->List W->Bool}
 (hF:∀(k t z:ℕ) (v:List W) (S:Finset ℕ),f k t z v=false->StOk P T l k t z v S->(∀w∈v,w.r=R w.s) →
  ∀k'≤k,LGt R (max0 v) m T k' t S->NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))->False)
 {k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk P T l k t z v S) (hcod:∀w∈v,w.r=R w.s) (hlen:2≤v.length)
 {k':ℕ} (hk:k'≤k) (hl:LGt R (max0 v) m T k' t S) (hmW:NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ))))
 (hy:y=0∨(y=1∧v.length+t=k∧NK Z0 m T k' t S))
 (h2:mv (look l m g K) l m g k t z v y=false)
 (h1:∀(k0:ℕ) (d:Bool) (a b:ℕ) (S1:Finset ℕ),k'=k0+1->R a≠0->R b≠0->max0 v < op d a b →
  Bi Z0 d a b S S1->Live Z0 m T k0 t S1 →
  ∃z' r,f (k-1) t z' r=false∧StOk P T l (k-1) t z' r S1∧∀w∈r,(w.s=op d a b∧w.r=0)∨w∈v):False:= by
 have hmin:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (CMn Set.subset_union_right)⟩
 rcases fGt hR hR2 hl hmW with hlR|⟨k0,d,a,b,S1,rfl,ha,hb',hlt,hb,hl1⟩
 . exact mvs X hR (λ hR'=>ls0 X K hR') hs ⟨λ w hw=>Or.inr (Or.inr (hcod w hw)),λ w hw h2=>absurd ((hcod w hw).symm.trans h2) (hRne2 w.s),λ h=>absurd rfl h⟩ hlen h2 k' hk (l2rP hlR hmin.2) hmin.2 (hy.imp id λ ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 . obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
   obtain ⟨z',r,hf,hst,hmem⟩:=h1 k0 d a b S1 rfl ha hb' hlt hb hl1.toZ0
   have hfr:R (op d a b)=0:= by
    by_contra hne
    refine hmW k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen λ x hx=>?_)
    have hx':=hb.sub.2.2 hx
    simp only [Finset.mem_insert] at hx'
    rcases hx' with rfl|hx'
    . exact Or.inl (Or.inl hne)
    . exact Or.inl (Or.inr hx')
   have hmaxr:max0 r≤op d a b:=max0_le λ w hw hr0=>by
    rcases hmem w hw with ⟨e1,_⟩|hwv
    . omega
    . have hle:w.s≤max0 v:=max0_mem_le hwv hr0
      omega
   refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) (hl1.mono hmaxr) ?_
   . intro w hw
     rcases hmem w hw with ⟨e1,e2⟩|h
     . rw [e1,e2,hfr]
     . exact hcod w h
   . intro q u hu' hq hqt hs'
     refine hmW (q+1) u hu' (by omega) (by omega) (.bi (d:=d) (a:=a) (b:=b) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (hs'.widen ?_))
     rintro x ((hx|hx)|hx)
     . exact Or.inr (Or.inl (Or.inl hx))
     . have hx':=hb.sub.2.2 hx
       simp only [Finset.mem_insert] at hx'
       rcases hx' with rfl|hx'
       . exact Or.inl rfl
       . exact Or.inr (Or.inl (Or.inr hx'))
     . exact Or.inr (Or.inr hx)
theorem l1s {R:ℕ->ℕ} (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0)->Al R d a b) (hRne2:∀x,R x≠2) {K:ℕ}:∀(fuel k t z:ℕ) (v:List W) (S:Finset ℕ),
 lk1 l m g K fuel k t z v=false->StOk P T l k t z v S->(∀w∈v,w.r=R w.s) →
  ∀k'≤k,LGt R (max0 v) m T k' t S->NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))->False:= by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;simp [lk1] at h
 | succ fuel ih =>
  intro k t z v S h hs hcod k' hk hl hmW
  change (Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (k+1-t) v (λ y=>Bool.rec (motive:=λ _=>Bool) (mv (look l m g K) l m g k t z v y) true
   (nodeO (max0 v) (lk1 l m g K fuel (k-1) t) (pos t) l m g (k-t-y) v.length z v pairsS))) true (Nat.ble v.length 1):Bool)=false at h
  rw [bR,pEq] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,cond_false] at h
   have hlen:2≤v.length:= by
    by_contra hc
    rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   have hmin:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (CMn Set.subset_union_right)⟩
   obtain ⟨y,hFy,hyk⟩:=tsS X hs hmin hk
   have hy:=(hFy _).symm.trans h
   beta_reduce at hy
   obtain ⟨hy1,hy2⟩:=or_false' X hy
   refine oSd X hR hR2 hRne2 ih hs hcod hlen hk hl hmW hyk hy2 λ k0 d a b S1 hk' ha hb' hlt hb hl1=>?_
   subst hk'
   obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
   have hcard:=hs.rep.card
   exact nOb X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hyk) hb hl1 hlt (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs
    have har:wa.r≠0:= by rw [hcod wa hwa,hax];exact ha
    have hcr:wc.r≠0:= by rw [hcod wc hwc,hcy];exact hb'
    exact pAny hp (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwc) hcr) (λ e=>hb.1 (by rw [← hax,← hcy];exact congrArg OD.X.s e))) hy1
end sound
noncomputable section
end
noncomputable section
def topC (l m g K H ph k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y =>
  Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
   (node (lk1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (λ h xs=>pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def stV (l m g B K t p H ph:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool) false (Bool.rec (motive:=λ _=>Bool) false
  (chd (λ z r=>topC l m g K H ph K t z r) g (λ h=>h v) (Nat.sub B (sumc v)))
  (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma tCS (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0)->Al R d a b) (hRne2:∀x,R x≠2) {K k t z:ℕ} {v:List W} {S:Finset ℕ} {M:List (ℕ×ℕ)}
 (hM:mFl M=true) (h:∀p∈M,topC l m g K p.1 p.2 k t z v=false) (hs:StOk P T l k t z v S) (hcod:∀w∈v,w.r=R w.s)
 (hmax0:max0 v=0)
 {k':ℕ} (hk:k'≤k) (hl:Live Z0 m T k' t S) (hmW:NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))):False:= by
 simp only [mFl,Bool.and_eq_true,List.all_eq_true,List.mem_range,List.any_eq_true] at hM
 obtain ⟨hM1,p0,hp0,hp1⟩:=hM
 have un:∀p∈M,2≤v.length∧tst (pos' t) l (k+1-t) v (λ y =>
  Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
  (node (lk1 l m g K K (k-1) t) (pos' t) l m g (k-t-y) v.length z v (λ h xs=>pairsC p.1 h (fs xs))))=false:= by
  intro p hp
  have h:=h p hp
  change (Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (k+1-t) v (λ y =>
   Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
   (node (lk1 l m g K K (k-1) t) (pos t) l m g (k-t-y) v.length z v (λ h xs=>pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1):Bool)=false at h
  rw [bR,pEq] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,cond_false] at h
   refine ⟨?_,h⟩
   by_contra hc
   rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
 have hmin:Min Z0 m T k' t S:=⟨hl,hmW.mono (CMn Set.subset_union_right)⟩
 obtain ⟨y,hFy,hyk⟩:=tsS X hs hmin hk
 have un2:=λ p hp=>(hFy _).symm.trans (un p hp).2
 have hlgt:LGt R (max0 v) m T k' t S:= by rw [hmax0];exact hl.toGt0 hmin.2
 refine oSd X hR hR2 hRne2 (K:=K) (f:=lk1 l m g K K) (l1s X hR hR2 hRne2 (K:=K) K) hs hcod (un p0 hp0).1 hk hlgt hmW hyk ?_ ?_
 . have:=(or_false' X (un2 p0 hp0)).2
   rw [bR,hp1,cond_true] at this;exact this
 . intro k0 d a b S1 hk' ha hb' _ hbi hl1
   subst hk'
   obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
   have hcard:=hs.rep.card
   obtain ⟨p,hpM,hpb⟩:=hM1 ((a+b) % MM) (Nat.mod_lt _ (by decide))
   rw [← hb_mod] at hpb
   exact nB X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hbi hl1 hyk) hbi hl1 (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs
    have har:wa.r≠0:= by rw [hcod wa hwa,hax];exact ha
    have hcr:wc.r≠0:= by rw [hcod wc hwc,hcy];exact hb'
    have hpw:=pCf hp
    have:Std.Symm (λ u w:OD.X=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)) :=
     ⟨λ u w h e=>(h (by rw [Nat.add_comm];exact e)).symm⟩
    exact (hpw.imp (S:=λ u w=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)) λ h e=>Or.inl (h e)).forall
     (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwc) hcr)
     (λ e=>hbi.1 (by rw [← hax,← hcy];exact congrArg OD.X.s e)) (by change hb p.1 (wa.s+wc.s)=true;rw [hax,hcy];exact hpb)) (or_false' X (un2 p hpM)).1
end sound
noncomputable def chk (E Q:List (ℕ×ℕ)) (Z K t H ph:ℕ):Bool :=
 (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p =>
  frc (avl l P m (rawL E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p =>
   anySub (pos t) l v 0 (λ r=>stV l m g B K t p H ph r)))
  (pwr E Z)) (pL (Q.map λ e=>16+(K-t-e.2)))) (pL (Q.map λ _=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma rMS {Q:List (ℕ×ℕ)} {Z L k t:ℕ} {S:Finset ℕ}
 (hp:pOk Z Q=true) (hL:L≤15) (hk:k < L)
 (hI:∀e∈Q,∀q u,u≤t->q < e.2+u->¬ Stp (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW:(S:Set ℕ)⊆WZ [] Z)
 (hl:Live Z0 (mz Z) (tz Z) k t S)
 (lower:NSh (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z)))
 (M:List (ℕ×ℕ)) (hMf:mFl M=true)
 (hchk:∀p∈M,chk [] Q Z (L-1) t p.1 p.2=false):False:= by
 classical
 simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at hp
 obtain ⟨⟨hp0,hp1⟩,hp2⟩:=hp
 have nb:∀{x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw [e,Nat.beq_refl] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:= by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 have hE6:∀e∈([]:List (ℕ×ℕ)),e∈six:= by simp
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,lower.mono (CMn hSW)⟩
 have hbd:∀x∈S,x&&&mz Z=x:= by
  intro x hx
  obtain ⟨w,_,rfl⟩:=hSW hx
  rw [Nat.and_assoc,Nat.and_self]
 obtain ⟨h0,h1⟩:=hm.proper hT (nb hp0) (nb hp1) hbd
 have hproj:∀e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:= by
  intro e he
  obtain ⟨⟨a,b⟩,c⟩:=hp2 e he
  exact ⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
 have hno:∀e∈Q,∀q u,u≤t->q < e.2+u →
  ¬ Stp (mz e.1) (tz Z&&&mz e.1) q u (C (mz e.1) (Im (mz e.1) S)):= by
  intro e he q u hu hq hs
  have h3:=(hproj e he).1
  rw [tz_sub h3] at hs
  exact hI e he q u hu hq (hs.widen (CMn (Im_WZ h3 hSW)))
 have htk:=hm.size.2
 have hpw:pwr [] Z=0∨pwr [] Z∈S:=Or.inl rfl
 obtain ⟨a1,a2,a3⟩:=aSp (lz Z) (PZ Q) (mz Z) (rawL [])
 set v:=(avl (lz Z) (PZ Q) (mz Z) (rawL [])).filter (λ w=>decide (w.s∈S)) with hv
 have hsub:v.Sublist (avl (lz Z) (PZ Q) (mz Z) (rawL [])):=List.filter_sublist
 have hnd:(v.map W.s).Nodup:= by
  rw [List.Nodup,List.pairwise_map]
  exact (a1.sublist hsub).imp λ h=>Nat.ne_of_gt h
 have hrep:Rep v S:= by
  refine ⟨hnd,Finset.ext λ x=>?_⟩
  rw [List.mem_toFinset,List.mem_map]
  constructor
  . rintro ⟨w,hw,rfl⟩
    rw [hv,List.mem_filter] at hw;simpa using hw.2
  . intro hx
    obtain ⟨w,hw,rfl⟩:=hSW hx
    obtain ⟨w',hw',e⟩:=a3 w hw (λ e=>h0 (e▸hx)) (λ e=>h1 (e▸hx))
    exact ⟨w',by rw [hv,List.mem_filter];exact ⟨hw',by simpa [e] using hx⟩,e⟩
 have hwok:∀w∈v,WOk (PZ Q) w:= by
  intro w hw
  obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact mkW_ok _ _ _
 have hcod:∀w∈v,w.r=RZ [] Z w.s:= by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw)
  have:x&&&mz Z∈WZ [] Z:=⟨x,hx,rfl⟩
  change 3=RZ [] Z (x&&&mz Z)
  rw [RZ,if_pos this]
 have hgood:∀w∈v,Good (lz Z) w.s:= by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact wGd (rLs hE6 hx) Z
 have hPlen:(PZ Q).length=Q.length:= by simp [PZ]
 have hPget:∀j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L-1)).1∧Q.getD j (0,L-1)∈Q:= by
  intro j hj
  rw [hPlen] at hj
  simp [PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ _=>16)) (tz Z):= by
  refine ⟨λ i hi=>lz_lg Z i hi,λ j hj=>?_,?_⟩
  . obtain ⟨e1,e2⟩:=hPget j hj
    have h3:=hproj _ e2
    rw [e1,tz_sub h3.1];exact h3
  . rw [pL_pk,List.length_map,hPlen]
    refine pCg λ j hj=>?_
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have hcl:Cl (PZ Q) (tz Z) (L-1) t (λ j=>L-1-t-(Q.getD j (0,L-1-t)).2) S:= by
  intro j hj q u hu hq
  obtain ⟨e1,e2⟩:=hPget j hj
  have memj:j < Q.length:= by simpa [PZ] using hj
  have eqj:Q.getD j (0,L-1-t)=Q.getD j (0,L-1):= by
   simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem memj]
  change q+(L-1-t-(Q.getD j (0,L-1-t)).2)+t < L-1+u at hq
  rw [eqj] at hq
  rw [e1]
  exact hno _ e2 q u hu (by omega)
 have hle:=cLe X hrep hwok hcl hm (by omega)
 have hst:StOk (PZ Q) (tz Z) (lz Z) (L-1) t (pL (Q.map λ e=>16+(L-1-t-e.2))-sumc v) v S:= by
  have hspok:∀w∈v,SpOk (lz Z) w:=λ w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact kWs _ _ _
  refine ⟨hrep,hwok,hgood,hspok,_,λ j _=>by omega,hcl,?_⟩
  rw [sEq hwok,pk16,pSb]
  intro j hj;have:=hle j hj;omega
 have hcov:∀i,(lz Z).testBit i=true->(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:= by
  intro i hli
  right
  rw [cvB]
  obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=lz_lg Z i hli
  obtain ⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2
  obtain ⟨w',hw',rfl⟩:=hrep.mem.1 hw
  exact ⟨w',hw',by rw [spB,hli,pEq,hs];rfl⟩
 have hsz:=hm.size.1
 have hcard:=hrep.card
 have hble:Nat.ble v.length (Nat.sub (Nat.succ (L-1)) t)=true:=Nat.ble_eq_true_of_le (by
  change v.length≤L-1+1-t;omega)
 have hhas:hasP (pwr [] Z) v=true:=hPk (hpw.imp id λ h=>hrep.mem.1 h)
 have all:∀p∈M,topC (lz Z) (mz Z) (pL (Q.map λ _=>16)) (L-1) p.1 p.2 (L-1) t (pL (Q.map λ e=>16+(L-1-t-e.2))-sumc v) v=false:= by
  intro p hpM
  have h2:=hchk p hpM
  simp only [chk,frc_eq,st_eq] at h2
  have h3:=aSf (by simp) h2 v hsub hcov
  simp only [stV,bR,hhas,hble,Bool.cond_true] at h3
  exact chS X (f:=λ z r=>topC (lz Z) (mz Z) _ (L-1) p.1 p.2 (L-1) t z r) (λ h=>rfl) hst hm (by omega) h3
 have hmax0:max0 v=0:=max0_zero λ w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);simp [mkW,mkWC]
 refine tCS X (RZ_R [] Z) (RZ_R2 [] Z) (λ x=>by simp only [RZ];split_ifs<;>omega) hMf all hst hcod hmax0 (by omega) hl ?_
 intro q u hu hq hqt hs
 rw [RZ_set] at hs
 refine lower q u hu hq hqt (hs.widen ?_)
 rintro x ((hx|hx)|hx)
 . exact Or.inl hx
 . exact Or.inl (hSW hx)
 . exact Or.inr hx
lemma rMin {Q:List (ℕ×ℕ)} {Z L k t:ℕ} {S:Finset ℕ}
 (hp:pOk Z Q=true) (hL:L≤15) (hk:k < L)
 (hI:∀e∈Q,∀q u,u≤t->q < e.2+u->¬ Stp (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW:(S:Set ℕ)⊆WZ [] Z)
 (hl:Live Z0 (mz Z) (tz Z) k t S)
 (lower:∀j < k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
 (M:List (ℕ×ℕ)) (hMf:mFl M=true)
 (hchk:∀p∈M,chk [] Q Z (L-1) t p.1 p.2=false):False :=
 rMS hp hL hk hI hSW hl (NSh.of_sol lower) M hMf hchk
end BS
lemma Stp.sCt {m T q u S} (h:Stp m T q u S):u≤q:= by
 induction h<;>omega
def gR (t:ℕ) (e:ℕ×ℕ):ℕ×ℕ:=(e.1,e.2+1-t)
def HG (t:ℕ) (g:ℕ×ℕ):Prop :=
 ∀q u,u≤t->q < g.2+u->¬ Stp (mz g.1) (tz g.1) q u (C (mz g.1) (WZ [] g.1))
lemma gFF {z h t:ℕ} (floor:Imp [] z h) (h0:tz z≠0) (h1:tz z≠mz z)
 (no:∀S:Finset ℕ,(S:Set ℕ)⊆WZ [] z->Live Z0 (mz z) (tz z) h t S->False) :
 HG t (gR t (z,h)):= by
 intro q u hu hq steps
 change q < h+1-t+u at hq
 change Stp (mz z) (tz z) q u (C (mz z) (WZ [] z)) at steps
 have huq:=steps.sCt
 by_cases cap:t≤h+1
 . obtain ⟨k,v,S,hk,hv,count,hS,hl⟩:=steps.lCt
   have hlow:h≤k:= by
    by_contra short
    exact floor k (by omega) (hl.sol.mono le_rfl hS)
   have ek:k=h:= by omega
   have ev:v=t:= by omega
   subst k v
   have hm:Min Z0 (mz z) (tz z) h t S :=
    ⟨hl,(NSh.of_sol λ j hj=>floor j hj).mono (by rintro x (hx|hx);exact hS hx;exact Or.inr hx)⟩
   have hbd:∀x∈S,x&&&mz z=x:= by
    intro x hx
    rcases hS hx with ⟨w,_,rfl⟩|c
    . rw [Nat.and_assoc,Nat.and_self]
    . simp at c;rcases c with rfl|rfl<;>simp
   obtain ⟨ha,hb⟩:=hm.proper (by simp only [tz,nl,Nat.and_assoc,Nat.and_self]) h0 h1 hbd
   apply no S _ hl
   intro x hx
   rcases hS hx with h|c
   . exact h
   . simp at c;rcases c with rfl|rfl
     . exact absurd hx ha
     . exact absurd hx hb
 . omega
noncomputable def gTs (t:ℕ) (before:List (ℕ×ℕ)) (e:ℕ×ℕ):Bool :=
 let Q:=pr (before.map (gR t)) e.1
 pOk e.1 Q&&(e.2+1≤15) &&
  (e.2 < t||!BS.chk [] Q e.1 e.2 t FF 1)
lemma checkedGrade {t:ℕ} {before:List (ℕ×ℕ)} {e:ℕ×ℕ}
 (floor:Imp [] e.1 e.2)
 (prior:∀x∈before,HG t (gR t x))
 (tested:gTs t before e=true):HG t (gR t e):= by
 rcases e with ⟨z,h⟩
 let Q:=pr (before.map (gR t)) z
 change pOk z Q&&decide (h+1≤15)&&(decide (h < t)||!BS.chk [] Q z h t FF 1)=true at tested
 simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true'] at tested
 obtain ⟨⟨hp,hlim⟩,branch⟩:=tested
 have pn:=hp
 simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at pn
 obtain ⟨⟨p0,p1⟩,_⟩:=pn
 have nb:∀{x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw [e,Nat.beq_refl] at h;simp at h
 apply gFF floor (nb p0) (nb p1)
 intro S sw hl
 have hm:Min Z0 (mz z) (tz z) h t S :=
  ⟨hl,(NSh.of_sol λ j hj=>floor j hj).mono (CMn sw)⟩
 rcases branch with lt|chk
 . have:=hm.size.2;omega
 . refine BS.rMin (Q:=Q) (L:=h+1) hp hlim (by omega) ?_ sw hl floor [(FF,1)] ffull ?_
   . intro x hx
     obtain ⟨y,hy,rfl⟩:=List.mem_map.1 (List.mem_of_mem_filter hx)
     exact prior y hy
   . intro p hp
     simp only [List.mem_singleton] at hp
     subst p
     simpa using chk
lemma aG {t:ℕ} {before group:List (ℕ×ℕ)}
 (lower:∀e∈group,Imp [] e.1 e.2)
 (prior:∀e∈before,HG t (gR t e))
 (checks:group.all (gTs t before)=true) :
 ∀e∈group,HG t (gR t e) :=
 λ e he=>checkedGrade (lower e he) prior (List.all_eq_true.1 checks e he)
lemma jG {t:ℕ} {a b:List (ℕ×ℕ)}
 (h1:∀e∈a,HG t (gR t e))
 (h2:∀e∈b,HG t (gR t e)) :
 ∀e∈a++b,HG t (gR t e) :=
 λ e he=>(List.mem_append.1 he).elim (h1 e) (h2 e)
lemma gradeStep {z b t:ℕ} (ht:1≤t) (h0:tz z≠0) (h1:tz z≠mz z)
 (hb:HG t (z,b)) (hprev:HG (t-1) (z,b+1))
 (no:∀S:Finset ℕ,(S:Set ℕ)⊆WZ [] z->Live Z0 (mz z) (tz z) (b+t) t S->False) :
 HG t (z,b+1):= by
 intro q u hu hq steps
 change q < b+1+u at hq
 change Stp (mz z) (tz z) q u (C (mz z) (WZ [] z)) at steps
 by_cases hu':u≤t-1
 . exact hprev q u hu' hq steps
 . have eu:u=t:= by omega
   subst u
   by_cases hqb:q < b+t
   . exact hb q t le_rfl hqb steps
   . have eq:q=b+t:= by omega
     subst q
     obtain ⟨k,v,S,hk,hv,hc,hS,hl⟩:=steps.lCt
     by_cases hv':v≤t-1
     . exact hprev k v hv' (by omega) (hl.steps.widen hS)
     . have ev:v=t:= by omega
       subst v
       by_cases hkb:k < b+t
       . exact hb k t le_rfl hkb (hl.steps.widen hS)
       . have ek:k=b+t:= by omega
         subst k
         have hns:NSh (mz z) (tz z) (b+t) t (C (mz z) (WZ [] z)):= by
          intro q' u' hu1 hq1 hqt hs'
          by_cases hlt:u'≤t-1
          . exact hprev q' u' hlt (by omega) hs'
          . have:u'=t:= by omega
            subst u'
            exact hb q' t le_rfl hq1 hs'
         have hm:Min Z0 (mz z) (tz z) (b+t) t S :=
          ⟨hl,hns.mono (by rintro x (hx|hx);exact hS hx;exact Or.inr hx)⟩
         have hbd:∀x∈S,x&&&mz z=x:= by
          intro x hx
          rcases hS hx with ⟨w,_,rfl⟩|c
          . rw [Nat.and_assoc,Nat.and_self]
          . simp at c;rcases c with rfl|rfl<;>simp
         obtain ⟨ha,hb0⟩:=hm.proper (by simp only [tz,nl,Nat.and_assoc,Nat.and_self]) h0 h1 hbd
         refine no S (λ x hx=>?_) hl
         rcases hS hx with h|c
         . exact h
         . simp at c;rcases c with rfl|rfl
           . exact absurd hx ha
           . exact absurd hx hb0
noncomputable def gUT (t:ℕ) (cur:List (ℕ×ℕ)) (e:ℕ×ℕ):Bool :=
 let Q:=pr cur e.1
 pOk e.1 Q&&(e.2+t+1≤15)&&!BS.chk [] Q e.1 (e.2+t) t FF 1
lemma checkedGradeUp {t:ℕ} {cur:List (ℕ×ℕ)} {e:ℕ×ℕ} (ht:1≤t)
 (hb:HG t e) (hprev:HG (t-1) (e.1,e.2+1))
 (hcur:∀x∈cur,HG t x)
 (tested:gUT t cur e=true):HG t (e.1,e.2+1):= by
 rcases e with ⟨z,b⟩
 let Q:=pr cur z
 change pOk z Q&&decide (b+t+1≤15)&&!BS.chk [] Q z (b+t) t FF 1=true at tested
 simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at tested
 obtain ⟨⟨hp,hlim⟩,chk⟩:=tested
 have pn:=hp
 simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at pn
 obtain ⟨⟨p0,p1⟩,_⟩:=pn
 have nb:∀{x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw [e,Nat.beq_refl] at h;simp at h
 apply gradeStep ht (nb p0) (nb p1) hb hprev
 intro S sw hl
 have hns:NSh (mz z) (tz z) (b+t) t (C (mz z) (WZ [] z)):= by
  intro q' u' hu1 hq1 hqt hs'
  by_cases hlt:u'≤t-1
  . exact hprev q' u' hlt (by omega) hs'
  . have:u'=t:= by omega
    subst u'
    exact hb q' t le_rfl hq1 hs'
 refine BS.rMS (Q:=Q) (L:=b+t+1) hp hlim (by omega) ?_ sw hl hns [(FF,1)] ffull ?_
 . intro x hx
   exact hcur x (List.mem_of_mem_filter hx)
 . intro p hp
   simp only [List.mem_singleton] at hp
   subst p
   simpa using chk
lemma aGU {t:ℕ} {cur group:List (ℕ×ℕ)} (ht:1≤t)
 (hb:∀e∈group,HG t e)
 (hprev:∀e∈group,HG (t-1) (e.1,e.2+1))
 (hcur:∀x∈cur,HG t x)
 (checks:group.all (gUT t cur)=true) :
 ∀e∈group.map (λ x=>(x.1,x.2+1)),HG t e:= by
 intro e he
 obtain ⟨x,hx,rfl⟩:=List.mem_map.1 he
 exact checkedGradeUp ht (hb x hx) (hprev x hx) hcur (List.all_eq_true.1 checks x hx)
lemma jGR {t:ℕ} {a b:List (ℕ×ℕ)}
 (h1:∀e∈a,HG t e) (h2:∀e∈b,HG t e) :
 ∀e∈a++b,HG t e :=
 λ e he=>(List.mem_append.1 he).elim (h1 e) (h2 e)
lemma sG {t:ℕ} {sub sup:List (ℕ×ℕ)}
 (hsup:∀e∈sup,HG t e)
 (hsub:sub.all (λ e=>sup.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true) :
 ∀e∈sub,HG t e:= by
 intro e he
 have h1:=List.all_eq_true.1 hsub e he
 rw [List.any_eq_true] at h1
 obtain ⟨x,hx,h2⟩:=h1
 simp only [Bool.and_eq_true] at h2
 have e1:x.1=e.1:=Nat.eq_of_beq_eq_true h2.1
 have e2:x.2=e.2:=Nat.eq_of_beq_eq_true h2.2
 have:x=e:=Prod.ext e1 e2
 exact this▸hsup x hx
lemma sGU {t:ℕ} {sub sup:List (ℕ×ℕ)}
 (hsup:∀e∈sup,HG t e)
 (hsub:sub.all (λ e=>sup.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true) :
 ∀e∈sub,HG t (e.1,e.2+1):= by
 intro e he
 have h1:=List.all_eq_true.1 hsub e he
 rw [List.any_eq_true] at h1
 obtain ⟨x,hx,h2⟩:=h1
 simp only [Bool.and_eq_true] at h2
 have e1:x.1=e.1:=Nat.eq_of_beq_eq_true h2.1
 have e2:e.2+1≤x.2:=Nat.le_of_ble_eq_true h2.2
 intro q u hu hq st
 exact hsup x hx q u hu (by change q < x.2+u;change q < e.2+1+u at hq;omega) (by rwa [e1])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp13_bs (h12:Imp [] 0 12)
 (h0:∀{S:Finset ℕ},(S:Set ℕ)⊆WZ [] 0->Live Z0 (mz 0) (tz 0) 12 0 S->False)
 (h1:∀{S:Finset ℕ},(S:Set ℕ)⊆WZ [] 0->Live Z0 (mz 0) (tz 0) 12 1 S->False)
 (h2:∀{S:Finset ℕ},(S:Set ℕ)⊆WZ [] 0->Live Z0 (mz 0) (tz 0) 12 2 S->False)
 (h3:∀{S:Finset ℕ},(S:Set ℕ)⊆WZ [] 0->Live Z0 (mz 0) (tz 0) 12 3 S->False)
 (hhi:∀{t:ℕ},4≤t->t < 13->∀{S:Finset ℕ},(S:Set ℕ)⊆WZ [] 0->Live Z0 (mz 0) (tz 0) 12 t S->False) :
 Imp [] 0 13:= by
 intro q hq hsol
 by_cases hq12:q < 12
 . exact h12 q hq12 hsol
 . have hqeq:q=12:= by omega
   subst hqeq
   obtain ⟨k,hk,t,S,hS,hl⟩:=hsol.live
   by_cases hk12:k < 12
   . exact h12 k hk12 (hl.sol.mono le_rfl hS)
   . have hkeq:k=12:= by omega
     subst hkeq
     have hT:tz 0&&&mz 0=tz 0:= by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
     have h0ne:tz 0≠0:= by decide +kernel
     have h1ne:tz 0≠mz 0:= by decide +kernel
     have hCS:C (mz 0) (S:Set ℕ)⊆C (mz 0) (WZ [] 0):= by
      rintro x (hx|hx)
      . exact hS hx
      . exact Or.inr hx
     have hm:Min Z0 (mz 0) (tz 0) 12 t S:=⟨hl,(NSh.of_sol h12).mono hCS⟩
     have hbd:∀x∈S,x&&&mz 0=x:= by
      intro x hx
      rcases hS hx with ⟨w,_,rfl⟩|h
      . rw [Nat.and_assoc,Nat.and_self]
      . simp at h;rcases h with rfl|rfl<;>simp
     obtain ⟨hz0,hz1⟩:=hm.proper hT h0ne h1ne hbd
     have hSW:(S:Set ℕ)⊆WZ [] 0:= by
      intro x hx
      rcases hS hx with h|h
      . exact h
      . simp at h;rcases h with rfl|rfl
        . exact absurd hx hz0
        . exact absurd hx hz1
     have ht13:t < 13:= by have:=hm.size.2;omega
     match t with
     | 0=>exact h0 hSW hl
     | 1=>exact h1 hSW hl
     | 2=>exact h2 hSW hl
     | 3=>exact h3 hSW hl
     | t+4=>exact hhi (by omega) ht13 hSW hl
abbrev Rn:=ℕ->ℕ->ℕ->List W->Bool
def keyW (w:W):((ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ))×(ℕ×ℕ×ℕ):=(((w.s,w.a,w.b),(w.c,w.r,w.p)),(w.q,w.sp0,w.spN))
def fromW (p:((ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ))×(ℕ×ℕ×ℕ)):W:=⟨p.1.1.1,p.1.1.2.1,p.1.1.2.2,p.1.2.1,p.1.2.2.1,p.1.2.2.2,p.2.1,p.2.2.1,p.2.2.2⟩
lemma mapKey (v:List W):(v.map keyW).map fromW=v:= by
 induction v with
 | nil=>rfl
 | cons w t ih =>
  cases w
  simp only [List.map_cons,ih]<;>rfl
def cA (F:Rn) (K T Z:ℕ) (V:List W):Rn:=λ k t z v =>
 if k=K∧t=T∧z=Z∧v.map keyW=V.map keyW then false else F k t z v
lemma cAe {F:Rn} {K T Z:ℕ} {V:List W} (h:F K T Z V=false):cA F K T Z V=F:= by
 funext k t z v
 unfold cA
 split
 . next eqn =>
    obtain ⟨rfl,rfl,rfl,hv⟩:=eqn
    have eqv:=congrArg (List.map fromW) hv
    rw [mapKey,mapKey] at eqv
    subst v
    exact h.symm
 . rfl
noncomputable def tC0 (p q:Rn) (l m g K H ph k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y =>
  Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv p l m g k t z v y) (Nat.beq ph 1)) true
   (node (q (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (λ h xs=>pairsC H h (fs xs))))) true (Nat.ble v.length 1)
noncomputable def sC0 (p0 q0:Rn) (l m g B K t p H ph:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool) false (Bool.rec (motive:=λ _=>Bool) false
  (chd (λ z r=>tC0 p0 q0 l m g K H ph K t z r) g (λ h=>h v) (Nat.sub B (sumc v)))
  (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
noncomputable def rC0 (p0 q0:Rn) (E Q:List (ℕ×ℕ)) (Z K t H ph:ℕ):Bool :=
 (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p =>
  frc (avl l P m (rawL E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p =>
   anySub (pos t) l v 0 (λ r=>sC0 p0 q0 l m g B K t p H ph r)))
  (pwr E Z)) (pL (Q.map λ e=>16+(K-e.2)))) (pL (Q.map λ _=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma rCs (E Q:List (ℕ×ℕ)) (Z K t H ph:ℕ) :
 rC0 (look (lz Z) (mz Z) (pL (Q.map λ _=>16)) K)
  (lk1 (lz Z) (mz Z) (pL (Q.map λ _=>16)) K K) E Q Z K t H ph =
  chk E Q Z K t H ph:= by
 unfold rC0 chk
 simp only [frc_eq,st_eq]<;>rfl
namespace BS
noncomputable def tC0 (p q:Rn) (l m g K H ph k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y =>
  Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv p l m g k t z v y) (Nat.beq ph 1)) true
   (node (q (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (λ h xs=>pairsC H h (fs xs))))) true (Nat.ble v.length 1)
noncomputable def sC0 (p0 q0:Rn) (l m g B K t p H ph:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool) false (Bool.rec (motive:=λ _=>Bool) false
  (chd (λ z r=>tC0 p0 q0 l m g K H ph K t z r) g (λ h=>h v) (Nat.sub B (sumc v)))
  (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
noncomputable def rC0 (p0 q0:Rn) (E Q:List (ℕ×ℕ)) (Z K t H ph:ℕ):Bool :=
 (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p =>
  frc (avl l P m (rawL E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p =>
   anySub (pos t) l v 0 (λ r=>sC0 p0 q0 l m g B K t p H ph r)))
  (pwr E Z)) (pL (Q.map λ e=>16+(K-t-e.2)))) (pL (Q.map λ _=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma rCs (E Q:List (ℕ×ℕ)) (Z K t H ph:ℕ) :
 rC0 (look (lz Z) (mz Z) (pL (Q.map λ _=>16)) K)
  (lk1 (lz Z) (mz Z) (pL (Q.map λ _=>16)) K K) E Q Z K t H ph =
  chk E Q Z K t H ph:= by
 unfold rC0 chk
 simp only [frc_eq,st_eq]<;>rfl
end BS
def cg0:ℕ:=(rawP.getD 3 0&&&mz 0)|||(rawP.getD 4 0&&&mz 0)
def cg1:ℕ:=(rawP.getD 0 0&&&mz 0)&&&(rawP.getD 1 0&&&mz 0)
def cg2:ℕ:=(rawP.getD 2 0&&&mz 0)|||(rawP.getD 4 0&&&mz 0)
def cg3:ℕ:=(rawP.getD 0 0&&&mz 0)|||(rawP.getD 2 0&&&mz 0)
def cg4:ℕ:=(rawP.getD 0 0&&&mz 0)|||(rawP.getD 1 0&&&mz 0)
def cg5:ℕ:=(rawP.getD 3 0&&&mz 0)&&&(rawP.getD 4 0&&&mz 0)
def cg6:ℕ:=(rawP.getD 2 0&&&mz 0)&&&(rawP.getD 4 0&&&mz 0)
def cg7:ℕ:=(rawP.getD 2 0&&&mz 0)|||(rawP.getD 3 0&&&mz 0)
def cg8:ℕ:=(rawP.getD 1 0&&&mz 0)|||(rawP.getD 3 0&&&mz 0)
def cg9:ℕ:=(rawP.getD 2 0&&&mz 0)&&&(rawP.getD 3 0&&&mz 0)
def cg10:ℕ:=(rawP.getD 4 0&&&mz 0)&&&cg4
def cg11:ℕ:=(rawP.getD 3 0&&&mz 0)&&&cg4
def cg12:ℕ:=(rawP.getD 4 0&&&mz 0)|||(rawP.getD 5 0&&&mz 0)
def cg13:ℕ:=(rawP.getD 0 0&&&mz 0)|||(rawP.getD 4 0&&&mz 0)
def cg14:ℕ:=(rawP.getD 1 0&&&mz 0)|||(rawP.getD 4 0&&&mz 0)
def cg15:ℕ:=(rawP.getD 0 0&&&mz 0)|||(rawP.getD 3 0&&&mz 0)
def cg16:ℕ:=(rawP.getD 2 0&&&mz 0)&&&(rawP.getD 5 0&&&mz 0)
def cg17:ℕ:=(rawP.getD 1 0&&&mz 0)|||(rawP.getD 2 0&&&mz 0)
def cg18:ℕ:=cg3&&&cg4
def cg19:ℕ:=(rawP.getD 0 0&&&mz 0)&&&(rawP.getD 4 0&&&mz 0)
def cg20:ℕ:=(rawP.getD 1 0&&&mz 0)&&&(rawP.getD 2 0&&&mz 0)
def cg21:ℕ:=(rawP.getD 0 0&&&mz 0)&&&(rawP.getD 3 0&&&mz 0)
def cg22:ℕ:=(rawP.getD 1 0&&&mz 0)&&&(rawP.getD 3 0&&&mz 0)
def cg23:ℕ:=(rawP.getD 3 0&&&mz 0)&&&cg13
def cg24:ℕ:=(rawP.getD 1 0&&&mz 0)&&&cg13
def cg25:ℕ:=(rawP.getD 2 0&&&mz 0)&&&cg13
def cg26:ℕ:=(rawP.getD 3 0&&&mz 0)|||(rawP.getD 5 0&&&mz 0)
def cg27:ℕ:=(rawP.getD 1 0&&&mz 0)|||(rawP.getD 5 0&&&mz 0)
def cg28:ℕ:=(rawP.getD 4 0&&&mz 0)|||cg21
def cg29:ℕ:=(rawP.getD 1 0&&&mz 0)|||cg11
def cg30:ℕ:=(rawP.getD 1 0&&&mz 0)&&&(rawP.getD 4 0&&&mz 0)
def cg31:ℕ:=(rawP.getD 4 0&&&mz 0)|||cg9
def cg32:ℕ:=(rawP.getD 0 0&&&mz 0)|||cg5
def cg33:ℕ:=(rawP.getD 1 0&&&mz 0)|||cg5
def cg34:ℕ:=(rawP.getD 0 0&&&mz 0)&&&(rawP.getD 2 0&&&mz 0)
def cg35:ℕ:=(rawP.getD 0 0&&&mz 0)&&&(rawP.getD 5 0&&&mz 0)
def cg36:ℕ:=0x1fff0383ffe01c01ffc00188000001803e0200f1026140a402900b8819081900d4481c800000000000000007121c483124b12244978480c2e910061062462440c48010e3ffe18fff0000100000007ff800000007ff800002222222222222222
def cg37:ℕ:=0x1fff038000000001ffc0018800000100320200d102210084021008801100110094481480000000000000000103040c10303030c0d1c0c260201800112072076a40c000000001afff4000c0000000000000000007ffb6fff0000aaaa0000aaaa
def cg38:ℕ:=0x1fff0383ffe01c0000000188000001803c0200e1024140a002800b0818081800c408188000000000000000020118046014801200464042a0c08815004014032a804000ebffe000004000c00000000002000600000006fff00aa00aa00aa00aa
def cg39:ℕ:=cg38^^^mz 0
def cg40:ℕ:=0x7ffdfff5fff5b80000000000000000000110100f03687c10f8303800e0038007000700380007000000000000000000180060018007801e011e01660300000003003000060000000000dafff5ffec000000000000000000000000000000ffff00000000
def cg41:ℕ:=0x7ffdfff40000000000001ddffc0000000110000c23487100c20030c0c3030806100670330c06400000000000000000106041810607061c1918180402030003320e20c4041800000000dafff00000000000000000000fff7ffb00000000ff000000ff00
def cg42:ℕ:=cg41^^^mz 0
def cg43:ℕ:=0x7ffdfff5fff5b83ffe01dddffdffdabff110180ffb687fd0ffb43af0ebc3be879c87fc3fed87fc00000000000000007971e5c7974f973e5d7e5d6e2f9b8173372f72f6ae5c010ebffedafff5ffed00000007ffa0006fff7ffb6fffaaaaffffaaaaffff
def cg44:ℕ:=cg43^^^mz 0
def cg45:ℕ:=0x1fff000018000000001c001ffc20000100004110820804920102042810402080228108902300000000000000000085021408504851a1406156201028002310b10b2a21400000000c20005ffec000000000000000fff00036fff0000cccc0000cccc
def cg46:ℕ:=0x7ffc0001fff4000000001c0001ffd8000100100a12604890b10028a0a08284050805482ac18520000000000000000008602180860686121816194001030003210c10e6021800000000d80005ffe0000000000000000fff7ff860000000f0f00000f0f0
def cg47:ℕ:=0x1fff7ffd00000001fff5b80000000000000000000221b27300218c133830c803200c8019001900c800190000000000000000002803a00e804880220066016a0d000040050050000a00006ebffe000005ffec0000000000000000000000000000ff00ff00000000
def cg48:ℕ:=0x1fff7ffd00000001fff5b83ffeddc01ffdffdabff221ba73f8218fd33fb4cb732dccbe99fd999ccde599fc000000000000000079b3e6cf9b4b9b2e6d7e6d6e2f9d937117377376ae6c016ebffe1afff5ffed00000007ffafff60007ffb6fffaaffaaffaaffaaff
def cg49:ℕ:=cg48^^^mz 0
def cg50:ℕ:=0x7ffdfff00017ffc0005fff438000000000000000000074530db02635c16b011a806a01a8035003501a800350000000000000000017005c003005b00240178000c0e000040060060000c01c10e3ffe18fff00000000000000000000000000000003333333300000000
def cg51:ℕ:=0x7ffc0001fff000018000001c01c001ffc200003082241108a081492050214685040a290a2850890a3000000000000000008ac22b18ac04ac52b002b140412616026158158002b01c600000c00001ffe00001fff0000fff0fff000000004444444444444444
def cg52:ℕ:=cg51^^^mz 0
def cg53:ℕ:=0x7ffc0007ffd0001fff5fff1bbbffe1dc1dffc001abff4749ab7e92abf556eb55e557f55faabb5abb55d6cabdc0000000000000000f331ccd7334b336ccd7ccc2e6eb9857156676676accc1d0ebffe1afff4000d0001fff7ffa00060007ffb6fffafafafafafafafaf
def cg54:ℕ:=0x1fff00007ffdfff5fff5b83ffec01ddffdffdabff311384fbb697fd2ffb4bbf2ebcbae97dc17fcbfed97fc00000000000000011cf773c9cf17cf1f3d5f3d668bcfb207339f39f6a73dc06e0000dafff5ffed7ffc0000002fff0fff7ffb6ffff0f0fffff0f0ffff
def cg55:ℕ:=0x7ffc7ffdfff5fff5b800001c1ddffdffdabff130922f3b68fdd1fbb078f1e7c78e0f3d0f7c7bed8f7c00000000000000009af26bddaf07af5ebd1ebd66432f9713735f35f6a6bc1c608000dafff5ffec0001fff0002fff6fff7ffb6fffccccffffccccffff
def cg56:ℕ:=cg55^^^mz 0
def cg57:ℕ:=0x7ffc0000000000018000001c000001ffc200002082201000808109204021048404082908084081083000000000000000000892224c8900890224062562010c931001111132a22400608000000005ffec00000000002fff600000006fff00cc00cc00cc00cc
def cg58:ℕ:=0x1fff7ffd7ffc0001fff5b83ffedddc0001ffdabff321ba7bda61ced3bdb4ebb3acceb69ded9dcceee19dbc00000000000000012cf7b3cecf5ecf333c773d6a8dcfb357259d59f6ab3dc06ebffed80005ffed7ffc0000002fff6fff7ff86ffff0fff0fff0fff0ff
def cg59:ℕ:=cg58^^^mz 0
def cg60:ℕ:=0x1fff7ffd0001fff1fff5b83ffeddc1c001ffdabff231ba77d929aed37db4db336ecdb69bed9bacdce99bbc0000000000000000aad3ab5ead4cad7ab466b56a4d2e9752755b55b2aab41c6ebffec20005ffec0001fff0002fff6fff00036fffccffccffccffccff
def cg61:ℕ:=cg60^^^mz 0
def cg62:ℕ:=0x1fff00007ffc0001fff4003ffec01c00000018000301384a82614a12b404ab82a80aa095c015c0ae409580000000000000000104251080421242010851080088c12005008408440109c00e000018000000017ffc000000000000007ff800003030303030303030
def cg63:ℕ:=0x7ffdfff00017ffc0005fff43bbffec1dc1ffdffd8bff74538dbfa635fd6b795aff6b9dafeb5dcb5ddafe5b5ec00000000000000017de7f78bde5fde37797f794cafdf326727bc7be60f79c16e3ffed8fff5ffe17ffc0007ffafff0fff7ff86000f3f3f3f3f3f3f3f3
def kw0 (s a b r:Nat):W:=mkWC (lz 0) s a b (Nat.lor a b) r
def J0:=0x40008400000000002000000000210840000000000000000000000000000002000000
def J1:=0x4e75ace739ceb39d2b3adab4aceb5ada739d6b3aceb3a52b5ad6318d6939c6939ce72
def J2:=0x4e959ce74a5295ad674ad694ad6749d274a5692ad6b5ad695ad653956b394e529ce72
def J3:=0x4e95a4e75ad274a4e95ad2d4ad295a5675ad674ad2b49ce75ad6729d673a4a719ce72
def J4:=0x5275ad294a4eb4a4eb4ada94ad2b4ada94a56b2ad2b49ceb5ad6529567394a939ce72
def J5:=0x5293ad2b59d2b49ceb5adad49d2b6ad2b59d6b49d2939ceb59ce729d273a4a939ce32
def J6:=0x52b4a5275a56759d295ad2d4a5695a5275a5674a5673ad275a52739ceb3a4e719ce52
def J7:=0x5693a5693a5273ad2b49da93ad6b4a5a93a4e729ceb5a56b4ad253956b394e9394672
def J8:=0x5694ad6949d2b59d2b4ada94a56b4ad6949d6b2a5673ad2b5a525394eb394e939ce52
def J9:=0x20000010000000001000000000000000000000800000000
def J10:=0x8001000000040000001000000800100000000000800100400000000000008000
def J11:=0x800000000000000000000000000210000000000004000000000000
def J12:=0x40000000000000000000000000000840000000000200000000000
def J13:=0x4e73aceb59ceb39ceb5adad49ceb6ad2b59d6b49ce739ceb59ce719ce73a46939ce32
def J14:=0x4e73aceb59ceb39ceb5adad49ceb6ad2b59d6b49ce93a4eb59ce719d293a46939ce32
def J15:=0x5294ad2b5a52b49ceb5adad4a52b6ad6b5a56b4a52739ceb5a52729ce73a4a939ce52
def J16:=0x56b39d6b39d694a4eb5a5ad29d6b69d2b39d2939d2949ceb39ce739d2b3a4e938ca32
def J17:=0x4e75a4e75ace739d295ad2d4ace95a5675ad674aceb3a5275ad6719d693a46719ce72
def J18:=0x4e959ce95ad294a4e75ad6d4ad2749d295ad694ad2b49ce95ad6729d673a4a529ce72
def J19:=0x4e75ace94a4eb39d2b4ada94aceb4ada94a56b2aceb3a52b5ad65195693946939ce72
def J20:=0x5275ad2739ceb4a4eb3adab4ad2b5ada739d6b3ad2b49ceb5ad6328d6739ca939ce72
def J21:=0x56949d693a5294aceb4a5a92ad6b49da93a5292a52b59d6b3ace53956b394e938ca72
def J22:=0x5674ad6739ceb59d2b3adab4a56b5ad6739d6b3a5673ad2b5a52338ceb39ce939ce52
def J23:=0x5693ad6949d2b5a4eb4ada949d6b4ad2949d6b29d694aceb59ce53952b394e939ce32
def J24:=0x5295a5274a5275ad694ad294ad694a5674a5672ad6b5ad675ad653956b394e719ce72
def J25:=0x4e749ceb3ace939ceb5a5ad2aceb69dab3ad293a4eb39d2b3ace719d693a46938ca72
def J26:=0x5293a52b4ad273a4eb59dad3ad2b6a5ab4ace729ceb49ceb4ad2729d673a4a9394672
def J27:=0x52b3a52759d675a4e95ad2d49d695a52759d6749d694ace759ce739d2b3a4e719ce32
def J28:=0x4e749ce739ce739d294a56b3a4e76adab5aceb4ace73a52739d6319d691a46939ce71
def J29:=0x4e73a4e949ce9394a94a56b39ce95a52949d2939ce5294a949ce5194a529c67294a31
def J30:=0x20000200000000400000000002000020000000002000000000000000100000
def J31:=0x100000080000040000000080000040008000080000040008400000000000000020
def J32:=0x42000421084010800100000004000002108000004010000000021080000040000000
def J33:=0x40008400000000002000020000210840000001000000000000000000000802000000
def J34:=0x20000000000000000000000002000000000000000000000000000000000000
def J35:=0x40000400000000000000000000000000000000000000000000000000000000000000
def J36:=0x20000200040000400000000002000020000000842000000000200000100000
def J37:=0x2000000004000000000000000000000000000000000000000000000000000000000
def J38:=0x40000020000010000000001000000840000000000200800000000
def J39:=0x100000080000040000000080000040008000080000840008400000200000000020
def J40:=0x800000000000000000000000000010000000000000000000000000
def J41:=0x20000200800000400000000002000020000210002000000004000000100000
def J42:=0x1000000000000000000000000100000000000000000000000000000000000
def J43:=0x100000000210000008020000010000000421084000000000000000000800000400
def J44:=0x80000000000000000000000008000000000000000000000000000000000
def J45:=0x800000020000010000000001000210000000000004000800000000
def J46:=0x46339c6738c6939ce73ad6b49ce749ca738d6939ce93a4e959ce318d2939c6529ce32
def J47:=0x46719c6949ce719ca759d6d39ce749ca949ce728c6939ce949ca719d293a465294632
def J48:=0x4a51a4ab49ca71946b59dad39cab6a52b49ce728c692946b49ca709d253a429394632
def J49:=0x4a52acab594ab28c6b5adad494ab6aceb5956b494a51946b594a709ca53a42939ce12
def J50:=0x4a53a4a7494a739ce94ad2949ce94a4e74956729ce93a4e759ce5195293946719ce32
def J51:=0x4a729ca739ce729c695a52d29ce959ce739d27394a9394e739c6719d293a46718ca32
def J52:=0x4e31a4e738c6719cab39dab39ceb5a52738ce728c6939ceb49ca318d2939c69394632
def J53:=0x4e32ace738c6b38cab3adab494eb5ace738d6b394e51a4ab594a318ca939c6939ce12
def J54:=0x4e529ce9394a929c6b4a5a929ceb49d2939529294a9394eb39c65195293946938ca32
def J55:=0x4a53a4a7494a739ce94ad2949ce94a4e74956729ce739ce759ce5194e73946719ce32
def J56:=0x4e94a4e75a527494a95ad2d4a5295a5275a5674a525294a75a52729ca53a4a719ce52
def J57:=0x5274ad2949ceb494ab4ada94a52b4ad6949d6b2a525294ab5a525294a5394a939ce52
def J58:=0x5274ad2949ceb49ceb4ada94a52b4ad6949d6b2a52739ceb5a525294e7394a939ce52
def J59:=0x4a529ca749ce7394e739d29294a749ce95a5294a52539ce749d2519ce72a4a529ce50
def J60:=0x4a549ca7394a949ce73ad6b4a52749ce7395693a52739ce95a52328ce739ca529ce52
def J61:=0x4a749ca95a4e9394675ad6d4a4e749ce95a5694a4e728c695a52719ce33a46529ce52
def J62:=0x4a929ca94a52729ca759d6d3a52749ce94a4e7294a7394e94a4e729ce73a4a5294652
def J63:=0x4a939ca959d2948ca75ad6d49d2749ce959d6949d2319ca959ce729c673a4a529ce32
def J64:=0x4e54ace7394ab3946b3adab4a4eb5ad673956b3a4e728c6b5a52318ce339c6939ce52
def J65:=0x4e729ca7394a728c6949d6b29ce769d6b3a4e939ce338ce7394a309ce71a4a938ca51
def J66:=0x4e72a4eb4a4e72946b59dad3a4eb6a56b4a4e7294a728c6b4a4e719ce33a469394652
def J67:=0x4e74a4e749ce749ce94ad294a5294a52749d672a52739ce75a525294e7394a719ce52
def J68:=0x4e939ce73a52739c695a52d2a52959d273a52739ce738ce73a4a729ce73a4a718ca52
def J69:=0x5252a527394a729cab39dab3a52b5a567394e7294a7394eb4a4e328ce739ca9394652
def J70:=0x5253ad27394ab48cab3adab49d2b5ad273956b39d2319cab59ce328c6739ca939ce32
def J71:=0x5292a52b49d2728c6b59dad39d2b6a52b49ce7294a3194ab49ca729c673a4a9394632
def J72:=0x52939d2b39d2939cab5a5ad29d2b69d2b39d2939ce9394ab39ce729d273a4a938ca32
def J73:=0x4e7394e739ce5294a95a52d29ce9594e739d2539ca9294a739ce719d293a46718ca32
def J74:=0x4e739ce9294e9294ab4a5a929ceb49d292952919ca9294ab39ce5195293946938ca32
def J75:=0x4e938ce939d2739c675a56d29d2748ca939d2739ce938c6939ce729d273a4a528ca32
def J76:=0x52739d2718ce939c6b3a5ab29d2b59d2718d2929ce938c6b39ce328d2739ca938ca32
def J77:=0x52939527295254a4e94a52929d69494e72952519d2949ce739ce53952b394e718ca32
def J78:=0x56729d6718ce9494ab3a5ab2956b59ce718d292952529cab394a338cab39ce938ca12
def J79:=0x56939569295294a4ab4a5a919d6b495292952929d29494eb29ca53952b394e9384a32
def J80:=0x56b29d6b39567394ab59dad2956b69ceb394e7294e529cab394a739cab3a4e938c612
def J81:=0x56b39d6b39d6739ceb59dad29d6b69d2b39ce729ce739ceb39ce739ceb3a4e938c632
def J82:=0x4e53a4e549ca7394a94ad2949ce93a4e549d6729ce92a4a759ce5195293946719ce32
def J83:=0x4e5494e53a4a529ca94a5292ace9395653a5252a4ab395273ace5195693946718ca72
def J84:=0x4e759ce75ace739ce75ad2d4ace749d275ad674aceb39ce75ad6719d673a46519ce72
def J85:=0x4a7594a74a4e94a4a54ad694ad25294e74a5692ad2b494a95ad6529565394a329ce72
def J86:=0x4a9394a959d2949c655ad6d49d25394a959d6949d293946959ce729d253a4a329ce32
def J87:=0x4a948ca93ad273a4655a56d2ad2538ce93ad273a4eb48ca93ace729d653a4a328ca72
def J88:=0x4e759ce74a4e94a4e74ad694ad2739d274a5692ad2b49ce95ad6529567394a529ce72
def J89:=0x4e939ce959d2949ca75ad6d49d2749ce959d6949d2939ca959ce729d273a4a529ce32
def J90:=0x465394a539ca739ce339ce929ca539d2539d293ad2949ce74a56318d6729ca529ce70
def J91:=0x465394a749ce7394a339ce929ca549ce95a5294a52729ca749d2519ce72a4a529ce50
def J92:=0x46938c674ad252a4a359d2d3ad2328ca74ace529cab494e74ad2729d673a4a1194672
def J93:=0x4a9494a95a529494a55ad6d4a525394e95a5694a52729ca95a52729ce73a4a329ce52
def J94:=0x4a759ca74a4e939d274ad694ace739d274a5692aceb3a5295ad65195693946529ce72
def J95:=0x4e74ace949ceb394eb4ada94a4eb4ad6949d6b2a4e72a4eb5a525194e93946939ce52
def J96:=0x46749c6749ce938ce74ad694a4e729d2749d692a4e71a4e95a525194e93946529ce52
def J97:=0x4a55a4a539ca739d293ad254ace92a56539d670aceb3a5275ad6318d693846719ce72
def J98:=0x4a73a4a5494e7394a94ad2949ce93a5254956729ce92a4a759ce5195293946719ce32
def J99:=0x4a749ca52a4e729ca94a5292ace939d652a5271a4ab395273ace5195693946718ca72
def J100:=0x4e53ace7394ab394ab3ada549ceb2ad273956b09ce92a4ab59ce318d293846939ce32
def J101:=0x4a749ca5394e9494a73ad6b4a52739d25395693a52729ca95a52328ce739ca529ce52
def J102:=0x4e9494e73a5274ace74a5692ad67395273a5272a52b59d693ace53956b394e528ca72
def J103:=0x4e548ce5194a74ace72a5672ad6728d25195271a52b59d693ace13856b38ce528ca72
def J104:=0x4e748ce73a4e73a4674a5692ad2728d273a5272a4eb48ce93ace529567394a528ca72
def J105:=0x4e938ce739d2749ca74a5692a56728d2739d2729d2739d293a4a5394eb394e528ca52
def J106:=0x52739d2939ce939c6b4a5a92a52b49d6939d2929ce738ceb3a4a5294e7394a938ca52
def J107:=0x52739d293a4e73a4ab49da92ad2b49da93a4e719ceb494eb3ace529567394a938c672
def J108:=0x5274952529ce54ace93a5252ad692956529d250a52b59d673ace338d6b384e718ca72
def J109:=0x56739d6739ce73aceb39da92ad6b49da739ce729ceb59d6b3ace338d6b394e938c672
def J110:=0x4e549ce539ca9494a73ad6b4a52739ce539d693a52729ca95a52328ce739ca529ce52
def J111:=0x4e739ce749ce949c674ad6949d2729ca749d6929d2939c6959ce529527394a529ce32
def J112:=0x5673ad6739ceb59ceb3ada949d6b4ad2739d6b29d673aceb59ce338ceb394e939ce32
def J113:=0x4e75a4e54a4e54a4e94ace74ad293a5654a5651ad2b49ce55ad652956738ca709ce72
def J114:=0x5294a52549d2559d294ace74a5693a52549d651a5673ad255a525394eb38ce709ce52
def J115:=0x4a7594a54a4e54a4e54ace94ad25294e54a5652ad2b49ce55ad6529567394a309ce72
def J116:=0x4e759ce739ce75ad673ad294ad6749d2739d672ad6b5ad675ad6338d6b394e519ce72
def J117:=0x4e739ceb3ace739ceb59dad2aceb69dab3ace729ceb39ceb3ace719d673a46938c672
def J118:=0x4a7394a94ace529c6759d6d3ace7495294ace529cab38c694ad2719d633a465294672
def J119:=0x4eb39ce759d6759ce75ad2d49d6749d2759d6749d673ace759ce739ceb3a4e519ce32
def J120:=0x4eb39ce94ad673ad2759d6d3ad6749d294ace729ceb5a5694ad2739d6b3a4e5294672
def J121:=0x52b49d273ad674ace95a52d2ad6959d673ad273a52b59d673ace739d6b3a4e718ca72
def J122:=0x46728c6529ce319ce54952b2a4e349d294ac6729c6739d2529d2319d691a465294671
def J123:=0x4a539ca7394a728ca94a56b39ca76ad6b5a4eb4a4a3194a73952309ce51a42939ce51
def J124:=0x4e74aceb5a4eb39ceb5adad4a4eb6ad6b5a56b4a4e73a4eb5a52719ce93a46939ce52
def J125:=0x4e759ce95ace939d275ad6d4ace749d295ad694aceb3a5295ad6719d693a46529ce72
def J126:=0x4e949ce739ce739d674a52b3a52749d295ace94ad675ad6739d6319d6b1a4e529ce71
def J127:=0x4eb39ce959d695a4e75ad6d49d6749d2959d6949d694ace959ce739d2b3a4e529ce32
def J128:=0x4eb49ce93ad674ace75a56d2ad6749d293ad273a52b59d693ace739d6b3a4e528ca72
def J129:=0x52749ce739ce739d693a5693a5275ada739ceb3ad675ad6739d6318d6b19ce939ce71
def J130:=0x52939ce739ce739d294a56b39d276ad6b5a4eb4a5673ad2739d2319ceb1a4e939ce51
def J131:=0x52949d2b3ad293a4eb5a5ad2ad2b69dab3ad293a4eb49ceb3ace729d673a4a938ca72
def J132:=0x52b39d274ad673ad2959d2d3ad6959d674ace729ceb5a5674ad2739d6b3a4e7194672
def J133:=0x5673ad6739ceb5a4eb3adab49d6b5ad2739d6b39d694aceb59ce338d2b39ce939ce32
def J134:=0x56b39d6b3a56949ceb5a5ad2a56b69d6b3a52939d2739d2b3a4e739ceb3a4e938ca52
def J135:=0x56b3a56b49d673a4eb59dad39d6b6a52b49ce729ce94a4eb49ce739d2b3a4e9394632
def J136:=0x4633946528c67394a52a52939ce5394a528d2729ce5294a749ce1184a529463294631
def J137:=0x4a539ca5394a5394a73a4e739ce739ce53952519ce5294a549ce318ca528c65294231
def J138:=0x4e319ce528c65194692956929ce949d2528ca518c6528ca939ca1184a52946708ca31
def J139:=0x4a549ca54a4a5294e74a4eb3a4a749d254a5253a4a929ce54a5250952729c25294251
def J140:=0x4a7494a74a4e739ca54a52b3a4e5394e74a5273a4e9394a74a5251952529c63294651
def J141:=0x529295292952739ca949d6b19529594e9294e7294e7394a9294a5294e929ca7184a11
def J142:=0x4a5394a92a4a7294a949d6b1a4a9595692a4e729ca9294e92a4a50952729c27184a51
def J143:=0x4a9394a749d27494e54a52b39d25394e749d2739d252a4e749ce5294a929ca3294631
def J144:=0x5273952729ce73a4a939d671a5293956729ce719ce9495292a4a328d2928ca7184a51
def J145:=0x4a54a4a739ca9294e93a5673a4a93a56739d291a4a929ce94a52308d2728c27294a51
def J146:=0x5253a525294a9494e92a56939d294a5252952929d252a4e949ce1284a9294a7294a31
def J147:=0x425294a7294652946739ca5394a539ca529c6529c6139ce739c6739ce718463184611
def J148:=0x46518ce518ca729ca71946739d2529c65194a729ca529c63394a7294671942318c631
def J149:=0x4a109ce319ce319ca528ce72a52119ce9194e3194a3194a518ce318ca7194a318c630
def J150:=0x4a5194a5394e7294e518ce73a525294e939ce729ce52946318ce729463194a308c231
def Q0:=0x40000000000000000000000000000000000000
def K64:W:=kw0 (rawP.getD 5 0&&&mz 0) 0x8421084210800000000000200000000400000200002108021000010000000000 0x42100000000000002108421084000000000000000000000000000000000000000001 0x3
def K65:W:=kw0 cg0 0x0 0x42008421084000002100000000210842108000000000000000020080000002000000 0x0
def K66:W:=kw0 (rawP.getD 4 0&&&mz 0) J30 J0 0x3
def K67:W:=kw0 (rawP.getD 3 0&&&mz 0) J9 0x2000021084000000100000000000002108000000000000000020080000000000000 0x3
def K68:W:=kw0 (rawP.getD 2 0&&&mz 0) J10 0x100000000210000008000000000000000421084000000000000000000000000400 0x3
def K69:W:=kw0 (rawP.getD 1 0&&&mz 0) J31 J11 0x3
def K70:W:=kw0 (rawP.getD 0 0&&&mz 0) 0x42000400004010800000000004000000000000004010000000001000000040000000 J12 0x3
def K71:W:=kw0 cg1 0x42100400084010840000000084000040008000084010040008401000000040000020 0x0 0x0
def K72:W:=kw0 cg2 0x0 0x40108400000210002008000000210840000421084000000000000000000002000400 0x0
def K73:W:=kw0 cg3 0x0 0x100000000210040008000000000000000421084000840000000000200000000400 0x0
def K74:W:=kw0 cg4 0x0 0x840000000000000000000000000210840000000004200000000000 0x0
def K75:W:=kw0 cg5 0x20000200000000420000010002000021000000002000000000000800100000 0x0 0x0
def K76:W:=kw0 cg6 0x8021000200040000401000000802100020000000802100400000000000108000 0x0 0x0
def K77:W:=kw0 cg7 0x0 0x2100021084210000108000000000002108421084000000000020080000000000400 0x0
def K78:W:=kw0 cg8 0x0 0x2000021084000800100000000000002108000000210000000020084000000000000 0x0
def K79:W:=kw0 cg9 0x8001000000040000021000010800100001000000800100400000000800008000 0x0 0x0
def K80:W:=kw0 cg10 J30 0x0 0x2
def K81:W:=kw0 cg11 J9 0x0 0x2
def K82:W:=kw0 cg12 0x20000200000000000000000000000000000000002000000000000000000000 0x42108400000000002108421084210840000000000000000000000000000002000001 0x0
def K83:W:=kw0 cg13 0x0 0x40008400000000042000000000210840000000000000840000000000200002000000 0x0
def K84:W:=kw0 cg14 0x0 0x40008400000000802000000000210840000000000210000000000004000002000000 0x0
def K85:W:=kw0 cg15 0x0 0x2000021084000040100000000000002108000000000840000020080200000000000 0x0
def K86:W:=kw0 cg16 0x8421084210840000001000200800100400000200802108421000010000008000 0x100000000000000008000000000000000000000000000000000000000000000000 0x0
def K87:W:=kw0 cg17 0x40000000000000000000000000000000000400000000000000000 0x100000000210800008000000000000000421084210000000000004000000000400 0x0
def K88:W:=kw0 cg18 0x0 J12 0x2
def K89:W:=kw0 cg19 0x42000420004210800000400004000002000020004010002000001000000040100000 0x0 0x0
def K90:W:=kw0 cg20 0x108001080000040000001080000840108000080000840108400000000000008020 0x0 0x0
def K91:W:=kw0 cg21 0x42000400004010800000020004010000000001004010000000001000000840000000 0x0 0x0
def K92:W:=kw0 cg22 0x100000080000040000020080010040008001080000040008400000000800000020 0x0 0x0
def K93:W:=kw0 cg23 J9 0x0 0x2
def K94:W:=kw0 cg24 J31 0x0 0x2
def K95:W:=kw0 cg25 J10 0x0 0x2
def K96:W:=kw0 cg26 0x0 0x42100021084000002108421084000002108000000000000000020080000000000001 0x0
def K97:W:=kw0 cg27 0x80000000000000000000000000000000000000008000000000000000000 0x42100000000000802108421084000000000000000210000000000004000000000001 0x0
def K98:W:=kw0 cg28 0x0 J0 0x2
def K99:W:=kw0 cg29 0x0 J11 0x2
def K100:W:=kw0 cg30 0x100020080200040000400080000042008020080000042008400000000000100020 0x0 0x0
def K101:W:=kw0 cg31 0x0 J0 0x2
def K102:W:=kw0 cg32 0x0 J12 0x2
def K103:W:=kw0 cg33 0x0 J11 0x2
def K104:W:=kw0 cg34 0x42008401004010840000001004000800100000004010800100401000000040008000 0x0 0x0
def K105:W:=kw0 cg35 0x42008421084210800000000004200000000400004210002108021000010040000000 0x0 0x0
def K106:W:=kw0 cg36 0x42000400004010800000000004000000000000004210000000001004000040000000 0x40000000000000000000000000000040000000000000000000000 0x2
def K107:W:=kw0 cg37 0x42008400004010802000000004210840000000004010000000001000000042000000 0x0 0x2
def K108:W:=kw0 cg38 J32 0x0 0x2
def K109:W:=kw0 cg39 0x0 J32 0x2
def K110:W:=kw0 cg40 0x40008421084210802000000000210840000400000200002108021000010002000000 0x400000000000000000000000000000000000000000000000 0x2
def K111:W:=kw0 cg41 J33 J34 0x2
def K112:W:=kw0 cg42 J34 J33 0x2
def K113:W:=kw0 cg43 J35 J36 0x2
def K114:W:=kw0 cg44 J36 J35 0x2
def K115:W:=kw0 cg45 0x40108400080000042000000080210840008000080000040008400000000002000020 0x0 0x2
def K116:W:=kw0 cg46 0x40008401000000042000001000210840100000000000800100400000000002008000 0x200000000000000000000000020000000000000000000000000000000 0x2
def K117:W:=kw0 cg47 0x2008421084210800100000000200002108400000200002108021080010000000000 0x20000000000000000000000000000000000000000000000 0x2
def K118:W:=kw0 cg48 J37 J38 0x2
def K119:W:=kw0 cg49 J38 J37 0x2
def K120:W:=kw0 cg50 0x8421084210800000000000200000000400000210002108021004010000000000 0x100000000000000000000080000000000000000000000000000000000000000000 0x2
def K121:W:=kw0 cg51 J39 J40 0x2
def K122:W:=kw0 cg52 J40 J39 0x2
def K123:W:=kw0 cg53 0x10000000000000000000000000004000000000000000000000000000 0x8001000000040000001000000800100000000000840100400000200000008000 0x2
def K124:W:=kw0 cg54 0x8000000000000000000000000800000000000000000000000000000000000000 0x100020000210000008400000000002000421084000002000000000000000100400 0x2
def K125:W:=kw0 cg55 Q0 J41 0x2
def K126:W:=kw0 cg56 J41 Q0 0x2
def K127:W:=kw0 cg57 0x2100021084000040100000080000042108000080000040008420080000000000020 0x0 0x2
def K128:W:=kw0 cg58 J42 J43 0x2
def K129:W:=kw0 cg59 J43 J42 0x2
def K130:W:=kw0 cg60 J44 J45 0x2
def K131:W:=kw0 cg61 J45 J44 0x2
def K132:W:=kw0 cg62 0x8001000000840000001000000800100000000210800100400004000000008000 0x100000000000000000000000000000000000080000000000000000000000000000 0x2
def K133:W:=kw0 cg63 0x0 0x100000080210040008000080000040008421084000040008400000000000000420 0x2
def K134:W:=kw0 (rawP.getD 4 0&&&mz 0) 0x20000200000000400000000002000020000000002000000000000000000400 J0 0x3
def K135:W:=kw0 (rawP.getD 2 0&&&mz 0) J10 0x100000000210000008000000000000000421084000000000000000000000100000 0x3
def K136:W:=kw0 cg5 0x20000200000000420000010002000021000000002000000000000800000400 0x0 0x0
def K137:W:=kw0 cg7 0x0 0x2100021084210000108000000000002108421084000000000020080000000100000 0x0
def K138:W:=kw0 cg19 0x42000420004210800000400004000002000020004010002000001000000040000400 0x0 0x0
def K139:W:=kw0 (rawP.getD 5 0&&&mz 0) 0x1084210842100000000000040000000080000040000421000010000108000 0x8420000000000000421084210800000000000000000000000000000002000000 0x3
def K140:W:=kw0 (rawP.getD 4 0&&&mz 0) 0x40000000004000040000000080000000000400004000000000400000000000000000 0x8001080000000000400000000042108000000000000000000000000040000000 0x3
def K141:W:=kw0 (rawP.getD 3 0&&&mz 0) 0x4000002000000000200000000000000000800000000 0x400004210800000020000000000000421000000000000000000000000008020 0x3
def K142:W:=kw0 cg5 0x40000000004000040000000084000002000400004200000000400000000800000000 0x0 0x0
def K143:W:=kw0 (rawP.getD 2 0&&&mz 0) 0x2000001000200000008000000200000100020000000000100020080000000000000 0x20000000042000001000000000000000084210800000000000000000000001 0x3
def K144:W:=kw0 (rawP.getD 1 0&&&mz 0) 0x100020000010000008000000010000008001000010000008001080000000000000 0x100000000000000000000000000042000000004000000000000 0x3
def K145:W:=kw0 (rawP.getD 0 0&&&mz 0) 0x8400080000802100000000000800000000000000802000000000000000100400 0x8000000000000000000000000000108000000200000000000 0x3
def K146:W:=kw0 cg14 0x0 0x8001080000000100400000000042108000000000042000000004000040000000 0x0
def K147:W:=kw0 cg20 0x2100021000210000008000000210000108021000010000108021080000000000000 0x0 0x0
def K148:W:=kw0 cg4 0x0 0x108000000000000000000000000042108000004200000000000 0x0
def V0:=[K64,K66,K67,K68,K74,K71]
def V1:=[K64,K66,K67,K68,K69,K70,K71]
def V2:=[K64,K66,K67,K68,K74,K69,K70]
def V3:=[K64,K66,K67,K68,K69,K70,K90]
def V4:=[K64,K66,K67,K68,K69,K70,K89]
def V5:=[K64,K83,K66,K67,K68,K69,K70]
def V6:=[K64,K66,K67,K68,K69,K70,K91]
def V7:=[K64,K66,K85,K67,K68,K69,K70]
def V8:=[K64,K66,K67,K68,K69,K79,K70]
def V9:=[K64,K66,K78,K67,K68,K69,K70]
def V10:=[K64,K66,K67,K68,K69,K92,K70]
def V11:=[K64,K66,K67,K75,K68,K69,K70]
def V12:=[K64,K66,K67,K68,K69,K70,K104]
def V13:=[K64,K66,K67,K73,K68,K69,K70]
def V14:=[K64,K66,K67,K68,K69,K100,K70]
def V15:=[K64,K66,K67,K68,K69,K70,K105]
def V16:=[K64,K134,K67,K135,K74,K69,K70]
def V17:=[K64,K65,K66,K67,K68,K69,K70,K71]
def V18:=[K64,K72,K66,K67,K68,K69,K70,K71]
def V19:=[K64,K66,K67,K73,K68,K69,K70,K71]
def V20:=[K64,K66,K67,K68,K74,K69,K70,K71]
def V21:=[K64,K66,K67,K75,K68,K69,K70,K71]
def V22:=[K64,K66,K67,K68,K76,K69,K70,K71]
def V23:=[K64,K66,K77,K67,K68,K69,K70,K71]
def V24:=[K64,K66,K78,K67,K68,K69,K70,K71]
def V25:=[K64,K66,K67,K68,K69,K79,K70,K71]
def V26:=[K64,K66,K67,K75,K68,K74,K71]
def V27:=[K64,K66,K67,K68,K74,K69,K80,K70]
def V28:=[K64,K66,K67,K68,K74,K69,K81,K70]
def V29:=[K64,K66,K67,K68,K69,K81,K70]
def V30:=[K82,K64,K66,K67,K68,K74,K69,K70]
def V31:=[K64,K65,K66,K67,K68,K74,K69,K70]
def V32:=[K64,K83,K66,K67,K68,K74,K69,K70]
def V33:=[K64,K72,K66,K67,K68,K74,K69,K70]
def V34:=[K64,K84,K66,K67,K68,K74,K69,K70]
def V35:=[K64,K66,K85,K67,K68,K74,K69,K70]
def V36:=[K64,K66,K67,K68,K86,K74,K69,K70]
def V37:=[K64,K66,K67,K73,K68,K74,K69,K70]
def V38:=[K64,K66,K67,K75,K68,K74,K69,K70]
def V39:=[K64,K66,K67,K68,K76,K74,K69,K70]
def V40:=[K64,K66,K77,K67,K68,K74,K69,K70]
def V41:=[K64,K66,K78,K67,K68,K74,K69,K70]
def V42:=[K64,K66,K67,K87,K68,K74,K69,K70]
def V43:=[K64,K66,K67,K68,K69,K88,K70]
def V44:=[K64,K66,K67,K68,K69,K70,K89,K90]
def V45:=[K64,K66,K67,K68,K69,K70,K91,K90]
def V46:=[K64,K83,K66,K67,K68,K69,K70,K90]
def V47:=[K64,K66,K85,K67,K68,K69,K70,K90]
def V48:=[K64,K66,K67,K75,K68,K69,K70,K90]
def V49:=[K64,K66,K78,K67,K68,K69,K70,K90]
def V50:=[K64,K66,K67,K69,K79,K70,K90]
def V51:=[K64,K66,K67,K87,K69,K70,K90]
def V52:=[K64,K66,K67,K87,K70,K90]
def V53:=[K64,K66,K67,K68,K69,K92,K70,K89]
def V54:=[K64,K66,K67,K68,K69,K79,K70,K89]
def V55:=[K64,K83,K67,K68,K69,K89]
def V56:=[K64,K83,K66,K67,K93,K68,K69,K70]
def V57:=[K64,K83,K66,K67,K68,K69,K94,K70]
def V58:=[K64,K83,K66,K67,K68,K95,K69,K70]
def V59:=[K64,K66,K67,K93,K68,K69,K70]
def V60:=[K64,K66,K67,K68,K69,K94,K70]
def V61:=[K96,K64,K83,K66,K67,K68,K69,K70]
def V62:=[K97,K64,K83,K66,K67,K68,K69,K70]
def V63:=[K64,K72,K83,K66,K67,K68,K69,K70]
def V64:=[K64,K84,K83,K67,K68,K69,K70]
def V65:=[K64,K98,K66,K67,K68,K69,K70]
def V66:=[K64,K66,K67,K68,K99,K69,K70]
def V67:=[K64,K84,K66,K67,K68,K69,K70,K91]
def V68:=[K64,K66,K67,K75,K68,K69,K70,K91]
def V69:=[K64,K66,K67,K68,K69,K100,K70,K91]
def V70:=[K64,K66,K67,K68,K76,K69,K70,K91]
def V71:=[K64,K66,K67,K68,K69,K92,K70,K91]
def V72:=[K64,K84,K66,K85,K67,K68,K69,K70]
def V73:=[K64,K101,K66,K67,K68,K69,K70]
def V74:=[K64,K65,K66,K67,K68,K69,K79,K70]
def V75:=[K64,K83,K66,K67,K68,K69,K79,K70]
def V76:=[K64,K84,K66,K67,K68,K69,K79,K70]
def V77:=[K64,K66,K67,K68,K74,K69,K79,K70]
def V78:=[K64,K66,K67,K73,K69,K79,K70]
def V79:=[K64,K66,K67,K75,K68,K69,K79,K70]
def V80:=[K64,K66,K77,K69,K79,K70]
def V81:=[K64,K83,K66,K78,K67,K68,K69,K70]
def V82:=[K64,K83,K66,K67,K68,K69,K92,K70]
def V83:=[K64,K66,K78,K68,K92,K70]
def V84:=[K64,K66,K67,K102,K75,K68,K69,K70]
def V85:=[K64,K66,K103,K67,K75,K68,K69,K70]
def V86:=[K64,K83,K66,K67,K75,K68,K69,K70]
def V87:=[K64,K65,K75,K68,K69,K70]
def V88:=[K64,K66,K67,K73,K69,K104]
def V89:=[K64,K83,K66,K67,K73,K68,K69,K70]
def V90:=[K64,K84,K67,K68,K100,K70]
def V91:=[K64,K72,K66,K67,K68,K69,K70]
def V92:=[K64,K66,K67,K68,K76,K69,K70]
def V93:=[K64,K72,K66,K67,K68,K69,K70,K105]
def V94:=[K64,K66,K67,K68,K74,K69,K70,K105]
def V95:=[K64,K66,K67,K68,K69,K70,K106]
def V96:=[K64,K66,K67,K68,K69,K70,K107]
def V97:=[K64,K66,K67,K68,K69,K70,K108]
def V98:=[K64,K109,K66,K67,K68,K69,K70]
def V99:=[K64,K66,K67,K68,K69,K110,K70]
def V100:=[K64,K66,K67,K68,K69,K111,K70]
def V101:=[K64,K112,K66,K67,K68,K69,K70]
def V102:=[K64,K66,K67,K68,K69,K113,K70]
def V103:=[K64,K66,K114,K67,K68,K69,K70]
def V104:=[K64,K66,K67,K68,K69,K115,K70]
def V105:=[K64,K66,K67,K68,K69,K116,K70]
def V106:=[K64,K66,K67,K117,K68,K69,K70]
def V107:=[K64,K66,K67,K118,K68,K69,K70]
def V108:=[K64,K66,K67,K119,K68,K69,K70]
def V109:=[K64,K66,K120,K67,K68,K69,K70]
def V110:=[K64,K66,K67,K68,K69,K121,K70]
def V111:=[K64,K66,K122,K67,K68,K69,K70]
def V112:=[K64,K66,K123,K67,K68,K69,K70]
def V113:=[K64,K66,K67,K124,K68,K69,K70]
def V114:=[K64,K66,K67,K68,K125,K69,K70]
def V115:=[K64,K66,K126,K67,K68,K69,K70]
def V116:=[K64,K66,K67,K68,K69,K127,K70]
def V117:=[K64,K66,K67,K128,K68,K69,K70]
def V118:=[K64,K66,K67,K129,K68,K69,K70]
def V119:=[K64,K66,K67,K130,K68,K69,K70]
def V120:=[K64,K66,K67,K131,K68,K69,K70]
def V121:=[K64,K66,K67,K68,K132,K69,K70]
def V122:=[K64,K66,K133,K67,K68,K69,K70]
def V123:=[K64,K65,K134,K67,K135,K74,K69,K70]
def V124:=[K64,K134,K67,K136,K135,K74,K69,K70]
def V125:=[K64,K134,K137,K67,K135,K74,K69,K70]
def V126:=[K64,K134,K67,K135,K69,K70,K138]
def V127:=[K64,K83,K134,K67,K135,K69,K70]
def V128:=[K64,K134,K67,K135,K69,K70,K90]
def V129:=[K64,K134,K67,K135,K69,K70,K104]
def V130:=[K64,K84,K134,K67,K135,K69,K70]
def V131:=[K64,K134,K67,K135,K69,K79,K70]
def V132:=[K64,K134,K67,K135,K69,K70,K91]
def V133:=[K64,K134,K78,K67,K135,K69,K70]
def V134:=[K139,K140,K141,K142,K143,K144,K145]
def V135:=[K139,K146,K140,K141,K143,K144,K145]
def V136:=[K139,K140,K141,K143,K144,K145,K147]
def V137:=[K139,K140,K141,K143,K148,K144,K145]
lemma s1c0:∀e∈cut0,HG 1 (gR 1 e):= by simp [cut0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f1p0Ts:f1p0.all (gTs 1 cut0)=true:= by decide +kernel
lemma s1f1p0:∀e∈f1p0,HG 1 (gR 1 e):=aG f1p0Bd s1c0 s1f1p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f1p1Ts:f1p1.all (gTs 1 cut0)=true:= by decide +kernel
lemma s1f1p1:∀e∈f1p1,HG 1 (gR 1 e):=aG f1p1Bd s1c0 s1f1p1Ts
lemma s1c1:∀e∈cut1,HG 1 (gR 1 e):=jG (jG s1f1p0 (s1f1p1)) s1c0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f2p0Ts:f2p0.all (gTs 1 cut1)=true:= by decide +kernel
lemma s1f2p0:∀e∈f2p0,HG 1 (gR 1 e):=aG f2p0Bd s1c1 s1f2p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f2p1Ts:f2p1.all (gTs 1 cut1)=true:= by decide +kernel
lemma s1f2p1:∀e∈f2p1,HG 1 (gR 1 e):=aG f2p1Bd s1c1 s1f2p1Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f2p2Ts:f2p2.all (gTs 1 cut1)=true:= by decide +kernel
lemma s1f2p2:∀e∈f2p2,HG 1 (gR 1 e):=aG f2p2Bd s1c1 s1f2p2Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f2p3Ts:f2p3.all (gTs 1 cut1)=true:= by decide +kernel
lemma s1f2p3:∀e∈f2p3,HG 1 (gR 1 e):=aG f2p3Bd s1c1 s1f2p3Ts
lemma s1c2:∀e∈cut2,HG 1 (gR 1 e):=jG (jG s1f2p0 (jG s1f2p1 (jG s1f2p2 (s1f2p3)))) s1c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f3p0Ts:f3p0.all (gTs 1 cut2)=true:= by decide +kernel
lemma s1f3p0:∀e∈f3p0,HG 1 (gR 1 e):=aG f3p0Bd s1c2 s1f3p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f3p1Ts:f3p1.all (gTs 1 cut2)=true:= by decide +kernel
lemma s1f3p1:∀e∈f3p1,HG 1 (gR 1 e):=aG f3p1Bd s1c2 s1f3p1Ts
lemma s1c3:∀e∈cut3,HG 1 (gR 1 e):=jG (jG s1f3p0 (s1f3p1)) s1c2
def bT1:=cut3.map (gR 1)
lemma bG1:∀e∈bT1,HG 1 e:= by
 intro e he
 obtain ⟨v,hv,rfl⟩:=List.mem_map.mp he
 exact s1c3 v hv
def tb1:=pr bT1 0
lemma tG1:∀e∈tb1,HG 1 e:= by
 intro e he
 simp only [tb1,pr] at he
 exact bG1 e (List.mem_of_mem_filter he)
lemma s2c0:∀e∈cut0,HG 2 (gR 2 e):= by simp [cut0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f1p0Ts:f1p0.all (gTs 2 cut0)=true:= by decide +kernel
lemma s2f1p0:∀e∈f1p0,HG 2 (gR 2 e):=aG f1p0Bd s2c0 s2f1p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f1p1Ts:f1p1.all (gTs 2 cut0)=true:= by decide +kernel
lemma s2f1p1:∀e∈f1p1,HG 2 (gR 2 e):=aG f1p1Bd s2c0 s2f1p1Ts
lemma s2c1:∀e∈cut1,HG 2 (gR 2 e):=jG (jG s2f1p0 (s2f1p1)) s2c0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f2p0Ts:f2p0.all (gTs 2 cut1)=true:= by decide +kernel
lemma s2f2p0:∀e∈f2p0,HG 2 (gR 2 e):=aG f2p0Bd s2c1 s2f2p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f2p1Ts:f2p1.all (gTs 2 cut1)=true:= by decide +kernel
lemma s2f2p1:∀e∈f2p1,HG 2 (gR 2 e):=aG f2p1Bd s2c1 s2f2p1Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f2p2Ts:f2p2.all (gTs 2 cut1)=true:= by decide +kernel
lemma s2f2p2:∀e∈f2p2,HG 2 (gR 2 e):=aG f2p2Bd s2c1 s2f2p2Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f2p3Ts:f2p3.all (gTs 2 cut1)=true:= by decide +kernel
lemma s2f2p3:∀e∈f2p3,HG 2 (gR 2 e):=aG f2p3Bd s2c1 s2f2p3Ts
lemma s2c2:∀e∈cut2,HG 2 (gR 2 e):=jG (jG s2f2p0 (jG s2f2p1 (jG s2f2p2 (s2f2p3)))) s2c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f3p0Ts:f3p0.all (gTs 2 cut2)=true:= by decide +kernel
lemma s2f3p0:∀e∈f3p0,HG 2 (gR 2 e):=aG f3p0Bd s2c2 s2f3p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f3p1Ts:f3p1.all (gTs 2 cut2)=true:= by decide +kernel
lemma s2f3p1:∀e∈f3p1,HG 2 (gR 2 e):=aG f3p1Bd s2c2 s2f3p1Ts
lemma s2c3:∀e∈cut3,HG 2 (gR 2 e):=jG (jG s2f3p0 (s2f3p1)) s2c2
def bT2:=cut3.map (gR 2)
lemma bG2:∀e∈bT2,HG 2 e:= by
 intro e he
 obtain ⟨v,hv,rfl⟩:=List.mem_map.mp he
 exact s2c3 v hv
def u213p0:List (ℕ×ℕ):=[(70,3),(161,3),(289,3),(304,3),(545,3),(546,3),(548,3),(560,3),(1057,3),(1060,3),(2306,3),(2561,3),(3073,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u213p0IB:u213p0.all (λ e=>bT2.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u213p0IP:u213p0.all (λ e=>bT1.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u213p0Ts:u213p0.all (gUT 2 bT2)=true:= by decide +kernel
lemma u213p0Grade:∀e∈u213p0.map (λ x=>(x.1,x.2+1)),HG 2 e :=
 aGU (by decide) (sG bG2 u213p0IB) (sGU bG1 u213p0IP) bG2 u213p0Ts
def u213All:List (ℕ×ℕ):=(u213p0.map (λ x=>(x.1,x.2+1)))
lemma u213AllGrade:∀e∈u213All,HG 2 e:=u213p0Grade
def t2a:List (ℕ×ℕ):=u213All++bT2.filter (λ x=>!u213All.any (λ y=>Nat.beq x.1 y.1))
lemma g2_1d3:∀e∈t2a,HG 2 e :=
 jGR u213AllGrade (λ e he=>bG2 e (List.mem_of_mem_filter he))
def u212p0:List (ℕ×ℕ):=[(33,6),(544,6),(6,4),(34,4),(36,4),(48,4),(66,4),(68,4),(129,4),(160,4),(257,4),(258,4),(264,5),(272,4),(288,4),(514,4),(516,4),(528,4),(1026,3),(1028,4),(1032,3),(1056,4),(2049,4),(2050,4),(2052,5),(2056,3),(2064,3),(2304,4),(2560,4),(3072,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u212p0IB:u212p0.all (λ e=>t2a.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u212p0IP:u212p0.all (λ e=>bT1.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u212p0Ts:u212p0.all (gUT 2 t2a)=true:= by decide +kernel
lemma u212p0Grade:∀e∈u212p0.map (λ x=>(x.1,x.2+1)),HG 2 e :=
 aGU (by decide) (sG g2_1d3 u212p0IB) (sGU bG1 u212p0IP) g2_1d3 u212p0Ts
def u212All:List (ℕ×ℕ):=(u212p0.map (λ x=>(x.1,x.2+1)))
lemma u212AllGrade:∀e∈u212All,HG 2 e:=u212p0Grade
def t2b:List (ℕ×ℕ):=u212All++t2a.filter (λ x=>!u212All.any (λ y=>Nat.beq x.1 y.1))
lemma g2_1d2:∀e∈t2b,HG 2 e :=
 jGR u212AllGrade (λ e he=>g2_1d3 e (List.mem_of_mem_filter he))
def u211p0:List (ℕ×ℕ):=[(2,7),(16,7),(4,7),(256,7),(1024,6),(1,7),(8,6),(32,7),(64,5),(128,5),(512,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u211p0IB:u211p0.all (λ e=>t2b.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u211p0IP:u211p0.all (λ e=>bT1.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u211p0Ts:u211p0.all (gUT 2 t2b)=true:= by decide +kernel
lemma u211p0Grade:∀e∈u211p0.map (λ x=>(x.1,x.2+1)),HG 2 e :=
 aGU (by decide) (sG g2_1d2 u211p0IB) (sGU bG1 u211p0IP) g2_1d2 u211p0Ts
def u211All:List (ℕ×ℕ):=(u211p0.map (λ x=>(x.1,x.2+1)))
lemma u211AllGrade:∀e∈u211All,HG 2 e:=u211p0Grade
def t2c:List (ℕ×ℕ):=u211All++t2b.filter (λ x=>!u211All.any (λ y=>Nat.beq x.1 y.1))
lemma g2_1d1:∀e∈t2c,HG 2 e :=
 jGR u211AllGrade (λ e he=>g2_1d2 e (List.mem_of_mem_filter he))
def u221p0:List (ℕ×ℕ):=[(2048,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u221p0IB:u221p0.all (λ e=>t2c.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u221p0IP:u221p0.all (λ e=>bT1.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u221p0Ts:u221p0.all (gUT 2 t2c)=true:= by decide +kernel
lemma u221p0Grade:∀e∈u221p0.map (λ x=>(x.1,x.2+1)),HG 2 e :=
 aGU (by decide) (sG g2_1d1 u221p0IB) (sGU bG1 u221p0IP) g2_1d1 u221p0Ts
def u221All:List (ℕ×ℕ):=(u221p0.map (λ x=>(x.1,x.2+1)))
lemma u221AllGrade:∀e∈u221All,HG 2 e:=u221p0Grade
def t2f:List (ℕ×ℕ):=u221All++t2c.filter (λ x=>!u221All.any (λ y=>Nat.beq x.1 y.1))
lemma g2_2d1:∀e∈t2f,HG 2 e :=
 jGR u221AllGrade (λ e he=>g2_1d1 e (List.mem_of_mem_filter he))
def tb2:=pr t2f 0
lemma tG2:∀e∈tb2,HG 2 e:= by
 intro e he
 simp only [tb2,pr] at he
 exact g2_2d1 e (List.mem_of_mem_filter he)
lemma s3c0:∀e∈cut0,HG 3 (gR 3 e):= by simp [cut0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f1p0Ts:f1p0.all (gTs 3 cut0)=true:= by decide +kernel
lemma s3f1p0:∀e∈f1p0,HG 3 (gR 3 e):=aG f1p0Bd s3c0 s3f1p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f1p1Ts:f1p1.all (gTs 3 cut0)=true:= by decide +kernel
lemma s3f1p1:∀e∈f1p1,HG 3 (gR 3 e):=aG f1p1Bd s3c0 s3f1p1Ts
lemma s3c1:∀e∈cut1,HG 3 (gR 3 e):=jG (jG s3f1p0 (s3f1p1)) s3c0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f2p0Ts:f2p0.all (gTs 3 cut1)=true:= by decide +kernel
lemma s3f2p0:∀e∈f2p0,HG 3 (gR 3 e):=aG f2p0Bd s3c1 s3f2p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f2p1Ts:f2p1.all (gTs 3 cut1)=true:= by decide +kernel
lemma s3f2p1:∀e∈f2p1,HG 3 (gR 3 e):=aG f2p1Bd s3c1 s3f2p1Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f2p2Ts:f2p2.all (gTs 3 cut1)=true:= by decide +kernel
lemma s3f2p2:∀e∈f2p2,HG 3 (gR 3 e):=aG f2p2Bd s3c1 s3f2p2Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f2p3Ts:f2p3.all (gTs 3 cut1)=true:= by decide +kernel
lemma s3f2p3:∀e∈f2p3,HG 3 (gR 3 e):=aG f2p3Bd s3c1 s3f2p3Ts
lemma s3c2:∀e∈cut2,HG 3 (gR 3 e):=jG (jG s3f2p0 (jG s3f2p1 (jG s3f2p2 (s3f2p3)))) s3c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f3p0Ts:f3p0.all (gTs 3 cut2)=true:= by decide +kernel
lemma s3f3p0:∀e∈f3p0,HG 3 (gR 3 e):=aG f3p0Bd s3c2 s3f3p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f3p1Ts:f3p1.all (gTs 3 cut2)=true:= by decide +kernel
lemma s3f3p1:∀e∈f3p1,HG 3 (gR 3 e):=aG f3p1Bd s3c2 s3f3p1Ts
lemma s3c3:∀e∈cut3,HG 3 (gR 3 e):=jG (jG s3f3p0 (s3f3p1)) s3c2
def bT3:=cut3.map (gR 3)
lemma bG3:∀e∈bT3,HG 3 e:= by
 intro e he
 obtain ⟨v,hv,rfl⟩:=List.mem_map.mp he
 exact s3c3 v hv
def u313p0:List (ℕ×ℕ):=[(70,2),(161,2),(289,2),(304,2),(545,2),(546,2),(548,2),(560,2),(1057,2),(1060,2),(2306,2),(2561,2),(3073,2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u313p0IB:u313p0.all (λ e=>bT3.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u313p0IP:u313p0.all (λ e=>t2f.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u313p0Ts:u313p0.all (gUT 3 bT3)=true:= by decide +kernel
lemma u313p0Grade:∀e∈u313p0.map (λ x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG bG3 u313p0IB) (sGU g2_2d1 u313p0IP) bG3 u313p0Ts
def u313All:List (ℕ×ℕ):=(u313p0.map (λ x=>(x.1,x.2+1)))
lemma u313AllGrade:∀e∈u313All,HG 3 e:=u313p0Grade
def t3a:List (ℕ×ℕ):=u313All++bT3.filter (λ x=>!u313All.any (λ y=>Nat.beq x.1 y.1))
lemma g3_1d3:∀e∈t3a,HG 3 e :=
 jGR u313AllGrade (λ e he=>bG3 e (List.mem_of_mem_filter he))
def u312p0:List (ℕ×ℕ):=[(6,3),(33,5),(34,3),(36,3),(48,3),(66,3),(68,3),(129,3),(160,3),(257,3),(258,3),(264,4),(272,3),(288,3),(514,3),(516,3),(528,3),(544,5),(1026,2),(1028,3),(1032,2),(1056,3),(2049,3),(2050,3),(2052,4),(2056,2),(2064,2),(2304,3),(2560,3),(3072,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u312p0IB:u312p0.all (λ e=>t3a.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u312p0IP:u312p0.all (λ e=>t2f.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u312p0Ts:u312p0.all (gUT 3 t3a)=true:= by decide +kernel
lemma u312p0Grade:∀e∈u312p0.map (λ x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG g3_1d3 u312p0IB) (sGU g2_2d1 u312p0IP) g3_1d3 u312p0Ts
def u312All:List (ℕ×ℕ):=(u312p0.map (λ x=>(x.1,x.2+1)))
lemma u312AllGrade:∀e∈u312All,HG 3 e:=u312p0Grade
def t3b:List (ℕ×ℕ):=u312All++t3a.filter (λ x=>!u312All.any (λ y=>Nat.beq x.1 y.1))
lemma g3_1d2:∀e∈t3b,HG 3 e :=
 jGR u312AllGrade (λ e he=>g3_1d3 e (List.mem_of_mem_filter he))
def u311p0:List (ℕ×ℕ):=[(2,6),(1,6),(4,6),(8,5),(16,6),(32,6),(64,4),(128,4),(256,6),(512,6),(1024,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u311p0IB:u311p0.all (λ e=>t3b.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u311p0IP:u311p0.all (λ e=>t2f.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u311p0Ts:u311p0.all (gUT 3 t3b)=true:= by decide +kernel
lemma u311p0Grade:∀e∈u311p0.map (λ x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG g3_1d2 u311p0IB) (sGU g2_2d1 u311p0IP) g3_1d2 u311p0Ts
def u311All:List (ℕ×ℕ):=(u311p0.map (λ x=>(x.1,x.2+1)))
lemma u311AllGrade:∀e∈u311All,HG 3 e:=u311p0Grade
def t3c:List (ℕ×ℕ):=u311All++t3b.filter (λ x=>!u311All.any (λ y=>Nat.beq x.1 y.1))
lemma g3_1d1:∀e∈t3c,HG 3 e :=
 jGR u311AllGrade (λ e he=>g3_1d2 e (List.mem_of_mem_filter he))
def u323p0:List (ℕ×ℕ):=[(70,3),(161,3),(289,3),(304,3),(545,3),(546,3),(548,3),(560,3),(1057,3),(1060,3),(2306,3),(2561,3),(3073,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u323p0IB:u323p0.all (λ e=>t3c.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u323p0IP:u323p0.all (λ e=>t2f.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u323p0Ts:u323p0.all (gUT 3 t3c)=true:= by decide +kernel
lemma u323p0Grade:∀e∈u323p0.map (λ x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG g3_1d1 u323p0IB) (sGU g2_2d1 u323p0IP) g3_1d1 u323p0Ts
def u323All:List (ℕ×ℕ):=(u323p0.map (λ x=>(x.1,x.2+1)))
lemma u323AllGrade:∀e∈u323All,HG 3 e:=u323p0Grade
def t3d:List (ℕ×ℕ):=u323All++t3c.filter (λ x=>!u323All.any (λ y=>Nat.beq x.1 y.1))
lemma g3_2d3:∀e∈t3d,HG 3 e :=
 jGR u323AllGrade (λ e he=>g3_1d1 e (List.mem_of_mem_filter he))
def u322p0:List (ℕ×ℕ):=[(6,4),(34,4),(36,4),(48,4),(66,4),(68,4),(129,4),(160,4),(257,4),(258,4),(264,5),(272,4),(288,4),(514,4),(516,4),(528,4),(1026,3),(1028,4),(1032,3),(1056,4),(2049,4),(2050,4),(2052,5),(2056,3),(2064,3),(2304,4),(2560,4),(3072,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u322p0IB:u322p0.all (λ e=>t3d.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u322p0IP:u322p0.all (λ e=>t2f.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u322p0Ts:u322p0.all (gUT 3 t3d)=true:= by decide +kernel
lemma u322p0Grade:∀e∈u322p0.map (λ x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG g3_2d3 u322p0IB) (sGU g2_2d1 u322p0IP) g3_2d3 u322p0Ts
def u322All:List (ℕ×ℕ):=(u322p0.map (λ x=>(x.1,x.2+1)))
lemma u322AllGrade:∀e∈u322All,HG 3 e:=u322p0Grade
def t3e:List (ℕ×ℕ):=u322All++t3d.filter (λ x=>!u322All.any (λ y=>Nat.beq x.1 y.1))
lemma g3_2d2:∀e∈t3e,HG 3 e :=
 jGR u322AllGrade (λ e he=>g3_2d3 e (List.mem_of_mem_filter he))
def u321p0:List (ℕ×ℕ):=[(2048,7),(1024,6),(8,6),(32,7),(64,5),(128,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u321p0IB:u321p0.all (λ e=>t3e.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u321p0IP:u321p0.all (λ e=>t2f.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u321p0Ts:u321p0.all (gUT 3 t3e)=true:= by decide +kernel
lemma u321p0Grade:∀e∈u321p0.map (λ x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG g3_2d2 u321p0IB) (sGU g2_2d1 u321p0IP) g3_2d2 u321p0Ts
def u321All:List (ℕ×ℕ):=(u321p0.map (λ x=>(x.1,x.2+1)))
lemma u321AllGrade:∀e∈u321All,HG 3 e:=u321p0Grade
def t3f:List (ℕ×ℕ):=u321All++t3e.filter (λ x=>!u321All.any (λ y=>Nat.beq x.1 y.1))
lemma g3_2d1:∀e∈t3f,HG 3 e :=
 jGR u321AllGrade (λ e he=>g3_2d2 e (List.mem_of_mem_filter he))
def u332p0:List (ℕ×ℕ):=[(544,6),(33,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u332p0IB:u332p0.all (λ e=>t3f.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u332p0IP:u332p0.all (λ e=>t2f.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u332p0Ts:u332p0.all (gUT 3 t3f)=true:= by decide +kernel
lemma u332p0Grade:∀e∈u332p0.map (λ x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG g3_2d1 u332p0IB) (sGU g2_2d1 u332p0IP) g3_2d1 u332p0Ts
def u332All:List (ℕ×ℕ):=(u332p0.map (λ x=>(x.1,x.2+1)))
lemma u332AllGrade:∀e∈u332All,HG 3 e:=u332p0Grade
def t3h:List (ℕ×ℕ):=u332All++t3f.filter (λ x=>!u332All.any (λ y=>Nat.beq x.1 y.1))
lemma g3_3d2:∀e∈t3h,HG 3 e :=
 jGR u332AllGrade (λ e he=>g3_2d1 e (List.mem_of_mem_filter he))
def u331p0:List (ℕ×ℕ):=[(256,7),(512,7),(1,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u331p0IB:u331p0.all (λ e=>t3h.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u331p0IP:u331p0.all (λ e=>t2f.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u331p0Ts:u331p0.all (gUT 3 t3h)=true:= by decide +kernel
lemma u331p0Grade:∀e∈u331p0.map (λ x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG g3_3d2 u331p0IB) (sGU g2_2d1 u331p0IP) g3_3d2 u331p0Ts
def u331All:List (ℕ×ℕ):=(u331p0.map (λ x=>(x.1,x.2+1)))
lemma u331AllGrade:∀e∈u331All,HG 3 e:=u331p0Grade
def t3i:List (ℕ×ℕ):=u331All++t3h.filter (λ x=>!u331All.any (λ y=>Nat.beq x.1 y.1))
lemma g3_3d1:∀e∈t3i,HG 3 e :=
 jGR u331AllGrade (λ e he=>g3_3d2 e (List.mem_of_mem_filter he))
def tb3:=pr t3i 0
lemma tG3:∀e∈tb3,HG 3 e:= by
 intro e he
 simp only [tb3,pr] at he
 exact g3_3d1 e (List.mem_of_mem_filter he)
def f0P0:List (ℕ×ℕ×ℕ):=[(0,0x7fffffff,1),(1,0x7fffffff,1),(2,0x7fffffff,1),(3,0x7fffffff,1),(4,0x7fffffff,1),(5,0x7fffffff,1),(6,0x7fffffff,1),(7,0x7fffffff,1),(8,0x7fffffff,1),(9,0x7fffffff,1),(10,0x7fffffff,1),(11,0x7fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f0P0Ok:f0P0.all (okS cut3 0 11)=true:= by decide +kernel
def fl12All:=f0P0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ir12:Imp [] 0 12:=imp_run fl12All bn3 (by decide +kernel) (f0P0Ok)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0p0:chk [] (pr cut3 0) 0 12 0 0x7b578a85 0=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0p1:chk [] (pr cut3 0) 0 12 0 0x800000 0=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0p2:chk [] (pr cut3 0) 0 12 0 0x1400 0=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0p3:chk [] (pr cut3 0) 0 12 0 0x2020 0=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0p4:chk [] (pr cut3 0) 0 12 0 0x4000042 0=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0p5:chk [] (pr cut3 0) 0 12 0 0x100 0=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0p6:chk [] (pr cut3 0) 0 12 0 0x84000 0=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0p7:chk [] (pr cut3 0) 0 12 0 0x200000 0=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0p8:chk [] (pr cut3 0) 0 12 0 0x18 1=false:= by decide +kernel
def fl0M:List (ℕ×ℕ):=[(0x7b578a85,0),(0x800000,0),(0x1400,0),(0x2020,0),(0x4000042,0),(0x100,0),(0x84000,0),(0x200000,0),(0x18,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0cov:mFl fl0M=true:= by decide +kernel
lemma fl0chk:∀p∈fl0M,chk [] (pr cut3 0) 0 12 0 p.1 p.2=false:= by
 intro p hp
 simp only [fl0M,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with h|h|h|h|h|h|h|h|h
 . subst h;exact fl0p0
 . subst h;exact fl0p1
 . subst h;exact fl0p2
 . subst h;exact fl0p3
 . subst h;exact fl0p4
 . subst h;exact fl0p5
 . subst h;exact fl0p6
 . subst h;exact fl0p7
 . subst h;exact fl0p8
lemma fl0Inv {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 12 0 S):False :=
 iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=13) (Or.inl rfl) (by decide +kernel) (by decide)
  (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl ir12
  (Or.inr ⟨fl0M,fl0cov,fl0chk⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl1p0:BS.chk [] tb1 0 12 1 0x7fffffff 1=false:= by decide +kernel
def fl1M:List (ℕ×ℕ):=[(0x7fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl1cov:mFl fl1M=true:= by decide +kernel
lemma fl1chk:∀p∈fl1M,BS.chk [] tb1 0 12 1 p.1 p.2=false:= by
 intro p hp
 simp only [fl1M,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst hp;exact fl1p0
lemma fl1Inv {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 12 1 S):False :=
 BS.rMin (Q:=tb1) (Z:=0) (L:=13) (by decide +kernel) (by decide) (by decide)
  tG1 sw hl ir12 fl1M fl1cov fl1chk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl2p0:BS.chk [] tb2 0 12 2 0x7fffffff 1=false:= by decide +kernel
def fl2M:List (ℕ×ℕ):=[(0x7fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl2cov:mFl fl2M=true:= by decide +kernel
lemma fl2chk:∀p∈fl2M,BS.chk [] tb2 0 12 2 p.1 p.2=false:= by
 intro p hp
 simp only [fl2M,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst hp;exact fl2p0
lemma fl2Inv {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 12 2 S):False :=
 BS.rMin (Q:=tb2) (Z:=0) (L:=13) (by decide +kernel) (by decide) (by decide)
  tG2 sw hl ir12 fl2M fl2cov fl2chk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl3p0:BS.chk [] tb3 0 12 3 0x7fffffff 1=false:= by decide +kernel
def fl3M:List (ℕ×ℕ):=[(0x7fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl3cov:mFl fl3M=true:= by decide +kernel
lemma fl3chk:∀p∈fl3M,BS.chk [] tb3 0 12 3 p.1 p.2=false:= by
 intro p hp
 simp only [fl3M,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst hp;exact fl3p0
lemma fl3Inv {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 12 3 S):False :=
 BS.rMin (Q:=tb3) (Z:=0) (L:=13) (by decide +kernel) (by decide) (by decide)
  tG3 sw hl ir12 fl3M fl3cov fl3chk
def fHP0:List (ℕ×ℕ×ℕ):=[(4,0x7fffffff,1),(5,0x7fffffff,1),(6,0x7fffffff,1),(7,0x7fffffff,1),(8,0x7fffffff,1),(9,0x7fffffff,1),(10,0x7fffffff,1),(11,0x7fffffff,1),(12,0x7fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fHP0Ok:fHP0.all (okS cut3 0 12)=true:= by decide +kernel
def flHiAll:=fHP0
lemma flHiOk:flHiAll.all (okS cut3 0 12)=true:=fHP0Ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flHiCov:(List.range 9).all (λ d=>mFl (selT flHiAll (d+4)))=true:= by decide +kernel
lemma flHiInv {t:ℕ} (ht4:4≤t) (ht13:t < 13) {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 12 t S):False:= by
 have hcov:mFl (selT flHiAll t)=true:= by
  have:=List.all_eq_true.1 flHiCov (t-4) (List.mem_range.2 (by omega))
  rwa [Nat.sub_add_cancel ht4] at this
 refine iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=13) (Or.inl rfl) (by decide +kernel) (by decide)
  (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl ir12
  (Or.inr ⟨selT flHiAll t,hcov,λ p hq=>?_⟩)
 simp only [selT,List.mem_map,List.mem_filter] at hq
 obtain ⟨q,⟨hq1,hq2⟩,rfl⟩:=hq
 have h1:=List.all_eq_true.1 flHiOk q hq1
 have h2:q.1=t:=Nat.eq_of_beq_eq_true hq2
 simp only [okS,Bool.not_eq_true'] at h1
 rw [← h2];exact h1
lemma iroot:Imp [] 0 13:=imp13_bs ir12 fl0Inv fl1Inv fl2Inv fl3Inv flHiInv
namespace BS
def rG1:ℕ:=pL (tb1.map λ _=>16)
noncomputable def nP1 (p:Rn) (k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool)
  (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (λ y=>mv p (lz 0) (mz 0) rG1 k t z v y))
  true (Nat.ble v.length 1)
noncomputable def nF1 (p q:Rn) (k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool)
  (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (λ y =>
   Bool.rec (motive:=λ _=>Bool) (mv p (lz 0) (mz 0) rG1 k t z v y) true
    (nodeO (max0 v) (q (Nat.sub k 1) t) (pos t) (lz 0) (mz 0) rG1 (Nat.sub (Nat.sub k t) y) v.length z v pairsS)))
  true (Nat.ble v.length 1)
noncomputable def B1fa:Rn:=lk1 (lz 0) (mz 0) rG1 13 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M0:B1fa 11 1 J46 V17=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M1:B1fa 11 1 J47 V18=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M2:B1fa 11 1 J48 V19=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M3:B1fa 11 1 J49 V20=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M4:B1fa 11 1 J50 V21=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M5:B1fa 11 1 J51 V22=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M6:B1fa 11 1 J52 V23=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M7:B1fa 11 1 J53 V24=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M8:B1fa 11 1 J54 V25=false:= by decide +kernel
noncomputable def B1f13f11:Rn:=lk1 (lz 0) (mz 0) rG1 13 11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M9:B1f13f11 10 1 J55 V26=false:= by decide +kernel
noncomputable def B1pb:Rn:=look (lz 0) (mz 0) rG1 13
noncomputable def u1_0:Rn:=(cA B1f13f11 10 1 J55 V26)
lemma u1_0_eq:u1_0=B1f13f11:= by
 simp only [u1_0,cAe M9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M10:B1fa 11 1 J13 V0=false:= by
 change nF1 B1pb B1f13f11 11 1 J13 V0=false
 rewrite [← u1_0_eq]
 decide +kernel
noncomputable def B1fb:Rn:=lk1 (lz 0) (mz 0) rG1 13 13
noncomputable def u1_1:Rn:=(cA (cA (cA (cA (cA (cA (cA (cA (cA (cA B1fa 11 1 J46 V17) 11 1 J47 V18) 11 1 J13 V0) 11 1 J48 V19) 11 1 J49 V20) 11 1 J50 V21) 11 1 J51 V22) 11 1 J52 V23) 11 1 J53 V24) 11 1 J54 V25)
lemma u1_1_eq:u1_1=B1fa:= by
 simp only [u1_1,cAe M0,cAe M1,cAe M10,cAe M2,cAe M3,cAe M4,cAe M5,cAe M6,cAe M7,cAe M8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M11:B1fb 12 1 J14 V1=false:= by
 change nF1 B1pb B1fa 12 1 J14 V1=false
 rewrite [← u1_1_eq]
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M12:B1pb 11 1 J56 V27=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M13:B1pb 11 1 J57 V28=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M14:B1pb 11 1 J58 V29=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M15:B1fa 11 1 J59 V30=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M16:B1fa 11 1 J60 V31=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M17:B1fa 11 1 J61 V32=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M18:B1fa 11 1 J62 V33=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M19:B1fa 11 1 J63 V34=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M20:B1fa 11 1 J64 V35=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M21:B1fa 11 1 J65 V36=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M22:B1fa 11 1 J66 V37=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M23:B1fa 11 1 J67 V38=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M24:B1fa 11 1 J68 V39=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M25:B1fa 11 1 J69 V40=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M26:B1fa 11 1 J70 V41=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M27:B1fa 11 1 J71 V42=false:= by decide +kernel
noncomputable def u1_2:Rn:=(cA (cA (cA B1pb 11 1 J56 V27) 11 1 J57 V28) 11 1 J58 V29)
lemma u1_2_eq:u1_2=B1pb:= by
 simp only [u1_2,cAe M12,cAe M13,cAe M14]
noncomputable def u1_3:Rn:=(cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA B1fa 11 1 J59 V30) 11 1 J60 V31) 11 1 J61 V32) 11 1 J62 V33) 11 1 J63 V34) 11 1 J64 V35) 11 1 J65 V36) 11 1 J66 V37) 11 1 J67 V38) 11 1 J68 V39) 11 1 J69 V40) 11 1 J70 V41) 11 1 J71 V42)
lemma u1_3_eq:u1_3=B1fa:= by
 simp only [u1_3,cAe M15,cAe M16,cAe M17,cAe M18,cAe M19,cAe M20,cAe M21,cAe M22,cAe M23,cAe M24,cAe M25,cAe M26,cAe M27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M28:B1fb 12 1 J15 V2=false:= by
 change nF1 B1pb B1fa 12 1 J15 V2=false
 rewrite [← u1_2_eq,← u1_3_eq]
 decide +kernel
noncomputable def u1_4:Rn:=(cA (cA B1fb 12 1 J14 V1) 12 1 J15 V2)
lemma u1_4_eq:u1_4=B1fb:= by
 simp only [u1_4,cAe M11,cAe M28]
noncomputable def b1c0run (H ph:ℕ):Bool:=rC0 B1pb u1_4 [] tb1 0 13 1 H ph
lemma b1c0rq (H ph:ℕ):b1c0run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c0run
 rewrite [u1_4_eq]
 exact rCs [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M29:B1pb 11 1 J72 V43=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M30:B1fa 11 1 J73 V44=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M31:B1fa 11 1 J74 V45=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M32:B1fa 11 1 J75 V46=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M33:B1fa 11 1 J76 V47=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M34:B1fa 11 1 J77 V48=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M35:B1fa 11 1 J78 V49=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M36:B1fa 11 1 J79 V50=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M37:B1fa 11 1 J80 V51=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M38:B1fa 11 1 J81 V52=false:= by decide +kernel
noncomputable def u1_5:Rn:=(cA B1pb 11 1 J72 V43)
lemma u1_5_eq:u1_5=B1pb:= by
 simp only [u1_5,cAe M29]
noncomputable def u1_6:Rn:=(cA (cA (cA (cA (cA (cA (cA (cA (cA B1fa 11 1 J73 V44) 11 1 J74 V45) 11 1 J75 V46) 11 1 J76 V47) 11 1 J77 V48) 11 1 J78 V49) 11 1 J79 V50) 11 1 J80 V51) 11 1 J81 V52)
lemma u1_6_eq:u1_6=B1fa:= by
 simp only [u1_6,cAe M30,cAe M31,cAe M32,cAe M33,cAe M34,cAe M35,cAe M36,cAe M37,cAe M38]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M39:B1fb 12 1 J16 V3=false:= by
 change nF1 B1pb B1fa 12 1 J16 V3=false
 rewrite [← u1_5_eq,← u1_6_eq]
 decide +kernel
noncomputable def u1_7:Rn:=(cA B1fb 12 1 J16 V3)
lemma u1_7_eq:u1_7=B1fb:= by
 simp only [u1_7,cAe M39]
noncomputable def b1c1run (H ph:ℕ):Bool:=rC0 B1pb u1_7 [] tb1 0 13 1 H ph
lemma b1c1rq (H ph:ℕ):b1c1run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c1run
 rewrite [u1_7_eq]
 exact rCs [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M40:B1fa 11 1 J82 V53=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M41:B1fa 11 1 J83 V54=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M42:B1fa 11 1 J84 V55=false:= by decide +kernel
noncomputable def u1_8:Rn:=(cA (cA (cA B1fa 11 1 J82 V53) 11 1 J83 V54) 11 1 J84 V55)
lemma u1_8_eq:u1_8=B1fa:= by
 simp only [u1_8,cAe M40,cAe M41,cAe M42]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M43:B1fb 12 1 J17 V4=false:= by
 change nF1 B1pb B1fa 12 1 J17 V4=false
 rewrite [← u1_8_eq]
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M44:B1pb 11 1 J85 V56=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M45:B1pb 11 1 J86 V57=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M46:B1pb 11 1 J87 V58=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M47:B1pb 11 1 J88 V59=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M48:B1pb 11 1 J89 V60=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M49:B1fa 11 1 J90 V61=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M50:B1fa 11 1 J91 V62=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M51:B1fa 11 1 J92 V63=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M52:B1fa 11 1 J93 V64=false:= by decide +kernel
noncomputable def u1_9:Rn:=(cA (cA (cA (cA (cA B1pb 11 1 J85 V56) 11 1 J86 V57) 11 1 J87 V58) 11 1 J88 V59) 11 1 J89 V60)
lemma u1_9_eq:u1_9=B1pb:= by
 simp only [u1_9,cAe M44,cAe M45,cAe M46,cAe M47,cAe M48]
noncomputable def u1_10:Rn:=(cA (cA (cA (cA B1fa 11 1 J90 V61) 11 1 J91 V62) 11 1 J92 V63) 11 1 J93 V64)
lemma u1_10_eq:u1_10=B1fa:= by
 simp only [u1_10,cAe M49,cAe M50,cAe M51,cAe M52]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M53:B1fb 12 1 J18 V5=false:= by
 change nF1 B1pb B1fa 12 1 J18 V5=false
 rewrite [← u1_9_eq,← u1_10_eq]
 decide +kernel
noncomputable def u1_11:Rn:=(cA (cA B1fb 12 1 J17 V4) 12 1 J18 V5)
lemma u1_11_eq:u1_11=B1fb:= by
 simp only [u1_11,cAe M43,cAe M53]
noncomputable def b1c2run (H ph:ℕ):Bool:=rC0 B1pb u1_11 [] tb1 0 13 1 H ph
lemma b1c2rq (H ph:ℕ):b1c2run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c2run
 rewrite [u1_11_eq]
 exact rCs [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M54:B1pb 11 1 J94 V65=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M55:B1pb 11 1 J95 V66=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M56:B1fa 11 1 J96 V67=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M57:B1fa 11 1 J97 V68=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M58:B1fa 11 1 J98 V69=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M59:B1fa 11 1 J99 V70=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M60:B1fa 11 1 J100 V71=false:= by decide +kernel
noncomputable def u1_12:Rn:=(cA (cA B1pb 11 1 J94 V65) 11 1 J95 V66)
lemma u1_12_eq:u1_12=B1pb:= by
 simp only [u1_12,cAe M54,cAe M55]
noncomputable def u1_13:Rn:=(cA (cA (cA (cA (cA B1fa 11 1 J96 V67) 11 1 J97 V68) 11 1 J98 V69) 11 1 J99 V70) 11 1 J100 V71)
lemma u1_13_eq:u1_13=B1fa:= by
 simp only [u1_13,cAe M56,cAe M57,cAe M58,cAe M59,cAe M60]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M61:B1fb 12 1 J19 V6=false:= by
 change nF1 B1pb B1fa 12 1 J19 V6=false
 rewrite [← u1_12_eq,← u1_13_eq]
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M62:B1fa 11 1 J101 V72=false:= by decide +kernel
noncomputable def u1_14:Rn:=(cA B1fa 11 1 J101 V72)
lemma u1_14_eq:u1_14=B1fa:= by
 simp only [u1_14,cAe M62]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M63:B1fb 12 1 J20 V7=false:= by
 change nF1 B1pb B1fa 12 1 J20 V7=false
 rewrite [← u1_14_eq]
 decide +kernel
noncomputable def u1_15:Rn:=(cA (cA B1fb 12 1 J19 V6) 12 1 J20 V7)
lemma u1_15_eq:u1_15=B1fb:= by
 simp only [u1_15,cAe M61,cAe M63]
noncomputable def b1c3run (H ph:ℕ):Bool:=rC0 B1pb u1_15 [] tb1 0 13 1 H ph
lemma b1c3rq (H ph:ℕ):b1c3run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c3run
 rewrite [u1_15_eq]
 exact rCs [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M64:B1pb 11 1 J102 V73=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M65:B1fa 11 1 J103 V74=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M66:B1fa 11 1 J104 V75=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M67:B1fa 11 1 J105 V76=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M68:B1fa 11 1 J106 V77=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M69:B1fa 11 1 J107 V78=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M70:B1fa 11 1 J108 V79=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M71:B1fa 11 1 J109 V80=false:= by decide +kernel
noncomputable def u1_16:Rn:=(cA B1pb 11 1 J102 V73)
lemma u1_16_eq:u1_16=B1pb:= by
 simp only [u1_16,cAe M64]
noncomputable def u1_17:Rn:=(cA (cA (cA (cA (cA (cA (cA B1fa 11 1 J103 V74) 11 1 J104 V75) 11 1 J105 V76) 11 1 J106 V77) 11 1 J107 V78) 11 1 J108 V79) 11 1 J109 V80)
lemma u1_17_eq:u1_17=B1fa:= by
 simp only [u1_17,cAe M65,cAe M66,cAe M67,cAe M68,cAe M69,cAe M70,cAe M71]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M72:B1fb 12 1 J21 V8=false:= by
 change nF1 B1pb B1fa 12 1 J21 V8=false
 rewrite [← u1_16_eq,← u1_17_eq]
 decide +kernel
noncomputable def u1_18:Rn:=(cA B1fb 12 1 J21 V8)
lemma u1_18_eq:u1_18=B1fb:= by
 simp only [u1_18,cAe M72]
noncomputable def b1c4run (H ph:ℕ):Bool:=rC0 B1pb u1_18 [] tb1 0 13 1 H ph
lemma b1c4rq (H ph:ℕ):b1c4run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c4run
 rewrite [u1_18_eq]
 exact rCs [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M73:B1fa 11 1 J110 V81=false:= by decide +kernel
noncomputable def u1_19:Rn:=(cA B1fa 11 1 J110 V81)
lemma u1_19_eq:u1_19=B1fa:= by
 simp only [u1_19,cAe M73]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M74:B1fb 12 1 J22 V9=false:= by
 change nF1 B1pb B1fa 12 1 J22 V9=false
 rewrite [← u1_19_eq]
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M75:B1fa 11 1 J111 V82=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M76:B1fa 11 1 J112 V83=false:= by decide +kernel
noncomputable def u1_20:Rn:=(cA (cA B1fa 11 1 J111 V82) 11 1 J112 V83)
lemma u1_20_eq:u1_20=B1fa:= by
 simp only [u1_20,cAe M75,cAe M76]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M77:B1fb 12 1 J23 V10=false:= by
 change nF1 B1pb B1fa 12 1 J23 V10=false
 rewrite [← u1_20_eq]
 decide +kernel
noncomputable def u1_21:Rn:=(cA (cA B1fb 12 1 J22 V9) 12 1 J23 V10)
lemma u1_21_eq:u1_21=B1fb:= by
 simp only [u1_21,cAe M74,cAe M77]
noncomputable def b1c5run (H ph:ℕ):Bool:=rC0 B1pb u1_21 [] tb1 0 13 1 H ph
lemma b1c5rq (H ph:ℕ):b1c5run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c5run
 rewrite [u1_21_eq]
 exact rCs [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M78:B1pb 11 1 J113 V84=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M79:B1pb 11 1 J114 V85=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M80:B1fa 11 1 J115 V86=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M81:B1fa 11 1 J116 V87=false:= by decide +kernel
noncomputable def u1_22:Rn:=(cA (cA B1pb 11 1 J113 V84) 11 1 J114 V85)
lemma u1_22_eq:u1_22=B1pb:= by
 simp only [u1_22,cAe M78,cAe M79]
noncomputable def u1_23:Rn:=(cA (cA B1fa 11 1 J115 V86) 11 1 J116 V87)
lemma u1_23_eq:u1_23=B1fa:= by
 simp only [u1_23,cAe M80,cAe M81]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M82:B1fb 12 1 J24 V11=false:= by
 change nF1 B1pb B1fa 12 1 J24 V11=false
 rewrite [← u1_22_eq,← u1_23_eq]
 decide +kernel
noncomputable def u1_24:Rn:=(cA B1fb 12 1 J24 V11)
lemma u1_24_eq:u1_24=B1fb:= by
 simp only [u1_24,cAe M82]
noncomputable def b1c6run (H ph:ℕ):Bool:=rC0 B1pb u1_24 [] tb1 0 13 1 H ph
lemma b1c6rq (H ph:ℕ):b1c6run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c6run
 rewrite [u1_24_eq]
 exact rCs [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M83:B1fa 11 1 J117 V88=false:= by decide +kernel
noncomputable def u1_25:Rn:=(cA B1fa 11 1 J117 V88)
lemma u1_25_eq:u1_25=B1fa:= by
 simp only [u1_25,cAe M83]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M84:B1fb 12 1 J25 V12=false:= by
 change nF1 B1pb B1fa 12 1 J25 V12=false
 rewrite [← u1_25_eq]
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M85:B1fa 11 1 J118 V89=false:= by decide +kernel
noncomputable def u1_26:Rn:=(cA B1fa 11 1 J118 V89)
lemma u1_26_eq:u1_26=B1fa:= by
 simp only [u1_26,cAe M85]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M86:B1fb 12 1 J26 V13=false:= by
 change nF1 B1pb B1fa 12 1 J26 V13=false
 rewrite [← u1_26_eq]
 decide +kernel
noncomputable def u1_27:Rn:=(cA (cA B1fb 12 1 J25 V12) 12 1 J26 V13)
lemma u1_27_eq:u1_27=B1fb:= by
 simp only [u1_27,cAe M84,cAe M86]
noncomputable def b1c7run (H ph:ℕ):Bool:=rC0 B1pb u1_27 [] tb1 0 13 1 H ph
lemma b1c7rq (H ph:ℕ):b1c7run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c7run
 rewrite [u1_27_eq]
 exact rCs [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M87:B1fa 11 1 J119 V90=false:= by decide +kernel
noncomputable def u1_28:Rn:=(cA B1fa 11 1 J119 V90)
lemma u1_28_eq:u1_28=B1fa:= by
 simp only [u1_28,cAe M87]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M88:B1fb 12 1 J27 V14=false:= by
 change nF1 B1pb B1fa 12 1 J27 V14=false
 rewrite [← u1_28_eq]
 decide +kernel
noncomputable def u1_29:Rn:=(cA B1fb 12 1 J27 V14)
lemma u1_29_eq:u1_29=B1fb:= by
 simp only [u1_29,cAe M88]
noncomputable def b1c8run (H ph:ℕ):Bool:=rC0 B1pb u1_29 [] tb1 0 13 1 H ph
lemma b1c8rq (H ph:ℕ):b1c8run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c8run
 rewrite [u1_29_eq]
 exact rCs [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M89:B1fb 12 1 J120 V91=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M90:B1fb 12 1 J121 V92=false:= by decide +kernel
noncomputable def u1_30:Rn:=(cA (cA B1fb 12 1 J120 V91) 12 1 J121 V92)
lemma u1_30_eq:u1_30=B1fb:= by
 simp only [u1_30,cAe M89,cAe M90]
noncomputable def b1c9run (H ph:ℕ):Bool:=rC0 B1pb u1_30 [] tb1 0 13 1 H ph
lemma b1c9rq (H ph:ℕ):b1c9run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c9run
 rewrite [u1_30_eq]
 exact rCs [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M91:B1fa 11 1 J122 V93=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M92:B1fa 11 1 J123 V94=false:= by decide +kernel
noncomputable def u1_31:Rn:=(cA (cA B1fa 11 1 J122 V93) 11 1 J123 V94)
lemma u1_31_eq:u1_31=B1fa:= by
 simp only [u1_31,cAe M91,cAe M92]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M93:B1fb 12 1 J28 V15=false:= by
 change nF1 B1pb B1fa 12 1 J28 V15=false
 rewrite [← u1_31_eq]
 decide +kernel
noncomputable def u1_32:Rn:=(cA B1fb 12 1 J28 V15)
lemma u1_32_eq:u1_32=B1fb:= by
 simp only [u1_32,cAe M93]
noncomputable def b1c10run (H ph:ℕ):Bool:=rC0 B1pb u1_32 [] tb1 0 13 1 H ph
lemma b1c10rq (H ph:ℕ):b1c10run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c10run
 rewrite [u1_32_eq]
 exact rCs [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M94:B1pb 11 0 J124 V95=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M95:B1pb 11 0 J125 V96=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M96:B1pb 11 0 J1 V97=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M97:B1pb 11 0 J1 V98=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M98:B1pb 11 0 J126 V99=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M99:B1pb 11 0 J2 V100=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M100:B1pb 11 0 J2 V101=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M101:B1pb 11 0 J3 V102=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M102:B1pb 11 0 J3 V103=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M103:B1pb 11 0 J127 V104=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M104:B1pb 11 0 J128 V105=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M105:B1pb 11 0 J129 V106=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M106:B1pb 11 0 J4 V107=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M107:B1pb 11 0 J4 V108=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M108:B1pb 11 0 J130 V109=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M109:B1pb 11 0 J5 V110=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M110:B1pb 11 0 J5 V111=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M111:B1pb 11 0 J131 V112=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M112:B1pb 11 0 J132 V113=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M113:B1pb 11 0 J6 V114=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M114:B1pb 11 0 J6 V115=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M115:B1pb 11 0 J133 V116=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M116:B1pb 11 0 J7 V117=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M117:B1pb 11 0 J7 V118=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M118:B1pb 11 0 J8 V119=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M119:B1pb 11 0 J8 V120=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M120:B1pb 11 0 J134 V121=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma M121:B1pb 11 0 J135 V122=false:= by decide +kernel
noncomputable def u1_33:Rn:=(cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA B1pb 11 0 J2 V101) 11 0 J3 V102) 11 0 J3 V103) 11 0 J127 V104) 11 0 J128 V105) 11 0 J129 V106) 11 0 J4 V107) 11 0 J4 V108) 11 0 J130 V109) 11 0 J5 V110) 11 0 J5 V111) 11 0 J131 V112) 11 0 J132 V113) 11 0 J6 V114) 11 0 J6 V115) 11 0 J133 V116) 11 0 J7 V117) 11 0 J7 V118) 11 0 J8 V119) 11 0 J8 V120) 11 0 J134 V121) 11 0 J135 V122) 11 0 J124 V95) 11 0 J125 V96) 11 0 J1 V97) 11 0 J1 V98) 11 0 J126 V99) 11 0 J2 V100)
lemma u1_33_eq:u1_33=B1pb:= by
 simp only [u1_33,cAe M100,cAe M101,cAe M102,cAe M103,cAe M104,cAe M105,cAe M106,cAe M107,cAe M108,cAe M109,cAe M110,cAe M111,cAe M112,cAe M113,cAe M114,cAe M115,cAe M116,cAe M117,cAe M118,cAe M119,cAe M120,cAe M121,cAe M94,cAe M95,cAe M96,cAe M97,cAe M98,cAe M99]
noncomputable def b1c12run (H ph:ℕ):Bool:=rC0 u1_33 B1fb [] tb1 0 13 1 H ph
lemma b1c12rq (H ph:ℕ):b1c12run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c12run
 rewrite [u1_33_eq]
 exact rCs [] tb1 0 13 1 H ph
end BS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p0:BS.chk [] tb1 0 13 1 0x7b578a85 0=false:=(BS.b1c0rq 0x7b578a85 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p1:BS.chk [] tb1 0 13 1 0x800000 0=false:=(BS.b1c1rq 0x800000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p2:BS.chk [] tb1 0 13 1 0x1000 0=false:=(BS.b1c2rq 0x1000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p3:BS.chk [] tb1 0 13 1 0x40 0=false:=(BS.b1c3rq 0x40 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p4:BS.chk [] tb1 0 13 1 0x2000 0=false:=(BS.b1c4rq 0x2000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p5:BS.chk [] tb1 0 13 1 0x100 0=false:=(BS.b1c5rq 0x100 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p6:BS.chk [] tb1 0 13 1 0x10 0=false:=(BS.b1c6rq 0x10 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p7:BS.chk [] tb1 0 13 1 0x200000 0=false:=(BS.b1c7rq 0x200000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p8:BS.chk [] tb1 0 13 1 0x4000 0=false:=(BS.b1c8rq 0x4000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p9:BS.chk [] tb1 0 13 1 0x80020 0=false:=(BS.b1c9rq 0x80020 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p10:BS.chk [] tb1 0 13 1 0x408 0=false:=(BS.b1c10rq 0x408 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p11:BS.chk [] tb1 0 13 1 0x4000002 0=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p12:BS.chk [] tb1 0 13 1 0x0 1=false:=(BS.b1c12rq 0x0 1).symm.trans (by decide +kernel)
def gm1:List (ℕ×ℕ):=[(0x7b578a85,0),(0x800000,0),(0x1000,0),(0x40,0),(0x2000,0),(0x100,0),(0x10,0),(0x200000,0),(0x4000,0),(0x80020,0),(0x408,0),(0x4000002,0),(0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm1covers:mFl gm1=true:= by decide +kernel
lemma ck1:∀p∈gm1,BS.chk [] tb1 0 13 1 p.1 p.2=false:= by
 intro p hp
 simp only [gm1,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h
 . subst h;exact gc1p0
 . subst h;exact gc1p1
 . subst h;exact gc1p2
 . subst h;exact gc1p3
 . subst h;exact gc1p4
 . subst h;exact gc1p5
 . subst h;exact gc1p6
 . subst h;exact gc1p7
 . subst h;exact gc1p8
 . subst h;exact gc1p9
 . subst h;exact gc1p10
 . subst h;exact gc1p11
 . subst h;exact gc1p12
lemma iv1 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 1 S):False:= by
 exact BS.rMin (Q:=tb1) (Z:=0) (L:=14) (by decide +kernel) (by decide) (by decide) tG1 sw hl iroot gm1 gm1covers ck1
namespace BS
def rG2:ℕ:=pL (tb2.map λ _=>16)
noncomputable def nP2 (p:Rn) (k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool)
  (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (λ y=>mv p (lz 0) (mz 0) rG2 k t z v y))
  true (Nat.ble v.length 1)
noncomputable def nF2 (p q:Rn) (k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool)
  (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (λ y =>
   Bool.rec (motive:=λ _=>Bool) (mv p (lz 0) (mz 0) rG2 k t z v y) true
    (nodeO (max0 v) (q (Nat.sub k 1) t) (pos t) (lz 0) (mz 0) rG2 (Nat.sub (Nat.sub k t) y) v.length z v pairsS)))
  true (Nat.ble v.length 1)
noncomputable def B2fa:Rn:=lk1 (lz 0) (mz 0) rG2 13 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O0:B2fa 11 2 J136 V123=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O1:B2fa 11 2 J137 V124=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O2:B2fa 11 2 J138 V125=false:= by decide +kernel
noncomputable def B2fb:Rn:=lk1 (lz 0) (mz 0) rG2 13 13
noncomputable def B2pb:Rn:=look (lz 0) (mz 0) rG2 13
noncomputable def Y0:Rn:=(cA (cA (cA B2fa 11 2 J136 V123) 11 2 J137 V124) 11 2 J138 V125)
lemma Y0_eq:Y0=B2fa:= by
 simp only [Y0,cAe O0,cAe O1,cAe O2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O3:B2fb 12 2 J29 V16=false:= by
 change nF2 B2pb B2fa 12 2 J29 V16=false
 rewrite [← Y0_eq]
 decide +kernel
noncomputable def Y1:Rn:=(cA B2fb 12 2 J29 V16)
lemma Y1_eq:Y1=B2fb:= by
 simp only [Y1,cAe O3]
noncomputable def b2c0run (H ph:ℕ):Bool:=rC0 B2pb Y1 [] tb2 0 13 2 H ph
lemma b2c0rq (H ph:ℕ):b2c0run H ph=chk [] tb2 0 13 2 H ph:= by
 unfold b2c0run
 rewrite [Y1_eq]
 exact rCs [] tb2 0 13 2 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O4:B2fb 12 2 J139 V126=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O5:B2fb 12 2 J140 V127=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O6:B2fb 12 2 J141 V128=false:= by decide +kernel
noncomputable def Y2:Rn:=(cA (cA (cA B2fb 12 2 J139 V126) 12 2 J140 V127) 12 2 J141 V128)
lemma Y2_eq:Y2=B2fb:= by
 simp only [Y2,cAe O4,cAe O5,cAe O6]
noncomputable def b2c1run (H ph:ℕ):Bool:=rC0 B2pb Y2 [] tb2 0 13 2 H ph
lemma b2c1rq (H ph:ℕ):b2c1run H ph=chk [] tb2 0 13 2 H ph:= by
 unfold b2c1run
 rewrite [Y2_eq]
 exact rCs [] tb2 0 13 2 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O7:B2fb 12 2 J142 V129=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O8:B2fb 12 2 J143 V130=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O9:B2fb 12 2 J144 V131=false:= by decide +kernel
noncomputable def Y3:Rn:=(cA (cA (cA B2fb 12 2 J142 V129) 12 2 J143 V130) 12 2 J144 V131)
lemma Y3_eq:Y3=B2fb:= by
 simp only [Y3,cAe O7,cAe O8,cAe O9]
noncomputable def b2c2run (H ph:ℕ):Bool:=rC0 B2pb Y3 [] tb2 0 13 2 H ph
lemma b2c2rq (H ph:ℕ):b2c2run H ph=chk [] tb2 0 13 2 H ph:= by
 unfold b2c2run
 rewrite [Y3_eq]
 exact rCs [] tb2 0 13 2 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O10:B2fb 12 2 J145 V132=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O11:B2fb 12 2 J146 V133=false:= by decide +kernel
noncomputable def Y4:Rn:=(cA (cA B2fb 12 2 J145 V132) 12 2 J146 V133)
lemma Y4_eq:Y4=B2fb:= by
 simp only [Y4,cAe O10,cAe O11]
noncomputable def b2c3run (H ph:ℕ):Bool:=rC0 B2pb Y4 [] tb2 0 13 2 H ph
lemma b2c3rq (H ph:ℕ):b2c3run H ph=chk [] tb2 0 13 2 H ph:= by
 unfold b2c3run
 rewrite [Y4_eq]
 exact rCs [] tb2 0 13 2 H ph
end BS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc2p0:BS.chk [] tb2 0 13 2 0x7b578a85 0=false:=(BS.b2c0rq 0x7b578a85 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc2p1:BS.chk [] tb2 0 13 2 0x881028 0=false:=(BS.b2c1rq 0x881028 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc2p2:BS.chk [] tb2 0 13 2 0x206400 0=false:=(BS.b2c2rq 0x206400 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc2p3:BS.chk [] tb2 0 13 2 0x4000152 0=false:=(BS.b2c3rq 0x4000152 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc2p4:BS.chk [] tb2 0 13 2 0x0 1=false:= by decide +kernel
def gm2:List (ℕ×ℕ):=[(0x7b578a85,0),(0x881028,0),(0x206400,0),(0x4000152,0),(0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm2covers:mFl gm2=true:= by decide +kernel
lemma ck2:∀p∈gm2,BS.chk [] tb2 0 13 2 p.1 p.2=false:= by
 intro p hp
 simp only [gm2,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with h|h|h|h|h
 . subst h;exact gc2p0
 . subst h;exact gc2p1
 . subst h;exact gc2p2
 . subst h;exact gc2p3
 . subst h;exact gc2p4
lemma iv2 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 2 S):False:= by
 exact BS.rMin (Q:=tb2) (Z:=0) (L:=14) (by decide +kernel) (by decide) (by decide) tG2 sw hl iroot gm2 gm2covers ck2
namespace BS
def rG3:ℕ:=pL (tb3.map λ _=>16)
noncomputable def nP3 (p:Rn) (k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool)
  (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (λ y=>mv p (lz 0) (mz 0) rG3 k t z v y))
  true (Nat.ble v.length 1)
noncomputable def nF3 (p q:Rn) (k t z:ℕ) (v:List W):Bool :=
 Bool.rec (motive:=λ _=>Bool)
  (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (λ y =>
   Bool.rec (motive:=λ _=>Bool) (mv p (lz 0) (mz 0) rG3 k t z v y) true
    (nodeO (max0 v) (q (Nat.sub k 1) t) (pos t) (lz 0) (mz 0) rG3 (Nat.sub (Nat.sub k t) y) v.length z v pairsS)))
  true (Nat.ble v.length 1)
noncomputable def B3fb:Rn:=lk1 (lz 0) (mz 0) rG3 13 13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma I0:B3fb 12 3 J147 V134=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma I1:B3fb 12 3 J148 V135=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma I2:B3fb 12 3 J149 V136=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma I3:B3fb 12 3 J150 V137=false:= by decide +kernel
noncomputable def B3pb:Rn:=look (lz 0) (mz 0) rG3 13
noncomputable def D0:Rn:=(cA (cA (cA (cA B3fb 12 3 J147 V134) 12 3 J148 V135) 12 3 J149 V136) 12 3 J150 V137)
lemma D0_eq:D0=B3fb:= by
 simp only [D0,cAe I0,cAe I1,cAe I2,cAe I3]
noncomputable def b3c0run (H ph:ℕ):Bool:=rC0 B3pb D0 [] tb3 0 13 3 H ph
lemma b3c0rq (H ph:ℕ):b3c0run H ph=chk [] tb3 0 13 3 H ph:= by
 unfold b3c0run
 rewrite [D0_eq]
 exact rCs [] tb3 0 13 3 H ph
end BS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc3p0:BS.chk [] tb3 0 13 3 0x7fffffff 1=false:=(BS.b3c0rq 0x7fffffff 1).symm.trans (by decide +kernel)
def gm3:List (ℕ×ℕ):=[(0x7fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm3covers:mFl gm3=true:= by decide +kernel
lemma ck3:∀p∈gm3,BS.chk [] tb3 0 13 3 p.1 p.2=false:= by
 intro p hp
 simp only [gm3,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst hp;exact gc3p0
lemma iv3 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 3 S):False:= by
 exact BS.rMin (Q:=tb3) (Z:=0) (L:=14) (by decide +kernel) (by decide) (by decide) tG3 sw hl iroot gm3 gm3covers ck3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc4p0:chk [] (pr cut3 0) 0 13 4 0x7fffffff 1=false:= by decide +kernel
def gm4:List (ℕ×ℕ):=[(0x7fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm4covers:mFl gm4=true:= by decide +kernel
lemma ck4:∀p∈gm4,chk [] (pr cut3 0) 0 13 4 p.1 p.2=false:= by
 intro p hp
 simp only [gm4,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst hp;exact gc4p0
lemma iv4 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 4 S):False:= by
 exact iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm4,gm4covers,ck4⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc5p0:chk [] (pr cut3 0) 0 13 5 0x7fffffff 1=false:= by decide +kernel
def gm5:List (ℕ×ℕ):=[(0x7fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm5covers:mFl gm5=true:= by decide +kernel
lemma ck5:∀p∈gm5,chk [] (pr cut3 0) 0 13 5 p.1 p.2=false:= by
 intro p hp
 simp only [gm5,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst hp;exact gc5p0
lemma iv5 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 5 S):False:= by
 exact iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm5,gm5covers,ck5⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc6p0:chk [] (pr cut3 0) 0 13 6 0x7fffffff 1=false:= by decide +kernel
def gm6:List (ℕ×ℕ):=[(0x7fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm6covers:mFl gm6=true:= by decide +kernel
lemma ck6:∀p∈gm6,chk [] (pr cut3 0) 0 13 6 p.1 p.2=false:= by
 intro p hp
 simp only [gm6,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst hp;exact gc6p0
lemma iv6 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 6 S):False:= by
 exact iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm6,gm6covers,ck6⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc7p0:chk [] (pr cut3 0) 0 13 7 0x7fffffff 1=false:= by decide +kernel
def gm7:List (ℕ×ℕ):=[(0x7fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm7covers:mFl gm7=true:= by decide +kernel
lemma ck7:∀p∈gm7,chk [] (pr cut3 0) 0 13 7 p.1 p.2=false:= by
 intro p hp
 simp only [gm7,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst hp;exact gc7p0
lemma iv7 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 7 S):False:= by
 exact iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm7,gm7covers,ck7⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc8p0:chk [] (pr cut3 0) 0 13 8 0x7fffffff 1=false:= by decide +kernel
def gm8:List (ℕ×ℕ):=[(0x7fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm8covers:mFl gm8=true:= by decide +kernel
lemma ck8:∀p∈gm8,chk [] (pr cut3 0) 0 13 8 p.1 p.2=false:= by
 intro p hp
 simp only [gm8,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst hp;exact gc8p0
lemma iv8 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 8 S):False:= by
 exact iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm8,gm8covers,ck8⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc9p0:chk [] (pr cut3 0) 0 13 9 0x7fffffff 1=false:= by decide +kernel
def gm9:List (ℕ×ℕ):=[(0x7fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm9covers:mFl gm9=true:= by decide +kernel
lemma ck9:∀p∈gm9,chk [] (pr cut3 0) 0 13 9 p.1 p.2=false:= by
 intro p hp
 simp only [gm9,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst hp;exact gc9p0
lemma iv9 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 9 S):False:= by
 exact iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm9,gm9covers,ck9⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc10p0:chk [] (pr cut3 0) 0 13 10 0x7fffffff 1=false:= by decide +kernel
def gm10:List (ℕ×ℕ):=[(0x7fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm10covers:mFl gm10=true:= by decide +kernel
lemma ck10:∀p∈gm10,chk [] (pr cut3 0) 0 13 10 p.1 p.2=false:= by
 intro p hp
 simp only [gm10,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst hp;exact gc10p0
lemma iv10 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 10 S):False:= by
 exact iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm10,gm10covers,ck10⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc11p0:chk [] (pr cut3 0) 0 13 11 0x7fffffff 1=false:= by decide +kernel
def gm11:List (ℕ×ℕ):=[(0x7fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm11covers:mFl gm11=true:= by decide +kernel
lemma ck11:∀p∈gm11,chk [] (pr cut3 0) 0 13 11 p.1 p.2=false:= by
 intro p hp
 simp only [gm11,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst hp;exact gc11p0
lemma iv11 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 11 S):False:= by
 exact iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm11,gm11covers,ck11⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc12p0:chk [] (pr cut3 0) 0 13 12 0x7fffffff 1=false:= by decide +kernel
def gm12:List (ℕ×ℕ):=[(0x7fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm12covers:mFl gm12=true:= by decide +kernel
lemma ck12:∀p∈gm12,chk [] (pr cut3 0) 0 13 12 p.1 p.2=false:= by
 intro p hp
 simp only [gm12,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst hp;exact gc12p0
lemma iv12 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 12 S):False:= by
 exact iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm12,gm12covers,ck12⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc13p0:chk [] (pr cut3 0) 0 13 13 0x7fffffff 1=false:= by decide +kernel
def gm13:List (ℕ×ℕ):=[(0x7fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm13covers:mFl gm13=true:= by decide +kernel
lemma ck13:∀p∈gm13,chk [] (pr cut3 0) 0 13 13 p.1 p.2=false:= by
 intro p hp
 simp only [gm13,List.mem_cons,List.not_mem_nil,or_false] at hp
 subst hp;exact gc13p0
lemma iv13 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 13 S):False:= by
 exact iOL (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (λ e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm13,gm13covers,ck13⟩)
lemma iroot_pos {t:ℕ} {S:Finset ℕ} (ht1:1≤t) (hS:(S:Set ℕ)⊆C (mz 0) (WZ [] 0))
 (hl:Live Z0 (mz 0) (tz 0) 13 t S):False:= by
 have hm:Min Z0 (mz 0) (tz 0) 13 t S:=⟨hl,(NSh.of_sol λ q hq=>iroot q hq).mono (by rintro x (hx|hx);exact hS hx;exact Or.inr hx)⟩
 have top:t≤13:=hm.size.2
 have hbd:∀x∈S,x&&&mz 0=x:= by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩|hc
  . rw [Nat.and_assoc,Nat.and_self]
  . rcases hc with eq|eq
    . change x=0 at eq
      rw [eq,Nat.zero_and]
    . change x=mz 0 at eq
      rw [eq,Nat.and_self]
 have hT:tz 0&&&mz 0=tz 0:= by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 obtain ⟨ha,hb⟩:=hm.proper hT (by decide +kernel) (by decide +kernel) hbd
 have sw:(S:Set ℕ)⊆WZ [] 0:= by
  intro x hx
  rcases hS hx with h|hc
  . exact h
  . rcases hc with eq|eq
    . change x=0 at eq
      exact (ha (eq▸hx)).elim
    . change x=mz 0 at eq
      exact (hb (eq▸hx)).elim
 interval_cases t
 . exact iv1 sw hl
 . exact iv2 sw hl
 . exact iv3 sw hl
 . exact iv4 sw hl
 . exact iv5 sw hl
 . exact iv6 sw hl
 . exact iv7 sw hl
 . exact iv8 sw hl
 . exact iv9 sw hl
 . exact iv10 sw hl
 . exact iv11 sw hl
 . exact iv12 sw hl
 . exact iv13 sw hl
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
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
def ex (gs:List Gate) (w:List ℕ):List ℕ:=gs.foldl (λ w g=>w++[gv m w g]) w
lemma gDm {S:Set ℕ} {w:List ℕ} (hw:∀x∈w,x∈S) (h0:0∈S) (i:ℕ):w.getD i 0∈S:= by
 rw [List.getD_eq_getElem?_getD]
 by_cases h:i < w.length
 . rw [List.getElem?_eq_getElem h];exact hw _ (List.getElem_mem h)
 . rw [List.getElem?_eq_none (by omega)];exact h0
lemma ex_sol {T:ℕ} (gs:List Gate):∀(w:List ℕ) (S:Set ℕ),(∀x∈w,x∈S)->0∈S->m∈S →
 (∀g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤2) →
 (∃i,(ex m gs w).getD i 0=T)->Sol Z0 m T gs.length S:= by
 induction gs with
 | nil =>
  rintro w S hw h0 _ _ ⟨i,rfl⟩
  exact .done (gDm hw h0 i)
 | cons g gs ih =>
  intro w S hw h0 hm hg hT
  have hgs:=λ x hx=>hg x (List.mem_cons_of_mem _ hx)
  have rd:=λ i=>gDm hw h0 i
  have stay:gv m w g∈S->Sol Z0 m T (g :: gs).length S:=λ h =>
   (ih (w++[gv m w g]) S (λ x hx=>by
    simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with hx|rfl
    . exact hw x hx
    . exact h) h0 hm hgs hT).mono (by simp) subset_rfl
  have go:Sol Z0 m T gs.length (insert (gv m w g) S):=ih (w++[gv m w g]) _ (λ x hx=>by
   simp only [List.mem_append,List.mem_singleton] at hx
   rcases hx with hx|rfl
   . exact Or.inr (hw x hx)
   . exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
  obtain ⟨hop,hlen⟩:=hg g List.mem_cons_self
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  rcases hop with rfl|rfl|rfl
  . match l with
    | []=>exact stay hm
    | [i]=>exact stay (rd i)
    | i :: j :: _=>exact .bi (d:=false) (rd i) (rd j) (al0 _ _ _) go
  . match l with
    | []=>exact stay h0
    | [i]=>exact stay (rd i)
    | i :: j :: _=>exact .bi (d:=true) (rd i) (rd j) (al0 _ _ _) go
  . match l with
    | []=>exact stay hm
    | i :: _=>exact .un (rd i) go
lemma gv_sub {w:List ℕ} (hw:∀x∈w,x&&&m=x) (g:Gate):gv m w g&&&m=gv m w g:= by
 have rd:∀i,w.getD i 0&&&m=w.getD i 0:=λ i=>gDm (S:={x|x&&&m=x}) hw (by simp) i
 unfold gv
 split
 . simp
 . exact rd _
 . rw [Nat.and_assoc,rd]
 . simp
 . exact rd _
 . rw [Nat.and_or_distrib_right,rd,rd]
 . simp
 . rw [aNg (Nat.and_self m),rd]
 . simp
lemma ex_sub {gs:List Gate}:∀{w:List ℕ},(∀x∈w,x&&&m=x)->∀x∈ex m gs w,x&&&m=x:= by
 induction gs with
 | nil=>intro w hw;exact hw
 | cons g gs ih =>
  intro w hw
  refine ih (w:=w++[gv m w g]) λ x hx=>?_
  simp only [List.mem_append,List.mem_singleton] at hx
  rcases hx with hx|rfl
  . exact hw x hx
  . exact gv_sub m hw g
lemma getD_map (w:List ℕ) (b i:ℕ):(w.map (λ x=>x.testBit b)).getD i false=(w.getD i 0).testBit b:= by
 rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
 cases w[i]?<;>simp
lemma gv_bit {b:ℕ} (hb:m.testBit b=true) (w:List ℕ) (g:Gate)
 (hg:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤2) :
 (gv m w g).testBit b=g.op.eval (g.inputs.map λ i=>(w.map (λ x=>x.testBit b)).getD i false):= by
 have e1:∀l,GateOp.and.eval l=l.all id:=λ _=>rfl
 have e2:∀l,GateOp.or.eval l=l.any id:=λ _=>rfl
 have e3:∀l,GateOp.not.eval l=!(l.headD false):=λ _=>rfl
 obtain ⟨o,l⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [getD_map]
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 rcases hop with rfl|rfl|rfl
 . match l,hlen with
   | [],_=>simp [gv,e1,hb]
   | [i],_=>simp [gv,e1]
   | [i,j],_=>simp [gv,e1]
 . match l,hlen with
   | [],_=>simp [gv,e2]
   | [i],_=>simp [gv,e2]
   | [i,j],_=>simp [gv,e2]
 . match l,hlen with
   | [],_=>simp [gv,e3,hb]
   | [i],_=>simp [gv,e3,hb]
   | [i,j],_=>simp [gv,e3,hb]
lemma ex_bit {b:ℕ} (hb:m.testBit b=true) (gs:List Gate):∀(w:List ℕ),
 (∀g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤2) →
 (ex m gs w).map (λ x=>x.testBit b) =
  gs.foldl (λ w g=>w++[g.op.eval (g.inputs.map λ i=>w.getD i false)]) (w.map (λ x=>x.testBit b)):= by
 induction gs with
 | nil=>intro w _;rfl
 | cons g gs ih =>
  intro w hg
  rw [List.foldl_cons,← gv_bit m hb w g (hg g List.mem_cons_self)]
  have:=ih (w++[gv m w g]) (λ x hx=>hg x (List.mem_cons_of_mem _ hx))
  rw [List.map_append] at this
  exact this
end circuit
def f (x:Fin 6->Bool):Bool:=((((((((((x 0&&x 1)||((x 0&&x 2)&&x 3))||((x 1&&x 2)&&x 3))||((x 1&&x 2)&&x 4))||((x 0&&x 3)&&x 4))||((x 1&&x 3)&&x 4))||((x 2&&x 3)&&x 4))||((x 1&&x 2)&&x 5))||((x 0&&x 3)&&x 5))||((x 0&&x 4)&&x 5))
def EF:ℕ:=((((((((((rawP.getD 0 0&&&rawP.getD 1 0)|||((rawP.getD 0 0&&&rawP.getD 2 0)&&&rawP.getD 3 0))|||((rawP.getD 1 0&&&rawP.getD 2 0)&&&rawP.getD 3 0))|||((rawP.getD 1 0&&&rawP.getD 2 0)&&&rawP.getD 4 0))|||((rawP.getD 0 0&&&rawP.getD 3 0)&&&rawP.getD 4 0))|||((rawP.getD 1 0&&&rawP.getD 3 0)&&&rawP.getD 4 0))|||((rawP.getD 2 0&&&rawP.getD 3 0)&&&rawP.getD 4 0))|||((rawP.getD 1 0&&&rawP.getD 2 0)&&&rawP.getD 5 0))|||((rawP.getD 0 0&&&rawP.getD 3 0)&&&rawP.getD 5 0))|||((rawP.getD 0 0&&&rawP.getD 4 0)&&&rawP.getD 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok:EF&&&mz 0=tz 0:= by decide +kernel
lemma rawP_len:rawP.length=6:=rfl
lemma row_list (b:ℕ):List.ofFn (λ v:Fin 6=>(rawP.getD v.val 0).testBit b)=rawP.map (λ x=>x.testBit b):= by
 apply List.ext_getElem
 . simp [rawP_len]
 . intro i h1 h2
   have:i < rawP.length:= by simpa using h2
   rw [List.getElem_ofFn,List.getElem_map,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem this];rfl
lemma f_bit (k:ℕ):EF.testBit k=f (λ v:Fin 6=>(rawP.getD v.val 0).testBit k):= by
 simp only [f,EF,Nat.testBit_or,Nat.testBit_and]
 rfl
theorem bridge (D:PEqualNP.CircuitLowerBounds.Circuit) (hD:PEqualNP.MetaComplexity.FanInTwo D)
 (hf:∀y:Fin 6->Bool,D.eval (List.ofFn y)=f y) :
 Sol Z0 (mz 0) (tz 0) D.size (C (mz 0) (WZ [] 0)):= by
 obtain ⟨gates,out⟩:=D
 let row:ℕ->Fin 6->Bool:=λ k v=>(rawP.getD v.val 0).testBit k
 let init:List ℕ:=rawP.map (·&&&mz 0)
 have hinit_sub:∀x∈init,x&&&mz 0=x:= by
  intro x hx
  simp only [init,List.mem_map] at hx
  obtain ⟨w,_,rfl⟩:=hx
  rw [Nat.and_assoc,Nat.and_self]
 have hinit_mem:∀x∈init,x∈C (mz 0) (WZ [] 0):= by
  intro x hx
  simp only [init,List.mem_map] at hx
  obtain ⟨w,hw,rfl⟩:=hx
  exact Or.inl ⟨w,by simp [rawL,hw],rfl⟩
 have hinit_bits:∀k,(mz 0).testBit k=true->init.map (λ x=>x.testBit k)=List.ofFn (row k):= by
  intro k hk
  simp only [init,List.map_map,Function.comp_def,Nat.testBit_and,hk,Bool.and_true]
  rw [row_list]
 have hout:(ex (mz 0) gates init).getD out 0=tz 0:= by
  rw [← EF_ok]
  have hsub:∀x∈ex (mz 0) gates init,x&&&mz 0=x:=ex_sub (mz 0) hinit_sub
  have hsub':=gDm (S:={x|x&&&mz 0=x}) hsub (by simp) out
  apply Nat.eq_of_testBit_eq;intro k
  have e1:=congrArg (λ x=>x.testBit k) hsub'
  simp only [Nat.testBit_and] at e1
  rw [← e1,Nat.testBit_and]
  cases hk:(mz 0).testBit k with
  | false=>simp
  | true =>
   simp only [Bool.and_true]
   rw [← getD_map,ex_bit (mz 0) hk gates init hD,hinit_bits k hk]
   have h:=hf (row k)
   change (gates.foldl (λ w g=>w++[g.op.eval (g.inputs.map λ i=>w.getD i false)])
    (List.ofFn (row k))).getD out false=f (row k) at h
   rw [h]
   exact (f_bit k).symm
 exact ex_sol (mz 0) gates init (C (mz 0) (WZ [] 0))
  hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
  hD ⟨out,hout⟩
theorem fanInTwo_of {gates:List Gate} {o:ℕ}
 (h:∀g∈gates,(g.op=GateOp.and∨g.op=GateOp.or∨g.op=GateOp.not)∧g.inputs.length≤2) :
 FanInTwo ⟨gates,o⟩:= by
 intro g hg;obtain ⟨ho,hl⟩:=h g hg
 exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ho,hl⟩
lemma ex_sol_not {T:ℕ} (m:ℕ) (gs:List Gate):∀(w:List ℕ) (S:Set ℕ),
 (∀x∈w,x∈S)->0∈S->m∈S →
 (∀g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤2) →
 (∃g∈gs,g.op=GateOp.not) →
 (∃i,(ex m gs w).getD i 0=T) →
 Sol Z0 m T (gs.length-1) S∨∃t,1≤t∧∃S0:Finset ℕ,(S0:Set ℕ)⊆S∧Live Z0 m T gs.length t S0:= by
 induction gs with
 | nil=>intro _ _ _ _ _ _ hnot;simp at hnot
 | cons g gs ih =>
  intro w S hw h0 hm hg hnot hT
  have hgs:=λ x hx=>hg x (List.mem_cons_of_mem _ hx)
  have rd:=λ i=>gDm hw h0 i
  have hwm_stay:gv m w g∈S->∀x∈w++[gv m w g],x∈S:=λ h x hx=>by
   simp only [List.mem_append,List.mem_singleton] at hx;rcases hx with hx|rfl;exact hw x hx;exact h
  have hwm_ins:∀x∈w++[gv m w g],x∈insert (gv m w g) S:=λ x hx=>by
   simp only [List.mem_append,List.mem_singleton] at hx;rcases hx with hx|rfl;exact Or.inr (hw x hx);exact Or.inl rfl
  obtain ⟨hop,hlen⟩:=hg g List.mem_cons_self
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  rcases hop with rfl|rfl|rfl
  . have hnot':∃g'∈gs,g'.op=GateOp.not:= by
     rcases hnot with ⟨g',hg',ho⟩;simp only [List.mem_cons] at hg';rcases hg' with rfl|hg';simp at ho;exact ⟨g',hg',ho⟩
    match l with
    | []=>exact Or.inl (ex_sol m gs (w++[gv m w ⟨.and,[]⟩]) S (hwm_stay hm) h0 hm hgs hT)
    | [i]=>exact Or.inl (ex_sol m gs (w++[gv m w ⟨.and,[i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
    | i :: j :: _ =>
     rcases ih (w++[gv m w ⟨.and,i :: j :: _⟩]) (insert (op false (w.getD i 0) (w.getD j 0)) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hnot' hT with hs|⟨t,ht,S1,hS1,hl1⟩
     . exact Or.inl ((Sol.bi (d:=false) (rd i) (rd j) (al0 _ _ _) hs).mono (by cases gs<;>simp at hnot' ⊢) subset_rfl)
     . by_cases hz:op false (w.getD i 0) (w.getD j 0)∈S1
       . by_cases hab:w.getD i 0=w.getD j 0
         . have hsub:(S1:Set ℕ)⊆S:=λ x hx=>(hS1 hx).elim (λ e=>by subst e;rw [hab,oSf];exact rd j) id
           exact Or.inl (hl1.sol.mono le_rfl hsub)
         . refine Or.inr ⟨t,ht,insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op false (w.getD i 0) (w.getD j 0)))),?_,Live.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hz])⟩
           intro x hx;simp at hx;rcases hx with rfl|rfl|⟨h1,h2⟩;exact rd i;exact rd j;exact (hS1 h1).resolve_left h2
       . exact Or.inl (hl1.sol.mono le_rfl (λ x hx=>(hS1 hx).resolve_left (λ e=>hz (e▸hx))))
  . have hnot':∃g'∈gs,g'.op=GateOp.not:= by
     rcases hnot with ⟨g',hg',ho⟩;simp only [List.mem_cons] at hg';rcases hg' with rfl|hg';simp at ho;exact ⟨g',hg',ho⟩
    match l with
    | []=>exact Or.inl (ex_sol m gs (w++[gv m w ⟨.or,[]⟩]) S (hwm_stay h0) h0 hm hgs hT)
    | [i]=>exact Or.inl (ex_sol m gs (w++[gv m w ⟨.or,[i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
    | i :: j :: _ =>
     rcases ih (w++[gv m w ⟨.or,i :: j :: _⟩]) (insert (op true (w.getD i 0) (w.getD j 0)) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hnot' hT with hs|⟨t,ht,S1,hS1,hl1⟩
     . exact Or.inl ((Sol.bi (d:=true) (rd i) (rd j) (al0 _ _ _) hs).mono (by cases gs<;>simp at hnot' ⊢) subset_rfl)
     . by_cases hz:op true (w.getD i 0) (w.getD j 0)∈S1
       . by_cases hab:w.getD i 0=w.getD j 0
         . have hsub:(S1:Set ℕ)⊆S:=λ x hx=>(hS1 hx).elim (λ e=>by subst e;rw [hab,oSf];exact rd j) id
           exact Or.inl (hl1.sol.mono le_rfl hsub)
         . refine Or.inr ⟨t,ht,insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op true (w.getD i 0) (w.getD j 0)))),?_,Live.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hz])⟩
           intro x hx;simp at hx;rcases hx with rfl|rfl|⟨h1,h2⟩;exact rd i;exact rd j;exact (hS1 h1).resolve_left h2
       . exact Or.inl (hl1.sol.mono le_rfl (λ x hx=>(hS1 hx).resolve_left (λ e=>hz (e▸hx))))
  . match l with
    | []=>exact Or.inl (ex_sol m gs (w++[gv m w ⟨.not,[]⟩]) S (hwm_stay hm) h0 hm hgs hT)
    | i :: _ =>
     have go:=ex_sol m gs (w++[gv m w ⟨.not,i :: _⟩]) (insert (w.getD i 0^^^m) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hT
     obtain ⟨k,hk,t,S1,hS1,hl1⟩:=go.live
     by_cases hz:w.getD i 0^^^m∈S1
     . have hsub:((insert (w.getD i 0) (S1.erase (w.getD i 0^^^m)):Finset ℕ):Set ℕ)⊆S:= by
        intro x hx;simp at hx;rcases hx with rfl|⟨h1,h2⟩;exact rd i;exact (hS1 h1).resolve_left h2
       have hlu:Live Z0 m T (k+1) (t+1) (insert (w.getD i 0) (S1.erase (w.getD i 0^^^m))):=Live.un (by rwa [Finset.insert_erase hz])
       by_cases hkeq:k=gs.length
       . subst hkeq;exact Or.inr ⟨t+1,by omega,_,hsub,hlu⟩
       . exact Or.inl (hlu.sol.mono (by simp;omega) hsub)
     . exact Or.inl (hl1.sol.mono (by simp;omega) (λ x hx=>(hS1 hx).resolve_left (λ e=>hz (e▸hx))))
theorem bridge_not (gates:List Gate) (o:ℕ) (hD:FanInTwo ⟨gates,o⟩) (hnot:∃g∈gates,g.op=GateOp.not)
 (hf:∀y:Fin 6->Bool,Circuit.eval ⟨gates,o⟩ (List.ofFn y)=f y) :
 Sol Z0 (mz 0) (tz 0) (gates.length-1) (C (mz 0) (WZ [] 0)) ∨
 ∃t,1≤t∧∃S0:Finset ℕ,(S0:Set ℕ)⊆C (mz 0) (WZ [] 0)∧Live Z0 (mz 0) (tz 0) gates.length t S0:= by
 let row:ℕ->Fin 6->Bool:=λ k v=>(rawP.getD v.val 0).testBit k
 let init:List ℕ:=rawP.map (·&&&mz 0)
 have hinit_sub:∀x∈init,x&&&mz 0=x:= by intro x hx;simp only [init,List.mem_map] at hx;obtain ⟨w,_,rfl⟩:=hx;rw [Nat.and_assoc,Nat.and_self]
 have hinit_mem:∀x∈init,x∈C (mz 0) (WZ [] 0):= by intro x hx;simp only [init,List.mem_map] at hx;obtain ⟨w,hw,rfl⟩:=hx;exact Or.inl ⟨w,by simp [rawL,hw],rfl⟩
 have hinit_bits:∀k,(mz 0).testBit k=true->init.map (λ x=>x.testBit k)=List.ofFn (row k):= by intro k hk;simp only [init,List.map_map,Function.comp_def,Nat.testBit_and,hk,Bool.and_true];rw [row_list]
 have hout:(ex (mz 0) gates init).getD o 0=tz 0:= by
  rw [← EF_ok]
  have hsub:∀x∈ex (mz 0) gates init,x&&&mz 0=x:=ex_sub (mz 0) hinit_sub
  have hsub':=gDm (S:={x|x&&&mz 0=x}) hsub (by simp) o
  apply Nat.eq_of_testBit_eq;intro k
  have e1:=congrArg (λ x=>x.testBit k) hsub'
  simp only [Nat.testBit_and] at e1;rw [← e1,Nat.testBit_and]
  cases hk:(mz 0).testBit k with
  | false=>simp
  | true =>
   simp only [Bool.and_true];rw [← getD_map,ex_bit (mz 0) hk gates init hD,hinit_bits k hk]
   have h:=hf (row k)
   change (gates.foldl (λ w g=>w++[g.op.eval (g.inputs.map λ i=>w.getD i false)]) (List.ofFn (row k))).getD o false=f (row k) at h
   rw [h];exact (f_bit k).symm
 exact ex_sol_not (mz 0) gates init (C (mz 0) (WZ [] 0)) hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl)) hD hnot ⟨o,hout⟩
section sixin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target:(Fin 6->Bool)->Bool:=λ x=>Nat.testBit (4276808392*2^32+4274579592) (∑ i:Fin 6,if x i then 2^(i:ℕ) else 0)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem f_target:∀x:Fin 6->Bool,f x=target x:= by decide +kernel
def witness:Circuit :=
 ⟨[⟨.or,[5,4]⟩,⟨.or,[6,3]⟩,⟨.and,[7,2]⟩,⟨.or,[5,1]⟩,⟨.and,[9,0]⟩,⟨.and,[3,0]⟩,⟨.or,[3,10]⟩,⟨.and,[4,12]⟩,⟨.or,[8,10]⟩,⟨.or,[13,14]⟩,⟨.and,[13,14]⟩,⟨.or,[1,16]⟩,⟨.or,[17,11]⟩,⟨.and,[15,18]⟩],19⟩
theorem witness_mono:Monotone2 witness:= by
 simp [Monotone2,witness]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem witness_eval:∀x:Fin 6->Bool,witness.eval (List.ofFn x)=target x:= by decide +kernel
theorem solve (s:ℕ) (h:HasCircuitSize 6 target s) :
 ∃D:Circuit,Monotone2 D∧D.size≤s∧∀x:Fin 6->Bool,D.eval (List.ofFn x)=target x:= by
 obtain ⟨⟨gates,o⟩,fits,size,computes⟩:=h
 have hsz:Circuit.size ⟨gates,o⟩=gates.length:=rfl
 have hws:witness.size=14:=rfl
 have hf:∀y:Fin 6->Bool,Circuit.eval ⟨gates,o⟩ (List.ofFn y)=f y:=λ y=>(computes y).trans (f_target y).symm
 by_cases hnot:∃g∈gates,g.op=GateOp.not
 . have hge:14≤gates.length:= by
    by_contra hlt
    by_cases hlt2:gates.length < 13
    . exact iroot gates.length hlt2 (bridge ⟨gates,o⟩ fits hf)
    . have heq:gates.length=13:= by omega
      rcases bridge_not gates o fits hnot hf with hsol|⟨t,ht1,S0,hS0,hl0⟩
      . exact iroot (gates.length-1) (by omega) hsol
      . rw [heq] at hl0;exact iroot_pos ht1 hS0 hl0
   exact ⟨witness,witness_mono,by omega,witness_eval⟩
 . refine ⟨⟨gates,o⟩,λ g hg=>?_,size,computes⟩
   obtain ⟨ho,hl⟩:=fits g hg
   change g.op=GateOp.and∨g.op=GateOp.or∨g.op=GateOp.not at ho
   have hmono:g.op=GateOp.and∨g.op=GateOp.or:= by
    rcases ho with h|h|h
    . exact Or.inl h
    . exact Or.inr h
    . exact (hnot ⟨g,hg,h⟩).elim
   exact ⟨hmono,hl⟩
end sixin
end OD
theorem dTh : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276808392 * 2 ^ 32 + 4274579592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276808392 * 2 ^ 32 + 4274579592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
 exact OD.solve
end D
section B
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity List
abbrev F6:=Fin 6->Fin 6
abbrev B6:=Fin 6->Bool
abbrev LB:=List Bool
abbrev LG:=List Gate
def dFn:B6->Bool:=fun x : Fin 6 → Bool => Nat.testBit (4276808392 * 2 ^ 32 + 4274579592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def tFn:B6->Bool:=fun x : Fin 6 → Bool => Nat.testBit (4008241312 * 2 ^ 32 + 3970484352) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def oP:F6|⟨0,_⟩=>⟨1,by decide⟩|⟨1,_⟩=>⟨0,by decide⟩|⟨2,_⟩=>⟨3,by decide⟩|⟨3,_⟩=>⟨2,by decide⟩|⟨4,_⟩=>⟨4,by decide⟩|⟨5,_⟩=>⟨5,by decide⟩
def oQ:F6|⟨0,_⟩=>⟨1,by decide⟩|⟨1,_⟩=>⟨0,by decide⟩|⟨2,_⟩=>⟨3,by decide⟩|⟨3,_⟩=>⟨2,by decide⟩|⟨4,_⟩=>⟨4,by decide⟩|⟨5,_⟩=>⟨5,by decide⟩
lemma oQP:∀i:Fin 6,oQ (oP i)=i:=by decide
abbrev st(w:LB)(g:Gate):LB:=w++[g.op.eval (g.inputs.map fun j=>w.getD j false)]
def rW(q:F6)(w:Nat):Nat:=if h:w<6 then (q ⟨w,h⟩).1 else w
lemma gDs{a:Type}(l:List a)(v d:a)(i:Nat):(l++[v]).getD i d=if i<l.length then l.getD i d else if i=l.length then v else d:=by
 induction l generalizing i with| nil=>cases i<;>rfl| cons _ _ ih=>cases i with| zero=>simp[getD]| succ k=>simpa[getD] using ih k
def tG(q:F6)(n:Nat)(g:Gate):Gate:=match g.op with
 | .and=>if g.inputs.all (·<n) then ⟨.or,g.inputs.map (rW q)⟩ else ⟨.and,[]⟩
 | .or=>⟨.and,(g.inputs.filter (·<n)).map (rW q)⟩
 | .not=>match g.inputs with| i::_=>if i<n then ⟨.not,[rW q i]⟩ else ⟨.or,[]⟩| []=>⟨.or,[]⟩
 | op=>⟨op,g.inputs⟩
def tGs(q:F6):Nat->LG->LG| _,[]=>[]| n,g::s=>tG q n g::tGs q (n+1) s
def tC(q:F6)(C:Circuit):Circuit:=⟨tGs q 6 C.gates,rW q C.output⟩
lemma tGsL(q:F6)(n:Nat)(s:LG):(tGs q n s).length=s.length:=by induction s generalizing n<;>simp[tGs, *]
lemma gDo(w:LB)(i:Nat)(hi:¬i<w.length):w.getD i false=false:=by simp[getD_eq_getElem?_getD,getElem?_eq_none (Nat.le_of_not_lt hi)]
lemma aDu(q:F6)(u v:LB)(hv:∀i<v.length,u.getD (rW q i) false=!(v.getD i false))(l:List Nat):
 (if l.all (·<v.length) then ((l.map (rW q)).map fun i=>u.getD i false).any id else true)=!((l.map fun i=>v.getD i false).all id):=by
 induction l with| nil=>rfl| cons i t ih=>
  by_cases hi:i<v.length
  · simp only[all_cons,decide_eq_true hi,Bool.true_and,map_cons,any_cons,id_eq,hv i hi]
    cases ht:t.all (·<v.length)
    · simp only[ht,Bool.false_eq_true,↓reduceIte] at ih ⊢;cases v.getD i false<;>simp[ih]
    · simp only[ht,↓reduceIte] at ih ⊢;rw[ih];cases v.getD i false<;>cases (t.map fun j=>v.getD j false).all id<;>rfl
  · simp[hi]
lemma oDu(q:F6)(u v:LB)(hv:∀i<v.length,u.getD (rW q i) false=!(v.getD i false))(l:List Nat):
 (((l.filter (·<v.length)).map (rW q)).map fun i=>u.getD i false).all id=!((l.map fun i=>v.getD i false).any id):=by
 induction l with| nil=>rfl| cons i t ih=>
  by_cases hi:i<v.length
  · simp only[filter_cons,decide_eq_true hi,↓reduceIte,map_cons,all_cons,any_cons,id_eq,hv i hi,ih,Bool.not_or]
  · simp only[filter_cons,decide_eq_false hi,Bool.false_eq_true,↓reduceIte,map_cons,any_cons,id_eq,gDo v i hi,Bool.false_or,ih]
lemma tGe(q:F6)(u v:LB)(hv:∀i<v.length,u.getD (rW q i) false=!(v.getD i false))(g:Gate)(ho:g.op=.and∨g.op=.or∨g.op=.not):
 (tG q v.length g).op.eval ((tG q v.length g).inputs.map fun i=>u.getD i false)=!(g.op.eval (g.inputs.map fun i=>v.getD i false)):=by
 rcases ho with h|h|h
 · have ha0:=aDu q u v hv g.inputs;cases ha:g.inputs.all (·<v.length)<;>simp only[tG,h,ha,↓reduceIte,Bool.false_eq_true,GateOp.eval,map_nil,all_nil] at ha0 ⊢<;>exact ha0
 · simpa[tG,h,GateOp.eval] using oDu q u v hv g.inputs
 · cases hi:g.inputs with
   | nil=>simp[tG,h,hi,GateOp.eval]
   | cons k _=>
     by_cases hk:k<v.length
     · simp only[tG,h,hi,hk,↓reduceIte,GateOp.eval,map_cons,headD_cons,hv k hk,Bool.not_not]
     · simp only[tG,h,hi,hk,↓reduceIte,GateOp.eval,map_nil,any_nil,map_cons,headD_cons,gDo v k hk,Bool.not_false,Bool.not_true]
lemma tFl(q:F6)(s:LG)(u v:LB)(hl:u.length=v.length)(h6:6≤v.length)(h:∀g∈s,g.op=.and∨g.op=.or∨g.op=.not)(hv:∀i<v.length,u.getD (rW q i) false=!(v.getD i false)):
 ∀i<v.length+s.length,((tGs q v.length s).foldl st u).getD (rW q i) false=!((s.foldl st v).getD i false):=by
 induction s generalizing u v with
 | nil=>simpa[tGs] using hv
 | cons g s ih=>
  have he:=tGe q u v hv g (h g (by simp))
  have h1:=ih (st u (tG q v.length g)) (st v g) (by simp[st,hl]) (by simp[st];omega) (fun x hx=>h x (by simp[hx]))
  have hlen:(st v g).length=v.length+1:=by simp[st]
  have hinv:∀i<(st v g).length,(st u (tG q v.length g)).getD (rW q i) false=!((st v g).getD i false):=by
   intro i hi;rw[hlen] at hi;simp only[st,gDs,hl]
   by_cases hlt:i<6
   · have hq:rW q i<6:=by simp[rW,hlt]
     have ha:rW q i<v.length:=by omega
     have hb:i<v.length:=by omega
     simp only[ha,hb,↓reduceIte];exact hv i hb
   · have hr:rW q i=i:=by simp[rW,hlt]
     rw[hr]
     by_cases ha:i<v.length
     · simp only[ha,↓reduceIte];have:=hv i ha;rwa[hr] at this
     · have heq:i=v.length:=by omega
       simp only[heq,Nat.lt_irrefl,↓reduceIte];exact he
  intro i hi;have:=h1 hinv i (by simp[st] at hi ⊢;omega);simpa only[tGs,foldl_cons,hlen] using this
lemma wLn(s:LG)(w:LB):(s.foldl st w).length=w.length+s.length:=by induction s generalizing w with| nil=>simp| cons _ _ ih=>simp[st,ih];omega
lemma tP(q:F6){S:Set GateOp}(ha:GateOp.and∈S)(ho:GateOp.or∈S)(hsub:∀x∈S,x=.and∨x=.or∨x=.not)(n:Nat)(s:LG)(h:∀g∈s,g.op∈S∧g.inputs.length≤2):∀g∈tGs q n s,g.op∈S∧g.inputs.length≤2:=by
 induction s generalizing n with
 | nil=>simp[tGs]
 | cons g s ih=>
  intro g' hg';rcases mem_cons.mp hg' with rfl|h2
  · obtain ⟨hg1,hl⟩:=h g (by simp);rcases hsub _ hg1 with h1|h1|h1
    · by_cases hq:g.inputs.all (·<n)<;>simp[tG,h1,hq,ha,ho,hl]
    · simp[tG,h1,ha];exact Nat.le_trans (length_filter_le _ _) hl
    · cases hi:g.inputs with
      | nil=>simp[tG,h1,hi,ho]
      | cons k _=>
        by_cases hk:k<n
        · simp[tG,h1,hi,hk];exact h1▸hg1
        · simp[tG,h1,hi,hk,ho]
  · exact ih (n+1) (fun x hx=>h x (by simp[hx])) g' h2
lemma tFan(q:F6){C:Circuit}(h:FanInTwo C):FanInTwo (tC q C):=tP q (by simp) (by simp) (fun _ hx=>hx) 6 _ h
lemma tMon(q:F6){C:Circuit}(h:Monotone2 C):Monotone2 (tC q C):=tP q (by simp) (by simp) (fun _ hx=>by simp at hx;rcases hx with rfl|rfl<;>simp) 6 _ h
lemma mFan{C:Circuit}(h:Monotone2 C):FanInTwo C:=fun g hg=>let ⟨ho,hl⟩:=h g hg;⟨by simp at ho;rcases ho with h1|h1<;>simp[h1],hl⟩
lemma tEv(q:F6)(C:Circuit)(hf:FanInTwo C)(f:B6->Bool)(he:∀x,C.eval (ofFn x)=f x)(ht:∃x0,f x0=true)(x:B6):(tC q C).eval (ofFn x)=!(f fun i=>!(x (q i))):=by
 have ho:C.output<6+C.gates.length:=by
  by_contra hge;obtain ⟨x0,hx0⟩:=ht;have h1:=he x0;rw[Circuit.eval,gDo] at h1
  · rw[hx0] at h1;cases h1
  · rw[Circuit.wires,wLn];simpa using hge
 have h0:=tFl q C.gates (ofFn x) (ofFn fun i=>!(x (q i))) (by simp) (by simp) (fun g hg=>(hf g hg).1) (by
  intro i hi;simp only[length_ofFn] at hi
  simp only[rW,hi,↓reduceDIte,getD_eq_getElem?_getD,List.getElem?_ofFn,Fin.is_lt,↓reduceDIte,Option.getD_some,Bool.not_not]) C.output (by simpa using ho)
 simp only[length_ofFn] at h0;exact h0.trans (congrArg (!·) (he _))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem oEq:∀x:B6,tFn x=!(dFn fun i=>!(x (oP i))):=by decide +kernel
lemma oEqI(y:B6):dFn y=!(tFn fun i=>!(y (oQ i))):=by have h:=oEq fun i=>!(y (oQ i));simp only[Bool.not_not,oQP] at h;rw[h,Bool.not_not]
lemma dTr:∃x0:B6,dFn x0=true:=⟨fun i=>(3:Nat).testBit i.1,by decide +kernel⟩
lemma tTr:∃x0:B6,tFn x0=true:=⟨fun i=>(7:Nat).testBit i.1,by decide +kernel⟩
theorem oMain(s:Nat)(h:HasCircuitSize 6 tFn s):∃C:Circuit,Monotone2 C∧C.size≤s∧∀x:B6,C.eval (ofFn x)=tFn x:=by
 obtain ⟨C,hf,hs,he⟩:=h
 have hd:HasCircuitSize 6 dFn s:=⟨tC oQ C,tFan oQ hf,by rw[Circuit.size,tC,tGsL];exact hs,fun y=>(tEv oQ C hf tFn he tTr y).trans (oEqI y).symm⟩
 obtain ⟨D,hm,hds,hde⟩:=dTh s hd
 exact ⟨tC oP D,tMon oP hm,by rw[Circuit.size,tC,tGsL];exact hds,fun x=>(tEv oP D (mFan hm) dFn hde dTr x).trans (oEq x).symm⟩
end B
end PEqualNP.Outside.L_meta_86657
theorem PEqualNP.Outside.L_meta_86657 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241312 * 2 ^ 32 + 3970484352) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241312 * 2 ^ 32 + 3970484352) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) :=
  PEqualNP.Outside.L_meta_86657.oMain
