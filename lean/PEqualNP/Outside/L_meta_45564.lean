import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_45564
variable {R : ℕ -> ℕ}
def op (d : Bool) (a b : ℕ) : ℕ:=bif d then a|||b else a&&&b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b=op d b a:= by
 cases d<;>simp [op,Nat.and_comm,Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
  bif d then a.testBit i||b.testBit i else a.testBit i&&b.testBit i:= by
 cases d<;>simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a=a:= by cases d<;>simp [op]
def Al (R : ℕ -> ℕ) (d : Bool) (a b : ℕ) : Prop:=(R a&&&R b) ≤ (bif d then 1 else 0)
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a:= by unfold Al at *;rwa [Nat.and_comm]
def Z0 : ℕ -> ℕ:=fun _=>0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b:= by simp [Al,Z0]
inductive Sol (R : ℕ -> ℕ) (m T : ℕ) : ℕ -> Set ℕ -> Prop
 | done {q : ℕ} {S : Set ℕ} : T∈S -> Sol R m T q S
 | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a∈S -> Sol R m T q (insert (a^^^m) S) -> Sol R m T (q+1) S
 | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a∈S -> b∈S -> Al R d a b →
   Sol R m T q (insert (op d a b) S) -> Sol R m T (q+1) S
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
  ∀ {q' : ℕ} {S' : Set ℕ},q ≤ q' -> S⊆S' -> Sol R m T q' S':= by
 induction h with
 | done h=>intro q' S' _ hs;exact .done (hs h)
 | un h _ ih =>
  intro q' S' hq hs
  obtain ⟨r,rfl⟩ : ∃ r,q'=r+1:=⟨q' - 1,by omega⟩
  exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
 | bi h1 h2 ha _ ih =>
  intro q' S' hq hs
  obtain ⟨r,rfl⟩ : ∃ r,q'=r+1:=⟨q' - 1,by omega⟩
  exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
lemma Sol.rel {R' : ℕ -> ℕ} {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) (hR : ∀ d a b,Al R d a b -> Al R' d a b) : Sol R' m T q S:= by
 induction h with
 | done h=>exact .done h
 | un h _ ih=>exact .un h ih
 | bi h1 h2 ha _ ih=>exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) : Sol Z0 m T q S:=h.rel fun d a b _=>al0 d a b
inductive Steps (m T : ℕ) : ℕ -> ℕ -> Set ℕ -> Prop
 | done {S} : T∈S -> Steps m T 0 0 S
 | un {q u S a} : a∈S -> Steps m T q u (insert (a^^^m) S) -> Steps m T (q+1) (u+1) S
 | bi {q u S d a b} : a∈S -> b∈S -> Steps m T q u (insert (op d a b) S) -> Steps m T (q+1) u S
lemma Steps.widen {m T q u S} (h : Steps m T q u S) :
  ∀ {S'},S⊆S' -> Steps m T q u S':= by
 induction h with
 | done h=>intro _ hs;exact .done (hs h)
 | un ha _ ih=>intro _ hs;exact .un (hs ha) (ih (Set.insert_subset_insert hs))
 | bi ha hb _ ih=>intro _ hs;exact .bi (hs ha) (hs hb) (ih (Set.insert_subset_insert hs))
lemma Steps.sol {m T q u S} (h : Steps m T q u S) : Sol Z0 m T q S:= by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb (al0 _ _ _) ih
def NSh (m T k t : ℕ) (S : Set ℕ) : Prop :=
 ∀ q u,u ≤ t -> q < k -> q+t ≤ k+u -> ¬ Steps m T q u S
lemma NSh.of_sol {m T k t : ℕ} {S : Set ℕ} (h : ∀ q < k,¬ Sol Z0 m T q S) : NSh m T k t S :=
 fun q _ _ hq _ hs=>h q hq hs.sol
lemma NSh.mono {m T k t : ℕ} {S S' : Set ℕ} (h : NSh m T k t S') (hs : S⊆S') : NSh m T k t S :=
 fun q u hu hq hqt st=>h q u hu hq hqt (st.widen hs)
inductive Live (R : ℕ -> ℕ) (m T : ℕ) : ℕ -> ℕ -> Finset ℕ -> Prop
 | stop : Live R m T 0 0 {T}
 | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a^^^m) U) →
   Live R m T (k+1) (t+1) (insert a U)
 | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a≠b -> Al R d a b -> Live R m T k t (insert (op d a b) U) →
   Live R m T (k+1) t (insert a (insert b U))
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ):= by
 induction h with
 | stop=>exact .done (by simp)
 | @un k t a U _ ih =>
  refine .un (a:=a) (by simp) (ih.mono le_rfl ?_)
  intro x hx;simp at hx ⊢;tauto
 | @bi k t d a b U _ _ _ ih =>
  refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
  intro x hx;simp at hx ⊢;tauto
lemma Live.steps {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Steps m T k t (S : Set ℕ):= by
 induction h with
 | stop=>exact .done (by simp)
 | @un k t a U _ ih =>
  refine .un (a:=a) (by simp) (ih.widen ?_)
  intro x hx;simp at hx ⊢;tauto
 | @bi k t d a b U _ _ _ ih =>
  refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (ih.widen ?_)
  intro x hx;simp at hx ⊢;tauto
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
  ∃ k ≤ q,∃ t,∃ S0 : Finset ℕ,(S0 : Set ℕ)⊆S∧Live R m T k t S0:= by
 induction h with
 | @done q S h=>exact ⟨0,by omega,0,{T},by simpa using h,.stop⟩
 | @un q S a ha _ ih =>
  obtain ⟨k,hk,t,S1,hs,hl⟩:=ih
  by_cases hg : a^^^m∈S1
  . refine ⟨k+1,by omega,t+1,insert a (S1.erase (a^^^m)),?_,.un (by rwa [Finset.insert_erase hg])⟩
    intro x hx
    simp at hx
    rcases hx with rfl | ⟨h1,h2⟩
    . exact ha
    . exact (hs h1).resolve_left h2
  . exact ⟨k,by omega,t,S1,fun x hx=>(hs hx).resolve_left (fun e=>hg (e▸hx)),hl⟩
 | @bi q S d a b ha hb hal _ ih =>
  obtain ⟨k,hk,t,S1,hs,hl⟩:=ih
  by_cases hg : op d a b∈S1
  . by_cases hab : a=b
    . subst hab;rw [op_self] at hs
      exact ⟨k,by omega,t,S1,fun x hx=>(hs hx).elim (fun e=>e▸ha) id,hl⟩
    refine ⟨k+1,by omega,t,insert a (insert b (S1.erase (op d a b))),?_,.bi hab hal (by rwa [Finset.insert_erase hg])⟩
    intro x hx
    simp at hx
    rcases hx with rfl | rfl | ⟨h1,h2⟩
    . exact ha
    . exact hb
    . exact (hs h1).resolve_left h2
  . exact ⟨k,by omega,t,S1,fun x hx=>(hs hx).resolve_left (fun e=>hg (e▸hx)),hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ:=S∪{0,m}
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S⊆S') : C m S⊆C m S':=Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S⊆C m S:=Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop:=∃ U,S=insert a U∧S'=insert (a^^^m) U
def Bi (R : ℕ -> ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
 a≠b∧∃ U,S=insert a (insert b U)∧S'=insert (op d a b) U∧Al R d a b
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
  Live R m T (k+1) (t+1) S:= by obtain ⟨U,rfl,rfl⟩:=h;exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
  Live R m T (k+1) t S:= by obtain ⟨hab,U,rfl,rfl,hal⟩:=h;exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S':= by
 obtain ⟨hab,U,rfl,rfl,hal⟩:=h
 exact ⟨hab.symm,U,Finset.insert_comm _ _ _,by rw [op_comm],hal.symm⟩
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a∈S∧S'⊆insert (a^^^m) S:= by
 obtain ⟨U,rfl,rfl⟩:=h
 exact ⟨by simp,Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
  a∈S∧b∈S∧S'⊆insert (op d a b) S:= by
 obtain ⟨_,U,rfl,rfl,_⟩:=h
 refine ⟨by simp,by simp,Finset.insert_subset_insert _ ?_⟩
 intro x hx;simp [hx]
def Min (R : ℕ -> ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop:=Live R m T k t S∧NSh m T k t (C m S)
lemma Un.steps {m T a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Steps m T q u (C m S')) :
  Steps m T (q+1) (u+1) (C m S):= by
 obtain ⟨ha,hsub⟩:=h.sub
 refine .un (a:=a) (sub_C _ _ (by simpa using ha)) (hs.widen ?_)
 intro x hx
 rcases hx with hx | hx
 . have:=hsub hx;simp at this
   rcases this with rfl | h'
   . exact Or.inl rfl
   . exact Or.inr (Or.inl h')
 . exact Or.inr (Or.inr hx)
lemma Bi.steps {m T a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Steps m T q u (C m S')) :
  Steps m T (q+1) u (C m S):= by
 obtain ⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (a:=a) (b:=b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (hs.widen ?_)
 intro x hx
 rcases hx with hx | hx
 . have:=hsub hx;simp at this
   rcases this with rfl | h'
   . exact Or.inl rfl
   . exact Or.inr (Or.inl h')
 . exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
  (hm : NSh m T (k+1) (t+1) (C m S)) : Min R m T k t S' :=
 ⟨hl,fun q u hu hq hqt hs=>hm (q+1) (u+1) (by omega) (by omega) (by omega) (h.steps hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
  (hm : NSh m T (k+1) t (C m S)) : Min R m T k t S' :=
 ⟨hl,fun q u hu hq hqt hs=>hm (q+1) u hu (by omega) (by omega) (h.steps hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
  (hm : NSh m T (k+1) (t+1) (C m S)) : a^^^m ∉ C m S:= by
 intro hg
 apply hm k t (by omega) (by omega) (by omega)
 refine hl.steps.widen fun x hx=>?_
 have:=h.sub.2 hx;simp at this
 rcases this with rfl | h'
 . exact hg
 . exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
  (hm : NSh m T (k+1) t (C m S)) : op d a b ∉ C m S:= by
 intro hg
 apply hm k t le_rfl (by omega) (by omega)
 refine hl.steps.widen fun x hx=>?_
 have:=h.sub.2.2 hx;simp at this
 rcases this with rfl | h'
 . exact hg
 . exact Or.inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ},Min R m T k t S -> S.card+t ≤ k+1∧t ≤ k:= by
 intro k t S ⟨hl,hm⟩
 induction hl with
 | stop=>simp
 | @un k t a U hl ih =>
  have hu : Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  have ih:=ih (hu.min hl hm).2
  have hf : a^^^m ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have h1:=Finset.card_insert_le a U
  rw [Finset.card_insert_of_notMem hf] at ih;omega
 | @bi k t d a b U hab hal hl ih =>
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  have ih:=ih (hu.min hl hm).2
  have hf : op d a b ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have h1:=Finset.card_insert_le a (insert b U)
  have h2:=Finset.card_insert_le b U
  rw [Finset.card_insert_of_notMem hf] at ih;omega
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ:=insert a (X.erase n)
lemma phi_un {m a n c : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (h1 : c≠n) (h2 : c^^^m≠n) :
  Un m c (phi a n X) (phi a n X'):= by
 obtain ⟨U,rfl,rfl⟩:=h
 refine ⟨insert a (U.erase n),?_,?_⟩<;>ext x<;>simp [phi]<;>grind
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b≠n) (h2 : c≠n)
  (h3 : op d b c≠n) : Bi R d b c (phi a n X) (phi a n X'):= by
 obtain ⟨hab,U,rfl,rfl,hal⟩:=h
 refine ⟨hab,insert a (U.erase n),?_,?_,hal⟩<;>ext x<;>simp [phi]<;>grind
lemma phi_back {m a : ℕ} {X : Finset ℕ} (h : a^^^m∈X) : Un m a (phi a (a^^^m) X) X :=
 ⟨X.erase (a^^^m),rfl,by rw [Finset.insert_erase h]⟩
lemma phi_start {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hn : a^^^m ∉ S) : phi a (a^^^m) S'=S:= by
 obtain ⟨U,rfl,rfl⟩:=h
 simp at hn
 simp [phi,hn.2]
lemma un_keep {m c n : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (hn : n∈X) (h1 : c≠n) : n∈X':= by
 obtain ⟨U,rfl,rfl⟩:=h
 simp at hn ⊢;exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (hn : n∈X) (h1 : b≠n)
  (h2 : c≠n) : n∈X':= by
 obtain ⟨_,U,rfl,rfl,_⟩:=h
 simp at hn ⊢;rcases hn with h | h | h
 . exact absurd h.symm h1
 . exact absurd h.symm h2
 . exact Or.inr h
lemma fMv {m T : ℕ} : ∀ (k t : ℕ) (S : Finset ℕ),Min R m T k t S -> 2 ≤ S.card →
  (∃ k0 d a b S1,k=k0+1∧Bi R d a b S S1∧Live R m T k0 t S1) ∨
  (∃ k0 t0 a d c S1 S2,k=k0+2∧t=t0+1∧Un m a S S1∧Bi R d (a^^^m) c S1 S2∧Live R m T k0 t0 S2) ∨
  (∃ k0 t0 a a' d S1 S2 S3,k=k0+3∧t=t0+2∧Un m a S S1∧a'≠a^^^m∧Un m a' S1 S2 ∧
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
  have hu : Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  have hf:=hu.fresh hl hm
  have hn : a^^^m ∉ insert a U:=fun h=>hf (sub_C _ _ (by simpa using h))
  have hmin:=hu.min hl hm
  have hxx : ∀ c : ℕ,c^^^m^^^m=c:=fun c=>by simp
  have hc' : 2 ≤ (insert (a^^^m) U).card:= by
   have h1:=Finset.card_insert_le a U
   rw [Finset.card_insert_of_notMem (fun h=>hn (by simp [h]))];omega
  generalize hS1 : insert (a^^^m) U=S1 at *
  have hnS1 : a^^^m∈S1:= by rw [← hS1];simp
  have hst:=phi_start hu hn
  have dbl : ∀ {c k2 t2 S2},Un m c S1 S2 -> Live R m T k2 t2 S2 -> k=k2+1 -> t=t2+1 -> c≠a^^^m∧c^^^m≠a^^^m:= by
   intro c k2 t2 S2 h2 hl2 hk ht'
   constructor
   . rintro rfl
     have hsub:=h2.sub.2
     rw [hxx] at hsub
     apply hm (k2+1) (t2+1) (by omega) (by omega) (by omega)
     refine .un (a:=a) (sub_C _ _ (by simp)) (hl2.steps.widen fun x hx=>?_)
     have h3:=hsub hx
     have h4 : x∈insert a (insert (a^^^m) U):= by rw [hS1];exact h3
     simp at h4
     rcases h4 with rfl | rfl | h4
     . exact Or.inr (sub_C _ _ (by simp))
     . exact Or.inl rfl
     . exact Or.inr (sub_C _ _ (by simp [h4]))
   . intro e
     exact h2.fresh hl2 (by rw [← hk,← ht'];exact hmin.2) (sub_C _ _ (by rw [e];simpa using hnS1))
  rcases ih k (by omega) t S1 hmin hc' with
   ⟨k0,d,x,y,S2,rfl,hb,hl2⟩ | ⟨k0,t0,c,d,y,S2,S3,rfl,rfl,h1,hb,hl2⟩ |
   ⟨k0,t0,c,c',d,S2,S3,S4,rfl,rfl,h1,hne,h2,hb,hl2⟩
  . by_cases hx : x=a^^^m
    . subst hx;exact Or.inr (Or.inl ⟨k0,t,a,d,y,S1,S2,rfl,rfl,hu,hb,hl2⟩)
    by_cases hy : y=a^^^m
    . subst hy;exact Or.inr (Or.inl ⟨k0,t,a,d,x,S1,S2,rfl,rfl,hu,hb.symm,hl2⟩)
    have hg : op d x y≠a^^^m:=fun e=>hb.fresh hl2 hmin.2 (sub_C _ _ (by rw [e];simpa using hnS1))
    refine Or.inl ⟨k0+1,d,x,y,phi a (a^^^m) S2,rfl,?_,?_⟩
    . rw [← hst];exact phi_bi hb hx hy hg
    . exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
  . have hb1:=hb.live hl2
    obtain ⟨n1,n2⟩:=dbl h1 hb1 rfl rfl
    have hm2:=h1.min hb1 hmin.2
    by_cases hy : y=a^^^m
    . subst hy
      exact Or.inr (Or.inr ⟨k0,t0,a,c,d,S1,S2,S3,rfl,rfl,hu,n1,h1,hb.symm,hl2⟩)
    have hk2:=un_keep h1 hnS1 n1
    have hg : op d (c^^^m) y≠a^^^m:=fun e=>hb.fresh hl2 hm2.2 (sub_C _ _ (by rw [e];simpa using hk2))
    refine Or.inr (Or.inl ⟨k0+1,t0+1,c,d,y,phi a (a^^^m) S2,phi a (a^^^m) S3,rfl,rfl,?_,phi_bi hb n2 hy hg,?_⟩)
    . rw [← hst];exact phi_un h1 n1 n2
    . exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
  . have hb1:=hb.live hl2
    have hb2:=h2.live hb1
    obtain ⟨n1,n2⟩:=dbl h1 hb2 rfl rfl
    have hm2:=h1.min hb2 hmin.2
    have hk2:=un_keep h1 hnS1 n1
    have hm3:=h2.min hb1 hm2.2
    have n3 : c'≠a^^^m:= by
     rintro rfl
     have hsub:=h2.sub.2
     rw [hxx] at hsub
     obtain ⟨hcS,hsub1⟩:=h1.sub
     have hcS' : c∈insert a U:= by
      have : c∈insert (a^^^m) U:= by rw [hS1];exact hcS
      simp at this ⊢;exact Or.inr (this.resolve_left n1)
     apply hm (k0+1+1+1) (t0+2) (by omega) (by omega) (by omega)
     refine .un (a:=a) (sub_C _ _ (by simp)) (.un (a:=c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.steps.widen fun x hx=>?_))
     have h3 : x=a∨x=c^^^m∨x∈S1:= by
      have:=hsub hx;simp at this
      rcases this with h | h
      . exact Or.inl h
      . have:=hsub1 h;simp at this;exact Or.inr this
     rcases h3 with rfl | rfl | h3
     . exact Or.inr (Or.inr (sub_C _ _ (by simp)))
     . exact Or.inl rfl
     . rw [← hS1] at h3;simp at h3
       rcases h3 with rfl | h3
       . exact Or.inr (Or.inl rfl)
       . exact Or.inr (Or.inr (sub_C _ _ (by simp [h3])))
    have n4 : c'^^^m≠a^^^m:=fun e=>h2.fresh hb1 hm2.2 (sub_C _ _ (by rw [e];simpa using hk2))
    have hk3:=un_keep h2 hk2 n3
    have hg : op d (c^^^m) (c'^^^m)≠a^^^m:=fun e=>hb.fresh hl2 hm3.2 (sub_C _ _ (by rw [e];simpa using hk3))
    refine Or.inr (Or.inr ⟨k0+1,t0+1,c,c',d,phi a (a^^^m) S2,phi a (a^^^m) S3,phi a (a^^^m) S4,rfl,rfl,?_,hne,
     phi_un h2 n3 n4,phi_bi hb n2 n4 hg,?_⟩)
    . rw [← hst];exact phi_un h1 n1 n2
    . exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
lemma and_op (d : Bool) (a b n : ℕ) : op d a b&&&n=op d (a&&&n) (b&&&n):= by
 apply Nat.eq_of_testBit_eq;intro i
 cases d<;>simp [op_bit]<;>grind
lemma and_neg {m n : ℕ} (hn : n&&&m=n) (a : ℕ) : (a^^^m)&&&n=(a&&&n)^^^n:= by
 apply Nat.eq_of_testBit_eq;intro i
 have:=congrArg (fun x=>x.testBit i) hn
 simp at this ⊢
 grind
abbrev Cst (n x : ℕ) : Prop:=x&&&n=0∨x&&&n=n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ:=(fun x=>x&&&n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x∈S) : x&&&n∈C n (Im n S):=Or.inl ⟨x,by simpa using h,rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x&&&n∈C n S:= by
 rcases h with h | h<;>simp [C,h]
lemma Cst_neg {m n a : ℕ} (hn : n&&&m=n) : Cst n (a^^^m)↔Cst n a:= by
 unfold Cst;rw [and_neg hn]
 constructor
 . rintro (h | h)
   . right;have:=congrArg (·^^^n) h;simpa using this
   . left;have:=congrArg (·^^^n) h;simpa using this
 . rintro (h | h)<;>simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
  op d a b&&&n=0∨op d a b&&&n=n∨op d a b&&&n=b&&&n:= by
 rw [and_op]
 rcases ha with h | h<;>rw [h]<;>cases d
 . left;simp [op]
 . right;right;simp [op]
 . right;right;apply Nat.eq_of_testBit_eq;intro i;simp [op]
 . right;left;apply Nat.eq_of_testBit_eq;intro i;simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b):= by
 rcases op_cst (b:=b) d ha with h | h | h
 . exact Or.inl h
 . exact Or.inr h
 . unfold Cst at hb ⊢;rw [h];exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a∨Cst n b) (ha : a∈S) (hb : b∈S) :
  op d a b&&&n∈C n (Im n S):= by
 rcases h with h | h
 . rcases op_cst (b:=b) d h with e | e | e<;>rw [e]
   . simp [C]
   . simp [C]
   . exact Im_mem hb
 . rw [op_comm]
   rcases op_cst (b:=a) d h with e | e | e<;>rw [e]
   . simp [C]
   . simp [C]
   . exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S'⊆insert g S) (hg : g&&&n∈Q)
  (hQ : C n (Im n S)⊆Q) : C n (Im n S')⊆Q:= by
 rintro x (⟨y,hy,rfl⟩ | hx)
 . have:=h hy;simp at this
   rcases this with rfl | h'
   . exact hg
   . exact hQ (Im_mem h')
 . exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n&&&m=n)
include hn
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T&&&n) q (C n (Im n S'))) :
  Sol Z0 n (T&&&n) (q+1) (C n (Im n S)):= by
 obtain ⟨ha,hsub⟩:=h.sub
 refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
 rw [and_neg hn];exact Or.inl rfl
omit hn in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T&&&n) q (C n (Im n S'))) :
  Sol Z0 n (T&&&n) (q+1) (C n (Im n S)):= by
 obtain ⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
 rw [and_op];exact Or.inl rfl
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T&&&n) q (C n (Im n S'))) :
  Sol Z0 n (T&&&n) q (C n (Im n S)) :=
 hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a∨Cst n b)
  (hs : Sol Z0 n (T&&&n) q (C n (Im n S'))) : Sol Z0 n (T&&&n) q (C n (Im n S)) :=
 hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T&&&n≠0) (hT1 : T&&&n≠n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
  ∃ q,q+(S.filter (Cst n)).card ≤ k∧Sol Z0 n (T&&&n) q (C n (Im n S)):= by
 obtain ⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine ⟨0,?_,.done (Im_mem (by simp))⟩
  rw [Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx
  rintro (h | h);exacts [hT0 h,hT1 h]
 | @un k t a U hl ih =>
  have hu : Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  obtain ⟨q,hq,hs⟩:=ih (hu.min hl hm).2
  have h1 : (U.filter (Cst n)).card ≤ ((insert (a^^^m) U).filter (Cst n)).card :=
   Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  by_cases hc : Cst n a
  . refine ⟨q,?_,hu.kill hn hc hs⟩
    rw [Finset.filter_insert,ite_eq_left hc]
    have:=Finset.card_insert_le a (U.filter (Cst n));omega
  . refine ⟨q+1,?_,hu.im hn hs⟩
    rw [Finset.filter_insert,ite_eq_right hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  obtain ⟨q,hq,hs⟩:=ih (hu.min hl hm).2
  have hf : op d a b ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
   Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  have ca:=Finset.card_insert_le a (U.filter (Cst n))
  have cb:=Finset.card_insert_le b (U.filter (Cst n))
  by_cases hca : Cst n a
  . refine ⟨q,?_,hu.kill (Or.inl hca) hs⟩
    rw [Finset.filter_insert,ite_eq_left hca,Finset.filter_insert]
    by_cases hcb : Cst n b
    . rw [ite_eq_left hcb]
      rw [Finset.filter_insert,ite_eq_left (op_cst2 d hca hcb),Finset.card_insert_of_notMem (by simp [hf])] at hq
      have:=Finset.card_insert_le a (insert b (U.filter (Cst n)));omega
    . rw [ite_eq_right hcb];omega
  . rw [Finset.filter_insert,ite_eq_right hca,Finset.filter_insert]
    by_cases hcb : Cst n b
    . refine ⟨q,?_,hu.kill (Or.inr hcb) hs⟩
      rw [ite_eq_left hcb];omega
    . refine ⟨q+1,?_,hu.im hs⟩
      rw [ite_eq_right hcb];omega
end proj
section countProjection
variable {m T n : ℕ} (hn : n&&&m=n)
include hn
lemma Un.stepIm {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S')
  (hs : Steps n (T&&&n) q u (C n (Im n S'))) : Steps n (T&&&n) (q+1) (u+1) (C n (Im n S)):= by
 obtain ⟨ha,hsub⟩:=h.sub
 refine .un (Im_mem ha) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
 rw [and_neg hn];exact Or.inl rfl
omit hn in
lemma Bi.stepIm {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
  (hs : Steps n (T&&&n) q u (C n (Im n S'))) : Steps n (T&&&n) (q+1) u (C n (Im n S)):= by
 obtain ⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (Im_mem ha) (Im_mem hb) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
 rw [and_op];exact Or.inl rfl
lemma Un.stepKill {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a)
  (hs : Steps n (T&&&n) q u (C n (Im n S'))) : Steps n (T&&&n) q u (C n (Im n S)) :=
 hs.widen (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.stepKill {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a∨Cst n b)
  (hs : Steps n (T&&&n) q u (C n (Im n S'))) : Steps n (T&&&n) q u (C n (Im n S)) :=
 hs.widen (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.projectCount (hT0 : T&&&n≠0) (hT1 : T&&&n≠n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
  ∃ q u,u ≤ t∧q+(S.filter (Cst n)).card+t ≤ k+u∧Steps n (T&&&n) q u (C n (Im n S)):= by
 obtain ⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine ⟨0,0,le_rfl,?_,.done (Im_mem (by simp))⟩
  rw [Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx
  rintro (h | h);exacts [hT0 h,hT1 h]
 | @un k t a U hl ih =>
  have hu : Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  obtain ⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2
  have hf : a^^^m ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have h1 : (U.filter (Cst n)).card ≤ ((insert (a^^^m) U).filter (Cst n)).card :=
   Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  by_cases hc : Cst n a
  . refine ⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩
    rw [Finset.filter_insert,ite_eq_left ((Cst_neg hn).2 hc),Finset.card_insert_of_notMem (by simp [hf])] at hq
    rw [Finset.filter_insert,ite_eq_left hc]
    have:=Finset.card_insert_le a (U.filter (Cst n));omega
  . refine ⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩
    rw [Finset.filter_insert,ite_eq_right hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  obtain ⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2
  have hf : op d a b ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
   Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
  have ca:=Finset.card_insert_le a (U.filter (Cst n))
  have cb:=Finset.card_insert_le b (U.filter (Cst n))
  by_cases hca : Cst n a
  . refine ⟨q,u,hu',?_,hu.stepKill (Or.inl hca) hs⟩
    rw [Finset.filter_insert,ite_eq_left hca,Finset.filter_insert]
    by_cases hcb : Cst n b
    . rw [ite_eq_left hcb]
      rw [Finset.filter_insert,ite_eq_left (op_cst2 d hca hcb),Finset.card_insert_of_notMem (by simp [hf])] at hq
      have:=Finset.card_insert_le a (insert b (U.filter (Cst n)));omega
    . rw [ite_eq_right hcb];omega
  . rw [Finset.filter_insert,ite_eq_right hca,Finset.filter_insert]
    by_cases hcb : Cst n b
    . refine ⟨q,u,hu',?_,hu.stepKill (Or.inr hcb) hs⟩
      rw [ite_eq_left hcb];omega
    . refine ⟨q+1,u,hu',?_,hu.stepIm hs⟩
      rw [ite_eq_right hcb];omega
end countProjection
lemma Min.proper {m T k t : ℕ} (hT : T&&&m=T) (hT0 : T≠0) (hT1 : T≠m) {S : Finset ℕ} (hS : ∀ x∈S,x&&&m=x)
  (h : Min R m T k t S) : 0 ∉ S∧m ∉ S:= by
 obtain ⟨q,u,hu,hq,hs⟩:=h.projectCount (n:=m) (by simp) (by rwa [hT]) (by rwa [hT])
 have hi : Im m S=(S : Set ℕ):= by
  ext x;constructor
  . rintro ⟨y,hy,rfl⟩;have:=hS y hy;simp only;rw [this];exact hy
  . intro hx;exact ⟨x,hx,hS x hx⟩
 rw [hi,hT] at hs
 have key : ∀ x∈S,¬ Cst m x:= by
  intro x hx hc
  have : 0 < (S.filter (Cst m)).card:=Finset.card_pos.2 ⟨x,by simp [hx,hc]⟩
  exact h.2 q u hu (by omega) (by omega) hs
 exact ⟨fun h0=>key 0 h0 (Or.inl (by simp)),fun h1=>key m h1 (Or.inr (by simp))⟩
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
 bif d then xor (w.testBit i) (w.testBit (N+i)) else w.testBit i&&!w.testBit (N+i)
def pos' (t : ℕ) : Bool:=decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i=true) (m2 : m.testBit (N+i)=true)
 (t1 : T.testBit i=true) (t2 : T.testBit (N+i)=false)
include t1 t2 m1 m2
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w∈S,sepb N (pos' t) w i=true:= by
 induction h with
 | stop=>exact ⟨T,by simp,by simp [sepb,pos',t1,t2]⟩
 | @un k t a U _ ih =>
  obtain ⟨w,hw,hs⟩:=ih
  have weak : sepb N true w i=true:= by
   revert hs;cases pos' t<;>simp [sepb]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
  simp at hw
  rcases hw with rfl | hw
  . refine ⟨a,by simp,?_⟩
    revert weak;simp [sepb,pos',m1,m2]
  . exact ⟨w,by simp [hw],by simpa [pos'] using weak⟩
 | @bi k t d a b U _ _ _ ih =>
  obtain ⟨w,hw,hs⟩:=ih
  simp at hw
  rcases hw with rfl | hw
  . by_cases ha : sepb N (pos' t) a i=true
    . exact ⟨a,by simp,ha⟩
    . refine ⟨b,by simp,?_⟩
      revert hs ha
      unfold sepb;simp only [op_bit]
      cases pos' t<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
  . exact ⟨w,by simp [hw],hs⟩
end cov
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
 sepb N e a i=true∧∀ c∈S,c≠a -> sepb N e c i=false
lemma sepb_weak {N w i : ℕ} (e : Bool) (h : sepb N e w i=true) : sepb N true w i=true:= by
 revert h;cases e<;>simp [sepb]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
section rect
variable {N m T : ℕ}
def Lg (N m T i : ℕ) : Prop:=m.testBit i=true∧m.testBit (N+i)=true∧T.testBit i=true∧T.testBit (N+i)=false
lemma bi_uq {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e=true∨e=pos' t) (hl : Live R m T k t (insert (op d a b) U))
  (ha : a ∉ U) (hb : b ∉ U) (hi : Lg N m T i)
  (hc : c∈insert a (insert b U)) (h : Uq N e (insert a (insert b U)) c i) :
  Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:= by
 obtain ⟨w,hw,hs⟩:=hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
 have hs : sepb N e w i=true:= by
  rcases he with rfl | rfl
  . exact sepb_weak _ hs
  . exact hs
 by_cases hcc : c=a∨c=b
 . rw [ite_eq_left hcc]
   have hU : ∀ x∈U,sepb N e x i=false:= by
    intro x hx
    refine h.2 x (by simp [hx]) ?_
    rintro rfl
    rcases hcc with rfl | rfl;exacts [ha hx,hb hx]
   simp at hw
   rcases hw with rfl | hw
   . refine ⟨hs,fun x hx hne=>?_⟩
     simp at hx;exact hU x (hx.resolve_left hne)
   . rw [hU w hw] at hs;simp at hs
 . rw [ite_eq_right hcc]
   push Not at hcc
   refine ⟨h.1,fun x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl | hx
   . have h1:=h.2 a (by simp) (Ne.symm hcc.1)
     have h2:=h.2 b (by simp) (Ne.symm hcc.2)
     revert h1 h2;unfold sepb;simp only [op_bit]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
   . exact h.2 x (by simp [hx]) hne
lemma un_uq {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (ha : a ∉ U)
  (hc : c∈insert a U) (h : Uq N true (insert a U) c i) :
  Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:= by
 have hn : sepb N true (a^^^m) i=sepb N true a i:= by simp [sepb,hi.1,hi.2.1]
 by_cases hcc : c=a
 . rw [ite_eq_left hcc];subst hcc
   refine ⟨by rw [hn];exact h.1,fun x hx hne=>?_⟩
   simp at hx
   exact h.2 x (by simp [hx.resolve_left hne]) (fun e=>ha (e▸hx.resolve_left hne))
 . rw [ite_eq_right hcc]
   refine ⟨h.1,fun x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl | hx
   . rw [hn];exact h.2 a (by simp) (Ne.symm hcc)
   . exact h.2 x (by simp [hx]) hne
lemma phi_mem {x y g c : ℕ} {U : Finset ℕ} (hc : c∈insert x (insert y U)) :
  (if c=x∨c=y then g else c)∈insert g U:= by
 split_ifs with h
 . simp
 . simp only [Finset.mem_insert] at hc ⊢;tauto
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a∈insert x (insert y U)) (hb : b∈insert x (insert y U))
  (hab : a≠b) (h : ¬ ((a=x∨a=y)∧(b=x∨b=y))) :
  (if a=x∨a=y then g else a)≠(if b=x∨b=y then g else b):= by
 simp only [Finset.mem_insert] at ha hb
 split_ifs with p q q
 . exact absurd ⟨p,q⟩ h
 . rintro rfl;tauto
 . rintro rfl;tauto
 . exact hab
lemma bi_tight {a b k t : ℕ} {d : Bool} {U : Finset ℕ} (hab : a≠b) (hal : Al R d a b) (hl : Live R m T k t (insert (op d a b) U))
  (hm : NSh m T (k+1) t (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
  (hc : (insert a (insert b U)).card+t=k+2) :
  a ∉ U∧b ∉ U∧op d a b ∉ U∧(insert (op d a b) U).card+t=k+1∧Min R m T k t (insert (op d a b) U):= by
 have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
 have hf : op d a b ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp [h]))
 have hmin:=hu.min hl hm
 have hs:=hmin.size.1
 rw [Finset.card_insert_of_notMem hf] at hs ⊢
 have h1:=Finset.card_insert_le a (insert b U)
 have h2:=Finset.card_insert_le b U
 have ha : a ∉ insert b U:=fun h=>by rw [Finset.insert_eq_of_mem h] at hc;omega
 have hb : b ∉ U:=fun h=>by rw [Finset.insert_eq_of_mem h] at hc h1;omega
 exact ⟨fun h=>ha (by simp [h]),hb,hf,by omega,hmin⟩
lemma un_tight {a k t : ℕ} {U : Finset ℕ} (hl : Live R m T k t (insert (a^^^m) U))
  (hm : NSh m T (k+1) (t+1) (C m ((insert a U : Finset ℕ) : Set ℕ)))
  (hc : (insert a U).card+(t+1)=k+2) :
  a ∉ U∧a^^^m ∉ U∧(insert (a^^^m) U).card+t=k+1∧Min R m T k t (insert (a^^^m) U):= by
 have hu : Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
 have hf : a^^^m ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp [h]))
 have hmin:=hu.min hl hm
 have hs:=hmin.size.1
 rw [Finset.card_insert_of_notMem hf] at hs ⊢
 have h1:=Finset.card_insert_le a U
 have ha : a ∉ U:=fun h=>by rw [Finset.insert_eq_of_mem h] at hc;omega
 exact ⟨ha,hf,by omega,hmin⟩
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : NSh m T k 0 (C m (S : Set ℕ)))
  (hc : S.card=k+1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
  ∀ {a b : ℕ},a∈S -> b∈S -> a≠b →
  (∀ w∈S,w.testBit i1=w.testBit i2) -> (∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) →
  Uq N false S a i1 -> Uq N false S b i2 -> Uq N false S a j1 -> Uq N false S b j2 -> False:= by
 generalize ht : 0=t at hl
 induction hl with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | un=>omega
 | @bi k t d x y U hxy hal hl ih =>
  subst ht
  intro a b ha hb hab r1 r2 u1 u2 u3 u4
  obtain ⟨hx,hy,hg,hc',hmin⟩:=bi_tight hxy hal hl hm (by simpa using hc)
  have tr : ∀ {c i},Lg N m T i -> c∈insert x (insert y U) -> Uq N false (insert x (insert y U)) c i →
    Uq N false (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   fun hi hc h=>bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hc h
  by_cases hab' : (a=x∨a=y)∧(b=x∨b=y)
  . have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4
    rw [ite_eq_left hab'.1] at v1 v3;rw [ite_eq_left hab'.2] at v2 v4
    have hop : op d x y=op d a b:= by
     rcases hab' with ⟨rfl | rfl,rfl | rfl⟩
     . exact absurd rfl hab
     . rfl
     . exact op_comm _ _ _
     . exact absurd rfl hab
    rw [hop] at v1 v2 v3 v4
    have e1:=r1 b hb;have e2:=r2 b hb
    have n1:=u1.2 b hb (Ne.symm hab);have n3:=u3.2 b hb (Ne.symm hab)
    have s1:=v1.1;have s3:=v3.1;have s2:=u2.1;have s4:=u4.1
    revert e1 e2 n1 n3 s1 s3 s2 s4
    unfold sepb;simp only [op_bit]
    cases d<;>simp<;>grind
  . refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    . exact phi_mem ha
    . exact phi_mem hb
    . exact phi_ne hg ha hb hab hab'
    . intro w hw;simp at hw
      rcases hw with rfl | hw
      . simp only [op_bit,r1 x (by simp),r1 y (by simp)]
      . exact r1 w (by simp [hw])
    . intro w hw;simp at hw
      rcases hw with rfl | hw
      . simp only [op_bit,r2 x (by simp),r2 y (by simp)]
      . exact r2 w (by simp [hw])
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : NSh m T k t (C m (S : Set ℕ)))
  (hc : S.card+t=k+1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
  ∀ {a : ℕ},a∈S -> Uq N true S a i -> Uq N true S a j -> a.testBit i=a.testBit j:= by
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
  have:=ih hmin.2 hc' (phi_mem ha) v1 v2
  split_ifs at this v1 v2 with h
  . obtain ⟨b,hb,hab,hop⟩ : ∃ b∈insert x (insert y U),b≠a∧op d x y=op d a b:= by
     rcases h with rfl | rfl
     . exact ⟨y,by simp,Ne.symm hxy,rfl⟩
     . exact ⟨x,by simp,hxy,op_comm _ _ _⟩
    rw [hop] at this v1 v2
    have n1:=u1.2 b hb hab;have n2:=u2.2 b hb hab
    have s1:=v1.1;have s2:=v2.1;have p1:=u1.1;have p2:=u2.1
    revert this n1 n2 s1 s2 p1 p2
    unfold sepb;simp only [op_bit]
    cases d<;>simp<;>grind
  . exact this
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : NSh m T k t (C m (S : Set ℕ)))
  (hc : S.card+t=k+1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
  ∀ {a b : ℕ},a∈S -> b∈S -> a≠b →
  (∀ w∈S,w.testBit i1=w.testBit i2) -> (∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) →
  Uq N true S a i1 -> Uq N true S b i2 -> Uq N true S a j1 -> Uq N true S b j2 -> False:= by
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
    . intro e;simp at hb;rw [← e] at hb;rcases hb with h | h
      . exact q (by rw [← e,h])
      . exact hg h
    . intro e;simp at ha;rw [e] at ha;rcases ha with h | h
      . exact p (by rw [e,h])
      . exact hg h
    . exact hab
  . intro w hw;simp at hw
    rcases hw with rfl | hw
    . simp [r1 x (by simp),h1.1,h2.1]
    . exact r1 w (by simp [hw])
  . intro w hw;simp at hw
    rcases hw with rfl | hw
    . simp [r2 x (by simp),h3.2.1,h4.2.1]
    . exact r2 w (by simp [hw])
 | @bi k t d x y U hxy hal hl ih =>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4
  obtain ⟨hx,hy,hg,hc',hmin⟩:=bi_tight hxy hal hl hm (by omega)
  have tr : ∀ {c i},Lg N m T i -> c∈insert x (insert y U) -> Uq N true (insert x (insert y U)) c i →
    Uq N true (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   fun hi hc h=>bi_uq (Or.inl rfl) hl hx hy hi hc h
  by_cases hab' : (a=x∨a=y)∧(b=x∨b=y)
  . have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4
    rw [ite_eq_left hab'.1] at v1 v3;rw [ite_eq_left hab'.2] at v2 v4
    have hpol:=polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
    have hop : op d x y=op d a b:= by
     rcases hab' with ⟨rfl | rfl,rfl | rfl⟩
     . exact absurd rfl hab
     . rfl
     . exact op_comm _ _ _
     . exact absurd rfl hab
    rw [hop] at v1 v2 v3 v4 hpol
    have e1:=r1 a ha;have e2:=r2 a ha;have e1b:=r1 b hb;have e2b:=r2 b hb
    have n1:=u1.2 b hb (Ne.symm hab);have n3:=u3.2 b hb (Ne.symm hab)
    have n2:=u2.2 a ha hab;have n4:=u4.2 a ha hab
    have s1:=v1.1;have s3:=v3.1;have s2:=v2.1;have s4:=v4.1
    have p1:=u1.1;have p2:=u2.1;have p3:=u3.1;have p4:=u4.1
    revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
    unfold sepb;simp only [op_bit]
    cases d<;>simp<;>grind
  . refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    . exact phi_mem ha
    . exact phi_mem hb
    . exact phi_ne hg ha hb hab hab'
    . intro w hw;simp at hw
      rcases hw with rfl | hw
      . simp only [op_bit,r1 x (by simp),r1 y (by simp)]
      . exact r1 w (by simp [hw])
    . intro w hw;simp at hw
      rcases hw with rfl | hw
      . simp only [op_bit,r2 x (by simp),r2 y (by simp)]
      . exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T : ℕ}
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop:=∃ i1 i2 j1 j2,Lg N m T i1∧Lg N m T i2∧Lg N m T j1∧Lg N m T j2 ∧
 (∀ w∈S,w.testBit i1=w.testBit i2)∧(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧
 Uq N e S a i1∧Uq N e S b i2∧Uq N e S a j1∧Uq N e S b j2∧a.testBit i1=a.testBit j1∧b.testBit i2=b.testBit j2
lemma Ht.symm {e : Bool} {S : Finset ℕ} {a b : ℕ} (h : Ht N m T e S a b) : Ht N m T e S b a:= by
 obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 exact ⟨i2,i1,j2,j1,l2,l1,l4,l3,fun w hw=>(r1 w hw).symm,fun w hw=>(r2 w hw).symm,u2,u1,u4,u3,p2,p1⟩
lemma bi_uq2 {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e=true∨e=pos' t) (hl : Live R m T k t (insert (op d a b) U))
  (hi : Lg N m T i) (hc : c∈insert a (insert b U)) (h1 : c=a -> a ∉ U) (h2 : c=b -> b ∉ U)
  (h : Uq N e (insert a (insert b U)) c i) :
  Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:= by
 obtain ⟨w,hw,hs⟩:=hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
 have hs : sepb N e w i=true:= by
  rcases he with rfl | rfl
  . exact sepb_weak _ hs
  . exact hs
 by_cases hcc : c=a∨c=b
 . rw [ite_eq_left hcc]
   have hcU : c ∉ U:= by
    rcases hcc with rfl | rfl;exacts [h1 rfl,h2 rfl]
   have hU : ∀ x∈U,sepb N e x i=false:= by
    intro x hx
    refine h.2 x (by simp [hx]) ?_
    rintro rfl;exact hcU hx
   simp at hw
   rcases hw with rfl | hw
   . refine ⟨hs,fun x hx hne=>?_⟩
     simp at hx;exact hU x (hx.resolve_left hne)
   . rw [hU w hw] at hs;simp at hs
 . rw [ite_eq_right hcc]
   push Not at hcc
   refine ⟨h.1,fun x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl | hx
   . have h1:=h.2 a (by simp) (Ne.symm hcc.1)
     have h2:=h.2 b (by simp) (Ne.symm hcc.2)
     revert h1 h2;unfold sepb;simp only [op_bit]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
   . exact h.2 x (by simp [hx]) hne
lemma pol_op {a b i : ℕ} {d e : Bool} (ha : sepb N e a i=true) (hb : sepb N e b i=false) (ho : sepb N e (op d a b) i=true) :
  (op d a b).testBit i=a.testBit i:= by
 revert ha hb ho;unfold sepb;simp only [op_bit]
 cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
  cases b.testBit (N+i)<;>simp
lemma pol_phi {a b c i : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a≠b) (h : Uq N e (insert a (insert b U)) c i)
  (hu : Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i) :
  (if c=a∨c=b then op d a b else c).testBit i=c.testBit i:= by
 by_cases hcc : c=a∨c=b
 . rw [ite_eq_left hcc] at hu ⊢
   rcases hcc with rfl | rfl
   . exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
   . rw [op_comm] at hu ⊢
     exact pol_op h.1 (h.2 a (by simp) hab) hu.1
 . rw [ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2 : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a≠b) (he : e=true∨e=pos' t) (hl : Live R m T k t (insert (op d a b) U))
  (hc1 : c1∈insert a (insert b U)) (hc2 : c2∈insert a (insert b U))
  (h1 : c1=a -> a ∉ U) (h1' : c1=b -> b ∉ U) (h2 : c2=a -> a ∉ U) (h2' : c2=b -> b ∉ U)
  (h : Ht N m T e (insert a (insert b U)) c1 c2) :
  Ht N m T e (insert (op d a b) U) (if c1=a∨c1=b then op d a b else c1) (if c2=a∨c2=b then op d a b else c2):= by
 obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have v1:=bi_uq2 he hl l1 hc1 h1 h1' u1
 have v2:=bi_uq2 he hl l2 hc2 h2 h2' u2
 have v3:=bi_uq2 he hl l3 hc1 h1 h1' u3
 have v4:=bi_uq2 he hl l4 hc2 h2 h2' u4
 refine ⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,v1,v2,v3,v4,?_,?_⟩
 . intro w hw;simp at hw
   rcases hw with rfl | hw
   . simp only [op_bit,r1 a (by simp),r1 b (by simp)]
   . exact r1 w (by simp [hw])
 . intro w hw;simp at hw
   rcases hw with rfl | hw
   . simp only [op_bit,r2 a (by simp),r2 b (by simp)]
   . exact r2 w (by simp [hw])
 . rw [pol_phi hab u1 v1,pol_phi hab u3 v3,p1]
 . rw [pol_phi hab u2 v2,pol_phi hab u4 v4,p2]
lemma ht_merge {a b k t : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a≠b) (he : e=true∨e=pos' t) (hl : Live R m T k t (insert (op d a b) U))
  (ha : a ∉ U) (hb : b ∉ U) (h : Ht N m T e (insert a (insert b U)) a b) : False:= by
 obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have v1:=(bi_uq2 he hl l1 (by simp) (fun _=>ha) (fun _=>hb) u1).1
 have v2:=(bi_uq2 he hl l2 (by simp) (fun _=>ha) (fun _=>hb) u2).1
 have v3:=(bi_uq2 he hl l3 (by simp) (fun _=>ha) (fun _=>hb) u3).1
 have v4:=(bi_uq2 he hl l4 (by simp) (fun _=>ha) (fun _=>hb) u4).1
 simp only [true_or,or_true,if_true] at v1 v2 v3 v4
 have e1:=r1 a (by simp);have e2:=r2 a (by simp);have e1b:=r1 b (by simp);have e2b:=r2 b (by simp)
 have n1:=u1.2 b (by simp) (Ne.symm hab);have n3:=u3.2 b (by simp) (Ne.symm hab)
 have n2:=u2.2 a (by simp) hab;have n4:=u4.2 a (by simp) hab
 have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1
 revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
 unfold sepb;simp only [op_bit]
 cases e<;>cases d<;>simp<;>grind
lemma un_uq2 {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (h1 : c=a -> a ∉ U) (hc : c∈insert a U) (h : Uq N true (insert a U) c i) :
  Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:= by
 by_cases hca : c=a
 . exact un_uq hi (h1 hca) hc h
 . rw [ite_eq_right hca]
   have hn : sepb N true (a^^^m) i=sepb N true a i:= by simp [sepb,hi.1,hi.2.1]
   refine ⟨h.1,fun x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl | hx
   . rw [hn];exact h.2 a (by simp) (Ne.symm hca)
   . exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2 : ℕ} {U : Finset ℕ} (hc1 : c1∈insert a U) (hc2 : c2∈insert a U) (h1 : c1=a -> a ∉ U) (h2 : c2=a -> a ∉ U)
  (h : Ht N m T true (insert a U) c1 c2) :
  Ht N m T true (insert (a^^^m) U) (if c1=a then a^^^m else c1) (if c2=a then a^^^m else c2):= by
 obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have pp : ∀ {c i j : ℕ},m.testBit i=true -> m.testBit j=true -> c.testBit i=c.testBit j →
   (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:= by
  intro c i j m1 m2 p
  split_ifs with h
  . subst h;simp [m1,m2,p]
  . exact p
 refine ⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,un_uq2 l1 h1 hc1 u1,un_uq2 l2 h2 hc2 u2,un_uq2 l3 h1 hc1 u3,un_uq2 l4 h2 hc2 u4,
  pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 . intro w hw;simp at hw
   rcases hw with rfl | hw
   . simp [r1 a (by simp),l1.1,l2.1]
   . exact r1 w (by simp [hw])
 . intro w hw;simp at hw
   rcases hw with rfl | hw
   . simp [r2 a (by simp),l3.2.1,l4.2.1]
   . exact r2 w (by simp [hw])
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : NSh m T k t (C m (S : Set ℕ)))
  (he : e=true∨t=0) :
  ∃ (x : ℕ) (f : ℕ -> ℕ),S.card+t+x=k+1∧(∀ a∈S,f a ≤ x)∧∀ a∈S,∀ b∈S,a≠b -> Ht N m T e S a b -> f a≠f b:= by
 induction hl with
 | stop =>
  refine ⟨0,fun _=>0,by simp,by simp,?_⟩
  intro a ha b hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U hl ih =>
  have he1 : e=true:=he.resolve_right (by omega)
  subst he1
  have hu : Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  have hf : a^^^m ∉ U:=fun h=>hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin:=hu.min hl hm
  obtain ⟨x,f,hx,hfx,hc⟩:=ih hmin.2 (Or.inl rfl)
  rw [Finset.card_insert_of_notMem hf] at hx
  have sm : ∀ {i1 i2 : ℕ},m.testBit i1=true -> m.testBit i2=true -> (∀ w∈insert a U,w.testBit i1=w.testBit i2) →
    ∀ w∈insert (a^^^m) U,w.testBit i1=w.testBit i2:= by
   intro i1 i2 m1 m2 r w hw
   simp at hw
   rcases hw with rfl | hw
   . simp [r a (by simp),m1,m2]
   . exact r w (by simp [hw])
  by_cases ha : a∈U
  . have eS : insert a U=U:=Finset.insert_eq_of_mem ha
    refine ⟨x+1,fun c=>if c=a then x+1 else f c,by rw [eS];omega,?_,?_⟩
    . intro c hcS
      rw [eS] at hcS
      by_cases hca : c=a
      . simp [hca]
      . simp only [hca,if_false]
        have:=hfx c (by simp [hcS]);omega
    . intro c1 h1 c2 h2 h12 hh
      rw [eS] at h1 h2
      by_cases q1 : c1=a
      . have q2 : c2≠a:=fun e=>h12 (q1.trans e.symm)
        have:=hfx c2 (by simp [h2])
        simp only [q1,q2,if_true,if_false];omega
      . by_cases q2 : c2=a
        . have:=hfx c1 (by simp [h1])
          simp only [q1,q2,if_true,if_false];omega
        . simp only [q1,q2,if_false]
          refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
          obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hh
          have tr : ∀ {c i : ℕ},c≠a -> Lg N m T i -> Uq N true (insert a U) c i -> Uq N true (insert (a^^^m) U) c i:= by
           intro c i hca hi h
           refine ⟨h.1,fun y hy hne=>?_⟩
           simp at hy
           rcases hy with rfl | hy
           . have hn : sepb N true (a^^^m) i=sepb N true a i:= by simp [sepb,hi.1,hi.2.1]
             rw [hn];exact h.2 a (by simp) (Ne.symm hca)
           . exact h.2 y (by simp [hy]) hne
          exact ⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,tr q1 l1 u1,tr q2 l2 u2,tr q1 l3 u3,tr q2 l4 u4,p1,p2⟩
  . rw [Finset.card_insert_of_notMem ha]
    have mem : ∀ {c : ℕ},c∈insert a U -> (if c=a then a^^^m else c)∈insert (a^^^m) U:= by
     intro c hcS;split_ifs with h<;>simp at hcS ⊢;tauto
    refine ⟨x,fun c=>f (if c=a then a^^^m else c),by omega,fun c hcS=>hfx _ (mem hcS),?_⟩
    intro c1 h1 c2 h2 h12 hh
    refine hc _ (mem h1) _ (mem h2) ?_ ?_
    . split_ifs with p q q
      . exact absurd (p.trans q.symm) h12
      . intro e;simp at h2;rw [← e] at h2;rcases h2 with h | h
        . exact q (by rw [← e,h])
        . exact hf h
      . intro e;simp at h1;rw [e] at h1;rcases h1 with h | h
        . exact p (by rw [e,h])
        . exact hf h
      . exact h12
    . obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hh
      have pp : ∀ {c i j : ℕ},m.testBit i=true -> m.testBit j=true -> c.testBit i=c.testBit j →
        (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:= by
       intro c i j m1 m2 p
       split_ifs with h
       . subst h;simp [m1,m2,p]
       . exact p
      exact ⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,un_uq l1 ha h1 u1,un_uq l2 ha h2 u2,un_uq l3 ha h1 u3,un_uq l4 ha h2 u4,
       pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 | @bi k t d a b U hab hal hl ih =>
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  have hfS : op d a b ∉ insert a (insert b U):=fun h=>hu.fresh hl hm (sub_C _ _ (by simpa using h))
  have hf : op d a b ∉ U:=fun h=>hfS (by simp [h])
  have hmin:=hu.min hl hm
  have he2 : e=true∨e=pos' t:= by
   rcases he with h | h
   . exact Or.inl h
   . subst h;cases e<;>simp [pos']
  obtain ⟨x,f,hx,hfx,hc⟩:=ih hmin.2 he
  rw [Finset.card_insert_of_notMem hf] at hx
  have mem : ∀ {c : ℕ},c∈insert a (insert b U) -> (if c=a∨c=b then op d a b else c)∈insert (op d a b) U:=fun h=>phi_mem h
  by_cases ha : a∈U
  . by_cases hb : b∈U
    . have eS : insert a (insert b U)=U:= by rw [Finset.insert_eq_of_mem hb,Finset.insert_eq_of_mem ha]
      refine ⟨x+2,fun c=>if c=a then x+2 else if c=b then x+1 else f c,by rw [eS];omega,?_,?_⟩
      . intro c hcS
        rw [eS] at hcS
        have:=hfx c (by simp [hcS])
        dsimp only;split_ifs<;>omega
      . intro c1 h1 c2 h2 h12 hh
        have k1:=h1;have k2:=h2
        rw [eS] at h1 h2
        have f1:=hfx c1 (by simp [h1]);have f2:=hfx c2 (by simp [h2])
        by_cases q1 : c1=a
        . have q2 : c2≠a:=fun e=>h12 (q1.trans e.symm)
          simp only [q1,q2,if_true,if_false];split_ifs<;>omega
        . by_cases q2 : c2=a
          . simp only [q1,q2,if_true,if_false];split_ifs<;>omega
          . by_cases q3 : c1=b
            . have q4 : c2≠b:=fun e=>h12 (q3.trans e.symm)
              simp only [q1,q2,q3,q4,if_true,if_false];rw [if_neg (Ne.symm hab)];omega
            . by_cases q4 : c2=b
              . simp only [q1,q2,q3,q4,if_true,if_false];rw [if_neg (Ne.symm hab)];omega
              . simp only [q1,q2,q3,q4,if_false]
                have:=ht_bi hab he2 hl k1 k2 (fun e=>absurd e q1) (fun e=>absurd e q3) (fun e=>absurd e q2) (fun e=>absurd e q4) hh
                simp only [q1,q2,q3,q4,or_self,if_false] at this
                exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
    . have eS : insert a (insert b U)=insert b U:=Finset.insert_eq_of_mem (by simp [ha])
      refine ⟨x+1,fun c=>if c=a then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      . rw [eS,Finset.card_insert_of_notMem hb];omega
      . intro c hcS
        have:=hfx _ (mem hcS)
        dsimp only;by_cases hca : c=a
        . simp [hca]
        . simp only [hca,if_false,false_or] at this ⊢;omega
      . intro c1 h1 c2 h2 h12 hh
        have f1:=hfx _ (mem h1);have f2:=hfx _ (mem h2)
        by_cases q1 : c1=a
        . have q2 : c2≠a:=fun e=>h12 (q1.trans e.symm)
          simp only [q1,q2,if_true,if_false,false_or] at f2 ⊢;omega
        . by_cases q2 : c2=a
          . simp only [q1,q2,if_true,if_false,false_or] at f1 ⊢;omega
          . have:=ht_bi hab he2 hl h1 h2 (fun e=>absurd e q1) (fun _=>hb) (fun e=>absurd e q2) (fun _=>hb) hh
            simp only [q1,q2,if_false,false_or] at this f1 f2 ⊢
            refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
            have h1' : c1=b∨c1∈U:= by simp at h1;tauto
            have h2' : c2=b∨c2∈U:= by simp at h2;tauto
            split_ifs with p q q
            . exact absurd (p.trans q.symm) h12
            . intro e;exact hf (e▸h2'.resolve_left q)
            . intro e;exact hf (e▸h1'.resolve_left p)
            . exact h12
  . by_cases hb : b∈U
    . have eS : insert a (insert b U)=insert a U:= by rw [Finset.insert_eq_of_mem hb]
      refine ⟨x+1,fun c=>if c=b then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      . rw [eS,Finset.card_insert_of_notMem ha];omega
      . intro c hcS
        have:=hfx _ (mem hcS)
        dsimp only;by_cases hca : c=b
        . simp [hca]
        . simp only [hca,if_false,or_false] at this ⊢;omega
      . intro c1 h1 c2 h2 h12 hh
        have f1:=hfx _ (mem h1);have f2:=hfx _ (mem h2)
        by_cases q1 : c1=b
        . have q2 : c2≠b:=fun e=>h12 (q1.trans e.symm)
          simp only [q1,q2,if_true,if_false,or_false] at f2 ⊢;omega
        . by_cases q2 : c2=b
          . simp only [q1,q2,if_true,if_false,or_false] at f1 ⊢;omega
          . have:=ht_bi hab he2 hl h1 h2 (fun _=>ha) (fun e=>absurd e q1) (fun _=>ha) (fun e=>absurd e q2) hh
            simp only [q1,q2,if_false,or_false] at this f1 f2 ⊢
            refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
            have h1' : c1=a∨c1∈U:= by simp at h1;tauto
            have h2' : c2=a∨c2∈U:= by simp at h2;tauto
            split_ifs with p q q
            . exact absurd (p.trans q.symm) h12
            . intro e;exact hf (e▸h2'.resolve_left q)
            . intro e;exact hf (e▸h1'.resolve_left p)
            . exact h12
    . refine ⟨x,fun c=>f (if c=a∨c=b then op d a b else c),?_,fun c hcS=>hfx _ (mem hcS),?_⟩
      . rw [Finset.card_insert_of_notMem (by simp [hab,ha]),Finset.card_insert_of_notMem hb];omega
      . intro c1 h1 c2 h2 h12 hh
        by_cases hab' : (c1=a∨c1=b)∧(c2=a∨c2=b)
        . exfalso
          have : Ht N m T e (insert a (insert b U)) a b:= by
           rcases hab' with ⟨rfl | rfl,rfl | rfl⟩
           . exact absurd rfl h12
           . exact hh
           . exact hh.symm
           . exact absurd rfl h12
          exact ht_merge hab he2 hl ha hb this
        . exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
           (ht_bi hab he2 hl h1 h2 (fun _=>ha) (fun _=>hb) (fun _=>ha) (fun _=>hb) hh)
end chrom
structure W where
 s : Nat
 a : Nat
 b : Nat
 c : Nat
 r : Nat
 p : Nat
 q : Nat
 sp0 : Nat
 spN : Nat
structure X where
 w : W
 s : Nat
 p : Nat
 q : Nat
 u : Nat
structure Cm where
 a : List Nat
 b : List Nat
def NN : Nat:=0x1af
def AA : Nat:=0x3ffdffefffafff7ffd6dffdffefffadfff6dbbbffaebff7ff76d6fffb57ffdfff6fffadbfff5fff6fffb7ffedfff0000000000000000
def HX : Nat:=0x80089290004a80020009000524000a00090004800120000000000000000000
def HY : Nat:=0x400200100050008002920020010005200092444005140000000000000000000000000000000000000000000000000000000000000000
noncomputable section core
def mkWC (l s a b c r : Nat) : W :=
 (fun p=>(fun q=>(fun pq=>⟨s,a,b,c,r,p,q,Nat.xor p pq,Nat.xor q pq⟩) (Nat.land p q)) (Nat.land (Nat.shiftRight s NN) l)) (Nat.land s l)
def spW (d : Bool) (w : W) : Nat:=Bool.rec (motive:=fun _=>Nat) w.sp0 (Nat.lor w.sp0 w.spN) d
def tGW (d : Bool) (v : List W) : Nat -> Nat -> Nat :=
 List.rec (motive:=fun _=>Nat -> Nat -> Nat) (fun _ b=>b)
  (fun w _ ih a b=>(fun u=>ih (Nat.lor a u) (Nat.lor b (Nat.land a u))) (spW d w)) v
def wW0 (d : Bool) (l : Nat) (v : List W) : Nat:=Nat.xor l (tGW d v 0 0)
def st (n : Nat) (f : Nat -> Bool) : Bool:=f n
def sp (d : Bool) (l s : Nat) : Nat :=
 Bool.rec (motive:=fun _=>Nat) ((fun x=>Nat.xor x (Nat.land x (Nat.shiftRight s NN))) (Nat.land s l))
  (Nat.land (Nat.xor s (Nat.shiftRight s NN)) l) d
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ ih=>Nat.lor (sp d l w.s) ih) v
def tGo (d : Bool) (l : Nat) (v : List W) : Nat -> Nat -> Nat :=
 List.rec (motive:=fun _=>Nat -> Nat -> Nat) (fun _ b=>b)
  (fun w _ ih a b=>(fun u=>ih (Nat.lor a u) (Nat.lor b (Nat.land a u))) (sp d l w.s)) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat:=tGo d l v 0 0
def hit (f e : Nat) : Bool:=Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) true false (Nat.beq (Nat.land (Nat.land f e) HY) 0)) false (Nat.beq (Nat.land (Nat.land f HX) e) 0)
def hits (f : Nat) (m : List Nat) : Bool:=(List.rec (motive:=fun _=>Bool) (false) (fun e _ ih=>(Bool.rec (motive:=fun _=>Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat:=Nat.add (Nat.land (sp d l w.s) o) AA
def flag2 (d : Bool) (l o : Nat) (w : W) : Nat :=
 (fun u=>Bool.rec (motive:=fun _=>Nat) (Nat.add u AA)
  (Bool.rec (motive:=fun _=>Nat) (Nat.add u AA) (flag true l o w) (Nat.beq u 0)) d) (Nat.land (sp false l w.s) o)
def app (x y : List Nat) : List Nat:=List.rec (motive:=fun _=>List Nat) y (fun e _ ih=>e :: ih) x
def anyE (m : List Nat) : Bool:=List.rec (motive:=fun _=>Bool) false (fun f t ih=>Bool.rec (motive:=fun _=>Bool) ih true (hits f t)) m
def fhit (f : Nat) (m : List Nat) : List Nat :=
 List.rec (motive:=fun _=>List Nat) [] (fun e _ ih=>Bool.rec (motive:=fun _=>List Nat) ih (e :: ih) (hit f e)) m
def clq3 (m : List Nat) : Bool :=
 List.rec (motive:=fun _=>Bool) false (fun f t ih =>
  List.rec (motive:=fun _=>Bool) false (fun _ t1 _ =>
   List.rec (motive:=fun _=>Bool) false (fun _ _ _=>Bool.rec (motive:=fun _=>Bool) ih true (anyE (fhit f t))) t1) t) m
def clq4 (m : List Nat) : Bool :=
 List.rec (motive:=fun _=>Bool) false (fun f t ih =>
  List.rec (motive:=fun _=>Bool) false (fun _ t1 _ =>
   List.rec (motive:=fun _=>Bool) false (fun _ t2 _ =>
    List.rec (motive:=fun _=>Bool) false (fun _ _ _=>Bool.rec (motive:=fun _=>Bool) ih true (clq3 (fhit f t))) t2) t1) t) m
def clq5 (m : List Nat) : Bool :=
 List.rec (motive:=fun _=>Bool) false (fun f t ih =>
  List.rec (motive:=fun _=>Bool) false (fun _ t1 _ =>
   List.rec (motive:=fun _=>Bool) false (fun _ t2 _ =>
    List.rec (motive:=fun _=>Bool) false (fun _ t3 _ =>
     List.rec (motive:=fun _=>Bool) false (fun _ _ _=>Bool.rec (motive:=fun _=>Bool) ih true (clq4 (fhit f t))) t3) t2) t1) t) m
def clq6 (m : List Nat) : Bool :=
 List.rec (motive:=fun _=>Bool) false (fun f t ih =>
  List.rec (motive:=fun _=>Bool) false (fun _ t1 _ =>
   List.rec (motive:=fun _=>Bool) false (fun _ t2 _ =>
    List.rec (motive:=fun _=>Bool) false (fun _ t3 _ =>
     List.rec (motive:=fun _=>Bool) false (fun _ t4 _ =>
      List.rec (motive:=fun _=>Bool) false (fun _ _ _=>Bool.rec (motive:=fun _=>Bool) ih true (clq5 (fhit f t))) t4) t3) t2) t1) t) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
 List.rec (motive:=fun _=>List Nat) [] (fun e t ih=>Bool.rec (motive:=fun _=>List Nat) (e :: ih) t (hit f e)) m
def iN0 (xs : List Nat) : Bool:=List.rec (motive:=fun _=>Bool) true (fun _ _ _=>false) xs
def iL1 (xs : List Nat) : Bool:=List.rec (motive:=fun _=>Bool) true (fun _ t _=>iN0 t) xs
def iL2 (xs : List Nat) : Bool:=List.rec (motive:=fun _=>Bool) true (fun _ t _=>iL1 t) xs
def sNG (cs : List Cm) : Bool -> Bool :=
 List.rec (motive:=fun _=>Bool -> Bool) (fun _=>true)
  (fun c _ ih s=>Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (ih true) (iL1 c.b)) (ih true) (iL1 c.a))
    false s)
   (ih s) (iN0 c.b)) cs
def jRN (k : List Cm -> Nat) (f : Nat) (cs : List Cm) : List Nat -> List Nat -> List Cm -> Nat :=
 List.rec (motive:=fun _=>List Nat -> List Nat -> List Cm -> Nat) (fun S O R=>k (⟨S,O⟩ :: R))
  (fun c _ ih S O R=>Bool.rec (motive:=fun _=>Nat)
   (Bool.rec (motive:=fun _=>Nat) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
   (Bool.rec (motive:=fun _=>Nat) (ih (app c.b S) (app c.a O) R) 0 (hits f c.b)) (hits f c.a)) cs
def bRN (m : List Nat) : List Cm -> Nat :=
 List.rec (motive:=fun _=>List Cm -> Nat) (fun cs=>Bool.rec (motive:=fun _=>Nat) 2 1 (sNG cs false))
  (fun f _ ih cs=>jRN ih f cs [f] [] []) m
def rUW (d : Bool) (o : Nat) (v : List W) : List Nat -> Bool :=
 List.rec (motive:=fun _=>List Nat -> Bool) (fun _=>false)
  (fun w _ ih m=>(fun u=>Bool.rec (motive:=fun _=>Bool)
   ((fun f=>Bool.rec (motive:=fun _=>Bool) (ih (f :: m)) true (hits f m)) (Nat.add u AA))
   (ih m) (Nat.beq u 0)) (Nat.land (spW d w) o)) v
def fLW (d : Bool) (o : Nat) (v : List W) : List Nat :=
 List.rec (motive:=fun _=>List Nat) []
  (fun w _ ih=>(fun u0 =>
   Bool.rec (motive:=fun _=>List Nat) (Nat.add u0 AA :: ih)
    (Bool.rec (motive:=fun _=>List Nat) ih
     ((fun u1=>Bool.rec (motive:=fun _=>List Nat) (Nat.add u1 AA :: ih) ih (Nat.beq u1 0)) (Nat.land w.spN o)) d)
    (Nat.beq u0 0)) (Nat.land w.sp0 o)) v
def mkX (d : Bool) (_l o : Nat) (v : List W) : List X :=
 List.rec (motive:=fun _=>List X) [] (fun w _ ih=>⟨w,w.s,w.p,w.q,Nat.land (spW d w) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W -> Bool) -> Bool :=
 List.rec (motive:=fun _=>(List W -> Bool) -> Bool) (fun h=>h []) (fun w _ ih h=>Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih (fun r=>h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def rm1 (x : Nat) (v : List W) : (List W -> Bool) -> Bool :=
 List.rec (motive:=fun _=>(List W -> Bool) -> Bool) (fun h=>h []) (fun w _ ih h=>Bool.rec (motive:=fun _=>Bool) (ih (fun r=>h (w :: r))) (ih h) (Nat.beq w.s x)) v
def ins (o : W) (v : List W) : (List W -> Bool) -> Bool :=
 List.rec (motive:=fun _=>(List W -> Bool) -> Bool) (fun h=>h [o]) (fun w t ih h=>Bool.rec (motive:=fun _=>Bool) (ih (fun r=>h (w :: r))) (Bool.rec (motive:=fun _=>Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f : Nat -> List W -> Bool) (g : Nat) (mk : (List W -> Bool) -> Bool) (z : Nat) : Bool :=
 Bool.rec (motive:=fun _=>Bool) false (st z (fun z=>mk (f z))) (Nat.beq (Nat.land z g) g)
def kids (f : Nat -> List W -> Bool) (g e n z x y a c' : Nat) (oa oc : Bool) (r0 : List W) : Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool) false
   ((fun za =>
    Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) false (child f g (rm1 a r0) (Nat.sub z y)) oa)
     (Bool.rec (motive:=fun _=>Bool)
      (Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) false (child f g (fun h=>h r0) (Nat.sub za y)) (Nat.ble (Nat.succ (Nat.succ n)) e))
       true
       (Bool.rec (motive:=fun _=>Bool) false (child f g (rm1 a r0) (Nat.sub z y)) oa))
      true
      (Bool.rec (motive:=fun _=>Bool) false (rm1 c' r0 (f za)) oc))
     (Nat.beq (Nat.land za g) g))
    (Nat.sub z x))
   (Nat.ble (Nat.succ n) e))
  true
  (Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (rm a c' r0 (f z)) oc) oa)
def mid (f : Nat -> List W -> Bool) (m g e n z : Nat) (v : List W) (a c : W) (oa oc : Bool) (s p q x y : Nat) : Bool :=
 (fun w=>(fun z0 =>
  Bool.rec (motive:=fun _=>Bool) false
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool)
     ((fun pq=>ins ⟨s,x,y,w,0,p,q,Nat.xor p pq,Nat.xor q pq⟩ v (kids f g e n z0 a.c c.c a.s c.s oa oc)) (Nat.land p q))
     false (Nat.beq s m))
    false (Nat.beq s 0))
   (Nat.beq (Nat.land z0 g) g))
  (Nat.sub (Nat.add z (Nat.land a.c c.c)) w))
  (Nat.lor x y)
def oaF (u s' : Nat) : Bool:=Bool.rec (motive:=fun _=>Bool) (Nat.beq (Nat.land u s') u) true (Nat.beq u 0)
def oaT (u q' : Nat) : Bool:=Bool.rec (motive:=fun _=>Bool) (Nat.beq (Nat.land u q') 0) true (Nat.beq u 0)
def f0 (h : W -> W -> Bool -> Bool -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool) (a c : W) (oa oc : Bool) (s p q x y : Nat) : Bool :=
 Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false (h a c true true s p q x y) oc) oa
def f1 (h : W -> W -> Bool -> Bool -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool) (a c : W) (oa oc : Bool) (s p q x y : Nat) : Bool :=
 Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (h a c false true s p q x y) oc) (h a c true oc s p q x y) oa
def f2 (h : W -> W -> Bool -> Bool -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool) (a c : W) (oa oc : Bool) (s p q x y : Nat) : Bool:=h a c oa oc s p q x y
def pair (h : W -> W -> Bool -> Bool -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool) (a c : X) : Bool :=
 X.rec (motive:=fun _=>Bool) (fun a s p q u=>X.rec (motive:=fun _=>Bool) (fun c s' p' q' u'=>(Bool.rec (motive:=fun _=>Bool) (h a c (oaT u q') (oaT u' q) (Nat.lor s s') (Nat.lor p p') (Nat.lor q q') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (oaF u p') (oaF u' p) (Nat.land s s') (Nat.land p p') (Nat.land q q') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p : X -> Bool) (xs : List X) : Bool:=(List.rec (motive:=fun _=>Bool) (false) (fun c _ jh=>(Bool.rec (motive:=fun _=>Bool) (jh) (true) (p c))) (xs))
def pairs (h : X -> X -> Bool) (xs : List X) : Bool :=
 (List.rec (motive:=fun _=>Bool) (false) (fun a r ih=>(Bool.rec (motive:=fun _=>Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X -> X -> Bool) (xs : List X) : Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a _ ih=>Bool.rec (motive:=fun _=>Bool) ih (scan (fun c=>Bool.rec (motive:=fun _=>Bool) (h a c) false (Nat.beq c.s q)) xs) (Nat.beq a.s q)) xs
def pairsQ (q q' : Nat) (h : X -> X -> Bool) (xs : List X) : Bool :=
 List.rec (motive:=fun _=>Bool) false
  (fun a _ ih=>Bool.rec (motive:=fun _=>Bool) ih
   (List.rec (motive:=fun _=>Bool) false (fun c _ jh=>Bool.rec (motive:=fun _=>Bool) jh (h a c) (Nat.beq c.s q')) xs)
   (Nat.beq a.s q)) xs
def fs (xs : List X) : List X:=List.rec (motive:=fun _=>List X) [] (fun a _ ih=>Bool.rec (motive:=fun _=>List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X -> X -> Bool) (xs : List X) : Bool :=
 List.rec (motive:=fun _=>List X -> Bool) (fun _=>false)
  (fun a r ih zs=>Bool.rec (motive:=fun _=>Bool) (ih (a :: zs))
   (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih zs) true (scan (h a) zs)) true (scan (h a) r))
   (Nat.beq a.w.r 0)) xs []
def pairsS (h : X -> X -> Bool) (xs : List X) : Bool:=pairs h (fs xs)
def nots (f : Nat -> Nat -> List W -> Bool) (l m g e n z q : Nat) (v r : List W) : Bool :=
 (List.rec (motive:=fun _=>Bool) (false) (fun a _ ih=>(Bool.rec (motive:=fun _=>Bool) (ih) (true) ((Bool.rec (motive:=fun _=>Bool) ((st (Nat.xor a.s m) (fun s=>(st (Nat.sub z a.c) (fun z=>ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (fun v=>(Bool.rec (motive:=fun _=>Bool) ((Bool.rec (motive:=fun _=>Bool) (false) (child (f s) g (fun h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive:=fun _=>Bool) (false) (child (f s) g (rm1 a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def cGW (l : Nat) (v : List W) : Nat -> Nat -> (Nat -> Nat -> Bool) -> Bool :=
 List.rec (motive:=fun _=>Nat -> Nat -> (Nat -> Nat -> Bool) -> Bool)
  (fun a b k=>k a (Nat.xor l b))
  (fun w _ ih a b k=>ih (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k) v
def n0G (f : Nat -> Nat -> List W -> Bool) (l m g e n z q miss o0 : Nat) (v r : List W) : Bool :=
 List.rec (motive:=fun _=>Bool) false (fun a _ ih=>Bool.rec (motive:=fun _=>Bool) ih true
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false
    ((fun okRm=>(fun okKp =>
     Bool.rec (motive:=fun _=>Bool) false
      (st (Nat.xor a.s m) (fun s=>st (Nat.sub z a.c) (fun z1 =>
       ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (fun v' =>
        Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (fun h=>h v') (Nat.sub z1 a.c)) okKp)
         true
         (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (rm1 a.s v') z1) okRm)))))
      (Bool.rec (motive:=fun _=>Bool) okKp true okRm))
     (Nat.ble (Nat.succ n) e))
     (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)))
    (Nat.beq (Nat.land a.spN miss) miss))
   false (Nat.beq (Nat.succ a.s) q))) r
def nt0 (f : Nat -> Nat -> List W -> Bool) (l m g e n z q : Nat) (v : List W) : Bool :=
 cGW l v 0 0 (fun c0 o0=>n0G f l m g e n z q (Nat.xor l c0) o0 v v)
def pos (t : Nat) : Bool:=match t with | 0=>false | _+1=>true
def wst (d : Bool) (l : Nat) (v : List W) : Nat:=Nat.xor l (twice d l v)
def node (f : Nat -> List W -> Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X -> X -> Bool) -> List X -> Bool) : Bool :=
 (fun h=>(fun xs=>Bool.rec (motive:=fun _=>Bool) (go (pair (f0 h)) xs)
  (Bool.rec (motive:=fun _=>Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
  (mkX d l (wW0 d l v) v))
 (mid f m g e (Nat.pred n) z v)
def frz (v : List W) : List W :=
 List.rec (motive:=fun _=>List W) [] (fun w _ ih=>⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN⟩ :: ih) v
def max0 (v : List W) : Nat :=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ ih=>Bool.rec (motive:=fun _=>Nat) ih (Bool.rec (motive:=fun _=>Nat) w.s ih (Nat.ble w.s ih)) (Nat.beq w.r 0)) v
def midO (thr : Nat) (f : Nat -> List W -> Bool) (m g e n z : Nat) (v : List W) (a c : W) (oa oc : Bool) (s p q x y : Nat) : Bool :=
 Bool.rec (motive:=fun _=>Bool) (mid f m g e n z v a c oa oc s p q x y) false (Nat.ble s thr)
def nodeO (thr : Nat) (f : Nat -> List W -> Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X -> X -> Bool) -> List X -> Bool) : Bool :=
 (fun h=>(fun xs=>Bool.rec (motive:=fun _=>Bool) (go (pair (f0 h)) xs)
  (Bool.rec (motive:=fun _=>Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
  (mkX d l (wW0 d l v) v))
 (midO thr f m g e (Nat.pred n) z v)
def prd (t : Nat) (h : Nat -> Bool) : Bool:=match t with | 0=>false | n+1=>h n
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
 Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false b (Nat.beq (cov d l v) l)) b d
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat -> Bool) : Bool :=
 (fun n=>Bool.rec (motive:=fun _=>Bool)
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (F 0)
      (Bool.rec (motive:=fun _=>Bool) (F 0) (Bool.rec (motive:=fun _=>Bool) (F 0) false (clq6 (fLW d (wW0 d l v) v))) (Nat.ble 6 n))
      (Nat.beq (Nat.succ (Nat.succ (Nat.succ (Nat.succ n)))) e))
     (Bool.rec (motive:=fun _=>Bool) (F 0) (Bool.rec (motive:=fun _=>Bool) (F 0) false (clq5 (fLW d (wW0 d l v) v))) (Nat.ble 5 n))
     (Nat.beq (Nat.succ (Nat.succ (Nat.succ n))) e))
    (Bool.rec (motive:=fun _=>Bool) (F 0) (Bool.rec (motive:=fun _=>Bool) (F 0) false (clq4 (fLW d (wW0 d l v) v))) (Nat.ble 4 n))
    (Nat.beq (Nat.succ (Nat.succ n)) e))
   ((fun m=>Bool.rec (motive:=fun _=>Bool)
    ((fun r=>Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (F 1) (F 0) (Nat.beq r 1)) false (Nat.beq r 0)) (bRN m []))
    (F 0) (iL2 m)) (fLW d (wW0 d l v) v))
   (Nat.beq (Nat.succ n) e))
  (Bool.rec (motive:=fun _=>Bool) (F 0) false (rUW d (wW0 d l v) v [])) (Nat.beq n e)) v.length
def ntC (d : Bool) (l : Nat) (f : Nat -> Nat -> List W -> Bool) (m g e n z q : Nat) (v : List W) : Bool :=
 Bool.rec (motive:=fun _=>Bool) (nt0 f l m g e n z q v) (nots (fun q z v=>cv true l v (f q z v)) l m g e n z q v v) d
def mv (F : Nat -> Nat -> Nat -> List W -> Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
 (fun n=>Bool.rec (motive:=fun _=>Bool) (prd t (fun s=>(fun v'=>ntC (pos s) l (fun q z v=>tst (pos s) l (Nat.sub k s) v (fun y =>
   Bool.rec (motive:=fun _=>Bool) (prd s (fun s=>ntC (pos s) l (fun q' z v=>tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
     node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q')))
     m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v)) true
    (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q))))
   m g (Nat.sub (Nat.sub k s) y) n z 0 v') (frz v))) true
  (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat -> Nat -> Nat -> List W -> Bool :=
 Nat.rec (motive:=fun _=>Nat -> Nat -> Nat -> List W -> Bool) (fun _ _ _ _=>true)
  (fun _ ih k t z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y=>mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat -> Nat -> Nat -> List W -> Bool :=
 Nat.rec (motive:=fun _=>Nat -> Nat -> Nat -> List W -> Bool) (fun _ _ _ _=>true)
  (fun _ ih k t z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
   Bool.rec (motive:=fun _=>Bool) (mv (look l m g K) l m g k t z v y) true
    (nodeO (max0 v) (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
lemma bR (c e t : Bool) : (Bool.rec (motive:=fun _=>Bool) e t c : Bool)=bif c then t else e:= by cases c<;>rfl
lemma st_eq (n : ℕ) (f : ℕ -> Bool) : st n f=f n:= by cases n<;>rfl
lemma nl (a b : ℕ) : Nat.land a b=a&&&b:=rfl
lemma no (a b : ℕ) : Nat.lor a b=a|||b:=rfl
lemma nx (a b : ℕ) : Nat.xor a b=a^^^b:=rfl
lemma nsr (a b : ℕ) : Nat.shiftRight a b=a >>> b:=rfl
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i=(l.testBit i&&sepb NN d s i):= by
 cases d<;>simp [sp,sepb,nl,nx,nsr,Nat.testBit_shiftRight] <;>
  cases l.testBit i<;>cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i=true↔∃ w∈v,(sp d l w.s).testBit i=true:= by
 induction v with
 | nil=>simp [cov]
 | cons w v ih =>
  change (Nat.lor (sp d l w.s) (cov d l v)).testBit i=true↔_
  simp [no,ih]
lemma twiceGo_bit (d : Bool) (l i : ℕ) (v : List W) :
  ∀ a b,(tGo d l v a b).testBit i=false →
   b.testBit i=false ∧
   (∀ w∈v,¬ (a.testBit i=true∧(sp d l w.s).testBit i=true)) ∧
   v.Pairwise (fun w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)):= by
 induction v with
 | nil=>intro a b h;exact ⟨h,by simp,by simp⟩
 | cons w v ih =>
  intro a b h
  change (tGo d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)))).testBit i=false at h
  obtain ⟨hb,ha,hp⟩:=ih _ _ h
  simp only [no,nl,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at hb
  refine ⟨hb.1,?_,List.pairwise_cons.2 ⟨fun w' hw' ⟨h1,h2⟩=>?_,hp⟩⟩
  . intro x hx ⟨hax,hsx⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    . rcases hb.2 with h1 | h1<;>simp_all
    . exact ha x hx ⟨by simp [no,hax],hsx⟩
  . exact ha w' hw' ⟨by simp [no,h1],h2⟩
lemma twice_bit (d : Bool) (l i : ℕ) (v : List W) (h : (twice d l v).testBit i=false) :
  v.Pairwise (fun w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
 (twiceGo_bit d l i v 0 0 h).2.2
def Rep (v : List W) (S : Finset ℕ) : Prop:=(v.map W.s).Nodup∧(v.map W.s).toFinset=S
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x∈S↔∃ w∈v,w.s=x:= by
 rw [← h.2];simp
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w∈v) (hw' : w'∈v) (e : w.s=w'.s) : w=w' :=
 List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card=v.length:= by
 rw [← h.2,List.toFinset_card_of_nodup h.1,List.length_map]
lemma uq_of {d : Bool} {l i : ℕ} {v : List W} {S : Finset ℕ} (h : Rep v S) {w : W} (hw : w∈v)
  (hu : (Nat.land (sp d l w.s) (wst d l v)).testBit i=true) : l.testBit i=true∧Uq NN d S w.s i:= by
 simp only [nl,wst,nx,Nat.testBit_and,Nat.testBit_xor,Bool.and_eq_true,sp_bit] at hu
 obtain ⟨⟨hl,hs⟩,ht⟩:=hu
 have ht : (twice d l v).testBit i=false:= by simpa [hl] using ht
 refine ⟨hl,hs,fun c hc hne=>?_⟩
 obtain ⟨w',hw',rfl⟩:=h.mem.1 hc
 have hp:=twice_bit d l i v ht
 haveI : Std.Symm (fun w w' : W=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
  ⟨fun a b h h'=>h h'.symm⟩
 have:=hp.forall hw hw' (fun e=>hne (by rw [e]))
 simp only [sp_bit,hl,hs,Bool.true_and,true_and] at this
 simpa using this
lemma flag2_pol {r : List W} {S : Finset ℕ} {d : Bool} {l : ℕ} (hr : Rep r S) {w : W} (hw : w∈r) :
  ∃ u p,flag2 d l (wst d l r) w=u+AA ∧
   (∀ i,u.testBit i=true -> l.testBit i=true∧Uq NN d S w.s i∧w.s.testBit i=p):= by
 cases d
 . refine ⟨Nat.land (sp false l w.s) (wst false l r),true,rfl,fun i hi=>?_⟩
   obtain ⟨q1,q2⟩:=uq_of hr hw (d:=false) hi
   refine ⟨q1,q2,?_⟩
   simp only [nl,Nat.testBit_and,sp_bit,Bool.and_eq_true] at hi
   have hs:=hi.1.2;revert hs;simp only [sepb,cond_false];cases w.s.testBit i<;>simp
 . change ∃ u p,(Bool.rec (motive:=fun _=>ℕ) (flag false l (wst true l r) w) (flag true l (wst true l r) w)
     (Nat.beq (Nat.land (sp false l w.s) (wst true l r)) 0) : ℕ)=u+AA∧_
   cases h0 : Nat.beq (Nat.land (sp false l w.s) (wst true l r)) 0
   . refine ⟨Nat.land (sp false l w.s) (wst true l r),true,rfl,fun i hi=>?_⟩
     have hi2:=hi
     simp only [nl,Nat.testBit_and,sp_bit,Bool.and_eq_true] at hi2
     obtain ⟨q1,q2⟩:=uq_of hr hw (d:=true) (by
      simp only [nl,Nat.testBit_and,sp_bit,Bool.and_eq_true]
      exact ⟨⟨hi2.1.1,sepb_weak _ hi2.1.2⟩,hi2.2⟩)
     refine ⟨q1,q2,?_⟩
     have hs:=hi2.1.2;revert hs;simp only [sepb,cond_false];cases w.s.testBit i<;>simp
   . refine ⟨Nat.land (sp true l w.s) (wst true l r),false,rfl,fun i hi=>?_⟩
     obtain ⟨q1,q2⟩:=uq_of hr hw (d:=true) hi
     refine ⟨q1,q2,?_⟩
     have hz : Nat.land (sp false l w.s) (wst true l r)=0:=Nat.eq_of_beq_eq_true h0
     by_contra hwt
     have hwt' : w.s.testBit i=true:= by cases h : w.s.testBit i<;>simp_all
     have hi2:=hi
     simp only [nl,Nat.testBit_and,sp_bit,Bool.and_eq_true] at hi2
     have hsp : (Nat.land (sp false l w.s) (wst true l r)).testBit i=true:= by
      simp only [nl,Nat.testBit_and,sp_bit,Bool.and_eq_true]
      refine ⟨⟨hi2.1.1,?_⟩,hi2.2⟩
      have hs:=hi2.1.2;revert hs;simp only [sepb,cond_true,cond_false,hwt'];cases w.s.testBit (NN+i)<;>simp
     rw [hz] at hsp;simp at hsp
def segsX : List (ℕ × ℕ):=[(63,77),(77,80),(80,95),(95,98),(98,112),(112,115),(115,129),(129,131),(131,146),(146,149),(149,152),(152,154),(154,168),(168,171),(171,185),(185,199),(199,201),(201,203),(203,206),(206,220),(220,223),(223,225),(225,228),(228,231),(231,235),(235,247)]
def segsY : List (ℕ × ℕ):=[(247,258),(258,260),(260,264),(264,266),(266,278),(278,282),(282,286),(286,289),(289,292),(292,295),(295,309),(309,312),(312,314),(314,328),(328,341),(341,353),(353,356),(356,359),(359,361),(361,375),(375,388),(388,390),(390,404),(404,417),(417,430)]
def segOk (s : ℕ × ℕ) : Bool:=decide (s.1 < s.2)&&decide (AA % 2 ^ s.2+2 ^ (s.1+1)=2 ^ s.2+AA % 2 ^ s.1) &&
 !AA.testBit s.1&&!AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok : segsX.all segOk=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok : segsY.all segOk=true:= by decide +kernel
def bitsOf (L : List (ℕ × ℕ)) : ℕ:=L.foldr (fun s x=>2 ^ s.2|||x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq : HX=bitsOf segsX:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq : HY=bitsOf segsY:= by decide +kernel
lemma bitsOf_bit {L : List (ℕ × ℕ)} {h : ℕ} (hh : (bitsOf L).testBit h=true) : ∃ s∈L,s.2=h:= by
 induction L with
 | nil=>simp [bitsOf] at hh
 | cons s L ih =>
  change (2 ^ s.2|||bitsOf L).testBit h=true at hh
  rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at hh
  rcases hh with hh | hh
  . exact ⟨s,by simp,by simpa using hh⟩
  . obtain ⟨s',hs',e⟩:=ih hh;exact ⟨s',by simp [hs'],e⟩
lemma carry {u A p h : ℕ} (hp : p < h) (hA : A % 2 ^ h+2 ^ (p+1)=2 ^ h+A % 2 ^ p) (hAh : A.testBit h=false)
  (huh : u.testBit h=false) (hup : u.testBit p=false) (hs : (u+A).testBit h=true) :
  ∃ i,p < i∧i < h∧u.testBit i=true:= by
 by_contra hno
 push Not at hno
 have e1 : u % 2 ^ h=u % 2 ^ p:= by
  apply Nat.eq_of_testBit_eq;intro i
  simp only [Nat.testBit_mod_two_pow]
  by_cases h1 : i < p
  . simp [h1,show i < h by omega]
  . by_cases h2 : i < h
    . rcases Nat.lt_or_ge p i with h3 | h3
      . simp [h1,hno i h3 h2]
      . obtain rfl : i=p:= by omega
        simp [hup]
    . simp [h1,h2]
 have l1:=Nat.mod_lt u (Nat.two_pow_pos p)
 have l2:=Nat.mod_lt A (Nat.two_pow_pos p)
 have hlt : u % 2 ^ h+A % 2 ^ h < 2 ^ h:= by rw [e1];have:=Nat.pow_succ 2 p;omega
 have e2 : (u+A).testBit h=(u / 2 ^ h+A / 2 ^ h).testBit 0:= by
  have : u+A=2 ^ h * (u / 2 ^ h+A / 2 ^ h)+(u % 2 ^ h+A % 2 ^ h):= by
   have a1:=Nat.div_add_mod u (2 ^ h);have a2:=Nat.div_add_mod A (2 ^ h)
   rw [Nat.mul_add];omega
  rw [this,Nat.testBit_two_pow_mul_add _ hlt];simp
 have b1 : (u / 2 ^ h).testBit 0=false:= by rw [← huh,Nat.testBit_div_two_pow];simp
 have b2 : (A / 2 ^ h).testBit 0=false:= by rw [← hAh,Nat.testBit_div_two_pow];simp
 rw [e2] at hs
 simp [Nat.testBit_zero] at hs b1 b2
 omega
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop:=∃ s∈L,s.1 < i∧i < s.2∧s.1 < j∧j < s.2
def Good (l s : ℕ) : Prop:=(∀ i j,Same segsX i j -> l.testBit i=true -> l.testBit j=true -> s.testBit i=s.testBit j) ∧
 (∀ i j,Same segsY i j -> l.testBit i=true -> l.testBit j=true -> s.testBit (NN+i)=s.testBit (NN+j))
lemma flag_seg {L : List (ℕ × ℕ)} (hL : L.all segOk=true) {u : ℕ} (hu : ∀ i,u.testBit i=true -> AA.testBit i=true)
  {s : ℕ × ℕ} (hs : s∈L) (hb : (u+AA).testBit s.2=true) : ∃ i,s.1 < i∧i < s.2∧u.testBit i=true:= by
 have h:=List.all_eq_true.1 hL s hs
 simp only [segOk,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
 refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
 . by_contra hc;have:=hu _ (by simpa using hc);rw [h.2] at this;simp at this
 . by_contra hc;have:=hu _ (by simpa using hc);rw [h.1.2] at this;simp at this
lemma hit_symm (a b : ℕ) : hit a b=hit b a:= by
 have h1 : Nat.land (Nat.land a HX) b=Nat.land (Nat.land b HX) a:= by
  apply Nat.eq_of_testBit_eq;intro i;simp only [nl,Nat.testBit_and];cases a.testBit i<;>cases b.testBit i<;>cases HX.testBit i<;>rfl
 have h2 : Nat.land a b=Nat.land b a:=Nat.and_comm a b
 simp only [hit,h1,h2]
lemma hit_spec {f e : ℕ} (h : hit f e=true) :
  (∃ s∈segsX,f.testBit s.2=true∧e.testBit s.2=true)∧(∃ s∈segsY,f.testBit s.2=true∧e.testBit s.2=true):= by
 have aux : ∀ H,Nat.beq (Nat.land (Nat.land f e) H) 0=false -> ∃ i,f.testBit i=true∧e.testBit i=true∧H.testBit i=true:= by
  intro H hH
  have hne : (f&&&e&&&H)≠0:=fun h0=>by rw [nl,nl,h0] at hH;simp at hH
  obtain ⟨i,hi⟩:=Nat.exists_testBit_of_ne_zero hne
  simp at hi;exact ⟨i,hi.1.1,hi.1.2,hi.2⟩
 have hfx : Nat.land (Nat.land f HX) e=Nat.land (Nat.land f e) HX:= by
  apply Nat.eq_of_testBit_eq;intro i;simp only [nl,Nat.testBit_and];cases f.testBit i<;>cases e.testBit i<;>cases HX.testBit i<;>rfl
 simp only [hit,hfx,bR] at h
 cases h1 : Nat.beq (Nat.land (Nat.land f e) HX) 0 with
 | true=>rw [h1] at h;simp only [cond_true,Bool.false_eq_true] at h
 | false =>
  cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
  | true=>rw [h1,h2] at h;simp only [cond_true,cond_false,Bool.false_eq_true] at h
  | false =>
   obtain ⟨i,a1,a2,a3⟩:=aux _ h1
   obtain ⟨j,b1,b2,b3⟩:=aux _ h2
   rw [HX_eq] at a3;rw [HY_eq] at b3
   obtain ⟨s,hs,rfl⟩:=bitsOf_bit a3
   obtain ⟨s',hs',rfl⟩:=bitsOf_bit b3
   exact ⟨⟨s,hs,a1,a2⟩,⟨s',hs',b1,b2⟩⟩
lemma hits_false {f : ℕ} {m : List ℕ} (h : ∀ e∈m,hit f e=false) : hits f m=false:= by
 induction m with
 | nil=>rfl
 | cons e m ih =>
  change (Bool.rec (motive:=fun _=>Bool) (hits f m) true (hit f e) : Bool)=false
  rw [bR,h e (by simp),ih (fun x hx=>h x (by simp [hx]))];rfl
lemma Live.pos {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : 0 < S.card:= by
 cases h with
 | stop=>simp
 | un=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
 | bi=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n : ℕ) (f : ℕ -> ℕ) : ℕ:=∑ j∈Finset.range n,f j * 2 ^ (5 * j)
lemma pk_succ (n : ℕ) (f : ℕ -> ℕ) : pk (n+1) f=2 ^ (5 * n) * f n+pk n f:= by
 rw [pk,Finset.sum_range_succ,← pk];ring
lemma pk_lt {n : ℕ} {f : ℕ -> ℕ} (h : ∀ j < n,f j < 32) : pk n f < 2 ^ (5 * n):= by
 induction n with
 | zero=>simp [pk]
 | succ n ih =>
  have:=ih (fun j hj=>h j (by omega))
  have h2:=h n (by omega)
  rw [pk_succ,show 5 * (n+1)=5 * n+5 by ring,pow_add]
  have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31:=Nat.mul_le_mul_left _ (by omega)
  omega
lemma pk_add (n : ℕ) (f g : ℕ -> ℕ) : pk n f+pk n g=pk n (fun j=>f j+g j):= by
 simp [pk,← Finset.sum_add_distrib,add_mul]
lemma pCg {n : ℕ} {f g : ℕ -> ℕ} (h : ∀ j < n,f j=g j) : pk n f=pk n g :=
 Finset.sum_congr rfl fun j hj=>by rw [h j (by simpa using hj)]
lemma pSb {n : ℕ} {f g : ℕ -> ℕ} (h : ∀ j < n,g j ≤ f j) : pk n f - pk n g=pk n (fun j=>f j - g j):= by
 have : pk n (fun j=>f j - g j)+pk n g=pk n f:= by
  rw [pk_add];exact pCg fun j hj=>Nat.sub_add_cancel (h j hj)
 omega
lemma pk_guard {n : ℕ} {f : ℕ -> ℕ} (h : ∀ j < n,16 ≤ f j∧f j < 32) :
  pk n f&&&pk n (fun _=>16)=pk n (fun _=>16):= by
 induction n with
 | zero=>simp [pk]
 | succ n ih =>
  have ih:=ih (fun j hj=>h j (by omega))
  have h1 : pk n f < 2 ^ (5 * n):=pk_lt fun j hj=>(h j (by omega)).2
  have h2 : pk n (fun _=>16) < 2 ^ (5 * n):=pk_lt fun _ _=>by omega
  have h3 : f n&&&16=16:= by
   obtain ⟨a,b⟩:=h n (by omega)
   generalize f n=x at *
   interval_cases x<;>rfl
  rw [pk_succ,pk_succ]
  apply Nat.eq_of_testBit_eq;intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ h1,Nat.testBit_two_pow_mul_add _ h2]
  split_ifs with hi
  . rw [← Nat.testBit_and,ih]
  . rw [← Nat.testBit_and,h3]
def isPk (n x : ℕ) : Prop:=∀ i,x.testBit i=true -> i % 5=0∧i / 5 < n
lemma pk_of {n : ℕ} : ∀ {x : ℕ},isPk n x -> x=pk n (fun j=>(x.testBit (5 * j)).toNat):= by
 induction n with
 | zero =>
  intro x h
  simp only [pk,Finset.range_zero,Finset.sum_empty]
  apply Nat.eq_of_testBit_eq;intro i
  by_contra hc
  have:=h i (by simpa using hc);omega
 | succ n ih =>
  intro x h
  have hm : isPk n (x % 2 ^ (5 * n)):= by
   intro i hi
   simp only [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at hi
   exact ⟨(h i hi.2).1,by omega⟩
  have e:=ih hm
  have hd : x / 2 ^ (5 * n)=(x.testBit (5 * n)).toNat:= by
   apply Nat.eq_of_testBit_eq;intro i
   rw [Nat.testBit_div_two_pow]
   cases i with
   | zero=>cases hb : x.testBit (5 * n)<;>simp [hb]
   | succ i =>
    have e1 : x.testBit (i+1+5 * n)=false:= by
     by_contra hc
     have:=h _ (by simpa using hc);omega
    rw [e1]
    cases x.testBit (5 * n)<;>simp [Nat.testBit_succ]
  rw [pk_succ,← hd]
  have e2 : pk n (fun j=>(x.testBit (5 * j)).toNat)=x % 2 ^ (5 * n):= by
   conv_rhs=>rw [e]
   refine pCg fun j hj=>?_
   rw [Nat.testBit_mod_two_pow];simp [show 5 * j < 5 * n by omega]
  rw [e2];exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x&&&y):=fun i hi=>hx i (by simp at hi;exact hi.1)
lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x|||y):=fun i hi=>by
 simp at hi;exact hi.elim (hx i) (hy i)
def fl (w : W) (j : ℕ) : ℕ:=(w.c.testBit (5 * j)).toNat
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1:= by unfold fl;cases w.c.testBit (5 * j)<;>simp
def cnt (v : List W) (j : ℕ) : ℕ:=(v.map (fun w=>fl w j)).sum
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j=fl w j+cnt v j:= by simp [cnt]
lemma cPm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j=cnt v' j:=(h.map _).sum_eq
structure WOk (P : List ℕ) (w : W) : Prop where
 pa : isPk P.length w.a
 pb : isPk P.length w.b
 ec : w.c=w.a|||w.b
 ca : ∀ j < P.length,w.a.testBit (5 * j)=true -> w.s&&&P.getD j 0=0
 cb : ∀ j < P.length,w.b.testBit (5 * j)=true -> w.s&&&P.getD j 0=P.getD j 0
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c:= by rw [h.ec];exact isPk_or h.pa h.pb
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (5 * j)=true) :
  Cst (P.getD j 0) w.s:= by
 rw [h.ec,Nat.testBit_or,Bool.or_eq_true] at hf
 exact hf.elim (fun h1=>Or.inl (h.ca j hj h1)) (fun h1=>Or.inr (h.cb j hj h1))
def Cl (P : List ℕ) (T k : ℕ) (b : ℕ -> ℕ) (S : Finset ℕ) : Prop:=∀ j < P.length,∀ q,q+b j < k →
 ¬ Sol Z0 (P.getD j 0) (T&&&P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure SpOk (l : ℕ) (w : W) : Prop where
 ep : w.p=Nat.land w.s l
 eq : w.q=Nat.land (Nat.shiftRight w.s NN) l
 es0 : w.sp0=sp false l w.s
 esN : w.spN=Nat.xor w.q (Nat.land w.p w.q)
lemma mWs (l s a b c r : ℕ) : SpOk l (mkWC l s a b c r):= by
 refine ⟨rfl,rfl,?_,rfl⟩
 apply Nat.eq_of_testBit_eq;intro i
 simp only [mkWC,sp_bit,nl,nx,nsr,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight]
 cases l.testBit i
 . simp
 . simp only [Bool.and_true,Bool.true_and,sepb,Bool.cond_false]
   cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma spW_eq {l : ℕ} {w : W} (h : SpOk l w) (d : Bool) : spW d w=sp d l w.s:= by
 cases d
 . exact h.es0
 . apply Nat.eq_of_testBit_eq;intro i
   have he0:=congrArg (fun n=>n.testBit i) h.es0
   have heN:=congrArg (fun n=>n.testBit i) h.esN
   have hep:=congrArg (fun n=>n.testBit i) h.ep
   have heq:=congrArg (fun n=>n.testBit i) h.eq
   change (w.sp0|||w.spN).testBit i=(sp true l w.s).testBit i
   simp only [Nat.testBit_or,he0,heN,hep,heq,sp_bit,nl,nx,nsr,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight]
   cases l.testBit i
   . simp
   . simp only [Bool.and_true,Bool.true_and,sepb,Bool.cond_false,Bool.cond_true]
     cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
lemma spN_eq {l m : ℕ} {w : W} (hlm : ∀ i,l.testBit i=true -> m.testBit i=true∧m.testBit (NN+i)=true) (h : SpOk l w) :
  w.spN=sp false l (w.s^^^m):= by
 rw [h.esN,h.ep,h.eq]
 apply Nat.eq_of_testBit_eq;intro i
 simp only [nl,nx,nsr,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,sp_bit]
 cases hli : l.testBit i
 . simp
 . obtain ⟨hm1,hm2⟩:=hlm i hli
   simp only [hli,Bool.true_and,Bool.and_true,sepb,Bool.cond_false,Nat.testBit_xor,hm1,hm2]
   cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
lemma tWe {d : Bool} {l : ℕ} {v : List W} (hv : ∀ w∈v,SpOk l w) :
  ∀ a b,tGW d v a b=tGo d l v a b:= by
 induction v with
 | nil=>intro a b;rfl
 | cons w v ih =>
  intro a b
  change tGW d v (Nat.lor a (spW d w)) (Nat.lor b (Nat.land a (spW d w)))=tGo d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)))
  rw [spW_eq (hv w (by simp)),ih (fun u hu=>hv u (by simp [hu]))]
lemma wWe {d : Bool} {l : ℕ} {v : List W} (hv : ∀ w∈v,SpOk l w) : wW0 d l v=wst d l v:= by
 unfold wW0 wst twice;rw [tWe hv]
structure StOk (P : List ℕ) (T l k z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
 rep : Rep v S
 wok : ∀ w∈v,WOk P w
 good : ∀ w∈v,Good l w.s
 spok : ∀ w∈v,SpOk l w
 bud : ∃ b : ℕ -> ℕ,(∀ j < P.length,b j ≤ 15)∧Cl P T k b S∧z=pk P.length (fun j=>16+b j - cnt v j)
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
 lg : ∀ i,l.testBit i=true -> Lg NN m T i∧AA.testBit i=true
 hP : ∀ j < P.length,P.getD j 0&&&m=P.getD j 0∧T&&&P.getD j 0≠0∧T&&&P.getD j 0≠P.getD j 0
 hg : g=pk P.length (fun _=>16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cLe {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ -> ℕ} (hr : Rep v S) (hw : ∀ w∈v,WOk P w)
  (hc : Cl P T k b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length,cnt v j ≤ b j:= by
 intro j hj
 obtain ⟨p1,p2,p3⟩:=X.hP j hj
 obtain ⟨q,hq,hs⟩:=hm.const p1 p2 p3
 have hqb : ¬ q+b j < k:=fun h=>hc j hj q h hs
 have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card:= by
  have e : cnt v j=(v.filter (fun w=>w.c.testBit (5 * j))).length:= by
   clear hr hw
   induction v with
   | nil=>rfl
   | cons w v ih =>
    rw [cnt_cons,ih,List.filter_cons,fl]
    cases w.c.testBit (5 * j)<;>simp;omega
  rw [e,← List.length_map W.s,← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
  apply Finset.card_le_card
  intro x hx
  simp only [List.mem_toFinset,List.mem_map,List.mem_filter] at hx
  obtain ⟨w,⟨h1,h2⟩,rfl⟩:=hx
  rw [Finset.mem_filter]
  exact ⟨hr.mem.2 ⟨w,h1,rfl⟩,(hw w h1).cst hj h2⟩
 omega
lemma gOk {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
  Nat.beq (Nat.land z g) g=true:= by
 obtain ⟨b,hb,hc,hz⟩:=hr.bud
 have hle:=cLe X hr.rep hr.wok hc hm hk
 rw [nl,hz,X.hg,pk_guard];· simp
 intro j hj
 have:=hb j hj;have:=hle j hj;omega
lemma chS {f : ℕ -> List W -> Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
  {mk : (List W -> Bool) -> Bool} (hmk : ∀ h,mk h=h r)
  (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z=false) : f z r=false:= by
 simp only [child,bR,st_eq,gOk X hr hm hk,cond_true,hmk] at h
 exact h
end sound
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h,rm x y v h=h (v.filter (fun w=>!(Nat.beq w.s x||Nat.beq w.s y))):= by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h
  change (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (rm x y v (fun r=>h (w :: r)))
   (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x) : Bool)=_
  rw [bR,bR,ih,ih,List.filter_cons]
  cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>simp
lemma rm1_eq (x : ℕ) (v : List W) : ∀ h,rm1 x v h=h (v.filter (fun w=>!(Nat.beq w.s x||Nat.beq w.s x))):= by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h
  change (Bool.rec (motive:=fun _=>Bool) (rm1 x v (fun r=>h (w :: r))) (rm1 x v h) (Nat.beq w.s x) : Bool)=_
  rw [bR,ih,ih,List.filter_cons]
  cases Nat.beq w.s x<;>simp
lemma iSp (o : W) (v : List W) (hv : ∀ w∈v,w.s≠o.s) : ∃ r : List W,r.Perm (o :: v)∧∀ h,ins o v h=h r:= by
 induction v with
 | nil=>exact ⟨[o],List.Perm.refl _,fun h=>rfl⟩
 | cons w v ih =>
  obtain ⟨r,hp,hr⟩:=ih fun w' hw'=>hv w' (by simp [hw'])
  have e : ∀ h,ins o (w :: v) h=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r=>h (w :: r)):= by
   intro h
   change (Bool.rec (motive:=fun _=>Bool) (ins o v (fun r=>h (w :: r)))
    (Bool.rec (motive:=fun _=>Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) : Bool)=_
   rw [bR,bR]
  cases hb : Nat.ble w.s o.s with
  | true =>
   refine ⟨o :: w :: v,List.Perm.refl _,fun h=>?_⟩
   have : Nat.beq o.s w.s=false:=Bool.eq_false_iff.2 fun h=>hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
   rw [e,hb,this];rfl
  | false =>
   refine ⟨w :: r,(List.Perm.cons w hp).trans (List.Perm.swap _ _ _),fun h=>?_⟩
   rw [e,hb,hr];rfl
lemma fPm {v : List W} (hv : (v.map W.s).Nodup) {a : W} (ha : a∈v) :
  (a :: v.filter (fun w=>!Nat.beq w.s a.s)).Perm v:= by
 induction v with
 | nil=>simp at ha
 | cons w v ih =>
  simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and] at hv
  have hne : ∀ x y : ℕ,x≠y -> Nat.beq x y=false:=fun x y h=>Bool.eq_false_iff.2 fun h'=>h (Nat.eq_of_beq_eq_true h')
  simp only [List.mem_cons] at ha
  rcases ha with rfl | ha
  . have : v.filter (fun w=>!Nat.beq w.s a.s)=v:= by
     rw [List.filter_eq_self]
     intro w' hw'
     rw [hne _ _ (hv.1 w' hw')];rfl
    rw [List.filter_cons,this];simp
  . rw [List.filter_cons,hne w.s a.s (fun e=>hv.1 a ha e.symm)]
    simp only [Bool.not_false,if_true]
    exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v : List W} {x y : ℕ} : v.filter (fun w=>!(Nat.beq w.s x||Nat.beq w.s y)) =
  (v.filter (fun w=>!Nat.beq w.s x)).filter (fun w=>!Nat.beq w.s y):= by
 rw [List.filter_filter];congr 1;funext w;cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>rfl
lemma filter1 {v : List W} {x : ℕ} : v.filter (fun w=>!(Nat.beq w.s x||Nat.beq w.s x))=v.filter (fun w=>!Nat.beq w.s x):= by
 congr 1;funext w;cases Nat.beq w.s x<;>rfl
inductive Shape (o a c : W) (v : List W) : Bool -> Bool -> List W -> Prop
 | ff {r} : (a :: c :: r).Perm (o :: v) -> Shape o a c v false false r
 | tf {r} : (c :: r).Perm (o :: v) -> Shape o a c v true false r
 | ft {r} : (a :: r).Perm (o :: v) -> Shape o a c v false true r
 | tt {r} : r.Perm (o :: v) -> Shape o a c v true true r
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
  cnt r j+(bif ka then 0 else fl a j)+(bif kc then 0 else fl c j)=fl o j+cnt v j:= by
 cases h with
 | ff h=>have:=cPm h j;simp only [cnt_cons] at this;simp;omega
 | tf h=>have:=cPm h j;simp only [cnt_cons] at this;simp;omega
 | ft h=>have:=cPm h j;simp only [cnt_cons] at this;simp;omega
 | tt h=>have:=cPm h j;simp only [cnt_cons] at this;simp;omega
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w∈r) : w=o∨w∈v:= by
 have : w∈o :: v:= by
  cases h with
  | ff h=>exact h.subset (by simp [hw])
  | tf h=>exact h.subset (by simp [hw])
  | ft h=>exact h.subset (by simp [hw])
  | tt h=>exact h.subset (by simp [hw])
 simpa using this
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
  r.length+(bif ka then 0 else 1)+(bif kc then 0 else 1)=v.length+1:= by
 cases h with
 | ff h=>have:=h.length_eq;simp at this ⊢;omega
 | tf h=>have:=h.length_eq;simp at this ⊢;omega
 | ft h=>have:=h.length_eq;simp at this ⊢;omega
 | tt h=>have:=h.length_eq;simp at this ⊢;omega
lemma Shape.rep {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {S S' : Finset ℕ} (hr : Rep v S)
  (ha : a∈v) (hc : c∈v) (hac : a.s≠c.s) (ho : o.s ∉ S)
  (hS : ∀ x,x∈S'↔x=o.s∨(x∈S∧(x=a.s -> ka=true)∧(x=c.s -> kc=true))) : Rep r S':= by
 have hov : ((o :: v).map W.s).Nodup:= by
  simp only [List.map_cons,List.nodup_cons]
  refine ⟨fun hm=>ho ?_,hr.1⟩
  rw [← hr.2];simpa using hm
 have hvS : ∀ x,x∈v.map W.s↔x∈S:=fun x=>by rw [← hr.2];simp
 have hm : ∀ x,x∈(o :: v).map W.s↔x=o.s∨x∈S:=fun x=>by simp only [List.map_cons,List.mem_cons,hvS]
 have haS:=(hvS a.s).1 (List.mem_map_of_mem ha)
 have hcS:=(hvS c.s).1 (List.mem_map_of_mem hc)
 have hao : a.s≠o.s:=fun e=>ho (e▸haS)
 have hco : c.s≠o.s:=fun e=>ho (e▸hcS)
 cases h with
 | ff h =>
  have hn:=(h.map W.s).nodup_iff.2 hov
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at hn
  refine ⟨hn.2.2,Finset.ext fun x=>?_⟩
  have hx:=(h.map W.s).mem_iff (a:=x)
  rw [hm] at hx;simp only [List.map_cons,List.mem_cons] at hx
  rw [List.mem_toFinset,hS]
  constructor
  . intro h1
    have n1 : x≠a.s:=fun e=>hn.1.2 (e▸h1)
    have n2 : x≠c.s:=fun e=>hn.2.1 (e▸h1)
    rcases hx.1 (Or.inr (Or.inr h1)) with e | e
    . exact Or.inl e
    . exact Or.inr ⟨e,fun e=>absurd e n1,fun e=>absurd e n2⟩
  . rintro (e | ⟨e,f1,f2⟩)
    . rcases hx.2 (Or.inl e) with e' | e' | e'
      . exact absurd (e'.symm.trans e) hao
      . exact absurd (e'.symm.trans e) hco
      . exact e'
    . rcases hx.2 (Or.inr e) with e' | e' | e'
      . exact absurd (f1 e') (by simp)
      . exact absurd (f2 e') (by simp)
      . exact e'
 | tf h =>
  have hn:=(h.map W.s).nodup_iff.2 hov
  simp only [List.map_cons,List.nodup_cons] at hn
  refine ⟨hn.2,Finset.ext fun x=>?_⟩
  have hx:=(h.map W.s).mem_iff (a:=x)
  rw [hm] at hx;simp only [List.map_cons,List.mem_cons] at hx
  rw [List.mem_toFinset,hS]
  constructor
  . intro h1
    have n2 : x≠c.s:=fun e=>hn.1 (e▸h1)
    rcases hx.1 (Or.inr h1) with e | e
    . exact Or.inl e
    . exact Or.inr ⟨e,fun _=>rfl,fun e=>absurd e n2⟩
  . rintro (e | ⟨e,f1,f2⟩)
    . exact (hx.2 (Or.inl e)).resolve_left fun e'=>hco (e'.symm.trans e)
    . exact (hx.2 (Or.inr e)).resolve_left fun e'=>by simpa using f2 e'
 | ft h =>
  have hn:=(h.map W.s).nodup_iff.2 hov
  simp only [List.map_cons,List.nodup_cons] at hn
  refine ⟨hn.2,Finset.ext fun x=>?_⟩
  have hx:=(h.map W.s).mem_iff (a:=x)
  rw [hm] at hx;simp only [List.map_cons,List.mem_cons] at hx
  rw [List.mem_toFinset,hS]
  constructor
  . intro h1
    have n2 : x≠a.s:=fun e=>hn.1 (e▸h1)
    rcases hx.1 (Or.inr h1) with e | e
    . exact Or.inl e
    . exact Or.inr ⟨e,fun e=>absurd e n2,fun _=>rfl⟩
  . rintro (e | ⟨e,f1,f2⟩)
    . exact (hx.2 (Or.inl e)).resolve_left fun e'=>hao (e'.symm.trans e)
    . exact (hx.2 (Or.inr e)).resolve_left fun e'=>by simpa using f1 e'
 | tt h =>
  have hn:=(h.map W.s).nodup_iff.2 hov
  refine ⟨hn,Finset.ext fun x=>?_⟩
  have hx:=(h.map W.s).mem_iff (a:=x)
  rw [hm] at hx
  rw [List.mem_toFinset,hS,hx];simp
lemma shA {o a c : W} {v r : List W} (ho : ∀ w∈v,w.s≠o.s) (hp : r.Perm (o :: v)) (hv : (v.map W.s).Nodup)
  (ha : a∈v) (hc : c∈v) (hac : a.s≠c.s) :
  Shape o a c v false false (r.filter (fun w=>!(Nat.beq w.s a.s||Nat.beq w.s c.s))) ∧
  Shape o a c v true false (r.filter (fun w=>!(Nat.beq w.s c.s||Nat.beq w.s c.s))) ∧
  Shape o a c v false true (r.filter (fun w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s)))∧Shape o a c v true true r:= by
 have hnd : (r.map W.s).Nodup:= by
  refine (hp.map W.s).nodup_iff.2 ?_
  simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
  exact ⟨fun w hw=>ho w hw,hv⟩
 have har : a∈r:=hp.symm.subset (by simp [ha])
 have hcr : c∈r:=hp.symm.subset (by simp [hc])
 refine ⟨.ff ?_,.tf ?_,.ft ?_,.tt hp⟩
 . rw [filter2]
   have h1:=fPm hnd har
   have h2 : c∈r.filter (fun w=>!Nat.beq w.s a.s):= by
    rw [List.mem_filter];refine ⟨hcr,?_⟩
    rw [Bool.eq_false_iff.2 fun h=>hac (Nat.eq_of_beq_eq_true h).symm];rfl
   exact ((fPm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
 . rw [filter1];exact (fPm hnd hcr).trans hp
 . rw [filter1];exact (fPm hnd har).trans hp
lemma cnt_two {v : List W} {a c : W} (ha : a∈v) (hc : c∈v) (hv : (v.map W.s).Nodup) (hac : a.s≠c.s) (j : ℕ) :
  fl a j+fl c j ≤ cnt v j:= by
 have h1:=cPm (fPm hv ha) j
 have h2 : c∈v.filter (fun w=>!Nat.beq w.s a.s):= by
  rw [List.mem_filter];refine ⟨hc,?_⟩
  rw [Bool.eq_false_iff.2 fun h=>hac (Nat.eq_of_beq_eq_true h).symm];rfl
 have h3:=cPm (fPm (hv.sublist (List.filter_sublist.map _)) h2) j
 simp only [cnt_cons] at h1 h3;omega
lemma cnt_one {v : List W} {a : W} (ha : a∈v) (hv : (v.map W.s).Nodup) (j : ℕ) : fl a j ≤ cnt v j:= by
 have h1:=cPm (fPm hv ha) j
 simp only [cnt_cons] at h1;omega
def opW (d : Bool) (a c : W) : W :=
 bif d then
  (fun p q=>(fun pq=>⟨a.s|||c.s,a.a&&&c.a,a.b|||c.b,(a.a&&&c.a)|||(a.b|||c.b),0,p,q,Nat.xor p pq,Nat.xor q pq⟩) (Nat.land p q)) (Nat.lor a.p c.p) (Nat.lor a.q c.q)
 else
  (fun p q=>(fun pq=>⟨a.s&&&c.s,a.a|||c.a,a.b&&&c.b,(a.a|||c.a)|||(a.b&&&c.b),0,p,q,Nat.xor p pq,Nat.xor q pq⟩) (Nat.land p q)) (Nat.land a.p c.p) (Nat.land a.q c.q)
lemma oWs {l : ℕ} {a c : W} (d : Bool) (ha : SpOk l a) (hc : SpOk l c) : SpOk l (opW d a c):= by
 have ep : (opW d a c).p=Nat.land (opW d a c).s l:= by
  cases d<;>(apply Nat.eq_of_testBit_eq;intro i;simp only [opW,Bool.cond_false,Bool.cond_true,nl,no,Nat.testBit_and,Nat.testBit_or,ha.ep,hc.ep];cases a.s.testBit i<;>cases c.s.testBit i<;>cases l.testBit i<;>rfl)
 have eq : (opW d a c).q=Nat.land (Nat.shiftRight (opW d a c).s NN) l:= by
  cases d<;>(apply Nat.eq_of_testBit_eq;intro i;simp only [opW,Bool.cond_false,Bool.cond_true,nl,no,nsr,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,ha.eq,hc.eq];cases a.s.testBit (NN+i)<;>cases c.s.testBit (NN+i)<;>cases l.testBit i<;>rfl)
 refine ⟨ep,eq,?_,by cases d<;>rfl⟩
 have hsp : (opW d a c).sp0=Nat.xor (opW d a c).p (Nat.land (opW d a c).p (opW d a c).q):= by cases d<;>rfl
 rw [hsp,ep,eq];apply Nat.eq_of_testBit_eq;intro i
 simp only [nl,nx,nsr,sp_bit,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight]
 cases l.testBit i
 . simp
 . simp only [Bool.and_true,Bool.true_and,sepb,Bool.cond_false]
   cases (opW d a c).s.testBit i<;>cases (opW d a c).s.testBit (NN+i)<;>rfl
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s=op d a.s c.s:= by cases d<;>rfl
lemma opW_ok {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) : WOk P (opW d a c):= by
 cases d
 . refine ⟨isPk_or ha.pa hc.pa,isPk_and ha.pb,rfl,fun j hj h=>?_,fun j hj h=>?_⟩
   . have h : (a.a|||c.a).testBit (5 * j)=true:=h
     rw [Nat.testBit_or,Bool.or_eq_true] at h
     rw [opW_s,and_op]
     rcases h with h | h
     . rw [ha.ca j hj h];simp [op]
     . rw [hc.ca j hj h];simp [op]
   . have h : (a.b&&&c.b).testBit (5 * j)=true:=h
     rw [Nat.testBit_and,Bool.and_eq_true] at h
     rw [opW_s,and_op,ha.cb j hj h.1,hc.cb j hj h.2,op_self]
 . refine ⟨isPk_and ha.pa,isPk_or ha.pb hc.pb,rfl,fun j hj h=>?_,fun j hj h=>?_⟩
   . have h : (a.a&&&c.a).testBit (5 * j)=true:=h
     rw [Nat.testBit_and,Bool.and_eq_true] at h
     rw [opW_s,and_op,ha.ca j hj h.1,hc.ca j hj h.2,op_self]
   . have h : (a.b|||c.b).testBit (5 * j)=true:=h
     rw [Nat.testBit_or,Bool.or_eq_true] at h
     rw [opW_s,and_op]
     rcases h with h | h
     . rw [ha.cb j hj h];apply Nat.eq_of_testBit_eq;intro i;simp [op]
     . rw [hc.cb j hj h];apply Nat.eq_of_testBit_eq;intro i;simp [op]
lemma op_good {l x y : ℕ} (d : Bool) (hx : Good l x) (hy : Good l y) : Good l (op d x y):= by
 refine ⟨fun i j h h1 h2=>?_,fun i j h h1 h2=>?_⟩
 . rw [op_bit,op_bit,hx.1 i j h h1 h2,hy.1 i j h h1 h2]
 . rw [op_bit,op_bit,hx.2 i j h h1 h2,hy.2 i j h h1 h2]
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c&&&c.c=pk P.length (fun j=>fl a j * fl c j):= by
 rw [pk_of (isPk_and (y:=c.c) ha.pc)]
 refine pCg fun j _=>?_
 rw [Nat.testBit_and];unfold fl;cases a.c.testBit (5 * j)<;>cases c.c.testBit (5 * j)<;>rfl
lemma fl_pk {P : List ℕ} {a : W} (ha : WOk P a) : a.c=pk P.length (fl a):=pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
  (hs : StOk P T l (k+1) z v S) (hm : Min R m T (k'+1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
  (hl : Live R m T k' t S') (ha : a∈v) (hc : c∈v) (hka : ka=decide (a.s∈S')) (hkc : kc=decide (c.s∈S'))
  (hsh : Shape (opW d' a c) a c v ka kc r) :
  StOk P T l k (z+(a.c&&&c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
  Nat.beq (Nat.land (z+(a.c&&&c.c) - (opW d' a c).c) g) g=true ∧
  (ka=true -> Nat.beq (Nat.land (z+(a.c&&&c.c) - (opW d' a c).c - a.c) g) g=true):= by
 obtain ⟨b,hb15,hcl,hz⟩:=hs.bud
 have hle:=cLe X hs.rep hs.wok hcl hm (by omega)
 have hab : a.s≠c.s:=hb.1
 have hfr:=hb.fresh hl hm.2
 have hfS : (opW d' a c).s ∉ S:= by rw [opW_s];exact fun h=>hfr (sub_C _ _ (by simpa using h))
 have wa:=hs.wok a ha;have wc:=hs.wok c hc
 have wo:=opW_ok d' wa wc
 have hrep : Rep r S':= by
  refine hsh.rep hs.rep ha hc hab hfS fun x=>?_
  obtain ⟨_,U,e1,e2,_⟩:=hb
  rw [opW_s] at hfS ⊢
  rw [e2,Finset.mem_insert]
  constructor
  . rintro (h | h)
    . exact Or.inl h
    . refine Or.inr ⟨by rw [e1];simp [h],?_,?_⟩
      . rintro rfl;rw [hka,e2];simp [h]
      . rintro rfl;rw [hkc,e2];simp [h]
  . rintro (h | ⟨h,f1,f2⟩)
    . exact Or.inl h
    . rw [e1] at h;simp only [Finset.mem_insert] at h
      rcases h with h | h | h
      . have:=f1 h;rw [hka,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      . have:=f2 h;rw [hkc,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      . exact Or.inr h
 have hwok : ∀ w∈r,WOk P w:=fun w hw=>(hsh.mem hw).elim (fun e=>e▸wo) (hs.wok w)
 have hgood : ∀ w∈r,Good l w.s:=fun w hw=>by
  rcases hsh.mem hw with rfl | h
  . rw [opW_s];exact op_good _ (hs.good a ha) (hs.good c hc)
  . exact hs.good w h
 let b' : ℕ -> ℕ:=fun j=>b j - max (fl a j) (fl c j)
 have hcl' : Cl P T k b' S':= by
  intro j hj q hq hsol
  have hl1:=hle j hj
  have h2:=cnt_two ha hc hs.rep.1 hab j
  simp only [b'] at hq
  by_cases hkill : a.c.testBit (5 * j)=true∨c.c.testBit (5 * j)=true
  . refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
    have : 1 ≤ max (fl a j) (fl c j):= by
     rcases hkill with h | h<;>simp [fl,h]
    have:=fl_le a j;have:=fl_le c j;omega
  . push Not at hkill
    refine hcl j hj (q+1) ?_ (hb.im hsol)
    have e1 : fl a j=0:= by simp [fl,hkill.1]
    have e2 : fl c j=0:= by simp [fl,hkill.2]
    rw [e1,e2] at hq;simp at hq;omega
 have hmin:=hb.min hl hm.2
 have hle':=cLe X hrep hwok hcl' hmin hk
 have num : ∀ j < P.length,1 ≤ 16+b j - cnt v j+fl a j * fl c j∧fl (opW d' a c) j ≤ 1 ∧
   16 ≤ 16+b j - cnt v j+fl a j * fl c j - fl (opW d' a c) j∧16+b j - cnt v j+fl a j * fl c j - fl (opW d' a c) j < 32 ∧
   16+b j - cnt v j+fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0)=16+b' j - cnt r j:= by
  intro j hj
  have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_two ha hc hs.rep.1 hab j;have q4:=hb15 j hj
  have q5:=hsh.cnt j;have q6:=fl_le a j;have q7:=fl_le c j;have q8:=fl_le (opW d' a c) j
  simp only [b'] at q2 ⊢
  generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (opW d' a c) j=fo at *
  interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5 ⊢<;>omega
 have e1 : z+(a.c&&&c.c) - (opW d' a c).c=pk P.length (fun j=>16+b j - cnt v j+fl a j * fl c j - fl (opW d' a c) j):= by
  rw [hz,fl_and wa,fl_pk wo,pk_add,pSb]
  intro j hj;have:=num j hj;omega
 have hspok : ∀ w∈r,SpOk l w:=fun w hw=>by
  rcases hsh.mem hw with rfl | hw;exact oWs d' (hs.spok a ha) (hs.spok c hc);exact hs.spok w hw
 refine ⟨⟨hrep,hwok,hgood,hspok,b',fun j hj=>?_,hcl',?_⟩,?_,?_⟩
 . have:=hb15 j hj;simp only [b'];omega
 . rw [e1]
   have ea : (bif ka then a.c else 0)=pk P.length (fun j=>bif ka then fl a j else 0):= by
    cases ka
    . simp [pk]
    . exact fl_pk wa
   have ec : (bif kc then c.c else 0)=pk P.length (fun j=>bif kc then fl c j else 0):= by
    cases kc
    . simp [pk]
    . exact fl_pk wc
   have le1 : ∀ j,(bif ka then fl a j else 0) ≤ 1:=fun j=>by cases ka<;>simp [fl_le]
   have le2 : ∀ j,(bif kc then fl c j else 0) ≤ 1:=fun j=>by cases kc<;>simp [fl_le]
   rw [ea,ec,pSb,pSb]
   . exact pCg fun j hj=>(num j hj).2.2.2.2
   . intro j hj;have:=num j hj;have:=le1 j;have:=le2 j;omega
   . intro j hj;have:=num j hj;have:=le1 j;omega
 . rw [e1,nl,X.hg,pk_guard];· simp
   intro j hj;have:=num j hj;omega
 . intro hka_t;subst hka_t
   rw [e1,fl_pk wa,pSb (fun j hj=>by have:=num j hj;have:=fl_le a j;omega),nl,X.hg,pk_guard];· simp
   intro j hj;have q2:=hle' j hj;have q4:=hb15 j hj;have q6:=fl_le a j;have q7:=fl_le c j
   have hn:=num j hj;simp only [b',Bool.cond_true] at q2 hn;cases kc<;>simp only [Bool.cond_true,Bool.cond_false] at hn<;>omega
lemma drop_ok {k' t : ℕ} {v : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {i : ℕ} (hr : Rep v S)
  (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S')
  (ha : a∈v) (hk : a.s ∉ S')
  (hu : (Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i=true) :
  bif d' then c.s.testBit (NN+i)=false else c.s.testBit i=true:= by
 obtain ⟨hli,u1,u2⟩:=uq_of hr ha hu
 obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i hli
 obtain ⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2
 have hac : c.s≠a.s:=hb.1.symm
 have hsub:=hb.sub.2.2 hw
 rw [Finset.mem_insert] at hsub
 have hg : sepb NN (pos' t) (op d' a.s c.s) i=true:= by
  rcases hsub with rfl | h
  . exact hs
  . have:=u2 w h (fun e=>hk (e▸hw))
    rw [this] at hs;simp at hs
 have hcn:=u2 c.s hb.sub.2.1 hac
 revert hg hcn u1
 unfold sepb;simp only [op_bit]
 cases pos' t<;>cases d'<;>cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>cases c.s.testBit i <;>
  cases c.s.testBit (NN+i)<;>simp
end sound
lemma tGs (d : Bool) (l : ℕ) (v : List W) (i : ℕ) (hl : l.testBit i=false) :
  ∀ a b,a.testBit i=false -> b.testBit i=false -> (tGo d l v a b).testBit i=false:= by
 induction v with
 | nil=>intro a b _ hb;exact hb
 | cons w v ih =>
  intro a b ha hb
  change (tGo d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)))).testBit i=false
  have hsp : (sp d l w.s).testBit i=false:= by rw [sp_bit,hl];rfl
  exact ih _ _ (by simp [no,ha,hsp]) (by simp [no,nl,hb,ha])
lemma wSb (d : Bool) (l : ℕ) (v : List W) (i : ℕ) : (wst d l v).testBit i=true -> l.testBit i=true:= by
 intro h;by_contra hl;rw [Bool.not_eq_true] at hl
 have ht : (twice d l v).testBit i=false:=tGs d l v i hl 0 0 (by simp) (by simp)
 change (l^^^twice d l v).testBit i=true at h
 rw [Nat.testBit_xor,hl,ht] at h;simp at h
lemma sLo (d : Bool) (l o s : ℕ) (ho : ∀ i,o.testBit i=true -> l.testBit i=true) :
  Nat.land (sp d l s) o=Bool.rec (motive:=fun _=>ℕ)
   ((fun a=>Nat.xor a (Nat.land a (Nat.shiftRight s NN))) (Nat.land s o))
   (Nat.land (Nat.xor s (Nat.shiftRight s NN)) o) d:= by
 apply Nat.eq_of_testBit_eq;intro i
 cases hoi : o.testBit i with
 | false=>cases d<;>simp [nl,nx,hoi]
 | true =>
  have hli:=ho i hoi
  cases d<;>simp [nl,nx,nsr,sp_bit,sepb,hli,hoi] <;>
   cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
def mkx (d : Bool) (l o : ℕ) (w : W) : X:=⟨w,w.s,w.p,w.q,Nat.land (sp d l w.s) o⟩
lemma mXo {d : Bool} {l o : ℕ} {v : List W} (hv : ∀ w∈v,SpOk l w) :
  mkX d l o v=v.map (mkx d l o):= by
 induction v with
 | nil=>rfl
 | cons w t ih =>
  change ⟨w,w.s,w.p,w.q,Nat.land (spW d w) o⟩ :: mkX d l o t=mkx d l o w :: t.map (mkx d l o)
  rw [ih (fun u hu=>hv u (by simp [hu])),spW_eq (hv w (by simp))];rfl
lemma mkX_eq {d : Bool} {l : ℕ} {v : List W} (hv : ∀ w∈v,SpOk l w) :
  mkX d l (wW0 d l v) v=v.map (mkx d l (wst d l v)):= by
 rw [wWe hv];exact mXo hv
lemma f2z {d : Bool} {l o : ℕ} {w : W} (hw : SpOk l w)
  (h0 : Nat.beq (Nat.land w.sp0 o) 0=true)
  (h1 : d=true -> Nat.beq (Nat.land w.spN o) 0=true) :
  flag2 d l o w=AA:= by
 have he0 : Nat.land (sp false l w.s) o=0:= by rw [← hw.es0];exact Nat.eq_of_beq_eq_true h0
 unfold flag2;dsimp only;rw [he0,Nat.beq_refl];cases d
 . exact Nat.zero_add AA
 . dsimp only;unfold flag
   have hsp1 : Nat.land (sp true l w.s) o=0:= by
    rw [← spW_eq hw true]
    have he1 : Nat.land w.spN o=0:=Nat.eq_of_beq_eq_true (h1 rfl)
    apply Nat.eq_of_testBit_eq;intro i
    have b0:=congrArg (fun n=>n.testBit i) he0
    have b1:=congrArg (fun n=>n.testBit i) he1
    rw [← hw.es0] at b0
    simp only [spW,nl,no,Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit] at b0 b1 ⊢
    cases hb0 : w.sp0.testBit i<;>cases hb1 : w.spN.testBit i<;>cases ho : o.testBit i<;>simp_all
   rw [hsp1];exact Nat.zero_add AA
lemma f2N {l o : ℕ} {w : W} (hw : SpOk l w) (h0 : Nat.beq (Nat.land w.sp0 o) 0=true) :
  Nat.add (Nat.land w.spN o) AA=flag2 true l o w:= by
 have he0 : Nat.land (sp false l w.s) o=0:= by rw [← hw.es0];exact Nat.eq_of_beq_eq_true h0
 unfold flag2;dsimp only;rw [he0,Nat.beq_refl];dsimp only;unfold flag
 congr 1;rw [← spW_eq hw true]
 apply Nat.eq_of_testBit_eq;intro i
 have b0:=congrArg (fun n=>n.testBit i) he0;rw [← hw.es0] at b0
 simp only [spW,nl,no,Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit] at b0 ⊢
 cases hb0 : w.sp0.testBit i<;>cases hb1 : w.spN.testBit i<;>cases ho : o.testBit i<;>simp_all
lemma fWe {d : Bool} {l o : ℕ} {v : List W} (hv : ∀ w∈v,SpOk l w) :
  fLW d o v=(v.filter (fun w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0))).map (fun w=>flag2 d l o w):= by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  have hw:=hv w (by simp)
  have ih':=ih (fun u hu=>hv u (by simp [hu]))
  change Bool.rec (motive:=fun _=>List Nat) (Nat.add (Nat.land w.sp0 o) AA :: fLW d o v)
   (Bool.rec (motive:=fun _=>List Nat) (fLW d o v)
    (Bool.rec (motive:=fun _=>List Nat) (Nat.add (Nat.land w.spN o) AA :: fLW d o v) (fLW d o v) (Nat.beq (Nat.land w.spN o) 0)) d)
   (Nat.beq (Nat.land w.sp0 o) 0)=_
  rw [ih']
  cases h0 : Nat.beq (Nat.land w.sp0 o) 0 with
  | false =>
   simp only [List.filter_cons,h0,Bool.not_false,Bool.true_or,Bool.cond_true,List.map_cons]
   congr 1;dsimp only;unfold flag2;dsimp only;rw [← hw.es0,h0];cases d<;>rfl
  | true =>
   cases d with
   | false=>simp only [List.filter_cons,h0,Bool.not_true,Bool.false_and,Bool.or_self,Bool.cond_false];rfl
   | true =>
    cases h1 : Nat.beq (Nat.land w.spN o) 0 with
    | true=>simp only [List.filter_cons,h0,h1,Bool.not_true,Bool.and_false,Bool.or_self,Bool.cond_false];rfl
    | false =>
     simp only [List.filter_cons,h0,h1,Bool.not_true,Bool.not_false,Bool.true_and,Bool.false_or,Bool.cond_true,List.map_cons]
     congr 1;exact f2N hw h0
lemma rWf {d : Bool} {l o : ℕ} {v : List W} {m : List ℕ} (hv : ∀ w∈v,SpOk l w)
  (hr : v.Pairwise (fun a b=>hit (flag d l o b) (flag d l o a)=false))
  (hm : ∀ f∈m,∀ w∈v,hit f (flag d l o w)=false) :
  rUW d o v m=false:= by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw [List.pairwise_cons] at hr
  have hw:=hv w (by simp)
  have hv' : ∀ u∈v,SpOk l u:=fun u hu=>hv u (by simp [hu])
  change Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) (rUW d o v (Nat.add (Nat.land (spW d w) o) AA :: m)) true (hits (Nat.add (Nat.land (spW d w) o) AA) m))
   (rUW d o v m) (Nat.beq (Nat.land (spW d w) o) 0)=false
  cases hu : Nat.beq (Nat.land (spW d w) o) 0 with
  | true=>exact ih hv' hr.2 (fun f hf u hu'=>hm f hf u (by simp [hu']))
  | false =>
   have ef : Nat.add (Nat.land (spW d w) o) AA=flag d l o w:= by rw [spW_eq hw];rfl
   rw [ef,hits_false (fun f hf=>by rw [hit_symm];exact hm f hf w (by simp))]
   exact ih hv' hr.2 (fun f hf u hu'=>by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    . rw [hit_symm];exact hr.1 u hu'
    . exact hm f hf u (by simp [hu']))
lemma htK {f : ℕ} {m : List ℕ} (h : hits f m=true) : ∃ e∈m,hit f e=true:= by
 induction m with
 | nil=>simp [hits] at h
 | cons e m ih =>
  change (Bool.rec (motive:=fun _=>Bool) (hits f m) true (hit f e) : Bool)=true at h
  cases h1 : hit f e with
  | true=>exact ⟨e,by simp,h1⟩
  | false=>rw [h1] at h;obtain ⟨x,hx,hh⟩:=ih h;exact ⟨x,by simp [hx],hh⟩
lemma iNf {xs : List ℕ} (h : iN0 xs=false) : xs≠[]:= by cases xs<;>simp [iN0] at h ⊢
lemma i1f {xs : List ℕ} (h : iL1 xs=false) : 2 ≤ xs.length:= by
 rcases xs with _ | ⟨_,_ | _⟩<;>simp [iL1,iN0] at h ⊢
lemma app_eq (x y : List ℕ) : app x y=x ++ y:= by
 induction x with | nil=>rfl | cons a r ih=>change a :: app r y=a :: (r ++ y);rw [ih]
def CWo (F0 : W -> ℕ) (col : ℕ -> ℕ) (c : Cm) (A B : List W) : Prop :=
 c.a=A.map F0∧c.b=B.map F0 ∧
 (∃ κ : ℕ,κ ≤ 1∧(∀ u∈A,col u.s=κ)∧(∀ u∈B,col u.s=1 - κ)) ∧
 (B=[] -> A.length=1) ∧
 (B≠[] -> (∀ u∈A,∃ v∈B,hit (F0 u) (F0 v)=true)∧(∀ v∈B,∃ u∈A,hit (F0 u) (F0 v)=true))
def CLo (F0 : W -> ℕ) (r : List W) (col : ℕ -> ℕ) (cs : List Cm) : Prop :=
 ∃ ws : List (List W × List W),
  List.Forall₂ (fun c p=>CWo F0 col c p.1 p.2) cs ws ∧
  (ws.flatMap (fun p=>p.1 ++ p.2)).Nodup ∧
  (∀ w∈ws.flatMap (fun p=>p.1 ++ p.2),w∈r)
lemma jRs {F0 : W -> ℕ} {r : List W} {col : ℕ -> ℕ} {w : W}
  (hwc : col w.s ≤ 1) (hwr : ∀ w'∈r,hit (F0 w) (F0 w')=true -> col w.s≠col w'.s) :
  ∀ (cs : List Cm) (S O : List ℕ) (Q : List Cm) (A0 B0 : List W) (wsC wsQ : List (List W × List W)),
  List.Forall₂ (fun c p=>CWo F0 col c p.1 p.2) cs wsC →
  List.Forall₂ (fun c p=>CWo F0 col c p.1 p.2) Q wsQ →
  S=A0.map F0 -> O=B0.map F0 →
  (∀ u∈A0,col u.s=col w.s) -> (∀ u∈B0,col u.s=1 - col w.s) →
  w∈A0 -> (B0=[] -> A0=[w]) →
  (B0≠[] -> (∀ u∈A0,∃ v∈B0,hit (F0 u) (F0 v)=true)∧(∀ v∈B0,∃ u∈A0,hit (F0 u) (F0 v)=true)) →
  (A0 ++ B0 ++ wsC.flatMap (fun p=>p.1 ++ p.2) ++ wsQ.flatMap (fun p=>p.1 ++ p.2)).Nodup →
  (∀ u∈A0 ++ B0,u∈w :: r) →
  (∀ u∈wsC.flatMap (fun p=>p.1 ++ p.2),u∈r) →
  (∀ u∈wsQ.flatMap (fun p=>p.1 ++ p.2),u∈r) →
  ∃ cs',CLo F0 (w :: r) col cs'∧∀ k,jRN k (F0 w) cs S O Q=k cs':= by
 classical
 intro cs;induction cs with
 | nil =>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW
  refine ⟨⟨S,O⟩ :: Q,⟨(A0,B0) :: wsQ,List.Forall₂.cons ⟨hS,hO,⟨col w.s,hwc,hAc,hBc⟩,fun h=>by rw [hB0eq h];rfl,hAB⟩ hqW,?_,?_⟩,fun k=>rfl⟩
  . simpa [List.flatMap_cons,List.append_assoc] using hnd
  . intro u hu;simp only [List.flatMap_cons,List.mem_append] at hu
    rcases hu with (h | h) | h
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
   have hCar : ∀ u∈Ca,u∈r:=fun u hu=>hCr u (by simp [List.flatMap_cons,hu])
   have hCbr : ∀ u∈Cb,u∈r:=fun u hu=>hCr u (by simp [List.flatMap_cons,hu])
   have hA_col : hits (F0 w) c.a=true -> ∃ (k1 : ℕ),∃ u0∈Ca,hit (F0 w) (F0 u0)=true:= by
    intro h;rw [hca] at h;obtain ⟨e,he,hhit⟩:=htK h
    obtain ⟨u0,hu0,rfl⟩:=List.mem_map.1 he
    exact ⟨col u0.s,u0,hu0,hhit⟩
   have hB_col : hits (F0 w) c.b=true -> ∃ (k2 : ℕ),∃ u0∈Cb,hit (F0 w) (F0 u0)=true:= by
    intro h;rw [hcb] at h;obtain ⟨e,he,hhit⟩:=htK h
    obtain ⟨u0,hu0,rfl⟩:=List.mem_map.1 he
    exact ⟨col u0.s,u0,hu0,hhit⟩
   have hstep : ∀ k,jRN k (F0 w) (c :: cs) S O Q =
     Bool.rec (motive:=fun _=>Nat)
      (Bool.rec (motive:=fun _=>Nat) (jRN k (F0 w) cs S O (c :: Q)) (jRN k (F0 w) cs (app c.a S) (app c.b O) Q) (hits (F0 w) c.b))
      (Bool.rec (motive:=fun _=>Nat) (jRN k (F0 w) cs (app c.b S) (app c.a O) Q) 0 (hits (F0 w) c.b)) (hits (F0 w) c.a):=fun _=>rfl
   set rest:=wsC.flatMap (fun p=>p.1 ++ p.2) ++ wsQ.flatMap (fun p=>p.1 ++ p.2)
   have hnd0 : (A0 ++ B0 ++ Ca ++ Cb ++ rest).Nodup:= by simpa [rest,List.flatMap_cons,List.append_assoc] using hnd
   cases h1 : hits (F0 w) c.a with
   | true =>
    obtain ⟨k1,u0,hu0,hwu0⟩:=hA_col h1
    have hκne : col w.s≠κ:= by have:=hwr u0 (hCar u0 hu0) hwu0;rwa [hκa u0 hu0] at this
    cases h2 : hits (F0 w) c.b with
    | true =>
     obtain ⟨k2,u1,hu1,hwu1⟩:=hB_col h2
     have:=hwr u1 (hCbr u1 hu1) hwu1;rw [hκb u1 hu1] at this;omega
    | false =>
     have hperm1 : (A0 ++ B0 ++ Ca ++ Cb ++ rest).Perm ((Cb ++ A0) ++ (Ca ++ B0) ++ rest):= by
      have p1 : (A0 ++ B0 ++ Ca ++ Cb).Perm ((Cb ++ A0) ++ (Ca ++ B0)):= by
       rw [List.perm_iff_count];intro x;simp [List.count_append];omega
      exact p1.append_right rest
     have hnd' : ((Cb ++ A0) ++ (Ca ++ B0) ++ wsC.flatMap (fun p=>p.1 ++ p.2) ++ wsQ.flatMap (fun p=>p.1 ++ p.2)).Nodup:= by
      have:=hperm1.nodup_iff.1 hnd0;simpa [rest,List.append_assoc] using this
     obtain ⟨cs',hok,heq⟩:=ih (app c.b S) (app c.a O) Q (Cb ++ A0) (Ca ++ B0) wsC wsQ hcsW hqW
      (by rw [app_eq,hcb,hS,List.map_append]) (by rw [app_eq,hca,hO,List.map_append])
      (fun u hu=>by simp only [List.mem_append] at hu;rcases hu with hu | hu;have:=hκb u hu;omega;exact hAc u hu)
      (fun u hu=>by simp only [List.mem_append] at hu;rcases hu with hu | hu;have:=hκa u hu;omega;exact hBc u hu)
      (by simp [hwA])
      (fun hnil=>absurd (List.mem_append_left B0 hu0) (by rw [hnil];simp))
      (fun _=>⟨fun u hu=>by
        simp only [List.mem_append] at hu
        rcases hu with hu | hu
        . obtain ⟨v,hv,hhv⟩:=(hCab (List.ne_nil_of_mem hu)).2 u hu
          exact ⟨v,by simp [hv],by rwa [hit_symm]⟩
        . by_cases hB0 : B0=[]
          . have huw : u=w:= by rw [hB0eq hB0] at hu;simpa using hu
            exact ⟨u0,by simp [hu0],huw▸hwu0⟩
          . obtain ⟨v,hv,hhv⟩:=(hAB hB0).1 u hu;exact ⟨v,by simp [hv],hhv⟩,
       fun v hv=>by
        simp only [List.mem_append] at hv
        rcases hv with hv | hv
        . by_cases hCb : Cb=[]
          . have hCa1:=hCb0 hCb
            rcases Ca with _ | ⟨x,_ | _⟩
            . simp at hCa1
            . have hvx : v=x:= by simpa using hv
              have hu0x : u0=x:= by simpa using hu0
              exact ⟨w,by simp [hwA],by rw [hvx,← hu0x];exact hwu0⟩
            . simp at hCa1
          . obtain ⟨u,hu,hhu⟩:=(hCab hCb).1 v hv
            exact ⟨u,by simp [hu],by rwa [hit_symm]⟩
        . obtain ⟨u,hu,hhu⟩:=(hAB (List.ne_nil_of_mem hv)).2 v hv
          exact ⟨u,by simp [hu],hhu⟩⟩)
      hnd'
      (fun u hu=>by simp only [List.mem_append] at hu;rcases hu with (h | h) | (h | h);exact List.mem_cons_of_mem _ (hCbr u h);exact hABr u (by simp [h]);exact List.mem_cons_of_mem _ (hCar u h);exact hABr u (by simp [h]))
      (fun u hu=>hCr u (by simp [List.flatMap_cons,hu])) hQr
     exact ⟨cs',hok,fun k=>by rw [hstep,h1,h2];exact heq k⟩
   | false =>
    cases h2 : hits (F0 w) c.b with
    | true =>
     obtain ⟨k2,u0,hu0,hwu0⟩:=hB_col h2
     have hCbne : Cb≠[]:=List.ne_nil_of_mem hu0
     have hκeq : col w.s=κ:= by have:=hwr u0 (hCbr u0 hu0) hwu0;rw [hκb u0 hu0] at this;omega
     have hperm2 : (A0 ++ B0 ++ Ca ++ Cb ++ rest).Perm ((Ca ++ A0) ++ (Cb ++ B0) ++ rest):= by
      have p2 : (A0 ++ B0 ++ Ca ++ Cb).Perm ((Ca ++ A0) ++ (Cb ++ B0)):= by
       rw [List.perm_iff_count];intro x;simp [List.count_append];omega
      exact p2.append_right rest
     have hnd' : ((Ca ++ A0) ++ (Cb ++ B0) ++ wsC.flatMap (fun p=>p.1 ++ p.2) ++ wsQ.flatMap (fun p=>p.1 ++ p.2)).Nodup:= by
      have:=hperm2.nodup_iff.1 hnd0;simpa [rest,List.append_assoc] using this
     obtain ⟨cs',hok,heq⟩:=ih (app c.a S) (app c.b O) Q (Ca ++ A0) (Cb ++ B0) wsC wsQ hcsW hqW
      (by rw [app_eq,hca,hS,List.map_append]) (by rw [app_eq,hcb,hO,List.map_append])
      (fun u hu=>by simp only [List.mem_append] at hu;rcases hu with hu | hu;have:=hκa u hu;omega;exact hAc u hu)
      (fun u hu=>by simp only [List.mem_append] at hu;rcases hu with hu | hu;have:=hκb u hu;omega;exact hBc u hu)
      (by simp [hwA])
      (fun hnil=>absurd (List.mem_append_left B0 hu0) (by rw [hnil];simp))
      (fun _=>⟨fun u hu=>by
        simp only [List.mem_append] at hu
        rcases hu with hu | hu
        . obtain ⟨v,hv,hhv⟩:=(hCab hCbne).1 u hu;exact ⟨v,by simp [hv],hhv⟩
        . by_cases hB0 : B0=[]
          . have huw : u=w:= by rw [hB0eq hB0] at hu;simpa using hu
            exact ⟨u0,by simp [hu0],huw▸hwu0⟩
          . obtain ⟨v,hv,hhv⟩:=(hAB hB0).1 u hu;exact ⟨v,by simp [hv],hhv⟩,
       fun v hv=>by
        simp only [List.mem_append] at hv
        rcases hv with hv | hv
        . obtain ⟨u,hu,hhu⟩:=(hCab hCbne).2 v hv;exact ⟨u,by simp [hu],hhu⟩
        . obtain ⟨u,hu,hhu⟩:=(hAB (List.ne_nil_of_mem hv)).2 v hv;exact ⟨u,by simp [hu],hhu⟩⟩)
      hnd'
      (fun u hu=>by simp only [List.mem_append] at hu;rcases hu with (h | h) | (h | h);exact List.mem_cons_of_mem _ (hCar u h);exact hABr u (by simp [h]);exact List.mem_cons_of_mem _ (hCbr u h);exact hABr u (by simp [h]))
      (fun u hu=>hCr u (by simp [List.flatMap_cons,hu])) hQr
     exact ⟨cs',hok,fun k=>by rw [hstep,h1,h2];exact heq k⟩
    | false =>
     have hperm3 : (A0 ++ B0 ++ Ca ++ Cb ++ rest).Perm (A0 ++ B0 ++ wsC.flatMap (fun p=>p.1 ++ p.2) ++ (Ca ++ Cb) ++ wsQ.flatMap (fun p=>p.1 ++ p.2)):= by
      rw [List.perm_iff_count];intro x;simp [rest,List.count_append];omega
     have hnd' : (A0 ++ B0 ++ wsC.flatMap (fun p=>p.1 ++ p.2) ++ ((Ca,Cb) :: wsQ).flatMap (fun p=>p.1 ++ p.2)).Nodup:= by
      have:=hperm3.nodup_iff.1 hnd0;simpa [List.flatMap_cons,List.append_assoc] using this
     obtain ⟨cs',hok,heq⟩:=ih S O (c :: Q) A0 B0 wsC ((Ca,Cb) :: wsQ) hcsW
      (List.Forall₂.cons ⟨hca,hcb,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩ hqW)
      hS hO hAc hBc hwA hB0eq hAB hnd' hABr
      (fun u hu=>hCr u (by simp [List.flatMap_cons,hu]))
      (fun u hu=>by simp only [List.flatMap_cons,List.mem_append] at hu;rcases hu with (h | h) | h;exact hCar u h;exact hCbr u h;exact hQr u h)
     exact ⟨cs',hok,fun k=>by rw [hstep,h1,h2];exact heq k⟩
lemma bRs {F0 : W -> ℕ} {col : ℕ -> ℕ} : ∀ (v r : List W) (cs : List Cm),
  (∀ w∈v,col w.s ≤ 1) -> CLo F0 r col cs →
  (v ++ r).Nodup →
  (∀ w∈v,∀ w'∈r,hit (F0 w) (F0 w')=true -> col w.s≠col w'.s) →
  v.Pairwise (fun a b=>hit (F0 b) (F0 a)=true -> col b.s≠col a.s) →
  ∃ cs',CLo F0 (v ++ r) col cs'∧bRN (v.map F0) cs=(bif sNG cs' false then 1 else 2):= by
 intro v;induction v with
 | nil=>intro r cs _ hok _ _ _;exact ⟨cs,hok,by simp only [List.map_nil,bRN];cases sNG cs false<;>rfl⟩
 | cons w v ih =>
  intro r cs h1 hok hnd h3 h4
  rw [List.pairwise_cons] at h4
  obtain ⟨ws,hcw,hwsnd,hwsr⟩:=hok
  have hnd_vr : w ∉ v∧w ∉ r∧(v ++ r).Nodup:= by
   have h1':=List.nodup_cons.1 hnd
   exact ⟨fun hv=>h1'.1 (List.mem_append_left r hv),fun hr=>h1'.1 (List.mem_append_right v hr),h1'.2⟩
  have hw_not_ws : w ∉ ws.flatMap (fun p : List W × List W=>p.1 ++ p.2):=fun h=>hnd_vr.2.1 (hwsr w h)
  have hnd_j : ([w] ++ [] ++ ws.flatMap (fun p : List W × List W=>p.1 ++ p.2) ++ ([] : List (List W × List W)).flatMap (fun p : List W × List W=>p.1 ++ p.2)).Nodup:= by
   simpa using List.nodup_cons.2 ⟨hw_not_ws,hwsnd⟩
  obtain ⟨cs1,hok1,heq1⟩:=jRs (F0:=F0) (r:=r) (col:=col) (w:=w) (h1 w (by simp)) (h3 w (by simp))
   cs [F0 w] [] [] [w] [] ws [] hcw List.Forall₂.nil rfl rfl
   (by simp) (by simp) (by simp) (fun _=>rfl) (by simp) hnd_j (by simp) hwsr (by simp)
  have hnd2 : (v ++ (w :: r)).Nodup:=(List.perm_middle (l₁:=v) (l₂:=r) (a:=w)).symm.nodup_iff.1 hnd
  obtain ⟨cs2,hok2,heq2⟩:=ih (w :: r) cs1 (fun x hx=>h1 x (by simp [hx])) hok1 hnd2
   (fun x hx w' hw'=>by
    simp only [List.mem_cons] at hw';rcases hw' with rfl | hw'
    . exact h4.1 x hx
    . exact h3 x (by simp [hx]) w' hw') h4.2
  obtain ⟨ws2,hcw2,hndws2,hmem2⟩:=hok2
  refine ⟨cs2,⟨ws2,hcw2,hndws2,fun u hu=>by
   have:=hmem2 u hu;simp only [List.mem_append,List.mem_cons] at this ⊢
   rcases this with h | rfl | h;exact Or.inl (Or.inr h);exact Or.inl (Or.inl rfl);exact Or.inr h⟩,?_⟩
  change jRN (bRN (v.map F0)) (F0 w) cs [F0 w] [] []=_
  rw [heq1,heq2]
lemma sCEa {F0 : W -> ℕ} {col : ℕ -> ℕ} {c : Cm} {A B : List W}
  (hok : CWo F0 col c A B) (hB : B≠[]) (wa : W) (hnot : wa ∉ A ++ B) :
  ∃ p q : W,p∈A ++ B∧q∈A ++ B∧p≠q∧p≠wa∧q≠wa∧hit (F0 p) (F0 q)=true:= by
 obtain ⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=hok
 obtain ⟨y,hy⟩:=List.exists_mem_of_ne_nil B hB
 obtain ⟨x,hx,hxy⟩:=(hAB hB).2 y hy
 have hne : x≠y:=fun e=>by have h1:=hκa x hx;have h2:=hκb y hy;rw [e] at h1;omega
 exact ⟨x,y,by simp [hx],by simp [hy],hne,fun e=>hnot (by simp [e▸hx]),fun e=>hnot (by simp [e▸hy]),hxy⟩
lemma sCE2 {F0 : W -> ℕ} {col : ℕ -> ℕ} {c : Cm} {A B : List W}
  (hok : CWo F0 col c A B) (hnd : (A ++ B).Nodup) (hA2 : 2 ≤ A.length) (hB2 : 2 ≤ B.length) (wa : W) :
  ∃ p q : W,p∈A ++ B∧q∈A ++ B∧p≠q∧p≠wa∧q≠wa∧hit (F0 p) (F0 q)=true:= by
 obtain ⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=hok
 have hBne : B≠[]:= by intro e;rw [e] at hB2;simp at hB2
 have hndA : A.Nodup:=(List.nodup_append.1 hnd).1
 have hndB : B.Nodup:=(List.nodup_append.1 hnd).2.1
 have hdisj : ∀ x∈A,x ∉ B:=fun x hx hB=>(List.nodup_append.1 hnd).2.2 x hx x hB rfl
 by_cases hwa : wa∈A
 . rcases A with _ | ⟨x1,_ | ⟨x2,At⟩⟩
   . simp at hA2
   . simp at hA2
   . have h12 : x1≠x2:=fun e=>(List.nodup_cons.1 hndA).1 (by simp [e])
     obtain ⟨x,hx,hxw⟩ : ∃ x∈x1 :: x2 :: At,x≠wa:= by
      by_cases h : x1=wa;exact ⟨x2,by simp,fun e=>h12 (h.trans e.symm)⟩;exact ⟨x1,by simp,h⟩
     obtain ⟨y,hy,hxy⟩:=(hAB hBne).1 x hx
     exact ⟨x,y,List.mem_append_left _ hx,List.mem_append_right _ hy,fun e=>hdisj x hx (e▸hy),hxw,fun e=>hdisj wa hwa (e▸hy),hxy⟩
 . rcases B with _ | ⟨y1,_ | ⟨y2,Bt⟩⟩
   . simp at hB2
   . simp at hB2
   . have h12 : y1≠y2:=fun e=>(List.nodup_cons.1 hndB).1 (by simp [e])
     obtain ⟨y,hy,hyw⟩ : ∃ y∈y1 :: y2 :: Bt,y≠wa:= by
      by_cases h : y1=wa;exact ⟨y2,by simp,fun e=>h12 (h.trans e.symm)⟩;exact ⟨y1,by simp,h⟩
     obtain ⟨x,hx,hxy⟩:=(hAB hBne).2 y hy
     exact ⟨x,y,List.mem_append_left _ hx,List.mem_append_right _ hy,fun e=>hdisj x hx (e▸hy),fun e=>hwa (e▸hx),hyw,hxy⟩
lemma sNGf {F0 : W -> ℕ} {r : List W} {col : ℕ -> ℕ} :
  ∀ (cs : List Cm) (ws : List (List W × List W)) (s : Bool) (wa : W),
  List.Forall₂ (fun c p=>CWo F0 col c p.1 p.2) cs ws →
  (ws.flatMap (fun p=>p.1 ++ p.2)).Nodup →
  (∀ w∈ws.flatMap (fun p=>p.1 ++ p.2),w∈r) →
  (s=true -> ∃ c0 A0 B0,CWo F0 col c0 A0 B0∧B0≠[]∧(∀ u∈A0 ++ B0,u∈r)∧(∀ u∈A0 ++ B0,u ∉ ws.flatMap (fun p=>p.1 ++ p.2))) →
  sNG cs s=false →
  ∃ p q : W,p∈r∧q∈r∧p≠q∧p≠wa∧q≠wa∧hit (F0 p) (F0 q)=true:= by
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
   have hABr : ∀ u∈A ++ B,u∈r:=fun u hu=>hr u (by rw [List.flatMap_cons];exact List.mem_append_left _ hu)
   have hwsr : ∀ u∈ws.flatMap (fun p=>p.1 ++ p.2),u∈r:=fun u hu=>hr u (by rw [List.flatMap_cons];exact List.mem_append_right _ hu)
   have hdisjAB : ∀ u∈A ++ B,u ∉ ws.flatMap (fun p=>p.1 ++ p.2) :=
    fun u hu hmem=>hnd_sp.2.2 u hu u hmem rfl
   change (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (sNG cs true) (iL1 c.b)) (sNG cs true) (iL1 c.a))
     false s)
    (sNG cs s) (iN0 c.b) : Bool)=false at hst
   cases hnil : iN0 c.b with
   | true =>
    rw [hnil] at hst
    exact ih ws s wa hcsW hnd_sp.2.1 hwsr (fun hs1=>by
     obtain ⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs hs1
     exact ⟨c0,A0,B0,h1,h2,h3,fun u hu hmem=>h4 u hu (by rw [List.flatMap_cons];exact List.mem_append_right _ hmem)⟩) hst
   | false =>
    have hBne : B≠[]:= by intro e;have:=iNf hnil;rw [hc0.2.1,e] at this;exact this rfl
    rw [hnil] at hst
    cases s with
    | true =>
     obtain ⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs rfl
     by_cases hwa0 : wa∈A0 ++ B0
     . have hwa1 : wa ∉ A ++ B:=fun h=>h4 wa hwa0 (by rw [List.flatMap_cons];exact List.mem_append_left _ h)
       obtain ⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=sCEa hc0 hBne wa hwa1
       exact ⟨p,q,hABr p hp,hABr q hq,hpq,hpw,hqw,hh⟩
     . obtain ⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=sCEa h1 h2 wa hwa0
       exact ⟨p,q,h3 p hp,h3 q hq,hpq,hpw,hqw,hh⟩
    | false =>
     dsimp only at hst
     cases ha1 : iL1 c.a with
     | true =>
      rw [ha1] at hst
      exact ih ws true wa hcsW hnd_sp.2.1 hwsr (fun _=>⟨c,A,B,hc0,hBne,hABr,hdisjAB⟩) hst
     | false =>
      rw [ha1] at hst;dsimp only at hst
      cases hb1 : iL1 c.b with
      | true =>
       rw [hb1] at hst
       exact ih ws true wa hcsW hnd_sp.2.1 hwsr (fun _=>⟨c,A,B,hc0,hBne,hABr,hdisjAB⟩) hst
      | false =>
       have hA2 : 2 ≤ A.length:= by have:=i1f ha1;rw [hc0.1,List.length_map] at this;exact this
       have hB2 : 2 ≤ B.length:= by have:=i1f hb1;rw [hc0.2.1,List.length_map] at this;exact this
       obtain ⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=sCE2 hc0 hnd_sp.1 hA2 hB2 wa
       exact ⟨p,q,hABr p hp,hABr q hq,hpq,hpw,hqw,hh⟩
lemma oFe (u s' : ℕ) : oaF u s'=Nat.beq (Nat.xor (Nat.land u s') u) 0:= by
 unfold oaF;rw [bR]
 cases hu : Nat.beq u 0 with
 | true=>have e:=Nat.eq_of_beq_eq_true hu;subst e;simp [nl,nx]
 | false =>
  simp only [Bool.cond_false]
  cases h : Nat.beq (Nat.land u s') u with
  | true =>
   have e : u&&&s'=u:=Nat.eq_of_beq_eq_true h
   symm;change Nat.beq ((u&&&s')^^^u) 0=true;rw [e,Nat.xor_self];rfl
  | false =>
   symm;apply Bool.eq_false_iff.2;intro h0
   have e0 : (u&&&s')^^^u=0:=Nat.eq_of_beq_eq_true h0
   have eq1 : u&&&s'=u:= by
    apply Nat.eq_of_testBit_eq;intro i
    have:=congrArg (fun n=>n.testBit i) e0
    simp only [Nat.testBit_xor,Nat.zero_testBit] at this
    cases h1 : (u&&&s').testBit i<;>cases h2 : u.testBit i<;>simp_all
   rw [show Nat.land u s'=u from eq1,Nat.beq_refl] at h;simp at h
lemma oTe (u q' : ℕ) : oaT u q'=Nat.beq (Nat.land u q') 0:= by
 unfold oaT;rw [bR]
 cases hu : Nat.beq u 0 with
 | true=>have e:=Nat.eq_of_beq_eq_true hu;subst e;simp [nl]
 | false=>rfl
def modeF (n e : ℕ) : (W -> W -> Bool -> Bool -> ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> Bool) -> W -> W -> Bool -> Bool -> ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> Bool :=
 bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (f : ℕ -> List W -> Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (hv : ∀ w∈v,SpOk l w) (go : (X -> X -> Bool) -> List X -> Bool) :
  node f d l m g e n z v go=go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))):= by
 rw [← mkX_eq hv];unfold node modeF
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma mFf {n e : ℕ} {h : W -> W -> Bool -> Bool -> ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> Bool} {a c : W} {da dc : Bool} {s p q x y : ℕ}
  (hf : modeF n e h a c da dc s p q x y=false) (h0 : ¬ n ≤ e -> da=true∧dc=true) (h1 : ¬ n+1 ≤ e -> da=true∨dc=true) :
  h a c da dc s p q x y=false:= by
 unfold modeF at hf
 cases b1 : Nat.ble n e with
 | false =>
  have:=h0 (fun h=>by rw [Nat.ble_eq_true_of_le h] at b1;simp at b1)
  rw [b1,this.1,this.2] at hf;rw [this.1,this.2];exact hf
 | true =>
  cases b2 : Nat.ble (Nat.succ n) e with
  | false =>
   have:=h1 (fun h=>by rw [Nat.ble_eq_true_of_le h] at b2;simp at b2)
   rw [b1,b2] at hf
   rcases this with rfl | rfl
   . exact hf
   . cases da<;>exact hf
  | true=>rw [b1,b2] at hf;exact hf
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ:=bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
 else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma lsp {d : Bool} {l o : ℕ} {a c : W} (hc : SpOk l c) :
  Nat.land (Nat.land (sp d l a.s) o) c.p=Nat.land (Nat.land (sp d l a.s) o) c.s:= by
 rw [hc.ep];apply Nat.eq_of_testBit_eq;intro i
 simp only [nl,sp_bit,Nat.testBit_and];cases l.testBit i<;>simp
lemma lsq {d : Bool} {l o : ℕ} {a c : W} (hc : SpOk l c) :
  Nat.land (Nat.land (sp d l a.s) o) c.q=Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):= by
 rw [hc.eq];apply Nat.eq_of_testBit_eq;intro i
 simp only [nl,nsr,sp_bit,Nat.testBit_and];cases l.testBit i<;>simp
lemma oFp {d : Bool} {l o : ℕ} {a c : W} (hc : SpOk l c) :
  oaF (Nat.land (sp d l a.s) o) c.p=oaF (Nat.land (sp d l a.s) o) c.s:= by
 unfold oaF;rw [lsp hc]
lemma oTq {d : Bool} {l o : ℕ} {a c : W} (hc : SpOk l c) :
  oaT (Nat.land (sp d l a.s) o) c.q=oaT (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):= by
 unfold oaT;rw [lsq hc]
lemma pF0 {h : W -> W -> Bool -> Bool -> ℕ -> ℕ -> ℕ -> ℕ -> ℕ -> Bool} {d : Bool} {l o : ℕ} {a c : W}
  (ha : SpOk l a) (hc : SpOk l c)
  (hp : pair h (mkx d l o a) (mkx d l o c)=false) (d' : Bool) :
  h a c (Nat.beq (dfc d d' l o a c) 0) (Nat.beq (dfc d d' l o c a) 0) (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b=false:= by
 simp only [pair,mkx,bR] at hp
 rw [Bool.cond_eq_ite] at hp
 split_ifs at hp with h1
 . cases d'
   . rw [Bool.not_eq_true,oFp hc,oFp ha,oFe,oFe] at h1;exact h1
   . rw [oTq hc,oTq ha,oTe,oTe] at hp;exact hp
lemma mF0 {f : ℕ -> List W -> Bool} {m g e n z : ℕ} {v r0 : List W} {a c : W} {da dc : Bool} {d' : Bool}
  (h : mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b=false)
  (ho0 : (opW d' a c).s≠0) (ho1 : (opW d' a c).s≠m)
  (hg : Nat.beq (Nat.land (z+(a.c&&&c.c) - (opW d' a c).c) g) g=true)
  (hins : ∀ h',ins (opW d' a c) v h'=h' r0) :
  kids f g e n (z+(a.c&&&c.c) - (opW d' a c).c) a.c c.c a.s c.s da dc r0=false:= by
 have hb0 : Nat.beq (opW d' a c).s 0=false:=Bool.eq_false_iff.2 fun h0=>ho0 (Nat.eq_of_beq_eq_true h0)
 have hb1 : Nat.beq (opW d' a c).s m=false:=Bool.eq_false_iff.2 fun h1=>ho1 (Nat.eq_of_beq_eq_true h1)
 have heq : (⟨(opW d' a c).s,(opW d' a c).a,(opW d' a c).b,(opW d' a c).c,0,(opW d' a c).p,(opW d' a c).q,Nat.xor (opW d' a c).p (Nat.land (opW d' a c).p (opW d' a c).q),Nat.xor (opW d' a c).q (Nat.land (opW d' a c).p (opW d' a c).q)⟩ : W)=opW d' a c:= by
  cases d'<;>rfl
 have hoc : Nat.lor (opW d' a c).a (opW d' a c).b=(opW d' a c).c:= by cases d'<;>rfl
 unfold mid at h;simp only [hoc,bR] at h
 have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g=true:=hg
 rw [hg'] at h;simp only [cond_true,hb0,hb1,cond_false] at h
 rw [heq,hins] at h;exact h
lemma kF0 {f : ℕ -> List W -> Bool} {g e n z x y a c : ℕ} {oa oc : Bool} {r0 : List W}
  (h : kids f g e n z x y a c oa oc r0=false) :
  (oa=true -> oc=true -> rm a c r0 (f z)=false) ∧
  (oc=true -> n+1 ≤ e -> Nat.beq (Nat.land (z - x) g) g=true -> rm1 c r0 (f (z - x))=false) ∧
  (oa=true -> n+1 ≤ e -> child f g (rm1 a r0) (z - y)=false) ∧
  (n+2 ≤ e -> Nat.beq (Nat.land (z - x) g) g=true -> child f g (fun h=>h r0) (z - x - y)=false):= by
 simp only [kids,bR] at h
 have b1 : n+1 ≤ e -> Nat.ble (Nat.succ n) e=true:=fun h=>Nat.ble_eq_true_of_le h
 have b2 : n+2 ≤ e -> Nat.ble (Nat.succ (Nat.succ n)) e=true:=fun h=>Nat.ble_eq_true_of_le h
 refine ⟨?_,?_,?_,?_⟩
 . intro h1 h2;subst h1 h2
   revert h;simp only [Bool.cond_true];cases rm a c r0 (f z)<;>simp
 . intro h1 h2 hg;subst h1;rw [b1 h2] at h
   have hg' : Nat.beq (Nat.land (Nat.sub z x) g) g=true:=hg
   rw [hg'] at h;revert h;simp only [Bool.cond_true]
   cases rm1 c r0 (f (Nat.sub z x))<;>simp
 . intro h1 h2;subst h1;rw [b1 h2] at h
   cases hg' : Nat.beq (Nat.land (Nat.sub z x) g) g<;>rw [hg'] at h<;>revert h<;>simp only [Bool.cond_true,Bool.cond_false]
   . cases child f g (rm1 a r0) (Nat.sub z y)<;>simp
   . cases child f g (rm1 a r0) (Nat.sub z y)<;>simp
 . intro h2 hg;rw [b1 (by omega),b2 h2] at h
   have hg' : Nat.beq (Nat.land (Nat.sub z x) g) g=true:=hg
   rw [hg'] at h;revert h;simp only [Bool.cond_true]
   cases child f g (fun h=>h r0) (Nat.sub (Nat.sub z x) y)<;>simp
lemma Live.rel {R' : ℕ -> ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b,Al R d a b -> Al R' d a b) : Live R' m T k t S:= by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab hal _ ih=>exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R' : ℕ -> ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b,Al R d a b -> Al R' d a b) : Bi R' d a b S S':= by
 obtain ⟨hab,U,e1,e2,hal⟩:=h;exact ⟨hab,U,e1,e2,hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
  (hn : r.length+t=k+1) : rUW (pos' t) (wst (pos' t) l r) r []=false:= by
 cases hrect : rUW (pos' t) (wst (pos' t) l r) r [] with
 | false=>rfl
 | true =>
   exfalso
   have hs:=hm.size
   have hcard:=hr.rep.card
   have hpos : 0 < S.card:=hm.1.pos
   have htight : S.card+t=k'+1:= by omega
   rw [rWf hr.spok] at hrect;· simp at hrect
   . have hnd : r.Pairwise (fun a b=>a.s≠b.s):=List.pairwise_map.1 hr.rep.1
     refine hnd.imp_of_mem fun {a b} ha hb' hab=>?_
     by_contra hhit
     rw [Bool.not_eq_false] at hhit
     obtain ⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hit_spec hhit
     have hu : ∀ w,∀ i,(Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i=true -> AA.testBit i=true:= by
      intro w i hi
      simp only [nl,Nat.testBit_and,sp_bit,Bool.and_eq_true] at hi
      exact (X.lg i hi.1.1).2
     obtain ⟨i2,b1,b2,b3⟩:=flag_seg segX_ok (hu b.s) hs1 x1
     obtain ⟨i1,a1,a2,a3⟩:=flag_seg segX_ok (hu a.s) hs1 x2
     obtain ⟨j2,d1,d2,d3⟩:=flag_seg segY_ok (hu b.s) hs2 y1
     obtain ⟨j1,c1,c2,c3⟩:=flag_seg segY_ok (hu a.s) hs2 y2
     obtain ⟨l1,u1⟩:=uq_of hr.rep ha a3
     obtain ⟨l2,u2⟩:=uq_of hr.rep hb' b3
     obtain ⟨l3,u3⟩:=uq_of hr.rep ha c3
     obtain ⟨l4,u4⟩:=uq_of hr.rep hb' d3
     have g1 : ∀ w∈S,w.testBit i1=w.testBit i2:= by
      intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
      exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
     have g2 : ∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):= by
      intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
      exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
     have ma:=hr.rep.mem.2 ⟨a,ha,rfl⟩
     have mb:=hr.rep.mem.2 ⟨b,hb',rfl⟩
     rcases Nat.eq_zero_or_pos t with rfl | htp
     . have hd' : pos' 0=false:= by simp [pos']
       rw [hd'] at u1 u2 u3 u4
       exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
     . have hd' : pos' t=true:= by simp [pos',htp]
       rw [hd'] at u1 u2 u3 u4
       exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
   . simp
lemma hit_ht {k z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k z r S) {a b : W} (ha : a∈r) (hb : b∈r)
  (h : hit (flag2 d l (wst d l r) a) (flag2 d l (wst d l r) b)=true) : Ht NN m T d S a.s b.s:= by
 obtain ⟨ua,pa,efa,hua⟩:=flag2_pol hr.rep ha
 obtain ⟨ub,pb,efb,hub⟩:=flag2_pol hr.rep hb
 rw [efa,efb] at h
 obtain ⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hit_spec h
 have hAa : ∀ i,ua.testBit i=true -> AA.testBit i=true:=fun i hi=>(X.lg i (hua i hi).1).2
 have hAb : ∀ i,ub.testBit i=true -> AA.testBit i=true:=fun i hi=>(X.lg i (hub i hi).1).2
 obtain ⟨i1,a1,a2,a3⟩:=flag_seg segX_ok hAa hs1 x1
 obtain ⟨i2,b1,b2,b3⟩:=flag_seg segX_ok hAb hs1 x2
 obtain ⟨j1,c1,c2,c3⟩:=flag_seg segY_ok hAa hs2 y1
 obtain ⟨j2,d1,d2,d3⟩:=flag_seg segY_ok hAb hs2 y2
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
lemma hits_true {f : ℕ} {m : List ℕ} (h : hits f m=true) : ∃ e∈m,hit f e=true:= by
 by_contra hc
 push Not at hc
 rw [hits_false fun e he=>by simpa using hc e he] at h;simp at h
lemma app_mem {x y : List ℕ} {e : ℕ} : e∈app x y↔e∈x∨e∈y:= by
 induction x with
 | nil=>simp [app]
 | cons a x ih =>
  change e∈a :: app x y↔_
  simp only [List.mem_cons,ih,or_assoc]
def CmOk (F : W -> ℕ) (r : List W) (col : ℕ -> ℕ) (c : Cm) : Prop:=∃ κ ≤ 1,(∀ e∈c.a,∃ w∈r,F w=e∧col w.s=κ) ∧
 ∀ e∈c.b,∃ w∈r,F w=e∧col w.s=1 - κ
lemma anyE_false : ∀ {m : List ℕ},m.Pairwise (fun p q=>hit p q=false) -> anyE m=false:= by
 intro m
 induction m with
 | nil=>intro _;rfl
 | cons f t ih =>
  intro h
  rw [List.pairwise_cons] at h
  change (Bool.rec (motive:=fun _=>Bool) (anyE t) true (hits f t) : Bool)=false
  rw [bR,hits_false h.1,ih h.2];rfl
lemma rmF_eq (F : W -> ℕ) (f : ℕ) (t : List W) : rmF f (t.map F)=(t.eraseP (fun q=>hit f (F q))).map F:= by
 induction t with
 | nil=>rfl
 | cons x t ih =>
  change (Bool.rec (motive:=fun _=>List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)) : List ℕ)=_
  rw [List.eraseP_cons]
  cases h : hit f (F x)
  . simp [ih]
  . simp
lemma eraseP_not {α : Type} {p : α -> Bool} {a : α} : ∀ {t : List α},t.Nodup -> a∈t -> p a=true -> (∀ x∈t,p x=true -> x=a) -> a ∉ t.eraseP p:= by
 intro t
 induction t with
 | nil=>intro _ h;simp at h
 | cons x t ih =>
  intro hn ha hp hx
  rw [List.nodup_cons] at hn
  rw [List.eraseP_cons]
  cases h : p x
  . have hax : a≠x:=fun e=>by rw [← e,hp] at h;simp at h
    simp only [Bool.false_eq_true,if_false,List.mem_cons,not_or]
    simp only [List.mem_cons] at ha
    exact ⟨hax,ih hn.2 (ha.resolve_left hax) hp fun y hy=>hx y (by simp [hy])⟩
  . have:=hx x (by simp) h
    subst this
    simpa using hn.1
lemma fhit_eq (F : W -> ℕ) (f : ℕ) (t : List W) : fhit f (t.map F)=(t.filter (fun q=>hit f (F q))).map F:= by
 induction t with
 | nil=>rfl
 | cons x t ih =>
  change (Bool.rec (motive:=fun _=>List ℕ) (fhit f (t.map F)) (F x :: fhit f (t.map F)) (hit f (F x)) : List ℕ)=_
  rw [List.filter_cons]
  cases hit f (F x)<;>simp [ih]
lemma anyE_col {F : W -> ℕ} {col : ℕ -> ℕ} {v : List W} (hc : ∀ w∈v,col w.s ≤ 0)
  (hp : v.Pairwise (fun a b=>hit (F a) (F b)=true -> col a.s≠col b.s)) : anyE (v.map F)=false:= by
 refine anyE_false ?_
 rw [List.pairwise_map]
 refine hp.imp_of_mem fun {a b} ha hb h=>?_
 cases hh : hit (F a) (F b)
 . rfl
 . exfalso;have:=h hh;have:=hc a ha;have:=hc b hb;omega
lemma clq_step {f_rec g : List ℕ -> Bool} {c : ℕ}
  (hf0 : f_rec []=false)
  (hfc : ∀ a t,f_rec (a :: t)=false∨f_rec (a :: t)=Bool.rec (motive:=fun _=>Bool) (f_rec t) true (g (fhit a t)))
  (hg : ∀ {F : W -> ℕ} {col : ℕ -> ℕ} {v : List W},(∀ w∈v,col w.s ≤ c) →
   v.Pairwise (fun a b=>hit (F a) (F b)=true -> col a.s≠col b.s) -> g (v.map F)=false)
  {F : W -> ℕ} {col : ℕ -> ℕ} : ∀ {v : List W},(∀ w∈v,col w.s ≤ c+1) →
  v.Pairwise (fun a b=>hit (F a) (F b)=true -> col a.s≠col b.s) →
  f_rec (v.map F)=false:= by
 intro v
 induction v with
 | nil=>intros;exact hf0
 | cons w t ih =>
  intro hc hp
  rw [List.pairwise_cons] at hp
  rcases hfc (F w) (t.map F) with h0 | h1
  . exact h0
  . rw [List.map_cons,h1,bR,fhit_eq]
    have hsub : g ((t.filter (fun q=>hit (F w) (F q))).map F)=false:= by
     let col' : ℕ -> ℕ:=fun x=>if col x < col w.s then col x else col x - 1
     refine hg (col:=col') ?_ ?_
     . intro u hu;rw [List.mem_filter] at hu
       have h0:=hc w (by simp);have h1:=hc u (by simp [hu.1]);have h2:=hp.1 u hu.1 hu.2
       dsimp only [col'];split_ifs<;>omega
     . refine (hp.2.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb hab hh=>?_
       rw [List.mem_filter] at ha hb
       have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh
       dsimp only [col'];split_ifs<;>omega
    rw [hsub,Bool.cond_false]
    exact ih (fun u hu=>hc u (by simp [hu])) hp.2
lemma clq3_col {F : W -> ℕ} {col : ℕ -> ℕ} {v : List W} (hc : ∀ w∈v,col w.s ≤ 1)
  (hp : v.Pairwise (fun a b=>hit (F a) (F b)=true -> col a.s≠col b.s)) : clq3 (v.map F)=false :=
 clq_step (c:=0) rfl (fun a t=>by cases t with | nil=>left;rfl | cons b t=>cases t with | nil=>left;rfl | cons c t=>right;rfl) (fun h1 h2=>anyE_col h1 h2) hc hp
lemma clq4_col {F : W -> ℕ} {col : ℕ -> ℕ} {v : List W} (hc : ∀ w∈v,col w.s ≤ 2)
  (hp : v.Pairwise (fun a b=>hit (F a) (F b)=true -> col a.s≠col b.s)) : clq4 (v.map F)=false :=
 clq_step (c:=1) rfl (fun a t=>by rcases t with _ | ⟨_,_ | ⟨_,_ | ⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (fun h1 h2=>clq3_col h1 h2) hc hp
lemma clq5_col {F : W -> ℕ} {col : ℕ -> ℕ} {v : List W} (hc : ∀ w∈v,col w.s ≤ 3)
  (hp : v.Pairwise (fun a b=>hit (F a) (F b)=true -> col a.s≠col b.s)) : clq5 (v.map F)=false :=
 clq_step (c:=2) rfl (fun a t=>by rcases t with _ | ⟨_,_ | ⟨_,_ | ⟨_,_ | ⟨_,_⟩⟩⟩⟩<;>[left;left;left;left;right]<;>rfl) (fun h1 h2=>clq4_col h1 h2) hc hp
lemma clq6_col {F : W -> ℕ} {col : ℕ -> ℕ} {v : List W} (hc : ∀ w∈v,col w.s ≤ 4)
  (hp : v.Pairwise (fun a b=>hit (F a) (F b)=true -> col a.s≠col b.s)) : clq6 (v.map F)=false :=
 clq_step (c:=3) rfl (fun a t=>by rcases t with _ | ⟨_,_ | ⟨_,_ | ⟨_,_ | ⟨_,_ | ⟨_,_⟩⟩⟩⟩⟩<;>[left;left;left;left;left;right]<;>rfl) (fun h1 h2=>clq5_col h1 h2) hc hp
def NK (R : ℕ -> ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
 (∀ d a b S1 k0,k'=k0+1 -> Bi R d a b S S1 -> Live R m T k0 t S1 -> S1.card < S.card) ∧
 ∀ a S1 k0 t0,k'=k0+1 -> t=t0+1 -> Un m a S S1 -> Live R m T k0 t0 S1 -> S1.card ≤ S.card
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup:=List.Nodup.of_map _ h.1
lemma nka {R : ℕ -> ℕ} {m T k' t : ℕ} {S : Finset ℕ} (hm : Min R m T k' t S)
  (hx : k' ≤ S.card+t)
  (av : ∀ a : ℕ,a∈S -> ∃ p q : ℕ,p∈S∧q∈S∧p≠q∧p≠a∧q≠a∧Ht NN m T (pos' t) S p q) : NK R m T k' t S:= by
 have he : ∀ t',pos' t=true∨t=t' -> pos' t=true∨t'=0:= by
  intro t' h;rcases h with h | h;exact Or.inl h;subst h
  rcases Nat.eq_zero_or_pos t with h | h;exact Or.inr h;exact Or.inl (by simp [pos',h])
 have kb : ∀ d a b S1 k0,k'=k0+1 -> Bi R d a b S S1 -> Live R m T k0 t S1 -> ∀ U,S=insert a (insert b U) -> S1=insert (op d a b) U -> a∈U -> b ∉ U -> False:= by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
  have hab:=hb.1
  have hfS : op d a b ∉ insert a (insert b U):=fun h=>hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
  have hf : op d a b ∉ U:=fun h=>hfS (by simp [h])
  have eS : insert a (insert b U)=insert b U:=Finset.insert_eq_of_mem (by simp [ha])
  obtain ⟨x,f,h1,h2,h3⟩:=chrom (N:=NN) (e:=pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
  rw [Finset.card_insert_of_notMem hf] at h1
  rw [eS,Finset.card_insert_of_notMem hbU] at hx
  obtain ⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=av a (by simp)
  have:=ht_bi hab (Or.inr rfl) hl hp hq (fun e=>absurd e hpa) (fun _=>hbU) (fun e=>absurd e hqa) (fun _=>hbU) hh
  have m1:=phi_mem (g:=op d a b) hp;have m2:=phi_mem (g:=op d a b) hq
  have hne : (if p=a∨p=b then op d a b else p)≠(if q=a∨q=b then op d a b else q):= by
   simp only [hpa,hqa,false_or]
   have h1' : p=b∨p∈U:= by simp at hp;tauto
   have h2' : q=b∨q∈U:= by simp at hq;tauto
   split_ifs with r s s
   . exact absurd (r.trans s.symm) hpq
   . intro e;exact hf (e▸h2'.resolve_left s)
   . intro e;exact hf (e▸h1'.resolve_left r)
   . exact hpq
  have k1:=h3 _ m1 _ m2 hne this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
 constructor
 . intro d a b S1 k0 hk' hb hl;by_contra hc
   obtain ⟨hab,U,e1,e2,hal⟩:=id hb
   have hfS : op d a b ∉ S:=fun h=>hb.fresh hl (by rw [← hk'];exact hm.2) (sub_C _ _ (by simpa using h))
   have hf : op d a b ∉ U:=fun h=>hfS (by rw [e1];simp [h])
   have hs1:=(hb.min hl (by rw [← hk'];exact hm.2)).size.1
   have hcS1 : S1.card=U.card+1:= by rw [e2,Finset.card_insert_of_notMem hf]
   by_cases ha : a∈U
   . by_cases hbU : b∈U
     . have : S=U:= by rw [e1,Finset.insert_eq_of_mem hbU,Finset.insert_eq_of_mem ha]
       rw [this] at hx;omega
     . exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
   . by_cases hbU : b∈U
     . exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1,Finset.insert_comm]) (by rw [e2,op_comm]) hbU ha
     . have : S.card=U.card+2:= by rw [e1,Finset.card_insert_of_notMem (by simp [hab,ha]),Finset.card_insert_of_notMem hbU]
       omega
 . rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc
   obtain ⟨U,rfl,rfl⟩:=id hu
   have hf : a^^^m ∉ U:=fun h=>hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
   have ha : a∈U:= by by_contra ha;rw [Finset.card_insert_of_notMem hf,Finset.card_insert_of_notMem ha] at hc;omega
   have eS : insert a U=U:=Finset.insert_eq_of_mem ha
   obtain ⟨x,f,h1,h2,h3⟩:=chrom (N:=NN) (e:=true) hl (hu.min hl hm.2).2 (Or.inl rfl)
   rw [Finset.card_insert_of_notMem hf] at h1;rw [eS] at hx
   obtain ⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=av a (by simp)
   have hpos : pos' (t0+1)=true:= by simp [pos']
   rw [hpos] at hh
   have:=ht_un hp hq (fun e=>absurd e hpa) (fun e=>absurd e hqa) hh
   simp only [hpa,hqa,if_false] at this
   have m1 : p∈insert (a^^^m) U:= by rw [eS] at hp;simp [hp]
   have m2 : q∈insert (a^^^m) U:= by rw [eS] at hq;simp [hq]
   have k1:=h3 _ m1 _ m2 hpq this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma tsS {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
  ∃ y,(∀ F : ℕ -> Bool,tst (pos' t) l (k+1 - t) v F=F y)∧(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):= by
 have hsz:=hm.size;have hcard:=hs.rep.card
 let d:=pos' t;let o:=wst d l v
 let v':=v.filter (fun w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0))
 let F0 : W -> ℕ:=fun w=>flag2 d l o w
 have hv'_sub : v'.Sublist v:=List.filter_sublist
 have hchr : ∃ (x : ℕ) (f : ℕ -> ℕ),S.card+t+x=k'+1∧(∀ a∈S,f a ≤ x) ∧
   v'.Pairwise (fun a b=>hit (F0 a) (F0 b)=true -> f a.s≠f b.s):= by
  obtain ⟨x,f,q1,q2,q3⟩:=chrom (N:=NN) (e:=d) hm.1 hm.2 (by
   rcases Nat.eq_zero_or_pos t with h | h;exact Or.inr h;exact Or.inl (by simp [d,pos',h]))
  have hnd : v.Pairwise (fun a b=>a.s≠b.s):=List.pairwise_map.1 hs.rep.1
  refine ⟨x,f,q1,q2,(hnd.sublist hv'_sub).imp_of_mem fun {a b} ha hb hab hh=>?_⟩
  exact q3 a.s (hs.rep.mem.2 ⟨a,hv'_sub.subset ha,rfl⟩) b.s (hs.rep.mem.2 ⟨b,hv'_sub.subset hb,rfl⟩) hab (hit_ht X hs (hv'_sub.subset ha) (hv'_sub.subset hb) hh)
 have e : ∀ F : ℕ -> Bool,tst (pos' t) l (k+1 - t) v F =
   bif Nat.beq v.length (k+1 - t) then (bif rUW (pos' t) o v [] then false else F 0) else
   (bif Nat.beq (v.length+1) (k+1 - t) then
    (bif iL2 (v'.map F0) then F 0 else
     (fun r=>bif Nat.beq r 0 then false else bif Nat.beq r 1 then F 0 else F 1) (bRN (v'.map F0) [])) else
   (bif Nat.beq (v.length+2) (k+1 - t) then (bif Nat.ble 4 v.length then (bif clq4 (v'.map F0) then false else F 0) else F 0) else
   (bif Nat.beq (v.length+3) (k+1 - t) then (bif Nat.ble 5 v.length then (bif clq5 (v'.map F0) then false else F 0) else F 0) else
   (bif Nat.beq (v.length+4) (k+1 - t) then (bif Nat.ble 6 v.length then (bif clq6 (v'.map F0) then false else F 0) else F 0) else F 0)))):= by
  intro F;unfold tst;simp only [wWe hs.spok,fWe hs.spok,bR];rfl
 cases h1 : Nat.beq v.length (k+1 - t) with
 | true =>
  have h1':=Nat.eq_of_beq_eq_true h1
  have hr:=rect_ok X hs hm hk (by omega)
  exact ⟨0,fun F=>by rw [e,h1,hr];rfl,Or.inl rfl⟩
 | false =>
  cases h2 : Nat.beq (v.length+1) (k+1 - t) with
  | true =>
   have h2':=Nat.eq_of_beq_eq_true h2
   cases hle2 : iL2 (v'.map F0) with
   | true=>exact ⟨0,fun F=>by rw [e,h1,h2,hle2];rfl,Or.inl rfl⟩
   | false =>
    obtain ⟨x,f,q1,q2,q3⟩:=hchr
    have hpw_rev : v'.Pairwise (fun a b=>hit (F0 b) (F0 a)=true -> f b.s≠f a.s) :=
     q3.imp fun h hh=>Ne.symm (h (by rwa [hit_symm]))
    have hnd' : (v' ++ []).Nodup:= by simpa using hs.rep.nodup.sublist hv'_sub
    obtain ⟨cs,hcsOk,hbip⟩:=bRs (F0:=F0) (col:=f) v' [] [] (fun w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega)
     ⟨[],List.Forall₂.nil,List.nodup_nil,by simp⟩ hnd' (by simp) hpw_rev
    cases hst : sNG cs false with
    | true=>exact ⟨0,fun F=>by rw [e,h1,h2,hle2,hbip,hst];rfl,Or.inl rfl⟩
    | false =>
     refine ⟨1,fun F=>by rw [e,h1,h2,hle2,hbip,hst];rfl,Or.inr ⟨rfl,by omega,nka hm (by omega) fun a ha=>?_⟩⟩
     obtain ⟨wa,hwa,rfl⟩:=hs.rep.mem.1 ha
     obtain ⟨ws,hcw,hndws,hrws⟩:=hcsOk
     obtain ⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=sNGf cs ws false wa hcw hndws hrws (by simp) hst
     have hpv : p∈v:=hv'_sub.subset (by simpa using hp)
     have hqv : q∈v:=hv'_sub.subset (by simpa using hq)
     exact ⟨p.s,q.s,hs.rep.mem.2 ⟨p,hpv,rfl⟩,hs.rep.mem.2 ⟨q,hqv,rfl⟩,
      fun eq=>hpq (hs.rep.inj hpv hqv eq),fun eq=>hpw (hs.rep.inj hpv hwa eq),
      fun eq=>hqw (hs.rep.inj hqv hwa eq),hit_ht X hs hpv hqv hh⟩
  | false =>
   cases h3 : Nat.beq (v.length+2) (k+1 - t) with
   | true =>
    have h3':=Nat.eq_of_beq_eq_true h3;obtain ⟨x,f,q1,q2,q3⟩:=hchr
    have hcl : clq4 (v'.map F0)=false:=clq4_col (col:=f) (fun w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega) q3
    exact ⟨0,fun F=>by rw [e,h1,h2,h3];cases Nat.ble 4 v.length<;>simp [hcl],Or.inl rfl⟩
   | false =>
    cases h4 : Nat.beq (v.length+3) (k+1 - t) with
    | true =>
     have h4':=Nat.eq_of_beq_eq_true h4;obtain ⟨x,f,q1,q2,q3⟩:=hchr
     have hcl : clq5 (v'.map F0)=false:=clq5_col (col:=f) (fun w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega) q3
     exact ⟨0,fun F=>by rw [e,h1,h2,h3,h4];cases Nat.ble 5 v.length<;>simp [hcl],Or.inl rfl⟩
    | false =>
     cases h5 : Nat.beq (v.length+4) (k+1 - t) with
     | true =>
      have h5':=Nat.eq_of_beq_eq_true h5;obtain ⟨x,f,q1,q2,q3⟩:=hchr
      have hcl : clq6 (v'.map F0)=false:=clq6_col (col:=f) (fun w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega) q3
      exact ⟨0,fun F=>by rw [e,h1,h2,h3,h4,h5];cases Nat.ble 6 v.length<;>simp [hcl],Or.inl rfl⟩
     | false=>exact ⟨0,fun F=>by rw [e,h1,h2,h3,h4,h5];rfl,Or.inl rfl⟩
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k z v S) (hl : Live R m T k' t S)
  (h : cv (pos' t) l v b=false) : b=false:= by
 have hcov : Nat.beq (cov (pos' t) l v) l=true:= by
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq;intro i
  cases hli : l.testBit i with
  | false =>
   by_contra hc
   obtain ⟨w,_,hw⟩:=(cov_bit _ _ _ _).1 (by simpa using hc)
   rw [sp_bit,hli] at hw;simp at hw
  | true =>
   rw [cov_bit]
   obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i hli
   obtain ⟨w,hw,hs1⟩:=hl.cov m1 m2 t1 t2
   obtain ⟨w',hw',rfl⟩:=hs.rep.mem.1 hw
   exact ⟨w',hw',by rw [sp_bit,hli,hs1];rfl⟩
 simp only [cv,bR,hcov,cond_true] at h
 cases hp : pos' t<;>rw [hp] at h<;>simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gSm {f : ℕ -> List W -> Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
  (hs : StOk P T l (k+1) z v S) (hm : Min R m T (k'+1) t S) (hk : k' ≤ k) (hd : d=pos' t) (hn : n=v.length)
  (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a∈v) (hc : c∈v)
  (hp : modeF n e (mid f m g e (Nat.pred n) z v) a c (Nat.beq (dfc d d' l (wst d l v) a c) 0) (Nat.beq (dfc d d' l (wst d l v) c a) 0) (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b=false) :
  ∃ z' r,f z' r=false∧StOk P T l k z' r S'∧∀ w∈r,w=opW d' a c∨w∈v:= by
 subst hd hn
 have hmin:=hb.min hl hm.2
 have hpos:=hl.pos
 have hfr:=hb.fresh hl hm.2
 have hosS : ∀ w∈v,w.s≠(opW d' a c).s:=fun w hw e=>hfr (by
  rw [← opW_s,← e];exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have ho0 : (opW d' a c).s≠0:=fun e=>hfr (by rw [← opW_s,e];simp [C])
 have ho1 : (opW d' a c).s≠m:=fun e=>hfr (by rw [← opW_s,e];simp [C])
 obtain ⟨r0,hr0,hins⟩:=iSp (opW d' a c) v hosS
 obtain ⟨s1,s2,s3,s4⟩:=shA hosS hr0 hs.rep.1 ha hc hb.1
 generalize hoa : Nat.beq (dfc (pos' t) d' l (wst (pos' t) l v) a c) 0=da at hp
 generalize hoc : Nat.beq (dfc (pos' t) d' l (wst (pos' t) l v) c a) 0=dc at hp
 have filt : ∀ {x y : W},(∀ i,(Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i=true -> bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) →
   dfc (pos' t) d' l (wst (pos' t) l v) x y=0:= by
  intro x y hu
  unfold dfc
  generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)=u at *
  cases d'
  . simp only [Bool.cond_false,nl,nx] at hu ⊢
    apply Nat.eq_of_testBit_eq;intro i
    have:=hu i
    rw [Nat.testBit_xor,Nat.testBit_and];cases h1 : u.testBit i<;>simp_all
  . simp only [Bool.cond_true,nl,nsr] at hu ⊢
    apply Nat.eq_of_testBit_eq;intro i
    have:=hu i
    rw [Nat.testBit_and,Nat.testBit_shiftRight];cases h1 : u.testBit i<;>simp_all
 have fa : a.s ∉ S' -> da=true:=fun h=>by
  rw [← hoa,filt fun i hi=>drop_ok X hs.rep hb hl ha h hi];rfl
 have fc : c.s ∉ S' -> dc=true:=fun h=>by
  rw [← hoc,filt fun i hi=>drop_ok X hs.rep hb.symm hl hc h hi];rfl
 have hv2 : 2 ≤ v.length:= by
  rw [← hs.rep.card]
  have : ({a.s,c.s} : Finset ℕ)⊆S:= by
   intro x hx;simp at hx;rcases hx with rfl | rfl;exacts [hb.sub.1,hb.sub.2.1]
  have h2:=Finset.card_le_card this
  rwa [Finset.card_pair hb.1] at h2
 have hpr : Nat.pred v.length+1=v.length:= by simp [Nat.pred_eq_sub_one];omega
 have main : ∀ {ka kc : Bool} {r : List W},ka=decide (a.s∈S') -> kc=decide (c.s∈S') -> Shape (opW d' a c) a c v ka kc r →
   r.length=S'.card∧StOk P T l k (z+(a.c&&&c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
   ∀ w∈r,w=opW d' a c∨w∈v:= by
  intro ka kc r h1 h2 h3
  have:=(bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
  exact ⟨this.rep.card.symm,this,fun w hw=>h3.mem hw⟩
 have hguard : Nat.beq (Nat.land (z+(a.c&&&c.c) - (opW d' a c).c) g) g=true:= by
  by_cases q1 : a.s∈S'<;>by_cases q2 : c.s∈S'
  . exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2.1
  . exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2.1
  . exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2.1
  . exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2.1
 have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W -> Bool) -> Bool},(∀ h,mk h=h r) -> StOk P T l k z' r S' -> (∀ w∈r,w=opW d' a c∨w∈v) →
   child f g mk z'=false -> ∃ z' r,f z' r=false∧StOk P T l k z' r S'∧∀ w∈r,w=opW d' a c∨w∈v :=
  fun {z' r mk} h1 h2 h3 h4=>⟨z',r,chS X h1 h2 hmin hk h4,h2,h3⟩
 by_cases q1 : a.s∈S'<;>by_cases q2 : c.s∈S'
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s4;have hlen:=s4.len;simp at hlen
   have hza:=(bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2.2 rfl
   have hmid:=mF0 (mFf hp (fun h=>by omega) (fun h=>by omega)) ho0 ho1 hguard hins
   exact fin (fun _=>rfl) c3 c4 ((kF0 hmid).2.2.2 (by omega) hza)
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s2;have hlen:=s2.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hza:=(bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2.2 rfl
   have hmid:=mF0 (mFf hp (fun h=>by omega) (fun h=>Or.inr (fc q2))) ho0 ho1 hguard hins
   have hk1:=(kF0 hmid).2.1 (fc q2) (by omega) hza
   rw [rm1_eq] at hk1
   exact ⟨_,_,hk1,by simpa using c3,c4⟩
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s3;have hlen:=s3.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hmid:=mF0 (mFf hp (fun h=>by omega) (fun h=>Or.inl (fa q1))) ho0 ho1 hguard hins
   exact fin (fun h=>rm1_eq _ _ h) (by simpa using c3) c4 ((kF0 hmid).2.2.1 (fa q1) (by omega))
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s1;have hlen:=s1.len;simp only [Bool.cond_false] at hlen
   have hmid:=mF0 (mFf hp (fun h=>⟨fa q1,fc q2⟩) (fun h=>Or.inl (fa q1))) ho0 ho1 hguard hins
   have hk1:=(kF0 hmid).1 (fa q1) (fc q2)
   rw [rm_eq] at hk1
   exact ⟨_,_,hk1,by simpa using c3,c4⟩
lemma gate_sound {f : ℕ -> List W -> Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
  (hs : StOk P T l (k+1) z v S) (hm : Min R m T (k'+1) t S) (hk : k' ≤ k) (hd : d=pos' t) (hn : n=v.length)
  (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a∈v) (hc : c∈v)
  (hp : pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false) :
  ∃ z' r,f z' r=false∧StOk P T l k z' r S'∧∀ w∈r,w=opW d' a c∨w∈v:= by
 exact gSm X hs hm hk hd hn hSe hb hl ha hc (pF0 (hs.spok a ha) (hs.spok c hc) hp d')
end sound
def notW (l m : ℕ) (a : W) : W:=⟨a.s^^^m,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩
lemma nWs {l m : ℕ} {a : W} (hlm : ∀ i,l.testBit i=true -> m.testBit i=true∧m.testBit (NN+i)=true) (ha : SpOk l a) :
  SpOk l (notW l m a):= by
 have ep : (notW l m a).p=Nat.land (notW l m a).s l:= by
  change Nat.xor a.p l=Nat.land (a.s^^^m) l;rw [ha.ep]
  apply Nat.eq_of_testBit_eq;intro i;simp only [nl,nx,Nat.testBit_xor,Nat.testBit_and]
  cases hli : l.testBit i;· simp
  . simp [(hlm i hli).1]
 have eq : (notW l m a).q=Nat.land (Nat.shiftRight (notW l m a).s NN) l:= by
  change Nat.xor a.q l=Nat.land (Nat.shiftRight (a.s^^^m) NN) l;rw [ha.eq]
  apply Nat.eq_of_testBit_eq;intro i;simp only [nl,nx,nsr,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight]
  cases hli : l.testBit i;· simp
  . simp [(hlm i hli).2]
 refine ⟨ep,eq,spN_eq hlm ha,?_⟩
 change a.sp0=Nat.xor (Nat.xor a.q l) (Nat.land (Nat.xor a.p l) (Nat.xor a.q l))
 rw [ha.es0,ha.ep,ha.eq]
 apply Nat.eq_of_testBit_eq;intro i
 simp only [nl,nx,nsr,sp_bit,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight]
 cases l.testBit i
 . simp
 . simp only [Bool.and_true,Bool.true_and,sepb,Bool.cond_false]
   cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>rfl
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
  (hs : StOk P T l (k+1) z v S) (hm : Min R m T (k'+1) (t+1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
  (hl : Live R m T k' t S') (ha : a∈v) (hka : ka=decide (a.s∈S'))
  (hsh : bif ka then r.Perm (notW l m a :: v) else (a :: r).Perm (notW l m a :: v)) :
  StOk P T l k (z - a.c - (bif ka then a.c else 0)) r S':= by
 obtain ⟨b,hb15,hcl,hz⟩:=hs.bud
 have hle:=cLe X hs.rep hs.wok hcl hm (by omega)
 have hfr:=hb.fresh hl hm.2
 have hfS : a.s^^^m ∉ S:=fun h=>hfr (sub_C _ _ (by simpa using h))
 have wa:=hs.wok a ha
 have haS : a.s∈S:=hb.sub.1
 have wo : WOk P (notW l m a):= by
  refine ⟨wa.pb,wa.pa,by rw [Nat.or_comm];exact wa.ec,fun j hj h=>?_,fun j hj h=>?_⟩
  . change (a.s^^^m)&&&_=_
    rw [and_neg (X.hP j hj).1,wa.cb j hj h];simp
  . change (a.s^^^m)&&&_=_
    rw [and_neg (X.hP j hj).1,wa.ca j hj h];simp
 have hov : ((notW l m a :: v).map W.s).Nodup:= by
  simp only [List.map_cons,List.nodup_cons]
  refine ⟨fun hm=>hfS ?_,hs.rep.1⟩
  rw [← hs.rep.2];simpa [notW] using hm
 have hov2 : ∀ x,x∈(notW l m a :: v).map W.s↔x=a.s^^^m∨x∈S:=fun x=>by
  rw [← hs.rep.2];simp [notW]
 have hS' : ∀ x,x∈S'↔x=a.s^^^m∨(x∈S∧(x=a.s -> ka=true)):= by
  intro x
  obtain ⟨U,e1,e2⟩:=hb
  rw [e2,Finset.mem_insert]
  constructor
  . rintro (h | h)
    . exact Or.inl h
    . refine Or.inr ⟨by rw [e1];simp [h],?_⟩
      rintro rfl;rw [hka,e2];simp [h]
  . rintro (h | ⟨h,f1⟩)
    . exact Or.inl h
    . rw [e1] at h;simp only [Finset.mem_insert] at h
      rcases h with h | h
      . have:=f1 h;rw [hka,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      . exact Or.inr h
 have hne : a.s≠a.s^^^m:=fun e=>hfS (e▸haS)
 have hrep : Rep r S':= by
  cases hkk : ka with
  | true =>
   rw [hkk] at hsh hS'
   have hn:=(hsh.map W.s).nodup_iff.2 hov
   refine ⟨hn,Finset.ext fun x=>?_⟩
   rw [List.mem_toFinset,(hsh.map W.s).mem_iff,hov2,hS'];simp
  | false =>
   rw [hkk] at hsh hS'
   have hn:=(hsh.map W.s).nodup_iff.2 hov
   simp only [List.map_cons,List.nodup_cons] at hn
   refine ⟨hn.2,Finset.ext fun x=>?_⟩
   have hx:=(hsh.map W.s).mem_iff (a:=x)
   rw [hov2] at hx;simp only [List.map_cons,List.mem_cons] at hx
   rw [List.mem_toFinset,hS']
   constructor
   . intro h1
     rcases hx.1 (Or.inr h1) with e | e
     . exact Or.inl e
     . exact Or.inr ⟨e,fun e=>absurd (e▸h1) hn.1⟩
   . rintro (e | ⟨e,f1⟩)
     . exact (hx.2 (Or.inl e)).resolve_left fun e'=>hne (e'.symm.trans e)
     . exact (hx.2 (Or.inr e)).resolve_left fun e'=>by simpa using f1 e'
 have hmem : ∀ w∈r,w=notW l m a∨w∈v:= by
  intro w hw
  have : w∈notW l m a :: v:= by
   cases hkk : ka<;>rw [hkk] at hsh
   . exact List.Perm.subset hsh (by simp [hw])
   . exact List.Perm.subset hsh hw
  simpa using this
 have hcnt : ∀ j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:= by
  intro j
  have ef : fl (notW l m a) j=fl a j:=rfl
  cases hkk : ka<;>rw [hkk] at hsh
  . have:=cPm hsh j;simp only [cnt_cons,ef] at this;simp;omega
  . have:=cPm hsh j;simp only [cnt_cons,ef] at this;simp;omega
 have hwok : ∀ w∈r,WOk P w:=fun w hw=>(hmem w hw).elim (fun e=>e▸wo) (hs.wok w)
 have hgood : ∀ w∈r,Good l w.s:=fun w hw=>by
  rcases hmem w hw with rfl | h
  . have hg:=hs.good a ha
    refine ⟨fun i j h h1 h2=>?_,fun i j h h1 h2=>?_⟩
    . change (a.s^^^m).testBit i=(a.s^^^m).testBit j
      rw [Nat.testBit_xor,Nat.testBit_xor,hg.1 i j h h1 h2,(X.lg i h1).1.1,(X.lg j h2).1.1]
    . change (a.s^^^m).testBit (NN+i)=(a.s^^^m).testBit (NN+j)
      rw [Nat.testBit_xor,Nat.testBit_xor,hg.2 i j h h1 h2,(X.lg i h1).1.2.1,(X.lg j h2).1.2.1]
  . exact hs.good w h
 let b' : ℕ -> ℕ:=fun j=>b j - fl a j
 have hcl' : Cl P T k b' S':= by
  intro j hj q hq hsol
  have hl1:=hle j hj
  have h2:=cnt_one ha hs.rep.1 j
  simp only [b'] at hq
  by_cases hkill : a.c.testBit (5 * j)=true
  . refine hcl j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol)
    have : fl a j=1:= by simp [fl,hkill]
    omega
  . refine hcl j hj (q+1) ?_ (hb.im (X.hP j hj).1 hsol)
    have e1 : fl a j=0:= by simp [fl,hkill]
    omega
 have hle':=cLe X hrep hwok hcl' (hb.min hl hm.2) hk
 have hspok : ∀ w∈r,SpOk l w:=fun w hw=>by
  rcases hmem w hw with rfl | hw;exact nWs (fun i hi=>⟨(X.lg i hi).1.1,(X.lg i hi).1.2.1⟩) (hs.spok a ha);exact hs.spok w hw
 refine ⟨hrep,hwok,hgood,hspok,b',fun j hj=>?_,hcl',?_⟩
 . have:=hb15 j hj;simp only [b'];omega
 . have ea : (bif ka then a.c else 0)=pk P.length (fun j=>bif ka then fl a j else 0):= by
    cases ka
    . simp [pk]
    . exact fl_pk wa
   have le1 : ∀ j,(bif ka then fl a j else 0) ≤ 1:=fun j=>by cases ka<;>simp [fl_le]
   rw [ea,hz]
   conv_lhs=>rw [fl_pk wa]
   rw [pSb,pSb]
   . refine pCg fun j hj=>?_
     have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_one ha hs.rep.1 j;have q4:=hb15 j hj
     have q5:=hcnt j;have q6:=fl_le a j
     simp only [b'] at q2 ⊢
     cases ka<;>simp at q5 ⊢<;>omega
   . intro j hj;have:=hle j hj;have:=le1 j;have:=fl_le a j;omega
   . intro j hj;have:=hle j hj;have:=fl_le a j;omega
end sound
lemma nf0 {f : ℕ -> ℕ -> List W -> Bool} {l m g e n z q : ℕ} {v r : List W} (h : nots f l m g e n z q v r=false)
  {a : W} (ha : a∈r) (hq : a.s+1≠q) : ins (notW l m a) v (fun v =>
   (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm1 a.s v) (z - a.c) else false) then true else
   (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c - a.c) else false)))=false:= by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change (Bool.rec (motive:=fun _=>Bool) (nots f l m g e n z q v r) true (Bool.rec (motive:=fun _=>Bool)
   (st (Nat.xor w.s m) (fun s=>st (Nat.sub z w.c) (fun z=>ins ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (fun v =>
    Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false
     (child (f s) g (fun h=>h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
     (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (rm1 w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool)=false at h
  rw [bR,bR] at h
  simp only [st_eq,bR] at h
  simp only [List.mem_cons] at ha
  rcases ha with rfl | ha
  . rw [Bool.eq_false_iff.2 fun h=>hq (Nat.eq_of_beq_eq_true h),Bool.cond_false] at h
    cases hh : ins (notW l m a) v (fun v =>
     (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm1 a.s v) (z - a.c) else false) then true else
     (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c - a.c) else false))) with
    | false=>rfl
    | true =>
     have h : (bif ins (notW l m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm1 a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c - a.c) else false))) then true
      else nots f l m g e n z q v r)=false:=h
     rw [hh] at h;simp at h
  . refine ih ?_ ha
    revert h
    cases nots f l m g e n z q v r<;>simp
lemma cWe {l : ℕ} {v : List W} (hv : ∀ w∈v,SpOk l w) :
  ∀ a b k,cGW l v a b k=k (Nat.lor a (cov false l v)) (Nat.xor l (tGo false l v a b)):= by
 induction v with
 | nil=>intro a b k;change k a (Nat.xor l b)=k (Nat.lor a 0) (Nat.xor l b);simp [no]
 | cons w v ih =>
  intro a b k
  have hw:=(hv w (by simp)).es0
  change cGW l v (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k=_
  rw [hw,ih (fun u hu=>hv u (by simp [hu]))];congr 1
  change Nat.lor (Nat.lor a (sp false l w.s)) (cov false l v)=Nat.lor a (Nat.lor (sp false l w.s) (cov false l v))
  simp [no,Nat.or_assoc]
lemma cWz {l : ℕ} {v : List W} (hv : ∀ w∈v,SpOk l w) (k : ℕ -> ℕ -> Bool) :
  cGW l v 0 0 k=k (cov false l v) (wst false l v):= by
 rw [cWe hv];simp [no,wst,twice]
lemma n0m {R : ℕ -> ℕ} {l m T k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
  (hlg : ∀ i,l.testBit i=true -> Lg NN m T i) (hsp : SpOk l a)
  (hrep : Rep v S) (hb : Un m a.s S S') (hl : Live R m T k' 0 S') :
  Nat.beq (Nat.land a.spN (Nat.xor l (cov false l v))) (Nat.xor l (cov false l v))=true:= by
 have hlm : ∀ i,l.testBit i=true -> m.testBit i=true∧m.testBit (NN+i)=true:=fun i hi=>⟨(hlg i hi).1,(hlg i hi).2.1⟩
 rw [spN_eq hlm hsp,Nat.beq_eq]
 apply Nat.eq_of_testBit_eq;intro i
 simp only [nl,nx,Nat.testBit_and,Nat.testBit_xor]
 cases hli : l.testBit i
 . have hc0 : (cov false l v).testBit i=false:= by
    cases hc : (cov false l v).testBit i;rfl
    obtain ⟨w,_,hw⟩:=(cov_bit false l i v).1 hc;rw [sp_bit,hli] at hw;simp at hw
   simp [hc0]
 . cases hc : (cov false l v).testBit i
   . simp only [Bool.bne_false,Bool.and_true]
     obtain ⟨m1,m2,t1,t2⟩:=hlg i hli
     obtain ⟨w,hw,hs1⟩:=hl.cov m1 m2 t1 t2
     change sepb NN false w i=true at hs1
     have hw':=hb.sub.2 hw;simp only [Finset.mem_insert] at hw'
     rcases hw' with rfl | hwS
     . rw [sp_bit,hli,hs1];rfl
     . obtain ⟨w',hw',rfl⟩:=hrep.mem.1 hwS
       have hc1 : (cov false l v).testBit i=true:=(cov_bit false l i v).2 ⟨w',hw',by rw [sp_bit,hli,hs1];rfl⟩
       rw [hc1] at hc;simp at hc
   . simp
lemma n0r {R : ℕ -> ℕ} {l m T k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
  (hlg : ∀ i,l.testBit i=true -> Lg NN m T i) (hsp : SpOk l a)
  (hrep : Rep v S) (hb : Un m a.s S S') (hl : Live R m T k' 0 S') (ha : a∈v) (hna : a.s ∉ S') :
  Nat.beq (Nat.land a.sp0 (wst false l v)) 0=true:= by
 rw [hsp.es0,Nat.beq_eq]
 apply Nat.eq_of_testBit_eq;intro i
 simp only [Nat.zero_testBit]
 cases hu : (Nat.land (sp false l a.s) (wst false l v)).testBit i
 . rfl
 . exfalso
   obtain ⟨hli,hsep_a,huq⟩:=uq_of hrep ha hu
   obtain ⟨m1,m2,t1,t2⟩:=hlg i hli
   obtain ⟨w,hw,hs1⟩:=hl.cov m1 m2 t1 t2
   change sepb NN false w i=true at hs1
   have hw':=hb.sub.2 hw;simp only [Finset.mem_insert] at hw'
   rcases hw' with rfl | hwS
   . simp only [sepb,Bool.cond_false,Nat.testBit_xor,m1,m2] at hsep_a hs1
     cases h1 : a.s.testBit i<;>cases h2 : a.s.testBit (NN+i)<;>simp [h1,h2] at hsep_a hs1
   . exact absurd hs1 (by rw [huq w hwS (fun e=>hna (e▸hw))];simp)
lemma iMn {o : W} : ∀ {u : List W} {P1 P2 : List W -> Bool},
  (∀ x,P1 x=true -> P2 x=true) -> ins o u P1=true -> ins o u P2=true:= by
 intro u;induction u with
 | nil=>intro P1 P2 hi h;exact hi _ h
 | cons x t ihu =>
  intro P1 P2 hi h
  change (Bool.rec (motive:=fun _=>Bool) (ins o t (fun r=>P1 (x :: r)))
   (Bool.rec (motive:=fun _=>Bool) (P1 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s) : Bool)=true at h
  change (Bool.rec (motive:=fun _=>Bool) (ins o t (fun r=>P2 (x :: r)))
   (Bool.rec (motive:=fun _=>Bool) (P2 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s) : Bool)=true
  cases hble : Nat.ble x.s o.s with
  | false=>rw [hble] at h;exact ihu (fun r hr=>hi _ hr) h
  | true =>
   rw [hble] at h
   cases hbeq : Nat.beq o.s x.s with
   | true=>rw [hbeq] at h;exact h
   | false=>rw [hbeq] at h;exact hi _ h
lemma n0Gf {f : ℕ -> ℕ -> List W -> Bool} {l m g e n z q miss o0 : ℕ} {v r : List W}
  (h : n0G f l m g e n z q miss o0 v r=false) {a : W} (ha : a∈r) (hq : a.s+1≠q)
  (hmiss : Nat.beq (Nat.land a.spN miss) miss=true) :
  (Nat.ble n e=true -> Nat.beq (Nat.land a.sp0 o0) 0=true →
   ins (notW l m a) v (fun v'=>child (f (a.s^^^m)) g (rm1 a.s v') (z - a.c))=false) ∧
  (Nat.ble (n+1) e=true →
   ins (notW l m a) v (fun v'=>child (f (a.s^^^m)) g (fun h=>h v') (z - a.c - a.c))=false):= by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change (Bool.rec (motive:=fun _=>Bool) (n0G f l m g e n z q miss o0 v r) true
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false
     ((fun okRm=>(fun okKp =>
      Bool.rec (motive:=fun _=>Bool) false
       (st (Nat.xor w.s m) (fun s=>st (Nat.sub z w.c) (fun z1 =>
        ins ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (fun v' =>
         Bool.rec (motive:=fun _=>Bool)
          (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (fun h=>h v') (Nat.sub z1 w.c)) okKp)
          true
          (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (rm1 w.s v') z1) okRm)))))
       (Bool.rec (motive:=fun _=>Bool) okKp true okRm))
      (Nat.ble (Nat.succ n) e))
      (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.land w.sp0 o0) 0) (Nat.ble n e)))
     (Nat.beq (Nat.land w.spN miss) miss))
    false (Nat.beq (Nat.succ w.s) q)) : Bool)=false at h
  rw [bR] at h;simp only [List.mem_cons] at ha
  rcases ha with rfl | ha
  . have hq0 : Nat.beq (Nat.succ a.s) q=false:=Bool.eq_false_iff.2 fun e=>hq (Nat.eq_of_beq_eq_true e)
    have h1 : (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) false
      ((fun okRm=>(fun okKp =>
       Bool.rec (motive:=fun _=>Bool) false
        (st (Nat.xor a.s m) (fun s=>st (Nat.sub z a.c) (fun z1 =>
         ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (fun v' =>
          Bool.rec (motive:=fun _=>Bool)
           (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (fun h=>h v') (Nat.sub z1 a.c)) okKp)
           true
           (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (rm1 a.s v') z1) okRm)))))
        (Bool.rec (motive:=fun _=>Bool) okKp true okRm))
       (Nat.ble (Nat.succ n) e))
       (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)))
      (Nat.beq (Nat.land a.spN miss) miss))
     false (Nat.beq (Nat.succ a.s) q) : Bool)=false:= by revert h;cases n0G f l m g e n z q miss o0 v r<;>simp
    rw [hq0] at h1;dsimp only at h1;rw [hmiss] at h1;dsimp only at h1
    constructor
    . intro hne hrm
      rw [hne] at h1;dsimp only at h1;rw [hrm] at h1;dsimp only [st_eq] at h1
      by_contra hc
      have hbad:=iMn (P2:=fun v'=>Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) false (child (f (a.s^^^m)) g (fun h=>h v') (z - a.c - a.c)) (Nat.ble (Nat.succ n) e))
       true (child (f (a.s^^^m)) g (rm1 a.s v') (z - a.c)))
       (fun v' hv'=>by rw [bR,hv',Bool.cond_true]) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (hbad.symm.trans h1)
    . intro hkp
      have hkp' : Nat.ble (Nat.succ n) e=true:=hkp
      rw [hkp'] at h1;dsimp only at h1
      have hor : Bool.rec (motive:=fun _=>Bool) true true (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))=true:= by
       cases Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)<;>rfl
      rw [hor] at h1;dsimp only [st_eq] at h1
      by_contra hc
      have hbad:=iMn (P2:=fun v'=>Bool.rec (motive:=fun _=>Bool)
       (child (f (a.s^^^m)) g (fun h=>h v') (z - a.c - a.c)) true
       (Bool.rec (motive:=fun _=>Bool) false (child (f (a.s^^^m)) g (rm1 a.s v') (z - a.c))
        (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))))
       (fun v' hv'=>by
        rw [hv']
        cases Bool.rec (motive:=fun _=>Bool) false (child (f (a.s^^^m)) g (rm1 a.s v') (z - a.c))
         (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))<;>rfl) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (hbad.symm.trans h1)
  . refine ih ?_ ha
    revert h;cases n0G f l m g e n z q miss o0 v r<;>simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma ns0 {f : ℕ -> ℕ -> List W -> Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
  (hs : StOk P T l (k+1) z v S) (hm : Min R m T (k'+1) (t+1) S) (hk : k' ≤ k) (hn : n=v.length)
  (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a∈v) (hq : a.s+1≠q) {rr : List W} (har' : a∈rr)
  (hp : nots f l m g e n z q v rr=false) : ∃ z' r,f (a.s^^^m) z' r=false∧StOk P T l k z' r S'∧∀ w∈r,w=notW l m a∨w∈v:= by
 subst hn
 have hmin:=hb.min hl hm.2
 have hfr:=hb.fresh hl hm.2
 have hosS : ∀ w∈v,w.s≠(notW l m a).s:=fun w hw e=>hfr (by
  change a.s^^^m∈_
  have : w.s=a.s^^^m:=e
  rw [← this];exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain ⟨r0,hr0,hins⟩:=iSp (notW l m a) v hosS
 have h:=nf0 hp har' hq
 rw [hins] at h
 have hl0 : r0.length=v.length+1:= by rw [hr0.length_eq];simp
 have hnd : (r0.map W.s).Nodup:= by
  refine (hr0.map W.s).nodup_iff.2 ?_
  simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
  exact ⟨fun w hw=>hosS w hw,hs.rep.1⟩
 have har : a∈r0:=hr0.symm.subset (by simp [ha])
 have hmem : ∀ w∈r0,w=notW l m a∨w∈v:=fun w hw=>by simpa using hr0.subset hw
 by_cases q1 : a.s∈S'
 . have hst:=un_st X hs hm hk hb hl ha (ka:=true) (by simp [q1]) hr0
   have hc:=hst.rep.card
   have hb1 : Nat.ble (v.length+1) e=true:=Nat.ble_eq_true_of_le (by omega)
   rw [hb1] at h
   have h : child (f (a.s^^^m)) g (fun h=>h r0) (z - a.c - a.c)=false:= by
    revert h;simp only [Bool.cond_true]
    cases child (f (a.s^^^m)) g (fun h=>h r0) (z - a.c - a.c)<;>simp
   exact ⟨_,_,chS X (fun h=>rfl) hst hmin hk h,hst,hmem⟩
 . have hperm : (a :: r0.filter (fun w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (notW l m a :: v):= by
    rw [filter1];exact (fPm hnd har).trans hr0
   have hst:=un_st X hs hm hk hb hl ha (ka:=false) (by simp [q1]) hperm
   simp only [Bool.cond_false,Nat.sub_zero] at hst
   have hc:=hst.rep.card
   have hlen:=hperm.length_eq
   simp only [List.length_cons] at hlen
   have hb1 : Nat.ble v.length e=true:=Nat.ble_eq_true_of_le (by omega)
   rw [hb1] at h
   have h : child (f (a.s^^^m)) g (rm1 a.s r0) (z - a.c)=false:= by
    revert h;simp only [Bool.cond_true]
    cases child (f (a.s^^^m)) g (rm1 a.s r0) (z - a.c)<;>simp
   exact ⟨_,_,chS X (rm1_eq _ _) hst hmin hk h,hst,fun w hw=>hmem w (List.mem_of_mem_filter hw)⟩
lemma nCs {f : ℕ -> ℕ -> List W -> Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
  (hs : StOk P T l (k+1) z v S) (hm : Min R m T (k'+1) (t+1) S) (hk : k' ≤ k) (hn : n=v.length)
  (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a∈v) (hq : a.s+1≠q)
  (hp : ntC (pos' t) l f m g e n z q v=false) :
  ∃ z' r,f (a.s^^^m) z' r=false∧StOk P T l k z' r S'∧∀ w∈r,w=notW l m a∨w∈v:= by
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
  have hosS : ∀ w∈v,w.s≠(notW l m a).s:=fun w hw e=>hfr (by
   change a.s^^^m∈_;have : w.s=a.s^^^m:=e
   rw [← this];exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
  obtain ⟨r0,hr0,hins⟩:=iSp (notW l m a) v hosS
  have hmiss:=n0m (fun i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl
  obtain ⟨hRm,hKp⟩:=n0Gf hp ha hq hmiss
  have hl0 : r0.length=v.length+1:= by rw [hr0.length_eq];simp
  have hnd : (r0.map W.s).Nodup:= by
   refine (hr0.map W.s).nodup_iff.2 ?_
   simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
   exact ⟨fun w hw=>hosS w hw,hs.rep.1⟩
  have har : a∈r0:=hr0.symm.subset (by simp [ha])
  have hmem : ∀ w∈r0,w=notW l m a∨w∈v:=fun w hw=>by simpa using hr0.subset hw
  by_cases q1 : a.s∈S'
  . have hst:=un_st X hs hm hk hb hl ha (ka:=true) (by simp [q1]) hr0
    have hc:=hst.rep.card
    have h:=hKp (Nat.ble_eq_true_of_le (by omega))
    rw [hins] at h
    exact ⟨_,_,chS X (fun h=>rfl) hst hmin hk h,hst,hmem⟩
  . have hperm : (a :: r0.filter (fun w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (notW l m a :: v):= by
     rw [filter1];exact (fPm hnd har).trans hr0
    have hst:=un_st X hs hm hk hb hl ha (ka:=false) (by simp [q1]) hperm
    simp only [Bool.cond_false,Nat.sub_zero] at hst
    have hc:=hst.rep.card;have hlen:=hperm.length_eq;simp only [List.length_cons] at hlen
    have h:=hRm (Nat.ble_eq_true_of_le (by omega)) (n0r (fun i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl ha q1)
    rw [hins] at h
    exact ⟨_,_,chS X (rm1_eq _ _) hst hmin hk h,hst,fun w hw=>hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma sF0 {p : X -> Bool} {xs : List X} (h : scan p xs=false) : ∀ c∈xs,p c=false:= by
 induction xs with
 | nil=>simp
 | cons a r ih =>
  change (Bool.rec (motive:=fun _=>Bool) (scan p r) true (p a) : Bool)=false at h
  rw [bR] at h
  intro c hc
  simp only [List.mem_cons] at hc
  rcases hc with rfl | hc
  . revert h;cases p c<;>simp
  . refine ih ?_ c hc
    revert h;cases scan p r<;>simp
lemma pairs_false {h : X -> X -> Bool} {xs : List X} (hp : pairs h xs=false) : xs.Pairwise (fun a c=>h a c=false):= by
 induction xs with
 | nil=>simp
 | cons a r ih =>
  change (Bool.rec (motive:=fun _=>Bool) (pairs h r) true (scan (h a) r) : Bool)=false at hp
  rw [bR] at hp
  rw [List.pairwise_cons]
  constructor
  . apply sF0;revert hp;cases scan (h a) r<;>simp
  . apply ih;revert hp;cases pairs h r<;>simp
lemma beq_f {x y : ℕ} (h : x≠y) : Nat.beq x y=false:=Bool.eq_false_iff.2 fun h'=>h (Nat.eq_of_beq_eq_true h')
lemma pPf {h : X -> X -> Bool} {xs : List X} {q : ℕ} {a c : X} (hnd : (xs.map X.s).Nodup) (hp : pairsP q h xs=false) (ha : a∈xs) (hq : a.s=q)
  (hc : c∈xs) (hcq : c.s≠q) : h a c=false:= by
 have aux : ∀ ys,(ys.map X.s).Nodup -> a∈ys →
   List.rec (motive:=fun _=>Bool) false (fun u _ ih=>Bool.rec (motive:=fun _=>Bool) ih (scan (fun c=>Bool.rec (motive:=fun _=>Bool) (h u c) false (Nat.beq c.s q)) xs) (Nat.beq u.s q)) ys=false →
   scan (fun c=>Bool.rec (motive:=fun _=>Bool) (h a c) false (Nat.beq c.s q)) xs=false:= by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp'
   simp only [List.map_cons,List.nodup_cons,List.mem_map] at hnd'
   change Bool.rec (motive:=fun _=>Bool) _ _ (Nat.beq u.s q)=false at hp'
   simp only [List.mem_cons] at ha'
   rcases ha' with rfl | ha'
   . rw [hq,Nat.beq_refl] at hp';exact hp'
   . have hne : u.s≠q:=fun e=>hnd'.1 ⟨a,ha',hq.trans e.symm⟩
     rw [beq_f hne] at hp';exact ih hnd'.2 ha' hp'
 have h2:=sF0 (aux xs hnd ha hp) c hc
 beta_reduce at h2;rw [bR,beq_f hcq,Bool.cond_false] at h2;exact h2
lemma pQf {h : X -> X -> Bool} {xs : List X} {q q' : ℕ} {a c : X} (hnd : (xs.map X.s).Nodup) (hp : pairsQ q q' h xs=false) (ha : a∈xs) (hq : a.s=q)
  (hc : c∈xs) (hcq : c.s=q') : h a c=false:= by
 have aux1 : ∀ ys,(ys.map X.s).Nodup -> a∈ys →
   List.rec (motive:=fun _=>Bool) false (fun u _ ih=>Bool.rec (motive:=fun _=>Bool) ih (List.rec (motive:=fun _=>Bool) false (fun c _ jh=>Bool.rec (motive:=fun _=>Bool) jh (h u c) (Nat.beq c.s q')) xs) (Nat.beq u.s q)) ys=false →
   List.rec (motive:=fun _=>Bool) false (fun c _ jh=>Bool.rec (motive:=fun _=>Bool) jh (h a c) (Nat.beq c.s q')) xs=false:= by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp'
   simp only [List.map_cons,List.nodup_cons,List.mem_map] at hnd'
   change Bool.rec (motive:=fun _=>Bool) _ _ (Nat.beq u.s q)=false at hp'
   simp only [List.mem_cons] at ha'
   rcases ha' with rfl | ha'
   . rw [hq,Nat.beq_refl] at hp';exact hp'
   . have hne : u.s≠q:=fun e=>hnd'.1 ⟨a,ha',hq.trans e.symm⟩
     rw [beq_f hne] at hp';exact ih hnd'.2 ha' hp'
 have aux2 : ∀ ys,(ys.map X.s).Nodup -> c∈ys →
   List.rec (motive:=fun _=>Bool) false (fun u _ jh=>Bool.rec (motive:=fun _=>Bool) jh (h a u) (Nat.beq u.s q')) ys=false -> h a c=false:= by
  intro ys;induction ys with
  | nil=>intro _ hc';simp at hc'
  | cons u ys ih =>
   intro hnd' hc' hp'
   simp only [List.map_cons,List.nodup_cons,List.mem_map] at hnd'
   change Bool.rec (motive:=fun _=>Bool) _ _ (Nat.beq u.s q')=false at hp'
   simp only [List.mem_cons] at hc'
   rcases hc' with rfl | hc'
   . rw [hcq,Nat.beq_refl] at hp';exact hp'
   . have hne : u.s≠q':=fun e=>hnd'.1 ⟨c,hc',hcq.trans e.symm⟩
     rw [beq_f hne] at hp';exact ih hnd'.2 hc' hp'
 exact aux2 xs hnd hc (aux1 xs hnd ha hp)
lemma pos_eq (t : ℕ) : pos t=pos' t:= by cases t<;>simp [pos,pos']
lemma fs_mem {xs : List X} {a : X} (ha : a∈xs) (h : a.w.r≠0) : a∈fs xs:= by
 induction xs with
 | nil=>simp at ha
 | cons x xs ih =>
  change a∈Bool.rec (motive:=fun _=>List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
  simp only [List.mem_cons] at ha
  rcases ha with rfl | ha
  . rw [beq_f h];simp
  . cases Nat.beq x.w.r 0
    . exact List.mem_cons_of_mem _ (ih ha)
    . exact ih ha
lemma pAny {h : X -> X -> Bool} {xs : List X} (hp : pairs h xs=false) {a c : X} (ha : a∈xs) (hc : c∈xs) (hne : a≠c) :
  h a c=false∨h c a=false:= by
 have hpw:=pairs_false hp
 have : Std.Symm (fun a c : L_meta_45564.X=>h a c=false∨h c a=false):=⟨fun a b h=>h.symm⟩
 exact (hpw.imp (S:=fun a c=>h a c=false∨h c a=false) fun h=>Or.inl h).forall ha hc hne
lemma pNa {h : X -> X -> Bool} : ∀ (xs zs : List X),
  List.rec (motive:=fun _=>List X -> Bool) (fun _=>false)
   (fun a r ih zs=>Bool.rec (motive:=fun _=>Bool) (ih (a :: zs))
    (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) (ih zs) true (scan (h a) zs)) true (scan (h a) r))
    (Nat.beq a.w.r 0)) xs zs=false →
  (∀ a∈xs,a.w.r=0 -> ∀ c∈zs,h a c=false) ∧
  (∀ a∈xs,∀ c∈xs,a≠c -> (a.w.r=0∨c.w.r=0) -> h a c=false∨h c a=false):= by
 intro xs;induction xs with
 | nil=>intro zs _;exact ⟨by simp,by simp⟩
 | cons u r ih =>
  intro zs hp
  change Bool.rec (motive:=fun _=>Bool) _ _ (Nat.beq u.w.r 0)=false at hp
  cases hu : Nat.beq u.w.r 0 with
  | false =>
   rw [hu] at hp;dsimp only at hp
   obtain ⟨h1,h2⟩:=ih (u :: zs) hp
   have hu0 : u.w.r≠0:=fun e=>by rw [e,Nat.beq_refl] at hu;simp at hu
   refine ⟨fun a ha ha0 c hc=>?_,fun a ha c hc hne hr=>?_⟩
   . simp only [List.mem_cons] at ha;rcases ha with rfl | ha;exact absurd ha0 hu0;exact h1 a ha ha0 c (by simp [hc])
   . simp only [List.mem_cons] at ha hc
     rcases ha with rfl | ha<;>rcases hc with rfl | hc
     . exact absurd rfl hne
     . exact Or.inr (h1 c hc (hr.resolve_left hu0) a (by simp))
     . exact Or.inl (h1 a ha (hr.resolve_right hu0) c (by simp))
     . exact h2 a ha c hc hne hr
  | true =>
   rw [hu] at hp;dsimp only at hp
   cases hsr : scan (h u) r with
   | true=>rw [hsr] at hp;simp at hp
   | false =>
    rw [hsr] at hp;dsimp only at hp
    cases hsz : scan (h u) zs with
    | true=>rw [hsz] at hp;simp at hp
    | false =>
     rw [hsz] at hp;dsimp only at hp
     obtain ⟨h1,h2⟩:=ih zs hp
     refine ⟨fun a ha ha0 c hc=>?_,fun a ha c hc hne hr=>?_⟩
     . simp only [List.mem_cons] at ha;rcases ha with rfl | ha;exact sF0 hsz c hc;exact h1 a ha ha0 c hc
     . simp only [List.mem_cons] at ha hc
       rcases ha with rfl | ha<;>rcases hc with rfl | hc
       . exact absurd rfl hne
       . exact Or.inl (sF0 hsr c hc)
       . exact Or.inr (sF0 hsr a ha)
       . exact h2 a ha c hc hne hr
lemma pNf {h : X -> X -> Bool} {xs : List X} (hp : pairsN h xs=false) {a c : X} (ha : a∈xs) (hc : c∈xs) (hne : a≠c)
  (hr : a.w.r=0∨c.w.r=0) : h a c=false∨h c a=false :=
 (pNa xs [] hp).2 a ha c hc hne hr
def Cod (R : ℕ -> ℕ) (v : List W) : Prop:=∀ w∈v,w.r=0∨w.r=R w.s
def RR (R : ℕ -> ℕ) : Prop:=∀ d a b,R a≠0 -> R b≠0 -> ¬ Al R d a b
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r=0:= by cases d<;>rfl
lemma frz_map_s (v : List W) : (frz v).map W.s=v.map W.s:= by
 induction v with
 | nil=>rfl
 | cons w v ih=>change w.s :: (frz v).map W.s=_;rw [ih];rfl
lemma fLn (v : List W) : (frz v).length=v.length:= by
 have:=congrArg List.length (frz_map_s v);simpa using this
lemma fMm {v : List W} {w : W} (hw : w∈frz v) : ∃ w0∈v,w=⟨w0.s,w0.a,w0.b,w0.c,3,w0.p,w0.q,w0.sp0,w0.spN⟩:= by
 induction v with
 | nil=>simp [frz] at hw
 | cons u v ih =>
  change w∈(⟨u.s,u.a,u.b,u.c,3,u.p,u.q,u.sp0,u.spN⟩ :: frz v) at hw
  simp only [List.mem_cons] at hw
  rcases hw with rfl | hw
  . exact ⟨u,by simp,rfl⟩
  . obtain ⟨w0,h1,h2⟩:=ih hw;exact ⟨w0,by simp [h1],h2⟩
lemma frz_cnt (v : List W) (j : ℕ) : cnt (frz v) j=cnt v j:= by
 induction v with
 | nil=>rfl
 | cons w v ih=>change fl ⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN⟩ j+cnt (frz v) j=_;rw [ih];rfl
lemma frz_rep {v : List W} {S : Finset ℕ} (h : Rep v S) : Rep (frz v) S:= by
 refine ⟨?_,?_⟩<;>rw [frz_map_s];exact h.1;exact h.2
lemma frz_wok {P : List ℕ} {v : List W} (h : ∀ w∈v,WOk P w) : ∀ w∈frz v,WOk P w:= by
 intro w hw;obtain ⟨w0,hw0,rfl⟩:=fMm hw
 have h0:=h w0 hw0;exact ⟨h0.pa,h0.pb,h0.ec,h0.ca,h0.cb⟩
lemma frz_good {l : ℕ} {v : List W} (h : ∀ w∈v,Good l w.s) : ∀ w∈frz v,Good l w.s:= by
 intro w hw;obtain ⟨w0,hw0,rfl⟩:=fMm hw;exact h w0 hw0
lemma fWs {l : ℕ} {v : List W} (h : ∀ w∈v,SpOk l w) : ∀ w∈frz v,SpOk l w:= by
 intro w hw;obtain ⟨w0,hw0,rfl⟩:=fMm hw;have h0:=h w0 hw0;exact ⟨h0.ep,h0.eq,h0.es0,h0.esN⟩
lemma max0_le {v : List W} {thr : ℕ} (h : ∀ w∈v,w.r=0 -> w.s ≤ thr) : max0 v ≤ thr:= by
 induction v with
 | nil=>simp [max0]
 | cons w v ih =>
  change (Bool.rec (motive:=fun _=>ℕ) (max0 v) (Bool.rec (motive:=fun _=>ℕ) w.s (max0 v) (Nat.ble w.s (max0 v))) (Nat.beq w.r 0) : ℕ) ≤ thr
  have ih':=ih fun u hu=>h u (by simp [hu])
  cases hr : Nat.beq w.r 0 with
  | false=>exact ih'
  | true =>
   have hw:=h w (by simp) (Nat.eq_of_beq_eq_true hr)
   cases Nat.ble w.s (max0 v)<;>simpa using (by omega : _)
lemma max0_mem_le {v : List W} {w : W} (hw : w∈v) (hr : w.r=0) : w.s ≤ max0 v:= by
 induction v with
 | nil=>simp at hw
 | cons u v ih =>
  change w.s ≤ Bool.rec (motive:=fun _=>ℕ) (max0 v) (Bool.rec (motive:=fun _=>ℕ) u.s (max0 v) (Nat.ble u.s (max0 v))) (Nat.beq u.r 0)
  simp only [List.mem_cons] at hw
  rcases hw with rfl | hw
  . rw [hr,Nat.beq_refl]
    cases hb : Nat.ble w.s (max0 v)
    . exact le_rfl
    . exact Nat.le_of_ble_eq_true hb
  . have ih':=ih hw
    cases Nat.beq u.r 0
    . exact ih'
    . cases hb : Nat.ble u.s (max0 v)
      . have : max0 v < u.s:= by by_contra hc;rw [Nat.ble_eq_true_of_le (by omega)] at hb;simp at hb
        change w.s ≤ u.s;omega
      . exact ih'
lemma max0_zero {v : List W} (h : ∀ w∈v,w.r≠0) : max0 v=0 :=
 Nat.eq_zero_of_le_zero (max0_le fun w hw hr=>absurd hr (h w hw))
lemma nodeO_eq (thr : ℕ) (f : ℕ -> List W -> Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (hv : ∀ w∈v,SpOk l w) (go : (X -> X -> Bool) -> List X -> Bool) :
  nodeO thr f d l m g e n z v go=go (pair (modeF n e (midO thr f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))):= by
 rw [← mkX_eq hv];unfold nodeO modeF
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma midO_eq {thr : ℕ} {f : ℕ -> List W -> Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc : Bool} {s p q x y : ℕ} (hlt : thr < s) :
  midO thr f m g e n z v a c da dc s p q x y=mid f m g e n z v a c da dc s p q x y:= by
 have hb : Nat.ble s thr=false:=Bool.eq_false_iff.2 fun h=>by have:=Nat.le_of_ble_eq_true h;omega
 unfold midO;rw [hb]
lemma mFmO {thr n e : ℕ} {f : ℕ -> List W -> Bool} {m g n' z : ℕ} {v : List W} {a c : W} {da dc : Bool} {s p q x y : ℕ}
  (hlt : thr < s) (h : modeF n e (midO thr f m g e n' z v) a c da dc s p q x y=false) :
  modeF n e (mid f m g e n' z v) a c da dc s p q x y=false:= by
 unfold modeF at h ⊢
 cases b1 : Nat.ble n e<;>cases b2 : Nat.ble (Nat.succ n) e<;>simp only [b1,b2,Bool.cond_false,Bool.cond_true,f0,f1,f2,bR,midO_eq hlt] at h ⊢<;>exact h
lemma pair_midO {thr n e : ℕ} {f : ℕ -> List W -> Bool} {m g n' z : ℕ} {v : List W} {d d' : Bool} {l o : ℕ} {a c : W}
  (ha : SpOk l a) (hc : SpOk l c)
  (hlt : thr < (opW d' a c).s) (hp : pair (modeF n e (midO thr f m g e n' z v)) (mkx d l o a) (mkx d l o c)=false) :
  modeF n e (mid f m g e n' z v) a c (Nat.beq (dfc d d' l o a c) 0) (Nat.beq (dfc d d' l o c a) 0) (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b=false :=
 mFmO hlt (pF0 ha hc hp d')
lemma fR0 {R0 R1 : ℕ -> ℕ} {m T : ℕ} (hR1 : ∀ d a b,(R1 a=0∨R1 b=0) -> Al R1 d a b) {k t : ℕ} {S : Finset ℕ}
  (hl : Live R0 m T k t S) (hm : NSh m T k t (C m ({x | R1 x≠0}∪(S : Set ℕ)))) :
  Live R1 m T k t S∨∃ k0 d a b S1,k=k0+1∧R1 a≠0∧R1 b≠0∧Bi R0 d a b S S1∧Live R0 m T k0 t S1:= by
 induction hl with
 | stop=>exact Or.inl .stop
 | @un k t a U hl ih =>
  set Q : Set ℕ:={x | R1 x≠0} with hQ
  have hfr : a^^^m ∉ C m (Q∪((insert a U : Finset ℕ) : Set ℕ)):= by
   intro hg;apply hm k t (by omega) (by omega) (by omega)
   refine hl.steps.widen fun x hx=>?_
   simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
   rcases hx with rfl | hx
   . exact hg
   . exact Or.inl (Or.inr (by simp [hx]))
  have hfU : a^^^m ∉ U:=fun h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR : R1 (a^^^m)=0:= by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm' : NSh m T k t (C m (Q∪((insert (a^^^m) U : Finset ℕ) : Set ℕ))):= by
   intro q u hu hq hqt hs
   refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
   rintro x ((hx | hx) | hx)
   . exact Or.inr (Or.inl (Or.inl hx))
   . simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
     rcases hx with rfl | hx
     . exact Or.inl rfl
     . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
   . exact Or.inr (Or.inr hx)
  rcases ih hm' with h | ⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal⟩,hl1⟩
  . exact Or.inl (.un h)
  . have nx : x≠a^^^m:=fun e=>hx (e▸hfR)
    have ny : y≠a^^^m:=fun e=>hy (e▸hfR)
    have hmV : a^^^m∈V:= by
     have : a^^^m∈insert x (insert y V):= by rw [← e1];simp
     simp at this;rcases this with h | h | h
     . exact absurd h.symm nx
     . exact absurd h.symm ny
     . exact h
    have eU : U=insert x (insert y (V.erase (a^^^m))):= by
     ext z;by_cases hz : z=a^^^m
     . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
     . have : z∈insert (a^^^m) U↔z∈insert x (insert y V):= by rw [e1]
       simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
       exact this
    refine Or.inr ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,hal⟩,?_⟩
    . rw [eU];ext z;simp only [Finset.mem_insert];tauto
    . ext z;simp only [Finset.mem_insert];tauto
    . refine .un ?_
      have : insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:= by
       rw [Finset.insert_comm,Finset.insert_erase hmV]
      rw [this];exact hl1
 | @bi k t d0 a b U hab hal0 hl ih =>
  set Q : Set ℕ:={x | R1 x≠0} with hQ
  have hb0 : Bi R0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,hal0⟩
  by_cases hW : R1 a≠0∧R1 b≠0
  . exact Or.inr ⟨k,d0,a,b,_,rfl,hW.1,hW.2,hb0,hl⟩
  have hal : Al R1 d0 a b:=hR1 _ _ _ (by by_contra hc;push Not at hc;exact hW hc)
  have hfr : op d0 a b ∉ C m (Q∪((insert a (insert b U) : Finset ℕ) : Set ℕ)):= by
   intro hg;apply hm k t (by omega) (by omega) (by omega)
   refine hl.steps.widen fun x hx=>?_
   simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
   rcases hx with rfl | hx
   . exact hg
   . exact Or.inl (Or.inr (by simp [hx]))
  have hfU : op d0 a b ∉ U:=fun h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR : R1 (op d0 a b)=0:= by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm' : NSh m T k t (C m (Q∪((insert (op d0 a b) U : Finset ℕ) : Set ℕ))):= by
   intro q u hu hq hqt hs
   refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
   rintro x ((hx | hx) | hx)
   . exact Or.inr (Or.inl (Or.inl hx))
   . simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
     rcases hx with rfl | hx
     . exact Or.inl rfl
     . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
   . exact Or.inr (Or.inr hx)
  rcases ih hm' with h | ⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
  . exact Or.inl (.bi hab hal h)
  . set o:=op d0 a b with ho
    have nx : x≠o:=fun e=>hx (e▸hfR)
    have ny : y≠o:=fun e=>hy (e▸hfR)
    have hmV : o∈V:= by
     have : o∈insert x (insert y V):= by rw [← e1];simp
     simp at this;rcases this with h | h | h
     . exact absurd h.symm nx
     . exact absurd h.symm ny
     . exact h
    have eU : U=insert x (insert y (V.erase o)):= by
     ext z;by_cases hz : z=o
     . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
     . have : z∈insert o U↔z∈insert x (insert y V):= by rw [e1]
       simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
       exact this
    refine Or.inr ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
     ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
    . rw [eU];ext z;simp only [Finset.mem_insert]
      constructor<;>(rintro (h | h | h | h | h)<;>simp only [h,true_or,or_true])
    . ext z;simp only [Finset.mem_insert]
      constructor<;>(rintro (h | h | h | h)<;>simp only [h,true_or,or_true])
    . refine .bi hab hal0 ?_
      have : insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:= by
       rw [Finset.insert_comm,← ho,Finset.insert_erase hmV]
      rw [this];exact hl1
inductive LGt (R : ℕ -> ℕ) (thr m T : ℕ) : ℕ -> ℕ -> Finset ℕ -> Prop
 | stop : LGt R thr m T 0 0 {T}
 | un {k t a : ℕ} {U : Finset ℕ} : LGt R thr m T k t (insert (a^^^m) U) -> LGt R thr m T (k+1) (t+1) (insert a U)
 | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a≠b -> ((R a=0∨R b=0)∨thr < op d a b) →
   LGt R thr m T k t (insert (op d a b) U) -> LGt R thr m T (k+1) t (insert a (insert b U))
lemma LGt.toZ0 {R : ℕ -> ℕ} {thr m T k t : ℕ} {S : Finset ℕ} (h : LGt R thr m T k t S) : Live Z0 m T k t S:= by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab _ _ ih=>exact .bi hab (al0 _ _ _) ih
lemma LGt.mono {R : ℕ -> ℕ} {t1 t2 m T k t : ℕ} {S : Finset ℕ} (h : LGt R t2 m T k t S) (hle : t1 ≤ t2) : LGt R t1 m T k t S:= by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi _ _ d _ _ _ hab hg _ ih=>exact .bi (d:=d) hab (hg.imp id fun hh=>by omega) ih
lemma Live.toGt {R : ℕ -> ℕ} (hR : RR R) {thr m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : LGt R thr m T k t S:= by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi k t d a b U hab hal _ ih =>
  refine .bi hab (Or.inl ?_) ih
  by_contra hc;push Not at hc;exact hR d a b hc.1 hc.2 hal
lemma Live.toGt0 {R : ℕ -> ℕ} {m T k t : ℕ} {S : Finset ℕ} (hl : Live Z0 m T k t S)
  (hm : NSh m T k t (C m S)) : LGt R 0 m T k t S:= by
 induction hl with
 | stop=>exact .stop
 | @un k t a U hl ih =>
  have hu : Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  exact .un (ih (hu.min hl hm).2)
 | @bi k t d a b U hab hal hl ih =>
  have hb : Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  have h0 : op d a b≠0:=fun e=>hb.fresh hl hm (by rw [e];simp [C])
  exact .bi hab (Or.inr (by omega)) (ih (hb.min hl hm).2)
lemma fGt {R : ℕ -> ℕ} (hR : RR R) (hR2 : ∀ d a b,(R a=0∨R b=0) -> Al R d a b) {thr m T : ℕ}
  {k t : ℕ} {S : Finset ℕ} (hl : LGt R thr m T k t S)
  (hm : NSh m T k t (C m ({x | R x≠0}∪(S : Set ℕ)))) :
  Live R m T k t S∨∃ k0 d a b S1,k=k0+1∧R a≠0∧R b≠0∧thr < op d a b ∧
   Bi Z0 d a b S S1∧LGt R (op d a b) m T k0 t S1:= by
 induction hl with
 | stop=>exact Or.inl .stop
 | @un k t a U hl ih =>
  set Q : Set ℕ:={x | R x≠0} with hQ
  have hfr : a^^^m ∉ C m (Q∪((insert a U : Finset ℕ) : Set ℕ)):= by
   intro hg;apply hm k t (by omega) (by omega) (by omega)
   refine hl.toZ0.steps.widen fun x hx=>?_
   simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
   rcases hx with rfl | hx
   . exact hg
   . exact Or.inl (Or.inr (by simp [hx]))
  have hfU : a^^^m ∉ U:=fun h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR : R (a^^^m)=0:= by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm' : NSh m T k t (C m (Q∪((insert (a^^^m) U : Finset ℕ) : Set ℕ))):= by
   intro q u hu hq hqt hs
   refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
   rintro x ((hx | hx) | hx)
   . exact Or.inr (Or.inl (Or.inl hx))
   . simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
     rcases hx with rfl | hx
     . exact Or.inl rfl
     . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
   . exact Or.inr (Or.inr hx)
  rcases ih hm' with h | ⟨k0,d,x,y,S1,rfl,hx,hy,hgt,⟨hxy,V,e1,rfl,hal⟩,hl1⟩
  . exact Or.inl (.un h)
  . have nx : x≠a^^^m:=fun e=>hx (e▸hfR)
    have ny : y≠a^^^m:=fun e=>hy (e▸hfR)
    have hmV : a^^^m∈V:= by
     have : a^^^m∈insert x (insert y V):= by rw [← e1];simp
     simp at this;rcases this with h | h | h
     . exact absurd h.symm nx
     . exact absurd h.symm ny
     . exact h
    have eU : U=insert x (insert y (V.erase (a^^^m))):= by
     ext z;by_cases hz : z=a^^^m
     . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
     . have : z∈insert (a^^^m) U↔z∈insert x (insert y V):= by rw [e1]
       simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
       exact this
    refine Or.inr ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,hgt,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,hal⟩,?_⟩
    . rw [eU];ext z;simp only [Finset.mem_insert];tauto
    . ext z;simp only [Finset.mem_insert];tauto
    . refine .un ?_
      have : insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:= by
       rw [Finset.insert_comm,Finset.insert_erase hmV]
      rw [this];exact hl1
 | @bi k t d0 a b U hab hgt0 hl ih =>
  set Q : Set ℕ:={x | R x≠0} with hQ
  have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,al0 _ _ _⟩
  have hfr : op d0 a b ∉ C m (Q∪((insert a (insert b U) : Finset ℕ) : Set ℕ)):= by
   intro hg;apply hm k t (by omega) (by omega) (by omega)
   refine hl.toZ0.steps.widen fun x hx=>?_
   simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
   rcases hx with rfl | hx
   . exact hg
   . exact Or.inl (Or.inr (by simp [hx]))
  have hfU : op d0 a b ∉ U:=fun h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR : R (op d0 a b)=0:= by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm' : NSh m T k t (C m (Q∪((insert (op d0 a b) U : Finset ℕ) : Set ℕ))):= by
   intro q u hu hq hqt hs
   refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
   rintro x ((hx | hx) | hx)
   . exact Or.inr (Or.inl (Or.inl hx))
   . simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
     rcases hx with rfl | hx
     . exact Or.inl rfl
     . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
   . exact Or.inr (Or.inr hx)
  by_cases hW : R a≠0∧R b≠0
  . have hlt0 : thr < op d0 a b:=hgt0.resolve_left (by push Not;exact hW)
    rcases ih hm' with h | ⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    . exact Or.inr ⟨k,d0,a,b,_,rfl,hW.1,hW.2,hlt0,hb0,h.toGt hR⟩
    . have hne_o : op d x y≠op d0 a b:= by
       intro e
       have hb1 : Bi Z0 d x y (insert (op d0 a b) U) (insert (op d x y) V):=⟨hxy,V,e1,rfl,hal'⟩
       exact hb1.fresh hl1.toZ0 (hm'.mono (C_mono Set.subset_union_right)) (sub_C _ _ (by rw [e];simp))
      rcases lt_or_gt_of_ne hne_o with hlt | hgt
      . set o:=op d0 a b with ho
        have nx : x≠o:=fun e=>hx (e▸hfR)
        have ny : y≠o:=fun e=>hy (e▸hfR)
        have hmV : o∈V:= by
         have : o∈insert x (insert y V):= by rw [← e1];simp
         simp at this;rcases this with h | h | h
         . exact absurd h.symm nx
         . exact absurd h.symm ny
         . exact h
        have eU : U=insert x (insert y (V.erase o)):= by
         ext z;by_cases hz : z=o
         . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
         . have : z∈insert o U↔z∈insert x (insert y V):= by rw [e1]
           simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
           exact this
        refine Or.inr ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
         ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
        . rw [eU];ext z;simp only [Finset.mem_insert]
          constructor<;>(rintro (h | h | h | h | h)<;>simp only [h,true_or,or_true])
        . ext z;simp only [Finset.mem_insert]
          constructor<;>(rintro (h | h | h | h)<;>simp only [h,true_or,or_true])
        . refine .bi (d:=d0) hab (Or.inr hlt) ?_
          have : insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:= by
           rw [Finset.insert_comm,← ho,Finset.insert_erase hmV]
          rw [this];exact hl1
      . refine Or.inr ⟨k0+1,d0,a,b,insert (op d0 a b) U,rfl,hW.1,hW.2,hlt0,hb0,?_⟩
        rw [e1]
        exact .bi (d:=d) hxy (Or.inr hgt) (hl1.mono (le_of_lt hgt))
  . have hW' : R a=0∨R b=0:= by by_contra hc;push Not at hc;exact hW hc
    have hal : Al R d0 a b:=hR2 _ _ _ hW'
    rcases ih hm' with h | ⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    . exact Or.inl (.bi hab hal h)
    . set o:=op d0 a b with ho
      have nx : x≠o:=fun e=>hx (e▸hfR)
      have ny : y≠o:=fun e=>hy (e▸hfR)
      have hmV : o∈V:= by
       have : o∈insert x (insert y V):= by rw [← e1];simp
       simp at this;rcases this with h | h | h
       . exact absurd h.symm nx
       . exact absurd h.symm ny
       . exact h
      have eU : U=insert x (insert y (V.erase o)):= by
       ext z;by_cases hz : z=o
       . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
       . have : z∈insert o U↔z∈insert x (insert y V):= by rw [e1]
         simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
         exact this
      refine Or.inr ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
       ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
      . rw [eU];ext z;simp only [Finset.mem_insert]
        constructor<;>(rintro (h | h | h | h | h)<;>simp only [h,true_or,or_true])
      . ext z;simp only [Finset.mem_insert]
        constructor<;>(rintro (h | h | h | h)<;>simp only [h,true_or,or_true])
      . refine .bi (d:=d0) hab (Or.inl hW') ?_
        have : insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:= by
         rw [Finset.insert_comm,← ho,Finset.insert_erase hmV]
        rw [this];exact hl1
lemma fRb {R0 R1 : ℕ -> ℕ} {m T : ℕ} (hR1 : ∀ d a b,(R1 a=0∨R1 b=0) -> Al R1 d a b)
  {k t : ℕ} {d0 : Bool} {a b : ℕ} {S S1 : Finset ℕ}
  (hba : R1 a=0∨R1 b=0) (hb : Bi R0 d0 a b S S1) (hl : Live R0 m T k t S1)
  (hm : NSh m T (k+1) t (C m ({x | R1 x≠0}∪(S : Set ℕ)))) :
  Live R1 m T k t S1∨∃ k0 d x y S',k+1=k0+1∧R1 x≠0∧R1 y≠0∧Bi R0 d x y S S'∧Live R0 m T k0 t S':= by
 obtain ⟨hab,U,rfl,rfl,hal0⟩:=hb
 set Q : Set ℕ:={x | R1 x≠0} with hQ
 have hfr : op d0 a b ∉ C m (Q∪((insert a (insert b U) : Finset ℕ) : Set ℕ)):= by
  intro hg;apply hm k t (by omega) (by omega) (by omega)
  refine hl.steps.widen fun x hx=>?_
  simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
  rcases hx with rfl | hx
  . exact hg
  . exact Or.inl (Or.inr (by simp [hx]))
 have hfU : op d0 a b ∉ U:=fun h=>hfr (Or.inl (Or.inr (by simp [h])))
 have hfR : R1 (op d0 a b)=0:= by by_contra h;exact hfr (Or.inl (Or.inl h))
 have hm' : NSh m T k t (C m (Q∪((insert (op d0 a b) U : Finset ℕ) : Set ℕ))):= by
  intro q u hu hq hqt hs
  refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
  rintro x ((hx | hx) | hx)
  . exact Or.inr (Or.inl (Or.inl hx))
  . simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe] at hx
    rcases hx with rfl | hx
    . exact Or.inl rfl
    . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
  . exact Or.inr (Or.inr hx)
 rcases fR0 hR1 hl hm' with h | ⟨k0,d,x,y,S2,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
 . exact Or.inl h
 . set o:=op d0 a b with ho
   have nx : x≠o:=fun e=>hx (e▸hfR)
   have ny : y≠o:=fun e=>hy (e▸hfR)
   have hmV : o∈V:= by
    have : o∈insert x (insert y V):= by rw [← e1];simp
    simp at this;rcases this with h | h | h
    . exact absurd h.symm nx
    . exact absurd h.symm ny
    . exact h
   have eU : U=insert x (insert y (V.erase o)):= by
    ext z;by_cases hz : z=o
    . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
    . have : z∈insert o U↔z∈insert x (insert y V):= by rw [e1]
      simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
      exact this
   refine Or.inr ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
    ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
   . rw [eU];ext z;simp only [Finset.mem_insert]
     constructor<;>(rintro (h | h | h | h | h)<;>simp only [h,true_or,or_true])
   . ext z;simp only [Finset.mem_insert]
     constructor<;>(rintro (h | h | h | h)<;>simp only [h,true_or,or_true])
   . refine .bi hab hal0 ?_
     have : insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:= by
      rw [Finset.insert_comm,← ho,Finset.insert_erase hmV]
     rw [this];exact hl1
lemma cUB {R0 : ℕ -> ℕ} {m T a k t : ℕ} {d' : Bool} {x y : ℕ} {S S1 S2 : Finset ℕ}
  (hu : Un m a S S1) (hfS : a^^^m ∉ S) (nx : x≠a^^^m) (ny : y≠a^^^m)
  (hb : Bi R0 d' x y S1 S2) (hl : Live R0 m T k t S2) :
  ∃ S',Bi R0 d' x y S S'∧Live R0 m T (k+1) (t+1) S':= by
 obtain ⟨U,eS,eS1⟩:=hu
 obtain ⟨hxy,V,e1,e2,hal'⟩:=hb
 have hfU : a^^^m ∉ U:=fun h=>hfS (by rw [eS];simp [h])
 have hmV : a^^^m∈V:= by
  have : a^^^m∈insert x (insert y V):= by rw [← e1,eS1];simp
  simp at this;rcases this with h | h | h
  . exact absurd h.symm nx
  . exact absurd h.symm ny
  . exact h
 have eU : U=insert x (insert y (V.erase (a^^^m))):= by
  ext z;by_cases hz : z=a^^^m
  . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
  . have : z∈insert (a^^^m) U↔z∈insert x (insert y V):= by rw [← eS1,e1]
    simp only [Finset.mem_insert,hz,false_or,Finset.mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
    exact this
 refine ⟨insert a (insert (op d' x y) (V.erase (a^^^m))),
  ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,hal'⟩,?_⟩
 . rw [eS,eU];ext z;simp only [Finset.mem_insert];tauto
 . ext z;simp only [Finset.mem_insert];tauto
 . refine .un ?_
   have : insert (a^^^m) (insert (op d' x y) (V.erase (a^^^m)))=insert (op d' x y) V:= by
    rw [Finset.insert_comm,Finset.insert_erase hmV]
   rw [this,← e2];exact hl
lemma StOk.frz {k z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) : StOk P T l k z (frz v) S:= by
 obtain ⟨b,h1,h2,h3⟩:=hs.bud
 refine ⟨frz_rep hs.rep,frz_wok hs.wok,frz_good hs.good,fWs hs.spok,b,h1,h2,?_⟩
 rw [h3];exact pCg fun j _=>by rw [frz_cnt]
lemma mvf (F : ℕ -> ℕ -> ℕ -> List W -> Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y=false) :
  node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN=false ∧
  ∀ s,t=s+1 -> ntC (pos' s) l (fun q z v=>tst (pos' s) l (k - s) v (fun y =>
   bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
   else prd s (fun s=>ntC (pos' s) l (fun q' z v=>tst (pos' s) l (k - 1 - s) v (fun y =>
    node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q')))
    m g (k - 1 - s - y) v.length z (q+1) v))) m g (k - s - y) v.length z 0 (frz v)=false:= by
 change (Bool.rec (motive:=fun _=>Bool) (prd t (fun s=>(fun v'=>ntC (pos s) l (fun q z v=>tst (pos s) l (k - s) v (fun y =>
   (Bool.rec (motive:=fun _=>Bool) (prd s (fun s=>ntC (pos s) l (fun q' z v=>tst (pos s) l (k - 1 - s) v (fun y =>
    node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q')))
    m g (k - 1 - s - y) v.length z (q+1) v)) true
    (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool))) m g (k - s - y) v.length z 0 v')
   (frz v))) true
   (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool)=false at h
 simp only [bR,pos_eq] at h
 cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
 | true=>rw [h1] at h;simp at h
 | false =>
  rw [h1,Bool.cond_false] at h
  refine ⟨rfl,?_⟩
  rintro s rfl
  dsimp only [prd] at h
  cases hp : pos' s<;>simp only [hp,cond_true,cond_false] at h ⊢<;>exact h
lemma NK.sizeB {m T k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card=n) (hm : Min R m T (k'+1) t S) (hk : k'+1 ≤ k)
  (hb : Bi R d a b S S1) (hl : Live R m T k' t S1) (hy : y=0∨(y=1∧n+t=k∧NK R m T (k'+1) t S)) : S1.card ≤ k - t - y:= by
 have hs:=(hb.min hl hm.2).size.1
 rcases hy with rfl | ⟨rfl,h1,h2⟩
 . omega
 . have:=h2.1 d a b S1 k' rfl hb hl;omega
lemma NK.sizeU {m T k k' t : ℕ} {S S1 : Finset ℕ} {a n y : ℕ} (hn : S.card=n) (hm : Min R m T (k'+1) (t+1) S) (hk : k'+1 ≤ k)
  (hb : Un m a S S1) (hl : Live R m T k' t S1) (hy : y=0∨(y=1∧n+(t+1)=k∧NK R m T (k'+1) (t+1) S)) : S1.card ≤ k - t - y:= by
 have hs:=(hb.min hl hm.2).size.1
 rcases hy with rfl | ⟨rfl,h1,h2⟩
 . omega
 . have:=h2.2 a S1 k' t rfl rfl hb hl;omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nB {f : ℕ -> List W -> Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
  {go : (L_meta_45564.X -> L_meta_45564.X -> Bool) -> List L_meta_45564.X -> Bool}
  (hs : StOk P T l (k+1) z v S) (hm : Min R m T (k'+1) t S) (hk : k' ≤ k) (hd : d=pos' t) (hn : n=v.length)
  (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
  (hgo : ∀ h xs,go h xs=false -> ∀ a c : W,a∈v -> c∈v -> a.s=x -> c.s=y -> xs=v.map (mkx d l (wst d l v)) →
   h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false∨h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
  (hp : node f d l m g e n z v go=false) : ∃ z' r,f z' r=false∧StOk P T l k z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:= by
 rw [node_eq _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
 . obtain ⟨z',r,h1,h2,h3⟩:=gate_sound X hs hm hk hd hn hSe hb hl ha hc h
   exact ⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw [e,opW_s],by rw [e,opW_r]⟩) id⟩
 . obtain ⟨z',r,h1,h2,h3⟩:=gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
   exact ⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw [e,opW_s,op_comm],by rw [e,opW_r]⟩) id⟩
lemma gSO {thr : ℕ} {f : ℕ -> List W -> Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
  (hs : StOk P T l (k+1) z v S) (hm : Min R m T (k'+1) t S) (hk : k' ≤ k) (hd : d=pos' t) (hn : n=v.length)
  (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a∈v) (hc : c∈v)
  (hlt : thr < (opW d' a c).s)
  (hp : pair (modeF n e (midO thr f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false) :
  ∃ z' r,f z' r=false∧StOk P T l k z' r S'∧∀ w∈r,w=opW d' a c∨w∈v:= by
 exact gSm X hs hm hk hd hn hSe hb hl ha hc (mFmO hlt (pF0 (hs.spok a ha) (hs.spok c hc) hp d'))
lemma nOb {thr : ℕ} {f : ℕ -> List W -> Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
  {go : (L_meta_45564.X -> L_meta_45564.X -> Bool) -> List L_meta_45564.X -> Bool}
  (hs : StOk P T l (k+1) z v S) (hm : Min R m T (k'+1) t S) (hk : k' ≤ k) (hd : d=pos' t) (hn : n=v.length)
  (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S') (hlt : thr < op d' x y)
  (hgo : ∀ h xs,go h xs=false -> ∀ a c : W,a∈v -> c∈v -> a.s=x -> c.s=y -> xs=v.map (mkx d l (wst d l v)) →
   h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false∨h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
  (hp : nodeO thr f d l m g e n z v go=false) : ∃ z' r,f z' r=false∧StOk P T l k z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:= by
 rw [nodeO_eq _ _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
 . obtain ⟨z',r,h1,h2,h3⟩:=gSO X hs hm hk hd hn hSe hb hl ha hc (by rw [opW_s];exact hlt) h
   exact ⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw [e,opW_s],by rw [e,opW_r]⟩) id⟩
 . obtain ⟨z',r,h1,h2,h3⟩:=gSO X hs hm hk hd hn hSe hb.symm hl hc ha (by rw [opW_s,op_comm];exact hlt) h
   exact ⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw [e,opW_s,op_comm],by rw [e,opW_r]⟩) id⟩
lemma mvs {R : ℕ -> ℕ} (hR : RR R) {F : ℕ -> ℕ -> ℕ -> List W -> Bool}
  (hF : ∀ {R' : ℕ -> ℕ},RR R' -> ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ),F k t z v=false -> StOk P T l k z v S -> Cod R' v -> ∀ k' ≤ k,¬ Min R' m T k' t S)
  {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
  (h : mv F l m g k t z v y=false) : ∀ k' ≤ k,Min R m T k' t S -> (y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)) -> False:= by
 intro k' hk hm hy
 obtain ⟨hA,hN⟩:=mvf F l m g k t z v y h
 have hcard:=hs.rep.card
 have codB : ∀ {R' : ℕ -> ℕ} {v r : List W} {o : ℕ},Cod R' v -> (∀ w∈r,(w.s=o∧w.r=0)∨w∈v) -> Cod R' r:= by
  intro R' v r o hv hr w hw
  rcases hr w hw with ⟨_,h⟩ | h
  . exact Or.inl h
  . exact hv w h
 have codU : ∀ {R' : ℕ -> ℕ} {v r : List W} {a : W},Cod R' v -> (∀ w∈r,w=notW l m a∨w∈v) -> Cod R' r:= by
  intro R' v r o hv hr w hw
  rcases hr w hw with h | h
  . exact Or.inl (by rw [h];rfl)
  . exact hv w h
 have hnoBi : ∀ {k0 : ℕ} {d : Bool} {a b : ℕ} {S1 : Finset ℕ},k'=k0+1 -> Bi R d a b S S1 -> Live R m T k0 t S1 -> False:= by
  intro k0 d a b S1 hk' hb hl
  subst hk'
  obtain ⟨k,rfl⟩ : ∃ j,k=j+1:=⟨k - 1,by omega⟩
  obtain ⟨z',r,hf,hst,hmem⟩:=nB X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs=>by
   subst hxs
   refine pNf hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
   . intro e
     have : a.s=c.s:=congrArg L_meta_45564.X.s e
     exact hb.1 (by rw [← hax,← hcy,this])
   . by_contra hc'
     push Not at hc'
     obtain ⟨_,U,_,_,hal⟩:=hb
     have h1 : a.r=R a.s:=(hcod a ha).resolve_left hc'.1
     have h2 : c.r=R c.s:=(hcod c hc).resolve_left hc'.2
     have g1 : a.r≠0:=hc'.1
     have g2 : c.r≠0:=hc'.2
     rw [← hax,← hcy] at hal
     exact hR _ _ _ (by rw [← h1];exact g1) (by rw [← h2];exact g2) hal) hA
  exact hF hR _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
 classical
 let R1 : ℕ -> ℕ:=fun x=>if x∈S then 3 else 0
 have hR1 : RR R1:= by
  intro d' x y hx hy hal
  have hx' : x∈S:= by by_contra h';simp [R1,h'] at hx
  have hy' : y∈S:= by by_contra h';simp [R1,h'] at hy
  simp only [Al,R1,if_pos hx',if_pos hy'] at hal
  cases d'<;>simp at hal
 have hR1_2 : ∀ d' x y,(R1 x=0∨R1 y=0) -> Al R1 d' x y:= by
  intro d' x y hxy;unfold Al;rcases hxy with h | h<;>rw [h]<;>cases d'<;>simp
 have hcodF : Cod R1 (frz v):= by
  intro w hw;right;obtain ⟨w0,hw0,rfl⟩:=fMm hw
  have hws : w0.s∈S:=hs.rep.mem.2 ⟨w0,hw0,rfl⟩
  simp [R1,hws]
 rcases fMv k' t S hm (by omega) with
  ⟨k0,d,a,b,S1,rfl,hb,hl⟩ | ⟨k0,t0,a,d,c,S1,S2,rfl,rfl,hu,hb,hl⟩ |
  ⟨k0,t0,a,a',d,S1,S2,S3,rfl,rfl,hu,hne,hu',hb,hl⟩
 . exact hnoBi rfl hb hl
 . obtain ⟨k,rfl⟩ : ∃ j,k=j+2:=⟨k - 2,by omega⟩
   have hl1:=hb.live hl
   have hfS : a^^^m ∉ S:=fun h=>hu.fresh hl1 hm.2 (sub_C _ _ (by simpa using h))
   have hmW1 : NSh m T (k0+1) t0 (C m ({x | R1 x≠0}∪(S1 : Set ℕ))):= by
    intro q u hu' hq hqt hsol
    refine hm.2 (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (sub_C _ _ (by simpa using hu.sub.1)) (hsol.widen ?_))
    rintro x ((hx | hx) | hx)
    . have hxS : x∈S:= by by_contra h';simp [R1,h'] at hx
      exact Or.inr (Or.inl hxS)
    . have hsub:=hu.sub.2 hx;simp only [Finset.mem_insert] at hsub
      rcases hsub with rfl | hsub
      . exact Or.inl rfl
      . exact Or.inr (Or.inl hsub)
    . exact Or.inr (Or.inr hx)
   have hba : R1 (a^^^m)=0∨R1 c=0:=Or.inl (by simp [R1,hfS])
   rcases fRb hR1_2 hba hb hl hmW1 with hl' | ⟨k1,d',x,y,S1',hk1,hx,hy',hb1,hl1'⟩
   . have hb1 : Bi R1 d (a^^^m) c S1 S2:= by
      obtain ⟨hab,U,e1,e2,_⟩:=hb
      exact ⟨hab,U,e1,e2,hR1_2 _ _ _ (Or.inl (by simp [R1,hfS]))⟩
     have hsF:=hs.frz
     obtain ⟨wa,hwa,rfl⟩:=hsF.rep.mem.1 hu.sub.1
     have h2:=hN t0 rfl
     obtain ⟨z1,r1,hf1,hst1,hmem1⟩:=nCs X (k:=k+1) hsF hm (by omega) (fLn v).symm (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) h2
     have hm1 : Min R1 m T (k0+1) t0 S1:=⟨hb1.live hl',(hu.min hl1 hm.2).2⟩
     obtain ⟨y1,hF1,hy1⟩:=tsS X hst1 hm1 (by omega)
     have hf1:=(hF1 _).symm.trans hf1
     beta_reduce at hf1
     rw [Bool.cond_eq_ite] at hf1
     split_ifs at hf1 with hf2
     rw [Bool.not_eq_true] at hf2
     obtain ⟨z',r,hf,hst,hmem⟩:=nB X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb1 hl' hy1) hb1 hl' (fun h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact Or.inl (pPf (by rw [List.map_map];simpa [Function.comp_def,mkx] using hst1.rep.1) hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e=>hb1.1 (by rw [← hcy,← e];rfl)))) hf2
     exact hF hR1 _ _ _ _ _ hf hst (codB (codU hcodF hmem1) hmem) k0 (by simpa using hk) (hb1.min hl' hm1.2)
   . have hxS : x∈S:= by by_contra h';simp [R1,h'] at hx
     have hyS : y∈S:= by by_contra h';simp [R1,h'] at hy'
     obtain ⟨S',hbC,hlC⟩:=cUB hu hfS (fun e=>hfS (e▸hxS)) (fun e=>hfS (e▸hyS)) hb1 hl1'
     exact hnoBi (by omega) hbC hlC
 . obtain ⟨k,rfl⟩ : ∃ j,k=j+3:=⟨k - 3,by omega⟩
   have hl1:=hb.live hl
   have hl2:=hu'.live hl1
   have hfS : a^^^m ∉ S:=fun h=>hu.fresh hl2 hm.2 (sub_C _ _ (by simpa using h))
   have hfS1 : a'^^^m ∉ S1:=fun h=>hu'.fresh hl1 (hu.min hl2 hm.2).2 (sub_C _ _ (by simpa using h))
   have hfS' : a'^^^m ∉ S:= by
    intro hmem
    have hne_a : a'^^^m≠a:= by
     intro eq;apply hne
     have:=congrArg (·^^^m) eq
     rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at this
     exact this
    obtain ⟨U,eS,eS1⟩:=hu
    rw [eS,Finset.mem_insert] at hmem
    rcases hmem with h1 | h1
    . exact hne_a h1
    . exact hfS1 (by rw [eS1];simp [h1])
   have hmW2 : NSh m T (k0+1) t0 (C m ({x | R1 x≠0}∪(S2 : Set ℕ))):= by
    intro q u hu1 hq hqt hsol
    refine hm.2 (q+2) (u+2) (by omega) (by omega) (by omega)
     (.un (a:=a) (sub_C _ _ (by simpa using hu.sub.1))
      (.un (a:=a') (by
       have h1:=hu.sub.2 hu'.sub.1;simp only [Finset.mem_insert] at h1
       rcases h1 with rfl | h1
       . exact Or.inl rfl
       . exact Or.inr (sub_C _ _ (by simpa using h1))) (hsol.widen ?_)))
    rintro x ((hx | hx) | hx)
    . have hxS : x∈S:= by by_contra h';simp [R1,h'] at hx
      exact Or.inr (Or.inr (Or.inl hxS))
    . have hsub2:=hu'.sub.2 hx;simp only [Finset.mem_insert] at hsub2
      rcases hsub2 with rfl | hsub2
      . exact Or.inl rfl
      . have hsub1:=hu.sub.2 hsub2;simp only [Finset.mem_insert] at hsub1
        rcases hsub1 with rfl | hsub1
        . exact Or.inr (Or.inl rfl)
        . exact Or.inr (Or.inr (Or.inl hsub1))
    . exact Or.inr (Or.inr (Or.inr hx))
   have hba : R1 (a^^^m)=0∨R1 (a'^^^m)=0:=Or.inl (by simp [R1,hfS])
   rcases fRb hR1_2 hba hb hl hmW2 with hl' | ⟨k1,d',x,y,S2',hk1,hx,hy',hb2,hl2'⟩
   . have hb1 : Bi R1 d (a^^^m) (a'^^^m) S2 S3:= by
      obtain ⟨hab,U,e1,e2,_⟩:=hb
      exact ⟨hab,U,e1,e2,hR1_2 _ _ _ (Or.inl (by simp [R1,hfS]))⟩
     have hsF:=hs.frz
     obtain ⟨wa,hwa,rfl⟩:=hsF.rep.mem.1 hu.sub.1
     have h2:=hN (t0+1) rfl
     obtain ⟨z1,r1,hf1,hst1,hmem1⟩:=nCs X (k:=k+2) hsF hm (by omega) (fLn v).symm (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) h2
     have hm1 : Min R1 m T (k0+2) (t0+1) S1:=⟨hu'.live (hb1.live hl'),(hu.min hl2 hm.2).2⟩
     obtain ⟨y1,hF1,hy1⟩:=tsS X hst1 hm1 (by omega)
     have hf1:=(hF1 _).symm.trans hf1
     beta_reduce at hf1
     rw [Bool.cond_eq_ite] at hf1
     split_ifs at hf1 with hf2
     obtain ⟨wa',hwa',rfl⟩:=hst1.rep.mem.1 hu'.sub.1
     obtain ⟨z2,r2,hf3,hst2,hmem2⟩:=nCs X (k:=k+1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' (hb1.live hl') hy1) hu' (hb1.live hl') hwa' (by omega) hf1
     have hm2 : Min R1 m T (k0+1) t0 S2:=⟨hb1.live hl',(hu'.min (hb1.live hl') hm1.2).2⟩
     obtain ⟨y2,hF3,hy2⟩:=tsS X hst2 hm2 (by omega)
     have hf3:=(hF3 _).symm.trans hf3
     beta_reduce at hf3
     obtain ⟨z',r,hf,hst,hmem⟩:=nB X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb1 hl' hy2) hb1 hl' (fun h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact Or.inl (pQf (by rw [List.map_map];simpa [Function.comp_def,mkx] using hst2.rep.1) hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
     exact hF hR1 _ _ _ _ _ hf hst (codB (codU (codU hcodF hmem1) hmem2) hmem) k0 (by simpa using hk) (hb1.min hl' hm2.2)
   . have hxS : x∈S:= by by_contra h';simp [R1,h'] at hx
     have hyS : y∈S:= by by_contra h';simp [R1,h'] at hy'
     obtain ⟨S1',hb1',hl1'⟩:=cUB hu' hfS1 (fun e=>hfS' (e▸hxS)) (fun e=>hfS' (e▸hyS)) hb2 hl2'
     obtain ⟨S',hbC,hlC⟩:=cUB hu hfS (fun e=>hfS (e▸hxS)) (fun e=>hfS (e▸hyS)) hb1' hl1'
     exact hnoBi (by omega) hbC hlC
theorem ls0 : ∀ (fuel : ℕ) {R : ℕ -> ℕ},RR R -> ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ),look l m g fuel k t z v=false -> StOk P T l k z v S -> Cod R v →
  ∀ k' ≤ k,¬ Min R m T k' t S:= by
 intro fuel
 induction fuel with
 | zero=>intro R _ k t z v S h;simp [look] at h
 | succ fuel ih =>
  intro R hR k t z v S h hs hcod k' hk hm
  change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y=>mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool)=false at h
  rw [bR,pos_eq] at h
  cases h0 : Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,cond_false] at h
   have hlen : 2 ≤ v.length:= by
    by_contra hc
    rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   obtain ⟨y,hFy,hyk⟩:=tsS X hs hm hk
   have hy:=(hFy _).symm.trans h
   beta_reduce at hy
   exact mvs X hR (fun hR'=>ih hR') hs hcod hlen hy k' hk hm hyk
end sound
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ)⊆Q) : Sol Z0 m T k Q:=hl.sol.mono le_rfl hQ
lemma Min.Z {m T k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) : Min Z0 m T k t S:=⟨h.1.rel fun d a b _=>al0 d a b,h.2⟩
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
 ⟨fun d a b S1 k0 e hb hl=>h.1 d a b S1 k0 e (hb.rel fun d a b _=>al0 d a b) (hl.rel fun d a b _=>al0 d a b),
  fun a S1 k0 t0 e e' hu hl=>h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _=>al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound {R : ℕ -> ℕ} (hR : RR R) (hR2 : ∀ d a b,(R a=0∨R b=0) -> Al R d a b) {K : ℕ} {f : ℕ -> ℕ -> ℕ -> List W -> Bool}
  (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ),f k t z v=false -> StOk P T l k z v S -> (∀ w∈v,w.r=R w.s) →
   ∀ k' ≤ k,LGt R (max0 v) m T k' t S -> NSh m T k' t (C m ({x | R x≠0}∪(S : Set ℕ))) -> False)
  {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w∈v,w.r=R w.s) (hlen : 2 ≤ v.length)
  {k' : ℕ} (hk : k' ≤ k) (hl : LGt R (max0 v) m T k' t S) (hmW : NSh m T k' t (C m ({x | R x≠0}∪(S : Set ℕ))))
  (hy : y=0∨(y=1∧v.length+t=k∧NK Z0 m T k' t S))
  (h2 : mv (look l m g K) l m g k t z v y=false)
  (h1 : ∀ (k0 : ℕ) (d : Bool) (a b : ℕ) (S1 : Finset ℕ),k'=k0+1 -> R a≠0 -> R b≠0 -> max0 v < op d a b →
   Bi Z0 d a b S S1 -> Live Z0 m T k0 t S1 →
   ∃ z' r,f (k - 1) t z' r=false∧StOk P T l (k - 1) z' r S1∧∀ w∈r,(w.s=op d a b∧w.r=0)∨w∈v) : False:= by
 have hmin : Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (C_mono Set.subset_union_right)⟩
 rcases fGt hR hR2 hl hmW with hlR | ⟨k0,d,a,b,S1,rfl,ha,hb',hlt,hb,hl1⟩
 . exact mvs X hR (fun hR'=>ls0 X K hR') hs (fun w hw=>Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR,hmin.2⟩ (hy.imp id fun ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 . obtain ⟨k,rfl⟩ : ∃ j,k=j+1:=⟨k - 1,by omega⟩
   obtain ⟨z',r,hf,hst,hmem⟩:=h1 k0 d a b S1 rfl ha hb' hlt hb hl1.toZ0
   have hfr : R (op d a b)=0:= by
    by_contra hne
    refine hmW k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen fun x hx=>?_)
    have hx':=hb.sub.2.2 hx
    simp only [Finset.mem_insert] at hx'
    rcases hx' with rfl | hx'
    . exact Or.inl (Or.inl hne)
    . exact Or.inl (Or.inr hx')
   have hmaxr : max0 r ≤ op d a b:=max0_le fun w hw hr0=>by
    rcases hmem w hw with ⟨e1,_⟩ | hwv
    . omega
    . have hle : w.s ≤ max0 v:=max0_mem_le hwv hr0
      omega
   refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) (hl1.mono hmaxr) ?_
   . intro w hw
     rcases hmem w hw with ⟨e1,e2⟩ | h
     . rw [e1,e2,hfr]
     . exact hcod w h
   . intro q u hu' hq hqt hs'
     refine hmW (q+1) u hu' (by omega) (by omega) (.bi (d:=d) (a:=a) (b:=b) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (hs'.widen ?_))
     rintro x ((hx | hx) | hx)
     . exact Or.inr (Or.inl (Or.inl hx))
     . have hx':=hb.sub.2.2 hx
       simp only [Finset.mem_insert] at hx'
       rcases hx' with rfl | hx'
       . exact Or.inl rfl
       . exact Or.inr (Or.inl (Or.inr hx'))
     . exact Or.inr (Or.inr hx)
lemma or_false' {a b : Bool} (h : (Bool.rec (motive:=fun _=>Bool) b true a : Bool)=false) : a=false∧b=false:= by
 clear X
 cases a<;>simp_all
theorem l1s {R : ℕ -> ℕ} (hR : RR R) (hR2 : ∀ d a b,(R a=0∨R b=0) -> Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
  look1 l m g K fuel k t z v=false -> StOk P T l k z v S -> (∀ w∈v,w.r=R w.s) →
   ∀ k' ≤ k,LGt R (max0 v) m T k' t S -> NSh m T k' t (C m ({x | R x≠0}∪(S : Set ℕ))) -> False:= by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;simp [look1] at h
 | succ fuel ih =>
  intro k t z v S h hs hcod k' hk hl hmW
  change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y=>Bool.rec (motive:=fun _=>Bool) (mv (look l m g K) l m g k t z v y) true
    (nodeO (max0 v) (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool)=false at h
  rw [bR,pos_eq] at h
  cases h0 : Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,cond_false] at h
   have hlen : 2 ≤ v.length:= by
    by_contra hc
    rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   have hmin : Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (C_mono Set.subset_union_right)⟩
   obtain ⟨y,hFy,hyk⟩:=tsS X hs hmin hk
   have hy:=(hFy _).symm.trans h
   beta_reduce at hy
   obtain ⟨hy1,hy2⟩:=or_false' X hy
   refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun k0 d a b S1 hk' ha hb' hlt hb hl1=>?_
   subst hk'
   obtain ⟨k,rfl⟩ : ∃ j,k=j+1:=⟨k - 1,by omega⟩
   have hcard:=hs.rep.card
   exact nOb X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hyk) hb hl1 hlt (fun h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs
    have har : wa.r≠0:= by rw [hcod wa hwa,hax];exact ha
    have hcr : wc.r≠0:= by rw [hcod wc hwc,hcy];exact hb'
    exact pAny hp (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwc) hcr) (fun e=>hb.1 (by rw [← hax,← hcy];exact congrArg L_meta_45564.X.s e))) hy1
end sound
def rawP : List ℕ:=[0xffe0007ffc0fff8601c000740001601010170000b8016101682c0a82054102c0816a205900000000000000000e8c7461d1a5a3168d24d8cd4677184ed30c8b9a3ae9a30000616fff857ffc0006fff8d80004000600037ffedfffaaaaaaaaaaaaaaaa,0x7ffc0003ffe0600000000000fffb01c1ffc70000a31823122888a142a3016380450f2287014580a36628c000000000000000011f88fc73f027e2df84c2f83bc0df289fe613887f0e07e00070c6000310001fff0fffa1bfff5fff0fff87ffec000cccccccccccccccc,0xfff00007ff800030000fff0000600000c01ffd000014900482489214445492289140a410529229291484452600000000000000002135c9aa268b4d4934693352da8a68d11d259124da2a4d7ff00d0000340001fff60002c00005fff6fffb0000dffff0f0f0f0f0f0f0f0,0x1ffe00000007ffbffe80000fff7ffd000000ddc000000026c2b0046c1aa76898c04cc16937209b004db1a6d809b000000000000000003a5912cc4b0b966e59014594ecd3b2126641bba96042967ff7600000357ffc00000002dbfff00000fffb7ffe0000ff00ff00ff00ff00,0x1ffefff7ffd000000000000fff7ffd6fffb6000000000038e336b78f003870e0e070e16dc7c2e3e371c038e00e3800000000000000003c61e30f8c2c187060018618f0e3c2dc786c20318003187ff76d6fff80000000000002dbfff5fff6000000000000ffff0000ffff0000,0x1ffefff7ffd7ffbffeb6ffe000000000000000000000003f03a6a7f01abf80ff037f0001f800fc007e003f000fc000000000000000003f81fc0ff02fe07f816df81f00fc001f8008023e0083e07ff76d6fffb57ffdfff6fff80000000000000000000000ffffffff00000000]
def xw (e : ℕ × ℕ) : ℕ:=rawP.getD e.1 0|||rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ:=rawP ++ E.map xw
def six : List (ℕ × ℕ):=[]
def rawG : List ℕ:=rawL six
def FPM : ℕ:=2 ^ 64 - 1
def FULL : ℕ:=2 ^ NN - 1
def TG : ℕ:=0x3ffdffefffafff7ffd6dffdffefffadfff6dbbbffaebff7ff76d6fffb57ffdfff6fffadbfff5fff6fffb7ffedffffeeaeae8ece0e8a0
def kmG0 : Array Nat:=#[0x0,0xe8c7461d1a5a3168d25ffcd46fff85fff0c8b9a3ae9a302c0616fff857ffc02c6fff8d815040a8605837ffedfffaaaaaaaaaaaaaaaa,0x11f88fcfff827e7ffc4c2f83bc0df29fff6138bff8e07e14670c6245311429fff0fffa1bfff5fff0fff87ffec518cccccccccccccccc,0x7fff1efc7bdfffffffffffffffffff33e7d3fffffffffffffff298f9fffffffffffffffffffb3e39ffffffffffffff00ffffff00ffff,0x2135ffea268fff493469335ffe8a68d11d25913ffa2a4d7ff00d0491342889fff65122c14825fff6fffb2908dffff0f0f0f0f0f0f0f0,0x0,0x7ffffffffffc1ff07e9387ffffffffffffffffffffffffffffffffffcaf0ffc1f9e1ffffffffffffffffffffffffffff0000ffffffff,0x0,0x3ffd12cc4b0fff7ffd01459ffefffa126641bba96042967ff76008d8357ffd31809982dbfff13600fffb7ffe1360ff00ff00ff00ff00,0x7fffffffffffffffffff273fff88e7f12cf3fc7fff17ffffffdfdfd1fffe8ffffdfd2fa7fffbfffdfffefd2bbf4d5555555555555555,0x0,0x0,0x0,0x7fffffffffffffffffff377fff8aeff13df7fd7fff3fffffffdfdfd1fffe8ffffffd2fe7fffffffffffffd2bfffff5f5f5f5f5f5f5f5,0x7fffffffffffffffff93c7fffffffffffffffffffffffffffffffffffffffff1f9f9ffffffffffffffffffffffffffffff00ffffffff]
def kmG1 : Array Nat:=#[0x0,0x3ffdffefffac18706001861ffefffadfff6c20318003187ff76d6fff8070e1c1c0e1c2dbfff5fff6e38071c01c70ffff0000ffff0000,0x0,0x7ffffff8c0ffffd207f3fffffffffff6019fc7f80f1ffffffcfb9fffeeffffab9fd38ff75e1baf1fd74feb933fff3333333333333333,0x7ffffff9d1ffffd68ff7ffffffffffffff9fcffa3ffffffffcfbffffefffffabdfffffff5f1faf9fd7cfffffffffbbbbbbbbbbbbbbbb,0x3ffdffefffafff797469b75ffefffadfff6db13ffa2b5d7ff76d6fffb478e9fff6f1e2dbfff5fff6fffb79c8dffffffff0f0fffff0f0,0x0,0x7ffffffae6ffffdb37fbfffffffffff71dbfd7ffff3ffffffcff9ffffeffffffffd3aff75e3fffffffffeb9bfffff3f3f3f3f3f3f3f3,0x0,0x3ffdffefffafff7ffd01c79ffefffadfff6dbbb9e0439e7ff76d6fffb57ffdf1c0f9c2dbfff5fff6fffb7ffe1f70ffffff00ffffff00,0x7fffffffffffffffffffa73ffffffffffffffc7fff17fffffffffffffffeeffffdfdeffffffffffffffefdebbf7dffff5555ffff5555,0x7ffffffccbfffffffff3fffffffffff667dffff96f5ffffffffb9fffffffffbb9fdb8ffffffbbf1fffffffff3fffff33ff33ff33ff33,0x7fffffffffffffffffffffff0ffc3d3f879bfffffffffffffffffffffffffffffffffd27f07bf839ffffffffffffffffffff0000ffff,0x0,0x7fffffffffffffffffffb77ffffffffffffffd7fff3ffffffffffffffffeeffffffdeffffffffffffffffdebfffffffff5f5fffff5f5]
def kmG2 : Array Nat:=#[0x0,0x0,0x3ffdffefffafff7ffd6dffdf00fc001f8008023e0083e07ff76d6fffb57ffdfff6fff803f001f800fc007e001f80ffffffff00000000,0x3ffdffefffafff7ffd6dffdf46fff85fff0c8bbe3aebe37ff76d6fffb57ffdfff6fff8dbf505fa86fd837ffedfffffffffffaaaaaaaa,0x7ffffffffffffff267f3ffffffffffffffffe7f98f1fffffffffffffeeffffebdff3cffffffffffff7cffbd33fffffff3333ffff3333,0x0,0x7ffe365ffff4b2ffff9fffed25ffff3ffffe7fdb25ffffd6dff6ffffdbffff56dbfffd7fffff5adbadadffff75b30f0f0f0f0f0f0f0f,0x7ffe767ffff5b3ffffbfffed67ffff7ffffeffdb3fffffd6dff7ffffdfffff56dffffdffffff5adfadafffffffffafafafafafafafaf,0x0,0x0,0x0,0x0,0x7ffffffffffffffffff3fffffffffffffffffff9ef5ffffffffffffffffffffbdffbcfffffffffffffffffff3fffffffff33ffffff33,0x0,0x0]
def kmG3 : Array Nat:=#[0x0,0x0,0x0,0x3ffdffefffafff7ffd6dffdffefffadfff6c223f8083f87ff76d6fffb57ffdfff6fffadbfff5fff6ff807fc01ff0ffffffffffff0000,0x0,0x7fffffffffffffffffffffffffffffff819fc7fe0f9ffffffffffffffffffffffffffff7fe1bff1fff4fff933fffffffffff33333333,0x7fffffffffffffffffffffffffffffffff9fcffe3fffffffffffffffffffffffffffffffff1fff9fffcfffffffffffffffffbbbbbbbb,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
def kmG4 : Array Nat:=#[0x0,0x0,0x45fffffffff47f91feffffffffffffffffffffffffffffb3fabfffffcab1ffffffffffffffffffffffffffffffff00ff00ffffffffff,0x4ffffffffff5ff97ffffffffffffffffffffffffffffffb3faffffffcfffffffffffffffffffffffffffffffffffaaffaaffffffffff,0x0,0x0,0x7fffffffffffffffffffffffffffffffffffe7ff8f9fffffffffffffffffffffffffffffffffffffffcfffd33fffffffffffffff3333,0x47bfffffffffffffffffffef1f3c7dffffffffffffffffbe7b9ffffffffffffffffffd2df1ffffffffffffffffff00ffffff00ffffff,0x0,0x57ffffffffffffffffffffefbf3dffffffffffffffffffbe7f9fffffffffffffffffff3fffffffffffffffffffffccffffffccffffff,0x0,0x0,0x45a7fffffff46991a6ffffeb132c4dfffffe447fffffffb27a9fffffcab12ffffffffd2d91bfffff649cb24fffff00ff00ff00ff00ff,0x4faffffffff5eb97afffffef57fffdfffffecfffffffffb2faffffffcffffffffffffdfd95bfffff659fffffffffaaffaaffaaffaaff,0x55fffffffff67ffffeffffebbf2dffffffff7cffffffffb67f9ffffffbb52fffffffff3ffffffffffffcffffffffccffccffccffccff]
def kmG5 : Array Nat:=#[0x0,0x65b7ffffffffffd9b6ffffffffae6dffffffd57ffffffffffa9ffffffeb9afffffffffedd9bfffffffffbb4ffffff0fff0fff0fff0ff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x7ffffffffffc79f1e6fffffffffffffffffe647fffffffffffffffffcaf1efffffffffffffffffffe79cf3cfffffffff00ffffff00ff,0x0]
def kmG6 : Array Nat:=#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x7fffffffffffffffffffffff13fc4dfffffe467ffffffffffffffffffffffffffffffd2ff1bffffffc9cfe4fffffffffffff00ff00ff]
def kmG7 : Array Nat:=#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]
def kmG8 : Array Nat:=#[0x7ffffffffffffffffffffffffffffffffffe667fffffffffffffffffffffffffffffffffffffffffff9cffcfffffffffffffffff00ff,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x43fe1ff07fdfffffffffffffffffffffffffffffffffff8ff9b2b0ffffffffffffffffffffffffffffffffffffff0000ffffffffffff]
def kmG9 : Array Nat:=#[0x4ffe7ff1ffffffffffffffffffffffffffffffffffffff8ff9f3ffffffffffffffffffffffffffffffffffffffffaaaaffffffffffff,0x0,0x0,0x0,0x407e03f00fd01f807e9207ffffffffffffffffffffffff81f8b2b01fca80fe01f901ffffffffffffffffffffffff00000000ffffffff,0x4efe77f1dff5bf96ffb7ffffffffffffffffffffffffff83f8f3ffffcffffe03ffffffffffffffffffffffffffffaaaaaaaaffffffff,0x51fe8fffffd27ffffede2fffffffffffffffffffffffff95ffbef25ffb94fffff9ffffffffffffffffffffffffffccccccccffffffff,0x0,0x617ffffa2fdfffc97efb37fffffffffffffffffffffffffff8bfb49ffea8ffffff51fffffffffffffffffffffffff0f0f0f0ffffffff,0x439e1cf073dfffffffffffe70f1c3d238793ffffffffff8e399290e1fffffffffffffd24707a3839ffffffffffff0000ffff0000ffff,0x4f9e7cf1f3ffffffffffffef4ffffd7fff9fffffffffff8ef9f3fffffffffffffffffdfc757e3abfffffffffffffaaaaffffaaaaffff,0x53fe9fffffdfffffffffffe7bf1dffbffff3ffffffffff9e7f9ef2e5ffffffffffffff3ffffffff9ffffffffffffccccffffccccffff,0x7fff13fc4fdfffffff9347fffffffffffffffffffffffffffff2b8dfffffff31f999ffffffffffffffffffffffffff00ff00ffffffff,0x0]
def kmAll : Array (Array Nat):=#[kmG0,kmG1,kmG2,kmG3,kmG4,kmG5,kmG6,kmG7,kmG8,kmG9]
def kz (Z : Nat) : Nat:=let h:=(Z % 64+9*(Z / 64)) % 149;(kmAll[h/15]?.getD #[])[h%15]?.getD 0
def lz (Z : ℕ) : ℕ:=Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ:=Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ:=Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ:=Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG : AA&&&TG=AA:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt : TG < 2 ^ NN:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_lt : AA < 2 ^ NN:= by decide +kernel
lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i=true) : Lg NN (mz Z) (tz Z) i∧AA.testBit i=true:= by
 have hA : AA.testBit i=true:= by
  simp only [lz,nl,Nat.testBit_and,Bool.and_eq_true] at h;exact h.1
 have hT : TG.testBit i=true:= by
  have:=congrArg (fun x=>x.testBit i) AA_TG
  simp [hA] at this;exact this
 have m1 : (mz Z).testBit i=true:= by simp [mz,no,h]
 have m2 : (mz Z).testBit (NN+i)=true:= by
  simp only [mz,no,Nat.testBit_or,Nat.shiftLeft_eq,Bool.or_eq_true]
  right
  change (lz Z <<< NN).testBit (NN+i)=true
  rw [Nat.testBit_shiftLeft];simp [h]
 refine ⟨⟨m1,m2,?_,?_⟩,hA⟩
 . simp only [tz,nl,Nat.testBit_and,hT,m1];rfl
 . simp only [tz,nl,Nat.testBit_and]
   rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))];rfl
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
 Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) 0||Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawG.all (fun w=>segsX.all (segGood w 0)&&segsY.all (segGood w NN))=true:= by decide +kernel
lemma segGood_eq {w o : ℕ} {s : ℕ × ℕ} (h : segGood w o s=true) {i j : ℕ} (h1 : s.1 < i) (h2 : i < s.2) (h3 : s.1 < j) (h4 : j < s.2) :
  w.testBit (o+i)=w.testBit (o+j):= by
 have key : ∀ i,s.1 < i -> i < s.2 -> w.testBit (o+i)=((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1):= by
  intro i h1 h2
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,show o+s.1+1+(i - s.1 - 1)=o+i by omega]
  simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
 rw [key i h1 h2,key j h3 h4]
 simp only [segGood,Bool.or_eq_true,Nat.beq_eq] at h
 rcases h with h | h<;>rw [h]
 . simp
 . rw [Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
   simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega,show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
lemma wGd {w : ℕ} (hw : w∈rawG) (Z : ℕ) : Good (lz Z) (w&&&mz Z):= by
 have h:=List.all_eq_true.1 raw_good w hw
 simp only [Bool.and_eq_true,List.all_eq_true] at h
 refine ⟨fun i j hij h1 h2=>?_,fun i j hij h1 h2=>?_⟩<;>obtain ⟨s,hs,a1,a2,a3,a4⟩:=hij
 . have:=segGood_eq (h.1 s hs) a1 a2 a3 a4
   simp only [Nat.zero_add] at this
   rw [Nat.testBit_and,Nat.testBit_and,this,(lz_lg Z i h1).1.1,(lz_lg Z j h2).1.1]
 . have:=segGood_eq (h.2 s hs) a1 a2 a3 a4
   rw [Nat.testBit_and,Nat.testBit_and,this,(lz_lg Z i h1).1.2.1,(lz_lg Z j h2).1.2.1]
noncomputable section
def pL (L : List ℕ) : ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun d _ ih=>Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L)=2 ^ 5 * pL L+d:= by
 change (pL L <<< 5)+d=_;rw [Nat.shiftLeft_eq];ring
lemma pL_pk (L : List ℕ) : pL L=pk L.length (fun j=>L.getD j 0):= by
 induction L with
 | nil=>simp [pL,pk]
 | cons d L ih =>
  rw [pL_cons,ih,pk,pk,List.length_cons,Finset.sum_range_succ',Finset.mul_sum]
  simp only [Nat.mul_zero,pow_zero,mul_one,List.getD_cons_zero,List.getD_cons_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _=>?_
  rw [show 5 * (j+1)=5 * j+5 by ring,pow_add];ring
lemma pL_bit {L : List ℕ} (h : ∀ d∈L,d ≤ 1) : ∀ i,(pL L).testBit i=true↔(i % 5=0∧i / 5 < L.length∧L.getD (i / 5) 0=1):= by
 induction L with
 | nil=>intro i;simp [pL]
 | cons d L ih =>
  intro i
  have hd:=h d (by simp)
  have ih:=ih fun x hx=>h x (by simp [hx])
  rw [pL_cons,Nat.testBit_two_pow_mul_add _ (by omega)]
  split_ifs with hi
  . have : i / 5=0:= by omega
    rw [this]
    rcases Nat.eq_zero_or_pos i with rfl | hp
    . interval_cases d<;>simp
    . constructor
      . intro hb
        have : d.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
        rw [this] at hb;simp at hb
      . intro hb;omega
  . rw [ih,show i / 5=(i - 5) / 5+1 by omega]
    simp only [List.length_cons,List.getD_cons_succ]
    constructor
    . rintro ⟨a,b,c⟩;exact ⟨by omega,by omega,c⟩
    . rintro ⟨a,b,c⟩;exact ⟨by omega,by omega,c⟩
lemma pL_isPk {L : List ℕ} (h : ∀ d∈L,d ≤ 1) : isPk L.length (pL L):=fun i hi=>by
 have:=(pL_bit h i).1 hi;exact ⟨this.1,this.2.1⟩
def bit01 (b : Bool) : ℕ:=bif b then 1 else 0
def mkW (l : ℕ) (P : List ℕ) (s : ℕ) : W:=mkWC l s (pL (P.map fun n=>bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n=>bit01 (Nat.beq (Nat.land s n) n)))
 (Nat.lor (pL (P.map fun n=>bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n=>bit01 (Nat.beq (Nat.land s n) n)))) 3
lemma kWs (l : ℕ) (P : List ℕ) (s : ℕ) : SpOk l (mkW l P s):=mWs l _ _ _ _ _
lemma mkW_ok (l : ℕ) (P : List ℕ) (s : ℕ) : WOk P (mkW l P s):= by
 have h01 : ∀ f : ℕ -> Bool,∀ d∈P.map (fun n=>bit01 (f n)),d ≤ 1:= by
  intro f d hd;simp only [List.mem_map] at hd
  obtain ⟨n,_,rfl⟩:=hd;cases f n<;>simp [bit01]
 have bt : ∀ f : ℕ -> Bool,∀ j < P.length,(pL (P.map fun n=>bit01 (f n))).testBit (5 * j)=true -> f (P.getD j 0)=true:= by
  intro f j hj h
  have h:=((pL_bit (h01 f) _).1 h).2.2
  rw [show 5 * j / 5=j by omega,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj] at h
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
  simp at h ⊢
  cases hf : f P[j]<;>simp [bit01,hf] at h ⊢
 refine ⟨?_,?_,rfl,fun j hj h=>?_,fun j hj h=>?_⟩
 . have:=pL_isPk (h01 fun n=>Nat.beq (Nat.land s n) 0);rwa [List.length_map] at this
 . have:=pL_isPk (h01 fun n=>Nat.beq (Nat.land s n) n);rwa [List.length_map] at this
 . exact Nat.eq_of_beq_eq_true (bt (fun n=>Nat.beq (Nat.land s n) 0) j hj h)
 . exact Nat.eq_of_beq_eq_true (bt (fun n=>Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def addS (o : W) (v : List W) : List W:=List.rec (motive:=fun _=>List W) [o]
 (fun w t ih=>Bool.rec (motive:=fun _=>List W) (w :: ih) (Bool.rec (motive:=fun _=>List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (l : ℕ) (P : List ℕ) (m : ℕ) (L : List ℕ) : List W:=List.rec (motive:=fun _=>List W) []
 (fun w _ ih=>Bool.rec (motive:=fun _=>List W) (Bool.rec (motive:=fun _=>List W) (addS (mkW l P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v : List W) : (List W -> Bool) -> Bool:=List.rec (motive:=fun _=>(List W -> Bool) -> Bool) (fun h=>h [])
 (fun w _ ih h=>st w.s fun s=>st w.a fun a=>st w.b fun b=>st w.c fun c=>ih fun r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ -> (List W -> Bool) -> Bool:=List.rec (motive:=fun _=>ℕ -> (List W -> Bool) -> Bool) (fun _ h=>h [])
 (fun w t ih c h=>Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
  (st (Nat.lor c (sp d l w.s)) fun c=>ih c fun r=>h (w :: r))) v
def sumc (v : List W) : ℕ:=List.rec (motive:=fun _=>ℕ) 0 (fun w _ ih=>Nat.add w.c ih) v
def MM : ℕ:=45
def hb (H x : ℕ) : Bool:=Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X -> X -> Bool) (xs : List X) : Bool :=
 List.rec (motive:=fun _=>Bool) false (fun a r ih=>Bool.rec (motive:=fun _=>Bool) ih true
  (scan (fun x=>Bool.rec (motive:=fun _=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
 Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
  Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
   (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs=>pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def hasP (p : ℕ) (v : List W) : Bool:=Bool.rec (motive:=fun _=>Bool)
 (List.rec (motive:=fun _=>Bool) false (fun w _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def stV (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
 Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false
  (child (fun z r=>topC l m g K H ph K t z r) g (fun h=>h v) (Nat.sub B (sumc v)))
  (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
lemma frc_eq (v : List W) : ∀ h,frc v h=h v:= by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h
  change st w.s (fun s=>st w.a fun a=>st w.b fun b=>st w.c fun c=>frc v fun r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN⟩ :: r))=_
  simp only [st_eq];rw [ih]
lemma aSf {d : Bool} {l : ℕ} {v : List W} : ∀ {c : ℕ} {h : List W -> Bool},(∀ i,c.testBit i=true -> l.testBit i=true) -> anySub d l v c h=false →
  ∀ r,r.Sublist v -> (∀ i,l.testBit i=true -> c.testBit i=true∨(cov d l r).testBit i=true) -> h r=false:= by
 induction v with
 | nil=>intro c h _ hh r hr _;rw [List.sublist_nil.1 hr];exact hh
 | cons w v ih =>
  intro c h hcl hh r hr hcov
  change (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
   (st (Nat.lor c (sp d l w.s)) fun c=>anySub d l v c fun r=>h (w :: r)) : Bool)=false at hh
  rw [bR,bR,st_eq] at hh
  cases h1 : anySub d l v (Nat.lor c (sp d l w.s)) (fun r=>h (w :: r)) with
  | true=>rw [h1] at hh;simp at hh
  | false =>
   rw [h1,Bool.cond_false] at hh
   have hc2 : ∀ i,(cov d l v).testBit i=true -> l.testBit i=true:= by
    intro i hi
    obtain ⟨w',_,hw'⟩:=(cov_bit _ _ _ _).1 hi
    rw [sp_bit,Bool.and_eq_true] at hw';exact hw'.1
   cases hr with
   | cons _ hr =>
    have : Nat.beq (Nat.lor c (cov d l v)) l=true:= by
     rw [Nat.beq_eq]
     apply Nat.eq_of_testBit_eq;intro i
     rw [no,Nat.testBit_or]
     cases hli : l.testBit i with
     | false =>
      by_contra hc
      rw [Bool.not_eq_false,Bool.or_eq_true] at hc
      rcases hc with h | h
      . rw [hcl i h] at hli;simp at hli
      . rw [hc2 i h] at hli;simp at hli
     | true =>
      rcases hcov i hli with h | h
      . rw [h];rfl
      . obtain ⟨w',hw',h2⟩:=(cov_bit _ _ _ _).1 h
        rw [(cov_bit d l i v).2 ⟨w',hr.subset hw',h2⟩];simp
    rw [this,Bool.cond_true] at hh
    exact ih hcl hh r hr hcov
   | cons_cons _ hr =>
    rename_i r'
    refine ih (c:=Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
    . intro i hi
      rw [no,Nat.testBit_or,Bool.or_eq_true] at hi
      rcases hi with h | h
      . exact hcl i h
      . rw [sp_bit,Bool.and_eq_true] at h;exact h.1
    . intro i hi
      rw [no,Nat.testBit_or,Bool.or_eq_true]
      rcases hcov i hi with h | h
      . exact Or.inl (Or.inl h)
      . change (Nat.lor (sp d l w.s) (cov d l r')).testBit i=true at h
        rw [no,Nat.testBit_or,Bool.or_eq_true] at h
        rcases h with h | h
        . exact Or.inl (Or.inr h)
        . exact Or.inr h
lemma addS_cons (o w : W) (t : List W) : addS o (w :: t)=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t:= by
 change Bool.rec (motive:=fun _=>List W) (w :: addS o t) (Bool.rec (motive:=fun _=>List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)=_
 cases Nat.ble w.s o.s<;>cases Nat.beq o.s w.s<;>rfl
def Srt (v : List W) : Prop:=v.Pairwise (fun a b=>b.s < a.s)
lemma addS_spec {o : W} {v : List W} (hv : Srt v) : Srt (addS o v)∧(∀ w∈addS o v,w=o∨w∈v) ∧
  (∃ w∈addS o v,w.s=o.s)∧∀ w∈v,w∈addS o v:= by
 induction v with
 | nil=>exact ⟨List.pairwise_singleton _ _,by simp [addS],⟨o,by simp [addS],rfl⟩,by simp⟩
 | cons x t ih =>
  have hp:=List.pairwise_cons.1 hv
  obtain ⟨i1,i2,i3,i4⟩:=ih hp.2
  rw [addS_cons]
  cases h1 : Nat.ble x.s o.s with
  | true =>
   have hle:=Nat.le_of_ble_eq_true h1
   cases h2 : Nat.beq o.s x.s with
   | true=>exact ⟨hv,fun w hw=>Or.inr hw,⟨x,by simp,(Nat.eq_of_beq_eq_true h2).symm⟩,fun w hw=>hw⟩
   | false =>
    have hne : o.s≠x.s:=fun e=>by rw [e,Nat.beq_refl] at h2;simp at h2
    refine ⟨List.pairwise_cons.2 ⟨fun w hw=>?_,hv⟩,fun w hw=>by simpa using hw,⟨o,by simp,rfl⟩,fun w hw=>by simp at hw ⊢;tauto⟩
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    . omega
    . have:=hp.1 w hw;omega
  | false =>
   have hlt : o.s < x.s:= by
    by_contra hc;rw [Nat.ble_eq_true_of_le (by omega)] at h1;simp at h1
   refine ⟨List.pairwise_cons.2 ⟨fun w hw=>?_,i1⟩,fun w hw=>?_,?_,fun w hw=>?_⟩
   . rcases i2 w hw with rfl | h
     . exact hlt
     . exact hp.1 w h
   . simp only [Bool.cond_false,List.mem_cons] at hw ⊢
     rcases hw with rfl | hw
     . simp
     . rcases i2 w hw with h | h<;>simp [h]
   . obtain ⟨w,hw,e⟩:=i3;exact ⟨w,by simp [hw],e⟩
   . simp only [Bool.cond_false,List.mem_cons] at hw ⊢
     rcases hw with rfl | hw
     . simp
     . exact Or.inr (i4 w hw)
lemma aSp (l : ℕ) (P : List ℕ) (m : ℕ) (L : List ℕ) : Srt (avl l P m L)∧(∀ w∈avl l P m L,∃ x∈L,w=mkW l P (x&&&m)) ∧
  ∀ x∈L,x&&&m≠0 -> x&&&m≠m -> ∃ w∈avl l P m L,w.s=x&&&m:= by
 induction L with
 | nil=>exact ⟨List.Pairwise.nil,by simp [avl],by simp⟩
 | cons y L ih =>
  obtain ⟨i1,i2,i3⟩:=ih
  have e : avl l P m (y :: L)=bif Nat.beq (Nat.land y m) 0 then avl l P m L else bif Nat.beq (Nat.land y m) m then avl l P m L else addS (mkW l P (Nat.land y m)) (avl l P m L):= by
   change Bool.rec (motive:=fun _=>List W) (Bool.rec (motive:=fun _=>List W) (addS (mkW l P (Nat.land y m)) (avl l P m L)) (avl l P m L) (Nat.beq (Nat.land y m) m)) (avl l P m L) (Nat.beq (Nat.land y m) 0)=_
   cases Nat.beq (Nat.land y m) 0<;>cases Nat.beq (Nat.land y m) m<;>rfl
  have old : ∀ w∈avl l P m L,∃ x∈y :: L,w=mkW l P (x&&&m):=fun w hw=>by
   obtain ⟨x,hx,e⟩:=i2 w hw;exact ⟨x,by simp [hx],e⟩
  rw [e]
  cases h1 : Nat.beq (Nat.land y m) 0 with
  | true =>
   refine ⟨i1,old,fun x hx h2 h3=>?_⟩
   simp only [List.mem_cons] at hx
   rcases hx with rfl | hx
   . exact absurd (Nat.eq_of_beq_eq_true h1) h2
   . exact i3 x hx h2 h3
  | false =>
   cases h1' : Nat.beq (Nat.land y m) m with
   | true =>
    refine ⟨i1,old,fun x hx h2 h3=>?_⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    . exact absurd (Nat.eq_of_beq_eq_true h1') h3
    . exact i3 x hx h2 h3
   | false =>
    obtain ⟨j1,j2,j3,j4⟩:=addS_spec (o:=mkW l P (Nat.land y m)) i1
    refine ⟨j1,fun w hw=>?_,fun x hx h2 h3=>?_⟩
    . rcases j2 w hw with rfl | h
      . exact ⟨y,by simp,rfl⟩
      . exact old w h
    . simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      . exact j3
      . obtain ⟨w,hw,e⟩:=i3 x hx h2 h3;exact ⟨w,j4 w hw,e⟩
lemma pairsC_false {H : ℕ} {h : X -> X -> Bool} {xs : List X} (hp : pairsC H h xs=false) :
  xs.Pairwise (fun a b=>hb H (a.s+b.s)=true -> h a b=false):= by
 induction xs with
 | nil=>simp
 | cons a r ih =>
  change (Bool.rec (motive:=fun _=>Bool) (pairsC H h r) true
   (scan (fun x=>Bool.rec (motive:=fun _=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r) : Bool)=false at hp
  rw [bR] at hp
  rw [List.pairwise_cons]
  constructor
  . intro b hbm hi
    have h1 : scan (fun x=>Bool.rec (motive:=fun _=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r=false:= by
     revert hp
     cases scan (fun x=>Bool.rec (motive:=fun _=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r<;>simp
    have h2:=sF0 h1 b hbm
    beta_reduce at h2
    rw [bR] at h2
    have h3 : hb H (Nat.add a.s b.s)=true:=hi
    rwa [h3,Bool.cond_true] at h2
  . apply ih;revert hp;cases pairsC H h r<;>simp
def mFull (M : List (ℕ × ℕ)) : Bool:=(List.range MM).all (fun r=>M.any (fun p=>hb p.1 r))&&M.any (fun p=>Nat.beq p.2 1)
lemma hb_mod (H x : ℕ) : hb H x=hb H (x % MM):= by
 unfold hb
 change Nat.beq ((H >>> (x % MM))&&&1) 1=Nat.beq ((H >>> (x % MM % MM))&&&1) 1
 rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b,(R a=0∨R b=0) -> Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
  (hM : mFull M=true) (h : ∀ p∈M,topC l m g K p.1 p.2 k t z v=false) (hs : StOk P T l k z v S) (hcod : ∀ w∈v,w.r=R w.s)
  (hmax0 : max0 v=0)
  {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : NSh m T k' t (C m ({x | R x≠0}∪(S : Set ℕ)))) : False:= by
 simp only [mFull,Bool.and_eq_true,List.all_eq_true,List.mem_range,List.any_eq_true] at hM
 obtain ⟨hM1,p0,hp0,hp1⟩:=hM
 have un : ∀ p∈M,2 ≤ v.length∧tst (pos' t) l (k+1 - t) v (fun y =>
   Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
   (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs=>pairsC p.1 h (fs xs))))=false:= by
  intro p hp
  have h:=h p hp
  change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y =>
   Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
   (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs=>pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool)=false at h
  rw [bR,pos_eq] at h
  cases h0 : Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,cond_false] at h
   refine ⟨?_,h⟩
   by_contra hc
   rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
 have hmin : Min Z0 m T k' t S:=⟨hl,hmW.mono (C_mono Set.subset_union_right)⟩
 obtain ⟨y,hFy,hyk⟩:=tsS X hs hmin hk
 have un2:=fun p hp=>(hFy _).symm.trans (un p hp).2
 have hlgt : LGt R (max0 v) m T k' t S:= by rw [hmax0];exact hl.toGt0 hmin.2
 refine one_sound X hR hR2 (K:=K) (f:=look1 l m g K K) (l1s X hR hR2 (K:=K) K) hs hcod (un p0 hp0).1 hk hlgt hmW hyk ?_ ?_
 . have:=(or_false' X (un2 p0 hp0)).2
   rw [bR,hp1,cond_true] at this;exact this
 . intro k0 d a b S1 hk' ha hb' _ hbi hl1
   subst hk'
   obtain ⟨k,rfl⟩ : ∃ j,k=j+1:=⟨k - 1,by omega⟩
   have hcard:=hs.rep.card
   obtain ⟨p,hpM,hpb⟩:=hM1 ((a+b) % MM) (Nat.mod_lt _ (by decide))
   rw [← hb_mod] at hpb
   exact nB X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hbi hl1 hyk) hbi hl1 (fun h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs
    have har : wa.r≠0:= by rw [hcod wa hwa,hax];exact ha
    have hcr : wc.r≠0:= by rw [hcod wc hwc,hcy];exact hb'
    have hpw:=pairsC_false hp
    have : Std.Symm (fun u w : L_meta_45564.X=>hb p.1 (u.s+w.s)=true -> (h u w=false∨h w u=false)) :=
     ⟨fun u w h e=>(h (by rw [Nat.add_comm];exact e)).symm⟩
    exact (hpw.imp (S:=fun u w=>hb p.1 (u.s+w.s)=true -> (h u w=false∨h w u=false)) fun h e=>Or.inl (h e)).forall
     (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwc) hcr)
     (fun e=>hbi.1 (by rw [← hax,← hcy];exact congrArg L_meta_45564.X.s e)) (by change hb p.1 (wa.s+wc.s)=true;rw [hax,hcy];exact hpb)) (or_false' X (un2 p hpM)).1
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ:={x | ∃ w∈rawL E,x=w&&&mz Z}
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop:=∀ q < L,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q : List (ℕ × ℕ)) : List ℕ:=Q.map (fun e=>mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool:=!Nat.beq (tz Z) 0&&!Nat.beq (tz Z) (mz Z)&&Q.all (fun e=>Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
 !Nat.beq (tz e.1) 0&&!Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ:=(E.map fun e=>Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
 (fun l=>(fun m=>(fun P=>(fun g=>(fun B=>(fun p =>
  frc (avl l P m (rawL E)) (fun v=>st l fun l=>st m fun m=>st g fun g=>st B fun B=>st p fun p =>
   anySub (pos t) l v 0 (fun r=>stV l m g B K t p H ph r)))
  (pwr E Z)) (pL (Q.map fun e=>16+(K - e.2)))) (pL (Q.map fun _=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma tz_sub {Z Z' : ℕ} (h : mz Z'&&&mz Z=mz Z') : tz Z&&&mz Z'=tz Z':= by
 simp only [tz,nl,Nat.and_assoc];rw [Nat.and_comm (mz Z),h]
lemma Im_WZ {E : List (ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z'&&&mz Z=mz Z') {S : Finset ℕ} (hS : (S : Set ℕ)⊆WZ E Z) : Im (mz Z') S⊆WZ E Z':= by
 rintro x ⟨y,hy,rfl⟩
 obtain ⟨w,hw,rfl⟩:=hS hy
 exact ⟨w,hw,by simp only [Nat.and_assoc];rw [Nat.and_comm (mz Z),h]⟩
lemma sEq {P : List ℕ} {v : List W} (hw : ∀ w∈v,WOk P w) : sumc v=pk P.length (cnt v):= by
 induction v with
 | nil=>simp [sumc,pk,cnt]
 | cons w v ih =>
  change w.c+sumc v=_
  rw [ih fun x hx=>hw x (by simp [hx]),fl_pk (hw w (by simp)),pk_add]
  exact pCg fun j _=>by rw [cnt_cons]
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e=>16+(K - e.2))=pk (PZ Q).length (fun j=>16+(K - (Q.getD j (0,K)).2)):= by
 rw [pL_pk,PZ,List.length_map,List.length_map]
 refine pCg fun j hj=>?_
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
open Classical in
noncomputable def RZ (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ -> ℕ:=fun s=>if s∈WZ E Z then 3 else 0
lemma RZ_set (E : List (ℕ × ℕ)) (Z : ℕ) : {x | RZ E Z x≠0}=WZ E Z:= by
 ext x;simp only [RZ,Set.mem_setOf_eq];split_ifs with h<;>simp [h]
lemma RZ_R (E : List (ℕ × ℕ)) (Z : ℕ) : RR (RZ E Z):= by
 intro d a b ha hb h
 have h3 : ∀ x,RZ E Z x≠0 -> RZ E Z x=3:= by
  intro x hx;unfold RZ at hx ⊢;split_ifs at hx ⊢ with h
  . rfl
  . simp at hx
 unfold Al at h
 rw [h3 a ha,h3 b hb] at h
 cases d<;>simp at h
lemma RZ_R2 (E : List (ℕ × ℕ)) (Z : ℕ) : ∀ d a b,(RZ E Z a=0∨RZ E Z b=0) -> Al (RZ E Z) d a b:= by
 intro d a b h
 unfold Al
 rcases h with h | h<;>rw [h]<;>simp
lemma hPk {p : ℕ} {v : List W} (h : p=0∨∃ w∈v,w.s=p) : hasP p v=true:= by
 unfold hasP
 rw [bR]
 rcases h with rfl | ⟨w,hw,rfl⟩
 . rfl
 . have : (List.rec (motive:=fun _=>Bool) false (fun w' _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq w'.s w.s)) v : Bool)=true:= by
    induction v with
    | nil=>simp at hw
    | cons x v ih =>
     change (Bool.rec (motive:=fun _=>Bool) (List.rec (motive:=fun _=>Bool) false (fun w' _ ih=>Bool.rec (motive:=fun _=>Bool) ih true (Nat.beq w'.s w.s)) v : Bool) true (Nat.beq x.s w.s) : Bool)=true
     rw [bR]
     simp only [List.mem_cons] at hw
     rcases hw with rfl | hw
     . rw [Nat.beq_refl];rfl
     . rw [ih hw];cases Nat.beq x.s w.s<;>rfl
   rw [this];cases Nat.beq w.s 0<;>rfl
lemma rLs {E : List (ℕ × ℕ)} (hE : ∀ e∈E,e∈six) {w : ℕ} (hw : w∈rawL E) : w∈rawG:= by
 simp only [rawG,rawL,List.mem_append,List.mem_map] at hw ⊢
 rcases hw with h | ⟨e,he,rfl⟩
 . exact Or.inl h
 . exact Or.inr ⟨e,hE e he,rfl⟩
theorem imp_of_live {E Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
  (hE : E=[]∨∃ e∈six,E=[e]∧Imp [] Z L) (hp : pOk Z Q=true) (hL : L ≤ 15)
  (hI : ∀ e∈Q,Imp E e.1 e.2)
  (hk : k < L) (hS : (S : Set ℕ)⊆C (mz Z) (WZ E Z)) (hl : Live Z0 (mz Z) (tz Z) k t S)
  (hmin : ∀ q < k,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)))
  (hb : (∃ e∈Q,L ≤ e.2)∨∃ M : List (ℕ × ℕ),mFull M=true∧∀ p∈M,chk E Q Z (L - 1) t p.1 p.2=false) : False:= by
 simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at hp
 obtain ⟨⟨hp0,hp1⟩,hp2⟩:=hp
 have nb : ∀ {x y : ℕ},Nat.beq x y=false -> x≠y:=fun h e=>by rw [e,Nat.beq_refl] at h;simp at h
 have hT : tz Z&&&mz Z=tz Z:= by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 have hE6 : ∀ e∈E,e∈six:= by
  rcases hE with rfl | ⟨e,he,rfl,_⟩
  . simp
  . intro e' he';simp only [List.mem_singleton] at he';rw [he'];exact he
 classical
 have hCS : C (mz Z) (S : Set ℕ)⊆C (mz Z) (WZ E Z):= by
  rintro x (hx | hx)
  . exact hS hx
  . exact Or.inr hx
 have hm : Min Z0 (mz Z) (tz Z) k t S:=⟨hl,(NSh.of_sol hmin).mono hCS⟩
 have hbd : ∀ x∈S,x&&&mz Z=x:= by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩ | h
  . rw [Nat.and_assoc,Nat.and_self]
  . simp at h;rcases h with rfl | rfl<;>simp
 obtain ⟨h0,h1⟩:=hm.proper hT (nb hp0) (nb hp1) hbd
 have hSW : (S : Set ℕ)⊆WZ E Z:= by
  intro x hx
  rcases hS hx with h | h
  . exact h
  . simp at h;rcases h with rfl | rfl
    . exact absurd hx h0
    . exact absurd hx h1
 have hproj : ∀ e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:= by
  intro e he
  obtain ⟨⟨a,b⟩,c⟩:=hp2 e he
  exact ⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
 have hno : ∀ e∈Q,∀ q < e.2,¬ Sol Z0 (mz e.1) (tz Z&&&mz e.1) q (C (mz e.1) (Im (mz e.1) S)):= by
  intro e he q hq hs
  have h3:=(hproj e he).1
  rw [tz_sub h3] at hs
  exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
 have htk:=hm.size.2
 rcases hb with ⟨e,he,hle⟩ | hb
 . have h3:=hproj e he
   obtain ⟨q',hq',hs'⟩:=hm.const h3.1 (by rw [tz_sub h3.1];exact h3.2.1) (by rw [tz_sub h3.1];exact h3.2.2)
   exact hno e he q' (by omega) hs'
 have hpw : pwr E Z=0∨pwr E Z∈S:= by
  rcases hE with rfl | ⟨e,he,rfl,hraw⟩
  . exact Or.inl rfl
  . by_contra hc
    push Not at hc
    refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
    intro x hx
    obtain ⟨w,hw,rfl⟩:=hSW hx
    simp only [rawL,List.mem_append,List.map_cons,List.map_nil,List.mem_singleton] at hw
    rcases hw with hw | rfl
    . exact Or.inl ⟨w,by simp [rawL,hw],rfl⟩
    . have hx : xw e&&&mz Z∈S:= by simpa using hx
      exact absurd (show pwr [e] Z∈S from hx) hc.2
 obtain ⟨M,hMf,hchk⟩:=hb
 obtain ⟨a1,a2,a3⟩:=aSp (lz Z) (PZ Q) (mz Z) (rawL E)
 set v:=(avl (lz Z) (PZ Q) (mz Z) (rawL E)).filter (fun w=>decide (w.s∈S)) with hv
 have hsub : v.Sublist (avl (lz Z) (PZ Q) (mz Z) (rawL E)):=List.filter_sublist
 have hnd : (v.map W.s).Nodup:= by
  rw [List.Nodup,List.pairwise_map]
  exact (a1.sublist hsub).imp fun h=>Nat.ne_of_gt h
 have hrep : Rep v S:= by
  refine ⟨hnd,Finset.ext fun x=>?_⟩
  rw [List.mem_toFinset,List.mem_map]
  constructor
  . rintro ⟨w,hw,rfl⟩
    rw [hv,List.mem_filter] at hw;simpa using hw.2
  . intro hx
    obtain ⟨w,hw,rfl⟩:=hSW hx
    obtain ⟨w',hw',e⟩:=a3 w hw (fun e=>h0 (e▸hx)) (fun e=>h1 (e▸hx))
    exact ⟨w',by rw [hv,List.mem_filter];exact ⟨hw',by simpa [e] using hx⟩,e⟩
 have hwok : ∀ w∈v,WOk (PZ Q) w:= by
  intro w hw
  obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact mkW_ok _ _ _
 have hcod : ∀ w∈v,w.r=RZ E Z w.s:= by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw)
  have : x&&&mz Z∈WZ E Z:=⟨x,hx,rfl⟩
  change 3=RZ E Z (x&&&mz Z)
  rw [RZ,if_pos this]
 have hgood : ∀ w∈v,Good (lz Z) w.s:= by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact wGd (rLs hE6 hx) Z
 have hPlen : (PZ Q).length=Q.length:= by simp [PZ]
 have hPget : ∀ j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1∧Q.getD j (0,L - 1)∈Q:= by
  intro j hj
  rw [hPlen] at hj
  simp [PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z):= by
  refine ⟨fun i hi=>lz_lg Z i hi,fun j hj=>?_,?_⟩
  . obtain ⟨e1,e2⟩:=hPget j hj
    have h3:=hproj _ e2
    rw [e1,tz_sub h3.1];exact h3
  . rw [pL_pk,List.length_map,hPlen]
    refine pCg fun j hj=>?_
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j=>L - 1 - (Q.getD j (0,L - 1)).2) S:= by
  intro j hj q hq
  obtain ⟨e1,e2⟩:=hPget j hj
  have hq' : q+(L - 1 - (Q.getD j (0,L - 1)).2) < L - 1:=hq
  rw [e1];exact hno _ e2 q (by omega)
 have hle:=cLe X hrep hwok hcl hm (by omega)
 have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v) v S:= by
  have hspok : ∀ w∈v,SpOk (lz Z) w:=fun w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact kWs _ _ _
  refine ⟨hrep,hwok,hgood,hspok,_,fun j _=>by omega,hcl,?_⟩
  rw [sEq hwok,pk16,pSb]
  intro j hj;have:=hle j hj;omega
 have hcov : ∀ i,(lz Z).testBit i=true -> (0 : ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:= by
  intro i hli
  right
  rw [cov_bit]
  obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=lz_lg Z i hli
  obtain ⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2
  obtain ⟨w',hw',rfl⟩:=hrep.mem.1 hw
  exact ⟨w',hw',by rw [sp_bit,hli,pos_eq,hs];rfl⟩
 have hsz:=hm.size.1
 have hcard:=hrep.card
 have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=Nat.ble_eq_true_of_le (by
  change v.length ≤ L - 1+1 - t;omega)
 have hhas : hasP (pwr E Z) v=true:=hPk (hpw.imp id fun h=>hrep.mem.1 h)
 have all : ∀ p∈M,topC (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v) v=false:= by
  intro p hpM
  have h2:=hchk p hpM
  simp only [chk,frc_eq,st_eq] at h2
  have h3:=aSf (by simp) h2 v hsub hcov
  simp only [stV,bR,hhas,hble,Bool.cond_true] at h3
  exact chS X (f:=fun z r=>topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h=>rfl) hst hm (by omega) h3
 have hmax0 : max0 v=0:=max0_zero fun w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);simp [mkW,mkWC]
 refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod hmax0 (by omega) hl ?_
 intro q u _ hq _ hs
 rw [RZ_set] at hs
 refine hmin q hq (hs.sol.mono le_rfl ?_)
 rintro x ((hx | hx) | hx)
 . exact Or.inl hx
 . exact Or.inl (hSW hx)
 . exact Or.inr hx
theorem imp_of {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E=[]∨∃ e∈six,E=[e]∧Imp [] Z L) (hp : pOk Z Q=true) (hL : L ≤ 15) (hI : ∀ e∈Q,Imp E e.1 e.2)
  (hb : (∃ e∈Q,L ≤ e.2)∨∀ t < L,∃ M : List (ℕ × ℕ),mFull M=true∧∀ p∈M,chk E Q Z (L - 1) t p.1 p.2=false) : Imp E Z L:= by
 intro q hq hsol
 simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at hp
 obtain ⟨⟨hp0,hp1⟩,hp2⟩:=hp
 have nb : ∀ {x y : ℕ},Nat.beq x y=false -> x≠y:=fun h e=>by rw [e,Nat.beq_refl] at h;simp at h
 have hT : tz Z&&&mz Z=tz Z:= by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 have hE6 : ∀ e∈E,e∈six:= by
  rcases hE with rfl | ⟨e,he,rfl,_⟩
  . simp
  . intro e' he';simp only [List.mem_singleton] at he';rw [he'];exact he
 classical
 have hex : ∃ q,Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)):=⟨q,hsol⟩
 have hqL : Nat.find hex < L:=lt_of_le_of_lt (Nat.find_min' hex hsol) hq
 obtain ⟨k,hk,t,S,hS,hl⟩:=(Nat.find_spec hex).live
 have hCS : C (mz Z) (S : Set ℕ)⊆C (mz Z) (WZ E Z):= by
  rintro x (hx | hx)
  . exact hS hx
  . exact Or.inr hx
 have hkeq : k=Nat.find hex:=le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
 have hm : Min Z0 (mz Z) (tz Z) k t S:=⟨hl,(NSh.of_sol fun q' hq'=>Nat.find_min hex (by omega)).mono hCS⟩
 have hbd : ∀ x∈S,x&&&mz Z=x:= by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩ | h
  . rw [Nat.and_assoc,Nat.and_self]
  . simp at h;rcases h with rfl | rfl<;>simp
 obtain ⟨h0,h1⟩:=hm.proper hT (nb hp0) (nb hp1) hbd
 have hSW : (S : Set ℕ)⊆WZ E Z:= by
  intro x hx
  rcases hS hx with h | h
  . exact h
  . simp at h;rcases h with rfl | rfl
    . exact absurd hx h0
    . exact absurd hx h1
 have hproj : ∀ e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:= by
  intro e he
  obtain ⟨⟨a,b⟩,c⟩:=hp2 e he
  exact ⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
 have hno : ∀ e∈Q,∀ q < e.2,¬ Sol Z0 (mz e.1) (tz Z&&&mz e.1) q (C (mz e.1) (Im (mz e.1) S)):= by
  intro e he q hq hs
  have h3:=(hproj e he).1
  rw [tz_sub h3] at hs
  exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
 have htk:=hm.size.2
 rcases hb with ⟨e,he,hle⟩ | hb
 . have h3:=hproj e he
   obtain ⟨q',hq',hs'⟩:=hm.const h3.1 (by rw [tz_sub h3.1];exact h3.2.1) (by rw [tz_sub h3.1];exact h3.2.2)
   exact hno e he q' (by omega) hs'
 have hpw : pwr E Z=0∨pwr E Z∈S:= by
  rcases hE with rfl | ⟨e,he,rfl,hraw⟩
  . exact Or.inl rfl
  . by_contra hc
    push Not at hc
    refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
    intro x hx
    obtain ⟨w,hw,rfl⟩:=hSW hx
    simp only [rawL,List.mem_append,List.map_cons,List.map_nil,List.mem_singleton] at hw
    rcases hw with hw | rfl
    . exact Or.inl ⟨w,by simp [rawL,hw],rfl⟩
    . have hx : xw e&&&mz Z∈S:= by simpa using hx
      exact absurd (show pwr [e] Z∈S from hx) hc.2
 obtain ⟨M,hMf,hchk⟩:=hb t (by omega)
 obtain ⟨a1,a2,a3⟩:=aSp (lz Z) (PZ Q) (mz Z) (rawL E)
 set v:=(avl (lz Z) (PZ Q) (mz Z) (rawL E)).filter (fun w=>decide (w.s∈S)) with hv
 have hsub : v.Sublist (avl (lz Z) (PZ Q) (mz Z) (rawL E)):=List.filter_sublist
 have hnd : (v.map W.s).Nodup:= by
  rw [List.Nodup,List.pairwise_map]
  exact (a1.sublist hsub).imp fun h=>Nat.ne_of_gt h
 have hrep : Rep v S:= by
  refine ⟨hnd,Finset.ext fun x=>?_⟩
  rw [List.mem_toFinset,List.mem_map]
  constructor
  . rintro ⟨w,hw,rfl⟩
    rw [hv,List.mem_filter] at hw;simpa using hw.2
  . intro hx
    obtain ⟨w,hw,rfl⟩:=hSW hx
    obtain ⟨w',hw',e⟩:=a3 w hw (fun e=>h0 (e▸hx)) (fun e=>h1 (e▸hx))
    exact ⟨w',by rw [hv,List.mem_filter];exact ⟨hw',by simpa [e] using hx⟩,e⟩
 have hwok : ∀ w∈v,WOk (PZ Q) w:= by
  intro w hw
  obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact mkW_ok _ _ _
 have hcod : ∀ w∈v,w.r=RZ E Z w.s:= by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw)
  have : x&&&mz Z∈WZ E Z:=⟨x,hx,rfl⟩
  change 3=RZ E Z (x&&&mz Z)
  rw [RZ,if_pos this]
 have hgood : ∀ w∈v,Good (lz Z) w.s:= by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact wGd (rLs hE6 hx) Z
 have hPlen : (PZ Q).length=Q.length:= by simp [PZ]
 have hPget : ∀ j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1∧Q.getD j (0,L - 1)∈Q:= by
  intro j hj
  rw [hPlen] at hj
  simp [PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z):= by
  refine ⟨fun i hi=>lz_lg Z i hi,fun j hj=>?_,?_⟩
  . obtain ⟨e1,e2⟩:=hPget j hj
    have h3:=hproj _ e2
    rw [e1,tz_sub h3.1];exact h3
  . rw [pL_pk,List.length_map,hPlen]
    refine pCg fun j hj=>?_
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j=>L - 1 - (Q.getD j (0,L - 1)).2) S:= by
  intro j hj q hq
  obtain ⟨e1,e2⟩:=hPget j hj
  have hq' : q+(L - 1 - (Q.getD j (0,L - 1)).2) < L - 1:=hq
  rw [e1];exact hno _ e2 q (by omega)
 have hle:=cLe X hrep hwok hcl hm (by omega)
 have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v) v S:= by
  have hspok : ∀ w∈v,SpOk (lz Z) w:=fun w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact kWs _ _ _
  refine ⟨hrep,hwok,hgood,hspok,_,fun j _=>by omega,hcl,?_⟩
  rw [sEq hwok,pk16,pSb]
  intro j hj;have:=hle j hj;omega
 have hcov : ∀ i,(lz Z).testBit i=true -> (0 : ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:= by
  intro i hli
  right
  rw [cov_bit]
  obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=lz_lg Z i hli
  obtain ⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2
  obtain ⟨w',hw',rfl⟩:=hrep.mem.1 hw
  exact ⟨w',hw',by rw [sp_bit,hli,pos_eq,hs];rfl⟩
 have hsz:=hm.size.1
 have hcard:=hrep.card
 have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=Nat.ble_eq_true_of_le (by
  change v.length ≤ L - 1+1 - t;omega)
 have hhas : hasP (pwr E Z) v=true:=hPk (hpw.imp id fun h=>hrep.mem.1 h)
 have all : ∀ p∈M,topC (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e=>16+(L - 1 - e.2)) - sumc v) v=false:= by
  intro p hpM
  have h2:=hchk p hpM
  simp only [chk,frc_eq,st_eq] at h2
  have h3:=aSf (by simp) h2 v hsub hcov
  simp only [stV,bR,hhas,hble,Bool.cond_true] at h3
  exact chS X (f:=fun z r=>topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h=>rfl) hst hm (by omega) h3
 have hmax0 : max0 v=0:=max0_zero fun w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);simp [mkW,mkWC]
 refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod hmax0 (by omega) hl ?_
 intro q u _ hq _ hs
 rw [RZ_set] at hs
 refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.sol.mono le_rfl ?_)
 rintro x ((hx | hx) | hx)
 . exact Or.inl hx
 . exact Or.inl (hSW hx)
 . exact Or.inr hx
def FF : ℕ:=2 ^ MM - 1
lemma ffull : mFull [(FF,1)]=true:= by decide +kernel
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool:=ts.all (fun t=>!chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool:=pOk e.1 Q&&Nat.ble e.2 15&&(Q.any (fun x=>Nat.ble e.2 x.2)||okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q : List (ℕ × ℕ)} {e : ℕ × ℕ} (hE : E=[]∨∃ e'∈six,E=[e']∧Imp [] e.1 e.2) (h : okE E Q e=true) (hI : ∀ e'∈Q,Imp E e'.1 e'.2) : Imp E e.1 e.2:= by
 simp only [okE,okT,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,List.all_eq_true,List.mem_range,Bool.not_eq_true'] at h
 refine imp_of hE h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI (h.2.imp (fun ⟨x,hx,hx2⟩=>⟨x,hx,Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
  ⟨[(FF,1)],ffull,fun p hp=>?_⟩)
 simp only [List.mem_singleton] at hp;subst hp;exact h t ht
def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ):=T.filter (fun e=>Nat.beq (Nat.land Z e.1) Z&&!Nat.beq Z e.1)
lemma okAll {T U : List (ℕ × ℕ)} (h : U.all (fun e=>okE [] (pr T e.1) e)=true)
  (hT : ∀ e∈T,Imp [] e.1 e.2) : ∀ e∈U,Imp [] e.1 e.2:=fun e he=>imp_okE
 (Or.inl rfl) (List.all_eq_true.1 h e he) (fun e' h'=>hT e' (List.mem_of_mem_filter h'))
lemma apI {E A B : List (ℕ × ℕ)} (ha : ∀ e∈A,Imp E e.1 e.2) (hb : ∀ e∈B,Imp E e.1 e.2) : ∀ e∈A ++ B,Imp E e.1 e.2:=fun e he =>
 (List.mem_append.1 he).elim (ha e) (hb e)
noncomputable def okS (T : List (ℕ × ℕ)) (Z K : ℕ) (p : ℕ × ℕ × ℕ) : Bool:=!chk [] (pr T Z) Z K p.1 p.2.1 p.2.2
def selT (M : List (ℕ × ℕ × ℕ)) (t : ℕ) : List (ℕ × ℕ):=(M.filter (fun p=>Nat.beq p.1 t)).map Prod.snd
def okP (T : List (ℕ × ℕ)) (Z L : ℕ) (M : List (ℕ × ℕ × ℕ)) : Bool:=pOk Z (pr T Z)&&Nat.ble L 15&&(List.range L).all (fun t=>mFull (selT M t))
lemma imp_run {T : List (ℕ × ℕ)} {Z L : ℕ} (M : List (ℕ × ℕ × ℕ)) (hT : ∀ e∈T,Imp [] e.1 e.2) (hp : okP T Z L M=true) (h : M.all (okS T Z (L - 1))=true) : Imp [] Z L:= by
 simp only [okP,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hp
 refine imp_of (Or.inl rfl) hp.1.1 (Nat.le_of_ble_eq_true hp.1.2) (fun e he=>hT e (List.mem_of_mem_filter he)) (Or.inr fun t ht=>⟨selT M t,hp.2 t ht,fun p hq=>?_⟩)
 simp only [selT,List.mem_map,List.mem_filter] at hq
 obtain ⟨q,⟨hq1,hq2⟩,rfl⟩:=hq
 have h1:=List.all_eq_true.1 h q hq1
 have h2 : q.1=t:=Nat.eq_of_beq_eq_true hq2
 simp only [okS,Bool.not_eq_true'] at h1
 rw [← h2];exact h1
lemma appS {T : List (ℕ × ℕ)} {Z K : ℕ} {A B : List (ℕ × ℕ × ℕ)} (ha : A.all (okS T Z K)=true) (hb : B.all (okS T Z K)=true) : (A ++ B).all (okS T Z K)=true:= by
 rw [List.all_append,ha,hb];rfl
def cut0 : List (ℕ × ℕ):=[]
lemma bounds0 : ∀ e∈cut0,Imp [] e.1 e.2:= by simp [cut0]
def f1p0 : List (ℕ × ℕ):=[(84,4),(152,4),(161,4),(176,4),(560,4),(1538,4),(2072,4),(2561,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f1p0Ts : f1p0.all (fun e=>okE [] (pr cut0 e.1) e)=true:= by decide +kernel
lemma f1p0Bd : ∀ e∈f1p0,Imp [] e.1 e.2:=okAll f1p0Ts bounds0
def f1p1 : List (ℕ × ℕ):=[(3073,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f1p1Ts : f1p1.all (fun e=>okE [] (pr cut0 e.1) e)=true:= by decide +kernel
lemma f1p1Bd : ∀ e∈f1p1,Imp [] e.1 e.2:=okAll f1p1Ts bounds0
def cut1:=(f1p0 ++ (f1p1)) ++ cut0
lemma bn1 : ∀ e∈cut1,Imp [] e.1 e.2:=apI (apI f1p0Bd (f1p1Bd)) bounds0
def f2p0 : List (ℕ × ℕ):=[(20,5),(24,5),(33,5),(48,5),(68,5),(80,5),(129,5),(132,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f2p0Ts : f2p0.all (fun e=>okE [] (pr cut1 e.1) e)=true:= by decide +kernel
lemma f2p0Bd : ∀ e∈f2p0,Imp [] e.1 e.2:=okAll f2p0Ts bn1
def f2p1 : List (ℕ × ℕ):=[(136,5),(144,5),(160,5),(257,6),(513,5),(514,5),(516,4),(528,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f2p1Ts : f2p1.all (fun e=>okE [] (pr cut1 e.1) e)=true:= by decide +kernel
lemma f2p1Bd : ∀ e∈f2p1,Imp [] e.1 e.2:=okAll f2p1Ts bn1
def f2p2 : List (ℕ × ℕ):=[(544,5),(1025,5),(1026,5),(1032,4),(1056,4),(1536,5),(2049,5),(2050,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f2p2Ts : f2p2.all (fun e=>okE [] (pr cut1 e.1) e)=true:= by decide +kernel
lemma f2p2Bd : ∀ e∈f2p2,Imp [] e.1 e.2:=okAll f2p2Ts bn1
def f2p3 : List (ℕ × ℕ):=[(2052,6),(2056,5),(2064,5),(2560,5),(3072,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f2p3Ts : f2p3.all (fun e=>okE [] (pr cut1 e.1) e)=true:= by decide +kernel
lemma f2p3Bd : ∀ e∈f2p3,Imp [] e.1 e.2:=okAll f2p3Ts bn1
def cut2:=(f2p0 ++ (f2p1 ++ (f2p2 ++ (f2p3)))) ++ cut1
lemma bn2 : ∀ e∈cut2,Imp [] e.1 e.2:=apI (apI f2p0Bd (apI f2p1Bd (apI f2p2Bd (f2p3Bd)))) bn1
def f3p0 : List (ℕ × ℕ):=[(2048,9),(512,8),(1024,8),(2,8),(1,8),(8,8),(32,7),(128,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f3p0Ts : f3p0.all (fun e=>okE [] (pr cut2 e.1) e)=true:= by decide +kernel
lemma f3p0Bd : ∀ e∈f3p0,Imp [] e.1 e.2:=okAll f3p0Ts bn2
def f3p1 : List (ℕ × ℕ):=[(4,7),(16,8),(64,6),(256,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f3p1Ts : f3p1.all (fun e=>okE [] (pr cut2 e.1) e)=true:= by decide +kernel
lemma f3p1Bd : ∀ e∈f3p1,Imp [] e.1 e.2:=okAll f3p1Ts bn2
def cut3:=(f3p0 ++ (f3p1)) ++ cut2
lemma bn3 : ∀ e∈cut3,Imp [] e.1 e.2:=apI (apI f3p0Bd (f3p1Bd)) bn2
lemma Steps.lCt {m T q u S} (h : Steps m T q u S) :
  ∃ k t,∃ S0 : Finset ℕ,k ≤ q∧t ≤ u∧u+k ≤ q+t ∧
   (S0 : Set ℕ)⊆S∧Live Z0 m T k t S0:= by
 induction h with
 | @done S h=>exact ⟨0,0,{T},le_rfl,le_rfl,le_rfl,by simpa using h,.stop⟩
 | @un q u S a ha _ ih =>
  obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩:=ih
  by_cases hg : a^^^m∈S1
  . refine ⟨k+1,t+1,insert a (S1.erase (a^^^m)),by omega,by omega,by omega,?_,.un (by rwa [Finset.insert_erase hg])⟩
    intro x hx
    simp at hx
    rcases hx with rfl | ⟨h1,h2⟩
    . exact ha
    . exact (hs h1).resolve_left h2
  . exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx=>(hs hx).resolve_left (fun e=>hg (e▸hx)),hl⟩
 | @bi q u S d a b ha hb _ ih =>
  obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩:=ih
  by_cases hg : op d a b∈S1
  . by_cases hab : a=b
    . subst hab;rw [op_self] at hs
      exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx=>(hs hx).elim (fun e=>e▸ha) id,hl⟩
    refine ⟨k+1,t,insert a (insert b (S1.erase (op d a b))),by omega,by omega,by omega,?_,.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hg])⟩
    intro x hx
    simp at hx
    rcases hx with rfl | rfl | ⟨h1,h2⟩
    . exact ha
    . exact hb
    . exact (hs h1).resolve_left h2
  . exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx=>(hs hx).resolve_left (fun e=>hg (e▸hx)),hl⟩
lemma minimumInputLive {Z q : ℕ}
  (h0 : tz Z≠0) (h1 : tz Z≠mz Z)
  (hs : Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z))) :
  ∃ k ≤ q,∃ t,∃ S : Finset ℕ,(S : Set ℕ)⊆WZ [] Z ∧
   Live Z0 (mz Z) (tz Z) k t S ∧
   ∀ j < k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)):= by
 classical
 have hex : ∃ j,Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)):=⟨q,hs⟩
 obtain ⟨k,hk,t,S,hS,hl⟩:=(Nat.find_spec hex).live
 have heq:=le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
 have lower : ∀ j < k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) :=
  fun j hj=>Nat.find_min hex (by omega)
 have hCS : C (mz Z) (S : Set ℕ)⊆C (mz Z) (WZ [] Z):= by
  rintro x (hx | hx)
  . exact hS hx
  . exact Or.inr hx
 have hm : Min Z0 (mz Z) (tz Z) k t S :=
  ⟨hl,(NSh.of_sol lower).mono hCS⟩
 have hbd : ∀ x∈S,x&&&mz Z=x:= by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩ | h
  . rw [Nat.and_assoc,Nat.and_self]
  . simp at h;rcases h with rfl | rfl<;>simp
 have hT : tz Z&&&mz Z=tz Z:= by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 obtain ⟨hz,ho⟩:=hm.proper hT h0 h1 hbd
 refine ⟨k,hk.trans (Nat.find_min' hex hs),t,S,?_,hl,lower⟩
 intro x hx
 rcases hS hx with h | h
 . exact h
 . simp at h;rcases h with rfl | rfl
   . exact absurd hx hz
   . exact absurd hx ho
namespace BS
noncomputable section core
def nots (f : Nat -> Nat -> List W -> Bool) (l m g e n z q : Nat) (v r : List W) : Bool :=
 (List.rec (motive:=fun _=>Bool) (false) (fun a _ ih=>(Bool.rec (motive:=fun _=>Bool) (ih) (true) ((Bool.rec (motive:=fun _=>Bool) ((st (Nat.xor a.s m) (fun s=>(st z (fun z=>ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (fun v=>(Bool.rec (motive:=fun _=>Bool) ((Bool.rec (motive:=fun _=>Bool) (false) (child (f s) g (fun h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive:=fun _=>Bool) (false) (child (f s) g (rm1 a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def n0G (f : Nat -> Nat -> List W -> Bool) (l m g e n z q miss o0 : Nat) (v r : List W) : Bool :=
 List.rec (motive:=fun _=>Bool) false (fun a _ ih=>Bool.rec (motive:=fun _=>Bool) ih true
  (Bool.rec (motive:=fun _=>Bool)
   (Bool.rec (motive:=fun _=>Bool) false
    ((fun okRm=>(fun okKp =>
     Bool.rec (motive:=fun _=>Bool) false
      (st (Nat.xor a.s m) (fun s=>st z (fun z =>
       ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (fun v' =>
        Bool.rec (motive:=fun _=>Bool)
         (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (fun h=>h v') (Nat.sub z a.c)) okKp)
         true
         (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (rm1 a.s v') z) okRm)))))
      (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.land (Nat.sub z a.c) g) g) okKp) true okRm))
     (Nat.ble (Nat.succ n) e))
     (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)))
    (Nat.beq (Nat.land a.spN miss) miss))
   false (Nat.beq (Nat.succ a.s) q))) r
def nt0 (f : Nat -> Nat -> List W -> Bool) (l m g e n z q : Nat) (v : List W) : Bool :=
 cGW l v 0 0 (fun c0 o0=>n0G f l m g e n z q (Nat.xor l c0) o0 v v)
def ntC (d : Bool) (l : Nat) (f : Nat -> Nat -> List W -> Bool) (m g e n z q : Nat) (v : List W) : Bool :=
 Bool.rec (motive:=fun _=>Bool) (nt0 f l m g e n z q v) (nots (fun q z v=>cv true l v (f q z v)) l m g e n z q v v) d
def mv (F : Nat -> Nat -> Nat -> List W -> Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
 (fun n=>Bool.rec (motive:=fun _=>Bool) (prd t (fun s=>(fun v'=>ntC (pos s) l (fun q z v=>tst (pos s) l (Nat.sub k s) v (fun y =>
   Bool.rec (motive:=fun _=>Bool) (prd s (fun s=>ntC (pos s) l (fun q' z v=>tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
     node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q')))
     m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v)) true
    (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q))))
   m g (Nat.sub (Nat.sub k s) y) n z 0 v') (frz v))) true
  (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat -> Nat -> Nat -> List W -> Bool :=
 Nat.rec (motive:=fun _=>Nat -> Nat -> Nat -> List W -> Bool) (fun _ _ _ _=>true)
  (fun _ ih k t z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y=>mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat -> Nat -> Nat -> List W -> Bool :=
 Nat.rec (motive:=fun _=>Nat -> Nat -> Nat -> List W -> Bool) (fun _ _ _ _=>true)
  (fun _ ih k t z v=>Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
   Bool.rec (motive:=fun _=>Bool) (mv (look l m g K) l m g k t z v y) true
    (nodeO (max0 v) (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
def Cl (P : List ℕ) (T k t : ℕ) (b : ℕ -> ℕ) (S : Finset ℕ) : Prop :=
 ∀ j < P.length,∀ q u,u ≤ t -> q+b j+t < k+u →
  ¬ Steps (P.getD j 0) (T&&&P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k t z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
 rep : Rep v S
 wok : ∀ w∈v,WOk P w
 good : ∀ w∈v,Good l w.s
 spok : ∀ w∈v,SpOk l w
 bud : ∃ b : ℕ -> ℕ,(∀ j < P.length,b j ≤ 15)∧Cl P T k t b S∧z=pk P.length (fun j=>16+b j - cnt v j)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cLe {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ -> ℕ} (hr : Rep v S) (hw : ∀ w∈v,WOk P w)
  (hc : Cl P T k t b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length,cnt v j ≤ b j:= by
 intro j hj
 obtain ⟨p1,p2,p3⟩:=X.hP j hj
 obtain ⟨q,u,hu,hq,hs⟩:=hm.projectCount p1 p2 p3
 have hqb : ¬ q+b j+t < k+u:=fun h=>hc j hj q u hu h hs
 have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card:= by
  have e : cnt v j=(v.filter (fun w=>w.c.testBit (5 * j))).length:= by
   clear hr hw
   induction v with
   | nil=>rfl
   | cons w v ih =>
    rw [cnt_cons,ih,List.filter_cons,fl]
    cases w.c.testBit (5 * j)<;>simp;omega
  rw [e,← List.length_map W.s,← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
  apply Finset.card_le_card
  intro x hx
  simp only [List.mem_toFinset,List.mem_map,List.mem_filter] at hx
  obtain ⟨w,⟨h1,h2⟩,rfl⟩:=hx
  rw [Finset.mem_filter]
  exact ⟨hr.mem.2 ⟨w,h1,rfl⟩,(hw w h1).cst hj h2⟩
 omega
lemma gOk {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
  Nat.beq (Nat.land z g) g=true:= by
 obtain ⟨b,hb,hc,hz⟩:=hr.bud
 have hle:=cLe X hr.rep hr.wok hc hm hk
 rw [nl,hz,X.hg,pk_guard];· simp
 intro j hj
 have:=hb j hj;have:=hle j hj;omega
lemma chS {f : ℕ -> List W -> Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
  {mk : (List W -> Bool) -> Bool} (hmk : ∀ h,mk h=h r)
  (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z=false) : f z r=false:= by
 simp only [child,bR,st_eq,gOk X hr hm hk,cond_true,hmk] at h
 exact h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
  (hs : StOk P T l (k+1) t z v S) (hm : Min R m T (k'+1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
  (hl : Live R m T k' t S') (ha : a∈v) (hc : c∈v) (hka : ka=decide (a.s∈S')) (hkc : kc=decide (c.s∈S'))
  (hsh : Shape (opW d' a c) a c v ka kc r) :
  StOk P T l k t (z+(a.c&&&c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
  Nat.beq (Nat.land (z+(a.c&&&c.c) - (opW d' a c).c) g) g=true ∧
  (ka=true -> Nat.beq (Nat.land (z+(a.c&&&c.c) - (opW d' a c).c - a.c) g) g=true):= by
 obtain ⟨b,hb15,hcl,hz⟩:=hs.bud
 have hle:=cLe X hs.rep hs.wok hcl hm (by omega)
 have hab : a.s≠c.s:=hb.1
 have hfr:=hb.fresh hl hm.2
 have hfS : (opW d' a c).s ∉ S:= by rw [opW_s];exact fun h=>hfr (sub_C _ _ (by simpa using h))
 have wa:=hs.wok a ha;have wc:=hs.wok c hc
 have wo:=opW_ok d' wa wc
 have hrep : Rep r S':= by
  refine hsh.rep hs.rep ha hc hab hfS fun x=>?_
  obtain ⟨_,U,e1,e2,_⟩:=hb
  rw [opW_s] at hfS ⊢
  rw [e2,Finset.mem_insert]
  constructor
  . rintro (h | h)
    . exact Or.inl h
    . refine Or.inr ⟨by rw [e1];simp [h],?_,?_⟩
      . rintro rfl;rw [hka,e2];simp [h]
      . rintro rfl;rw [hkc,e2];simp [h]
  . rintro (h | ⟨h,f1,f2⟩)
    . exact Or.inl h
    . rw [e1] at h;simp only [Finset.mem_insert] at h
      rcases h with h | h | h
      . have:=f1 h;rw [hka,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      . have:=f2 h;rw [hkc,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      . exact Or.inr h
 have hwok : ∀ w∈r,WOk P w:=fun w hw=>(hsh.mem hw).elim (fun e=>e▸wo) (hs.wok w)
 have hgood : ∀ w∈r,Good l w.s:=fun w hw=>by
  rcases hsh.mem hw with rfl | h
  . rw [opW_s];exact op_good _ (hs.good a ha) (hs.good c hc)
  . exact hs.good w h
 let b' : ℕ -> ℕ:=fun j=>b j - max (fl a j) (fl c j)
 have hcl' : Cl P T k t b' S':= by
  intro j hj q u hu hq hsol
  have hl1:=hle j hj
  have h2:=cnt_two ha hc hs.rep.1 hab j
  simp only [b'] at hq
  by_cases hkill : a.c.testBit (5 * j)=true∨c.c.testBit (5 * j)=true
  . refine hcl j hj q u hu ?_ (hb.stepKill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
    have : 1 ≤ max (fl a j) (fl c j):= by
     rcases hkill with h | h<;>simp [fl,h]
    have:=fl_le a j;have:=fl_le c j;omega
  . push Not at hkill
    refine hcl j hj (q+1) u hu ?_ (hb.stepIm hsol)
    have e1 : fl a j=0:= by simp [fl,hkill.1]
    have e2 : fl c j=0:= by simp [fl,hkill.2]
    rw [e1,e2] at hq;simp at hq;omega
 have hmin:=hb.min hl hm.2
 have hle':=cLe X hrep hwok hcl' hmin hk
 have num : ∀ j < P.length,1 ≤ 16+b j - cnt v j+fl a j * fl c j∧fl (opW d' a c) j ≤ 1 ∧
   16 ≤ 16+b j - cnt v j+fl a j * fl c j - fl (opW d' a c) j∧16+b j - cnt v j+fl a j * fl c j - fl (opW d' a c) j < 32 ∧
   16+b j - cnt v j+fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0)=16+b' j - cnt r j:= by
  intro j hj
  have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_two ha hc hs.rep.1 hab j;have q4:=hb15 j hj
  have q5:=hsh.cnt j;have q6:=fl_le a j;have q7:=fl_le c j;have q8:=fl_le (opW d' a c) j
  simp only [b'] at q2 ⊢
  generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (opW d' a c) j=fo at *
  interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5 ⊢<;>omega
 have e1 : z+(a.c&&&c.c) - (opW d' a c).c=pk P.length (fun j=>16+b j - cnt v j+fl a j * fl c j - fl (opW d' a c) j):= by
  rw [hz,fl_and wa,fl_pk wo,pk_add,pSb]
  intro j hj;have:=num j hj;omega
 have hspok : ∀ w∈r,SpOk l w:=fun w hw=>by
  rcases hsh.mem hw with rfl | hw;exact oWs d' (hs.spok a ha) (hs.spok c hc);exact hs.spok w hw
 refine ⟨⟨hrep,hwok,hgood,hspok,b',fun j hj=>?_,hcl',?_⟩,?_,?_⟩
 . have:=hb15 j hj;simp only [b'];omega
 . rw [e1]
   have ea : (bif ka then a.c else 0)=pk P.length (fun j=>bif ka then fl a j else 0):= by
    cases ka
    . simp [pk]
    . exact fl_pk wa
   have ec : (bif kc then c.c else 0)=pk P.length (fun j=>bif kc then fl c j else 0):= by
    cases kc
    . simp [pk]
    . exact fl_pk wc
   have le1 : ∀ j,(bif ka then fl a j else 0) ≤ 1:=fun j=>by cases ka<;>simp [fl_le]
   have le2 : ∀ j,(bif kc then fl c j else 0) ≤ 1:=fun j=>by cases kc<;>simp [fl_le]
   rw [ea,ec,pSb,pSb]
   . exact pCg fun j hj=>(num j hj).2.2.2.2
   . intro j hj;have:=num j hj;have:=le1 j;have:=le2 j;omega
   . intro j hj;have:=num j hj;have:=le1 j;omega
 . rw [e1,nl,X.hg,pk_guard];· simp
   intro j hj;have:=num j hj;omega
 . intro hka_t;subst hka_t
   rw [e1,fl_pk wa,pSb (fun j hj=>by have:=num j hj;have:=fl_le a j;omega),nl,X.hg,pk_guard];· simp
   intro j hj;have q2:=hle' j hj;have q4:=hb15 j hj;have q6:=fl_le a j;have q7:=fl_le c j
   have hn:=num j hj;simp only [b',Bool.cond_true] at q2 hn;cases kc<;>simp only [Bool.cond_true,Bool.cond_false] at hn<;>omega
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
  (hn : r.length+t=k+1) : rUW (pos' t) (wst (pos' t) l r) r []=false:= by
 cases hrect : rUW (pos' t) (wst (pos' t) l r) r [] with
 | false=>rfl
 | true =>
   exfalso
   have hs:=hm.size
   have hcard:=hr.rep.card
   have hpos : 0 < S.card:=hm.1.pos
   have htight : S.card+t=k'+1:= by omega
   rw [rWf hr.spok] at hrect;· simp at hrect
   . have hnd : r.Pairwise (fun a b=>a.s≠b.s):=List.pairwise_map.1 hr.rep.1
     refine hnd.imp_of_mem fun {a b} ha hb' hab=>?_
     by_contra hhit
     rw [Bool.not_eq_false] at hhit
     obtain ⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hit_spec hhit
     have hu : ∀ w,∀ i,(Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i=true -> AA.testBit i=true:= by
      intro w i hi
      simp only [nl,Nat.testBit_and,sp_bit,Bool.and_eq_true] at hi
      exact (X.lg i hi.1.1).2
     obtain ⟨i2,b1,b2,b3⟩:=flag_seg segX_ok (hu b.s) hs1 x1
     obtain ⟨i1,a1,a2,a3⟩:=flag_seg segX_ok (hu a.s) hs1 x2
     obtain ⟨j2,d1,d2,d3⟩:=flag_seg segY_ok (hu b.s) hs2 y1
     obtain ⟨j1,c1,c2,c3⟩:=flag_seg segY_ok (hu a.s) hs2 y2
     obtain ⟨l1,u1⟩:=uq_of hr.rep ha a3
     obtain ⟨l2,u2⟩:=uq_of hr.rep hb' b3
     obtain ⟨l3,u3⟩:=uq_of hr.rep ha c3
     obtain ⟨l4,u4⟩:=uq_of hr.rep hb' d3
     have g1 : ∀ w∈S,w.testBit i1=w.testBit i2:= by
      intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
      exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
     have g2 : ∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):= by
      intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
      exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
     have ma:=hr.rep.mem.2 ⟨a,ha,rfl⟩
     have mb:=hr.rep.mem.2 ⟨b,hb',rfl⟩
     rcases Nat.eq_zero_or_pos t with rfl | htp
     . have hd' : pos' 0=false:= by simp [pos']
       rw [hd'] at u1 u2 u3 u4
       exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
     . have hd' : pos' t=true:= by simp [pos',htp]
       rw [hd'] at u1 u2 u3 u4
       exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
   . simp
lemma hit_ht {k t z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k t z r S) {a b : W} (ha : a∈r) (hb : b∈r)
  (h : hit (flag2 d l (wst d l r) a) (flag2 d l (wst d l r) b)=true) : Ht NN m T d S a.s b.s:= by
 obtain ⟨ua,pa,efa,hua⟩:=flag2_pol hr.rep ha
 obtain ⟨ub,pb,efb,hub⟩:=flag2_pol hr.rep hb
 rw [efa,efb] at h
 obtain ⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hit_spec h
 have hAa : ∀ i,ua.testBit i=true -> AA.testBit i=true:=fun i hi=>(X.lg i (hua i hi).1).2
 have hAb : ∀ i,ub.testBit i=true -> AA.testBit i=true:=fun i hi=>(X.lg i (hub i hi).1).2
 obtain ⟨i1,a1,a2,a3⟩:=flag_seg segX_ok hAa hs1 x1
 obtain ⟨i2,b1,b2,b3⟩:=flag_seg segX_ok hAb hs1 x2
 obtain ⟨j1,c1,c2,c3⟩:=flag_seg segY_ok hAa hs2 y1
 obtain ⟨j2,d1,d2,d3⟩:=flag_seg segY_ok hAb hs2 y2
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
lemma tsS {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
  ∃ y,(∀ F : ℕ -> Bool,tst (pos' t) l (k+1 - t) v F=F y)∧(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):= by
 have hsz:=hm.size;have hcard:=hs.rep.card
 let d:=pos' t;let o:=wst d l v
 let v':=v.filter (fun w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0))
 let F0 : W -> ℕ:=fun w=>flag2 d l o w
 have hv'_sub : v'.Sublist v:=List.filter_sublist
 have hchr : ∃ (x : ℕ) (f : ℕ -> ℕ),S.card+t+x=k'+1∧(∀ a∈S,f a ≤ x) ∧
   v'.Pairwise (fun a b=>hit (F0 a) (F0 b)=true -> f a.s≠f b.s):= by
  obtain ⟨x,f,q1,q2,q3⟩:=chrom (N:=NN) (e:=d) hm.1 hm.2 (by
   rcases Nat.eq_zero_or_pos t with h | h;exact Or.inr h;exact Or.inl (by simp [d,pos',h]))
  have hnd : v.Pairwise (fun a b=>a.s≠b.s):=List.pairwise_map.1 hs.rep.1
  refine ⟨x,f,q1,q2,(hnd.sublist hv'_sub).imp_of_mem fun {a b} ha hb hab hh=>?_⟩
  exact q3 a.s (hs.rep.mem.2 ⟨a,hv'_sub.subset ha,rfl⟩) b.s (hs.rep.mem.2 ⟨b,hv'_sub.subset hb,rfl⟩) hab (hit_ht X hs (hv'_sub.subset ha) (hv'_sub.subset hb) hh)
 have e : ∀ F : ℕ -> Bool,tst (pos' t) l (k+1 - t) v F =
   bif Nat.beq v.length (k+1 - t) then (bif rUW (pos' t) o v [] then false else F 0) else
   (bif Nat.beq (v.length+1) (k+1 - t) then
    (bif iL2 (v'.map F0) then F 0 else
     (fun r=>bif Nat.beq r 0 then false else bif Nat.beq r 1 then F 0 else F 1) (bRN (v'.map F0) [])) else
   (bif Nat.beq (v.length+2) (k+1 - t) then (bif Nat.ble 4 v.length then (bif clq4 (v'.map F0) then false else F 0) else F 0) else
   (bif Nat.beq (v.length+3) (k+1 - t) then (bif Nat.ble 5 v.length then (bif clq5 (v'.map F0) then false else F 0) else F 0) else
   (bif Nat.beq (v.length+4) (k+1 - t) then (bif Nat.ble 6 v.length then (bif clq6 (v'.map F0) then false else F 0) else F 0) else F 0)))):= by
  intro F;unfold tst;simp only [wWe hs.spok,fWe hs.spok,bR];rfl
 cases h1 : Nat.beq v.length (k+1 - t) with
 | true =>
  have h1':=Nat.eq_of_beq_eq_true h1
  have hr:=rect_ok X hs hm hk (by omega)
  exact ⟨0,fun F=>by rw [e,h1,hr];rfl,Or.inl rfl⟩
 | false =>
  cases h2 : Nat.beq (v.length+1) (k+1 - t) with
  | true =>
   have h2':=Nat.eq_of_beq_eq_true h2
   cases hle2 : iL2 (v'.map F0) with
   | true=>exact ⟨0,fun F=>by rw [e,h1,h2,hle2];rfl,Or.inl rfl⟩
   | false =>
    obtain ⟨x,f,q1,q2,q3⟩:=hchr
    have hpw_rev : v'.Pairwise (fun a b=>hit (F0 b) (F0 a)=true -> f b.s≠f a.s) :=
     q3.imp fun h hh=>Ne.symm (h (by rwa [hit_symm]))
    have hnd' : (v' ++ []).Nodup:= by simpa using hs.rep.nodup.sublist hv'_sub
    obtain ⟨cs,hcsOk,hbip⟩:=bRs (F0:=F0) (col:=f) v' [] [] (fun w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega)
     ⟨[],List.Forall₂.nil,List.nodup_nil,by simp⟩ hnd' (by simp) hpw_rev
    cases hst : sNG cs false with
    | true=>exact ⟨0,fun F=>by rw [e,h1,h2,hle2,hbip,hst];rfl,Or.inl rfl⟩
    | false =>
     refine ⟨1,fun F=>by rw [e,h1,h2,hle2,hbip,hst];rfl,Or.inr ⟨rfl,by omega,nka hm (by omega) fun a ha=>?_⟩⟩
     obtain ⟨wa,hwa,rfl⟩:=hs.rep.mem.1 ha
     obtain ⟨ws,hcw,hndws,hrws⟩:=hcsOk
     obtain ⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=sNGf cs ws false wa hcw hndws hrws (by simp) hst
     have hpv : p∈v:=hv'_sub.subset (by simpa using hp)
     have hqv : q∈v:=hv'_sub.subset (by simpa using hq)
     exact ⟨p.s,q.s,hs.rep.mem.2 ⟨p,hpv,rfl⟩,hs.rep.mem.2 ⟨q,hqv,rfl⟩,
      fun eq=>hpq (hs.rep.inj hpv hqv eq),fun eq=>hpw (hs.rep.inj hpv hwa eq),
      fun eq=>hqw (hs.rep.inj hqv hwa eq),hit_ht X hs hpv hqv hh⟩
  | false =>
   cases h3 : Nat.beq (v.length+2) (k+1 - t) with
   | true =>
    have h3':=Nat.eq_of_beq_eq_true h3;obtain ⟨x,f,q1,q2,q3⟩:=hchr
    have hcl : clq4 (v'.map F0)=false:=clq4_col (col:=f) (fun w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega) q3
    exact ⟨0,fun F=>by rw [e,h1,h2,h3];cases Nat.ble 4 v.length<;>simp [hcl],Or.inl rfl⟩
   | false =>
    cases h4 : Nat.beq (v.length+3) (k+1 - t) with
    | true =>
     have h4':=Nat.eq_of_beq_eq_true h4;obtain ⟨x,f,q1,q2,q3⟩:=hchr
     have hcl : clq5 (v'.map F0)=false:=clq5_col (col:=f) (fun w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega) q3
     exact ⟨0,fun F=>by rw [e,h1,h2,h3,h4];cases Nat.ble 5 v.length<;>simp [hcl],Or.inl rfl⟩
    | false =>
     cases h5 : Nat.beq (v.length+4) (k+1 - t) with
     | true =>
      have h5':=Nat.eq_of_beq_eq_true h5;obtain ⟨x,f,q1,q2,q3⟩:=hchr
      have hcl : clq6 (v'.map F0)=false:=clq6_col (col:=f) (fun w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega) q3
      exact ⟨0,fun F=>by rw [e,h1,h2,h3,h4,h5];cases Nat.ble 6 v.length<;>simp [hcl],Or.inl rfl⟩
     | false=>exact ⟨0,fun F=>by rw [e,h1,h2,h3,h4,h5];rfl,Or.inl rfl⟩
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k t z v S) (hl : Live R m T k' t S)
  (h : cv (pos' t) l v b=false) : b=false:= by
 have hcov : Nat.beq (cov (pos' t) l v) l=true:= by
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq;intro i
  cases hli : l.testBit i with
  | false =>
   by_contra hc
   obtain ⟨w,_,hw⟩:=(cov_bit _ _ _ _).1 (by simpa using hc)
   rw [sp_bit,hli] at hw;simp at hw
  | true =>
   rw [cov_bit]
   obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i hli
   obtain ⟨w,hw,hs1⟩:=hl.cov m1 m2 t1 t2
   obtain ⟨w',hw',rfl⟩:=hs.rep.mem.1 hw
   exact ⟨w',hw',by rw [sp_bit,hli,hs1];rfl⟩
 simp only [cv,bR,hcov,cond_true] at h
 cases hp : pos' t<;>rw [hp] at h<;>simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gSm {f : ℕ -> List W -> Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
  (hs : StOk P T l (k+1) t z v S) (hm : Min R m T (k'+1) t S) (hk : k' ≤ k) (hd : d=pos' t) (hn : n=v.length)
  (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a∈v) (hc : c∈v)
  (hp : modeF n e (mid f m g e (Nat.pred n) z v) a c (Nat.beq (dfc d d' l (wst d l v) a c) 0) (Nat.beq (dfc d d' l (wst d l v) c a) 0) (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b=false) :
  ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=opW d' a c∨w∈v:= by
 subst hd hn
 have hmin:=hb.min hl hm.2
 have hpos:=hl.pos
 have hfr:=hb.fresh hl hm.2
 have hosS : ∀ w∈v,w.s≠(opW d' a c).s:=fun w hw e=>hfr (by
  rw [← opW_s,← e];exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have ho0 : (opW d' a c).s≠0:=fun e=>hfr (by rw [← opW_s,e];simp [C])
 have ho1 : (opW d' a c).s≠m:=fun e=>hfr (by rw [← opW_s,e];simp [C])
 obtain ⟨r0,hr0,hins⟩:=iSp (opW d' a c) v hosS
 obtain ⟨s1,s2,s3,s4⟩:=shA hosS hr0 hs.rep.1 ha hc hb.1
 generalize hoa : Nat.beq (dfc (pos' t) d' l (wst (pos' t) l v) a c) 0=da at hp
 generalize hoc : Nat.beq (dfc (pos' t) d' l (wst (pos' t) l v) c a) 0=dc at hp
 have filt : ∀ {x y : W},(∀ i,(Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i=true -> bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) →
   dfc (pos' t) d' l (wst (pos' t) l v) x y=0:= by
  intro x y hu
  unfold dfc
  generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)=u at *
  cases d'
  . simp only [Bool.cond_false,nl,nx] at hu ⊢
    apply Nat.eq_of_testBit_eq;intro i
    have:=hu i
    rw [Nat.testBit_xor,Nat.testBit_and];cases h1 : u.testBit i<;>simp_all
  . simp only [Bool.cond_true,nl,nsr] at hu ⊢
    apply Nat.eq_of_testBit_eq;intro i
    have:=hu i
    rw [Nat.testBit_and,Nat.testBit_shiftRight];cases h1 : u.testBit i<;>simp_all
 have fa : a.s ∉ S' -> da=true:=fun h=>by
  rw [← hoa,filt fun i hi=>drop_ok X hs.rep hb hl ha h hi];rfl
 have fc : c.s ∉ S' -> dc=true:=fun h=>by
  rw [← hoc,filt fun i hi=>drop_ok X hs.rep hb.symm hl hc h hi];rfl
 have hv2 : 2 ≤ v.length:= by
  rw [← hs.rep.card]
  have : ({a.s,c.s} : Finset ℕ)⊆S:= by
   intro x hx;simp at hx;rcases hx with rfl | rfl;exacts [hb.sub.1,hb.sub.2.1]
  have h2:=Finset.card_le_card this
  rwa [Finset.card_pair hb.1] at h2
 have hpr : Nat.pred v.length+1=v.length:= by simp [Nat.pred_eq_sub_one];omega
 have main : ∀ {ka kc : Bool} {r : List W},ka=decide (a.s∈S') -> kc=decide (c.s∈S') -> Shape (opW d' a c) a c v ka kc r →
   r.length=S'.card∧StOk P T l k t (z+(a.c&&&c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
   ∀ w∈r,w=opW d' a c∨w∈v:= by
  intro ka kc r h1 h2 h3
  have:=(bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
  exact ⟨this.rep.card.symm,this,fun w hw=>h3.mem hw⟩
 have hguard : Nat.beq (Nat.land (z+(a.c&&&c.c) - (opW d' a c).c) g) g=true:= by
  by_cases q1 : a.s∈S'<;>by_cases q2 : c.s∈S'
  . exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2.1
  . exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2.1
  . exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2.1
  . exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2.1
 have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W -> Bool) -> Bool},(∀ h,mk h=h r) -> StOk P T l k t z' r S' -> (∀ w∈r,w=opW d' a c∨w∈v) →
   child f g mk z'=false -> ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=opW d' a c∨w∈v :=
  fun {z' r mk} h1 h2 h3 h4=>⟨z',r,chS X h1 h2 hmin hk h4,h2,h3⟩
 by_cases q1 : a.s∈S'<;>by_cases q2 : c.s∈S'
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s4;have hlen:=s4.len;simp at hlen
   have hza:=(bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2.2 rfl
   have hmid:=mF0 (mFf hp (fun h=>by omega) (fun h=>by omega)) ho0 ho1 hguard hins
   exact fin (fun _=>rfl) c3 c4 ((kF0 hmid).2.2.2 (by omega) hza)
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s2;have hlen:=s2.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hza:=(bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2.2 rfl
   have hmid:=mF0 (mFf hp (fun h=>by omega) (fun h=>Or.inr (fc q2))) ho0 ho1 hguard hins
   have hk1:=(kF0 hmid).2.1 (fc q2) (by omega) hza
   rw [rm1_eq] at hk1
   exact ⟨_,_,hk1,by simpa using c3,c4⟩
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s3;have hlen:=s3.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hmid:=mF0 (mFf hp (fun h=>by omega) (fun h=>Or.inl (fa q1))) ho0 ho1 hguard hins
   exact fin (fun h=>rm1_eq _ _ h) (by simpa using c3) c4 ((kF0 hmid).2.2.1 (fa q1) (by omega))
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s1;have hlen:=s1.len;simp only [Bool.cond_false] at hlen
   have hmid:=mF0 (mFf hp (fun h=>⟨fa q1,fc q2⟩) (fun h=>Or.inl (fa q1))) ho0 ho1 hguard hins
   have hk1:=(kF0 hmid).1 (fa q1) (fc q2)
   rw [rm_eq] at hk1
   exact ⟨_,_,hk1,by simpa using c3,c4⟩
lemma gate_sound {f : ℕ -> List W -> Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
  (hs : StOk P T l (k+1) t z v S) (hm : Min R m T (k'+1) t S) (hk : k' ≤ k) (hd : d=pos' t) (hn : n=v.length)
  (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a∈v) (hc : c∈v)
  (hp : pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false) :
  ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=opW d' a c∨w∈v:= by
 exact gSm X hs hm hk hd hn hSe hb hl ha hc (pF0 (hs.spok a ha) (hs.spok c hc) hp d')
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
  (hs : StOk P T l (k+1) (t+1) z v S) (hm : Min R m T (k'+1) (t+1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
  (hl : Live R m T k' t S') (ha : a∈v) (hka : ka=decide (a.s∈S'))
  (hsh : bif ka then r.Perm (notW l m a :: v) else (a :: r).Perm (notW l m a :: v)) :
  StOk P T l k t (z - (bif ka then a.c else 0)) r S':= by
 obtain ⟨b,hb15,hcl,hz⟩:=hs.bud
 have hle:=cLe X hs.rep hs.wok hcl hm (by omega)
 have hfr:=hb.fresh hl hm.2
 have hfS : a.s^^^m ∉ S:=fun h=>hfr (sub_C _ _ (by simpa using h))
 have wa:=hs.wok a ha
 have haS : a.s∈S:=hb.sub.1
 have wo : WOk P (notW l m a):= by
  refine ⟨wa.pb,wa.pa,by rw [Nat.or_comm];exact wa.ec,fun j hj h=>?_,fun j hj h=>?_⟩
  . change (a.s^^^m)&&&_=_
    rw [and_neg (X.hP j hj).1,wa.cb j hj h];simp
  . change (a.s^^^m)&&&_=_
    rw [and_neg (X.hP j hj).1,wa.ca j hj h];simp
 have hov : ((notW l m a :: v).map W.s).Nodup:= by
  simp only [List.map_cons,List.nodup_cons]
  refine ⟨fun hm=>hfS ?_,hs.rep.1⟩
  rw [← hs.rep.2];simpa [notW] using hm
 have hov2 : ∀ x,x∈(notW l m a :: v).map W.s↔x=a.s^^^m∨x∈S:=fun x=>by
  rw [← hs.rep.2];simp [notW]
 have hS' : ∀ x,x∈S'↔x=a.s^^^m∨(x∈S∧(x=a.s -> ka=true)):= by
  intro x
  obtain ⟨U,e1,e2⟩:=hb
  rw [e2,Finset.mem_insert]
  constructor
  . rintro (h | h)
    . exact Or.inl h
    . refine Or.inr ⟨by rw [e1];simp [h],?_⟩
      rintro rfl;rw [hka,e2];simp [h]
  . rintro (h | ⟨h,f1⟩)
    . exact Or.inl h
    . rw [e1] at h;simp only [Finset.mem_insert] at h
      rcases h with h | h
      . have:=f1 h;rw [hka,decide_eq_true_eq,e2,Finset.mem_insert] at this;rw [h];exact this
      . exact Or.inr h
 have hne : a.s≠a.s^^^m:=fun e=>hfS (e▸haS)
 have hrep : Rep r S':= by
  cases hkk : ka with
  | true =>
   rw [hkk] at hsh hS'
   have hn:=(hsh.map W.s).nodup_iff.2 hov
   refine ⟨hn,Finset.ext fun x=>?_⟩
   rw [List.mem_toFinset,(hsh.map W.s).mem_iff,hov2,hS'];simp
  | false =>
   rw [hkk] at hsh hS'
   have hn:=(hsh.map W.s).nodup_iff.2 hov
   simp only [List.map_cons,List.nodup_cons] at hn
   refine ⟨hn.2,Finset.ext fun x=>?_⟩
   have hx:=(hsh.map W.s).mem_iff (a:=x)
   rw [hov2] at hx;simp only [List.map_cons,List.mem_cons] at hx
   rw [List.mem_toFinset,hS']
   constructor
   . intro h1
     rcases hx.1 (Or.inr h1) with e | e
     . exact Or.inl e
     . exact Or.inr ⟨e,fun e=>absurd (e▸h1) hn.1⟩
   . rintro (e | ⟨e,f1⟩)
     . exact (hx.2 (Or.inl e)).resolve_left fun e'=>hne (e'.symm.trans e)
     . exact (hx.2 (Or.inr e)).resolve_left fun e'=>by simpa using f1 e'
 have hmem : ∀ w∈r,w=notW l m a∨w∈v:= by
  intro w hw
  have : w∈notW l m a :: v:= by
   cases hkk : ka<;>rw [hkk] at hsh
   . exact List.Perm.subset hsh (by simp [hw])
   . exact List.Perm.subset hsh hw
  simpa using this
 have hcnt : ∀ j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:= by
  intro j
  have ef : fl (notW l m a) j=fl a j:=rfl
  cases hkk : ka<;>rw [hkk] at hsh
  . have:=cPm hsh j;simp only [cnt_cons,ef] at this;simp;omega
  . have:=cPm hsh j;simp only [cnt_cons,ef] at this;simp;omega
 have hwok : ∀ w∈r,WOk P w:=fun w hw=>(hmem w hw).elim (fun e=>e▸wo) (hs.wok w)
 have hgood : ∀ w∈r,Good l w.s:=fun w hw=>by
  rcases hmem w hw with rfl | h
  . have hg:=hs.good a ha
    refine ⟨fun i j h h1 h2=>?_,fun i j h h1 h2=>?_⟩
    . change (a.s^^^m).testBit i=(a.s^^^m).testBit j
      rw [Nat.testBit_xor,Nat.testBit_xor,hg.1 i j h h1 h2,(X.lg i h1).1.1,(X.lg j h2).1.1]
    . change (a.s^^^m).testBit (NN+i)=(a.s^^^m).testBit (NN+j)
      rw [Nat.testBit_xor,Nat.testBit_xor,hg.2 i j h h1 h2,(X.lg i h1).1.2.1,(X.lg j h2).1.2.1]
  . exact hs.good w h
 let b' : ℕ -> ℕ:=b
 have hcl' : Cl P T k t b' S':= by
  intro j hj q u hu hq hsol
  by_cases hkill : a.c.testBit (5*j)=true
  . exact hcl j hj q u (by omega) (by dsimp [b'] at hq;omega)
     (hb.stepKill (X.hP j hj).1 (wa.cst hj hkill) hsol)
  . exact hcl j hj (q+1) (u+1) (by omega) (by dsimp [b'] at hq;omega)
     (hb.stepIm (X.hP j hj).1 hsol)
 have hle':=cLe X hrep hwok hcl' (hb.min hl hm.2) hk
 have hspok : ∀ w∈r,SpOk l w:=fun w hw=>by
  rcases hmem w hw with rfl | hw;exact nWs (fun i hi=>⟨(X.lg i hi).1.1,(X.lg i hi).1.2.1⟩) (hs.spok a ha);exact hs.spok w hw
 refine ⟨hrep,hwok,hgood,hspok,b',fun j hj=>?_,hcl',?_⟩
 . have:=hb15 j hj;simp only [b'];omega
 . have ea : (bif ka then a.c else 0)=pk P.length (fun j=>bif ka then fl a j else 0):= by
    cases ka
    . simp [pk]
    . exact fl_pk wa
   have le1 : ∀ j,(bif ka then fl a j else 0) ≤ 1:=fun j=>by cases ka<;>simp [fl_le]
   rw [ea,hz]
   rw [pSb]
   . refine pCg fun j hj=>?_
     have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_one ha hs.rep.1 j;have q4:=hb15 j hj
     have q5:=hcnt j;have q6:=fl_le a j
     simp only [b'] at q2 ⊢
     cases ka<;>simp at q5 ⊢<;>omega
   . intro j hj;have:=hle j hj;have:=le1 j;omega
end sound
lemma nf0 {f : ℕ -> ℕ -> List W -> Bool} {l m g e n z q : ℕ} {v r : List W} (h : nots f l m g e n z q v r=false)
  {a : W} (ha : a∈r) (hq : a.s+1≠q) : ins (notW l m a) v (fun v =>
   (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm1 a.s v) z else false) then true else
   (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c) else false)))=false:= by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change (Bool.rec (motive:=fun _=>Bool) (nots f l m g e n z q v r) true (Bool.rec (motive:=fun _=>Bool)
   (st (Nat.xor w.s m) (fun s=>st z (fun z=>ins ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (fun v =>
    Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false
     (child (f s) g (fun h=>h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
     (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (rm1 w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool)=false at h
  rw [bR,bR] at h
  simp only [st_eq,bR] at h
  simp only [List.mem_cons] at ha
  rcases ha with rfl | ha
  . rw [Bool.eq_false_iff.2 fun h=>hq (Nat.eq_of_beq_eq_true h),Bool.cond_false] at h
    cases hh : ins (notW l m a) v (fun v =>
     (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm1 a.s v) z else false) then true else
     (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c) else false))) with
    | false=>rfl
    | true =>
     have h : (bif ins (notW l m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s^^^m)) g (rm1 a.s v) z else false) then true else
      (bif Nat.ble (n+1) e then child (f (a.s^^^m)) g (fun h=>h v) (z - a.c) else false))) then true
      else nots f l m g e n z q v r)=false:=h
     rw [hh] at h;simp at h
  . refine ih ?_ ha
    revert h
    cases nots f l m g e n z q v r<;>simp
lemma n0Gf {f : ℕ -> ℕ -> List W -> Bool} {l m g e n z q miss o0 : ℕ} {v r : List W}
  (h : n0G f l m g e n z q miss o0 v r=false) {a : W} (ha : a∈r) (hq : a.s+1≠q)
  (hmiss : Nat.beq (Nat.land a.spN miss) miss=true) :
  (Nat.ble n e=true -> Nat.beq (Nat.land a.sp0 o0) 0=true →
   ins (notW l m a) v (fun v'=>child (f (a.s^^^m)) g (rm1 a.s v') z)=false) ∧
  (Nat.ble (n+1) e=true -> Nat.beq (Nat.land (z - a.c) g) g=true →
   ins (notW l m a) v (fun v'=>child (f (a.s^^^m)) g (fun h=>h v') (z - a.c))=false):= by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change (Bool.rec (motive:=fun _=>Bool) (n0G f l m g e n z q miss o0 v r) true
   (Bool.rec (motive:=fun _=>Bool)
    (Bool.rec (motive:=fun _=>Bool) false
     ((fun okRm=>(fun okKp =>
      Bool.rec (motive:=fun _=>Bool) false
       (st (Nat.xor w.s m) (fun s=>st z (fun z =>
        ins ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (fun v' =>
         Bool.rec (motive:=fun _=>Bool)
          (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (fun h=>h v') (Nat.sub z w.c)) okKp)
          true
          (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (rm1 w.s v') z) okRm)))))
       (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.land (Nat.sub z w.c) g) g) okKp) true okRm))
      (Nat.ble (Nat.succ n) e))
      (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.land w.sp0 o0) 0) (Nat.ble n e)))
     (Nat.beq (Nat.land w.spN miss) miss))
    false (Nat.beq (Nat.succ w.s) q)) : Bool)=false at h
  rw [bR] at h;simp only [List.mem_cons] at ha
  rcases ha with rfl | ha
  . have hq0 : Nat.beq (Nat.succ a.s) q=false:=Bool.eq_false_iff.2 fun e=>hq (Nat.eq_of_beq_eq_true e)
    have h1 : (Bool.rec (motive:=fun _=>Bool)
     (Bool.rec (motive:=fun _=>Bool) false
      ((fun okRm=>(fun okKp =>
       Bool.rec (motive:=fun _=>Bool) false
        (st (Nat.xor a.s m) (fun s=>st z (fun z =>
         ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (fun v' =>
          Bool.rec (motive:=fun _=>Bool)
           (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (fun h=>h v') (Nat.sub z a.c)) okKp)
           true
           (Bool.rec (motive:=fun _=>Bool) false (child (f s) g (rm1 a.s v') z) okRm)))))
        (Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.land (Nat.sub z a.c) g) g) okKp) true okRm))
       (Nat.ble (Nat.succ n) e))
       (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)))
      (Nat.beq (Nat.land a.spN miss) miss))
     false (Nat.beq (Nat.succ a.s) q) : Bool)=false:= by revert h;cases n0G f l m g e n z q miss o0 v r<;>simp
    rw [hq0] at h1;dsimp only at h1;rw [hmiss] at h1;dsimp only at h1
    constructor
    . intro hne hrm
      rw [hne] at h1;dsimp only at h1;rw [hrm] at h1;dsimp only [st_eq] at h1
      by_contra hc
      have hbad:=iMn (P2:=fun v'=>Bool.rec (motive:=fun _=>Bool)
       (Bool.rec (motive:=fun _=>Bool) false (child (f (a.s^^^m)) g (fun h=>h v') (z - a.c)) (Nat.ble (Nat.succ n) e))
       true (child (f (a.s^^^m)) g (rm1 a.s v') z))
       (fun v' hv'=>by rw [bR,hv',Bool.cond_true]) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (hbad.symm.trans h1)
    . intro hkp hgd
      have hkp' : Nat.ble (Nat.succ n) e=true:=hkp
      have hgd' : Nat.beq (Nat.land (Nat.sub z a.c) g) g=true:=hgd
      rw [hkp'] at h1;dsimp only at h1;rw [hgd'] at h1
      have hor : Bool.rec (motive:=fun _=>Bool) true true (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))=true:= by
       cases Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e)<;>rfl
      rw [hor] at h1;dsimp only [st_eq] at h1
      by_contra hc
      have hbad:=iMn (P2:=fun v'=>Bool.rec (motive:=fun _=>Bool)
       (child (f (a.s^^^m)) g (fun h=>h v') (z - a.c)) true
       (Bool.rec (motive:=fun _=>Bool) false (child (f (a.s^^^m)) g (rm1 a.s v') z)
        (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))))
       (fun v' hv'=>by
        rw [hv']
        cases Bool.rec (motive:=fun _=>Bool) false (child (f (a.s^^^m)) g (rm1 a.s v') z)
         (Bool.rec (motive:=fun _=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))<;>rfl) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (hbad.symm.trans h1)
  . refine ih ?_ ha
    revert h;cases n0G f l m g e n z q miss o0 v r<;>simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma ns0 {f : ℕ -> ℕ -> List W -> Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
  (hs : StOk P T l (k+1) (t+1) z v S) (hm : Min R m T (k'+1) (t+1) S) (hk : k' ≤ k) (hn : n=v.length)
  (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a∈v) (hq : a.s+1≠q) {rr : List W} (har' : a∈rr)
  (hp : nots f l m g e n z q v rr=false) : ∃ z' r,f (a.s^^^m) z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=notW l m a∨w∈v:= by
 subst hn
 have hmin:=hb.min hl hm.2
 have hfr:=hb.fresh hl hm.2
 have hosS : ∀ w∈v,w.s≠(notW l m a).s:=fun w hw e=>hfr (by
  change a.s^^^m∈_
  have : w.s=a.s^^^m:=e
  rw [← this];exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain ⟨r0,hr0,hins⟩:=iSp (notW l m a) v hosS
 have h:=nf0 hp har' hq
 rw [hins] at h
 have hl0 : r0.length=v.length+1:= by rw [hr0.length_eq];simp
 have hnd : (r0.map W.s).Nodup:= by
  refine (hr0.map W.s).nodup_iff.2 ?_
  simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
  exact ⟨fun w hw=>hosS w hw,hs.rep.1⟩
 have har : a∈r0:=hr0.symm.subset (by simp [ha])
 have hmem : ∀ w∈r0,w=notW l m a∨w∈v:=fun w hw=>by simpa using hr0.subset hw
 by_cases q1 : a.s∈S'
 . have hst:=un_st X hs hm hk hb hl ha (ka:=true) (by simp [q1]) hr0
   have hc:=hst.rep.card
   have hb1 : Nat.ble (v.length+1) e=true:=Nat.ble_eq_true_of_le (by omega)
   rw [hb1] at h
   have h : child (f (a.s^^^m)) g (fun h=>h r0) (z - a.c)=false:= by
    revert h;simp only [Bool.cond_true]
    cases child (f (a.s^^^m)) g (fun h=>h r0) (z - a.c)<;>simp
   exact ⟨_,_,chS X (fun h=>rfl) hst hmin hk h,hst,hmem⟩
 . have hperm : (a :: r0.filter (fun w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (notW l m a :: v):= by
    rw [filter1];exact (fPm hnd har).trans hr0
   have hst:=un_st X hs hm hk hb hl ha (ka:=false) (by simp [q1]) hperm
   simp only [Bool.cond_false,Nat.sub_zero] at hst
   have hc:=hst.rep.card
   have hlen:=hperm.length_eq
   simp only [List.length_cons] at hlen
   have hb1 : Nat.ble v.length e=true:=Nat.ble_eq_true_of_le (by omega)
   rw [hb1] at h
   have h : child (f (a.s^^^m)) g (rm1 a.s r0) z=false:= by
    revert h;simp only [Bool.cond_true]
    cases child (f (a.s^^^m)) g (rm1 a.s r0) z<;>simp
   exact ⟨_,_,chS X (rm1_eq _ _) hst hmin hk h,hst,fun w hw=>hmem w (List.mem_of_mem_filter hw)⟩
lemma nCs {f : ℕ -> ℕ -> List W -> Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
  (hs : StOk P T l (k+1) (t+1) z v S) (hm : Min R m T (k'+1) (t+1) S) (hk : k' ≤ k) (hn : n=v.length)
  (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a∈v) (hq : a.s+1≠q)
  (hp : ntC (pos' t) l f m g e n z q v=false) :
  ∃ z' r,f (a.s^^^m) z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=notW l m a∨w∈v:= by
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
  have hosS : ∀ w∈v,w.s≠(notW l m a).s:=fun w hw e=>hfr (by
   change a.s^^^m∈_;have : w.s=a.s^^^m:=e
   rw [← this];exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
  obtain ⟨r0,hr0,hins⟩:=iSp (notW l m a) v hosS
  have hmiss:=n0m (fun i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl
  obtain ⟨hRm,hKp⟩:=n0Gf hp ha hq hmiss
  have hl0 : r0.length=v.length+1:= by rw [hr0.length_eq];simp
  have hnd : (r0.map W.s).Nodup:= by
   refine (hr0.map W.s).nodup_iff.2 ?_
   simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
   exact ⟨fun w hw=>hosS w hw,hs.rep.1⟩
  have har : a∈r0:=hr0.symm.subset (by simp [ha])
  have hmem : ∀ w∈r0,w=notW l m a∨w∈v:=fun w hw=>by simpa using hr0.subset hw
  by_cases q1 : a.s∈S'
  . have hst:=un_st X hs hm hk hb hl ha (ka:=true) (by simp [q1]) hr0
    have hc:=hst.rep.card
    have hgd : Nat.beq (Nat.land (z - a.c) g) g=true:=gOk X hst hmin hk
    have h:=hKp (Nat.ble_eq_true_of_le (by omega)) hgd
    rw [hins] at h
    exact ⟨_,_,chS X (fun h=>rfl) hst hmin hk h,hst,hmem⟩
  . have hperm : (a :: r0.filter (fun w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (notW l m a :: v):= by
     rw [filter1];exact (fPm hnd har).trans hr0
    have hst:=un_st X hs hm hk hb hl ha (ka:=false) (by simp [q1]) hperm
    simp only [Bool.cond_false,Nat.sub_zero] at hst
    have hc:=hst.rep.card;have hlen:=hperm.length_eq;simp only [List.length_cons] at hlen
    have h:=hRm (Nat.ble_eq_true_of_le (by omega)) (n0r (fun i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl ha q1)
    rw [hins] at h
    exact ⟨_,_,chS X (rm1_eq _ _) hst hmin hk h,hst,fun w hw=>hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma StOk.frz {k t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) : StOk P T l k t z (frz v) S:= by
 obtain ⟨b,h1,h2,h3⟩:=hs.bud
 refine ⟨frz_rep hs.rep,frz_wok hs.wok,frz_good hs.good,fWs hs.spok,b,h1,h2,?_⟩
 rw [h3];exact pCg fun j _=>by rw [frz_cnt]
lemma mvf (F : ℕ -> ℕ -> ℕ -> List W -> Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y=false) :
  node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN=false ∧
  ∀ s,t=s+1 -> ntC (pos' s) l (fun q z v=>tst (pos' s) l (k - s) v (fun y =>
   bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
   else prd s (fun s=>ntC (pos' s) l (fun q' z v=>tst (pos' s) l (k - 1 - s) v (fun y =>
    node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q')))
    m g (k - 1 - s - y) v.length z (q+1) v))) m g (k - s - y) v.length z 0 (frz v)=false:= by
 change (Bool.rec (motive:=fun _=>Bool) (prd t (fun s=>(fun v'=>ntC (pos s) l (fun q z v=>tst (pos s) l (k - s) v (fun y =>
   (Bool.rec (motive:=fun _=>Bool) (prd s (fun s=>ntC (pos s) l (fun q' z v=>tst (pos s) l (k - 1 - s) v (fun y =>
    node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q')))
    m g (k - 1 - s - y) v.length z (q+1) v)) true
    (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool))) m g (k - s - y) v.length z 0 v')
   (frz v))) true
   (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool)=false at h
 simp only [bR,pos_eq] at h
 cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
 | true=>rw [h1] at h;simp at h
 | false =>
  rw [h1,Bool.cond_false] at h
  refine ⟨rfl,?_⟩
  rintro s rfl
  dsimp only [prd] at h
  cases hp : pos' s<;>simp only [hp,cond_true,cond_false] at h ⊢<;>exact h
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nB {f : ℕ -> List W -> Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
  {go : (L_meta_45564.X -> L_meta_45564.X -> Bool) -> List L_meta_45564.X -> Bool}
  (hs : StOk P T l (k+1) t z v S) (hm : Min R m T (k'+1) t S) (hk : k' ≤ k) (hd : d=pos' t) (hn : n=v.length)
  (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
  (hgo : ∀ h xs,go h xs=false -> ∀ a c : W,a∈v -> c∈v -> a.s=x -> c.s=y -> xs=v.map (mkx d l (wst d l v)) →
   h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false∨h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
  (hp : node f d l m g e n z v go=false) : ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:= by
 rw [node_eq _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
 . obtain ⟨z',r,h1,h2,h3⟩:=gate_sound X hs hm hk hd hn hSe hb hl ha hc h
   exact ⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw [e,opW_s],by rw [e,opW_r]⟩) id⟩
 . obtain ⟨z',r,h1,h2,h3⟩:=gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
   exact ⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw [e,opW_s,op_comm],by rw [e,opW_r]⟩) id⟩
lemma gSO {thr : ℕ} {f : ℕ -> List W -> Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
  (hs : StOk P T l (k+1) t z v S) (hm : Min R m T (k'+1) t S) (hk : k' ≤ k) (hd : d=pos' t) (hn : n=v.length)
  (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a∈v) (hc : c∈v)
  (hlt : thr < (opW d' a c).s)
  (hp : pair (modeF n e (midO thr f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false) :
  ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=opW d' a c∨w∈v:= by
 exact gSm X hs hm hk hd hn hSe hb hl ha hc (mFmO hlt (pF0 (hs.spok a ha) (hs.spok c hc) hp d'))
lemma nOb {thr : ℕ} {f : ℕ -> List W -> Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
  {go : (L_meta_45564.X -> L_meta_45564.X -> Bool) -> List L_meta_45564.X -> Bool}
  (hs : StOk P T l (k+1) t z v S) (hm : Min R m T (k'+1) t S) (hk : k' ≤ k) (hd : d=pos' t) (hn : n=v.length)
  (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S') (hlt : thr < op d' x y)
  (hgo : ∀ h xs,go h xs=false -> ∀ a c : W,a∈v -> c∈v -> a.s=x -> c.s=y -> xs=v.map (mkx d l (wst d l v)) →
   h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false∨h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
  (hp : nodeO thr f d l m g e n z v go=false) : ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:= by
 rw [nodeO_eq _ _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
 . obtain ⟨z',r,h1,h2,h3⟩:=gSO X hs hm hk hd hn hSe hb hl ha hc (by rw [opW_s];exact hlt) h
   exact ⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw [e,opW_s],by rw [e,opW_r]⟩) id⟩
 . obtain ⟨z',r,h1,h2,h3⟩:=gSO X hs hm hk hd hn hSe hb.symm hl hc ha (by rw [opW_s,op_comm];exact hlt) h
   exact ⟨z',r,h1,h2,fun w hw=>(h3 w hw).imp (fun e=>⟨by rw [e,opW_s,op_comm],by rw [e,opW_r]⟩) id⟩
lemma mvs {R : ℕ -> ℕ} (hR : RR R) {F : ℕ -> ℕ -> ℕ -> List W -> Bool}
  (hF : ∀ {R' : ℕ -> ℕ},RR R' -> ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ),F k t z v=false -> StOk P T l k t z v S -> Cod R' v -> ∀ k' ≤ k,¬ Min R' m T k' t S)
  {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
  (h : mv F l m g k t z v y=false) : ∀ k' ≤ k,Min R m T k' t S -> (y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)) -> False:= by
 intro k' hk hm hy
 obtain ⟨hA,hN⟩:=mvf F l m g k t z v y h
 have hcard:=hs.rep.card
 have codB : ∀ {R' : ℕ -> ℕ} {v r : List W} {o : ℕ},Cod R' v -> (∀ w∈r,(w.s=o∧w.r=0)∨w∈v) -> Cod R' r:= by
  intro R' v r o hv hr w hw
  rcases hr w hw with ⟨_,h⟩ | h
  . exact Or.inl h
  . exact hv w h
 have codU : ∀ {R' : ℕ -> ℕ} {v r : List W} {a : W},Cod R' v -> (∀ w∈r,w=notW l m a∨w∈v) -> Cod R' r:= by
  intro R' v r o hv hr w hw
  rcases hr w hw with h | h
  . exact Or.inl (by rw [h];rfl)
  . exact hv w h
 have hnoBi : ∀ {k0 : ℕ} {d : Bool} {a b : ℕ} {S1 : Finset ℕ},k'=k0+1 -> Bi R d a b S S1 -> Live R m T k0 t S1 -> False:= by
  intro k0 d a b S1 hk' hb hl
  subst hk'
  obtain ⟨k,rfl⟩ : ∃ j,k=j+1:=⟨k - 1,by omega⟩
  obtain ⟨z',r,hf,hst,hmem⟩:=nB X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs=>by
   subst hxs
   refine pNf hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
   . intro e
     have : a.s=c.s:=congrArg L_meta_45564.X.s e
     exact hb.1 (by rw [← hax,← hcy,this])
   . by_contra hc'
     push Not at hc'
     obtain ⟨_,U,_,_,hal⟩:=hb
     have h1 : a.r=R a.s:=(hcod a ha).resolve_left hc'.1
     have h2 : c.r=R c.s:=(hcod c hc).resolve_left hc'.2
     have g1 : a.r≠0:=hc'.1
     have g2 : c.r≠0:=hc'.2
     rw [← hax,← hcy] at hal
     exact hR _ _ _ (by rw [← h1];exact g1) (by rw [← h2];exact g2) hal) hA
  exact hF hR _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
 classical
 let R1 : ℕ -> ℕ:=fun x=>if x∈S then 3 else 0
 have hR1 : RR R1:= by
  intro d' x y hx hy hal
  have hx' : x∈S:= by by_contra h';simp [R1,h'] at hx
  have hy' : y∈S:= by by_contra h';simp [R1,h'] at hy
  simp only [Al,R1,if_pos hx',if_pos hy'] at hal
  cases d'<;>simp at hal
 have hR1_2 : ∀ d' x y,(R1 x=0∨R1 y=0) -> Al R1 d' x y:= by
  intro d' x y hxy;unfold Al;rcases hxy with h | h<;>rw [h]<;>cases d'<;>simp
 have hcodF : Cod R1 (frz v):= by
  intro w hw;right;obtain ⟨w0,hw0,rfl⟩:=fMm hw
  have hws : w0.s∈S:=hs.rep.mem.2 ⟨w0,hw0,rfl⟩
  simp [R1,hws]
 rcases fMv k' t S hm (by omega) with
  ⟨k0,d,a,b,S1,rfl,hb,hl⟩ | ⟨k0,t0,a,d,c,S1,S2,rfl,rfl,hu,hb,hl⟩ |
  ⟨k0,t0,a,a',d,S1,S2,S3,rfl,rfl,hu,hne,hu',hb,hl⟩
 . exact hnoBi rfl hb hl
 . obtain ⟨k,rfl⟩ : ∃ j,k=j+2:=⟨k - 2,by omega⟩
   have hl1:=hb.live hl
   have hfS : a^^^m ∉ S:=fun h=>hu.fresh hl1 hm.2 (sub_C _ _ (by simpa using h))
   have hmW1 : NSh m T (k0+1) t0 (C m ({x | R1 x≠0}∪(S1 : Set ℕ))):= by
    intro q u hu' hq hqt hsol
    refine hm.2 (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (sub_C _ _ (by simpa using hu.sub.1)) (hsol.widen ?_))
    rintro x ((hx | hx) | hx)
    . have hxS : x∈S:= by by_contra h';simp [R1,h'] at hx
      exact Or.inr (Or.inl hxS)
    . have hsub:=hu.sub.2 hx;simp only [Finset.mem_insert] at hsub
      rcases hsub with rfl | hsub
      . exact Or.inl rfl
      . exact Or.inr (Or.inl hsub)
    . exact Or.inr (Or.inr hx)
   have hba : R1 (a^^^m)=0∨R1 c=0:=Or.inl (by simp [R1,hfS])
   rcases fRb hR1_2 hba hb hl hmW1 with hl' | ⟨k1,d',x,y,S1',hk1,hx,hy',hb1,hl1'⟩
   . have hb1 : Bi R1 d (a^^^m) c S1 S2:= by
      obtain ⟨hab,U,e1,e2,_⟩:=hb
      exact ⟨hab,U,e1,e2,hR1_2 _ _ _ (Or.inl (by simp [R1,hfS]))⟩
     have hsF:=hs.frz
     obtain ⟨wa,hwa,rfl⟩:=hsF.rep.mem.1 hu.sub.1
     have h2:=hN t0 rfl
     obtain ⟨z1,r1,hf1,hst1,hmem1⟩:=nCs X (k:=k+1) hsF hm (by omega) (fLn v).symm (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) h2
     have hm1 : Min R1 m T (k0+1) t0 S1:=⟨hb1.live hl',(hu.min hl1 hm.2).2⟩
     obtain ⟨y1,hF1,hy1⟩:=tsS X hst1 hm1 (by omega)
     have hf1:=(hF1 _).symm.trans hf1
     beta_reduce at hf1
     rw [Bool.cond_eq_ite] at hf1
     split_ifs at hf1 with hf2
     rw [Bool.not_eq_true] at hf2
     obtain ⟨z',r,hf,hst,hmem⟩:=nB X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb1 hl' hy1) hb1 hl' (fun h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact Or.inl (pPf (by rw [List.map_map];simpa [Function.comp_def,mkx] using hst1.rep.1) hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e=>hb1.1 (by rw [← hcy,← e];rfl)))) hf2
     exact hF hR1 _ _ _ _ _ hf hst (codB (codU hcodF hmem1) hmem) k0 (by simpa using hk) (hb1.min hl' hm1.2)
   . have hxS : x∈S:= by by_contra h';simp [R1,h'] at hx
     have hyS : y∈S:= by by_contra h';simp [R1,h'] at hy'
     obtain ⟨S',hbC,hlC⟩:=cUB hu hfS (fun e=>hfS (e▸hxS)) (fun e=>hfS (e▸hyS)) hb1 hl1'
     exact hnoBi (by omega) hbC hlC
 . obtain ⟨k,rfl⟩ : ∃ j,k=j+3:=⟨k - 3,by omega⟩
   have hl1:=hb.live hl
   have hl2:=hu'.live hl1
   have hfS : a^^^m ∉ S:=fun h=>hu.fresh hl2 hm.2 (sub_C _ _ (by simpa using h))
   have hfS1 : a'^^^m ∉ S1:=fun h=>hu'.fresh hl1 (hu.min hl2 hm.2).2 (sub_C _ _ (by simpa using h))
   have hfS' : a'^^^m ∉ S:= by
    intro hmem
    have hne_a : a'^^^m≠a:= by
     intro eq;apply hne
     have:=congrArg (·^^^m) eq
     rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at this
     exact this
    obtain ⟨U,eS,eS1⟩:=hu
    rw [eS,Finset.mem_insert] at hmem
    rcases hmem with h1 | h1
    . exact hne_a h1
    . exact hfS1 (by rw [eS1];simp [h1])
   have hmW2 : NSh m T (k0+1) t0 (C m ({x | R1 x≠0}∪(S2 : Set ℕ))):= by
    intro q u hu1 hq hqt hsol
    refine hm.2 (q+2) (u+2) (by omega) (by omega) (by omega)
     (.un (a:=a) (sub_C _ _ (by simpa using hu.sub.1))
      (.un (a:=a') (by
       have h1:=hu.sub.2 hu'.sub.1;simp only [Finset.mem_insert] at h1
       rcases h1 with rfl | h1
       . exact Or.inl rfl
       . exact Or.inr (sub_C _ _ (by simpa using h1))) (hsol.widen ?_)))
    rintro x ((hx | hx) | hx)
    . have hxS : x∈S:= by by_contra h';simp [R1,h'] at hx
      exact Or.inr (Or.inr (Or.inl hxS))
    . have hsub2:=hu'.sub.2 hx;simp only [Finset.mem_insert] at hsub2
      rcases hsub2 with rfl | hsub2
      . exact Or.inl rfl
      . have hsub1:=hu.sub.2 hsub2;simp only [Finset.mem_insert] at hsub1
        rcases hsub1 with rfl | hsub1
        . exact Or.inr (Or.inl rfl)
        . exact Or.inr (Or.inr (Or.inl hsub1))
    . exact Or.inr (Or.inr (Or.inr hx))
   have hba : R1 (a^^^m)=0∨R1 (a'^^^m)=0:=Or.inl (by simp [R1,hfS])
   rcases fRb hR1_2 hba hb hl hmW2 with hl' | ⟨k1,d',x,y,S2',hk1,hx,hy',hb2,hl2'⟩
   . have hb1 : Bi R1 d (a^^^m) (a'^^^m) S2 S3:= by
      obtain ⟨hab,U,e1,e2,_⟩:=hb
      exact ⟨hab,U,e1,e2,hR1_2 _ _ _ (Or.inl (by simp [R1,hfS]))⟩
     have hsF:=hs.frz
     obtain ⟨wa,hwa,rfl⟩:=hsF.rep.mem.1 hu.sub.1
     have h2:=hN (t0+1) rfl
     obtain ⟨z1,r1,hf1,hst1,hmem1⟩:=nCs X (k:=k+2) hsF hm (by omega) (fLn v).symm (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) h2
     have hm1 : Min R1 m T (k0+2) (t0+1) S1:=⟨hu'.live (hb1.live hl'),(hu.min hl2 hm.2).2⟩
     obtain ⟨y1,hF1,hy1⟩:=tsS X hst1 hm1 (by omega)
     have hf1:=(hF1 _).symm.trans hf1
     beta_reduce at hf1
     rw [Bool.cond_eq_ite] at hf1
     split_ifs at hf1 with hf2
     obtain ⟨wa',hwa',rfl⟩:=hst1.rep.mem.1 hu'.sub.1
     obtain ⟨z2,r2,hf3,hst2,hmem2⟩:=nCs X (k:=k+1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' (hb1.live hl') hy1) hu' (hb1.live hl') hwa' (by omega) hf1
     have hm2 : Min R1 m T (k0+1) t0 S2:=⟨hb1.live hl',(hu'.min (hb1.live hl') hm1.2).2⟩
     obtain ⟨y2,hF3,hy2⟩:=tsS X hst2 hm2 (by omega)
     have hf3:=(hF3 _).symm.trans hf3
     beta_reduce at hf3
     obtain ⟨z',r,hf,hst,hmem⟩:=nB X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb1 hl' hy2) hb1 hl' (fun h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact Or.inl (pQf (by rw [List.map_map];simpa [Function.comp_def,mkx] using hst2.rep.1) hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
     exact hF hR1 _ _ _ _ _ hf hst (codB (codU (codU hcodF hmem1) hmem2) hmem) k0 (by simpa using hk) (hb1.min hl' hm2.2)
   . have hxS : x∈S:= by by_contra h';simp [R1,h'] at hx
     have hyS : y∈S:= by by_contra h';simp [R1,h'] at hy'
     obtain ⟨S1',hb1',hl1'⟩:=cUB hu' hfS1 (fun e=>hfS' (e▸hxS)) (fun e=>hfS' (e▸hyS)) hb2 hl2'
     obtain ⟨S',hbC,hlC⟩:=cUB hu hfS (fun e=>hfS (e▸hxS)) (fun e=>hfS (e▸hyS)) hb1' hl1'
     exact hnoBi (by omega) hbC hlC
theorem ls0 : ∀ (fuel : ℕ) {R : ℕ -> ℕ},RR R -> ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ),look l m g fuel k t z v=false -> StOk P T l k t z v S -> Cod R v →
  ∀ k' ≤ k,¬ Min R m T k' t S:= by
 intro fuel
 induction fuel with
 | zero=>intro R _ k t z v S h;simp [look] at h
 | succ fuel ih =>
  intro R hR k t z v S h hs hcod k' hk hm
  change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y=>mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool)=false at h
  rw [bR,pos_eq] at h
  cases h0 : Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,cond_false] at h
   have hlen : 2 ≤ v.length:= by
    by_contra hc
    rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   obtain ⟨y,hFy,hyk⟩:=tsS X hs hm hk
   have hy:=(hFy _).symm.trans h
   beta_reduce at hy
   exact mvs X hR (fun hR'=>ih hR') hs hcod hlen hy k' hk hm hyk
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound {R : ℕ -> ℕ} (hR : RR R) (hR2 : ∀ d a b,(R a=0∨R b=0) -> Al R d a b) {K : ℕ} {f : ℕ -> ℕ -> ℕ -> List W -> Bool}
  (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ),f k t z v=false -> StOk P T l k t z v S -> (∀ w∈v,w.r=R w.s) →
   ∀ k' ≤ k,LGt R (max0 v) m T k' t S -> NSh m T k' t (C m ({x | R x≠0}∪(S : Set ℕ))) -> False)
  {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w∈v,w.r=R w.s) (hlen : 2 ≤ v.length)
  {k' : ℕ} (hk : k' ≤ k) (hl : LGt R (max0 v) m T k' t S) (hmW : NSh m T k' t (C m ({x | R x≠0}∪(S : Set ℕ))))
  (hy : y=0∨(y=1∧v.length+t=k∧NK Z0 m T k' t S))
  (h2 : mv (look l m g K) l m g k t z v y=false)
  (h1 : ∀ (k0 : ℕ) (d : Bool) (a b : ℕ) (S1 : Finset ℕ),k'=k0+1 -> R a≠0 -> R b≠0 -> max0 v < op d a b →
   Bi Z0 d a b S S1 -> Live Z0 m T k0 t S1 →
   ∃ z' r,f (k - 1) t z' r=false∧StOk P T l (k - 1) t z' r S1∧∀ w∈r,(w.s=op d a b∧w.r=0)∨w∈v) : False:= by
 have hmin : Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (C_mono Set.subset_union_right)⟩
 rcases fGt hR hR2 hl hmW with hlR | ⟨k0,d,a,b,S1,rfl,ha,hb',hlt,hb,hl1⟩
 . exact mvs X hR (fun hR'=>ls0 X K hR') hs (fun w hw=>Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR,hmin.2⟩ (hy.imp id fun ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 . obtain ⟨k,rfl⟩ : ∃ j,k=j+1:=⟨k - 1,by omega⟩
   obtain ⟨z',r,hf,hst,hmem⟩:=h1 k0 d a b S1 rfl ha hb' hlt hb hl1.toZ0
   have hfr : R (op d a b)=0:= by
    by_contra hne
    refine hmW k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen fun x hx=>?_)
    have hx':=hb.sub.2.2 hx
    simp only [Finset.mem_insert] at hx'
    rcases hx' with rfl | hx'
    . exact Or.inl (Or.inl hne)
    . exact Or.inl (Or.inr hx')
   have hmaxr : max0 r ≤ op d a b:=max0_le fun w hw hr0=>by
    rcases hmem w hw with ⟨e1,_⟩ | hwv
    . omega
    . have hle : w.s ≤ max0 v:=max0_mem_le hwv hr0
      omega
   refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) (hl1.mono hmaxr) ?_
   . intro w hw
     rcases hmem w hw with ⟨e1,e2⟩ | h
     . rw [e1,e2,hfr]
     . exact hcod w h
   . intro q u hu' hq hqt hs'
     refine hmW (q+1) u hu' (by omega) (by omega) (.bi (d:=d) (a:=a) (b:=b) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (hs'.widen ?_))
     rintro x ((hx | hx) | hx)
     . exact Or.inr (Or.inl (Or.inl hx))
     . have hx':=hb.sub.2.2 hx
       simp only [Finset.mem_insert] at hx'
       rcases hx' with rfl | hx'
       . exact Or.inl rfl
       . exact Or.inr (Or.inl (Or.inr hx'))
     . exact Or.inr (Or.inr hx)
theorem l1s {R : ℕ -> ℕ} (hR : RR R) (hR2 : ∀ d a b,(R a=0∨R b=0) -> Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
  look1 l m g K fuel k t z v=false -> StOk P T l k t z v S -> (∀ w∈v,w.r=R w.s) →
   ∀ k' ≤ k,LGt R (max0 v) m T k' t S -> NSh m T k' t (C m ({x | R x≠0}∪(S : Set ℕ))) -> False:= by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;simp [look1] at h
 | succ fuel ih =>
  intro k t z v S h hs hcod k' hk hl hmW
  change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y=>Bool.rec (motive:=fun _=>Bool) (mv (look l m g K) l m g k t z v y) true
    (nodeO (max0 v) (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool)=false at h
  rw [bR,pos_eq] at h
  cases h0 : Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,cond_false] at h
   have hlen : 2 ≤ v.length:= by
    by_contra hc
    rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
   have hmin : Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (C_mono Set.subset_union_right)⟩
   obtain ⟨y,hFy,hyk⟩:=tsS X hs hmin hk
   have hy:=(hFy _).symm.trans h
   beta_reduce at hy
   obtain ⟨hy1,hy2⟩:=or_false' X hy
   refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun k0 d a b S1 hk' ha hb' hlt hb hl1=>?_
   subst hk'
   obtain ⟨k,rfl⟩ : ∃ j,k=j+1:=⟨k - 1,by omega⟩
   have hcard:=hs.rep.card
   exact nOb X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hyk) hb hl1 hlt (fun h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs
    have har : wa.r≠0:= by rw [hcod wa hwa,hax];exact ha
    have hcr : wc.r≠0:= by rw [hcod wc hwc,hcy];exact hb'
    exact pAny hp (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwc) hcr) (fun e=>hb.1 (by rw [← hax,← hcy];exact congrArg L_meta_45564.X.s e))) hy1
end sound
noncomputable section
end
noncomputable section
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
 Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
  Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
   (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs=>pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def stV (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
 Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false
  (child (fun z r=>topC l m g K H ph K t z r) g (fun h=>h v) (Nat.sub B (sumc v)))
  (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b,(R a=0∨R b=0) -> Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
  (hM : mFull M=true) (h : ∀ p∈M,topC l m g K p.1 p.2 k t z v=false) (hs : StOk P T l k t z v S) (hcod : ∀ w∈v,w.r=R w.s)
  (hmax0 : max0 v=0)
  {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : NSh m T k' t (C m ({x | R x≠0}∪(S : Set ℕ)))) : False:= by
 simp only [mFull,Bool.and_eq_true,List.all_eq_true,List.mem_range,List.any_eq_true] at hM
 obtain ⟨hM1,p0,hp0,hp1⟩:=hM
 have un : ∀ p∈M,2 ≤ v.length∧tst (pos' t) l (k+1 - t) v (fun y =>
   Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
   (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs=>pairsC p.1 h (fs xs))))=false:= by
  intro p hp
  have h:=h p hp
  change (Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (k+1 - t) v (fun y =>
   Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
   (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs=>pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool)=false at h
  rw [bR,pos_eq] at h
  cases h0 : Nat.ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false =>
   rw [h0,cond_false] at h
   refine ⟨?_,h⟩
   by_contra hc
   rw [Nat.ble_eq_true_of_le (by omega)] at h0;simp at h0
 have hmin : Min Z0 m T k' t S:=⟨hl,hmW.mono (C_mono Set.subset_union_right)⟩
 obtain ⟨y,hFy,hyk⟩:=tsS X hs hmin hk
 have un2:=fun p hp=>(hFy _).symm.trans (un p hp).2
 have hlgt : LGt R (max0 v) m T k' t S:= by rw [hmax0];exact hl.toGt0 hmin.2
 refine one_sound X hR hR2 (K:=K) (f:=look1 l m g K K) (l1s X hR hR2 (K:=K) K) hs hcod (un p0 hp0).1 hk hlgt hmW hyk ?_ ?_
 . have:=(or_false' X (un2 p0 hp0)).2
   rw [bR,hp1,cond_true] at this;exact this
 . intro k0 d a b S1 hk' ha hb' _ hbi hl1
   subst hk'
   obtain ⟨k,rfl⟩ : ∃ j,k=j+1:=⟨k - 1,by omega⟩
   have hcard:=hs.rep.card
   obtain ⟨p,hpM,hpb⟩:=hM1 ((a+b) % MM) (Nat.mod_lt _ (by decide))
   rw [← hb_mod] at hpb
   exact nB X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hbi hl1 hyk) hbi hl1 (fun h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs
    have har : wa.r≠0:= by rw [hcod wa hwa,hax];exact ha
    have hcr : wc.r≠0:= by rw [hcod wc hwc,hcy];exact hb'
    have hpw:=pairsC_false hp
    have : Std.Symm (fun u w : L_meta_45564.X=>hb p.1 (u.s+w.s)=true -> (h u w=false∨h w u=false)) :=
     ⟨fun u w h e=>(h (by rw [Nat.add_comm];exact e)).symm⟩
    exact (hpw.imp (S:=fun u w=>hb p.1 (u.s+w.s)=true -> (h u w=false∨h w u=false)) fun h e=>Or.inl (h e)).forall
     (fs_mem (List.mem_map_of_mem hwa) har) (fs_mem (List.mem_map_of_mem hwc) hcr)
     (fun e=>hbi.1 (by rw [← hax,← hcy];exact congrArg L_meta_45564.X.s e)) (by change hb p.1 (wa.s+wc.s)=true;rw [hax,hcy];exact hpb)) (or_false' X (un2 p hpM)).1
end sound
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
 (fun l=>(fun m=>(fun P=>(fun g=>(fun B=>(fun p =>
  frc (avl l P m (rawL E)) (fun v=>st l fun l=>st m fun m=>st g fun g=>st B fun B=>st p fun p =>
   anySub (pos t) l v 0 (fun r=>stV l m g B K t p H ph r)))
  (pwr E Z)) (pL (Q.map fun e=>16+(K - t - e.2)))) (pL (Q.map fun _=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma rMS {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
  (hp : pOk Z Q=true) (hL : L ≤ 15) (hk : k < L)
  (hI : ∀ e∈Q,∀ q u,u ≤ t -> q < e.2+u -> ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW : (S : Set ℕ)⊆WZ [] Z)
  (hl : Live Z0 (mz Z) (tz Z) k t S)
  (lower : NSh (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z)))
  (M : List (ℕ × ℕ)) (hMf : mFull M=true)
  (hchk : ∀ p∈M,chk [] Q Z (L-1) t p.1 p.2=false) : False:= by
 classical
 simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at hp
 obtain ⟨⟨hp0,hp1⟩,hp2⟩:=hp
 have nb : ∀ {x y : ℕ},Nat.beq x y=false -> x≠y:=fun h e=>by rw [e,Nat.beq_refl] at h;simp at h
 have hT : tz Z&&&mz Z=tz Z:= by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 have hE6 : ∀ e∈([] : List (ℕ × ℕ)),e∈six:= by simp
 have hm : Min Z0 (mz Z) (tz Z) k t S:=⟨hl,lower.mono (C_mono hSW)⟩
 have hbd : ∀ x∈S,x&&&mz Z=x:= by
  intro x hx
  obtain ⟨w,_,rfl⟩:=hSW hx
  rw [Nat.and_assoc,Nat.and_self]
 obtain ⟨h0,h1⟩:=hm.proper hT (nb hp0) (nb hp1) hbd
 have hproj : ∀ e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:= by
  intro e he
  obtain ⟨⟨a,b⟩,c⟩:=hp2 e he
  exact ⟨Nat.eq_of_beq_eq_true a,nb b,nb c⟩
 have hno : ∀ e∈Q,∀ q u,u ≤ t -> q < e.2+u →
   ¬ Steps (mz e.1) (tz Z&&&mz e.1) q u (C (mz e.1) (Im (mz e.1) S)):= by
  intro e he q u hu hq hs
  have h3:=(hproj e he).1
  rw [tz_sub h3] at hs
  exact hI e he q u hu hq (hs.widen (C_mono (Im_WZ h3 hSW)))
 have htk:=hm.size.2
 have hpw : pwr [] Z=0∨pwr [] Z∈S:=Or.inl rfl
 obtain ⟨a1,a2,a3⟩:=aSp (lz Z) (PZ Q) (mz Z) (rawL [])
 set v:=(avl (lz Z) (PZ Q) (mz Z) (rawL [])).filter (fun w=>decide (w.s∈S)) with hv
 have hsub : v.Sublist (avl (lz Z) (PZ Q) (mz Z) (rawL [])):=List.filter_sublist
 have hnd : (v.map W.s).Nodup:= by
  rw [List.Nodup,List.pairwise_map]
  exact (a1.sublist hsub).imp fun h=>Nat.ne_of_gt h
 have hrep : Rep v S:= by
  refine ⟨hnd,Finset.ext fun x=>?_⟩
  rw [List.mem_toFinset,List.mem_map]
  constructor
  . rintro ⟨w,hw,rfl⟩
    rw [hv,List.mem_filter] at hw;simpa using hw.2
  . intro hx
    obtain ⟨w,hw,rfl⟩:=hSW hx
    obtain ⟨w',hw',e⟩:=a3 w hw (fun e=>h0 (e▸hx)) (fun e=>h1 (e▸hx))
    exact ⟨w',by rw [hv,List.mem_filter];exact ⟨hw',by simpa [e] using hx⟩,e⟩
 have hwok : ∀ w∈v,WOk (PZ Q) w:= by
  intro w hw
  obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact mkW_ok _ _ _
 have hcod : ∀ w∈v,w.r=RZ [] Z w.s:= by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw)
  have : x&&&mz Z∈WZ [] Z:=⟨x,hx,rfl⟩
  change 3=RZ [] Z (x&&&mz Z)
  rw [RZ,if_pos this]
 have hgood : ∀ w∈v,Good (lz Z) w.s:= by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact wGd (rLs hE6 hx) Z
 have hPlen : (PZ Q).length=Q.length:= by simp [PZ]
 have hPget : ∀ j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1∧Q.getD j (0,L - 1)∈Q:= by
  intro j hj
  rw [hPlen] at hj
  simp [PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _=>16)) (tz Z):= by
  refine ⟨fun i hi=>lz_lg Z i hi,fun j hj=>?_,?_⟩
  . obtain ⟨e1,e2⟩:=hPget j hj
    have h3:=hproj _ e2
    rw [e1,tz_sub h3.1];exact h3
  . rw [pL_pk,List.length_map,hPlen]
    refine pCg fun j hj=>?_
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j=>L - 1 - t - (Q.getD j (0,L - 1 - t)).2) S:= by
  intro j hj q u hu hq
  obtain ⟨e1,e2⟩:=hPget j hj
  have memj : j < Q.length:= by simpa [PZ] using hj
  have eqj : Q.getD j (0,L-1-t)=Q.getD j (0,L-1):= by
   simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem memj]
  change q+(L-1-t-(Q.getD j (0,L-1-t)).2)+t < L-1+u at hq
  rw [eqj] at hq
  rw [e1]
  exact hno _ e2 q u hu (by omega)
 have hle:=cLe X hrep hwok hcl hm (by omega)
 have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v) v S:= by
  have hspok : ∀ w∈v,SpOk (lz Z) w:=fun w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact kWs _ _ _
  refine ⟨hrep,hwok,hgood,hspok,_,fun j _=>by omega,hcl,?_⟩
  rw [sEq hwok,pk16,pSb]
  intro j hj;have:=hle j hj;omega
 have hcov : ∀ i,(lz Z).testBit i=true -> (0 : ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:= by
  intro i hli
  right
  rw [cov_bit]
  obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=lz_lg Z i hli
  obtain ⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2
  obtain ⟨w',hw',rfl⟩:=hrep.mem.1 hw
  exact ⟨w',hw',by rw [sp_bit,hli,pos_eq,hs];rfl⟩
 have hsz:=hm.size.1
 have hcard:=hrep.card
 have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=Nat.ble_eq_true_of_le (by
  change v.length ≤ L - 1+1 - t;omega)
 have hhas : hasP (pwr [] Z) v=true:=hPk (hpw.imp id fun h=>hrep.mem.1 h)
 have all : ∀ p∈M,topC (lz Z) (mz Z) (pL (Q.map fun _=>16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e=>16+(L - 1 - t - e.2)) - sumc v) v=false:= by
  intro p hpM
  have h2:=hchk p hpM
  simp only [chk,frc_eq,st_eq] at h2
  have h3:=aSf (by simp) h2 v hsub hcov
  simp only [stV,bR,hhas,hble,Bool.cond_true] at h3
  exact chS X (f:=fun z r=>topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h=>rfl) hst hm (by omega) h3
 have hmax0 : max0 v=0:=max0_zero fun w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);simp [mkW,mkWC]
 refine topC_sound X (RZ_R [] Z) (RZ_R2 [] Z) hMf all hst hcod hmax0 (by omega) hl ?_
 intro q u hu hq hqt hs
 rw [RZ_set] at hs
 refine lower q u hu hq hqt (hs.widen ?_)
 rintro x ((hx | hx) | hx)
 . exact Or.inl hx
 . exact Or.inl (hSW hx)
 . exact Or.inr hx
lemma rMin {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
  (hp : pOk Z Q=true) (hL : L ≤ 15) (hk : k < L)
  (hI : ∀ e∈Q,∀ q u,u ≤ t -> q < e.2+u -> ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW : (S : Set ℕ)⊆WZ [] Z)
  (hl : Live Z0 (mz Z) (tz Z) k t S)
  (lower : ∀ j < k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
  (M : List (ℕ × ℕ)) (hMf : mFull M=true)
  (hchk : ∀ p∈M,chk [] Q Z (L-1) t p.1 p.2=false) : False :=
 rMS hp hL hk hI hSW hl (NSh.of_sol lower) M hMf hchk
end BS
lemma Steps.sCt {m T q u S} (h : Steps m T q u S) : u ≤ q:= by
 induction h<;>omega
def gR (t : ℕ) (e : ℕ × ℕ) : ℕ × ℕ:=(e.1,e.2+1-t)
def HG (t : ℕ) (g : ℕ × ℕ) : Prop :=
 ∀ q u,u ≤ t -> q < g.2+u -> ¬ Steps (mz g.1) (tz g.1) q u (C (mz g.1) (WZ [] g.1))
lemma gFF {z h t : ℕ} (floor : Imp [] z h) (h0 : tz z≠0) (h1 : tz z≠mz z)
  (no : ∀ S : Finset ℕ,(S : Set ℕ)⊆WZ [] z -> Live Z0 (mz z) (tz z) h t S -> False) :
  HG t (gR t (z,h)):= by
 intro q u hu hq steps
 change q < h+1-t+u at hq
 change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at steps
 have huq:=steps.sCt
 by_cases cap : t ≤ h+1
 . obtain ⟨k,v,S,hk,hv,count,hS,hl⟩:=steps.lCt
   have hlow : h ≤ k:= by
    by_contra short
    exact floor k (by omega) (hl.sol.mono le_rfl hS)
   have ek : k=h:= by omega
   have ev : v=t:= by omega
   subst k v
   have hm : Min Z0 (mz z) (tz z) h t S :=
    ⟨hl,(NSh.of_sol fun j hj=>floor j hj).mono (by rintro x (hx | hx);exact hS hx;exact Or.inr hx)⟩
   have hbd : ∀ x∈S,x&&&mz z=x:= by
    intro x hx
    rcases hS hx with ⟨w,_,rfl⟩ | c
    . rw [Nat.and_assoc,Nat.and_self]
    . simp at c;rcases c with rfl | rfl<;>simp
   obtain ⟨ha,hb⟩:=hm.proper (by simp only [tz,nl,Nat.and_assoc,Nat.and_self]) h0 h1 hbd
   apply no S _ hl
   intro x hx
   rcases hS hx with h | c
   . exact h
   . simp at c;rcases c with rfl | rfl
     . exact absurd hx ha
     . exact absurd hx hb
 . omega
noncomputable def gradeTs (t : ℕ) (before : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
 let Q:=pr (before.map (gR t)) e.1
 pOk e.1 Q&&(e.2+1 ≤ 15) &&
  (e.2 < t||!BS.chk [] Q e.1 e.2 t FF 1)
lemma checkedGrade {t : ℕ} {before : List (ℕ × ℕ)} {e : ℕ × ℕ}
  (floor : Imp [] e.1 e.2)
  (prior : ∀ x∈before,HG t (gR t x))
  (tested : gradeTs t before e=true) : HG t (gR t e):= by
 rcases e with ⟨z,h⟩
 let Q:=pr (before.map (gR t)) z
 change pOk z Q&&decide (h+1 ≤ 15)&&(decide (h < t)||!BS.chk [] Q z h t FF 1)=true at tested
 simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true'] at tested
 obtain ⟨⟨hp,hlim⟩,branch⟩:=tested
 have pn:=hp
 simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at pn
 obtain ⟨⟨p0,p1⟩,_⟩:=pn
 have nb : ∀ {x y : ℕ},Nat.beq x y=false -> x≠y:=fun h e=>by rw [e,Nat.beq_refl] at h;simp at h
 apply gFF floor (nb p0) (nb p1)
 intro S sw hl
 have hm : Min Z0 (mz z) (tz z) h t S :=
  ⟨hl,(NSh.of_sol fun j hj=>floor j hj).mono (C_mono sw)⟩
 rcases branch with lt | chk
 . have:=hm.size.2;omega
 . refine BS.rMin (Q:=Q) (L:=h+1) hp hlim (by omega) ?_ sw hl floor [(FF,1)] ffull ?_
   . intro x hx
     obtain ⟨y,hy,rfl⟩:=List.mem_map.1 (List.mem_of_mem_filter hx)
     exact prior y hy
   . intro p hp
     simp only [List.mem_singleton] at hp
     subst p
     simpa using chk
lemma aG {t : ℕ} {before group : List (ℕ × ℕ)}
  (lower : ∀ e∈group,Imp [] e.1 e.2)
  (prior : ∀ e∈before,HG t (gR t e))
  (checks : group.all (gradeTs t before)=true) :
  ∀ e∈group,HG t (gR t e) :=
 fun e he=>checkedGrade (lower e he) prior (List.all_eq_true.1 checks e he)
lemma jG {t : ℕ} {a b : List (ℕ × ℕ)}
  (h1 : ∀ e∈a,HG t (gR t e))
  (h2 : ∀ e∈b,HG t (gR t e)) :
  ∀ e∈a ++ b,HG t (gR t e) :=
 fun e he=>(List.mem_append.1 he).elim (h1 e) (h2 e)
lemma gradeWeak {z h t : ℕ} (floor : Imp [] z h) : HG t (z,h-t):= by
 intro q u hu hq st
 change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at st
 change q < h-t+u at hq
 have huq:=st.sCt
 obtain ⟨k,v,S,hk,_,_,hS,hl⟩:=st.lCt
 exact floor k (by omega) (hl.sol.mono le_rfl hS)
lemma gradeStep {z b t : ℕ} (ht : 1 ≤ t) (h0 : tz z≠0) (h1 : tz z≠mz z)
  (hb : HG t (z,b)) (hprev : HG (t - 1) (z,b+1))
  (no : ∀ S : Finset ℕ,(S : Set ℕ)⊆WZ [] z -> Live Z0 (mz z) (tz z) (b+t) t S -> False) :
  HG t (z,b+1):= by
 intro q u hu hq steps
 change q < b+1+u at hq
 change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at steps
 by_cases hu' : u ≤ t - 1
 . exact hprev q u hu' hq steps
 . have eu : u=t:= by omega
   subst u
   by_cases hqb : q < b+t
   . exact hb q t le_rfl hqb steps
   . have eq : q=b+t:= by omega
     subst q
     obtain ⟨k,v,S,hk,hv,hc,hS,hl⟩:=steps.lCt
     by_cases hv' : v ≤ t - 1
     . exact hprev k v hv' (by omega) (hl.steps.widen hS)
     . have ev : v=t:= by omega
       subst v
       by_cases hkb : k < b+t
       . exact hb k t le_rfl hkb (hl.steps.widen hS)
       . have ek : k=b+t:= by omega
         subst k
         have hns : NSh (mz z) (tz z) (b+t) t (C (mz z) (WZ [] z)):= by
          intro q' u' hu1 hq1 hqt hs'
          by_cases hlt : u' ≤ t - 1
          . exact hprev q' u' hlt (by omega) hs'
          . have : u'=t:= by omega
            subst u'
            exact hb q' t le_rfl hq1 hs'
         have hm : Min Z0 (mz z) (tz z) (b+t) t S :=
          ⟨hl,hns.mono (by rintro x (hx | hx);exact hS hx;exact Or.inr hx)⟩
         have hbd : ∀ x∈S,x&&&mz z=x:= by
          intro x hx
          rcases hS hx with ⟨w,_,rfl⟩ | c
          . rw [Nat.and_assoc,Nat.and_self]
          . simp at c;rcases c with rfl | rfl<;>simp
         obtain ⟨ha,hb0⟩:=hm.proper (by simp only [tz,nl,Nat.and_assoc,Nat.and_self]) h0 h1 hbd
         refine no S (fun x hx=>?_) hl
         rcases hS hx with h | c
         . exact h
         . simp at c;rcases c with rfl | rfl
           . exact absurd hx ha
           . exact absurd hx hb0
noncomputable def gradeUpTs (t : ℕ) (cur : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
 let Q:=pr cur e.1
 pOk e.1 Q&&(e.2+t+1 ≤ 15)&&!BS.chk [] Q e.1 (e.2+t) t FF 1
lemma checkedGradeUp {t : ℕ} {cur : List (ℕ × ℕ)} {e : ℕ × ℕ} (ht : 1 ≤ t)
  (hb : HG t e) (hprev : HG (t - 1) (e.1,e.2+1))
  (hcur : ∀ x∈cur,HG t x)
  (tested : gradeUpTs t cur e=true) : HG t (e.1,e.2+1):= by
 rcases e with ⟨z,b⟩
 let Q:=pr cur z
 change pOk z Q&&decide (b+t+1 ≤ 15)&&!BS.chk [] Q z (b+t) t FF 1=true at tested
 simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at tested
 obtain ⟨⟨hp,hlim⟩,chk⟩:=tested
 have pn:=hp
 simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at pn
 obtain ⟨⟨p0,p1⟩,_⟩:=pn
 have nb : ∀ {x y : ℕ},Nat.beq x y=false -> x≠y:=fun h e=>by rw [e,Nat.beq_refl] at h;simp at h
 apply gradeStep ht (nb p0) (nb p1) hb hprev
 intro S sw hl
 have hns : NSh (mz z) (tz z) (b+t) t (C (mz z) (WZ [] z)):= by
  intro q' u' hu1 hq1 hqt hs'
  by_cases hlt : u' ≤ t - 1
  . exact hprev q' u' hlt (by omega) hs'
  . have : u'=t:= by omega
    subst u'
    exact hb q' t le_rfl hq1 hs'
 refine BS.rMS (Q:=Q) (L:=b+t+1) hp hlim (by omega) ?_ sw hl hns [(FF,1)] ffull ?_
 . intro x hx
   exact hcur x (List.mem_of_mem_filter hx)
 . intro p hp
   simp only [List.mem_singleton] at hp
   subst p
   simpa using chk
lemma aGU {t : ℕ} {cur group : List (ℕ × ℕ)} (ht : 1 ≤ t)
  (hb : ∀ e∈group,HG t e)
  (hprev : ∀ e∈group,HG (t - 1) (e.1,e.2+1))
  (hcur : ∀ x∈cur,HG t x)
  (checks : group.all (gradeUpTs t cur)=true) :
  ∀ e∈group.map (fun x=>(x.1,x.2+1)),HG t e:= by
 intro e he
 obtain ⟨x,hx,rfl⟩:=List.mem_map.1 he
 exact checkedGradeUp ht (hb x hx) (hprev x hx) hcur (List.all_eq_true.1 checks x hx)
lemma joinGradesRaw {t : ℕ} {a b : List (ℕ × ℕ)}
  (h1 : ∀ e∈a,HG t e) (h2 : ∀ e∈b,HG t e) :
  ∀ e∈a ++ b,HG t e :=
 fun e he=>(List.mem_append.1 he).elim (h1 e) (h2 e)
lemma sG {t : ℕ} {sub sup : List (ℕ × ℕ)}
  (hsup : ∀ e∈sup,HG t e)
  (hsub : sub.all (fun e=>sup.any (fun x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true) :
  ∀ e∈sub,HG t e:= by
 intro e he
 have h1:=List.all_eq_true.1 hsub e he
 rw [List.any_eq_true] at h1
 obtain ⟨x,hx,h2⟩:=h1
 simp only [Bool.and_eq_true] at h2
 have e1 : x.1=e.1:=Nat.eq_of_beq_eq_true h2.1
 have e2 : x.2=e.2:=Nat.eq_of_beq_eq_true h2.2
 have : x=e:=Prod.ext e1 e2
 exact this▸hsup x hx
lemma sGU {t : ℕ} {sub sup : List (ℕ × ℕ)}
  (hsup : ∀ e∈sup,HG t e)
  (hsub : sub.all (fun e=>sup.any (fun x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true) :
  ∀ e∈sub,HG t (e.1,e.2+1):= by
 intro e he
 have h1:=List.all_eq_true.1 hsub e he
 rw [List.any_eq_true] at h1
 obtain ⟨x,hx,h2⟩:=h1
 simp only [Bool.and_eq_true] at h2
 have e1 : x.1=e.1:=Nat.eq_of_beq_eq_true h2.1
 have e2 : e.2+1 ≤ x.2:=Nat.le_of_ble_eq_true h2.2
 intro q u hu hq st
 exact hsup x hx q u hu (by change q < x.2+u;change q < e.2+1+u at hq;omega) (by rwa [e1])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma imp13_bs (h12 : Imp [] 0 12)
  (h0 : ∀ {S : Finset ℕ},(S : Set ℕ)⊆WZ [] 0 -> Live Z0 (mz 0) (tz 0) 12 0 S -> False)
  (h1 : ∀ {S : Finset ℕ},(S : Set ℕ)⊆WZ [] 0 -> Live Z0 (mz 0) (tz 0) 12 1 S -> False)
  (h2 : ∀ {S : Finset ℕ},(S : Set ℕ)⊆WZ [] 0 -> Live Z0 (mz 0) (tz 0) 12 2 S -> False)
  (h3 : ∀ {S : Finset ℕ},(S : Set ℕ)⊆WZ [] 0 -> Live Z0 (mz 0) (tz 0) 12 3 S -> False)
  (hhi : ∀ {t : ℕ},4 ≤ t -> t < 13 -> ∀ {S : Finset ℕ},(S : Set ℕ)⊆WZ [] 0 -> Live Z0 (mz 0) (tz 0) 12 t S -> False) :
  Imp [] 0 13:= by
 intro q hq hsol
 by_cases hq12 : q < 12
 . exact h12 q hq12 hsol
 . have hqeq : q=12:= by omega
   subst hqeq
   obtain ⟨k,hk,t,S,hS,hl⟩:=hsol.live
   by_cases hk12 : k < 12
   . exact h12 k hk12 (hl.sol.mono le_rfl hS)
   . have hkeq : k=12:= by omega
     subst hkeq
     have hT : tz 0&&&mz 0=tz 0:= by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
     have h0ne : tz 0≠0:= by decide +kernel
     have h1ne : tz 0≠mz 0:= by decide +kernel
     have hCS : C (mz 0) (S : Set ℕ)⊆C (mz 0) (WZ [] 0):= by
      rintro x (hx | hx)
      . exact hS hx
      . exact Or.inr hx
     have hm : Min Z0 (mz 0) (tz 0) 12 t S:=⟨hl,(NSh.of_sol h12).mono hCS⟩
     have hbd : ∀ x∈S,x&&&mz 0=x:= by
      intro x hx
      rcases hS hx with ⟨w,_,rfl⟩ | h
      . rw [Nat.and_assoc,Nat.and_self]
      . simp at h;rcases h with rfl | rfl<;>simp
     obtain ⟨hz0,hz1⟩:=hm.proper hT h0ne h1ne hbd
     have hSW : (S : Set ℕ)⊆WZ [] 0:= by
      intro x hx
      rcases hS hx with h | h
      . exact h
      . simp at h;rcases h with rfl | rfl
        . exact absurd hx hz0
        . exact absurd hx hz1
     have ht13 : t < 13:= by have:=hm.size.2;omega
     match t with
     | 0=>exact h0 hSW hl
     | 1=>exact h1 hSW hl
     | 2=>exact h2 hSW hl
     | 3=>exact h3 hSW hl
     | t+4=>exact hhi (by omega) ht13 hSW hl
abbrev Runner:=ℕ -> ℕ -> ℕ -> List W -> Bool
def keyW (w : W) : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ):=(((w.s,w.a,w.b),(w.c,w.r,w.p)),(w.q,w.sp0,w.spN))
def fromW (p : ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) : W:=⟨p.1.1.1,p.1.1.2.1,p.1.1.2.2,p.1.2.1,p.1.2.2.1,p.1.2.2.2,p.2.1,p.2.2.1,p.2.2.2⟩
lemma mapKey (v : List W) : (v.map keyW).map fromW=v:= by
 induction v with
 | nil=>rfl
 | cons w t ih =>
  cases w
  simp only [List.map_cons,ih]<;>rfl
def cutAt (F : Runner) (K T Z : ℕ) (V : List W) : Runner:=fun k t z v =>
 if k=K∧t=T∧z=Z∧v.map keyW=V.map keyW then false else F k t z v
lemma cutAt_eq {F : Runner} {K T Z : ℕ} {V : List W} (h : F K T Z V=false) : cutAt F K T Z V=F:= by
 funext k t z v
 unfold cutAt
 split
 . next eqn =>
    obtain ⟨rfl,rfl,rfl,hv⟩:=eqn
    have eqv:=congrArg (List.map fromW) hv
    rw [mapKey,mapKey] at eqv
    subst v
    exact h.symm
 . rfl
noncomputable def tC0 (p q : Runner) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
 Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
  Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mv p l m g k t z v y) (Nat.beq ph 1)) true
   (node (q (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs=>pairsC H h (fs xs))))) true (Nat.ble v.length 1)
noncomputable def sC0 (p0 q0 : Runner) (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
 Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false
  (child (fun z r=>tC0 p0 q0 l m g K H ph K t z r) g (fun h=>h v) (Nat.sub B (sumc v)))
  (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
noncomputable def rC0 (p0 q0 : Runner) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
 (fun l=>(fun m=>(fun P=>(fun g=>(fun B=>(fun p =>
  frc (avl l P m (rawL E)) (fun v=>st l fun l=>st m fun m=>st g fun g=>st B fun B=>st p fun p =>
   anySub (pos t) l v 0 (fun r=>sC0 p0 q0 l m g B K t p H ph r)))
  (pwr E Z)) (pL (Q.map fun e=>16+(K - e.2)))) (pL (Q.map fun _=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma rootCached_self (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
  rC0 (look (lz Z) (mz Z) (pL (Q.map fun _=>16)) K)
   (look1 (lz Z) (mz Z) (pL (Q.map fun _=>16)) K K) E Q Z K t H ph =
   chk E Q Z K t H ph:= by
 unfold rC0 chk
 simp only [frc_eq,st_eq]<;>rfl
namespace BS
noncomputable def tC0 (p q : Runner) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
 Bool.rec (motive:=fun _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
  Bool.rec (motive:=fun _=>Bool) (Bool.rec (motive:=fun _=>Bool) false (mv p l m g k t z v y) (Nat.beq ph 1)) true
   (node (q (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs=>pairsC H h (fs xs))))) true (Nat.ble v.length 1)
noncomputable def sC0 (p0 q0 : Runner) (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
 Bool.rec (motive:=fun _=>Bool) false (Bool.rec (motive:=fun _=>Bool) false
  (child (fun z r=>tC0 p0 q0 l m g K H ph K t z r) g (fun h=>h v) (Nat.sub B (sumc v)))
  (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
noncomputable def rC0 (p0 q0 : Runner) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
 (fun l=>(fun m=>(fun P=>(fun g=>(fun B=>(fun p =>
  frc (avl l P m (rawL E)) (fun v=>st l fun l=>st m fun m=>st g fun g=>st B fun B=>st p fun p =>
   anySub (pos t) l v 0 (fun r=>sC0 p0 q0 l m g B K t p H ph r)))
  (pwr E Z)) (pL (Q.map fun e=>16+(K - t - e.2)))) (pL (Q.map fun _=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma rootCached_self (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
  rC0 (look (lz Z) (mz Z) (pL (Q.map fun _=>16)) K)
   (look1 (lz Z) (mz Z) (pL (Q.map fun _=>16)) K K) E Q Z K t H ph =
   chk E Q Z K t H ph:= by
 unfold rC0 chk
 simp only [frc_eq,st_eq]<;>rfl
end BS
def cg0 : ℕ:=0x1ffefff7ffd7ffbffeb6ffe000000000000000000000003f03a6a7f01abf80ff037f0001f800fc007e003f000fc000000000000000003f85fc2ff0afe17f856df85f42fe085f910c833e1aabe17ff76d6fffb57ffdfff6fff8c00004000600030000dfffffffffffa0a0a0a0
def cg1 : ℕ:=(rawP.getD 0 0&&&mz 0)&&&(rawP.getD 2 0&&&mz 0)
def cg2 : ℕ:=(rawP.getD 3 0&&&mz 0)|||cg1
def cg3 : ℕ:=(rawP.getD 1 0&&&mz 0)|||cg1
def cg4 : ℕ:=(rawP.getD 3 0&&&mz 0)&&&(rawP.getD 4 0&&&mz 0)
def cg5 : ℕ:=(rawP.getD 1 0&&&mz 0)&&&(rawP.getD 5 0&&&mz 0)
def cg6 : ℕ:=(rawP.getD 0 0&&&mz 0)|||(rawP.getD 2 0&&&mz 0)
def cg7 : ℕ:=(rawP.getD 1 0&&&mz 0)&&&(rawP.getD 4 0&&&mz 0)
def cg8 : ℕ:=(rawP.getD 1 0&&&mz 0)|||(rawP.getD 3 0&&&mz 0)
def cg9 : ℕ:=(rawP.getD 1 0&&&mz 0)&&&(rawP.getD 3 0&&&mz 0)
def cg10 : ℕ:=(rawP.getD 4 0&&&mz 0)&&&cg6
def cg11 : ℕ:=(rawP.getD 5 0&&&mz 0)&&&cg6
def cg12 : ℕ:=(rawP.getD 4 0&&&mz 0)|||cg6
def cg13 : ℕ:=(rawP.getD 3 0&&&mz 0)&&&cg6
def cg14 : ℕ:=(rawP.getD 1 0&&&mz 0)&&&cg6
def cg15 : ℕ:=(rawP.getD 3 0&&&mz 0)|||(rawP.getD 5 0&&&mz 0)
def cg16 : ℕ:=(rawP.getD 3 0&&&mz 0)|||(rawP.getD 4 0&&&mz 0)
def cg17 : ℕ:=(rawP.getD 1 0&&&mz 0)|||(rawP.getD 5 0&&&mz 0)
def cg18 : ℕ:=(rawP.getD 4 0&&&mz 0)&&&(rawP.getD 5 0&&&mz 0)
def cg19 : ℕ:=(rawP.getD 0 0&&&mz 0)|||(rawP.getD 4 0&&&mz 0)
def cg20 : ℕ:=(rawP.getD 1 0&&&mz 0)|||(rawP.getD 4 0&&&mz 0)
def cg21 : ℕ:=(rawP.getD 3 0&&&mz 0)&&&(rawP.getD 5 0&&&mz 0)
def cg22 : ℕ:=(rawP.getD 0 0&&&mz 0)|||(rawP.getD 3 0&&&mz 0)
def cg23 : ℕ:=(rawP.getD 1 0&&&mz 0)|||(rawP.getD 2 0&&&mz 0)
def cg24 : ℕ:=(rawP.getD 0 0&&&mz 0)|||cg9
def cg25 : ℕ:=(rawP.getD 2 0&&&mz 0)|||cg9
def cg26 : ℕ:=(rawP.getD 2 0&&&mz 0)&&&(rawP.getD 5 0&&&mz 0)
def cg27 : ℕ:=(rawP.getD 2 0&&&mz 0)&&&(rawP.getD 4 0&&&mz 0)
def cg28 : ℕ:=(rawP.getD 0 0&&&mz 0)|||(rawP.getD 1 0&&&mz 0)
def cg29 : ℕ:=(rawP.getD 0 0&&&mz 0)&&&(rawP.getD 1 0&&&mz 0)
def cg30 : ℕ:=(rawP.getD 0 0&&&mz 0)&&&(rawP.getD 5 0&&&mz 0)
def cg31 : ℕ:=(rawP.getD 1 0&&&mz 0)&&&(rawP.getD 2 0&&&mz 0)
def cg32 : ℕ:=(rawP.getD 2 0&&&mz 0)&&&(rawP.getD 3 0&&&mz 0)
def cg33 : ℕ:=(rawP.getD 0 0&&&mz 0)&&&(rawP.getD 4 0&&&mz 0)
def cg34 : ℕ:=(rawP.getD 0 0&&&mz 0)&&&(rawP.getD 3 0&&&mz 0)
def cg35 : ℕ:=0xffe000000000000001c000740001000000100000880101010800080004000200810a20410000000000000000028c14605181a3068d2458c50614180283008b8a3ae8a30000000000057ffc0006fff8000000000000037ffedfff0000aaaa0000aaaa
def cg36 : ℕ:=cg35^^^mz 0
def cg37 : ℕ:=0xffefff7ffd6fffb6dddffd75ff81f810101fc000fe01f901fd6c0ffa07fb03fd81ff607f80000000000000000efc77e1dfa5bf16fd24dfcdfe77faceff6dbb9bfae9bf0000616fff857ffc0006fffadbfff5fff6fffb7ffedfffaaaaaaaaffffffff
def cg38 : ℕ:=cg37^^^mz 0
def cg39 : ℕ:=0xffe0007ffc0fff8601c000740001601010170000b8016101682c0a82054102c0816a205900000000000000000e883441d124a2168904c88d0475100ec2080a9a20c1a20000606fff817ffc0000fff8180000000000007ffe00000a0a0a0a0a0a0a0a
def cg40 : ℕ:=0x7ffbffeb6ffe0000000000000000000000007008000701a87801f030f000038001c000e00070001c0000000000000000003801c007003e00f816c7807001c00038000020e0080e00000000000357ffdfff6fff800000000000000000000000000ffff00000000
def cg41 : ℕ:=cg40^^^mz 0
def cg42 : ℕ:=0x7ffbffe800000000000000000ddc000000006008000601a870818000c0000302018000c31861801800000000000000000021810c04303860e190041840c10300206019b886040860000000000357ffc000000000000000000fffb7ffe00000000ff000000ff00
def cg43 : ℕ:=0x1ffefff7ffd000000000000fff00016000300000000000388326a788003840e080708141c540e2a2710038800e2000000000000000003061830e0c08186060010610b080c290286020218002187ff70c00000000000000000203fff1fff00000000000005555000055550000
def cg44 : ℕ:=0x3ffe0600000000000000001c1ffc700002108000208882040a1006180010300810041802166084000000000000000001980cc03302660d984c29830c0c30018601188670e0660000000000310001fff0fff80000000000fff87ffec0000000cccc0000cccc
def cg45 : ℕ:=0x1ffefff7ffd0003ffe86ffefff7ffd6fffb61dc00075ffbbebb6b7bf48bbfaebe977ed6ddfeaefeb77d4bbfb2ef980000000000000003ee9f74fdd2cba76e905ce9df4f7d2defa6c2abba0c3ba7ff76d6fff817ffc0000fffadbfff5fff600007ffe0000ffff0f0fffff0f0f
def cg46 : ℕ:=0xfff7ffd000000036ffe00000000000000000000000190106a3900018806703330000c800640032001900064000000000000000000580ec03b0246011806cb80b002c000d8008001600816000000d6fff800001fff6fff8000000000000000000000000ff00ff00000000
def cg47 : ℕ:=0xfff7ffd00000000000000000006fffb60000000000182106b3830018106020302004c0c260e330401820060800000000000000000420e1038424081020008208102040cc182c001080010800000d6fff80000000000000000005fff600000000000000ff000000ff0000
def cg48 : ℕ:=0x7ffc0003ffe06000fff7ffd6fffb6dddffd75ff8af992312fc88a7e2af816fd6c57fa2bfb15fd8aff62bf800000000000000011fc8fe73f827f2dfc4c2fc3fe0ffac9ff65b987fae87f00070c6000310001fff0fffadbfff5fff6fffb7ffedfffccccccccffffffff
def cg49 : ℕ:=cg48^^^mz 0
def cg50 : ℕ:=0x1ffe0007ffd0003ffe86ffe000000000000000000000002b03a225b008ab80ab015700015800ac0056002b000ac000000000000000001e803405d024a0368104c80d0074000e8008021a0081a00007606fff817ffc0000fff800000000000000000000000f0f0f0f00000000
def cg51 : ℕ:=0xfff00007ff800030000fff0000600000c01ffd000014900482489214445492289140a410529229291484452600000000000000002131898a260a4c4930492312988860910c211024c0024c7ff00c0000300001fff00002000001fff0fff8000000005050505050505050
def cg52 : ℕ:=(rawP.getD 1 0&&&mz 0)^^^mz 0
def cg53 : ℕ:=(rawP.getD 4 0&&&mz 0)&&&cg52
def cg54 : ℕ:=(rawP.getD 2 0&&&mz 0)^^^mz 0
def cg55 : ℕ:=(rawP.getD 4 0&&&mz 0)&&&cg54
def cg56 : ℕ:=(rawP.getD 3 0&&&mz 0)|||cg54
def cg57 : ℕ:=(rawP.getD 3 0&&&mz 0)&&&cg54
def kw0:=mkWC (lz 0)
def cw58 : W:=kw0 cg0 (0x800000000000000000000000000000000000400000000000000000) (0x21080000000108421084000000000000000000000000000000000000000001) (0x21080000800108421084000000000000000000000000400000000000000001) (0x0)
def cw59 : W:=kw0 ((rawP.getD 4 0&&&mz 0)) (0x80210042000400000000000008000000200002008021000200000000000) (0x20004000000100000000210842000000000000000000000000000000000400) (0x20084210042100400000210842008000000200002008021000200000000400) (0x3)
def cw60 : W:=kw0 ((rawP.getD 3 0&&&mz 0)) (0x80000040000020000000800000000000010000000020000000002000000) (0x1004200000008000000200000108421000000000000000000000000000020) (0x1084200040008020000200800108421000010000000020000000002000020) (0x3)
def cw61 : W:=kw0 ((rawP.getD 2 0&&&mz 0)) (0x2000001000000000000400000000800100001000010000000000) (0x80000000000000080000000000000) (0x2000001000000000000400080000800100001080010000000000) (0x3)
def cw62 : W:=kw0 ((rawP.getD 1 0&&&mz 0)) (0x4000000000000080000040000020000000000000000000000000008000) (0x10840000000000000000000000004210840000000000000800000000) (0x4010840000000080000040000020004210840000000000000800008000) (0x3)
def cw63 : W:=kw0 ((rawP.getD 0 0&&&mz 0)) (0x21000000800000000004000002000001080000040000400000000000100000) (0x2000000000000000000000000000002100000004000000000000) (0x21000000802000000004000002000001080000042100400004000000100000) (0x3)
def cw64 : W:=kw0 cg1 (0x21000000802000001004000002000401080000840100401000010000100000) (0x0) (0x21000000802000001004000002000401080000840100401000010000100000) (0x0)
def cw65 : W:=kw0 ((rawP.getD 5 0&&&mz 0)) (0x210800000000000010000100000004000000008400000000040000000) (0x21080000000108421084000000000000000000000000000000000000000001) (0x21080210800108421084010000100000004000000008400000000040000001) (0x3)
def cw66 : W:=kw0 cg2 (0x0) (0x1004200000008000000200000108421000000000000000000000000000020) (0x1004200000008000000200000108421000000000000000000000000000020) (0x0)
def cw67 : W:=kw0 cg3 (0x0) (0x10840000000000000000000000004210840000000000000800000000) (0x10840000000000000000000000004210840000000000000800000000) (0x0)
def cw68 : W:=kw0 cg4 (0x80210042000420000000800008000000210002008021000200002000000) (0x4000000000000000200000000000000000000000000000000000000000) (0x84210042000420000200800008000000210002008021000200002000000) (0x0)
def cw69 : W:=kw0 cg5 (0x4210800000000080010040100020004000000008400000000040008000) (0x0) (0x4210800000000080010040100020004000000008400000000040008000) (0x0)
def cw70 : W:=kw0 cg6 (0x0) (0x2000000000000000000000080000002100000084000000000000) (0x2000000000000000000000080000002100000084000000000000) (0x0)
def cw71 : W:=kw0 cg7 (0x84210042000400080000040008020000200002008021000200000008000) (0x0) (0x84210042000400080000040008020000200002008021000200000008000) (0x0)
def cw72 : W:=kw0 cg8 (0x0) (0x1004210840008000000200000108421004210840000000000000800000020) (0x1004210840008000000200000108421004210840000000000000800000020) (0x0)
def cw73 : W:=kw0 cg9 (0x84000040000020080000840000020000010000000020000000002008000) (0x0) (0x84000040000020080000840000020000010000000020000000002008000) (0x0)
def cw74 : W:=kw0 cg10 (0x80210042000400000000000008000000200002008021000200000000000) (0x0) (0x80210042000400000000000008000000200002008021000200000000000) (0x0)
def cw75 : W:=kw0 cg11 (0x210800000000000010000100000004000000008400000000040000000) (0x0) (0x210800000000000010000100000004000000008400000000040000000) (0x0)
def cw76 : W:=kw0 cg12 (0x0) (0x20004000002100000000210842000000080000002100000084000000000400) (0x20004000002100000000210842000000080000002100000084000000000400) (0x0)
def cw77 : W:=kw0 cg13 (0x80000040000020000000800000000000010000000020000000002000000) (0x0) (0x80000040000020000000800000000000010000000020000000002000000) (0x0)
def cw78 : W:=kw0 cg14 (0x4000000000000080000040000020000000000000000000000000008000) (0x0) (0x4000000000000080000040000020000000000000000000000000008000) (0x0)
def cw79 : W:=kw0 cg15 (0x0) (0x21084200000108421084200000108421000000000000000000000000000021) (0x21084200000108421084200000108421000000000000000000000000000021) (0x0)
def cw80 : W:=kw0 cg16 (0x80000040000000000000000000000000000000000020000000000000000) (0x21004200000108000000210842108421000000000000000000000000000420) (0x21084200040108000000210842108421000000000000020000000000000420) (0x0)
def cw81 : W:=kw0 cg17 (0x0) (0x21080010840108421084000000000000004210840000000000000800000001) (0x21080010840108421084000000000000004210840000000000000800000001) (0x0)
def cw82 : W:=kw0 cg18 (0x80210842000400000010000108000004200002008421000200040000000) (0x20000000000100000000000000000000000000000000000000000000000000) (0x20080210842100400000010000108000004200002008421000200040000000) (0x0)
def cw83 : W:=kw0 cg19 (0x0) (0x20004000002100000000210842000000000000002100000004000000000400) (0x20004000002100000000210842000000000000002100000004000000000400) (0x0)
def cw84 : W:=kw0 cg20 (0x0) (0x20004010840100000000210842000000004210840000000000000800000400) (0x20004010840100000000210842000000004210840000000000000800000400) (0x0)
def cw85 : W:=kw0 cg21 (0x80210840000020000010800100000004010000008420000000042000000) (0x1000000000008000000000000000000000000000000000000000000000000) (0x1080210840008020000010800100000004010000008420000000042000000) (0x0)
def cw86 : W:=kw0 cg22 (0x0) (0x1004200002008000000200000108421000000002100000004000000000020) (0x1004200002008000000200000108421000000002100000004000000000020) (0x0)
def cw87 : W:=kw0 cg23 (0x0) (0x10840000000000000000000000084210840000000080000800000000) (0x10840000000000000000000000084210840000000080000800000000) (0x0)
def cw88 : W:=kw0 cg24 (0x0) (0x2000000000000000000000000000002100000004000000000000) (0x2000000000000000000000000000002100000004000000000000) (0x0)
def cw89 : W:=kw0 cg25 (0x0) (0x80000000000000080000000000000) (0x80000000000000080000000000000) (0x0)
def cw90 : W:=kw0 cg26 (0x210802000001000010000100400004000800108401000010040000000) (0x0) (0x210802000001000010000100400004000800108401000010040000000) (0x0)
def cw91 : W:=kw0 cg27 (0x80210042000401000000000008400000200802108021000210000000000) (0x0) (0x80210042000401000000000008400000200802108021000210000000000) (0x0)
def cw92 : W:=kw0 cg28 (0x0) (0x10842000000000000000000000004210842100000004000800000000) (0x10842000000000000000000000004210842100000004000800000000) (0x0)
def cw93 : W:=kw0 cg29 (0x21004000800000000084000042000021080000040000400000000000108000) (0x0) (0x21004000800000000084000042000021080000040000400000000000108000) (0x0)
def cw94 : W:=kw0 cg30 (0x21000210800000000004010002100001084000040008400000000040100000) (0x0) (0x21000210800000000004010002100001084000040008400000000040100000) (0x0)
def cw95 : W:=kw0 cg31 (0x4000002000001080000040000420000000800100001000010000008000) (0x0) (0x4000002000001080000040000420000000800100001000010000008000) (0x0)
def cw96 : W:=kw0 cg32 (0x80000042000021000000800000400000010800100021000010002000000) (0x0) (0x80000042000021000000800000400000010800100021000010002000000) (0x0)
def cw97 : W:=kw0 cg33 (0x21080210842000400004000002008001080200042008421000200000100000) (0x0) (0x21080210842000400004000002008001080200042008421000200000100000) (0x0)
def cw98 : W:=kw0 cg34 (0x21080000840000020004000802000001080010040000420000000002100000) (0x0) (0x21080000840000020004000802000001080010040000420000000002100000) (0x0)
def cw99 : W:=kw0 cg35 (0x21004000800100000004210842000001080000040000400000000000100400) (0x2000000000000000000000000000002000000000000000000000) (0x21004000802100000004210842000001080000042000400000000000100400) (0x0)
def cw100 : W:=kw0 cg36 (0x2000000000000000000000000000002000000000000000000000) (0x21004000800100000004210842000001080000040000400000000000100400) (0x21004000802100000004210842000001080000042000400000000000100400) (0x0)
def cw101 : W:=kw0 cg37 (0x21000000000000000004000000000000000000000000000000000000000000) (0x210802000000000010000100000004000002108400004000040000000) (0x21000210802000000004010000100000004000002108400004000040000000) (0x0)
def cw102 : W:=kw0 cg38 (0x210802000000000010000100000004000002108400004000040000000) (0x21000000000000000004000000000000000000000000000000000000000000) (0x21000210802000000004010000100000004000002108400004000040000000) (0x0)
def cw103 : W:=kw0 cg39 (0x21000000800000000004000002000001080000040000400080000000100000) (0x2000000000000000000000000000000100000000000000000000) (0x21000000802000000004000002000001080000040100400080000000100000) (0x0)
def cw104 : W:=kw0 cg40 (0x20004210800100000000210842100000004000000008400000000040000400) (0x80000000000400000000000000000000000000000000000000000000000) (0x20084210800100400000210842100000004000000008400000000040000400) (0x0)
def cw105 : W:=kw0 cg41 (0x80000000000400000000000000000000000000000000000000000000000) (0x20004210800100000000210842100000004000000008400000000040000400) (0x20084210800100400000210842100000004000000008400000000040000400) (0x0)
def cw106 : W:=kw0 cg42 (0x20084000040100020000210842000000000010000000020000000002000400) (0x200000000000000000000008000000000000000000000000000000000) (0x20084200040100020000210842008000000010000000020000000002000400) (0x0)
def cw107 : W:=kw0 cg43 (0x80210042000400000000000008000000200002108021004200000000000) (0x20000000000000000000000002000000000000000000000000000000000000) (0x20080210042000400000000002008000000200002108021004200000000000) (0x0)
def cw108 : W:=kw0 cg44 (0x20004000000100000080210842000020000000000000000000000000008400) (0x10040000000000000000000000000200000000000000000000000000) (0x20004010040100000080210842000020000200000000000000000000008400) (0x0)
def cw109 : W:=kw0 cg45 (0x0) (0x20004000002100001000210842000400000000800100001000010000000400) (0x20004000002100001000210842000400000000800100001000010000000400) (0x0)
def cw110 : W:=kw0 cg46 (0x1004210800008000000210000108421004000000008400000000040000020) (0x80000000000020000000000000000000000000000000000000000000000) (0x1084210800008020000210000108421004000000008400000000040000020) (0x0)
def cw111 : W:=kw0 cg47 (0x1084210042008400000200000108421000200002008021000200000000020) (0x800000000000000000000000000000000000000) (0x1084210042008400000200800108421000200002008021000200000000020) (0x0)
def cw112 : W:=kw0 cg48 (0x80000000000000000000000000000000000000000000) (0x210840000000000010000100000004210840008400000000840000000) (0x210840000000080010000100000004210840008400000000840000000) (0x0)
def cw113 : W:=kw0 cg49 (0x210840000000000010000100000004210840008400000000840000000) (0x80000000000000000000000000000000000000000000) (0x210840000000080010000100000004210840008400000000840000000) (0x0)
def cw114 : W:=kw0 cg50 (0x210800000000000010000100000084000000008400080000040000000) (0x1000000000000000000000000000000000000000000000) (0x210800000001000010000100000084000000008400080000040000000) (0x0)
def cw115 : W:=kw0 cg51 (0x2000001000000000000400000000802100001004010000000000) (0x80000000000000000000000000000) (0x2000001000000000000400080000802100001004010000000000) (0x0)
def cw116 : W:=kw0 cg52 (0x10840000000000000000000000004210840000000000000800000000) (0x4000000000000080000040000020000000000000000000000000008000) (0x4010840000000080000040000020004210840000000000000800008000) (0x0)
def cw117 : W:=kw0 cg53 (0x80210842000400000000000008000004210842008021000200800000000) (0x4000000000000000000040000000000000000000000000000000000000) (0x84210842000400000000040008000004210842008021000200800000000) (0x0)
def cw118 : W:=kw0 cg54 (0x80000000000000080000000000000) (0x2000001000000000000400000000800100001000010000000000) (0x2000001000000000000400080000800100001080010000000000) (0x0)
def cw119 : W:=kw0 cg55 (0x80210042000400000000000008000080200002008021080200000000000) (0x0) (0x80210042000400000000000008000080200002008021080200000000000) (0x0)
def cw120 : W:=kw0 cg56 (0x0) (0x1004200002008001000200000108421000000800100001000010000000020) (0x1004200002008001000200000108421000000800100001000010000000020) (0x0)
def cw121 : W:=kw0 cg57 (0x80000040000020000000800000000080010000000020080000002000000) (0x400000000000000000000000000000000) (0x80000040000020000000800000400080010000000020080000002000000) (0x0)
def cw122 : W:=kw0 ((rawP.getD 4 0&&&mz 0)) (0x80210042000400000000000008000000200002008021000200000000000) (0x20004000000100000000210842000000000000000000000000000000008000) (0x20084210042100400000210842008000000200002008021000200000008000) (0x3)
def cw123 : W:=kw0 ((rawP.getD 3 0&&&mz 0)) (0x80000040000020000000800000000000010000000020000000000100000) (0x1004200000008000000200000108421000000000000000000000000000400) (0x1084200040008020000200800108421000010000000020000000000100400) (0x3)
def cw124 : W:=kw0 ((rawP.getD 1 0&&&mz 0)) (0x4000000000000080000040000020000000000000000000000000000020) (0x10840000000000000000000000004210840000000000000800000000) (0x4010840000000080000040000020004210840000000000000800000020) (0x3)
def cw125 : W:=kw0 cg1 (0x21000000802000001004000002000401080000840100401000010002000000) (0x0) (0x21000000802000001004000002000401080000840100401000010002000000) (0x0)
def cw126 : W:=kw0 ((rawP.getD 0 0&&&mz 0)) (0x21000000800000000004000002000001080000040000400000000002000000) (0x2000000000000000000000000000002100000004000000000000) (0x21000000802000000004000002000001080000042100400004000002000000) (0x3)
def cw127 : W:=kw0 cg20 (0x0) (0x20004010840100000000210842000000004210840000000000000800008000) (0x20004010840100000000210842000000004210840000000000000800008000) (0x0)
def cw128 : W:=kw0 cg21 (0x80210840000020000010800100000004010000008420000000040100000) (0x1000000000008000000000000000000000000000000000000000000000000) (0x1080210840008020000010800100000004010000008420000000040100000) (0x0)
def cw129 : W:=kw0 cg8 (0x0) (0x1004210840008000000200000108421004210840000000000000800000400) (0x1004210840008000000200000108421004210840000000000000800000400) (0x0)
def cw130 : W:=kw0 cg29 (0x21004000800000000084000042000021080000040000400000000002000020) (0x0) (0x21004000800000000084000042000021080000040000400000000002000020) (0x0)
def cw131 : W:=kw0 cg9 (0x84000040000020080000840000020000010000000020000000000100020) (0x0) (0x84000040000020080000840000020000010000000020000000000100020) (0x0)
def cw132 : W:=kw0 cg33 (0x21080210842000400004000002008001080200042008421000200002000000) (0x0) (0x21080210842000400004000002008001080200042008421000200002000000) (0x0)
def cw133 : W:=kw0 cg5 (0x4210800000000080010040100020004000000008400000000040000020) (0x0) (0x4210800000000080010040100020004000000008400000000040000020) (0x0)
def cw134 : W:=kw0 cg30 (0x21000210800000000004010002100001084000040008400000000042000000) (0x0) (0x21000210800000000004010002100001084000040008400000000042000000) (0x0)
def cw135 : W:=kw0 cg7 (0x84210042000400080000040008020000200002008021000200000000020) (0x0) (0x84210042000400080000040008020000200002008021000200000000020) (0x0)
def cw136 : W:=kw0 cg32 (0x80000042000021000000800000400000010800100021000010000100000) (0x0) (0x80000042000021000000800000400000010800100021000010000100000) (0x0)
def cw137 : W:=kw0 ((rawP.getD 5 0&&&mz 0)) (0x42100000000000002000020000000800000001080000000008000) (0x20004210000000021084210800000000000000000000000000000000000000) (0x20004210042100021084210802000020000000800000001080000000008000) (0x3)
def cw138 : W:=kw0 ((rawP.getD 4 0&&&mz 0)) (0x10042008400080000000000001000000040000401004200040000000) (0x4000800000020000000042108400000000000000000000000000000001) (0x4010842008420080000042108401000000040000401004200040000001) (0x3)
def cw139 : W:=kw0 ((rawP.getD 3 0&&&mz 0)) (0x10000008000004000000100000000000002000000004000000000020) (0x80200840000001000000040000021084200000000000000000000000000) (0x80210840008001004000040100021084200002000000004000000000020) (0x3)
def cw140 : W:=kw0 ((rawP.getD 2 0&&&mz 0)) (0x400000200000000000080000000100020000200002000000) (0x10000000000000010000000000) (0x400000200000000000080010000100020000210002000000) (0x3)
def cw141 : W:=kw0 ((rawP.getD 1 0&&&mz 0)) (0x1000000800000000000010000008000004000000000000000000000000000) (0x2108000000000000000000000000842108000000000000100000) (0x1000000802108000000010000008000004000842108000000000000100000) (0x3)
def cw142 : W:=kw0 cg5 (0x1000000842100000000010002008020004000800000001080000000008000) (0x0) (0x1000000842100000000010002008020004000800000001080000000008000) (0x0)
def cw143 : W:=kw0 ((rawP.getD 0 0&&&mz 0)) (0x4200000100000000000800000400000210000008000080000000000400) (0x400000000000000000000000000000420000000800000000) (0x4200000100400000000800000400000210000008420080000800000400) (0x3)
def cw144 : W:=kw0 cg6 (0x0) (0x400000000000000000000010000000420000010800000000) (0x400000000000000000000010000000420000010800000000) (0x0)
lemma s1c0 : ∀ e∈cut0,HG 1 (gR 1 e):= by simp [cut0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f1p0Ts : f1p0.all (gradeTs 1 cut0)=true:= by decide +kernel
lemma s1f1p0 : ∀ e∈f1p0,HG 1 (gR 1 e):=aG f1p0Bd s1c0 s1f1p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f1p1Ts : f1p1.all (gradeTs 1 cut0)=true:= by decide +kernel
lemma s1f1p1 : ∀ e∈f1p1,HG 1 (gR 1 e):=aG f1p1Bd s1c0 s1f1p1Ts
lemma s1c1 : ∀ e∈cut1,HG 1 (gR 1 e):=jG (jG s1f1p0 (s1f1p1)) s1c0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f2p0Ts : f2p0.all (gradeTs 1 cut1)=true:= by decide +kernel
lemma s1f2p0 : ∀ e∈f2p0,HG 1 (gR 1 e):=aG f2p0Bd s1c1 s1f2p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f2p1Ts : f2p1.all (gradeTs 1 cut1)=true:= by decide +kernel
lemma s1f2p1 : ∀ e∈f2p1,HG 1 (gR 1 e):=aG f2p1Bd s1c1 s1f2p1Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f2p2Ts : f2p2.all (gradeTs 1 cut1)=true:= by decide +kernel
lemma s1f2p2 : ∀ e∈f2p2,HG 1 (gR 1 e):=aG f2p2Bd s1c1 s1f2p2Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f2p3Ts : f2p3.all (gradeTs 1 cut1)=true:= by decide +kernel
lemma s1f2p3 : ∀ e∈f2p3,HG 1 (gR 1 e):=aG f2p3Bd s1c1 s1f2p3Ts
lemma s1c2 : ∀ e∈cut2,HG 1 (gR 1 e):=jG (jG s1f2p0 (jG s1f2p1 (jG s1f2p2 (s1f2p3)))) s1c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f3p0Ts : f3p0.all (gradeTs 1 cut2)=true:= by decide +kernel
lemma s1f3p0 : ∀ e∈f3p0,HG 1 (gR 1 e):=aG f3p0Bd s1c2 s1f3p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f3p1Ts : f3p1.all (gradeTs 1 cut2)=true:= by decide +kernel
lemma s1f3p1 : ∀ e∈f3p1,HG 1 (gR 1 e):=aG f3p1Bd s1c2 s1f3p1Ts
lemma s1c3 : ∀ e∈cut3,HG 1 (gR 1 e):=jG (jG s1f3p0 (s1f3p1)) s1c2
def baseTab1:=cut3.map (gR 1)
lemma baseGrd1 : ∀ e∈baseTab1,HG 1 e:= by
 intro e he
 obtain ⟨v,hv,rfl⟩:=List.mem_map.mp he
 exact s1c3 v hv
def tb1:=pr baseTab1 0
lemma theGrades1 : ∀ e∈tb1,HG 1 e:= by
 intro e he
 simp only [tb1,pr] at he
 exact baseGrd1 e (List.mem_of_mem_filter he)
lemma s2c0 : ∀ e∈cut0,HG 2 (gR 2 e):= by simp [cut0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f1p0Ts : f1p0.all (gradeTs 2 cut0)=true:= by decide +kernel
lemma s2f1p0 : ∀ e∈f1p0,HG 2 (gR 2 e):=aG f1p0Bd s2c0 s2f1p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f1p1Ts : f1p1.all (gradeTs 2 cut0)=true:= by decide +kernel
lemma s2f1p1 : ∀ e∈f1p1,HG 2 (gR 2 e):=aG f1p1Bd s2c0 s2f1p1Ts
lemma s2c1 : ∀ e∈cut1,HG 2 (gR 2 e):=jG (jG s2f1p0 (s2f1p1)) s2c0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f2p0Ts : f2p0.all (gradeTs 2 cut1)=true:= by decide +kernel
lemma s2f2p0 : ∀ e∈f2p0,HG 2 (gR 2 e):=aG f2p0Bd s2c1 s2f2p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f2p1Ts : f2p1.all (gradeTs 2 cut1)=true:= by decide +kernel
lemma s2f2p1 : ∀ e∈f2p1,HG 2 (gR 2 e):=aG f2p1Bd s2c1 s2f2p1Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f2p2Ts : f2p2.all (gradeTs 2 cut1)=true:= by decide +kernel
lemma s2f2p2 : ∀ e∈f2p2,HG 2 (gR 2 e):=aG f2p2Bd s2c1 s2f2p2Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f2p3Ts : f2p3.all (gradeTs 2 cut1)=true:= by decide +kernel
lemma s2f2p3 : ∀ e∈f2p3,HG 2 (gR 2 e):=aG f2p3Bd s2c1 s2f2p3Ts
lemma s2c2 : ∀ e∈cut2,HG 2 (gR 2 e):=jG (jG s2f2p0 (jG s2f2p1 (jG s2f2p2 (s2f2p3)))) s2c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f3p0Ts : f3p0.all (gradeTs 2 cut2)=true:= by decide +kernel
lemma s2f3p0 : ∀ e∈f3p0,HG 2 (gR 2 e):=aG f3p0Bd s2c2 s2f3p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f3p1Ts : f3p1.all (gradeTs 2 cut2)=true:= by decide +kernel
lemma s2f3p1 : ∀ e∈f3p1,HG 2 (gR 2 e):=aG f3p1Bd s2c2 s2f3p1Ts
lemma s2c3 : ∀ e∈cut3,HG 2 (gR 2 e):=jG (jG s2f3p0 (s2f3p1)) s2c2
def baseTab2:=cut3.map (gR 2)
lemma baseGrd2 : ∀ e∈baseTab2,HG 2 e:= by
 intro e he
 obtain ⟨v,hv,rfl⟩:=List.mem_map.mp he
 exact s2c3 v hv
def u213p0 : List (ℕ × ℕ):=[(84,3),(152,3),(161,3),(176,3),(560,3),(1538,3),(2072,3),(2561,3),(3073,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u213p0IB : u213p0.all (fun e=>baseTab2.any (fun x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u213p0IP : u213p0.all (fun e=>baseTab1.any (fun x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u213p0Ts : u213p0.all (gradeUpTs 2 baseTab2)=true:= by decide +kernel
lemma u213p0Grade : ∀ e∈u213p0.map (fun x=>(x.1,x.2+1)),HG 2 e :=
 aGU (by decide) (sG baseGrd2 u213p0IB) (sGU baseGrd1 u213p0IP) baseGrd2 u213p0Ts
def u213All : List (ℕ × ℕ):=(u213p0.map (fun x=>(x.1,x.2+1)))
lemma u213AllGrade : ∀ e∈u213All,HG 2 e:=u213p0Grade
def tab2s1d3 : List (ℕ × ℕ) := [(84,4),(152,4),(161,4),(176,4),(560,4),(1538,4),(2072,4),(2561,4),(3073,4),(2048,8),(512,7),(1024,7),(2,7),(1,7),(8,7),(32,6),(128,6),(4,6),(16,7),(64,5),(256,6),(20,4),(24,4),(33,4),(48,4),(68,4),(80,4),(129,4),(132,3),(136,4),(144,4),(160,4),(257,5),(513,4),(514,4),(516,3),(528,4),(544,4),(1025,4),(1026,4),(1032,3),(1056,3),(1536,4),(2049,4),(2050,5),(2052,5),(2056,4),(2064,4),(2560,4),(3072,4)]
set_option maxRecDepth 100000 in
lemma tab2s1d3_eq : tab2s1d3 = (u213All ++ baseTab2.filter (fun x=>!u213All.any (fun y=>Nat.beq x.1 y.1))) := by rfl
lemma g2_1d3 : ∀ e∈tab2s1d3,HG 2 e := by
 rw [tab2s1d3_eq]
 exact joinGradesRaw u213AllGrade (fun e he=>baseGrd2 e (List.mem_of_mem_filter he))
def u212p0 : List (ℕ × ℕ):=[(20,4),(24,4),(33,4),(48,4),(68,4),(80,4),(129,4),(132,3),(136,4),(144,4),(160,4),(257,5),(513,4),(514,4),(516,3),(528,4),(544,4),(1025,4),(1026,4),(1032,3),(1056,3),(1536,4),(2049,4),(2050,5),(2052,5),(2056,4),(2064,4),(2560,4),(3072,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u212p0IB : u212p0.all (fun e=>tab2s1d3.any (fun x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u212p0IP : u212p0.all (fun e=>baseTab1.any (fun x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u212p0Ts : u212p0.all (gradeUpTs 2 tab2s1d3)=true:= by decide +kernel
lemma u212p0Grade : ∀ e∈u212p0.map (fun x=>(x.1,x.2+1)),HG 2 e :=
 aGU (by decide) (sG g2_1d3 u212p0IB) (sGU baseGrd1 u212p0IP) g2_1d3 u212p0Ts
def u212All : List (ℕ × ℕ):=(u212p0.map (fun x=>(x.1,x.2+1)))
lemma u212AllGrade : ∀ e∈u212All,HG 2 e:=u212p0Grade
def tab2s1d2 : List (ℕ × ℕ) := [(20,5),(24,5),(33,5),(48,5),(68,5),(80,5),(129,5),(132,4),(136,5),(144,5),(160,5),(257,6),(513,5),(514,5),(516,4),(528,5),(544,5),(1025,5),(1026,5),(1032,4),(1056,4),(1536,5),(2049,5),(2050,6),(2052,6),(2056,5),(2064,5),(2560,5),(3072,5),(84,4),(152,4),(161,4),(176,4),(560,4),(1538,4),(2072,4),(2561,4),(3073,4),(2048,8),(512,7),(1024,7),(2,7),(1,7),(8,7),(32,6),(128,6),(4,6),(16,7),(64,5),(256,6)]
set_option maxRecDepth 100000 in
lemma tab2s1d2_eq : tab2s1d2 = (u212All ++ tab2s1d3.filter (fun x=>!u212All.any (fun y=>Nat.beq x.1 y.1))) := by rfl
lemma g2_1d2 : ∀ e∈tab2s1d2,HG 2 e := by
 rw [tab2s1d2_eq]
 exact joinGradesRaw u212AllGrade (fun e he=>g2_1d3 e (List.mem_of_mem_filter he))
def u211p0 : List (ℕ × ℕ):=[(512,7),(1024,7),(8,7),(1,7),(32,6),(128,6),(4,6),(16,7),(64,5),(256,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u211p0IB : u211p0.all (fun e=>tab2s1d2.any (fun x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u211p0IP : u211p0.all (fun e=>baseTab1.any (fun x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u211p0Ts : u211p0.all (gradeUpTs 2 tab2s1d2)=true:= by decide +kernel
lemma u211p0Grade : ∀ e∈u211p0.map (fun x=>(x.1,x.2+1)),HG 2 e :=
 aGU (by decide) (sG g2_1d2 u211p0IB) (sGU baseGrd1 u211p0IP) g2_1d2 u211p0Ts
def u211All : List (ℕ × ℕ):=(u211p0.map (fun x=>(x.1,x.2+1)))
lemma u211AllGrade : ∀ e∈u211All,HG 2 e:=u211p0Grade
def tab2s1d1 : List (ℕ × ℕ) := [(512,8),(1024,8),(8,8),(1,8),(32,7),(128,7),(4,7),(16,8),(64,6),(256,7),(20,5),(24,5),(33,5),(48,5),(68,5),(80,5),(129,5),(132,4),(136,5),(144,5),(160,5),(257,6),(513,5),(514,5),(516,4),(528,5),(544,5),(1025,5),(1026,5),(1032,4),(1056,4),(1536,5),(2049,5),(2050,6),(2052,6),(2056,5),(2064,5),(2560,5),(3072,5),(84,4),(152,4),(161,4),(176,4),(560,4),(1538,4),(2072,4),(2561,4),(3073,4),(2048,8),(2,7)]
set_option maxRecDepth 100000 in
lemma tab2s1d1_eq : tab2s1d1 = (u211All ++ tab2s1d2.filter (fun x=>!u211All.any (fun y=>Nat.beq x.1 y.1))) := by rfl
lemma g2_1d1 : ∀ e∈tab2s1d1,HG 2 e := by
 rw [tab2s1d1_eq]
 exact joinGradesRaw u211AllGrade (fun e he=>g2_1d2 e (List.mem_of_mem_filter he))
def u221p0 : List (ℕ × ℕ):=[(2048,8),(2,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u221p0IB : u221p0.all (fun e=>tab2s1d1.any (fun x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u221p0IP : u221p0.all (fun e=>baseTab1.any (fun x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u221p0Ts : u221p0.all (gradeUpTs 2 tab2s1d1)=true:= by decide +kernel
lemma u221p0Grade : ∀ e∈u221p0.map (fun x=>(x.1,x.2+1)),HG 2 e :=
 aGU (by decide) (sG g2_1d1 u221p0IB) (sGU baseGrd1 u221p0IP) g2_1d1 u221p0Ts
def u221All : List (ℕ × ℕ):=(u221p0.map (fun x=>(x.1,x.2+1)))
lemma u221AllGrade : ∀ e∈u221All,HG 2 e:=u221p0Grade
def tab2s2d1 : List (ℕ × ℕ) := [(2048,9),(2,8),(512,8),(1024,8),(8,8),(1,8),(32,7),(128,7),(4,7),(16,8),(64,6),(256,7),(20,5),(24,5),(33,5),(48,5),(68,5),(80,5),(129,5),(132,4),(136,5),(144,5),(160,5),(257,6),(513,5),(514,5),(516,4),(528,5),(544,5),(1025,5),(1026,5),(1032,4),(1056,4),(1536,5),(2049,5),(2050,6),(2052,6),(2056,5),(2064,5),(2560,5),(3072,5),(84,4),(152,4),(161,4),(176,4),(560,4),(1538,4),(2072,4),(2561,4),(3073,4)]
set_option maxRecDepth 100000 in
lemma tab2s2d1_eq : tab2s2d1 = (u221All ++ tab2s1d1.filter (fun x=>!u221All.any (fun y=>Nat.beq x.1 y.1))) := by rfl
lemma g2_2d1 : ∀ e∈tab2s2d1,HG 2 e := by
 rw [tab2s2d1_eq]
 exact joinGradesRaw u221AllGrade (fun e he=>g2_1d1 e (List.mem_of_mem_filter he))
def tb2:=pr tab2s2d1 0
lemma theGrades2 : ∀ e∈tb2,HG 2 e:= by
 intro e he
 simp only [tb2,pr] at he
 exact g2_2d1 e (List.mem_of_mem_filter he)
lemma s3c0 : ∀ e∈cut0,HG 3 (gR 3 e):= by simp [cut0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f1p0Ts : f1p0.all (gradeTs 3 cut0)=true:= by decide +kernel
lemma s3f1p0 : ∀ e∈f1p0,HG 3 (gR 3 e):=aG f1p0Bd s3c0 s3f1p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f1p1Ts : f1p1.all (gradeTs 3 cut0)=true:= by decide +kernel
lemma s3f1p1 : ∀ e∈f1p1,HG 3 (gR 3 e):=aG f1p1Bd s3c0 s3f1p1Ts
lemma s3c1 : ∀ e∈cut1,HG 3 (gR 3 e):=jG (jG s3f1p0 (s3f1p1)) s3c0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f2p0Ts : f2p0.all (gradeTs 3 cut1)=true:= by decide +kernel
lemma s3f2p0 : ∀ e∈f2p0,HG 3 (gR 3 e):=aG f2p0Bd s3c1 s3f2p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f2p1Ts : f2p1.all (gradeTs 3 cut1)=true:= by decide +kernel
lemma s3f2p1 : ∀ e∈f2p1,HG 3 (gR 3 e):=aG f2p1Bd s3c1 s3f2p1Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f2p2Ts : f2p2.all (gradeTs 3 cut1)=true:= by decide +kernel
lemma s3f2p2 : ∀ e∈f2p2,HG 3 (gR 3 e):=aG f2p2Bd s3c1 s3f2p2Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f2p3Ts : f2p3.all (gradeTs 3 cut1)=true:= by decide +kernel
lemma s3f2p3 : ∀ e∈f2p3,HG 3 (gR 3 e):=aG f2p3Bd s3c1 s3f2p3Ts
lemma s3c2 : ∀ e∈cut2,HG 3 (gR 3 e):=jG (jG s3f2p0 (jG s3f2p1 (jG s3f2p2 (s3f2p3)))) s3c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f3p0Ts : f3p0.all (gradeTs 3 cut2)=true:= by decide +kernel
lemma s3f3p0 : ∀ e∈f3p0,HG 3 (gR 3 e):=aG f3p0Bd s3c2 s3f3p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f3p1Ts : f3p1.all (gradeTs 3 cut2)=true:= by decide +kernel
lemma s3f3p1 : ∀ e∈f3p1,HG 3 (gR 3 e):=aG f3p1Bd s3c2 s3f3p1Ts
lemma s3c3 : ∀ e∈cut3,HG 3 (gR 3 e):=jG (jG s3f3p0 (s3f3p1)) s3c2
def baseTab3:=cut3.map (gR 3)
lemma baseGrd3 : ∀ e∈baseTab3,HG 3 e:= by
 intro e he
 obtain ⟨v,hv,rfl⟩:=List.mem_map.mp he
 exact s3c3 v hv
def u313p0 : List (ℕ × ℕ):=[(84,2),(152,2),(161,2),(176,2),(560,2),(1538,2),(2072,2),(2561,2),(3073,2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u313p0IB : u313p0.all (fun e=>baseTab3.any (fun x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u313p0IP : u313p0.all (fun e=>tab2s2d1.any (fun x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u313p0Ts : u313p0.all (gradeUpTs 3 baseTab3)=true:= by decide +kernel
lemma u313p0Grade : ∀ e∈u313p0.map (fun x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG baseGrd3 u313p0IB) (sGU g2_2d1 u313p0IP) baseGrd3 u313p0Ts
def u313All : List (ℕ × ℕ):=(u313p0.map (fun x=>(x.1,x.2+1)))
lemma u313AllGrade : ∀ e∈u313All,HG 3 e:=u313p0Grade
def tab3s1d3 : List (ℕ × ℕ):=u313All ++ baseTab3.filter (fun x=>!u313All.any (fun y=>Nat.beq x.1 y.1))
lemma g3_1d3 : ∀ e∈tab3s1d3,HG 3 e :=
 joinGradesRaw u313AllGrade (fun e he=>baseGrd3 e (List.mem_of_mem_filter he))
def u312p0 : List (ℕ × ℕ):=[(20,3),(24,3),(33,3),(48,3),(68,3),(80,3),(129,3),(132,2),(136,3),(144,3),(160,3),(257,4),(513,3),(514,3),(516,2),(528,3),(544,3),(1025,3),(1026,3),(1032,2),(1056,2),(1536,3),(2049,3),(2050,4),(2052,4),(2056,3),(2064,3),(2560,3),(3072,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u312p0IB : u312p0.all (fun e=>tab3s1d3.any (fun x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u312p0IP : u312p0.all (fun e=>tab2s2d1.any (fun x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u312p0Ts : u312p0.all (gradeUpTs 3 tab3s1d3)=true:= by decide +kernel
lemma u312p0Grade : ∀ e∈u312p0.map (fun x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG g3_1d3 u312p0IB) (sGU g2_2d1 u312p0IP) g3_1d3 u312p0Ts
def u312All : List (ℕ × ℕ):=(u312p0.map (fun x=>(x.1,x.2+1)))
lemma u312AllGrade : ∀ e∈u312All,HG 3 e:=u312p0Grade
def tab3s1d2 : List (ℕ × ℕ):=u312All ++ tab3s1d3.filter (fun x=>!u312All.any (fun y=>Nat.beq x.1 y.1))
lemma g3_1d2 : ∀ e∈tab3s1d2,HG 3 e :=
 joinGradesRaw u312AllGrade (fun e he=>g3_1d3 e (List.mem_of_mem_filter he))
def u311p0 : List (ℕ × ℕ):=[(512,6),(1024,6),(1,6),(2,6),(4,5),(8,6),(16,6),(32,5),(64,4),(128,5),(256,5),(2048,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u311p0IB : u311p0.all (fun e=>tab3s1d2.any (fun x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u311p0IP : u311p0.all (fun e=>tab2s2d1.any (fun x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u311p0Ts : u311p0.all (gradeUpTs 3 tab3s1d2)=true:= by decide +kernel
lemma u311p0Grade : ∀ e∈u311p0.map (fun x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG g3_1d2 u311p0IB) (sGU g2_2d1 u311p0IP) g3_1d2 u311p0Ts
def u311All : List (ℕ × ℕ):=(u311p0.map (fun x=>(x.1,x.2+1)))
lemma u311AllGrade : ∀ e∈u311All,HG 3 e:=u311p0Grade
def tab3s1d1 : List (ℕ × ℕ):=u311All ++ tab3s1d2.filter (fun x=>!u311All.any (fun y=>Nat.beq x.1 y.1))
lemma g3_1d1 : ∀ e∈tab3s1d1,HG 3 e :=
 joinGradesRaw u311AllGrade (fun e he=>g3_1d2 e (List.mem_of_mem_filter he))
def u323p0 : List (ℕ × ℕ):=[(84,3),(152,3),(161,3),(176,3),(560,3),(1538,3),(2072,3),(2561,3),(3073,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u323p0IB : u323p0.all (fun e=>tab3s1d1.any (fun x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u323p0IP : u323p0.all (fun e=>tab2s2d1.any (fun x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u323p0Ts : u323p0.all (gradeUpTs 3 tab3s1d1)=true:= by decide +kernel
lemma u323p0Grade : ∀ e∈u323p0.map (fun x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG g3_1d1 u323p0IB) (sGU g2_2d1 u323p0IP) g3_1d1 u323p0Ts
def u323All : List (ℕ × ℕ):=(u323p0.map (fun x=>(x.1,x.2+1)))
lemma u323AllGrade : ∀ e∈u323All,HG 3 e:=u323p0Grade
def tab3s2d3 : List (ℕ × ℕ):=u323All ++ tab3s1d1.filter (fun x=>!u323All.any (fun y=>Nat.beq x.1 y.1))
lemma g3_2d3 : ∀ e∈tab3s2d3,HG 3 e :=
 joinGradesRaw u323AllGrade (fun e he=>g3_1d1 e (List.mem_of_mem_filter he))
def u322p0 : List (ℕ × ℕ):=[(20,4),(24,4),(33,4),(48,4),(68,4),(80,4),(129,4),(132,3),(136,4),(144,4),(160,4),(257,5),(513,4),(514,4),(516,3),(528,4),(544,4),(1025,4),(1026,4),(1032,3),(1056,3),(1536,4),(2049,4),(2050,5),(2052,5),(2056,4),(2064,4),(2560,4),(3072,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u322p0IB : u322p0.all (fun e=>tab3s2d3.any (fun x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u322p0IP : u322p0.all (fun e=>tab2s2d1.any (fun x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u322p0Ts : u322p0.all (gradeUpTs 3 tab3s2d3)=true:= by decide +kernel
lemma u322p0Grade : ∀ e∈u322p0.map (fun x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG g3_2d3 u322p0IB) (sGU g2_2d1 u322p0IP) g3_2d3 u322p0Ts
def u322All : List (ℕ × ℕ):=(u322p0.map (fun x=>(x.1,x.2+1)))
lemma u322AllGrade : ∀ e∈u322All,HG 3 e:=u322p0Grade
def tab3s2d2 : List (ℕ × ℕ):=u322All ++ tab3s2d3.filter (fun x=>!u322All.any (fun y=>Nat.beq x.1 y.1))
lemma g3_2d2 : ∀ e∈tab3s2d2,HG 3 e :=
 joinGradesRaw u322AllGrade (fun e he=>g3_2d3 e (List.mem_of_mem_filter he))
def u321p0 : List (ℕ × ℕ):=[(32,6),(128,6),(4,6),(16,7),(64,5),(256,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u321p0IB : u321p0.all (fun e=>tab3s2d2.any (fun x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u321p0IP : u321p0.all (fun e=>tab2s2d1.any (fun x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u321p0Ts : u321p0.all (gradeUpTs 3 tab3s2d2)=true:= by decide +kernel
lemma u321p0Grade : ∀ e∈u321p0.map (fun x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG g3_2d2 u321p0IB) (sGU g2_2d1 u321p0IP) g3_2d2 u321p0Ts
def u321All : List (ℕ × ℕ):=(u321p0.map (fun x=>(x.1,x.2+1)))
lemma u321AllGrade : ∀ e∈u321All,HG 3 e:=u321p0Grade
def tab3s2d1 : List (ℕ × ℕ):=u321All ++ tab3s2d2.filter (fun x=>!u321All.any (fun y=>Nat.beq x.1 y.1))
lemma g3_2d1 : ∀ e∈tab3s2d1,HG 3 e :=
 joinGradesRaw u321AllGrade (fun e he=>g3_2d2 e (List.mem_of_mem_filter he))
def u331p0 : List (ℕ × ℕ):=[(1024,7),(8,7),(1,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u331p0IB : u331p0.all (fun e=>tab3s2d1.any (fun x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u331p0IP : u331p0.all (fun e=>tab2s2d1.any (fun x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u331p0Ts : u331p0.all (gradeUpTs 3 tab3s2d1)=true:= by decide +kernel
lemma u331p0Grade : ∀ e∈u331p0.map (fun x=>(x.1,x.2+1)),HG 3 e :=
 aGU (by decide) (sG g3_2d1 u331p0IB) (sGU g2_2d1 u331p0IP) g3_2d1 u331p0Ts
def u331All : List (ℕ × ℕ):=(u331p0.map (fun x=>(x.1,x.2+1)))
lemma u331AllGrade : ∀ e∈u331All,HG 3 e:=u331p0Grade
def tab3s3d1 : List (ℕ × ℕ):=u331All ++ tab3s2d1.filter (fun x=>!u331All.any (fun y=>Nat.beq x.1 y.1))
lemma g3_3d1 : ∀ e∈tab3s3d1,HG 3 e :=
 joinGradesRaw u331AllGrade (fun e he=>g3_2d1 e (List.mem_of_mem_filter he))
def tb3:=pr tab3s3d1 0
lemma theGrades3 : ∀ e∈tb3,HG 3 e:= by
 intro e he
 simp only [tb3,pr] at he
 exact g3_3d1 e (List.mem_of_mem_filter he)
def f0P0 : List (ℕ × ℕ × ℕ):=[(0,0x1fffffffffff,1),(1,0x1fffffffffff,1),(2,0x1fffffffffff,1),(3,0x1fffffffffff,1),(4,0x1fffffffffff,1),(5,0x1fffffffffff,1),(6,0x1fffffffffff,1),(7,0x1fffffffffff,1),(8,0x1fffffffffff,1),(9,0x1fffffffffff,1),(10,0x1fffffffffff,1),(11,0x1fffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f0P0Ok : f0P0.all (okS cut3 0 11)=true:= by decide +kernel
def fl12All:=f0P0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iroot12 : Imp [] 0 12:=imp_run fl12All bn3 (by decide +kernel) (f0P0Ok)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0p0 : chk [] (pr cut3 0) 0 12 0 0x1faf1e1cfafb 0=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0p1 : chk [] (pr cut3 0) 0 12 0 0x210000 0=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0p2 : chk [] (pr cut3 0) 0 12 0 0x20400004 0=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0p3 : chk [] (pr cut3 0) 0 12 0 0x81800000 0=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0p4 : chk [] (pr cut3 0) 0 12 0 0x40020500 0=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0p5 : chk [] (pr cut3 0) 0 12 0 0x5000000000 1=false:= by decide +kernel
def fl0M : List (ℕ × ℕ):=[(0x1faf1e1cfafb,0),(0x210000,0),(0x20400004,0),(0x81800000,0),(0x40020500,0),(0x5000000000,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0cov : mFull fl0M=true:= by decide +kernel
lemma fl0chk : ∀ p∈fl0M,chk [] (pr cut3 0) 0 12 0 p.1 p.2=false:= by
 intro p hp
 simp only [fl0M,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 rcases hp with h | h | h | h | h | h
 . subst h;exact fl0p0
 . subst h;exact fl0p1
 . subst h;exact fl0p2
 . subst h;exact fl0p3
 . subst h;exact fl0p4
 . subst h;exact fl0p5
lemma fl0Inv {S : Finset ℕ} (sw : (S : Set ℕ)⊆WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 12 0 S) : False :=
 imp_of_live (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=13) (Or.inl rfl) (by decide +kernel) (by decide)
  (fun e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (fun x hx=>Or.inl (sw hx)) hl iroot12
  (Or.inr ⟨fl0M,fl0cov,fl0chk⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl1p0 : BS.chk [] tb1 0 12 1 0x1fffffffffff 1=false:= by decide +kernel
def fl1M : List (ℕ × ℕ):=[(0x1fffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl1cov : mFull fl1M=true:= by decide +kernel
lemma fl1chk : ∀ p∈fl1M,BS.chk [] tb1 0 12 1 p.1 p.2=false:= by
 intro p hp
 simp only [fl1M,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact fl1p0
lemma fl1Inv {S : Finset ℕ} (sw : (S : Set ℕ)⊆WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 12 1 S) : False :=
 BS.rMin (Q:=tb1) (Z:=0) (L:=13) (by decide +kernel) (by decide) (by decide)
  theGrades1 sw hl iroot12 fl1M fl1cov fl1chk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl2p0 : BS.chk [] tb2 0 12 2 0x1fffffffffff 1=false:= by decide +kernel
def fl2M : List (ℕ × ℕ):=[(0x1fffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl2cov : mFull fl2M=true:= by decide +kernel
lemma fl2chk : ∀ p∈fl2M,BS.chk [] tb2 0 12 2 p.1 p.2=false:= by
 intro p hp
 simp only [fl2M,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact fl2p0
lemma fl2Inv {S : Finset ℕ} (sw : (S : Set ℕ)⊆WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 12 2 S) : False :=
 BS.rMin (Q:=tb2) (Z:=0) (L:=13) (by decide +kernel) (by decide) (by decide)
  theGrades2 sw hl iroot12 fl2M fl2cov fl2chk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl3p0 : BS.chk [] tb3 0 12 3 0x1fffffffffff 1=false:= by decide +kernel
def fl3M : List (ℕ × ℕ):=[(0x1fffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl3cov : mFull fl3M=true:= by decide +kernel
lemma fl3chk : ∀ p∈fl3M,BS.chk [] tb3 0 12 3 p.1 p.2=false:= by
 intro p hp
 simp only [fl3M,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact fl3p0
lemma fl3Inv {S : Finset ℕ} (sw : (S : Set ℕ)⊆WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 12 3 S) : False :=
 BS.rMin (Q:=tb3) (Z:=0) (L:=13) (by decide +kernel) (by decide) (by decide)
  theGrades3 sw hl iroot12 fl3M fl3cov fl3chk
def fHP0 : List (ℕ × ℕ × ℕ):=[(4,0x1fffffffffff,1),(5,0x1fffffffffff,1),(6,0x1fffffffffff,1),(7,0x1fffffffffff,1),(8,0x1fffffffffff,1),(9,0x1fffffffffff,1),(10,0x1fffffffffff,1),(11,0x1fffffffffff,1),(12,0x1fffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fHP0Ok : fHP0.all (okS cut3 0 12)=true:= by decide +kernel
def flHiAll:=fHP0
lemma flHiOk : flHiAll.all (okS cut3 0 12)=true:=fHP0Ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma flHiCov : (List.range 9).all (fun d=>mFull (selT flHiAll (d+4)))=true:= by decide +kernel
lemma flHiInv {t : ℕ} (ht4 : 4 ≤ t) (ht13 : t < 13) {S : Finset ℕ} (sw : (S : Set ℕ)⊆WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 12 t S) : False:= by
 have hcov : mFull (selT flHiAll t)=true:= by
  have:=List.all_eq_true.1 flHiCov (t - 4) (List.mem_range.2 (by omega))
  rwa [Nat.sub_add_cancel ht4] at this
 refine imp_of_live (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=13) (Or.inl rfl) (by decide +kernel) (by decide)
  (fun e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (fun x hx=>Or.inl (sw hx)) hl iroot12
  (Or.inr ⟨selT flHiAll t,hcov,fun p hq=>?_⟩)
 simp only [selT,List.mem_map,List.mem_filter] at hq
 obtain ⟨q,⟨hq1,hq2⟩,rfl⟩:=hq
 have h1:=List.all_eq_true.1 flHiOk q hq1
 have h2 : q.1=t:=Nat.eq_of_beq_eq_true hq2
 simp only [okS,Bool.not_eq_true'] at h1
 rw [← h2];exact h1
lemma iroot : Imp [] 0 13:=imp13_bs iroot12 fl0Inv fl1Inv fl2Inv fl3Inv flHiInv
namespace BS
def rG1 : ℕ:=pL (tb1.map fun _=>16)
noncomputable def nP1 (p : Runner) (k t z : ℕ) (v : List W) : Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (fun y=>mv p (lz 0) (mz 0) rG1 k t z v y))
  true (Nat.ble v.length 1)
noncomputable def nF1 (p q : Runner) (k t z : ℕ) (v : List W) : Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (fun y =>
   Bool.rec (motive:=fun _=>Bool) (mv p (lz 0) (mz 0) rG1 k t z v y) true
    (nodeO (max0 v) (q (Nat.sub k 1) t) (pos t) (lz 0) (mz 0) rG1 (Nat.sub (Nat.sub k t) y) v.length z v pairsS)))
  true (Nat.ble v.length 1)
noncomputable def B1p13f13 : Runner:=look (lz 0) (mz 0) rG1 13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_0 : B1p13f13 11 1 (0x252a56b595654a52919cab6b5655aceb28d6b59ca92acab29d271a52709ce71) [cw58,cw59,cw60,cw61,cw62,cw63,cw64]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_1 : B1p13f13 11 1 (0x252ad29595655a56b1a4a96b5654a4e928d6b59ca92acab29d271a52709ce52) [cw65,cw59,cw66,cw61,cw62,cw63,cw64]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_2 : B1p13f13 11 1 (0x252ad2b38ce55ad6b19cab6b5255ace928ce7394692acab29d2719527094e72) [cw65,cw59,cw60,cw61,cw67,cw62,cw63,cw64]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_3 : B1p13f13 11 1 (0x252ad6b495255ad6b1a4ab6b5655aceb28d2949ca92acab29d2719d2709ce72) [cw65,cw59,cw60,cw61,cw67,cw63,cw64]=false:= by
 decide +kernel
noncomputable def B1f13f12 : Runner:=look1 (lz 0) (mz 0) rG1 13 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_4 : B1f13f12 11 1 (0x2529ce739ce34a4e72a4e75a52549ce9295673a4e539ce719d232a52319ca52) [cw65,cw59,cw60,cw68,cw61,cw62,cw63,cw64]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_5 : B1f13f12 11 1 (0x252a4e738d274a529194ab4b4e73ad27394e949ca939c6b39d2729ca718ce71) [cw65,cw59,cw60,cw61,cw62,cw69,cw63,cw64]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_6 : B1f13f12 11 1 (0x252ad6b595635ad6b1a4ab6b5655aceb2856b59ca51acab28ca71a52709ce72) [cw65,cw59,cw60,cw70,cw61,cw62,cw63,cw64]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_7 : B1f13f12 11 1 (0x2539ce7394e34aceb294e95ace559d273952749ca539ce719d2329d2718ca72) [cw65,cw59,cw60,cw61,cw62,cw71,cw63,cw64]=false:= by
 decide +kernel
noncomputable def B1f13f10 : Runner:=look1 (lz 0) (mz 0) rG1 13 10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_8 : B1f13f10 9 1 (0x2719ce738ce759d67294e76a4e739ca7194e7394673ace7394e72952318ce32) [cw65,cw59,cw72,cw70,cw73,cw64]=false:= by
 decide +kernel
noncomputable def B1f13f11 : Runner:=look1 (lz 0) (mz 0) rG1 13 11
noncomputable def b1cuts0 : Runner:=(cutAt B1f13f10 9 1 (0x2719ce738ce759d67294e76a4e739ca7194e7394673ace7394e72952318ce32) [cw65,cw59,cw72,cw70,cw73,cw64])
lemma b1cuts0_eq : b1cuts0=B1f13f10:= by
 simp only [b1cuts0,cutAt_eq L1_8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_9 : B1f13f11 10 1 (0x2729ce9494e75a567294e96a4e74a4e72952939ca73ace7394e729d2318ce52) [cw65,cw59,cw60,cw70,cw62,cw73,cw64]=false:= by
 change nF1 B1p13f13 B1f13f10 10 1 (0x2729ce9494e75a567294e96a4e74a4e72952939ca73ace7394e729d2318ce52) [cw65,cw59,cw60,cw70,cw62,cw73,cw64]=false
 rewrite [← b1cuts0_eq]
 decide +kernel
noncomputable def b1cuts1 : Runner:=(cutAt B1f13f11 10 1 (0x2729ce9494e75a567294e96a4e74a4e72952939ca73ace7394e729d2318ce52) [cw65,cw59,cw60,cw70,cw62,cw73,cw64])
lemma b1cuts1_eq : b1cuts1=B1f13f11:= by
 simp only [b1cuts1,cutAt_eq L1_9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_10 : B1f13f12 11 1 (0x2729ce9494e75a567294e96a4e74a4e72952939ca93ace739d2729d2318ce52) [cw65,cw59,cw60,cw61,cw62,cw73,cw63,cw64]=false:= by
 change nF1 B1p13f13 B1f13f11 11 1 (0x2729ce9494e75a567294e96a4e74a4e72952939ca93ace739d2729d2318ce52) [cw65,cw59,cw60,cw61,cw62,cw73,cw63,cw64]=false
 rewrite [← b1cuts1_eq]
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_11 : B1f13f12 11 1 (0x273ad6b59d655ad6b1a4eb6b5675aceb38d6b59ce72aceb28ce71a52719ce72) [cw65,cw59,cw60,cw70,cw61,cw62,cw64]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_12 : B1p13f13 10 1 (0x251a4e75952559d691a4a76ad6539ca718d6b49ca72aca9294e71a52509ce32) [cw65,cw59,cw66,cw60,cw70,cw62,cw64]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_13 : B1p13f13 10 1 (0x252ad29595655a56b1a4a96b5654a4e928d6b59ca72acab294e71a52709ce52) [cw65,cw59,cw66,cw70,cw62,cw64]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_14 : B1p13f13 10 1 (0x252ad2b38ce55ad6b19cab6b5255ace928ce7394672acab294e719527094e72) [cw65,cw59,cw60,cw70,cw67,cw62,cw64]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_15 : B1p13f13 10 1 (0x252ad6b495255ad6b1a4ab6b5655aceb28d2949ca72acab294e719d2709ce72) [cw65,cw59,cw60,cw70,cw67,cw64]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_16 : B1p13f13 10 1 (0x2539d2739ce34aceb2a4e95ad2559d2b38d675a4e329ce718ca32a52719ca72) [cw65,cw59,cw60,cw70,cw74,cw62,cw64]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_17 : B1p13f13 10 1 (0x273ad69495655ad6b2a4eb5b5674ad2b38d2b5a4e52a4ab38ca72a4e719ce72) [cw59,cw60,cw70,cw75,cw62,cw64]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_18 : B1f13f11 10 1 (0x2529ce739ce34a4e72a4e75a52549ce9295673a4e339ce7194e32a52319ca52) [cw65,cw59,cw60,cw68,cw70,cw62,cw64]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_19 : B1f13f11 10 1 (0x271a4e738ce759d6929ce76ad2739ca7194e7394673ace9394e729525194e32) [cw65,cw59,cw72,cw60,cw70,cw62,cw64]=false:= by
 decide +kernel
noncomputable def b1cuts2 : Runner:=(cutAt (cutAt (cutAt (cutAt (cutAt (cutAt B1p13f13 10 1 (0x251a4e75952559d691a4a76ad6539ca718d6b49ca72aca9294e71a52509ce32) [cw65,cw59,cw66,cw60,cw70,cw62,cw64]) 10 1 (0x252ad29595655a56b1a4a96b5654a4e928d6b59ca72acab294e71a52709ce52) [cw65,cw59,cw66,cw70,cw62,cw64]) 10 1 (0x252ad2b38ce55ad6b19cab6b5255ace928ce7394672acab294e719527094e72) [cw65,cw59,cw60,cw70,cw67,cw62,cw64]) 10 1 (0x252ad6b495255ad6b1a4ab6b5655aceb28d2949ca72acab294e719d2709ce72) [cw65,cw59,cw60,cw70,cw67,cw64]) 10 1 (0x2539d2739ce34aceb2a4e95ad2559d2b38d675a4e329ce718ca32a52719ca72) [cw65,cw59,cw60,cw70,cw74,cw62,cw64]) 10 1 (0x273ad69495655ad6b2a4eb5b5674ad2b38d2b5a4e52a4ab38ca72a4e719ce72) [cw59,cw60,cw70,cw75,cw62,cw64])
lemma b1cuts2_eq : b1cuts2=B1p13f13:= by
 simp only [b1cuts2,cutAt_eq L1_12,cutAt_eq L1_13,cutAt_eq L1_14,cutAt_eq L1_15,cutAt_eq L1_16,cutAt_eq L1_17]
noncomputable def b1cuts3 : Runner:=(cutAt (cutAt B1f13f11 10 1 (0x2529ce739ce34a4e72a4e75a52549ce9295673a4e339ce7194e32a52319ca52) [cw65,cw59,cw60,cw68,cw70,cw62,cw64]) 10 1 (0x271a4e738ce759d6929ce76ad2739ca7194e7394673ace9394e729525194e32) [cw65,cw59,cw72,cw60,cw70,cw62,cw64])
lemma b1cuts3_eq : b1cuts3=B1f13f11:= by
 simp only [b1cuts3,cutAt_eq L1_18,cutAt_eq L1_19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_20 : B1f13f12 11 1 (0x273ad6b59d675ad6b2a4eb6b5675ad2b3956b5a4e73aceb394e72a52719ce72) [cw65,cw59,cw60,cw70,cw62,cw64]=false:= by
 change nF1 B1p13f13 B1f13f11 11 1 (0x273ad6b59d675ad6b2a4eb6b5675ad2b3956b5a4e73aceb394e72a52719ce72) [cw65,cw59,cw60,cw70,cw62,cw64]=false
 rewrite [← b1cuts2_eq,← b1cuts3_eq]
 decide +kernel
noncomputable def B1f13f13 : Runner:=look1 (lz 0) (mz 0) rG1 13 13
noncomputable def b1cuts4 : Runner:=(cutAt (cutAt (cutAt (cutAt B1p13f13 11 1 (0x252a56b595654a52919cab6b5655aceb28d6b59ca92acab29d271a52709ce71) [cw58,cw59,cw60,cw61,cw62,cw63,cw64]) 11 1 (0x252ad29595655a56b1a4a96b5654a4e928d6b59ca92acab29d271a52709ce52) [cw65,cw59,cw66,cw61,cw62,cw63,cw64]) 11 1 (0x252ad2b38ce55ad6b19cab6b5255ace928ce7394692acab29d2719527094e72) [cw65,cw59,cw60,cw61,cw67,cw62,cw63,cw64]) 11 1 (0x252ad6b495255ad6b1a4ab6b5655aceb28d2949ca92acab29d2719d2709ce72) [cw65,cw59,cw60,cw61,cw67,cw63,cw64])
lemma b1cuts4_eq : b1cuts4=B1p13f13:= by
 simp only [b1cuts4,cutAt_eq L1_0,cutAt_eq L1_1,cutAt_eq L1_2,cutAt_eq L1_3]
noncomputable def b1cuts5 : Runner:=(cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt B1f13f12 11 1 (0x2729ce9494e75a567294e96a4e74a4e72952939ca93ace739d2729d2318ce52) [cw65,cw59,cw60,cw61,cw62,cw73,cw63,cw64]) 11 1 (0x273ad6b59d655ad6b1a4eb6b5675aceb38d6b59ce72aceb28ce71a52719ce72) [cw65,cw59,cw60,cw70,cw61,cw62,cw64]) 11 1 (0x273ad6b59d675ad6b2a4eb6b5675ad2b3956b5a4e73aceb394e72a52719ce72) [cw65,cw59,cw60,cw70,cw62,cw64]) 11 1 (0x2529ce739ce34a4e72a4e75a52549ce9295673a4e539ce719d232a52319ca52) [cw65,cw59,cw60,cw68,cw61,cw62,cw63,cw64]) 11 1 (0x252a4e738d274a529194ab4b4e73ad27394e949ca939c6b39d2729ca718ce71) [cw65,cw59,cw60,cw61,cw62,cw69,cw63,cw64]) 11 1 (0x252ad6b595635ad6b1a4ab6b5655aceb2856b59ca51acab28ca71a52709ce72) [cw65,cw59,cw60,cw70,cw61,cw62,cw63,cw64]) 11 1 (0x2539ce7394e34aceb294e95ace559d273952749ca539ce719d2329d2718ca72) [cw65,cw59,cw60,cw61,cw62,cw71,cw63,cw64])
lemma b1cuts5_eq : b1cuts5=B1f13f12:= by
 simp only [b1cuts5,cutAt_eq L1_10,cutAt_eq L1_11,cutAt_eq L1_20,cutAt_eq L1_4,cutAt_eq L1_5,cutAt_eq L1_6,cutAt_eq L1_7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_21 : B1f13f13 12 1 (0x273ad6b59d675ad6b2a4eb6b5675ad2b3956b5a4e93aceb39d272a52719ce72) [cw65,cw59,cw60,cw61,cw62,cw63,cw64]=false:= by
 change nF1 B1p13f13 B1f13f12 12 1 (0x273ad6b59d675ad6b2a4eb6b5675ad2b3956b5a4e93aceb39d272a52719ce72) [cw65,cw59,cw60,cw61,cw62,cw63,cw64]=false
 rewrite [← b1cuts4_eq,← b1cuts5_eq]
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_22 : B1p13f13 11 1 (0x254a4e94a5233ad2b3a5274a4e55a56b485695ad231a529384653a52729c672) [cw65,cw76,cw59,cw60,cw70,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_23 : B1p13f13 11 1 (0x273a567395654a52929ceb4b5693ad6b48ceb5ad2529cab48ca73a4a729ce71) [cw65,cw59,cw60,cw70,cw75,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_24 : B1p13f13 11 1 (0x2749d273a4e34aceb3a5295ad2759d6b48d675ad2329d2728ca33a52729ca72) [cw65,cw59,cw60,cw70,cw61,cw74,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_25 : B1p13f13 11 1 (0x2939d295a4e55a5673a5296a5694a52938d6b3ad252ad2748ca73a52329ce52) [cw65,cw59,cw60,cw70,cw61,cw62,cw77,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_26 : B1p13f13 11 1 (0x294aceb49d255ad6b3952b6b4e95ad6748d294a4e52ad2b48ca739d2728ce72) [cw65,cw59,cw60,cw70,cw61,cw62,cw63,cw78]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_27 : B1p13f13 11 1 (0x294ad6949d655ad6b3a52b5b5694ad6b48d2b5ad252a4eb48ca73a4e729ce72) [cw59,cw60,cw70,cw75,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_28 : B1p13f13 11 1 (0x294ad6949d675ad6b3a52b5b5694ad6b4952b5ad273a4eb494e73a4e729ce72) [cw59,cw60,cw75,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_29 : B1f13f12 11 1 (0x2529ce749d2739ce7194a75ad6939ce72952b4ad273a4e9494e73a4e529ce30) [cw79,cw65,cw59,cw60,cw70,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_30 : B1f13f12 11 1 (0x2529ce74a4e539d293a5274a4e539ce7295694ad253a527394e53a52529c632) [cw65,cw80,cw59,cw60,cw70,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_31 : B1f13f12 11 1 (0x2529d29394e739ce7194ab5b5294ad69494e739ca73a4eb494e7394e7294e70) [cw81,cw65,cw59,cw60,cw70,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_32 : B1f13f12 11 1 (0x2539d27394e33a4e929ce94ad2739d6b494e75ad2339ca7294e33a4a729ca71) [cw65,cw59,cw82,cw60,cw70,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_33 : B1f13f12 11 1 (0x253a4e949d233ad2b3a4e74a4e55a56b38d695ace31a4e9394653a52719c672) [cw65,cw83,cw59,cw60,cw70,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_34 : B1f13f12 11 1 (0x254a4e9394e53ad2b39d274a4e55a569494e739ca53a529394e539527294672) [cw65,cw84,cw59,cw60,cw70,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_35 : B1f13f12 11 1 (0x2729d27394e749d2729ce94a5693a529394eb3ad2739ca7494e73a4a329ce51) [cw65,cw59,cw60,cw85,cw70,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_36 : B1f13f12 11 1 (0x272a4e759d2359d693a4e76ad6739ce728d6b4ace31ace9494673a52519ce32) [cw65,cw59,cw86,cw60,cw70,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_37 : B1f13f12 11 1 (0x2739ce73a4e34a4e73a5275a52749d29395673ad2339d27294e33a52329ca52) [cw65,cw59,cw60,cw68,cw70,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_38 : B1f13f12 11 1 (0x292a4e7394e759d6939d276ad2939ce7294e739ca73ad29494e739525294e32) [cw65,cw59,cw72,cw60,cw70,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_39 : B1f13f12 11 1 (0x294ad2b394e55ad6b29d2b6b5295ad29484e739ca72ad2b384e729527294e72) [cw65,cw59,cw60,cw87,cw70,cw61,cw62,cw63]=false:= by
 decide +kernel
noncomputable def b1cuts6 : Runner:=(cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt B1p13f13 11 1 (0x254a4e94a5233ad2b3a5274a4e55a56b485695ad231a529384653a52729c672) [cw65,cw76,cw59,cw60,cw70,cw61,cw62,cw63]) 11 1 (0x273a567395654a52929ceb4b5693ad6b48ceb5ad2529cab48ca73a4a729ce71) [cw65,cw59,cw60,cw70,cw75,cw61,cw62,cw63]) 11 1 (0x2749d273a4e34aceb3a5295ad2759d6b48d675ad2329d2728ca33a52729ca72) [cw65,cw59,cw60,cw70,cw61,cw74,cw62,cw63]) 11 1 (0x2939d295a4e55a5673a5296a5694a52938d6b3ad252ad2748ca73a52329ce52) [cw65,cw59,cw60,cw70,cw61,cw62,cw77,cw63]) 11 1 (0x294aceb49d255ad6b3952b6b4e95ad6748d294a4e52ad2b48ca739d2728ce72) [cw65,cw59,cw60,cw70,cw61,cw62,cw63,cw78]) 11 1 (0x294ad6949d655ad6b3a52b5b5694ad6b48d2b5ad252a4eb48ca73a4e729ce72) [cw59,cw60,cw70,cw75,cw61,cw62,cw63]) 11 1 (0x294ad6949d675ad6b3a52b5b5694ad6b4952b5ad273a4eb494e73a4e729ce72) [cw59,cw60,cw75,cw61,cw62,cw63])
lemma b1cuts6_eq : b1cuts6=B1p13f13:= by
 simp only [b1cuts6,cutAt_eq L1_22,cutAt_eq L1_23,cutAt_eq L1_24,cutAt_eq L1_25,cutAt_eq L1_26,cutAt_eq L1_27,cutAt_eq L1_28]
noncomputable def b1cuts7 : Runner:=(cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt B1f13f12 11 1 (0x2529ce749d2739ce7194a75ad6939ce72952b4ad273a4e9494e73a4e529ce30) [cw79,cw65,cw59,cw60,cw70,cw61,cw62,cw63]) 11 1 (0x2529ce74a4e539d293a5274a4e539ce7295694ad253a527394e53a52529c632) [cw65,cw80,cw59,cw60,cw70,cw61,cw62,cw63]) 11 1 (0x2529d29394e739ce7194ab5b5294ad69494e739ca73a4eb494e7394e7294e70) [cw81,cw65,cw59,cw60,cw70,cw61,cw62,cw63]) 11 1 (0x2539d27394e33a4e929ce94ad2739d6b494e75ad2339ca7294e33a4a729ca71) [cw65,cw59,cw82,cw60,cw70,cw61,cw62,cw63]) 11 1 (0x253a4e949d233ad2b3a4e74a4e55a56b38d695ace31a4e9394653a52719c672) [cw65,cw83,cw59,cw60,cw70,cw61,cw62,cw63]) 11 1 (0x254a4e9394e53ad2b39d274a4e55a569494e739ca53a529394e539527294672) [cw65,cw84,cw59,cw60,cw70,cw61,cw62,cw63]) 11 1 (0x2729d27394e749d2729ce94a5693a529394eb3ad2739ca7494e73a4a329ce51) [cw65,cw59,cw60,cw85,cw70,cw61,cw62,cw63]) 11 1 (0x272a4e759d2359d693a4e76ad6739ce728d6b4ace31ace9494673a52519ce32) [cw65,cw59,cw86,cw60,cw70,cw61,cw62,cw63]) 11 1 (0x2739ce73a4e34a4e73a5275a52749d29395673ad2339d27294e33a52329ca52) [cw65,cw59,cw60,cw68,cw70,cw61,cw62,cw63]) 11 1 (0x292a4e7394e759d6939d276ad2939ce7294e739ca73ad29494e739525294e32) [cw65,cw59,cw72,cw60,cw70,cw61,cw62,cw63]) 11 1 (0x294ad2b394e55ad6b29d2b6b5295ad29484e739ca72ad2b384e729527294e72) [cw65,cw59,cw60,cw87,cw70,cw61,cw62,cw63])
lemma b1cuts7_eq : b1cuts7=B1f13f12:= by
 simp only [b1cuts7,cutAt_eq L1_29,cutAt_eq L1_30,cutAt_eq L1_31,cutAt_eq L1_32,cutAt_eq L1_33,cutAt_eq L1_34,cutAt_eq L1_35,cutAt_eq L1_36,cutAt_eq L1_37,cutAt_eq L1_38,cutAt_eq L1_39]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_40 : B1f13f13 12 1 (0x294ad6b5a5675ad6b3a52b6b5695ad6b4956b5ad273ad2b494e73a52729ce72) [cw65,cw59,cw60,cw70,cw61,cw62,cw63]=false:= by
 change nF1 B1p13f13 B1f13f12 12 1 (0x294ad6b5a5675ad6b3a52b6b5695ad6b4956b5ad273ad2b494e73a52729ce72) [cw65,cw59,cw60,cw70,cw61,cw62,cw63]=false
 rewrite [← b1cuts6_eq,← b1cuts7_eq]
 decide +kernel
noncomputable def b1cuts8 : Runner:=(cutAt (cutAt B1f13f13 12 1 (0x273ad6b59d675ad6b2a4eb6b5675ad2b3956b5a4e93aceb39d272a52719ce72) [cw65,cw59,cw60,cw61,cw62,cw63,cw64]) 12 1 (0x294ad6b5a5675ad6b3a52b6b5695ad6b4956b5ad273ad2b494e73a52729ce72) [cw65,cw59,cw60,cw70,cw61,cw62,cw63])
lemma b1cuts8_eq : b1cuts8=B1f13f13:= by
 simp only [b1cuts8,cutAt_eq L1_21,cutAt_eq L1_40]
noncomputable def b1c0run (H ph : ℕ) : Bool:=rC0 B1p13f13 b1cuts8 [] tb1 0 13 1 H ph
lemma b1c0run_eq (H ph : ℕ) : b1c0run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c0run
 rewrite [b1cuts8_eq]
 exact rootCached_self [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_41 : B1p13f13 11 1 (0x29394a949ca75a56548d2969ca94a56539d292ace73ad255a4e749d21284e52) [cw65,cw59,cw60,cw61,cw62,cw88,cw73,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_42 : B1p13f13 11 1 (0x2b494a94a4a95a56538d6969cab4a525495292a52b4ad654956739d21384e52) [cw65,cw59,cw60,cw89,cw61,cw62,cw73,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_43 : B1f13f12 11 1 (0x2738ca52946739ce538d2749ca9295674a4a53ad2759ce33a56349ca338ca51) [cw65,cw59,cw82,cw60,cw61,cw62,cw73,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_44 : B1f13f12 11 1 (0x273946739ca73a527495254946749d6739d273ace73a5254a4e549d2328c652) [cw65,cw83,cw59,cw60,cw61,cw62,cw73,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_45 : B1f13f12 11 1 (0x29394e5294e749d2528d294a4eb2a4e749ca939d2b39ce739d6729ca338ce51) [cw65,cw59,cw60,cw61,cw90,cw62,cw73,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_46 : B1f13f11 10 1 (0x2929ce7394e759d67395276a4e939ce7294e739ca73ad27494e73952328ce32) [cw65,cw59,cw72,cw70,cw61,cw73,cw63]=false:= by
 decide +kernel
noncomputable def b1cuts9 : Runner:=(cutAt B1f13f11 10 1 (0x2929ce7394e759d67395276a4e939ce7294e739ca73ad27494e73952328ce32) [cw65,cw59,cw72,cw70,cw61,cw73,cw63])
lemma b1cuts9_eq : b1cuts9=B1f13f11:= by
 simp only [b1cuts9,cutAt_eq L1_46]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_47 : B1f13f12 11 1 (0x2939ce949ce75a567395296a4e94a527395293a4e73ad27494e739d2328ce52) [cw65,cw59,cw60,cw70,cw61,cw62,cw73,cw63]=false:= by
 change nF1 B1p13f13 B1f13f11 11 1 (0x2939ce949ce75a567395296a4e94a527395293a4e73ad27494e739d2328ce52) [cw65,cw59,cw60,cw70,cw61,cw62,cw73,cw63]=false
 rewrite [← b1cuts9_eq]
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_48 : B1f13f12 11 1 (0x2948ca52a4674a4e72956759ca9494e749d2539d2739d6339d6329d2338ca52) [cw65,cw59,cw60,cw61,cw91,cw62,cw73,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_49 : B1f13f12 11 1 (0x2b39ce739ceb59d67495676a4eb39d273a4e73a4eb5ad675a5674952338ce32) [cw65,cw59,cw72,cw61,cw73,cw63]=false:= by
 decide +kernel
noncomputable def b1cuts10 : Runner:=(cutAt (cutAt B1p13f13 11 1 (0x29394a949ca75a56548d2969ca94a56539d292ace73ad255a4e749d21284e52) [cw65,cw59,cw60,cw61,cw62,cw88,cw73,cw63]) 11 1 (0x2b494a94a4a95a56538d6969cab4a525495292a52b4ad654956739d21384e52) [cw65,cw59,cw60,cw89,cw61,cw62,cw73,cw63])
lemma b1cuts10_eq : b1cuts10=B1p13f13:= by
 simp only [b1cuts10,cutAt_eq L1_41,cutAt_eq L1_42]
noncomputable def b1cuts11 : Runner:=(cutAt (cutAt (cutAt (cutAt (cutAt (cutAt B1f13f12 11 1 (0x2738ca52946739ce538d2749ca9295674a4a53ad2759ce33a56349ca338ca51) [cw65,cw59,cw82,cw60,cw61,cw62,cw73,cw63]) 11 1 (0x273946739ca73a527495254946749d6739d273ace73a5254a4e549d2328c652) [cw65,cw83,cw59,cw60,cw61,cw62,cw73,cw63]) 11 1 (0x29394e5294e749d2528d294a4eb2a4e749ca939d2b39ce739d6729ca338ce51) [cw65,cw59,cw60,cw61,cw90,cw62,cw73,cw63]) 11 1 (0x2939ce949ce75a567395296a4e94a527395293a4e73ad27494e739d2328ce52) [cw65,cw59,cw60,cw70,cw61,cw62,cw73,cw63]) 11 1 (0x2948ca52a4674a4e72956759ca9494e749d2539d2739d6339d6329d2338ca52) [cw65,cw59,cw60,cw61,cw91,cw62,cw73,cw63]) 11 1 (0x2b39ce739ceb59d67495676a4eb39d273a4e73a4eb5ad675a5674952338ce32) [cw65,cw59,cw72,cw61,cw73,cw63])
lemma b1cuts11_eq : b1cuts11=B1f13f12:= by
 simp only [b1cuts11,cutAt_eq L1_43,cutAt_eq L1_44,cutAt_eq L1_45,cutAt_eq L1_47,cutAt_eq L1_48,cutAt_eq L1_49]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_50 : B1f13f13 12 1 (0x2b49ce94a4eb5a567495696a4eb4a5674a5293ad2b5ad675a56749d2338ce52) [cw65,cw59,cw60,cw61,cw62,cw73,cw63]=false:= by
 change nF1 B1p13f13 B1f13f12 12 1 (0x2b49ce94a4eb5a567495696a4eb4a5674a5293ad2b5ad675a56749d2338ce52) [cw65,cw59,cw60,cw61,cw62,cw73,cw63]=false
 rewrite [← b1cuts10_eq,← b1cuts11_eq]
 decide +kernel
noncomputable def b1cuts12 : Runner:=(cutAt B1f13f13 12 1 (0x2b49ce94a4eb5a567495696a4eb4a5674a5293ad2b5ad675a56749d2338ce52) [cw65,cw59,cw60,cw61,cw62,cw73,cw63])
lemma b1cuts12_eq : b1cuts12=B1f13f13:= by
 simp only [b1cuts12,cutAt_eq L1_50]
noncomputable def b1c1run (H ph : ℕ) : Bool:=rC0 B1p13f13 b1cuts12 [] tb1 0 13 1 H ph
lemma b1c1run_eq (H ph : ℕ) : b1c1run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c1run
 rewrite [b1cuts12_eq]
 exact rootCached_self [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_51 : B1f13f12 11 1 (0x273aceb39ce75ad6b494eb6b4e75ada7394e73a4e73aceb5a4e74952718ce72) [cw65,cw59,cw60,cw61,cw92,cw93]=false:= by
 decide +kernel
noncomputable def b1cuts13 : Runner:=(cutAt B1f13f12 11 1 (0x273aceb39ce75ad6b494eb6b4e75ada7394e73a4e73aceb5a4e74952718ce72) [cw65,cw59,cw60,cw61,cw92,cw93])
lemma b1cuts13_eq : b1cuts13=B1f13f12:= by
 simp only [b1cuts13,cutAt_eq L1_51]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_52 : B1f13f13 12 1 (0x273aceb49d295ad6b494eb6b4e75ada7395294ace94aceb5a52749d2718ce72) [cw65,cw59,cw60,cw61,cw62,cw63,cw93]=false:= by
 change nF1 B1p13f13 B1f13f12 12 1 (0x273aceb49d295ad6b494eb6b4e75ada7395294ace94aceb5a52749d2718ce72) [cw65,cw59,cw60,cw61,cw62,cw63,cw93]=false
 rewrite [← b1cuts13_eq]
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_53 : B1f13f12 11 1 (0x2729ce718c6749d27394e94a5293a56739c671a4e739ca75a4e7494a3294e51) [cw65,cw59,cw60,cw85,cw61,cw92,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_54 : B1f13f12 11 1 (0x273ad2b394e35ad6b39ceb6b5275ad6938ce739ca31aceb4946739527194e72) [cw65,cw59,cw60,cw70,cw61,cw92,cw62,cw63]=false:= by
 decide +kernel
noncomputable def b1cuts14 : Runner:=(cutAt (cutAt B1f13f12 11 1 (0x2729ce718c6749d27394e94a5293a56739c671a4e739ca75a4e7494a3294e51) [cw65,cw59,cw60,cw85,cw61,cw92,cw62,cw63]) 11 1 (0x273ad2b394e35ad6b39ceb6b5275ad6938ce739ca31aceb4946739527194e72) [cw65,cw59,cw60,cw70,cw61,cw92,cw62,cw63])
lemma b1cuts14_eq : b1cuts14=B1f13f12:= by
 simp only [b1cuts14,cutAt_eq L1_53,cutAt_eq L1_54]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_55 : B1f13f13 12 1 (0x294ad2b39ce75ad6b49d2b6b5295ada949ce73a4e73ad2b5a4e749527294e72) [cw65,cw59,cw60,cw61,cw92,cw62,cw63]=false:= by
 change nF1 B1p13f13 B1f13f12 12 1 (0x294ad2b39ce75ad6b49d2b6b5295ada949ce73a4e73ad2b5a4e749527294e72) [cw65,cw59,cw60,cw61,cw92,cw62,cw63]=false
 rewrite [← b1cuts14_eq]
 decide +kernel
noncomputable def b1cuts15 : Runner:=(cutAt (cutAt B1f13f13 12 1 (0x273aceb49d295ad6b494eb6b4e75ada7395294ace94aceb5a52749d2718ce72) [cw65,cw59,cw60,cw61,cw62,cw63,cw93]) 12 1 (0x294ad2b39ce75ad6b49d2b6b5295ada949ce73a4e73ad2b5a4e749527294e72) [cw65,cw59,cw60,cw61,cw92,cw62,cw63])
lemma b1cuts15_eq : b1cuts15=B1f13f13:= by
 simp only [b1cuts15,cutAt_eq L1_52,cutAt_eq L1_55]
noncomputable def b1c2run (H ph : ℕ) : Bool:=rC0 B1p13f13 b1cuts15 [] tb1 0 13 1 H ph
lemma b1c2run_eq (H ph : ℕ) : b1c2run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c2run
 rewrite [b1cuts15_eq]
 exact rootCached_self [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_56 : B1f13f12 11 1 (0x273a4e7295254a52918ceb4b4e73ad2738ca94a4a929ceb39d2729ca718ce71) [cw65,cw59,cw60,cw61,cw62,cw63,cw94,cw95]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_57 : B1f13f12 11 1 (0x2b5aceb39ce75ad6b2956b6b4eb5ad27594e73a4eb3ad6b395672952738ce72) [cw65,cw59,cw60,cw87,cw63,cw95]=false:= by
 decide +kernel
noncomputable def b1cuts16 : Runner:=(cutAt (cutAt B1f13f12 11 1 (0x273a4e7295254a52918ceb4b4e73ad2738ca94a4a929ceb39d2729ca718ce71) [cw65,cw59,cw60,cw61,cw62,cw63,cw94,cw95]) 11 1 (0x2b5aceb39ce75ad6b2956b6b4eb5ad27594e73a4eb3ad6b395672952738ce72) [cw65,cw59,cw60,cw87,cw63,cw95])
lemma b1cuts16_eq : b1cuts16=B1f13f12:= by
 simp only [b1cuts16,cutAt_eq L1_56,cutAt_eq L1_57]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_58 : B1f13f13 12 1 (0x2b5aceb4a5275ad6b2956b6b4eb5ad2759d294a52b3ad6b39d6729d2738ce72) [cw65,cw59,cw60,cw61,cw62,cw63,cw95]=false:= by
 change nF1 B1p13f13 B1f13f12 12 1 (0x2b5aceb4a5275ad6b2956b6b4eb5ad2759d294a52b3ad6b39d6729d2738ce72) [cw65,cw59,cw60,cw61,cw62,cw63,cw95]=false
 rewrite [← b1cuts16_eq]
 decide +kernel
noncomputable def b1cuts17 : Runner:=(cutAt B1f13f13 12 1 (0x2b5aceb4a5275ad6b2956b6b4eb5ad2759d294a52b3ad6b39d6729d2738ce72) [cw65,cw59,cw60,cw61,cw62,cw63,cw95])
lemma b1cuts17_eq : b1cuts17=B1f13f13:= by
 simp only [b1cuts17,cutAt_eq L1_58]
noncomputable def b1c3run (H ph : ℕ) : Bool:=rC0 B1p13f13 b1cuts17 [] tb1 0 13 1 H ph
lemma b1c3run_eq (H ph : ℕ) : b1c3run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c3run
 rewrite [b1cuts17_eq]
 exact rootCached_self [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_59 : B1f13f12 11 1 (0x273946319ca739ca5395273a4a929d654a4e52ad2758ce73a56349ca338ca51) [cw65,cw59,cw60,cw68,cw61,cw62,cw69,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_60 : B1f13f12 11 1 (0x273a4e7395274a529294eb4b4e93ad67494e94a4e739cab494e739ca728ce71) [cw65,cw59,cw60,cw70,cw61,cw62,cw69,cw63]=false:= by
 decide +kernel
noncomputable def b1cuts18 : Runner:=(cutAt (cutAt B1f13f12 11 1 (0x273946319ca739ca5395273a4a929d654a4e52ad2758ce73a56349ca338ca51) [cw65,cw59,cw60,cw68,cw61,cw62,cw69,cw63]) 11 1 (0x273a4e7395274a529294eb4b4e93ad67494e94a4e739cab494e739ca728ce71) [cw65,cw59,cw60,cw70,cw61,cw62,cw69,cw63])
lemma b1cuts18_eq : b1cuts18=B1f13f12:= by
 simp only [b1cuts18,cutAt_eq L1_59,cutAt_eq L1_60]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_61 : B1f13f13 12 1 (0x294a4e739d2b4a5293952b4b4eb3ada75a4e94ad2b59ceb5a56749ca738ce71) [cw65,cw59,cw60,cw61,cw62,cw69,cw63]=false:= by
 change nF1 B1p13f13 B1f13f12 12 1 (0x294a4e739d2b4a5293952b4b4eb3ada75a4e94ad2b59ceb5a56749ca738ce71) [cw65,cw59,cw60,cw61,cw62,cw69,cw63]=false
 rewrite [← b1cuts18_eq]
 decide +kernel
noncomputable def b1cuts19 : Runner:=(cutAt B1f13f13 12 1 (0x294a4e739d2b4a5293952b4b4eb3ada75a4e94ad2b59ceb5a56749ca738ce71) [cw65,cw59,cw60,cw61,cw62,cw69,cw63])
lemma b1cuts19_eq : b1cuts19=B1f13f13:= by
 simp only [b1cuts19,cutAt_eq L1_61]
noncomputable def b1c4run (H ph : ℕ) : Bool:=rC0 B1p13f13 b1cuts19 [] tb1 0 13 1 H ph
lemma b1c4run_eq (H ph : ℕ) : b1c4run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c4run
 rewrite [b1cuts19_eq]
 exact rootCached_self [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_62 : B1f13f12 11 1 (0x2339ce518ce72a4e9394e72a4e33a5a9394673a467494e94a525494a7194671) [cw65,cw84,cw59,cw60,cw61,cw62,cw63,cw94]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_63 : B1f13f12 11 1 (0x2719ce318ce949527394e74ad2719d27194673a46949ce95a527494a5194e31) [cw65,cw59,cw72,cw60,cw61,cw62,cw63,cw94]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_64 : B1f13f12 11 1 (0x27294e5294e949d2538ce94a4e72a567294a93aca949ce75a52749ca318ce51) [cw65,cw59,cw60,cw61,cw62,cw73,cw63,cw94]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_65 : B1f13f12 11 1 (0x272952539ce549d2519ce94a5672a52928ceb3a4e929ce739d272a4a319ce51) [cw65,cw59,cw60,cw61,cw62,cw96,cw63,cw94]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_66 : B1f13f12 11 1 (0x273a565295654a52929ceb3b5672ad2b38cab5a4e9294ab39d272a46719ce71) [cw59,cw60,cw61,cw90,cw62,cw63,cw94]=false:= by
 decide +kernel
noncomputable def b1cuts20 : Runner:=(cutAt (cutAt (cutAt (cutAt (cutAt B1f13f12 11 1 (0x2339ce518ce72a4e9394e72a4e33a5a9394673a467494e94a525494a7194671) [cw65,cw84,cw59,cw60,cw61,cw62,cw63,cw94]) 11 1 (0x2719ce318ce949527394e74ad2719d27194673a46949ce95a527494a5194e31) [cw65,cw59,cw72,cw60,cw61,cw62,cw63,cw94]) 11 1 (0x27294e5294e949d2538ce94a4e72a567294a93aca949ce75a52749ca318ce51) [cw65,cw59,cw60,cw61,cw62,cw73,cw63,cw94]) 11 1 (0x272952539ce549d2519ce94a5672a52928ceb3a4e929ce739d272a4a319ce51) [cw65,cw59,cw60,cw61,cw62,cw96,cw63,cw94]) 11 1 (0x273a565295654a52929ceb3b5672ad2b38cab5a4e9294ab39d272a46719ce71) [cw59,cw60,cw61,cw90,cw62,cw63,cw94])
lemma b1cuts20_eq : b1cuts20=B1f13f12:= by
 simp only [b1cuts20,cutAt_eq L1_62,cutAt_eq L1_63,cutAt_eq L1_64,cutAt_eq L1_65,cutAt_eq L1_66]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_67 : B1f13f13 12 1 (0x273a56739d694a52939ceb4b5673adab394eb5b4e949ceb5a5274a4a719ce71) [cw65,cw59,cw60,cw61,cw62,cw63,cw94]=false:= by
 change nF1 B1p13f13 B1f13f12 12 1 (0x273a56739d694a52939ceb4b5673adab394eb5b4e949ceb5a5274a4a719ce71) [cw65,cw59,cw60,cw61,cw62,cw63,cw94]=false
 rewrite [← b1cuts20_eq]
 decide +kernel
noncomputable def b1cuts21 : Runner:=(cutAt B1f13f13 12 1 (0x273a56739d694a52939ceb4b5673adab394eb5b4e949ceb5a5274a4a719ce71) [cw65,cw59,cw60,cw61,cw62,cw63,cw94])
lemma b1cuts21_eq : b1cuts21=B1f13f13:= by
 simp only [b1cuts21,cutAt_eq L1_67]
noncomputable def b1c5run (H ph : ℕ) : Bool:=rC0 B1p13f13 b1cuts21 [] tb1 0 13 1 H ph
lemma b1c5run_eq (H ph : ℕ) : b1c5run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c5run
 rewrite [b1cuts21_eq]
 exact rootCached_self [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_68 : B1f13f12 11 1 (0x2728ca5294674a4e7494e759ca749567295253aca749ce33a52349d2318ca52) [cw65,cw59,cw60,cw61,cw62,cw73,cw63,cw97]=false:= by
 decide +kernel
noncomputable def b1cuts22 : Runner:=(cutAt B1f13f12 11 1 (0x2728ca5294674a4e7494e759ca749567295253aca749ce33a52349d2318ca52) [cw65,cw59,cw60,cw61,cw62,cw73,cw63,cw97])
lemma b1cuts22_eq : b1cuts22=B1f13f12:= by
 simp only [b1cuts22,cutAt_eq L1_68]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_69 : B1f13f13 12 1 (0x2739d2739ce74aceb4a4e95ad2759dab395675b4e749ce73a5234a52719ca72) [cw65,cw59,cw60,cw61,cw62,cw63,cw97]=false:= by
 change nF1 B1p13f13 B1f13f12 12 1 (0x2739d2739ce74aceb4a4e95ad2759dab395675b4e749ce73a5234a52719ca72) [cw65,cw59,cw60,cw61,cw62,cw63,cw97]=false
 rewrite [← b1cuts22_eq]
 decide +kernel
noncomputable def b1cuts23 : Runner:=(cutAt B1f13f13 12 1 (0x2739d2739ce74aceb4a4e95ad2759dab395675b4e749ce73a5234a52719ca72) [cw65,cw59,cw60,cw61,cw62,cw63,cw97])
lemma b1cuts23_eq : b1cuts23=B1f13f13:= by
 simp only [b1cuts23,cutAt_eq L1_69]
noncomputable def b1c6run (H ph : ℕ) : Bool:=rC0 B1p13f13 b1cuts23 [] tb1 0 13 1 H ph
lemma b1c6run_eq (H ph : ℕ) : b1c6run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c6run
 rewrite [b1cuts23_eq]
 exact rootCached_self [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_70 : B1f13f12 11 1 (0x2749ce739ce34aceb395295ace759d67495274a4e339d27294e339d2728ca72) [cw65,cw59,cw60,cw70,cw61,cw62,cw71,cw63]=false:= by
 decide +kernel
noncomputable def b1cuts24 : Runner:=(cutAt B1f13f12 11 1 (0x2749ce739ce34aceb395295ace759d67495274a4e339d27294e339d2728ca72) [cw65,cw59,cw60,cw70,cw61,cw62,cw71,cw63])
lemma b1cuts24_eq : b1cuts24=B1f13f12:= by
 simp only [b1cuts24,cutAt_eq L1_70]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_71 : B1f13f13 12 1 (0x2959ce73a4e74aceb495695ace959da75a5274ad2759d673a56349d2738ca72) [cw65,cw59,cw60,cw61,cw62,cw71,cw63]=false:= by
 change nF1 B1p13f13 B1f13f12 12 1 (0x2959ce73a4e74aceb495695ace959da75a5274ad2759d673a56349d2738ca72) [cw65,cw59,cw60,cw61,cw62,cw71,cw63]=false
 rewrite [← b1cuts24_eq]
 decide +kernel
noncomputable def b1cuts25 : Runner:=(cutAt B1f13f13 12 1 (0x2959ce73a4e74aceb495695ace959da75a5274ad2759d673a56349d2738ca72) [cw65,cw59,cw60,cw61,cw62,cw71,cw63])
lemma b1cuts25_eq : b1cuts25=B1f13f13:= by
 simp only [b1cuts25,cutAt_eq L1_71]
noncomputable def b1c7run (H ph : ℕ) : Bool:=rC0 B1p13f13 b1cuts25 [] tb1 0 13 1 H ph
lemma b1c7run_eq (H ph : ℕ) : b1c7run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c7run
 rewrite [b1cuts25_eq]
 exact rootCached_self [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_72 : B1f13f12 11 1 (0x25294a538ca949d25394a94a4e72a565394e92aca949c675a52749ca318ce51) [cw65,cw59,cw60,cw61,cw62,cw69,cw63,cw98]=false:= by
 decide +kernel
noncomputable def b1cuts26 : Runner:=(cutAt B1f13f12 11 1 (0x25294a538ca949d25394a94a4e72a565394e92aca949c675a52749ca318ce51) [cw65,cw59,cw60,cw61,cw62,cw69,cw63,cw98])
lemma b1cuts26_eq : b1cuts26=B1f13f12:= by
 simp only [b1cuts26,cutAt_eq L1_72]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_73 : B1f13f13 12 1 (0x2739d2959ce95a5674a4e96a5674a5693956b3b4e94ace75a5274a52319ce52) [cw65,cw59,cw60,cw61,cw62,cw63,cw98]=false:= by
 change nF1 B1p13f13 B1f13f12 12 1 (0x2739d2959ce95a5674a4e96a5674a5693956b3b4e94ace75a5274a52319ce52) [cw65,cw59,cw60,cw61,cw62,cw63,cw98]=false
 rewrite [← b1cuts26_eq]
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_74 : B1f13f13 12 1 (0x293a4e75a52759d694a5276ad6939d2739d6b4b5273ad295a4e74a52529ce32) [cw65,cw59,cw86,cw60,cw61,cw62,cw63]=false:= by
 decide +kernel
noncomputable def b1cuts27 : Runner:=(cutAt (cutAt B1f13f13 12 1 (0x2739d2959ce95a5674a4e96a5674a5693956b3b4e94ace75a5274a52319ce52) [cw65,cw59,cw60,cw61,cw62,cw63,cw98]) 12 1 (0x293a4e75a52759d694a5276ad6939d2739d6b4b5273ad295a4e74a52529ce32) [cw65,cw59,cw86,cw60,cw61,cw62,cw63])
lemma b1cuts27_eq : b1cuts27=B1f13f13:= by
 simp only [b1cuts27,cutAt_eq L1_73,cutAt_eq L1_74]
noncomputable def b1c8run (H ph : ℕ) : Bool:=rC0 B1p13f13 b1cuts27 [] tb1 0 13 1 H ph
lemma b1c8run_eq (H ph : ℕ) : b1c8run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c8run
 rewrite [b1cuts27_eq]
 exact rootCached_self [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_75 : B1f13f13 12 1 (0x294a56739d674a52929d2b4b56b3ad2b59ceb5a56b39ceb39d672a4a739ce71) [cw65,cw59,cw60,cw61,cw90,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_76 : B1f13f13 12 1 (0x2b49d295ace75a5672a5696a56b4a52949d6b3a56b3ad6739d672a52339ce52) [cw65,cw59,cw60,cw61,cw62,cw96,cw63]=false:= by
 decide +kernel
noncomputable def b1cuts28 : Runner:=(cutAt (cutAt B1f13f13 12 1 (0x294a56739d674a52929d2b4b56b3ad2b59ceb5a56b39ceb39d672a4a739ce71) [cw65,cw59,cw60,cw61,cw90,cw62,cw63]) 12 1 (0x2b49d295ace75a5672a5696a56b4a52949d6b3a56b3ad6739d672a52339ce52) [cw65,cw59,cw60,cw61,cw62,cw96,cw63])
lemma b1cuts28_eq : b1cuts28=B1f13f13:= by
 simp only [b1cuts28,cutAt_eq L1_75,cutAt_eq L1_76]
noncomputable def b1c9run (H ph : ℕ) : Bool:=rC0 B1p13f13 b1cuts28 [] tb1 0 13 1 H ph
lemma b1c9run_eq (H ph : ℕ) : b1c9run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c9run
 rewrite [b1cuts28_eq]
 exact rootCached_self [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_77 : B1f13f13 12 1 (0x2959d273ace74aceb2a5695ad2959d2b59d675a56739d6739d632a52739ca72) [cw65,cw59,cw60,cw61,cw91,cw62,cw63]=false:= by
 decide +kernel
noncomputable def b1cuts29 : Runner:=(cutAt B1f13f13 12 1 (0x2959d273ace74aceb2a5695ad2959d2b59d675a56739d6739d632a52739ca72) [cw65,cw59,cw60,cw61,cw91,cw62,cw63])
lemma b1cuts29_eq : b1cuts29=B1f13f13:= by
 simp only [b1cuts29,cutAt_eq L1_77]
noncomputable def b1c10run (H ph : ℕ) : Bool:=rC0 B1p13f13 b1cuts29 [] tb1 0 13 1 H ph
lemma b1c10run_eq (H ph : ℕ) : b1c10run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c10run
 rewrite [b1cuts29_eq]
 exact rootCached_self [] tb1 0 13 1 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_78 : B1p13f13 11 0 (0x273a4e949d273ad2b4a4e74a4e75a5ab395695b4e74a4e94a5254a52719c672) [cw65,cw59,cw60,cw61,cw62,cw63,cw99]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_79 : B1p13f13 11 0 (0x273a4e949d273ad2b4a4e74a4e75a5ab395695b4e74a4e94a5254a52719c672) [cw65,cw100,cw59,cw60,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_80 : B1p13f13 11 0 (0x273a56739d674a52939ceb4b5693adab49ceb5b52739ceb5a4e74a4a729ce71) [cw65,cw59,cw60,cw61,cw62,cw101,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_81 : B1p13f13 11 0 (0x273a56739d674a52939ceb4b5693adab49ceb5b52739ceb5a4e74a4a729ce71) [cw65,cw102,cw59,cw60,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_82 : B1p13f13 11 0 (0x273ad6b59d675ad6b3a4eb6b5675ad6b3956b5ace93aceb495273a52719ce72) [cw65,cw59,cw60,cw61,cw62,cw63,cw103]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_83 : B1p13f13 11 0 (0x2749ce739d293a4e939d274a4e73a5ab5a4e95b56959ce94a5654a4a739c671) [cw65,cw59,cw60,cw61,cw62,cw104,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_84 : B1p13f13 11 0 (0x2749ce739d293a4e939d274a4e73a5ab5a4e95b56959ce94a5654a4a739c671) [cw65,cw105,cw59,cw60,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_85 : B1p13f13 11 0 (0x2749ce74ace93a5274a5674a4e749d694a5693b5695a5674a5654a52339c652) [cw65,cw59,cw60,cw61,cw62,cw106,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_86 : B1p13f13 11 0 (0x2749d273a4e74aceb4a5295ad2759dab49d675b52739d273a4e34a52729ca72) [cw65,cw59,cw107,cw60,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_87 : B1p13f13 11 0 (0x275a4e93a4e93ad2b495674a4e75a5a75a5274ad295a5694a56549d2738c672) [cw65,cw59,cw60,cw61,cw62,cw108,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_88 : B1p13f13 11 0 (0x275a4e94ad273ad2b2a5674a4e75a52b59d695a5693a56939d652a52739c672) [cw65,cw109,cw59,cw60,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_89 : B1p13f13 11 0 (0x2939ce739d2b49d2739d274ad6b39d273a4eb4b56b59ce95a5674a4a539ce31) [cw65,cw59,cw60,cw110,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_90 : B1p13f13 11 0 (0x2939ce73ace749ce94a5675a52939d273a5674b56759d673a5634a52539ca32) [cw65,cw59,cw60,cw111,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_91 : B1p13f13 11 0 (0x294a52739ceb4a5293952b4b52b3ada95a4e73a4eb59ceb5a567494a7394e71) [cw65,cw59,cw60,cw61,cw112,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_92 : B1p13f13 11 0 (0x294a52739ceb4a5293952b4b52b3ada95a4e73a4eb59ceb5a567494a7394e71) [cw65,cw59,cw113,cw60,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_93 : B1p13f13 11 0 (0x294a56739d694a52929d2b4b56b3ad6b594eb5ad6b49ceb495673a4a739ce71) [cw65,cw59,cw114,cw60,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_94 : B1p13f13 11 0 (0x294ad6b5a5675ad6b2a52b6b5695ad2b4956b5a5273ad2b39ce72a52729ce72) [cw65,cw59,cw60,cw61,cw115,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_95 : B1p13f13 11 0 (0x2959ca7294a74aceb495695aca959da75a4a529ca759d673a56348d2738ca72) [cw65,cw59,cw116,cw117,cw60,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_96 : B1p13f13 11 0 (0x2959ce739ce74aceb49d695ace959da95a4e73a4e759d673a56349527394a72) [cw65,cw59,cw117,cw60,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_97 : B1p13f13 11 0 (0x2959d273ace54aceb2a5695ad2959d2b58d675a56739d6728d632a52739ca72) [cw65,cw59,cw118,cw119,cw60,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_98 : B1p13f13 11 0 (0x2959d273ace74aceb3a5695ad2959d6b595675ad6749d67395633a52739ca72) [cw65,cw59,cw119,cw60,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_99 : B1p13f13 11 0 (0x2b3a4e75ad2759d692a5676ad6b39d2739d6b4a56b3ad6939d672a52539ce32) [cw65,cw59,cw120,cw60,cw61,cw62,cw63]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_100 : B1p13f13 11 0 (0x2b49d295ace95a5673a5696a56b4a5294956b3ad6b4ad67495673a52339ce52) [cw65,cw59,cw60,cw121,cw61,cw62,cw63]=false:= by
 decide +kernel
noncomputable def b1cuts30 : Runner:=(cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt (cutAt B1p13f13 11 0 (0x2b49d295ace95a5673a5696a56b4a5294956b3ad6b4ad67495673a52339ce52) [cw65,cw59,cw60,cw121,cw61,cw62,cw63]) 11 0 (0x273a4e949d273ad2b4a4e74a4e75a5ab395695b4e74a4e94a5254a52719c672) [cw65,cw59,cw60,cw61,cw62,cw63,cw99]) 11 0 (0x273a4e949d273ad2b4a4e74a4e75a5ab395695b4e74a4e94a5254a52719c672) [cw65,cw100,cw59,cw60,cw61,cw62,cw63]) 11 0 (0x273a56739d674a52939ceb4b5693adab49ceb5b52739ceb5a4e74a4a729ce71) [cw65,cw59,cw60,cw61,cw62,cw101,cw63]) 11 0 (0x273a56739d674a52939ceb4b5693adab49ceb5b52739ceb5a4e74a4a729ce71) [cw65,cw102,cw59,cw60,cw61,cw62,cw63]) 11 0 (0x273ad6b59d675ad6b3a4eb6b5675ad6b3956b5ace93aceb495273a52719ce72) [cw65,cw59,cw60,cw61,cw62,cw63,cw103]) 11 0 (0x2749ce739d293a4e939d274a4e73a5ab5a4e95b56959ce94a5654a4a739c671) [cw65,cw59,cw60,cw61,cw62,cw104,cw63]) 11 0 (0x2749ce739d293a4e939d274a4e73a5ab5a4e95b56959ce94a5654a4a739c671) [cw65,cw105,cw59,cw60,cw61,cw62,cw63]) 11 0 (0x2749ce74ace93a5274a5674a4e749d694a5693b5695a5674a5654a52339c652) [cw65,cw59,cw60,cw61,cw62,cw106,cw63]) 11 0 (0x2749d273a4e74aceb4a5295ad2759dab49d675b52739d273a4e34a52729ca72) [cw65,cw59,cw107,cw60,cw61,cw62,cw63]) 11 0 (0x275a4e93a4e93ad2b495674a4e75a5a75a5274ad295a5694a56549d2738c672) [cw65,cw59,cw60,cw61,cw62,cw108,cw63]) 11 0 (0x275a4e94ad273ad2b2a5674a4e75a52b59d695a5693a56939d652a52739c672) [cw65,cw109,cw59,cw60,cw61,cw62,cw63]) 11 0 (0x2939ce739d2b49d2739d274ad6b39d273a4eb4b56b59ce95a5674a4a539ce31) [cw65,cw59,cw60,cw110,cw61,cw62,cw63]) 11 0 (0x2939ce73ace749ce94a5675a52939d273a5674b56759d673a5634a52539ca32) [cw65,cw59,cw60,cw111,cw61,cw62,cw63]) 11 0 (0x294a52739ceb4a5293952b4b52b3ada95a4e73a4eb59ceb5a567494a7394e71) [cw65,cw59,cw60,cw61,cw112,cw62,cw63]) 11 0 (0x294a52739ceb4a5293952b4b52b3ada95a4e73a4eb59ceb5a567494a7394e71) [cw65,cw59,cw113,cw60,cw61,cw62,cw63]) 11 0 (0x294a56739d694a52929d2b4b56b3ad6b594eb5ad6b49ceb495673a4a739ce71) [cw65,cw59,cw114,cw60,cw61,cw62,cw63]) 11 0 (0x294ad6b5a5675ad6b2a52b6b5695ad2b4956b5a5273ad2b39ce72a52729ce72) [cw65,cw59,cw60,cw61,cw115,cw62,cw63]) 11 0 (0x2959ca7294a74aceb495695aca959da75a4a529ca759d673a56348d2738ca72) [cw65,cw59,cw116,cw117,cw60,cw61,cw62,cw63]) 11 0 (0x2959ce739ce74aceb49d695ace959da95a4e73a4e759d673a56349527394a72) [cw65,cw59,cw117,cw60,cw61,cw62,cw63]) 11 0 (0x2959d273ace54aceb2a5695ad2959d2b58d675a56739d6728d632a52739ca72) [cw65,cw59,cw118,cw119,cw60,cw61,cw62,cw63]) 11 0 (0x2959d273ace74aceb3a5695ad2959d6b595675ad6749d67395633a52739ca72) [cw65,cw59,cw119,cw60,cw61,cw62,cw63]) 11 0 (0x2b3a4e75ad2759d692a5676ad6b39d2739d6b4a56b3ad6939d672a52539ce32) [cw65,cw59,cw120,cw60,cw61,cw62,cw63])
lemma b1cuts30_eq : b1cuts30=B1p13f13:= by
 simp only [b1cuts30,cutAt_eq L1_100,cutAt_eq L1_78,cutAt_eq L1_79,cutAt_eq L1_80,cutAt_eq L1_81,cutAt_eq L1_82,cutAt_eq L1_83,cutAt_eq L1_84,cutAt_eq L1_85,cutAt_eq L1_86,cutAt_eq L1_87,cutAt_eq L1_88,cutAt_eq L1_89,cutAt_eq L1_90,cutAt_eq L1_91,cutAt_eq L1_92,cutAt_eq L1_93,cutAt_eq L1_94,cutAt_eq L1_95,cutAt_eq L1_96,cutAt_eq L1_97,cutAt_eq L1_98,cutAt_eq L1_99]
noncomputable def b1c12run (H ph : ℕ) : Bool:=rC0 b1cuts30 B1f13f13 [] tb1 0 13 1 H ph
lemma b1c12run_eq (H ph : ℕ) : b1c12run H ph=chk [] tb1 0 13 1 H ph:= by
 unfold b1c12run
 rewrite [b1cuts30_eq]
 exact rootCached_self [] tb1 0 13 1 H ph
end BS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p0 : BS.chk [] tb1 0 13 1 0x1faf1e1cfafb 0=false:=(BS.b1c0run_eq 0x1faf1e1cfafb 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p1 : BS.chk [] tb1 0 13 1 0x200000 0=false:=(BS.b1c1run_eq 0x200000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p2 : BS.chk [] tb1 0 13 1 0x10000 0=false:=(BS.b1c2run_eq 0x10000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p3 : BS.chk [] tb1 0 13 1 0x4 0=false:=(BS.b1c3run_eq 0x4 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p4 : BS.chk [] tb1 0 13 1 0x40000000 0=false:=(BS.b1c4run_eq 0x40000000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p5 : BS.chk [] tb1 0 13 1 0x80000000 0=false:=(BS.b1c5run_eq 0x80000000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p6 : BS.chk [] tb1 0 13 1 0x1000000 0=false:=(BS.b1c6run_eq 0x1000000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p7 : BS.chk [] tb1 0 13 1 0x800000 0=false:=(BS.b1c7run_eq 0x800000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p8 : BS.chk [] tb1 0 13 1 0x4000400000 0=false:=(BS.b1c8run_eq 0x4000400000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p9 : BS.chk [] tb1 0 13 1 0x20100 0=false:=(BS.b1c9run_eq 0x20100 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p10 : BS.chk [] tb1 0 13 1 0x1000000400 0=false:=(BS.b1c10run_eq 0x1000000400 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p11 : BS.chk [] tb1 0 13 1 0x20000000 0=false:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p12 : BS.chk [] tb1 0 13 1 0x0 1=false:=(BS.b1c12run_eq 0x0 1).symm.trans (by decide +kernel)
def gm1 : List (ℕ × ℕ):=[(0x1faf1e1cfafb,0),(0x200000,0),(0x10000,0),(0x4,0),(0x40000000,0),(0x80000000,0),(0x1000000,0),(0x800000,0),(0x4000400000,0),(0x20100,0),(0x1000000400,0),(0x20000000,0),(0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm1covers : mFull gm1=true:= by decide +kernel
lemma checked1 : ∀ p∈gm1,BS.chk [] tb1 0 13 1 p.1 p.2=false:= by
 intro p hp
 simp only [gm1,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h
 . subst h;exact gcheck1p0
 . subst h;exact gcheck1p1
 . subst h;exact gcheck1p2
 . subst h;exact gcheck1p3
 . subst h;exact gcheck1p4
 . subst h;exact gcheck1p5
 . subst h;exact gcheck1p6
 . subst h;exact gcheck1p7
 . subst h;exact gcheck1p8
 . subst h;exact gcheck1p9
 . subst h;exact gcheck1p10
 . subst h;exact gcheck1p11
 . subst h;exact gcheck1p12
lemma invalid1 {S : Finset ℕ} (sw : (S : Set ℕ)⊆WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 1 S) : False:= by
 exact BS.rMin (Q:=tb1) (Z:=0) (L:=14) (by decide +kernel) (by decide) (by decide) theGrades1 sw hl iroot gm1 gm1covers checked1
namespace BS
def rG2 : ℕ:=pL (tb2.map fun _=>16)
noncomputable def nP2 (p : Runner) (k t z : ℕ) (v : List W) : Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (fun y=>mv p (lz 0) (mz 0) rG2 k t z v y))
  true (Nat.ble v.length 1)
noncomputable def nF2 (p q : Runner) (k t z : ℕ) (v : List W) : Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (fun y =>
   Bool.rec (motive:=fun _=>Bool) (mv p (lz 0) (mz 0) rG2 k t z v y) true
    (nodeO (max0 v) (q (Nat.sub k 1) t) (pos t) (lz 0) (mz 0) rG2 (Nat.sub (Nat.sub k t) y) v.length z v pairsS)))
  true (Nat.ble v.length 1)
noncomputable def B2f13f12 : Runner:=look1 (lz 0) (mz 0) rG2 13 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L2_0 : B2f13f12 11 2 (0x252a529495254a52919ca95ad254a4e928d2949ca52a4a928ca519ce1294a51) [cw65,cw122,cw123,cw70,cw124,cw125]=false:= by
 decide +kernel
noncomputable def B2f13f13 : Runner:=look1 (lz 0) (mz 0) rG2 13 13
noncomputable def B2p13f13 : Runner:=look (lz 0) (mz 0) rG2 13
noncomputable def b2cuts0 : Runner:=(cutAt B2f13f12 11 2 (0x252a529495254a52919ca95ad254a4e928d2949ca52a4a928ca519ce1294a51) [cw65,cw122,cw123,cw70,cw124,cw125])
lemma b2cuts0_eq : b2cuts0=B2f13f12:= by
 simp only [b2cuts0,cutAt_eq L2_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L2_1 : B2f13f13 12 2 (0x252a529495254a52919ca95ad254a4e928d2949ca72a4a9294e519ce1294a51) [cw65,cw122,cw123,cw61,cw124,cw126,cw125]=false:= by
 change nF2 B2p13f13 B2f13f12 12 2 (0x252a529495254a52919ca95ad254a4e928d2949ca72a4a9294e519ce1294a51) [cw65,cw122,cw123,cw61,cw124,cw126,cw125]=false
 rewrite [← b2cuts0_eq]
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L2_2 : B2p13f13 11 2 (0x2529d2528d2339ce7194a93ad272a529384a94a4e3194693846529c63294a50) [cw65,cw122,cw123,cw70,cw75,cw61,cw124,cw126]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L2_3 : B2p13f13 11 2 (0x273a527395234a52929ce94ad273a529384e94a4e319ca93846529ca3294a51) [cw122,cw123,cw70,cw75,cw61,cw124,cw126]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L2_4 : B2p13f13 11 2 (0x273a527395254a52929ce94ad273a52938ce94a4e529ca938ca529ca3294a51) [cw122,cw123,cw75,cw61,cw124,cw126]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L2_5 : B2f13f12 11 2 (0x2339ca728ca32a4e9294e539ca349d2738ca52946329ce728ca328ce3284a31) [cw65,cw127,cw122,cw123,cw70,cw61,cw124,cw126]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L2_6 : B2f13f12 11 2 (0x25194e528ca5394e5194a739d2729ce728ca92a4e52946538ca529c63094650) [cw65,cw122,cw123,cw128,cw70,cw61,cw124,cw126]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L2_7 : B2f13f12 11 2 (0x2719ca528ca549527294e55a4e7294a518ca5294652a4e738ca528ce3194231) [cw65,cw122,cw129,cw123,cw70,cw61,cw124,cw126]=false:= by
 decide +kernel
noncomputable def b2cuts1 : Runner:=(cutAt (cutAt (cutAt B2p13f13 11 2 (0x2529d2528d2339ce7194a93ad272a529384a94a4e3194693846529c63294a50) [cw65,cw122,cw123,cw70,cw75,cw61,cw124,cw126]) 11 2 (0x273a527395234a52929ce94ad273a529384e94a4e319ca93846529ca3294a51) [cw122,cw123,cw70,cw75,cw61,cw124,cw126]) 11 2 (0x273a527395254a52929ce94ad273a52938ce94a4e529ca938ca529ca3294a51) [cw122,cw123,cw75,cw61,cw124,cw126])
lemma b2cuts1_eq : b2cuts1=B2p13f13:= by
 simp only [b2cuts1,cutAt_eq L2_2,cutAt_eq L2_3,cutAt_eq L2_4]
noncomputable def b2cuts2 : Runner:=(cutAt (cutAt (cutAt B2f13f12 11 2 (0x2339ca728ca32a4e9294e539ca349d2738ca52946329ce728ca328ce3284a31) [cw65,cw127,cw122,cw123,cw70,cw61,cw124,cw126]) 11 2 (0x25194e528ca5394e5194a739d2729ce728ca92a4e52946538ca529c63094650) [cw65,cw122,cw123,cw128,cw70,cw61,cw124,cw126]) 11 2 (0x2719ca528ca549527294e55a4e7294a518ca5294652a4e738ca528ce3194231) [cw65,cw122,cw129,cw123,cw70,cw61,cw124,cw126])
lemma b2cuts2_eq : b2cuts2=B2f13f12:= by
 simp only [b2cuts2,cutAt_eq L2_5,cutAt_eq L2_6,cutAt_eq L2_7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L2_8 : B2f13f13 12 2 (0x273a52949d254a52929ce95ad274a52938d294a4e52a4e938ca529ce3294a51) [cw65,cw122,cw123,cw70,cw61,cw124,cw126]=false:= by
 change nF2 B2p13f13 B2f13f12 12 2 (0x273a52949d254a52929ce95ad274a52938d294a4e52a4e938ca529ce3294a51) [cw65,cw122,cw123,cw70,cw61,cw124,cw126]=false
 rewrite [← b2cuts1_eq,← b2cuts2_eq]
 decide +kernel
noncomputable def b2cuts3 : Runner:=(cutAt (cutAt B2f13f13 12 2 (0x252a529495254a52919ca95ad254a4e928d2949ca72a4a9294e519ce1294a51) [cw65,cw122,cw123,cw61,cw124,cw126,cw125]) 12 2 (0x273a52949d254a52929ce95ad274a52938d294a4e52a4e938ca529ce3294a51) [cw65,cw122,cw123,cw70,cw61,cw124,cw126])
lemma b2cuts3_eq : b2cuts3=B2f13f13:= by
 simp only [b2cuts3,cutAt_eq L2_1,cutAt_eq L2_8]
noncomputable def b2c0run (H ph : ℕ) : Bool:=rC0 B2p13f13 b2cuts3 [] tb2 0 13 2 H ph
lemma b2c0run_eq (H ph : ℕ) : b2c0run H ph=chk [] tb2 0 13 2 H ph:= by
 unfold b2c0run
 rewrite [b2cuts3_eq]
 exact rootCached_self [] tb2 0 13 2 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L2_9 : B2f13f13 12 2 (0x252a4a9394e74a52938ca95aca54a56528ce73a4a73a4a949ce5394e1294a11) [cw65,cw122,cw123,cw61,cw124,cw126,cw130]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L2_10 : B2f13f12 11 2 (0x27294a7394a549d2528ce759ca739ce528ce729ca52a4e538ca5294e3094611) [cw65,cw122,cw123,cw70,cw61,cw124,cw131,cw126]=false:= by
 decide +kernel
noncomputable def b2cuts4 : Runner:=(cutAt B2f13f12 11 2 (0x27294a7394a549d2528ce759ca739ce528ce729ca52a4e538ca5294e3094611) [cw65,cw122,cw123,cw70,cw61,cw124,cw131,cw126])
lemma b2cuts4_eq : b2cuts4=B2f13f12:= by
 simp only [b2cuts4,cutAt_eq L2_10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L2_11 : B2f13f13 12 2 (0x29394a739ca949d2538d2759ca939d2539ce72a4e94a52549d25394e5094611) [cw65,cw122,cw123,cw61,cw124,cw131,cw126]=false:= by
 change nF2 B2p13f13 B2f13f12 12 2 (0x29394a739ca949d2538d2759ca939d2539ce72a4e94a52549d25394e5094611) [cw65,cw122,cw123,cw61,cw124,cw131,cw126]=false
 rewrite [← b2cuts4_eq]
 decide +kernel
noncomputable def b2cuts5 : Runner:=(cutAt (cutAt B2f13f13 12 2 (0x29394a739ca949d2538d2759ca939d2539ce72a4e94a52549d25394e5094611) [cw65,cw122,cw123,cw61,cw124,cw131,cw126]) 12 2 (0x252a4a9394e74a52938ca95aca54a56528ce73a4a73a4a949ce5394e1294a11) [cw65,cw122,cw123,cw61,cw124,cw126,cw130])
lemma b2cuts5_eq : b2cuts5=B2f13f13:= by
 simp only [b2cuts5,cutAt_eq L2_11,cutAt_eq L2_9]
noncomputable def b2c1run (H ph : ℕ) : Bool:=rC0 B2p13f13 b2cuts5 [] tb2 0 13 2 H ph
lemma b2c1run_eq (H ph : ℕ) : b2c1run H ph=chk [] tb2 0 13 2 H ph:= by
 unfold b2c1run
 rewrite [b2cuts5_eq]
 exact rootCached_self [] tb2 0 13 2 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L2_12 : B2f13f13 12 2 (0x25294e5294a53a4a939ca74a4e54956928d254aca5394a529ce139ce128ca51) [cw65,cw122,cw123,cw61,cw124,cw126,cw132]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L2_13 : B2f13f13 12 2 (0x2739ca5294e939ce728ce93aca92a56549ca73a4e9494a949d2539465294a10) [cw65,cw122,cw123,cw61,cw124,cw133,cw126]=false:= by
 decide +kernel
noncomputable def b2cuts6 : Runner:=(cutAt (cutAt B2f13f13 12 2 (0x25294e5294a53a4a939ca74a4e54956928d254aca5394a529ce139ce128ca51) [cw65,cw122,cw123,cw61,cw124,cw126,cw132]) 12 2 (0x2739ca5294e939ce728ce93aca92a56549ca73a4e9494a949d2539465294a10) [cw65,cw122,cw123,cw61,cw124,cw133,cw126])
lemma b2cuts6_eq : b2cuts6=B2f13f13:= by
 simp only [b2cuts6,cutAt_eq L2_12,cutAt_eq L2_13]
noncomputable def b2c2run (H ph : ℕ) : Bool:=rC0 B2p13f13 b2cuts6 [] tb2 0 13 2 H ph
lemma b2c2run_eq (H ph : ℕ) : b2c2run H ph=chk [] tb2 0 13 2 H ph:= by
 unfold b2c2run
 rewrite [b2cuts6_eq]
 exact rootCached_self [] tb2 0 13 2 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L2_14 : B2f13f13 12 2 (0x2529d252952739ce7294a93ad252a56928ca94aca7394a949ce539c61294a50) [cw65,cw122,cw123,cw61,cw124,cw126,cw134]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L2_15 : B2f13f13 12 2 (0x27494a529ca53a4a938d274a4a74956549ce53a4e54952529d21394e528ca11) [cw65,cw122,cw123,cw61,cw124,cw135,cw126]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L2_16 : B2f13f13 12 2 (0x27494e52a4a53a4a919d274a4e7494e94952549d25295252952119ce528ca51) [cw65,cw122,cw123,cw61,cw91,cw124,cw126]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L2_17 : B2f13f13 12 2 (0x29394e74a4a549d2519d2759d2939ce73952929d292a5252952519ce5094651) [cw65,cw122,cw123,cw61,cw124,cw136,cw126]=false:= by
 decide +kernel
noncomputable def b2cuts7 : Runner:=(cutAt (cutAt (cutAt (cutAt B2f13f13 12 2 (0x2529d252952739ce7294a93ad252a56928ca94aca7394a949ce539c61294a50) [cw65,cw122,cw123,cw61,cw124,cw126,cw134]) 12 2 (0x27494a529ca53a4a938d274a4a74956549ce53a4e54952529d21394e528ca11) [cw65,cw122,cw123,cw61,cw124,cw135,cw126]) 12 2 (0x27494e52a4a53a4a919d274a4e7494e94952549d25295252952119ce528ca51) [cw65,cw122,cw123,cw61,cw91,cw124,cw126]) 12 2 (0x29394e74a4a549d2519d2759d2939ce73952929d292a5252952519ce5094651) [cw65,cw122,cw123,cw61,cw124,cw136,cw126])
lemma b2cuts7_eq : b2cuts7=B2f13f13:= by
 simp only [b2cuts7,cutAt_eq L2_14,cutAt_eq L2_15,cutAt_eq L2_16,cutAt_eq L2_17]
noncomputable def b2c3run (H ph : ℕ) : Bool:=rC0 B2p13f13 b2cuts7 [] tb2 0 13 2 H ph
lemma b2c3run_eq (H ph : ℕ) : b2c3run H ph=chk [] tb2 0 13 2 H ph:= by
 unfold b2c3run
 rewrite [b2cuts7_eq]
 exact rootCached_self [] tb2 0 13 2 H ph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L2_18 : B2f13f13 12 2 (0x25394e5294a529ca7294e73a4e72956949ca54ad25494a529d2139c6528ca50) [cw65,cw122,cw82,cw123,cw61,cw124,cw126]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L2_19 : B2f13f13 12 2 (0x27294e5294a9394e5294e739d2929d2739ca92ad29494a549d2539c65094650) [cw65,cw122,cw123,cw128,cw61,cw124,cw126]=false:= by
 decide +kernel
noncomputable def b2cuts8 : Runner:=(cutAt (cutAt B2f13f13 12 2 (0x25394e5294a529ca7294e73a4e72956949ca54ad25494a529d2139c6528ca50) [cw65,cw122,cw82,cw123,cw61,cw124,cw126]) 12 2 (0x27294e5294a9394e5294e739d2929d2739ca92ad29494a549d2539c65094650) [cw65,cw122,cw123,cw128,cw61,cw124,cw126])
lemma b2cuts8_eq : b2cuts8=B2f13f13:= by
 simp only [b2cuts8,cutAt_eq L2_18,cutAt_eq L2_19]
noncomputable def b2c4run (H ph : ℕ) : Bool:=rC0 B2p13f13 b2cuts8 [] tb2 0 13 2 H ph
lemma b2c4run_eq (H ph : ℕ) : b2c4run H ph=chk [] tb2 0 13 2 H ph:= by
 unfold b2c4run
 rewrite [b2cuts8_eq]
 exact rootCached_self [] tb2 0 13 2 H ph
end BS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p0 : BS.chk [] tb2 0 13 2 0x1faf1e1cfafb 0=false:=(BS.b2c0run_eq 0x1faf1e1cfafb 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p1 : BS.chk [] tb2 0 13 2 0x210000 0=false:=(BS.b2c1run_eq 0x210000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p2 : BS.chk [] tb2 0 13 2 0x41020004 0=false:=(BS.b2c2run_eq 0x41020004 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p3 : BS.chk [] tb2 0 13 2 0x80c00500 0=false:=(BS.b2c3run_eq 0x80c00500 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p4 : BS.chk [] tb2 0 13 2 0x5020000000 1=false:=(BS.b2c4run_eq 0x5020000000 1).symm.trans (by decide +kernel)
def gm2 : List (ℕ × ℕ):=[(0x1faf1e1cfafb,0),(0x210000,0),(0x41020004,0),(0x80c00500,0),(0x5020000000,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm2covers : mFull gm2=true:= by decide +kernel
lemma checked2 : ∀ p∈gm2,BS.chk [] tb2 0 13 2 p.1 p.2=false:= by
 intro p hp
 simp only [gm2,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 rcases hp with h | h | h | h | h
 . subst h;exact gcheck2p0
 . subst h;exact gcheck2p1
 . subst h;exact gcheck2p2
 . subst h;exact gcheck2p3
 . subst h;exact gcheck2p4
lemma invalid2 {S : Finset ℕ} (sw : (S : Set ℕ)⊆WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 2 S) : False:= by
 exact BS.rMin (Q:=tb2) (Z:=0) (L:=14) (by decide +kernel) (by decide) (by decide) theGrades2 sw hl iroot gm2 gm2covers checked2
namespace BS
def rG3 : ℕ:=pL (tb3.map fun _=>16)
noncomputable def nP3 (p : Runner) (k t z : ℕ) (v : List W) : Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (fun y=>mv p (lz 0) (mz 0) rG3 k t z v y))
  true (Nat.ble v.length 1)
noncomputable def nF3 (p q : Runner) (k t z : ℕ) (v : List W) : Bool :=
 Bool.rec (motive:=fun _=>Bool)
  (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (fun y =>
   Bool.rec (motive:=fun _=>Bool) (mv p (lz 0) (mz 0) rG3 k t z v y) true
    (nodeO (max0 v) (q (Nat.sub k 1) t) (pos t) (lz 0) (mz 0) rG3 (Nat.sub (Nat.sub k t) y) v.length z v pairsS)))
  true (Nat.ble v.length 1)
noncomputable def B3f13f13 : Runner:=look1 (lz 0) (mz 0) rG3 13 13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L3_0 : B3f13f13 12 3 (0x21094a528c63194e5294a3094e548ce33a46728ca5394e718ce729c65184631) [cw137,cw138,cw139,cw140,cw141,cw142,cw143]=false:= by
 decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L3_1 : B3f13f13 12 3 (0x23294a539ce729c6739ce3294e949ca739ce509ce739463394e508c63294231) [cw137,cw138,cw139,cw144,cw140,cw141,cw143]=false:= by
 decide +kernel
noncomputable def B3p13f13 : Runner:=look (lz 0) (mz 0) rG3 13
noncomputable def b3cuts0 : Runner:=(cutAt (cutAt B3f13f13 12 3 (0x21094a528c63194e5294a3094e548ce33a46728ca5394e718ce729c65184631) [cw137,cw138,cw139,cw140,cw141,cw142,cw143]) 12 3 (0x23294a539ce729c6739ce3294e949ca739ce509ce739463394e508c63294231) [cw137,cw138,cw139,cw144,cw140,cw141,cw143])
lemma b3cuts0_eq : b3cuts0=B3f13f13:= by
 simp only [b3cuts0,cutAt_eq L3_0,cutAt_eq L3_1]
noncomputable def b3c0run (H ph : ℕ) : Bool:=rC0 B3p13f13 b3cuts0 [] tb3 0 13 3 H ph
lemma b3c0run_eq (H ph : ℕ) : b3c0run H ph=chk [] tb3 0 13 3 H ph:= by
 unfold b3c0run
 rewrite [b3cuts0_eq]
 exact rootCached_self [] tb3 0 13 3 H ph
end BS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p0 : BS.chk [] tb3 0 13 3 0x1fffffffffff 1=false:=(BS.b3c0run_eq 0x1fffffffffff 1).symm.trans (by decide +kernel)
def gm3 : List (ℕ × ℕ):=[(0x1fffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm3covers : mFull gm3=true:= by decide +kernel
lemma checked3 : ∀ p∈gm3,BS.chk [] tb3 0 13 3 p.1 p.2=false:= by
 intro p hp
 simp only [gm3,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact gcheck3p0
lemma invalid3 {S : Finset ℕ} (sw : (S : Set ℕ)⊆WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 3 S) : False:= by
 exact BS.rMin (Q:=tb3) (Z:=0) (L:=14) (by decide +kernel) (by decide) (by decide) theGrades3 sw hl iroot gm3 gm3covers checked3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p0 : chk [] (pr cut3 0) 0 13 4 0x1fffffffffff 1=false:= by decide +kernel
def gm4 : List (ℕ × ℕ):=[(0x1fffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm4covers : mFull gm4=true:= by decide +kernel
lemma checked4 : ∀ p∈gm4,chk [] (pr cut3 0) 0 13 4 p.1 p.2=false:= by
 intro p hp
 simp only [gm4,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact gcheck4p0
lemma invalid4 {S : Finset ℕ} (sw : (S : Set ℕ)⊆WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 4 S) : False:= by
 exact imp_of_live (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (fun e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (fun x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm4,gm4covers,checked4⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck5p0 : chk [] (pr cut3 0) 0 13 5 0x1fffffffffff 1=false:= by decide +kernel
def gm5 : List (ℕ × ℕ):=[(0x1fffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm5covers : mFull gm5=true:= by decide +kernel
lemma checked5 : ∀ p∈gm5,chk [] (pr cut3 0) 0 13 5 p.1 p.2=false:= by
 intro p hp
 simp only [gm5,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact gcheck5p0
lemma invalid5 {S : Finset ℕ} (sw : (S : Set ℕ)⊆WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 5 S) : False:= by
 exact imp_of_live (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (fun e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (fun x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm5,gm5covers,checked5⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck6p0 : chk [] (pr cut3 0) 0 13 6 0x1fffffffffff 1=false:= by decide +kernel
def gm6 : List (ℕ × ℕ):=[(0x1fffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm6covers : mFull gm6=true:= by decide +kernel
lemma checked6 : ∀ p∈gm6,chk [] (pr cut3 0) 0 13 6 p.1 p.2=false:= by
 intro p hp
 simp only [gm6,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact gcheck6p0
lemma invalid6 {S : Finset ℕ} (sw : (S : Set ℕ)⊆WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 6 S) : False:= by
 exact imp_of_live (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (fun e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (fun x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm6,gm6covers,checked6⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck7p0 : chk [] (pr cut3 0) 0 13 7 0x1fffffffffff 1=false:= by decide +kernel
def gm7 : List (ℕ × ℕ):=[(0x1fffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm7covers : mFull gm7=true:= by decide +kernel
lemma checked7 : ∀ p∈gm7,chk [] (pr cut3 0) 0 13 7 p.1 p.2=false:= by
 intro p hp
 simp only [gm7,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact gcheck7p0
lemma invalid7 {S : Finset ℕ} (sw : (S : Set ℕ)⊆WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 7 S) : False:= by
 exact imp_of_live (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (fun e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (fun x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm7,gm7covers,checked7⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck8p0 : chk [] (pr cut3 0) 0 13 8 0x1fffffffffff 1=false:= by decide +kernel
def gm8 : List (ℕ × ℕ):=[(0x1fffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm8covers : mFull gm8=true:= by decide +kernel
lemma checked8 : ∀ p∈gm8,chk [] (pr cut3 0) 0 13 8 p.1 p.2=false:= by
 intro p hp
 simp only [gm8,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact gcheck8p0
lemma invalid8 {S : Finset ℕ} (sw : (S : Set ℕ)⊆WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 8 S) : False:= by
 exact imp_of_live (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (fun e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (fun x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm8,gm8covers,checked8⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck9p0 : chk [] (pr cut3 0) 0 13 9 0x1fffffffffff 1=false:= by decide +kernel
def gm9 : List (ℕ × ℕ):=[(0x1fffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm9covers : mFull gm9=true:= by decide +kernel
lemma checked9 : ∀ p∈gm9,chk [] (pr cut3 0) 0 13 9 p.1 p.2=false:= by
 intro p hp
 simp only [gm9,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact gcheck9p0
lemma invalid9 {S : Finset ℕ} (sw : (S : Set ℕ)⊆WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 9 S) : False:= by
 exact imp_of_live (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (fun e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (fun x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm9,gm9covers,checked9⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck10p0 : chk [] (pr cut3 0) 0 13 10 0x1fffffffffff 1=false:= by decide +kernel
def gm10 : List (ℕ × ℕ):=[(0x1fffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm10covers : mFull gm10=true:= by decide +kernel
lemma checked10 : ∀ p∈gm10,chk [] (pr cut3 0) 0 13 10 p.1 p.2=false:= by
 intro p hp
 simp only [gm10,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact gcheck10p0
lemma invalid10 {S : Finset ℕ} (sw : (S : Set ℕ)⊆WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 10 S) : False:= by
 exact imp_of_live (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (fun e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (fun x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm10,gm10covers,checked10⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck11p0 : chk [] (pr cut3 0) 0 13 11 0x1fffffffffff 1=false:= by decide +kernel
def gm11 : List (ℕ × ℕ):=[(0x1fffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm11covers : mFull gm11=true:= by decide +kernel
lemma checked11 : ∀ p∈gm11,chk [] (pr cut3 0) 0 13 11 p.1 p.2=false:= by
 intro p hp
 simp only [gm11,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact gcheck11p0
lemma invalid11 {S : Finset ℕ} (sw : (S : Set ℕ)⊆WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 11 S) : False:= by
 exact imp_of_live (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (fun e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (fun x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm11,gm11covers,checked11⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck12p0 : chk [] (pr cut3 0) 0 13 12 0x1fffffffffff 1=false:= by decide +kernel
def gm12 : List (ℕ × ℕ):=[(0x1fffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm12covers : mFull gm12=true:= by decide +kernel
lemma checked12 : ∀ p∈gm12,chk [] (pr cut3 0) 0 13 12 p.1 p.2=false:= by
 intro p hp
 simp only [gm12,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact gcheck12p0
lemma invalid12 {S : Finset ℕ} (sw : (S : Set ℕ)⊆WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 12 S) : False:= by
 exact imp_of_live (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (fun e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (fun x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm12,gm12covers,checked12⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck13p0 : chk [] (pr cut3 0) 0 13 13 0x1fffffffffff 1=false:= by decide +kernel
def gm13 : List (ℕ × ℕ):=[(0x1fffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm13covers : mFull gm13=true:= by decide +kernel
lemma checked13 : ∀ p∈gm13,chk [] (pr cut3 0) 0 13 13 p.1 p.2=false:= by
 intro p hp
 simp only [gm13,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
 subst hp;exact gcheck13p0
lemma invalid13 {S : Finset ℕ} (sw : (S : Set ℕ)⊆WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) 13 13 S) : False:= by
 exact imp_of_live (Q:=(pr cut3 0)) (Z:=0) (E:=[]) (L:=14) (Or.inl rfl) (by decide +kernel) (by decide) (fun e he=>bn3 e (List.mem_of_mem_filter he)) (by decide) (fun x hx=>Or.inl (sw hx)) hl iroot (Or.inr ⟨gm13,gm13covers,checked13⟩)
lemma iroot_pos {t : ℕ} {S : Finset ℕ} (ht1 : 1 ≤ t) (hS : (S : Set ℕ)⊆C (mz 0) (WZ [] 0))
  (hl : Live Z0 (mz 0) (tz 0) 13 t S) : False:= by
 have hm : Min Z0 (mz 0) (tz 0) 13 t S:=⟨hl,(NSh.of_sol fun q hq=>iroot q hq).mono (by rintro x (hx | hx);exact hS hx;exact Or.inr hx)⟩
 have top : t ≤ 13:=hm.size.2
 have hbd : ∀ x∈S,x&&&mz 0=x:= by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩ | hc
  . rw [Nat.and_assoc,Nat.and_self]
  . rcases hc with eq | eq
    . change x=0 at eq
      rw [eq,Nat.zero_and]
    . change x=mz 0 at eq
      rw [eq,Nat.and_self]
 have hT : tz 0&&&mz 0=tz 0:= by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 obtain ⟨ha,hb⟩:=hm.proper hT (by decide +kernel) (by decide +kernel) hbd
 have sw : (S : Set ℕ)⊆WZ [] 0:= by
  intro x hx
  rcases hS hx with h | hc
  . exact h
  . rcases hc with eq | eq
    . change x=0 at eq
      exact (ha (eq▸hx)).elim
    . change x=mz 0 at eq
      exact (hb (eq▸hx)).elim
 interval_cases t
 . exact invalid1 sw hl
 . exact invalid2 sw hl
 . exact invalid3 sw hl
 . exact invalid4 sw hl
 . exact invalid5 sw hl
 . exact invalid6 sw hl
 . exact invalid7 sw hl
 . exact invalid8 sw hl
 . exact invalid9 sw hl
 . exact invalid10 sw hl
 . exact invalid11 sw hl
 . exact invalid12 sw hl
 . exact invalid13 sw hl
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ:=match g.op,g.inputs with
 | .and,[]=>m
 | .and,[i]=>w.getD i 0
 | .and,i :: j :: _=>w.getD i 0&&&w.getD j 0
 | .or,[]=>0
 | .or,[i]=>w.getD i 0
 | .or,i :: j :: _=>w.getD i 0|||w.getD j 0
 | .not,[]=>m
 | .not,i :: _=>w.getD i 0^^^m
 | _,_=>0
def ex (gs : List Gate) (w : List ℕ) : List ℕ:=gs.foldl (fun w g=>w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x∈w,x∈S) (h0 : 0∈S) (i : ℕ) : w.getD i 0∈S:= by
 rw [List.getD_eq_getElem?_getD]
 by_cases h : i < w.length
 . rw [List.getElem?_eq_getElem h];exact hw _ (List.getElem_mem h)
 . rw [List.getElem?_eq_none (by omega)];exact h0
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ),(∀ x∈w,x∈S) -> 0∈S -> m∈S →
  (∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length ≤ 2) →
  (∃ i,(ex m gs w).getD i 0=T) -> Sol Z0 m T gs.length S:= by
 induction gs with
 | nil =>
  rintro w S hw h0 _ _ ⟨i,rfl⟩
  exact .done (getD_mem hw h0 i)
 | cons g gs ih =>
  intro w S hw h0 hm hg hT
  have hgs:=fun x hx=>hg x (List.mem_cons_of_mem _ hx)
  have rd:=fun i=>getD_mem hw h0 i
  have stay : gv m w g∈S -> Sol Z0 m T (g :: gs).length S:=fun h =>
   (ih (w ++ [gv m w g]) S (fun x hx=>by
    simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with hx | rfl
    . exact hw x hx
    . exact h) h0 hm hgs hT).mono (by simp) subset_rfl
  have go : Sol Z0 m T gs.length (insert (gv m w g) S):=ih (w ++ [gv m w g]) _ (fun x hx=>by
    simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with hx | rfl
    . exact Or.inr (hw x hx)
    . exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
  obtain ⟨hop,hlen⟩:=hg g List.mem_cons_self
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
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
lemma gv_sub {w : List ℕ} (hw : ∀ x∈w,x&&&m=x) (g : Gate) : gv m w g&&&m=gv m w g:= by
 have rd : ∀ i,w.getD i 0&&&m=w.getD i 0:=fun i=>getD_mem (S:={x | x&&&m=x}) hw (by simp) i
 unfold gv
 split
 . simp
 . exact rd _
 . rw [Nat.and_assoc,rd]
 . simp
 . exact rd _
 . rw [Nat.and_or_distrib_right,rd,rd]
 . simp
 . rw [and_neg (Nat.and_self m),rd]
 . simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ},(∀ x∈w,x&&&m=x) -> ∀ x∈ex m gs w,x&&&m=x:= by
 induction gs with
 | nil=>intro w hw;exact hw
 | cons g gs ih =>
  intro w hw
  refine ih (w:=w ++ [gv m w g]) fun x hx=>?_
  simp only [List.mem_append,List.mem_singleton] at hx
  rcases hx with hx | rfl
  . exact hw x hx
  . exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x=>x.testBit b)).getD i false=(w.getD i 0).testBit b:= by
 rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
 cases w[i]?<;>simp
lemma gv_bit {b : ℕ} (hb : m.testBit b=true) (w : List ℕ) (g : Gate)
  (hg : g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length ≤ 2) :
  (gv m w g).testBit b=g.op.eval (g.inputs.map fun i=>(w.map (fun x=>x.testBit b)).getD i false):= by
 have e1 : ∀ l,GateOp.and.eval l=l.all id:=fun _=>rfl
 have e2 : ∀ l,GateOp.or.eval l=l.any id:=fun _=>rfl
 have e3 : ∀ l,GateOp.not.eval l=!(l.headD false):=fun _=>rfl
 obtain ⟨o,l⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [getD_map]
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 rcases hop with rfl | rfl | rfl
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
lemma ex_bit {b : ℕ} (hb : m.testBit b=true) (gs : List Gate) : ∀ (w : List ℕ),
  (∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length ≤ 2) →
  (ex m gs w).map (fun x=>x.testBit b) =
   gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)]) (w.map (fun x=>x.testBit b)):= by
 induction gs with
 | nil=>intro w _;rfl
 | cons g gs ih =>
  intro w hg
  rw [List.foldl_cons,← gv_bit m hb w g (hg g List.mem_cons_self)]
  have:=ih (w ++ [gv m w g]) (fun x hx=>hg x (List.mem_cons_of_mem _ hx))
  rw [List.map_append] at this
  exact this
end circuit
def f (x : Fin 6 -> Bool) : Bool:=((((((((((x 0&&x 2)||((x 0&&x 1)&&x 3))||((x 1&&x 2)&&x 3))||((x 1&&x 2)&&x 4))||((x 1&&x 3)&&x 4))||((x 0&&x 1)&&x 5))||((x 1&&x 2)&&x 5))||((x 0&&x 3)&&x 5))||((x 0&&x 4)&&x 5))||(((x 2&&x 3)&&x 4)&&x 5))
def EF : ℕ:=((((((((((rawP.getD 0 0&&&rawP.getD 2 0)|||((rawP.getD 0 0&&&rawP.getD 1 0)&&&rawP.getD 3 0))|||((rawP.getD 1 0&&&rawP.getD 2 0)&&&rawP.getD 3 0))|||((rawP.getD 1 0&&&rawP.getD 2 0)&&&rawP.getD 4 0))|||((rawP.getD 1 0&&&rawP.getD 3 0)&&&rawP.getD 4 0))|||((rawP.getD 0 0&&&rawP.getD 1 0)&&&rawP.getD 5 0))|||((rawP.getD 1 0&&&rawP.getD 2 0)&&&rawP.getD 5 0))|||((rawP.getD 0 0&&&rawP.getD 3 0)&&&rawP.getD 5 0))|||((rawP.getD 0 0&&&rawP.getD 4 0)&&&rawP.getD 5 0))|||(((rawP.getD 2 0&&&rawP.getD 3 0)&&&rawP.getD 4 0)&&&rawP.getD 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok : EF&&&mz 0=tz 0:= by decide +kernel
lemma rawP_len : rawP.length=6:=rfl
lemma row_list (b : ℕ) : List.ofFn (fun v : Fin 6=>(rawP.getD v.val 0).testBit b)=rawP.map (fun x=>x.testBit b):= by
 apply List.ext_getElem
 . simp [rawP_len]
 . intro i h1 h2
   have : i < rawP.length:= by simpa using h2
   rw [List.getElem_ofFn,List.getElem_map,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem this];rfl
lemma f_bit (k : ℕ) : EF.testBit k=f (fun v : Fin 6=>(rawP.getD v.val 0).testBit k):= by
 simp only [f,EF,Nat.testBit_or,Nat.testBit_and]
 rfl
theorem bridge (D : PEqualNP.CircuitLowerBounds.Circuit) (hD : PEqualNP.MetaComplexity.FanInTwo D)
  (hf : ∀ y : Fin 6 -> Bool,D.eval (List.ofFn y)=f y) :
  Sol Z0 (mz 0) (tz 0) D.size (C (mz 0) (WZ [] 0)):= by
 obtain ⟨gates,out⟩:=D
 let row : ℕ -> Fin 6 -> Bool:=fun k v=>(rawP.getD v.val 0).testBit k
 let init : List ℕ:=rawP.map (·&&&mz 0)
 have hinit_sub : ∀ x∈init,x&&&mz 0=x:= by
  intro x hx
  simp only [init,List.mem_map] at hx
  obtain ⟨w,_,rfl⟩:=hx
  rw [Nat.and_assoc,Nat.and_self]
 have hinit_mem : ∀ x∈init,x∈C (mz 0) (WZ [] 0):= by
  intro x hx
  simp only [init,List.mem_map] at hx
  obtain ⟨w,hw,rfl⟩:=hx
  exact Or.inl ⟨w,by simp [rawL,hw],rfl⟩
 have hinit_bits : ∀ k,(mz 0).testBit k=true -> init.map (fun x=>x.testBit k)=List.ofFn (row k):= by
  intro k hk
  simp only [init,List.map_map,Function.comp_def,Nat.testBit_and,hk,Bool.and_true]
  rw [row_list]
 have hout : (ex (mz 0) gates init).getD out 0=tz 0:= by
  rw [← EF_ok]
  have hsub : ∀ x∈ex (mz 0) gates init,x&&&mz 0=x:=ex_sub (mz 0) hinit_sub
  have hsub':=getD_mem (S:={x | x&&&mz 0=x}) hsub (by simp) out
  apply Nat.eq_of_testBit_eq;intro k
  have e1:=congrArg (fun x=>x.testBit k) hsub'
  simp only [Nat.testBit_and] at e1
  rw [← e1,Nat.testBit_and]
  cases hk : (mz 0).testBit k with
  | false=>simp
  | true =>
   simp only [Bool.and_true]
   rw [← getD_map,ex_bit (mz 0) hk gates init hD,hinit_bits k hk]
   have h:=hf (row k)
   change (gates.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)])
    (List.ofFn (row k))).getD out false=f (row k) at h
   rw [h]
   exact (f_bit k).symm
 exact ex_sol (mz 0) gates init (C (mz 0) (WZ [] 0))
  hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
  hD ⟨out,hout⟩
theorem fanInTwo_of {gates : List Gate} {o : ℕ}
  (h : ∀ g∈gates,(g.op=GateOp.and∨g.op=GateOp.or∨g.op=GateOp.not)∧g.inputs.length ≤ 2) :
  FanInTwo ⟨gates,o⟩:= by
 intro g hg;obtain ⟨ho,hl⟩:=h g hg
 exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using ho,hl⟩
lemma ex_sol_not {T : ℕ} (m : ℕ) (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ),
  (∀ x∈w,x∈S) -> 0∈S -> m∈S →
  (∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length ≤ 2) →
  (∃ g∈gs,g.op=GateOp.not) →
  (∃ i,(ex m gs w).getD i 0=T) →
  Sol Z0 m T (gs.length - 1) S∨∃ t,1 ≤ t∧∃ S0 : Finset ℕ,(S0 : Set ℕ)⊆S∧Live Z0 m T gs.length t S0:= by
 induction gs with
 | nil=>intro _ _ _ _ _ _ hnot;simp at hnot
 | cons g gs ih =>
  intro w S hw h0 hm hg hnot hT
  have hgs:=fun x hx=>hg x (List.mem_cons_of_mem _ hx)
  have rd:=fun i=>getD_mem hw h0 i
  have hwm_stay : gv m w g∈S -> ∀ x∈w ++ [gv m w g],x∈S:=fun h x hx=>by
   simp only [List.mem_append,List.mem_singleton] at hx;rcases hx with hx | rfl;exact hw x hx;exact h
  have hwm_ins : ∀ x∈w ++ [gv m w g],x∈insert (gv m w g) S:=fun x hx=>by
   simp only [List.mem_append,List.mem_singleton] at hx;rcases hx with hx | rfl;exact Or.inr (hw x hx);exact Or.inl rfl
  obtain ⟨hop,hlen⟩:=hg g List.mem_cons_self
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  . have hnot' : ∃ g'∈gs,g'.op=GateOp.not:= by
     rcases hnot with ⟨g',hg',ho⟩;simp only [List.mem_cons] at hg';rcases hg' with rfl | hg';simp at ho;exact ⟨g',hg',ho⟩
    match l with
    | []=>exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.and,[]⟩]) S (hwm_stay hm) h0 hm hgs hT)
    | [i]=>exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.and,[i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
    | i :: j :: _ =>
     rcases ih (w ++ [gv m w ⟨.and,i :: j :: _⟩]) (insert (op false (w.getD i 0) (w.getD j 0)) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hnot' hT with hs | ⟨t,ht,S1,hS1,hl1⟩
     . exact Or.inl ((Sol.bi (d:=false) (rd i) (rd j) (al0 _ _ _) hs).mono (by cases gs<;>simp at hnot' ⊢) subset_rfl)
     . by_cases hz : op false (w.getD i 0) (w.getD j 0)∈S1
       . by_cases hab : w.getD i 0=w.getD j 0
         . have hsub : (S1 : Set ℕ)⊆S:=fun x hx=>(hS1 hx).elim (fun e=>by subst e;rw [hab,op_self];exact rd j) id
           exact Or.inl (hl1.sol.mono le_rfl hsub)
         . refine Or.inr ⟨t,ht,insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op false (w.getD i 0) (w.getD j 0)))),?_,Live.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hz])⟩
           intro x hx;simp at hx;rcases hx with rfl | rfl | ⟨h1,h2⟩;exact rd i;exact rd j;exact (hS1 h1).resolve_left h2
       . exact Or.inl (hl1.sol.mono le_rfl (fun x hx=>(hS1 hx).resolve_left (fun e=>hz (e▸hx))))
  . have hnot' : ∃ g'∈gs,g'.op=GateOp.not:= by
     rcases hnot with ⟨g',hg',ho⟩;simp only [List.mem_cons] at hg';rcases hg' with rfl | hg';simp at ho;exact ⟨g',hg',ho⟩
    match l with
    | []=>exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.or,[]⟩]) S (hwm_stay h0) h0 hm hgs hT)
    | [i]=>exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.or,[i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
    | i :: j :: _ =>
     rcases ih (w ++ [gv m w ⟨.or,i :: j :: _⟩]) (insert (op true (w.getD i 0) (w.getD j 0)) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hnot' hT with hs | ⟨t,ht,S1,hS1,hl1⟩
     . exact Or.inl ((Sol.bi (d:=true) (rd i) (rd j) (al0 _ _ _) hs).mono (by cases gs<;>simp at hnot' ⊢) subset_rfl)
     . by_cases hz : op true (w.getD i 0) (w.getD j 0)∈S1
       . by_cases hab : w.getD i 0=w.getD j 0
         . have hsub : (S1 : Set ℕ)⊆S:=fun x hx=>(hS1 hx).elim (fun e=>by subst e;rw [hab,op_self];exact rd j) id
           exact Or.inl (hl1.sol.mono le_rfl hsub)
         . refine Or.inr ⟨t,ht,insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op true (w.getD i 0) (w.getD j 0)))),?_,Live.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hz])⟩
           intro x hx;simp at hx;rcases hx with rfl | rfl | ⟨h1,h2⟩;exact rd i;exact rd j;exact (hS1 h1).resolve_left h2
       . exact Or.inl (hl1.sol.mono le_rfl (fun x hx=>(hS1 hx).resolve_left (fun e=>hz (e▸hx))))
  . match l with
    | []=>exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.not,[]⟩]) S (hwm_stay hm) h0 hm hgs hT)
    | i :: _ =>
     have go:=ex_sol m gs (w ++ [gv m w ⟨.not,i :: _⟩]) (insert (w.getD i 0^^^m) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hT
     obtain ⟨k,hk,t,S1,hS1,hl1⟩:=go.live
     by_cases hz : w.getD i 0^^^m∈S1
     . have hsub : ((insert (w.getD i 0) (S1.erase (w.getD i 0^^^m)) : Finset ℕ) : Set ℕ)⊆S:= by
        intro x hx;simp at hx;rcases hx with rfl | ⟨h1,h2⟩;exact rd i;exact (hS1 h1).resolve_left h2
       have hlu : Live Z0 m T (k+1) (t+1) (insert (w.getD i 0) (S1.erase (w.getD i 0^^^m))):=Live.un (by rwa [Finset.insert_erase hz])
       by_cases hkeq : k=gs.length
       . subst hkeq;exact Or.inr ⟨t+1,by omega,_,hsub,hlu⟩
       . exact Or.inl (hlu.sol.mono (by simp;omega) hsub)
     . exact Or.inl (hl1.sol.mono (by simp;omega) (fun x hx=>(hS1 hx).resolve_left (fun e=>hz (e▸hx))))
theorem bridge_not (gates : List Gate) (o : ℕ) (hD : FanInTwo ⟨gates,o⟩) (hnot : ∃ g∈gates,g.op=GateOp.not)
  (hf : ∀ y : Fin 6 -> Bool,Circuit.eval ⟨gates,o⟩ (List.ofFn y)=f y) :
  Sol Z0 (mz 0) (tz 0) (gates.length - 1) (C (mz 0) (WZ [] 0)) ∨
  ∃ t,1 ≤ t∧∃ S0 : Finset ℕ,(S0 : Set ℕ)⊆C (mz 0) (WZ [] 0)∧Live Z0 (mz 0) (tz 0) gates.length t S0:= by
 let row : ℕ -> Fin 6 -> Bool:=fun k v=>(rawP.getD v.val 0).testBit k
 let init : List ℕ:=rawP.map (·&&&mz 0)
 have hinit_sub : ∀ x∈init,x&&&mz 0=x:= by intro x hx;simp only [init,List.mem_map] at hx;obtain ⟨w,_,rfl⟩:=hx;rw [Nat.and_assoc,Nat.and_self]
 have hinit_mem : ∀ x∈init,x∈C (mz 0) (WZ [] 0):= by intro x hx;simp only [init,List.mem_map] at hx;obtain ⟨w,hw,rfl⟩:=hx;exact Or.inl ⟨w,by simp [rawL,hw],rfl⟩
 have hinit_bits : ∀ k,(mz 0).testBit k=true -> init.map (fun x=>x.testBit k)=List.ofFn (row k):= by intro k hk;simp only [init,List.map_map,Function.comp_def,Nat.testBit_and,hk,Bool.and_true];rw [row_list]
 have hout : (ex (mz 0) gates init).getD o 0=tz 0:= by
  rw [← EF_ok]
  have hsub : ∀ x∈ex (mz 0) gates init,x&&&mz 0=x:=ex_sub (mz 0) hinit_sub
  have hsub':=getD_mem (S:={x | x&&&mz 0=x}) hsub (by simp) o
  apply Nat.eq_of_testBit_eq;intro k
  have e1:=congrArg (fun x=>x.testBit k) hsub'
  simp only [Nat.testBit_and] at e1;rw [← e1,Nat.testBit_and]
  cases hk : (mz 0).testBit k with
  | false=>simp
  | true =>
   simp only [Bool.and_true];rw [← getD_map,ex_bit (mz 0) hk gates init hD,hinit_bits k hk]
   have h:=hf (row k)
   change (gates.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun i=>w.getD i false)]) (List.ofFn (row k))).getD o false=f (row k) at h
   rw [h];exact (f_bit k).symm
 exact ex_sol_not (mz 0) gates init (C (mz 0) (WZ [] 0)) hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl)) hD hnot ⟨o,hout⟩
section sixin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 -> Bool) -> Bool:=fun x=>Nat.testBit (4276808424 * 2 ^ 32+3974162592) (∑ i : Fin 6,if x i then 2 ^ (i : ℕ) else 0)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem f_target : ∀ x : Fin 6 -> Bool,f x=target x:= by
 decide +kernel
def witness : Circuit :=
 ⟨[⟨.or,[0,4]⟩,⟨.or,[3,6]⟩,⟨.and,[2,7]⟩,⟨.and,[3,6]⟩,⟨.or,[0,2]⟩,⟨.and,[5,10]⟩,⟨.or,[2,4]⟩,⟨.and,[0,12]⟩,⟨.or,[1,13]⟩,⟨.or,[8,11]⟩,⟨.and,[14,15]⟩,⟨.or,[1,11]⟩,⟨.and,[9,17]⟩,⟨.or,[16,18]⟩],19⟩
theorem witness_mono : Monotone2 witness:= by
 simp [Monotone2,witness]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 6 -> Bool,witness.eval (List.ofFn x)=target x:= by
 decide +kernel
theorem solve (s : ℕ) (h : HasCircuitSize 6 target s) :
  ∃ D : Circuit,Monotone2 D∧D.size ≤ s∧∀ x : Fin 6 -> Bool,D.eval (List.ofFn x)=target x:= by
 obtain ⟨⟨gates,o⟩,fits,size,computes⟩:=h
 have hsz : Circuit.size ⟨gates,o⟩=gates.length:=rfl
 have hws : witness.size=14:=rfl
 have hf : ∀ y : Fin 6 -> Bool,Circuit.eval ⟨gates,o⟩ (List.ofFn y)=f y:=fun y=>(computes y).trans (f_target y).symm
 by_cases hnot : ∃ g∈gates,g.op=GateOp.not
 . have hge : 14 ≤ gates.length:= by
    by_contra hlt
    by_cases hlt2 : gates.length < 13
    . exact iroot gates.length hlt2 (bridge ⟨gates,o⟩ fits hf)
    . have heq : gates.length=13:= by omega
      rcases bridge_not gates o fits hnot hf with hsol | ⟨t,ht1,S0,hS0,hl0⟩
      . exact iroot (gates.length - 1) (by omega) hsol
      . rw [heq] at hl0;exact iroot_pos ht1 hS0 hl0
   exact ⟨witness,witness_mono,by omega,witness_eval⟩
 . refine ⟨⟨gates,o⟩,fun g hg=>?_,size,computes⟩
   obtain ⟨ho,hl⟩:=fits g hg
   change g.op=GateOp.and∨g.op=GateOp.or∨g.op=GateOp.not at ho
   have hmono : g.op=GateOp.and∨g.op=GateOp.or:= by
    rcases ho with h | h | h
    . exact Or.inl h
    . exact Or.inr h
    . exact (hnot ⟨g,hg,h⟩).elim
   exact ⟨hmono,hl⟩
end sixin
end PEqualNP.Outside.L_meta_45564
theorem PEqualNP.Outside.L_meta_45564 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276808424 * 2 ^ 32 + 3974162592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276808424 * 2 ^ 32 + 3974162592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
 exact PEqualNP.Outside.L_meta_45564.solve
