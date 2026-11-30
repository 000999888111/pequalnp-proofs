import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_89155
open Nat (beq land ble lor add pred shiftRight shiftLeft eq_of_beq_eq_true eq_of_testBit_eq ble_eq_true_of_le le_of_ble_eq_true testBit_and testBit_or testBit_xor testBit_shiftRight beq_refl beq_eq mod_lt find find_spec find_min')
open List (all_eq_true any_eq_true mem_cons mem_map mem_map_of_mem mem_of_mem_filter mem_filter mem_append mem_append_left mem_singleton mem_toFinset mem_range mem_cons_of_mem not_mem_nil map_cons map_map map_nil map_append nodup_cons flatMap_cons filter_cons filter_sublist pairwise_cons pairwise_map length_map length_cons append_assoc ofFn getD_eq_getElem?_getD getElem?_eq_getElem getElem?_map)
open Bool (and_eq_true or_eq_true not_eq_true' eq_false_iff cond_eq_ite)
open Finset (mem_insert mem_insert_of_mem mem_image mem_coe mem_erase card_insert_of_notMem card_insert_le card_le_card card_pos image_insert insert_erase insert_eq_of_mem filter_insert coe_insert insert_comm subset_insert)
open Set (mem_insert_iff subset_union_right)
variable {R : ℕ→ℕ}
def op (d:Bool) (a b:ℕ):ℕ:=bif d then a|||b else a&&&b
lemma opC (d:Bool) (a b:ℕ):op d a b=op d b a:=by
 cases d<;>simp [op,Nat.and_comm,Nat.or_comm]
lemma opB (d:Bool) (a b i:ℕ):(op d a b).testBit i =
 bif d then a.testBit i||b.testBit i else a.testBit i&&b.testBit i:=by
 cases d<;>simp [op]
lemma op_self (d:Bool) (a:ℕ):op d a a=a:=by cases d<;>simp [op]
def Al (R:ℕ→ℕ) (d:Bool) (a b:ℕ):Prop:=(R a&&&R b)≤(bif d then 1 else 0)
lemma Al.symm {d:Bool} {a b:ℕ} (h:Al R d a b):Al R d b a:=by unfold Al at *;rwa [Nat.and_comm]
def Z0:ℕ→ℕ:=λ _=>0
lemma al0 (d:Bool) (a b:ℕ):Al Z0 d a b:=by simp [Al,Z0]
inductive Sol (R:ℕ→ℕ) (m T:ℕ):ℕ→Set ℕ→Prop
 | done {q:ℕ} {S:Set ℕ}:T∈S→Sol R m T q S
 | un {q:ℕ} {S:Set ℕ} {a:ℕ}:a∈S→Sol R m T q (insert (a^^^m) S)→Sol R m T (q+1) S
 | bi {q:ℕ} {S:Set ℕ} {d:Bool} {a b:ℕ}:a∈S -> b∈S→Al R d a b →
  Sol R m T q (insert (op d a b) S)→Sol R m T (q+1) S
lemma Sol.mono {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S):
 ∀{q':ℕ} {S':Set ℕ},q≤q'→S⊆S'→Sol R m T q' S':=by
 induction h with
 | done h=>intro q' S' _ hs;exact .done (hs h)
 | un h _ ih=>
  intro q' S' hq hs
  obtain ⟨r,rfl⟩:∃r,q'=r+1:=⟨q'-1,by omega⟩
  exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
 | bi h1 h2 ha _ ih=>
  intro q' S' hq hs
  obtain ⟨r,rfl⟩:∃r,q'=r+1:=⟨q'-1,by omega⟩
  exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
lemma Sol.rel {R':ℕ→ℕ} {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S) (hR:∀d a b,Al R d a b→Al R' d a b):Sol R' m T q S:=by
 induction h with
 | done h=>exact .done h
 | un h _ ih=>exact .un h ih
 | bi h1 h2 ha _ ih=>exact .bi h1 h2 (hR _ _ _ ha) ih
inductive Stp (m T:ℕ):ℕ→ℕ→Set ℕ→Prop
 | done {S}:T∈S→Stp m T 0 0 S
 | un {q u S a}:a∈S→Stp m T q u (insert (a^^^m) S)→Stp m T (q+1) (u+1) S
 | bi {q u S d a b}:a∈S -> b∈S→Stp m T q u (insert (op d a b) S)→Stp m T (q+1) u S
lemma Stp.widen {m T q u S} (h:Stp m T q u S):
 ∀{S'},S⊆S'→Stp m T q u S':=by
 induction h with
 | done h=>intro _ hs;exact .done (hs h)
 | un ha _ ih=>intro _ hs;exact .un (hs ha) (ih (Set.insert_subset_insert hs))
 | bi ha hb _ ih=>intro _ hs;exact .bi (hs ha) (hs hb) (ih (Set.insert_subset_insert hs))
lemma Stp.sol {m T q u S} (h:Stp m T q u S):Sol Z0 m T q S:=by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb (al0 _ _ _) ih
def NSh (m T k t:ℕ) (S:Set ℕ):Prop:=
 ∀q u,u≤t -> q < k -> q+t≤k+u→¬ Stp m T q u S
lemma NSh.of_sol {m T k t:ℕ} {S:Set ℕ} (h:∀q < k,¬ Sol Z0 m T q S):NSh m T k t S:=
 λ q _ _ hq _ hs=>h q hq hs.sol
lemma NSh.mono {m T k t:ℕ} {S S':Set ℕ} (h:NSh m T k t S') (hs:S⊆S'):NSh m T k t S:=
 λ q u hu hq hqt st=>h q u hu hq hqt (st.widen hs)
inductive Live (R:ℕ→ℕ) (m T:ℕ):ℕ→ℕ→Finset ℕ→Prop
 | stop:Live R m T 0 0 {T}
 | un {k t:ℕ} {a:ℕ} {U:Finset ℕ}:Live R m T k t (insert (a^^^m) U) →
  Live R m T (k+1) (t+1) (insert a U)
 | bi {k t:ℕ} {d:Bool} {a b:ℕ} {U:Finset ℕ}:a≠b→Al R d a b→Live R m T k t (insert (op d a b) U) →
  Live R m T (k+1) t (insert a (insert b U))
lemma Live.sol {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):Sol Z0 m T k (S:Set ℕ):=by
 induction h with
 | stop=>exact .done (by simp)
 | @un k t a U _ ih=>
  refine .un (a:=a) (by simp) (ih.mono le_rfl ?_)
  intro x hx;simp at hx ⊢;tauto
 | @bi k t d a b U _ _ _ ih=>
  refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
  intro x hx;simp at hx ⊢;tauto
lemma Live.steps {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):Stp m T k t (S:Set ℕ):=by
 induction h with
 | stop=>exact .done (by simp)
 | @un k t a U _ ih=>
  refine .un (a:=a) (by simp) (ih.widen ?_)
  intro x hx;simp at hx ⊢;tauto
 | @bi k t d a b U _ _ _ ih=>
  refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (ih.widen ?_)
  intro x hx;simp at hx ⊢;tauto
lemma Sol.live {m T q:ℕ} {S:Set ℕ} (h:Sol R m T q S):
 ∃k≤q,∃t,∃S0:Finset ℕ,(S0:Set ℕ)⊆S∧Live R m T k t S0:=by
 induction h with
 | @done q S h=>exact ⟨0,by omega,0,{T},by simpa using h,.stop⟩
 | @un q S a ha _ ih=>
  obtain ⟨k,hk,t,S1,hs,hl⟩:=ih
  by_cases hg:a^^^m∈S1
  . refine ⟨k+1,by omega,t+1,insert a (S1.erase (a^^^m)),?_,.un (by rwa [insert_erase hg])⟩
    intro x hx
    simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    . exact ha
    . exact (hs h1).resolve_left h2
  . exact ⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e▸hx)),hl⟩
 | @bi q S d a b ha hb hal _ ih=>
  obtain ⟨k,hk,t,S1,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  . by_cases hab:a=b
    . subst hab;rw [op_self] at hs
      exact ⟨k,by omega,t,S1,λ x hx=>(hs hx).elim (λ e=>e▸ha) id,hl⟩
    refine ⟨k+1,by omega,t,insert a (insert b (S1.erase (op d a b))),?_,.bi hab hal (by rwa [insert_erase hg])⟩
    intro x hx
    simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    . exact ha
    . exact hb
    . exact (hs h1).resolve_left h2
  . exact ⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e▸hx)),hl⟩
def C (m:ℕ) (S:Set ℕ):Set ℕ:=S∪{0,m}
lemma Cm_ {m:ℕ} {S S':Set ℕ} (h:S⊆S'):C m S⊆C m S':=Set.union_subset_union_left _ h
lemma sC (m:ℕ) (S:Set ℕ):S⊆C m S:=Set.subset_union_left
def Un (m a:ℕ) (S S':Finset ℕ):Prop:=∃U,S=insert a U∧S'=insert (a^^^m) U
def Bi (R:ℕ→ℕ) (d:Bool) (a b:ℕ) (S S':Finset ℕ):Prop:=
 a≠b∧∃U,S=insert a (insert b U)∧S'=insert (op d a b) U∧Al R d a b
lemma Un.live {m T a k t:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hl:Live R m T k t S'):
 Live R m T (k+1) (t+1) S:=by obtain ⟨U,rfl,rfl⟩:=h;exact .un hl
lemma Bi.live {m T a b k t:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hl:Live R m T k t S'):
 Live R m T (k+1) t S:=by obtain ⟨hab,U,rfl,rfl,hal⟩:=h;exact .bi hab hal hl
lemma Bi.symm {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S'):Bi R d b a S S':=by
 obtain ⟨hab,U,rfl,rfl,hal⟩:=h
 exact ⟨hab.symm,U,insert_comm _ _ _,by rw [opC],hal.symm⟩
lemma Un.sub {m a:ℕ} {S S':Finset ℕ} (h:Un m a S S'):a∈S∧S'⊆insert (a^^^m) S:=by
 obtain ⟨U,rfl,rfl⟩:=h
 exact ⟨by simp,Finset.insert_subset_insert _ (subset_insert _ _)⟩
lemma Bi.sub {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S'):
 a∈S∧b∈S∧S'⊆insert (op d a b) S:=by
 obtain ⟨_,U,rfl,rfl,_⟩:=h
 refine ⟨by simp,by simp,Finset.insert_subset_insert _ ?_⟩
 intro x hx;simp [hx]
def Min (R:ℕ→ℕ) (m T k t:ℕ) (S:Finset ℕ):Prop:=Live R m T k t S∧NSh m T k t (C m S)
lemma Un.steps {m T a q u:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hs:Stp m T q u (C m S')):
 Stp m T (q+1) (u+1) (C m S):=by
 obtain ⟨ha,hsub⟩:=h.sub
 refine .un (a:=a) (sC _ _ (by simpa using ha)) (hs.widen ?_)
 intro x hx
 rcases hx with hx|hx
 . have:=hsub hx;simp at this
   rcases this with rfl|h'
   . exact Or.inl rfl
   . exact Or.inr (Or.inl h')
 . exact Or.inr (Or.inr hx)
lemma Bi.steps {m T a b q u:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hs:Stp m T q u (C m S')):
 Stp m T (q+1) u (C m S):=by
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
 (hm:NSh m T (k+1) (t+1) (C m S)):Min R m T k t S':=
 ⟨hl,λ q u hu hq hqt hs=>hm (q+1) (u+1) (by omega) (by omega) (by omega) (h.steps hs)⟩
lemma Bi.min {m T a b k t:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hl:Live R m T k t S')
 (hm:NSh m T (k+1) t (C m S)):Min R m T k t S':=
 ⟨hl,λ q u hu hq hqt hs=>hm (q+1) u hu (by omega) (by omega) (h.steps hs)⟩
lemma Un.fresh {m T a k t:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hl:Live R m T k t S')
 (hm:NSh m T (k+1) (t+1) (C m S)):a^^^m∉C m S:=by
 intro hg
 apply hm k t (by omega) (by omega) (by omega)
 refine hl.steps.widen λ x hx=>?_
 have:=h.sub.2 hx;simp at this
 rcases this with rfl|h'
 . exact hg
 . exact Or.inl h'
lemma Bi.fresh {m T a b k t:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hl:Live R m T k t S')
 (hm:NSh m T (k+1) t (C m S)):op d a b∉C m S:=by
 intro hg
 apply hm k t le_rfl (by omega) (by omega)
 refine hl.steps.widen λ x hx=>?_
 have:=h.sub.2.2 hx;simp at this
 rcases this with rfl|h'
 . exact hg
 . exact Or.inl h'
lemma Min.size {m T:ℕ}:∀{k t:ℕ} {S:Finset ℕ},Min R m T k t S→S.card+t≤k+1∧t≤k:=by
 intro k t S ⟨hl,hm⟩
 induction hl with
 | stop=>simp
 | @un k t a U hl ih=>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  have ih:=ih (hu.min hl hm).2
  have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
  have h1:=card_insert_le a U
  rw [card_insert_of_notMem hf] at ih;omega
 | @bi k t d a b U hab hal hl ih=>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  have ih:=ih (hu.min hl hm).2
  have hf:op d a b∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
  have h1:=card_insert_le a (insert b U)
  have h2:=card_insert_le b U
  rw [card_insert_of_notMem hf] at ih;omega
def phi (a n:ℕ) (X:Finset ℕ):Finset ℕ:=insert a (X.erase n)
lemma phi_un {m a n c:ℕ} {X X':Finset ℕ} (h:Un m c X X') (h1:c≠n) (h2:c^^^m≠n):
 Un m c (phi a n X) (phi a n X'):=by
 obtain ⟨U,rfl,rfl⟩:=h
 refine ⟨insert a (U.erase n),?_,?_⟩<;>ext x<;>simp [phi]<;>grind
lemma phi_bi {a n b c:ℕ} {d:Bool} {X X':Finset ℕ} (h:Bi R d b c X X') (h1:b≠n) (h2:c≠n)
 (h3:op d b c≠n):Bi R d b c (phi a n X) (phi a n X'):=by
 obtain ⟨hab,U,rfl,rfl,hal⟩:=h
 refine ⟨hab,insert a (U.erase n),?_,?_,hal⟩<;>ext x<;>simp [phi]<;>grind
lemma phi_back {m a:ℕ} {X:Finset ℕ} (h:a^^^m∈X):Un m a (phi a (a^^^m) X) X:=
 ⟨X.erase (a^^^m),rfl,by rw [insert_erase h]⟩
lemma phi_start {m a:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hn:a^^^m∉S):phi a (a^^^m) S'=S:=by
 obtain ⟨U,rfl,rfl⟩:=h
 simp at hn
 simp [phi,hn.2]
lemma un_keep {m c n:ℕ} {X X':Finset ℕ} (h:Un m c X X') (hn:n∈X) (h1:c≠n):n∈X':=by
 obtain ⟨U,rfl,rfl⟩:=h
 simp at hn ⊢;exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n:ℕ} {d:Bool} {X X':Finset ℕ} (h:Bi R d b c X X') (hn:n∈X) (h1:b≠n)
 (h2:c≠n):n∈X':=by
 obtain ⟨_,U,rfl,rfl,_⟩:=h
 simp at hn ⊢;rcases hn with h|h|h
 . exact absurd h.symm h1
 . exact absurd h.symm h2
 . exact Or.inr h
lemma fMv {m T:ℕ}:∀(k t:ℕ) (S:Finset ℕ),Min R m T k t S -> 2≤S.card →
 (∃k0 d a b S1,k=k0+1∧Bi R d a b S S1∧Live R m T k0 t S1) ∨
 (∃k0 t0 a d c S1 S2,k=k0+2∧t=t0+1∧Un m a S S1∧Bi R d (a^^^m) c S1 S2∧Live R m T k0 t0 S2) ∨
 (∃k0 t0 a a' d S1 S2 S3,k=k0+3∧t=t0+2∧Un m a S S1∧a'≠a^^^m∧Un m a' S1 S2 ∧
  Bi R d (a^^^m) (a'^^^m) S2 S3∧Live R m T k0 t0 S3):=by
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih=>
 intro t S hS hc
 obtain ⟨hl,hm⟩:=hS
 cases hl with
 | stop=>simp at hc
 | @bi k t d a b U hab hal hl=>exact Or.inl ⟨k,d,a,b,_,rfl,⟨hab,U,rfl,rfl,hal⟩,hl⟩
 | @un k t a U hl=>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  have hf:=hu.fresh hl hm
  have hn:a^^^m∉insert a U:=λ h=>hf (sC _ _ (by simpa using h))
  have hmin:=hu.min hl hm
  have hxx:∀c:ℕ,c^^^m^^^m=c:=λ c=>by simp
  have hc':2≤(insert (a^^^m) U).card:=by
   have h1:=card_insert_le a U
   rw [card_insert_of_notMem (λ h=>hn (by simp [h]))];omega
  generalize hS1:insert (a^^^m) U=S1 at *
  have hnS1:a^^^m∈S1:=by rw [← hS1];simp
  have hst:=phi_start hu hn
  have dbl:∀{c k2 t2 S2},Un m c S1 S2→Live R m T k2 t2 S2 -> k=k2+1 -> t=t2+1 -> c≠a^^^m∧c^^^m≠a^^^m:=by
   intro c k2 t2 S2 h2 hl2 hk ht'
   constructor
   . rintro rfl
     have hsub:=h2.sub.2
     rw [hxx] at hsub
     apply hm (k2+1) (t2+1) (by omega) (by omega) (by omega)
     refine .un (a:=a) (sC _ _ (by simp)) (hl2.steps.widen λ x hx=>?_)
     have h3:=hsub hx
     have h4:x∈insert a (insert (a^^^m) U):=by rw [hS1];exact h3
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
    have n3:c'≠a^^^m:=by
     rintro rfl
     have hsub:=h2.sub.2
     rw [hxx] at hsub
     obtain ⟨hcS,hsub1⟩:=h1.sub
     have hcS':c∈insert a U:=by
      have:c∈insert (a^^^m) U:=by rw [hS1];exact hcS
      simp at this ⊢;exact Or.inr (this.resolve_left n1)
     apply hm (k0+1+1+1) (t0+2) (by omega) (by omega) (by omega)
     refine .un (a:=a) (sC _ _ (by simp)) (.un (a:=c) (Or.inr (sC _ _ (by simpa using hcS'))) (hb1.steps.widen λ x hx=>?_))
     have h3:x=a∨x=c^^^m∨x∈S1:=by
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
lemma and_op (d:Bool) (a b n:ℕ):op d a b&&&n=op d (a&&&n) (b&&&n):=by
 apply eq_of_testBit_eq;intro i
 cases d<;>simp [opB]<;>grind
lemma and_neg {m n:ℕ} (hn:n&&&m=n) (a:ℕ):(a^^^m)&&&n=(a&&&n)^^^n:=by
 apply eq_of_testBit_eq;intro i
 have:=congrArg (λ x=>x.testBit i) hn
 simp at this ⊢
 grind
abbrev Cst (n x:ℕ):Prop:=x&&&n=0∨x&&&n=n
def Im (n:ℕ) (S:Finset ℕ):Set ℕ:=(λ x=>x&&&n) '' (S:Set ℕ)
lemma Imm {n x:ℕ} {S:Finset ℕ} (h:x∈S):x&&&n∈C n (Im n S):=Or.inl ⟨x,by simpa using h,rfl⟩
lemma Cst_mem {n x:ℕ} {S:Set ℕ} (h:Cst n x):x&&&n∈C n S:=by
 rcases h with h|h<;>simp [C,h]
lemma Cst_neg {m n a:ℕ} (hn:n&&&m=n):Cst n (a^^^m)↔Cst n a:=by
 unfold Cst;rw [and_neg hn]
 constructor
 . rintro (h|h)
   . right;have:=congrArg (·^^^n) h;simpa using this
   . left;have:=congrArg (·^^^n) h;simpa using this
 . rintro (h|h)<;>simp [h]
lemma op_cst {n a b:ℕ} (d:Bool) (ha:Cst n a):
 op d a b&&&n=0∨op d a b&&&n=n∨op d a b&&&n=b&&&n:=by
 rw [and_op]
 rcases ha with h|h<;>rw [h]<;>cases d
 . left;simp [op]
 . right;right;simp [op]
 . right;right;apply eq_of_testBit_eq;intro i;simp [op]
 . right;left;apply eq_of_testBit_eq;intro i;simp [op]
lemma op_cst2 {n a b:ℕ} (d:Bool) (ha:Cst n a) (hb:Cst n b):Cst n (op d a b):=by
 rcases op_cst (b:=b) d ha with h|h|h
 . exact Or.inl h
 . exact Or.inr h
 . unfold Cst at hb ⊢;rw [h];exact hb
lemma op_cst_mem {n a b:ℕ} {S:Finset ℕ} (d:Bool) (h:Cst n a∨Cst n b) (ha:a∈S) (hb:b∈S):
 op d a b&&&n∈C n (Im n S):=by
 rcases h with h|h
 . rcases op_cst (b:=b) d h with e|e|e<;>rw [e]
   . simp [C]
   . simp [C]
   . exact Imm hb
 . rw [opC]
   rcases op_cst (b:=a) d h with e|e|e<;>rw [e]
   . simp [C]
   . simp [C]
   . exact Imm ha
lemma CIs {n g:ℕ} {S S':Finset ℕ} {Q:Set ℕ} (h:S'⊆insert g S) (hg:g&&&n∈Q)
 (hQ:C n (Im n S)⊆Q):C n (Im n S')⊆Q:=by
 rintro x (⟨y,hy,rfl⟩|hx)
 . have:=h hy;simp at this
   rcases this with rfl|h'
   . exact hg
   . exact hQ (Imm h')
 . exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n&&&m=n)
include hn
lemma Un.im {a q:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))):
 Sol Z0 n (T&&&n) (q+1) (C n (Im n S)):=by
 obtain ⟨ha,hsub⟩:=h.sub
 refine .un (Imm ha) (hs.mono le_rfl (CIs hsub ?_ (Set.subset_insert _ _)))
 rw [and_neg hn];exact Or.inl rfl
omit hn in
lemma Bi.im {a b q:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))):
 Sol Z0 n (T&&&n) (q+1) (C n (Im n S)):=by
 obtain ⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (Imm ha) (Imm hb) (al0 _ _ _) (hs.mono le_rfl (CIs hsub ?_ (Set.subset_insert _ _)))
 rw [and_op];exact Or.inl rfl
lemma Un.kill {a q:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hc:Cst n a) (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))):
 Sol Z0 n (T&&&n) q (C n (Im n S)):=
 hs.mono le_rfl (CIs h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hc:Cst n a∨Cst n b)
 (hs:Sol Z0 n (T&&&n) q (C n (Im n S'))):Sol Z0 n (T&&&n) q (C n (Im n S)):=
 hs.mono le_rfl (CIs h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0:T&&&n≠0) (hT1:T&&&n≠n) {k t:ℕ} {S:Finset ℕ} (h:Min R m T k t S):
 ∃q,q+(S.filter (Cst n)).card≤k∧Sol Z0 n (T&&&n) q (C n (Im n S)):=by
 obtain ⟨hl,hm⟩:=h
 induction hl with
 | stop=>
  refine ⟨0,?_,.done (Imm (by simp))⟩
  rw [Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx
  rintro (h|h);exacts [hT0 h,hT1 h]
 | @un k t a U hl ih=>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  obtain ⟨q,hq,hs⟩:=ih (hu.min hl hm).2
  have h1:(U.filter (Cst n)).card≤((insert (a^^^m) U).filter (Cst n)).card:=
   card_le_card (Finset.filter_subset_filter _ (subset_insert _ _))
  by_cases hc:Cst n a
  . refine ⟨q,?_,hu.kill hn hc hs⟩
    rw [filter_insert,ite_eq_left hc]
    have:=card_insert_le a (U.filter (Cst n));omega
  . refine ⟨q+1,?_,hu.im hn hs⟩
    rw [filter_insert,ite_eq_right hc];omega
 | @bi k t d a b U hab hal hl ih=>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  obtain ⟨q,hq,hs⟩:=ih (hu.min hl hm).2
  have hf:op d a b∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
  have h1:(U.filter (Cst n)).card≤((insert (op d a b) U).filter (Cst n)).card:=
   card_le_card (Finset.filter_subset_filter _ (subset_insert _ _))
  have ca:=card_insert_le a (U.filter (Cst n))
  have cb:=card_insert_le b (U.filter (Cst n))
  by_cases hca:Cst n a
  . refine ⟨q,?_,hu.kill (Or.inl hca) hs⟩
    rw [filter_insert,ite_eq_left hca,filter_insert]
    by_cases hcb:Cst n b
    . rw [ite_eq_left hcb]
      rw [filter_insert,ite_eq_left (op_cst2 d hca hcb),card_insert_of_notMem (by simp [hf])] at hq
      have:=card_insert_le a (insert b (U.filter (Cst n)));omega
    . rw [ite_eq_right hcb];omega
  . rw [filter_insert,ite_eq_right hca,filter_insert]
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
 (hs:Stp n (T&&&n) q u (C n (Im n S'))):Stp n (T&&&n) (q+1) (u+1) (C n (Im n S)):=by
 obtain ⟨ha,hsub⟩:=h.sub
 refine .un (Imm ha) (hs.widen (CIs hsub ?_ (Set.subset_insert _ _)))
 rw [and_neg hn];exact Or.inl rfl
omit hn in
lemma Bi.stepIm {a b q u:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S')
 (hs:Stp n (T&&&n) q u (C n (Im n S'))):Stp n (T&&&n) (q+1) u (C n (Im n S)):=by
 obtain ⟨ha,hb,hsub⟩:=h.sub
 refine .bi (d:=d) (Imm ha) (Imm hb) (hs.widen (CIs hsub ?_ (Set.subset_insert _ _)))
 rw [and_op];exact Or.inl rfl
lemma Un.stepKill {a q u:ℕ} {S S':Finset ℕ} (h:Un m a S S') (hc:Cst n a)
 (hs:Stp n (T&&&n) q u (C n (Im n S'))):Stp n (T&&&n) q u (C n (Im n S)):=
 hs.widen (CIs h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.stepKill {a b q u:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hc:Cst n a∨Cst n b)
 (hs:Stp n (T&&&n) q u (C n (Im n S'))):Stp n (T&&&n) q u (C n (Im n S)):=
 hs.widen (CIs h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.projectCount (hT0:T&&&n≠0) (hT1:T&&&n≠n) {k t:ℕ} {S:Finset ℕ} (h:Min R m T k t S):
 ∃q u,u≤t∧q+(S.filter (Cst n)).card+t≤k+u∧Stp n (T&&&n) q u (C n (Im n S)):=by
 obtain ⟨hl,hm⟩:=h
 induction hl with
 | stop=>
  refine ⟨0,0,le_rfl,?_,.done (Imm (by simp))⟩
  rw [Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx
  rintro (h|h);exacts [hT0 h,hT1 h]
 | @un k t a U hl ih=>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  obtain ⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2
  have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
  have h1:(U.filter (Cst n)).card≤((insert (a^^^m) U).filter (Cst n)).card:=
   card_le_card (Finset.filter_subset_filter _ (subset_insert _ _))
  by_cases hc:Cst n a
  . refine ⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩
    rw [filter_insert,ite_eq_left ((Cst_neg hn).2 hc),card_insert_of_notMem (by simp [hf])] at hq
    rw [filter_insert,ite_eq_left hc]
    have:=card_insert_le a (U.filter (Cst n));omega
  . refine ⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩
    rw [filter_insert,ite_eq_right hc];omega
 | @bi k t d a b U hab hal hl ih=>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  obtain ⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2
  have hf:op d a b∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
  have h1:(U.filter (Cst n)).card≤((insert (op d a b) U).filter (Cst n)).card:=
   card_le_card (Finset.filter_subset_filter _ (subset_insert _ _))
  have ca:=card_insert_le a (U.filter (Cst n))
  have cb:=card_insert_le b (U.filter (Cst n))
  by_cases hca:Cst n a
  . refine ⟨q,u,hu',?_,hu.stepKill (Or.inl hca) hs⟩
    rw [filter_insert,ite_eq_left hca,filter_insert]
    by_cases hcb:Cst n b
    . rw [ite_eq_left hcb]
      rw [filter_insert,ite_eq_left (op_cst2 d hca hcb),card_insert_of_notMem (by simp [hf])] at hq
      have:=card_insert_le a (insert b (U.filter (Cst n)));omega
    . rw [ite_eq_right hcb];omega
  . rw [filter_insert,ite_eq_right hca,filter_insert]
    by_cases hcb:Cst n b
    . refine ⟨q,u,hu',?_,hu.stepKill (Or.inr hcb) hs⟩
      rw [ite_eq_left hcb];omega
    . refine ⟨q+1,u,hu',?_,hu.stepIm hs⟩
      rw [ite_eq_right hcb];omega
end countProjection
lemma Min.proper {m T k t:ℕ} (hT:T&&&m=T) (hT0:T≠0) (hT1:T≠m) {S:Finset ℕ} (hS:∀x∈S,x&&&m=x)
 (h:Min R m T k t S):0∉S∧m∉S:=by
 obtain ⟨q,u,hu,hq,hs⟩:=h.projectCount (n:=m) (by simp) (by rwa [hT]) (by rwa [hT])
 have hi:Im m S=(S:Set ℕ):=by
  ext x;constructor
  . rintro ⟨y,hy,rfl⟩;have:=hS y hy;simp only;rw [this];exact hy
  . intro hx;exact ⟨x,hx,hS x hx⟩
 rw [hi,hT] at hs
 have key:∀x∈S,¬ Cst m x:=by
  intro x hx hc
  have:0 < (S.filter (Cst m)).card:=card_pos.2 ⟨x,by simp [hx,hc]⟩
  exact h.2 q u hu (by omega) (by omega) hs
 exact ⟨λ h0=>key 0 h0 (Or.inl (by simp)),λ h1=>key m h1 (Or.inr (by simp))⟩
def sepb (N:ℕ) (d:Bool) (w i:ℕ):Bool:=
 bif d then xor (w.testBit i) (w.testBit (N+i)) else w.testBit i&&!w.testBit (N+i)
def pos' (t:ℕ):Bool:=decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i=true) (m2 : m.testBit (N+i)=true)
 (t1:T.testBit i=true) (t2:T.testBit (N+i)=false)
include t1 t2 m1 m2
lemma Live.cov {k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):∃w∈S,sepb N (pos' t) w i=true:=by
 induction h with
 | stop=>exact ⟨T,by simp,by simp [sepb,pos',t1,t2]⟩
 | @un k t a U _ ih=>
  obtain ⟨w,hw,hs⟩:=ih
  have weak:sepb N true w i=true:=by
   revert hs;cases pos' t<;>simp [sepb]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
  simp at hw
  rcases hw with rfl|hw
  . refine ⟨a,by simp,?_⟩
    revert weak;simp [sepb,pos',m1,m2]
  . exact ⟨w,by simp [hw],by simpa [pos'] using weak⟩
 | @bi k t d a b U _ _ _ ih=>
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
def Uq (N:ℕ) (e:Bool) (S:Finset ℕ) (a i:ℕ):Prop:=
 sepb N e a i=true∧∀c∈S,c≠a -> sepb N e c i=false
lemma sepb_weak {N w i:ℕ} (e:Bool) (h:sepb N e w i=true):sepb N true w i=true:=by
 revert h;cases e<;>simp [sepb]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
section rect
variable {N m T : ℕ}
def Lg (N m T i:ℕ):Prop:=m.testBit i=true∧m.testBit (N+i)=true∧T.testBit i=true∧T.testBit (N+i)=false
lemma bi_uq {a b k t c i:ℕ} {d e:Bool} {U:Finset ℕ} (he:e=true∨e=pos' t) (hl:Live R m T k t (insert (op d a b) U))
 (ha:a∉U) (hb:b∉U) (hi:Lg N m T i)
 (hc:c∈insert a (insert b U)) (h:Uq N e (insert a (insert b U)) c i):
 Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain ⟨w,hw,hs⟩:=hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
 have hs:sepb N e w i=true:=by
  rcases he with rfl|rfl
  . exact sepb_weak _ hs
  . exact hs
 by_cases hcc:c=a∨c=b
 . rw [ite_eq_left hcc]
   have hU:∀x∈U,sepb N e x i=false:=by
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
 (hc:c∈insert a U) (h:Uq N true (insert a U) c i):
 Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 have hn:sepb N true (a^^^m) i=sepb N true a i:=by simp [sepb,hi.1,hi.2.1]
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
lemma phm {x y g c:ℕ} {U:Finset ℕ} (hc:c∈insert x (insert y U)):
 (if c=x∨c=y then g else c)∈insert g U:=by
 split_ifs with h
 . simp
 . simp only [mem_insert] at hc ⊢;tauto
lemma phi_ne {x y g a b:ℕ} {U:Finset ℕ} (hg:g∉U) (ha:a∈insert x (insert y U)) (hb:b∈insert x (insert y U))
 (hab:a≠b) (h:¬ ((a=x∨a=y)∧(b=x∨b=y))):
 (if a=x∨a=y then g else a)≠(if b=x∨b=y then g else b):=by
 simp only [mem_insert] at ha hb
 split_ifs with p q q
 . exact absurd ⟨p,q⟩ h
 . rintro rfl;tauto
 . rintro rfl;tauto
 . exact hab
lemma bi_tight {a b k t:ℕ} {d:Bool} {U:Finset ℕ} (hab:a≠b) (hal:Al R d a b) (hl:Live R m T k t (insert (op d a b) U))
 (hm:NSh m T (k+1) t (C m ((insert a (insert b U):Finset ℕ):Set ℕ)))
 (hc:(insert a (insert b U)).card+t=k+2):
 a∉U∧b∉U∧op d a b∉U∧(insert (op d a b) U).card+t=k+1∧Min R m T k t (insert (op d a b) U):=by
 have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
 have hf:op d a b∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
 have hmin:=hu.min hl hm
 have hs:=hmin.size.1
 rw [card_insert_of_notMem hf] at hs ⊢
 have h1:=card_insert_le a (insert b U)
 have h2:=card_insert_le b U
 have ha:a∉insert b U:=λ h=>by rw [insert_eq_of_mem h] at hc;omega
 have hb:b∉U:=λ h=>by rw [insert_eq_of_mem h] at hc h1;omega
 exact ⟨λ h=>ha (by simp [h]),hb,hf,by omega,hmin⟩
lemma un_tight {a k t:ℕ} {U:Finset ℕ} (hl:Live R m T k t (insert (a^^^m) U))
 (hm:NSh m T (k+1) (t+1) (C m ((insert a U:Finset ℕ):Set ℕ)))
 (hc:(insert a U).card+(t+1)=k+2):
 a∉U∧a^^^m∉U∧(insert (a^^^m) U).card+t=k+1∧Min R m T k t (insert (a^^^m) U):=by
 have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
 have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
 have hmin:=hu.min hl hm
 have hs:=hmin.size.1
 rw [card_insert_of_notMem hf] at hs ⊢
 have h1:=card_insert_le a U
 have ha:a∉U:=λ h=>by rw [insert_eq_of_mem h] at hc;omega
 exact ⟨ha,hf,by omega,hmin⟩
lemma rect0 {k:ℕ} {S:Finset ℕ} (hl:Live R m T k 0 S) (hm:NSh m T k 0 (C m (S:Set ℕ)))
 (hc:S.card=k+1) {i1 i2 j1 j2:ℕ} (h1:Lg N m T i1) (h2:Lg N m T i2) (h3:Lg N m T j1) (h4:Lg N m T j2):
 ∀{a b:ℕ},a∈S -> b∈S -> a≠b →
 (∀w∈S,w.testBit i1=w.testBit i2)→(∀w∈S,w.testBit (N+j1)=w.testBit (N+j2)) →
 Uq N false S a i1→Uq N false S b i2→Uq N false S a j1→Uq N false S b j2→False:=by
 generalize ht:0=t at hl
 induction hl with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | un=>omega
 | @bi k t d x y U hxy hal hl ih=>
  subst ht
  intro a b ha hb hab r1 r2 u1 u2 u3 u4
  obtain ⟨hx,hy,hg,hc',hmin⟩:=bi_tight hxy hal hl hm (by simpa using hc)
  have tr:∀{c i},Lg N m T i -> c∈insert x (insert y U)→Uq N false (insert x (insert y U)) c i →
   Uq N false (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i:=
   λ hi hc h=>bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hc h
  by_cases hab':(a=x∨a=y)∧(b=x∨b=y)
  . have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4
    rw [ite_eq_left hab'.1] at v1 v3;rw [ite_eq_left hab'.2] at v2 v4
    have hop:op d x y=op d a b:=by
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
    . exact phm ha
    . exact phm hb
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
 (hc:S.card+t=k+1) {i j:ℕ} (h1:Lg N m T i) (h2:Lg N m T j):
 ∀{a:ℕ},a∈S→Uq N true S a i→Uq N true S a j -> a.testBit i=a.testBit j:=by
 induction hl with
 | stop=>intro a ha _ _;simp at ha;subst ha;rw [h1.2.2.1,h2.2.2.1]
 | @un k t x U hl ih=>
  intro a ha u1 u2
  obtain ⟨hx,hg,hc',hmin⟩:=un_tight hl hm (by omega)
  have:=ih hmin.2 hc' (a:=if a=x then x^^^m else a) (by split_ifs with h<;>simp at ha ⊢;tauto)
   (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
  split_ifs at this with h
  . subst h;simpa [h1.1,h2.1] using this
  . exact this
 | @bi k t d x y U hxy hal hl ih=>
  intro a ha u1 u2
  obtain ⟨hx,hy,hg,hc',hmin⟩:=bi_tight hxy hal hl hm (by omega)
  have v1:=bi_uq (Or.inl rfl) hl hx hy h1 ha u1
  have v2:=bi_uq (Or.inl rfl) hl hx hy h2 ha u2
  have:=ih hmin.2 hc' (phm ha) v1 v2
  split_ifs at this v1 v2 with h
  . obtain ⟨b,hb,hab,hop⟩:∃b∈insert x (insert y U),b≠a∧op d x y=op d a b:=by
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
 (hc:S.card+t=k+1) {i1 i2 j1 j2:ℕ} (h1:Lg N m T i1) (h2:Lg N m T i2) (h3:Lg N m T j1) (h4:Lg N m T j2):
 ∀{a b:ℕ},a∈S -> b∈S -> a≠b →
 (∀w∈S,w.testBit i1=w.testBit i2)→(∀w∈S,w.testBit (N+j1)=w.testBit (N+j2)) →
 Uq N true S a i1→Uq N true S b i2→Uq N true S a j1→Uq N true S b j2→False:=by
 induction hl with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t x U hl ih=>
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
 | @bi k t d x y U hxy hal hl ih=>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4
  obtain ⟨hx,hy,hg,hc',hmin⟩:=bi_tight hxy hal hl hm (by omega)
  have tr:∀{c i},Lg N m T i -> c∈insert x (insert y U)→Uq N true (insert x (insert y U)) c i →
   Uq N true (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i:=
   λ hi hc h=>bi_uq (Or.inl rfl) hl hx hy hi hc h
  by_cases hab':(a=x∨a=y)∧(b=x∨b=y)
  . have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4
    rw [ite_eq_left hab'.1] at v1 v3;rw [ite_eq_left hab'.2] at v2 v4
    have hpol:=polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
    have hop:op d x y=op d a b:=by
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
    . exact phm ha
    . exact phm hb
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
lemma Ht.symm {e:Bool} {S:Finset ℕ} {a b:ℕ} (h:Ht N m T e S a b):Ht N m T e S b a:=by
 obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 exact ⟨i2,i1,j2,j1,l2,l1,l4,l3,λ w hw=>(r1 w hw).symm,λ w hw=>(r2 w hw).symm,u2,u1,u4,u3,p2,p1⟩
lemma bi_uq2 {a b k t c i:ℕ} {d e:Bool} {U:Finset ℕ} (he:e=true∨e=pos' t) (hl:Live R m T k t (insert (op d a b) U))
 (hi:Lg N m T i) (hc:c∈insert a (insert b U)) (h1:c=a -> a∉U) (h2:c=b -> b∉U)
 (h:Uq N e (insert a (insert b U)) c i):
 Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain ⟨w,hw,hs⟩:=hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
 have hs:sepb N e w i=true:=by
  rcases he with rfl|rfl
  . exact sepb_weak _ hs
  . exact hs
 by_cases hcc:c=a∨c=b
 . rw [ite_eq_left hcc]
   have hcU:c∉U:=by
    rcases hcc with rfl|rfl;exacts [h1 rfl,h2 rfl]
   have hU:∀x∈U,sepb N e x i=false:=by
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
lemma pol_op {a b i:ℕ} {d e:Bool} (ha:sepb N e a i=true) (hb:sepb N e b i=false) (ho:sepb N e (op d a b) i=true):
 (op d a b).testBit i=a.testBit i:=by
 revert ha hb ho;unfold sepb;simp only [opB]
 cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
  cases b.testBit (N+i)<;>simp
lemma pol_phi {a b c i:ℕ} {d e:Bool} {U:Finset ℕ} (hab:a≠b) (h:Uq N e (insert a (insert b U)) c i)
 (hu:Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i):
 (if c=a∨c=b then op d a b else c).testBit i=c.testBit i:=by
 by_cases hcc:c=a∨c=b
 . rw [ite_eq_left hcc] at hu ⊢
   rcases hcc with rfl|rfl
   . exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
   . rw [opC] at hu ⊢
     exact pol_op h.1 (h.2 a (by simp) hab) hu.1
 . rw [ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2:ℕ} {d e:Bool} {U:Finset ℕ} (hab:a≠b) (he:e=true∨e=pos' t) (hl:Live R m T k t (insert (op d a b) U))
 (hc1:c1∈insert a (insert b U)) (hc2:c2∈insert a (insert b U))
 (h1:c1=a -> a∉U) (h1':c1=b -> b∉U) (h2:c2=a -> a∉U) (h2':c2=b -> b∉U)
 (h:Ht N m T e (insert a (insert b U)) c1 c2):
 Ht N m T e (insert (op d a b) U) (if c1=a∨c1=b then op d a b else c1) (if c2=a∨c2=b then op d a b else c2):=by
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
 (ha:a∉U) (hb:b∉U) (h:Ht N m T e (insert a (insert b U)) a b):False:=by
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
lemma un_uq2 {a c i:ℕ} {U:Finset ℕ} (hi:Lg N m T i) (h1:c=a -> a∉U) (hc:c∈insert a U) (h:Uq N true (insert a U) c i):
 Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 by_cases hca:c=a
 . exact un_uq hi (h1 hca) hc h
 . rw [ite_eq_right hca]
   have hn:sepb N true (a^^^m) i=sepb N true a i:=by simp [sepb,hi.1,hi.2.1]
   refine ⟨h.1,λ x hx hne=>?_⟩
   simp at hx
   rcases hx with rfl|hx
   . rw [hn];exact h.2 a (by simp) (Ne.symm hca)
   . exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2:ℕ} {U:Finset ℕ} (hc1:c1∈insert a U) (hc2:c2∈insert a U) (h1:c1=a -> a∉U) (h2:c2=a -> a∉U)
 (h:Ht N m T true (insert a U) c1 c2):
 Ht N m T true (insert (a^^^m) U) (if c1=a then a^^^m else c1) (if c2=a then a^^^m else c2):=by
 obtain ⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have pp:∀{c i j:ℕ},m.testBit i=true -> m.testBit j=true -> c.testBit i=c.testBit j →
  (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:=by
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
 (he:e=true∨t=0):
 ∃(x:ℕ) (f:ℕ→ℕ),S.card+t+x=k+1∧(∀a∈S,f a≤x)∧∀a∈S,∀b∈S,a≠b→Ht N m T e S a b -> f a≠f b:=by
 induction hl with
 | stop=>
  refine ⟨0,λ _=>0,by simp,by simp,?_⟩
  intro a ha b hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U hl ih=>
  have he1:e=true:=he.resolve_right (by omega)
  subst he1
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (sC _ _ (by simp [h]))
  have hmin:=hu.min hl hm
  obtain ⟨x,f,hx,hfx,hc⟩:=ih hmin.2 (Or.inl rfl)
  rw [card_insert_of_notMem hf] at hx
  have sm:∀{i1 i2:ℕ},m.testBit i1=true -> m.testBit i2=true→(∀w∈insert a U,w.testBit i1=w.testBit i2) →
   ∀w∈insert (a^^^m) U,w.testBit i1=w.testBit i2:=by
   intro i1 i2 m1 m2 r w hw
   simp at hw
   rcases hw with rfl|hw
   . simp [r a (by simp),m1,m2]
   . exact r w (by simp [hw])
  by_cases ha:a∈U
  . have eS:insert a U=U:=insert_eq_of_mem ha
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
          have tr:∀{c i:ℕ},c≠a→Lg N m T i→Uq N true (insert a U) c i→Uq N true (insert (a^^^m) U) c i:=by
           intro c i hca hi h
           refine ⟨h.1,λ y hy hne=>?_⟩
           simp at hy
           rcases hy with rfl|hy
           . have hn:sepb N true (a^^^m) i=sepb N true a i:=by simp [sepb,hi.1,hi.2.1]
             rw [hn];exact h.2 a (by simp) (Ne.symm hca)
           . exact h.2 y (by simp [hy]) hne
          exact ⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,tr q1 l1 u1,tr q2 l2 u2,tr q1 l3 u3,tr q2 l4 u4,p1,p2⟩
  . rw [card_insert_of_notMem ha]
    have mem:∀{c:ℕ},c∈insert a U→(if c=a then a^^^m else c)∈insert (a^^^m) U:=by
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
      have pp:∀{c i j:ℕ},m.testBit i=true -> m.testBit j=true -> c.testBit i=c.testBit j →
       (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:=by
       intro c i j m1 m2 p
       split_ifs with h
       . subst h;simp [m1,m2,p]
       . exact p
      exact ⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,un_uq l1 ha h1 u1,un_uq l2 ha h2 u2,un_uq l3 ha h1 u3,un_uq l4 ha h2 u4,
       pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 | @bi k t d a b U hab hal hl ih=>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  have hfS:op d a b∉insert a (insert b U):=λ h=>hu.fresh hl hm (sC _ _ (by simpa using h))
  have hf:op d a b∉U:=λ h=>hfS (by simp [h])
  have hmin:=hu.min hl hm
  have he2:e=true∨e=pos' t:=by
   rcases he with h|h
   . exact Or.inl h
   . subst h;cases e<;>simp [pos']
  obtain ⟨x,f,hx,hfx,hc⟩:=ih hmin.2 he
  rw [card_insert_of_notMem hf] at hx
  have mem:∀{c:ℕ},c∈insert a (insert b U)→(if c=a∨c=b then op d a b else c)∈insert (op d a b) U:=λ h=>phm h
  by_cases ha:a∈U
  . by_cases hb:b∈U
    . have eS:insert a (insert b U)=U:=by rw [insert_eq_of_mem hb,insert_eq_of_mem ha]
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
    . have eS:insert a (insert b U)=insert b U:=insert_eq_of_mem (by simp [ha])
      refine ⟨x+1,λ c=>if c=a then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      . rw [eS,card_insert_of_notMem hb];omega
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
            have h1':c1=b∨c1∈U:=by simp at h1;tauto
            have h2':c2=b∨c2∈U:=by simp at h2;tauto
            split_ifs with p q q
            . exact absurd (p.trans q.symm) h12
            . intro e;exact hf (e▸h2'.resolve_left q)
            . intro e;exact hf (e▸h1'.resolve_left p)
            . exact h12
  . by_cases hb:b∈U
    . have eS:insert a (insert b U)=insert a U:=by rw [insert_eq_of_mem hb]
      refine ⟨x+1,λ c=>if c=b then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      . rw [eS,card_insert_of_notMem ha];omega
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
            have h1':c1=a∨c1∈U:=by simp at h1;tauto
            have h2':c2=a∨c2∈U:=by simp at h2;tauto
            split_ifs with p q q
            . exact absurd (p.trans q.symm) h12
            . intro e;exact hf (e▸h2'.resolve_left q)
            . intro e;exact hf (e▸h1'.resolve_left p)
            . exact h12
    . refine ⟨x,λ c=>f (if c=a∨c=b then op d a b else c),?_,λ c hcS=>hfx _ (mem hcS),?_⟩
      . rw [card_insert_of_notMem (by simp [hab,ha]),card_insert_of_notMem hb];omega
      . intro c1 h1 c2 h2 h12 hh
        by_cases hab':(c1=a∨c1=b)∧(c2=a∨c2=b)
        . exfalso
          have:Ht N m T e (insert a (insert b U)) a b:=by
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
abbrev X0:=X
abbrev X0s:=X.s
structure Cm where
 a:List Nat
 b:List Nat
def NN:Nat:=0x1ad
def AA:Nat:=0xfff6dffdfff6fff7ffdffeadbffd7ffbffeb6ddbbff7feafff77ffbb76d7ffefffbb5fffb7ffdfffbfff7ffdfff0000000000000000
def HX:Nat:=0x15000880044892800100044a00048002000400080020000000000000000000
def HY:Nat:=0x100092002000900080020015240028004001492244008000000000000000000000000000000000000000000000000000000000000000
noncomputable section core
def mkWC (l s a b c r:Nat):W:=
 (λ p=>(λ q=>(λ pq=>⟨s,a,b,c,r,p,q,Nat.xor p pq,Nat.xor q pq⟩) (land p q)) (land (shiftRight s NN) l)) (land s l)
def spW (d:Bool) (w:W):Nat:=Bool.rec (motive:=λ _=>Nat) w.sp0 (lor w.sp0 w.spN) d
def tGW (d:Bool) (v:List W):Nat→Nat→Nat:=
 List.rec (motive:=λ _=>Nat→Nat→Nat) (λ _ b=>b)
  (λ w _ ih a b=>(λ u=>ih (lor a u) (lor b (land a u))) (spW d w)) v
def wW0 (d:Bool) (l:Nat) (v:List W):Nat:=Nat.xor l (tGW d v 0 0)
def st (n:Nat) (f:Nat→Bool):Bool:=f n
def sp (d:Bool) (l s:Nat):Nat:=
 Bool.rec (motive:=λ _=>Nat) ((λ x=>Nat.xor x (land x (shiftRight s NN))) (land s l))
  (land (Nat.xor s (shiftRight s NN)) l) d
def cov (d:Bool) (l:Nat) (v:List W):Nat:=
 List.rec (motive:=λ _=>Nat) 0 (λ w _ ih=>lor (sp d l w.s) ih) v
def tGo (d:Bool) (l:Nat) (v:List W):Nat→Nat→Nat:=
 List.rec (motive:=λ _=>Nat→Nat→Nat) (λ _ b=>b)
  (λ w _ ih a b=>(λ u=>ih (lor a u) (lor b (land a u))) (sp d l w.s)) v
def twice (d:Bool) (l:Nat) (v:List W):Nat:=tGo d l v 0 0
def hit (f e:Nat):Bool:=Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) true false (beq (land (land f e) HY) 0)) false (beq (land (land f HX) e) 0)
def hits (f:Nat) (m:List Nat):Bool:=(List.rec (motive:=λ _=>Bool) (false) (λ e _ ih=>(Bool.rec (motive:=λ _=>Bool) (ih) (true) (hit f e))) (m))
def flag (d:Bool) (l o:Nat) (w:W):Nat:=add (land (sp d l w.s) o) AA
def flag2 (d:Bool) (l o:Nat) (w:W):Nat:=
 (λ u=>Bool.rec (motive:=λ _=>Nat) (add u AA)
  (Bool.rec (motive:=λ _=>Nat) (add u AA) (flag true l o w) (beq u 0)) d) (land (sp false l w.s) o)
def app (x y:List Nat):List Nat:=List.rec (motive:=λ _=>List Nat) y (λ e _ ih=>e :: ih) x
def anyE (m:List Nat):Bool:=List.rec (motive:=λ _=>Bool) false (λ f t ih=>Bool.rec (motive:=λ _=>Bool) ih true (hits f t)) m
def fhit (f:Nat) (m:List Nat):List Nat:=
 List.rec (motive:=λ _=>List Nat) [] (λ e _ ih=>Bool.rec (motive:=λ _=>List Nat) ih (e :: ih) (hit f e)) m
def clq3 (m:List Nat):Bool:=
 List.rec (motive:=λ _=>Bool) false (λ f t ih=>
  List.rec (motive:=λ _=>Bool) false (λ _ t1 _=>
   List.rec (motive:=λ _=>Bool) false (λ _ _ _=>Bool.rec (motive:=λ _=>Bool) ih true (anyE (fhit f t))) t1) t) m
def clq4 (m:List Nat):Bool:=
 List.rec (motive:=λ _=>Bool) false (λ f t ih=>
  List.rec (motive:=λ _=>Bool) false (λ _ t1 _=>
   List.rec (motive:=λ _=>Bool) false (λ _ t2 _=>
    List.rec (motive:=λ _=>Bool) false (λ _ _ _=>Bool.rec (motive:=λ _=>Bool) ih true (clq3 (fhit f t))) t2) t1) t) m
def clq5 (m:List Nat):Bool:=
 List.rec (motive:=λ _=>Bool) false (λ f t ih=>
  List.rec (motive:=λ _=>Bool) false (λ _ t1 _=>
   List.rec (motive:=λ _=>Bool) false (λ _ t2 _=>
    List.rec (motive:=λ _=>Bool) false (λ _ t3 _=>
     List.rec (motive:=λ _=>Bool) false (λ _ _ _=>Bool.rec (motive:=λ _=>Bool) ih true (clq4 (fhit f t))) t3) t2) t1) t) m
def clq6 (m:List Nat):Bool:=
 List.rec (motive:=λ _=>Bool) false (λ f t ih=>
  List.rec (motive:=λ _=>Bool) false (λ _ t1 _=>
   List.rec (motive:=λ _=>Bool) false (λ _ t2 _=>
    List.rec (motive:=λ _=>Bool) false (λ _ t3 _=>
     List.rec (motive:=λ _=>Bool) false (λ _ t4 _=>
      List.rec (motive:=λ _=>Bool) false (λ _ _ _=>Bool.rec (motive:=λ _=>Bool) ih true (clq5 (fhit f t))) t4) t3) t2) t1) t) m
def rmF (f:Nat) (m:List Nat):List Nat:=
 List.rec (motive:=λ _=>List Nat) [] (λ e t ih=>Bool.rec (motive:=λ _=>List Nat) (e :: ih) t (hit f e)) m
def iN0 (xs:List Nat):Bool:=List.rec (motive:=λ _=>Bool) true (λ _ _ _=>false) xs
def iL1 (xs:List Nat):Bool:=List.rec (motive:=λ _=>Bool) true (λ _ t _=>iN0 t) xs
def iL2 (xs:List Nat):Bool:=List.rec (motive:=λ _=>Bool) true (λ _ t _=>iL1 t) xs
def sNG (cs:List Cm):Bool→Bool:=
 List.rec (motive:=λ _=>Bool→Bool) (λ _=>true)
  (λ c _ ih s=>Bool.rec (motive:=λ _=>Bool)
   (Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (ih true) (iL1 c.b)) (ih true) (iL1 c.a))
    false s)
   (ih s) (iN0 c.b)) cs
def jRN (k:List Cm→Nat) (f:Nat) (cs:List Cm):List Nat→List Nat→List Cm→Nat:=
 List.rec (motive:=λ _=>List Nat→List Nat→List Cm→Nat) (λ S O R=>k (⟨S,O⟩ :: R))
  (λ c _ ih S O R=>Bool.rec (motive:=λ _=>Nat)
   (Bool.rec (motive:=λ _=>Nat) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
   (Bool.rec (motive:=λ _=>Nat) (ih (app c.b S) (app c.a O) R) 0 (hits f c.b)) (hits f c.a)) cs
def bRN (m:List Nat):List Cm→Nat:=
 List.rec (motive:=λ _=>List Cm→Nat) (λ cs=>Bool.rec (motive:=λ _=>Nat) 2 1 (sNG cs false))
  (λ f _ ih cs=>jRN ih f cs [f] [] []) m
def rUW (d:Bool) (o:Nat) (v:List W):List Nat→Bool:=
 List.rec (motive:=λ _=>List Nat→Bool) (λ _=>false)
  (λ w _ ih m=>(λ u=>Bool.rec (motive:=λ _=>Bool)
   ((λ f=>Bool.rec (motive:=λ _=>Bool) (ih (f :: m)) true (hits f m)) (add u AA))
   (ih m) (beq u 0)) (land (spW d w) o)) v
def fLW (d:Bool) (o:Nat) (v:List W):List Nat:=
 List.rec (motive:=λ _=>List Nat) []
  (λ w _ ih=>(λ u0=>
   Bool.rec (motive:=λ _=>List Nat) (add u0 AA :: ih)
    (Bool.rec (motive:=λ _=>List Nat) ih
     ((λ u1=>Bool.rec (motive:=λ _=>List Nat) (add u1 AA :: ih) ih (beq u1 0)) (land w.spN o)) d)
    (beq u0 0)) (land w.sp0 o)) v
def mkX (d:Bool) (_l o:Nat) (v:List W):List X:=
 List.rec (motive:=λ _=>List X) [] (λ w _ ih=>⟨w,w.s,w.p,w.q,land (spW d w) o⟩ :: ih) v
def rm (x y:Nat) (v:List W):(List W→Bool)→Bool:=
 List.rec (motive:=λ _=>(List W→Bool)→Bool) (λ h=>h []) (λ w _ ih h=>Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) (ih (λ r=>h (w :: r))) (ih h) (beq w.s y)) (ih h) (beq w.s x)) v
def rm1 (x:Nat) (v:List W):(List W→Bool)→Bool:=
 List.rec (motive:=λ _=>(List W→Bool)→Bool) (λ h=>h []) (λ w _ ih h=>Bool.rec (motive:=λ _=>Bool) (ih (λ r=>h (w :: r))) (ih h) (beq w.s x)) v
def ins (o:W) (v:List W):(List W→Bool)→Bool:=
 List.rec (motive:=λ _=>(List W→Bool)→Bool) (λ h=>h [o]) (λ w t ih h=>Bool.rec (motive:=λ _=>Bool) (ih (λ r=>h (w :: r))) (Bool.rec (motive:=λ _=>Bool) (h (o :: w :: t)) false (beq o.s w.s)) (ble w.s o.s)) v
def chd (f:Nat→List W→Bool) (g:Nat) (mk:(List W→Bool)→Bool) (z:Nat):Bool:=
 Bool.rec (motive:=λ _=>Bool) false (st z (λ z=>mk (f z))) (beq (land z g) g)
def kids (f:Nat→List W→Bool) (g e n z x y a c':Nat) (oa oc:Bool) (r0:List W):Bool:=
 Bool.rec (motive:=λ _=>Bool)
  (Bool.rec (motive:=λ _=>Bool) false
   ((λ za=>
    Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool) false (chd f g (rm1 a r0) (Nat.sub z y)) oa)
     (Bool.rec (motive:=λ _=>Bool)
      (Bool.rec (motive:=λ _=>Bool)
       (Bool.rec (motive:=λ _=>Bool) false (chd f g (λ h=>h r0) (Nat.sub za y)) (ble (Nat.succ (Nat.succ n)) e))
       true
       (Bool.rec (motive:=λ _=>Bool) false (chd f g (rm1 a r0) (Nat.sub z y)) oa))
      true
      (Bool.rec (motive:=λ _=>Bool) false (rm1 c' r0 (f za)) oc))
     (beq (land za g) g))
    (Nat.sub z x))
   (ble (Nat.succ n) e))
  true
  (Bool.rec (motive:=λ _=>Bool) false (Bool.rec (motive:=λ _=>Bool) false (rm a c' r0 (f z)) oc) oa)
def mR_ (nr:Nat) (f:Nat→List W→Bool) (m g e n z:Nat) (v:List W) (a c:W) (oa oc:Bool) (s p q x y:Nat):Bool:=
 (λ w=>(λ z0=>(λ zb=>
  Bool.rec (motive:=λ _=>Bool) false
   (Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool)
     ((λ pq=>ins ⟨s,x,y,w,nr,p,q,Nat.xor p pq,Nat.xor q pq⟩ v (kids f g e n z0 a.c c.c a.s c.s oa oc)) (land p q))
     false (beq s m))
    false (beq s 0))
   (beq (land zb g) g))
  (Bool.rec (motive:=λ _=>Nat) (Bool.rec (motive:=λ _=>Nat) (Nat.sub (Nat.sub z0 a.c) c.c) (Nat.sub z0 a.c) oc) (Bool.rec (motive:=λ _=>Nat) (Nat.sub z0 c.c) z0 oc) oa))
  (Nat.sub (add z (land a.c c.c)) w))
  (lor x y)
def mid (f:Nat→List W→Bool) (m g e n z:Nat) (v:List W) (a c:W) (oa oc:Bool) (s p q x y:Nat):Bool:=
 mR_ 0 f m g e n z v a c oa oc s p q x y
def oaF (u s':Nat):Bool:=Bool.rec (motive:=λ _=>Bool) (beq (land u s') u) true (beq u 0)
def oaT (u q':Nat):Bool:=Bool.rec (motive:=λ _=>Bool) (beq (land u q') 0) true (beq u 0)
def f0 (h:W→W→Bool→Bool→Nat→Nat→Nat→Nat→Nat→Bool) (a c:W) (oa oc:Bool) (s p q x y:Nat):Bool:=
 Bool.rec (motive:=λ _=>Bool) false (Bool.rec (motive:=λ _=>Bool) false (h a c true true s p q x y) oc) oa
def f1 (h:W→W→Bool→Bool→Nat→Nat→Nat→Nat→Nat→Bool) (a c:W) (oa oc:Bool) (s p q x y:Nat):Bool:=
 Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (h a c false true s p q x y) oc) (h a c true oc s p q x y) oa
def f2 (h:W→W→Bool→Bool→Nat→Nat→Nat→Nat→Nat→Bool) (a c:W) (oa oc:Bool) (s p q x y:Nat):Bool:=h a c oa oc s p q x y
def pair (h:W→W→Bool→Bool→Nat→Nat→Nat→Nat→Nat→Bool) (a c:X):Bool:=
 X.rec (motive:=λ _=>Bool) (λ a s p q u=>X.rec (motive:=λ _=>Bool) (λ c s' p' q' u'=>(Bool.rec (motive:=λ _=>Bool) (h a c (oaT u q') (oaT u' q) (lor s s') (lor p p') (lor q q') (land a.a c.a) (lor a.b c.b)) (true) (h a c (oaF u p') (oaF u' p) (land s s') (land p p') (land q q') (lor a.a c.a) (land a.b c.b)))) c) a
def scan (p:X→Bool) (xs:List X):Bool:=(List.rec (motive:=λ _=>Bool) (false) (λ c _ jh=>(Bool.rec (motive:=λ _=>Bool) (jh) (true) (p c))) (xs))
def pairs (h:X→X→Bool) (xs:List X):Bool:=
 (List.rec (motive:=λ _=>Bool) (false) (λ a r ih=>(Bool.rec (motive:=λ _=>Bool) (ih) (true) (scan (h a) r))) (xs))
def pP_ (q:Nat) (h:X→X→Bool) (xs:List X):Bool:=
 List.rec (motive:=λ _=>Bool) false
  (λ a _ ih=>Bool.rec (motive:=λ _=>Bool) ih (scan (λ c=>Bool.rec (motive:=λ _=>Bool) (h a c) false (beq c.s q)) xs) (beq a.s q)) xs
def pQ_ (q q':Nat) (h:X→X→Bool) (xs:List X):Bool:=
 List.rec (motive:=λ _=>Bool) false
  (λ a _ ih=>Bool.rec (motive:=λ _=>Bool) ih
   (List.rec (motive:=λ _=>Bool) false (λ c _ jh=>Bool.rec (motive:=λ _=>Bool) jh (h a c) (beq c.s q')) xs)
   (beq a.s q)) xs
def fs (xs:List X):List X:=List.rec (motive:=λ _=>List X) [] (λ a _ ih=>Bool.rec (motive:=λ _=>List X) (a :: ih) ih (beq a.w.r 0)) xs
def pN_ (h:X→X→Bool) (xs:List X):Bool:=
 List.rec (motive:=λ _=>List X→Bool) (λ _=>false)
  (λ a r ih zs=>Bool.rec (motive:=λ _=>Bool) (ih (a :: zs))
   (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) (ih zs) true (scan (h a) zs)) true (scan (h a) r))
   (beq a.w.r 0)) xs []
def pS_ (h:X→X→Bool) (xs:List X):Bool:=pairs h (fs xs)
def nots (bs:Bool) (f:Nat→Nat→List W→Bool) (l m g e n z q:Nat) (v r:List W):Bool:=
 (List.rec (motive:=λ _=>Bool) (false) (λ a _ ih=>(Bool.rec (motive:=λ _=>Bool) (ih) (true) ((Bool.rec (motive:=λ _=>Bool) ((st (Nat.xor a.s m) (λ s=>(st (Bool.rec (motive:=λ _=>Nat) (Nat.sub z a.c) z bs) (λ z=>ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v=>(Bool.rec (motive:=λ _=>Bool) ((Bool.rec (motive:=λ _=>Bool) (false) (chd (f s) g (λ h=>h v) (Nat.sub z a.c)) (ble (Nat.succ n) e))) (true) ((Bool.rec (motive:=λ _=>Bool) (false) (chd (f s) g (rm1 a.s v) z) (ble n e)))))))))) (false) (beq (Nat.succ a.s) q))))) (r))
def cGW (l:Nat) (v:List W):Nat→Nat→(Nat→Nat→Bool)→Bool:=
 List.rec (motive:=λ _=>Nat→Nat→(Nat→Nat→Bool)→Bool)
  (λ a b k=>k a (Nat.xor l b))
  (λ w _ ih a b k=>ih (lor a w.sp0) (lor b (land a w.sp0)) k) v
def n0G (bs:Bool) (f:Nat→Nat→List W→Bool) (l m g e n z q miss o0:Nat) (v r:List W):Bool:=
 List.rec (motive:=λ _=>Bool) false (λ a _ ih=>Bool.rec (motive:=λ _=>Bool) ih true
  (Bool.rec (motive:=λ _=>Bool)
   (Bool.rec (motive:=λ _=>Bool) false
    ((λ okRm=>(λ okKp=>
     Bool.rec (motive:=λ _=>Bool) false
      (st (Nat.xor a.s m) (λ s=>st (Bool.rec (motive:=λ _=>Nat) (Nat.sub z a.c) z bs) (λ z1=>
       ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v'=>
        Bool.rec (motive:=λ _=>Bool)
         (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (λ h=>h v') (Nat.sub z1 a.c)) okKp)
         true
         (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (rm1 a.s v') z1) okRm)))))
      (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (beq (land (Nat.sub (Bool.rec (motive:=λ _=>Nat) (Nat.sub z a.c) z bs) a.c) g) g) okKp) true okRm))
     (ble (Nat.succ n) e))
     (Bool.rec (motive:=λ _=>Bool) false (beq (land a.sp0 o0) 0) (ble n e)))
    (beq (land a.spN miss) miss))
   false (beq (Nat.succ a.s) q))) r
def nt0 (bs:Bool) (f:Nat→Nat→List W→Bool) (l m g e n z q:Nat) (v:List W):Bool:=
 cGW l v 0 0 (λ c0 o0=>n0G bs f l m g e n z q (Nat.xor l c0) o0 v v)
def pos (t:Nat):Bool:=match t with|0=>false|_+1=>true
def wst (d:Bool) (l:Nat) (v:List W):Nat:=Nat.xor l (twice d l v)
def node (f:Nat→List W→Bool) (d:Bool) (l m g e n z:Nat) (v:List W) (go:(X→X→Bool)→List X→Bool):Bool:=
 (λ h=>(λ xs=>Bool.rec (motive:=λ _=>Bool) (go (pair (f0 h)) xs)
  (Bool.rec (motive:=λ _=>Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (ble (Nat.succ n) e)) (ble n e))
  (mkX d l (wW0 d l v) v))
 (mid f m g e (pred n) z v)
def frz (v:List W):List W:=
 List.rec (motive:=λ _=>List W) [] (λ w _ ih=>⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN⟩ :: ih) v
def max0 (v:List W):Nat:=
 List.rec (motive:=λ _=>Nat) 0 (λ w _ ih=>Bool.rec (motive:=λ _=>Nat) ih (Bool.rec (motive:=λ _=>Nat) w.s ih (ble w.s ih)) (beq w.r 0)) v
def midO (thr:Nat) (f:Nat→List W→Bool) (m g e n z:Nat) (v:List W) (a c:W) (oa oc:Bool) (s p q x y:Nat):Bool:=
 Bool.rec (motive:=λ _=>Bool) (mid f m g e n z v a c oa oc s p q x y) false (ble s thr)
def nodeO (thr:Nat) (f:Nat→List W→Bool) (d:Bool) (l m g e n z:Nat) (v:List W) (go:(X→X→Bool)→List X→Bool):Bool:=
 (λ h=>(λ xs=>Bool.rec (motive:=λ _=>Bool) (go (pair (f0 h)) xs)
  (Bool.rec (motive:=λ _=>Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (ble (Nat.succ n) e)) (ble n e))
  (mkX d l (wW0 d l v) v))
 (midO thr f m g e (pred n) z v)
def prd (t:Nat) (h:Nat→Bool):Bool:=match t with|0=>false|n+1=>h n
def cv (d:Bool) (l:Nat) (v:List W) (b:Bool):Bool:=
 Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false b (beq (cov d l v) l)) b d
def tst (d:Bool) (l e:Nat) (v:List W) (F:Nat→Bool):Bool:=
 (λ n=>Bool.rec (motive:=λ _=>Bool)
  (Bool.rec (motive:=λ _=>Bool)
   (Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool) (F 0)
      (Bool.rec (motive:=λ _=>Bool) (F 0) (Bool.rec (motive:=λ _=>Bool) (F 0) false (clq6 (fLW d (wW0 d l v) v))) (ble 6 n))
      (beq (Nat.succ (Nat.succ (Nat.succ (Nat.succ n)))) e))
     (Bool.rec (motive:=λ _=>Bool) (F 0) (Bool.rec (motive:=λ _=>Bool) (F 0) false (clq5 (fLW d (wW0 d l v) v))) (ble 5 n))
     (beq (Nat.succ (Nat.succ (Nat.succ n))) e))
    (Bool.rec (motive:=λ _=>Bool) (F 0) (Bool.rec (motive:=λ _=>Bool) (F 0) false (clq4 (fLW d (wW0 d l v) v))) (ble 4 n))
    (beq (Nat.succ (Nat.succ n)) e))
   ((λ m=>Bool.rec (motive:=λ _=>Bool)
    ((λ r=>Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) (F 1) (F 0) (beq r 1)) false (beq r 0)) (bRN m []))
    (F 0) (iL2 m)) (fLW d (wW0 d l v) v))
   (beq (Nat.succ n) e))
  (Bool.rec (motive:=λ _=>Bool) (F 0) false (rUW d (wW0 d l v) v [])) (beq n e)) v.length
def ntC (bs d:Bool) (l:Nat) (f:Nat→Nat→List W→Bool) (m g e n z q:Nat) (v:List W):Bool:=
 Bool.rec (motive:=λ _=>Bool) (nt0 bs f l m g e n z q v) (nots bs (λ q z v=>cv true l v (f q z v)) l m g e n z q v v) d
def mv (F:Nat→Nat→Nat→List W→Bool) (l m g k t z:Nat) (v:List W) (y:Nat):Bool:=
 (λ n=>Bool.rec (motive:=λ _=>Bool) (prd t (λ s=>(λ v'=>ntC false (pos s) l (λ q z v=>tst (pos s) l (Nat.sub k s) v (λ y=>
  Bool.rec (motive:=λ _=>Bool) (prd s (λ s=>ntC false (pos s) l (λ q' z v=>tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (λ y=>
   node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pQ_ q q')))
   m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v)) true
   (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pP_ q))))
  m g (Nat.sub (Nat.sub k s) y) n z 0 v') (frz v))) true
  (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pN_)) v.length
def look (l m g:Nat) (fuel:Nat):Nat→Nat→Nat→List W→Bool:=
 Nat.rec (motive:=λ _=>Nat→Nat→Nat→List W→Bool) (λ _ _ _ _=>true)
  (λ _ ih k t z v=>Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y=>mv ih l m g k t z v y)) true (ble v.length 1)) fuel
def lk1 (l m g K:Nat) (fuel:Nat):Nat→Nat→Nat→List W→Bool:=
 Nat.rec (motive:=λ _=>Nat→Nat→Nat→List W→Bool) (λ _ _ _ _=>true)
  (λ _ ih k t z v=>Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y=>
   Bool.rec (motive:=λ _=>Bool) (mv (look l m g K) l m g k t z v y) true
    (nodeO (max0 v) (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pS_))) true (ble v.length 1)) fuel
end core
lemma bR (c e t:Bool):(Bool.rec (motive:=λ _=>Bool) e t c:Bool)=bif c then t else e:=by cases c<;>rfl
lemma st_eq (n:ℕ) (f:ℕ→Bool):st n f=f n:=by cases n<;>rfl
lemma nl (a b:ℕ):land a b=a&&&b:=rfl
lemma no (a b:ℕ):lor a b=a|||b:=rfl
lemma nx (a b:ℕ):Nat.xor a b=a^^^b:=rfl
lemma nsr (a b:ℕ):shiftRight a b=a >>> b:=rfl
lemma spB (d:Bool) (l s i:ℕ):(sp d l s).testBit i=(l.testBit i&&sepb NN d s i):=by
 cases d<;>simp [sp,sepb,nl,nx,nsr,testBit_shiftRight] <;>
  cases l.testBit i<;>cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma cvB (d:Bool) (l i:ℕ) (v:List W):(cov d l v).testBit i=true↔∃w∈v,(sp d l w.s).testBit i=true:=by
 induction v with
 | nil=>simp [cov]
 | cons w v ih=>
  change (lor (sp d l w.s) (cov d l v)).testBit i=true↔_
  simp [no,ih]
lemma twiceGo_bit (d:Bool) (l i:ℕ) (v:List W):
 ∀a b,(tGo d l v a b).testBit i=false →
  b.testBit i=false ∧
  (∀w∈v,¬ (a.testBit i=true∧(sp d l w.s).testBit i=true)) ∧
  v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)):=by
 induction v with
 | nil=>intro a b h;exact ⟨h,by simp,by simp⟩
 | cons w v ih=>
  intro a b h
  change (tGo d l v (lor a (sp d l w.s)) (lor b (land a (sp d l w.s)))).testBit i=false at h
  obtain ⟨hb,ha,hp⟩:=ih _ _ h
  simp only [no,nl,testBit_or,testBit_and,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at hb
  refine ⟨hb.1,?_,pairwise_cons.2 ⟨λ w' hw' ⟨h1,h2⟩=>?_,hp⟩⟩
  . intro x hx ⟨hax,hsx⟩
    simp only [mem_cons] at hx
    rcases hx with rfl|hx
    . rcases hb.2 with h1|h1<;>simp_all
    . exact ha x hx ⟨by simp [no,hax],hsx⟩
  . exact ha w' hw' ⟨by simp [no,h1],h2⟩
lemma twice_bit (d:Bool) (l i:ℕ) (v:List W) (h:(twice d l v).testBit i=false):
 v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)):=
 (twiceGo_bit d l i v 0 0 h).2.2
def Rep (v:List W) (S:Finset ℕ):Prop:=(v.map W.s).Nodup∧(v.map W.s).toFinset=S
lemma Rep.mem {v:List W} {S:Finset ℕ} (h:Rep v S) {x:ℕ}:x∈S↔∃w∈v,w.s=x:=by
 rw [← h.2];simp
lemma Rep.inj {v:List W} {S:Finset ℕ} (h:Rep v S) {w w':W} (hw:w∈v) (hw':w'∈v) (e:w.s=w'.s):w=w':=
 List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v:List W} {S:Finset ℕ} (h:Rep v S):S.card=v.length:=by
 rw [← h.2,List.toFinset_card_of_nodup h.1,length_map]
lemma uq_of {d:Bool} {l i:ℕ} {v:List W} {S:Finset ℕ} (h:Rep v S) {w:W} (hw:w∈v)
 (hu:(land (sp d l w.s) (wst d l v)).testBit i=true):l.testBit i=true∧Uq NN d S w.s i:=by
 simp only [nl,wst,nx,testBit_and,testBit_xor,and_eq_true,spB] at hu
 obtain ⟨⟨hl,hs⟩,ht⟩:=hu
 have ht:(twice d l v).testBit i=false:=by simpa [hl] using ht
 refine ⟨hl,hs,λ c hc hne=>?_⟩
 obtain ⟨w',hw',rfl⟩:=h.mem.1 hc
 have hp:=twice_bit d l i v ht
 haveI:Std.Symm (λ w w':W=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)):=
  ⟨λ a b h h'=>h h'.symm⟩
 have:=hp.forall hw hw' (λ e=>hne (by rw [e]))
 simp only [spB,hl,hs,Bool.true_and,true_and] at this
 simpa using this
lemma f2p {r:List W} {S:Finset ℕ} {d:Bool} {l:ℕ} (hr:Rep r S) {w:W} (hw:w∈r):
 ∃u p,flag2 d l (wst d l r) w=u+AA ∧
  (∀i,u.testBit i=true -> l.testBit i=true∧Uq NN d S w.s i∧w.s.testBit i=p):=by
 cases d
 . refine ⟨land (sp false l w.s) (wst false l r),true,rfl,λ i hi=>?_⟩
   obtain ⟨q1,q2⟩:=uq_of hr hw (d:=false) hi
   refine ⟨q1,q2,?_⟩
   simp only [nl,testBit_and,spB,and_eq_true] at hi
   have hs:=hi.1.2;revert hs;simp only [sepb,cond_false];cases w.s.testBit i<;>simp
 . change ∃u p,(Bool.rec (motive:=λ _=>ℕ) (flag false l (wst true l r) w) (flag true l (wst true l r) w)
    (beq (land (sp false l w.s) (wst true l r)) 0):ℕ)=u+AA∧_
   cases h0:beq (land (sp false l w.s) (wst true l r)) 0
   . refine ⟨land (sp false l w.s) (wst true l r),true,rfl,λ i hi=>?_⟩
     have hi2:=hi
     simp only [nl,testBit_and,spB,and_eq_true] at hi2
     obtain ⟨q1,q2⟩:=uq_of hr hw (d:=true) (by
      simp only [nl,testBit_and,spB,and_eq_true]
      exact ⟨⟨hi2.1.1,sepb_weak _ hi2.1.2⟩,hi2.2⟩)
     refine ⟨q1,q2,?_⟩
     have hs:=hi2.1.2;revert hs;simp only [sepb,cond_false];cases w.s.testBit i<;>simp
   . refine ⟨land (sp true l w.s) (wst true l r),false,rfl,λ i hi=>?_⟩
     obtain ⟨q1,q2⟩:=uq_of hr hw (d:=true) hi
     refine ⟨q1,q2,?_⟩
     have hz:land (sp false l w.s) (wst true l r)=0:=eq_of_beq_eq_true h0
     by_contra hwt
     have hwt':w.s.testBit i=true:=by cases h:w.s.testBit i<;>simp_all
     have hi2:=hi
     simp only [nl,testBit_and,spB,and_eq_true] at hi2
     have hsp:(land (sp false l w.s) (wst true l r)).testBit i=true:=by
      simp only [nl,testBit_and,spB,and_eq_true]
      refine ⟨⟨hi2.1.1,?_⟩,hi2.2⟩
      have hs:=hi2.1.2;revert hs;simp only [sepb,cond_true,cond_false,hwt'];cases w.s.testBit (NN+i)<;>simp
     rw [hz] at hsp;simp at hsp
def segsX:List (ℕ×ℕ):=[(63,77),(77,91),(91,106),(106,121),(121,135),(135,138),(138,153),(153,155),(155,158),(158,162),(162,176),(176,191),(191,193),(193,196),(196,199),(199,203),(203,206),(206,210),(210,223),(223,227),(227,240),(240,242),(242,244)]
def segsY:List (ℕ×ℕ):=[(244,255),(255,266),(266,270),(270,273),(273,277),(277,280),(280,283),(283,286),(286,288),(288,302),(302,315),(315,317),(317,330),(330,333),(333,336),(336,338),(338,340),(340,353),(353,367),(367,380),(380,383),(383,397),(397,409),(409,412),(412,415),(415,428)]
def segOk (s:ℕ×ℕ):Bool:=decide (s.1 < s.2)&&decide (AA % 2 ^ s.2+2 ^ (s.1+1)=2 ^ s.2+AA % 2 ^ s.1) &&
 !AA.testBit s.1&&!AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok:segsX.all segOk=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok:segsY.all segOk=true:=by decide +kernel
def bitsOf (L:List (ℕ×ℕ)):ℕ:=L.foldr (λ s x=>2 ^ s.2|||x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq:HX=bitsOf segsX:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq:HY=bitsOf segsY:=by decide +kernel
lemma bitsOf_bit {L:List (ℕ×ℕ)} {h:ℕ} (hh:(bitsOf L).testBit h=true):∃s∈L,s.2=h:=by
 induction L with
 | nil=>simp [bitsOf] at hh
 | cons s L ih=>
  change (2 ^ s.2|||bitsOf L).testBit h=true at hh
  rw [testBit_or,Nat.testBit_two_pow,or_eq_true] at hh
  rcases hh with hh|hh
  . exact ⟨s,by simp,by simpa using hh⟩
  . obtain ⟨s',hs',e⟩:=ih hh;exact ⟨s',by simp [hs'],e⟩
lemma carry {u A p h:ℕ} (hp:p < h) (hA:A % 2 ^ h+2 ^ (p+1)=2 ^ h+A % 2 ^ p) (hAh:A.testBit h=false)
 (huh:u.testBit h=false) (hup:u.testBit p=false) (hs:(u+A).testBit h=true):
 ∃i,p < i∧i < h∧u.testBit i=true:=by
 by_contra hno
 push Not at hno
 have e1:u % 2 ^ h=u % 2 ^ p:=by
  apply eq_of_testBit_eq;intro i
  simp only [Nat.testBit_mod_two_pow]
  by_cases h1:i < p
  . simp [h1,show i < h by omega]
  . by_cases h2:i < h
    . rcases Nat.lt_or_ge p i with h3|h3
      . simp [h1,hno i h3 h2]
      . obtain rfl:i=p:=by omega
        simp [hup]
    . simp [h1,h2]
 have l1:=mod_lt u (Nat.two_pow_pos p)
 have l2:=mod_lt A (Nat.two_pow_pos p)
 have hlt:u % 2 ^ h+A % 2 ^ h < 2 ^ h:=by rw [e1];have:=Nat.pow_succ 2 p;omega
 have e2:(u+A).testBit h=(u / 2 ^ h+A / 2 ^ h).testBit 0:=by
  have:u+A=2 ^ h*(u / 2 ^ h+A / 2 ^ h)+(u % 2 ^ h+A % 2 ^ h):=by
   have a1:=Nat.div_add_mod u (2 ^ h);have a2:=Nat.div_add_mod A (2 ^ h)
   rw [Nat.mul_add];omega
  rw [this,Nat.testBit_two_pow_mul_add _ hlt];simp
 have b1:(u / 2 ^ h).testBit 0=false:=by rw [← huh,Nat.testBit_div_two_pow];simp
 have b2:(A / 2 ^ h).testBit 0=false:=by rw [← hAh,Nat.testBit_div_two_pow];simp
 rw [e2] at hs
 simp [Nat.testBit_zero] at hs b1 b2
 omega
def Same (L:List (ℕ×ℕ)) (i j:ℕ):Prop:=∃s∈L,s.1 < i∧i < s.2∧s.1 < j∧j < s.2
def Good (l s:ℕ):Prop:=(∀i j,Same segsX i j -> l.testBit i=true -> l.testBit j=true -> s.testBit i=s.testBit j) ∧
 (∀i j,Same segsY i j -> l.testBit i=true -> l.testBit j=true -> s.testBit (NN+i)=s.testBit (NN+j))
lemma flS {L:List (ℕ×ℕ)} (hL:L.all segOk=true) {u:ℕ} (hu:∀i,u.testBit i=true→AA.testBit i=true)
 {s:ℕ×ℕ} (hs:s∈L) (hb:(u+AA).testBit s.2=true):∃i,s.1 < i∧i < s.2∧u.testBit i=true:=by
 have h:=all_eq_true.1 hL s hs
 simp only [segOk,and_eq_true,decide_eq_true_eq,not_eq_true'] at h
 refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
 . by_contra hc;have:=hu _ (by simpa using hc);rw [h.2] at this;simp at this
 . by_contra hc;have:=hu _ (by simpa using hc);rw [h.1.2] at this;simp at this
lemma htS (a b:ℕ):hit a b=hit b a:=by
 have h1:land (land a HX) b=land (land b HX) a:=by
  apply eq_of_testBit_eq;intro i;simp only [nl,testBit_and];cases a.testBit i<;>cases b.testBit i<;>cases HX.testBit i<;>rfl
 have h2:land a b=land b a:=Nat.and_comm a b
 simp only [hit,h1,h2]
lemma hSp {f e:ℕ} (h:hit f e=true):
 (∃s∈segsX,f.testBit s.2=true∧e.testBit s.2=true)∧(∃s∈segsY,f.testBit s.2=true∧e.testBit s.2=true):=by
 have aux:∀H,beq (land (land f e) H) 0=false→∃i,f.testBit i=true∧e.testBit i=true∧H.testBit i=true:=by
  intro H hH
  have hne:(f&&&e&&&H)≠0:=λ h0=>by rw [nl,nl,h0] at hH;simp at hH
  obtain ⟨i,hi⟩:=Nat.exists_testBit_of_ne_zero hne
  simp at hi;exact ⟨i,hi.1.1,hi.1.2,hi.2⟩
 have hfx:land (land f HX) e=land (land f e) HX:=by
  apply eq_of_testBit_eq;intro i;simp only [nl,testBit_and];cases f.testBit i<;>cases e.testBit i<;>cases HX.testBit i<;>rfl
 simp only [hit,hfx,bR] at h
 cases h1:beq (land (land f e) HX) 0 with
 | true=>rw [h1] at h;simp only [cond_true,Bool.false_eq_true] at h
 | false=>
  cases h2:beq (land (land f e) HY) 0 with
  | true=>rw [h1,h2] at h;simp only [cond_true,cond_false,Bool.false_eq_true] at h
  | false=>
   obtain ⟨i,a1,a2,a3⟩:=aux _ h1
   obtain ⟨j,b1,b2,b3⟩:=aux _ h2
   rw [HX_eq] at a3;rw [HY_eq] at b3
   obtain ⟨s,hs,rfl⟩:=bitsOf_bit a3
   obtain ⟨s',hs',rfl⟩:=bitsOf_bit b3
   exact ⟨⟨s,hs,a1,a2⟩,⟨s',hs',b1,b2⟩⟩
lemma hits_false {f:ℕ} {m:List ℕ} (h:∀e∈m,hit f e=false):hits f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih=>
  change (Bool.rec (motive:=λ _=>Bool) (hits f m) true (hit f e):Bool)=false
  rw [bR,h e (by simp),ih (λ x hx=>h x (by simp [hx]))];rfl
lemma Live.pos {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):0 < S.card:=by
 cases h with
 | stop=>simp
 | un=>exact card_pos.2 (Finset.insert_nonempty _ _)
 | bi=>exact card_pos.2 (Finset.insert_nonempty _ _)
def pk (n:ℕ) (f:ℕ→ℕ):ℕ:=∑ j∈Finset.range n,f j*2 ^ (5*j)
lemma pk_succ (n:ℕ) (f:ℕ→ℕ):pk (n+1) f=2 ^ (5*n)*f n+pk n f:=by
 rw [pk,Finset.sum_range_succ,← pk];ring
lemma pk_lt {n:ℕ} {f:ℕ→ℕ} (h:∀j < n,f j < 32):pk n f < 2 ^ (5*n):=by
 induction n with
 | zero=>simp [pk]
 | succ n ih=>
  have:=ih (λ j hj=>h j (by omega))
  have h2:=h n (by omega)
  rw [pk_succ,show 5*(n+1)=5*n+5 by ring,pow_add]
  have:2 ^ (5*n)*f n≤2 ^ (5*n)*31:=Nat.mul_le_mul_left _ (by omega)
  omega
lemma pk_add (n:ℕ) (f g:ℕ→ℕ):pk n f+pk n g=pk n (λ j=>f j+g j):=by
 simp [pk,← Finset.sum_add_distrib,add_mul]
lemma pCg {n:ℕ} {f g:ℕ→ℕ} (h:∀j < n,f j=g j):pk n f=pk n g:=
 Finset.sum_congr rfl λ j hj=>by rw [h j (by simpa using hj)]
lemma pSb {n:ℕ} {f g:ℕ→ℕ} (h:∀j < n,g j≤f j):pk n f-pk n g=pk n (λ j=>f j-g j):=by
 have:pk n (λ j=>f j-g j)+pk n g=pk n f:=by
  rw [pk_add];exact pCg λ j hj=>Nat.sub_add_cancel (h j hj)
 omega
lemma pk_guard {n:ℕ} {f:ℕ→ℕ} (h:∀j < n,16≤f j∧f j < 32):
 pk n f&&&pk n (λ _=>16)=pk n (λ _=>16):=by
 induction n with
 | zero=>simp [pk]
 | succ n ih=>
  have ih:=ih (λ j hj=>h j (by omega))
  have h1:pk n f < 2 ^ (5*n):=pk_lt λ j hj=>(h j (by omega)).2
  have h2:pk n (λ _=>16) < 2 ^ (5*n):=pk_lt λ _ _=>by omega
  have h3:f n&&&16=16:=by
   obtain ⟨a,b⟩:=h n (by omega)
   generalize f n=x at *
   interval_cases x<;>rfl
  rw [pk_succ,pk_succ]
  apply eq_of_testBit_eq;intro i
  rw [testBit_and,Nat.testBit_two_pow_mul_add _ h1,Nat.testBit_two_pow_mul_add _ h2]
  split_ifs with hi
  . rw [← testBit_and,ih]
  . rw [← testBit_and,h3]
def isPk (n x:ℕ):Prop:=∀i,x.testBit i=true -> i % 5=0∧i / 5 < n
lemma pk_of {n:ℕ}:∀{x:ℕ},isPk n x -> x=pk n (λ j=>(x.testBit (5*j)).toNat):=by
 induction n with
 | zero=>
  intro x h
  simp only [pk,Finset.range_zero,Finset.sum_empty]
  apply eq_of_testBit_eq;intro i
  by_contra hc
  have:=h i (by simpa using hc);omega
 | succ n ih=>
  intro x h
  have hm:isPk n (x % 2 ^ (5*n)):=by
   intro i hi
   simp only [Nat.testBit_mod_two_pow,and_eq_true,decide_eq_true_eq] at hi
   exact ⟨(h i hi.2).1,by omega⟩
  have e:=ih hm
  have hd:x / 2 ^ (5*n)=(x.testBit (5*n)).toNat:=by
   apply eq_of_testBit_eq;intro i
   rw [Nat.testBit_div_two_pow]
   cases i with
   | zero=>cases hb:x.testBit (5*n)<;>simp [hb]
   | succ i=>
    have e1:x.testBit (i+1+5*n)=false:=by
     by_contra hc
     have:=h _ (by simpa using hc);omega
    rw [e1]
    cases x.testBit (5*n)<;>simp [Nat.testBit_succ]
  rw [pk_succ,← hd]
  have e2:pk n (λ j=>(x.testBit (5*j)).toNat)=x % 2 ^ (5*n):=by
   conv_rhs=>rw [e]
   refine pCg λ j hj=>?_
   rw [Nat.testBit_mod_two_pow];simp [show 5*j < 5*n by omega]
  rw [e2];exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y:ℕ} (hx:isPk n x):isPk n (x&&&y):=λ i hi=>hx i (by simp at hi;exact hi.1)
lemma isPk_or {n x y:ℕ} (hx:isPk n x) (hy:isPk n y):isPk n (x|||y):=λ i hi=>by
 simp at hi;exact hi.elim (hx i) (hy i)
def fl (w:W) (j:ℕ):ℕ:=(w.c.testBit (5*j)).toNat
lemma flL (w:W) (j:ℕ):fl w j≤1:=by unfold fl;cases w.c.testBit (5*j)<;>simp
def cnt (v:List W) (j:ℕ):ℕ:=(v.map (λ w=>fl w j)).sum
lemma cCs (w:W) (v:List W) (j:ℕ):cnt (w :: v) j=fl w j+cnt v j:=by simp [cnt]
lemma cPm {v v':List W} (h:v.Perm v') (j:ℕ):cnt v j=cnt v' j:=(h.map _).sum_eq
structure WOk (P:List ℕ) (w:W):Prop where
 pa:isPk P.length w.a
 pb:isPk P.length w.b
 ec:w.c=w.a|||w.b
 ca:∀j < P.length,w.a.testBit (5*j)=true -> w.s&&&P.getD j 0=0
 cb:∀j < P.length,w.b.testBit (5*j)=true -> w.s&&&P.getD j 0=P.getD j 0
lemma WOk.pc {P:List ℕ} {w:W} (h:WOk P w):isPk P.length w.c:=by rw [h.ec];exact isPk_or h.pa h.pb
lemma WOk.cst {P:List ℕ} {w:W} (h:WOk P w) {j:ℕ} (hj:j < P.length) (hf:w.c.testBit (5*j)=true):
 Cst (P.getD j 0) w.s:=by
 rw [h.ec,testBit_or,or_eq_true] at hf
 exact hf.elim (λ h1=>Or.inl (h.ca j hj h1)) (λ h1=>Or.inr (h.cb j hj h1))
def Cl (bs:Bool) (P:List ℕ) (T k t:ℕ) (b:ℕ→ℕ) (S:Finset ℕ):Prop:=
 bif bs then ∀j < P.length,∀q u,u≤t -> q+b j+t < k+u →
  ¬ Stp (P.getD j 0) (T&&&P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
 else ∀j < P.length,∀q,q+b j < k →
  ¬ Sol Z0 (P.getD j 0) (T&&&P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure SpOk (l:ℕ) (w:W):Prop where
 ep:w.p=land w.s l
 eq:w.q=land (shiftRight w.s NN) l
 es0:w.sp0=sp false l w.s
 esN:w.spN=Nat.xor w.q (land w.p w.q)
lemma mWs (l s a b c r:ℕ):SpOk l (mkWC l s a b c r):=by
 refine ⟨rfl,rfl,?_,rfl⟩
 apply eq_of_testBit_eq;intro i
 simp only [mkWC,spB,nl,nx,nsr,testBit_xor,testBit_and,testBit_shiftRight]
 cases l.testBit i
 . simp
 . simp only [Bool.and_true,Bool.true_and,sepb,Bool.cond_false]
   cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma spW_eq {l:ℕ} {w:W} (h:SpOk l w) (d:Bool):spW d w=sp d l w.s:=by
 cases d
 . exact h.es0
 . apply eq_of_testBit_eq;intro i
   have he0:=congrArg (λ n=>n.testBit i) h.es0
   have heN:=congrArg (λ n=>n.testBit i) h.esN
   have hep:=congrArg (λ n=>n.testBit i) h.ep
   have heq:=congrArg (λ n=>n.testBit i) h.eq
   change (w.sp0|||w.spN).testBit i=(sp true l w.s).testBit i
   simp only [testBit_or,he0,heN,hep,heq,spB,nl,nx,nsr,testBit_xor,testBit_and,testBit_shiftRight]
   cases l.testBit i
   . simp
   . simp only [Bool.and_true,Bool.true_and,sepb,Bool.cond_false,Bool.cond_true]
     cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
lemma spN_eq {l m:ℕ} {w:W} (hlm:∀i,l.testBit i=true -> m.testBit i=true∧m.testBit (NN+i)=true) (h:SpOk l w):
 w.spN=sp false l (w.s^^^m):=by
 rw [h.esN,h.ep,h.eq]
 apply eq_of_testBit_eq;intro i
 simp only [nl,nx,nsr,testBit_xor,testBit_and,testBit_shiftRight,spB]
 cases hli:l.testBit i
 . simp
 . obtain ⟨hm1,hm2⟩:=hlm i hli
   simp only [hli,Bool.true_and,Bool.and_true,sepb,Bool.cond_false,testBit_xor,hm1,hm2]
   cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
lemma tWe {d:Bool} {l:ℕ} {v:List W} (hv:∀w∈v,SpOk l w):
 ∀a b,tGW d v a b=tGo d l v a b:=by
 induction v with
 | nil=>intro a b;rfl
 | cons w v ih=>
  intro a b
  change tGW d v (lor a (spW d w)) (lor b (land a (spW d w)))=tGo d l v (lor a (sp d l w.s)) (lor b (land a (sp d l w.s)))
  rw [spW_eq (hv w (by simp)),ih (λ u hu=>hv u (by simp [hu]))]
lemma wWe {d:Bool} {l:ℕ} {v:List W} (hv:∀w∈v,SpOk l w):wW0 d l v=wst d l v:=by
 unfold wW0 wst twice;rw [tWe hv]
structure StOk (bs:Bool) (P:List ℕ) (T l k t z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:Rep v S
 wok:∀w∈v,WOk P w
 good:∀w∈v,Good l w.s
 spok:∀w∈v,SpOk l w
 bud:∃b:ℕ→ℕ,(∀j < P.length,b j≤15)∧Cl bs P T k t b S∧z=pk P.length (λ j=>16+b j-cnt v j)
structure Ctx (P:List ℕ) (l m g T:ℕ):Prop where
 lg:∀i,l.testBit i=true→Lg NN m T i∧AA.testBit i=true
 hP:∀j < P.length,P.getD j 0&&&m=P.getD j 0∧T&&&P.getD j 0≠0∧T&&&P.getD j 0≠P.getD j 0
 hg:g=pk P.length (λ _=>16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cLe {bs:Bool} {k k' t:ℕ} {v:List W} {S:Finset ℕ} {b:ℕ→ℕ} (hr:Rep v S) (hw:∀w∈v,WOk P w)
 (hc:Cl bs P T k t b S) (hm:Min R m T k' t S) (hk:k'≤k):∀j < P.length,cnt v j≤b j:=by
 intro j hj
 obtain ⟨p1,p2,p3⟩:=X.hP j hj
 have hle_b:(S.filter (Cst (P.getD j 0))).card≤b j:=by
  cases bs with
  | false=>
   obtain ⟨q,hq,hs⟩:=hm.const p1 p2 p3
   have hqb:¬ q+b j < k:=λ h=>hc j hj q h hs
   omega
  | true=>
   obtain ⟨q,u,hu,hq,hs⟩:=hm.projectCount p1 p2 p3
   have hqb:¬ q+b j+t < k+u:=λ h=>hc j hj q u hu h hs
   omega
 have:cnt v j≤(S.filter (Cst (P.getD j 0))).card:=by
  have e:cnt v j=(v.filter (λ w=>w.c.testBit (5*j))).length:=by
   clear hr hw
   induction v with
   | nil=>rfl
   | cons w v ih=>
    rw [cCs,ih,filter_cons,fl]
    cases w.c.testBit (5*j)<;>simp;omega
  rw [e,← length_map W.s,← List.toFinset_card_of_nodup (hr.1.sublist (filter_sublist.map _))]
  apply card_le_card
  intro x hx
  simp only [mem_toFinset,mem_map,mem_filter] at hx
  obtain ⟨w,⟨h1,h2⟩,rfl⟩:=hx
  rw [Finset.mem_filter]
  exact ⟨hr.mem.2 ⟨w,h1,rfl⟩,(hw w h1).cst hj h2⟩
 omega
lemma gOk {bs:Bool} {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hr:StOk bs P T l k t z v S) (hm:Min R m T k' t S) (hk:k'≤k):
 beq (land z g) g=true:=by
 obtain ⟨b,hb,hc,hz⟩:=hr.bud
 have hle:=cLe X hr.rep hr.wok hc hm hk
 rw [nl,hz,X.hg,pk_guard];· simp
 intro j hj
 have:=hb j hj;have:=hle j hj;omega
lemma chS {bs:Bool} {f:ℕ→List W→Bool} {z t k k':ℕ} {r:List W} {S:Finset ℕ}
 {mk:(List W→Bool)→Bool} (hmk:∀h,mk h=h r)
 (hr:StOk bs P T l k t z r S) (hm:Min R m T k' t S) (hk:k'≤k) (h:chd f g mk z=false):f z r=false:=by
 simp only [chd,bR,st_eq,gOk X hr hm hk,cond_true,hmk] at h
 exact h
end sound
lemma rm_eq (x y:ℕ) (v:List W):∀h,rm x y v h=h (v.filter (λ w=>!(beq w.s x||beq w.s y))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih=>
  intro h
  change (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) (rm x y v (λ r=>h (w :: r)))
   (rm x y v h) (beq w.s y)) (rm x y v h) (beq w.s x):Bool)=_
  rw [bR,bR,ih,ih,filter_cons]
  cases beq w.s x<;>cases beq w.s y<;>simp
lemma rm1_eq (x:ℕ) (v:List W):∀h,rm1 x v h=h (v.filter (λ w=>!(beq w.s x||beq w.s x))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih=>
  intro h
  change (Bool.rec (motive:=λ _=>Bool) (rm1 x v (λ r=>h (w :: r))) (rm1 x v h) (beq w.s x):Bool)=_
  rw [bR,ih,ih,filter_cons]
  cases beq w.s x<;>simp
lemma iSp (o:W) (v:List W) (hv:∀w∈v,w.s≠o.s):∃r:List W,r.Perm (o :: v)∧∀h,ins o v h=h r:=by
 induction v with
 | nil=>exact ⟨[o],List.Perm.refl _,λ h=>rfl⟩
 | cons w v ih=>
  obtain ⟨r,hp,hr⟩:=ih λ w' hw'=>hv w' (by simp [hw'])
  have e:∀h,ins o (w :: v) h=bif ble w.s o.s then (bif beq o.s w.s then false else h (o :: w :: v)) else ins o v (λ r=>h (w :: r)):=by
   intro h
   change (Bool.rec (motive:=λ _=>Bool) (ins o v (λ r=>h (w :: r)))
    (Bool.rec (motive:=λ _=>Bool) (h (o :: w :: v)) false (beq o.s w.s)) (ble w.s o.s):Bool)=_
   rw [bR,bR]
  cases hb:ble w.s o.s with
  | true=>
   refine ⟨o :: w :: v,List.Perm.refl _,λ h=>?_⟩
   have:beq o.s w.s=false:=eq_false_iff.2 λ h=>hv w (by simp) (eq_of_beq_eq_true h).symm
   rw [e,hb,this];rfl
  | false=>
   refine ⟨w :: r,(List.Perm.cons w hp).trans (List.Perm.swap _ _ _),λ h=>?_⟩
   rw [e,hb,hr];rfl
lemma fPm {v:List W} (hv:(v.map W.s).Nodup) {a:W} (ha:a∈v):
 (a :: v.filter (λ w=>!beq w.s a.s)).Perm v:=by
 induction v with
 | nil=>simp at ha
 | cons w v ih=>
  simp only [map_cons,nodup_cons,mem_map,not_exists,not_and] at hv
  have hne:∀x y:ℕ,x≠y→beq x y=false:=λ x y h=>eq_false_iff.2 λ h'=>h (eq_of_beq_eq_true h')
  simp only [mem_cons] at ha
  rcases ha with rfl|ha
  . have:v.filter (λ w=>!beq w.s a.s)=v:=by
     rw [List.filter_eq_self]
     intro w' hw'
     rw [hne _ _ (hv.1 w' hw')];rfl
    rw [filter_cons,this];simp
  . rw [filter_cons,hne w.s a.s (λ e=>hv.1 a ha e.symm)]
    simp only [Bool.not_false,if_true]
    exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v:List W} {x y:ℕ}:v.filter (λ w=>!(beq w.s x||beq w.s y)) =
 (v.filter (λ w=>!beq w.s x)).filter (λ w=>!beq w.s y):=by
 rw [List.filter_filter];congr 1;funext w;cases beq w.s x<;>cases beq w.s y<;>rfl
lemma filter1 {v:List W} {x:ℕ}:v.filter (λ w=>!(beq w.s x||beq w.s x))=v.filter (λ w=>!beq w.s x):=by
 congr 1;funext w;cases beq w.s x<;>rfl
inductive Shp (o a c:W) (v:List W):Bool→Bool→List W→Prop
 | ff {r}:(a :: c :: r).Perm (o :: v)→Shp o a c v false false r
 | tf {r}:(c :: r).Perm (o :: v)→Shp o a c v true false r
 | ft {r}:(a :: r).Perm (o :: v)→Shp o a c v false true r
 | tt {r}:r.Perm (o :: v)→Shp o a c v true true r
lemma Shp.cnt {o a c:W} {v r:List W} {ka kc:Bool} (h:Shp o a c v ka kc r) (j:ℕ):
 cnt r j+(bif ka then 0 else fl a j)+(bif kc then 0 else fl c j)=fl o j+cnt v j:=by
 cases h with
 | ff h=>have:=cPm h j;simp only [cCs] at this;simp;omega
 | tf h=>have:=cPm h j;simp only [cCs] at this;simp;omega
 | ft h=>have:=cPm h j;simp only [cCs] at this;simp;omega
 | tt h=>have:=cPm h j;simp only [cCs] at this;simp;omega
lemma Shp.mem {o a c:W} {v r:List W} {ka kc:Bool} (h:Shp o a c v ka kc r) {w:W} (hw:w∈r):w=o∨w∈v:=by
 have:w∈o :: v:=by
  cases h with
  | ff h=>exact h.subset (by simp [hw])
  | tf h=>exact h.subset (by simp [hw])
  | ft h=>exact h.subset (by simp [hw])
  | tt h=>exact h.subset (by simp [hw])
 simpa using this
lemma Shp.len {o a c:W} {v r:List W} {ka kc:Bool} (h:Shp o a c v ka kc r):
 r.length+(bif ka then 0 else 1)+(bif kc then 0 else 1)=v.length+1:=by
 cases h with
 | ff h=>have:=h.length_eq;simp at this ⊢;omega
 | tf h=>have:=h.length_eq;simp at this ⊢;omega
 | ft h=>have:=h.length_eq;simp at this ⊢;omega
 | tt h=>have:=h.length_eq;simp at this ⊢;omega
lemma Shp.rep {o a c:W} {v r:List W} {ka kc:Bool} (h:Shp o a c v ka kc r) {S S':Finset ℕ} (hr:Rep v S)
 (ha:a∈v) (hc:c∈v) (hac:a.s≠c.s) (ho:o.s∉S)
 (hS:∀x,x∈S'↔x=o.s∨(x∈S∧(x=a.s -> ka=true)∧(x=c.s -> kc=true))):Rep r S':=by
 have hov:((o :: v).map W.s).Nodup:=by
  simp only [map_cons,nodup_cons]
  refine ⟨λ hm=>ho ?_,hr.1⟩
  rw [← hr.2];simpa using hm
 have hvS:∀x,x∈v.map W.s↔x∈S:=λ x=>by rw [← hr.2];simp
 have hm:∀x,x∈(o :: v).map W.s↔x=o.s∨x∈S:=λ x=>by simp only [map_cons,mem_cons,hvS]
 have haS:=(hvS a.s).1 (mem_map_of_mem ha)
 have hcS:=(hvS c.s).1 (mem_map_of_mem hc)
 have hao:a.s≠o.s:=λ e=>ho (e▸haS)
 have hco:c.s≠o.s:=λ e=>ho (e▸hcS)
 cases h with
 | ff h=>
  have hn:=(h.map W.s).nodup_iff.2 hov
  simp only [map_cons,nodup_cons,mem_cons,not_or] at hn
  refine ⟨hn.2.2,Finset.ext λ x=>?_⟩
  have hx:=(h.map W.s).mem_iff (a:=x)
  rw [hm] at hx;simp only [map_cons,mem_cons] at hx
  rw [mem_toFinset,hS]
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
 | tf h=>
  have hn:=(h.map W.s).nodup_iff.2 hov
  simp only [map_cons,nodup_cons] at hn
  refine ⟨hn.2,Finset.ext λ x=>?_⟩
  have hx:=(h.map W.s).mem_iff (a:=x)
  rw [hm] at hx;simp only [map_cons,mem_cons] at hx
  rw [mem_toFinset,hS]
  constructor
  . intro h1
    have n2:x≠c.s:=λ e=>hn.1 (e▸h1)
    rcases hx.1 (Or.inr h1) with e|e
    . exact Or.inl e
    . exact Or.inr ⟨e,λ _=>rfl,λ e=>absurd e n2⟩
  . rintro (e|⟨e,f1,f2⟩)
    . exact (hx.2 (Or.inl e)).resolve_left λ e'=>hco (e'.symm.trans e)
    . exact (hx.2 (Or.inr e)).resolve_left λ e'=>by simpa using f2 e'
 | ft h=>
  have hn:=(h.map W.s).nodup_iff.2 hov
  simp only [map_cons,nodup_cons] at hn
  refine ⟨hn.2,Finset.ext λ x=>?_⟩
  have hx:=(h.map W.s).mem_iff (a:=x)
  rw [hm] at hx;simp only [map_cons,mem_cons] at hx
  rw [mem_toFinset,hS]
  constructor
  . intro h1
    have n2:x≠a.s:=λ e=>hn.1 (e▸h1)
    rcases hx.1 (Or.inr h1) with e|e
    . exact Or.inl e
    . exact Or.inr ⟨e,λ e=>absurd e n2,λ _=>rfl⟩
  . rintro (e|⟨e,f1,f2⟩)
    . exact (hx.2 (Or.inl e)).resolve_left λ e'=>hao (e'.symm.trans e)
    . exact (hx.2 (Or.inr e)).resolve_left λ e'=>by simpa using f1 e'
 | tt h=>
  have hn:=(h.map W.s).nodup_iff.2 hov
  refine ⟨hn,Finset.ext λ x=>?_⟩
  have hx:=(h.map W.s).mem_iff (a:=x)
  rw [hm] at hx
  rw [mem_toFinset,hS,hx];simp
lemma shA {o a c:W} {v r:List W} (ho:∀w∈v,w.s≠o.s) (hp:r.Perm (o :: v)) (hv:(v.map W.s).Nodup)
 (ha:a∈v) (hc:c∈v) (hac:a.s≠c.s):
 Shp o a c v false false (r.filter (λ w=>!(beq w.s a.s||beq w.s c.s))) ∧
 Shp o a c v true false (r.filter (λ w=>!(beq w.s c.s||beq w.s c.s))) ∧
 Shp o a c v false true (r.filter (λ w=>!(beq w.s a.s||beq w.s a.s)))∧Shp o a c v true true r:=by
 have hnd:(r.map W.s).Nodup:=by
  refine (hp.map W.s).nodup_iff.2 ?_
  simp only [map_cons,nodup_cons,mem_map,not_exists,not_and]
  exact ⟨λ w hw=>ho w hw,hv⟩
 have har:a∈r:=hp.symm.subset (by simp [ha])
 have hcr:c∈r:=hp.symm.subset (by simp [hc])
 refine ⟨.ff ?_,.tf ?_,.ft ?_,.tt hp⟩
 . rw [filter2]
   have h1:=fPm hnd har
   have h2:c∈r.filter (λ w=>!beq w.s a.s):=by
    rw [mem_filter];refine ⟨hcr,?_⟩
    rw [eq_false_iff.2 λ h=>hac (eq_of_beq_eq_true h).symm];rfl
   exact ((fPm (hnd.sublist (filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
 . rw [filter1];exact (fPm hnd hcr).trans hp
 . rw [filter1];exact (fPm hnd har).trans hp
lemma cnt_two {v:List W} {a c:W} (ha:a∈v) (hc:c∈v) (hv:(v.map W.s).Nodup) (hac:a.s≠c.s) (j:ℕ):
 fl a j+fl c j≤cnt v j:=by
 have h1:=cPm (fPm hv ha) j
 have h2:c∈v.filter (λ w=>!beq w.s a.s):=by
  rw [mem_filter];refine ⟨hc,?_⟩
  rw [eq_false_iff.2 λ h=>hac (eq_of_beq_eq_true h).symm];rfl
 have h3:=cPm (fPm (hv.sublist (filter_sublist.map _)) h2) j
 simp only [cCs] at h1 h3;omega
lemma cnt_one {v:List W} {a:W} (ha:a∈v) (hv:(v.map W.s).Nodup) (j:ℕ):fl a j≤cnt v j:=by
 have h1:=cPm (fPm hv ha) j
 simp only [cCs] at h1;omega
def oWR (nr:ℕ) (d:Bool) (a c:W):W:=
 bif d then
  (λ p q=>(λ pq=>⟨a.s|||c.s,a.a&&&c.a,a.b|||c.b,(a.a&&&c.a)|||(a.b|||c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq⟩) (land p q)) (lor a.p c.p) (lor a.q c.q)
 else
  (λ p q=>(λ pq=>⟨a.s&&&c.s,a.a|||c.a,a.b&&&c.b,(a.a|||c.a)|||(a.b&&&c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq⟩) (land p q)) (land a.p c.p) (land a.q c.q)
def opW (d:Bool) (a c:W):W:=oWR 0 d a c
lemma oWRs (nr:ℕ) (d:Bool) (a c:W):(oWR nr d a c).s=op d a.s c.s:=by cases d<;>rfl
lemma oWRr (nr:ℕ) (d:Bool) (a c:W):(oWR nr d a c).r=nr:=by cases d<;>rfl
lemma oWRc (nr:ℕ) (d:Bool) (a c:W):(oWR nr d a c).c=(opW d a c).c:=by cases d<;>rfl
lemma oWs {l:ℕ} {a c:W} (d:Bool) (ha:SpOk l a) (hc:SpOk l c):SpOk l (opW d a c):=by
 have ep:(opW d a c).p=land (opW d a c).s l:=by
  cases d<;>(apply eq_of_testBit_eq;intro i;simp only [opW,oWR,Bool.cond_false,Bool.cond_true,nl,no,testBit_and,testBit_or,ha.ep,hc.ep];cases a.s.testBit i<;>cases c.s.testBit i<;>cases l.testBit i<;>rfl)
 have eq:(opW d a c).q=land (shiftRight (opW d a c).s NN) l:=by
  cases d<;>(apply eq_of_testBit_eq;intro i;simp only [opW,oWR,Bool.cond_false,Bool.cond_true,nl,no,nsr,testBit_and,testBit_or,testBit_shiftRight,ha.eq,hc.eq];cases a.s.testBit (NN+i)<;>cases c.s.testBit (NN+i)<;>cases l.testBit i<;>rfl)
 refine ⟨ep,eq,?_,by cases d<;>rfl⟩
 have hsp:(opW d a c).sp0=Nat.xor (opW d a c).p (land (opW d a c).p (opW d a c).q):=by cases d<;>rfl
 rw [hsp,ep,eq];apply eq_of_testBit_eq;intro i
 simp only [nl,nx,nsr,spB,testBit_xor,testBit_and,testBit_shiftRight]
 cases l.testBit i
 . simp
 . simp only [Bool.and_true,Bool.true_and,sepb,Bool.cond_false]
   cases (opW d a c).s.testBit i<;>cases (opW d a c).s.testBit (NN+i)<;>rfl
lemma oWRk {l:ℕ} {a c:W} (nr:ℕ) (d:Bool) (ha:SpOk l a) (hc:SpOk l c):SpOk l (oWR nr d a c):=by
 have h:=oWs d ha hc;cases d<;>exact ⟨h.ep,h.eq,h.es0,h.esN⟩
lemma oWs2 (d:Bool) (a c:W):(opW d a c).s=op d a.s c.s:=oWRs 0 d a c
lemma oWRo {P:List ℕ} {a c:W} (nr:ℕ) (d:Bool) (ha:WOk P a) (hc:WOk P c):WOk P (oWR nr d a c):=by
 cases d
 . refine ⟨isPk_or ha.pa hc.pa,isPk_and ha.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   . have h:(a.a|||c.a).testBit (5*j)=true:=h
     rw [testBit_or,or_eq_true] at h
     rw [oWRs nr,and_op]
     rcases h with h|h
     . rw [ha.ca j hj h];simp [op]
     . rw [hc.ca j hj h];simp [op]
   . have h:(a.b&&&c.b).testBit (5*j)=true:=h
     rw [testBit_and,and_eq_true] at h
     rw [oWRs nr,and_op,ha.cb j hj h.1,hc.cb j hj h.2,op_self]
 . refine ⟨isPk_and ha.pa,isPk_or ha.pb hc.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   . have h:(a.a&&&c.a).testBit (5*j)=true:=h
     rw [testBit_and,and_eq_true] at h
     rw [oWRs nr,and_op,ha.ca j hj h.1,hc.ca j hj h.2,op_self]
   . have h:(a.b|||c.b).testBit (5*j)=true:=h
     rw [testBit_or,or_eq_true] at h
     rw [oWRs nr,and_op]
     rcases h with h|h
     . rw [ha.cb j hj h];apply eq_of_testBit_eq;intro i;simp [op]
     . rw [hc.cb j hj h];apply eq_of_testBit_eq;intro i;simp [op]
lemma opW_ok {P:List ℕ} {a c:W} (d:Bool) (ha:WOk P a) (hc:WOk P c):WOk P (opW d a c):=oWRo 0 d ha hc
lemma op_good {l x y:ℕ} (d:Bool) (hx:Good l x) (hy:Good l y):Good l (op d x y):=by
 refine ⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
 . rw [opB,opB,hx.1 i j h h1 h2,hy.1 i j h h1 h2]
 . rw [opB,opB,hx.2 i j h h1 h2,hy.2 i j h h1 h2]
lemma fl_and {P:List ℕ} {a c:W} (ha:WOk P a):a.c&&&c.c=pk P.length (λ j=>fl a j*fl c j):=by
 rw [pk_of (isPk_and (y:=c.c) ha.pc)]
 refine pCg λ j _=>?_
 rw [testBit_and];unfold fl;cases a.c.testBit (5*j)<;>cases c.c.testBit (5*j)<;>rfl
lemma fl_pk {P:List ℕ} {a:W} (ha:WOk P a):a.c=pk P.length (fl a):=pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bSt {bs:Bool} {nr k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {d':Bool} {a c:W} {ka kc:Bool}
 (hs:StOk bs P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hb:Bi R d' a.s c.s S S')
 (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v) (hka:ka=decide (a.s∈S')) (hkc:kc=decide (c.s∈S'))
 (hsh:Shp (oWR nr d' a c) a c v ka kc r):
 StOk bs P T l k t (z+(a.c&&&c.c)-(opW d' a c).c-(bif ka then a.c else 0)-(bif kc then c.c else 0)) r S' ∧
 (∀da dc:Bool,(da=false -> ka=true)→(dc=false -> kc=true) →
  beq (land (z+(a.c&&&c.c)-(opW d' a c).c-(bif da then 0 else a.c)-(bif dc then 0 else c.c)) g) g=true):=by
 obtain ⟨b,hb15,hcl,hz⟩:=hs.bud
 have hle:=cLe X hs.rep hs.wok hcl hm (by omega)
 have hab:a.s≠c.s:=hb.1
 have hfr:=hb.fresh hl hm.2
 have hfS:(oWR nr d' a c).s∉S:=by rw [oWRs];exact λ h=>hfr (sC _ _ (by simpa using h))
 have wa:=hs.wok a ha;have wc:=hs.wok c hc
 have wo:=oWRo nr d' wa wc
 have hrep:Rep r S':=by
  refine hsh.rep hs.rep ha hc hab hfS λ x=>?_
  obtain ⟨_,U,e1,e2,_⟩:=hb
  rw [oWRs] at hfS ⊢
  rw [e2,mem_insert]
  constructor
  . rintro (h|h)
    . exact Or.inl h
    . refine Or.inr ⟨by rw [e1];simp [h],?_,?_⟩
      . rintro rfl;rw [hka,e2];simp [h]
      . rintro rfl;rw [hkc,e2];simp [h]
  . rintro (h|⟨h,f1,f2⟩)
    . exact Or.inl h
    . rw [e1] at h;simp only [mem_insert] at h
      rcases h with h|h|h
      . have:=f1 h;rw [hka,decide_eq_true_eq,e2,mem_insert] at this;rw [h];exact this
      . have:=f2 h;rw [hkc,decide_eq_true_eq,e2,mem_insert] at this;rw [h];exact this
      . exact Or.inr h
 have hwok:∀w∈r,WOk P w:=λ w hw=>(hsh.mem hw).elim (λ e=>e▸wo) (hs.wok w)
 have hgood:∀w∈r,Good l w.s:=λ w hw=>by
  rcases hsh.mem hw with rfl|h
  . rw [oWRs];exact op_good _ (hs.good a ha) (hs.good c hc)
  . exact hs.good w h
 let b':ℕ→ℕ:=λ j=>b j-max (fl a j) (fl c j)
 have hcl':Cl bs P T k t b' S':=by
  cases bs with
  | false=>
   intro j hj q hq hsol;have hl1:=hle j hj;have h2:=cnt_two ha hc hs.rep.1 hab j;simp only [b'] at hq
   by_cases hkill:a.c.testBit (5*j)=true∨c.c.testBit (5*j)=true
   . refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
     have:1≤max (fl a j) (fl c j):=by rcases hkill with h|h<;>simp [fl,h]
     have:=flL a j;have:=flL c j;omega
   . push Not at hkill;refine hcl j hj (q+1) ?_ (hb.im hsol)
     have e1:fl a j=0:=by simp [fl,hkill.1]
     have e2:fl c j=0:=by simp [fl,hkill.2]
     rw [e1,e2] at hq;simp at hq;omega
  | true=>
   intro j hj q u hu hq hsol;have hl1:=hle j hj;have h2:=cnt_two ha hc hs.rep.1 hab j;simp only [b'] at hq
   by_cases hkill:a.c.testBit (5*j)=true∨c.c.testBit (5*j)=true
   . refine hcl j hj q u hu ?_ (hb.stepKill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
     have:1≤max (fl a j) (fl c j):=by rcases hkill with h|h<;>simp [fl,h]
     have:=flL a j;have:=flL c j;omega
   . push Not at hkill;refine hcl j hj (q+1) u hu ?_ (hb.stepIm hsol)
     have e1:fl a j=0:=by simp [fl,hkill.1]
     have e2:fl c j=0:=by simp [fl,hkill.2]
     rw [e1,e2] at hq;simp at hq;omega
 have hmin:=hb.min hl hm.2
 have hle':=cLe X hrep hwok hcl' hmin hk
 have num:∀j < P.length,1≤16+b j-cnt v j+fl a j*fl c j∧fl (opW d' a c) j≤1 ∧
  16≤16+b j-cnt v j+fl a j*fl c j-fl (opW d' a c) j∧16+b j-cnt v j+fl a j*fl c j-fl (opW d' a c) j < 32 ∧
  16+b j-cnt v j+fl a j*fl c j-fl (opW d' a c) j-(bif ka then fl a j else 0)-(bif kc then fl c j else 0)=16+b' j-cnt r j:=by
  intro j hj
  have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_two ha hc hs.rep.1 hab j;have q4:=hb15 j hj
  have q5:=hsh.cnt j;have q6:=flL a j;have q7:=flL c j;have q8:fl (oWR nr d' a c) j≤1:=flL (oWR nr d' a c) j
  have eflO:fl (oWR nr d' a c) j=fl (opW d' a c) j:=by simp [fl,oWRc]
  rw [eflO] at q5 q8
  simp only [b'] at q2 ⊢
  generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (opW d' a c) j=fo at *
  interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5 ⊢<;>omega
 have e1:z+(a.c&&&c.c)-(opW d' a c).c=pk P.length (λ j=>16+b j-cnt v j+fl a j*fl c j-fl (opW d' a c) j):=by
  rw [hz,fl_and wa,← oWRc nr,fl_pk wo,pk_add,pSb]
  . exact pCg λ j _=>by simp [fl,oWRc]
  . intro j hj;have:=num j hj;simp [fl,oWRc] at *;omega
 have hspok:∀w∈r,SpOk l w:=λ w hw=>by
  rcases hsh.mem hw with rfl|hw;exact oWRk nr d' (hs.spok a ha) (hs.spok c hc);exact hs.spok w hw
 refine ⟨⟨hrep,hwok,hgood,hspok,b',λ j hj=>?_,hcl',?_⟩,?_⟩
 . have:=hb15 j hj;simp only [b'];omega
 . rw [e1]
   have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):=by
    cases ka
    . simp [pk]
    . exact fl_pk wa
   have ec:(bif kc then c.c else 0)=pk P.length (λ j=>bif kc then fl c j else 0):=by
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
   have e2:(bif da then 0 else a.c)=pk P.length (λ j=>bif da then 0 else fl a j):=by cases da with|false=>exact fl_pk wa|true=>simp [pk]
   have e3:(bif dc then 0 else c.c)=pk P.length (λ j=>bif dc then 0 else fl c j):=by cases dc with|false=>exact fl_pk wc|true=>simp [pk]
   rw [e1,e2,e3,pSb,pSb,nl,X.hg,pk_guard];· simp
   . intro j hj;have q2:=hle' j hj;have q4:=hb15 j hj;have q6:=flL a j;have q7:=flL c j
     have hn:=num j hj;simp only [b'] at q2 hn
     cases da<;>cases dc<;>cases ka<;>cases kc<;>simp at hda hdc hn ⊢<;>omega
   . intro j hj;have:=num j hj;have:=flL a j;have:=flL c j;cases da<;>cases dc<;>simp<;>omega
   . intro j hj;have:=num j hj;have:=flL a j;cases da<;>simp<;>omega
lemma drop_ok {k' t:ℕ} {v:List W} {S S':Finset ℕ} {d':Bool} {a c:W} {i:ℕ} (hr:Rep v S)
 (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S')
 (ha:a∈v) (hk:a.s∉S')
 (hu:(land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i=true):
 bif d' then c.s.testBit (NN+i)=false else c.s.testBit i=true:=by
 obtain ⟨hli,u1,u2⟩:=uq_of hr ha hu
 obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i hli
 obtain ⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2
 have hac:c.s≠a.s:=hb.1.symm
 have hsub:=hb.sub.2.2 hw
 rw [mem_insert] at hsub
 have hg:sepb NN (pos' t) (op d' a.s c.s) i=true:=by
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
def mkx (d:Bool) (l o:ℕ) (w:W):X:=⟨w,w.s,w.p,w.q,land (sp d l w.s) o⟩
lemma mXo {d:Bool} {l o:ℕ} {v:List W} (hv:∀w∈v,SpOk l w):
 mkX d l o v=v.map (mkx d l o):=by
 induction v with
 | nil=>rfl
 | cons w t ih=>
  change ⟨w,w.s,w.p,w.q,land (spW d w) o⟩ :: mkX d l o t=mkx d l o w :: t.map (mkx d l o)
  rw [ih (λ u hu=>hv u (by simp [hu])),spW_eq (hv w (by simp))];rfl
lemma mkX_eq {d:Bool} {l:ℕ} {v:List W} (hv:∀w∈v,SpOk l w):
 mkX d l (wW0 d l v) v=v.map (mkx d l (wst d l v)):=by
 rw [wWe hv];exact mXo hv
lemma f2N {l o:ℕ} {w:W} (hw:SpOk l w) (h0:beq (land w.sp0 o) 0=true):
 add (land w.spN o) AA=flag2 true l o w:=by
 have he0:land (sp false l w.s) o=0:=by rw [← hw.es0];exact eq_of_beq_eq_true h0
 unfold flag2;dsimp only;rw [he0,beq_refl];dsimp only;unfold flag
 congr 1;rw [← spW_eq hw true]
 apply eq_of_testBit_eq;intro i
 have b0:=congrArg (λ n=>n.testBit i) he0;rw [← hw.es0] at b0
 simp only [spW,nl,no,testBit_and,testBit_or,Nat.zero_testBit] at b0 ⊢
 cases hb0:w.sp0.testBit i<;>cases hb1:w.spN.testBit i<;>cases ho:o.testBit i<;>simp_all
lemma fWe {d:Bool} {l o:ℕ} {v:List W} (hv:∀w∈v,SpOk l w):
 fLW d o v=(v.filter (λ w=>!beq (land w.sp0 o) 0||(d&&!beq (land w.spN o) 0))).map (λ w=>flag2 d l o w):=by
 induction v with
 | nil=>rfl
 | cons w v ih=>
  have hw:=hv w (by simp)
  have ih':=ih (λ u hu=>hv u (by simp [hu]))
  change Bool.rec (motive:=λ _=>List Nat) (add (land w.sp0 o) AA :: fLW d o v)
   (Bool.rec (motive:=λ _=>List Nat) (fLW d o v)
    (Bool.rec (motive:=λ _=>List Nat) (add (land w.spN o) AA :: fLW d o v) (fLW d o v) (beq (land w.spN o) 0)) d)
   (beq (land w.sp0 o) 0)=_
  rw [ih']
  cases h0:beq (land w.sp0 o) 0 with
  | false=>
   simp only [filter_cons,h0,Bool.not_false,Bool.true_or,Bool.cond_true,map_cons]
   congr 1;dsimp only;unfold flag2;dsimp only;rw [← hw.es0,h0];cases d<;>rfl
  | true=>
   cases d with
   | false=>simp only [filter_cons,h0,Bool.not_true,Bool.false_and,Bool.or_self,Bool.cond_false];rfl
   | true=>
    cases h1:beq (land w.spN o) 0 with
    | true=>simp only [filter_cons,h0,h1,Bool.not_true,Bool.and_false,Bool.or_self,Bool.cond_false];rfl
    | false=>
     simp only [filter_cons,h0,h1,Bool.not_true,Bool.not_false,Bool.true_and,Bool.false_or,Bool.cond_true,map_cons]
     congr 1;exact f2N hw h0
lemma rWf {d:Bool} {l o:ℕ} {v:List W} {m:List ℕ} (hv:∀w∈v,SpOk l w)
 (hr:v.Pairwise (λ a b=>hit (flag d l o b) (flag d l o a)=false))
 (hm:∀f∈m,∀w∈v,hit f (flag d l o w)=false):
 rUW d o v m=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih=>
  rw [pairwise_cons] at hr
  have hw:=hv w (by simp)
  have hv':∀u∈v,SpOk l u:=λ u hu=>hv u (by simp [hu])
  change Bool.rec (motive:=λ _=>Bool)
   (Bool.rec (motive:=λ _=>Bool) (rUW d o v (add (land (spW d w) o) AA :: m)) true (hits (add (land (spW d w) o) AA) m))
   (rUW d o v m) (beq (land (spW d w) o) 0)=false
  cases hu:beq (land (spW d w) o) 0 with
  | true=>exact ih hv' hr.2 (λ f hf u hu'=>hm f hf u (by simp [hu']))
  | false=>
   have ef:add (land (spW d w) o) AA=flag d l o w:=by rw [spW_eq hw];rfl
   rw [ef,hits_false (λ f hf=>by rw [htS];exact hm f hf w (by simp))]
   exact ih hv' hr.2 (λ f hf u hu'=>by
    simp only [mem_cons] at hf
    rcases hf with rfl|hf
    . rw [htS];exact hr.1 u hu'
    . exact hm f hf u (by simp [hu']))
lemma htK {f:ℕ} {m:List ℕ} (h:hits f m=true):∃e∈m,hit f e=true:=by
 induction m with
 | nil=>simp [hits] at h
 | cons e m ih=>
  change (Bool.rec (motive:=λ _=>Bool) (hits f m) true (hit f e):Bool)=true at h
  cases h1:hit f e with
  | true=>exact ⟨e,by simp,h1⟩
  | false=>rw [h1] at h;obtain ⟨x,hx,hh⟩:=ih h;exact ⟨x,by simp [hx],hh⟩
lemma iNf {xs:List ℕ} (h:iN0 xs=false):xs≠[]:=by cases xs<;>simp [iN0] at h ⊢
lemma i1f {xs:List ℕ} (h:iL1 xs=false):2≤xs.length:=by
 rcases xs with _|⟨_,_|_⟩<;>simp [iL1,iN0] at h ⊢
lemma app_eq (x y:List ℕ):app x y=x ++ y:=by
 induction x with|nil=>rfl|cons a r ih=>change a :: app r y=a :: (r ++ y);rw [ih]
def CWo (F0:W→ℕ) (col:ℕ→ℕ) (c:Cm) (A B:List W):Prop:=
 c.a=A.map F0∧c.b=B.map F0 ∧
 (∃κ:ℕ,κ≤1∧(∀u∈A,col u.s=κ)∧(∀u∈B,col u.s=1-κ)) ∧
 (B=[]→A.length=1) ∧
 (B≠[]→(∀u∈A,∃v∈B,hit (F0 u) (F0 v)=true)∧(∀v∈B,∃u∈A,hit (F0 u) (F0 v)=true))
def CLo (F0:W→ℕ) (r:List W) (col:ℕ→ℕ) (cs:List Cm):Prop:=
 ∃ws:List (List W×List W),
  List.Forall₂ (λ c p=>CWo F0 col c p.1 p.2) cs ws ∧
  (ws.flatMap (λ p=>p.1 ++ p.2)).Nodup ∧
  (∀w∈ws.flatMap (λ p=>p.1 ++ p.2),w∈r)
lemma jRs {F0:W→ℕ} {r:List W} {col:ℕ→ℕ} {w:W}
 (hwc:col w.s≤1) (hwr:∀w'∈r,hit (F0 w) (F0 w')=true -> col w.s≠col w'.s):
 ∀(cs:List Cm) (S O:List ℕ) (Q:List Cm) (A0 B0:List W) (wsC wsQ:List (List W×List W)),
 List.Forall₂ (λ c p=>CWo F0 col c p.1 p.2) cs wsC →
 List.Forall₂ (λ c p=>CWo F0 col c p.1 p.2) Q wsQ →
 S=A0.map F0→O=B0.map F0 →
 (∀u∈A0,col u.s=col w.s)→(∀u∈B0,col u.s=1-col w.s) →
 w∈A0→(B0=[]→A0=[w]) →
 (B0≠[]→(∀u∈A0,∃v∈B0,hit (F0 u) (F0 v)=true)∧(∀v∈B0,∃u∈A0,hit (F0 u) (F0 v)=true)) →
 (A0 ++ B0 ++ wsC.flatMap (λ p=>p.1 ++ p.2) ++ wsQ.flatMap (λ p=>p.1 ++ p.2)).Nodup →
 (∀u∈A0 ++ B0,u∈w :: r) →
 (∀u∈wsC.flatMap (λ p=>p.1 ++ p.2),u∈r) →
 (∀u∈wsQ.flatMap (λ p=>p.1 ++ p.2),u∈r) →
 ∃cs',CLo F0 (w :: r) col cs'∧∀k,jRN k (F0 w) cs S O Q=k cs':=by
 classical
 intro cs;induction cs with
 | nil=>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW
  refine ⟨⟨S,O⟩ :: Q,⟨(A0,B0) :: wsQ,List.Forall₂.cons ⟨hS,hO,⟨col w.s,hwc,hAc,hBc⟩,λ h=>by rw [hB0eq h];rfl,hAB⟩ hqW,?_,?_⟩,λ k=>rfl⟩
  . simpa [flatMap_cons,append_assoc] using hnd
  . intro u hu;simp only [flatMap_cons,mem_append] at hu
    rcases hu with (h|h)|h
    . exact hABr u (by simp [h])
    . exact hABr u (by simp [h])
    . exact mem_cons_of_mem _ (hQr u h)
 | cons c cs ih=>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW with
  | cons hc0 hcsW=>
   rename_i p0 wsC
   rcases p0 with ⟨Ca,Cb⟩
   obtain ⟨hca,hcb,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩:=hc0
   have hCar:∀u∈Ca,u∈r:=λ u hu=>hCr u (by simp [flatMap_cons,hu])
   have hCbr:∀u∈Cb,u∈r:=λ u hu=>hCr u (by simp [flatMap_cons,hu])
   have hA_col:hits (F0 w) c.a=true→∃(k1:ℕ),∃u0∈Ca,hit (F0 w) (F0 u0)=true:=by
    intro h;rw [hca] at h;obtain ⟨e,he,hhit⟩:=htK h
    obtain ⟨u0,hu0,rfl⟩:=mem_map.1 he
    exact ⟨col u0.s,u0,hu0,hhit⟩
   have hB_col:hits (F0 w) c.b=true→∃(k2:ℕ),∃u0∈Cb,hit (F0 w) (F0 u0)=true:=by
    intro h;rw [hcb] at h;obtain ⟨e,he,hhit⟩:=htK h
    obtain ⟨u0,hu0,rfl⟩:=mem_map.1 he
    exact ⟨col u0.s,u0,hu0,hhit⟩
   have hstep:∀k,jRN k (F0 w) (c :: cs) S O Q =
    Bool.rec (motive:=λ _=>Nat)
     (Bool.rec (motive:=λ _=>Nat) (jRN k (F0 w) cs S O (c :: Q)) (jRN k (F0 w) cs (app c.a S) (app c.b O) Q) (hits (F0 w) c.b))
     (Bool.rec (motive:=λ _=>Nat) (jRN k (F0 w) cs (app c.b S) (app c.a O) Q) 0 (hits (F0 w) c.b)) (hits (F0 w) c.a):=λ _=>rfl
   set rest:=wsC.flatMap (λ p=>p.1 ++ p.2) ++ wsQ.flatMap (λ p=>p.1 ++ p.2)
   have hnd0:(A0 ++ B0 ++ Ca ++ Cb ++ rest).Nodup:=by simpa [rest,flatMap_cons,append_assoc] using hnd
   cases h1:hits (F0 w) c.a with
   | true=>
    obtain ⟨k1,u0,hu0,hwu0⟩:=hA_col h1
    have hκne:col w.s≠κ:=by have:=hwr u0 (hCar u0 hu0) hwu0;rwa [hκa u0 hu0] at this
    cases h2:hits (F0 w) c.b with
    | true=>
     obtain ⟨k2,u1,hu1,hwu1⟩:=hB_col h2
     have:=hwr u1 (hCbr u1 hu1) hwu1;rw [hκb u1 hu1] at this;omega
    | false=>
     have hperm1:(A0 ++ B0 ++ Ca ++ Cb ++ rest).Perm ((Cb ++ A0) ++ (Ca ++ B0) ++ rest):=by
      have p1:(A0 ++ B0 ++ Ca ++ Cb).Perm ((Cb ++ A0) ++ (Ca ++ B0)):=by
       rw [List.perm_iff_count];intro x;simp [List.count_append];omega
      exact p1.append_right rest
     have hnd':((Cb ++ A0) ++ (Ca ++ B0) ++ wsC.flatMap (λ p=>p.1 ++ p.2) ++ wsQ.flatMap (λ p=>p.1 ++ p.2)).Nodup:=by
      have:=hperm1.nodup_iff.1 hnd0;simpa [rest,append_assoc] using this
     obtain ⟨cs',hok,heq⟩:=ih (app c.b S) (app c.a O) Q (Cb ++ A0) (Ca ++ B0) wsC wsQ hcsW hqW
      (by rw [app_eq,hcb,hS,map_append]) (by rw [app_eq,hca,hO,map_append])
      (λ u hu=>by simp only [mem_append] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only [mem_append] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hBc u hu)
      (by simp [hwA])
      (λ hnil=>absurd (mem_append_left B0 hu0) (by rw [hnil];simp))
      (λ _=>⟨λ u hu=>by
       simp only [mem_append] at hu
       rcases hu with hu|hu
       . obtain ⟨v,hv,hhv⟩:=(hCab (List.ne_nil_of_mem hu)).2 u hu
         exact ⟨v,by simp [hv],by rwa [htS]⟩
       . by_cases hB0:B0=[]
         . have huw:u=w:=by rw [hB0eq hB0] at hu;simpa using hu
           exact ⟨u0,by simp [hu0],huw▸hwu0⟩
         . obtain ⟨v,hv,hhv⟩:=(hAB hB0).1 u hu;exact ⟨v,by simp [hv],hhv⟩,
       λ v hv=>by
        simp only [mem_append] at hv
        rcases hv with hv|hv
        . by_cases hCb:Cb=[]
          . have hCa1:=hCb0 hCb
            rcases Ca with _|⟨x,_|_⟩
            . simp at hCa1
            . have hvx:v=x:=by simpa using hv
              have hu0x:u0=x:=by simpa using hu0
              exact ⟨w,by simp [hwA],by rw [hvx,← hu0x];exact hwu0⟩
            . simp at hCa1
          . obtain ⟨u,hu,hhu⟩:=(hCab hCb).1 v hv
            exact ⟨u,by simp [hu],by rwa [htS]⟩
        . obtain ⟨u,hu,hhu⟩:=(hAB (List.ne_nil_of_mem hv)).2 v hv
          exact ⟨u,by simp [hu],hhu⟩⟩)
      hnd'
      (λ u hu=>by simp only [mem_append] at hu;rcases hu with (h|h)|(h|h);exact mem_cons_of_mem _ (hCbr u h);exact hABr u (by simp [h]);exact mem_cons_of_mem _ (hCar u h);exact hABr u (by simp [h]))
      (λ u hu=>hCr u (by simp [flatMap_cons,hu])) hQr
     exact ⟨cs',hok,λ k=>by rw [hstep,h1,h2];exact heq k⟩
   | false=>
    cases h2:hits (F0 w) c.b with
    | true=>
     obtain ⟨k2,u0,hu0,hwu0⟩:=hB_col h2
     have hCbne:Cb≠[]:=List.ne_nil_of_mem hu0
     have hκeq:col w.s=κ:=by have:=hwr u0 (hCbr u0 hu0) hwu0;rw [hκb u0 hu0] at this;omega
     have hperm2:(A0 ++ B0 ++ Ca ++ Cb ++ rest).Perm ((Ca ++ A0) ++ (Cb ++ B0) ++ rest):=by
      have p2:(A0 ++ B0 ++ Ca ++ Cb).Perm ((Ca ++ A0) ++ (Cb ++ B0)):=by
       rw [List.perm_iff_count];intro x;simp [List.count_append];omega
      exact p2.append_right rest
     have hnd':((Ca ++ A0) ++ (Cb ++ B0) ++ wsC.flatMap (λ p=>p.1 ++ p.2) ++ wsQ.flatMap (λ p=>p.1 ++ p.2)).Nodup:=by
      have:=hperm2.nodup_iff.1 hnd0;simpa [rest,append_assoc] using this
     obtain ⟨cs',hok,heq⟩:=ih (app c.a S) (app c.b O) Q (Ca ++ A0) (Cb ++ B0) wsC wsQ hcsW hqW
      (by rw [app_eq,hca,hS,map_append]) (by rw [app_eq,hcb,hO,map_append])
      (λ u hu=>by simp only [mem_append] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only [mem_append] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hBc u hu)
      (by simp [hwA])
      (λ hnil=>absurd (mem_append_left B0 hu0) (by rw [hnil];simp))
      (λ _=>⟨λ u hu=>by
       simp only [mem_append] at hu
       rcases hu with hu|hu
       . obtain ⟨v,hv,hhv⟩:=(hCab hCbne).1 u hu;exact ⟨v,by simp [hv],hhv⟩
       . by_cases hB0:B0=[]
         . have huw:u=w:=by rw [hB0eq hB0] at hu;simpa using hu
           exact ⟨u0,by simp [hu0],huw▸hwu0⟩
         . obtain ⟨v,hv,hhv⟩:=(hAB hB0).1 u hu;exact ⟨v,by simp [hv],hhv⟩,
       λ v hv=>by
        simp only [mem_append] at hv
        rcases hv with hv|hv
        . obtain ⟨u,hu,hhu⟩:=(hCab hCbne).2 v hv;exact ⟨u,by simp [hu],hhu⟩
        . obtain ⟨u,hu,hhu⟩:=(hAB (List.ne_nil_of_mem hv)).2 v hv;exact ⟨u,by simp [hu],hhu⟩⟩)
      hnd'
      (λ u hu=>by simp only [mem_append] at hu;rcases hu with (h|h)|(h|h);exact mem_cons_of_mem _ (hCar u h);exact hABr u (by simp [h]);exact mem_cons_of_mem _ (hCbr u h);exact hABr u (by simp [h]))
      (λ u hu=>hCr u (by simp [flatMap_cons,hu])) hQr
     exact ⟨cs',hok,λ k=>by rw [hstep,h1,h2];exact heq k⟩
    | false=>
     have hperm3:(A0 ++ B0 ++ Ca ++ Cb ++ rest).Perm (A0 ++ B0 ++ wsC.flatMap (λ p=>p.1 ++ p.2) ++ (Ca ++ Cb) ++ wsQ.flatMap (λ p=>p.1 ++ p.2)):=by
      rw [List.perm_iff_count];intro x;simp [rest,List.count_append];omega
     have hnd':(A0 ++ B0 ++ wsC.flatMap (λ p=>p.1 ++ p.2) ++ ((Ca,Cb) :: wsQ).flatMap (λ p=>p.1 ++ p.2)).Nodup:=by
      have:=hperm3.nodup_iff.1 hnd0;simpa [flatMap_cons,append_assoc] using this
     obtain ⟨cs',hok,heq⟩:=ih S O (c :: Q) A0 B0 wsC ((Ca,Cb) :: wsQ) hcsW
      (List.Forall₂.cons ⟨hca,hcb,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩ hqW)
      hS hO hAc hBc hwA hB0eq hAB hnd' hABr
      (λ u hu=>hCr u (by simp [flatMap_cons,hu]))
      (λ u hu=>by simp only [flatMap_cons,mem_append] at hu;rcases hu with (h|h)|h;exact hCar u h;exact hCbr u h;exact hQr u h)
     exact ⟨cs',hok,λ k=>by rw [hstep,h1,h2];exact heq k⟩
lemma bRs {F0:W→ℕ} {col:ℕ→ℕ}:∀(v r:List W) (cs:List Cm),
 (∀w∈v,col w.s≤1)→CLo F0 r col cs →
 (v ++ r).Nodup →
 (∀w∈v,∀w'∈r,hit (F0 w) (F0 w')=true -> col w.s≠col w'.s) →
 v.Pairwise (λ a b=>hit (F0 b) (F0 a)=true -> col b.s≠col a.s) →
 ∃cs',CLo F0 (v ++ r) col cs'∧bRN (v.map F0) cs=(bif sNG cs' false then 1 else 2):=by
 intro v;induction v with
 | nil=>intro r cs _ hok _ _ _;exact ⟨cs,hok,by simp only [map_nil,bRN];cases sNG cs false<;>rfl⟩
 | cons w v ih=>
  intro r cs h1 hok hnd h3 h4
  rw [pairwise_cons] at h4
  obtain ⟨ws,hcw,hwsnd,hwsr⟩:=hok
  have hnd_vr:w∉v∧w∉r∧(v ++ r).Nodup:=by
   have h1':=nodup_cons.1 hnd
   exact ⟨λ hv=>h1'.1 (mem_append_left r hv),λ hr=>h1'.1 (List.mem_append_right v hr),h1'.2⟩
  have hw_not_ws:w∉ws.flatMap (λ p:List W×List W=>p.1 ++ p.2):=λ h=>hnd_vr.2.1 (hwsr w h)
  have hnd_j:([w] ++ [] ++ ws.flatMap (λ p:List W×List W=>p.1 ++ p.2) ++ ([]:List (List W×List W)).flatMap (λ p:List W×List W=>p.1 ++ p.2)).Nodup:=by
   simpa using nodup_cons.2 ⟨hw_not_ws,hwsnd⟩
  obtain ⟨cs1,hok1,heq1⟩:=jRs (F0:=F0) (r:=r) (col:=col) (w:=w) (h1 w (by simp)) (h3 w (by simp))
   cs [F0 w] [] [] [w] [] ws [] hcw List.Forall₂.nil rfl rfl
   (by simp) (by simp) (by simp) (λ _=>rfl) (by simp) hnd_j (by simp) hwsr (by simp)
  have hnd2:(v ++ (w :: r)).Nodup:=(List.perm_middle (l₁:=v) (l₂:=r) (a:=w)).symm.nodup_iff.1 hnd
  obtain ⟨cs2,hok2,heq2⟩:=ih (w :: r) cs1 (λ x hx=>h1 x (by simp [hx])) hok1 hnd2
   (λ x hx w' hw'=>by
    simp only [mem_cons] at hw';rcases hw' with rfl|hw'
    . exact h4.1 x hx
    . exact h3 x (by simp [hx]) w' hw') h4.2
  obtain ⟨ws2,hcw2,hndws2,hmem2⟩:=hok2
  refine ⟨cs2,⟨ws2,hcw2,hndws2,λ u hu=>by
   have:=hmem2 u hu;simp only [mem_append,mem_cons] at this ⊢
   rcases this with h|rfl|h;exact Or.inl (Or.inr h);exact Or.inl (Or.inl rfl);exact Or.inr h⟩,?_⟩
  change jRN (bRN (v.map F0)) (F0 w) cs [F0 w] [] []=_
  rw [heq1,heq2]
lemma sCEa {F0:W→ℕ} {col:ℕ→ℕ} {c:Cm} {A B:List W}
 (hok:CWo F0 col c A B) (hB:B≠[]) (wa:W) (hnot:wa∉A ++ B):
 ∃p q:W,p∈A ++ B∧q∈A ++ B∧p≠q∧p≠wa∧q≠wa∧hit (F0 p) (F0 q)=true:=by
 obtain ⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=hok
 obtain ⟨y,hy⟩:=List.exists_mem_of_ne_nil B hB
 obtain ⟨x,hx,hxy⟩:=(hAB hB).2 y hy
 have hne:x≠y:=λ e=>by have h1:=hκa x hx;have h2:=hκb y hy;rw [e] at h1;omega
 exact ⟨x,y,by simp [hx],by simp [hy],hne,λ e=>hnot (by simp [e▸hx]),λ e=>hnot (by simp [e▸hy]),hxy⟩
lemma sCE2 {F0:W→ℕ} {col:ℕ→ℕ} {c:Cm} {A B:List W}
 (hok:CWo F0 col c A B) (hnd:(A ++ B).Nodup) (hA2:2≤A.length) (hB2:2≤B.length) (wa:W):
 ∃p q:W,p∈A ++ B∧q∈A ++ B∧p≠q∧p≠wa∧q≠wa∧hit (F0 p) (F0 q)=true:=by
 obtain ⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=hok
 have hBne:B≠[]:=by intro e;rw [e] at hB2;simp at hB2
 have hndA:A.Nodup:=(List.nodup_append.1 hnd).1
 have hndB:B.Nodup:=(List.nodup_append.1 hnd).2.1
 have hdisj:∀x∈A,x∉B:=λ x hx hB=>(List.nodup_append.1 hnd).2.2 x hx x hB rfl
 by_cases hwa:wa∈A
 . rcases A with _|⟨x1,_|⟨x2,At⟩⟩
   . simp at hA2
   . simp at hA2
   . have h12:x1≠x2:=λ e=>(nodup_cons.1 hndA).1 (by simp [e])
     obtain ⟨x,hx,hxw⟩:∃x∈x1 :: x2 :: At,x≠wa:=by
      by_cases h:x1=wa;exact ⟨x2,by simp,λ e=>h12 (h.trans e.symm)⟩;exact ⟨x1,by simp,h⟩
     obtain ⟨y,hy,hxy⟩:=(hAB hBne).1 x hx
     exact ⟨x,y,mem_append_left _ hx,List.mem_append_right _ hy,λ e=>hdisj x hx (e▸hy),hxw,λ e=>hdisj wa hwa (e▸hy),hxy⟩
 . rcases B with _|⟨y1,_|⟨y2,Bt⟩⟩
   . simp at hB2
   . simp at hB2
   . have h12:y1≠y2:=λ e=>(nodup_cons.1 hndB).1 (by simp [e])
     obtain ⟨y,hy,hyw⟩:∃y∈y1 :: y2 :: Bt,y≠wa:=by
      by_cases h:y1=wa;exact ⟨y2,by simp,λ e=>h12 (h.trans e.symm)⟩;exact ⟨y1,by simp,h⟩
     obtain ⟨x,hx,hxy⟩:=(hAB hBne).2 y hy
     exact ⟨x,y,mem_append_left _ hx,List.mem_append_right _ hy,λ e=>hdisj x hx (e▸hy),λ e=>hwa (e▸hx),hyw,hxy⟩
lemma sNGf {F0:W→ℕ} {r:List W} {col:ℕ→ℕ}:
 ∀(cs:List Cm) (ws:List (List W×List W)) (s:Bool) (wa:W),
 List.Forall₂ (λ c p=>CWo F0 col c p.1 p.2) cs ws →
 (ws.flatMap (λ p=>p.1 ++ p.2)).Nodup →
 (∀w∈ws.flatMap (λ p=>p.1 ++ p.2),w∈r) →
 (s=true→∃c0 A0 B0,CWo F0 col c0 A0 B0∧B0≠[]∧(∀u∈A0 ++ B0,u∈r)∧(∀u∈A0 ++ B0,u∉ws.flatMap (λ p=>p.1 ++ p.2))) →
 sNG cs s=false →
 ∃p q:W,p∈r∧q∈r∧p≠q∧p≠wa∧q≠wa∧hit (F0 p) (F0 q)=true:=by
 intro cs;induction cs with
 | nil=>intro _ s _ _ _ _ _ h;simp [sNG] at h
 | cons c cs ih=>
  intro ws s wa hcw hnd hr hs hst
  cases hcw with
  | cons hc0 hcsW=>
   rename_i p ws
   rcases p with ⟨A,B⟩
   rw [flatMap_cons] at hnd
   have hnd_sp:=List.nodup_append.1 hnd
   have hABr:∀u∈A ++ B,u∈r:=λ u hu=>hr u (by rw [flatMap_cons];exact mem_append_left _ hu)
   have hwsr:∀u∈ws.flatMap (λ p=>p.1 ++ p.2),u∈r:=λ u hu=>hr u (by rw [flatMap_cons];exact List.mem_append_right _ hu)
   have hdisjAB:∀u∈A ++ B,u∉ws.flatMap (λ p=>p.1 ++ p.2):=
    λ u hu hmem=>hnd_sp.2.2 u hu u hmem rfl
   change (Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (sNG cs true) (iL1 c.b)) (sNG cs true) (iL1 c.a))
     false s)
    (sNG cs s) (iN0 c.b):Bool)=false at hst
   cases hnil:iN0 c.b with
   | true=>
    rw [hnil] at hst
    exact ih ws s wa hcsW hnd_sp.2.1 hwsr (λ hs1=>by
     obtain ⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs hs1
     exact ⟨c0,A0,B0,h1,h2,h3,λ u hu hmem=>h4 u hu (by rw [flatMap_cons];exact List.mem_append_right _ hmem)⟩) hst
   | false=>
    have hBne:B≠[]:=by intro e;have:=iNf hnil;rw [hc0.2.1,e] at this;exact this rfl
    rw [hnil] at hst
    cases s with
    | true=>
     obtain ⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs rfl
     by_cases hwa0:wa∈A0 ++ B0
     . have hwa1:wa∉A ++ B:=λ h=>h4 wa hwa0 (by rw [flatMap_cons];exact mem_append_left _ h)
       obtain ⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=sCEa hc0 hBne wa hwa1
       exact ⟨p,q,hABr p hp,hABr q hq,hpq,hpw,hqw,hh⟩
     . obtain ⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=sCEa h1 h2 wa hwa0
       exact ⟨p,q,h3 p hp,h3 q hq,hpq,hpw,hqw,hh⟩
    | false=>
     dsimp only at hst
     cases ha1:iL1 c.a with
     | true=>
      rw [ha1] at hst
      exact ih ws true wa hcsW hnd_sp.2.1 hwsr (λ _=>⟨c,A,B,hc0,hBne,hABr,hdisjAB⟩) hst
     | false=>
      rw [ha1] at hst;dsimp only at hst
      cases hb1:iL1 c.b with
      | true=>
       rw [hb1] at hst
       exact ih ws true wa hcsW hnd_sp.2.1 hwsr (λ _=>⟨c,A,B,hc0,hBne,hABr,hdisjAB⟩) hst
      | false=>
       have hA2:2≤A.length:=by have:=i1f ha1;rw [hc0.1,length_map] at this;exact this
       have hB2:2≤B.length:=by have:=i1f hb1;rw [hc0.2.1,length_map] at this;exact this
       obtain ⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=sCE2 hc0 hnd_sp.1 hA2 hB2 wa
       exact ⟨p,q,hABr p hp,hABr q hq,hpq,hpw,hqw,hh⟩
lemma oFe (u s':ℕ):oaF u s'=beq (Nat.xor (land u s') u) 0:=by
 unfold oaF;rw [bR]
 cases hu:beq u 0 with
 | true=>have e:=eq_of_beq_eq_true hu;subst e;simp [nl,nx]
 | false=>
  simp only [Bool.cond_false]
  cases h:beq (land u s') u with
  | true=>
   have e:u&&&s'=u:=eq_of_beq_eq_true h
   symm;change beq ((u&&&s')^^^u) 0=true;rw [e,Nat.xor_self];rfl
  | false=>
   symm;apply eq_false_iff.2;intro h0
   have e0:(u&&&s')^^^u=0:=eq_of_beq_eq_true h0
   have eq1:u&&&s'=u:=by
    apply eq_of_testBit_eq;intro i
    have:=congrArg (λ n=>n.testBit i) e0
    simp only [testBit_xor,Nat.zero_testBit] at this
    cases h1:(u&&&s').testBit i<;>cases h2:u.testBit i<;>simp_all
   rw [show land u s'=u from eq1,beq_refl] at h;simp at h
lemma oTe (u q':ℕ):oaT u q'=beq (land u q') 0:=by
 unfold oaT;rw [bR]
 cases hu:beq u 0 with
 | true=>have e:=eq_of_beq_eq_true hu;subst e;simp [nl]
 | false=>rfl
def mF (n e:ℕ):(W→W→Bool→Bool→ℕ→ℕ→ℕ→ℕ→ℕ→Bool)→W→W→Bool→Bool→ℕ→ℕ→ℕ→ℕ→ℕ→Bool:=
 bif ble n e then (bif ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (f:ℕ→List W→Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (hv:∀w∈v,SpOk l w) (go:(X→X→Bool)→List X→Bool):
 node f d l m g e n z v go=go (pair (mF n e (mid f m g e (pred n) z v))) (v.map (mkx d l (wst d l v))):=by
 rw [← mkX_eq hv];unfold node mF
 cases ble n e<;>cases ble (Nat.succ n) e<;>rfl
lemma mFf {n e:ℕ} {h:W→W→Bool→Bool→ℕ→ℕ→ℕ→ℕ→ℕ→Bool} {a c:W} {da dc:Bool} {s p q x y:ℕ}
 (hf:mF n e h a c da dc s p q x y=false) (h0:¬ n≤e -> da=true∧dc=true) (h1:¬ n+1≤e -> da=true∨dc=true):
 h a c da dc s p q x y=false:=by
 unfold mF at hf
 cases b1:ble n e with
 | false=>
  have:=h0 (λ h=>by rw [ble_eq_true_of_le h] at b1;simp at b1)
  rw [b1,this.1,this.2] at hf;rw [this.1,this.2];exact hf
 | true=>
  cases b2:ble (Nat.succ n) e with
  | false=>
   have:=h1 (λ h=>by rw [ble_eq_true_of_le h] at b2;simp at b2)
   rw [b1,b2] at hf
   rcases this with rfl|rfl
   . exact hf
   . cases da<;>exact hf
  | true=>rw [b1,b2] at hf;exact hf
def dfc (d d':Bool) (l o:ℕ) (a c:W):ℕ:=bif d' then land (land (sp d l a.s) o) (shiftRight c.s NN)
 else Nat.xor (land (land (sp d l a.s) o) c.s) (land (sp d l a.s) o)
lemma lsp {d:Bool} {l o:ℕ} {a c:W} (hc:SpOk l c):
 land (land (sp d l a.s) o) c.p=land (land (sp d l a.s) o) c.s:=by
 rw [hc.ep];apply eq_of_testBit_eq;intro i
 simp only [nl,spB,testBit_and];cases l.testBit i<;>simp
lemma lsq {d:Bool} {l o:ℕ} {a c:W} (hc:SpOk l c):
 land (land (sp d l a.s) o) c.q=land (land (sp d l a.s) o) (shiftRight c.s NN):=by
 rw [hc.eq];apply eq_of_testBit_eq;intro i
 simp only [nl,nsr,spB,testBit_and];cases l.testBit i<;>simp
lemma oFp {d:Bool} {l o:ℕ} {a c:W} (hc:SpOk l c):
 oaF (land (sp d l a.s) o) c.p=oaF (land (sp d l a.s) o) c.s:=by
 unfold oaF;rw [lsp hc]
lemma oTq {d:Bool} {l o:ℕ} {a c:W} (hc:SpOk l c):
 oaT (land (sp d l a.s) o) c.q=oaT (land (sp d l a.s) o) (shiftRight c.s NN):=by
 unfold oaT;rw [lsq hc]
lemma pF0 {h:W→W→Bool→Bool→ℕ→ℕ→ℕ→ℕ→ℕ→Bool} {d:Bool} {l o:ℕ} {a c:W}
 (ha:SpOk l a) (hc:SpOk l c)
 (hp:pair h (mkx d l o a) (mkx d l o c)=false) (d':Bool):
 h a c (beq (dfc d d' l o a c) 0) (beq (dfc d d' l o c a) 0) (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b=false:=by
 simp only [pair,mkx,bR] at hp
 rw [cond_eq_ite] at hp
 split_ifs at hp with h1
 . cases d'
   . rw [Bool.not_eq_true,oFp hc,oFp ha,oFe,oFe] at h1;exact h1
   . rw [oTq hc,oTq ha,oTe,oTe] at hp;exact hp
lemma mRf {nr:ℕ} {f:ℕ→List W→Bool} {m g e n z:ℕ} {v r0:List W} {a c:W} {da dc:Bool} {d':Bool}
 (h:mR_ nr f m g e n z v a c da dc (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b=false)
 (ho0:(opW d' a c).s≠0) (ho1:(opW d' a c).s≠m)
 (hgb:beq (land (z+(a.c&&&c.c)-(opW d' a c).c-(bif da then 0 else a.c)-(bif dc then 0 else c.c)) g) g=true)
 (hins:∀h',ins (oWR nr d' a c) v h'=h' r0):
 kids f g e n (z+(a.c&&&c.c)-(opW d' a c).c) a.c c.c a.s c.s da dc r0=false:=by
 have hb0:beq (opW d' a c).s 0=false:=eq_false_iff.2 λ h0=>ho0 (eq_of_beq_eq_true h0)
 have hb1:beq (opW d' a c).s m=false:=eq_false_iff.2 λ h1=>ho1 (eq_of_beq_eq_true h1)
 have heq:(⟨(opW d' a c).s,(opW d' a c).a,(opW d' a c).b,(opW d' a c).c,nr,(opW d' a c).p,(opW d' a c).q,Nat.xor (opW d' a c).p (land (opW d' a c).p (opW d' a c).q),Nat.xor (opW d' a c).q (land (opW d' a c).p (opW d' a c).q)⟩:W)=oWR nr d' a c:=by
  cases d'<;>rfl
 have hoc:lor (opW d' a c).a (opW d' a c).b=(opW d' a c).c:=by cases d'<;>rfl
 have hzb:(Bool.rec (motive:=λ _=>Nat) (Bool.rec (motive:=λ _=>Nat) (Nat.sub (Nat.sub (Nat.sub (add z (land a.c c.c)) (opW d' a c).c) a.c) c.c) (Nat.sub (Nat.sub (add z (land a.c c.c)) (opW d' a c).c) a.c) dc) (Bool.rec (motive:=λ _=>Nat) (Nat.sub (Nat.sub (add z (land a.c c.c)) (opW d' a c).c) c.c) (Nat.sub (add z (land a.c c.c)) (opW d' a c).c) dc) da) =
  z+(a.c&&&c.c)-(opW d' a c).c-(bif da then 0 else a.c)-(bif dc then 0 else c.c):=by
  cases da<;>cases dc<;>simp
 unfold mR_ at h;simp only [hoc,hzb,bR] at h
 have hgb':beq (land (z+(a.c&&&c.c)-(opW d' a c).c-(bif da then 0 else a.c)-(bif dc then 0 else c.c)) g) g=true:=hgb
 rw [hgb'] at h;simp only [Bool.cond_true,hb0,hb1,Bool.cond_false] at h
 rw [heq,hins] at h;exact h
lemma mF0 {f:ℕ→List W→Bool} {m g e n z:ℕ} {v r0:List W} {a c:W} {da dc:Bool} {d':Bool}
 (h:mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b=false)
 (ho0:(opW d' a c).s≠0) (ho1:(opW d' a c).s≠m)
 (hgb:beq (land (z+(a.c&&&c.c)-(opW d' a c).c-(bif da then 0 else a.c)-(bif dc then 0 else c.c)) g) g=true)
 (hins:∀h',ins (opW d' a c) v h'=h' r0):
 kids f g e n (z+(a.c&&&c.c)-(opW d' a c).c) a.c c.c a.s c.s da dc r0=false:=
 mRf h ho0 ho1 hgb hins
lemma kF0 {f:ℕ→List W→Bool} {g e n z x y a c:ℕ} {oa oc:Bool} {r0:List W}
 (h:kids f g e n z x y a c oa oc r0=false):
 (oa=true -> oc=true -> rm a c r0 (f z)=false) ∧
 (oc=true -> n+1≤e→beq (land (z-x) g) g=true -> rm1 c r0 (f (z-x))=false) ∧
 (oa=true -> n+1≤e -> chd f g (rm1 a r0) (z-y)=false) ∧
 (n+2≤e→beq (land (z-x) g) g=true -> chd f g (λ h=>h r0) (z-x-y)=false):=by
 simp only [kids,bR] at h
 have b1:n+1≤e→ble (Nat.succ n) e=true:=λ h=>ble_eq_true_of_le h
 have b2:n+2≤e→ble (Nat.succ (Nat.succ n)) e=true:=λ h=>ble_eq_true_of_le h
 refine ⟨?_,?_,?_,?_⟩
 . intro h1 h2;subst h1 h2
   revert h;simp only [Bool.cond_true];cases rm a c r0 (f z)<;>simp
 . intro h1 h2 hg;subst h1;rw [b1 h2] at h
   have hg':beq (land (Nat.sub z x) g) g=true:=hg
   rw [hg'] at h;revert h;simp only [Bool.cond_true]
   cases rm1 c r0 (f (Nat.sub z x))<;>simp
 . intro h1 h2;subst h1;rw [b1 h2] at h
   cases hg':beq (land (Nat.sub z x) g) g<;>rw [hg'] at h<;>revert h<;>simp only [Bool.cond_true,Bool.cond_false]
   . cases chd f g (rm1 a r0) (Nat.sub z y)<;>simp
   . cases chd f g (rm1 a r0) (Nat.sub z y)<;>simp
 . intro h2 hg;rw [b1 (by omega),b2 h2] at h
   have hg':beq (land (Nat.sub z x) g) g=true:=hg
   rw [hg'] at h;revert h;simp only [Bool.cond_true]
   cases chd f g (λ h=>h r0) (Nat.sub (Nat.sub z x) y)<;>simp
lemma Live.rel {R':ℕ→ℕ} {m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S) (hR:∀d a b,Al R d a b→Al R' d a b):Live R' m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab hal _ ih=>exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R':ℕ→ℕ} {a b:ℕ} {d:Bool} {S S':Finset ℕ} (h:Bi R d a b S S') (hR:∀d a b,Al R d a b→Al R' d a b):Bi R' d a b S S':=by
 obtain ⟨hab,U,e1,e2,hal⟩:=h;exact ⟨hab,U,e1,e2,hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rOk {bs:Bool} {t k k' z:ℕ} {r:List W} {S:Finset ℕ} (hr:StOk bs P T l k t z r S) (hm:Min R m T k' t S) (hk:k'≤k)
 (hn:r.length+t=k+1):rUW (pos' t) (wst (pos' t) l r) r []=false:=by
 cases hrect:rUW (pos' t) (wst (pos' t) l r) r [] with
 | false=>rfl
 | true=>
  exfalso
  have hs:=hm.size
  have hcard:=hr.rep.card
  have hpos:0 < S.card:=hm.1.pos
  have htight:S.card+t=k'+1:=by omega
  rw [rWf hr.spok] at hrect;· simp at hrect
  . have hnd:r.Pairwise (λ a b=>a.s≠b.s):=pairwise_map.1 hr.rep.1
    refine hnd.imp_of_mem λ {a b} ha hb' hab=>?_
    by_contra hhit
    rw [Bool.not_eq_false] at hhit
    obtain ⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hSp hhit
    have hu:∀w,∀i,(land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i=true→AA.testBit i=true:=by
     intro w i hi
     simp only [nl,testBit_and,spB,and_eq_true] at hi
     exact (X.lg i hi.1.1).2
    obtain ⟨i2,b1,b2,b3⟩:=flS segX_ok (hu b.s) hs1 x1
    obtain ⟨i1,a1,a2,a3⟩:=flS segX_ok (hu a.s) hs1 x2
    obtain ⟨j2,d1,d2,d3⟩:=flS segY_ok (hu b.s) hs2 y1
    obtain ⟨j1,c1,c2,c3⟩:=flS segY_ok (hu a.s) hs2 y2
    obtain ⟨l1,u1⟩:=uq_of hr.rep ha a3
    obtain ⟨l2,u2⟩:=uq_of hr.rep hb' b3
    obtain ⟨l3,u3⟩:=uq_of hr.rep ha c3
    obtain ⟨l4,u4⟩:=uq_of hr.rep hb' d3
    have g1:∀w∈S,w.testBit i1=w.testBit i2:=by
     intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
     exact (hr.good w' hw').1 _ _ ⟨s,hs1,a1,a2,b1,b2⟩ l1 l2
    have g2:∀w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):=by
     intro w hw;obtain ⟨w',hw',rfl⟩:=hr.rep.mem.1 hw
     exact (hr.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
    have ma:=hr.rep.mem.2 ⟨a,ha,rfl⟩
    have mb:=hr.rep.mem.2 ⟨b,hb',rfl⟩
    rcases Nat.eq_zero_or_pos t with rfl|htp
    . have hd':pos' 0=false:=by simp [pos']
      rw [hd'] at u1 u2 u3 u4
      exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
       ma mb hab g1 g2 u1 u2 u3 u4
    . have hd':pos' t=true:=by simp [pos',htp]
      rw [hd'] at u1 u2 u3 u4
      exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
       ma mb hab g1 g2 u1 u2 u3 u4
  . simp
lemma hHt {bs:Bool} {k t z:ℕ} {r:List W} {S:Finset ℕ} {d:Bool} (hr:StOk bs P T l k t z r S) {a b:W} (ha:a∈r) (hb:b∈r)
 (h:hit (flag2 d l (wst d l r) a) (flag2 d l (wst d l r) b)=true):Ht NN m T d S a.s b.s:=by
 obtain ⟨ua,pa,efa,hua⟩:=f2p hr.rep ha
 obtain ⟨ub,pb,efb,hub⟩:=f2p hr.rep hb
 rw [efa,efb] at h
 obtain ⟨⟨s,hs1,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=hSp h
 have hAa:∀i,ua.testBit i=true→AA.testBit i=true:=λ i hi=>(X.lg i (hua i hi).1).2
 have hAb:∀i,ub.testBit i=true→AA.testBit i=true:=λ i hi=>(X.lg i (hub i hi).1).2
 obtain ⟨i1,a1,a2,a3⟩:=flS segX_ok hAa hs1 x1
 obtain ⟨i2,b1,b2,b3⟩:=flS segX_ok hAb hs1 x2
 obtain ⟨j1,c1,c2,c3⟩:=flS segY_ok hAa hs2 y1
 obtain ⟨j2,d1,d2,d3⟩:=flS segY_ok hAb hs2 y2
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
lemma anyE_false:∀{m:List ℕ},m.Pairwise (λ p q=>hit p q=false) -> anyE m=false:=by
 intro m
 induction m with
 | nil=>intro _;rfl
 | cons f t ih=>
  intro h
  rw [pairwise_cons] at h
  change (Bool.rec (motive:=λ _=>Bool) (anyE t) true (hits f t):Bool)=false
  rw [bR,hits_false h.1,ih h.2];rfl
lemma fhit_eq (F:W→ℕ) (f:ℕ) (t:List W):fhit f (t.map F)=(t.filter (λ q=>hit f (F q))).map F:=by
 induction t with
 | nil=>rfl
 | cons x t ih=>
  change (Bool.rec (motive:=λ _=>List ℕ) (fhit f (t.map F)) (F x :: fhit f (t.map F)) (hit f (F x)):List ℕ)=_
  rw [filter_cons]
  cases hit f (F x)<;>simp [ih]
lemma anyE_col {F:W→ℕ} {col:ℕ→ℕ} {v:List W} (hc:∀w∈v,col w.s≤0)
 (hp:v.Pairwise (λ a b=>hit (F a) (F b)=true -> col a.s≠col b.s)):anyE (v.map F)=false:=by
 refine anyE_false ?_
 rw [pairwise_map]
 refine hp.imp_of_mem λ {a b} ha hb h=>?_
 cases hh:hit (F a) (F b)
 . rfl
 . exfalso;have:=h hh;have:=hc a ha;have:=hc b hb;omega
lemma cSp {f_rec g:List ℕ→Bool} {c:ℕ}
 (hf0:f_rec []=false)
 (hfc:∀a t,f_rec (a :: t)=false∨f_rec (a :: t)=Bool.rec (motive:=λ _=>Bool) (f_rec t) true (g (fhit a t)))
 (hg:∀{F:W→ℕ} {col:ℕ→ℕ} {v:List W},(∀w∈v,col w.s≤c) →
  v.Pairwise (λ a b=>hit (F a) (F b)=true -> col a.s≠col b.s) -> g (v.map F)=false)
 {F:W→ℕ} {col:ℕ→ℕ}:∀{v:List W},(∀w∈v,col w.s≤c+1) →
 v.Pairwise (λ a b=>hit (F a) (F b)=true -> col a.s≠col b.s) →
 f_rec (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact hf0
 | cons w t ih=>
  intro hc hp
  rw [pairwise_cons] at hp
  rcases hfc (F w) (t.map F) with h0|h1
  . exact h0
  . rw [map_cons,h1,bR,fhit_eq]
    have hsub:g ((t.filter (λ q=>hit (F w) (F q))).map F)=false:=by
     let col':ℕ→ℕ:=λ x=>if col x < col w.s then col x else col x-1
     refine hg (col:=col') ?_ ?_
     . intro u hu;rw [mem_filter] at hu
       have h0:=hc w (by simp);have h1:=hc u (by simp [hu.1]);have h2:=hp.1 u hu.1 hu.2
       dsimp only [col'];split_ifs<;>omega
     . refine (hp.2.sublist filter_sublist).imp_of_mem λ {a b} ha hb hab hh=>?_
       rw [mem_filter] at ha hb
       have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh
       dsimp only [col'];split_ifs<;>omega
    rw [hsub,Bool.cond_false]
    exact ih (λ u hu=>hc u (by simp [hu])) hp.2
lemma clq3_col {F:W→ℕ} {col:ℕ→ℕ} {v:List W} (hc:∀w∈v,col w.s≤1)
 (hp:v.Pairwise (λ a b=>hit (F a) (F b)=true -> col a.s≠col b.s)):clq3 (v.map F)=false:=
 cSp (c:=0) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>anyE_col h1 h2) hc hp
lemma clq4_col {F:W→ℕ} {col:ℕ→ℕ} {v:List W} (hc:∀w∈v,col w.s≤2)
 (hp:v.Pairwise (λ a b=>hit (F a) (F b)=true -> col a.s≠col b.s)):clq4 (v.map F)=false:=
 cSp (c:=1) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>clq3_col h1 h2) hc hp
lemma clq5_col {F:W→ℕ} {col:ℕ→ℕ} {v:List W} (hc:∀w∈v,col w.s≤3)
 (hp:v.Pairwise (λ a b=>hit (F a) (F b)=true -> col a.s≠col b.s)):clq5 (v.map F)=false:=
 cSp (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩<;>[left;left;left;left;right]<;>rfl) (λ h1 h2=>clq4_col h1 h2) hc hp
lemma clq6_col {F:W→ℕ} {col:ℕ→ℕ} {v:List W} (hc:∀w∈v,col w.s≤4)
 (hp:v.Pairwise (λ a b=>hit (F a) (F b)=true -> col a.s≠col b.s)):clq6 (v.map F)=false:=
 cSp (c:=3) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩⟩<;>[left;left;left;left;left;right]<;>rfl) (λ h1 h2=>clq5_col h1 h2) hc hp
def NK (R:ℕ→ℕ) (m T k' t:ℕ) (S:Finset ℕ):Prop:=
 (∀d a b S1 k0,k'=k0+1→Bi R d a b S S1→Live R m T k0 t S1→S1.card < S.card) ∧
 ∀a S1 k0 t0,k'=k0+1 -> t=t0+1→Un m a S S1→Live R m T k0 t0 S1→S1.card≤S.card
lemma Rep.nodup {v:List W} {S:Finset ℕ} (h:Rep v S):v.Nodup:=List.Nodup.of_map _ h.1
lemma nka {R:ℕ→ℕ} {m T k' t:ℕ} {S:Finset ℕ} (hm:Min R m T k' t S)
 (hx:k'≤S.card+t)
 (av:∀a:ℕ,a∈S→∃p q:ℕ,p∈S∧q∈S∧p≠q∧p≠a∧q≠a∧Ht NN m T (pos' t) S p q):NK R m T k' t S:=by
 have he:∀t',pos' t=true∨t=t' -> pos' t=true∨t'=0:=by
  intro t' h;rcases h with h|h;exact Or.inl h;subst h
  rcases Nat.eq_zero_or_pos t with h|h;exact Or.inr h;exact Or.inl (by simp [pos',h])
 have kb:∀d a b S1 k0,k'=k0+1→Bi R d a b S S1→Live R m T k0 t S1→∀U,S=insert a (insert b U)→S1=insert (op d a b) U -> a∈U -> b∉U→False:=by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
  have hab:=hb.1
  have hfS:op d a b∉insert a (insert b U):=λ h=>hb.fresh hl hm.2 (sC _ _ (by simpa using h))
  have hf:op d a b∉U:=λ h=>hfS (by simp [h])
  have eS:insert a (insert b U)=insert b U:=insert_eq_of_mem (by simp [ha])
  obtain ⟨x,f,h1,h2,h3⟩:=chrom (N:=NN) (e:=pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
  rw [card_insert_of_notMem hf] at h1
  rw [eS,card_insert_of_notMem hbU] at hx
  obtain ⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=av a (by simp)
  have:=ht_bi hab (Or.inr rfl) hl hp hq (λ e=>absurd e hpa) (λ _=>hbU) (λ e=>absurd e hqa) (λ _=>hbU) hh
  have m1:=phm (g:=op d a b) hp;have m2:=phm (g:=op d a b) hq
  have hne:(if p=a∨p=b then op d a b else p)≠(if q=a∨q=b then op d a b else q):=by
   simp only [hpa,hqa,false_or]
   have h1':p=b∨p∈U:=by simp at hp;tauto
   have h2':q=b∨q∈U:=by simp at hq;tauto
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
   have hcS1:S1.card=U.card+1:=by rw [e2,card_insert_of_notMem hf]
   by_cases ha:a∈U
   . by_cases hbU:b∈U
     . have:S=U:=by rw [e1,insert_eq_of_mem hbU,insert_eq_of_mem ha]
       rw [this] at hx;omega
     . exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
   . by_cases hbU:b∈U
     . exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1,insert_comm]) (by rw [e2,opC]) hbU ha
     . have:S.card=U.card+2:=by rw [e1,card_insert_of_notMem (by simp [hab,ha]),card_insert_of_notMem hbU]
       omega
 . rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc
   obtain ⟨U,rfl,rfl⟩:=id hu
   have hf:a^^^m∉U:=λ h=>hu.fresh hl hm.2 (sC _ _ (by simp [h]))
   have ha:a∈U:=by by_contra ha;rw [card_insert_of_notMem hf,card_insert_of_notMem ha] at hc;omega
   have eS:insert a U=U:=insert_eq_of_mem ha
   obtain ⟨x,f,h1,h2,h3⟩:=chrom (N:=NN) (e:=true) hl (hu.min hl hm.2).2 (Or.inl rfl)
   rw [card_insert_of_notMem hf] at h1;rw [eS] at hx
   obtain ⟨p,q,hp,hq,hpq,hpa,hqa,hh⟩:=av a (by simp)
   have hpos:pos' (t0+1)=true:=by simp [pos']
   rw [hpos] at hh
   have:=ht_un hp hq (λ e=>absurd e hpa) (λ e=>absurd e hqa) hh
   simp only [hpa,hqa,if_false] at this
   have m1:p∈insert (a^^^m) U:=by rw [eS] at hp;simp [hp]
   have m2:q∈insert (a^^^m) U:=by rw [eS] at hq;simp [hq]
   have k1:=h3 _ m1 _ m2 hpq this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma tsS {bs:Bool} {k k' t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk bs P T l k t z v S) (hm:Min R m T k' t S) (hk:k'≤k):
 ∃y,(∀F:ℕ→Bool,tst (pos' t) l (k+1-t) v F=F y)∧(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):=by
 have hsz:=hm.size;have hcard:=hs.rep.card
 let d:=pos' t;let o:=wst d l v
 let v':=v.filter (λ w=>!beq (land w.sp0 o) 0||(d&&!beq (land w.spN o) 0))
 let F0:W→ℕ:=λ w=>flag2 d l o w
 have hv'_sub:v'.Sublist v:=filter_sublist
 have hchr:∃(x:ℕ) (f:ℕ→ℕ),S.card+t+x=k'+1∧(∀a∈S,f a≤x) ∧
  v'.Pairwise (λ a b=>hit (F0 a) (F0 b)=true -> f a.s≠f b.s):=by
  obtain ⟨x,f,q1,q2,q3⟩:=chrom (N:=NN) (e:=d) hm.1 hm.2 (by
   rcases Nat.eq_zero_or_pos t with h|h;exact Or.inr h;exact Or.inl (by simp [d,pos',h]))
  have hnd:v.Pairwise (λ a b=>a.s≠b.s):=pairwise_map.1 hs.rep.1
  refine ⟨x,f,q1,q2,(hnd.sublist hv'_sub).imp_of_mem λ {a b} ha hb hab hh=>?_⟩
  exact q3 a.s (hs.rep.mem.2 ⟨a,hv'_sub.subset ha,rfl⟩) b.s (hs.rep.mem.2 ⟨b,hv'_sub.subset hb,rfl⟩) hab (hHt X hs (hv'_sub.subset ha) (hv'_sub.subset hb) hh)
 have e:∀F:ℕ→Bool,tst (pos' t) l (k+1-t) v F =
  bif beq v.length (k+1-t) then (bif rUW (pos' t) o v [] then false else F 0) else
  (bif beq (v.length+1) (k+1-t) then
   (bif iL2 (v'.map F0) then F 0 else
    (λ r=>bif beq r 0 then false else bif beq r 1 then F 0 else F 1) (bRN (v'.map F0) [])) else
  (bif beq (v.length+2) (k+1-t) then (bif ble 4 v.length then (bif clq4 (v'.map F0) then false else F 0) else F 0) else
  (bif beq (v.length+3) (k+1-t) then (bif ble 5 v.length then (bif clq5 (v'.map F0) then false else F 0) else F 0) else
  (bif beq (v.length+4) (k+1-t) then (bif ble 6 v.length then (bif clq6 (v'.map F0) then false else F 0) else F 0) else F 0)))):=by
  intro F;unfold tst;simp only [wWe hs.spok,fWe hs.spok,bR];rfl
 cases h1:beq v.length (k+1-t) with
 | true=>
  have h1':=eq_of_beq_eq_true h1
  have hr:=rOk X hs hm hk (by omega)
  exact ⟨0,λ F=>by rw [e,h1,hr];rfl,Or.inl rfl⟩
 | false=>
  cases h2:beq (v.length+1) (k+1-t) with
  | true=>
   have h2':=eq_of_beq_eq_true h2
   cases hle2:iL2 (v'.map F0) with
   | true=>exact ⟨0,λ F=>by rw [e,h1,h2,hle2];rfl,Or.inl rfl⟩
   | false=>
    obtain ⟨x,f,q1,q2,q3⟩:=hchr
    have hpw_rev:v'.Pairwise (λ a b=>hit (F0 b) (F0 a)=true -> f b.s≠f a.s):=
     q3.imp λ h hh=>Ne.symm (h (by rwa [htS]))
    have hnd':(v' ++ []).Nodup:=by simpa using hs.rep.nodup.sublist hv'_sub
    obtain ⟨cs,hcsOk,hbip⟩:=bRs (F0:=F0) (col:=f) v' [] [] (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega)
     ⟨[],List.Forall₂.nil,List.nodup_nil,by simp⟩ hnd' (by simp) hpw_rev
    cases hst:sNG cs false with
    | true=>exact ⟨0,λ F=>by rw [e,h1,h2,hle2,hbip,hst];rfl,Or.inl rfl⟩
    | false=>
     refine ⟨1,λ F=>by rw [e,h1,h2,hle2,hbip,hst];rfl,Or.inr ⟨rfl,by omega,nka hm (by omega) λ a ha=>?_⟩⟩
     obtain ⟨wa,hwa,rfl⟩:=hs.rep.mem.1 ha
     obtain ⟨ws,hcw,hndws,hrws⟩:=hcsOk
     obtain ⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=sNGf cs ws false wa hcw hndws hrws (by simp) hst
     have hpv:p∈v:=hv'_sub.subset (by simpa using hp)
     have hqv:q∈v:=hv'_sub.subset (by simpa using hq)
     exact ⟨p.s,q.s,hs.rep.mem.2 ⟨p,hpv,rfl⟩,hs.rep.mem.2 ⟨q,hqv,rfl⟩,
      λ eq=>hpq (hs.rep.inj hpv hqv eq),λ eq=>hpw (hs.rep.inj hpv hwa eq),
      λ eq=>hqw (hs.rep.inj hqv hwa eq),hHt X hs hpv hqv hh⟩
  | false=>
   cases h3:beq (v.length+2) (k+1-t) with
   | true=>
    have h3':=eq_of_beq_eq_true h3;obtain ⟨x,f,q1,q2,q3⟩:=hchr
    have hcl:clq4 (v'.map F0)=false:=clq4_col (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega) q3
    exact ⟨0,λ F=>by rw [e,h1,h2,h3];cases ble 4 v.length<;>simp [hcl],Or.inl rfl⟩
   | false=>
    cases h4:beq (v.length+3) (k+1-t) with
    | true=>
     have h4':=eq_of_beq_eq_true h4;obtain ⟨x,f,q1,q2,q3⟩:=hchr
     have hcl:clq5 (v'.map F0)=false:=clq5_col (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega) q3
     exact ⟨0,λ F=>by rw [e,h1,h2,h3,h4];cases ble 5 v.length<;>simp [hcl],Or.inl rfl⟩
    | false=>
     cases h5:beq (v.length+4) (k+1-t) with
     | true=>
      have h5':=eq_of_beq_eq_true h5;obtain ⟨x,f,q1,q2,q3⟩:=hchr
      have hcl:clq6 (v'.map F0)=false:=clq6_col (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,hv'_sub.subset hw,rfl⟩);omega) q3
      exact ⟨0,λ F=>by rw [e,h1,h2,h3,h4,h5];cases ble 6 v.length<;>simp [hcl],Or.inl rfl⟩
     | false=>exact ⟨0,λ F=>by rw [e,h1,h2,h3,h4,h5];rfl,Or.inl rfl⟩
lemma cv_ok {bs:Bool} {t k k' z:ℕ} {v:List W} {S:Finset ℕ} {b:Bool} (hs:StOk bs P T l k t z v S) (hl:Live R m T k' t S)
 (h:cv (pos' t) l v b=false):b=false:=by
 have hcov:beq (cov (pos' t) l v) l=true:=by
  rw [beq_eq]
  apply eq_of_testBit_eq;intro i
  cases hli:l.testBit i with
  | false=>
   by_contra hc
   obtain ⟨w,_,hw⟩:=(cvB _ _ _ _).1 (by simpa using hc)
   rw [spB,hli] at hw;simp at hw
  | true=>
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
lemma gSm {bs:Bool} {nr:ℕ} {f:ℕ→List W→Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
 (hs:StOk bs P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v)
 (hp:mF n e (mR_ nr f m g e (pred n) z v) a c (beq (dfc d d' l (wst d l v) a c) 0) (beq (dfc d d' l (wst d l v) c a) 0) (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b=false):
 ∃z' r,f z' r=false∧StOk bs P T l k t z' r S'∧∀w∈r,w=oWR nr d' a c∨w∈v:=by
 subst hd hn
 have hmin:=hb.min hl hm.2
 have hpos:=hl.pos
 have hfr:=hb.fresh hl hm.2
 have hosS:∀w∈v,w.s≠(oWR nr d' a c).s:=λ w hw e=>hfr (by rw [← oWRs nr,← e];exact sC _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have ho0:(opW d' a c).s≠0:=λ e=>hfr (by rw [← oWs2,e];simp [C])
 have ho1:(opW d' a c).s≠m:=λ e=>hfr (by rw [← oWs2,e];simp [C])
 obtain ⟨r0,hr0,hins⟩:=iSp (oWR nr d' a c) v hosS
 obtain ⟨s1,s2,s3,s4⟩:=shA hosS hr0 hs.rep.1 ha hc hb.1
 generalize hoa:beq (dfc (pos' t) d' l (wst (pos' t) l v) a c) 0=da at hp
 generalize hoc:beq (dfc (pos' t) d' l (wst (pos' t) l v) c a) 0=dc at hp
 have filt:∀{x y:W},(∀i,(land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i=true -> bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) →
  dfc (pos' t) d' l (wst (pos' t) l v) x y=0:=by
  intro x y hu;unfold dfc;generalize land (sp (pos' t) l x.s) (wst (pos' t) l v)=u at *
  cases d'
  . simp only [Bool.cond_false,nl,nx] at hu ⊢;apply eq_of_testBit_eq;intro i;have:=hu i;rw [testBit_xor,testBit_and];cases h1:u.testBit i<;>simp_all
  . simp only [Bool.cond_true,nl,nsr] at hu ⊢;apply eq_of_testBit_eq;intro i;have:=hu i;rw [testBit_and,testBit_shiftRight];cases h1:u.testBit i<;>simp_all
 have fa:a.s∉S' -> da=true:=λ h=>by rw [← hoa,filt λ i hi=>drop_ok X hs.rep hb hl ha h hi];rfl
 have fc:c.s∉S' -> dc=true:=λ h=>by rw [← hoc,filt λ i hi=>drop_ok X hs.rep hb.symm hl hc h hi];rfl
 have hv2:2≤v.length:=by
  rw [← hs.rep.card];have:({a.s,c.s}:Finset ℕ)⊆S:=by intro x hx;simp at hx;rcases hx with rfl|rfl;exacts [hb.sub.1,hb.sub.2.1]
  have h2:=card_le_card this;rwa [Finset.card_pair hb.1] at h2
 have hpr:pred v.length+1=v.length:=by simp [Nat.pred_eq_sub_one];omega
 have main:∀{ka kc:Bool} {r:List W},ka=decide (a.s∈S') -> kc=decide (c.s∈S')→Shp (oWR nr d' a c) a c v ka kc r →
  r.length=S'.card∧StOk bs P T l k t (z+(a.c&&&c.c)-(opW d' a c).c-(bif ka then a.c else 0)-(bif kc then c.c else 0)) r S' ∧
  ∀w∈r,w=oWR nr d' a c∨w∈v:=by
  intro ka kc r h1 h2 h3;have:=(bSt X hs hm hk hb hl ha hc h1 h2 h3).1;exact ⟨this.rep.card.symm,this,λ w hw=>h3.mem hw⟩
 have fin:∀{z':ℕ} {r:List W} {mk:(List W→Bool)→Bool},(∀h,mk h=h r)→StOk bs P T l k t z' r S'→(∀w∈r,w=oWR nr d' a c∨w∈v) →
  chd f g mk z'=false→∃z' r,f z' r=false∧StOk bs P T l k t z' r S'∧∀w∈r,w=oWR nr d' a c∨w∈v:=
  λ {z' r mk} h1 h2 h3 h4=>⟨z',r,chS X h1 h2 hmin hk h4,h2,h3⟩
 by_cases q1:a.s∈S'<;>by_cases q2:c.s∈S'
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s4;have hlen:=s4.len;simp at hlen
   have hg_:=(bSt X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
   have hza:beq (land (z+(a.c&&&c.c)-(opW d' a c).c-a.c) g) g=true:=by simpa using hg_ false true (λ _=>rfl) (λ h=>by simp at h)
   have hmid:=mRf (mFf hp (λ h=>by omega) (λ h=>by omega)) ho0 ho1 (hg_ da dc (λ _=>rfl) (λ _=>rfl)) hins
   exact fin (λ _=>rfl) c3 c4 ((kF0 hmid).2.2.2 (by omega) hza)
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s2;have hlen:=s2.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hg_:=(bSt X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
   have hza:beq (land (z+(a.c&&&c.c)-(opW d' a c).c-a.c) g) g=true:=by simpa using hg_ false true (λ _=>rfl) (λ h=>by simp at h)
   have hmid:=mRf (mFf hp (λ h=>by omega) (λ h=>Or.inr (fc q2))) ho0 ho1 (hg_ da dc (λ _=>rfl) (λ h=>by rw [fc q2] at h;simp at h)) hins
   have hk1:=(kF0 hmid).2.1 (fc q2) (by omega) hza;rw [rm1_eq] at hk1;exact ⟨_,_,hk1,by simpa using c3,c4⟩
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s3;have hlen:=s3.len;simp only [Bool.cond_true,Bool.cond_false] at hlen
   have hg_:=(bSt X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
   have hmid:=mRf (mFf hp (λ h=>by omega) (λ h=>Or.inl (fa q1))) ho0 ho1 (hg_ da dc (λ h=>by rw [fa q1] at h;simp at h) (λ _=>rfl)) hins
   exact fin (λ h=>rm1_eq _ _ h) (by simpa using c3) c4 ((kF0 hmid).2.2.1 (fa q1) (by omega))
 . obtain ⟨c1,c3,c4⟩:=main (by simp [q1]) (by simp [q2]) s1;have hlen:=s1.len;simp only [Bool.cond_false] at hlen
   have hg_:=(bSt X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
   have hmid:=mRf (mFf hp (λ h=>⟨fa q1,fc q2⟩) (λ h=>Or.inl (fa q1))) ho0 ho1 (hg_ da dc (λ h=>by rw [fa q1] at h;simp at h) (λ h=>by rw [fc q2] at h;simp at h)) hins
   have hk1:=(kF0 hmid).1 (fa q1) (fc q2);rw [rm_eq] at hk1;exact ⟨_,_,hk1,by simpa using c3,c4⟩
lemma gSd {bs:Bool} {f:ℕ→List W→Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
 (hs:StOk bs P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v)
 (hp:pair (mF n e (mid f m g e (pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false):
 ∃z' r,f z' r=false∧StOk bs P T l k t z' r S'∧∀w∈r,w=opW d' a c∨w∈v:=
 gSm X (nr:=0) hs hm hk hd hn hSe hb hl ha hc (pF0 (hs.spok a ha) (hs.spok c hc) hp d')
end sound
def notW (l m:ℕ) (a:W):W:=⟨a.s^^^m,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩
lemma nWs {l m:ℕ} {a:W} (hlm:∀i,l.testBit i=true -> m.testBit i=true∧m.testBit (NN+i)=true) (ha:SpOk l a):
 SpOk l (notW l m a):=by
 have ep:(notW l m a).p=land (notW l m a).s l:=by
  change Nat.xor a.p l=land (a.s^^^m) l;rw [ha.ep]
  apply eq_of_testBit_eq;intro i;simp only [nl,nx,testBit_xor,testBit_and]
  cases hli:l.testBit i;· simp
  . simp [(hlm i hli).1]
 have eq:(notW l m a).q=land (shiftRight (notW l m a).s NN) l:=by
  change Nat.xor a.q l=land (shiftRight (a.s^^^m) NN) l;rw [ha.eq]
  apply eq_of_testBit_eq;intro i;simp only [nl,nx,nsr,testBit_xor,testBit_and,testBit_shiftRight]
  cases hli:l.testBit i;· simp
  . simp [(hlm i hli).2]
 refine ⟨ep,eq,spN_eq hlm ha,?_⟩
 change a.sp0=Nat.xor (Nat.xor a.q l) (land (Nat.xor a.p l) (Nat.xor a.q l))
 rw [ha.es0,ha.ep,ha.eq]
 apply eq_of_testBit_eq;intro i
 simp only [nl,nx,nsr,spB,testBit_xor,testBit_and,testBit_shiftRight]
 cases l.testBit i
 . simp
 . simp only [Bool.and_true,Bool.true_and,sepb,Bool.cond_false]
   cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>rfl
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma uSt {bs:Bool} {k k' t z:ℕ} {v r:List W} {S S':Finset ℕ} {a:W} {ka:Bool}
 (hs:StOk bs P T l (k+1) (t+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k'≤k) (hb:Un m a.s S S')
 (hl:Live R m T k' t S') (ha:a∈v) (hka:ka=decide (a.s∈S'))
 (hsh:bif ka then r.Perm (notW l m a :: v) else (a :: r).Perm (notW l m a :: v)):
 StOk bs P T l k t ((bif bs then z else z-a.c)-(bif ka then a.c else 0)) r S':=by
 obtain ⟨b,hb15,hcl,hz⟩:=hs.bud
 have hle:=cLe X hs.rep hs.wok hcl hm (by omega)
 have hfr:=hb.fresh hl hm.2
 have hfS:a.s^^^m∉S:=λ h=>hfr (sC _ _ (by simpa using h))
 have wa:=hs.wok a ha
 have haS:a.s∈S:=hb.sub.1
 have wo:WOk P (notW l m a):=by
  refine ⟨wa.pb,wa.pa,by rw [Nat.or_comm];exact wa.ec,λ j hj h=>?_,λ j hj h=>?_⟩
  . change (a.s^^^m)&&&_=_
    rw [and_neg (X.hP j hj).1,wa.cb j hj h];simp
  . change (a.s^^^m)&&&_=_
    rw [and_neg (X.hP j hj).1,wa.ca j hj h];simp
 have hov:((notW l m a :: v).map W.s).Nodup:=by
  simp only [map_cons,nodup_cons]
  refine ⟨λ hm=>hfS ?_,hs.rep.1⟩
  rw [← hs.rep.2];simpa [notW] using hm
 have hov2:∀x,x∈(notW l m a :: v).map W.s↔x=a.s^^^m∨x∈S:=λ x=>by
  rw [← hs.rep.2];simp [notW]
 have hS':∀x,x∈S'↔x=a.s^^^m∨(x∈S∧(x=a.s -> ka=true)):=by
  intro x
  obtain ⟨U,e1,e2⟩:=hb
  rw [e2,mem_insert]
  constructor
  . rintro (h|h)
    . exact Or.inl h
    . refine Or.inr ⟨by rw [e1];simp [h],?_⟩
      rintro rfl;rw [hka,e2];simp [h]
  . rintro (h|⟨h,f1⟩)
    . exact Or.inl h
    . rw [e1] at h;simp only [mem_insert] at h
      rcases h with h|h
      . have:=f1 h;rw [hka,decide_eq_true_eq,e2,mem_insert] at this;rw [h];exact this
      . exact Or.inr h
 have hne:a.s≠a.s^^^m:=λ e=>hfS (e▸haS)
 have hrep:Rep r S':=by
  cases hkk:ka with
  | true=>
   rw [hkk] at hsh hS'
   have hn:=(hsh.map W.s).nodup_iff.2 hov
   refine ⟨hn,Finset.ext λ x=>?_⟩
   rw [mem_toFinset,(hsh.map W.s).mem_iff,hov2,hS'];simp
  | false=>
   rw [hkk] at hsh hS'
   have hn:=(hsh.map W.s).nodup_iff.2 hov
   simp only [map_cons,nodup_cons] at hn
   refine ⟨hn.2,Finset.ext λ x=>?_⟩
   have hx:=(hsh.map W.s).mem_iff (a:=x)
   rw [hov2] at hx;simp only [map_cons,mem_cons] at hx
   rw [mem_toFinset,hS']
   constructor
   . intro h1
     rcases hx.1 (Or.inr h1) with e|e
     . exact Or.inl e
     . exact Or.inr ⟨e,λ e=>absurd (e▸h1) hn.1⟩
   . rintro (e|⟨e,f1⟩)
     . exact (hx.2 (Or.inl e)).resolve_left λ e'=>hne (e'.symm.trans e)
     . exact (hx.2 (Or.inr e)).resolve_left λ e'=>by simpa using f1 e'
 have hmem:∀w∈r,w=notW l m a∨w∈v:=by
  intro w hw
  have:w∈notW l m a :: v:=by
   cases hkk:ka<;>rw [hkk] at hsh
   . exact List.Perm.subset hsh (by simp [hw])
   . exact List.Perm.subset hsh hw
  simpa using this
 have hcnt:∀j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:=by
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
      rw [testBit_xor,testBit_xor,hg.1 i j h h1 h2,(X.lg i h1).1.1,(X.lg j h2).1.1]
    . change (a.s^^^m).testBit (NN+i)=(a.s^^^m).testBit (NN+j)
      rw [testBit_xor,testBit_xor,hg.2 i j h h1 h2,(X.lg i h1).1.2.1,(X.lg j h2).1.2.1]
  . exact hs.good w h
 let b':ℕ→ℕ:=λ j=>b j-(bif bs then 0 else fl a j)
 have hcl':Cl bs P T k t b' S':=by
  cases bs with
  | false=>
   intro j hj q hq hsol;have hl1:=hle j hj;have h2:=cnt_one ha hs.rep.1 j;simp only [b',Bool.cond_false] at hq
   by_cases hkill:a.c.testBit (5*j)=true
   . refine hcl j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol)
     have:fl a j=1:=by simp [fl,hkill]
     omega
   . refine hcl j hj (q+1) ?_ (hb.im (X.hP j hj).1 hsol)
     have e1:fl a j=0:=by simp [fl,hkill]
     omega
  | true=>
   intro j hj q u hu hq hsol
   simp only [b',Bool.cond_true,Nat.sub_zero] at hq
   by_cases hkill:a.c.testBit (5*j)=true
   . exact hcl j hj q u (by omega) (by omega) (hb.stepKill (X.hP j hj).1 (wa.cst hj hkill) hsol)
   . exact hcl j hj (q+1) (u+1) (by omega) (by omega) (hb.stepIm (X.hP j hj).1 hsol)
 have hle':=cLe X hrep hwok hcl' (hb.min hl hm.2) hk
 have hspok:∀w∈r,SpOk l w:=λ w hw=>by
  rcases hmem w hw with rfl|hw;exact nWs (λ i hi=>⟨(X.lg i hi).1.1,(X.lg i hi).1.2.1⟩) (hs.spok a ha);exact hs.spok w hw
 refine ⟨hrep,hwok,hgood,hspok,b',λ j hj=>?_,hcl',?_⟩
 . have:=hb15 j hj;simp only [b'];cases bs<;>simp<;>omega
 . have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):=by cases ka;simp [pk];exact fl_pk wa
   have ebs:(bif bs then 0 else a.c)=pk P.length (λ j=>bif bs then 0 else fl a j):=by cases bs;exact fl_pk wa;simp [pk]
   have ez:(bif bs then z else z-a.c)=z-(bif bs then 0 else a.c):=by cases bs<;>simp
   rw [ez,ea,ebs,hz,pSb,pSb]
   . refine pCg λ j hj=>?_
     have q1:=hle j hj;have q2:=hle' j hj;have q3:=cnt_one ha hs.rep.1 j;have q4:=hb15 j hj
     have q5:=hcnt j;have q6:=flL a j;simp only [b'] at q2 ⊢
     cases bs<;>cases ka<;>simp at q2 q5 ⊢<;>omega
   . intro j hj;have:=hle j hj;have:=flL a j;cases bs<;>cases ka<;>simp<;>omega
   . intro j hj;have:=hle j hj;have:=flL a j;cases bs<;>simp<;>omega
end sound
lemma nf0 {bs:Bool} {f:ℕ→ℕ→List W→Bool} {l m g e n z q:ℕ} {v r:List W} (h:nots bs f l m g e n z q v r=false)
 {a:W} (ha:a∈r) (hq:a.s+1≠q):ins (notW l m a) v (λ v=>
  (bif (bif ble n e then chd (f (a.s^^^m)) g (rm1 a.s v) (bif bs then z else z-a.c) else false) then true else
  (bif ble (n+1) e then chd (f (a.s^^^m)) g (λ h=>h v) ((bif bs then z else z-a.c)-a.c) else false)))=false:=by
 induction r with
 | nil=>simp at ha
 | cons w r ih=>
  change (Bool.rec (motive:=λ _=>Bool) (nots bs f l m g e n z q v r) true (Bool.rec (motive:=λ _=>Bool)
   (st (Nat.xor w.s m) (λ s=>st (Bool.rec (motive:=λ _=>Nat) (Nat.sub z w.c) z bs) (λ z=>ins ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (λ v=>
    Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false
     (chd (f s) g (λ h=>h v) (Nat.sub z w.c)) (ble (Nat.succ n) e)) true
     (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (rm1 w.s v) z) (ble n e)))))) false (beq (Nat.succ w.s) q)):Bool)=false at h
  rw [bR,bR] at h
  have bRN:∀{x y:ℕ} {c:Bool},Bool.rec (motive:=λ _=>ℕ) x y c=bif c then y else x:=λ {x y c}=>by cases c<;>rfl
  simp only [st_eq,bR,bRN] at h;simp only [mem_cons] at ha
  rcases ha with rfl|ha
  . rw [eq_false_iff.2 λ h=>hq (eq_of_beq_eq_true h),Bool.cond_false] at h
    cases hh:ins (notW l m a) v (λ v=>
     (bif (bif ble n e then chd (f (a.s^^^m)) g (rm1 a.s v) (bif bs then z else z-a.c) else false) then true else
     (bif ble (n+1) e then chd (f (a.s^^^m)) g (λ h=>h v) ((bif bs then z else z-a.c)-a.c) else false))) with
    | false=>rfl
    | true=>
     have h:(bif ins (notW l m a) v (λ v=>
      (bif (bif ble n e then chd (f (a.s^^^m)) g (rm1 a.s v) (bif bs then z else z-a.c) else false) then true else
      (bif ble (n+1) e then chd (f (a.s^^^m)) g (λ h=>h v) ((bif bs then z else z-a.c)-a.c) else false))) then true
      else nots bs f l m g e n z q v r)=false:=h
     rw [hh] at h;simp at h
  . refine ih ?_ ha;revert h;cases nots bs f l m g e n z q v r<;>simp
lemma cWe {l:ℕ} {v:List W} (hv:∀w∈v,SpOk l w):
 ∀a b k,cGW l v a b k=k (lor a (cov false l v)) (Nat.xor l (tGo false l v a b)):=by
 induction v with
 | nil=>intro a b k;change k a (Nat.xor l b)=k (lor a 0) (Nat.xor l b);simp [no]
 | cons w v ih=>
  intro a b k
  have hw:=(hv w (by simp)).es0
  change cGW l v (lor a w.sp0) (lor b (land a w.sp0)) k=_
  rw [hw,ih (λ u hu=>hv u (by simp [hu]))];congr 1
  change lor (lor a (sp false l w.s)) (cov false l v)=lor a (lor (sp false l w.s) (cov false l v))
  simp [no,Nat.or_assoc]
lemma cWz {l:ℕ} {v:List W} (hv:∀w∈v,SpOk l w) (k:ℕ→ℕ→Bool):
 cGW l v 0 0 k=k (cov false l v) (wst false l v):=by
 rw [cWe hv];simp [no,wst,twice]
lemma n0m {R:ℕ→ℕ} {l m T k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
 (hlg:∀i,l.testBit i=true→Lg NN m T i) (hsp:SpOk l a)
 (hrep:Rep v S) (hb:Un m a.s S S') (hl:Live R m T k' 0 S'):
 beq (land a.spN (Nat.xor l (cov false l v))) (Nat.xor l (cov false l v))=true:=by
 have hlm:∀i,l.testBit i=true -> m.testBit i=true∧m.testBit (NN+i)=true:=λ i hi=>⟨(hlg i hi).1,(hlg i hi).2.1⟩
 rw [spN_eq hlm hsp,beq_eq]
 apply eq_of_testBit_eq;intro i
 simp only [nl,nx,testBit_and,testBit_xor]
 cases hli:l.testBit i
 . have hc0:(cov false l v).testBit i=false:=by
    cases hc:(cov false l v).testBit i;rfl
    obtain ⟨w,_,hw⟩:=(cvB false l i v).1 hc;rw [spB,hli] at hw;simp at hw
   simp [hc0]
 . cases hc:(cov false l v).testBit i
   . simp only [Bool.bne_false,Bool.and_true]
     obtain ⟨m1,m2,t1,t2⟩:=hlg i hli
     obtain ⟨w,hw,hs1⟩:=hl.cov m1 m2 t1 t2
     change sepb NN false w i=true at hs1
     have hw':=hb.sub.2 hw;simp only [mem_insert] at hw'
     rcases hw' with rfl|hwS
     . rw [spB,hli,hs1];rfl
     . obtain ⟨w',hw',rfl⟩:=hrep.mem.1 hwS
       have hc1:(cov false l v).testBit i=true:=(cvB false l i v).2 ⟨w',hw',by rw [spB,hli,hs1];rfl⟩
       rw [hc1] at hc;simp at hc
   . simp
lemma n0r {R:ℕ→ℕ} {l m T k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
 (hlg:∀i,l.testBit i=true→Lg NN m T i) (hsp:SpOk l a)
 (hrep:Rep v S) (hb:Un m a.s S S') (hl:Live R m T k' 0 S') (ha:a∈v) (hna:a.s∉S'):
 beq (land a.sp0 (wst false l v)) 0=true:=by
 rw [hsp.es0,beq_eq]
 apply eq_of_testBit_eq;intro i
 simp only [Nat.zero_testBit]
 cases hu:(land (sp false l a.s) (wst false l v)).testBit i
 . rfl
 . exfalso
   obtain ⟨hli,hsep_a,huq⟩:=uq_of hrep ha hu
   obtain ⟨m1,m2,t1,t2⟩:=hlg i hli
   obtain ⟨w,hw,hs1⟩:=hl.cov m1 m2 t1 t2
   change sepb NN false w i=true at hs1
   have hw':=hb.sub.2 hw;simp only [mem_insert] at hw'
   rcases hw' with rfl|hwS
   . simp only [sepb,Bool.cond_false,testBit_xor,m1,m2] at hsep_a hs1
     cases h1:a.s.testBit i<;>cases h2:a.s.testBit (NN+i)<;>simp [h1,h2] at hsep_a hs1
   . exact absurd hs1 (by rw [huq w hwS (λ e=>hna (e▸hw))];simp)
lemma iMn {o:W}:∀{u:List W} {P1 P2:List W→Bool},
 (∀x,P1 x=true→P2 x=true) -> ins o u P1=true -> ins o u P2=true:=by
 intro u;induction u with
 | nil=>intro P1 P2 hi h;exact hi _ h
 | cons x t ihu=>
  intro P1 P2 hi h
  change (Bool.rec (motive:=λ _=>Bool) (ins o t (λ r=>P1 (x :: r)))
   (Bool.rec (motive:=λ _=>Bool) (P1 (o :: x :: t)) false (beq o.s x.s)) (ble x.s o.s):Bool)=true at h
  change (Bool.rec (motive:=λ _=>Bool) (ins o t (λ r=>P2 (x :: r)))
   (Bool.rec (motive:=λ _=>Bool) (P2 (o :: x :: t)) false (beq o.s x.s)) (ble x.s o.s):Bool)=true
  cases hble:ble x.s o.s with
  | false=>rw [hble] at h;exact ihu (λ r hr=>hi _ hr) h
  | true=>
   rw [hble] at h
   cases hbeq:beq o.s x.s with
   | true=>rw [hbeq] at h;exact h
   | false=>rw [hbeq] at h;exact hi _ h
lemma n0Gf {bs:Bool} {f:ℕ→ℕ→List W→Bool} {l m g e n z q miss o0:ℕ} {v r:List W}
 (h:n0G bs f l m g e n z q miss o0 v r=false) {a:W} (ha:a∈r) (hq:a.s+1≠q)
 (hmiss:beq (land a.spN miss) miss=true):
 (ble n e=true→beq (land a.sp0 o0) 0=true →
  ins (notW l m a) v (λ v'=>chd (f (a.s^^^m)) g (rm1 a.s v') (bif bs then z else z-a.c))=false) ∧
 (ble (n+1) e=true→beq (land ((bif bs then z else z-a.c)-a.c) g) g=true →
  ins (notW l m a) v (λ v'=>chd (f (a.s^^^m)) g (λ h=>h v') ((bif bs then z else z-a.c)-a.c))=false):=by
 induction r with
 | nil=>simp at ha
 | cons w r ih=>
  change (Bool.rec (motive:=λ _=>Bool) (n0G bs f l m g e n z q miss o0 v r) true
   (Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool) false
     ((λ okRm=>(λ okKp=>
      Bool.rec (motive:=λ _=>Bool) false
       (st (Nat.xor w.s m) (λ s=>st (Bool.rec (motive:=λ _=>Nat) (Nat.sub z w.c) z bs) (λ z1=>
        ins ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (λ v'=>
         Bool.rec (motive:=λ _=>Bool)
          (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (λ h=>h v') (Nat.sub z1 w.c)) okKp)
          true
          (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (rm1 w.s v') z1) okRm)))))
       (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (beq (land (Nat.sub (Bool.rec (motive:=λ _=>Nat) (Nat.sub z w.c) z bs) w.c) g) g) okKp) true okRm))
      (ble (Nat.succ n) e))
      (Bool.rec (motive:=λ _=>Bool) false (beq (land w.sp0 o0) 0) (ble n e)))
     (beq (land w.spN miss) miss))
    false (beq (Nat.succ w.s) q)):Bool)=false at h
  rw [bR] at h;simp only [mem_cons] at ha
  rcases ha with rfl|ha
  . have hq0:beq (Nat.succ a.s) q=false:=eq_false_iff.2 λ e=>hq (eq_of_beq_eq_true e)
    have h1:(Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool) false
      ((λ okRm=>(λ okKp=>
       Bool.rec (motive:=λ _=>Bool) false
        (st (Nat.xor a.s m) (λ s=>st (Bool.rec (motive:=λ _=>Nat) (Nat.sub z a.c) z bs) (λ z1=>
         ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v'=>
          Bool.rec (motive:=λ _=>Bool)
           (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (λ h=>h v') (Nat.sub z1 a.c)) okKp)
           true
           (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (rm1 a.s v') z1) okRm)))))
        (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (beq (land (Nat.sub (Bool.rec (motive:=λ _=>Nat) (Nat.sub z a.c) z bs) a.c) g) g) okKp) true okRm))
       (ble (Nat.succ n) e))
       (Bool.rec (motive:=λ _=>Bool) false (beq (land a.sp0 o0) 0) (ble n e)))
      (beq (land a.spN miss) miss))
     false (beq (Nat.succ a.s) q):Bool)=false:=by revert h;cases n0G bs f l m g e n z q miss o0 v r<;>simp
    have bRN:∀{x y:ℕ} {c:Bool},Bool.rec (motive:=λ _=>ℕ) x y c=bif c then y else x:=λ {x y c}=>by cases c<;>rfl
    rw [hq0] at h1;dsimp only at h1;rw [hmiss] at h1;dsimp only at h1;simp only [bRN] at h1
    constructor
    . intro hne hrm
      rw [hne] at h1;dsimp only at h1;rw [hrm] at h1;dsimp only [st_eq] at h1
      by_contra hc
      have hbad:=iMn (P2:=λ v'=>Bool.rec (motive:=λ _=>Bool)
       (Bool.rec (motive:=λ _=>Bool) false (chd (f (a.s^^^m)) g (λ h=>h v') ((bif bs then z else z-a.c)-a.c)) (ble (Nat.succ n) e))
       true (chd (f (a.s^^^m)) g (rm1 a.s v') (bif bs then z else z-a.c)))
       (λ v' hv'=>by rw [bR,hv',Bool.cond_true]) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (hbad.symm.trans h1)
    . intro hkp hgd
      have hkp':ble (Nat.succ n) e=true:=hkp
      rw [hkp'] at h1;dsimp only at h1
      have hgd':beq (land (Nat.sub (bif bs then z else Nat.sub z a.c) a.c) g) g=true:=hgd
      rw [hgd'] at h1
      have hor:Bool.rec (motive:=λ _=>Bool) true true (Bool.rec (motive:=λ _=>Bool) false (beq (land a.sp0 o0) 0) (ble n e))=true:=by
       cases Bool.rec (motive:=λ _=>Bool) false (beq (land a.sp0 o0) 0) (ble n e)<;>rfl
      rw [hor] at h1;dsimp only [st_eq] at h1
      by_contra hc
      have hbad:=iMn (P2:=λ v'=>Bool.rec (motive:=λ _=>Bool)
       (chd (f (a.s^^^m)) g (λ h=>h v') ((bif bs then z else z-a.c)-a.c)) true
       (Bool.rec (motive:=λ _=>Bool) false (chd (f (a.s^^^m)) g (rm1 a.s v') (bif bs then z else z-a.c))
        (Bool.rec (motive:=λ _=>Bool) false (beq (land a.sp0 o0) 0) (ble n e))))
       (λ v' hv'=>by
        rw [hv']
        cases Bool.rec (motive:=λ _=>Bool) false (chd (f (a.s^^^m)) g (rm1 a.s v') (bif bs then z else z-a.c))
         (Bool.rec (motive:=λ _=>Bool) false (beq (land a.sp0 o0) 0) (ble n e))<;>rfl) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (hbad.symm.trans h1)
  . refine ih ?_ ha;revert h;cases n0G bs f l m g e n z q miss o0 v r<;>simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma ns0 {bs:Bool} {f:ℕ→ℕ→List W→Bool} {e n z q t k k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
 (hs:StOk bs P T l (k+1) (t+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k'≤k) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Un m a.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hq:a.s+1≠q) {rr:List W} (har':a∈rr)
 (hp:nots bs f l m g e n z q v rr=false):∃z' r,f (a.s^^^m) z' r=false∧StOk bs P T l k t z' r S'∧∀w∈r,w=notW l m a∨w∈v:=by
 subst hn;have hmin:=hb.min hl hm.2;have hfr:=hb.fresh hl hm.2
 have hosS:∀w∈v,w.s≠(notW l m a).s:=λ w hw e=>hfr (by
  change a.s^^^m∈_;have:w.s=a.s^^^m:=e;rw [← this];exact sC _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain ⟨r0,hr0,hins⟩:=iSp (notW l m a) v hosS
 have h:=nf0 hp har' hq;rw [hins] at h
 have hl0:r0.length=v.length+1:=by rw [hr0.length_eq];simp
 have hnd:(r0.map W.s).Nodup:=(hr0.map W.s).nodup_iff.2 (by simp only [map_cons,nodup_cons,mem_map,not_exists,not_and];exact ⟨λ w hw=>hosS w hw,hs.rep.1⟩)
 have har:a∈r0:=hr0.symm.subset (by simp [ha])
 have hmem:∀w∈r0,w=notW l m a∨w∈v:=λ w hw=>by simpa using hr0.subset hw
 by_cases q1:a.s∈S'
 . have hst:=uSt X hs hm hk hb hl ha (ka:=true) (by simp [q1]) hr0
   have hc:=hst.rep.card;have hb1:ble (v.length+1) e=true:=ble_eq_true_of_le (by omega)
   rw [hb1] at h
   have h:chd (f (a.s^^^m)) g (λ h=>h r0) ((bif bs then z else z-a.c)-a.c)=false:=by
    revert h;simp only [Bool.cond_true];cases chd (f (a.s^^^m)) g (λ h=>h r0) ((bif bs then z else z-a.c)-a.c)<;>simp
   exact ⟨_,_,chS X (λ h=>rfl) hst hmin hk h,hst,hmem⟩
 . have hperm:(a :: r0.filter (λ w=>!(beq w.s a.s||beq w.s a.s))).Perm (notW l m a :: v):=by rw [filter1];exact (fPm hnd har).trans hr0
   have hst:=uSt X hs hm hk hb hl ha (ka:=false) (by simp [q1]) hperm
   simp only [Bool.cond_false,Nat.sub_zero] at hst
   have hc:=hst.rep.card;have hlen:=hperm.length_eq;simp only [length_cons] at hlen
   have hb1:ble v.length e=true:=ble_eq_true_of_le (by omega)
   rw [hb1] at h
   have h:chd (f (a.s^^^m)) g (rm1 a.s r0) (bif bs then z else z-a.c)=false:=by
    revert h;simp only [Bool.cond_true];cases chd (f (a.s^^^m)) g (rm1 a.s r0) (bif bs then z else z-a.c)<;>simp
   exact ⟨_,_,chS X (rm1_eq _ _) hst hmin hk h,hst,λ w hw=>hmem w (mem_of_mem_filter hw)⟩
lemma nCs {bs:Bool} {f:ℕ→ℕ→List W→Bool} {e n z q t k k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
 (hs:StOk bs P T l (k+1) (t+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k'≤k) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Un m a.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hq:a.s+1≠q)
 (hp:ntC bs (pos' t) l f m g e n z q v=false):
 ∃z' r,f (a.s^^^m) z' r=false∧StOk bs P T l k t z' r S'∧∀w∈r,w=notW l m a∨w∈v:=by
 cases t with
 | succ t0=>
  obtain ⟨z',r,hf,hst,hmem⟩:=ns0 X hs hm hk hn hSe hb hl ha hq ha hp
  exact ⟨z',r,cv_ok X hst hl hf,hst,hmem⟩
 | zero=>
  subst hn;change nt0 bs f l m g e v.length z q v=false at hp
  unfold nt0 at hp;rw [cWz hs.spok] at hp
  have hmin:=hb.min hl hm.2;have hfr:=hb.fresh hl hm.2
  have hosS:∀w∈v,w.s≠(notW l m a).s:=λ w hw e=>hfr (by
   change a.s^^^m∈_;have:w.s=a.s^^^m:=e;rw [← this];exact sC _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
  obtain ⟨r0,hr0,hins⟩:=iSp (notW l m a) v hosS
  have hmiss:=n0m (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl
  obtain ⟨hRm,hKp⟩:=n0Gf hp ha hq hmiss
  have hl0:r0.length=v.length+1:=by rw [hr0.length_eq];simp
  have hnd:(r0.map W.s).Nodup:=(hr0.map W.s).nodup_iff.2 (by simp only [map_cons,nodup_cons,mem_map,not_exists,not_and];exact ⟨λ w hw=>hosS w hw,hs.rep.1⟩)
  have har:a∈r0:=hr0.symm.subset (by simp [ha])
  have hmem:∀w∈r0,w=notW l m a∨w∈v:=λ w hw=>by simpa using hr0.subset hw
  by_cases q1:a.s∈S'
  . have hst:=uSt X hs hm hk hb hl ha (ka:=true) (by simp [q1]) hr0
    have hc:=hst.rep.card;have h:=hKp (ble_eq_true_of_le (by omega)) (gOk X hst hmin hk)
    rw [hins] at h;exact ⟨_,_,chS X (λ h=>rfl) hst hmin hk h,hst,hmem⟩
  . have hperm:(a :: r0.filter (λ w=>!(beq w.s a.s||beq w.s a.s))).Perm (notW l m a :: v):=by rw [filter1];exact (fPm hnd har).trans hr0
    have hst:=uSt X hs hm hk hb hl ha (ka:=false) (by simp [q1]) hperm
    simp only [Bool.cond_false,Nat.sub_zero] at hst
    have hc:=hst.rep.card;have hlen:=hperm.length_eq;simp only [length_cons] at hlen
    have h:=hRm (ble_eq_true_of_le (by omega)) (n0r (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl ha q1)
    rw [hins] at h;exact ⟨_,_,chS X (rm1_eq _ _) hst hmin hk h,hst,λ w hw=>hmem w (mem_of_mem_filter hw)⟩
end sound
lemma sF0 {p:X→Bool} {xs:List X} (h:scan p xs=false):∀c∈xs,p c=false:=by
 induction xs with
 | nil=>simp
 | cons a r ih=>
  change (Bool.rec (motive:=λ _=>Bool) (scan p r) true (p a):Bool)=false at h
  rw [bR] at h
  intro c hc
  simp only [mem_cons] at hc
  rcases hc with rfl|hc
  . revert h;cases p c<;>simp
  . refine ih ?_ c hc
    revert h;cases scan p r<;>simp
lemma pairs_false {h:X→X→Bool} {xs:List X} (hp:pairs h xs=false):xs.Pairwise (λ a c=>h a c=false):=by
 induction xs with
 | nil=>simp
 | cons a r ih=>
  change (Bool.rec (motive:=λ _=>Bool) (pairs h r) true (scan (h a) r):Bool)=false at hp
  rw [bR] at hp
  rw [pairwise_cons]
  constructor
  . apply sF0;revert hp;cases scan (h a) r<;>simp
  . apply ih;revert hp;cases pairs h r<;>simp
lemma beq_f {x y:ℕ} (h:x≠y):beq x y=false:=eq_false_iff.2 λ h'=>h (eq_of_beq_eq_true h')
lemma pPf {h:X→X→Bool} {xs:List X} {q:ℕ} {a c:X} (hnd:(xs.map X.s).Nodup) (hp:pP_ q h xs=false) (ha:a∈xs) (hq:a.s=q)
 (hc:c∈xs) (hcq:c.s≠q):h a c=false:=by
 have aux:∀ys,(ys.map X.s).Nodup -> a∈ys →
  List.rec (motive:=λ _=>Bool) false (λ u _ ih=>Bool.rec (motive:=λ _=>Bool) ih (scan (λ c=>Bool.rec (motive:=λ _=>Bool) (h u c) false (beq c.s q)) xs) (beq u.s q)) ys=false →
  scan (λ c=>Bool.rec (motive:=λ _=>Bool) (h a c) false (beq c.s q)) xs=false:=by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih=>
   intro hnd' ha' hp'
   simp only [map_cons,nodup_cons,mem_map] at hnd'
   change Bool.rec (motive:=λ _=>Bool) _ _ (beq u.s q)=false at hp'
   simp only [mem_cons] at ha'
   rcases ha' with rfl|ha'
   . rw [hq,beq_refl] at hp';exact hp'
   . have hne:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',hq.trans e.symm⟩
     rw [beq_f hne] at hp';exact ih hnd'.2 ha' hp'
 have h2:=sF0 (aux xs hnd ha hp) c hc
 beta_reduce at h2;rw [bR,beq_f hcq,Bool.cond_false] at h2;exact h2
lemma pQf {h:X→X→Bool} {xs:List X} {q q':ℕ} {a c:X} (hnd:(xs.map X.s).Nodup) (hp:pQ_ q q' h xs=false) (ha:a∈xs) (hq:a.s=q)
 (hc:c∈xs) (hcq:c.s=q'):h a c=false:=by
 have aux1:∀ys,(ys.map X.s).Nodup -> a∈ys →
  List.rec (motive:=λ _=>Bool) false (λ u _ ih=>Bool.rec (motive:=λ _=>Bool) ih (List.rec (motive:=λ _=>Bool) false (λ c _ jh=>Bool.rec (motive:=λ _=>Bool) jh (h u c) (beq c.s q')) xs) (beq u.s q)) ys=false →
  List.rec (motive:=λ _=>Bool) false (λ c _ jh=>Bool.rec (motive:=λ _=>Bool) jh (h a c) (beq c.s q')) xs=false:=by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih=>
   intro hnd' ha' hp'
   simp only [map_cons,nodup_cons,mem_map] at hnd'
   change Bool.rec (motive:=λ _=>Bool) _ _ (beq u.s q)=false at hp'
   simp only [mem_cons] at ha'
   rcases ha' with rfl|ha'
   . rw [hq,beq_refl] at hp';exact hp'
   . have hne:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',hq.trans e.symm⟩
     rw [beq_f hne] at hp';exact ih hnd'.2 ha' hp'
 have aux2:∀ys,(ys.map X.s).Nodup -> c∈ys →
  List.rec (motive:=λ _=>Bool) false (λ u _ jh=>Bool.rec (motive:=λ _=>Bool) jh (h a u) (beq u.s q')) ys=false -> h a c=false:=by
  intro ys;induction ys with
  | nil=>intro _ hc';simp at hc'
  | cons u ys ih=>
   intro hnd' hc' hp'
   simp only [map_cons,nodup_cons,mem_map] at hnd'
   change Bool.rec (motive:=λ _=>Bool) _ _ (beq u.s q')=false at hp'
   simp only [mem_cons] at hc'
   rcases hc' with rfl|hc'
   . rw [hcq,beq_refl] at hp';exact hp'
   . have hne:u.s≠q':=λ e=>hnd'.1 ⟨c,hc',hcq.trans e.symm⟩
     rw [beq_f hne] at hp';exact ih hnd'.2 hc' hp'
 exact aux2 xs hnd hc (aux1 xs hnd ha hp)
lemma psE (t:ℕ):pos t=pos' t:=by cases t<;>simp [pos,pos']
lemma fsm {xs:List X} {a:X} (ha:a∈xs) (h:a.w.r≠0):a∈fs xs:=by
 induction xs with
 | nil=>simp at ha
 | cons x xs ih=>
  change a∈Bool.rec (motive:=λ _=>List X) (x :: fs xs) (fs xs) (beq x.w.r 0)
  simp only [mem_cons] at ha
  rcases ha with rfl|ha
  . rw [beq_f h];simp
  . cases beq x.w.r 0
    . exact mem_cons_of_mem _ (ih ha)
    . exact ih ha
lemma pAny {h:X→X→Bool} {xs:List X} (hp:pairs h xs=false) {a c:X} (ha:a∈xs) (hc:c∈xs) (hne:a≠c):
 h a c=false∨h c a=false:=by
 have hpw:=pairs_false hp
 have:Std.Symm (λ a c:X0=>h a c=false∨h c a=false):=⟨λ a b h=>h.symm⟩
 exact (hpw.imp (S:=λ a c=>h a c=false∨h c a=false) λ h=>Or.inl h).forall ha hc hne
lemma pNa {h:X→X→Bool}:∀(xs zs:List X),
 List.rec (motive:=λ _=>List X→Bool) (λ _=>false)
  (λ a r ih zs=>Bool.rec (motive:=λ _=>Bool) (ih (a :: zs))
   (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) (ih zs) true (scan (h a) zs)) true (scan (h a) r))
   (beq a.w.r 0)) xs zs=false →
 (∀a∈xs,a.w.r=0→∀c∈zs,h a c=false) ∧
 (∀a∈xs,∀c∈xs,a≠c→(a.w.r=0∨c.w.r=0) -> h a c=false∨h c a=false):=by
 intro xs;induction xs with
 | nil=>intro zs _;exact ⟨by simp,by simp⟩
 | cons u r ih=>
  intro zs hp
  change Bool.rec (motive:=λ _=>Bool) _ _ (beq u.w.r 0)=false at hp
  cases hu:beq u.w.r 0 with
  | false=>
   rw [hu] at hp;dsimp only at hp
   obtain ⟨h1,h2⟩:=ih (u :: zs) hp
   have hu0:u.w.r≠0:=λ e=>by rw [e,beq_refl] at hu;simp at hu
   refine ⟨λ a ha ha0 c hc=>?_,λ a ha c hc hne hr=>?_⟩
   . simp only [mem_cons] at ha;rcases ha with rfl|ha;exact absurd ha0 hu0;exact h1 a ha ha0 c (by simp [hc])
   . simp only [mem_cons] at ha hc
     rcases ha with rfl|ha<;>rcases hc with rfl|hc
     . exact absurd rfl hne
     . exact Or.inr (h1 c hc (hr.resolve_left hu0) a (by simp))
     . exact Or.inl (h1 a ha (hr.resolve_right hu0) c (by simp))
     . exact h2 a ha c hc hne hr
  | true=>
   rw [hu] at hp;dsimp only at hp
   cases hsr:scan (h u) r with
   | true=>rw [hsr] at hp;simp at hp
   | false=>
    rw [hsr] at hp;dsimp only at hp
    cases hsz:scan (h u) zs with
    | true=>rw [hsz] at hp;simp at hp
    | false=>
     rw [hsz] at hp;dsimp only at hp
     obtain ⟨h1,h2⟩:=ih zs hp
     refine ⟨λ a ha ha0 c hc=>?_,λ a ha c hc hne hr=>?_⟩
     . simp only [mem_cons] at ha;rcases ha with rfl|ha;exact sF0 hsz c hc;exact h1 a ha ha0 c hc
     . simp only [mem_cons] at ha hc
       rcases ha with rfl|ha<;>rcases hc with rfl|hc
       . exact absurd rfl hne
       . exact Or.inl (sF0 hsr c hc)
       . exact Or.inr (sF0 hsr a ha)
       . exact h2 a ha c hc hne hr
lemma pNf {h:X→X→Bool} {xs:List X} (hp:pN_ h xs=false) {a c:X} (ha:a∈xs) (hc:c∈xs) (hne:a≠c)
 (hr:a.w.r=0∨c.w.r=0):h a c=false∨h c a=false:=
 (pNa xs [] hp).2 a ha c hc hne hr
def Cod (R:ℕ→ℕ) (v:List W):Prop:=∀w∈v,w.r=0∨w.r=R w.s
def RR (R:ℕ→ℕ):Prop:=∀d a b,R a≠0→R b≠0→¬ Al R d a b
lemma opW_r (d:Bool) (a c:W):(opW d a c).r=0:=by cases d<;>rfl
lemma frz_map_s (v:List W):(frz v).map W.s=v.map W.s:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change w.s :: (frz v).map W.s=_;rw [ih];rfl
lemma fLn (v:List W):(frz v).length=v.length:=by
 have:=congrArg List.length (frz_map_s v);simpa using this
lemma fMm {v:List W} {w:W} (hw:w∈frz v):∃w0∈v,w=⟨w0.s,w0.a,w0.b,w0.c,3,w0.p,w0.q,w0.sp0,w0.spN⟩:=by
 induction v with
 | nil=>simp [frz] at hw
 | cons u v ih=>
  change w∈(⟨u.s,u.a,u.b,u.c,3,u.p,u.q,u.sp0,u.spN⟩ :: frz v) at hw
  simp only [mem_cons] at hw
  rcases hw with rfl|hw
  . exact ⟨u,by simp,rfl⟩
  . obtain ⟨w0,h1,h2⟩:=ih hw;exact ⟨w0,by simp [h1],h2⟩
lemma frz_cnt (v:List W) (j:ℕ):cnt (frz v) j=cnt v j:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change fl ⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN⟩ j+cnt (frz v) j=_;rw [ih];rfl
lemma frz_rep {v:List W} {S:Finset ℕ} (h:Rep v S):Rep (frz v) S:=by
 refine ⟨?_,?_⟩<;>rw [frz_map_s];exact h.1;exact h.2
lemma frz_wok {P:List ℕ} {v:List W} (h:∀w∈v,WOk P w):∀w∈frz v,WOk P w:=by
 intro w hw;obtain ⟨w0,hw0,rfl⟩:=fMm hw
 have h0:=h w0 hw0;exact ⟨h0.pa,h0.pb,h0.ec,h0.ca,h0.cb⟩
lemma frz_good {l:ℕ} {v:List W} (h:∀w∈v,Good l w.s):∀w∈frz v,Good l w.s:=by
 intro w hw;obtain ⟨w0,hw0,rfl⟩:=fMm hw;exact h w0 hw0
lemma fWs {l:ℕ} {v:List W} (h:∀w∈v,SpOk l w):∀w∈frz v,SpOk l w:=by
 intro w hw;obtain ⟨w0,hw0,rfl⟩:=fMm hw;have h0:=h w0 hw0;exact ⟨h0.ep,h0.eq,h0.es0,h0.esN⟩
lemma m0L {v:List W} {thr:ℕ} (h:∀w∈v,w.r=0 -> w.s≤thr):max0 v≤thr:=by
 induction v with
 | nil=>simp [max0]
 | cons w v ih=>
  change (Bool.rec (motive:=λ _=>ℕ) (max0 v) (Bool.rec (motive:=λ _=>ℕ) w.s (max0 v) (ble w.s (max0 v))) (beq w.r 0):ℕ)≤thr
  have ih':=ih λ u hu=>h u (by simp [hu])
  cases hr:beq w.r 0 with
  | false=>exact ih'
  | true=>
   have hw:=h w (by simp) (eq_of_beq_eq_true hr)
   cases ble w.s (max0 v)<;>simpa using (by omega:_)
lemma m0l {v:List W} {w:W} (hw:w∈v) (hr:w.r=0):w.s≤max0 v:=by
 induction v with
 | nil=>simp at hw
 | cons u v ih=>
  change w.s≤Bool.rec (motive:=λ _=>ℕ) (max0 v) (Bool.rec (motive:=λ _=>ℕ) u.s (max0 v) (ble u.s (max0 v))) (beq u.r 0)
  simp only [mem_cons] at hw
  rcases hw with rfl|hw
  . rw [hr,beq_refl]
    cases hb:ble w.s (max0 v)
    . exact le_rfl
    . exact le_of_ble_eq_true hb
  . have ih':=ih hw
    cases beq u.r 0
    . exact ih'
    . cases hb:ble u.s (max0 v)
      . have:max0 v < u.s:=by by_contra hc;rw [ble_eq_true_of_le (by omega)] at hb;simp at hb
        change w.s≤u.s;omega
      . exact ih'
lemma max0_zero {v:List W} (h:∀w∈v,w.r≠0):max0 v=0:=
 Nat.eq_zero_of_le_zero (m0L λ w hw hr=>absurd hr (h w hw))
lemma nodeO_eq (thr:ℕ) (f:ℕ→List W→Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (hv:∀w∈v,SpOk l w) (go:(X→X→Bool)→List X→Bool):
 nodeO thr f d l m g e n z v go=go (pair (mF n e (midO thr f m g e (pred n) z v))) (v.map (mkx d l (wst d l v))):=by
 rw [← mkX_eq hv];unfold nodeO mF
 cases ble n e<;>cases ble (Nat.succ n) e<;>rfl
lemma midO_eq {thr:ℕ} {f:ℕ→List W→Bool} {m g e n z:ℕ} {v:List W} {a c:W} {da dc:Bool} {s p q x y:ℕ} (hlt:thr < s):
 midO thr f m g e n z v a c da dc s p q x y=mid f m g e n z v a c da dc s p q x y:=by
 have hb:ble s thr=false:=eq_false_iff.2 λ h=>by have:=le_of_ble_eq_true h;omega
 unfold midO;rw [hb]
lemma mFmO {thr n e:ℕ} {f:ℕ→List W→Bool} {m g n' z:ℕ} {v:List W} {a c:W} {da dc:Bool} {s p q x y:ℕ}
 (hlt:thr < s) (h:mF n e (midO thr f m g e n' z v) a c da dc s p q x y=false):
 mF n e (mid f m g e n' z v) a c da dc s p q x y=false:=by
 unfold mF at h ⊢
 cases b1:ble n e<;>cases b2:ble (Nat.succ n) e<;>simp only [b1,b2,Bool.cond_false,Bool.cond_true,f0,f1,f2,bR,midO_eq hlt] at h ⊢<;>exact h
lemma fR0 {R0 R1:ℕ→ℕ} {m T:ℕ} (hR1:∀d a b,(R1 a=0∨R1 b=0)→Al R1 d a b) {k t:ℕ} {S:Finset ℕ}
 (hl:Live R0 m T k t S) (hm:NSh m T k t (C m ({x|R1 x≠0}∪(S:Set ℕ)))):
 Live R1 m T k t S∨∃k0 d a b S1,k=k0+1∧R1 a≠0∧R1 b≠0∧Bi R0 d a b S S1∧Live R0 m T k0 t S1:=by
 induction hl with
 | stop=>exact Or.inl .stop
 | @un k t a U hl ih=>
  set Q:Set ℕ:={x|R1 x≠0} with hQ
  have hfr:a^^^m∉C m (Q∪((insert a U:Finset ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega)
   refine hl.steps.widen λ x hx=>?_
   simp only [coe_insert,mem_insert_iff,mem_coe] at hx
   rcases hx with rfl|hx
   . exact hg
   . exact Or.inl (Or.inr (by simp [hx]))
  have hfU:a^^^m∉U:=λ h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR:R1 (a^^^m)=0:=by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm':NSh m T k t (C m (Q∪((insert (a^^^m) U:Finset ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs
   refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
   rintro x ((hx|hx)|hx)
   . exact Or.inr (Or.inl (Or.inl hx))
   . simp only [coe_insert,mem_insert_iff,mem_coe] at hx
     rcases hx with rfl|hx
     . exact Or.inl rfl
     . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
   . exact Or.inr (Or.inr hx)
  rcases ih hm' with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal⟩,hl1⟩
  . exact Or.inl (.un h)
  . have nx:x≠a^^^m:=λ e=>hx (e▸hfR)
    have ny:y≠a^^^m:=λ e=>hy (e▸hfR)
    have hmV:a^^^m∈V:=by
     have:a^^^m∈insert x (insert y V):=by rw [← e1];simp
     simp at this;rcases this with h|h|h
     . exact absurd h.symm nx
     . exact absurd h.symm ny
     . exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
     ext z;by_cases hz:z=a^^^m
     . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
     . have:z∈insert (a^^^m) U↔z∈insert x (insert y V):=by rw [e1]
       simp only [mem_insert,hz,false_or,mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
       exact this
    refine Or.inr ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,hal⟩,?_⟩
    . rw [eU];ext z;simp only [mem_insert];tauto
    . ext z;simp only [mem_insert];tauto
    . refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by
       rw [insert_comm,insert_erase hmV]
      rw [this];exact hl1
 | @bi k t d0 a b U hab hal0 hl ih=>
  set Q:Set ℕ:={x|R1 x≠0} with hQ
  have hb0:Bi R0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,hal0⟩
  by_cases hW:R1 a≠0∧R1 b≠0
  . exact Or.inr ⟨k,d0,a,b,_,rfl,hW.1,hW.2,hb0,hl⟩
  have hal:Al R1 d0 a b:=hR1 _ _ _ (by by_contra hc;push Not at hc;exact hW hc)
  have hfr:op d0 a b∉C m (Q∪((insert a (insert b U):Finset ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega)
   refine hl.steps.widen λ x hx=>?_
   simp only [coe_insert,mem_insert_iff,mem_coe] at hx
   rcases hx with rfl|hx
   . exact hg
   . exact Or.inl (Or.inr (by simp [hx]))
  have hfU:op d0 a b∉U:=λ h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR:R1 (op d0 a b)=0:=by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm':NSh m T k t (C m (Q∪((insert (op d0 a b) U:Finset ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs
   refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
   rintro x ((hx|hx)|hx)
   . exact Or.inr (Or.inl (Or.inl hx))
   . simp only [coe_insert,mem_insert_iff,mem_coe] at hx
     rcases hx with rfl|hx
     . exact Or.inl rfl
     . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
   . exact Or.inr (Or.inr hx)
  rcases ih hm' with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
  . exact Or.inl (.bi hab hal h)
  . set o:=op d0 a b with ho
    have nx:x≠o:=λ e=>hx (e▸hfR)
    have ny:y≠o:=λ e=>hy (e▸hfR)
    have hmV:o∈V:=by
     have:o∈insert x (insert y V):=by rw [← e1];simp
     simp at this;rcases this with h|h|h
     . exact absurd h.symm nx
     . exact absurd h.symm ny
     . exact h
    have eU:U=insert x (insert y (V.erase o)):=by
     ext z;by_cases hz:z=o
     . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
     . have:z∈insert o U↔z∈insert x (insert y V):=by rw [e1]
       simp only [mem_insert,hz,false_or,mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
       exact this
    refine Or.inr ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
     ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
    . rw [eU];ext z;simp only [mem_insert]
      constructor<;>(rintro (h|h|h|h|h)<;>simp only [h,true_or,or_true])
    . ext z;simp only [mem_insert]
      constructor<;>(rintro (h|h|h|h)<;>simp only [h,true_or,or_true])
    . refine .bi hab hal0 ?_
      have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by
       rw [insert_comm,← ho,insert_erase hmV]
      rw [this];exact hl1
inductive LGt (R:ℕ→ℕ) (thr m T:ℕ):ℕ→ℕ→Finset ℕ→Prop
 | stop:LGt R thr m T 0 0 {T}
 | un {k t a:ℕ} {U:Finset ℕ}:LGt R thr m T k t (insert (a^^^m) U)→LGt R thr m T (k+1) (t+1) (insert a U)
 | bi {k t:ℕ} {d:Bool} {a b:ℕ} {U:Finset ℕ}:a≠b→((R a=0∨R b=0)∨thr < op d a b) →
  LGt R thr m T k t (insert (op d a b) U)→LGt R thr m T (k+1) t (insert a (insert b U))
lemma LGt.toZ0 {R:ℕ→ℕ} {thr m T k t:ℕ} {S:Finset ℕ} (h:LGt R thr m T k t S):Live Z0 m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab _ _ ih=>exact .bi hab (al0 _ _ _) ih
lemma LGt.mono {R:ℕ→ℕ} {t1 t2 m T k t:ℕ} {S:Finset ℕ} (h:LGt R t2 m T k t S) (hle:t1≤t2):LGt R t1 m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi _ _ d _ _ _ hab hg _ ih=>exact .bi (d:=d) hab (hg.imp id λ hh=>by omega) ih
lemma Live.toGt {R:ℕ→ℕ} (hR:RR R) {thr m T k t:ℕ} {S:Finset ℕ} (h:Live R m T k t S):LGt R thr m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi k t d a b U hab hal _ ih=>
  refine .bi hab (Or.inl ?_) ih
  by_contra hc;push Not at hc;exact hR d a b hc.1 hc.2 hal
lemma Live.toGt0 {R:ℕ→ℕ} {m T k t:ℕ} {S:Finset ℕ} (hl:Live Z0 m T k t S)
 (hm:NSh m T k t (C m S)):LGt R 0 m T k t S:=by
 induction hl with
 | stop=>exact .stop
 | @un k t a U hl ih=>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩
  exact .un (ih (hu.min hl hm).2)
 | @bi k t d a b U hab hal hl ih=>
  have hb:Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩
  have h0:op d a b≠0:=λ e=>hb.fresh hl hm (by rw [e];simp [C])
  exact .bi hab (Or.inr (by omega)) (ih (hb.min hl hm).2)
lemma fGt {R:ℕ→ℕ} (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0)→Al R d a b) {thr m T:ℕ}
 {k t:ℕ} {S:Finset ℕ} (hl:LGt R thr m T k t S)
 (hm:NSh m T k t (C m ({x|R x≠0}∪(S:Set ℕ)))):
 Live R m T k t S∨∃k0 d a b S1,k=k0+1∧R a≠0∧R b≠0∧thr < op d a b ∧
  Bi Z0 d a b S S1∧LGt R (op d a b) m T k0 t S1:=by
 induction hl with
 | stop=>exact Or.inl .stop
 | @un k t a U hl ih=>
  set Q:Set ℕ:={x|R x≠0} with hQ
  have hfr:a^^^m∉C m (Q∪((insert a U:Finset ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega)
   refine hl.toZ0.steps.widen λ x hx=>?_
   simp only [coe_insert,mem_insert_iff,mem_coe] at hx
   rcases hx with rfl|hx
   . exact hg
   . exact Or.inl (Or.inr (by simp [hx]))
  have hfU:a^^^m∉U:=λ h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR:R (a^^^m)=0:=by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm':NSh m T k t (C m (Q∪((insert (a^^^m) U:Finset ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs
   refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
   rintro x ((hx|hx)|hx)
   . exact Or.inr (Or.inl (Or.inl hx))
   . simp only [coe_insert,mem_insert_iff,mem_coe] at hx
     rcases hx with rfl|hx
     . exact Or.inl rfl
     . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
   . exact Or.inr (Or.inr hx)
  rcases ih hm' with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt,⟨hxy,V,e1,rfl,hal⟩,hl1⟩
  . exact Or.inl (.un h)
  . have nx:x≠a^^^m:=λ e=>hx (e▸hfR)
    have ny:y≠a^^^m:=λ e=>hy (e▸hfR)
    have hmV:a^^^m∈V:=by
     have:a^^^m∈insert x (insert y V):=by rw [← e1];simp
     simp at this;rcases this with h|h|h
     . exact absurd h.symm nx
     . exact absurd h.symm ny
     . exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
     ext z;by_cases hz:z=a^^^m
     . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
     . have:z∈insert (a^^^m) U↔z∈insert x (insert y V):=by rw [e1]
       simp only [mem_insert,hz,false_or,mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
       exact this
    refine Or.inr ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,hgt,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,hal⟩,?_⟩
    . rw [eU];ext z;simp only [mem_insert];tauto
    . ext z;simp only [mem_insert];tauto
    . refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by
       rw [insert_comm,insert_erase hmV]
      rw [this];exact hl1
 | @bi k t d0 a b U hab hgt0 hl ih=>
  set Q:Set ℕ:={x|R x≠0} with hQ
  have hb0:Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,al0 _ _ _⟩
  have hfr:op d0 a b∉C m (Q∪((insert a (insert b U):Finset ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega)
   refine hl.toZ0.steps.widen λ x hx=>?_
   simp only [coe_insert,mem_insert_iff,mem_coe] at hx
   rcases hx with rfl|hx
   . exact hg
   . exact Or.inl (Or.inr (by simp [hx]))
  have hfU:op d0 a b∉U:=λ h=>hfr (Or.inl (Or.inr (by simp [h])))
  have hfR:R (op d0 a b)=0:=by by_contra h;exact hfr (Or.inl (Or.inl h))
  have hm':NSh m T k t (C m (Q∪((insert (op d0 a b) U:Finset ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs
   refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
   rintro x ((hx|hx)|hx)
   . exact Or.inr (Or.inl (Or.inl hx))
   . simp only [coe_insert,mem_insert_iff,mem_coe] at hx
     rcases hx with rfl|hx
     . exact Or.inl rfl
     . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
   . exact Or.inr (Or.inr hx)
  by_cases hW:R a≠0∧R b≠0
  . have hlt0:thr < op d0 a b:=hgt0.resolve_left (by push Not;exact hW)
    rcases ih hm' with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    . exact Or.inr ⟨k,d0,a,b,_,rfl,hW.1,hW.2,hlt0,hb0,h.toGt hR⟩
    . have hne_o:op d x y≠op d0 a b:=by
       intro e
       have hb1:Bi Z0 d x y (insert (op d0 a b) U) (insert (op d x y) V):=⟨hxy,V,e1,rfl,hal'⟩
       exact hb1.fresh hl1.toZ0 (hm'.mono (Cm_ subset_union_right)) (sC _ _ (by rw [e];simp))
      rcases lt_or_gt_of_ne hne_o with hlt|hgt
      . set o:=op d0 a b with ho
        have nx:x≠o:=λ e=>hx (e▸hfR)
        have ny:y≠o:=λ e=>hy (e▸hfR)
        have hmV:o∈V:=by
         have:o∈insert x (insert y V):=by rw [← e1];simp
         simp at this;rcases this with h|h|h
         . exact absurd h.symm nx
         . exact absurd h.symm ny
         . exact h
        have eU:U=insert x (insert y (V.erase o)):=by
         ext z;by_cases hz:z=o
         . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
         . have:z∈insert o U↔z∈insert x (insert y V):=by rw [e1]
           simp only [mem_insert,hz,false_or,mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
           exact this
        refine Or.inr ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
         ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
        . rw [eU];ext z;simp only [mem_insert]
          constructor<;>(rintro (h|h|h|h|h)<;>simp only [h,true_or,or_true])
        . ext z;simp only [mem_insert]
          constructor<;>(rintro (h|h|h|h)<;>simp only [h,true_or,or_true])
        . refine .bi (d:=d0) hab (Or.inr hlt) ?_
          have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by
           rw [insert_comm,← ho,insert_erase hmV]
          rw [this];exact hl1
      . refine Or.inr ⟨k0+1,d0,a,b,insert (op d0 a b) U,rfl,hW.1,hW.2,hlt0,hb0,?_⟩
        rw [e1]
        exact .bi (d:=d) hxy (Or.inr hgt) (hl1.mono (le_of_lt hgt))
  . have hW':R a=0∨R b=0:=by by_contra hc;push Not at hc;exact hW hc
    have hal:Al R d0 a b:=hR2 _ _ _ hW'
    rcases ih hm' with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    . exact Or.inl (.bi hab hal h)
    . set o:=op d0 a b with ho
      have nx:x≠o:=λ e=>hx (e▸hfR)
      have ny:y≠o:=λ e=>hy (e▸hfR)
      have hmV:o∈V:=by
       have:o∈insert x (insert y V):=by rw [← e1];simp
       simp at this;rcases this with h|h|h
       . exact absurd h.symm nx
       . exact absurd h.symm ny
       . exact h
      have eU:U=insert x (insert y (V.erase o)):=by
       ext z;by_cases hz:z=o
       . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
       . have:z∈insert o U↔z∈insert x (insert y V):=by rw [e1]
         simp only [mem_insert,hz,false_or,mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
         exact this
      refine Or.inr ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
       ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
      . rw [eU];ext z;simp only [mem_insert]
        constructor<;>(rintro (h|h|h|h|h)<;>simp only [h,true_or,or_true])
      . ext z;simp only [mem_insert]
        constructor<;>(rintro (h|h|h|h)<;>simp only [h,true_or,or_true])
      . refine .bi (d:=d0) hab (Or.inl hW') ?_
        have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by
         rw [insert_comm,← ho,insert_erase hmV]
        rw [this];exact hl1
lemma fRb {R0 R1:ℕ→ℕ} {m T:ℕ} (hR1:∀d a b,(R1 a=0∨R1 b=0)→Al R1 d a b)
 {k t:ℕ} {d0:Bool} {a b:ℕ} {S S1:Finset ℕ}
 (hba:R1 a=0∨R1 b=0) (hb:Bi R0 d0 a b S S1) (hl:Live R0 m T k t S1)
 (hm:NSh m T (k+1) t (C m ({x|R1 x≠0}∪(S:Set ℕ)))):
 Live R1 m T k t S1∨∃k0 d x y S',k+1=k0+1∧R1 x≠0∧R1 y≠0∧Bi R0 d x y S S'∧Live R0 m T k0 t S':=by
 obtain ⟨hab,U,rfl,rfl,hal0⟩:=hb
 set Q:Set ℕ:={x|R1 x≠0} with hQ
 have hfr:op d0 a b∉C m (Q∪((insert a (insert b U):Finset ℕ):Set ℕ)):=by
  intro hg;apply hm k t (by omega) (by omega) (by omega)
  refine hl.steps.widen λ x hx=>?_
  simp only [coe_insert,mem_insert_iff,mem_coe] at hx
  rcases hx with rfl|hx
  . exact hg
  . exact Or.inl (Or.inr (by simp [hx]))
 have hfU:op d0 a b∉U:=λ h=>hfr (Or.inl (Or.inr (by simp [h])))
 have hfR:R1 (op d0 a b)=0:=by by_contra h;exact hfr (Or.inl (Or.inl h))
 have hm':NSh m T k t (C m (Q∪((insert (op d0 a b) U:Finset ℕ):Set ℕ))):=by
  intro q u hu hq hqt hs
  refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
  rintro x ((hx|hx)|hx)
  . exact Or.inr (Or.inl (Or.inl hx))
  . simp only [coe_insert,mem_insert_iff,mem_coe] at hx
    rcases hx with rfl|hx
    . exact Or.inl rfl
    . exact Or.inr (Or.inl (Or.inr (by simp [hx])))
  . exact Or.inr (Or.inr hx)
 rcases fR0 hR1 hl hm' with h|⟨k0,d,x,y,S2,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
 . exact Or.inl h
 . set o:=op d0 a b with ho
   have nx:x≠o:=λ e=>hx (e▸hfR)
   have ny:y≠o:=λ e=>hy (e▸hfR)
   have hmV:o∈V:=by
    have:o∈insert x (insert y V):=by rw [← e1];simp
    simp at this;rcases this with h|h|h
    . exact absurd h.symm nx
    . exact absurd h.symm ny
    . exact h
   have eU:U=insert x (insert y (V.erase o)):=by
    ext z;by_cases hz:z=o
    . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
    . have:z∈insert o U↔z∈insert x (insert y V):=by rw [e1]
      simp only [mem_insert,hz,false_or,mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
      exact this
   refine Or.inr ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
    ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
   . rw [eU];ext z;simp only [mem_insert]
     constructor<;>(rintro (h|h|h|h|h)<;>simp only [h,true_or,or_true])
   . ext z;simp only [mem_insert]
     constructor<;>(rintro (h|h|h|h)<;>simp only [h,true_or,or_true])
   . refine .bi hab hal0 ?_
     have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by
      rw [insert_comm,← ho,insert_erase hmV]
     rw [this];exact hl1
lemma cUB {R0:ℕ→ℕ} {m T a k t:ℕ} {d':Bool} {x y:ℕ} {S S1 S2:Finset ℕ}
 (hu:Un m a S S1) (hfS:a^^^m∉S) (nx:x≠a^^^m) (ny:y≠a^^^m)
 (hb:Bi R0 d' x y S1 S2) (hl:Live R0 m T k t S2):
 ∃S',Bi R0 d' x y S S'∧Live R0 m T (k+1) (t+1) S':=by
 obtain ⟨U,eS,eS1⟩:=hu
 obtain ⟨hxy,V,e1,e2,hal'⟩:=hb
 have hfU:a^^^m∉U:=λ h=>hfS (by rw [eS];simp [h])
 have hmV:a^^^m∈V:=by
  have:a^^^m∈insert x (insert y V):=by rw [← e1,eS1];simp
  simp at this;rcases this with h|h|h
  . exact absurd h.symm nx
  . exact absurd h.symm ny
  . exact h
 have eU:U=insert x (insert y (V.erase (a^^^m))):=by
  ext z;by_cases hz:z=a^^^m
  . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
  . have:z∈insert (a^^^m) U↔z∈insert x (insert y V):=by rw [← eS1,e1]
    simp only [mem_insert,hz,false_or,mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢
    exact this
 refine ⟨insert a (insert (op d' x y) (V.erase (a^^^m))),
  ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,hal'⟩,?_⟩
 . rw [eS,eU];ext z;simp only [mem_insert];tauto
 . ext z;simp only [mem_insert];tauto
 . refine .un ?_
   have:insert (a^^^m) (insert (op d' x y) (V.erase (a^^^m)))=insert (op d' x y) V:=by
    rw [insert_comm,insert_erase hmV]
   rw [this,← e2];exact hl
lemma StOk.frz {bs:Bool} {k t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk bs P T l k t z v S):StOk bs P T l k t z (frz v) S:=by
 obtain ⟨b,h1,h2,h3⟩:=hs.bud
 refine ⟨frz_rep hs.rep,frz_wok hs.wok,frz_good hs.good,fWs hs.spok,b,h1,h2,?_⟩
 rw [h3];exact pCg λ j _=>by rw [frz_cnt]
lemma mvf (F:ℕ→ℕ→ℕ→List W→Bool) (l m g k t z:ℕ) (v:List W) (y:ℕ) (h:mv F l m g k t z v y=false):
 node (F (k-1) t) (pos' t) l m g (k-t-y) v.length z v pN_=false ∧
 ∀s,t=s+1 -> ntC false (pos' s) l (λ q z v=>tst (pos' s) l (k-s) v (λ y=>
  bif node (F (k-2) s) (pos' s) l m g (k-1-s-y) v.length z v (pP_ q) then true
  else prd s (λ s=>ntC false (pos' s) l (λ q' z v=>tst (pos' s) l (k-1-s) v (λ y=>
   node (F (k-3) s) (pos' s) l m g (k-2-s-y) v.length z v (pQ_ q q')))
   m g (k-1-s-y) v.length z (q+1) v))) m g (k-s-y) v.length z 0 (frz v)=false:=by
 change (Bool.rec (motive:=λ _=>Bool) (prd t (λ s=>(λ v'=>ntC false (pos s) l (λ q z v=>tst (pos s) l (k-s) v (λ y=>
  (Bool.rec (motive:=λ _=>Bool) (prd s (λ s=>ntC false (pos s) l (λ q' z v=>tst (pos s) l (k-1-s) v (λ y=>
   node (F (k-3) s) (pos s) l m g (k-2-s-y) v.length z v (pQ_ q q')))
   m g (k-1-s-y) v.length z (q+1) v)) true
   (node (F (k-2) s) (pos s) l m g (k-1-s-y) v.length z v (pP_ q)):Bool))) m g (k-s-y) v.length z 0 v')
  (frz v))) true
  (node (F (k-1) t) (pos t) l m g (k-t-y) v.length z v pN_):Bool)=false at h
 simp only [bR,psE] at h
 cases h1:node (F (k-1) t) (pos' t) l m g (k-t-y) v.length z v pN_ with
 | true=>rw [h1] at h;simp at h
 | false=>
  rw [h1,Bool.cond_false] at h
  refine ⟨rfl,?_⟩
  rintro s rfl
  dsimp only [prd] at h
  cases hp:pos' s<;>simp only [hp,cond_true,cond_false] at h ⊢<;>exact h
lemma NK.sizeB {m T k k' t:ℕ} {S S1:Finset ℕ} {d:Bool} {a b n y:ℕ} (hn:S.card=n) (hm:Min R m T (k'+1) t S) (hk:k'+1≤k)
 (hb:Bi R d a b S S1) (hl:Live R m T k' t S1) (hy:y=0∨(y=1∧n+t=k∧NK R m T (k'+1) t S)):S1.card≤k-t-y:=by
 have hs:=(hb.min hl hm.2).size.1
 rcases hy with rfl|⟨rfl,h1,h2⟩
 . omega
 . have:=h2.1 d a b S1 k' rfl hb hl;omega
lemma NK.sizeU {m T k k' t:ℕ} {S S1:Finset ℕ} {a n y:ℕ} (hn:S.card=n) (hm:Min R m T (k'+1) (t+1) S) (hk:k'+1≤k)
 (hb:Un m a S S1) (hl:Live R m T k' t S1) (hy:y=0∨(y=1∧n+(t+1)=k∧NK R m T (k'+1) (t+1) S)):S1.card≤k-t-y:=by
 have hs:=(hb.min hl hm.2).size.1
 rcases hy with rfl|⟨rfl,h1,h2⟩
 . omega
 . have:=h2.2 a S1 k' t rfl rfl hb hl;omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nB {bs:Bool} {f:ℕ→List W→Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
 {go:(X0→X0→Bool)→List X0→Bool}
 (hs:StOk bs P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' x y S S') (hl:Live R m T k' t S')
 (hgo:∀h xs,go h xs=false→∀a c:W,a∈v -> c∈v -> a.s=x -> c.s=y -> xs=v.map (mkx d l (wst d l v)) →
  h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false∨h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
 (hp:node f d l m g e n z v go=false):∃z' r,f z' r=false∧StOk bs P T l k t z' r S'∧∀w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw [node_eq _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h|h
 . obtain ⟨z',r,h1,h2,h3⟩:=gSd X hs hm hk hd hn hSe hb hl ha hc h
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWs2],by rw [e,opW_r]⟩) id⟩
 . obtain ⟨z',r,h1,h2,h3⟩:=gSd X hs hm hk hd hn hSe hb.symm hl hc ha h
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWs2,opC],by rw [e,opW_r]⟩) id⟩
lemma gSO {bs:Bool} {thr:ℕ} {f:ℕ→List W→Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {a c:W} {d':Bool}
 (hs:StOk bs P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' a.s c.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hc:c∈v)
 (hlt:thr < (opW d' a c).s)
 (hp:pair (mF n e (midO thr f m g e (pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false):
 ∃z' r,f z' r=false∧StOk bs P T l k t z' r S'∧∀w∈r,w=opW d' a c∨w∈v:=
 gSm X (nr:=0) hs hm hk hd hn hSe hb hl ha hc (mFmO hlt (pF0 (hs.spok a ha) (hs.spok c hc) hp d'))
lemma nOb {bs:Bool} {thr:ℕ} {f:ℕ→List W→Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
 {go:(X0→X0→Bool)→List X0→Bool}
 (hs:StOk bs P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' x y S S') (hl:Live R m T k' t S') (hlt:thr < op d' x y)
 (hgo:∀h xs,go h xs=false→∀a c:W,a∈v -> c∈v -> a.s=x -> c.s=y -> xs=v.map (mkx d l (wst d l v)) →
  h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false∨h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
 (hp:nodeO thr f d l m g e n z v go=false):∃z' r,f z' r=false∧StOk bs P T l k t z' r S'∧∀w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw [nodeO_eq _ _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h|h
 . obtain ⟨z',r,h1,h2,h3⟩:=gSO X hs hm hk hd hn hSe hb hl ha hc (by rw [oWs2];exact hlt) h
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWs2],by rw [e,opW_r]⟩) id⟩
 . obtain ⟨z',r,h1,h2,h3⟩:=gSO X hs hm hk hd hn hSe hb.symm hl hc ha (by rw [oWs2,opC];exact hlt) h
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWs2,opC],by rw [e,opW_r]⟩) id⟩
lemma mvs {R:ℕ→ℕ} (hR:RR R) {F:ℕ→ℕ→ℕ→List W→Bool}
 (hF:∀{R':ℕ→ℕ},RR R'→∀(k t z:ℕ) (v:List W) (S:Finset ℕ),F k t z v=false→StOk false P T l k t z v S→Cod R' v→∀k'≤k,¬ Min R' m T k' t S)
 {k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk false P T l k t z v S) (hcod:Cod R v) (hlen:2≤v.length)
 (h:mv F l m g k t z v y=false):∀k'≤k,Min R m T k' t S→(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S))→False:=by
 intro k' hk hm hy
 obtain ⟨hA,hN⟩:=mvf F l m g k t z v y h
 have hcard:=hs.rep.card
 have codB:∀{R':ℕ→ℕ} {v r:List W} {o:ℕ},Cod R' v→(∀w∈r,(w.s=o∧w.r=0)∨w∈v)→Cod R' r:=by
  intro R' v r o hv hr w hw
  rcases hr w hw with ⟨_,h⟩|h
  . exact Or.inl h
  . exact hv w h
 have codU:∀{R':ℕ→ℕ} {v r:List W} {a:W},Cod R' v→(∀w∈r,w=notW l m a∨w∈v)→Cod R' r:=by
  intro R' v r o hv hr w hw
  rcases hr w hw with h|h
  . exact Or.inl (by rw [h];rfl)
  . exact hv w h
 have hnoBi:∀{k0:ℕ} {d:Bool} {a b:ℕ} {S1:Finset ℕ},k'=k0+1→Bi R d a b S S1→Live R m T k0 t S1→False:=by
  intro k0 d a b S1 hk' hb hl
  subst hk'
  obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
  obtain ⟨z',r,hf,hst,hmem⟩:=nB X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (λ h xs hp a c ha hc hax hcy hxs=>by
   subst hxs
   refine pNf hp (mem_map_of_mem ha) (mem_map_of_mem hc) ?_ ?_
   . intro e
     have:a.s=c.s:=congrArg X0s e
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
 let R1:ℕ→ℕ:=λ x=>if x∈S then 3 else 0
 have hR1:RR R1:=by
  intro d' x y hx hy hal
  have hx':x∈S:=by by_contra h';simp [R1,h'] at hx
  have hy':y∈S:=by by_contra h';simp [R1,h'] at hy
  simp only [Al,R1,if_pos hx',if_pos hy'] at hal
  cases d'<;>simp at hal
 have hR1_2:∀d' x y,(R1 x=0∨R1 y=0)→Al R1 d' x y:=by
  intro d' x y hxy;unfold Al;rcases hxy with h|h<;>rw [h]<;>cases d'<;>simp
 have hcodF:Cod R1 (frz v):=by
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
   have hmW1:NSh m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S1:Set ℕ))):=by
    intro q u hu' hq hqt hsol
    refine hm.2 (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (sC _ _ (by simpa using hu.sub.1)) (hsol.widen ?_))
    rintro x ((hx|hx)|hx)
    . have hxS:x∈S:=by by_contra h';simp [R1,h'] at hx
      exact Or.inr (Or.inl hxS)
    . have hsub:=hu.sub.2 hx;simp only [mem_insert] at hsub
      rcases hsub with rfl|hsub
      . exact Or.inl rfl
      . exact Or.inr (Or.inl hsub)
    . exact Or.inr (Or.inr hx)
   have hba:R1 (a^^^m)=0∨R1 c=0:=Or.inl (by simp [R1,hfS])
   rcases fRb hR1_2 hba hb hl hmW1 with hl'|⟨k1,d',x,y,S1',hk1,hx,hy',hb1,hl1'⟩
   . have hb1:Bi R1 d (a^^^m) c S1 S2:=by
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
     rw [cond_eq_ite] at hf1
     split_ifs at hf1 with hf2
     rw [Bool.not_eq_true] at hf2
     obtain ⟨z',r,hf,hst,hmem⟩:=nB X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb1 hl' hy1) hb1 hl' (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact Or.inl (pPf (by rw [map_map];simpa [Function.comp_def,mkx] using hst1.rep.1) hp (mem_map_of_mem ha) hax (mem_map_of_mem hc) (λ e=>hb1.1 (by rw [← hcy,← e];rfl)))) hf2
     exact hF hR1 _ _ _ _ _ hf hst (codB (codU hcodF hmem1) hmem) k0 (by simpa using hk) (hb1.min hl' hm1.2)
   . have hxS:x∈S:=by by_contra h';simp [R1,h'] at hx
     have hyS:y∈S:=by by_contra h';simp [R1,h'] at hy'
     obtain ⟨S',hbC,hlC⟩:=cUB hu hfS (λ e=>hfS (e▸hxS)) (λ e=>hfS (e▸hyS)) hb1 hl1'
     exact hnoBi (by omega) hbC hlC
 . obtain ⟨k,rfl⟩:∃j,k=j+3:=⟨k-3,by omega⟩
   have hl1:=hb.live hl
   have hl2:=hu'.live hl1
   have hfS:a^^^m∉S:=λ h=>hu.fresh hl2 hm.2 (sC _ _ (by simpa using h))
   have hfS1:a'^^^m∉S1:=λ h=>hu'.fresh hl1 (hu.min hl2 hm.2).2 (sC _ _ (by simpa using h))
   have hfS':a'^^^m∉S:=by
    intro hmem
    have hne_a:a'^^^m≠a:=by
     intro eq;apply hne
     have:=congrArg (·^^^m) eq
     rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at this
     exact this
    obtain ⟨U,eS,eS1⟩:=hu
    rw [eS,mem_insert] at hmem
    rcases hmem with h1|h1
    . exact hne_a h1
    . exact hfS1 (by rw [eS1];simp [h1])
   have hmW2:NSh m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S2:Set ℕ))):=by
    intro q u hu1 hq hqt hsol
    refine hm.2 (q+2) (u+2) (by omega) (by omega) (by omega)
     (.un (a:=a) (sC _ _ (by simpa using hu.sub.1))
      (.un (a:=a') (by
       have h1:=hu.sub.2 hu'.sub.1;simp only [mem_insert] at h1
       rcases h1 with rfl|h1
       . exact Or.inl rfl
       . exact Or.inr (sC _ _ (by simpa using h1))) (hsol.widen ?_)))
    rintro x ((hx|hx)|hx)
    . have hxS:x∈S:=by by_contra h';simp [R1,h'] at hx
      exact Or.inr (Or.inr (Or.inl hxS))
    . have hsub2:=hu'.sub.2 hx;simp only [mem_insert] at hsub2
      rcases hsub2 with rfl|hsub2
      . exact Or.inl rfl
      . have hsub1:=hu.sub.2 hsub2;simp only [mem_insert] at hsub1
        rcases hsub1 with rfl|hsub1
        . exact Or.inr (Or.inl rfl)
        . exact Or.inr (Or.inr (Or.inl hsub1))
    . exact Or.inr (Or.inr (Or.inr hx))
   have hba:R1 (a^^^m)=0∨R1 (a'^^^m)=0:=Or.inl (by simp [R1,hfS])
   rcases fRb hR1_2 hba hb hl hmW2 with hl'|⟨k1,d',x,y,S2',hk1,hx,hy',hb2,hl2'⟩
   . have hb1:Bi R1 d (a^^^m) (a'^^^m) S2 S3:=by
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
     rw [cond_eq_ite] at hf1
     split_ifs at hf1 with hf2
     obtain ⟨wa',hwa',rfl⟩:=hst1.rep.mem.1 hu'.sub.1
     obtain ⟨z2,r2,hf3,hst2,hmem2⟩:=nCs X (k:=k+1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' (hb1.live hl') hy1) hu' (hb1.live hl') hwa' (by omega) hf1
     have hm2:Min R1 m T (k0+1) t0 S2:=⟨hb1.live hl',(hu'.min (hb1.live hl') hm1.2).2⟩
     obtain ⟨y2,hF3,hy2⟩:=tsS X hst2 hm2 (by omega)
     have hf3:=(hF3 _).symm.trans hf3
     beta_reduce at hf3
     obtain ⟨z',r,hf,hst,hmem⟩:=nB X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb1 hl' hy2) hb1 hl' (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact Or.inl (pQf (by rw [map_map];simpa [Function.comp_def,mkx] using hst2.rep.1) hp (mem_map_of_mem ha) hax (mem_map_of_mem hc) hcy)) hf3
     exact hF hR1 _ _ _ _ _ hf hst (codB (codU (codU hcodF hmem1) hmem2) hmem) k0 (by simpa using hk) (hb1.min hl' hm2.2)
   . have hxS:x∈S:=by by_contra h';simp [R1,h'] at hx
     have hyS:y∈S:=by by_contra h';simp [R1,h'] at hy'
     obtain ⟨S1',hb1',hl1'⟩:=cUB hu' hfS1 (λ e=>hfS' (e▸hxS)) (λ e=>hfS' (e▸hyS)) hb2 hl2'
     obtain ⟨S',hbC,hlC⟩:=cUB hu hfS (λ e=>hfS (e▸hxS)) (λ e=>hfS (e▸hyS)) hb1' hl1'
     exact hnoBi (by omega) hbC hlC
theorem ls0:∀(fuel:ℕ) {R:ℕ→ℕ},RR R→∀(k t z:ℕ) (v:List W) (S:Finset ℕ),look l m g fuel k t z v=false→StOk false P T l k t z v S→Cod R v →
 ∀k'≤k,¬ Min R m T k' t S:=by
 intro fuel
 induction fuel with
 | zero=>intro R _ k t z v S h;simp [look] at h
 | succ fuel ih=>
  intro R hR k t z v S h hs hcod k' hk hm
  change (Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (k+1-t) v (λ y=>mv (look l m g fuel) l m g k t z v y)) true (ble v.length 1):Bool)=false at h
  rw [bR,psE] at h
  cases h0:ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false=>
   rw [h0,cond_false] at h
   have hlen:2≤v.length:=by
    by_contra hc
    rw [ble_eq_true_of_le (by omega)] at h0;simp at h0
   obtain ⟨y,hFy,hyk⟩:=tsS X hs hm hk
   have hy:=(hFy _).symm.trans h
   beta_reduce at hy
   exact mvs X hR (λ hR'=>ih hR') hs hcod hlen hy k' hk hm hyk
end sound
lemma NK.toR {m T k t:ℕ} {S:Finset ℕ} (h:NK Z0 m T k t S):NK R m T k t S:=
 ⟨λ d a b S1 k0 e hb hl=>h.1 d a b S1 k0 e (hb.rel λ d a b _=>al0 d a b) (hl.rel λ d a b _=>al0 d a b),
  λ a S1 k0 t0 e e' hu hl=>h.2 a S1 k0 t0 e e' hu (hl.rel λ d a b _=>al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma oSd {R:ℕ→ℕ} (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0)→Al R d a b) {K:ℕ} {f:ℕ→ℕ→ℕ→List W→Bool}
 (hF:∀(k t z:ℕ) (v:List W) (S:Finset ℕ),f k t z v=false→StOk false P T l k t z v S→(∀w∈v,w.r=R w.s) →
  ∀k'≤k,LGt R (max0 v) m T k' t S→NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))→False)
 {k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk false P T l k t z v S) (hcod:∀w∈v,w.r=R w.s) (hlen:2≤v.length)
 {k':ℕ} (hk:k'≤k) (hl:LGt R (max0 v) m T k' t S) (hmW:NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ))))
 (hy:y=0∨(y=1∧v.length+t=k∧NK Z0 m T k' t S))
 (h2:mv (look l m g K) l m g k t z v y=false)
 (h1:∀(k0:ℕ) (d:Bool) (a b:ℕ) (S1:Finset ℕ),k'=k0+1→R a≠0→R b≠0 -> max0 v < op d a b →
  Bi Z0 d a b S S1→Live Z0 m T k0 t S1 →
  ∃z' r,f (k-1) t z' r=false∧StOk false P T l (k-1) t z' r S1∧∀w∈r,(w.s=op d a b∧w.r=0)∨w∈v):False:=by
 have hmin:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (Cm_ subset_union_right)⟩
 rcases fGt hR hR2 hl hmW with hlR|⟨k0,d,a,b,S1,rfl,ha,hb',hlt,hb,hl1⟩
 . exact mvs X hR (λ hR'=>ls0 X K hR') hs (λ w hw=>Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR,hmin.2⟩ (hy.imp id λ ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 . obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
   obtain ⟨z',r,hf,hst,hmem⟩:=h1 k0 d a b S1 rfl ha hb' hlt hb hl1.toZ0
   have hfr:R (op d a b)=0:=by
    by_contra hne
    refine hmW k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen λ x hx=>?_)
    have hx':=hb.sub.2.2 hx
    simp only [mem_insert] at hx'
    rcases hx' with rfl|hx'
    . exact Or.inl (Or.inl hne)
    . exact Or.inl (Or.inr hx')
   have hmaxr:max0 r≤op d a b:=m0L λ w hw hr0=>by
    rcases hmem w hw with ⟨e1,_⟩|hwv
    . omega
    . have hle:w.s≤max0 v:=m0l hwv hr0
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
       simp only [mem_insert] at hx'
       rcases hx' with rfl|hx'
       . exact Or.inl rfl
       . exact Or.inr (Or.inl (Or.inr hx'))
     . exact Or.inr (Or.inr hx)
lemma or_false' {a b:Bool} (h:(Bool.rec (motive:=λ _=>Bool) b true a:Bool)=false):a=false∧b=false:=by
 clear X
 cases a<;>simp_all
theorem l1s {R:ℕ→ℕ} (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0)→Al R d a b) {K:ℕ}:∀(fuel k t z:ℕ) (v:List W) (S:Finset ℕ),
 lk1 l m g K fuel k t z v=false→StOk false P T l k t z v S→(∀w∈v,w.r=R w.s) →
  ∀k'≤k,LGt R (max0 v) m T k' t S→NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))→False:=by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;simp [lk1] at h
 | succ fuel ih=>
  intro k t z v S h hs hcod k' hk hl hmW
  change (Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (k+1-t) v (λ y=>Bool.rec (motive:=λ _=>Bool) (mv (look l m g K) l m g k t z v y) true
   (nodeO (max0 v) (lk1 l m g K fuel (k-1) t) (pos t) l m g (k-t-y) v.length z v pS_))) true (ble v.length 1):Bool)=false at h
  rw [bR,psE] at h
  cases h0:ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false=>
   rw [h0,cond_false] at h
   have hlen:2≤v.length:=by
    by_contra hc
    rw [ble_eq_true_of_le (by omega)] at h0;simp at h0
   have hmin:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (Cm_ subset_union_right)⟩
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
    have har:wa.r≠0:=by rw [hcod wa hwa,hax];exact ha
    have hcr:wc.r≠0:=by rw [hcod wc hwc,hcy];exact hb'
    exact pAny hp (fsm (mem_map_of_mem hwa) har) (fsm (mem_map_of_mem hwc) hcr) (λ e=>hb.1 (by rw [← hax,← hcy];exact congrArg X0s e))) hy1
end sound
def rawP:List ℕ:=[0x3ffe0000fff80001800000007ffc603877fe000028c6146320482938526020a1e228b0a22145c28b0a2c00000000000000004f7247dcbf721f72fdc3eeac8ddd1bb8feeb25cb8f71ee200070003b06d7ffefff835fffb7ffc0003fff7ffdfffaaaaaaaaaaaaaaaa,0x3ff80001ffe0003ffc407ff8fff0001018307fe000057402ba0461254c8ada3095a2457515ce2b8457515d40000000000000000b5b49d6d55b4f5b556deb625376c6ddb27694c58b5b6b68fff07ff8370d0000fffb8400037ffdfff80007ffdfffcccccccccccccccc,0x1ffe18000000c0000003ffd030000fff7ffc0c03700000150580c2c50a82867108c5621306858217442e885821780000000000000000d8d0ca3468d668d1a34f1a899a343569d5a0689b98d31aa00007ffb87617ffe0003b000030001fffbfff0001ffff0f0f0f0f0f0f0f0,0x1ffec0000000dffefff8000037ffa00000000db8000000159a0a8d000cd8988131064a6c409a026984d309a626800000000000000000e2e610b982e6b2e6cb945c01a3b9467219c26dd122e45cafff70000076c00000003b5fff80001fffbfff7ffc000ff00ff00ff00ff00,0x1ffedbffbffe00000000000037ffafff7ffd600000000015e38cf1c76000e0e1c1c76b8f86e3e38e071c0e3838e00000000000000000f306dcc1f300c3070c186001b3c167839e0b0100330660afff77ffbb00000000003b5fffb7ffc00000000000000ffff0000ffff0000,0x1ffedbffbffedffefffbffd5800000000000000000000015fc0efe066edaff01fe0003f000fc03f007e00fc03f000000000000000000fc06df01fc06fc07f01f80ac3c007803e00000023c0780afff77ffbb76d7ffefff8000000000000000000000000ffffffff00000000]
def xw (e:ℕ×ℕ):ℕ:=rawP.getD e.1 0|||rawP.getD e.2 0
def rawL (E:List (ℕ×ℕ)):List ℕ:=rawP ++ E.map xw
def six:List (ℕ×ℕ):=[]
def rawG:List ℕ:=rawL six
def FPM:ℕ:=2 ^ 64-1
def FULL:ℕ:=2 ^ NN-1
def TG:ℕ:=0xfff6dffdfff6fff7ffdffeadbffd7ffbffeb6ddbbff7feafff77ffbb76d7ffefffbb5fffb7ffdfffbfff7ffdfffeee8e8a8ea88e880
def kmG0:Array Nat:=#[0x0,0x4f7247ddfff21f77ffc3eeac8ddd1bbbffeb25cbbff1ee214670a33b06d7ffefff835fffb7ffc5113fff7ffdfffaaaaaaaaaaaaaaaa,0xb5b49ffd55b4fff556dffe253ffc7ffb27694c58bff6b68fff07ff8370d2a64fffb84ad137ffdfff95c27ffdfffcccccccccccccccc,0x1ffff3ffffffffffffff4fd7fffffcef63bdffff57ffffffffffde9d7ffefcc7fffffffffcffffffffffffffff43ff0fff0fff0fff0f,0xfff0ca3468d668d1a35ffe899a347ffbffe0689b98d31aa82c07ffb87617ffe8463b1098342c1fffbfff42c1ffff0f0f0f0f0f0f0f0,0x0,0x0,0x1fffffffffffffffffffffffe7ffffaffebffffffffffffffffffffffffffffffffd4ffffcffffffffffffffffffffffffff0f0fffff,0xfff610b982e6fff7ffd45c01bffd467219c26dd122e45cafff74680076c4c409883b5fff84d01fffbfff7ffd340ff00ff00ff00ff00,0x0,0x0,0x1fffffffffff9fffffff8e57fffffffffffff9fe47fffffffffffffffabefcf7fffffffffffffff75feebfffff73ffff0f0fffff0f0f,0x1fffffffffffffffffffffffe7c3ef87fe1f4ffffffffffffffffffffffffffffffc4bf83cfe0fffffffffffffffffffffff0000ffff,0x0,0x0]
def kmG1:Array Nat:=#[0x0,0xfff6dffdfff0c3070c186001bffd7ffbffeb0100330660afff77ffbb0007070e0e3b5fffb7ffdc7038e071c1c70ffff0000ffff0000,0x0,0x0,0x0,0x0,0x0,0x1fffffffffffffffffffffffe7c46ffffffff923fffffffffffffffffffffffffffcdbf9dffffffb3ff67fecffffffffffff00ff00ff,0x0,0xfff6dffdfff6fff7ffdc7c01bffd7ffbffeb6dd133e67cafff77ffbb76c7c70f8e3b5fffb7ffdfffbfff7ffdf70ffffff00ffffff00,0x0,0x0,0x0,0x0,0x0]
def kmG2:Array Nat:=#[0x0,0x0,0xfff6dffdfff6fff7ffdffeac3c007803e00000023c0780afff77ffbb76d7ffefff801f8007e01f803f007e01f80ffffffff00000000,0x0,0x1ffffe2ffffff0bffffe17fdffffffffffffffffffffffffd5ffeaffdcf6ffffa9ffffffffffffffffffffffffff33333333ffffffff,0x1ffffe7ffffff1fffffe3fffffffffffffffffffffffffffd5ffeafffcffffffffffffffffffffffffffffffffffbbbbbbbbffffffff,0xfff6dffdfff6fff7ffdffeadbe347ffbffe0689bbcd79aafff77ffbb76d7ffefffbb1f9837ec1fffbfff7ec1ffffffffffff0f0f0f0,0x1ffffffff408ffffd023ffff3ffffffff011cfe3c708fffffffcfffe6fdbeb63d6cfefaf0eeba7ffff5d1eba7ae95555555555555555,0x1ffffffffffffffffffffffffffffffffffff933ffffffffffffffffffffffffffffffffffffffff3ffe7ffcffffffffffffffff00ff,0x1ffffffff55bffffd56fffff7ffffffff277dfe7cffffffffffcfffe7fdfeb67ffffefaf1fffffffff5d3fffffffdddddddddddddddd,0x0,0x1ffffffff68dffffda37ffffbfffffffffffcfebff8dfffffffcffffeffbffffd6efffaf8febe7fffffffebe7ffff5f5f5f5f5f5f5f5,0x0,0x1ffffffffffffffffffffffffffffffffffff9fe67ffffffffffffffffffffffffffffffffffffff5ffebffffff3ffffffffffff0f0f,0x0]
def kmG3:Array Nat:=#[0x1ffffffffc2effffffffffff3ffffffff19defffd72efffffffffffe6fffef63decffffffeefa7fffffffffffbe9ff55ff55ff55ff55,0x0,0x0,0xfff6dffdfff6fff7ffdffeadbffd7ffbffeb01023f07e0afff77ffbb76d7ffefffbb5fffb7ffdff03fe07fc1ff0ffffffffffff0000,0x0,0x0,0x0,0x0,0x1ffffffffffffffff0e3ffff3ffffffffffffff3c738ffffffffffffffdbfb73f6efffffffffffffffdf1fbe7ef9ffff5555ffff5555,0x1ffffe3bfffffffffffffffffccbf9a7ffff7fffffffffffde7fef3fdffffffffffe7bfffdde5fffffffffffffff3333ffff3333ffff,0x1ffffe7ffffffffffffffffffcdff9bfffffffffffffffffde7fef3ffffffffffffe7fffffffffffffffffffffffbbbbffffbbbbffff,0x0,0x0,0x0,0x0]
def kmG4:Array Nat:=#[0x0,0x1fffffffffffffffffffffff3fffffffffffffffd73effffffffffffffffff73feeffffffffffffffffffffffff9ffffff55ffffff55,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1ffffffffffffffffffffffffffffffffe11cfe3e7c8ffffffffffffffffffffffffefff0effa7fffffd1ffa7fe9ffffffff55555555,0x0,0x0,0x0,0x1fffffffffffffffffffffffffffffffffffcfebffcdffffffffffffffffffffffffffff8fffe7fffffffffe7ffffffffffff5f5f5f5,0x1ffffe293ffff0a4fffe149dfc8939227fff7f3e7ca4ffffd45fea2fdcf6ffffa92e7bfffdd457518ffffd4575153333333333333333]
def kmG5:Array Nat:=#[0x1ffffe7dfffff1f7fffe3efffcddf9bbffffff7effffffffd47fea3ffcfffffffffe7fffffffff519fffffffffffbbbbbbbbbbbbbbbb,0x0,0x0,0x1ffffeab7ffff6adfffffffdfdab7fffffff7fbffdadffffd6dfffffdff7ffffad6ffbffffd6d7fffffffd6d7ffff3f3f3f3f3f3f3f3,0x0,0x0,0x0,0x1fffff2bbfffffffffff55ddfffffd677fff7fff7eaeffffffffeeafdffeffffb9affffffddd57fffffffffff755ff33ff33ff33ff33,0x0,0x0,0x1ffffffffffffffffffffffffffffffffffffff3e7f8ffffffffffffffffffffffffffffffffffffffff1ffe7ff9ffffffffffff5555,0x0,0x0,0x0,0x0]
def kmG6:Array Nat:=#[0x1ffffffffffffcb4ffff969dffffffffffffff3e7fb4fffffffffffffcf6ffffe9efffffffffffd78fffff5d7d75ffff3333ffff3333,0x0,0x0,0x10ff923fe0fffffffffffffffffffffffffffffffffffff50ff987fccfffffffffffffffffffffffffffffffffff0000ffffffffffff,0x0,0x0,0x0,0x1fff9ebfe6ffffffffffffffffffffffffffffffffffffff8ff9ffffcffffffffffffffffffffffffffffffffffff0f0ffffffffffff,0x0,0x0,0x0,0x1ffff33ff8ffffffffffffffffffffffffffffffffffffffffffc7fccfffffffffffffffffffffffffffffffffffff00ffffffffffff,0x0,0x11ff9fffffff94ff93fffffffffffffffffffffffffffff533fafffff993ffffffffffffffffffffffffffffffff00ff00ffffffffff,0x0]
def kmG7:Array Nat:=#[0x0,0x1fffffffffffffffffffffffffc93fa27fff7f3e7fe4fffffffffffffffffffffffe7bfffdfe57f98fffffe57f95ffffffff33333333,0x1fff9ffffffff6ff9bffffffffffffffffffffffffffffffb3fafffffff3fffffffffffffffffffffffffffffffff0fff0ffffffffff,0x0,0x0,0x0,0x0,0x0,0x103f920fe03f903f80fe07f53ffffffffffffffffffffff501f880fcc892807f00ffffffffffffffffffffffffff00000000ffffffff,0x14ffb67fffffb1fffffe3ffffffffffffffffffffffffff715ff8afff8ffffffffffffffffffffffffffffffffffaaaaaaaaffffffff,0x0,0x0,0x1fff9eafe6bff6bf9afffffdbfffffffffffffffffffffff83f8ffffcff3ffff84fffffffffffffffffffffffffff0f0f0f0ffffffff,0x0,0x1fffffffffff9cfff3fffffffffffffffffffffffffffffffffffffff993ffffffffffffffffffffffffffffffffffff00ffffffffff]
def kmG8:Array Nat:=#[0x0,0x1ffff30ff83fffffffff47f53fffffffffffffffffffffffffffc6fccffecc7f98ffffffffffffffffffffffffffff00ff00ffffffff,0x1fffffffffffffffffffffffffffffffffffff3e7ff4ffffffffffffffffffffffffffffffffffff8ffffffd7ff5ffffffffffff3333,0x0,0x0,0x0,0x0,0x0,0x12fff3ffffffffffffffffffe7fffdafe6bffffffffffff5ffff9f9d7ffffffffffd4ffffcffffffffffffffffff0f0fffff0f0fffff,0x1fffffffffff9c3ff0ff87f53ffffffffffffffffffffffffffffffff892f07fe0ffffffffffffffffffffffffffffff0000ffffffff,0x0,0x0,0x0,0x10cf9233e0cfffffffffffffe4c3e987c61f4ffffffffff50e39871c4ffffffffffc4a383c8e0fffffffffffffff0000ffff0000ffff,0x14ffb67fffffffffffffffffecdff9bffffffffffffffff71e7f8f3ffffffffffffc7fffffffffffffffffffffffaaaaffffaaaaffff]
def kmG9:Array Nat:=#[0x0,0x1ffff3fffffffffffffffffffffffdefe7bfffffffffffffffffdf9d7ffffffffffffffffcffffffffffffffffffff0fffffff0fffff,0x1fff9eb3e6cffffffffffffffde3efffffff4fffffffffff8ef9ffffcffffffffffffb39bfcecffffffffffffffff0f0fffff0f0ffff,0x0,0x0,0x0,0x1ffff33bf8effffffffffffffffffde7e79f6fffffffffffffffc79c4ffffffffffffffffccf0fffffffffffffffff00ffffff00ffff,0x0,0x11d19fffffff94d19347ffffe5c46ffffffff923fffffff532fafffff993fffffffcdac9dffffecb3d967b2cffff00ff00ff00ff00ff,0x0,0x0,0x0,0x1fff9ffffffff6dd9b77fffffde76fffffffffabffffffffb2fafffffff3fffffffffbc9dfffffffffffff2cfffff0fff0fff0fff0ff,0x1272f3ffffff9fffffff0e57e7fffca962a5f9fe47fffff5ffff9e9d7abebcc7fffd4ffffcfffef45de8bfffef430f0f0f0f0f0f0f0f,0x0]
def kmG10:Array Nat:=#[0x0,0x0,0x0]
def kmAll:Array (Array Nat):=#[kmG0,kmG1,kmG2,kmG3,kmG4,kmG5,kmG6,kmG7,kmG8,kmG9,kmG10]
def kz (Z:Nat):Nat:=let h:=(Z % 64+37*(Z / 64)) % 153;(kmAll[h/15]?.getD #[])[h%15]?.getD 0
def lz (Z:ℕ):ℕ:=land AA (Nat.xor (kz Z) FULL)
def fz (Z:ℕ):ℕ:=land FPM (Nat.xor (kz Z) FULL)
def mz (Z:ℕ):ℕ:=lor (lor (lz Z) (fz Z)) (shiftLeft (lz Z) NN)
def tz (Z:ℕ):ℕ:=land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG:AA&&&TG=AA:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt:TG < 2 ^ NN:=by decide +kernel
lemma lz_lg (Z i:ℕ) (h:(lz Z).testBit i=true):Lg NN (mz Z) (tz Z) i∧AA.testBit i=true:=by
 have hA:AA.testBit i=true:=by
  simp only [lz,nl,testBit_and,and_eq_true] at h;exact h.1
 have hT:TG.testBit i=true:=by
  have:=congrArg (λ x=>x.testBit i) AA_TG
  simp [hA] at this;exact this
 have m1:(mz Z).testBit i=true:=by simp [mz,no,h]
 have m2:(mz Z).testBit (NN+i)=true:=by
  simp only [mz,no,testBit_or,Nat.shiftLeft_eq,or_eq_true]
  right
  change (lz Z <<< NN).testBit (NN+i)=true
  rw [Nat.testBit_shiftLeft];simp [h]
 refine ⟨⟨m1,m2,?_,?_⟩,hA⟩
 . simp only [tz,nl,testBit_and,hT,m1];rfl
 . simp only [tz,nl,testBit_and]
   rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))];rfl
def segGood (w o:ℕ) (s:ℕ×ℕ):Bool:=
 beq ((w >>> (o+s.1+1)) % 2 ^ (s.2-s.1-1)) 0||beq ((w >>> (o+s.1+1)) % 2 ^ (s.2-s.1-1)) (2 ^ (s.2-s.1-1)-1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good:rawG.all (λ w=>segsX.all (segGood w 0)&&segsY.all (segGood w NN))=true:=by decide +kernel
lemma segGood_eq {w o:ℕ} {s:ℕ×ℕ} (h:segGood w o s=true) {i j:ℕ} (h1:s.1 < i) (h2:i < s.2) (h3:s.1 < j) (h4:j < s.2):
 w.testBit (o+i)=w.testBit (o+j):=by
 have key:∀i,s.1 < i -> i < s.2 -> w.testBit (o+i)=((w >>> (o+s.1+1)) % 2 ^ (s.2-s.1-1)).testBit (i-s.1-1):=by
  intro i h1 h2
  rw [Nat.testBit_mod_two_pow,testBit_shiftRight,show o+s.1+1+(i-s.1-1)=o+i by omega]
  simp [show i-s.1-1 < s.2-s.1-1 by omega]
 rw [key i h1 h2,key j h3 h4]
 simp only [segGood,or_eq_true,beq_eq] at h
 rcases h with h|h<;>rw [h]
 . simp
 . rw [Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
   simp [show i-s.1-1 < s.2-s.1-1 by omega,show j-s.1-1 < s.2-s.1-1 by omega]
lemma wGd {w:ℕ} (hw:w∈rawG) (Z:ℕ):Good (lz Z) (w&&&mz Z):=by
 have h:=all_eq_true.1 raw_good w hw
 simp only [and_eq_true,all_eq_true] at h
 refine ⟨λ i j hij h1 h2=>?_,λ i j hij h1 h2=>?_⟩<;>obtain ⟨s,hs,a1,a2,a3,a4⟩:=hij
 . have:=segGood_eq (h.1 s hs) a1 a2 a3 a4
   simp only [Nat.zero_add] at this
   rw [testBit_and,testBit_and,this,(lz_lg Z i h1).1.1,(lz_lg Z j h2).1.1]
 . have:=segGood_eq (h.2 s hs) a1 a2 a3 a4
   rw [testBit_and,testBit_and,this,(lz_lg Z i h1).1.2.1,(lz_lg Z j h2).1.2.1]
noncomputable section
def pL (L:List ℕ):ℕ:=List.rec (motive:=λ _=>ℕ) 0 (λ d _ ih=>add (shiftLeft ih 5) d) L
end
lemma pL_cons (d:ℕ) (L:List ℕ):pL (d :: L)=2 ^ 5*pL L+d:=by
 change (pL L <<< 5)+d=_;rw [Nat.shiftLeft_eq];ring
lemma pL_pk (L:List ℕ):pL L=pk L.length (λ j=>L.getD j 0):=by
 induction L with
 | nil=>simp [pL,pk]
 | cons d L ih=>
  rw [pL_cons,ih,pk,pk,length_cons,Finset.sum_range_succ',Finset.mul_sum]
  simp only [Nat.mul_zero,pow_zero,mul_one,List.getD_cons_zero,List.getD_cons_succ]
  congr 1
  refine Finset.sum_congr rfl λ j _=>?_
  rw [show 5*(j+1)=5*j+5 by ring,pow_add];ring
lemma pL_bit {L:List ℕ} (h:∀d∈L,d≤1):∀i,(pL L).testBit i=true↔(i % 5=0∧i / 5 < L.length∧L.getD (i / 5) 0=1):=by
 induction L with
 | nil=>intro i;simp [pL]
 | cons d L ih=>
  intro i
  have hd:=h d (by simp)
  have ih:=ih λ x hx=>h x (by simp [hx])
  rw [pL_cons,Nat.testBit_two_pow_mul_add _ (by omega)]
  split_ifs with hi
  . have:i / 5=0:=by omega
    rw [this]
    rcases Nat.eq_zero_or_pos i with rfl|hp
    . interval_cases d<;>simp
    . constructor
      . intro hb
        have:d.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
        rw [this] at hb;simp at hb
      . intro hb;omega
  . rw [ih,show i / 5=(i-5) / 5+1 by omega]
    simp only [length_cons,List.getD_cons_succ]
    constructor
    . rintro ⟨a,b,c⟩;exact ⟨by omega,by omega,c⟩
    . rintro ⟨a,b,c⟩;exact ⟨by omega,by omega,c⟩
lemma pL_isPk {L:List ℕ} (h:∀d∈L,d≤1):isPk L.length (pL L):=λ i hi=>by
 have:=(pL_bit h i).1 hi;exact ⟨this.1,this.2.1⟩
def bit01 (b:Bool):ℕ:=bif b then 1 else 0
def mkW (l:ℕ) (P:List ℕ) (s:ℕ):W:=mkWC l s (pL (P.map λ n=>bit01 (beq (land s n) 0))) (pL (P.map λ n=>bit01 (beq (land s n) n)))
 (lor (pL (P.map λ n=>bit01 (beq (land s n) 0))) (pL (P.map λ n=>bit01 (beq (land s n) n)))) 3
lemma kWs (l:ℕ) (P:List ℕ) (s:ℕ):SpOk l (mkW l P s):=mWs l _ _ _ _ _
lemma mkW_ok (l:ℕ) (P:List ℕ) (s:ℕ):WOk P (mkW l P s):=by
 have h01:∀f:ℕ→Bool,∀d∈P.map (λ n=>bit01 (f n)),d≤1:=by
  intro f d hd;simp only [mem_map] at hd
  obtain ⟨n,_,rfl⟩:=hd;cases f n<;>simp [bit01]
 have bt:∀f:ℕ→Bool,∀j < P.length,(pL (P.map λ n=>bit01 (f n))).testBit (5*j)=true -> f (P.getD j 0)=true:=by
  intro f j hj h
  have h:=((pL_bit (h01 f) _).1 h).2.2
  rw [show 5*j / 5=j by omega,getD_eq_getElem?_getD,getElem?_map,getElem?_eq_getElem hj] at h
  rw [getD_eq_getElem?_getD,getElem?_eq_getElem hj]
  simp at h ⊢
  cases hf:f P[j]<;>simp [bit01,hf] at h ⊢
 refine ⟨?_,?_,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
 . have:=pL_isPk (h01 λ n=>beq (land s n) 0);rwa [length_map] at this
 . have:=pL_isPk (h01 λ n=>beq (land s n) n);rwa [length_map] at this
 . exact eq_of_beq_eq_true (bt (λ n=>beq (land s n) 0) j hj h)
 . exact eq_of_beq_eq_true (bt (λ n=>beq (land s n) n) j hj h)
noncomputable section
def addS (o:W) (v:List W):List W:=List.rec (motive:=λ _=>List W) [o]
 (λ w t ih=>Bool.rec (motive:=λ _=>List W) (w :: ih) (Bool.rec (motive:=λ _=>List W) (o :: w :: t) (w :: t) (beq o.s w.s)) (ble w.s o.s)) v
def avl (l:ℕ) (P:List ℕ) (m:ℕ) (L:List ℕ):List W:=List.rec (motive:=λ _=>List W) []
 (λ w _ ih=>Bool.rec (motive:=λ _=>List W) (Bool.rec (motive:=λ _=>List W) (addS (mkW l P (land w m)) ih) ih (beq (land w m) m)) ih (beq (land w m) 0)) L
def frc (v:List W):(List W→Bool)→Bool:=List.rec (motive:=λ _=>(List W→Bool)→Bool) (λ h=>h [])
 (λ w _ ih h=>st w.s λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>ih λ r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN⟩ :: r)) v
def anySub (d:Bool) (l:ℕ) (v:List W):ℕ→(List W→Bool)→Bool:=List.rec (motive:=λ _=>ℕ→(List W→Bool)→Bool) (λ _ h=>h [])
 (λ w t ih c h=>Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (ih c h) (beq (lor c (cov d l t)) l)) true
  (st (lor c (sp d l w.s)) λ c=>ih c λ r=>h (w :: r))) v
def sumc (v:List W):ℕ:=List.rec (motive:=λ _=>ℕ) 0 (λ w _ ih=>add w.c ih) v
def MM:ℕ:=33
def hb (H x:ℕ):Bool:=beq (land (shiftRight H (Nat.mod x MM)) 1) 1
def prS (H:ℕ) (h:W→W→Bool→Bool→ℕ→ℕ→ℕ→ℕ→ℕ→Bool) (a c:X):Bool:=
 X.rec (motive:=λ _=>Bool) (λ a s p q u=>X.rec (motive:=λ _=>Bool) (λ c s' p' q' u'=>
  Bool.rec (motive:=λ _=>Bool)
   (Bool.rec (motive:=λ _=>Bool) false
    (h a c (oaT u q') (oaT u' q) (lor s s') (lor p p') (lor q q') (land a.a c.a) (lor a.b c.b))
    (hb (shiftRight H MM) (add s s')))
   true
   (Bool.rec (motive:=λ _=>Bool) false
    (h a c (oaF u p') (oaF u' p) (land s s') (land p p') (land q q') (lor a.a c.a) (land a.b c.b))
    (hb H (add s s')))) c) a
def nodeS (H:ℕ) (f:ℕ→List W→Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (go:(X→X→Bool)→List X→Bool):Bool:=
 (λ h=>(λ xs=>Bool.rec (motive:=λ _=>Bool) (go (prS H (f0 h)) xs)
  (Bool.rec (motive:=λ _=>Bool) (go (prS H (f1 h)) xs) (go (prS H (f2 h)) xs) (ble (Nat.succ n) e)) (ble n e))
  (mkX d l (wW0 d l v) v))
 (mid f m g e (pred n) z v)
def topC (l m g K H ph k t z:ℕ) (v:List W):Bool:=
 Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y=>
  Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv (look l m g K) l m g k t z v y) (beq ph 1)) true
   (nodeS H (lk1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (λ h xs=>pairs h (fs xs))))) true (ble v.length 1)
def hasP (p:ℕ) (v:List W):Bool:=Bool.rec (motive:=λ _=>Bool)
 (List.rec (motive:=λ _=>Bool) false (λ w _ ih=>Bool.rec (motive:=λ _=>Bool) ih true (beq w.s p)) v) true (beq p 0)
def stV (l m g B K t p H ph:ℕ) (v:List W):Bool:=
 Bool.rec (motive:=λ _=>Bool) false (Bool.rec (motive:=λ _=>Bool) false
  (chd (λ z r=>topC l m g K H ph K t z r) g (λ h=>h v) (Nat.sub B (sumc v)))
  (ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
lemma frc_eq (v:List W):∀h,frc v h=h v:=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih=>
  intro h
  change st w.s (λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>frc v λ r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN⟩ :: r))=_
  simp only [st_eq];rw [ih]
lemma aSf {d:Bool} {l:ℕ} {v:List W}:∀{c:ℕ} {h:List W→Bool},(∀i,c.testBit i=true -> l.testBit i=true) -> anySub d l v c h=false →
 ∀r,r.Sublist v→(∀i,l.testBit i=true -> c.testBit i=true∨(cov d l r).testBit i=true) -> h r=false:=by
 induction v with
 | nil=>intro c h _ hh r hr _;rw [List.sublist_nil.1 hr];exact hh
 | cons w v ih=>
  intro c h hcl hh r hr hcov
  change (Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (anySub d l v c h) (beq (lor c (cov d l v)) l)) true
   (st (lor c (sp d l w.s)) λ c=>anySub d l v c λ r=>h (w :: r)):Bool)=false at hh
  rw [bR,bR,st_eq] at hh
  cases h1:anySub d l v (lor c (sp d l w.s)) (λ r=>h (w :: r)) with
  | true=>rw [h1] at hh;simp at hh
  | false=>
   rw [h1,Bool.cond_false] at hh
   have hc2:∀i,(cov d l v).testBit i=true -> l.testBit i=true:=by
    intro i hi
    obtain ⟨w',_,hw'⟩:=(cvB _ _ _ _).1 hi
    rw [spB,and_eq_true] at hw';exact hw'.1
   cases hr with
   | cons _ hr=>
    have:beq (lor c (cov d l v)) l=true:=by
     rw [beq_eq]
     apply eq_of_testBit_eq;intro i
     rw [no,testBit_or]
     cases hli:l.testBit i with
     | false=>
      by_contra hc
      rw [Bool.not_eq_false,or_eq_true] at hc
      rcases hc with h|h
      . rw [hcl i h] at hli;simp at hli
      . rw [hc2 i h] at hli;simp at hli
     | true=>
      rcases hcov i hli with h|h
      . rw [h];rfl
      . obtain ⟨w',hw',h2⟩:=(cvB _ _ _ _).1 h
        rw [(cvB d l i v).2 ⟨w',hr.subset hw',h2⟩];simp
    rw [this,Bool.cond_true] at hh
    exact ih hcl hh r hr hcov
   | cons_cons _ hr=>
    rename_i r'
    refine ih (c:=lor c (sp d l w.s)) ?_ h1 r' hr ?_
    . intro i hi
      rw [no,testBit_or,or_eq_true] at hi
      rcases hi with h|h
      . exact hcl i h
      . rw [spB,and_eq_true] at h;exact h.1
    . intro i hi
      rw [no,testBit_or,or_eq_true]
      rcases hcov i hi with h|h
      . exact Or.inl (Or.inl h)
      . change (lor (sp d l w.s) (cov d l r')).testBit i=true at h
        rw [no,testBit_or,or_eq_true] at h
        rcases h with h|h
        . exact Or.inl (Or.inr h)
        . exact Or.inr h
lemma addS_cons (o w:W) (t:List W):addS o (w :: t)=bif ble w.s o.s then (bif beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t:=by
 change Bool.rec (motive:=λ _=>List W) (w :: addS o t) (Bool.rec (motive:=λ _=>List W) (o :: w :: t) (w :: t) (beq o.s w.s)) (ble w.s o.s)=_
 cases ble w.s o.s<;>cases beq o.s w.s<;>rfl
def Srt (v:List W):Prop:=v.Pairwise (λ a b=>b.s < a.s)
lemma aSs {o:W} {v:List W} (hv:Srt v):Srt (addS o v)∧(∀w∈addS o v,w=o∨w∈v) ∧
 (∃w∈addS o v,w.s=o.s)∧∀w∈v,w∈addS o v:=by
 induction v with
 | nil=>exact ⟨List.pairwise_singleton _ _,by simp [addS],⟨o,by simp [addS],rfl⟩,by simp⟩
 | cons x t ih=>
  have hp:=pairwise_cons.1 hv
  obtain ⟨i1,i2,i3,i4⟩:=ih hp.2
  rw [addS_cons]
  cases h1:ble x.s o.s with
  | true=>
   have hle:=le_of_ble_eq_true h1
   cases h2:beq o.s x.s with
   | true=>exact ⟨hv,λ w hw=>Or.inr hw,⟨x,by simp,(eq_of_beq_eq_true h2).symm⟩,λ w hw=>hw⟩
   | false=>
    have hne:o.s≠x.s:=λ e=>by rw [e,beq_refl] at h2;simp at h2
    refine ⟨pairwise_cons.2 ⟨λ w hw=>?_,hv⟩,λ w hw=>by simpa using hw,⟨o,by simp,rfl⟩,λ w hw=>by simp at hw ⊢;tauto⟩
    simp only [mem_cons] at hw
    rcases hw with rfl|hw
    . omega
    . have:=hp.1 w hw;omega
  | false=>
   have hlt:o.s < x.s:=by
    by_contra hc;rw [ble_eq_true_of_le (by omega)] at h1;simp at h1
   refine ⟨pairwise_cons.2 ⟨λ w hw=>?_,i1⟩,λ w hw=>?_,?_,λ w hw=>?_⟩
   . rcases i2 w hw with rfl|h
     . exact hlt
     . exact hp.1 w h
   . simp only [Bool.cond_false,mem_cons] at hw ⊢
     rcases hw with rfl|hw
     . simp
     . rcases i2 w hw with h|h<;>simp [h]
   . obtain ⟨w,hw,e⟩:=i3;exact ⟨w,by simp [hw],e⟩
   . simp only [Bool.cond_false,mem_cons] at hw ⊢
     rcases hw with rfl|hw
     . simp
     . exact Or.inr (i4 w hw)
lemma aSp (l:ℕ) (P:List ℕ) (m:ℕ) (L:List ℕ):Srt (avl l P m L)∧(∀w∈avl l P m L,∃x∈L,w=mkW l P (x&&&m)) ∧
 ∀x∈L,x&&&m≠0 -> x&&&m≠m→∃w∈avl l P m L,w.s=x&&&m:=by
 induction L with
 | nil=>exact ⟨List.Pairwise.nil,by simp [avl],by simp⟩
 | cons y L ih=>
  obtain ⟨i1,i2,i3⟩:=ih
  have e:avl l P m (y :: L)=bif beq (land y m) 0 then avl l P m L else bif beq (land y m) m then avl l P m L else addS (mkW l P (land y m)) (avl l P m L):=by
   change Bool.rec (motive:=λ _=>List W) (Bool.rec (motive:=λ _=>List W) (addS (mkW l P (land y m)) (avl l P m L)) (avl l P m L) (beq (land y m) m)) (avl l P m L) (beq (land y m) 0)=_
   cases beq (land y m) 0<;>cases beq (land y m) m<;>rfl
  have old:∀w∈avl l P m L,∃x∈y :: L,w=mkW l P (x&&&m):=λ w hw=>by
   obtain ⟨x,hx,e⟩:=i2 w hw;exact ⟨x,by simp [hx],e⟩
  rw [e]
  cases h1:beq (land y m) 0 with
  | true=>
   refine ⟨i1,old,λ x hx h2 h3=>?_⟩
   simp only [mem_cons] at hx
   rcases hx with rfl|hx
   . exact absurd (eq_of_beq_eq_true h1) h2
   . exact i3 x hx h2 h3
  | false=>
   cases h1':beq (land y m) m with
   | true=>
    refine ⟨i1,old,λ x hx h2 h3=>?_⟩
    simp only [mem_cons] at hx
    rcases hx with rfl|hx
    . exact absurd (eq_of_beq_eq_true h1') h3
    . exact i3 x hx h2 h3
   | false=>
    obtain ⟨j1,j2,j3,j4⟩:=aSs (o:=mkW l P (land y m)) i1
    refine ⟨j1,λ w hw=>?_,λ x hx h2 h3=>?_⟩
    . rcases j2 w hw with rfl|h
      . exact ⟨y,by simp,rfl⟩
      . exact old w h
    . simp only [mem_cons] at hx
      rcases hx with rfl|hx
      . exact j3
      . obtain ⟨w,hw,e⟩:=i3 x hx h2 h3;exact ⟨w,j4 w hw,e⟩
lemma nodeS_eq (H:ℕ) (f:ℕ→List W→Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (hv:∀w∈v,SpOk l w) (go:(X→X→Bool)→List X→Bool):
 nodeS H f d l m g e n z v go=go (prS H (mF n e (mid f m g e (pred n) z v))) (v.map (mkx d l (wst d l v))):=by
 rw [← mkX_eq hv];unfold nodeS mF
 cases ble n e<;>cases ble (Nat.succ n) e<;>rfl
lemma pSf {H:ℕ} {h:W→W→Bool→Bool→ℕ→ℕ→ℕ→ℕ→ℕ→Bool} {d:Bool} {l o:ℕ} {a c:W}
 (ha:SpOk l a) (hc:SpOk l c)
 (hp:prS H h (mkx d l o a) (mkx d l o c)=false) (d':Bool)
 (hH:hb (if d' then shiftRight H MM else H) (add a.s c.s)=true):
 h a c (beq (dfc d d' l o a c) 0) (beq (dfc d d' l o c a) 0) (opW d' a c).s (opW d' a c).p (opW d' a c).q (opW d' a c).a (opW d' a c).b=false:=by
 simp only [prS,mkx,bR] at hp
 cases d' with
 | false=>
  change hb H (add a.s c.s)=true at hH
  rw [hH,Bool.cond_true,cond_eq_ite] at hp
  split_ifs at hp with h1
  . rw [Bool.not_eq_true,oFp hc,oFp ha,oFe,oFe] at h1;exact h1
 | true=>
  change hb (shiftRight H MM) (add a.s c.s)=true at hH
  rw [hH,Bool.cond_true,cond_eq_ite] at hp
  split_ifs at hp with h1
  . rw [oTq hc,oTq ha,oTe,oTe] at hp;exact hp
def mFl (M:List (ℕ×ℕ)):Bool:=(List.range MM).all (λ r=>M.any (λ p=>hb p.1 r)&&M.any (λ p=>hb (shiftRight p.1 MM) r))&&M.any (λ p=>beq p.2 1)
lemma hbm (H x:ℕ):hb H x=hb H (x % MM):=by
 unfold hb
 change beq ((H >>> (x % MM))&&&1) 1=beq ((H >>> (x % MM % MM))&&&1) 1
 rw [Nat.mod_mod]
lemma mFC {R:ℕ→ℕ} (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0)→Al R d a b)
 {m T k t:ℕ} {S:Finset ℕ} {M:List (ℕ×ℕ)}
 (hM:mFl M=true) (hl:Live Z0 m T k t S)
 (hmW:NSh m T k t (C m ({x|R x≠0}∪(S:Set ℕ)))):
 (Live R m T k t S∧∃p0∈M,p0.2=1) ∨
 (∃k0 d a b S1 p,p∈M∧k=k0+1∧R a≠0∧R b≠0∧0 < op d a b ∧
  Bi Z0 d a b S S1∧LGt R (op d a b) m T k0 t S1 ∧
  hb (if d then shiftRight p.1 MM else p.1) (add a b)=true):=by
 simp only [mFl,and_eq_true,all_eq_true,mem_range,any_eq_true] at hM
 obtain ⟨hM1,p0,hp0,hp1⟩:=hM
 have hp0':p0.2=1:=eq_of_beq_eq_true hp1
 have hlgt:LGt R 0 m T k t S:=hl.toGt0 (hmW.mono (Cm_ subset_union_right))
 rcases fGt hR hR2 hlgt hmW with hlR|⟨k0,d,a,b,S1,hk',ha,hb',hlt0,hbi,hl1⟩
 . exact Or.inl ⟨hlR,p0,hp0,hp0'⟩
 . obtain ⟨hMa,hMo⟩:=hM1 ((a+b) % MM) (mod_lt _ (by decide))
   cases d with
   | false=>
    obtain ⟨p,hpM,hpb⟩:=hMa;rw [← hbm] at hpb
    exact Or.inr ⟨k0,false,a,b,S1,p,hpM,hk',ha,hb',hlt0,hbi,hl1,hpb⟩
   | true=>
    obtain ⟨p,hpM,hpb⟩:=hMo;rw [← hbm] at hpb
    exact Or.inr ⟨k0,true,a,b,S1,p,hpM,hk',ha,hb',hlt0,hbi,hl1,hpb⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nSb {bs:Bool} {H:ℕ} {f:ℕ→List W→Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
 {go:(X0→X0→Bool)→List X0→Bool}
 (hs:StOk bs P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hbi:Bi R d' x y S S') (hl:Live R m T k' t S')
 (hH:hb (if d' then shiftRight H MM else H) (add x y)=true)
 (hgo:∀h xs,go h xs=false→∀a c:W,a∈v -> c∈v -> a.s=x -> c.s=y -> xs=v.map (mkx d l (wst d l v)) →
  h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false∨h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
 (hp:nodeS H f d l m g e n z v go=false):∃z' r,f z' r=false∧StOk bs P T l k t z' r S'∧∀w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw [nodeS_eq _ _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hbi.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hbi.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h|h
 . obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=0) hs hm hk hd hn hSe hbi hl ha hc (pSf (hs.spok a ha) (hs.spok c hc) h d' hH)
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs],by rw [e,oWRr]⟩) id⟩
 . have hH':hb (if d' then shiftRight H MM else H) (add c.s a.s)=true:=by
    change hb (if d' then shiftRight H MM else H) (c.s+a.s)=true
    rw [Nat.add_comm];exact hH
   obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=0) hs hm hk hd hn hSe hbi.symm hl hc ha (pSf (hs.spok c hc) (hs.spok a ha) h d' hH')
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs,opC],by rw [e,oWRr]⟩) id⟩
lemma tCd (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0)→Al R d a b) {K k t z:ℕ} {v:List W} {S:Finset ℕ} {M:List (ℕ×ℕ)}
 (h:∀p∈M,topC l m g K p.1 p.2 k t z v=false) (hs:StOk false P T l k t z v S) (hcod:∀w∈v,w.r=R w.s)
 (hmax0:max0 v=0)
 {k':ℕ} (hk:k'≤k) (hl:Live Z0 m T k' t S) (hmW:NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ))))
 (hchoice:
  (Live R m T k' t S∧∃p0∈M,p0.2=1) ∨
  (∃k0 d a b S1 p,p∈M∧k'=k0+1∧R a≠0∧R b≠0∧0 < op d a b ∧
   Bi Z0 d a b S S1∧LGt R (op d a b) m T k0 t S1 ∧
   hb (if d then shiftRight p.1 MM else p.1) (add a b)=true)):False:=by
 have un:∀p∈M,2≤v.length∧tst (pos' t) l (k+1-t) v (λ y=>
  Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv (look l m g K) l m g k t z v y) (beq p.2 1)) true
  (nodeS p.1 (lk1 l m g K K (k-1) t) (pos' t) l m g (k-t-y) v.length z v (λ h xs=>pairs h (fs xs))))=false:=by
  intro p hp
  have h:=h p hp
  change (Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (k+1-t) v (λ y=>
   Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv (look l m g K) l m g k t z v y) (beq p.2 1)) true
   (nodeS p.1 (lk1 l m g K K (k-1) t) (pos t) l m g (k-t-y) v.length z v (λ h xs=>pairs h (fs xs))))) true (ble v.length 1):Bool)=false at h
  rw [bR,psE] at h
  cases h0:ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false=>
   rw [h0,cond_false] at h
   refine ⟨?_,h⟩
   by_contra hc
   rw [ble_eq_true_of_le (by omega)] at h0;simp at h0
 have hmin:Min Z0 m T k' t S:=⟨hl,hmW.mono (Cm_ subset_union_right)⟩
 obtain ⟨y,hFy,hyk⟩:=tsS X hs hmin hk
 have un2:=λ p hp=>(hFy _).symm.trans (un p hp).2
 rcases hchoice with ⟨hlR,p0,hp0,hp1⟩|⟨k0,d,a,b,S1,p,hpM,hk',ha,hb',hlt0,hbi,hl1,hH⟩
 . have hmv:=(or_false' X (un2 p0 hp0)).2
   have hbeq:beq p0.2 1=true:=by rw [hp1];rfl
   rw [bR,hbeq,cond_true] at hmv
   exact mvs X hR (λ hR'=>ls0 X K hR') hs (λ w hw=>Or.inr (hcod w hw)) (un p0 hp0).1 hmv k' hk ⟨hlR,hmin.2⟩ (hyk.imp id λ ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 . subst hk'
   obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
   have hcard:=hs.rep.card
   have hnd:=(or_false' X (un2 p hpM)).1
   obtain ⟨z',r,hf,hst,hmem⟩:=nSb X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hbi hl1.toZ0 hyk) hbi hl1.toZ0 hH (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs
    have har:wa.r≠0:=by rw [hcod wa hwa,hax];exact ha
    have hcr:wc.r≠0:=by rw [hcod wc hwc,hcy];exact hb'
    exact pAny hp (fsm (mem_map_of_mem hwa) har) (fsm (mem_map_of_mem hwc) hcr)
     (λ e=>hbi.1 (by rw [← hax,← hcy];exact congrArg X0s e))) hnd
   have hfr:R (op d a b)=0:=by
    by_contra hne
    refine hmW k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen λ x hx=>?_)
    have hx':=hbi.sub.2.2 hx
    simp only [mem_insert] at hx'
    rcases hx' with rfl|hx'
    . exact Or.inl (Or.inl hne)
    . exact Or.inl (Or.inr hx')
   have hmaxr:max0 r≤op d a b:=m0L λ w hw hr0=>by
    rcases hmem w hw with ⟨e1,_⟩|hwv
    . omega
    . have hle:w.s≤max0 v:=m0l hwv hr0
      omega
   refine l1s X hR hR2 (K:=K) K _ _ _ _ _ hf hst ?_ k0 (by omega) (hl1.mono hmaxr) ?_
   . intro w hw
     rcases hmem w hw with ⟨e1,e2⟩|h'
     . rw [e1,e2,hfr]
     . exact hcod w h'
   . intro q u hu' hq hqt hs'
     refine hmW (q+1) u hu' (by omega) (by omega) (.bi (d:=d) (a:=a) (b:=b) (Or.inl (Or.inr hbi.sub.1)) (Or.inl (Or.inr hbi.sub.2.1)) (hs'.widen ?_))
     rintro x ((hx|hx)|hx)
     . exact Or.inr (Or.inl (Or.inl hx))
     . have hx':=hbi.sub.2.2 hx
       simp only [mem_insert] at hx'
       rcases hx' with rfl|hx'
       . exact Or.inl rfl
       . exact Or.inr (Or.inl (Or.inr hx'))
     . exact Or.inr (Or.inr hx)
end sound
def WZ (E:List (ℕ×ℕ)) (Z:ℕ):Set ℕ:={x|∃w∈rawL E,x=w&&&mz Z}
def Imp (E:List (ℕ×ℕ)) (Z L:ℕ):Prop:=∀q < L,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q:List (ℕ×ℕ)):List ℕ:=Q.map (λ e=>mz e.1)
def pOk (Z:ℕ) (Q:List (ℕ×ℕ)):Bool:=!beq (tz Z) 0&&!beq (tz Z) (mz Z)&&Q.all (λ e=>beq (land (mz e.1) (mz Z)) (mz e.1) &&
 !beq (tz e.1) 0&&!beq (tz e.1) (mz e.1))
def pwr (E:List (ℕ×ℕ)) (Z:ℕ):ℕ:=(E.map λ e=>land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q:List (ℕ×ℕ)) (Z K t H ph:ℕ):Bool:=
 (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p=>
  frc (avl l P m (rawL E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p=>
   anySub (pos t) l v 0 (λ r=>stV l m g B K t p H ph r)))
  (pwr E Z)) (pL (Q.map λ e=>16+(K-e.2)))) (pL (Q.map λ _=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma tz_sub {Z Z':ℕ} (h:mz Z'&&&mz Z=mz Z'):tz Z&&&mz Z'=tz Z':=by
 simp only [tz,nl,Nat.and_assoc];rw [Nat.and_comm (mz Z),h]
lemma Im_WZ {E:List (ℕ×ℕ)} {Z Z':ℕ} (h:mz Z'&&&mz Z=mz Z') {S:Finset ℕ} (hS:(S:Set ℕ)⊆WZ E Z):Im (mz Z') S⊆WZ E Z':=by
 rintro x ⟨y,hy,rfl⟩
 obtain ⟨w,hw,rfl⟩:=hS hy
 exact ⟨w,hw,by simp only [Nat.and_assoc];rw [Nat.and_comm (mz Z),h]⟩
lemma sEq {P:List ℕ} {v:List W} (hw:∀w∈v,WOk P w):sumc v=pk P.length (cnt v):=by
 induction v with
 | nil=>simp [sumc,pk,cnt]
 | cons w v ih=>
  change w.c+sumc v=_
  rw [ih λ x hx=>hw x (by simp [hx]),fl_pk (hw w (by simp)),pk_add]
  exact pCg λ j _=>by rw [cCs]
lemma pk16 (Q:List (ℕ×ℕ)) (K:ℕ):pL (Q.map λ e=>16+(K-e.2))=pk (PZ Q).length (λ j=>16+(K-(Q.getD j (0,K)).2)):=by
 rw [pL_pk,PZ,length_map,length_map]
 refine pCg λ j hj=>?_
 simp only [getD_eq_getElem?_getD,getElem?_map,getElem?_eq_getElem hj];rfl
open Classical in
noncomputable def RZ (E:List (ℕ×ℕ)) (Z:ℕ):ℕ→ℕ:=λ s=>if s∈WZ E Z then 3 else 0
lemma RZ_set (E:List (ℕ×ℕ)) (Z:ℕ):{x|RZ E Z x≠0}=WZ E Z:=by
 ext x;simp only [RZ,Set.mem_setOf_eq];split_ifs with h<;>simp [h]
lemma RZ_R (E:List (ℕ×ℕ)) (Z:ℕ):RR (RZ E Z):=by
 intro d a b ha hb h
 have h3:∀x,RZ E Z x≠0→RZ E Z x=3:=by
  intro x hx;unfold RZ at hx ⊢;split_ifs at hx ⊢ with h
  . rfl
  . simp at hx
 unfold Al at h
 rw [h3 a ha,h3 b hb] at h
 cases d<;>simp at h
lemma R2_ (E:List (ℕ×ℕ)) (Z:ℕ):∀d a b,(RZ E Z a=0∨RZ E Z b=0)→Al (RZ E Z) d a b:=by
 intro d a b h
 unfold Al
 rcases h with h|h<;>rw [h]<;>simp
lemma hPk {p:ℕ} {v:List W} (h:p=0∨∃w∈v,w.s=p):hasP p v=true:=by
 unfold hasP
 rw [bR]
 rcases h with rfl|⟨w,hw,rfl⟩
 . rfl
 . have:(List.rec (motive:=λ _=>Bool) false (λ w' _ ih=>Bool.rec (motive:=λ _=>Bool) ih true (beq w'.s w.s)) v:Bool)=true:=by
    induction v with
    | nil=>simp at hw
    | cons x v ih=>
     change (Bool.rec (motive:=λ _=>Bool) (List.rec (motive:=λ _=>Bool) false (λ w' _ ih=>Bool.rec (motive:=λ _=>Bool) ih true (beq w'.s w.s)) v:Bool) true (beq x.s w.s):Bool)=true
     rw [bR]
     simp only [mem_cons] at hw
     rcases hw with rfl|hw
     . rw [beq_refl];rfl
     . rw [ih hw];cases beq x.s w.s<;>rfl
   rw [this];cases beq w.s 0<;>rfl
lemma rLs {E:List (ℕ×ℕ)} (hE:∀e∈E,e∈six) {w:ℕ} (hw:w∈rawL E):w∈rawG:=by
 simp only [rawG,rawL,mem_append,mem_map] at hw ⊢
 rcases hw with h|⟨e,he,rfl⟩
 . exact Or.inl h
 . exact Or.inr ⟨e,hE e he,rfl⟩
theorem iOLd {E Q:List (ℕ×ℕ)} {Z L k t:ℕ} {S:Finset ℕ}
 (hE:E=[]∨∃e∈six,E=[e]∧Imp [] Z L) (hp:pOk Z Q=true) (hL:L≤15)
 (hI:∀e∈Q,Imp E e.1 e.2)
 (hk:k < L) (hS:(S:Set ℕ)⊆C (mz Z) (WZ E Z)) (hl:Live Z0 (mz Z) (tz Z) k t S)
 (hmin:∀q < k,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)))
 (M:List (ℕ×ℕ)) (hchk:∀p∈M,chk E Q Z (L-1) t p.1 p.2=false)
 (hchoice:(Live (RZ E Z) (mz Z) (tz Z) k t S∧∃p0∈M,p0.2=1) ∨
  (∃k0 d a b S1 p,p∈M∧k=k0+1∧RZ E Z a≠0∧RZ E Z b≠0∧0 < op d a b ∧
   Bi Z0 d a b S S1∧LGt (RZ E Z) (op d a b) (mz Z) (tz Z) k0 t S1 ∧
   hb (if d then shiftRight p.1 MM else p.1) (add a b)=true)):False:=by
 simp only [pOk,and_eq_true,not_eq_true',all_eq_true] at hp
 obtain ⟨⟨hp0,hp1⟩,hp2⟩:=hp
 have nb:∀{x y:ℕ},beq x y=false -> x≠y:=λ h e=>by rw [e,beq_refl] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 have hE6:∀e∈E,e∈six:=by
  rcases hE with rfl|⟨e,he,rfl,_⟩
  . simp
  . intro e' he';simp only [mem_singleton] at he';rw [he'];exact he
 classical
 have hCS:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ E Z):=by
  rintro x (hx|hx)
  . exact hS hx
  . exact Or.inr hx
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,(NSh.of_sol hmin).mono hCS⟩
 have hbd:∀x∈S,x&&&mz Z=x:=by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩|h
  . rw [Nat.and_assoc,Nat.and_self]
  . simp at h;rcases h with rfl|rfl<;>simp
 obtain ⟨h0,h1⟩:=hm.proper hT (nb hp0) (nb hp1) hbd
 have hSW:(S:Set ℕ)⊆WZ E Z:=by
  intro x hx
  rcases hS hx with h|h
  . exact h
  . simp at h;rcases h with rfl|rfl
    . exact absurd hx h0
    . exact absurd hx h1
 have hproj:∀e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:=by
  intro e he
  obtain ⟨⟨a,b⟩,c⟩:=hp2 e he
  exact ⟨eq_of_beq_eq_true a,nb b,nb c⟩
 have hno:∀e∈Q,∀q < e.2,¬ Sol Z0 (mz e.1) (tz Z&&&mz e.1) q (C (mz e.1) (Im (mz e.1) S)):=by
  intro e he q hq hs
  have h3:=(hproj e he).1
  rw [tz_sub h3] at hs
  exact hI e he q hq (hs.mono le_rfl (Cm_ (Im_WZ h3 hSW)))
 have htk:=hm.size.2
 have hpw:pwr E Z=0∨pwr E Z∈S:=by
  rcases hE with rfl|⟨e,he,rfl,hraw⟩
  . exact Or.inl rfl
  . by_contra hc
    push Not at hc
    refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
    intro x hx
    obtain ⟨w,hw,rfl⟩:=hSW hx
    simp only [rawL,mem_append,map_cons,map_nil,mem_singleton] at hw
    rcases hw with hw|rfl
    . exact Or.inl ⟨w,by simp [rawL,hw],rfl⟩
    . have hx:xw e&&&mz Z∈S:=by simpa using hx
      exact absurd (show pwr [e] Z∈S from hx) hc.2
 obtain ⟨a1,a2,a3⟩:=aSp (lz Z) (PZ Q) (mz Z) (rawL E)
 set v:=(avl (lz Z) (PZ Q) (mz Z) (rawL E)).filter (λ w=>decide (w.s∈S)) with hv
 have hsub:v.Sublist (avl (lz Z) (PZ Q) (mz Z) (rawL E)):=filter_sublist
 have hnd:(v.map W.s).Nodup:=by
  rw [List.Nodup,pairwise_map]
  exact (a1.sublist hsub).imp λ h=>Nat.ne_of_gt h
 have hrep:Rep v S:=by
  refine ⟨hnd,Finset.ext λ x=>?_⟩
  rw [mem_toFinset,mem_map]
  constructor
  . rintro ⟨w,hw,rfl⟩
    rw [hv,mem_filter] at hw;simpa using hw.2
  . intro hx
    obtain ⟨w,hw,rfl⟩:=hSW hx
    obtain ⟨w',hw',e⟩:=a3 w hw (λ e=>h0 (e▸hx)) (λ e=>h1 (e▸hx))
    exact ⟨w',by rw [hv,mem_filter];exact ⟨hw',by simpa [e] using hx⟩,e⟩
 have hwok:∀w∈v,WOk (PZ Q) w:=by
  intro w hw
  obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact mkW_ok _ _ _
 have hcod:∀w∈v,w.r=RZ E Z w.s:=by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw)
  have:x&&&mz Z∈WZ E Z:=⟨x,hx,rfl⟩
  change 3=RZ E Z (x&&&mz Z)
  rw [RZ,if_pos this]
 have hgood:∀w∈v,Good (lz Z) w.s:=by
  intro w hw
  obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact wGd (rLs hE6 hx) Z
 have hPlen:(PZ Q).length=Q.length:=by simp [PZ]
 have hPget:∀j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L-1)).1∧Q.getD j (0,L-1)∈Q:=by
  intro j hj
  rw [hPlen] at hj
  simp [PZ,getD_eq_getElem?_getD,getElem?_map,getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ _=>16)) (tz Z):=by
  refine ⟨λ i hi=>lz_lg Z i hi,λ j hj=>?_,?_⟩
  . obtain ⟨e1,e2⟩:=hPget j hj
    have h3:=hproj _ e2
    rw [e1,tz_sub h3.1];exact h3
  . rw [pL_pk,length_map,hPlen]
    refine pCg λ j hj=>?_
    rw [getD_eq_getElem?_getD,getElem?_map,getElem?_eq_getElem hj];rfl
 have hcl:Cl false (PZ Q) (tz Z) (L-1) t (λ j=>L-1-(Q.getD j (0,L-1)).2) S:=by
  intro j hj q hq
  obtain ⟨e1,e2⟩:=hPget j hj
  have hq':q+(L-1-(Q.getD j (0,L-1)).2) < L-1:=hq
  rw [e1];exact hno _ e2 q (by omega)
 have hle:=cLe X hrep hwok hcl hm (by omega)
 have hst:StOk false (PZ Q) (tz Z) (lz Z) (L-1) t (pL (Q.map λ e=>16+(L-1-e.2))-sumc v) v S:=by
  have hspok:∀w∈v,SpOk (lz Z) w:=λ w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact kWs _ _ _
  refine ⟨hrep,hwok,hgood,hspok,_,λ j _=>by omega,hcl,?_⟩
  rw [sEq hwok,pk16,pSb]
  intro j hj;have:=hle j hj;omega
 have hcov:∀i,(lz Z).testBit i=true→(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:=by
  intro i hli
  right
  rw [cvB]
  obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=lz_lg Z i hli
  obtain ⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2
  obtain ⟨w',hw',rfl⟩:=hrep.mem.1 hw
  exact ⟨w',hw',by rw [spB,hli,psE,hs];rfl⟩
 have hsz:=hm.size.1
 have hcard:=hrep.card
 have hble:ble v.length (Nat.sub (Nat.succ (L-1)) t)=true:=ble_eq_true_of_le (by
  change v.length≤L-1+1-t;omega)
 have hhas:hasP (pwr E Z) v=true:=hPk (hpw.imp id λ h=>hrep.mem.1 h)
 have all:∀p∈M,topC (lz Z) (mz Z) (pL (Q.map λ _=>16)) (L-1) p.1 p.2 (L-1) t (pL (Q.map λ e=>16+(L-1-e.2))-sumc v) v=false:=by
  intro p hpM
  have h2:=hchk p hpM
  simp only [chk,frc_eq,st_eq] at h2
  have h3:=aSf (by simp) h2 v hsub hcov
  simp only [stV,bR,hhas,hble,Bool.cond_true] at h3
  exact chS X (f:=λ z r=>topC (lz Z) (mz Z) _ (L-1) p.1 p.2 (L-1) t z r) (λ h=>rfl) hst hm (by omega) h3
 have hmax0:max0 v=0:=max0_zero λ w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);simp [mkW,mkWC]
 refine tCd X (RZ_R E Z) (R2_ E Z) all hst hcod hmax0 (by omega) hl ?_ hchoice
 intro q u _ hq _ hs
 rw [RZ_set] at hs
 refine hmin q hq (hs.sol.mono le_rfl ?_)
 rintro x ((hx|hx)|hx)
 . exact Or.inl hx
 . exact Or.inl (hSW hx)
 . exact Or.inr hx
theorem iOL {E Q:List (ℕ×ℕ)} {Z L k t:ℕ} {S:Finset ℕ}
 (hE:E=[]∨∃e∈six,E=[e]∧Imp [] Z L) (hp:pOk Z Q=true) (hL:L≤15)
 (hI:∀e∈Q,Imp E e.1 e.2)
 (hk:k < L) (hS:(S:Set ℕ)⊆C (mz Z) (WZ E Z)) (hl:Live Z0 (mz Z) (tz Z) k t S)
 (hmin:∀q < k,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)))
 (hb:(∃e∈Q,L≤e.2)∨∃M:List (ℕ×ℕ),mFl M=true∧∀p∈M,chk E Q Z (L-1) t p.1 p.2=false):False:=by
 have hp':=hp
 simp only [pOk,and_eq_true,not_eq_true',all_eq_true] at hp'
 have nb:∀{x y:ℕ},beq x y=false -> x≠y:=λ h e=>by rw [e,beq_refl] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 have hCS:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ E Z):=by rintro x (hx|hx);exact hS hx;exact Or.inr hx
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,(NSh.of_sol hmin).mono hCS⟩
 have hbd:∀x∈S,x&&&mz Z=x:=by
  intro x hx;rcases hS hx with ⟨w,_,rfl⟩|h
  . rw [Nat.and_assoc,Nat.and_self]
  . simp at h;rcases h with rfl|rfl<;>simp
 obtain ⟨h0,h1⟩:=hm.proper hT (nb hp'.1.1) (nb hp'.1.2) hbd
 have hSW:(S:Set ℕ)⊆WZ E Z:=by
  intro x hx;rcases hS hx with h|h
  . exact h
  . simp at h;rcases h with rfl|rfl;exact absurd hx h0;exact absurd hx h1
 rcases hb with ⟨e,he,hle⟩|⟨M,hMf,hchk⟩
 . obtain ⟨⟨a,b⟩,c⟩:=hp'.2 e he
   have h3:mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:=⟨eq_of_beq_eq_true a,nb b,nb c⟩
   obtain ⟨q',hq',hs'⟩:=hm.const h3.1 (by rw [tz_sub h3.1];exact h3.2.1) (by rw [tz_sub h3.1];exact h3.2.2)
   rw [tz_sub h3.1] at hs'
   exact hI e he q' (by omega) (hs'.mono le_rfl (Cm_ (Im_WZ h3.1 hSW)))
 . refine iOLd hE hp hL hI hk hS hl hmin M hchk (mFC (RZ_R E Z) (R2_ E Z) hMf hl ?_)
   intro q u _ hq _ hs;rw [RZ_set] at hs
   refine hmin q hq (hs.sol.mono le_rfl ?_)
   rintro x ((hx|hx)|hx);exact Or.inl hx;exact Or.inl (hSW hx);exact Or.inr hx
theorem imp_of {E Q:List (ℕ×ℕ)} {Z L:ℕ} (hE:E=[]∨∃e∈six,E=[e]∧Imp [] Z L) (hp:pOk Z Q=true) (hL:L≤15) (hI:∀e∈Q,Imp E e.1 e.2)
 (hb:(∃e∈Q,L≤e.2)∨∀t < L,∃M:List (ℕ×ℕ),mFl M=true∧∀p∈M,chk E Q Z (L-1) t p.1 p.2=false):Imp E Z L:=by
 classical
 intro q hq hsol
 have hex:∃q,Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)):=⟨q,hsol⟩
 have hqL:find hex < L:=lt_of_le_of_lt (find_min' hex hsol) hq
 obtain ⟨k,hk,t,S,hS,hl⟩:=(find_spec hex).live
 have hkeq:k=find hex:=le_antisymm hk (find_min' hex (hl.sol.mono le_rfl hS))
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,(NSh.of_sol λ q' hq'=>Nat.find_min hex (by omega)).mono (by rintro x (hx|hx);exact hS hx;exact Or.inr hx)⟩
 exact iOL hE hp hL hI (by omega) hS hl (λ q' hq'=>Nat.find_min hex (by omega))
  (hb.imp id λ h=>h t (lt_of_le_of_lt hm.size.2 (by omega)))
def FF:ℕ:=2 ^ (2*MM)-1
lemma ffull:mFl [(FF,1)]=true:=by decide +kernel
noncomputable def okT (E Q:List (ℕ×ℕ)) (Z L:ℕ) (ts:List ℕ):Bool:=ts.all (λ t=>!chk E Q Z (L-1) t FF 1)
noncomputable def okE (E Q:List (ℕ×ℕ)) (e:ℕ×ℕ):Bool:=pOk e.1 Q&&ble e.2 15&&(Q.any (λ x=>ble e.2 x.2)||okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q:List (ℕ×ℕ)} {e:ℕ×ℕ} (hE:E=[]∨∃e'∈six,E=[e']∧Imp [] e.1 e.2) (h:okE E Q e=true) (hI:∀e'∈Q,Imp E e'.1 e'.2):Imp E e.1 e.2:=by
 simp only [okE,okT,and_eq_true,or_eq_true,any_eq_true,all_eq_true,mem_range,not_eq_true'] at h
 refine imp_of hE h.1.1 (le_of_ble_eq_true h.1.2) hI (h.2.imp (λ ⟨x,hx,hx2⟩=>⟨x,hx,le_of_ble_eq_true hx2⟩) λ h t ht=>
  ⟨[(FF,1)],ffull,λ p hp=>?_⟩)
 simp only [mem_singleton] at hp;subst hp;exact h t ht
def pr (T:List (ℕ×ℕ)) (Z:ℕ):List (ℕ×ℕ):=T.filter (λ e=>beq (land Z e.1) Z&&!beq Z e.1)
lemma okAll {T U:List (ℕ×ℕ)} (h:U.all (λ e=>okE [] (pr T e.1) e)=true)
 (hT:∀e∈T,Imp [] e.1 e.2):∀e∈U,Imp [] e.1 e.2:=λ e he=>imp_okE
 (Or.inl rfl) (all_eq_true.1 h e he) (λ e' h'=>hT e' (mem_of_mem_filter h'))
lemma apI {E A B:List (ℕ×ℕ)} (ha:∀e∈A,Imp E e.1 e.2) (hb:∀e∈B,Imp E e.1 e.2):∀e∈A ++ B,Imp E e.1 e.2:=λ e he=>
 (mem_append.1 he).elim (ha e) (hb e)
noncomputable def okS (T:List (ℕ×ℕ)) (Z K:ℕ) (p:ℕ×ℕ×ℕ):Bool:=!chk [] (pr T Z) Z K p.1 p.2.1 p.2.2
def selT (M:List (ℕ×ℕ×ℕ)) (t:ℕ):List (ℕ×ℕ):=(M.filter (λ p=>beq p.1 t)).map Prod.snd
def cut0:List (ℕ×ℕ):=[]
lemma bounds0:∀e∈cut0,Imp [] e.1 e.2:=by simp [cut0]
def f1p0:List (ℕ×ℕ):=[(88,4),(100,4),(112,4),(176,4),(304,4),(560,4),(1153,4),(1288,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f1p0Ts:f1p0.all (λ e=>okE [] (pr cut0 e.1) e)=true:=by decide +kernel
lemma f1p0Bd:∀e∈f1p0,Imp [] e.1 e.2:=okAll f1p0Ts bounds0
def f1p1:List (ℕ×ℕ):=[(1312,4),(2177,4),(2564,4),(2576,4),(3076,4),(3080,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f1p1Ts:f1p1.all (λ e=>okE [] (pr cut0 e.1) e)=true:=by decide +kernel
lemma f1p1Bd:∀e∈f1p1,Imp [] e.1 e.2:=okAll f1p1Ts bounds0
def cut1:=(f1p0 ++ (f1p1)) ++ cut0
lemma bn1:∀e∈cut1,Imp [] e.1 e.2:=apI (apI f1p0Bd (f1p1Bd)) bounds0
def f2p0:List (ℕ×ℕ):=[(48,7),(24,5),(36,5),(66,4),(68,5),(72,5),(80,5),(96,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f2p0Ts:f2p0.all (λ e=>okE [] (pr cut1 e.1) e)=true:=by decide +kernel
lemma f2p0Bd:∀e∈f2p0,Imp [] e.1 e.2:=okAll f2p0Ts bn1
def f2p1:List (ℕ×ℕ):=[(129,5),(132,6),(136,6),(144,5),(160,5),(264,5),(272,5),(516,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f2p1Ts:f2p1.all (λ e=>okE [] (pr cut1 e.1) e)=true:=by decide +kernel
lemma f2p1Bd:∀e∈f2p1,Imp [] e.1 e.2:=okAll f2p1Ts bn1
def f2p2:List (ℕ×ℕ):=[(544,5),(1025,5),(1028,5),(1032,5),(1056,5),(1152,5),(1280,5),(2049,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f2p2Ts:f2p2.all (λ e=>okE [] (pr cut1 e.1) e)=true:=by decide +kernel
lemma f2p2Bd:∀e∈f2p2,Imp [] e.1 e.2:=okAll f2p2Ts bn1
def f2p3:List (ℕ×ℕ):=[(2052,5),(2056,5),(2064,5),(2176,5),(2560,5),(3072,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f2p3Ts:f2p3.all (λ e=>okE [] (pr cut1 e.1) e)=true:=by decide +kernel
lemma f2p3Bd:∀e∈f2p3,Imp [] e.1 e.2:=okAll f2p3Ts bn1
def cut2:=(f2p0 ++ (f2p1 ++ (f2p2 ++ (f2p3)))) ++ cut1
lemma bn2:∀e∈cut2,Imp [] e.1 e.2:=apI (apI f2p0Bd (apI f2p1Bd (apI f2p2Bd (f2p3Bd)))) bn1
def f3p0:List (ℕ×ℕ):=[(128,9),(4,8),(8,8),(256,7),(512,7),(64,7),(1,6),(2,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f3p0Ts:f3p0.all (λ e=>okE [] (pr cut2 e.1) e)=true:=by decide +kernel
lemma f3p0Bd:∀e∈f3p0,Imp [] e.1 e.2:=okAll f3p0Ts bn2
def f3p1:List (ℕ×ℕ):=[(16,8),(32,8),(1024,8),(2048,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f3p1Ts:f3p1.all (λ e=>okE [] (pr cut2 e.1) e)=true:=by decide +kernel
lemma f3p1Bd:∀e∈f3p1,Imp [] e.1 e.2:=okAll f3p1Ts bn2
def cut3:=(f3p0 ++ (f3p1)) ++ cut2
lemma bn3:∀e∈cut3,Imp [] e.1 e.2:=apI (apI f3p0Bd (f3p1Bd)) bn2
lemma Stp.lCt {m T q u S} (h:Stp m T q u S):
 ∃k t,∃S0:Finset ℕ,k≤q∧t≤u∧u+k≤q+t ∧
  (S0:Set ℕ)⊆S∧Live Z0 m T k t S0:=by
 induction h with
 | @done S h=>exact ⟨0,0,{T},le_rfl,le_rfl,le_rfl,by simpa using h,.stop⟩
 | @un q u S a ha _ ih=>
  obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩:=ih
  by_cases hg:a^^^m∈S1
  . refine ⟨k+1,t+1,insert a (S1.erase (a^^^m)),by omega,by omega,by omega,?_,.un (by rwa [insert_erase hg])⟩
    intro x hx
    simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    . exact ha
    . exact (hs h1).resolve_left h2
  . exact ⟨k,t,S1,by omega,by omega,by omega,λ x hx=>(hs hx).resolve_left (λ e=>hg (e▸hx)),hl⟩
 | @bi q u S d a b ha hb _ ih=>
  obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  . by_cases hab:a=b
    . subst hab;rw [op_self] at hs
      exact ⟨k,t,S1,by omega,by omega,by omega,λ x hx=>(hs hx).elim (λ e=>e▸ha) id,hl⟩
    refine ⟨k+1,t,insert a (insert b (S1.erase (op d a b))),by omega,by omega,by omega,?_,.bi hab (al0 _ _ _) (by rwa [insert_erase hg])⟩
    intro x hx
    simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    . exact ha
    . exact hb
    . exact (hs h1).resolve_left h2
  . exact ⟨k,t,S1,by omega,by omega,by omega,λ x hx=>(hs hx).resolve_left (λ e=>hg (e▸hx)),hl⟩
namespace BS
noncomputable section core
def d2W (w:W):W:=Bool.rec (motive:=λ _=>W) w ⟨w.s,w.a,w.b,w.c,0,w.p,w.q,w.sp0,w.spN⟩ (beq w.r 2)
def dem2 (v:List W):List W:=List.rec (motive:=λ _=>List W) [] (λ w _ ih=>d2W w :: ih) v
def ls2 (v:List W):Nat:=List.rec (motive:=λ _=>Nat) 0 (λ w _ ih=>Bool.rec (motive:=λ _=>Nat) ih w.s (beq w.r 2)) v
def mO2 (thr:Nat) (f:Nat→List W→Bool) (m g e n z:Nat) (v:List W) (a c:W) (oa oc:Bool) (s p q x y:Nat):Bool:=
 Bool.rec (motive:=λ _=>Bool) (mR_ 2 f m g e n z v a c oa oc s p q x y) false (ble s thr)
def n2_ (f:Nat→List W→Bool) (d:Bool) (l m g e n z:Nat) (v:List W) (go:(X0→X0→Bool)→List X0→Bool):Bool:=
 (λ h=>(λ xs=>Bool.rec (motive:=λ _=>Bool) (go (pair (f0 h)) xs)
  (Bool.rec (motive:=λ _=>Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (ble (Nat.succ n) e)) (ble n e))
  (mkX d l (wW0 d l v) v))
 (mR_ 2 f m g e (pred n) z v)
def pNP (hf ho:X0→X0→Bool) (xs:List X0):Bool:=
 List.rec (motive:=λ _=>List X0→List X0→Bool) (λ _ _=>false)
  (λ a r ih z0 z3=>
   Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool) (ih z0 (a :: z3)) true (scan (ho a) z0))
     (Bool.rec (motive:=λ _=>Bool)
      (Bool.rec (motive:=λ _=>Bool) (ih (a :: z0) z3) true (scan (ho a) z3))
      true (scan (ho a) z0))
     (beq a.w.r 0))
    (Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool)
      (Bool.rec (motive:=λ _=>Bool) (ih z0 z3) true (scan (hf a) z3))
      true (scan (hf a) z0))
     true (scan (hf a) r))
    (beq a.w.r 2)) xs [] []
def nNP (f:Nat→List W→Bool) (d:Bool) (l m g e n z:Nat) (v:List W):Bool:=
 (λ v1=>(λ thr=>(λ hf=>(λ ho=>(λ xs=>
  Bool.rec (motive:=λ _=>Bool) (pNP (pair (f0 hf)) (pair (f0 ho)) xs)
   (Bool.rec (motive:=λ _=>Bool) (pNP (pair (f1 hf)) (pair (f1 ho)) xs) (pNP (pair (f2 hf)) (pair (f2 ho)) xs) (ble (Nat.succ n) e))
   (ble n e))
  (mkX d l (wW0 d l v) v))
  (mO2 thr f m g e (pred n) z v1))
  (mR_ 2 f m g e (pred n) z v1))
  (ls2 v))
  (dem2 v)
def nS2 (H:ℕ) (f:ℕ→List W→Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (go:(X0→X0→Bool)→List X0→Bool):Bool:=
 (λ h=>(λ xs=>Bool.rec (motive:=λ _=>Bool) (go (prS H (f0 h)) xs)
  (Bool.rec (motive:=λ _=>Bool) (go (prS H (f1 h)) xs) (go (prS H (f2 h)) xs) (ble (Nat.succ n) e)) (ble n e))
  (mkX d l (wW0 d l v) v))
 (mR_ 2 f m g e (pred n) z v)
lemma n2E (H:ℕ) (f:ℕ→List W→Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (hv:∀w∈v,SpOk l w) (go:(X0→X0→Bool)→List X0→Bool):
 nS2 H f d l m g e n z v go=go (prS H (mF n e (mR_ 2 f m g e (pred n) z v))) (v.map (mkx d l (wst d l v))):=by
 rw [← mkX_eq hv];unfold nS2 mF
 cases ble n e<;>cases ble (Nat.succ n) e<;>rfl
def mv (F:Nat→Nat→Nat→List W→Bool) (l m g k t z:Nat) (v:List W) (y:Nat):Bool:=
 (λ n=>Bool.rec (motive:=λ _=>Bool) (prd t (λ s=>(λ v'=>ntC true (pos s) l (λ q z v=>tst (pos s) l (Nat.sub k s) v (λ y=>
  Bool.rec (motive:=λ _=>Bool) (prd s (λ s=>ntC true (pos s) l (λ q' z v=>tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (λ y=>
   node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pQ_ q q')))
   m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v)) true
   (n2_ (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pP_ q))))
  m g (Nat.sub (Nat.sub k s) y) n z 0 v') (frz v))) true
  (nNP (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v)) v.length
def look (l m g:Nat) (fuel:Nat):Nat→Nat→Nat→List W→Bool:=
 Nat.rec (motive:=λ _=>Nat→Nat→Nat→List W→Bool) (λ _ _ _ _=>true)
  (λ _ ih k t z v=>Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y=>mv ih l m g k t z v y)) true (ble v.length 1)) fuel
def lk1 (l m g K:Nat) (fuel:Nat):Nat→Nat→Nat→List W→Bool:=
 Nat.rec (motive:=λ _=>Nat→Nat→Nat→List W→Bool) (λ _ _ _ _=>true)
  (λ _ ih k t z v=>Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y=>
   Bool.rec (motive:=λ _=>Bool) (mv (look l m g K) l m g k t z v y) true
    (nodeO (max0 v) (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pS_))) true (ble v.length 1)) fuel
end core
lemma dws (w:W):(d2W w).s=w.s:=by unfold d2W;cases beq w.r 2<;>rfl
lemma dwa (w:W):(d2W w).a=w.a:=by unfold d2W;cases beq w.r 2<;>rfl
lemma dwb (w:W):(d2W w).b=w.b:=by unfold d2W;cases beq w.r 2<;>rfl
lemma dwc (w:W):(d2W w).c=w.c:=by unfold d2W;cases beq w.r 2<;>rfl
lemma dwp (w:W):(d2W w).p=w.p:=by unfold d2W;cases beq w.r 2<;>rfl
lemma dwq (w:W):(d2W w).q=w.q:=by unfold d2W;cases beq w.r 2<;>rfl
lemma dw0 (w:W):(d2W w).sp0=w.sp0:=by unfold d2W;cases beq w.r 2<;>rfl
lemma dwN (w:W):(d2W w).spN=w.spN:=by unfold d2W;cases beq w.r 2<;>rfl
lemma dw2 (w:W):(d2W w).r≠2:=by
 unfold d2W;cases h:beq w.r 2 with
 | true=>simp
 | false=>exact λ e=>by rw [e,beq_refl] at h;simp at h
lemma dwr (w:W):(d2W w).r=0∨(d2W w).r=w.r:=by
 unfold d2W;cases beq w.r 2<;>simp
lemma d2e (v:List W):dem2 v=v.map d2W:=by
 induction v with|nil=>rfl|cons w t ih=>change d2W w :: dem2 t=_;rw [ih];rfl
lemma d2m {v:List W} {w:W} (hw:w∈dem2 v):∃w0∈v,w=d2W w0:=by
 rw [d2e,mem_map] at hw;obtain ⟨w0,hw0,rfl⟩:=hw;exact ⟨w0,hw0,rfl⟩
lemma d2ms (v:List W):(dem2 v).map W.s=v.map W.s:=by
 rw [d2e,map_map];exact List.map_congr_left λ w _=>dws w
lemma d2l (v:List W):(dem2 v).length=v.length:=by
 have:=congrArg List.length (d2ms v);simpa using this
lemma d2c (v:List W) (j:ℕ):cnt (dem2 v) j=cnt v j:=by
 induction v with
 | nil=>rfl
 | cons w t ih=>change fl (d2W w) j+cnt (dem2 t) j=fl w j+cnt t j;simp only [fl,dwc,ih]
lemma d2w (d:Bool) (l:ℕ) (v:List W):wst d l (dem2 v)=wst d l v:=by
 have aux:∀a b,tGo d l (dem2 v) a b=tGo d l v a b:=by
  induction v with
  | nil=>intro a b;rfl
  | cons w t ih=>
   intro a b
   change tGo d l (dem2 t) (lor a (sp d l (d2W w).s)) (lor b (land a (sp d l (d2W w).s)))=_
   rw [dws,ih];rfl
 unfold wst twice;exact congrArg (Nat.xor l) (aux 0 0)
lemma d2o {P:List ℕ} {T l k t z:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk true P T l k t z v S):
 StOk true P T l k t z (dem2 v) S:=by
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
lemma l2z {v:List W} (h:∀w∈v,w.r≠2):ls2 v=0:=by
 induction v with
 | nil=>rfl
 | cons w t ih=>
  change Bool.rec (motive:=λ _=>Nat) (ls2 t) w.s (beq w.r 2)=0
  have hne:beq w.r 2=false:=beq_f (h w (by simp))
  rw [hne];exact ih (λ u hu=>h u (by simp [hu]))
lemma l2l {v:List W} {last:ℕ} (h:∀w∈v,w.r=2 -> w.s=last):ls2 v≤last:=by
 induction v with
 | nil=>simp [ls2]
 | cons w t ih=>
  change Bool.rec (motive:=λ _=>Nat) (ls2 t) w.s (beq w.r 2)≤last
  cases h2:beq w.r 2 with
  | true=>simp only [h w (by simp) (eq_of_beq_eq_true h2),le_rfl]
  | false=>exact ih (λ u hu=>h u (by simp [hu]))
lemma mRd {nr:ℕ} {f:ℕ→List W→Bool} {m g e n z:ℕ} {v1:List W} {a c:W} {da dc:Bool} {s p q x y:ℕ}:
 mR_ nr f m g e n z v1 (d2W a) (d2W c) da dc s p q x y=mR_ nr f m g e n z v1 a c da dc s p q x y:=by
 unfold mR_;simp only [dwc,dws]
lemma mFmd {nr n e:ℕ} {f:ℕ→List W→Bool} {m g n' z:ℕ} {v1:List W} {a c:W} {da dc:Bool} {s p q x y:ℕ}:
 mF n e (mR_ nr f m g e n' z v1) (d2W a) (d2W c) da dc s p q x y =
 mF n e (mR_ nr f m g e n' z v1) a c da dc s p q x y:=by
 unfold mF
 cases b1:ble n e<;>cases b2:ble (Nat.succ n) e<;>simp only [b1,b2,Bool.cond_false,Bool.cond_true,f0,f1,f2,bR,mRd]
lemma mO2e {thr:ℕ} {f:ℕ→List W→Bool} {m g e n z:ℕ} {v:List W} {a c:W} {da dc:Bool} {s p q x y:ℕ} (hlt:thr < s):
 mO2 thr f m g e n z v a c da dc s p q x y=mR_ 2 f m g e n z v a c da dc s p q x y:=by
 have hb:ble s thr=false:=eq_false_iff.2 λ h=>by have:=le_of_ble_eq_true h;omega
 unfold mO2;rw [hb]
lemma mFm2 {thr n e:ℕ} {f:ℕ→List W→Bool} {m g n' z:ℕ} {v:List W} {a c:W} {da dc:Bool} {s p q x y:ℕ}
 (hlt:thr < s) (h:mF n e (mO2 thr f m g e n' z v) a c da dc s p q x y=false):
 mF n e (mR_ 2 f m g e n' z v) a c da dc s p q x y=false:=by
 unfold mF at h ⊢
 cases b1:ble n e<;>cases b2:ble (Nat.succ n) e<;>simp only [b1,b2,Bool.cond_false,Bool.cond_true,f0,f1,f2,bR,mO2e hlt] at h ⊢<;>exact h
lemma n2e (f:ℕ→List W→Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (hv:∀w∈v,SpOk l w) (go:(X0→X0→Bool)→List X0→Bool):
 n2_ f d l m g e n z v go=go (pair (mF n e (mR_ 2 f m g e (pred n) z v))) (v.map (mkx d l (wst d l v))):=by
 rw [← mkX_eq hv];unfold n2_ mF
 cases ble n e<;>cases ble (Nat.succ n) e<;>rfl
lemma nNPe (f:ℕ→List W→Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (hv:∀w∈v,SpOk l w):
 nNP f d l m g e n z v =
  pNP (pair (mF n e (mR_ 2 f m g e (pred n) z (dem2 v))))
   (pair (mF n e (mO2 (ls2 v) f m g e (pred n) z (dem2 v))))
   (v.map (mkx d l (wst d l v))):=by
 rw [← mkX_eq hv];unfold nNP mF
 cases ble n e<;>cases ble (Nat.succ n) e<;>rfl
lemma pNPa {hf ho:X0→X0→Bool}:∀(xs z0 z3:List X0),
 List.rec (motive:=λ _=>List X0→List X0→Bool) (λ _ _=>false)
  (λ a r ih z0 z3=>
   Bool.rec (motive:=λ _=>Bool)
    (Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool) (ih z0 (a :: z3)) true (scan (ho a) z0))
     (Bool.rec (motive:=λ _=>Bool)
      (Bool.rec (motive:=λ _=>Bool) (ih (a :: z0) z3) true (scan (ho a) z3))
      true (scan (ho a) z0))
     (beq a.w.r 0))
    (Bool.rec (motive:=λ _=>Bool)
     (Bool.rec (motive:=λ _=>Bool)
      (Bool.rec (motive:=λ _=>Bool) (ih z0 z3) true (scan (hf a) z3))
      true (scan (hf a) z0))
     true (scan (hf a) r))
    (beq a.w.r 2)) xs z0 z3=false →
 (∀a∈xs,a.w.r=2→∀c∈z0,hf a c=false) ∧
 (∀a∈xs,a.w.r=2→∀c∈z3,hf a c=false) ∧
 (∀a∈xs,a.w.r=0→∀c∈z0,ho a c=false) ∧
 (∀a∈xs,a.w.r=0→∀c∈z3,ho a c=false) ∧
 (∀a∈xs,a.w.r≠2 -> a.w.r≠0→∀c∈z0,ho a c=false) ∧
 (∀a∈xs,∀c∈xs,a≠c→(a.w.r=2∨c.w.r=2) -> hf a c=false∨hf c a=false) ∧
 (∀a∈xs,∀c∈xs,a≠c -> a.w.r≠2 -> c.w.r≠2→(a.w.r=0∨c.w.r=0) -> ho a c=false∨ho c a=false):=by
 intro xs;induction xs with
 | nil=>intro z0 z3 _;exact ⟨by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩
 | cons u r ih=>
  intro z0 z3 hp
  change Bool.rec (motive:=λ _=>Bool) _ _ (beq u.w.r 2)=false at hp
  cases hu2:beq u.w.r 2 with
  | true=>
   have eu2:u.w.r=2:=eq_of_beq_eq_true hu2
   rw [hu2] at hp;dsimp only at hp
   cases hsr:scan (hf u) r with
   | true=>rw [hsr] at hp;simp at hp
   | false=>
    rw [hsr] at hp;dsimp only at hp
    cases hs0:scan (hf u) z0 with
    | true=>rw [hs0] at hp;simp at hp
    | false=>
     rw [hs0] at hp;dsimp only at hp
     cases hs3:scan (hf u) z3 with
     | true=>rw [hs3] at hp;simp at hp
     | false=>
      rw [hs3] at hp;dsimp only at hp
      obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩:=ih z0 z3 hp
      refine ⟨λ a ha ha2 c hc=>?_,λ a ha ha2 c hc=>?_,λ a ha ha0 c hc=>?_,λ a ha ha0 c hc=>?_,λ a ha ha2 ha0 c hc=>?_,λ a ha c hc hne hr=>?_,λ a ha c hc hne ha2 hc2 hr=>?_⟩
      . simp only [mem_cons] at ha;rcases ha with rfl|ha;exact sF0 hs0 c hc;exact q1 a ha ha2 c hc
      . simp only [mem_cons] at ha;rcases ha with rfl|ha;exact sF0 hs3 c hc;exact q2 a ha ha2 c hc
      . simp only [mem_cons] at ha;rcases ha with rfl|ha;omega;exact q3 a ha ha0 c hc
      . simp only [mem_cons] at ha;rcases ha with rfl|ha;omega;exact q4 a ha ha0 c hc
      . simp only [mem_cons] at ha;rcases ha with rfl|ha;exact absurd eu2 ha2;exact q5 a ha ha2 ha0 c hc
      . simp only [mem_cons] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
        . exact absurd rfl hne
        . exact Or.inl (sF0 hsr c hc)
        . exact Or.inr (sF0 hsr a ha)
        . exact q6 a ha c hc hne hr
      . simp only [mem_cons] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
        . exact absurd rfl hne
        . exact absurd eu2 ha2
        . exact absurd eu2 hc2
        . exact q7 a ha c hc hne ha2 hc2 hr
  | false=>
   have hu2ne:u.w.r≠2:=λ e=>by rw [e,beq_refl] at hu2;simp at hu2
   rw [hu2] at hp;dsimp only at hp
   cases hu0:beq u.w.r 0 with
   | true=>
    have eu0:u.w.r=0:=eq_of_beq_eq_true hu0
    rw [hu0] at hp;dsimp only at hp
    cases hs0:scan (ho u) z0 with
    | true=>rw [hs0] at hp;simp at hp
    | false=>
     rw [hs0] at hp;dsimp only at hp
     cases hs3:scan (ho u) z3 with
     | true=>rw [hs3] at hp;simp at hp
     | false=>
      rw [hs3] at hp;dsimp only at hp
      obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩:=ih (u :: z0) z3 hp
      refine ⟨λ a ha ha2 c hc=>?_,λ a ha ha2 c hc=>?_,λ a ha ha0 c hc=>?_,λ a ha ha0 c hc=>?_,λ a ha ha2 ha0 c hc=>?_,λ a ha c hc hne hr=>?_,λ a ha c hc hne ha2 hc2 hr=>?_⟩
      . simp only [mem_cons] at ha;rcases ha with rfl|ha;exact absurd ha2 hu2ne;exact q1 a ha ha2 c (by simp [hc])
      . simp only [mem_cons] at ha;rcases ha with rfl|ha;exact absurd ha2 hu2ne;exact q2 a ha ha2 c hc
      . simp only [mem_cons] at ha;rcases ha with rfl|ha;exact sF0 hs0 c hc;exact q3 a ha ha0 c (by simp [hc])
      . simp only [mem_cons] at ha;rcases ha with rfl|ha;exact sF0 hs3 c hc;exact q4 a ha ha0 c hc
      . simp only [mem_cons] at ha;rcases ha with rfl|ha;exact absurd eu0 ha0;exact q5 a ha ha2 ha0 c (by simp [hc])
      . simp only [mem_cons] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
        . exact absurd rfl hne
        . exact Or.inr (q1 c hc (hr.resolve_left hu2ne) a (by simp))
        . exact Or.inl (q1 a ha (hr.resolve_right hu2ne) c (by simp))
        . exact q6 a ha c hc hne hr
      . simp only [mem_cons] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
        . exact absurd rfl hne
        . by_cases hc0:c.w.r=0
          . exact Or.inr (q3 c hc hc0 a (by simp))
          . exact Or.inr (q5 c hc hc2 hc0 a (by simp))
        . by_cases ha0:a.w.r=0
          . exact Or.inl (q3 a ha ha0 c (by simp))
          . exact Or.inl (q5 a ha ha2 ha0 c (by simp))
        . exact q7 a ha c hc hne ha2 hc2 hr
   | false=>
    have hu0ne:u.w.r≠0:=λ e=>by rw [e,beq_refl] at hu0;simp at hu0
    rw [hu0] at hp;dsimp only at hp
    cases hs0:scan (ho u) z0 with
    | true=>rw [hs0] at hp;simp at hp
    | false=>
     rw [hs0] at hp;dsimp only at hp
     obtain ⟨q1,q2,q3,q4,q5,q6,q7⟩:=ih z0 (u :: z3) hp
     refine ⟨λ a ha ha2 c hc=>?_,λ a ha ha2 c hc=>?_,λ a ha ha0 c hc=>?_,λ a ha ha0 c hc=>?_,λ a ha ha2 ha0 c hc=>?_,λ a ha c hc hne hr=>?_,λ a ha c hc hne ha2 hc2 hr=>?_⟩
     . simp only [mem_cons] at ha;rcases ha with rfl|ha;exact absurd ha2 hu2ne;exact q1 a ha ha2 c hc
     . simp only [mem_cons] at ha;rcases ha with rfl|ha;exact absurd ha2 hu2ne;exact q2 a ha ha2 c (by simp [hc])
     . simp only [mem_cons] at ha;rcases ha with rfl|ha;exact absurd ha0 hu0ne;exact q3 a ha ha0 c hc
     . simp only [mem_cons] at ha;rcases ha with rfl|ha;exact absurd ha0 hu0ne;exact q4 a ha ha0 c (by simp [hc])
     . simp only [mem_cons] at ha;rcases ha with rfl|ha;exact sF0 hs0 c hc;exact q5 a ha ha2 ha0 c hc
     . simp only [mem_cons] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
       . exact absurd rfl hne
       . exact Or.inr (q2 c hc (hr.resolve_left hu2ne) a (by simp))
       . exact Or.inl (q2 a ha (hr.resolve_right hu2ne) c (by simp))
       . exact q6 a ha c hc hne hr
     . simp only [mem_cons] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
       . exact absurd rfl hne
       . exact Or.inr (q4 c hc (hr.resolve_left hu0ne) a (by simp))
       . exact Or.inl (q4 a ha (hr.resolve_right hu0ne) c (by simp))
       . exact q7 a ha c hc hne ha2 hc2 hr
lemma pNPf {hf ho:X0→X0→Bool} {xs:List X0} (hp:pNP hf ho xs=false)
 {a c:X0} (ha:a∈xs) (hc:c∈xs) (hne:a≠c) (hr:a.w.r=2∨c.w.r=2):
 hf a c=false∨hf c a=false:=(pNPa xs [] [] hp).2.2.2.2.2.1 a ha c hc hne hr
lemma pNPo {hf ho:X0→X0→Bool} {xs:List X0} (hp:pNP hf ho xs=false)
 {a c:X0} (ha:a∈xs) (hc:c∈xs) (hne:a≠c) (ha2:a.w.r≠2) (hc2:c.w.r≠2) (hr:a.w.r=0∨c.w.r=0):
 ho a c=false∨ho c a=false:=(pNPa xs [] [] hp).2.2.2.2.2.2 a ha c hc hne ha2 hc2 hr
def CP (R:ℕ→ℕ) (last:ℕ) (v:List W):Prop:=
 (∀w∈v,w.r=0∨w.r=2∨w.r=R w.s) ∧
 (∀w∈v,w.r=2 -> w.s=last∧last≠0) ∧
 (last≠0→∀w∈v,w.s=last -> w.r=2)
inductive HR (R:ℕ→ℕ) (m T:ℕ):ℕ→ℕ→Finset ℕ→ℕ→Prop
 | zero {k t:ℕ} {S:Finset ℕ}:Live R m T k t S→HR R m T k t S 0
 | succ {k t r:ℕ} {d:Bool} {a b:ℕ} {S S1:Finset ℕ}:
  Bi R d a b S S1→HR R m T k t S1 r→HR R m T (k+1) t S (r+1)
lemma HR.live {R:ℕ→ℕ} {m T k t r:ℕ} {S:Finset ℕ} (h:HR R m T k t S r):Live R m T k t S:=by
 induction h with
 | zero hl=>exact hl
 | succ hb _ ih=>exact hb.live ih
lemma HR.le {R:ℕ→ℕ} {m T k t r:ℕ} {S:Finset ℕ} (h:HR R m T k t S r):r≤k:=by
 induction h with
 | zero _=>exact Nat.zero_le _
 | succ _ _ ih=>omega
lemma swB {R:ℕ→ℕ} {d1 d2:Bool} {u1 v1 a c:ℕ} {S S1 S2:Finset ℕ}
 (hb1:Bi R d1 u1 v1 S S1) (hb2:Bi R d2 a c S1 S2)
 (hg1S:op d1 u1 v1∉S) (hag:a≠op d1 u1 v1) (hcg:c≠op d1 u1 v1):
 ∃S1',Bi R d2 a c S S1'∧Bi R d1 u1 v1 S1' S2:=by
 classical
 obtain ⟨huv,U1,eS,eS1,hal1⟩:=hb1
 obtain ⟨hac,U2,eS1',eS2,hal2⟩:=hb2
 set g1:=op d1 u1 v1;set g2:=op d2 a c
 have haS:a∈S:=by
  have ha1:a∈S1:=by rw [eS1'];simp
  rw [eS1,mem_insert] at ha1;have:=ha1.resolve_left hag
  rw [eS];simp [this]
 have hcS:c∈S:=by
  have hc1:c∈S1:=by rw [eS1'];simp
  rw [eS1,mem_insert] at hc1;have:=hc1.resolve_left hcg
  rw [eS];simp [this]
 have hg1U2:g1∈U2:=by
  have:g1∈S1:=by rw [eS1];simp
  rw [eS1',mem_insert,mem_insert] at this
  exact (this.resolve_left hag.symm).resolve_left hcg.symm
 let U1':Finset ℕ:=S.filter (λ x=>(x≠a∧x≠c)∨x∈S2∨x=u1∨x=v1)
 let S1':Finset ℕ:=insert g2 U1'
 let U2':Finset ℕ:=insert g2 (U2.erase g1)
 refine ⟨S1',⟨hac,U1',?_,rfl,hal2⟩,⟨huv,U2',?_,?_,hal1⟩⟩
 . ext x;simp only [mem_insert,U1',Finset.mem_filter]
   constructor
   . intro hx;rcases eq_or_ne x a with rfl|hxa;exact Or.inl rfl
     rcases eq_or_ne x c with rfl|hxc;exact Or.inr (Or.inl rfl)
     exact Or.inr (Or.inr ⟨hx,Or.inl ⟨hxa,hxc⟩⟩)
   . rintro (rfl|rfl|⟨hx,_⟩);exact haS;exact hcS;exact hx
 . ext x;simp only [S1',U1',U2',mem_insert,Finset.mem_filter,mem_erase]
   rcases eq_or_ne x g2 with rfl|hxg2
   . simp
   . rcases eq_or_ne x u1 with rfl|hxu
     . have:x∈S:=by rw [eS];simp
       simp [this]
     . rcases eq_or_ne x v1 with rfl|hxv
       . have:x∈S:=by rw [eS];simp
         simp [this]
       . simp only [hxg2,hxu,hxv,false_or,or_false]
         have hSU1:x∈S↔x∈U1:=by rw [eS];simp [hxu,hxv]
         constructor
         . rintro ⟨hxS,hcond⟩
           have hne1:x≠g1:=λ e=>hg1S (e▸hxS)
           have hxS1:x∈S1:=by rw [eS1];exact mem_insert_of_mem (hSU1.1 hxS)
           refine ⟨hne1,?_⟩
           rw [eS1',mem_insert,mem_insert] at hxS1
           rcases hcond with ⟨hxa,hxc⟩|hxS2
           . exact (hxS1.resolve_left hxa).resolve_left hxc
           . rw [eS2,mem_insert] at hxS2;exact hxS2.resolve_left hxg2
         . rintro ⟨hne1,hxU2⟩
           have hxS1:x∈S1:=by rw [eS1'];exact mem_insert_of_mem (mem_insert_of_mem hxU2)
           rw [eS1,mem_insert] at hxS1
           have hxS:x∈S:=hSU1.2 (hxS1.resolve_left hne1)
           exact ⟨hxS,Or.inr (by rw [eS2];exact mem_insert_of_mem hxU2)⟩
 . change S2=insert g1 U2'
   ext x;simp only [U2',mem_insert,mem_erase,eS2]
   rcases eq_or_ne x g1 with rfl|hne
   . simp [hg1U2]
   . simp [hne]
inductive RP (R:ℕ→ℕ) (m T:ℕ):ℕ→ℕ→ℕ→Finset ℕ→Prop
 | stop {last:ℕ}:RP R m T last 0 0 {T}
 | bi {last k t:ℕ} {d:Bool} {a b:ℕ} {S S1:Finset ℕ}:
  Bi R d a b S S1→(last=0∨a=last∨b=last∨last < op d a b) →
  RP R m T (op d a b) k t S1→RP R m T last (k+1) t S
 | un {last k t:ℕ} {a:ℕ} {S S1:Finset ℕ}:
  Un m a S S1 →
  (∀k0 d x y S',k+1=k0+1→Bi R d x y S S'→¬ Live R m T k0 (t+1) S') →
  Live R m T k t S1→RP R m T last (k+1) (t+1) S
lemma RP.live {R:ℕ→ℕ} {m T last k t:ℕ} {S:Finset ℕ} (h:RP R m T last k t S):Live R m T k t S:=by
 induction h with
 | stop=>exact .stop
 | bi hb _ _ ih=>exact hb.live ih
 | un hu _ hl=>exact hu.live hl
lemma h2rP {R:ℕ→ℕ} {m T:ℕ}:
 ∀(r k t last:ℕ) (S:Finset ℕ),
 HR R m T k t S r→¬ HR R m T k t S (r+1) →
 NSh m T k t (C m (S:Set ℕ)) →
 (last=0∨∀d a b S1,a≠last -> b≠last -> k≥1 -> r≥1→Bi R d a b S S1→HR R m T (k-1) t S1 (r-1) -> last < op d a b) →
 RP R m T last k t S:=by
 classical
 intro r;induction r with
 | zero=>
  intro k t last S hr hmax _ _
  have hnoBi:∀k0 d x y S',k=k0+1→Bi R d x y S S'→¬ Live R m T k0 t S':=by
   rintro k0 d x y S' rfl hb hl;exact hmax (.succ hb (.zero hl))
  cases hl:hr.live with
  | stop=>exact .stop
  | bi hab hal hl1=>exact absurd hl1 (hnoBi _ _ _ _ _ rfl ⟨hab,_,rfl,rfl,hal⟩)
  | un hl1=>exact .un ⟨_,rfl,rfl⟩ hnoBi hl1
 | succ r ih=>
  intro k t last S hr hmax hns hmin
  have hex:∃g,∃d a b S1,op d a b=g∧Bi R d a b S S1∧HR R m T (k-1) t S1 r:=by
   cases hr with|succ hb hr1=>exact ⟨_,_,_,_,_,rfl,hb,hr1⟩
  let g1:=find hex
  obtain ⟨d1,u1,v1,S1,eg1,hb1,hr1⟩:=find_spec hex
  have hk1:k=(k-1)+1:=by cases hr;simp
  have hcond:last=0∨u1=last∨v1=last∨last < op d1 u1 v1:=by
   rcases hmin with rfl|hmin;· exact Or.inl rfl
   by_cases hu:u1=last;· exact Or.inr (Or.inl hu)
   by_cases hv:v1=last;· exact Or.inr (Or.inr (Or.inl hv))
   exact Or.inr (Or.inr (Or.inr (hmin d1 u1 v1 S1 hu hv (by omega) (by omega) hb1 hr1)))
  have hmax1:¬ HR R m T (k-1) t S1 (r+1):=λ h=>hmax (by rw [hk1];exact .succ hb1 h)
  have hns1:NSh m T (k-1) t (C m (S1:Set ℕ)):=(hb1.min hr1.live (by rw [← hk1];exact hns)).2
  have hg1S:op d1 u1 v1∉S:=λ h=>hb1.fresh hr1.live (by rw [← hk1];exact hns) (sC _ _ (by simpa using h))
  have hmin1:op d1 u1 v1=0∨∀d a b S2,a≠op d1 u1 v1 -> b≠op d1 u1 v1 -> k-1≥1 -> r≥1→Bi R d a b S1 S2→HR R m T (k-1-1) t S2 (r-1) -> op d1 u1 v1 < op d a b:=by
   right;intro d2 a c S2 ha hc hk2 hr2 hb2 hr2'
   obtain ⟨S1',hb2',hb1'⟩:=swB hb1 hb2 hg1S ha hc
   have hrun':HR R m T (k-1) t S1' r:=by
    have e1:k-1=(k-1-1)+1:=by omega
    have e2:r=(r-1)+1:=by omega
    rw [e1,e2];exact .succ hb1' hr2'
   have hle:g1≤op d2 a c:=find_min' hex ⟨d2,a,c,S1',rfl,hb2',hrun'⟩
   have hne:op d1 u1 v1≠op d2 a c:=by
    intro eq
    have hmem1:op d1 u1 v1∈S1:=by obtain ⟨_,U,_,e2,_⟩:=hb1;rw [e2];simp
    have e1:k-1=(k-1-1)+1:=by omega
    have hfr2:op d2 a c∉S1:=λ h=>hb2.fresh hr2'.live (e1▸hns1) (sC _ _ (by simpa using h))
    exact hfr2 (eq▸hmem1)
   omega
  rw [hk1]
  exact .bi hb1 hcond (ih (k-1) t (op d1 u1 v1) S1 hr1 hmax1 hns1 hmin1)
lemma l2rP {R:ℕ→ℕ} {m T k t:ℕ} {S:Finset ℕ}
 (hl:Live R m T k t S) (hns:NSh m T k t (C m (S:Set ℕ))):RP R m T 0 k t S:=by
 classical
 have aux:∀n,HR R m T k t S (k-n)→∃r,HR R m T k t S r∧¬ HR R m T k t S (r+1):=by
  intro n;induction n with
  | zero=>intro h;exact ⟨k,by simpa using h,λ h1=>by have:=h1.le;omega⟩
  | succ n ih=>
   intro h
   by_cases h1:HR R m T k t S (k-n)
   . exact ih h1
   . by_cases hkn:k-(n+1)+1=k-n
     . exact ⟨k-(n+1),h,by rwa [hkn]⟩
     . exact ih (by have heq:k-(n+1)=k-n:=(by omega);rw [← heq];exact h)
 obtain ⟨r,hr,hmax⟩:=aux k (by simp;exact .zero hl)
 exact h2rP r k t 0 S hr hmax hns (Or.inl rfl)
lemma lb2r {R:ℕ→ℕ} {m T k0 t:ℕ} {d:Bool} {a b:ℕ} {S S1:Finset ℕ}
 (hb:Bi R d a b S S1) (hl:Live R m T k0 t S1) (hns:NSh m T (k0+1) t (C m (S:Set ℕ))):
 ∃d1 x y S2,Bi R d1 x y S S2∧RP R m T (op d1 x y) k0 t S2:=by
 classical
 have aux:∀n,HR R m T (k0+1) t S (k0+1-n)→∃r,1≤r∧HR R m T (k0+1) t S r∧¬ HR R m T (k0+1) t S (r+1):=by
  intro n;induction n with
  | zero=>intro h;exact ⟨k0+1,by omega,by simpa using h,λ h1=>by have:=h1.le;omega⟩
  | succ n ih=>
   intro h
   by_cases h1:HR R m T (k0+1) t S (k0+1-n)
   . exact ih h1
   . by_cases hkn:k0+1-(n+1)+1=k0+1-n
     . have hge:1≤k0+1-(n+1):=by
        by_contra hc;have h0:k0+1-(n+1)=0:=by omega
        have h1':k0+1-n=1:=by omega
        exact h1 (by rw [h1'];exact .succ hb (.zero hl))
       exact ⟨k0+1-(n+1),hge,h,by rwa [hkn]⟩
     . exact ih (by have heq:k0+1-(n+1)=k0+1-n:=(by omega);rw [← heq];exact h)
 obtain ⟨r,hr1,hr,hmax⟩:=aux k0 (by simp;exact .succ hb (.zero hl))
 cases r with
 | zero=>omega
 | succ r=>
  have hp:=h2rP (r+1) (k0+1) t 0 S hr hmax hns (Or.inl rfl)
  cases hp with
  | bi hb' _ hr'=>exact ⟨_,_,_,_,hb',hr'⟩
  | un _ hnoBi _=>exact absurd hl (hnoBi k0 d a b S1 rfl hb)
lemma mvf (F:ℕ→ℕ→ℕ→List W→Bool) (l m g k t z:ℕ) (v:List W) (y:ℕ) (h:mv F l m g k t z v y=false):
 nNP (F (k-1) t) (pos' t) l m g (k-t-y) v.length z v=false ∧
 ∀s,t=s+1 -> ntC true (pos' s) l (λ q z v=>tst (pos' s) l (k-s) v (λ y=>
  bif n2_ (F (k-2) s) (pos' s) l m g (k-1-s-y) v.length z v (pP_ q) then true
  else prd s (λ s=>ntC true (pos' s) l (λ q' z v=>tst (pos' s) l (k-1-s) v (λ y=>
   node (F (k-3) s) (pos' s) l m g (k-2-s-y) v.length z v (pQ_ q q')))
   m g (k-1-s-y) v.length z (q+1) v))) m g (k-s-y) v.length z 0 (frz v)=false:=by
 change (Bool.rec (motive:=λ _=>Bool) (prd t (λ s=>(λ v'=>ntC true (pos s) l (λ q z v=>tst (pos s) l (k-s) v (λ y=>
  (Bool.rec (motive:=λ _=>Bool) (prd s (λ s=>ntC true (pos s) l (λ q' z v=>tst (pos s) l (k-1-s) v (λ y=>
   node (F (k-3) s) (pos s) l m g (k-2-s-y) v.length z v (pQ_ q q')))
   m g (k-1-s-y) v.length z (q+1) v)) true
   (n2_ (F (k-2) s) (pos s) l m g (k-1-s-y) v.length z v (pP_ q)):Bool))) m g (k-s-y) v.length z 0 v')
  (frz v))) true
  (nNP (F (k-1) t) (pos t) l m g (k-t-y) v.length z v):Bool)=false at h
 simp only [bR,psE] at h
 cases h1:nNP (F (k-1) t) (pos' t) l m g (k-t-y) v.length z v with
 | true=>rw [h1] at h;simp at h
 | false=>
  rw [h1,Bool.cond_false] at h
  refine ⟨rfl,?_⟩
  rintro s rfl
  dsimp only [prd] at h
  cases hp:pos' s<;>simp only [hp,cond_true,cond_false] at h ⊢<;>exact h
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma n2b {f:ℕ→List W→Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
 {go:(X0→X0→Bool)→List X0→Bool}
 (hs:StOk true P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' x y S S') (hl:Live R m T k' t S')
 (hgo:∀h xs,go h xs=false→∀a c:W,a∈v -> c∈v -> a.s=x -> c.s=y -> xs=v.map (mkx d l (wst d l v)) →
  h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false∨h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
 (hp:n2_ f d l m g e n z v go=false):∃z' r,f z' r=false∧StOk true P T l k t z' r S'∧∀w∈r,(w.s=op d' x y∧w.r=2)∨w∈v:=by
 rw [n2e _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h|h
 . obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=2) hs hm hk hd hn hSe hb hl ha hc (pF0 (hs.spok a ha) (hs.spok c hc) h d')
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs],by rw [e,oWRr]⟩) id⟩
 . obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=2) hs hm hk hd hn hSe hb.symm hl hc ha (pF0 (hs.spok c hc) (hs.spok a ha) h d')
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs,opC],by rw [e,oWRr]⟩) id⟩
lemma nNPb {f:ℕ→List W→Bool} {d:Bool} {e n z t k k' last:ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
 (hR:RR R) (hs:StOk true P T l (k+1) t z v S) (hcod:CP R last v)
 (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hb:Bi R d' x y S S') (hl:Live R m T k' t S')
 (hpor:last=0∨x=last∨y=last∨last < op d' x y)
 (hp:nNP f d l m g e n z v=false):
 ∃z' r,f z' r=false∧StOk true P T l k t z' r S'∧CP R (op d' x y) r:=by
 rw [nNPe _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 have hneX:mkx d l (wst d l v) a≠mkx d l (wst d l v) c:=λ e=>hb.1 (congrArg X0s e)
 have hsD:=d2o hs
 have haD:d2W a∈dem2 v:=by rw [d2e];exact mem_map_of_mem ha
 have hcD:d2W c∈dem2 v:=by rw [d2e];exact mem_map_of_mem hc
 have hnD:n=(dem2 v).length:=by rw [hn,d2l]
 have hfr:(opW d' a c).s≠0:=λ e=>hb.fresh hl hm.2 (by rw [← oWs2,e];simp [C])
 have hfr':op d' a.s c.s≠0:=by rwa [← oWs2]
 have hmem_cod:∀{r:List W},(∀w∈r,(w.s=op d' a.s c.s∧w.r=2)∨w∈dem2 v) →
  (∀w∈dem2 v,w.s≠op d' a.s c.s)→CP R (op d' a.s c.s) r:=by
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
 have finish_free:pair (mF n e (mR_ 2 f m g e (pred n) z (dem2 v))) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false ∨
  pair (mF n e (mR_ 2 f m g e (pred n) z (dem2 v))) (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false →
  ∃z' r,f z' r=false∧StOk true P T l k t z' r S'∧CP R (op d' a.s c.s) r:=by
  rintro (h|h)
  . have hp':=pF0 (hs.spok a ha) (hs.spok c hc) h d'
    have eop:opW d' (d2W a) (d2W c)=opW d' a c:=by cases d'<;>simp [opW,oWR,dws,dwa,dwb,dwp,dwq]
    rw [← mFmd,← d2w,← eop] at hp'
    have hbd':Bi R d' (d2W a).s (d2W c).s S S':=by simpa [dws] using hb
    have hhp':mF n e (mR_ 2 f m g e (pred n) z (dem2 v)) (d2W a) (d2W c)
     (beq (dfc d d' l (wst d l (dem2 v)) (d2W a) (d2W c)) 0)
     (beq (dfc d d' l (wst d l (dem2 v)) (d2W c) (d2W a)) 0)
     (opW d' (d2W a) (d2W c)).s (opW d' (d2W a) (d2W c)).p (opW d' (d2W a) (d2W c)).q
     (opW d' (d2W a) (d2W c)).a (opW d' (d2W a) (d2W c)).b=false:=by
     simpa [dfc,dws,d2w] using hp'
    obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=2) hsD hm hk hd hnD hSe hbd' hl haD hcD hhp'
    exact ⟨z',r,h1,h2,hmem_cod (λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs,dws,dws],by rw [e,oWRr]⟩) id) hosD⟩
  . have hp':=pF0 (hs.spok c hc) (hs.spok a ha) h d'
    have eop:opW d' (d2W c) (d2W a)=opW d' c a:=by cases d'<;>simp [opW,oWR,dws,dwa,dwb,dwp,dwq]
    rw [← mFmd,← d2w,← eop] at hp'
    have hbd':Bi R d' (d2W c).s (d2W a).s S S':=by simpa [dws] using hb.symm
    have hhp':mF n e (mR_ 2 f m g e (pred n) z (dem2 v)) (d2W c) (d2W a)
     (beq (dfc d d' l (wst d l (dem2 v)) (d2W c) (d2W a)) 0)
     (beq (dfc d d' l (wst d l (dem2 v)) (d2W a) (d2W c)) 0)
     (opW d' (d2W c) (d2W a)).s (opW d' (d2W c) (d2W a)).p (opW d' (d2W c) (d2W a)).q
     (opW d' (d2W c) (d2W a)).a (opW d' (d2W c) (d2W a)).b=false:=by
     simpa [dfc,dws,d2w] using hp'
    obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=2) hsD hm hk hd hnD hSe hbd' hl hcD haD hhp'
    exact ⟨z',r,h1,h2,hmem_cod (λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs,dws,dws,opC],by rw [e,oWRr]⟩) id) hosD⟩
 by_cases h2:a.r=2∨c.r=2
 . exact finish_free (pNPf hp (mem_map_of_mem ha) (mem_map_of_mem hc) hneX h2)
 . push Not at h2
   have hr0:a.r=0∨c.r=0:=by
    by_contra h0;push Not at h0
    have h1:a.r=R a.s:=((hcod.1 a ha).resolve_left h0.1).resolve_left h2.1
    have h2':c.r=R c.s:=((hcod.1 c hc).resolve_left h0.2).resolve_left h2.2
    exact hR _ _ _ (by rw [← h1];exact h0.1) (by rw [← h2'];exact h0.2) hb.2.choose_spec.2.2
   have hlt:ls2 v < op d' a.s c.s:=by
    rcases hpor with rfl|rfl|rfl|hlt
    . rw [l2z (λ w hw hw2=>(hcod.2.1 w hw hw2).2 rfl)];omega
    . by_cases hl0:a.s=0
      . rw [l2z (λ w hw hw2=>(hcod.2.1 w hw hw2).2 hl0)];omega
      . exact absurd (hcod.2.2 hl0 a ha rfl) h2.1
    . by_cases hl0:c.s=0
      . rw [l2z (λ w hw hw2=>(hcod.2.1 w hw hw2).2 hl0)];omega
      . exact absurd (hcod.2.2 hl0 c hc rfl) h2.2
    . have:=l2l (λ w hw hw2=>(hcod.2.1 w hw hw2).1);omega
   rcases pNPo hp (mem_map_of_mem ha) (mem_map_of_mem hc) hneX h2.1 h2.2 hr0 with h|h
   . have hp':=mFm2 (by simpa [oWs2] using hlt) (pF0 (hs.spok a ha) (hs.spok c hc) h d')
     have eop:opW d' (d2W a) (d2W c)=opW d' a c:=by cases d'<;>simp [opW,oWR,dws,dwa,dwb,dwp,dwq]
     rw [← mFmd,← d2w,← eop] at hp'
     have hbd':Bi R d' (d2W a).s (d2W c).s S S':=by simpa [dws] using hb
     have hhp':mF n e (mR_ 2 f m g e (pred n) z (dem2 v)) (d2W a) (d2W c)
      (beq (dfc d d' l (wst d l (dem2 v)) (d2W a) (d2W c)) 0)
      (beq (dfc d d' l (wst d l (dem2 v)) (d2W c) (d2W a)) 0)
      (opW d' (d2W a) (d2W c)).s (opW d' (d2W a) (d2W c)).p (opW d' (d2W a) (d2W c)).q
      (opW d' (d2W a) (d2W c)).a (opW d' (d2W a) (d2W c)).b=false:=by
      simpa [dfc,dws,d2w] using hp'
     obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=2) hsD hm hk hd hnD hSe hbd' hl haD hcD hhp'
     exact ⟨z',r,h1,h2,hmem_cod (λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs,dws,dws],by rw [e,oWRr]⟩) id) hosD⟩
   . have hp':=mFm2 (by simpa [oWs2,opC] using hlt) (pF0 (hs.spok c hc) (hs.spok a ha) h d')
     have eop:opW d' (d2W c) (d2W a)=opW d' c a:=by cases d'<;>simp [opW,oWR,dws,dwa,dwb,dwp,dwq]
     rw [← mFmd,← d2w,← eop] at hp'
     have hbd':Bi R d' (d2W c).s (d2W a).s S S':=by simpa [dws] using hb.symm
     have hhp':mF n e (mR_ 2 f m g e (pred n) z (dem2 v)) (d2W c) (d2W a)
      (beq (dfc d d' l (wst d l (dem2 v)) (d2W c) (d2W a)) 0)
      (beq (dfc d d' l (wst d l (dem2 v)) (d2W a) (d2W c)) 0)
      (opW d' (d2W c) (d2W a)).s (opW d' (d2W c) (d2W a)).p (opW d' (d2W c) (d2W a)).q
      (opW d' (d2W c) (d2W a)).a (opW d' (d2W c) (d2W a)).b=false:=by
      simpa [dfc,dws,d2w] using hp'
     obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=2) hsD hm hk hd hnD hSe hbd' hl hcD haD hhp'
     exact ⟨z',r,h1,h2,hmem_cod (λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs,dws,dws,opC],by rw [e,oWRr]⟩) id) hosD⟩
lemma n2B {H:ℕ} {f:ℕ→List W→Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
 {go:(X0→X0→Bool)→List X0→Bool}
 (hs:StOk true P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hbi:Bi R d' x y S S') (hl:Live R m T k' t S')
 (hH:hb (if d' then shiftRight H MM else H) (add x y)=true)
 (hgo:∀h xs,go h xs=false→∀a c:W,a∈v -> c∈v -> a.s=x -> c.s=y -> xs=v.map (mkx d l (wst d l v)) →
  h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false∨h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
 (hp:nS2 H f d l m g e n z v go=false):∃z' r,f z' r=false∧StOk true P T l k t z' r S'∧∀w∈r,(w.s=op d' x y∧w.r=2)∨w∈v:=by
 rw [n2E _ _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hbi.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hbi.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h|h
 . obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=2) hs hm hk hd hn hSe hbi hl ha hc (pSf (hs.spok a ha) (hs.spok c hc) h d' hH)
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs],by rw [e,oWRr]⟩) id⟩
 . have hH':hb (if d' then shiftRight H MM else H) (add c.s a.s)=true:=by
    change hb (if d' then shiftRight H MM else H) (c.s+a.s)=true
    rw [Nat.add_comm];exact hH
   obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=2) hs hm hk hd hn hSe hbi.symm hl hc ha (pSf (hs.spok c hc) (hs.spok a ha) h d' hH')
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs,opC],by rw [e,oWRr]⟩) id⟩
lemma mUs {R:ℕ→ℕ} {F:ℕ→ℕ→ℕ→List W→Bool}
 (hF:∀{R':ℕ→ℕ} {last':ℕ},RR R'→∀(k t z:ℕ) (v:List W) (S:Finset ℕ),F k t z v=false→StOk true P T l k t z v S→CP R' last' v→∀k'≤k,RP R' m T last' k' t S→NSh m T k' t (C m (S:Set ℕ))→False)
 {k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk true P T l k t z v S) {k':ℕ} (hk:k'≤k) (hm:Min R m T k' t S)
 (hy:y=0∨(y=1∧v.length+t=k∧NK R m T k' t S))
 (hnoBi:∀{k0:ℕ} {d:Bool} {a b:ℕ} {S1:Finset ℕ},k'=k0+1→Bi R d a b S S1→Live R m T k0 t S1→False)
 (hP:ℕ→Prop)
 (hNS:∀{s:ℕ} (ht:t=s+1) {j j':ℕ} {S1:Finset ℕ} {wa:W},
  k=j+1 -> j'≤j -> k'=j'+1 -> wa∈frz v -> hP wa.s →
  Un m wa.s S S1→Live R m T j' s S1→S1.card≤k-s-y →
  ∃z1 r1,tst (pos' s) l (k-s) r1 (λ y1=>
   bif n2_ (F (k-2) s) (pos' s) l m g (k-1-s-y1) r1.length z1 r1 (pP_ (wa.s^^^m)) then true
   else prd s (λ s=>ntC true (pos' s) l (λ q' z v=>tst (pos' s) l (k-1-s) v (λ y=>
    node (F (k-3) s) (pos' s) l m g (k-2-s-y) v.length z v (pQ_ (wa.s^^^m) q')))
    m g (k-1-s-y1) r1.length z1 ((wa.s^^^m)+1) r1))=false ∧
  StOk true P T l j s z1 r1 S1∧∀w∈r1,w=notW l m wa∨w∈frz v)
 (hUn:(∃k0 t0 a d c S1 S2,k'=k0+2∧t=t0+1∧Un m a S S1∧Bi R d (a^^^m) c S1 S2∧Live R m T k0 t0 S2∧hP a) ∨
  (∃k0 t0 a a' d S1 S2 S3,k'=k0+3∧t=t0+2∧Un m a S S1∧a'≠a^^^m∧Un m a' S1 S2 ∧
   Bi R d (a^^^m) (a'^^^m) S2 S3∧Live R m T k0 t0 S3∧hP a)):False:=by
 have cd:=hs.rep.card
 classical
 let R1:ℕ→ℕ:=λ x=>if x∈S then 3 else 0
 have hR1:RR R1:=by
  intro d' x y hx hy hal
  have hx':x∈S:=by by_contra h';simp [R1,h'] at hx
  have hy':y∈S:=by by_contra h';simp [R1,h'] at hy
  simp only [Al,R1,if_pos hx',if_pos hy'] at hal
  cases d'<;>simp at hal
 have R2:∀d' x y,(R1 x=0∨R1 y=0)→Al R1 d' x y:=by
  intro d' x y hxy;unfold Al;rcases hxy with h|h<;>rw [h]<;>cases d'<;>simp
 have cF:∀w∈frz v,w.r=R1 w.s∧w.r≠2:=by
  intro w hw;obtain ⟨w0,hw0,rfl⟩:=fMm hw
  have hws:w0.s∈S:=hs.rep.mem.2 ⟨w0,hw0,rfl⟩
  exact ⟨by simp [R1,hws],by simp⟩
 rcases hUn with ⟨k0,t0,a,d,c,S1,S2,rfl,rfl,hu,hb,hl,hPa⟩|⟨k0,t0,a,a',d,S1,S2,S3,rfl,rfl,hu,hne,hu',hb,hl,hPa⟩
 . obtain ⟨k,rfl⟩:∃j,k=j+2:=⟨k-2,by omega⟩
   have hl1:=hb.live hl
   have hfS:a^^^m∉S:=λ h=>hu.fresh hl1 hm.2 (sC _ _ (by simpa using h))
   have w1:NSh m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S1:Set ℕ))):=by
    intro q u hu' hq hqt hsol
    refine hm.2 (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (sC _ _ (by simpa using hu.sub.1)) (hsol.widen ?_))
    rintro x ((hx|hx)|hx)
    . have hxS:x∈S:=by by_contra h';simp [R1,h'] at hx
      exact Or.inr (Or.inl hxS)
    . have hsub:=hu.sub.2 hx;simp only [mem_insert] at hsub
      rcases hsub with rfl|hsub;exact Or.inl rfl;exact Or.inr (Or.inl hsub)
    . exact Or.inr (Or.inr hx)
   have hba:R1 (a^^^m)=0∨R1 c=0:=Or.inl (by simp [R1,hfS])
   rcases fRb R2 hba hb hl w1 with hl'|⟨k1,d',x,y,S1',hk1,hx,hy',hb1,hl1'⟩
   . have hb1:Bi R1 d (a^^^m) c S1 S2:=by
      obtain ⟨hab,U,e1,e2,_⟩:=hb
      exact ⟨hab,U,e1,e2,R2 _ _ _ (Or.inl (by simp [R1,hfS]))⟩
     obtain ⟨d1,x1,y1,S2',hb1',p2⟩:=lb2r hb1 hl' (hu.min hl1 hm.2).2
     have l2:=p2.live
     have xy:x1=a^^^m∨y1=a^^^m:=by
      by_contra hne';push Not at hne'
      have hxS:x1∈S:=by have:=hu.sub.2 hb1'.sub.1;simp only [mem_insert] at this;exact this.resolve_left hne'.1
      have hyS:y1∈S:=by have:=hu.sub.2 hb1'.sub.2.1;simp only [mem_insert] at this;exact this.resolve_left hne'.2
      exact hR1 d1 x1 y1 (by simp [R1,hxS]) (by simp [R1,hyS]) hb1'.2.choose_spec.2.2
     have hsF:=hs.frz
     obtain ⟨wa,hwa,rfl⟩:=hsF.rep.mem.1 hu.sub.1
     obtain ⟨z1,r1,hf1,hst1,m1⟩:=hNS rfl (j:=k+1) (j':=k0+1) rfl (by omega) rfl hwa hPa hu hl1 (NK.sizeU cd hm hk hu hl1 hy)
     have hm1:Min R1 m T (k0+1) t0 S1:=⟨hb1'.live l2,(hu.min hl1 hm.2).2⟩
     obtain ⟨y1_,hF1,hy1⟩:=tsS X hst1 hm1 (by omega)
     have hf1:=(hF1 _).symm.trans hf1
     beta_reduce at hf1
     rw [cond_eq_ite] at hf1
     split_ifs at hf1 with hf2
     rw [Bool.not_eq_true] at hf2
     have sp:∃z' r,F k t0 z' r=false∧StOk true P T l k t0 z' r S2'∧∀w∈r,(w.s=op d1 x1 y1∧w.r=2)∨w∈r1:=by
      rcases xy with rfl|rfl
      . exact n2b X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb1' l2 hy1) hb1' l2 (λ h xs hp a c ha hc hax hcy hxs=>by
         subst hxs
         exact Or.inl (pPf (by rw [map_map];simpa [Function.comp_def,mkx] using hst1.rep.1) hp (mem_map_of_mem ha) hax (mem_map_of_mem hc) (λ e=>hb1'.1 (by rw [← hcy,← e];rfl)))) hf2
      . obtain ⟨z',r,hf,hst,hmem⟩:=n2b X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb1'.symm l2 hy1) hb1'.symm l2 (λ h xs hp a c ha hc hax hcy hxs=>by
         subst hxs
         exact Or.inl (pPf (by rw [map_map];simpa [Function.comp_def,mkx] using hst1.rep.1) hp (mem_map_of_mem ha) hax (mem_map_of_mem hc) (λ e=>hb1'.symm.1 (by rw [← hcy,← e];rfl)))) hf2
        exact ⟨z',r,hf,hst,λ w hw=>(hmem w hw).imp (λ ⟨e1,e2⟩=>⟨by rw [e1,opC],e2⟩) id⟩
     obtain ⟨z',r,hf,hst,hmem⟩:=sp
     have f1:op d1 x1 y1≠0:=λ e=>hb1'.fresh l2 hm1.2 (by rw [e];simp [C])
     have o1:∀w∈r1,w.s≠op d1 x1 y1:=λ w hw e=>hb1'.fresh l2 hm1.2 (by
      rw [← e];exact sC _ _ (by simpa using hst1.rep.mem.2 ⟨w,hw,rfl⟩))
     have n2:∀w∈r1,w.r≠2:=λ w hw=>by
      rcases m1 w hw with rfl|hwF;simp [notW];exact (cF w hwF).2
     have c2:CP R1 (op d1 x1 y1) r:=by
      refine ⟨λ w hw=>?_,λ w hw hw2=>?_,λ _ w hw hws=>?_⟩
      . rcases hmem w hw with ⟨_,e2⟩|hw1
        . exact Or.inr (Or.inl e2)
        . rcases m1 w hw1 with rfl|hwF;exact Or.inl rfl;exact Or.inr (Or.inr (cF w hwF).1)
      . rcases hmem w hw with ⟨e1,_⟩|hw1;exact ⟨e1,f1⟩;exact absurd hw2 (n2 w hw1)
      . rcases hmem w hw with ⟨_,e2⟩|hw1;exact e2;exact absurd hws (o1 w hw1)
     exact hF hR1 _ _ _ _ _ hf hst c2 k0 (by simpa using hk) p2 (hb1'.min l2 hm1.2).2
   . have hxS:x∈S:=by by_contra h';simp [R1,h'] at hx
     have hyS:y∈S:=by by_contra h';simp [R1,h'] at hy'
     obtain ⟨S',hbC,hlC⟩:=cUB hu hfS (λ e=>hfS (e▸hxS)) (λ e=>hfS (e▸hyS)) hb1 hl1'
     exact hnoBi (by omega) hbC hlC
 . obtain ⟨k,rfl⟩:∃j,k=j+3:=⟨k-3,by omega⟩
   have hl1:=hb.live hl
   have hl2:=hu'.live hl1
   have hfS:a^^^m∉S:=λ h=>hu.fresh hl2 hm.2 (sC _ _ (by simpa using h))
   have f1_:a'^^^m∉S1:=λ h=>hu'.fresh hl1 (hu.min hl2 hm.2).2 (sC _ _ (by simpa using h))
   have fS:a'^^^m∉S:=by
    intro hmem
    have na:a'^^^m≠a:=by
     intro eq;apply hne
     have:=congrArg (·^^^m) eq
     rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at this;exact this
    obtain ⟨U,eS,eS1⟩:=hu
    rw [eS,mem_insert] at hmem
    rcases hmem with h1|h1;exact na h1;exact f1_ (by rw [eS1];simp [h1])
   have w2:NSh m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S2:Set ℕ))):=by
    intro q u hu1 hq hqt hsol
    refine hm.2 (q+2) (u+2) (by omega) (by omega) (by omega)
     (.un (a:=a) (sC _ _ (by simpa using hu.sub.1))
      (.un (a:=a') (by
       have h1:=hu.sub.2 hu'.sub.1;simp only [mem_insert] at h1
       rcases h1 with rfl|h1;exact Or.inl rfl;exact Or.inr (sC _ _ (by simpa using h1))) (hsol.widen ?_)))
    rintro x ((hx|hx)|hx)
    . have hxS:x∈S:=by by_contra h';simp [R1,h'] at hx
      exact Or.inr (Or.inr (Or.inl hxS))
    . have u2:=hu'.sub.2 hx;simp only [mem_insert] at u2
      rcases u2 with rfl|u2
      . exact Or.inl rfl
      . have u1:=hu.sub.2 u2;simp only [mem_insert] at u1
        rcases u1 with rfl|u1;exact Or.inr (Or.inl rfl);exact Or.inr (Or.inr (Or.inl u1))
    . exact Or.inr (Or.inr (Or.inr hx))
   have hba:R1 (a^^^m)=0∨R1 (a'^^^m)=0:=Or.inl (by simp [R1,hfS])
   rcases fRb R2 hba hb hl w2 with hl'|⟨k1,d',x,y,S2',hk1,hx,hy',hb2,hl2'⟩
   . have hb1:Bi R1 d (a^^^m) (a'^^^m) S2 S3:=by
      obtain ⟨hab,U,e1,e2,_⟩:=hb
      exact ⟨hab,U,e1,e2,R2 _ _ _ (Or.inl (by simp [R1,hfS]))⟩
     have hsF:=hs.frz
     obtain ⟨wa,hwa,rfl⟩:=hsF.rep.mem.1 hu.sub.1
     obtain ⟨z1,r1,hf1,hst1,m1⟩:=hNS rfl (j:=k+2) (j':=k0+2) rfl (by omega) rfl hwa hPa hu hl2 (NK.sizeU cd hm hk hu hl2 hy)
     have hm1:Min R1 m T (k0+2) (t0+1) S1:=⟨hu'.live (hb1.live hl'),(hu.min hl2 hm.2).2⟩
     obtain ⟨y1_,hF1,hy1⟩:=tsS X hst1 hm1 (by omega)
     have hf1:=(hF1 _).symm.trans hf1
     beta_reduce at hf1
     rw [cond_eq_ite] at hf1
     split_ifs at hf1 with hf2
     dsimp only [prd] at hf1
     obtain ⟨wa',hwa',rfl⟩:=hst1.rep.mem.1 hu'.sub.1
     obtain ⟨z2,r2,hf3,hst2,m2⟩:=nCs X (k:=k+1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' (hb1.live hl') hy1) hu' (hb1.live hl') hwa' (by omega) hf1
     have hm2:Min R1 m T (k0+1) t0 S2:=⟨hb1.live hl',(hu'.min (hb1.live hl') hm1.2).2⟩
     obtain ⟨y2,hF3,hy2⟩:=tsS X hst2 hm2 (by omega)
     have hf3:=(hF3 _).symm.trans hf3
     beta_reduce at hf3
     obtain ⟨z',r,hf,hst,hmem⟩:=nB X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb1 hl' hy2) hb1 hl' (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact Or.inl (pQf (by rw [map_map];simpa [Function.comp_def,mkx] using hst2.rep.1) hp (mem_map_of_mem ha) hax (mem_map_of_mem hc) hcy)) hf3
     have c3:CP R1 0 r:=by
      refine ⟨λ w hw=>?_,λ w hw hw2=>?_,λ h=>absurd rfl h⟩
      . rcases hmem w hw with ⟨_,e0⟩|hw2'
        . exact Or.inl e0
        . rcases m2 w hw2' with rfl|hw1
          . exact Or.inl rfl
          . rcases m1 w hw1 with rfl|hwF;exact Or.inl rfl;exact Or.inr (Or.inr (cF w hwF).1)
      . rcases hmem w hw with ⟨_,e0⟩|hw2'
        . omega
        . rcases m2 w hw2' with rfl|hw1
          . simp [notW] at hw2
          . rcases m1 w hw1 with rfl|hwF;simp [notW] at hw2;exact absurd hw2 (cF w hwF).2
     have hns3:=(hb1.min hl' hm2.2).2
     exact hF hR1 _ _ _ _ _ hf hst c3 k0 (by simpa using hk) (l2rP hl' hns3) hns3
   . have hxS:x∈S:=by by_contra h';simp [R1,h'] at hx
     have hyS:y∈S:=by by_contra h';simp [R1,h'] at hy'
     obtain ⟨S1',hb1',hl1'⟩:=cUB hu' f1_ (λ e=>fS (e▸hxS)) (λ e=>fS (e▸hyS)) hb2 hl2'
     obtain ⟨S',hbC,hlC⟩:=cUB hu hfS (λ e=>hfS (e▸hxS)) (λ e=>hfS (e▸hyS)) hb1' hl1'
     exact hnoBi (by omega) hbC hlC
lemma mvs {R:ℕ→ℕ} (hR:RR R) {F:ℕ→ℕ→ℕ→List W→Bool}
 (hF:∀{R':ℕ→ℕ} {last':ℕ},RR R'→∀(k t z:ℕ) (v:List W) (S:Finset ℕ),F k t z v=false→StOk true P T l k t z v S→CP R' last' v→∀k'≤k,RP R' m T last' k' t S→NSh m T k' t (C m (S:Set ℕ))→False)
 {k t z y last:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk true P T l k t z v S) (hcod:CP R last v) (hlen:2≤v.length)
 (h:mv F l m g k t z v y=false):∀k'≤k,RP R m T last k' t S→NSh m T k' t (C m (S:Set ℕ))→(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S))→False:=by
 intro k' hk hpor hns hy
 obtain ⟨hA,hN⟩:=mvf F l m g k t z v y h
 have hcard:=hs.rep.card
 cases hpor with
 | stop=>have:=hs.rep.card;simp at this;omega
 | bi hb hcond hpor1=>
  rename_i k0 d a b S1
  have hl:=hpor1.live
  have hm:Min R m T (k0+1) t S:=⟨hb.live hl,hns⟩
  obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
  obtain ⟨z',r,hf,hst,hcod'⟩:=nNPb X hR hs hcod hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl hcond hA
  exact hF hR _ _ _ _ _ hf hst hcod' k0 (by simpa using hk) hpor1 (hb.min hl hns).2
 | un hu0 hnoBi hl0=>
  rename_i k0_u t0_u a0_u S1_u
  have hm:Min R m T (k0_u+1) (t0_u+1) S:=⟨hu0.live hl0,hns⟩
  rcases fMv (k0_u+1) (t0_u+1) S hm (by omega) with
   ⟨k0,d,a,b,S1,hk0,hb,hl⟩|⟨k0,t0,a,d,c,S1,S2,hk0,ht0,hu,hb,hl⟩ |
   ⟨k0,t0,a,a',d,S1,S2,S3,hk0,ht0,hu,hne,hu',hb,hl⟩
  . exact hnoBi k0 d a b S1 hk0 hb hl
  . exact mUs X hF hs hk hm hy (λ {k0 d a b S1}=>hnoBi k0 d a b S1) (λ _=>True)
     (λ {s} ht {j j' S1 wa} hkj hj hkj' hwa _ hu hl1 hsz=>by
      have es:s=t0_u:=by omega
      have ej':j'=k0_u:=by omega
      subst es hkj ej';exact nCs X (k:=j) hs.frz hm hj (fLn v).symm hsz hu hl1 hwa (by omega) (hN s rfl))
     (Or.inl ⟨k0,t0,a,d,c,S1,S2,hk0,ht0,hu,hb,hl,trivial⟩)
  . exact mUs X hF hs hk hm hy (λ {k0 d a b S1}=>hnoBi k0 d a b S1) (λ _=>True)
     (λ {s} ht {j j' S1 wa} hkj hj hkj' hwa _ hu hl1 hsz=>by
      have es:s=t0_u:=by omega
      have ej':j'=k0_u:=by omega
      subst es hkj ej';exact nCs X (k:=j) hs.frz hm hj (fLn v).symm hsz hu hl1 hwa (by omega) (hN s rfl))
     (Or.inr ⟨k0,t0,a,a',d,S1,S2,S3,hk0,ht0,hu,hne,hu',hb,hl,trivial⟩)
theorem ls0:∀(fuel:ℕ) {R:ℕ→ℕ} {last:ℕ},RR R→∀(k t z:ℕ) (v:List W) (S:Finset ℕ),
 look l m g fuel k t z v=false→StOk true P T l k t z v S→CP R last v →
 ∀k'≤k,RP R m T last k' t S→NSh m T k' t (C m (S:Set ℕ))→False:=by
 intro fuel
 induction fuel with
 | zero=>intro R last _ k t z v S h;simp [look] at h
 | succ fuel ih=>
  intro R last hR k t z v S h hs hcod k' hk hpor hns
  change (Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (k+1-t) v (λ y=>mv (look l m g fuel) l m g k t z v y)) true (ble v.length 1):Bool)=false at h
  rw [bR,psE] at h
  cases h0:ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false=>
   rw [h0,cond_false] at h
   have hlen:2≤v.length:=by
    by_contra hc;rw [ble_eq_true_of_le (by omega)] at h0;simp at h0
   have hm:Min R m T k' t S:=⟨hpor.live,hns⟩
   obtain ⟨y,hFy,hyk⟩:=tsS X hs hm hk
   have hy:=(hFy _).symm.trans h
   beta_reduce at hy
   exact mvs X hR (λ hR'=>ih hR') hs hcod hlen hy k' hk hpor hns hyk
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma oSd {R:ℕ→ℕ} (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0)→Al R d a b) (hRne2:∀x,R x≠2) {K:ℕ} {f:ℕ→ℕ→ℕ→List W→Bool}
 (hF:∀(k t z:ℕ) (v:List W) (S:Finset ℕ),f k t z v=false→StOk true P T l k t z v S→(∀w∈v,w.r=R w.s) →
  ∀k'≤k,LGt R (max0 v) m T k' t S→NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))→False)
 {k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk true P T l k t z v S) (hcod:∀w∈v,w.r=R w.s) (hlen:2≤v.length)
 {k':ℕ} (hk:k'≤k) (hl:LGt R (max0 v) m T k' t S) (hmW:NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ))))
 (hy:y=0∨(y=1∧v.length+t=k∧NK Z0 m T k' t S))
 (h2:mv (look l m g K) l m g k t z v y=false)
 (h1:∀(k0:ℕ) (d:Bool) (a b:ℕ) (S1:Finset ℕ),k'=k0+1→R a≠0→R b≠0 -> max0 v < op d a b →
  Bi Z0 d a b S S1→Live Z0 m T k0 t S1 →
  ∃z' r,f (k-1) t z' r=false∧StOk true P T l (k-1) t z' r S1∧∀w∈r,(w.s=op d a b∧w.r=0)∨w∈v):False:=by
 have hmin:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (Cm_ subset_union_right)⟩
 rcases fGt hR hR2 hl hmW with hlR|⟨k0,d,a,b,S1,rfl,ha,hb',hlt,hb,hl1⟩
 . exact mvs X hR (λ hR'=>ls0 X K hR') hs ⟨λ w hw=>Or.inr (Or.inr (hcod w hw)),λ w hw h2=>absurd ((hcod w hw).symm.trans h2) (hRne2 w.s),λ h=>absurd rfl h⟩ hlen h2 k' hk (l2rP hlR hmin.2) hmin.2 (hy.imp id λ ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 . obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
   obtain ⟨z',r,hf,hst,hmem⟩:=h1 k0 d a b S1 rfl ha hb' hlt hb hl1.toZ0
   have hfr:R (op d a b)=0:=by
    by_contra hne
    refine hmW k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen λ x hx=>?_)
    have hx':=hb.sub.2.2 hx
    simp only [mem_insert] at hx'
    rcases hx' with rfl|hx'
    . exact Or.inl (Or.inl hne)
    . exact Or.inl (Or.inr hx')
   have hmaxr:max0 r≤op d a b:=m0L λ w hw hr0=>by
    rcases hmem w hw with ⟨e1,_⟩|hwv
    . omega
    . have hle:w.s≤max0 v:=m0l hwv hr0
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
       simp only [mem_insert] at hx'
       rcases hx' with rfl|hx'
       . exact Or.inl rfl
       . exact Or.inr (Or.inl (Or.inr hx'))
     . exact Or.inr (Or.inr hx)
theorem l1s {R:ℕ→ℕ} (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0)→Al R d a b) (hRne2:∀x,R x≠2) {K:ℕ}:∀(fuel k t z:ℕ) (v:List W) (S:Finset ℕ),
 lk1 l m g K fuel k t z v=false→StOk true P T l k t z v S→(∀w∈v,w.r=R w.s) →
  ∀k'≤k,LGt R (max0 v) m T k' t S→NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))→False:=by
 intro fuel
 induction fuel with
 | zero=>intro k t z v S h;simp [lk1] at h
 | succ fuel ih=>
  intro k t z v S h hs hcod k' hk hl hmW
  change (Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (k+1-t) v (λ y=>Bool.rec (motive:=λ _=>Bool) (mv (look l m g K) l m g k t z v y) true
   (nodeO (max0 v) (lk1 l m g K fuel (k-1) t) (pos t) l m g (k-t-y) v.length z v pS_))) true (ble v.length 1):Bool)=false at h
  rw [bR,psE] at h
  cases h0:ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false=>
   rw [h0,cond_false] at h
   have hlen:2≤v.length:=by
    by_contra hc
    rw [ble_eq_true_of_le (by omega)] at h0;simp at h0
   have hmin:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (Cm_ subset_union_right)⟩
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
    have har:wa.r≠0:=by rw [hcod wa hwa,hax];exact ha
    have hcr:wc.r≠0:=by rw [hcod wc hwc,hcy];exact hb'
    exact pAny hp (fsm (mem_map_of_mem hwa) har) (fsm (mem_map_of_mem hwc) hcr) (λ e=>hb.1 (by rw [← hax,← hcy];exact congrArg X0s e))) hy1
end sound
noncomputable section
end
noncomputable def nodeOS (thr H:ℕ) (f:ℕ→List W→Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (go:(X0→X0→Bool)→List X0→Bool):Bool:=
 (λ h=>(λ xs=>Bool.rec (motive:=λ _=>Bool) (go (prS H (f0 h)) xs)
  (Bool.rec (motive:=λ _=>Bool) (go (prS H (f1 h)) xs) (go (prS H (f2 h)) xs) (ble (Nat.succ n) e)) (ble n e))
  (mkX d l (wW0 d l v) v))
 (midO thr f m g e (pred n) z v)
def notsM (N:ℕ) (f:Nat→Nat→List W→Bool) (l m g e n z q:Nat) (v r:List W):Bool:=
 (List.rec (motive:=λ _=>Bool) (false) (λ a _ ih=>(Bool.rec (motive:=λ _=>Bool) (ih) (true)
  ((Bool.rec (motive:=λ _=>Bool) (false)
   ((Bool.rec (motive:=λ _=>Bool) ((st (Nat.xor a.s m) (λ s=>(st z (λ z=>ins ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v=>
    (Bool.rec (motive:=λ _=>Bool) ((Bool.rec (motive:=λ _=>Bool) (false) (chd (f s) g (λ h=>h v) (Nat.sub z a.c)) (ble (Nat.succ n) e))) (true)
     ((Bool.rec (motive:=λ _=>Bool) (false) (chd (f s) g (rm1 a.s v) z) (ble n e)))))))))) (false) (beq (Nat.succ a.s) q)))
   (hb N a.s))))) (r))
noncomputable def mvM (H2n N2:ℕ) (F:Nat→Nat→Nat→List W→Bool) (l m g k t z:Nat) (v:List W) (y:Nat):Bool:=
 (λ n=>Bool.rec (motive:=λ _=>Bool) (prd t (λ s=>(λ v'=>notsM N2 (λ q z v=>cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (λ y=>
  Bool.rec (motive:=λ _=>Bool) (prd s (λ s=>ntC true (pos s) l (λ q' z v=>tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (λ y=>
   node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pQ_ q q')))
   m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v)) true
   (n2_ (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pP_ q)))))
  l m g (Nat.sub (Nat.sub k s) y) n z 0 v' v') (frz v))) true
  (nS2 H2n (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pN_)) v.length
def fS2 (g1:ℕ):List (ℕ×ℕ×ℕ×ℕ)→Option (ℕ×ℕ×ℕ)
 | []=>none
 | (x,ho,hn,nn) :: r=>if beq g1 x then some (ho,hn,nn) else fS2 g1 r
lemma f2m {g1 ho hn nn:ℕ} {S2:List (ℕ×ℕ×ℕ×ℕ)} (h:fS2 g1 S2=some (ho,hn,nn)):
 (g1,ho,hn,nn)∈S2:=by
 induction S2 with
 | nil=>simp [fS2] at h
 | cons p r ih=>
  rcases p with ⟨x,a,b,c⟩
  simp only [fS2] at h
  split_ifs at h with heq
  . have ex:g1=x:=eq_of_beq_eq_true heq
    cases h;subst ex;exact List.mem_cons_self
  . exact mem_cons_of_mem _ (ih h)
lemma nodeOS_eq (thr H:ℕ) (f:ℕ→List W→Bool) (d:Bool) (l m g e n z:ℕ) (v:List W) (hv:∀w∈v,SpOk l w) (go:(X0→X0→Bool)→List X0→Bool):
 nodeOS thr H f d l m g e n z v go=go (prS H (mF n e (midO thr f m g e (pred n) z v))) (v.map (mkx d l (wst d l v))):=by
 rw [← mkX_eq hv];unfold nodeOS mF
 cases ble n e<;>cases ble (Nat.succ n) e<;>rfl
lemma nMf {N:ℕ} {f:ℕ→ℕ→List W→Bool} {l m g e n z q:ℕ} {v r:List W} (h:notsM N f l m g e n z q v r=false)
 {a:W} (ha:a∈r) (hq:a.s+1≠q) (hN:hb N a.s=true):ins (notW l m a) v (λ v=>
  (bif (bif ble n e then chd (f (a.s^^^m)) g (rm1 a.s v) z else false) then true else
  (bif ble (n+1) e then chd (f (a.s^^^m)) g (λ h=>h v) (z-a.c) else false)))=false:=by
 induction r with
 | nil=>simp at ha
 | cons w r ih=>
  change (Bool.rec (motive:=λ _=>Bool) (notsM N f l m g e n z q v r) true
   (Bool.rec (motive:=λ _=>Bool) false
    (Bool.rec (motive:=λ _=>Bool)
     (st (Nat.xor w.s m) (λ s=>st z (λ z=>ins ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (λ v=>
      Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false
       (chd (f s) g (λ h=>h v) (Nat.sub z w.c)) (ble (Nat.succ n) e)) true
       (Bool.rec (motive:=λ _=>Bool) false (chd (f s) g (rm1 w.s v) z) (ble n e))))))
     false (beq (Nat.succ w.s) q))
    (hb N w.s)):Bool)=false at h
  rw [bR,bR,bR] at h
  simp only [st_eq,bR] at h
  simp only [mem_cons] at ha
  rcases ha with rfl|ha
  . rw [hN,Bool.cond_true,eq_false_iff.2 λ h=>hq (eq_of_beq_eq_true h),Bool.cond_false] at h
    cases hh:ins (notW l m a) v (λ v=>
     (bif (bif ble n e then chd (f (a.s^^^m)) g (rm1 a.s v) z else false) then true else
     (bif ble (n+1) e then chd (f (a.s^^^m)) g (λ h=>h v) (z-a.c) else false))) with
    | false=>rfl
    | true=>
     have h:(bif ins (notW l m a) v (λ v=>
      (bif (bif ble n e then chd (f (a.s^^^m)) g (rm1 a.s v) z else false) then true else
      (bif ble (n+1) e then chd (f (a.s^^^m)) g (λ h=>h v) (z-a.c) else false))) then true
      else notsM N f l m g e n z q v r)=false:=h
     rw [hh] at h;simp at h
  . refine ih ?_ ha
    revert h
    cases notsM N f l m g e n z q v r<;>simp
lemma mMf (H2n N2:ℕ) (F:ℕ→ℕ→ℕ→List W→Bool) (l m g k t z:ℕ) (v:List W) (y:ℕ)
 (h:mvM H2n N2 F l m g k t z v y=false):
 nS2 H2n (F (k-1) t) (pos' t) l m g (k-t-y) v.length z v pN_=false ∧
 ∀s,t=s+1 -> notsM N2 (λ q z v=>cv (pos' s) l v (tst (pos' s) l (k-s) v (λ y=>
  bif n2_ (F (k-2) s) (pos' s) l m g (k-1-s-y) v.length z v (pP_ q) then true
  else prd s (λ s=>ntC true (pos' s) l (λ q' z v=>tst (pos' s) l (k-1-s) v (λ y=>
   node (F (k-3) s) (pos' s) l m g (k-2-s-y) v.length z v (pQ_ q q')))
   m g (k-1-s-y) v.length z (q+1) v)))) l m g (k-s-y) v.length z 0 (frz v) (frz v)=false:=by
 change (Bool.rec (motive:=λ _=>Bool) (prd t (λ s=>(λ v'=>notsM N2 (λ q z v=>cv (pos s) l v (tst (pos s) l (k-s) v (λ y=>
  (Bool.rec (motive:=λ _=>Bool) (prd s (λ s=>ntC true (pos s) l (λ q' z v=>tst (pos s) l (k-1-s) v (λ y=>
   node (F (k-3) s) (pos s) l m g (k-2-s-y) v.length z v (pQ_ q q')))
   m g (k-1-s-y) v.length z (q+1) v)) true
   (n2_ (F (k-2) s) (pos s) l m g (k-1-s-y) v.length z v (pP_ q)):Bool)))) l m g (k-s-y) v.length z 0 v' v')
  (frz v))) true
  (nS2 H2n (F (k-1) t) (pos t) l m g (k-t-y) v.length z v pN_):Bool)=false at h
 simp only [bR,psE] at h
 cases h1:nS2 H2n (F (k-1) t) (pos' t) l m g (k-t-y) v.length z v pN_ with
 | true=>rw [h1] at h;simp at h
 | false=>
  rw [h1,Bool.cond_false] at h
  refine ⟨rfl,?_⟩
  rintro s rfl
  dsimp only [prd] at h
  cases hp:pos' s<;>simp only [hp,cond_true,cond_false] at h ⊢<;>exact h
def M2C (R:ℕ→ℕ) (m T H2n N2 k t:ℕ) (S:Finset ℕ):Prop:=
 2≤S.card →
 (∃k0 d a b S1,k=k0+1∧Bi R d a b S S1∧RP R m T (op d a b) k0 t S1 ∧
  hb (if d then shiftRight H2n MM else H2n) (add a b)=true) ∨
 ((∀k0 d a b S1,k=k0+1→Bi R d a b S S1→Live R m T k0 t S1→False) ∧
  ((∃k0 t0 a d c S1 S2,k=k0+2∧t=t0+1∧Un m a S S1∧Bi R d (a^^^m) c S1 S2∧Live R m T k0 t0 S2∧hb N2 a=true) ∨
  (∃k0 t0 a a' d S1 S2 S3,k=k0+3∧t=t0+2∧Un m a S S1∧a'≠a^^^m∧Un m a' S1 S2 ∧
   Bi R d (a^^^m) (a'^^^m) S2 S3∧Live R m T k0 t0 S3∧hb N2 a=true)))
def D2C (R:ℕ→ℕ) (m T:ℕ) (S2:List (ℕ×ℕ×ℕ×ℕ)) (g1 k0 t:ℕ) (S1:Finset ℕ):Prop:=
 ∀ho hn nn,fS2 g1 S2=some (ho,hn,nn) →
  (Live R m T k0 t S1∧M2C R m T hn nn k0 t S1) ∨
  (∃k1 d2 x2 y2 S2',k0=k1+1∧R x2≠0∧R y2≠0∧g1 < op d2 x2 y2 ∧
   Bi Z0 d2 x2 y2 S1 S2'∧LGt R (op d2 x2 y2) m T k1 t S2' ∧
   hb (if d2 then shiftRight ho MM else ho) (add x2 y2)=true)
noncomputable section
def topC (l m g K H ph k t z:ℕ) (v:List W):Bool:=
 Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y=>
  Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv (look l m g K) l m g k t z v y) (beq ph 1)) true
   (nodeS H (lk1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (λ h xs=>pairs h (fs xs))))) true (ble v.length 1)
def stV (l m g B K t p H ph:ℕ) (v:List W):Bool:=
 Bool.rec (motive:=λ _=>Bool) false (Bool.rec (motive:=λ _=>Bool) false
  (chd (λ z r=>topC l m g K H ph K t z r) g (λ h=>h v) (Nat.sub B (sumc v)))
  (ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
def look1S2 (S2:List (ℕ×ℕ×ℕ×ℕ)) (p q1 q2:ℕ→ℕ→ℕ→List W→Bool) (l m g k t z:ℕ) (v:List W):Bool:=
 match fS2 (max0 v) S2 with
 | none=>q1 k t z v
 | some (ho,hn,nn)=>
  Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y=>
   Bool.rec (motive:=λ _=>Bool) (mvM hn nn p l m g k t z v y) true
    (nodeOS (max0 v) ho (q2 (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pS_))) true (ble v.length 1)
def tCS2 (S2:List (ℕ×ℕ×ℕ×ℕ)) (N0:ℕ) (p q1 q2:ℕ→ℕ→ℕ→List W→Bool) (l m g K H ph k t z:ℕ) (v:List W):Bool:=
 Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (λ y=>
  Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mvM 0 N0 p l m g k t z v y) (beq ph 1)) true
   (nodeS H (look1S2 S2 p q1 q2 l m g (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (λ h xs=>pairs h (fs xs))))) true (ble v.length 1)
def sCS2 (S2:List (ℕ×ℕ×ℕ×ℕ)) (N0:ℕ) (p0 q1 q2:ℕ→ℕ→ℕ→List W→Bool) (l m g B K t p H ph:ℕ) (v:List W):Bool:=
 Bool.rec (motive:=λ _=>Bool) false (Bool.rec (motive:=λ _=>Bool) false
  (chd (λ z r=>tCS2 S2 N0 p0 q1 q2 l m g K H ph K t z r) g (λ h=>h v) (Nat.sub B (sumc v)))
  (ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma tCd (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0)→Al R d a b) (hRne2:∀x,R x≠2) {K k t z:ℕ} {v:List W} {S:Finset ℕ} {M:List (ℕ×ℕ)}
 (h:∀p∈M,topC l m g K p.1 p.2 k t z v=false) (hs:StOk true P T l k t z v S) (hcod:∀w∈v,w.r=R w.s)
 (hmax0:max0 v=0)
 {k':ℕ} (hk:k'≤k) (hl:Live Z0 m T k' t S) (hmW:NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ))))
 (hchoice:
  (Live R m T k' t S∧∃p0∈M,p0.2=1) ∨
  (∃k0 d a b S1 p,p∈M∧k'=k0+1∧R a≠0∧R b≠0∧0 < op d a b ∧
   Bi Z0 d a b S S1∧LGt R (op d a b) m T k0 t S1 ∧
   hb (if d then shiftRight p.1 MM else p.1) (add a b)=true)):False:=by
 have un:∀p∈M,2≤v.length∧tst (pos' t) l (k+1-t) v (λ y=>
  Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv (look l m g K) l m g k t z v y) (beq p.2 1)) true
  (nodeS p.1 (lk1 l m g K K (k-1) t) (pos' t) l m g (k-t-y) v.length z v (λ h xs=>pairs h (fs xs))))=false:=by
  intro p hp
  have h:=h p hp
  change (Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (k+1-t) v (λ y=>
   Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mv (look l m g K) l m g k t z v y) (beq p.2 1)) true
   (nodeS p.1 (lk1 l m g K K (k-1) t) (pos t) l m g (k-t-y) v.length z v (λ h xs=>pairs h (fs xs))))) true (ble v.length 1):Bool)=false at h
  rw [bR,psE] at h
  cases h0:ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false=>
   rw [h0,cond_false] at h
   refine ⟨?_,h⟩
   by_contra hc
   rw [ble_eq_true_of_le (by omega)] at h0;simp at h0
 have hmin:Min Z0 m T k' t S:=⟨hl,hmW.mono (Cm_ subset_union_right)⟩
 obtain ⟨y,hFy,hyk⟩:=tsS X hs hmin hk
 have un2:=λ p hp=>(hFy _).symm.trans (un p hp).2
 rcases hchoice with ⟨hlR,p0,hp0,hp1⟩|⟨k0,d,a,b,S1,p,hpM,hk',ha,hb',hlt0,hbi,hl1,hH⟩
 . have hmv:=(or_false' X (un2 p0 hp0)).2
   have hbeq:beq p0.2 1=true:=by rw [hp1];rfl
   rw [bR,hbeq,cond_true] at hmv
   exact mvs X hR (λ hR'=>ls0 X K hR') hs ⟨λ w hw=>Or.inr (Or.inr (hcod w hw)),λ w hw h2=>absurd ((hcod w hw).symm.trans h2) (hRne2 w.s),λ h=>absurd rfl h⟩ (un p0 hp0).1 hmv k' hk (l2rP hlR hmin.2) hmin.2 (hyk.imp id λ ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 . subst hk'
   obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
   have hcard:=hs.rep.card
   have hnd:=(or_false' X (un2 p hpM)).1
   obtain ⟨z',r,hf,hst,hmem⟩:=nSb X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hbi hl1.toZ0 hyk) hbi hl1.toZ0 hH (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs
    have har:wa.r≠0:=by rw [hcod wa hwa,hax];exact ha
    have hcr:wc.r≠0:=by rw [hcod wc hwc,hcy];exact hb'
    exact pAny hp (fsm (mem_map_of_mem hwa) har) (fsm (mem_map_of_mem hwc) hcr)
     (λ e=>hbi.1 (by rw [← hax,← hcy];exact congrArg X0s e))) hnd
   have hfr:R (op d a b)=0:=by
    by_contra hne
    refine hmW k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen λ x hx=>?_)
    have hx':=hbi.sub.2.2 hx
    simp only [mem_insert] at hx'
    rcases hx' with rfl|hx'
    . exact Or.inl (Or.inl hne)
    . exact Or.inl (Or.inr hx')
   have hmaxr:max0 r≤op d a b:=m0L λ w hw hr0=>by
    rcases hmem w hw with ⟨e1,_⟩|hwv
    . omega
    . have hle:w.s≤max0 v:=m0l hwv hr0
      omega
   refine l1s X hR hR2 hRne2 (K:=K) K _ _ _ _ _ hf hst ?_ k0 (by omega) (hl1.mono hmaxr) ?_
   . intro w hw
     rcases hmem w hw with ⟨e1,e2⟩|h'
     . rw [e1,e2,hfr]
     . exact hcod w h'
   . intro q u hu' hq hqt hs'
     refine hmW (q+1) u hu' (by omega) (by omega) (.bi (d:=d) (a:=a) (b:=b) (Or.inl (Or.inr hbi.sub.1)) (Or.inl (Or.inr hbi.sub.2.1)) (hs'.widen ?_))
     rintro x ((hx|hx)|hx)
     . exact Or.inr (Or.inl (Or.inl hx))
     . have hx':=hbi.sub.2.2 hx
       simp only [mem_insert] at hx'
       rcases hx' with rfl|hx'
       . exact Or.inl rfl
       . exact Or.inr (Or.inl (Or.inr hx'))
     . exact Or.inr (Or.inr hx)
lemma nOSb {thr H:ℕ} {f:ℕ→List W→Bool} {d:Bool} {e n z t k k':ℕ} {v:List W} {S S':Finset ℕ} {x y:ℕ} {d':Bool}
 {go:(X0→X0→Bool)→List X0→Bool}
 (hs:StOk true P T l (k+1) t z v S) (hm:Min R m T (k'+1) t S) (hk:k'≤k) (hd:d=pos' t) (hn:n=v.length)
 (hSe:S'.card≤e) (hbi:Bi R d' x y S S') (hl:Live R m T k' t S')
 (hlt:thr < op d' x y) (hH:hb (if d' then shiftRight H MM else H) (add x y)=true)
 (hgo:∀h xs,go h xs=false→∀a c:W,a∈v -> c∈v -> a.s=x -> c.s=y -> xs=v.map (mkx d l (wst d l v)) →
  h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c)=false∨h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a)=false)
 (hp:nodeOS thr H f d l m g e n z v go=false):∃z' r,f z' r=false∧StOk true P T l k t z' r S'∧∀w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw [nodeOS_eq _ _ _ _ _ _ _ _ _ _ _ hs.spok] at hp
 obtain ⟨a,ha,rfl⟩:=hs.rep.mem.1 hbi.sub.1
 obtain ⟨c,hc,rfl⟩:=hs.rep.mem.1 hbi.sub.2.1
 rcases hgo _ _ hp a c ha hc rfl rfl rfl with h|h
 . have hlt':thr < (opW d' a c).s:=by simpa [oWs2] using hlt
   obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=0) hs hm hk hd hn hSe hbi hl ha hc (mFmO hlt' (pSf (hs.spok a ha) (hs.spok c hc) h d' hH))
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs],by rw [e,oWRr]⟩) id⟩
 . have hlt':thr < (opW d' c a).s:=by rw [oWs2,opC];exact hlt
   have hH':hb (if d' then shiftRight H MM else H) (add c.s a.s)=true:=by
    change hb (if d' then shiftRight H MM else H) (c.s+a.s)=true
    rw [Nat.add_comm];exact hH
   obtain ⟨z',r,h1,h2,h3⟩:=gSm X (nr:=0) hs hm hk hd hn hSe hbi.symm hl hc ha (mFmO hlt' (pSf (hs.spok c hc) (hs.spok a ha) h d' hH'))
   exact ⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw [e,oWRs,opC],by rw [e,oWRr]⟩) id⟩
lemma nMs {N:ℕ} {f:ℕ→ℕ→List W→Bool} {e n z q t k k':ℕ} {v:List W} {S S':Finset ℕ} {a:W}
 (hs:StOk true P T l (k+1) (t+1) z v S) (hm:Min R m T (k'+1) (t+1) S) (hk:k'≤k) (hn:n=v.length)
 (hSe:S'.card≤e) (hun:Un m a.s S S') (hl:Live R m T k' t S') (ha:a∈v) (hq:a.s+1≠q) (hN:hb N a.s=true)
 {rr:List W} (har':a∈rr)
 (hp:notsM N f l m g e n z q v rr=false):∃z' r,f (a.s^^^m) z' r=false∧StOk true P T l k t z' r S'∧∀w∈r,w=notW l m a∨w∈v:=by
 subst hn
 have hmin:=hun.min hl hm.2
 have hfr:=hun.fresh hl hm.2
 have hosS:∀w∈v,w.s≠(notW l m a).s:=λ w hw e=>hfr (by
  change a.s^^^m∈_
  have:w.s=a.s^^^m:=e
  rw [← this];exact sC _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain ⟨r0,hr0,hins⟩:=iSp (notW l m a) v hosS
 have h:=nMf hp har' hq hN
 rw [hins] at h
 have hl0:r0.length=v.length+1:=by rw [hr0.length_eq];simp
 have hnd:(r0.map W.s).Nodup:=by
  refine (hr0.map W.s).nodup_iff.2 ?_
  simp only [map_cons,nodup_cons,mem_map,not_exists,not_and]
  exact ⟨λ w hw=>hosS w hw,hs.rep.1⟩
 have har:a∈r0:=hr0.symm.subset (by simp [ha])
 have hmem:∀w∈r0,w=notW l m a∨w∈v:=λ w hw=>by simpa using hr0.subset hw
 by_cases q1:a.s∈S'
 . have hst:=uSt X hs hm hk hun hl ha (ka:=true) (by simp [q1]) hr0
   have hc:=hst.rep.card
   have hb1:ble (v.length+1) e=true:=ble_eq_true_of_le (by omega)
   rw [hb1] at h
   have h:chd (f (a.s^^^m)) g (λ h=>h r0) (z-a.c)=false:=by
    revert h;simp only [Bool.cond_true]
    cases chd (f (a.s^^^m)) g (λ h=>h r0) (z-a.c)<;>simp
   exact ⟨_,_,chS X (λ h=>rfl) hst hmin hk h,hst,hmem⟩
 . have hperm:(a :: r0.filter (λ w=>!(beq w.s a.s||beq w.s a.s))).Perm (notW l m a :: v):=by
    rw [filter1];exact (fPm hnd har).trans hr0
   have hst:=uSt X hs hm hk hun hl ha (ka:=false) (by simp [q1]) hperm
   simp only [Bool.cond_false,Nat.sub_zero] at hst
   have hc:=hst.rep.card
   have hlen:=hperm.length_eq
   simp only [length_cons] at hlen
   have hb1:ble v.length e=true:=ble_eq_true_of_le (by omega)
   rw [hb1] at h
   have h:chd (f (a.s^^^m)) g (rm1 a.s r0) z=false:=by
    revert h;simp only [Bool.cond_true]
    cases chd (f (a.s^^^m)) g (rm1 a.s r0) z<;>simp
   exact ⟨_,_,chS X (rm1_eq _ _) hst hmin hk h,hst,λ w hw=>hmem w (mem_of_mem_filter hw)⟩
lemma mMs {R:ℕ→ℕ} (hR:RR R) (hRne2:∀x,R x≠2) {H2n N2:ℕ} {F:ℕ→ℕ→ℕ→List W→Bool}
 (hF:∀{R':ℕ→ℕ} {last':ℕ},RR R'→∀(k t z:ℕ) (v:List W) (S:Finset ℕ),F k t z v=false→StOk true P T l k t z v S→CP R' last' v→∀k'≤k,RP R' m T last' k' t S→NSh m T k' t (C m (S:Set ℕ))→False)
 {k t z y:ℕ} {v:List W} {S:Finset ℕ} (hs:StOk true P T l k t z v S) (hcod:∀w∈v,w.r=R w.s) (hlen:2≤v.length)
 (h:mvM H2n N2 F l m g k t z v y=false) {k':ℕ} (hk:k'≤k) (hm:Min R m T k' t S)
 (hy:y=0∨(y=1∧v.length+t=k∧NK R m T k' t S))
 (hmove:M2C R m T H2n N2 k' t S):False:=by
 obtain ⟨hA,hN⟩:=mMf H2n N2 F l m g k t z v y h
 have hcard:=hs.rep.card
 rcases hmove (by rw [hcard];exact hlen) with ⟨k0,d,a,b,S1,rfl,hb,hpor1,hH⟩|⟨hnoBi,hUn⟩
 . have hl:=hpor1.live
   obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
   obtain ⟨z',r,hf,hst,hmem⟩:=n2B X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl hH (λ h xs hp a c ha hc hax hcy hxs=>by
    subst hxs
    refine pNf hp (mem_map_of_mem ha) (mem_map_of_mem hc) ?_ ?_
    . intro e;have:a.s=c.s:=congrArg X0s e;exact hb.1 (by rw [← hax,← hcy,this])
    . by_contra hc';push Not at hc';obtain ⟨_,_,_,_,hal⟩:=hb
      have h1:a.r=R a.s:=hcod a ha;have h2:c.r=R c.s:=hcod c hc
      rw [← hax,← hcy] at hal;exact hR _ _ _ (h1▸hc'.1) (h2▸hc'.2) hal) hA
   have hfr:op d a b≠0:=λ e=>hb.fresh hl hm.2 (by rw [e];simp [C])
   have hosV:∀w∈v,w.s≠op d a b:=λ w hw e=>hb.fresh hl hm.2 (by
    rw [← e];exact sC _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
   have hcod2:CP R (op d a b) r:=by
    refine ⟨λ w hw=>?_,λ w hw hw2=>?_,λ _ w hw hws=>?_⟩
    . rcases hmem w hw with ⟨_,e2⟩|hwv;exact Or.inr (Or.inl e2);exact Or.inr (Or.inr (hcod w hwv))
    . rcases hmem w hw with ⟨e1,_⟩|hwv;exact ⟨e1,hfr⟩;exact absurd ((hcod w hwv).symm.trans hw2) (hRne2 w.s)
    . rcases hmem w hw with ⟨_,e2⟩|hwv;exact e2;exact absurd hws (hosV w hwv)
   exact hF hR _ _ _ _ _ hf hst hcod2 k0 (by simpa using hk) hpor1 (hb.min hl hm.2).2
 . exact mUs X hF hs hk hm hy (λ {k0 d a b S1}=>hnoBi k0 d a b S1) (λ a=>hb N2 a=true)
    (λ {s} ht {j j' S1 wa} hkj hj hkj' hwa hNa hu hl1 hsz=>by
     subst ht hkj hkj';obtain ⟨z1,r1,hf1,hst1,hmem1⟩:=nMs X (k:=j) hs.frz hm hj (fLn v).symm hsz hu hl1 hwa (by omega) hNa hwa (hN s rfl);exact ⟨z1,r1,cv_ok X hst1 hl1 hf1,hst1,hmem1⟩) hUn
lemma l1S2s {R:ℕ→ℕ} (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0)→Al R d a b) (hRne2:∀x,R x≠2)
 {S2:List (ℕ×ℕ×ℕ×ℕ)} {K k t z:ℕ} {v:List W} {S:Finset ℕ}
 (h:look1S2 S2 (look l m g K) (lk1 l m g K K) (lk1 l m g K (Nat.sub K 1)) l m g k t z v=false)
 (hs:StOk true P T l k t z v S) (hcod:∀w∈v,w.r=R w.s)
 {k':ℕ} (hk:k'≤k) (hl:LGt R (max0 v) m T k' t S)
 (hmW:NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ))))
 (hd2:D2C R m T S2 (max0 v) k' t S):False:=by
 unfold look1S2 at h
 cases hf2:fS2 (max0 v) S2 with
 | none=>
  rw [hf2] at h
  exact l1s X hR hR2 hRne2 (K:=K) K _ _ _ _ _ h hs hcod k' hk hl hmW
 | some p=>
  rcases p with ⟨ho,hn,nn⟩
  rw [hf2] at h
  change (Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (k+1-t) v (λ y=>
   Bool.rec (motive:=λ _=>Bool) (mvM hn nn (look l m g K) l m g k t z v y) true
    (nodeOS (max0 v) ho (lk1 l m g K (K-1) (k-1) t) (pos t) l m g (k-t-y) v.length z v pS_))) true (ble v.length 1):Bool)=false at h
  rw [bR,psE] at h
  cases h0:ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false=>
   rw [h0,cond_false] at h
   have hlen:2≤v.length:=by
    by_contra hc;rw [ble_eq_true_of_le (by omega)] at h0;simp at h0
   have hmin:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (Cm_ subset_union_right)⟩
   obtain ⟨y,hFy,hyk⟩:=tsS X hs hmin hk
   have h1:=(hFy _).symm.trans h
   beta_reduce at h1
   obtain ⟨hnd,hmv⟩:=or_false' X h1
   rcases hd2 ho hn nn hf2 with ⟨hlR,hmv2⟩|⟨k1,d2,x2,y2,S2',hk',hx2,hy2,hlt,hbi,hl2,hH⟩
   . exact mMs X hR hRne2 (λ hR'=>ls0 X K hR') hs hcod hlen hmv hk ⟨hlR,hmin.2⟩
      (hyk.imp id λ ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩) hmv2
   . subst hk'
     obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
     have hcard:=hs.rep.card
     obtain ⟨z',r,hf,hst,hmem⟩:=nOSb X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hbi hl2.toZ0 hyk) hbi hl2.toZ0 hlt hH (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      have har:a.r≠0:=by rw [hcod a ha,hax];exact hx2
      have hcr:c.r≠0:=by rw [hcod c hc,hcy];exact hy2
      exact pAny hp (fsm (mem_map_of_mem ha) har) (fsm (mem_map_of_mem hc) hcr)
       (λ e=>hbi.1 (by rw [← hax,← hcy];exact congrArg X0s e))) hnd
     have hfr:R (op d2 x2 y2)=0:=by
      by_contra hne
      refine hmW k1 t le_rfl (by omega) (by omega) (hl2.toZ0.steps.widen λ x hx=>?_)
      have hx':=hbi.sub.2.2 hx;simp only [mem_insert] at hx'
      rcases hx' with rfl|hx';exact Or.inl (Or.inl hne);exact Or.inl (Or.inr hx')
     have hmaxr:max0 r≤op d2 x2 y2:=m0L λ w hw hr0=>by
      rcases hmem w hw with ⟨e1,_⟩|hwv
      . omega
      . have hle:w.s≤max0 v:=m0l hwv hr0;omega
     refine l1s X hR hR2 hRne2 (K:=K) (K-1) _ _ _ _ _ hf hst ?_ k1 (by omega) (hl2.mono hmaxr) ?_
     . intro w hw
       rcases hmem w hw with ⟨e1,e2⟩|h'
       . rw [e1,e2,hfr]
       . exact hcod w h'
     . intro q u hu' hq hqt hs'
       refine hmW (q+1) u hu' (by omega) (by omega) (.bi (d:=d2) (a:=x2) (b:=y2) (Or.inl (Or.inr hbi.sub.1)) (Or.inl (Or.inr hbi.sub.2.1)) (hs'.widen ?_))
       rintro x ((hx|hx)|hx)
       . exact Or.inr (Or.inl (Or.inl hx))
       . have hx':=hbi.sub.2.2 hx;simp only [mem_insert] at hx'
         rcases hx' with rfl|hx';exact Or.inl rfl;exact Or.inr (Or.inl (Or.inr hx'))
       . exact Or.inr (Or.inr hx)
lemma tCS2d (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0)→Al R d a b) (hRne2:∀x,R x≠2)
 {S2:List (ℕ×ℕ×ℕ×ℕ)} {N0 K k t z:ℕ} {v:List W} {S:Finset ℕ} {M:List (ℕ×ℕ)}
 (h:∀p∈M,tCS2 S2 N0 (look l m g K) (lk1 l m g K K) (lk1 l m g K (Nat.sub K 1)) l m g K p.1 p.2 k t z v=false)
 (hs:StOk true P T l k t z v S) (hcod:∀w∈v,w.r=R w.s) (hmax0:max0 v=0)
 {k':ℕ} (hk:k'≤k) (hl:Live Z0 m T k' t S) (hmW:NSh m T k' t (C m ({x|R x≠0}∪(S:Set ℕ))))
 (hchoice:
  (Live R m T k' t S∧M2C R m T 0 N0 k' t S∧∃p0∈M,p0.2=1) ∨
  (∃k0 d a b S1 p,p∈M∧k'=k0+1∧R a≠0∧R b≠0∧0 < op d a b ∧
   Bi Z0 d a b S S1∧LGt R (op d a b) m T k0 t S1 ∧
   hb (if d then shiftRight p.1 MM else p.1) (add a b)=true ∧
   D2C R m T S2 (op d a b) k0 t S1)):False:=by
 have un:∀p∈M,2≤v.length∧tst (pos' t) l (k+1-t) v (λ y=>
  Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mvM 0 N0 (look l m g K) l m g k t z v y) (beq p.2 1)) true
  (nodeS p.1 (look1S2 S2 (look l m g K) (lk1 l m g K K) (lk1 l m g K (Nat.sub K 1)) l m g (k-1) t) (pos' t) l m g (k-t-y) v.length z v (λ h xs=>pairs h (fs xs))))=false:=by
  intro p hp
  have h:=h p hp
  change (Bool.rec (motive:=λ _=>Bool) (tst (pos t) l (k+1-t) v (λ y=>
   Bool.rec (motive:=λ _=>Bool) (Bool.rec (motive:=λ _=>Bool) false (mvM 0 N0 (look l m g K) l m g k t z v y) (beq p.2 1)) true
   (nodeS p.1 (look1S2 S2 (look l m g K) (lk1 l m g K K) (lk1 l m g K (Nat.sub K 1)) l m g (k-1) t) (pos t) l m g (k-t-y) v.length z v (λ h xs=>pairs h (fs xs))))) true (ble v.length 1):Bool)=false at h
  rw [bR,psE] at h
  cases h0:ble v.length 1 with
  | true=>rw [h0] at h;simp at h
  | false=>
   rw [h0,cond_false] at h
   refine ⟨?_,h⟩
   by_contra hc;rw [ble_eq_true_of_le (by omega)] at h0;simp at h0
 have hmin:Min Z0 m T k' t S:=⟨hl,hmW.mono (Cm_ subset_union_right)⟩
 obtain ⟨y,hFy,hyk⟩:=tsS X hs hmin hk
 have un2:=λ p hp=>(hFy _).symm.trans (un p hp).2
 rcases hchoice with ⟨hlR,hmv0,p0,hp0,hp1⟩|⟨k0,d,a,b,S1,p,hpM,hk',ha,hb',hlt0,hbi,hl1,hH,hd2⟩
 . have hmv:=(or_false' X (un2 p0 hp0)).2
   have hbeq:beq p0.2 1=true:=by rw [hp1];rfl
   rw [bR,hbeq,cond_true] at hmv
   exact mMs X hR hRne2 (λ hR'=>ls0 X K hR') hs hcod (un p0 hp0).1 hmv hk ⟨hlR,hmin.2⟩
    (hyk.imp id λ ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩) hmv0
 . subst hk'
   obtain ⟨k,rfl⟩:∃j,k=j+1:=⟨k-1,by omega⟩
   have hcard:=hs.rep.card
   have hnd:=(or_false' X (un2 p hpM)).1
   obtain ⟨z',r,hf,hst,hmem⟩:=nSb X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hbi hl1.toZ0 hyk) hbi hl1.toZ0 hH (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs
    have har:wa.r≠0:=by rw [hcod wa hwa,hax];exact ha
    have hcr:wc.r≠0:=by rw [hcod wc hwc,hcy];exact hb'
    exact pAny hp (fsm (mem_map_of_mem hwa) har) (fsm (mem_map_of_mem hwc) hcr)
     (λ e=>hbi.1 (by rw [← hax,← hcy];exact congrArg X0s e))) hnd
   have hfr:R (op d a b)=0:=by
    by_contra hne
    refine hmW k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen λ x hx=>?_)
    have hx':=hbi.sub.2.2 hx;simp only [mem_insert] at hx'
    rcases hx' with rfl|hx';exact Or.inl (Or.inl hne);exact Or.inl (Or.inr hx')
   have hcodr:∀w∈r,w.r=R w.s:=λ w hw=>by
    rcases hmem w hw with ⟨e1,e2⟩|h'
    . rw [e1,e2,hfr]
    . exact hcod w h'
   have hmaxr_le:max0 r≤op d a b:=m0L λ w hw hr0=>by
    rcases hmem w hw with ⟨e1,_⟩|hwv
    . omega
    . have hle:w.s≤max0 v:=m0l hwv hr0;omega
   have hop_mem:op d a b∈S1:=by obtain ⟨_,U,_,e2,_⟩:=hbi;rw [e2];simp
   obtain ⟨w0,hw0r,hw0s⟩:=hst.rep.mem.1 hop_mem
   have hw0r0:w0.r=0:=by rw [hcodr w0 hw0r,hw0s,hfr]
   have hmaxr_ge:op d a b≤max0 r:=by rw [← hw0s];exact m0l hw0r hw0r0
   have hmaxr_eq:max0 r=op d a b:=le_antisymm hmaxr_le hmaxr_ge
   refine l1S2s X hR hR2 hRne2 (K:=K) hf hst hcodr (by omega) (hmaxr_eq▸hl1) ?_ (hmaxr_eq▸hd2)
   intro q u hu' hq hqt hs'
   refine hmW (q+1) u hu' (by omega) (by omega) (.bi (d:=d) (a:=a) (b:=b) (Or.inl (Or.inr hbi.sub.1)) (Or.inl (Or.inr hbi.sub.2.1)) (hs'.widen ?_))
   rintro x ((hx|hx)|hx)
   . exact Or.inr (Or.inl (Or.inl hx))
   . have hx':=hbi.sub.2.2 hx;simp only [mem_insert] at hx'
     rcases hx' with rfl|hx';exact Or.inl rfl;exact Or.inr (Or.inl (Or.inr hx'))
   . exact Or.inr (Or.inr hx)
end sound
noncomputable def chk (E Q:List (ℕ×ℕ)) (Z K t H ph:ℕ):Bool:=
 (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p=>
  frc (avl l P m (rawL E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p=>
   anySub (pos t) l v 0 (λ r=>stV l m g B K t p H ph r)))
  (pwr E Z)) (pL (Q.map λ e=>16+(K-t-e.2)))) (pL (Q.map λ _=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma rPr {Q:List (ℕ×ℕ)} {Z L k t:ℕ} {S:Finset ℕ}
 (hp:pOk Z Q=true) (hL:L≤15) (hk:k < L)
 (hI:∀e∈Q,∀q u,u≤t -> q < e.2+u→¬ Stp (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW:(S:Set ℕ)⊆WZ [] Z)
 (hl:Live Z0 (mz Z) (tz Z) k t S)
 (lower:NSh (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z)))
 (cont:∀(v:List W) (X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ _=>16)) (tz Z)),
  v.Sublist (avl (lz Z) (PZ Q) (mz Z) (rawL [])) →
  Min Z0 (mz Z) (tz Z) k t S →
  StOk true (PZ Q) (tz Z) (lz Z) (L-1) t (pL (Q.map λ e=>16+(L-1-t-e.2))-sumc v) v S →
  (∀w∈v,w.r=RZ [] Z w.s) -> max0 v=0 →
  (∀i,(lz Z).testBit i=true→(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true) →
  ble v.length (Nat.sub (Nat.succ (L-1)) t)=true →
  hasP (pwr [] Z) v=true →
  NSh (mz Z) (tz Z) k t (C (mz Z) ({x|RZ [] Z x≠0}∪(S:Set ℕ)))→False):False:=by
 classical
 simp only [pOk,and_eq_true,not_eq_true',all_eq_true] at hp
 obtain ⟨⟨hp0,hp1⟩,hp2⟩:=hp
 have nb:∀{x y:ℕ},beq x y=false -> x≠y:=λ h e=>by rw [e,beq_refl] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 have hE6:∀e∈([]:List (ℕ×ℕ)),e∈six:=by simp
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,lower.mono (Cm_ hSW)⟩
 have hbd:∀x∈S,x&&&mz Z=x:=by
  intro x hx;obtain ⟨w,_,rfl⟩:=hSW hx;rw [Nat.and_assoc,Nat.and_self]
 obtain ⟨h0,h1⟩:=hm.proper hT (nb hp0) (nb hp1) hbd
 have hproj:∀e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:=by
  intro e he;obtain ⟨⟨a,b⟩,c⟩:=hp2 e he;exact ⟨eq_of_beq_eq_true a,nb b,nb c⟩
 have hno:∀e∈Q,∀q u,u≤t -> q < e.2+u →
  ¬ Stp (mz e.1) (tz Z&&&mz e.1) q u (C (mz e.1) (Im (mz e.1) S)):=by
  intro e he q u hu hq hs;have h3:=(hproj e he).1;rw [tz_sub h3] at hs
  exact hI e he q u hu hq (hs.widen (Cm_ (Im_WZ h3 hSW)))
 have htk:=hm.size.2
 have hpw:pwr [] Z=0∨pwr [] Z∈S:=Or.inl rfl
 obtain ⟨a1,a2,a3⟩:=aSp (lz Z) (PZ Q) (mz Z) (rawL [])
 set v:=(avl (lz Z) (PZ Q) (mz Z) (rawL [])).filter (λ w=>decide (w.s∈S)) with hv
 have hsub:v.Sublist (avl (lz Z) (PZ Q) (mz Z) (rawL [])):=filter_sublist
 have hnd:(v.map W.s).Nodup:=by
  rw [List.Nodup,pairwise_map];exact (a1.sublist hsub).imp λ h=>Nat.ne_of_gt h
 have hrep:Rep v S:=by
  refine ⟨hnd,Finset.ext λ x=>?_⟩
  rw [mem_toFinset,mem_map]
  constructor
  . rintro ⟨w,hw,rfl⟩;rw [hv,mem_filter] at hw;simpa using hw.2
  . intro hx;obtain ⟨w,hw,rfl⟩:=hSW hx
    obtain ⟨w',hw',e⟩:=a3 w hw (λ e=>h0 (e▸hx)) (λ e=>h1 (e▸hx))
    exact ⟨w',by rw [hv,mem_filter];exact ⟨hw',by simpa [e] using hx⟩,e⟩
 have hwok:∀w∈v,WOk (PZ Q) w:=by
  intro w hw;obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact mkW_ok _ _ _
 have hcod:∀w∈v,w.r=RZ [] Z w.s:=by
  intro w hw;obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw)
  have:x&&&mz Z∈WZ [] Z:=⟨x,hx,rfl⟩
  change 3=RZ [] Z (x&&&mz Z);rw [RZ,if_pos this]
 have hgood:∀w∈v,Good (lz Z) w.s:=by
  intro w hw;obtain ⟨x,hx,rfl⟩:=a2 w (hsub.subset hw);exact wGd (rLs hE6 hx) Z
 have hPlen:(PZ Q).length=Q.length:=by simp [PZ]
 have hPget:∀j < (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L-1)).1∧Q.getD j (0,L-1)∈Q:=by
  intro j hj;rw [hPlen] at hj
  simp [PZ,getD_eq_getElem?_getD,getElem?_map,getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ _=>16)) (tz Z):=by
  refine ⟨λ i hi=>lz_lg Z i hi,λ j hj=>?_,?_⟩
  . obtain ⟨e1,e2⟩:=hPget j hj;have h3:=hproj _ e2;rw [e1,tz_sub h3.1];exact h3
  . rw [pL_pk,length_map,hPlen];refine pCg λ j hj=>?_
    rw [getD_eq_getElem?_getD,getElem?_map,getElem?_eq_getElem hj];rfl
 have hcl:Cl true (PZ Q) (tz Z) (L-1) t (λ j=>L-1-t-(Q.getD j (0,L-1-t)).2) S:=by
  intro j hj q u hu hq;obtain ⟨e1,e2⟩:=hPget j hj
  have memj:j < Q.length:=by simpa [PZ] using hj
  have eqj:Q.getD j (0,L-1-t)=Q.getD j (0,L-1):=by
   simp [getD_eq_getElem?_getD,getElem?_eq_getElem memj]
  change q+(L-1-t-(Q.getD j (0,L-1-t)).2)+t < L-1+u at hq
  rw [eqj] at hq;rw [e1];exact hno _ e2 q u hu (by omega)
 have hle:=cLe X hrep hwok hcl hm (by omega)
 have hst:StOk true (PZ Q) (tz Z) (lz Z) (L-1) t (pL (Q.map λ e=>16+(L-1-t-e.2))-sumc v) v S:=by
  have hspok:∀w∈v,SpOk (lz Z) w:=λ w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);exact kWs _ _ _
  refine ⟨hrep,hwok,hgood,hspok,_,λ j _=>by omega,hcl,?_⟩
  rw [sEq hwok,pk16,pSb];intro j hj;have:=hle j hj;omega
 have hcov:∀i,(lz Z).testBit i=true→(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:=by
  intro i hli;right;rw [cvB]
  obtain ⟨⟨m1,m2,t1,t2⟩,_⟩:=lz_lg Z i hli
  obtain ⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2
  obtain ⟨w',hw',rfl⟩:=hrep.mem.1 hw
  exact ⟨w',hw',by rw [spB,hli,psE,hs];rfl⟩
 have hsz:=hm.size.1
 have hcard:=hrep.card
 have hble:ble v.length (Nat.sub (Nat.succ (L-1)) t)=true:=ble_eq_true_of_le (by
  change v.length≤L-1+1-t;omega)
 have hhas:hasP (pwr [] Z) v=true:=hPk (hpw.imp id λ h=>hrep.mem.1 h)
 have hmax0:max0 v=0:=max0_zero λ w hw=>by obtain ⟨x,_,rfl⟩:=a2 w (hsub.subset hw);simp [mkW,mkWC]
 refine cont v X hsub hm hst hcod hmax0 hcov hble hhas ?_
 intro q u hu hq hqt hs;rw [RZ_set] at hs
 refine lower q u hu hq hqt (hs.widen ?_)
 rintro x ((hx|hx)|hx);exact Or.inl hx;exact Or.inl (hSW hx);exact Or.inr hx
lemma rMSd {Q:List (ℕ×ℕ)} {Z L k t:ℕ} {S:Finset ℕ}
 (hp:pOk Z Q=true) (hL:L≤15) (hk:k < L)
 (hI:∀e∈Q,∀q u,u≤t -> q < e.2+u→¬ Stp (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW:(S:Set ℕ)⊆WZ [] Z)
 (hl:Live Z0 (mz Z) (tz Z) k t S)
 (lower:NSh (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z)))
 (M:List (ℕ×ℕ))
 (hchk:∀p∈M,chk [] Q Z (L-1) t p.1 p.2=false)
 (hchoice:(Live (RZ [] Z) (mz Z) (tz Z) k t S∧∃p0∈M,p0.2=1) ∨
  (∃k0 d a b S1 p,p∈M∧k=k0+1∧RZ [] Z a≠0∧RZ [] Z b≠0∧0 < op d a b ∧
   Bi Z0 d a b S S1∧LGt (RZ [] Z) (op d a b) (mz Z) (tz Z) k0 t S1 ∧
   hb (if d then shiftRight p.1 MM else p.1) (add a b)=true)):False:=by
 refine rPr hp hL hk hI hSW hl lower λ v X hsub hm hst hcod hmax0 hcov hble hhas hnsW=>?_
 have all:∀p∈M,topC (lz Z) (mz Z) (pL (Q.map λ _=>16)) (L-1) p.1 p.2 (L-1) t (pL (Q.map λ e=>16+(L-1-t-e.2))-sumc v) v=false:=by
  intro p hpM;have h2:=hchk p hpM;simp only [chk,frc_eq,st_eq] at h2
  have h3:=aSf (by simp) h2 v hsub hcov;simp only [stV,bR,hhas,hble,Bool.cond_true] at h3
  exact chS X (f:=λ z r=>topC (lz Z) (mz Z) _ (L-1) p.1 p.2 (L-1) t z r) (λ h=>rfl) hst hm (by omega) h3
 exact tCd X (RZ_R [] Z) (R2_ [] Z) (λ x=>by simp only [RZ];split_ifs<;>omega) all hst hcod hmax0 (by omega) hl hnsW hchoice
noncomputable def rCS2 (S2:List (ℕ×ℕ×ℕ×ℕ)) (N0:ℕ) (p0 q1 q2:ℕ→ℕ→ℕ→List W→Bool) (E Q:List (ℕ×ℕ)) (Z K t H ph:ℕ):Bool:=
 (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p=>
  frc (avl l P m (rawL E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p=>
   anySub (pos t) l v 0 (λ r=>sCS2 S2 N0 p0 q1 q2 l m g B K t p H ph r)))
  (pwr E Z)) (pL (Q.map λ e=>16+(K-t-e.2)))) (pL (Q.map λ _=>16))) (PZ Q)) (mz Z)) (lz Z)
noncomputable def chkS2 (S2:List (ℕ×ℕ×ℕ×ℕ)) (N0:ℕ) (E Q:List (ℕ×ℕ)) (Z K t H ph:ℕ):Bool:=
 rCS2 S2 N0 (look (lz Z) (mz Z) (pL (Q.map λ _=>16)) K)
  (lk1 (lz Z) (mz Z) (pL (Q.map λ _=>16)) K K)
  (lk1 (lz Z) (mz Z) (pL (Q.map λ _=>16)) K (Nat.sub K 1)) E Q Z K t H ph
lemma rMS2d {S2:List (ℕ×ℕ×ℕ×ℕ)} {N0:ℕ} {Q:List (ℕ×ℕ)} {Z L k t:ℕ} {S:Finset ℕ}
 (hp:pOk Z Q=true) (hL:L≤15) (hk:k < L)
 (hI:∀e∈Q,∀q u,u≤t -> q < e.2+u→¬ Stp (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW:(S:Set ℕ)⊆WZ [] Z)
 (hl:Live Z0 (mz Z) (tz Z) k t S)
 (lower:NSh (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z)))
 (M:List (ℕ×ℕ))
 (hchk:∀p∈M,chkS2 S2 N0 [] Q Z (L-1) t p.1 p.2=false)
 (hchoice:
  (Live (RZ [] Z) (mz Z) (tz Z) k t S∧M2C (RZ [] Z) (mz Z) (tz Z) 0 N0 k t S∧∃p0∈M,p0.2=1) ∨
  (∃k0 d a b S1 p,p∈M∧k=k0+1∧RZ [] Z a≠0∧RZ [] Z b≠0∧0 < op d a b ∧
   Bi Z0 d a b S S1∧LGt (RZ [] Z) (op d a b) (mz Z) (tz Z) k0 t S1 ∧
   hb (if d then shiftRight p.1 MM else p.1) (add a b)=true ∧
   D2C (RZ [] Z) (mz Z) (tz Z) S2 (op d a b) k0 t S1)):False:=by
 refine rPr hp hL hk hI hSW hl lower λ v X hsub hm hst hcod hmax0 hcov hble hhas hnsW=>?_
 have all:∀p∈M,tCS2 S2 N0
  (look (lz Z) (mz Z) (pL (Q.map λ _=>16)) (L-1))
  (lk1 (lz Z) (mz Z) (pL (Q.map λ _=>16)) (L-1) (L-1))
  (lk1 (lz Z) (mz Z) (pL (Q.map λ _=>16)) (L-1) (Nat.sub (L-1) 1))
  (lz Z) (mz Z) (pL (Q.map λ _=>16)) (L-1) p.1 p.2 (L-1) t (pL (Q.map λ e=>16+(L-1-t-e.2))-sumc v) v=false:=by
  intro p hpM;have h2:=hchk p hpM;simp only [chkS2,rCS2,frc_eq,st_eq] at h2
  have h3:=aSf (by simp) h2 v hsub hcov;simp only [sCS2,bR,hhas,hble,Bool.cond_true] at h3
  exact chS X (f:=λ z r=>tCS2 S2 N0 _ _ _ (lz Z) (mz Z) _ (L-1) p.1 p.2 (L-1) t z r) (λ h=>rfl) hst hm (by omega) h3
 exact tCS2d X (RZ_R [] Z) (R2_ [] Z) (λ x=>by simp only [RZ];split_ifs<;>omega) all hst hcod hmax0 (by omega) hl hnsW hchoice
lemma rMS {Q:List (ℕ×ℕ)} {Z L k t:ℕ} {S:Finset ℕ}
 (hp:pOk Z Q=true) (hL:L≤15) (hk:k < L)
 (hI:∀e∈Q,∀q u,u≤t -> q < e.2+u→¬ Stp (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW:(S:Set ℕ)⊆WZ [] Z)
 (hl:Live Z0 (mz Z) (tz Z) k t S)
 (lower:NSh (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z)))
 (M:List (ℕ×ℕ)) (hMf:mFl M=true)
 (hchk:∀p∈M,chk [] Q Z (L-1) t p.1 p.2=false):False:=by
 refine rMSd hp hL hk hI hSW hl lower M hchk (mFC (RZ_R [] Z) (R2_ [] Z) hMf hl ?_)
 intro q u hu hq hqt hs;rw [RZ_set] at hs
 refine lower q u hu hq hqt (hs.widen ?_)
 rintro x ((hx|hx)|hx);exact Or.inl hx;exact Or.inl (hSW hx);exact Or.inr hx
lemma rMin {Q:List (ℕ×ℕ)} {Z L k t:ℕ} {S:Finset ℕ}
 (hp:pOk Z Q=true) (hL:L≤15) (hk:k < L)
 (hI:∀e∈Q,∀q u,u≤t -> q < e.2+u→¬ Stp (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW:(S:Set ℕ)⊆WZ [] Z)
 (hl:Live Z0 (mz Z) (tz Z) k t S)
 (lower:∀j < k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
 (M:List (ℕ×ℕ)) (hMf:mFl M=true)
 (hchk:∀p∈M,chk [] Q Z (L-1) t p.1 p.2=false):False:=
 rMS hp hL hk hI hSW hl (NSh.of_sol lower) M hMf hchk
end BS
lemma Stp.sCt {m T q u S} (h:Stp m T q u S):u≤q:=by
 induction h<;>omega
def gR (t:ℕ) (e:ℕ×ℕ):ℕ×ℕ:=(e.1,e.2+1-t)
def HG (t:ℕ) (g:ℕ×ℕ):Prop:=
 ∀q u,u≤t -> q < g.2+u→¬ Stp (mz g.1) (tz g.1) q u (C (mz g.1) (WZ [] g.1))
lemma gFF {z h t:ℕ} (floor:Imp [] z h) (h0:tz z≠0) (h1:tz z≠mz z)
 (no:∀S:Finset ℕ,(S:Set ℕ)⊆WZ [] z→Live Z0 (mz z) (tz z) h t S→False):
 HG t (gR t (z,h)):=by
 intro q u hu hq steps
 change q < h+1-t+u at hq
 change Stp (mz z) (tz z) q u (C (mz z) (WZ [] z)) at steps
 have huq:=steps.sCt
 by_cases cap:t≤h+1
 . obtain ⟨k,v,S,hk,hv,count,hS,hl⟩:=steps.lCt
   have hlow:h≤k:=by
    by_contra short
    exact floor k (by omega) (hl.sol.mono le_rfl hS)
   have ek:k=h:=by omega
   have ev:v=t:=by omega
   subst k v
   have hm:Min Z0 (mz z) (tz z) h t S:=
    ⟨hl,(NSh.of_sol λ j hj=>floor j hj).mono (by rintro x (hx|hx);exact hS hx;exact Or.inr hx)⟩
   have hbd:∀x∈S,x&&&mz z=x:=by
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
noncomputable def gTs (t:ℕ) (before:List (ℕ×ℕ)) (e:ℕ×ℕ):Bool:=
 let Q:=pr (before.map (gR t)) e.1
 pOk e.1 Q&&(e.2+1≤15) &&
  (e.2 < t||!BS.chk [] Q e.1 e.2 t FF 1)
lemma cGr {t:ℕ} {before:List (ℕ×ℕ)} {e:ℕ×ℕ}
 (floor:Imp [] e.1 e.2)
 (prior:∀x∈before,HG t (gR t x))
 (tested:gTs t before e=true):HG t (gR t e):=by
 rcases e with ⟨z,h⟩
 let Q:=pr (before.map (gR t)) z
 change pOk z Q&&decide (h+1≤15)&&(decide (h < t)||!BS.chk [] Q z h t FF 1)=true at tested
 simp only [and_eq_true,decide_eq_true_eq,or_eq_true,not_eq_true'] at tested
 obtain ⟨⟨hp,hlim⟩,branch⟩:=tested
 have pn:=hp
 simp only [pOk,and_eq_true,not_eq_true',all_eq_true] at pn
 obtain ⟨⟨p0,p1⟩,_⟩:=pn
 have nb:∀{x y:ℕ},beq x y=false -> x≠y:=λ h e=>by rw [e,beq_refl] at h;simp at h
 apply gFF floor (nb p0) (nb p1)
 intro S sw hl
 have hm:Min Z0 (mz z) (tz z) h t S:=
  ⟨hl,(NSh.of_sol λ j hj=>floor j hj).mono (Cm_ sw)⟩
 rcases branch with lt|chk
 . have:=hm.size.2;omega
 . refine BS.rMin (Q:=Q) (L:=h+1) hp hlim (by omega) ?_ sw hl floor [(FF,1)] ffull ?_
   . intro x hx
     obtain ⟨y,hy,rfl⟩:=mem_map.1 (mem_of_mem_filter hx)
     exact prior y hy
   . intro p hp
     simp only [mem_singleton] at hp
     subst p
     simpa using chk
lemma aG {t:ℕ} {before group:List (ℕ×ℕ)}
 (lower:∀e∈group,Imp [] e.1 e.2)
 (prior:∀e∈before,HG t (gR t e))
 (checks:group.all (gTs t before)=true):
 ∀e∈group,HG t (gR t e):=
 λ e he=>cGr (lower e he) prior (all_eq_true.1 checks e he)
lemma jG {t:ℕ} {a b:List (ℕ×ℕ)}
 (h1:∀e∈a,HG t (gR t e))
 (h2:∀e∈b,HG t (gR t e)):
 ∀e∈a ++ b,HG t (gR t e):=
 λ e he=>(mem_append.1 he).elim (h1 e) (h2 e)
lemma gSt {z b t:ℕ} (ht:1≤t) (h0:tz z≠0) (h1:tz z≠mz z)
 (hb:HG t (z,b)) (hprev:HG (t-1) (z,b+1))
 (no:∀S:Finset ℕ,(S:Set ℕ)⊆WZ [] z→Live Z0 (mz z) (tz z) (b+t) t S→False):
 HG t (z,b+1):=by
 intro q u hu hq steps
 change q < b+1+u at hq
 change Stp (mz z) (tz z) q u (C (mz z) (WZ [] z)) at steps
 by_cases hu':u≤t-1
 . exact hprev q u hu' hq steps
 . have eu:u=t:=by omega
   subst u
   by_cases hqb:q < b+t
   . exact hb q t le_rfl hqb steps
   . have eq:q=b+t:=by omega
     subst q
     obtain ⟨k,v,S,hk,hv,hc,hS,hl⟩:=steps.lCt
     by_cases hv':v≤t-1
     . exact hprev k v hv' (by omega) (hl.steps.widen hS)
     . have ev:v=t:=by omega
       subst v
       by_cases hkb:k < b+t
       . exact hb k t le_rfl hkb (hl.steps.widen hS)
       . have ek:k=b+t:=by omega
         subst k
         have hns:NSh (mz z) (tz z) (b+t) t (C (mz z) (WZ [] z)):=by
          intro q' u' hu1 hq1 hqt hs'
          by_cases hlt:u'≤t-1
          . exact hprev q' u' hlt (by omega) hs'
          . have:u'=t:=by omega
            subst u'
            exact hb q' t le_rfl hq1 hs'
         have hm:Min Z0 (mz z) (tz z) (b+t) t S:=
          ⟨hl,hns.mono (by rintro x (hx|hx);exact hS hx;exact Or.inr hx)⟩
         have hbd:∀x∈S,x&&&mz z=x:=by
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
noncomputable def gUT (t:ℕ) (cur:List (ℕ×ℕ)) (e:ℕ×ℕ):Bool:=
 let Q:=pr cur e.1
 pOk e.1 Q&&(e.2+t+1≤15)&&!BS.chk [] Q e.1 (e.2+t) t FF 1
lemma cGU {t:ℕ} {cur:List (ℕ×ℕ)} {e:ℕ×ℕ} (ht:1≤t)
 (hb:HG t e) (hprev:HG (t-1) (e.1,e.2+1))
 (hcur:∀x∈cur,HG t x)
 (tested:gUT t cur e=true):HG t (e.1,e.2+1):=by
 rcases e with ⟨z,b⟩
 let Q:=pr cur z
 change pOk z Q&&decide (b+t+1≤15)&&!BS.chk [] Q z (b+t) t FF 1=true at tested
 simp only [and_eq_true,decide_eq_true_eq,not_eq_true'] at tested
 obtain ⟨⟨hp,hlim⟩,chk⟩:=tested
 have pn:=hp
 simp only [pOk,and_eq_true,not_eq_true',all_eq_true] at pn
 obtain ⟨⟨p0,p1⟩,_⟩:=pn
 have nb:∀{x y:ℕ},beq x y=false -> x≠y:=λ h e=>by rw [e,beq_refl] at h;simp at h
 apply gSt ht (nb p0) (nb p1) hb hprev
 intro S sw hl
 have hns:NSh (mz z) (tz z) (b+t) t (C (mz z) (WZ [] z)):=by
  intro q' u' hu1 hq1 hqt hs'
  by_cases hlt:u'≤t-1
  . exact hprev q' u' hlt (by omega) hs'
  . have:u'=t:=by omega
    subst u'
    exact hb q' t le_rfl hq1 hs'
 refine BS.rMS (Q:=Q) (L:=b+t+1) hp hlim (by omega) ?_ sw hl hns [(FF,1)] ffull ?_
 . intro x hx
   exact hcur x (mem_of_mem_filter hx)
 . intro p hp
   simp only [mem_singleton] at hp
   subst p
   simpa using chk
lemma aGU {t:ℕ} {cur group:List (ℕ×ℕ)} (ht:1≤t)
 (hb:∀e∈group,HG t e)
 (hprev:∀e∈group,HG (t-1) (e.1,e.2+1))
 (hcur:∀x∈cur,HG t x)
 (checks:group.all (gUT t cur)=true):
 ∀e∈group.map (λ x=>(x.1,x.2+1)),HG t e:=by
 intro e he
 obtain ⟨x,hx,rfl⟩:=mem_map.1 he
 exact cGU ht (hb x hx) (hprev x hx) hcur (all_eq_true.1 checks x hx)
lemma jGR {t:ℕ} {a b:List (ℕ×ℕ)}
 (h1:∀e∈a,HG t e) (h2:∀e∈b,HG t e):
 ∀e∈a ++ b,HG t e:=
 λ e he=>(mem_append.1 he).elim (h1 e) (h2 e)
lemma sG {t:ℕ} {sub sup:List (ℕ×ℕ)}
 (hsup:∀e∈sup,HG t e)
 (hsub:sub.all (λ e=>sup.any (λ x=>beq x.1 e.1&&beq x.2 e.2))=true):
 ∀e∈sub,HG t e:=by
 intro e he
 have h1:=all_eq_true.1 hsub e he
 rw [any_eq_true] at h1
 obtain ⟨x,hx,h2⟩:=h1
 simp only [and_eq_true] at h2
 have e1:x.1=e.1:=eq_of_beq_eq_true h2.1
 have e2:x.2=e.2:=eq_of_beq_eq_true h2.2
 have:x=e:=Prod.ext e1 e2
 exact this▸hsup x hx
lemma sGU {t:ℕ} {sub sup:List (ℕ×ℕ)}
 (hsup:∀e∈sup,HG t e)
 (hsub:sub.all (λ e=>sup.any (λ x=>beq x.1 e.1&&ble (e.2+1) x.2))=true):
 ∀e∈sub,HG t (e.1,e.2+1):=by
 intro e he
 have h1:=all_eq_true.1 hsub e he
 rw [any_eq_true] at h1
 obtain ⟨x,hx,h2⟩:=h1
 simp only [and_eq_true] at h2
 have e1:x.1=e.1:=eq_of_beq_eq_true h2.1
 have e2:e.2+1≤x.2:=le_of_ble_eq_true h2.2
 intro q u hu hq st
 exact hsup x hx q u hu (by change q < x.2+u;change q < e.2+1+u at hq;omega) (by rwa [e1])
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma i13 (h12:Imp [] 0 12)
 (h0:∀{S:Finset ℕ},(S:Set ℕ)⊆WZ [] 0→Live Z0 (mz 0) (tz 0) 12 0 S→False)
 (h1:∀{S:Finset ℕ},(S:Set ℕ)⊆WZ [] 0→Live Z0 (mz 0) (tz 0) 12 1 S→False)
 (h2:∀{S:Finset ℕ},(S:Set ℕ)⊆WZ [] 0→Live Z0 (mz 0) (tz 0) 12 2 S→False)
 (h3:∀{S:Finset ℕ},(S:Set ℕ)⊆WZ [] 0→Live Z0 (mz 0) (tz 0) 12 3 S→False)
 (hhi:∀{t:ℕ},4≤t -> t < 13→∀{S:Finset ℕ},(S:Set ℕ)⊆WZ [] 0→Live Z0 (mz 0) (tz 0) 12 t S→False):
 Imp [] 0 13:=by
 intro q hq hsol
 by_cases hq12:q < 12
 . exact h12 q hq12 hsol
 . have hqeq:q=12:=by omega
   subst hqeq
   obtain ⟨k,hk,t,S,hS,hl⟩:=hsol.live
   by_cases hk12:k < 12
   . exact h12 k hk12 (hl.sol.mono le_rfl hS)
   . have hkeq:k=12:=by omega
     subst hkeq
     have hT:tz 0&&&mz 0=tz 0:=by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
     have h0ne:tz 0≠0:=by decide +kernel
     have h1ne:tz 0≠mz 0:=by decide +kernel
     have hCS:C (mz 0) (S:Set ℕ)⊆C (mz 0) (WZ [] 0):=by
      rintro x (hx|hx)
      . exact hS hx
      . exact Or.inr hx
     have hm:Min Z0 (mz 0) (tz 0) 12 t S:=⟨hl,(NSh.of_sol h12).mono hCS⟩
     have hbd:∀x∈S,x&&&mz 0=x:=by
      intro x hx
      rcases hS hx with ⟨w,_,rfl⟩|h
      . rw [Nat.and_assoc,Nat.and_self]
      . simp at h;rcases h with rfl|rfl<;>simp
     obtain ⟨hz0,hz1⟩:=hm.proper hT h0ne h1ne hbd
     have hSW:(S:Set ℕ)⊆WZ [] 0:=by
      intro x hx
      rcases hS hx with h|h
      . exact h
      . simp at h;rcases h with rfl|rfl
        . exact absurd hx hz0
        . exact absurd hx hz1
     have ht13:t < 13:=by have:=hm.size.2;omega
     match t with
     | 0=>exact h0 hSW hl
     | 1=>exact h1 hSW hl
     | 2=>exact h2 hSW hl
     | 3=>exact h3 hSW hl
     | t+4=>exact hhi (by omega) ht13 hSW hl
def sIx (p:List ℕ) (i:ℕ):ℕ:=
 if i < NN then p.getD i 0 else if i < 2*NN then p.getD (i-NN) 0+NN else i
def mHf (x off:ℕ):List ℕ→ℕ
 | []=>0
 | i :: t=>lor (shiftLeft (mHf x off t) 1) (if x.testBit (i+off) then 1 else 0)
lemma mHt (x off:ℕ) (p:List ℕ) (k:ℕ):
 (mHf x off p).testBit k=(decide (k < p.length)&&x.testBit (p.getD k 0+off)):=by
 induction p generalizing k with
 | nil=>simp [mHf]
 | cons a t ih=>
  cases k with
  | zero=>
   simp only [mHf,no,testBit_or,Nat.testBit_shiftLeft,length_cons,List.getD_cons_zero,Nat.zero_lt_succ,decide_true,Bool.true_and]
   cases x.testBit (a+off)<;>simp
  | succ k=>
   simp only [mHf,no,testBit_or,Nat.testBit_shiftLeft,length_cons,List.getD_cons_succ,Nat.succ_lt_succ_iff]
   have h1:1≤k+1:=by omega
   cases x.testBit (a+off) with
   | false=>simp [h1,ih]
   | true=>
    have h1b:(1:ℕ).testBit (k+1)=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega:1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) h1))
    simp [h1,h1b,ih]
def mB (p:List ℕ) (x:ℕ):ℕ:=
 lor (mHf x 0 p) (shiftLeft (mHf x NN p) NN)
lemma mBt {p:List ℕ} (hp:p.length=NN) (x i:ℕ):
 (mB p x).testBit i=(decide (i < 2*NN)&&x.testBit (sIx p i)):=by
 unfold mB
 rw [no,testBit_or,show shiftLeft (mHf x NN p) NN=(mHf x NN p) <<< NN from rfl,
  Nat.testBit_shiftLeft,mHt,mHt,hp]
 by_cases h1:i < NN
 . have h2:i < 2*NN:=by omega
   have h3:¬ (NN≤ i):=by omega
   simp [sIx,h1,h2,h3]
 . by_cases h2:i < 2*NN
   . have h3:NN≤ i:=by omega
     have h4:i-NN < NN:=by omega
     simp [sIx,h1,h2,h3,h4]
   . have h4:¬ (i-NN < NN):=by omega
     simp [h1,h2,h4]
lemma mBa {p:List ℕ} (hp:p.length=NN) (x y:ℕ):mB p (x&&&y)=mB p x&&&mB p y:=by
 apply eq_of_testBit_eq;intro i;simp only [testBit_and,mBt hp];cases decide (i < 2*NN)<;>simp
lemma mBr {p:List ℕ} (hp:p.length=NN) (x y:ℕ):mB p (x|||y)=mB p x|||mB p y:=by
 apply eq_of_testBit_eq;intro i;simp only [testBit_or,mBt hp];cases decide (i < 2*NN)<;>simp
lemma mBo {p:List ℕ} (hp:p.length=NN) (d:Bool) (x y:ℕ):mB p (op d x y)=op d (mB p x) (mB p y):=by
 cases d with
 | false=>exact mBa hp x y
 | true=>exact mBr hp x y
lemma mBx {p:List ℕ} (hp:p.length=NN) (x y:ℕ):mB p (x^^^y)=mB p x^^^mB p y:=by
 apply eq_of_testBit_eq;intro i;simp only [testBit_xor,mBt hp];cases decide (i < 2*NN)<;>simp
def sBO (p q:List ℕ):Bool:=
 beq p.length NN&&beq q.length NN &&
 (List.range NN).all (λ i=>
  let pi:=p.getD i 0
  let qi:=q.getD i 0
  decide (pi < NN)&&decide (qi < NN) &&
  beq (q.getD pi 0) i&&beq (p.getD qi 0) i)
def rawW:List ℕ:=rawP.map (λ w=>w&&&mz 0)
def symOk (p q:List ℕ):Bool:=
 decide (mz 0 < 2 ^ (2*NN)) &&
 sBO p q &&
 beq (mB p (mz 0)) (mz 0) &&
 beq (mB p (tz 0)) (tz 0) &&
 rawW.all (λ a=>let ma:=mB p a;rawW.any (λ b=>beq ma b))
lemma symBijOk_inv {p q:List ℕ} (h:sBO p q=true) {i:ℕ} (hi:i < 2*NN):
 sIx p i < 2*NN∧sIx q (sIx p i)=i:=by
 simp only [sBO,and_eq_true,decide_eq_true_eq,all_eq_true,mem_range] at h
 obtain ⟨⟨_,_⟩,hall⟩:=h
 by_cases h1:i < NN
 . obtain ⟨⟨⟨hp,_⟩,hqp⟩,_⟩:=hall i h1
   have eq1:q.getD (p.getD i 0) 0=i:=eq_of_beq_eq_true hqp
   simp only [sIx,h1,ite_true,hp]
   exact ⟨by omega,eq1⟩
 . have h2:i-NN < NN:=by omega
   obtain ⟨⟨⟨hp,_⟩,hqp⟩,_⟩:=hall (i-NN) h2
   have eq1:q.getD (p.getD (i-NN) 0) 0=i-NN:=eq_of_beq_eq_true hqp
   have hn1:¬ (p.getD (i-NN) 0+NN < NN):=by omega
   have hlt2:p.getD (i-NN) 0+NN < 2*NN:=by omega
   have h1p:sIx p i=p.getD (i-NN) 0+NN:=by simp [sIx,h1,hi]
   rw [h1p]
   refine ⟨hlt2,?_⟩
   simp only [sIx,hn1,ite_false,hlt2,ite_true]
   rw [show p.getD (i-NN) 0+NN-NN=p.getD (i-NN) 0 by omega,eq1]
   omega
lemma sOs {p q:List ℕ} (h:symOk p q=true):
 p.length=NN∧q.length=NN ∧
 mz 0 < 2 ^ (2*NN) ∧
 (∀x,x&&&mz 0=x -> mB q (mB p x)=x) ∧
 mB p (mz 0)=mz 0 ∧
 mB p (tz 0)=tz 0 ∧
 (∀x∈WZ [] 0,mB p x∈WZ [] 0):=by
 simp only [symOk,and_eq_true,decide_eq_true_eq,all_eq_true,any_eq_true] at h
 obtain ⟨⟨⟨⟨hlt,hbij⟩,hmz⟩,htz⟩,hraw⟩:=h
 have hbij':=hbij
 simp only [sBO,and_eq_true] at hbij'
 have hpL:p.length=NN:=eq_of_beq_eq_true hbij'.1.1
 have hqL:q.length=NN:=eq_of_beq_eq_true hbij'.1.2
 refine ⟨hpL,hqL,hlt,?_,eq_of_beq_eq_true hmz,eq_of_beq_eq_true htz,?_⟩
 . intro x hx
   have hxlt:x < 2 ^ (2*NN):=lt_of_le_of_lt (hx▸Nat.and_le_right) hlt
   apply eq_of_testBit_eq;intro i;rw [mBt hqL]
   by_cases hi:i < 2*NN
   . simp only [hi,decide_true,Bool.true_and]
     have hsym_q:sBO q p=true:=by
      simp only [sBO,and_eq_true,decide_eq_true_eq,all_eq_true,mem_range] at hbij ⊢
      obtain ⟨⟨hp,hq⟩,hall⟩:=hbij
      refine ⟨⟨hq,hp⟩,λ j hj=>?_⟩
      obtain ⟨⟨⟨a,b⟩,c⟩,d⟩:=hall j hj
      exact ⟨⟨⟨b,a⟩,d⟩,c⟩
     obtain ⟨hqi,hpq⟩:=symBijOk_inv hsym_q hi
     rw [mBt hpL,decide_eq_true hqi,Bool.true_and,hpq]
   . have hxf:x.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hxlt (Nat.pow_le_pow_right (by omega) (by omega)))
     simp [hi,hxf]
 . intro x hx
   obtain ⟨w,hw,rfl⟩:=hx
   simp only [rawL,map_nil,List.append_nil] at hw
   have haW:w&&&mz 0∈rawW:=mem_map.2 ⟨w,hw,rfl⟩
   obtain ⟨b,hbW,heq⟩:=hraw (w&&&mz 0) haW
   obtain ⟨w',hw',rfl⟩:=mem_map.1 hbW
   exact ⟨w',by simp [rawL,hw'],eq_of_beq_eq_true heq⟩
lemma Live.mapBits_ok {p q:List ℕ} (h:symOk p q=true) {k t:ℕ} {S:Finset ℕ}
 (hbd:∀x∈S,x&&&mz 0=x) (hl:Live Z0 (mz 0) (tz 0) k t S):
 Live Z0 (mz 0) (tz 0) k t (S.image (mB p)):=by
 obtain ⟨hpL,_,_,hinj,hmz,htz,_⟩:=sOs h
 induction hl with
 | stop=>rw [Finset.image_singleton,htz];exact .stop
 | @un k t a U hl ih=>
  have ha:a&&&mz 0=a:=hbd a (by simp)
  have hbd':∀x∈insert (a^^^mz 0) U,x&&&mz 0=x:=by
   intro x hx;simp only [mem_insert] at hx
   rcases hx with rfl|hx
   . apply eq_of_testBit_eq;intro i
     have ea:=congrArg (λ n=>n.testBit i) ha
     simp only [testBit_and,testBit_xor] at ea ⊢
     cases h1:a.testBit i<;>cases h2:(mz 0).testBit i<;>simp_all
   . exact hbd x (by simp [hx])
  rw [image_insert]
  refine .un ?_
  have e:=ih hbd'
  rw [image_insert,mBx hpL,hmz] at e;exact e
 | @bi k t d a b U hab _ hl ih=>
  have ha:a&&&mz 0=a:=hbd a (by simp)
  have hb:b&&&mz 0=b:=hbd b (by simp)
  have hab':mB p a≠mB p b:=λ e=>hab (by rw [← hinj a ha,← hinj b hb,e])
  have hbd':∀x∈insert (op d a b) U,x&&&mz 0=x:=by
   intro x hx;simp only [mem_insert] at hx
   rcases hx with rfl|hx
   . cases d<;>(apply eq_of_testBit_eq;intro i;have ea:=congrArg (λ n=>n.testBit i) ha;have eb:=congrArg (λ n=>n.testBit i) hb;simp only [op,testBit_and,testBit_or] at ea eb ⊢;cases h1:a.testBit i<;>cases h2:b.testBit i<;>cases h3:(mz 0).testBit i<;>simp_all)
   . exact hbd x (by simp [hx])
  rw [image_insert,image_insert]
  refine .bi (d:=d) hab' (al0 _ _ _) ?_
  have e:=ih hbd'
  rw [image_insert,mBo hpL] at e;exact e
def HOr (R:ℕ→ℕ) (m T k t:ℕ) (S:Finset ℕ) (g:ℕ):Prop:=
 ∃k0 d a b S1,k=k0+1∧R a≠0∧R b≠0∧0 < op d a b∧op d a b=g ∧
  Bi Z0 d a b S S1∧LGt R (op d a b) m T k0 t S1
lemma hOb {R:ℕ→ℕ} (hR:RR R) (hR2:∀d a b,(R a=0∨R b=0)→Al R d a b)
 {m T k0 t:ℕ} {d0:Bool} {a b:ℕ} {S S1:Finset ℕ}
 (ha:R a≠0) (hb:R b≠0) (hbi:Bi Z0 d0 a b S S1) (hl1:Live Z0 m T k0 t S1)
 (hm:NSh m T (k0+1) t (C m ({x|R x≠0}∪(S:Set ℕ)))):
 ∃g'≤op d0 a b,HOr R m T (k0+1) t S g':=by
 obtain ⟨hab,U,rfl,rfl,_⟩:=hbi
 have hb0:Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,al0 _ _ _⟩
 have hfr:op d0 a b∉C m ({x|R x≠0}∪((insert a (insert b U):Finset ℕ):Set ℕ)):=by
  intro hg;apply hm k0 t le_rfl (by omega) (by omega)
  refine hl1.steps.widen λ x hx=>?_
  simp only [coe_insert,mem_insert_iff,mem_coe] at hx
  rcases hx with rfl|hx;exact hg;exact Or.inl (Or.inr (by simp [hx]))
 have hpos:0 < op d0 a b:=by
  by_contra h0;have e0:op d0 a b=0:=by omega
  exact hfr (by rw [e0];simp [C])
 have hfU:op d0 a b∉U:=λ h=>hfr (Or.inl (Or.inr (by simp [h])))
 have hfR:R (op d0 a b)=0:=by by_contra h;exact hfr (Or.inl (Or.inl h))
 have hm':NSh m T k0 t (C m ({x|R x≠0}∪((insert (op d0 a b) U:Finset ℕ):Set ℕ))):=by
  intro q u hu hq hqt hs
  refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (hs.widen ?_))
  rintro x ((hx|hx)|hx)
  . exact Or.inr (Or.inl (Or.inl hx))
  . simp only [coe_insert,mem_insert_iff,mem_coe] at hx
    rcases hx with rfl|hx;exact Or.inl rfl;exact Or.inr (Or.inl (Or.inr (by simp [hx])))
  . exact Or.inr (Or.inr hx)
 have hl1gt:LGt R 0 m T k0 t (insert (op d0 a b) U):=hl1.toGt0 (hm'.mono (Cm_ subset_union_right))
 rcases fGt hR hR2 hl1gt hm' with h|⟨k1,d,x,y,S2,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl2⟩
 . exact ⟨op d0 a b,le_rfl,k0,d0,a,b,insert (op d0 a b) U,rfl,ha,hb,hpos,rfl,hb0,h.toGt hR⟩
 . have hne_o:op d x y≠op d0 a b:=by
    intro e
    have hb1:Bi Z0 d x y (insert (op d0 a b) U) (insert (op d x y) V):=⟨hxy,V,e1,rfl,hal'⟩
    exact hb1.fresh hl2.toZ0 (hm'.mono (Cm_ subset_union_right)) (sC _ _ (by rw [e];simp))
   rcases lt_or_gt_of_ne hne_o with hlt|hgt
   . set o:=op d0 a b with ho
     have nx:x≠o:=λ e=>hx (e▸hfR)
     have ny:y≠o:=λ e=>hy (e▸hfR)
     have hmV:o∈V:=by
      have:o∈insert x (insert y V):=by rw [← e1];simp
      simp at this;rcases this with h|h|h
      . exact absurd h.symm nx
      . exact absurd h.symm ny
      . exact h
     have eU:U=insert x (insert y (V.erase o)):=by
      ext z;by_cases hz:z=o
      . subst hz;simp [hfU,Ne.symm nx,Ne.symm ny]
      . have:z∈insert o U↔z∈insert x (insert y V):=by rw [e1]
        simp only [mem_insert,hz,false_or,mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢;exact this
     refine ⟨op d x y,le_of_lt hlt,k1+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,rfl,
      ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
     . rw [eU];ext z;simp only [mem_insert];constructor<;>(rintro (h|h|h|h|h)<;>simp only [h,true_or,or_true])
     . ext z;simp only [mem_insert];constructor<;>(rintro (h|h|h|h)<;>simp only [h,true_or,or_true])
     . refine .bi (d:=d0) hab (Or.inr hlt) ?_
       have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw [insert_comm,← ho,insert_erase hmV]
       rw [this];exact hl2
   . refine ⟨op d0 a b,le_rfl,k1+1,d0,a,b,insert (op d0 a b) U,rfl,ha,hb,hpos,rfl,hb0,?_⟩
     rw [e1];exact .bi (d:=d) hxy (Or.inr hgt) (hl2.mono (le_of_lt hgt))
def iOM (syms:List (List ℕ×List ℕ)) (g:ℕ):Bool:=
 syms.all (λ pq=>decide (g≤mB pq.1 g))
def hSO (syms:List (List ℕ×List ℕ)) (H:ℕ):Bool:=
 rawW.all (λ a=>rawW.all (λ b=>
  beq a b ||
  ((!iOM syms (a&&&b)||hb H (a+b)) &&
  (!iOM syms (a|||b)||hb (shiftRight H MM) (a+b)))))
def mFM (H:ℕ) (M:List (ℕ×ℕ)):Bool:=
 M.any (λ p=>beq p.2 1) &&
 (List.range MM).all (λ r=>
  (!hb H r||M.any (λ p=>hb p.1 r)) &&
  (!hb (shiftRight H MM) r||M.any (λ p=>hb (shiftRight p.1 MM) r)))
lemma sCh1 {syms:List (List ℕ×List ℕ)} {H:ℕ} {M:List (ℕ×ℕ)} {k t:ℕ} {S:Finset ℕ}
 (hSyk:syms.all (λ pq=>symOk pq.1 pq.2)=true)
 (hH:hSO syms H=true)
 (hMs:mFM H M=true)
 (hSW:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) k t S)
 (lower:NSh (mz 0) (tz 0) k t (C (mz 0) (WZ [] 0))):
 ∃(S':Finset ℕ),(S':Set ℕ)⊆WZ [] 0∧∃(hl':Live Z0 (mz 0) (tz 0) k t S'),
  (Live (RZ [] 0) (mz 0) (tz 0) k t S'∧∃p0∈M,p0.2=1) ∨
  (∃k0 d a b S1 p,p∈M∧k=k0+1∧RZ [] 0 a≠0∧RZ [] 0 b≠0∧0 < op d a b ∧
   Bi Z0 d a b S' S1∧LGt (RZ [] 0) (op d a b) (mz 0) (tz 0) k0 t S1 ∧
   hb (if d then shiftRight p.1 MM else p.1) (add a b)=true):=by
 classical
 simp only [mFM,and_eq_true,any_eq_true,all_eq_true,mem_range] at hMs
 obtain ⟨⟨p0,hp0M,hp0eq⟩,hMbits⟩:=hMs
 have hp01:p0.2=1:=eq_of_beq_eq_true hp0eq
 simp only [hSO,all_eq_true] at hH
 let P:ℕ→Prop:=λ g=>
  ∃S':Finset ℕ,(S':Set ℕ)⊆WZ [] 0∧Live Z0 (mz 0) (tz 0) k t S'∧HOr (RZ [] 0) (mz 0) (tz 0) k t S' g
 by_cases hP:∃g,P g
 . set gstar:=find hP
   obtain ⟨Sstar,hSWs,hls,k0,d,a,b,S1,hk,ha,hb',hpos,hgeq,hbi,hl1⟩:=find_spec hP
   have hmin_orb:iOM syms (op d a b)=true:=by
    simp only [iOM,all_eq_true,decide_eq_true_eq]
    intro pq hpq
    have hok:symOk pq.1 pq.2=true:=all_eq_true.1 hSyk pq hpq
    obtain ⟨hpL,_,_,hinj,hmz,_,hWZ⟩:=sOs hok
    have hbd_s:∀x∈Sstar,x&&&mz 0=x:=by
     intro x hx;obtain ⟨w,_,rfl⟩:=hSWs hx;rw [Nat.and_assoc,Nat.and_self]
    have ha_bd:a&&&mz 0=a:=hbd_s a hbi.sub.1
    have hb_bd:b&&&mz 0=b:=hbd_s b hbi.sub.2.1
    have hbd1:∀x∈S1,x&&&mz 0=x:=by
     intro x hx
     have:=hbi.sub.2.2 hx;simp only [mem_insert] at this
     rcases this with rfl|hx
     . cases d<;>(apply eq_of_testBit_eq;intro i;have ea:=congrArg (λ n=>n.testBit i) ha_bd;have eb:=congrArg (λ n=>n.testBit i) hb_bd;simp only [op,testBit_and,testBit_or] at ea eb ⊢;cases h1:a.testBit i<;>cases h2:b.testBit i<;>cases h3:(mz 0).testBit i<;>simp_all)
     . exact hbd_s x hx
    have hSW':((Sstar.image (mB pq.1):Finset ℕ):Set ℕ)⊆WZ [] 0:=by
     intro x hx;simp only [Finset.coe_image,Set.mem_image,mem_coe] at hx
     obtain ⟨y,hy,rfl⟩:=hx;exact hWZ y (hSWs hy)
    have ha':RZ [] 0 (mB pq.1 a)≠0:=by rw [RZ,if_pos (hWZ a (hSWs hbi.sub.1))];decide
    have hb'':RZ [] 0 (mB pq.1 b)≠0:=by rw [RZ,if_pos (hWZ b (hSWs hbi.sub.2.1))];decide
    have hbi':Bi Z0 d (mB pq.1 a) (mB pq.1 b) (Sstar.image (mB pq.1)) (S1.image (mB pq.1)):=by
     obtain ⟨hab,U,e1,e2,_⟩:=hbi
     refine ⟨λ e=>hab (by rw [← hinj a ha_bd,← hinj b hb_bd,e]),U.image (mB pq.1),?_,?_,al0 _ _ _⟩
     . rw [e1,image_insert,image_insert]
     . rw [e2,image_insert,mBo hpL]
    have hl1':Live Z0 (mz 0) (tz 0) k0 t (S1.image (mB pq.1)):=hl1.toZ0.mapBits_ok hok hbd1
    have hm':NSh (mz 0) (tz 0) (k0+1) t (C (mz 0) ({x|RZ [] 0 x≠0}∪((Sstar.image (mB pq.1):Finset ℕ):Set ℕ))):=by
     intro q u hu hq hqt hs'
     rw [RZ_set] at hs'
     refine lower q u hu (by omega) (by omega) (hs'.widen ?_)
     rintro x ((hx|hx)|hx);exact Or.inl hx;exact Or.inl (hSW' hx);exact Or.inr hx
    obtain ⟨g',hle',horg'⟩:=hOb (RZ_R [] 0) (R2_ [] 0) ha' hb'' hbi' hl1' hm'
    have hlive':Live Z0 (mz 0) (tz 0) k t (Sstar.image (mB pq.1)):=by
     subst hk;obtain ⟨hab',U',e1',e2',hal'⟩:=hbi';rw [e1'];exact .bi hab' hal' (e2'▸hl1')
    have hPg':P g':=⟨Sstar.image (mB pq.1),hSW',hlive',hk▸horg'⟩
    have hge:gstar≤g':=find_min' hP hPg'
    rw [← mBo hpL,hgeq] at hle'
    rw [hgeq]
    exact le_trans hge hle'
   have haW:a∈rawW:=by
    obtain ⟨w,hw,rfl⟩:=hSWs hbi.sub.1;simp only [rawL,map_nil,List.append_nil] at hw;exact mem_map.2 ⟨w,hw,rfl⟩
   have hbW:b∈rawW:=by
    obtain ⟨w,hw,rfl⟩:=hSWs hbi.sub.2.1;simp only [rawL,map_nil,List.append_nil] at hw;exact mem_map.2 ⟨w,hw,rfl⟩
   have hpair:=hH a haW b hbW
   have hne:beq a b=false:=eq_false_iff.2 λ e=>hbi.1 (eq_of_beq_eq_true e)
   simp only [hne,Bool.false_or,and_eq_true,or_eq_true,not_eq_true'] at hpair
   have hr:=hMbits ((a+b) % MM) (mod_lt _ (by decide))
   simp only [and_eq_true,or_eq_true,not_eq_true',any_eq_true] at hr
   cases d with
   | false=>
    have hmin':iOM syms (a&&&b)=true:=hmin_orb
    rcases hpair.1 with hfalse|hHb
    . rw [hmin'] at hfalse;simp at hfalse
    . rw [hbm] at hHb
      rcases hr.1 with hfalse|⟨p,hpM,hpb⟩
      . rw [hHb] at hfalse;simp at hfalse
      . rw [← hbm] at hpb
        exact ⟨Sstar,hSWs,hls,Or.inr ⟨k0,false,a,b,S1,p,hpM,hk,ha,hb',hpos,hbi,hl1,hpb⟩⟩
   | true=>
    have hmin':iOM syms (a|||b)=true:=hmin_orb
    rcases hpair.2 with hfalse|hHb
    . rw [hmin'] at hfalse;simp at hfalse
    . rw [hbm] at hHb
      rcases hr.2 with hfalse|⟨p,hpM,hpb⟩
      . rw [hHb] at hfalse;simp at hfalse
      . rw [← hbm] at hpb
        exact ⟨Sstar,hSWs,hls,Or.inr ⟨k0,true,a,b,S1,p,hpM,hk,ha,hb',hpos,hbi,hl1,hpb⟩⟩
 . have hmW:NSh (mz 0) (tz 0) k t (C (mz 0) ({x|RZ [] 0 x≠0}∪(S:Set ℕ))):=by
    intro q u hu hq hqt hs'
    rw [RZ_set] at hs'
    refine lower q u hu hq hqt (hs'.widen ?_)
    rintro x ((hx|hx)|hx);exact Or.inl hx;exact Or.inl (hSW hx);exact Or.inr hx
   have hlgt:LGt (RZ [] 0) 0 (mz 0) (tz 0) k t S:=hl.toGt0 (hmW.mono (Cm_ subset_union_right))
   rcases fGt (RZ_R [] 0) (R2_ [] 0) hlgt hmW with hlR|⟨k0,d,a,b,S1,hk,ha,hb',hpos,hbi,hl1⟩
   . exact ⟨S,hSW,hl,Or.inl ⟨hlR,p0,hp0M,hp01⟩⟩
   . exact absurd ⟨op d a b,S,hSW,hl,k0,d,a,b,S1,hk,ha,hb',hpos,rfl,hbi,hl1⟩ hP
lemma sWL {E Q:List (ℕ×ℕ)} {Z k t:ℕ} {S:Finset ℕ}
 (hp:pOk Z Q=true) (hS:(S:Set ℕ)⊆C (mz Z) (WZ E Z))
 (hl:Live Z0 (mz Z) (tz Z) k t S) (hmin:∀q < k,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))):
 (S:Set ℕ)⊆WZ E Z:=by
 have hp':=hp
 simp only [pOk,and_eq_true,not_eq_true',all_eq_true] at hp'
 have nb:∀{x y:ℕ},beq x y=false -> x≠y:=λ h e=>by rw [e,beq_refl] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 have hCS:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ E Z):=by rintro x (hx|hx);exact hS hx;exact Or.inr hx
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,(NSh.of_sol hmin).mono hCS⟩
 have hbd:∀x∈S,x&&&mz Z=x:=by
  intro x hx;rcases hS hx with ⟨w,_,rfl⟩|h
  . rw [Nat.and_assoc,Nat.and_self]
  . simp at h;rcases h with rfl|rfl<;>simp
 obtain ⟨h0,h1⟩:=hm.proper hT (nb hp'.1.1) (nb hp'.1.2) hbd
 intro x hx;rcases hS hx with h|h
 . exact h
 . simp at h;rcases h with rfl|rfl;exact absurd hx h0;exact absurd hx h1
theorem iOLs {Q:List (ℕ×ℕ)} {L k t:ℕ} {S:Finset ℕ} {syms:List (List ℕ×List ℕ)} {H:ℕ}
 (hp:pOk 0 Q=true) (hL:L≤15) (hI:∀e∈Q,Imp [] e.1 e.2)
 (hk:k < L) (hS:(S:Set ℕ)⊆C (mz 0) (WZ [] 0)) (hl:Live Z0 (mz 0) (tz 0) k t S)
 (hmin:∀q < k,¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0)))
 (hSyk:syms.all (λ pq=>symOk pq.1 pq.2)=true) (hH:hSO syms H=true)
 (M:List (ℕ×ℕ)) (hMs:mFM H M=true)
 (hchk:∀p∈M,chk [] Q 0 (L-1) t p.1 p.2=false):False:=by
 have hSW:=sWL hp hS hl hmin
 obtain ⟨S',hSW',hl',hchoice⟩:=sCh1 hSyk hH hMs hSW hl (NSh.of_sol hmin)
 exact iOLd (E:=[]) (Or.inl rfl) hp hL hI hk (λ x hx=>Or.inl (hSW' hx)) hl' hmin M hchk hchoice
def oPM (H:ℕ) (T:List (ℕ×ℕ)) (L:ℕ) (M:List (ℕ×ℕ×ℕ)):Bool:=
 pOk 0 (pr T 0)&&ble L 15&&(List.range L).all (λ t=>mFM H (selT M t))
lemma iRS {syms:List (List ℕ×List ℕ)} {H:ℕ} {T:List (ℕ×ℕ)} {L:ℕ} (M:List (ℕ×ℕ×ℕ))
 (hSyk:syms.all (λ pq=>symOk pq.1 pq.2)=true) (hH:hSO syms H=true)
 (hT:∀e∈T,Imp [] e.1 e.2) (hp:oPM H T L M=true)
 (h:M.all (okS T 0 (L-1))=true):Imp [] 0 L:=by
 classical
 simp only [oPM,and_eq_true,all_eq_true,mem_range] at hp
 intro q hq hsol
 have hex:∃q,Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0)):=⟨q,hsol⟩
 have hqL:find hex < L:=lt_of_le_of_lt (find_min' hex hsol) hq
 obtain ⟨k,hk,t,S,hS,hl⟩:=(find_spec hex).live
 have hkeq:k=find hex:=le_antisymm hk (find_min' hex (hl.sol.mono le_rfl hS))
 have hm:Min Z0 (mz 0) (tz 0) k t S:=⟨hl,(NSh.of_sol λ q' hq'=>Nat.find_min hex (by omega)).mono (by rintro x (hx|hx);exact hS hx;exact Or.inr hx)⟩
 have ht:t < L:=lt_of_le_of_lt hm.size.2 (by omega)
 refine iOLs hp.1.1 (le_of_ble_eq_true hp.1.2)
  (λ e he=>hT e (mem_of_mem_filter he)) (by omega) hS hl
  (λ q' hq'=>Nat.find_min hex (by omega)) hSyk hH (selT M t) (hp.2 t ht) (λ p hq'=>?_)
 simp only [selT,mem_map,mem_filter] at hq'
 obtain ⟨q0,⟨hq1,hq2⟩,rfl⟩:=hq'
 have h1:=all_eq_true.1 h q0 hq1
 have h2:q0.1=t:=eq_of_beq_eq_true hq2
 simp only [okS,not_eq_true'] at h1
 rw [← h2];exact h1
lemma sOz {p q:List ℕ} (hp:symOk p q=true) (hq:symOk q p=true) {x:ℕ}
 (hx:x&&&mz 0=x) (h0:RZ [] 0 x=0):RZ [] 0 (mB p x)=0:=by
 obtain ⟨_,_,_,hinj,_,_,_⟩:=sOs hp
 obtain ⟨_,_,_,_,_,_,hWZp⟩:=sOs hq
 by_contra hne
 have hmem:mB p x∈WZ [] 0:=by
  by_contra hnot;exact hne (by simp [RZ,hnot])
 have hmem':x∈WZ [] 0:=by rw [← hinj x hx];exact hWZp _ hmem
 exact absurd h0 (by simp [RZ,hmem'])
lemma Live.mapBits_R_ok {p q:List ℕ} (hp:symOk p q=true) (hq:symOk q p=true) {k t:ℕ} {S:Finset ℕ}
 (hbd:∀x∈S,x&&&mz 0=x) (hl:Live (RZ [] 0) (mz 0) (tz 0) k t S):
 Live (RZ [] 0) (mz 0) (tz 0) k t (S.image (mB p)):=by
 obtain ⟨hpL,_,_,hinj,hmz,htz,_⟩:=sOs hp
 induction hl with
 | stop=>rw [Finset.image_singleton,htz];exact .stop
 | @un k t a U hl ih=>
  have ha:a&&&mz 0=a:=hbd a (by simp)
  have hbd':∀x∈insert (a^^^mz 0) U,x&&&mz 0=x:=by
   intro x hx;simp only [mem_insert] at hx
   rcases hx with rfl|hx
   . apply eq_of_testBit_eq;intro i
     have ea:=congrArg (λ n=>n.testBit i) ha
     simp only [testBit_and,testBit_xor] at ea ⊢
     cases h1:a.testBit i<;>cases h2:(mz 0).testBit i<;>simp_all
   . exact hbd x (by simp [hx])
  rw [image_insert]
  refine .un ?_
  have e:=ih hbd'
  rw [image_insert,mBx hpL,hmz] at e;exact e
 | @bi k t d a b U hab hal hl ih=>
  have ha:a&&&mz 0=a:=hbd a (by simp)
  have hb:b&&&mz 0=b:=hbd b (by simp)
  have hab':mB p a≠mB p b:=λ e=>hab (by rw [← hinj a ha,← hinj b hb,e])
  have hal':Al (RZ [] 0) d (mB p a) (mB p b):=by
   have hor:RZ [] 0 a=0∨RZ [] 0 b=0:=by
    by_contra hc;push Not at hc;exact RZ_R [] 0 d a b hc.1 hc.2 hal
   exact R2_ [] 0 d _ _ (hor.imp (sOz hp hq ha) (sOz hp hq hb))
  have hbd':∀x∈insert (op d a b) U,x&&&mz 0=x:=by
   intro x hx;simp only [mem_insert] at hx
   rcases hx with rfl|hx
   . cases d<;>(apply eq_of_testBit_eq;intro i;have ea:=congrArg (λ n=>n.testBit i) ha;have eb:=congrArg (λ n=>n.testBit i) hb;simp only [op,testBit_and,testBit_or] at ea eb ⊢;cases h1:a.testBit i<;>cases h2:b.testBit i<;>cases h3:(mz 0).testBit i<;>simp_all)
   . exact hbd x (by simp [hx])
  rw [image_insert,image_insert]
  refine .bi (d:=d) hab' hal' ?_
  have e:=ih hbd'
  rw [image_insert,mBo hpL] at e;exact e
def nMO (syms:List (List ℕ×List ℕ)) (N0:ℕ):Bool:=
 rawW.all (λ a=>!iOM syms a||hb N0 a)
def stS (syms:List (List ℕ×List ℕ)) (g1:ℕ):List (List ℕ×List ℕ):=
 syms.filter (λ pq=>beq (mB pq.1 g1) g1)
def s2E (syms:List (List ℕ×List ℕ)) (e:ℕ×ℕ×ℕ×ℕ):Bool:=
 let (g1,ho,hn,nn):=e
 let st:=stS syms g1
 hSO st ho &&
 rawW.all (λ c=>
  (!iOM st (g1&&&c)||hb hn (g1+c)) &&
  (!iOM st (g1|||c)||hb (shiftRight hn MM) (g1+c))) &&
 hb nn g1 &&
 rawW.all (λ a=>!iOM st a||hb nn a)
def s2Ok (syms:List (List ℕ×List ℕ)) (S2:List (ℕ×ℕ×ℕ×ℕ)):Bool:=
 S2.all (s2E syms)
def sIm (syms:List (List ℕ×List ℕ)):List (List ℕ):=
 syms.map (λ pq=>rawW.map (mB pq.1))
def hSF (imgs:List (List ℕ)) (H:ℕ):Bool:=
 (List.range rawW.length).all (λ i=>
  let a:=rawW.getD i 0
  (List.range rawW.length).all (λ j=>
   let b:=rawW.getD j 0
   beq a b ||
   ((!(imgs.all (λ im=>decide (a&&&b≤ im.getD i 0&&&im.getD j 0)))||hb H (a+b)) &&
   (!(imgs.all (λ im=>decide (a|||b≤ im.getD i 0|||im.getD j 0)))||hb (shiftRight H MM) (a+b)))))
def nMF (imgs:List (List ℕ)) (N0:ℕ):Bool:=
 (List.range rawW.length).all (λ i=>
  let a:=rawW.getD i 0
  !(imgs.all (λ im=>decide (a≤ im.getD i 0)))||hb N0 a)
def s2EF (syms:List (List ℕ×List ℕ)) (imgs:List (List ℕ)) (e:ℕ×ℕ×ℕ×ℕ):Bool:=
 let (g1,ho,hn,nn):=e
 let stImgs:=(syms.zip imgs).filterMap (λ x=>if beq (mB x.1.1 g1) g1 then some x.2 else none)
 hSF stImgs ho &&
 (List.range rawW.length).all (λ i=>
  let c:=rawW.getD i 0
  (!(stImgs.all (λ im=>decide (g1&&&c≤g1&&&im.getD i 0)))||hb hn (g1+c)) &&
  (!(stImgs.all (λ im=>decide (g1|||c≤g1|||im.getD i 0)))||hb (shiftRight hn MM) (g1+c))) &&
 hb nn g1 &&
 nMF stImgs nn
def s2F (syms:List (List ℕ×List ℕ)) (S2:List (ℕ×ℕ×ℕ×ℕ)):Bool:=
 S2.all (s2EF syms (sIm syms))
lemma iGD (p:List ℕ) {i:ℕ} (hi:i < rawW.length):
 (rawW.map (mB p)).getD i 0=mB p (rawW.getD i 0):=by
 simp [getD_eq_getElem?_getD,getElem?_map,getElem?_eq_getElem hi]
lemma mRI {a:ℕ} (ha:a∈rawW):∃i < rawW.length,rawW.getD i 0=a:=by
 obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem ha
 exact ⟨i,hi,by simp [getD_eq_getElem?_getD,getElem?_eq_getElem hi]⟩
lemma sLn {syms:List (List ℕ×List ℕ)} (hSyk:syms.all (λ pq=>symOk pq.1 pq.2)=true):
 ∀pq∈syms,pq.1.length=NN:=λ pq hpq=>(sOs (all_eq_true.1 hSyk pq hpq)).1
lemma hSOF {syms:List (List ℕ×List ℕ)} (hL:∀pq∈syms,pq.1.length=NN) {H:ℕ}
 (h:hSF (sIm syms) H=true):hSO syms H=true:=by
 simp only [hSF,all_eq_true,mem_range] at h
 simp only [hSO,all_eq_true]
 intro a ha b hb'
 obtain ⟨i,hi,rfl⟩:=mRI ha
 obtain ⟨j,hj,rfl⟩:=mRI hb'
 have hij:=h i hi j hj
 have eqA:(sIm syms).all (λ im=>decide (rawW.getD i 0&&&rawW.getD j 0≤ im.getD i 0&&&im.getD j 0)) =
  iOM syms (rawW.getD i 0&&&rawW.getD j 0):=by
  apply Bool.eq_iff_iff.2
  simp only [sIm,iOM,all_eq_true,mem_map,decide_eq_true_eq]
  constructor
  . intro h1 pq hpq;rw [mBa (hL pq hpq),← iGD pq.1 hi,← iGD pq.1 hj];exact h1 _ ⟨pq,hpq,rfl⟩
  . rintro h1 _ ⟨pq,hpq,rfl⟩;rw [iGD pq.1 hi,iGD pq.1 hj,← mBa (hL pq hpq)];exact h1 pq hpq
 have eqO:(sIm syms).all (λ im=>decide (rawW.getD i 0|||rawW.getD j 0≤ im.getD i 0|||im.getD j 0)) =
  iOM syms (rawW.getD i 0|||rawW.getD j 0):=by
  apply Bool.eq_iff_iff.2
  simp only [sIm,iOM,all_eq_true,mem_map,decide_eq_true_eq]
  constructor
  . intro h1 pq hpq;rw [mBr (hL pq hpq),← iGD pq.1 hi,← iGD pq.1 hj];exact h1 _ ⟨pq,hpq,rfl⟩
  . rintro h1 _ ⟨pq,hpq,rfl⟩;rw [iGD pq.1 hi,iGD pq.1 hj,← mBr (hL pq hpq)];exact h1 pq hpq
 rw [eqA,eqO] at hij;exact hij
lemma nMOF {syms:List (List ℕ×List ℕ)} {N0:ℕ}
 (h:nMF (sIm syms) N0=true):nMO syms N0=true:=by
 simp only [nMF,all_eq_true,mem_range] at h
 simp only [nMO,all_eq_true]
 intro a ha;obtain ⟨i,hi,rfl⟩:=mRI ha
 have hi':=h i hi
 have eqI:(sIm syms).all (λ im=>decide (rawW.getD i 0≤ im.getD i 0))=iOM syms (rawW.getD i 0):=by
  apply Bool.eq_iff_iff.2;simp only [sIm,iOM,all_eq_true,mem_map,decide_eq_true_eq]
  constructor
  . intro h1 pq hpq;rw [← iGD pq.1 hi];exact h1 _ ⟨pq,hpq,rfl⟩
  . rintro h1 _ ⟨pq,hpq,rfl⟩;rw [iGD pq.1 hi];exact h1 pq hpq
 rw [eqI] at hi';exact hi'
lemma sIe (syms:List (List ℕ×List ℕ)) (g1:ℕ):
 (syms.zip (sIm syms)).filterMap (λ x=>if beq (mB x.1.1 g1) g1 then some x.2 else none) =
 sIm (stS syms g1):=by
 induction syms with
 | nil=>rfl
 | cons pq r ih=>
  simp only [sIm,stS,map_cons,List.zip_cons_cons,List.filterMap_cons,filter_cons]
  cases beq (mB pq.1 g1) g1<;>simp [sIm,stS] at ih ⊢<;>exact ih
lemma s2OF {syms:List (List ℕ×List ℕ)} (hL:∀pq∈syms,pq.1.length=NN) {S2:List (ℕ×ℕ×ℕ×ℕ)}
 (h:s2F syms S2=true):s2Ok syms S2=true:=by
 simp only [s2F,s2Ok,all_eq_true] at h ⊢
 intro e he;rcases e with ⟨g1,ho,hn,nn⟩
 have h1:=h (g1,ho,hn,nn) he
 simp only [s2EF,s2E,sIe,and_eq_true] at h1 ⊢
 have hLst:∀pq∈stS syms g1,pq.1.length=NN:=λ pq hpq=>hL pq (mem_of_mem_filter hpq)
 refine ⟨⟨⟨hSOF hLst h1.1.1.1,?_⟩,h1.1.2⟩,nMOF h1.2⟩
 have h2all:=h1.1.1.2
 simp only [all_eq_true,mem_range] at h2all ⊢
 intro c hc
 obtain ⟨i,hi,rfl⟩:=mRI hc
 have hci:=h2all i hi
 have eqA:(sIm (stS syms g1)).all (λ im=>decide (g1&&&rawW.getD i 0≤g1&&&im.getD i 0)) =
  iOM (stS syms g1) (g1&&&rawW.getD i 0):=by
  apply Bool.eq_iff_iff.2;simp only [sIm,iOM,all_eq_true,mem_map,decide_eq_true_eq]
  constructor
  . intro h2 pq hpq
    have hfix:mB pq.1 g1=g1:=eq_of_beq_eq_true (mem_filter.1 hpq).2
    rw [mBa (hLst pq hpq),hfix,← iGD pq.1 hi];exact h2 _ ⟨pq,hpq,rfl⟩
  . rintro h2 _ ⟨pq,hpq,rfl⟩
    have hfix:mB pq.1 g1=g1:=eq_of_beq_eq_true (mem_filter.1 hpq).2
    have hle:=h2 pq hpq
    rw [mBa (hLst pq hpq),hfix] at hle
    rwa [iGD pq.1 hi]
 have eqO:(sIm (stS syms g1)).all (λ im=>decide (g1|||rawW.getD i 0≤g1|||im.getD i 0)) =
  iOM (stS syms g1) (g1|||rawW.getD i 0):=by
  apply Bool.eq_iff_iff.2;simp only [sIm,iOM,all_eq_true,mem_map,decide_eq_true_eq]
  constructor
  . intro h2 pq hpq
    have hfix:mB pq.1 g1=g1:=eq_of_beq_eq_true (mem_filter.1 hpq).2
    rw [mBr (hLst pq hpq),hfix,← iGD pq.1 hi];exact h2 _ ⟨pq,hpq,rfl⟩
  . rintro h2 _ ⟨pq,hpq,rfl⟩
    have hfix:mB pq.1 g1=g1:=eq_of_beq_eq_true (mem_filter.1 hpq).2
    have hle:=h2 pq hpq
    rw [mBr (hLst pq hpq),hfix] at hle
    rwa [iGD pq.1 hi]
 rw [eqA,eqO] at hci;exact hci
lemma sOR {p q:List ℕ} (h:symOk p q=true):symOk q p=true:=by
 classical
 obtain ⟨hpL,hqL,hlt,hinj,hmz,htz,_⟩:=sOs h
 simp only [symOk,and_eq_true,decide_eq_true_eq,all_eq_true,any_eq_true] at h ⊢
 obtain ⟨⟨⟨⟨_,hbij⟩,_⟩,_⟩,hraw⟩:=h
 have hbij_q:sBO q p=true:=by
  simp only [sBO,and_eq_true,decide_eq_true_eq,all_eq_true,mem_range] at hbij ⊢
  obtain ⟨⟨hp,hq⟩,hall⟩:=hbij
  refine ⟨⟨hq,hp⟩,λ j hj=>?_⟩
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩:=hall j hj
  exact ⟨⟨⟨b,a⟩,d⟩,c⟩
 have hmz_q:mB q (mz 0)=mz 0:=(congrArg (mB q) hmz.symm).trans (hinj (mz 0) (Nat.and_self _))
 have htz_q:mB q (tz 0)=tz 0:=(congrArg (mB q) htz.symm).trans (hinj (tz 0) (by simp only [tz,nl,Nat.and_assoc,Nat.and_self]))
 refine ⟨⟨⟨⟨hlt,hbij_q⟩,by rw [hmz_q,beq_refl]⟩,by rw [htz_q,beq_refl]⟩,λ a ha=>?_⟩
 have hbd_raw:∀x∈rawW,x&&&mz 0=x:=by
  intro x hx;obtain ⟨w,_,rfl⟩:=mem_map.1 hx;rw [Nat.and_assoc,Nat.and_self]
 have hsub:rawW.toFinset.image (mB p)⊆rawW.toFinset:=by
  intro y hy;simp only [mem_image,mem_toFinset] at hy ⊢
  obtain ⟨x,hx,rfl⟩:=hy;obtain ⟨b,hb,heq⟩:=hraw x hx
  rwa [eq_of_beq_eq_true heq]
 have hinj_raw:Set.InjOn (mB p) (rawW.toFinset:Set ℕ):=by
  intro x hx y hy hxy
  have hx':=hbd_raw x (mem_toFinset.1 hx);have hy':=hbd_raw y (mem_toFinset.1 hy)
  rw [← hinj x hx',← hinj y hy',hxy]
 have heq_fs:rawW.toFinset.image (mB p)=rawW.toFinset:=
  Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj_raw])
 have ha_im:a∈rawW.toFinset.image (mB p):=by rw [heq_fs];exact mem_toFinset.2 ha
 obtain ⟨b,hb,hpb⟩:=mem_image.1 ha_im
 have hb':b∈rawW:=mem_toFinset.1 hb
 exact ⟨b,hb',by rw [← hpb,hinj b (hbd_raw b hb'),beq_refl]⟩
lemma aMo {a b:ℕ} (ha:a&&&mz 0=a) (hb:b&&&mz 0=b) (d:Bool):op d a b&&&mz 0=op d a b:=by
 cases d<;>(apply eq_of_testBit_eq;intro i;have ea:=congrArg (λ n=>n.testBit i) ha;have eb:=congrArg (λ n=>n.testBit i) hb;simp only [op,testBit_and,testBit_or] at ea eb ⊢;cases h1:a.testBit i<;>cases h2:b.testBit i<;>cases h3:(mz 0).testBit i<;>simp_all)
lemma aMx {a:ℕ} (ha:a&&&mz 0=a):(a^^^mz 0)&&&mz 0=a^^^mz 0:=by
 apply eq_of_testBit_eq;intro i;have ea:=congrArg (λ n=>n.testBit i) ha
 simp only [testBit_and,testBit_xor] at ea ⊢;cases h1:a.testBit i<;>cases h2:(mz 0).testBit i<;>simp_all
lemma bMb {p q:List ℕ} (hp:symOk p q=true) (hq:symOk q p=true) {R:ℕ→ℕ}
 (hR:R=Z0∨R=RZ [] 0) {d:Bool} {a b:ℕ} {S S1:Finset ℕ}
 (hbd:∀x∈S,x&&&mz 0=x) (hbi:Bi R d a b S S1):
 Bi R d (mB p a) (mB p b) (S.image (mB p)) (S1.image (mB p)):=by
 obtain ⟨hpL,_,_,hinj,_,_,_⟩:=sOs hp
 obtain ⟨hab,U,e1,e2,hal⟩:=hbi
 have ha:a&&&mz 0=a:=hbd a (by rw [e1];simp)
 have hb:b&&&mz 0=b:=hbd b (by rw [e1];simp)
 have hal':Al R d (mB p a) (mB p b):=by
  rcases hR with rfl|rfl
  . exact al0 _ _ _
  . have hor:RZ [] 0 a=0∨RZ [] 0 b=0:=by
     by_contra hc;push Not at hc;exact RZ_R [] 0 d a b hc.1 hc.2 hal
    exact R2_ [] 0 d _ _ (hor.imp (sOz hp hq ha) (sOz hp hq hb))
 refine ⟨λ e=>hab (by rw [← hinj a ha,← hinj b hb,e]),U.image (mB p),?_,?_,hal'⟩
 . rw [e1,image_insert,image_insert]
 . rw [e2,image_insert,mBo hpL]
lemma uMb {p q:List ℕ} (hp:symOk p q=true) {a:ℕ} {S S1:Finset ℕ}
 (hu:Un (mz 0) a S S1):Un (mz 0) (mB p a) (S.image (mB p)) (S1.image (mB p)):=by
 obtain ⟨hpL,_,_,_,hmz,_,_⟩:=sOs hp
 obtain ⟨U,e1,e2⟩:=hu
 refine ⟨U.image (mB p),?_,?_⟩
 . rw [e1,image_insert]
 . rw [e2,image_insert,mBx hpL,hmz]
lemma bd_bi {R:ℕ→ℕ} {d:Bool} {a b:ℕ} {S S1:Finset ℕ}
 (hbd:∀x∈S,x&&&mz 0=x) (hbi:Bi R d a b S S1):∀x∈S1,x&&&mz 0=x:=by
 intro x hx;have:=hbi.sub.2.2 hx;simp only [mem_insert] at this
 rcases this with rfl|hx;exact aMo (hbd a hbi.sub.1) (hbd b hbi.sub.2.1) d;exact hbd x hx
lemma iMI {p q:List ℕ} (hp:symOk p q=true) {S:Finset ℕ}
 (hbd:∀x∈S,x&&&mz 0=x):
 (S.image (mB p)).image (mB q)=S:=by
 obtain ⟨_,_,_,hinj,_,_,_⟩:=sOs hp
 ext x;simp only [mem_image]
 constructor
 . rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩;rwa [hinj y (hbd y hy)]
 . intro hx;exact ⟨mB p x,⟨x,hx,rfl⟩,hinj x (hbd x hx)⟩
lemma bIm {p q:List ℕ} (hp:symOk p q=true) {S:Finset ℕ}
 (hbd:∀x∈S,x&&&mz 0=x):
 ∀x∈S.image (mB p),x&&&mz 0=x:=by
 obtain ⟨hpL,_,_,_,hmz,_,_⟩:=sOs hp
 intro x hx;simp only [mem_image] at hx;obtain ⟨y,hy,rfl⟩:=hx
 rw [← hmz,← mBa hpL,hbd y hy]
lemma BS.HR.mapBits_R_ok {p q:List ℕ} (hp:symOk p q=true) (hq:symOk q p=true) {k t r:ℕ} {S:Finset ℕ}
 (hbd:∀x∈S,x&&&mz 0=x) (hr:BS.HR (RZ [] 0) (mz 0) (tz 0) k t S r):
 BS.HR (RZ [] 0) (mz 0) (tz 0) k t (S.image (mB p)) r:=by
 induction hr with
 | zero hl=>exact .zero (hl.mapBits_R_ok hp hq hbd)
 | succ hbi _ ih=>exact .succ (bMb hp hq (Or.inr rfl) hbd hbi) (ih (bd_bi hbd hbi))
lemma bd_un {a:ℕ} {S S1:Finset ℕ} (hbd:∀x∈S,x&&&mz 0=x) (hu:Un (mz 0) a S S1):
 ∀x∈S1,x&&&mz 0=x:=by
 intro x hx;have:=hu.sub.2 hx;simp only [mem_insert] at this
 rcases this with rfl|hx;exact aMx (hbd a hu.sub.1);exact hbd x hx
lemma sw_img {p q:List ℕ} (hp:symOk p q=true) {S:Finset ℕ} (hSW:(S:Set ℕ)⊆WZ [] 0):
 ((S.image (mB p):Finset ℕ):Set ℕ)⊆WZ [] 0:=by
 obtain ⟨_,_,_,_,_,_,hWZ⟩:=sOs hp
 intro x hx;simp only [Finset.coe_image,Set.mem_image,mem_coe] at hx
 obtain ⟨y,hy,rfl⟩:=hx;exact hWZ y (hSW hy)
lemma ns_S {k t:ℕ} {S:Finset ℕ} (hSW:(S:Set ℕ)⊆WZ [] 0)
 (lower:NSh (mz 0) (tz 0) k t (C (mz 0) (WZ [] 0))):
 NSh (mz 0) (tz 0) k t (C (mz 0) ({x|RZ [] 0 x≠0}∪(S:Set ℕ))):=by
 intro q u hu hq hqt hs';rw [RZ_set] at hs'
 refine lower q u hu hq hqt (hs'.widen ?_)
 rintro x ((hx|hx)|hx);exact Or.inl hx;exact Or.inl (hSW hx);exact Or.inr hx
lemma ns_bi {k0 t:ℕ} {d:Bool} {a b:ℕ} {S S1:Finset ℕ} (hSW:(S:Set ℕ)⊆WZ [] 0)
 (hbi:Bi Z0 d a b S S1) (lower:NSh (mz 0) (tz 0) (k0+1) t (C (mz 0) (WZ [] 0))):
 NSh (mz 0) (tz 0) k0 t (C (mz 0) ({x|RZ [] 0 x≠0}∪(S1:Set ℕ))):=by
 intro q u hu hq hqt hs'
 refine lower (q+1) u hu (by omega) (by omega) (.bi (d:=d) (a:=a) (b:=b)
  (Or.inl (hSW hbi.sub.1)) (Or.inl (hSW hbi.sub.2.1)) (hs'.widen ?_))
 rintro x ((hx|hx)|hx)
 . rw [RZ_set] at hx;exact Or.inr (Or.inl hx)
 . have hx':=hbi.sub.2.2 hx;simp only [mem_insert] at hx'
   rcases hx' with rfl|hx';exact Or.inl rfl;exact Or.inr (Or.inl (hSW hx'))
 . exact Or.inr (Or.inr hx)
lemma hSb {syms:List (List ℕ×List ℕ)} {H a b:ℕ} {d:Bool}
 (hH:hSO syms H=true) (ha:a∈rawW) (hb':b∈rawW) (hne:a≠b)
 (hmin:iOM syms (op d a b)=true):
 hb (if d then shiftRight H MM else H) (add a b)=true:=by
 simp only [hSO,all_eq_true] at hH
 have hp:=hH a ha b hb'
 have hne':beq a b=false:=eq_false_iff.2 λ e=>hne (eq_of_beq_eq_true e)
 simp only [hne',Bool.false_or,and_eq_true,or_eq_true,not_eq_true'] at hp
 cases d with
 | false=>rcases hp.1 with hf|hb;(rw [show iOM syms (a&&&b)=true from hmin] at hf;simp at hf);exact hb
 | true=>rcases hp.2 with hf|hb;(rw [show iOM syms (a|||b)=true from hmin] at hf;simp at hf);exact hb
lemma pOl {k0 k1 t:ℕ} {d1 d2:Bool} {a1 b1 x2 y2:ℕ} {S' S1 S2':Finset ℕ}
 (hSW:(S':Set ℕ)⊆WZ [] 0) (lower:NSh (mz 0) (tz 0) (k0+1) t (C (mz 0) (WZ [] 0)))
 (hbi1:Bi Z0 d1 a1 b1 S' S1) (hl1:Live Z0 (mz 0) (tz 0) k0 t S1)
 (hk0:k0=k1+1) (hx2:RZ [] 0 x2≠0) (hy2:RZ [] 0 y2≠0) (hpos2:0 < op d2 x2 y2)
 (hlt:op d2 x2 y2 < op d1 a1 b1) (hbi2:Bi Z0 d2 x2 y2 S1 S2')
 (hl2:LGt (RZ [] 0) (op d2 x2 y2) (mz 0) (tz 0) k1 t S2'):
 HOr (RZ [] 0) (mz 0) (tz 0) (k0+1) t S' (op d2 x2 y2):=by
 have hmS':=ns_S hSW lower
 have hfR:RZ [] 0 (op d1 a1 b1)=0:=by
  by_contra hneR;refine hmS' k0 t le_rfl (by omega) (by omega) (hl1.steps.widen λ x hx=>?_)
  have hx':=hbi1.sub.2.2 hx;simp only [mem_insert] at hx'
  rcases hx' with rfl|hx';exact Or.inl (Or.inl hneR);exact Or.inl (Or.inr hx')
 have nx2:x2≠op d1 a1 b1:=λ e=>hx2 (e▸hfR)
 have ny2:y2≠op d1 a1 b1:=λ e=>hy2 (e▸hfR)
 obtain ⟨hab1,U1,eS1a,eS1b,_⟩:=hbi1
 obtain ⟨hxy2,V2,eV2a,eV2b,hal2⟩:=hbi2
 have hfU1:op d1 a1 b1∉U1:=λ h=>by
  have hb0':Bi Z0 d1 a1 b1 S' S1:=⟨hab1,U1,eS1a,eS1b,al0 _ _ _⟩
  exact hb0'.fresh hl1 (lower.mono (Cm_ hSW)) (sC _ _ (by rw [eS1a];simp [h]))
 have hmgV2:op d1 a1 b1∈V2:=by
  have:op d1 a1 b1∈insert x2 (insert y2 V2):=by rw [← eV2a,eS1b];simp
  simp at this;rcases this with h|h|h;exact absurd h.symm nx2;exact absurd h.symm ny2;exact h
 have eU1:U1=insert x2 (insert y2 (V2.erase (op d1 a1 b1))):=by
  ext z;by_cases hz:z=op d1 a1 b1
  . subst hz;simp [hfU1,Ne.symm nx2,Ne.symm ny2]
  . have:z∈insert (op d1 a1 b1) U1↔z∈insert x2 (insert y2 V2):=by rw [← eS1b,eV2a]
    simp only [mem_insert,hz,false_or,mem_erase,ne_eq,not_false_eq_true,true_and] at this ⊢;exact this
 have hbi_p:Bi Z0 d2 x2 y2 S' (insert a1 (insert b1 (insert (op d2 x2 y2) (V2.erase (op d1 a1 b1))))):=
  ⟨hxy2,insert a1 (insert b1 (V2.erase (op d1 a1 b1))),
   by rw [eS1a,eU1];ext z;simp only [mem_insert];constructor<;>(rintro (h|h|h|h|h)<;>simp only [h,true_or,or_true]),
   by ext z;simp only [mem_insert];constructor<;>(rintro (h|h|h|h)<;>simp only [h,true_or,or_true]),hal2⟩
 have hl_p:LGt (RZ [] 0) (op d2 x2 y2) (mz 0) (tz 0) (k1+1) t (insert a1 (insert b1 (insert (op d2 x2 y2) (V2.erase (op d1 a1 b1))))):=by
  refine .bi (d:=d1) hab1 (Or.inr hlt) ?_
  have:insert (op d1 a1 b1) (insert (op d2 x2 y2) (V2.erase (op d1 a1 b1)))=insert (op d2 x2 y2) V2:=by
   rw [insert_comm,insert_erase hmgV2]
  rw [this];exact eV2b▸hl2
 exact ⟨k1+1,d2,x2,y2,_,by omega,hx2,hy2,hpos2,rfl,hbi_p,hl_p⟩
def HasUn (k t:ℕ) (S:Finset ℕ) (a:ℕ):Prop:=
 (∃k1 t0 d2 c S2' S3',k=k1+2∧t=t0+1∧Un (mz 0) a S S2'∧Bi (RZ [] 0) d2 (a^^^mz 0) c S2' S3'∧Live (RZ [] 0) (mz 0) (tz 0) k1 t0 S3') ∨
 (∃k1 t0 a' d2 S2' S3' S4',k=k1+3∧t=t0+2∧Un (mz 0) a S S2'∧a'≠a^^^mz 0∧Un (mz 0) a' S2' S3' ∧
  Bi (RZ [] 0) d2 (a^^^mz 0) (a'^^^mz 0) S3' S4'∧Live (RZ [] 0) (mz 0) (tz 0) k1 t0 S4')
lemma hU0 {k t a:ℕ} {S:Finset ℕ} (h:HasUn k t S a):a∈S:=by
 rcases h with ⟨_,_,_,_,_,_,_,_,hu,_,_⟩|⟨_,_,_,_,_,_,_,_,_,hu,_,_,_,_⟩<;>exact hu.sub.1
lemma hUm {p q:List ℕ} (hp:symOk p q=true) (hq:symOk q p=true) {k t a:ℕ} {S:Finset ℕ}
 (hbd:∀x∈S,x&&&mz 0=x) (hUn:HasUn k t S a):HasUn k t (S.image (mB p)) (mB p a):=by
 obtain ⟨hpL,_,_,hinj,hmz,_,_⟩:=sOs hp
 rcases hUn with ⟨k1,t0,d2,c,S2',S3',hk0,ht0,hu,hbi2,hl2R⟩|⟨k1,t0,a',d2,S2',S3',S4',hk0,ht0,hu,hne,hu',hbi2,hl2R⟩
 . have hbd2:=bd_un hbd hu
   have hbi2':=bMb hp hq (Or.inr rfl) hbd2 hbi2
   rw [mBx hpL,hmz] at hbi2'
   exact Or.inl ⟨k1,t0,d2,mB p c,S2'.image (mB p),S3'.image (mB p),hk0,ht0,
    uMb hp hu,hbi2',hl2R.mapBits_R_ok hp hq (bd_bi hbd2 hbi2)⟩
 . have hbd2:=bd_un hbd hu;have hbd3:=bd_un hbd2 hu'
   have hne':mB p a'≠mB p a^^^mz 0:=by
    intro e;rw [← hmz,← mBx hpL] at e
    exact hne (by rw [← hinj a' (hbd2 a' hu'.sub.1),← hinj (a^^^mz 0) (aMx (hbd a hu.sub.1)),e])
   have hbi2':=bMb hp hq (Or.inr rfl) hbd3 hbi2
   rw [mBx hpL,hmz,mBx hpL,hmz] at hbi2'
   exact Or.inr ⟨k1,t0,mB p a',d2,S2'.image (mB p),S3'.image (mB p),S4'.image (mB p),
    hk0,ht0,uMb hp hu,hne',uMb hp hu',hbi2',hl2R.mapBits_R_ok hp hq (bd_bi hbd3 hbi2)⟩
lemma hU2 {H2n N k t a:ℕ} {S:Finset ℕ}
 (hnoBi:∀k0 d x y S1,k=k0+1→Bi (RZ [] 0) d x y S S1→Live (RZ [] 0) (mz 0) (tz 0) k0 t S1→False)
 (hUn:HasUn k t S a) (hNa:hb N a=true):BS.M2C (RZ [] 0) (mz 0) (tz 0) H2n N k t S:=by
 intro _;refine Or.inr ⟨hnoBi,?_⟩
 rcases hUn with ⟨k1,t0,d2,c,S2',S3',hk0,ht0,hu,hbi2,hl2R⟩|⟨k1,t0,a',d2,S2',S3',S4',hk0,ht0,hu,hne,hu',hbi2,hl2R⟩
 . exact Or.inl ⟨k1,t0,a,d2,c,S2',S3',hk0,ht0,hu,hbi2,hl2R,hNa⟩
 . exact Or.inr ⟨k1,t0,a,a',d2,S2',S3',S4',hk0,ht0,hu,hne,hu',hbi2,hl2R,hNa⟩
lemma sCh2 {syms:List (List ℕ×List ℕ)} {H N0:ℕ} {S2:List (ℕ×ℕ×ℕ×ℕ)} {M:List (ℕ×ℕ)} {k t:ℕ} {S:Finset ℕ}
 (hSyk:syms.all (λ pq=>symOk pq.1 pq.2)=true)
 (hSR:syms.all (λ pq=>symOk pq.2 pq.1)=true)
 (hH:hSO syms H=true) (hN0:nMO syms N0=true) (hS2:s2Ok syms S2=true) (hMs:mFM H M=true)
 (hSW:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) k t S)
 (lw:NSh (mz 0) (tz 0) k t (C (mz 0) (WZ [] 0))):
 ∃(S':Finset ℕ),(S':Set ℕ)⊆WZ [] 0∧∃(hl':Live Z0 (mz 0) (tz 0) k t S'),
  (Live (RZ [] 0) (mz 0) (tz 0) k t S'∧BS.M2C (RZ [] 0) (mz 0) (tz 0) 0 N0 k t S'∧∃p0∈M,p0.2=1) ∨
  (∃k0 d a b S1 p,p∈M∧k=k0+1∧RZ [] 0 a≠0∧RZ [] 0 b≠0∧0 < op d a b ∧
   Bi Z0 d a b S' S1∧LGt (RZ [] 0) (op d a b) (mz 0) (tz 0) k0 t S1 ∧
   hb (if d then shiftRight p.1 MM else p.1) (add a b)=true ∧
   BS.D2C (RZ [] 0) (mz 0) (tz 0) S2 (op d a b) k0 t S1):=by
 classical
 simp only [mFM,and_eq_true,any_eq_true,all_eq_true,mem_range] at hMs
 obtain ⟨⟨p0,hp0M,hp0eq⟩,hMbits⟩:=hMs
 have hp01:p0.2=1:=eq_of_beq_eq_true hp0eq
 have hWb:∀x∈WZ [] 0,x&&&mz 0=x:=λ x ⟨_,_,e⟩=>by rw [e,Nat.and_assoc,Nat.and_self]
 have hWr:∀x∈WZ [] 0,x∈rawW:=λ x ⟨w,hw,e⟩=>by
  simp only [rawL,map_nil,List.append_nil] at hw;exact mem_map.2 ⟨w,hw,e.symm⟩
 let P:ℕ→Prop:=λ g=>
  ∃S':Finset ℕ,(S':Set ℕ)⊆WZ [] 0∧Live Z0 (mz 0) (tz 0) k t S'∧HOr (RZ [] 0) (mz 0) (tz 0) k t S' g
 by_cases hP:∃g,P g
 . set gs:=find hP
   let Wg (S' S1:Finset ℕ) (k0:ℕ):Prop:=
    (S':Set ℕ)⊆WZ [] 0∧Live Z0 (mz 0) (tz 0) k t S' ∧
    ∃d a b,k=k0+1∧RZ [] 0 a≠0∧RZ [] 0 b≠0∧0 < op d a b∧op d a b=gs ∧
     Bi Z0 d a b S' S1∧LGt (RZ [] 0) gs (mz 0) (tz 0) k0 t S1
   have hWg0:∃S' S1 k0,Wg S' S1 k0:=by
    obtain ⟨S',hSW',hl',k0,d,a,b,S1,hk,ha,hb',hpos,gq,hbi,hl1⟩:=find_spec hP
    have hgeq':op d a b=gs:=gq
    exact ⟨S',S1,k0,hSW',hl',d,a,b,hk,ha,hb',hpos,hgeq',hbi,by rwa [← hgeq']⟩
   have hgstar_orb:iOM syms gs=true:=by
    obtain ⟨Sstar,S1,k0,hSWs,_,d,a,b,hk,_,_,_,gq,hbi,hl1⟩:=hWg0
    simp only [iOM,all_eq_true,decide_eq_true_eq];intro pq hpq
    have hok:=all_eq_true.1 hSyk pq hpq
    obtain ⟨hpL,_,_,_,_,_,hWZ⟩:=sOs hok
    have hbs:∀x∈Sstar,x&&&mz 0=x:=λ x hx=>hWb x (hSWs hx)
    have hSW':=sw_img hok hSWs
    have ha':RZ [] 0 (mB pq.1 a)≠0:=by rw [RZ,if_pos (hWZ a (hSWs hbi.sub.1))];decide
    have hb'':RZ [] 0 (mB pq.1 b)≠0:=by rw [RZ,if_pos (hWZ b (hSWs hbi.sub.2.1))];decide
    have hbi':=bMb hok (all_eq_true.1 hSR pq hpq) (Or.inl rfl) hbs hbi
    have hl1':=hl1.toZ0.mapBits_ok hok (bd_bi hbs hbi)
    obtain ⟨g',hle',horg'⟩:=hOb (RZ_R [] 0) (R2_ [] 0) ha' hb'' hbi' hl1' (ns_S hSW' (hk▸lw))
    have hlive':Live Z0 (mz 0) (tz 0) k t (Sstar.image (mB pq.1)):=by
     subst hk;obtain ⟨hab',_,e1',e2',hal'⟩:=hbi';rw [e1'];exact .bi hab' hal' (e2'▸hl1')
    have hge:=find_min' hP ⟨Sstar.image (mB pq.1),hSW',hlive',hk▸horg'⟩
    rw [← mBo hpL,gq] at hle';exact le_trans hge hle'
   have hM0:∀{S' S1:Finset ℕ} {d:Bool} {a b:ℕ},
    (S':Set ℕ)⊆WZ [] 0 -> op d a b=gs→Bi Z0 d a b S' S1 →
    ∃p∈M,hb (if d then shiftRight p.1 MM else p.1) (add a b)=true:=by
    intro S' S1 d a b hSW' gq hbi
    have hHb:=hSb hH (hWr a (hSW' hbi.sub.1)) (hWr b (hSW' hbi.sub.2.1)) hbi.1 (by rw [gq];exact hgstar_orb)
    have hr:=hMbits ((a+b) % MM) (mod_lt _ (by decide))
    simp only [and_eq_true,or_eq_true,not_eq_true',any_eq_true] at hr
    cases d with
    | false=>
     simp only [Bool.false_eq_true,↓reduceIte] at hHb;rw [hbm] at hHb
     rcases hr.1 with hf|⟨p,hpM,hpb⟩;exact absurd hHb (by simpa using hf);rw [← hbm] at hpb;exact ⟨p,hpM,hpb⟩
    | true=>
     simp only [↓reduceIte] at hHb;rw [hbm] at hHb
     rcases hr.2 with hf|⟨p,hpM,hpb⟩;exact absurd hHb (by simpa using hf);rw [← hbm] at hpb;exact ⟨p,hpM,hpb⟩
   have hWs:∀{S' S1:Finset ℕ} {k0:ℕ},Wg S' S1 k0 →
    ∀pq∈stS syms gs,Wg (S'.image (mB pq.1)) (S1.image (mB pq.1)) k0:=by
    intro S' S1 k0 ⟨hSW',_,d,a,b,hk,_,_,hpos,gq,hbi,hl1⟩ pq hpq
    simp only [stS,mem_filter] at hpq
    have hfix:mB pq.1 gs=gs:=eq_of_beq_eq_true hpq.2
    have hok:=all_eq_true.1 hSyk pq hpq.1;have oR:=all_eq_true.1 hSR pq hpq.1
    obtain ⟨hpL,_,_,_,_,_,hWZ⟩:=sOs hok
    have hbs:∀x∈S',x&&&mz 0=x:=λ x hx=>hWb x (hSW' hx)
    have hSW'':=sw_img hok hSW'
    have ha':RZ [] 0 (mB pq.1 a)≠0:=by rw [RZ,if_pos (hWZ a (hSW' hbi.sub.1))];decide
    have hb'':RZ [] 0 (mB pq.1 b)≠0:=by rw [RZ,if_pos (hWZ b (hSW' hbi.sub.2.1))];decide
    have hbi':=bMb hok oR (Or.inl rfl) hbs hbi
    have hl1z:=hl1.toZ0.mapBits_ok hok (bd_bi hbs hbi)
    have hlive':Live Z0 (mz 0) (tz 0) k t (S'.image (mB pq.1)):=by
     subst hk;obtain ⟨hab',_,e1',e2',hal'⟩:=hbi';rw [e1'];exact .bi hab' hal' (e2'▸hl1z)
    have heq':op d (mB pq.1 a) (mB pq.1 b)=gs:=by rw [← mBo hpL,gq,hfix]
    have hmS1':=ns_bi hSW'' hbi' (hk▸lw)
    have hl1gt:LGt (RZ [] 0) gs (mz 0) (tz 0) k0 t (S1.image (mB pq.1)):=by
     rcases fGt (RZ_R [] 0) (R2_ [] 0) (hl1z.toGt0 (hmS1'.mono (Cm_ subset_union_right))) hmS1' with
      hlR'|⟨k1,d2,x2,y2,S2',hk0,hx2,hy2,hpos2,b2,hl2⟩
     . exact hlR'.toGt (RZ_R [] 0)
     . have hne2:op d2 x2 y2≠gs:=λ e=>
        b2.fresh hl2.toZ0 (hk0▸hmS1'.mono (Cm_ subset_union_right))
         (sC _ _ (by obtain ⟨_,_,_,e2,_⟩:=hbi';rw [e,← heq',e2];simp))
       rcases lt_or_gt_of_ne hne2 with hlt2|hgt2
       . have horg:=pOl hSW'' (hk▸lw) hbi' hl1z hk0 hx2 hy2 hpos2 (heq'.symm▸hlt2) b2 hl2
         exact absurd (find_min' hP ⟨S'.image (mB pq.1),hSW'',hlive',hk▸horg⟩) (by omega)
       . subst hk0;obtain ⟨hxy2,_,eV1,eV2,_⟩:=b2
         rw [eV1];exact .bi (d:=d2) hxy2 (Or.inr hgt2) (eV2▸hl2.mono (le_of_lt hgt2))
    exact ⟨hSW'',hlive',d,mB pq.1 a,mB pq.1 b,hk,ha',hb'',by rw [heq',← gq];exact hpos,heq',hbi',hl1gt⟩
   cases hfS2:BS.fS2 gs S2 with
   | none=>
    obtain ⟨S',S1,k0,hSW',hl',d,a,b,hk,ha,hb',hpos,gq,hbi,hl1⟩:=hWg0
    obtain ⟨p,hpM,hpb⟩:=hM0 hSW' gq hbi
    exact ⟨S',hSW',hl',Or.inr ⟨k0,d,a,b,S1,p,hpM,hk,ha,hb',hpos,hbi,by rwa [gq],hpb,
     λ _ _ _ hEq=>by rw [gq,hfS2] at hEq;cases hEq⟩⟩
   | some entry=>
    rcases entry with ⟨ho,hn,nn⟩
    have hent:s2E syms (gs,ho,hn,nn)=true:=all_eq_true.1 hS2 _ (BS.f2m hfS2)
    simp only [s2E,and_eq_true,all_eq_true] at hent
    obtain ⟨⟨⟨hHo,hHn⟩,hNg1⟩,hNn⟩:=hent
    let P2:ℕ→Prop:=λ g2=>
     gs < g2∧∃S' S1 k0,Wg S' S1 k0 ∧
      ∃k1 d2 x2 y2 S2',k0=k1+1∧RZ [] 0 x2≠0∧RZ [] 0 y2≠0∧op d2 x2 y2=g2 ∧
       Bi Z0 d2 x2 y2 S1 S2'∧LGt (RZ [] 0) g2 (mz 0) (tz 0) k1 t S2'
    by_cases hP2:∃g2,P2 g2
    . set g2star:=find hP2
      obtain ⟨hgt2,S',S1,k0,hWg,k1,d2,x2,y2,S2',hk0,hx2,hy2,hg2,b2,hl2⟩:=find_spec hP2
      have hg2_orb:iOM (stS syms gs) g2star=true:=by
       simp only [iOM,all_eq_true,decide_eq_true_eq];intro pq hpq
       have hpq':=hpq;simp only [stS,mem_filter] at hpq'
       have hok:=all_eq_true.1 hSyk pq hpq'.1;have oR:=all_eq_true.1 hSR pq hpq'.1
       obtain ⟨hpL,_,_,_,_,_,hWZ⟩:=sOs hok
       have hWg':=hWs hWg pq hpq
       have hWc:=hWg;obtain ⟨hSW',_,_,_,_,_,_,_,_,_,hbi1,_⟩:=hWc
       have d1_:=bd_bi (λ x hx=>hWb x (hSW' hx)) hbi1
       have hx2':RZ [] 0 (mB pq.1 x2)≠0:=by rw [RZ,if_pos (hWZ x2 (by by_contra h';exact hx2 (by simp [RZ,h'])))];decide
       have hy2':RZ [] 0 (mB pq.1 y2)≠0:=by rw [RZ,if_pos (hWZ y2 (by by_contra h';exact hy2 (by simp [RZ,h'])))];decide
       have hbi2':=bMb hok oR (Or.inl rfl) d1_ b2
       have hl2':=hl2.toZ0.mapBits_ok hok (bd_bi d1_ b2)
       have hWg'_c:=hWg';obtain ⟨hSW'',hlive'',d1',a1',b1',hk1',_,_,_,hgeq1',hbi1',hl1'⟩:=hWg'_c
       have hmS1':=ns_bi hSW'' hbi1' (hk1'▸lw)
       obtain ⟨g2',hle2',k2,d2',x2',y2',S2'',hk2,hx2'',hy2'',hpos2',hg',hbi2'',hl2''⟩:=
        hOb (RZ_R [] 0) (R2_ [] 0) hx2' hy2' hbi2' hl2' (hk0▸hmS1')
       have hne_g:g2'≠gs:=λ e=>
        hbi2''.fresh hl2''.toZ0 (hk2▸(hk0▸hmS1').mono (Cm_ subset_union_right))
         (sC _ _ (by obtain ⟨_,_,_,e2,_⟩:=hbi1';rw [hg',e,← hgeq1',e2];simp))
       have hgt_g:gs < g2':=by
        by_contra hle;push Not at hle
        have hlt_g:op d2' x2' y2' < op d1' a1' b1':=by rw [hgeq1',hg'];exact lt_of_le_of_ne hle hne_g
        have horg:=pOl hSW'' (hk1'▸lw) hbi1' hl1'.toZ0 (by omega) hx2'' hy2'' hpos2' hlt_g hbi2'' hl2''
        exact absurd (find_min' hP ⟨S'.image (mB pq.1),hSW'',hlive'',hk1'▸hg'▸horg⟩) (by omega)
       have hge2:=find_min' hP2 ⟨hgt_g,S'.image (mB pq.1),S1.image (mB pq.1),k0,hWg',k2,d2',x2',y2',S2'',by omega,hx2'',hy2'',hg',hbi2'',by rwa [← hg']⟩
       rw [← mBo hpL,hg2] at hle2';exact le_trans hge2 hle2'
      have hHo_bit:=hSb hHo (hWr x2 (by by_contra h';exact hx2 (by simp [RZ,h'])))
       (hWr y2 (by by_contra h';exact hy2 (by simp [RZ,h']))) b2.1 (by rw [hg2];exact hg2_orb)
      obtain ⟨hSW',hl',d1,a1,b1,hk1,ha1,hb1,hp1,hg1,hbi1,hl1⟩:=hWg
      obtain ⟨p,hpM,hpb⟩:=hM0 hSW' hg1 hbi1
      refine ⟨S',hSW',hl',Or.inr ⟨k0,d1,a1,b1,S1,p,hpM,hk1,ha1,hb1,hp1,hbi1,by rwa [hg1],hpb,?_⟩⟩
      intro _ _ _ hEq;rw [hg1,hfS2] at hEq;cases hEq
      exact Or.inr ⟨k1,d2,x2,y2,S2',hk0,hx2,hy2,by rw [hg1,hg2];exact hgt2,b2,by rwa [hg2],hHo_bit⟩
    . have hWl:∀{S' S1:Finset ℕ} {k0:ℕ},Wg S' S1 k0→Live (RZ [] 0) (mz 0) (tz 0) k0 t S1:=by
       intro S' S1 k0 hWg;have hWc:=hWg;obtain ⟨hSW',_,_,_,_,hk1,_,_,_,_,hbi1,hl1⟩:=hWc
       rcases fGt (RZ_R [] 0) (R2_ [] 0) hl1 (ns_bi hSW' hbi1 (hk1▸lw)) with
        hlR|⟨k1,d2,x2,y2,S2',hk0,hx2,hy2,hgt2,b2,hl2⟩
       . exact hlR
       . exact absurd ⟨op d2 x2 y2,hgt2,S',S1,k0,hWg,k1,d2,x2,y2,S2',hk0,hx2,hy2,rfl,b2,hl2⟩ hP2
      let P2n:ℕ→Prop:=λ g2=>
       ∃S' S1 k0,Wg S' S1 k0∧Live (RZ [] 0) (mz 0) (tz 0) k0 t S1 ∧
        ∃r,1≤r∧BS.HR (RZ [] 0) (mz 0) (tz 0) k0 t S1 r ∧
         ¬ BS.HR (RZ [] 0) (mz 0) (tz 0) k0 t S1 (r+1) ∧
         ∃k1 d2 x2 y2 S2',k0=k1+1∧op d2 x2 y2=g2 ∧
          Bi (RZ [] 0) d2 x2 y2 S1 S2'∧BS.HR (RZ [] 0) (mz 0) (tz 0) k1 t S2' (r-1)
      have hBP:∀{S' S1:Finset ℕ} {k0 k1:ℕ} {d2:Bool} {x2 y2:ℕ} {S2':Finset ℕ},
       Wg S' S1 k0→Live (RZ [] 0) (mz 0) (tz 0) k0 t S1 -> k0=k1+1 →
       Bi (RZ [] 0) d2 x2 y2 S1 S2'→Live (RZ [] 0) (mz 0) (tz 0) k1 t S2'→∃g2,P2n g2:=by
       intro S' S1 k0 k1 d2 x2 y2 S2' hWg l1 hk0 b2 hl2R
       have h1:BS.HR (RZ [] 0) (mz 0) (tz 0) k0 t S1 1:=hk0▸.succ b2 (.zero hl2R)
       have aux:∀n,BS.HR (RZ [] 0) (mz 0) (tz 0) k0 t S1 (k0-n) →
        ∃r,1≤r∧BS.HR (RZ [] 0) (mz 0) (tz 0) k0 t S1 r∧¬ BS.HR (RZ [] 0) (mz 0) (tz 0) k0 t S1 (r+1):=by
        intro n;induction n with
        | zero=>intro h;exact ⟨k0,by omega,by simpa using h,λ h'=>by have:=h'.le;omega⟩
        | succ n ih=>
         intro h
         by_cases hn:BS.HR (RZ [] 0) (mz 0) (tz 0) k0 t S1 (k0-n)
         . exact ih hn
         . by_cases hkn:k0-(n+1)+1=k0-n
           . have hge:1≤k0-(n+1):=by
              by_contra hc;have h0:k0-(n+1)=0:=by omega
              have h1':k0-n=1:=by omega
              exact hn (by rw [h1'];exact h1)
             exact ⟨k0-(n+1),hge,h,by rwa [hkn]⟩
           . exact ih (by have heq:k0-(n+1)=k0-n:=(by omega);rw [← heq];exact h)
       obtain ⟨r,hr1,hrun,hmax⟩:=aux k1 (by have e:k0-k1=1:=(by omega);rw [e];exact h1)
       cases hrun with
       | zero _=>omega
       | @succ k1' _ r' d' a' b' _ S2'' hbi' hrun'=>
        exact ⟨op d' a' b',S',S1,k1'+1,hWg,l1,r'+1,by omega,.succ hbi' hrun',hmax,k1',d',a',b',S2'',rfl,rfl,hbi',by simpa using hrun'⟩
      by_cases hP2n:∃g2,P2n g2
      . set g2n:=find hP2n
        obtain ⟨S',S1,k0,hWg,l1,r,hr1,hrun,hmax,k1,d2,x2,y2,S2',hk0,hg2,b2,hrun2⟩:=find_spec hP2n
        have hgo:iOM (stS syms gs) g2n=true:=by
         simp only [iOM,all_eq_true,decide_eq_true_eq];intro pq hpq
         have hpq':=hpq;simp only [stS,mem_filter] at hpq'
         have hok:=all_eq_true.1 hSyk pq hpq'.1;have oR:=all_eq_true.1 hSR pq hpq'.1
         obtain ⟨hpL,_,_,_,_,_,_⟩:=sOs hok
         have hWg':=hWs hWg pq hpq
         obtain ⟨hSW',_,_,_,_,_,_,_,_,_,hbi1,_⟩:=hWg
         have d1_:=bd_bi (λ x hx=>hWb x (hSW' hx)) hbi1
         have hmax':¬ BS.HR (RZ [] 0) (mz 0) (tz 0) k0 t (S1.image (mB pq.1)) (r+1):=λ h'=>by
          have hback:=h'.mapBits_R_ok oR hok (bIm hok d1_)
          rw [iMI hok d1_] at hback;exact hmax hback
         exact find_min' hP2n ⟨S'.image (mB pq.1),S1.image (mB pq.1),k0,hWg',l1.mapBits_R_ok hok oR d1_,
          r,hr1,hrun.mapBits_R_ok hok oR d1_,hmax',
          k1,d2,mB pq.1 x2,mB pq.1 y2,S2'.image (mB pq.1),hk0,by rw [← mBo hpL,hg2],
          bMb hok oR (Or.inr rfl) d1_ b2,hrun2.mapBits_R_ok hok oR (bd_bi d1_ b2)⟩
        have hWc:=hWg
        obtain ⟨hSW',hl',d1,a1,b1,hk1,ha1,hb1,hp1,hg1,hbi1,hl1⟩:=hWc
        have hHn_bit:hb (if d2 then shiftRight hn MM else hn) (add x2 y2)=true:=by
         have hhor:RZ [] 0 x2=0∨RZ [] 0 y2=0:=by
          obtain ⟨_,_,_,_,hal2⟩:=b2;by_contra hc;push Not at hc;exact RZ_R [] 0 d2 x2 y2 hc.1 hc.2 hal2
         have hx2_in:=hbi1.sub.2.2 b2.sub.1;have hy2_in:=hbi1.sub.2.2 b2.sub.2.1
         simp only [mem_insert] at hx2_in hy2_in
         have chc:∀c∈rawW,op d2 gs c=g2n -> hb (if d2 then shiftRight hn MM else hn) (gs+c)=true:=by
          intro c hc heqc;have hc2:=hHn c hc;simp only [and_eq_true,or_eq_true,not_eq_true'] at hc2
          cases d2 with
          | false=>rcases hc2.1 with hf|hb;(have hm':iOM (stS syms gs) (gs&&&c)=true:=by change iOM _ (op false gs c)=true;rw [heqc];exact hgo);(rw [hm'] at hf;simp at hf);exact hb
          | true=>rcases hc2.2 with hf|hb;(have hm':iOM (stS syms gs) (gs|||c)=true:=by change iOM _ (op true gs c)=true;rw [heqc];exact hgo);(rw [hm'] at hf;simp at hf);exact hb
         rcases hx2_in with rfl|hx2S
         . rcases hy2_in with hy2g|hy2S
           . exact absurd hy2g.symm b2.1
           . rw [hg1];exact chc y2 (hWr y2 (hSW' hy2S)) (by rw [← hg1];exact hg2)
         . rcases hy2_in with rfl|hy2S
           . change hb (if d2 then shiftRight hn MM else hn) (x2+op d1 a1 b1)=true
             rw [Nat.add_comm,hg1];exact chc x2 (hWr x2 (hSW' hx2S)) (by rw [opC,← hg1];exact hg2)
           . rcases hhor with h0|h0;exact absurd h0 (by simp [RZ,hSW' hx2S]);exact absurd h0 (by simp [RZ,hSW' hy2S])
        have hns1:NSh (mz 0) (tz 0) k0 t (C (mz 0) (S1:Set ℕ)):=
         (ns_bi hSW' hbi1 (hk1▸lw)).mono (Cm_ subset_union_right)
        have hns2:NSh (mz 0) (tz 0) k1 t (C (mz 0) (S2':Set ℕ)):=(b2.min hrun2.live (hk0▸hns1)).2
        have hg2S1:op d2 x2 y2∉S1:=λ h=>b2.fresh hrun2.live (hk0▸hns1) (sC _ _ (by simpa using h))
        have hmax2:¬ BS.HR (RZ [] 0) (mz 0) (tz 0) k1 t S2' ((r-1)+1):=λ h'=>by
         have er:(r-1)+1=r:=by omega
         rw [er] at h';exact hmax (hk0▸.succ b2 h')
        have hpor2:BS.RP (RZ [] 0) (mz 0) (tz 0) (op d2 x2 y2) k1 t S2':=by
         refine BS.h2rP (r-1) k1 t (op d2 x2 y2) S2' hrun2 hmax2 hns2 (Or.inr ?_)
         intro d3 a c S3 ha hc hk1' hr2' hbi3 hrun3
         obtain ⟨S1',hbi3',hbi2'⟩:=BS.swB b2 hbi3 hg2S1 ha hc
         have hrun1':BS.HR (RZ [] 0) (mz 0) (tz 0) k1 t S1' (r-1):=by
          have e1:k1=(k1-1)+1:=by omega
          have e2:r-1=(r-1-1)+1:=by omega
          rw [e1,e2];exact .succ hbi2' hrun3
         have hle:g2n≤op d3 a c:=find_min' hP2n ⟨S',S1,k0,hWg,l1,r,hr1,hrun,hmax,k1,d3,a,c,S1',hk0,rfl,hbi3',hrun1'⟩
         have hne:op d2 x2 y2≠op d3 a c:=by
          intro eq
          have hmem1:op d2 x2 y2∈S2':=by obtain ⟨_,U,_,e2,_⟩:=b2;rw [e2];simp
          have e1:k1=(k1-1)+1:=by omega
          have hfr3:op d3 a c∉S2':=λ h=>hbi3.fresh hrun3.live (e1▸hns2) (sC _ _ (by simpa using h))
          exact hfr3 (eq▸hmem1)
         omega
        obtain ⟨p,hpM,hpb⟩:=hM0 hSW' hg1 hbi1
        refine ⟨S',hSW',hl',Or.inr ⟨k0,d1,a1,b1,S1,p,hpM,hk1,ha1,hb1,hp1,hbi1,by rwa [hg1],hpb,?_⟩⟩
        intro _ _ _ hEq;rw [hg1,hfS2] at hEq;cases hEq
        exact Or.inl ⟨l1,λ _=>Or.inl ⟨k1,d2,x2,y2,S2',hk0,b2,hpor2,hHn_bit⟩⟩
      . by_cases hHas2:∃S' S1 k0,Wg S' S1 k0∧2≤S1.card
        . let P2u:ℕ→Prop:=λ a=>∃S' S1 k0,Wg S' S1 k0∧Live (RZ [] 0) (mz 0) (tz 0) k0 t S1∧HasUn k0 t S1 a
          have hP2u:∃a,P2u a:=by
           obtain ⟨S',S1,k0,hWg,hS1_ge2⟩:=hHas2
           have l1:=hWl hWg;have hWc:=hWg;obtain ⟨hSW',_,_,_,_,hk1,_,_,_,_,hbi1,_⟩:=hWc
           have hmS1:NSh (mz 0) (tz 0) k0 t (C (mz 0) (S1:Set ℕ)):=
            (ns_bi hSW' hbi1 (hk1▸lw)).mono (Cm_ subset_union_right)
           rcases fMv k0 t S1 ⟨l1,hmS1⟩ hS1_ge2 with
            ⟨k1,d2,x2,y2,S2',hk0,b2,hl2R⟩|⟨k1,t0,a,d2,c,S2',S3',hk0,ht0,hu,b2,hl2R⟩ |
            ⟨k1,t0,a,a',d2,S2',S3',S4',hk0,ht0,hu,hne,hu',b2,hl2R⟩
           . exact absurd (hBP hWg l1 hk0 b2 hl2R) hP2n
           . exact ⟨a,S',S1,k0,hWg,l1,Or.inl ⟨k1,t0,d2,c,S2',S3',hk0,ht0,hu,b2,hl2R⟩⟩
           . exact ⟨a,S',S1,k0,hWg,l1,Or.inr ⟨k1,t0,a',d2,S2',S3',S4',hk0,ht0,hu,hne,hu',b2,hl2R⟩⟩
          set as_:=find hP2u
          obtain ⟨S',S1,k0,hWg,l1,hUn⟩:=find_spec hP2u
          have hao:iOM (stS syms gs) as_=true:=by
           simp only [iOM,all_eq_true,decide_eq_true_eq];intro pq hpq
           have hpq':=hpq;simp only [stS,mem_filter] at hpq'
           have hok:=all_eq_true.1 hSyk pq hpq'.1;have oR:=all_eq_true.1 hSR pq hpq'.1
           have hWg':=hWs hWg pq hpq;obtain ⟨hSW',_,_,_,_,_,_,_,_,_,hbi1,_⟩:=hWg
           have d1_:=bd_bi (λ x hx=>hWb x (hSW' hx)) hbi1
           exact find_min' hP2u ⟨S'.image (mB pq.1),S1.image (mB pq.1),k0,hWg',
            l1.mapBits_R_ok hok oR d1_,hUm hok oR d1_ hUn⟩
          have hWc:=hWg;obtain ⟨hSW',hl',d1,a1,b1,hk1,ha1,hb1,hp1,hg1,hbi1,hl1⟩:=hWc
          have hNa:hb nn as_=true:=by
           have hin:=hbi1.sub.2.2 (hU0 hUn);simp only [mem_insert] at hin
           rcases hin with haeq|haS
           . have haeq':as_=op d1 a1 b1:=haeq;rw [haeq',hg1];exact hNg1
           . have hc:=hNn as_ (hWr as_ (hSW' haS));simp only [or_eq_true,not_eq_true'] at hc
             rcases hc with hf|hbit;(rw [hao] at hf;simp at hf);exact hbit
          have hnoBi:∀k1 d2 x2 y2 S2',k0=k1+1→Bi (RZ [] 0) d2 x2 y2 S1 S2'→Live (RZ [] 0) (mz 0) (tz 0) k1 t S2'→False:=
           λ k1 d2 x2 y2 S2' hk0 b2 hl2R=>hP2n (hBP hWg l1 hk0 b2 hl2R)
          obtain ⟨p,hpM,hpb⟩:=hM0 hSW' hg1 hbi1
          refine ⟨S',hSW',hl',Or.inr ⟨k0,d1,a1,b1,S1,p,hpM,hk1,ha1,hb1,hp1,hbi1,by rwa [hg1],hpb,?_⟩⟩
          intro _ _ _ hEq;rw [hg1,hfS2] at hEq;cases hEq
          exact Or.inl ⟨l1,hU2 hnoBi hUn hNa⟩
        . obtain ⟨S',S1,k0,hWg⟩:=hWg0
          have l1:=hWl hWg;have hWc:=hWg;obtain ⟨hSW',hl',d1,a1,b1,hk1,ha1,hb1,hp1,hg1,hbi1,hl1⟩:=hWc
          obtain ⟨p,hpM,hpb⟩:=hM0 hSW' hg1 hbi1
          refine ⟨S',hSW',hl',Or.inr ⟨k0,d1,a1,b1,S1,p,hpM,hk1,ha1,hb1,hp1,hbi1,by rwa [hg1],hpb,?_⟩⟩
          intro _ _ _ hEq;rw [hg1,hfS2] at hEq;cases hEq
          exact Or.inl ⟨l1,λ h2=>absurd ⟨S',S1,k0,hWg,h2⟩ hHas2⟩
 . have hnb:∀{S':Finset ℕ},(S':Set ℕ)⊆WZ [] 0 →
    ∀k0 d a b S1,k=k0+1→Bi (RZ [] 0) d a b S' S1→Live (RZ [] 0) (mz 0) (tz 0) k0 t S1→False:=by
    intro S' hSW' _ d a b _ _ hbi _;have haS:=hbi.sub.1;have hbS:=hbi.sub.2.1;obtain ⟨_,_,_,_,hal⟩:=hbi
    exact RZ_R [] 0 d a b (by simp [RZ,hSW' haS]) (by simp [RZ,hSW' hbS]) hal
   have hlR_of_S:Live (RZ [] 0) (mz 0) (tz 0) k t S:=by
    have hmW:=ns_S hSW lw
    rcases fGt (RZ_R [] 0) (R2_ [] 0) (hl.toGt0 (hmW.mono (Cm_ subset_union_right))) hmW with
     hlR|⟨k0,d,a,b,S1,hk,ha,hb',hpos,hbi,hl1⟩
    . exact hlR
    . exact absurd ⟨op d a b,S,hSW,hl,k0,d,a,b,S1,hk,ha,hb',hpos,rfl,hbi,hl1⟩ hP
   by_cases hHas2:∃S':Finset ℕ,(S':Set ℕ)⊆WZ [] 0∧Live (RZ [] 0) (mz 0) (tz 0) k t S'∧2≤S'.card
   . let P0u:ℕ→Prop:=λ a=>∃S':Finset ℕ,(S':Set ℕ)⊆WZ [] 0∧Live (RZ [] 0) (mz 0) (tz 0) k t S'∧HasUn k t S' a
     have hP0u:∃a,P0u a:=by
      obtain ⟨S0,hSW0,hlR0,h20⟩:=hHas2
      rcases fMv k t S0 ⟨hlR0,lw.mono (Cm_ hSW0)⟩ h20 with
       ⟨k0,d,a,b,S1,hk,hbi,hl1⟩|⟨k1,t0,a,d2,c,S2',S3',hk,ht0,hu,hbi,hl1⟩ |
       ⟨k1,t0,a,a',d2,S2',S3',S4',hk,ht0,hu,hne,hu',hbi,hl1⟩
      . exact absurd (hnb hSW0 k0 d a b S1 hk hbi hl1) (by trivial)
      . exact ⟨a,S0,hSW0,hlR0,Or.inl ⟨k1,t0,d2,c,S2',S3',hk,ht0,hu,hbi,hl1⟩⟩
      . exact ⟨a,S0,hSW0,hlR0,Or.inr ⟨k1,t0,a',d2,S2',S3',S4',hk,ht0,hu,hne,hu',hbi,hl1⟩⟩
     set a0:=find hP0u
     obtain ⟨S',hSW',hlR,hUn0⟩:=find_spec hP0u
     have ha0_orb:iOM syms a0=true:=by
      simp only [iOM,all_eq_true,decide_eq_true_eq];intro pq hpq
      have hok:=all_eq_true.1 hSyk pq hpq;have oR:=all_eq_true.1 hSR pq hpq
      have hbs:∀x∈S',x&&&mz 0=x:=λ x hx=>hWb x (hSW' hx)
      exact find_min' hP0u ⟨S'.image (mB pq.1),sw_img hok hSW',hlR.mapBits_R_ok hok oR hbs,hUm hok oR hbs hUn0⟩
     simp only [nMO,all_eq_true,or_eq_true,not_eq_true'] at hN0
     have hNa0:hb N0 a0=true:=by
      rcases hN0 a0 (hWr a0 (hSW' (hU0 hUn0))) with hf|hbit;(rw [ha0_orb] at hf;simp at hf);exact hbit
     exact ⟨S',hSW',(hlR.toGt (thr:=0) (RZ_R [] 0)).toZ0,Or.inl ⟨hlR,hU2 (hnb hSW') hUn0 hNa0,p0,hp0M,hp01⟩⟩
   . exact ⟨S,hSW,hl,Or.inl ⟨hlR_of_S,λ h2=>absurd ⟨S,hSW,hlR_of_S,h2⟩ hHas2,p0,hp0M,hp01⟩⟩
lemma rSym2 {syms:List (List ℕ×List ℕ)} {H N0:ℕ} {S2:List (ℕ×ℕ×ℕ×ℕ)}
 {Q:List (ℕ×ℕ)} {L k t:ℕ} {S:Finset ℕ}
 (hp:pOk 0 Q=true) (hL:L≤15) (hk:k < L)
 (hI:∀e∈Q,∀q u,u≤t -> q < e.2+u→¬ Stp (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1)))
 (hSW:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) k t S)
 (lower:∀j < k,¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0)))
 (hSyk:syms.all (λ pq=>symOk pq.1 pq.2)=true)
 (hSykRev:syms.all (λ pq=>symOk pq.2 pq.1)=true)
 (hH:hSO syms H=true) (hN0:nMO syms N0=true) (hS2:s2Ok syms S2=true)
 (M:List (ℕ×ℕ)) (hMs:mFM H M=true)
 (hchk:∀p∈M,BS.chkS2 S2 N0 [] Q 0 (L-1) t p.1 p.2=false):False:=by
 obtain ⟨S',hSW',hl',hchoice⟩:=sCh2 hSyk hSykRev hH hN0 hS2 hMs hSW hl (NSh.of_sol lower)
 exact BS.rMS2d hp hL hk hI hSW' hl' (NSh.of_sol lower) M hchk hchoice
abbrev Rn:=ℕ→ℕ→ℕ→List W→Bool
def keyW (w:W):((ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ))×(ℕ×ℕ×ℕ):=(((w.s,w.a,w.b),(w.c,w.r,w.p)),(w.q,w.sp0,w.spN))
def fromW (p:((ℕ×ℕ×ℕ)×(ℕ×ℕ×ℕ))×(ℕ×ℕ×ℕ)):W:=⟨p.1.1.1,p.1.1.2.1,p.1.1.2.2,p.1.2.1,p.1.2.2.1,p.1.2.2.2,p.2.1,p.2.2.1,p.2.2.2⟩
lemma mapKey (v:List W):(v.map keyW).map fromW=v:=by
 induction v with
 | nil=>rfl
 | cons w t ih=>
  cases w
  simp only [map_cons,ih]<;>rfl
def cA (F:Rn) (K T Z:ℕ) (V:List W):Rn:=λ k t z v=>
 if k=K∧t=T∧z=Z∧v.map keyW=V.map keyW then false else F k t z v
lemma cAe {F:Rn} {K T Z:ℕ} {V:List W} (h:F K T Z V=false):cA F K T Z V=F:=by
 funext k t z v
 unfold cA
 split
 . next eqn=>
    obtain ⟨rfl,rfl,rfl,hv⟩:=eqn
    have eqv:=congrArg (List.map fromW) hv
    rw [mapKey,mapKey] at eqv
    subst v
    exact h.symm
 . rfl
def cg0:ℕ:=(rawP.getD 3 0&&&mz 0)|||(rawP.getD 4 0&&&mz 0)
def cg1:ℕ:=(rawP.getD 0 0&&&mz 0)&&&(rawP.getD 1 0&&&mz 0)
def cg2:ℕ:=(rawP.getD 4 0&&&mz 0)&&&(rawP.getD 5 0&&&mz 0)
def cg3:ℕ:=(rawP.getD 2 0&&&mz 0)&&&(rawP.getD 3 0&&&mz 0)
def cg4:ℕ:=(rawP.getD 2 0&&&mz 0)|||(rawP.getD 4 0&&&mz 0)
def cg5:ℕ:=(rawP.getD 0 0&&&mz 0)|||(rawP.getD 4 0&&&mz 0)
def cg6:ℕ:=(rawP.getD 2 0&&&mz 0)&&&(rawP.getD 5 0&&&mz 0)
def cg7:ℕ:=(rawP.getD 2 0&&&mz 0)|||(rawP.getD 3 0&&&mz 0)
def cg8:ℕ:=(rawP.getD 0 0&&&mz 0)&&&(rawP.getD 4 0&&&mz 0)
def cg9:ℕ:=(rawP.getD 1 0&&&mz 0)&&&(rawP.getD 4 0&&&mz 0)
def cg10:ℕ:=(rawP.getD 1 0&&&mz 0)&&&(rawP.getD 2 0&&&mz 0)
def cg11:ℕ:=(rawP.getD 0 0&&&mz 0)|||(rawP.getD 2 0&&&mz 0)
def cg12:ℕ:=(rawP.getD 0 0&&&mz 0)|||(rawP.getD 1 0&&&mz 0)
def cg13:ℕ:=(rawP.getD 3 0&&&mz 0)&&&(rawP.getD 4 0&&&mz 0)
def cg14:ℕ:=(rawP.getD 0 0&&&mz 0)&&&(rawP.getD 3 0&&&mz 0)
def cg15:ℕ:=(rawP.getD 1 0&&&mz 0)&&&(rawP.getD 3 0&&&mz 0)
def cg16:ℕ:=(rawP.getD 0 0&&&mz 0)|||(rawP.getD 3 0&&&mz 0)
def cg17:ℕ:=(rawP.getD 0 0&&&mz 0)&&&(rawP.getD 2 0&&&mz 0)
def cg18:ℕ:=(rawP.getD 0 0&&&mz 0)&&&cg7
def cg19:ℕ:=(rawP.getD 1 0&&&mz 0)&&&cg7
def cg20:ℕ:=(rawP.getD 1 0&&&mz 0)|||(rawP.getD 2 0&&&mz 0)
def cg21:ℕ:=(rawP.getD 1 0&&&mz 0)&&&cg11
def cg22:ℕ:=(rawP.getD 1 0&&&mz 0)|||(rawP.getD 3 0&&&mz 0)
def cg23:ℕ:=(rawP.getD 3 0&&&mz 0)|||cg6
def cg24:ℕ:=0x1ffedbffbffedffefffbffd5b00020007ffc6c387000ffd5fcaefe576edaff35fe5463f5d2fcabf317e7afcabf2a0000000000000000fe46df91fe46fe47f91fc8acbc917a23f88221833e47c8afff77ffbb76d7ffefff831fff800000003fff0000000ffffffff33333333
def cg25:ℕ:=0xc00000001ffefff8000007ffa000000001b8000000009a0a0d00045818803102086c401a006880d101a60680000000000000000022261089822092264890440021894212084205402224440fff70000000c0000000005fff8000000000007ffc0000f000f000f000f00
def cg26:ℕ:=0x1ffec0000000dffe0000000037ffa00000000d8000000015920889000c90908121064a4c009202498492092424800000000000000000a08410210084a0840214100122204442010048102084108fff000000700000000038000000001fff800000000005500550055005500
def cg27:ℕ:=0x1ffed8003ffedffefff80011b7ffa0007ffc6db87000ffd5baaedd572cd8bbb573566aedd2baaaeb95d7abaeaeaa0000000000000000eae652b9aae6bae6eb955c89abb95672d9c26dd32ae55cafff70003876c7ffe0003b5fff80001fffbfff7ffc000ff33ff33ff33ff33
def cg28:ℕ:=0x1ffe18000000c0000003ffd030000fff00000c03000000150500c2840a8286410885421204850215442a0850215000000000000000009080882040846081020c10011220244101004810108210800007ff80700000000038000000001fff800000000005050505050505050
def cg29:ℕ:=0x3ffe0000fff80001800000000000603807fe00002846142220482908522000a0e02830a0214142830a040000000000000000072205c8972017225c80e42405c90a902a4b05400720e4000070000300c0000fff805fff87ffc00000007ffc0000a0a0a0a0a0a0a0a
def cg30:ℕ:=0x1ffed8003ffec000fffbffd1b0002fff7ffc6c3b7000ffd5adaed6d72acaaf755ad562b7d6adaab7556faadaab7a0000000000000000dad2cab4ead66ad3ab4f5a899ab53769dda2699b9ad35aa00077ffb87617ffe0003b1fffb0001fffbfff0001ffff3f3f3f3f3f3f3f3
def cg31:ℕ:=0x1ffed8003ffec000fff80011b00020007ffc6c3877feffd5a8eed47728c8ab3d527462a5f2a8baa33547ea8baa2e00000000000000004f7247dcbf721f72fdc3eeac8ddd1bb8feeb25cb8f71ee200070003b06d7ffefff835fffb7ffc0003fff7ffdfffbbbbbbbbbbbbbbbb
def cg32:ℕ:=(rawP.getD 4 0&&&mz 0)&&&cg1
def kw0 (s a b r:Nat):W:=mkWC (lz 0) s a b (lor a b) r
def J0:=0xad6b59d6b3ad6739ceb59d6b59d675ad675ad6b39ca539ce73a56b39ce73a4e54a4e70
def J1:=0xaceb3a5294ad2959d6b5a56b3ad295aceb59d294a4e54ad6b3a4eb39ce73a56949ce31
def J2:=0xaceb39d293ad2b49d2b5ad6b39d2b5ace759d295ad253a5293aceb39ce73b4e749ce32
def J3:=0xad2b4a4e74aceb39ceb5ad6b4a4eb5ad295a4e75ad2749ce73a52b39ce73b525494e52
def J4:=0xa4e93a4e959ce739d694a5293a52b3aceb39d293ad2559d6b3b4eb194e33b56949ce32
def J5:=0x2100000080000000100000000000000108000000000000000000000000000100000
def J6:=0x8001000000000000000080000002000000000010000000000000000040000000
def J7:=0x9ce739ce719d273a4a73a52959ce539ce339d2949ca73a4e74a56729c672a4e72a4a71
def J8:=0x9ce7494e929ce5294a749ce9495273a5253aceb294e7394a94a4e7194a31a4e74a4e71
def J9:=0x9ce939d273a529494ab4a56739d2959ce749d274a4633a5252a4e739ce73a4e739c631
def J10:=0x9ce949ce71a4e739ce75a52b49ce539ce35a4e749ce53a4e93a52929c672a4e7494e51
def J11:=0x9ce9594e71a527294a75a52b594e539ce35ad2b49ce7294a52956929c672a4a34a4e71
def J12:=0xa4e9394e939ce52952949d29395293ace739d292a4e3395292a4eb194e33a4e749ce31
def J13:=0xa52739ce739ce949ceb3a56949ce95a52739ce74a4a53a5273a52939ce73a4e7294a51
def J14:=0xa52758d2919ce529ca95a4eb58d274a5235aceb494e719ca739d6719ca71a4654a4e71
def J15:=0xa5275952919ce52a4a959ceb59d254a5255aceb394a52a4a94956719ca7194e74a4e70
def J16:=0xaceb395292ad274952b59d6b39d275ace759d2939ca32a529294eb39ce7394e749ce30
def J17:=0xad2b494e72ace9294ab5a56b494e95ad255a4e74a4e5294a52952b39ce73a4a3494e51
def J18:=0xa52739ce739ce7394ab39d6949ce75a52739ce739c6339ce52a52939ce73a4e5294a50
def J19:=0x9ca72a4e539ca539ce94a4e73ace749ca9494a5494654ace73a4e719ca71a56939c631
def J20:=0x9ce9295252a529494eb4a56739d2959ce7495254a4652a52729ce739ce73a4e739c631
def J21:=0x9ce929d253a52759ceb49d673ad2759ceb4952539c633ad67394e739ce73956939c630
def J22:=0xa4a7394e729ca5394e95a4eb39ce74a4a759ca9494e52a4e929ce719ca71a4e749ce31
def J23:=0xa4e719d2739d2938ceb3a5693a5295a4e938d274a4a539ce7194e939ce73a52529ca31
def J24:=0x9ca729ce529ca729ca94ace739ce949ca5494a559ca53a4a53ace719ca71b4e739c632
def J25:=0x9ce9295252a52949cab4a56739d2959ce7495254a4a32a52539ce739ce73a4e739c631
def J26:=0xa4a738ce719ca7294a95aceb38ce94a4a359ca959d2519ca72a4e719ca71b46549ce32
def J27:=0xaceb39ce73aceb39ceb5ad6b39ceb5ace759ce75ad2539ce73a4eb39ce73b4e5494e32
def J28:=0xa52529ca5394ab49ceb2ad6949cab5a527294a55ace73a5273ad2939ce73b4e718ca52
def J29:=0xa5252a4a5494a95a52b2a5694aca95a52b294a54a4a54ad694a52939ce73a56918ca51
def J30:=0xa5273a4e749ce95a52b3a5694ace95a52b39ce74a4a54ad694a52939ce73a569294a51
def J31:=0x94a32a46548c67394a72a4e73a4a939ce919c6739ce759ce94b4a5194a31b569294a52
def J32:=0xad2b49ce73ace75a56b59d6b4ace75ad2b5a4e739ca53ad6b4ad2b39ce73ad69494e50
def J33:=0xad2b49ce73ace939ceb5a56b4a4e95ad295a4e74a4e539ce739d2b39ce73a525494e51
def J34:=0x9ce73a4a339c6719c694ace74a4a949ce749c6359ca749c633a52719ca71b525394652
def J35:=0xa527294e529ce739cab39d694a4e75a529394e539ca329ce539d2939ce73ad25294a50
def J36:=0x9ce73ace759ceb59ceb3ad673aceb59ceb39ce75aca55ad673b4e739ce73b569294632
def J37:=0x9ce52a4e7594e739d292a5273a52b3a4eb295273ace559d693b4e9194e33b56929ca32
def J38:=0xa52759d2939ce73a4e95aceb59d294a5275aceb59d293a4e94ad6719ca71b4e74a4e72
def J39:=0xa5275a52939ce73ace95a4eb5ad274a5295aceb49ce74aceb5a56719ca71a5694a4e71
def J40:=0x9ce739d2b4a5274a56739ce739d694ad6b4ad6b3a4e74a56b5a52b28ce53a5694a4e71
def J41:=0x9d293ace75a4eb5a4eb4ad674aceb59d2b49ce75aca75ad674b52739ce73b569394652
def J42:=0x9d694a5674a56b39ceb4ad675a56b59d694a5675aca949ce73a56739ce73b5253a4672
def J43:=0xa5673a56949d695ad2b3a5695ad695a56b39d694a4a74ad695a56939ce73a5692a4a71
def J44:=0xaceb3a5294ad2b39ceb5ad6b3a52b5ace959d295ad2549ce73a4eb39ce73b52549ce32
def J45:=0xad2b49ce73aceb49d2b5ad6b49ceb5ad275a4e75ad273a5293ad2b39ce73b4e7494e52
def J46:=0xad2b4a4e74ace95a56b5a56b4ace95ad2b5a4e74a4e54ad6b4a52b39ce73a569494e51
def J47:=0xad6b59d6b3ad6939ceb5a56b5a5695ad695ad6b4a4e739ce73a56b39ce73a5254a4e71
def J48:=0x9ce5484e7094a319c6749ca9484e539ce14a4a938ca509c6738d250946508c2539ca50
def J49:=0x94a52a4a5494a9494a92a5252a4a9494a9294a54a4634a5252aca5294a52ad2718c211
def J50:=0x94a538ca7194a318c65394a738ce529ce32a4a918ca528c6739ca508c6109ca539ca50
def J51:=0x94a7294e529ce738c6939d25294e7494a5394e539c2129ce319ca5294a529ca5294210
def J52:=0x9ce5294a5294a7394a929d27394a749ce5294a539c6329ce529ce7294a529ca518c630
def J53:=0xa4a9294e72a4e9394e94a529294e94a4a5494e74a4e329ce72a4a9294a52aca5394a11
def J54:=0xa4a929ce73a4e74952949d292a4e74a4a9494e739ca33a52929ca9294a529d27394a10
def J55:=0xa4e939ca53a4a9294a94a52939ca94a4e749ca54a4e5394a529ce9294a52ace338ca31
def J56:=0x94a73a4a529ca739ce54a4e93a4a5294a549ca549ce54a4e93ace7194251ad2738ca31
def J57:=0x9ce5494e7294a529ca74a4a9494e739ce54a4a9494e729ca73a525094650aca539ca51
def J58:=0x9ce549ce7294a52a4a749ca94a4e539ce74a4a9394a53a4a949d250946509d2739ca50
def J59:=0x9425194a318c6318c6528c67194e528c65394a318c6329421194a3194a518ca3184211
def Q0:=0xb010d48058486a00
def Q1:=0x8000000000800000000
def Q2:=0x100040000000
def Q3:=0x400000004000
def Q4:=0x8000040000000000
def Q5:=0x800000080000
def Q6:=0x10000000400200
def Q7:=0x2000000008000800
def Q8:=0x9010400000002200
def Q9:=0x840040404000
def Q10:=0x2000108018080800
def K33:W:=kw0 (rawP.getD 5 0&&&mz 0) 0x400084210800000000000010000100001000000800000401000200000000000 0x842108000000000002108421080000000000000000000000000000080000000000000 0x3
def K34:W:=kw0 cg0 0x40000000000000000000000000000000000020000000000000000 0x842100421080000002100000004210842108000000000000000000004000000100000 0x0
def K35:W:=kw0 (rawP.getD 4 0&&&mz 0) 0x2000000084210040000400000000000000400080000040000021000010000000000 0x840000421000000002000000004210842000000000000000000000004000000000000 0x3
def K36:W:=kw0 (rawP.getD 3 0&&&mz 0) 0x800000020000000040000020000000800000020004000002000020000000000000400 J5 0x3
def K37:W:=kw0 (rawP.getD 2 0&&&mz 0) 0x40100000000000800000001000000040008000000200000100400000000000000020 0x420004000000000000004000000000420000000000000000000000000008000 0x3
def K38:W:=kw0 (rawP.getD 1 0&&&mz 0) Q1 0x8001000200000008000000200000000001084210000000000000000000000001 0x3
def K39:W:=kw0 (rawP.getD 0 0&&&mz 0) J6 0x10840000000000000000000000000000842108000000000002000000 0x3
def K40:W:=kw0 cg1 0x8001000000000000000080000002000000000010000008000000000840000000 0x0 0x0
def K41:W:=kw0 cg2 0x2000400084210840000400000010000100401080000840000421000210000000000 0x840000000000000002000000000000000000000000000000000000000000000000000 0x0
def K42:W:=kw0 cg3 0x840100020000000840000021000000840008020004200002100420000000000000420 0x0 0x0
def K43:W:=kw0 cg4 0x0 0x840000421004000002000000004210842000420000000000000000004000000008000 0x0
def K44:W:=kw0 cg5 0x0 0x840000421000010842000000004210842000000000000842108000004000002000000 0x0
def K45:W:=kw0 cg6 0x40100400084210800000001000010040108001000200800100401000200000000020 0x0 0x0
def K46:W:=kw0 cg7 0x0 0x2100420084000000100000004000000108420000000000000000000000000108000 0x0
def K47:W:=kw0 cg8 0x2008001084210040000400080000002000400080010040000021000010040000000 0x0 0x0
def K48:W:=kw0 cg9 0x2000000084210040000400000000000000400080000040008021000010800000000 0x1000000000000000000200000000000000000000000000000000000000000 0x0
def K49:W:=kw0 cg10 0x40100000000000800000001000000040008000000200000108400000000800000020 0x0 0x0
def K50:W:=kw0 cg11 0x0 0x420004010840000000004000000000420000000842108000000000002008000 0x0
def K51:W:=kw0 cg12 0x0 0x8001000210840008000000200000000001084210842108000000000002000001 0x0
def K52:W:=kw0 cg13 0x802000020084210040000420000000800000420084000042000021000010000000400 0x0 0x0
def K53:W:=kw0 cg14 0x800008021000000040000020080000802000020004010002000020000000040000400 0x0 0x0
def K54:W:=kw0 cg15 0x800000020000000040000020000000800000020004000002008020000000800000400 0x0 0x0
def K55:W:=kw0 cg16 0x0 0x2100000080010840100000000000000108000000000842108000000000002100000 0x0
def K56:W:=kw0 cg17 0x40108001000000800000001080000042008000000210000100400000000040000020 0x0 0x0
def K57:W:=kw0 cg18 J6 0x0 0x2
def K58:W:=kw0 cg19 Q1 0x0 0x2
def K59:W:=kw0 cg20 0x0 0x8421004200000008000004200000000421084210000000000000000000008001 0x0
def K60:W:=kw0 cg21 Q1 0x0 0x2
def K61:W:=kw0 cg22 0x0 0x2108001080200000108000000200000108001084210000000000000000000100001 0x0
def K62:W:=kw0 cg23 0x0 J5 0x2
def K63:W:=kw0 cg24 0x200000000000000000000000001000000000000000000000000000000 0x842108000000000002108421080000000000000000000000008000080000800000000 0x2
def K64:W:=kw0 cg25 0x800000420004000040000020004000800000420004000002000020000000000008400 0x100000000000000000000000000000008000000000000000000000000000000000 0x2
def K65:W:=kw0 cg26 0x800000020000010840000020000000800000020004000842108020000000002000400 0x0 0x2
def K66:W:=kw0 cg27 0x4000000000000000000000000000 0x2100000080000000100000000000000108000000000000008000000000800100000 0x2
def K67:W:=kw0 cg28 0x40100000000010840000001000000040008000000200842108400000000002000020 0x0 0x2
def K68:W:=kw0 cg29 0x8421004000000000000084000002000420000010000000000000000040008000 0x800000000000000000000000000000000100000000000000000000 0x2
def K69:W:=kw0 cg30 0x200000000000000000000000000 0x420004000000000000004000000000420000000000008000000000800008000 0x2
def K70:W:=kw0 cg31 0x8001000000000000000000000000000000000010000000000000000000000000 0x10840000000000000000000000000000842108000000000802000000 0x2
def K71:W:=kw0 cg32 0x2008001084210040000400080000002000400080010040008021000010840000000 0x0 0x2
def K72:W:=kw0 (rawP.getD 5 0&&&mz 0) 0x802000000004000842108000000000000100001000010000008000004000000000000 0x8421080000000000021084210800000000000000000000000000010000000000 0x3
def K73:W:=kw0 (rawP.getD 4 0&&&mz 0) 0x800000020000000842100400004000000000000004000800000400000200000000001 0x8400004210000000020000000042108420000000000000000000000800000000 0x3
def K74:W:=kw0 cg7 0x0 0x21004200840000001000000040000001084200000000000000000000008400 0x0
def K75:W:=kw0 (rawP.getD 3 0&&&mz 0) 0x108000000200000000400000200000008000000200040000020000200000000000 0x21000000800000001000000000000001080000000000000000000000008000 0x3
def K76:W:=kw0 (rawP.getD 2 0&&&mz 0) 0x401000000000008000000010000000400080000002000001004000000000020 0x4200040000000000000040000000004200000000000000000000000400 0x3
def K77:W:=kw0 (rawP.getD 1 0&&&mz 0) 0x80000040000000 0x40000000080010002000000080000002000000000010842100000000000000000000 0x3
def K78:W:=kw0 (rawP.getD 0 0&&&mz 0) 0x80010000000000000000800000020000000000100000000000002000000 0x108400000000000000000000000000008421080000000100000 0x3
def K79:W:=kw0 cg1 0x80010000000000000000800000020000000000100000080000042000000 0x0 0x0
def symP0:List ℕ:=[0,1,2,3,8,9,10,11,4,5,6,7,12,13,14,15,32,33,34,35,40,41,42,43,36,37,38,39,44,45,46,47,16,17,18,19,24,25,26,27,20,21,22,23,28,29,30,31,48,49,50,51,56,57,58,59,52,53,54,55,60,61,62,63,78,79,80,81,86,87,85,84,82,83,88,89,90,77,64,65,66,67,72,73,71,70,68,69,74,75,76,91,92,93,95,94,96,101,102,100,99,97,98,103,104,105,106,107,108,110,109,111,116,117,115,114,112,113,118,119,120,121,163,164,168,169,171,172,170,167,165,166,173,174,175,135,194,195,138,177,178,179,183,186,187,184,185,182,180,181,188,189,190,153,192,155,197,198,158,201,200,202,162,122,123,130,131,129,124,125,128,126,127,132,133,134,176,139,140,141,148,149,147,142,145,146,143,144,150,151,152,191,154,193,136,137,196,156,157,199,160,159,161,203,204,205,206,224,225,226,210,228,229,234,235,233,232,230,231,236,237,238,239,223,207,208,209,227,211,212,217,218,216,215,213,214,219,220,221,222,240,241,242,243,244,246,245,247,248,251,252,249,250,254,253,255,257,256,258,259,262,263,260,261,265,264,266,274,275,276,270,278,279,273,267,268,269,277,271,272,280,281,282,283,334,335,286,337,288,355,354,356,357,360,362,361,363,358,359,365,366,364,302,369,368,370,371,374,376,375,377,372,373,379,378,315,339,317,342,341,343,344,347,348,349,350,345,346,352,351,330,381,382,333,284,285,336,287,338,316,340,319,318,320,321,326,327,322,323,324,325,329,328,353,290,289,291,292,297,298,293,295,294,296,301,299,300,367,304,303,305,306,311,312,307,309,308,310,314,313,380,331,332,383,385,384,386,387,390,391,388,389,392,395,396,393,394,397,399,398,400,401,404,405,402,403,406,408,407,409,413,414,412,410,411,415,417,416,418,419,422,423,420,421,425,424,426,427,428]
def syms:List (List ℕ×List ℕ):=[(symP0,symP0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sOk:syms.all (λ pq=>symOk pq.1 pq.2)=true:=by decide +kernel
lemma sRO:syms.all (λ pq=>symOk pq.2 pq.1)=true:=all_eq_true.2 λ pq hpq=>sOR (all_eq_true.1 sOk pq hpq)
def HSm:ℕ:=Q0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hSV:hSO syms HSm=true:=hSOF (sLn sOk) (by decide +kernel)
def N0S:ℕ:=0x1a0008000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n0V:nMO syms N0S=true:=nMOF (by decide +kernel)
def S2T:List (ℕ×ℕ×ℕ×ℕ):=[(0x7fe00000040002000000008002000002000100020004001000400000000000000000530054c1530153054c2a624054c0998266904488530a6000000000300d0000fff80400037ffc00000007ffdfff8888888888888888,Q0,0x2000340010001a0,0x1a0008200),(0x3ffbffe1ffefffbffc587ff8fff7ffd61bb77fe00007fc63fe3665a7df8ffe329fbe67ff1fee3fdc7ff1ffc0000000000000000fff6dffdfff6fff7ffdffeadbffd7ffbffeb6ddbbff7feafff77ffbb76d7ffefffbb5fffb7ffdfffbfff7ffdfffeeeeeeeeeeeeeeee,Q0,0x10001a0008000d,0x1a0008010),(0x1ffe00000000c000000000003000000000000c0000000015000080000880800100044200008002010402080020000000000000000000c0c0003000c620c083041801823004601180689100c018a00000000076000000003b000000001fffbfff0000000f000f000f000f000,Q0,0x10004000680021003,0x1a0008004),(0x1ffed8000000dffefffbffd037ffafff7ffc0dbb700000159f8acfc50eda9ef139c76a7f469f827fc4ff89fe27f80000000000000000faf6dabdeaf6faf7ebdf5e89bbbd777bdde26ddbbaf75eafff77ffb876d7ffe0003b5fffb0001fffbfff7ffdffffff0fff0fff0fff0,Q0,0x8400d000400068,0x1a0008080),(0x1ffedbffbffe000000000000000000000000000000000015e00cf0066000e001c000038000e0038007000e0038000000000000000000f006dc01f000c007001800003000600380000000300600afff77ffbb00000000000000000000000000000000000ffff000000000000,Q0,0xd0004000682020,0x1a0808000),(0x1ffedbffbffedffefffbffd5b7ffafff7ffd600000000015ff8effc76edaffe1ffc76bff86ffe3fe07fc0ff83fe00000000000000000ff06dfc1ff06ff07fc1fe0adbfc17f83fe0b01023f07e0afff77ffbb76d7ffefffbb5fffb7ffc00000000000000ffffffffffff0000,Q0,0x341010001a000800,0x1a0008000)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2V:s2Ok syms S2T=true:=s2OF (sLn sOk) (by decide +kernel)
lemma s1c0:∀e∈cut0,HG 1 (gR 1 e):=by simp [cut0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f1p0Ts:f1p0.all (gTs 1 cut0)=true:=by decide +kernel
lemma s1f1p0:∀e∈f1p0,HG 1 (gR 1 e):=aG f1p0Bd s1c0 s1f1p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f1p1Ts:f1p1.all (gTs 1 cut0)=true:=by decide +kernel
lemma s1f1p1:∀e∈f1p1,HG 1 (gR 1 e):=aG f1p1Bd s1c0 s1f1p1Ts
lemma s1c1:∀e∈cut1,HG 1 (gR 1 e):=jG (jG s1f1p0 (s1f1p1)) s1c0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f2p0Ts:f2p0.all (gTs 1 cut1)=true:=by decide +kernel
lemma s1f2p0:∀e∈f2p0,HG 1 (gR 1 e):=aG f2p0Bd s1c1 s1f2p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f2p1Ts:f2p1.all (gTs 1 cut1)=true:=by decide +kernel
lemma s1f2p1:∀e∈f2p1,HG 1 (gR 1 e):=aG f2p1Bd s1c1 s1f2p1Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f2p2Ts:f2p2.all (gTs 1 cut1)=true:=by decide +kernel
lemma s1f2p2:∀e∈f2p2,HG 1 (gR 1 e):=aG f2p2Bd s1c1 s1f2p2Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f2p3Ts:f2p3.all (gTs 1 cut1)=true:=by decide +kernel
lemma s1f2p3:∀e∈f2p3,HG 1 (gR 1 e):=aG f2p3Bd s1c1 s1f2p3Ts
lemma s1c2:∀e∈cut2,HG 1 (gR 1 e):=jG (jG s1f2p0 (jG s1f2p1 (jG s1f2p2 (s1f2p3)))) s1c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f3p0Ts:f3p0.all (gTs 1 cut2)=true:=by decide +kernel
lemma s1f3p0:∀e∈f3p0,HG 1 (gR 1 e):=aG f3p0Bd s1c2 s1f3p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s1f3p1Ts:f3p1.all (gTs 1 cut2)=true:=by decide +kernel
lemma s1f3p1:∀e∈f3p1,HG 1 (gR 1 e):=aG f3p1Bd s1c2 s1f3p1Ts
lemma s1c3:∀e∈cut3,HG 1 (gR 1 e):=jG (jG s1f3p0 (s1f3p1)) s1c2
def bT1:=cut3.map (gR 1)
lemma bG1:∀e∈bT1,HG 1 e:=by
 intro e he
 obtain ⟨v,hv,rfl⟩:=mem_map.mp he
 exact s1c3 v hv
def tb1:=pr bT1 0
lemma tG1:∀e∈tb1,HG 1 e:=by
 intro e he
 simp only [tb1,pr] at he
 exact bG1 e (mem_of_mem_filter he)
lemma s2c0:∀e∈cut0,HG 2 (gR 2 e):=by simp [cut0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f1p0Ts:f1p0.all (gTs 2 cut0)=true:=by decide +kernel
lemma s2f1p0:∀e∈f1p0,HG 2 (gR 2 e):=aG f1p0Bd s2c0 s2f1p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f1p1Ts:f1p1.all (gTs 2 cut0)=true:=by decide +kernel
lemma s2f1p1:∀e∈f1p1,HG 2 (gR 2 e):=aG f1p1Bd s2c0 s2f1p1Ts
lemma s2c1:∀e∈cut1,HG 2 (gR 2 e):=jG (jG s2f1p0 (s2f1p1)) s2c0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f2p0Ts:f2p0.all (gTs 2 cut1)=true:=by decide +kernel
lemma s2f2p0:∀e∈f2p0,HG 2 (gR 2 e):=aG f2p0Bd s2c1 s2f2p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f2p1Ts:f2p1.all (gTs 2 cut1)=true:=by decide +kernel
lemma s2f2p1:∀e∈f2p1,HG 2 (gR 2 e):=aG f2p1Bd s2c1 s2f2p1Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f2p2Ts:f2p2.all (gTs 2 cut1)=true:=by decide +kernel
lemma s2f2p2:∀e∈f2p2,HG 2 (gR 2 e):=aG f2p2Bd s2c1 s2f2p2Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f2p3Ts:f2p3.all (gTs 2 cut1)=true:=by decide +kernel
lemma s2f2p3:∀e∈f2p3,HG 2 (gR 2 e):=aG f2p3Bd s2c1 s2f2p3Ts
lemma s2c2:∀e∈cut2,HG 2 (gR 2 e):=jG (jG s2f2p0 (jG s2f2p1 (jG s2f2p2 (s2f2p3)))) s2c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f3p0Ts:f3p0.all (gTs 2 cut2)=true:=by decide +kernel
lemma s2f3p0:∀e∈f3p0,HG 2 (gR 2 e):=aG f3p0Bd s2c2 s2f3p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s2f3p1Ts:f3p1.all (gTs 2 cut2)=true:=by decide +kernel
lemma s2f3p1:∀e∈f3p1,HG 2 (gR 2 e):=aG f3p1Bd s2c2 s2f3p1Ts
lemma s2c3:∀e∈cut3,HG 2 (gR 2 e):=jG (jG s2f3p0 (s2f3p1)) s2c2
def bT2:=cut3.map (gR 2)
lemma bG2:∀e∈bT2,HG 2 e:=by
 intro e he
 obtain ⟨v,hv,rfl⟩:=mem_map.mp he
 exact s2c3 v hv
def u213p0:List (ℕ×ℕ):=[(88,3),(100,3),(112,3),(176,3),(304,3),(560,3),(1153,3),(1288,3),(1312,3),(2177,3),(2564,3),(2576,3),(3076,3),(3080,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u213p0IB:u213p0.all (λ e=>bT2.any (λ x=>beq x.1 e.1&&beq x.2 e.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u213p0IP:u213p0.all (λ e=>bT1.any (λ x=>beq x.1 e.1&&ble (e.2+1) x.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u213p0Ts:u213p0.all (gUT 2 bT2)=true:=by decide +kernel
lemma u213p0Grade:∀e∈u213p0.map (λ x=>(x.1,x.2+1)),HG 2 e:=
 aGU (by decide) (sG bG2 u213p0IB) (sGU bG1 u213p0IP) bG2 u213p0Ts
def u213All:List (ℕ×ℕ):=(u213p0.map (λ x=>(x.1,x.2+1)))
lemma u213AG:∀e∈u213All,HG 2 e:=u213p0Grade
def t2s1d3:List (ℕ×ℕ):=u213All ++ bT2.filter (λ x=>!u213All.any (λ y=>beq x.1 y.1))
lemma g2_1d3:∀e∈t2s1d3,HG 2 e:=
 jGR u213AG (λ e he=>bG2 e (mem_of_mem_filter he))
def u212p0:List (ℕ×ℕ):=[(48,6),(24,4),(36,4),(66,3),(68,4),(72,4),(80,4),(96,4),(129,4),(132,5),(136,5),(144,4),(160,4),(264,4),(272,4),(516,4),(544,4),(1025,4),(1028,4),(1032,4),(1056,4),(1152,4),(1280,4),(2049,4),(2052,4),(2056,4),(2064,4),(2176,4),(2560,4),(3072,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u212p0IB:u212p0.all (λ e=>t2s1d3.any (λ x=>beq x.1 e.1&&beq x.2 e.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u212p0IP:u212p0.all (λ e=>bT1.any (λ x=>beq x.1 e.1&&ble (e.2+1) x.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u212p0Ts:u212p0.all (gUT 2 t2s1d3)=true:=by decide +kernel
lemma u212p0Grade:∀e∈u212p0.map (λ x=>(x.1,x.2+1)),HG 2 e:=
 aGU (by decide) (sG g2_1d3 u212p0IB) (sGU bG1 u212p0IP) g2_1d3 u212p0Ts
def u212All:List (ℕ×ℕ):=(u212p0.map (λ x=>(x.1,x.2+1)))
lemma u212AG:∀e∈u212All,HG 2 e:=u212p0Grade
def t2s1d2:List (ℕ×ℕ):=u212All ++ t2s1d3.filter (λ x=>!u212All.any (λ y=>beq x.1 y.1))
lemma g2_1d2:∀e∈t2s1d2,HG 2 e:=
 jGR u212AG (λ e he=>g2_1d3 e (mem_of_mem_filter he))
def u211p0:List (ℕ×ℕ):=[(4,7),(8,7),(256,6),(512,6),(64,6),(1,5),(2,4),(16,7),(32,7),(1024,7),(2048,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u211p0IB:u211p0.all (λ e=>t2s1d2.any (λ x=>beq x.1 e.1&&beq x.2 e.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u211p0IP:u211p0.all (λ e=>bT1.any (λ x=>beq x.1 e.1&&ble (e.2+1) x.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u211p0Ts:u211p0.all (gUT 2 t2s1d2)=true:=by decide +kernel
lemma u211p0Grade:∀e∈u211p0.map (λ x=>(x.1,x.2+1)),HG 2 e:=
 aGU (by decide) (sG g2_1d2 u211p0IB) (sGU bG1 u211p0IP) g2_1d2 u211p0Ts
def u211All:List (ℕ×ℕ):=(u211p0.map (λ x=>(x.1,x.2+1)))
lemma u211AG:∀e∈u211All,HG 2 e:=u211p0Grade
def t2s1d1:List (ℕ×ℕ):=u211All ++ t2s1d2.filter (λ x=>!u211All.any (λ y=>beq x.1 y.1))
lemma g2_1d1:∀e∈t2s1d1,HG 2 e:=
 jGR u211AG (λ e he=>g2_1d2 e (mem_of_mem_filter he))
def u221p0:List (ℕ×ℕ):=[(128,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u221p0IB:u221p0.all (λ e=>t2s1d1.any (λ x=>beq x.1 e.1&&beq x.2 e.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u221p0IP:u221p0.all (λ e=>bT1.any (λ x=>beq x.1 e.1&&ble (e.2+1) x.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u221p0Ts:u221p0.all (gUT 2 t2s1d1)=true:=by decide +kernel
lemma u221p0Grade:∀e∈u221p0.map (λ x=>(x.1,x.2+1)),HG 2 e:=
 aGU (by decide) (sG g2_1d1 u221p0IB) (sGU bG1 u221p0IP) g2_1d1 u221p0Ts
def u221All:List (ℕ×ℕ):=(u221p0.map (λ x=>(x.1,x.2+1)))
lemma u221AG:∀e∈u221All,HG 2 e:=u221p0Grade
def t2s2d1:List (ℕ×ℕ):=u221All ++ t2s1d1.filter (λ x=>!u221All.any (λ y=>beq x.1 y.1))
lemma g2_2d1:∀e∈t2s2d1,HG 2 e:=
 jGR u221AG (λ e he=>g2_1d1 e (mem_of_mem_filter he))
def tb2:=pr t2s2d1 0
lemma tG2:∀e∈tb2,HG 2 e:=by
 intro e he
 simp only [tb2,pr] at he
 exact g2_2d1 e (mem_of_mem_filter he)
lemma s3c0:∀e∈cut0,HG 3 (gR 3 e):=by simp [cut0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f1p0Ts:f1p0.all (gTs 3 cut0)=true:=by decide +kernel
lemma s3f1p0:∀e∈f1p0,HG 3 (gR 3 e):=aG f1p0Bd s3c0 s3f1p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f1p1Ts:f1p1.all (gTs 3 cut0)=true:=by decide +kernel
lemma s3f1p1:∀e∈f1p1,HG 3 (gR 3 e):=aG f1p1Bd s3c0 s3f1p1Ts
lemma s3c1:∀e∈cut1,HG 3 (gR 3 e):=jG (jG s3f1p0 (s3f1p1)) s3c0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f2p0Ts:f2p0.all (gTs 3 cut1)=true:=by decide +kernel
lemma s3f2p0:∀e∈f2p0,HG 3 (gR 3 e):=aG f2p0Bd s3c1 s3f2p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f2p1Ts:f2p1.all (gTs 3 cut1)=true:=by decide +kernel
lemma s3f2p1:∀e∈f2p1,HG 3 (gR 3 e):=aG f2p1Bd s3c1 s3f2p1Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f2p2Ts:f2p2.all (gTs 3 cut1)=true:=by decide +kernel
lemma s3f2p2:∀e∈f2p2,HG 3 (gR 3 e):=aG f2p2Bd s3c1 s3f2p2Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f2p3Ts:f2p3.all (gTs 3 cut1)=true:=by decide +kernel
lemma s3f2p3:∀e∈f2p3,HG 3 (gR 3 e):=aG f2p3Bd s3c1 s3f2p3Ts
lemma s3c2:∀e∈cut2,HG 3 (gR 3 e):=jG (jG s3f2p0 (jG s3f2p1 (jG s3f2p2 (s3f2p3)))) s3c1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f3p0Ts:f3p0.all (gTs 3 cut2)=true:=by decide +kernel
lemma s3f3p0:∀e∈f3p0,HG 3 (gR 3 e):=aG f3p0Bd s3c2 s3f3p0Ts
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s3f3p1Ts:f3p1.all (gTs 3 cut2)=true:=by decide +kernel
lemma s3f3p1:∀e∈f3p1,HG 3 (gR 3 e):=aG f3p1Bd s3c2 s3f3p1Ts
lemma s3c3:∀e∈cut3,HG 3 (gR 3 e):=jG (jG s3f3p0 (s3f3p1)) s3c2
def bT3:=cut3.map (gR 3)
lemma bG3:∀e∈bT3,HG 3 e:=by
 intro e he
 obtain ⟨v,hv,rfl⟩:=mem_map.mp he
 exact s3c3 v hv
def u313p0:List (ℕ×ℕ):=[(88,2),(100,2),(112,2),(176,2),(304,2),(560,2),(1153,2),(1288,2),(1312,2),(2177,2),(2564,2),(2576,2),(3076,2),(3080,2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u313p0IB:u313p0.all (λ e=>bT3.any (λ x=>beq x.1 e.1&&beq x.2 e.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u313p0IP:u313p0.all (λ e=>t2s2d1.any (λ x=>beq x.1 e.1&&ble (e.2+1) x.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u313p0Ts:u313p0.all (gUT 3 bT3)=true:=by decide +kernel
lemma u313p0Grade:∀e∈u313p0.map (λ x=>(x.1,x.2+1)),HG 3 e:=
 aGU (by decide) (sG bG3 u313p0IB) (sGU g2_2d1 u313p0IP) bG3 u313p0Ts
def u313All:List (ℕ×ℕ):=(u313p0.map (λ x=>(x.1,x.2+1)))
lemma u313AG:∀e∈u313All,HG 3 e:=u313p0Grade
def t3s1d3:List (ℕ×ℕ):=u313All ++ bT3.filter (λ x=>!u313All.any (λ y=>beq x.1 y.1))
lemma g3_1d3:∀e∈t3s1d3,HG 3 e:=
 jGR u313AG (λ e he=>bG3 e (mem_of_mem_filter he))
def u312p0:List (ℕ×ℕ):=[(24,3),(36,3),(48,5),(66,2),(68,3),(72,3),(80,3),(96,3),(129,3),(132,4),(136,4),(144,3),(160,3),(264,3),(272,3),(516,3),(544,3),(1025,3),(1028,3),(1032,3),(1056,3),(1152,3),(1280,3),(2049,3),(2052,3),(2056,3),(2064,3),(2176,3),(2560,3),(3072,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u312p0IB:u312p0.all (λ e=>t3s1d3.any (λ x=>beq x.1 e.1&&beq x.2 e.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u312p0IP:u312p0.all (λ e=>t2s2d1.any (λ x=>beq x.1 e.1&&ble (e.2+1) x.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u312p0Ts:u312p0.all (gUT 3 t3s1d3)=true:=by decide +kernel
lemma u312p0Grade:∀e∈u312p0.map (λ x=>(x.1,x.2+1)),HG 3 e:=
 aGU (by decide) (sG g3_1d3 u312p0IB) (sGU g2_2d1 u312p0IP) g3_1d3 u312p0Ts
def u312All:List (ℕ×ℕ):=(u312p0.map (λ x=>(x.1,x.2+1)))
lemma u312AG:∀e∈u312All,HG 3 e:=u312p0Grade
def t3s1d2:List (ℕ×ℕ):=u312All ++ t3s1d3.filter (λ x=>!u312All.any (λ y=>beq x.1 y.1))
lemma g3_1d2:∀e∈t3s1d2,HG 3 e:=
 jGR u312AG (λ e he=>g3_1d3 e (mem_of_mem_filter he))
def u311p0:List (ℕ×ℕ):=[(1,4),(2,3),(4,6),(8,6),(16,6),(32,6),(64,5),(128,7),(256,5),(512,5),(1024,6),(2048,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u311p0IB:u311p0.all (λ e=>t3s1d2.any (λ x=>beq x.1 e.1&&beq x.2 e.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u311p0IP:u311p0.all (λ e=>t2s2d1.any (λ x=>beq x.1 e.1&&ble (e.2+1) x.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u311p0Ts:u311p0.all (gUT 3 t3s1d2)=true:=by decide +kernel
lemma u311p0Grade:∀e∈u311p0.map (λ x=>(x.1,x.2+1)),HG 3 e:=
 aGU (by decide) (sG g3_1d2 u311p0IB) (sGU g2_2d1 u311p0IP) g3_1d2 u311p0Ts
def u311All:List (ℕ×ℕ):=(u311p0.map (λ x=>(x.1,x.2+1)))
lemma u311AG:∀e∈u311All,HG 3 e:=u311p0Grade
def t3s1d1:List (ℕ×ℕ):=u311All ++ t3s1d2.filter (λ x=>!u311All.any (λ y=>beq x.1 y.1))
lemma g3_1d1:∀e∈t3s1d1,HG 3 e:=
 jGR u311AG (λ e he=>g3_1d2 e (mem_of_mem_filter he))
def u323p0:List (ℕ×ℕ):=[(88,3),(100,3),(112,3),(176,3),(304,3),(560,3),(1153,3),(1288,3),(1312,3),(2177,3),(2564,3),(2576,3),(3076,3),(3080,3)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u323p0IB:u323p0.all (λ e=>t3s1d1.any (λ x=>beq x.1 e.1&&beq x.2 e.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u323p0IP:u323p0.all (λ e=>t2s2d1.any (λ x=>beq x.1 e.1&&ble (e.2+1) x.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u323p0Ts:u323p0.all (gUT 3 t3s1d1)=true:=by decide +kernel
lemma u323p0Grade:∀e∈u323p0.map (λ x=>(x.1,x.2+1)),HG 3 e:=
 aGU (by decide) (sG g3_1d1 u323p0IB) (sGU g2_2d1 u323p0IP) g3_1d1 u323p0Ts
def u323All:List (ℕ×ℕ):=(u323p0.map (λ x=>(x.1,x.2+1)))
lemma u323AG:∀e∈u323All,HG 3 e:=u323p0Grade
def t3s2d3:List (ℕ×ℕ):=u323All ++ t3s1d1.filter (λ x=>!u323All.any (λ y=>beq x.1 y.1))
lemma g3_2d3:∀e∈t3s2d3,HG 3 e:=
 jGR u323AG (λ e he=>g3_1d1 e (mem_of_mem_filter he))
def u322p0:List (ℕ×ℕ):=[(24,4),(36,4),(66,3),(68,4),(72,4),(80,4),(96,4),(129,4),(132,5),(136,5),(144,4),(160,4),(264,4),(272,4),(516,4),(544,4),(1025,4),(1028,4),(1032,4),(1056,4),(1152,4),(1280,4),(2049,4),(2052,4),(2056,4),(2064,4),(2176,4),(2560,4),(3072,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u322p0IB:u322p0.all (λ e=>t3s2d3.any (λ x=>beq x.1 e.1&&beq x.2 e.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u322p0IP:u322p0.all (λ e=>t2s2d1.any (λ x=>beq x.1 e.1&&ble (e.2+1) x.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u322p0Ts:u322p0.all (gUT 3 t3s2d3)=true:=by decide +kernel
lemma u322p0Grade:∀e∈u322p0.map (λ x=>(x.1,x.2+1)),HG 3 e:=
 aGU (by decide) (sG g3_2d3 u322p0IB) (sGU g2_2d1 u322p0IP) g3_2d3 u322p0Ts
def u322All:List (ℕ×ℕ):=(u322p0.map (λ x=>(x.1,x.2+1)))
lemma u322AG:∀e∈u322All,HG 3 e:=u322p0Grade
def t3s2d2:List (ℕ×ℕ):=u322All ++ t3s2d3.filter (λ x=>!u322All.any (λ y=>beq x.1 y.1))
lemma g3_2d2:∀e∈t3s2d2,HG 3 e:=
 jGR u322AG (λ e he=>g3_2d3 e (mem_of_mem_filter he))
def u321p0:List (ℕ×ℕ):=[(256,6),(512,6),(64,6),(1,5),(2,4),(1024,7),(2048,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u321p0IB:u321p0.all (λ e=>t3s2d2.any (λ x=>beq x.1 e.1&&beq x.2 e.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u321p0IP:u321p0.all (λ e=>t2s2d1.any (λ x=>beq x.1 e.1&&ble (e.2+1) x.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u321p0Ts:u321p0.all (gUT 3 t3s2d2)=true:=by decide +kernel
lemma u321p0Grade:∀e∈u321p0.map (λ x=>(x.1,x.2+1)),HG 3 e:=
 aGU (by decide) (sG g3_2d2 u321p0IB) (sGU g2_2d1 u321p0IP) g3_2d2 u321p0Ts
def u321All:List (ℕ×ℕ):=(u321p0.map (λ x=>(x.1,x.2+1)))
lemma u321AG:∀e∈u321All,HG 3 e:=u321p0Grade
def t3s2d1:List (ℕ×ℕ):=u321All ++ t3s2d2.filter (λ x=>!u321All.any (λ y=>beq x.1 y.1))
lemma g3_2d1:∀e∈t3s2d1,HG 3 e:=
 jGR u321AG (λ e he=>g3_2d2 e (mem_of_mem_filter he))
def u331p0:List (ℕ×ℕ):=[(16,7),(4,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u331p0IB:u331p0.all (λ e=>t3s2d1.any (λ x=>beq x.1 e.1&&beq x.2 e.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u331p0IP:u331p0.all (λ e=>t2s2d1.any (λ x=>beq x.1 e.1&&ble (e.2+1) x.2))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u331p0Ts:u331p0.all (gUT 3 t3s2d1)=true:=by decide +kernel
lemma u331p0Grade:∀e∈u331p0.map (λ x=>(x.1,x.2+1)),HG 3 e:=
 aGU (by decide) (sG g3_2d1 u331p0IB) (sGU g2_2d1 u331p0IP) g3_2d1 u331p0Ts
def u331All:List (ℕ×ℕ):=(u331p0.map (λ x=>(x.1,x.2+1)))
lemma u331AG:∀e∈u331All,HG 3 e:=u331p0Grade
def t3s3d1:List (ℕ×ℕ):=u331All ++ t3s2d1.filter (λ x=>!u331All.any (λ y=>beq x.1 y.1))
lemma g3_3d1:∀e∈t3s3d1,HG 3 e:=
 jGR u331AG (λ e he=>g3_2d1 e (mem_of_mem_filter he))
def tb3:=pr t3s3d1 0
lemma tG3:∀e∈tb3,HG 3 e:=by
 intro e he
 simp only [tb3,pr] at he
 exact g3_3d1 e (mem_of_mem_filter he)
def f0P0:List (ℕ×ℕ×ℕ):=[(0,Q0,1),(1,Q0,1),(2,Q0,1),(3,Q0,1),(4,Q0,1),(5,Q0,1),(6,Q0,1),(7,Q0,1),(8,Q0,1),(9,Q0,1),(10,Q0,1),(11,Q0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f0P0Ok:f0P0.all (okS cut3 0 11)=true:=by decide +kernel
def fl12All:=f0P0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iroot12:Imp [] 0 12:=iRS fl12All sOk hSV bn3 (by decide +kernel) (f0P0Ok)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0p0:chk [] (pr cut3 0) 0 12 0 0x2000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0p1:chk [] (pr cut3 0) 0 12 0 0x10800050000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0p2:chk [] (pr cut3 0) 0 12 0 0x440000004000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0p3:chk [] (pr cut3 0) 0 12 0 0x8000000000480200 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0p4:chk [] (pr cut3 0) 0 12 0 0x3000108008000800 1=false:=by decide +kernel
def fl0M:List (ℕ×ℕ):=[(0x2000,0),(0x10800050000000,0),(0x440000004000,0),(0x8000000000480200,0),(0x3000108008000800,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl0cov:mFM HSm fl0M=true:=by decide +kernel
lemma fl0chk:∀p∈fl0M,chk [] (pr cut3 0) 0 12 0 p.1 p.2=false:=by
 intro p hp
 simp only [fl0M,mem_cons,mem_singleton,not_mem_nil,or_false] at hp
 rcases hp with h|h|h|h|h
 . subst h;exact fl0p0
 . subst h;exact fl0p1
 . subst h;exact fl0p2
 . subst h;exact fl0p3
 . subst h;exact fl0p4
lemma fl0Inv {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 12 0 S):False:=
 iOLs (syms:=syms) (H:=HSm) (Q:=(pr cut3 0)) (L:=13) (by decide +kernel) (by decide)
  (λ e he=>bn3 e (mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot12
  sOk hSV fl0M fl0cov fl0chk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl1p0:BS.chkS2 S2T N0S [] tb1 0 12 1 Q0 1=false:=by decide +kernel
def fl1M:List (ℕ×ℕ):=[(Q0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl1cov:mFM HSm fl1M=true:=by decide +kernel
lemma fl1chk:∀p∈fl1M,BS.chkS2 S2T N0S [] tb1 0 12 1 p.1 p.2=false:=by
 intro p hp
 simp only [fl1M,mem_cons,mem_singleton,not_mem_nil,or_false] at hp
 subst hp;exact fl1p0
lemma fl1Inv {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 12 1 S):False:=
 rSym2 (syms:=syms) (H:=HSm) (N0:=N0S) (S2:=S2T) (Q:=tb1) (L:=13) (by decide +kernel) (by decide) (by decide)
  tG1 sw hl iroot12 sOk sRO hSV n0V s2V fl1M fl1cov fl1chk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl2p0:BS.chkS2 S2T N0S [] tb2 0 12 2 Q0 1=false:=by decide +kernel
def fl2M:List (ℕ×ℕ):=[(Q0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl2cov:mFM HSm fl2M=true:=by decide +kernel
lemma fl2chk:∀p∈fl2M,BS.chkS2 S2T N0S [] tb2 0 12 2 p.1 p.2=false:=by
 intro p hp
 simp only [fl2M,mem_cons,mem_singleton,not_mem_nil,or_false] at hp
 subst hp;exact fl2p0
lemma fl2Inv {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 12 2 S):False:=
 rSym2 (syms:=syms) (H:=HSm) (N0:=N0S) (S2:=S2T) (Q:=tb2) (L:=13) (by decide +kernel) (by decide) (by decide)
  tG2 sw hl iroot12 sOk sRO hSV n0V s2V fl2M fl2cov fl2chk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl3p0:BS.chkS2 S2T N0S [] tb3 0 12 3 Q0 1=false:=by decide +kernel
def fl3M:List (ℕ×ℕ):=[(Q0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fl3cov:mFM HSm fl3M=true:=by decide +kernel
lemma fl3chk:∀p∈fl3M,BS.chkS2 S2T N0S [] tb3 0 12 3 p.1 p.2=false:=by
 intro p hp
 simp only [fl3M,mem_cons,mem_singleton,not_mem_nil,or_false] at hp
 subst hp;exact fl3p0
lemma fl3Inv {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 12 3 S):False:=
 rSym2 (syms:=syms) (H:=HSm) (N0:=N0S) (S2:=S2T) (Q:=tb3) (L:=13) (by decide +kernel) (by decide) (by decide)
  tG3 sw hl iroot12 sOk sRO hSV n0V s2V fl3M fl3cov fl3chk
def fHP0:List (ℕ×ℕ×ℕ):=[(4,Q0,1),(5,Q0,1),(6,Q0,1),(7,Q0,1),(8,Q0,1),(9,Q0,1),(10,Q0,1),(11,Q0,1),(12,Q0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fHP0Ok:fHP0.all (okS cut3 0 12)=true:=by decide +kernel
def fHA:=fHP0
lemma fHO:fHA.all (okS cut3 0 12)=true:=fHP0Ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fHC:(List.range 9).all (λ d=>mFM HSm (selT fHA (d+4)))=true:=by decide +kernel
lemma fHI {t:ℕ} (ht4:4≤t) (ht13:t < 13) {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 12 t S):False:=by
 have hcov:mFM HSm (selT fHA t)=true:=by
  have:=all_eq_true.1 fHC (t-4) (mem_range.2 (by omega))
  rwa [Nat.sub_add_cancel ht4] at this
 refine iOLs (syms:=syms) (H:=HSm) (Q:=(pr cut3 0)) (L:=13) (by decide +kernel) (by decide)
  (λ e he=>bn3 e (mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot12
  sOk hSV (selT fHA t) hcov (λ p hq=>?_)
 simp only [selT,mem_map,mem_filter] at hq
 obtain ⟨q,⟨hq1,hq2⟩,rfl⟩:=hq
 have h1:=all_eq_true.1 fHO q hq1
 have h2:q.1=t:=eq_of_beq_eq_true hq2
 simp only [okS,not_eq_true'] at h1
 rw [← h2];exact h1
lemma iroot:Imp [] 0 13:=i13 iroot12 fl0Inv fl1Inv fl2Inv fl3Inv fHI
namespace BS
def rG1:ℕ:=pL (tb1.map λ _=>16)
noncomputable def nF1 (p q:Rn) (k t z:ℕ) (v:List W):Bool:=
 Bool.rec (motive:=λ _=>Bool)
  (tst (pos t) (lz 0) (Nat.sub (Nat.succ k) t) v (λ y=>
   Bool.rec (motive:=λ _=>Bool) (mv p (lz 0) (mz 0) rG1 k t z v y) true
    (nodeO (max0 v) (q (Nat.sub k 1) t) (pos t) (lz 0) (mz 0) rG1 (Nat.sub (Nat.sub k t) y) v.length z v pS_)))
  true (ble v.length 1)
noncomputable def B1fa:Rn:=lk1 (lz 0) (mz 0) rG1 13 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_0:B1fa 11 1 J7 [K33,K34,K35,K36,K37,K38,K39,K40]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_1:B1fa 11 1 J8 [K33,K35,K41,K36,K37,K38,K39,K40]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_2:B1fa 11 1 J9 [K33,K35,K36,K37,K42,K38,K39,K40]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_3:B1fa 11 1 J10 [K33,K43,K35,K36,K37,K38,K39,K40]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_4:B1fa 11 1 J11 [K33,K44,K35,K36,K37,K38,K39,K40]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_5:B1fa 11 1 J12 [K33,K35,K36,K37,K45,K38,K39,K40]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_6:B1fa 11 1 J13 [K33,K35,K46,K36,K37,K38,K39,K40]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_7:B1fa 11 1 J14 [K33,K35,K36,K37,K38,K39,K47,K40]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_8:B1fa 11 1 J15 [K33,K35,K36,K37,K38,K48,K39,K40]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_9:B1fa 11 1 J16 [K33,K35,K36,K37,K38,K39,K49,K40]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_10:B1fa 11 1 J17 [K33,K35,K36,K50,K37,K38,K39,K40]=false:=by decide +kernel
noncomputable def B1f13f11:Rn:=lk1 (lz 0) (mz 0) rG1 13 11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_11:B1f13f11 10 1 J18 [K33,K35,K46,K36,K37,K51,K40]=false:=by decide +kernel
noncomputable def B1pb:Rn:=look (lz 0) (mz 0) rG1 13
noncomputable def u1_0:Rn:=(cA B1f13f11 10 1 J18 [K33,K35,K46,K36,K37,K51,K40])
lemma u1_0_eq:u1_0=B1f13f11:=by
 simp only [u1_0,cAe L1_11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_12:B1fa 11 1 J0 [K33,K35,K36,K37,K51,K40]=false:=by
 change nF1 B1pb B1f13f11 11 1 J0 [K33,K35,K36,K37,K51,K40]=false
 rewrite [← u1_0_eq]
 decide +kernel
noncomputable def B1fb:Rn:=lk1 (lz 0) (mz 0) rG1 13 13
noncomputable def u1_1:Rn:=(cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA (cA B1fa 11 1 J7 [K33,K34,K35,K36,K37,K38,K39,K40]) 11 1 J8 [K33,K35,K41,K36,K37,K38,K39,K40]) 11 1 J17 [K33,K35,K36,K50,K37,K38,K39,K40]) 11 1 J0 [K33,K35,K36,K37,K51,K40]) 11 1 J9 [K33,K35,K36,K37,K42,K38,K39,K40]) 11 1 J10 [K33,K43,K35,K36,K37,K38,K39,K40]) 11 1 J11 [K33,K44,K35,K36,K37,K38,K39,K40]) 11 1 J12 [K33,K35,K36,K37,K45,K38,K39,K40]) 11 1 J13 [K33,K35,K46,K36,K37,K38,K39,K40]) 11 1 J14 [K33,K35,K36,K37,K38,K39,K47,K40]) 11 1 J15 [K33,K35,K36,K37,K38,K48,K39,K40]) 11 1 J16 [K33,K35,K36,K37,K38,K39,K49,K40])
lemma u1_1_eq:u1_1=B1fa:=by
 simp only [u1_1,cAe L1_0,cAe L1_1,cAe L1_10,cAe L1_12,cAe L1_2,cAe L1_3,cAe L1_4,cAe L1_5,cAe L1_6,cAe L1_7,cAe L1_8,cAe L1_9]
noncomputable def b1c0run (H ph:ℕ):Bool:=rCS2 S2T N0S B1pb B1fb u1_1 [] tb1 0 13 1 H ph
lemma b1c0rq (H ph:ℕ):b1c0run H ph=chkS2 S2T N0S [] tb1 0 13 1 H ph:=by
 unfold b1c0run
 rewrite [u1_1_eq]
 rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_13:B1fa 11 1 J19 [K33,K35,K36,K52,K37,K38,K39,K49]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_14:B1fa 11 1 J20 [K33,K35,K36,K37,K38,K39,K53,K49]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_15:B1fa 11 1 J21 [K33,K35,K36,K37,K38,K39,K54,K49]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_16:B1fa 11 1 J22 [K33,K35,K36,K37,K38,K39,K47,K49]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_17:B1fa 11 1 J23 [K33,K35,K55,K36,K37,K38,K39,K49]=false:=by decide +kernel
noncomputable def u1_2:Rn:=(cA (cA (cA (cA (cA B1fa 11 1 J19 [K33,K35,K36,K52,K37,K38,K39,K49]) 11 1 J20 [K33,K35,K36,K37,K38,K39,K53,K49]) 11 1 J21 [K33,K35,K36,K37,K38,K39,K54,K49]) 11 1 J22 [K33,K35,K36,K37,K38,K39,K47,K49]) 11 1 J23 [K33,K35,K55,K36,K37,K38,K39,K49])
lemma u1_2_eq:u1_2=B1fa:=by
 simp only [u1_2,cAe L1_13,cAe L1_14,cAe L1_15,cAe L1_16,cAe L1_17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_18:B1fb 12 1 J1 [K33,K35,K36,K37,K38,K39,K49]=false:=by
 change nF1 B1pb B1fa 12 1 J1 [K33,K35,K36,K37,K38,K39,K49]=false
 rewrite [← u1_2_eq]
 decide +kernel
noncomputable def u1_3:Rn:=(cA B1fb 12 1 J1 [K33,K35,K36,K37,K38,K39,K49])
lemma u1_3_eq:u1_3=B1fb:=by
 simp only [u1_3,cAe L1_18]
noncomputable def b1c1run (H ph:ℕ):Bool:=rCS2 S2T N0S B1pb u1_3 B1fa [] tb1 0 13 1 H ph
lemma b1c1rq (H ph:ℕ):b1c1run H ph=chkS2 S2T N0S [] tb1 0 13 1 H ph:=by
 unfold b1c1run
 rewrite [u1_3_eq]
 rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_19:B1fa 11 1 J24 [K33,K35,K36,K52,K37,K38,K39,K56]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_20:B1fa 11 1 J25 [K33,K35,K36,K37,K38,K39,K54,K56]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_21:B1fa 11 1 J26 [K33,K35,K36,K37,K38,K39,K47,K56]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_22:B1fa 11 1 J27 [K33,K35,K36,K50,K38,K56]=false:=by decide +kernel
noncomputable def u1_4:Rn:=(cA (cA (cA (cA B1fa 11 1 J24 [K33,K35,K36,K52,K37,K38,K39,K56]) 11 1 J25 [K33,K35,K36,K37,K38,K39,K54,K56]) 11 1 J26 [K33,K35,K36,K37,K38,K39,K47,K56]) 11 1 J27 [K33,K35,K36,K50,K38,K56])
lemma u1_4_eq:u1_4=B1fa:=by
 simp only [u1_4,cAe L1_19,cAe L1_20,cAe L1_21,cAe L1_22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_23:B1fb 12 1 J2 [K33,K35,K36,K37,K38,K39,K56]=false:=by
 change nF1 B1pb B1fa 12 1 J2 [K33,K35,K36,K37,K38,K39,K56]=false
 rewrite [← u1_4_eq]
 decide +kernel
noncomputable def u1_5:Rn:=(cA B1fb 12 1 J2 [K33,K35,K36,K37,K38,K39,K56])
lemma u1_5_eq:u1_5=B1fb:=by
 simp only [u1_5,cAe L1_23]
noncomputable def b1c2run (H ph:ℕ):Bool:=rCS2 S2T N0S B1pb u1_5 B1fa [] tb1 0 13 1 H ph
lemma b1c2rq (H ph:ℕ):b1c2run H ph=chkS2 S2T N0S [] tb1 0 13 1 H ph:=by
 unfold b1c2run
 rewrite [u1_5_eq]
 rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_24:B1pb 11 1 J28 [K33,K35,K46,K36,K37,K38,K39,K57]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_25:B1pb 11 1 J29 [K33,K35,K46,K36,K37,K38,K39,K58]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_26:B1pb 11 1 J30 [K33,K35,K36,K37,K38,K39,K58]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_27:B1fa 11 1 J31 [K33,K35,K41,K46,K36,K37,K38,K39]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_28:B1fb 12 1 J32 [K33,K35,K36,K59,K37,K38,K39]=false:=by decide +kernel
noncomputable def u1_6:Rn:=(cA (cA (cA B1pb 11 1 J28 [K33,K35,K46,K36,K37,K38,K39,K57]) 11 1 J29 [K33,K35,K46,K36,K37,K38,K39,K58]) 11 1 J30 [K33,K35,K36,K37,K38,K39,K58])
lemma u1_6_eq:u1_6=B1pb:=by
 simp only [u1_6,cAe L1_24,cAe L1_25,cAe L1_26]
noncomputable def u1_7:Rn:=(cA B1fb 12 1 J32 [K33,K35,K36,K59,K37,K38,K39])
lemma u1_7_eq:u1_7=B1fb:=by
 simp only [u1_7,cAe L1_28]
noncomputable def u1_8:Rn:=(cA B1fa 11 1 J31 [K33,K35,K41,K46,K36,K37,K38,K39])
lemma u1_8_eq:u1_8=B1fa:=by
 simp only [u1_8,cAe L1_27]
noncomputable def b1c3run (H ph:ℕ):Bool:=rCS2 S2T N0S u1_6 u1_7 u1_8 [] tb1 0 13 1 H ph
lemma b1c3rq (H ph:ℕ):b1c3run H ph=chkS2 S2T N0S [] tb1 0 13 1 H ph:=by
 unfold b1c3run
 rewrite [u1_6_eq,u1_7_eq,u1_8_eq]
 rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_29:B1pb 11 1 J33 [K33,K35,K36,K37,K38,K39,K60]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_30:B1fa 11 1 J34 [K33,K35,K36,K52,K50,K37,K38,K39]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_31:B1fa 11 1 J35 [K33,K35,K61,K36,K50,K37,K38,K39]=false:=by decide +kernel
noncomputable def u1_9:Rn:=(cA B1pb 11 1 J33 [K33,K35,K36,K37,K38,K39,K60])
lemma u1_9_eq:u1_9=B1pb:=by
 simp only [u1_9,cAe L1_29]
noncomputable def u1_10:Rn:=(cA (cA B1fa 11 1 J34 [K33,K35,K36,K52,K50,K37,K38,K39]) 11 1 J35 [K33,K35,K61,K36,K50,K37,K38,K39])
lemma u1_10_eq:u1_10=B1fa:=by
 simp only [u1_10,cAe L1_30,cAe L1_31]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_32:B1fb 12 1 J3 [K33,K35,K36,K50,K37,K38,K39]=false:=by
 change nF1 B1pb B1fa 12 1 J3 [K33,K35,K36,K50,K37,K38,K39]=false
 rewrite [← u1_9_eq,← u1_10_eq]
 decide +kernel
noncomputable def u1_11:Rn:=(cA B1fb 12 1 J3 [K33,K35,K36,K50,K37,K38,K39])
lemma u1_11_eq:u1_11=B1fb:=by
 simp only [u1_11,cAe L1_32]
noncomputable def b1c4run (H ph:ℕ):Bool:=rCS2 S2T N0S B1pb u1_11 B1fa [] tb1 0 13 1 H ph
lemma b1c4rq (H ph:ℕ):b1c4run H ph=chkS2 S2T N0S [] tb1 0 13 1 H ph:=by
 unfold b1c4run
 rewrite [u1_11_eq]
 rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_33:B1fa 11 1 J36 [K33,K35,K46,K42,K38,K39]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_34:B1pb 11 1 J37 [K33,K35,K62,K36,K37,K38,K39]=false:=by decide +kernel
noncomputable def u1_12:Rn:=(cA B1pb 11 1 J37 [K33,K35,K62,K36,K37,K38,K39])
lemma u1_12_eq:u1_12=B1pb:=by
 simp only [u1_12,cAe L1_34]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_35:B1fb 12 1 J4 [K33,K35,K36,K37,K45,K38,K39]=false:=by
 change nF1 B1pb B1fa 12 1 J4 [K33,K35,K36,K37,K45,K38,K39]=false
 rewrite [← u1_12_eq]
 decide +kernel
noncomputable def u1_13:Rn:=(cA B1fb 12 1 J4 [K33,K35,K36,K37,K45,K38,K39])
lemma u1_13_eq:u1_13=B1fb:=by
 simp only [u1_13,cAe L1_35]
noncomputable def u1_14:Rn:=(cA B1fa 11 1 J36 [K33,K35,K46,K42,K38,K39])
lemma u1_14_eq:u1_14=B1fa:=by
 simp only [u1_14,cAe L1_33]
noncomputable def b1c5run (H ph:ℕ):Bool:=rCS2 S2T N0S B1pb u1_13 u1_14 [] tb1 0 13 1 H ph
lemma b1c5rq (H ph:ℕ):b1c5run H ph=chkS2 S2T N0S [] tb1 0 13 1 H ph:=by
 unfold b1c5run
 rewrite [u1_13_eq,u1_14_eq]
 rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_36:B1fb 12 1 J38 [K33,K35,K36,K37,K38,K39,K47]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_37:B1fb 12 1 J39 [K33,K35,K36,K37,K38,K48,K39]=false:=by decide +kernel
noncomputable def u1_15:Rn:=(cA (cA B1fb 12 1 J38 [K33,K35,K36,K37,K38,K39,K47]) 12 1 J39 [K33,K35,K36,K37,K38,K48,K39])
lemma u1_15_eq:u1_15=B1fb:=by
 simp only [u1_15,cAe L1_36,cAe L1_37]
noncomputable def b1c6run (H ph:ℕ):Bool:=rCS2 S2T N0S B1pb u1_15 B1fa [] tb1 0 13 1 H ph
lemma b1c6rq (H ph:ℕ):b1c6run H ph=chkS2 S2T N0S [] tb1 0 13 1 H ph:=by
 unfold b1c6run
 rewrite [u1_15_eq]
 rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_38:B1pb 11 0 J40 [K63,K33,K35,K36,K37,K38,K39]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_39:B1pb 11 0 J41 [K33,K35,K36,K37,K64,K38,K39]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_40:B1pb 11 0 J42 [K33,K35,K36,K65,K37,K38,K39]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_41:B1pb 11 0 J43 [K33,K35,K66,K36,K37,K38,K39]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_42:B1pb 11 0 J44 [K33,K35,K36,K37,K67,K38,K39]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_43:B1pb 11 0 J45 [K33,K35,K36,K37,K38,K39,K68]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_44:B1pb 11 0 J46 [K33,K35,K69,K36,K37,K38,K39]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L1_45:B1pb 11 0 J47 [K33,K35,K70,K36,K37,K38,K39]=false:=by decide +kernel
noncomputable def u1_16:Rn:=(cA (cA (cA (cA (cA (cA (cA (cA B1pb 11 0 J40 [K63,K33,K35,K36,K37,K38,K39]) 11 0 J41 [K33,K35,K36,K37,K64,K38,K39]) 11 0 J42 [K33,K35,K36,K65,K37,K38,K39]) 11 0 J43 [K33,K35,K66,K36,K37,K38,K39]) 11 0 J44 [K33,K35,K36,K37,K67,K38,K39]) 11 0 J45 [K33,K35,K36,K37,K38,K39,K68]) 11 0 J46 [K33,K35,K69,K36,K37,K38,K39]) 11 0 J47 [K33,K35,K70,K36,K37,K38,K39])
lemma u1_16_eq:u1_16=B1pb:=by
 simp only [u1_16,cAe L1_38,cAe L1_39,cAe L1_40,cAe L1_41,cAe L1_42,cAe L1_43,cAe L1_44,cAe L1_45]
noncomputable def b1c8run (H ph:ℕ):Bool:=rCS2 S2T N0S u1_16 B1fb B1fa [] tb1 0 13 1 H ph
lemma b1c8rq (H ph:ℕ):b1c8run H ph=chkS2 S2T N0S [] tb1 0 13 1 H ph:=by
 unfold b1c8run
 rewrite [u1_16_eq]
 rfl
end BS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p0:BS.chkS2 S2T N0S [] tb1 0 13 1 0x2000 0=false:=(BS.b1c0rq 0x2000 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p1:BS.chkS2 S2T N0S [] tb1 0 13 1 Q2 0=false:=(BS.b1c1rq Q2 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p2:BS.chkS2 S2T N0S [] tb1 0 13 1 Q3 0=false:=(BS.b1c2rq Q3 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p3:BS.chkS2 S2T N0S [] tb1 0 13 1 Q4 0=false:=(BS.b1c3rq Q4 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p4:BS.chkS2 S2T N0S [] tb1 0 13 1 Q5 0=false:=(BS.b1c4rq Q5 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p5:BS.chkS2 S2T N0S [] tb1 0 13 1 Q6 0=false:=(BS.b1c5rq Q6 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p6:BS.chkS2 S2T N0S [] tb1 0 13 1 Q7 0=false:=(BS.b1c6rq Q7 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p7:BS.chkS2 S2T N0S [] tb1 0 13 1 0x1000008010000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc1p8:BS.chkS2 S2T N0S [] tb1 0 13 1 0x0 1=false:=(BS.b1c8rq 0x0 1).symm.trans (by decide +kernel)
def gm1:List (ℕ×ℕ):=[(0x2000,0),(Q2,0),(Q3,0),(Q4,0),(Q5,0),(Q6,0),(Q7,0),(0x1000008010000000,0),(0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g1c:mFM HSm gm1=true:=by decide +kernel
lemma ck1:∀p∈gm1,BS.chkS2 S2T N0S [] tb1 0 13 1 p.1 p.2=false:=by
 intro p hp
 simp only [gm1,mem_cons,mem_singleton,not_mem_nil,or_false] at hp
 rcases hp with h|h|h|h|h|h|h|h|h
 . subst h;exact gc1p0
 . subst h;exact gc1p1
 . subst h;exact gc1p2
 . subst h;exact gc1p3
 . subst h;exact gc1p4
 . subst h;exact gc1p5
 . subst h;exact gc1p6
 . subst h;exact gc1p7
 . subst h;exact gc1p8
lemma iv1 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 1 S):False:=by
 exact rSym2 (syms:=syms) (H:=HSm) (N0:=N0S) (S2:=S2T) (Q:=tb1) (L:=14) (by decide +kernel) (by decide) (by decide) tG1 sw hl iroot sOk sRO hSV n0V s2V gm1 g1c ck1
namespace BS
def rG2:ℕ:=pL (tb2.map λ _=>16)
noncomputable def B2pb:Rn:=look (lz 0) (mz 0) rG2 13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O0:B2pb 11 2 J48 [K33,K35,K36,K37,K38,K39,K40,K71]=false:=by decide +kernel
noncomputable def B2fa:Rn:=lk1 (lz 0) (mz 0) rG2 13 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O1:B2fa 11 2 J49 [K33,K35,K46,K42,K38,K39]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O2:B2fa 11 2 J50 [K33,K35,K41,K36,K37,K38,K39,K40]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O3:B2fa 11 2 J51 [K33,K35,K36,K37,K42,K38,K39,K40]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O4:B2fa 11 2 J52 [K33,K35,K46,K36,K37,K38,K39,K40]=false:=by decide +kernel
noncomputable def Y0:Rn:=(cA B2pb 11 2 J48 [K33,K35,K36,K37,K38,K39,K40,K71])
lemma Y0_eq:Y0=B2pb:=by
 simp only [Y0,cAe O0]
noncomputable def B2fb:Rn:=lk1 (lz 0) (mz 0) rG2 13 13
noncomputable def Y1:Rn:=(cA (cA (cA (cA B2fa 11 2 J49 [K33,K35,K46,K42,K38,K39]) 11 2 J50 [K33,K35,K41,K36,K37,K38,K39,K40]) 11 2 J51 [K33,K35,K36,K37,K42,K38,K39,K40]) 11 2 J52 [K33,K35,K46,K36,K37,K38,K39,K40])
lemma Y1_eq:Y1=B2fa:=by
 simp only [Y1,cAe O1,cAe O2,cAe O3,cAe O4]
noncomputable def b2c0run (H ph:ℕ):Bool:=rCS2 S2T N0S Y0 B2fb Y1 [] tb2 0 13 2 H ph
lemma b2c0rq (H ph:ℕ):b2c0run H ph=chkS2 S2T N0S [] tb2 0 13 2 H ph:=by
 unfold b2c0run
 rewrite [Y0_eq,Y1_eq]
 rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O5:B2fb 12 2 J53 [K33,K35,K36,K37,K38,K39,K56]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O6:B2fb 12 2 J54 [K33,K35,K36,K37,K38,K39,K49]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O7:B2fb 12 2 J55 [K33,K35,K36,K50,K37,K38,K39]=false:=by decide +kernel
noncomputable def Y2:Rn:=(cA (cA (cA B2fb 12 2 J53 [K33,K35,K36,K37,K38,K39,K56]) 12 2 J54 [K33,K35,K36,K37,K38,K39,K49]) 12 2 J55 [K33,K35,K36,K50,K37,K38,K39])
lemma Y2_eq:Y2=B2fb:=by
 simp only [Y2,cAe O5,cAe O6,cAe O7]
noncomputable def b2c1run (H ph:ℕ):Bool:=rCS2 S2T N0S B2pb Y2 B2fa [] tb2 0 13 2 H ph
lemma b2c1rq (H ph:ℕ):b2c1run H ph=chkS2 S2T N0S [] tb2 0 13 2 H ph:=by
 unfold b2c1run
 rewrite [Y2_eq]
 rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O8:B2fb 12 2 J56 [K33,K43,K35,K36,K37,K38,K39]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O9:B2fb 12 2 J57 [K33,K35,K36,K37,K38,K39,K47]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma O10:B2fb 12 2 J58 [K33,K35,K36,K37,K38,K48,K39]=false:=by decide +kernel
noncomputable def Y3:Rn:=(cA (cA (cA B2fb 12 2 J58 [K33,K35,K36,K37,K38,K48,K39]) 12 2 J56 [K33,K43,K35,K36,K37,K38,K39]) 12 2 J57 [K33,K35,K36,K37,K38,K39,K47])
lemma Y3_eq:Y3=B2fb:=by
 simp only [Y3,cAe O10,cAe O8,cAe O9]
noncomputable def b2c2run (H ph:ℕ):Bool:=rCS2 S2T N0S B2pb Y3 B2fa [] tb2 0 13 2 H ph
lemma b2c2rq (H ph:ℕ):b2c2run H ph=chkS2 S2T N0S [] tb2 0 13 2 H ph:=by
 unfold b2c2run
 rewrite [Y3_eq]
 rfl
end BS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc2p0:BS.chkS2 S2T N0S [] tb2 0 13 2 Q8 0=false:=(BS.b2c0rq Q8 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc2p1:BS.chkS2 S2T N0S [] tb2 0 13 2 Q9 0=false:=(BS.b2c1rq Q9 0).symm.trans (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc2p2:BS.chkS2 S2T N0S [] tb2 0 13 2 Q10 1=false:=(BS.b2c2rq Q10 1).symm.trans (by decide +kernel)
def gm2:List (ℕ×ℕ):=[(Q8,0),(Q9,0),(Q10,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g2c:mFM HSm gm2=true:=by decide +kernel
lemma ck2:∀p∈gm2,BS.chkS2 S2T N0S [] tb2 0 13 2 p.1 p.2=false:=by
 intro p hp
 simp only [gm2,mem_cons,mem_singleton,not_mem_nil,or_false] at hp
 rcases hp with h|h|h
 . subst h;exact gc2p0
 . subst h;exact gc2p1
 . subst h;exact gc2p2
lemma iv2 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 2 S):False:=by
 exact rSym2 (syms:=syms) (H:=HSm) (N0:=N0S) (S2:=S2T) (Q:=tb2) (L:=14) (by decide +kernel) (by decide) (by decide) tG2 sw hl iroot sOk sRO hSV n0V s2V gm2 g2c ck2
namespace BS
def rG3:ℕ:=pL (tb3.map λ _=>16)
noncomputable def B3fa:Rn:=lk1 (lz 0) (mz 0) rG3 13 12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma I0:B3fa 11 3 J59 [K72,K73,K74,K75,K76,K77,K78,K79]=false:=by decide +kernel
noncomputable def B3pb:Rn:=look (lz 0) (mz 0) rG3 13
noncomputable def B3fb:Rn:=lk1 (lz 0) (mz 0) rG3 13 13
noncomputable def u3_0:Rn:=(cA B3fa 11 3 J59 [K72,K73,K74,K75,K76,K77,K78,K79])
lemma u3_0_eq:u3_0=B3fa:=by
 simp only [u3_0,cAe I0]
noncomputable def b3c0run (H ph:ℕ):Bool:=rCS2 S2T N0S B3pb B3fb u3_0 [] tb3 0 13 3 H ph
lemma b3c0rq (H ph:ℕ):b3c0run H ph=chkS2 S2T N0S [] tb3 0 13 3 H ph:=by
 unfold b3c0run
 rewrite [u3_0_eq]
 rfl
end BS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gc3p0:BS.chkS2 S2T N0S [] tb3 0 13 3 Q0 1=false:=(BS.b3c0rq Q0 1).symm.trans (by decide +kernel)
def gm3:List (ℕ×ℕ):=[(Q0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g3c:mFM HSm gm3=true:=by decide +kernel
lemma ck3:∀p∈gm3,BS.chkS2 S2T N0S [] tb3 0 13 3 p.1 p.2=false:=by
 intro p hp
 simp only [gm3,mem_cons,mem_singleton,not_mem_nil,or_false] at hp
 subst hp;exact gc3p0
lemma iv3 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 3 S):False:=by
 exact rSym2 (syms:=syms) (H:=HSm) (N0:=N0S) (S2:=S2T) (Q:=tb3) (L:=14) (by decide +kernel) (by decide) (by decide) tG3 sw hl iroot sOk sRO hSV n0V s2V gm3 g3c ck3
def pHP0:List (ℕ×ℕ×ℕ):=[(4,Q0,1),(5,Q0,1),(6,Q0,1),(7,Q0,1),(8,Q0,1),(9,Q0,1),(10,Q0,1),(11,Q0,1),(12,Q0,1),(13,Q0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pHP0Ok:pHP0.all (okS cut3 0 13)=true:=by decide +kernel
def pHA:=pHP0
lemma pHO:pHA.all (okS cut3 0 13)=true:=pHP0Ok
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pHC:(List.range 10).all (λ d=>mFM HSm (selT pHA (d+4)))=true:=by decide +kernel
lemma pHI {t:ℕ} (ht4:4≤t) (ht14:t < 14) {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 t S):False:=by
 have hcov:mFM HSm (selT pHA t)=true:=by
  have:=all_eq_true.1 pHC (t-4) (mem_range.2 (by omega))
  rwa [Nat.sub_add_cancel ht4] at this
 refine iOLs (syms:=syms) (H:=HSm) (Q:=(pr cut3 0)) (L:=14) (by decide +kernel) (by decide)
  (λ e he=>bn3 e (mem_of_mem_filter he)) (by decide) (λ x hx=>Or.inl (sw hx)) hl iroot
  sOk hSV (selT pHA t) hcov (λ p hq=>?_)
 simp only [selT,mem_map,mem_filter] at hq
 obtain ⟨q,⟨hq1,hq2⟩,rfl⟩:=hq
 have h1:=all_eq_true.1 pHO q hq1
 have h2:q.1=t:=eq_of_beq_eq_true hq2
 simp only [okS,not_eq_true'] at h1
 rw [← h2];exact h1
lemma iv4 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 4 S):False:=
 pHI (by omega) (by omega) sw hl
lemma iv5 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 5 S):False:=
 pHI (by omega) (by omega) sw hl
lemma iv6 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 6 S):False:=
 pHI (by omega) (by omega) sw hl
lemma iv7 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 7 S):False:=
 pHI (by omega) (by omega) sw hl
lemma iv8 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 8 S):False:=
 pHI (by omega) (by omega) sw hl
lemma iv9 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 9 S):False:=
 pHI (by omega) (by omega) sw hl
lemma iv10 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 10 S):False:=
 pHI (by omega) (by omega) sw hl
lemma iv11 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 11 S):False:=
 pHI (by omega) (by omega) sw hl
lemma iv12 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 12 S):False:=
 pHI (by omega) (by omega) sw hl
lemma iv13 {S:Finset ℕ} (sw:(S:Set ℕ)⊆WZ [] 0) (hl:Live Z0 (mz 0) (tz 0) 13 13 S):False:=
 pHI (by omega) (by omega) sw hl
lemma iroot_pos {t:ℕ} {S:Finset ℕ} (ht1:1≤t) (hS:(S:Set ℕ)⊆C (mz 0) (WZ [] 0))
 (hl:Live Z0 (mz 0) (tz 0) 13 t S):False:=by
 have hm:Min Z0 (mz 0) (tz 0) 13 t S:=⟨hl,(NSh.of_sol λ q hq=>iroot q hq).mono (by rintro x (hx|hx);exact hS hx;exact Or.inr hx)⟩
 have top:t≤13:=hm.size.2
 have hbd:∀x∈S,x&&&mz 0=x:=by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩|hc
  . rw [Nat.and_assoc,Nat.and_self]
  . rcases hc with eq|eq
    . change x=0 at eq
      rw [eq,Nat.zero_and]
    . change x=mz 0 at eq
      rw [eq,Nat.and_self]
 have hT:tz 0&&&mz 0=tz 0:=by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
 obtain ⟨ha,hb⟩:=hm.proper hT (by decide +kernel) (by decide +kernel) hbd
 have sw:(S:Set ℕ)⊆WZ [] 0:=by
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
def ex (gs:List Gate) (w:List ℕ):List ℕ:=gs.foldl (λ w g=>w ++ [gv m w g]) w
lemma gDm {S:Set ℕ} {w:List ℕ} (hw:∀x∈w,x∈S) (h0:0∈S) (i:ℕ):w.getD i 0∈S:=by
 rw [getD_eq_getElem?_getD]
 by_cases h:i < w.length
 . rw [getElem?_eq_getElem h];exact hw _ (List.getElem_mem h)
 . rw [List.getElem?_eq_none (by omega)];exact h0
lemma ex_sol {T:ℕ} (gs:List Gate):∀(w:List ℕ) (S:Set ℕ),(∀x∈w,x∈S) -> 0∈S -> m∈S →
 (∀g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤2) →
 (∃i,(ex m gs w).getD i 0=T)→Sol Z0 m T gs.length S:=by
 induction gs with
 | nil=>
  rintro w S hw h0 _ _ ⟨i,rfl⟩
  exact .done (gDm hw h0 i)
 | cons g gs ih=>
  intro w S hw h0 hm hg hT
  have hgs:=λ x hx=>hg x (mem_cons_of_mem _ hx)
  have rd:=λ i=>gDm hw h0 i
  have stay:gv m w g∈S→Sol Z0 m T (g :: gs).length S:=λ h=>
   (ih (w ++ [gv m w g]) S (λ x hx=>by
    simp only [mem_append,mem_singleton] at hx
    rcases hx with hx|rfl
    . exact hw x hx
    . exact h) h0 hm hgs hT).mono (by simp) subset_rfl
  have go:Sol Z0 m T gs.length (insert (gv m w g) S):=ih (w ++ [gv m w g]) _ (λ x hx=>by
   simp only [mem_append,mem_singleton] at hx
   rcases hx with hx|rfl
   . exact Or.inr (hw x hx)
   . exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
  obtain ⟨hop,hlen⟩:=hg g List.mem_cons_self
  obtain ⟨o,l⟩:=g
  simp only [mem_insert_iff,Set.mem_singleton_iff] at hop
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
lemma gv_sub {w:List ℕ} (hw:∀x∈w,x&&&m=x) (g:Gate):gv m w g&&&m=gv m w g:=by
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
 . rw [and_neg (Nat.and_self m),rd]
 . simp
lemma ex_sub {gs:List Gate}:∀{w:List ℕ},(∀x∈w,x&&&m=x)→∀x∈ex m gs w,x&&&m=x:=by
 induction gs with
 | nil=>intro w hw;exact hw
 | cons g gs ih=>
  intro w hw
  refine ih (w:=w ++ [gv m w g]) λ x hx=>?_
  simp only [mem_append,mem_singleton] at hx
  rcases hx with hx|rfl
  . exact hw x hx
  . exact gv_sub m hw g
lemma getD_map (w:List ℕ) (b i:ℕ):(w.map (λ x=>x.testBit b)).getD i false=(w.getD i 0).testBit b:=by
 rw [getD_eq_getElem?_getD,getD_eq_getElem?_getD,getElem?_map]
 cases w[i]?<;>simp
lemma gv_bit {b:ℕ} (hb:m.testBit b=true) (w:List ℕ) (g:Gate)
 (hg:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤2):
 (gv m w g).testBit b=g.op.eval (g.inputs.map λ i=>(w.map (λ x=>x.testBit b)).getD i false):=by
 have e1:∀l,GateOp.and.eval l=l.all id:=λ _=>rfl
 have e2:∀l,GateOp.or.eval l=l.any id:=λ _=>rfl
 have e3:∀l,GateOp.not.eval l=!(l.headD false):=λ _=>rfl
 obtain ⟨o,l⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [getD_map]
 simp only [mem_insert_iff,Set.mem_singleton_iff] at hop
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
  gs.foldl (λ w g=>w ++ [g.op.eval (g.inputs.map λ i=>w.getD i false)]) (w.map (λ x=>x.testBit b)):=by
 induction gs with
 | nil=>intro w _;rfl
 | cons g gs ih=>
  intro w hg
  rw [List.foldl_cons,← gv_bit m hb w g (hg g List.mem_cons_self)]
  have:=ih (w ++ [gv m w g]) (λ x hx=>hg x (mem_cons_of_mem _ hx))
  rw [map_append] at this
  exact this
end circuit
def f (x:Fin 6→Bool):Bool:=(((((((((((x 0&&x 1)&&x 2)||((x 0&&x 1)&&x 3))||((x 0&&x 2)&&x 3))||((x 1&&x 2)&&x 3))||((x 0&&x 1)&&x 4))||((x 0&&x 3)&&x 4))||((x 0&&x 1)&&x 5))||((x 0&&x 2)&&x 5))||(((x 1&&x 2)&&x 4)&&x 5))||(((x 1&&x 3)&&x 4)&&x 5))
def EF:ℕ:=(((((((((((rawP.getD 0 0&&&rawP.getD 1 0)&&&rawP.getD 2 0)|||((rawP.getD 0 0&&&rawP.getD 1 0)&&&rawP.getD 3 0))|||((rawP.getD 0 0&&&rawP.getD 2 0)&&&rawP.getD 3 0))|||((rawP.getD 1 0&&&rawP.getD 2 0)&&&rawP.getD 3 0))|||((rawP.getD 0 0&&&rawP.getD 1 0)&&&rawP.getD 4 0))|||((rawP.getD 0 0&&&rawP.getD 3 0)&&&rawP.getD 4 0))|||((rawP.getD 0 0&&&rawP.getD 1 0)&&&rawP.getD 5 0))|||((rawP.getD 0 0&&&rawP.getD 2 0)&&&rawP.getD 5 0))|||(((rawP.getD 1 0&&&rawP.getD 2 0)&&&rawP.getD 4 0)&&&rawP.getD 5 0))|||(((rawP.getD 1 0&&&rawP.getD 3 0)&&&rawP.getD 4 0)&&&rawP.getD 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok:EF&&&mz 0=tz 0:=by decide +kernel
lemma rawP_len:rawP.length=6:=rfl
lemma row_list (b:ℕ):ofFn (λ v:Fin 6=>(rawP.getD v.val 0).testBit b)=rawP.map (λ x=>x.testBit b):=by
 apply List.ext_getElem
 . simp [rawP_len]
 . intro i h1 h2
   have:i < rawP.length:=by simpa using h2
   rw [List.getElem_ofFn,List.getElem_map,getD_eq_getElem?_getD,getElem?_eq_getElem this];rfl
lemma f_bit (k:ℕ):EF.testBit k=f (λ v:Fin 6=>(rawP.getD v.val 0).testBit k):=by
 simp only [f,EF,testBit_or,testBit_and]
 rfl
theorem bridge (D:PEqualNP.CircuitLowerBounds.Circuit) (hD:PEqualNP.MetaComplexity.FanInTwo D)
 (hf:∀y:Fin 6→Bool,D.eval (ofFn y)=f y):
 Sol Z0 (mz 0) (tz 0) D.size (C (mz 0) (WZ [] 0)):=by
 obtain ⟨gates,out⟩:=D
 let row:ℕ→Fin 6→Bool:=λ k v=>(rawP.getD v.val 0).testBit k
 let init:List ℕ:=rawP.map (·&&&mz 0)
 have hinit_sub:∀x∈init,x&&&mz 0=x:=by
  intro x hx
  simp only [init,mem_map] at hx
  obtain ⟨w,_,rfl⟩:=hx
  rw [Nat.and_assoc,Nat.and_self]
 have hinit_mem:∀x∈init,x∈C (mz 0) (WZ [] 0):=by
  intro x hx
  simp only [init,mem_map] at hx
  obtain ⟨w,hw,rfl⟩:=hx
  exact Or.inl ⟨w,by simp [rawL,hw],rfl⟩
 have hinit_bits:∀k,(mz 0).testBit k=true -> init.map (λ x=>x.testBit k)=ofFn (row k):=by
  intro k hk
  simp only [init,map_map,Function.comp_def,testBit_and,hk,Bool.and_true]
  rw [row_list]
 have hout:(ex (mz 0) gates init).getD out 0=tz 0:=by
  rw [← EF_ok]
  have hsub:∀x∈ex (mz 0) gates init,x&&&mz 0=x:=ex_sub (mz 0) hinit_sub
  have hsub':=gDm (S:={x|x&&&mz 0=x}) hsub (by simp) out
  apply eq_of_testBit_eq;intro k
  have e1:=congrArg (λ x=>x.testBit k) hsub'
  simp only [testBit_and] at e1
  rw [← e1,testBit_and]
  cases hk:(mz 0).testBit k with
  | false=>simp
  | true=>
   simp only [Bool.and_true]
   rw [← getD_map,ex_bit (mz 0) hk gates init hD,hinit_bits k hk]
   have h:=hf (row k)
   change (gates.foldl (λ w g=>w ++ [g.op.eval (g.inputs.map λ i=>w.getD i false)])
    (ofFn (row k))).getD out false=f (row k) at h
   rw [h]
   exact (f_bit k).symm
 exact ex_sol (mz 0) gates init (C (mz 0) (WZ [] 0))
  hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
  hD ⟨out,hout⟩
lemma ex_sol_not {T:ℕ} (m:ℕ) (gs:List Gate):∀(w:List ℕ) (S:Set ℕ),
 (∀x∈w,x∈S) -> 0∈S -> m∈S →
 (∀g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤2) →
 (∃g∈gs,g.op=GateOp.not) →
 (∃i,(ex m gs w).getD i 0=T) →
 Sol Z0 m T (gs.length-1) S∨∃t,1≤t∧∃S0:Finset ℕ,(S0:Set ℕ)⊆S∧Live Z0 m T gs.length t S0:=by
 induction gs with
 | nil=>intro _ _ _ _ _ _ hnot;simp at hnot
 | cons g gs ih=>
  intro w S hw h0 hm hg hnot hT
  have hgs:=λ x hx=>hg x (mem_cons_of_mem _ hx)
  have rd:=λ i=>gDm hw h0 i
  have hwm_stay:gv m w g∈S→∀x∈w ++ [gv m w g],x∈S:=λ h x hx=>by
   simp only [mem_append,mem_singleton] at hx;rcases hx with hx|rfl;exact hw x hx;exact h
  have hwm_ins:∀x∈w ++ [gv m w g],x∈insert (gv m w g) S:=λ x hx=>by
   simp only [mem_append,mem_singleton] at hx;rcases hx with hx|rfl;exact Or.inr (hw x hx);exact Or.inl rfl
  obtain ⟨hop,hlen⟩:=hg g List.mem_cons_self
  obtain ⟨o,l⟩:=g
  simp only [mem_insert_iff,Set.mem_singleton_iff] at hop
  rcases hop with rfl|rfl|rfl
  . have hnot':∃g'∈gs,g'.op=GateOp.not:=by
     rcases hnot with ⟨g',hg',ho⟩;simp only [mem_cons] at hg';rcases hg' with rfl|hg';simp at ho;exact ⟨g',hg',ho⟩
    match l with
    | []=>exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.and,[]⟩]) S (hwm_stay hm) h0 hm hgs hT)
    | [i]=>exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.and,[i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
    | i :: j :: _=>
     rcases ih (w ++ [gv m w ⟨.and,i :: j :: _⟩]) (insert (op false (w.getD i 0) (w.getD j 0)) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hnot' hT with hs|⟨t,ht,S1,hS1,hl1⟩
     . exact Or.inl ((Sol.bi (d:=false) (rd i) (rd j) (al0 _ _ _) hs).mono (by cases gs<;>simp at hnot' ⊢) subset_rfl)
     . by_cases hz:op false (w.getD i 0) (w.getD j 0)∈S1
       . by_cases hab:w.getD i 0=w.getD j 0
         . have hsub:(S1:Set ℕ)⊆S:=λ x hx=>(hS1 hx).elim (λ e=>by subst e;rw [hab,op_self];exact rd j) id
           exact Or.inl (hl1.sol.mono le_rfl hsub)
         . refine Or.inr ⟨t,ht,insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op false (w.getD i 0) (w.getD j 0)))),?_,Live.bi hab (al0 _ _ _) (by rwa [insert_erase hz])⟩
           intro x hx;simp at hx;rcases hx with rfl|rfl|⟨h1,h2⟩;exact rd i;exact rd j;exact (hS1 h1).resolve_left h2
       . exact Or.inl (hl1.sol.mono le_rfl (λ x hx=>(hS1 hx).resolve_left (λ e=>hz (e▸hx))))
  . have hnot':∃g'∈gs,g'.op=GateOp.not:=by
     rcases hnot with ⟨g',hg',ho⟩;simp only [mem_cons] at hg';rcases hg' with rfl|hg';simp at ho;exact ⟨g',hg',ho⟩
    match l with
    | []=>exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.or,[]⟩]) S (hwm_stay h0) h0 hm hgs hT)
    | [i]=>exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.or,[i]⟩]) S (hwm_stay (rd i)) h0 hm hgs hT)
    | i :: j :: _=>
     rcases ih (w ++ [gv m w ⟨.or,i :: j :: _⟩]) (insert (op true (w.getD i 0) (w.getD j 0)) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hnot' hT with hs|⟨t,ht,S1,hS1,hl1⟩
     . exact Or.inl ((Sol.bi (d:=true) (rd i) (rd j) (al0 _ _ _) hs).mono (by cases gs<;>simp at hnot' ⊢) subset_rfl)
     . by_cases hz:op true (w.getD i 0) (w.getD j 0)∈S1
       . by_cases hab:w.getD i 0=w.getD j 0
         . have hsub:(S1:Set ℕ)⊆S:=λ x hx=>(hS1 hx).elim (λ e=>by subst e;rw [hab,op_self];exact rd j) id
           exact Or.inl (hl1.sol.mono le_rfl hsub)
         . refine Or.inr ⟨t,ht,insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op true (w.getD i 0) (w.getD j 0)))),?_,Live.bi hab (al0 _ _ _) (by rwa [insert_erase hz])⟩
           intro x hx;simp at hx;rcases hx with rfl|rfl|⟨h1,h2⟩;exact rd i;exact rd j;exact (hS1 h1).resolve_left h2
       . exact Or.inl (hl1.sol.mono le_rfl (λ x hx=>(hS1 hx).resolve_left (λ e=>hz (e▸hx))))
  . match l with
    | []=>exact Or.inl (ex_sol m gs (w ++ [gv m w ⟨.not,[]⟩]) S (hwm_stay hm) h0 hm hgs hT)
    | i :: _=>
     have go:=ex_sol m gs (w ++ [gv m w ⟨.not,i :: _⟩]) (insert (w.getD i 0^^^m) S) hwm_ins (Or.inr h0) (Or.inr hm) hgs hT
     obtain ⟨k,hk,t,S1,hS1,hl1⟩:=go.live
     by_cases hz:w.getD i 0^^^m∈S1
     . have hsub:((insert (w.getD i 0) (S1.erase (w.getD i 0^^^m)):Finset ℕ):Set ℕ)⊆S:=by
        intro x hx;simp at hx;rcases hx with rfl|⟨h1,h2⟩;exact rd i;exact (hS1 h1).resolve_left h2
       have hlu:Live Z0 m T (k+1) (t+1) (insert (w.getD i 0) (S1.erase (w.getD i 0^^^m))):=Live.un (by rwa [insert_erase hz])
       by_cases hkeq:k=gs.length
       . subst hkeq;exact Or.inr ⟨t+1,by omega,_,hsub,hlu⟩
       . exact Or.inl (hlu.sol.mono (by simp;omega) hsub)
     . exact Or.inl (hl1.sol.mono (by simp;omega) (λ x hx=>(hS1 hx).resolve_left (λ e=>hz (e▸hx))))
theorem bridge_not (gates:List Gate) (o:ℕ) (hD:FanInTwo ⟨gates,o⟩) (hnot:∃g∈gates,g.op=GateOp.not)
 (hf:∀y:Fin 6→Bool,Circuit.eval ⟨gates,o⟩ (ofFn y)=f y):
 Sol Z0 (mz 0) (tz 0) (gates.length-1) (C (mz 0) (WZ [] 0)) ∨
 ∃t,1≤t∧∃S0:Finset ℕ,(S0:Set ℕ)⊆C (mz 0) (WZ [] 0)∧Live Z0 (mz 0) (tz 0) gates.length t S0:=by
 let row:ℕ→Fin 6→Bool:=λ k v=>(rawP.getD v.val 0).testBit k
 let init:List ℕ:=rawP.map (·&&&mz 0)
 have hinit_sub:∀x∈init,x&&&mz 0=x:=by intro x hx;simp only [init,mem_map] at hx;obtain ⟨w,_,rfl⟩:=hx;rw [Nat.and_assoc,Nat.and_self]
 have hinit_mem:∀x∈init,x∈C (mz 0) (WZ [] 0):=by intro x hx;simp only [init,mem_map] at hx;obtain ⟨w,hw,rfl⟩:=hx;exact Or.inl ⟨w,by simp [rawL,hw],rfl⟩
 have hinit_bits:∀k,(mz 0).testBit k=true -> init.map (λ x=>x.testBit k)=ofFn (row k):=by intro k hk;simp only [init,map_map,Function.comp_def,testBit_and,hk,Bool.and_true];rw [row_list]
 have hout:(ex (mz 0) gates init).getD o 0=tz 0:=by
  rw [← EF_ok]
  have hsub:∀x∈ex (mz 0) gates init,x&&&mz 0=x:=ex_sub (mz 0) hinit_sub
  have hsub':=gDm (S:={x|x&&&mz 0=x}) hsub (by simp) o
  apply eq_of_testBit_eq;intro k
  have e1:=congrArg (λ x=>x.testBit k) hsub'
  simp only [testBit_and] at e1;rw [← e1,testBit_and]
  cases hk:(mz 0).testBit k with
  | false=>simp
  | true=>
   simp only [Bool.and_true];rw [← getD_map,ex_bit (mz 0) hk gates init hD,hinit_bits k hk]
   have h:=hf (row k)
   change (gates.foldl (λ w g=>w ++ [g.op.eval (g.inputs.map λ i=>w.getD i false)]) (ofFn (row k))).getD o false=f (row k) at h
   rw [h];exact (f_bit k).symm
 exact ex_sol_not (mz 0) gates init (C (mz 0) (WZ [] 0)) hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl)) hD hnot ⟨o,hout⟩
section sixin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target:(Fin 6→Bool)→Bool:=λ x=>Nat.testBit (4008241320*2 ^ 32+3934840960) (∑ i:Fin 6,if x i then 2 ^ (i:ℕ) else 0)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem f_target:∀x:Fin 6→Bool,f x=target x:=by decide +kernel
def witness:Circuit:=
 ⟨[⟨.and,[0,1]⟩,⟨.and,[6,2]⟩,⟨.or,[7,3]⟩,⟨.or,[6,2]⟩,⟨.or,[0,5]⟩,⟨.or,[8,5]⟩,⟨.and,[0,11]⟩,⟨.and,[4,10]⟩,⟨.and,[8,13]⟩,⟨.or,[9,14]⟩,⟨.or,[8,13]⟩,⟨.and,[1,16]⟩,⟨.or,[12,17]⟩,⟨.and,[18,15]⟩],19⟩
theorem witness_mono:Monotone2 witness:=by
 simp [Monotone2,witness]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem witness_eval:∀x:Fin 6→Bool,witness.eval (ofFn x)=target x:=by decide +kernel
theorem solve (s:ℕ) (h:HasCircuitSize 6 target s):
 ∃D:Circuit,Monotone2 D∧D.size≤s∧∀x:Fin 6→Bool,D.eval (ofFn x)=target x:=by
 obtain ⟨⟨gates,o⟩,fits,size,computes⟩:=h
 have hsz:Circuit.size ⟨gates,o⟩=gates.length:=rfl
 have hws:witness.size=14:=rfl
 have hf:∀y:Fin 6→Bool,Circuit.eval ⟨gates,o⟩ (ofFn y)=f y:=λ y=>(computes y).trans (f_target y).symm
 by_cases hnot:∃g∈gates,g.op=GateOp.not
 . have hge:14≤gates.length:=by
    by_contra hlt
    by_cases hlt2:gates.length < 13
    . exact iroot gates.length hlt2 (bridge ⟨gates,o⟩ fits hf)
    . have heq:gates.length=13:=by omega
      rcases bridge_not gates o fits hnot hf with hsol|⟨t,ht1,S0,hS0,hl0⟩
      . exact iroot (gates.length-1) (by omega) hsol
      . rw [heq] at hl0;exact iroot_pos ht1 hS0 hl0
   exact ⟨witness,witness_mono,by omega,witness_eval⟩
 . refine ⟨⟨gates,o⟩,λ g hg=>?_,size,computes⟩
   obtain ⟨ho,hl⟩:=fits g hg
   change g.op=GateOp.and∨g.op=GateOp.or∨g.op=GateOp.not at ho
   have hmono:g.op=GateOp.and∨g.op=GateOp.or:=by
    rcases ho with h|h|h
    . exact Or.inl h
    . exact Or.inr h
    . exact (hnot ⟨g,hg,h⟩).elim
   exact ⟨hmono,hl⟩
end sixin
end PEqualNP.Outside.L_meta_89155
theorem PEqualNP.Outside.L_meta_89155 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241320 * 2 ^ 32 + 3934840960) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241320 * 2 ^ 32 + 3934840960) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
 exact PEqualNP.Outside.L_meta_89155.solve
