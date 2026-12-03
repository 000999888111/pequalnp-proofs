import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_125270__k14
abbrev I:=Finset
abbrev J:=Bool
abbrev Y:=List
abbrev A1:=@Finset.card_insert_of_notMem
abbrev A2:=@Nat.eq_of_beq_eq_true
abbrev A3:=@Nat.testBit_and
abbrev A4:=@Finset.mem_insert
abbrev A5:=@Or.inr
abbrev A6:=@Or.inl
abbrev A7:=@Nat.eq_of_testBit_eq
abbrev A8:=@List.mem_cons
abbrev A9:=@List.mem_singleton
abbrev B1:=@Bool.cond_true
abbrev B2:=@Bool.cond_false
abbrev B3:=@Bool.and_eq_true
abbrev B4:=@Finset.insert_eq_of_mem
abbrev B5:=@Bool.eq_false_iff
abbrev B6:=@List.map_cons
abbrev B7:=@Nat.testBit_xor
abbrev B8:=@List.pairwise_cons
abbrev B9:=@List.mem_filter
abbrev C0:=@List.nodup_cons
abbrev C1:=@Nat.ble_eq_true_of_le
abbrev C2:=@Finset.card_insert_le
abbrev C3:=@Ne.symm
abbrev C4:=@List.mem_map_of_mem
abbrev C5:=@List.filter_cons
abbrev C6:=@Finset.filter_insert
abbrev C7:=@List.mem_append
abbrev C8:=@Nat.testBit_or
abbrev C9:=@Nat.testBit_shiftRight
abbrev D0:=@List.flatMap_cons
abbrev D1:=@List.pairwise_map
abbrev D2:=@Bool.not_eq_false
abbrev D3:=@List.mem_map
abbrev D4:=@Nat.exists_testBit_of_ne_zero
abbrev D5:=@Finset.insert_erase
abbrev D6:=@List.not_mem_nil
abbrev D7:=@List.mem_cons_of_mem
abbrev D8:=@Set.mem_insert_iff
abbrev D9:=@Nat.le_of_ble_eq_true
abbrev E0:=@ite_eq_left
abbrev E1:=@Finset.insert_comm
abbrev E2:=@Bool.or_eq_true
abbrev E3:=@List.filter_sublist
abbrev E4:=@List.all_eq_true
abbrev E5:=@List.mem_of_mem_filter
abbrev E6:=@Finset.coe_insert
abbrev E7:=@Nat.and_comm
abbrev E8:=@Bool.false_eq_true
abbrev E9:=@Nat.and_assoc
abbrev F1:=@ite_eq_right
abbrev F2:=@Nat.beq_refl
abbrev F3:=@decide_eq_true_eq
abbrev F4:=@List.mem_toFinset
abbrev F5:=@Bool.not_eq_true'
abbrev F6:=@Nat.zero_testBit
abbrev F7:=@Set.insert_subset_insert
abbrev F8:=@Finset.mem_coe
abbrev F9:=@List.mem_append_left
abbrev G0:=@List.length_map
abbrev G1:=@or_false
abbrev G2:=@Finset.card_le_card
abbrev G3:=@Set.subset_union_right
abbrev G4:=@List.length_cons
abbrev G5:=@not_false_eq_true
abbrev G6:=@Nat.beq_eq
abbrev G7:=@Bool.and_true
abbrev G8:=@Finset.mem_erase
abbrev G9:=@Nat.eq_zero_or_pos
abbrev H0:=@List.mem_cons_self
abbrev H1:=@false_or
abbrev H2:=@List.mem_append_right
abbrev H3:=@List.append_assoc
abbrev H4:=@Nat.testBit_two_pow_mul_add
abbrev H5:=@Finset.filter_subset_filter
abbrev H6:=@Finset.subset_insert
abbrev H7:=@Bool.true_and
abbrev H8:=@subset_rfl
abbrev H9:=@Nat.testBit_mod_two_pow
abbrev J0:=@Bool.not_true
abbrev J1:=@List.map_append
abbrev J2:=@Nat.and_self
abbrev J3:=@List.toFinset_card_of_nodup
abbrev J4:=@Finset.ext
abbrev J5:=@List.ne_nil_of_mem
abbrev J6:=@Set.subset_insert
abbrev J7:=@List.nodup_append
abbrev J8:=@ite_false
abbrev J9:=@List.any_eq_true
abbrev K0:=@Nat.testBit_div_two_pow
abbrev K1:=@Nat.testBit_lt_two_pow
abbrev K2:=@List.mem_range
abbrev K3:=@List.perm_iff_count
variable {R:ℕ->ℕ}
def op (d:Bool)(a b:ℕ):ℕ:=bif d then a|||b else a&&&b
lemma g6 (d:J)(a b:ℕ):op d a b=op d b a:=by cases d<;>simp[op,E7,Nat.or_comm]
lemma b5 (d:J)(a b i:ℕ):(op d a b).testBit i = bif d then a.testBit i||b.testBit i else a.testBit i&&b.testBit i:=by cases d<;>simp[op]
lemma bh (d:J)(a:ℕ):op d a a=a:=by cases d<;>simp[op]
def Al (R:ℕ->ℕ)(d:Bool)(a b:ℕ):Prop:=(R a&&&R b)≤ (bif d then 1 else 0)
lemma Al.symm {d:J}{a b:ℕ}(h:Al R d a b):Al R d b a:=by unfold Al at *;rwa[E7]
def Z0 : ℕ->ℕ:=λ_=>0
lemma rs (d:J)(a b:ℕ):Al Z0 d a b:=by simp[Al,Z0]
inductive Sol (R:ℕ->ℕ) (m T:ℕ):ℕ->Set ℕ->Prop
 | done {q:ℕ} {S:Set ℕ}:T∈S->Sol R m T q S
 | un {q:ℕ} {S:Set ℕ} {a:ℕ}:a∈S->Sol R m T q (insert (a^^^m) S)->Sol R m T (q+1) S
 | bi {q:ℕ} {S:Set ℕ} {d:Bool} {a b:ℕ}:a∈S->b∈S->Al R d a b ->
   Sol R m T q (insert (op d a b) S)->Sol R m T (q+1) S
lemma Sol.mono {m T q:ℕ}{S:Set ℕ}(h:Sol R m T q S) : ∀ {q':ℕ} {S':Set ℕ},q≤ q'->S⊆S'->Sol R m T q' S':=by
 induction h with
 | done h=>intro q' S' _ hs;exact .done (hs h)
 | un h _ ih =>intro q' S' hq hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .un (hs h) (ih (by omega) (F7 hs))
 | bi h1 h2 ha _ ih =>intro q' S' hq hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .bi (hs h1) (hs h2) ha (ih (by omega) (F7 hs))
lemma Sol.rel {R':ℕ->ℕ}{m T q:ℕ}{S:Set ℕ}(h:Sol R m T q S)(e:∀ d a b,Al R d a b->Al R' d a b):Sol R' m T q S:=by
 induction h with
 | done h=>exact .done h
 | un h _ ih=>exact .un h ih
 | bi h1 h2 ha _ ih=>exact .bi h1 h2 (e _ _ _ ha) ih
inductive Steps (m T:ℕ):ℕ->ℕ->Set ℕ->Prop
 | done {S}:T∈S->Steps m T 0 0 S
 | un {q u S a}:a∈S->Steps m T q u (insert (a^^^m) S)->Steps m T (q+1) (u+1) S
 | bi {q u S d a b}:a∈S->b∈S->Steps m T q u (insert (op d a b) S)->Steps m T (q+1) u S
lemma Steps.widen {m T q u S}(h:Steps m T q u S) : ∀ {S'},S⊆S'->Steps m T q u S':=by
 induction h with
 | done h=>intro _ hs;exact .done (hs h)
 | un ha _ ih=>intro _ hs;exact .un (hs ha) (ih (F7 hs))
 | bi ha hb _ ih=>intro _ hs;exact .bi (hs ha) (hs hb) (ih (F7 hs))
lemma Steps.sol {m T q u S}(h:Steps m T q u S):Sol Z0 m T q S:=by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb (rs _ _ _) ih
def a0 (m T k t:ℕ)(S:Set ℕ):Prop := ∀ q u,u≤ t->q< k->q+t≤ k+u->¬ Steps m T q u S
lemma a0.mono {m T k t:ℕ}{S S':Set ℕ}(h:a0 m T k t S')(d:S⊆S'):a0 m T k t S :=
 λ q u hu hq hqt st=>h q u hu hq hqt (st.widen d)
inductive Live (R:ℕ->ℕ) (m T:ℕ):ℕ->ℕ->Finset ℕ->Prop
 | stop:Live R m T 0 0 {T}
 | un {k t:ℕ} {a:ℕ} {U:Finset ℕ}:Live R m T k t (insert (a^^^m) U) ->
   Live R m T (k+1) (t+1) (insert a U)
 | bi {k t:ℕ} {d:Bool} {a b:ℕ} {U:Finset ℕ}:a≠b->Al R d a b->Live R m T k t (insert (op d a b) U) ->
   Live R m T (k+1) t (insert a (insert b U))
lemma Live.sol {m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):Sol Z0 m T k (S:Set ℕ):=by
 induction h with
 | stop=>exact .done (by simp)
 | @un k t a U _ ih =>refine .un (a:=a) (by simp) (ih.mono le_rfl ?_);intro x hx;simp at hx⊢;grind
 | @bi k t d a b U _ _ _ ih =>refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (rs _ _ _) (ih.mono le_rfl ?_);intro x hx;simp at hx⊢;grind
lemma Live.steps {m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):Steps m T k t (S:Set ℕ):=by
 induction h with
 | stop=>exact .done (by simp)
 | @un k t a U _ ih =>refine .un (a:=a) (by simp) (ih.widen ?_);intro x hx;simp at hx⊢;grind
 | @bi k t d a b U _ _ _ ih =>refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (ih.widen ?_);intro x hx;simp at hx⊢;grind
lemma Sol.live {m T q:ℕ}{S:Set ℕ}(h:Sol R m T q S) : ∃ k≤ q,∃ t,∃ S0:I ℕ,(S0:Set ℕ)⊆S∧Live R m T k t S0:=by
 induction h with
 | @done q S h=>exact⟨0,by omega,0,{T},by simpa using h,.stop⟩
 | @un q S a ha _ ih =>
  obtain⟨k,hk,t,S1,hs,hl⟩:=ih
  by_cases hg:a^^^m∈S1
  · refine⟨k+1,by omega,t+1,insert a (S1.erase (a^^^m)),?_,.un (by rwa[D5 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    · exact ha
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
 | @bi q S d a b ha hb hal _ ih =>
  obtain⟨k,hk,t,S1,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  · by_cases f:a=b
    · subst f;rw[bh] at hs;exact⟨k,by omega,t,S1,λ x hx=>(hs hx).elim (λ e=>e ▸ ha) id,hl⟩
    refine⟨k+1,by omega,t,insert a (insert b (S1.erase (op d a b))),?_,.bi f hal (by rwa[D5 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    · exact ha
    · exact hb
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
def C (m:ℕ)(S:Set ℕ):Set ℕ:=S∪{0,m}
lemma v6 {m:ℕ}{S S':Set ℕ}(h:S⊆S'):C m S⊆C m S':=Set.union_subset_union_left _ h
lemma b4 (m:ℕ)(S:Set ℕ):S⊆C m S:=Set.subset_union_left
def Un (m a:ℕ)(S S':Finset ℕ):Prop:=∃ U,S=insert a U∧S'=insert (a^^^m) U
def Bi (R:ℕ->ℕ)(d:Bool)(a b:ℕ)(S S':Finset ℕ):Prop := a≠b∧∃ U,S=insert a (insert b U)∧S'=insert (op d a b) U∧Al R d a b
lemma Un.live {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S') : Live R m T (k+1) (t+1) S:=by obtain⟨U,rfl,rfl⟩:=h;exact .un d
lemma Bi.live {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(n:Live R m T k t S') : Live R m T (k+1) t S:=by obtain⟨e,U,rfl,rfl,f⟩:=h;exact .bi e f n
lemma Bi.symm {a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S'):Bi R d b a S S':=by obtain⟨e,U,rfl,rfl,f⟩:=h;exact⟨e.symm,U,E1 _ _ _,by rw[g6],f.symm⟩
lemma Un.sub {m a:ℕ}{S S':I ℕ}(h:Un m a S S'):a∈S∧S'⊆insert (a^^^m) S:=by obtain⟨U,rfl,rfl⟩:=h;exact⟨by simp,Finset.insert_subset_insert _ (H6 _ _)⟩
lemma Bi.sub {a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S') : a∈S∧b∈S∧S'⊆insert (op d a b) S:=by obtain⟨_,U,rfl,rfl,_⟩:=h;refine⟨by simp,by simp,Finset.insert_subset_insert _ ?_⟩;intro x hx;simp[hx]
def Min (R:ℕ->ℕ)(m T k t:ℕ)(S:Finset ℕ):Prop:=Live R m T k t S∧a0 m T k t (C m S)
lemma Un.steps {m T a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:Steps m T q u (C m S')) : Steps m T (q+1) (u+1) (C m S):=by
 obtain⟨ha,d⟩:=h.sub;refine .un (a:=a) (b4 _ _ (by simpa using ha)) (e.widen ?_);intro x hx
 rcases hx with hx|hx
 · have:=d hx;simp at this
   rcases this with rfl|h'
   · exact A6 rfl
   · exact A5 (A6 h')
 · exact A5 (A5 hx)
lemma Bi.steps {m T a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(f:Steps m T q u (C m S')) : Steps m T (q+1) u (C m S):=by
 obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (a:=a) (b:=b) (b4 _ _ (by simpa using ha)) (b4 _ _ (by simpa using hb)) (f.widen ?_);intro x hx
 rcases hx with hx|hx
 · have:=e hx;simp at this
   rcases this with rfl|h'
   · exact A6 rfl
   · exact A5 (A6 h')
 · exact A5 (A5 hx)
lemma Un.min {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S')(e:a0 m T (k+1) (t+1) (C m S)):Min R m T k t S' :=
 ⟨d,λ q u hu hq hqt hs=>e (q+1) (u+1) (by omega) (by omega) (by omega) (h.steps hs)⟩
lemma Bi.min {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:Live R m T k t S')(f:a0 m T (k+1) t (C m S)):Min R m T k t S' :=
 ⟨e,λ q u hu hq hqt hs=>f (q+1) u hu (by omega) (by omega) (h.steps hs)⟩
lemma Un.fresh {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S')(e:a0 m T (k+1) (t+1) (C m S)):a^^^m∉C m S:=by
 intro hg;apply e k t (by omega) (by omega) (by omega);refine d.steps.widen λ x hx=>?_;have:=h.sub.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact A6 h'
lemma Bi.fresh {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:Live R m T k t S')(f:a0 m T (k+1) t (C m S)):op d a b∉C m S:=by
 intro hg;apply f k t le_rfl (by omega) (by omega);refine e.steps.widen λ x hx=>?_;have:=h.sub.2.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact A6 h'
lemma Min.size {m T:ℕ}:∀ {k t:ℕ} {S:I ℕ},Min R m T k t S->S.card+t≤ k+1∧t≤ k:=by
 intro k t S ⟨hl,hm⟩
 induction hl with
 | stop=>simp
 | @un k t a U hl ih =>have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have ih:=ih (hu.min hl hm).2;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (b4 _ _ (by simp[h]));have h1:=C2 a U;rw[A1 hf] at ih;omega
 | @bi k t d a b U hab hal hl ih =>have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have ih:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (b4 _ _ (by simp[h]));have h1:=C2 a (insert b U);have h2:=C2 b U;rw[A1 hf] at ih;omega
def jt (a n:ℕ)(X:Finset ℕ):Finset ℕ:=insert a (X.erase n)
lemma jv {m a n c:ℕ}{X X':I ℕ}(h:Un m c X X')(d:c≠n)(e:c^^^m≠n) : Un m c (jt a n X) (jt a n X'):=by obtain⟨U,rfl,rfl⟩:=h;refine⟨insert a (U.erase n),?_,?_⟩<;>ext x<;>simp[jt]<;>grind
lemma ju {a n b c:ℕ}{d:J}{X X':I ℕ}(h:Bi R d b c X X')(k:b≠n)(t:c≠n)(v:op d b c≠n):Bi R d b c (jt a n X) (jt a n X'):=by obtain⟨e,U,rfl,rfl,f⟩:=h;refine⟨e,insert a (U.erase n),?_,?_,f⟩<;>ext x<;>simp[jt]<;>grind
lemma cr {m a:ℕ}{X:I ℕ}(h:a^^^m∈X):Un m a (jt a (a^^^m) X) X :=
 ⟨X.erase (a^^^m),rfl,by rw[D5 h]⟩
lemma mg {m a:ℕ}{S S':I ℕ}(h:Un m a S S')(hn:a^^^m∉S):jt a (a^^^m) S'=S:=by obtain⟨U,rfl,rfl⟩:=h;simp at hn;simp[jt,hn.2]
lemma fv {m c n:ℕ}{X X':I ℕ}(h:Un m c X X')(hn:n∈X)(d:c≠n):n∈X':=by obtain⟨U,rfl,rfl⟩:=h;simp at hn⊢;exact A5 (hn.resolve_left (C3 d))
lemma el {b c n:ℕ}{d:J}{X X':I ℕ}(h:Bi R d b c X X')(hn:n∈X)(e:b≠n)(f:c≠n):n∈X':=by
 obtain⟨_,U,rfl,rfl,_⟩:=h;simp at hn⊢;rcases hn with h|h|h
 · exact absurd h.symm e
 · exact absurd h.symm f
 · exact A5 h
lemma jg {m T:ℕ}:∀ (k t:ℕ) (S:I ℕ),Min R m T k t S->2≤ S.card -> (∃ k0 d a b S1,k=k0+1∧Bi R d a b S S1∧Live R m T k0 t S1) ∨ (∃ k0 t0 a d c S1 S2,k=k0+2∧t=t0+1∧Un m a S S1∧Bi R d (a^^^m) c S1 S2∧Live R m T k0 t0 S2) ∨ (∃ k0 t0 a a' d S1 S2 S3,k=k0+3∧t=t0+2∧Un m a S S1∧a'≠a^^^m∧Un m a' S1 S2 ∧ Bi R d (a^^^m) (a'^^^m) S2 S3∧Live R m T k0 t0 S3):=by
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih =>
 intro t S hS hc;obtain⟨hl,hm⟩:=hS
 cases hl with
 | stop=>simp at hc
 | @bi k t d a b U hab hal hl=>exact A6 ⟨k,d,a,b,_,rfl,⟨hab,U,rfl,rfl,hal⟩,hl⟩
 | @un k t a U hl =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:=hu.fresh hl hm;have hn:a^^^m∉insert a U:=λ h=>hf (b4 _ _ (by simpa using h));have f:=hu.min hl hm;have q2:∀ c:ℕ,c^^^m^^^m=c:=λ c=>by simp
  have q3:2≤ (insert (a^^^m) U).card:=by have h1:=C2 a U;rw[A1 (λ h=>hn (by simp[h]))];omega
  generalize hS1:insert (a^^^m) U=S1 at *
  have n:a^^^m∈S1:=by rw[<-hS1];simp
  have h6:=mg hu hn
  have h8:∀ {c k2 t2 S2},Un m c S1 S2->Live R m T k2 t2 S2->k=k2+1->t=t2+1->c≠a^^^m∧c^^^m≠a^^^m:=by
   intro c k2 t2 S2 h2 hl2 hk ht';constructor
   · rintro rfl;have v:=h2.sub.2;rw[q2] at v;apply hm (k2+1) (t2+1) (by omega) (by omega) (by omega);refine .un (a:=a) (b4 _ _ (by simp)) (hl2.steps.widen λ x hx=>?_);have h3:=v hx;have h4:x∈insert a (insert (a^^^m) U):=by rw[hS1];exact h3
     simp at h4
     rcases h4 with rfl|rfl|h4
     · exact A5 (b4 _ _ (by simp))
     · exact A6 rfl
     · exact A5 (b4 _ _ (by simp[h4]))
   · intro e;exact h2.fresh hl2 (by rw[<-hk,<-ht'];exact f.2) (b4 _ _ (by rw[e];simpa using n))
  rcases ih k (by omega) t S1 f q3 with
   ⟨k0,d,x,y,S2,rfl,hb,hl2⟩|⟨k0,t0,c,d,y,S2,S3,rfl,rfl,h1,hb,hl2⟩ |
   ⟨k0,t0,c,c',d,S2,S3,S4,rfl,rfl,h1,hne,h2,hb,hl2⟩
  · by_cases hx:x=a^^^m
    · subst hx;exact A5 (A6 ⟨k0,t,a,d,y,S1,S2,rfl,rfl,hu,hb,hl2⟩)
    by_cases hy:y=a^^^m
    · subst hy;exact A5 (A6 ⟨k0,t,a,d,x,S1,S2,rfl,rfl,hu,hb.symm,hl2⟩)
    have hg:op d x y≠a^^^m:=λ e=>hb.fresh hl2 f.2 (b4 _ _ (by rw[e];simpa using n));refine A6 ⟨k0+1,d,x,y,jt a (a^^^m) S2,rfl,?_,?_⟩
    · rw[<-h6];exact ju hb hx hy hg
    · exact(cr (el hb n hx hy)).live hl2
  · have z:=hb.live hl2;obtain⟨n1,n2⟩:=h8 h1 z rfl rfl;have h5:=h1.min z f.2
    by_cases hy:y=a^^^m
    · subst hy;exact A5 (A5 ⟨k0,t0,a,c,d,S1,S2,S3,rfl,rfl,hu,n1,h1,hb.symm,hl2⟩)
    have h0:=fv h1 n n1;have hg:op d (c^^^m) y≠a^^^m:=λ e=>hb.fresh hl2 h5.2 (b4 _ _ (by rw[e];simpa using h0));refine A5 (A6 ⟨k0+1,t0+1,c,d,y,jt a (a^^^m) S2,jt a (a^^^m) S3,rfl,rfl,?_,ju hb n2 hy hg,?_⟩)
    · rw[<-h6];exact jv h1 n1 n2
    · exact(cr (el hb h0 n2 hy)).live hl2
  · have z:=hb.live hl2;have h9:=h2.live z;obtain⟨n1,n2⟩:=h8 h1 h9 rfl rfl;have h5:=h1.min h9 f.2;have h0:=fv h1 n n1;have q5:=h2.min z h5.2
    have n3:c'≠a^^^m:=by
     rintro rfl;have v:=h2.sub.2;rw[q2] at v;obtain⟨q4,h7⟩:=h1.sub
     have q0:c∈insert a U:=by
      have:c∈insert (a^^^m) U:=by rw[hS1];exact q4
      simp at this⊢;exact A5 (this.resolve_left n1)
     apply hm (k0+1+1+1) (t0+2) (by omega) (by omega) (by omega);refine .un (a:=a) (b4 _ _ (by simp)) (.un (a:=c) (A5 (b4 _ _ (by simpa using q0))) (z.steps.widen λ x hx=>?_))
     have h3:x=a∨x=c^^^m∨x∈S1:=by
      have:=v hx;simp at this
      rcases this with h|h
      · exact A6 h
      · have:=h7 h;simp at this;exact A5 this
     rcases h3 with rfl|rfl|h3
     · exact A5 (A5 (b4 _ _ (by simp)))
     · exact A6 rfl
     · rw[<-hS1] at h3;simp at h3
       rcases h3 with rfl|h3
       · exact A5 (A6 rfl)
       · exact A5 (A5 (b4 _ _ (by simp[h3])))
    have n4:c'^^^m≠a^^^m:=λ e=>h2.fresh z h5.2 (b4 _ _ (by rw[e];simpa using h0));have q1:=fv h2 h0 n3;have hg:op d (c^^^m) (c'^^^m)≠a^^^m:=λ e=>hb.fresh hl2 q5.2 (b4 _ _ (by rw[e];simpa using q1))
    refine A5 (A5 ⟨k0+1,t0+1,c,c',d,jt a (a^^^m) S2,jt a (a^^^m) S3,jt a (a^^^m) S4,rfl,rfl,?_,hne,
     jv h2 n3 n4,ju hb n2 n4 hg,?_⟩)
    · rw[<-h6];exact jv h1 n1 n2
    · exact(cr (el hb q1 n2 n4)).live hl2
lemma v7 (d:J)(a b n:ℕ):op d a b&&&n=op d (a&&&n) (b&&&n):=by
 apply A7;intro i
 cases d<;>simp[b5]<;>grind
lemma u7 {m n:ℕ}(hn:n&&&m=n)(a:ℕ):(a^^^m)&&&n=(a&&&n)^^^n:=by
 apply A7;intro i;have:=congrArg (λ x=>x.testBit i) hn;simp at this⊢
 grind
abbrev m7 (n x:ℕ):Prop:=x&&&n=0∨x&&&n=n
def Im (n:ℕ)(S:Finset ℕ):Set ℕ:=(λ x=>x&&&n) '' (S:Set ℕ)
lemma m8 {n x:ℕ}{S:I ℕ}(h:x∈S):x&&&n∈C n (Im n S):=A6 ⟨x,by simpa using h,rfl⟩
lemma jz {n x:ℕ}{S:Set ℕ}(h:m7 n x):x&&&n∈C n S:=by rcases h with h|h<;>simp[C,h]
lemma eg {m n a:ℕ}(hn:n&&&m=n):m7 n (a^^^m) ↔ m7 n a:=by
 unfold m7;rw[u7 hn];constructor
 · rintro (h|h)
   · right;have:=congrArg (·^^^n) h;simpa using this
   · left;have:=congrArg (·^^^n) h;simpa using this
 · rintro (h|h)<;>simp[h]
lemma jq {n a b:ℕ}(d:J)(e:m7 n a) : op d a b&&&n=0∨op d a b&&&n=n∨op d a b&&&n=b&&&n:=by
 rw[v7]
 rcases e with h|h<;>rw[h]<;>cases d
 · left;simp[op]
 · right;right;simp[op]
 · right;right;apply A7;intro i;simp[op]
 · right;left;apply A7;intro i;simp[op]
lemma kr {n a b:ℕ}(d:J)(e:m7 n a)(hb:m7 n b):m7 n (op d a b):=by
 rcases jq (b:=b) d e with h|h|h
 · exact A6 h
 · exact A5 h
 · unfold m7 at hb⊢;rw[h];exact hb
lemma cn {n a b:ℕ}{S:I ℕ}(d:J)(h:m7 n a∨m7 n b)(f:a∈S)(hb:b∈S) : op d a b&&&n∈C n (Im n S):=by
 rcases h with h|h
 · rcases jq (b:=b) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact m8 hb
 · rw[g6]
   rcases jq (b:=a) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact m8 f
lemma k8 {n g:ℕ}{S S':I ℕ}{Q:Set ℕ}(h:S'⊆insert g S)(hg:g&&&n∈Q)(d:C n (Im n S)⊆Q):C n (Im n S')⊆Q:=by
 rintro x (⟨y,hy,rfl⟩|hx)
 · have:=h hy;simp at this
   rcases this with rfl|h'
   · exact hg
   · exact d (m8 h')
 · exact d (A5 hx)
inductive SolB (m T:ℕ):ℕ->ℕ->Set ℕ->Prop
 | done {q u:ℕ} {S:Set ℕ}:T∈S->SolB m T q u S
 | un {q u:ℕ} {S:Set ℕ} {a:ℕ}:a∈S->SolB m T q u (insert (a^^^m) S)->SolB m T (q+1) (u+1) S
 | bi {q u:ℕ} {S:Set ℕ} {d:Bool} {a b:ℕ}:a∈S->b∈S ->
   SolB m T q u (insert (op d a b) S)->SolB m T (q+1) u S
lemma SolB.mono {m T q u:ℕ}{S:Set ℕ}(h:SolB m T q u S) : ∀ {q' u':ℕ} {S':Set ℕ},q≤ q'->u≤ u'->S⊆S'->SolB m T q' u' S':=by
 induction h with
 | done h=>intro q' u' S' _ _ hs;exact .done (hs h)
 | un h _ ih =>intro q' u' S' hq hu hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;obtain⟨v,rfl⟩:∃ v,u'=v+1:=⟨u' - 1,by omega⟩;exact .un (hs h) (ih (by omega) (by omega) (F7 hs))
 | bi h1 h2 _ ih =>intro q' u' S' hq hu hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .bi (hs h1) (hs h2) (ih (by omega) hu (F7 hs))
lemma Steps.solB {m T q u S}(h:Steps m T q u S):SolB m T q u S:=by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb ih
lemma SolB.live {m T q u:ℕ}{S:Set ℕ}(h:SolB m T q u S) : ∃ k≤ q,∃ t≤ u,∃ S0:I ℕ,(S0:Set ℕ)⊆S∧Live Z0 m T k t S0:=by
 induction h with
 | @done q u S h=>exact⟨0,by omega,0,by omega,{T},by simpa using h,.stop⟩
 | @un q u S a ha _ ih =>
  obtain⟨k,hk,t,ht,S1,hs,hl⟩:=ih
  by_cases hg:a^^^m∈S1
  · refine⟨k+1,by omega,t+1,by omega,insert a (S1.erase (a^^^m)),?_,.un (by rwa[D5 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    · exact ha
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,by omega,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
 | @bi q u S d a b ha hb _ ih =>
  obtain⟨k,hk,t,ht,S1,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  · by_cases f:a=b
    · subst f;rw[bh] at hs;exact⟨k,by omega,t,ht,S1,λ x hx=>(hs hx).elim (λ e=>e ▸ ha) id,hl⟩
    refine⟨k+1,by omega,t,ht,insert a (insert b (S1.erase (op d a b))),?_,.bi f (rs _ _ _) (by rwa[D5 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    · exact ha
    · exact hb
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,ht,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
lemma SolB.sol {m T q u:ℕ}{S:Set ℕ}(h:SolB m T q u S):Sol Z0 m T q S:=by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb (rs _ _ _) ih
lemma Live.t_le {m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):t≤ k:=by induction h<;>omega
section proj
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.im {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:SolB n (T&&&n) q u (C n (Im n S'))) : SolB n (T&&&n) (q+1) (u+1) (C n (Im n S)):=by obtain⟨ha,d⟩:=h.sub;refine .un (m8 ha) (e.mono le_rfl le_rfl (k8 d ?_ (J6 _ _)));rw[u7 hn];exact A6 rfl
omit hn in
lemma Bi.im {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(f:SolB n (T&&&n) q u (C n (Im n S'))) : SolB n (T&&&n) (q+1) u (C n (Im n S)):=by obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (m8 ha) (m8 hb) (f.mono le_rfl le_rfl (k8 e ?_ (J6 _ _)));rw[v7];exact A6 rfl
lemma Un.kill {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(d:m7 n a)(e:SolB n (T&&&n) q u (C n (Im n S'))) : SolB n (T&&&n) q (u+1) (C n (Im n S)) :=
 e.mono le_rfl (Nat.le_succ u) (k8 h.sub.2 (jz ((eg hn).2 d)) H8)
omit hn in
lemma Bi.kill {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:m7 n a∨m7 n b)(f:SolB n (T&&&n) q u (C n (Im n S'))):SolB n (T&&&n) q u (C n (Im n S)) :=
 f.mono le_rfl le_rfl (k8 h.sub.2.2 (cn d e h.sub.1 h.sub.2.1) H8)
lemma Min.const (v:T&&&n≠0)(z:T&&&n≠n){k t:ℕ}{S:I ℕ}(h:Min R m T k t S) : ∃ q,q+(S.filter (m7 n)).card≤ k∧SolB n (T&&&n) q t (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine⟨0,?_,.done (m8 (by simp))⟩;rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx;rintro (h|h);exacts [v h,z h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2
  have h1:(U.filter (m7 n)).card≤ ((insert (a^^^m) U).filter (m7 n)).card :=G2 (H5 _ (H6 _ _))
  by_cases hc:m7 n a
  · refine⟨q,?_,hu.kill hn hc hs⟩;rw[C6,E0 hc];have:=C2 a (U.filter (m7 n));omega
  · refine⟨q+1,?_,hu.im hn hs⟩;rw[C6,F1 hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (b4 _ _ (by simp[h]))
  have h1:(U.filter (m7 n)).card≤ ((insert (op d a b) U).filter (m7 n)).card :=G2 (H5 _ (H6 _ _))
  have ca:=C2 a (U.filter (m7 n));have cb:=C2 b (U.filter (m7 n))
  by_cases f:m7 n a
  · refine⟨q,?_,hu.kill (A6 f) hs⟩;rw[C6,E0 f,C6]
    by_cases e:m7 n b
    · rw[E0 e];rw[C6,E0 (kr d f e),A1 (by simp[hf])] at hq;have:=C2 a (insert b (U.filter (m7 n)));omega
    · rw[F1 e];omega
  · rw[C6,F1 f,C6]
    by_cases e:m7 n b
    · refine⟨q,?_,hu.kill (A5 e) hs⟩;rw[E0 e];omega
    · refine⟨q+1,?_,hu.im hs⟩;rw[F1 e];omega
end proj
section countProjection
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.stepIm {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) (u+1) (C n (Im n S)):=by obtain⟨ha,d⟩:=h.sub;refine .un (m8 ha) (e.widen (k8 d ?_ (J6 _ _)));rw[u7 hn];exact A6 rfl
omit hn in
lemma Bi.stepIm {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(f:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) u (C n (Im n S)):=by obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (m8 ha) (m8 hb) (f.widen (k8 e ?_ (J6 _ _)));rw[v7];exact A6 rfl
lemma Un.stepKill {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(d:m7 n a)(e:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 e.widen (k8 h.sub.2 (jz ((eg hn).2 d)) H8)
omit hn in
lemma Bi.stepKill {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:m7 n a∨m7 n b)(f:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 f.widen (k8 h.sub.2.2 (cn d e h.sub.1 h.sub.2.1) H8)
lemma Min.projectCount (v:T&&&n≠0)(z:T&&&n≠n){k t:ℕ}{S:I ℕ}(h:Min R m T k t S) : ∃ q u,u≤ t∧q+(S.filter (m7 n)).card+t≤ k+u∧Steps n (T&&&n) q u (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine⟨0,0,le_rfl,?_,.done (m8 (by simp))⟩;rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx;rintro (h|h);exacts [v h,z h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (b4 _ _ (by simp[h]))
  have h1:(U.filter (m7 n)).card≤ ((insert (a^^^m) U).filter (m7 n)).card :=G2 (H5 _ (H6 _ _))
  by_cases hc:m7 n a
  · refine⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩;rw[C6,E0 ((eg hn).2 hc),A1 (by simp[hf])] at hq;rw[C6,E0 hc];have:=C2 a (U.filter (m7 n));omega
  · refine⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩;rw[C6,F1 hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (b4 _ _ (by simp[h]))
  have h1:(U.filter (m7 n)).card≤ ((insert (op d a b) U).filter (m7 n)).card :=G2 (H5 _ (H6 _ _))
  have ca:=C2 a (U.filter (m7 n));have cb:=C2 b (U.filter (m7 n))
  by_cases f:m7 n a
  · refine⟨q,u,hu',?_,hu.stepKill (A6 f) hs⟩;rw[C6,E0 f,C6]
    by_cases e:m7 n b
    · rw[E0 e];rw[C6,E0 (kr d f e),A1 (by simp[hf])] at hq;have:=C2 a (insert b (U.filter (m7 n)));omega
    · rw[F1 e];omega
  · rw[C6,F1 f,C6]
    by_cases e:m7 n b
    · refine⟨q,u,hu',?_,hu.stepKill (A5 e) hs⟩;rw[E0 e];omega
    · refine⟨q+1,u,hu',?_,hu.stepIm hs⟩;rw[F1 e];omega
end countProjection
lemma Min.proper {m T k t:ℕ}(e:T&&&m=T)(v:T≠0)(z:T≠m){S:I ℕ}(f:∀ x∈S,x&&&m=x)(h:Min R m T k t S):0∉S∧m∉S:=by
 obtain⟨q,u,hu,hq,hs⟩:=h.projectCount (n:=m) (by simp) (by rwa[e]) (by rwa[e])
 have hi:Im m S=(S:Set ℕ):=by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩;have:=f y hy;simp only;rw[this];exact hy
  · intro hx;exact⟨x,hx,f x hx⟩
 rw[hi,e] at hs
 have d:∀ x∈S,¬ m7 m x:=by intro x hx hc;have:0< (S.filter (m7 m)).card:=Finset.card_pos.2 ⟨x,by simp[hx,hc]⟩;exact h.2 q u hu (by omega) (by omega) hs
 exact⟨λ h0=>d 0 h0 (A6 (by simp)),λ h1=>d m h1 (A5 (by simp))⟩
def a9 (N:ℕ)(d:Bool)(w i:ℕ):Bool := bif d then xor (w.testBit i) (w.testBit (N+i)) else w.testBit i&&!w.testBit (N+i)
def pos' (t:ℕ):Bool:=decide (0< t)
section cov
variable {N m T i:ℕ} (m1:m.testBit i=true) (m2:m.testBit (N+i)=true)
 (t1:T.testBit i=true) (t2:T.testBit (N+i)=false)
include t1 t2 m1 m2
lemma Live.cov {k t:ℕ}{S:I ℕ}(h:Live R m T k t S):∃ w∈S,a9 N (pos' t) w i=true:=by
 induction h with
 | stop=>exact⟨T,by simp,by simp[a9,pos',t1,t2]⟩
 | @un k t a U _ ih =>
  obtain⟨w,hw,hs⟩:=ih
  have e:a9 N true w i=true:=by revert hs;cases pos' t<;>simp[a9]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
  simp at hw
  rcases hw with rfl|hw
  · refine⟨a,by simp,?_⟩;revert e;simp[a9,pos',m1,m2]
  · exact⟨w,by simp[hw],by simpa[pos'] using e⟩
 | @bi k t d a b U _ _ _ ih =>
  obtain⟨w,hw,hs⟩:=ih;simp at hw
  rcases hw with rfl|hw
  · by_cases ha:a9 N (pos' t) a i=true
    · exact⟨a,by simp,ha⟩
    · refine⟨b,by simp,?_⟩;revert hs ha;unfold a9;simp only[b5]
      cases pos' t<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
  · exact⟨w,by simp[hw],hs⟩
end cov
def Uq (N:ℕ)(e:Bool)(S:Finset ℕ)(a i:ℕ):Prop := a9 N e a i=true∧∀ c∈S,c≠a->a9 N e c i=false
lemma p5 {N w i:ℕ}(e:J)(h:a9 N e w i=true):a9 N true w i=true:=by revert h;cases e<;>simp[a9]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
section rect
variable {N m T:ℕ}
def Lg (N m T i:ℕ):Prop:=m.testBit i=true∧m.testBit (N+i)=true∧T.testBit i=true∧T.testBit (N+i)=false
lemma kf {a b k t c i:ℕ}{d e:J}{U:I ℕ}(z:e=true∨e=pos' t)(hl:Live R m T k t (insert (op d a b) U))(v:a∉U)(hb:b∉U)(n:Lg N m T i)(hc:c∈insert a (insert b U))(h:Uq N e (insert a (insert b U)) c i) : Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=hl.cov n.1 n.2.1 n.2.2.1 n.2.2.2
 have hs:a9 N e w i=true:=by
  rcases z with rfl|rfl
  · exact p5 _ hs
  · exact hs
 by_cases f:c=a∨c=b
 · rw[E0 f]
   have hU:∀ x∈U,a9 N e x i=false:=by
    intro x hx;refine h.2 x (by simp[hx]) ?_;rintro rfl
    rcases f with rfl|rfl;exacts [v hx,hb hx]
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,λ x hx hne=>?_⟩;simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw] at hs;simp at hs
 · rw[F1 f];push Not at f;refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · have h1:=h.2 a (by simp) (C3 f.1);have h2:=h.2 b (by simp) (C3 f.2);revert h1 h2;unfold a9;simp only[b5]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma s0 {a c i:ℕ}{U:I ℕ}(f:Lg N m T i)(k:a∉U)(n:c∈insert a U)(h:Uq N true (insert a U) c i) : Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 have hn:a9 N true (a^^^m) i=a9 N true a i:=by simp[a9,f.1,f.2.1]
 by_cases d:c=a
 · rw[E0 d];subst d;refine⟨by rw[hn];exact h.1,λ x hx hne=>?_⟩;simp at hx;exact h.2 x (by simp[hx.resolve_left hne]) (λ e=>k (e ▸ hx.resolve_left hne))
 · rw[F1 d];refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (C3 d)
   · exact h.2 x (by simp[hx]) hne
lemma c5 {x y g c:ℕ}{U:I ℕ}(d:c∈insert x (insert y U)) : (if c=x∨c=y then g else c)∈insert g U:=by
 split_ifs with h
 · simp
 · simp only[A4] at d⊢;grind
lemma ab {x y g a b:ℕ}{U:I ℕ}(hg:g∉U)(e:a∈insert x (insert y U))(hb:b∈insert x (insert y U))(d:a≠b)(h:¬ ((a=x∨a=y)∧(b=x∨b=y))) : (if a=x∨a=y then g else a)≠(if b=x∨b=y then g else b):=by
 simp only[A4] at e hb
 split_ifs with p q q
 · exact absurd ⟨p,q⟩ h
 · rintro rfl;grind
 · rintro rfl;grind
 · exact d
lemma x4 {a b k t:ℕ}{d:J}{U:I ℕ}(f:a≠b)(n:Al R d a b)(z:Live R m T k t (insert (op d a b) U))(hm:a0 m T (k+1) t (C m ((insert a (insert b U):I ℕ):Set ℕ)))(v:(insert a (insert b U)).card+t=k+2) : a∉U∧b∉U∧op d a b∉U∧(insert (op d a b) U).card+t=k+1∧Min R m T k t (insert (op d a b) U):=by
 have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨f,U,rfl,rfl,n⟩;have hf:op d a b∉U:=λ h=>hu.fresh z hm (b4 _ _ (by simp[h]));have e:=hu.min z hm;have hs:=e.size.1;rw[A1 hf] at hs⊢
 have h1:=C2 a (insert b U);have h2:=C2 b U;have ha:a∉insert b U:=λ h=>by rw[B4 h] at v;omega
 have hb:b∉U:=λ h=>by rw[B4 h] at v h1;omega
 exact⟨λ h=>ha (by simp[h]),hb,hf,by omega,e⟩
lemma cx {a k t:ℕ}{U:I ℕ}(e:Live R m T k t (insert (a^^^m) U))(f:a0 m T (k+1) (t+1) (C m ((insert a U:I ℕ):Set ℕ)))(n:(insert a U).card+(t+1)=k+2) : a∉U∧a^^^m∉U∧(insert (a^^^m) U).card+t=k+1∧Min R m T k t (insert (a^^^m) U):=by
 have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh e f (b4 _ _ (by simp[h]));have d:=hu.min e f;have hs:=d.size.1;rw[A1 hf] at hs⊢
 have h1:=C2 a U;have ha:a∉U:=λ h=>by rw[B4 h] at n;omega
 exact⟨ha,hf,by omega,d⟩
lemma ac0 {k:ℕ}{S:I ℕ}(f:Live R m T k 0 S)(hm:a0 m T k 0 (C m (S:Set ℕ)))(v:S.card=k+1){i1 i2 j1 j2:ℕ}(h1:Lg N m T i1)(h2:Lg N m T i2)(h3:Lg N m T j1)(h4:Lg N m T j2) : ∀ {a b:ℕ},a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> Uq N false S a i1->Uq N false S b i2->Uq N false S a j1->Uq N false S b j2->False:=by
 generalize ht:0=t at f
 induction f with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | un=>omega
 | @bi k t d x y U hxy hal f ih =>
  subst ht;intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',n⟩:=x4 hxy hal f hm (by simpa using v)
  have tr:∀ {c i},Lg N m T i->c∈insert x (insert y U)->Uq N false (insert x (insert y U)) c i ->
    Uq N false (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi v h=>kf (A5 (by simp[pos'])) f hx hy hi v h
  by_cases e:(a=x∨a=y)∧(b=x∨b=y)
  · have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4;rw[E0 e.1] at v1 v3;rw[E0 e.2] at v2 v4
    have z:op d x y=op d a b:=by
     rcases e with ⟨rfl|rfl,rfl|rfl⟩
     · exact absurd rfl hab
     · rfl
     · exact g6 _ _ _
     · exact absurd rfl hab
    rw[z] at v1 v2 v3 v4;have e1:=r1 b hb;have e2:=r2 b hb;have n1:=u1.2 b hb (C3 hab);have n3:=u3.2 b hb (C3 hab);have s1:=v1.1;have s3:=v3.1;have s2:=u2.1;have s4:=u4.1;revert e1 e2 n1 n3 s1 s3 s2 s4;unfold a9;simp only[b5]
    cases d<;>simp<;>grind
  · refine ih n.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    · exact c5 ha
    · exact c5 hb
    · exact ab hg ha hb hab e
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b5,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b5,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
lemma ax {k t:ℕ}{S:I ℕ}(f:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1){i j:ℕ}(v:Lg N m T i)(z:Lg N m T j) : ∀ {a:ℕ},a∈S->Uq N true S a i->Uq N true S a j->a.testBit i=a.testBit j:=by
 induction f with
 | stop=>intro a ha _ _;simp at ha;subst ha;rw[v.2.2.1,z.2.2.1]
 | @un k t x U f ih =>
  intro a ha u1 u2;obtain⟨hx,hg,hc',e⟩:=cx f hm (by omega)
  have:=ih e.2 hc' (a:=if a=x then x^^^m else a) (by split_ifs with h<;>simp at ha⊢;grind)
   (s0 v hx ha u1) (s0 z hx ha u2)
  split_ifs at this with h
  · subst h;simpa[v.1,z.1] using this
  · exact this
 | @bi k t d x y U hxy hal f ih =>
  intro a ha u1 u2;obtain⟨hx,hy,hg,hc',e⟩:=x4 hxy hal f hm (by omega);have v1:=kf (A6 rfl) f hx hy v ha u1;have v2:=kf (A6 rfl) f hx hy z ha u2;have:=ih e.2 hc' (c5 ha) v1 v2
  split_ifs at this v1 v2 with h
  · obtain⟨b,hb,n,h0⟩:∃ b∈insert x (insert y U),b≠a∧op d x y=op d a b:=by
     rcases h with rfl|rfl
     · exact⟨y,by simp,C3 hxy,rfl⟩
     · exact⟨x,by simp,hxy,g6 _ _ _⟩
    rw[h0] at this v1 v2;have n1:=u1.2 b hb n;have n2:=u2.2 b hb n;have s1:=v1.1;have s2:=v2.1;have p1:=u1.1;have p2:=u2.1;revert this n1 n2 s1 s2 p1 p2;unfold a9;simp only[b5]
    cases d<;>simp<;>grind
  · exact this
lemma ri {k t:ℕ}{S:I ℕ}(z:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1){i1 i2 j1 j2:ℕ}(h1:Lg N m T i1)(h2:Lg N m T i2)(h3:Lg N m T j1)(h4:Lg N m T j2) : ∀ {a b:ℕ},a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> Uq N true S a i1->Uq N true S b i2->Uq N true S a j1->Uq N true S b j2->False:=by
 induction z with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t x U z ih =>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hg,hc',n⟩:=cx z hm (by omega);refine ih n.2 hc' ?_ ?_ ?_ ?_ ?_ (s0 h1 hx ha u1) (s0 h2 hx hb u2) (s0 h3 hx ha u3) (s0 h4 hx hb u4)
  · split_ifs with h<;>simp at ha⊢;grind
  · split_ifs with h<;>simp at hb⊢;grind
  · split_ifs with p q q
    · exact absurd (p.trans q.symm) hab
    · intro e;simp at hb;rw[<-e] at hb;rcases hb with h|h
      · exact q (by rw[<-e,h])
      · exact hg h
    · intro e;simp at ha;rw[e] at ha;rcases ha with h|h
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
 | @bi k t d x y U hxy hal z ih =>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',n⟩:=x4 hxy hal z hm (by omega)
  have tr:∀ {c i},Lg N m T i->c∈insert x (insert y U)->Uq N true (insert x (insert y U)) c i ->
    Uq N true (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi hc h=>kf (A6 rfl) z hx hy hi hc h
  by_cases f:(a=x∨a=y)∧(b=x∨b=y)
  · have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4;rw[E0 f.1] at v1 v3;rw[E0 f.2] at v2 v4;have v:=ax z n.2 hc' h1 h3 (by simp) v1 v3
    have h6:op d x y=op d a b:=by
     rcases f with ⟨rfl|rfl,rfl|rfl⟩
     · exact absurd rfl hab
     · rfl
     · exact g6 _ _ _
     · exact absurd rfl hab
    rw[h6] at v1 v2 v3 v4 v;have e1:=r1 a ha;have e2:=r2 a ha;have h0:=r1 b hb;have h5:=r2 b hb;have n1:=u1.2 b hb (C3 hab);have n3:=u3.2 b hb (C3 hab);have n2:=u2.2 a ha hab;have n4:=u4.2 a ha hab;have s1:=v1.1;have s3:=v3.1;have s2:=v2.1;have s4:=v4.1;have p1:=u1.1;have p2:=u2.1;have p3:=u3.1;have p4:=u4.1;revert e1 e2 h0 h5 n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 v;unfold a9;simp only[b5]
    cases d<;>simp<;>grind
  · refine ih n.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    · exact c5 ha
    · exact c5 hb
    · exact ab hg ha hb hab f
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b5,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b5,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
end rect
section gc
variable {N m T:ℕ}
def Ht (N m T:ℕ)(e:Bool)(S:Finset ℕ)(a b:ℕ):Prop:=∃ i1 i2 j1 j2,Lg N m T i1∧Lg N m T i2∧Lg N m T j1∧Lg N m T j2 ∧ (∀ w∈S,w.testBit i1=w.testBit i2)∧(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧ Uq N e S a i1∧Uq N e S b i2∧Uq N e S a j1∧Uq N e S b j2∧a.testBit i1=a.testBit j1∧b.testBit i2=b.testBit j2
lemma Ht.symm {e:J}{S:I ℕ}{a b:ℕ}(h:Ht N m T e S a b):Ht N m T e S b a:=by obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;exact⟨i2,i1,j2,j1,l2,l1,l4,l3,λ w hw=>(r1 w hw).symm,λ w hw=>(r2 w hw).symm,u2,u1,u4,u3,p2,p1⟩
lemma e7 {a b k t c i:ℕ}{d e:J}{U:I ℕ}(he:e=true∨e=pos' t)(hl:Live R m T k t (insert (op d a b) U))(n:Lg N m T i)(hc:c∈insert a (insert b U))(v:c=a->a∉U)(z:c=b->b∉U)(h:Uq N e (insert a (insert b U)) c i) : Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=hl.cov n.1 n.2.1 n.2.2.1 n.2.2.2
 have hs:a9 N e w i=true:=by
  rcases he with rfl|rfl
  · exact p5 _ hs
  · exact hs
 by_cases f:c=a∨c=b
 · rw[E0 f]
   have h0:c∉U:=by rcases f with rfl|rfl;exacts [v rfl,z rfl]
   have hU:∀ x∈U,a9 N e x i=false:=by intro x hx;refine h.2 x (by simp[hx]) ?_;rintro rfl;exact h0 hx
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,λ x hx hne=>?_⟩;simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw] at hs;simp at hs
 · rw[F1 f];push Not at f;refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · have v:=h.2 a (by simp) (C3 f.1);have z:=h.2 b (by simp) (C3 f.2);revert v z;unfold a9;simp only[b5]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma fm {a b i:ℕ}{d e:J}(f:a9 N e a i=true)(hb:a9 N e b i=false)(h:a9 N e (op d a b) i=true) : (op d a b).testBit i=a.testBit i:=by
 revert f hb h;unfold a9;simp only[b5]
 cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
  cases b.testBit (N+i)<;>simp
lemma j5 {a b c i:ℕ}{d e:J}{U:I ℕ}(k:a≠b)(h:Uq N e (insert a (insert b U)) c i)(n:Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i) : (if c=a∨c=b then op d a b else c).testBit i=c.testBit i:=by
 by_cases f:c=a∨c=b
 · rw[E0 f] at n⊢
   rcases f with rfl|rfl
   · exact fm h.1 (h.2 b (by simp) (C3 k)) n.1
   · rw[g6] at n⊢
     exact fm h.1 (h.2 a (by simp) k) n.1
 · rw[F1 f]
lemma cd {a b k t n v:ℕ}{d e:J}{U:I ℕ}(f:a≠b)(he:e=true∨e=pos' t)(hl:Live R m T k t (insert (op d a b) U))(h3:n∈insert a (insert b U))(h4:v∈insert a (insert b U))(h1:n=a->a∉U)(z:n=b->b∉U)(h2:v=a->a∉U)(h0:v=b->b∉U)(h:Ht N m T e (insert a (insert b U)) n v) : Ht N m T e (insert (op d a b) U) (if n=a∨n=b then op d a b else n) (if v=a∨v=b then op d a b else v):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=e7 he hl l1 h3 h1 z u1;have v2:=e7 he hl l2 h4 h2 h0 u2;have v3:=e7 he hl l3 h3 h1 z u3;have v4:=e7 he hl l4 h4 h2 h0 u4;refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,v1,v2,v3,v4,?_,?_⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[b5,r1 a (by simp),r1 b (by simp)]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[b5,r2 a (by simp),r2 b (by simp)]
   · exact r2 w (by simp[hw])
 · rw[j5 f u1 v1,j5 f u3 v3,p1]
 · rw[j5 f u2 v2,j5 f u4 v4,p2]
lemma gn {a b k t:ℕ}{d e:J}{U:I ℕ}(f:a≠b)(v:e=true∨e=pos' t)(z:Live R m T k t (insert (op d a b) U))(n:a∉U)(hb:b∉U)(h:Ht N m T e (insert a (insert b U)) a b):False:=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=(e7 v z l1 (by simp) (λ_=>n) (λ_=>hb) u1).1;have v2:=(e7 v z l2 (by simp) (λ_=>n) (λ_=>hb) u2).1;have v3:=(e7 v z l3 (by simp) (λ_=>n) (λ_=>hb) u3).1;have v4:=(e7 v z l4 (by simp) (λ_=>n) (λ_=>hb) u4).1;simp only[true_or,or_true,if_true] at v1 v2 v3 v4;have e1:=r1 a (by simp);have e2:=r2 a (by simp);have h0:=r1 b (by simp);have h1:=r2 b (by simp);have n1:=u1.2 b (by simp) (C3 f);have n3:=u3.2 b (by simp) (C3 f);have n2:=u2.2 a (by simp) f;have n4:=u4.2 a (by simp) f;have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;revert e1 e2 h0 h1 n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2;unfold a9;simp only[b5]
 cases e<;>cases d<;>simp<;>grind
lemma j7 {a c i:ℕ}{U:I ℕ}(e:Lg N m T i)(f:c=a->a∉U)(k:c∈insert a U)(h:Uq N true (insert a U) c i) : Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 by_cases d:c=a
 · exact s0 e (f d) k h
 · rw[F1 d];have hn:a9 N true (a^^^m) i=a9 N true a i:=by simp[a9,e.1,e.2.1]
   refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (C3 d)
   · exact h.2 x (by simp[hx]) hne
lemma ql {a d e:ℕ}{U:I ℕ}(f:d∈insert a U)(k:e∈insert a U)(n:d=a->a∉U)(t:e=a->a∉U)(h:Ht N m T true (insert a U) d e) : Ht N m T true (insert (a^^^m) U) (if d=a then a^^^m else d) (if e=a then a^^^m else e):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have pp:∀ {c i j:ℕ},m.testBit i=true->m.testBit j=true->c.testBit i=c.testBit j ->
   (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:=by
  intro c i j m1 m2 p
  split_ifs with h
  · subst h;simp[m1,m2,p]
  · exact p
 refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,j7 l1 n f u1,j7 l2 t k u2,j7 l3 n f u3,j7 l4 t k u4,
  pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r1 a (by simp),l1.1,l2.1]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r2 a (by simp),l3.2.1,l4.2.1]
   · exact r2 w (by simp[hw])
lemma gc {e:J}{k t:ℕ}{S:I ℕ}(z:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(he:e=true∨t=0) : ∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k+1∧(∀ a∈S,f a≤ x)∧∀ a∈S,∀ b∈S,a≠b->Ht N m T e S a b->f a≠f b:=by
 induction z with
 | stop =>refine⟨0,λ_=>0,by simp,by simp,?_⟩;intro a ha b hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U z ih =>
  have h7:e=true:=he.resolve_right (by omega);subst h7;have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh z hm (b4 _ _ (by simp[h]));have h3:=hu.min z hm;obtain⟨x,f,hx,n,hc⟩:=ih h3.2 (A6 rfl);rw[A1 hf] at hx
  have sm:∀ {i1 i2:ℕ},m.testBit i1=true->m.testBit i2=true->(∀ w∈insert a U,w.testBit i1=w.testBit i2) ->
    ∀ w∈insert (a^^^m) U,w.testBit i1=w.testBit i2:=by
   intro i1 i2 m1 m2 r w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r a (by simp),m1,m2]
   · exact r w (by simp[hw])
  by_cases ha:a∈U
  · have eS:insert a U=U:=B4 ha;refine⟨x+1,λ c=>if c=a then x+1 else f c,by rw[eS];omega,?_,?_⟩
    · intro c hcS;rw[eS] at hcS
      by_cases v:c=a
      · simp[v]
      · simp only[v,if_false];have:=n c (by simp[hcS]);omega
    · intro c1 h1 c2 h2 h12 hh;rw[eS] at h1 h2
      by_cases q1:c1=a
      · have q2:c2≠a:=λ e=>h12 (q1.trans e.symm);have:=n c2 (by simp[h2]);simp only[q1,q2,if_true,if_false];omega
      · by_cases q2:c2=a
        · have:=n c1 (by simp[h1]);simp only[q1,q2,if_true,if_false];omega
        · simp only[q1,q2,if_false];refine hc c1 (by simp[h1]) c2 (by simp[h2]) h12 ?_;obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hh
          have tr:∀ {c i:ℕ},c≠a->Lg N m T i->Uq N true (insert a U) c i->Uq N true (insert (a^^^m) U) c i:=by
           intro c i v hi h;refine⟨h.1,λ y hy hne=>?_⟩;simp at hy
           rcases hy with rfl|hy
           · have hn:a9 N true (a^^^m) i=a9 N true a i:=by simp[a9,hi.1,hi.2.1]
             rw[hn];exact h.2 a (by simp) (C3 v)
           · exact h.2 y (by simp[hy]) hne
          exact⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,tr q1 l1 u1,tr q2 l2 u2,tr q1 l3 u3,tr q2 l4 u4,p1,p2⟩
  · rw[A1 ha]
    have mem:∀ {c:ℕ},c∈insert a U->(if c=a then a^^^m else c)∈insert (a^^^m) U:=by intro c hcS;split_ifs with h<;>simp at hcS⊢;grind
    refine⟨x,λ c=>f (if c=a then a^^^m else c),by omega,λ c hcS=>n _ (mem hcS),?_⟩;intro c1 h1 c2 h2 h12 hh;refine hc _ (mem h1) _ (mem h2) ?_ ?_
    · split_ifs with p q q
      · exact absurd (p.trans q.symm) h12
      · intro e;simp at h2;rw[<-e] at h2;rcases h2 with h|h
        · exact q (by rw[<-e,h])
        · exact hf h
      · intro e;simp at h1;rw[e] at h1;rcases h1 with h|h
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
      exact⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,s0 l1 ha h1 u1,s0 l2 ha h2 u2,s0 l3 ha h1 u3,s0 l4 ha h2 u4,
       pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 | @bi k t d a b U hab hal z ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have h8:op d a b∉insert a (insert b U):=λ h=>hu.fresh z hm (b4 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h8 (by simp[h]);have h3:=hu.min z hm
  have h0:e=true∨e=pos' t:=by
   rcases he with h|h
   · exact A6 h
   · subst h;cases e<;>simp[pos']
  obtain⟨x,f,hx,n,hc⟩:=ih h3.2 he;rw[A1 hf] at hx;have mem:∀ {c:ℕ},c∈insert a (insert b U)->(if c=a∨c=b then op d a b else c)∈insert (op d a b) U:=λ h=>c5 h
  by_cases ha:a∈U
  · by_cases hb:b∈U
    · have eS:insert a (insert b U)=U:=by rw[B4 hb,B4 ha]
      refine⟨x+2,λ c=>if c=a then x+2 else if c=b then x+1 else f c,by rw[eS];omega,?_,?_⟩
      · intro c hcS;rw[eS] at hcS;have:=n c (by simp[hcS]);dsimp only;split_ifs<;>omega
      · intro c1 h1 c2 h2 h12 hh;have k1:=h1;have k2:=h2;rw[eS] at h1 h2;have f1:=n c1 (by simp[h1]);have f2:=n c2 (by simp[h2])
        by_cases q1:c1=a
        · have q2:c2≠a:=λ e=>h12 (q1.trans e.symm);simp only[q1,q2,if_true,if_false];split_ifs<;>omega
        · by_cases q2:c2=a
          · simp only[q1,q2,if_true,if_false];split_ifs<;>omega
          · by_cases q3:c1=b
            · have q4:c2≠b:=λ e=>h12 (q3.trans e.symm);simp only[q1,q2,q3,q4,if_true,if_false];rw[if_neg (C3 hab)];omega
            · by_cases q4:c2=b
              · simp only[q1,q2,q3,q4,if_true,if_false];rw[if_neg (C3 hab)];omega
              · simp only[q1,q2,q3,q4,if_false];have:=cd hab h0 z k1 k2 (λ e=>absurd e q1) (λ e=>absurd e q3) (λ e=>absurd e q2) (λ e=>absurd e q4) hh;simp only[q1,q2,q3,q4,or_self,if_false] at this;exact hc c1 (by simp[h1]) c2 (by simp[h2]) h12 this
    · have eS:insert a (insert b U)=insert b U:=B4 (by simp[ha]);refine⟨x+1,λ c=>if c=a then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[eS,A1 hb];omega
      · intro c hcS;have:=n _ (mem hcS);dsimp only;by_cases v:c=a
        · simp[v]
        · simp only[v,if_false,H1] at this⊢;omega
      · intro c1 h1 c2 h2 h12 hh;have f1:=n _ (mem h1);have f2:=n _ (mem h2)
        by_cases q1:c1=a
        · have q2:c2≠a:=λ e=>h12 (q1.trans e.symm);simp only[q1,q2,if_true,if_false,H1] at f2⊢;omega
        · by_cases q2:c2=a
          · simp only[q1,q2,if_true,if_false,H1] at f1⊢;omega
          · have:=cd hab h0 z h1 h2 (λ e=>absurd e q1) (λ_=>hb) (λ e=>absurd e q2) (λ_=>hb) hh;simp only[q1,q2,if_false,H1] at this f1 f2⊢
            refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ this;have h5:c1=b∨c1∈U:=by simp at h1;grind
            have h6:c2=b∨c2∈U:=by simp at h2;grind
            split_ifs with p q q
            · exact absurd (p.trans q.symm) h12
            · intro e;exact hf (e ▸ h6.resolve_left q)
            · intro e;exact hf (e ▸ h5.resolve_left p)
            · exact h12
  · by_cases hb:b∈U
    · have eS:insert a (insert b U)=insert a U:=by rw[B4 hb]
      refine⟨x+1,λ c=>if c=b then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[eS,A1 ha];omega
      · intro c hcS;have:=n _ (mem hcS);dsimp only;by_cases v:c=b
        · simp[v]
        · simp only[v,if_false,G1] at this⊢;omega
      · intro c1 h1 c2 h2 h12 hh;have f1:=n _ (mem h1);have f2:=n _ (mem h2)
        by_cases q1:c1=b
        · have q2:c2≠b:=λ e=>h12 (q1.trans e.symm);simp only[q1,q2,if_true,if_false,G1] at f2⊢;omega
        · by_cases q2:c2=b
          · simp only[q1,q2,if_true,if_false,G1] at f1⊢;omega
          · have:=cd hab h0 z h1 h2 (λ_=>ha) (λ e=>absurd e q1) (λ_=>ha) (λ e=>absurd e q2) hh;simp only[q1,q2,if_false,G1] at this f1 f2⊢
            refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ this;have h5:c1=a∨c1∈U:=by simp at h1;grind
            have h6:c2=a∨c2∈U:=by simp at h2;grind
            split_ifs with p q q
            · exact absurd (p.trans q.symm) h12
            · intro e;exact hf (e ▸ h6.resolve_left q)
            · intro e;exact hf (e ▸ h5.resolve_left p)
            · exact h12
    · refine⟨x,λ c=>f (if c=a∨c=b then op d a b else c),?_,λ c hcS=>n _ (mem hcS),?_⟩
      · rw[A1 (by simp[hab,ha]),A1 hb];omega
      · intro c1 h1 c2 h2 h12 hh
        by_cases h4:(c1=a∨c1=b)∧(c2=a∨c2=b)
        · exfalso
          have:Ht N m T e (insert a (insert b U)) a b:=by
           rcases h4 with ⟨rfl|rfl,rfl|rfl⟩
           · exact absurd rfl h12
           · exact hh
           · exact hh.symm
           · exact absurd rfl h12
          exact gn hab h0 z ha hb this
        · exact hc _ (mem h1) _ (mem h2) (ab hf h1 h2 h12 h4)
           (cd hab h0 z h1 h2 (λ_=>ha) (λ_=>hb) (λ_=>ha) (λ_=>hb) hh)
end gc
section v3
variable {N m T:ℕ}
def cy (N m T:ℕ)(S:Finset ℕ)(a:ℕ):Prop := ∃ i j,Lg N m T i∧Lg N m T j∧Uq N true S a i∧Uq N true S a j ∧ a.testBit i=true∧a.testBit j=false
lemma ed {k:ℕ}{S:I ℕ}(e:Live R m T k 0 S){i a:ℕ}(d:Lg N m T i)(n:a∈S)(f:Uq N true S a i):a.testBit i=true:=by
 obtain⟨w,hw,hs⟩:=e.cov d.1 d.2.1 d.2.2.1 d.2.2.2
 have h:w=a:=by by_contra hne;have:=f.2 w hw hne;rw[p5 _ hs] at this;simp at this
 subst w;simp[a9,pos'] at hs;exact hs.1
lemma iy {a b k t c:ℕ}{d:J}{U:I ℕ}(e:a≠b)(z:Live R m T k t (insert (op d a b) U))(v:c∈insert a (insert b U))(f:c=a->a∉U)(n:c=b->b∉U)(h:cy N m T (insert a (insert b U)) c) : cy N m T (insert (op d a b) U) (if c=a∨c=b then op d a b else c):=by obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h;have vi:=e7 (A6 rfl) z li v f n ui;have vj:=e7 (A6 rfl) z lj v f n uj;exact⟨i,j,li,lj,vi,vj,by rw[j5 e ui vi,pi],by rw[j5 e uj vj,pj]⟩
def p7 (N m T:ℕ)(S:Finset ℕ)(a b:ℕ)(va vb:Bool):Prop := (∃ i1 i2,Lg N m T i1∧Lg N m T i2∧(∀ w∈S,w.testBit i1=w.testBit i2) ∧ Uq N true S a i1∧Uq N true S b i2∧a.testBit i1=va∧b.testBit i2=vb) ∨ (∃ j1 j2,Lg N m T j1∧Lg N m T j2∧(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧ Uq N true S a j1∧Uq N true S b j2∧a.testBit (N+j1)=va∧b.testBit (N+j2)=vb)
lemma p7.symm {S:I ℕ}{a b:ℕ}{va vb:J}(h:p7 N m T S a b va vb) : p7 N m T S b a vb va:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · exact A6 ⟨i2,i1,l2,l1,λ w hw=>(r w hw).symm,u2,u1,p2,p1⟩
 · exact A5 ⟨j2,j1,l2,l1,λ w hw=>(r w hw).symm,u2,u1,p2,p1⟩
def iv (N m T:ℕ)(S:Finset ℕ)(a b:ℕ):Prop := p7 N m T S a b true false∨p7 N m T S a b false true ∨ (p7 N m T S a b true true∧p7 N m T S a b false false)
lemma iv.symm {S:I ℕ}{a b:ℕ}(h:iv N m T S a b):iv N m T S b a:=by
 rcases h with h|h|⟨h1,h2⟩
 · exact A5 (A6 h.symm)
 · exact A6 h.symm
 · exact A5 (A5 ⟨h1.symm,h2.symm⟩)
lemma dz {a b c j:ℕ}{d:J}{U:I ℕ}(e:a≠b)(h:Uq N true (insert a (insert b U)) c j)(f:Uq N true (insert (op d a b) U) (if c=a∨c=b then op d a b else c) j) : (if c=a∨c=b then op d a b else c).testBit (N+j)=c.testBit (N+j):=by
 have h1:=j5 e h f;have s1:=h.1;have s2:=f.1;revert h1 s1 s2;unfold a9;simp only[B1];generalize (if c=a∨c=b then op d a b else c)=c'
 cases c.testBit j<;>cases c.testBit (N+j)<;>cases c'.testBit j<;>cases c'.testBit (N+j)<;>simp
lemma um {a b k t f n:ℕ}{d va vb:J}{U:I ℕ}(e:a≠b)(hl:Live R m T k t (insert (op d a b) U))(h0:f∈insert a (insert b U))(h3:n∈insert a (insert b U))(h1:f=a->a∉U)(v:f=b->b∉U)(h2:n=a->a∉U)(z:n=b->b∉U)(h:p7 N m T (insert a (insert b U)) f n va vb) : p7 N m T (insert (op d a b) U) (if f=a∨f=b then op d a b else f) (if n=a∨n=b then op d a b else n) va vb:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · have v1:=e7 (A6 rfl) hl l1 h0 h1 v u1;have v2:=e7 (A6 rfl) hl l2 h3 h2 z u2;refine A6 ⟨i1,i2,l1,l2,?_,v1,v2,by rw[j5 e u1 v1,p1],by rw[j5 e u2 v2,p2]⟩;intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[b5,r a (by simp),r b (by simp)]
   · exact r w (by simp[hw])
 · have v1:=e7 (A6 rfl) hl l1 h0 h1 v u1;have v2:=e7 (A6 rfl) hl l2 h3 h2 z u2;refine A5 ⟨j1,j2,l1,l2,?_,v1,v2,by rw[dz e u1 v1,p1],by rw[dz e u2 v2,p2]⟩;intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[b5,r a (by simp),r b (by simp)]
   · exact r w (by simp[hw])
lemma j6 {a b k t:ℕ}{d va vb:J}{U:I ℕ}(e:a≠b)(n:Live R m T k t (insert (op d a b) U))(f:a∉U)(hb:b∉U)(h:p7 N m T (insert a (insert b U)) a b va vb) : d=!vb∧d=!va:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · have v1:=(e7 (A6 rfl) n l1 (by simp) (λ_=>f) (λ_=>hb) u1).1;have v2:=(e7 (A6 rfl) n l2 (by simp) (λ_=>f) (λ_=>hb) u2).1;simp only[true_or,or_true,if_true] at v1 v2;have e1:=r a (by simp);have e2:=r b (by simp);have n1:=u1.2 b (by simp) (C3 e);have n2:=u2.2 a (by simp) e;have s1:=u1.1;have s2:=u2.1;revert e1 e2 n1 n2 s1 s2 v1 v2 p1 p2;unfold a9;simp only[b5,B1]
   cases d<;>cases va<;>cases vb<;>simp<;>grind
 · have v1:=(e7 (A6 rfl) n l1 (by simp) (λ_=>f) (λ_=>hb) u1).1;have v2:=(e7 (A6 rfl) n l2 (by simp) (λ_=>f) (λ_=>hb) u2).1;simp only[true_or,or_true,if_true] at v1 v2;have e1:=r a (by simp);have e2:=r b (by simp);have n1:=u1.2 b (by simp) (C3 e);have n2:=u2.2 a (by simp) e;have s1:=u1.1;have s2:=u2.1;revert e1 e2 n1 n2 s1 s2 v1 v2 p1 p2;unfold a9;simp only[b5,B1]
   cases d<;>cases va<;>cases vb<;>simp<;>grind
lemma bw {a b k t:ℕ}{d:J}{U:I ℕ}(e:a≠b)(n:Live R m T k t (insert (op d a b) U))(f:a∉U)(hb:b∉U)(h:iv N m T (insert a (insert b U)) a b):False:=by
 rcases h with h|h|⟨h1,h2⟩
 · have:=j6 e n f hb h;simp at this
 · have:=j6 e n f hb h;simp at this
 · have q1:=j6 e n f hb h1;have q2:=j6 e n f hb h2;simp_all
lemma r7 {t a c:ℕ}{U:I ℕ}(n:Live R m T t 0 (insert (a^^^m) U))(h:c∈insert a U)(hb:cy N m T (insert a U) c):c=a∧a∈U:=by
 obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=hb
 by_cases f:c=a
 · subst c;refine⟨rfl,?_⟩;by_contra haU;have vi:=s0 li haU h ui;rw[if_pos rfl] at vi;have d:=ed n li (by simp) vi;rw[B7,pi,li.1] at d;simp at d
 · exfalso;have vj:=j7 lj (λ e=>absurd e f) h uj;rw[if_neg f] at vj;have k:c∈U:=by simp at h;exact h.resolve_left f
   have d:=ed n lj (by simp[k]) vj;rw[pj] at d;simp at d
lemma bm {a d e:ℕ}{U:I ℕ}(f:m.testBit d=true)(h:m.testBit e=true)(r:∀ w∈insert a U,w.testBit d=w.testBit e):∀ w∈insert (a^^^m) U,w.testBit d=w.testBit e:=by
 intro w hw;simp at hw
 rcases hw with rfl|hw
 · simp[r a (by simp),f,h]
 · exact r w (by simp[hw])
lemma ah {a c:ℕ}{U:I ℕ}(h:c∈insert a U):(if c=a then a^^^m else c)∈insert (a^^^m) U:=by split_ifs with e<;>simp at h⊢;grind
lemma vm {a f h:ℕ}{U:I ℕ}(t:a^^^m∉U)(k:f∈insert a U)(n:h∈insert a U)(d:f≠h) : (if f=a then a^^^m else f)≠(if h=a then a^^^m else h):=by
 simp only[A4] at k n
 split_ifs with p q q
 · exact absurd (p.trans q.symm) d
 · intro e;exact t (e ▸ n.resolve_left q)
 · intro e;exact t (e ▸ k.resolve_left p)
 · exact d
lemma ag {a c i:ℕ}(d:m.testBit i=true):(if c=a then a^^^m else c).testBit i=(c.testBit i ^^ decide (c=a)):=by split_ifs with h<;>simp[h,B7,d]
lemma ek {a c:ℕ}{U:I ℕ}(f:c∈insert a U)(e:c=a->a∉U)(h:cy N m T (insert a U) c) : cy N m T (insert (a^^^m) U) (if c=a then a^^^m else c):=by
 obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h;have vi:=j7 li e f ui;have vj:=j7 lj e f uj;have bi:=ag (c:=c) (a:=a) li.1;have bj:=ag (c:=c) (a:=a) lj.1;rw[pi] at bi;rw[pj] at bj;generalize (if c=a then a^^^m else c)=c' at vi vj bi bj
 by_cases d:c=a<;>simp[d] at bi bj
 · exact⟨j,i,lj,li,vj,vi,bj,bi⟩
 · exact⟨i,j,li,lj,vi,vj,bi,bj⟩
def Cf (N m T:ℕ)(S:Finset ℕ)(a b:ℕ)(p:Bool):Prop := p7 N m T S a b true p∨p7 N m T S a b false (!p)∨(p7 N m T S a b true (!p)∧p7 N m T S a b false p)
lemma uy {a d e:ℕ}{p:J}{U:I ℕ}(f:d∈insert a U)(k:e∈insert a U)(n:d=a->a∉U)(t:e=a->a∉U)(h:Cf N m T (insert a U) d e p) : Cf N m T (insert (a^^^m) U) (if d=a then a^^^m else d) (if e=a then a^^^m else e) (p ^^ (decide (d=a) ^^ decide (e=a))):=by
 have q:∀ {va vb},p7 N m T (insert a U) d e va vb->p7 N m T (insert (a^^^m) U)
   (if d=a then a^^^m else d) (if e=a then a^^^m else e) (va ^^ decide (d=a)) (vb ^^ decide (e=a)):=by
  intro va vb h
  rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
  · exact A6 ⟨i1,i2,l1,l2,bm l1.1 l2.1 r,j7 l1 n f u1,j7 l2 t k u2,by rw[ag l1.1,p1],by rw[ag l2.1,p2]⟩
  · exact A5 ⟨j1,j2,l1,l2,bm l1.2.1 l2.2.1 r,j7 l1 n f u1,j7 l2 t k u2,by rw[ag l1.2.1,p1],by rw[ag l2.2.1,p2]⟩
 generalize decide (d=a)=e1 at q⊢
 generalize decide (e=a)=e2 at q⊢
 unfold Cf at h⊢
 rcases h with h|h|⟨h,h'⟩
 · have r:=q h;cases e1<;>cases e2<;>cases p<;>simp at r⊢<;>grind
 · have r:=q h;cases e1<;>cases e2<;>cases p<;>simp at r⊢<;>grind
 · have r:=q h;have r':=q h';cases e1<;>cases e2<;>cases p<;>simp at r r'⊢<;>grind
lemma yc {a b k t e f:ℕ}{d p:J}{U:I ℕ}(z:a≠b)(hl:Live R m T k t (insert (op d a b) U))(h0:e∈insert a (insert b U))(h3:f∈insert a (insert b U))(h1:e=a->a∉U)(n:e=b->b∉U)(h2:f=a->a∉U)(v:f=b->b∉U)(h:Cf N m T (insert a (insert b U)) e f p) : Cf N m T (insert (op d a b) U) (if e=a∨e=b then op d a b else e) (if f=a∨f=b then op d a b else f) p:=by
 have q:=λ{va vb:J} (h:p7 N m T _ e f va vb)=>um z hl h0 h3 h1 n h2 v h
 rcases h with h|h|⟨h,h'⟩
 · exact A6 (q h)
 · exact A5 (A6 (q h))
 · exact A5 (A5 ⟨q h,q h'⟩)
def SG (N m T:ℕ)(S:Finset ℕ)(B:ℕ)(f:ℕ->ℕ)(σ:ℕ->Bool)(q:Bool):Prop := ∀ a∈S,cy N m T S a->f a< B∧∀ b∈S,a≠b->cy N m T S b->f a=f b->∀ p,Cf N m T S a b p->(σ a ^^ σ b)=!p∧(q->p)
lemma SG.mono {S:I ℕ}{B B':ℕ}{f:ℕ->ℕ}{σ:ℕ->J}{q:J}(h:SG N m T S B f σ q)(d:B≤ B'):SG N m T S B' f σ q :=
 λ a ha hb=>⟨by have:=(h a ha hb).1;omega,(h a ha hb).2⟩
lemma ac3 {k t x y B:ℕ}{d q:J}{U:I ℕ}{f:ℕ->ℕ}{σ:ℕ->J}(h2:x≠y)(hl:Live R m T k t (insert (op d x y) U))(hf:op d x y∉U)(h:SG N m T (insert (op d x y) U) B f σ q) : SG N m T (insert x (insert y U)) (B+(if x∈U then 1 else 0)+(if y∈U then 1 else 0)) (λ c=>if c=x∧x∈U then B+(if y∈U then 1 else 0) else if c=y∧y∈U then B else f (if c=x∨c=y then op d x y else c)) (λ c=>σ (if c=x∨c=y then op d x y else c)) q:=by
 have nk:∀ {c},c∈insert x (insert y U)->¬(c=x∧x∈U)->¬(c=y∧y∈U)->cy N m T (insert x (insert y U)) c ->
   (c=x->x∉U)∧(c=y->y∉U)∧cy N m T (insert (op d x y) U) (if c=x∨c=y then op d x y else c) ∧
   f (if c=x∨c=y then op d x y else c)< B:=by
  intro c hc n1 n2 hb;have q1:c=x->x∉U:=λ e hx=>n1 ⟨e,hx⟩;have q2:c=y->y∉U:=λ e hy=>n2 ⟨e,hy⟩;have h0:=iy h2 hl hc q1 q2 hb;exact⟨q1,q2,h0,(h _ (c5 hc) h0).1⟩
 intro c hc hbc
 have kb:∀ {b},b∈insert x (insert y U)->cy N m T (insert x (insert y U)) b->¬(b=x∧x∈U)->¬(b=y∧y∈U) ->
   (if b=x∧x∈U then B+(if y∈U then 1 else 0) else if b=y∧y∈U then B else f (if b=x∨b=y then op d x y else b))< B:=by
  intro b hb n n1 n2;rw[if_neg n1,if_neg n2];exact(nk hb n1 n2 n).2.2.2
 by_cases kx:c=x∧x∈U
 · refine⟨by dsimp only;rw[if_pos kx,if_pos kx.2];omega,λ b hb hcb n hfe=>?_⟩;dsimp only at hfe;rw[if_pos kx] at hfe;have h3:¬(b=x∧x∈U):=λ e=>hcb (kx.1.trans e.1.symm)
   by_cases z:b=y∧y∈U
   · rw[if_neg h3,if_pos z,if_pos z.2] at hfe;omega
   · have:=kb hb n h3 z;omega
 by_cases ky:c=y∧y∈U
 · refine⟨by dsimp only;rw[if_neg kx,if_pos ky,if_pos ky.2];omega,λ b hb hcb n hfe=>?_⟩;dsimp only at hfe;rw[if_neg kx,if_pos ky] at hfe;have h4:¬(b=y∧y∈U):=λ e=>hcb (ky.1.trans e.1.symm)
   by_cases v:b=x∧x∈U
   · rw[if_pos v,if_pos ky.2] at hfe;omega
   · have:=kb hb n v h4;omega
 obtain⟨q1,q2,h0,h5⟩:=nk hc kx ky hbc;refine⟨by dsimp only;rw[if_neg kx,if_neg ky];omega,λ b hb hcb n hfe p hp=>?_⟩;dsimp only at hfe⊢;rw[if_neg kx,if_neg ky] at hfe
 by_cases v:b=x∧x∈U
 · rw[if_pos v] at hfe;omega
 by_cases z:b=y∧y∈U
 · rw[if_neg v,if_pos z] at hfe;omega
 obtain⟨r1,r2,hbb',_⟩:=nk hb v z n;rw[if_neg v,if_neg z] at hfe
 by_cases h1:(c=x∨c=y)∧(b=x∨b=y)
 · rw[if_pos h1.1,if_pos h1.2]
   cases p
   · exfalso
     rcases h1 with ⟨rfl|rfl,rfl|rfl⟩
     · exact hcb rfl
     · exact bw h2 hl (q1 rfl) (r2 rfl) hp
     · exact bw h2 hl (r1 rfl) (q2 rfl) (iv.symm hp)
     · exact hcb rfl
   · simp
 · exact(h _ (c5 hc) h0).2 _ (c5 hb) (ab hf hc hb hcb h1) hbb' hfe p (yc h2 hl hc hb q1 q2 r1 r2 hp)
lemma jb {k t:ℕ}{S:I ℕ}(hl:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(ht:0< t) : ∃ f σ,SG N m T S (k+1 - t - S.card) f σ (decide (t=1)):=by
 induction hl with
 | stop=>omega
 | @un k0 t0 a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (b4 _ _ (by simp[h]));have h1:=(hu.min hl hm).size.1;rw[A1 hf] at h1
  rcases G9 t0 with rfl|ht0
  · refine⟨λ_=>0,λ_=>true,λ c hc hbc=>?_⟩;obtain⟨rfl,ha⟩:=r7 hl hc hbc;refine⟨by rw[B4 ha];dsimp only;omega,λ b hb hcb hbb=>absurd (r7 hl hb hbb).1.symm hcb⟩
  obtain⟨f,σ,h⟩:=ih (hu.min hl hm).2 ht0;rw[A1 hf] at h;have hq:∀ {p:J},decide (t0+1=1)=true->p=true:=λ e=>by simp at e;omega
  by_cases ha:a∈U
  · have eS:insert a U=U:=B4 ha
    have tb:∀ {c},c∈U->c≠a->cy N m T U c->cy N m T (insert (a^^^m) U) c∧f c< k0+1 - t0 - (U.card+1):=by intro c hc n hbc;have v:=ek (by simp[hc]:c∈insert a U) (λ e=>absurd e n) (by rwa[eS]);rw[if_neg n] at v;exact⟨v,(h c (by simp[hc]) v).1⟩
    rw[eS];refine⟨λ c=>if c=a then k0 - t0 - U.card else f c,σ,λ c hc hbc=>?_⟩
    by_cases n:c=a
    · subst n;refine⟨by simp;omega,λ b hb hcb hbb hfe=>?_⟩;have:=(tb hb (C3 hcb) hbb).2;simp[C3 hcb] at hfe;omega
    · obtain⟨v,h4⟩:=tb hc n hbc;refine⟨by simp[n];omega,λ b hb hcb hbb hfe p hp=>?_⟩
      by_cases z:b=a
      · subst z;simp[n] at hfe;omega
      · simp only[n,z,if_false] at hfe;have h2:=uy (by simp[hc]:c∈insert a U) (by simp[hb]:b∈insert a U) (λ e=>absurd e n) (λ e=>absurd e z) (by rwa[eS]);simp only[n,z,if_false,decide_false,Bool.xor_false] at h2;exact⟨((h c (by simp[hc]) v).2 b (by simp[hb]) hcb (tb hb z hbb).1 hfe p h2).1,hq⟩
  · refine⟨λ c=>f (if c=a then a^^^m else c),λ c=>σ (if c=a then a^^^m else c) ^^ decide (c=a),λ c hc hbc=>?_⟩;have v:=ek hc (λ_=>ha) hbc;refine⟨by have:=(h _ (ah hc) v).1;rw[A1 ha];dsimp only;omega,λ b hb hcb hbb hfe p hp=>⟨?_,hq⟩⟩;have:=((h _ (ah hc) v).2 _ (ah hb) (vm hf hc hb hcb) (ek hb (λ_=>ha) hbb) hfe _ (uy hc hb (λ_=>ha) (λ_=>ha) hp)).1;dsimp only;generalize σ (if c=a then a^^^m else c)=s1 at this⊢
    generalize σ (if b=a then a^^^m else b)=s2 at this⊢
    generalize decide (c=a)=e1 at this⊢
    generalize decide (b=a)=e2 at this⊢
    revert this;cases s1<;>cases s2<;>cases e1<;>cases e2<;>cases p<;>decide
 | @bi k0 t0 d x y U hxy hal hl ih =>
  have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨hxy,U,rfl,rfl,hal⟩;have hf:op d x y∉U:=λ h=>hu.fresh hl hm (b4 _ _ (by simp[h]));have h0:=hu.min hl hm;have h1:=h0.size.1;obtain⟨f,σ,h⟩:=ih h0.2 ht;rw[A1 hf] at h h1;refine⟨_,_,(ac3 hxy hl hf h).mono ?_⟩
  have h3:(insert x (insert y U)).card+(if x∈U then 1 else 0)+(if y∈U then 1 else 0)=U.card+2:=by by_cases hx:x∈U<;>by_cases hy:y∈U<;>simp[hx,hy,A1,hxy]
  split_ifs at h3⊢<;>omega
lemma vp {k:ℕ}{S:I ℕ}(d:Live R m T k 1 S)(e:a0 m T k 1 (C m (S:Set ℕ))) : ∃ (x:ℕ) (f:ℕ->ℕ),S.card+x=k∧(∀ a∈S,cy N m T S a->f a< x) ∧ ∀ a∈S,∀ b∈S,a≠b->cy N m T S a->cy N m T S b->iv N m T S a b->f a≠f b:=by obtain⟨f,σ,h⟩:=jb (N:=N) d e one_pos;refine⟨k+1 - 1 - S.card,f,by have:=(Min.size ⟨d,e⟩).1;omega,λ a ha hb=>(h a ha hb).1,λ a ha b hb hab hba hbb hc hf=>?_⟩;have:=((h a ha hba).2 b hb hab hbb hf false hc).2 rfl;simp at this
def e5 (N:ℕ)(p:Bool)(w i:ℕ):Bool := bif p then w.testBit i&&!w.testBit (N+i) else !w.testBit i&&w.testBit (N+i)
def ai (N:ℕ)(π:ℕ->Bool)(S:Finset ℕ)(a i:ℕ):Prop := e5 N (π a) a i=true∧∀ c∈S,c≠a->e5 N (π c) c i=false
lemma c9 {p:J}{w i:ℕ}(h:e5 N p w i=true):a9 N true w i=true:=by revert h;unfold e5 a9;cases p<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
lemma m4 {p:J}{w i:ℕ}(h:e5 N p w i=true):w.testBit i=p:=by revert h;unfold e5;cases p<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
lemma af {k t:ℕ}{S:I ℕ}(hl:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1) : ∃ π:ℕ->J, (∀ i,Lg N m T i->∃ w∈S,e5 N (π w) w i=true) ∧ (∀ {i1 i2 j1 j2 a b:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 -> a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> ai N π S a i1->ai N π S b i2->ai N π S a j1->ai N π S b j2->False) ∧ (t=0->∀ w∈S,π w=true) ∧ (t=1->∀ {i1 i2 j1 j2 a b1 b2:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 -> a∈S->b1∈S->b2∈S->π a=true->π b1=false->π b2=false -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> ai N π S a i1->ai N π S b1 i2->ai N π S a j1->ai N π S b2 j2->False):=by
 induction hl with
 | stop =>
  refine⟨λ_=>true,λ i hi=>⟨T,by simp,by simp[e5,hi.2.2.1,hi.2.2.2]⟩,?_,λ_ _ _=>rfl,λ h=>by omega⟩
  intro _ _ _ _ a b _ _ _ _ ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U hl ih =>
  obtain⟨ha,hf,hc',h5⟩:=cx hl hm (by omega);obtain⟨π',hcov',hrect',ht0',_⟩:=ih h5.2 hc';let π:ℕ->J:=λ c=>if c=a then !π' (a^^^m) else π' c
  have h6:∀ {i:ℕ},Lg N m T i->e5 N (!π' (a^^^m)) a i=e5 N (π' (a^^^m)) (a^^^m) i:=by
   intro i hi;unfold e5;simp only[B7,hi.1,hi.2.1]
   cases π' (a^^^m)<;>cases a.testBit i<;>cases a.testBit (N+i)<;>rfl
  have q2:∀ {c:ℕ},c∈insert a U->(if c=a then a^^^m else c)∈insert (a^^^m) U:=by intro c hcS;split_ifs with h<;>simp at hcS⊢;grind
  have b0:∀ {c1 c2:ℕ},c1∈insert a U->c2∈insert a U->c1≠c2 ->
    (if c1=a then a^^^m else c1)≠(if c2=a then a^^^m else c2):=by
   intro c1 c2 h1 h2 h12;simp only[A4] at h1 h2
   split_ifs with p q q
   · exact absurd (p.trans q.symm) h12
   · intro e;exact hf (e ▸ h2.resolve_left q)
   · intro e;exact hf (e ▸ h1.resolve_left p)
   · exact h12
  have f:∀ {c i:ℕ},Lg N m T i->c∈insert a U->ai N π (insert a U) c i ->
    ai N π' (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
   intro c i hi hcS hu
   by_cases h4:c=a
   · subst c;rw[if_pos rfl];refine⟨by have h1:=hu.1;simp only[π,if_pos rfl] at h1;rwa[<-h6 hi],λ x hx hne'=>?_⟩;simp only[A4] at hx;have h9:x∈U:=hx.resolve_left hne';have q0:x≠a:=λ e=>ha (e ▸ h9);have h2:=hu.2 x (by simp[h9]) q0;simpa only [π,if_neg q0] using h2
   · rw[if_neg h4];refine⟨by have h1:=hu.1;simpa only [π,if_neg h4] using h1,λ x hx hne'=>?_⟩;simp only[A4] at hx
     rcases hx with rfl|h9
     · have h2:=hu.2 a (by simp) (C3 h4);simp only[π,if_pos rfl] at h2;rwa[<-h6 hi]
     · have q0:x≠a:=λ e=>ha (e ▸ h9);have h2:=hu.2 x (by simp[h9]) hne';simpa only [π,if_neg q0] using h2
  have h0:∀ {i1 i2 j1 j2 c1 c2:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 ->
    c1∈insert a U->c2∈insert a U->c1≠c2 ->
    (∀ w∈insert a U,w.testBit i1=w.testBit i2)->(∀ w∈insert a U,w.testBit (N+j1)=w.testBit (N+j2)) ->
    ai N π (insert a U) c1 i1->ai N π (insert a U) c2 i2->ai N π (insert a U) c1 j1->ai N π (insert a U) c2 j2->False:=by
   intro i1 i2 j1 j2 c1 c2 l1 l2 l3 l4 h1 h2 h12 r1 r2 u1 u2 u3 u4
   refine hrect' l1 l2 l3 l4 (q2 h1) (q2 h2) (b0 h1 h2 h12) ?_ ?_
    (f l1 h1 u1) (f l2 h2 u2) (f l3 h1 u3) (f l4 h2 u4)
   · intro w hw;simp at hw
     rcases hw with rfl|hw
     · simp[r1 a (by simp),l1.1,l2.1]
     · exact r1 w (by simp[hw])
   · intro w hw;simp at hw
     rcases hw with rfl|hw
     · simp[r2 a (by simp),l3.2.1,l4.2.1]
     · exact r2 w (by simp[hw])
  refine⟨π,λ i hi=>?_,h0,λ h=>by omega,?_⟩
  · obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
    rcases hw with rfl|hwU
    · exact⟨a,by simp,by simp only[π,if_pos rfl];rw[h6 hi];exact hs⟩
    · have b3:w≠a:=λ e=>ha (e ▸ hwU);exact⟨w,by simp[hwU],by simpa only [π,if_neg b3] using hs⟩
  · intro a1 i1 i2 j1 j2 c b1 b2 l1 l2 l3 l4 hcS hb1 hb2 hpc hpb1 hpb2 r1 r2 u1 u2 u3 u4;have q6:t=0:=by omega
    have q1:=ht0' q6
    have c3:b1=a:=by
     by_contra hne';have q7:b1∈U:=by simp at hb1;exact hb1.resolve_left hne'
     have q4:=q1 b1 (by simp[q7]);simp only[π,if_neg hne',q4] at hpb1;simp at hpb1
    have c4:b2=a:=by
     by_contra hne';have q8:b2∈U:=by simp at hb2;exact hb2.resolve_left hne'
     have q5:=q1 b2 (by simp[q8]);simp only[π,if_neg hne',q5] at hpb2;simp at hpb2
    subst b1;subst b2;have h4:c≠a:=λ e=>by rw[e,hpb1] at hpc;simp at hpc
    exact h0 l1 l2 l3 l4 hcS hb1 h4 r1 r2 u1 u2 u3 u4
 | @bi k t d x y U hxy hal hl ih =>
  obtain⟨hx,hy,hf,hc',h5⟩:=x4 hxy hal hl hm (by omega);obtain⟨π',hcov',hrect',ht0',ht1'⟩:=ih h5.2 hc';let π:ℕ->J:=λ c=>if c=x∨c=y then π' (op d x y) else π' c
  have n:∀ c,π c=π' (if c=x∨c=y then op d x y else c):=by intro c;dsimp only[π];split_ifs<;>rfl
  have f:∀ {c i:ℕ},Lg N m T i->c∈insert x (insert y U)->ai N π (insert x (insert y U)) c i ->
    ai N π' (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i:=by
   intro c i hi hcS hu
   by_cases h3:c=x∨c=y
   · rw[if_pos h3]
     have hU:∀ w∈U,e5 N (π' w) w i=false:=by
      intro w hw;have h7:w≠x:=λ e=>hx (e ▸ hw);have h8:w≠y:=λ e=>hy (e ▸ hw);have c0:w≠c:=by rintro rfl;rcases h3 with rfl|rfl;exacts [hx hw,hy hw]
      have h2:=hu.2 w (by simp[hw]) c0;simpa only [π,h7,h8,or_self,if_false] using h2
     obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
     rcases hw with rfl|hw
     · refine⟨hs,λ z hz hne'=>?_⟩;simp only[A4] at hz;exact hU z (hz.resolve_left hne')
     · rw[hU w hw] at hs;simp at hs
   · rw[if_neg h3];push Not at h3;refine⟨by have h1:=hu.1;simpa only [π,h3.1,h3.2,or_self,if_false] using h1,λ w hw hne'=>?_⟩;simp only[A4] at hw
     rcases hw with rfl|hw
     · have a2:=hu.2 x (by simp) (C3 h3.1);have a4:=hu.2 y (by simp) (C3 h3.2);simp only[π,true_or,or_true,if_true] at a2 a4;revert a2 a4;unfold e5;simp only[b5]
       cases π' (op d x y)<;>cases d<;>cases x.testBit i<;>cases x.testBit (N+i) <;>
        cases y.testBit i<;>cases y.testBit (N+i)<;>simp
     · have h7:w≠x:=λ e=>hx (e ▸ hw);have h8:w≠y:=λ e=>hy (e ▸ hw);have h2:=hu.2 w (by simp[hw]) hne';simpa only [π,h7,h8,or_self,if_false] using h2
  refine⟨π,λ i hi=>?_,?_,?_,?_⟩
  · obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
    rcases hw with rfl|hw
    · by_cases a3:e5 N (π' (op d x y)) x i=true
      · exact⟨x,by simp,by simpa only [π,true_or,if_true] using a3⟩
      · refine⟨y,by simp,?_⟩;simp only[π,or_true,if_true];revert hs a3;unfold e5;simp only[b5]
        cases π' (op d x y)<;>cases d<;>cases x.testBit i<;>cases x.testBit (N+i) <;>
         cases y.testBit i<;>cases y.testBit (N+i)<;>simp
    · have h7:w≠x:=λ e=>hx (e ▸ hw);have h8:w≠y:=λ e=>hy (e ▸ hw);exact⟨w,by simp[hw],by simpa only [π,h7,h8,or_self,if_false] using hs⟩
  · intro i1 i2 j1 j2 c1 c2 l1 l2 l3 l4 h1 h2 h12 r1 r2 u1 u2 u3 u4
    by_cases v:(c1=x∨c1=y)∧(c2=x∨c2=y)
    · have v1:=(f l1 h1 u1).1;have v2:=(f l2 h2 u2).1;have v3:=(f l3 h1 u3).1;have v4:=(f l4 h2 u4).1;rw[if_pos v.1] at v1 v3;rw[if_pos v.2] at v2 v4
      have q3:op d x y=op d c1 c2:=by
       rcases v with ⟨rfl|rfl,rfl|rfl⟩
       · exact absurd rfl h12
       · rfl
       · exact g6 _ _ _
       · exact absurd rfl h12
      have q4:π c1=π' (op d c1 c2):=by rw[<-q3];simp only[π,v.1,if_true]
      have q5:π c2=π' (op d c1 c2):=by rw[<-q3];simp only[π,v.2,if_true]
      rw[q3] at v1 v2 v3 v4;have e1:=r1 c2 h2;have e2:=r2 c2 h2;have n1:=u1.2 c2 h2 (C3 h12);have n3:=u3.2 c2 h2 (C3 h12);have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;rw[q4] at s1 s3;rw[q5] at s2 s4 n1 n3;revert e1 e2 n1 n3 s1 s2 s3 s4 v1 v2 v3 v4;unfold e5;simp only[b5]
      cases π' (op d c1 c2)<;>cases d<;>simp<;>grind
    · refine hrect' l1 l2 l3 l4 (c5 h1) (c5 h2) (ab hf h1 h2 h12 v) ?_ ?_
       (f l1 h1 u1) (f l2 h2 u2) (f l3 h1 u3) (f l4 h2 u4)
      · intro w hw;simp at hw
        rcases hw with rfl|hw
        · simp only[b5,r1 x (by simp),r1 y (by simp)]
        · exact r1 w (by simp[hw])
      · intro w hw;simp at hw
        rcases hw with rfl|hw
        · simp only[b5,r2 x (by simp),r2 y (by simp)]
        · exact r2 w (by simp[hw])
  · intro q6 w hw;rw[n];exact ht0' q6 _ (c5 hw)
  · intro a1 i1 i2 j1 j2 c b1 b2 l1 l2 l3 l4 hcS hb1 hb2 hpc hpb1 hpb2 r1 r2 u1 u2 u3 u4
    refine ht1' a1 l1 l2 l3 l4 (c5 hcS) (c5 hb1) (c5 hb2)
     (by rwa[<-n]) (by rwa[<-n]) (by rwa[<-n]) ?_ ?_
     (f l1 hcS u1) (f l2 hb1 u2) (f l3 hcS u3) (f l4 hb2 u4)
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b5,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b5,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
lemma y7 {k0 t:ℕ}{d:J}{x y:ℕ}{U:I ℕ}(h5:x≠y)(z1:Al R d x y)(h6:Live R m T k0 t (insert (op d x y) U))(hm:a0 m T (k0+1) t (C m ((insert x (insert y U):I ℕ):Set ℕ)))(b1:x∈U)(q4:y∉U)(hc:(insert x (insert y U)).card+t=k0+1){w0 a b:ℕ}(w2:w0∈insert x (insert y U))(q8:cy N m T (insert x (insert y U)) w0)(ha:a∈insert x (insert y U))(hb:b∈insert x (insert y U))(q5:a≠b)(b0:Ht N m T true (insert x (insert y U)) a b):False:=by
 have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨h5,U,rfl,rfl,z1⟩;have z3:op d x y∉insert x (insert y U):=λ h=>hu.fresh h6 hm (b4 _ _ (by simpa using h));have hf:op d x y∉U:=λ h=>z3 (by simp[h]);have eS:insert x (insert y U)=insert y U:=B4 (by simp[b1]);have h9:=hu.min h6 hm
 have h0:(insert (op d x y) U).card+t=k0+1:=by rw[A1 hf];rw[eS,A1 q4] at hc;omega
 have hw0x:w0=x:=by by_contra hne;obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=iy h5 h6 w2 (λ e=>absurd e hne) (λ_=>q4) q8;have n:=ax h6 h9.2 h0 li lj (c5 w2) ui uj;rw[pi,pj] at n;simp at n
 subst w0;obtain⟨π,hcov',hrect',-⟩:=af h6 h9.2 h0
 have h4:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) x i ->
   (π x=x.testBit i∧e5 N (π x) x i=true) ∨
   (π (op d x y)=x.testBit i∧e5 N (π (op d x y)) (op d x y) i=true):=by
  intro i hi uxi;obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
  rcases hw with rfl|hw
  · right;have f2:=c9 hs;have c4:=m4 hs;have n:=fm uxi.1 (uxi.2 y (by simp) (C3 h5)) f2;rw[c4] at n;exact⟨n,hs⟩
  · by_cases q3:w=x
    · subst w;left;exact⟨(m4 hs).symm,hs⟩
    · exfalso;have:=uxi.2 w (by simp[hw]) q3;rw[c9 hs] at this;simp at this
 have h7:π x≠π (op d x y):=by
  obtain⟨ip,ineg,lip,b2,uip,c2,pip,b3⟩:=q8;have h1:=h4 lip uip;rw[pip] at h1;have h2:=h4 b2 c2;rw[b3] at h2
  rcases h1 with ⟨p1,_⟩|⟨p1,_⟩<;>rcases h2 with ⟨p2,_⟩|⟨p2,_⟩<;>simp_all
 have h3:∀ {c:ℕ},c∈insert x (insert y U)->x≠c->Ht N m T true (insert x (insert y U)) x c->False:=by
  intro c hcS hxc hht';obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hht'
  have w1:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) x i ->
    ai N π (insert (op d x y) U) (if π x=x.testBit i then x else op d x y) i:=by
   intro i hi uxi
   have hU:∀ w∈U,w≠x->e5 N (π w) w i=false:=by intro w hw q3;by_contra k;rw[D2] at k;have:=uxi.2 w (by simp[hw]) q3;rw[c9 k] at this;simp at this
   have q6:π x≠x.testBit i->e5 N (π x) x i=false:=by intro f;by_contra k;rw[D2] at k;exact f (m4 k).symm
   have q0:π (op d x y)≠x.testBit i->e5 N (π (op d x y)) (op d x y) i=false:=by intro f;by_contra k;rw[D2] at k;have n:=fm uxi.1 (uxi.2 y (by simp) (C3 h5)) (c9 k);rw[m4 k] at n;exact f n
   rcases h4 hi uxi with ⟨q1,q2⟩|⟨q1,q2⟩
   · rw[if_pos q1];refine⟨q2,λ w hw f=>?_⟩;simp only[A4] at hw
     rcases hw with rfl|hw
     · exact q0 (by rw[<-q1];exact h7.symm)
     · exact hU w hw f
   · have x1:π x≠x.testBit i:=by rw[<-q1];exact h7
     rw[if_neg x1];refine⟨q2,λ w hw f=>?_⟩;simp only[A4] at hw
     rcases hw with rfl|hw
     · exact absurd rfl f
     · by_cases q3:w=x
       · subst w;exact q6 x1
       · exact hU w hw q3
  have g2:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) c i ->
    ai N π (insert (op d x y) U) (if c=y then op d x y else c) i:=by
   intro i hi uci;have v:=e7 (A6 rfl) h6 hi hcS (λ e=>absurd e hxc.symm) (λ_=>q4) uci;simp only[hxc.symm,H1] at v;obtain⟨w,hw,hs⟩:=hcov' i hi
   have hweq:w=(if c=y then op d x y else c):=by by_contra f;have:=v.2 w hw f;rw[c9 hs] at this;simp at this
   subst w;refine⟨hs,λ z hz f=>?_⟩;by_contra k;rw[D2] at k;have:=v.2 z hz f;rw[c9 k] at this;simp at this
  have x2:=w1 l1 u1;have c3:=w1 l3 u3;rw[<-p1] at c3;have c0:=g2 l2 u2;have c1:=g2 l4 u4;let zx:=if π x=x.testBit i1 then x else op d x y;let zc:=if c=y then op d x y else c;have hzx:zx∈insert (op d x y) U:=by dsimp only[zx];split_ifs<;>simp[b1]
  have hzc:zc∈insert (op d x y) U:=by
   have k:c=y∨c∈U:=by rw[eS] at hcS;simpa using hcS
   dsimp only[zc];split_ifs with h;simp;simp[k.resolve_left h]
  by_cases h8:zx=zc
  · have q7:zx=op d x y∧c=y:=by
     dsimp only[zx,zc] at h8;have k:c=y∨c∈U:=by rw[eS] at hcS;simpa using hcS
     split_ifs at h8 with q1 q2 q2
     · exfalso;exact hf (h8 ▸ b1)
     · exact absurd h8 hxc
     · exact⟨by dsimp only[zx];rw[if_neg q1],q2⟩
     · exfalso;exact hf (h8.symm ▸ k.resolve_left q2)
    obtain⟨hzx',hcy⟩:=q7;subst c;have a1:ai N π (insert (op d x y) U) zx i1:=x2;have a2:ai N π (insert (op d x y) U) zx j1:=c3;rw[hzx'] at a1 a2;have v1:a9 N true (op d x y) i1=true:=c9 a1.1;have v3:a9 N true (op d x y) j1=true:=c9 a2.1;have v2:a9 N true (op d x y) i2=true:=c9 (by simp only[if_pos rfl] at c0;exact c0.1);have v4:a9 N true (op d x y) j2=true:=c9 (by simp only[if_pos rfl] at c1;exact c1.1);have e1:=r1 x (by simp);have e2:=r2 x (by simp);have y1:=r1 y (by simp);have y2:=r2 y (by simp);have n1:=u1.2 y (by simp) (C3 h5);have n3:=u3.2 y (by simp) (C3 h5);have n2:=u2.2 x (by simp) h5;have n4:=u4.2 x (by simp) h5;have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;revert e1 e2 y1 y2 n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2;unfold a9;simp only[b5,B1]
    cases d<;>simp<;>grind
  · refine hrect' l1 l2 l3 l4 hzx hzc h8 ?_ ?_ x2 c0 c3 c1
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b5,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b5,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
 by_cases a3:a=x
 · subst a;exact h3 hb q5 b0
 · by_cases a4:b=x
   · subst b;exact h3 ha q5.symm b0.symm
   · have f0:=cd h5 (A6 rfl) h6 ha hb (λ e=>absurd e a3) (λ_=>q4) (λ e=>absurd e a4) (λ_=>q4) b0;simp only[a3,a4,H1] at f0;have z0:a=y∨a∈U:=by rw[eS] at ha;simpa using ha
     have z2:b=y∨b∈U:=by rw[eS] at hb;simpa using hb
     have f:(if a=y then op d x y else a)≠(if b=y then op d x y else b):=by
      split_ifs with p q q
      · exact absurd (p.trans q.symm) q5
      · intro e;exact hf (e ▸ z2.resolve_left q)
      · intro e;exact hf (e ▸ z0.resolve_left p)
      · exact q5
     obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,_,_⟩:=f0;exact ri h6 h9.2 h0 l1 l2 l3 l4 (by simpa[a3] using c5 ha) (by simpa[a4] using c5 hb) f r1 r2 u1 u2 u3 u4
lemma rq {π:ℕ->J}{S:I ℕ}{c i:ℕ}(d:∃ w∈S,e5 N (π w) w i=true)(h:∀ w∈S,w≠c->a9 N true w i=true->e5 N (π w) w i=false):ai N π S c i:=by
 obtain⟨w,hw,hs⟩:=d;refine⟨?_,λ w' hw' hne=>?_⟩
 · by_contra hc;rw[Bool.not_eq_true] at hc;have:=h w hw (λ e=>by rw[e] at hs;rw[hs] at hc;simp at hc) (c9 hs);rw[hs] at this;simp at this
 · by_contra hc;rw[D2] at hc;have:=h w' hw' hne (c9 hc);rw[hc] at this;simp at this
lemma uu {k0 t0 x:ℕ}{U:I ℕ}(hl:Live R m T k0 t0 (insert (x^^^m) U))(hm:a0 m T (k0+1) (t0+1) (C m ((insert x U:I ℕ):Set ℕ)))(h7:x∈U)(f:(insert x U).card+(t0+1)=k0+1){w0 a b:ℕ}(h0:w0∈insert x U)(n:cy N m T (insert x U) w0)(ha:a∈insert x U)(hb:b∈insert x U)(h4:a≠b)(z:Ht N m T true (insert x U) a b):False:=by
 have hu:Un m x (insert x U) (insert (x^^^m) U):=⟨U,rfl,rfl⟩;have hf:x^^^m∉U:=λ h=>hu.fresh hl hm (b4 _ _ (by simp[h]));have k:=hu.min hl hm;have eS:insert x U=U:=B4 h7;have ht:(insert (x^^^m) U).card+t0=k0+1:=by rw[A1 hf];rw[eS] at f;omega
 have tu:∀ {c i},c≠x->Lg N m T i->c∈insert x U->Uq N true (insert x U) c i->Uq N true (insert (x^^^m) U) c i :=λ d hi f h=>by simpa[d] using j7 hi (λ e=>absurd e d) f h
 have mU:∀ {c},c∈insert x U->c∈insert (x^^^m) U:=λ h=>by rw[eS] at h;simp[h]
 have q3:w0=x:=by by_contra hne;obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=n;have t:=ax hl k.2 ht li lj (mU h0) (tu hne li h0 ui) (tu hne lj h0 uj);rw[pi,pj] at t;simp at t
 subst w0;obtain⟨π,hcov',hrect',-⟩:=af hl k.2 ht
 have d:∀ {i},Lg N m T i->Uq N true (insert x U) x i ->
   e5 N (π x) x i=true∨e5 N (π (x^^^m)) (x^^^m) i=true:=by
  intro i hi u;obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
  rcases hw with rfl|hw
  · exact A5 hs
  · by_cases h3:w=x
    · subst w;exact A6 hs
    · have:=u.2 w (by simp[hw]) h3;rw[c9 hs] at this;simp at this
 have hp:π (x^^^m)=π x:=by
  obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=n;have h1:=d li ui;have h2:=d lj uj;have q1:=ui.1;have q2:=uj.1;revert h1 h2 q1 q2;unfold e5 a9;simp only[B7,li.1,li.2.1,lj.1,lj.2.1,pi,pj]
  cases π x<;>cases π (x^^^m)<;>cases x.testBit (N+i)<;>cases x.testBit (N+j)<;>simp
 have h9:∀ {i},Lg N m T i->Uq N true (insert x U) x i ->
   ai N π (insert (x^^^m) U) (if x.testBit i=π x then x else x^^^m) i:=by
  intro i hi u;refine rq (hcov' i hi) λ w hw hne hsw=>?_;by_contra f;rw[D2] at f;have h5:=m4 f;simp only[A4] at hw
  rcases hw with rfl|hw
  · rw[hp,B7,hi.1] at h5;rw[if_neg (by cases x.testBit i<;>cases π x<;>simp_all)] at hne;exact hne rfl
  · by_cases h3:w=x
    · subst w;rw[if_pos h5] at hne;exact hne rfl
    · have:=u.2 w (by simp[hw]) h3;rw[hsw] at this;simp at this
 have h8:∀ {c i},c≠x->c∈insert x U->Lg N m T i->Uq N true (insert x U) c i->ai N π (insert (x^^^m) U) c i :=λ{c i} d f hi u=>rq (hcov' i hi) λ w hw hne hsw=>by have:=(tu d hi f u).2 w hw hne;rw[hsw] at this;simp at this
 have q0:∀ {c},c∈insert x U->c≠x->Ht N m T true (insert x U) x c->False:=by
  intro c f d hh;obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,_⟩:=hh;have z3:=h9 l3 u3;rw[<-p1] at z3;refine hrect' l1 l2 l3 l4 ?_ (mU f) ?_ (bm l1.1 l2.1 r1) (bm l3.2.1 l4.2.1 r2) (h9 l1 u1) (h8 d f l2 u2) z3 (h8 d f l4 u4)
  · split_ifs<;>simp[h7]
  · rw[eS] at f
    split_ifs<;>intro e
    · exact d e.symm
    · exact hf (e ▸ f)
 by_cases v:a=x
 · subst a;exact q0 hb (C3 h4) z
 · by_cases h6:b=x
   · subst b;exact q0 ha v z.symm
   · have hh:=ql ha hb (λ e=>absurd e v) (λ e=>absurd e h6) z;simp only[v,h6,if_false] at hh;obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,_,_⟩:=hh;exact ri hl k.2 ht l1 l2 l3 l4 (mU ha) (mU hb) h4 r1 r2 u1 u2 u3 u4
lemma ee {k t:ℕ}{S:I ℕ}(n:Live R m T k t S):0< t -> a0 m T k t (C m (S:Set ℕ))->S.card+t=k -> ∀ {w0 a b:ℕ},w0∈S->cy N m T S w0 -> a∈S->b∈S->a≠b->Ht N m T true S a b->False:=by
 induction n with
 | stop=>intro h;omega
 | @un k0 t0 x U n ih =>
  intro _ hm hc w0 a b hw0 hbad ha hb hab hht
  by_cases e:x∈U
  · exact uu n hm e (by omega) hw0 hbad ha hb hab hht
  rcases G9 t0 with rfl|ht0
  · exact e (r7 n hw0 hbad).2
  have hu:Un m x (insert x U) (insert (x^^^m) U):=⟨U,rfl,rfl⟩;have hf:x^^^m∉U:=λ h=>hu.fresh n hm (b4 _ _ (by simp[h]))
  exact ih ht0 (hu.min n hm).2 (by rw[A1 hf];rw[A1 e] at hc;omega)
   (ah hw0) (ek hw0 (λ_=>e) hbad) (ah ha) (ah hb) (vm hf ha hb hab)
   (ql ha hb (λ_=>e) (λ_=>e) hht)
 | @bi k0 t0 d x y U hxy hal n ih =>
  intro htp hm hc w0 a b hw0 hbad ha hb hab hht;have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨hxy,U,rfl,rfl,hal⟩;have h2:op d x y∉insert x (insert y U):=λ h=>hu.fresh n hm (b4 _ _ (by simpa using h));have hf:op d x y∉U:=λ h=>h2 (by simp[h]);have z:=hu.min n hm
  by_cases e:x∈U
  · by_cases f:y∈U
    · have eS:insert x (insert y U)=U:=by rw[B4 f,B4 e]
      have h3:=z.size.1;rw[A1 hf] at h3;rw[eS] at hc;omega
    · exact y7 hxy hal n hm e f hc hw0 hbad ha hb hab hht
  · by_cases f:y∈U
    · have h0:insert x (insert y U)=insert y (insert x U):=E1 _ _ _;rw[g6] at n;rw[h0] at hm hc hw0 hbad ha hb hht;exact y7 hxy.symm hal.symm n hm f e hc hw0 hbad ha hb hab hht
    · have h1:(insert (op d x y) U).card+t0=k0:=by
       rw[A1 (by simp[hxy,e]),A1 f] at hc;rw[A1 hf];omega
      by_cases v:(a=x∨a=y)∧(b=x∨b=y)
      · have:Ht N m T true (insert x (insert y U)) x y:=by
         rcases v with ⟨rfl|rfl,rfl|rfl⟩
         · exact absurd rfl hab
         · exact hht
         · exact hht.symm
         · exact absurd rfl hab
        exact gn hxy (A6 rfl) n e f this
      · exact ih htp z.2 h1 (c5 hw0) (iy hxy n hw0 (λ_=>e) (λ_=>f) hbad)
         (c5 ha) (c5 hb) (ab hf ha hb hab v)
         (cd hxy (A6 rfl) n ha hb (λ_=>e) (λ_=>f) (λ_=>e) (λ_=>f) hht)
end v3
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
 sp1:Nat
structure X where
 w:W
 s:Nat
 p:Nat
 q:Nat
 u:Nat
 r0:Bool
 u0:Bool
 t0:Nat
 tN:Nat
structure HF where
 x:Nat
 y:Nat
structure Cm where
 a:List HF
 b:List HF
structure BV where
 g1:Nat
 g0:Nat
structure CmB where
 a:List BV
 b:List BV
def NN : Nat:=0x2c8
def AA : Nat:=0x7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7ffffbffffdffffefffff7ffffbffffdffffefffff7ffffbffffdffffefffff7ffffbffffdffffefffff000000000
def HX : Nat:=0x800004000020000100000800004000020000100000800004000020000100000800004000020000100000000000000
def HY : Nat:=0x8000400020001000080004000200010000800040002000100008000400020001000080004000200010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable section core
def ud (l s a b c r:Nat):W := (λ p=>(λ q=>(λ pq=>⟨s,a,b,c,r,p,q,Nat.xor p pq,Nat.xor q pq,Nat.xor p q⟩) (Nat.land p q)) (Nat.land (Nat.shiftRight s NN) l)) (Nat.land s l)
def mi (d:Bool)(w:W):Nat:=@Bool.rec (λ_=>Nat) w.sp0 w.sp1 d
def tx (v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ_ _ ih=>Nat.succ ih) v
def ry (d:Bool)(v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ w _ ih=>Nat.lor (mi d w) ih) v
def es (l:Nat)(v:List W):Nat->Nat->Nat->(Nat->Nat->Bool)->Bool := @List.rec _ (λ_=>Nat->Nat->Nat->(Nat->Nat->Bool)->Bool) (λ a b c3 k=>@Bool.rec (λ_=>Bool) false (k (Nat.xor l b) (Nat.xor b c3)) (Nat.beq a l)) (λ w _ ih a b c3 k=>ih (Nat.lor a w.sp1) (Nat.lor b (Nat.land a w.sp1)) (Nat.lor c3 (Nat.land b w.sp1)) k) v
def er (l:Nat)(v:List W):Nat->Nat->(Nat->Bool)->Bool := @List.rec _ (λ_=>Nat->Nat->(Nat->Bool)->Bool) (λ a b k=>@Bool.rec (λ_=>Bool) false (k (Nat.xor l b)) (Nat.beq a l)) (λ w _ ih a b k=>ih (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k) v
def st (n:Nat)(f:Nat->Bool):Bool:=@Nat.rec (λ_=>Bool) (f 0) (λ m _=>f m) (Nat.add n 1)
def sp (d:Bool)(l s:Nat):Nat := @Bool.rec (λ_=>Nat) ((λ x=>Nat.xor x (Nat.land x (Nat.shiftRight s NN))) (Nat.land s l)) (Nat.land (Nat.xor s (Nat.shiftRight s NN)) l) d
def cov (d:Bool)(l:Nat)(v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>Nat.lor (sp d l w.s) ih) v
def m0 (d:Bool)(l:Nat)(v:List W):Nat->Nat->Nat := @List.rec _ (λ_=>Nat->Nat->Nat) (λ_ b=>b) (λ w _ ih a b=>(λ u=>ih (Nat.lor a u) (Nat.lor b (Nat.land a u))) (sp d l w.s)) v
def kw (d:Bool)(l:Nat)(v:List W):Nat:=m0 d l v 0 0
def bx (f e:Nat):Bool:=@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land (Nat.land f e) HY) 0)) false (Nat.beq (Nat.land (Nat.land f HX) e) 0)
def tv (f:Nat)(m:List Nat):Bool:=(@List.rec _ (λ_=>Bool) (false) (λ e _ ih=>(@Bool.rec (λ_=>Bool) (ih) (true) (bx f e))) (m))
def gj (d:Bool)(l o:Nat)(w:W):Nat:=Nat.add (Nat.land (sp d l w.s) o) AA
def ar (d:Bool)(l o:Nat)(w:W):Nat := (λ u=>@Bool.rec (λ_=>Nat) (Nat.add u AA) (@Bool.rec (λ_=>Nat) (Nat.add u AA) (gj true l o w) (Nat.beq u 0)) d) (Nat.land (sp false l w.s) o)
def f8 (f:Nat):HF:=⟨Nat.land f HX,Nat.land f HY⟩
def c8 (a b:HF):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land a.y b.y) 0)) false (Nat.beq (Nat.land a.x b.x) 0)
def c6 (f:HF)(m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ e _ ih => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true ih (Nat.beq (Nat.land f.y e.y) 0)) ih (Nat.beq (Nat.land f.x e.x) 0)) m
def m9 (f:HF)(m:List HF):List HF := @List.rec _ (λ_=>List HF) [] (λ e _ ih => @Bool.rec (λ_=>List HF) (@Bool.rec (λ_=>List HF) (e :: ih) ih (Nat.beq (Nat.land f.y e.y) 0)) ih (Nat.beq (Nat.land f.x e.x) 0)) m
def ke (x y:List HF):List HF:=@List.rec _ (λ_=>List HF) y (λ e _ ih=>e :: ih) x
def rt (m:List HF):Bool:=@List.rec _ (λ_=>Bool) false (λ f t ih=>@Bool.rec (λ_=>Bool) ih true (c6 f t)) m
def yd (m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (rt (m9 f t))) t1) t) m
def nf (m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (yd (m9 f t))) t2) t1) t) m
def ng (m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ t3 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (nf (m9 f t))) t3) t2) t1) t) m
def rx (m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ t3 _ => @List.rec _ (λ_=>Bool) false (λ_ t4 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (ng (m9 f t))) t4) t3) t2) t1) t) m
def w4 (xs:List HF):Bool:=@List.rec _ (λ_=>Bool) true (λ_ _ _=>false) xs
def g5 (xs:List HF):Bool:=@List.rec _ (λ_=>Bool) true (λ_ t _=>w4 t) xs
def u8 (xs:List HF):Bool:=@List.rec _ (λ_=>Bool) true (λ_ t _=>g5 t) xs
def g7 (cs:List Cm):Bool->Bool := @List.rec _ (λ_=>Bool->Bool) (λ_=>true) (λ c _ ih s=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (ih true) (g5 c.b)) (ih true) (g5 c.a)) false s) (ih s) (w4 c.b)) cs
def w5 (k:List Cm->Nat)(f:HF)(cs:List Cm):List HF->List HF->List Cm->Nat := @List.rec _ (λ_=>List HF->List HF->List Cm->Nat) (λ S O R=>k (⟨S,O⟩ :: R)) (λ c _ ih S O R=>@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (ih S O (c :: R)) (ih (ke c.a S) (ke c.b O) R) (c6 f c.b)) (@Bool.rec (λ_=>Nat) (ih (ke c.b S) (ke c.a O) R) 0 (c6 f c.b)) (c6 f c.a)) cs
def di (m:List HF):List Cm->Nat := @List.rec _ (λ_=>List Cm->Nat) (λ cs=>@Bool.rec (λ_=>Nat) 2 1 (g7 cs false)) (λ f _ ih cs=>w5 ih f cs [f] [] []) m
def w9 (d:Bool)(o:Nat)(v:List W):List HF->Bool := @List.rec _ (λ_=>List HF->Bool) (λ_=>false) (λ w _ ih m=>(λ u=>@Bool.rec (λ_=>Bool) ((λ f=>@Bool.rec (λ_=>Bool) (ih (f :: m)) true (c6 f m)) (f8 (Nat.add u AA))) (ih m) (Nat.beq u 0)) (Nat.land (mi d w) o)) v
def g9 (d:Bool)(o:Nat)(v:List W):List HF := @List.rec _ (λ_=>List HF) [] (λ w _ ih=>(λ u0 => @Bool.rec (λ_=>List HF) (f8 (Nat.add u0 AA) :: ih) (@Bool.rec (λ_=>List HF) ih ((λ u1=>@Bool.rec (λ_=>List HF) (f8 (Nat.add u1 AA) :: ih) ih (Nat.beq u1 0)) (Nat.land w.spN o)) d) (Nat.beq u0 0)) (Nat.land w.sp0 o)) v
def vd (d:Bool)(o tw2:Nat)(v:List W):List X := @List.rec _ (λ_=>List X) [] (λ w _ ih=>(λ u=>⟨w,w.s,w.p,w.q,u,Nat.beq w.r 0,Nat.beq u 0,Nat.land w.sp0 tw2,Nat.land w.spN tw2⟩ :: ih) (Nat.land (mi d w) o)) v
def r5 (x:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w t ih h=>@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (h t) (Nat.beq w.s x)) v
def rm (x y:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w t ih h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (r5 x t h) (Nat.beq w.s y)) (r5 y t h) (Nat.beq w.s x)) v
def x0 (o:W)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h [o]) (λ w t ih h=>@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (@Bool.rec (λ_=>Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def z4 (o:W)(x:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h [o]) (λ w t ih h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (x0 o t h) (Nat.beq w.s x)) (@Bool.rec (λ_=>Bool) (r5 x (w :: t) (λ r=>h (o :: r))) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def z5 (o:W)(x y:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h [o]) (λ w t ih h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (z4 o x t h) (Nat.beq w.s y)) (z4 o y t h) (Nat.beq w.s x)) (@Bool.rec (λ_=>Bool) (rm x y (w :: t) (λ r=>h (o :: r))) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def c7 (f:Nat->Nat->List W->Bool)(g n':Nat)(mk:(List W->Bool)->Bool)(z:Nat):Bool := @Bool.rec (λ_=>Bool) false (st z (λ z=>mk (f n' z))) (Nat.beq (Nat.land z g) g)
def lu (f:Nat->Nat->List W->Bool)(g e n z x y a c':Nat)(oa oc ok2:Bool)(r0:List W):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false ((λ za => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (c7 f g (Nat.succ n) (r5 a r0) (Nat.sub z y)) oa) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (c7 f g (Nat.succ (Nat.succ n)) (λ h=>h r0) (Nat.sub za y)) (Nat.ble (Nat.succ (Nat.succ n)) e)) true (@Bool.rec (λ_=>Bool) false (c7 f g (Nat.succ n) (r5 a r0) (Nat.sub z y)) oa)) true (@Bool.rec (λ_=>Bool) false (r5 c' r0 (f (Nat.succ n) za)) oc)) (Nat.beq (Nat.land za g) g)) (Nat.sub z x)) (Nat.ble (Nat.succ n) e)) true (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (rm a c' r0 (f n z)) ok2) oc) oa)
def wx (f:Nat->Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc ok2:Bool)(s p q x y:Nat):Bool := (λ w=>(λ z0=>(λ zb => @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) ((λ pq=>x0 ⟨s,x,y,w,0,p,q,Nat.xor p pq,Nat.xor q pq,Nat.xor p q⟩ v (lu f g e n z0 a.c c.c a.s c.s oa oc ok2)) (Nat.land p q)) false (Nat.beq s m)) false (Nat.beq s 0)) (Nat.beq (Nat.land zb g) g)) (@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub z0 a.c) c.c) (Nat.sub z0 a.c) oc) (@Bool.rec (λ_=>Nat) (Nat.sub z0 c.c) z0 oc) oa)) (Nat.sub (Nat.add z (Nat.land a.c c.c)) w)) (Nat.lor x y)
def ly (thr:Nat)(f:Nat->Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc ok2:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) (wx f m g e n z v a c oa oc ok2 s p q x y) false (Nat.ble s thr)
def qv (u s':Nat):Bool:=@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land u s') u) true (Nat.beq u 0)
def qw (u q':Nat):Bool:=@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land u q') 0) true (Nat.beq u 0)
def f1 (h:W->W->Bool->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:W)(oa oc ok2:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (h a c false true ok2 s p q x y) oc) (h a c true oc ok2 s p q x y) oa
def ib (d:Bool)(h:W->W->Bool->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:X):Bool := (λ ok2 => @Bool.rec (λ_=>Bool) (h a.w c.w (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.q) 0) true a.u0) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.q) 0) true c.u0) ok2 (Nat.lor a.s c.s) (Nat.lor a.p c.p) (Nat.lor a.q c.q) (Nat.land a.w.a c.w.a) (Nat.lor a.w.b c.w.b)) true (h a.w c.w (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.p) a.u) true a.u0) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.p) c.u) true c.u0) ok2 (Nat.land a.s c.s) (Nat.land a.p c.p) (Nat.land a.q c.q) (Nat.lor a.w.a c.w.a) (Nat.land a.w.b c.w.b))) (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.tN c.w.sp0) 0) (Nat.beq (Nat.land a.t0 c.w.spN) 0)) d)
def ku (d:Bool)(f:Nat->Nat->List W->Bool)(m g n' z:Nat)(v:List W)(a c:X):Bool := @Bool.rec (λ_=>Bool) false ((λ z_ac => (λ go => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (go (Nat.lor a.s c.s) (Nat.lor a.p c.p) (Nat.lor a.q c.q) (Nat.land a.w.a c.w.a) (Nat.lor a.w.b c.w.b)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.q) 0) true c.u0)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.q) 0) true a.u0)) true (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (go (Nat.land a.s c.s) (Nat.land a.p c.p) (Nat.land a.q c.q) (Nat.lor a.w.a c.w.a) (Nat.land a.w.b c.w.b)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.p) c.u) true c.u0)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.p) a.u) true a.u0))) (λ sn pn qn x y => (λ w=>(λ z0 => @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (st z0 λ z0=>st sn λ sn=>st x λ x=>st y λ y => (λ pq=>z5 ⟨sn,x,y,Nat.lor x y,0,pn,qn,Nat.xor pn pq,Nat.xor qn pq,Nat.xor pn qn⟩ a.s c.s v (f n' z0)) (Nat.land pn qn)) false (Nat.beq sn m)) false (Nat.beq sn 0)) (Nat.beq (Nat.land z0 g) g)) (Nat.sub z_ac w)) (Nat.lor x y))) (Nat.add z (Nat.land a.w.c c.w.c))) (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.tN c.w.sp0) 0) (Nat.beq (Nat.land a.t0 c.w.spN) 0)) d)
def fb (thr:Nat)(d:Bool)(f:Nat->Nat->List W->Bool)(m g n' z:Nat)(v:List W)(a c:X):Bool := @Bool.rec (λ_=>Bool) false ((λ z_ac => (λ go => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (go (Nat.lor a.s c.s) (Nat.lor a.p c.p) (Nat.lor a.q c.q) (Nat.land a.w.a c.w.a) (Nat.lor a.w.b c.w.b)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.q) 0) true c.u0)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.q) 0) true a.u0)) true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (go (Nat.land a.s c.s) (Nat.land a.p c.p) (Nat.land a.q c.q) (Nat.lor a.w.a c.w.a) (Nat.land a.w.b c.w.b)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.p) c.u) true c.u0)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.p) a.u) true a.u0)) false (Nat.ble c.s thr)) false (Nat.ble a.s thr))) (λ sn pn qn x y => @Bool.rec (λ_=>Bool) ((λ w=>(λ z0 => @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) (st z0 λ z0=>st sn λ sn=>st x λ x=>st y λ y => (λ pq=>z5 ⟨sn,x,y,Nat.lor x y,0,pn,qn,Nat.xor pn pq,Nat.xor qn pq,Nat.xor pn qn⟩ a.s c.s v (f n' z0)) (Nat.land pn qn)) false (Nat.beq sn m)) (Nat.beq (Nat.land z0 g) g)) (Nat.sub z_ac w)) (Nat.lor x y)) false (Nat.ble sn thr))) (Nat.add z (Nat.land a.w.c c.w.c))) (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.tN c.w.sp0) 0) (Nat.beq (Nat.land a.t0 c.w.spN) 0)) d)
def r6 (p:X->Bool)(xs:List X):Bool:=(@List.rec _ (λ_=>Bool) (false) (λ c _ jh=>(@Bool.rec (λ_=>Bool) (jh) (true) (p c))) (xs))
def ie (h:X->X->Bool)(xs:List X):Bool := (@List.rec _ (λ_=>Bool) (false) (λ a r ih=>(@Bool.rec (λ_=>Bool) (ih) (true) (r6 (h a) r))) (xs))
def fh (q:Nat)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih (r6 (λ c=>@Bool.rec (λ_=>Bool) (h a c) false (Nat.beq c.s q)) xs) (Nat.beq a.s q)) xs
def fj (q q':Nat)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih (@List.rec _ (λ_=>Bool) false (λ c _ jh=>@Bool.rec (λ_=>Bool) jh (h a c) (Nat.beq c.s q')) xs) (Nat.beq a.s q)) xs
def fs (xs:List X):List X:=@List.rec _ (λ_=>List X) [] (λ a _ ih=>@Bool.rec (λ_=>List X) (a :: ih) ih a.r0) xs
def cq (h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>List X->Bool) (λ_=>false) (λ a r ih zs=>@Bool.rec (λ_=>Bool) (ih (a :: zs)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih zs) true (r6 (h a) zs)) true (r6 (h a) r)) a.r0) xs []
def js (h:X->X->Bool)(xs:List X):Bool:=ie h (fs xs)
def me (f:Nat->Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v r:List W):Bool := (@List.rec _ (λ_=>Bool) (false) (λ a _ ih=>(@Bool.rec (λ_=>Bool) (ih) (true) ((@Bool.rec (λ_=>Bool) ((st (Nat.xor a.s m) (λ s=>(st (Nat.sub z a.c) (λ z=>x0 ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0,a.sp1⟩ v (λ v=>(@Bool.rec (λ_=>Bool) ((@Bool.rec (λ_=>Bool) (false) (c7 (f s) g (Nat.succ n) (λ h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((@Bool.rec (λ_=>Bool) (false) (c7 (f s) g n (r5 a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def x6 (l:Nat)(v:List W):Nat->Nat->(Nat->Nat->Bool)->Bool := @List.rec _ (λ_=>Nat->Nat->(Nat->Nat->Bool)->Bool) (λ a b k=>k a (Nat.xor l b)) (λ w _ ih a b k=>ih (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k) v
def y5 (f:Nat->Nat->Nat->List W->Bool)(l m g e n z q miss o0:Nat)(v r:List W):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false ((λ okRm=>(λ okKp => @Bool.rec (λ_=>Bool) false (st (Nat.xor a.s m) (λ s=>st (Nat.sub z a.c) (λ z1 => x0 ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0,a.sp1⟩ v (λ v' => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (c7 (f s) g (Nat.succ n) (λ h=>h v') (Nat.sub z1 a.c)) okKp) true (@Bool.rec (λ_=>Bool) false (c7 (f s) g n (r5 a.s v') z1) okRm))))) (@Bool.rec (λ_=>Bool) okKp true okRm)) (Nat.ble (Nat.succ n) e)) (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))) (Nat.beq (Nat.land a.spN miss) miss)) false (Nat.beq (Nat.succ a.s) q))) r
def qu (f:Nat->Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v:List W):Bool := x6 l v 0 0 (λ c0 o0=>y5 f l m g e n z q (Nat.xor l c0) o0 v v)
def pos (t:Nat):Bool:=match t with|0=>false|_+1=>true
def d7 (d:Bool)(l:Nat)(v:List W):Nat:=Nat.xor l (kw d l v)
def t8 (f:Nat->Nat->List W->Bool)(d:Bool)(m g e n o tw2 z:Nat)(v:List W)(go:(X->X->Bool)->List X->Bool):Bool := @Bool.rec (λ_=>Bool) (go (ku d f m g (Nat.pred n) z v) (vd d o tw2 v)) ((λ h=>@Bool.rec (λ_=>Bool) (go (ib d (f1 h)) (vd d o tw2 v)) (go (ib d h) (vd d o tw2 v)) (Nat.ble (Nat.succ n) e)) (wx f m g e (Nat.pred n) z v)) (Nat.ble n e)
def dv (thr:Nat)(f:Nat->Nat->List W->Bool)(d:Bool)(m g e n o tw2 z:Nat)(v:List W)(go:(X->X->Bool)->List X->Bool):Bool := @Bool.rec (λ_=>Bool) (go (fb thr d f m g (Nat.pred n) z v) (vd d o tw2 v)) ((λ h=>@Bool.rec (λ_=>Bool) (go (ib d (f1 h)) (vd d o tw2 v)) (go (ib d h) (vd d o tw2 v)) (Nat.ble (Nat.succ n) e)) (ly thr f m g e (Nat.pred n) z v)) (Nat.ble n e)
def frz (v:List W):List W := @List.rec _ (λ_=>List W) [] (λ w _ ih=>⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN,w.sp1⟩ :: ih) v
def l5 (v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>@Bool.rec (λ_=>Nat) ih (@Bool.rec (λ_=>Nat) w.s ih (Nat.ble w.s ih)) (Nat.beq w.r 0)) v
def xp (t:Nat)(h:Nat->Bool):Bool:=match t with|0=>false|n+1=>h n
def cv (d:Bool)(l:Nat)(v:List W)(b:Bool):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false b (Nat.beq (ry d v) l)) b d
def f4 (l o:Nat)(w:W):Bool := (λ u=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land u w.s) u)) false (Nat.beq (Nat.land u w.s) 0)) (Nat.land (sp true l w.s) o)
def j8 (l o:Nat)(v:List W):Bool := @List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (f4 l o w)) v
def f6 (l o:Nat)(v:List W):Bool->Bool := @List.rec _ (λ_=>Bool->Bool) (λ_=>false) (λ w _ ih seen=>@Bool.rec (λ_=>Bool) (ih seen) (@Bool.rec (λ_=>Bool) (ih true) true seen) (f4 l o w)) v
def f5 (d:Bool)(l e n:Nat)(v:List W):Bool:=@Bool.rec (λ_=>Bool) false (Nat.beq (ry d v) l) (Nat.ble n e)
def a8 (a b:BV):Bool := @Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land a.g0 b.g0) 0)) false (Nat.beq (Nat.land a.g1 b.g1) 0)) (Nat.beq (Nat.land a.g0 b.g1) 0)) (Nat.beq (Nat.land a.g1 b.g0) 0)
def e8 (f:BV)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ e _ ih => @Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true ih (Nat.beq (Nat.land f.g0 e.g0) 0)) ih (Nat.beq (Nat.land f.g1 e.g1) 0)) (Nat.beq (Nat.land f.g0 e.g1) 0)) (Nat.beq (Nat.land f.g1 e.g0) 0)) m
def u9 (m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih=>@Bool.rec (λ_=>Bool) ih true (e8 f t)) m
def x7 (f:BV)(m:List BV):List BV := @List.rec _ (λ_=>List BV) [] (λ e _ ih => @Bool.rec (λ_=>List BV) (e :: ih) (@Bool.rec (λ_=>List BV) (e :: ih) (@Bool.rec (λ_=>List BV) (@Bool.rec (λ_=>List BV) (e :: ih) ih (Nat.beq (Nat.land f.g0 e.g0) 0)) ih (Nat.beq (Nat.land f.g1 e.g1) 0)) (Nat.beq (Nat.land f.g0 e.g1) 0)) (Nat.beq (Nat.land f.g1 e.g0) 0)) m
def uz (m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (u9 (x7 f t))) t1) t) m
def gd (m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (uz (x7 f t))) t2) t1) t) m
def j9 (x y:List BV):List BV := @List.rec _ (λ_=>List BV) y (λ e _ ih=>e :: ih) x
def ch (k:List CmB->Bool)(f:BV)(cs:List CmB):List BV->List BV->List CmB->Bool := @List.rec _ (λ_=>List BV->List BV->List CmB->Bool) (λ S O R=>k (⟨S,O⟩ :: R)) (λ c _ ih S O R=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih S O (c :: R)) (ih (j9 c.a S) (j9 c.b O) R) (e8 f c.b)) (@Bool.rec (λ_=>Bool) (ih (j9 c.b S) (j9 c.a O) R) false (e8 f c.b)) (e8 f c.a)) cs
def iz (m:List BV):List CmB->Bool := @List.rec _ (λ_=>List CmB->Bool) (λ_=>true) (λ f _ ih cs=>ch ih f cs [f] [] []) m
def l7 (ρ:BV->BV->Bool)(f:BV)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ e _ ih=>@Bool.rec (λ_=>Bool) ih true (ρ f e)) m
def kd (ρ:BV->BV->Bool)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih=>@Bool.rec (λ_=>Bool) ih true (l7 ρ f t)) m
def dl (ρ:BV->BV->Bool)(f:BV)(m:List BV):List BV := @List.rec _ (λ_=>List BV) [] (λ e _ ih=>@Bool.rec (λ_=>List BV) ih (e :: ih) (ρ f e)) m
def vc (ρ:BV->BV->Bool)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (kd ρ (dl ρ f t))) t1) t) m
def kh (ρ:BV->BV->Bool)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (vc ρ (dl ρ f t))) t2) t1) t) m
def y4 (ρ:BV->BV->Bool)(k:List CmB->Bool)(f:BV)(cs:List CmB):List BV->List BV->List CmB->Bool := @List.rec _ (λ_=>List BV->List BV->List CmB->Bool) (λ S O R=>k (⟨S,O⟩ :: R)) (λ c _ ih S O R=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih S O (c :: R)) (ih (j9 c.a S) (j9 c.b O) R) (l7 ρ f c.b)) (@Bool.rec (λ_=>Bool) (ih (j9 c.b S) (j9 c.a O) R) false (l7 ρ f c.b)) (l7 ρ f c.a)) cs
def lh (ρ:BV->BV->Bool)(m:List BV):List CmB->Bool := @List.rec _ (λ_=>List CmB->Bool) (λ_=>true) (λ f _ ih cs=>y4 ρ ih f cs [f] [] []) m
def a6 (o:Nat)(v:List W):Nat->Bool := @List.rec _ (λ_=>Nat->Bool) (λ k=>Nat.beq k 0) (λ w _ ih k=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (Nat.pred k)) true (Nat.beq k 1)) (ih k) (Nat.beq (Nat.land w.spN o) 0)) (ih k) (Nat.beq (Nat.land w.sp0 o) 0)) v
def g4 (o:Nat)(w:W):BV := (λ fp fn=>⟨Nat.lor (Nat.land fp HX) (Nat.land fn HY),Nat.lor (Nat.land fn HX) (Nat.land fp HY)⟩) (Nat.add (Nat.land w.sp0 o) AA) (Nat.add (Nat.land w.spN o) AA)
def b8 (o:Nat)(v:List W):List BV := @List.rec _ (λ_=>List BV) [] (λ w _ ih=>(λ u0=>@Bool.rec (λ_=>List BV) ((λ u1=>@Bool.rec (λ_=>List BV) ((λ fp fn=>⟨Nat.lor (Nat.land fp HX) (Nat.land fn HY),Nat.lor (Nat.land fn HX) (Nat.land fp HY)⟩ :: ih) (Nat.add u0 AA) (Nat.add u1 AA)) ih (Nat.beq u1 0)) (Nat.land w.spN o)) ih (Nat.beq u0 0)) (Nat.land w.sp0 o)) v
def n5 (o:Nat)(v:List W):List HF->Bool := @List.rec _ (λ_=>List HF->Bool) (λ_=>false) (λ w _ ih m => (λ u0=>(λ u1 => @Bool.rec (λ_=>Bool) ((λ f0=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) ((λ f1=>@Bool.rec (λ_=>Bool) (ih (f1 :: f0 :: m)) true (c6 f1 m)) (f8 (Nat.add u1 AA))) (ih (f0 :: m)) (Nat.beq u1 0)) true (c6 f0 m)) (f8 (Nat.add u0 AA))) (@Bool.rec (λ_=>Bool) ((λ f1=>@Bool.rec (λ_=>Bool) (ih (f1 :: m)) true (c6 f1 m)) (f8 (Nat.add u1 AA))) (ih m) (Nat.beq u1 0)) (Nat.beq u0 0)) (Nat.land w.spN o)) (Nat.land w.sp0 o)) v
def t6 (b:BV):BV:=⟨b.g0,b.g1⟩
def ru (m:List BV):List CmB->Bool := @List.rec _ (λ_=>List CmB->Bool) (λ_=>true) (λ f _ ih cs=>y4 a8 ih f cs [f] [t6 f] []) m
def rv (a b:BV):Bool:=a8 a b&&a8 a (t6 b)
def V4C (o:Nat)(v:List W)(b:Bool):Bool:=@Bool.rec (λ_=>Bool) false b (ru (b8 o v) [])
def mu (xs:List Nat):Nat->Nat->Nat := @List.rec _ (λ_=>Nat->Nat->Nat) (λ_ b=>b) (λ x _ ih a b=>ih (Nat.lor a x) (Nat.lor b (Nat.land a x))) xs
def ni (xs:List Nat):Nat:=@List.rec _ (λ_=>Nat) 0 (λ x _ ih=>Nat.lor x ih) xs
def mj (v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ w _ ih=>Nat.add w.c ih) v
def r0S (o:Nat)(v:List W):Option (List W) := @List.rec _ (λ_=>Option (List W)) (some []) (λ w _ ih=>Option.rec (motive:=λ_=>Option (List W)) none (λ r=>(λ u=>@Bool.rec (λ_=>Option (List W)) (@Bool.rec (λ_=>Option (List W)) none (some ({w with c:=w.sp0} :: r)) (Nat.beq (Nat.land u w.spN) 0)) (@Bool.rec (λ_=>Option (List W)) (some ({w with c:=w.spN} :: r)) (some (w :: r)) (Nat.beq (Nat.land u w.spN) 0)) (Nat.beq (Nat.land u w.sp0) 0)) (Nat.land w.c o)) ih) v
def ij (o:Nat)(v:List W):List Nat->Bool := @List.rec _ (λ_=>List Nat->Bool) (λ_=>false) (λ w _ ih m=>(λ u=>@Bool.rec (λ_=>Bool) ((λ f=>@Bool.rec (λ_=>Bool) (ih (f :: m)) true (tv f m)) (Nat.add u AA)) (ih m) (Nat.beq u 0)) (Nat.land w.c o)) v
def jl (o:Nat)(v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>@Bool.rec (λ_=>Nat) (Nat.lor (Nat.land w.c o) ih) ih (Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0)) v
def wz (o:Nat)(v:List W):Bool := (λ u=>@Bool.rec (λ_=>Bool) (@List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (!Nat.beq (Nat.land (Nat.land w.c o) w.sp0) 0&&bx (Nat.add u AA) (Nat.add (Nat.land w.c o) AA))) v) false (Nat.beq u 0)) (jl o v)
def r0F (l t:Nat)(v:List W)(last:Bool)(k:List W->Bool):Bool := (λ xs=>(λ o=>@Bool.rec (λ_=>Bool) true (Option.rec (motive:=λ_=>Bool) true (λ v'=>@Bool.rec (λ_=>Bool) (k v') (ij o v []||(Nat.beq t 1&&wz o v)) (last||Nat.beq (mj v') (mj v))) (r0S o v)) (Nat.beq (ni xs) l)) (Nat.xor l (mu xs 0 0))) (v.map W.c)
def r0G (l t fuel:Nat)(v:List W):Bool := @Nat.rec (λ_=>List W->Bool) (λ v=>r0F l t v true (λ_=>false)) (λ_ ih v=>r0F l t v false ih) fuel v
def jj (v:List W):List W:=v.map (λ w=>{w with c:=Nat.lor w.sp0 w.spN})
def y6 (d:Bool)(o:Nat)(v:List W)(F:Nat->Bool):Bool := (λ m=>@Bool.rec (λ_=>Bool) ((λ r=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 1) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) (F 1) (a6 o v 2)) d) (Nat.beq r 1)) false (Nat.beq r 0)) (di m [])) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) (F 1) (a6 o v 2)) d) (u8 m)) (g9 d o v)
def k4 (o:Nat)(v:List W)(F:Nat->Bool):Bool := (λ m=>@Bool.rec (λ_=>Bool) ((λ r=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 1) (F 0) (Nat.beq r 1)) false (Nat.beq r 0)) (di m [])) (F 0) (u8 m)) (g9 true o v)
def f7 (o:Nat)(v:List W)(F:Nat->Bool):List W->List BV->Bool := @List.rec _ (λ_=>List BV->Bool) (λ bs=>@List.rec _ (λ_=>Bool) (k4 o v F) (λ_ t1 _=>@List.rec _ (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) false (n5 o v [])) (λ_ _ _=>@Bool.rec (λ_=>Bool) (F 1) false (n5 o v [])) t1) bs) (λ w _ ih bs=>(λ u0=>@Bool.rec (λ_=>Bool) ((λ u1=>@Bool.rec (λ_=>Bool) ((λ fp fn=>(λ b=>@List.rec _ (λ_=>Bool) (ih [b]) (λ_ _ _=>@Bool.rec (λ_=>Bool) (ih (b :: bs)) false (e8 b bs)) bs) ⟨Nat.lor (Nat.land fp HX) (Nat.land fn HY),Nat.lor (Nat.land fn HX) (Nat.land fp HY)⟩) (Nat.add u0 AA) (Nat.add u1 AA)) (ih bs) (Nat.beq u1 0)) (Nat.land w.spN o)) (ih bs) (Nat.beq u0 0)) (Nat.land w.sp0 o))
def mm (t l:Nat)(d:Bool)(e n o:Nat)(v:List W)(F:Nat->Bool):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (rx (g9 d o v))) (Nat.ble 6 n)) (Nat.beq (Nat.succ (Nat.succ (Nat.succ (Nat.succ n)))) e)) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (ng (g9 d o v))) (Nat.ble 5 n)) false (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (kh rv (b8 o v)) (d&&a6 o v 4)) (@Bool.rec (λ_=>Bool) false (gd (b8 o v)) (a6 o v 4)) (Nat.beq t 1))) (Nat.ble 4 n)) (Nat.beq (Nat.succ (Nat.succ (Nat.succ n))) e)) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (nf (g9 d o v))) (Nat.ble 4 n)) false (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) true false (lh rv (b8 o v) [])) (d&&a6 o v 3)) (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) true false (iz (b8 o v) [])) (a6 o v 3)) (Nat.beq t 1))) (Nat.ble 3 n)) (Nat.beq (Nat.succ (Nat.succ n)) e)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (y6 d o v F) (@Bool.rec (λ_=>Bool) (V4C o v (y6 d o v F)) false (n5 o v [])) (d&&a6 o v 1)) (f7 o v F v []) (Nat.beq t 1)) (Nat.beq (Nat.succ n) e)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) false (w9 d o v [])) (@Bool.rec (λ_=>Bool) (F 0) false (a6 o v 1||r0G l t 4 (jj v))) d) (Nat.beq n e)
def fw (t l e n:Nat)(v:List W)(F:Nat->Nat->Nat->Bool):Bool := @Bool.rec (λ_=>Bool) false ((λ d=>@Bool.rec (λ_=>Bool) (er l v 0 0 (λ o=>mm t l false e n o v (F o 0))) (es l v 0 0 0 (λ o tw2=>mm t l true e n o v (F o tw2))) d) (pos t)) (Nat.ble n e)
def cl (d:Bool)(l:Nat)(f:Nat->Nat->Nat->List W->Bool)(m g e n z q:Nat)(v:List W):Bool := @Bool.rec (λ_=>Bool) (qu f l m g e n z q v) (me (λ q n' z v=>cv true l v (f q n' z v)) l m g e n z q v v) d
def mv (F:Nat->Nat->Nat->Nat->List W->Bool)(l m g k t z n o tw2:Nat)(v:List W)(y:Nat):Bool := @Bool.rec (λ_=>Bool) (xp t (λ s=>(λ v'=>cl (pos s) l (λ q n1 z v=>fw s l (Nat.sub k s) n1 v (λ o1 tw1 y => @Bool.rec (λ_=>Bool) (xp s (λ s=>cl (pos s) l (λ q' n2 z v=>fw s l (Nat.sub (Nat.sub k 1) s) n2 v (λ o2 tw2' y => t8 (F (Nat.sub k 3) s) (pos s) m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) n2 o2 tw2' z v (fj q q'))) m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) n1 z (Nat.succ q) v)) true (t8 (F (Nat.sub k 2) s) (pos s) m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) n1 o1 tw1 z v (fh q)))) m g (Nat.sub (Nat.sub k s) y) n z 0 v') (frz v))) true (t8 (F (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v cq)
def dd (l m g:Nat)(fuel:Nat):Nat->Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->Nat->List W->Bool) (λ k t n _ v=>f5 (pos t) l (Nat.sub (Nat.succ k) t) n v) (λ_ ih k t n z v=>@Bool.rec (λ_=>Bool) (fw t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y=>mv ih l m g k t z n o tw2 v y)) (f5 (pos t) l (Nat.sub (Nat.succ k) t) n v) (Nat.ble n 1)) fuel
def b6 (l m g K:Nat)(fuel:Nat):Nat->Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->Nat->List W->Bool) (λ k t n _ v=>f5 (pos t) l (Nat.sub (Nat.succ k) t) n v) (λ_ ih k t n z v=>@Bool.rec (λ_=>Bool) (fw t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y => @Bool.rec (λ_=>Bool) (mv (dd l m g K) l m g k t z n o tw2 v y) true (dv (l5 v) (ih (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v js))) (f5 (pos t) l (Nat.sub (Nat.succ k) t) n v) (Nat.ble n 1)) fuel
end core
lemma bR (c e t:J):(@Bool.rec (λ_=>J) e t c:J)=bif c then t else e:=by cases c<;>rfl
lemma v5 (n:ℕ)(f:ℕ->J):st n f=f n:=by cases n<;>rfl
lemma ty (v:Y W):tx v=v.length:=by
 induction v with
 | nil=>rfl
 | cons _ v ih=>change Nat.succ (tx v)=_;rw[ih];rfl
lemma nl (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma no (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma nx (a b:ℕ):Nat.xor a b=a^^^b:=rfl
lemma mt (a b:ℕ):Nat.shiftRight a b=a >>> b:=rfl
lemma b7 (d:J)(l s i:ℕ):(sp d l s).testBit i=(l.testBit i&&a9 NN d s i):=by
 cases d<;>simp[sp,a9,nl,nx,mt,C9] <;>
  cases l.testBit i<;>cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma k5 (d:J)(l i:ℕ)(v:Y W):(cov d l v).testBit i=true ↔ ∃ w∈v,(sp d l w.s).testBit i=true:=by
 induction v with
 | nil=>simp[cov]
 | cons w v ih =>change(Nat.lor (sp d l w.s) (cov d l v)).testBit i=true ↔ _;simp[no,ih]
lemma it (d:J)(l i:ℕ)(v:Y W) : ∀ a b,(m0 d l v a b).testBit i=false -> b.testBit i=false ∧ (∀ w∈v,¬ (a.testBit i=true∧(sp d l w.s).testBit i=true)) ∧ v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)):=by
 induction v with
 | nil=>intro a b h;exact⟨h,by simp,by simp⟩
 | cons w v ih =>
  intro a b h;change(m0 d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)))).testBit i=false at h;obtain⟨hb,ha,hp⟩:=ih _ _ h;simp only[no,nl,C8,A3,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at hb;refine⟨hb.1,?_,B8.2 ⟨λ w' hw' ⟨h1,h2⟩=>?_,hp⟩⟩
  · intro x hx ⟨hax,hsx⟩;simp only[A8] at hx
    rcases hx with rfl|hx
    · rcases hb.2 with h1|h1<;>simp_all
    · exact ha x hx ⟨by simp[no,hax],hsx⟩
  · exact ha w' hw' ⟨by simp[no,h1],h2⟩
lemma mq (d:J)(l i:ℕ)(v:Y W)(h:(kw d l v).testBit i=false) : v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
 (it d l i v 0 0 h).2.2
def s5 (v:List W)(S:Finset ℕ):Prop:=(v.map W.s).Nodup∧(v.map W.s).toFinset=S
lemma s5.mem {v:Y W}{S:I ℕ}(h:s5 v S){x:ℕ}:x∈S ↔ ∃ w∈v,w.s=x:=by rw[<-h.2];simp
lemma s5.inj {v:Y W}{S:I ℕ}(h:s5 v S){w f:W}(k:w∈v)(d:f∈v)(e:w.s=f.s):w=f :=
 List.inj_on_of_nodup_map h.1 k d e
lemma s5.card {v:Y W}{S:I ℕ}(h:s5 v S):S.card=v.length:=by rw[<-h.2,J3 h.1,G0]
lemma p6 {d:J}{l i:ℕ}{v:Y W}{S:I ℕ}(h:s5 v S){w:W}(k:w∈v)(f:(Nat.land (sp d l w.s) (d7 d l v)).testBit i=true):l.testBit i=true∧Uq NN d S w.s i:=by
 simp only[nl,d7,nx,A3,B7,B3,b7] at f;obtain⟨⟨hl,hs⟩,ht⟩:=f;have ht:(kw d l v).testBit i=false:=by simpa[hl] using ht
 refine⟨hl,hs,λ c hc hne=>?_⟩;obtain⟨w',hw',rfl⟩:=h.mem.1 hc;have hp:=mq d l i v ht
 haveI:Std.Symm (λ w w':W=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
  ⟨λ a b h h'=>h h'.symm⟩
 have:=hp.forall k hw' (λ e=>hne (by rw[e]));simp only[b7,hl,hs,H7,true_and] at this;simpa using this
lemma dm {r:Y W}{S:I ℕ}{d:J}{l:ℕ}(n:s5 r S){w:W}(t:w∈r) : ∃ u p,ar d l (d7 d l r) w=u+AA ∧ (∀ i,u.testBit i=true->l.testBit i=true∧Uq NN d S w.s i∧w.s.testBit i=p):=by
 cases d
 · refine⟨Nat.land (sp false l w.s) (d7 false l r),true,rfl,λ i hi=>?_⟩;obtain⟨q1,q2⟩:=p6 n t (d:=false) hi;refine⟨q1,q2,?_⟩;simp only[nl,A3,b7,B3] at hi;have hs:=hi.1.2;revert hs;simp only[a9,cond_false];cases w.s.testBit i<;>simp
 · change ∃ u p,(@Bool.rec (λ_=>ℕ) (gj false l (d7 true l r) w) (gj true l (d7 true l r) w)
      (Nat.beq (Nat.land (sp false l w.s) (d7 true l r)) 0):ℕ)=u+AA∧_
   cases h0:Nat.beq (Nat.land (sp false l w.s) (d7 true l r)) 0
   · refine⟨Nat.land (sp false l w.s) (d7 true l r),true,rfl,λ i hi=>?_⟩;have e:=hi;simp only[nl,A3,b7,B3] at e
     obtain⟨q1,q2⟩:=p6 n t (d:=true) (by
      simp only[nl,A3,b7,B3]
      exact⟨⟨e.1.1,p5 _ e.1.2⟩,e.2⟩)
     refine⟨q1,q2,?_⟩;have hs:=e.1.2;revert hs;simp only[a9,cond_false];cases w.s.testBit i<;>simp
   · refine⟨Nat.land (sp true l w.s) (d7 true l r),false,rfl,λ i hi=>?_⟩;obtain⟨q1,q2⟩:=p6 n t (d:=true) hi;refine⟨q1,q2,?_⟩;have hz:Nat.land (sp false l w.s) (d7 true l r)=0:=A2 h0;by_contra hwt;have k:w.s.testBit i=true:=by cases h:w.s.testBit i<;>simp_all
     have e:=hi;simp only[nl,A3,b7,B3] at e
     have f:(Nat.land (sp false l w.s) (d7 true l r)).testBit i=true:=by simp only[nl,A3,b7,B3];refine⟨⟨e.1.1,?_⟩,e.2⟩;have hs:=e.1.2;revert hs;simp only[a9,cond_true,cond_false,k];cases w.s.testBit (NN+i)<;>simp
     rw[hz] at f;simp at f
def il : List (ℕ × ℕ):=[(35,56),(56,77),(77,98),(98,119),(119,140),(140,161),(161,182),(182,203),(203,224),(224,245),(245,266),(266,287),(287,308),(308,329),(329,350),(350,371)]
def iq : List (ℕ × ℕ):=[(371,388),(388,405),(405,422),(422,439),(439,456),(456,473),(473,490),(490,507),(507,524),(524,541),(541,558),(558,575),(575,592),(592,609),(609,626),(626,643),(643,660),(660,677),(677,694),(694,711)]
def kv (s:ℕ × ℕ):Bool:=decide (s.1< s.2)&&decide (AA % 2 ^ s.2+2 ^ (s.1+1)=2 ^ s.2+AA % 2 ^ s.1) && !AA.testBit s.1&&!AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k6 : il.all kv=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k7 : iq.all kv=true:=by decide +kernel
def bu (L:List (ℕ × ℕ)):ℕ:=L.foldr (λ s x=>2 ^ s.2|||x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uw : HX=bu il:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ux : HY=bu iq:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mw : HX&&&HY=0:=by decide +kernel
lemma p8 {L:Y (ℕ × ℕ)}{h:ℕ}(d:(bu L).testBit h=true):∃ s∈L,s.2=h:=by
 induction L with
 | nil=>simp[bu] at d
 | cons s L ih =>
  change(2 ^ s.2|||bu L).testBit h=true at d;rw[C8,Nat.testBit_two_pow,E2] at d
  rcases d with d|d
  · exact⟨s,by simp,by simpa using d⟩
  · obtain⟨s',hs',e⟩:=ih d;exact⟨s',by simp[hs'],e⟩
lemma yb {u A p h:ℕ}(v:p< h)(t:A % 2 ^ h+2 ^ (p+1)=2 ^ h+A % 2 ^ p)(d:A.testBit h=false)(f:u.testBit h=false)(k:u.testBit p=false)(n:(u+A).testBit h=true) : ∃ i,p< i∧i< h∧u.testBit i=true:=by
 by_contra hno;push Not at hno
 have e1:u % 2 ^ h=u % 2 ^ p:=by
  apply A7;intro i;simp only[H9]
  by_cases h1:i< p
  · simp[h1,show i< h by omega]
  · by_cases h2:i< h
    · rcases Nat.lt_or_ge p i with h3|h3
      · simp[h1,hno i h3 h2]
      · obtain rfl:i=p:=by omega
        simp[k]
    · simp[h1,h2]
 have l1:=Nat.mod_lt u (Nat.two_pow_pos p);have l2:=Nat.mod_lt A (Nat.two_pow_pos p);have e:u % 2 ^ h+A % 2 ^ h< 2 ^ h:=by rw[e1];have:=Nat.pow_succ 2 p;omega
 have e2:(u+A).testBit h=(u / 2 ^ h+A / 2 ^ h).testBit 0:=by
  have:u+A=2 ^ h*(u / 2 ^ h+A / 2 ^ h)+(u % 2 ^ h+A % 2 ^ h):=by have a1:=Nat.div_add_mod u (2 ^ h);have a2:=Nat.div_add_mod A (2 ^ h);rw[Nat.mul_add];omega
  rw[this,H4 _ e];simp
 have b1:(u / 2 ^ h).testBit 0=false:=by rw[<-f,K0];simp
 have b2:(A / 2 ^ h).testBit 0=false:=by rw[<-d,K0];simp
 rw[e2] at n;simp[Nat.testBit_zero] at n b1 b2;omega
def xy (L:List (ℕ × ℕ))(i j:ℕ):Prop:=∃ s∈L,s.1< i∧i< s.2∧s.1< j∧j< s.2
def cz (l s:ℕ):Prop:=(∀ i j,xy il i j->l.testBit i=true->l.testBit j=true->s.testBit i=s.testBit j) ∧ (∀ i j,xy iq i j->l.testBit i=true->l.testBit j=true->s.testBit (NN+i)=s.testBit (NN+j))
lemma b9 {L:Y (ℕ × ℕ)}(e:L.all kv=true){u:ℕ}(d:∀ i,u.testBit i=true->AA.testBit i=true){s:ℕ × ℕ}(f:s∈L)(hb:(u+AA).testBit s.2=true):∃ i,s.1< i∧i< s.2∧u.testBit i=true:=by
 have h:=E4.1 e s f;simp only[kv,B3,F3,F5] at h;refine yb h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
 · by_contra hc;have:=d _ (by simpa using hc);rw[h.2] at this;simp at this
 · by_contra hc;have:=d _ (by simpa using hc);rw[h.1.2] at this;simp at this
lemma bz (a b:ℕ):bx a b=bx b a:=by
 have h1:Nat.land (Nat.land a HX) b=Nat.land (Nat.land b HX) a:=by apply A7;intro i;simp only[nl,A3];cases a.testBit i<;>cases b.testBit i<;>cases HX.testBit i<;>rfl
 have h2:Nat.land a b=Nat.land b a:=E7 a b;simp only[bx,h1,h2]
lemma x9 {f e:ℕ}(h:bx f e=true) : (∃ s∈il,f.testBit s.2=true∧e.testBit s.2=true)∧(∃ s∈iq,f.testBit s.2=true∧e.testBit s.2=true):=by
 have d:∀ H,Nat.beq (Nat.land (Nat.land f e) H) 0=false->∃ i,f.testBit i=true∧e.testBit i=true∧H.testBit i=true:=by
  intro H hH;have n:(f&&&e&&&H)≠0:=λ h0=>by rw[nl,nl,h0] at hH;simp at hH
  obtain⟨i,hi⟩:=D4 n;simp at hi;exact⟨i,hi.1.1,hi.1.2,hi.2⟩
 have k:Nat.land (Nat.land f HX) e=Nat.land (Nat.land f e) HX:=by apply A7;intro i;simp only[nl,A3];cases f.testBit i<;>cases e.testBit i<;>cases HX.testBit i<;>rfl
 simp only[bx,k,bR] at h
 cases h1:Nat.beq (Nat.land (Nat.land f e) HX) 0 with
 | true=>rw[h1] at h;simp only[cond_true,E8] at h
 | false =>
  cases h2:Nat.beq (Nat.land (Nat.land f e) HY) 0 with
  | true=>rw[h1,h2] at h;simp only[cond_true,cond_false,E8] at h
  | false =>obtain⟨i,a1,a2,a3⟩:=d _ h1;obtain⟨j,b1,b2,b3⟩:=d _ h2;rw[uw] at a3;rw[ux] at b3;obtain⟨s,hs,rfl⟩:=p8 a3;obtain⟨s',hs',rfl⟩:=p8 b3;exact⟨⟨s,hs,a1,a2⟩,⟨s',hs',b1,b2⟩⟩
lemma ji {f:ℕ}{m:Y ℕ}(h:∀ e∈m,bx f e=false):tv f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>change(@Bool.rec (λ_=>J) (tv f m) true (bx f e):J)=false;rw[bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
lemma Live.pos {m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):0< S.card:=by
 cases h with
 | stop=>simp
 | un=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
 | bi=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n:ℕ)(f:ℕ->ℕ):ℕ:=∑ j∈Finset.range n,f j*2 ^ (5*j)
lemma bk (n:ℕ)(f:ℕ->ℕ):pk (n+1) f=2 ^ (5*n)*f n+pk n f:=by rw[pk,Finset.sum_range_succ,<-pk];ring
lemma vf {n:ℕ}{f:ℕ->ℕ}(h:∀ j< n,f j< 32):pk n f< 2 ^ (5*n):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>have:=ih (λ j hj=>h j (by omega));have h2:=h n (by omega);rw[bk,show 5*(n+1)=5*n+5 by ring,pow_add];have:2 ^ (5*n)*f n≤ 2 ^ (5*n)*31:=Nat.mul_le_mul_left _ (by omega);omega
lemma jw (n:ℕ)(f g:ℕ->ℕ):pk n f+pk n g=pk n (λ j=>f j+g j):=by simp[pk,<-Finset.sum_add_distrib,add_mul]
lemma j0 {n:ℕ}{f g:ℕ->ℕ}(h:∀ j< n,f j=g j):pk n f=pk n g :=
 Finset.sum_congr rfl λ j hj=>by rw[h j (by simpa using hj)]
lemma u5 {n:ℕ}{f g:ℕ->ℕ}(h:∀ j< n,g j≤ f j):pk n f - pk n g=pk n (λ j=>f j - g j):=by
 have:pk n (λ j=>f j - g j)+pk n g=pk n f:=by rw[jw];exact j0 λ j hj=>Nat.sub_add_cancel (h j hj)
 omega
lemma ii {n:ℕ}{f:ℕ->ℕ}(h:∀ j< n,16≤ f j∧f j< 32) : pk n f&&&pk n (λ_=>16)=pk n (λ_=>16):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>
  have ih:=ih (λ j hj=>h j (by omega));have h1:pk n f< 2 ^ (5*n):=vf λ j hj=>(h j (by omega)).2;have h2:pk n (λ_=>16)< 2 ^ (5*n):=vf λ_ _=>by omega
  have h3:f n&&&16=16:=by
   obtain⟨a,b⟩:=h n (by omega);generalize f n=x at *
   interval_cases x<;>rfl
  rw[bk,bk];apply A7;intro i;rw[A3,H4 _ h1,H4 _ h2]
  split_ifs with hi
  · rw[<-A3,ih]
  · rw[<-A3,h3]
def cf (n x:ℕ):Prop:=∀ i,x.testBit i=true->i % 5=0∧i / 5< n
lemma vg {n:ℕ}:∀ {x:ℕ},cf n x->x=pk n (λ j=>(x.testBit (5*j)).toNat):=by
 induction n with
 | zero =>intro x h;simp only[pk,Finset.range_zero,Finset.sum_empty];apply A7;intro i;by_contra hc;have:=h i (by simpa using hc);omega
 | succ n ih =>
  intro x h
  have hm:cf n (x % 2 ^ (5*n)):=by intro i hi;simp only[H9,B3,F3] at hi;exact⟨(h i hi.2).1,by omega⟩
  have e:=ih hm
  have hd:x / 2 ^ (5*n)=(x.testBit (5*n)).toNat:=by
   apply A7;intro i;rw[K0]
   cases i with
   | zero=>cases hb:x.testBit (5*n)<;>simp[hb]
   | succ i =>
    have e1:x.testBit (i+1+5*n)=false:=by by_contra hc;have:=h _ (by simpa using hc);omega
    rw[e1]
    cases x.testBit (5*n)<;>simp[Nat.testBit_succ]
  rw[bk,<-hd]
  have e2:pk n (λ j=>(x.testBit (5*j)).toNat)=x % 2 ^ (5*n):=by
   conv_rhs=>rw[e]
   refine j0 λ j hj=>?_;rw[H9];simp[show 5*j< 5*n by omega]
  rw[e2];exact(Nat.div_add_mod x _).symm
lemma cg {n x y:ℕ}(d:cf n x):cf n (x&&&y):=λ i hi=>d i (by simp at hi;exact hi.1)
lemma ew {n x y:ℕ}(d:cf n x)(e:cf n y):cf n (x|||y):=λ i hi=>by
 simp at hi;exact hi.elim (d i) (e i)
def fl (w:W)(j:ℕ):ℕ:=(w.c.testBit (5*j)).toNat
lemma l6 (w:W)(j:ℕ):fl w j≤ 1:=by unfold fl;cases w.c.testBit (5*j)<;>simp
def cnt (v:List W)(j:ℕ):ℕ:=(v.map (λ w=>fl w j)).sum
lemma g8 (w:W)(v:Y W)(j:ℕ):cnt (w :: v) j=fl w j+cnt v j:=by simp[cnt]
lemma i7 {v d:Y W}(h:v.Perm d)(j:ℕ):cnt v j=cnt d j:=(h.map _).sum_eq
structure WOk (P:List ℕ) (w:W):Prop where
 pa:cf P.length w.a
 pb:cf P.length w.b
 ec:w.c=w.a|||w.b
 ca:∀ j< P.length,w.a.testBit (5*j)=true->w.s&&&P.getD j 0=0
 cb:∀ j< P.length,w.b.testBit (5*j)=true->w.s&&&P.getD j 0=P.getD j 0
lemma WOk.pc {P:Y ℕ}{w:W}(h:WOk P w):cf P.length w.c:=by rw[h.ec];exact ew h.pa h.pb
lemma WOk.cst {P:Y ℕ}{w:W}(h:WOk P w){j:ℕ}(e:j< P.length)(d:w.c.testBit (5*j)=true) : m7 (P.getD j 0) w.s:=by rw[h.ec,C8,E2] at d;exact d.elim (λ h1=>A6 (h.ca j e h1)) (λ h1=>A5 (h.cb j e h1))
def Cl (P:List ℕ)(T k:ℕ)(b:ℕ->ℕ)(u:ℕ)(S:Finset ℕ):Prop:=∀ j< P.length,∀ q,q+b j< k -> ¬ SolB (P.getD j 0) (T&&&P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure SpOk (l:ℕ) (w:W):Prop where
 ep:w.p=Nat.land w.s l
 eq:w.q=Nat.land (Nat.shiftRight w.s NN) l
 es0:w.sp0=sp false l w.s
 esN:w.spN=Nat.xor w.q (Nat.land w.p w.q)
 es1:w.sp1=Nat.xor w.p w.q
lemma mc (l s a b c r:ℕ):SpOk l (ud l s a b c r):=by
 refine⟨rfl,rfl,?_,rfl,rfl⟩;apply A7;intro i;simp only[ud,b7,nl,nx,mt,B7,A3,C9]
 cases l.testBit i
 · simp
 · simp only[G7,H7,a9,B2]
   cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma cw {l:ℕ}{w:W}(h:SpOk l w)(d:J):mi d w=sp d l w.s:=by
 cases d
 · exact h.es0
 · apply A7;intro i;change w.sp1.testBit i=(sp true l w.s).testBit i;rw[h.es1,h.ep,h.eq];simp only[b7,nl,nx,mt,B7,A3,C9]
   cases l.testBit i
   · simp
   · simp only[G7,H7,a9,B1]
lemma et {d:J}{l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w):ry d v=cov d l v:=by
 induction v with
 | nil=>rfl
 | cons w v ih =>change Nat.lor (mi d w) (ry d v)=Nat.lor (sp d l w.s) (cov d l v);rw[cw (e w (by simp)),ih (λ u hu=>e u (by simp[hu]))]
def u6 (v:List W):ℕ->ℕ->ℕ->ℕ := @List.rec _ (λ_=>ℕ->ℕ->ℕ->ℕ) (λ_ b c3=>Nat.xor b c3) (λ w _ ih a b c3=>ih (Nat.lor a w.sp1) (Nat.lor b (Nat.land a w.sp1)) (Nat.lor c3 (Nat.land b w.sp1))) v
def f9 (d:Bool)(v:List W):ℕ:=bif d then u6 v 0 0 0 else 0
lemma jc {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w) : ∀ a b k,er l v a b k=@Bool.rec (λ_=>J) false (k (Nat.xor l (m0 false l v a b))) (Nat.beq (Nat.lor a (cov false l v)) l):=by
 induction v with
 | nil=>intro a b k;change @Bool.rec (λ_=>J) false (k (Nat.xor l b)) (Nat.beq a l)=_;rw[show Nat.lor a (cov false l [])=a from Nat.or_zero a];rfl
 | cons w v ih =>intro a b k;change er l v (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k=_;rw[(d w (by simp)).es0,ih (λ u hu=>d u (by simp[hu]))];change @Bool.rec (λ_=>J) false (k (Nat.xor l (m0 false l (w :: v) a b))) (Nat.beq (Nat.lor (Nat.lor a (sp false l w.s)) (cov false l v)) l)=_;rw[show Nat.lor (Nat.lor a (sp false l w.s)) (cov false l v)=Nat.lor a (Nat.lor (sp false l w.s) (cov false l v)) from Nat.or_assoc _ _ _];rfl
lemma jd {l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : ∀ a b c3 k,es l v a b c3 k=@Bool.rec (λ_=>J) false (k (Nat.xor l (m0 true l v a b)) (u6 v a b c3)) (Nat.beq (Nat.lor a (cov true l v)) l):=by
 induction v with
 | nil=>intro a b c3 k;change @Bool.rec (λ_=>J) false (k (Nat.xor l b) (Nat.xor b c3)) (Nat.beq a l)=_;rw[show Nat.lor a (cov true l [])=a from Nat.or_zero a];rfl
 | cons w v ih =>intro a b c3 k;have hw:w.sp1=sp true l w.s:=cw (d:=true) (e w (by simp));change es l v (Nat.lor a w.sp1) (Nat.lor b (Nat.land a w.sp1)) (Nat.lor c3 (Nat.land b w.sp1)) k=_;rw[ih (λ u hu=>e u (by simp[hu]))];change @Bool.rec (λ_=>J) false (k (Nat.xor l (m0 true l v (Nat.lor a w.sp1) (Nat.lor b (Nat.land a w.sp1)))) (u6 (w :: v) a b c3)) (Nat.beq (Nat.lor (Nat.lor a w.sp1) (cov true l v)) l)=_;rw[hw];change @Bool.rec (λ_=>J) false (k (Nat.xor l (m0 true l (w :: v) a b)) (u6 (w :: v) a b c3)) (Nat.beq (Nat.lor (Nat.lor a (sp true l w.s)) (cov true l v)) l)=_;rw[show Nat.lor (Nat.lor a (sp true l w.s)) (cov true l v)=Nat.lor a (Nat.lor (sp true l w.s) (cov true l v)) from Nat.or_assoc _ _ _];rfl
def xr (k:ℕ):Bool × Bool × Bool:=match k with|0=>(false,false,false)|1=>(true,false,false)|2=>(true,true,false)|_=>(true,true,true)
lemma mn (i:ℕ)(v:Y W):∀ k a b c3,(a.testBit i,b.testBit i,c3.testBit i)=xr k -> (u6 v a b c3).testBit i=decide (k+(v.filter (λ w=>w.sp1.testBit i)).length=2):=by
 induction v with
 | nil =>intro k a b c3 h;change(Nat.xor b c3).testBit i=decide (k+0=2);rw[nx,B7];rcases k with _|_|_|k<;>simp_all[xr]
 | cons w v ih =>
  intro k a b c3 h;change(u6 v (Nat.lor a w.sp1) (Nat.lor b (Nat.land a w.sp1)) (Nat.lor c3 (Nat.land b w.sp1))).testBit i=_;rw[C5]
  cases hw:w.sp1.testBit i with
  | false =>
   have h':((Nat.lor a w.sp1).testBit i,(Nat.lor b (Nat.land a w.sp1)).testBit i,(Nat.lor c3 (Nat.land b w.sp1)).testBit i)=xr k:=by simp only[no,nl,C8,A3,hw,Bool.and_false,Bool.or_false];exact h
   simpa[hw] using ih k _ _ _ h'
  | true =>
   have h':((Nat.lor a w.sp1).testBit i,(Nat.lor b (Nat.land a w.sp1)).testBit i,(Nat.lor c3 (Nat.land b w.sp1)).testBit i)=xr (k+1):=by
    simp only[no,nl,C8,A3,hw,G7,Bool.or_true]
    rcases k with _|_|_|k<;>simp_all[xr]
   have:=ih (k+1) _ _ _ h';simp only[hw,ite_true,G4] at this⊢;rwa[show k+((v.filter (λ w=>w.sp1.testBit i)).length+1)=k+1+(v.filter (λ w=>w.sp1.testBit i)).length by omega]
lemma us {v:Y W}{i:ℕ}(h:(u6 v 0 0 0).testBit i=true):(v.filter (λ w=>w.sp1.testBit i)).length=2:=by have:=mn i v 0 0 0 0 (by simp[xr]);rw[h] at this;simpa using this.symm
lemma rn {l m:ℕ}{w:W}(e:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true)(h:SpOk l w) : w.spN=sp false l (w.s^^^m):=by
 rw[h.esN,h.ep,h.eq];apply A7;intro i;simp only[nl,nx,mt,B7,A3,C9,b7]
 cases d:l.testBit i
 · simp
 · obtain⟨f,k⟩:=e i d;simp only[d,H7,G7,a9,B2,B7,f,k]
   cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
structure StOk (P:List ℕ) (T l k t z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:s5 v S
 wok:∀ w∈v,WOk P w
 good:∀ w∈v,cz l w.s
 spok:∀ w∈v,SpOk l w
 bud:∃ b:ℕ->ℕ,(∀ j< P.length,b j≤ 15)∧Cl P T k b t S∧z=pk P.length (λ j=>16+b j - cnt v j)
structure Ctx (P:List ℕ) (l m g T:ℕ):Prop where
 lg:∀ i,l.testBit i=true->Lg NN m T i∧AA.testBit i=true
 hP:∀ j< P.length,P.getD j 0&&&m=P.getD j 0∧T&&&P.getD j 0≠0∧T&&&P.getD j 0≠P.getD j 0
 hg:g=pk P.length (λ_=>16)
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma y9 {k n t:ℕ}{v:Y W}{S:I ℕ}{b:ℕ->ℕ}(d:s5 v S)(f:∀ w∈v,WOk P w)(z:Cl P T k b t S)(hm:Min R m T n t S)(hk:n≤ k):∀ j< P.length,cnt v j≤ b j:=by
 intro j hj;obtain⟨p1,p2,p3⟩:=X.hP j hj;obtain⟨q,hq,hs⟩:=hm.const p1 p2 p3;have h0:¬ q+b j< k:=λ h=>z j hj q h hs
 have:cnt v j≤ (S.filter (m7 (P.getD j 0))).card:=by
  have e:cnt v j=(v.filter (λ w=>w.c.testBit (5*j))).length:=by
   clear d f
   induction v with
   | nil=>rfl
   | cons w v ih =>
    rw[g8,ih,C5,fl]
    cases w.c.testBit (5*j)<;>simp;omega
  rw[e,<-G0 W.s,<-J3 (d.1.sublist (E3.map _))];apply G2;intro x hx;simp only[F4,D3,B9] at hx;obtain⟨w,⟨h1,h2⟩,rfl⟩:=hx;rw[Finset.mem_filter];exact⟨d.mem.2 ⟨w,h1,rfl⟩,(f w h1).cst hj h2⟩
 omega
lemma qi {k f t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S)(n:Min R m T f t S)(h:f≤ k) : Nat.beq (Nat.land z g) g=true:=by
 obtain⟨b,hb,hc,hz⟩:=e.bud;have d:=y9 X e.rep e.wok hc n h;rw[nl,hz,X.hg,ii];· simp
 intro j hj;have:=hb j hj;have:=d j hj;omega
lemma i6 {f:ℕ->ℕ->Y W->J}{v z t k e:ℕ}{r:Y W}{S:I ℕ}{n:(Y W->J)->J}(d:∀ h,n h=h r)(hr:StOk P T l k t z r S)(hm:Min R m T e t S)(hk:e≤ k)(h:c7 f g v n z=false):f v z r=false:=by simp only[c7,bR,v5,qi X hr hm hk,cond_true,d] at h;exact h
end sound
lemma ae (x:ℕ){v:Y W}(k:(v.map W.s).Nodup):∀ h,r5 x v h=h (v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s x))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h;simp only[B6,C0] at k;change(@Bool.rec (λ_=>J) (r5 x v (λ r=>h (w :: r))) (h v) (Nat.beq w.s x):J)=_;rw[bR,C5]
  cases n:Nat.beq w.s x with
  | false=>simp[ih k.2]
  | true =>
   have d:=A2 n
   have hf:v.filter (λ u=>!Nat.beq u.s x)=v:=List.filter_eq_self.2 λ u hu=>by
    have f:u.s≠x:=λ e=>k.1 (by rw[d,<-e];exact C4 hu);simp[B5.2 λ h0=>f (A2 h0)]
   simp[hf]
lemma ac1 (x y:ℕ){v:Y W}(f:(v.map W.s).Nodup):∀ h,rm x y v h=h (v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s y))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h;simp only[B6,C0] at f;change(@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (rm x y v (λ r=>h (w :: r))) (r5 x v h) (Nat.beq w.s y)) (r5 y v h) (Nat.beq w.s x):J)=_;rw[bR,bR,C5]
  cases t:Nat.beq w.s x with
  | true =>have k:=A2 t;simp only[Bool.true_or,J0,B1,ae y f.2];congr 1;apply List.filter_congr;intro u hu;have d:u.s≠x:=λ e=>f.1 (by rw[k,<-e];exact C4 hu);simp[B5.2 λ h0=>d (A2 h0)]
  | false =>
   cases z:Nat.beq w.s y with
   | true =>have n:=A2 z;simp only[Bool.false_or,J0,B2,B1,ae x f.2];congr 1;apply List.filter_congr;intro u hu;have d:u.s≠y:=λ e=>f.1 (by rw[n,<-e];exact C4 hu);simp[B5.2 λ h0=>d (A2 h0)]
   | false=>simp[ih f.2]
lemma n8 (o:W)(x:ℕ)(z:o.s≠x){v:Y W}(f:(v.map W.s).Nodup)(k:∀ w∈v,w.s≠o.s) : ∀ h,z4 o x v h=x0 o v (λ r0=>r5 x r0 h):=by
 have d:Nat.beq o.s x=false:=B5.2 λ h0=>z (A2 h0)
 induction v with
 | nil=>intro h;change h [o]=@Bool.rec (λ_=>J) (h [o]) (h []) (Nat.beq o.s x);rw[d]
 | cons w t ih =>
  intro h;simp only[B6,C0] at f;have e:∀ u∈t,u.s≠o.s:=λ u hu=>k u (by simp[hu])
  change @Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J) (z4 o x t (λ r=>h (w :: r))) (x0 o t h) (Nat.beq w.s x))
   (@Bool.rec (λ_=>J) (r5 x (w :: t) (λ r=>h (o :: r))) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) =
   @Bool.rec (λ_=>J)
    (x0 o t (λ r=>@Bool.rec (λ_=>J) (r5 x r (λ r'=>h (w :: r'))) (h r) (Nat.beq w.s x)))
    (@Bool.rec (λ_=>J) (r5 x (o :: w :: t) h) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)
  cases Nat.ble w.s o.s with
  | false =>
   cases n:Nat.beq w.s x with
   | false=>exact ih f.2 e _
   | true=>rfl
  | true =>
   cases Nat.beq o.s w.s
   · change r5 x (w :: t) (λ r=>h (o :: r))=@Bool.rec (λ_=>J) (r5 x (w :: t) (λ r=>h (o :: r))) (h (w :: t)) (Nat.beq o.s x);rw[d]
   · rfl
lemma ds (o:W)(x y:ℕ)(n:o.s≠x)(z:o.s≠y){v:Y W}(k:(v.map W.s).Nodup)(ho:∀ w∈v,w.s≠o.s) : ∀ h,z5 o x y v h=x0 o v (λ r0=>rm x y r0 h):=by
 have e:Nat.beq o.s x=false:=B5.2 λ h0=>n (A2 h0);have f:Nat.beq o.s y=false:=B5.2 λ h0=>z (A2 h0)
 induction v with
 | nil =>intro h;change h [o]=@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (h [o]) (h []) (Nat.beq o.s y)) (h []) (Nat.beq o.s x);rw[e,f]
 | cons w t ih =>
  intro h;simp only[B6,C0] at k;have d:∀ u∈t,u.s≠o.s:=λ u hu=>ho u (by simp[hu])
  change @Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (z5 o x y t (λ r=>h (w :: r))) (z4 o x t h) (Nat.beq w.s y)) (z4 o y t h) (Nat.beq w.s x))
   (@Bool.rec (λ_=>J) (rm x y (w :: t) (λ r=>h (o :: r))) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) =
   @Bool.rec (λ_=>J)
    (x0 o t (λ r=>@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (rm x y r (λ r'=>h (w :: r'))) (r5 x r h) (Nat.beq w.s y)) (r5 y r h) (Nat.beq w.s x)))
    (@Bool.rec (λ_=>J) (rm x y (o :: w :: t) h) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)
  cases Nat.ble w.s o.s with
  | false =>
   cases Nat.beq w.s x with
   | true=>exact n8 o y z k.2 d _
   | false =>
    cases Nat.beq w.s y with
    | true=>exact n8 o x n k.2 d _
    | false=>exact ih k.2 d _
  | true =>
   cases Nat.beq o.s w.s
   · change rm x y (w :: t) (λ r=>h (o :: r))=@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (rm x y (w :: t) (λ r=>h (o :: r))) (r5 x (w :: t) h) (Nat.beq o.s y)) (r5 y (w :: t) h) (Nat.beq o.s x);rw[e,f]
   · rfl
lemma ce (o:W)(v:Y W)(d:∀ w∈v,w.s≠o.s):∃ r:Y W,r.Perm (o :: v)∧∀ h,x0 o v h=h r:=by
 induction v with
 | nil=>exact⟨[o],List.Perm.refl _,λ h=>rfl⟩
 | cons w v ih =>
  obtain⟨r,hp,hr⟩:=ih λ w' hw'=>d w' (by simp[hw'])
  have e:∀ h,x0 o (w :: v) h=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else x0 o v (λ r=>h (w :: r)):=by
   intro h
   change(@Bool.rec (λ_=>J) (x0 o v (λ r=>h (w :: r)))
    (@Bool.rec (λ_=>J) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s):J)=_
   rw[bR,bR]
  cases hb:Nat.ble w.s o.s with
  | true =>refine⟨o :: w :: v,List.Perm.refl _,λ h=>?_⟩;have:Nat.beq o.s w.s=false:=B5.2 λ h=>d w (by simp) (A2 h).symm;rw[e,hb,this];rfl
  | false =>refine⟨w :: r,(List.Perm.cons w hp).trans (List.Perm.swap _ _ _),λ h=>?_⟩;rw[e,hb,hr];rfl
lemma e6 {v:Y W}(k:(v.map W.s).Nodup){a:W}(d:a∈v) : (a :: v.filter (λ w=>!Nat.beq w.s a.s)).Perm v:=by
 induction v with
 | nil=>simp at d
 | cons w v ih =>
  simp only[B6,C0,D3,not_exists,not_and] at k;have f:∀ x y:ℕ,x≠y->Nat.beq x y=false:=λ x y h=>B5.2 λ h'=>h (A2 h');simp only[A8] at d
  rcases d with rfl|d
  · have:v.filter (λ w=>!Nat.beq w.s a.s)=v:=by
     rw[List.filter_eq_self];intro w' hw';rw[f _ _ (k.1 w' hw')];rfl
    rw[C5,this];simp
  · rw[C5,f w.s a.s (λ e=>k.1 a d e.symm)];simp only[Bool.not_false,if_true];exact(List.Perm.swap _ _ _).trans ((ih k.2 d).cons w)
lemma tg {v:Y W}{x y:ℕ}:v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s y)) = (v.filter (λ w=>!Nat.beq w.s x)).filter (λ w=>!Nat.beq w.s y):=by rw[List.filter_filter];congr 1;funext w;cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>rfl
lemma be {v:Y W}{x:ℕ}:v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s x))=v.filter (λ w=>!Nat.beq w.s x):=by congr 1;funext w;cases Nat.beq w.s x<;>rfl
inductive Shape (o a c:W) (v:List W):Bool->Bool->List W->Prop
 | ff {r}:(a :: c :: r).Perm (o :: v)->Shape o a c v false false r
 | tf {r}:(c :: r).Perm (o :: v)->Shape o a c v true false r
 | ft {r}:(a :: r).Perm (o :: v)->Shape o a c v false true r
 | tt {r}:r.Perm (o :: v)->Shape o a c v true true r
lemma Shape.cnt {o a c:W}{v r:Y W}{ka d:J}(h:Shape o a c v ka d r)(j:ℕ) : cnt r j+(bif ka then 0 else fl a j)+(bif d then 0 else fl c j)=fl o j+cnt v j:=by
 cases h with
 | ff h=>have:=i7 h j;simp only[g8] at this;simp;omega
 | tf h=>have:=i7 h j;simp only[g8] at this;simp;omega
 | ft h=>have:=i7 h j;simp only[g8] at this;simp;omega
 | tt h=>have:=i7 h j;simp only[g8] at this;simp;omega
lemma Shape.mem {o a c:W}{v r:Y W}{ka e:J}(h:Shape o a c v ka e r){w:W}(d:w∈r):w=o∨w∈v:=by
 have:w∈o :: v:=by
  cases h with
  | ff h=>exact h.subset (by simp[d])
  | tf h=>exact h.subset (by simp[d])
  | ft h=>exact h.subset (by simp[d])
  | tt h=>exact h.subset (by simp[d])
 simpa using this
lemma Shape.len {o a c:W}{v r:Y W}{ka d:J}(h:Shape o a c v ka d r) : r.length+(bif ka then 0 else 1)+(bif d then 0 else 1)=v.length+1:=by
 cases h with
 | ff h=>have:=h.length_eq;simp at this⊢;omega
 | tf h=>have:=h.length_eq;simp at this⊢;omega
 | ft h=>have:=h.length_eq;simp at this⊢;omega
 | tt h=>have:=h.length_eq;simp at this⊢;omega
lemma Shape.rep {o a c:W}{v r:Y W}{ka kc:J}(h:Shape o a c v ka kc r){S S':I ℕ}(hr:s5 v S)(ha:a∈v)(hc:c∈v)(h2:a.s≠c.s)(ho:o.s∉S)(t:∀ x,x∈S' ↔ x=o.s∨(x∈S∧(x=a.s->ka=true)∧(x=c.s->kc=true))):s5 r S':=by
 have d:((o :: v).map W.s).Nodup:=by simp only[B6,C0];refine⟨λ hm=>ho ?_,hr.1⟩;rw[<-hr.2];simpa using hm
 have f:∀ x,x∈v.map W.s ↔ x∈S:=λ x=>by rw[<-hr.2];simp
 have hm:∀ x,x∈(o :: v).map W.s ↔ x=o.s∨x∈S:=λ x=>by simp only[B6,A8,f]
 have z:=(f a.s).1 (C4 ha);have h0:=(f c.s).1 (C4 hc);have k:a.s≠o.s:=λ e=>ho (e ▸ z);have n:c.s≠o.s:=λ e=>ho (e ▸ h0)
 cases h with
 | ff h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[B6,C0,A8,not_or] at hn;refine⟨hn.2.2,J4 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[B6,A8] at hx;rw[F4,t];constructor
  · intro h1;have n1:x≠a.s:=λ e=>hn.1.2 (e ▸ h1);have n2:x≠c.s:=λ e=>hn.2.1 (e ▸ h1)
    rcases hx.1 (A5 (A5 h1)) with e|e
    · exact A6 e
    · exact A5 ⟨e,λ e=>absurd e n1,λ e=>absurd e n2⟩
  · rintro (e|⟨e,f1,f2⟩)
    · rcases hx.2 (A6 e) with e'|e'|e'
      · exact absurd (e'.symm.trans e) k
      · exact absurd (e'.symm.trans e) n
      · exact e'
    · rcases hx.2 (A5 e) with e'|e'|e'
      · exact absurd (f1 e') (by simp)
      · exact absurd (f2 e') (by simp)
      · exact e'
 | tf h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[B6,C0] at hn;refine⟨hn.2,J4 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[B6,A8] at hx;rw[F4,t];constructor
  · intro h1;have n2:x≠c.s:=λ e=>hn.1 (e ▸ h1)
    rcases hx.1 (A5 h1) with e|e
    · exact A6 e
    · exact A5 ⟨e,λ_=>rfl,λ e=>absurd e n2⟩
  · rintro (e|⟨e,f1,f2⟩)
    · exact(hx.2 (A6 e)).resolve_left λ e'=>n (e'.symm.trans e)
    · exact(hx.2 (A5 e)).resolve_left λ e'=>by simpa using f2 e'
 | ft h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[B6,C0] at hn;refine⟨hn.2,J4 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[B6,A8] at hx;rw[F4,t];constructor
  · intro h1;have n2:x≠a.s:=λ e=>hn.1 (e ▸ h1)
    rcases hx.1 (A5 h1) with e|e
    · exact A6 e
    · exact A5 ⟨e,λ e=>absurd e n2,λ_=>rfl⟩
  · rintro (e|⟨e,f1,f2⟩)
    · exact(hx.2 (A6 e)).resolve_left λ e'=>k (e'.symm.trans e)
    · exact(hx.2 (A5 e)).resolve_left λ e'=>by simpa using f1 e'
 | tt h =>have hn:=(h.map W.s).nodup_iff.2 d;refine⟨hn,J4 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;rw[F4,t,hx];simp
lemma mh {o a c:W}{v r:Y W}(ho:∀ w∈v,w.s≠o.s)(e:r.Perm (o :: v))(hv:(v.map W.s).Nodup)(t:a∈v)(z:c∈v)(n:a.s≠c.s) : Shape o a c v false false (r.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s c.s))) ∧ Shape o a c v true false (r.filter (λ w=>!(Nat.beq w.s c.s||Nat.beq w.s c.s))) ∧ Shape o a c v false true (r.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s)))∧Shape o a c v true true r:=by
 have d:(r.map W.s).Nodup:=by refine(e.map W.s).nodup_iff.2 ?_;simp only[B6,C0,D3,not_exists,not_and];exact⟨λ w hw=>ho w hw,hv⟩
 have f:a∈r:=e.symm.subset (by simp[t]);have k:c∈r:=e.symm.subset (by simp[z]);refine⟨.ff ?_,.tf ?_,.ft ?_,.tt e⟩
 · rw[tg];have h1:=e6 d f
   have h2:c∈r.filter (λ w=>!Nat.beq w.s a.s):=by rw[B9];refine⟨k,?_⟩;rw[B5.2 λ h=>n (A2 h).symm];rfl
   exact((e6 (d.sublist (E3.map _)) h2).cons a).trans (h1.trans e)
 · rw[be];exact(e6 d k).trans e
 · rw[be];exact(e6 d f).trans e
lemma kj {v:Y W}{a c:W}(f:a∈v)(k:c∈v)(e:(v.map W.s).Nodup)(d:a.s≠c.s)(j:ℕ) : fl a j+fl c j≤ cnt v j:=by
 have h1:=i7 (e6 e f) j
 have h2:c∈v.filter (λ w=>!Nat.beq w.s a.s):=by rw[B9];refine⟨k,?_⟩;rw[B5.2 λ h=>d (A2 h).symm];rfl
 have h3:=i7 (e6 (e.sublist (E3.map _)) h2) j;simp only[g8] at h1 h3;omega
lemma ki {v:Y W}{a:W}(d:a∈v)(e:(v.map W.s).Nodup)(j:ℕ):fl a j≤ cnt v j:=by have h1:=i7 (e6 e d) j;simp only[g8] at h1;omega
def jp (nr:ℕ)(d:Bool)(a c:W):W := bif d then (λ p q=>(λ pq=>⟨a.s|||c.s,a.a&&&c.a,a.b|||c.b,(a.a&&&c.a)|||(a.b|||c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq,Nat.xor p q⟩) (Nat.land p q)) (Nat.lor a.p c.p) (Nat.lor a.q c.q) else (λ p q=>(λ pq=>⟨a.s&&&c.s,a.a|||c.a,a.b&&&c.b,(a.a|||c.a)|||(a.b&&&c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq,Nat.xor p q⟩) (Nat.land p q)) (Nat.land a.p c.p) (Nat.land a.q c.q)
def a5 (d:Bool)(a c:W):W:=jp 0 d a c
lemma cm (e:ℕ)(d:J)(a c:W):(jp e d a c).s=op d a.s c.s:=by cases d<;>rfl
lemma qx {l:ℕ}{a c:W}(d:J)(f:SpOk l a)(h:SpOk l c):SpOk l (a5 d a c):=by
 have ep:(a5 d a c).p=Nat.land (a5 d a c).s l:=by cases d<;>(apply A7;intro i;simp only[a5,jp,B2,B1,nl,no,A3,C8,f.ep,h.ep];cases a.s.testBit i<;>cases c.s.testBit i<;>cases l.testBit i<;>rfl)
 have eq:(a5 d a c).q=Nat.land (Nat.shiftRight (a5 d a c).s NN) l:=by cases d<;>(apply A7;intro i;simp only[a5,jp,B2,B1,nl,no,mt,A3,C8,C9,f.eq,h.eq];cases a.s.testBit (NN+i)<;>cases c.s.testBit (NN+i)<;>cases l.testBit i<;>rfl)
 refine⟨ep,eq,?_,by cases d<;>rfl,by cases d<;>rfl⟩
 have e:(a5 d a c).sp0=Nat.xor (a5 d a c).p (Nat.land (a5 d a c).p (a5 d a c).q):=by cases d<;>rfl
 rw[e,ep,eq];apply A7;intro i;simp only[nl,nx,mt,b7,B7,A3,C9]
 cases l.testBit i
 · simp
 · simp only[G7,H7,a9,B2]
   cases (a5 d a c).s.testBit i<;>cases (a5 d a c).s.testBit (NN+i)<;>rfl
lemma r9 (d:J)(a c:W):(a5 d a c).s=op d a.s c.s:=cm 0 d a c
lemma uf {P:Y ℕ}{a c:W}(k:ℕ)(d:J)(e:WOk P a)(f:WOk P c):WOk P (jp k d a c):=by
 cases d
 · refine⟨ew e.pa f.pa,cg e.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   · have h:(a.a|||c.a).testBit (5*j)=true:=h;rw[C8,E2] at h;rw[cm k,v7]
     rcases h with h|h
     · rw[e.ca j hj h];simp[op]
     · rw[f.ca j hj h];simp[op]
   · have h:(a.b&&&c.b).testBit (5*j)=true:=h;rw[A3,B3] at h;rw[cm k,v7,e.cb j hj h.1,f.cb j hj h.2,bh]
 · refine⟨cg e.pa,ew e.pb f.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   · have h:(a.a&&&c.a).testBit (5*j)=true:=h;rw[A3,B3] at h;rw[cm k,v7,e.ca j hj h.1,f.ca j hj h.2,bh]
   · have h:(a.b|||c.b).testBit (5*j)=true:=h;rw[C8,E2] at h;rw[cm k,v7]
     rcases h with h|h
     · rw[e.cb j hj h];apply A7;intro i;simp[op]
     · rw[f.cb j hj h];apply A7;intro i;simp[op]
lemma xa {P:Y ℕ}{a c:W}(d:J)(e:WOk P a)(f:WOk P c):WOk P (a5 d a c):=uf 0 d e f
lemma ug {l x y:ℕ}(d:J)(e:cz l x)(f:cz l y):cz l (op d x y):=by
 refine⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
 · rw[b5,b5,e.1 i j h h1 h2,f.1 i j h h1 h2]
 · rw[b5,b5,e.2 i j h h1 h2,f.2 i j h h1 h2]
lemma wn {P:Y ℕ}{a c:W}(d:WOk P a):a.c&&&c.c=pk P.length (λ j=>fl a j*fl c j):=by rw[vg (cg (y:=c.c) d.pc)];refine j0 λ j _=>?_;rw[A3];unfold fl;cases a.c.testBit (5*j)<;>cases c.c.testBit (5*j)<;>rfl
lemma aq {P:Y ℕ}{a:W}(d:WOk P a):a.c=pk P.length (fl a):=vg d.pc
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma gb {k k' t z:ℕ}{v r:Y W}{S S':I ℕ}{f:J}{a c:W}{ka kc:J}(n:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hb:Bi R f a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(a3:ka=decide (a.s∈S'))(a4:kc=decide (c.s∈S'))(h3:Shape (a5 f a c) a c v ka kc r) : StOk P T l k t (z+(a.c&&&c.c) - (a5 f a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧ (∀ da dc:J,(da=false->ka=true)->(dc=false->kc=true) -> Nat.beq (Nat.land (z+(a.c&&&c.c) - (a5 f a c).c - (bif da then 0 else a.c) - (bif dc then 0 else c.c)) g) g=true):=by
 obtain⟨b,h1,h9,hz⟩:=n.bud;have b0:=y9 X n.rep n.wok h9 hm (by omega);have h8:a.s≠c.s:=hb.1;have b3:=hb.fresh hl hm.2;have a2:(a5 f a c).s∉S:=by rw[r9];exact λ h=>b3 (b4 _ _ (by simpa using h))
 have wa:=n.wok a ha;have wc:=n.wok c hc;have wo:=xa f wa wc
 have h6:s5 r S':=by
  refine h3.rep n.rep ha hc h8 a2 λ x=>?_;obtain⟨_,U,e1,e2,_⟩:=hb;rw[r9] at a2⊢
  rw[e2,A4];constructor
  · rintro (h|h)
    · exact A6 h
    · refine A5 ⟨by rw[e1];simp[h],?_,?_⟩
      · rintro rfl;rw[a3,e2];simp[h]
      · rintro rfl;rw[a4,e2];simp[h]
  · rintro (h|⟨h,f1,f2⟩)
    · exact A6 h
    · rw[e1] at h;simp only[A4] at h
      rcases h with h|h|h
      · have:=f1 h;rw[a3,F3,e2,A4] at this;rw[h];exact this
      · have:=f2 h;rw[a4,F3,e2,A4] at this;rw[h];exact this
      · exact A5 h
 have h7:∀ w∈r,WOk P w:=λ w hw=>(h3.mem hw).elim (λ e=>e ▸ wo) (n.wok w)
 have q0:∀ w∈r,cz l w.s:=λ w hw=>by
  rcases h3.mem hw with rfl|h
  · rw[r9];exact ug _ (n.good a ha) (n.good c hc)
  · exact n.good w h
 let b':ℕ->ℕ:=λ j=>b j - max (fl a j) (fl c j)
 have h4:Cl P T k b' t S':=by
  intro j hj q hq hsol;have c1:=b0 j hj;have h2:=kj ha hc n.rep.1 h8 j;simp only[b'] at hq
  by_cases d:a.c.testBit (5*j)=true∨c.c.testBit (5*j)=true
  · refine h9 j hj q ?_ (hb.kill (d.imp (wa.cst hj) (wc.cst hj)) hsol)
    have:1≤ max (fl a j) (fl c j):=by rcases d with h|h<;>simp[fl,h]
    have:=l6 a j;have:=l6 c j;omega
  · push Not at d;refine h9 j hj (q+1) ?_ (hb.im hsol);have e1:fl a j=0:=by simp[fl,d.1]
    have e2:fl c j=0:=by simp[fl,d.2]
    rw[e1,e2] at hq;simp at hq;omega
 have b1:=hb.min hl hm.2;have h5:=y9 X h6 h7 h4 b1 hk
 have h0:∀ j< P.length,1≤ 16+b j - cnt v j+fl a j*fl c j∧fl (a5 f a c) j≤ 1 ∧
   16≤ 16+b j - cnt v j+fl a j*fl c j - fl (a5 f a c) j∧16+b j - cnt v j+fl a j*fl c j - fl (a5 f a c) j< 32 ∧
   16+b j - cnt v j+fl a j*fl c j - fl (a5 f a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0)=16+b' j - cnt r j:=by
  intro j hj;have q1:=b0 j hj;have q2:=h5 j hj;have q3:=kj ha hc n.rep.1 h8 j;have q4:=h1 j hj;have q5:=h3.cnt j;have q6:=l6 a j;have q7:=l6 c j;have q8:=l6 (a5 f a c) j;simp only[b'] at q2⊢
  generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (a5 f a c) j=fo at *
  interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5⊢<;>omega
 have e1:z+(a.c&&&c.c) - (a5 f a c).c=pk P.length (λ j=>16+b j - cnt v j+fl a j*fl c j - fl (a5 f a c) j):=by rw[hz,wn wa,aq wo,jw,u5];intro j hj;have:=h0 j hj;omega
 have a1:∀ w∈r,SpOk l w:=λ w hw=>by
  rcases h3.mem hw with rfl|hw;exact qx f (n.spok a ha) (n.spok c hc);exact n.spok w hw
 refine⟨⟨h6,h7,q0,a1,b',λ j hj=>?_,h4,?_⟩,?_⟩
 · have:=h1 j hj;simp only[b'];omega
 · rw[e1]
   have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):=by
    cases ka
    · simp[pk]
    · exact aq wa
   have ec:(bif kc then c.c else 0)=pk P.length (λ j=>bif kc then fl c j else 0):=by
    cases kc
    · simp[pk]
    · exact aq wc
   have b2:∀ j,(bif ka then fl a j else 0)≤ 1:=λ j=>by cases ka<;>simp[l6]
   have c0:∀ j,(bif kc then fl c j else 0)≤ 1:=λ j=>by cases kc<;>simp[l6]
   rw[ea,ec,u5,u5]
   · exact j0 λ j hj=>(h0 j hj).2.2.2.2
   · intro j hj;have:=h0 j hj;have:=b2 j;have:=c0 j;omega
   · intro j hj;have:=h0 j hj;have:=b2 j;omega
 · intro da dc hda hdc;have e2:(bif da then 0 else a.c)=pk P.length (λ j=>bif da then 0 else fl a j):=by cases da with|false=>exact aq wa|true=>simp[pk]
   have e3:(bif dc then 0 else c.c)=pk P.length (λ j=>bif dc then 0 else fl c j):=by cases dc with|false=>exact aq wc|true=>simp[pk]
   rw[e1,e2,e3,u5,u5,nl,X.hg,ii];· simp
   · intro j hj;have q2:=h5 j hj;have q4:=h1 j hj;have q6:=l6 a j;have q7:=l6 c j;have hn:=h0 j hj;simp only[b'] at q2 hn
     cases da<;>cases dc<;>cases ka<;>cases kc<;>simp at hda hdc hn⊢<;>omega
   · intro j hj;have:=h0 j hj;have:=l6 a j;have:=l6 c j;cases da<;>cases dc<;>simp<;>omega
   · intro j hj;have:=h0 j hj;have:=l6 a j;cases da<;>simp<;>omega
lemma kl {k' t:ℕ}{v:Y W}{S S':I ℕ}{f:J}{a c:W}{i:ℕ}(hr:s5 v S)(hb:Bi R f a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hk:a.s∉S')(hu:(Nat.land (sp (pos' t) l a.s) (d7 (pos' t) l v)).testBit i=true) : bif f then c.s.testBit (NN+i)=false else c.s.testBit i=true:=by
 obtain⟨z,u1,u2⟩:=p6 hr ha hu;obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i z;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;have k:c.s≠a.s:=hb.1.symm;have d:=hb.sub.2.2 hw;rw[A4] at d
 have hg:a9 NN (pos' t) (op f a.s c.s) i=true:=by
  rcases d with rfl|h
  · exact hs
  · have:=u2 w h (λ e=>hk (e ▸ hw));rw[this] at hs;simp at hs
 have n:=u2 c.s hb.sub.2.1 k;revert hg n u1;unfold a9;simp only[b5]
 cases pos' t<;>cases f<;>cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>cases c.s.testBit i <;>
  cases c.s.testBit (NN+i)<;>simp
end sound
def x3 (d:Bool)(l o tw2:ℕ)(w:W):X := ⟨w,w.s,w.p,w.q,Nat.land (sp d l w.s) o,Nat.beq w.r 0,Nat.beq (Nat.land (sp d l w.s) o) 0,Nat.land w.sp0 tw2,Nat.land w.spN tw2⟩
lemma du {d:J}{l o e:ℕ}{v:Y W}(f:∀ w∈v,SpOk l w) : vd d o e v=v.map (x3 d l o e):=by
 induction v with
 | nil=>rfl
 | cons w t ih =>change ⟨w,w.s,w.p,w.q,Nat.land (mi d w) o,Nat.beq w.r 0,Nat.beq (Nat.land (mi d w) o) 0,Nat.land w.sp0 e,Nat.land w.spN e⟩ :: vd d o e t=x3 d l o e w :: t.map (x3 d l o e);rw[ih (λ u hu=>f u (by simp[hu])),cw (f w (by simp))];rfl
lemma ls {l o:ℕ}{w:W}(e:SpOk l w)(f:Nat.beq (Nat.land w.sp0 o) 0=true) : Nat.add (Nat.land w.spN o) AA=ar true l o w:=by
 have d:Nat.land (sp false l w.s) o=0:=by rw[<-e.es0];exact A2 f
 unfold ar;dsimp only;rw[d,F2];dsimp only;unfold gj;congr 1;apply A7;intro i;have b0:=congrArg (λ n=>n.testBit i) d;rw[e.esN,e.ep,e.eq];simp only[b7,a9,B2,B1,nl,nx,mt,A3,B7,C9,F6] at b0⊢
 cases hl:l.testBit i<;>cases h:w.s.testBit i<;>cases k:w.s.testBit (NN+i)<;>cases ho:o.testBit i<;>simp_all
lemma hitHF_mkHF' (f e:ℕ):c8 (f8 f) (f8 e)=bx f e:=by
 have ex:(f&&&HX)&&&(e&&&HX)=(f&&&HX)&&&e:=by rw[<-E9,Nat.and_right_comm f HX e,E9,J2,Nat.and_right_comm]
 have ey:(f&&&HY)&&&(e&&&HY)=(f&&&e)&&&HY:=by rw[<-E9,Nat.and_right_comm f HY e,E9,J2]
 unfold c8 f8 bx;simp only[nl];rw[ex,ey]
lemma n0 (a b:HF):c8 a b=c8 b a:=by unfold c8;simp only[bR,nl];rw[E7 a.x b.x,E7 a.y b.y]
lemma cc (f:HF):c6 f []=false:=by cases f;rfl
lemma aw (f e:HF)(m:Y HF):c6 f (e :: m)=@Bool.rec (λ_=>J) (c6 f m) true (c8 f e):=by
 cases f;cases e;unfold c6 c8;dsimp only
 cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>rfl
lemma jf (f:HF):m9 f []=[]:=by cases f;rfl
lemma gi (f e:HF)(m:Y HF):m9 f (e :: m)=@Bool.rec (λ_=>Y HF) (m9 f m) (e :: m9 f m) (c8 f e):=by
 cases f;cases e;unfold m9 c8;dsimp only
 cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>rfl
lemma hitsHF_false' {f:HF}{m:Y HF}(h:∀ e∈m,c8 f e=false):c6 f m=false:=by
 induction m with
 | nil=>exact cc f
 | cons e m ih=>rw[aw,bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
lemma y3 {f:HF}{m:Y HF}(h:c6 f m=true):∃ e∈m,c8 f e=true:=by
 induction m with
 | nil=>rw[cc] at h;simp at h
 | cons e m ih =>
  rw[aw] at h
  cases h1:c8 f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
lemma au {d:J}{l o:ℕ}{v:Y W}(f:∀ w∈v,SpOk l w) : g9 d o v=(v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0))).map (λ w=>f8 (ar d l o w)):=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  have hw:=f w (by simp);have e:=ih (λ u hu=>f u (by simp[hu]))
  change @Bool.rec (λ_=>Y HF) (f8 (Nat.add (Nat.land w.sp0 o) AA) :: g9 d o v)
   (@Bool.rec (λ_=>Y HF) (g9 d o v)
    (@Bool.rec (λ_=>Y HF) (f8 (Nat.add (Nat.land w.spN o) AA) :: g9 d o v) (g9 d o v) (Nat.beq (Nat.land w.spN o) 0)) d)
   (Nat.beq (Nat.land w.sp0 o) 0)=_
  rw[e]
  cases h0:Nat.beq (Nat.land w.sp0 o) 0 with
  | false =>simp only[C5,h0,Bool.not_false,Bool.true_or,B1,B6];congr 2;unfold ar;dsimp only;rw[<-hw.es0,h0];cases d<;>rfl
  | true =>
   cases d with
   | false=>simp only[C5,h0,J0,Bool.false_and,Bool.or_self,B2];rfl
   | true =>
    cases h1:Nat.beq (Nat.land w.spN o) 0 with
    | true=>simp only[C5,h0,h1,J0,Bool.and_false,Bool.or_self,B2];rfl
    | false =>simp only[C5,h0,h1,J0,Bool.not_false,H7,Bool.false_or,B1,B6];congr 2;exact ls hw h0
lemma fq {d:J}{l o:ℕ}{v:Y W}{m:Y HF}(n:∀ w∈v,SpOk l w)(h:v.Pairwise (λ a b=>bx (gj d l o b) (gj d l o a)=false))(k:∀ f∈m,∀ w∈v,c8 f (f8 (gj d l o w))=false) : w9 d o v m=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[B8] at h;have hw:=n w (by simp);have e:∀ u∈v,SpOk l u:=λ u hu=>n u (by simp[hu])
  change @Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J) (w9 d o v (f8 (Nat.add (Nat.land (mi d w) o) AA) :: m)) true (c6 (f8 (Nat.add (Nat.land (mi d w) o) AA)) m))
   (w9 d o v m) (Nat.beq (Nat.land (mi d w) o) 0)=false
  cases hu:Nat.beq (Nat.land (mi d w) o) 0 with
  | true=>exact ih e h.2 (λ f hf u hu'=>k f hf u (by simp[hu']))
  | false =>
   have ef:Nat.add (Nat.land (mi d w) o) AA=gj d l o w:=by rw[cw hw];rfl
   rw[ef,hitsHF_false' (λ f hf=>by rw[n0];exact k f hf w (by simp))]
   exact ih e h.2 (λ f hf u hu'=>by
    simp only[A8] at hf
    rcases hf with rfl|hf
    · rw[n0,hitHF_mkHF'];exact h.1 u hu'
    · exact k f hf u (by simp[hu']))
lemma ev {d:Y HF}(h:w4 d=false):d≠[]:=by cases d<;>simp[w4] at h⊢
lemma r8 {d:Y HF}(h:g5 d=false):2≤ d.length:=by rcases d with _|⟨_,_|_⟩<;>simp[g5,w4] at h⊢
lemma ej (x y:Y HF):ke x y=x++y:=by induction x with|nil=>rfl|cons a r ih=>change a :: ke r y=a :: (r++y);rw[ih]
def bq (F0:W->HF)(col:ℕ->ℕ)(c:Cm)(A B:List W):Prop := c.a=A.map F0∧c.b=B.map F0 ∧ (∃ κ:ℕ,κ≤ 1∧(∀ u∈A,col u.s=κ)∧(∀ u∈B,col u.s=1 - κ)) ∧ (B=[]->A.length=1) ∧ (B≠[]->(∀ u∈A,∃ v∈B,c8 (F0 u) (F0 v)=true)∧(∀ v∈B,∃ u∈A,c8 (F0 u) (F0 v)=true))
def bp (F0:W->HF)(r:List W)(col:ℕ->ℕ)(cs:List Cm):Prop := ∃ ws:List (List W × List W), List.Forall₂ (λ c p=>bq F0 col c p.1 p.2) cs ws ∧ (ws.flatMap (λ p=>p.1++p.2)).Nodup ∧ (∀ w∈ws.flatMap (λ p=>p.1++p.2),w∈r)
lemma gu {F0:W->HF}{r:Y W}{col:ℕ->ℕ}{w:W}(c0:col w.s≤ 1)(a3:∀ w'∈r,c8 (F0 w) (F0 w')=true->col w.s≠col w'.s) : ∀ (cs:Y Cm) (S O:Y HF) (Q:Y Cm) (A0 B0:Y W) (wsC wsQ:Y (Y W × Y W)), List.Forall₂ (λ c p=>bq F0 col c p.1 p.2) cs wsC -> List.Forall₂ (λ c p=>bq F0 col c p.1 p.2) Q wsQ -> S=A0.map F0->O=B0.map F0 -> (∀ u∈A0,col u.s=col w.s)->(∀ u∈B0,col u.s=1 - col w.s) -> w∈A0->(B0=[]->A0=[w]) -> (B0≠[]->(∀ u∈A0,∃ v∈B0,c8 (F0 u) (F0 v)=true)∧(∀ v∈B0,∃ u∈A0,c8 (F0 u) (F0 v)=true)) -> (A0++B0++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup -> (∀ u∈A0++B0,u∈w :: r) -> (∀ u∈wsC.flatMap (λ p=>p.1++p.2),u∈r) -> (∀ u∈wsQ.flatMap (λ p=>p.1++p.2),u∈r) -> ∃ cs',bp F0 (w :: r) col cs'∧∀ k,w5 k (F0 w) cs S O Q=k cs':=by
 classical
 intro cs;induction cs with
 | nil =>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW
  refine⟨⟨S,O⟩ :: Q,⟨(A0,B0) :: wsQ,List.Forall₂.cons ⟨hS,hO,⟨col w.s,c0,hAc,hBc⟩,λ h=>by rw[hB0eq h];rfl,hAB⟩ hqW,?_,?_⟩,λ k=>rfl⟩
  · simpa[D0,H3] using hnd
  · intro u hu;simp only[D0,C7] at hu
    rcases hu with (h|h)|h
    · exact hABr u (by simp[h])
    · exact hABr u (by simp[h])
    · exact D7 _ (hQr u h)
 | cons c cs ih =>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW with
  | cons hc0 hcsW =>
   rename_i p0 wsC
   rcases p0 with ⟨Ca,Cb⟩
   obtain⟨q4,q5,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩:=hc0;have h4:∀ u∈Ca,u∈r:=λ u hu=>hCr u (by simp[D0,hu]);have t:∀ u∈Cb,u∈r:=λ u hu=>hCr u (by simp[D0,hu])
   have q3:c6 (F0 w) c.a=true->∃ (k1:ℕ),∃ u0∈Ca,c8 (F0 w) (F0 u0)=true:=by intro h;rw[q4] at h;obtain⟨e,he,q0⟩:=y3 h;obtain⟨u0,f,rfl⟩:=D3.1 he;exact⟨col u0.s,u0,f,q0⟩
   have h3:c6 (F0 w) c.b=true->∃ (k2:ℕ),∃ u0∈Cb,c8 (F0 w) (F0 u0)=true:=by intro h;rw[q5] at h;obtain⟨e,he,q0⟩:=y3 h;obtain⟨u0,f,rfl⟩:=D3.1 he;exact⟨col u0.s,u0,f,q0⟩
   have h0:∀ k,w5 k (F0 w) (c :: cs) S O Q =
     @Bool.rec (λ_=>Nat)
      (@Bool.rec (λ_=>Nat) (w5 k (F0 w) cs S O (c :: Q)) (w5 k (F0 w) cs (ke c.a S) (ke c.b O) Q) (c6 (F0 w) c.b))
      (@Bool.rec (λ_=>Nat) (w5 k (F0 w) cs (ke c.b S) (ke c.a O) Q) 0 (c6 (F0 w) c.b)) (c6 (F0 w) c.a):=λ_=>rfl
   set d:=wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2);have q1:(A0++B0++Ca++Cb++d).Nodup:=by simpa[d,D0,H3] using hnd
   cases h1:c6 (F0 w) c.a with
   | true =>
    obtain⟨k1,u0,f,n⟩:=q3 h1;have hκne:col w.s≠κ:=by have:=a3 u0 (h4 u0 f) n;rwa[hκa u0 f] at this
    cases h2:c6 (F0 w) c.b with
    | true =>obtain⟨k2,u1,b1,b2⟩:=h3 h2;have:=a3 u1 (t u1 b1) b2;rw[hκb u1 b1] at this;omega
    | false =>
     have q6:(A0++B0++Ca++Cb++d).Perm ((Cb++A0)++(Ca++B0)++d):=by
      have p1:(A0++B0++Ca++Cb).Perm ((Cb++A0)++(Ca++B0)):=by rw[K3];intro x;simp[List.count_append];omega
      exact p1.append_right d
     have z:((Cb++A0)++(Ca++B0)++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q6.nodup_iff.1 q1;simpa[d,H3] using this
     obtain⟨cs',q2,h9⟩:=ih (ke c.b S) (ke c.a O) Q (Cb++A0) (Ca++B0) wsC wsQ hcsW hqW
      (by rw[ej,q5,hS,J1]) (by rw[ej,q4,hO,J1])
      (λ u hu=>by simp only[C7] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only[C7] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hBc u hu)
      (by simp[hwA])
      (λ hnil=>absurd (F9 B0 f) (by rw[hnil];simp))
      (λ_=>⟨λ u hu=>by
        simp only[C7] at hu
        rcases hu with hu|hu
        · obtain⟨v,hv,h6⟩:=(hCab (J5 hu)).2 u hu;exact⟨v,by simp[hv],by rwa[n0]⟩
        · by_cases h7:B0=[]
          · have a2:u=w:=by rw[hB0eq h7] at hu;simpa using hu
            exact⟨u0,by simp[f],a2 ▸ n⟩
          · obtain⟨v,hv,h6⟩:=(hAB h7).1 u hu;exact⟨v,by simp[hv],h6⟩,
       λ v hv=>by
        simp only[C7] at hv
        rcases hv with hv|hv
        · by_cases a4:Cb=[]
          · have a1:=hCb0 a4
            rcases Ca with _|⟨x,_|_⟩
            · simp at a1
            · have b3:v=x:=by simpa using hv
              have b0:u0=x:=by simpa using f
              exact⟨w,by simp[hwA],by rw[b3,<-b0];exact n⟩
            · simp at a1
          · obtain⟨u,hu,h5⟩:=(hCab a4).1 v hv;exact⟨u,by simp[hu],by rwa[n0]⟩
        · obtain⟨u,hu,h5⟩:=(hAB (J5 hv)).2 v hv
          exact⟨u,by simp[hu],h5⟩⟩)
      z
      (λ u hu=>by simp only[C7] at hu;rcases hu with (h|h)|(h|h);exact D7 _ (t u h);exact hABr u (by simp[h]);exact D7 _ (h4 u h);exact hABr u (by simp[h]))
      (λ u hu=>hCr u (by simp[D0,hu])) hQr
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
   | false =>
    cases h2:c6 (F0 w) c.b with
    | true =>
     obtain⟨k2,u0,f,n⟩:=h3 h2;have h8:Cb≠[]:=J5 f;have hκeq:col w.s=κ:=by have:=a3 u0 (t u0 f) n;rw[hκb u0 f] at this;omega
     have q7:(A0++B0++Ca++Cb++d).Perm ((Ca++A0)++(Cb++B0)++d):=by
      have p2:(A0++B0++Ca++Cb).Perm ((Ca++A0)++(Cb++B0)):=by rw[K3];intro x;simp[List.count_append];omega
      exact p2.append_right d
     have z:((Ca++A0)++(Cb++B0)++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q7.nodup_iff.1 q1;simpa[d,H3] using this
     obtain⟨cs',q2,h9⟩:=ih (ke c.a S) (ke c.b O) Q (Ca++A0) (Cb++B0) wsC wsQ hcsW hqW
      (by rw[ej,q4,hS,J1]) (by rw[ej,q5,hO,J1])
      (λ u hu=>by simp only[C7] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only[C7] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hBc u hu)
      (by simp[hwA])
      (λ hnil=>absurd (F9 B0 f) (by rw[hnil];simp))
      (λ_=>⟨λ u hu=>by
        simp only[C7] at hu
        rcases hu with hu|hu
        · obtain⟨v,hv,h6⟩:=(hCab h8).1 u hu;exact⟨v,by simp[hv],h6⟩
        · by_cases h7:B0=[]
          · have a2:u=w:=by rw[hB0eq h7] at hu;simpa using hu
            exact⟨u0,by simp[f],a2 ▸ n⟩
          · obtain⟨v,hv,h6⟩:=(hAB h7).1 u hu;exact⟨v,by simp[hv],h6⟩,
       λ v hv=>by
        simp only[C7] at hv
        rcases hv with hv|hv
        · obtain⟨u,hu,h5⟩:=(hCab h8).2 v hv;exact⟨u,by simp[hu],h5⟩
        · obtain⟨u,hu,h5⟩:=(hAB (J5 hv)).2 v hv;exact⟨u,by simp[hu],h5⟩⟩)
      z
      (λ u hu=>by simp only[C7] at hu;rcases hu with (h|h)|(h|h);exact D7 _ (h4 u h);exact hABr u (by simp[h]);exact D7 _ (t u h);exact hABr u (by simp[h]))
      (λ u hu=>hCr u (by simp[D0,hu])) hQr
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
    | false =>
     have q8:(A0++B0++Ca++Cb++d).Perm (A0++B0++wsC.flatMap (λ p=>p.1++p.2)++(Ca++Cb)++wsQ.flatMap (λ p=>p.1++p.2)):=by rw[K3];intro x;simp[d,List.count_append];omega
     have z:(A0++B0++wsC.flatMap (λ p=>p.1++p.2)++((Ca,Cb) :: wsQ).flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q8.nodup_iff.1 q1;simpa[D0,H3] using this
     obtain⟨cs',q2,h9⟩:=ih S O (c :: Q) A0 B0 wsC ((Ca,Cb) :: wsQ) hcsW
      (List.Forall₂.cons ⟨q4,q5,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩ hqW)
      hS hO hAc hBc hwA hB0eq hAB z hABr
      (λ u hu=>hCr u (by simp[D0,hu]))
      (λ u hu=>by simp only[D0,C7] at hu;rcases hu with (h|h)|h;exact h4 u h;exact t u h;exact hQr u h)
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
lemma ja {F0:W->HF}{col:ℕ->ℕ}:∀ (v r:Y W) (cs:Y Cm), (∀ w∈v,col w.s≤ 1)->bp F0 r col cs -> (v++r).Nodup -> (∀ w∈v,∀ w'∈r,c8 (F0 w) (F0 w')=true->col w.s≠col w'.s) -> v.Pairwise (λ a b=>c8 (F0 b) (F0 a)=true->col b.s≠col a.s) -> ∃ cs',bp F0 (v++r) col cs'∧di (v.map F0) cs=(bif g7 cs' false then 1 else 2):=by
 intro v;induction v with
 | nil=>intro r cs _ hok _ _ _;exact⟨cs,hok,by simp only[List.map_nil,di];cases g7 cs false<;>rfl⟩
 | cons w v ih =>
  intro r cs h1 hok hnd h3 h4;rw[B8] at h4;obtain⟨ws,q2,h0,k⟩:=hok
  have e:w∉v∧w∉r∧(v++r).Nodup:=by have n:=C0.1 hnd;exact⟨λ hv=>n.1 (F9 r hv),λ hr=>n.1 (H2 v hr),n.2⟩
  have d:w∉ws.flatMap (λ p:Y W × Y W=>p.1++p.2):=λ h=>e.2.1 (k w h)
  have z:([w]++[]++ws.flatMap (λ p:Y W × Y W=>p.1++p.2)++([]:Y (Y W × Y W)).flatMap (λ p:Y W × Y W=>p.1++p.2)).Nodup:=by simpa using C0.2 ⟨d,h0⟩
  obtain⟨q0,h8,h5⟩:=gu (F0:=F0) (r:=r) (col:=col) (w:=w) (h1 w (by simp)) (h3 w (by simp))
   cs [F0 w] [] [] [w] [] ws [] q2 List.Forall₂.nil rfl rfl
   (by simp) (by simp) (by simp) (λ_=>rfl) (by simp) z (by simp) k (by simp)
  have h7:(v++(w :: r)).Nodup:=(List.perm_middle (l₁:=v) (l₂:=r) (a:=w)).symm.nodup_iff.1 hnd
  obtain⟨q1,h9,h6⟩:=ih (w :: r) q0 (λ x hx=>h1 x (by simp[hx])) h8 h7
   (λ x hx w' hw'=>by
    simp only[A8] at hw';rcases hw' with rfl|hw'
    · exact h4.1 x hx
    · exact h3 x (by simp[hx]) w' hw') h4.2
  obtain⟨q3,h2,f,t⟩:=h9
  refine⟨q1,⟨q3,h2,f,λ u hu=>by
   have:=t u hu;simp only[C7,A8] at this⊢
   rcases this with h|rfl|h;exact A6 (A5 h);exact A6 (A6 rfl);exact A5 h⟩,?_⟩
  change w5 (di (v.map F0)) (F0 w) cs [F0 w] [] []=_;rw[h5,h6]
lemma n7 {F0:W->HF}{col:ℕ->ℕ}{c:Cm}{A B:Y W}(k:bq F0 col c A B)(v:B≠[])(t:W)(d:t∉A++B) : ∃ p q:W,p∈A++B∧q∈A++B∧p≠q∧p≠t∧q≠t∧c8 (F0 p) (F0 q)=true:=by
 obtain⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=k;obtain⟨y,hy⟩:=List.exists_mem_of_ne_nil B v;obtain⟨x,hx,n⟩:=(hAB v).2 y hy;have f:x≠y:=λ e=>by have h1:=hκa x hx;have h2:=hκb y hy;rw[e] at h1;omega
 exact⟨x,y,by simp[hx],by simp[hy],f,λ e=>d (by simp[e ▸ hx]),λ e=>d (by simp[e ▸ hy]),n⟩
lemma bd {F0:W->HF}{col:ℕ->ℕ}{c:Cm}{A B:Y W}(h4:bq F0 col c A B)(v:(A++B).Nodup)(h0:2≤ A.length)(f:2≤ B.length)(n:W) : ∃ p q:W,p∈A++B∧q∈A++B∧p≠q∧p≠n∧q≠n∧c8 (F0 p) (F0 q)=true:=by
 obtain⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=h4;have k:B≠[]:=by intro e;rw[e] at f;simp at f
 have h1:A.Nodup:=(J7.1 v).1;have h2:B.Nodup:=(J7.1 v).2.1;have d:∀ x∈A,x∉B:=λ x hx hB=>(J7.1 v).2.2 x hx x hB rfl
 by_cases h3:n∈A
 · rcases A with _|⟨x1,_|⟨x2,At⟩⟩
   · simp at h0
   · simp at h0
   · have t:x1≠x2:=λ e=>(C0.1 h1).1 (by simp[e])
     obtain⟨x,hx,h5⟩:∃ x∈x1 :: x2 :: At,x≠n:=by by_cases h:x1=n;exact⟨x2,by simp,λ e=>t (h.trans e.symm)⟩;exact⟨x1,by simp,h⟩
     obtain⟨y,hy,z⟩:=(hAB k).1 x hx;exact⟨x,y,F9 _ hx,H2 _ hy,λ e=>d x hx (e ▸ hy),h5,λ e=>d n h3 (e ▸ hy),z⟩
 · rcases B with _|⟨y1,_|⟨y2,Bt⟩⟩
   · simp at f
   · simp at f
   · have t:y1≠y2:=λ e=>(C0.1 h2).1 (by simp[e])
     obtain⟨y,hy,h6⟩:∃ y∈y1 :: y2 :: Bt,y≠n:=by by_cases h:y1=n;exact⟨y2,by simp,λ e=>t (h.trans e.symm)⟩;exact⟨y1,by simp,h⟩
     obtain⟨x,hx,z⟩:=(hAB k).2 y hy;exact⟨x,y,F9 _ hx,H2 _ hy,λ e=>d x hx (e ▸ hy),λ e=>h3 (e ▸ hx),h6,z⟩
lemma bc {F0:W->HF}{r:Y W}{col:ℕ->ℕ} : ∀ (cs:Y Cm) (ws:Y (Y W × Y W)) (s:J) (wa:W), List.Forall₂ (λ c p=>bq F0 col c p.1 p.2) cs ws -> (ws.flatMap (λ p=>p.1++p.2)).Nodup -> (∀ w∈ws.flatMap (λ p=>p.1++p.2),w∈r) -> (s=true->∃ c0 A0 B0,bq F0 col c0 A0 B0∧B0≠[]∧(∀ u∈A0++B0,u∈r)∧(∀ u∈A0++B0,u∉ws.flatMap (λ p=>p.1++p.2))) -> g7 cs s=false -> ∃ p q:W,p∈r∧q∈r∧p≠q∧p≠wa∧q≠wa∧c8 (F0 p) (F0 q)=true:=by
 intro cs;induction cs with
 | nil=>intro _ s _ _ _ _ _ h;simp[g7] at h
 | cons c cs ih =>
  intro ws s wa hcw hnd hr hs hst
  cases hcw with
  | cons hc0 hcsW =>
   rename_i p ws
   rcases p with ⟨A,B⟩
   rw[D0] at hnd;have d:=J7.1 hnd;have f:∀ u∈A++B,u∈r:=λ u hu=>hr u (by rw[D0];exact F9 _ hu);have h5:∀ u∈ws.flatMap (λ p=>p.1++p.2),u∈r:=λ u hu=>hr u (by rw[D0];exact H2 _ hu)
   have k:∀ u∈A++B,u∉ws.flatMap (λ p=>p.1++p.2) :=λ u hu hmem=>d.2.2 u hu u hmem rfl
   change(@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (g7 cs true) (g5 c.b)) (g7 cs true) (g5 c.a))
     false s)
    (g7 cs s) (w4 c.b):J)=false at hst
   cases t:w4 c.b with
   | true =>
    rw[t] at hst
    exact ih ws s wa hcsW d.2.1 h5 (λ hs1=>by
     obtain⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs hs1
     exact⟨c0,A0,B0,h1,h2,h3,λ u hu hmem=>h4 u hu (by rw[D0];exact H2 _ hmem)⟩) hst
   | false =>
    have n:B≠[]:=by intro e;have:=ev t;rw[hc0.2.1,e] at this;exact this rfl
    rw[t] at hst
    cases s with
    | true =>
     obtain⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs rfl
     by_cases h6:wa∈A0++B0
     · have h9:wa∉A++B:=λ h=>h4 wa h6 (by rw[D0];exact F9 _ h);obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=n7 hc0 n wa h9;exact⟨p,q,f p hp,f q hq,v,z,h0,hh⟩
     · obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=n7 h1 h2 wa h6;exact⟨p,q,h3 p hp,h3 q hq,v,z,h0,hh⟩
    | false =>
     dsimp only at hst
     cases h7:g5 c.a with
     | true =>rw[h7] at hst;exact ih ws true wa hcsW d.2.1 h5 (λ_=>⟨c,A,B,hc0,n,f,k⟩) hst
     | false =>
      rw[h7] at hst;dsimp only at hst
      cases h8:g5 c.b with
      | true =>rw[h8] at hst;exact ih ws true wa hcsW d.2.1 h5 (λ_=>⟨c,A,B,hc0,n,f,k⟩) hst
      | false =>
       have q0:2≤ A.length:=by have:=r8 h7;rw[hc0.1,G0] at this;exact this
       have q1:2≤ B.length:=by have:=r8 h8;rw[hc0.2.1,G0] at this;exact this
       obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=bd hc0 d.1 q0 q1 wa;exact⟨p,q,f p hp,f q hq,v,z,h0,hh⟩
lemma z8 (u d:ℕ):qv u d=Nat.beq (Nat.xor (Nat.land u d) u) 0:=by
 unfold qv;rw[bR]
 cases hu:Nat.beq u 0 with
 | true=>have e:=A2 hu;subst e;simp[nl,nx]
 | false =>
  simp only[B2]
  cases h:Nat.beq (Nat.land u d) u with
  | true =>have e:u&&&d=u:=A2 h;symm;change Nat.beq ((u&&&d)^^^u) 0=true;rw[e,Nat.xor_self];rfl
  | false =>
   symm;apply B5.2;intro h0;have e0:(u&&&d)^^^u=0:=A2 h0
   have f:u&&&d=u:=by
    apply A7;intro i;have:=congrArg (λ n=>n.testBit i) e0;simp only[B7,F6] at this
    cases h1:(u&&&d).testBit i<;>cases h2:u.testBit i<;>simp_all
   rw[show Nat.land u d=u from f,F2] at h;simp at h
lemma z9 (u d:ℕ):qw u d=Nat.beq (Nat.land u d) 0:=by
 unfold qw;rw[bR]
 cases hu:Nat.beq u 0 with
 | true=>have e:=A2 hu;subst e;simp[nl]
 | false=>rfl
def dg (d:Bool)(tw2:ℕ)(a c:W):Bool := bif d then (Nat.beq (Nat.land (Nat.land a.sp0 tw2) c.spN) 0&&Nat.beq (Nat.land (Nat.land a.spN tw2) c.sp0) 0) else true
def w6 (useO:Bool)(thr:ℕ)(d:Bool)(f:ℕ->ℕ->List W->Bool)(m g e n z:ℕ)(v:List W):X->X->Bool := bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then ib d (bif useO then ly thr f m g e (Nat.pred n) z v else wx f m g e (Nat.pred n) z v) else ib d (f1 (bif useO then ly thr f m g e (Nat.pred n) z v else wx f m g e (Nat.pred n) z v))) else (bif useO then fb thr d f m g (Nat.pred n) z v else ku d f m g (Nat.pred n) z v)
lemma ue (f:ℕ->ℕ->Y W->J)(d:J)(l m g e n o h z:ℕ)(v:Y W)(k:∀ w∈v,SpOk l w)(go:(X->X->J)->Y X->J) : t8 f d m g e n o h z v go=go (w6 false 0 d f m g e n z v) (v.map (x3 d l o h)):=by
 rw[<-du k];unfold t8 w6
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma qt (h:ℕ)(f:ℕ->ℕ->Y W->J)(d:J)(l m g e n o k z:ℕ)(v:Y W)(t:∀ w∈v,SpOk l w)(go:(X->X->J)->Y X->J) : dv h f d m g e n o k z v go=go (w6 true h d f m g e n z v) (v.map (x3 d l o k)):=by
 rw[<-du t];unfold dv w6
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
def v0 (d d':Bool)(l o:ℕ)(a c:W):ℕ:=bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN) else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma lv {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : Nat.land (Nat.land (sp d l a.s) o) c.p=Nat.land (Nat.land (sp d l a.s) o) c.s:=by rw[e.ep];apply A7;intro i;simp only[nl,b7,A3];cases l.testBit i<;>simp
lemma lw {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : Nat.land (Nat.land (sp d l a.s) o) c.q=Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):=by rw[e.eq];apply A7;intro i;simp only[nl,mt,b7,A3];cases l.testBit i<;>simp
lemma dw {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : qv (Nat.land (sp d l a.s) o) c.p=qv (Nat.land (sp d l a.s) o) c.s:=by unfold qv;rw[lv e]
lemma dx {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : qw (Nat.land (sp d l a.s) o) c.q=qw (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):=by unfold qw;rw[lw e]
lemma ez (d:J)(e:ℕ)(a c:W) : (@Bool.rec (λ_=>J) true (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land (Nat.land a.spN e) c.sp0) 0) (Nat.beq (Nat.land (Nat.land a.sp0 e) c.spN) 0)) d:J)=dg d e a c:=by cases d<;>simp only[dg,bR]<;>cases Nat.beq (Nat.land (Nat.land a.sp0 e) c.spN) 0<;>rfl
lemma cp {h:W->W->J->J->J->ℕ->ℕ->ℕ->ℕ->ℕ->J}{d:J}{l o e:ℕ}{a c:W}(ha:SpOk l a)(hc:SpOk l c)(k:ib d h (x3 d l o e a) (x3 d l o e c)=false)(f:J) : h a c (Nat.beq (v0 d f l o a c) 0) (Nat.beq (v0 d f l o c a) 0) (dg d e a c) (a5 f a c).s (a5 f a c).p (a5 f a c).q (a5 f a c).a (a5 f a c).b=false:=by
 unfold ib at k;dsimp only[x3] at k;have v:=ez d e a c;rw[v] at k
 have n:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.p) (Nat.land (sp d l a.s) o)) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (v0 d false l o a c) 0:=by change qv (Nat.land (sp d l a.s) o) c.p=_;rw[dw hc,z8];rfl
 have t:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.p) (Nat.land (sp d l c.s) o)) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (v0 d false l o c a) 0:=by change qv (Nat.land (sp d l c.s) o) a.p=_;rw[dw ha,z8];rfl
 have z:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.q) 0) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (v0 d true l o a c) 0:=by change qw (Nat.land (sp d l a.s) o) c.q=_;rw[dx hc,z9];rfl
 have h0:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.q) 0) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (v0 d true l o c a) 0:=by change qw (Nat.land (sp d l c.s) o) a.q=_;rw[dx ha,z9];rfl
 rw[n,t,z,h0,bR,Bool.cond_eq_ite] at k
 split_ifs at k with h1
 · cases f
   · rw[Bool.not_eq_true] at h1;exact h1
   · exact k
lemma z6 {f:ℕ->ℕ->Y W->J}{m g e n z:ℕ}{v r0:Y W}{a c:W}{t k h4:J}{d:J}(h:wx f m g e n z v a c t k h4 (a5 d a c).s (a5 d a c).p (a5 d a c).q (a5 d a c).a (a5 d a c).b=false)(h9:(a5 d a c).s≠0)(q0:(a5 d a c).s≠m)(h8:Nat.beq (Nat.land (z+(a.c&&&c.c) - (a5 d a c).c - (bif t then 0 else a.c) - (bif k then 0 else c.c)) g) g=true)(h3:∀ h',x0 (a5 d a c) v h'=h' r0) : lu f g e n (z+(a.c&&&c.c) - (a5 d a c).c) a.c c.c a.s c.s t k h4 r0=false:=by
 have h5:Nat.beq (a5 d a c).s 0=false:=B5.2 λ h0=>h9 (A2 h0);have h6:Nat.beq (a5 d a c).s m=false:=B5.2 λ h1=>q0 (A2 h1)
 have h7:(⟨(a5 d a c).s,(a5 d a c).a,(a5 d a c).b,(a5 d a c).c,0,(a5 d a c).p,(a5 d a c).q,Nat.xor (a5 d a c).p (Nat.land (a5 d a c).p (a5 d a c).q),Nat.xor (a5 d a c).q (Nat.land (a5 d a c).p (a5 d a c).q),Nat.xor (a5 d a c).p (a5 d a c).q⟩:W)=a5 d a c:=by cases d<;>rfl
 have q1:Nat.lor (a5 d a c).a (a5 d a c).b=(a5 d a c).c:=by cases d<;>rfl
 have q2:(@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (a5 d a c).c) a.c) c.c) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (a5 d a c).c) a.c) k) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (a5 d a c).c) c.c) (Nat.sub (Nat.add z (Nat.land a.c c.c)) (a5 d a c).c) k) t) =
   z+(a.c&&&c.c) - (a5 d a c).c - (bif t then 0 else a.c) - (bif k then 0 else c.c):=by
  cases t<;>cases k<;>simp
 unfold wx at h;simp only[q1,q2,bR] at h;have h2:Nat.beq (Nat.land (z+(a.c&&&c.c) - (a5 d a c).c - (bif t then 0 else a.c) - (bif k then 0 else c.c)) g) g=true:=h8;rw[h2] at h;simp only[B1,h5,h6,B2] at h;rw[h7,h3] at h;exact h
lemma cj {k:ℕ}{f:ℕ->ℕ->Y W->J}{m g e n z:ℕ}{v r0:Y W}{a c:W}{da dc h1:J}{d:J}(h:ly k f m g e n z v a c da dc h1 (a5 d a c).s (a5 d a c).p (a5 d a c).q (a5 d a c).a (a5 d a c).b=false)(h6:k< (a5 d a c).s)(h4:(a5 d a c).s≠0)(h5:(a5 d a c).s≠m)(h3:Nat.beq (Nat.land (z+(a.c&&&c.c) - (a5 d a c).c - (bif da then 0 else a.c) - (bif dc then 0 else c.c)) g) g=true)(t:∀ h',x0 (a5 d a c) v h'=h' r0) : lu f g e n (z+(a.c&&&c.c) - (a5 d a c).c) a.c c.c a.s c.s da dc h1 r0=false:=by
 have h2:Nat.ble (a5 d a c).s k=false:=B5.2 λ h0=>by have:=D9 h0;omega
 unfold ly at h;rw[bR,h2,B2] at h;exact z6 h h4 h5 h3 t
lemma ic {d:J}{f:ℕ->ℕ->Y W->J}{l o h2 m g n' z:ℕ}{v r0:Y W}{a c:W}{e:J}(ha:SpOk l a)(hc:SpOk l c)(hv:(v.map W.s).Nodup)(ho:∀ w∈v,w.s≠(a5 e a c).s)(hp:ku d f m g n' z v (x3 d l o h2 a) (x3 d l o h2 c)=false)(h3:Nat.beq (v0 d e l o a c) 0=true)(h4:Nat.beq (v0 d e l o c a) 0=true)(h6:dg d h2 a c=true)(q3:(a5 e a c).s≠0)(q4:(a5 e a c).s≠m)(n:(a5 e a c).s≠a.s)(t:(a5 e a c).s≠c.s)(q2:Nat.beq (Nat.land (z+(a.c&&&c.c) - (a5 e a c).c) g) g=true)(h5:∀ h',x0 (a5 e a c) v h'=h' r0) : rm a.s c.s r0 (f n' (z+(a.c&&&c.c) - (a5 e a c).c))=false:=by
 have h7:Nat.beq (a5 e a c).s 0=false:=B5.2 λ h0=>q3 (A2 h0);have h8:Nat.beq (a5 e a c).s m=false:=B5.2 λ h1=>q4 (A2 h1)
 have h9:(⟨(a5 e a c).s,(a5 e a c).a,(a5 e a c).b,(a5 e a c).c,0,(a5 e a c).p,(a5 e a c).q,Nat.xor (a5 e a c).p (Nat.land (a5 e a c).p (a5 e a c).q),Nat.xor (a5 e a c).q (Nat.land (a5 e a c).p (a5 e a c).q),Nat.xor (a5 e a c).p (a5 e a c).q⟩:W)=a5 e a c:=by cases e<;>rfl
 have q5:Nat.lor (a5 e a c).a (a5 e a c).b=(a5 e a c).c:=by cases e<;>rfl
 unfold ku at hp;dsimp only[x3] at hp;rw[ez,h6] at hp;dsimp only at hp
 have q0:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.p) (Nat.land (sp d l a.s) o)) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (v0 d false l o a c) 0:=by change qv (Nat.land (sp d l a.s) o) c.p=_;rw[dw hc,z8];rfl
 have q1:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.p) (Nat.land (sp d l c.s) o)) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (v0 d false l o c a) 0:=by change qv (Nat.land (sp d l c.s) o) a.p=_;rw[dw ha,z8];rfl
 have q7:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.q) 0) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (v0 d true l o a c) 0:=by change qw (Nat.land (sp d l a.s) o) c.q=_;rw[dx hc,z9];rfl
 have q8:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.q) 0) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (v0 d true l o c a) 0:=by change qw (Nat.land (sp d l c.s) o) a.q=_;rw[dx ha,z9];rfl
 rw[q0,q1,q7,q8] at hp;have q6:∀ {x y:J},(@Bool.rec (λ_=>J) y true x:J)=false->x=false∧y=false:=λ{x _} h=>by cases x<;>simp_all
 obtain⟨hF,hT⟩:=q6 hp
 have k:(λ sn pn qn x y =>
   @Bool.rec (λ_=>J) false
    (@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J)
      (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) λ z0=>st sn λ sn=>st x λ x=>st y λ y =>
       (λ pq=>z5 ⟨sn,x,y,Nat.lor x y,0,pn,qn,Nat.xor pn pq,Nat.xor qn pq,Nat.xor pn qn⟩ a.s c.s v (f n' z0)) (Nat.land pn qn))
      false (Nat.beq sn m))
     false (Nat.beq sn 0))
    (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
   (a5 e a c).s (a5 e a c).p (a5 e a c).q (a5 e a c).a (a5 e a c).b=false:=by
  cases e
  · rw[h3,h4] at hF;exact hF
  · rw[h3,h4] at hT;exact hT
 dsimp only at k;simp only[v5,q5,bR] at k;have a1:Nat.sub (Nat.add z (Nat.land a.c c.c)) (a5 e a c).c=z+(a.c&&&c.c) - (a5 e a c).c:=rfl;rw[a1,q2,h7,h8] at k;simp only[B1,B2] at k;rw[h9,ds _ _ _ n t hv ho,h5] at k;exact k
lemma fd {n:ℕ}{d:J}{f:ℕ->ℕ->Y W->J}{l o h6 m g n' z:ℕ}{v r0:Y W}{a c:W}{e:J}(ha:SpOk l a)(hc:SpOk l c)(hv:(v.map W.s).Nodup)(ho:∀ w∈v,w.s≠(a5 e a c).s)(hp:fb n d f m g n' z v (x3 d l o h6 a) (x3 d l o h6 c)=false)(h7:Nat.beq (v0 d e l o a c) 0=true)(h8:Nat.beq (v0 d e l o c a) 0=true)(q0:dg d h6 a c=true)(b0:n< (a5 e a c).s)(q7:(a5 e a c).s≠m)(h3:(a5 e a c).s≠a.s)(h5:(a5 e a c).s≠c.s)(q6:Nat.beq (Nat.land (z+(a.c&&&c.c) - (a5 e a c).c) g) g=true)(h9:∀ h',x0 (a5 e a c) v h'=h' r0) : rm a.s c.s r0 (f n' (z+(a.c&&&c.c) - (a5 e a c).c))=false:=by
 have q2:Nat.ble (a5 e a c).s n=false:=B5.2 λ h0=>by have:=D9 h0;omega
 have q1:Nat.beq (a5 e a c).s m=false:=B5.2 λ h1=>q7 (A2 h1)
 have q3:(⟨(a5 e a c).s,(a5 e a c).a,(a5 e a c).b,(a5 e a c).c,0,(a5 e a c).p,(a5 e a c).q,Nat.xor (a5 e a c).p (Nat.land (a5 e a c).p (a5 e a c).q),Nat.xor (a5 e a c).q (Nat.land (a5 e a c).p (a5 e a c).q),Nat.xor (a5 e a c).p (a5 e a c).q⟩:W)=a5 e a c:=by cases e<;>rfl
 have q8:Nat.lor (a5 e a c).a (a5 e a c).b=(a5 e a c).c:=by cases e<;>rfl
 unfold fb at hp;dsimp only[x3] at hp;rw[ez,q0] at hp;dsimp only at hp
 have q4:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.p) (Nat.land (sp d l a.s) o)) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (v0 d false l o a c) 0:=by change qv (Nat.land (sp d l a.s) o) c.p=_;rw[dw hc,z8];rfl
 have q5:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.p) (Nat.land (sp d l c.s) o)) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (v0 d false l o c a) 0:=by change qv (Nat.land (sp d l c.s) o) a.p=_;rw[dw ha,z8];rfl
 have a2:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.q) 0) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (v0 d true l o a c) 0:=by change qw (Nat.land (sp d l a.s) o) c.q=_;rw[dx hc,z9];rfl
 have a3:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.q) 0) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (v0 d true l o c a) 0:=by change qw (Nat.land (sp d l c.s) o) a.q=_;rw[dx ha,z9];rfl
 rw[q4,q5,a2,a3] at hp;have a1:∀ {x y:J},(@Bool.rec (λ_=>J) y true x:J)=false->x=false∧y=false:=λ{x _} h=>by cases x<;>simp_all
 obtain⟨hF,hT⟩:=a1 hp
 have k:(λ sn pn qn x y =>
   @Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) false
     (@Bool.rec (λ_=>J)
      (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) λ z0=>st sn λ sn=>st x λ x=>st y λ y =>
       (λ pq=>z5 ⟨sn,x,y,Nat.lor x y,0,pn,qn,Nat.xor pn pq,Nat.xor qn pq,Nat.xor pn qn⟩ a.s c.s v (f n' z0)) (Nat.land pn qn))
      false (Nat.beq sn m))
     (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
    false (Nat.ble sn n))
   (a5 e a c).s (a5 e a c).p (a5 e a c).q (a5 e a c).a (a5 e a c).b=false:=by
  cases e
  · have t:Nat.ble a.s n=false:=B5.2 λ h0=>by
     have h1:=D9 h0;have h2:(a5 false a c).s≤ a.s:=Nat.and_le_left;omega
    have h4:Nat.ble c.s n=false:=B5.2 λ h0=>by
     have h1:=D9 h0;have h2:(a5 false a c).s≤ c.s:=Nat.and_le_right;omega
    rw[t,h4,h7,h8] at hF;exact hF
  · rw[h7,h8] at hT;exact hT
 dsimp only at k;simp only[v5,q8,bR] at k;have a4:Nat.sub (Nat.add z (Nat.land a.c c.c)) (a5 e a c).c=z+(a.c&&&c.c) - (a5 e a c).c:=rfl;rw[a4,q2,q6,q1] at k;simp only[B1,B2] at k;rw[q3,ds _ _ _ h3 h5 hv ho,h9] at k;exact k
lemma l8 {h2:J}{q7:ℕ}{d:J}{l o h8 n e:ℕ}{f:ℕ->ℕ->Y W->J}{m g z:ℕ}{v r0:Y W}{a c:W}{k:J}(ha:SpOk l a)(hc:SpOk l c)(hv:(v.map W.s).Nodup)(ho:∀ w∈v,w.s≠(a5 k a c).s)(hf:w6 h2 q7 d f m g e n z v (x3 d l o h8 a) (x3 d l o h8 c)=false)(q5:h2=true->q7< (a5 k a c).s)(h7:(a5 k a c).s≠0)(h4:(a5 k a c).s≠m)(h5:(a5 k a c).s≠a.s)(h6:(a5 k a c).s≠c.s)(h3:Nat.beq (Nat.land (z+(a.c&&&c.c) - (a5 k a c).c - (bif Nat.beq (v0 d k l o a c) 0 then 0 else a.c) - (bif Nat.beq (v0 d k l o c a) 0 then 0 else c.c)) g) g=true)(t:∀ h',x0 (a5 k a c) v h'=h' r0)(h0:¬ n≤ e->Nat.beq (v0 d k l o a c) 0=true∧Nat.beq (v0 d k l o c a) 0=true∧dg d h8 a c=true)(h1:¬ n+1≤ e->Nat.beq (v0 d k l o a c) 0=true∨Nat.beq (v0 d k l o c a) 0=true) : (¬ n≤ e->rm a.s c.s r0 (f (Nat.pred n) (z+(a.c&&&c.c) - (a5 k a c).c))=false) ∧ (n≤ e->lu f g e (Nat.pred n) (z+(a.c&&&c.c) - (a5 k a c).c) a.c c.c a.s c.s (Nat.beq (v0 d k l o a c) 0) (Nat.beq (v0 d k l o c a) 0) (dg d h8 a c) r0=false):=by
 unfold w6 at hf
 cases b1:Nat.ble n e with
 | false =>
  have q1:¬ n≤ e:=λ h=>by rw[C1 h] at b1;simp at b1
  obtain⟨q3,q4,q2⟩:=h0 q1;rw[b1,B2] at hf
  have h9:Nat.beq (Nat.land (z+(a.c&&&c.c) - (a5 k a c).c) g) g=true:=by rw[q3,q4] at h3;simpa using h3
  refine⟨λ_=>?_,λ h=>absurd h q1⟩
  cases h2
  · exact ic ha hc hv ho hf q3 q4 q2 h7 h4 h5 h6 h9 t
  · exact fd ha hc hv ho hf q3 q4 q2 (q5 rfl) h4 h5 h6 h9 t
 | true =>
  have a1:n≤ e:=D9 b1;refine⟨λ hn=>absurd a1 hn,λ_=>?_⟩
  cases b2:Nat.ble (Nat.succ n) e with
  | false =>
   have q6:¬ n+1≤ e:=λ h=>by rw[C1 h] at b2;simp at b2
   rw[b1,b2,B1,B2] at hf;have hp:=cp ha hc hf k
   have q8:∀ (h:W->W->J->J->J->ℕ->ℕ->ℕ->ℕ->ℕ->J) oa oc ok2 s p q x y,
     (oa=true∨oc=true)->f1 h a c oa oc ok2 s p q x y=h a c oa oc ok2 s p q x y:=by
    intro h oa oc ok2 s p q x y hor;cases oa<;>cases oc<;>simp_all[f1]
   have q0:(bif h2 then ly q7 f m g e (Nat.pred n) z v else wx f m g e (Nat.pred n) z v) a c (Nat.beq (v0 d k l o a c) 0) (Nat.beq (v0 d k l o c a) 0) (dg d h8 a c) (a5 k a c).s (a5 k a c).p (a5 k a c).q (a5 k a c).a (a5 k a c).b=false:=by rw[q8 _ _ _ _ _ _ _ _ _ (h1 q6)] at hp;exact hp
   cases h2
   · exact z6 q0 h7 h4 h3 t
   · exact cj q0 (q5 rfl) h7 h4 h3 t
  | true =>
   rw[b1,b2,B1,B1] at hf;have hp:=cp ha hc hf k
   cases h2
   · exact z6 hp h7 h4 h3 t
   · exact cj hp (q5 rfl) h7 h4 h3 t
lemma r3 {f:ℕ->ℕ->Y W->J}{g e n z x y a c:ℕ}{t v k:J}{r0:Y W}(h:lu f g e n z x y a c t v k r0=false) : (t=true->v=true->k=true->rm a c r0 (f n z)=false) ∧ (v=true->n+1≤ e->Nat.beq (Nat.land (z - x) g) g=true->r5 c r0 (f (n+1) (z - x))=false) ∧ (t=true->n+1≤ e->c7 f g (n+1) (r5 a r0) (z - y)=false) ∧ (n+2≤ e->Nat.beq (Nat.land (z - x) g) g=true->c7 f g (n+2) (λ h=>h r0) (z - x - y)=false):=by
 simp only[lu,bR] at h;have b1:n+1≤ e->Nat.ble (Nat.succ n) e=true:=λ h=>C1 h;have b2:n+2≤ e->Nat.ble (Nat.succ (Nat.succ n)) e=true:=λ h=>C1 h;refine⟨?_,?_,?_,?_⟩
 · intro h1 h2 h3;subst h1 h2 h3;revert h;simp only[B1];cases rm a c r0 (f n z)<;>simp
 · intro h1 h2 hg;subst h1;rw[b1 h2] at h;have d:Nat.beq (Nat.land (Nat.sub z x) g) g=true:=hg;rw[d] at h;revert h;simp only[B1]
   cases r5 c r0 (f (Nat.succ n) (Nat.sub z x))<;>simp
 · intro h1 h2;subst h1;rw[b1 h2] at h
   cases d:Nat.beq (Nat.land (Nat.sub z x) g) g<;>rw[d] at h<;>revert h<;>simp only[B1,B2]
   · cases c7 f g (Nat.succ n) (r5 a r0) (Nat.sub z y)<;>simp
   · cases c7 f g (Nat.succ n) (r5 a r0) (Nat.sub z y)<;>simp
 · intro h2 hg;rw[b1 (by omega),b2 h2] at h;have d:Nat.beq (Nat.land (Nat.sub z x) g) g=true:=hg;rw[d] at h;revert h;simp only[B1]
   cases c7 f g (Nat.succ (Nat.succ n)) (λ h=>h r0) (Nat.sub (Nat.sub z x) y)<;>simp
lemma Live.rel {R':ℕ->ℕ}{m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S)(e:∀ d a b,Al R d a b->Al R' d a b):Live R' m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab hal _ ih=>exact .bi hab (e _ _ _ hal) ih
lemma Bi.rel {R':ℕ->ℕ}{a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(k:∀ d a b,Al R d a b->Al R' d a b):Bi R' d a b S S':=by obtain⟨e,U,e1,e2,f⟩:=h;exact⟨e,U,e1,e2,k _ _ _ f⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma uk {t k k' z:ℕ}{r:Y W}{S:I ℕ}(e:StOk P T l k t z r S)(v:Min R m T k' t S)(hk:k'≤ k)(hn:r.length+t=k+1):w9 (pos' t) (d7 (pos' t) l r) r []=false:=by
 cases f:w9 (pos' t) (d7 (pos' t) l r) r [] with
 | false=>rfl
 | true =>
   exfalso;have hs:=v.size;have h0:=e.rep.card;have h2:0< S.card:=v.1.pos;have d:S.card+t=k'+1:=by omega
   rw[fq e.spok] at f;· simp at f
   · have h1:r.Pairwise (λ a b=>a.s≠b.s):=D1.1 e.rep.1;refine h1.imp_of_mem λ{a b} ha hb' hab=>?_;by_contra hhit;rw[D2] at hhit;obtain⟨⟨s,n,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=x9 hhit
     have hu:∀ w,∀ i,(Nat.land (sp (pos' t) l w) (d7 (pos' t) l r)).testBit i=true->AA.testBit i=true:=by intro w i hi;simp only[nl,A3,b7,B3] at hi;exact(X.lg i hi.1.1).2
     obtain⟨i2,b1,b2,b3⟩:=b9 k6 (hu b.s) n x1;obtain⟨i1,a1,a2,a3⟩:=b9 k6 (hu a.s) n x2;obtain⟨j2,d1,d2,d3⟩:=b9 k7 (hu b.s) hs2 y1;obtain⟨j1,c1,c2,c3⟩:=b9 k7 (hu a.s) hs2 y2;obtain⟨l1,u1⟩:=p6 e.rep ha a3;obtain⟨l2,u2⟩:=p6 e.rep hb' b3;obtain⟨l3,u3⟩:=p6 e.rep ha c3;obtain⟨l4,u4⟩:=p6 e.rep hb' d3
     have g1:∀ w∈S,w.testBit i1=w.testBit i2:=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').1 _ _ ⟨s,n,a1,a2,b1,b2⟩ l1 l2
     have g2:∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
     have ma:=e.rep.mem.2 ⟨a,ha,rfl⟩;have mb:=e.rep.mem.2 ⟨b,hb',rfl⟩
     rcases G9 t with rfl|htp
     · have h:pos' 0=false:=by simp[pos']
       rw[h] at u1 u2 u3 u4
       exact ac0 v.1 v.2 (by simpa using d) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
     · have h:pos' t=true:=by simp[pos',htp]
       rw[h] at u1 u2 u3 u4
       exact ri v.1 v.2 d (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
   · simp
lemma qk {k t z:ℕ}{r:Y W}{S:I ℕ}{d:J}(v:StOk P T l k t z r S){a b:W}(ha:a∈r)(hb:b∈r)(h:bx (ar d l (d7 d l r) a) (ar d l (d7 d l r) b)=true):Ht NN m T d S a.s b.s:=by
 obtain⟨ua,pa,h2,f⟩:=dm v.rep ha;obtain⟨ub,pb,h3,n⟩:=dm v.rep hb;rw[h2,h3] at h;obtain⟨⟨s,e,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=x9 h;have h0:∀ i,ua.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (f i hi).1).2;have h1:∀ i,ub.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (n i hi).1).2;obtain⟨i1,a1,a2,a3⟩:=b9 k6 h0 e x1;obtain⟨i2,b1,b2,b3⟩:=b9 k6 h1 e x2;obtain⟨j1,c1,c2,c3⟩:=b9 k7 h0 hs2 y1;obtain⟨j2,d1,d2,d3⟩:=b9 k7 h1 hs2 y2;obtain⟨l1,u1,p1⟩:=f i1 a3;obtain⟨l2,u2,p2⟩:=n i2 b3;obtain⟨l3,u3,p3⟩:=f j1 c3;obtain⟨l4,u4,p4⟩:=n j2 d3;refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=v.rep.mem.1 hw;exact(v.good w' hw').1 _ _ ⟨s,e,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=v.rep.mem.1 hw;exact(v.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
end sound
lemma ix : ∀ {m:Y HF},m.Pairwise (λ p q=>c8 p q=false)->rt m=false:=by
 intro m
 induction m with
 | nil=>intro _;rfl
 | cons f t ih =>intro h;rw[B8] at h;change(@Bool.rec (λ_=>J) (rt t) true (c6 f t):J)=false;rw[bR,hitsHF_false' h.1,ih h.2];rfl
lemma lr (F:W->HF)(f:HF)(t:Y W):m9 f (t.map F)=(t.filter (λ q=>c8 f (F q))).map F:=by
 induction t with
 | nil=>exact jf f
 | cons x t ih =>
  rw[B6,gi,C5]
  cases c8 f (F x)<;>simp[ih]
lemma mx {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 0)(e:v.Pairwise (λ a b=>c8 (F a) (F b)=true->col a.s≠col b.s)):rt (v.map F)=false:=by
 refine ix ?_;rw[D1];refine e.imp_of_mem λ{a b} ha hb h=>?_
 cases hh:c8 (F a) (F b)
 · rfl
 · exfalso;have:=h hh;have:=d a ha;have:=d b hb;omega
lemma x5 {d g:Y HF->J}{c:ℕ}(h:d []=false)(k:∀ a t,d (a :: t)=false∨d (a :: t)=@Bool.rec (λ_=>J) (d t) true (g (m9 a t)))(hg:∀ {F:W->HF} {col:ℕ->ℕ} {v:Y W},(∀ w∈v,col w.s≤ c) -> v.Pairwise (λ a b=>c8 (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false){F:W->HF}{col:ℕ->ℕ}:∀ {v:Y W},(∀ w∈v,col w.s≤ c+1) -> v.Pairwise (λ a b=>c8 (F a) (F b)=true->col a.s≠col b.s) -> d (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact h
 | cons w t ih =>
  intro hc hp;rw[B8] at hp
  rcases k (F w) (t.map F) with h0|h1
  · exact h0
  · rw[B6,h1,bR,lr]
    have f:g ((t.filter (λ q=>c8 (F w) (F q))).map F)=false:=by
     let e:ℕ->ℕ:=λ x=>if col x< col w.s then col x else col x - 1;refine hg (col:=e) ?_ ?_
     · intro u hu;rw[B9] at hu;have h0:=hc w (by simp);have h1:=hc u (by simp[hu.1]);have h2:=hp.1 u hu.1 hu.2;dsimp only[e];split_ifs<;>omega
     · refine(hp.2.sublist E3).imp_of_mem λ{a b} ha hb hab hh=>?_;rw[B9] at ha hb;have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh;dsimp only[e];split_ifs<;>omega
    rw[f,B2];exact ih (λ u hu=>hc u (by simp[hu])) hp.2
lemma nd {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 1)(e:v.Pairwise (λ a b=>c8 (F a) (F b)=true->col a.s≠col b.s)):yd (v.map F)=false :=
 x5 (c:=0) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>mx h1 h2) d e
lemma gf {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 2)(e:v.Pairwise (λ a b=>c8 (F a) (F b)=true->col a.s≠col b.s)):nf (v.map F)=false :=
 x5 (c:=1) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>nd h1 h2) d e
lemma gg {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 3)(e:v.Pairwise (λ a b=>c8 (F a) (F b)=true->col a.s≠col b.s)):ng (v.map F)=false :=
 x5 (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩<;>[left;left;left;left;right]<;>rfl) (λ h1 h2=>gf h1 h2) d e
lemma nh {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 4)(e:v.Pairwise (λ a b=>c8 (F a) (F b)=true->col a.s≠col b.s)):rx (v.map F)=false :=
 x5 (c:=3) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩⟩<;>[left;left;left;left;left;right]<;>rfl) (λ h1 h2=>gg h1 h2) d e
def NK (R:ℕ->ℕ)(m T k' t:ℕ)(S:Finset ℕ):Prop := (∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->S1.card< S.card) ∧ ∀ a S1 k0 t0,k'=k0+1->t=t0+1->Un m a S S1->Live R m T k0 t0 S1->S1.card≤ S.card
lemma s5.nodup {v:Y W}{S:I ℕ}(h:s5 v S):v.Nodup:=List.Nodup.of_map _ h.1
lemma qr {R:ℕ->ℕ}{m T k' t:ℕ}{S:I ℕ}(hm:Min R m T k' t S)(hx:k'≤ S.card+t)(av:∀ a:ℕ,a∈S->∃ p q:ℕ,p∈S∧q∈S∧p≠q∧p≠a∧q≠a∧Ht NN m T (pos' t) S p q):NK R m T k' t S:=by
 have he:∀ t',pos' t=true∨t=t'->pos' t=true∨t'=0:=by
  intro t' h;rcases h with h|h;exact A6 h;subst h
  rcases G9 t with h|h;exact A5 h;exact A6 (by simp[pos',h])
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U)->S1=insert (op d a b) U->a∈U->b∉U->False:=by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha k;have h0:=hb.1;have h4:op d a b∉insert a (insert b U):=λ h=>hb.fresh hl hm.2 (b4 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h4 (by simp[h]);have eS:insert a (insert b U)=insert b U:=B4 (by simp[ha]);obtain⟨x,f,h1,h2,h3⟩:=gc (N:=NN) (e:=pos' t) hl (hb.min hl hm.2).2 (he t (A5 rfl));rw[A1 hf] at h1;rw[eS,A1 k] at hx;obtain⟨p,q,hp,hq,z,n,v,hh⟩:=av a (by simp);have:=cd h0 (A5 rfl) hl hp hq (λ e=>absurd e n) (λ_=>k) (λ e=>absurd e v) (λ_=>k) hh;have m1:=c5 (g:=op d a b) hp;have m2:=c5 (g:=op d a b) hq
  have h8:(if p=a∨p=b then op d a b else p)≠(if q=a∨q=b then op d a b else q):=by
   simp only[n,v,H1];have h6:p=b∨p∈U:=by simp at hp;grind
   have h7:q=b∨q∈U:=by simp at hq;grind
   split_ifs with r s s
   · exact absurd (r.trans s.symm) z
   · intro e;exact hf (e ▸ h7.resolve_left s)
   · intro e;exact hf (e ▸ h6.resolve_left r)
   · exact z
  have k1:=h3 _ m1 _ m2 h8 this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
 constructor
 · intro d a b S1 k0 hk' hb hl;by_contra hc;obtain⟨h0,U,e1,e2,q0⟩:=id hb;have h4:op d a b∉S:=λ h=>hb.fresh hl (by rw[<-hk'];exact hm.2) (b4 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h4 (by rw[e1];simp[h]);have q1:=(hb.min hl (by rw[<-hk'];exact hm.2)).size.1;have h9:S1.card=U.card+1:=by rw[e2,A1 hf]
   by_cases ha:a∈U
   · by_cases k:b∈U
     · have:S=U:=by rw[e1,B4 k,B4 ha]
       rw[this] at hx;omega
     · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha k
   · by_cases k:b∈U
     · exact kb d b a S1 k0 hk' hb.symm hl U (by rw[e1,E1]) (by rw[e2,g6]) k ha
     · have:S.card=U.card+2:=by rw[e1,A1 (by simp[h0,ha]),A1 k]
       omega
 · rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc;obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm.2 (b4 _ _ (by simp[h]));have ha:a∈U:=by by_contra ha;rw[A1 hf,A1 ha] at hc;omega
   have eS:insert a U=U:=B4 ha;obtain⟨x,f,h1,h2,h3⟩:=gc (N:=NN) (e:=true) hl (hu.min hl hm.2).2 (A6 rfl);rw[A1 hf] at h1;rw[eS] at hx;obtain⟨p,q,hp,hq,z,n,v,hh⟩:=av a (by simp);have h5:pos' (t0+1)=true:=by simp[pos']
   rw[h5] at hh;have:=ql hp hq (λ e=>absurd e n) (λ e=>absurd e v) hh;simp only[n,v,if_false] at this;have m1:p∈insert (a^^^m) U:=by rw[eS] at hp;simp[hp]
   have m2:q∈insert (a^^^m) U:=by rw[eS] at hq;simp[hq]
   have k1:=h3 _ m1 _ m2 z this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma e9 {k k' t z:ℕ}{v:Y W}{S:I ℕ}(n:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k) : f5 (pos' t) l (k+1 - t) v.length v=true:=by
 have e:Nat.beq (cov (pos' t) l v) l=true:=by
  rw[G6];apply A7;intro i
  cases d:l.testBit i with
  | false =>
   cases hc:(cov (pos' t) l v).testBit i with
   | false=>rfl
   | true =>obtain⟨w,_,hw⟩:=(k5 _ _ _ _).1 hc;rw[b7,d] at hw;simp at hw
  | true =>obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i d;obtain⟨a,ha,h0⟩:=hm.1.cov m1 m2 t1 t2;obtain⟨w,hw,rfl⟩:=n.rep.mem.1 ha;exact(k5 _ _ _ _).2 ⟨w,hw,by rw[b7,d,h0];rfl⟩
 have h1:=hm.size;have f:=n.rep.card;have h:v.length≤ k+1 - t:=by omega
 simp only[f5,bR,et n.spok,C1 h,e,B1]
omit X in
lemma s9 {l o:ℕ}{v:Y W}{S:I ℕ}(t:s5 v S){w:W}(z:w∈v)(ho:o=d7 true l v)(hb:f4 l o w=true) : ∃ i j,l.testBit i=true∧l.testBit j=true∧Uq NN true S w.s i∧Uq NN true S w.s j ∧ w.s.testBit i≠w.s.testBit j:=by
 subst ho;unfold f4 at hb;dsimp only at hb;rw[bR,bR] at hb;generalize hu:Nat.land (sp true l w.s) (d7 true l v)=u at hb
 cases h0:Nat.beq (Nat.land u w.s) 0 with
 | true=>rw[h0] at hb;simp at hb
 | false =>
  cases h1:Nat.beq (Nat.land u w.s) u with
  | true=>rw[h0,h1] at hb;simp at hb
  | false =>
   have d:(u&&&w.s)≠0:=λ e=>by rw[nl,e] at h0;simp at h0
   have f:(u&&&w.s)≠u:=λ e=>by rw[nl,e] at h1;simp at h1
   obtain⟨i,hi⟩:=D4 d;rw[A3,B3] at hi
   obtain⟨j,hj⟩:∃ j,(u&&&w.s).testBit j≠u.testBit j:=by by_contra hc;push Not at hc;exact f (A7 hc)
   rw[A3] at hj;have k:u.testBit j=true:=by cases h:u.testBit j<;>simp[h] at hj⊢
   have n:w.s.testBit j=false:=by cases h:w.s.testBit j<;>simp[h,k] at hj⊢
   subst hu;obtain⟨li,ui⟩:=p6 t z hi.1;obtain⟨lj,uj⟩:=p6 t z k;exact⟨i,j,li,lj,ui,uj,by rw[hi.2,n];decide⟩
omit X in
lemma s7 {l o:ℕ}:∀ {v:Y W},j8 l o v=true->∃ w∈v,f4 l o w=true
 | [],h=>by simp[j8] at h
 | w :: v,h=>by
  change(@Bool.rec (λ_=>J) (j8 l o v) true (f4 l o w):J)=true at h;rw[bR] at h
  cases hb:f4 l o w with
  | true=>exact⟨w,H0,hb⟩
  | false =>rw[hb,B2] at h;obtain⟨w',hw',h'⟩:=s7 h;exact⟨w',D7 _ hw',h'⟩
omit X in
lemma i5 {l o:ℕ}:∀ {v:Y W} {seen:J},f6 l o v seen=true -> (seen=true∧∃ w∈v,f4 l o w=true) ∨ (∃ w1 w2,[w1,w2].Sublist v∧f4 l o w1=true∧f4 l o w2=true)
 | [],_,h=>by simp[f6] at h
 | w :: v,seen,h=>by
  change(@Bool.rec (λ_=>J) (f6 l o v seen) (@Bool.rec (λ_=>J) (f6 l o v true) true seen) (f4 l o w):J)=true at h;rw[bR,bR] at h
  cases hb:f4 l o w with
  | false =>
   rw[hb,B2] at h
   rcases i5 h with ⟨hs,w',hw',h'⟩|⟨w1,w2,hsub,h1,h2⟩
   · exact A6 ⟨hs,w',D7 _ hw',h'⟩
   · exact A5 ⟨w1,w2,hsub.cons w,h1,h2⟩
  | true =>
   rw[hb,B1] at h
   cases seen with
   | true=>exact A6 ⟨rfl,w,H0,hb⟩
   | false =>
    rw[B2] at h
    rcases i5 h with ⟨_,w',hw',h'⟩|⟨w1,w2,hsub,h1,h2⟩
    · exact A5 ⟨w,w',(List.singleton_sublist.2 hw').cons_cons w,hb,h'⟩
    · exact A5 ⟨w1,w2,hsub.cons w,h1,h2⟩
lemma eh {t k k' z:ℕ}{r:Y W}{S:I ℕ}(hr:StOk P T l k t z r S)(n:Min R m T k' t S)(hk:k'≤ k)(hn:r.length+t=k+1)(h0:pos' t=true):j8 l (d7 (pos' t) l r) r=false:=by
 cases h:j8 l (d7 (pos' t) l r) r with
 | false=>rfl
 | true =>
  exfalso;rw[h0] at h;obtain⟨w,hw,e⟩:=s7 h;obtain⟨i,j,li,lj,ui,uj,v⟩:=s9 hr.rep hw rfl e;have hs:=n.size;have f:=hr.rep.card;have d:S.card+t=k'+1:=by omega
  exact v (ax n.1 n.2 d (X.lg _ li).1 (X.lg _ lj).1 (hr.rep.mem.2 ⟨w,hw,rfl⟩) ui uj)
lemma z7 {k k' t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(hm:Min R m T k' t S)(hx:k'≤ S.card+t)(q5:pos' t=true)(h2:f6 l (d7 (pos' t) l v) v false=true) : NK R m T k' t S:=by
 rw[q5] at h2
 obtain⟨w1,w2,h5,q3,q4⟩:∃ w1 w2,[w1,w2].Sublist v∧f4 l (d7 true l v) w1=true ∧
   f4 l (d7 true l v) w2=true:=by
  rcases i5 h2 with ⟨hc,_⟩|h
  · simp at hc
  · exact h
 have q1:w1∈v:=h5.subset (by simp);have q2:w2∈v:=h5.subset (by simp)
 have q0:w1.s≠w2.s:=by
  have n:w1≠w2:=by have:=hs.rep.nodup.sublist h5;simpa using this
  exact λ e=>n (hs.rep.inj q1 q2 e)
 have av:∀ a:ℕ,∃ p∈S,p≠a∧∃ i j,Lg NN m T i∧Lg NN m T j∧Uq NN true S p i∧Uq NN true S p j ∧
   p.testBit i≠p.testBit j:=by
  intro a
  by_cases h1:w1.s=a
  · obtain⟨i,j,li,lj,ui,uj,n⟩:=s9 hs.rep q2 rfl q4;exact⟨w2.s,hs.rep.mem.2 ⟨w2,q2,rfl⟩,λ e=>q0 (h1.trans e.symm),i,j,(X.lg _ li).1,(X.lg _ lj).1,ui,uj,n⟩
  · obtain⟨i,j,li,lj,ui,uj,n⟩:=s9 hs.rep q1 rfl q3;exact⟨w1.s,hs.rep.mem.2 ⟨w1,q1,rfl⟩,h1,i,j,(X.lg _ li).1,(X.lg _ lj).1,ui,uj,n⟩
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U) ->
   S1=insert (op d a b) U->a∈U->b∉U->False:=by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha f;have h7:=hb.1;have h9:op d a b∉insert a (insert b U):=λ h=>hb.fresh hl hm.2 (b4 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h9 (by simp[h]);have eS:insert a (insert b U)=insert b U:=B4 (by simp[ha]);have h3:=hb.min hl hm.2;have h6:=h3.size.1;rw[A1 hf] at h6;rw[eS,A1 f] at hx;have h0:(insert (op d a b) U).card+t=k0+1:=by rw[A1 hf];omega
  obtain⟨p,hp,h4,i,j,li,lj,ui,uj,n⟩:=av a;have vi:=e7 (A6 rfl) hl li hp (λ e=>absurd e h4) (λ_=>f) ui;have vj:=e7 (A6 rfl) hl lj hp (λ e=>absurd e h4) (λ_=>f) uj;have h8:=ax hl h3.2 h0 li lj (c5 (g:=op d a b) hp) vi vj;rw[j5 h7 ui vi,j5 h7 uj vj] at h8;exact n h8
 constructor
 · intro d a b S1 k0 hk' hb hl;by_contra hc;obtain⟨h7,U,e1,e2,_⟩:=id hb;have h9:op d a b∉S:=λ h=>hb.fresh hl (by rw[<-hk'];exact hm.2) (b4 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h9 (by rw[e1];simp[h]);have q7:=(hb.min hl (by rw[<-hk'];exact hm.2)).size.1;have q6:S1.card=U.card+1:=by rw[e2,A1 hf]
   by_cases ha:a∈U
   · by_cases f:b∈U
     · have:S=U:=by rw[e1,B4 f,B4 ha]
       rw[this] at hx;omega
     · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha f
   · by_cases f:b∈U
     · exact kb d b a S1 k0 hk' hb.symm hl U (by rw[e1,E1]) (by rw[e2,g6]) f ha
     · have:S.card=U.card+2:=by
        rw[e1,A1 (by simp[h7,ha]),A1 f]
       omega
 · rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc;obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm.2 (b4 _ _ (by simp[h]))
   have ha:a∈U:=by by_contra ha;rw[A1 hf,A1 ha] at hc;omega
   have eS:insert a U=U:=B4 ha;have h3:=hu.min hl hm.2;have h6:=h3.size.1;rw[A1 hf] at h6;rw[eS] at hx;have h0:(insert (a^^^m) U).card+t0=k0+1:=by rw[A1 hf];omega
   obtain⟨p,hp,h4,i,j,li,lj,ui,uj,n⟩:=av a;have vi:=j7 li (λ e=>absurd e h4) hp ui;have vj:=j7 lj (λ e=>absurd e h4) hp uj;simp only[h4,if_false] at vi vj;have mp:p∈insert (a^^^m) U:=by rw[eS] at hp;simp[hp]
   exact n (ax hl h3.2 h0 li lj mp vi vj)
omit X in
lemma an (a b:BV):a8 a b=a8 b a:=by
 unfold a8;simp only[bR,nl];rw[E7 b.g1 a.g0,E7 b.g0 a.g1,E7 b.g1 a.g1,E7 b.g0 a.g0]
 cases Nat.beq (a.g1&&&b.g0) 0<;>cases Nat.beq (a.g0&&&b.g1) 0<;>rfl
omit X in
lemma dr (f:BV):e8 f []=false:=by cases f;rfl
omit X in
lemma q9 (f e:BV)(m:Y BV):e8 f (e :: m)=@Bool.rec (λ_=>J) (e8 f m) true (a8 f e):=by
 cases f;cases e;unfold e8 a8;dsimp only
 cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>rfl
omit X in
lemma lq (f:BV):x7 f []=[]:=by cases f;rfl
omit X in
lemma je (f e:BV)(m:Y BV):x7 f (e :: m)=@Bool.rec (λ_=>Y BV) (x7 f m) (e :: x7 f m) (a8 f e):=by
 cases f;cases e;unfold x7 a8;dsimp only
 cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>rfl
omit X in
lemma gl {f:BV}{m:Y BV}(h:∀ e∈m,a8 f e=false):e8 f m=false:=by
 induction m with
 | nil=>exact dr f
 | cons e m ih=>rw[q9,bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
omit X in
lemma v9 {f:BV}{m:Y BV}(h:e8 f m=true):∃ e∈m,a8 f e=true:=by
 induction m with
 | nil=>rw[dr] at h;simp at h
 | cons e m ih =>
  rw[q9] at h
  cases h1:a8 f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
omit X in
lemma aj : ∀ {m:Y BV},m.Pairwise (λ p q=>a8 p q=false)->u9 m=false
 | [],_=>rfl
 | f :: t,h=>by
  rw[B8] at h;change(@Bool.rec (λ_=>J) (u9 t) true (e8 f t):J)=false;rw[bR,gl h.1,aj h.2];rfl
omit X in
lemma qd (F:W->BV)(f:BV)(t:Y W) : x7 f (t.map F)=(t.filter (λ q=>a8 f (F q))).map F:=by
 induction t with
 | nil=>exact lq f
 | cons x t ih =>
  rw[B6,je,C5]
  cases a8 f (F x)<;>simp[ih]
omit X in
lemma dh {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 1)(e:v.Pairwise (λ a b=>a8 (F a) (F b)=true->col a.s≠col b.s)):u9 (v.map F)=false:=by
 refine aj ?_;rw[D1];refine e.imp_of_mem λ{a b} ha hb h=>?_
 cases hh:a8 (F a) (F b)
 · rfl
 · exfalso;have:=h hh;have:=d a ha;have:=d b hb;omega
omit X in
lemma dj {d g:Y BV->J}{c:ℕ}(h:d []=false)(k:∀ a t,d (a :: t)=false∨d (a :: t)=@Bool.rec (λ_=>J) (d t) true (g (x7 a t)))(hg:∀ {F:W->BV} {col:ℕ->ℕ} {v:Y W},(∀ w∈v,col w.s< c) -> v.Pairwise (λ a b=>a8 (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false){F:W->BV}{col:ℕ->ℕ}:∀ {v:Y W},(∀ w∈v,col w.s< c+1) -> v.Pairwise (λ a b=>a8 (F a) (F b)=true->col a.s≠col b.s) -> d (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact h
 | cons w t ih =>
  intro hc hp;rw[B8] at hp
  rcases k (F w) (t.map F) with h0|h1
  · exact h0
  · rw[B6,h1,bR,qd]
    have f:g ((t.filter (λ q=>a8 (F w) (F q))).map F)=false:=by
     let e:ℕ->ℕ:=λ x=>if col x< col w.s then col x else col x - 1;refine hg (col:=e) ?_ ?_
     · intro u hu;rw[B9] at hu;have h0:=hc w (by simp);have h1:=hc u (by simp[hu.1]);have h2:=hp.1 u hu.1 hu.2;dsimp only[e];split_ifs<;>omega
     · refine(hp.2.sublist E3).imp_of_mem λ{a b} ha hb hab hh=>?_;rw[B9] at ha hb;have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh;dsimp only[e];split_ifs<;>omega
    rw[f,B2];exact ih (λ u hu=>hc u (by simp[hu])) hp.2
omit X in
lemma lk {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 2)(e:v.Pairwise (λ a b=>a8 (F a) (F b)=true->col a.s≠col b.s)):uz (v.map F)=false :=
 dj (c:=1) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>dh h1 h2) d e
omit X in
lemma lm {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 3)(e:v.Pairwise (λ a b=>a8 (F a) (F b)=true->col a.s≠col b.s)):gd (v.map F)=false :=
 dj (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>lk h1 h2) d e
omit X in
lemma k9 {x y:Y BV}{e:BV}:e∈j9 x y ↔ e∈x∨e∈y:=by
 induction x with
 | nil=>simp[j9]
 | cons a x ih=>change e∈a :: j9 x y ↔ _;simp only[A8,ih,or_assoc]
def m6 (F:W->BV)(r:List W)(col:ℕ->ℕ)(c:CmB):Prop := ∃ κ≤ 1,(∀ e∈c.a,∃ w∈r,F w=e∧col w.s=κ) ∧ ∀ e∈c.b,∃ w∈r,F w=e∧col w.s=1 - κ
omit X in
lemma qm {F:W->BV}{r:Y W}{col:ℕ->ℕ}{w:W}(q5:col w.s< 2)(h7:∀ w'∈r,a8 (F w) (F w')=true->col w.s≠col w'.s) : ∀ (cs:Y CmB) (S O:Y BV) (Q:Y CmB), (∀ c∈cs,m6 F r col c)->(∀ c∈Q,m6 F (w :: r) col c) -> (∀ e∈S,∃ u∈w :: r,F u=e∧col u.s=col w.s) -> (∀ e∈O,∃ u∈w :: r,F u=e∧col u.s=1 - col w.s) -> ∃ cs',(∀ c∈cs',m6 F (w :: r) col c)∧∀ k,ch k (F w) cs S O Q=k cs':=by
 intro cs;induction cs with
 | nil =>
  intro S O Q _ hQ hS hO;refine⟨⟨S,O⟩ :: Q,λ c hc=>?_,λ k=>rfl⟩;simp only[A8] at hc
  rcases hc with rfl|hc
  · exact⟨col w.s,by omega,hS,hO⟩
  · exact hQ c hc
 | cons c cs ih =>
  intro S O Q hcs hQ hS hO;obtain⟨κ,hκ,h0,f⟩:=hcs c (by simp);have n:∀ c'∈cs,m6 F r col c':=λ c' hc'=>hcs c' (by simp[hc'])
  have d:∀ k,ch k (F w) (c :: cs) S O Q =
    @Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (ch k (F w) cs S O (c :: Q)) (ch k (F w) cs (j9 c.a S) (j9 c.b O) Q) (e8 (F w) c.b))
     (@Bool.rec (λ_=>J) (ch k (F w) cs (j9 c.b S) (j9 c.a O) Q) false (e8 (F w) c.b))
     (e8 (F w) c.a):=λ_=>rfl
  cases h1:e8 (F w) c.a with
  | true =>
   obtain⟨ea,q1,q3⟩:=v9 h1;obtain⟨ua,q2,rfl,h8⟩:=h0 ea q1;have q4:col w.s≠κ:=by rw[<-h8];exact h7 ua q2 q3
   cases h2:e8 (F w) c.b with
   | true =>
    obtain⟨eb,h4,h6⟩:=v9 h2;obtain⟨ub,h5,rfl,t⟩:=f eb h4;have h9:col w.s≠1 - κ:=by rw[<-t];exact h7 ub h5 h6
    omega
   | false =>
    obtain⟨cs',z,v⟩:=ih (j9 c.b S) (j9 c.a O) Q n hQ
     (λ e he=>by
      rcases k9.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=f e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases k9.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=h0 e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
  | false =>
   cases h2:e8 (F w) c.b with
   | true =>
    obtain⟨eb,h4,h6⟩:=v9 h2;obtain⟨ub,h5,rfl,t⟩:=f eb h4;have h9:col w.s≠1 - κ:=by rw[<-t];exact h7 ub h5 h6
    obtain⟨cs',z,v⟩:=ih (j9 c.a S) (j9 c.b O) Q n hQ
     (λ e he=>by
      rcases k9.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=h0 e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases k9.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=f e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
   | false =>
    have q0:m6 F (w :: r) col c :=
     ⟨κ,hκ,λ e he=>by obtain⟨u,hu,h1',h2'⟩:=h0 e he;exact⟨u,by simp[hu],h1',h2'⟩,
      λ e he=>by obtain⟨u,hu,h1',h2'⟩:=f e he;exact⟨u,by simp[hu],h1',h2'⟩⟩
    obtain⟨cs',z,v⟩:=ih S O (c :: Q) n (λ c' hc'=>by simp at hc';rcases hc' with rfl|hc';exact q0;exact hQ c' hc') hS hO
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
omit X in
lemma em {F:W->BV}{col:ℕ->ℕ}:∀ (v r:Y W) (cs:Y CmB), (∀ w∈v,col w.s< 2)->(∀ c∈cs,m6 F r col c) -> (∀ w∈v,∀ w'∈r,a8 (F w) (F w')=true->col w.s≠col w'.s) -> v.Pairwise (λ a b=>a8 (F b) (F a)=true->col b.s≠col a.s) -> iz (v.map F) cs=true:=by
 intro v;induction v with
 | nil=>intros;rfl
 | cons w v ih =>
  intro r cs hc hcs hvr hpw;rw[B8] at hpw
  obtain⟨f,e,d⟩:=qm (F:=F) (r:=r) (col:=col) (w:=w) (hc w (by simp)) (hvr w (by simp))
   cs [F w] [] [] hcs (by simp) (by simp) (by simp)
  change ch (iz (v.map F)) (F w) cs [F w] [] []=true;rw[d]
  exact ih (w :: r) f (λ u hu=>hc u (by simp[hu])) e
   (λ u hu w' hw'=>by
    simp only[A8] at hw';rcases hw' with rfl|hw'
    · exact hpw.1 u hu
    · exact hvr u (by simp[hu]) w' hw') hpw.2
omit X in
lemma na {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 2)(e:v.Pairwise (λ a b=>a8 (F a) (F b)=true->col a.s≠col b.s)) : iz (v.map F) []=true :=
 em v [] [] d (by simp) (by simp) (e.imp λ h hh=>C3 (h (by rwa[an])))
omit X in
lemma gm {ρ:BV->BV->J}{f:BV}{m:Y BV}(h:∀ e∈m,ρ f e=false):l7 ρ f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>change(@Bool.rec (λ_=>J) (l7 ρ f m) true (ρ f e):J)=false;rw[bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
omit X in
lemma w3 {ρ:BV->BV->J}{f:BV}{m:Y BV}(h:l7 ρ f m=true):∃ e∈m,ρ f e=true:=by
 induction m with
 | nil=>simp[l7] at h
 | cons e m ih =>
  change(@Bool.rec (λ_=>J) (l7 ρ f m) true (ρ f e):J)=true at h
  cases h1:ρ f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
omit X in
lemma ak {ρ:BV->BV->J}:∀ {m:Y BV},m.Pairwise (λ p q=>ρ p q=false)->kd ρ m=false
 | [],_=>rfl
 | f :: t,h=>by
  rw[B8] at h;change(@Bool.rec (λ_=>J) (kd ρ t) true (l7 ρ f t):J)=false;rw[bR,gm h.1,ak h.2];rfl
omit X in
lemma qe {ρ:BV->BV->J}(F:W->BV)(f:BV)(t:Y W) : dl ρ f (t.map F)=(t.filter (λ q=>ρ f (F q))).map F:=by
 induction t with
 | nil=>rfl
 | cons x t ih =>
  change(@Bool.rec (λ_=>Y BV) (dl ρ f (t.map F)) (F x :: dl ρ f (t.map F)) (ρ f (F x)):Y BV)=_;rw[C5]
  cases ρ f (F x)<;>simp[ih]
omit X in
lemma lf {ρ:BV->BV->J}{F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 1)(e:v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s)):kd ρ (v.map F)=false:=by
 refine ak ?_;rw[D1];refine e.imp_of_mem λ{a b} ha hb h=>?_
 cases hh:ρ (F a) (F b)
 · rfl
 · exfalso;have:=h hh;have:=d a ha;have:=d b hb;omega
omit X in
lemma dk {ρ:BV->BV->J}{d g:Y BV->J}{c:ℕ}(h:d []=false)(k:∀ a t,d (a :: t)=false∨d (a :: t)=@Bool.rec (λ_=>J) (d t) true (g (dl ρ a t)))(hg:∀ {F:W->BV} {col:ℕ->ℕ} {v:Y W},(∀ w∈v,col w.s< c) -> v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false){F:W->BV}{col:ℕ->ℕ}:∀ {v:Y W},(∀ w∈v,col w.s< c+1) -> v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s) -> d (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact h
 | cons w t ih =>
  intro hc hp;rw[B8] at hp
  rcases k (F w) (t.map F) with h0|h1
  · exact h0
  · rw[B6,h1,bR,qe]
    have f:g ((t.filter (λ q=>ρ (F w) (F q))).map F)=false:=by
     let e:ℕ->ℕ:=λ x=>if col x< col w.s then col x else col x - 1;refine hg (col:=e) ?_ ?_
     · intro u hu;rw[B9] at hu;have h0:=hc w (by simp);have h1:=hc u (by simp[hu.1]);have h2:=hp.1 u hu.1 hu.2;dsimp only[e];split_ifs<;>omega
     · refine(hp.2.sublist E3).imp_of_mem λ{a b} ha hb hab hh=>?_;rw[B9] at ha hb;have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh;dsimp only[e];split_ifs<;>omega
    rw[f,B2];exact ih (λ u hu=>hc u (by simp[hu])) hp.2
omit X in
lemma ll {ρ:BV->BV->J}{F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 2)(e:v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s)):vc ρ (v.map F)=false :=
 dk (c:=1) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>lf h1 h2) d e
omit X in
lemma ln {ρ:BV->BV->J}{F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 3)(e:v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s)):kh ρ (v.map F)=false :=
 dk (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>ll h1 h2) d e
omit X in
lemma gr {ρ:BV->BV->J}{F:W->BV}{r:Y W}{col:ℕ->ℕ}{w:W}(q5:col w.s< 2)(h7:∀ w'∈r,ρ (F w) (F w')=true->col w.s≠col w'.s) : ∀ (cs:Y CmB) (S O:Y BV) (Q:Y CmB), (∀ c∈cs,m6 F r col c)->(∀ c∈Q,m6 F (w :: r) col c) -> (∀ e∈S,∃ u∈w :: r,F u=e∧col u.s=col w.s) -> (∀ e∈O,∃ u∈w :: r,F u=e∧col u.s=1 - col w.s) -> ∃ cs',(∀ c∈cs',m6 F (w :: r) col c)∧∀ k,y4 ρ k (F w) cs S O Q=k cs':=by
 intro cs;induction cs with
 | nil =>
  intro S O Q _ hQ hS hO;refine⟨⟨S,O⟩ :: Q,λ c hc=>?_,λ k=>rfl⟩;simp only[A8] at hc
  rcases hc with rfl|hc
  · exact⟨col w.s,by omega,hS,hO⟩
  · exact hQ c hc
 | cons c cs ih =>
  intro S O Q hcs hQ hS hO;obtain⟨κ,hκ,h0,f⟩:=hcs c (by simp);have n:∀ c'∈cs,m6 F r col c':=λ c' hc'=>hcs c' (by simp[hc'])
  have d:∀ k,y4 ρ k (F w) (c :: cs) S O Q =
    @Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (y4 ρ k (F w) cs S O (c :: Q)) (y4 ρ k (F w) cs (j9 c.a S) (j9 c.b O) Q) (l7 ρ (F w) c.b))
     (@Bool.rec (λ_=>J) (y4 ρ k (F w) cs (j9 c.b S) (j9 c.a O) Q) false (l7 ρ (F w) c.b))
     (l7 ρ (F w) c.a):=λ_=>rfl
  cases h1:l7 ρ (F w) c.a with
  | true =>
   obtain⟨ea,q1,q3⟩:=w3 h1;obtain⟨ua,q2,rfl,h8⟩:=h0 ea q1;have q4:col w.s≠κ:=by rw[<-h8];exact h7 ua q2 q3
   cases h2:l7 ρ (F w) c.b with
   | true =>
    obtain⟨eb,h4,h6⟩:=w3 h2;obtain⟨ub,h5,rfl,t⟩:=f eb h4;have h9:col w.s≠1 - κ:=by rw[<-t];exact h7 ub h5 h6
    omega
   | false =>
    obtain⟨cs',z,v⟩:=ih (j9 c.b S) (j9 c.a O) Q n hQ
     (λ e he=>by
      rcases k9.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=f e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases k9.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=h0 e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
  | false =>
   cases h2:l7 ρ (F w) c.b with
   | true =>
    obtain⟨eb,h4,h6⟩:=w3 h2;obtain⟨ub,h5,rfl,t⟩:=f eb h4;have h9:col w.s≠1 - κ:=by rw[<-t];exact h7 ub h5 h6
    obtain⟨cs',z,v⟩:=ih (j9 c.a S) (j9 c.b O) Q n hQ
     (λ e he=>by
      rcases k9.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=h0 e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases k9.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=f e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
   | false =>
    have q0:m6 F (w :: r) col c :=
     ⟨κ,hκ,λ e he=>by obtain⟨u,hu,h1',h2'⟩:=h0 e he;exact⟨u,by simp[hu],h1',h2'⟩,
      λ e he=>by obtain⟨u,hu,h1',h2'⟩:=f e he;exact⟨u,by simp[hu],h1',h2'⟩⟩
    obtain⟨cs',z,v⟩:=ih S O (c :: Q) n (λ c' hc'=>by simp at hc';rcases hc' with rfl|hc';exact q0;exact hQ c' hc') hS hO
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
omit X in
lemma en {ρ:BV->BV->J}{F:W->BV}{col:ℕ->ℕ}:∀ (v r:Y W) (cs:Y CmB), (∀ w∈v,col w.s< 2)->(∀ c∈cs,m6 F r col c) -> (∀ w∈v,∀ w'∈r,ρ (F w) (F w')=true->col w.s≠col w'.s) -> v.Pairwise (λ a b=>ρ (F b) (F a)=true->col b.s≠col a.s) -> lh ρ (v.map F) cs=true:=by
 intro v;induction v with
 | nil=>intros;rfl
 | cons w v ih =>
  intro r cs hc hcs hvr hpw;rw[B8] at hpw
  obtain⟨f,e,d⟩:=gr (F:=F) (r:=r) (col:=col) (w:=w) (hc w (by simp)) (hvr w (by simp))
   cs [F w] [] [] hcs (by simp) (by simp) (by simp)
  change y4 ρ (lh ρ (v.map F)) (F w) cs [F w] [] []=true;rw[d]
  exact ih (w :: r) f (λ u hu=>hc u (by simp[hu])) e
   (λ u hu w' hw'=>by
    simp only[A8] at hw';rcases hw' with rfl|hw'
    · exact hpw.1 u hu
    · exact hvr u (by simp[hu]) w' hw') hpw.2
def xn (G:W->BV)(u:W):BV:=if u.s % 2=0 then G u else t6 (G u)
def vl (σ:ℕ->Bool)(n:ℕ):ℕ:=if σ (n / 2)=decide (n % 2=0) then 1 else 0
omit X in
lemma iu {F:W->BV}{r:Y W}{col:ℕ->ℕ}{c:CmB}{u:W}(h:m6 F r col c):m6 F (u :: r) col c:=by obtain⟨κ,hκ,h1,h2⟩:=h;exact⟨κ,hκ,λ e he=>let ⟨w,hw,hh⟩:=h1 e he;⟨w,by simp[hw],hh⟩,λ e he=>let ⟨w,hw,hh⟩:=h2 e he;⟨w,by simp[hw],hh⟩⟩
omit X in
lemma nc {G:W->BV}{σ:ℕ->J}(k:∀ w n,G {w with s:=n}=G w) :
  ∀ (v r:Y W) (cs:Y CmB),(∀ c∈cs,m6 (xn G) r (vl σ) c) ->
  (∀ w∈v,∀ w'∈r,a8 (G w) (xn G w')=true->vl σ (2*w.s)≠vl σ w'.s) ->
  v.Pairwise (λ a b=>(a8 (G b) (G a)=true->σ b.s≠σ a.s)∧(a8 (G b) (t6 (G a))=true->σ b.s=σ a.s)) ->
  ru (v.map G) cs=true:=by
 intro v;induction v with
 | nil=>intros;rfl
 | cons w v ih =>
  intro r cs hcs hvr hpw;rw[B8] at hpw;have e0:xn G {w with s:=2*w.s}=G w:=by simp[xn,k]
  have e1:xn G {w with s:=2*w.s+1}=t6 (G w):=by simp[xn,k,Nat.add_mod]
  have c0:∀ s,vl σ (2*s)=if σ s=true then 1 else 0:=by intro s;simp[vl]
  have c1:∀ s,vl σ (2*s+1)=if σ s=false then 1 else 0:=by
   intro s;have:(2*s+1) / 2=s:=by omega
   simp[vl,this,Nat.add_mod]
  obtain⟨h,f,d⟩:=gr (ρ:=a8) (F:=xn G) (r:={w with s:=2*w.s+1} :: r) (col:=vl σ) (w:={w with s:=2*w.s})
   (by dsimp only;rw[c0];split_ifs<;>omega)
   (λ w' hw' hc=>by
    simp only[A8] at hw'
    rcases hw' with rfl|hw'
    · dsimp only;rw[c0,c1];cases σ w.s<;>simp
    · rw[e0] at hc;exact hvr w (by simp) w' hw' hc)
   cs [G w] [t6 (G w)] [] (λ c hc=>iu (hcs c hc)) (by simp)
   (by simp only[A9];rintro e rfl;exact⟨_,H0 ..,e0,rfl⟩)
   (by simp only[A9];rintro e rfl;exact⟨_,D7 _ (H0 ..),e1,by dsimp only;rw[c0,c1];cases σ w.s<;>simp⟩)
  rw[e0] at d;change y4 a8 (ru (v.map G)) (G w) cs [G w] [t6 (G w)] []=true;rw[d];refine ih _ h f (λ u hu w' hw' hc=>?_) hpw.2;simp only[A8] at hw'
  rcases hw' with rfl|rfl|hw'
  · rw[e0] at hc;have:=(hpw.1 u hu).1 hc;dsimp only;rw[c0,c0];revert this;cases σ u.s<;>cases σ w.s<;>simp
  · rw[e1] at hc;have:=(hpw.1 u hu).2 hc;dsimp only;rw[c0,c1];revert this;cases σ u.s<;>cases σ w.s<;>simp
  · exact hvr u (by simp[hu]) w' hw' hc
def a7 (o:Nat)(w:W):Bool:=!Nat.beq (Nat.land w.sp0 o) 0&&!Nat.beq (Nat.land w.spN o) 0
omit X in
lemma l0 (o:ℕ)(v:Y W):b8 o v=(v.filter (a7 o)).map (g4 o):=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  change @Bool.rec (λ_=>Y BV)
   (@Bool.rec (λ_=>Y BV) (g4 o w :: b8 o v) (b8 o v) (Nat.beq (Nat.land w.spN o) 0))
   (b8 o v) (Nat.beq (Nat.land w.sp0 o) 0)=_
  rw[ih,C5];unfold a7
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0<;>simp[h0,h1]
omit X in
lemma l9 {l:ℕ}{w:W}(h:SpOk l w)(i:ℕ) : w.sp0.testBit i=(l.testBit i&&w.s.testBit i&&!w.s.testBit (NN+i)):=by
 rw[h.es0,b7];simp only[a9,B2]
 cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
omit X in
lemma n6 {l:ℕ}{w:W}(h:SpOk l w)(i:ℕ) : w.spN.testBit i=(l.testBit i&&!w.s.testBit i&&w.s.testBit (NN+i)):=by
 rw[h.esN,h.ep,h.eq];simp only[nl,nx,mt,B7,A3,C9]
 cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
omit X in
lemma d8 {l i:ℕ}{v:Y W}{S:I ℕ}(k:s5 v S){w:W}(n:w∈v)(f:SpOk l w)(h:(Nat.land w.sp0 (d7 true l v)).testBit i=true) : l.testBit i=true∧Uq NN true S w.s i∧w.s.testBit i=true∧w.s.testBit (NN+i)=false:=by
 simp only[nl,A3,l9 f,B3,F5] at h;obtain⟨⟨⟨d,e⟩,hs2⟩,hoi⟩:=h
 have hu:(Nat.land (sp true l w.s) (d7 true l v)).testBit i=true:=by simp only[nl,A3,b7,a9,B1,d,e,hs2,hoi];rfl
 obtain⟨_,uq⟩:=p6 k n hu;exact⟨d,uq,e,hs2⟩
omit X in
lemma d9 {l i:ℕ}{v:Y W}{S:I ℕ}(k:s5 v S){w:W}(n:w∈v)(f:SpOk l w)(h:(Nat.land w.spN (d7 true l v)).testBit i=true) : l.testBit i=true∧Uq NN true S w.s i∧w.s.testBit i=false∧w.s.testBit (NN+i)=true:=by
 simp only[nl,A3,n6 f,B3,F5] at h;obtain⟨⟨⟨d,e⟩,hs2⟩,hoi⟩:=h
 have hu:(Nat.land (sp true l w.s) (d7 true l v)).testBit i=true:=by simp only[nl,A3,b7,a9,B1,d,e,hs2,hoi];rfl
 obtain⟨_,uq⟩:=p6 k n hu;exact⟨d,uq,e,hs2⟩
omit X in
lemma n9 {l o:ℕ}{w:W}(e:SpOk l w):a7 o w=f4 l o w:=by
 have d:Nat.land (Nat.land (sp true l w.s) o) w.s=Nat.land w.sp0 o:=by
  apply A7;intro i;simp only[nl,A3,b7,l9 e,a9,B1]
  cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>cases o.testBit i<;>rfl
 have z:Nat.beq (Nat.land (Nat.land (sp true l w.s) o) w.s) (Nat.land (sp true l w.s) o)=Nat.beq (Nat.land w.spN o) 0:=by
  rw[d];cases h:Nat.beq (Nat.land w.spN o) 0 with
  | true =>
   have h0:w.spN&&&o=0:=A2 h;rw[G6];apply A7;intro i;have b:=congrArg (λ n=>n.testBit i) h0;simp only[A3,F6,n6 e] at b;simp only[nl,A3,l9 e,b7,a9,B1]
   cases f:l.testBit i<;>cases k:w.s.testBit i<;>cases t:w.s.testBit (NN+i)<;>cases v:o.testBit i<;>simp_all
  | false =>
   apply B5.2;intro h1;have h2:=A2 h1
   have h0:w.spN&&&o=0:=by
    apply A7;intro i;have b:=congrArg (λ n=>n.testBit i) h2;simp only[nl,A3,l9 e,b7,a9,B1] at b;simp only[A3,F6,n6 e]
    cases f:l.testBit i<;>cases k:w.s.testBit i<;>cases t:w.s.testBit (NN+i)<;>cases v:o.testBit i<;>simp_all
   rw[show Nat.land w.spN o=0 from h0,F2] at h;simp at h
 unfold a7 f4;dsimp only;rw[bR,bR,z,d]
 cases Nat.beq (Nat.land w.sp0 o) 0<;>cases Nat.beq (Nat.land w.spN o) 0<;>rfl
omit X in
lemma m3 (o:ℕ)(v:Y W):∀ k,a6 o v k=decide (k≤ (v.filter (a7 o)).length):=by
 induction v with
 | nil=>intro k;cases k<;>rfl
 | cons w v ih =>
  intro k
  change(@Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) (a6 o v (Nat.pred k)) true (Nat.beq k 1))
    (a6 o v k) (Nat.beq (Nat.land w.spN o) 0))
   (a6 o v k) (Nat.beq (Nat.land w.sp0 o) 0):J)=_
  rw[C5]
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0
  · have d:a7 o w=true:=by unfold a7;rw[h0,h1];rfl
    simp only[d,ite_true,G4]
    cases k with
    | zero=>change a6 o v 0=_;rw[ih 0];simp
    | succ k' =>
     cases k' with
     | zero=>rfl
     | succ k'' =>
      have e:Nat.beq (k''+2) 1=false:=by rfl
      change @Bool.rec (λ_=>J) (a6 o v (k''+1)) true (Nat.beq (k''+2) 1)=_;rw[e];simp only[ih];simp
  · have d:a7 o w=false:=by unfold a7;rw[h0,h1];rfl
    simp only[d,E8,J8];exact ih k
  · have d:a7 o w=false:=by unfold a7;rw[h0,h1];rfl
    simp only[d,E8,J8];exact ih k
  · have d:a7 o w=false:=by unfold a7;rw[h0,h1];rfl
    simp only[d,E8,J8];exact ih k
omit X in
lemma i9 {l o:ℕ}{v:Y W}(f:∀ w∈v,SpOk l w)(h:a6 o v 2=true):f6 l o v false=true:=by
 rw[m3,F3] at h
 have e:∀ {u:Y W} {seen:J},(∀ w∈u,SpOk l w) ->
   (seen=true∧(u.filter (a7 o)).length ≥ 1∨(u.filter (a7 o)).length ≥ 2) ->
   f6 l o u seen=true:=by
  intro u;induction u with
  | nil=>intro seen _ hs;simp at hs
  | cons w u ih =>
   intro seen hu hs;have hw:=hu w (by simp);have d:∀ x∈u,SpOk l x:=λ x hx=>hu x (by simp[hx]);change(@Bool.rec (λ_=>J) (f6 l o u seen) (@Bool.rec (λ_=>J) (f6 l o u true) true seen) (f4 l o w):J)=true;rw[bR,bR,<-n9 hw];rw[C5] at hs
   cases hb:a7 o w with
   | false =>
    rw[hb] at hs;simp only[E8,J8,B2] at hs⊢
    exact ih d hs
   | true =>
    rw[hb] at hs;simp only[ite_true,B1,G4] at hs⊢
    cases seen with
    | true=>rfl
    | false =>
     simp only[B2];refine ih d (A6 ⟨rfl,?_⟩)
     rcases hs with ⟨hc,_⟩|h2;simp at hc;omega
 exact e f (A5 h)
lemma g3 {k t z:ℕ}{v:Y W}{S:I ℕ}(h:StOk P T l k t z v S){w:W}(n:w∈v)(hb:a7 (d7 true l v) w=true):cy NN m T S w.s:=by
 unfold a7 at hb;simp only[B3,F5] at hb;have d:(Nat.land w.sp0 (d7 true l v))≠0:=λ e=>by rw[e,F2] at hb;simp at hb
 have f:(Nat.land w.spN (d7 true l v))≠0:=λ e=>by rw[e,F2] at hb;simp at hb
 obtain⟨i,hi⟩:=D4 d;obtain⟨j,hj⟩:=D4 f;obtain⟨li,ui,pi,_⟩:=d8 h.rep n (h.spok w n) hi;obtain⟨lj,uj,pj,_⟩:=d9 h.rep n (h.spok w n) hj;exact⟨i,j,(X.lg i li).1,(X.lg j lj).1,ui,uj,pi,pj⟩
lemma d5 {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(f:a∈v)(hb:b∈v){va vb:J}(h:((bif va then Nat.land a.sp0 (d7 true l v) else Nat.land a.spN (d7 true l v))+AA&&&HX) &&& ((bif vb then Nat.land b.sp0 (d7 true l v) else Nat.land b.spN (d7 true l v))+AA&&&HX)≠0) : p7 NN m T S a.s b.s va vb:=by
 obtain⟨k0,e⟩:=D4 h;simp only[A3,B3] at e;rw[uw] at e;obtain⟨s,n,rfl⟩:=p8 e.1.2
 have h0:∀ i,(bif va then Nat.land a.sp0 (d7 true l v) else Nat.land a.spN (d7 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases va with
  | true=>exact(X.lg i (d8 d.rep f (d.spok a f) hi).1).2
  | false=>exact(X.lg i (d9 d.rep f (d.spok a f) hi).1).2
 have h1:∀ i,(bif vb then Nat.land b.sp0 (d7 true l v) else Nat.land b.spN (d7 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases vb with
  | true=>exact(X.lg i (d8 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (d9 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨i1,a1,a2,a3⟩:=b9 k6 h0 n e.1.1;obtain⟨i2,b1,b2,b3⟩:=b9 k6 h1 n e.2.1
 have qa:l.testBit i1=true∧Uq NN true S a.s i1∧a.s.testBit i1=va:=by
  cases va with
  | true=>obtain⟨l1,u1,p1,_⟩:=d8 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=d9 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
 have qb:l.testBit i2=true∧Uq NN true S b.s i2∧b.s.testBit i2=vb:=by
  cases vb with
  | true=>obtain⟨l2,u2,p2,_⟩:=d8 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
  | false=>obtain⟨l2,u2,p2,_⟩:=d9 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
 refine A6 ⟨i1,i2,(X.lg i1 qa.1).1,(X.lg i2 qb.1).1,?_,qa.2.1,qb.2.1,qa.2.2,qb.2.2⟩;intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').1 _ _ ⟨s,n,a1,a2,b1,b2⟩ qa.1 qb.1
lemma d6 {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(f:a∈v)(hb:b∈v){va vb:J}(h:((bif va then Nat.land a.spN (d7 true l v) else Nat.land a.sp0 (d7 true l v))+AA&&&HY) &&& ((bif vb then Nat.land b.spN (d7 true l v) else Nat.land b.sp0 (d7 true l v))+AA&&&HY)≠0) : p7 NN m T S a.s b.s va vb:=by
 obtain⟨k0,e⟩:=D4 h;simp only[A3,B3] at e;rw[ux] at e;obtain⟨s,n,rfl⟩:=p8 e.1.2
 have h0:∀ i,(bif va then Nat.land a.spN (d7 true l v) else Nat.land a.sp0 (d7 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases va with
  | true=>exact(X.lg i (d9 d.rep f (d.spok a f) hi).1).2
  | false=>exact(X.lg i (d8 d.rep f (d.spok a f) hi).1).2
 have h1:∀ i,(bif vb then Nat.land b.spN (d7 true l v) else Nat.land b.sp0 (d7 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases vb with
  | true=>exact(X.lg i (d9 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (d8 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨j1,a1,a2,a3⟩:=b9 k7 h0 n e.1.1;obtain⟨j2,b1,b2,b3⟩:=b9 k7 h1 n e.2.1
 have qa:l.testBit j1=true∧Uq NN true S a.s j1∧a.s.testBit (NN+j1)=va:=by
  cases va with
  | true=>obtain⟨l1,u1,_,p1⟩:=d9 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,_,p1⟩:=d8 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
 have qb:l.testBit j2=true∧Uq NN true S b.s j2∧b.s.testBit (NN+j2)=vb:=by
  cases vb with
  | true=>obtain⟨l2,u2,_,p2⟩:=d9 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
  | false=>obtain⟨l2,u2,_,p2⟩:=d8 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
 refine A5 ⟨j1,j2,(X.lg j1 qa.1).1,(X.lg j2 qb.1).1,?_,qa.2.1,qb.2.1,qa.2.2,qb.2.2⟩;intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').2 _ _ ⟨s,n,a1,a2,b1,b2⟩ qa.1 qb.1
omit X in
lemma f3 {a b c d:ℕ}(h:((a&&&HX)|||(b&&&HY))&&&((c&&&HX)|||(d&&&HY))≠0) : (a&&&HX)&&&(c&&&HX)≠0∨(b&&&HY)&&&(d&&&HY)≠0:=by
 obtain⟨i,hi⟩:=D4 h;have hd:=congrArg (λ n=>n.testBit i) mw;simp only[A3,C8,F6,B3,E2] at hi hd
 rcases hi.1 with hx|hy
 · left;intro e;have h0:=congrArg (λ n=>n.testBit i) e;simp only[A3,F6] at h0;rcases hi.2 with hx2|hy2<;>simp_all
 · right;intro e;have h0:=congrArg (λ n=>n.testBit i) e;simp only[A3,F6] at h0;rcases hi.2 with hx2|hy2<;>simp_all
omit X in
lemma ap {a b:BV}(d:a8 a b=true) : a.g1&&&b.g0≠0∨a.g0&&&b.g1≠0∨(a.g1&&&b.g1≠0∧a.g0&&&b.g0≠0):=by
 have bn:∀ x:ℕ,Nat.beq x 0=false->x≠0:=λ x h e=>by rw[e,F2] at h;simp at h
 unfold a8 at d;simp only[bR,nl] at d
 cases h1:Nat.beq (a.g1&&&b.g0) 0;· exact A6 (bn _ h1)
 cases h2:Nat.beq (a.g0&&&b.g1) 0;· exact A5 (A6 (bn _ h2))
 rw[h1,h2] at d;simp only[B1] at d
 cases h3:Nat.beq (a.g1&&&b.g1) 0
 · rw[h3] at d;simp only[B2] at d
   cases h4:Nat.beq (a.g0&&&b.g0) 0
   · exact A5 (A5 ⟨bn _ h3,bn _ h4⟩)
   · rw[h4] at d;simp at d
 · rw[h3] at d;simp at d
lemma t5 {k t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S){a b:W}(d:a∈v)(hb:b∈v)(f:a8 (g4 (d7 true l v) a) (g4 (d7 true l v) b)=true) : iv NN m T S a.s b.s:=by
 rcases ap f with h|h|⟨h1,h2⟩
 · rcases f3 h with h|h
   · exact A6 (d5 X e d hb (va:=true) (vb:=false) h)
   · exact A6 (d6 X e d hb (va:=true) (vb:=false) h)
 · rcases f3 h with h|h
   · exact A5 (A6 (d5 X e d hb (va:=false) (vb:=true) h))
   · exact A5 (A6 (d6 X e d hb (va:=false) (vb:=true) h))
 · rcases f3 h1 with h1|h1<;>rcases f3 h2 with h2|h2
   · exact A5 (A5 ⟨d5 X e d hb (va:=true) (vb:=true) h1,d5 X e d hb (va:=false) (vb:=false) h2⟩)
   · exact A5 (A5 ⟨d5 X e d hb (va:=true) (vb:=true) h1,d6 X e d hb (va:=false) (vb:=false) h2⟩)
   · exact A5 (A5 ⟨d6 X e d hb (va:=true) (vb:=true) h1,d5 X e d hb (va:=false) (vb:=false) h2⟩)
   · exact A5 (A5 ⟨d6 X e d hb (va:=true) (vb:=true) h1,d6 X e d hb (va:=false) (vb:=false) h2⟩)
lemma bv {k t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S){a b:W}(d:a∈v)(hb:b∈v)(f:a8 (g4 (d7 true l v) a) (t6 (g4 (d7 true l v) b))=true):Cf NN m T S a.s b.s true:=by
 rcases ap f with h|h|⟨h1,h2⟩
 · rcases f3 h with h|h
   · exact A6 (d5 X e d hb (va:=true) (vb:=true) h)
   · exact A6 (d6 X e d hb (va:=true) (vb:=true) h)
 · rcases f3 h with h|h
   · exact A5 (A6 (d5 X e d hb (va:=false) (vb:=false) h))
   · exact A5 (A6 (d6 X e d hb (va:=false) (vb:=false) h))
 · rcases f3 h1 with h1|h1<;>rcases f3 h2 with h2|h2
   · exact A5 (A5 ⟨d5 X e d hb (va:=true) (vb:=false) h1,d5 X e d hb (va:=false) (vb:=true) h2⟩)
   · exact A5 (A5 ⟨d5 X e d hb (va:=true) (vb:=false) h1,d6 X e d hb (va:=false) (vb:=true) h2⟩)
   · exact A5 (A5 ⟨d6 X e d hb (va:=true) (vb:=false) h1,d5 X e d hb (va:=false) (vb:=true) h2⟩)
   · exact A5 (A5 ⟨d6 X e d hb (va:=true) (vb:=false) h1,d6 X e d hb (va:=false) (vb:=true) h2⟩)
lemma kg {k k' t z:ℕ}{v:Y W}{S:I ℕ}(n:StOk P T l k t z v S)(hm:Min R m T k' t S)(ht:0< t) : ∃ f:ℕ->ℕ,(∀ w∈v.filter (a7 (d7 true l v)),f w.s< k'+1 - t - S.card) ∧ ∀ a∈v.filter (a7 (d7 true l v)),∀ b∈v.filter (a7 (d7 true l v)),a.s≠b.s -> rv (g4 (d7 true l v) a) (g4 (d7 true l v) b)=true->f a.s≠f b.s:=by
 obtain⟨f,σ,h⟩:=jb (N:=NN) hm.1 hm.2 ht
 have hb:∀ {w},w∈v.filter (a7 (d7 true l v))->w∈v∧w.s∈S∧cy NN m T S w.s:=λ hw =>
  ⟨E5 hw,n.rep.mem.2 ⟨_,E5 hw,rfl⟩,g3 X n (E5 hw) (B9.1 hw).2⟩
 refine⟨f,λ w hw=>(h _ (hb hw).2.1 (hb hw).2.2).1,λ a ha b hb' hab hc hf=>?_⟩;obtain⟨d,h0,ba⟩:=hb ha;obtain⟨e,h1,bb⟩:=hb hb';simp only[rv,B3] at hc;have q:=(h _ h0 ba).2 _ h1 hab bb hf;have h2:=(q true (bv X n d e hc.2)).1;rw[(q false (t5 X n d e hc.1)).1] at h2;simp at h2
lemma dq {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(e:a∈v)(hb:b∈v){pa pb:J}(hh:bx ((bif pa then Nat.land a.sp0 (d7 true l v) else Nat.land a.spN (d7 true l v))+AA) ((bif pb then Nat.land b.sp0 (d7 true l v) else Nat.land b.spN (d7 true l v))+AA)=true) : Ht NN m T true S a.s b.s:=by
 obtain⟨⟨s,f,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=x9 hh
 have h:∀ i,(bif pa then Nat.land a.sp0 (d7 true l v) else Nat.land a.spN (d7 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases pa with
  | true=>exact(X.lg i (d8 d.rep e (d.spok a e) hi).1).2
  | false=>exact(X.lg i (d9 d.rep e (d.spok a e) hi).1).2
 have n:∀ i,(bif pb then Nat.land b.sp0 (d7 true l v) else Nat.land b.spN (d7 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases pb with
  | true=>exact(X.lg i (d8 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (d9 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨i1,a1,a2,a3⟩:=b9 k6 h f x1;obtain⟨i2,b1,b2,b3⟩:=b9 k6 n f x2;obtain⟨j1,c1,c2,c3⟩:=b9 k7 h hs2 y1;obtain⟨j2,d1,d2,d3⟩:=b9 k7 n hs2 y2
 have qa:∀ {i},(bif pa then Nat.land a.sp0 (d7 true l v) else Nat.land a.spN (d7 true l v)).testBit i=true ->
   l.testBit i=true∧Uq NN true S a.s i∧a.s.testBit i=pa:=by
  intro i hi;cases pa with
  | true=>obtain⟨l1,u1,p1,_⟩:=d8 d.rep e (d.spok a e) hi;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=d9 d.rep e (d.spok a e) hi;exact⟨l1,u1,p1⟩
 have qb:∀ {i},(bif pb then Nat.land b.sp0 (d7 true l v) else Nat.land b.spN (d7 true l v)).testBit i=true ->
   l.testBit i=true∧Uq NN true S b.s i∧b.s.testBit i=pb:=by
  intro i hi;cases pb with
  | true=>obtain⟨l1,u1,p1,_⟩:=d8 d.rep hb (d.spok b hb) hi;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=d9 d.rep hb (d.spok b hb) hi;exact⟨l1,u1,p1⟩
 obtain⟨l1,u1,p1⟩:=qa a3;obtain⟨l2,u2,p2⟩:=qb b3;obtain⟨l3,u3,p3⟩:=qa c3;obtain⟨l4,u4,p4⟩:=qb d3;refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').1 _ _ ⟨s,f,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
omit X in
lemma y0 {f:ℕ}{m:Y ℕ}(h:∀ e∈m,bx f e=false) : c6 (f8 f) (m.map f8)=false :=
 hitsHF_false' λ e he=>by obtain⟨e',he',rfl⟩:=D3.1 he;rw[hitHF_mkHF'];exact h e' he'
omit X in
lemma t7 {l o:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : a6 o v 1=j8 l o v:=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  have hw:=e w (by simp);have d:∀ u∈v,SpOk l u:=λ u hu=>e u (by simp[hu]);have hb:a7 o w=f4 l o w:=n9 hw;rw[m3,C5];change _=(@Bool.rec (λ_=>J) (j8 l o v) true (f4 l o w):J);rw[bR,<-hb]
  cases f:a7 o w
  · simp only[B2,E8,J8];rw[<-ih d,m3]
  · simp only[B1,ite_true,G4,F3];omega
omit X in
lemma ay {o:ℕ}{v:Y W}{m:Y ℕ}(h:v.Pairwise (λ a b => ∀ pa pb:J,bx ((bif pa then Nat.land a.sp0 o else Nat.land a.spN o)+AA) ((bif pb then Nat.land b.sp0 o else Nat.land b.spN o)+AA)=false))(t:∀ f∈m,∀ w∈v,∀ p:J,bx ((bif p then Nat.land w.sp0 o else Nat.land w.spN o)+AA) f=false) : n5 o v (m.map f8)=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[B8] at h
  change(@Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (n5 o v (f8 (Nat.add (Nat.land w.spN o) AA) :: f8 (Nat.add (Nat.land w.sp0 o) AA) :: m.map f8)) true (c6 (f8 (Nat.add (Nat.land w.spN o) AA)) (m.map f8)))
     (n5 o v (f8 (Nat.add (Nat.land w.sp0 o) AA) :: m.map f8)) (Nat.beq (Nat.land w.spN o) 0))
    true (c6 (f8 (Nat.add (Nat.land w.sp0 o) AA)) (m.map f8)))
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) (n5 o v (f8 (Nat.add (Nat.land w.spN o) AA) :: m.map f8)) true (c6 (f8 (Nat.add (Nat.land w.spN o) AA)) (m.map f8)))
    (n5 o v (m.map f8)) (Nat.beq (Nat.land w.spN o) 0))
   (Nat.beq (Nat.land w.sp0 o) 0):J)=false
  have k:c6 (f8 (Nat.add (Nat.land w.sp0 o) AA)) (m.map f8)=false :=y0 λ f hf=>t f hf w (by simp) true
  have n:c6 (f8 (Nat.add (Nat.land w.spN o) AA)) (m.map f8)=false :=y0 λ f hf=>t f hf w (by simp) false
  have d:∀ (p0:J) (m':Y ℕ),
    (∀ f∈m',∀ u∈v,∀ p:J,bx ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false) ->
    ∀ f∈((bif p0 then Nat.land w.sp0 o else Nat.land w.spN o)+AA) :: m',
    ∀ u∈v,∀ p:J,bx ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false:=by
   intro p0 m' hm' f hf u hu p;simp only[A8] at hf
   rcases hf with rfl|hf
   · rw[bz];exact h.1 u hu p0 p
   · exact hm' f hf u hu p
  have e:∀ f∈m,∀ u∈v,∀ p:J,bx ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false :=λ f hf u hu p=>t f hf u (by simp[hu]) p
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0
  · simp only[k,n];exact ih h.2 (d false _ (d true m e))
  · simp only[k];exact ih h.2 (d true m e)
  · simp only[n];exact ih h.2 (d false m e)
  · exact ih h.2 e
omit X in
lemma ga (o:ℕ)(v:Y W)(F:ℕ->J)(w:W)(u:Y W)(d:Y BV) : f7 o v F (w :: u) d = @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (@List.rec _ (λ_=>J) (f7 o v F u [g4 o w]) (λ_ _ _=>@Bool.rec (λ_=>J) (f7 o v F u (g4 o w :: d)) false (e8 (g4 o w) d)) d) (f7 o v F u d) (Nat.beq (Nat.land w.spN o) 0)) (f7 o v F u d) (Nat.beq (Nat.land w.sp0 o) 0):=rfl
omit X in
lemma s8 (o:ℕ)(v:Y W)(F:ℕ->J):∀ (u:Y W) (bs:Y BV), u9 ((u.filter (a7 o)).map (g4 o))=false -> (∀ b∈(u.filter (a7 o)).map (g4 o),e8 b bs=false) -> f7 o v F u bs=@List.rec _ (λ_=>J) (k4 o v F) (λ_ t1 _=>@List.rec _ (λ_=>J) (@Bool.rec (λ_=>J) (F 0) false (n5 o v [])) (λ_ _ _=>@Bool.rec (λ_=>J) (F 1) false (n5 o v [])) t1) (((u.filter (a7 o)).map (g4 o)).reverse++bs):=by
 have t:∀ (g:Y BV->J) (b:BV) (bs:Y BV),e8 b bs=false ->
   @List.rec _ (λ_=>J) (g [b])
    (λ_ _ _=>@Bool.rec (λ_=>J) (g (b :: bs)) false (e8 b bs)) bs=g (b :: bs):=by
  intro g b bs h;cases bs with|nil=>rfl|cons _ _=>dsimp only;rw[h]
 intro u;induction u with
 | nil=>intro bs _ _;rfl
 | cons w u ih =>
  intro bs h1 h2;rw[ga];rw[C5] at h1 h2⊢
  cases z:Nat.beq (Nat.land w.sp0 o) 0 with
  | true =>
   have f:a7 o w=false:=by unfold a7;rw[z];rfl
   simp only[f,E8,J8] at h1 h2⊢
   exact ih bs h1 h2
  | false =>
   cases h0:Nat.beq (Nat.land w.spN o) 0 with
   | true =>
    have f:a7 o w=false:=by unfold a7;rw[z,h0];rfl
    simp only[f,E8,J8] at h1 h2⊢
    exact ih bs h1 h2
   | false =>
    have f:a7 o w=true:=by unfold a7;rw[z,h0];rfl
    simp only[f,ite_true,B6,List.reverse_cons,H3,List.singleton_append] at h1 h2⊢
    change @Bool.rec (λ_=>J) (u9 ((u.filter (a7 o)).map (g4 o))) true (e8 (g4 o w) ((u.filter (a7 o)).map (g4 o)))=false at h1;rw[bR] at h1
    have n:e8 (g4 o w) ((u.filter (a7 o)).map (g4 o))=false:=by cases hh:e8 (g4 o w) ((u.filter (a7 o)).map (g4 o))<;>simp_all
    have k:u9 ((u.filter (a7 o)).map (g4 o))=false:=by rw[n] at h1;exact h1
    have h3:e8 (g4 o w) bs=false:=h2 (g4 o w) (by simp)
    have d:∀ b∈(u.filter (a7 o)).map (g4 o),e8 b (g4 o w :: bs)=false:=by
     intro b hb;rw[q9,bR,h2 b (by simp[hb])]
     have h5:a8 b (g4 o w)=false:=by
      by_contra hc;rw[D2] at hc;have h4:a8 (g4 o w) b=true:=by rwa[an]
      have:e8 (g4 o w) ((u.filter (a7 o)).map (g4 o))=true:=by
       clear n k h3 h1 h2;generalize (u.filter (a7 o)).map (g4 o)=ms at hb⊢
       induction ms with
       | nil=>simp at hb
       | cons e m ihm =>
        rw[q9,bR];simp only[A8] at hb
        rcases hb with rfl|hb
        · rw[h4];rfl
        · rw[ihm hb];cases a8 (g4 o w) e<;>rfl
      rw[this] at n;simp at n
     rw[h5];rfl
    rw[t (f7 o v F u) (g4 o w) bs h3];exact ih (g4 o w :: bs) k d
omit X in
lemma ut {i:ℕ}:∀ (xs:Y ℕ) (a b:ℕ),(mu xs a b).testBit i=false -> b.testBit i=false∧(∀ x∈xs,¬(a.testBit i=true∧x.testBit i=true)) ∧ xs.Pairwise (λ x y=>¬(x.testBit i=true∧y.testBit i=true)):=by
 intro xs;induction xs with
 | nil=>intro a b h;exact⟨h,by simp,by simp⟩
 | cons x xs ih =>
  intro a b h;change(mu xs (Nat.lor a x) (Nat.lor b (Nat.land a x))).testBit i=false at h;obtain⟨hb,ha,hp⟩:=ih _ _ h;simp only[no,nl,C8,A3,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at hb;refine⟨hb.1,λ y hy ⟨h1,h2⟩=>?_,B8.2 ⟨λ y hy ⟨h1,h2⟩=>ha y hy ⟨by simp[no,h1],h2⟩,hp⟩⟩;simp only[A8] at hy
  rcases hy with rfl|hy
  · rcases hb.2 with h3|h3<;>simp_all
  · exact ha y hy ⟨by simp[no,h1],h2⟩
omit X in
lemma nj {i:ℕ}:∀ xs:Y ℕ,(ni xs).testBit i=true ↔ ∃ x∈xs,x.testBit i=true:=by
 intro xs;induction xs with
 | nil=>simp[ni]
 | cons x xs ih=>change(Nat.lor x (ni xs)).testBit i=true ↔ _;simp[no,ih]
omit X in
def PP (π:ℕ->Bool)(w:W):Prop:=SpOk l w∧(∀ i,w.c.testBit i=true->(w.sp0|||w.spN).testBit i=true) ∧ ∀ i,l.testBit i=true->e5 NN (π w.s) w.s i=true->w.c.testBit i=true
omit X in
lemma PP.lb {π:ℕ->J}{w:W}(h:PP (l:=l) π w){i:ℕ}(hi:w.c.testBit i=true):l.testBit i=true:=by have:=h.2.1 i hi;simp only[C8,l9 h.1,n6 h.1] at this;revert this;cases l.testBit i<;>simp
lemma uqA {π:ℕ->J}{S:I ℕ}{u:Y W}(t:s5 u S)(f:∀ w∈u,PP (l:=l) π w)
  (hcov:∀ i,Lg NN m T i->∃ w∈S,e5 NN (π w) w i=true) {w:W} (hw:w∈u) {i:ℕ}
  (h:(Nat.land w.c (Nat.xor l (mu (u.map W.c) 0 0))).testBit i=true):l.testBit i=true∧ai NN π S w.s i:=by
 simp only[nl,nx,A3,B7,B3] at h;have hl:=(f w hw).lb h.1;have n:(mu (u.map W.c) 0 0).testBit i=false:=by simpa[hl] using h.2
 have k:=D1.1 (ut _ 0 0 n).2.2
 haveI:Std.Symm (λ x y:W=>¬(x.c.testBit i=true∧y.c.testBit i=true)):=⟨λ_ _ h h'=>h ⟨h'.2,h'.1⟩⟩
 have d:∀ {a},a∈u->a.s≠w.s->a.c.testBit i=true->False :=λ ha hab h1=>k.forall ha hw (λ e=>hab (congrArg W.s e)) ⟨h1,h.1⟩
 obtain⟨c,hc,hs⟩:=hcov i (X.lg i hl).1;obtain⟨w',hw',rfl⟩:=t.mem.1 hc;have e:w'.s=w.s:=by by_contra hne;exact d hw' hne ((f w' hw').2.2 i hl hs)
 refine⟨hl,by rw[<-e];exact hs,λ c' hc' hne=>?_⟩;obtain⟨w'',hw'',rfl⟩:=t.mem.1 hc';by_contra h3;rw[D2] at h3;exact d hw'' hne ((f w'' hw'').2.2 i hl h3)
omit X in
lemma ac {π:ℕ->J}{S:I ℕ}{w:W}{o:ℕ}(d:SpOk l w)(q:∀ i,(Nat.land w.c o).testBit i=true->ai NN π S w.s i){b:J}(h:Nat.beq (Nat.land (Nat.land w.c o) (bif b then w.sp0 else w.spN)) 0=false):π w.s=b:=by
 obtain⟨i,hi⟩:=D4 (Nat.ne_of_beq_eq_false h);simp only[nl,A3,B3] at hi;have h1:=m4 (q i (by simp[nl,A3,hi.1.1,hi.1.2])).1;have h2:=hi.2
 cases b<;>simp only[B1,B2,l9 d,n6 d,B3] at h2<;>simp_all
lemma xc {π:ℕ->J}{S:I ℕ}{u:Y W}(k:s5 u S)(f:∀ w∈u,PP (l:=l) π w)
  (hcov:∀ i,Lg NN m T i->∃ w∈S,e5 NN (π w) w i=true):∀ u0:Y W,(∀ w∈u0,w∈u) ->
  ∃ u',r0S (Nat.xor l (mu (u.map W.c) 0 0)) u0=some u'∧u'.map W.s=u0.map W.s∧∀ w∈u',PP (l:=l) π w:=by
 intro u0;induction u0 with
 | nil=>intro _;exact⟨[],rfl,rfl,by simp⟩
 | cons w u0 ih =>
  intro hsub;obtain⟨u',h1,h2,h3⟩:=ih λ x hx=>hsub x (by simp[hx]);have hw:=hsub w (by simp);have d:=f w hw;have q:=λ i hi=>(uqA X k f hcov hw (i:=i) hi).2;simp only[r0S] at h1⊢;rw[h1];dsimp only
  have sp:∀ x,PP (l:=l) π {w with c:=x} ↔ (∀ i,x.testBit i=true->(w.sp0|||w.spN).testBit i=true) ∧
    ∀ i,l.testBit i=true->e5 NN (π w.s) w.s i=true->x.testBit i=true :=
   λ x=>⟨λ h=>h.2,λ h=>⟨by cases d.1;constructor<;>assumption,h⟩⟩
  have fx:∀ b:J,π w.s=b->PP (l:=l) π {w with c:=bif b then w.sp0 else w.spN}:=by
   intro b hb;rw[sp];refine⟨λ i hi=>by cases b<;>simp_all[C8],λ i hl hs=>?_⟩
   rw[hb] at hs;revert hs
   cases b<;>simp[e5,l9 d.1,n6 d.1,hl]
  cases h0:Nat.beq (Nat.land (Nat.land w.c (Nat.xor l (mu (u.map W.c) 0 0))) w.sp0) 0 <;>
   cases e:Nat.beq (Nat.land (Nat.land w.c (Nat.xor l (mu (u.map W.c) 0 0))) w.spN) 0
  · have:=(ac d.1 q (b:=true) h0).symm.trans (ac d.1 q (b:=false) e);simp at this
  · exact⟨_,rfl,by simp[h2],by simpa using ⟨fx true (ac d.1 q (b:=true) h0),h3⟩⟩
  · exact⟨_,rfl,by simp[h2],by simpa using ⟨fx false (ac d.1 q (b:=false) e),h3⟩⟩
  · exact⟨_,rfl,by simp[h2],by simpa using ⟨d,h3⟩⟩
lemma kn {k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){n u2:ℕ}(e:∀ i,n.testBit i=true->l.testBit i=true)(f:∀ i,u2.testBit i=true->l.testBit i=true)(hh:bx (n+AA) (u2+AA)=true) : ∃ i1 i2 j1 j2,n.testBit i1=true∧u2.testBit i2=true∧n.testBit j1=true∧u2.testBit j2=true ∧ (∀ w∈S,w.testBit i1=w.testBit i2)∧∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):=by
 have hu:∀ {u:ℕ},(∀ i,u.testBit i=true->l.testBit i=true)->∀ i,u.testBit i=true->AA.testBit i=true :=λ h i hi=>(X.lg i (h i hi)).2
 obtain⟨⟨s,d,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=x9 hh;obtain⟨i1,a1,a2,a3⟩:=b9 k6 (hu e) d x1;obtain⟨i2,b1,b2,b3⟩:=b9 k6 (hu f) d x2;obtain⟨j1,c1,c2,c3⟩:=b9 k7 (hu e) hs2 y1;obtain⟨j2,d1,d2,d3⟩:=b9 k7 (hu f) hs2 y2;refine⟨i1,i2,j1,j2,a3,b3,c3,d3,λ w hw=>?_,λ w hw=>?_⟩<;>obtain⟨w',hw',rfl⟩:=hs.rep.mem.1 hw
 · exact(hs.good w' hw').1 _ _ ⟨s,d,a1,a2,b1,b2⟩ (e _ a3) (f _ b3)
 · exact(hs.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ (e _ c3) (f _ d3)
omit X in
lemma ik {o:ℕ}{v:Y W}{m:Y ℕ}(d:v.Pairwise (λ a b=>bx ((b.c&&&o)+AA) ((a.c&&&o)+AA)=false))(e:∀ f∈m,∀ w∈v,bx f ((w.c&&&o)+AA)=false):ij o v m=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[B8] at d
  change @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (ij o v (Nat.add (Nat.land w.c o) AA :: m)) true
   (tv (Nat.add (Nat.land w.c o) AA) m)) (ij o v m) (Nat.beq (Nat.land w.c o) 0)=false
  cases Nat.beq (Nat.land w.c o) 0
  · rw[ji (λ f hf=>by rw[bz];exact e f hf w (by simp))]
    exact ih d.2 (λ f hf u hu=>by
     simp only[A8] at hf
     rcases hf with rfl|hf
     · rw[bz];exact d.1 u hu
     · exact e f hf u (by simp[hu]))
  · exact ih d.2 (λ f hf u hu=>e f hf u (by simp[hu]))
omit X in
lemma ya {f:W->J}:∀ {u:Y W},(∀ w∈u,f w=false) -> @List.rec _ (λ_=>J) false (λ w _ ih=>@Bool.rec (λ_=>J) ih true (f w)) u=false
 | [],_=>rfl
 | w :: u,h=>by
  change @Bool.rec (λ_=>J) _ true (f w)=false;rw[h w (by simp)];exact ya (λ x hx=>h x (by simp[hx]))
omit X in
lemma ck {o i:ℕ}:∀ {u:Y W},(jl o u).testBit i=true -> ∃ w∈u,Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0=false∧(Nat.land w.c o).testBit i=true
 | [],h=>by simp[jl] at h
 | w :: u,h=>by
  change(@Bool.rec (λ_=>Nat) (Nat.lor (Nat.land w.c o) (jl o u)) (jl o u)
   (Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0)).testBit i=true at h
  cases hb:Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0<;>rw[hb] at h
  · simp only[no,C8,E2] at h
    rcases h with h|h
    · exact⟨w,by simp,hb,h⟩
    · obtain⟨x,hx,h'⟩:=ck h;exact⟨x,by simp[hx],h'⟩
  · obtain⟨x,hx,h'⟩:=ck h;exact⟨x,by simp[hx],h'⟩
lemma ab8 {t k k' z:ℕ}{v:Y W}{S:I ℕ}(f:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k)(hn:v.length+t=k+1)(q6:pos' t=true):r0G l t 4 (jj v)=false:=by
 have q5:=hm.size;have h6:=f.rep.card;obtain⟨π,d,e,-,q0⟩:=af (N:=NN) hm.1 hm.2 (by have:=hm.1.pos;omega)
 have h5:∀ u:Y W,s5 u S->(∀ w∈u,PP (l:=l) π w)->∀ last (kk:Y W->J),
   (∀ u',s5 u' S->(∀ w∈u',PP (l:=l) π w)->kk u'=false)->r0F l t u last kk=false:=by
  intro u hr hp last kk hkk;have q:=λ{w} (hw:w∈u) {i} (hi:_)=>uqA X hr hp d hw (i:=i) hi
  have hc:Nat.beq (ni (u.map W.c)) l=true:=by
   rw[G6];apply A7;intro i;rw[Bool.eq_iff_iff,nj];refine⟨λ⟨x,hx,h⟩=>?_,λ h=>?_⟩
   · obtain⟨w,hw,rfl⟩:=D3.1 hx;exact(hp w hw).lb h
   · obtain⟨c,hc,f⟩:=d i (X.lg i h).1;obtain⟨w,hw,rfl⟩:=hr.mem.1 hc;exact⟨w.c,C4 hw,(hp w hw).2.2 i h f⟩
  obtain⟨u',h1,h2,h3⟩:=xc X hr hp d u (λ_ h=>h);have h8:s5 u' S:=by unfold s5;rw[h2];exact hr
  have h7:=D1.1 hr.1
  have hR:ij (Nat.xor l (mu (u.map W.c) 0 0)) u []=false:=by
   refine ik (h7.imp_of_mem λ{a b} ha hb hab=>?_) (by simp);by_contra hh;rw[D2] at hh;obtain⟨i1,i2,j1,j2,e1,e2,e3,e4,r1,r2⟩:=kn X f (λ i h=>(q hb h).1) (λ i h=>(q ha h).1) hh
   exact e (X.lg _ (q hb e1).1).1 (X.lg _ (q ha e2).1).1 (X.lg _ (q hb e3).1).1 (X.lg _ (q ha e4).1).1
    (hr.mem.2 ⟨b,hb,rfl⟩) (hr.mem.2 ⟨a,ha,rfl⟩) (C3 hab) r1 r2 (q hb e1).2 (q ha e2).2 (q hb e3).2 (q ha e4).2
  have hN:Nat.beq t 1=true->wz (Nat.xor l (mu (u.map W.c) 0 0)) u=false:=by
   intro h1t;unfold wz;dsimp only
   cases q4:Nat.beq (jl (Nat.xor l (mu (u.map W.c) 0 0)) u) 0
   · refine ya (λ w hw=>?_);by_contra hcon;rw[D2,B3,F5] at hcon
     have hb:∀ {i},(jl (Nat.xor l (mu (u.map W.c) 0 0)) u).testBit i=true->∃ x∈u,π x.s=false∧(l.testBit i=true∧ai NN π S x.s i):=by intro i h;obtain⟨x,hx,hn,hi⟩:=ck h;exact⟨x,hx,ac (hp x hx).1 (λ j hj=>(q hx hj).2) (b:=false) hn,q hx hi⟩
     obtain⟨i1,i2,j1,j2,e1,e2,e3,e4,r1,r2⟩:=kn X f (λ i h=>let ⟨_,_,_,h'⟩:=hb h;h'.1) (λ i h=>(q hw h).1) hcon.2;obtain⟨x1,q2,p1,l1,u1⟩:=hb e1;obtain⟨x2,q3,p2,l2,u2⟩:=hb e3
     exact q0 (A2 h1t) (X.lg _ (q hw e2).1).1 (X.lg _ l1).1 (X.lg _ (q hw e4).1).1 (X.lg _ l2).1 (hr.mem.2 ⟨w,hw,rfl⟩)
      (hr.mem.2 ⟨x1,q2,rfl⟩) (hr.mem.2 ⟨x2,q3,rfl⟩) (ac (hp w hw).1 (λ j hj=>(q hw hj).2) (b:=true) hcon.1) p1 p2
      (λ x hx=>(r1 x hx).symm) (λ x hx=>(r2 x hx).symm) (q hw e2).2 u1 (q hw e4).2 u2
   · rfl
  unfold r0F;dsimp only;rw[hc,h1];dsimp only;rw[hkk u' h8 h3,hR]
  cases h:Nat.beq t 1
  · cases (last||Nat.beq (mj u') (mj u))<;>rfl
  · rw[hN h];cases (last||Nat.beq (mj u') (mj u))<;>rfl
 have h4:∀ w∈jj v,PP (l:=l) π w:=by
  intro w hw;obtain⟨w0,q1,rfl⟩:=D3.1 hw;have h0:=f.spok w0 q1;refine⟨by cases h0;constructor<;>assumption,λ i h=>h,λ i hl hsp=>?_⟩
  have:=c9 hsp;dsimp only at this⊢
  simp only[a9,B1] at this;rw[no,C8,l9 h0,n6 h0,hl];revert this
  cases w0.s.testBit i<;>cases w0.s.testBit (NN+i)<;>simp
 have h9:s5 (jj v) S:=by unfold s5 jj;rw[List.map_map];exact f.rep
 have kG:∀ n u,s5 u S->(∀ w∈u,PP (l:=l) π w)->r0G l t n u=false:=by
  intro n;induction n with
  | zero=>intro u hr hp;exact h5 u hr hp true _ (λ_ _ _=>rfl)
  | succ n ih=>intro u hr hp;exact h5 u hr hp false _ ih
 exact kG 4 _ h9 h4
lemma m5 {k k' t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k) : ∃ y,(∀ F:ℕ->ℕ->ℕ->J,fw t l (k+1 - t) v.length v F=F (d7 (pos' t) l v) (f9 (pos' t) v) y)∧(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):=by
 have hsz:=hm.size;have hcard:=hs.rep.card;let d:=pos' t;let o:=d7 d l v;let v':=v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0));let F0:W->HF:=λ w=>f8 (ar d l o w);have n:v'.Sublist v:=E3
 have c2:∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k'+1∧(∀ a∈S,f a≤ x) ∧
   v'.Pairwise (λ a b=>c8 (F0 a) (F0 b)=true->f a.s≠f b.s):=by
  obtain⟨x,f,q1,q2,q3⟩:=gc (N:=NN) (e:=d) hm.1 hm.2 (by
   rcases G9 t with h|h;exact A5 h;exact A6 (by simp[d,pos',h]))
  have u1:v.Pairwise (λ a b=>a.s≠b.s):=D1.1 hs.rep.1;refine⟨x,f,q1,q2,(u1.sublist n).imp_of_mem λ{a b} ha hb hab hh=>?_⟩;rw[hitHF_mkHF'] at hh;exact q3 a.s (hs.rep.mem.2 ⟨a,n.subset ha,rfl⟩) b.s (hs.rep.mem.2 ⟨b,n.subset hb,rfl⟩) hab (qk X hs (n.subset ha) (n.subset hb) hh)
 let o1:=d7 true l v;let vb:=v.filter (a7 o1);let FB:W->BV:=g4 o1;have h0:vb.Sublist v:=E3
 have v1:∀ {x:J},(d&&x)=true->0< t∧o=o1:=by
  intro x hx;have h7:d=true:=by simp only[B3] at hx;exact hx.1
  exact⟨by revert h7;dsimp only[d,pos'];simp,by dsimp only[o,o1];rw[h7]⟩
 have a4:t=1->∃ (x:ℕ) (f:ℕ->ℕ),S.card+x=k'∧(∀ w∈vb,f w.s< x) ∧
   vb.Pairwise (λ a b=>a8 (FB a) (FB b)=true->f a.s≠f b.s):=by
  rintro rfl;obtain⟨x,f,q1,q2,q3⟩:=vp (N:=NN) hm.1 hm.2;have u1:v.Pairwise (λ a b=>a.s≠b.s):=D1.1 hs.rep.1;refine⟨x,f,q1,λ w hw=>?_,(u1.sublist h0).imp_of_mem λ{a b} ha hb hab hc=>?_⟩
  · have hwv:=h0.subset hw;have hwb:a7 o1 w=true:=(B9.1 hw).2;exact q2 w.s (hs.rep.mem.2 ⟨w,hwv,rfl⟩) (g3 X hs hwv hwb)
  · have q5:=h0.subset ha;have q6:=h0.subset hb
    exact q3 a.s (hs.rep.mem.2 ⟨a,q5,rfl⟩) b.s (hs.rep.mem.2 ⟨b,q6,rfl⟩) hab
     (g3 X hs q5 (B9.1 ha).2) (g3 X hs q6 (B9.1 hb).2)
     (t5 X hs q5 q6 hc)
 have c0:=e9 X hs hm hk;simp only[f5,bR,et hs.spok] at c0;have y1:Nat.ble v.length (k+1 - t)=true:=by cases h:Nat.ble v.length (k+1 - t)<;>simp_all
 have y2:Nat.beq (cov (pos' t) l v) l=true:=by rw[y1] at c0;simpa using c0
 have e:∀ F:ℕ->J,mm t l d (k+1 - t) v.length o v F =
   bif Nat.beq v.length (k+1 - t) then (bif pos' t then (bif (a6 o v 1||r0G l t 4 (jj v)) then false else F 0) else (bif w9 (pos' t) o v [] then false else F 0)) else
   (bif Nat.beq (v.length+1) (k+1 - t) then
    (bif Nat.beq t 1 then f7 o v F v [] else (bif (d&&a6 o v 1) then (bif n5 o v [] then false else V4C o v (y6 d o v F)) else y6 d o v F)) else
   (bif Nat.beq (v.length+2) (k+1 - t) then
    (bif Nat.ble 3 v.length then
     (bif (bif Nat.beq t 1 then (bif a6 o v 3 then (bif iz (b8 o v) [] then false else true) else false) else (bif (d&&a6 o v 3) then (bif lh rv (b8 o v) [] then false else true) else false)) then false else
      (bif Nat.ble 4 v.length then (bif nf (v'.map F0) then false else F 0) else F 0))
    else F 0) else
   (bif Nat.beq (v.length+3) (k+1 - t) then
    (bif Nat.ble 4 v.length then
     (bif (bif Nat.beq t 1 then (bif a6 o v 4 then gd (b8 o v) else false) else (bif (d&&a6 o v 4) then kh rv (b8 o v) else false)) then false else
      (bif Nat.ble 5 v.length then (bif ng (v'.map F0) then false else F 0) else F 0))
    else F 0) else
   (bif Nat.beq (v.length+4) (k+1 - t) then (bif Nat.ble 6 v.length then (bif rx (v'.map F0) then false else F 0) else F 0) else F 0)))):=by
  intro F;unfold mm;simp only[au hs.spok,bR];dsimp only[d,v',F0];all_goals (cases pos' t<;>cases a6 o v 1<;>try rfl)
 have etst:∀ F:ℕ->ℕ->ℕ->J,fw t l (k+1 - t) v.length v F=mm t l d (k+1 - t) v.length o v (F o (f9 d v)):=by
  intro F;have hpe:pos t=pos' t:=by cases t<;>simp[pos,pos']
  unfold fw;dsimp only;rw[bR,y1,B1,hpe]
  cases v2:pos' t
  · dsimp only[d,o,f9];rw[v2];rw[jc hs.spok,show Nat.lor 0 (cov false l v)=cov false l v from Nat.zero_or _];have z2:Nat.beq (cov false l v) l=true:=by rwa[v2] at y2
    rw[z2];rfl
  · dsimp only[d,o,f9];rw[v2];rw[jd hs.spok,show Nat.lor 0 (cov true l v)=cov true l v from Nat.zero_or _];have z2:Nat.beq (cov true l v) l=true:=by rwa[v2] at y2
    rw[z2];rfl
 suffices ∃ y,(∀ F:ℕ->J,mm t l d (k+1 - t) v.length o v F=F y)∧(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)) by
  obtain⟨y,hy,hk'⟩:=this;exact⟨y,λ F=>(etst F).trans (hy (F o (f9 d v))),hk'⟩
 cases h1:Nat.beq v.length (k+1 - t) with
 | true =>
  have h1':=A2 h1;have hr:=uk X hs hm hk (by omega)
  have hb:pos' t=true->(a6 o v 1||r0G l t 4 (jj v))=false:=λ h7=>by
   have q:a6 o v 1=false:=by rw[t7 hs.spok];exact eh X hs hm hk (by omega) h7
   rw[q,ab8 X hs hm hk (by omega) h7];rfl
  exact⟨0,λ F=>by rw[e,h1,hr];cases h7:pos' t;rfl;rw[hb h7];rfl,A6 rfl⟩
 | false =>
  cases h2:Nat.beq (v.length+1) (k+1 - t) with
  | true =>
   have h2':=A2 h2
   have c3:∃ y,(∀ F:ℕ->J,y6 d o v F=F y) ∧
     (y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):=by
    have c4:∀ F:ℕ->J,y6 d o v F =
      (bif u8 (v'.map F0) then (bif (pos' t&&a6 o v 2) then F 1 else F 0) else
       (λ r=>bif Nat.beq r 0 then false else bif Nat.beq r 1 then (bif (pos' t&&a6 o v 2) then F 1 else F 0) else F 1) (di (v'.map F0) [])):=by
     intro F;unfold y6;simp only[au hs.spok,bR];dsimp only[d,v',F0];cases pos' t<;>cases a6 o v 2<;>rfl
    cases a1:u8 (v'.map F0) with
    | true =>
     cases hg:(pos' t&&a6 o v 2) with
     | false=>exact⟨0,λ F=>by rw[c4,a1,hg];rfl,A6 rfl⟩
     | true =>
      obtain⟨h7,z1⟩:pos' t=true∧a6 o v 2=true:=by simpa using hg
      exact⟨1,λ F=>by rw[c4,a1,hg];rfl,A5 ⟨rfl,by omega,z7 X hs hm (by omega) h7 (i9 hs.spok z1)⟩⟩
    | false =>
     obtain⟨x,f,q1,q2,q3⟩:=c2
     have u2:v'.Pairwise (λ a b=>c8 (F0 b) (F0 a)=true->f b.s≠f a.s) :=q3.imp λ h hh=>C3 (h (by rwa[n0]))
     have hnd':(v'++[]).Nodup:=by simpa using hs.rep.nodup.sublist n
     obtain⟨cs,z3,q0⟩:=ja (F0:=F0) (col:=f) v' [] [] (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega)
      ⟨[],List.Forall₂.nil,List.nodup_nil,by simp⟩ hnd' (by simp) u2
     cases x1:g7 cs false with
     | true =>
      cases hg:(pos' t&&a6 o v 2) with
      | false=>exact⟨0,λ F=>by rw[c4,a1,q0,x1,hg];rfl,A6 rfl⟩
      | true =>
       obtain⟨h7,z1⟩:pos' t=true∧a6 o v 2=true:=by simpa using hg
       exact⟨1,λ F=>by rw[c4,a1,q0,x1,hg];rfl,A5 ⟨rfl,by omega,z7 X hs hm (by omega) h7 (i9 hs.spok z1)⟩⟩
     | false =>
      refine⟨1,λ F=>by rw[c4,a1,q0,x1];rfl,A5 ⟨rfl,by omega,qr hm (by omega) λ a ha=>?_⟩⟩
      obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 ha;obtain⟨ws,hcw,hndws,hrws⟩:=z3;obtain⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=bc cs ws false wa hcw hndws hrws (by simp) x1;have v4:p∈v:=n.subset (by simpa using hp);have w2:q∈v:=n.subset (by simpa using hq)
      exact⟨p.s,q.s,hs.rep.mem.2 ⟨p,v4,rfl⟩,hs.rep.mem.2 ⟨q,w2,rfl⟩,
       λ eq=>hpq (hs.rep.inj v4 w2 eq),λ eq=>hpw (hs.rep.inj v4 hwa eq),
       λ eq=>hqw (hs.rep.inj w2 hwa eq),qk X hs v4 w2 (by rwa[hitHF_mkHF'] at hh)⟩
   cases q8:Nat.beq t 1 with
   | false =>
    obtain⟨y,f0,hy⟩:=c3
    have h4:(d&&a6 o v 1)=true->n5 o v []=false∧∀ b,V4C o v b=b:=by
     intro hb;obtain⟨h7,hb1⟩:d=true∧a6 o v 1=true:=by simpa using hb
     have ht:0< t:=by revert h7;dsimp only[d,pos'];simp
     have h8:o=o1:=by dsimp only[o,o1];rw[h7]
     rw[h8,m3,F3] at hb1;obtain⟨w0,u4⟩:=List.exists_mem_of_length_pos hb1;have q4:w0∈v:=h0.subset u4;have h9:cy NN m T S w0.s:=g3 X hs q4 (B9.1 u4).2
     have c1:S.card+t=k':=by by_contra hne;obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h9;have a2:=ax hm.1 hm.2 (by omega) li lj (hs.rep.mem.2 ⟨w0,q4,rfl⟩) ui uj;rw[pi,pj] at a2;simp at a2
     have hsig:ru (b8 o1 v) []=true:=by
      obtain⟨f,σ,hsg⟩:=jb (N:=NN) hm.1 hm.2 ht;rw[l0];refine nc (σ:=σ) (λ_ _=>rfl) _ [] [] (by simp) (by simp) (((D1.1 hs.rep.1).sublist h0).imp_of_mem λ{a b} ha hb hab=>?_);have q5:=h0.subset ha;have q6:=h0.subset hb;have ba:=g3 X hs q5 (B9.1 ha).2;have bb:=g3 X hs q6 (B9.1 hb).2;have hS:∀ {w},w∈v->w.s∈S:=λ hw=>hs.rep.mem.2 ⟨_,hw,rfl⟩;have q:=(hsg b.s (hS q6) bb).2 a.s (hS q5) (C3 hab) ba (by have:=(hsg b.s (hS q6) bb).1;have:=(hsg a.s (hS q5) ba).1;omega);refine⟨λ hc=>?_,λ hc=>?_⟩
      · have:=(q false (t5 X hs q6 q5 hc)).1;revert this;cases σ b.s<;>cases σ a.s<;>simp
      · have:=(q true (bv X hs q6 q5 hc)).1;revert this;cases σ b.s<;>cases σ a.s<;>simp
     rw[h8];refine⟨ay (m:=[]) ((D1.1 hs.rep.1).imp_of_mem λ{a b} ha hb hab pa pb=>?_) (by simp),λ_=>by unfold V4C;rw[hsig]⟩
     by_contra hh;rw[D2] at hh
     exact ee hm.1 ht hm.2 c1 (hs.rep.mem.2 ⟨w0,q4,rfl⟩) h9
      (hs.rep.mem.2 ⟨a,ha,rfl⟩) (hs.rep.mem.2 ⟨b,hb,rfl⟩) hab (dq X hs ha hb hh)
    refine⟨y,λ F=>?_,hy⟩;rw[e,h1,h2,q8]
    cases hb:(d&&a6 o v 1)
    · exact f0 F
    · rw[(h4 hb).1,(h4 hb).2];exact f0 F
   | true =>
    have h6:t=1:=A2 q8;have hd1:d=true:=by dsimp only[d];rw[h6];rfl
    have h8:o=o1:=by dsimp only[o,o1];rw[hd1]
    cases a3:vb with
    | nil =>
     obtain⟨y,f0,hy⟩:=c3;rw[hd1] at f0;have hhb2:a6 o v 2=false:=by rw[h8,m3];change decide (2≤ vb.length)=false;rw[a3];rfl
     have v3:∀ F:ℕ->J,k4 o v F=y6 true o v F:=λ F=>by
      unfold k4 y6;rw[hhb2]
     have f2:∀ F:ℕ->J,f7 o v F v []=k4 o v F:=λ F=>by
      rw[h8];have:=s8 o1 v F v [] (by change u9 (vb.map FB)=false;rw[a3];rfl) (λ_ _=>rfl);change f7 o1 v F v []=@List.rec _ (λ_=>J) (k4 o1 v F) _ ((vb.map FB).reverse++[]) at this;rw[a3] at this;exact this
     exact⟨y,λ F=>by rw[e,h1,h2,q8];change f7 o v F v []=_;rw[f2 F,v3 F];exact f0 F,hy⟩
    | cons w0 wr =>
     have u4:w0∈vb:=by rw[a3];simp
     have q4:w0∈v:=h0.subset u4;have h9:cy NN m T S w0.s:=g3 X hs q4 (B9.1 u4).2
     have c1:S.card+1=k':=by
      by_contra hne;have x2:S.card+t=k'+1:=by omega
      obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h9;have a2:=ax hm.1 hm.2 x2 li lj (hs.rep.mem.2 ⟨w0,q4,rfl⟩) ui uj;rw[pi,pj] at a2;simp at a2
     have z0:n5 o v []=false:=by
      rw[h8];have u1:v.Pairwise (λ a b=>a.s≠b.s):=D1.1 hs.rep.1;refine ay (m:=[]) ?_ (by simp);refine u1.imp_of_mem λ{a b} ha hb hab pa pb=>?_;by_contra hh;rw[D2] at hh;subst h6
      exact ee hm.1 (by omega) hm.2 c1 (hs.rep.mem.2 ⟨w0,q4,rfl⟩) h9
       (hs.rep.mem.2 ⟨a,ha,rfl⟩) (hs.rep.mem.2 ⟨b,hb,rfl⟩) hab (dq X hs ha hb hh)
     cases wr with
     | nil =>
      have f2:∀ F:ℕ->J,f7 o v F v []=@Bool.rec (λ_=>J) (F 0) false (n5 o v []):=λ F=>by
       rw[h8];have:=s8 o1 v F v [] (by change u9 (vb.map FB)=false;rw[a3];rfl) (λ_ _=>rfl);change f7 o1 v F v []=@List.rec _ (λ_=>J) _ _ ((vb.map FB).reverse++[]) at this;rw[a3] at this;exact this
      exact⟨0,λ F=>by rw[e,h1,h2,q8];change f7 o v F v []=_;rw[f2 F,z0],A6 rfl⟩
     | cons w1 wr' =>
      obtain⟨x,f,q1,q2,q3⟩:=a4 h6;have hEB:u9 (vb.map FB)=false:=dh (col:=f) (λ w hw=>by have:=q2 w hw;omega) q3
      have f2:∀ F:ℕ->J,f7 o v F v []=@Bool.rec (λ_=>J) (F 1) false (n5 o v []):=λ F=>by
       rw[h8];have:=s8 o1 v F v [] hEB (λ_ _=>rfl);change f7 o1 v F v []=@List.rec _ (λ_=>J) _ _ ((vb.map FB).reverse++[]) at this;have q7:2≤ ((vb.map FB).reverse++[]).length:=by simp[a3]
       rcases u3:(vb.map FB).reverse++[] with _|⟨b0,_|⟨b1,br⟩⟩
       · rw[u3] at q7;simp at q7
       · rw[u3] at q7;simp at q7
       · rw[u3] at this;exact this
      have hb2:a6 o v 2=true:=by rw[h8,m3,F3];change 2≤ vb.length;rw[a3];simp
      have h2bp:f6 l (d7 (pos' t) l v) v false=true :=i9 hs.spok hb2
      exact⟨1,λ F=>by rw[e,h1,h2,q8];change f7 o v F v []=_;rw[f2 F,z0],
       A5 ⟨rfl,by omega,z7 X hs hm (by omega) hd1 h2bp⟩⟩
  | false =>
   cases h3:Nat.beq (v.length+2) (k+1 - t) with
   | true =>
    have h3':=A2 h3;obtain⟨x,f,q1,q2,q3⟩:=c2;have g2:nf (v'.map F0)=false:=gf (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
    have hv3r2:(bif Nat.beq t 1 then (bif a6 o v 3 then (bif iz (b8 o v) [] then false else true) else false) else (bif (d&&a6 o v 3) then (bif lh rv (b8 o v) [] then false else true) else false))=false:=by
     cases q8:Nat.beq t 1 with
     | false =>
      cases hb:(d&&a6 o v 3)
      · rfl
      obtain⟨fB,b2,b3⟩:=kg X hs hm (v1 hb).1
      have q0:lh rv (b8 o v) []=true:=by
       rw[(v1 hb).2,l0]
       exact en _ [] [] (λ w hw=>by have:=b2 w hw;omega) (by simp) (by simp)
        (((D1.1 hs.rep.1).sublist h0).imp_of_mem λ{a b} ha hb hab=>b3 b hb a ha (C3 hab))
      simp[q0]
     | true =>
      have h6:=A2 q8;have h8:o=o1:=by dsimp only[o,o1,d];rw[h6];rfl
      obtain⟨xB,fB,b1,b2,b3⟩:=a4 h6
      have q0:iz (b8 o v) []=true:=by rw[h8,l0];exact na (col:=fB) (λ w hw=>by have:=b2 w hw;omega) b3
      simp[q0]
    exact⟨0,λ F=>by rw[e,h1,h2,h3,hv3r2];cases Nat.ble 3 v.length<;>cases Nat.ble 4 v.length<;>simp[g2],A6 rfl⟩
   | false =>
    cases h4:Nat.beq (v.length+3) (k+1 - t) with
    | true =>
     have h4':=A2 h4;obtain⟨x,f,q1,q2,q3⟩:=c2;have g2:ng (v'.map F0)=false:=gg (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
     have hv3r3:(bif Nat.beq t 1 then (bif a6 o v 4 then gd (b8 o v) else false) else (bif (d&&a6 o v 4) then kh rv (b8 o v) else false))=false:=by
      cases q8:Nat.beq t 1 with
      | false =>
       cases hb:(d&&a6 o v 4)
       · rfl
       obtain⟨fB,b2,b3⟩:=kg X hs hm (v1 hb).1;rw[(v1 hb).2,l0]
       exact ln (λ w hw=>by have:=b2 w hw;omega)
        (((D1.1 hs.rep.1).sublist h0).imp_of_mem λ{a b} ha hb hab=>b3 a ha b hb hab)
      | true =>
       have h6:=A2 q8;have h8:o=o1:=by dsimp only[o,o1,d];rw[h6];rfl
       obtain⟨xB,fB,b1,b2,b3⟩:=a4 h6
       have hclB:gd (b8 o v)=false:=by rw[h8,l0];exact lm (col:=fB) (λ w hw=>by have:=b2 w hw;omega) b3
       simp[hclB]
     exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,hv3r3];cases Nat.ble 4 v.length<;>cases Nat.ble 5 v.length<;>simp[g2],A6 rfl⟩
    | false =>
     cases h5:Nat.beq (v.length+4) (k+1 - t) with
     | true =>
      have h5':=A2 h5;obtain⟨x,f,q1,q2,q3⟩:=c2;have g2:rx (v'.map F0)=false:=nh (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
      exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,h5];cases Nat.ble 6 v.length<;>simp[g2],A6 rfl⟩
     | false=>exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,h5];rfl,A6 rfl⟩
lemma yf {t k k' z:ℕ}{v:Y W}{S:I ℕ}{b:J}(n:StOk P T l k t z v S)(hl:Live R m T k' t S)(h:cv (pos' t) l v b=false):b=false:=by
 have e:Nat.beq (cov (pos' t) l v) l=true:=by
  rw[G6];apply A7;intro i
  cases d:l.testBit i with
  | false =>by_contra hc;obtain⟨w,_,hw⟩:=(k5 _ _ _ _).1 (by simpa using hc);rw[b7,d] at hw;simp at hw
  | true =>rw[k5];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i d;obtain⟨w,hw,f⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=n.rep.mem.1 hw;exact⟨w',hw',by rw[b7,d,f];rfl⟩
 simp only[cv,bR,et n.spok,e,cond_true] at h
 cases hp:pos' t<;>rw[hp] at h<;>simpa using h
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma lp {d':J}{k' t:ℕ}{v:Y W}{S S':I ℕ}{a c:W}(h:s5 v S)(f:∀ w∈v,SpOk l w)(hb:Bi R d' a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(q0:a.s∉S')(q1:c.s∉S') : dg (pos' t) (f9 (pos' t) v) a c=true:=by
 cases c0:pos' t with
 | false=>rfl
 | true =>
  unfold dg f9;simp only[B1,B3,G6]
  have h8:∀ {x y:W},x∈v->y∈v->x.s≠y.s->x.s∉S'->y.s∉S' ->
    Bi R d' x.s y.s S S'->Nat.land (Nat.land x.sp0 (u6 v 0 0 0)) y.spN=0:=by
   intro x y hx hy hxy hnx hny hbi;apply A7;intro i;simp only[F6]
   cases h1:(Nat.land (Nat.land x.sp0 (u6 v 0 0 0)) y.spN).testBit i
   · rfl
   · exfalso;simp only[nl,A3,B3] at h1;obtain⟨⟨b3,b0⟩,hyN⟩:=h1;have h4:=(l9 (f x hx) i).symm.trans b3;have h5:=(n6 (f y hy) i).symm.trans hyN;simp only[B3,F5] at h4 h5;obtain⟨⟨h0,q4⟩,hx2⟩:=h4;obtain⟨⟨_,q6⟩,hy2⟩:=h5;have h9:=us b0;obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i h0;obtain⟨z,hz,a4⟩:=hl.cov m1 m2 t1 t2;have n:a9 NN true z i=true:=p5 _ a4;have q7:=hbi.sub.2.2 hz;simp only[A4] at q7
     rcases q7 with rfl|hzS
     · simp only[a9,B1,b5,q4,hx2,q6,hy2] at n
       cases d'<;>simp at n
     · obtain⟨w,q3,h7⟩:=h.mem.1 hzS;have b1:w≠x:=λ e=>hnx (by rw[<-e,h7];exact hz);have b2:w≠y:=λ e=>hny (by rw[<-e,h7];exact hz);have q5:x≠y:=λ e=>hxy (congrArg W.s e)
       have k:∀ u∈v,u.sp1.testBit i=(l.testBit i&&a9 NN true u.s i):=λ u hu=>by
        change(mi true u).testBit i=_;rw[cw (d:=true) (f u hu),b7]
       have a1:x∈v.filter (λ u=>u.sp1.testBit i):=B9.2 ⟨hx,by rw[k x hx,h0,a9,B1,q4,hx2];rfl⟩;have a2:y∈v.filter (λ u=>u.sp1.testBit i):=B9.2 ⟨hy,by rw[k y hy,h0,a9,B1,q6,hy2];rfl⟩;have q8:w∈v.filter (λ u=>u.sp1.testBit i):=B9.2 ⟨q3,by rw[k w q3,h0,h7,n];rfl⟩;have a3:(v.filter (λ u=>u.sp1.testBit i)).Nodup:=h.nodup.sublist E3
       classical
       have q2:({x,y,w}:I W)⊆(v.filter (λ u=>u.sp1.testBit i)).toFinset:=by
        intro u hu;simp only[A4,Finset.mem_singleton,F4] at hu⊢
        rcases hu with rfl|rfl|rfl;exacts [a1,a2,q8]
       have h3:=G2 q2;rw[J3 a3,h9] at h3;rw[A1 (by simp[q5,C3 b1]),A1 (by simp[C3 b2]),Finset.card_singleton] at h3;omega
  refine⟨h8 ha hc hb.1 q0 q1 hb,?_⟩;have h2:=h8 hc ha (C3 hb.1) q1 q0 hb.symm
  have h6:Nat.land (Nat.land a.spN (u6 v 0 0 0)) c.sp0=Nat.land (Nat.land c.sp0 (u6 v 0 0 0)) a.spN:=by simp only[nl];rw[E7 a.spN,E9,E7 _ c.sp0,<-E9,E7 c.sp0]
  rw[h6];exact h2
lemma p9 {a4:J}{f2:ℕ}{f:ℕ->ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{a c:W}{d':J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(u1:S'.card≤ e)(hb:Bi R d' a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(q7:a4=true->f2< (a5 d' a c).s)(hp:w6 a4 f2 d f m g e n z v (x3 d l (d7 d l v) (f9 d v) a) (x3 d l (d7 d l v) (f9 d v) c)=false) : ∃ z' r,f r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=a5 d' a c∨w∈v:=by
 subst hd hn;have c2:=hb.min hl hm.2;have g2:=hl.pos;have b0:=hb.fresh hl hm.2
 have h0:∀ w∈v,w.s≠(a5 d' a c).s:=λ w hw e=>b0 (by
  rw[<-r9,<-e];exact b4 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have q8:(a5 d' a c).s≠0:=λ e=>b0 (by rw[<-r9,e];simp[C]);have a1:(a5 d' a c).s≠m:=λ e=>b0 (by rw[<-r9,e];simp[C]);obtain⟨r0,f0,q5⟩:=ce (a5 d' a c) v h0
 have h9:(r0.map W.s).Nodup:=by refine(f0.map W.s).nodup_iff.2 ?_;simp only[B6,C0,D3,not_exists,not_and];exact⟨λ w hw=>h0 w hw,hs.rep.1⟩
 obtain⟨s1,s2,s3,s4⟩:=mh h0 f0 hs.rep.1 ha hc hb.1;generalize hoa:Nat.beq (v0 (pos' t) d' l (d7 (pos' t) l v) a c) 0=da;generalize hoc:Nat.beq (v0 (pos' t) d' l (d7 (pos' t) l v) c a) 0=dc
 have a2:∀ {x y:W},(∀ i,(Nat.land (sp (pos' t) l x.s) (d7 (pos' t) l v)).testBit i=true->bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) ->
   v0 (pos' t) d' l (d7 (pos' t) l v) x y=0:=by
  intro x y hu;unfold v0;generalize Nat.land (sp (pos' t) l x.s) (d7 (pos' t) l v)=u at *
  cases d'
  · simp only[B2,nl,nx] at hu⊢
    apply A7;intro i;have:=hu i;rw[B7,A3];cases h1:u.testBit i<;>simp_all
  · simp only[B1,nl,mt] at hu⊢
    apply A7;intro i;have:=hu i;rw[A3,C9];cases h1:u.testBit i<;>simp_all
 have fa:a.s∉S'->da=true:=λ h=>by
  rw[<-hoa,a2 λ i hi=>kl X hs.rep hb hl ha h hi];rfl
 have fc:c.s∉S'->dc=true:=λ h=>by
  rw[<-hoc,a2 λ i hi=>kl X hs.rep hb.symm hl hc h hi];rfl
 have u3:2≤ v.length:=by
  rw[<-hs.rep.card]
  have:({a.s,c.s}:I ℕ)⊆S:=by intro x hx;simp at hx;rcases hx with rfl|rfl;exacts [hb.sub.1,hb.sub.2.1]
  have h2:=G2 this;rwa[Finset.card_pair hb.1] at h2
 have u2:Nat.pred v.length+1=v.length:=by simp[Nat.pred_eq_sub_one];omega
 have q6:∀ {ka kc:J} {r:Y W},ka=decide (a.s∈S')->kc=decide (c.s∈S')->Shape (a5 d' a c) a c v ka kc r ->
   r.length=S'.card∧StOk P T l k t (z+(a.c&&&c.c) - (a5 d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
   ∀ w∈r,w=a5 d' a c∨w∈v:=by
  intro ka kc r h1 h2 h3;have:=(gb X hs hm hk hb hl ha hc h1 h2 h3).1;exact⟨this.rep.card.symm,this,λ w hw=>h3.mem hw⟩
 have b2:∀ {n' z':ℕ} {r:Y W} {mk:(Y W->J)->J},n'=r.length->(∀ h,mk h=h r)->StOk P T l k t z' r S'->(∀ w∈r,w=a5 d' a c∨w∈v) ->
   c7 f g n' mk z'=false->∃ z' r,f r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=a5 d' a c∨w∈v :=
  λ{n' z' r mk} hn' h1 h2 h3 h4=>⟨z',r,hn' ▸ i6 X h1 h2 c2 hk h4,h2,h3⟩
 have h6:(a5 d' a c).s≠a.s:=(h0 a ha).symm;have h7:(a5 d' a c).s≠c.s:=(h0 c hc).symm
 by_cases q1:a.s∈S'<;>by_cases q2:c.s∈S'
 · obtain⟨c1,c3,c4⟩:=q6 (by simp[q1]) (by simp[q2]) s4;have h5:=s4.len;simp at h5;have h8:=(gb X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s4).2;have b1:Nat.beq (Nat.land (z+(a.c&&&c.c) - (a5 d' a c).c - a.c) g) g=true:=by simpa using h8 false true (λ_=>rfl) (λ h=>by simp at h)
   have q0:=(l8 (hs.spok a ha) (hs.spok c hc) hs.rep.1 h0 hp q7 q8 a1 h6 h7 (by rw[hoa,hoc];exact h8 da dc (λ_=>rfl) (λ_=>rfl)) q5 (λ h=>by omega) (λ h=>by omega)).2 (by omega)
   exact b2 (by omega) (λ_=>rfl) c3 c4 ((r3 q0).2.2.2 (by omega) b1)
 · obtain⟨c1,c3,c4⟩:=q6 (by simp[q1]) (by simp[q2]) s2;have h5:=s2.len;simp only[B1,B2] at h5;have h8:=(gb X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s2).2;have b1:Nat.beq (Nat.land (z+(a.c&&&c.c) - (a5 d' a c).c - a.c) g) g=true:=by simpa using h8 false true (λ_=>rfl) (λ h=>by simp at h)
   have q0:=(l8 (hs.spok a ha) (hs.spok c hc) hs.rep.1 h0 hp q7 q8 a1 h6 h7 (by rw[hoa,hoc];exact h8 da dc (λ_=>rfl) (λ h=>by rw[fc q2] at h;simp at h)) q5 (λ h=>by omega) (λ h=>A5 (by rw[hoc];exact fc q2))).2 (by omega)
   have q3:=(r3 q0).2.1 (by rw[hoc];exact fc q2) (by omega) b1;rw[ae c.s h9] at q3;have q4:Nat.pred v.length+1=(r0.filter (λ w=>!(Nat.beq w.s c.s||Nat.beq w.s c.s))).length:=by omega
   rw[q4] at q3;exact⟨_,_,q3,by simpa using c3,c4⟩
 · obtain⟨c1,c3,c4⟩:=q6 (by simp[q1]) (by simp[q2]) s3;have h5:=s3.len;simp only[B1,B2] at h5;have h8:=(gb X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s3).2;have q0:=(l8 (hs.spok a ha) (hs.spok c hc) hs.rep.1 h0 hp q7 q8 a1 h6 h7 (by rw[hoa,hoc];exact h8 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ_=>rfl)) q5 (λ h=>by omega) (λ h=>A6 (by rw[hoa];exact fa q1))).2 (by omega)
   exact b2 (by omega) (λ h=>ae a.s h9 h) (by simpa using c3) c4 ((r3 q0).2.2.1 (by rw[hoa];exact fa q1) (by omega))
 · obtain⟨c1,c3,c4⟩:=q6 (by simp[q1]) (by simp[q2]) s1;have h5:=s1.len;simp only[B2] at h5;have h8:=(gb X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s1).2;have a3:=lp X hs.rep hs.spok hb hl ha hc q1 q2;have c0:=l8 (hs.spok a ha) (hs.spok c hc) hs.rep.1 h0 hp q7 q8 a1 h6 h7 (by rw[hoa,hoc];exact h8 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ h=>by rw[fc q2] at h;simp at h)) q5 (λ h=>⟨by rw[hoa];exact fa q1,by rw[hoc];exact fc q2,a3⟩) (λ h=>A6 (by rw[hoa];exact fa q1))
   have q3:rm a.s c.s r0 (f (Nat.pred v.length) (z+(a.c&&&c.c) - (a5 d' a c).c))=false:=by
    by_cases b3:v.length≤ e
    · exact(r3 (c0.2 b3)).1 (by rw[hoa];exact fa q1) (by rw[hoc];exact fc q2) a3
    · exact c0.1 b3
   rw[ac1 a.s c.s h9] at q3;have q4:Nat.pred v.length=(r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s c.s))).length:=by omega
   rw[q4] at q3;exact⟨_,_,q3,by simpa using c3,c4⟩
end sound
def i0 (l m:ℕ)(a:W):W:=⟨a.s^^^m,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0,a.sp1⟩
lemma md {l m:ℕ}{a:W}(f:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true)(d:SpOk l a) : SpOk l (i0 l m a):=by
 have ep:(i0 l m a).p=Nat.land (i0 l m a).s l:=by
  change Nat.xor a.p l=Nat.land (a.s^^^m) l;rw[d.ep];apply A7;intro i;simp only[nl,nx,B7,A3]
  cases e:l.testBit i;· simp
  · simp[(f i e).1]
 have eq:(i0 l m a).q=Nat.land (Nat.shiftRight (i0 l m a).s NN) l:=by
  change Nat.xor a.q l=Nat.land (Nat.shiftRight (a.s^^^m) NN) l;rw[d.eq];apply A7;intro i;simp only[nl,nx,mt,B7,A3,C9]
  cases e:l.testBit i;· simp
  · simp[(f i e).2]
 refine⟨ep,eq,rn f d,?_,?_⟩;change a.sp0=Nat.xor (Nat.xor a.q l) (Nat.land (Nat.xor a.p l) (Nat.xor a.q l));rw[d.es0,d.ep,d.eq];apply A7;intro i;simp only[nl,nx,mt,b7,B7,A3,C9]
 cases l.testBit i
 · simp
 · simp only[G7,H7,a9,B2]
   cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>rfl
 change a.sp1=Nat.xor (Nat.xor a.p l) (Nat.xor a.q l);rw[d.es1];apply A7;intro i;simp only[nx,B7]
 cases a.p.testBit i<;>cases a.q.testBit i<;>cases l.testBit i<;>rfl
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma la {k k' t z:ℕ}{v r:Y W}{S S':I ℕ}{a:W}{ka:J}(n:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(a4:ka=decide (a.s∈S'))(d:bif ka then r.Perm (i0 l m a :: v) else (a :: r).Perm (i0 l m a :: v)) : StOk P T l k t (z - a.c - (bif ka then a.c else 0)) r S':=by
 obtain⟨b,h6,q7,hz⟩:=n.bud;have h5:=y9 X n.rep n.wok q7 hm (by omega);have b3:=hb.fresh hl hm.2;have a3:a.s^^^m∉S:=λ h=>b3 (b4 _ _ (by simpa using h));have wa:=n.wok a ha;have b2:a.s∈S:=hb.sub.1
 have wo:WOk P (i0 l m a):=by
  refine⟨wa.pb,wa.pa,by rw[Nat.or_comm];exact wa.ec,λ j hj h=>?_,λ j hj h=>?_⟩
  · change(a.s^^^m)&&&_=_;rw[u7 (X.hP j hj).1,wa.cb j hj h];simp
  · change(a.s^^^m)&&&_=_;rw[u7 (X.hP j hj).1,wa.ca j hj h];simp
 have b1:((i0 l m a :: v).map W.s).Nodup:=by simp only[B6,C0];refine⟨λ hm=>a3 ?_,n.rep.1⟩;rw[<-n.rep.2];simpa[i0] using hm
 have h8:∀ x,x∈(i0 l m a :: v).map W.s ↔ x=a.s^^^m∨x∈S:=λ x=>by
  rw[<-n.rep.2];simp[i0]
 have h4:∀ x,x∈S' ↔ x=a.s^^^m∨(x∈S∧(x=a.s->ka=true)):=by
  intro x;obtain⟨U,e1,e2⟩:=hb;rw[e2,A4];constructor
  · rintro (h|h)
    · exact A6 h
    · refine A5 ⟨by rw[e1];simp[h],?_⟩;rintro rfl;rw[a4,e2];simp[h]
  · rintro (h|⟨h,f1⟩)
    · exact A6 h
    · rw[e1] at h;simp only[A4] at h
      rcases h with h|h
      · have:=f1 h;rw[a4,F3,e2,A4] at this;rw[h];exact this
      · exact A5 h
 have c0:a.s≠a.s^^^m:=λ e=>a3 (e ▸ b2)
 have h9:s5 r S':=by
  cases h0:ka with
  | true =>rw[h0] at d h4;have hn:=(d.map W.s).nodup_iff.2 b1;refine⟨hn,J4 λ x=>?_⟩;rw[F4,(d.map W.s).mem_iff,h8,h4];simp
  | false =>
   rw[h0] at d h4;have hn:=(d.map W.s).nodup_iff.2 b1;simp only[B6,C0] at hn;refine⟨hn.2,J4 λ x=>?_⟩;have hx:=(d.map W.s).mem_iff (a:=x);rw[h8] at hx;simp only[B6,A8] at hx;rw[F4,h4];constructor
   · intro h1
     rcases hx.1 (A5 h1) with e|e
     · exact A6 e
     · exact A5 ⟨e,λ e=>absurd (e ▸ h1) hn.1⟩
   · rintro (e|⟨e,f1⟩)
     · exact(hx.2 (A6 e)).resolve_left λ e'=>c0 (e'.symm.trans e)
     · exact(hx.2 (A5 e)).resolve_left λ e'=>by simpa using f1 e'
 have h3:∀ w∈r,w=i0 l m a∨w∈v:=by
  intro w hw
  have:w∈i0 l m a :: v:=by
   cases h0:ka<;>rw[h0] at d
   · exact List.Perm.subset d (by simp[hw])
   · exact List.Perm.subset d hw
  simpa using this
 have a2:∀ j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:=by
  intro j;have ef:fl (i0 l m a) j=fl a j:=rfl
  cases h0:ka<;>rw[h0] at d
  · have:=i7 d j;simp only[g8,ef] at this;simp;omega
  · have:=i7 d j;simp only[g8,ef] at this;simp;omega
 have q0:∀ w∈r,WOk P w:=λ w hw=>(h3 w hw).elim (λ e=>e ▸ wo) (n.wok w)
 have q8:∀ w∈r,cz l w.s:=λ w hw=>by
  rcases h3 w hw with rfl|h
  · have hg:=n.good a ha;refine⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
    · change(a.s^^^m).testBit i=(a.s^^^m).testBit j;rw[B7,B7,hg.1 i j h h1 h2,(X.lg i h1).1.1,(X.lg j h2).1.1]
    · change(a.s^^^m).testBit (NN+i)=(a.s^^^m).testBit (NN+j);rw[B7,B7,hg.2 i j h h1 h2,(X.lg i h1).1.2.1,(X.lg j h2).1.2.1]
  · exact n.good w h
 let b':ℕ->ℕ:=λ j=>b j - fl a j
 have h7:Cl P T k b' t S':=by
  intro j hj q hq hsol;have c2:=h5 j hj;have h2:=ki ha n.rep.1 j;simp only[b'] at hq
  by_cases f:a.c.testBit (5*j)=true
  · refine q7 j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj f) hsol);have:fl a j=1:=by simp[fl,f]
    omega
  · refine q7 j hj (q+1) ?_ (hb.im (X.hP j hj).1 hsol);have e1:fl a j=0:=by simp[fl,f]
    omega
 have b0:=y9 X h9 q0 h7 (hb.min hl hm.2) hk
 have a1:∀ w∈r,SpOk l w:=λ w hw=>by
  rcases h3 w hw with rfl|hw;exact md (λ i hi=>⟨(X.lg i hi).1.1,(X.lg i hi).1.2.1⟩) (n.spok a ha);exact n.spok w hw
 refine⟨h9,q0,q8,a1,b',λ j hj=>?_,h7,?_⟩
 · have:=h6 j hj;simp only[b'];omega
 · have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):=by
    cases ka
    · simp[pk]
    · exact aq wa
   have c1:∀ j,(bif ka then fl a j else 0)≤ 1:=λ j=>by cases ka<;>simp[l6]
   rw[ea,hz]
   conv_lhs=>rw[aq wa]
   rw[u5,u5]
   · refine j0 λ j hj=>?_;have q1:=h5 j hj;have q2:=b0 j hj;have q3:=ki ha n.rep.1 j;have q4:=h6 j hj;have q5:=a2 j;have q6:=l6 a j;simp only[b'] at q2⊢
     cases ka<;>simp at q5⊢<;>omega
   · intro j hj;have:=h5 j hj;have:=c1 j;have:=l6 a j;omega
   · intro j hj;have:=h5 j hj;have:=l6 a j;omega
end sound
lemma jm {f:ℕ->ℕ->ℕ->Y W->J}{l m g e n z q:ℕ}{v r:Y W}(h:me f l m g e n z q v r=false){a:W}(d:a∈r)(k:a.s+1≠q):x0 (i0 l m a) v (λ v => (bif (bif Nat.ble n e then c7 (f (a.s^^^m)) g n (r5 a.s v) (z - a.c) else false) then true else (bif Nat.ble (n+1) e then c7 (f (a.s^^^m)) g (n+1) (λ h=>h v) (z - a.c - a.c) else false)))=false:=by
 induction r with
 | nil=>simp at d
 | cons w r ih =>
  change(@Bool.rec (λ_=>J) (me f l m g e n z q v r) true (@Bool.rec (λ_=>J)
   (st (Nat.xor w.s m) (λ s=>st (Nat.sub z w.c) (λ z=>x0 ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0,w.sp1⟩ v (λ v =>
    @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false
     (c7 (f s) g (Nat.succ n) (λ h=>h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
     (@Bool.rec (λ_=>J) false (c7 (f s) g n (r5 w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)):J)=false at h
  rw[bR,bR] at h;simp only[v5,bR] at h;simp only[A8] at d
  rcases d with rfl|d
  · rw[B5.2 λ h=>k (A2 h),B2] at h
    cases hh:x0 (i0 l m a) v (λ v =>
     (bif (bif Nat.ble n e then c7 (f (a.s^^^m)) g n (r5 a.s v) (z - a.c) else false) then true else
     (bif Nat.ble (n+1) e then c7 (f (a.s^^^m)) g (n+1) (λ h=>h v) (z - a.c - a.c) else false))) with
    | false=>rfl
    | true =>
     have h:(bif x0 (i0 l m a) v (λ v =>
      (bif (bif Nat.ble n e then c7 (f (a.s^^^m)) g n (r5 a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n+1) e then c7 (f (a.s^^^m)) g (n+1) (λ h=>h v) (z - a.c - a.c) else false))) then true
      else me f l m g e n z q v r)=false:=h
     rw[hh] at h;simp at h
  · refine ih ?_ d;revert h
    cases me f l m g e n z q v r<;>simp
lemma gh {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w) : ∀ a b k,x6 l v a b k=k (Nat.lor a (cov false l v)) (Nat.xor l (m0 false l v a b)):=by
 induction v with
 | nil=>intro a b k;change k a (Nat.xor l b)=k (Nat.lor a 0) (Nat.xor l b);simp[no]
 | cons w v ih =>intro a b k;have hw:=(d w (by simp)).es0;change x6 l v (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k=_;rw[hw,ih (λ u hu=>d u (by simp[hu]))];congr 1;change Nat.lor (Nat.lor a (sp false l w.s)) (cov false l v)=Nat.lor a (Nat.lor (sp false l w.s) (cov false l v));simp[no,Nat.or_assoc]
lemma db {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w)(k:ℕ->ℕ->J) : x6 l v 0 0 k=k (cov false l v) (d7 false l v):=by rw[gh d];simp[no,d7,kw]
lemma df {R:ℕ->ℕ}{l m T k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(f:∀ i,l.testBit i=true->Lg NN m T i)(h0:SpOk l a)(k:s5 v S)(hb:Un m a.s S S')(hl:Live R m T k' 0 S') : Nat.beq (Nat.land a.spN (Nat.xor l (cov false l v))) (Nat.xor l (cov false l v))=true:=by
 have z:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true:=λ i hi=>⟨(f i hi).1,(f i hi).2.1⟩;rw[rn z h0,G6];apply A7;intro i;simp only[nl,nx,A3,B7]
 cases d:l.testBit i
 · have n:(cov false l v).testBit i=false:=by
    cases hc:(cov false l v).testBit i;rfl
    obtain⟨w,_,hw⟩:=(k5 false l i v).1 hc;rw[b7,d] at hw;simp at hw
   simp[n]
 · cases hc:(cov false l v).testBit i
   · simp only[Bool.bne_false,G7];obtain⟨m1,m2,t1,t2⟩:=f i d;obtain⟨w,hw,h⟩:=hl.cov m1 m2 t1 t2;change a9 NN false w i=true at h;have e:=hb.sub.2 hw;simp only[A4] at e
     rcases e with rfl|hwS
     · rw[b7,d,h];rfl
     · obtain⟨w',e,rfl⟩:=k.mem.1 hwS;have t:(cov false l v).testBit i=true:=(k5 false l i v).2 ⟨w',e,by rw[b7,d,h];rfl⟩;rw[t] at hc;simp at hc
   · simp
lemma ia {R:ℕ->ℕ}{l m T k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(n:∀ i,l.testBit i=true->Lg NN m T i)(h0:SpOk l a)(h:s5 v S)(hb:Un m a.s S S')(hl:Live R m T k' 0 S')(ha:a∈v)(z:a.s∉S') : Nat.beq (Nat.land a.sp0 (d7 false l v)) 0=true:=by
 rw[h0.es0,G6];apply A7;intro i;simp only[F6]
 cases hu:(Nat.land (sp false l a.s) (d7 false l v)).testBit i
 · rfl
 · exfalso;obtain⟨t,d,h3⟩:=p6 h ha hu;obtain⟨m1,m2,t1,t2⟩:=n i t;obtain⟨w,hw,f⟩:=hl.cov m1 m2 t1 t2;change a9 NN false w i=true at f;have k:=hb.sub.2 hw;simp only[A4] at k
   rcases k with rfl|hwS
   · simp only[a9,B2,B7,m1,m2] at d f
     cases h1:a.s.testBit i<;>cases h2:a.s.testBit (NN+i)<;>simp[h1,h2] at d f
   · exact absurd f (by rw[h3 w hwS (λ e=>z (e ▸ hw))];simp)
lemma gp {o:W}:∀ {u:Y W} {P1 P2:Y W->J}, (∀ x,P1 x=true->P2 x=true)->x0 o u P1=true->x0 o u P2=true:=by
 intro u;induction u with
 | nil=>intro P1 P2 hi h;exact hi _ h
 | cons x t ihu =>
  intro P1 P2 hi h
  change(@Bool.rec (λ_=>J) (x0 o t (λ r=>P1 (x :: r)))
   (@Bool.rec (λ_=>J) (P1 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s):J)=true at h
  change(@Bool.rec (λ_=>J) (x0 o t (λ r=>P2 (x :: r)))
   (@Bool.rec (λ_=>J) (P2 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s):J)=true
  cases e:Nat.ble x.s o.s with
  | false=>rw[e] at h;exact ihu (λ r hr=>hi _ hr) h
  | true =>
   rw[e] at h
   cases d:Nat.beq o.s x.s with
   | true=>rw[d] at h;exact h
   | false=>rw[d] at h;exact hi _ h
lemma de {f:ℕ->ℕ->ℕ->Y W->J}{l m g e n z q d t:ℕ}{v r:Y W}(h:y5 f l m g e n z q d t v r=false){a:W}(ha:a∈r)(hq:a.s+1≠q)(h0:Nat.beq (Nat.land a.spN d) d=true) : (Nat.ble n e=true->Nat.beq (Nat.land a.sp0 t) 0=true -> x0 (i0 l m a) v (λ v'=>c7 (f (a.s^^^m)) g n (r5 a.s v') (z - a.c))=false) ∧ (Nat.ble (n+1) e=true -> x0 (i0 l m a) v (λ v'=>c7 (f (a.s^^^m)) g (n+1) (λ h=>h v') (z - a.c - a.c))=false):=by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change(@Bool.rec (λ_=>J) (y5 f l m g e n z q d t v r) true
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) false
     ((λ okRm=>(λ okKp =>
      @Bool.rec (λ_=>J) false
       (st (Nat.xor w.s m) (λ s=>st (Nat.sub z w.c) (λ z1 =>
        x0 ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0,w.sp1⟩ v (λ v' =>
         @Bool.rec (λ_=>J)
          (@Bool.rec (λ_=>J) false (c7 (f s) g (Nat.succ n) (λ h=>h v') (Nat.sub z1 w.c)) okKp)
          true
          (@Bool.rec (λ_=>J) false (c7 (f s) g n (r5 w.s v') z1) okRm)))))
       (@Bool.rec (λ_=>J) okKp true okRm))
      (Nat.ble (Nat.succ n) e))
      (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land w.sp0 t) 0) (Nat.ble n e)))
     (Nat.beq (Nat.land w.spN d) d))
    false (Nat.beq (Nat.succ w.s) q)):J)=false at h
  rw[bR] at h;simp only[A8] at ha
  rcases ha with rfl|ha
  · have h4:Nat.beq (Nat.succ a.s) q=false:=B5.2 λ e=>hq (A2 e)
    have h1:(@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) false
      ((λ okRm=>(λ okKp =>
       @Bool.rec (λ_=>J) false
        (st (Nat.xor a.s m) (λ s=>st (Nat.sub z a.c) (λ z1 =>
         x0 ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0,a.sp1⟩ v (λ v' =>
          @Bool.rec (λ_=>J)
           (@Bool.rec (λ_=>J) false (c7 (f s) g (Nat.succ n) (λ h=>h v') (Nat.sub z1 a.c)) okKp)
           true
           (@Bool.rec (λ_=>J) false (c7 (f s) g n (r5 a.s v') z1) okRm)))))
        (@Bool.rec (λ_=>J) okKp true okRm))
       (Nat.ble (Nat.succ n) e))
       (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 t) 0) (Nat.ble n e)))
      (Nat.beq (Nat.land a.spN d) d))
     false (Nat.beq (Nat.succ a.s) q):J)=false:=by revert h;cases y5 f l m g e n z q d t v r<;>simp
    rw[h4] at h1;dsimp only at h1;rw[h0] at h1;dsimp only at h1;constructor
    · intro hne hrm;rw[hne] at h1;dsimp only at h1;rw[hrm] at h1;simp only[v5] at h1;by_contra hc
      have k:=gp (P2:=λ v'=>@Bool.rec (λ_=>J)
       (@Bool.rec (λ_=>J) false (c7 (f (a.s^^^m)) g (Nat.succ n) (λ h=>h v') (z - a.c - a.c)) (Nat.ble (Nat.succ n) e))
       true (c7 (f (a.s^^^m)) g n (r5 a.s v') (z - a.c)))
       (λ v' hv'=>by rw[bR,hv',B1]) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (k.symm.trans h1)
    · intro hkp;have h2:Nat.ble (Nat.succ n) e=true:=hkp;rw[h2] at h1;dsimp only at h1
      have h3:@Bool.rec (λ_=>J) true true (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 t) 0) (Nat.ble n e))=true:=by cases @Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 t) 0) (Nat.ble n e)<;>rfl
      rw[h3] at h1;simp only[v5] at h1;by_contra hc
      have k:=gp (P2:=λ v'=>@Bool.rec (λ_=>J)
       (c7 (f (a.s^^^m)) g (Nat.succ n) (λ h=>h v') (z - a.c - a.c)) true
       (@Bool.rec (λ_=>J) false (c7 (f (a.s^^^m)) g n (r5 a.s v') (z - a.c))
        (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 t) 0) (Nat.ble n e))))
       (λ v' hv'=>by
        rw[hv']
        cases @Bool.rec (λ_=>J) false (c7 (f (a.s^^^m)) g n (r5 a.s v') (z - a.c))
         (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 t) 0) (Nat.ble n e))<;>rfl) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (k.symm.trans h1)
  · refine ih ?_ ha;revert h;cases y5 f l m g e n z q d t v r<;>simp
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma jn {f:ℕ->ℕ->ℕ->Y W->J}{e n z q t k k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(hs:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hn:n=v.length)(q5:S'.card≤ e)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hq:a.s+1≠q){rr:Y W}(h7:a∈rr)(hp:me f l m g e n z q v rr=false):∃ z' r,f (a.s^^^m) r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=i0 l m a∨w∈v:=by
 subst hn;have h3:=hb.min hl hm.2;have q3:=hb.fresh hl hm.2
 have h4:∀ w∈v,w.s≠(i0 l m a).s:=λ w hw e=>q3 (by
  change a.s^^^m∈_;have:w.s=a.s^^^m:=e
  rw[<-this];exact b4 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain⟨r0,h0,h8⟩:=ce (i0 l m a) v h4;have h:=jm hp h7 hq;rw[h8] at h;have q4:r0.length=v.length+1:=by rw[h0.length_eq];simp
 have q0:(r0.map W.s).Nodup:=by refine(h0.map W.s).nodup_iff.2 ?_;simp only[B6,C0,D3,not_exists,not_and];exact⟨λ w hw=>h4 w hw,hs.rep.1⟩
 have q2:a∈r0:=h0.symm.subset (by simp[ha]);have h2:∀ w∈r0,w=i0 l m a∨w∈v:=λ w hw=>by simpa using h0.subset hw
 by_cases q1:a.s∈S'
 · have d:=la X hs hm hk hb hl ha (ka:=true) (by simp[q1]) h0;have hc:=d.rep.card;have h5:Nat.ble (v.length+1) e=true:=C1 (by omega);rw[h5] at h
   have h:c7 (f (a.s^^^m)) g (v.length+1) (λ h=>h r0) (z - a.c - a.c)=false:=by
    revert h;simp only[B1]
    cases c7 (f (a.s^^^m)) g (v.length+1) (λ h=>h r0) (z - a.c - a.c)<;>simp
   exact⟨_,_,q4 ▸ i6 X (λ h=>rfl) d h3 hk h,d,h2⟩
 · have h1:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (i0 l m a :: v):=by
    rw[be];exact(e6 q0 q2).trans h0
   have d:=la X hs hm hk hb hl ha (ka:=false) (by simp[q1]) h1;simp only[B2,Nat.sub_zero] at d;have hc:=d.rep.card;have h9:=h1.length_eq;simp only[G4] at h9;have h5:Nat.ble v.length e=true:=C1 (by omega);rw[h5] at h
   have h:c7 (f (a.s^^^m)) g v.length (r5 a.s r0) (z - a.c)=false:=by
    revert h;simp only[B1]
    cases c7 (f (a.s^^^m)) g v.length (r5 a.s r0) (z - a.c)<;>simp
   have h6:v.length=(r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).length:=by omega
   exact⟨_,_,h6 ▸ i6 X (ae _ q0) d h3 hk h,d,λ w hw=>h2 w (E5 hw)⟩
lemma t9 {f:ℕ->ℕ->ℕ->Y W->J}{e n z q t k k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(hs:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hn:n=v.length)(q3:S'.card≤ e)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hq:a.s+1≠q)(hp:cl (pos' t) l f m g e n z q v=false) : ∃ z' r,f (a.s^^^m) r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=i0 l m a∨w∈v:=by
 cases t with
 | succ t0 =>obtain⟨z',r,hf,d,h0⟩:=jn X hs hm hk hn q3 hb hl ha hq ha hp;exact⟨z',r,yf X d hl hf,d,h0⟩
 | zero =>
  subst hn;change qu f l m g e v.length z q v=false at hp;unfold qu at hp;rw[db hs.spok] at hp;have h4:=hb.min hl hm.2;have q5:=hb.fresh hl hm.2
  have h5:∀ w∈v,w.s≠(i0 l m a).s:=λ w hw e=>q5 (by
   change a.s^^^m∈_;have:w.s=a.s^^^m:=e
   rw[<-this];exact b4 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
  obtain⟨r0,h1,h3⟩:=ce (i0 l m a) v h5;have h7:=df (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl;obtain⟨q2,q0⟩:=de hp ha hq h7;have q6:r0.length=v.length+1:=by rw[h1.length_eq];simp
  have h9:(r0.map W.s).Nodup:=by refine(h1.map W.s).nodup_iff.2 ?_;simp only[B6,C0,D3,not_exists,not_and];exact⟨λ w hw=>h5 w hw,hs.rep.1⟩
  have q4:a∈r0:=h1.symm.subset (by simp[ha]);have h0:∀ w∈r0,w=i0 l m a∨w∈v:=λ w hw=>by simpa using h1.subset hw
  by_cases q1:a.s∈S'
  · have d:=la X hs hm hk hb hl ha (ka:=true) (by simp[q1]) h1;have hc:=d.rep.card;have h:=q0 (C1 (by omega));rw[h3] at h;exact⟨_,_,q6 ▸ i6 X (λ h=>rfl) d h4 hk h,d,h0⟩
  · have h2:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (i0 l m a :: v):=by
     rw[be];exact(e6 h9 q4).trans h1
    have d:=la X hs hm hk hb hl ha (ka:=false) (by simp[q1]) h2;simp only[B2,Nat.sub_zero] at d;have hc:=d.rep.card;have h8:=h2.length_eq;simp only[G4] at h8;have h:=q2 (C1 (by omega)) (ia (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl ha q1);rw[h3] at h;have h6:v.length=(r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).length:=by omega
    exact⟨_,_,h6 ▸ i6 X (ae _ h9) d h4 hk h,d,λ w hw=>h0 w (E5 hw)⟩
end sound
lemma k3 {p:X->J}{d:Y X}(h:r6 p d=false):∀ c∈d,p c=false:=by
 induction d with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (r6 p r) true (p a):J)=false at h;rw[bR] at h;intro c hc;simp only[A8] at hc
  rcases hc with rfl|hc
  · revert h;cases p c<;>simp
  · refine ih ?_ c hc;revert h;cases r6 p r<;>simp
lemma ig {h:X->X->J}{e:Y X}(d:ie h e=false):e.Pairwise (λ a c=>h a c=false):=by
 induction e with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (ie h r) true (r6 (h a) r):J)=false at d;rw[bR] at d;rw[B8];constructor
  · apply k3;revert d;cases r6 (h a) r<;>simp
  · apply ih;revert d;cases ie h r<;>simp
lemma al {x y:ℕ}(h:x≠y):Nat.beq x y=false:=B5.2 λ h'=>h (A2 h')
lemma fi {h:X->X->J}{d:Y X}{q:ℕ}{a c:X}(n:(d.map X.s).Nodup)(hp:fh q h d=false)(z:a∈d)(v:a.s=q)(hc:c∈d)(k:c.s≠q):h a c=false:=by
 have f:∀ ys,(ys.map X.s).Nodup->a∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ ih=>@Bool.rec (λ_=>J) ih (r6 (λ c=>@Bool.rec (λ_=>J) (h u c) false (Nat.beq c.s q)) d) (Nat.beq u.s q)) ys=false ->
   r6 (λ c=>@Bool.rec (λ_=>J) (h a c) false (Nat.beq c.s q)) d=false:=by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp';simp only[B6,C0,D3] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s q)=false at hp';simp only[A8] at ha'
   rcases ha' with rfl|ha'
   · rw[v,F2] at hp';exact hp'
   · have t:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',v.trans e.symm⟩;rw[al t] at hp';exact ih hnd'.2 ha' hp'
 have h2:=k3 (f d n z hp) c hc;beta_reduce at h2;rw[bR,al k,B2] at h2;exact h2
lemma fk {h:X->X->J}{d:Y X}{q k:ℕ}{a c:X}(z:(d.map X.s).Nodup)(hp:fj q k h d=false)(ha:a∈d)(hq:a.s=q)(hc:c∈d)(v:c.s=k):h a c=false:=by
 have n:∀ ys,(ys.map X.s).Nodup->a∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ ih=>@Bool.rec (λ_=>J) ih (@List.rec _ (λ_=>J) false (λ c _ jh=>@Bool.rec (λ_=>J) jh (h u c) (Nat.beq c.s k)) d) (Nat.beq u.s q)) ys=false ->
   @List.rec _ (λ_=>J) false (λ c _ jh=>@Bool.rec (λ_=>J) jh (h a c) (Nat.beq c.s k)) d=false:=by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp';simp only[B6,C0,D3] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s q)=false at hp';simp only[A8] at ha'
   rcases ha' with rfl|ha'
   · rw[hq,F2] at hp';exact hp'
   · have f:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',hq.trans e.symm⟩;rw[al f] at hp';exact ih hnd'.2 ha' hp'
 have t:∀ ys,(ys.map X.s).Nodup->c∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ jh=>@Bool.rec (λ_=>J) jh (h a u) (Nat.beq u.s k)) ys=false->h a c=false:=by
  intro ys;induction ys with
  | nil=>intro _ hc';simp at hc'
  | cons u ys ih =>
   intro hnd' hc' hp';simp only[B6,C0,D3] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s k)=false at hp';simp only[A8] at hc'
   rcases hc' with rfl|hc'
   · rw[v,F2] at hp';exact hp'
   · have f:u.s≠k:=λ e=>hnd'.1 ⟨c,hc',v.trans e.symm⟩;rw[al f] at hp';exact ih hnd'.2 hc' hp'
 exact t d z hc (n d z ha hp)
lemma w8 (t:ℕ):pos t=pos' t:=by cases t<;>simp[pos,pos']
lemma eu {e:Y X}{a:X}(d:a∈e)(h:a.r0=false):a∈fs e:=by
 induction e with
 | nil=>simp at d
 | cons x e ih =>
  change a∈@Bool.rec (λ_=>Y X) (x :: fs e) (fs e) x.r0;simp only[A8] at d
  rcases d with rfl|d
  · rw[h];simp
  · cases x.r0
    · exact D7 _ (ih d)
    · exact ih d
lemma mf {h:X->X->J}{f:Y X}(t:ie h f=false){a c:X}(k:a∈f)(n:c∈f)(d:a≠c) : h a c=false∨h c a=false:=by have e:=ig t;have:Std.Symm (λ a c:V_meta_125270__k14.X=>h a c=false∨h c a=false):=⟨λ a b h=>h.symm⟩;exact(e.imp (S:=λ a c=>h a c=false∨h c a=false) λ h=>A6 h).forall k n d
lemma jr {h:X->X->J}:∀ (xs zs:Y X), @List.rec _ (λ_=>Y X->J) (λ_=>false) (λ a r ih zs=>@Bool.rec (λ_=>J) (ih (a :: zs)) (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (ih zs) true (r6 (h a) zs)) true (r6 (h a) r)) a.r0) xs zs=false -> (∀ a∈xs,a.r0=true->∀ c∈zs,h a c=false) ∧ (∀ a∈xs,∀ c∈xs,a≠c->(a.r0=true∨c.r0=true)->h a c=false∨h c a=false):=by
 intro xs;induction xs with
 | nil=>intro zs _;exact⟨by simp,by simp⟩
 | cons u r ih =>
  intro zs hp;change @Bool.rec (λ_=>J) _ _ u.r0=false at hp
  cases hu:u.r0 with
  | false =>
   rw[hu] at hp;dsimp only at hp;obtain⟨h1,h2⟩:=ih (u :: zs) hp;have f:u.r0≠true:=by rw[hu];simp
   refine⟨λ a ha ha0 c hc=>?_,λ a ha c hc hne hr=>?_⟩
   · simp only[A8] at ha;rcases ha with rfl|ha;exact absurd ha0 f;exact h1 a ha ha0 c (by simp[hc])
   · simp only[A8] at ha hc
     rcases ha with rfl|ha<;>rcases hc with rfl|hc
     · exact absurd rfl hne
     · exact A5 (h1 c hc (hr.resolve_left f) a (by simp))
     · exact A6 (h1 a ha (hr.resolve_right f) c (by simp))
     · exact h2 a ha c hc hne hr
  | true =>
   rw[hu] at hp;dsimp only at hp
   cases d:r6 (h u) r with
   | true=>rw[d] at hp;simp at hp
   | false =>
    rw[d] at hp;dsimp only at hp
    cases e:r6 (h u) zs with
    | true=>rw[e] at hp;simp at hp
    | false =>
     rw[e] at hp;dsimp only at hp;obtain⟨h1,h2⟩:=ih zs hp;refine⟨λ a ha ha0 c hc=>?_,λ a ha c hc hne hr=>?_⟩
     · simp only[A8] at ha;rcases ha with rfl|ha;exact k3 e c hc;exact h1 a ha ha0 c hc
     · simp only[A8] at ha hc
       rcases ha with rfl|ha<;>rcases hc with rfl|hc
       · exact absurd rfl hne
       · exact A6 (k3 d c hc)
       · exact A5 (k3 d a ha)
       · exact h2 a ha c hc hne hr
lemma fg {h:X->X->J}{d:Y X}(n:cq h d=false){a c:X}(f:a∈d)(k:c∈d)(e:a≠c)(t:a.r0=true∨c.r0=true):h a c=false∨h c a=false :=
 (jr d [] n).2 a f c k e t
def uv (R:ℕ->ℕ)(v:List W):Prop:=∀ w∈v,w.r=0∨w.r=R w.s
def RR (R:ℕ->ℕ):Prop:=∀ d a b,R a≠0->R b≠0->¬ Al R d a b
lemma kq (d:J)(a c:W):(a5 d a c).r=0:=by cases d<;>rfl
lemma dp (v:Y W):(frz v).map W.s=v.map W.s:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change w.s :: (frz v).map W.s=_;rw[ih];rfl
lemma km (v:Y W):(frz v).length=v.length:=by have:=congrArg List.length (dp v);simpa using this
lemma bf {v:Y W}{w:W}(d:w∈frz v):∃ w0∈v,w=⟨w0.s,w0.a,w0.b,w0.c,3,w0.p,w0.q,w0.sp0,w0.spN,w0.sp1⟩:=by
 induction v with
 | nil=>simp[frz] at d
 | cons u v ih =>
  change w∈(⟨u.s,u.a,u.b,u.c,3,u.p,u.q,u.sp0,u.spN,u.sp1⟩ :: frz v) at d;simp only[A8] at d
  rcases d with rfl|d
  · exact⟨u,by simp,rfl⟩
  · obtain⟨w0,h1,h2⟩:=ih d;exact⟨w0,by simp[h1],h2⟩
lemma ti (v:Y W)(j:ℕ):cnt (frz v) j=cnt v j:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change fl ⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN,w.sp1⟩ j+cnt (frz v) j=_;rw[ih];rfl
lemma tj {v:Y W}{S:I ℕ}(h:s5 v S):s5 (frz v) S:=by refine⟨?_,?_⟩<;>rw[dp];exact h.1;exact h.2
lemma tk {P:Y ℕ}{v:Y W}(h:∀ w∈v,WOk P w):∀ w∈frz v,WOk P w:=by intro w hw;obtain⟨w0,d,rfl⟩:=bf hw;have h0:=h w0 d;exact⟨h0.pa,h0.pb,h0.ec,h0.ca,h0.cb⟩
lemma qg {l:ℕ}{v:Y W}(h:∀ w∈v,cz l w.s):∀ w∈frz v,cz l w.s:=by intro w hw;obtain⟨w0,d,rfl⟩:=bf hw;exact h w0 d
lemma qh {l:ℕ}{v:Y W}(h:∀ w∈v,SpOk l w):∀ w∈frz v,SpOk l w:=by intro w hw;obtain⟨w0,d,rfl⟩:=bf hw;have h0:=h w0 d;exact⟨h0.ep,h0.eq,h0.es0,h0.esN,h0.es1⟩
lemma kp {v:Y W}{d:ℕ}(h:∀ w∈v,w.r=0->w.s≤ d):l5 v≤ d:=by
 induction v with
 | nil=>simp[l5]
 | cons w v ih =>
  change(@Bool.rec (λ_=>ℕ) (l5 v) (@Bool.rec (λ_=>ℕ) w.s (l5 v) (Nat.ble w.s (l5 v))) (Nat.beq w.r 0):ℕ)≤ d;have e:=ih λ u hu=>h u (by simp[hu])
  cases hr:Nat.beq w.r 0 with
  | false=>exact e
  | true =>
   have hw:=h w (by simp) (A2 hr)
   cases Nat.ble w.s (l5 v)<;>simpa using (by omega:_)
lemma gy {v:Y W}{w:W}(d:w∈v)(f:w.r=0):w.s≤ l5 v:=by
 induction v with
 | nil=>simp at d
 | cons u v ih =>
  change w.s≤ @Bool.rec (λ_=>ℕ) (l5 v) (@Bool.rec (λ_=>ℕ) u.s (l5 v) (Nat.ble u.s (l5 v))) (Nat.beq u.r 0);simp only[A8] at d
  rcases d with rfl|d
  · rw[f,F2]
    cases hb:Nat.ble w.s (l5 v)
    · exact le_rfl
    · exact D9 hb
  · have e:=ih d
    cases Nat.beq u.r 0
    · exact e
    · cases hb:Nat.ble u.s (l5 v)
      · have:l5 v< u.s:=by by_contra hc;rw[C1 (by omega)] at hb;simp at hb
        change w.s≤ u.s;omega
      · exact e
lemma lx {v:Y W}(h:∀ w∈v,w.r≠0):l5 v=0 :=
 Nat.eq_zero_of_le_zero (kp λ w hw hr=>absurd hr (h w hw))
lemma wp {R0 R1:ℕ->ℕ}{m T:ℕ}(h3:∀ d a b,(R1 a=0∨R1 b=0)->Al R1 d a b){k t:ℕ}{S:I ℕ}(hl:Live R0 m T k t S)(hm:a0 m T k t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) : Live R1 m T k t S∨∃ k0 d a b S1,k=k0+1∧R1 a≠0∧R1 b≠0∧Bi R0 d a b S S1∧Live R0 m T k0 t S1:=by
 induction hl with
 | stop=>exact A6 .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ
  have n:a^^^m∉C m (Q∪((insert a U:I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[E6,D8,F8] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A6 (A5 (by simp[hx]))
  have h0:a^^^m∉U:=λ h=>n (A6 (A5 (by simp[h])));have f:R1 (a^^^m)=0:=by by_contra h;exact n (A6 (A6 h))
  have h1:a0 m T k t (C m (Q∪((insert (a^^^m) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (A6 (A5 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A5 (A6 (A6 hx))
   · simp only[E6,D8,F8] at hx
     rcases hx with rfl|hx
     · exact A6 rfl
     · exact A5 (A6 (A5 (by simp[hx])))
   · exact A5 (A5 hx)
  rcases ih h1 with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,v⟩,hl1⟩
  · exact A6 (.un h)
  · have nx:x≠a^^^m:=λ e=>hx (e ▸ f);have ny:y≠a^^^m:=λ e=>hy (e ▸ f)
    have h2:a^^^m∈V:=by
     have:a^^^m∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
     ext z;by_cases hz:z=a^^^m
     · subst hz;simp[h0,C3 nx,C3 ny]
     · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A4,hz,H1,G8,ne_eq,G5,true_and] at this⊢
       exact this
    refine A5 ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,v⟩,?_⟩
    · rw[eU];ext z;simp only[A4];grind
    · ext z;simp only[A4];grind
    · refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[E1,D5 h2]
      rw[this];exact hl1
 | @bi k t d0 a b U hab hal0 hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ;have h4:Bi R0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,hal0⟩
  by_cases hW:R1 a≠0∧R1 b≠0
  · exact A5 ⟨k,d0,a,b,_,rfl,hW.1,hW.2,h4,hl⟩
  have v:Al R1 d0 a b:=h3 _ _ _ (by by_contra hc;push Not at hc;exact hW hc)
  have n:op d0 a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[E6,D8,F8] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A6 (A5 (by simp[hx]))
  have h0:op d0 a b∉U:=λ h=>n (A6 (A5 (by simp[h])));have f:R1 (op d0 a b)=0:=by by_contra h;exact n (A6 (A6 h))
  have h1:a0 m T k t (C m (Q∪((insert (op d0 a b) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (A6 (A5 (by simp))) (A6 (A5 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A5 (A6 (A6 hx))
   · simp only[E6,D8,F8] at hx
     rcases hx with rfl|hx
     · exact A6 rfl
     · exact A5 (A6 (A5 (by simp[hx])))
   · exact A5 (A5 hx)
  rcases ih h1 with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
  · exact A6 (.bi hab v h)
  · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ f);have ny:y≠o:=λ e=>hy (e ▸ f)
    have h2:o∈V:=by
     have:o∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase o)):=by
     ext z;by_cases hz:z=o
     · subst hz;simp[h0,C3 nx,C3 ny]
     · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A4,hz,H1,G8,ne_eq,G5,true_and] at this⊢
       exact this
    refine A5 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
     ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
    · rw[eU];ext z;simp only[A4];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
    · ext z;simp only[A4];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
    · refine .bi hab hal0 ?_
      have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E1,<-ho,D5 h2]
      rw[this];exact hl1
inductive LiveGt (R:ℕ->ℕ) (thr m T:ℕ):ℕ->ℕ->Finset ℕ->Prop
 | stop:LiveGt R thr m T 0 0 {T}
 | un {k t a:ℕ} {U:Finset ℕ}:LiveGt R thr m T k t (insert (a^^^m) U)->LiveGt R thr m T (k+1) (t+1) (insert a U)
 | bi {k t:ℕ} {d:Bool} {a b:ℕ} {U:Finset ℕ}:a≠b->((R a=0∨R b=0)∨thr< op d a b) ->
   LiveGt R thr m T k t (insert (op d a b) U)->LiveGt R thr m T (k+1) t (insert a (insert b U))
lemma LiveGt.toZ0 {R:ℕ->ℕ}{d m T k t:ℕ}{S:I ℕ}(h:LiveGt R d m T k t S):Live Z0 m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab _ _ ih=>exact .bi hab (rs _ _ _) ih
lemma LiveGt.mono {R:ℕ->ℕ}{e f m T k t:ℕ}{S:I ℕ}(h:LiveGt R f m T k t S)(n:e≤ f):LiveGt R e m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi _ _ d _ _ _ hab hg _ ih=>exact .bi (d:=d) hab (hg.imp id λ hh=>by omega) ih
lemma Live.toGt {R:ℕ->ℕ}(f:RR R){e m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):LiveGt R e m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi k t d a b U hab hal _ ih =>refine .bi hab (A6 ?_) ih;by_contra hc;push Not at hc;exact f d a b hc.1 hc.2 hal
lemma Live.toGt0 {R:ℕ->ℕ}{m T k t:ℕ}{S:I ℕ}(f:Live Z0 m T k t S)(h:a0 m T k t (C m S)):LiveGt R 0 m T k t S:=by
 induction f with
 | stop=>exact .stop
 | @un k t a U f ih =>have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;exact .un (ih (hu.min f h).2)
 | @bi k t d a b U hab hal f ih =>have hb:Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have h0:op d a b≠0:=λ e=>hb.fresh f h (by rw[e];simp[C]);exact .bi hab (A5 (by omega)) (ih (hb.min f h).2)
lemma th {R:ℕ->ℕ}(hR:RR R)(h8:∀ d a b,(R a=0∨R b=0)->Al R d a b){h5 m T:ℕ}{k t:ℕ}{S:I ℕ}(hl:LiveGt R h5 m T k t S)(hm:a0 m T k t (C m ({x|R x≠0}∪(S:Set ℕ)))) : Live R m T k t S∨∃ k0 d a b S1,k=k0+1∧R a≠0∧R b≠0∧h5< op d a b ∧ Bi Z0 d a b S S1∧LiveGt R (op d a b) m T k0 t S1:=by
 induction hl with
 | stop=>exact A6 .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ
  have n:a^^^m∉C m (Q∪((insert a U:I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.toZ0.steps.widen λ x hx=>?_;simp only[E6,D8,F8] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A6 (A5 (by simp[hx]))
  have h1:a^^^m∉U:=λ h=>n (A6 (A5 (by simp[h])));have f:R (a^^^m)=0:=by by_contra h;exact n (A6 (A6 h))
  have v:a0 m T k t (C m (Q∪((insert (a^^^m) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (A6 (A5 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A5 (A6 (A6 hx))
   · simp only[E6,D8,F8] at hx
     rcases hx with rfl|hx
     · exact A6 rfl
     · exact A5 (A6 (A5 (by simp[hx])))
   · exact A5 (A5 hx)
  rcases ih v with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt,⟨hxy,V,e1,rfl,h3⟩,hl1⟩
  · exact A6 (.un h)
  · have nx:x≠a^^^m:=λ e=>hx (e ▸ f);have ny:y≠a^^^m:=λ e=>hy (e ▸ f)
    have h0:a^^^m∈V:=by
     have:a^^^m∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
     ext z;by_cases hz:z=a^^^m
     · subst hz;simp[h1,C3 nx,C3 ny]
     · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A4,hz,H1,G8,ne_eq,G5,true_and] at this⊢
       exact this
    refine A5 ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,hgt,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,h3⟩,?_⟩
    · rw[eU];ext z;simp only[A4];grind
    · ext z;simp only[A4];grind
    · refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[E1,D5 h0]
      rw[this];exact hl1
 | @bi k t d0 a b U hab hgt0 hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ;have h7:Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,rs _ _ _⟩
  have n:op d0 a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.toZ0.steps.widen λ x hx=>?_;simp only[E6,D8,F8] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A6 (A5 (by simp[hx]))
  have h1:op d0 a b∉U:=λ h=>n (A6 (A5 (by simp[h])));have f:R (op d0 a b)=0:=by by_contra h;exact n (A6 (A6 h))
  have v:a0 m T k t (C m (Q∪((insert (op d0 a b) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (A6 (A5 (by simp))) (A6 (A5 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A5 (A6 (A6 hx))
   · simp only[E6,D8,F8] at hx
     rcases hx with rfl|hx
     · exact A6 rfl
     · exact A5 (A6 (A5 (by simp[hx])))
   · exact A5 (A5 hx)
  by_cases hW:R a≠0∧R b≠0
  · have h2:h5< op d0 a b:=hgt0.resolve_left (by push Not;exact hW)
    rcases ih v with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    · exact A5 ⟨k,d0,a,b,_,rfl,hW.1,hW.2,h2,h7,h.toGt hR⟩
    · have h4:op d x y≠op d0 a b:=by
       intro e;have h9:Bi Z0 d x y (insert (op d0 a b) U) (insert (op d x y) V):=⟨hxy,V,e1,rfl,hal'⟩;exact h9.fresh hl1.toZ0 (v.mono (v6 G3)) (b4 _ _ (by rw[e];simp))
      rcases lt_or_gt_of_ne h4 with hlt|hgt
      · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ f);have ny:y≠o:=λ e=>hy (e ▸ f)
        have h0:o∈V:=by
         have:o∈insert x (insert y V):=by rw[<-e1];simp
         simp at this;rcases this with h|h|h
         · exact absurd h.symm nx
         · exact absurd h.symm ny
         · exact h
        have eU:U=insert x (insert y (V.erase o)):=by
         ext z;by_cases hz:z=o
         · subst hz;simp[h1,C3 nx,C3 ny]
         · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
           simp only[A4,hz,H1,G8,ne_eq,G5,true_and] at this⊢
           exact this
        refine A5 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
         ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
        · rw[eU];ext z;simp only[A4];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
        · ext z;simp only[A4];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
        · refine .bi (d:=d0) hab (A5 hlt) ?_
          have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E1,<-ho,D5 h0]
          rw[this];exact hl1
      · refine A5 ⟨k0+1,d0,a,b,insert (op d0 a b) U,rfl,hW.1,hW.2,h2,h7,?_⟩;rw[e1];exact .bi (d:=d) hxy (A5 hgt) (hl1.mono (le_of_lt hgt))
  · have h6:R a=0∨R b=0:=by by_contra hc;push Not at hc;exact hW hc
    have h3:Al R d0 a b:=h8 _ _ _ h6
    rcases ih v with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    · exact A6 (.bi hab h3 h)
    · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ f);have ny:y≠o:=λ e=>hy (e ▸ f)
      have h0:o∈V:=by
       have:o∈insert x (insert y V):=by rw[<-e1];simp
       simp at this;rcases this with h|h|h
       · exact absurd h.symm nx
       · exact absurd h.symm ny
       · exact h
      have eU:U=insert x (insert y (V.erase o)):=by
       ext z;by_cases hz:z=o
       · subst hz;simp[h1,C3 nx,C3 ny]
       · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
         simp only[A4,hz,H1,G8,ne_eq,G5,true_and] at this⊢
         exact this
      refine A5 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
       ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
      · rw[eU];ext z;simp only[A4];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
      · ext z;simp only[A4];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
      · refine .bi (d:=d0) hab (A6 h6) ?_
        have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E1,<-ho,D5 h0]
        rw[this];exact hl1
lemma dn {R0 R1:ℕ->ℕ}{m T:ℕ}(h1:∀ d a b,(R1 a=0∨R1 b=0)->Al R1 d a b){k t:ℕ}{f:J}{a b:ℕ}{S S1:I ℕ}(h6:R1 a=0∨R1 b=0)(hb:Bi R0 f a b S S1)(hl:Live R0 m T k t S1)(hm:a0 m T (k+1) t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) : Live R1 m T k t S1∨∃ k0 d x y S',k+1=k0+1∧R1 x≠0∧R1 y≠0∧Bi R0 d x y S S'∧Live R0 m T k0 t S':=by
 obtain⟨h2,U,rfl,rfl,n⟩:=hb;set Q:Set ℕ:={x|R1 x≠0} with hQ
 have h0:op f a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
  intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[E6,D8,F8] at hx
  rcases hx with rfl|hx
  · exact hg
  · exact A6 (A5 (by simp[hx]))
 have h3:op f a b∉U:=λ h=>h0 (A6 (A5 (by simp[h])));have v:R1 (op f a b)=0:=by by_contra h;exact h0 (A6 (A6 h))
 have h4:a0 m T k t (C m (Q∪((insert (op f a b) U:I ℕ):Set ℕ))):=by
  intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=f) (a:=a) (b:=b) (A6 (A5 (by simp))) (A6 (A5 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
  · exact A5 (A6 (A6 hx))
  · simp only[E6,D8,F8] at hx
    rcases hx with rfl|hx
    · exact A6 rfl
    · exact A5 (A6 (A5 (by simp[hx])))
  · exact A5 (A5 hx)
 rcases wp h1 hl h4 with h|⟨k0,d,x,y,S2,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
 · exact A6 h
 · set o:=op f a b with ho;have nx:x≠o:=λ e=>hx (e ▸ v);have ny:y≠o:=λ e=>hy (e ▸ v)
   have h5:o∈V:=by
    have:o∈insert x (insert y V):=by rw[<-e1];simp
    simp at this;rcases this with h|h|h
    · exact absurd h.symm nx
    · exact absurd h.symm ny
    · exact h
   have eU:U=insert x (insert y (V.erase o)):=by
    ext z;by_cases hz:z=o
    · subst hz;simp[h3,C3 nx,C3 ny]
    · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
      simp only[A4,hz,H1,G8,ne_eq,G5,true_and] at this⊢
      exact this
   refine A5 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
    ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
   · rw[eU];ext z;simp only[A4];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
   · ext z;simp only[A4];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
   · refine .bi h2 n ?_
     have:insert (op f a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E1,<-ho,D5 h5]
     rw[this];exact hl1
lemma v8 {R0:ℕ->ℕ}{m T a k t:ℕ}{d:J}{x y:ℕ}{S S1 S2:I ℕ}(hu:Un m a S S1)(f:a^^^m∉S)(nx:x≠a^^^m)(ny:y≠a^^^m)(hb:Bi R0 d x y S1 S2)(hl:Live R0 m T k t S2) : ∃ S',Bi R0 d x y S S'∧Live R0 m T (k+1) (t+1) S':=by
 obtain⟨U,eS,e⟩:=hu;obtain⟨h0,V,e1,e2,hal'⟩:=hb;have n:a^^^m∉U:=λ h=>f (by rw[eS];simp[h])
 have v:a^^^m∈V:=by
  have:a^^^m∈insert x (insert y V):=by rw[<-e1,e];simp
  simp at this;rcases this with h|h|h
  · exact absurd h.symm nx
  · exact absurd h.symm ny
  · exact h
 have eU:U=insert x (insert y (V.erase (a^^^m))):=by
  ext z;by_cases hz:z=a^^^m
  · subst hz;simp[n,C3 nx,C3 ny]
  · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[<-e,e1]
    simp only[A4,hz,H1,G8,ne_eq,G5,true_and] at this⊢
    exact this
 refine⟨insert a (insert (op d x y) (V.erase (a^^^m))),
  ⟨h0,insert a (V.erase (a^^^m)),?_,?_,hal'⟩,?_⟩
 · rw[eS,eU];ext z;simp only[A4];grind
 · ext z;simp only[A4];grind
 · refine .un ?_
   have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[E1,D5 v]
   rw[this,<-e2];exact hl
lemma StOk.frz {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S):StOk P T l k t z (frz v) S:=by obtain⟨b,h1,h2,h3⟩:=d.bud;refine⟨tj d.rep,tk d.wok,qg d.good,qh d.spok,b,h1,h2,?_⟩;rw[h3];exact j0 λ j _=>by rw[ti]
lemma qq (F:ℕ->ℕ->ℕ->ℕ->Y W->J)(l m g k t z n o d:ℕ)(v:Y W)(y:ℕ)(h:mv F l m g k t z n o d v y=false) : t8 (F (k - 1) t) (pos' t) m g (k - t - y) n o d z v cq=false ∧ ∀ s,t=s+1->cl (pos' s) l (λ q n1 z v=>fw s l (k - s) n1 v (λ o1 tw1 y => bif t8 (F (k - 2) s) (pos' s) m g (k - 1 - s - y) n1 o1 tw1 z v (fh q) then true else xp s (λ s=>cl (pos' s) l (λ q' n2 z v=>fw s l (k - 1 - s) n2 v (λ o2 tw2' y => t8 (F (k - 3) s) (pos' s) m g (k - 2 - s - y) n2 o2 tw2' z v (fj q q'))) m g (k - 1 - s - y) n1 z (q+1) v))) m g (k - s - y) n z 0 (frz v)=false:=by
 change(@Bool.rec (λ_=>J) (xp t (λ s=>(λ v'=>cl (pos s) l (λ q n1 z v=>fw s l (k - s) n1 v (λ o1 tw1 y =>
   (@Bool.rec (λ_=>J) (xp s (λ s=>cl (pos s) l (λ q' n2 z v=>fw s l (k - 1 - s) n2 v (λ o2 tw2' y =>
    t8 (F (k - 3) s) (pos s) m g (k - 2 - s - y) n2 o2 tw2' z v (fj q q')))
    m g (k - 1 - s - y) n1 z (q+1) v)) true
    (t8 (F (k - 2) s) (pos s) m g (k - 1 - s - y) n1 o1 tw1 z v (fh q)):J))) m g (k - s - y) n z 0 v')
   (frz v))) true
   (t8 (F (k - 1) t) (pos t) m g (k - t - y) n o d z v cq):J)=false at h
 simp only[bR,w8] at h
 cases h1:t8 (F (k - 1) t) (pos' t) m g (k - t - y) n o d z v cq with
 | true=>rw[h1] at h;simp at h
 | false =>
  rw[h1,B2] at h;refine⟨rfl,?_⟩;rintro s rfl;dsimp only[xp] at h
  cases hp:pos' s<;>simp only[hp,cond_true,cond_false] at h⊢<;>exact h
lemma NK.sizeB {m T k e t:ℕ}{S S1:I ℕ}{d:J}{a b n y:ℕ}(hn:S.card=n)(h:Min R m T (e+1) t S)(z:e+1≤ k)(hb:Bi R d a b S S1)(f:Live R m T e t S1)(v:y=0∨(y=1∧n+t=k∧NK R m T (e+1) t S)):S1.card≤ k - t - y:=by
 have hs:=(hb.min f h.2).size.1
 rcases v with rfl|⟨rfl,h1,h2⟩
 · omega
 · have:=h2.1 d a b S1 e rfl hb f;omega
lemma NK.sizeU {m T k d t:ℕ}{S S1:I ℕ}{a n y:ℕ}(hn:S.card=n)(f:Min R m T (d+1) (t+1) S)(v:d+1≤ k)(hb:Un m a S S1)(e:Live R m T d t S1)(h:y=0∨(y=1∧n+(t+1)=k∧NK R m T (d+1) (t+1) S)):S1.card≤ k - t - y:=by
 have hs:=(hb.min e f.2).size.1
 rcases h with rfl|⟨rfl,h1,h2⟩
 · omega
 · have:=h2.2 a S1 d t rfl rfl hb e;omega
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma qs {h5:ℕ}{f:ℕ->ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_125270__k14.X->V_meta_125270__k14.X->J)->Y V_meta_125270__k14.X->J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(h0:S'.card≤ e)(hb:Bi R d' x y S S')(hl:Live R m T k' t S')(h4:h5< op d' x y)(h6:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (x3 d l (d7 d l v) (f9 d v)) -> h (x3 d l (d7 d l v) (f9 d v) a) (x3 d l (d7 d l v) (f9 d v) c)=false∨h (x3 d l (d7 d l v) (f9 d v) c) (x3 d l (d7 d l v) (f9 d v) a)=false)(hp:dv h5 f d m g e n (d7 d l v) (f9 d v) z v go=false):∃ z' r,f r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw[qt _ _ _ l _ _ _ _ _ _ _ _ hs.spok] at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases h6 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=p9 X hs hm hk hd hn h0 hb hl ha hc (λ_=>by rw[r9];exact h4) h
   exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,r9],by rw[e,kq]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=p9 X hs hm hk hd hn h0 hb.symm hl hc ha (λ_=>by rw[r9,g6];exact h4) h
   exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,r9,g6],by rw[e,kq]⟩) id⟩
lemma bg {f:ℕ->ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_125270__k14.X->V_meta_125270__k14.X->J)->Y V_meta_125270__k14.X->J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(h4:S'.card≤ e)(hb:Bi R d' x y S S')(hl:Live R m T k' t S')(h5:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (x3 d l (d7 d l v) (f9 d v)) -> h (x3 d l (d7 d l v) (f9 d v) a) (x3 d l (d7 d l v) (f9 d v) c)=false∨h (x3 d l (d7 d l v) (f9 d v) c) (x3 d l (d7 d l v) (f9 d v) a)=false)(hp:t8 f d m g e n (d7 d l v) (f9 d v) z v go=false):∃ z' r,f r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw[ue _ _ l _ _ _ _ _ _ _ _ hs.spok] at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases h5 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=p9 X hs hm hk hd hn h4 hb hl ha hc (λ h0=>by simp at h0) h
   exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,r9],by rw[e,kq]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=p9 X hs hm hk hd hn h4 hb.symm hl hc ha (λ h0=>by simp at h0) h
   exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,r9,g6],by rw[e,kq]⟩) id⟩
lemma gz {R:ℕ->ℕ}(hR:RR R){F:ℕ->ℕ->ℕ->ℕ->Y W->J}(hF:∀ {R':ℕ->ℕ},RR R'->∀ (k t z:ℕ) (v:Y W) (S:I ℕ),F k t v.length z v=false->StOk P T l k t z v S->uv R' v->∀ k'≤ k,¬ Min R' m T k' t S){k t z y:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(a1:uv R v)(hlen:2≤ v.length)(h:mv F l m g k t z v.length (d7 (pos' t) l v) (f9 (pos' t) v) v y=false):∀ k'≤ k,Min R m T k' t S->(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S))->False:=by
 intro k' hk hm hy;obtain⟨hA,hN⟩:=qq F l m g k t z v.length (d7 (pos' t) l v) (f9 (pos' t) v) v y h;have q0:=hs.rep.card
 have q6:∀ {R':ℕ->ℕ} {v r:Y W} {o:ℕ},uv R' v->(∀ w∈r,(w.s=o∧w.r=0)∨w∈v)->uv R' r:=by
  intro R' v r o hv hr w hw
  rcases hr w hw with ⟨_,h⟩|h
  · exact A6 h
  · exact hv w h
 have q7:∀ {R':ℕ->ℕ} {v r:Y W} {a:W},uv R' v->(∀ w∈r,w=i0 l m a∨w∈v)->uv R' r:=by
  intro R' v r o hv hr w hw
  rcases hr w hw with h|h
  · exact A6 (by rw[h];rfl)
  · exact hv w h
 have q3:∀ {k0:ℕ} {d:J} {a b:ℕ} {S1:I ℕ},k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->False:=by
  intro k0 d a b S1 hk' hb hl;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
  obtain⟨z',r,hf,b0,h0⟩:=bg X hs hm (by omega) rfl rfl (NK.sizeB q0 hm hk hb hl hy) hb hl (λ h xs hp a c ha hc hax hcy hxs=>by
   subst hxs;refine fg hp (C4 ha) (C4 hc) ?_ ?_
   · intro e;have:a.s=c.s:=congrArg V_meta_125270__k14.X.s e;exact hb.1 (by rw[<-hax,<-hcy,this])
   · by_contra hc';push Not at hc';obtain⟨_,U,_,_,q8⟩:=hb;have g1:a.r≠0:=λ e=>hc'.1 (by change Nat.beq a.r 0=true;rw[e];rfl);have g2:c.r≠0:=λ e=>hc'.2 (by change Nat.beq c.r 0=true;rw[e];rfl);have h1:a.r=R a.s:=(a1 a ha).resolve_left g1;have h2:c.r=R c.s:=(a1 c hc).resolve_left g2;rw[<-hax,<-hcy] at q8
     exact hR _ _ _ (by rw[<-h1];exact g1) (by rw[<-h2];exact g2) q8) hA
  exact hF hR _ _ _ _ _ hf b0 (q6 a1 h0) k0 (by simpa using hk) (hb.min hl hm.2)
 classical
 let R1:ℕ->ℕ:=λ x=>if x∈S then 3 else 0
 have v2:RR R1:=by
  intro d' x y hx hy q8;have z0:x∈S:=by by_contra h';simp[R1,h'] at hx
  have b1:y∈S:=by by_contra h';simp[R1,h'] at hy
  simp only[Al,R1,if_pos z0,if_pos b1] at q8
  cases d'<;>simp at q8
 have h5:∀ d' x y,(R1 x=0∨R1 y=0)->Al R1 d' x y:=by intro d' x y hxy;unfold Al;rcases hxy with h|h<;>rw[h]<;>cases d'<;>simp
 have a2:uv R1 (frz v):=by intro w hw;right;obtain⟨w0,x1,rfl⟩:=bf hw;have x2:w0.s∈S:=hs.rep.mem.2 ⟨w0,x1,rfl⟩;simp[R1,x2]
 rcases jg k' t S hm (by omega) with
  ⟨k0,d,a,b,S1,rfl,hb,hl⟩|⟨k0,t0,a,d,c,S1,S2,rfl,rfl,hu,hb,hl⟩ |
  ⟨k0,t0,a,a',d,S1,S2,S3,rfl,rfl,hu,hne,hu',hb,hl⟩
 · exact q3 rfl hb hl
 · obtain⟨k,rfl⟩:∃ j,k=j+2:=⟨k - 2,by omega⟩;have q1:=hb.live hl;have h4:a^^^m∉S:=λ h=>hu.fresh q1 hm.2 (b4 _ _ (by simpa using h))
   have v3:a0 m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S1:Set ℕ))):=by
    intro q u hu' hq hqt hsol;refine hm.2 (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (b4 _ _ (by simpa using hu.sub.1)) (hsol.widen ?_));rintro x ((hx|hx)|hx)
    · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
      exact A5 (A6 h9)
    · have q5:=hu.sub.2 hx;simp only[A4] at q5
      rcases q5 with rfl|q5
      · exact A6 rfl
      · exact A5 (A6 q5)
    · exact A5 (A5 hx)
   have f2:R1 (a^^^m)=0∨R1 c=0:=A6 (by simp[R1,h4])
   rcases dn h5 f2 hb hl v3 with hl'|⟨k1,d',x,y,S1',hk1,hx,b1,f,hl1'⟩
   · have f:Bi R1 d (a^^^m) c S1 S2:=by
      obtain⟨c4,U,e1,e2,_⟩:=hb;exact⟨c4,U,e1,e2,h5 _ _ _ (A6 (by simp[R1,h4]))⟩
     have a4:=hs.frz;obtain⟨wa,u4,rfl⟩:=a4.rep.mem.1 hu.sub.1;have h2:=hN t0 rfl;obtain⟨z1,r1,h3,n,q2⟩:=t9 X (k:=k+1) a4 hm (by omega) (km v).symm (NK.sizeU q0 hm hk hu q1 hy) hu q1 u4 (by omega) h2;have h6:Min R1 m T (k0+1) t0 S1:=⟨f.live hl',(hu.min q1 hm.2).2⟩;obtain⟨y1,c3,v1⟩:=m5 X n h6 (by omega);have h3:=(c3 _).symm.trans h3;beta_reduce at h3;rw[Bool.cond_eq_ite] at h3
     split_ifs at h3 with hf2
     rw[Bool.not_eq_true] at hf2
     obtain⟨z',r,hf,b0,h0⟩:=bg X n h6 (by omega) rfl rfl (NK.sizeB n.rep.card h6 (by omega) f hl' v1) f hl' (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact A6 (fi (by rw[List.map_map];simpa[Function.comp_def,x3] using n.rep.1) hp (C4 ha) hax (C4 hc) (λ e=>f.1 (by rw[<-hcy,<-e];rfl)))) hf2
     exact hF v2 _ _ _ _ _ hf b0 (q6 (q7 a2 q2) h0) k0 (by simpa using hk) (f.min hl' h6.2)
   · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
     have c0:y∈S:=by by_contra h';simp[R1,h'] at b1
     obtain⟨S',f0,u1⟩:=v8 hu h4 (λ e=>h4 (e ▸ h9)) (λ e=>h4 (e ▸ c0)) f hl1';exact q3 (by omega) f0 u1
 · obtain⟨k,rfl⟩:∃ j,k=j+3:=⟨k - 3,by omega⟩;have q1:=hb.live hl;have a3:=hu'.live q1;have h4:a^^^m∉S:=λ h=>hu.fresh a3 hm.2 (b4 _ _ (by simpa using h));have c2:a'^^^m∉S1:=λ h=>hu'.fresh q1 (hu.min a3 hm.2).2 (b4 _ _ (by simpa using h))
   have c1:a'^^^m∉S:=by
    intro h0
    have u3:a'^^^m≠a:=by intro eq;apply hne;have:=congrArg (·^^^m) eq;rw[Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at this;exact this
    obtain⟨U,eS,w1⟩:=hu;rw[eS,A4] at h0
    rcases h0 with h1|h1
    · exact u3 h1
    · exact c2 (by rw[w1];simp[h1])
   have v4:a0 m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S2:Set ℕ))):=by
    intro q u hu1 hq hqt hsol
    refine hm.2 (q+2) (u+2) (by omega) (by omega) (by omega)
     (.un (a:=a) (b4 _ _ (by simpa using hu.sub.1))
      (.un (a:=a') (by
       have h1:=hu.sub.2 hu'.sub.1;simp only[A4] at h1
       rcases h1 with rfl|h1
       · exact A6 rfl
       · exact A5 (b4 _ _ (by simpa using h1))) (hsol.widen ?_)))
    rintro x ((hx|hx)|hx)
    · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
      exact A5 (A5 (A6 h9))
    · have h8:=hu'.sub.2 hx;simp only[A4] at h8
      rcases h8 with rfl|h8
      · exact A6 rfl
      · have h7:=hu.sub.2 h8;simp only[A4] at h7
        rcases h7 with rfl|h7
        · exact A5 (A6 rfl)
        · exact A5 (A5 (A6 h7))
    · exact A5 (A5 (A5 hx))
   have f2:R1 (a^^^m)=0∨R1 (a'^^^m)=0:=A6 (by simp[R1,h4])
   rcases dn h5 f2 hb hl v4 with hl'|⟨k1,d',x,y,S2',hk1,hx,b1,hb2,hl2'⟩
   · have f:Bi R1 d (a^^^m) (a'^^^m) S2 S3:=by
      obtain⟨c4,U,e1,e2,_⟩:=hb;exact⟨c4,U,e1,e2,h5 _ _ _ (A6 (by simp[R1,h4]))⟩
     have a4:=hs.frz;obtain⟨wa,u4,rfl⟩:=a4.rep.mem.1 hu.sub.1;have h2:=hN (t0+1) rfl;obtain⟨z1,r1,h3,n,q2⟩:=t9 X (k:=k+2) a4 hm (by omega) (km v).symm (NK.sizeU q0 hm hk hu a3 hy) hu a3 u4 (by omega) h2;have h6:Min R1 m T (k0+2) (t0+1) S1:=⟨hu'.live (f.live hl'),(hu.min a3 hm.2).2⟩;obtain⟨y1,c3,v1⟩:=m5 X n h6 (by omega);have h3:=(c3 _).symm.trans h3;beta_reduce at h3;rw[Bool.cond_eq_ite] at h3
     split_ifs at h3 with hf2
     obtain⟨wa',hwa',rfl⟩:=n.rep.mem.1 hu'.sub.1;obtain⟨z2,r2,b2,q4,u2⟩:=t9 X (k:=k+1) n h6 (by omega) rfl (NK.sizeU n.rep.card h6 (by omega) hu' (f.live hl') v1) hu' (f.live hl') hwa' (by omega) h3;have b3:Min R1 m T (k0+1) t0 S2:=⟨f.live hl',(hu'.min (f.live hl') h6.2).2⟩;obtain⟨y2,w2,z3⟩:=m5 X q4 b3 (by omega);have b2:=(w2 _).symm.trans b2;beta_reduce at b2
     obtain⟨z',r,hf,b0,h0⟩:=bg X q4 b3 (by omega) rfl rfl (NK.sizeB q4.rep.card b3 (by omega) f hl' z3) f hl' (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact A6 (fk (by rw[List.map_map];simpa[Function.comp_def,x3] using q4.rep.1) hp (C4 ha) hax (C4 hc) hcy)) b2
     exact hF v2 _ _ _ _ _ hf b0 (q6 (q7 (q7 a2 q2) u2) h0) k0 (by simpa using hk) (f.min hl' b3.2)
   · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
     have c0:y∈S:=by by_contra h';simp[R1,h'] at b1
     obtain⟨S1',hb1',hl1'⟩:=v8 hu' c2 (λ e=>c1 (e ▸ h9)) (λ e=>c1 (e ▸ c0)) hb2 hl2';obtain⟨S',f0,u1⟩:=v8 hu h4 (λ e=>h4 (e ▸ h9)) (λ e=>h4 (e ▸ c0)) hb1' hl1';exact q3 (by omega) f0 u1
theorem jk : ∀ (fuel:ℕ) {R:ℕ->ℕ},RR R->∀ (k t z:ℕ) (v:Y W) (S:I ℕ),dd l m g fuel k t v.length z v=false->StOk P T l k t z v S->uv R v -> ∀ k'≤ k,¬ Min R m T k' t S:=by
 intro fuel
 induction fuel with
 | zero =>intro R _ k t z v S h hs _ k' hk hm;change f5 (pos t) l (k+1 - t) v.length v=false at h;rw[w8,e9 X hs hm hk] at h;exact Bool.noConfusion h
 | succ fuel ih =>
  intro R hR k t z v S h hs hcod k' hk hm;change(@Bool.rec (λ_=>J) (fw t l (k+1 - t) v.length v (λ o tw2 y=>mv (dd l m g fuel) l m g k t z v.length o tw2 v y)) (f5 (pos t) l (k+1 - t) v.length v) (Nat.ble v.length 1):J)=false at h;rw[bR,w8] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw[h0,B1,e9 X hs hm hk] at h;exact Bool.noConfusion h
  | false =>
   rw[h0,cond_false] at h
   have d:2≤ v.length:=by by_contra hc;rw[C1 (by omega)] at h0;simp at h0
   obtain⟨y,e,f⟩:=m5 X hs hm hk;have hy:=(e _).symm.trans h;beta_reduce at hy;exact gz X hR (λ hR'=>ih hR') hs hcod d hy k' hk hm f
end sound
lemma NK.toR {m T k t:ℕ}{S:I ℕ}(h:NK Z0 m T k t S):NK R m T k t S :=
 ⟨λ d a b S1 k0 e hb hl=>h.1 d a b S1 k0 e (hb.rel λ d a b _=>rs d a b) (hl.rel λ d a b _=>rs d a b),
  λ a S1 k0 t0 e e' hu hl=>h.2 a S1 k0 t0 e e' hu (hl.rel λ d a b _=>rs d a b)⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma dy {R:ℕ->ℕ}(hR:RR R)(h8:∀ d a b,(R a=0∨R b=0)->Al R d a b){K:ℕ}{f:ℕ->ℕ->ℕ->ℕ->Y W->J}(hF:∀ (k t z:ℕ) (v:Y W) (S:I ℕ),f k t v.length z v=false->StOk P T l k t z v S->(∀ w∈v,w.r=R w.s) -> ∀ n≤ k,LiveGt R (l5 v) m T n t S->a0 m T n t (C m ({x|R x≠0}∪(S:Set ℕ)))->False){k t z y:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(h3:∀ w∈v,w.r=R w.s)(h6:2≤ v.length){n:ℕ}(hk:n≤ k)(hl:LiveGt R (l5 v) m T n t S)(h0:a0 m T n t (C m ({x|R x≠0}∪(S:Set ℕ))))(hy:y=0∨(y=1∧v.length+t=k∧NK Z0 m T n t S))(h2:mv (dd l m g K) l m g k t z v.length (d7 (pos' t) l v) (f9 (pos' t) v) v y=false)(h1:∀ (k0:ℕ) (d:J) (a b:ℕ) (S1:I ℕ),n=k0+1->R a≠0->R b≠0->l5 v< op d a b -> Bi Z0 d a b S S1->Live Z0 m T k0 t S1 -> ∃ z' r,f (k - 1) t r.length z' r=false∧StOk P T l (k - 1) t z' r S1∧∀ w∈r,(w.s=op d a b∧w.r=0)∨w∈v):False:=by
 have h7:Min Z0 m T n t S:=⟨hl.toZ0,h0.mono (v6 G3)⟩
 rcases th hR h8 hl h0 with hlR|⟨k0,d,a,b,S1,rfl,ha,hb',hlt,hb,hl1⟩
 · exact gz X hR (λ hR'=>jk X K hR') hs (λ w hw=>A5 (h3 w hw)) h6 h2 n hk ⟨hlR,h7.2⟩ (hy.imp id λ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 · obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;obtain⟨z',r,hf,q0,h4⟩:=h1 k0 d a b S1 rfl ha hb' hlt hb hl1.toZ0
   have h9:R (op d a b)=0:=by
    by_contra hne;refine h0 k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen λ x hx=>?_);have e:=hb.sub.2.2 hx;simp only[A4] at e
    rcases e with rfl|e
    · exact A6 (A6 hne)
    · exact A6 (A5 e)
   have h5:l5 r≤ op d a b:=kp λ w hw hr0=>by
    rcases h4 w hw with ⟨e1,_⟩|hwv
    · omega
    · have q4:w.s≤ l5 v:=gy hwv hr0;omega
   refine hF _ _ _ _ _ hf q0 ?_ k0 (by simpa using hk) (hl1.mono h5) ?_
   · intro w hw
     rcases h4 w hw with ⟨e1,e2⟩|h
     · rw[e1,e2,h9]
     · exact h3 w h
   · intro q u hu' hq hqt hs';refine h0 (q+1) u hu' (by omega) (by omega) (.bi (d:=d) (a:=a) (b:=b) (A6 (A5 hb.sub.1)) (A6 (A5 hb.sub.2.1)) (hs'.widen ?_));rintro x ((hx|hx)|hx)
     · exact A5 (A6 (A6 hx))
     · have e:=hb.sub.2.2 hx;simp only[A4] at e
       rcases e with rfl|e
       · exact A6 rfl
       · exact A5 (A6 (A5 e))
     · exact A5 (A5 hx)
lemma or_false' {a b:J}(h:(@Bool.rec (λ_=>J) b true a:J)=false):a=false∧b=false:=by
 clear X
 cases a<;>simp_all
theorem gx {R:ℕ->ℕ}(hR:RR R)(h4:∀ d a b,(R a=0∨R b=0)->Al R d a b){K:ℕ}:∀ (fuel k t z:ℕ) (v:Y W) (S:I ℕ), b6 l m g K fuel k t v.length z v=false->StOk P T l k t z v S->(∀ w∈v,w.r=R w.s) -> ∀ k'≤ k,LiveGt R (l5 v) m T k' t S->a0 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))->False:=by
 intro fuel
 induction fuel with
 | zero =>intro k t z v S h hs _ k' hk hl hmW;change f5 (pos t) l (k+1 - t) v.length v=false at h;have f:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (v6 G3)⟩;rw[w8,e9 X hs f hk] at h;exact Bool.noConfusion h
 | succ fuel ih =>
  intro k t z v S h hs hcod k' hk hl hmW
  change(@Bool.rec (λ_=>J) (fw t l (k+1 - t) v.length v (λ o tw2 y=>@Bool.rec (λ_=>J) (mv (dd l m g K) l m g k t z v.length o tw2 v y) true
    (dv (l5 v) (b6 l m g K fuel (k - 1) t) (pos t) m g (k - t - y) v.length o tw2 z v js))) (f5 (pos t) l (k+1 - t) v.length v) (Nat.ble v.length 1):J)=false at h
  rw[bR,w8] at h
  cases h0:Nat.ble v.length 1 with
  | true =>have f:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (v6 G3)⟩;rw[h0,B1,e9 X hs f hk] at h;exact Bool.noConfusion h
  | false =>
   rw[h0,cond_false] at h
   have h1:2≤ v.length:=by by_contra hc;rw[C1 (by omega)] at h0;simp at h0
   have f:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (v6 G3)⟩;obtain⟨y,h3,h2⟩:=m5 X hs f hk;have hy:=(h3 _).symm.trans h;beta_reduce at hy;obtain⟨h7,h8⟩:=or_false' X hy;refine dy X hR h4 ih hs hcod h1 hk hl hmW h2 h8 λ k0 d a b S1 hk' ha hb' hlt hb hl1=>?_;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;have n:=hs.rep.card
   exact qs X hs f (by omega) rfl rfl (NK.sizeB n f hk hb hl1 h2) hb hl1 hlt (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs;have h5:wa.r≠0:=by rw[hcod wa hwa,hax];exact ha
    have h6:wc.r≠0:=by rw[hcod wc hwc,hcy];exact hb'
    exact mf hp (eu (C4 hwa) (al h5)) (eu (C4 hwc) (al h6)) (λ e=>hb.1 (by rw[<-hax,<-hcy];exact congrArg V_meta_125270__k14.X.s e))) h7
end sound
def rawP : List ℕ:=[0x3fffdfffeffff0000380001c0000e000070000380001c0000e000070000380001c0000e000070000380001c0000e0000700000000000038001c000e000700038001c000e000700038001c000e000700038001c000e000700038001c000e0007000000000000000000000000000000000000000000000000000000000000000000003ffffdffffefffff00000003f,0xffff7fff80000000000000000c00006000030000180000c00006000030000180000c00006000030000180000c0000600003000018000000000003c001e000f00078003c001e000f00078003c001e000f00078003c001e000f00078003c001e000f00078000000000000000000000000000000000000000000000003ffffdffffefffff7ffff8000000000000000000000fc0,0x7fffbfffdfffe00000000000000000000000070000380001c0000e000070000380001c0000e000070000380001c0000e000070000380001c0000e000000000001c000e000700038001c000e000700038001c000e000700038001c000e000700038001c000e000700038000000000000000000000000000000001ffffefffff7ffff800000000000000000000000000000000000000003f000,0x1fffeffff000000000000000000000000000000000000180000c00006000030000180000c00006000030000180000c00006000030000180000c0000600003000000000001e000f00078003c001e000f00078003c001e000f00078003c001e000f00078003c001e000f00078003c0000000000001ffffefffff7ffffbffffc0000000000000000000000000000000000000000000000000000000fc0000,0x3fffdfffeffff7fffbfffc00000000000000000000000000000000000000000003e0001f0000f80007c0003e0001f0000f80007c0003e0001f0000f80007c0003e0001f0000f80007c000000000002000100008000400020001000080004000200010000800040002000100008000400020001000080004000000003ffffc000000000000000000000000000000000000000000000000000000000000000000000000003f000000,0x7fffbfffdfffeffff7fff80000000000000000000000000000000000000000000000000000000000000007c0003e0001f0000f80007c0003e0001f0000f80007c0003e0001f0000f80007c0003e0001f0000f800000000000040002000100008000400020001000080004000200010000800040002000100008000400020001000080007ffff8000000000000000000000000000000000000000000000000000000000000000000000000000000fc0000000,0x7fff800000000000000003fffc00000000000000001fffe0000000000000000000000421002108010840084200421002108010840084200421002108010840084200421002108010840084200000000000204810240812040902048102408120409020481024081204090204810240812040902048102408120409000000000000000000000000003ffffc00000000000000000000000000000007ffff80000000000fffff041041041,0xffff00003fffc000000007fff8000000000000000a40005200029000148000a40005200029000148000a40005200029000148000a400052000290001480000000006001300098004c0026001300098004c0026001300098004c0026001300098004c0026001300098004c0027ffffbffffc000000000000000000000000000000000000000000000000000000000000001ffffe00000082082082,0xffff000000000000000007fff8000000000000000000000000000000000000000000ffff08400842004210021080108400842004210021080108400842004210021080108400842004210021080100000000004480224011200890044802240112008900448022401120089004480224011200890044802240112008900000000000000000000007ffff80000000000000007ffff80000000000fffff000000000000000000000104104104,0x1fffe00000000000000000ffff000000000000000000000000000000ffff000000001fffe000010809084048420242101210809084048420242101210809084048420242101210809084048420242101200000000008800440022001100088004400220011000880044002200110008800440022001100088004400220011000000000000000000fffff0000000000000000fffff000000000000000000000000000000000000000000208208208,0x3fffc00000000000000001fffe0000000000000000000000000000000000000000003fffc00000000210021080108400842004210021080108400842004210021080108400842004210021080108400842004000000000111008880444022201110088804440222011100888044402220111008880444022201110088804440222000000000001ffffe0000000000000001ffffe0000000000000001ffffe00000000000000000000000000410410410,0x7fff800000000000000003fffc00000000000000001fffe00007fff80000000000000000000000000000042140210a01085008428042140210a01085008428042140210a01085008428042140210a0108500842800000000000022001100088004400220011000880044002200110008800440022001100088004400220011000880044000000000000000000000000000000000000000000000003ffffc0000000000000003ffffc0000000000820820820]
def xw (e:ℕ × ℕ):ℕ:=rawP.getD e.1 0|||rawP.getD e.2 0
def ad (E:List (ℕ × ℕ)):List ℕ:=rawP++E.map xw
def six : List (ℕ × ℕ):=[]
def uh : List ℕ:=ad six
def FPM : ℕ:=2 ^ 36 - 1
def xu : ℕ:=2 ^ NN - 1
def TG : ℕ:=0x7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7ffffbffffdffffefffff7ffffbffffdffffefffff7ffffbffffdffffefffff7ffffbffffdffffefffff08275cd63
def KL : List ℕ:=[0x38001c000e000700038001c000e000700038001c000e000700038001c000e00070003bfffdfffeffff0000380001c0000e000070000380001c0000e000070000380001c0000e0000700003bffffdffffefffff00000003f,0x3c001e000f00078003c001e000f00078003c001e000f00078003c001e000f0ffff7fff801e000f000780000c00006000030000180000c00006000030000180000c3ffffdffffefffff7ffff8000600003000018000000fc0,0x1c000e000700038001c000e000700038001c000e00070003807fffbfffdfffe038001c000e000700038000070000380001c0000e000070000381ffffefffff7ffff800380001c0000e000070000380001c0000e000003f000,0x1e000f00078003c001e000f00078003c001e000f001fffeffff1e000f00078003c001e000f00078003c0000180000c01ffffefffff7ffffbffffc006000030000180000c00006000030000180000c000060000300000fc0000,0x2000100008000400020003fffdfffeffff7fffbfffc80004000200010000800040002000100008000400003e003ffffc0f80007c0003e0001f0000f80007c0003e0001f0000f80007c0003e0001f0000f80007c0003f000000,0x7fffbfffdfffeffff7fffa0001000080004000200010000800040002000100008000400020001000080007ffffbe0001f0000f80007c0003e0001f0000f80007c0003e0001f0000f80007c0003e0001f0000f8000fc0000000,0x20481024081204097fff81024081204090204bfffc08120409020481025fffe040902048102408120409042100210801084008420042103ffffc10840084200421002108010840084207ffff82108010840fffff041041041,0x6001300098004c0026001300098004c0026001300098004ffff60013fffd8004c0027fffb00098004c0027ffffbffffc0029000148000a40005200029000148000a40005200029000148000a4000521ffffe00148082082082,0x448022401120ffff044802240112008907fff8224011200890044802240112008900448022401120ffff0840084200421002108017ffff84200421002108017ffff84200421002fffff084008420042100210801104104104,0x88004401fffe11000880044002200ffff088004400220011000880044002200ffff088004401fffe11001080908404842024fffff1080908404842024fffff108090840484202421012108090840484202421012208208208,0x11103fffc44402220111008881fffe2220111008880444022201110088804440222011103fffc4440222021002108011ffffe4200421002108011ffffe4200421002108011ffffe42004210021080108400842004410410410,0x7fff801100088004400223fffc00880044002200111fffe00447fff80110008800440022001100088004442140210a01085008428042140210a010850084280421403ffffd0850084280421403ffffd0850084280820820820]
def ag1 : List ℕ->ℕ->ℕ:=@List.rec _ (λ_=>ℕ->ℕ) (λ_=>0) (λ k _ ih Z=>Nat.lor (@Bool.rec (λ_=>ℕ) 0 k (Nat.beq (Nat.land Z 1) 1)) (ih (Nat.shiftRight Z 1)))
def kz (Z:Nat):Nat:=ag1 KL Z
def lz (Z:ℕ):ℕ:=Nat.land AA (Nat.xor (kz Z) xu)
def fz (Z:ℕ):ℕ:=Nat.land FPM (Nat.xor (kz Z) xu)
def mz (Z:ℕ):ℕ:=Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z:ℕ):ℕ:=Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xt : AA&&&TG=AA:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xz : TG< 2 ^ NN:=by decide +kernel
lemma dt (Z i:ℕ)(h:(lz Z).testBit i=true):Lg NN (mz Z) (tz Z) i∧AA.testBit i=true:=by
 have hA:AA.testBit i=true:=by simp only[lz,nl,A3,B3] at h;exact h.1
 have hT:TG.testBit i=true:=by have:=congrArg (λ x=>x.testBit i) xt;simp[hA] at this;exact this
 have m1:(mz Z).testBit i=true:=by simp[mz,no,h]
 have m2:(mz Z).testBit (NN+i)=true:=by simp only[mz,no,C8,Nat.shiftLeft_eq,E2];right;change(lz Z <<< NN).testBit (NN+i)=true;rw[Nat.testBit_shiftLeft];simp[h]
 refine⟨⟨m1,m2,?_,?_⟩,hA⟩
 · simp only[tz,nl,A3,hT,m1];rfl
 · simp only[tz,nl,A3];rw[K1 (lt_of_lt_of_le xz (Nat.pow_le_pow_right (by omega) (by omega)))];rfl
def bl (w o:ℕ)(s:ℕ × ℕ):Bool := Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) 0||Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ra : uh.all (λ w=>il.all (bl w 0)&&iq.all (bl w NN))=true:=by decide +kernel
lemma cu {w o:ℕ}{s:ℕ × ℕ}(h:bl w o s=true){i j:ℕ}(e:s.1< i)(f:i< s.2)(k:s.1< j)(n:j< s.2) : w.testBit (o+i)=w.testBit (o+j):=by
 have d:∀ i,s.1< i->i< s.2->w.testBit (o+i)=((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1):=by intro i e f;rw[H9,C9,show o+s.1+1+(i - s.1 - 1)=o+i by omega];simp[show i - s.1 - 1< s.2 - s.1 - 1 by omega]
 rw[d i e f,d j k n];simp only[bl,E2,G6] at h
 rcases h with h|h<;>rw[h]
 · simp
 · rw[Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one];simp[show i - s.1 - 1< s.2 - s.1 - 1 by omega,show j - s.1 - 1< s.2 - s.1 - 1 by omega]
lemma mr {w:ℕ}(d:w∈uh)(Z:ℕ):cz (lz Z) (w&&&mz Z):=by
 have h:=E4.1 ra w d;simp only[B3,E4] at h;refine⟨λ i j hij h1 h2=>?_,λ i j hij h1 h2=>?_⟩<;>obtain⟨s,hs,a1,a2,a3,a4⟩:=hij
 · have:=cu (h.1 s hs) a1 a2 a3 a4;simp only[Nat.zero_add] at this;rw[A3,A3,this,(dt Z i h1).1.1,(dt Z j h2).1.1]
 · have:=cu (h.2 s hs) a1 a2 a3 a4;rw[A3,A3,this,(dt Z i h1).1.2.1,(dt Z j h2).1.2.1]
noncomputable section
def pL (L:List ℕ):ℕ:=@List.rec _ (λ_=>ℕ) 0 (λ d _ ih=>Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma ks (d:ℕ)(L:Y ℕ):pL (d :: L)=2 ^ 5*pL L+d:=by change(pL L <<< 5)+d=_;rw[Nat.shiftLeft_eq];ring
lemma ve (L:Y ℕ):pL L=pk L.length (λ j=>L.getD j 0):=by
 induction L with
 | nil=>simp[pL,pk]
 | cons d L ih =>rw[ks,ih,pk,pk,G4,Finset.sum_range_succ',Finset.mul_sum];simp only[Nat.mul_zero,pow_zero,mul_one,List.getD_cons_zero,List.getD_cons_succ];congr 1;refine Finset.sum_congr rfl λ j _=>?_;rw[show 5*(j+1)=5*j+5 by ring,pow_add];ring
lemma qy {L:Y ℕ}(h:∀ d∈L,d≤ 1):∀ i,(pL L).testBit i=true ↔ (i % 5=0∧i / 5< L.length∧L.getD (i / 5) 0=1):=by
 induction L with
 | nil=>intro i;simp[pL]
 | cons d L ih =>
  intro i;have hd:=h d (by simp);have ih:=ih λ x hx=>h x (by simp[hx]);rw[ks,H4 _ (by omega)]
  split_ifs with hi
  · have:i / 5=0:=by omega
    rw[this]
    rcases G9 i with rfl|hp
    · interval_cases d<;>simp
    · constructor
      · intro hb;have:d.testBit i=false:=K1 (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)));rw[this] at hb;simp at hb
      · intro hb;omega
  · rw[ih,show i / 5=(i - 5) / 5+1 by omega];simp only[G4,List.getD_cons_succ];constructor
    · rintro ⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
    · rintro ⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
lemma kt {L:Y ℕ}(h:∀ d∈L,d≤ 1):cf L.length (pL L):=λ i hi=>by
 have:=(qy h i).1 hi;exact⟨this.1,this.2.1⟩
def am (b:Bool):ℕ:=bif b then 1 else 0
def uc (l:ℕ)(P:List ℕ)(s:ℕ):W:=ud l s (pL (P.map λ n=>am (Nat.beq (Nat.land s n) 0))) (pL (P.map λ n=>am (Nat.beq (Nat.land s n) n))) (Nat.lor (pL (P.map λ n=>am (Nat.beq (Nat.land s n) 0))) (pL (P.map λ n=>am (Nat.beq (Nat.land s n) n)))) 3
lemma qp (l:ℕ)(P:Y ℕ)(s:ℕ):SpOk l (uc l P s):=mc l _ _ _ _ _
lemma wy (l:ℕ)(P:Y ℕ)(s:ℕ):WOk P (uc l P s):=by
 have e:∀ f:ℕ->J,∀ d∈P.map (λ n=>am (f n)),d≤ 1:=by intro f d hd;simp only[D3] at hd;obtain⟨n,_,rfl⟩:=hd;cases f n<;>simp[am]
 have bt:∀ f:ℕ->J,∀ j< P.length,(pL (P.map λ n=>am (f n))).testBit (5*j)=true->f (P.getD j 0)=true:=by
  intro f j hj h;have h:=((qy (e f) _).1 h).2.2;rw[show 5*j / 5=j by omega,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj] at h;rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];simp at h⊢
  cases hf:f P[j]<;>simp[am,hf] at h⊢
 refine⟨?_,?_,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
 · have:=kt (e λ n=>Nat.beq (Nat.land s n) 0);rwa[G0] at this
 · have:=kt (e λ n=>Nat.beq (Nat.land s n) n);rwa[G0] at this
 · exact A2 (bt (λ n=>Nat.beq (Nat.land s n) 0) j hj h)
 · exact A2 (bt (λ n=>Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def az (o:W)(v:List W):List W:=@List.rec _ (λ_=>List W) [o] (λ w t ih=>@Bool.rec (λ_=>List W) (w :: ih) (@Bool.rec (λ_=>List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def fy (l:ℕ)(P:List ℕ)(m:ℕ)(L:List ℕ):List W:=@List.rec _ (λ_=>List W) [] (λ w _ ih=>@Bool.rec (λ_=>List W) (@Bool.rec (λ_=>List W) (az (uc l P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v:List W):(List W->Bool)->Bool:=@List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w _ ih h=>st w.s λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>ih λ r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN,w.sp1⟩ :: r)) v
def y8 (d:Bool)(l:ℕ)(v:List W):ℕ->(List W->Bool)->Bool:=@List.rec _ (λ_=>ℕ->(List W->Bool)->Bool) (λ c h=>@Bool.rec (λ_=>Bool) false (h []) (Nat.beq c l)) (λ w t ih c h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true (st (Nat.lor c (sp d l w.s)) λ c=>ih c λ r=>h (w :: r))) v
def jx (v:List W):ℕ:=@List.rec _ (λ_=>ℕ) 0 (λ w _ ih=>Nat.add w.c ih) v
def MM : ℕ:=674
def hb (H x:ℕ):Bool:=Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def w7 (H:ℕ)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a r ih=>@Bool.rec (λ_=>Bool) ih true (r6 (λ x=>@Bool.rec (λ_=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def ur (l m g K H ph k t n z:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) (fw t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (mv (dd l m g K) l m g k t z n o tw2 v y) (Nat.beq ph 1)) true (t8 (b6 l m g K K (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v (λ h xs=>w7 H h (fs xs))))) true (Nat.ble n 1)
def qj (p:ℕ)(v:List W):Bool:=@Bool.rec (λ_=>Bool) (@List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def rp (l m g B K t p H ph:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) false ((λ n=>@Bool.rec (λ_=>Bool) false (c7 (λ n z r=>ur l m g K H ph K t n z r) g n (λ h=>h v) (Nat.sub B (jx v))) (Nat.ble n (Nat.sub (Nat.succ K) t))) (tx v)) (qj p v)
end
lemma qf (v:Y W):∀ h,frc v h=h v:=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>intro h;change st w.s (λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>frc v λ r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN,w.sp1⟩ :: r))=_;simp only[v5];rw[ih]
lemma ei {d:J}{l:ℕ}{v:Y W}:∀ {c:ℕ} {h:Y W->J},(∀ i,c.testBit i=true->l.testBit i=true)->y8 d l v c h=false -> ∀ r,r.Sublist v->(∀ i,l.testBit i=true->c.testBit i=true∨(cov d l r).testBit i=true)->h r=false:=by
 induction v with
 | nil =>
  intro c h hcl hh r hr hcov;have t:=List.sublist_nil.1 hr;subst t
  have k:Nat.beq c l=true:=by
   rw[G6];apply A7;intro i
   cases e:l.testBit i with
   | false =>
    cases n:c.testBit i with
    | false=>rfl
    | true=>rw[hcl i n] at e;simp at e
   | true =>
    rcases hcov i e with h1|h1
    · exact h1
    · simp[cov] at h1
  change(@Bool.rec (λ_=>J) false (h []) (Nat.beq c l):J)=false at hh;rw[k] at hh;exact hh
 | cons w v ih =>
  intro c h hcl hh r hr hcov
  change(@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (y8 d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
   (st (Nat.lor c (sp d l w.s)) λ c=>y8 d l v c λ r=>h (w :: r)):J)=false at hh
  rw[bR,bR,v5] at hh
  cases h1:y8 d l v (Nat.lor c (sp d l w.s)) (λ r=>h (w :: r)) with
  | true=>rw[h1] at hh;simp at hh
  | false =>
   rw[h1,B2] at hh
   have f:∀ i,(cov d l v).testBit i=true->l.testBit i=true:=by intro i hi;obtain⟨w',_,hw'⟩:=(k5 _ _ _ _).1 hi;rw[b7,B3] at hw';exact hw'.1
   cases hr with
   | cons _ hr =>
    have:Nat.beq (Nat.lor c (cov d l v)) l=true:=by
     rw[G6];apply A7;intro i;rw[no,C8]
     cases e:l.testBit i with
     | false =>
      by_contra hc;rw[D2,E2] at hc
      rcases hc with h|h
      · rw[hcl i h] at e;simp at e
      · rw[f i h] at e;simp at e
     | true =>
      rcases hcov i e with h|h
      · rw[h];rfl
      · obtain⟨w',hw',h2⟩:=(k5 _ _ _ _).1 h;rw[(k5 d l i v).2 ⟨w',hr.subset hw',h2⟩];simp
    rw[this,B1] at hh;exact ih hcl hh r hr hcov
   | cons_cons _ hr =>
    rename_i r'
    refine ih (c:=Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
    · intro i hi;rw[no,C8,E2] at hi
      rcases hi with h|h
      · exact hcl i h
      · rw[b7,B3] at h;exact h.1
    · intro i hi;rw[no,C8,E2]
      rcases hcov i hi with h|h
      · exact A6 (A6 h)
      · change(Nat.lor (sp d l w.s) (cov d l r')).testBit i=true at h;rw[no,C8,E2] at h
        rcases h with h|h
        · exact A6 (A5 h)
        · exact A5 h
lemma lc (o w:W)(t:Y W):az o (w :: t)=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: az o t:=by
 change @Bool.rec (λ_=>Y W) (w :: az o t) (@Bool.rec (λ_=>Y W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)=_
 cases Nat.ble w.s o.s<;>cases Nat.beq o.s w.s<;>rfl
def Srt (v:List W):Prop:=v.Pairwise (λ a b=>b.s< a.s)
lemma ld {o:W}{v:Y W}(f:Srt v):Srt (az o v)∧(∀ w∈az o v,w=o∨w∈v) ∧ (∃ w∈az o v,w.s=o.s)∧∀ w∈v,w∈az o v:=by
 induction v with
 | nil=>exact⟨List.pairwise_singleton _ _,by simp[az],⟨o,by simp[az],rfl⟩,by simp⟩
 | cons x t ih =>
  have hp:=B8.1 f;obtain⟨i1,i2,i3,i4⟩:=ih hp.2;rw[lc]
  cases h1:Nat.ble x.s o.s with
  | true =>
   have k:=D9 h1
   cases h2:Nat.beq o.s x.s with
   | true=>exact⟨f,λ w hw=>A5 hw,⟨x,by simp,(A2 h2).symm⟩,λ w hw=>hw⟩
   | false =>
    have n:o.s≠x.s:=λ e=>by rw[e,F2] at h2;simp at h2
    refine⟨B8.2 ⟨λ w hw=>?_,f⟩,λ w hw=>by simpa using hw,⟨o,by simp,rfl⟩,λ w hw=>by simp at hw⊢;grind⟩
    simp only[A8] at hw
    rcases hw with rfl|hw
    · omega
    · have:=hp.1 w hw;omega
  | false =>
   have d:o.s< x.s:=by by_contra hc;rw[C1 (by omega)] at h1;simp at h1
   refine⟨B8.2 ⟨λ w hw=>?_,i1⟩,λ w hw=>?_,?_,λ w hw=>?_⟩
   · rcases i2 w hw with rfl|h
     · exact d
     · exact hp.1 w h
   · simp only[B2,A8] at hw⊢
     rcases hw with rfl|hw
     · simp
     · rcases i2 w hw with h|h<;>simp[h]
   · obtain⟨w,hw,e⟩:=i3;exact⟨w,by simp[hw],e⟩
   · simp only[B2,A8] at hw⊢
     rcases hw with rfl|hw
     · simp
     · exact A5 (i4 w hw)
lemma my (l:ℕ)(P:Y ℕ)(m:ℕ)(L:Y ℕ):Srt (fy l P m L)∧(∀ w∈fy l P m L,∃ x∈L,w=uc l P (x&&&m)) ∧ ∀ x∈L,x&&&m≠0->x&&&m≠m->∃ w∈fy l P m L,w.s=x&&&m:=by
 induction L with
 | nil=>exact⟨List.Pairwise.nil,by simp[fy],by simp⟩
 | cons y L ih =>
  obtain⟨i1,i2,i3⟩:=ih
  have e:fy l P m (y :: L)=bif Nat.beq (Nat.land y m) 0 then fy l P m L else bif Nat.beq (Nat.land y m) m then fy l P m L else az (uc l P (Nat.land y m)) (fy l P m L):=by
   change @Bool.rec (λ_=>Y W) (@Bool.rec (λ_=>Y W) (az (uc l P (Nat.land y m)) (fy l P m L)) (fy l P m L) (Nat.beq (Nat.land y m) m)) (fy l P m L) (Nat.beq (Nat.land y m) 0)=_
   cases Nat.beq (Nat.land y m) 0<;>cases Nat.beq (Nat.land y m) m<;>rfl
  have d:∀ w∈fy l P m L,∃ x∈y :: L,w=uc l P (x&&&m):=λ w hw=>by
   obtain⟨x,hx,e⟩:=i2 w hw;exact⟨x,by simp[hx],e⟩
  rw[e]
  cases h1:Nat.beq (Nat.land y m) 0 with
  | true =>
   refine⟨i1,d,λ x hx h2 h3=>?_⟩;simp only[A8] at hx
   rcases hx with rfl|hx
   · exact absurd (A2 h1) h2
   · exact i3 x hx h2 h3
  | false =>
   cases f:Nat.beq (Nat.land y m) m with
   | true =>
    refine⟨i1,d,λ x hx h2 h3=>?_⟩;simp only[A8] at hx
    rcases hx with rfl|hx
    · exact absurd (A2 f) h3
    · exact i3 x hx h2 h3
   | false =>
    obtain⟨j1,j2,j3,j4⟩:=ld (o:=uc l P (Nat.land y m)) i1;refine⟨j1,λ w hw=>?_,λ x hx h2 h3=>?_⟩
    · rcases j2 w hw with rfl|h
      · exact⟨y,by simp,rfl⟩
      · exact d w h
    · simp only[A8] at hx
      rcases hx with rfl|hx
      · exact j3
      · obtain⟨w,hw,e⟩:=i3 x hx h2 h3;exact⟨w,j4 w hw,e⟩
lemma fe {H:ℕ}{h:X->X->J}{e:Y X}(d:w7 H h e=false) : e.Pairwise (λ a b=>hb H (a.s+b.s)=true->h a b=false):=by
 induction e with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (w7 H h r) true
   (r6 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r):J)=false at d
  rw[bR] at d;rw[B8];constructor
  · intro b hbm hi
    have h1:r6 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r=false:=by
     revert d
     cases r6 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r<;>simp
    have h2:=k3 h1 b hbm;beta_reduce at h2;rw[bR] at h2;have h3:hb H (Nat.add a.s b.s)=true:=hi;rwa[h3,B1] at h2
  · apply ih;revert d;cases w7 H h r<;>simp
def mFull (M:List (ℕ × ℕ)):Bool:=(List.range MM).all (λ r=>M.any (λ p=>hb p.1 r))&&M.any (λ p=>Nat.beq p.2 1)
lemma wu (H x:ℕ):hb H x=hb H (x % MM):=by unfold hb;change Nat.beq ((H >>> (x % MM))&&&1) 1=Nat.beq ((H >>> (x % MM % MM))&&&1) 1;rw[Nat.mod_mod]
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma jy (hR:RR R)(h4:∀ d a b,(R a=0∨R b=0)->Al R d a b){K k t z:ℕ}{v:Y W}{S:I ℕ}{M:Y (ℕ × ℕ)}(hM:mFull M=true)(h:∀ p∈M,ur l m g K p.1 p.2 k t v.length z v=false)(hs:StOk P T l k t z v S)(h1:∀ w∈v,w.r=R w.s)(h3:l5 v=0){k':ℕ}(hk:k'≤ k)(hl:Live Z0 m T k' t S)(h6:a0 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))):False:=by
 simp only[mFull,B3,E4,K2,J9] at hM;obtain⟨q2,p0,h7,q5⟩:=hM
 have un:∀ p∈M,2≤ v.length∧fw t l (k+1 - t) v.length v (λ o tw2 y =>
   @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (mv (dd l m g K) l m g k t z v.length o tw2 v y) (Nat.beq p.2 1)) true
   (t8 (b6 l m g K K (k - 1) t) (pos' t) m g (k - t - y) v.length o tw2 z v (λ h xs=>w7 p.1 h (fs xs))))=false:=by
  intro p hp;have h:=h p hp
  change(@Bool.rec (λ_=>J) (fw t l (k+1 - t) v.length v (λ o tw2 y =>
   @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (mv (dd l m g K) l m g k t z v.length o tw2 v y) (Nat.beq p.2 1)) true
   (t8 (b6 l m g K K (k - 1) t) (pos t) m g (k - t - y) v.length o tw2 z v (λ h xs=>w7 p.1 h (fs xs))))) true (Nat.ble v.length 1):J)=false at h
  rw[bR,w8] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw[h0] at h;simp at h
  | false =>rw[h0,cond_false] at h;refine⟨?_,h⟩;by_contra hc;rw[C1 (by omega)] at h0;simp at h0
 have n:Min Z0 m T k' t S:=⟨hl,h6.mono (v6 G3)⟩;obtain⟨y,q1,h9⟩:=m5 X hs n hk;have q0:=λ p hp=>(q1 _).symm.trans (un p hp).2;have h5:LiveGt R (l5 v) m T k' t S:=by rw[h3];exact hl.toGt0 n.2
 refine dy X hR h4 (K:=K) (f:=b6 l m g K K) (gx X hR h4 (K:=K) K) hs h1 (un p0 h7).1 hk h5 h6 h9 ?_ ?_
 · have:=(or_false' X (q0 p0 h7)).2;rw[bR,q5,cond_true] at this;exact this
 · intro k0 d a b S1 hk' ha hb' _ hbi hl1;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;have h2:=hs.rep.card;obtain⟨p,q6,h8⟩:=q2 ((a+b) % MM) (Nat.mod_lt _ (by decide));rw[<-wu] at h8
   exact bg X hs n (by omega) rfl rfl (NK.sizeB h2 n hk hbi hl1 h9) hbi hl1 (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs;have q3:wa.r≠0:=by rw[h1 wa hwa,hax];exact ha
    have q4:wc.r≠0:=by rw[h1 wc hwc,hcy];exact hb'
    have q7:=fe hp
    have:Std.Symm (λ u w:V_meta_125270__k14.X=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)) :=
     ⟨λ u w h e=>(h (by rw[Nat.add_comm];exact e)).symm⟩
    exact(q7.imp (S:=λ u w=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)) λ h e=>A6 (h e)).forall
     (eu (C4 hwa) (al q3)) (eu (C4 hwc) (al q4))
     (λ e=>hbi.1 (by rw[<-hax,<-hcy];exact congrArg V_meta_125270__k14.X.s e)) (by change hb p.1 (wa.s+wc.s)=true;rw[hax,hcy];exact h8)) (or_false' X (q0 p q6)).1
end sound
def WZ (E:List (ℕ × ℕ))(Z:ℕ):Set ℕ:={x|∃ w∈ad E,x=w&&&mz Z}
def Imp (E:List (ℕ × ℕ))(Z L:ℕ):Prop:=∀ q< L,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def ImpB (E:List (ℕ × ℕ))(u Z L:ℕ):Prop:=∀ q< L,¬ SolB (mz Z) (tz Z) q u (C (mz Z) (WZ E Z))
lemma ImpB.mono {E:Y (ℕ × ℕ)}{Z L u t:ℕ}(h:ImpB E u Z L)(d:t≤ u):ImpB E t Z L :=
 λ q hq hs=>h q hq (hs.mono le_rfl d H8)
def PZ (Q:List (ℕ × ℕ)):List ℕ:=Q.map (λ e=>mz e.1)
def pOk (Z:ℕ)(Q:List (ℕ × ℕ)):Bool:=!Nat.beq (tz Z) 0&&!Nat.beq (tz Z) (mz Z)&&Q.all (λ e=>Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) && !Nat.beq (tz e.1) 0&&!Nat.beq (tz e.1) (mz e.1))
def xq (E:List (ℕ × ℕ))(Z:ℕ):ℕ:=(E.map λ e=>Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool := (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => frc (fy l P m (ad E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => y8 (pos t) l v 0 (λ r=>rp l m g B K t p H ph r))) (xq E Z)) (pL (Q.map λ e=>16+(K - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma fu {Z Z':ℕ}(h:mz Z'&&&mz Z=mz Z'):tz Z&&&mz Z'=tz Z':=by simp only[tz,nl,E9];rw[E7 (mz Z),h]
lemma xv {E:Y (ℕ × ℕ)}{Z Z':ℕ}(h:mz Z'&&&mz Z=mz Z'){S:I ℕ}(d:(S:Set ℕ)⊆WZ E Z):Im (mz Z') S⊆WZ E Z':=by rintro x ⟨y,hy,rfl⟩;obtain⟨w,hw,rfl⟩:=d hy;exact⟨w,hw,by simp only[E9];rw[E7 (mz Z),h]⟩
lemma up {P:Y ℕ}{v:Y W}(d:∀ w∈v,WOk P w):jx v=pk P.length (cnt v):=by
 induction v with
 | nil=>simp[jx,pk,cnt]
 | cons w v ih =>change w.c+jx v=_;rw[ih λ x hx=>d x (by simp[hx]),aq (d w (by simp)),jw];exact j0 λ j _=>by rw[g8]
lemma ag2 (Q:Y (ℕ × ℕ))(K:ℕ):pL (Q.map λ e=>16+(K - e.2))=pk (PZ Q).length (λ j=>16+(K - (Q.getD j (0,K)).2)):=by rw[ve,PZ,G0,G0];refine j0 λ j hj=>?_;simp only[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
open Classical in
noncomputable def RZ (E:List (ℕ × ℕ))(Z:ℕ):ℕ->ℕ:=λ s=>if s∈WZ E Z then 3 else 0
lemma vn (E:Y (ℕ × ℕ))(Z:ℕ):{x|RZ E Z x≠0}=WZ E Z:=by ext x;simp only[RZ,Set.mem_setOf_eq];split_ifs with h<;>simp[h]
lemma ac4 (E:Y (ℕ × ℕ))(Z:ℕ):RR (RZ E Z):=by
 intro d a b ha hb h
 have h3:∀ x,RZ E Z x≠0->RZ E Z x=3:=by
  intro x hx;unfold RZ at hx⊢;split_ifs at hx⊢ with h
  · rfl
  · simp at hx
 unfold Al at h;rw[h3 a ha,h3 b hb] at h
 cases d<;>simp at h
lemma xx (E:Y (ℕ × ℕ))(Z:ℕ):∀ d a b,(RZ E Z a=0∨RZ E Z b=0)->Al (RZ E Z) d a b:=by
 intro d a b h;unfold Al
 rcases h with h|h<;>rw[h]<;>simp
lemma ts {p:ℕ}{v:Y W}(h:p=0∨∃ w∈v,w.s=p):qj p v=true:=by
 unfold qj;rw[bR]
 rcases h with rfl|⟨w,hw,rfl⟩
 · rfl
 · have:(@List.rec _ (λ_=>J) false (λ w' _ ih=>@Bool.rec (λ_=>J) ih true (Nat.beq w'.s w.s)) v:J)=true:=by
    induction v with
    | nil=>simp at hw
    | cons x v ih =>
     change(@Bool.rec (λ_=>J) (@List.rec _ (λ_=>J) false (λ w' _ ih=>@Bool.rec (λ_=>J) ih true (Nat.beq w'.s w.s)) v:J) true (Nat.beq x.s w.s):J)=true;rw[bR];simp only[A8] at hw
     rcases hw with rfl|hw
     · rw[F2];rfl
     · rw[ih hw];cases Nat.beq x.s w.s<;>rfl
   rw[this];cases Nat.beq w.s 0<;>rfl
lemma qz {E:Y (ℕ × ℕ)}(f:∀ e∈E,e∈six){w:ℕ}(d:w∈ad E):w∈uh:=by
 simp only[uh,ad,C7,D3] at d⊢
 rcases d with h|⟨e,he,rfl⟩
 · exact A6 h
 · exact A5 ⟨e,f e he,rfl⟩
theorem imp_of_live {E Q:Y (ℕ × ℕ)}{Z L k t:ℕ}{S:I ℕ}(hE:E=[]∨∃ e∈six,E=[e]∧Imp [] Z L)(hp:pOk Z Q=true)(hL:L≤ 15)(hI:∀ e∈Q,ImpB E t e.1 e.2)(hk:k< L)(hS:(S:Set ℕ)⊆C (mz Z) (WZ E Z))(hl:Live Z0 (mz Z) (tz Z) k t S)(b1:a0 (mz Z) (tz Z) k t (C (mz Z) (WZ E Z)))(hb:(∃ e∈Q,L≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk E Q Z (L - 1) t p.1 p.2=false):False:=by
 simp only[pOk,B3,F5,E4] at hp;obtain⟨⟨f0,f2⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,F2] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,E9,J2]
 have c0:∀ e∈E,e∈six:=by
  rcases hE with rfl|⟨e,he,rfl,_⟩
  · simp
  · intro e' he';simp only[A9] at he';rw[he'];exact he
 classical
 have b3:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ E Z):=by
  rintro x (hx|hx)
  · exact hS hx
  · exact A5 hx
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,b1.mono b3⟩
 have c2:∀ x∈S,x&&&mz Z=x:=by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩|h
  · rw[E9,J2]
  · simp at h;rcases h with rfl|rfl<;>simp
 obtain⟨h0,h1⟩:=hm.proper hT (nb f0) (nb f2) c2
 have h9:(S:Set ℕ)⊆WZ E Z:=by
  intro x hx
  rcases hS hx with h|h
  · exact h
  · simp at h;rcases h with rfl|rfl
    · exact absurd hx h0
    · exact absurd hx h1
 have h5:∀ e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:=by intro e he;obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨A2 a,nb b,nb c⟩
 have b0:∀ e∈Q,∀ q< e.2,¬ SolB (mz e.1) (tz Z&&&mz e.1) q t (C (mz e.1) (Im (mz e.1) S)):=by intro e he q hq hs;have h3:=(h5 e he).1;rw[fu h3] at hs;exact hI e he q hq (hs.mono le_rfl le_rfl (v6 (xv h3 h9)))
 have u3:=hm.size.2
 rcases hb with ⟨e,he,a4⟩|hb
 · have h3:=h5 e he;obtain⟨q',u1,hs'⟩:=hm.const h3.1 (by rw[fu h3.1];exact h3.2.1) (by rw[fu h3.1];exact h3.2.2);exact b0 e he q' (by omega) hs'
 have g2:xq E Z=0∨xq E Z∈S:=by
  rcases hE with rfl|⟨e,he,rfl,hraw⟩
  · exact A6 rfl
  · by_contra hc;push Not at hc;refine hraw k (by omega) (hl.sol.mono le_rfl ?_);intro x hx;obtain⟨w,hw,rfl⟩:=h9 hx;simp only[ad,C7,B6,List.map_nil,A9] at hw
    rcases hw with hw|rfl
    · exact A6 ⟨w,by simp[ad,hw],rfl⟩
    · have hx:xw e&&&mz Z∈S:=by simpa using hx
      exact absurd (show xq [e] Z∈S from hx) hc.2
 obtain⟨M,c1,q4⟩:=hb;obtain⟨a1,a2,a3⟩:=my (lz Z) (PZ Q) (mz Z) (ad E);set v:=(fy (lz Z) (PZ Q) (mz Z) (ad E)).filter (λ w=>decide (w.s∈S)) with hv;have d:v.Sublist (fy (lz Z) (PZ Q) (mz Z) (ad E)):=E3
 have c4:(v.map W.s).Nodup:=by rw[List.Nodup,D1];exact(a1.sublist d).imp λ h=>Nat.ne_of_gt h
 have h4:s5 v S:=by
  refine⟨c4,J4 λ x=>?_⟩;rw[F4,D3];constructor
  · rintro ⟨w,hw,rfl⟩;rw[hv,B9] at hw;simpa using hw.2
  · intro hx;obtain⟨w,hw,rfl⟩:=h9 hx;obtain⟨w',hw',e⟩:=a3 w hw (λ e=>h0 (e ▸ hx)) (λ e=>h1 (e ▸ hx));exact⟨w',by rw[hv,B9];exact⟨hw',by simpa[e] using hx⟩,e⟩
 have h8:∀ w∈v,WOk (PZ Q) w:=by intro w hw;obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact wy _ _ _
 have q6:∀ w∈v,w.r=RZ E Z w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);have:x&&&mz Z∈WZ E Z:=⟨x,hx,rfl⟩;change 3=RZ E Z (x&&&mz Z);rw[RZ,if_pos this]
 have q0:∀ w∈v,cz (lz Z) w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);exact mr (qz c0 hx) Z
 have h7:(PZ Q).length=Q.length:=by simp[PZ]
 have h6:∀ j< (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1∧Q.getD j (0,L - 1)∈Q:=by intro j hj;rw[h7] at hj;simp[PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ_=>16)) (tz Z):=by
  refine⟨λ i hi=>dt Z i hi,λ j hj=>?_,?_⟩
  · obtain⟨e1,e2⟩:=h6 j hj;have h3:=h5 _ e2;rw[e1,fu h3.1];exact h3
  · rw[ve,G0,h7];refine j0 λ j hj=>?_;rw[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have q5:Cl (PZ Q) (tz Z) (L - 1) (λ j=>L - 1 - (Q.getD j (0,L - 1)).2) t S:=by intro j hj q hq;obtain⟨e1,e2⟩:=h6 j hj;have u1:q+(L - 1 - (Q.getD j (0,L - 1)).2)< L - 1:=hq;rw[e1];exact b0 _ e2 q (by omega)
 have a4:=y9 X h4 h8 q5 hm (by omega)
 have b2:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - e.2)) - jx v) v S:=by
  have q2:∀ w∈v,SpOk (lz Z) w:=λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact qp _ _ _
  refine⟨h4,h8,q0,q2,_,λ j _=>by omega,q5,?_⟩
  rw[up h8,ag2,u5];intro j hj;have:=a4 j hj;omega
 have q7:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:=by intro i hli;right;rw[k5];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=dt Z i hli;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=h4.mem.1 hw;exact⟨w',hw',by rw[b7,hli,w8,hs];rfl⟩
 have u2:=hm.size.1;have c3:=h4.card
 have q3:Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=C1 (by
  change v.length≤ L - 1+1 - t;omega)
 have q8:qj (xq E Z) v=true:=ts (g2.imp id λ h=>h4.mem.1 h)
 have all:∀ p∈M,ur (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1) p.1 p.2 (L - 1) t v.length (pL (Q.map λ e=>16+(L - 1 - e.2)) - jx v) v=false:=by intro p hpM;have h2:=q4 p hpM;simp only[chk,qf,v5] at h2;have h3:=ei (by simp) h2 v d q7;simp only[rp,bR,ty,q8,q3,B1] at h3;exact i6 X (f:=λ n z r=>ur (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t n z r) (λ h=>rfl) b2 hm (by omega) h3
 have q1:l5 v=0:=lx λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);simp[uc,ud]
 refine jy X (ac4 E Z) (xx E Z) c1 all b2 q6 q1 (by omega) hl ?_;intro q u hu hq hqt hs;rw[vn] at hs;refine b1 q u hu hq hqt (hs.widen ?_);rintro x ((hx|hx)|hx)
 · exact A6 hx
 · exact A6 (h9 hx)
 · exact A5 hx
def FF : ℕ:=2 ^ MM - 1
lemma ffull : mFull [(FF,1)]=true:=by decide +kernel
def pr (T:List (ℕ × ℕ))(Z:ℕ):List (ℕ × ℕ):=T.filter (λ e=>Nat.beq (Nat.land Z e.1) Z&&!Nat.beq Z e.1)
noncomputable def okS (T:List (ℕ × ℕ))(Z K:ℕ)(p:ℕ × ℕ × ℕ):Bool:=!chk [] (pr T Z) Z K p.1 p.2.1 p.2.2
def xm (M:List (ℕ × ℕ × ℕ))(t:ℕ):List (ℕ × ℕ):=(M.filter (λ p=>Nat.beq p.1 t)).map Prod.snd
lemma appS {T:Y (ℕ × ℕ)}{Z K:ℕ}{A B:Y (ℕ × ℕ × ℕ)}(d:A.all (okS T Z K)=true)(hb:B.all (okS T Z K)=true):(A++B).all (okS T Z K)=true:=by rw[List.all_append,d,hb];rfl
theorem impB_run {Q:Y (ℕ × ℕ)}{Z u L:ℕ}(z:pOk Z Q=true)(n:L≤ 15)(h:∀ e∈Q,ImpB [] u e.1 e.2)(hb:∀ t≤ u,t< L->(∃ e∈Q,L≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk [] Q Z (L - 1) t p.1 p.2=false) : ImpB [] u Z L:=by
 intro q hq hsol
 classical
 have d:∃ q,SolB (mz Z) (tz Z) q u (C (mz Z) (WZ [] Z)):=⟨q,hsol⟩;have v:Nat.find d≤ q:=Nat.find_min' d hsol;obtain⟨k,hk,t,ht,S,hS,hl⟩:=(Nat.find_spec d).live
 have f:a0 (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z)):=by intro q' u' hu' hq' _ hst;exact Nat.find_min d (show q'< Nat.find d by omega) (hst.solB.mono le_rfl (by omega) H8)
 have h0:t≤ k:=hl.t_le;exact imp_of_live (A6 rfl) z n (λ e he=>(h e he).mono ht) (by omega) hS hl f (hb t ht (by omega))
noncomputable def okEB (u:ℕ)(Q:List (ℕ × ℕ))(e:ℕ × ℕ):Bool:=pOk e.1 Q&&Nat.ble e.2 15 && (Q.any (λ x=>Nat.ble e.2 x.2)||(List.range (min (u+1) e.2)).all (λ t=>!chk [] Q e.1 (e.2 - 1) t FF 1))
lemma impB_okE {Q:Y (ℕ × ℕ)}{u:ℕ}{e:ℕ × ℕ}(h:okEB u Q e=true)(d:∀ e'∈Q,ImpB [] u e'.1 e'.2) : ImpB [] u e.1 e.2:=by
 simp only[okEB,B3,E2,J9,E4,K2,F5] at h;refine impB_run h.1.1 (D9 h.1.2) d (λ t ht htL=>?_)
 rcases h.2 with ⟨x,hx,hx2⟩|h2
 · exact A6 ⟨x,hx,D9 hx2⟩
 · refine A5 ⟨[(FF,1)],ffull,λ p hp=>?_⟩;simp only[A9] at hp;subst hp;exact h2 t (by omega)
lemma okAllB {T U:Y (ℕ × ℕ)}{u:ℕ}(h:U.all (λ e=>okEB u (pr T e.1) e)=true)(d:∀ e∈T,ImpB [] u e.1 e.2):∀ e∈U,ImpB [] u e.1 e.2:=λ e he=>impB_okE
 (E4.1 h e he) (λ e' h'=>d e' (E5 h'))
lemma apIB {u:ℕ}{A B:Y (ℕ × ℕ)}(d:∀ e∈A,ImpB [] u e.1 e.2)(hb:∀ e∈B,ImpB [] u e.1 e.2) : ∀ e∈A++B,ImpB [] u e.1 e.2:=λ e he=>(C7.1 he).elim (d e) (hb e)
def okPB (u:ℕ)(T:List (ℕ × ℕ))(Z L:ℕ)(M:List (ℕ × ℕ × ℕ)):Bool := pOk Z (pr T Z)&&Nat.ble L 15&&(List.range (min (u+1) L)).all (λ t=>mFull (xm M t))
lemma imp_runB {T:Y (ℕ × ℕ)}{Z u L:ℕ}(M:Y (ℕ × ℕ × ℕ))(n:∀ e∈T,ImpB [] u e.1 e.2)(d:okPB u T Z L M=true)(h:M.all (okS T Z (L - 1))=true):ImpB [] u Z L:=by
 simp only[okPB,B3,E4,K2] at d
 refine impB_run d.1.1 (D9 d.1.2) (λ e he=>n e (E5 he))
  (λ t ht htL=>A5 ⟨xm M t,d.2 t (by omega),λ p hq=>?_⟩)
 simp only[xm,D3,B9] at hq;obtain⟨q,⟨f,k⟩,rfl⟩:=hq;have h1:=E4.1 h q f;have h2:q.1=t:=A2 k;simp only[okS,F5] at h1;rw[<-h2];exact h1
theorem rootB {Q:Y (ℕ × ℕ)}{u K:ℕ}(z:pOk 0 Q=true)(n:K≤ 15)(h:∀ e∈Q,ImpB [] u e.1 e.2)(hb:∀ t≤ u,(∃ e∈Q,K≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk [] Q 0 (K - 1) t p.1 p.2=false) : ∀ q< K,¬ SolB (mz 0) (tz 0) q u (C (mz 0) (WZ [] 0)):=by
 intro q hq hsol
 classical
 have d:∃ q,SolB (mz 0) (tz 0) q u (C (mz 0) (WZ [] 0)):=⟨q,hsol⟩;have v:Nat.find d≤ q:=Nat.find_min' d hsol;obtain⟨k,hk,t,ht,S,hS,hl⟩:=(Nat.find_spec d).live
 have f:a0 (mz 0) (tz 0) k t (C (mz 0) (WZ [] 0)):=by intro q' u' hu' hq' _ hst;exact Nat.find_min d (show q'< Nat.find d by omega) (hst.solB.mono le_rfl (by omega) H8)
 exact imp_of_live (A6 rfl) z n (λ e he=>(h e he).mono ht) (by omega) hS hl f (hb t ht)
abbrev s6:=ℕ->ℕ->ℕ->ℕ->List W->Bool
def wv (a b:W):Bool:=Nat.beq a.s b.s&&Nat.beq a.a b.a&&Nat.beq a.b b.b&&Nat.beq a.c b.c&&Nat.beq a.r b.r && Nat.beq a.p b.p&&Nat.beq a.q b.q&&Nat.beq a.sp0 b.sp0&&Nat.beq a.spN b.spN&&Nat.beq a.sp1 b.sp1
lemma tw {a b:W}(h:wv a b=true):a=b:=by
 cases a;cases b
 simp only[wv,B3,G6] at h;obtain⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩:=h;subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10;rfl
def ci : List W->List W->Bool
 | [],[]=>true
 | a :: u,b :: v=>wv a b&&ci u v
 | _,_=>false
lemma gw : ∀ {u v:Y W},ci u v=true->u=v
 | [],[]=>λ_=>rfl
 | a :: u,b :: v=>λ h=>by
  simp only[ci,B3] at h;rw[tw h.1,gw h.2]
 | [],_ :: _=>λ h=>by simp[ci] at h
 | _ :: _,[]=>λ h=>by simp[ci] at h
def ye (F:s6)(L:List (ℕ × ℕ × ℕ × ℕ × List W)):s6:=λ k t n z v => bif L.any (λ s=>Nat.beq s.1 k&&Nat.beq s.2.1 t&&Nat.beq s.2.2.1 n&&Nat.beq s.2.2.2.1 z&&ci s.2.2.2.2 v) then false else F k t n z v
lemma i8 {F:s6}{L:Y (ℕ × ℕ × ℕ × ℕ × Y W)}(h:∀ s∈L,F s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false):ye F L=F:=by
 funext k t n z v;unfold ye
 cases hb:L.any (λ s=>Nat.beq s.1 k&&Nat.beq s.2.1 t&&Nat.beq s.2.2.1 n&&Nat.beq s.2.2.2.1 z&&ci s.2.2.2.2 v) with
 | false=>rfl
 | true =>obtain⟨s,hs,hd⟩:=J9.1 hb;simp only[B3,G6] at hd;obtain⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩:=hd;have e:=h s hs;rw[h1,h2,h3,h4,gw h5] at e;rw[e];rfl
noncomputable section
def ml (p q:s6)(l m g K H ph k t n z:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) (fw t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (mv p l m g k t z n o tw2 v y) (Nat.beq ph 1)) true (t8 (q (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v (λ h xs=>w7 H h (fs xs))))) true (Nat.ble n 1)
def ir (p0 q0:s6)(l m g B K t p H ph:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) false ((λ n=>@Bool.rec (λ_=>Bool) false (c7 (λ n z r=>ml p0 q0 l m g K H ph K t n z r) g n (λ h=>h v) (Nat.sub B (jx v))) (Nat.ble n (Nat.sub (Nat.succ K) t))) (tx v)) (qj p v)
end
noncomputable def ct (p0 q0:s6)(E Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool := (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => frc (fy l P m (ad E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => y8 (pos t) l v 0 (λ r=>ir p0 q0 l m g B K t p H ph r))) (xq E Z)) (pL (Q.map λ e=>16+(K - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma d4 (E Q:Y (ℕ × ℕ))(Z K t H d:ℕ) : ct (dd (lz Z) (mz Z) (pL (Q.map λ_=>16)) K) (b6 (lz Z) (mz Z) (pL (Q.map λ_=>16)) K K) E Q Z K t H d = chk E Q Z K t H d:=by unfold ct chk;simp only[qf,v5];rfl
noncomputable def ww (l m g:Nat)(p q:s6):s6:=λ k t n z v=>@Bool.rec (λ_=>Bool) (fw t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y=>@Bool.rec (λ_=>Bool) (mv p l m g k t z n o tw2 v y) true (dv (l5 v) (q (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v js))) (f5 (pos t) l (Nat.sub (Nat.succ k) t) n v) (Nat.ble n 1)
lemma r4 (l m g K f:ℕ):b6 l m g K (f+1)=ww l m g (dd l m g K) (b6 l m g K f):=rfl
def dW : W:=⟨0,0,0,0,0,0,0,0,0,0⟩
def aW (x y:W):W:=jp 0 false x y
def oW (x y:W):W:=jp 0 true x y
def cut0 : List (ℕ × ℕ):=[]
lemma bnd0 : ∀ e∈cut0,ImpB [] 13 e.1 e.2:=by simp[cut0]
def vs : List (ℕ × ℕ):=[(1458,6),(2488,6),(2738,5),(2744,5),(3349,6),(3350,6),(3365,6),(3366,6)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma yh : vs.all (λ e=>okEB 13 (pr cut0 e.1) e)=true:=by decide +kernel
lemma yg : ∀ e∈vs,ImpB [] 13 e.1 e.2:=okAllB yh bnd0
def cut1:=(vs)++cut0
lemma bnd1 : ∀ e∈cut1,ImpB [] 13 e.1 e.2:=apIB (yg) bnd0
def vt : List (ℕ × ℕ):=[(852,8),(856,8),(868,8),(872,8),(1144,8),(1620,8),(1636,8),(2360,8),(2834,8),(433,7),(806,7),(1574,7)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma yj : vt.all (λ e=>okEB 13 (pr cut1 e.1) e)=true:=by decide +kernel
lemma yi : ∀ e∈vt,ImpB [] 13 e.1 e.2:=okAllB yj bnd1
def vu : List (ℕ × ℕ):=[(2850,8),(3128,8),(3346,8),(3362,8),(3602,8),(3618,8),(436,7),(944,7),(1201,7),(1204,7),(468,7),(488,7),(914,7),(1252,7),(1441,7),(1698,7),(3240,7),(342,7),(358,7),(598,7),(614,7),(618,7),(628,7),(632,7),(690,7),(837,7),(841,7),(440,7)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma yl : vu.all (λ e=>okEB 13 (pr cut1 e.1) e)=true:=by decide +kernel
lemma yk : ∀ e∈vu,ImpB [] 13 e.1 e.2:=okAllB yl bnd1
def vv : List (ℕ × ℕ):=[(850,7),(866,7),(1208,7),(1264,7),(1332,7),(1392,7),(1426,7),(1442,7),(1609,7),(1797,7),(1812,7),(1828,7),(2354,7),(2356,7),(2373,7),(2377,7),(2456,7),(2472,7),(2586,7),(2602,7),(2819,7),(2825,7),(3141,7),(3145,7),(3331,7),(3587,7),(3593,7),(3333,7)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma yn : vv.all (λ e=>okEB 13 (pr cut1 e.1) e)=true:=by decide +kernel
lemma ym : ∀ e∈vv,ImpB [] 13 e.1 e.2:=okAllB yn bnd1
def cut2:=((vt++(vu++vv)))++cut1
lemma bnd2 : ∀ e∈cut2,ImpB [] 13 e.1 e.2:=apIB ((apIB yi (apIB yk ym))) bnd1
def vw : List (ℕ × ℕ):=[(1297,9),(1313,9),(1200,9),(432,9),(3120,9),(404,8),(1289,7)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma yq : vw.all (λ e=>okEB 13 (pr cut2 e.1) e)=true:=by decide +kernel
lemma yp : ∀ e∈vw,ImpB [] 13 e.1 e.2:=okAllB yq bnd2
def vx : List (ℕ × ℕ):=[(1298,9),(1556,9),(1570,9),(1572,9),(786,9),(418,8),(85,8),(101,8),(105,8),(277,8),(1061,8),(2073,8),(2089,8),(658,8),(674,8),(340,9),(344,9),(356,9),(360,9),(1108,9),(417,8)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma yt : vx.all (λ e=>okEB 13 (pr cut2 e.1) e)=true:=by decide +kernel
lemma yr : ∀ e∈vx,ImpB [] 13 e.1 e.2:=okAllB yt bnd2
def vy : List (ℕ × ℕ):=[(1112,9),(1124,9),(1128,9),(2328,9),(2344,9),(3096,9),(3112,9),(688,8),(1172,8),(1185,8)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma yv : vy.all (λ e=>okEB 13 (pr cut2 e.1) e)=true:=by decide +kernel
lemma yu : ∀ e∈vy,ImpB [] 13 e.1 e.2:=okAllB yv bnd2
def cut3:=((vw++(vx++vy)))++cut2
lemma bnd3 : ∀ e∈cut3,ImpB [] 13 e.1 e.2:=apIB ((apIB yp (apIB yr yu))) bnd2
def vz : List (ℕ × ℕ):=[(176,10)]
def nm : List (ℕ × ℕ × ℕ):=[(1,0x1000000000402000000000000040010000000100000200000000000000000004000004000000002020000000000000000000000000000000200000000000000000000000000000000002000000020000040000000,0),(0,FF,1),(4,FF,1),(5,FF,1),(6,FF,1),(7,FF,1),(8,FF,1),(9,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma rz : nm.all (okS cut3 176 9)=true:=by decide +kernel
def nn : List (ℕ × ℕ × ℕ):=[(2,FF,1),(1,0x2fffffffffbfdfffffffffffffbffefffffffefffffdfffffffffffffffffffbfffffbffffffffdfdfffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffdfffffffdfffffbfffffff,1),(3,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sa : nn.all (okS cut3 176 9)=true:=by decide +kernel
def yy:=(nm++nn)
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma yx : ImpB [] 13 176 10:=imp_runB yy bnd3 (by decide +kernel) ((appS rz sa))
lemma yw : ∀ e∈vz,ImpB [] 13 e.1 e.2:=by intro e he;simp only[vz,A9] at he;subst he;exact yx
def wb : List (ℕ × ℕ):=[(548,10),(2072,10),(536,9),(552,9),(656,9),(672,9),(769,9),(832,9),(1537,9),(1600,9),(2305,9),(2320,10),(2336,10),(2816,9),(3073,9),(3088,10),(3104,10),(3584,9)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma zd : wb.all (λ e=>okEB 13 (pr cut3 e.1) e)=true:=by decide +kernel
lemma yz : ∀ e∈wb,ImpB [] 13 e.1 e.2:=okAllB zd bnd3
def wd : List (ℕ × ℕ):=[(2088,10),(84,10),(400,10),(592,9)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma zf : wd.all (λ e=>okEB 13 (pr cut3 e.1) e)=true:=by decide +kernel
lemma ze : ∀ e∈wd,ImpB [] 13 e.1 e.2:=okAllB zf bnd3
def we : List (ℕ × ℕ):=[(100,10),(1092,10),(1120,10)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma zh : we.all (λ e=>okEB 13 (pr cut3 e.1) e)=true:=by decide +kernel
lemma zg : ∀ e∈we,ImpB [] 13 e.1 e.2:=okAllB zh bnd3
def wf : List (ℕ × ℕ):=[(328,10),(3080,10),(1281,10)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma zj : wf.all (λ e=>okEB 13 (pr cut3 e.1) e)=true:=by decide +kernel
lemma zi : ∀ e∈wf,ImpB [] 13 e.1 e.2:=okAllB zj bnd3
def wg : List (ℕ × ℕ):=[(280,10),(296,10),(352,10),(1184,10)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma zl : wg.all (λ e=>okEB 13 (pr cut3 e.1) e)=true:=by decide +kernel
lemma zk : ∀ e∈wg,ImpB [] 13 e.1 e.2:=okAllB zl bnd3
def wh : List (ℕ × ℕ):=[(289,10),(1041,10),(530,10),(546,10),(1057,10),(608,9),(69,9),(2057,9)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma zn : wh.all (λ e=>okEB 13 (pr cut3 e.1) e)=true:=by decide +kernel
lemma zm : ∀ e∈wh,ImpB [] 13 e.1 e.2:=okAllB zn bnd3
def cut4:=(((vz++(wb++wd))++((we++wf)++(wg++wh))))++cut3
lemma bnd4 : ∀ e∈cut4,ImpB [] 13 e.1 e.2:=apIB ((apIB (apIB yw (apIB yz ze)) (apIB (apIB zg zi) (apIB zk zm)))) bnd3
def wi : List (ℕ × ℕ):=[(1056,12)]
def np : List (ℕ × ℕ × ℕ):=[(2,0x4000000004000000000404000010800002200000000000000000060000000000000010004040090000000000000000000000004000000000000001000000000000000000100000020000000000000000000,0),(3,FF,1),(4,FF,1),(5,FF,1),(6,FF,1),(7,FF,1),(8,FF,1),(9,FF,1),(10,FF,1),(11,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sb : np.all (okS cut4 1056 11)=true:=by decide +kernel
def nq : List (ℕ × ℕ × ℕ):=[(1,0x20000000000000000004000010800002000000000000000000000000000000000010404000090000000000000000000000004000000000000201000400000000000000000000000000000000000000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sc : nq.all (okS cut4 1056 11)=true:=by decide +kernel
def ns : List (ℕ × ℕ × ℕ):=[(1,0x4000000004000000000400000000000000200000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000100000020000000000000000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sd : ns.all (okS cut4 1056 11)=true:=by decide +kernel
def nt : List (ℕ × ℕ × ℕ):=[(1,0x3fffffbfdffffffbfffffffffbfbffffef7ffffddffffffffffffffffff9ffffffffffffffefbfbffff6ffffffffffffffffffffffffbffffffffffffdfefffbffffffffffffffeffffffdfffffffffffffffffff,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma se : nt.all (okS cut4 1056 11)=true:=by decide +kernel
def nu : List (ℕ × ℕ × ℕ):=[(2,0x3fffffbffffffffbfffffffffbfbffffef7ffffddffffffffffffffffff9ffffffffffffffefffbfbff6ffffffffffffffffffffffffbffffffffffffffeffffffffffffffffffeffffffdfffffffffffffffffff,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sf : nu.all (okS cut4 1056 11)=true:=by decide +kernel
def nv : List (ℕ × ℕ × ℕ):=[(0,FF,1),(2,0,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sg : nv.all (okS cut4 1056 11)=true:=by decide +kernel
def zr:=((np++(nq++ns))++(nt++(nu++nv)))
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma zq : ImpB [] 13 1056 12:=imp_runB zr bnd4 (by decide +kernel) ((appS (appS sb (appS sc sd)) (appS se (appS sf sg))))
lemma zp : ∀ e∈wi,ImpB [] 13 e.1 e.2:=by intro e he;simp only[wi,A9] at he;subst he;exact zq
def wj : List (ℕ × ℕ):=[(160,11),(2304,11),(257,11),(1025,11),(24,11),(40,11),(320,11),(1088,11),(3072,11)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma zu : wj.all (λ e=>okEB 13 (pr cut4 e.1) e)=true:=by decide +kernel
lemma zt : ∀ e∈wj,ImpB [] 13 e.1 e.2:=okAllB zu bnd4
def cut5:=((wi++wj))++cut4
lemma bnd5 : ∀ e∈cut5,ImpB [] 13 e.1 e.2:=apIB ((apIB zp zt)) bnd4
def wk : List (ℕ × ℕ):=[(4,12)]
def nw : List (ℕ × ℕ × ℕ):=[(1,0x18000218040010000000040000047060004000000100040100100200800000000000020000900000180040000000006001800400000000008100000001100000000000001810000000400000400004000000400,0),(0,FF,1),(4,FF,1),(5,FF,1),(6,FF,1),(7,FF,1),(8,FF,1),(9,FF,1),(10,FF,1),(11,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sh : nw.all (okS cut5 4 11)=true:=by decide +kernel
def nz : List (ℕ × ℕ × ℕ):=[(1,2^65+2^166+2^208+2^372+2^462,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma si : nz.all (okS cut5 4 11)=true:=by decide +kernel
def pd : List (ℕ × ℕ × ℕ):=[(1,2^89+2^194+2^306+2^375+2^471,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sj : pd.all (okS cut5 4 11)=true:=by decide +kernel
def pe : List (ℕ × ℕ × ℕ):=[(2,FF,1),(3,FF,1),(1,0x3fe7fffde7fbffeffffffffbfffffb8f9fffbffffffefffbfef7ebfdff7ffffffffffffdfff66fffffe7ffbfffffbfff9ffe7ffbffffffffff7eefffbffeeffbffffffffffe7efffffdfbfffdfbffffbffffffbff,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sk : pe.all (okS cut5 4 11)=true:=by decide +kernel
def zy:=((nw++nz)++(pd++pe))
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma zw : ImpB [] 13 4 12:=imp_runB zy bnd5 (by decide +kernel) ((appS (appS sh si) (appS sj sk)))
lemma zv : ∀ e∈wk,ImpB [] 13 e.1 e.2:=by intro e he;simp only[wk,A9] at he;subst he;exact zw
def wl : List (ℕ × ℕ):=[(32,13)]
def pf : List (ℕ × ℕ × ℕ):=[(2,0x80000000000002000180000000209140000100000000800000000000480000800000120400080000040000000000000002040000200000200400020000000000040000000000400100000000000240000000,0),(0,FF,1),(4,FF,1),(5,FF,1),(6,FF,1),(7,FF,1),(8,FF,1),(9,FF,1),(10,FF,1),(11,FF,1),(12,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sq : pf.all (okS cut5 32 12)=true:=by decide +kernel
def pg : List (ℕ × ℕ × ℕ):=[(1,2^33+2^355+2^370+2^540+2^655,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ss : pg.all (okS cut5 32 12)=true:=by decide +kernel
def pl : List (ℕ × ℕ × ℕ):=[(1,0x2000000000000200040000000000000800000000000400000000000020000000000000000000000000002040000200000200400020000000000040000000000400000000000000040000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma su : pl.all (okS cut5 32 12)=true:=by decide +kernel
def pm : List (ℕ × ℕ × ℕ):=[(1,0x3ffff7ffffffffffffdffffffffffffdfefbfffffffffffff7fffffffffffbffffffffffffdfbfff7fffffffffffffffffffffdfbffffdfffffdffbfffdfffffffffffbffffffffffbffffffffffffffdbfffffff,1),(3,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sv : pm.all (okS cut5 32 12)=true:=by decide +kernel
def ps : List (ℕ × ℕ × ℕ):=[(2,0x3ffff7ffffffffffffdfffe7fffffffdf6ebffffeffffffff7fffffffffffb7ffff7fffffedfbfff7fffffbfffffffffffffffdfbffffdfffffdffbfffdfffffffffffbffffffffffbffefffffffffffdbfffffff,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sw : ps.all (okS cut5 32 12)=true:=by decide +kernel
def aa1:=((pf++pg)++(pl++(pm++ps)))
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma aa0 : ImpB [] 13 32 13:=imp_runB aa1 bnd5 (by decide +kernel) ((appS (appS sq ss) (appS su (appS sv sw))))
lemma zz : ∀ e∈wl,ImpB [] 13 e.1 e.2:=by intro e he;simp only[wl,A9] at he;subst he;exact aa0
def wm : List (ℕ × ℕ):=[(1024,13)]
def pt : List (ℕ × ℕ × ℕ):=[(1,2^138+2^296+2^301+2^332+2^615,0),(0,FF,1),(4,FF,1),(5,FF,1),(6,FF,1),(7,FF,1),(8,FF,1),(9,FF,1),(10,FF,1),(11,FF,1),(12,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sx : pt.all (okS cut5 1024 12)=true:=by decide +kernel
def pu : List (ℕ × ℕ × ℕ):=[(1,0x10000000000004000000010000000000000000000000000000010000000002000000000000000000000000000000000000200000000000400000000080000400000000000000000040000000000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sy : pu.all (okS cut5 1024 12)=true:=by decide +kernel
def pv : List (ℕ × ℕ × ℕ):=[(2,0x8000800000008000000000000000000000000000000000000000000000000000000002000010000000100000000000000000000100200000400000000000000080040000000000000000000200000000000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sz : pv.all (okS cut5 1024 12)=true:=by decide +kernel
def px : List (ℕ × ℕ × ℕ):=[(1,2^248+2^647,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ta : px.all (okS cut5 1024 12)=true:=by decide +kernel
def py : List (ℕ × ℕ × ℕ):=[(1,2^57+2^214+2^364+2^512+2^663,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma tc : py.all (okS cut5 1024 12)=true:=by decide +kernel
def pz : List (ℕ × ℕ × ℕ):=[(2,0x3ff7fff7fffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffefffffffeffffffffffffffffffffeffdfffffbfffffffffffffff7ffbfffffffffffffffffffdffffffffffffff,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma td : pz.all (okS cut5 1024 12)=true:=by decide +kernel
def qc : List (ℕ × ℕ × ℕ):=[(1,0x3ff7fff7fffefff7ffffffffbfffffffefffffffefffffffffffffffffffffefffffffffdffffefffffffefffffffdefffffffffffeffdfffffbfffffbfffffffff7ffbfbfffffffffffffffffdbfffffffffffff,1),(3,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma te : qc.all (okS cut5 1024 12)=true:=by decide +kernel
def aa4:=((pt++(pu++pv))++((px++py)++(pz++qc)))
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma aa3 : ImpB [] 13 1024 13:=imp_runB aa4 bnd5 (by decide +kernel) ((appS (appS sx (appS sy sz)) (appS (appS ta tc) (appS td te))))
lemma aa2 : ∀ e∈wm,ImpB [] 13 e.1 e.2:=by intro e he;simp only[wm,A9] at he;subst he;exact aa3
def cut6:=((wk++(wl++wm)))++cut5
lemma bnd6 : ∀ e∈cut6,ImpB [] 13 e.1 e.2:=apIB ((apIB zv (apIB zz aa2))) bnd5
lemma bAll : ∀ e∈cut6,ImpB [] 13 e.1 e.2:=bnd6
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma rOk : pOk 0 (pr cut6 0)=true:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ac5 : chk [] (pr cut6 0) 0 13 0 FF 1=false:=by decide +kernel
def gm0 : List (ℕ × ℕ):=[(FF,1)]
lemma gc0 : mFull gm0=true:=ffull
lemma gk0 : ∀ p∈gm0,chk [] (pr cut6 0) 0 13 0 p.1 p.2=false:=by intro p hp;simp only[gm0,A9] at hp;subst hp;exact ac5
def iw (i:ℕ):W:=(fy (lz 0) (PZ (pr cut6 0)) (mz 0) (ad [])).getD i dW
abbrev gq : ℕ:=pL ((pr cut6 0).map λ_=>16)
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sc2 : b6 (lz 0) (mz 0) gq 13 12 11 1 8 0xa52949ce749ca538c65294a528c694a52719ce9594e529c63294a318ca5294e328c6739ce529ce729ce729c6328c63194a5294a518c6518c6318c6529ce318ca5294a7494e529ce308ca3194a3194a51846108c61194a5294a528ca328c6528c631842318c6308c210 [iw 1,iw 3,oW (iw 5) (iw 8),iw 5,iw 7,oW (iw 8) (iw 11),iw 9,iw 10]=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sc3 : b6 (lz 0) (mz 0) gq 13 12 11 1 7 0xa52949ce749ca5394a5294a5294a94a52729ceb59ce739ca529ce5294e7294e5294a739ce529ce729ce729ca5394a5294a5294a5294a5294a528c6529ce5294a5294a7494e529ce3194a3194a3294a518ca319463194a5294a5294a528c6528c6318c6318c6308c210 [iw 1,iw 3,oW (iw 5) (iw 8),iw 7,oW (iw 8) (iw 11),iw 9,iw 10]=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sc4 : b6 (lz 0) (mz 0) gq 13 12 11 1 8 0x9ce7394a54946328c6318c6318c673a52729ceb59ce739ca529ce5294e7194e5294a739ce3194a519ce7194a5394a5294a518c63294a5294a528c6319ce5294a5294a7494a529ce1194a3194a3294a508ca31946308c6318c63194a528c652846308c6318c6108c210 [oW (iw 1) (iw 8),iw 1,iw 3,iw 5,iw 7,oW (iw 8) (iw 11),iw 9,iw 10]=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sc5 : b6 (lz 0) (mz 0) gq 13 12 11 1 8 0x9ce7394a54946328c6318c6318c673a52729ceb59ce739ca529ce5294e7194e5294a739ce3194a519ce7194a5394a5294a518c63294a5294a528c6319ce5294a5294a7494a529ce1194a3194a3294a508ca31946308c6318c63194a528c652846308c6318c6108c210 [oW (iw 1) (iw 5),iw 1,iw 3,iw 7,oW (iw 8) (iw 11),iw 8,iw 9,iw 10]=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sc6 : b6 (lz 0) (mz 0) gq 13 12 11 1 9 0x9d27494a539c6328ca31842318ca93a527194ab59ca529465194e118ca518ce518ca739ce3194a5194a7194a528ca3294a518c631946528ca32842319ce32946328ca5394e529ce1194a1094a328c65084a319463094a5294a5294a528c631846318c6108c6308c210 [iw 1,iw 3,iw 5,oW (iw 7) (iw 10),iw 7,oW (iw 8) (iw 11),iw 8,iw 9,iw 10]=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sc7 : b6 (lz 0) (mz 0) gq 13 12 11 1 8 0xa529494a749c63394a318c65294a949ce519ceb59ce529c63194a318ce728ce5194a7394e319ce7194a719c6338c63194a3294a5294a5294a52842529ce5294a318c67494e529ce318ca1094a3294a518ca318c6318ca528ca528c631842318c2318c6318c6308c210 [iw 1,oW (iw 3) (iw 10),iw 3,iw 5,iw 7,oW (iw 8) (iw 11),iw 8,iw 9]=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sc8 : b6 (lz 0) (mz 0) gq 13 12 11 1 8 0x9d2749ca739ca3294a518c65294a93a527294ab59ce529ca519ce318ca528ce5194a739ce3194a7194a719ca5394a5294a5294a5294a5294a52842529ce52946328ca5494e529ce3194a1094a3294a518ca319463194a5294a5294a528c6528c6318c6318c6308c210 [iw 1,iw 3,iw 5,oW (iw 7) (iw 10),oW (iw 8) (iw 11),iw 8,iw 9,iw 10]=false:=by decide +kernel
def vk : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,1,8,0xa52949ce749ca538c65294a528c694a52719ce9594e529c63294a318ca5294e328c6739ce529ce729ce729c6328c63194a5294a518c6518c6318c6529ce318ca5294a7494e529ce308ca3194a3194a51846108c61194a5294a528ca328c6528c631842318c6308c210,[iw 1,iw 3,oW (iw 5) (iw 8),iw 5,iw 7,oW (iw 8) (iw 11),iw 9,iw 10]),(11,1,7,0xa52949ce749ca5394a5294a5294a94a52729ceb59ce739ca529ce5294e7294e5294a739ce529ce729ce729ca5394a5294a5294a5294a5294a528c6529ce5294a5294a7494e529ce3194a3194a3294a518ca319463194a5294a5294a528c6528c6318c6318c6308c210,[iw 1,iw 3,oW (iw 5) (iw 8),iw 7,oW (iw 8) (iw 11),iw 9,iw 10]),(11,1,8,0x9d2749ca739ca3294a518c65294a93a527294ab59ce529ca519ce318ca528ce5194a739ce3194a7194a719ca5394a5294a5294a5294a5294a52842529ce52946328ca5494e529ce3194a1094a3294a518ca319463194a5294a5294a528c6528c6318c6318c6308c210,[iw 1,iw 3,iw 5,iw 7,oW (iw 8) (iw 10),oW (iw 8) (iw 11),iw 9,iw 10]),(11,1,8,0xa529494e549c6538ca328c6318ca94a52719ceb59ca739465294e3294e7194e528ca739ce529ce529ce7294a528ca3294a518c631946528ca328c6319ce3294a5294a7394e529ce1194a3194a328c65084a319463094a5294a5294a528c631846318c6108c6308c210,[iw 1,iw 3,iw 5,oW (iw 7) (iw 9),iw 7,oW (iw 8) (iw 11),iw 8,iw 10]),(11,1,7,0xa52949ce749ca5394a5294a5294a94a52729ceb59ce739ca529ce5294e7294e5294a739ce529ce729ce729ca5394a5294a5294a5294a5294a528c6529ce5294a5294a7494e529ce3194a3194a3294a518ca319463194a5294a5294a528c6528c6318c6318c6308c210,[oW (iw 1) (iw 8),iw 3,iw 5,iw 7,oW (iw 8) (iw 11),iw 9,iw 10]),(11,1,8,0xa52949ce749ca538c65294a528c694a52719ce9594e529c63294a318ca5294e328c6739ce529ce729ce729c6328c63194a5294a518c6518c6318c6529ce318ca5294a7494e529ce308ca3194a3194a51846108c61194a5294a528ca328c6528c631842318c6308c210,[iw 1,iw 3,oW (iw 5) (iw 9),iw 5,iw 7,oW (iw 8) (iw 11),iw 8,iw 10]),(11,1,8,0x9d2749ca739ca3294a518c65294a93a527294ab59ce529ca519ce318ca528ce5194a739ce3194a7194a719ca5394a5294a5294a5294a5294a52842529ce52946328ca5494e529ce3194a1094a3294a518ca319463194a5294a5294a528c6528c6318c6318c6308c210,[iw 1,iw 3,oW (iw 5) (iw 10),iw 7,oW (iw 8) (iw 11),iw 8,iw 9,iw 10]),(11,1,8,0x9ce7394a54946328c6318c6318c673a52729ceb59ce739ca529ce5294e7194e5294a739ce3194a519ce7194a5394a5294a518c63294a5294a528c6319ce5294a5294a7494a529ce1194a3194a3294a508ca31946308c6318c63194a528c652846308c6318c6108c210,[oW (iw 1) (iw 8),iw 1,iw 3,iw 5,iw 7,oW (iw 8) (iw 11),iw 9,iw 10]),(11,1,8,0x9ce7394a54946328c6318c6318c673a52729ceb59ce739ca529ce5294e7194e5294a739ce3194a519ce7194a5394a5294a518c63294a5294a528c6319ce5294a5294a7494a529ce1194a3194a3294a508ca31946308c6318c63194a528c652846308c6318c6108c210,[oW (iw 1) (iw 5),iw 1,iw 3,iw 7,oW (iw 8) (iw 11),iw 8,iw 9,iw 10]),(11,1,9,0x9d27494a539c6328ca31842318ca93a527194ab59ca529465194e118ca518ce518ca739ce3194a5194a7194a528ca3294a518c631946528ca32842319ce32946328ca5394e529ce1194a1094a328c65084a319463094a5294a5294a528c631846318c6108c6308c210,[iw 1,iw 3,iw 5,oW (iw 7) (iw 10),iw 7,oW (iw 8) (iw 11),iw 8,iw 9,iw 10]),(11,1,8,0xa529494a749c63394a318c65294a949ce519ceb59ce529c63194a318ce728ce5194a7394e319ce7194a719c6338c63194a3294a5294a5294a52842529ce5294a318c67494e529ce318ca1094a3294a518ca318c6318ca528ca528c631842318c2318c6318c6308c210,[iw 1,oW (iw 3) (iw 10),iw 3,iw 5,iw 7,oW (iw 8) (iw 11),iw 8,iw 9]),(11,1,8,0x9d2749ca739ca3294a518c65294a93a527294ab59ce529ca519ce318ca528ce5194a739ce3194a7194a719ca5394a5294a5294a5294a5294a52842529ce52946328ca5494e529ce3194a1094a3294a518ca319463194a5294a5294a528c6528c6318c6318c6308c210,[iw 1,iw 3,iw 5,oW (iw 7) (iw 10),oW (iw 8) (iw 11),iw 8,iw 9,iw 10])]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ac2 : ∀ s∈vk,b6 (lz 0) (mz 0) gq 13 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[vk,A8,A9,D6,G1] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact sc2
 · exact sc3
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · exact sc4
 · exact sc5
 · exact sc6
 · exact sc7
 · exact sc8
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sc1 : b6 (lz 0) (mz 0) gq 13 (12+1) 12 1 8 0xa52949ce749ca5394a5294a5294a94a52729ceb59ce739ca529ce5294e7294e5294a739ce529ce729ce729ca5394a5294a5294a5294a5294a528c6529ce5294a5294a7494e529ce3194a3194a3294a518ca319463194a5294a5294a528c6528c6318c6318c6308c210 [iw 1,iw 3,iw 5,iw 7,oW (iw 8) (iw 11),iw 8,iw 9,iw 10]=false:=by rw[r4,<-i8 (F:=b6 (lz 0) (mz 0) gq 13 12) ac2];decide +kernel
def vh : List (ℕ × ℕ × ℕ × ℕ × List W):=[(12,1,8,0xa52949ce749ca5394a5294a5294a94a52729ceb59ce739ca529ce5294e7294e5294a739ce529ce729ce729ca5394a5294a5294a5294a5294a528c6529ce5294a5294a7494e529ce3194a3194a3294a518ca319463194a5294a5294a528c6528c6318c6318c6308c210,[iw 1,iw 3,iw 5,iw 7,oW (iw 8) (iw 11),iw 8,iw 9,iw 10])]
lemma ab9 : ∀ s∈vh,b6 (lz 0) (mz 0) gq 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[vh,A8,A9,D6,G1] at hs;subst hs;exact sc1
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ac6 : chk [] (pr cut6 0) 0 13 1 (2^559) 0=false:=by rw[<-d4,<-i8 (F:=b6 (lz 0) (mz 0) gq 13 13) ab9];decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ag3 : b6 (lz 0) (mz 0) gq 13 13 12 1 9 0xa52949ce749ca538c65294a528c694a52719ce9594e529c63294a318ca5294e328c6739ce529ce729ce729c6328c63194a5294a518c6518c6318c6529ce318ca5294a7494e529ce308ca3194a3194a51846108c61194a5294a528ca328c6528c631842318c6308c210 [iw 1,iw 3,oW (iw 5) (iw 8),iw 5,iw 7,iw 8,iw 9,iw 10,iw 11]=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ag4 : b6 (lz 0) (mz 0) gq 13 13 12 1 8 0xa52949ce749ca5394a5294a5294a94a52729ceb59ce739ca529ce5294e7294e5294a739ce529ce729ce729ca5394a5294a5294a5294a5294a528c6529ce5294a5294a7494e529ce3194a3194a3294a518ca319463194a5294a5294a528c6528c6318c6318c6308c210 [iw 1,iw 3,oW (iw 5) (iw 8),iw 7,iw 8,iw 9,iw 10,iw 11]=false:=by decide +kernel
def rb : List (ℕ × ℕ × ℕ × ℕ × List W):=[(12,1,9,0xa52949ce749ca538c65294a528c694a52719ce9594e529c63294a318ca5294e328c6739ce529ce729ce729c6328c63194a5294a518c6518c6318c6529ce318ca5294a7494e529ce308ca3194a3194a51846108c61194a5294a528ca328c6528c631842318c6308c210,[iw 1,iw 3,oW (iw 5) (iw 8),iw 5,iw 7,iw 8,iw 9,iw 10,iw 11]),(12,1,8,0xa52949ce749ca5394a5294a5294a94a52729ceb59ce739ca529ce5294e7294e5294a739ce529ce729ce729ca5394a5294a5294a5294a5294a528c6529ce5294a5294a7494e529ce3194a3194a3294a518ca319463194a5294a5294a528c6528c6318c6318c6308c210,[iw 1,iw 3,oW (iw 5) (iw 8),iw 7,iw 8,iw 9,iw 10,iw 11])]
lemma xd : ∀ s∈rb,b6 (lz 0) (mz 0) gq 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[rb,A8,A9,D6,G1] at hs
 rcases hs with rfl|rfl
 · exact ag3
 · exact ag4
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ac7 : chk [] (pr cut6 0) 0 13 1 (2^375) 0=false:=by rw[<-d4,<-i8 (F:=b6 (lz 0) (mz 0) gq 13 13) xd];decide +kernel
def rj : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,1,8,0x9525494a729c63194a318c65294a929ce518c6b59ce529c63194a318c6328ce5194a7394e318c67194a719c6338c63194a3294a5294a5294a52842529ce52942318c63494e529ce318ca1094a3294a518ca318c6318ca528ca528c631842318c2318c6318c6308c210,[iw 1,iw 5,iw 7,oW (iw 8) (iw 11),iw 8,iw 9,iw 10,aW (iw 3) (iw 10)]),(11,1,8,0x8ce3394a73942108c610842528c6719ce5194ab5a5252a463294a318c632952729ce949d2108425094a90946338c6319ce518c63294a7294a528c6319ce52946318c6349ca739ce118ca1094a5294a508ca318ca3084631846318c6318c631842508c6318c6118c210,[oW (iw 1) (iw 9),iw 1,iw 5,iw 7,iw 8,iw 10,aW (iw 3) (iw 10),iw 11]),(11,1,8,0x952549ce939c6318c6318c6738c6929ce5094a959d231a42128c610842139525294a949d2318c67194a919c212842109ce5294a518c6718c6318c6529ce318c6318c6349ce739ce3084a1094a5194a518461084a118ca528ca52846118c6318c251842318c6318c210,[iw 1,oW (iw 5) (iw 9),iw 5,iw 7,iw 8,iw 10,aW (iw 3) (iw 10),iw 11])]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma xj : ∀ s∈rj,b6 (lz 0) (mz 0) gq 13 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[rj,A8,A9,D6,G1] at hs
 rcases hs with rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ag5 : b6 (lz 0) (mz 0) gq 13 (12+1) 12 1 8 0x952549ce939c63194a318c67394a929ce5194ab5a5252a463294a318c633952729ce949d2318c67194a919c6338c6319ce5294a5294a7294a528c6529ce52946318c6349ce739ce318ca1094a5294a518ca318ca318ca528ca528c6318c6318c2518c6318c6318c210 [iw 1,iw 5,iw 7,iw 8,iw 9,iw 10,aW (iw 3) (iw 10),iw 11]=false:=by rw[r4,<-i8 (F:=b6 (lz 0) (mz 0) gq 13 12) xj];decide +kernel
def rc : List (ℕ × ℕ × ℕ × ℕ × List W):=[(12,1,8,0x952549ce939c63194a318c67394a929ce5194ab5a5252a463294a318c633952729ce949d2318c67194a919c6338c6319ce5294a5294a7294a528c6529ce52946318c6349ce739ce318ca1094a5294a518ca318ca318ca528ca528c6318c6318c2518c6318c6318c210,[iw 1,iw 5,iw 7,iw 8,iw 9,iw 10,aW (iw 3) (iw 10),iw 11])]
lemma xe : ∀ s∈rc,b6 (lz 0) (mz 0) gq 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[rc,A8,A9,D6,G1] at hs;subst hs;exact ag5
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ac8 : chk [] (pr cut6 0) 0 13 1 (2^250) 0=false:=by rw[<-d4,<-i8 (F:=b6 (lz 0) (mz 0) gq 13 13) xe];decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ag6 : b6 (lz 0) (mz 0) gq 13 13 12 1 7 0xa5294a52959ca5394a5294a7394a94a5272a52b5a5273a4a539ce5294e739d2739ce94a52529ce729ce929ca5394a529ce7294a5294a7294a5294a529ce5294e5294a749ce739ce3194a3194a5294a518ca3194a3194a5294a5294a5294a528c6518c6318c6318c210 [iw 1,oW (iw 3) (iw 11),iw 5,iw 7,iw 8,iw 9,iw 10]=false:=by decide +kernel
def re : List (ℕ × ℕ × ℕ × ℕ × List W):=[(12,1,7,0xa5294a52959ca5394a5294a7394a94a5272a52b5a5273a4a539ce5294e739d2739ce94a52529ce729ce929ca5394a529ce7294a5294a7294a5294a529ce5294e5294a749ce739ce3194a3194a5294a518ca3194a3194a5294a5294a5294a528c6518c6318c6318c210,[iw 1,oW (iw 3) (iw 11),iw 5,iw 7,iw 8,iw 9,iw 10])]
lemma xf : ∀ s∈re,b6 (lz 0) (mz 0) gq 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[re,A8,A9,D6,G1] at hs;subst hs;exact ag6
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ac9 : chk [] (pr cut6 0) 0 13 1 (2^673) 0=false:=by rw[<-d4,<-i8 (F:=b6 (lz 0) (mz 0) gq 13 13) xf];decide +kernel
def rk : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,1,7,0x9d274a4e949ca3294a518c67394a93a52729ceb5a5252a4a529ce318ca53952729ce94a523194a7194a919ca5394a529ce7294a5294a7294a528c6529ce5294a328ca549ce739ce3194a1094a5294a518ca3194a3194a5294a5294a5294a528c6518c6318c6318c210,[iw 1,iw 3,oW (iw 5) (iw 10),iw 7,iw 8,iw 9,oW (iw 10) (iw 11)]),(11,1,8,0x9d2749ce749c6328ca31842528ca93a52719ceb5a4e529c65294e118ca529527294e94a523194a5194a9194a528ca329ce718c631946728ca328c6319ce3294a328ca539ce739ce1194a1094a528c65084a3194a3094a5294a5294a5294a31846518c6108c6318c210,[iw 1,iw 3,iw 5,oW (iw 7) (iw 9),iw 7,iw 8,oW (iw 10) (iw 11),iw 10])]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma xk : ∀ s∈rk,b6 (lz 0) (mz 0) gq 13 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[rk,A8,A9,D6,G1] at hs
 rcases hs with rfl|rfl
 · decide +kernel
 · decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ag7 : b6 (lz 0) (mz 0) gq 13 (12+1) 12 1 8 0x9d274a4e949ca3294a518c67394a93a52729ceb5a5252a4a529ce318ca53952729ce94a523194a7194a919ca5394a529ce7294a5294a7294a528c6529ce5294a328ca549ce739ce3194a1094a5294a518ca3194a3194a5294a5294a5294a528c6518c6318c6318c210 [iw 1,iw 3,iw 5,iw 7,iw 8,iw 9,oW (iw 10) (iw 11),iw 10]=false:=by rw[r4,<-i8 (F:=b6 (lz 0) (mz 0) gq 13 12) xk];decide +kernel
def rf : List (ℕ × ℕ × ℕ × ℕ × List W):=[(12,1,8,0x9d274a4e949ca3294a518c67394a93a52729ceb5a5252a4a529ce318ca53952729ce94a523194a7194a919ca5394a529ce7294a5294a7294a528c6529ce5294a328ca549ce739ce3194a1094a5294a518ca3194a3194a5294a5294a5294a528c6518c6318c6318c210,[iw 1,iw 3,iw 5,iw 7,iw 8,iw 9,oW (iw 10) (iw 11),iw 10])]
lemma xg : ∀ s∈rf,b6 (lz 0) (mz 0) gq 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[rf,A8,A9,D6,G1] at hs;subst hs;exact ag7
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ad0 : chk [] (pr cut6 0) 0 13 1 (2^609) 0=false:=by rw[<-d4,<-i8 (F:=b6 (lz 0) (mz 0) gq 13 13) xg];decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ag8 : b6 (lz 0) (mz 0) gq 13 13 12 1 8 0x9d274a4e949ca3294a518c67394a93a52729ceb5a5252a4a529ce318ca53952729ce94a523194a7194a919ca5394a529ce7294a5294a7294a528c6529ce5294a328ca549ce739ce3194a1094a5294a518ca3194a3194a5294a5294a5294a528c6518c6318c6318c210 [iw 1,iw 3,iw 5,oW (iw 7) (iw 10),iw 8,iw 9,iw 10,iw 11]=false:=by decide +kernel
def rg : List (ℕ × ℕ × ℕ × ℕ × List W):=[(12,1,8,0x9d274a4e949ca3294a518c67394a93a52729ceb5a5252a4a529ce318ca53952729ce94a523194a7194a919ca5394a529ce7294a5294a7294a528c6529ce5294a328ca549ce739ce3194a1094a5294a518ca3194a3194a5294a5294a5294a528c6518c6318c6318c210,[iw 1,iw 3,iw 5,oW (iw 7) (iw 10),iw 8,iw 9,iw 10,iw 11])]
lemma xh : ∀ s∈rg,b6 (lz 0) (mz 0) gq 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[rg,A8,A9,D6,G1] at hs;subst hs;exact ag8
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ad1 : chk [] (pr cut6 0) 0 13 1 (2^146) 0=false:=by rw[<-d4,<-i8 (F:=b6 (lz 0) (mz 0) gq 13 13) xh];decide +kernel
def rl : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,1,8,0x9d2749ca739ca3294a518c65294a93a527294ab59ce529ca519ce318ca528ce5194a739ce3194a7194a719ca5394a5294a5294a5294a5294a52842529ce52946328ca5494e529ce3194a1094a3294a518ca319463194a5294a5294a528c6528c6318c6318c6308c210,[iw 1,oW (iw 3) (iw 11),iw 5,iw 7,oW (iw 8) (iw 10),iw 8,iw 9,iw 10])]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma xl : ∀ s∈rl,b6 (lz 0) (mz 0) gq 13 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[rl,A8,A9,D6,G1] at hs;subst hs;decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ag9 : b6 (lz 0) (mz 0) gq 13 (12+1) 12 1 9 0x9d2749ca739ca3294a518c65294a93a527294ab59ce529ca519ce318ca528ce5194a739ce3194a7194a719ca5394a5294a5294a5294a5294a52842529ce52946328ca5494e529ce3194a1094a3294a518ca319463194a5294a5294a528c6528c6318c6318c6308c210 [iw 1,iw 3,iw 5,iw 7,oW (iw 8) (iw 10),iw 8,iw 9,iw 10,iw 11]=false:=by rw[r4,<-i8 (F:=b6 (lz 0) (mz 0) gq 13 12) xl];decide +kernel
def rh : List (ℕ × ℕ × ℕ × ℕ × List W):=[(12,1,9,0x9d2749ca739ca3294a518c65294a93a527294ab59ce529ca519ce318ca528ce5194a739ce3194a7194a719ca5394a5294a5294a5294a5294a52842529ce52946328ca5494e529ce3194a1094a3294a518ca319463194a5294a5294a528c6528c6318c6318c6308c210,[iw 1,iw 3,iw 5,iw 7,oW (iw 8) (iw 10),iw 8,iw 9,iw 10,iw 11])]
lemma xi : ∀ s∈rh,b6 (lz 0) (mz 0) gq 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[rh,A8,A9,D6,G1] at hs;subst hs;exact ag9
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ad2 : chk [] (pr cut6 0) 0 13 1 (2^136) 0=false:=by rw[<-d4,<-i8 (F:=b6 (lz 0) (mz 0) gq 13 13) xi];decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ad3 : chk [] (pr cut6 0) 0 13 1 (2^200) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ad4 : chk [] (pr cut6 0) 0 13 1 (2^425) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ad5 : chk [] (pr cut6 0) 0 13 1 (2^339) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma aa9 : chk [] (pr cut6 0) 0 13 1 (2^60) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ab0 : chk [] (pr cut6 0) 0 13 1 (2^143+2^174+2^541+2^569) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ab1 : chk [] (pr cut6 0) 0 13 1 (2^96+2^442+2^594) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ab2 : chk [] (pr cut6 0) 0 13 1 (2^100+2^252+2^343+2^489) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ab3 : chk [] (pr cut6 0) 0 13 1 (2^36+2^210+2^508+2^544+2^554) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ab4 : chk [] (pr cut6 0) 0 13 1 0x40000000000000000008000000000000008004000400000000000000000000000040204004004010401000010401000000040000000000100000000000011800000008100400000000400000c000000000000 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ab5 : chk [] (pr cut6 0) 0 13 1 0x1fffbfffffffffffdfffbff7ffdff7bfedffff7ffafffbdfffffffffffbfffdfffffffbfdfb7fbffbfe73feffffefbfefffffffbfebfffffffefbfeffffffbfee7ffb7eff7effbfeefffffbffeff3ffefffffffff 1=false:=by decide +kernel
def gm1 : List (ℕ × ℕ):=[(2^559,0),(2^375,0),(2^250,0),(2^673,0),(2^609,0),(2^146,0),(2^136,0),(2^200,0),(2^425,0),(2^339,0),(2^60,0),(2^143+2^174+2^541+2^569,0),(2^96+2^442+2^594,0),(2^100+2^252+2^343+2^489,0),(2^36+2^210+2^508+2^544+2^554,0),(0x40000000000000000008000000000000008004000400000000000000000000000040204004004010401000010401000000040000000000100000000000011800000008100400000000400000c000000000000,0),(0x1fffbfffffffffffdfffbff7ffdff7bfedffff7ffafffbdfffffffffffbfffdfffffffbfdfb7fbffbfe73feffffefbfefffffffbfebfffffffefbfeffffffbfee7ffb7eff7effbfeefffffbffeff3ffefffffffff,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma gc1 : mFull gm1=true:=by decide +kernel
lemma gk1 : ∀ p∈gm1,chk [] (pr cut6 0) 0 13 1 p.1 p.2=false:=by
 intro p hp;simp only[gm1,A8,A9,D6,G1] at hp
 rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
 · subst h;exact ac6
 · subst h;exact ac7
 · subst h;exact ac8
 · subst h;exact ac9
 · subst h;exact ad0
 · subst h;exact ad1
 · subst h;exact ad2
 · subst h;exact ad3
 · subst h;exact ad4
 · subst h;exact ad5
 · subst h;exact aa9
 · subst h;exact ab0
 · subst h;exact ab1
 · subst h;exact ab2
 · subst h;exact ab3
 · subst h;exact ab4
 · subst h;exact ab5
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ad6 : chk [] (pr cut6 0) 0 13 2 (2^559) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ad7 : chk [] (pr cut6 0) 0 13 2 (2^375+2^385+2^494+2^541) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ad8 : chk [] (pr cut6 0) 0 13 2 (2^174+2^489+2^609) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ad9 : chk [] (pr cut6 0) 0 13 2 (2^51+2^146+2^425) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ae0 : chk [] (pr cut6 0) 0 13 2 (2^250+2^339) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ae1 : chk [] (pr cut6 0) 0 13 2 (2^136+2^594+2^673) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ae2 : chk [] (pr cut6 0) 0 13 2 (2^143+2^200+2^328+2^554+2^569) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ae3 : chk [] (pr cut6 0) 0 13 2 (2^60+2^96+2^100+2^210+2^366) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ae4 : chk [] (pr cut6 0) 0 13 2 0x1fffffffffffffffdfffbfffffdff7bffdfffffffffffbdfffffffffffffffdfffffffffdff7fbffffff7fefffffffffffffffffffbfffffffffbfeffffffbffffffb7effffffffeeffffffffeff7ffffffffffff 1=false:=by decide +kernel
def gm2 : List (ℕ × ℕ):=[(2^559,0),(2^375+2^385+2^494+2^541,0),(2^174+2^489+2^609,0),(2^51+2^146+2^425,0),(2^250+2^339,0),(2^136+2^594+2^673,0),(2^143+2^200+2^328+2^554+2^569,0),(2^60+2^96+2^100+2^210+2^366,0),(0x1fffffffffffffffdfffbfffffdff7bffdfffffffffffbdfffffffffffffffdfffffffffdff7fbffffff7fefffffffffffffffffffbfffffffffbfeffffffbffffffb7effffffffeeffffffffeff7ffffffffffff,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma gc2 : mFull gm2=true:=by decide +kernel
lemma gk2 : ∀ p∈gm2,chk [] (pr cut6 0) 0 13 2 p.1 p.2=false:=by
 intro p hp;simp only[gm2,A8,A9,D6,G1] at hp
 rcases hp with h|h|h|h|h|h|h|h|h
 · subst h;exact ad6
 · subst h;exact ad7
 · subst h;exact ad8
 · subst h;exact ad9
 · subst h;exact ae0
 · subst h;exact ae1
 · subst h;exact ae2
 · subst h;exact ae3
 · subst h;exact ae4
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ae5 : chk [] (pr cut6 0) 0 13 3 0x2000000000000000200000000000080010000000000000000000000000000000000000002008000000000000000000000000000000400000000000000000040000000000000000000000000000008000000000000 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ae6 : chk [] (pr cut6 0) 0 13 3 0x1fffffffffffffffdffffffffffff7ffefffffffffffffffffffffffffffffffffffffffdff7ffffffffffffffffffffffffffffffbffffffffffffffffffbffffffffffffffffffffffffffffff7ffffffffffff 1=false:=by decide +kernel
def gm3 : List (ℕ × ℕ):=[(0x2000000000000000200000000000080010000000000000000000000000000000000000002008000000000000000000000000000000400000000000000000040000000000000000000000000000008000000000000,0),(0x1fffffffffffffffdffffffffffff7ffefffffffffffffffffffffffffffffffffffffffdff7ffffffffffffffffffffffffffffffbffffffffffffffffffbffffffffffffffffffffffffffffff7ffffffffffff,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma gc3 : mFull gm3=true:=by decide +kernel
lemma gk3 : ∀ p∈gm3,chk [] (pr cut6 0) 0 13 3 p.1 p.2=false:=by
 intro p hp;simp only[gm3,A8,A9,D6,G1] at hp
 rcases hp with h|h
 · subst h;exact ae5
 · subst h;exact ae6
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ae7 : chk [] (pr cut6 0) 0 13 4 FF 1=false:=by decide +kernel
def gm4 : List (ℕ × ℕ):=[(FF,1)]
lemma gc4 : mFull gm4=true:=ffull
lemma gk4 : ∀ p∈gm4,chk [] (pr cut6 0) 0 13 4 p.1 p.2=false:=by intro p hp;simp only[gm4,A9] at hp;subst hp;exact ae7
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ae8 : chk [] (pr cut6 0) 0 13 5 FF 1=false:=by decide +kernel
def gm5 : List (ℕ × ℕ):=[(FF,1)]
lemma gc5 : mFull gm5=true:=ffull
lemma gk5 : ∀ p∈gm5,chk [] (pr cut6 0) 0 13 5 p.1 p.2=false:=by intro p hp;simp only[gm5,A9] at hp;subst hp;exact ae8
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ae9 : chk [] (pr cut6 0) 0 13 6 FF 1=false:=by decide +kernel
def gm6 : List (ℕ × ℕ):=[(FF,1)]
lemma gc6 : mFull gm6=true:=ffull
lemma gk6 : ∀ p∈gm6,chk [] (pr cut6 0) 0 13 6 p.1 p.2=false:=by intro p hp;simp only[gm6,A9] at hp;subst hp;exact ae9
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma af0 : chk [] (pr cut6 0) 0 13 7 FF 1=false:=by decide +kernel
def gm7 : List (ℕ × ℕ):=[(FF,1)]
lemma gc7 : mFull gm7=true:=ffull
lemma gk7 : ∀ p∈gm7,chk [] (pr cut6 0) 0 13 7 p.1 p.2=false:=by intro p hp;simp only[gm7,A9] at hp;subst hp;exact af0
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma af1 : chk [] (pr cut6 0) 0 13 8 FF 1=false:=by decide +kernel
def gm8 : List (ℕ × ℕ):=[(FF,1)]
lemma gc8 : mFull gm8=true:=ffull
lemma gk8 : ∀ p∈gm8,chk [] (pr cut6 0) 0 13 8 p.1 p.2=false:=by intro p hp;simp only[gm8,A9] at hp;subst hp;exact af1
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma af2 : chk [] (pr cut6 0) 0 13 9 FF 1=false:=by decide +kernel
def gm9 : List (ℕ × ℕ):=[(FF,1)]
lemma gc9 : mFull gm9=true:=ffull
lemma gk9 : ∀ p∈gm9,chk [] (pr cut6 0) 0 13 9 p.1 p.2=false:=by intro p hp;simp only[gm9,A9] at hp;subst hp;exact af2
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma aa5 : chk [] (pr cut6 0) 0 13 10 FF 1=false:=by decide +kernel
def tm : List (ℕ × ℕ):=[(FF,1)]
lemma af3 : mFull tm=true:=ffull
lemma af7 : ∀ p∈tm,chk [] (pr cut6 0) 0 13 10 p.1 p.2=false:=by intro p hp;simp only[tm,A9] at hp;subst hp;exact aa5
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma aa6 : chk [] (pr cut6 0) 0 13 11 FF 1=false:=by decide +kernel
def tn : List (ℕ × ℕ):=[(FF,1)]
lemma af4 : mFull tn=true:=ffull
lemma af8 : ∀ p∈tn,chk [] (pr cut6 0) 0 13 11 p.1 p.2=false:=by intro p hp;simp only[tn,A9] at hp;subst hp;exact aa6
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma aa7 : chk [] (pr cut6 0) 0 13 12 FF 1=false:=by decide +kernel
def tp : List (ℕ × ℕ):=[(FF,1)]
lemma af5 : mFull tp=true:=ffull
lemma af9 : ∀ p∈tp,chk [] (pr cut6 0) 0 13 12 p.1 p.2=false:=by intro p hp;simp only[tp,A9] at hp;subst hp;exact aa7
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma aa8 : chk [] (pr cut6 0) 0 13 13 FF 1=false:=by decide +kernel
def tq : List (ℕ × ℕ):=[(FF,1)]
lemma af6 : mFull tq=true:=ffull
lemma ag0 : ∀ p∈tq,chk [] (pr cut6 0) 0 13 13 p.1 p.2=false:=by intro p hp;simp only[tq,A9] at hp;subst hp;exact aa8
lemma rAll : ∀ t≤ 13,(∃ e∈(pr cut6 0),14≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk [] (pr cut6 0) 0 13 t p.1 p.2=false:=by
 intro t ht
 interval_cases t
 · exact A5 ⟨gm0,gc0,gk0⟩
 · exact A5 ⟨gm1,gc1,gk1⟩
 · exact A5 ⟨gm2,gc2,gk2⟩
 · exact A5 ⟨gm3,gc3,gk3⟩
 · exact A5 ⟨gm4,gc4,gk4⟩
 · exact A5 ⟨gm5,gc5,gk5⟩
 · exact A5 ⟨gm6,gc6,gk6⟩
 · exact A5 ⟨gm7,gc7,gk7⟩
 · exact A5 ⟨gm8,gc8,gk8⟩
 · exact A5 ⟨gm9,gc9,gk9⟩
 · exact A5 ⟨tm,af3,af7⟩
 · exact A5 ⟨tn,af4,af8⟩
 · exact A5 ⟨tp,af5,af9⟩
 · exact A5 ⟨tq,af6,ag0⟩
theorem iroot : ∀ q< 14,¬ SolB (mz 0) (tz 0) q 13 (C (mz 0) (WZ [] 0)) :=
 rootB rOk (by decide) (λ e he=>bAll e (E5 he)) rAll
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m:ℕ)
def gv (w:List ℕ)(g:Gate):ℕ:=match g.op,g.inputs with
 | .and,[]=>m
 | .and,[i]=>w.getD i 0
 | .and,i :: j :: _=>w.getD i 0&&&w.getD j 0
 | .or,[]=>0
 | .or,[i]=>w.getD i 0
 | .or,i :: j :: _=>w.getD i 0|||w.getD j 0
 | .not,[]=>m
 | .not,i :: _=>w.getD i 0^^^m
 | _,_=>0
def ex (gs:List Gate)(w:List ℕ):List ℕ:=gs.foldl (λ w g=>w++[gv m w g]) w
lemma x8 {S:Set ℕ}{w:Y ℕ}(e:∀ x∈w,x∈S)(d:0∈S)(i:ℕ):w.getD i 0∈S:=by
 rw[List.getD_eq_getElem?_getD]
 by_cases h:i< w.length
 · rw[List.getElem?_eq_getElem h];exact e _ (List.getElem_mem h)
 · rw[List.getElem?_eq_none (by omega)];exact d
lemma wt {w:Y ℕ}(d:∀ x∈w,x&&&m=x)(g:Gate):gv m w g&&&m=gv m w g:=by
 have rd:∀ i,w.getD i 0&&&m=w.getD i 0:=λ i=>x8 (S:={x|x&&&m=x}) d (by simp) i;unfold gv
 split
 · simp
 · exact rd _
 · rw[E9,rd]
 · simp
 · exact rd _
 · rw[Nat.and_or_distrib_right,rd,rd]
 · simp
 · rw[u7 (J2 m),rd]
 · simp
lemma vr {d:Y Gate}:∀ {w:Y ℕ},(∀ x∈w,x&&&m=x)->∀ x∈ex m d w,x&&&m=x:=by
 induction d with
 | nil=>intro w hw;exact hw
 | cons g d ih =>
  intro w hw;refine ih (w:=w++[gv m w g]) λ x hx=>?_;simp only[C7,A9] at hx
  rcases hx with hx|rfl
  · exact hw x hx
  · exact wt m hw g
lemma gk (w:Y ℕ)(b i:ℕ):(w.map (λ x=>x.testBit b)).getD i false=(w.getD i 0).testBit b:=by
 rw[List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
 cases w[i]?<;>simp
lemma wq {b:ℕ}(hb:m.testBit b=true)(w:Y ℕ)(g:Gate)(hg:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) : (gv m w g).testBit b=g.op.eval (g.inputs.map λ i=>(w.map (λ x=>x.testBit b)).getD i false):=by
 have e1:∀ l,GateOp.and.eval l=l.all id:=λ_=>rfl;have e2:∀ l,GateOp.or.eval l=l.any id:=λ_=>rfl;have e3:∀ l,GateOp.not.eval l=!(l.headD false):=λ_=>rfl;obtain⟨o,l⟩:=g;obtain⟨e,d⟩:=hg;simp only[gk];simp only[D8,Set.mem_singleton_iff] at e;simp only at d
 rcases e with rfl|rfl|rfl
 · match l,d with
   | [],_=>simp[gv,e1,hb]
   | [i],_=>simp[gv,e1]
   | [i,j],_=>simp[gv,e1]
 · match l,d with
   | [],_=>simp[gv,e2]
   | [i],_=>simp[gv,e2]
   | [i,j],_=>simp[gv,e2]
 · match l,d with
   | [],_=>simp[gv,e3,hb]
   | [i],_=>simp[gv,e3,hb]
   | [i,j],_=>simp[gv,e3,hb]
lemma vq {b:ℕ}(hb:m.testBit b=true)(d:Y Gate):∀ (w:Y ℕ), (∀ g∈d,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> (ex m d w).map (λ x=>x.testBit b) = d.foldl (λ w g=>w++[g.op.eval (g.inputs.map λ i=>w.getD i false)]) (w.map (λ x=>x.testBit b)):=by
 induction d with
 | nil=>intro w _;rfl
 | cons g d ih =>intro w hg;rw[List.foldl_cons,<-wq m hb w g (hg g H0)];have:=ih (w++[gv m w g]) (λ x hx=>hg x (D7 _ hx));rw[J1] at this;exact this
def isN : GateOp->Bool
 | .not=>true
 | _=>false
def nN (gs:List Gate):ℕ:=(gs.filter λ g=>isN g.op).length
lemma ab7 (D:Circuit):nN D.gates=PEqualNP.NotBracket.notCount D:=by unfold nN PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma ex_solB {T:ℕ}(f:Y Gate):∀ (w:Y ℕ) (S:Set ℕ) (u:ℕ),(∀ x∈w,x∈S)->0∈S->m∈S -> (∀ g∈f,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> nN f≤ u -> (∃ i,(ex m f w).getD i 0=T)->SolB m T f.length u S:=by
 induction f with
 | nil =>rintro w S u hw h0 _ _ _ ⟨i,rfl⟩;exact .done (x8 hw h0 i)
 | cons g f ih =>
  intro w S u hw h0 hm hg hu hT;have n:=λ x hx=>hg x (D7 _ hx);have rd:=λ i=>x8 hw h0 i
  have k:nN f≤ u :=le_trans (((List.sublist_cons_self g f).filter (λ g=>isN g.op)).length_le) hu
  have e:gv m w g∈S->SolB m T (g :: f).length u S:=λ h =>
   (ih (w++[gv m w g]) S u (λ x hx=>by
    simp only[C7,A9] at hx
    rcases hx with hx|rfl
    · exact hw x hx
    · exact h) h0 hm n k hT).mono (by simp) le_rfl H8
  have go:∀ u',nN f≤ u' ->
    SolB m T f.length u' (insert (gv m w g) S):=λ u' hu2=>ih (w++[gv m w g]) _ u' (λ x hx=>by
    simp only[C7,A9] at hx
    rcases hx with hx|rfl
    · exact A5 (hw x hx)
    · exact A6 rfl) (A5 h0) (A5 hm) n hu2 hT
  obtain⟨t,z⟩:=hg g H0;obtain⟨o,l⟩:=g;simp only[D8,Set.mem_singleton_iff] at t
  rcases t with rfl|rfl|rfl
  · match l with
    | []=>exact e hm
    | [i]=>exact e (rd i)
    | i :: j :: _=>exact .bi (d:=false) (rd i) (rd j) (go u k)
  · match l with
    | []=>exact e h0
    | [i]=>exact e (rd i)
    | i :: j :: _=>exact .bi (d:=true) (rd i) (rd j) (go u k)
  · match l with
    | []=>exact e hm
    | i :: _ =>
     have h1:nN f+1≤ u:=by simpa[nN,C5,isN] using hu
     obtain⟨v,rfl⟩:∃ v,u=v+1:=⟨u - 1,by omega⟩;exact .un (rd i) (go v (by omega))
end circuit
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ab6 : mz 0< 2 ^ (2*NN):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ul : (List.range (2*NN)).all (λ k=>!(mz 0).testBit k || (List.finRange 6).any λ i=>(List.finRange 6).any λ j => (rawP.map (λ x=>x.testBit k) == PEqualNP.Represents.oneEach i j) && (TG.testBit k == Nat.testBit 2188758371 (6*i.val+j.val)))=true:=by decide +kernel
theorem xb (gates:Y Gate)(o:ℕ)(hD:FanInTwo ⟨gates,o⟩)(hf:∀ i j:Fin 6,Circuit.eval ⟨gates,o⟩ (PEqualNP.Represents.oneEach i j)=Nat.testBit 2188758371 (6*i.val+j.val)) : (ex (mz 0) gates (rawP.map (·&&&mz 0))).getD o 0=tz 0:=by
 have d:∀ x∈rawP.map (·&&&mz 0),x&&&mz 0=x:=by intro x hx;simp only[D3] at hx;obtain⟨w,_,rfl⟩:=hx;rw[E9,J2]
 have t:∀ x∈ex (mz 0) gates (rawP.map (·&&&mz 0)),x&&&mz 0=x:=vr (mz 0) d;have h:=x8 (S:={x|x&&&mz 0=x}) t (by simp) o;apply A7;intro k;have e1:=congrArg (λ x=>x.testBit k) h;simp only[A3] at e1;rw[<-e1];have v:(tz 0).testBit k=(TG.testBit k&&(mz 0).testBit k):=by simp only[tz,nl,A3]
 rw[v]
 cases hk:(mz 0).testBit k with
 | false=>simp only[Bool.and_false]
 | true =>
  simp only[G7]
  have f:k< 2*NN:=by
   by_contra hge
   have z:(mz 0).testBit k=false :=K1 (lt_of_lt_of_le ab6 (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
   rw[z] at hk;exact Bool.noConfusion hk
  have hm:=E4.1 ul k (K2.2 f);simp only[hk,J0,Bool.false_or,J9,B3,beq_iff_eq] at hm;obtain⟨i,_,j,_,n,h0⟩:=hm
  have e:(rawP.map (·&&&mz 0)).map (λ x=>x.testBit k)=PEqualNP.Represents.oneEach i j:=by rw[<-n];simp only[List.map_map,Function.comp_def,A3,hk,G7]
  rw[<-gk,vq (mz 0) hk gates _ hD,e,h0];exact hf i j
theorem bridgeB (D:Circuit)(d:FanInTwo D)(u:ℕ)(f:PEqualNP.NotBracket.notCount D≤ u)(e:∀ i j:Fin 6,D.eval (PEqualNP.Represents.oneEach i j)=Nat.testBit 2188758371 (6*i.val+j.val)) : SolB (mz 0) (tz 0) D.size u (C (mz 0) (WZ [] 0)):=by
 obtain⟨gates,o⟩:=D
 exact ex_solB (mz 0) gates (rawP.map (·&&&mz 0)) (C (mz 0) (WZ [] 0)) u
  (λ x hx=>by
   simp only[D3] at hx;obtain⟨w,hw,rfl⟩:=hx
   exact A6 ⟨w,by simp[ad,hw],rfl⟩)
  (A5 (Set.mem_insert _ _)) (A5 (Set.mem_insert_of_mem _ rfl)) d
  (by rw[show nN gates=PEqualNP.NotBracket.notCount ⟨gates,o⟩ from ab7 ⟨gates,o⟩];exact f) ⟨o,xb gates o d e⟩
theorem ncount_le (D:Circuit):PEqualNP.NotBracket.notCount D≤ D.size :=
 List.length_filter_le _ _
def witness : PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[1,6]⟩,⟨.or,[0,9]⟩,⟨.or,[2,13]⟩,⟨.or,[11,12]⟩,⟨.or,[1,3]⟩,⟨.and,[15,14]⟩,⟨.or,[2,16]⟩,⟨.or,[7,17]⟩,⟨.and,[18,19]⟩,⟨.and,[3,11]⟩,⟨.or,[20,21]⟩,⟨.not,[22]⟩,⟨.or,[19,18]⟩,⟨.and,[24,23]⟩],25⟩
def wOp (m:Bool):PEqualNP.CircuitLowerBounds.GateOp->Bool|.and=>true|.or=>true|.not=>!m|_=>false
lemma w_chk : witness.gates.all (λ g=>wOp false g.op&&Nat.ble g.inputs.length 2)=true:=by decide +kernel
lemma w_ok : PEqualNP.MetaComplexity.FanInTwo witness:=by intro g hg;have h:=E4.1 w_chk g hg;simp only[B3,Nat.ble_eq] at h;obtain⟨op,l⟩:=g;cases op<;>simp_all[wOp]
lemma w_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness:=by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack;decide +kernel
lemma w_size : witness.size≤ 14:=by decide +kernel
lemma w_rep : PEqualNP.Represents.Represents (λ(i j:Fin 6)=>Nat.testBit 2188758371 (6*i.val+j.val)) witness:=by unfold PEqualNP.Represents.Represents;decide +kernel
theorem lower : (∀ C:PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C -> PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C -> PEqualNP.Represents.Represents (λ(i j:Fin 6)=>Nat.testBit 2188758371 (6*i.val+j.val)) C -> 14≤ C.size) :=
 λ D hD _ hf=>by
  by_contra hlt;exact iroot D.size (by omega) ((bridgeB D hD D.size (ncount_le D) hf).mono le_rfl (by omega) H8)
end PEqualNP.Outside.V_meta_125270__k14
open PEqualNP.Outside.V_meta_125270__k14 in
theorem PEqualNP.Outside.V_meta_125270__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2188758371 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2188758371 (6 * i.val + j.val)) C →
  14 ≤ C.size)) :=
  ⟨⟨witness,w_ok,w_rb,w_size,w_rep⟩, lower⟩
