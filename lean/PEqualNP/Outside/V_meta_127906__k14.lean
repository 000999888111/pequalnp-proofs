import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127906__k14
abbrev I:=Finset
abbrev J:=Bool
abbrev Y:=List
abbrev A1:=@Finset.card_insert_of_notMem
abbrev A2:=@List.mem_cons
abbrev A3:=@List.mem_singleton
abbrev A4:=@Or.inr
abbrev A5:=@Or.inl
abbrev A6:=@Finset.mem_insert
abbrev A7:=@Nat.testBit_and
abbrev A8:=@Bool.and_eq_true
abbrev A9:=@Nat.eq_of_testBit_eq
abbrev B1:=@List.not_mem_nil
abbrev B2:=@Nat.eq_of_beq_eq_true
abbrev B3:=@Bool.cond_false
abbrev B4:=@Bool.cond_true
abbrev B5:=@Finset.insert_eq_of_mem
abbrev B6:=@Nat.testBit_xor
abbrev B7:=@or_false
abbrev B8:=@List.map_cons
abbrev B9:=@Nat.ble_eq_true_of_le
abbrev C0:=@List.mem_map_of_mem
abbrev C1:=@Finset.card_insert_le
abbrev C2:=@List.pairwise_cons
abbrev C3:=@Bool.true_and
abbrev C4:=@Bool.and_true
abbrev C5:=@Finset.filter_insert
abbrev C6:=@List.mem_filter
abbrev C7:=@List.mem_append
abbrev C8:=@Ne.symm
abbrev C9:=@Nat.exists_testBit_of_ne_zero
abbrev D0:=@Nat.testBit_shiftRight
abbrev D1:=@Nat.testBit_or
abbrev D2:=@Bool.not_false
abbrev D3:=@List.mem_map
abbrev D4:=@List.filter_cons
abbrev D5:=@List.flatMap_cons
abbrev D6:=@Bool.not_eq_true'
abbrev D7:=@List.nodup_cons
abbrev D8:=@List.mem_cons_of_mem
abbrev D9:=@List.pairwise_map
abbrev E0:=@Bool.eq_false_iff
abbrev E1:=@Finset.insert_erase
abbrev E2:=@Set.mem_insert_iff
abbrev E3:=@List.all_eq_true
abbrev E4:=@List.all_cons
abbrev E5:=@Bool.not_eq_false
abbrev E6:=@ite_eq_left
abbrev E7:=@Finset.insert_comm
abbrev E8:=@Nat.beq_refl
abbrev E9:=@List.all_nil
abbrev F1:=@Bool.or_eq_true
abbrev F2:=@List.mem_of_mem_filter
abbrev F3:=@List.filter_sublist
abbrev F4:=@Finset.coe_insert
abbrev F5:=@List.mem_append_left
abbrev F6:=@Nat.and_assoc
abbrev F7:=@ite_eq_right
abbrev F8:=@Nat.and_comm
abbrev F9:=@decide_eq_true_eq
abbrev G0:=@List.mem_toFinset
abbrev G1:=@List.length_map
abbrev G2:=@Set.insert_subset_insert
abbrev G3:=@Finset.mem_coe
abbrev G4:=@Finset.card_le_card
abbrev G5:=@Set.subset_union_right
abbrev G6:=@Bool.false_eq_true
abbrev G7:=@Nat.le_of_ble_eq_true
abbrev G8:=@List.mem_append_right
abbrev G9:=@not_false_eq_true
abbrev H0:=@List.length_cons
abbrev H1:=@Finset.mem_erase
abbrev H2:=@Nat.eq_zero_or_pos
abbrev H3:=@List.mem_cons_self
abbrev H4:=@false_or
abbrev H5:=@Nat.testBit_two_pow_mul_add
abbrev H6:=@Finset.filter_subset_filter
abbrev H7:=@Nat.beq_eq
abbrev H8:=@Finset.subset_insert
abbrev H9:=@Nat.and_self
abbrev J0:=@Nat.zero_testBit
abbrev J1:=@Finset.mem_insert_of_mem
abbrev J2:=@Nat.testBit_mod_two_pow
abbrev J3:=@List.append_assoc
abbrev J4:=@Nat.ne_of_beq_eq_false
abbrev J5:=@subset_rfl
abbrev J6:=@Finset.ext
abbrev J7:=@List.map_append
abbrev J8:=@List.ne_nil_of_mem
abbrev J9:=@Set.subset_insert
abbrev K0:=@List.nodup_append
abbrev K1:=@Bool.not_true
abbrev K2:=@List.any_eq_true
abbrev K3:=@Nat.testBit_div_two_pow
abbrev K4:=@Nat.testBit_lt_two_pow
abbrev K5:=@List.mem_range
abbrev K6:=@List.perm_iff_count
variable {R:ℕ->ℕ}
def op (d:Bool)(a b:ℕ):ℕ:=bif d then a|||b else a&&&b
lemma g7 (d:J)(a b:ℕ):op d a b=op d b a:=by cases d<;>simp[op,F8,Nat.or_comm]
lemma b8 (d:J)(a b i:ℕ):(op d a b).testBit i = bif d then a.testBit i||b.testBit i else a.testBit i&&b.testBit i:=by cases d<;>simp[op]
lemma dj (d:J)(a:ℕ):op d a a=a:=by cases d<;>simp[op]
def Al (R:ℕ->ℕ)(d:Bool)(a b:ℕ):Prop:=(R a&&&R b)≤ (bif d then 1 else 0)
lemma Al.symm {d:J}{a b:ℕ}(h:Al R d a b):Al R d b a:=by unfold Al at *;rwa[F8]
def Z0 : ℕ->ℕ:=λ_=>0
lemma vf (d:J)(a b:ℕ):Al Z0 d a b:=by simp[Al,Z0]
inductive Sol (R:ℕ->ℕ) (m T:ℕ):ℕ->Set ℕ->Prop
 | done {q:ℕ} {S:Set ℕ}:T∈S->Sol R m T q S
 | un {q:ℕ} {S:Set ℕ} {a:ℕ}:a∈S->Sol R m T q (insert (a^^^m) S)->Sol R m T (q+1) S
 | bi {q:ℕ} {S:Set ℕ} {d:Bool} {a b:ℕ}:a∈S->b∈S->Al R d a b ->
   Sol R m T q (insert (op d a b) S)->Sol R m T (q+1) S
lemma Sol.mono {m T q:ℕ}{S:Set ℕ}(h:Sol R m T q S) : ∀ {q':ℕ} {S':Set ℕ},q≤ q'->S⊆S'->Sol R m T q' S':=by
 induction h with
 | done h=>intro q' S' _ hs;exact .done (hs h)
 | un h _ ih =>intro q' S' hq hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .un (hs h) (ih (by omega) (G2 hs))
 | bi h1 h2 ha _ ih =>intro q' S' hq hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .bi (hs h1) (hs h2) ha (ih (by omega) (G2 hs))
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
 | un ha _ ih=>intro _ hs;exact .un (hs ha) (ih (G2 hs))
 | bi ha hb _ ih=>intro _ hs;exact .bi (hs ha) (hs hb) (ih (G2 hs))
lemma Steps.sol {m T q u S}(h:Steps m T q u S):Sol Z0 m T q S:=by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb (vf _ _ _) ih
def a7 (m T k t:ℕ)(S:Set ℕ):Prop := ∀ q u,u≤ t->q< k->q+t≤ k+u->¬ Steps m T q u S
lemma a7.of_sol {m T k t:ℕ}{S:Set ℕ}(h:∀ q< k,¬ Sol Z0 m T q S):a7 m T k t S :=
 λ q _ _ hq _ hs=>h q hq hs.sol
lemma a7.mono {m T k t:ℕ}{S S':Set ℕ}(h:a7 m T k t S')(d:S⊆S'):a7 m T k t S :=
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
 | @bi k t d a b U _ _ _ ih =>refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (vf _ _ _) (ih.mono le_rfl ?_);intro x hx;simp at hx⊢;grind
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
  · refine⟨k+1,by omega,t+1,insert a (S1.erase (a^^^m)),?_,.un (by rwa[E1 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    · exact ha
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
 | @bi q S d a b ha hb hal _ ih =>
  obtain⟨k,hk,t,S1,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  · by_cases f:a=b
    · subst f;rw[dj] at hs;exact⟨k,by omega,t,S1,λ x hx=>(hs hx).elim (λ e=>e ▸ ha) id,hl⟩
    refine⟨k+1,by omega,t,insert a (insert b (S1.erase (op d a b))),?_,.bi f hal (by rwa[E1 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    · exact ha
    · exact hb
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
def C (m:ℕ)(S:Set ℕ):Set ℕ:=S∪{0,m}
lemma v0 {m:ℕ}{S S':Set ℕ}(h:S⊆S'):C m S⊆C m S':=Set.union_subset_union_left _ h
lemma b6 (m:ℕ)(S:Set ℕ):S⊆C m S:=Set.subset_union_left
def Un (m a:ℕ)(S S':Finset ℕ):Prop:=∃ U,S=insert a U∧S'=insert (a^^^m) U
def Bi (R:ℕ->ℕ)(d:Bool)(a b:ℕ)(S S':Finset ℕ):Prop := a≠b∧∃ U,S=insert a (insert b U)∧S'=insert (op d a b) U∧Al R d a b
lemma Un.live {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S') : Live R m T (k+1) (t+1) S:=by obtain⟨U,rfl,rfl⟩:=h;exact .un d
lemma Bi.live {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(j:Live R m T k t S') : Live R m T (k+1) t S:=by obtain⟨e,U,rfl,rfl,f⟩:=h;exact .bi e f j
lemma Bi.symm {a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S'):Bi R d b a S S':=by obtain⟨e,U,rfl,rfl,f⟩:=h;exact⟨e.symm,U,E7 _ _ _,by rw[g7],f.symm⟩
lemma Un.sub {m a:ℕ}{S S':I ℕ}(h:Un m a S S'):a∈S∧S'⊆insert (a^^^m) S:=by obtain⟨U,rfl,rfl⟩:=h;exact⟨by simp,Finset.insert_subset_insert _ (H8 _ _)⟩
lemma Bi.sub {a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S') : a∈S∧b∈S∧S'⊆insert (op d a b) S:=by obtain⟨_,U,rfl,rfl,_⟩:=h;refine⟨by simp,by simp,Finset.insert_subset_insert _ ?_⟩;intro x hx;simp[hx]
def Min (R:ℕ->ℕ)(m T k t:ℕ)(S:Finset ℕ):Prop:=Live R m T k t S∧a7 m T k t (C m S)
lemma Un.steps {m T a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:Steps m T q u (C m S')) : Steps m T (q+1) (u+1) (C m S):=by
 obtain⟨ha,d⟩:=h.sub;refine .un (a:=a) (b6 _ _ (by simpa using ha)) (e.widen ?_);intro x hx
 rcases hx with hx|hx
 · have:=d hx;simp at this
   rcases this with rfl|h'
   · exact A5 rfl
   · exact A4 (A5 h')
 · exact A4 (A4 hx)
lemma Bi.steps {m T a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(f:Steps m T q u (C m S')) : Steps m T (q+1) u (C m S):=by
 obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (a:=a) (b:=b) (b6 _ _ (by simpa using ha)) (b6 _ _ (by simpa using hb)) (f.widen ?_);intro x hx
 rcases hx with hx|hx
 · have:=e hx;simp at this
   rcases this with rfl|h'
   · exact A5 rfl
   · exact A4 (A5 h')
 · exact A4 (A4 hx)
lemma Un.min {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S')(e:a7 m T (k+1) (t+1) (C m S)):Min R m T k t S' :=
 ⟨d,λ q u hu hq hqt hs=>e (q+1) (u+1) (by omega) (by omega) (by omega) (h.steps hs)⟩
lemma Bi.min {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:Live R m T k t S')(f:a7 m T (k+1) t (C m S)):Min R m T k t S' :=
 ⟨e,λ q u hu hq hqt hs=>f (q+1) u hu (by omega) (by omega) (h.steps hs)⟩
lemma Un.fresh {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S')(e:a7 m T (k+1) (t+1) (C m S)):a^^^m∉C m S:=by
 intro hg;apply e k t (by omega) (by omega) (by omega);refine d.steps.widen λ x hx=>?_;have:=h.sub.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact A5 h'
lemma Bi.fresh {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:Live R m T k t S')(f:a7 m T (k+1) t (C m S)):op d a b∉C m S:=by
 intro hg;apply f k t le_rfl (by omega) (by omega);refine e.steps.widen λ x hx=>?_;have:=h.sub.2.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact A5 h'
lemma Min.size {m T:ℕ}:∀ {k t:ℕ} {S:I ℕ},Min R m T k t S->S.card+t≤ k+1∧t≤ k:=by
 intro k t S ⟨hl,hm⟩
 induction hl with
 | stop=>simp
 | @un k t a U hl ih =>have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have ih:=ih (hu.min hl hm).2;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (b6 _ _ (by simp[h]));have h1:=C1 a U;rw[A1 hf] at ih;omega
 | @bi k t d a b U hab hal hl ih =>have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have ih:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (b6 _ _ (by simp[h]));have h1:=C1 a (insert b U);have h2:=C1 b U;rw[A1 hf] at ih;omega
def mg (a n:ℕ)(X:Finset ℕ):Finset ℕ:=insert a (X.erase n)
lemma mi {m a n c:ℕ}{X X':I ℕ}(h:Un m c X X')(d:c≠n)(e:c^^^m≠n) : Un m c (mg a n X) (mg a n X'):=by obtain⟨U,rfl,rfl⟩:=h;refine⟨insert a (U.erase n),?_,?_⟩<;>ext x<;>simp[mg]<;>grind
lemma mh {a n b c:ℕ}{d:J}{X X':I ℕ}(h:Bi R d b c X X')(j:b≠n)(k:c≠n)(u:op d b c≠n):Bi R d b c (mg a n X) (mg a n X'):=by obtain⟨e,U,rfl,rfl,f⟩:=h;refine⟨e,insert a (U.erase n),?_,?_,f⟩<;>ext x<;>simp[mg]<;>grind
lemma en {m a:ℕ}{X:I ℕ}(h:a^^^m∈X):Un m a (mg a (a^^^m) X) X :=
 ⟨X.erase (a^^^m),rfl,by rw[E1 h]⟩
lemma rp {m a:ℕ}{S S':I ℕ}(h:Un m a S S')(hn:a^^^m∉S):mg a (a^^^m) S'=S:=by obtain⟨U,rfl,rfl⟩:=h;simp at hn;simp[mg,hn.2]
lemma ix {m c n:ℕ}{X X':I ℕ}(h:Un m c X X')(hn:n∈X)(d:c≠n):n∈X':=by obtain⟨U,rfl,rfl⟩:=h;simp at hn⊢;exact A4 (hn.resolve_left (C8 d))
lemma gw {b c n:ℕ}{d:J}{X X':I ℕ}(h:Bi R d b c X X')(hn:n∈X)(e:b≠n)(f:c≠n):n∈X':=by
 obtain⟨_,U,rfl,rfl,_⟩:=h;simp at hn⊢;rcases hn with h|h|h
 · exact absurd h.symm e
 · exact absurd h.symm f
 · exact A4 h
lemma lc {m T:ℕ}:∀ (k t:ℕ) (S:I ℕ),Min R m T k t S->2≤ S.card -> (∃ k0 d a b S1,k=k0+1∧Bi R d a b S S1∧Live R m T k0 t S1) ∨ (∃ k0 t0 a d c S1 S2,k=k0+2∧t=t0+1∧Un m a S S1∧Bi R d (a^^^m) c S1 S2∧Live R m T k0 t0 S2) ∨ (∃ k0 t0 a a' d S1 S2 S3,k=k0+3∧t=t0+2∧Un m a S S1∧a'≠a^^^m∧Un m a' S1 S2 ∧ Bi R d (a^^^m) (a'^^^m) S2 S3∧Live R m T k0 t0 S3):=by
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih =>
 intro t S hS hc;obtain⟨hl,hm⟩:=hS
 cases hl with
 | stop=>simp at hc
 | @bi k t d a b U hab hal hl=>exact A5 ⟨k,d,a,b,_,rfl,⟨hab,U,rfl,rfl,hal⟩,hl⟩
 | @un k t a U hl =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:=hu.fresh hl hm;have hn:a^^^m∉insert a U:=λ h=>hf (b6 _ _ (by simpa using h));have f:=hu.min hl hm;have q0:∀ c:ℕ,c^^^m^^^m=c:=λ c=>by simp
  have q1:2≤ (insert (a^^^m) U).card:=by have h1:=C1 a U;rw[A1 (λ h=>hn (by simp[h]))];omega
  generalize hS1:insert (a^^^m) U=S1 at *
  have j:a^^^m∈S1:=by rw[<-hS1];simp
  have h0:=rp hu hn
  have h6:∀ {c k2 t2 S2},Un m c S1 S2->Live R m T k2 t2 S2->k=k2+1->t=t2+1->c≠a^^^m∧c^^^m≠a^^^m:=by
   intro c k2 t2 S2 h2 hl2 hk ht';constructor
   · rintro rfl;have n:=h2.sub.2;rw[q0] at n;apply hm (k2+1) (t2+1) (by omega) (by omega) (by omega);refine .un (a:=a) (b6 _ _ (by simp)) (hl2.steps.widen λ x hx=>?_);have h3:=n hx;have h4:x∈insert a (insert (a^^^m) U):=by rw[hS1];exact h3
     simp at h4
     rcases h4 with rfl|rfl|h4
     · exact A4 (b6 _ _ (by simp))
     · exact A5 rfl
     · exact A4 (b6 _ _ (by simp[h4]))
   · intro e;exact h2.fresh hl2 (by rw[<-hk,<-ht'];exact f.2) (b6 _ _ (by rw[e];simpa using j))
  rcases ih k (by omega) t S1 f q1 with
   ⟨k0,d,x,y,S2,rfl,hb,hl2⟩|⟨k0,t0,c,d,y,S2,S3,rfl,rfl,h1,hb,hl2⟩ |
   ⟨k0,t0,c,c',d,S2,S3,S4,rfl,rfl,h1,hne,h2,hb,hl2⟩
  · by_cases hx:x=a^^^m
    · subst hx;exact A4 (A5 ⟨k0,t,a,d,y,S1,S2,rfl,rfl,hu,hb,hl2⟩)
    by_cases hy:y=a^^^m
    · subst hy;exact A4 (A5 ⟨k0,t,a,d,x,S1,S2,rfl,rfl,hu,hb.symm,hl2⟩)
    have hg:op d x y≠a^^^m:=λ e=>hb.fresh hl2 f.2 (b6 _ _ (by rw[e];simpa using j));refine A5 ⟨k0+1,d,x,y,mg a (a^^^m) S2,rfl,?_,?_⟩
    · rw[<-h0];exact mh hb hx hy hg
    · exact(en (gw hb j hx hy)).live hl2
  · have u:=hb.live hl2;obtain⟨n1,n2⟩:=h6 h1 u rfl rfl;have z:=h1.min u f.2
    by_cases hy:y=a^^^m
    · subst hy;exact A4 (A4 ⟨k0,t0,a,c,d,S1,S2,S3,rfl,rfl,hu,n1,h1,hb.symm,hl2⟩)
    have v:=ix h1 j n1;have hg:op d (c^^^m) y≠a^^^m:=λ e=>hb.fresh hl2 z.2 (b6 _ _ (by rw[e];simpa using v));refine A4 (A5 ⟨k0+1,t0+1,c,d,y,mg a (a^^^m) S2,mg a (a^^^m) S3,rfl,rfl,?_,mh hb n2 hy hg,?_⟩)
    · rw[<-h0];exact mi h1 n1 n2
    · exact(en (gw hb v n2 hy)).live hl2
  · have u:=hb.live hl2;have h7:=h2.live u;obtain⟨n1,n2⟩:=h6 h1 h7 rfl rfl;have z:=h1.min h7 f.2;have v:=ix h1 j n1;have q3:=h2.min u z.2
    have n3:c'≠a^^^m:=by
     rintro rfl;have n:=h2.sub.2;rw[q0] at n;obtain⟨q2,h5⟩:=h1.sub
     have h8:c∈insert a U:=by
      have:c∈insert (a^^^m) U:=by rw[hS1];exact q2
      simp at this⊢;exact A4 (this.resolve_left n1)
     apply hm (k0+1+1+1) (t0+2) (by omega) (by omega) (by omega);refine .un (a:=a) (b6 _ _ (by simp)) (.un (a:=c) (A4 (b6 _ _ (by simpa using h8))) (u.steps.widen λ x hx=>?_))
     have h3:x=a∨x=c^^^m∨x∈S1:=by
      have:=n hx;simp at this
      rcases this with h|h
      · exact A5 h
      · have:=h5 h;simp at this;exact A4 this
     rcases h3 with rfl|rfl|h3
     · exact A4 (A4 (b6 _ _ (by simp)))
     · exact A5 rfl
     · rw[<-hS1] at h3;simp at h3
       rcases h3 with rfl|h3
       · exact A4 (A5 rfl)
       · exact A4 (A4 (b6 _ _ (by simp[h3])))
    have n4:c'^^^m≠a^^^m:=λ e=>h2.fresh u z.2 (b6 _ _ (by rw[e];simpa using v));have h9:=ix h2 v n3;have hg:op d (c^^^m) (c'^^^m)≠a^^^m:=λ e=>hb.fresh hl2 q3.2 (b6 _ _ (by rw[e];simpa using h9))
    refine A4 (A4 ⟨k0+1,t0+1,c,c',d,mg a (a^^^m) S2,mg a (a^^^m) S3,mg a (a^^^m) S4,rfl,rfl,?_,hne,
     mi h2 n3 n4,mh hb n2 n4 hg,?_⟩)
    · rw[<-h0];exact mi h1 n1 n2
    · exact(en (gw hb h9 n2 n4)).live hl2
lemma x9 (d:J)(a b n:ℕ):op d a b&&&n=op d (a&&&n) (b&&&n):=by
 apply A9;intro i
 cases d<;>simp[b8]<;>grind
lemma x5 {m n:ℕ}(hn:n&&&m=n)(a:ℕ):(a^^^m)&&&n=(a&&&n)^^^n:=by
 apply A9;intro i;have:=congrArg (λ x=>x.testBit i) hn;simp at this⊢
 grind
abbrev m5 (n x:ℕ):Prop:=x&&&n=0∨x&&&n=n
def Im (n:ℕ)(S:Finset ℕ):Set ℕ:=(λ x=>x&&&n) '' (S:Set ℕ)
lemma m6 {n x:ℕ}{S:I ℕ}(h:x∈S):x&&&n∈C n (Im n S):=A5 ⟨x,by simpa using h,rfl⟩
lemma mr {n x:ℕ}{S:Set ℕ}(h:m5 n x):x&&&n∈C n S:=by rcases h with h|h<;>simp[C,h]
lemma gn {m n a:ℕ}(hn:n&&&m=n):m5 n (a^^^m) ↔ m5 n a:=by
 unfold m5;rw[x5 hn];constructor
 · rintro (h|h)
   · right;have:=congrArg (·^^^n) h;simpa using this
   · left;have:=congrArg (·^^^n) h;simpa using this
 · rintro (h|h)<;>simp[h]
lemma md {n a b:ℕ}(d:J)(e:m5 n a) : op d a b&&&n=0∨op d a b&&&n=n∨op d a b&&&n=b&&&n:=by
 rw[x9]
 rcases e with h|h<;>rw[h]<;>cases d
 · left;simp[op]
 · right;right;simp[op]
 · right;right;apply A9;intro i;simp[op]
 · right;left;apply A9;intro i;simp[op]
lemma ni {n a b:ℕ}(d:J)(e:m5 n a)(hb:m5 n b):m5 n (op d a b):=by
 rcases md (b:=b) d e with h|h|h
 · exact A5 h
 · exact A4 h
 · unfold m5 at hb⊢;rw[h];exact hb
lemma ek {n a b:ℕ}{S:I ℕ}(d:J)(h:m5 n a∨m5 n b)(f:a∈S)(hb:b∈S) : op d a b&&&n∈C n (Im n S):=by
 rcases h with h|h
 · rcases md (b:=b) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact m6 hb
 · rw[g7]
   rcases md (b:=a) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact m6 f
lemma l5 {n g:ℕ}{S S':I ℕ}{Q:Set ℕ}(h:S'⊆insert g S)(hg:g&&&n∈Q)(d:C n (Im n S)⊆Q):C n (Im n S')⊆Q:=by
 rintro x (⟨y,hy,rfl⟩|hx)
 · have:=h hy;simp at this
   rcases this with rfl|h'
   · exact hg
   · exact d (m6 h')
 · exact d (A4 hx)
inductive SolB (m T:ℕ):ℕ->ℕ->Set ℕ->Prop
 | done {q u:ℕ} {S:Set ℕ}:T∈S->SolB m T q u S
 | un {q u:ℕ} {S:Set ℕ} {a:ℕ}:a∈S->SolB m T q u (insert (a^^^m) S)->SolB m T (q+1) (u+1) S
 | bi {q u:ℕ} {S:Set ℕ} {d:Bool} {a b:ℕ}:a∈S->b∈S ->
   SolB m T q u (insert (op d a b) S)->SolB m T (q+1) u S
lemma SolB.mono {m T q u:ℕ}{S:Set ℕ}(h:SolB m T q u S) : ∀ {q' u':ℕ} {S':Set ℕ},q≤ q'->u≤ u'->S⊆S'->SolB m T q' u' S':=by
 induction h with
 | done h=>intro q' u' S' _ _ hs;exact .done (hs h)
 | un h _ ih =>intro q' u' S' hq hu hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;obtain⟨v,rfl⟩:∃ v,u'=v+1:=⟨u' - 1,by omega⟩;exact .un (hs h) (ih (by omega) (by omega) (G2 hs))
 | bi h1 h2 _ ih =>intro q' u' S' hq hu hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .bi (hs h1) (hs h2) (ih (by omega) hu (G2 hs))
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
  · refine⟨k+1,by omega,t+1,by omega,insert a (S1.erase (a^^^m)),?_,.un (by rwa[E1 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    · exact ha
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,by omega,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
 | @bi q u S d a b ha hb _ ih =>
  obtain⟨k,hk,t,ht,S1,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  · by_cases f:a=b
    · subst f;rw[dj] at hs;exact⟨k,by omega,t,ht,S1,λ x hx=>(hs hx).elim (λ e=>e ▸ ha) id,hl⟩
    refine⟨k+1,by omega,t,ht,insert a (insert b (S1.erase (op d a b))),?_,.bi f (vf _ _ _) (by rwa[E1 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    · exact ha
    · exact hb
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,ht,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
lemma SolB.sol {m T q u:ℕ}{S:Set ℕ}(h:SolB m T q u S):Sol Z0 m T q S:=by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb (vf _ _ _) ih
section proj
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.im {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:SolB n (T&&&n) q u (C n (Im n S'))) : SolB n (T&&&n) (q+1) (u+1) (C n (Im n S)):=by obtain⟨ha,d⟩:=h.sub;refine .un (m6 ha) (e.mono le_rfl le_rfl (l5 d ?_ (J9 _ _)));rw[x5 hn];exact A5 rfl
omit hn in
lemma Bi.im {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(f:SolB n (T&&&n) q u (C n (Im n S'))) : SolB n (T&&&n) (q+1) u (C n (Im n S)):=by obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (m6 ha) (m6 hb) (f.mono le_rfl le_rfl (l5 e ?_ (J9 _ _)));rw[x9];exact A5 rfl
lemma Un.kill {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(d:m5 n a)(e:SolB n (T&&&n) q u (C n (Im n S'))) : SolB n (T&&&n) q (u+1) (C n (Im n S)) :=
 e.mono le_rfl (Nat.le_succ u) (l5 h.sub.2 (mr ((gn hn).2 d)) J5)
omit hn in
lemma Bi.kill {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:m5 n a∨m5 n b)(f:SolB n (T&&&n) q u (C n (Im n S'))):SolB n (T&&&n) q u (C n (Im n S)) :=
 f.mono le_rfl le_rfl (l5 h.sub.2.2 (ek d e h.sub.1 h.sub.2.1) J5)
lemma Min.const (j:T&&&n≠0)(u:T&&&n≠n){k t:ℕ}{S:I ℕ}(h:Min R m T k t S) : ∃ q,q+(S.filter (m5 n)).card≤ k∧SolB n (T&&&n) q t (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine⟨0,?_,.done (m6 (by simp))⟩;rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx;rintro (h|h);exacts [j h,u h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2
  have h1:(U.filter (m5 n)).card≤ ((insert (a^^^m) U).filter (m5 n)).card :=G4 (H6 _ (H8 _ _))
  by_cases hc:m5 n a
  · refine⟨q,?_,hu.kill hn hc hs⟩;rw[C5,E6 hc];have:=C1 a (U.filter (m5 n));omega
  · refine⟨q+1,?_,hu.im hn hs⟩;rw[C5,F7 hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (b6 _ _ (by simp[h]))
  have h1:(U.filter (m5 n)).card≤ ((insert (op d a b) U).filter (m5 n)).card :=G4 (H6 _ (H8 _ _))
  have ca:=C1 a (U.filter (m5 n));have cb:=C1 b (U.filter (m5 n))
  by_cases f:m5 n a
  · refine⟨q,?_,hu.kill (A5 f) hs⟩;rw[C5,E6 f,C5]
    by_cases e:m5 n b
    · rw[E6 e];rw[C5,E6 (ni d f e),A1 (by simp[hf])] at hq;have:=C1 a (insert b (U.filter (m5 n)));omega
    · rw[F7 e];omega
  · rw[C5,F7 f,C5]
    by_cases e:m5 n b
    · refine⟨q,?_,hu.kill (A4 e) hs⟩;rw[E6 e];omega
    · refine⟨q+1,?_,hu.im hs⟩;rw[F7 e];omega
end proj
section countProjection
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.stepIm {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) (u+1) (C n (Im n S)):=by obtain⟨ha,d⟩:=h.sub;refine .un (m6 ha) (e.widen (l5 d ?_ (J9 _ _)));rw[x5 hn];exact A5 rfl
omit hn in
lemma Bi.stepIm {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(f:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) u (C n (Im n S)):=by obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (m6 ha) (m6 hb) (f.widen (l5 e ?_ (J9 _ _)));rw[x9];exact A5 rfl
lemma Un.stepKill {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(d:m5 n a)(e:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 e.widen (l5 h.sub.2 (mr ((gn hn).2 d)) J5)
omit hn in
lemma Bi.stepKill {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:m5 n a∨m5 n b)(f:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 f.widen (l5 h.sub.2.2 (ek d e h.sub.1 h.sub.2.1) J5)
lemma Min.projectCount (j:T&&&n≠0)(v:T&&&n≠n){k t:ℕ}{S:I ℕ}(h:Min R m T k t S) : ∃ q u,u≤ t∧q+(S.filter (m5 n)).card+t≤ k+u∧Steps n (T&&&n) q u (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine⟨0,0,le_rfl,?_,.done (m6 (by simp))⟩;rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx;rintro (h|h);exacts [j h,v h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (b6 _ _ (by simp[h]))
  have h1:(U.filter (m5 n)).card≤ ((insert (a^^^m) U).filter (m5 n)).card :=G4 (H6 _ (H8 _ _))
  by_cases hc:m5 n a
  · refine⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩;rw[C5,E6 ((gn hn).2 hc),A1 (by simp[hf])] at hq;rw[C5,E6 hc];have:=C1 a (U.filter (m5 n));omega
  · refine⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩;rw[C5,F7 hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (b6 _ _ (by simp[h]))
  have h1:(U.filter (m5 n)).card≤ ((insert (op d a b) U).filter (m5 n)).card :=G4 (H6 _ (H8 _ _))
  have ca:=C1 a (U.filter (m5 n));have cb:=C1 b (U.filter (m5 n))
  by_cases f:m5 n a
  · refine⟨q,u,hu',?_,hu.stepKill (A5 f) hs⟩;rw[C5,E6 f,C5]
    by_cases e:m5 n b
    · rw[E6 e];rw[C5,E6 (ni d f e),A1 (by simp[hf])] at hq;have:=C1 a (insert b (U.filter (m5 n)));omega
    · rw[F7 e];omega
  · rw[C5,F7 f,C5]
    by_cases e:m5 n b
    · refine⟨q,u,hu',?_,hu.stepKill (A4 e) hs⟩;rw[E6 e];omega
    · refine⟨q+1,u,hu',?_,hu.stepIm hs⟩;rw[F7 e];omega
end countProjection
lemma Min.proper {m T k t:ℕ}(e:T&&&m=T)(j:T≠0)(v:T≠m){S:I ℕ}(f:∀ x∈S,x&&&m=x)(h:Min R m T k t S):0∉S∧m∉S:=by
 obtain⟨q,u,hu,hq,hs⟩:=h.projectCount (n:=m) (by simp) (by rwa[e]) (by rwa[e])
 have hi:Im m S=(S:Set ℕ):=by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩;have:=f y hy;simp only;rw[this];exact hy
  · intro hx;exact⟨x,hx,f x hx⟩
 rw[hi,e] at hs
 have d:∀ x∈S,¬ m5 m x:=by intro x hx hc;have:0< (S.filter (m5 m)).card:=Finset.card_pos.2 ⟨x,by simp[hx,hc]⟩;exact h.2 q u hu (by omega) (by omega) hs
 exact⟨λ h0=>d 0 h0 (A5 (by simp)),λ h1=>d m h1 (A4 (by simp))⟩
def b9 (N:ℕ)(d:Bool)(w i:ℕ):Bool := bif d then xor (w.testBit i) (w.testBit (N+i)) else w.testBit i&&!w.testBit (N+i)
def pos' (t:ℕ):Bool:=decide (0< t)
section cov
variable {N m T i:ℕ} (m1:m.testBit i=true) (m2:m.testBit (N+i)=true)
 (t1:T.testBit i=true) (t2:T.testBit (N+i)=false)
include t1 t2 m1 m2
lemma Live.cov {k t:ℕ}{S:I ℕ}(h:Live R m T k t S):∃ w∈S,b9 N (pos' t) w i=true:=by
 induction h with
 | stop=>exact⟨T,by simp,by simp[b9,pos',t1,t2]⟩
 | @un k t a U _ ih =>
  obtain⟨w,hw,hs⟩:=ih
  have e:b9 N true w i=true:=by revert hs;cases pos' t<;>simp[b9]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
  simp at hw
  rcases hw with rfl|hw
  · refine⟨a,by simp,?_⟩;revert e;simp[b9,pos',m1,m2]
  · exact⟨w,by simp[hw],by simpa[pos'] using e⟩
 | @bi k t d a b U _ _ _ ih =>
  obtain⟨w,hw,hs⟩:=ih;simp at hw
  rcases hw with rfl|hw
  · by_cases ha:b9 N (pos' t) a i=true
    · exact⟨a,by simp,ha⟩
    · refine⟨b,by simp,?_⟩;revert hs ha;unfold b9;simp only[b8]
      cases pos' t<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
  · exact⟨w,by simp[hw],hs⟩
end cov
def Uq (N:ℕ)(e:Bool)(S:Finset ℕ)(a i:ℕ):Prop := b9 N e a i=true∧∀ c∈S,c≠a->b9 N e c i=false
lemma x6 {N w i:ℕ}(e:J)(h:b9 N e w i=true):b9 N true w i=true:=by revert h;cases e<;>simp[b9]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
section rect
variable {N m T:ℕ}
def Lg (N m T i:ℕ):Prop:=m.testBit i=true∧m.testBit (N+i)=true∧T.testBit i=true∧T.testBit (N+i)=false
lemma mt {a b k t c i:ℕ}{d e:J}{U:I ℕ}(u:e=true∨e=pos' t)(v:Live R m T k t (insert (op d a b) U))(n:a∉U)(hb:b∉U)(j:Lg N m T i)(z:c∈insert a (insert b U))(h:Uq N e (insert a (insert b U)) c i) : Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=v.cov j.1 j.2.1 j.2.2.1 j.2.2.2
 have hs:b9 N e w i=true:=by
  rcases u with rfl|rfl
  · exact x6 _ hs
  · exact hs
 by_cases f:c=a∨c=b
 · rw[E6 f]
   have hU:∀ x∈U,b9 N e x i=false:=by
    intro x hx;refine h.2 x (by simp[hx]) ?_;rintro rfl
    rcases f with rfl|rfl;exacts [n hx,hb hx]
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,λ x hx hne=>?_⟩;simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw] at hs;simp at hs
 · rw[F7 f];push Not at f;refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · have h1:=h.2 a (by simp) (C8 f.1);have h2:=h.2 b (by simp) (C8 f.2);revert h1 h2;unfold b9;simp only[b8]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma u9 {a c i:ℕ}{U:I ℕ}(f:Lg N m T i)(j:a∉U)(k:c∈insert a U)(h:Uq N true (insert a U) c i) : Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 have hn:b9 N true (a^^^m) i=b9 N true a i:=by simp[b9,f.1,f.2.1]
 by_cases d:c=a
 · rw[E6 d];subst d;refine⟨by rw[hn];exact h.1,λ x hx hne=>?_⟩;simp at hx;exact h.2 x (by simp[hx.resolve_left hne]) (λ e=>j (e ▸ hx.resolve_left hne))
 · rw[F7 d];refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (C8 d)
   · exact h.2 x (by simp[hx]) hne
lemma d8 {x y g c:ℕ}{U:I ℕ}(d:c∈insert x (insert y U)) : (if c=x∨c=y then g else c)∈insert g U:=by
 split_ifs with h
 · simp
 · simp only[A6] at d⊢;grind
lemma bp {x y g a b:ℕ}{U:I ℕ}(hg:g∉U)(e:a∈insert x (insert y U))(hb:b∈insert x (insert y U))(d:a≠b)(h:¬ ((a=x∨a=y)∧(b=x∨b=y))) : (if a=x∨a=y then g else a)≠(if b=x∨b=y then g else b):=by
 simp only[A6] at e hb
 split_ifs with p q q
 · exact absurd ⟨p,q⟩ h
 · rintro rfl;grind
 · rintro rfl;grind
 · exact d
lemma ac {a b k t:ℕ}{d:J}{U:I ℕ}(f:a≠b)(j:Al R d a b)(u:Live R m T k t (insert (op d a b) U))(v:a7 m T (k+1) t (C m ((insert a (insert b U):I ℕ):Set ℕ)))(n:(insert a (insert b U)).card+t=k+2) : a∉U∧b∉U∧op d a b∉U∧(insert (op d a b) U).card+t=k+1∧Min R m T k t (insert (op d a b) U):=by
 have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨f,U,rfl,rfl,j⟩;have hf:op d a b∉U:=λ h=>hu.fresh u v (b6 _ _ (by simp[h]));have e:=hu.min u v;have hs:=e.size.1;rw[A1 hf] at hs⊢
 have h1:=C1 a (insert b U);have h2:=C1 b U;have ha:a∉insert b U:=λ h=>by rw[B5 h] at n;omega
 have hb:b∉U:=λ h=>by rw[B5 h] at n h1;omega
 exact⟨λ h=>ha (by simp[h]),hb,hf,by omega,e⟩
lemma fd {a k t:ℕ}{U:I ℕ}(e:Live R m T k t (insert (a^^^m) U))(f:a7 m T (k+1) (t+1) (C m ((insert a U:I ℕ):Set ℕ)))(j:(insert a U).card+(t+1)=k+2) : a∉U∧a^^^m∉U∧(insert (a^^^m) U).card+t=k+1∧Min R m T k t (insert (a^^^m) U):=by
 have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh e f (b6 _ _ (by simp[h]));have d:=hu.min e f;have hs:=d.size.1;rw[A1 hf] at hs⊢
 have h1:=C1 a U;have ha:a∉U:=λ h=>by rw[B5 h] at j;omega
 exact⟨ha,hf,by omega,d⟩
lemma ad9 {k:ℕ}{S:I ℕ}(f:Live R m T k 0 S)(hm:a7 m T k 0 (C m (S:Set ℕ)))(n:S.card=k+1){v z j1 j2:ℕ}(h1:Lg N m T v)(h2:Lg N m T z)(h3:Lg N m T j1)(h4:Lg N m T j2) : ∀ {a b:ℕ},a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit v=w.testBit z)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> Uq N false S a v->Uq N false S b z->Uq N false S a j1->Uq N false S b j2->False:=by
 generalize ht:0=t at f
 induction f with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | un=>omega
 | @bi k t d x y U hxy hal f ih =>
  subst ht;intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',j⟩:=ac hxy hal f hm (by simpa using n)
  have tr:∀ {c i},Lg N m T i->c∈insert x (insert y U)->Uq N false (insert x (insert y U)) c i ->
    Uq N false (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi n h=>mt (A4 (by simp[pos'])) f hx hy hi n h
  by_cases e:(a=x∨a=y)∧(b=x∨b=y)
  · have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4;rw[E6 e.1] at v1 v3;rw[E6 e.2] at v2 v4
    have u:op d x y=op d a b:=by
     rcases e with ⟨rfl|rfl,rfl|rfl⟩
     · exact absurd rfl hab
     · rfl
     · exact g7 _ _ _
     · exact absurd rfl hab
    rw[u] at v1 v2 v3 v4;have e1:=r1 b hb;have e2:=r2 b hb;have n1:=u1.2 b hb (C8 hab);have n3:=u3.2 b hb (C8 hab);have s1:=v1.1;have s3:=v3.1;have s2:=u2.1;have s4:=u4.1;revert e1 e2 n1 n3 s1 s3 s2 s4;unfold b9;simp only[b8]
    cases d<;>simp<;>grind
  · refine ih j.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    · exact d8 ha
    · exact d8 hb
    · exact bp hg ha hb hab e
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b8,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b8,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
lemma ci {k t:ℕ}{S:I ℕ}(f:Live R m T k t S)(hm:a7 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1){i j:ℕ}(u:Lg N m T i)(v:Lg N m T j) : ∀ {a:ℕ},a∈S->Uq N true S a i->Uq N true S a j->a.testBit i=a.testBit j:=by
 induction f with
 | stop=>intro a ha _ _;simp at ha;subst ha;rw[u.2.2.1,v.2.2.1]
 | @un k t x U f ih =>
  intro a ha u1 u2;obtain⟨hx,hg,hc',e⟩:=fd f hm (by omega)
  have:=ih e.2 hc' (a:=if a=x then x^^^m else a) (by split_ifs with h<;>simp at ha⊢;grind)
   (u9 u hx ha u1) (u9 v hx ha u2)
  split_ifs at this with h
  · subst h;simpa[u.1,v.1] using this
  · exact this
 | @bi k t d x y U hxy hal f ih =>
  intro a ha u1 u2;obtain⟨hx,hy,hg,hc',e⟩:=ac hxy hal f hm (by omega);have v1:=mt (A5 rfl) f hx hy u ha u1;have v2:=mt (A5 rfl) f hx hy v ha u2;have:=ih e.2 hc' (d8 ha) v1 v2
  split_ifs at this v1 v2 with h
  · obtain⟨b,hb,n,z⟩:∃ b∈insert x (insert y U),b≠a∧op d x y=op d a b:=by
     rcases h with rfl|rfl
     · exact⟨y,by simp,C8 hxy,rfl⟩
     · exact⟨x,by simp,hxy,g7 _ _ _⟩
    rw[z] at this v1 v2;have n1:=u1.2 b hb n;have n2:=u2.2 b hb n;have s1:=v1.1;have s2:=v2.1;have p1:=u1.1;have p2:=u2.1;revert this n1 n2 s1 s2 p1 p2;unfold b9;simp only[b8]
    cases d<;>simp<;>grind
  · exact this
lemma uf {k t:ℕ}{S:I ℕ}(u:Live R m T k t S)(hm:a7 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1){i1 i2 j1 j2:ℕ}(v:Lg N m T i1)(h2:Lg N m T i2)(z:Lg N m T j1)(h4:Lg N m T j2) : ∀ {a b:ℕ},a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> Uq N true S a i1->Uq N true S b i2->Uq N true S a j1->Uq N true S b j2->False:=by
 induction u with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t x U u ih =>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hg,hc',j⟩:=fd u hm (by omega);refine ih j.2 hc' ?_ ?_ ?_ ?_ ?_ (u9 v hx ha u1) (u9 h2 hx hb u2) (u9 z hx ha u3) (u9 h4 hx hb u4)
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
    · simp[r1 x (by simp),v.1,h2.1]
    · exact r1 w (by simp[hw])
  · intro w hw;simp at hw
    rcases hw with rfl|hw
    · simp[r2 x (by simp),z.2.1,h4.2.1]
    · exact r2 w (by simp[hw])
 | @bi k t d x y U hxy hal u ih =>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',j⟩:=ac hxy hal u hm (by omega)
  have tr:∀ {c i},Lg N m T i->c∈insert x (insert y U)->Uq N true (insert x (insert y U)) c i ->
    Uq N true (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi hc h=>mt (A5 rfl) u hx hy hi hc h
  by_cases f:(a=x∨a=y)∧(b=x∨b=y)
  · have v1:=tr v ha u1;have v2:=tr h2 hb u2;have v3:=tr z ha u3;have v4:=tr h4 hb u4;rw[E6 f.1] at v1 v3;rw[E6 f.2] at v2 v4;have n:=ci u j.2 hc' v z (by simp) v1 v3
    have h6:op d x y=op d a b:=by
     rcases f with ⟨rfl|rfl,rfl|rfl⟩
     · exact absurd rfl hab
     · rfl
     · exact g7 _ _ _
     · exact absurd rfl hab
    rw[h6] at v1 v2 v3 v4 n;have e1:=r1 a ha;have e2:=r2 a ha;have h0:=r1 b hb;have h5:=r2 b hb;have n1:=u1.2 b hb (C8 hab);have n3:=u3.2 b hb (C8 hab);have n2:=u2.2 a ha hab;have n4:=u4.2 a ha hab;have s1:=v1.1;have s3:=v3.1;have s2:=v2.1;have s4:=v4.1;have p1:=u1.1;have p2:=u2.1;have p3:=u3.1;have p4:=u4.1;revert e1 e2 h0 h5 n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 n;unfold b9;simp only[b8]
    cases d<;>simp<;>grind
  · refine ih j.2 hc' ?_ ?_ ?_ ?_ ?_ (tr v ha u1) (tr h2 hb u2) (tr z ha u3) (tr h4 hb u4)
    · exact d8 ha
    · exact d8 hb
    · exact bp hg ha hb hab f
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b8,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b8,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
end rect
section jd
variable {N m T:ℕ}
def Ht (N m T:ℕ)(e:Bool)(S:Finset ℕ)(a b:ℕ):Prop:=∃ i1 i2 j1 j2,Lg N m T i1∧Lg N m T i2∧Lg N m T j1∧Lg N m T j2 ∧ (∀ w∈S,w.testBit i1=w.testBit i2)∧(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧ Uq N e S a i1∧Uq N e S b i2∧Uq N e S a j1∧Uq N e S b j2∧a.testBit i1=a.testBit j1∧b.testBit i2=b.testBit j2
lemma Ht.symm {e:J}{S:I ℕ}{a b:ℕ}(h:Ht N m T e S a b):Ht N m T e S b a:=by obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;exact⟨i2,i1,j2,j1,l2,l1,l4,l3,λ w hw=>(r1 w hw).symm,λ w hw=>(r2 w hw).symm,u2,u1,u4,u3,p2,p1⟩
lemma e8 {a b k t c i:ℕ}{d e:J}{U:I ℕ}(z:e=true∨e=pos' t)(hl:Live R m T k t (insert (op d a b) U))(j:Lg N m T i)(hc:c∈insert a (insert b U))(n:c=a->a∉U)(u:c=b->b∉U)(h:Uq N e (insert a (insert b U)) c i) : Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=hl.cov j.1 j.2.1 j.2.2.1 j.2.2.2
 have hs:b9 N e w i=true:=by
  rcases z with rfl|rfl
  · exact x6 _ hs
  · exact hs
 by_cases f:c=a∨c=b
 · rw[E6 f]
   have v:c∉U:=by rcases f with rfl|rfl;exacts [n rfl,u rfl]
   have hU:∀ x∈U,b9 N e x i=false:=by intro x hx;refine h.2 x (by simp[hx]) ?_;rintro rfl;exact v hx
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,λ x hx hne=>?_⟩;simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw] at hs;simp at hs
 · rw[F7 f];push Not at f;refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · have n:=h.2 a (by simp) (C8 f.1);have u:=h.2 b (by simp) (C8 f.2);revert n u;unfold b9;simp only[b8]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma ir {a b i:ℕ}{d e:J}(f:b9 N e a i=true)(hb:b9 N e b i=false)(h:b9 N e (op d a b) i=true) : (op d a b).testBit i=a.testBit i:=by
 revert f hb h;unfold b9;simp only[b8]
 cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
  cases b.testBit (N+i)<;>simp
lemma k3 {a b c i:ℕ}{d e:J}{U:I ℕ}(j:a≠b)(h:Uq N e (insert a (insert b U)) c i)(k:Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i) : (if c=a∨c=b then op d a b else c).testBit i=c.testBit i:=by
 by_cases f:c=a∨c=b
 · rw[E6 f] at k⊢
   rcases f with rfl|rfl
   · exact ir h.1 (h.2 b (by simp) (C8 j)) k.1
   · rw[g7] at k⊢
     exact ir h.1 (h.2 a (by simp) j) k.1
 · rw[F7 f]
lemma ed {a b k t j n:ℕ}{d e:J}{U:I ℕ}(f:a≠b)(he:e=true∨e=pos' t)(hl:Live R m T k t (insert (op d a b) U))(z:j∈insert a (insert b U))(h0:n∈insert a (insert b U))(h1:j=a->a∉U)(u:j=b->b∉U)(h2:n=a->a∉U)(v:n=b->b∉U)(h:Ht N m T e (insert a (insert b U)) j n) : Ht N m T e (insert (op d a b) U) (if j=a∨j=b then op d a b else j) (if n=a∨n=b then op d a b else n):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=e8 he hl l1 z h1 u u1;have v2:=e8 he hl l2 h0 h2 v u2;have v3:=e8 he hl l3 z h1 u u3;have v4:=e8 he hl l4 h0 h2 v u4;refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,v1,v2,v3,v4,?_,?_⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[b8,r1 a (by simp),r1 b (by simp)]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[b8,r2 a (by simp),r2 b (by simp)]
   · exact r2 w (by simp[hw])
 · rw[k3 f u1 v1,k3 f u3 v3,p1]
 · rw[k3 f u2 v2,k3 f u4 v4,p2]
lemma jq {a b k t:ℕ}{d e:J}{U:I ℕ}(f:a≠b)(n:e=true∨e=pos' t)(u:Live R m T k t (insert (op d a b) U))(j:a∉U)(hb:b∉U)(h:Ht N m T e (insert a (insert b U)) a b):False:=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=(e8 n u l1 (by simp) (λ_=>j) (λ_=>hb) u1).1;have v2:=(e8 n u l2 (by simp) (λ_=>j) (λ_=>hb) u2).1;have v3:=(e8 n u l3 (by simp) (λ_=>j) (λ_=>hb) u3).1;have v4:=(e8 n u l4 (by simp) (λ_=>j) (λ_=>hb) u4).1;simp only[true_or,or_true,if_true] at v1 v2 v3 v4;have e1:=r1 a (by simp);have e2:=r2 a (by simp);have v:=r1 b (by simp);have z:=r2 b (by simp);have n1:=u1.2 b (by simp) (C8 f);have n3:=u3.2 b (by simp) (C8 f);have n2:=u2.2 a (by simp) f;have n4:=u4.2 a (by simp) f;have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;revert e1 e2 v z n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2;unfold b9;simp only[b8]
 cases e<;>cases d<;>simp<;>grind
lemma k5 {a c i:ℕ}{U:I ℕ}(e:Lg N m T i)(f:c=a->a∉U)(j:c∈insert a U)(h:Uq N true (insert a U) c i) : Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 by_cases d:c=a
 · exact u9 e (f d) j h
 · rw[F7 d];have hn:b9 N true (a^^^m) i=b9 N true a i:=by simp[b9,e.1,e.2.1]
   refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (C8 d)
   · exact h.2 x (by simp[hx]) hne
lemma tc {a d e:ℕ}{U:I ℕ}(f:d∈insert a U)(k:e∈insert a U)(n:d=a->a∉U)(u:e=a->a∉U)(h:Ht N m T true (insert a U) d e) : Ht N m T true (insert (a^^^m) U) (if d=a then a^^^m else d) (if e=a then a^^^m else e):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have pp:∀ {c i j:ℕ},m.testBit i=true->m.testBit j=true->c.testBit i=c.testBit j ->
   (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:=by
  intro c i j m1 m2 p
  split_ifs with h
  · subst h;simp[m1,m2,p]
  · exact p
 refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,k5 l1 n f u1,k5 l2 u k u2,k5 l3 n f u3,k5 l4 u k u4,
  pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r1 a (by simp),l1.1,l2.1]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r2 a (by simp),l3.2.1,l4.2.1]
   · exact r2 w (by simp[hw])
lemma jd {e:J}{k t:ℕ}{S:I ℕ}(v:Live R m T k t S)(hm:a7 m T k t (C m (S:Set ℕ)))(he:e=true∨t=0) : ∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k+1∧(∀ a∈S,f a≤ x)∧∀ a∈S,∀ b∈S,a≠b->Ht N m T e S a b->f a≠f b:=by
 induction v with
 | stop =>refine⟨0,λ_=>0,by simp,by simp,?_⟩;intro a ha b hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U v ih =>
  have h6:e=true:=he.resolve_right (by omega);subst h6;have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh v hm (b6 _ _ (by simp[h]));have h0:=hu.min v hm;obtain⟨x,f,hx,n,hc⟩:=ih h0.2 (A5 rfl);rw[A1 hf] at hx
  have sm:∀ {i1 i2:ℕ},m.testBit i1=true->m.testBit i2=true->(∀ w∈insert a U,w.testBit i1=w.testBit i2) ->
    ∀ w∈insert (a^^^m) U,w.testBit i1=w.testBit i2:=by
   intro i1 i2 m1 m2 r w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r a (by simp),m1,m2]
   · exact r w (by simp[hw])
  by_cases ha:a∈U
  · have eS:insert a U=U:=B5 ha;refine⟨x+1,λ c=>if c=a then x+1 else f c,by rw[eS];omega,?_,?_⟩
    · intro c hcS;rw[eS] at hcS
      by_cases u:c=a
      · simp[u]
      · simp only[u,if_false];have:=n c (by simp[hcS]);omega
    · intro c1 h1 c2 h2 h12 hh;rw[eS] at h1 h2
      by_cases q1:c1=a
      · have q2:c2≠a:=λ e=>h12 (q1.trans e.symm);have:=n c2 (by simp[h2]);simp only[q1,q2,if_true,if_false];omega
      · by_cases q2:c2=a
        · have:=n c1 (by simp[h1]);simp only[q1,q2,if_true,if_false];omega
        · simp only[q1,q2,if_false];refine hc c1 (by simp[h1]) c2 (by simp[h2]) h12 ?_;obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hh
          have tr:∀ {c i:ℕ},c≠a->Lg N m T i->Uq N true (insert a U) c i->Uq N true (insert (a^^^m) U) c i:=by
           intro c i u hi h;refine⟨h.1,λ y hy hne=>?_⟩;simp at hy
           rcases hy with rfl|hy
           · have hn:b9 N true (a^^^m) i=b9 N true a i:=by simp[b9,hi.1,hi.2.1]
             rw[hn];exact h.2 a (by simp) (C8 u)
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
      exact⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,u9 l1 ha h1 u1,u9 l2 ha h2 u2,u9 l3 ha h1 u3,u9 l4 ha h2 u4,
       pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 | @bi k t d a b U hab hal v ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have h7:op d a b∉insert a (insert b U):=λ h=>hu.fresh v hm (b6 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h7 (by simp[h]);have h0:=hu.min v hm
  have z:e=true∨e=pos' t:=by
   rcases he with h|h
   · exact A5 h
   · subst h;cases e<;>simp[pos']
  obtain⟨x,f,hx,n,hc⟩:=ih h0.2 he;rw[A1 hf] at hx;have mem:∀ {c:ℕ},c∈insert a (insert b U)->(if c=a∨c=b then op d a b else c)∈insert (op d a b) U:=λ h=>d8 h
  by_cases ha:a∈U
  · by_cases hb:b∈U
    · have eS:insert a (insert b U)=U:=by rw[B5 hb,B5 ha]
      refine⟨x+2,λ c=>if c=a then x+2 else if c=b then x+1 else f c,by rw[eS];omega,?_,?_⟩
      · intro c hcS;rw[eS] at hcS;have:=n c (by simp[hcS]);dsimp only;split_ifs<;>omega
      · intro c1 h1 c2 h2 h12 hh;have k1:=h1;have k2:=h2;rw[eS] at h1 h2;have f1:=n c1 (by simp[h1]);have f2:=n c2 (by simp[h2])
        by_cases q1:c1=a
        · have q2:c2≠a:=λ e=>h12 (q1.trans e.symm);simp only[q1,q2,if_true,if_false];split_ifs<;>omega
        · by_cases q2:c2=a
          · simp only[q1,q2,if_true,if_false];split_ifs<;>omega
          · by_cases q3:c1=b
            · have q4:c2≠b:=λ e=>h12 (q3.trans e.symm);simp only[q1,q2,q3,q4,if_true,if_false];rw[if_neg (C8 hab)];omega
            · by_cases q4:c2=b
              · simp only[q1,q2,q3,q4,if_true,if_false];rw[if_neg (C8 hab)];omega
              · simp only[q1,q2,q3,q4,if_false];have:=ed hab z v k1 k2 (λ e=>absurd e q1) (λ e=>absurd e q3) (λ e=>absurd e q2) (λ e=>absurd e q4) hh;simp only[q1,q2,q3,q4,or_self,if_false] at this;exact hc c1 (by simp[h1]) c2 (by simp[h2]) h12 this
    · have eS:insert a (insert b U)=insert b U:=B5 (by simp[ha]);refine⟨x+1,λ c=>if c=a then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[eS,A1 hb];omega
      · intro c hcS;have:=n _ (mem hcS);dsimp only;by_cases u:c=a
        · simp[u]
        · simp only[u,if_false,H4] at this⊢;omega
      · intro c1 h1 c2 h2 h12 hh;have f1:=n _ (mem h1);have f2:=n _ (mem h2)
        by_cases q1:c1=a
        · have q2:c2≠a:=λ e=>h12 (q1.trans e.symm);simp only[q1,q2,if_true,if_false,H4] at f2⊢;omega
        · by_cases q2:c2=a
          · simp only[q1,q2,if_true,if_false,H4] at f1⊢;omega
          · have:=ed hab z v h1 h2 (λ e=>absurd e q1) (λ_=>hb) (λ e=>absurd e q2) (λ_=>hb) hh;simp only[q1,q2,if_false,H4] at this f1 f2⊢
            refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ this;have h4:c1=b∨c1∈U:=by simp at h1;grind
            have h5:c2=b∨c2∈U:=by simp at h2;grind
            split_ifs with p q q
            · exact absurd (p.trans q.symm) h12
            · intro e;exact hf (e ▸ h5.resolve_left q)
            · intro e;exact hf (e ▸ h4.resolve_left p)
            · exact h12
  · by_cases hb:b∈U
    · have eS:insert a (insert b U)=insert a U:=by rw[B5 hb]
      refine⟨x+1,λ c=>if c=b then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[eS,A1 ha];omega
      · intro c hcS;have:=n _ (mem hcS);dsimp only;by_cases u:c=b
        · simp[u]
        · simp only[u,if_false,B7] at this⊢;omega
      · intro c1 h1 c2 h2 h12 hh;have f1:=n _ (mem h1);have f2:=n _ (mem h2)
        by_cases q1:c1=b
        · have q2:c2≠b:=λ e=>h12 (q1.trans e.symm);simp only[q1,q2,if_true,if_false,B7] at f2⊢;omega
        · by_cases q2:c2=b
          · simp only[q1,q2,if_true,if_false,B7] at f1⊢;omega
          · have:=ed hab z v h1 h2 (λ_=>ha) (λ e=>absurd e q1) (λ_=>ha) (λ e=>absurd e q2) hh;simp only[q1,q2,if_false,B7] at this f1 f2⊢
            refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ this;have h4:c1=a∨c1∈U:=by simp at h1;grind
            have h5:c2=a∨c2∈U:=by simp at h2;grind
            split_ifs with p q q
            · exact absurd (p.trans q.symm) h12
            · intro e;exact hf (e ▸ h5.resolve_left q)
            · intro e;exact hf (e ▸ h4.resolve_left p)
            · exact h12
    · refine⟨x,λ c=>f (if c=a∨c=b then op d a b else c),?_,λ c hcS=>n _ (mem hcS),?_⟩
      · rw[A1 (by simp[hab,ha]),A1 hb];omega
      · intro c1 h1 c2 h2 h12 hh
        by_cases h3:(c1=a∨c1=b)∧(c2=a∨c2=b)
        · exfalso
          have:Ht N m T e (insert a (insert b U)) a b:=by
           rcases h3 with ⟨rfl|rfl,rfl|rfl⟩
           · exact absurd rfl h12
           · exact hh
           · exact hh.symm
           · exact absurd rfl h12
          exact jq hab z v ha hb this
        · exact hc _ (mem h1) _ (mem h2) (bp hf h1 h2 h12 h3)
           (ed hab z v h1 h2 (λ_=>ha) (λ_=>hb) (λ_=>ha) (λ_=>hb) hh)
end jd
section v3
variable {N m T:ℕ}
def fe (N m T:ℕ)(S:Finset ℕ)(a:ℕ):Prop := ∃ i j,Lg N m T i∧Lg N m T j∧Uq N true S a i∧Uq N true S a j ∧ a.testBit i=true∧a.testBit j=false
lemma gk {k:ℕ}{S:I ℕ}(e:Live R m T k 0 S){i a:ℕ}(d:Lg N m T i)(j:a∈S)(f:Uq N true S a i):a.testBit i=true:=by
 obtain⟨w,hw,hs⟩:=e.cov d.1 d.2.1 d.2.2.1 d.2.2.2
 have h:w=a:=by by_contra hne;have:=f.2 w hw hne;rw[x6 _ hs] at this;simp at this
 subst w;simp[b9,pos'] at hs;exact hs.1
lemma kv {a b k t c:ℕ}{d:J}{U:I ℕ}(e:a≠b)(v:Live R m T k t (insert (op d a b) U))(u:c∈insert a (insert b U))(f:c=a->a∉U)(n:c=b->b∉U)(h:fe N m T (insert a (insert b U)) c) : fe N m T (insert (op d a b) U) (if c=a∨c=b then op d a b else c):=by obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h;have vi:=e8 (A5 rfl) v li u f n ui;have vj:=e8 (A5 rfl) v lj u f n uj;exact⟨i,j,li,lj,vi,vj,by rw[k3 e ui vi,pi],by rw[k3 e uj vj,pj]⟩
def t5 (N m T:ℕ)(S:Finset ℕ)(a b:ℕ)(va vb:Bool):Prop := (∃ i1 i2,Lg N m T i1∧Lg N m T i2∧(∀ w∈S,w.testBit i1=w.testBit i2) ∧ Uq N true S a i1∧Uq N true S b i2∧a.testBit i1=va∧b.testBit i2=vb) ∨ (∃ j1 j2,Lg N m T j1∧Lg N m T j2∧(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧ Uq N true S a j1∧Uq N true S b j2∧a.testBit (N+j1)=va∧b.testBit (N+j2)=vb)
lemma t5.symm {S:I ℕ}{a b:ℕ}{va vb:J}(h:t5 N m T S a b va vb) : t5 N m T S b a vb va:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · exact A5 ⟨i2,i1,l2,l1,λ w hw=>(r w hw).symm,u2,u1,p2,p1⟩
 · exact A4 ⟨j2,j1,l2,l1,λ w hw=>(r w hw).symm,u2,u1,p2,p1⟩
def kt (N m T:ℕ)(S:Finset ℕ)(a b:ℕ):Prop := t5 N m T S a b true false∨t5 N m T S a b false true ∨ (t5 N m T S a b true true∧t5 N m T S a b false false)
lemma kt.symm {S:I ℕ}{a b:ℕ}(h:kt N m T S a b):kt N m T S b a:=by
 rcases h with h|h|⟨h1,h2⟩
 · exact A4 (A5 h.symm)
 · exact A5 h.symm
 · exact A4 (A4 ⟨h1.symm,h2.symm⟩)
lemma gg {a b c j:ℕ}{d:J}{U:I ℕ}(e:a≠b)(h:Uq N true (insert a (insert b U)) c j)(f:Uq N true (insert (op d a b) U) (if c=a∨c=b then op d a b else c) j) : (if c=a∨c=b then op d a b else c).testBit (N+j)=c.testBit (N+j):=by
 have h1:=k3 e h f;have s1:=h.1;have s2:=f.1;revert h1 s1 s2;unfold b9;simp only[B4];generalize (if c=a∨c=b then op d a b else c)=c'
 cases c.testBit j<;>cases c.testBit (N+j)<;>cases c'.testBit j<;>cases c'.testBit (N+j)<;>simp
lemma xj {a b k t f j:ℕ}{d va vb:J}{U:I ℕ}(e:a≠b)(hl:Live R m T k t (insert (op d a b) U))(v:f∈insert a (insert b U))(z:j∈insert a (insert b U))(h1:f=a->a∉U)(n:f=b->b∉U)(h2:j=a->a∉U)(u:j=b->b∉U)(h:t5 N m T (insert a (insert b U)) f j va vb) : t5 N m T (insert (op d a b) U) (if f=a∨f=b then op d a b else f) (if j=a∨j=b then op d a b else j) va vb:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · have v1:=e8 (A5 rfl) hl l1 v h1 n u1;have v2:=e8 (A5 rfl) hl l2 z h2 u u2;refine A5 ⟨i1,i2,l1,l2,?_,v1,v2,by rw[k3 e u1 v1,p1],by rw[k3 e u2 v2,p2]⟩;intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[b8,r a (by simp),r b (by simp)]
   · exact r w (by simp[hw])
 · have v1:=e8 (A5 rfl) hl l1 v h1 n u1;have v2:=e8 (A5 rfl) hl l2 z h2 u u2;refine A4 ⟨j1,j2,l1,l2,?_,v1,v2,by rw[gg e u1 v1,p1],by rw[gg e u2 v2,p2]⟩;intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[b8,r a (by simp),r b (by simp)]
   · exact r w (by simp[hw])
lemma k4 {a b k t:ℕ}{d va vb:J}{U:I ℕ}(e:a≠b)(j:Live R m T k t (insert (op d a b) U))(f:a∉U)(hb:b∉U)(h:t5 N m T (insert a (insert b U)) a b va vb) : d=!vb∧d=!va:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · have v1:=(e8 (A5 rfl) j l1 (by simp) (λ_=>f) (λ_=>hb) u1).1;have v2:=(e8 (A5 rfl) j l2 (by simp) (λ_=>f) (λ_=>hb) u2).1;simp only[true_or,or_true,if_true] at v1 v2;have e1:=r a (by simp);have e2:=r b (by simp);have n1:=u1.2 b (by simp) (C8 e);have n2:=u2.2 a (by simp) e;have s1:=u1.1;have s2:=u2.1;revert e1 e2 n1 n2 s1 s2 v1 v2 p1 p2;unfold b9;simp only[b8,B4]
   cases d<;>cases va<;>cases vb<;>simp<;>grind
 · have v1:=(e8 (A5 rfl) j l1 (by simp) (λ_=>f) (λ_=>hb) u1).1;have v2:=(e8 (A5 rfl) j l2 (by simp) (λ_=>f) (λ_=>hb) u2).1;simp only[true_or,or_true,if_true] at v1 v2;have e1:=r a (by simp);have e2:=r b (by simp);have n1:=u1.2 b (by simp) (C8 e);have n2:=u2.2 a (by simp) e;have s1:=u1.1;have s2:=u2.1;revert e1 e2 n1 n2 s1 s2 v1 v2 p1 p2;unfold b9;simp only[b8,B4]
   cases d<;>cases va<;>cases vb<;>simp<;>grind
lemma dt {a b k t:ℕ}{d:J}{U:I ℕ}(e:a≠b)(j:Live R m T k t (insert (op d a b) U))(f:a∉U)(hb:b∉U)(h:kt N m T (insert a (insert b U)) a b):False:=by
 rcases h with h|h|⟨h1,h2⟩
 · have:=k4 e j f hb h;simp at this
 · have:=k4 e j f hb h;simp at this
 · have q1:=k4 e j f hb h1;have q2:=k4 e j f hb h2;simp_all
lemma u7 {u a c:ℕ}{U:I ℕ}(n:Live R m T u 0 (insert (a^^^m) U))(h:c∈insert a U)(hb:fe N m T (insert a U) c):c=a∧a∈U:=by
 obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=hb
 by_cases f:c=a
 · subst c;refine⟨rfl,?_⟩;by_contra haU;have vi:=u9 li haU h ui;rw[if_pos rfl] at vi;have d:=gk n li (by simp) vi;rw[B6,pi,li.1] at d;simp at d
 · exfalso;have vj:=k5 lj (λ e=>absurd e f) h uj;rw[if_neg f] at vj;have k:c∈U:=by simp at h;exact h.resolve_left f
   have d:=gk n lj (by simp[k]) vj;rw[pj] at d;simp at d
lemma dm {a d e:ℕ}{U:I ℕ}(f:m.testBit d=true)(h:m.testBit e=true)(r:∀ w∈insert a U,w.testBit d=w.testBit e):∀ w∈insert (a^^^m) U,w.testBit d=w.testBit e:=by
 intro w hw;simp at hw
 rcases hw with rfl|hw
 · simp[r a (by simp),f,h]
 · exact r w (by simp[hw])
lemma bv {a c:ℕ}{U:I ℕ}(h:c∈insert a U):(if c=a then a^^^m else c)∈insert (a^^^m) U:=by split_ifs with e<;>simp at h⊢;grind
lemma yj {a f h:ℕ}{U:I ℕ}(n:a^^^m∉U)(j:f∈insert a U)(k:h∈insert a U)(d:f≠h) : (if f=a then a^^^m else f)≠(if h=a then a^^^m else h):=by
 simp only[A6] at j k
 split_ifs with p q q
 · exact absurd (p.trans q.symm) d
 · intro e;exact n (e ▸ k.resolve_left q)
 · intro e;exact n (e ▸ j.resolve_left p)
 · exact d
lemma bu {a c i:ℕ}(d:m.testBit i=true):(if c=a then a^^^m else c).testBit i=(c.testBit i ^^ decide (c=a)):=by split_ifs with h<;>simp[h,B6,d]
lemma gu {a c:ℕ}{U:I ℕ}(f:c∈insert a U)(e:c=a->a∉U)(h:fe N m T (insert a U) c) : fe N m T (insert (a^^^m) U) (if c=a then a^^^m else c):=by
 obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h;have vi:=k5 li e f ui;have vj:=k5 lj e f uj;have bi:=bu (c:=c) (a:=a) li.1;have bj:=bu (c:=c) (a:=a) lj.1;rw[pi] at bi;rw[pj] at bj;generalize (if c=a then a^^^m else c)=c' at vi vj bi bj
 by_cases d:c=a<;>simp[d] at bi bj
 · exact⟨j,i,lj,li,vj,vi,bj,bi⟩
 · exact⟨i,j,li,lj,vi,vj,bi,bj⟩
def Cf (N m T:ℕ)(S:Finset ℕ)(a b:ℕ)(p:Bool):Prop := t5 N m T S a b true p∨t5 N m T S a b false (!p)∨(t5 N m T S a b true (!p)∧t5 N m T S a b false p)
lemma xt {a d e:ℕ}{p:J}{U:I ℕ}(f:d∈insert a U)(j:e∈insert a U)(k:d=a->a∉U)(n:e=a->a∉U)(h:Cf N m T (insert a U) d e p) : Cf N m T (insert (a^^^m) U) (if d=a then a^^^m else d) (if e=a then a^^^m else e) (p ^^ (decide (d=a) ^^ decide (e=a))):=by
 have q:∀ {va vb},t5 N m T (insert a U) d e va vb->t5 N m T (insert (a^^^m) U)
   (if d=a then a^^^m else d) (if e=a then a^^^m else e) (va ^^ decide (d=a)) (vb ^^ decide (e=a)):=by
  intro va vb h
  rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
  · exact A5 ⟨i1,i2,l1,l2,dm l1.1 l2.1 r,k5 l1 k f u1,k5 l2 n j u2,by rw[bu l1.1,p1],by rw[bu l2.1,p2]⟩
  · exact A4 ⟨j1,j2,l1,l2,dm l1.2.1 l2.2.1 r,k5 l1 k f u1,k5 l2 n j u2,by rw[bu l1.2.1,p1],by rw[bu l2.2.1,p2]⟩
 generalize decide (d=a)=e1 at q⊢
 generalize decide (e=a)=e2 at q⊢
 unfold Cf at h⊢
 rcases h with h|h|⟨h,h'⟩
 · have r:=q h;cases e1<;>cases e2<;>cases p<;>simp at r⊢<;>grind
 · have r:=q h;cases e1<;>cases e2<;>cases p<;>simp at r⊢<;>grind
 · have r:=q h;have r':=q h';cases e1<;>cases e2<;>cases p<;>simp at r r'⊢<;>grind
lemma ac7 {a b k t e f:ℕ}{d p:J}{U:I ℕ}(u:a≠b)(hl:Live R m T k t (insert (op d a b) U))(v:e∈insert a (insert b U))(z:f∈insert a (insert b U))(h1:e=a->a∉U)(j:e=b->b∉U)(h2:f=a->a∉U)(n:f=b->b∉U)(h:Cf N m T (insert a (insert b U)) e f p) : Cf N m T (insert (op d a b) U) (if e=a∨e=b then op d a b else e) (if f=a∨f=b then op d a b else f) p:=by
 have q:=λ{va vb:J} (h:t5 N m T _ e f va vb)=>xj u hl v z h1 j h2 n h
 rcases h with h|h|⟨h,h'⟩
 · exact A5 (q h)
 · exact A4 (A5 (q h))
 · exact A4 (A4 ⟨q h,q h'⟩)
def SG (N m T:ℕ)(S:Finset ℕ)(B:ℕ)(f:ℕ->ℕ)(σ:ℕ->Bool)(q:Bool):Prop := ∀ a∈S,fe N m T S a->f a< B∧∀ b∈S,a≠b->fe N m T S b->f a=f b->∀ p,Cf N m T S a b p->(σ a ^^ σ b)=!p∧(q->p)
lemma SG.mono {S:I ℕ}{B B':ℕ}{f:ℕ->ℕ}{σ:ℕ->J}{q:J}(h:SG N m T S B f σ q)(d:B≤ B'):SG N m T S B' f σ q :=
 λ a ha hb=>⟨by have:=(h a ha hb).1;omega,(h a ha hb).2⟩
lemma af7 {k t x y B:ℕ}{d q:J}{U:I ℕ}{f:ℕ->ℕ}{σ:ℕ->J}(h0:x≠y)(hl:Live R m T k t (insert (op d x y) U))(hf:op d x y∉U)(h:SG N m T (insert (op d x y) U) B f σ q) : SG N m T (insert x (insert y U)) (B+(if x∈U then 1 else 0)+(if y∈U then 1 else 0)) (λ c=>if c=x∧x∈U then B+(if y∈U then 1 else 0) else if c=y∧y∈U then B else f (if c=x∨c=y then op d x y else c)) (λ c=>σ (if c=x∨c=y then op d x y else c)) q:=by
 have nk:∀ {c},c∈insert x (insert y U)->¬(c=x∧x∈U)->¬(c=y∧y∈U)->fe N m T (insert x (insert y U)) c ->
   (c=x->x∉U)∧(c=y->y∉U)∧fe N m T (insert (op d x y) U) (if c=x∨c=y then op d x y else c) ∧
   f (if c=x∨c=y then op d x y else c)< B:=by
  intro c hc n1 n2 hb;have q1:c=x->x∉U:=λ e hx=>n1 ⟨e,hx⟩;have q2:c=y->y∉U:=λ e hy=>n2 ⟨e,hy⟩;have v:=kv h0 hl hc q1 q2 hb;exact⟨q1,q2,v,(h _ (d8 hc) v).1⟩
 intro c hc hbc
 have kb:∀ {b},b∈insert x (insert y U)->fe N m T (insert x (insert y U)) b->¬(b=x∧x∈U)->¬(b=y∧y∈U) ->
   (if b=x∧x∈U then B+(if y∈U then 1 else 0) else if b=y∧y∈U then B else f (if b=x∨b=y then op d x y else b))< B:=by
  intro b hb j n1 n2;rw[if_neg n1,if_neg n2];exact(nk hb n1 n2 j).2.2.2
 by_cases kx:c=x∧x∈U
 · refine⟨by dsimp only;rw[if_pos kx,if_pos kx.2];omega,λ b hb hcb j hfe=>?_⟩;dsimp only at hfe;rw[if_pos kx] at hfe;have h1:¬(b=x∧x∈U):=λ e=>hcb (kx.1.trans e.1.symm)
   by_cases u:b=y∧y∈U
   · rw[if_neg h1,if_pos u,if_pos u.2] at hfe;omega
   · have:=kb hb j h1 u;omega
 by_cases ky:c=y∧y∈U
 · refine⟨by dsimp only;rw[if_neg kx,if_pos ky,if_pos ky.2];omega,λ b hb hcb j hfe=>?_⟩;dsimp only at hfe;rw[if_neg kx,if_pos ky] at hfe;have h2:¬(b=y∧y∈U):=λ e=>hcb (ky.1.trans e.1.symm)
   by_cases n:b=x∧x∈U
   · rw[if_pos n,if_pos ky.2] at hfe;omega
   · have:=kb hb j n h2;omega
 obtain⟨q1,q2,v,h3⟩:=nk hc kx ky hbc;refine⟨by dsimp only;rw[if_neg kx,if_neg ky];omega,λ b hb hcb j hfe p hp=>?_⟩;dsimp only at hfe⊢;rw[if_neg kx,if_neg ky] at hfe
 by_cases n:b=x∧x∈U
 · rw[if_pos n] at hfe;omega
 by_cases u:b=y∧y∈U
 · rw[if_neg n,if_pos u] at hfe;omega
 obtain⟨r1,r2,hbb',_⟩:=nk hb n u j;rw[if_neg n,if_neg u] at hfe
 by_cases z:(c=x∨c=y)∧(b=x∨b=y)
 · rw[if_pos z.1,if_pos z.2]
   cases p
   · exfalso
     rcases z with ⟨rfl|rfl,rfl|rfl⟩
     · exact hcb rfl
     · exact dt h0 hl (q1 rfl) (r2 rfl) hp
     · exact dt h0 hl (r1 rfl) (q2 rfl) (kt.symm hp)
     · exact hcb rfl
   · simp
 · exact(h _ (d8 hc) v).2 _ (d8 hb) (bp hf hc hb hcb z) hbb' hfe p (ac7 h0 hl hc hb q1 q2 r1 r2 hp)
lemma lb {k t:ℕ}{S:I ℕ}(v:Live R m T k t S)(hm:a7 m T k t (C m (S:Set ℕ)))(ht:0< t) : ∃ f σ,SG N m T S (k+1 - t - S.card) f σ (decide (t=1)):=by
 induction v with
 | stop=>omega
 | @un k0 t0 a U v ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh v hm (b6 _ _ (by simp[h]));have h0:=(hu.min v hm).size.1;rw[A1 hf] at h0
  rcases H2 t0 with rfl|ht0
  · refine⟨λ_=>0,λ_=>true,λ c hc hbc=>?_⟩;obtain⟨rfl,ha⟩:=u7 v hc hbc;refine⟨by rw[B5 ha];dsimp only;omega,λ b hb hcb hbb=>absurd (u7 v hb hbb).1.symm hcb⟩
  obtain⟨f,σ,h⟩:=ih (hu.min v hm).2 ht0;rw[A1 hf] at h;have hq:∀ {p:J},decide (t0+1=1)=true->p=true:=λ e=>by simp at e;omega
  by_cases ha:a∈U
  · have eS:insert a U=U:=B5 ha
    have tb:∀ {c},c∈U->c≠a->fe N m T U c->fe N m T (insert (a^^^m) U) c∧f c< k0+1 - t0 - (U.card+1):=by intro c hc j hbc;have n:=gu (by simp[hc]:c∈insert a U) (λ e=>absurd e j) (by rwa[eS]);rw[if_neg j] at n;exact⟨n,(h c (by simp[hc]) n).1⟩
    rw[eS];refine⟨λ c=>if c=a then k0 - t0 - U.card else f c,σ,λ c hc hbc=>?_⟩
    by_cases j:c=a
    · subst j;refine⟨by simp;omega,λ b hb hcb hbb hfe=>?_⟩;have:=(tb hb (C8 hcb) hbb).2;simp[C8 hcb] at hfe;omega
    · obtain⟨n,h3⟩:=tb hc j hbc;refine⟨by simp[j];omega,λ b hb hcb hbb hfe p hp=>?_⟩
      by_cases u:b=a
      · subst u;simp[j] at hfe;omega
      · simp only[j,u,if_false] at hfe;have h1:=xt (by simp[hc]:c∈insert a U) (by simp[hb]:b∈insert a U) (λ e=>absurd e j) (λ e=>absurd e u) (by rwa[eS]);simp only[j,u,if_false,decide_false,Bool.xor_false] at h1;exact⟨((h c (by simp[hc]) n).2 b (by simp[hb]) hcb (tb hb u hbb).1 hfe p h1).1,hq⟩
  · refine⟨λ c=>f (if c=a then a^^^m else c),λ c=>σ (if c=a then a^^^m else c) ^^ decide (c=a),λ c hc hbc=>?_⟩;have n:=gu hc (λ_=>ha) hbc;refine⟨by have:=(h _ (bv hc) n).1;rw[A1 ha];dsimp only;omega,λ b hb hcb hbb hfe p hp=>⟨?_,hq⟩⟩;have:=((h _ (bv hc) n).2 _ (bv hb) (yj hf hc hb hcb) (gu hb (λ_=>ha) hbb) hfe _ (xt hc hb (λ_=>ha) (λ_=>ha) hp)).1;dsimp only;generalize σ (if c=a then a^^^m else c)=s1 at this⊢
    generalize σ (if b=a then a^^^m else b)=s2 at this⊢
    generalize decide (c=a)=e1 at this⊢
    generalize decide (b=a)=e2 at this⊢
    revert this;cases s1<;>cases s2<;>cases e1<;>cases e2<;>cases p<;>decide
 | @bi k0 t0 d x y U hxy hal v ih =>
  have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨hxy,U,rfl,rfl,hal⟩;have hf:op d x y∉U:=λ h=>hu.fresh v hm (b6 _ _ (by simp[h]));have z:=hu.min v hm;have h0:=z.size.1;obtain⟨f,σ,h⟩:=ih z.2 ht;rw[A1 hf] at h h0;refine⟨_,_,(af7 hxy v hf h).mono ?_⟩
  have h2:(insert x (insert y U)).card+(if x∈U then 1 else 0)+(if y∈U then 1 else 0)=U.card+2:=by by_cases hx:x∈U<;>by_cases hy:y∈U<;>simp[hx,hy,A1,hxy]
  split_ifs at h2⊢<;>omega
lemma yk {k:ℕ}{S:I ℕ}(d:Live R m T k 1 S)(e:a7 m T k 1 (C m (S:Set ℕ))) : ∃ (x:ℕ) (f:ℕ->ℕ),S.card+x=k∧(∀ a∈S,fe N m T S a->f a< x) ∧ ∀ a∈S,∀ b∈S,a≠b->fe N m T S a->fe N m T S b->kt N m T S a b->f a≠f b:=by obtain⟨f,σ,h⟩:=lb (N:=N) d e one_pos;refine⟨k+1 - 1 - S.card,f,by have:=(Min.size ⟨d,e⟩).1;omega,λ a ha hb=>(h a ha hb).1,λ a ha b hb hab hba hbb hc hf=>?_⟩;have:=((h a ha hba).2 b hb hab hbb hf false hc).2 rfl;simp at this
def c8 (N:ℕ)(p:Bool)(w i:ℕ):Bool := bif p then w.testBit i&&!w.testBit (N+i) else !w.testBit i&&w.testBit (N+i)
def fm (N:ℕ)(π:ℕ->Bool)(S:Finset ℕ)(a i:ℕ):Prop := c8 N (π a) a i=true∧∀ c∈S,c≠a->c8 N (π c) c i=false
lemma d4 {p:J}{w i:ℕ}(h:c8 N p w i=true):b9 N true w i=true:=by revert h;unfold c8 b9;cases p<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
lemma g8 {p:J}{w i:ℕ}(h:c8 N p w i=true):w.testBit i=p:=by revert h;unfold c8;cases p<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
lemma br {k t:ℕ}{S:I ℕ}(hl:Live R m T k t S)(hm:a7 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1) : ∃ π:ℕ->J, (∀ i,Lg N m T i->∃ w∈S,c8 N (π w) w i=true) ∧ (∀ {i1 i2 j1 j2 a b:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 -> a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> fm N π S a i1->fm N π S b i2->fm N π S a j1->fm N π S b j2->False):=by
 induction hl with
 | stop =>refine⟨λ_=>true,λ i hi=>⟨T,by simp,by simp[c8,hi.2.2.1,hi.2.2.2]⟩,?_⟩;intro _ _ _ _ a b _ _ _ _ ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U hl ih =>
  obtain⟨ha,hf,hc',u⟩:=fd hl hm (by omega);obtain⟨π',hcov',hrect'⟩:=ih u.2 hc';let π:ℕ->J:=λ c=>if c=a then !π' (a^^^m) else π' c
  have v:∀ {i:ℕ},Lg N m T i->c8 N (!π' (a^^^m)) a i=c8 N (π' (a^^^m)) (a^^^m) i:=by
   intro i hi;unfold c8;simp only[B6,hi.1,hi.2.1]
   cases π' (a^^^m)<;>cases a.testBit i<;>cases a.testBit (N+i)<;>rfl
  have h6:∀ {c:ℕ},c∈insert a U->(if c=a then a^^^m else c)∈insert (a^^^m) U:=by intro c hcS;split_ifs with h<;>simp at hcS⊢;grind
  have q2:∀ {c1 c2:ℕ},c1∈insert a U->c2∈insert a U->c1≠c2 ->
    (if c1=a then a^^^m else c1)≠(if c2=a then a^^^m else c2):=by
   intro c1 c2 h1 h2 h12;simp only[A6] at h1 h2
   split_ifs with p q q
   · exact absurd (p.trans q.symm) h12
   · intro e;exact hf (e ▸ h2.resolve_left q)
   · intro e;exact hf (e ▸ h1.resolve_left p)
   · exact h12
  have f:∀ {c i:ℕ},Lg N m T i->c∈insert a U->fm N π (insert a U) c i ->
    fm N π' (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
   intro c i hi hcS hu
   by_cases h7:c=a
   · subst c;rw[if_pos rfl];refine⟨by have h1:=hu.1;simp only[π,if_pos rfl] at h1;rwa[<-v hi],λ x hx hne'=>?_⟩;simp only[A6] at hx;have h4:x∈U:=hx.resolve_left hne';have h5:x≠a:=λ e=>ha (e ▸ h4);have h2:=hu.2 x (by simp[h4]) h5;simpa only [π,if_neg h5] using h2
   · rw[if_neg h7];refine⟨by have h1:=hu.1;simpa only [π,if_neg h7] using h1,λ x hx hne'=>?_⟩;simp only[A6] at hx
     rcases hx with rfl|h4
     · have h2:=hu.2 a (by simp) (C8 h7);simp only[π,if_pos rfl] at h2;rwa[<-v hi]
     · have h5:x≠a:=λ e=>ha (e ▸ h4);have h2:=hu.2 x (by simp[h4]) hne';simpa only [π,if_neg h5] using h2
  refine⟨π,λ i hi=>?_,?_⟩
  · obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A6] at hw
    rcases hw with rfl|hwU
    · exact⟨a,by simp,by simp only[π,if_pos rfl];rw[v hi];exact hs⟩
    · have q5:w≠a:=λ e=>ha (e ▸ hwU);exact⟨w,by simp[hwU],by simpa only [π,if_neg q5] using hs⟩
  · intro i1 i2 j1 j2 c1 c2 l1 l2 l3 l4 h1 h2 h12 r1 r2 u1 u2 u3 u4
    refine hrect' l1 l2 l3 l4 (h6 h1) (h6 h2) (q2 h1 h2 h12) ?_ ?_
     (f l1 h1 u1) (f l2 h2 u2) (f l3 h1 u3) (f l4 h2 u4)
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp[r1 a (by simp),l1.1,l2.1]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp[r2 a (by simp),l3.2.1,l4.2.1]
      · exact r2 w (by simp[hw])
 | @bi k t d x y U hxy hal hl ih =>
  obtain⟨hx,hy,hf,hc',u⟩:=ac hxy hal hl hm (by omega);obtain⟨π',hcov',hrect'⟩:=ih u.2 hc';let π:ℕ->J:=λ c=>if c=x∨c=y then π' (op d x y) else π' c
  have f:∀ {c i:ℕ},Lg N m T i->c∈insert x (insert y U)->fm N π (insert x (insert y U)) c i ->
    fm N π' (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i:=by
   intro c i hi hcS hu
   by_cases n:c=x∨c=y
   · rw[if_pos n]
     have hU:∀ w∈U,c8 N (π' w) w i=false:=by
      intro w hw;have h0:w≠x:=λ e=>hx (e ▸ hw);have h3:w≠y:=λ e=>hy (e ▸ hw);have q6:w≠c:=by rintro rfl;rcases n with rfl|rfl;exacts [hx hw,hy hw]
      have h2:=hu.2 w (by simp[hw]) q6;simpa only [π,h0,h3,or_self,if_false] using h2
     obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A6] at hw
     rcases hw with rfl|hw
     · refine⟨hs,λ z hz hne'=>?_⟩;simp only[A6] at hz;exact hU z (hz.resolve_left hne')
     · rw[hU w hw] at hs;simp at hs
   · rw[if_neg n];push Not at n;refine⟨by have h1:=hu.1;simpa only [π,n.1,n.2,or_self,if_false] using h1,λ w hw hne'=>?_⟩;simp only[A6] at hw
     rcases hw with rfl|hw
     · have h9:=hu.2 x (by simp) (C8 n.1);have q1:=hu.2 y (by simp) (C8 n.2);simp only[π,true_or,or_true,if_true] at h9 q1;revert h9 q1;unfold c8;simp only[b8]
       cases π' (op d x y)<;>cases d<;>cases x.testBit i<;>cases x.testBit (N+i) <;>
        cases y.testBit i<;>cases y.testBit (N+i)<;>simp
     · have h0:w≠x:=λ e=>hx (e ▸ hw);have h3:w≠y:=λ e=>hy (e ▸ hw);have h2:=hu.2 w (by simp[hw]) hne';simpa only [π,h0,h3,or_self,if_false] using h2
  refine⟨π,λ i hi=>?_,?_⟩
  · obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A6] at hw
    rcases hw with rfl|hw
    · by_cases q0:c8 N (π' (op d x y)) x i=true
      · exact⟨x,by simp,by simpa only [π,true_or,if_true] using q0⟩
      · refine⟨y,by simp,?_⟩;simp only[π,or_true,if_true];revert hs q0;unfold c8;simp only[b8]
        cases π' (op d x y)<;>cases d<;>cases x.testBit i<;>cases x.testBit (N+i) <;>
         cases y.testBit i<;>cases y.testBit (N+i)<;>simp
    · have h0:w≠x:=λ e=>hx (e ▸ hw);have h3:w≠y:=λ e=>hy (e ▸ hw);exact⟨w,by simp[hw],by simpa only [π,h0,h3,or_self,if_false] using hs⟩
  · intro i1 i2 j1 j2 c1 c2 l1 l2 l3 l4 h1 h2 h12 r1 r2 u1 u2 u3 u4
    by_cases j:(c1=x∨c1=y)∧(c2=x∨c2=y)
    · have v1:=(f l1 h1 u1).1;have v2:=(f l2 h2 u2).1;have v3:=(f l3 h1 u3).1;have v4:=(f l4 h2 u4).1;rw[if_pos j.1] at v1 v3;rw[if_pos j.2] at v2 v4
      have h8:op d x y=op d c1 c2:=by
       rcases j with ⟨rfl|rfl,rfl|rfl⟩
       · exact absurd rfl h12
       · rfl
       · exact g7 _ _ _
       · exact absurd rfl h12
      have q3:π c1=π' (op d c1 c2):=by rw[<-h8];simp only[π,j.1,if_true]
      have q4:π c2=π' (op d c1 c2):=by rw[<-h8];simp only[π,j.2,if_true]
      rw[h8] at v1 v2 v3 v4;have e1:=r1 c2 h2;have e2:=r2 c2 h2;have n1:=u1.2 c2 h2 (C8 h12);have n3:=u3.2 c2 h2 (C8 h12);have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;rw[q3] at s1 s3;rw[q4] at s2 s4 n1 n3;revert e1 e2 n1 n3 s1 s2 s3 s4 v1 v2 v3 v4;unfold c8;simp only[b8]
      cases π' (op d c1 c2)<;>cases d<;>simp<;>grind
    · refine hrect' l1 l2 l3 l4 (d8 h1) (d8 h2) (bp hf h1 h2 h12 j) ?_ ?_
       (f l1 h1 u1) (f l2 h2 u2) (f l3 h1 u3) (f l4 h2 u4)
      · intro w hw;simp at hw
        rcases hw with rfl|hw
        · simp only[b8,r1 x (by simp),r1 y (by simp)]
        · exact r1 w (by simp[hw])
      · intro w hw;simp at hw
        rcases hw with rfl|hw
        · simp only[b8,r2 x (by simp),r2 y (by simp)]
        · exact r2 w (by simp[hw])
lemma ar {k0 t:ℕ}{d:J}{x y:ℕ}{U:I ℕ}(h4:x≠y)(y1:Al R d x y)(h5:Live R m T k0 t (insert (op d x y) U))(hm:a7 m T (k0+1) t (C m ((insert x (insert y U):I ℕ):Set ℕ)))(b0:x∈U)(q3:y∉U)(hc:(insert x (insert y U)).card+t=k0+1){w0 a b:ℕ}(w1:w0∈insert x (insert y U))(q7:fe N m T (insert x (insert y U)) w0)(ha:a∈insert x (insert y U))(hb:b∈insert x (insert y U))(q4:a≠b)(a4:Ht N m T true (insert x (insert y U)) a b):False:=by
 have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨h4,U,rfl,rfl,y1⟩;have z0:op d x y∉insert x (insert y U):=λ h=>hu.fresh h5 hm (b6 _ _ (by simpa using h));have hf:op d x y∉U:=λ h=>z0 (by simp[h]);have eS:insert x (insert y U)=insert y U:=B5 (by simp[b0]);have h8:=hu.min h5 hm
 have u:(insert (op d x y) U).card+t=k0+1:=by rw[A1 hf];rw[eS,A1 q3] at hc;omega
 have hw0x:w0=x:=by by_contra hne;obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=kv h4 h5 w1 (λ e=>absurd e hne) (λ_=>q3) q7;have n:=ci h5 h8.2 u li lj (d8 w1) ui uj;rw[pi,pj] at n;simp at n
 subst w0;obtain⟨π,hcov',hrect'⟩:=br h5 h8.2 u
 have h3:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) x i ->
   (π x=x.testBit i∧c8 N (π x) x i=true) ∨
   (π (op d x y)=x.testBit i∧c8 N (π (op d x y)) (op d x y) i=true):=by
  intro i hi uxi;obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A6] at hw
  rcases hw with rfl|hw
  · right;have g1:=d4 hs;have c3:=g8 hs;have n:=ir uxi.1 (uxi.2 y (by simp) (C8 h4)) g1;rw[c3] at n;exact⟨n,hs⟩
  · by_cases q0:w=x
    · subst w;left;exact⟨(g8 hs).symm,hs⟩
    · exfalso;have:=uxi.2 w (by simp[hw]) q0;rw[d4 hs] at this;simp at this
 have h6:π x≠π (op d x y):=by
  obtain⟨ip,ineg,z3,b1,uip,c1,pip,b2⟩:=q7;have h1:=h3 z3 uip;rw[pip] at h1;have h2:=h3 b1 c1;rw[b2] at h2
  rcases h1 with ⟨p1,_⟩|⟨p1,_⟩<;>rcases h2 with ⟨p2,_⟩|⟨p2,_⟩<;>simp_all
 have h0:∀ {c:ℕ},c∈insert x (insert y U)->x≠c->Ht N m T true (insert x (insert y U)) x c->False:=by
  intro c hcS hxc hht';obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hht'
  have u0:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) x i ->
    fm N π (insert (op d x y) U) (if π x=x.testBit i then x else op d x y) i:=by
   intro i hi uxi
   have hU:∀ w∈U,w≠x->c8 N (π w) w i=false:=by intro w hw q0;by_contra k;rw[E5] at k;have:=uxi.2 w (by simp[hw]) q0;rw[d4 k] at this;simp at this
   have q5:π x≠x.testBit i->c8 N (π x) x i=false:=by intro f;by_contra k;rw[E5] at k;exact f (g8 k).symm
   have h9:π (op d x y)≠x.testBit i->c8 N (π (op d x y)) (op d x y) i=false:=by intro f;by_contra k;rw[E5] at k;have n:=ir uxi.1 (uxi.2 y (by simp) (C8 h4)) (d4 k);rw[g8 k] at n;exact f n
   rcases h3 hi uxi with ⟨q1,q2⟩|⟨q1,q2⟩
   · rw[if_pos q1];refine⟨q2,λ w hw f=>?_⟩;simp only[A6] at hw
     rcases hw with rfl|hw
     · exact h9 (by rw[<-q1];exact h6.symm)
     · exact hU w hw f
   · have w2:π x≠x.testBit i:=by rw[<-q1];exact h6
     rw[if_neg w2];refine⟨q2,λ w hw f=>?_⟩;simp only[A6] at hw
     rcases hw with rfl|hw
     · exact absurd rfl f
     · by_cases q0:w=x
       · subst w;exact q5 w2
       · exact hU w hw q0
  have g2:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) c i ->
    fm N π (insert (op d x y) U) (if c=y then op d x y else c) i:=by
   intro i hi uci;have v:=e8 (A5 rfl) h5 hi hcS (λ e=>absurd e hxc.symm) (λ_=>q3) uci;simp only[hxc.symm,H4] at v;obtain⟨w,hw,hs⟩:=hcov' i hi
   have hweq:w=(if c=y then op d x y else c):=by by_contra f;have:=v.2 w hw f;rw[d4 hs] at this;simp at this
   subst w;refine⟨hs,λ z hz f=>?_⟩;by_contra k;rw[E5] at k;have:=v.2 z hz f;rw[d4 k] at this;simp at this
  have x0:=u0 l1 u1;have c2:=u0 l3 u3;rw[<-p1] at c2;have b3:=g2 l2 u2;have c0:=g2 l4 u4;let zx:=if π x=x.testBit i1 then x else op d x y;let zc:=if c=y then op d x y else c;have z2:zx∈insert (op d x y) U:=by dsimp only[zx];split_ifs<;>simp[b0]
  have z1:zc∈insert (op d x y) U:=by
   have k:c=y∨c∈U:=by rw[eS] at hcS;simpa using hcS
   dsimp only[zc];split_ifs with h;simp;simp[k.resolve_left h]
  by_cases h7:zx=zc
  · have q6:zx=op d x y∧c=y:=by
     dsimp only[zx,zc] at h7;have k:c=y∨c∈U:=by rw[eS] at hcS;simpa using hcS
     split_ifs at h7 with q1 q2 q2
     · exfalso;exact hf (h7 ▸ b0)
     · exact absurd h7 hxc
     · exact⟨by dsimp only[zx];rw[if_neg q1],q2⟩
     · exfalso;exact hf (h7.symm ▸ k.resolve_left q2)
    obtain⟨hzx',hcy⟩:=q6;subst c;have q8:fm N π (insert (op d x y) U) zx i1:=x0;have a1:fm N π (insert (op d x y) U) zx j1:=c2;rw[hzx'] at q8 a1;have v1:b9 N true (op d x y) i1=true:=d4 q8.1;have v3:b9 N true (op d x y) j1=true:=d4 a1.1;have v2:b9 N true (op d x y) i2=true:=d4 (by simp only[if_pos rfl] at b3;exact b3.1);have v4:b9 N true (op d x y) j2=true:=d4 (by simp only[if_pos rfl] at c0;exact c0.1);have e1:=r1 x (by simp);have e2:=r2 x (by simp);have x1:=r1 y (by simp);have x2:=r2 y (by simp);have n1:=u1.2 y (by simp) (C8 h4);have n3:=u3.2 y (by simp) (C8 h4);have n2:=u2.2 x (by simp) h4;have n4:=u4.2 x (by simp) h4;have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;revert e1 e2 x1 x2 n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2;unfold b9;simp only[b8,B4]
    cases d<;>simp<;>grind
  · refine hrect' l1 l2 l3 l4 z2 z1 h7 ?_ ?_ x0 b3 c2 c0
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b8,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[b8,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
 by_cases a2:a=x
 · subst a;exact h0 hb q4 a4
 · by_cases a3:b=x
   · subst b;exact h0 ha q4.symm a4.symm
   · have c4:=ed h4 (A5 rfl) h5 ha hb (λ e=>absurd e a2) (λ_=>q3) (λ e=>absurd e a3) (λ_=>q3) a4;simp only[a2,a3,H4] at c4;have y0:a=y∨a∈U:=by rw[eS] at ha;simpa using ha
     have y2:b=y∨b∈U:=by rw[eS] at hb;simpa using hb
     have f:(if a=y then op d x y else a)≠(if b=y then op d x y else b):=by
      split_ifs with p q q
      · exact absurd (p.trans q.symm) q4
      · intro e;exact hf (e ▸ y2.resolve_left q)
      · intro e;exact hf (e ▸ y0.resolve_left p)
      · exact q4
     obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,_,_⟩:=c4;exact uf h5 h8.2 u l1 l2 l3 l4 (by simpa[a2] using d8 ha) (by simpa[a3] using d8 hb) f r1 r2 u1 u2 u3 u4
lemma uz {π:ℕ->J}{S:I ℕ}{c i:ℕ}(d:∃ w∈S,c8 N (π w) w i=true)(h:∀ w∈S,w≠c->b9 N true w i=true->c8 N (π w) w i=false):fm N π S c i:=by
 obtain⟨w,hw,hs⟩:=d;refine⟨?_,λ w' hw' hne=>?_⟩
 · by_contra hc;rw[Bool.not_eq_true] at hc;have:=h w hw (λ e=>by rw[e] at hs;rw[hs] at hc;simp at hc) (d4 hs);rw[hs] at this;simp at this
 · by_contra hc;rw[E5] at hc;have:=h w' hw' hne (d4 hc);rw[hc] at this;simp at this
lemma xl {k0 t0 x:ℕ}{U:I ℕ}(hl:Live R m T k0 t0 (insert (x^^^m) U))(hm:a7 m T (k0+1) (t0+1) (C m ((insert x U:I ℕ):Set ℕ)))(h8:x∈U)(f:(insert x U).card+(t0+1)=k0+1){w0 a b:ℕ}(h3:w0∈insert x U)(n:fe N m T (insert x U) w0)(ha:a∈insert x U)(hb:b∈insert x U)(h5:a≠b)(h0:Ht N m T true (insert x U) a b):False:=by
 have hu:Un m x (insert x U) (insert (x^^^m) U):=⟨U,rfl,rfl⟩;have hf:x^^^m∉U:=λ h=>hu.fresh hl hm (b6 _ _ (by simp[h]));have k:=hu.min hl hm;have eS:insert x U=U:=B5 h8;have ht:(insert (x^^^m) U).card+t0=k0+1:=by rw[A1 hf];rw[eS] at f;omega
 have tu:∀ {c i},c≠x->Lg N m T i->c∈insert x U->Uq N true (insert x U) c i->Uq N true (insert (x^^^m) U) c i :=λ d hi f h=>by simpa[d] using k5 hi (λ e=>absurd e d) f h
 have mU:∀ {c},c∈insert x U->c∈insert (x^^^m) U:=λ h=>by rw[eS] at h;simp[h]
 have q4:w0=x:=by by_contra hne;obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=n;have v:=ci hl k.2 ht li lj (mU h3) (tu hne li h3 ui) (tu hne lj h3 uj);rw[pi,pj] at v;simp at v
 subst w0;obtain⟨π,hcov',hrect'⟩:=br hl k.2 ht
 have d:∀ {i},Lg N m T i->Uq N true (insert x U) x i ->
   c8 N (π x) x i=true∨c8 N (π (x^^^m)) (x^^^m) i=true:=by
  intro i hi u;obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A6] at hw
  rcases hw with rfl|hw
  · exact A4 hs
  · by_cases h4:w=x
    · subst w;exact A5 hs
    · have:=u.2 w (by simp[hw]) h4;rw[d4 hs] at this;simp at this
 have hp:π (x^^^m)=π x:=by
  obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=n;have h1:=d li ui;have h2:=d lj uj;have q1:=ui.1;have q2:=uj.1;revert h1 h2 q1 q2;unfold c8 b9;simp only[B6,li.1,li.2.1,lj.1,lj.2.1,pi,pj]
  cases π x<;>cases π (x^^^m)<;>cases x.testBit (N+i)<;>cases x.testBit (N+j)<;>simp
 have q0:∀ {i},Lg N m T i->Uq N true (insert x U) x i ->
   fm N π (insert (x^^^m) U) (if x.testBit i=π x then x else x^^^m) i:=by
  intro i hi u;refine uz (hcov' i hi) λ w hw hne hsw=>?_;by_contra f;rw[E5] at f;have h6:=g8 f;simp only[A6] at hw
  rcases hw with rfl|hw
  · rw[hp,B6,hi.1] at h6;rw[if_neg (by cases x.testBit i<;>cases π x<;>simp_all)] at hne;exact hne rfl
  · by_cases h4:w=x
    · subst w;rw[if_pos h6] at hne;exact hne rfl
    · have:=u.2 w (by simp[hw]) h4;rw[hsw] at this;simp at this
 have h9:∀ {c i},c≠x->c∈insert x U->Lg N m T i->Uq N true (insert x U) c i->fm N π (insert (x^^^m) U) c i :=λ{c i} d f hi u=>uz (hcov' i hi) λ w hw hne hsw=>by have:=(tu d hi f u).2 w hw hne;rw[hsw] at this;simp at this
 have q3:∀ {c},c∈insert x U->c≠x->Ht N m T true (insert x U) x c->False:=by
  intro c f d hh;obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,_⟩:=hh;have z3:=q0 l3 u3;rw[<-p1] at z3;refine hrect' l1 l2 l3 l4 ?_ (mU f) ?_ (dm l1.1 l2.1 r1) (dm l3.2.1 l4.2.1 r2) (q0 l1 u1) (h9 d f l2 u2) z3 (h9 d f l4 u4)
  · split_ifs<;>simp[h8]
  · rw[eS] at f
    split_ifs<;>intro e
    · exact d e.symm
    · exact hf (e ▸ f)
 by_cases z:a=x
 · subst a;exact q3 hb (C8 h5) h0
 · by_cases h7:b=x
   · subst b;exact q3 ha z h0.symm
   · have hh:=tc ha hb (λ e=>absurd e z) (λ e=>absurd e h7) h0;simp only[z,h7,if_false] at hh;obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,_,_⟩:=hh;exact uf hl k.2 ht l1 l2 l3 l4 (mU ha) (mU hb) h5 r1 r2 u1 u2 u3 u4
lemma gl {k t:ℕ}{S:I ℕ}(j:Live R m T k t S):0< t -> a7 m T k t (C m (S:Set ℕ))->S.card+t=k -> ∀ {w0 a b:ℕ},w0∈S->fe N m T S w0 -> a∈S->b∈S->a≠b->Ht N m T true S a b->False:=by
 induction j with
 | stop=>intro h;omega
 | @un k0 t0 x U j ih =>
  intro _ hm hc w0 a b hw0 hbad ha hb hab hht
  by_cases e:x∈U
  · exact xl j hm e (by omega) hw0 hbad ha hb hab hht
  rcases H2 t0 with rfl|ht0
  · exact e (u7 j hw0 hbad).2
  have hu:Un m x (insert x U) (insert (x^^^m) U):=⟨U,rfl,rfl⟩;have hf:x^^^m∉U:=λ h=>hu.fresh j hm (b6 _ _ (by simp[h]))
  exact ih ht0 (hu.min j hm).2 (by rw[A1 hf];rw[A1 e] at hc;omega)
   (bv hw0) (gu hw0 (λ_=>e) hbad) (bv ha) (bv hb) (yj hf ha hb hab)
   (tc ha hb (λ_=>e) (λ_=>e) hht)
 | @bi k0 t0 d x y U hxy hal j ih =>
  intro htp hm hc w0 a b hw0 hbad ha hb hab hht;have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨hxy,U,rfl,rfl,hal⟩;have h0:op d x y∉insert x (insert y U):=λ h=>hu.fresh j hm (b6 _ _ (by simpa using h));have hf:op d x y∉U:=λ h=>h0 (by simp[h]);have u:=hu.min j hm
  by_cases e:x∈U
  · by_cases f:y∈U
    · have eS:insert x (insert y U)=U:=by rw[B5 f,B5 e]
      have h1:=u.size.1;rw[A1 hf] at h1;rw[eS] at hc;omega
    · exact ar hxy hal j hm e f hc hw0 hbad ha hb hab hht
  · by_cases f:y∈U
    · have v:insert x (insert y U)=insert y (insert x U):=E7 _ _ _;rw[g7] at j;rw[v] at hm hc hw0 hbad ha hb hht;exact ar hxy.symm hal.symm j hm f e hc hw0 hbad ha hb hab hht
    · have z:(insert (op d x y) U).card+t0=k0:=by
       rw[A1 (by simp[hxy,e]),A1 f] at hc;rw[A1 hf];omega
      by_cases n:(a=x∨a=y)∧(b=x∨b=y)
      · have:Ht N m T true (insert x (insert y U)) x y:=by
         rcases n with ⟨rfl|rfl,rfl|rfl⟩
         · exact absurd rfl hab
         · exact hht
         · exact hht.symm
         · exact absurd rfl hab
        exact jq hxy (A5 rfl) j e f this
      · exact ih htp u.2 z (d8 hw0) (kv hxy j hw0 (λ_=>e) (λ_=>f) hbad)
         (d8 ha) (d8 hb) (bp hf ha hb hab n)
         (ed hxy (A5 rfl) j ha hb (λ_=>e) (λ_=>f) (λ_=>e) (λ_=>f) hht)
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
structure X where
 w:W
 s:Nat
 p:Nat
 q:Nat
 u:Nat
structure Cm where
 a:List Nat
 b:List Nat
structure BV where
 g1x:Nat
 g1y:Nat
 g0x:Nat
 g0y:Nat
structure CmB where
 a:List BV
 b:List BV
structure HF where
 x:Nat
 y:Nat
def NN : Nat:=0x2f2
def AA : Nat:=0x1ffdffdff7fdff7fdfeffeffeffeffeffeffefff7fdffdffbffbff7fdfeffbfdfeff7ff7ff7ff7ffbffbffdfbfbf7fbffbffbffbffbfff7efeffbfdff7fdffefffdfdff7fbfdffdffefefeff7fbfeffbffdffefffdfff0000000000000000
def HX : Nat:=0x2040408040040040040040008101004020080200100020200804020020010101008040100400200100020000000000000000000
def HY : Nat:=0x200200200802008020100100100100100100100080200200400400802010040201008008008008004004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable section core
def te (l s a b c r:Nat):W := (λ p=>(λ q=>(λ pq=>⟨s,a,b,c,r,p,q,Nat.xor p pq,Nat.xor q pq⟩) (Nat.land p q)) (Nat.land (Nat.shiftRight s NN) l)) (Nat.land s l)
def rq (d:Bool)(w:W):Nat:=@Bool.rec (λ_=>Nat) w.sp0 (Nat.lor w.sp0 w.spN) d
def fb (d:Bool)(v:List W):Nat->Nat->Nat := @List.rec _ (λ_=>Nat->Nat->Nat) (λ_ b=>b) (λ w _ ih a b=>(λ u=>ih (Nat.lor a u) (Nat.lor b (Nat.land a u))) (rq d w)) v
def fk (d:Bool)(l:Nat)(v:List W):Nat:=Nat.xor l (fb d v 0 0)
def st (n:Nat)(f:Nat->Bool):Bool:=f n
def sp (d:Bool)(l s:Nat):Nat := @Bool.rec (λ_=>Nat) ((λ x=>Nat.xor x (Nat.land x (Nat.shiftRight s NN))) (Nat.land s l)) (Nat.land (Nat.xor s (Nat.shiftRight s NN)) l) d
def cov (d:Bool)(l:Nat)(v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>Nat.lor (sp d l w.s) ih) v
def x7 (d:Bool)(l:Nat)(v:List W):Nat->Nat->Nat := @List.rec _ (λ_=>Nat->Nat->Nat) (λ_ b=>b) (λ w _ ih a b=>(λ u=>ih (Nat.lor a u) (Nat.lor b (Nat.land a u))) (sp d l w.s)) v
def kp (d:Bool)(l:Nat)(v:List W):Nat:=x7 d l v 0 0
def l6 (f e:Nat):Bool:=@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land (Nat.land f e) HY) 0)) false (Nat.beq (Nat.land (Nat.land f HX) e) 0)
def n8 (f:Nat)(m:List Nat):Bool:=(@List.rec _ (λ_=>Bool) (false) (λ e _ ih=>(@Bool.rec (λ_=>Bool) (ih) (true) (l6 f e))) (m))
def jm (d:Bool)(l o:Nat)(w:W):Nat:=Nat.add (Nat.land (sp d l w.s) o) AA
def ce (d:Bool)(l o:Nat)(w:W):Nat := (λ u=>@Bool.rec (λ_=>Nat) (Nat.add u AA) (@Bool.rec (λ_=>Nat) (Nat.add u AA) (jm true l o w) (Nat.beq u 0)) d) (Nat.land (sp false l w.s) o)
def ms (x y:List Nat):List Nat:=@List.rec _ (λ_=>List Nat) y (λ e _ ih=>e :: ih) x
def vg (m:List Nat):Bool:=@List.rec _ (λ_=>Bool) false (λ f t ih=>@Bool.rec (λ_=>Bool) ih true (n8 f t)) m
def jl (f:Nat)(m:List Nat):List Nat := @List.rec _ (λ_=>List Nat) [] (λ e _ ih=>@Bool.rec (λ_=>List Nat) ih (e :: ih) (l6 f e)) m
def ac8 (m:List Nat):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (vg (jl f t))) t1) t) m
def ss (m:List Nat):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (ac8 (jl f t))) t2) t1) t) m
def su (m:List Nat):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ t3 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (ss (jl f t))) t3) t2) t1) t) m
def vl (m:List Nat):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ t3 _ => @List.rec _ (λ_=>Bool) false (λ_ t4 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (su (jl f t))) t4) t3) t2) t1) t) m
def z4 (xs:List Nat):Bool:=@List.rec _ (λ_=>Bool) true (λ_ _ _=>false) xs
def g6 (xs:List Nat):Bool:=@List.rec _ (λ_=>Bool) true (λ_ t _=>z4 t) xs
def bh (xs:List Nat):Bool:=@List.rec _ (λ_=>Bool) true (λ_ t _=>g6 t) xs
def g9 (cs:List Cm):Bool->Bool := @List.rec _ (λ_=>Bool->Bool) (λ_=>true) (λ c _ ih s=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (ih true) (g6 c.b)) (ih true) (g6 c.a)) false s) (ih s) (z4 c.b)) cs
def z5 (k:List Cm->Nat)(f:Nat)(cs:List Cm):List Nat->List Nat->List Cm->Nat := @List.rec _ (λ_=>List Nat->List Nat->List Cm->Nat) (λ S O R=>k (⟨S,O⟩ :: R)) (λ c _ ih S O R=>@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (ih S O (c :: R)) (ih (ms c.a S) (ms c.b O) R) (n8 f c.b)) (@Bool.rec (λ_=>Nat) (ih (ms c.b S) (ms c.a O) R) 0 (n8 f c.b)) (n8 f c.a)) cs
def jc (m:List Nat):List Cm->Nat := @List.rec _ (λ_=>List Cm->Nat) (λ cs=>@Bool.rec (λ_=>Nat) 2 1 (g9 cs false)) (λ f _ ih cs=>z5 ih f cs [f] [] []) m
def z7 (d:Bool)(o:Nat)(v:List W):List Nat->Bool := @List.rec _ (λ_=>List Nat->Bool) (λ_=>false) (λ w _ ih m=>(λ u=>@Bool.rec (λ_=>Bool) ((λ f=>@Bool.rec (λ_=>Bool) (ih (f :: m)) true (n8 f m)) (Nat.add u AA)) (ih m) (Nat.beq u 0)) (Nat.land (rq d w) o)) v
def j8 (d:Bool)(o:Nat)(v:List W):List Nat := @List.rec _ (λ_=>List Nat) [] (λ w _ ih=>(λ u0 => @Bool.rec (λ_=>List Nat) (Nat.add u0 AA :: ih) (@Bool.rec (λ_=>List Nat) ih ((λ u1=>@Bool.rec (λ_=>List Nat) (Nat.add u1 AA :: ih) ih (Nat.beq u1 0)) (Nat.land w.spN o)) d) (Nat.beq u0 0)) (Nat.land w.sp0 o)) v
def mkX (d:Bool)(_l o:Nat)(v:List W):List X := @List.rec _ (λ_=>List X) [] (λ w _ ih=>⟨w,w.s,w.p,w.q,Nat.land (rq d w) o⟩ :: ih) v
def rm (x y:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w _ ih h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def db (x:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w _ ih h=>@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (ih h) (Nat.beq w.s x)) v
def fh (o:W)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h [o]) (λ w t ih h=>@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (@Bool.rec (λ_=>Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def c6 (f:Nat->List W->Bool)(g:Nat)(mk:(List W->Bool)->Bool)(z:Nat):Bool := @Bool.rec (λ_=>Bool) false (st z (λ z=>mk (f z))) (Nat.beq (Nat.land z g) g)
def td (f:Nat->List W->Bool)(g e n z x y a c':Nat)(oa oc:Bool)(r0:List W):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false ((λ za => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (c6 f g (db a r0) (Nat.sub z y)) oa) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (c6 f g (λ h=>h r0) (Nat.sub za y)) (Nat.ble (Nat.succ (Nat.succ n)) e)) true (@Bool.rec (λ_=>Bool) false (c6 f g (db a r0) (Nat.sub z y)) oa)) true (@Bool.rec (λ_=>Bool) false (db c' r0 (f za)) oc)) (Nat.beq (Nat.land za g) g)) (Nat.sub z x)) (Nat.ble (Nat.succ n) e)) true (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (rm a c' r0 (f z)) oc) oa)
def zz (nr:Nat)(f:Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := (λ w=>(λ z0=>(λ zb => @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) ((λ pq=>fh ⟨s,x,y,w,nr,p,q,Nat.xor p pq,Nat.xor q pq⟩ v (td f g e n z0 a.c c.c a.s c.s oa oc)) (Nat.land p q)) false (Nat.beq s m)) false (Nat.beq s 0)) (Nat.beq (Nat.land zb g) g)) (@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub z0 a.c) c.c) (Nat.sub z0 a.c) oc) (@Bool.rec (λ_=>Nat) (Nat.sub z0 c.c) z0 oc) oa)) (Nat.sub (Nat.add z (Nat.land a.c c.c)) w)) (Nat.lor x y)
def xv (f:Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := zz 0 f m g e n z v a c oa oc s p q x y
def oaF (u s':Nat):Bool:=@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land u s') u) true (Nat.beq u 0)
def oaT (u q':Nat):Bool:=@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land u q') 0) true (Nat.beq u 0)
def f0 (h:W->W->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (h a c true true s p q x y) oc) oa
def f1 (h:W->W->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (h a c false true s p q x y) oc) (h a c true oc s p q x y) oa
def f2 (h:W->W->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool:=h a c oa oc s p q x y
def bm (h:W->W->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:X):Bool := X.rec (motive:=λ_=>Bool) (λ a s p q u=>X.rec (motive:=λ_=>Bool) (λ c s' p' q' u'=>(@Bool.rec (λ_=>Bool) (h a c (oaT u q') (oaT u' q) (Nat.lor s s') (Nat.lor p p') (Nat.lor q q') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (oaF u p') (oaF u' p) (Nat.land s s') (Nat.land p p') (Nat.land q q') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def u5 (p:X->Bool)(xs:List X):Bool:=(@List.rec _ (λ_=>Bool) (false) (λ c _ jh=>(@Bool.rec (λ_=>Bool) (jh) (true) (p c))) (xs))
def kf (h:X->X->Bool)(xs:List X):Bool := (@List.rec _ (λ_=>Bool) (false) (λ a r ih=>(@Bool.rec (λ_=>Bool) (ih) (true) (u5 (h a) r))) (xs))
def ij (q:Nat)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih (u5 (λ c=>@Bool.rec (λ_=>Bool) (h a c) false (Nat.beq c.s q)) xs) (Nat.beq a.s q)) xs
def il (q q':Nat)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih (@List.rec _ (λ_=>Bool) false (λ c _ jh=>@Bool.rec (λ_=>Bool) jh (h a c) (Nat.beq c.s q')) xs) (Nat.beq a.s q)) xs
def fs (xs:List X):List X:=@List.rec _ (λ_=>List X) [] (λ a _ ih=>@Bool.rec (λ_=>List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def em (h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>List X->Bool) (λ_=>false) (λ a r ih zs=>@Bool.rec (λ_=>Bool) (ih (a :: zs)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih zs) true (u5 (h a) zs)) true (u5 (h a) r)) (Nat.beq a.w.r 0)) xs []
def mf (h:X->X->Bool)(xs:List X):Bool:=kf h (fs xs)
def rk (f:Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v r:List W):Bool := (@List.rec _ (λ_=>Bool) (false) (λ a _ ih=>(@Bool.rec (λ_=>Bool) (ih) (true) ((@Bool.rec (λ_=>Bool) ((st (Nat.xor a.s m) (λ s=>(st (Nat.sub z a.c) (λ z=>fh ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v=>(@Bool.rec (λ_=>Bool) ((@Bool.rec (λ_=>Bool) (false) (c6 (f s) g (λ h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((@Bool.rec (λ_=>Bool) (false) (c6 (f s) g (db a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def af (l:Nat)(v:List W):Nat->Nat->(Nat->Nat->Bool)->Bool := @List.rec _ (λ_=>Nat->Nat->(Nat->Nat->Bool)->Bool) (λ a b k=>k a (Nat.xor l b)) (λ w _ ih a b k=>ih (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k) v
def an (f:Nat->Nat->List W->Bool)(l m g e n z q miss o0:Nat)(v r:List W):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false ((λ okRm=>(λ okKp => @Bool.rec (λ_=>Bool) false (st (Nat.xor a.s m) (λ s=>st (Nat.sub z a.c) (λ z1 => fh ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v' => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (c6 (f s) g (λ h=>h v') (Nat.sub z1 a.c)) okKp) true (@Bool.rec (λ_=>Bool) false (c6 (f s) g (db a.s v') z1) okRm))))) (@Bool.rec (λ_=>Bool) okKp true okRm)) (Nat.ble (Nat.succ n) e)) (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))) (Nat.beq (Nat.land a.spN miss) miss)) false (Nat.beq (Nat.succ a.s) q))) r
def tn (f:Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v:List W):Bool := af l v 0 0 (λ c0 o0=>an f l m g e n z q (Nat.xor l c0) o0 v v)
def pos (t:Nat):Bool:=match t with|0=>false|_+1=>true
def d7 (d:Bool)(l:Nat)(v:List W):Nat:=Nat.xor l (kp d l v)
def w7 (f:Nat->List W->Bool)(d:Bool)(l m g e n z:Nat)(v:List W)(go:(X->X->Bool)->List X->Bool):Bool := (λ h=>(λ xs=>@Bool.rec (λ_=>Bool) (go (bm (f0 h)) xs) (@Bool.rec (λ_=>Bool) (go (bm (f1 h)) xs) (go (bm (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e)) (mkX d l (fk d l v) v)) (xv f m g e (Nat.pred n) z v)
def frz (v:List W):List W := @List.rec _ (λ_=>List W) [] (λ w _ ih=>⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN⟩ :: ih) v
def k7 (v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>@Bool.rec (λ_=>Nat) ih (@Bool.rec (λ_=>Nat) w.s ih (Nat.ble w.s ih)) (Nat.beq w.r 0)) v
def lv (thr:Nat)(f:Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) (xv f m g e n z v a c oa oc s p q x y) false (Nat.ble s thr)
def gd (thr:Nat)(f:Nat->List W->Bool)(d:Bool)(l m g e n z:Nat)(v:List W)(go:(X->X->Bool)->List X->Bool):Bool := (λ h=>(λ xs=>@Bool.rec (λ_=>Bool) (go (bm (f0 h)) xs) (@Bool.rec (λ_=>Bool) (go (bm (f1 h)) xs) (go (bm (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e)) (mkX d l (fk d l v) v)) (lv thr f m g e (Nat.pred n) z v)
def prd (t:Nat)(h:Nat->Bool):Bool:=match t with|0=>false|n+1=>h n
def cv (d:Bool)(l:Nat)(v:List W)(b:Bool):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false b (Nat.beq (cov d l v) l)) b d
def f8 (l o:Nat)(w:W):Bool := (λ u=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land u w.s) u)) false (Nat.beq (Nat.land u w.s) 0)) (Nat.land (sp true l w.s) o)
def k6 (l o:Nat)(v:List W):Bool := @List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (f8 l o w)) v
def f9 (l o:Nat)(v:List W):Bool->Bool := @List.rec _ (λ_=>Bool->Bool) (λ_=>false) (λ w _ ih seen=>@Bool.rec (λ_=>Bool) (ih seen) (@Bool.rec (λ_=>Bool) (ih true) true seen) (f8 l o w)) v
def j0 (v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ_ _ ih=>Nat.succ ih) v
def f3 (d:Bool)(l e:Nat)(v:List W):Bool:=Nat.ble (j0 v) e&&Nat.beq (cov d l v) l
def e9 (a b:BV):Bool := @Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land a.g0y b.g0y) 0)) (Nat.beq (Nat.land a.g0x b.g0x) 0)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land a.g0y b.g0y) 0)) (Nat.beq (Nat.land a.g0x b.g0x) 0)) false (Nat.beq (Nat.land a.g1y b.g1y) 0)) (Nat.beq (Nat.land a.g1x b.g1x) 0)) (Nat.beq (Nat.land a.g0y b.g1y) 0)) (Nat.beq (Nat.land a.g0x b.g1x) 0)) (Nat.beq (Nat.land a.g1y b.g0y) 0)) (Nat.beq (Nat.land a.g1x b.g0x) 0)
def m3 (ρ:BV->BV->Bool)(f:BV)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ e _ ih=>@Bool.rec (λ_=>Bool) ih true (ρ f e)) m
def iz (ρ:BV->BV->Bool)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih=>@Bool.rec (λ_=>Bool) ih true (m3 ρ f t)) m
def fw (ρ:BV->BV->Bool)(f:BV)(m:List BV):List BV := @List.rec _ (λ_=>List BV) [] (λ e _ ih=>@Bool.rec (λ_=>List BV) ih (e :: ih) (ρ f e)) m
def xu (ρ:BV->BV->Bool)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (iz ρ (fw ρ f t))) t1) t) m
def je (ρ:BV->BV->Bool)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (xu ρ (fw ρ f t))) t2) t1) t) m
def y3 (x y:List BV):List BV := @List.rec _ (λ_=>List BV) y (λ e _ ih=>e :: ih) x
def al (ρ:BV->BV->Bool)(k:List CmB->Bool)(f:BV)(cs:List CmB):List BV->List BV->List CmB->Bool := @List.rec _ (λ_=>List BV->List BV->List CmB->Bool) (λ S O R=>k (⟨S,O⟩ :: R)) (λ c _ ih S O R=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih S O (c :: R)) (ih (y3 c.a S) (y3 c.b O) R) (m3 ρ f c.b)) (@Bool.rec (λ_=>Bool) (ih (y3 c.b S) (y3 c.a O) R) false (m3 ρ f c.b)) (m3 ρ f c.a)) cs
def kw (ρ:BV->BV->Bool)(m:List BV):List CmB->Bool := @List.rec _ (λ_=>List CmB->Bool) (λ_=>true) (λ f _ ih cs=>al ρ ih f cs [f] [] []) m
def rz (m:List BV):Bool:=iz e9 m
def mw (m:List BV):Bool:=je e9 m
def sb (m:List BV)(cs:List CmB):Bool:=kw e9 m cs
def b4 (o:Nat)(v:List W):Nat->Bool := @List.rec _ (λ_=>Nat->Bool) (λ k=>Nat.beq k 0) (λ w _ ih k=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (Nat.pred k)) true (Nat.beq k 1)) (ih k) (Nat.beq (Nat.land w.spN o) 0)) (ih k) (Nat.beq (Nat.land w.sp0 o) 0)) v
def ib (o:Nat)(w:W):BV := (λ fp fn=>⟨Nat.land fp HX,Nat.land fn HY,Nat.land fn HX,Nat.land fp HY⟩) (Nat.add (Nat.land w.sp0 o) AA) (Nat.add (Nat.land w.spN o) AA)
def b5 (o:Nat)(v:List W):List BV := @List.rec _ (λ_=>List BV) [] (λ w _ ih=>(λ u0=>@Bool.rec (λ_=>List BV) ((λ u1=>@Bool.rec (λ_=>List BV) ((λ fp fn=>⟨Nat.land fp HX,Nat.land fn HY,Nat.land fn HX,Nat.land fp HY⟩ :: ih) (Nat.add u0 AA) (Nat.add u1 AA)) ih (Nat.beq u1 0)) (Nat.land w.spN o)) ih (Nat.beq u0 0)) (Nat.land w.sp0 o)) v
def w4 (b:BV):BV:=⟨b.g0x,b.g0y,b.g1x,b.g1y⟩
def vh (m:List BV):List CmB->Bool := @List.rec _ (λ_=>List CmB->Bool) (λ_=>true) (λ f _ ih cs=>al e9 ih f cs [f] [w4 f] []) m
def vk (a b:BV):Bool:=e9 a b&&e9 a (w4 b)
def V4C (o:Nat)(v:List W)(b:Bool):Bool:=@Bool.rec (λ_=>Bool) false b (vh (b5 o v) [])
def nd (a b:HF):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land a.y b.y) 0)) false (Nat.beq (Nat.land a.x b.x) 0)
def s0 (f:HF)(m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ e _ ih=>@Bool.rec (λ_=>Bool) ih true (nd f e)) m
def i6 (f:Nat):HF:=⟨Nat.land f HX,Nat.land f HY⟩
def s9 (o:Nat)(v:List W):List HF->Bool := @List.rec _ (λ_=>List HF->Bool) (λ_=>false) (λ w _ ih m => (λ u0=>(λ u1 => @Bool.rec (λ_=>Bool) ((λ f0=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) ((λ f1=>@Bool.rec (λ_=>Bool) (ih (f1 :: f0 :: m)) true (s0 f1 m)) (i6 (Nat.add u1 AA))) (ih (f0 :: m)) (Nat.beq u1 0)) true (s0 f0 m)) (i6 (Nat.add u0 AA))) (@Bool.rec (λ_=>Bool) ((λ f1=>@Bool.rec (λ_=>Bool) (ih (f1 :: m)) true (s0 f1 m)) (i6 (Nat.add u1 AA))) (ih m) (Nat.beq u1 0)) (Nat.beq u0 0)) (Nat.land w.spN o)) (Nat.land w.sp0 o)) v
def aq (d:Bool)(o:Nat)(v:List W)(F:Nat->Bool):Bool := (λ m=>@Bool.rec (λ_=>Bool) ((λ r=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 1) (@Bool.rec (λ_=>Bool) (F 0) (F 1) (d&&b4 o v 2)) (Nat.beq r 1)) false (Nat.beq r 0)) (jc m [])) (@Bool.rec (λ_=>Bool) (F 0) (F 1) (d&&b4 o v 2)) (bh m)) (j8 d o v)
def ls {α β:Type}(f:α->β)(xs:List α):List β:=@List.rec _ (λ_=>List β) [] (λ x _ ih=>f x :: ih) xs
def zw {α:Type}(p:α->Bool)(xs:List α):Bool:=@List.rec _ (λ_=>Bool) false (λ x _ ih=>p x||ih) xs
def g5 (w:W)(p:Nat):Nat := @Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (Nat.lor w.sp0 w.spN) w.spN (Nat.beq p 2)) w.sp0 (Nat.beq p 1)
def vd (xs:List Nat):Nat:=@List.rec _ (λ_=>Nat) 0 (λ x _ ih=>Nat.lor x ih) xs
def twL (xs:List Nat):Nat:=@List.rec _ (λ_=>Nat) 0 (λ x r ih=>Nat.lor (Nat.land x (vd r)) ih) xs
def ng (l:Nat)(vp:List (W × Nat)):Nat:=Nat.xor l (twL (ls (λ x=>g5 x.1 x.2) vp))
def aa3 (w:W)(p u:Nat):Nat := @Bool.rec (λ_=>Nat) p (@Bool.rec (λ_=>Nat) 1 (@Bool.rec (λ_=>Nat) 2 0 (Nat.beq (Nat.land u w.spN) 0)) (Nat.beq (Nat.land u w.sp0) 0)) (Nat.beq p 0)
def gj (l:Nat)(vp:List (W × Nat)):List (W × Nat) := (λ o=>ls (λ x=>(x.1,aa3 x.1 x.2 (Nat.land (g5 x.1 x.2) o))) vp) (ng l vp)
def ml (l:Nat)(vp:List (W × Nat)):Bool := (λ o=>!Nat.beq (vd (ls (λ x=>g5 x.1 x.2) vp)) l || zw (λ x=>!Nat.beq (Nat.land (Nat.land (g5 x.1 x.2) o) x.1.sp0) 0 && !Nat.beq (Nat.land (Nat.land (g5 x.1 x.2) o) x.1.spN) 0) vp) (ng l vp)
def gh (o:Nat)(vp:List (W × Nat)):List Nat->Bool := @List.rec _ (λ_=>List Nat->Bool) (λ_=>false) (λ x _ ih m=>(λ u=>@Bool.rec (λ_=>Bool) ((λ f=>@Bool.rec (λ_=>Bool) (ih (f :: m)) true (n8 f m)) (Nat.add u AA)) (ih m) (Nat.beq u 0)) (Nat.land (g5 x.1 x.2) o)) vp
def wh (l:Nat)(n:Nat):List (W × Nat)->Bool := @Nat.rec (λ_=>List (W × Nat)->Bool) (λ vp=>ml l vp||gh (ng l vp) vp []) (λ_ ih vp=>ml l vp||ih (gj l vp)) n
def V41 (d:Bool)(l:Nat)(v:List W)(b:Bool):Bool := @Bool.rec (λ_=>Bool) b (@Bool.rec (λ_=>Bool) b false (wh l 4 (ls (λ w=>(w,0)) v))) d
def af8 (t l e:Nat)(v:List W)(F:Nat->Bool):Bool := (λ d=>(λ n=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (vl (j8 d (fk d l v) v))) (Nat.ble 6 n)) (Nat.beq (Nat.succ (Nat.succ (Nat.succ (Nat.succ n)))) e)) (@Bool.rec (λ_=>Bool) (F 0) ((λ o=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (su (j8 d o v))) (Nat.ble 5 n)) false (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (je vk (b5 o v)) (d&&b4 o v 4)) (@Bool.rec (λ_=>Bool) false (mw (b5 o v)) (b4 o v 4)) (Nat.beq t 1))) (fk d l v)) (Nat.ble 4 n)) (Nat.beq (Nat.succ (Nat.succ (Nat.succ n))) e)) (@Bool.rec (λ_=>Bool) (F 0) ((λ o=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (ss (j8 d o v))) (Nat.ble 4 n)) false (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) true false (kw vk (b5 o v) [])) (d&&b4 o v 3)) (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) true false (sb (b5 o v) [])) (b4 o v 3)) (Nat.beq t 1))) (fk d l v)) (Nat.ble 3 n)) (Nat.beq (Nat.succ (Nat.succ n)) e)) ((λ o=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (aq d o v F) (@Bool.rec (λ_=>Bool) (V4C o v (aq d o v F)) false (s9 o v [])) (d&&b4 o v 1)) ((λ bs=>@List.rec _ (λ_=>Bool) (aq true o v F) (λ_ t1 _=>@List.rec _ (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) false (s9 o v [])) (λ_ _ _=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 1) false (s9 o v [])) false (rz bs)) t1) bs) (b5 o v)) (Nat.beq t 1)) (fk d l v)) (Nat.beq (Nat.succ n) e)) ((λ o=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (V41 d l v (F 0)) false (z7 d o v [])) false (d&&b4 o v 1)) (fk d l v)) (Nat.beq n e)) (j0 v)) (pos t)
def iw (t l e:Nat)(v:List W)(F:Nat->Bool):Bool := @Bool.rec (λ_=>Bool) false (af8 t l e v F) (f3 (pos t) l e v)
def ei (d:Bool)(l:Nat)(f:Nat->Nat->List W->Bool)(m g e n z q:Nat)(v:List W):Bool := @Bool.rec (λ_=>Bool) (tn f l m g e n z q v) (rk (λ q z v=>cv true l v (f q z v)) l m g e n z q v v) d
def mv (F:Nat->Nat->Nat->List W->Bool)(l m g k t z:Nat)(v:List W)(y:Nat):Bool := (λ n=>@Bool.rec (λ_=>Bool) (prd t (λ s=>(λ v'=>ei (pos s) l (λ q z v=>iw s l (Nat.sub k s) v (λ y => @Bool.rec (λ_=>Bool) (prd s (λ s=>ei (pos s) l (λ q' z v=>iw s l (Nat.sub (Nat.sub k 1) s) v (λ y => w7 (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) (j0 v) z v (il q q'))) m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) (j0 v) z (Nat.succ q) v)) true (w7 (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) (j0 v) z v (ij q)))) m g (Nat.sub (Nat.sub k s) y) n z 0 v') (frz v))) true (w7 (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v em)) (j0 v)
def b7 (l m g:Nat)(fuel:Nat):Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->List W->Bool) (λ k t _ v=>f3 (pos t) l (k+1 - t) v) (λ_ ih k t z v=>@Bool.rec (λ_=>Bool) (iw t l (Nat.sub (Nat.succ k) t) v (λ y=>mv ih l m g k t z v y)) (f3 (pos t) l (k+1 - t) v) (Nat.ble (j0 v) 1)) fuel
def a6 (l m g K:Nat)(fuel:Nat):Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->List W->Bool) (λ k t _ v=>f3 (pos t) l (k+1 - t) v) (λ_ ih k t z v=>@Bool.rec (λ_=>Bool) (iw t l (Nat.sub (Nat.succ k) t) v (λ y => @Bool.rec (λ_=>Bool) (mv (b7 l m g K) l m g k t z v y) true (gd (k7 v) (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) (j0 v) z v mf))) (f3 (pos t) l (k+1 - t) v) (Nat.ble (j0 v) 1)) fuel
end core
lemma n9 (v:Y W):j0 v=v.length:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>show Nat.succ (j0 v)=_;rw[ih];rfl
lemma bR (c e t:J):(@Bool.rec (λ_=>J) e t c:J)=bif c then t else e:=by cases c<;>rfl
lemma ap (n:ℕ)(f:ℕ->J):st n f=f n:=by cases n<;>rfl
lemma nl (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma no (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma nx (a b:ℕ):Nat.xor a b=a^^^b:=rfl
lemma rx (a b:ℕ):Nat.shiftRight a b=a >>> b:=rfl
lemma c5 (d:J)(l s i:ℕ):(sp d l s).testBit i=(l.testBit i&&b9 NN d s i):=by
 cases d<;>simp[sp,b9,nl,nx,rx,D0] <;>
  cases l.testBit i<;>cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma j6 (d:J)(l i:ℕ)(v:Y W):(cov d l v).testBit i=true ↔ ∃ w∈v,(sp d l w.s).testBit i=true:=by
 induction v with
 | nil=>simp[cov]
 | cons w v ih =>change(Nat.lor (sp d l w.s) (cov d l v)).testBit i=true ↔ _;simp[no,ih]
lemma kr (d:J)(l i:ℕ)(v:Y W) : ∀ a b,(x7 d l v a b).testBit i=false -> b.testBit i=false ∧ (∀ w∈v,¬ (a.testBit i=true∧(sp d l w.s).testBit i=true)) ∧ v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)):=by
 induction v with
 | nil=>intro a b h;exact⟨h,by simp,by simp⟩
 | cons w v ih =>
  intro a b h;change(x7 d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)))).testBit i=false at h;obtain⟨hb,ha,hp⟩:=ih _ _ h;simp only[no,nl,D1,A7,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at hb;refine⟨hb.1,?_,C2.2 ⟨λ w' hw' ⟨h1,h2⟩=>?_,hp⟩⟩
  · intro x hx ⟨hax,hsx⟩;simp only[A2] at hx
    rcases hx with rfl|hx
    · rcases hb.2 with h1|h1<;>simp_all
    · exact ha x hx ⟨by simp[no,hax],hsx⟩
  · exact ha w' hw' ⟨by simp[no,h1],h2⟩
lemma ru (d:J)(l i:ℕ)(v:Y W)(h:(kp d l v).testBit i=false) : v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
 (kr d l i v 0 0 h).2.2
def bw (v:List W)(S:Finset ℕ):Prop:=(v.map W.s).Nodup∧(v.map W.s).toFinset=S
lemma bw.mem {v:Y W}{S:I ℕ}(h:bw v S){x:ℕ}:x∈S ↔ ∃ w∈v,w.s=x:=by rw[<-h.2];simp
lemma bw.inj {v:Y W}{S:I ℕ}(h:bw v S){w f:W}(j:w∈v)(d:f∈v)(e:w.s=f.s):w=f :=
 List.inj_on_of_nodup_map h.1 j d e
lemma bw.card {v:Y W}{S:I ℕ}(h:bw v S):S.card=v.length:=by rw[<-h.2,List.toFinset_card_of_nodup h.1,G1]
lemma s8 {d:J}{l i:ℕ}{v:Y W}{S:I ℕ}(h:bw v S){w:W}(j:w∈v)(f:(Nat.land (sp d l w.s) (d7 d l v)).testBit i=true):l.testBit i=true∧Uq NN d S w.s i:=by
 simp only[nl,d7,nx,A7,B6,A8,c5] at f;obtain⟨⟨hl,hs⟩,ht⟩:=f;have ht:(kp d l v).testBit i=false:=by simpa[hl] using ht
 refine⟨hl,hs,λ c hc hne=>?_⟩;obtain⟨w',hw',rfl⟩:=h.mem.1 hc;have hp:=ru d l i v ht
 haveI:Std.Symm (λ w w':W=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
  ⟨λ a b h h'=>h h'.symm⟩
 have:=hp.forall j hw' (λ e=>hne (by rw[e]));simp only[c5,hl,hs,C3,true_and] at this;simpa using this
lemma fx {r:Y W}{S:I ℕ}{d:J}{l:ℕ}(k:bw r S){w:W}(n:w∈r) : ∃ u p,ce d l (d7 d l r) w=u+AA ∧ (∀ i,u.testBit i=true->l.testBit i=true∧Uq NN d S w.s i∧w.s.testBit i=p):=by
 cases d
 · refine⟨Nat.land (sp false l w.s) (d7 false l r),true,rfl,λ i hi=>?_⟩;obtain⟨q1,q2⟩:=s8 k n (d:=false) hi;refine⟨q1,q2,?_⟩;simp only[nl,A7,c5,A8] at hi;have hs:=hi.1.2;revert hs;simp only[b9,cond_false];cases w.s.testBit i<;>simp
 · change ∃ u p,(@Bool.rec (λ_=>ℕ) (jm false l (d7 true l r) w) (jm true l (d7 true l r) w)
      (Nat.beq (Nat.land (sp false l w.s) (d7 true l r)) 0):ℕ)=u+AA∧_
   cases h0:Nat.beq (Nat.land (sp false l w.s) (d7 true l r)) 0
   · refine⟨Nat.land (sp false l w.s) (d7 true l r),true,rfl,λ i hi=>?_⟩;have e:=hi;simp only[nl,A7,c5,A8] at e
     obtain⟨q1,q2⟩:=s8 k n (d:=true) (by
      simp only[nl,A7,c5,A8]
      exact⟨⟨e.1.1,x6 _ e.1.2⟩,e.2⟩)
     refine⟨q1,q2,?_⟩;have hs:=e.1.2;revert hs;simp only[b9,cond_false];cases w.s.testBit i<;>simp
   · refine⟨Nat.land (sp true l w.s) (d7 true l r),false,rfl,λ i hi=>?_⟩;obtain⟨q1,q2⟩:=s8 k n (d:=true) hi;refine⟨q1,q2,?_⟩;have hz:Nat.land (sp false l w.s) (d7 true l r)=0:=B2 h0;by_contra hwt;have j:w.s.testBit i=true:=by cases h:w.s.testBit i<;>simp_all
     have e:=hi;simp only[nl,A7,c5,A8] at e
     have f:(Nat.land (sp false l w.s) (d7 true l r)).testBit i=true:=by simp only[nl,A7,c5,A8];refine⟨⟨e.1.1,?_⟩,e.2⟩;have hs:=e.1.2;revert hs;simp only[b9,cond_true,cond_false,j];cases w.s.testBit (NN+i)<;>simp
     rw[hz] at f;simp at f
def kk : List (ℕ × ℕ):=[(63,77),(77,92),(92,105),(105,118),(118,128),(128,138),(138,147),(147,156),(156,164),(164,172),(172,185),(185,197),(197,206),(206,215),(215,225),(225,233),(233,248),(248,261),(261,271),(271,281),(281,290),(290,300),(300,308),(308,315),(315,330),(330,342),(342,354),(354,366),(366,378),(378,387),(387,394),(394,402),(402,409)]
def kl : List (ℕ × ℕ):=[(409,422),(422,434),(434,447),(447,459),(459,471),(471,483),(483,492),(492,501),(501,510),(510,520),(520,529),(529,539),(539,550),(550,562),(562,573),(573,585),(585,595),(595,608),(608,620),(620,632),(632,644),(644,656),(656,668),(668,680),(680,689),(689,699),(699,709),(709,719),(719,729),(729,741),(741,753)]
def px (s:ℕ × ℕ):Bool:=decide (s.1< s.2)&&decide (AA % 2 ^ s.2+2 ^ (s.1+1)=2 ^ s.2+AA % 2 ^ s.1) && !AA.testBit s.1&&!AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k9 : kk.all px=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l0 : kl.all px=true:=by decide +kernel
def dr (L:List (ℕ × ℕ)):ℕ:=L.foldr (λ s x=>2 ^ s.2|||x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xn : HX=dr kk:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xp : HY=dr kl:=by decide +kernel
lemma t6 {L:Y (ℕ × ℕ)}{h:ℕ}(d:(dr L).testBit h=true):∃ s∈L,s.2=h:=by
 induction L with
 | nil=>simp[dr] at d
 | cons s L ih =>
  change(2 ^ s.2|||dr L).testBit h=true at d;rw[D1,Nat.testBit_two_pow,F1] at d
  rcases d with d|d
  · exact⟨s,by simp,by simpa using d⟩
  · obtain⟨s',hs',e⟩:=ih d;exact⟨s',by simp[hs'],e⟩
lemma ac6 {u A p h:ℕ}(v:p< h)(n:A % 2 ^ h+2 ^ (p+1)=2 ^ h+A % 2 ^ p)(d:A.testBit h=false)(f:u.testBit h=false)(j:u.testBit p=false)(k:(u+A).testBit h=true) : ∃ i,p< i∧i< h∧u.testBit i=true:=by
 by_contra hno;push Not at hno
 have e1:u % 2 ^ h=u % 2 ^ p:=by
  apply A9;intro i;simp only[J2]
  by_cases h1:i< p
  · simp[h1,show i< h by omega]
  · by_cases h2:i< h
    · rcases Nat.lt_or_ge p i with h3|h3
      · simp[h1,hno i h3 h2]
      · obtain rfl:i=p:=by omega
        simp[j]
    · simp[h1,h2]
 have l1:=Nat.mod_lt u (Nat.two_pow_pos p);have l2:=Nat.mod_lt A (Nat.two_pow_pos p);have e:u % 2 ^ h+A % 2 ^ h< 2 ^ h:=by rw[e1];have:=Nat.pow_succ 2 p;omega
 have e2:(u+A).testBit h=(u / 2 ^ h+A / 2 ^ h).testBit 0:=by
  have:u+A=2 ^ h*(u / 2 ^ h+A / 2 ^ h)+(u % 2 ^ h+A % 2 ^ h):=by have a1:=Nat.div_add_mod u (2 ^ h);have a2:=Nat.div_add_mod A (2 ^ h);rw[Nat.mul_add];omega
  rw[this,H5 _ e];simp
 have b1:(u / 2 ^ h).testBit 0=false:=by rw[<-f,K3];simp
 have b2:(A / 2 ^ h).testBit 0=false:=by rw[<-d,K3];simp
 rw[e2] at k;simp[Nat.testBit_zero] at k b1 b2;omega
def ac4 (L:List (ℕ × ℕ))(i j:ℕ):Prop:=∃ s∈L,s.1< i∧i< s.2∧s.1< j∧j< s.2
def dq (l s:ℕ):Prop:=(∀ i j,ac4 kk i j->l.testBit i=true->l.testBit j=true->s.testBit i=s.testBit j) ∧ (∀ i j,ac4 kl i j->l.testBit i=true->l.testBit j=true->s.testBit (NN+i)=s.testBit (NN+j))
lemma c7 {L:Y (ℕ × ℕ)}(e:L.all px=true){u:ℕ}(d:∀ i,u.testBit i=true->AA.testBit i=true){s:ℕ × ℕ}(f:s∈L)(hb:(u+AA).testBit s.2=true):∃ i,s.1< i∧i< s.2∧u.testBit i=true:=by
 have h:=E3.1 e s f;simp only[px,A8,F9,D6] at h;refine ac6 h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
 · by_contra hc;have:=d _ (by simpa using hc);rw[h.2] at this;simp at this
 · by_contra hc;have:=d _ (by simpa using hc);rw[h.1.2] at this;simp at this
lemma l7 (a b:ℕ):l6 a b=l6 b a:=by
 have h1:Nat.land (Nat.land a HX) b=Nat.land (Nat.land b HX) a:=by apply A9;intro i;simp only[nl,A7];cases a.testBit i<;>cases b.testBit i<;>cases HX.testBit i<;>rfl
 have h2:Nat.land a b=Nat.land b a:=F8 a b;simp only[l6,h1,h2]
lemma ai {f e:ℕ}(h:l6 f e=true) : (∃ s∈kk,f.testBit s.2=true∧e.testBit s.2=true)∧(∃ s∈kl,f.testBit s.2=true∧e.testBit s.2=true):=by
 have d:∀ H,Nat.beq (Nat.land (Nat.land f e) H) 0=false->∃ i,f.testBit i=true∧e.testBit i=true∧H.testBit i=true:=by
  intro H hH;have n:(f&&&e&&&H)≠0:=λ h0=>by rw[nl,nl,h0] at hH;simp at hH
  obtain⟨i,hi⟩:=C9 n;simp at hi;exact⟨i,hi.1.1,hi.1.2,hi.2⟩
 have k:Nat.land (Nat.land f HX) e=Nat.land (Nat.land f e) HX:=by apply A9;intro i;simp only[nl,A7];cases f.testBit i<;>cases e.testBit i<;>cases HX.testBit i<;>rfl
 simp only[l6,k,bR] at h
 cases h1:Nat.beq (Nat.land (Nat.land f e) HX) 0 with
 | true=>rw[h1] at h;simp only[cond_true,G6] at h
 | false =>
  cases h2:Nat.beq (Nat.land (Nat.land f e) HY) 0 with
  | true=>rw[h1,h2] at h;simp only[cond_true,cond_false,G6] at h
  | false =>obtain⟨i,a1,a2,a3⟩:=d _ h1;obtain⟨j,b1,b2,b3⟩:=d _ h2;rw[xn] at a3;rw[xp] at b3;obtain⟨s,hs,rfl⟩:=t6 a3;obtain⟨s',hs',rfl⟩:=t6 b3;exact⟨⟨s,hs,a1,a2⟩,⟨s',hs',b1,b2⟩⟩
lemma y9 {f:ℕ}{m:Y ℕ}(h:∀ e∈m,l6 f e=false):n8 f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>change(@Bool.rec (λ_=>J) (n8 f m) true (l6 f e):J)=false;rw[bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
lemma Live.pos {m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):0< S.card:=by
 cases h with
 | stop=>simp
 | un=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
 | bi=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n:ℕ)(f:ℕ->ℕ):ℕ:=∑ j∈Finset.range n,f j*2 ^ (5*j)
lemma dk (n:ℕ)(f:ℕ->ℕ):pk (n+1) f=2 ^ (5*n)*f n+pk n f:=by rw[pk,Finset.sum_range_succ,<-pk];ring
lemma xz {n:ℕ}{f:ℕ->ℕ}(h:∀ j< n,f j< 32):pk n f< 2 ^ (5*n):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>have:=ih (λ j hj=>h j (by omega));have h2:=h n (by omega);rw[dk,show 5*(n+1)=5*n+5 by ring,pow_add];have:2 ^ (5*n)*f n≤ 2 ^ (5*n)*31:=Nat.mul_le_mul_left _ (by omega);omega
lemma mj (n:ℕ)(f g:ℕ->ℕ):pk n f+pk n g=pk n (λ j=>f j+g j):=by simp[pk,<-Finset.sum_add_distrib,add_mul]
lemma i5 {n:ℕ}{f g:ℕ->ℕ}(h:∀ j< n,f j=g j):pk n f=pk n g :=
 Finset.sum_congr rfl λ j hj=>by rw[h j (by simpa using hj)]
lemma t8 {n:ℕ}{f g:ℕ->ℕ}(h:∀ j< n,g j≤ f j):pk n f - pk n g=pk n (λ j=>f j - g j):=by
 have:pk n (λ j=>f j - g j)+pk n g=pk n f:=by rw[mj];exact i5 λ j hj=>Nat.sub_add_cancel (h j hj)
 omega
lemma kh {n:ℕ}{f:ℕ->ℕ}(h:∀ j< n,16≤ f j∧f j< 32) : pk n f&&&pk n (λ_=>16)=pk n (λ_=>16):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>
  have ih:=ih (λ j hj=>h j (by omega));have h1:pk n f< 2 ^ (5*n):=xz λ j hj=>(h j (by omega)).2;have h2:pk n (λ_=>16)< 2 ^ (5*n):=xz λ_ _=>by omega
  have h3:f n&&&16=16:=by
   obtain⟨a,b⟩:=h n (by omega);generalize f n=x at *
   interval_cases x<;>rfl
  rw[dk,dk];apply A9;intro i;rw[A7,H5 _ h1,H5 _ h2]
  split_ifs with hi
  · rw[<-A7,ih]
  · rw[<-A7,h3]
def ee (n x:ℕ):Prop:=∀ i,x.testBit i=true->i % 5=0∧i / 5< n
lemma ya {n:ℕ}:∀ {x:ℕ},ee n x->x=pk n (λ j=>(x.testBit (5*j)).toNat):=by
 induction n with
 | zero =>intro x h;simp only[pk,Finset.range_zero,Finset.sum_empty];apply A9;intro i;by_contra hc;have:=h i (by simpa using hc);omega
 | succ n ih =>
  intro x h
  have hm:ee n (x % 2 ^ (5*n)):=by intro i hi;simp only[J2,A8,F9] at hi;exact⟨(h i hi.2).1,by omega⟩
  have e:=ih hm
  have hd:x / 2 ^ (5*n)=(x.testBit (5*n)).toNat:=by
   apply A9;intro i;rw[K3]
   cases i with
   | zero=>cases hb:x.testBit (5*n)<;>simp[hb]
   | succ i =>
    have e1:x.testBit (i+1+5*n)=false:=by by_contra hc;have:=h _ (by simpa using hc);omega
    rw[e1]
    cases x.testBit (5*n)<;>simp[Nat.testBit_succ]
  rw[dk,<-hd]
  have e2:pk n (λ j=>(x.testBit (5*j)).toNat)=x % 2 ^ (5*n):=by
   conv_rhs=>rw[e]
   refine i5 λ j hj=>?_;rw[J2];simp[show 5*j< 5*n by omega]
  rw[e2];exact(Nat.div_add_mod x _).symm
lemma eg {n x y:ℕ}(d:ee n x):ee n (x&&&y):=λ i hi=>d i (by simp at hi;exact hi.1)
lemma ia {n x y:ℕ}(d:ee n x)(e:ee n y):ee n (x|||y):=λ i hi=>by
 simp at hi;exact hi.elim (d i) (e i)
def fl (w:W)(j:ℕ):ℕ:=(w.c.testBit (5*j)).toNat
lemma m0 (w:W)(j:ℕ):fl w j≤ 1:=by unfold fl;cases w.c.testBit (5*j)<;>simp
def cnt (v:List W)(j:ℕ):ℕ:=(v.map (λ w=>fl w j)).sum
lemma i0 (w:W)(v:Y W)(j:ℕ):cnt (w :: v) j=fl w j+cnt v j:=by simp[cnt]
lemma j5 {v d:Y W}(h:v.Perm d)(j:ℕ):cnt v j=cnt d j:=(h.map _).sum_eq
structure WOk (P:List ℕ) (w:W):Prop where
 pa:ee P.length w.a
 pb:ee P.length w.b
 ec:w.c=w.a|||w.b
 ca:∀ j< P.length,w.a.testBit (5*j)=true->w.s&&&P.getD j 0=0
 cb:∀ j< P.length,w.b.testBit (5*j)=true->w.s&&&P.getD j 0=P.getD j 0
lemma WOk.pc {P:Y ℕ}{w:W}(h:WOk P w):ee P.length w.c:=by rw[h.ec];exact ia h.pa h.pb
lemma WOk.cst {P:Y ℕ}{w:W}(h:WOk P w){j:ℕ}(e:j< P.length)(d:w.c.testBit (5*j)=true) : m5 (P.getD j 0) w.s:=by rw[h.ec,D1,F1] at d;exact d.elim (λ h1=>A5 (h.ca j e h1)) (λ h1=>A4 (h.cb j e h1))
def Cl (P:List ℕ)(T k:ℕ)(b:ℕ->ℕ)(u:ℕ)(S:Finset ℕ):Prop:=∀ j< P.length,∀ q,q+b j< k -> ¬ SolB (P.getD j 0) (T&&&P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure SpOk (l:ℕ) (w:W):Prop where
 ep:w.p=Nat.land w.s l
 eq:w.q=Nat.land (Nat.shiftRight w.s NN) l
 es0:w.sp0=sp false l w.s
 esN:w.spN=Nat.xor w.q (Nat.land w.p w.q)
lemma rh (l s a b c r:ℕ):SpOk l (te l s a b c r):=by
 refine⟨rfl,rfl,?_,rfl⟩;apply A9;intro i;simp only[te,c5,nl,nx,rx,B6,A7,D0]
 cases l.testBit i
 · simp
 · simp only[C4,C3,b9,B3]
   cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma iu {l:ℕ}{w:W}(h:SpOk l w)(d:J):rq d w=sp d l w.s:=by
 cases d
 · exact h.es0
 · apply A9;intro i;have e:=congrArg (λ n=>n.testBit i) h.es0;have f:=congrArg (λ n=>n.testBit i) h.esN;have j:=congrArg (λ n=>n.testBit i) h.ep;have k:=congrArg (λ n=>n.testBit i) h.eq;change(w.sp0|||w.spN).testBit i=(sp true l w.s).testBit i;simp only[D1,e,f,j,k,c5,nl,nx,rx,B6,A7,D0]
   cases l.testBit i
   · simp
   · simp only[C4,C3,b9,B3,B4]
     cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
lemma uy {l m:ℕ}{w:W}(e:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true)(h:SpOk l w) : w.spN=sp false l (w.s^^^m):=by
 rw[h.esN,h.ep,h.eq];apply A9;intro i;simp only[nl,nx,rx,B6,A7,D0,c5]
 cases d:l.testBit i
 · simp
 · obtain⟨f,j⟩:=e i d;simp only[d,C3,C4,b9,B3,B6,f,j]
   cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
lemma kq {d:J}{l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : ∀ a b,fb d v a b=x7 d l v a b:=by
 induction v with
 | nil=>intro a b;rfl
 | cons w v ih =>intro a b;change fb d v (Nat.lor a (rq d w)) (Nat.lor b (Nat.land a (rq d w)))=x7 d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)));rw[iu (e w (by simp)),ih (λ u hu=>e u (by simp[hu]))]
lemma qc {d:J}{l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w):fk d l v=d7 d l v:=by unfold fk d7 kp;rw[kq e]
structure StOk (P:List ℕ) (T l k t z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:bw v S
 wok:∀ w∈v,WOk P w
 good:∀ w∈v,dq l w.s
 spok:∀ w∈v,SpOk l w
 bud:∃ b:ℕ->ℕ,(∀ j< P.length,b j≤ 15)∧Cl P T k b t S∧z=pk P.length (λ j=>16+b j - cnt v j)
structure Ctx (P:List ℕ) (l m g T:ℕ):Prop where
 lg:∀ i,l.testBit i=true->Lg NN m T i∧AA.testBit i=true
 hP:∀ j< P.length,P.getD j 0&&&m=P.getD j 0∧T&&&P.getD j 0≠0∧T&&&P.getD j 0≠P.getD j 0
 hg:g=pk P.length (λ_=>16)
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma y4 {k n t:ℕ}{v:Y W}{S:I ℕ}{b:ℕ->ℕ}(d:bw v S)(f:∀ w∈v,WOk P w)(u:Cl P T k b t S)(z:Min R m T n t S)(hk:n≤ k):∀ j< P.length,cnt v j≤ b j:=by
 intro j hj;obtain⟨p1,p2,p3⟩:=X.hP j hj;obtain⟨q,hq,hs⟩:=z.const p1 p2 p3;have h0:¬ q+b j< k:=λ h=>u j hj q h hs
 have:cnt v j≤ (S.filter (m5 (P.getD j 0))).card:=by
  have e:cnt v j=(v.filter (λ w=>w.c.testBit (5*j))).length:=by
   clear d f
   induction v with
   | nil=>rfl
   | cons w v ih =>
    rw[i0,ih,D4,fl]
    cases w.c.testBit (5*j)<;>simp;omega
  rw[e,<-G1 W.s,<-List.toFinset_card_of_nodup (d.1.sublist (F3.map _))];apply G4;intro x hx;simp only[G0,D3,C6] at hx;obtain⟨w,⟨h1,h2⟩,rfl⟩:=hx;rw[Finset.mem_filter];exact⟨d.mem.2 ⟨w,h1,rfl⟩,(f w h1).cst hj h2⟩
 omega
lemma sz {k f t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S)(n:Min R m T f t S)(h:f≤ k) : Nat.beq (Nat.land z g) g=true:=by
 obtain⟨b,hb,hc,hz⟩:=e.bud;have d:=y4 X e.rep e.wok hc n h;rw[nl,hz,X.hg,kh];· simp
 intro j hj;have:=hb j hj;have:=d j hj;omega
lemma f5 {f:ℕ->Y W->J}{z t k e:ℕ}{r:Y W}{S:I ℕ}{j:(Y W->J)->J}(d:∀ h,j h=h r)(v:StOk P T l k t z r S)(u:Min R m T e t S)(n:e≤ k)(h:c6 f g j z=false):f z r=false:=by simp only[c6,bR,ap,sz X v u n,cond_true,d] at h;exact h
end sound
lemma yb (x y:ℕ)(v:Y W):∀ h,rm x y v h=h (v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s y))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h
  change(@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (rm x y v (λ r=>h (w :: r)))
   (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x):J)=_
  rw[bR,bR,ih,ih,D4]
  cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>simp
lemma bq (x:ℕ)(v:Y W):∀ h,db x v h=h (v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s x))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h;change(@Bool.rec (λ_=>J) (db x v (λ r=>h (w :: r))) (db x v h) (Nat.beq w.s x):J)=_;rw[bR,ih,ih,D4]
  cases Nat.beq w.s x<;>simp
lemma ak (o:W)(v:Y W)(d:∀ w∈v,w.s≠o.s):∃ r:Y W,r.Perm (o :: v)∧∀ h,fh o v h=h r:=by
 induction v with
 | nil=>exact⟨[o],List.Perm.refl _,λ h=>rfl⟩
 | cons w v ih =>
  obtain⟨r,hp,hr⟩:=ih λ w' hw'=>d w' (by simp[hw'])
  have e:∀ h,fh o (w :: v) h=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else fh o v (λ r=>h (w :: r)):=by
   intro h
   change(@Bool.rec (λ_=>J) (fh o v (λ r=>h (w :: r)))
    (@Bool.rec (λ_=>J) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s):J)=_
   rw[bR,bR]
  cases hb:Nat.ble w.s o.s with
  | true =>refine⟨o :: w :: v,List.Perm.refl _,λ h=>?_⟩;have:Nat.beq o.s w.s=false:=E0.2 λ h=>d w (by simp) (B2 h).symm;rw[e,hb,this];rfl
  | false =>refine⟨w :: r,(List.Perm.cons w hp).trans (List.Perm.swap _ _ _),λ h=>?_⟩;rw[e,hb,hr];rfl
lemma e7 {v:Y W}(j:(v.map W.s).Nodup){a:W}(d:a∈v) : (a :: v.filter (λ w=>!Nat.beq w.s a.s)).Perm v:=by
 induction v with
 | nil=>simp at d
 | cons w v ih =>
  simp only[B8,D7,D3,not_exists,not_and] at j;have f:∀ x y:ℕ,x≠y->Nat.beq x y=false:=λ x y h=>E0.2 λ h'=>h (B2 h');simp only[A2] at d
  rcases d with rfl|d
  · have:v.filter (λ w=>!Nat.beq w.s a.s)=v:=by
     rw[List.filter_eq_self];intro w' hw';rw[f _ _ (j.1 w' hw')];rfl
    rw[D4,this];simp
  · rw[D4,f w.s a.s (λ e=>j.1 a d e.symm)];simp only[D2,if_true];exact(List.Perm.swap _ _ _).trans ((ih j.2 d).cons w)
lemma vn {v:Y W}{x y:ℕ}:v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s y)) = (v.filter (λ w=>!Nat.beq w.s x)).filter (λ w=>!Nat.beq w.s y):=by rw[List.filter_filter];congr 1;funext w;cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>rfl
lemma dg {v:Y W}{x:ℕ}:v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s x))=v.filter (λ w=>!Nat.beq w.s x):=by congr 1;funext w;cases Nat.beq w.s x<;>rfl
inductive Shape (o a c:W) (v:List W):Bool->Bool->List W->Prop
 | ff {r}:(a :: c :: r).Perm (o :: v)->Shape o a c v false false r
 | tf {r}:(c :: r).Perm (o :: v)->Shape o a c v true false r
 | ft {r}:(a :: r).Perm (o :: v)->Shape o a c v false true r
 | tt {r}:r.Perm (o :: v)->Shape o a c v true true r
lemma Shape.cnt {o a c:W}{v r:Y W}{ka d:J}(h:Shape o a c v ka d r)(j:ℕ) : cnt r j+(bif ka then 0 else fl a j)+(bif d then 0 else fl c j)=fl o j+cnt v j:=by
 cases h with
 | ff h=>have:=j5 h j;simp only[i0] at this;simp;omega
 | tf h=>have:=j5 h j;simp only[i0] at this;simp;omega
 | ft h=>have:=j5 h j;simp only[i0] at this;simp;omega
 | tt h=>have:=j5 h j;simp only[i0] at this;simp;omega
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
lemma Shape.rep {o a c:W}{v r:Y W}{ka kc:J}(h:Shape o a c v ka kc r){S S':I ℕ}(hr:bw v S)(ha:a∈v)(hc:c∈v)(h0:a.s≠c.s)(ho:o.s∉S)(n:∀ x,x∈S' ↔ x=o.s∨(x∈S∧(x=a.s->ka=true)∧(x=c.s->kc=true))):bw r S':=by
 have d:((o :: v).map W.s).Nodup:=by simp only[B8,D7];refine⟨λ hm=>ho ?_,hr.1⟩;rw[<-hr.2];simpa using hm
 have f:∀ x,x∈v.map W.s ↔ x∈S:=λ x=>by rw[<-hr.2];simp
 have hm:∀ x,x∈(o :: v).map W.s ↔ x=o.s∨x∈S:=λ x=>by simp only[B8,A2,f]
 have u:=(f a.s).1 (C0 ha);have z:=(f c.s).1 (C0 hc);have j:a.s≠o.s:=λ e=>ho (e ▸ u);have k:c.s≠o.s:=λ e=>ho (e ▸ z)
 cases h with
 | ff h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[B8,D7,A2,not_or] at hn;refine⟨hn.2.2,J6 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[B8,A2] at hx;rw[G0,n];constructor
  · intro h1;have n1:x≠a.s:=λ e=>hn.1.2 (e ▸ h1);have n2:x≠c.s:=λ e=>hn.2.1 (e ▸ h1)
    rcases hx.1 (A4 (A4 h1)) with e|e
    · exact A5 e
    · exact A4 ⟨e,λ e=>absurd e n1,λ e=>absurd e n2⟩
  · rintro (e|⟨e,f1,f2⟩)
    · rcases hx.2 (A5 e) with e'|e'|e'
      · exact absurd (e'.symm.trans e) j
      · exact absurd (e'.symm.trans e) k
      · exact e'
    · rcases hx.2 (A4 e) with e'|e'|e'
      · exact absurd (f1 e') (by simp)
      · exact absurd (f2 e') (by simp)
      · exact e'
 | tf h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[B8,D7] at hn;refine⟨hn.2,J6 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[B8,A2] at hx;rw[G0,n];constructor
  · intro h1;have n2:x≠c.s:=λ e=>hn.1 (e ▸ h1)
    rcases hx.1 (A4 h1) with e|e
    · exact A5 e
    · exact A4 ⟨e,λ_=>rfl,λ e=>absurd e n2⟩
  · rintro (e|⟨e,f1,f2⟩)
    · exact(hx.2 (A5 e)).resolve_left λ e'=>k (e'.symm.trans e)
    · exact(hx.2 (A4 e)).resolve_left λ e'=>by simpa using f2 e'
 | ft h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[B8,D7] at hn;refine⟨hn.2,J6 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[B8,A2] at hx;rw[G0,n];constructor
  · intro h1;have n2:x≠a.s:=λ e=>hn.1 (e ▸ h1)
    rcases hx.1 (A4 h1) with e|e
    · exact A5 e
    · exact A4 ⟨e,λ e=>absurd e n2,λ_=>rfl⟩
  · rintro (e|⟨e,f1,f2⟩)
    · exact(hx.2 (A5 e)).resolve_left λ e'=>j (e'.symm.trans e)
    · exact(hx.2 (A4 e)).resolve_left λ e'=>by simpa using f1 e'
 | tt h =>have hn:=(h.map W.s).nodup_iff.2 d;refine⟨hn,J6 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;rw[G0,n,hx];simp
lemma gi {o a c:W}{v r:Y W}(z:∀ w∈v,w.s≠o.s)(e:r.Perm (o :: v))(hv:(v.map W.s).Nodup)(n:a∈v)(u:c∈v)(k:a.s≠c.s) : Shape o a c v false false (r.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s c.s))) ∧ Shape o a c v true false (r.filter (λ w=>!(Nat.beq w.s c.s||Nat.beq w.s c.s))) ∧ Shape o a c v false true (r.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s)))∧Shape o a c v true true r:=by
 have d:(r.map W.s).Nodup:=by refine(e.map W.s).nodup_iff.2 ?_;simp only[B8,D7,D3,not_exists,not_and];exact⟨λ w hw=>z w hw,hv⟩
 have f:a∈r:=e.symm.subset (by simp[n]);have j:c∈r:=e.symm.subset (by simp[u]);refine⟨.ff ?_,.tf ?_,.ft ?_,.tt e⟩
 · rw[vn];have h1:=e7 d f
   have h2:c∈r.filter (λ w=>!Nat.beq w.s a.s):=by rw[C6];refine⟨j,?_⟩;rw[E0.2 λ h=>k (B2 h).symm];rfl
   exact((e7 (d.sublist (F3.map _)) h2).cons a).trans (h1.trans e)
 · rw[dg];exact(e7 d j).trans e
 · rw[dg];exact(e7 d f).trans e
lemma my {v:Y W}{a c:W}(f:a∈v)(k:c∈v)(e:(v.map W.s).Nodup)(d:a.s≠c.s)(j:ℕ) : fl a j+fl c j≤ cnt v j:=by
 have h1:=j5 (e7 e f) j
 have h2:c∈v.filter (λ w=>!Nat.beq w.s a.s):=by rw[C6];refine⟨k,?_⟩;rw[E0.2 λ h=>d (B2 h).symm];rfl
 have h3:=j5 (e7 (e.sublist (F3.map _)) h2) j;simp only[i0] at h1 h3;omega
lemma mx {v:Y W}{a:W}(d:a∈v)(e:(v.map W.s).Nodup)(j:ℕ):fl a j≤ cnt v j:=by have h1:=j5 (e7 e d) j;simp only[i0] at h1;omega
def ic (nr:ℕ)(d:Bool)(a c:W):W := bif d then (λ p q=>(λ pq=>⟨a.s|||c.s,a.a&&&c.a,a.b|||c.b,(a.a&&&c.a)|||(a.b|||c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq⟩) (Nat.land p q)) (Nat.lor a.p c.p) (Nat.lor a.q c.q) else (λ p q=>(λ pq=>⟨a.s&&&c.s,a.a|||c.a,a.b&&&c.b,(a.a|||c.a)|||(a.b&&&c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq⟩) (Nat.land p q)) (Nat.land a.p c.p) (Nat.land a.q c.q)
def d6 (d:Bool)(a c:W):W:=ic 0 d a c
lemma ej (e:ℕ)(d:J)(a c:W):(ic e d a c).s=op d a.s c.s:=by cases d<;>rfl
lemma tv {l:ℕ}{a c:W}(d:J)(f:SpOk l a)(h:SpOk l c):SpOk l (d6 d a c):=by
 have ep:(d6 d a c).p=Nat.land (d6 d a c).s l:=by cases d<;>(apply A9;intro i;simp only[d6,ic,B3,B4,nl,no,A7,D1,f.ep,h.ep];cases a.s.testBit i<;>cases c.s.testBit i<;>cases l.testBit i<;>rfl)
 have eq:(d6 d a c).q=Nat.land (Nat.shiftRight (d6 d a c).s NN) l:=by cases d<;>(apply A9;intro i;simp only[d6,ic,B3,B4,nl,no,rx,A7,D1,D0,f.eq,h.eq];cases a.s.testBit (NN+i)<;>cases c.s.testBit (NN+i)<;>cases l.testBit i<;>rfl)
 refine⟨ep,eq,?_,by cases d<;>rfl⟩
 have e:(d6 d a c).sp0=Nat.xor (d6 d a c).p (Nat.land (d6 d a c).p (d6 d a c).q):=by cases d<;>rfl
 rw[e,ep,eq];apply A9;intro i;simp only[nl,nx,rx,c5,B6,A7,D0]
 cases l.testBit i
 · simp
 · simp only[C4,C3,b9,B3]
   cases (d6 d a c).s.testBit i<;>cases (d6 d a c).s.testBit (NN+i)<;>rfl
lemma n7 (d:J)(a c:W):(d6 d a c).s=op d a.s c.s:=ej 0 d a c
lemma wf {P:Y ℕ}{a c:W}(k:ℕ)(d:J)(e:WOk P a)(f:WOk P c):WOk P (ic k d a c):=by
 cases d
 · refine⟨ia e.pa f.pa,eg e.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   · have h:(a.a|||c.a).testBit (5*j)=true:=h;rw[D1,F1] at h;rw[ej k,x9]
     rcases h with h|h
     · rw[e.ca j hj h];simp[op]
     · rw[f.ca j hj h];simp[op]
   · have h:(a.b&&&c.b).testBit (5*j)=true:=h;rw[A7,A8] at h;rw[ej k,x9,e.cb j hj h.1,f.cb j hj h.2,dj]
 · refine⟨eg e.pa,ia e.pb f.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   · have h:(a.a&&&c.a).testBit (5*j)=true:=h;rw[A7,A8] at h;rw[ej k,x9,e.ca j hj h.1,f.ca j hj h.2,dj]
   · have h:(a.b|||c.b).testBit (5*j)=true:=h;rw[D1,F1] at h;rw[ej k,x9]
     rcases h with h|h
     · rw[e.cb j hj h];apply A9;intro i;simp[op]
     · rw[f.cb j hj h];apply A9;intro i;simp[op]
lemma aa1 {P:Y ℕ}{a c:W}(d:J)(e:WOk P a)(f:WOk P c):WOk P (d6 d a c):=wf 0 d e f
lemma wg {l x y:ℕ}(d:J)(e:dq l x)(f:dq l y):dq l (op d x y):=by
 refine⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
 · rw[b8,b8,e.1 i j h h1 h2,f.1 i j h h1 h2]
 · rw[b8,b8,e.2 i j h h1 h2,f.2 i j h h1 h2]
lemma zp {P:Y ℕ}{a c:W}(d:WOk P a):a.c&&&c.c=pk P.length (λ j=>fl a j*fl c j):=by rw[ya (eg (y:=c.c) d.pc)];refine i5 λ j _=>?_;rw[A7];unfold fl;cases a.c.testBit (5*j)<;>cases c.c.testBit (5*j)<;>rfl
lemma cd {P:Y ℕ}{a:W}(d:WOk P a):a.c=pk P.length (fl a):=ya d.pc
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma x8 {k k' t z:ℕ}{v r:Y W}{S S':I ℕ}{f:J}{a c:W}{ka kc:J}(n:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hb:Bi R f a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(a2:ka=decide (a.s∈S'))(a3:kc=decide (c.s∈S'))(h1:Shape (d6 f a c) a c v ka kc r) : StOk P T l k t (z+(a.c&&&c.c) - (d6 f a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧ (∀ da dc:J,(da=false->ka=true)->(dc=false->kc=true) -> Nat.beq (Nat.land (z+(a.c&&&c.c) - (d6 f a c).c - (bif da then 0 else a.c) - (bif dc then 0 else c.c)) g) g=true):=by
 obtain⟨b,h0,h8,hz⟩:=n.bud;have a4:=y4 X n.rep n.wok h8 hm (by omega);have h7:a.s≠c.s:=hb.1;have b2:=hb.fresh hl hm.2;have a1:(d6 f a c).s∉S:=by rw[n7];exact λ h=>b2 (b6 _ _ (by simpa using h))
 have wa:=n.wok a ha;have wc:=n.wok c hc;have wo:=aa1 f wa wc
 have h5:bw r S':=by
  refine h1.rep n.rep ha hc h7 a1 λ x=>?_;obtain⟨_,U,e1,e2,_⟩:=hb;rw[n7] at a1⊢
  rw[e2,A6];constructor
  · rintro (h|h)
    · exact A5 h
    · refine A4 ⟨by rw[e1];simp[h],?_,?_⟩
      · rintro rfl;rw[a2,e2];simp[h]
      · rintro rfl;rw[a3,e2];simp[h]
  · rintro (h|⟨h,f1,f2⟩)
    · exact A5 h
    · rw[e1] at h;simp only[A6] at h
      rcases h with h|h|h
      · have:=f1 h;rw[a2,F9,e2,A6] at this;rw[h];exact this
      · have:=f2 h;rw[a3,F9,e2,A6] at this;rw[h];exact this
      · exact A4 h
 have h6:∀ w∈r,WOk P w:=λ w hw=>(h1.mem hw).elim (λ e=>e ▸ wo) (n.wok w)
 have h9:∀ w∈r,dq l w.s:=λ w hw=>by
  rcases h1.mem hw with rfl|h
  · rw[n7];exact wg _ (n.good a ha) (n.good c hc)
  · exact n.good w h
 let b':ℕ->ℕ:=λ j=>b j - max (fl a j) (fl c j)
 have h3:Cl P T k b' t S':=by
  intro j hj q hq hsol;have c0:=a4 j hj;have h2:=my ha hc n.rep.1 h7 j;simp only[b'] at hq
  by_cases d:a.c.testBit (5*j)=true∨c.c.testBit (5*j)=true
  · refine h8 j hj q ?_ (hb.kill (d.imp (wa.cst hj) (wc.cst hj)) hsol)
    have:1≤ max (fl a j) (fl c j):=by rcases d with h|h<;>simp[fl,h]
    have:=m0 a j;have:=m0 c j;omega
  · push Not at d;refine h8 j hj (q+1) ?_ (hb.im hsol);have e1:fl a j=0:=by simp[fl,d.1]
    have e2:fl c j=0:=by simp[fl,d.2]
    rw[e1,e2] at hq;simp at hq;omega
 have b0:=hb.min hl hm.2;have h4:=y4 X h5 h6 h3 b0 hk
 have u:∀ j< P.length,1≤ 16+b j - cnt v j+fl a j*fl c j∧fl (d6 f a c) j≤ 1 ∧
   16≤ 16+b j - cnt v j+fl a j*fl c j - fl (d6 f a c) j∧16+b j - cnt v j+fl a j*fl c j - fl (d6 f a c) j< 32 ∧
   16+b j - cnt v j+fl a j*fl c j - fl (d6 f a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0)=16+b' j - cnt r j:=by
  intro j hj;have q1:=a4 j hj;have q2:=h4 j hj;have q3:=my ha hc n.rep.1 h7 j;have q4:=h0 j hj;have q5:=h1.cnt j;have q6:=m0 a j;have q7:=m0 c j;have q8:=m0 (d6 f a c) j;simp only[b'] at q2⊢
  generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (d6 f a c) j=fo at *
  interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5⊢<;>omega
 have e1:z+(a.c&&&c.c) - (d6 f a c).c=pk P.length (λ j=>16+b j - cnt v j+fl a j*fl c j - fl (d6 f a c) j):=by rw[hz,zp wa,cd wo,mj,t8];intro j hj;have:=u j hj;omega
 have q0:∀ w∈r,SpOk l w:=λ w hw=>by
  rcases h1.mem hw with rfl|hw;exact tv f (n.spok a ha) (n.spok c hc);exact n.spok w hw
 refine⟨⟨h5,h6,h9,q0,b',λ j hj=>?_,h3,?_⟩,?_⟩
 · have:=h0 j hj;simp only[b'];omega
 · rw[e1]
   have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):=by
    cases ka
    · simp[pk]
    · exact cd wa
   have ec:(bif kc then c.c else 0)=pk P.length (λ j=>bif kc then fl c j else 0):=by
    cases kc
    · simp[pk]
    · exact cd wc
   have b1:∀ j,(bif ka then fl a j else 0)≤ 1:=λ j=>by cases ka<;>simp[m0]
   have b3:∀ j,(bif kc then fl c j else 0)≤ 1:=λ j=>by cases kc<;>simp[m0]
   rw[ea,ec,t8,t8]
   · exact i5 λ j hj=>(u j hj).2.2.2.2
   · intro j hj;have:=u j hj;have:=b1 j;have:=b3 j;omega
   · intro j hj;have:=u j hj;have:=b1 j;omega
 · intro da dc hda hdc;have e2:(bif da then 0 else a.c)=pk P.length (λ j=>bif da then 0 else fl a j):=by cases da with|false=>exact cd wa|true=>simp[pk]
   have e3:(bif dc then 0 else c.c)=pk P.length (λ j=>bif dc then 0 else fl c j):=by cases dc with|false=>exact cd wc|true=>simp[pk]
   rw[e1,e2,e3,t8,t8,nl,X.hg,kh];· simp
   · intro j hj;have q2:=h4 j hj;have q4:=h0 j hj;have q6:=m0 a j;have q7:=m0 c j;have hn:=u j hj;simp only[b'] at q2 hn
     cases da<;>cases dc<;>cases ka<;>cases kc<;>simp at hda hdc hn⊢<;>omega
   · intro j hj;have:=u j hj;have:=m0 a j;have:=m0 c j;cases da<;>cases dc<;>simp<;>omega
   · intro j hj;have:=u j hj;have:=m0 a j;cases da<;>simp<;>omega
lemma df {k' t:ℕ}{v:Y W}{S S':I ℕ}{f:J}{a c:W}{i:ℕ}(hr:bw v S)(hb:Bi R f a.s c.s S S')(hl:Live R m T k' t S')(u:a∈v)(z:a.s∉S')(hu:(Nat.land (sp (pos' t) l a.s) (d7 (pos' t) l v)).testBit i=true) : bif f then c.s.testBit (NN+i)=false else c.s.testBit i=true:=by
 obtain⟨n,u1,u2⟩:=s8 hr u hu;obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i n;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;have j:c.s≠a.s:=hb.1.symm;have d:=hb.sub.2.2 hw;rw[A6] at d
 have hg:b9 NN (pos' t) (op f a.s c.s) i=true:=by
  rcases d with rfl|h
  · exact hs
  · have:=u2 w h (λ e=>z (e ▸ hw));rw[this] at hs;simp at hs
 have k:=u2 c.s hb.sub.2.1 j;revert hg k u1;unfold b9;simp only[b8]
 cases pos' t<;>cases f<;>cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>cases c.s.testBit i <;>
  cases c.s.testBit (NN+i)<;>simp
end sound
def bk (d:Bool)(l o:ℕ)(w:W):X:=⟨w,w.s,w.p,w.q,Nat.land (sp d l w.s) o⟩
lemma ri {d:J}{l o:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : mkX d l o v=v.map (bk d l o):=by
 induction v with
 | nil=>rfl
 | cons w t ih =>change ⟨w,w.s,w.p,w.q,Nat.land (rq d w) o⟩ :: mkX d l o t=bk d l o w :: t.map (bk d l o);rw[ih (λ u hu=>e u (by simp[hu])),iu (e w (by simp))];rfl
lemma th {d:J}{l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : mkX d l (fk d l v) v=v.map (bk d l (d7 d l v)):=by rw[qc e];exact ri e
lemma qk {l o:ℕ}{w:W}(e:SpOk l w)(f:Nat.beq (Nat.land w.sp0 o) 0=true) : Nat.add (Nat.land w.spN o) AA=ce true l o w:=by
 have d:Nat.land (sp false l w.s) o=0:=by rw[<-e.es0];exact B2 f
 unfold ce;dsimp only;rw[d,E8];dsimp only;unfold jm;congr 1;rw[<-iu e true];apply A9;intro i;have b0:=congrArg (λ n=>n.testBit i) d;rw[<-e.es0] at b0;simp only[rq,nl,no,A7,D1,J0] at b0⊢
 cases h:w.sp0.testBit i<;>cases j:w.spN.testBit i<;>cases ho:o.testBit i<;>simp_all
lemma cf {d:J}{l o:ℕ}{v:Y W}(f:∀ w∈v,SpOk l w) : j8 d o v=(v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0))).map (λ w=>ce d l o w):=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  have hw:=f w (by simp);have e:=ih (λ u hu=>f u (by simp[hu]))
  change @Bool.rec (λ_=>Y Nat) (Nat.add (Nat.land w.sp0 o) AA :: j8 d o v)
   (@Bool.rec (λ_=>Y Nat) (j8 d o v)
    (@Bool.rec (λ_=>Y Nat) (Nat.add (Nat.land w.spN o) AA :: j8 d o v) (j8 d o v) (Nat.beq (Nat.land w.spN o) 0)) d)
   (Nat.beq (Nat.land w.sp0 o) 0)=_
  rw[e]
  cases h0:Nat.beq (Nat.land w.sp0 o) 0 with
  | false =>simp only[D4,h0,D2,Bool.true_or,B4,B8];congr 1;dsimp only;unfold ce;dsimp only;rw[<-hw.es0,h0];cases d<;>rfl
  | true =>
   cases d with
   | false=>simp only[D4,h0,K1,Bool.false_and,Bool.or_self,B3];rfl
   | true =>
    cases h1:Nat.beq (Nat.land w.spN o) 0 with
    | true=>simp only[D4,h0,h1,K1,Bool.and_false,Bool.or_self,B3];rfl
    | false =>simp only[D4,h0,h1,K1,D2,C3,Bool.false_or,B4,B8];congr 1;exact qk hw h0
lemma it {d:J}{l o:ℕ}{v:Y W}{m:Y ℕ}(k:∀ w∈v,SpOk l w)(h:v.Pairwise (λ a b=>l6 (jm d l o b) (jm d l o a)=false))(j:∀ f∈m,∀ w∈v,l6 f (jm d l o w)=false) : z7 d o v m=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[C2] at h;have hw:=k w (by simp);have e:∀ u∈v,SpOk l u:=λ u hu=>k u (by simp[hu])
  change @Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J) (z7 d o v (Nat.add (Nat.land (rq d w) o) AA :: m)) true (n8 (Nat.add (Nat.land (rq d w) o) AA) m))
   (z7 d o v m) (Nat.beq (Nat.land (rq d w) o) 0)=false
  cases hu:Nat.beq (Nat.land (rq d w) o) 0 with
  | true=>exact ih e h.2 (λ f hf u hu'=>j f hf u (by simp[hu']))
  | false =>
   have ef:Nat.add (Nat.land (rq d w) o) AA=jm d l o w:=by rw[iu hw];rfl
   rw[ef,y9 (λ f hf=>by rw[l7];exact j f hf w (by simp))]
   exact ih e h.2 (λ f hf u hu'=>by
    simp only[A2] at hf
    rcases hf with rfl|hf
    · rw[l7];exact h.1 u hu'
    · exact j f hf u (by simp[hu']))
lemma dz {f:ℕ}{m:Y ℕ}(h:n8 f m=true):∃ e∈m,l6 f e=true:=by
 induction m with
 | nil=>simp[n8] at h
 | cons e m ih =>
  change(@Bool.rec (λ_=>J) (n8 f m) true (l6 f e):J)=true at h
  cases h1:l6 f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
lemma gz {d:Y ℕ}(h:z4 d=false):d≠[]:=by cases d<;>simp[z4] at h⊢
lemma u8 {d:Y ℕ}(h:g6 d=false):2≤ d.length:=by rcases d with _|⟨_,_|_⟩<;>simp[g6,z4] at h⊢
lemma gq (x y:Y ℕ):ms x y=x++y:=by induction x with|nil=>rfl|cons a r ih=>change a :: ms r y=a :: (r++y);rw[ih]
def dp (F0:W->ℕ)(col:ℕ->ℕ)(c:Cm)(A B:List W):Prop := c.a=A.map F0∧c.b=B.map F0 ∧ (∃ κ:ℕ,κ≤ 1∧(∀ u∈A,col u.s=κ)∧(∀ u∈B,col u.s=1 - κ)) ∧ (B=[]->A.length=1) ∧ (B≠[]->(∀ u∈A,∃ v∈B,l6 (F0 u) (F0 v)=true)∧(∀ v∈B,∃ u∈A,l6 (F0 u) (F0 v)=true))
def dn (F0:W->ℕ)(r:List W)(col:ℕ->ℕ)(cs:List Cm):Prop := ∃ ws:List (List W × List W), List.Forall₂ (λ c p=>dp F0 col c p.1 p.2) cs ws ∧ (ws.flatMap (λ p=>p.1++p.2)).Nodup ∧ (∀ w∈ws.flatMap (λ p=>p.1++p.2),w∈r)
lemma jt {F0:W->ℕ}{r:Y W}{col:ℕ->ℕ}{w:W}(c0:col w.s≤ 1)(a3:∀ w'∈r,l6 (F0 w) (F0 w')=true->col w.s≠col w'.s) : ∀ (cs:Y Cm) (S O:Y ℕ) (Q:Y Cm) (A0 B0:Y W) (wsC wsQ:Y (Y W × Y W)), List.Forall₂ (λ c p=>dp F0 col c p.1 p.2) cs wsC -> List.Forall₂ (λ c p=>dp F0 col c p.1 p.2) Q wsQ -> S=A0.map F0->O=B0.map F0 -> (∀ u∈A0,col u.s=col w.s)->(∀ u∈B0,col u.s=1 - col w.s) -> w∈A0->(B0=[]->A0=[w]) -> (B0≠[]->(∀ u∈A0,∃ v∈B0,l6 (F0 u) (F0 v)=true)∧(∀ v∈B0,∃ u∈A0,l6 (F0 u) (F0 v)=true)) -> (A0++B0++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup -> (∀ u∈A0++B0,u∈w :: r) -> (∀ u∈wsC.flatMap (λ p=>p.1++p.2),u∈r) -> (∀ u∈wsQ.flatMap (λ p=>p.1++p.2),u∈r) -> ∃ cs',dn F0 (w :: r) col cs'∧∀ k,z5 k (F0 w) cs S O Q=k cs':=by
 classical
 intro cs;induction cs with
 | nil =>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW
  refine⟨⟨S,O⟩ :: Q,⟨(A0,B0) :: wsQ,List.Forall₂.cons ⟨hS,hO,⟨col w.s,c0,hAc,hBc⟩,λ h=>by rw[hB0eq h];rfl,hAB⟩ hqW,?_,?_⟩,λ k=>rfl⟩
  · simpa[D5,J3] using hnd
  · intro u hu;simp only[D5,C7] at hu
    rcases hu with (h|h)|h
    · exact hABr u (by simp[h])
    · exact hABr u (by simp[h])
    · exact D8 _ (hQr u h)
 | cons c cs ih =>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW with
  | cons hc0 hcsW =>
   rename_i p0 wsC
   rcases p0 with ⟨Ca,Cb⟩
   obtain⟨q4,q5,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩:=hc0;have h4:∀ u∈Ca,u∈r:=λ u hu=>hCr u (by simp[D5,hu]);have n:∀ u∈Cb,u∈r:=λ u hu=>hCr u (by simp[D5,hu])
   have q3:n8 (F0 w) c.a=true->∃ (k1:ℕ),∃ u0∈Ca,l6 (F0 w) (F0 u0)=true:=by intro h;rw[q4] at h;obtain⟨e,he,q0⟩:=dz h;obtain⟨u0,f,rfl⟩:=D3.1 he;exact⟨col u0.s,u0,f,q0⟩
   have h3:n8 (F0 w) c.b=true->∃ (k2:ℕ),∃ u0∈Cb,l6 (F0 w) (F0 u0)=true:=by intro h;rw[q5] at h;obtain⟨e,he,q0⟩:=dz h;obtain⟨u0,f,rfl⟩:=D3.1 he;exact⟨col u0.s,u0,f,q0⟩
   have h0:∀ k,z5 k (F0 w) (c :: cs) S O Q =
     @Bool.rec (λ_=>Nat)
      (@Bool.rec (λ_=>Nat) (z5 k (F0 w) cs S O (c :: Q)) (z5 k (F0 w) cs (ms c.a S) (ms c.b O) Q) (n8 (F0 w) c.b))
      (@Bool.rec (λ_=>Nat) (z5 k (F0 w) cs (ms c.b S) (ms c.a O) Q) 0 (n8 (F0 w) c.b)) (n8 (F0 w) c.a):=λ_=>rfl
   set d:=wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2);have q1:(A0++B0++Ca++Cb++d).Nodup:=by simpa[d,D5,J3] using hnd
   cases h1:n8 (F0 w) c.a with
   | true =>
    obtain⟨k1,u0,f,j⟩:=q3 h1;have hκne:col w.s≠κ:=by have:=a3 u0 (h4 u0 f) j;rwa[hκa u0 f] at this
    cases h2:n8 (F0 w) c.b with
    | true =>obtain⟨k2,u1,b1,b2⟩:=h3 h2;have:=a3 u1 (n u1 b1) b2;rw[hκb u1 b1] at this;omega
    | false =>
     have q6:(A0++B0++Ca++Cb++d).Perm ((Cb++A0)++(Ca++B0)++d):=by
      have p1:(A0++B0++Ca++Cb).Perm ((Cb++A0)++(Ca++B0)):=by rw[K6];intro x;simp[List.count_append];omega
      exact p1.append_right d
     have z:((Cb++A0)++(Ca++B0)++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q6.nodup_iff.1 q1;simpa[d,J3] using this
     obtain⟨cs',q2,h9⟩:=ih (ms c.b S) (ms c.a O) Q (Cb++A0) (Ca++B0) wsC wsQ hcsW hqW
      (by rw[gq,q5,hS,J7]) (by rw[gq,q4,hO,J7])
      (λ u hu=>by simp only[C7] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only[C7] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hBc u hu)
      (by simp[hwA])
      (λ hnil=>absurd (F5 B0 f) (by rw[hnil];simp))
      (λ_=>⟨λ u hu=>by
        simp only[C7] at hu
        rcases hu with hu|hu
        · obtain⟨v,hv,h6⟩:=(hCab (J8 hu)).2 u hu;exact⟨v,by simp[hv],by rwa[l7]⟩
        · by_cases h7:B0=[]
          · have a2:u=w:=by rw[hB0eq h7] at hu;simpa using hu
            exact⟨u0,by simp[f],a2 ▸ j⟩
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
              exact⟨w,by simp[hwA],by rw[b3,<-b0];exact j⟩
            · simp at a1
          · obtain⟨u,hu,h5⟩:=(hCab a4).1 v hv;exact⟨u,by simp[hu],by rwa[l7]⟩
        · obtain⟨u,hu,h5⟩:=(hAB (J8 hv)).2 v hv
          exact⟨u,by simp[hu],h5⟩⟩)
      z
      (λ u hu=>by simp only[C7] at hu;rcases hu with (h|h)|(h|h);exact D8 _ (n u h);exact hABr u (by simp[h]);exact D8 _ (h4 u h);exact hABr u (by simp[h]))
      (λ u hu=>hCr u (by simp[D5,hu])) hQr
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
   | false =>
    cases h2:n8 (F0 w) c.b with
    | true =>
     obtain⟨k2,u0,f,j⟩:=h3 h2;have h8:Cb≠[]:=J8 f;have hκeq:col w.s=κ:=by have:=a3 u0 (n u0 f) j;rw[hκb u0 f] at this;omega
     have q7:(A0++B0++Ca++Cb++d).Perm ((Ca++A0)++(Cb++B0)++d):=by
      have p2:(A0++B0++Ca++Cb).Perm ((Ca++A0)++(Cb++B0)):=by rw[K6];intro x;simp[List.count_append];omega
      exact p2.append_right d
     have z:((Ca++A0)++(Cb++B0)++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q7.nodup_iff.1 q1;simpa[d,J3] using this
     obtain⟨cs',q2,h9⟩:=ih (ms c.a S) (ms c.b O) Q (Ca++A0) (Cb++B0) wsC wsQ hcsW hqW
      (by rw[gq,q4,hS,J7]) (by rw[gq,q5,hO,J7])
      (λ u hu=>by simp only[C7] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only[C7] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hBc u hu)
      (by simp[hwA])
      (λ hnil=>absurd (F5 B0 f) (by rw[hnil];simp))
      (λ_=>⟨λ u hu=>by
        simp only[C7] at hu
        rcases hu with hu|hu
        · obtain⟨v,hv,h6⟩:=(hCab h8).1 u hu;exact⟨v,by simp[hv],h6⟩
        · by_cases h7:B0=[]
          · have a2:u=w:=by rw[hB0eq h7] at hu;simpa using hu
            exact⟨u0,by simp[f],a2 ▸ j⟩
          · obtain⟨v,hv,h6⟩:=(hAB h7).1 u hu;exact⟨v,by simp[hv],h6⟩,
       λ v hv=>by
        simp only[C7] at hv
        rcases hv with hv|hv
        · obtain⟨u,hu,h5⟩:=(hCab h8).2 v hv;exact⟨u,by simp[hu],h5⟩
        · obtain⟨u,hu,h5⟩:=(hAB (J8 hv)).2 v hv;exact⟨u,by simp[hu],h5⟩⟩)
      z
      (λ u hu=>by simp only[C7] at hu;rcases hu with (h|h)|(h|h);exact D8 _ (h4 u h);exact hABr u (by simp[h]);exact D8 _ (n u h);exact hABr u (by simp[h]))
      (λ u hu=>hCr u (by simp[D5,hu])) hQr
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
    | false =>
     have q8:(A0++B0++Ca++Cb++d).Perm (A0++B0++wsC.flatMap (λ p=>p.1++p.2)++(Ca++Cb)++wsQ.flatMap (λ p=>p.1++p.2)):=by rw[K6];intro x;simp[d,List.count_append];omega
     have z:(A0++B0++wsC.flatMap (λ p=>p.1++p.2)++((Ca,Cb) :: wsQ).flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q8.nodup_iff.1 q1;simpa[D5,J3] using this
     obtain⟨cs',q2,h9⟩:=ih S O (c :: Q) A0 B0 wsC ((Ca,Cb) :: wsQ) hcsW
      (List.Forall₂.cons ⟨q4,q5,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩ hqW)
      hS hO hAc hBc hwA hB0eq hAB z hABr
      (λ u hu=>hCr u (by simp[D5,hu]))
      (λ u hu=>by simp only[D5,C7] at hu;rcases hu with (h|h)|h;exact h4 u h;exact n u h;exact hQr u h)
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
lemma la {F0:W->ℕ}{col:ℕ->ℕ}:∀ (v r:Y W) (cs:Y Cm), (∀ w∈v,col w.s≤ 1)->dn F0 r col cs -> (v++r).Nodup -> (∀ w∈v,∀ w'∈r,l6 (F0 w) (F0 w')=true->col w.s≠col w'.s) -> v.Pairwise (λ a b=>l6 (F0 b) (F0 a)=true->col b.s≠col a.s) -> ∃ cs',dn F0 (v++r) col cs'∧jc (v.map F0) cs=(bif g9 cs' false then 1 else 2):=by
 intro v;induction v with
 | nil=>intro r cs _ hok _ _ _;exact⟨cs,hok,by simp only[List.map_nil,jc];cases g9 cs false<;>rfl⟩
 | cons w v ih =>
  intro r cs h1 hok hnd h3 h4;rw[C2] at h4;obtain⟨ws,q2,h0,j⟩:=hok
  have e:w∉v∧w∉r∧(v++r).Nodup:=by have k:=D7.1 hnd;exact⟨λ hv=>k.1 (F5 r hv),λ hr=>k.1 (G8 v hr),k.2⟩
  have d:w∉ws.flatMap (λ p:Y W × Y W=>p.1++p.2):=λ h=>e.2.1 (j w h)
  have z:([w]++[]++ws.flatMap (λ p:Y W × Y W=>p.1++p.2)++([]:Y (Y W × Y W)).flatMap (λ p:Y W × Y W=>p.1++p.2)).Nodup:=by simpa using D7.2 ⟨d,h0⟩
  obtain⟨q0,h8,h5⟩:=jt (F0:=F0) (r:=r) (col:=col) (w:=w) (h1 w (by simp)) (h3 w (by simp))
   cs [F0 w] [] [] [w] [] ws [] q2 List.Forall₂.nil rfl rfl
   (by simp) (by simp) (by simp) (λ_=>rfl) (by simp) z (by simp) j (by simp)
  have h7:(v++(w :: r)).Nodup:=(List.perm_middle (l₁:=v) (l₂:=r) (a:=w)).symm.nodup_iff.1 hnd
  obtain⟨q1,h9,h6⟩:=ih (w :: r) q0 (λ x hx=>h1 x (by simp[hx])) h8 h7
   (λ x hx w' hw'=>by
    simp only[A2] at hw';rcases hw' with rfl|hw'
    · exact h4.1 x hx
    · exact h3 x (by simp[hx]) w' hw') h4.2
  obtain⟨q3,h2,f,n⟩:=h9
  refine⟨q1,⟨q3,h2,f,λ u hu=>by
   have:=n u hu;simp only[C7,A2] at this⊢
   rcases this with h|rfl|h;exact A5 (A4 h);exact A5 (A5 rfl);exact A4 h⟩,?_⟩
  change z5 (jc (v.map F0)) (F0 w) cs [F0 w] [] []=_;rw[h5,h6]
lemma p6 {F0:W->ℕ}{col:ℕ->ℕ}{c:Cm}{A B:Y W}(j:dp F0 col c A B)(u:B≠[])(n:W)(d:n∉A++B) : ∃ p q:W,p∈A++B∧q∈A++B∧p≠q∧p≠n∧q≠n∧l6 (F0 p) (F0 q)=true:=by
 obtain⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=j;obtain⟨y,hy⟩:=List.exists_mem_of_ne_nil B u;obtain⟨x,hx,k⟩:=(hAB u).2 y hy;have f:x≠y:=λ e=>by have h1:=hκa x hx;have h2:=hκb y hy;rw[e] at h1;omega
 exact⟨x,y,by simp[hx],by simp[hy],f,λ e=>d (by simp[e ▸ hx]),λ e=>d (by simp[e ▸ hy]),k⟩
lemma de {F0:W->ℕ}{col:ℕ->ℕ}{c:Cm}{A B:Y W}(h3:dp F0 col c A B)(u:(A++B).Nodup)(z:2≤ A.length)(f:2≤ B.length)(k:W) : ∃ p q:W,p∈A++B∧q∈A++B∧p≠q∧p≠k∧q≠k∧l6 (F0 p) (F0 q)=true:=by
 obtain⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=h3;have j:B≠[]:=by intro e;rw[e] at f;simp at f
 have h0:A.Nodup:=(K0.1 u).1;have h1:B.Nodup:=(K0.1 u).2.1;have d:∀ x∈A,x∉B:=λ x hx hB=>(K0.1 u).2.2 x hx x hB rfl
 by_cases h2:k∈A
 · rcases A with _|⟨x1,_|⟨x2,At⟩⟩
   · simp at z
   · simp at z
   · have n:x1≠x2:=λ e=>(D7.1 h0).1 (by simp[e])
     obtain⟨x,hx,h4⟩:∃ x∈x1 :: x2 :: At,x≠k:=by by_cases h:x1=k;exact⟨x2,by simp,λ e=>n (h.trans e.symm)⟩;exact⟨x1,by simp,h⟩
     obtain⟨y,hy,v⟩:=(hAB j).1 x hx;exact⟨x,y,F5 _ hx,G8 _ hy,λ e=>d x hx (e ▸ hy),h4,λ e=>d k h2 (e ▸ hy),v⟩
 · rcases B with _|⟨y1,_|⟨y2,Bt⟩⟩
   · simp at f
   · simp at f
   · have n:y1≠y2:=λ e=>(D7.1 h1).1 (by simp[e])
     obtain⟨y,hy,h5⟩:∃ y∈y1 :: y2 :: Bt,y≠k:=by by_cases h:y1=k;exact⟨y2,by simp,λ e=>n (h.trans e.symm)⟩;exact⟨y1,by simp,h⟩
     obtain⟨x,hx,v⟩:=(hAB j).2 y hy;exact⟨x,y,F5 _ hx,G8 _ hy,λ e=>d x hx (e ▸ hy),λ e=>h2 (e ▸ hx),h5,v⟩
lemma dd {F0:W->ℕ}{r:Y W}{col:ℕ->ℕ} : ∀ (cs:Y Cm) (ws:Y (Y W × Y W)) (s:J) (wa:W), List.Forall₂ (λ c p=>dp F0 col c p.1 p.2) cs ws -> (ws.flatMap (λ p=>p.1++p.2)).Nodup -> (∀ w∈ws.flatMap (λ p=>p.1++p.2),w∈r) -> (s=true->∃ c0 A0 B0,dp F0 col c0 A0 B0∧B0≠[]∧(∀ u∈A0++B0,u∈r)∧(∀ u∈A0++B0,u∉ws.flatMap (λ p=>p.1++p.2))) -> g9 cs s=false -> ∃ p q:W,p∈r∧q∈r∧p≠q∧p≠wa∧q≠wa∧l6 (F0 p) (F0 q)=true:=by
 intro cs;induction cs with
 | nil=>intro _ s _ _ _ _ _ h;simp[g9] at h
 | cons c cs ih =>
  intro ws s wa hcw hnd hr hs hst
  cases hcw with
  | cons hc0 hcsW =>
   rename_i p ws
   rcases p with ⟨A,B⟩
   rw[D5] at hnd;have d:=K0.1 hnd;have f:∀ u∈A++B,u∈r:=λ u hu=>hr u (by rw[D5];exact F5 _ hu);have h5:∀ u∈ws.flatMap (λ p=>p.1++p.2),u∈r:=λ u hu=>hr u (by rw[D5];exact G8 _ hu)
   have j:∀ u∈A++B,u∉ws.flatMap (λ p=>p.1++p.2) :=λ u hu hmem=>d.2.2 u hu u hmem rfl
   change(@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (g9 cs true) (g6 c.b)) (g9 cs true) (g6 c.a))
     false s)
    (g9 cs s) (z4 c.b):J)=false at hst
   cases n:z4 c.b with
   | true =>
    rw[n] at hst
    exact ih ws s wa hcsW d.2.1 h5 (λ hs1=>by
     obtain⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs hs1
     exact⟨c0,A0,B0,h1,h2,h3,λ u hu hmem=>h4 u hu (by rw[D5];exact G8 _ hmem)⟩) hst
   | false =>
    have k:B≠[]:=by intro e;have:=gz n;rw[hc0.2.1,e] at this;exact this rfl
    rw[n] at hst
    cases s with
    | true =>
     obtain⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs rfl
     by_cases h6:wa∈A0++B0
     · have h9:wa∉A++B:=λ h=>h4 wa h6 (by rw[D5];exact F5 _ h);obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=p6 hc0 k wa h9;exact⟨p,q,f p hp,f q hq,v,z,h0,hh⟩
     · obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=p6 h1 h2 wa h6;exact⟨p,q,h3 p hp,h3 q hq,v,z,h0,hh⟩
    | false =>
     dsimp only at hst
     cases h7:g6 c.a with
     | true =>rw[h7] at hst;exact ih ws true wa hcsW d.2.1 h5 (λ_=>⟨c,A,B,hc0,k,f,j⟩) hst
     | false =>
      rw[h7] at hst;dsimp only at hst
      cases h8:g6 c.b with
      | true =>rw[h8] at hst;exact ih ws true wa hcsW d.2.1 h5 (λ_=>⟨c,A,B,hc0,k,f,j⟩) hst
      | false =>
       have q0:2≤ A.length:=by have:=u8 h7;rw[hc0.1,G1] at this;exact this
       have q1:2≤ B.length:=by have:=u8 h8;rw[hc0.2.1,G1] at this;exact this
       obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=de hc0 d.1 q0 q1 wa;exact⟨p,q,f p hp,f q hq,v,z,h0,hh⟩
lemma tp (u d:ℕ):oaF u d=Nat.beq (Nat.xor (Nat.land u d) u) 0:=by
 unfold oaF;rw[bR]
 cases hu:Nat.beq u 0 with
 | true=>have e:=B2 hu;subst e;simp[nl,nx]
 | false =>
  simp only[B3]
  cases h:Nat.beq (Nat.land u d) u with
  | true =>have e:u&&&d=u:=B2 h;symm;change Nat.beq ((u&&&d)^^^u) 0=true;rw[e,Nat.xor_self];rfl
  | false =>
   symm;apply E0.2;intro h0;have e0:(u&&&d)^^^u=0:=B2 h0
   have f:u&&&d=u:=by
    apply A9;intro i;have:=congrArg (λ n=>n.testBit i) e0;simp only[B6,J0] at this
    cases h1:(u&&&d).testBit i<;>cases h2:u.testBit i<;>simp_all
   rw[show Nat.land u d=u from f,E8] at h;simp at h
lemma tq (u d:ℕ):oaT u d=Nat.beq (Nat.land u d) 0:=by
 unfold oaT;rw[bR]
 cases hu:Nat.beq u 0 with
 | true=>have e:=B2 hu;subst e;simp[nl]
 | false=>rfl
def s7 (n e:ℕ):(W->W->Bool->Bool->ℕ->ℕ->ℕ->ℕ->ℕ->Bool)->W->W->Bool->Bool->ℕ->ℕ->ℕ->ℕ->ℕ->Bool := bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma we (f:ℕ->Y W->J)(d:J)(l m g e n z:ℕ)(v:Y W)(h:∀ w∈v,SpOk l w)(go:(X->X->J)->Y X->J) : w7 f d l m g e n z v go=go (bm (s7 n e (xv f m g e (Nat.pred n) z v))) (v.map (bk d l (d7 d l v))):=by
 rw[<-th h];unfold w7 s7
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma f6 {n e:ℕ}{h:W->W->J->J->ℕ->ℕ->ℕ->ℕ->ℕ->J}{a c:W}{f j:J}{s p q x y:ℕ}(d:s7 n e h a c f j s p q x y=false)(k:¬ n≤ e->f=true∧j=true)(u:¬ n+1≤ e->f=true∨j=true) : h a c f j s p q x y=false:=by
 unfold s7 at d
 cases b1:Nat.ble n e with
 | false =>
  have:=k (λ h=>by rw[B9 h] at b1;simp at b1)
  rw[b1,this.1,this.2] at d;rw[this.1,this.2];exact d
 | true =>
  cases b2:Nat.ble (Nat.succ n) e with
  | false =>
   have:=u (λ h=>by rw[B9 h] at b2;simp at b2)
   rw[b1,b2] at d
   rcases this with rfl|rfl
   · exact d
   · cases f<;>exact d
  | true=>rw[b1,b2] at d;exact d
def rv (d d':Bool)(l o:ℕ)(a c:W):ℕ:=bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN) else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma re {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : Nat.land (Nat.land (sp d l a.s) o) c.p=Nat.land (Nat.land (sp d l a.s) o) c.s:=by rw[e.ep];apply A9;intro i;simp only[nl,c5,A7];cases l.testBit i<;>simp
lemma rf {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : Nat.land (Nat.land (sp d l a.s) o) c.q=Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):=by rw[e.eq];apply A9;intro i;simp only[nl,rx,c5,A7];cases l.testBit i<;>simp
lemma xx {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : oaF (Nat.land (sp d l a.s) o) c.p=oaF (Nat.land (sp d l a.s) o) c.s:=by unfold oaF;rw[re e]
lemma xy {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : oaT (Nat.land (sp d l a.s) o) c.q=oaT (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):=by unfold oaT;rw[rf e]
lemma el {h:W->W->J->J->ℕ->ℕ->ℕ->ℕ->ℕ->J}{d:J}{l o:ℕ}{a c:W}(j:SpOk l a)(k:SpOk l c)(f:bm h (bk d l o a) (bk d l o c)=false)(e:J) : h a c (Nat.beq (rv d e l o a c) 0) (Nat.beq (rv d e l o c a) 0) (d6 e a c).s (d6 e a c).p (d6 e a c).q (d6 e a c).a (d6 e a c).b=false:=by
 simp only[bm,bk,bR] at f;rw[Bool.cond_eq_ite] at f
 split_ifs at f with h1
 · cases e
   · rw[Bool.not_eq_true,xx k,xx j,tp,tp] at h1;exact h1
   · rw[xy k,xy j,tq,tq] at f;exact f
lemma lw {nr:ℕ}{f:ℕ->Y W->J}{m g e n z:ℕ}{v r0:Y W}{a c:W}{k j:J}{d:J}(h:zz nr f m g e n z v a c k j (d6 d a c).s (d6 d a c).p (d6 d a c).q (d6 d a c).a (d6 d a c).b=false)(h7:(d6 d a c).s≠0)(h8:(d6 d a c).s≠m)(h6:Nat.beq (Nat.land (z+(a.c&&&c.c) - (d6 d a c).c - (bif k then 0 else a.c) - (bif j then 0 else c.c)) g) g=true)(h2:∀ h',fh (ic nr d a c) v h'=h' r0) : td f g e n (z+(a.c&&&c.c) - (d6 d a c).c) a.c c.c a.s c.s k j r0=false:=by
 have h3:Nat.beq (d6 d a c).s 0=false:=E0.2 λ h0=>h7 (B2 h0);have h4:Nat.beq (d6 d a c).s m=false:=E0.2 λ h1=>h8 (B2 h1)
 have h5:(⟨(d6 d a c).s,(d6 d a c).a,(d6 d a c).b,(d6 d a c).c,nr,(d6 d a c).p,(d6 d a c).q,Nat.xor (d6 d a c).p (Nat.land (d6 d a c).p (d6 d a c).q),Nat.xor (d6 d a c).q (Nat.land (d6 d a c).p (d6 d a c).q)⟩:W)=ic nr d a c:=by cases d<;>rfl
 have h9:Nat.lor (d6 d a c).a (d6 d a c).b=(d6 d a c).c:=by cases d<;>rfl
 have q0:(@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (d6 d a c).c) a.c) c.c) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (d6 d a c).c) a.c) j) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (d6 d a c).c) c.c) (Nat.sub (Nat.add z (Nat.land a.c c.c)) (d6 d a c).c) j) k) =
   z+(a.c&&&c.c) - (d6 d a c).c - (bif k then 0 else a.c) - (bif j then 0 else c.c):=by
  cases k<;>cases j<;>simp
 unfold zz at h;simp only[h9,q0,bR] at h;have u:Nat.beq (Nat.land (z+(a.c&&&c.c) - (d6 d a c).c - (bif k then 0 else a.c) - (bif j then 0 else c.c)) g) g=true:=h6;rw[u] at h;simp only[B4,h3,h4,B3] at h;rw[h5,h2] at h;exact h
lemma i9 {f:ℕ->Y W->J}{m g e n z:ℕ}{v r0:Y W}{a c:W}{k u:J}{d:J}(h:xv f m g e n z v a c k u (d6 d a c).s (d6 d a c).p (d6 d a c).q (d6 d a c).a (d6 d a c).b=false)(h1:(d6 d a c).s≠0)(h2:(d6 d a c).s≠m)(h0:Nat.beq (Nat.land (z+(a.c&&&c.c) - (d6 d a c).c - (bif k then 0 else a.c) - (bif u then 0 else c.c)) g) g=true)(j:∀ h',fh (d6 d a c) v h'=h' r0) : td f g e n (z+(a.c&&&c.c) - (d6 d a c).c) a.c c.c a.s c.s k u r0=false :=
 lw h h1 h2 h0 j
lemma g4 {f:ℕ->Y W->J}{g e n z x y a c:ℕ}{k u:J}{j:Y W}(h:td f g e n z x y a c k u j=false) : (k=true->u=true->rm a c j (f z)=false) ∧ (u=true->n+1≤ e->Nat.beq (Nat.land (z - x) g) g=true->db c j (f (z - x))=false) ∧ (k=true->n+1≤ e->c6 f g (db a j) (z - y)=false) ∧ (n+2≤ e->Nat.beq (Nat.land (z - x) g) g=true->c6 f g (λ h=>h j) (z - x - y)=false):=by
 simp only[td,bR] at h;have b1:n+1≤ e->Nat.ble (Nat.succ n) e=true:=λ h=>B9 h;have b2:n+2≤ e->Nat.ble (Nat.succ (Nat.succ n)) e=true:=λ h=>B9 h;refine⟨?_,?_,?_,?_⟩
 · intro h1 h2;subst h1 h2;revert h;simp only[B4];cases rm a c j (f z)<;>simp
 · intro h1 h2 hg;subst h1;rw[b1 h2] at h;have d:Nat.beq (Nat.land (Nat.sub z x) g) g=true:=hg;rw[d] at h;revert h;simp only[B4]
   cases db c j (f (Nat.sub z x))<;>simp
 · intro h1 h2;subst h1;rw[b1 h2] at h
   cases d:Nat.beq (Nat.land (Nat.sub z x) g) g<;>rw[d] at h<;>revert h<;>simp only[B4,B3]
   · cases c6 f g (db a j) (Nat.sub z y)<;>simp
   · cases c6 f g (db a j) (Nat.sub z y)<;>simp
 · intro h2 hg;rw[b1 (by omega),b2 h2] at h;have d:Nat.beq (Nat.land (Nat.sub z x) g) g=true:=hg;rw[d] at h;revert h;simp only[B4]
   cases c6 f g (λ h=>h j) (Nat.sub (Nat.sub z x) y)<;>simp
lemma Live.rel {R':ℕ->ℕ}{m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S)(e:∀ d a b,Al R d a b->Al R' d a b):Live R' m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab hal _ ih=>exact .bi hab (e _ _ _ hal) ih
lemma Bi.rel {R':ℕ->ℕ}{a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(j:∀ d a b,Al R d a b->Al R' d a b):Bi R' d a b S S':=by obtain⟨e,U,e1,e2,f⟩:=h;exact⟨e,U,e1,e2,j _ _ _ f⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma wx {t k k' z:ℕ}{r:Y W}{S:I ℕ}(e:StOk P T l k t z r S)(n:Min R m T k' t S)(hk:k'≤ k)(hn:r.length+t=k+1):z7 (pos' t) (d7 (pos' t) l r) r []=false:=by
 cases f:z7 (pos' t) (d7 (pos' t) l r) r [] with
 | false=>rfl
 | true =>
   exfalso;have hs:=n.size;have u:=e.rep.card;have h0:0< S.card:=n.1.pos;have d:S.card+t=k'+1:=by omega
   rw[it e.spok] at f;· simp at f
   · have v:r.Pairwise (λ a b=>a.s≠b.s):=D9.1 e.rep.1;refine v.imp_of_mem λ{a b} ha hb' hab=>?_;by_contra hhit;rw[E5] at hhit;obtain⟨⟨s,j,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=ai hhit
     have hu:∀ w,∀ i,(Nat.land (sp (pos' t) l w) (d7 (pos' t) l r)).testBit i=true->AA.testBit i=true:=by intro w i hi;simp only[nl,A7,c5,A8] at hi;exact(X.lg i hi.1.1).2
     obtain⟨i2,b1,b2,b3⟩:=c7 k9 (hu b.s) j x1;obtain⟨i1,a1,a2,a3⟩:=c7 k9 (hu a.s) j x2;obtain⟨j2,d1,d2,d3⟩:=c7 l0 (hu b.s) hs2 y1;obtain⟨j1,c1,c2,c3⟩:=c7 l0 (hu a.s) hs2 y2;obtain⟨l1,u1⟩:=s8 e.rep ha a3;obtain⟨l2,u2⟩:=s8 e.rep hb' b3;obtain⟨l3,u3⟩:=s8 e.rep ha c3;obtain⟨l4,u4⟩:=s8 e.rep hb' d3
     have g1:∀ w∈S,w.testBit i1=w.testBit i2:=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').1 _ _ ⟨s,j,a1,a2,b1,b2⟩ l1 l2
     have g2:∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
     have ma:=e.rep.mem.2 ⟨a,ha,rfl⟩;have mb:=e.rep.mem.2 ⟨b,hb',rfl⟩
     rcases H2 t with rfl|htp
     · have h:pos' 0=false:=by simp[pos']
       rw[h] at u1 u2 u3 u4
       exact ad9 n.1 n.2 (by simpa using d) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
     · have h:pos' t=true:=by simp[pos',htp]
       rw[h] at u1 u2 u3 u4
       exact uf n.1 n.2 d (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
   · simp
lemma ta {k t z:ℕ}{r:Y W}{S:I ℕ}{d:J}(n:StOk P T l k t z r S){a b:W}(ha:a∈r)(hb:b∈r)(h:l6 (ce d l (d7 d l r) a) (ce d l (d7 d l r) b)=true):Ht NN m T d S a.s b.s:=by
 obtain⟨ua,pa,h0,f⟩:=fx n.rep ha;obtain⟨ub,pb,h1,j⟩:=fx n.rep hb;rw[h0,h1] at h;obtain⟨⟨s,e,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=ai h;have u:∀ i,ua.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (f i hi).1).2;have v:∀ i,ub.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (j i hi).1).2;obtain⟨i1,a1,a2,a3⟩:=c7 k9 u e x1;obtain⟨i2,b1,b2,b3⟩:=c7 k9 v e x2;obtain⟨j1,c1,c2,c3⟩:=c7 l0 u hs2 y1;obtain⟨j2,d1,d2,d3⟩:=c7 l0 v hs2 y2;obtain⟨l1,u1,p1⟩:=f i1 a3;obtain⟨l2,u2,p2⟩:=j i2 b3;obtain⟨l3,u3,p3⟩:=f j1 c3;obtain⟨l4,u4,p4⟩:=j j2 d3;refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=n.rep.mem.1 hw;exact(n.good w' hw').1 _ _ ⟨s,e,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=n.rep.mem.1 hw;exact(n.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
end sound
lemma ku : ∀ {m:Y ℕ},m.Pairwise (λ p q=>l6 p q=false)->vg m=false:=by
 intro m
 induction m with
 | nil=>intro _;rfl
 | cons f t ih =>intro h;rw[C2] at h;change(@Bool.rec (λ_=>J) (vg t) true (n8 f t):J)=false;rw[bR,y9 h.1,ih h.2];rfl
lemma vm (F:W->ℕ)(f:ℕ)(t:Y W):jl f (t.map F)=(t.filter (λ q=>l6 f (F q))).map F:=by
 induction t with
 | nil=>rfl
 | cons x t ih =>
  change(@Bool.rec (λ_=>Y ℕ) (jl f (t.map F)) (F x :: jl f (t.map F)) (l6 f (F x)):Y ℕ)=_;rw[D4]
  cases l6 f (F x)<;>simp[ih]
lemma sa {F:W->ℕ}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 0)(e:v.Pairwise (λ a b=>l6 (F a) (F b)=true->col a.s≠col b.s)):vg (v.map F)=false:=by
 refine ku ?_;rw[D9];refine e.imp_of_mem λ{a b} ha hb h=>?_
 cases hh:l6 (F a) (F b)
 · rfl
 · exfalso;have:=h hh;have:=d a ha;have:=d b hb;omega
lemma ae {d g:Y ℕ->J}{c:ℕ}(h:d []=false)(j:∀ a t,d (a :: t)=false∨d (a :: t)=@Bool.rec (λ_=>J) (d t) true (g (jl a t)))(hg:∀ {F:W->ℕ} {col:ℕ->ℕ} {v:Y W},(∀ w∈v,col w.s≤ c) -> v.Pairwise (λ a b=>l6 (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false){F:W->ℕ}{col:ℕ->ℕ}:∀ {v:Y W},(∀ w∈v,col w.s≤ c+1) -> v.Pairwise (λ a b=>l6 (F a) (F b)=true->col a.s≠col b.s) -> d (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact h
 | cons w t ih =>
  intro hc hp;rw[C2] at hp
  rcases j (F w) (t.map F) with h0|h1
  · exact h0
  · rw[B8,h1,bR,vm]
    have f:g ((t.filter (λ q=>l6 (F w) (F q))).map F)=false:=by
     let e:ℕ->ℕ:=λ x=>if col x< col w.s then col x else col x - 1;refine hg (col:=e) ?_ ?_
     · intro u hu;rw[C6] at hu;have h0:=hc w (by simp);have h1:=hc u (by simp[hu.1]);have h2:=hp.1 u hu.1 hu.2;dsimp only[e];split_ifs<;>omega
     · refine(hp.2.sublist F3).imp_of_mem λ{a b} ha hb hab hh=>?_;rw[C6] at ha hb;have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh;dsimp only[e];split_ifs<;>omega
    rw[f,B3];exact ih (λ u hu=>hc u (by simp[hu])) hp.2
lemma sq {F:W->ℕ}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 1)(e:v.Pairwise (λ a b=>l6 (F a) (F b)=true->col a.s≠col b.s)):ac8 (v.map F)=false :=
 ae (c:=0) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>sa h1 h2) d e
lemma jf {F:W->ℕ}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 2)(e:v.Pairwise (λ a b=>l6 (F a) (F b)=true->col a.s≠col b.s)):ss (v.map F)=false :=
 ae (c:=1) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>sq h1 h2) d e
lemma jg {F:W->ℕ}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 3)(e:v.Pairwise (λ a b=>l6 (F a) (F b)=true->col a.s≠col b.s)):su (v.map F)=false :=
 ae (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩<;>[left;left;left;left;right]<;>rfl) (λ h1 h2=>jf h1 h2) d e
lemma sv {F:W->ℕ}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 4)(e:v.Pairwise (λ a b=>l6 (F a) (F b)=true->col a.s≠col b.s)):vl (v.map F)=false :=
 ae (c:=3) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩⟩<;>[left;left;left;left;left;right]<;>rfl) (λ h1 h2=>jg h1 h2) d e
def NK (R:ℕ->ℕ)(m T k' t:ℕ)(S:Finset ℕ):Prop := (∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->S1.card< S.card) ∧ ∀ a S1 k0 t0,k'=k0+1->t=t0+1->Un m a S S1->Live R m T k0 t0 S1->S1.card≤ S.card
lemma bw.nodup {v:Y W}{S:I ℕ}(h:bw v S):v.Nodup:=List.Nodup.of_map _ h.1
lemma tj {R:ℕ->ℕ}{m T k' t:ℕ}{S:I ℕ}(hm:Min R m T k' t S)(hx:k'≤ S.card+t)(av:∀ a:ℕ,a∈S->∃ p q:ℕ,p∈S∧q∈S∧p≠q∧p≠a∧q≠a∧Ht NN m T (pos' t) S p q):NK R m T k' t S:=by
 have he:∀ t',pos' t=true∨t=t'->pos' t=true∨t'=0:=by
  intro t' h;rcases h with h|h;exact A5 h;subst h
  rcases H2 t with h|h;exact A4 h;exact A5 (by simp[pos',h])
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U)->S1=insert (op d a b) U->a∈U->b∉U->False:=by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha j;have v:=hb.1;have z:op d a b∉insert a (insert b U):=λ h=>hb.fresh hl hm.2 (b6 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>z (by simp[h]);have eS:insert a (insert b U)=insert b U:=B5 (by simp[ha]);obtain⟨x,f,h1,h2,h3⟩:=jd (N:=NN) (e:=pos' t) hl (hb.min hl hm.2).2 (he t (A4 rfl));rw[A1 hf] at h1;rw[eS,A1 j] at hx;obtain⟨p,q,hp,hq,u,k,n,hh⟩:=av a (by simp);have:=ed v (A4 rfl) hl hp hq (λ e=>absurd e k) (λ_=>j) (λ e=>absurd e n) (λ_=>j) hh;have m1:=d8 (g:=op d a b) hp;have m2:=d8 (g:=op d a b) hq
  have h6:(if p=a∨p=b then op d a b else p)≠(if q=a∨q=b then op d a b else q):=by
   simp only[k,n,H4];have h4:p=b∨p∈U:=by simp at hp;grind
   have h5:q=b∨q∈U:=by simp at hq;grind
   split_ifs with r s s
   · exact absurd (r.trans s.symm) u
   · intro e;exact hf (e ▸ h5.resolve_left s)
   · intro e;exact hf (e ▸ h4.resolve_left r)
   · exact u
  have k1:=h3 _ m1 _ m2 h6 this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
 constructor
 · intro d a b S1 k0 hk' hb hl;by_contra hc;obtain⟨v,U,e1,e2,h8⟩:=id hb;have z:op d a b∉S:=λ h=>hb.fresh hl (by rw[<-hk'];exact hm.2) (b6 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>z (by rw[e1];simp[h]);have h9:=(hb.min hl (by rw[<-hk'];exact hm.2)).size.1;have h7:S1.card=U.card+1:=by rw[e2,A1 hf]
   by_cases ha:a∈U
   · by_cases j:b∈U
     · have:S=U:=by rw[e1,B5 j,B5 ha]
       rw[this] at hx;omega
     · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha j
   · by_cases j:b∈U
     · exact kb d b a S1 k0 hk' hb.symm hl U (by rw[e1,E7]) (by rw[e2,g7]) j ha
     · have:S.card=U.card+2:=by rw[e1,A1 (by simp[v,ha]),A1 j]
       omega
 · rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc;obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm.2 (b6 _ _ (by simp[h]));have ha:a∈U:=by by_contra ha;rw[A1 hf,A1 ha] at hc;omega
   have eS:insert a U=U:=B5 ha;obtain⟨x,f,h1,h2,h3⟩:=jd (N:=NN) (e:=true) hl (hu.min hl hm.2).2 (A5 rfl);rw[A1 hf] at h1;rw[eS] at hx;obtain⟨p,q,hp,hq,u,k,n,hh⟩:=av a (by simp);have h0:pos' (t0+1)=true:=by simp[pos']
   rw[h0] at hh;have:=tc hp hq (λ e=>absurd e k) (λ e=>absurd e n) hh;simp only[k,n,if_false] at this;have m1:p∈insert (a^^^m) U:=by rw[eS] at hp;simp[hp]
   have m2:q∈insert (a^^^m) U:=by rw[eS] at hq;simp[hq]
   have k1:=h3 _ m1 _ m2 u this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma f4 {k k' t z:ℕ}{v:Y W}{S:I ℕ}(u:StOk P T l k t z v S)(n:Min R m T k' t S)(hk:k'≤ k) : f3 (pos' t) l (k+1 - t) v=true:=by
 have e:Nat.beq (cov (pos' t) l v) l=true:=by
  rw[H7];apply A9;intro i
  cases d:l.testBit i with
  | false =>
   cases hc:(cov (pos' t) l v).testBit i with
   | false=>rfl
   | true =>obtain⟨w,_,hw⟩:=(j6 _ _ _ _).1 hc;rw[c5,d] at hw;simp at hw
  | true =>obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i d;obtain⟨a,ha,j⟩:=n.1.cov m1 m2 t1 t2;obtain⟨w,hw,rfl⟩:=u.rep.mem.1 ha;exact(j6 _ _ _ _).2 ⟨w,hw,by rw[c5,d,j];rfl⟩
 have h0:=n.size;have f:=u.rep.card;have h:v.length≤ k+1 - t:=by omega
 simp only[f3,n9,B9 h,e,Bool.and_self]
omit X in
lemma v6 {l o:ℕ}{v:Y W}{S:I ℕ}(z:bw v S){w:W}(hw:w∈v)(ho:o=d7 true l v)(hb:f8 l o w=true) : ∃ i j,l.testBit i=true∧l.testBit j=true∧Uq NN true S w.s i∧Uq NN true S w.s j ∧ w.s.testBit i≠w.s.testBit j:=by
 subst ho;unfold f8 at hb;dsimp only at hb;rw[bR,bR] at hb;generalize hu:Nat.land (sp true l w.s) (d7 true l v)=u at hb
 cases h0:Nat.beq (Nat.land u w.s) 0 with
 | true=>rw[h0] at hb;simp at hb
 | false =>
  cases h1:Nat.beq (Nat.land u w.s) u with
  | true=>rw[h0,h1] at hb;simp at hb
  | false =>
   have d:(u&&&w.s)≠0:=λ e=>by rw[nl,e] at h0;simp at h0
   have f:(u&&&w.s)≠u:=λ e=>by rw[nl,e] at h1;simp at h1
   obtain⟨i,hi⟩:=C9 d;rw[A7,A8] at hi
   obtain⟨j,hj⟩:∃ j,(u&&&w.s).testBit j≠u.testBit j:=by by_contra hc;push Not at hc;exact f (A9 hc)
   rw[A7] at hj;have k:u.testBit j=true:=by cases h:u.testBit j<;>simp[h] at hj⊢
   have n:w.s.testBit j=false:=by cases h:w.s.testBit j<;>simp[h,k] at hj⊢
   subst hu;obtain⟨li,ui⟩:=s8 z hw hi.1;obtain⟨lj,uj⟩:=s8 z hw k;exact⟨i,j,li,lj,ui,uj,by rw[hi.2,n];decide⟩
omit X in
lemma v5 {l o:ℕ}:∀ {v:Y W},k6 l o v=true->∃ w∈v,f8 l o w=true
 | [],h=>by simp[k6] at h
 | w :: v,h=>by
  change(@Bool.rec (λ_=>J) (k6 l o v) true (f8 l o w):J)=true at h;rw[bR] at h
  cases hb:f8 l o w with
  | true=>exact⟨w,H3,hb⟩
  | false =>rw[hb,B3] at h;obtain⟨w',hw',h'⟩:=v5 h;exact⟨w',D8 _ hw',h'⟩
omit X in
lemma i8 {l o:ℕ}:∀ {v:Y W} {seen:J},f9 l o v seen=true -> (seen=true∧∃ w∈v,f8 l o w=true) ∨ (∃ w1 w2,[w1,w2].Sublist v∧f8 l o w1=true∧f8 l o w2=true)
 | [],_,h=>by simp[f9] at h
 | w :: v,seen,h=>by
  change(@Bool.rec (λ_=>J) (f9 l o v seen) (@Bool.rec (λ_=>J) (f9 l o v true) true seen) (f8 l o w):J)=true at h;rw[bR,bR] at h
  cases hb:f8 l o w with
  | false =>
   rw[hb,B3] at h
   rcases i8 h with ⟨hs,w',hw',h'⟩|⟨w1,w2,hsub,h1,h2⟩
   · exact A5 ⟨hs,w',D8 _ hw',h'⟩
   · exact A4 ⟨w1,w2,hsub.cons w,h1,h2⟩
  | true =>
   rw[hb,B4] at h
   cases seen with
   | true=>exact A5 ⟨rfl,w,H3,hb⟩
   | false =>
    rw[B3] at h
    rcases i8 h with ⟨_,w',hw',h'⟩|⟨w1,w2,hsub,h1,h2⟩
    · exact A4 ⟨w,w',(List.singleton_sublist.2 hw').cons_cons w,hb,h'⟩
    · exact A4 ⟨w1,w2,hsub.cons w,h1,h2⟩
lemma gp {t k k' z:ℕ}{r:Y W}{S:I ℕ}(v:StOk P T l k t z r S)(n:Min R m T k' t S)(hk:k'≤ k)(hn:r.length+t=k+1)(h0:pos' t=true):k6 l (d7 (pos' t) l r) r=false:=by
 cases h:k6 l (d7 (pos' t) l r) r with
 | false=>rfl
 | true =>
  exfalso;rw[h0] at h;obtain⟨w,hw,e⟩:=v5 h;obtain⟨i,j,li,lj,ui,uj,u⟩:=v6 v.rep hw rfl e;have hs:=n.size;have f:=v.rep.card;have d:S.card+t=k'+1:=by omega
  exact u (ci n.1 n.2 d (X.lg _ li).1 (X.lg _ lj).1 (v.rep.mem.2 ⟨w,hw,rfl⟩) ui uj)
lemma bl {k k' t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(hm:Min R m T k' t S)(hx:k'≤ S.card+t)(q4:pos' t=true)(h2:f9 l (d7 (pos' t) l v) v false=true) : NK R m T k' t S:=by
 rw[q4] at h2
 obtain⟨w1,w2,h4,q2,q3⟩:∃ w1 w2,[w1,w2].Sublist v∧f8 l (d7 true l v) w1=true ∧
   f8 l (d7 true l v) w2=true:=by
  rcases i8 h2 with ⟨hc,_⟩|h
  · simp at hc
  · exact h
 have q0:w1∈v:=h4.subset (by simp);have q1:w2∈v:=h4.subset (by simp)
 have h9:w1.s≠w2.s:=by
  have n:w1≠w2:=by have:=hs.rep.nodup.sublist h4;simpa using this
  exact λ e=>n (hs.rep.inj q0 q1 e)
 have av:∀ a:ℕ,∃ p∈S,p≠a∧∃ i j,Lg NN m T i∧Lg NN m T j∧Uq NN true S p i∧Uq NN true S p j ∧
   p.testBit i≠p.testBit j:=by
  intro a
  by_cases h1:w1.s=a
  · obtain⟨i,j,li,lj,ui,uj,n⟩:=v6 hs.rep q1 rfl q3;exact⟨w2.s,hs.rep.mem.2 ⟨w2,q1,rfl⟩,λ e=>h9 (h1.trans e.symm),i,j,(X.lg _ li).1,(X.lg _ lj).1,ui,uj,n⟩
  · obtain⟨i,j,li,lj,ui,uj,n⟩:=v6 hs.rep q0 rfl q2;exact⟨w1.s,hs.rep.mem.2 ⟨w1,q0,rfl⟩,h1,i,j,(X.lg _ li).1,(X.lg _ lj).1,ui,uj,n⟩
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U) ->
   S1=insert (op d a b) U->a∈U->b∉U->False:=by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha f;have h6:=hb.1;have h8:op d a b∉insert a (insert b U):=λ h=>hb.fresh hl hm.2 (b6 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h8 (by simp[h]);have eS:insert a (insert b U)=insert b U:=B5 (by simp[ha]);have h0:=hb.min hl hm.2;have h5:=h0.size.1;rw[A1 hf] at h5;rw[eS,A1 f] at hx;have u:(insert (op d a b) U).card+t=k0+1:=by rw[A1 hf];omega
  obtain⟨p,hp,h3,i,j,li,lj,ui,uj,n⟩:=av a;have vi:=e8 (A5 rfl) hl li hp (λ e=>absurd e h3) (λ_=>f) ui;have vj:=e8 (A5 rfl) hl lj hp (λ e=>absurd e h3) (λ_=>f) uj;have h7:=ci hl h0.2 u li lj (d8 (g:=op d a b) hp) vi vj;rw[k3 h6 ui vi,k3 h6 uj vj] at h7;exact n h7
 constructor
 · intro d a b S1 k0 hk' hb hl;by_contra hc;obtain⟨h6,U,e1,e2,_⟩:=id hb;have h8:op d a b∉S:=λ h=>hb.fresh hl (by rw[<-hk'];exact hm.2) (b6 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h8 (by rw[e1];simp[h]);have q6:=(hb.min hl (by rw[<-hk'];exact hm.2)).size.1;have q5:S1.card=U.card+1:=by rw[e2,A1 hf]
   by_cases ha:a∈U
   · by_cases f:b∈U
     · have:S=U:=by rw[e1,B5 f,B5 ha]
       rw[this] at hx;omega
     · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha f
   · by_cases f:b∈U
     · exact kb d b a S1 k0 hk' hb.symm hl U (by rw[e1,E7]) (by rw[e2,g7]) f ha
     · have:S.card=U.card+2:=by
        rw[e1,A1 (by simp[h6,ha]),A1 f]
       omega
 · rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc;obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm.2 (b6 _ _ (by simp[h]))
   have ha:a∈U:=by by_contra ha;rw[A1 hf,A1 ha] at hc;omega
   have eS:insert a U=U:=B5 ha;have h0:=hu.min hl hm.2;have h5:=h0.size.1;rw[A1 hf] at h5;rw[eS] at hx;have u:(insert (a^^^m) U).card+t0=k0+1:=by rw[A1 hf];omega
   obtain⟨p,hp,h3,i,j,li,lj,ui,uj,n⟩:=av a;have vi:=k5 li (λ e=>absurd e h3) hp ui;have vj:=k5 lj (λ e=>absurd e h3) hp uj;simp only[h3,if_false] at vi vj;have mp:p∈insert (a^^^m) U:=by rw[eS] at hp;simp[hp]
   exact n (ci hl h0.2 u li lj mp vi vj)
omit X in
lemma ji (a b:BV):e9 a b=e9 b a:=by
 unfold e9;simp only[bR,nl]
 rw[F8 b.g1x a.g0x,F8 b.g1y a.g0y,F8 b.g0x a.g1x,F8 b.g0y a.g1y,
   F8 b.g1x a.g1x,F8 b.g1y a.g1y,F8 b.g0x a.g0x,F8 b.g0y a.g0y]
 cases Nat.beq (a.g1x&&&b.g0x) 0<;>cases Nat.beq (a.g1y&&&b.g0y) 0 <;>
 cases Nat.beq (a.g0x&&&b.g1x) 0<;>cases Nat.beq (a.g0y&&&b.g1y) 0<;>rfl
omit X in
lemma jp {ρ:BV->BV->J}{f:BV}{m:Y BV}(h:∀ e∈m,ρ f e=false):m3 ρ f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>change(@Bool.rec (λ_=>J) (m3 ρ f m) true (ρ f e):J)=false;rw[bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
omit X in
lemma y8 {ρ:BV->BV->J}{f:BV}{m:Y BV}(h:m3 ρ f m=true):∃ e∈m,ρ f e=true:=by
 induction m with
 | nil=>simp[m3] at h
 | cons e m ih =>
  change(@Bool.rec (λ_=>J) (m3 ρ f m) true (ρ f e):J)=true at h
  cases h1:ρ f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
omit X in
lemma bx {ρ:BV->BV->J}:∀ {m:Y BV},m.Pairwise (λ p q=>ρ p q=false)->iz ρ m=false
 | [],_=>rfl
 | f :: t,h=>by
  rw[C2] at h;change(@Bool.rec (λ_=>J) (iz ρ t) true (m3 ρ f t):J)=false;rw[bR,jp h.1,bx h.2];rfl
omit X in
lemma sw {ρ:BV->BV->J}(F:W->BV)(f:BV)(t:Y W) : fw ρ f (t.map F)=(t.filter (λ q=>ρ f (F q))).map F:=by
 induction t with
 | nil=>rfl
 | cons x t ih =>
  change(@Bool.rec (λ_=>Y BV) (fw ρ f (t.map F)) (F x :: fw ρ f (t.map F)) (ρ f (F x)):Y BV)=_;rw[D4]
  cases ρ f (F x)<;>simp[ih]
omit X in
lemma fq {ρ:BV->BV->J}{F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 1)(e:v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s)):iz ρ (v.map F)=false:=by
 refine bx ?_;rw[D9];refine e.imp_of_mem λ{a b} ha hb h=>?_
 cases hh:ρ (F a) (F b)
 · rfl
 · exfalso;have:=h hh;have:=d a ha;have:=d b hb;omega
omit X in
lemma fv {ρ:BV->BV->J}{d g:Y BV->J}{c:ℕ}(h:d []=false)(j:∀ a t,d (a :: t)=false∨d (a :: t)=@Bool.rec (λ_=>J) (d t) true (g (fw ρ a t)))(hg:∀ {F:W->BV} {col:ℕ->ℕ} {v:Y W},(∀ w∈v,col w.s< c) -> v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false){F:W->BV}{col:ℕ->ℕ}:∀ {v:Y W},(∀ w∈v,col w.s< c+1) -> v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s) -> d (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact h
 | cons w t ih =>
  intro hc hp;rw[C2] at hp
  rcases j (F w) (t.map F) with h0|h1
  · exact h0
  · rw[B8,h1,bR,sw]
    have f:g ((t.filter (λ q=>ρ (F w) (F q))).map F)=false:=by
     let e:ℕ->ℕ:=λ x=>if col x< col w.s then col x else col x - 1;refine hg (col:=e) ?_ ?_
     · intro u hu;rw[C6] at hu;have h0:=hc w (by simp);have h1:=hc u (by simp[hu.1]);have h2:=hp.1 u hu.1 hu.2;dsimp only[e];split_ifs<;>omega
     · refine(hp.2.sublist F3).imp_of_mem λ{a b} ha hb hab hh=>?_;rw[C6] at ha hb;have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh;dsimp only[e];split_ifs<;>omega
    rw[f,B3];exact ih (λ u hu=>hc u (by simp[hu])) hp.2
omit X in
lemma qj {ρ:BV->BV->J}{F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 2)(e:v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s)):xu ρ (v.map F)=false :=
 fv (c:=1) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>fq h1 h2) d e
omit X in
lemma fu {ρ:BV->BV->J}{F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 3)(e:v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s)):je ρ (v.map F)=false :=
 fv (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>qj h1 h2) d e
omit X in
lemma ab {x y:Y BV}{e:BV}:e∈y3 x y ↔ e∈x∨e∈y:=by
 induction x with
 | nil=>simp[y3]
 | cons a x ih=>change e∈a :: y3 x y ↔ _;simp only[A2,ih,or_assoc]
def z8 (F:W->BV)(r:List W)(col:ℕ->ℕ)(c:CmB):Prop := ∃ κ≤ 1,(∀ e∈c.a,∃ w∈r,F w=e∧col w.s=κ) ∧ ∀ e∈c.b,∃ w∈r,F w=e∧col w.s=1 - κ
omit X in
lemma js {ρ:BV->BV->J}{F:W->BV}{r:Y W}{col:ℕ->ℕ}{w:W}(q5:col w.s< 2)(h7:∀ w'∈r,ρ (F w) (F w')=true->col w.s≠col w'.s) : ∀ (cs:Y CmB) (S O:Y BV) (Q:Y CmB), (∀ c∈cs,z8 F r col c)->(∀ c∈Q,z8 F (w :: r) col c) -> (∀ e∈S,∃ u∈w :: r,F u=e∧col u.s=col w.s) -> (∀ e∈O,∃ u∈w :: r,F u=e∧col u.s=1 - col w.s) -> ∃ cs',(∀ c∈cs',z8 F (w :: r) col c)∧∀ k,al ρ k (F w) cs S O Q=k cs':=by
 intro cs;induction cs with
 | nil =>
  intro S O Q _ hQ hS hO;refine⟨⟨S,O⟩ :: Q,λ c hc=>?_,λ k=>rfl⟩;simp only[A2] at hc
  rcases hc with rfl|hc
  · exact⟨col w.s,by omega,hS,hO⟩
  · exact hQ c hc
 | cons c cs ih =>
  intro S O Q hcs hQ hS hO;obtain⟨κ,hκ,h0,f⟩:=hcs c (by simp);have j:∀ c'∈cs,z8 F r col c':=λ c' hc'=>hcs c' (by simp[hc'])
  have d:∀ k,al ρ k (F w) (c :: cs) S O Q =
    @Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (al ρ k (F w) cs S O (c :: Q)) (al ρ k (F w) cs (y3 c.a S) (y3 c.b O) Q) (m3 ρ (F w) c.b))
     (@Bool.rec (λ_=>J) (al ρ k (F w) cs (y3 c.b S) (y3 c.a O) Q) false (m3 ρ (F w) c.b))
     (m3 ρ (F w) c.a):=λ_=>rfl
  cases h1:m3 ρ (F w) c.a with
  | true =>
   obtain⟨ea,q1,q3⟩:=y8 h1;obtain⟨ua,q2,rfl,h8⟩:=h0 ea q1;have q4:col w.s≠κ:=by rw[<-h8];exact h7 ua q2 q3
   cases h2:m3 ρ (F w) c.b with
   | true =>
    obtain⟨eb,h4,h6⟩:=y8 h2;obtain⟨ub,h5,rfl,n⟩:=f eb h4;have h9:col w.s≠1 - κ:=by rw[<-n];exact h7 ub h5 h6
    omega
   | false =>
    obtain⟨cs',z,v⟩:=ih (y3 c.b S) (y3 c.a O) Q j hQ
     (λ e he=>by
      rcases ab.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=f e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases ab.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=h0 e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
  | false =>
   cases h2:m3 ρ (F w) c.b with
   | true =>
    obtain⟨eb,h4,h6⟩:=y8 h2;obtain⟨ub,h5,rfl,n⟩:=f eb h4;have h9:col w.s≠1 - κ:=by rw[<-n];exact h7 ub h5 h6
    obtain⟨cs',z,v⟩:=ih (y3 c.a S) (y3 c.b O) Q j hQ
     (λ e he=>by
      rcases ab.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=h0 e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases ab.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=f e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
   | false =>
    have q0:z8 F (w :: r) col c :=
     ⟨κ,hκ,λ e he=>by obtain⟨u,hu,h1',h2'⟩:=h0 e he;exact⟨u,by simp[hu],h1',h2'⟩,
      λ e he=>by obtain⟨u,hu,h1',h2'⟩:=f e he;exact⟨u,by simp[hu],h1',h2'⟩⟩
    obtain⟨cs',z,v⟩:=ih S O (c :: Q) j (λ c' hc'=>by simp at hc';rcases hc' with rfl|hc';exact q0;exact hQ c' hc') hS hO
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
omit X in
lemma ad {ρ:BV->BV->J}{F:W->BV}{col:ℕ->ℕ}:∀ (v r:Y W) (cs:Y CmB), (∀ w∈v,col w.s< 2)->(∀ c∈cs,z8 F r col c) -> (∀ w∈v,∀ w'∈r,ρ (F w) (F w')=true->col w.s≠col w'.s) -> v.Pairwise (λ a b=>ρ (F b) (F a)=true->col b.s≠col a.s) -> kw ρ (v.map F) cs=true:=by
 intro v;induction v with
 | nil=>intros;rfl
 | cons w v ih =>
  intro r cs hc hcs hvr hpw;rw[C2] at hpw
  obtain⟨f,e,d⟩:=js (F:=F) (r:=r) (col:=col) (w:=w) (hc w (by simp)) (hvr w (by simp))
   cs [F w] [] [] hcs (by simp) (by simp) (by simp)
  change al ρ (kw ρ (v.map F)) (F w) cs [F w] [] []=true;rw[d]
  exact ih (w :: r) f (λ u hu=>hc u (by simp[hu])) e
   (λ u hu w' hw'=>by
    simp only[A2] at hw';rcases hw' with rfl|hw'
    · exact hpw.1 u hu
    · exact hvr u (by simp[hu]) w' hw') hpw.2
omit X in
lemma sc {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 2)(e:v.Pairwise (λ a b=>e9 (F a) (F b)=true->col a.s≠col b.s)) : sb (v.map F) []=true :=
 ad v [] [] d (by simp) (by simp) (e.imp λ h hh=>C8 (h (by rwa[ji])))
def tkF (G:W->BV)(u:W):BV:=if u.s % 2=0 then G u else w4 (G u)
def yi (σ:ℕ->Bool)(n:ℕ):ℕ:=if σ (n / 2)=decide (n % 2=0) then 1 else 0
omit X in
lemma ks {F:W->BV}{r:Y W}{col:ℕ->ℕ}{c:CmB}{u:W}(h:z8 F r col c):z8 F (u :: r) col c:=by obtain⟨κ,hκ,h1,h2⟩:=h;exact⟨κ,hκ,λ e he=>let ⟨w,hw,hh⟩:=h1 e he;⟨w,by simp[hw],hh⟩,λ e he=>let ⟨w,hw,hh⟩:=h2 e he;⟨w,by simp[hw],hh⟩⟩
omit X in
lemma sd {G:W->BV}{σ:ℕ->J}(j:∀ w n,G {w with s:=n}=G w) :
  ∀ (v r:Y W) (cs:Y CmB),(∀ c∈cs,z8 (tkF G) r (yi σ) c) ->
  (∀ w∈v,∀ w'∈r,e9 (G w) (tkF G w')=true->yi σ (2*w.s)≠yi σ w'.s) ->
  v.Pairwise (λ a b=>(e9 (G b) (G a)=true->σ b.s≠σ a.s)∧(e9 (G b) (w4 (G a))=true->σ b.s=σ a.s)) ->
  vh (v.map G) cs=true:=by
 intro v;induction v with
 | nil=>intros;rfl
 | cons w v ih =>
  intro r cs hcs hvr hpw;rw[C2] at hpw;have e0:tkF G {w with s:=2*w.s}=G w:=by simp[tkF,j]
  have e1:tkF G {w with s:=2*w.s+1}=w4 (G w):=by simp[tkF,j,Nat.add_mod]
  have c0:∀ s,yi σ (2*s)=if σ s=true then 1 else 0:=by intro s;simp[yi]
  have c1:∀ s,yi σ (2*s+1)=if σ s=false then 1 else 0:=by
   intro s;have:(2*s+1) / 2=s:=by omega
   simp[yi,this,Nat.add_mod]
  obtain⟨h,f,d⟩:=js (ρ:=e9) (F:=tkF G) (r:={w with s:=2*w.s+1} :: r) (col:=yi σ) (w:={w with s:=2*w.s})
   (by dsimp only;rw[c0];split_ifs<;>omega)
   (λ w' hw' hc=>by
    simp only[A2] at hw'
    rcases hw' with rfl|hw'
    · dsimp only;rw[c0,c1];cases σ w.s<;>simp
    · rw[e0] at hc;exact hvr w (by simp) w' hw' hc)
   cs [G w] [w4 (G w)] [] (λ c hc=>ks (hcs c hc)) (by simp)
   (by simp only[A3];rintro e rfl;exact⟨_,H3 ..,e0,rfl⟩)
   (by simp only[A3];rintro e rfl;exact⟨_,D8 _ (H3 ..),e1,by dsimp only;rw[c0,c1];cases σ w.s<;>simp⟩)
  rw[e0] at d;change al e9 (vh (v.map G)) (G w) cs [G w] [w4 (G w)] []=true;rw[d];refine ih _ h f (λ u hu w' hw' hc=>?_) hpw.2;simp only[A2] at hw'
  rcases hw' with rfl|rfl|hw'
  · rw[e0] at hc;have:=(hpw.1 u hu).1 hc;dsimp only;rw[c0,c0];revert this;cases σ u.s<;>cases σ w.s<;>simp
  · rw[e1] at hc;have:=(hpw.1 u hu).2 hc;dsimp only;rw[c0,c1];revert this;cases σ u.s<;>cases σ w.s<;>simp
  · exact hvr u (by simp[hu]) w' hw' hc
def d5 (o:Nat)(w:W):Bool:=!Nat.beq (Nat.land w.sp0 o) 0&&!Nat.beq (Nat.land w.spN o) 0
omit X in
lemma g0 (o:ℕ)(v:Y W):b5 o v=(v.filter (d5 o)).map (ib o):=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  change @Bool.rec (λ_=>Y BV)
   (@Bool.rec (λ_=>Y BV) (ib o w :: b5 o v) (b5 o v) (Nat.beq (Nat.land w.spN o) 0))
   (b5 o v) (Nat.beq (Nat.land w.sp0 o) 0)=_
  rw[ih,D4];unfold d5
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0<;>simp[h0,h1]
omit X in
lemma p5 {l:ℕ}{w:W}(h:SpOk l w)(i:ℕ) : w.sp0.testBit i=(l.testBit i&&w.s.testBit i&&!w.s.testBit (NN+i)):=by
 rw[h.es0,c5];simp only[b9,B3]
 cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
omit X in
lemma u6 {l:ℕ}{w:W}(h:SpOk l w)(i:ℕ) : w.spN.testBit i=(l.testBit i&&!w.s.testBit i&&w.s.testBit (NN+i)):=by
 rw[h.esN,h.ep,h.eq];simp only[nl,nx,rx,B6,A7,D0]
 cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
omit X in
lemma e5 {l i:ℕ}{v:Y W}{S:I ℕ}(j:bw v S){w:W}(k:w∈v)(f:SpOk l w)(h:(Nat.land w.sp0 (d7 true l v)).testBit i=true) : l.testBit i=true∧Uq NN true S w.s i∧w.s.testBit i=true∧w.s.testBit (NN+i)=false:=by
 simp only[nl,A7,p5 f,A8,D6] at h;obtain⟨⟨⟨d,e⟩,hs2⟩,hoi⟩:=h
 have hu:(Nat.land (sp true l w.s) (d7 true l v)).testBit i=true:=by simp only[nl,A7,c5,b9,B4,d,e,hs2,hoi];rfl
 obtain⟨_,uq⟩:=s8 j k hu;exact⟨d,uq,e,hs2⟩
omit X in
lemma e6 {l i:ℕ}{v:Y W}{S:I ℕ}(j:bw v S){w:W}(k:w∈v)(f:SpOk l w)(h:(Nat.land w.spN (d7 true l v)).testBit i=true) : l.testBit i=true∧Uq NN true S w.s i∧w.s.testBit i=false∧w.s.testBit (NN+i)=true:=by
 simp only[nl,A7,u6 f,A8,D6] at h;obtain⟨⟨⟨d,e⟩,hs2⟩,hoi⟩:=h
 have hu:(Nat.land (sp true l w.s) (d7 true l v)).testBit i=true:=by simp only[nl,A7,c5,b9,B4,d,e,hs2,hoi];rfl
 obtain⟨_,uq⟩:=s8 j k hu;exact⟨d,uq,e,hs2⟩
omit X in
lemma s6 {l o:ℕ}{w:W}(e:SpOk l w):d5 o w=f8 l o w:=by
 have d:Nat.land (Nat.land (sp true l w.s) o) w.s=Nat.land w.sp0 o:=by
  apply A9;intro i;simp only[nl,A7,c5,p5 e,b9,B4]
  cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>cases o.testBit i<;>rfl
 have v:Nat.beq (Nat.land (Nat.land (sp true l w.s) o) w.s) (Nat.land (sp true l w.s) o)=Nat.beq (Nat.land w.spN o) 0:=by
  rw[d];cases h:Nat.beq (Nat.land w.spN o) 0 with
  | true =>
   have h0:w.spN&&&o=0:=B2 h;rw[H7];apply A9;intro i;have b:=congrArg (λ n=>n.testBit i) h0;simp only[A7,J0,u6 e] at b;simp only[nl,A7,p5 e,c5,b9,B4]
   cases f:l.testBit i<;>cases j:w.s.testBit i<;>cases k:w.s.testBit (NN+i)<;>cases u:o.testBit i<;>simp_all
  | false =>
   apply E0.2;intro h1;have h2:=B2 h1
   have h0:w.spN&&&o=0:=by
    apply A9;intro i;have b:=congrArg (λ n=>n.testBit i) h2;simp only[nl,A7,p5 e,c5,b9,B4] at b;simp only[A7,J0,u6 e]
    cases f:l.testBit i<;>cases j:w.s.testBit i<;>cases k:w.s.testBit (NN+i)<;>cases u:o.testBit i<;>simp_all
   rw[show Nat.land w.spN o=0 from h0,E8] at h;simp at h
 unfold d5 f8;dsimp only;rw[bR,bR,v,d]
 cases Nat.beq (Nat.land w.sp0 o) 0<;>cases Nat.beq (Nat.land w.spN o) 0<;>rfl
omit X in
lemma s5 (o:ℕ)(v:Y W):∀ k,b4 o v k=decide (k≤ (v.filter (d5 o)).length):=by
 induction v with
 | nil=>intro k;cases k<;>rfl
 | cons w v ih =>
  intro k
  change(@Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) (b4 o v (Nat.pred k)) true (Nat.beq k 1))
    (b4 o v k) (Nat.beq (Nat.land w.spN o) 0))
   (b4 o v k) (Nat.beq (Nat.land w.sp0 o) 0):J)=_
  rw[D4]
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0
  · have d:d5 o w=true:=by unfold d5;rw[h0,h1];rfl
    simp only[d,ite_true,H0]
    cases k with
    | zero=>change b4 o v 0=_;rw[ih 0];simp
    | succ k' =>
     cases k' with
     | zero=>rfl
     | succ k'' =>
      have e:Nat.beq (k''+2) 1=false:=by rfl
      change @Bool.rec (λ_=>J) (b4 o v (k''+1)) true (Nat.beq (k''+2) 1)=_;rw[e];simp only[ih];simp
  · have d:d5 o w=false:=by unfold d5;rw[h0,h1];rfl
    simp only[d,G6,ite_false];exact ih k
  · have d:d5 o w=false:=by unfold d5;rw[h0,h1];rfl
    simp only[d,G6,ite_false];exact ih k
  · have d:d5 o w=false:=by unfold d5;rw[h0,h1];rfl
    simp only[d,G6,ite_false];exact ih k
omit X in
lemma j9 {l o:ℕ}{v:Y W}(f:∀ w∈v,SpOk l w)(h:b4 o v 2=true):f9 l o v false=true:=by
 rw[s5,F9] at h
 have e:∀ {u:Y W} {seen:J},(∀ w∈u,SpOk l w) ->
   (seen=true∧(u.filter (d5 o)).length ≥ 1∨(u.filter (d5 o)).length ≥ 2) ->
   f9 l o u seen=true:=by
  intro u;induction u with
  | nil=>intro seen _ hs;simp at hs
  | cons w u ih =>
   intro seen hu hs;have hw:=hu w (by simp);have d:∀ x∈u,SpOk l x:=λ x hx=>hu x (by simp[hx]);change(@Bool.rec (λ_=>J) (f9 l o u seen) (@Bool.rec (λ_=>J) (f9 l o u true) true seen) (f8 l o w):J)=true;rw[bR,bR,<-s6 hw];rw[D4] at hs
   cases hb:d5 o w with
   | false =>
    rw[hb] at hs;simp only[G6,ite_false,B3] at hs⊢
    exact ih d hs
   | true =>
    rw[hb] at hs;simp only[ite_true,B4,H0] at hs⊢
    cases seen with
    | true=>rfl
    | false =>
     simp only[B3];refine ih d (A5 ⟨rfl,?_⟩)
     rcases hs with ⟨hc,_⟩|h2;simp at hc;omega
 exact e f (A4 h)
lemma g3 {k t z:ℕ}{v:Y W}{S:I ℕ}(h:StOk P T l k t z v S){w:W}(n:w∈v)(hb:d5 (d7 true l v) w=true):fe NN m T S w.s:=by
 unfold d5 at hb;simp only[A8,D6] at hb;have d:(Nat.land w.sp0 (d7 true l v))≠0:=λ e=>by rw[e,E8] at hb;simp at hb
 have f:(Nat.land w.spN (d7 true l v))≠0:=λ e=>by rw[e,E8] at hb;simp at hb
 obtain⟨i,hi⟩:=C9 d;obtain⟨j,hj⟩:=C9 f;obtain⟨li,ui,pi,_⟩:=e5 h.rep n (h.spok w n) hi;obtain⟨lj,uj,pj,_⟩:=e6 h.rep n (h.spok w n) hj;exact⟨i,j,(X.lg i li).1,(X.lg j lj).1,ui,uj,pi,pj⟩
lemma d9 {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(f:a∈v)(hb:b∈v){va vb:J}(h:((bif va then Nat.land a.sp0 (d7 true l v) else Nat.land a.spN (d7 true l v))+AA&&&HX) &&& ((bif vb then Nat.land b.sp0 (d7 true l v) else Nat.land b.spN (d7 true l v))+AA&&&HX)≠0) : t5 NN m T S a.s b.s va vb:=by
 obtain⟨k0,e⟩:=C9 h;simp only[A7,A8] at e;rw[xn] at e;obtain⟨s,j,rfl⟩:=t6 e.1.2
 have n:∀ i,(bif va then Nat.land a.sp0 (d7 true l v) else Nat.land a.spN (d7 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases va with
  | true=>exact(X.lg i (e5 d.rep f (d.spok a f) hi).1).2
  | false=>exact(X.lg i (e6 d.rep f (d.spok a f) hi).1).2
 have u:∀ i,(bif vb then Nat.land b.sp0 (d7 true l v) else Nat.land b.spN (d7 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases vb with
  | true=>exact(X.lg i (e5 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (e6 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨i1,a1,a2,a3⟩:=c7 k9 n j e.1.1;obtain⟨i2,b1,b2,b3⟩:=c7 k9 u j e.2.1
 have qa:l.testBit i1=true∧Uq NN true S a.s i1∧a.s.testBit i1=va:=by
  cases va with
  | true=>obtain⟨l1,u1,p1,_⟩:=e5 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=e6 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
 have qb:l.testBit i2=true∧Uq NN true S b.s i2∧b.s.testBit i2=vb:=by
  cases vb with
  | true=>obtain⟨l2,u2,p2,_⟩:=e5 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
  | false=>obtain⟨l2,u2,p2,_⟩:=e6 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
 refine A5 ⟨i1,i2,(X.lg i1 qa.1).1,(X.lg i2 qb.1).1,?_,qa.2.1,qb.2.1,qa.2.2,qb.2.2⟩;intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').1 _ _ ⟨s,j,a1,a2,b1,b2⟩ qa.1 qb.1
lemma e4 {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(f:a∈v)(hb:b∈v){va vb:J}(h:((bif va then Nat.land a.spN (d7 true l v) else Nat.land a.sp0 (d7 true l v))+AA&&&HY) &&& ((bif vb then Nat.land b.spN (d7 true l v) else Nat.land b.sp0 (d7 true l v))+AA&&&HY)≠0) : t5 NN m T S a.s b.s va vb:=by
 obtain⟨k0,e⟩:=C9 h;simp only[A7,A8] at e;rw[xp] at e;obtain⟨s,j,rfl⟩:=t6 e.1.2
 have n:∀ i,(bif va then Nat.land a.spN (d7 true l v) else Nat.land a.sp0 (d7 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases va with
  | true=>exact(X.lg i (e6 d.rep f (d.spok a f) hi).1).2
  | false=>exact(X.lg i (e5 d.rep f (d.spok a f) hi).1).2
 have u:∀ i,(bif vb then Nat.land b.spN (d7 true l v) else Nat.land b.sp0 (d7 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases vb with
  | true=>exact(X.lg i (e6 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (e5 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨j1,a1,a2,a3⟩:=c7 l0 n j e.1.1;obtain⟨j2,b1,b2,b3⟩:=c7 l0 u j e.2.1
 have qa:l.testBit j1=true∧Uq NN true S a.s j1∧a.s.testBit (NN+j1)=va:=by
  cases va with
  | true=>obtain⟨l1,u1,_,p1⟩:=e6 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,_,p1⟩:=e5 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
 have qb:l.testBit j2=true∧Uq NN true S b.s j2∧b.s.testBit (NN+j2)=vb:=by
  cases vb with
  | true=>obtain⟨l2,u2,_,p2⟩:=e6 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
  | false=>obtain⟨l2,u2,_,p2⟩:=e5 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
 refine A4 ⟨j1,j2,(X.lg j1 qa.1).1,(X.lg j2 qb.1).1,?_,qa.2.1,qb.2.1,qa.2.2,qb.2.2⟩;intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').2 _ _ ⟨s,j,a1,a2,b1,b2⟩ qa.1 qb.1
omit X in
lemma cc {a b:BV}(d:e9 a b=true) : (a.g1x&&&b.g0x≠0∨a.g1y&&&b.g0y≠0∨a.g0x&&&b.g1x≠0∨a.g0y&&&b.g1y≠0) ∨ ((a.g1x&&&b.g1x≠0∨a.g1y&&&b.g1y≠0)∧(a.g0x&&&b.g0x≠0∨a.g0y&&&b.g0y≠0)):=by
 have bn:∀ x:ℕ,Nat.beq x 0=false->x≠0:=λ x h e=>by rw[e,E8] at h;simp at h
 unfold e9 at d;simp only[bR,nl] at d
 cases h1:Nat.beq (a.g1x&&&b.g0x) 0
 · exact A5 (A5 (bn _ h1))
 cases h2:Nat.beq (a.g1y&&&b.g0y) 0
 · exact A5 (A4 (A5 (bn _ h2)))
 cases h3:Nat.beq (a.g0x&&&b.g1x) 0
 · exact A5 (A4 (A4 (A5 (bn _ h3))))
 cases h4:Nat.beq (a.g0y&&&b.g1y) 0
 · exact A5 (A4 (A4 (A4 (bn _ h4))))
 rw[h1,h2,h3,h4] at d;simp only[B4] at d
 cases h5:Nat.beq (a.g1x&&&b.g1x) 0
 · rw[h5] at d;simp only[B3] at d
   cases h7:Nat.beq (a.g0x&&&b.g0x) 0
   · exact A4 ⟨A5 (bn _ h5),A5 (bn _ h7)⟩
   cases h8:Nat.beq (a.g0y&&&b.g0y) 0
   · exact A4 ⟨A5 (bn _ h5),A4 (bn _ h8)⟩
   rw[h7,h8] at d;simp at d
 · cases h6:Nat.beq (a.g1y&&&b.g1y) 0
   · rw[h5,h6] at d;simp only[B4,B3] at d
     cases h7:Nat.beq (a.g0x&&&b.g0x) 0
     · exact A4 ⟨A4 (bn _ h6),A5 (bn _ h7)⟩
     cases h8:Nat.beq (a.g0y&&&b.g0y) 0
     · exact A4 ⟨A4 (bn _ h6),A4 (bn _ h8)⟩
     rw[h7,h8] at d;simp at d
   · rw[h5,h6] at d;simp at d
lemma v7 {k t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S){a b:W}(d:a∈v)(hb:b∈v)(f:e9 (ib (d7 true l v) a) (ib (d7 true l v) b)=true) : kt NN m T S a.s b.s:=by
 rcases cc f with (h|h|h|h)|⟨h1|h1,h2|h2⟩
 · exact A5 (d9 X e d hb (va:=true) (vb:=false) h)
 · exact A5 (e4 X e d hb (va:=true) (vb:=false) h)
 · exact A4 (A5 (d9 X e d hb (va:=false) (vb:=true) h))
 · exact A4 (A5 (e4 X e d hb (va:=false) (vb:=true) h))
 · exact A4 (A4 ⟨d9 X e d hb (va:=true) (vb:=true) h1,d9 X e d hb (va:=false) (vb:=false) h2⟩)
 · exact A4 (A4 ⟨d9 X e d hb (va:=true) (vb:=true) h1,e4 X e d hb (va:=false) (vb:=false) h2⟩)
 · exact A4 (A4 ⟨e4 X e d hb (va:=true) (vb:=true) h1,d9 X e d hb (va:=false) (vb:=false) h2⟩)
 · exact A4 (A4 ⟨e4 X e d hb (va:=true) (vb:=true) h1,e4 X e d hb (va:=false) (vb:=false) h2⟩)
lemma ds {k t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S){a b:W}(d:a∈v)(hb:b∈v)(f:e9 (ib (d7 true l v) a) (w4 (ib (d7 true l v) b))=true):Cf NN m T S a.s b.s true:=by
 rcases cc f with (h|h|h|h)|⟨h1|h1,h2|h2⟩
 · exact A5 (d9 X e d hb (va:=true) (vb:=true) h)
 · exact A5 (e4 X e d hb (va:=true) (vb:=true) h)
 · exact A4 (A5 (d9 X e d hb (va:=false) (vb:=false) h))
 · exact A4 (A5 (e4 X e d hb (va:=false) (vb:=false) h))
 · exact A4 (A4 ⟨d9 X e d hb (va:=true) (vb:=false) h1,d9 X e d hb (va:=false) (vb:=true) h2⟩)
 · exact A4 (A4 ⟨d9 X e d hb (va:=true) (vb:=false) h1,e4 X e d hb (va:=false) (vb:=true) h2⟩)
 · exact A4 (A4 ⟨e4 X e d hb (va:=true) (vb:=false) h1,d9 X e d hb (va:=false) (vb:=true) h2⟩)
 · exact A4 (A4 ⟨e4 X e d hb (va:=true) (vb:=false) h1,e4 X e d hb (va:=false) (vb:=true) h2⟩)
lemma mu {k k' t z:ℕ}{v:Y W}{S:I ℕ}(j:StOk P T l k t z v S)(hm:Min R m T k' t S)(ht:0< t) : ∃ f:ℕ->ℕ,(∀ w∈v.filter (d5 (d7 true l v)),f w.s< k'+1 - t - S.card) ∧ ∀ a∈v.filter (d5 (d7 true l v)),∀ b∈v.filter (d5 (d7 true l v)),a.s≠b.s -> vk (ib (d7 true l v) a) (ib (d7 true l v) b)=true->f a.s≠f b.s:=by
 obtain⟨f,σ,h⟩:=lb (N:=NN) hm.1 hm.2 ht
 have hb:∀ {w},w∈v.filter (d5 (d7 true l v))->w∈v∧w.s∈S∧fe NN m T S w.s:=λ hw =>
  ⟨F2 hw,j.rep.mem.2 ⟨_,F2 hw,rfl⟩,g3 X j (F2 hw) (C6.1 hw).2⟩
 refine⟨f,λ w hw=>(h _ (hb hw).2.1 (hb hw).2.2).1,λ a ha b hb' hab hc hf=>?_⟩;obtain⟨d,n,ba⟩:=hb ha;obtain⟨e,u,bb⟩:=hb hb';simp only[vk,A8] at hc;have q:=(h _ n ba).2 _ u hab bb hf;have h2:=(q true (ds X j d e hc.2)).1;rw[(q false (v7 X j d e hc.1)).1] at h2;simp at h2
lemma gb {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(e:a∈v)(hb:b∈v){pa pb:J}(n:l6 ((bif pa then Nat.land a.sp0 (d7 true l v) else Nat.land a.spN (d7 true l v))+AA) ((bif pb then Nat.land b.sp0 (d7 true l v) else Nat.land b.spN (d7 true l v))+AA)=true) : Ht NN m T true S a.s b.s:=by
 obtain⟨⟨s,f,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=ai n
 have h:∀ i,(bif pa then Nat.land a.sp0 (d7 true l v) else Nat.land a.spN (d7 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases pa with
  | true=>exact(X.lg i (e5 d.rep e (d.spok a e) hi).1).2
  | false=>exact(X.lg i (e6 d.rep e (d.spok a e) hi).1).2
 have j:∀ i,(bif pb then Nat.land b.sp0 (d7 true l v) else Nat.land b.spN (d7 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases pb with
  | true=>exact(X.lg i (e5 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (e6 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨i1,a1,a2,a3⟩:=c7 k9 h f x1;obtain⟨i2,b1,b2,b3⟩:=c7 k9 j f x2;obtain⟨j1,c1,c2,c3⟩:=c7 l0 h hs2 y1;obtain⟨j2,d1,d2,d3⟩:=c7 l0 j hs2 y2
 have qa:∀ {i},(bif pa then Nat.land a.sp0 (d7 true l v) else Nat.land a.spN (d7 true l v)).testBit i=true ->
   l.testBit i=true∧Uq NN true S a.s i∧a.s.testBit i=pa:=by
  intro i hi;cases pa with
  | true=>obtain⟨l1,u1,p1,_⟩:=e5 d.rep e (d.spok a e) hi;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=e6 d.rep e (d.spok a e) hi;exact⟨l1,u1,p1⟩
 have qb:∀ {i},(bif pb then Nat.land b.sp0 (d7 true l v) else Nat.land b.spN (d7 true l v)).testBit i=true ->
   l.testBit i=true∧Uq NN true S b.s i∧b.s.testBit i=pb:=by
  intro i hi;cases pb with
  | true=>obtain⟨l1,u1,p1,_⟩:=e5 d.rep hb (d.spok b hb) hi;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=e6 d.rep hb (d.spok b hb) hi;exact⟨l1,u1,p1⟩
 obtain⟨l1,u1,p1⟩:=qa a3;obtain⟨l2,u2,p2⟩:=qb b3;obtain⟨l3,u3,p3⟩:=qa c3;obtain⟨l4,u4,p4⟩:=qb d3;refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').1 _ _ ⟨s,f,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
omit X in
lemma lr (f e:ℕ):nd (i6 f) (i6 e)=l6 f e:=by
 have ex:(f&&&HX)&&&(e&&&HX)=(f&&&HX)&&&e:=by rw[<-F6,Nat.and_right_comm f HX e,F6,H9,Nat.and_right_comm]
 have ey:(f&&&HY)&&&(e&&&HY)=(f&&&e)&&&HY:=by rw[<-F6,Nat.and_right_comm f HY e,F6,H9]
 unfold nd i6 l6;simp only[nl];rw[ex,ey]
omit X in
lemma aj {f:ℕ}{m:Y ℕ}(h:∀ e∈m,l6 f e=false) : s0 (i6 f) (m.map i6)=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>change(@Bool.rec (λ_=>J) (s0 (i6 f) (m.map i6)) true (nd (i6 f) (i6 e)):J)=false;rw[bR,lr,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
omit X in
lemma w5 {l o:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : b4 o v 1=k6 l o v:=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  have hw:=e w (by simp);have d:∀ u∈v,SpOk l u:=λ u hu=>e u (by simp[hu]);have hb:d5 o w=f8 l o w:=s6 hw;rw[s5,D4];change _=(@Bool.rec (λ_=>J) (k6 l o v) true (f8 l o w):J);rw[bR,<-hb]
  cases f:d5 o w
  · simp only[B3,G6,ite_false];rw[<-ih d,s5]
  · simp only[B4,ite_true,H0,F9];omega
omit X in
lemma cj {o:ℕ}{v:Y W}{m:Y ℕ}(h:v.Pairwise (λ a b => ∀ pa pb:J,l6 ((bif pa then Nat.land a.sp0 o else Nat.land a.spN o)+AA) ((bif pb then Nat.land b.sp0 o else Nat.land b.spN o)+AA)=false))(n:∀ f∈m,∀ w∈v,∀ p:J,l6 ((bif p then Nat.land w.sp0 o else Nat.land w.spN o)+AA) f=false) : s9 o v (m.map i6)=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[C2] at h
  change(@Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (s9 o v (i6 (Nat.add (Nat.land w.spN o) AA) :: i6 (Nat.add (Nat.land w.sp0 o) AA) :: m.map i6)) true (s0 (i6 (Nat.add (Nat.land w.spN o) AA)) (m.map i6)))
     (s9 o v (i6 (Nat.add (Nat.land w.sp0 o) AA) :: m.map i6)) (Nat.beq (Nat.land w.spN o) 0))
    true (s0 (i6 (Nat.add (Nat.land w.sp0 o) AA)) (m.map i6)))
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) (s9 o v (i6 (Nat.add (Nat.land w.spN o) AA) :: m.map i6)) true (s0 (i6 (Nat.add (Nat.land w.spN o) AA)) (m.map i6)))
    (s9 o v (m.map i6)) (Nat.beq (Nat.land w.spN o) 0))
   (Nat.beq (Nat.land w.sp0 o) 0):J)=false
  have j:s0 (i6 (Nat.add (Nat.land w.sp0 o) AA)) (m.map i6)=false :=aj λ f hf=>n f hf w (by simp) true
  have k:s0 (i6 (Nat.add (Nat.land w.spN o) AA)) (m.map i6)=false :=aj λ f hf=>n f hf w (by simp) false
  have d:∀ (p0:J) (m':Y ℕ),
    (∀ f∈m',∀ u∈v,∀ p:J,l6 ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false) ->
    ∀ f∈((bif p0 then Nat.land w.sp0 o else Nat.land w.spN o)+AA) :: m',
    ∀ u∈v,∀ p:J,l6 ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false:=by
   intro p0 m' hm' f hf u hu p;simp only[A2] at hf
   rcases hf with rfl|hf
   · rw[l7];exact h.1 u hu p0 p
   · exact hm' f hf u hu p
  have e:∀ f∈m,∀ u∈v,∀ p:J,l6 ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false :=λ f hf u hu p=>n f hf u (by simp[hu]) p
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0
  · simp only[j,k];exact ih h.2 (d false _ (d true m e))
  · simp only[j];exact ih h.2 (d true m e)
  · simp only[k];exact ih h.2 (d false m e)
  · exact ih h.2 e
omit X in
lemma am {α β:Type}(f:α->β)(d:Y α):ls f d=d.map f:=by
 induction d with
 | nil=>rfl
 | cons x r ih=>change f x :: ls f r=_;rw[ih];rfl
omit X in
lemma vz {α:Type}(p:α->J)(d:Y α):zw p d=d.any p:=by
 induction d with
 | nil=>rfl
 | cons x r ih=>change(p x||zw p r)=_;rw[ih];rfl
omit X in
lemma aa0 (l:ℕ)(d:Y (W × ℕ)):ng l d=Nat.xor l (twL (d.map (λ x=>g5 x.1 x.2))):=by unfold ng;rw[am]
omit X in
lemma kn (l:ℕ)(d:Y (W × ℕ)) : gj l d=d.map (λ x=>(x.1,aa3 x.1 x.2 (Nat.land (g5 x.1 x.2) (ng l d)))):=by unfold gj;simp only[am]
omit X in
lemma wy (l:ℕ)(d:Y (W × ℕ)):ml l d=(!Nat.beq (vd (d.map (λ x=>g5 x.1 x.2))) l || d.any (λ x=>!Nat.beq (Nat.land (Nat.land (g5 x.1 x.2) (ng l d)) x.1.sp0) 0 && !Nat.beq (Nat.land (Nat.land (g5 x.1 x.2) (ng l d)) x.1.spN) 0)):=by unfold ml;simp only[am,vz]
omit X in
lemma eu (w:W)(p:ℕ):(p=1∧g5 w p=w.sp0)∨(p=2∧g5 w p=w.spN) ∨ (p≠1∧p≠2∧g5 w p=Nat.lor w.sp0 w.spN):=by
 rcases (show p=1∨p=2∨(p≠1∧p≠2) by omega) with rfl|rfl|⟨hp1,hp2⟩
 · exact A5 ⟨rfl,rfl⟩
 · exact A4 (A5 ⟨rfl,rfl⟩)
 · have e1:Nat.beq p 1=false:=E0.2 (λ e=>hp1 (B2 e));have e2:Nat.beq p 2=false:=E0.2 (λ e=>hp2 (B2 e));refine A4 (A4 ⟨hp1,hp2,?_⟩);unfold g5;rw[e1,e2]
omit X in
lemma et {l:ℕ}{w:W}(d:SpOk l w)(p i:ℕ)(h:(g5 w p).testBit i=true) : l.testBit i=true∧(p=1->c8 NN true w.s i=true)∧(p=2->c8 NN false w.s i=true):=by
 have h0:=p5 d i;have hN:=u6 d i
 rcases eu w p with ⟨rfl,e⟩|⟨rfl,e⟩|⟨hp1,hp2,e⟩<;>rw[e] at h
 · rw[h0] at h;simp only[A8,D6] at h;exact⟨h.1.1,λ_=>by simp[c8,h.1.2,h.2],λ e=>by simp at e⟩
 · rw[hN] at h;simp only[A8,D6] at h;exact⟨h.1.1,λ e=>by simp at e,λ_=>by simp[c8,h.1.2,h.2]⟩
 · rw[no,D1] at h;refine⟨?_,λ e=>absurd e hp1,λ e=>absurd e hp2⟩
   rcases Bool.or_eq_true_iff.1 h with h|h
   · rw[h0] at h;simp only[A8] at h;exact h.1.1
   · rw[hN] at h;simp only[A8] at h;exact h.1.1
omit X in
lemma pf {l:ℕ}{w:W}(h:SpOk l w){p i:ℕ}{b:J}(j:(p=1->b=true)∧(p=2->b=false))(d:l.testBit i=true)(f:c8 NN b w.s i=true):(g5 w p).testBit i=true:=by
 have h0:=p5 h i;have hN:=u6 h i
 cases b<;>simp only[c8,B4,B3,A8,D6] at f <;>
  rcases eu w p with ⟨rfl,e⟩|⟨rfl,e⟩|⟨hp1,hp2,e⟩<;>rw[e]
 · simp at j
 · rw[hN,d,f.1,f.2];rfl
 · rw[no,D1,hN,d,f.1,f.2];simp
 · rw[h0,d,f.1,f.2];rfl
 · simp at j
 · rw[no,D1,h0,d,f.1,f.2];simp
omit X in
lemma ie (d:Y ℕ)(i:ℕ):(vd d).testBit i=true ↔ ∃ x∈d,x.testBit i=true:=by
 induction d with
 | nil=>simp[vd]
 | cons x r ih =>change(Nat.lor x (vd r)).testBit i=true ↔ _;rw[no,D1,F1,ih];simp
omit X in
lemma xk (d:Y ℕ)(i:ℕ)(h:(twL d).testBit i=false) : d.Pairwise (λ a b=>¬ (a.testBit i=true∧b.testBit i=true)):=by
 induction d with
 | nil=>simp
 | cons x r ih =>change(Nat.lor (Nat.land x (vd r)) (twL r)).testBit i=false at h;rw[no,D1,Bool.or_eq_false_iff,nl,A7] at h;rw[C2];refine⟨λ b hb hh=>?_,ih h.2⟩;have:(vd r).testBit i=true:=(ie r i).2 ⟨b,hb,hh.2⟩;rw[hh.1,this] at h;simp at h
omit X in
lemma kj {o:ℕ}{d:Y (W × ℕ)}{m:Y ℕ}(e:d.Pairwise (λ a b=>l6 (Nat.add (Nat.land (g5 b.1 b.2) o) AA) (Nat.add (Nat.land (g5 a.1 a.2) o) AA)=false))(h:∀ f∈m,∀ x∈d,l6 f (Nat.add (Nat.land (g5 x.1 x.2) o) AA)=false) : gh o d m=false:=by
 induction d generalizing m with
 | nil=>rfl
 | cons x d ih =>
  rw[C2] at e
  change @Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J) (gh o d (Nat.add (Nat.land (g5 x.1 x.2) o) AA :: m)) true
    (n8 (Nat.add (Nat.land (g5 x.1 x.2) o) AA) m))
   (gh o d m) (Nat.beq (Nat.land (g5 x.1 x.2) o) 0)=false
  cases Nat.beq (Nat.land (g5 x.1 x.2) o) 0 with
  | true=>exact ih e.2 (λ f hf u hu'=>h f hf u (by simp[hu']))
  | false =>
   rw[y9 (λ f hf=>by rw[l7];exact h f hf x (by simp))]
   exact ih e.2 (λ f hf u hu'=>by
    simp only[A2] at hf
    rcases hf with rfl|hf
    · rw[l7];exact e.1 u hu'
    · exact h f hf u (by simp[hu']))
lemma x4 {π:ℕ->J}{k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){f:Y (W × ℕ)}(hf:f.map Prod.fst=v)(hc:∀ x∈f,(x.2=1->π x.1.s=true)∧(x.2=2->π x.1.s=false))(h0:∀ i,Lg NN m T i->∃ w∈S,c8 NN (π w) w i=true){x:W × ℕ}(hx:x∈f){i:ℕ}(hi:(Nat.land (g5 x.1 x.2) (ng l f)).testBit i=true) : l.testBit i=true∧fm NN π S x.1.s i:=by
 have h4:∀ y∈f,y.1∈v:=λ y hy=>by rw[<-hf];exact C0 hy
 have h1:∀ y∈f,SpOk l y.1:=λ y hy=>hs.spok _ (h4 y hy);rw[nl,A7,A8] at hi;obtain⟨e,-,-⟩:=et (h1 x hx) _ _ hi.1
 have h6:(twL (f.map (λ x=>g5 x.1 x.2))).testBit i=false:=by have h2:=hi.2;rw[aa0] at h2;rw[nx,B6,e] at h2;simpa using h2
 have h5:=D9.1 (xk _ i h6)
 have h9:Std.Symm (λ a b:W × ℕ=>¬ ((g5 a.1 a.2).testBit i=true∧(g5 b.1 b.2).testBit i=true)) :=⟨λ a b h h'=>h ⟨h'.2,h'.1⟩⟩
 have j:∀ c∈S,c8 NN (π c) c i=true->∃ y∈f,y.1.s=c∧(g5 y.1 y.2).testBit i=true:=by intro c hcS hcp;obtain⟨w,hw,rfl⟩:=hs.rep.mem.1 hcS;rw[<-hf] at hw;obtain⟨y,hy,rfl⟩:=D3.1 hw;exact⟨y,hy,rfl,pf (h1 y hy) (hc y hy) e hcp⟩
 have d:∀ y∈f,(g5 y.1 y.2).testBit i=true->y=x:=by intro y hy u;by_contra hne;exact h5.forall hy hx hne ⟨u,hi.1⟩
 obtain⟨w0,h7,n⟩:=h0 i (X.lg i e).1;obtain⟨y0,h8,e0,h3⟩:=j w0 h7 n;have:=d y0 h8 h3;subst this;refine⟨e,by rw[<-e0] at n;exact n,λ c hcS hne=>?_⟩;by_contra hcp;rw[E5] at hcp;obtain⟨y,hy,ey,u⟩:=j c hcS hcp;exact hne (by rw[<-ey,d y hy u])
lemma er {π:ℕ->J}{k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){h:Y (W × ℕ)}(n:h.map Prod.fst=v)(hc:∀ x∈h,(x.2=1->π x.1.s=true)∧(x.2=2->π x.1.s=false))(d:∀ i,Lg NN m T i->∃ w∈S,c8 NN (π w) w i=true):ml l h=false:=by
 have h1:∀ y∈h,y.1∈v:=λ y hy=>by rw[<-n];exact C0 hy
 have f:∀ y∈h,SpOk l y.1:=λ y hy=>hs.spok _ (h1 y hy)
 have h0:vd (h.map (λ x=>g5 x.1 x.2))=l:=by
  apply A9;intro i
  cases e:l.testBit i with
  | false =>
   cases hb:(vd (h.map (λ x=>g5 x.1 x.2))).testBit i with
   | false=>rfl
   | true =>obtain⟨u,hu,h3⟩:=(ie _ i).1 hb;obtain⟨y,hy,rfl⟩:=D3.1 hu;rw[(et (f y hy) _ _ h3).1] at e;simp at e
  | true =>obtain⟨w0,h4,h2⟩:=d i (X.lg i e).1;obtain⟨w,hw,rfl⟩:=hs.rep.mem.1 h4;rw[<-n] at hw;obtain⟨y,hy,rfl⟩:=D3.1 hw;exact(ie _ i).2 ⟨_,C0 hy,pf (f y hy) (hc y hy) e h2⟩
 rw[wy];rw[h0,show Nat.beq l l=true from E8 l,K1,Bool.false_or,List.any_eq_false];intro x hx hb;simp only[A8,D6] at hb;obtain⟨i,hi⟩:=C9 (J4 hb.1);obtain⟨j,hj⟩:=C9 (J4 hb.2);rw[nl,A7] at hi hj;simp only[A8] at hi hj;have u1:=(x4 X hs n hc d hx hi.1).2.1;have u2:=(x4 X hs n hc d hx hj.1).2.1;have b1:=g8 u1;have b2:=g8 u2;rw[p5 (f x hx)] at hi;rw[u6 (f x hx)] at hj;simp only[A8,D6] at hi hj;rw[hi.2.1.2] at b1;rw[hj.2.1.2] at b2;rw[<-b1] at b2;simp at b2
lemma mn {π:ℕ->J}{k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){h:Y (W × ℕ)}(u:h.map Prod.fst=v)(n:∀ x∈h,(x.2=1->π x.1.s=true)∧(x.2=2->π x.1.s=false))(d:∀ i,Lg NN m T i->∃ w∈S,c8 NN (π w) w i=true) : ∀ y∈gj l h,(y.2=1->π y.1.s=true)∧(y.2=2->π y.1.s=false):=by
 have h3:∀ y∈h,y.1∈v:=λ y hy=>by rw[<-u];exact C0 hy
 have j:∀ y∈h,SpOk l y.1:=λ y hy=>hs.spok _ (h3 y hy);intro y hy;rw[kn] at hy;obtain⟨x,hx,rfl⟩:=D3.1 hy;simp only;unfold aa3
 cases h0:Nat.beq x.2 0 with
 | false=>exact n x hx
 | true =>
  dsimp only
  cases h1:Nat.beq (Nat.land (Nat.land (g5 x.1 x.2) (ng l h)) x.1.sp0) 0 with
  | false =>
   dsimp only;refine⟨λ_=>?_,λ e=>by simp at e⟩
   have f:=J4 h1;obtain⟨i,hi⟩:=C9 f;rw[nl,A7,A8] at hi;have b1:=g8 (x4 X hs u n d hx hi.1).2.1;rw[p5 (j x hx)] at hi;simp only[A8,D6] at hi;rw[hi.2.1.2] at b1;exact b1.symm
  | true =>
   dsimp only
   cases h2:Nat.beq (Nat.land (Nat.land (g5 x.1 x.2) (ng l h)) x.1.spN) 0 with
   | true=>dsimp only;exact⟨λ e=>by simp at e,λ e=>by simp at e⟩
   | false =>
    dsimp only;refine⟨λ e=>by simp at e,λ_=>?_⟩
    have f:=J4 h2;obtain⟨i,hi⟩:=C9 f;rw[nl,A7,A8] at hi;have b1:=g8 (x4 X hs u n d hx hi.1).2.1;rw[u6 (j x hx)] at hi;simp only[A8,D6] at hi;rw[hi.2.1.2] at b1;exact b1.symm
lemma ug {π:ℕ->J}{k t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S){f:Y (W × ℕ)}(u:f.map Prod.fst=v)(hc:∀ x∈f,(x.2=1->π x.1.s=true)∧(x.2=2->π x.1.s=false))(d:∀ i,Lg NN m T i->∃ w∈S,c8 NN (π w) w i=true)(j:∀ {i1 i2 j1 j2 a b:ℕ},Lg NN m T i1->Lg NN m T i2->Lg NN m T j1->Lg NN m T j2 -> a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2)) -> fm NN π S a i1->fm NN π S b i2->fm NN π S a j1->fm NN π S b j2->False) : gh (ng l f) f []=false:=by
 have h:∀ y∈f,y.1∈v:=λ y hy=>by rw[<-u];exact C0 hy
 apply kj _ (by simp)
 have h0:f.Pairwise (λ a b=>a.1.s≠b.1.s):=by have h1:=e.rep.1;rw[<-u,List.map_map] at h1;exact D9.1 h1
 refine h0.imp_of_mem λ{a b} ha hb' hab=>?_;by_contra hhit;rw[E5] at hhit;obtain⟨⟨s,n,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=ai hhit
 have hu:∀ y∈f,∀ i,(Nat.land (g5 y.1 y.2) (ng l f)).testBit i=true->AA.testBit i=true:=by intro y hy i hi;rw[nl,A7,A8] at hi;exact(X.lg i (et (e.spok _ (h y hy)) _ _ hi.1).1).2
 obtain⟨i2,b1,b2,b3⟩:=c7 k9 (hu b hb') n x1;obtain⟨i1,a1,a2,a3⟩:=c7 k9 (hu a ha) n x2;obtain⟨j2,d1,d2,d3⟩:=c7 l0 (hu b hb') hs2 y1;obtain⟨j1,c1,c2,c3⟩:=c7 l0 (hu a ha) hs2 y2;obtain⟨l1,u1⟩:=x4 X e u hc d ha a3;obtain⟨l2,u2⟩:=x4 X e u hc d hb' b3;obtain⟨l3,u3⟩:=x4 X e u hc d ha c3;obtain⟨l4,u4⟩:=x4 X e u hc d hb' d3
 have g1:∀ w∈S,w.testBit i1=w.testBit i2:=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').1 _ _ ⟨s,n,a1,a2,b1,b2⟩ l1 l2
 have g2:∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
 exact j (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
  (e.rep.mem.2 ⟨a.1,h a ha,rfl⟩) (e.rep.mem.2 ⟨b.1,h b hb',rfl⟩) hab g1 g2 u1 u2 u3 u4
lemma ad8 {t k k' z:ℕ}{v:Y W}{S:I ℕ}(j:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k)(hn:v.length+t=k+1):wh l 4 (ls (λ w=>(w,0)) v)=false:=by
 have h1:=hm.size;have u:=j.rep.card;have f:S.card+t=k'+1:=by omega
 obtain⟨π,d,h⟩:=br (N:=NN) hm.1 hm.2 f
 suffices H:∀ n (vp:Y (W × ℕ)),vp.map Prod.fst=v ->
   (∀ x∈vp,(x.2=1->π x.1.s=true)∧(x.2=2->π x.1.s=false))->wh l n vp=false by
  refine H 4 _ (by rw[am];simp[Function.comp_def]) ?_;intro x hx;rw[am] at hx;simp only[D3] at hx;obtain⟨w,_,rfl⟩:=hx;exact⟨λ e=>by simp at e,λ e=>by simp at e⟩
 intro n
 induction n with
 | zero =>intro vp hf hc;change(ml l vp||gh (ng l vp) vp [])=false;rw[er X j hf hc d,ug X j hf hc d h];rfl
 | succ n ih =>
  intro vp hf hc;change(ml l vp||wh l n (gj l vp))=false;have h0:(gj l vp).map Prod.fst=v:=by rw[<-hf,kn];simp[Function.comp_def]
  rw[er X j hf hc d,ih _ h0 (mn X j hf hc d)];rfl
lemma m4 {k k' t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k) : ∃ y,(∀ F:ℕ->J,iw t l (k+1 - t) v F=F y)∧(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):=by
 have hsz:=hm.size;have hcard:=hs.rep.card;let d:=pos' t;let o:=d7 d l v;let v':=v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0));let F0:W->ℕ:=λ w=>ce d l o w;have n:v'.Sublist v:=F3
 have a3:∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k'+1∧(∀ a∈S,f a≤ x) ∧
   v'.Pairwise (λ a b=>l6 (F0 a) (F0 b)=true->f a.s≠f b.s):=by
  obtain⟨x,f,q1,q2,q3⟩:=jd (N:=NN) (e:=d) hm.1 hm.2 (by
   rcases H2 t with h|h;exact A4 h;exact A5 (by simp[d,pos',h]))
  have c3:v.Pairwise (λ a b=>a.s≠b.s):=D9.1 hs.rep.1;refine⟨x,f,q1,q2,(c3.sublist n).imp_of_mem λ{a b} ha hb hab hh=>?_⟩;exact q3 a.s (hs.rep.mem.2 ⟨a,n.subset ha,rfl⟩) b.s (hs.rep.mem.2 ⟨b,n.subset hb,rfl⟩) hab (ta X hs (n.subset ha) (n.subset hb) hh)
 let o1:=d7 true l v;let vb:=v.filter (d5 o1);let FB:W->BV:=ib o1;have u:vb.Sublist v:=F3
 have u0:∀ {x:J},(d&&x)=true->0< t∧o=o1:=by
  intro x hx;have h9:d=true:=by simp only[A8] at hx;exact hx.1
  exact⟨by revert h9;dsimp only[d,pos'];simp,by dsimp only[o,o1];rw[h9]⟩
 have a1:t=1->∃ (x:ℕ) (f:ℕ->ℕ),S.card+x=k'∧(∀ w∈vb,f w.s< x) ∧
   vb.Pairwise (λ a b=>e9 (FB a) (FB b)=true->f a.s≠f b.s):=by
  rintro rfl;obtain⟨x,f,q1,q2,q3⟩:=yk (N:=NN) hm.1 hm.2;have c3:v.Pairwise (λ a b=>a.s≠b.s):=D9.1 hs.rep.1;refine⟨x,f,q1,λ w hw=>?_,(c3.sublist u).imp_of_mem λ{a b} ha hb hab hc=>?_⟩
  · have hwv:=u.subset hw;have hwb:d5 o1 w=true:=(C6.1 hw).2;exact q2 w.s (hs.rep.mem.2 ⟨w,hwv,rfl⟩) (g3 X hs hwv hwb)
  · have q4:=u.subset ha;have q5:=u.subset hb
    exact q3 a.s (hs.rep.mem.2 ⟨a,q4,rfl⟩) b.s (hs.rep.mem.2 ⟨b,q5,rfl⟩) hab
     (g3 X hs q4 (C6.1 ha).2) (g3 X hs q5 (C6.1 hb).2)
     (v7 X hs q4 q5 hc)
 have e:∀ F:ℕ->J,iw t l (k+1 - t) v F =
   bif Nat.beq v.length (k+1 - t) then (bif (pos' t&&b4 o v 1) then false else (bif z7 (pos' t) o v [] then false else V41 (pos' t) l v (F 0))) else
   (bif Nat.beq (v.length+1) (k+1 - t) then
    (bif Nat.beq t 1 then
     ((λ bs=>@List.rec _ (λ_=>J) (aq true o v F)
      (λ_ t1 _=>@List.rec _ (λ_=>J)
       (bif s9 o v [] then false else F 0)
       (λ_ _ _=>bif rz bs then false else (bif s9 o v [] then false else F 1)) t1) bs) (b5 o v))
    else (bif (d&&b4 o v 1) then (bif s9 o v [] then false else V4C o v (aq d o v F)) else aq d o v F)) else
   (bif Nat.beq (v.length+2) (k+1 - t) then
    (bif Nat.ble 3 v.length then
     (bif (bif Nat.beq t 1 then (bif b4 o v 3 then (bif sb (b5 o v) [] then false else true) else false) else (bif (d&&b4 o v 3) then (bif kw vk (b5 o v) [] then false else true) else false)) then false else
      (bif Nat.ble 4 v.length then (bif ss (v'.map F0) then false else F 0) else F 0))
    else F 0) else
   (bif Nat.beq (v.length+3) (k+1 - t) then
    (bif Nat.ble 4 v.length then
     (bif (bif Nat.beq t 1 then (bif b4 o v 4 then mw (b5 o v) else false) else (bif (d&&b4 o v 4) then je vk (b5 o v) else false)) then false else
      (bif Nat.ble 5 v.length then (bif su (v'.map F0) then false else F 0) else F 0))
    else F 0) else
   (bif Nat.beq (v.length+4) (k+1 - t) then (bif Nat.ble 6 v.length then (bif vl (v'.map F0) then false else F 0) else F 0) else F 0)))):=by
  intro F;have z2:pos t=pos' t:=by cases t<;>simp[pos,pos']
  unfold iw;rw[z2,f4 X hs hm hk];unfold af8;simp only[z2,qc hs.spok,cf hs.spok,bR,n9];rfl
 cases h1:Nat.beq v.length (k+1 - t) with
 | true =>
  have h1':=B2 h1;have hr:=wx X hs hm hk (by omega)
  have y2:(pos' t&&b4 o v 1)=false:=by
   rw[w5 hs.spok]
   cases h9:pos' t with
   | false=>rfl
   | true=>rw[C3];exact gp X hs hm hk (by omega) h9
  have h41:∀ b,V41 (pos' t) l v b=b:=λ b=>by
   unfold V41;rw[ad8 X hs hm hk (by omega)];cases pos' t<;>rfl
  exact⟨0,λ F=>by rw[e,h1,y2,hr,h41];rfl,A5 rfl⟩
 | false =>
  cases h2:Nat.beq (v.length+1) (k+1 - t) with
  | true =>
   have h2':=B2 h2
   have a4:∃ y,(∀ F:ℕ->J,aq d o v F=F y) ∧
     (y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):=by
    have c0:∀ F:ℕ->J,aq d o v F =
      (bif bh (v'.map F0) then (bif (pos' t&&b4 o v 2) then F 1 else F 0) else
       (λ r=>bif Nat.beq r 0 then false else bif Nat.beq r 1 then (bif (pos' t&&b4 o v 2) then F 1 else F 0) else F 1) (jc (v'.map F0) [])):=by
     intro F;unfold aq;simp only[cf hs.spok,bR];rfl
    cases q7:bh (v'.map F0) with
    | true =>
     cases hg:(pos' t&&b4 o v 2) with
     | false=>exact⟨0,λ F=>by rw[c0,q7,hg];rfl,A5 rfl⟩
     | true =>
      obtain⟨h9,v2⟩:pos' t=true∧b4 o v 2=true:=by simpa using hg
      exact⟨1,λ F=>by rw[c0,q7,hg];rfl,A4 ⟨rfl,by omega,bl X hs hm (by omega) h9 (j9 hs.spok v2)⟩⟩
    | false =>
     obtain⟨x,f,q1,q2,q3⟩:=a3
     have c4:v'.Pairwise (λ a b=>l6 (F0 b) (F0 a)=true->f b.s≠f a.s) :=q3.imp λ h hh=>C8 (h (by rwa[l7]))
     have z1:(v'++[]).Nodup:=by simpa using hs.rep.nodup.sublist n
     obtain⟨cs,v3,h7⟩:=la (F0:=F0) (col:=f) v' [] [] (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega)
      ⟨[],List.Forall₂.nil,List.nodup_nil,by simp⟩ z1 (by simp) c4
     cases u3:g9 cs false with
     | true =>
      cases hg:(pos' t&&b4 o v 2) with
      | false=>exact⟨0,λ F=>by rw[c0,q7,h7,u3,hg];rfl,A5 rfl⟩
      | true =>
       obtain⟨h9,v2⟩:pos' t=true∧b4 o v 2=true:=by simpa using hg
       exact⟨1,λ F=>by rw[c0,q7,h7,u3,hg];rfl,A4 ⟨rfl,by omega,bl X hs hm (by omega) h9 (j9 hs.spok v2)⟩⟩
     | false =>
      refine⟨1,λ F=>by rw[c0,q7,h7,u3];rfl,A4 ⟨rfl,by omega,tj hm (by omega) λ a ha=>?_⟩⟩
      obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 ha;obtain⟨ws,hcw,w2,z3⟩:=v3;obtain⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=dd cs ws false wa hcw w2 z3 (by simp) u3;have u1:p∈v:=n.subset (by simpa using hp);have u2:q∈v:=n.subset (by simpa using hq)
      exact⟨p.s,q.s,hs.rep.mem.2 ⟨p,u1,rfl⟩,hs.rep.mem.2 ⟨q,u2,rfl⟩,
       λ eq=>hpq (hs.rep.inj u1 u2 eq),λ eq=>hpw (hs.rep.inj u1 hwa eq),
       λ eq=>hqw (hs.rep.inj u2 hwa eq),ta X hs u1 u2 hh⟩
   cases q6:Nat.beq t 1 with
   | false =>
    obtain⟨y,c1,hy⟩:=a4
    have h4:(d&&b4 o v 1)=true->s9 o v []=false∧∀ b,V4C o v b=b:=by
     intro hb;obtain⟨h9,y1⟩:d=true∧b4 o v 1=true:=by simpa using hb
     have ht:0< t:=by revert h9;dsimp only[d,pos'];simp
     have h8:o=o1:=by dsimp only[o,o1];rw[h9]
     rw[h8,s5,F9] at y1;obtain⟨w0,g1⟩:=List.exists_mem_of_length_pos y1;have q0:w0∈v:=u.subset g1;have h6:fe NN m T S w0.s:=g3 X hs q0 (C6.1 g1).2
     have a2:S.card+t=k':=by by_contra hne;obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h6;have q8:=ci hm.1 hm.2 (by omega) li lj (hs.rep.mem.2 ⟨w0,q0,rfl⟩) ui uj;rw[pi,pj] at q8;simp at q8
     have hsig:vh (b5 o1 v) []=true:=by
      obtain⟨f,σ,x0⟩:=lb (N:=NN) hm.1 hm.2 ht;rw[g0];refine sd (σ:=σ) (λ_ _=>rfl) _ [] [] (by simp) (by simp) (((D9.1 hs.rep.1).sublist u).imp_of_mem λ{a b} ha hb hab=>?_);have q4:=u.subset ha;have q5:=u.subset hb;have ba:=g3 X hs q4 (C6.1 ha).2;have bb:=g3 X hs q5 (C6.1 hb).2;have hS:∀ {w},w∈v->w.s∈S:=λ hw=>hs.rep.mem.2 ⟨_,hw,rfl⟩;have q:=(x0 b.s (hS q5) bb).2 a.s (hS q4) (C8 hab) ba (by have:=(x0 b.s (hS q5) bb).1;have:=(x0 a.s (hS q4) ba).1;omega);refine⟨λ hc=>?_,λ hc=>?_⟩
      · have:=(q false (v7 X hs q5 q4 hc)).1;revert this;cases σ b.s<;>cases σ a.s<;>simp
      · have:=(q true (ds X hs q5 q4 hc)).1;revert this;cases σ b.s<;>cases σ a.s<;>simp
     rw[h8];refine⟨cj (m:=[]) ((D9.1 hs.rep.1).imp_of_mem λ{a b} ha hb hab pa pb=>?_) (by simp),λ_=>by unfold V4C;rw[hsig]⟩
     by_contra hh;rw[E5] at hh
     exact gl hm.1 ht hm.2 a2 (hs.rep.mem.2 ⟨w0,q0,rfl⟩) h6
      (hs.rep.mem.2 ⟨a,ha,rfl⟩) (hs.rep.mem.2 ⟨b,hb,rfl⟩) hab (gb X hs ha hb hh)
    refine⟨y,λ F=>?_,hy⟩;rw[e,h1,h2,q6]
    cases hb:(d&&b4 o v 1)
    · exact c1 F
    · rw[(h4 hb).1,(h4 hb).2];exact c1 F
   | true =>
    have h0:t=1:=B2 q6;have v4:d=true:=by dsimp only[d];rw[h0];rfl
    have h8:o=o1:=by dsimp only[o,o1];rw[v4]
    have g2:b5 o v=vb.map FB:=by rw[h8,g0]
    cases b0:vb with
    | nil =>obtain⟨y,c1,hy⟩:=a4;rw[v4] at c1;exact⟨y,λ F=>by rw[e,h1,h2,q6,g2,b0];exact c1 F,hy⟩
    | cons w0 wr =>
     have g1:w0∈vb:=by rw[b0];simp
     have q0:w0∈v:=u.subset g1;have h6:fe NN m T S w0.s:=g3 X hs q0 (C6.1 g1).2
     have a2:S.card+1=k':=by
      by_contra hne;have u4:S.card+t=k'+1:=by omega
      obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h6;have q8:=ci hm.1 hm.2 u4 li lj (hs.rep.mem.2 ⟨w0,q0,rfl⟩) ui uj;rw[pi,pj] at q8;simp at q8
     have v1:s9 o v []=false:=by
      rw[h8];have c3:v.Pairwise (λ a b=>a.s≠b.s):=D9.1 hs.rep.1;refine cj (m:=[]) ?_ (by simp);refine c3.imp_of_mem λ{a b} ha hb hab pa pb=>?_;by_contra hh;rw[E5] at hh;subst h0
      exact gl hm.1 (by omega) hm.2 a2 (hs.rep.mem.2 ⟨w0,q0,rfl⟩) h6
       (hs.rep.mem.2 ⟨a,ha,rfl⟩) (hs.rep.mem.2 ⟨b,hb,rfl⟩) hab (gb X hs ha hb hh)
     cases wr with
     | nil =>exact⟨0,λ F=>by rw[e,h1,h2,q6,g2,b0];simp[v1],A5 rfl⟩
     | cons w1 wr' =>
      obtain⟨x,f,q1,q2,q3⟩:=a1 h0
      have hEB:rz (b5 o v)=false:=by rw[h8,g0];exact fq (col:=f) (λ w hw=>by have:=q2 w hw;omega) q3
      have hb2:b4 o v 2=true:=by rw[h8,s5,F9];change 2≤ vb.length;rw[b0];simp
      have y0:f9 l (d7 (pos' t) l v) v false=true :=j9 hs.spok hb2
      exact⟨1,λ F=>by rw[e,h1,h2,q6];dsimp only;rw[g2,b0];simp only[B8];rw[<-B8,<-B8,<-b0,<-g2,hEB,v1];rfl,
       A4 ⟨rfl,by omega,bl X hs hm (by omega) v4 y0⟩⟩
  | false =>
   cases h3:Nat.beq (v.length+2) (k+1 - t) with
   | true =>
    have h3':=B2 h3;obtain⟨x,f,q1,q2,q3⟩:=a3;have c2:ss (v'.map F0)=false:=jf (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
    have x1:(bif Nat.beq t 1 then (bif b4 o v 3 then (bif sb (b5 o v) [] then false else true) else false) else (bif (d&&b4 o v 3) then (bif kw vk (b5 o v) [] then false else true) else false))=false:=by
     cases q6:Nat.beq t 1 with
     | false =>
      cases hb:(d&&b4 o v 3)
      · rfl
      obtain⟨fB,b2,b3⟩:=mu X hs hm (u0 hb).1
      have h7:kw vk (b5 o v) []=true:=by
       rw[(u0 hb).2,g0]
       exact ad _ [] [] (λ w hw=>by have:=b2 w hw;omega) (by simp) (by simp)
        (((D9.1 hs.rep.1).sublist u).imp_of_mem λ{a b} ha hb hab=>b3 b hb a ha (C8 hab))
      simp[h7]
     | true =>
      have h0:=B2 q6;have h8:o=o1:=by dsimp only[o,o1,d];rw[h0];rfl
      obtain⟨xB,fB,b1,b2,b3⟩:=a1 h0
      have h7:sb (b5 o v) []=true:=by rw[h8,g0];exact sc (col:=fB) (λ w hw=>by have:=b2 w hw;omega) b3
      simp[h7]
    exact⟨0,λ F=>by rw[e,h1,h2,h3,x1];cases Nat.ble 3 v.length<;>cases Nat.ble 4 v.length<;>simp[c2],A5 rfl⟩
   | false =>
    cases h4:Nat.beq (v.length+3) (k+1 - t) with
    | true =>
     have h4':=B2 h4;obtain⟨x,f,q1,q2,q3⟩:=a3;have c2:su (v'.map F0)=false:=jg (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
     have x2:(bif Nat.beq t 1 then (bif b4 o v 4 then mw (b5 o v) else false) else (bif (d&&b4 o v 4) then je vk (b5 o v) else false))=false:=by
      cases q6:Nat.beq t 1 with
      | false =>
       cases hb:(d&&b4 o v 4)
       · rfl
       obtain⟨fB,b2,b3⟩:=mu X hs hm (u0 hb).1;rw[(u0 hb).2,g0]
       exact fu (λ w hw=>by have:=b2 w hw;omega)
        (((D9.1 hs.rep.1).sublist u).imp_of_mem λ{a b} ha hb hab=>b3 a ha b hb hab)
      | true =>
       have h0:=B2 q6;have h8:o=o1:=by dsimp only[o,o1,d];rw[h0];rfl
       obtain⟨xB,fB,b1,b2,b3⟩:=a1 h0
       have z0:mw (b5 o v)=false:=by rw[h8,g0];exact fu (col:=fB) (λ w hw=>by have:=b2 w hw;omega) b3
       simp[z0]
     exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,x2];cases Nat.ble 4 v.length<;>cases Nat.ble 5 v.length<;>simp[c2],A5 rfl⟩
    | false =>
     cases h5:Nat.beq (v.length+4) (k+1 - t) with
     | true =>
      have h5':=B2 h5;obtain⟨x,f,q1,q2,q3⟩:=a3;have c2:vl (v'.map F0)=false:=sv (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
      exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,h5];cases Nat.ble 6 v.length<;>simp[c2],A5 rfl⟩
     | false=>exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,h5];rfl,A5 rfl⟩
lemma ad0 {t k u z:ℕ}{v:Y W}{S:I ℕ}{b:J}(n:StOk P T l k t z v S)(j:Live R m T u t S)(h:cv (pos' t) l v b=false):b=false:=by
 have e:Nat.beq (cov (pos' t) l v) l=true:=by
  rw[H7];apply A9;intro i
  cases d:l.testBit i with
  | false =>by_contra hc;obtain⟨w,_,hw⟩:=(j6 _ _ _ _).1 (by simpa using hc);rw[c5,d] at hw;simp at hw
  | true =>rw[j6];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i d;obtain⟨w,hw,f⟩:=j.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=n.rep.mem.1 hw;exact⟨w',hw',by rw[c5,d,f];rfl⟩
 simp only[cv,bR,e,cond_true] at h
 cases hp:pos' t<;>rw[hp] at h<;>simpa using h
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma dy {f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{a c:W}{d':J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(a3:S'.card≤ e)(hb:Bi R d' a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(hp:bm (s7 n e (xv f m g e (Nat.pred n) z v)) (bk d l (d7 d l v) a) (bk d l (d7 d l v) c)=false) : ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=d6 d' a c∨w∈v:=by
 subst hd hn;have q8:=hb.min hl hm.2;have a2:=hl.pos;have q5:=hb.fresh hl hm.2
 have q4:∀ w∈v,w.s≠(d6 d' a c).s:=λ w hw e=>q5 (by
  rw[<-n7,<-e];exact b6 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have h9:(d6 d' a c).s≠0:=λ e=>q5 (by rw[<-n7,e];simp[C]);have q0:(d6 d' a c).s≠m:=λ e=>q5 (by rw[<-n7,e];simp[C]);obtain⟨r0,a1,h6⟩:=ak (d6 d' a c) v q4;obtain⟨s1,s2,s3,s4⟩:=gi q4 a1 hs.rep.1 ha hc hb.1;have hp:=el (hs.spok a ha) (hs.spok c hc) hp d';generalize hoa:Nat.beq (rv (pos' t) d' l (d7 (pos' t) l v) a c) 0=da at hp;generalize hoc:Nat.beq (rv (pos' t) d' l (d7 (pos' t) l v) c a) 0=dc at hp
 have q3:∀ {x y:W},(∀ i,(Nat.land (sp (pos' t) l x.s) (d7 (pos' t) l v)).testBit i=true->bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) ->
   rv (pos' t) d' l (d7 (pos' t) l v) x y=0:=by
  intro x y hu;unfold rv;generalize Nat.land (sp (pos' t) l x.s) (d7 (pos' t) l v)=u at *
  cases d'
  · simp only[B3,nl,nx] at hu⊢
    apply A9;intro i;have:=hu i;rw[B6,A7];cases h1:u.testBit i<;>simp_all
  · simp only[B4,nl,rx] at hu⊢
    apply A9;intro i;have:=hu i;rw[A7,D0];cases h1:u.testBit i<;>simp_all
 have fa:a.s∉S'->da=true:=λ h=>by
  rw[<-hoa,q3 λ i hi=>df X hs.rep hb hl ha h hi];rfl
 have fc:c.s∉S'->dc=true:=λ h=>by
  rw[<-hoc,q3 λ i hi=>df X hs.rep hb.symm hl hc h hi];rfl
 have b0:2≤ v.length:=by
  rw[<-hs.rep.card]
  have:({a.s,c.s}:I ℕ)⊆S:=by intro x hx;simp at hx;rcases hx with rfl|rfl;exacts [hb.sub.1,hb.sub.2.1]
  have h2:=G4 this;rwa[Finset.card_pair hb.1] at h2
 have a4:Nat.pred v.length+1=v.length:=by simp[Nat.pred_eq_sub_one];omega
 have h7:∀ {ka kc:J} {r:Y W},ka=decide (a.s∈S')->kc=decide (c.s∈S')->Shape (d6 d' a c) a c v ka kc r ->
   r.length=S'.card∧StOk P T l k t (z+(a.c&&&c.c) - (d6 d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
   ∀ w∈r,w=d6 d' a c∨w∈v:=by
  intro ka kc r h1 h2 h3;have:=(x8 X hs hm hk hb hl ha hc h1 h2 h3).1;exact⟨this.rep.card.symm,this,λ w hw=>h3.mem hw⟩
 have q7:∀ {z':ℕ} {r:Y W} {mk:(Y W->J)->J},(∀ h,mk h=h r)->StOk P T l k t z' r S'->(∀ w∈r,w=d6 d' a c∨w∈v) ->
   c6 f g mk z'=false->∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=d6 d' a c∨w∈v :=
  λ{z' r mk} h1 h2 h3 h4=>⟨z',r,f5 X h1 h2 q8 hk h4,h2,h3⟩
 by_cases q1:a.s∈S'<;>by_cases q2:c.s∈S'
 · obtain⟨c1,c3,c4⟩:=h7 (by simp[q1]) (by simp[q2]) s4;have j:=s4.len;simp at j;have h5:=(x8 X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s4).2;have q6:Nat.beq (Nat.land (z+(a.c&&&c.c) - (d6 d' a c).c - a.c) g) g=true:=by simpa using h5 false true (λ_=>rfl) (λ h=>by simp at h)
   have h0:=i9 (f6 hp (λ h=>by omega) (λ h=>by omega)) h9 q0 (h5 da dc (λ_=>rfl) (λ_=>rfl)) h6
   exact q7 (λ_=>rfl) c3 c4 ((g4 h0).2.2.2 (by omega) q6)
 · obtain⟨c1,c3,c4⟩:=h7 (by simp[q1]) (by simp[q2]) s2;have j:=s2.len;simp only[B4,B3] at j;have h5:=(x8 X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s2).2;have q6:Nat.beq (Nat.land (z+(a.c&&&c.c) - (d6 d' a c).c - a.c) g) g=true:=by simpa using h5 false true (λ_=>rfl) (λ h=>by simp at h)
   have h0:=i9 (f6 hp (λ h=>by omega) (λ h=>A4 (fc q2))) h9 q0 (h5 da dc (λ_=>rfl) (λ h=>by rw[fc q2] at h;simp at h)) h6
   have h8:=(g4 h0).2.1 (fc q2) (by omega) q6;rw[bq] at h8;exact⟨_,_,h8,by simpa using c3,c4⟩
 · obtain⟨c1,c3,c4⟩:=h7 (by simp[q1]) (by simp[q2]) s3;have j:=s3.len;simp only[B4,B3] at j;have h5:=(x8 X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s3).2;have h0:=i9 (f6 hp (λ h=>by omega) (λ h=>A5 (fa q1))) h9 q0 (h5 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ_=>rfl)) h6
   exact q7 (λ h=>bq _ _ h) (by simpa using c3) c4 ((g4 h0).2.2.1 (fa q1) (by omega))
 · obtain⟨c1,c3,c4⟩:=h7 (by simp[q1]) (by simp[q2]) s1;have j:=s1.len;simp only[B3] at j;have h5:=(x8 X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s1).2;have h0:=i9 (f6 hp (λ h=>⟨fa q1,fc q2⟩) (λ h=>A5 (fa q1))) h9 q0 (h5 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ h=>by rw[fc q2] at h;simp at h)) h6
   have h8:=(g4 h0).1 (fa q1) (fc q2);rw[yb] at h8;exact⟨_,_,h8,by simpa using c3,c4⟩
end sound
def i7 (l m:ℕ)(a:W):W:=⟨a.s^^^m,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩
lemma rj {l m:ℕ}{a:W}(e:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true)(f:SpOk l a) : SpOk l (i7 l m a):=by
 have ep:(i7 l m a).p=Nat.land (i7 l m a).s l:=by
  change Nat.xor a.p l=Nat.land (a.s^^^m) l;rw[f.ep];apply A9;intro i;simp only[nl,nx,B6,A7]
  cases d:l.testBit i;· simp
  · simp[(e i d).1]
 have eq:(i7 l m a).q=Nat.land (Nat.shiftRight (i7 l m a).s NN) l:=by
  change Nat.xor a.q l=Nat.land (Nat.shiftRight (a.s^^^m) NN) l;rw[f.eq];apply A9;intro i;simp only[nl,nx,rx,B6,A7,D0]
  cases d:l.testBit i;· simp
  · simp[(e i d).2]
 refine⟨ep,eq,uy e f,?_⟩;change a.sp0=Nat.xor (Nat.xor a.q l) (Nat.land (Nat.xor a.p l) (Nat.xor a.q l));rw[f.es0,f.ep,f.eq];apply A9;intro i;simp only[nl,nx,rx,c5,B6,A7,D0]
 cases l.testBit i
 · simp
 · simp only[C4,C3,b9,B3]
   cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>rfl
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma pz {k k' t z:ℕ}{v r:Y W}{S S':I ℕ}{a:W}{ka:J}(n:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(a3:ka=decide (a.s∈S'))(d:bif ka then r.Perm (i7 l m a :: v) else (a :: r).Perm (i7 l m a :: v)) : StOk P T l k t (z - a.c - (bif ka then a.c else 0)) r S':=by
 obtain⟨b,h5,q0,hz⟩:=n.bud;have h4:=y4 X n.rep n.wok q0 hm (by omega);have b2:=hb.fresh hl hm.2;have a2:a.s^^^m∉S:=λ h=>b2 (b6 _ _ (by simpa using h));have wa:=n.wok a ha;have b1:a.s∈S:=hb.sub.1
 have wo:WOk P (i7 l m a):=by
  refine⟨wa.pb,wa.pa,by rw[Nat.or_comm];exact wa.ec,λ j hj h=>?_,λ j hj h=>?_⟩
  · change(a.s^^^m)&&&_=_;rw[x5 (X.hP j hj).1,wa.cb j hj h];simp
  · change(a.s^^^m)&&&_=_;rw[x5 (X.hP j hj).1,wa.ca j hj h];simp
 have b0:((i7 l m a :: v).map W.s).Nodup:=by simp only[B8,D7];refine⟨λ hm=>a2 ?_,n.rep.1⟩;rw[<-n.rep.2];simpa[i7] using hm
 have h7:∀ x,x∈(i7 l m a :: v).map W.s ↔ x=a.s^^^m∨x∈S:=λ x=>by
  rw[<-n.rep.2];simp[i7]
 have h3:∀ x,x∈S' ↔ x=a.s^^^m∨(x∈S∧(x=a.s->ka=true)):=by
  intro x;obtain⟨U,e1,e2⟩:=hb;rw[e2,A6];constructor
  · rintro (h|h)
    · exact A5 h
    · refine A4 ⟨by rw[e1];simp[h],?_⟩;rintro rfl;rw[a3,e2];simp[h]
  · rintro (h|⟨h,f1⟩)
    · exact A5 h
    · rw[e1] at h;simp only[A6] at h
      rcases h with h|h
      · have:=f1 h;rw[a3,F9,e2,A6] at this;rw[h];exact this
      · exact A4 h
 have b3:a.s≠a.s^^^m:=λ e=>a2 (e ▸ b1)
 have h8:bw r S':=by
  cases u:ka with
  | true =>rw[u] at d h3;have hn:=(d.map W.s).nodup_iff.2 b0;refine⟨hn,J6 λ x=>?_⟩;rw[G0,(d.map W.s).mem_iff,h7,h3];simp
  | false =>
   rw[u] at d h3;have hn:=(d.map W.s).nodup_iff.2 b0;simp only[B8,D7] at hn;refine⟨hn.2,J6 λ x=>?_⟩;have hx:=(d.map W.s).mem_iff (a:=x);rw[h7] at hx;simp only[B8,A2] at hx;rw[G0,h3];constructor
   · intro h1
     rcases hx.1 (A4 h1) with e|e
     · exact A5 e
     · exact A4 ⟨e,λ e=>absurd (e ▸ h1) hn.1⟩
   · rintro (e|⟨e,f1⟩)
     · exact(hx.2 (A5 e)).resolve_left λ e'=>b3 (e'.symm.trans e)
     · exact(hx.2 (A4 e)).resolve_left λ e'=>by simpa using f1 e'
 have h0:∀ w∈r,w=i7 l m a∨w∈v:=by
  intro w hw
  have:w∈i7 l m a :: v:=by
   cases u:ka<;>rw[u] at d
   · exact List.Perm.subset d (by simp[hw])
   · exact List.Perm.subset d hw
  simpa using this
 have a1:∀ j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:=by
  intro j;have ef:fl (i7 l m a) j=fl a j:=rfl
  cases u:ka<;>rw[u] at d
  · have:=j5 d j;simp only[i0,ef] at this;simp;omega
  · have:=j5 d j;simp only[i0,ef] at this;simp;omega
 have h9:∀ w∈r,WOk P w:=λ w hw=>(h0 w hw).elim (λ e=>e ▸ wo) (n.wok w)
 have q7:∀ w∈r,dq l w.s:=λ w hw=>by
  rcases h0 w hw with rfl|h
  · have hg:=n.good a ha;refine⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
    · change(a.s^^^m).testBit i=(a.s^^^m).testBit j;rw[B6,B6,hg.1 i j h h1 h2,(X.lg i h1).1.1,(X.lg j h2).1.1]
    · change(a.s^^^m).testBit (NN+i)=(a.s^^^m).testBit (NN+j);rw[B6,B6,hg.2 i j h h1 h2,(X.lg i h1).1.2.1,(X.lg j h2).1.2.1]
  · exact n.good w h
 let b':ℕ->ℕ:=λ j=>b j - fl a j
 have h6:Cl P T k b' t S':=by
  intro j hj q hq hsol;have c1:=h4 j hj;have h2:=mx ha n.rep.1 j;simp only[b'] at hq
  by_cases f:a.c.testBit (5*j)=true
  · refine q0 j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj f) hsol);have:fl a j=1:=by simp[fl,f]
    omega
  · refine q0 j hj (q+1) ?_ (hb.im (X.hP j hj).1 hsol);have e1:fl a j=0:=by simp[fl,f]
    omega
 have a4:=y4 X h8 h9 h6 (hb.min hl hm.2) hk
 have q8:∀ w∈r,SpOk l w:=λ w hw=>by
  rcases h0 w hw with rfl|hw;exact rj (λ i hi=>⟨(X.lg i hi).1.1,(X.lg i hi).1.2.1⟩) (n.spok a ha);exact n.spok w hw
 refine⟨h8,h9,q7,q8,b',λ j hj=>?_,h6,?_⟩
 · have:=h5 j hj;simp only[b'];omega
 · have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):=by
    cases ka
    · simp[pk]
    · exact cd wa
   have c0:∀ j,(bif ka then fl a j else 0)≤ 1:=λ j=>by cases ka<;>simp[m0]
   rw[ea,hz]
   conv_lhs=>rw[cd wa]
   rw[t8,t8]
   · refine i5 λ j hj=>?_;have q1:=h4 j hj;have q2:=a4 j hj;have q3:=mx ha n.rep.1 j;have q4:=h5 j hj;have q5:=a1 j;have q6:=m0 a j;simp only[b'] at q2⊢
     cases ka<;>simp at q5⊢<;>omega
   · intro j hj;have:=h4 j hj;have:=c0 j;have:=m0 a j;omega
   · intro j hj;have:=h4 j hj;have:=m0 a j;omega
end sound
lemma ly {f:ℕ->ℕ->Y W->J}{l m g e n z q:ℕ}{v r:Y W}(h:rk f l m g e n z q v r=false){a:W}(d:a∈r)(j:a.s+1≠q):fh (i7 l m a) v (λ v => (bif (bif Nat.ble n e then c6 (f (a.s^^^m)) g (db a.s v) (z - a.c) else false) then true else (bif Nat.ble (n+1) e then c6 (f (a.s^^^m)) g (λ h=>h v) (z - a.c - a.c) else false)))=false:=by
 induction r with
 | nil=>simp at d
 | cons w r ih =>
  change(@Bool.rec (λ_=>J) (rk f l m g e n z q v r) true (@Bool.rec (λ_=>J)
   (st (Nat.xor w.s m) (λ s=>st (Nat.sub z w.c) (λ z=>fh ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (λ v =>
    @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false
     (c6 (f s) g (λ h=>h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
     (@Bool.rec (λ_=>J) false (c6 (f s) g (db w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)):J)=false at h
  rw[bR,bR] at h;simp only[ap,bR] at h;simp only[A2] at d
  rcases d with rfl|d
  · rw[E0.2 λ h=>j (B2 h),B3] at h
    cases hh:fh (i7 l m a) v (λ v =>
     (bif (bif Nat.ble n e then c6 (f (a.s^^^m)) g (db a.s v) (z - a.c) else false) then true else
     (bif Nat.ble (n+1) e then c6 (f (a.s^^^m)) g (λ h=>h v) (z - a.c - a.c) else false))) with
    | false=>rfl
    | true =>
     have h:(bif fh (i7 l m a) v (λ v =>
      (bif (bif Nat.ble n e then c6 (f (a.s^^^m)) g (db a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n+1) e then c6 (f (a.s^^^m)) g (λ h=>h v) (z - a.c - a.c) else false))) then true
      else rk f l m g e n z q v r)=false:=h
     rw[hh] at h;simp at h
  · refine ih ?_ d;revert h
    cases rk f l m g e n z q v r<;>simp
lemma jj {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w) : ∀ a b k,af l v a b k=k (Nat.lor a (cov false l v)) (Nat.xor l (x7 false l v a b)):=by
 induction v with
 | nil=>intro a b k;change k a (Nat.xor l b)=k (Nat.lor a 0) (Nat.xor l b);simp[no]
 | cons w v ih =>intro a b k;have hw:=(d w (by simp)).es0;change af l v (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k=_;rw[hw,ih (λ u hu=>d u (by simp[hu]))];congr 1;change Nat.lor (Nat.lor a (sp false l w.s)) (cov false l v)=Nat.lor a (Nat.lor (sp false l w.s) (cov false l v));simp[no,Nat.or_assoc]
lemma fg {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w)(k:ℕ->ℕ->J) : af l v 0 0 k=k (cov false l v) (d7 false l v):=by rw[jj d];simp[no,d7,kp]
lemma fj {R:ℕ->ℕ}{l m T k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(f:∀ i,l.testBit i=true->Lg NN m T i)(z:SpOk l a)(j:bw v S)(hb:Un m a.s S S')(hl:Live R m T k' 0 S') : Nat.beq (Nat.land a.spN (Nat.xor l (cov false l v))) (Nat.xor l (cov false l v))=true:=by
 have u:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true:=λ i hi=>⟨(f i hi).1,(f i hi).2.1⟩;rw[uy u z,H7];apply A9;intro i;simp only[nl,nx,A7,B6]
 cases d:l.testBit i
 · have k:(cov false l v).testBit i=false:=by
    cases hc:(cov false l v).testBit i;rfl
    obtain⟨w,_,hw⟩:=(j6 false l i v).1 hc;rw[c5,d] at hw;simp at hw
   simp[k]
 · cases hc:(cov false l v).testBit i
   · simp only[Bool.bne_false,C4];obtain⟨m1,m2,t1,t2⟩:=f i d;obtain⟨w,hw,h⟩:=hl.cov m1 m2 t1 t2;change b9 NN false w i=true at h;have e:=hb.sub.2 hw;simp only[A6] at e
     rcases e with rfl|hwS
     · rw[c5,d,h];rfl
     · obtain⟨w',e,rfl⟩:=j.mem.1 hwS;have n:(cov false l v).testBit i=true:=(j6 false l i v).2 ⟨w',e,by rw[c5,d,h];rfl⟩;rw[n] at hc;simp at hc
   · simp
lemma ke {R:ℕ->ℕ}{l m T k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(k:∀ i,l.testBit i=true->Lg NN m T i)(z:SpOk l a)(h:bw v S)(hb:Un m a.s S S')(hl:Live R m T k' 0 S')(ha:a∈v)(u:a.s∉S') : Nat.beq (Nat.land a.sp0 (d7 false l v)) 0=true:=by
 rw[z.es0,H7];apply A9;intro i;simp only[J0]
 cases hu:(Nat.land (sp false l a.s) (d7 false l v)).testBit i
 · rfl
 · exfalso;obtain⟨n,d,h0⟩:=s8 h ha hu;obtain⟨m1,m2,t1,t2⟩:=k i n;obtain⟨w,hw,f⟩:=hl.cov m1 m2 t1 t2;change b9 NN false w i=true at f;have j:=hb.sub.2 hw;simp only[A6] at j
   rcases j with rfl|hwS
   · simp only[b9,B3,B6,m1,m2] at d f
     cases h1:a.s.testBit i<;>cases h2:a.s.testBit (NN+i)<;>simp[h1,h2] at d f
   · exact absurd f (by rw[h0 w hwS (λ e=>u (e ▸ hw))];simp)
lemma jr {o:W}:∀ {u:Y W} {P1 P2:Y W->J}, (∀ x,P1 x=true->P2 x=true)->fh o u P1=true->fh o u P2=true:=by
 intro u;induction u with
 | nil=>intro P1 P2 hi h;exact hi _ h
 | cons x t ihu =>
  intro P1 P2 hi h
  change(@Bool.rec (λ_=>J) (fh o t (λ r=>P1 (x :: r)))
   (@Bool.rec (λ_=>J) (P1 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s):J)=true at h
  change(@Bool.rec (λ_=>J) (fh o t (λ r=>P2 (x :: r)))
   (@Bool.rec (λ_=>J) (P2 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s):J)=true
  cases e:Nat.ble x.s o.s with
  | false=>rw[e] at h;exact ihu (λ r hr=>hi _ hr) h
  | true =>
   rw[e] at h
   cases d:Nat.beq o.s x.s with
   | true=>rw[d] at h;exact h
   | false=>rw[d] at h;exact hi _ h
lemma fi {f:ℕ->ℕ->Y W->J}{l m g e n z q d k:ℕ}{v r:Y W}(h:an f l m g e n z q d k v r=false){a:W}(ha:a∈r)(hq:a.s+1≠q)(u:Nat.beq (Nat.land a.spN d) d=true) : (Nat.ble n e=true->Nat.beq (Nat.land a.sp0 k) 0=true -> fh (i7 l m a) v (λ v'=>c6 (f (a.s^^^m)) g (db a.s v') (z - a.c))=false) ∧ (Nat.ble (n+1) e=true -> fh (i7 l m a) v (λ v'=>c6 (f (a.s^^^m)) g (λ h=>h v') (z - a.c - a.c))=false):=by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change(@Bool.rec (λ_=>J) (an f l m g e n z q d k v r) true
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) false
     ((λ okRm=>(λ okKp =>
      @Bool.rec (λ_=>J) false
       (st (Nat.xor w.s m) (λ s=>st (Nat.sub z w.c) (λ z1 =>
        fh ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (λ v' =>
         @Bool.rec (λ_=>J)
          (@Bool.rec (λ_=>J) false (c6 (f s) g (λ h=>h v') (Nat.sub z1 w.c)) okKp)
          true
          (@Bool.rec (λ_=>J) false (c6 (f s) g (db w.s v') z1) okRm)))))
       (@Bool.rec (λ_=>J) okKp true okRm))
      (Nat.ble (Nat.succ n) e))
      (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land w.sp0 k) 0) (Nat.ble n e)))
     (Nat.beq (Nat.land w.spN d) d))
    false (Nat.beq (Nat.succ w.s) q)):J)=false at h
  rw[bR] at h;simp only[A2] at ha
  rcases ha with rfl|ha
  · have h3:Nat.beq (Nat.succ a.s) q=false:=E0.2 λ e=>hq (B2 e)
    have h1:(@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) false
      ((λ okRm=>(λ okKp =>
       @Bool.rec (λ_=>J) false
        (st (Nat.xor a.s m) (λ s=>st (Nat.sub z a.c) (λ z1 =>
         fh ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v' =>
          @Bool.rec (λ_=>J)
           (@Bool.rec (λ_=>J) false (c6 (f s) g (λ h=>h v') (Nat.sub z1 a.c)) okKp)
           true
           (@Bool.rec (λ_=>J) false (c6 (f s) g (db a.s v') z1) okRm)))))
        (@Bool.rec (λ_=>J) okKp true okRm))
       (Nat.ble (Nat.succ n) e))
       (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e)))
      (Nat.beq (Nat.land a.spN d) d))
     false (Nat.beq (Nat.succ a.s) q):J)=false:=by revert h;cases an f l m g e n z q d k v r<;>simp
    rw[h3] at h1;dsimp only at h1;rw[u] at h1;dsimp only at h1;constructor
    · intro hne hrm;rw[hne] at h1;dsimp only at h1;rw[hrm] at h1;dsimp only[ap] at h1;by_contra hc
      have j:=jr (P2:=λ v'=>@Bool.rec (λ_=>J)
       (@Bool.rec (λ_=>J) false (c6 (f (a.s^^^m)) g (λ h=>h v') (z - a.c - a.c)) (Nat.ble (Nat.succ n) e))
       true (c6 (f (a.s^^^m)) g (db a.s v') (z - a.c)))
       (λ v' hv'=>by rw[bR,hv',B4]) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (j.symm.trans h1)
    · intro hkp;have h0:Nat.ble (Nat.succ n) e=true:=hkp;rw[h0] at h1;dsimp only at h1
      have h2:@Bool.rec (λ_=>J) true true (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e))=true:=by cases @Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e)<;>rfl
      rw[h2] at h1;dsimp only[ap] at h1;by_contra hc
      have j:=jr (P2:=λ v'=>@Bool.rec (λ_=>J)
       (c6 (f (a.s^^^m)) g (λ h=>h v') (z - a.c - a.c)) true
       (@Bool.rec (λ_=>J) false (c6 (f (a.s^^^m)) g (db a.s v') (z - a.c))
        (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e))))
       (λ v' hv'=>by
        rw[hv']
        cases @Bool.rec (λ_=>J) false (c6 (f (a.s^^^m)) g (db a.s v') (z - a.c))
         (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e))<;>rfl) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (j.symm.trans h1)
  · refine ih ?_ ha;revert h;cases an f l m g e n z q d k v r<;>simp
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma mc {f:ℕ->ℕ->Y W->J}{e n z q t k k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(hs:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hn:n=v.length)(q0:S'.card≤ e)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hq:a.s+1≠q){rr:Y W}(h4:a∈rr)(hp:rk f l m g e n z q v rr=false):∃ z' r,f (a.s^^^m) z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=i7 l m a∨w∈v:=by
 subst hn;have h1:=hb.min hl hm.2;have h8:=hb.fresh hl hm.2
 have h2:∀ w∈v,w.s≠(i7 l m a).s:=λ w hw e=>h8 (by
  change a.s^^^m∈_;have:w.s=a.s^^^m:=e
  rw[<-this];exact b6 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain⟨r0,j,h5⟩:=ak (i7 l m a) v h2;have h:=ly hp h4 hq;rw[h5] at h;have q2:r0.length=v.length+1:=by rw[j.length_eq];simp
 have h9:(r0.map W.s).Nodup:=by refine(j.map W.s).nodup_iff.2 ?_;simp only[B8,D7,D3,not_exists,not_and];exact⟨λ w hw=>h2 w hw,hs.rep.1⟩
 have h7:a∈r0:=j.symm.subset (by simp[ha]);have h0:∀ w∈r0,w=i7 l m a∨w∈v:=λ w hw=>by simpa using j.subset hw
 by_cases q1:a.s∈S'
 · have d:=pz X hs hm hk hb hl ha (ka:=true) (by simp[q1]) j;have hc:=d.rep.card;have h3:Nat.ble (v.length+1) e=true:=B9 (by omega);rw[h3] at h
   have h:c6 (f (a.s^^^m)) g (λ h=>h r0) (z - a.c - a.c)=false:=by
    revert h;simp only[B4]
    cases c6 (f (a.s^^^m)) g (λ h=>h r0) (z - a.c - a.c)<;>simp
   exact⟨_,_,f5 X (λ h=>rfl) d h1 hk h,d,h0⟩
 · have u:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (i7 l m a :: v):=by
    rw[dg];exact(e7 h9 h7).trans j
   have d:=pz X hs hm hk hb hl ha (ka:=false) (by simp[q1]) u;simp only[B3,Nat.sub_zero] at d;have hc:=d.rep.card;have h6:=u.length_eq;simp only[H0] at h6;have h3:Nat.ble v.length e=true:=B9 (by omega);rw[h3] at h
   have h:c6 (f (a.s^^^m)) g (db a.s r0) (z - a.c)=false:=by
    revert h;simp only[B4]
    cases c6 (f (a.s^^^m)) g (db a.s r0) (z - a.c)<;>simp
   exact⟨_,_,f5 X (bq _ _) d h1 hk h,d,λ w hw=>h0 w (F2 hw)⟩
lemma w8 {f:ℕ->ℕ->Y W->J}{e n z q t k k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(hs:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hn:n=v.length)(h8:S'.card≤ e)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hq:a.s+1≠q)(hp:ei (pos' t) l f m g e n z q v=false) : ∃ z' r,f (a.s^^^m) z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=i7 l m a∨w∈v:=by
 cases t with
 | succ t0 =>obtain⟨z',r,hf,d,j⟩:=mc X hs hm hk hn h8 hb hl ha hq ha hp;exact⟨z',r,ad0 X d hl hf,d,j⟩
 | zero =>
  subst hn;change tn f l m g e v.length z q v=false at hp;unfold tn at hp;rw[fg hs.spok] at hp;have h2:=hb.min hl hm.2;have q0:=hb.fresh hl hm.2
  have h3:∀ w∈v,w.s≠(i7 l m a).s:=λ w hw e=>q0 (by
   change a.s^^^m∈_;have:w.s=a.s^^^m:=e
   rw[<-this];exact b6 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
  obtain⟨r0,u,h1⟩:=ak (i7 l m a) v h3;have h4:=fj (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl;obtain⟨h7,h6⟩:=fi hp ha hq h4;have q3:r0.length=v.length+1:=by rw[u.length_eq];simp
  have q2:(r0.map W.s).Nodup:=by refine(u.map W.s).nodup_iff.2 ?_;simp only[B8,D7,D3,not_exists,not_and];exact⟨λ w hw=>h3 w hw,hs.rep.1⟩
  have h9:a∈r0:=u.symm.subset (by simp[ha]);have j:∀ w∈r0,w=i7 l m a∨w∈v:=λ w hw=>by simpa using u.subset hw
  by_cases q1:a.s∈S'
  · have d:=pz X hs hm hk hb hl ha (ka:=true) (by simp[q1]) u;have hc:=d.rep.card;have h:=h6 (B9 (by omega));rw[h1] at h;exact⟨_,_,f5 X (λ h=>rfl) d h2 hk h,d,j⟩
  · have h0:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (i7 l m a :: v):=by
     rw[dg];exact(e7 q2 h9).trans u
    have d:=pz X hs hm hk hb hl ha (ka:=false) (by simp[q1]) h0;simp only[B3,Nat.sub_zero] at d;have hc:=d.rep.card;have h5:=h0.length_eq;simp only[H0] at h5;have h:=h7 (B9 (by omega)) (ke (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl ha q1);rw[h1] at h;exact⟨_,_,f5 X (bq _ _) d h2 hk h,d,λ w hw=>j w (F2 hw)⟩
end sound
lemma k8 {p:X->J}{d:Y X}(h:u5 p d=false):∀ c∈d,p c=false:=by
 induction d with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (u5 p r) true (p a):J)=false at h;rw[bR] at h;intro c hc;simp only[A2] at hc
  rcases hc with rfl|hc
  · revert h;cases p c<;>simp
  · refine ih ?_ c hc;revert h;cases u5 p r<;>simp
lemma kg {h:X->X->J}{e:Y X}(d:kf h e=false):e.Pairwise (λ a c=>h a c=false):=by
 induction e with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (kf h r) true (u5 (h a) r):J)=false at d;rw[bR] at d;rw[C2];constructor
  · apply k8;revert d;cases u5 (h a) r<;>simp
  · apply ih;revert d;cases kf h r<;>simp
lemma jb {x y:ℕ}(h:x≠y):Nat.beq x y=false:=E0.2 λ h'=>h (B2 h')
lemma ik {h:X->X->J}{d:Y X}{q:ℕ}{a c:X}(k:(d.map X.s).Nodup)(hp:ij q h d=false)(z:a∈d)(v:a.s=q)(hc:c∈d)(j:c.s≠q):h a c=false:=by
 have f:∀ ys,(ys.map X.s).Nodup->a∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ ih=>@Bool.rec (λ_=>J) ih (u5 (λ c=>@Bool.rec (λ_=>J) (h u c) false (Nat.beq c.s q)) d) (Nat.beq u.s q)) ys=false ->
   u5 (λ c=>@Bool.rec (λ_=>J) (h a c) false (Nat.beq c.s q)) d=false:=by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp';simp only[B8,D7,D3] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s q)=false at hp';simp only[A2] at ha'
   rcases ha' with rfl|ha'
   · rw[v,E8] at hp';exact hp'
   · have n:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',v.trans e.symm⟩;rw[jb n] at hp';exact ih hnd'.2 ha' hp'
 have h2:=k8 (f d k z hp) c hc;beta_reduce at h2;rw[bR,jb j,B3] at h2;exact h2
lemma iq {h:X->X->J}{d:Y X}{q j:ℕ}{a c:X}(z:(d.map X.s).Nodup)(hp:il q j h d=false)(ha:a∈d)(hq:a.s=q)(hc:c∈d)(v:c.s=j):h a c=false:=by
 have k:∀ ys,(ys.map X.s).Nodup->a∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ ih=>@Bool.rec (λ_=>J) ih (@List.rec _ (λ_=>J) false (λ c _ jh=>@Bool.rec (λ_=>J) jh (h u c) (Nat.beq c.s j)) d) (Nat.beq u.s q)) ys=false ->
   @List.rec _ (λ_=>J) false (λ c _ jh=>@Bool.rec (λ_=>J) jh (h a c) (Nat.beq c.s j)) d=false:=by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp';simp only[B8,D7,D3] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s q)=false at hp';simp only[A2] at ha'
   rcases ha' with rfl|ha'
   · rw[hq,E8] at hp';exact hp'
   · have f:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',hq.trans e.symm⟩;rw[jb f] at hp';exact ih hnd'.2 ha' hp'
 have n:∀ ys,(ys.map X.s).Nodup->c∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ jh=>@Bool.rec (λ_=>J) jh (h a u) (Nat.beq u.s j)) ys=false->h a c=false:=by
  intro ys;induction ys with
  | nil=>intro _ hc';simp at hc'
  | cons u ys ih =>
   intro hnd' hc' hp';simp only[B8,D7,D3] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s j)=false at hp';simp only[A2] at hc'
   rcases hc' with rfl|hc'
   · rw[v,E8] at hp';exact hp'
   · have f:u.s≠j:=λ e=>hnd'.1 ⟨c,hc',v.trans e.symm⟩;rw[jb f] at hp';exact ih hnd'.2 hc' hp'
 exact n d z hc (k d z ha hp)
lemma w9 (t:ℕ):pos t=pos' t:=by cases t<;>simp[pos,pos']
lemma gy {e:Y X}{a:X}(d:a∈e)(h:a.w.r≠0):a∈fs e:=by
 induction e with
 | nil=>simp at d
 | cons x e ih =>
  change a∈@Bool.rec (λ_=>Y X) (x :: fs e) (fs e) (Nat.beq x.w.r 0);simp only[A2] at d
  rcases d with rfl|d
  · rw[jb h];simp
  · cases Nat.beq x.w.r 0
    · exact D8 _ (ih d)
    · exact ih d
lemma rn {h:X->X->J}{f:Y X}(n:kf h f=false){a c:X}(j:a∈f)(k:c∈f)(d:a≠c) : h a c=false∨h c a=false:=by have e:=kg n;have:Std.Symm (λ a c:V_meta_127906__k14.X=>h a c=false∨h c a=false):=⟨λ a b h=>h.symm⟩;exact(e.imp (S:=λ a c=>h a c=false∨h c a=false) λ h=>A5 h).forall j k d
lemma me {h:X->X->J}:∀ (xs zs:Y X), @List.rec _ (λ_=>Y X->J) (λ_=>false) (λ a r ih zs=>@Bool.rec (λ_=>J) (ih (a :: zs)) (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (ih zs) true (u5 (h a) zs)) true (u5 (h a) r)) (Nat.beq a.w.r 0)) xs zs=false -> (∀ a∈xs,a.w.r=0->∀ c∈zs,h a c=false) ∧ (∀ a∈xs,∀ c∈xs,a≠c->(a.w.r=0∨c.w.r=0)->h a c=false∨h c a=false):=by
 intro xs;induction xs with
 | nil=>intro zs _;exact⟨by simp,by simp⟩
 | cons u r ih =>
  intro zs hp;change @Bool.rec (λ_=>J) _ _ (Nat.beq u.w.r 0)=false at hp
  cases hu:Nat.beq u.w.r 0 with
  | false =>
   rw[hu] at hp;dsimp only at hp;obtain⟨h1,h2⟩:=ih (u :: zs) hp;have j:u.w.r≠0:=λ e=>by rw[e,E8] at hu;simp at hu
   refine⟨λ a ha ha0 c hc=>?_,λ a ha c hc hne hr=>?_⟩
   · simp only[A2] at ha;rcases ha with rfl|ha;exact absurd ha0 j;exact h1 a ha ha0 c (by simp[hc])
   · simp only[A2] at ha hc
     rcases ha with rfl|ha<;>rcases hc with rfl|hc
     · exact absurd rfl hne
     · exact A4 (h1 c hc (hr.resolve_left j) a (by simp))
     · exact A5 (h1 a ha (hr.resolve_right j) c (by simp))
     · exact h2 a ha c hc hne hr
  | true =>
   rw[hu] at hp;dsimp only at hp
   cases d:u5 (h u) r with
   | true=>rw[d] at hp;simp at hp
   | false =>
    rw[d] at hp;dsimp only at hp
    cases f:u5 (h u) zs with
    | true=>rw[f] at hp;simp at hp
    | false =>
     rw[f] at hp;dsimp only at hp;obtain⟨h1,h2⟩:=ih zs hp;refine⟨λ a ha ha0 c hc=>?_,λ a ha c hc hne hr=>?_⟩
     · simp only[A2] at ha;rcases ha with rfl|ha;exact k8 f c hc;exact h1 a ha ha0 c hc
     · simp only[A2] at ha hc
       rcases ha with rfl|ha<;>rcases hc with rfl|hc
       · exact absurd rfl hne
       · exact A5 (k8 d c hc)
       · exact A4 (k8 d a ha)
       · exact h2 a ha c hc hne hr
lemma ii {h:X->X->J}{d:Y X}(k:em h d=false){a c:X}(f:a∈d)(j:c∈d)(e:a≠c)(n:a.w.r=0∨c.w.r=0):h a c=false∨h c a=false :=
 (me d [] k).2 a f c j e n
def xm (R:ℕ->ℕ)(v:List W):Prop:=∀ w∈v,w.r=0∨w.r=R w.s
def RR (R:ℕ->ℕ):Prop:=∀ d a b,R a≠0->R b≠0->¬ Al R d a b
lemma nh (d:J)(a c:W):(d6 d a c).r=0:=by cases d<;>rfl
lemma ga (v:Y W):(frz v).map W.s=v.map W.s:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change w.s :: (frz v).map W.s=_;rw[ih];rfl
lemma na (v:Y W):(frz v).length=v.length:=by have:=congrArg List.length (ga v);simpa using this
lemma dh {v:Y W}{w:W}(d:w∈frz v):∃ w0∈v,w=⟨w0.s,w0.a,w0.b,w0.c,3,w0.p,w0.q,w0.sp0,w0.spN⟩:=by
 induction v with
 | nil=>simp[frz] at d
 | cons u v ih =>
  change w∈(⟨u.s,u.a,u.b,u.c,3,u.p,u.q,u.sp0,u.spN⟩ :: frz v) at d;simp only[A2] at d
  rcases d with rfl|d
  · exact⟨u,by simp,rfl⟩
  · obtain⟨w0,h1,h2⟩:=ih d;exact⟨w0,by simp[h1],h2⟩
lemma vr (v:Y W)(j:ℕ):cnt (frz v) j=cnt v j:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change fl ⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN⟩ j+cnt (frz v) j=_;rw[ih];rfl
lemma vs {v:Y W}{S:I ℕ}(h:bw v S):bw (frz v) S:=by refine⟨?_,?_⟩<;>rw[ga];exact h.1;exact h.2
lemma vt {P:Y ℕ}{v:Y W}(h:∀ w∈v,WOk P w):∀ w∈frz v,WOk P w:=by intro w hw;obtain⟨w0,d,rfl⟩:=dh hw;have h0:=h w0 d;exact⟨h0.pa,h0.pb,h0.ec,h0.ca,h0.cb⟩
lemma sx {l:ℕ}{v:Y W}(h:∀ w∈v,dq l w.s):∀ w∈frz v,dq l w.s:=by intro w hw;obtain⟨w0,d,rfl⟩:=dh hw;exact h w0 d
lemma sy {l:ℕ}{v:Y W}(h:∀ w∈v,SpOk l w):∀ w∈frz v,SpOk l w:=by intro w hw;obtain⟨w0,d,rfl⟩:=dh hw;have h0:=h w0 d;exact⟨h0.ep,h0.eq,h0.es0,h0.esN⟩
lemma nf {v:Y W}{d:ℕ}(h:∀ w∈v,w.r=0->w.s≤ d):k7 v≤ d:=by
 induction v with
 | nil=>simp[k7]
 | cons w v ih =>
  change(@Bool.rec (λ_=>ℕ) (k7 v) (@Bool.rec (λ_=>ℕ) w.s (k7 v) (Nat.ble w.s (k7 v))) (Nat.beq w.r 0):ℕ)≤ d;have e:=ih λ u hu=>h u (by simp[hu])
  cases hr:Nat.beq w.r 0 with
  | false=>exact e
  | true =>
   have hw:=h w (by simp) (B2 hr)
   cases Nat.ble w.s (k7 v)<;>simpa using (by omega:_)
lemma jx {v:Y W}{w:W}(d:w∈v)(f:w.r=0):w.s≤ k7 v:=by
 induction v with
 | nil=>simp at d
 | cons u v ih =>
  change w.s≤ @Bool.rec (λ_=>ℕ) (k7 v) (@Bool.rec (λ_=>ℕ) u.s (k7 v) (Nat.ble u.s (k7 v))) (Nat.beq u.r 0);simp only[A2] at d
  rcases d with rfl|d
  · rw[f,E8]
    cases hb:Nat.ble w.s (k7 v)
    · exact le_rfl
    · exact G7 hb
  · have e:=ih d
    cases Nat.beq u.r 0
    · exact e
    · cases hb:Nat.ble u.s (k7 v)
      · have:k7 v< u.s:=by by_contra hc;rw[B9 (by omega)] at hb;simp at hb
        change w.s≤ u.s;omega
      · exact e
lemma gc {v:Y W}(h:∀ w∈v,w.r≠0):k7 v=0 :=
 Nat.eq_zero_of_le_zero (nf λ w hw hr=>absurd hr (h w hw))
lemma tm (h:ℕ)(f:ℕ->Y W->J)(d:J)(l m g e n z:ℕ)(v:Y W)(j:∀ w∈v,SpOk l w)(go:(X->X->J)->Y X->J) : gd h f d l m g e n z v go=go (bm (s7 n e (lv h f m g e (Nat.pred n) z v))) (v.map (bk d l (d7 d l v))):=by
 rw[<-th j];unfold gd s7
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma wd {d:ℕ}{f:ℕ->Y W->J}{m g e n z:ℕ}{v:Y W}{a c:W}{j k:J}{s p q x y:ℕ}(u:d< s) : lv d f m g e n z v a c j k s p q x y=xv f m g e n z v a c j k s p q x y:=by
 have hb:Nat.ble s d=false:=E0.2 λ h=>by have:=G7 h;omega
 unfold lv;rw[hb]
lemma lx {d n e:ℕ}{f:ℕ->Y W->J}{m g n' z:ℕ}{v:Y W}{a c:W}{k u:J}{s p q x y:ℕ}(j:d< s)(h:s7 n e (lv d f m g e n' z v) a c k u s p q x y=false) : s7 n e (xv f m g e n' z v) a c k u s p q x y=false:=by
 unfold s7 at h⊢
 cases b1:Nat.ble n e<;>cases b2:Nat.ble (Nat.succ n) e<;>simp only[b1,b2,B3,B4,f0,f1,f2,bR,wd j] at h⊢<;>exact h
lemma rl {j n e:ℕ}{f:ℕ->Y W->J}{m g u z:ℕ}{v:Y W}{d h:J}{l o:ℕ}{a c:W}(ha:SpOk l a)(hc:SpOk l c)(k:j< (d6 h a c).s)(hp:bm (s7 n e (lv j f m g e u z v)) (bk d l o a) (bk d l o c)=false) : s7 n e (xv f m g e u z v) a c (Nat.beq (rv d h l o a c) 0) (Nat.beq (rv d h l o c a) 0) (d6 h a c).s (d6 h a c).p (d6 h a c).q (d6 h a c).a (d6 h a c).b=false :=
 lx k (el ha hc hp h)
lemma zq {R0 R1:ℕ->ℕ}{m T:ℕ}(h2:∀ d a b,(R1 a=0∨R1 b=0)->Al R1 d a b){k t:ℕ}{S:I ℕ}(hl:Live R0 m T k t S)(hm:a7 m T k t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) : Live R1 m T k t S∨∃ k0 d a b S1,k=k0+1∧R1 a≠0∧R1 b≠0∧Bi R0 d a b S S1∧Live R0 m T k0 t S1:=by
 induction hl with
 | stop=>exact A5 .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ
  have j:a^^^m∉C m (Q∪((insert a U:I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[F4,E2,G3] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A5 (A4 (by simp[hx]))
  have v:a^^^m∉U:=λ h=>j (A5 (A4 (by simp[h])));have f:R1 (a^^^m)=0:=by by_contra h;exact j (A5 (A5 h))
  have h0:a7 m T k t (C m (Q∪((insert (a^^^m) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (A5 (A4 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A4 (A5 (A5 hx))
   · simp only[F4,E2,G3] at hx
     rcases hx with rfl|hx
     · exact A5 rfl
     · exact A4 (A5 (A4 (by simp[hx])))
   · exact A4 (A4 hx)
  rcases ih h0 with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,n⟩,hl1⟩
  · exact A5 (.un h)
  · have nx:x≠a^^^m:=λ e=>hx (e ▸ f);have ny:y≠a^^^m:=λ e=>hy (e ▸ f)
    have h1:a^^^m∈V:=by
     have:a^^^m∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
     ext z;by_cases hz:z=a^^^m
     · subst hz;simp[v,C8 nx,C8 ny]
     · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A6,hz,H4,H1,ne_eq,G9,true_and] at this⊢
       exact this
    refine A4 ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,n⟩,?_⟩
    · rw[eU];ext z;simp only[A6];grind
    · ext z;simp only[A6];grind
    · refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[E7,E1 h1]
      rw[this];exact hl1
 | @bi k t d0 a b U hab hal0 hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ;have h3:Bi R0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,hal0⟩
  by_cases hW:R1 a≠0∧R1 b≠0
  · exact A4 ⟨k,d0,a,b,_,rfl,hW.1,hW.2,h3,hl⟩
  have n:Al R1 d0 a b:=h2 _ _ _ (by by_contra hc;push Not at hc;exact hW hc)
  have j:op d0 a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[F4,E2,G3] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A5 (A4 (by simp[hx]))
  have v:op d0 a b∉U:=λ h=>j (A5 (A4 (by simp[h])));have f:R1 (op d0 a b)=0:=by by_contra h;exact j (A5 (A5 h))
  have h0:a7 m T k t (C m (Q∪((insert (op d0 a b) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (A5 (A4 (by simp))) (A5 (A4 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A4 (A5 (A5 hx))
   · simp only[F4,E2,G3] at hx
     rcases hx with rfl|hx
     · exact A5 rfl
     · exact A4 (A5 (A4 (by simp[hx])))
   · exact A4 (A4 hx)
  rcases ih h0 with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
  · exact A5 (.bi hab n h)
  · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ f);have ny:y≠o:=λ e=>hy (e ▸ f)
    have h1:o∈V:=by
     have:o∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase o)):=by
     ext z;by_cases hz:z=o
     · subst hz;simp[v,C8 nx,C8 ny]
     · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A6,hz,H4,H1,ne_eq,G9,true_and] at this⊢
       exact this
    refine A4 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
     ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
    · rw[eU];ext z;simp only[A6];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
    · ext z;simp only[A6];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
    · refine .bi hab hal0 ?_
      have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E7,<-ho,E1 h1]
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
 | bi hab _ _ ih=>exact .bi hab (vf _ _ _) ih
lemma LiveGt.mono {R:ℕ->ℕ}{e f m T k t:ℕ}{S:I ℕ}(h:LiveGt R f m T k t S)(j:e≤ f):LiveGt R e m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi _ _ d _ _ _ hab hg _ ih=>exact .bi (d:=d) hab (hg.imp id λ hh=>by omega) ih
lemma Live.toGt {R:ℕ->ℕ}(f:RR R){e m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):LiveGt R e m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi k t d a b U hab hal _ ih =>refine .bi hab (A5 ?_) ih;by_contra hc;push Not at hc;exact f d a b hc.1 hc.2 hal
lemma Live.toGt0 {R:ℕ->ℕ}{m T k t:ℕ}{S:I ℕ}(f:Live Z0 m T k t S)(h:a7 m T k t (C m S)):LiveGt R 0 m T k t S:=by
 induction f with
 | stop=>exact .stop
 | @un k t a U f ih =>have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;exact .un (ih (hu.min f h).2)
 | @bi k t d a b U hab hal f ih =>have hb:Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have h0:op d a b≠0:=λ e=>hb.fresh f h (by rw[e];simp[C]);exact .bi hab (A4 (by omega)) (ih (hb.min f h).2)
lemma vq {R:ℕ->ℕ}(hR:RR R)(h7:∀ d a b,(R a=0∨R b=0)->Al R d a b){h4 m T:ℕ}{k t:ℕ}{S:I ℕ}(hl:LiveGt R h4 m T k t S)(hm:a7 m T k t (C m ({x|R x≠0}∪(S:Set ℕ)))) : Live R m T k t S∨∃ k0 d a b S1,k=k0+1∧R a≠0∧R b≠0∧h4< op d a b ∧ Bi Z0 d a b S S1∧LiveGt R (op d a b) m T k0 t S1:=by
 induction hl with
 | stop=>exact A5 .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ
  have j:a^^^m∉C m (Q∪((insert a U:I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.toZ0.steps.widen λ x hx=>?_;simp only[F4,E2,G3] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A5 (A4 (by simp[hx]))
  have h0:a^^^m∉U:=λ h=>j (A5 (A4 (by simp[h])));have f:R (a^^^m)=0:=by by_contra h;exact j (A5 (A5 h))
  have n:a7 m T k t (C m (Q∪((insert (a^^^m) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (A5 (A4 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A4 (A5 (A5 hx))
   · simp only[F4,E2,G3] at hx
     rcases hx with rfl|hx
     · exact A5 rfl
     · exact A4 (A5 (A4 (by simp[hx])))
   · exact A4 (A4 hx)
  rcases ih n with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt,⟨hxy,V,e1,rfl,h2⟩,hl1⟩
  · exact A5 (.un h)
  · have nx:x≠a^^^m:=λ e=>hx (e ▸ f);have ny:y≠a^^^m:=λ e=>hy (e ▸ f)
    have v:a^^^m∈V:=by
     have:a^^^m∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
     ext z;by_cases hz:z=a^^^m
     · subst hz;simp[h0,C8 nx,C8 ny]
     · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A6,hz,H4,H1,ne_eq,G9,true_and] at this⊢
       exact this
    refine A4 ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,hgt,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,h2⟩,?_⟩
    · rw[eU];ext z;simp only[A6];grind
    · ext z;simp only[A6];grind
    · refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[E7,E1 v]
      rw[this];exact hl1
 | @bi k t d0 a b U hab hgt0 hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ;have h6:Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,vf _ _ _⟩
  have j:op d0 a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.toZ0.steps.widen λ x hx=>?_;simp only[F4,E2,G3] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A5 (A4 (by simp[hx]))
  have h0:op d0 a b∉U:=λ h=>j (A5 (A4 (by simp[h])));have f:R (op d0 a b)=0:=by by_contra h;exact j (A5 (A5 h))
  have n:a7 m T k t (C m (Q∪((insert (op d0 a b) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (A5 (A4 (by simp))) (A5 (A4 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A4 (A5 (A5 hx))
   · simp only[F4,E2,G3] at hx
     rcases hx with rfl|hx
     · exact A5 rfl
     · exact A4 (A5 (A4 (by simp[hx])))
   · exact A4 (A4 hx)
  by_cases hW:R a≠0∧R b≠0
  · have h1:h4< op d0 a b:=hgt0.resolve_left (by push Not;exact hW)
    rcases ih n with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    · exact A4 ⟨k,d0,a,b,_,rfl,hW.1,hW.2,h1,h6,h.toGt hR⟩
    · have h3:op d x y≠op d0 a b:=by
       intro e;have h8:Bi Z0 d x y (insert (op d0 a b) U) (insert (op d x y) V):=⟨hxy,V,e1,rfl,hal'⟩;exact h8.fresh hl1.toZ0 (n.mono (v0 G5)) (b6 _ _ (by rw[e];simp))
      rcases lt_or_gt_of_ne h3 with hlt|hgt
      · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ f);have ny:y≠o:=λ e=>hy (e ▸ f)
        have v:o∈V:=by
         have:o∈insert x (insert y V):=by rw[<-e1];simp
         simp at this;rcases this with h|h|h
         · exact absurd h.symm nx
         · exact absurd h.symm ny
         · exact h
        have eU:U=insert x (insert y (V.erase o)):=by
         ext z;by_cases hz:z=o
         · subst hz;simp[h0,C8 nx,C8 ny]
         · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
           simp only[A6,hz,H4,H1,ne_eq,G9,true_and] at this⊢
           exact this
        refine A4 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
         ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
        · rw[eU];ext z;simp only[A6];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
        · ext z;simp only[A6];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
        · refine .bi (d:=d0) hab (A4 hlt) ?_
          have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E7,<-ho,E1 v]
          rw[this];exact hl1
      · refine A4 ⟨k0+1,d0,a,b,insert (op d0 a b) U,rfl,hW.1,hW.2,h1,h6,?_⟩;rw[e1];exact .bi (d:=d) hxy (A4 hgt) (hl1.mono (le_of_lt hgt))
  · have h5:R a=0∨R b=0:=by by_contra hc;push Not at hc;exact hW hc
    have h2:Al R d0 a b:=h7 _ _ _ h5
    rcases ih n with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    · exact A5 (.bi hab h2 h)
    · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ f);have ny:y≠o:=λ e=>hy (e ▸ f)
      have v:o∈V:=by
       have:o∈insert x (insert y V):=by rw[<-e1];simp
       simp at this;rcases this with h|h|h
       · exact absurd h.symm nx
       · exact absurd h.symm ny
       · exact h
      have eU:U=insert x (insert y (V.erase o)):=by
       ext z;by_cases hz:z=o
       · subst hz;simp[h0,C8 nx,C8 ny]
       · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
         simp only[A6,hz,H4,H1,ne_eq,G9,true_and] at this⊢
         exact this
      refine A4 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
       ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
      · rw[eU];ext z;simp only[A6];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
      · ext z;simp only[A6];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
      · refine .bi (d:=d0) hab (A5 h5) ?_
        have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E7,<-ho,E1 v]
        rw[this];exact hl1
lemma fy {R0 R1:ℕ->ℕ}{m T:ℕ}(h0:∀ d a b,(R1 a=0∨R1 b=0)->Al R1 d a b){k t:ℕ}{f:J}{a b:ℕ}{S S1:I ℕ}(h5:R1 a=0∨R1 b=0)(hb:Bi R0 f a b S S1)(hl:Live R0 m T k t S1)(hm:a7 m T (k+1) t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) : Live R1 m T k t S1∨∃ k0 d x y S',k+1=k0+1∧R1 x≠0∧R1 y≠0∧Bi R0 d x y S S'∧Live R0 m T k0 t S':=by
 obtain⟨h1,U,rfl,rfl,j⟩:=hb;set Q:Set ℕ:={x|R1 x≠0} with hQ
 have v:op f a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
  intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[F4,E2,G3] at hx
  rcases hx with rfl|hx
  · exact hg
  · exact A5 (A4 (by simp[hx]))
 have h2:op f a b∉U:=λ h=>v (A5 (A4 (by simp[h])));have n:R1 (op f a b)=0:=by by_contra h;exact v (A5 (A5 h))
 have h3:a7 m T k t (C m (Q∪((insert (op f a b) U:I ℕ):Set ℕ))):=by
  intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=f) (a:=a) (b:=b) (A5 (A4 (by simp))) (A5 (A4 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
  · exact A4 (A5 (A5 hx))
  · simp only[F4,E2,G3] at hx
    rcases hx with rfl|hx
    · exact A5 rfl
    · exact A4 (A5 (A4 (by simp[hx])))
  · exact A4 (A4 hx)
 rcases zq h0 hl h3 with h|⟨k0,d,x,y,S2,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
 · exact A5 h
 · set o:=op f a b with ho;have nx:x≠o:=λ e=>hx (e ▸ n);have ny:y≠o:=λ e=>hy (e ▸ n)
   have h4:o∈V:=by
    have:o∈insert x (insert y V):=by rw[<-e1];simp
    simp at this;rcases this with h|h|h
    · exact absurd h.symm nx
    · exact absurd h.symm ny
    · exact h
   have eU:U=insert x (insert y (V.erase o)):=by
    ext z;by_cases hz:z=o
    · subst hz;simp[h2,C8 nx,C8 ny]
    · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
      simp only[A6,hz,H4,H1,ne_eq,G9,true_and] at this⊢
      exact this
   refine A4 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
    ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
   · rw[eU];ext z;simp only[A6];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
   · ext z;simp only[A6];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
   · refine .bi h1 j ?_
     have:insert (op f a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E7,<-ho,E1 h4]
     rw[this];exact hl1
lemma y5 {R0:ℕ->ℕ}{m T a k t:ℕ}{d:J}{x y:ℕ}{S S1 S2:I ℕ}(hu:Un m a S S1)(f:a^^^m∉S)(nx:x≠a^^^m)(v:y≠a^^^m)(hb:Bi R0 d x y S1 S2)(hl:Live R0 m T k t S2) : ∃ S',Bi R0 d x y S S'∧Live R0 m T (k+1) (t+1) S':=by
 obtain⟨U,eS,e⟩:=hu;obtain⟨u,V,e1,e2,hal'⟩:=hb;have j:a^^^m∉U:=λ h=>f (by rw[eS];simp[h])
 have n:a^^^m∈V:=by
  have:a^^^m∈insert x (insert y V):=by rw[<-e1,e];simp
  simp at this;rcases this with h|h|h
  · exact absurd h.symm nx
  · exact absurd h.symm v
  · exact h
 have eU:U=insert x (insert y (V.erase (a^^^m))):=by
  ext z;by_cases hz:z=a^^^m
  · subst hz;simp[j,C8 nx,C8 v]
  · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[<-e,e1]
    simp only[A6,hz,H4,H1,ne_eq,G9,true_and] at this⊢
    exact this
 refine⟨insert a (insert (op d x y) (V.erase (a^^^m))),
  ⟨u,insert a (V.erase (a^^^m)),?_,?_,hal'⟩,?_⟩
 · rw[eS,eU];ext z;simp only[A6];grind
 · ext z;simp only[A6];grind
 · refine .un ?_
   have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[E7,E1 n]
   rw[this,<-e2];exact hl
lemma StOk.frz {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S):StOk P T l k t z (frz v) S:=by obtain⟨b,h1,h2,h3⟩:=d.bud;refine⟨vs d.rep,vt d.wok,sx d.good,sy d.spok,b,h1,h2,?_⟩;rw[h3];exact i5 λ j _=>by rw[vr]
lemma ti (F:ℕ->ℕ->ℕ->Y W->J)(l m g k t z:ℕ)(v:Y W)(y:ℕ)(h:mv F l m g k t z v y=false) : w7 (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v em=false ∧ ∀ s,t=s+1->ei (pos' s) l (λ q z v=>iw s l (k - s) v (λ y => bif w7 (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (ij q) then true else prd s (λ s=>ei (pos' s) l (λ q' z v=>iw s l (k - 1 - s) v (λ y => w7 (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (il q q'))) m g (k - 1 - s - y) v.length z (q+1) v))) m g (k - s - y) v.length z 0 (frz v)=false:=by
 change(@Bool.rec (λ_=>J) (prd t (λ s=>(λ v'=>ei (pos s) l (λ q z v=>iw s l (k - s) v (λ y =>
   (@Bool.rec (λ_=>J) (prd s (λ s=>ei (pos s) l (λ q' z v=>iw s l (k - 1 - s) v (λ y =>
    w7 (F (k - 3) s) (pos s) l m g (k - 2 - s - y) (j0 v) z v (il q q')))
    m g (k - 1 - s - y) (j0 v) z (q+1) v)) true
    (w7 (F (k - 2) s) (pos s) l m g (k - 1 - s - y) (j0 v) z v (ij q)):J))) m g (k - s - y) (j0 v) z 0 v')
   (frz v))) true
   (w7 (F (k - 1) t) (pos t) l m g (k - t - y) (j0 v) z v em):J)=false at h
 simp only[n9] at h;simp only[bR,w9] at h
 cases h1:w7 (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v em with
 | true=>rw[h1] at h;simp at h
 | false =>
  rw[h1,B3] at h;refine⟨rfl,?_⟩;rintro s rfl;dsimp only[prd] at h
  cases hp:pos' s<;>simp only[hp,cond_true,cond_false] at h⊢<;>exact h
lemma NK.sizeB {m T k e t:ℕ}{S S1:I ℕ}{d:J}{a b n y:ℕ}(hn:S.card=n)(h:Min R m T (e+1) t S)(u:e+1≤ k)(hb:Bi R d a b S S1)(f:Live R m T e t S1)(j:y=0∨(y=1∧n+t=k∧NK R m T (e+1) t S)):S1.card≤ k - t - y:=by
 have hs:=(hb.min f h.2).size.1
 rcases j with rfl|⟨rfl,h1,h2⟩
 · omega
 · have:=h2.1 d a b S1 e rfl hb f;omega
lemma NK.sizeU {m T k d t:ℕ}{S S1:I ℕ}{a n y:ℕ}(hn:S.card=n)(f:Min R m T (d+1) (t+1) S)(j:d+1≤ k)(hb:Un m a S S1)(e:Live R m T d t S1)(h:y=0∨(y=1∧n+(t+1)=k∧NK R m T (d+1) (t+1) S)):S1.card≤ k - t - y:=by
 have hs:=(hb.min e f.2).size.1
 rcases h with rfl|⟨rfl,h1,h2⟩
 · omega
 · have:=h2.2 a S1 d t rfl rfl hb e;omega
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma di {f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_127906__k14.X->V_meta_127906__k14.X->J)->Y V_meta_127906__k14.X->J}(u:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(j:S'.card≤ e)(hb:Bi R d' x y S S')(hl:Live R m T k' t S')(h0:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (bk d l (d7 d l v)) -> h (bk d l (d7 d l v) a) (bk d l (d7 d l v) c)=false∨h (bk d l (d7 d l v) c) (bk d l (d7 d l v) a)=false)(hp:w7 f d l m g e n z v go=false):∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw[we _ _ _ _ _ _ _ _ _ u.spok] at hp;obtain⟨a,ha,rfl⟩:=u.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=u.rep.mem.1 hb.sub.2.1
 rcases h0 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=dy X u hm hk hd hn j hb hl ha hc h;exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,n7],by rw[e,nh]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=dy X u hm hk hd hn j hb.symm hl hc ha h;exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,n7,g7],by rw[e,nh]⟩) id⟩
lemma cg {a1:ℕ}{f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{a c:W}{d':J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(b0:S'.card≤ e)(hb:Bi R d' a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(a2:a1< (d6 d' a c).s)(hp:bm (s7 n e (lv a1 f m g e (Nat.pred n) z v)) (bk d l (d7 d l v) a) (bk d l (d7 d l v) c)=false) : ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=d6 d' a c∨w∈v:=by
 subst hd hn;have q8:=hb.min hl hm.2;have a4:=hl.pos;have q5:=hb.fresh hl hm.2
 have q4:∀ w∈v,w.s≠(d6 d' a c).s:=λ w hw e=>q5 (by
  rw[<-n7,<-e];exact b6 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have h9:(d6 d' a c).s≠0:=λ e=>q5 (by rw[<-n7,e];simp[C]);have q0:(d6 d' a c).s≠m:=λ e=>q5 (by rw[<-n7,e];simp[C]);obtain⟨r0,a3,h6⟩:=ak (d6 d' a c) v q4;obtain⟨s1,s2,s3,s4⟩:=gi q4 a3 hs.rep.1 ha hc hb.1;have hp:=rl (hs.spok a ha) (hs.spok c hc) a2 hp;generalize hoa:Nat.beq (rv (pos' t) d' l (d7 (pos' t) l v) a c) 0=da at hp;generalize hoc:Nat.beq (rv (pos' t) d' l (d7 (pos' t) l v) c a) 0=dc at hp
 have q3:∀ {x y:W},(∀ i,(Nat.land (sp (pos' t) l x.s) (d7 (pos' t) l v)).testBit i=true->bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) ->
   rv (pos' t) d' l (d7 (pos' t) l v) x y=0:=by
  intro x y hu;unfold rv;generalize Nat.land (sp (pos' t) l x.s) (d7 (pos' t) l v)=u at *
  cases d'
  · simp only[B3,nl,nx] at hu⊢;apply A9;intro i;have:=hu i;rw[B6,A7];cases h1:u.testBit i<;>simp_all
  · simp only[B4,nl,rx] at hu⊢;apply A9;intro i;have:=hu i;rw[A7,D0];cases h1:u.testBit i<;>simp_all
 have fa:a.s∉S'->da=true:=λ h=>by
  rw[<-hoa,q3 λ i hi=>df X hs.rep hb hl ha h hi];rfl
 have fc:c.s∉S'->dc=true:=λ h=>by
  rw[<-hoc,q3 λ i hi=>df X hs.rep hb.symm hl hc h hi];rfl
 have b2:2≤ v.length:=by
  rw[<-hs.rep.card];have:({a.s,c.s}:I ℕ)⊆S:=by intro x hx;simp at hx;rcases hx with rfl|rfl;exacts [hb.sub.1,hb.sub.2.1]
  have h2:=G4 this;rwa[Finset.card_pair hb.1] at h2
 have b1:Nat.pred v.length+1=v.length:=by simp[Nat.pred_eq_sub_one];omega
 have h7:∀ {ka kc:J} {r:Y W},ka=decide (a.s∈S')->kc=decide (c.s∈S')->Shape (d6 d' a c) a c v ka kc r ->
   r.length=S'.card∧StOk P T l k t (z+(a.c&&&c.c) - (d6 d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
   ∀ w∈r,w=d6 d' a c∨w∈v:=by
  intro ka kc r h1 h2 h3;have:=(x8 X hs hm hk hb hl ha hc h1 h2 h3).1;exact⟨this.rep.card.symm,this,λ w hw=>h3.mem hw⟩
 have q7:∀ {z':ℕ} {r:Y W} {mk:(Y W->J)->J},(∀ h,mk h=h r)->StOk P T l k t z' r S'->(∀ w∈r,w=d6 d' a c∨w∈v) ->
   c6 f g mk z'=false->∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=d6 d' a c∨w∈v :=
  λ{z' r mk} h1 h2 h3 h4=>⟨z',r,f5 X h1 h2 q8 hk h4,h2,h3⟩
 by_cases q1:a.s∈S'<;>by_cases q2:c.s∈S'
 · obtain⟨c1,c3,c4⟩:=h7 (by simp[q1]) (by simp[q2]) s4;have j:=s4.len;simp at j;have h5:=(x8 X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s4).2;have q6:Nat.beq (Nat.land (z+(a.c&&&c.c) - (d6 d' a c).c - a.c) g) g=true:=by simpa using h5 false true (λ_=>rfl) (λ h=>by simp at h)
   have h0:=i9 (f6 hp (λ h=>by omega) (λ h=>by omega)) h9 q0 (h5 da dc (λ_=>rfl) (λ_=>rfl)) h6
   exact q7 (λ_=>rfl) c3 c4 ((g4 h0).2.2.2 (by omega) q6)
 · obtain⟨c1,c3,c4⟩:=h7 (by simp[q1]) (by simp[q2]) s2;have j:=s2.len;simp only[B4,B3] at j;have h5:=(x8 X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s2).2;have q6:Nat.beq (Nat.land (z+(a.c&&&c.c) - (d6 d' a c).c - a.c) g) g=true:=by simpa using h5 false true (λ_=>rfl) (λ h=>by simp at h)
   have h0:=i9 (f6 hp (λ h=>by omega) (λ h=>A4 (fc q2))) h9 q0 (h5 da dc (λ_=>rfl) (λ h=>by rw[fc q2] at h;simp at h)) h6
   have h8:=(g4 h0).2.1 (fc q2) (by omega) q6;rw[bq] at h8;exact⟨_,_,h8,by simpa using c3,c4⟩
 · obtain⟨c1,c3,c4⟩:=h7 (by simp[q1]) (by simp[q2]) s3;have j:=s3.len;simp only[B4,B3] at j;have h5:=(x8 X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s3).2;have h0:=i9 (f6 hp (λ h=>by omega) (λ h=>A5 (fa q1))) h9 q0 (h5 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ_=>rfl)) h6
   exact q7 (λ h=>bq _ _ h) (by simpa using c3) c4 ((g4 h0).2.2.1 (fa q1) (by omega))
 · obtain⟨c1,c3,c4⟩:=h7 (by simp[q1]) (by simp[q2]) s1;have j:=s1.len;simp only[B3] at j;have h5:=(x8 X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s1).2;have h0:=i9 (f6 hp (λ h=>⟨fa q1,fc q2⟩) (λ h=>A5 (fa q1))) h9 q0 (h5 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ h=>by rw[fc q2] at h;simp at h)) h6
   have h8:=(g4 h0).1 (fa q1) (fc q2);rw[yb] at h8;exact⟨_,_,h8,by simpa using c3,c4⟩
lemma tk {h0:ℕ}{f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_127906__k14.X->V_meta_127906__k14.X->J)->Y V_meta_127906__k14.X->J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(j:S'.card≤ e)(hb:Bi R d' x y S S')(hl:Live R m T k' t S')(u:h0< op d' x y)(h4:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (bk d l (d7 d l v)) -> h (bk d l (d7 d l v) a) (bk d l (d7 d l v) c)=false∨h (bk d l (d7 d l v) c) (bk d l (d7 d l v) a)=false)(hp:gd h0 f d l m g e n z v go=false):∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw[tm _ _ _ _ _ _ _ _ _ _ hs.spok] at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases h4 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=cg X hs hm hk hd hn j hb hl ha hc (by rw[n7];exact u) h;exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,n7],by rw[e,nh]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=cg X hs hm hk hd hn j hb.symm hl hc ha (by rw[n7,g7];exact u) h;exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,n7,g7],by rw[e,nh]⟩) id⟩
lemma kd {R:ℕ->ℕ}(hR:RR R){F:ℕ->ℕ->ℕ->Y W->J}(hF:∀ {R':ℕ->ℕ},RR R'->∀ (k t z:ℕ) (v:Y W) (S:I ℕ),F k t z v=false->StOk P T l k t z v S->xm R' v->∀ k'≤ k,¬ Min R' m T k' t S){k t z y:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(a1:xm R v)(z3:2≤ v.length)(h:mv F l m g k t z v y=false):∀ k'≤ k,Min R m T k' t S->(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S))->False:=by
 intro k' hk hm hy;obtain⟨hA,hN⟩:=ti F l m g k t z v y h;have q0:=hs.rep.card
 have q6:∀ {R':ℕ->ℕ} {v r:Y W} {o:ℕ},xm R' v->(∀ w∈r,(w.s=o∧w.r=0)∨w∈v)->xm R' r:=by
  intro R' v r o hv hr w hw
  rcases hr w hw with ⟨_,h⟩|h
  · exact A5 h
  · exact hv w h
 have q7:∀ {R':ℕ->ℕ} {v r:Y W} {a:W},xm R' v->(∀ w∈r,w=i7 l m a∨w∈v)->xm R' r:=by
  intro R' v r o hv hr w hw
  rcases hr w hw with h|h
  · exact A5 (by rw[h];rfl)
  · exact hv w h
 have q3:∀ {k0:ℕ} {d:J} {a b:ℕ} {S1:I ℕ},k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->False:=by
  intro k0 d a b S1 hk' hb hl;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
  obtain⟨z',r,hf,b0,h0⟩:=di X hs hm (by omega) rfl rfl (NK.sizeB q0 hm hk hb hl hy) hb hl (λ h xs hp a c ha hc hax hcy hxs=>by
   subst hxs;refine ii hp (C0 ha) (C0 hc) ?_ ?_
   · intro e;have:a.s=c.s:=congrArg V_meta_127906__k14.X.s e;exact hb.1 (by rw[<-hax,<-hcy,this])
   · by_contra hc';push Not at hc';obtain⟨_,U,_,_,q8⟩:=hb;have h1:a.r=R a.s:=(a1 a ha).resolve_left hc'.1;have h2:c.r=R c.s:=(a1 c hc).resolve_left hc'.2;have g1:a.r≠0:=hc'.1;have g2:c.r≠0:=hc'.2;rw[<-hax,<-hcy] at q8
     exact hR _ _ _ (by rw[<-h1];exact g1) (by rw[<-h2];exact g2) q8) hA
  exact hF hR _ _ _ _ _ hf b0 (q6 a1 h0) k0 (by simpa using hk) (hb.min hl hm.2)
 classical
 let R1:ℕ->ℕ:=λ x=>if x∈S then 3 else 0
 have v3:RR R1:=by
  intro d' x y hx hy q8;have y0:x∈S:=by by_contra h';simp[R1,h'] at hx
  have b1:y∈S:=by by_contra h';simp[R1,h'] at hy
  simp only[Al,R1,if_pos y0,if_pos b1] at q8
  cases d'<;>simp at q8
 have h5:∀ d' x y,(R1 x=0∨R1 y=0)->Al R1 d' x y:=by intro d' x y hxy;unfold Al;rcases hxy with h|h<;>rw[h]<;>cases d'<;>simp
 have a2:xm R1 (frz v):=by intro w hw;right;obtain⟨w0,x1,rfl⟩:=dh hw;have x2:w0.s∈S:=hs.rep.mem.2 ⟨w0,x1,rfl⟩;simp[R1,x2]
 rcases lc k' t S hm (by omega) with
  ⟨k0,d,a,b,S1,rfl,hb,hl⟩|⟨k0,t0,a,d,c,S1,S2,rfl,rfl,hu,hb,hl⟩ |
  ⟨k0,t0,a,a',d,S1,S2,S3,rfl,rfl,hu,hne,hu',hb,hl⟩
 · exact q3 rfl hb hl
 · obtain⟨k,rfl⟩:∃ j,k=j+2:=⟨k - 2,by omega⟩;have q1:=hb.live hl;have h4:a^^^m∉S:=λ h=>hu.fresh q1 hm.2 (b6 _ _ (by simpa using h))
   have v4:a7 m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S1:Set ℕ))):=by
    intro q u hu' hq hqt hsol;refine hm.2 (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (b6 _ _ (by simpa using hu.sub.1)) (hsol.widen ?_));rintro x ((hx|hx)|hx)
    · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
      exact A4 (A5 h9)
    · have q5:=hu.sub.2 hx;simp only[A6] at q5
      rcases q5 with rfl|q5
      · exact A5 rfl
      · exact A4 (A5 q5)
    · exact A4 (A4 hx)
   have u1:R1 (a^^^m)=0∨R1 c=0:=A5 (by simp[R1,h4])
   rcases fy h5 u1 hb hl v4 with hl'|⟨k1,d',x,y,S1',hk1,hx,b1,f,hl1'⟩
   · have f:Bi R1 d (a^^^m) c S1 S2:=by
      obtain⟨c4,U,e1,e2,_⟩:=hb;exact⟨c4,U,e1,e2,h5 _ _ _ (A5 (by simp[R1,h4]))⟩
     have a4:=hs.frz;obtain⟨wa,v1,rfl⟩:=a4.rep.mem.1 hu.sub.1;have h2:=hN t0 rfl;obtain⟨z1,r1,h3,n,q2⟩:=w8 X (k:=k+1) a4 hm (by omega) (na v).symm (NK.sizeU q0 hm hk hu q1 hy) hu q1 v1 (by omega) h2;have h6:Min R1 m T (k0+1) t0 S1:=⟨f.live hl',(hu.min q1 hm.2).2⟩;obtain⟨y1,c3,v2⟩:=m4 X n h6 (by omega);have h3:=(c3 _).symm.trans h3;beta_reduce at h3;rw[Bool.cond_eq_ite] at h3
     split_ifs at h3 with hf2
     rw[Bool.not_eq_true] at hf2
     obtain⟨z',r,hf,b0,h0⟩:=di X n h6 (by omega) rfl rfl (NK.sizeB n.rep.card h6 (by omega) f hl' v2) f hl' (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact A5 (ik (by rw[List.map_map];simpa[Function.comp_def,bk] using n.rep.1) hp (C0 ha) hax (C0 hc) (λ e=>f.1 (by rw[<-hcy,<-e];rfl)))) hf2
     exact hF v3 _ _ _ _ _ hf b0 (q6 (q7 a2 q2) h0) k0 (by simpa using hk) (f.min hl' h6.2)
   · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
     have c0:y∈S:=by by_contra h';simp[R1,h'] at b1
     obtain⟨S',u0,u2⟩:=y5 hu h4 (λ e=>h4 (e ▸ h9)) (λ e=>h4 (e ▸ c0)) f hl1';exact q3 (by omega) u0 u2
 · obtain⟨k,rfl⟩:∃ j,k=j+3:=⟨k - 3,by omega⟩;have q1:=hb.live hl;have a3:=hu'.live q1;have h4:a^^^m∉S:=λ h=>hu.fresh a3 hm.2 (b6 _ _ (by simpa using h));have c2:a'^^^m∉S1:=λ h=>hu'.fresh q1 (hu.min a3 hm.2).2 (b6 _ _ (by simpa using h))
   have c1:a'^^^m∉S:=by
    intro h0
    have u4:a'^^^m≠a:=by intro eq;apply hne;have:=congrArg (·^^^m) eq;rw[Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at this;exact this
    obtain⟨U,eS,w2⟩:=hu;rw[eS,A6] at h0
    rcases h0 with h1|h1
    · exact u4 h1
    · exact c2 (by rw[w2];simp[h1])
   have w1:a7 m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S2:Set ℕ))):=by
    intro q u hu1 hq hqt hsol
    refine hm.2 (q+2) (u+2) (by omega) (by omega) (by omega)
     (.un (a:=a) (b6 _ _ (by simpa using hu.sub.1))
      (.un (a:=a') (by
       have h1:=hu.sub.2 hu'.sub.1;simp only[A6] at h1
       rcases h1 with rfl|h1
       · exact A5 rfl
       · exact A4 (b6 _ _ (by simpa using h1))) (hsol.widen ?_)))
    rintro x ((hx|hx)|hx)
    · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
      exact A4 (A4 (A5 h9))
    · have h8:=hu'.sub.2 hx;simp only[A6] at h8
      rcases h8 with rfl|h8
      · exact A5 rfl
      · have h7:=hu.sub.2 h8;simp only[A6] at h7
        rcases h7 with rfl|h7
        · exact A4 (A5 rfl)
        · exact A4 (A4 (A5 h7))
    · exact A4 (A4 (A4 hx))
   have u1:R1 (a^^^m)=0∨R1 (a'^^^m)=0:=A5 (by simp[R1,h4])
   rcases fy h5 u1 hb hl w1 with hl'|⟨k1,d',x,y,S2',hk1,hx,b1,hb2,hl2'⟩
   · have f:Bi R1 d (a^^^m) (a'^^^m) S2 S3:=by
      obtain⟨c4,U,e1,e2,_⟩:=hb;exact⟨c4,U,e1,e2,h5 _ _ _ (A5 (by simp[R1,h4]))⟩
     have a4:=hs.frz;obtain⟨wa,v1,rfl⟩:=a4.rep.mem.1 hu.sub.1;have h2:=hN (t0+1) rfl;obtain⟨z1,r1,h3,n,q2⟩:=w8 X (k:=k+2) a4 hm (by omega) (na v).symm (NK.sizeU q0 hm hk hu a3 hy) hu a3 v1 (by omega) h2;have h6:Min R1 m T (k0+2) (t0+1) S1:=⟨hu'.live (f.live hl'),(hu.min a3 hm.2).2⟩;obtain⟨y1,c3,v2⟩:=m4 X n h6 (by omega);have h3:=(c3 _).symm.trans h3;beta_reduce at h3;rw[Bool.cond_eq_ite] at h3
     split_ifs at h3 with hf2
     obtain⟨wa',hwa',rfl⟩:=n.rep.mem.1 hu'.sub.1;obtain⟨z2,r2,b2,q4,u3⟩:=w8 X (k:=k+1) n h6 (by omega) rfl (NK.sizeU n.rep.card h6 (by omega) hu' (f.live hl') v2) hu' (f.live hl') hwa' (by omega) h3;have b3:Min R1 m T (k0+1) t0 S2:=⟨f.live hl',(hu'.min (f.live hl') h6.2).2⟩;obtain⟨y2,x0,z0⟩:=m4 X q4 b3 (by omega);have b2:=(x0 _).symm.trans b2;beta_reduce at b2
     obtain⟨z',r,hf,b0,h0⟩:=di X q4 b3 (by omega) rfl rfl (NK.sizeB q4.rep.card b3 (by omega) f hl' z0) f hl' (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact A5 (iq (by rw[List.map_map];simpa[Function.comp_def,bk] using q4.rep.1) hp (C0 ha) hax (C0 hc) hcy)) b2
     exact hF v3 _ _ _ _ _ hf b0 (q6 (q7 (q7 a2 q2) u3) h0) k0 (by simpa using hk) (f.min hl' b3.2)
   · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
     have c0:y∈S:=by by_contra h';simp[R1,h'] at b1
     obtain⟨S1',hb1',hl1'⟩:=y5 hu' c2 (λ e=>c1 (e ▸ h9)) (λ e=>c1 (e ▸ c0)) hb2 hl2';obtain⟨S',u0,u2⟩:=y5 hu h4 (λ e=>h4 (e ▸ h9)) (λ e=>h4 (e ▸ c0)) hb1' hl1';exact q3 (by omega) u0 u2
theorem lu : ∀ (fuel:ℕ) {R:ℕ->ℕ},RR R->∀ (k t z:ℕ) (v:Y W) (S:I ℕ),b7 l m g fuel k t z v=false->StOk P T l k t z v S->xm R v -> ∀ k'≤ k,¬ Min R m T k' t S:=by
 intro fuel
 induction fuel with
 | zero =>intro R _ k t z v S h hs _ k' hk hm;change f3 (pos t) l (k+1 - t) v=false at h;rw[w9,f4 X hs hm hk] at h;exact Bool.noConfusion h
 | succ fuel ih =>
  intro R hR k t z v S h hs hcod k' hk hm;change(@Bool.rec (λ_=>J) (iw t l (k+1 - t) v (λ y=>mv (b7 l m g fuel) l m g k t z v y)) (f3 (pos t) l (k+1 - t) v) (Nat.ble (j0 v) 1):J)=false at h;simp only[n9] at h;rw[bR,w9] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw[h0,B4,f4 X hs hm hk] at h;exact Bool.noConfusion h
  | false =>
   rw[h0,cond_false] at h
   have d:2≤ v.length:=by by_contra hc;rw[B9 (by omega)] at h0;simp at h0
   obtain⟨y,e,f⟩:=m4 X hs hm hk;have hy:=(e _).symm.trans h;beta_reduce at hy;exact kd X hR (λ hR'=>ih hR') hs hcod d hy k' hk hm f
end sound
lemma NK.toR {m T k t:ℕ}{S:I ℕ}(h:NK Z0 m T k t S):NK R m T k t S :=
 ⟨λ d a b S1 k0 e hb hl=>h.1 d a b S1 k0 e (hb.rel λ d a b _=>vf d a b) (hl.rel λ d a b _=>vf d a b),
  λ a S1 k0 t0 e e' hu hl=>h.2 a S1 k0 t0 e e' hu (hl.rel λ d a b _=>vf d a b)⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma gf {R:ℕ->ℕ}(hR:RR R)(h8:∀ d a b,(R a=0∨R b=0)->Al R d a b){K:ℕ}{f:ℕ->ℕ->ℕ->Y W->J}(hF:∀ (k t z:ℕ) (v:Y W) (S:I ℕ),f k t z v=false->StOk P T l k t z v S->(∀ w∈v,w.r=R w.s) -> ∀ n≤ k,LiveGt R (k7 v) m T n t S->a7 m T n t (C m ({x|R x≠0}∪(S:Set ℕ)))->False){k t z y:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(h3:∀ w∈v,w.r=R w.s)(h6:2≤ v.length){n:ℕ}(hk:n≤ k)(hl:LiveGt R (k7 v) m T n t S)(h0:a7 m T n t (C m ({x|R x≠0}∪(S:Set ℕ))))(hy:y=0∨(y=1∧v.length+t=k∧NK Z0 m T n t S))(h2:mv (b7 l m g K) l m g k t z v y=false)(h1:∀ (k0:ℕ) (d:J) (a b:ℕ) (S1:I ℕ),n=k0+1->R a≠0->R b≠0->k7 v< op d a b -> Bi Z0 d a b S S1->Live Z0 m T k0 t S1 -> ∃ z' r,f (k - 1) t z' r=false∧StOk P T l (k - 1) t z' r S1∧∀ w∈r,(w.s=op d a b∧w.r=0)∨w∈v):False:=by
 have h7:Min Z0 m T n t S:=⟨hl.toZ0,h0.mono (v0 G5)⟩
 rcases vq hR h8 hl h0 with hlR|⟨k0,d,a,b,S1,rfl,ha,hb',hlt,hb,hl1⟩
 · exact kd X hR (λ hR'=>lu X K hR') hs (λ w hw=>A4 (h3 w hw)) h6 h2 n hk ⟨hlR,h7.2⟩ (hy.imp id λ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 · obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;obtain⟨z',r,hf,q0,h4⟩:=h1 k0 d a b S1 rfl ha hb' hlt hb hl1.toZ0
   have h9:R (op d a b)=0:=by
    by_contra hne;refine h0 k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen λ x hx=>?_);have e:=hb.sub.2.2 hx;simp only[A6] at e
    rcases e with rfl|e
    · exact A5 (A5 hne)
    · exact A5 (A4 e)
   have h5:k7 r≤ op d a b:=nf λ w hw hr0=>by
    rcases h4 w hw with ⟨e1,_⟩|hwv
    · omega
    · have q4:w.s≤ k7 v:=jx hwv hr0;omega
   refine hF _ _ _ _ _ hf q0 ?_ k0 (by simpa using hk) (hl1.mono h5) ?_
   · intro w hw
     rcases h4 w hw with ⟨e1,e2⟩|h
     · rw[e1,e2,h9]
     · exact h3 w h
   · intro q u hu' hq hqt hs';refine h0 (q+1) u hu' (by omega) (by omega) (.bi (d:=d) (a:=a) (b:=b) (A5 (A4 hb.sub.1)) (A5 (A4 hb.sub.2.1)) (hs'.widen ?_));rintro x ((hx|hx)|hx)
     · exact A4 (A5 (A5 hx))
     · have e:=hb.sub.2.2 hx;simp only[A6] at e
       rcases e with rfl|e
       · exact A5 rfl
       · exact A4 (A5 (A4 e))
     · exact A4 (A4 hx)
lemma or_false' {a b:J}(h:(@Bool.rec (λ_=>J) b true a:J)=false):a=false∧b=false:=by
 clear X
 cases a<;>simp_all
theorem jv {R:ℕ->ℕ}(hR:RR R)(h3:∀ d a b,(R a=0∨R b=0)->Al R d a b){K:ℕ}:∀ (fuel k t z:ℕ) (v:Y W) (S:I ℕ), a6 l m g K fuel k t z v=false->StOk P T l k t z v S->(∀ w∈v,w.r=R w.s) -> ∀ k'≤ k,LiveGt R (k7 v) m T k' t S->a7 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))->False:=by
 intro fuel
 induction fuel with
 | zero =>intro k t z v S h hs _ k' hk hl hmW;change f3 (pos t) l (k+1 - t) v=false at h;have f:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (v0 G5)⟩;rw[w9,f4 X hs f hk] at h;exact Bool.noConfusion h
 | succ fuel ih =>
  intro k t z v S h hs hcod k' hk hl hmW
  change(@Bool.rec (λ_=>J) (iw t l (k+1 - t) v (λ y=>@Bool.rec (λ_=>J) (mv (b7 l m g K) l m g k t z v y) true
    (gd (k7 v) (a6 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) (j0 v) z v mf))) (f3 (pos t) l (k+1 - t) v) (Nat.ble (j0 v) 1):J)=false at h
  simp only[n9] at h;rw[bR,w9] at h
  cases h0:Nat.ble v.length 1 with
  | true =>have f:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (v0 G5)⟩;rw[h0,B4,f4 X hs f hk] at h;exact Bool.noConfusion h
  | false =>
   rw[h0,cond_false] at h
   have u:2≤ v.length:=by by_contra hc;rw[B9 (by omega)] at h0;simp at h0
   have f:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (v0 G5)⟩;obtain⟨y,h2,h1⟩:=m4 X hs f hk;have hy:=(h2 _).symm.trans h;beta_reduce at hy;obtain⟨h6,h7⟩:=or_false' X hy;refine gf X hR h3 ih hs hcod u hk hl hmW h1 h7 λ k0 d a b S1 hk' ha hb' hlt hb hl1=>?_;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;have n:=hs.rep.card
   exact tk X hs f (by omega) rfl rfl (NK.sizeB n f hk hb hl1 h1) hb hl1 hlt (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs;have h4:wa.r≠0:=by rw[hcod wa hwa,hax];exact ha
    have h5:wc.r≠0:=by rw[hcod wc hwc,hcy];exact hb'
    exact rn hp (gy (C0 hwa) h4) (gy (C0 hwc) h5) (λ e=>hb.1 (by rw[<-hax,<-hcy];exact congrArg V_meta_127906__k14.X.s e))) h6
end sound
def rawP : List ℕ:=[0x7fc00001ff003ff8003ff8003ff8003ffdff7ff000ffe001ff003fe007f801ffc001ffc000ffe0001e00bc403766de1204f62bf57883ae283bc14046095857141ee107760893d843e814ef084fdb1243fda09280000000000000001341341bf240b076ca0fb6500ece480f4e280f8d799f6ca43ee9447bc40fea11ec127dd0447b60493eb0149f803f003ffbff8003ffbfff7e00ff801ff0000000001fc007f801ffc000fe00ff003fe003ffc000fffc000aaaaaaaaaaaaaaaa,0x7ff7ff000007fc00003ffbff8000000000003ffc007ff7feffeffc00003feff00001ffdffc0000000000006ede0180dbe888a4893ad3799bc900405296676592107b7ecc0601a44d23e3e04020762d8dec7f6049002400000000000000001a79bfd1a451bd26030ddedb64801206644e4fee2d1b8db1bf7bef30884f73b8880476e76e02401214e1271fbf80003ff8000003ffbfff7efe00001ff7fdffe0001fdff00000000000fefe00003feffbffdffe0000000cccccccccccccccc,0x7ff7fdff00000000000000000003ffbff800000000000ffeffdff7f8000000000000000000000ffefff3262cce6000400400e5c60202112328d6cd9b20820611c27172b9040020088898cc6b9be60810408903140c0000000000000001c29eedd777528441008f49e48e49c4fecfcc5c81811c93937f3fe7d9ec540a0402037857833829c3fc37e1fbfbf7f8000000003ff80007efeffbfdff7fc0000001fdff7fbfc000000fefeff7fbfeff80000000000000f0f0f0f0f0f0f0f0,0x7ff0000000000000003ffbffbffbff8000000000007ff7fe00000000000000000001ffdffdffdffe0000004c8c11089da8ea87a0008241cae9c4721002047083826158484423875c3b737271380200890e287101c20700000000000000001fadc89e57a5c0789c4ee4fc4fecfccb88f08900501df9ff23c2785f1f8980c170b87f05f07f86fc2f02781fbfbf7fbffbffbff80000007efeffbfc000000000001fdff7fbfdffdffefefeff7f8000000000000000000ff00ff00ff00ff00,0x7ff7ff7fdff7fdff7f8000000000000000000000007ff7feffeffdff7fbfeff7fbfc00000000000000000076f6e5f2e1cf0cf8cf9efc7c03020080609c27813c047e7f9f8fc5f86fc1818080403c2f01f04f821e047800000000000000001fcdf09f97c5f07e9e4f00e00f08e08c00800e00601ff1fe3b83707e1f0f82c1f0b85801805c04e00800401fbfbf7fbffbffbffbffbfff000000000000000000001fdff7fbfdffdffe000000000000000000000000000ffff0000ffff0000,0x7ff7ff7fdff7fdff7fbffbffbffbffbffbffbffdff0000000000000000000000000000000000000000000078f8f9fcfe0ff0ff0fe0ff81f3f3f8fc7f1fc7fe3ff8006010080600700202030180c0300e007003e0078000000000000000001ff1ff1fe7f9fe7f1f8ff8ff8ff0ff0ff0ff0ff07e1e01c03c038060100e030180c06006006007003003801fbfbf7fbffbffbffbffbfff7efeffbfdff7fdffefffc000000000000000000000000000000000000000000ffffffff00000000]
def xw (e:ℕ × ℕ):ℕ:=rawP.getD e.1 0|||rawP.getD e.2 0
def t9 (E:List (ℕ × ℕ)):List ℕ:=rawP++E.map xw
def six : List (ℕ × ℕ):=[]
def wi : List ℕ:=t9 six
def FPM : ℕ:=2 ^ 64 - 1
def ac2 : ℕ:=2 ^ NN - 1
def TG : ℕ:=0x1ffdffdff7fdff7fdfeffeffeffeffeffeffefff7fdffdffbffbff7fdfeffbfdfeff7ff7ff7ff7ffbffbffdfbfbf7fbffbffbffbffbfff7efeffbfdff7fdffefffdfdff7fbfdffdffefefeff7fbfeffbffdffefffdffffb88f0c5f300f0cf
def KL : List ℕ:=[0x1341341ff240b07fca0ffe500ffe480ffe280fff7fdffca43ff9447fc40ffa11fe127ff0447ff0493ff8149f803f103ffbff8483ffbfff7e20ff8a1ff0501182561fc507f841ffc224fe10ff053fe213ffc490fffc24aaaaaaaaaaaaaaaaa,0x1ffdffd1a451ff26030ffeffe4801206644e4fff2d1ffdffbffbff30884ffbfc88047ff7ff02401214e1271fbf80603ffa222923ffbfff7efe40101ff7fdffe4841fdff30180691348fefe10083feffbffdffe1240090cccccccccccccccc,0x1c29ffdff7fd28441008f49e48e49c4ffeffe5c81811c9393ffbff7fdfe540a0402037857833829c3ffbffdfbfbf7f8001001003ff98087efeffbfdff7fc8208185fdff7fbfc100080fefeff7fbfeff8204102240c503f0f0f0f0f0f0f0f0,0x1ffdc89e57a5c0789c4ffeffeffeffeb88f08900501ffdffa3c2785f1f8980c170b87ff7ff7ff7ffaf02781fbfbf7fbffbffbff80020907efeffbfc400811c20e09fdff7fbfdffdffefefeff7f808022438a1c407081cff00ff00ff00ff00,0x1ffdffdff7fdff7fdfef00e00f08e08c00800e00601ffdffbffbff7fdfeffbfdfeff5801805c04e00800401fbfbf7fbffbffbffbffbfff00c08020182709e04f011fdff7fbfdffdffe606020100f0bc07c13e087811e0ffff0000ffff0000,0x1ffdffdff7fdff7fdfeffeffeffeffeffeffefff7fde01c03c038060100e030180c06006006007003003801fbfbf7fbffbffbffbffbfff7efeffbfdff7fdffefffc018040201801c008080c060300c03801c00f801e00ffffffff00000000,0x3fffffe40fffff893ff049fff131fff0b1fff072866093ffc117ff843ff017fe13ff822fff849fffc14ffff87fd0fff226487ffec27502a1ff147ff10fffffffffea3ff847fe227fff09ff05ffc43ffc093fff0097fff5555555555555555,0x2586403ffffe42fffff221249ffffffffffff011ffe4724e408410fffff08c47ffff891891ffffffffffffe4487fffc907fffffdb14b21990dffffeb5a66269fffe1204fffffffffff0707ffffe2749c84e027fffffff3333333333333333,0x3ffe1122888bfffffffffffffffffff013033fffffffffffc80c0182613fffffffffffffffffffffc03c81f3674cc67ffffffffc68fffff7bb735ca4c993fffffff8f63a351bffffffdddd9cce519067fffffffffffff0f0f0f0f0f0f0f0f,0x2053fffffffffffffff11b03b013033fffffffffffe20600ffffffffffffffffffff80fa0f807903ffffffecdcfbbdd895c55e17ffffff8d458ee37fffffffffffe7a9edeef71e28f1232363b1fffffffffffffffffff00ff00ff00ff00ff,0x20320f60683a0f8161bfffffffffffffffffffffffe00e01c47c8f81e0f07d3e0f47ffffffffffffffffffe2424683478c3cc1cc1840e0ffffffffffffffffffffe060181c0e81e40ffffffffffffffffffffffffffff0000ffff0000ffff,0x200e00e018060180e0700700700f00f00f00f00f81ffffffffffffffffffffffffffffffffffffffffffffe1c1c180c07c03c03c07c01f830301c0e0380e007001fffffffffffffffffffffffffffffffffffffffffff00000000ffffffff]
def ag0 : List ℕ->ℕ->ℕ:=@List.rec _ (λ_=>ℕ->ℕ) (λ_=>0) (λ k _ ih Z=>Nat.lor (@Bool.rec (λ_=>ℕ) 0 k (Nat.beq (Nat.land Z 1) 1)) (ih (Nat.shiftRight Z 1)))
def kz (Z:Nat):Nat:=ag0 KL Z
def lz (Z:ℕ):ℕ:=Nat.land AA (Nat.xor (kz Z) ac2)
def fz (Z:ℕ):ℕ:=Nat.land FPM (Nat.xor (kz Z) ac2)
def mz (Z:ℕ):ℕ:=Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z:ℕ):ℕ:=Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac1 : AA&&&TG=AA:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac5 : TG< 2 ^ NN:=by decide +kernel
lemma ch (Z i:ℕ)(h:(lz Z).testBit i=true):Lg NN (mz Z) (tz Z) i∧AA.testBit i=true:=by
 have hA:AA.testBit i=true:=by simp only[lz,nl,A7,A8] at h;exact h.1
 have hT:TG.testBit i=true:=by have:=congrArg (λ x=>x.testBit i) ac1;simp[hA] at this;exact this
 have m1:(mz Z).testBit i=true:=by simp[mz,no,h]
 have m2:(mz Z).testBit (NN+i)=true:=by simp only[mz,no,D1,Nat.shiftLeft_eq,F1];right;change(lz Z <<< NN).testBit (NN+i)=true;rw[Nat.testBit_shiftLeft];simp[h]
 refine⟨⟨m1,m2,?_,?_⟩,hA⟩
 · simp only[tz,nl,A7,hT,m1];rfl
 · simp only[tz,nl,A7];rw[K4 (lt_of_lt_of_le ac5 (Nat.pow_le_pow_right (by omega) (by omega)))];rfl
def dl (w o:ℕ)(s:ℕ × ℕ):Bool := Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) 0||Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ty : wi.all (λ w=>kk.all (dl w 0)&&kl.all (dl w NN))=true:=by decide +kernel
lemma ev {w o:ℕ}{s:ℕ × ℕ}(h:dl w o s=true){i j:ℕ}(e:s.1< i)(f:i< s.2)(k:s.1< j)(n:j< s.2) : w.testBit (o+i)=w.testBit (o+j):=by
 have d:∀ i,s.1< i->i< s.2->w.testBit (o+i)=((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1):=by intro i e f;rw[J2,D0,show o+s.1+1+(i - s.1 - 1)=o+i by omega];simp[show i - s.1 - 1< s.2 - s.1 - 1 by omega]
 rw[d i e f,d j k n];simp only[dl,F1,H7] at h
 rcases h with h|h<;>rw[h]
 · simp
 · rw[Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one];simp[show i - s.1 - 1< s.2 - s.1 - 1 by omega,show j - s.1 - 1< s.2 - s.1 - 1 by omega]
lemma gm {w:ℕ}(d:w∈wi)(Z:ℕ):dq (lz Z) (w&&&mz Z):=by
 have h:=E3.1 ty w d;simp only[A8,E3] at h;refine⟨λ i j hij h1 h2=>?_,λ i j hij h1 h2=>?_⟩<;>obtain⟨s,hs,a1,a2,a3,a4⟩:=hij
 · have:=ev (h.1 s hs) a1 a2 a3 a4;simp only[Nat.zero_add] at this;rw[A7,A7,this,(ch Z i h1).1.1,(ch Z j h2).1.1]
 · have:=ev (h.2 s hs) a1 a2 a3 a4;rw[A7,A7,this,(ch Z i h1).1.2.1,(ch Z j h2).1.2.1]
noncomputable section
def pL (L:List ℕ):ℕ:=@List.rec _ (λ_=>ℕ) 0 (λ d _ ih=>Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma nj (d:ℕ)(L:Y ℕ):pL (d :: L)=2 ^ 5*pL L+d:=by change(pL L <<< 5)+d=_;rw[Nat.shiftLeft_eq];ring
lemma tx (L:Y ℕ):pL L=pk L.length (λ j=>L.getD j 0):=by
 induction L with
 | nil=>simp[pL,pk]
 | cons d L ih =>rw[nj,ih,pk,pk,H0,Finset.sum_range_succ',Finset.mul_sum];simp only[Nat.mul_zero,pow_zero,mul_one,List.getD_cons_zero,List.getD_cons_succ];congr 1;refine Finset.sum_congr rfl λ j _=>?_;rw[show 5*(j+1)=5*j+5 by ring,pow_add];ring
lemma tw {L:Y ℕ}(h:∀ d∈L,d≤ 1):∀ i,(pL L).testBit i=true ↔ (i % 5=0∧i / 5< L.length∧L.getD (i / 5) 0=1):=by
 induction L with
 | nil=>intro i;simp[pL]
 | cons d L ih =>
  intro i;have hd:=h d (by simp);have ih:=ih λ x hx=>h x (by simp[hx]);rw[nj,H5 _ (by omega)]
  split_ifs with hi
  · have:i / 5=0:=by omega
    rw[this]
    rcases H2 i with rfl|hp
    · interval_cases d<;>simp
    · constructor
      · intro hb;have:d.testBit i=false:=K4 (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)));rw[this] at hb;simp at hb
      · intro hb;omega
  · rw[ih,show i / 5=(i - 5) / 5+1 by omega];simp only[H0,List.getD_cons_succ];constructor
    · rintro ⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
    · rintro ⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
lemma nm {L:Y ℕ}(h:∀ d∈L,d≤ 1):ee L.length (pL L):=λ i hi=>by
 have:=(tw h i).1 hi;exact⟨this.1,this.2.1⟩
def bz (b:Bool):ℕ:=bif b then 1 else 0
def vc (l:ℕ)(P:List ℕ)(s:ℕ):W:=te l s (pL (P.map λ n=>bz (Nat.beq (Nat.land s n) 0))) (pL (P.map λ n=>bz (Nat.beq (Nat.land s n) n))) (Nat.lor (pL (P.map λ n=>bz (Nat.beq (Nat.land s n) 0))) (pL (P.map λ n=>bz (Nat.beq (Nat.land s n) n)))) 3
lemma jy (l:ℕ)(P:Y ℕ)(s:ℕ):SpOk l (vc l P s):=rh l _ _ _ _ _
lemma tg (l:ℕ)(P:Y ℕ)(s:ℕ):WOk P (vc l P s):=by
 have e:∀ f:ℕ->J,∀ d∈P.map (λ n=>bz (f n)),d≤ 1:=by intro f d hd;simp only[D3] at hd;obtain⟨n,_,rfl⟩:=hd;cases f n<;>simp[bz]
 have bt:∀ f:ℕ->J,∀ j< P.length,(pL (P.map λ n=>bz (f n))).testBit (5*j)=true->f (P.getD j 0)=true:=by
  intro f j hj h;have h:=((tw (e f) _).1 h).2.2;rw[show 5*j / 5=j by omega,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj] at h;rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];simp at h⊢
  cases hf:f P[j]<;>simp[bz,hf] at h⊢
 refine⟨?_,?_,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
 · have:=nm (e λ n=>Nat.beq (Nat.land s n) 0);rwa[G1] at this
 · have:=nm (e λ n=>Nat.beq (Nat.land s n) n);rwa[G1] at this
 · exact B2 (bt (λ n=>Nat.beq (Nat.land s n) 0) j hj h)
 · exact B2 (bt (λ n=>Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def ck (o:W)(v:List W):List W:=@List.rec _ (λ_=>List W) [o] (λ w t ih=>@Bool.rec (λ_=>List W) (w :: ih) (@Bool.rec (λ_=>List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def gr (l:ℕ)(P:List ℕ)(m:ℕ)(L:List ℕ):List W:=@List.rec _ (λ_=>List W) [] (λ w _ ih=>@Bool.rec (λ_=>List W) (@Bool.rec (λ_=>List W) (ck (vc l P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v:List W):(List W->Bool)->Bool:=@List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w _ ih h=>st w.s λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>ih λ r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN⟩ :: r)) v
def au (d:Bool)(l:ℕ)(v:List W):ℕ->(List W->Bool)->Bool:=@List.rec _ (λ_=>ℕ->(List W->Bool)->Bool) (λ c h=>@Bool.rec (λ_=>Bool) false (h []) (Nat.beq c l)) (λ w t ih c h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true (st (Nat.lor c (sp d l w.s)) λ c=>ih c λ r=>h (w :: r))) v
def iv (v:List W):ℕ:=@List.rec _ (λ_=>ℕ) 0 (λ w _ ih=>Nat.add w.c ih) v
def MM : ℕ:=37
def hb (H x:ℕ):Bool:=Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def z6 (H:ℕ)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a r ih=>@Bool.rec (λ_=>Bool) ih true (u5 (λ x=>@Bool.rec (λ_=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def rs (l m g K H ph k t z:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) (iw t l (Nat.sub (Nat.succ k) t) v (λ y => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (mv (b7 l m g K) l m g k t z v y) (Nat.beq ph 1)) true (w7 (a6 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) (j0 v) z v (λ h xs=>z6 H h (fs xs))))) true (Nat.ble (j0 v) 1)
def rc (p:ℕ)(v:List W):Bool:=@Bool.rec (λ_=>Bool) (@List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def mm (l m g B K t p H ph:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (c6 (λ z r=>rs l m g K H ph K t z r) g (λ h=>h v) (Nat.sub B (iv v))) (Nat.ble (j0 v) (Nat.sub (Nat.succ K) t))) (rc p v)
end
lemma ld (v:Y W):∀ h,frc v h=h v:=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>intro h;change st w.s (λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>frc v λ r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN⟩ :: r))=_;simp only[ap];rw[ih]
lemma z9 {d:J}{l:ℕ}{v:Y W}:∀ {c:ℕ} {h:Y W->J},(∀ i,c.testBit i=true->l.testBit i=true)->au d l v c h=false -> ∀ r,r.Sublist v->(∀ i,l.testBit i=true->c.testBit i=true∨(cov d l r).testBit i=true)->h r=false:=by
 induction v with
 | nil =>
  intro c h hcl hh r hr hcov;have n:=List.sublist_nil.1 hr;subst n
  have j:Nat.beq c l=true:=by
   rw[H7];apply A9;intro i
   cases e:l.testBit i with
   | false =>
    cases k:c.testBit i with
    | false=>rfl
    | true=>rw[hcl i k] at e;simp at e
   | true =>
    rcases hcov i e with h1|h1
    · exact h1
    · simp[cov] at h1
  change(@Bool.rec (λ_=>J) false (h []) (Nat.beq c l):J)=false at hh;rw[j] at hh;exact hh
 | cons w v ih =>
  intro c h hcl hh r hr hcov
  change(@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (au d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
   (st (Nat.lor c (sp d l w.s)) λ c=>au d l v c λ r=>h (w :: r)):J)=false at hh
  rw[bR,bR,ap] at hh
  cases h1:au d l v (Nat.lor c (sp d l w.s)) (λ r=>h (w :: r)) with
  | true=>rw[h1] at hh;simp at hh
  | false =>
   rw[h1,B3] at hh
   have f:∀ i,(cov d l v).testBit i=true->l.testBit i=true:=by intro i hi;obtain⟨w',_,hw'⟩:=(j6 _ _ _ _).1 hi;rw[c5,A8] at hw';exact hw'.1
   cases hr with
   | cons _ hr =>
    have:Nat.beq (Nat.lor c (cov d l v)) l=true:=by
     rw[H7];apply A9;intro i;rw[no,D1]
     cases e:l.testBit i with
     | false =>
      by_contra hc;rw[E5,F1] at hc
      rcases hc with h|h
      · rw[hcl i h] at e;simp at e
      · rw[f i h] at e;simp at e
     | true =>
      rcases hcov i e with h|h
      · rw[h];rfl
      · obtain⟨w',hw',h2⟩:=(j6 _ _ _ _).1 h;rw[(j6 d l i v).2 ⟨w',hr.subset hw',h2⟩];simp
    rw[this,B4] at hh;exact ih hcl hh r hr hcov
   | cons_cons _ hr =>
    rename_i r'
    refine ih (c:=Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
    · intro i hi;rw[no,D1,F1] at hi
      rcases hi with h|h
      · exact hcl i h
      · rw[c5,A8] at h;exact h.1
    · intro i hi;rw[no,D1,F1]
      rcases hcov i hi with h|h
      · exact A5 (A5 h)
      · change(Nat.lor (sp d l w.s) (cov d l r')).testBit i=true at h;rw[no,D1,F1] at h
        rcases h with h|h
        · exact A5 (A4 h)
        · exact A4 h
lemma qd (o w:W)(t:Y W):ck o (w :: t)=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: ck o t:=by
 change @Bool.rec (λ_=>Y W) (w :: ck o t) (@Bool.rec (λ_=>Y W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)=_
 cases Nat.ble w.s o.s<;>cases Nat.beq o.s w.s<;>rfl
def Srt (v:List W):Prop:=v.Pairwise (λ a b=>b.s< a.s)
lemma qe {o:W}{v:Y W}(f:Srt v):Srt (ck o v)∧(∀ w∈ck o v,w=o∨w∈v) ∧ (∃ w∈ck o v,w.s=o.s)∧∀ w∈v,w∈ck o v:=by
 induction v with
 | nil=>exact⟨List.pairwise_singleton _ _,by simp[ck],⟨o,by simp[ck],rfl⟩,by simp⟩
 | cons x t ih =>
  have hp:=C2.1 f;obtain⟨i1,i2,i3,i4⟩:=ih hp.2;rw[qd]
  cases h1:Nat.ble x.s o.s with
  | true =>
   have j:=G7 h1
   cases h2:Nat.beq o.s x.s with
   | true=>exact⟨f,λ w hw=>A4 hw,⟨x,by simp,(B2 h2).symm⟩,λ w hw=>hw⟩
   | false =>
    have k:o.s≠x.s:=λ e=>by rw[e,E8] at h2;simp at h2
    refine⟨C2.2 ⟨λ w hw=>?_,f⟩,λ w hw=>by simpa using hw,⟨o,by simp,rfl⟩,λ w hw=>by simp at hw⊢;grind⟩
    simp only[A2] at hw
    rcases hw with rfl|hw
    · omega
    · have:=hp.1 w hw;omega
  | false =>
   have d:o.s< x.s:=by by_contra hc;rw[B9 (by omega)] at h1;simp at h1
   refine⟨C2.2 ⟨λ w hw=>?_,i1⟩,λ w hw=>?_,?_,λ w hw=>?_⟩
   · rcases i2 w hw with rfl|h
     · exact d
     · exact hp.1 w h
   · simp only[B3,A2] at hw⊢
     rcases hw with rfl|hw
     · simp
     · rcases i2 w hw with h|h<;>simp[h]
   · obtain⟨w,hw,e⟩:=i3;exact⟨w,by simp[hw],e⟩
   · simp only[B3,A2] at hw⊢
     rcases hw with rfl|hw
     · simp
     · exact A4 (i4 w hw)
lemma ja (l:ℕ)(P:Y ℕ)(m:ℕ)(L:Y ℕ):Srt (gr l P m L)∧(∀ w∈gr l P m L,∃ x∈L,w=vc l P (x&&&m)) ∧ ∀ x∈L,x&&&m≠0->x&&&m≠m->∃ w∈gr l P m L,w.s=x&&&m:=by
 induction L with
 | nil=>exact⟨List.Pairwise.nil,by simp[gr],by simp⟩
 | cons y L ih =>
  obtain⟨i1,i2,i3⟩:=ih
  have e:gr l P m (y :: L)=bif Nat.beq (Nat.land y m) 0 then gr l P m L else bif Nat.beq (Nat.land y m) m then gr l P m L else ck (vc l P (Nat.land y m)) (gr l P m L):=by
   change @Bool.rec (λ_=>Y W) (@Bool.rec (λ_=>Y W) (ck (vc l P (Nat.land y m)) (gr l P m L)) (gr l P m L) (Nat.beq (Nat.land y m) m)) (gr l P m L) (Nat.beq (Nat.land y m) 0)=_
   cases Nat.beq (Nat.land y m) 0<;>cases Nat.beq (Nat.land y m) m<;>rfl
  have d:∀ w∈gr l P m L,∃ x∈y :: L,w=vc l P (x&&&m):=λ w hw=>by
   obtain⟨x,hx,e⟩:=i2 w hw;exact⟨x,by simp[hx],e⟩
  rw[e]
  cases h1:Nat.beq (Nat.land y m) 0 with
  | true =>
   refine⟨i1,d,λ x hx h2 h3=>?_⟩;simp only[A2] at hx
   rcases hx with rfl|hx
   · exact absurd (B2 h1) h2
   · exact i3 x hx h2 h3
  | false =>
   cases f:Nat.beq (Nat.land y m) m with
   | true =>
    refine⟨i1,d,λ x hx h2 h3=>?_⟩;simp only[A2] at hx
    rcases hx with rfl|hx
    · exact absurd (B2 f) h3
    · exact i3 x hx h2 h3
   | false =>
    obtain⟨j1,j2,j3,j4⟩:=qe (o:=vc l P (Nat.land y m)) i1;refine⟨j1,λ w hw=>?_,λ x hx h2 h3=>?_⟩
    · rcases j2 w hw with rfl|h
      · exact⟨y,by simp,rfl⟩
      · exact d w h
    · simp only[A2] at hx
      rcases hx with rfl|hx
      · exact j3
      · obtain⟨w,hw,e⟩:=i3 x hx h2 h3;exact⟨w,j4 w hw,e⟩
lemma ig {H:ℕ}{h:X->X->J}{e:Y X}(d:z6 H h e=false) : e.Pairwise (λ a b=>hb H (a.s+b.s)=true->h a b=false):=by
 induction e with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (z6 H h r) true
   (u5 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r):J)=false at d
  rw[bR] at d;rw[C2];constructor
  · intro b hbm hi
    have h1:u5 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r=false:=by
     revert d
     cases u5 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r<;>simp
    have h2:=k8 h1 b hbm;beta_reduce at h2;rw[bR] at h2;have h3:hb H (Nat.add a.s b.s)=true:=hi;rwa[h3,B4] at h2
  · apply ih;revert d;cases z6 H h r<;>simp
def mFull (M:List (ℕ × ℕ)):Bool:=(List.range MM).all (λ r=>M.any (λ p=>hb p.1 r))&&M.any (λ p=>Nat.beq p.2 1)
lemma zu (H x:ℕ):hb H x=hb H (x % MM):=by unfold hb;change Nat.beq ((H >>> (x % MM))&&&1) 1=Nat.beq ((H >>> (x % MM % MM))&&&1) 1;rw[Nat.mod_mod]
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma ez (hR:RR R)(h4:∀ d a b,(R a=0∨R b=0)->Al R d a b){K k t z:ℕ}{v:Y W}{S:I ℕ}{M:Y (ℕ × ℕ)}(hM:mFull M=true)(h:∀ p∈M,rs l m g K p.1 p.2 k t z v=false)(hs:StOk P T l k t z v S)(h1:∀ w∈v,w.r=R w.s)(h3:k7 v=0){k':ℕ}(hk:k'≤ k)(hl:Live Z0 m T k' t S)(h6:a7 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))):False:=by
 simp only[mFull,A8,E3,K5,K2] at hM;obtain⟨q2,p0,h7,q5⟩:=hM
 have un:∀ p∈M,2≤ v.length∧iw t l (k+1 - t) v (λ y =>
   @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (mv (b7 l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
   (w7 (a6 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (λ h xs=>z6 p.1 h (fs xs))))=false:=by
  intro p hp;have h:=h p hp
  change(@Bool.rec (λ_=>J) (iw t l (k+1 - t) v (λ y =>
   @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (mv (b7 l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
   (w7 (a6 l m g K K (k - 1) t) (pos t) l m g (k - t - y) (j0 v) z v (λ h xs=>z6 p.1 h (fs xs))))) true (Nat.ble (j0 v) 1):J)=false at h
  simp only[n9] at h;rw[bR,w9] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw[h0] at h;simp at h
  | false =>rw[h0,cond_false] at h;refine⟨?_,h⟩;by_contra hc;rw[B9 (by omega)] at h0;simp at h0
 have n:Min Z0 m T k' t S:=⟨hl,h6.mono (v0 G5)⟩;obtain⟨y,q1,h9⟩:=m4 X hs n hk;have q0:=λ p hp=>(q1 _).symm.trans (un p hp).2;have h5:LiveGt R (k7 v) m T k' t S:=by rw[h3];exact hl.toGt0 n.2
 refine gf X hR h4 (K:=K) (f:=a6 l m g K K) (jv X hR h4 (K:=K) K) hs h1 (un p0 h7).1 hk h5 h6 h9 ?_ ?_
 · have:=(or_false' X (q0 p0 h7)).2;rw[bR,q5,cond_true] at this;exact this
 · intro k0 d a b S1 hk' ha hb' _ hbi hl1;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;have h2:=hs.rep.card;obtain⟨p,q6,h8⟩:=q2 ((a+b) % MM) (Nat.mod_lt _ (by decide));rw[<-zu] at h8
   exact di X hs n (by omega) rfl rfl (NK.sizeB h2 n hk hbi hl1 h9) hbi hl1 (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs;have q3:wa.r≠0:=by rw[h1 wa hwa,hax];exact ha
    have q4:wc.r≠0:=by rw[h1 wc hwc,hcy];exact hb'
    have q7:=ig hp
    have:Std.Symm (λ u w:V_meta_127906__k14.X=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)) :=
     ⟨λ u w h e=>(h (by rw[Nat.add_comm];exact e)).symm⟩
    exact(q7.imp (S:=λ u w=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)) λ h e=>A5 (h e)).forall
     (gy (C0 hwa) q3) (gy (C0 hwc) q4)
     (λ e=>hbi.1 (by rw[<-hax,<-hcy];exact congrArg V_meta_127906__k14.X.s e)) (by change hb p.1 (wa.s+wc.s)=true;rw[hax,hcy];exact h8)) (or_false' X (q0 p q6)).1
end sound
def WZ (E:List (ℕ × ℕ))(Z:ℕ):Set ℕ:={x|∃ w∈t9 E,x=w&&&mz Z}
def Imp (E:List (ℕ × ℕ))(Z L:ℕ):Prop:=∀ q< L,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def ImpB (E:List (ℕ × ℕ))(u Z L:ℕ):Prop:=∀ q< L,¬ SolB (mz Z) (tz Z) q u (C (mz Z) (WZ E Z))
lemma Imp.toB {E:Y (ℕ × ℕ)}{Z L u:ℕ}(h:Imp E Z L):ImpB E u Z L:=λ q hq hs=>h q hq (SolB.sol hs)
lemma ImpB.mono {E:Y (ℕ × ℕ)}{Z L u t:ℕ}(h:ImpB E u Z L)(d:t≤ u):ImpB E t Z L :=
 λ q hq hs=>h q hq (hs.mono le_rfl d J5)
def PZ (Q:List (ℕ × ℕ)):List ℕ:=Q.map (λ e=>mz e.1)
def pOk (Z:ℕ)(Q:List (ℕ × ℕ)):Bool:=!Nat.beq (tz Z) 0&&!Nat.beq (tz Z) (mz Z)&&Q.all (λ e=>Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) && !Nat.beq (tz e.1) 0&&!Nat.beq (tz e.1) (mz e.1))
def ve (E:List (ℕ × ℕ))(Z:ℕ):ℕ:=(E.map λ e=>Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool := (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => frc (gr l P m (t9 E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => au (pos t) l v 0 (λ r=>mm l m g B K t p H ph r))) (ve E Z)) (pL (Q.map λ e=>16+(K - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma x3 {Z Z':ℕ}(h:mz Z'&&&mz Z=mz Z'):tz Z&&&mz Z'=tz Z':=by simp only[tz,nl,F6];rw[F8 (mz Z),h]
lemma xq {E:Y (ℕ × ℕ)}{Z Z':ℕ}(h:mz Z'&&&mz Z=mz Z'){S:I ℕ}(d:(S:Set ℕ)⊆WZ E Z):Im (mz Z') S⊆WZ E Z':=by rintro x ⟨y,hy,rfl⟩;obtain⟨w,hw,rfl⟩:=d hy;exact⟨w,hw,by simp only[F6];rw[F8 (mz Z),h]⟩
lemma py {P:Y ℕ}{v:Y W}(d:∀ w∈v,WOk P w):iv v=pk P.length (cnt v):=by
 induction v with
 | nil=>simp[iv,pk,cnt]
 | cons w v ih =>change w.c+iv v=_;rw[ih λ x hx=>d x (by simp[hx]),cd (d w (by simp)),mj];exact i5 λ j _=>by rw[i0]
lemma ad7 (Q:Y (ℕ × ℕ))(K:ℕ):pL (Q.map λ e=>16+(K - e.2))=pk (PZ Q).length (λ j=>16+(K - (Q.getD j (0,K)).2)):=by rw[tx,PZ,G1,G1];refine i5 λ j hj=>?_;simp only[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
open Classical in
noncomputable def RZ (E:List (ℕ × ℕ))(Z:ℕ):ℕ->ℕ:=λ s=>if s∈WZ E Z then 3 else 0
lemma ry (E:Y (ℕ × ℕ))(Z:ℕ):{x|RZ E Z x≠0}=WZ E Z:=by ext x;simp only[RZ,Set.mem_setOf_eq];split_ifs with h<;>simp[h]
lemma ac3 (E:Y (ℕ × ℕ))(Z:ℕ):RR (RZ E Z):=by
 intro d a b ha hb h
 have h3:∀ x,RZ E Z x≠0->RZ E Z x=3:=by
  intro x hx;unfold RZ at hx⊢;split_ifs at hx⊢ with h
  · rfl
  · simp at hx
 unfold Al at h;rw[h3 a ha,h3 b hb] at h
 cases d<;>simp at h
lemma xr (E:Y (ℕ × ℕ))(Z:ℕ):∀ d a b,(RZ E Z a=0∨RZ E Z b=0)->Al (RZ E Z) d a b:=by
 intro d a b h;unfold Al
 rcases h with h|h<;>rw[h]<;>simp
lemma nc {p:ℕ}{v:Y W}(h:p=0∨∃ w∈v,w.s=p):rc p v=true:=by
 unfold rc;rw[bR]
 rcases h with rfl|⟨w,hw,rfl⟩
 · rfl
 · have:(@List.rec _ (λ_=>J) false (λ w' _ ih=>@Bool.rec (λ_=>J) ih true (Nat.beq w'.s w.s)) v:J)=true:=by
    induction v with
    | nil=>simp at hw
    | cons x v ih =>
     change(@Bool.rec (λ_=>J) (@List.rec _ (λ_=>J) false (λ w' _ ih=>@Bool.rec (λ_=>J) ih true (Nat.beq w'.s w.s)) v:J) true (Nat.beq x.s w.s):J)=true;rw[bR];simp only[A2] at hw
     rcases hw with rfl|hw
     · rw[E8];rfl
     · rw[ih hw];cases Nat.beq x.s w.s<;>rfl
   rw[this];cases Nat.beq w.s 0<;>rfl
lemma ki {E:Y (ℕ × ℕ)}(f:∀ e∈E,e∈six){w:ℕ}(d:w∈t9 E):w∈wi:=by
 simp only[wi,t9,C7,D3] at d⊢
 rcases d with h|⟨e,he,rfl⟩
 · exact A5 h
 · exact A4 ⟨e,f e he,rfl⟩
theorem imp_of_live {E Q:Y (ℕ × ℕ)}{Z L k t:ℕ}{S:I ℕ}(hE:E=[]∨∃ e∈six,E=[e]∧Imp [] Z L)(hp:pOk Z Q=true)(hL:L≤ 15)(hI:∀ e∈Q,ImpB E t e.1 e.2)(hk:k< L)(hS:(S:Set ℕ)⊆C (mz Z) (WZ E Z))(hl:Live Z0 (mz Z) (tz Z) k t S)(b0:a7 (mz Z) (tz Z) k t (C (mz Z) (WZ E Z)))(hb:(∃ e∈Q,L≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk E Q Z (L - 1) t p.1 p.2=false):False:=by
 simp only[pOk,A8,D6,E3] at hp;obtain⟨⟨c4,g1⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,E8] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,F6,H9]
 have b3:∀ e∈E,e∈six:=by
  rcases hE with rfl|⟨e,he,rfl,_⟩
  · simp
  · intro e' he';simp only[A3] at he';rw[he'];exact he
 classical
 have b2:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ E Z):=by
  rintro x (hx|hx)
  · exact hS hx
  · exact A4 hx
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,b0.mono b2⟩
 have c1:∀ x∈S,x&&&mz Z=x:=by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩|h
  · rw[F6,H9]
  · simp at h;rcases h with rfl|rfl<;>simp
 obtain⟨h0,h1⟩:=hm.proper hT (nb c4) (nb g1) c1
 have h8:(S:Set ℕ)⊆WZ E Z:=by
  intro x hx
  rcases hS hx with h|h
  · exact h
  · simp at h;rcases h with rfl|rfl
    · exact absurd hx h0
    · exact absurd hx h1
 have h4:∀ e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:=by intro e he;obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨B2 a,nb b,nb c⟩
 have a4:∀ e∈Q,∀ q< e.2,¬ SolB (mz e.1) (tz Z&&&mz e.1) q t (C (mz e.1) (Im (mz e.1) S)):=by intro e he q hq hs;have h3:=(h4 e he).1;rw[x3 h3] at hs;exact hI e he q hq (hs.mono le_rfl le_rfl (v0 (xq h3 h8)))
 have u2:=hm.size.2
 rcases hb with ⟨e,he,q8⟩|hb
 · have h3:=h4 e he;obtain⟨q',u0,hs'⟩:=hm.const h3.1 (by rw[x3 h3.1];exact h3.2.1) (by rw[x3 h3.1];exact h3.2.2);exact a4 e he q' (by omega) hs'
 have g2:ve E Z=0∨ve E Z∈S:=by
  rcases hE with rfl|⟨e,he,rfl,hraw⟩
  · exact A5 rfl
  · by_contra hc;push Not at hc;refine hraw k (by omega) (hl.sol.mono le_rfl ?_);intro x hx;obtain⟨w,hw,rfl⟩:=h8 hx;simp only[t9,C7,B8,List.map_nil,A3] at hw
    rcases hw with hw|rfl
    · exact A5 ⟨w,by simp[t9,hw],rfl⟩
    · have hx:xw e&&&mz Z∈S:=by simpa using hx
      exact absurd (show ve [e] Z∈S from hx) hc.2
 obtain⟨M,c0,q3⟩:=hb;obtain⟨a1,a2,a3⟩:=ja (lz Z) (PZ Q) (mz Z) (t9 E);set v:=(gr (lz Z) (PZ Q) (mz Z) (t9 E)).filter (λ w=>decide (w.s∈S)) with hv;have d:v.Sublist (gr (lz Z) (PZ Q) (mz Z) (t9 E)):=F3
 have c3:(v.map W.s).Nodup:=by rw[List.Nodup,D9];exact(a1.sublist d).imp λ h=>Nat.ne_of_gt h
 have n:bw v S:=by
  refine⟨c3,J6 λ x=>?_⟩;rw[G0,D3];constructor
  · rintro ⟨w,hw,rfl⟩;rw[hv,C6] at hw;simpa using hw.2
  · intro hx;obtain⟨w,hw,rfl⟩:=h8 hx;obtain⟨w',hw',e⟩:=a3 w hw (λ e=>h0 (e ▸ hx)) (λ e=>h1 (e ▸ hx));exact⟨w',by rw[hv,C6];exact⟨hw',by simpa[e] using hx⟩,e⟩
 have h7:∀ w∈v,WOk (PZ Q) w:=by intro w hw;obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact tg _ _ _
 have q5:∀ w∈v,w.r=RZ E Z w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);have:x&&&mz Z∈WZ E Z:=⟨x,hx,rfl⟩;change 3=RZ E Z (x&&&mz Z);rw[RZ,if_pos this]
 have h9:∀ w∈v,dq (lz Z) w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);exact gm (ki b3 hx) Z
 have h6:(PZ Q).length=Q.length:=by simp[PZ]
 have h5:∀ j< (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1∧Q.getD j (0,L - 1)∈Q:=by intro j hj;rw[h6] at hj;simp[PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ_=>16)) (tz Z):=by
  refine⟨λ i hi=>ch Z i hi,λ j hj=>?_,?_⟩
  · obtain⟨e1,e2⟩:=h5 j hj;have h3:=h4 _ e2;rw[e1,x3 h3.1];exact h3
  · rw[tx,G1,h6];refine i5 λ j hj=>?_;rw[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have q4:Cl (PZ Q) (tz Z) (L - 1) (λ j=>L - 1 - (Q.getD j (0,L - 1)).2) t S:=by intro j hj q hq;obtain⟨e1,e2⟩:=h5 j hj;have u0:q+(L - 1 - (Q.getD j (0,L - 1)).2)< L - 1:=hq;rw[e1];exact a4 _ e2 q (by omega)
 have q8:=y4 X n h7 q4 hm (by omega)
 have b1:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - e.2)) - iv v) v S:=by
  have q1:∀ w∈v,SpOk (lz Z) w:=λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact jy _ _ _
  refine⟨n,h7,h9,q1,_,λ j _=>by omega,q4,?_⟩
  rw[py h7,ad7,t8];intro j hj;have:=q8 j hj;omega
 have q6:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:=by intro i hli;right;rw[j6];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=ch Z i hli;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=n.mem.1 hw;exact⟨w',hw',by rw[c5,hli,w9,hs];rfl⟩
 have u1:=hm.size.1;have c2:=n.card
 have q2:Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=B9 (by
  change v.length≤ L - 1+1 - t;omega)
 have q7:rc (ve E Z) v=true:=nc (g2.imp id λ h=>n.mem.1 h)
 have all:∀ p∈M,rs (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map λ e=>16+(L - 1 - e.2)) - iv v) v=false:=by intro p hpM;have h2:=q3 p hpM;simp only[chk,ld,ap] at h2;have h3:=z9 (by simp) h2 v d q6;simp only[mm,bR,n9,q7,q2,B4] at h3;exact f5 X (f:=λ z r=>rs (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (λ h=>rfl) b1 hm (by omega) h3
 have q0:k7 v=0:=gc λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);simp[vc,te]
 refine ez X (ac3 E Z) (xr E Z) c0 all b1 q5 q0 (by omega) hl ?_;intro q u hu hq hqt hs;rw[ry] at hs;refine b0 q u hu hq hqt (hs.widen ?_);rintro x ((hx|hx)|hx)
 · exact A5 hx
 · exact A5 (h8 hx)
 · exact A4 hx
theorem imp_of {E Q:Y (ℕ × ℕ)}{Z L:ℕ}(hE:E=[]∨∃ e∈six,E=[e]∧Imp [] Z L)(hp:pOk Z Q=true)(hL:L≤ 15)(hI:∀ e∈Q,Imp E e.1 e.2)(hb:(∃ e∈Q,L≤ e.2)∨∀ t< L,∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk E Q Z (L - 1) t p.1 p.2=false):Imp E Z L:=by
 intro q hq hsol;simp only[pOk,A8,D6,E3] at hp;obtain⟨⟨g1,g2⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,E8] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,F6,H9]
 have c0:∀ e∈E,e∈six:=by
  rcases hE with rfl|⟨e,he,rfl,_⟩
  · simp
  · intro e' he';simp only[A3] at he';rw[he'];exact he
 classical
 have n:∃ q,Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)):=⟨q,hsol⟩;have u2:Nat.find n< L:=lt_of_le_of_lt (Nat.find_min' n hsol) hq;obtain⟨k,hk,t,S,hS,hl⟩:=(Nat.find_spec n).live
 have b3:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ E Z):=by
  rintro x (hx|hx)
  · exact hS hx
  · exact A4 hx
 have u1:k=Nat.find n:=le_antisymm hk (Nat.find_min' n (hl.sol.mono le_rfl hS));have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,(a7.of_sol λ q' b1=>Nat.find_min n (by omega)).mono b3⟩
 have c2:∀ x∈S,x&&&mz Z=x:=by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩|h
  · rw[F6,H9]
  · simp at h;rcases h with rfl|rfl<;>simp
 obtain⟨h0,h1⟩:=hm.proper hT (nb g1) (nb g2) c2
 have h9:(S:Set ℕ)⊆WZ E Z:=by
  intro x hx
  rcases hS hx with h|h
  · exact h
  · simp at h;rcases h with rfl|rfl
    · exact absurd hx h0
    · exact absurd hx h1
 have h5:∀ e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:=by intro e he;obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨B2 a,nb b,nb c⟩
 have b0:∀ e∈Q,∀ q< e.2,¬ SolB (mz e.1) (tz Z&&&mz e.1) q t (C (mz e.1) (Im (mz e.1) S)):=by intro e he q hq hs;have h3:=(h5 e he).1;rw[x3 h3] at hs;exact hI e he q hq (SolB.sol (hs.mono le_rfl le_rfl (v0 (xq h3 h9))))
 have u4:=hm.size.2
 rcases hb with ⟨e,he,a4⟩|hb
 · have h3:=h5 e he;obtain⟨q',b1,hs'⟩:=hm.const h3.1 (by rw[x3 h3.1];exact h3.2.1) (by rw[x3 h3.1];exact h3.2.2);exact b0 e he q' (by omega) hs'
 have u0:ve E Z=0∨ve E Z∈S:=by
  rcases hE with rfl|⟨e,he,rfl,hraw⟩
  · exact A5 rfl
  · by_contra hc;push Not at hc;refine hraw k (by omega) (hl.sol.mono le_rfl ?_);intro x hx;obtain⟨w,hw,rfl⟩:=h9 hx;simp only[t9,C7,B8,List.map_nil,A3] at hw
    rcases hw with hw|rfl
    · exact A5 ⟨w,by simp[t9,hw],rfl⟩
    · have hx:xw e&&&mz Z∈S:=by simpa using hx
      exact absurd (show ve [e] Z∈S from hx) hc.2
 obtain⟨M,c1,q4⟩:=hb t (by omega);obtain⟨a1,a2,a3⟩:=ja (lz Z) (PZ Q) (mz Z) (t9 E);set v:=(gr (lz Z) (PZ Q) (mz Z) (t9 E)).filter (λ w=>decide (w.s∈S)) with hv;have d:v.Sublist (gr (lz Z) (PZ Q) (mz Z) (t9 E)):=F3
 have c4:(v.map W.s).Nodup:=by rw[List.Nodup,D9];exact(a1.sublist d).imp λ h=>Nat.ne_of_gt h
 have h4:bw v S:=by
  refine⟨c4,J6 λ x=>?_⟩;rw[G0,D3];constructor
  · rintro ⟨w,hw,rfl⟩;rw[hv,C6] at hw;simpa using hw.2
  · intro hx;obtain⟨w,hw,rfl⟩:=h9 hx;obtain⟨w',hw',e⟩:=a3 w hw (λ e=>h0 (e ▸ hx)) (λ e=>h1 (e ▸ hx));exact⟨w',by rw[hv,C6];exact⟨hw',by simpa[e] using hx⟩,e⟩
 have h8:∀ w∈v,WOk (PZ Q) w:=by intro w hw;obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact tg _ _ _
 have q6:∀ w∈v,w.r=RZ E Z w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);have:x&&&mz Z∈WZ E Z:=⟨x,hx,rfl⟩;change 3=RZ E Z (x&&&mz Z);rw[RZ,if_pos this]
 have q0:∀ w∈v,dq (lz Z) w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);exact gm (ki c0 hx) Z
 have h7:(PZ Q).length=Q.length:=by simp[PZ]
 have h6:∀ j< (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1∧Q.getD j (0,L - 1)∈Q:=by intro j hj;rw[h7] at hj;simp[PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ_=>16)) (tz Z):=by
  refine⟨λ i hi=>ch Z i hi,λ j hj=>?_,?_⟩
  · obtain⟨e1,e2⟩:=h6 j hj;have h3:=h5 _ e2;rw[e1,x3 h3.1];exact h3
  · rw[tx,G1,h7];refine i5 λ j hj=>?_;rw[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have q5:Cl (PZ Q) (tz Z) (L - 1) (λ j=>L - 1 - (Q.getD j (0,L - 1)).2) t S:=by intro j hj q hq;obtain⟨e1,e2⟩:=h6 j hj;have b1:q+(L - 1 - (Q.getD j (0,L - 1)).2)< L - 1:=hq;rw[e1];exact b0 _ e2 q (by omega)
 have a4:=y4 X h4 h8 q5 hm (by omega)
 have b2:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - e.2)) - iv v) v S:=by
  have q2:∀ w∈v,SpOk (lz Z) w:=λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact jy _ _ _
  refine⟨h4,h8,q0,q2,_,λ j _=>by omega,q5,?_⟩
  rw[py h8,ad7,t8];intro j hj;have:=a4 j hj;omega
 have q7:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:=by intro i hli;right;rw[j6];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=ch Z i hli;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=h4.mem.1 hw;exact⟨w',hw',by rw[c5,hli,w9,hs];rfl⟩
 have u3:=hm.size.1;have c3:=h4.card
 have q3:Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=B9 (by
  change v.length≤ L - 1+1 - t;omega)
 have q8:rc (ve E Z) v=true:=nc (u0.imp id λ h=>h4.mem.1 h)
 have all:∀ p∈M,rs (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map λ e=>16+(L - 1 - e.2)) - iv v) v=false:=by intro p hpM;have h2:=q4 p hpM;simp only[chk,ld,ap] at h2;have h3:=z9 (by simp) h2 v d q7;simp only[mm,bR,n9,q8,q3,B4] at h3;exact f5 X (f:=λ z r=>rs (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (λ h=>rfl) b2 hm (by omega) h3
 have q1:k7 v=0:=gc λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);simp[vc,te]
 refine ez X (ac3 E Z) (xr E Z) c1 all b2 q6 q1 (by omega) hl ?_;intro q u _ hq _ hs;rw[ry] at hs;refine Nat.find_min n (show q< Nat.find n by omega) (hs.sol.mono le_rfl ?_);rintro x ((hx|hx)|hx)
 · exact A5 hx
 · exact A5 (h9 hx)
 · exact A4 hx
def FF : ℕ:=2 ^ MM - 1
lemma ffull : mFull [(FF,1)]=true:=by decide +kernel
noncomputable def okT (E Q:List (ℕ × ℕ))(Z L:ℕ)(ts:List ℕ):Bool:=ts.all (λ t=>!chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q:List (ℕ × ℕ))(e:ℕ × ℕ):Bool:=pOk e.1 Q&&Nat.ble e.2 15&&(Q.any (λ x=>Nat.ble e.2 x.2)||okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q:Y (ℕ × ℕ)}{e:ℕ × ℕ}(d:E=[]∨∃ e'∈six,E=[e']∧Imp [] e.1 e.2)(h:okE E Q e=true)(f:∀ e'∈Q,Imp E e'.1 e'.2):Imp E e.1 e.2:=by
 simp only[okE,okT,A8,F1,K2,E3,K5,D6] at h
 refine imp_of d h.1.1 (G7 h.1.2) f (h.2.imp (λ⟨x,hx,hx2⟩=>⟨x,hx,G7 hx2⟩) λ h t ht =>
  ⟨[(FF,1)],ffull,λ p hp=>?_⟩)
 simp only[A3] at hp;subst hp;exact h t ht
def pr (T:List (ℕ × ℕ))(Z:ℕ):List (ℕ × ℕ):=T.filter (λ e=>Nat.beq (Nat.land Z e.1) Z&&!Nat.beq Z e.1)
lemma okAll {T U:Y (ℕ × ℕ)}(h:U.all (λ e=>okE [] (pr T e.1) e)=true)(d:∀ e∈T,Imp [] e.1 e.2):∀ e∈U,Imp [] e.1 e.2:=λ e he=>imp_okE
 (A5 rfl) (E3.1 h e he) (λ e' h'=>d e' (F2 h'))
lemma apI {E A B:Y (ℕ × ℕ)}(d:∀ e∈A,Imp E e.1 e.2)(hb:∀ e∈B,Imp E e.1 e.2):∀ e∈A++B,Imp E e.1 e.2:=λ e he =>
 (C7.1 he).elim (d e) (hb e)
noncomputable def okS (T:List (ℕ × ℕ))(Z K:ℕ)(p:ℕ × ℕ × ℕ):Bool:=!chk [] (pr T Z) Z K p.1 p.2.1 p.2.2
def ac0 (M:List (ℕ × ℕ × ℕ))(t:ℕ):List (ℕ × ℕ):=(M.filter (λ p=>Nat.beq p.1 t)).map Prod.snd
def okP (T:List (ℕ × ℕ))(Z L:ℕ)(M:List (ℕ × ℕ × ℕ)):Bool:=pOk Z (pr T Z)&&Nat.ble L 15&&(List.range L).all (λ t=>mFull (ac0 M t))
lemma imp_run {T:Y (ℕ × ℕ)}{Z L:ℕ}(M:Y (ℕ × ℕ × ℕ))(k:∀ e∈T,Imp [] e.1 e.2)(d:okP T Z L M=true)(h:M.all (okS T Z (L - 1))=true):Imp [] Z L:=by simp only[okP,A8,E3,K5] at d;refine imp_of (A5 rfl) d.1.1 (G7 d.1.2) (λ e he=>k e (F2 he)) (A4 λ t ht=>⟨ac0 M t,d.2 t ht,λ p hq=>?_⟩);simp only[ac0,D3,C6] at hq;obtain⟨q,⟨f,j⟩,rfl⟩:=hq;have h1:=E3.1 h q f;have h2:q.1=t:=B2 j;simp only[okS,D6] at h1;rw[<-h2];exact h1
lemma appS {T:Y (ℕ × ℕ)}{Z K:ℕ}{A B:Y (ℕ × ℕ × ℕ)}(d:A.all (okS T Z K)=true)(hb:B.all (okS T Z K)=true):(A++B).all (okS T Z K)=true:=by rw[List.all_append,d,hb];rfl
def l8 (x:ℕ):List ℕ->Bool
 | r :: s :: l=>(!x.testBit r||x.testBit s)&&l8 x (s :: l)
 | _=>true
def j7 (x:ℕ):List ℕ->ℕ
 | r :: s :: l=>(bif x.testBit r&&!x.testBit s then 1 else 0)+j7 x (s :: l)
 | _=>0
lemma f7 (x r s:ℕ)(l:Y ℕ) : l8 x (r :: s :: l)=((!x.testBit r||x.testBit s)&&l8 x (s :: l)):=rfl
lemma jk (x r s:ℕ)(l:Y ℕ) : j7 x (r :: s :: l)=(bif x.testBit r&&!x.testBit s then 1 else 0)+j7 x (s :: l):=rfl
lemma l9 (x:ℕ)(b:J):∀ l:Y ℕ,(∀ r∈l,x.testBit r=b)->l8 x l=true
 | []=>λ_=>rfl
 | [_]=>λ_=>rfl
 | r :: s :: l=>λ h=>by
  have hr:=h r (by simp);have hs:=h s (by simp);have ih:=l9 x b (s :: l) (λ q hq=>h q (D8 _ hq));rw[f7,ih,hr,hs]
  cases b<;>rfl
lemma jz (d:J)(a b:ℕ):∀ l:Y ℕ,l8 a l=true->l8 b l=true->l8 (op d a b) l=true
 | []=>λ_ _=>rfl
 | [_]=>λ_ _=>rfl
 | r :: s :: l=>λ ha hb=>by
  rw[f7,A8] at ha hb⊢
  refine⟨?_,jz d a b (s :: l) ha.2 hb.2⟩;have h1:=ha.1;have h2:=hb.1;rw[b8,b8]
  cases d<;>cases ha':a.testBit r<;>cases hb':b.testBit r<;>cases ha'':a.testBit s <;>
   cases hb'':b.testBit s<;>simp_all
lemma t7 (x:ℕ):∀ l1 l2:Y ℕ,l8 x (l1++l2)=true->l8 x l1=true∧l8 x l2=true
 | [],l2=>λ h=>⟨rfl,h⟩
 | [_],[]=>λ_=>⟨rfl,rfl⟩
 | [r],s :: l2=>λ h=>by
  have h':l8 x (r :: s :: l2)=true:=h;rw[f7,A8] at h';exact⟨rfl,h'.2⟩
 | r :: s :: l1,l2=>λ h=>by
  have h':l8 x (r :: s :: (l1++l2))=true:=h;rw[f7,A8] at h';have ih:=t7 x (s :: l1) l2 h'.2;refine⟨?_,ih.2⟩;rw[f7,A8];exact⟨h'.1,ih.1⟩
lemma du (x:ℕ):∀ l:Y ℕ,l8 x l=true->j7 x l=0
 | []=>λ_=>rfl
 | [_]=>λ_=>rfl
 | r :: s :: l=>λ h=>by
  rw[f7,A8] at h;have ih:=du x (s :: l) h.2;rw[jk,ih,Nat.add_zero];have h1:=h.1
  cases hr:x.testBit r<;>cases hs:x.testBit s<;>simp_all
lemma ag (x:ℕ):∀ l1 l2:Y ℕ,j7 x (l1++l2)≤ j7 x l1+j7 x l2+1
 | [],l2=>by
  show j7 x l2≤ 0+j7 x l2+1
  omega
 | [_],[]=>by
  show (0:ℕ)≤ 0+0+1
  omega
 | [r],s :: l2=>by
  show (bif x.testBit r&&!x.testBit s then 1 else 0)+j7 x (s :: l2)≤ 0+j7 x (s :: l2)+1
  cases (x.testBit r&&!x.testBit s)<;>simp<;>omega
 | r :: s :: l1,l2=>by
  have ih:j7 x (s :: (l1++l2))≤ j7 x (s :: l1)+j7 x l2+1:=ag x (s :: l1) l2
  show (bif x.testBit r&&!x.testBit s then 1 else 0)+j7 x (s :: (l1++l2)) ≤
   ((bif x.testBit r&&!x.testBit s then 1 else 0)+j7 x (s :: l1))+j7 x l2+1
  omega
lemma w6 (a:ℕ):∀ l':Y ℕ,∀ s',a.testBit s'=true->l8 a (s' :: l')=true -> ∀ q∈s' :: l',a.testBit q=true
 | []=>λ s' hs' _ q hq=>by
  rcases A2.1 hq with rfl|hq'
  · exact hs'
  · simp at hq'
 | u :: l''=>λ s' hs' hm' q hq=>by
  rw[f7,A8] at hm';have hu:a.testBit u=true:=by have:=hm'.1;rw[hs'] at this;simpa using this
  rcases A2.1 hq with rfl|hq'
  · exact hs'
  · exact w6 a l'' u hu hm'.2 q hq'
lemma ew (a:ℕ):∀ l:Y ℕ,l8 a l=true -> ∃ l1 l2:Y ℕ,l=l1++l2∧(∀ r∈l1,a.testBit r=false)∧(∀ r∈l2,a.testBit r=true)
 | []=>λ_=>⟨[],[],rfl,by simp,by simp⟩
 | [r]=>λ_=>by
  cases h:a.testBit r with
  | false=>exact⟨[r],[],rfl,by simp[h],by simp⟩
  | true=>exact⟨[],[r],rfl,by simp,by simp[h]⟩
 | r :: s :: l=>λ hm=>by
  have hm0:=hm;rw[f7,A8] at hm
  cases h:a.testBit r with
  | true =>exact⟨[],r :: s :: l,rfl,by simp,w6 a (s :: l) r h hm0⟩
  | false =>
   obtain⟨l1,l2,he,h1,h2⟩:=ew a (s :: l) hm.2;refine⟨r :: l1,l2,by rw[he];rfl,?_,h2⟩;intro q hq
   rcases A2.1 hq with rfl|hq'
   · exact h
   · exact h1 q hq'
theorem jw {m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S) : ∀ l:Y ℕ,(∀ r∈l,m.testBit r=true)->(∀ x∈S,l8 x l=true)->j7 T l+1≤ 2 ^ t:=by
 induction h with
 | stop =>intro l _ hS;have:=du T l (hS T (by simp));simp[this]
 | @un k t a U _ ih =>
  intro l hm hS;obtain⟨l1,l2,rfl,h1,h2⟩:=ew a l (hS a (by simp));have e:∀ r∈l1,m.testBit r=true:=λ r hr=>hm r (F5 _ hr);have f:∀ r∈l2,m.testBit r=true:=λ r hr=>hm r (G8 _ hr)
  have e1:=ih l1 e (by
   intro x hx
   rcases A6.1 hx with rfl|hx'
   · apply l9 _ true;intro r hr;simp[B6,h1 r hr,e r hr]
   · exact(t7 x l1 l2 (hS x (J1 hx'))).1)
  have e2:=ih l2 f (by
   intro x hx
   rcases A6.1 hx with rfl|hx'
   · apply l9 _ false;intro r hr;simp[B6,h2 r hr,f r hr]
   · exact(t7 x l1 l2 (hS x (J1 hx'))).2)
  have ea:=ag T l1 l2;rw[Nat.pow_succ];generalize 2 ^ t=P at *
  omega
 | @bi k t d a b U _ _ _ ih =>
  intro l hm hS;apply ih l hm;intro x hx
  rcases A6.1 hx with rfl|hx'
  · exact jz d a b l (hS a (by simp)) (hS b (by simp))
  · exact hS x (J1 (J1 hx'))
theorem aa7 {Q:Y (ℕ × ℕ)}{u K:ℕ}(z:pOk 0 Q=true)(n:K≤ 15)(j:∀ e∈Q,ImpB [] u e.1 e.2)(f:∀ k t (S:I ℕ),(S:Set ℕ)⊆C (mz 0) (WZ [] 0)->Live Z0 (mz 0) (tz 0) k t S->2≤ t)(hb:∀ t≤ u,2≤ t->(∃ e∈Q,K≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk [] Q 0 (K - 1) t p.1 p.2=false) : ∀ q< K,¬ SolB (mz 0) (tz 0) q u (C (mz 0) (WZ [] 0)):=by
 intro q hq hsol
 classical
 have d:∃ q,SolB (mz 0) (tz 0) q u (C (mz 0) (WZ [] 0)):=⟨q,hsol⟩;have v:Nat.find d≤ q:=Nat.find_min' d hsol;obtain⟨k,hk,t,ht,S,hS,hl⟩:=(Nat.find_spec d).live
 have h:a7 (mz 0) (tz 0) k t (C (mz 0) (WZ [] 0)):=by intro q' u' hu' hq' _ hst;exact Nat.find_min d (show q'< Nat.find d by omega) (hst.solB.mono le_rfl (by omega) J5)
 exact imp_of_live (A5 rfl) z n (λ e he=>(j e he).mono ht) (by omega) hS hl h (hb t ht (f k t S hS hl))
abbrev p7:=ℕ->ℕ->ℕ->List W->Bool
def zv (a b:W):Bool:=Nat.beq a.s b.s&&Nat.beq a.a b.a&&Nat.beq a.b b.b&&Nat.beq a.c b.c&&Nat.beq a.r b.r && Nat.beq a.p b.p&&Nat.beq a.q b.q&&Nat.beq a.sp0 b.sp0&&Nat.beq a.spN b.spN
lemma vy {a b:W}(h:zv a b=true):a=b:=by
 cases a;cases b
 simp only[zv,A8,H7] at h;obtain⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩:=h;subst h1 h2 h3 h4 h5 h6 h7 h8 h9;rfl
def eh : List W->List W->Bool
 | [],[]=>true
 | a :: u,b :: v=>zv a b&&eh u v
 | _,_=>false
lemma ju : ∀ {u v:Y W},eh u v=true->u=v
 | [],[]=>λ_=>rfl
 | a :: u,b :: v=>λ h=>by
  simp only[eh,A8] at h;rw[vy h.1,ju h.2]
 | [],_ :: _=>λ h=>by simp[eh] at h
 | _ :: _,[]=>λ h=>by simp[eh] at h
def ac9 (F:p7)(L:List (ℕ × ℕ × ℕ × List W)):p7:=λ k t z v => bif L.any (λ s=>Nat.beq s.1 k&&Nat.beq s.2.1 t&&Nat.beq s.2.2.1 z&&eh s.2.2.2 v) then false else F k t z v
lemma a8 {F:p7}{L:Y (ℕ × ℕ × ℕ × Y W)}(h:∀ s∈L,F s.1 s.2.1 s.2.2.1 s.2.2.2=false) : ac9 F L=F:=by
 funext k t z v;unfold ac9
 cases hb:L.any (λ s=>Nat.beq s.1 k&&Nat.beq s.2.1 t&&Nat.beq s.2.2.1 z&&eh s.2.2.2 v) with
 | false=>rfl
 | true =>obtain⟨s,hs,hd⟩:=K2.1 hb;simp only[A8,H7] at hd;obtain⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=hd;have e:=h s hs;rw[h1,h2,h3,ju h4] at e;rw[e];rfl
noncomputable section
def rt (p q:p7)(l m g K H ph k t z:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) (iw t l (Nat.sub (Nat.succ k) t) v (λ y => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (mv p l m g k t z v y) (Nat.beq ph 1)) true (w7 (q (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) (j0 v) z v (λ h xs=>z6 H h (fs xs))))) true (Nat.ble (j0 v) 1)
def km (p0 q0:p7)(l m g B K t p H ph:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (c6 (λ z r=>rt p0 q0 l m g K H ph K t z r) g (λ h=>h v) (Nat.sub B (iv v))) (Nat.ble (j0 v) (Nat.sub (Nat.succ K) t))) (rc p v)
end
noncomputable def es (p0 q0:p7)(E Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool := (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => frc (gr l P m (t9 E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => au (pos t) l v 0 (λ r=>km p0 q0 l m g B K t p H ph r))) (ve E Z)) (pL (Q.map λ e=>16+(K - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma a9 (E Q:Y (ℕ × ℕ))(Z K t H d:ℕ) : es (b7 (lz Z) (mz Z) (pL (Q.map λ_=>16)) K) (a6 (lz Z) (mz Z) (pL (Q.map λ_=>16)) K K) E Q Z K t H d = chk E Q Z K t H d:=by unfold es chk;simp only[ld,ap];rfl
noncomputable def zy (l m g:Nat)(p q:p7):p7:=λ k t z v=>@Bool.rec (λ_=>Bool) (iw t l (Nat.sub (Nat.succ k) t) v (λ y => @Bool.rec (λ_=>Bool) (mv p l m g k t z v y) true (gd (k7 v) (q (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) (j0 v) z v mf))) (f3 (pos t) l (k+1 - t) v) (Nat.ble (j0 v) 1)
lemma c9 (l m g K n:ℕ):a6 l m g K (n+1)=zy l m g (b7 l m g K) (a6 l m g K n):=rfl
noncomputable def ad4 (l m g:Nat)(p:p7):p7:=λ k t z v=>@Bool.rec (λ_=>Bool) (iw t l (Nat.sub (Nat.succ k) t) v (λ y=>mv p l m g k t z v y)) (f3 (pos t) l (k+1 - t) v) (Nat.ble (j0 v) 1)
lemma rg (l m g n:ℕ):b7 l m g (n+1)=ad4 l m g (b7 l m g n):=rfl
def dW : W:=⟨0,0,0,0,0,0,0,0,0⟩
def aW (x y:W):W:=ic 0 false x y
def oW (x y:W):W:=ic 0 true x y
theorem aa7_Z {Z:ℕ}{Q:Y (ℕ × ℕ)}{u K:ℕ}(z:pOk Z Q=true)(n:K≤ 15)(j:∀ e∈Q,ImpB [] u e.1 e.2)(f:∀ k t (S:I ℕ),(S:Set ℕ)⊆C (mz Z) (WZ [] Z)->Live Z0 (mz Z) (tz Z) k t S->2≤ t)(hb:∀ t≤ u,2≤ t->(∃ e∈Q,K≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk [] Q Z (K - 1) t p.1 p.2=false) : ImpB [] u Z K:=by
 intro q hq hsol
 classical
 have d:∃ q,SolB (mz Z) (tz Z) q u (C (mz Z) (WZ [] Z)):=⟨q,hsol⟩;have v:Nat.find d≤ q:=Nat.find_min' d hsol;obtain⟨k,hk,t,ht,S,hS,hl⟩:=(Nat.find_spec d).live
 have h:a7 (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z)):=by intro q' u' hu' hq' _ hst;exact Nat.find_min d (show q'< Nat.find d by omega) (hst.solB.mono le_rfl (by omega) J5)
 exact imp_of_live (A5 rfl) z n (λ e he=>(j e he).mono ht) (by omega) hS hl h (hb t ht (f k t S hS hl))
theorem aa7_0 {Q:Y (ℕ × ℕ)}{u K:ℕ}(z:pOk 0 Q=true)(n:K≤ 15)(j:∀ e∈Q,ImpB [] u e.1 e.2)(hb:∀ t≤ u,(∃ e∈Q,K≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk [] Q 0 (K - 1) t p.1 p.2=false) : ∀ q< K,¬ SolB (mz 0) (tz 0) q u (C (mz 0) (WZ [] 0)):=by
 intro q hq hsol
 classical
 have d:∃ q,SolB (mz 0) (tz 0) q u (C (mz 0) (WZ [] 0)):=⟨q,hsol⟩;have v:Nat.find d≤ q:=Nat.find_min' d hsol;obtain⟨k,hk,t,ht,S,hS,hl⟩:=(Nat.find_spec d).live
 have h:a7 (mz 0) (tz 0) k t (C (mz 0) (WZ [] 0)):=by intro q' u' hu' hq' _ hst;exact Nat.find_min d (show q'< Nat.find d by omega) (hst.solB.mono le_rfl (by omega) J5)
 exact imp_of_live (A5 rfl) z n (λ e he=>(j e he).mono ht) (by omega) hS hl h (hb t ht)
def fW (x:W):W:=⟨x.s,x.a,x.b,x.c,3,x.p,x.q,x.sp0,x.spN⟩
def nW (z:ℕ)(x:W):W:=⟨x.s^^^mz z,x.b,x.a,x.c,0,Nat.xor x.p (lz z),Nat.xor x.q (lz z),x.spN,x.sp0⟩

def cut0 : List (ℕ × ℕ):=[]
lemma bounds0 : ∀ e∈cut0,Imp [] e.1 e.2:=by simp[cut0]
def y6 : List (ℕ × ℕ):=[(112,5),(76,5),(98,5),(82,5),(70,5),(200,5),(196,5),(100,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dv : y6.all (λ e=>okE [] (pr cut0 e.1) e)=true:=by decide +kernel
lemma cl : ∀ e∈y6,Imp [] e.1 e.2:=okAll dv bounds0
def cut1:=y6++cut0
lemma bounds1 : ∀ e∈cut1,Imp [] e.1 e.2:=apI cl bounds0
def y7 : List (ℕ × ℕ):=[(192,7),(72,8),(96,9),(68,9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dw : y7.all (λ e=>okE [] (pr cut1 e.1) e)=true:=by decide +kernel
lemma cm : ∀ e∈y7,Imp [] e.1 e.2:=okAll dw bounds1
def cut2:=y7++cut1
lemma bounds2 : ∀ e∈cut2,Imp [] e.1 e.2:=apI cm bounds1
def a0 (i:ℕ):W:=(gr (lz 64) (PZ (pr cut2 64)) (mz 64) (t9 [])).getD i dW
abbrev a5 : ℕ:=pL ((pr cut2 64).map λ_=>16)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_0 : b7 (lz 64) (mz 64) a5 12 10 1 0x9ce7294ab494672 [oW (nW 64 (a0 4)) (a0 0),a0 0,nW 64 (a0 4),a0 1,a0 2,a0 3]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_1 : b7 (lz 64) (mz 64) a5 12 10 1 0xa56759567294a34 [a0 0,a0 1,a0 2,nW 64 (a0 1),a0 3,aW (nW 64 (a0 1)) (a0 3),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_2 : b7 (lz 64) (mz 64) a5 12 10 1 0x94eb39567284a74 [a0 0,a0 1,a0 2,nW 64 (a0 1),a0 3,a0 4,aW (nW 64 (a0 1)) (a0 2)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_3 : b7 (lz 64) (mz 64) a5 12 10 1 0xa4a5394eb394a71 [a0 0,nW 64 (a0 4),a0 1,aW (nW 64 (a0 4)) (a0 1),a0 2,a0 3]=false:=by have _ := sp_0;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_4 : b7 (lz 64) (mz 64) a5 12 10 1 0x9463194a7584a70 [a0 0,nW 64 (a0 4),a0 1,a0 2,aW (nW 64 (a0 4)) (a0 2),a0 3,a0 4]=false:=by have _ := sp_1;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_5 : b7 (lz 64) (mz 64) a5 12 10 1 0x9ce7294ab494672 [oW (nW 64 (a0 4)) (a0 0),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_2;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_6 : b7 (lz 64) (mz 64) a5 12 10 1 0x94a529ce7584a71 [a0 0,nW 64 (a0 4),a0 1,a0 2,aW (nW 64 (a0 4)) (a0 2),a0 3]=false:=by have _ := sp_3;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_7 : b7 (lz 64) (mz 64) a5 12 10 1 0xa56759d67394a34 [a0 0,a0 2,nW 64 (a0 1),a0 3,aW (nW 64 (a0 1)) (a0 3),a0 4]=false:=by have _ := sp_4;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_8 : b7 (lz 64) (mz 64) a5 12 10 1 0xa4e748d2b194a72 [a0 0,a0 1,a0 2,oW (nW 64 (a0 1)) (a0 4),nW 64 (a0 1),a0 3,a0 4]=false:=by have _ := sp_5;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_9 : b7 (lz 64) (mz 64) a5 12 10 1 0x94eb39d67384a74 [a0 0,a0 2,nW 64 (a0 1),a0 3,a0 4,aW (nW 64 (a0 1)) (a0 2)]=false:=by have _ := sp_6;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_10 : b7 (lz 64) (mz 64) a5 12 10 1 0x9d6b5952b294674 [oW (nW 64 (a0 1)) (a0 0),a0 0,a0 2,nW 64 (a0 1),a0 3,a0 4]=false:=by have _ := sp_7;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_11 : b7 (lz 64) (mz 64) a5 12 10 1 0xa4a539ce7594a31 [a0 0,nW 64 (a0 4),a0 1,a0 2,a0 3,aW (nW 64 (a0 4)) (a0 3)]=false:=by have _ := sp_8;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_12 : b7 (lz 64) (mz 64) a5 12 10 1 0xa4a5394eb394a71 [a0 0,a0 1,aW (nW 64 (a0 4)) (a0 1),a0 2,a0 3,a0 4]=false:=by have _ := sp_9;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_13 : b7 (lz 64) (mz 64) a5 12 10 1 0xa56759d67394a34 [a0 0,a0 1,a0 2,a0 3,aW (nW 64 (a0 1)) (a0 3),a0 4]=false:=by have _ := sp_10;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_14 : b7 (lz 64) (mz 64) a5 12 10 1 0x9ca518c6b494671 [oW (nW 64 (a0 4)) (a0 0),a0 0,nW 64 (a0 4),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_11;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_15 : b7 (lz 64) (mz 64) a5 12 10 1 0xa56759d67394a34 [a0 0,a0 1,aW (nW 64 (a0 3)) (a0 1),a0 2,a0 3,a0 4]=false:=by have _ := sp_12;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_16 : b7 (lz 64) (mz 64) a5 12 10 1 0x956b59ceb294274 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 0)) (a0 1)]=false:=by have _ := sp_13;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_17 : b7 (lz 64) (mz 64) a5 12 10 1 0x956b594eb194274 [a0 0,a0 1,a0 2,nW 64 (a0 1),aW (nW 64 (a0 1)) (a0 0),a0 3,a0 4]=false:=by have _ := sp_14;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_18 : b7 (lz 64) (mz 64) a5 12 10 1 0xa4e74952b294a72 [a0 0,a0 1,a0 2,oW (nW 64 (a0 1)) (a0 4),a0 3,a0 4]=false:=by have _ := sp_15;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_19 : b7 (lz 64) (mz 64) a5 12 10 1 0x9d6b5952b294674 [oW (nW 64 (a0 1)) (a0 0),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_16;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_20 : b7 (lz 64) (mz 64) a5 12 10 1 0x956b59ceb294274 [a0 0,a0 2,nW 64 (a0 1),aW (nW 64 (a0 1)) (a0 0),a0 3,a0 4]=false:=by have _ := sp_17;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_21 : b7 (lz 64) (mz 64) a5 12 10 1 0xa4e74952b294a72 [a0 0,a0 2,oW (nW 64 (a0 1)) (a0 4),nW 64 (a0 1),a0 3,a0 4]=false:=by have _ := sp_18;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_22 : b7 (lz 64) (mz 64) a5 12 10 1 0xa4a539ce7594a31 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 4)) (a0 3)]=false:=by have _ := sp_19;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_23 : b7 (lz 64) (mz 64) a5 12 10 1 0xa56959569294a54 [a0 0,a0 1,a0 2,oW (nW 64 (a0 1)) (a0 3),a0 3,a0 4]=false:=by have _ := sp_20;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_24 : b7 (lz 64) (mz 64) a5 12 10 1 0x9d6b58d2b194674 [oW (nW 64 (a0 1)) (a0 0),a0 0,a0 1,a0 2,nW 64 (a0 1),a0 3,a0 4]=false:=by have _ := sp_21;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_25 : b7 (lz 64) (mz 64) a5 12 10 1 0xa4e5294a9594a52 [a0 0,oW (nW 64 (a0 4)) (a0 3),nW 64 (a0 4),a0 1,a0 2,a0 3]=false:=by have _ := sp_22;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_26 : b7 (lz 64) (mz 64) a5 12 10 1 0x952939cab394273 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 0)) (a0 4)]=false:=by have _ := sp_23;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_27 : b7 (lz 64) (mz 64) a5 12 10 1 0x9ca7294a958ca72 [a0 0,oW (nW 64 (a0 4)) (a0 2),nW 64 (a0 4),a0 1,a0 2,a0 3]=false:=by have _ := sp_24;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_28 : b7 (lz 64) (mz 64) a5 12 10 1 0xa56959569294a54 [a0 0,a0 2,oW (nW 64 (a0 1)) (a0 3),nW 64 (a0 1),a0 3,a0 4]=false:=by have _ := sp_25;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_29 : b7 (lz 64) (mz 64) a5 12 10 1 0xa56559d65394a14 [a0 0,nW 64 (a0 3),a0 1,aW (nW 64 (a0 3)) (a0 1),a0 2,a0 3,a0 4]=false:=by have _ := sp_26;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_30 : b7 (lz 64) (mz 64) a5 12 10 1 0xa56958d69194a54 [a0 0,a0 1,a0 2,oW (nW 64 (a0 1)) (a0 3),nW 64 (a0 1),a0 3,a0 4]=false:=by have _ := sp_27;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_31 : b7 (lz 64) (mz 64) a5 12 10 1 0xa463294a7594a30 [a0 0,nW 64 (a0 4),a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 4)) (a0 3)]=false:=by have _ := sp_28;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_32 : b7 (lz 64) (mz 64) a5 12 10 1 0xa4e7294ab494a72 [a0 0,oW (nW 64 (a0 4)) (a0 1),nW 64 (a0 4),a0 1,a0 2,a0 3]=false:=by have _ := sp_29;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_33 : b7 (lz 64) (mz 64) a5 12 10 1 0x956b59ceb294274 [a0 1,a0 2,a0 3,a0 4,nW 64 (a0 0),aW (nW 64 (a0 0)) (a0 1)]=false:=by have _ := sp_30;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_34 : b7 (lz 64) (mz 64) a5 12 10 1 0xa4a518c6b494a71 [a0 0,oW (nW 64 (a0 4)) (a0 1),nW 64 (a0 4),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_31;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_35 : b7 (lz 64) (mz 64) a5 12 10 1 0xa46328cab394a70 [a0 0,nW 64 (a0 4),a0 1,aW (nW 64 (a0 4)) (a0 1),a0 2,a0 3,a0 4]=false:=by have _ := sp_32;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_36 : b7 (lz 64) (mz 64) a5 12 9 2 0x95294a52738c654 [oW (oW (a0 0) (a0 3)) (a0 1),a0 0,oW (a0 1) (a0 2),a0 2,a0 3,a0 4]=false:=by have _ := sp_33;decide +kernel
def sb_37 : List (ℕ × ℕ × ℕ × List W):=[(9,2,0x95294a52738c654,[oW (oW (a0 0) (a0 3)) (a0 1),a0 0,oW (a0 1) (a0 2),a0 2,a0 3,a0 4])]
lemma hb_37 : ∀ s∈sb_37,b7 (lz 64) (mz 64) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[sb_37,A2,A3,B1,B7] at hs;subst hs;exact sp_36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_37 : a6 (lz 64) (mz 64) a5 12 (10+1) 10 2 0x95294a52738c654 [oW (a0 0) (a0 3),a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_34;rw[c9,<-a8 (F:=b7 (lz 64) (mz 64) a5 12) hb_37];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_38 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x9d294a56748ca54 [a0 0,oW (a0 1) (a0 3),oW (a0 1) (a0 2),a0 2,a0 3,a0 4]=false:=by have _ := sp_35;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_39 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x952b4a52938c674 [oW (a0 0) (a0 2),a0 0,oW (a0 1) (a0 2),a0 1,a0 3,a0 4]=false:=by have _ := sp_36;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_40 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x952b4a52938c674 [oW (a0 0) (a0 1),a0 0,oW (a0 1) (a0 2),a0 2,a0 3,a0 4]=false:=by have _ := sp_37;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_41 : b7 (lz 64) (mz 64) a5 12 10 2 0x9d2b39d2948ca74 [a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,aW (oW (a0 1) (a0 2)) (a0 4)]=false:=by have _ := sp_38;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_42 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x9d2949d6738ca54 [a0 0,oW (a0 1) (a0 3),oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_39;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_43 : b7 (lz 64) (mz 64) a5 12 10 2 0x9ce9294e948ca73 [a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4,aW (oW (a0 1) (a0 2)) (a0 4)]=false:=by have _ := sp_40;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_44 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x952b49d2928c674 [oW (a0 0) (a0 1),a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_41;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_45 : b7 (lz 64) (mz 64) a5 12 10 2 0x9d294a56748ca54 [a0 0,oW (oW (a0 1) (a0 2)) (a0 3),oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_42;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_46 : b7 (lz 64) (mz 64) a5 12 10 2 0x952b4a52938c674 [oW (oW (a0 1) (a0 2)) (a0 0),a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_43;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_47 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x94a739ce938c672 [oW (a0 0) (a0 4),a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_44;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_48 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x8ceb3a527384674 [oW (a0 0) (a0 2),a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_45;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_49 : b7 (lz 64) (mz 64) a5 12 10 2 0x9d294a56748ca54 [a0 0,oW (oW (a0 1) (a0 2)) (a0 3),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_46;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_50 : b7 (lz 64) (mz 64) a5 12 10 2 0x9d2b39d2948ca74 [a0 0,a0 1,a0 2,a0 3,aW (oW (a0 1) (a0 2)) (a0 4)]=false:=by have _ := sp_47;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_51 : b7 (lz 64) (mz 64) a5 12 10 2 0x952b4a52938c674 [oW (oW (a0 1) (a0 2)) (a0 0),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_48;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_52 : b7 (lz 64) (mz 64) a5 12 10 2 0x8d2b4a4e928c274 [a0 0,oW (a0 1) (a0 2),aW (oW (a0 1) (a0 2)) (a0 0),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_49;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_53 : b7 (lz 64) (mz 64) a5 12 10 2 0x9d274a56548ca34 [a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4,aW (oW (a0 1) (a0 2)) (a0 3)]=false:=by have _ := sp_50;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_54 : b7 (lz 64) (mz 64) a5 12 10 2 0x9ce9294e948ca73 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (oW (a0 1) (a0 2)) (a0 4)]=false:=by have _ := sp_51;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_55 : b7 (lz 64) (mz 64) a5 12 9 1 0x9c65294e948ca71 [a0 0,nW 64 (a0 4),fW (oW (a0 1) (a0 2)),aW (nW 64 (a0 4)) (fW (oW (a0 1) (a0 2))),a0 1,a0 2,a0 3]=false:=by have _ := sp_52;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_56 : b7 (lz 64) (mz 64) a5 12 9 1 0x94a718ca938c672 [oW (nW 64 (a0 4)) (a0 0),a0 0,nW 64 (a0 4),fW (oW (a0 1) (a0 2)),a0 1,a0 2,a0 3]=false:=by have _ := sp_53;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_57 : b7 (lz 64) (mz 64) a5 12 9 1 0x9c65294e948ca71 [a0 0,nW 64 (a0 4),aW (nW 64 (a0 4)) (fW (oW (a0 1) (a0 2))),a0 1,a0 2,a0 3]=false:=by have _ := sp_54;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_58 : b7 (lz 64) (mz 64) a5 12 9 1 0x9ce94a56948ca73 [a0 0,a0 1,a0 2,oW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 4),nW 64 (fW (oW (a0 1) (a0 2))),a0 3]=false:=by have _ := sp_55;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_59 : b7 (lz 64) (mz 64) a5 12 9 1 0x9ca739d2948ca72 [a0 0,fW (oW (a0 1) (a0 2)),aW (nW 64 (a0 4)) (fW (oW (a0 1) (a0 2))),a0 1,a0 2,a0 3]=false:=by have _ := sp_56;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_60 : b7 (lz 64) (mz 64) a5 12 9 1 0x9d274a56548ca34 [a0 0,a0 1,a0 2,nW 64 (fW (oW (a0 1) (a0 2))),a0 3,aW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 3),a0 4]=false:=by have _ := sp_57;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_61 : b7 (lz 64) (mz 64) a5 12 9 1 0x9ca739d2948ca72 [a0 0,aW (nW 64 (a0 4)) (fW (oW (a0 1) (a0 2))),a0 1,a0 2,a0 3]=false:=by have _ := sp_58;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_62 : b7 (lz 64) (mz 64) a5 12 10 2 0x9d274a56548ca34 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (oW (a0 1) (a0 2)) (a0 3)]=false:=by have _ := sp_59;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_63 : b7 (lz 64) (mz 64) a5 12 9 1 0x9d274956528ca34 [a0 0,fW (oW (a0 1) (a0 2)),a0 2,nW 64 (a0 1),a0 3,aW (nW 64 (a0 1)) (a0 3),a0 4]=false:=by have _ := sp_60;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_64 : b7 (lz 64) (mz 64) a5 12 9 1 0x9c65294e548ca31 [a0 0,nW 64 (a0 4),fW (oW (a0 1) (a0 2)),a0 1,a0 2,a0 3,aW (nW 64 (a0 4)) (a0 3)]=false:=by have _ := sp_61;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_65 : b7 (lz 64) (mz 64) a5 12 9 1 0x9c65294e948ca71 [a0 0,fW (oW (a0 1) (a0 2)),aW (nW 64 (a0 4)) (fW (oW (a0 1) (a0 2))),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_62;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_66 : b7 (lz 64) (mz 64) a5 12 9 1 0x9ce94a56948ca73 [a0 0,fW (oW (a0 1) (a0 2)),a0 1,a0 2,oW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 4),a0 3]=false:=by have _ := sp_63;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_67 : b7 (lz 64) (mz 64) a5 12 9 1 0x8d2b4a4e928c274 [a0 0,a0 1,a0 2,nW 64 (fW (oW (a0 1) (a0 2))),aW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 0),a0 3,a0 4]=false:=by have _ := sp_64;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_68 : b7 (lz 64) (mz 64) a5 12 9 1 0x9ca739d2948ca72 [a0 0,a0 1,a0 2,oW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 4),nW 64 (fW (oW (a0 1) (a0 2))),a0 3,a0 4]=false:=by have _ := sp_65;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_69 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x9ca73952938ca72 [a0 0,oW (a0 1) (a0 4),oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_66;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_70 : b7 (lz 64) (mz 64) a5 12 9 1 0x9c65294e948ca71 [a0 0,aW (nW 64 (a0 4)) (fW (oW (a0 1) (a0 2))),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_67;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_71 : b7 (lz 64) (mz 64) a5 12 9 1 0x9ce94a56948ca73 [a0 0,a0 1,a0 2,oW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 4),a0 3]=false:=by have _ := sp_68;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_72 : b7 (lz 64) (mz 64) a5 12 10 2 0x9ca739d2948ca72 [a0 0,oW (oW (a0 1) (a0 2)) (a0 4),oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_69;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_73 : b7 (lz 64) (mz 64) a5 12 9 1 0x94a718ca938c672 [oW (nW 64 (a0 4)) (a0 0),a0 0,fW (oW (a0 1) (a0 2)),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_70;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_74 : b7 (lz 64) (mz 64) a5 12 9 1 0x9c65294e548ca31 [a0 0,fW (oW (a0 1) (a0 2)),a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 4)) (a0 3)]=false:=by have _ := sp_71;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_75 : b7 (lz 64) (mz 64) a5 12 10 2 0x8d2b4a4e928c274 [a0 0,aW (oW (a0 1) (a0 2)) (a0 0),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_72;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_76 : b7 (lz 64) (mz 64) a5 12 9 1 0x9c6528ce928ca71 [a0 0,nW 64 (a0 4),fW (oW (a0 1) (a0 2)),a0 1,aW (nW 64 (a0 4)) (a0 1),a0 2,a0 3]=false:=by have _ := sp_73;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_77 : b7 (lz 64) (mz 64) a5 12 9 1 0x9ca728ca948ca72 [a0 0,oW (nW 64 (a0 4)) (a0 2),nW 64 (a0 4),fW (oW (a0 1) (a0 2)),a0 1,a0 3]=false:=by have _ := sp_74;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_78 : b7 (lz 64) (mz 64) a5 12 9 1 0x9d274a56548ca34 [a0 0,fW (oW (a0 1) (a0 2)),a0 1,a0 2,a0 3,aW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 3),a0 4]=false:=by have _ := sp_75;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_79 : b7 (lz 64) (mz 64) a5 12 9 1 0x9ca738d2918ca72 [a0 0,fW (oW (a0 1) (a0 2)),a0 2,oW (nW 64 (a0 1)) (a0 4),nW 64 (a0 1),a0 3,a0 4]=false:=by have _ := sp_76;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_80 : b7 (lz 64) (mz 64) a5 12 9 1 0x9ca518ca748ca52 [a0 0,oW (nW 64 (a0 4)) (a0 3),nW 64 (a0 4),fW (oW (a0 1) (a0 2)),a0 1,a0 2,a0 3]=false:=by have _ := sp_77;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_81 : b7 (lz 64) (mz 64) a5 12 9 1 0x9d274956528ca34 [a0 0,fW (oW (a0 1) (a0 2)),a0 1,a0 2,a0 3,aW (nW 64 (a0 1)) (a0 3),a0 4]=false:=by have _ := sp_78;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_82 : b7 (lz 64) (mz 64) a5 12 10 2 0x9ca739d2948ca72 [a0 0,oW (oW (a0 1) (a0 2)) (a0 4),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_79;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_83 : b7 (lz 64) (mz 64) a5 12 9 1 0x9ce94a56948ca73 [a0 0,fW (oW (a0 1) (a0 2)),a0 1,a0 2,oW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 4),nW 64 (fW (oW (a0 1) (a0 2))),a0 3]=false:=by have _ := sp_80;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_84 : b7 (lz 64) (mz 64) a5 12 9 1 0x9d2b4a56948ca74 [a0 0,fW (oW (a0 1) (a0 2)),a0 1,oW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 2),nW 64 (fW (oW (a0 1) (a0 2))),a0 3,a0 4]=false:=by have _ := sp_81;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_85 : b7 (lz 64) (mz 64) a5 12 9 1 0x952b48d2918c674 [oW (nW 64 (a0 1)) (a0 0),a0 0,fW (oW (a0 1) (a0 2)),a0 2,nW 64 (a0 1),a0 3,a0 4]=false:=by have _ := sp_82;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_86 : b7 (lz 64) (mz 64) a5 12 9 1 0x9d2b4a56948ca74 [a0 0,oW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 1),fW (oW (a0 1) (a0 2)),a0 2,nW 64 (fW (oW (a0 1) (a0 2))),a0 3,a0 4]=false:=by have _ := sp_83;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_87 : b7 (lz 64) (mz 64) a5 12 9 1 0x9ca739d2948ca72 [a0 0,a0 1,a0 2,oW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 4),a0 3,a0 4]=false:=by have _ := sp_84;decide +kernel
def sa_88 : List (ℕ × ℕ × ℕ × List W):=[(10,2,0x95294a52738c654,[oW (a0 0) (a0 3),a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]),(10,2,0x9d294a56748ca54,[a0 0,oW (a0 1) (a0 3),oW (a0 1) (a0 2),a0 2,a0 3,a0 4]),(10,2,0x952b4a52938c674,[oW (a0 0) (a0 2),a0 0,oW (a0 1) (a0 2),a0 1,a0 3,a0 4]),(10,2,0x952b4a52938c674,[oW (a0 0) (a0 1),a0 0,oW (a0 1) (a0 2),a0 2,a0 3,a0 4]),(10,2,0x9d2949d6738ca54,[a0 0,oW (a0 1) (a0 3),oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]),(10,2,0x952b49d2928c674,[oW (a0 0) (a0 1),a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]),(10,2,0x94a739ce938c672,[oW (a0 0) (a0 4),a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]),(10,2,0x8ceb3a527384674,[oW (a0 0) (a0 2),a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]),(10,2,0x9ca73952938ca72,[a0 0,oW (a0 1) (a0 4),oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4])]
lemma ha_88 : ∀ s∈sa_88,a6 (lz 64) (mz 64) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sa_88,A2,B1,B7] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact sp_37
 · exact sp_38
 · exact sp_39
 · exact sp_40
 · exact sp_42
 · exact sp_44
 · exact sp_47
 · exact sp_48
 · exact sp_69
def sb_88 : List (ℕ × ℕ × ℕ × List W):=[(10,2,0x9d2b39d2948ca74,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,aW (oW (a0 1) (a0 2)) (a0 4)]),(10,2,0x9ce9294e948ca73,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4,aW (oW (a0 1) (a0 2)) (a0 4)]),(10,2,0x9d294a56748ca54,[a0 0,oW (oW (a0 1) (a0 2)) (a0 3),oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]),(10,2,0x952b4a52938c674,[oW (oW (a0 1) (a0 2)) (a0 0),a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]),(10,2,0x9d294a56748ca54,[a0 0,oW (oW (a0 1) (a0 2)) (a0 3),a0 1,a0 2,a0 3,a0 4]),(10,2,0x9d2b39d2948ca74,[a0 0,a0 1,a0 2,a0 3,aW (oW (a0 1) (a0 2)) (a0 4)]),(10,2,0x952b4a52938c674,[oW (oW (a0 1) (a0 2)) (a0 0),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,0x8d2b4a4e928c274,[a0 0,oW (a0 1) (a0 2),aW (oW (a0 1) (a0 2)) (a0 0),a0 1,a0 2,a0 3,a0 4]),(10,2,0x9d274a56548ca34,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4,aW (oW (a0 1) (a0 2)) (a0 3)]),(10,2,0x9ce9294e948ca73,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (oW (a0 1) (a0 2)) (a0 4)]),(9,1,0x9c65294e948ca71,[a0 0,nW 64 (a0 4),fW (oW (a0 1) (a0 2)),aW (nW 64 (a0 4)) (fW (oW (a0 1) (a0 2))),a0 1,a0 2,a0 3]),(9,1,0x94a718ca938c672,[oW (nW 64 (a0 4)) (a0 0),a0 0,nW 64 (a0 4),fW (oW (a0 1) (a0 2)),a0 1,a0 2,a0 3]),(9,1,0x9c65294e948ca71,[a0 0,nW 64 (a0 4),aW (nW 64 (a0 4)) (fW (oW (a0 1) (a0 2))),a0 1,a0 2,a0 3]),(9,1,0x9ce94a56948ca73,[a0 0,a0 1,a0 2,oW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 4),nW 64 (fW (oW (a0 1) (a0 2))),a0 3]),(9,1,0x9ca739d2948ca72,[a0 0,fW (oW (a0 1) (a0 2)),aW (nW 64 (a0 4)) (fW (oW (a0 1) (a0 2))),a0 1,a0 2,a0 3]),(9,1,0x9d274a56548ca34,[a0 0,a0 1,a0 2,nW 64 (fW (oW (a0 1) (a0 2))),a0 3,aW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 3),a0 4]),(9,1,0x9ca739d2948ca72,[a0 0,aW (nW 64 (a0 4)) (fW (oW (a0 1) (a0 2))),a0 1,a0 2,a0 3]),(10,2,0x9d274a56548ca34,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (oW (a0 1) (a0 2)) (a0 3)]),(9,1,0x9d274956528ca34,[a0 0,fW (oW (a0 1) (a0 2)),a0 2,nW 64 (a0 1),a0 3,aW (nW 64 (a0 1)) (a0 3),a0 4]),(9,1,0x9c65294e548ca31,[a0 0,nW 64 (a0 4),fW (oW (a0 1) (a0 2)),a0 1,a0 2,a0 3,aW (nW 64 (a0 4)) (a0 3)]),(9,1,0x9c65294e948ca71,[a0 0,fW (oW (a0 1) (a0 2)),aW (nW 64 (a0 4)) (fW (oW (a0 1) (a0 2))),a0 1,a0 2,a0 3,a0 4]),(9,1,0x9ce94a56948ca73,[a0 0,fW (oW (a0 1) (a0 2)),a0 1,a0 2,oW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 4),a0 3]),(9,1,0x8d2b4a4e928c274,[a0 0,a0 1,a0 2,nW 64 (fW (oW (a0 1) (a0 2))),aW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 0),a0 3,a0 4]),(9,1,0x9ca739d2948ca72,[a0 0,a0 1,a0 2,oW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 4),nW 64 (fW (oW (a0 1) (a0 2))),a0 3,a0 4]),(9,1,0x9c65294e948ca71,[a0 0,aW (nW 64 (a0 4)) (fW (oW (a0 1) (a0 2))),a0 1,a0 2,a0 3,a0 4]),(9,1,0x9ce94a56948ca73,[a0 0,a0 1,a0 2,oW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 4),a0 3]),(10,2,0x9ca739d2948ca72,[a0 0,oW (oW (a0 1) (a0 2)) (a0 4),oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]),(9,1,0x94a718ca938c672,[oW (nW 64 (a0 4)) (a0 0),a0 0,fW (oW (a0 1) (a0 2)),a0 1,a0 2,a0 3,a0 4]),(9,1,0x9c65294e548ca31,[a0 0,fW (oW (a0 1) (a0 2)),a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 4)) (a0 3)]),(10,2,0x8d2b4a4e928c274,[a0 0,aW (oW (a0 1) (a0 2)) (a0 0),a0 1,a0 2,a0 3,a0 4]),(9,1,0x9c6528ce928ca71,[a0 0,nW 64 (a0 4),fW (oW (a0 1) (a0 2)),a0 1,aW (nW 64 (a0 4)) (a0 1),a0 2,a0 3]),(9,1,0x9ca728ca948ca72,[a0 0,oW (nW 64 (a0 4)) (a0 2),nW 64 (a0 4),fW (oW (a0 1) (a0 2)),a0 1,a0 3]),(9,1,0x9d274a56548ca34,[a0 0,fW (oW (a0 1) (a0 2)),a0 1,a0 2,a0 3,aW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 3),a0 4]),(9,1,0x9ca738d2918ca72,[a0 0,fW (oW (a0 1) (a0 2)),a0 2,oW (nW 64 (a0 1)) (a0 4),nW 64 (a0 1),a0 3,a0 4]),(9,1,0x9ca518ca748ca52,[a0 0,oW (nW 64 (a0 4)) (a0 3),nW 64 (a0 4),fW (oW (a0 1) (a0 2)),a0 1,a0 2,a0 3]),(9,1,0x9d274956528ca34,[a0 0,fW (oW (a0 1) (a0 2)),a0 1,a0 2,a0 3,aW (nW 64 (a0 1)) (a0 3),a0 4]),(10,2,0x9ca739d2948ca72,[a0 0,oW (oW (a0 1) (a0 2)) (a0 4),a0 1,a0 2,a0 3,a0 4]),(9,1,0x9ce94a56948ca73,[a0 0,fW (oW (a0 1) (a0 2)),a0 1,a0 2,oW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 4),nW 64 (fW (oW (a0 1) (a0 2))),a0 3]),(9,1,0x9d2b4a56948ca74,[a0 0,fW (oW (a0 1) (a0 2)),a0 1,oW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 2),nW 64 (fW (oW (a0 1) (a0 2))),a0 3,a0 4]),(9,1,0x952b48d2918c674,[oW (nW 64 (a0 1)) (a0 0),a0 0,fW (oW (a0 1) (a0 2)),a0 2,nW 64 (a0 1),a0 3,a0 4]),(9,1,0x9d2b4a56948ca74,[a0 0,oW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 1),fW (oW (a0 1) (a0 2)),a0 2,nW 64 (fW (oW (a0 1) (a0 2))),a0 3,a0 4]),(9,1,0x9ca739d2948ca72,[a0 0,a0 1,a0 2,oW (nW 64 (fW (oW (a0 1) (a0 2)))) (a0 4),a0 3,a0 4])]
lemma hb_88 : ∀ s∈sb_88,b7 (lz 64) (mz 64) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sb_88,A2,B1,B7] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact sp_41
 · exact sp_43
 · exact sp_45
 · exact sp_46
 · exact sp_49
 · exact sp_50
 · exact sp_51
 · exact sp_52
 · exact sp_53
 · exact sp_54
 · exact sp_55
 · exact sp_56
 · exact sp_57
 · exact sp_58
 · exact sp_59
 · exact sp_60
 · exact sp_61
 · exact sp_62
 · exact sp_63
 · exact sp_64
 · exact sp_65
 · exact sp_66
 · exact sp_67
 · exact sp_68
 · exact sp_70
 · exact sp_71
 · exact sp_72
 · exact sp_73
 · exact sp_74
 · exact sp_75
 · exact sp_76
 · exact sp_77
 · exact sp_78
 · exact sp_79
 · exact sp_80
 · exact sp_81
 · exact sp_82
 · exact sp_83
 · exact sp_84
 · exact sp_85
 · exact sp_86
 · exact sp_87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_88 : a6 (lz 64) (mz 64) a5 12 (11+1) 11 2 0x9d2b4a56948ca74 [a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_85;rw[c9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 11) ha_88,<-a8 (F:=b7 (lz 64) (mz 64) a5 12) hb_88];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_89 : b7 (lz 64) (mz 64) a5 12 10 2 0x95294ad2748c654 [oW (oW (a0 0) (a0 3)) (a0 2),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_86;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_90 : b7 (lz 64) (mz 64) a5 12 10 2 0x9d695a529394654 [oW (oW (a0 0) (a0 3)) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_87;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_91 : b7 (lz 64) (mz 64) a5 12 10 2 0x9d2739ca9494653 [oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,a0 4,aW (oW (a0 0) (a0 3)) (a0 4)]=false:=by have _ := sp_88;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_92 : b7 (lz 64) (mz 64) a5 12 10 2 0x95294ad2748c654 [oW (oW (a0 0) (a0 3)) (a0 2),oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_89;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_93 : b7 (lz 64) (mz 64) a5 12 10 2 0x9d695a529394654 [oW (oW (a0 0) (a0 3)) (a0 1),oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_90;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_94 : b7 (lz 64) (mz 64) a5 12 10 2 0x9d6959d29294654 [oW (a0 0) (a0 3),a0 0,a0 1,aW (oW (a0 0) (a0 3)) (a0 1),a0 2,a0 3,a0 4]=false:=by have _ := sp_91;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_95 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x94e54a4a9394252 [oW (a0 0) (a0 4),oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_92;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_96 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x95695a4e9294254 [oW (a0 0) (a0 1),oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_93;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_97 : b7 (lz 64) (mz 64) a5 12 10 2 0x8ce93ad25484654 [oW (a0 0) (a0 3),a0 0,a0 1,a0 2,aW (oW (a0 0) (a0 3)) (a0 2),a0 3,a0 4]=false:=by have _ := sp_94;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_98 : b7 (lz 64) (mz 64) a5 12 9 1 0x9ce5294a9494652 [fW (oW (a0 0) (a0 3)),oW (nW 64 (a0 4)) (a0 0),nW 64 (a0 4),a0 1,a0 2,a0 3]=false:=by have _ := sp_95;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_99 : b7 (lz 64) (mz 64) a5 12 10 2 0x9d2739ca9494653 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (oW (a0 0) (a0 3)) (a0 4)]=false:=by have _ := sp_96;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_100 : b7 (lz 64) (mz 64) a5 12 9 1 0x9d6959d29294654 [a0 0,a0 2,nW 64 (a0 1),aW (nW 64 (a0 1)) (fW (oW (a0 0) (a0 3))),a0 3,a0 4]=false:=by have _ := sp_97;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_101 : b7 (lz 64) (mz 64) a5 12 9 1 0x9ce5294a9494652 [fW (oW (a0 0) (a0 3)),oW (nW 64 (a0 4)) (a0 0),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_98;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_102 : b7 (lz 64) (mz 64) a5 12 10 2 0x9d6959d29294654 [a0 0,a0 1,aW (oW (a0 0) (a0 3)) (a0 1),a0 2,a0 3,a0 4]=false:=by have _ := sp_99;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_103 : b7 (lz 64) (mz 64) a5 12 9 1 0x9d6959529294654 [fW (oW (a0 0) (a0 3)),oW (nW 64 (a0 1)) (a0 0),a0 2,nW 64 (a0 1),a0 3,a0 4]=false:=by have _ := sp_100;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_104 : b7 (lz 64) (mz 64) a5 12 9 1 0x8ce939525184654 [fW (oW (a0 0) (a0 3)),a0 0,a0 1,a0 2,nW 64 (a0 1),a0 3,a0 4,aW (nW 64 (a0 1)) (a0 2)]=false:=by have _ := sp_101;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_105 : b7 (lz 64) (mz 64) a5 12 9 1 0x9d6959d29294654 [a0 0,a0 1,a0 2,aW (nW 64 (a0 1)) (fW (oW (a0 0) (a0 3))),a0 3,a0 4]=false:=by have _ := sp_102;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_106 : b7 (lz 64) (mz 64) a5 12 9 1 0x9ca3394a9294651 [fW (oW (a0 0) (a0 3)),a0 0,nW 64 (a0 4),a0 1,aW (nW 64 (a0 4)) (a0 1),a0 2,a0 3]=false:=by have _ := sp_103;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_107 : b7 (lz 64) (mz 64) a5 12 9 1 0x9ca318c69494651 [fW (oW (a0 0) (a0 3)),oW (nW 64 (a0 4)) (a0 0),nW 64 (a0 4),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_104;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_108 : b7 (lz 64) (mz 64) a5 12 9 1 0x9d6959529194654 [a0 0,a0 1,a0 2,nW 64 (a0 1),aW (nW 64 (a0 1)) (fW (oW (a0 0) (a0 3))),a0 3,a0 4]=false:=by have _ := sp_105;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_109 : b7 (lz 64) (mz 64) a5 12 9 1 0x9d6959529294654 [fW (oW (a0 0) (a0 3)),oW (nW 64 (a0 1)) (a0 0),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_106;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_110 : b7 (lz 64) (mz 64) a5 12 9 1 0x8c6119465484650 [fW (oW (a0 0) (a0 3)),a0 0,nW 64 (a0 4),a0 1,a0 2,aW (nW 64 (a0 4)) (a0 2),a0 3,a0 4]=false:=by have _ := sp_107;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_111 : b7 (lz 64) (mz 64) a5 12 9 1 0x8ce939d25284654 [fW (oW (a0 0) (a0 3)),a0 0,a0 2,nW 64 (a0 1),a0 3,a0 4,aW (nW 64 (a0 1)) (a0 2)]=false:=by have _ := sp_108;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_112 : b7 (lz 64) (mz 64) a5 12 10 2 0x9ce54a4e9494652 [oW (oW (a0 0) (a0 3)) (a0 4),oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_109;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_113 : b7 (lz 64) (mz 64) a5 12 9 1 0x8ca329ca5484651 [fW (oW (a0 0) (a0 3)),a0 0,nW 64 (a0 4),a0 1,a0 2,aW (nW 64 (a0 4)) (a0 2),a0 3]=false:=by have _ := sp_110;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_114 : b7 (lz 64) (mz 64) a5 12 9 1 0x9d6959d29294654 [a0 0,a0 1,a0 2,a0 3,a0 4,nW 64 (fW (oW (a0 0) (a0 3))),aW (nW 64 (fW (oW (a0 0) (a0 3)))) (a0 1)]=false:=by have _ := sp_111;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_115 : b7 (lz 64) (mz 64) a5 12 9 1 0x9ce54a4e9494652 [a0 0,a0 1,a0 2,a0 3,oW (nW 64 (fW (oW (a0 0) (a0 3)))) (a0 4),a0 4,nW 64 (fW (oW (a0 0) (a0 3)))]=false:=by have _ := sp_112;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_116 : b7 (lz 64) (mz 64) a5 12 9 1 0x9ca3394a9294651 [fW (oW (a0 0) (a0 3)),a0 0,a0 1,aW (nW 64 (a0 4)) (a0 1),a0 2,a0 3,a0 4]=false:=by have _ := sp_113;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_117 : b7 (lz 64) (mz 64) a5 12 9 1 0x8ce93ad25484654 [a0 0,a0 1,a0 2,aW (nW 64 (a0 2)) (fW (oW (a0 0) (a0 3))),a0 3,a0 4]=false:=by have _ := sp_114;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_118 : b7 (lz 64) (mz 64) a5 12 9 1 0x8ce93ad25484654 [a0 0,a0 1,a0 2,a0 3,a0 4,nW 64 (fW (oW (a0 0) (a0 3))),aW (nW 64 (fW (oW (a0 0) (a0 3)))) (a0 2)]=false:=by have _ := sp_115;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_119 : b7 (lz 64) (mz 64) a5 12 9 1 0x9d6958d29194654 [fW (oW (a0 0) (a0 3)),oW (nW 64 (a0 1)) (a0 0),a0 1,a0 2,nW 64 (a0 1),a0 3,a0 4]=false:=by have _ := sp_116;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_120 : b7 (lz 64) (mz 64) a5 12 9 1 0x952739ca9394253 [fW (oW (a0 0) (a0 3)),a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 0)) (a0 4)]=false:=by have _ := sp_117;decide +kernel
def sa_121 : List (ℕ × ℕ × ℕ × List W):=[(10,2,0x94e54a4a9394252,[oW (a0 0) (a0 4),oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,0x95695a4e9294254,[oW (a0 0) (a0 1),oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,a0 4])]
lemma ha_121 : ∀ s∈sa_121,a6 (lz 64) (mz 64) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sa_121,A2,B1,B7] at hs
 rcases hs with rfl|rfl
 · exact sp_95
 · exact sp_96
def sb_121 : List (ℕ × ℕ × ℕ × List W):=[(10,2,0x95294ad2748c654,[oW (oW (a0 0) (a0 3)) (a0 2),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,0x9d695a529394654,[oW (oW (a0 0) (a0 3)) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,0x9d2739ca9494653,[oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,a0 4,aW (oW (a0 0) (a0 3)) (a0 4)]),(10,2,0x95294ad2748c654,[oW (oW (a0 0) (a0 3)) (a0 2),oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,0x9d695a529394654,[oW (oW (a0 0) (a0 3)) (a0 1),oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,0x9d6959d29294654,[oW (a0 0) (a0 3),a0 0,a0 1,aW (oW (a0 0) (a0 3)) (a0 1),a0 2,a0 3,a0 4]),(10,2,0x8ce93ad25484654,[oW (a0 0) (a0 3),a0 0,a0 1,a0 2,aW (oW (a0 0) (a0 3)) (a0 2),a0 3,a0 4]),(9,1,0x9ce5294a9494652,[fW (oW (a0 0) (a0 3)),oW (nW 64 (a0 4)) (a0 0),nW 64 (a0 4),a0 1,a0 2,a0 3]),(10,2,0x9d2739ca9494653,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (oW (a0 0) (a0 3)) (a0 4)]),(9,1,0x9d6959d29294654,[a0 0,a0 2,nW 64 (a0 1),aW (nW 64 (a0 1)) (fW (oW (a0 0) (a0 3))),a0 3,a0 4]),(9,1,0x9ce5294a9494652,[fW (oW (a0 0) (a0 3)),oW (nW 64 (a0 4)) (a0 0),a0 1,a0 2,a0 3,a0 4]),(10,2,0x9d6959d29294654,[a0 0,a0 1,aW (oW (a0 0) (a0 3)) (a0 1),a0 2,a0 3,a0 4]),(9,1,0x9d6959529294654,[fW (oW (a0 0) (a0 3)),oW (nW 64 (a0 1)) (a0 0),a0 2,nW 64 (a0 1),a0 3,a0 4]),(9,1,0x8ce939525184654,[fW (oW (a0 0) (a0 3)),a0 0,a0 1,a0 2,nW 64 (a0 1),a0 3,a0 4,aW (nW 64 (a0 1)) (a0 2)]),(9,1,0x9d6959d29294654,[a0 0,a0 1,a0 2,aW (nW 64 (a0 1)) (fW (oW (a0 0) (a0 3))),a0 3,a0 4]),(9,1,0x9ca3394a9294651,[fW (oW (a0 0) (a0 3)),a0 0,nW 64 (a0 4),a0 1,aW (nW 64 (a0 4)) (a0 1),a0 2,a0 3]),(9,1,0x9ca318c69494651,[fW (oW (a0 0) (a0 3)),oW (nW 64 (a0 4)) (a0 0),nW 64 (a0 4),a0 1,a0 2,a0 3,a0 4]),(9,1,0x9d6959529194654,[a0 0,a0 1,a0 2,nW 64 (a0 1),aW (nW 64 (a0 1)) (fW (oW (a0 0) (a0 3))),a0 3,a0 4]),(9,1,0x9d6959529294654,[fW (oW (a0 0) (a0 3)),oW (nW 64 (a0 1)) (a0 0),a0 1,a0 2,a0 3,a0 4]),(9,1,0x8c6119465484650,[fW (oW (a0 0) (a0 3)),a0 0,nW 64 (a0 4),a0 1,a0 2,aW (nW 64 (a0 4)) (a0 2),a0 3,a0 4]),(9,1,0x8ce939d25284654,[fW (oW (a0 0) (a0 3)),a0 0,a0 2,nW 64 (a0 1),a0 3,a0 4,aW (nW 64 (a0 1)) (a0 2)]),(10,2,0x9ce54a4e9494652,[oW (oW (a0 0) (a0 3)) (a0 4),oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,a0 4]),(9,1,0x8ca329ca5484651,[fW (oW (a0 0) (a0 3)),a0 0,nW 64 (a0 4),a0 1,a0 2,aW (nW 64 (a0 4)) (a0 2),a0 3]),(9,1,0x9d6959d29294654,[a0 0,a0 1,a0 2,a0 3,a0 4,nW 64 (fW (oW (a0 0) (a0 3))),aW (nW 64 (fW (oW (a0 0) (a0 3)))) (a0 1)]),(9,1,0x9ce54a4e9494652,[a0 0,a0 1,a0 2,a0 3,oW (nW 64 (fW (oW (a0 0) (a0 3)))) (a0 4),a0 4,nW 64 (fW (oW (a0 0) (a0 3)))]),(9,1,0x9ca3394a9294651,[fW (oW (a0 0) (a0 3)),a0 0,a0 1,aW (nW 64 (a0 4)) (a0 1),a0 2,a0 3,a0 4]),(9,1,0x8ce93ad25484654,[a0 0,a0 1,a0 2,aW (nW 64 (a0 2)) (fW (oW (a0 0) (a0 3))),a0 3,a0 4]),(9,1,0x8ce93ad25484654,[a0 0,a0 1,a0 2,a0 3,a0 4,nW 64 (fW (oW (a0 0) (a0 3))),aW (nW 64 (fW (oW (a0 0) (a0 3)))) (a0 2)]),(9,1,0x9d6958d29194654,[fW (oW (a0 0) (a0 3)),oW (nW 64 (a0 1)) (a0 0),a0 1,a0 2,nW 64 (a0 1),a0 3,a0 4]),(9,1,0x952739ca9394253,[fW (oW (a0 0) (a0 3)),a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 0)) (a0 4)])]
lemma hb_121 : ∀ s∈sb_121,b7 (lz 64) (mz 64) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sb_121,A2,B1,B7] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact sp_89
 · exact sp_90
 · exact sp_91
 · exact sp_92
 · exact sp_93
 · exact sp_94
 · exact sp_97
 · exact sp_98
 · exact sp_99
 · exact sp_100
 · exact sp_101
 · exact sp_102
 · exact sp_103
 · exact sp_104
 · exact sp_105
 · exact sp_106
 · exact sp_107
 · exact sp_108
 · exact sp_109
 · exact sp_110
 · exact sp_111
 · exact sp_112
 · exact sp_113
 · exact sp_114
 · exact sp_115
 · exact sp_116
 · exact sp_117
 · exact sp_118
 · exact sp_119
 · exact sp_120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_121 : a6 (lz 64) (mz 64) a5 12 (11+1) 11 2 0x9d695ad29494654 [oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_118;rw[c9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 11) ha_121,<-a8 (F:=b7 (lz 64) (mz 64) a5 12) hb_121];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_122 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x9ca739d2748ca52 [a0 0,oW (a0 1) (a0 2),a0 1,a0 2,oW (a0 3) (a0 4),a0 3,a0 4]=false:=by have _ := sp_119;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_123 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x9ce74a4e9494652 [oW (a0 0) (a0 3),a0 0,a0 1,a0 2,oW (a0 3) (a0 4),a0 4]=false:=by have _ := sp_120;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_124 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x94a73a4e748c652 [oW (a0 0) (a0 2),a0 0,a0 1,a0 2,oW (a0 3) (a0 4),a0 3,a0 4]=false:=by have _ := sp_121;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_125 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x9ce54a4e7494632 [oW (a0 0) (a0 3),a0 0,a0 1,a0 2,oW (a0 3) (a0 4),a0 3,a0 4]=false:=by have _ := sp_122;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_126 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x9ca53a52758ca51 [a0 0,a0 1,oW (a0 2) (a0 4),a0 2,oW (a0 3) (a0 4),a0 3]=false:=by have _ := sp_123;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_127 : a6 (lz 64) (mz 64) a5 12 11 10 2 0xa4e549d27494a32 [a0 0,oW (a0 1) (a0 3),a0 1,a0 2,oW (a0 3) (a0 4),a0 3,a0 4]=false:=by have _ := sp_124;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_128 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x9ce749ce9394652 [oW (a0 0) (a0 1),a0 0,a0 1,a0 2,oW (a0 3) (a0 4),a0 3,a0 4]=false:=by have _ := sp_125;decide +kernel
def sa_129 : List (ℕ × ℕ × ℕ × List W):=[(10,2,0x9ca739d2748ca52,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,oW (a0 3) (a0 4),a0 3,a0 4]),(10,2,0x9ce74a4e9494652,[oW (a0 0) (a0 3),a0 0,a0 1,a0 2,oW (a0 3) (a0 4),a0 4]),(10,2,0x94a73a4e748c652,[oW (a0 0) (a0 2),a0 0,a0 1,a0 2,oW (a0 3) (a0 4),a0 3,a0 4]),(10,2,0x9ce54a4e7494632,[oW (a0 0) (a0 3),a0 0,a0 1,a0 2,oW (a0 3) (a0 4),a0 3,a0 4]),(10,2,0x9ca53a52758ca51,[a0 0,a0 1,oW (a0 2) (a0 4),a0 2,oW (a0 3) (a0 4),a0 3]),(10,2,0xa4e549d27494a32,[a0 0,oW (a0 1) (a0 3),a0 1,a0 2,oW (a0 3) (a0 4),a0 3,a0 4]),(10,2,0x9ce749ce9394652,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,oW (a0 3) (a0 4),a0 3,a0 4])]
lemma ha_129 : ∀ s∈sa_129,a6 (lz 64) (mz 64) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sa_129,A2,B1,B7] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact sp_122
 · exact sp_123
 · exact sp_124
 · exact sp_125
 · exact sp_126
 · exact sp_127
 · exact sp_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_129 : a6 (lz 64) (mz 64) a5 12 (11+1) 11 2 0xa4e74a529594a52 [a0 0,a0 1,a0 2,oW (a0 3) (a0 4),a0 3,a0 4]=false:=by have _ := sp_126;rw[c9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 11) ha_129];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_130 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x9ce7294e548ca33 [a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4,aW (a0 3) (a0 4)]=false:=by have _ := sp_127;decide +kernel
def sa_131 : List (ℕ × ℕ × ℕ × List W):=[(10,2,0x9ce7294e548ca33,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4,aW (a0 3) (a0 4)])]
lemma ha_131 : ∀ s∈sa_131,a6 (lz 64) (mz 64) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[sa_131,A2,A3,B1,B7] at hs;subst hs;exact sp_130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_131 : a6 (lz 64) (mz 64) a5 12 (11+1) 11 2 0xa52739ce7594a33 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 3) (a0 4)]=false:=by have _ := sp_128;rw[c9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 11) ha_131];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_132 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x9ce929ce938ca73 [a0 0,oW (a0 1) (a0 2),a0 2,a0 3,a0 4,aW (a0 1) (a0 4)]=false:=by have _ := sp_129;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_133 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x9ce9294e928ca73 [a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4,aW (a0 1) (a0 4)]=false:=by have _ := sp_130;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_134 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x9d2739ca9294653 [oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 1) (a0 4)]=false:=by have _ := sp_131;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_135 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x94e929ca928c673 [oW (a0 0) (a0 2),a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 1) (a0 4)]=false:=by have _ := sp_132;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_136 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x9ce729ce738ca53 [a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4,aW (a0 1) (a0 4)]=false:=by have _ := sp_133;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_137 : a6 (lz 64) (mz 64) a5 12 11 10 2 0xa527394e9294a53 [a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4,aW (a0 1) (a0 4)]=false:=by have _ := sp_134;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_138 : a6 (lz 64) (mz 64) a5 12 11 10 2 0xa4e739ce9394a52 [a0 0,a0 1,a0 2,oW (a0 3) (a0 4),a0 3,aW (a0 1) (a0 4)]=false:=by have _ := sp_135;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_139 : b7 (lz 64) (mz 64) a5 12 10 2 0x9ce929ce938ca73 [a0 0,a0 1,oW (aW (a0 1) (a0 4)) (a0 2),a0 2,a0 3,a0 4]=false:=by have _ := sp_136;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_140 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x9d29394ab194673 [oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 1) (a0 4)]=false:=by have _ := sp_137;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_141 : b7 (lz 64) (mz 64) a5 12 10 2 0x9d2939cab294673 [oW (aW (a0 1) (a0 4)) (a0 0),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_138;decide +kernel
def sa_142 : List (ℕ × ℕ × ℕ × List W):=[(10,2,0x9ce929ce938ca73,[a0 0,oW (a0 1) (a0 2),a0 2,a0 3,a0 4,aW (a0 1) (a0 4)]),(10,2,0x9ce9294e928ca73,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4,aW (a0 1) (a0 4)]),(10,2,0x9d2739ca9294653,[oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 1) (a0 4)]),(10,2,0x94e929ca928c673,[oW (a0 0) (a0 2),a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 1) (a0 4)]),(10,2,0x9ce729ce738ca53,[a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4,aW (a0 1) (a0 4)]),(10,2,0xa527394e9294a53,[a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4,aW (a0 1) (a0 4)]),(10,2,0xa4e739ce9394a52,[a0 0,a0 1,a0 2,oW (a0 3) (a0 4),a0 3,aW (a0 1) (a0 4)]),(10,2,0x9d29394ab194673,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 1) (a0 4)])]
lemma ha_142 : ∀ s∈sa_142,a6 (lz 64) (mz 64) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sa_142,A2,B1,B7] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact sp_132
 · exact sp_133
 · exact sp_134
 · exact sp_135
 · exact sp_136
 · exact sp_137
 · exact sp_138
 · exact sp_140
def sb_142 : List (ℕ × ℕ × ℕ × List W):=[(10,2,0x9ce929ce938ca73,[a0 0,a0 1,oW (aW (a0 1) (a0 4)) (a0 2),a0 2,a0 3,a0 4]),(10,2,0x9d2939cab294673,[oW (aW (a0 1) (a0 4)) (a0 0),a0 0,a0 1,a0 2,a0 3,a0 4])]
lemma hb_142 : ∀ s∈sb_142,b7 (lz 64) (mz 64) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sb_142,A2,B1,B7] at hs
 rcases hs with rfl|rfl
 · exact sp_139
 · exact sp_141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_142 : a6 (lz 64) (mz 64) a5 12 (11+1) 11 2 0xa52939ceb394a73 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 1) (a0 4)]=false:=by have _ := sp_139;rw[c9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 11) ha_142,<-a8 (F:=b7 (lz 64) (mz 64) a5 12) hb_142];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_143 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x95294a52738c654 [oW (a0 0) (a0 2),a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_140;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_144 : b7 (lz 64) (mz 64) a5 12 10 2 0x9d294a56748ca54 [a0 0,oW (oW (a0 1) (a0 3)) (a0 2),oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_141;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_145 : b7 (lz 64) (mz 64) a5 12 10 2 0x9d695a529394654 [oW (oW (a0 1) (a0 3)) (a0 0),a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_142;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_146 : b7 (lz 64) (mz 64) a5 12 10 2 0xa527394e9494a53 [a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4,aW (oW (a0 1) (a0 3)) (a0 4)]=false:=by have _ := sp_143;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_147 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x9d675a527394634 [oW (a0 0) (a0 3),a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_144;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_148 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x9d6959d29294654 [oW (a0 0) (a0 1),a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_145;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_149 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x9ce549ce9394652 [oW (a0 0) (a0 4),a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_146;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_150 : b7 (lz 64) (mz 64) a5 12 10 2 0xa527394e9494a53 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (oW (a0 1) (a0 3)) (a0 4)]=false:=by have _ := sp_147;decide +kernel
def sa_151 : List (ℕ × ℕ × ℕ × List W):=[(10,2,0x95294a52738c654,[oW (a0 0) (a0 2),a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4]),(10,2,0x9d675a527394634,[oW (a0 0) (a0 3),a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4]),(10,2,0x9d6959d29294654,[oW (a0 0) (a0 1),a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4]),(10,2,0x9ce549ce9394652,[oW (a0 0) (a0 4),a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4])]
lemma ha_151 : ∀ s∈sa_151,a6 (lz 64) (mz 64) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sa_151,A2,B1,B7] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact sp_143
 · exact sp_147
 · exact sp_148
 · exact sp_149
def sb_151 : List (ℕ × ℕ × ℕ × List W):=[(10,2,0x9d695a529394654,[oW (oW (a0 0) (a0 3)) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,0x9d294a56748ca54,[a0 0,oW (oW (a0 1) (a0 3)) (a0 2),oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4]),(10,2,0x9d695a529394654,[oW (oW (a0 1) (a0 3)) (a0 0),a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4]),(10,2,0xa527394e9494a53,[a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4,aW (oW (a0 1) (a0 3)) (a0 4)]),(10,2,0x9d294a56748ca54,[a0 0,oW (oW (a0 1) (a0 2)) (a0 3),a0 1,a0 2,a0 3,a0 4]),(10,2,0xa527394e9494a53,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (oW (a0 1) (a0 3)) (a0 4)])]
lemma hb_151 : ∀ s∈sb_151,b7 (lz 64) (mz 64) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sb_151,A2,B1,B7] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact sp_90
 · exact sp_144
 · exact sp_145
 · exact sp_146
 · exact sp_49
 · exact sp_150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_151 : a6 (lz 64) (mz 64) a5 12 (11+1) 11 2 0xa5695a569494a54 [a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_148;rw[c9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 11) ha_151,<-a8 (F:=b7 (lz 64) (mz 64) a5 12) hb_151];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_152 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x95294a52738c654 [oW (a0 0) (a0 1),a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]=false:=by have _ := sp_149;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_153 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x94e93a565484a54 [a0 0,oW (a0 1) (a0 2),a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]=false:=by have _ := sp_150;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_154 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x95274ad2548c634 [oW (a0 0) (a0 3),a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]=false:=by have _ := sp_151;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_155 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x9d274a56548ca34 [a0 0,oW (a0 1) (a0 3),a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]=false:=by have _ := sp_152;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_156 : b7 (lz 64) (mz 64) a5 12 10 2 0x95294ad2548c654 [oW (oW (a0 2) (a0 3)) (a0 0),a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]=false:=by have _ := sp_153;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_157 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x8d2949ce738c254 [a0 0,a0 1,aW (a0 0) (a0 1),oW (a0 2) (a0 3),a0 2,a0 3,a0 4]=false:=by have _ := sp_154;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_158 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x94a53a4e748c652 [oW (a0 0) (a0 4),a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]=false:=by have _ := sp_155;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_159 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x8ce93ad25484654 [oW (a0 0) (a0 2),a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]=false:=by have _ := sp_156;decide +kernel
def sa_160 : List (ℕ × ℕ × ℕ × List W):=[(10,2,0x95294a52738c654,[oW (a0 0) (a0 1),a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]),(10,2,0x94e93a565484a54,[a0 0,oW (a0 1) (a0 2),a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]),(10,2,0x95274ad2548c634,[oW (a0 0) (a0 3),a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]),(10,2,0x9d274a56548ca34,[a0 0,oW (a0 1) (a0 3),a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]),(10,2,0x8d2949ce738c254,[a0 0,a0 1,aW (a0 0) (a0 1),oW (a0 2) (a0 3),a0 2,a0 3,a0 4]),(10,2,0x94a53a4e748c652,[oW (a0 0) (a0 4),a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]),(10,2,0x8ce93ad25484654,[oW (a0 0) (a0 2),a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4])]
lemma ha_160 : ∀ s∈sa_160,a6 (lz 64) (mz 64) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sa_160,A2,B1,B7] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact sp_152
 · exact sp_153
 · exact sp_154
 · exact sp_155
 · exact sp_157
 · exact sp_158
 · exact sp_159
def sb_160 : List (ℕ × ℕ × ℕ × List W):=[(10,2,0x95294ad2748c654,[oW (oW (a0 0) (a0 3)) (a0 2),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,0x9d294a56748ca54,[a0 0,oW (oW (a0 1) (a0 2)) (a0 3),a0 1,a0 2,a0 3,a0 4]),(10,2,0x95294ad2548c654,[oW (oW (a0 2) (a0 3)) (a0 0),a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4])]
lemma hb_160 : ∀ s∈sb_160,b7 (lz 64) (mz 64) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sb_160,A2,B1,B7] at hs
 rcases hs with rfl|rfl|rfl
 · exact sp_89
 · exact sp_49
 · exact sp_156
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_160 : a6 (lz 64) (mz 64) a5 12 (11+1) 11 2 0x9d294ad6758ca54 [a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]=false:=by have _ := sp_157;rw[c9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 11) ha_160,<-a8 (F:=b7 (lz 64) (mz 64) a5 12) hb_160];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_161 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x95294ad2748c654 [oW (a0 0) (a0 3),oW (a0 0) (a0 2),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_158;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_162 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x8d294ace738c254 [oW (a0 0) (a0 3),oW (a0 0) (a0 2),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_159;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_163 : b7 (lz 64) (mz 64) a5 12 10 2 0x8d294ad2748c654 [oW (oW (a0 0) (a0 2)) (a0 3),oW (a0 0) (a0 2),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_160;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_164 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x8d2b4a4e928c274 [oW (a0 0) (a0 1),oW (a0 0) (a0 2),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_161;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_165 : b7 (lz 64) (mz 64) a5 12 10 2 0x8ca73a4e948c672 [oW (oW (a0 0) (a0 2)) (a0 4),oW (a0 0) (a0 2),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_162;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_166 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x8ca73a4a938c272 [oW (a0 0) (a0 4),oW (a0 0) (a0 2),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_163;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_167 : b7 (lz 64) (mz 64) a5 12 10 2 0x94a73a4e948c672 [oW (oW (a0 0) (a0 2)) (a0 4),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_164;decide +kernel
def sa_168 : List (ℕ × ℕ × ℕ × List W):=[(10,2,0x95294ad2748c654,[oW (a0 0) (a0 3),oW (a0 0) (a0 2),a0 1,a0 2,a0 3,a0 4]),(10,2,0x8d294ace738c254,[oW (a0 0) (a0 3),oW (a0 0) (a0 2),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,0x8d2b4a4e928c274,[oW (a0 0) (a0 1),oW (a0 0) (a0 2),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,0x8ca73a4a938c272,[oW (a0 0) (a0 4),oW (a0 0) (a0 2),a0 0,a0 1,a0 2,a0 3,a0 4])]
lemma ha_168 : ∀ s∈sa_168,a6 (lz 64) (mz 64) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sa_168,A2,B1,B7] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact sp_161
 · exact sp_162
 · exact sp_164
 · exact sp_166
def sb_168 : List (ℕ × ℕ × ℕ × List W):=[(10,2,0x95294ad2748c654,[oW (oW (a0 0) (a0 3)) (a0 2),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,0x8d294ad2748c654,[oW (oW (a0 0) (a0 2)) (a0 3),oW (a0 0) (a0 2),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,0x952b4a52938c674,[oW (oW (a0 1) (a0 2)) (a0 0),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,0x8ca73a4e948c672,[oW (oW (a0 0) (a0 2)) (a0 4),oW (a0 0) (a0 2),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,0x94a73a4e948c672,[oW (oW (a0 0) (a0 2)) (a0 4),a0 0,a0 1,a0 2,a0 3,a0 4])]
lemma hb_168 : ∀ s∈sb_168,b7 (lz 64) (mz 64) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sb_168,A2,B1,B7] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · exact sp_89
 · exact sp_163
 · exact sp_51
 · exact sp_165
 · exact sp_167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_168 : a6 (lz 64) (mz 64) a5 12 (11+1) 11 2 0x952b4ad2948c674 [oW (a0 0) (a0 2),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_165;rw[c9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 11) ha_168,<-a8 (F:=b7 (lz 64) (mz 64) a5 12) hb_168];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_169 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x94e53a4e748c652 [oW (a0 0) (a0 3),a0 0,a0 1,oW (a0 2) (a0 4),a0 2,a0 3,a0 4]=false:=by have _ := sp_166;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_170 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x9ce539d2748ca52 [a0 0,oW (a0 1) (a0 3),a0 1,oW (a0 2) (a0 4),a0 2,a0 3,a0 4]=false:=by have _ := sp_167;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_171 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x94e739ce938c672 [oW (a0 0) (a0 1),a0 0,a0 1,oW (a0 2) (a0 4),a0 2,a0 3,a0 4]=false:=by have _ := sp_168;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_172 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x94a729d27484a72 [a0 0,oW (a0 1) (a0 2),a0 1,oW (a0 2) (a0 4),a0 2,a0 3,a0 4]=false:=by have _ := sp_169;decide +kernel
def sa_173 : List (ℕ × ℕ × ℕ × List W):=[(10,2,0x94e53a4e748c652,[oW (a0 0) (a0 3),a0 0,a0 1,oW (a0 2) (a0 4),a0 2,a0 3,a0 4]),(10,2,0x9ce539d2748ca52,[a0 0,oW (a0 1) (a0 3),a0 1,oW (a0 2) (a0 4),a0 2,a0 3,a0 4]),(10,2,0x94e739ce938c672,[oW (a0 0) (a0 1),a0 0,a0 1,oW (a0 2) (a0 4),a0 2,a0 3,a0 4]),(10,2,0x94a729d27484a72,[a0 0,oW (a0 1) (a0 2),a0 1,oW (a0 2) (a0 4),a0 2,a0 3,a0 4])]
lemma ha_173 : ∀ s∈sa_173,a6 (lz 64) (mz 64) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sa_173,A2,B1,B7] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact sp_169
 · exact sp_170
 · exact sp_171
 · exact sp_172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_173 : a6 (lz 64) (mz 64) a5 12 (11+1) 11 2 0x9ce73a52958ca72 [a0 0,a0 1,oW (a0 2) (a0 4),a0 2,a0 3,a0 4]=false:=by have _ := sp_170;rw[c9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 11) ha_173];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_174 : b7 (lz 64) (mz 64) a5 12 10 2 0x952b4a52928c674 [oW (oW (a0 0) (a0 1)) (a0 2),oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_171;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_175 : b7 (lz 64) (mz 64) a5 12 10 2 0x9d695a529294654 [oW (oW (a0 0) (a0 1)) (a0 3),oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_172;decide +kernel
def sb_176 : List (ℕ × ℕ × ℕ × List W):=[(10,2,0x9d695a529394654,[oW (oW (a0 0) (a0 3)) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,0x952b4a52928c674,[oW (oW (a0 0) (a0 1)) (a0 2),oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,0x9d695a529294654,[oW (oW (a0 0) (a0 1)) (a0 3),oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4])]
lemma hb_176 : ∀ s∈sb_176,b7 (lz 64) (mz 64) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sb_176,A2,B1,B7] at hs
 rcases hs with rfl|rfl|rfl
 · exact sp_90
 · exact sp_174
 · exact sp_175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_176 : a6 (lz 64) (mz 64) a5 12 (11+1) 11 2 0x9d6b5a52b394674 [oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_173;rw[c9,<-a8 (F:=b7 (lz 64) (mz 64) a5 12) hb_176];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_177 : a6 (lz 64) (mz 64) a5 12 11 10 2 0x8ce9294e928c273 [a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4,aW (a0 0) (a0 4)]=false:=by have _ := sp_174;decide +kernel
def sa_178 : List (ℕ × ℕ × ℕ × List W):=[(10,2,0x8ce9294e928c273,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4,aW (a0 0) (a0 4)])]
lemma ha_178 : ∀ s∈sa_178,a6 (lz 64) (mz 64) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[sa_178,A2,A3,B1,B7] at hs;subst hs;exact sp_177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_178 : a6 (lz 64) (mz 64) a5 12 (11+1) 11 2 0x952939ceb394273 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 0) (a0 4)]=false:=by have _ := sp_175;rw[c9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 11) ha_178];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_179 : b7 (lz 64) (mz 64) a5 12 10 2 0xa4a5394eb394a71 [a0 0,nW 64 (a0 4),a0 1,aW (nW 64 (a0 4)) (a0 1),a0 2,a0 3]=false:=by have _ := sp_176;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_180 : b7 (lz 64) (mz 64) a5 12 10 2 0x9ce7294ab494672 [oW (nW 64 (a0 4)) (a0 0),a0 0,nW 64 (a0 4),a0 1,a0 2,a0 3]=false:=by have _ := sp_177;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_181 : b7 (lz 64) (mz 64) a5 12 10 2 0xa4e74952b294a72 [a0 0,a0 1,a0 2,oW (nW 64 (a0 1)) (a0 4),a0 3,a0 4]=false:=by have _ := sp_178;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_182 : b7 (lz 64) (mz 64) a5 12 10 2 0x952939cab394273 [a0 1,a0 2,a0 3,a0 4,nW 64 (a0 0),aW (nW 64 (a0 0)) (a0 4)]=false:=by have _ := sp_179;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_183 : b7 (lz 64) (mz 64) a5 12 10 2 0xa4a5394eb394a71 [a0 0,a0 1,aW (nW 64 (a0 4)) (a0 1),a0 2,a0 3,a0 4]=false:=by have _ := sp_180;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_184 : b7 (lz 64) (mz 64) a5 12 9 1 0x94eb39d67384a74 [a0 0,nW 64 (a0 2),nW 64 (a0 1),aW (nW 64 (a0 1)) (nW 64 (a0 2)),a0 3,a0 4]=false:=by have _ := sp_181;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_185 : b7 (lz 64) (mz 64) a5 12 9 1 0x95675ace7394234 [nW 64 (a0 3),a0 1,a0 2,a0 4,nW 64 (a0 0),aW (nW 64 (a0 0)) (nW 64 (a0 3))]=false:=by have _ := sp_182;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_186 : b7 (lz 64) (mz 64) a5 12 10 2 0xa4e74952b294a72 [a0 0,a0 2,oW (nW 64 (a0 1)) (a0 4),nW 64 (a0 1),a0 3,a0 4]=false:=by have _ := sp_183;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_187 : b7 (lz 64) (mz 64) a5 12 10 2 0x952939cab394273 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 0)) (a0 4)]=false:=by have _ := sp_184;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_188 : b7 (lz 64) (mz 64) a5 12 10 2 0x9ce7294ab494672 [oW (nW 64 (a0 4)) (a0 0),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_185;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_189 : b7 (lz 64) (mz 64) a5 12 10 2 0x956b59ceb294274 [a0 1,a0 2,a0 3,a0 4,nW 64 (a0 0),aW (nW 64 (a0 0)) (a0 1)]=false:=by have _ := sp_186;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_190 : b7 (lz 64) (mz 64) a5 12 9 1 0x94eb39d67384a74 [a0 0,a0 2,nW 64 (a0 1),aW (nW 64 (a0 1)) (nW 64 (a0 2)),a0 3,a0 4]=false:=by have _ := sp_187;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_191 : b7 (lz 64) (mz 64) a5 12 10 2 0xa56759d67394a34 [a0 0,a0 1,a0 2,a0 3,aW (nW 64 (a0 1)) (a0 3),a0 4]=false:=by have _ := sp_188;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_192 : b7 (lz 64) (mz 64) a5 12 10 2 0xa4a539ce7594a31 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 4)) (a0 3)]=false:=by have _ := sp_189;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_193 : b7 (lz 64) (mz 64) a5 12 10 2 0x956b59ceb294274 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 0)) (a0 1)]=false:=by have _ := sp_190;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_194 : b7 (lz 64) (mz 64) a5 12 9 1 0x95675ace7394234 [a0 1,a0 2,a0 3,a0 4,nW 64 (a0 0),aW (nW 64 (a0 0)) (nW 64 (a0 3))]=false:=by have _ := sp_191;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_195 : b7 (lz 64) (mz 64) a5 12 10 2 0x9ca7294a958ca72 [a0 0,oW (nW 64 (a0 4)) (a0 2),nW 64 (a0 4),a0 1,a0 2,a0 3]=false:=by have _ := sp_192;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_196 : b7 (lz 64) (mz 64) a5 12 10 2 0xa4a539ce7594a31 [a0 0,nW 64 (a0 4),a0 1,a0 2,a0 3,aW (nW 64 (a0 4)) (a0 3)]=false:=by have _ := sp_193;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_197 : b7 (lz 64) (mz 64) a5 12 10 2 0xa56759d67394a34 [a0 0,a0 1,aW (nW 64 (a0 3)) (a0 1),a0 2,a0 3,a0 4]=false:=by have _ := sp_194;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_198 : b7 (lz 64) (mz 64) a5 12 10 2 0x9d6b5952b294674 [oW (nW 64 (a0 1)) (a0 0),a0 0,a0 2,nW 64 (a0 1),a0 3,a0 4]=false:=by have _ := sp_195;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_199 : b7 (lz 64) (mz 64) a5 12 10 2 0xa52539ce7594a33 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 3)) (a0 4)]=false:=by have _ := sp_196;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_200 : b7 (lz 64) (mz 64) a5 12 10 2 0x94a929ce7584a73 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 2)) (a0 4)]=false:=by have _ := sp_197;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_201 : b7 (lz 64) (mz 64) a5 12 10 2 0xa56959569294a54 [a0 0,a0 2,oW (nW 64 (a0 1)) (a0 3),nW 64 (a0 1),a0 3,a0 4]=false:=by have _ := sp_198;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_202 : b7 (lz 64) (mz 64) a5 12 10 2 0x9d6b5952b294674 [oW (nW 64 (a0 1)) (a0 0),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_199;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_203 : b7 (lz 64) (mz 64) a5 12 9 1 0x94eb39d67384a74 [a0 0,a0 1,nW 64 (a0 2),aW (nW 64 (a0 1)) (nW 64 (a0 2)),a0 3,a0 4]=false:=by have _ := sp_200;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_204 : b7 (lz 64) (mz 64) a5 12 10 2 0x95675ace7394234 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 0)) (a0 3)]=false:=by have _ := sp_201;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_205 : b7 (lz 64) (mz 64) a5 12 10 2 0xa4e5294a9594a52 [a0 0,oW (nW 64 (a0 4)) (a0 3),nW 64 (a0 4),a0 1,a0 2,a0 3]=false:=by have _ := sp_202;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_206 : b7 (lz 64) (mz 64) a5 12 10 2 0x94a529ce7584a71 [a0 0,nW 64 (a0 4),a0 1,a0 2,aW (nW 64 (a0 4)) (a0 2),a0 3]=false:=by have _ := sp_203;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_207 : b7 (lz 64) (mz 64) a5 12 10 2 0xa4e7294ab494a72 [a0 0,oW (nW 64 (a0 4)) (a0 1),nW 64 (a0 4),a0 1,a0 2,a0 3]=false:=by have _ := sp_204;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_208 : b7 (lz 64) (mz 64) a5 12 10 2 0x9ca7294a958ca72 [a0 0,oW (nW 64 (a0 4)) (a0 2),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_205;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_209 : b7 (lz 64) (mz 64) a5 12 10 2 0xa529394eb394a73 [a0 0,a0 2,nW 64 (a0 1),a0 3,a0 4,aW (nW 64 (a0 1)) (a0 4)]=false:=by have _ := sp_206;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_210 : b7 (lz 64) (mz 64) a5 12 10 2 0x94a929ce7584a73 [a0 0,a0 1,nW 64 (a0 2),a0 3,a0 4,aW (nW 64 (a0 2)) (a0 4)]=false:=by have _ := sp_207;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_211 : b7 (lz 64) (mz 64) a5 12 10 2 0xa56759d67394a34 [a0 0,a0 2,nW 64 (a0 1),a0 3,aW (nW 64 (a0 1)) (a0 3),a0 4]=false:=by have _ := sp_208;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_212 : b7 (lz 64) (mz 64) a5 12 10 2 0x94eb39d67384a74 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 1)) (a0 2)]=false:=by have _ := sp_209;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_213 : b7 (lz 64) (mz 64) a5 12 10 2 0xa56959569294a54 [a0 0,a0 1,a0 2,oW (nW 64 (a0 1)) (a0 3),a0 3,a0 4]=false:=by have _ := sp_210;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_214 : b7 (lz 64) (mz 64) a5 12 10 2 0xa4e54a525594a12 [a0 0,oW (nW 64 (a0 3)) (a0 4),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_211;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_215 : b7 (lz 64) (mz 64) a5 12 10 2 0x94eb39d67384a74 [a0 0,a0 2,nW 64 (a0 1),a0 3,a0 4,aW (nW 64 (a0 1)) (a0 2)]=false:=by have _ := sp_212;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_216 : b7 (lz 64) (mz 64) a5 12 9 1 0xa4e728cab294a72 [oW (nW 64 (a0 1)) (nW 64 (a0 4)),a0 0,nW 64 (a0 4),a0 1,a0 2,a0 3]=false:=by have _ := sp_213;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_217 : b7 (lz 64) (mz 64) a5 12 10 2 0x94a529ce7584a71 [a0 0,a0 1,a0 2,aW (nW 64 (a0 4)) (a0 2),a0 3,a0 4]=false:=by have _ := sp_214;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_218 : b7 (lz 64) (mz 64) a5 12 9 1 0xa4a339ce7594a31 [a0 0,nW 64 (a0 4),aW (nW 64 (a0 3)) (nW 64 (a0 4)),a0 1,a0 2,a0 3]=false:=by have _ := sp_215;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_219 : b7 (lz 64) (mz 64) a5 12 10 2 0x94e73ad65584a34 [a0 0,a0 1,a0 2,a0 3,aW (nW 64 (a0 2)) (a0 3),a0 4]=false:=by have _ := sp_216;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_220 : b7 (lz 64) (mz 64) a5 12 10 2 0x956b59ceb294274 [a0 0,a0 1,a0 2,aW (nW 64 (a0 1)) (a0 0),a0 3,a0 4]=false:=by have _ := sp_217;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_221 : b7 (lz 64) (mz 64) a5 12 10 2 0x94eb39567284a74 [a0 0,a0 1,a0 2,nW 64 (a0 1),a0 3,a0 4,aW (nW 64 (a0 1)) (a0 2)]=false:=by have _ := sp_218;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_222 : b7 (lz 64) (mz 64) a5 12 10 2 0x94eb39d67384a74 [a0 0,a0 1,a0 2,aW (nW 64 (a0 2)) (a0 1),a0 3,a0 4]=false:=by have _ := sp_219;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_223 : b7 (lz 64) (mz 64) a5 12 10 2 0xa5655a565494a14 [a0 0,oW (nW 64 (a0 3)) (a0 1),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_220;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_224 : b7 (lz 64) (mz 64) a5 12 10 2 0xa4e748d2b194a72 [a0 0,a0 1,a0 2,oW (nW 64 (a0 1)) (a0 4),nW 64 (a0 1),a0 3,a0 4]=false:=by have _ := sp_221;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_225 : b7 (lz 64) (mz 64) a5 12 10 2 0xa4e5294a9594a52 [a0 0,oW (nW 64 (a0 4)) (a0 3),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_222;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_226 : b7 (lz 64) (mz 64) a5 12 10 2 0xa529394eb394a73 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 1)) (a0 4)]=false:=by have _ := sp_223;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_227 : b7 (lz 64) (mz 64) a5 12 9 1 0x94eb39567284a74 [a0 0,a0 1,nW 64 (a0 2),nW 64 (a0 1),aW (nW 64 (a0 1)) (nW 64 (a0 2)),a0 3,a0 4]=false:=by have _ := sp_224;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_228 : b7 (lz 64) (mz 64) a5 12 10 2 0x94e73ad65584a34 [a0 0,a0 1,a0 2,aW (nW 64 (a0 3)) (a0 2),a0 3,a0 4]=false:=by have _ := sp_225;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_229 : b7 (lz 64) (mz 64) a5 12 10 2 0xa56759d67394a34 [a0 0,nW 64 (a0 3),a0 1,aW (nW 64 (a0 3)) (a0 1),a0 2,a0 4]=false:=by have _ := sp_226;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_230 : b7 (lz 64) (mz 64) a5 12 10 2 0x9d655ad25494614 [oW (nW 64 (a0 3)) (a0 0),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_227;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_231 : b7 (lz 64) (mz 64) a5 12 10 2 0x9d2b4956928ca74 [a0 0,oW (nW 64 (a0 1)) (a0 2),a0 2,nW 64 (a0 1),a0 3,a0 4]=false:=by have _ := sp_228;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_232 : b7 (lz 64) (mz 64) a5 12 9 1 0x94eb39d67384a74 [a0 0,a0 1,a0 2,aW (nW 64 (a0 1)) (nW 64 (a0 2)),a0 3,a0 4]=false:=by have _ := sp_229;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_233 : b7 (lz 64) (mz 64) a5 12 9 1 0x94eb39567284a74 [a0 0,a0 1,a0 2,nW 64 (a0 1),aW (nW 64 (a0 1)) (nW 64 (a0 2)),a0 3,a0 4]=false:=by have _ := sp_230;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_234 : a6 (lz 64) (mz 64) a5 12 11 10 3 0x9d294a56748ca54 [a0 0,oW (a0 1) (a0 3),oW (a0 1) (a0 2),a0 2,a0 3,a0 4]=false:=by have _ := sp_231;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_235 : a6 (lz 64) (mz 64) a5 12 11 10 3 0x95294a52738c654 [oW (a0 0) (a0 3),a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_232;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_236 : a6 (lz 64) (mz 64) a5 12 11 10 3 0x952b4a52938c674 [oW (a0 0) (a0 2),a0 0,oW (a0 1) (a0 2),a0 1,a0 3,a0 4]=false:=by have _ := sp_233;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_237 : a6 (lz 64) (mz 64) a5 12 11 10 3 0x952b4a52938c674 [oW (a0 0) (a0 1),a0 0,oW (a0 1) (a0 2),a0 2,a0 3,a0 4]=false:=by have _ := sp_234;decide +kernel
def sa_238 : List (ℕ × ℕ × ℕ × List W):=[(10,3,0x9d294a56748ca54,[a0 0,oW (a0 1) (a0 3),oW (a0 1) (a0 2),a0 2,a0 3,a0 4]),(10,3,0x95294a52738c654,[oW (a0 0) (a0 3),a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]),(10,3,0x952b4a52938c674,[oW (a0 0) (a0 2),a0 0,oW (a0 1) (a0 2),a0 1,a0 3,a0 4]),(10,3,0x952b4a52938c674,[oW (a0 0) (a0 1),a0 0,oW (a0 1) (a0 2),a0 2,a0 3,a0 4])]
lemma ha_238 : ∀ s∈sa_238,a6 (lz 64) (mz 64) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sa_238,A2,B1,B7] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact sp_234
 · exact sp_235
 · exact sp_236
 · exact sp_237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_238 : a6 (lz 64) (mz 64) a5 12 (11+1) 11 3 0x9d2b4a56948ca74 [a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_235;rw[c9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 11) ha_238];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_239 : b7 (lz 64) (mz 64) a5 12 10 3 0x95294ad2748c654 [oW (oW (a0 0) (a0 3)) (a0 2),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_236;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_240 : b7 (lz 64) (mz 64) a5 12 10 3 0x9d695a529394654 [oW (oW (a0 0) (a0 3)) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_237;decide +kernel
def sb_241 : List (ℕ × ℕ × ℕ × List W):=[(10,3,0x95294ad2748c654,[oW (oW (a0 0) (a0 3)) (a0 2),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,3,0x9d695a529394654,[oW (oW (a0 0) (a0 3)) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4])]
lemma hb_241 : ∀ s∈sb_241,b7 (lz 64) (mz 64) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sb_241,A2,B1,B7] at hs
 rcases hs with rfl|rfl
 · exact sp_239
 · exact sp_240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_241 : a6 (lz 64) (mz 64) a5 12 (11+1) 11 3 0x9d695ad29494654 [oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by have _ := sp_238;rw[c9,<-a8 (F:=b7 (lz 64) (mz 64) a5 12) hb_241];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_242 : b7 (lz 64) (mz 64) a5 12 10 3 0xa4a5394eb394a71 [a0 0,nW 64 (a0 4),a0 1,aW (nW 64 (a0 4)) (a0 1),a0 2,a0 3]=false:=by have _ := sp_239;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_243 : b7 (lz 64) (mz 64) a5 12 10 3 0xa4a5394eb394a71 [a0 0,a0 1,aW (nW 64 (a0 4)) (a0 1),a0 2,a0 3,a0 4]=false:=by have _ := sp_240;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_244 : b7 (lz 64) (mz 64) a5 12 10 3 0xa4e74952b294a72 [a0 0,a0 2,oW (nW 64 (a0 1)) (a0 4),nW 64 (a0 1),a0 3,a0 4]=false:=by have _ := sp_241;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sp_245 : b7 (lz 64) (mz 64) a5 12 10 3 0xa4e74952b294a72 [a0 0,a0 1,a0 2,oW (nW 64 (a0 1)) (a0 4),a0 3,a0 4]=false:=by have _ := sp_242;decide +kernel
def CHZ : List ℕ:=[1,5,7,23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chMZ : CHZ.all (λ r=>(mz 64).testBit r)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chWZ : (t9 []).all (λ w=>l8 (w&&&mz 64) CHZ)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chDZ : j7 (tz 64) CHZ=2:=by decide +kernel
theorem wbZ : ∀ k t (S:I ℕ),(S:Set ℕ)⊆C (mz 64) (WZ [] 64)->Live Z0 (mz 64) (tz 64) k t S->2≤ t:=by
 intro k t S hS hl;have hm:∀ r∈CHZ,(mz 64).testBit r=true:=λ r hr=>E3.1 chMZ r hr
 have h:=jw hl CHZ hm (by
  intro x hx
  rcases hS hx with ⟨w,hw,rfl⟩|hc
  · exact E3.1 chWZ w hw
  · rcases hc with eq|eq
    · change x=0 at eq;subst eq;exact l9 0 false CHZ (λ r _=>J0 r)
    · rw[show x=mz 64 from eq];exact l9 (mz 64) true CHZ hm)
 rw[chDZ] at h;rcases t with _|_|t
 · simp at h
 · simp at h
 · omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zOk : pOk 64 (pr cut2 64)=true:=by decide +kernel
def zb_2_0 : List (ℕ × ℕ × ℕ × List W):=[(10,1,0x9ce7294ab494672,[oW (nW 64 (a0 4)) (a0 0),a0 0,nW 64 (a0 4),a0 1,a0 2,a0 3]),(10,1,0xa56759567294a34,[a0 0,a0 1,a0 2,nW 64 (a0 1),a0 3,aW (nW 64 (a0 1)) (a0 3),a0 4]),(10,1,0x94eb39567284a74,[a0 0,a0 1,a0 2,nW 64 (a0 1),a0 3,a0 4,aW (nW 64 (a0 1)) (a0 2)]),(10,1,0xa4a5394eb394a71,[a0 0,nW 64 (a0 4),a0 1,aW (nW 64 (a0 4)) (a0 1),a0 2,a0 3]),(10,1,0x9463194a7584a70,[a0 0,nW 64 (a0 4),a0 1,a0 2,aW (nW 64 (a0 4)) (a0 2),a0 3,a0 4]),(10,1,0x9ce7294ab494672,[oW (nW 64 (a0 4)) (a0 0),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,1,0x94a529ce7584a71,[a0 0,nW 64 (a0 4),a0 1,a0 2,aW (nW 64 (a0 4)) (a0 2),a0 3]),(10,1,0xa56759d67394a34,[a0 0,a0 2,nW 64 (a0 1),a0 3,aW (nW 64 (a0 1)) (a0 3),a0 4]),(10,1,0xa4e748d2b194a72,[a0 0,a0 1,a0 2,oW (nW 64 (a0 1)) (a0 4),nW 64 (a0 1),a0 3,a0 4]),(10,1,0x94eb39d67384a74,[a0 0,a0 2,nW 64 (a0 1),a0 3,a0 4,aW (nW 64 (a0 1)) (a0 2)]),(10,1,0x9d6b5952b294674,[oW (nW 64 (a0 1)) (a0 0),a0 0,a0 2,nW 64 (a0 1),a0 3,a0 4]),(10,1,0xa4a539ce7594a31,[a0 0,nW 64 (a0 4),a0 1,a0 2,a0 3,aW (nW 64 (a0 4)) (a0 3)]),(10,1,0xa4a5394eb394a71,[a0 0,a0 1,aW (nW 64 (a0 4)) (a0 1),a0 2,a0 3,a0 4]),(10,1,0xa56759d67394a34,[a0 0,a0 1,a0 2,a0 3,aW (nW 64 (a0 1)) (a0 3),a0 4]),(10,1,0x9ca518c6b494671,[oW (nW 64 (a0 4)) (a0 0),a0 0,nW 64 (a0 4),a0 1,a0 2,a0 3,a0 4]),(10,1,0xa56759d67394a34,[a0 0,a0 1,aW (nW 64 (a0 3)) (a0 1),a0 2,a0 3,a0 4]),(10,1,0x956b59ceb294274,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 0)) (a0 1)]),(10,1,0x956b594eb194274,[a0 0,a0 1,a0 2,nW 64 (a0 1),aW (nW 64 (a0 1)) (a0 0),a0 3,a0 4]),(10,1,0xa4e74952b294a72,[a0 0,a0 1,a0 2,oW (nW 64 (a0 1)) (a0 4),a0 3,a0 4]),(10,1,0x9d6b5952b294674,[oW (nW 64 (a0 1)) (a0 0),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,1,0x956b59ceb294274,[a0 0,a0 2,nW 64 (a0 1),aW (nW 64 (a0 1)) (a0 0),a0 3,a0 4]),(10,1,0xa4e74952b294a72,[a0 0,a0 2,oW (nW 64 (a0 1)) (a0 4),nW 64 (a0 1),a0 3,a0 4]),(10,1,0xa4a539ce7594a31,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 4)) (a0 3)]),(10,1,0xa56959569294a54,[a0 0,a0 1,a0 2,oW (nW 64 (a0 1)) (a0 3),a0 3,a0 4]),(10,1,0x9d6b58d2b194674,[oW (nW 64 (a0 1)) (a0 0),a0 0,a0 1,a0 2,nW 64 (a0 1),a0 3,a0 4]),(10,1,0xa4e5294a9594a52,[a0 0,oW (nW 64 (a0 4)) (a0 3),nW 64 (a0 4),a0 1,a0 2,a0 3]),(10,1,0x952939cab394273,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 0)) (a0 4)]),(10,1,0x9ca7294a958ca72,[a0 0,oW (nW 64 (a0 4)) (a0 2),nW 64 (a0 4),a0 1,a0 2,a0 3]),(10,1,0xa56959569294a54,[a0 0,a0 2,oW (nW 64 (a0 1)) (a0 3),nW 64 (a0 1),a0 3,a0 4]),(10,1,0xa56559d65394a14,[a0 0,nW 64 (a0 3),a0 1,aW (nW 64 (a0 3)) (a0 1),a0 2,a0 3,a0 4]),(10,1,0xa56958d69194a54,[a0 0,a0 1,a0 2,oW (nW 64 (a0 1)) (a0 3),nW 64 (a0 1),a0 3,a0 4]),(10,1,0xa463294a7594a30,[a0 0,nW 64 (a0 4),a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 4)) (a0 3)]),(10,1,0xa4e7294ab494a72,[a0 0,oW (nW 64 (a0 4)) (a0 1),nW 64 (a0 4),a0 1,a0 2,a0 3]),(10,1,0x956b59ceb294274,[a0 1,a0 2,a0 3,a0 4,nW 64 (a0 0),aW (nW 64 (a0 0)) (a0 1)]),(10,1,0xa4a518c6b494a71,[a0 0,oW (nW 64 (a0 4)) (a0 1),nW 64 (a0 4),a0 1,a0 2,a0 3,a0 4]),(10,1,0xa46328cab394a70,[a0 0,nW 64 (a0 4),a0 1,aW (nW 64 (a0 4)) (a0 1),a0 2,a0 3,a0 4])]
lemma zhb_2_0 : ∀ s∈zb_2_0,b7 (lz 64) (mz 64) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[zb_2_0,A2,B1,B7] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact sp_0
 · exact sp_1
 · exact sp_2
 · exact sp_3
 · exact sp_4
 · exact sp_5
 · exact sp_6
 · exact sp_7
 · exact sp_8
 · exact sp_9
 · exact sp_10
 · exact sp_11
 · exact sp_12
 · exact sp_13
 · exact sp_14
 · exact sp_15
 · exact sp_16
 · exact sp_17
 · exact sp_18
 · exact sp_19
 · exact sp_20
 · exact sp_21
 · exact sp_22
 · exact sp_23
 · exact sp_24
 · exact sp_25
 · exact sp_26
 · exact sp_27
 · exact sp_28
 · exact sp_29
 · exact sp_30
 · exact sp_31
 · exact sp_32
 · exact sp_33
 · exact sp_34
 · exact sp_35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_2_0 : chk [] (pr cut2 64) 64 12 2 0x16e7bdbded 1=false:=by have _ := sp_243;rw[<-a9,<-a8 (F:=b7 (lz 64) (mz 64) a5 12) zhb_2_0];decide +kernel
def za_2_1 : List (ℕ × ℕ × ℕ × List W):=[(11,2,0x9d2b4a56948ca74,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4])]
lemma zha_2_1 : ∀ s∈za_2_1,a6 (lz 64) (mz 64) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[za_2_1,A2,A3,B1,B7] at hs;subst hs;exact sp_88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_2_1 : chk [] (pr cut2 64) 64 12 2 0x200 0=false:=by have _ := sp_244;rw[<-a9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 12) zha_2_1];decide +kernel
def za_2_2 : List (ℕ × ℕ × ℕ × List W):=[(11,2,0x9d695ad29494654,[oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,a0 4])]
lemma zha_2_2 : ∀ s∈za_2_2,a6 (lz 64) (mz 64) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[za_2_2,A2,A3,B1,B7] at hs;subst hs;exact sp_121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_2_2 : chk [] (pr cut2 64) 64 12 2 0x8000000 0=false:=by have _ := sp_245;rw[<-a9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 12) zha_2_2];decide +kernel
def za_2_3 : List (ℕ × ℕ × ℕ × List W):=[(11,2,0xa4e74a529594a52,[a0 0,a0 1,a0 2,oW (a0 3) (a0 4),a0 3,a0 4]),(11,2,0xa52739ce7594a33,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 3) (a0 4)])]
lemma zha_2_3 : ∀ s∈za_2_3,a6 (lz 64) (mz 64) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[za_2_3,A2,B1,B7] at hs
 rcases hs with rfl|rfl
 · exact sp_129
 · exact sp_131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_2_3 : chk [] (pr cut2 64) 64 12 2 0x20000 0=false:=by have _ := zc_2_0;rw[<-a9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 12) zha_2_3];decide +kernel
def za_2_4 : List (ℕ × ℕ × ℕ × List W):=[(11,2,0xa52939ceb394a73,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 1) (a0 4)])]
lemma zha_2_4 : ∀ s∈za_2_4,a6 (lz 64) (mz 64) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[za_2_4,A2,A3,B1,B7] at hs;subst hs;exact sp_142
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_2_4 : chk [] (pr cut2 64) 64 12 2 0x10000000 0=false:=by have _ := zc_2_1;rw[<-a9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 12) zha_2_4];decide +kernel
def za_2_5 : List (ℕ × ℕ × ℕ × List W):=[(11,2,0xa5695a569494a54,[a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4])]
lemma zha_2_5 : ∀ s∈za_2_5,a6 (lz 64) (mz 64) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[za_2_5,A2,A3,B1,B7] at hs;subst hs;exact sp_151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_2_5 : chk [] (pr cut2 64) 64 12 2 0x10 0=false:=by have _ := zc_2_2;rw[<-a9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 12) zha_2_5];decide +kernel
def za_2_6 : List (ℕ × ℕ × ℕ × List W):=[(11,2,0x9d294ad6758ca54,[a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4])]
lemma zha_2_6 : ∀ s∈za_2_6,a6 (lz 64) (mz 64) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[za_2_6,A2,A3,B1,B7] at hs;subst hs;exact sp_160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_2_6 : chk [] (pr cut2 64) 64 12 2 0x800000000 0=false:=by have _ := zc_2_3;rw[<-a9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 12) zha_2_6];decide +kernel
def za_2_7 : List (ℕ × ℕ × ℕ × List W):=[(11,2,0x952b4ad2948c674,[oW (a0 0) (a0 2),a0 0,a0 1,a0 2,a0 3,a0 4])]
lemma zha_2_7 : ∀ s∈za_2_7,a6 (lz 64) (mz 64) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[za_2_7,A2,A3,B1,B7] at hs;subst hs;exact sp_168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_2_7 : chk [] (pr cut2 64) 64 12 2 0x100000000 0=false:=by have _ := zc_2_4;rw[<-a9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 12) zha_2_7];decide +kernel
def za_2_8 : List (ℕ × ℕ × ℕ × List W):=[(11,2,0x9ce73a52958ca72,[a0 0,a0 1,oW (a0 2) (a0 4),a0 2,a0 3,a0 4])]
lemma zha_2_8 : ∀ s∈za_2_8,a6 (lz 64) (mz 64) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[za_2_8,A2,A3,B1,B7] at hs;subst hs;exact sp_173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_2_8 : chk [] (pr cut2 64) 64 12 2 0x400000 0=false:=by have _ := zc_2_5;rw[<-a9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 12) zha_2_8];decide +kernel
def za_2_9 : List (ℕ × ℕ × ℕ × List W):=[(11,2,0x9d6b5a52b394674,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4])]
lemma zha_2_9 : ∀ s∈za_2_9,a6 (lz 64) (mz 64) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[za_2_9,A2,A3,B1,B7] at hs;subst hs;exact sp_176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_2_9 : chk [] (pr cut2 64) 64 12 2 0x2 0=false:=by have _ := zc_2_6;rw[<-a9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 12) zha_2_9];decide +kernel
def za_2_10 : List (ℕ × ℕ × ℕ × List W):=[(11,2,0x952939ceb394273,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 0) (a0 4)])]
lemma zha_2_10 : ∀ s∈za_2_10,a6 (lz 64) (mz 64) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[za_2_10,A2,A3,B1,B7] at hs;subst hs;exact sp_178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_2_10 : chk [] (pr cut2 64) 64 12 2 0x4000 0=false:=by have _ := zc_2_7;rw[<-a9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 12) zha_2_10];decide +kernel
def zm_2 : List (ℕ × ℕ):=[(0x16e7bdbded,1),(0x200,0),(0x8000000,0),(0x20000,0),(0x10000000,0),(0x10,0),(0x800000000,0),(0x100000000,0),(0x400000,0),(0x2,0),(0x4000,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zf_2 : mFull zm_2=true:=by decide +kernel
lemma za_2 : ∀ p∈zm_2,chk [] (pr cut2 64) 64 12 2 p.1 p.2=false:=by
 intro p hp;simp only[zm_2,A2,A3,B1,B7] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact zc_2_0
 · exact zc_2_1
 · exact zc_2_2
 · exact zc_2_3
 · exact zc_2_4
 · exact zc_2_5
 · exact zc_2_6
 · exact zc_2_7
 · exact zc_2_8
 · exact zc_2_9
 · exact zc_2_10
def zb_3_0 : List (ℕ × ℕ × ℕ × List W):=[(10,2,0xa4a5394eb394a71,[a0 0,nW 64 (a0 4),a0 1,aW (nW 64 (a0 4)) (a0 1),a0 2,a0 3]),(10,2,0x9ce7294ab494672,[oW (nW 64 (a0 4)) (a0 0),a0 0,nW 64 (a0 4),a0 1,a0 2,a0 3]),(10,2,0xa4e74952b294a72,[a0 0,a0 1,a0 2,oW (nW 64 (a0 1)) (a0 4),a0 3,a0 4]),(10,2,0x952939cab394273,[a0 1,a0 2,a0 3,a0 4,nW 64 (a0 0),aW (nW 64 (a0 0)) (a0 4)]),(10,2,0xa4a5394eb394a71,[a0 0,a0 1,aW (nW 64 (a0 4)) (a0 1),a0 2,a0 3,a0 4]),(9,1,0x94eb39d67384a74,[a0 0,nW 64 (a0 2),nW 64 (a0 1),aW (nW 64 (a0 1)) (nW 64 (a0 2)),a0 3,a0 4]),(9,1,0x95675ace7394234,[nW 64 (a0 3),a0 1,a0 2,a0 4,nW 64 (a0 0),aW (nW 64 (a0 0)) (nW 64 (a0 3))]),(10,2,0xa4e74952b294a72,[a0 0,a0 2,oW (nW 64 (a0 1)) (a0 4),nW 64 (a0 1),a0 3,a0 4]),(10,2,0x952939cab394273,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 0)) (a0 4)]),(10,2,0x9ce7294ab494672,[oW (nW 64 (a0 4)) (a0 0),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,0x956b59ceb294274,[a0 1,a0 2,a0 3,a0 4,nW 64 (a0 0),aW (nW 64 (a0 0)) (a0 1)]),(9,1,0x94eb39d67384a74,[a0 0,a0 2,nW 64 (a0 1),aW (nW 64 (a0 1)) (nW 64 (a0 2)),a0 3,a0 4]),(10,2,0xa56759d67394a34,[a0 0,a0 1,a0 2,a0 3,aW (nW 64 (a0 1)) (a0 3),a0 4]),(10,2,0xa4a539ce7594a31,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 4)) (a0 3)]),(10,2,0x956b59ceb294274,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 0)) (a0 1)]),(9,1,0x95675ace7394234,[a0 1,a0 2,a0 3,a0 4,nW 64 (a0 0),aW (nW 64 (a0 0)) (nW 64 (a0 3))]),(10,2,0x9ca7294a958ca72,[a0 0,oW (nW 64 (a0 4)) (a0 2),nW 64 (a0 4),a0 1,a0 2,a0 3]),(10,2,0xa4a539ce7594a31,[a0 0,nW 64 (a0 4),a0 1,a0 2,a0 3,aW (nW 64 (a0 4)) (a0 3)]),(10,2,0xa56759d67394a34,[a0 0,a0 1,aW (nW 64 (a0 3)) (a0 1),a0 2,a0 3,a0 4]),(10,2,0x9d6b5952b294674,[oW (nW 64 (a0 1)) (a0 0),a0 0,a0 2,nW 64 (a0 1),a0 3,a0 4]),(10,2,0xa52539ce7594a33,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 3)) (a0 4)]),(10,2,0x94a929ce7584a73,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 2)) (a0 4)]),(10,2,0xa56959569294a54,[a0 0,a0 2,oW (nW 64 (a0 1)) (a0 3),nW 64 (a0 1),a0 3,a0 4]),(10,2,0x9d6b5952b294674,[oW (nW 64 (a0 1)) (a0 0),a0 0,a0 1,a0 2,a0 3,a0 4]),(9,1,0x94eb39d67384a74,[a0 0,a0 1,nW 64 (a0 2),aW (nW 64 (a0 1)) (nW 64 (a0 2)),a0 3,a0 4]),(10,2,0x95675ace7394234,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 0)) (a0 3)]),(10,2,0xa4e5294a9594a52,[a0 0,oW (nW 64 (a0 4)) (a0 3),nW 64 (a0 4),a0 1,a0 2,a0 3]),(10,2,0x94a529ce7584a71,[a0 0,nW 64 (a0 4),a0 1,a0 2,aW (nW 64 (a0 4)) (a0 2),a0 3]),(10,2,0xa4e7294ab494a72,[a0 0,oW (nW 64 (a0 4)) (a0 1),nW 64 (a0 4),a0 1,a0 2,a0 3]),(10,2,0x9ca7294a958ca72,[a0 0,oW (nW 64 (a0 4)) (a0 2),a0 1,a0 2,a0 3,a0 4]),(10,2,0xa529394eb394a73,[a0 0,a0 2,nW 64 (a0 1),a0 3,a0 4,aW (nW 64 (a0 1)) (a0 4)]),(10,2,0x94a929ce7584a73,[a0 0,a0 1,nW 64 (a0 2),a0 3,a0 4,aW (nW 64 (a0 2)) (a0 4)]),(10,2,0xa56759d67394a34,[a0 0,a0 2,nW 64 (a0 1),a0 3,aW (nW 64 (a0 1)) (a0 3),a0 4]),(10,2,0x94eb39d67384a74,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 1)) (a0 2)]),(10,2,0xa56959569294a54,[a0 0,a0 1,a0 2,oW (nW 64 (a0 1)) (a0 3),a0 3,a0 4]),(10,2,0xa4e54a525594a12,[a0 0,oW (nW 64 (a0 3)) (a0 4),a0 1,a0 2,a0 3,a0 4]),(10,2,0x94eb39d67384a74,[a0 0,a0 2,nW 64 (a0 1),a0 3,a0 4,aW (nW 64 (a0 1)) (a0 2)]),(9,1,0xa4e728cab294a72,[oW (nW 64 (a0 1)) (nW 64 (a0 4)),a0 0,nW 64 (a0 4),a0 1,a0 2,a0 3]),(10,2,0x94a529ce7584a71,[a0 0,a0 1,a0 2,aW (nW 64 (a0 4)) (a0 2),a0 3,a0 4]),(9,1,0xa4a339ce7594a31,[a0 0,nW 64 (a0 4),aW (nW 64 (a0 3)) (nW 64 (a0 4)),a0 1,a0 2,a0 3]),(10,2,0x94e73ad65584a34,[a0 0,a0 1,a0 2,a0 3,aW (nW 64 (a0 2)) (a0 3),a0 4]),(10,2,0x956b59ceb294274,[a0 0,a0 1,a0 2,aW (nW 64 (a0 1)) (a0 0),a0 3,a0 4]),(10,2,0x94eb39567284a74,[a0 0,a0 1,a0 2,nW 64 (a0 1),a0 3,a0 4,aW (nW 64 (a0 1)) (a0 2)]),(10,2,0x94eb39d67384a74,[a0 0,a0 1,a0 2,aW (nW 64 (a0 2)) (a0 1),a0 3,a0 4]),(10,2,0xa5655a565494a14,[a0 0,oW (nW 64 (a0 3)) (a0 1),a0 1,a0 2,a0 3,a0 4]),(10,2,0xa4e748d2b194a72,[a0 0,a0 1,a0 2,oW (nW 64 (a0 1)) (a0 4),nW 64 (a0 1),a0 3,a0 4]),(10,2,0xa4e5294a9594a52,[a0 0,oW (nW 64 (a0 4)) (a0 3),a0 1,a0 2,a0 3,a0 4]),(10,2,0xa529394eb394a73,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 64 (a0 1)) (a0 4)]),(9,1,0x94eb39567284a74,[a0 0,a0 1,nW 64 (a0 2),nW 64 (a0 1),aW (nW 64 (a0 1)) (nW 64 (a0 2)),a0 3,a0 4]),(10,2,0x94e73ad65584a34,[a0 0,a0 1,a0 2,aW (nW 64 (a0 3)) (a0 2),a0 3,a0 4]),(10,2,0xa56759d67394a34,[a0 0,nW 64 (a0 3),a0 1,aW (nW 64 (a0 3)) (a0 1),a0 2,a0 4]),(10,2,0x9d655ad25494614,[oW (nW 64 (a0 3)) (a0 0),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,0x9d2b4956928ca74,[a0 0,oW (nW 64 (a0 1)) (a0 2),a0 2,nW 64 (a0 1),a0 3,a0 4]),(9,1,0x94eb39d67384a74,[a0 0,a0 1,a0 2,aW (nW 64 (a0 1)) (nW 64 (a0 2)),a0 3,a0 4]),(9,1,0x94eb39567284a74,[a0 0,a0 1,a0 2,nW 64 (a0 1),aW (nW 64 (a0 1)) (nW 64 (a0 2)),a0 3,a0 4])]
lemma zhb_3_0 : ∀ s∈zb_3_0,b7 (lz 64) (mz 64) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[zb_3_0,A2,B1,B7] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact sp_179
 · exact sp_180
 · exact sp_181
 · exact sp_182
 · exact sp_183
 · exact sp_184
 · exact sp_185
 · exact sp_186
 · exact sp_187
 · exact sp_188
 · exact sp_189
 · exact sp_190
 · exact sp_191
 · exact sp_192
 · exact sp_193
 · exact sp_194
 · exact sp_195
 · exact sp_196
 · exact sp_197
 · exact sp_198
 · exact sp_199
 · exact sp_200
 · exact sp_201
 · exact sp_202
 · exact sp_203
 · exact sp_204
 · exact sp_205
 · exact sp_206
 · exact sp_207
 · exact sp_208
 · exact sp_209
 · exact sp_210
 · exact sp_211
 · exact sp_212
 · exact sp_213
 · exact sp_214
 · exact sp_215
 · exact sp_216
 · exact sp_217
 · exact sp_218
 · exact sp_219
 · exact sp_220
 · exact sp_221
 · exact sp_222
 · exact sp_223
 · exact sp_224
 · exact sp_225
 · exact sp_226
 · exact sp_227
 · exact sp_228
 · exact sp_229
 · exact sp_230
 · exact sp_231
 · exact sp_232
 · exact sp_233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_3_0 : chk [] (pr cut2 64) 64 12 3 0x16e7bdbded 1=false:=by have _ := zc_2_8;rw[<-a9,<-a8 (F:=b7 (lz 64) (mz 64) a5 12) zhb_3_0];decide +kernel
def za_3_1 : List (ℕ × ℕ × ℕ × List W):=[(11,3,0x9d2b4a56948ca74,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4])]
lemma zha_3_1 : ∀ s∈za_3_1,a6 (lz 64) (mz 64) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[za_3_1,A2,A3,B1,B7] at hs;subst hs;exact sp_238
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_3_1 : chk [] (pr cut2 64) 64 12 3 0x200 0=false:=by have _ := zc_2_9;rw[<-a9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 12) zha_3_1];decide +kernel
def za_3_2 : List (ℕ × ℕ × ℕ × List W):=[(11,3,0x9d695ad29494654,[oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,a0 4])]
lemma zha_3_2 : ∀ s∈za_3_2,a6 (lz 64) (mz 64) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[za_3_2,A2,A3,B1,B7] at hs;subst hs;exact sp_241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_3_2 : chk [] (pr cut2 64) 64 12 3 0x8000000 0=false:=by have _ := zc_2_10;rw[<-a9,<-a8 (F:=a6 (lz 64) (mz 64) a5 12 12) zha_3_2];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_3_3 : chk [] (pr cut2 64) 64 12 3 0x400000 0=false:=by have _ := zc_3_0;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_3_4 : chk [] (pr cut2 64) 64 12 3 0x100000000 0=false:=by have _ := zc_3_1;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_3_5 : chk [] (pr cut2 64) 64 12 3 0x10000000 0=false:=by have _ := zc_3_2;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_3_6 : chk [] (pr cut2 64) 64 12 3 0x20000 0=false:=by have _ := zc_3_3;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_3_7 : chk [] (pr cut2 64) 64 12 3 0x800000000 0=false:=by have _ := zc_3_4;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_3_8 : chk [] (pr cut2 64) 64 12 3 0x10 0=false:=by have _ := zc_3_5;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_3_9 : chk [] (pr cut2 64) 64 12 3 0x4002 0=false:=by have _ := zc_3_6;decide +kernel
def zm_3 : List (ℕ × ℕ):=[(0x16e7bdbded,1),(0x200,0),(0x8000000,0),(0x400000,0),(0x100000000,0),(0x10000000,0),(0x20000,0),(0x800000000,0),(0x10,0),(0x4002,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zf_3 : mFull zm_3=true:=by decide +kernel
lemma za_3 : ∀ p∈zm_3,chk [] (pr cut2 64) 64 12 3 p.1 p.2=false:=by
 intro p hp;simp only[zm_3,A2,A3,B1,B7] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact zc_3_0
 · exact zc_3_1
 · exact zc_3_2
 · exact zc_3_3
 · exact zc_3_4
 · exact zc_3_5
 · exact zc_3_6
 · exact zc_3_7
 · exact zc_3_8
 · exact zc_3_9
def zb_4_0 : List (ℕ × ℕ × ℕ × List W):=[(10,3,0xa4a5394eb394a71,[a0 0,nW 64 (a0 4),a0 1,aW (nW 64 (a0 4)) (a0 1),a0 2,a0 3]),(10,3,0xa4a5394eb394a71,[a0 0,a0 1,aW (nW 64 (a0 4)) (a0 1),a0 2,a0 3,a0 4]),(10,3,0xa4e74952b294a72,[a0 0,a0 2,oW (nW 64 (a0 1)) (a0 4),nW 64 (a0 1),a0 3,a0 4]),(10,3,0xa4e74952b294a72,[a0 0,a0 1,a0 2,oW (nW 64 (a0 1)) (a0 4),a0 3,a0 4])]
lemma zhb_4_0 : ∀ s∈zb_4_0,b7 (lz 64) (mz 64) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[zb_4_0,A2,B1,B7] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact sp_242
 · exact sp_243
 · exact sp_244
 · exact sp_245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_4_0 : chk [] (pr cut2 64) 64 12 4 0x16e7bdbded 1=false:=by have _ := zc_3_7;rw[<-a9,<-a8 (F:=b7 (lz 64) (mz 64) a5 12) zhb_4_0];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_4_1 : chk [] (pr cut2 64) 64 12 4 0x918424212 0=false:=by have _ := zc_3_8;decide +kernel
def zm_4 : List (ℕ × ℕ):=[(0x16e7bdbded,1),(0x918424212,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zf_4 : mFull zm_4=true:=by decide +kernel
lemma za_4 : ∀ p∈zm_4,chk [] (pr cut2 64) 64 12 4 p.1 p.2=false:=by
 intro p hp;simp only[zm_4,A2,A3,B1,B7] at hp
 rcases hp with rfl|rfl
 · exact zc_4_0
 · exact zc_4_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_5_0 : chk [] (pr cut2 64) 64 12 5 0x1fffffffff 1=false:=by have _ := zc_3_9;decide +kernel
def zm_5 : List (ℕ × ℕ):=[(0x1fffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zf_5 : mFull zm_5=true:=by decide +kernel
lemma za_5 : ∀ p∈zm_5,chk [] (pr cut2 64) 64 12 5 p.1 p.2=false:=by intro p hp;simp only[zm_5,A2,A3,B1,B7] at hp;subst hp;exact zc_5_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_6_0 : chk [] (pr cut2 64) 64 12 6 0x1fffffffff 1=false:=by have _ := zc_4_0;decide +kernel
def zm_6 : List (ℕ × ℕ):=[(0x1fffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zf_6 : mFull zm_6=true:=by decide +kernel
lemma za_6 : ∀ p∈zm_6,chk [] (pr cut2 64) 64 12 6 p.1 p.2=false:=by intro p hp;simp only[zm_6,A2,A3,B1,B7] at hp;subst hp;exact zc_6_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_7_0 : chk [] (pr cut2 64) 64 12 7 0x1fffffffff 1=false:=by have _ := zc_4_1;decide +kernel
def zm_7 : List (ℕ × ℕ):=[(0x1fffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zf_7 : mFull zm_7=true:=by decide +kernel
lemma za_7 : ∀ p∈zm_7,chk [] (pr cut2 64) 64 12 7 p.1 p.2=false:=by intro p hp;simp only[zm_7,A2,A3,B1,B7] at hp;subst hp;exact zc_7_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_8_0 : chk [] (pr cut2 64) 64 12 8 0x1fffffffff 1=false:=by have _ := zc_5_0;decide +kernel
def zm_8 : List (ℕ × ℕ):=[(0x1fffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zf_8 : mFull zm_8=true:=by decide +kernel
lemma za_8 : ∀ p∈zm_8,chk [] (pr cut2 64) 64 12 8 p.1 p.2=false:=by intro p hp;simp only[zm_8,A2,A3,B1,B7] at hp;subst hp;exact zc_8_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_9_0 : chk [] (pr cut2 64) 64 12 9 0x1fffffffff 1=false:=by have _ := zc_6_0;decide +kernel
def zm_9 : List (ℕ × ℕ):=[(0x1fffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zf_9 : mFull zm_9=true:=by decide +kernel
lemma za_9 : ∀ p∈zm_9,chk [] (pr cut2 64) 64 12 9 p.1 p.2=false:=by intro p hp;simp only[zm_9,A2,A3,B1,B7] at hp;subst hp;exact zc_9_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_10_0 : chk [] (pr cut2 64) 64 12 10 0x1fffffffff 1=false:=by have _ := zc_7_0;decide +kernel
def zm_10 : List (ℕ × ℕ):=[(0x1fffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zf_10 : mFull zm_10=true:=by decide +kernel
lemma za_10 : ∀ p∈zm_10,chk [] (pr cut2 64) 64 12 10 p.1 p.2=false:=by intro p hp;simp only[zm_10,A2,A3,B1,B7] at hp;subst hp;exact zc_10_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_11_0 : chk [] (pr cut2 64) 64 12 11 0x1fffffffff 1=false:=by have _ := zc_8_0;decide +kernel
def zm_11 : List (ℕ × ℕ):=[(0x1fffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zf_11 : mFull zm_11=true:=by decide +kernel
lemma za_11 : ∀ p∈zm_11,chk [] (pr cut2 64) 64 12 11 p.1 p.2=false:=by intro p hp;simp only[zm_11,A2,A3,B1,B7] at hp;subst hp;exact zc_11_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_12_0 : chk [] (pr cut2 64) 64 12 12 0x1fffffffff 1=false:=by have _ := zc_9_0;decide +kernel
def zm_12 : List (ℕ × ℕ):=[(0x1fffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zf_12 : mFull zm_12=true:=by decide +kernel
lemma za_12 : ∀ p∈zm_12,chk [] (pr cut2 64) 64 12 12 p.1 p.2=false:=by intro p hp;simp only[zm_12,A2,A3,B1,B7] at hp;subst hp;exact zc_12_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zc_13_0 : chk [] (pr cut2 64) 64 12 13 0x1fffffffff 1=false:=by have _ := zc_10_0;decide +kernel
def zm_13 : List (ℕ × ℕ):=[(0x1fffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zf_13 : mFull zm_13=true:=by decide +kernel
lemma za_13 : ∀ p∈zm_13,chk [] (pr cut2 64) 64 12 13 p.1 p.2=false:=by intro p hp;simp only[zm_13,A2,A3,B1,B7] at hp;subst hp;exact zc_13_0
lemma zAll : ∀ t≤ 13,2≤ t->(∃ e∈(pr cut2 64),13≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk [] (pr cut2 64) 64 12 t p.1 p.2=false:=by
 intro t ht h2
 interval_cases t
 · exact A4 ⟨zm_2,zf_2,za_2⟩
 · exact A4 ⟨zm_3,zf_3,za_3⟩
 · exact A4 ⟨zm_4,zf_4,za_4⟩
 · exact A4 ⟨zm_5,zf_5,za_5⟩
 · exact A4 ⟨zm_6,zf_6,za_6⟩
 · exact A4 ⟨zm_7,zf_7,za_7⟩
 · exact A4 ⟨zm_8,zf_8,za_8⟩
 · exact A4 ⟨zm_9,zf_9,za_9⟩
 · exact A4 ⟨zm_10,zf_10,za_10⟩
 · exact A4 ⟨zm_11,zf_11,za_11⟩
 · exact A4 ⟨zm_12,zf_12,za_12⟩
 · exact A4 ⟨zm_13,zf_13,za_13⟩
theorem dxB : ImpB [] 13 64 13:=aa7_Z zOk (by decide) (λ e he=>(bounds2 e (F2 he)).toB) wbZ zAll
def cut3:=(64,13)::cut2
lemma bounds3B : ∀ e∈cut3,ImpB [] 13 e.1 e.2:=by
 intro e he;rcases A2.1 he with rfl|he'
 · exact dxB
 · exact (bounds2 e he').toB
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootOk : pOk 0 (pr cut3 0)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rc_2 : chk [] (pr cut3 0) 0 13 2 0x1fffffffff 1=false:=by decide +kernel
def gm_2 : List (ℕ × ℕ):=[(0x1fffffffff,1)]
lemma ra_2 : ∀ p∈gm_2,chk [] (pr cut3 0) 0 13 2 p.1 p.2=false:=by intro p hp;simp only[gm_2,A2,A3,B1,B7] at hp;subst hp;exact rc_2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rc_3 : chk [] (pr cut3 0) 0 13 3 0x1fffffffff 1=false:=by decide +kernel
def gm_3 : List (ℕ × ℕ):=[(0x1fffffffff,1)]
lemma ra_3 : ∀ p∈gm_3,chk [] (pr cut3 0) 0 13 3 p.1 p.2=false:=by intro p hp;simp only[gm_3,A2,A3,B1,B7] at hp;subst hp;exact rc_3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rc_4 : chk [] (pr cut3 0) 0 13 4 0x1fffffffff 1=false:=by decide +kernel
def gm_4 : List (ℕ × ℕ):=[(0x1fffffffff,1)]
lemma ra_4 : ∀ p∈gm_4,chk [] (pr cut3 0) 0 13 4 p.1 p.2=false:=by intro p hp;simp only[gm_4,A2,A3,B1,B7] at hp;subst hp;exact rc_4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rc_5 : chk [] (pr cut3 0) 0 13 5 0x1fffffffff 1=false:=by decide +kernel
def gm_5 : List (ℕ × ℕ):=[(0x1fffffffff,1)]
lemma ra_5 : ∀ p∈gm_5,chk [] (pr cut3 0) 0 13 5 p.1 p.2=false:=by intro p hp;simp only[gm_5,A2,A3,B1,B7] at hp;subst hp;exact rc_5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rc_6 : chk [] (pr cut3 0) 0 13 6 0x1fffffffff 1=false:=by decide +kernel
def gm_6 : List (ℕ × ℕ):=[(0x1fffffffff,1)]
lemma ra_6 : ∀ p∈gm_6,chk [] (pr cut3 0) 0 13 6 p.1 p.2=false:=by intro p hp;simp only[gm_6,A2,A3,B1,B7] at hp;subst hp;exact rc_6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rc_7 : chk [] (pr cut3 0) 0 13 7 0x1fffffffff 1=false:=by decide +kernel
def gm_7 : List (ℕ × ℕ):=[(0x1fffffffff,1)]
lemma ra_7 : ∀ p∈gm_7,chk [] (pr cut3 0) 0 13 7 p.1 p.2=false:=by intro p hp;simp only[gm_7,A2,A3,B1,B7] at hp;subst hp;exact rc_7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rc_8 : chk [] (pr cut3 0) 0 13 8 0x1fffffffff 1=false:=by decide +kernel
def gm_8 : List (ℕ × ℕ):=[(0x1fffffffff,1)]
lemma ra_8 : ∀ p∈gm_8,chk [] (pr cut3 0) 0 13 8 p.1 p.2=false:=by intro p hp;simp only[gm_8,A2,A3,B1,B7] at hp;subst hp;exact rc_8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rc_9 : chk [] (pr cut3 0) 0 13 9 0x1fffffffff 1=false:=by decide +kernel
def gm_9 : List (ℕ × ℕ):=[(0x1fffffffff,1)]
lemma ra_9 : ∀ p∈gm_9,chk [] (pr cut3 0) 0 13 9 p.1 p.2=false:=by intro p hp;simp only[gm_9,A2,A3,B1,B7] at hp;subst hp;exact rc_9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rc_10 : chk [] (pr cut3 0) 0 13 10 0x1fffffffff 1=false:=by decide +kernel
def gm_10 : List (ℕ × ℕ):=[(0x1fffffffff,1)]
lemma ra_10 : ∀ p∈gm_10,chk [] (pr cut3 0) 0 13 10 p.1 p.2=false:=by intro p hp;simp only[gm_10,A2,A3,B1,B7] at hp;subst hp;exact rc_10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rc_11 : chk [] (pr cut3 0) 0 13 11 0x1fffffffff 1=false:=by decide +kernel
def gm_11 : List (ℕ × ℕ):=[(0x1fffffffff,1)]
lemma ra_11 : ∀ p∈gm_11,chk [] (pr cut3 0) 0 13 11 p.1 p.2=false:=by intro p hp;simp only[gm_11,A2,A3,B1,B7] at hp;subst hp;exact rc_11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rc_12 : chk [] (pr cut3 0) 0 13 12 0x1fffffffff 1=false:=by decide +kernel
def gm_12 : List (ℕ × ℕ):=[(0x1fffffffff,1)]
lemma ra_12 : ∀ p∈gm_12,chk [] (pr cut3 0) 0 13 12 p.1 p.2=false:=by intro p hp;simp only[gm_12,A2,A3,B1,B7] at hp;subst hp;exact rc_12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rc_13 : chk [] (pr cut3 0) 0 13 13 0x1fffffffff 1=false:=by decide +kernel
def gm_13 : List (ℕ × ℕ):=[(0x1fffffffff,1)]
lemma ra_13 : ∀ p∈gm_13,chk [] (pr cut3 0) 0 13 13 p.1 p.2=false:=by intro p hp;simp only[gm_13,A2,A3,B1,B7] at hp;subst hp;exact rc_13
lemma rootAll : ∀ t≤ 13,2≤ t->(∃ e∈(pr cut3 0),14≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk [] (pr cut3 0) 0 13 t p.1 p.2=false:=by
 intro t ht h2
 interval_cases t
 · exact A4 ⟨gm_2,ffull,ra_2⟩
 · exact A4 ⟨gm_3,ffull,ra_3⟩
 · exact A4 ⟨gm_4,ffull,ra_4⟩
 · exact A4 ⟨gm_5,ffull,ra_5⟩
 · exact A4 ⟨gm_6,ffull,ra_6⟩
 · exact A4 ⟨gm_7,ffull,ra_7⟩
 · exact A4 ⟨gm_8,ffull,ra_8⟩
 · exact A4 ⟨gm_9,ffull,ra_9⟩
 · exact A4 ⟨gm_10,ffull,ra_10⟩
 · exact A4 ⟨gm_11,ffull,ra_11⟩
 · exact A4 ⟨gm_12,ffull,ra_12⟩
 · exact A4 ⟨gm_13,ffull,ra_13⟩
def CH : List ℕ:=[0,4,6,22]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chM : CH.all (λ r=>(mz 0).testBit r)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chW : (t9 []).all (λ w=>l8 (w&&&mz 0) CH)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chD : j7 (tz 0) CH=2:=by decide +kernel
theorem wb : ∀ k t (S:I ℕ),(S:Set ℕ)⊆C (mz 0) (WZ [] 0)->Live Z0 (mz 0) (tz 0) k t S->2≤ t:=by
 intro k t S hS hl;have hm:∀ r∈CH,(mz 0).testBit r=true:=λ r hr=>E3.1 chM r hr
 have h:=jw hl CH hm (by
  intro x hx
  rcases hS hx with ⟨w,hw,rfl⟩|hc
  · exact E3.1 chW w hw
  · rcases hc with eq|eq
    · change x=0 at eq;subst eq;exact l9 0 false CH (λ r _=>J0 r)
    · rw[show x=mz 0 from eq];exact l9 (mz 0) true CH hm)
 rw[chD] at h;rcases t with _|_|t
 · simp at h
 · simp at h
 · omega
theorem iroot : ∀ q< 14,¬ SolB (mz 0) (tz 0) q 13 (C (mz 0) (WZ [] 0)) :=
 aa7 rootOk (by decide) (λ e he=>bounds3B e (F2 he)) wb rootAll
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
lemma ah {S:Set ℕ}{w:Y ℕ}(e:∀ x∈w,x∈S)(d:0∈S)(i:ℕ):w.getD i 0∈S:=by
 rw[List.getD_eq_getElem?_getD]
 by_cases h:i< w.length
 · rw[List.getElem?_eq_getElem h];exact e _ (List.getElem_mem h)
 · rw[List.getElem?_eq_none (by omega)];exact d
lemma zt {w:Y ℕ}(d:∀ x∈w,x&&&m=x)(g:Gate):gv m w g&&&m=gv m w g:=by
 have rd:∀ i,w.getD i 0&&&m=w.getD i 0:=λ i=>ah (S:={x|x&&&m=x}) d (by simp) i;unfold gv
 split
 · simp
 · exact rd _
 · rw[F6,rd]
 · simp
 · exact rd _
 · rw[Nat.and_or_distrib_right,rd,rd]
 · simp
 · rw[x5 (H9 m),rd]
 · simp
lemma ym {d:Y Gate}:∀ {w:Y ℕ},(∀ x∈w,x&&&m=x)->∀ x∈ex m d w,x&&&m=x:=by
 induction d with
 | nil=>intro w hw;exact hw
 | cons g d ih =>
  intro w hw;refine ih (w:=w++[gv m w g]) λ x hx=>?_;simp only[C7,A3] at hx
  rcases hx with hx|rfl
  · exact hw x hx
  · exact zt m hw g
lemma jn (w:Y ℕ)(b i:ℕ):(w.map (λ x=>x.testBit b)).getD i false=(w.getD i 0).testBit b:=by
 rw[List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
 cases w[i]?<;>simp
lemma zr {b:ℕ}(hb:m.testBit b=true)(w:Y ℕ)(g:Gate)(hg:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) : (gv m w g).testBit b=g.op.eval (g.inputs.map λ i=>(w.map (λ x=>x.testBit b)).getD i false):=by
 have e1:∀ l,GateOp.and.eval l=l.all id:=λ_=>rfl;have e2:∀ l,GateOp.or.eval l=l.any id:=λ_=>rfl;have e3:∀ l,GateOp.not.eval l=!(l.headD false):=λ_=>rfl;obtain⟨o,l⟩:=g;obtain⟨e,d⟩:=hg;simp only[jn];simp only[E2,Set.mem_singleton_iff] at e;simp only at d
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
lemma yl {b:ℕ}(hb:m.testBit b=true)(d:Y Gate):∀ (w:Y ℕ), (∀ g∈d,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> (ex m d w).map (λ x=>x.testBit b) = d.foldl (λ w g=>w++[g.op.eval (g.inputs.map λ i=>w.getD i false)]) (w.map (λ x=>x.testBit b)):=by
 induction d with
 | nil=>intro w _;rfl
 | cons g d ih =>intro w hg;rw[List.foldl_cons,<-zr m hb w g (hg g H3)];have:=ih (w++[gv m w g]) (λ x hx=>hg x (D8 _ hx));rw[J7] at this;exact this
def isN : GateOp->Bool
 | .not=>true
 | _=>false
def nN (gs:List Gate):ℕ:=(gs.filter λ g=>isN g.op).length
lemma ad6 (D:Circuit):nN D.gates=PEqualNP.NotBracket.notCount D:=by unfold nN PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma ex_solB {T:ℕ}(f:Y Gate):∀ (w:Y ℕ) (S:Set ℕ) (u:ℕ),(∀ x∈w,x∈S)->0∈S->m∈S -> (∀ g∈f,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> nN f≤ u -> (∃ i,(ex m f w).getD i 0=T)->SolB m T f.length u S:=by
 induction f with
 | nil =>rintro w S u hw h0 _ _ _ ⟨i,rfl⟩;exact .done (ah hw h0 i)
 | cons g f ih =>
  intro w S u hw h0 hm hg hu hT;have n:=λ x hx=>hg x (D8 _ hx);have rd:=λ i=>ah hw h0 i
  have k:nN f≤ u :=le_trans (((List.sublist_cons_self g f).filter (λ g=>isN g.op)).length_le) hu
  have e:gv m w g∈S->SolB m T (g :: f).length u S:=λ h =>
   (ih (w++[gv m w g]) S u (λ x hx=>by
    simp only[C7,A3] at hx
    rcases hx with hx|rfl
    · exact hw x hx
    · exact h) h0 hm n k hT).mono (by simp) le_rfl J5
  have go:∀ u',nN f≤ u' ->
    SolB m T f.length u' (insert (gv m w g) S):=λ u' hu2=>ih (w++[gv m w g]) _ u' (λ x hx=>by
    simp only[C7,A3] at hx
    rcases hx with hx|rfl
    · exact A4 (hw x hx)
    · exact A5 rfl) (A4 h0) (A4 hm) n hu2 hT
  obtain⟨z,h1⟩:=hg g H3;obtain⟨o,l⟩:=g;simp only[E2,Set.mem_singleton_iff] at z
  rcases z with rfl|rfl|rfl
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
     have h2:nN f+1≤ u:=by simpa[nN,D4,isN] using hu
     obtain⟨v,rfl⟩:∃ v,u=v+1:=⟨u - 1,by omega⟩;exact .un (rd i) (go v (by omega))
end circuit
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad5 : mz 0< 2 ^ (2*NN):=by decide +kernel
def xa (r:ℕ):Fin 6->Bool:=λ i=>r.testBit i.val
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wz : (List.range (2*NN)).all (λ k=>!(mz 0).testBit k || (List.range 64).any λ r => (rawP.map (λ x=>x.testBit k) == List.ofFn (xa r)) && (TG.testBit k == Nat.testBit 18125001433328709839 (PEqualNP.MetaComplexity.tableIndex (xa r))))=true:=by decide +kernel
theorem aa2 (gates:Y Gate)(o:ℕ)(hD:FanInTwo ⟨gates,o⟩)(hf:∀ y:Fin 6->J,Circuit.eval ⟨gates,o⟩ (List.ofFn y)=Nat.testBit 18125001433328709839 (PEqualNP.MetaComplexity.tableIndex y)) : (ex (mz 0) gates (rawP.map (·&&&mz 0))).getD o 0=tz 0:=by
 have d:∀ x∈rawP.map (·&&&mz 0),x&&&mz 0=x:=by intro x hx;simp only[D3] at hx;obtain⟨w,_,rfl⟩:=hx;rw[F6,H9]
 have n:∀ x∈ex (mz 0) gates (rawP.map (·&&&mz 0)),x&&&mz 0=x:=ym (mz 0) d;have h:=ah (S:={x|x&&&mz 0=x}) n (by simp) o;apply A9;intro k;have e1:=congrArg (λ x=>x.testBit k) h;simp only[A7] at e1;rw[<-e1];have u:(tz 0).testBit k=(TG.testBit k&&(mz 0).testBit k):=by simp only[tz,nl,A7]
 rw[u]
 cases hk:(mz 0).testBit k with
 | false=>simp only[Bool.and_false]
 | true =>
  simp only[C4]
  have f:k< 2*NN:=by
   by_contra hge
   have v:(mz 0).testBit k=false :=K4 (lt_of_lt_of_le ad5 (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
   rw[v] at hk;exact Bool.noConfusion hk
  have hm:=E3.1 wz k (K5.2 f);simp only[hk,K1,Bool.false_or,K2,A8,beq_iff_eq] at hm;obtain⟨r,_,j,z⟩:=hm
  have e:(rawP.map (·&&&mz 0)).map (λ x=>x.testBit k)=List.ofFn (xa r):=by rw[<-j];simp only[List.map_map,Function.comp_def,A7,hk,C4]
  rw[<-jn,yl (mz 0) hk gates _ hD,e,z];exact hf (xa r)
theorem bridgeB (D:Circuit)(d:FanInTwo D)(u:ℕ)(f:PEqualNP.NotBracket.notCount D≤ u)(e:∀ y:Fin 6->J,D.eval (List.ofFn y)=Nat.testBit 18125001433328709839 (PEqualNP.MetaComplexity.tableIndex y)) : SolB (mz 0) (tz 0) D.size u (C (mz 0) (WZ [] 0)):=by
 obtain⟨gates,o⟩:=D
 exact ex_solB (mz 0) gates (rawP.map (·&&&mz 0)) (C (mz 0) (WZ [] 0)) u
  (λ x hx=>by
   simp only[D3] at hx;obtain⟨w,hw,rfl⟩:=hx
   exact A5 ⟨w,by simp[t9,hw],rfl⟩)
  (A4 (Set.mem_insert _ _)) (A4 (Set.mem_insert_of_mem _ rfl)) d
  (by rw[show nN gates=PEqualNP.NotBracket.notCount ⟨gates,o⟩ from ad6 ⟨gates,o⟩];exact f) ⟨o,aa2 gates o d e⟩
theorem ncount_le (D:Circuit):PEqualNP.NotBracket.notCount D≤ D.size :=
 List.length_filter_le _ _
section sixin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def mq : (Fin 6->Bool)->Bool:=λ x=>(18125001433328709839:ℕ).testBit (tableIndex x)
def witness : Circuit := ⟨[⟨.and,[5,0]⟩,⟨.not,[1]⟩,⟨.or,[6,4]⟩,⟨.or,[2,4]⟩,⟨.and,[7,9]⟩,⟨.or,[10,3]⟩,⟨.or,[10,2]⟩,⟨.or,[8,11]⟩,⟨.and,[3,12]⟩,⟨.and,[9,6]⟩,⟨.and,[15,1]⟩,⟨.not,[13]⟩,⟨.or,[17,14]⟩,⟨.or,[18,16]⟩],19⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem iy : ∀ x:Fin 6->Bool,witness.eval (List.ofFn x)=mq x:=by decide +kernel
theorem upper : HasCircuitSize 6 mq 14 :=
 ⟨witness,by simp[FanInTwo,witness],by decide,iy⟩
theorem lower (s:ℕ)(h:HasCircuitSize 6 mq s):14≤ s:=by by_contra hlt;obtain⟨C,e,size,d⟩:=h;exact iroot C.size (by omega) ((bridgeB C e C.size (ncount_le C) d).mono le_rfl (by omega) (Set.Subset.refl _))
end sixin
end PEqualNP.Outside.V_meta_127906__k14
theorem PEqualNP.Outside.V_meta_127906__k14 : ((PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18125001433328709839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18125001433328709839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t)) :=
  ⟨PEqualNP.Outside.V_meta_127906__k14.upper, PEqualNP.Outside.V_meta_127906__k14.lower⟩
