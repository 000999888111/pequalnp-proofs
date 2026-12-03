import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127690__k14
abbrev I:=Finset
abbrev J:=Bool
abbrev Y:=List
abbrev A1:=@List.mem_singleton
abbrev A2:=@Finset.card_insert_of_notMem
abbrev A3:=@List.mem_cons
abbrev A4:=@List.not_mem_nil
abbrev A5:=@Nat.eq_of_beq_eq_true
abbrev A6:=@Finset.mem_insert
abbrev A7:=@Nat.testBit_and
abbrev A8:=@Or.inr
abbrev A9:=@Or.inl
abbrev B1:=@Nat.eq_of_testBit_eq
abbrev B2:=@Bool.and_eq_true
abbrev B3:=@Bool.cond_true
abbrev B4:=@Bool.cond_false
abbrev B5:=@Finset.insert_eq_of_mem
abbrev B6:=@or_false
abbrev B7:=@Bool.and_true
abbrev B8:=@Nat.testBit_xor
abbrev B9:=@List.map_cons
abbrev C0:=@Bool.true_and
abbrev C1:=@Bool.eq_false_iff
abbrev C2:=@Bool.not_false
abbrev C3:=@List.mem_filter
abbrev C4:=@List.pairwise_cons
abbrev C5:=@Nat.ble_eq_true_of_le
abbrev C6:=@List.all_cons
abbrev C7:=@List.nodup_cons
abbrev C8:=@Finset.card_insert_le
abbrev C9:=@Ne.symm
abbrev D0:=@List.mem_map_of_mem
abbrev D1:=@List.filter_cons
abbrev D2:=@Finset.filter_insert
abbrev D3:=@List.all_nil
abbrev D4:=@List.mem_append
abbrev D5:=@Nat.testBit_or
abbrev D6:=@Nat.testBit_shiftRight
abbrev D7:=@List.pairwise_map
abbrev D8:=@List.flatMap_cons
abbrev D9:=@List.mem_map
abbrev E0:=@List.mem_cons_of_mem
abbrev E1:=@Bool.not_eq_false
abbrev E2:=@Nat.exists_testBit_of_ne_zero
abbrev E3:=@Finset.insert_erase
abbrev E4:=@Set.mem_insert_iff
abbrev E5:=@Nat.le_of_ble_eq_true
abbrev E6:=@List.filter_sublist
abbrev E7:=@List.all_eq_true
abbrev E8:=@ite_eq_left
abbrev E9:=@Finset.insert_comm
abbrev F1:=@Bool.or_eq_true
abbrev F2:=@Nat.and_assoc
abbrev F3:=@List.mem_of_mem_filter
abbrev F4:=@List.mem_toFinset
abbrev F5:=@Finset.coe_insert
abbrev F6:=@Bool.not_eq_true'
abbrev F7:=@Nat.beq_refl
abbrev F8:=@Nat.and_comm
abbrev F9:=@Bool.false_eq_true
abbrev G0:=@Nat.zero_testBit
abbrev G1:=@List.mem_append_left
abbrev G2:=@ite_eq_right
abbrev G3:=@decide_eq_true_eq
abbrev G4:=@List.length_map
abbrev G5:=@Set.insert_subset_insert
abbrev G6:=@Finset.mem_coe
abbrev G7:=@Finset.card_le_card
abbrev G8:=@Set.subset_union_right
abbrev G9:=@List.length_cons
abbrev H0:=@List.mem_append_right
abbrev H1:=@not_false_eq_true
abbrev H2:=@Nat.beq_eq
abbrev H3:=@Finset.mem_erase
abbrev H4:=@Nat.eq_zero_or_pos
abbrev H5:=@List.mem_cons_self
abbrev H6:=@false_or
abbrev H7:=@List.append_assoc
abbrev H8:=@Nat.testBit_two_pow_mul_add
abbrev H9:=@Finset.filter_subset_filter
abbrev J0:=@Finset.subset_insert
abbrev J1:=@Nat.and_self
abbrev J2:=@Finset.mem_insert_of_mem
abbrev J3:=@Nat.testBit_mod_two_pow
abbrev J4:=@subset_rfl
abbrev J5:=@Finset.ext
abbrev J6:=@Bool.not_true
abbrev J7:=@List.map_append
abbrev J8:=@List.toFinset_card_of_nodup
abbrev J9:=@List.ne_nil_of_mem
abbrev K0:=@Set.subset_insert
abbrev K1:=@List.nodup_append
abbrev K2:=@ite_false
abbrev K3:=@List.any_eq_true
abbrev K4:=@Nat.testBit_div_two_pow
abbrev K5:=@Nat.testBit_lt_two_pow
abbrev K6:=@List.mem_range
abbrev K7:=@List.perm_iff_count
variable {R:ℕ->ℕ}
def op (d:Bool)(a b:ℕ):ℕ:=bif d then a|||b else a&&&b
lemma i7 (d:J)(a b:ℕ):op d a b=op d b a:=by cases d<;>simp[op,F8,Nat.or_comm]
lemma c6 (d:J)(a b i:ℕ):(op d a b).testBit i = bif d then a.testBit i||b.testBit i else a.testBit i&&b.testBit i:=by cases d<;>simp[op]
lemma fd (d:J)(a:ℕ):op d a a=a:=by cases d<;>simp[op]
def Al (R:ℕ->ℕ)(d:Bool)(a b:ℕ):Prop:=(R a&&&R b)≤ (bif d then 1 else 0)
lemma Al.symm {d:J}{a b:ℕ}(h:Al R d a b):Al R d b a:=by unfold Al at *;rwa[F8]
def Z0 : ℕ->ℕ:=λ_=>0
lemma yt (d:J)(a b:ℕ):Al Z0 d a b:=by simp[Al,Z0]
inductive Sol (R:ℕ->ℕ) (m T:ℕ):ℕ->Set ℕ->Prop
 | done {q:ℕ} {S:Set ℕ}:T∈S->Sol R m T q S
 | un {q:ℕ} {S:Set ℕ} {a:ℕ}:a∈S->Sol R m T q (insert (a^^^m) S)->Sol R m T (q+1) S
 | bi {q:ℕ} {S:Set ℕ} {d:Bool} {a b:ℕ}:a∈S->b∈S->Al R d a b ->
   Sol R m T q (insert (op d a b) S)->Sol R m T (q+1) S
lemma Sol.mono {m T q:ℕ}{S:Set ℕ}(h:Sol R m T q S) : ∀ {q':ℕ} {S':Set ℕ},q≤ q'->S⊆S'->Sol R m T q' S':=by
 induction h with
 | done h=>intro q' S' _ hs;exact .done (hs h)
 | un h _ ih =>intro q' S' hq hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .un (hs h) (ih (by omega) (G5 hs))
 | bi h1 h2 ha _ ih =>intro q' S' hq hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .bi (hs h1) (hs h2) ha (ih (by omega) (G5 hs))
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
 | un ha _ ih=>intro _ hs;exact .un (hs ha) (ih (G5 hs))
 | bi ha hb _ ih=>intro _ hs;exact .bi (hs ha) (hs hb) (ih (G5 hs))
lemma Steps.sol {m T q u S}(h:Steps m T q u S):Sol Z0 m T q S:=by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb (yt _ _ _) ih
def b4 (m T k t:ℕ)(S:Set ℕ):Prop := ∀ q u,u≤ t->q< k->q+t≤ k+u->¬ Steps m T q u S
lemma b4.of_sol {m T k t:ℕ}{S:Set ℕ}(h:∀ q< k,¬ Sol Z0 m T q S):b4 m T k t S :=
 λ q _ _ hq _ hs=>h q hq hs.sol
lemma b4.mono {m T k t:ℕ}{S S':Set ℕ}(h:b4 m T k t S')(d:S⊆S'):b4 m T k t S :=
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
 | @bi k t d a b U _ _ _ ih =>refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (yt _ _ _) (ih.mono le_rfl ?_);intro x hx;simp at hx⊢;grind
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
  · refine⟨k+1,by omega,t+1,insert a (S1.erase (a^^^m)),?_,.un (by rwa[E3 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    · exact ha
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
 | @bi q S d a b ha hb hal _ ih =>
  obtain⟨k,hk,t,S1,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  · by_cases f:a=b
    · subst f;rw[fd] at hs;exact⟨k,by omega,t,S1,λ x hx=>(hs hx).elim (λ e=>e ▸ ha) id,hl⟩
    refine⟨k+1,by omega,t,insert a (insert b (S1.erase (op d a b))),?_,.bi f hal (by rwa[E3 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    · exact ha
    · exact hb
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
def C (m:ℕ)(S:Set ℕ):Set ℕ:=S∪{0,m}
lemma y5 {m:ℕ}{S S':Set ℕ}(h:S⊆S'):C m S⊆C m S':=Set.union_subset_union_left _ h
lemma c7 (m:ℕ)(S:Set ℕ):S⊆C m S:=Set.subset_union_left
def Un (m a:ℕ)(S S':Finset ℕ):Prop:=∃ U,S=insert a U∧S'=insert (a^^^m) U
def Bi (R:ℕ->ℕ)(d:Bool)(a b:ℕ)(S S':Finset ℕ):Prop := a≠b∧∃ U,S=insert a (insert b U)∧S'=insert (op d a b) U∧Al R d a b
lemma Un.live {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S') : Live R m T (k+1) (t+1) S:=by obtain⟨U,rfl,rfl⟩:=h;exact .un d
lemma Bi.live {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(j:Live R m T k t S') : Live R m T (k+1) t S:=by obtain⟨e,U,rfl,rfl,f⟩:=h;exact .bi e f j
lemma Bi.symm {a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S'):Bi R d b a S S':=by obtain⟨e,U,rfl,rfl,f⟩:=h;exact⟨e.symm,U,E9 _ _ _,by rw[i7],f.symm⟩
lemma Un.sub {m a:ℕ}{S S':I ℕ}(h:Un m a S S'):a∈S∧S'⊆insert (a^^^m) S:=by obtain⟨U,rfl,rfl⟩:=h;exact⟨by simp,Finset.insert_subset_insert _ (J0 _ _)⟩
lemma Bi.sub {a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S') : a∈S∧b∈S∧S'⊆insert (op d a b) S:=by obtain⟨_,U,rfl,rfl,_⟩:=h;refine⟨by simp,by simp,Finset.insert_subset_insert _ ?_⟩;intro x hx;simp[hx]
def Min (R:ℕ->ℕ)(m T k t:ℕ)(S:Finset ℕ):Prop:=Live R m T k t S∧b4 m T k t (C m S)
lemma Un.steps {m T a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:Steps m T q u (C m S')) : Steps m T (q+1) (u+1) (C m S):=by
 obtain⟨ha,d⟩:=h.sub;refine .un (a:=a) (c7 _ _ (by simpa using ha)) (e.widen ?_);intro x hx
 rcases hx with hx|hx
 · have:=d hx;simp at this
   rcases this with rfl|h'
   · exact A9 rfl
   · exact A8 (A9 h')
 · exact A8 (A8 hx)
lemma Bi.steps {m T a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(f:Steps m T q u (C m S')) : Steps m T (q+1) u (C m S):=by
 obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (a:=a) (b:=b) (c7 _ _ (by simpa using ha)) (c7 _ _ (by simpa using hb)) (f.widen ?_);intro x hx
 rcases hx with hx|hx
 · have:=e hx;simp at this
   rcases this with rfl|h'
   · exact A9 rfl
   · exact A8 (A9 h')
 · exact A8 (A8 hx)
lemma Un.min {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S')(e:b4 m T (k+1) (t+1) (C m S)):Min R m T k t S' :=
 ⟨d,λ q u hu hq hqt hs=>e (q+1) (u+1) (by omega) (by omega) (by omega) (h.steps hs)⟩
lemma Bi.min {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:Live R m T k t S')(f:b4 m T (k+1) t (C m S)):Min R m T k t S' :=
 ⟨e,λ q u hu hq hqt hs=>f (q+1) u hu (by omega) (by omega) (h.steps hs)⟩
lemma Un.fresh {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S')(e:b4 m T (k+1) (t+1) (C m S)):a^^^m∉C m S:=by
 intro hg;apply e k t (by omega) (by omega) (by omega);refine d.steps.widen λ x hx=>?_;have:=h.sub.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact A9 h'
lemma Bi.fresh {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:Live R m T k t S')(f:b4 m T (k+1) t (C m S)):op d a b∉C m S:=by
 intro hg;apply f k t le_rfl (by omega) (by omega);refine e.steps.widen λ x hx=>?_;have:=h.sub.2.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact A9 h'
lemma Min.size {m T:ℕ}:∀ {k t:ℕ} {S:I ℕ},Min R m T k t S->S.card+t≤ k+1∧t≤ k:=by
 intro k t S ⟨hl,hm⟩
 induction hl with
 | stop=>simp
 | @un k t a U hl ih =>have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have ih:=ih (hu.min hl hm).2;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (c7 _ _ (by simp[h]));have h1:=C8 a U;rw[A2 hf] at ih;omega
 | @bi k t d a b U hab hal hl ih =>have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have ih:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (c7 _ _ (by simp[h]));have h1:=C8 a (insert b U);have h2:=C8 b U;rw[A2 hf] at ih;omega
def qc (a n:ℕ)(X:Finset ℕ):Finset ℕ:=insert a (X.erase n)
lemma qe {m a n c:ℕ}{X X':I ℕ}(h:Un m c X X')(d:c≠n)(e:c^^^m≠n) : Un m c (qc a n X) (qc a n X'):=by obtain⟨U,rfl,rfl⟩:=h;refine⟨insert a (U.erase n),?_,?_⟩<;>ext x<;>simp[qc]<;>grind
lemma qd {a n b c:ℕ}{d:J}{X X':I ℕ}(h:Bi R d b c X X')(j:b≠n)(k:c≠n)(v:op d b c≠n):Bi R d b c (qc a n X) (qc a n X'):=by obtain⟨e,U,rfl,rfl,f⟩:=h;refine⟨e,insert a (U.erase n),?_,?_,f⟩<;>ext x<;>simp[qc]<;>grind
lemma gu {m a:ℕ}{X:I ℕ}(h:a^^^m∈X):Un m a (qc a (a^^^m) X) X :=
 ⟨X.erase (a^^^m),rfl,by rw[E3 h]⟩
lemma wb {m a:ℕ}{S S':I ℕ}(h:Un m a S S')(hn:a^^^m∉S):qc a (a^^^m) S'=S:=by obtain⟨U,rfl,rfl⟩:=h;simp at hn;simp[qc,hn.2]
lemma ks {m c n:ℕ}{X X':I ℕ}(h:Un m c X X')(hn:n∈X)(d:c≠n):n∈X':=by obtain⟨U,rfl,rfl⟩:=h;simp at hn⊢;exact A8 (hn.resolve_left (C9 d))
lemma jr {b c n:ℕ}{d:J}{X X':I ℕ}(h:Bi R d b c X X')(hn:n∈X)(e:b≠n)(f:c≠n):n∈X':=by
 obtain⟨_,U,rfl,rfl,_⟩:=h;simp at hn⊢;rcases hn with h|h|h
 · exact absurd h.symm e
 · exact absurd h.symm f
 · exact A8 h
lemma nq {m T:ℕ}:∀ (k t:ℕ) (S:I ℕ),Min R m T k t S->2≤ S.card -> (∃ k0 d a b S1,k=k0+1∧Bi R d a b S S1∧Live R m T k0 t S1) ∨ (∃ k0 t0 a d c S1 S2,k=k0+2∧t=t0+1∧Un m a S S1∧Bi R d (a^^^m) c S1 S2∧Live R m T k0 t0 S2) ∨ (∃ k0 t0 a a' d S1 S2 S3,k=k0+3∧t=t0+2∧Un m a S S1∧a'≠a^^^m∧Un m a' S1 S2 ∧ Bi R d (a^^^m) (a'^^^m) S2 S3∧Live R m T k0 t0 S3):=by
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih =>
 intro t S hS hc;obtain⟨hl,hm⟩:=hS
 cases hl with
 | stop=>simp at hc
 | @bi k t d a b U hab hal hl=>exact A9 ⟨k,d,a,b,_,rfl,⟨hab,U,rfl,rfl,hal⟩,hl⟩
 | @un k t a U hl =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:=hu.fresh hl hm;have hn:a^^^m∉insert a U:=λ h=>hf (c7 _ _ (by simpa using h));have f:=hu.min hl hm;have q1:∀ c:ℕ,c^^^m^^^m=c:=λ c=>by simp
  have q2:2≤ (insert (a^^^m) U).card:=by have h1:=C8 a U;rw[A2 (λ h=>hn (by simp[h]))];omega
  generalize hS1:insert (a^^^m) U=S1 at *
  have j:a^^^m∈S1:=by rw[<-hS1];simp
  have h5:=wb hu hn
  have h7:∀ {c k2 t2 S2},Un m c S1 S2->Live R m T k2 t2 S2->k=k2+1->t=t2+1->c≠a^^^m∧c^^^m≠a^^^m:=by
   intro c k2 t2 S2 h2 hl2 hk ht';constructor
   · rintro rfl;have n:=h2.sub.2;rw[q1] at n;apply hm (k2+1) (t2+1) (by omega) (by omega) (by omega);refine .un (a:=a) (c7 _ _ (by simp)) (hl2.steps.widen λ x hx=>?_);have h3:=n hx;have h4:x∈insert a (insert (a^^^m) U):=by rw[hS1];exact h3
     simp at h4
     rcases h4 with rfl|rfl|h4
     · exact A8 (c7 _ _ (by simp))
     · exact A9 rfl
     · exact A8 (c7 _ _ (by simp[h4]))
   · intro e;exact h2.fresh hl2 (by rw[<-hk,<-ht'];exact f.2) (c7 _ _ (by rw[e];simpa using j))
  rcases ih k (by omega) t S1 f q2 with
   ⟨k0,d,x,y,S2,rfl,hb,hl2⟩|⟨k0,t0,c,d,y,S2,S3,rfl,rfl,h1,hb,hl2⟩ |
   ⟨k0,t0,c,c',d,S2,S3,S4,rfl,rfl,h1,hne,h2,hb,hl2⟩
  · by_cases hx:x=a^^^m
    · subst hx;exact A8 (A9 ⟨k0,t,a,d,y,S1,S2,rfl,rfl,hu,hb,hl2⟩)
    by_cases hy:y=a^^^m
    · subst hy;exact A8 (A9 ⟨k0,t,a,d,x,S1,S2,rfl,rfl,hu,hb.symm,hl2⟩)
    have hg:op d x y≠a^^^m:=λ e=>hb.fresh hl2 f.2 (c7 _ _ (by rw[e];simpa using j));refine A9 ⟨k0+1,d,x,y,qc a (a^^^m) S2,rfl,?_,?_⟩
    · rw[<-h5];exact qd hb hx hy hg
    · exact(gu (jr hb j hx hy)).live hl2
  · have v:=hb.live hl2;obtain⟨n1,n2⟩:=h7 h1 v rfl rfl;have h0:=h1.min v f.2
    by_cases hy:y=a^^^m
    · subst hy;exact A8 (A8 ⟨k0,t0,a,c,d,S1,S2,S3,rfl,rfl,hu,n1,h1,hb.symm,hl2⟩)
    have z:=ks h1 j n1;have hg:op d (c^^^m) y≠a^^^m:=λ e=>hb.fresh hl2 h0.2 (c7 _ _ (by rw[e];simpa using z));refine A8 (A9 ⟨k0+1,t0+1,c,d,y,qc a (a^^^m) S2,qc a (a^^^m) S3,rfl,rfl,?_,qd hb n2 hy hg,?_⟩)
    · rw[<-h5];exact qe h1 n1 n2
    · exact(gu (jr hb z n2 hy)).live hl2
  · have v:=hb.live hl2;have h8:=h2.live v;obtain⟨n1,n2⟩:=h7 h1 h8 rfl rfl;have h0:=h1.min h8 f.2;have z:=ks h1 j n1;have q4:=h2.min v h0.2
    have n3:c'≠a^^^m:=by
     rintro rfl;have n:=h2.sub.2;rw[q1] at n;obtain⟨q3,h6⟩:=h1.sub
     have h9:c∈insert a U:=by
      have:c∈insert (a^^^m) U:=by rw[hS1];exact q3
      simp at this⊢;exact A8 (this.resolve_left n1)
     apply hm (k0+1+1+1) (t0+2) (by omega) (by omega) (by omega);refine .un (a:=a) (c7 _ _ (by simp)) (.un (a:=c) (A8 (c7 _ _ (by simpa using h9))) (v.steps.widen λ x hx=>?_))
     have h3:x=a∨x=c^^^m∨x∈S1:=by
      have:=n hx;simp at this
      rcases this with h|h
      · exact A9 h
      · have:=h6 h;simp at this;exact A8 this
     rcases h3 with rfl|rfl|h3
     · exact A8 (A8 (c7 _ _ (by simp)))
     · exact A9 rfl
     · rw[<-hS1] at h3;simp at h3
       rcases h3 with rfl|h3
       · exact A8 (A9 rfl)
       · exact A8 (A8 (c7 _ _ (by simp[h3])))
    have n4:c'^^^m≠a^^^m:=λ e=>h2.fresh v h0.2 (c7 _ _ (by rw[e];simpa using z));have q0:=ks h2 z n3;have hg:op d (c^^^m) (c'^^^m)≠a^^^m:=λ e=>hb.fresh hl2 q4.2 (c7 _ _ (by rw[e];simpa using q0))
    refine A8 (A8 ⟨k0+1,t0+1,c,c',d,qc a (a^^^m) S2,qc a (a^^^m) S3,qc a (a^^^m) S4,rfl,rfl,?_,hne,
     qe h2 n3 n4,qd hb n2 n4 hg,?_⟩)
    · rw[<-h5];exact qe h1 n1 n2
    · exact(gu (jr hb q0 n2 n4)).live hl2
lemma al (d:J)(a b n:ℕ):op d a b&&&n=op d (a&&&n) (b&&&n):=by
 apply B1;intro i
 cases d<;>simp[c6]<;>grind
lemma ah {m n:ℕ}(hn:n&&&m=n)(a:ℕ):(a^^^m)&&&n=(a&&&n)^^^n:=by
 apply B1;intro i;have:=congrArg (λ x=>x.testBit i) hn;simp at this⊢
 grind
abbrev n9 (n x:ℕ):Prop:=x&&&n=0∨x&&&n=n
def Im (n:ℕ)(S:Finset ℕ):Set ℕ:=(λ x=>x&&&n) '' (S:Set ℕ)
lemma p5 {n x:ℕ}{S:I ℕ}(h:x∈S):x&&&n∈C n (Im n S):=A9 ⟨x,by simpa using h,rfl⟩
lemma qi {n x:ℕ}{S:Set ℕ}(h:n9 n x):x&&&n∈C n S:=by rcases h with h|h<;>simp[C,h]
lemma jl {m n a:ℕ}(hn:n&&&m=n):n9 n (a^^^m) ↔ n9 n a:=by
 unfold n9;rw[ah hn];constructor
 · rintro (h|h)
   · right;have:=congrArg (·^^^n) h;simpa using this
   · left;have:=congrArg (·^^^n) h;simpa using this
 · rintro (h|h)<;>simp[h]
lemma px {n a b:ℕ}(d:J)(e:n9 n a) : op d a b&&&n=0∨op d a b&&&n=n∨op d a b&&&n=b&&&n:=by
 rw[al]
 rcases e with h|h<;>rw[h]<;>cases d
 · left;simp[op]
 · right;right;simp[op]
 · right;right;apply B1;intro i;simp[op]
 · right;left;apply B1;intro i;simp[op]
lemma qz {n a b:ℕ}(d:J)(e:n9 n a)(hb:n9 n b):n9 n (op d a b):=by
 rcases px (b:=b) d e with h|h|h
 · exact A9 h
 · exact A8 h
 · unfold n9 at hb⊢;rw[h];exact hb
lemma gp {n a b:ℕ}{S:I ℕ}(d:J)(h:n9 n a∨n9 n b)(f:a∈S)(hb:b∈S) : op d a b&&&n∈C n (Im n S):=by
 rcases h with h|h
 · rcases px (b:=b) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact p5 hb
 · rw[i7]
   rcases px (b:=a) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact p5 f
lemma l9 {n g:ℕ}{S S':I ℕ}{Q:Set ℕ}(h:S'⊆insert g S)(hg:g&&&n∈Q)(d:C n (Im n S)⊆Q):C n (Im n S')⊆Q:=by
 rintro x (⟨y,hy,rfl⟩|hx)
 · have:=h hy;simp at this
   rcases this with rfl|h'
   · exact hg
   · exact d (p5 h')
 · exact d (A8 hx)
inductive SolB (m T:ℕ):ℕ->ℕ->Set ℕ->Prop
 | done {q u:ℕ} {S:Set ℕ}:T∈S->SolB m T q u S
 | un {q u:ℕ} {S:Set ℕ} {a:ℕ}:a∈S->SolB m T q u (insert (a^^^m) S)->SolB m T (q+1) (u+1) S
 | bi {q u:ℕ} {S:Set ℕ} {d:Bool} {a b:ℕ}:a∈S->b∈S ->
   SolB m T q u (insert (op d a b) S)->SolB m T (q+1) u S
lemma SolB.mono {m T q u:ℕ}{S:Set ℕ}(h:SolB m T q u S) : ∀ {q' u':ℕ} {S':Set ℕ},q≤ q'->u≤ u'->S⊆S'->SolB m T q' u' S':=by
 induction h with
 | done h=>intro q' u' S' _ _ hs;exact .done (hs h)
 | un h _ ih =>intro q' u' S' hq hu hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;obtain⟨v,rfl⟩:∃ v,u'=v+1:=⟨u' - 1,by omega⟩;exact .un (hs h) (ih (by omega) (by omega) (G5 hs))
 | bi h1 h2 _ ih =>intro q' u' S' hq hu hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .bi (hs h1) (hs h2) (ih (by omega) hu (G5 hs))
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
  · refine⟨k+1,by omega,t+1,by omega,insert a (S1.erase (a^^^m)),?_,.un (by rwa[E3 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    · exact ha
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,by omega,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
 | @bi q u S d a b ha hb _ ih =>
  obtain⟨k,hk,t,ht,S1,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  · by_cases f:a=b
    · subst f;rw[fd] at hs;exact⟨k,by omega,t,ht,S1,λ x hx=>(hs hx).elim (λ e=>e ▸ ha) id,hl⟩
    refine⟨k+1,by omega,t,ht,insert a (insert b (S1.erase (op d a b))),?_,.bi f (yt _ _ _) (by rwa[E3 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    · exact ha
    · exact hb
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,ht,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
lemma SolB.sol {m T q u:ℕ}{S:Set ℕ}(h:SolB m T q u S):Sol Z0 m T q S:=by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb (yt _ _ _) ih
section proj
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.im {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:SolB n (T&&&n) q u (C n (Im n S'))) : SolB n (T&&&n) (q+1) (u+1) (C n (Im n S)):=by obtain⟨ha,d⟩:=h.sub;refine .un (p5 ha) (e.mono le_rfl le_rfl (l9 d ?_ (K0 _ _)));rw[ah hn];exact A9 rfl
omit hn in
lemma Bi.im {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(f:SolB n (T&&&n) q u (C n (Im n S'))) : SolB n (T&&&n) (q+1) u (C n (Im n S)):=by obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (p5 ha) (p5 hb) (f.mono le_rfl le_rfl (l9 e ?_ (K0 _ _)));rw[al];exact A9 rfl
lemma Un.kill {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(d:n9 n a)(e:SolB n (T&&&n) q u (C n (Im n S'))) : SolB n (T&&&n) q (u+1) (C n (Im n S)) :=
 e.mono le_rfl (Nat.le_succ u) (l9 h.sub.2 (qi ((jl hn).2 d)) J4)
omit hn in
lemma Bi.kill {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:n9 n a∨n9 n b)(f:SolB n (T&&&n) q u (C n (Im n S'))):SolB n (T&&&n) q u (C n (Im n S)) :=
 f.mono le_rfl le_rfl (l9 h.sub.2.2 (gp d e h.sub.1 h.sub.2.1) J4)
lemma Min.const (j:T&&&n≠0)(v:T&&&n≠n){k t:ℕ}{S:I ℕ}(h:Min R m T k t S) : ∃ q,q+(S.filter (n9 n)).card≤ k∧SolB n (T&&&n) q t (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine⟨0,?_,.done (p5 (by simp))⟩;rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx;rintro (h|h);exacts [j h,v h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2
  have h1:(U.filter (n9 n)).card≤ ((insert (a^^^m) U).filter (n9 n)).card :=G7 (H9 _ (J0 _ _))
  by_cases hc:n9 n a
  · refine⟨q,?_,hu.kill hn hc hs⟩;rw[D2,E8 hc];have:=C8 a (U.filter (n9 n));omega
  · refine⟨q+1,?_,hu.im hn hs⟩;rw[D2,G2 hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (c7 _ _ (by simp[h]))
  have h1:(U.filter (n9 n)).card≤ ((insert (op d a b) U).filter (n9 n)).card :=G7 (H9 _ (J0 _ _))
  have ca:=C8 a (U.filter (n9 n));have cb:=C8 b (U.filter (n9 n))
  by_cases f:n9 n a
  · refine⟨q,?_,hu.kill (A9 f) hs⟩;rw[D2,E8 f,D2]
    by_cases e:n9 n b
    · rw[E8 e];rw[D2,E8 (qz d f e),A2 (by simp[hf])] at hq;have:=C8 a (insert b (U.filter (n9 n)));omega
    · rw[G2 e];omega
  · rw[D2,G2 f,D2]
    by_cases e:n9 n b
    · refine⟨q,?_,hu.kill (A8 e) hs⟩;rw[E8 e];omega
    · refine⟨q+1,?_,hu.im hs⟩;rw[G2 e];omega
end proj
section countProjection
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.stepIm {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) (u+1) (C n (Im n S)):=by obtain⟨ha,d⟩:=h.sub;refine .un (p5 ha) (e.widen (l9 d ?_ (K0 _ _)));rw[ah hn];exact A9 rfl
omit hn in
lemma Bi.stepIm {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(f:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) u (C n (Im n S)):=by obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (p5 ha) (p5 hb) (f.widen (l9 e ?_ (K0 _ _)));rw[al];exact A9 rfl
lemma Un.stepKill {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(d:n9 n a)(e:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 e.widen (l9 h.sub.2 (qi ((jl hn).2 d)) J4)
omit hn in
lemma Bi.stepKill {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:n9 n a∨n9 n b)(f:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 f.widen (l9 h.sub.2.2 (gp d e h.sub.1 h.sub.2.1) J4)
lemma Min.projectCount (j:T&&&n≠0)(v:T&&&n≠n){k t:ℕ}{S:I ℕ}(h:Min R m T k t S) : ∃ q u,u≤ t∧q+(S.filter (n9 n)).card+t≤ k+u∧Steps n (T&&&n) q u (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine⟨0,0,le_rfl,?_,.done (p5 (by simp))⟩;rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx;rintro (h|h);exacts [j h,v h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (c7 _ _ (by simp[h]))
  have h1:(U.filter (n9 n)).card≤ ((insert (a^^^m) U).filter (n9 n)).card :=G7 (H9 _ (J0 _ _))
  by_cases hc:n9 n a
  · refine⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩;rw[D2,E8 ((jl hn).2 hc),A2 (by simp[hf])] at hq;rw[D2,E8 hc];have:=C8 a (U.filter (n9 n));omega
  · refine⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩;rw[D2,G2 hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (c7 _ _ (by simp[h]))
  have h1:(U.filter (n9 n)).card≤ ((insert (op d a b) U).filter (n9 n)).card :=G7 (H9 _ (J0 _ _))
  have ca:=C8 a (U.filter (n9 n));have cb:=C8 b (U.filter (n9 n))
  by_cases f:n9 n a
  · refine⟨q,u,hu',?_,hu.stepKill (A9 f) hs⟩;rw[D2,E8 f,D2]
    by_cases e:n9 n b
    · rw[E8 e];rw[D2,E8 (qz d f e),A2 (by simp[hf])] at hq;have:=C8 a (insert b (U.filter (n9 n)));omega
    · rw[G2 e];omega
  · rw[D2,G2 f,D2]
    by_cases e:n9 n b
    · refine⟨q,u,hu',?_,hu.stepKill (A8 e) hs⟩;rw[E8 e];omega
    · refine⟨q+1,u,hu',?_,hu.stepIm hs⟩;rw[G2 e];omega
end countProjection
lemma Min.proper {m T k t:ℕ}(e:T&&&m=T)(j:T≠0)(v:T≠m){S:I ℕ}(f:∀ x∈S,x&&&m=x)(h:Min R m T k t S):0∉S∧m∉S:=by
 obtain⟨q,u,hu,hq,hs⟩:=h.projectCount (n:=m) (by simp) (by rwa[e]) (by rwa[e])
 have hi:Im m S=(S:Set ℕ):=by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩;have:=f y hy;simp only;rw[this];exact hy
  · intro hx;exact⟨x,hx,f x hx⟩
 rw[hi,e] at hs
 have d:∀ x∈S,¬ n9 m x:=by intro x hx hc;have:0< (S.filter (n9 m)).card:=Finset.card_pos.2 ⟨x,by simp[hx,hc]⟩;exact h.2 q u hu (by omega) (by omega) hs
 exact⟨λ h0=>d 0 h0 (A9 (by simp)),λ h1=>d m h1 (A8 (by simp))⟩
def c5 (N:ℕ)(d:Bool)(w i:ℕ):Bool := bif d then xor (w.testBit i) (w.testBit (N+i)) else w.testBit i&&!w.testBit (N+i)
def pos' (t:ℕ):Bool:=decide (0< t)
section cov
variable {N m T i:ℕ} (m1:m.testBit i=true) (m2:m.testBit (N+i)=true)
 (t1:T.testBit i=true) (t2:T.testBit (N+i)=false)
include t1 t2 m1 m2
lemma Live.cov {k t:ℕ}{S:I ℕ}(h:Live R m T k t S):∃ w∈S,c5 N (pos' t) w i=true:=by
 induction h with
 | stop=>exact⟨T,by simp,by simp[c5,pos',t1,t2]⟩
 | @un k t a U _ ih =>
  obtain⟨w,hw,hs⟩:=ih
  have e:c5 N true w i=true:=by revert hs;cases pos' t<;>simp[c5]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
  simp at hw
  rcases hw with rfl|hw
  · refine⟨a,by simp,?_⟩;revert e;simp[c5,pos',m1,m2]
  · exact⟨w,by simp[hw],by simpa[pos'] using e⟩
 | @bi k t d a b U _ _ _ ih =>
  obtain⟨w,hw,hs⟩:=ih;simp at hw
  rcases hw with rfl|hw
  · by_cases ha:c5 N (pos' t) a i=true
    · exact⟨a,by simp,ha⟩
    · refine⟨b,by simp,?_⟩;revert hs ha;unfold c5;simp only[c6]
      cases pos' t<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
  · exact⟨w,by simp[hw],hs⟩
end cov
def Uq (N:ℕ)(e:Bool)(S:Finset ℕ)(a i:ℕ):Prop := c5 N e a i=true∧∀ c∈S,c≠a->c5 N e c i=false
lemma v9 {N w i:ℕ}(e:J)(h:c5 N e w i=true):c5 N true w i=true:=by revert h;cases e<;>simp[c5]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
section rect
variable {N m T:ℕ}
def Lg (N m T i:ℕ):Prop:=m.testBit i=true∧m.testBit (N+i)=true∧T.testBit i=true∧T.testBit (N+i)=false
lemma ql {a b k t c i:ℕ}{d e:J}{U:I ℕ}(v:e=true∨e=pos' t)(z:Live R m T k t (insert (op d a b) U))(n:a∉U)(hb:b∉U)(j:Lg N m T i)(hc:c∈insert a (insert b U))(h:Uq N e (insert a (insert b U)) c i) : Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=z.cov j.1 j.2.1 j.2.2.1 j.2.2.2
 have hs:c5 N e w i=true:=by
  rcases v with rfl|rfl
  · exact v9 _ hs
  · exact hs
 by_cases f:c=a∨c=b
 · rw[E8 f]
   have hU:∀ x∈U,c5 N e x i=false:=by
    intro x hx;refine h.2 x (by simp[hx]) ?_;rintro rfl
    rcases f with rfl|rfl;exacts [n hx,hb hx]
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,λ x hx hne=>?_⟩;simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw] at hs;simp at hs
 · rw[G2 f];push Not at f;refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · have h1:=h.2 a (by simp) (C9 f.1);have h2:=h.2 b (by simp) (C9 f.2);revert h1 h2;unfold c5;simp only[c6]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma y3 {a c i:ℕ}{U:I ℕ}(f:Lg N m T i)(j:a∉U)(k:c∈insert a U)(h:Uq N true (insert a U) c i) : Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 have hn:c5 N true (a^^^m) i=c5 N true a i:=by simp[c5,f.1,f.2.1]
 by_cases d:c=a
 · rw[E8 d];subst d;refine⟨by rw[hn];exact h.1,λ x hx hne=>?_⟩;simp at hx;exact h.2 x (by simp[hx.resolve_left hne]) (λ e=>j (e ▸ hx.resolve_left hne))
 · rw[G2 d];refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (C9 d)
   · exact h.2 x (by simp[hx]) hne
lemma d5 {x y g c:ℕ}{U:I ℕ}(d:c∈insert x (insert y U)) : (if c=x∨c=y then g else c)∈insert g U:=by
 split_ifs with h
 · simp
 · simp only[A6] at d⊢;grind
lemma dg {x y g a b:ℕ}{U:I ℕ}(hg:g∉U)(e:a∈insert x (insert y U))(hb:b∈insert x (insert y U))(d:a≠b)(h:¬ ((a=x∨a=y)∧(b=x∨b=y))) : (if a=x∨a=y then g else a)≠(if b=x∨b=y then g else b):=by
 simp only[A6] at e hb
 split_ifs with p q q
 · exact absurd ⟨p,q⟩ h
 · rintro rfl;grind
 · rintro rfl;grind
 · exact d
lemma bf {a b k t:ℕ}{d:J}{U:I ℕ}(f:a≠b)(j:Al R d a b)(v:Live R m T k t (insert (op d a b) U))(z:b4 m T (k+1) t (C m ((insert a (insert b U):I ℕ):Set ℕ)))(n:(insert a (insert b U)).card+t=k+2) : a∉U∧b∉U∧op d a b∉U∧(insert (op d a b) U).card+t=k+1∧Min R m T k t (insert (op d a b) U):=by
 have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨f,U,rfl,rfl,j⟩;have hf:op d a b∉U:=λ h=>hu.fresh v z (c7 _ _ (by simp[h]));have e:=hu.min v z;have hs:=e.size.1;rw[A2 hf] at hs⊢
 have h1:=C8 a (insert b U);have h2:=C8 b U;have ha:a∉insert b U:=λ h=>by rw[B5 h] at n;omega
 have hb:b∉U:=λ h=>by rw[B5 h] at n h1;omega
 exact⟨λ h=>ha (by simp[h]),hb,hf,by omega,e⟩
lemma ib {a k t:ℕ}{U:I ℕ}(e:Live R m T k t (insert (a^^^m) U))(f:b4 m T (k+1) (t+1) (C m ((insert a U:I ℕ):Set ℕ)))(j:(insert a U).card+(t+1)=k+2) : a∉U∧a^^^m∉U∧(insert (a^^^m) U).card+t=k+1∧Min R m T k t (insert (a^^^m) U):=by
 have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh e f (c7 _ _ (by simp[h]));have d:=hu.min e f;have hs:=d.size.1;rw[A2 hf] at hs⊢
 have h1:=C8 a U;have ha:a∉U:=λ h=>by rw[B5 h] at j;omega
 exact⟨ha,hf,by omega,d⟩
lemma an6 {k:ℕ}{S:I ℕ}(f:Live R m T k 0 S)(hm:b4 m T k 0 (C m (S:Set ℕ)))(n:S.card=k+1){z i2 j1 j2:ℕ}(h1:Lg N m T z)(h2:Lg N m T i2)(h3:Lg N m T j1)(h4:Lg N m T j2) : ∀ {a b:ℕ},a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit z=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> Uq N false S a z->Uq N false S b i2->Uq N false S a j1->Uq N false S b j2->False:=by
 generalize ht:0=t at f
 induction f with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | un=>omega
 | @bi k t d x y U hxy hal f ih =>
  subst ht;intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',j⟩:=bf hxy hal f hm (by simpa using n)
  have tr:∀ {c i},Lg N m T i->c∈insert x (insert y U)->Uq N false (insert x (insert y U)) c i ->
    Uq N false (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi n h=>ql (A8 (by simp[pos'])) f hx hy hi n h
  by_cases e:(a=x∨a=y)∧(b=x∨b=y)
  · have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4;rw[E8 e.1] at v1 v3;rw[E8 e.2] at v2 v4
    have v:op d x y=op d a b:=by
     rcases e with ⟨rfl|rfl,rfl|rfl⟩
     · exact absurd rfl hab
     · rfl
     · exact i7 _ _ _
     · exact absurd rfl hab
    rw[v] at v1 v2 v3 v4;have e1:=r1 b hb;have e2:=r2 b hb;have n1:=u1.2 b hb (C9 hab);have n3:=u3.2 b hb (C9 hab);have s1:=v1.1;have s3:=v3.1;have s2:=u2.1;have s4:=u4.1;revert e1 e2 n1 n3 s1 s3 s2 s4;unfold c5;simp only[c6]
    cases d<;>simp<;>grind
  · refine ih j.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    · exact d5 ha
    · exact d5 hb
    · exact dg hg ha hb hab e
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[c6,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[c6,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
lemma dz {k t:ℕ}{S:I ℕ}(f:Live R m T k t S)(hm:b4 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1){i j:ℕ}(v:Lg N m T i)(z:Lg N m T j) : ∀ {a:ℕ},a∈S->Uq N true S a i->Uq N true S a j->a.testBit i=a.testBit j:=by
 induction f with
 | stop=>intro a ha _ _;simp at ha;subst ha;rw[v.2.2.1,z.2.2.1]
 | @un k t x U f ih =>
  intro a ha u1 u2;obtain⟨hx,hg,hc',e⟩:=ib f hm (by omega)
  have:=ih e.2 hc' (a:=if a=x then x^^^m else a) (by split_ifs with h<;>simp at ha⊢;grind)
   (y3 v hx ha u1) (y3 z hx ha u2)
  split_ifs at this with h
  · subst h;simpa[v.1,z.1] using this
  · exact this
 | @bi k t d x y U hxy hal f ih =>
  intro a ha u1 u2;obtain⟨hx,hy,hg,hc',e⟩:=bf hxy hal f hm (by omega);have v1:=ql (A9 rfl) f hx hy v ha u1;have v2:=ql (A9 rfl) f hx hy z ha u2;have:=ih e.2 hc' (d5 ha) v1 v2
  split_ifs at this v1 v2 with h
  · obtain⟨b,hb,n,h0⟩:∃ b∈insert x (insert y U),b≠a∧op d x y=op d a b:=by
     rcases h with rfl|rfl
     · exact⟨y,by simp,C9 hxy,rfl⟩
     · exact⟨x,by simp,hxy,i7 _ _ _⟩
    rw[h0] at this v1 v2;have n1:=u1.2 b hb n;have n2:=u2.2 b hb n;have s1:=v1.1;have s2:=v2.1;have p1:=u1.1;have p2:=u2.1;revert this n1 n2 s1 s2 p1 p2;unfold c5;simp only[c6]
    cases d<;>simp<;>grind
  · exact this
lemma yk {k t:ℕ}{S:I ℕ}(v:Live R m T k t S)(hm:b4 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1){i1 i2 j1 j2:ℕ}(z:Lg N m T i1)(h2:Lg N m T i2)(h3:Lg N m T j1)(h4:Lg N m T j2) : ∀ {a b:ℕ},a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> Uq N true S a i1->Uq N true S b i2->Uq N true S a j1->Uq N true S b j2->False:=by
 induction v with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t x U v ih =>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hg,hc',j⟩:=ib v hm (by omega);refine ih j.2 hc' ?_ ?_ ?_ ?_ ?_ (y3 z hx ha u1) (y3 h2 hx hb u2) (y3 h3 hx ha u3) (y3 h4 hx hb u4)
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
    · simp[r1 x (by simp),z.1,h2.1]
    · exact r1 w (by simp[hw])
  · intro w hw;simp at hw
    rcases hw with rfl|hw
    · simp[r2 x (by simp),h3.2.1,h4.2.1]
    · exact r2 w (by simp[hw])
 | @bi k t d x y U hxy hal v ih =>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',j⟩:=bf hxy hal v hm (by omega)
  have tr:∀ {c i},Lg N m T i->c∈insert x (insert y U)->Uq N true (insert x (insert y U)) c i ->
    Uq N true (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi hc h=>ql (A9 rfl) v hx hy hi hc h
  by_cases f:(a=x∨a=y)∧(b=x∨b=y)
  · have v1:=tr z ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4;rw[E8 f.1] at v1 v3;rw[E8 f.2] at v2 v4;have n:=dz v j.2 hc' z h3 (by simp) v1 v3
    have h6:op d x y=op d a b:=by
     rcases f with ⟨rfl|rfl,rfl|rfl⟩
     · exact absurd rfl hab
     · rfl
     · exact i7 _ _ _
     · exact absurd rfl hab
    rw[h6] at v1 v2 v3 v4 n;have e1:=r1 a ha;have e2:=r2 a ha;have h0:=r1 b hb;have h5:=r2 b hb;have n1:=u1.2 b hb (C9 hab);have n3:=u3.2 b hb (C9 hab);have n2:=u2.2 a ha hab;have n4:=u4.2 a ha hab;have s1:=v1.1;have s3:=v3.1;have s2:=v2.1;have s4:=v4.1;have p1:=u1.1;have p2:=u2.1;have p3:=u3.1;have p4:=u4.1;revert e1 e2 h0 h5 n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 n;unfold c5;simp only[c6]
    cases d<;>simp<;>grind
  · refine ih j.2 hc' ?_ ?_ ?_ ?_ ?_ (tr z ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    · exact d5 ha
    · exact d5 hb
    · exact dg hg ha hb hab f
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[c6,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[c6,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
end rect
section lc
variable {N m T:ℕ}
def Ht (N m T:ℕ)(e:Bool)(S:Finset ℕ)(a b:ℕ):Prop:=∃ i1 i2 j1 j2,Lg N m T i1∧Lg N m T i2∧Lg N m T j1∧Lg N m T j2 ∧ (∀ w∈S,w.testBit i1=w.testBit i2)∧(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧ Uq N e S a i1∧Uq N e S b i2∧Uq N e S a j1∧Uq N e S b j2∧a.testBit i1=a.testBit j1∧b.testBit i2=b.testBit j2
lemma Ht.symm {e:J}{S:I ℕ}{a b:ℕ}(h:Ht N m T e S a b):Ht N m T e S b a:=by obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;exact⟨i2,i1,j2,j1,l2,l1,l4,l3,λ w hw=>(r1 w hw).symm,λ w hw=>(r2 w hw).symm,u2,u1,u4,u3,p2,p1⟩
lemma f5 {a b k t c i:ℕ}{d e:J}{U:I ℕ}(he:e=true∨e=pos' t)(hl:Live R m T k t (insert (op d a b) U))(j:Lg N m T i)(hc:c∈insert a (insert b U))(n:c=a->a∉U)(v:c=b->b∉U)(h:Uq N e (insert a (insert b U)) c i) : Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=hl.cov j.1 j.2.1 j.2.2.1 j.2.2.2
 have hs:c5 N e w i=true:=by
  rcases he with rfl|rfl
  · exact v9 _ hs
  · exact hs
 by_cases f:c=a∨c=b
 · rw[E8 f]
   have z:c∉U:=by rcases f with rfl|rfl;exacts [n rfl,v rfl]
   have hU:∀ x∈U,c5 N e x i=false:=by intro x hx;refine h.2 x (by simp[hx]) ?_;rintro rfl;exact z hx
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,λ x hx hne=>?_⟩;simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw] at hs;simp at hs
 · rw[G2 f];push Not at f;refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · have n:=h.2 a (by simp) (C9 f.1);have v:=h.2 b (by simp) (C9 f.2);revert n v;unfold c5;simp only[c6]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma kp {a b i:ℕ}{d e:J}(f:c5 N e a i=true)(hb:c5 N e b i=false)(h:c5 N e (op d a b) i=true) : (op d a b).testBit i=a.testBit i:=by
 revert f hb h;unfold c5;simp only[c6]
 cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
  cases b.testBit (N+i)<;>simp
lemma k5 {a b c i:ℕ}{d e:J}{U:I ℕ}(j:a≠b)(h:Uq N e (insert a (insert b U)) c i)(k:Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i) : (if c=a∨c=b then op d a b else c).testBit i=c.testBit i:=by
 by_cases f:c=a∨c=b
 · rw[E8 f] at k⊢
   rcases f with rfl|rfl
   · exact kp h.1 (h.2 b (by simp) (C9 j)) k.1
   · rw[i7] at k⊢
     exact kp h.1 (h.2 a (by simp) j) k.1
 · rw[G2 f]
lemma gd {a b k t j n:ℕ}{d e:J}{U:I ℕ}(f:a≠b)(he:e=true∨e=pos' t)(hl:Live R m T k t (insert (op d a b) U))(h0:j∈insert a (insert b U))(h3:n∈insert a (insert b U))(h1:j=a->a∉U)(v:j=b->b∉U)(h2:n=a->a∉U)(z:n=b->b∉U)(h:Ht N m T e (insert a (insert b U)) j n) : Ht N m T e (insert (op d a b) U) (if j=a∨j=b then op d a b else j) (if n=a∨n=b then op d a b else n):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=f5 he hl l1 h0 h1 v u1;have v2:=f5 he hl l2 h3 h2 z u2;have v3:=f5 he hl l3 h0 h1 v u3;have v4:=f5 he hl l4 h3 h2 z u4;refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,v1,v2,v3,v4,?_,?_⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[c6,r1 a (by simp),r1 b (by simp)]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[c6,r2 a (by simp),r2 b (by simp)]
   · exact r2 w (by simp[hw])
 · rw[k5 f u1 v1,k5 f u3 v3,p1]
 · rw[k5 f u2 v2,k5 f u4 v4,p2]
lemma ls {a b k t:ℕ}{d e:J}{U:I ℕ}(f:a≠b)(n:e=true∨e=pos' t)(v:Live R m T k t (insert (op d a b) U))(j:a∉U)(hb:b∉U)(h:Ht N m T e (insert a (insert b U)) a b):False:=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=(f5 n v l1 (by simp) (λ_=>j) (λ_=>hb) u1).1;have v2:=(f5 n v l2 (by simp) (λ_=>j) (λ_=>hb) u2).1;have v3:=(f5 n v l3 (by simp) (λ_=>j) (λ_=>hb) u3).1;have v4:=(f5 n v l4 (by simp) (λ_=>j) (λ_=>hb) u4).1;simp only[true_or,or_true,if_true] at v1 v2 v3 v4;have e1:=r1 a (by simp);have e2:=r2 a (by simp);have z:=r1 b (by simp);have h0:=r2 b (by simp);have n1:=u1.2 b (by simp) (C9 f);have n3:=u3.2 b (by simp) (C9 f);have n2:=u2.2 a (by simp) f;have n4:=u4.2 a (by simp) f;have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;revert e1 e2 z h0 n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2;unfold c5;simp only[c6]
 cases e<;>cases d<;>simp<;>grind
lemma k7 {a c i:ℕ}{U:I ℕ}(e:Lg N m T i)(f:c=a->a∉U)(j:c∈insert a U)(h:Uq N true (insert a U) c i) : Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 by_cases d:c=a
 · exact y3 e (f d) j h
 · rw[G2 d];have hn:c5 N true (a^^^m) i=c5 N true a i:=by simp[c5,e.1,e.2.1]
   refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (C9 d)
   · exact h.2 x (by simp[hx]) hne
lemma xr {a d e:ℕ}{U:I ℕ}(f:d∈insert a U)(k:e∈insert a U)(n:d=a->a∉U)(v:e=a->a∉U)(h:Ht N m T true (insert a U) d e) : Ht N m T true (insert (a^^^m) U) (if d=a then a^^^m else d) (if e=a then a^^^m else e):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have pp:∀ {c i j:ℕ},m.testBit i=true->m.testBit j=true->c.testBit i=c.testBit j ->
   (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:=by
  intro c i j m1 m2 p
  split_ifs with h
  · subst h;simp[m1,m2,p]
  · exact p
 refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,k7 l1 n f u1,k7 l2 v k u2,k7 l3 n f u3,k7 l4 v k u4,
  pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r1 a (by simp),l1.1,l2.1]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r2 a (by simp),l3.2.1,l4.2.1]
   · exact r2 w (by simp[hw])
lemma lc {e:J}{k t:ℕ}{S:I ℕ}(z:Live R m T k t S)(hm:b4 m T k t (C m (S:Set ℕ)))(he:e=true∨t=0) : ∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k+1∧(∀ a∈S,f a≤ x)∧∀ a∈S,∀ b∈S,a≠b->Ht N m T e S a b->f a≠f b:=by
 induction z with
 | stop =>refine⟨0,λ_=>0,by simp,by simp,?_⟩;intro a ha b hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U z ih =>
  have h7:e=true:=he.resolve_right (by omega);subst h7;have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh z hm (c7 _ _ (by simp[h]));have h3:=hu.min z hm;obtain⟨x,f,hx,n,hc⟩:=ih h3.2 (A9 rfl);rw[A2 hf] at hx
  have sm:∀ {i1 i2:ℕ},m.testBit i1=true->m.testBit i2=true->(∀ w∈insert a U,w.testBit i1=w.testBit i2) ->
    ∀ w∈insert (a^^^m) U,w.testBit i1=w.testBit i2:=by
   intro i1 i2 m1 m2 r w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r a (by simp),m1,m2]
   · exact r w (by simp[hw])
  by_cases ha:a∈U
  · have eS:insert a U=U:=B5 ha;refine⟨x+1,λ c=>if c=a then x+1 else f c,by rw[eS];omega,?_,?_⟩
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
           · have hn:c5 N true (a^^^m) i=c5 N true a i:=by simp[c5,hi.1,hi.2.1]
             rw[hn];exact h.2 a (by simp) (C9 v)
           · exact h.2 y (by simp[hy]) hne
          exact⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,tr q1 l1 u1,tr q2 l2 u2,tr q1 l3 u3,tr q2 l4 u4,p1,p2⟩
  · rw[A2 ha]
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
      exact⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,y3 l1 ha h1 u1,y3 l2 ha h2 u2,y3 l3 ha h1 u3,y3 l4 ha h2 u4,
       pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 | @bi k t d a b U hab hal z ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have h8:op d a b∉insert a (insert b U):=λ h=>hu.fresh z hm (c7 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h8 (by simp[h]);have h3:=hu.min z hm
  have h0:e=true∨e=pos' t:=by
   rcases he with h|h
   · exact A9 h
   · subst h;cases e<;>simp[pos']
  obtain⟨x,f,hx,n,hc⟩:=ih h3.2 he;rw[A2 hf] at hx;have mem:∀ {c:ℕ},c∈insert a (insert b U)->(if c=a∨c=b then op d a b else c)∈insert (op d a b) U:=λ h=>d5 h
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
            · have q4:c2≠b:=λ e=>h12 (q3.trans e.symm);simp only[q1,q2,q3,q4,if_true,if_false];rw[if_neg (C9 hab)];omega
            · by_cases q4:c2=b
              · simp only[q1,q2,q3,q4,if_true,if_false];rw[if_neg (C9 hab)];omega
              · simp only[q1,q2,q3,q4,if_false];have:=gd hab h0 z k1 k2 (λ e=>absurd e q1) (λ e=>absurd e q3) (λ e=>absurd e q2) (λ e=>absurd e q4) hh;simp only[q1,q2,q3,q4,or_self,if_false] at this;exact hc c1 (by simp[h1]) c2 (by simp[h2]) h12 this
    · have eS:insert a (insert b U)=insert b U:=B5 (by simp[ha]);refine⟨x+1,λ c=>if c=a then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[eS,A2 hb];omega
      · intro c hcS;have:=n _ (mem hcS);dsimp only;by_cases v:c=a
        · simp[v]
        · simp only[v,if_false,H6] at this⊢;omega
      · intro c1 h1 c2 h2 h12 hh;have f1:=n _ (mem h1);have f2:=n _ (mem h2)
        by_cases q1:c1=a
        · have q2:c2≠a:=λ e=>h12 (q1.trans e.symm);simp only[q1,q2,if_true,if_false,H6] at f2⊢;omega
        · by_cases q2:c2=a
          · simp only[q1,q2,if_true,if_false,H6] at f1⊢;omega
          · have:=gd hab h0 z h1 h2 (λ e=>absurd e q1) (λ_=>hb) (λ e=>absurd e q2) (λ_=>hb) hh;simp only[q1,q2,if_false,H6] at this f1 f2⊢
            refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ this;have h5:c1=b∨c1∈U:=by simp at h1;grind
            have h6:c2=b∨c2∈U:=by simp at h2;grind
            split_ifs with p q q
            · exact absurd (p.trans q.symm) h12
            · intro e;exact hf (e ▸ h6.resolve_left q)
            · intro e;exact hf (e ▸ h5.resolve_left p)
            · exact h12
  · by_cases hb:b∈U
    · have eS:insert a (insert b U)=insert a U:=by rw[B5 hb]
      refine⟨x+1,λ c=>if c=b then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[eS,A2 ha];omega
      · intro c hcS;have:=n _ (mem hcS);dsimp only;by_cases v:c=b
        · simp[v]
        · simp only[v,if_false,B6] at this⊢;omega
      · intro c1 h1 c2 h2 h12 hh;have f1:=n _ (mem h1);have f2:=n _ (mem h2)
        by_cases q1:c1=b
        · have q2:c2≠b:=λ e=>h12 (q1.trans e.symm);simp only[q1,q2,if_true,if_false,B6] at f2⊢;omega
        · by_cases q2:c2=b
          · simp only[q1,q2,if_true,if_false,B6] at f1⊢;omega
          · have:=gd hab h0 z h1 h2 (λ_=>ha) (λ e=>absurd e q1) (λ_=>ha) (λ e=>absurd e q2) hh;simp only[q1,q2,if_false,B6] at this f1 f2⊢
            refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ this;have h5:c1=a∨c1∈U:=by simp at h1;grind
            have h6:c2=a∨c2∈U:=by simp at h2;grind
            split_ifs with p q q
            · exact absurd (p.trans q.symm) h12
            · intro e;exact hf (e ▸ h6.resolve_left q)
            · intro e;exact hf (e ▸ h5.resolve_left p)
            · exact h12
    · refine⟨x,λ c=>f (if c=a∨c=b then op d a b else c),?_,λ c hcS=>n _ (mem hcS),?_⟩
      · rw[A2 (by simp[hab,ha]),A2 hb];omega
      · intro c1 h1 c2 h2 h12 hh
        by_cases h4:(c1=a∨c1=b)∧(c2=a∨c2=b)
        · exfalso
          have:Ht N m T e (insert a (insert b U)) a b:=by
           rcases h4 with ⟨rfl|rfl,rfl|rfl⟩
           · exact absurd rfl h12
           · exact hh
           · exact hh.symm
           · exact absurd rfl h12
          exact ls hab h0 z ha hb this
        · exact hc _ (mem h1) _ (mem h2) (dg hf h1 h2 h12 h4)
           (gd hab h0 z h1 h2 (λ_=>ha) (λ_=>hb) (λ_=>ha) (λ_=>hb) hh)
end lc
section v3
variable {N m T:ℕ}
def ic (N m T:ℕ)(S:Finset ℕ)(a:ℕ):Prop := ∃ i j,Lg N m T i∧Lg N m T j∧Uq N true S a i∧Uq N true S a j ∧ a.testBit i=true∧a.testBit j=false
lemma ji {k:ℕ}{S:I ℕ}(e:Live R m T k 0 S){i a:ℕ}(d:Lg N m T i)(j:a∈S)(f:Uq N true S a i):a.testBit i=true:=by
 obtain⟨w,hw,hs⟩:=e.cov d.1 d.2.1 d.2.2.1 d.2.2.2
 have h:w=a:=by by_contra hne;have:=f.2 w hw hne;rw[v9 _ hs] at this;simp at this
 subst w;simp[c5,pos'] at hs;exact hs.1
lemma nf {a b k t c:ℕ}{d:J}{U:I ℕ}(e:a≠b)(z:Live R m T k t (insert (op d a b) U))(v:c∈insert a (insert b U))(f:c=a->a∉U)(n:c=b->b∉U)(h:ic N m T (insert a (insert b U)) c) : ic N m T (insert (op d a b) U) (if c=a∨c=b then op d a b else c):=by obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h;have vi:=f5 (A9 rfl) z li v f n ui;have vj:=f5 (A9 rfl) z lj v f n uj;exact⟨i,j,li,lj,vi,vj,by rw[k5 e ui vi,pi],by rw[k5 e uj vj,pj]⟩
def w4 (N m T:ℕ)(S:Finset ℕ)(a b:ℕ)(va vb:Bool):Prop := (∃ i1 i2,Lg N m T i1∧Lg N m T i2∧(∀ w∈S,w.testBit i1=w.testBit i2) ∧ Uq N true S a i1∧Uq N true S b i2∧a.testBit i1=va∧b.testBit i2=vb) ∨ (∃ j1 j2,Lg N m T j1∧Lg N m T j2∧(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧ Uq N true S a j1∧Uq N true S b j2∧a.testBit (N+j1)=va∧b.testBit (N+j2)=vb)
lemma w4.symm {S:I ℕ}{a b:ℕ}{va vb:J}(h:w4 N m T S a b va vb) : w4 N m T S b a vb va:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · exact A9 ⟨i2,i1,l2,l1,λ w hw=>(r w hw).symm,u2,u1,p2,p1⟩
 · exact A8 ⟨j2,j1,l2,l1,λ w hw=>(r w hw).symm,u2,u1,p2,p1⟩
def nc (N m T:ℕ)(S:Finset ℕ)(a b:ℕ):Prop := w4 N m T S a b true false∨w4 N m T S a b false true ∨ (w4 N m T S a b true true∧w4 N m T S a b false false)
lemma nc.symm {S:I ℕ}{a b:ℕ}(h:nc N m T S a b):nc N m T S b a:=by
 rcases h with h|h|⟨h1,h2⟩
 · exact A8 (A9 h.symm)
 · exact A9 h.symm
 · exact A8 (A8 ⟨h1.symm,h2.symm⟩)
lemma jg {a b c j:ℕ}{d:J}{U:I ℕ}(e:a≠b)(h:Uq N true (insert a (insert b U)) c j)(f:Uq N true (insert (op d a b) U) (if c=a∨c=b then op d a b else c) j) : (if c=a∨c=b then op d a b else c).testBit (N+j)=c.testBit (N+j):=by
 have h1:=k5 e h f;have s1:=h.1;have s2:=f.1;revert h1 s1 s2;unfold c5;simp only[B3];generalize (if c=a∨c=b then op d a b else c)=c'
 cases c.testBit j<;>cases c.testBit (N+j)<;>cases c'.testBit j<;>cases c'.testBit (N+j)<;>simp
lemma ae8 {a b k t f j:ℕ}{d va vb:J}{U:I ℕ}(e:a≠b)(hl:Live R m T k t (insert (op d a b) U))(z:f∈insert a (insert b U))(h0:j∈insert a (insert b U))(h1:f=a->a∉U)(n:f=b->b∉U)(h2:j=a->a∉U)(v:j=b->b∉U)(h:w4 N m T (insert a (insert b U)) f j va vb) : w4 N m T (insert (op d a b) U) (if f=a∨f=b then op d a b else f) (if j=a∨j=b then op d a b else j) va vb:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · have v1:=f5 (A9 rfl) hl l1 z h1 n u1;have v2:=f5 (A9 rfl) hl l2 h0 h2 v u2;refine A9 ⟨i1,i2,l1,l2,?_,v1,v2,by rw[k5 e u1 v1,p1],by rw[k5 e u2 v2,p2]⟩;intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[c6,r a (by simp),r b (by simp)]
   · exact r w (by simp[hw])
 · have v1:=f5 (A9 rfl) hl l1 z h1 n u1;have v2:=f5 (A9 rfl) hl l2 h0 h2 v u2;refine A8 ⟨j1,j2,l1,l2,?_,v1,v2,by rw[jg e u1 v1,p1],by rw[jg e u2 v2,p2]⟩;intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[c6,r a (by simp),r b (by simp)]
   · exact r w (by simp[hw])
lemma k6 {a b k t:ℕ}{d va vb:J}{U:I ℕ}(e:a≠b)(j:Live R m T k t (insert (op d a b) U))(f:a∉U)(hb:b∉U)(h:w4 N m T (insert a (insert b U)) a b va vb) : d=!vb∧d=!va:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · have v1:=(f5 (A9 rfl) j l1 (by simp) (λ_=>f) (λ_=>hb) u1).1;have v2:=(f5 (A9 rfl) j l2 (by simp) (λ_=>f) (λ_=>hb) u2).1;simp only[true_or,or_true,if_true] at v1 v2;have e1:=r a (by simp);have e2:=r b (by simp);have n1:=u1.2 b (by simp) (C9 e);have n2:=u2.2 a (by simp) e;have s1:=u1.1;have s2:=u2.1;revert e1 e2 n1 n2 s1 s2 v1 v2 p1 p2;unfold c5;simp only[c6,B3]
   cases d<;>cases va<;>cases vb<;>simp<;>grind
 · have v1:=(f5 (A9 rfl) j l1 (by simp) (λ_=>f) (λ_=>hb) u1).1;have v2:=(f5 (A9 rfl) j l2 (by simp) (λ_=>f) (λ_=>hb) u2).1;simp only[true_or,or_true,if_true] at v1 v2;have e1:=r a (by simp);have e2:=r b (by simp);have n1:=u1.2 b (by simp) (C9 e);have n2:=u2.2 a (by simp) e;have s1:=u1.1;have s2:=u2.1;revert e1 e2 n1 n2 s1 s2 v1 v2 p1 p2;unfold c5;simp only[c6,B3]
   cases d<;>cases va<;>cases vb<;>simp<;>grind
lemma fu {a b k t:ℕ}{d:J}{U:I ℕ}(e:a≠b)(j:Live R m T k t (insert (op d a b) U))(f:a∉U)(hb:b∉U)(h:nc N m T (insert a (insert b U)) a b):False:=by
 rcases h with h|h|⟨h1,h2⟩
 · have:=k6 e j f hb h;simp at this
 · have:=k6 e j f hb h;simp at this
 · have q1:=k6 e j f hb h1;have q2:=k6 e j f hb h2;simp_all
lemma x7 {v a c:ℕ}{U:I ℕ}(n:Live R m T v 0 (insert (a^^^m) U))(h:c∈insert a U)(hb:ic N m T (insert a U) c):c=a∧a∈U:=by
 obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=hb
 by_cases f:c=a
 · subst c;refine⟨rfl,?_⟩;by_contra haU;have vi:=y3 li haU h ui;rw[if_pos rfl] at vi;have d:=ji n li (by simp) vi;rw[B8,pi,li.1] at d;simp at d
 · exfalso;have vj:=k7 lj (λ e=>absurd e f) h uj;rw[if_neg f] at vj;have k:c∈U:=by simp at h;exact h.resolve_left f
   have d:=ji n lj (by simp[k]) vj;rw[pj] at d;simp at d
lemma fh {a d e:ℕ}{U:I ℕ}(f:m.testBit d=true)(h:m.testBit e=true)(r:∀ w∈insert a U,w.testBit d=w.testBit e):∀ w∈insert (a^^^m) U,w.testBit d=w.testBit e:=by
 intro w hw;simp at hw
 rcases hw with rfl|hw
 · simp[r a (by simp),f,h]
 · exact r w (by simp[hw])
lemma dl {a c:ℕ}{U:I ℕ}(h:c∈insert a U):(if c=a then a^^^m else c)∈insert (a^^^m) U:=by split_ifs with e<;>simp at h⊢;grind
lemma ag5 {a f h:ℕ}{U:I ℕ}(n:a^^^m∉U)(j:f∈insert a U)(k:h∈insert a U)(d:f≠h) : (if f=a then a^^^m else f)≠(if h=a then a^^^m else h):=by
 simp only[A6] at j k
 split_ifs with p q q
 · exact absurd (p.trans q.symm) d
 · intro e;exact n (e ▸ k.resolve_left q)
 · intro e;exact n (e ▸ j.resolve_left p)
 · exact d
lemma dk {a c i:ℕ}(d:m.testBit i=true):(if c=a then a^^^m else c).testBit i=(c.testBit i ^^ decide (c=a)):=by split_ifs with h<;>simp[h,B8,d]
lemma jq {a c:ℕ}{U:I ℕ}(f:c∈insert a U)(e:c=a->a∉U)(h:ic N m T (insert a U) c) : ic N m T (insert (a^^^m) U) (if c=a then a^^^m else c):=by
 obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h;have vi:=k7 li e f ui;have vj:=k7 lj e f uj;have bi:=dk (c:=c) (a:=a) li.1;have bj:=dk (c:=c) (a:=a) lj.1;rw[pi] at bi;rw[pj] at bj;generalize (if c=a then a^^^m else c)=c' at vi vj bi bj
 by_cases d:c=a<;>simp[d] at bi bj
 · exact⟨j,i,lj,li,vj,vi,bj,bi⟩
 · exact⟨i,j,li,lj,vi,vj,bi,bj⟩
def Cf (N m T:ℕ)(S:Finset ℕ)(a b:ℕ)(p:Bool):Prop := w4 N m T S a b true p∨w4 N m T S a b false (!p)∨(w4 N m T S a b true (!p)∧w4 N m T S a b false p)
lemma af6 {a d e:ℕ}{p:J}{U:I ℕ}(f:d∈insert a U)(j:e∈insert a U)(k:d=a->a∉U)(n:e=a->a∉U)(h:Cf N m T (insert a U) d e p) : Cf N m T (insert (a^^^m) U) (if d=a then a^^^m else d) (if e=a then a^^^m else e) (p ^^ (decide (d=a) ^^ decide (e=a))):=by
 have q:∀ {va vb},w4 N m T (insert a U) d e va vb->w4 N m T (insert (a^^^m) U)
   (if d=a then a^^^m else d) (if e=a then a^^^m else e) (va ^^ decide (d=a)) (vb ^^ decide (e=a)):=by
  intro va vb h
  rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
  · exact A9 ⟨i1,i2,l1,l2,fh l1.1 l2.1 r,k7 l1 k f u1,k7 l2 n j u2,by rw[dk l1.1,p1],by rw[dk l2.1,p2]⟩
  · exact A8 ⟨j1,j2,l1,l2,fh l1.2.1 l2.2.1 r,k7 l1 k f u1,k7 l2 n j u2,by rw[dk l1.2.1,p1],by rw[dk l2.2.1,p2]⟩
 generalize decide (d=a)=e1 at q⊢
 generalize decide (e=a)=e2 at q⊢
 unfold Cf at h⊢
 rcases h with h|h|⟨h,h'⟩
 · have r:=q h;cases e1<;>cases e2<;>cases p<;>simp at r⊢<;>grind
 · have r:=q h;cases e1<;>cases e2<;>cases p<;>simp at r⊢<;>grind
 · have r:=q h;have r':=q h';cases e1<;>cases e2<;>cases p<;>simp at r r'⊢<;>grind
lemma am6 {a b k t e f:ℕ}{d p:J}{U:I ℕ}(v:a≠b)(hl:Live R m T k t (insert (op d a b) U))(z:e∈insert a (insert b U))(h0:f∈insert a (insert b U))(h1:e=a->a∉U)(j:e=b->b∉U)(h2:f=a->a∉U)(n:f=b->b∉U)(h:Cf N m T (insert a (insert b U)) e f p) : Cf N m T (insert (op d a b) U) (if e=a∨e=b then op d a b else e) (if f=a∨f=b then op d a b else f) p:=by
 have q:=λ{va vb:J} (h:w4 N m T _ e f va vb)=>ae8 v hl z h0 h1 j h2 n h
 rcases h with h|h|⟨h,h'⟩
 · exact A9 (q h)
 · exact A8 (A9 (q h))
 · exact A8 (A8 ⟨q h,q h'⟩)
def SG (N m T:ℕ)(S:Finset ℕ)(B:ℕ)(f:ℕ->ℕ)(σ:ℕ->Bool)(q:Bool):Prop := ∀ a∈S,ic N m T S a->f a< B∧∀ b∈S,a≠b->ic N m T S b->f a=f b->∀ p,Cf N m T S a b p->(σ a ^^ σ b)=!p∧(q->p)
lemma SG.mono {S:I ℕ}{B B':ℕ}{f:ℕ->ℕ}{σ:ℕ->J}{q:J}(h:SG N m T S B f σ q)(d:B≤ B'):SG N m T S B' f σ q :=
 λ a ha hb=>⟨by have:=(h a ha hb).1;omega,(h a ha hb).2⟩
lemma ba4 {k t x y B:ℕ}{d q:J}{U:I ℕ}{f:ℕ->ℕ}{σ:ℕ->J}(h1:x≠y)(hl:Live R m T k t (insert (op d x y) U))(hf:op d x y∉U)(h:SG N m T (insert (op d x y) U) B f σ q) : SG N m T (insert x (insert y U)) (B+(if x∈U then 1 else 0)+(if y∈U then 1 else 0)) (λ c=>if c=x∧x∈U then B+(if y∈U then 1 else 0) else if c=y∧y∈U then B else f (if c=x∨c=y then op d x y else c)) (λ c=>σ (if c=x∨c=y then op d x y else c)) q:=by
 have nk:∀ {c},c∈insert x (insert y U)->¬(c=x∧x∈U)->¬(c=y∧y∈U)->ic N m T (insert x (insert y U)) c ->
   (c=x->x∉U)∧(c=y->y∉U)∧ic N m T (insert (op d x y) U) (if c=x∨c=y then op d x y else c) ∧
   f (if c=x∨c=y then op d x y else c)< B:=by
  intro c hc n1 n2 hb;have q1:c=x->x∉U:=λ e hx=>n1 ⟨e,hx⟩;have q2:c=y->y∉U:=λ e hy=>n2 ⟨e,hy⟩;have z:=nf h1 hl hc q1 q2 hb;exact⟨q1,q2,z,(h _ (d5 hc) z).1⟩
 intro c hc hbc
 have kb:∀ {b},b∈insert x (insert y U)->ic N m T (insert x (insert y U)) b->¬(b=x∧x∈U)->¬(b=y∧y∈U) ->
   (if b=x∧x∈U then B+(if y∈U then 1 else 0) else if b=y∧y∈U then B else f (if b=x∨b=y then op d x y else b))< B:=by
  intro b hb j n1 n2;rw[if_neg n1,if_neg n2];exact(nk hb n1 n2 j).2.2.2
 by_cases kx:c=x∧x∈U
 · refine⟨by dsimp only;rw[if_pos kx,if_pos kx.2];omega,λ b hb hcb j hfe=>?_⟩;dsimp only at hfe;rw[if_pos kx] at hfe;have h2:¬(b=x∧x∈U):=λ e=>hcb (kx.1.trans e.1.symm)
   by_cases v:b=y∧y∈U
   · rw[if_neg h2,if_pos v,if_pos v.2] at hfe;omega
   · have:=kb hb j h2 v;omega
 by_cases ky:c=y∧y∈U
 · refine⟨by dsimp only;rw[if_neg kx,if_pos ky,if_pos ky.2];omega,λ b hb hcb j hfe=>?_⟩;dsimp only at hfe;rw[if_neg kx,if_pos ky] at hfe;have h3:¬(b=y∧y∈U):=λ e=>hcb (ky.1.trans e.1.symm)
   by_cases n:b=x∧x∈U
   · rw[if_pos n,if_pos ky.2] at hfe;omega
   · have:=kb hb j n h3;omega
 obtain⟨q1,q2,z,h4⟩:=nk hc kx ky hbc;refine⟨by dsimp only;rw[if_neg kx,if_neg ky];omega,λ b hb hcb j hfe p hp=>?_⟩;dsimp only at hfe⊢;rw[if_neg kx,if_neg ky] at hfe
 by_cases n:b=x∧x∈U
 · rw[if_pos n] at hfe;omega
 by_cases v:b=y∧y∈U
 · rw[if_neg n,if_pos v] at hfe;omega
 obtain⟨r1,r2,hbb',_⟩:=nk hb n v j;rw[if_neg n,if_neg v] at hfe
 by_cases h0:(c=x∨c=y)∧(b=x∨b=y)
 · rw[if_pos h0.1,if_pos h0.2]
   cases p
   · exfalso
     rcases h0 with ⟨rfl|rfl,rfl|rfl⟩
     · exact hcb rfl
     · exact fu h1 hl (q1 rfl) (r2 rfl) hp
     · exact fu h1 hl (r1 rfl) (q2 rfl) (nc.symm hp)
     · exact hcb rfl
   · simp
 · exact(h _ (d5 hc) z).2 _ (d5 hb) (dg hf hc hb hcb h0) hbb' hfe p (am6 h1 hl hc hb q1 q2 r1 r2 hp)
lemma ni {k t:ℕ}{S:I ℕ}(z:Live R m T k t S)(hm:b4 m T k t (C m (S:Set ℕ)))(ht:0< t) : ∃ f σ,SG N m T S (k+1 - t - S.card) f σ (decide (t=1)):=by
 induction z with
 | stop=>omega
 | @un k0 t0 a U z ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh z hm (c7 _ _ (by simp[h]));have h1:=(hu.min z hm).size.1;rw[A2 hf] at h1
  rcases H4 t0 with rfl|ht0
  · refine⟨λ_=>0,λ_=>true,λ c hc hbc=>?_⟩;obtain⟨rfl,ha⟩:=x7 z hc hbc;refine⟨by rw[B5 ha];dsimp only;omega,λ b hb hcb hbb=>absurd (x7 z hb hbb).1.symm hcb⟩
  obtain⟨f,σ,h⟩:=ih (hu.min z hm).2 ht0;rw[A2 hf] at h;have hq:∀ {p:J},decide (t0+1=1)=true->p=true:=λ e=>by simp at e;omega
  by_cases ha:a∈U
  · have eS:insert a U=U:=B5 ha
    have tb:∀ {c},c∈U->c≠a->ic N m T U c->ic N m T (insert (a^^^m) U) c∧f c< k0+1 - t0 - (U.card+1):=by intro c hc j hbc;have n:=jq (by simp[hc]:c∈insert a U) (λ e=>absurd e j) (by rwa[eS]);rw[if_neg j] at n;exact⟨n,(h c (by simp[hc]) n).1⟩
    rw[eS];refine⟨λ c=>if c=a then k0 - t0 - U.card else f c,σ,λ c hc hbc=>?_⟩
    by_cases j:c=a
    · subst j;refine⟨by simp;omega,λ b hb hcb hbb hfe=>?_⟩;have:=(tb hb (C9 hcb) hbb).2;simp[C9 hcb] at hfe;omega
    · obtain⟨n,h4⟩:=tb hc j hbc;refine⟨by simp[j];omega,λ b hb hcb hbb hfe p hp=>?_⟩
      by_cases v:b=a
      · subst v;simp[j] at hfe;omega
      · simp only[j,v,if_false] at hfe;have h2:=af6 (by simp[hc]:c∈insert a U) (by simp[hb]:b∈insert a U) (λ e=>absurd e j) (λ e=>absurd e v) (by rwa[eS]);simp only[j,v,if_false,decide_false,Bool.xor_false] at h2;exact⟨((h c (by simp[hc]) n).2 b (by simp[hb]) hcb (tb hb v hbb).1 hfe p h2).1,hq⟩
  · refine⟨λ c=>f (if c=a then a^^^m else c),λ c=>σ (if c=a then a^^^m else c) ^^ decide (c=a),λ c hc hbc=>?_⟩;have n:=jq hc (λ_=>ha) hbc;refine⟨by have:=(h _ (dl hc) n).1;rw[A2 ha];dsimp only;omega,λ b hb hcb hbb hfe p hp=>⟨?_,hq⟩⟩;have:=((h _ (dl hc) n).2 _ (dl hb) (ag5 hf hc hb hcb) (jq hb (λ_=>ha) hbb) hfe _ (af6 hc hb (λ_=>ha) (λ_=>ha) hp)).1;dsimp only;generalize σ (if c=a then a^^^m else c)=s1 at this⊢
    generalize σ (if b=a then a^^^m else b)=s2 at this⊢
    generalize decide (c=a)=e1 at this⊢
    generalize decide (b=a)=e2 at this⊢
    revert this;cases s1<;>cases s2<;>cases e1<;>cases e2<;>cases p<;>decide
 | @bi k0 t0 d x y U hxy hal z ih =>
  have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨hxy,U,rfl,rfl,hal⟩;have hf:op d x y∉U:=λ h=>hu.fresh z hm (c7 _ _ (by simp[h]));have h0:=hu.min z hm;have h1:=h0.size.1;obtain⟨f,σ,h⟩:=ih h0.2 ht;rw[A2 hf] at h h1;refine⟨_,_,(ba4 hxy z hf h).mono ?_⟩
  have h3:(insert x (insert y U)).card+(if x∈U then 1 else 0)+(if y∈U then 1 else 0)=U.card+2:=by by_cases hx:x∈U<;>by_cases hy:y∈U<;>simp[hx,hy,A2,hxy]
  split_ifs at h3⊢<;>omega
lemma ag6 {k:ℕ}{S:I ℕ}(d:Live R m T k 1 S)(e:b4 m T k 1 (C m (S:Set ℕ))) : ∃ (x:ℕ) (f:ℕ->ℕ),S.card+x=k∧(∀ a∈S,ic N m T S a->f a< x) ∧ ∀ a∈S,∀ b∈S,a≠b->ic N m T S a->ic N m T S b->nc N m T S a b->f a≠f b:=by obtain⟨f,σ,h⟩:=ni (N:=N) d e one_pos;refine⟨k+1 - 1 - S.card,f,by have:=(Min.size ⟨d,e⟩).1;omega,λ a ha hb=>(h a ha hb).1,λ a ha b hb hab hba hbb hc hf=>?_⟩;have:=((h a ha hba).2 b hb hab hbb hf false hc).2 rfl;simp at this
def f3 (N:ℕ)(p:Bool)(w i:ℕ):Bool := bif p then w.testBit i&&!w.testBit (N+i) else !w.testBit i&&w.testBit (N+i)
def dm (N:ℕ)(π:ℕ->Bool)(S:Finset ℕ)(a i:ℕ):Prop := f3 N (π a) a i=true∧∀ c∈S,c≠a->f3 N (π c) c i=false
lemma d9 {p:J}{w i:ℕ}(h:f3 N p w i=true):c5 N true w i=true:=by revert h;unfold f3 c5;cases p<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
lemma n6 {p:J}{w i:ℕ}(h:f3 N p w i=true):w.testBit i=p:=by revert h;unfold f3;cases p<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
lemma dj {k t:ℕ}{S:I ℕ}(hl:Live R m T k t S)(hm:b4 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1) : ∃ π:ℕ->J, (∀ i,Lg N m T i->∃ w∈S,f3 N (π w) w i=true) ∧ (∀ {i1 i2 j1 j2 a b:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 -> a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> dm N π S a i1->dm N π S b i2->dm N π S a j1->dm N π S b j2->False) ∧ (t=0->∀ w∈S,π w=true) ∧ (t=1->∀ {i1 i2 j1 j2 a b1 b2:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 -> a∈S->b1∈S->b2∈S->π a=true->π b1=false->π b2=false -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> dm N π S a i1->dm N π S b1 i2->dm N π S a j1->dm N π S b2 j2->False):=by
 induction hl with
 | stop =>
  refine⟨λ_=>true,λ i hi=>⟨T,by simp,by simp[f3,hi.2.2.1,hi.2.2.2]⟩,?_,λ_ _ _=>rfl,λ h=>by omega⟩
  intro _ _ _ _ a b _ _ _ _ ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U hl ih =>
  obtain⟨ha,hf,hc',h4⟩:=ib hl hm (by omega);obtain⟨π',hcov',hrect',ht0',_⟩:=ih h4.2 hc';let π:ℕ->J:=λ c=>if c=a then !π' (a^^^m) else π' c
  have h5:∀ {i:ℕ},Lg N m T i->f3 N (!π' (a^^^m)) a i=f3 N (π' (a^^^m)) (a^^^m) i:=by
   intro i hi;unfold f3;simp only[B8,hi.1,hi.2.1]
   cases π' (a^^^m)<;>cases a.testBit i<;>cases a.testBit (N+i)<;>rfl
  have q1:∀ {c:ℕ},c∈insert a U->(if c=a then a^^^m else c)∈insert (a^^^m) U:=by intro c hcS;split_ifs with h<;>simp at hcS⊢;grind
  have a4:∀ {c1 c2:ℕ},c1∈insert a U->c2∈insert a U->c1≠c2 ->
    (if c1=a then a^^^m else c1)≠(if c2=a then a^^^m else c2):=by
   intro c1 c2 h1 h2 h12;simp only[A6] at h1 h2
   split_ifs with p q q
   · exact absurd (p.trans q.symm) h12
   · intro e;exact hf (e ▸ h2.resolve_left q)
   · intro e;exact hf (e ▸ h1.resolve_left p)
   · exact h12
  have f:∀ {c i:ℕ},Lg N m T i->c∈insert a U->dm N π (insert a U) c i ->
    dm N π' (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
   intro c i hi hcS hu
   by_cases h3:c=a
   · subst c;rw[if_pos rfl];refine⟨by have h1:=hu.1;simp only[π,if_pos rfl] at h1;rwa[<-h5 hi],λ x hx hne'=>?_⟩;simp only[A6] at hx;have h8:x∈U:=hx.resolve_left hne';have h9:x≠a:=λ e=>ha (e ▸ h8);have h2:=hu.2 x (by simp[h8]) h9;simpa only [π,if_neg h9] using h2
   · rw[if_neg h3];refine⟨by have h1:=hu.1;simpa only [π,if_neg h3] using h1,λ x hx hne'=>?_⟩;simp only[A6] at hx
     rcases hx with rfl|h8
     · have h2:=hu.2 a (by simp) (C9 h3);simp only[π,if_pos rfl] at h2;rwa[<-h5 hi]
     · have h9:x≠a:=λ e=>ha (e ▸ h8);have h2:=hu.2 x (by simp[h8]) hne';simpa only [π,if_neg h9] using h2
  have v:∀ {i1 i2 j1 j2 c1 c2:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 ->
    c1∈insert a U->c2∈insert a U->c1≠c2 ->
    (∀ w∈insert a U,w.testBit i1=w.testBit i2)->(∀ w∈insert a U,w.testBit (N+j1)=w.testBit (N+j2)) ->
    dm N π (insert a U) c1 i1->dm N π (insert a U) c2 i2->dm N π (insert a U) c1 j1->dm N π (insert a U) c2 j2->False:=by
   intro i1 i2 j1 j2 c1 c2 l1 l2 l3 l4 h1 h2 h12 r1 r2 u1 u2 u3 u4
   refine hrect' l1 l2 l3 l4 (q1 h1) (q1 h2) (a4 h1 h2 h12) ?_ ?_
    (f l1 h1 u1) (f l2 h2 u2) (f l3 h1 u3) (f l4 h2 u4)
   · intro w hw;simp at hw
     rcases hw with rfl|hw
     · simp[r1 a (by simp),l1.1,l2.1]
     · exact r1 w (by simp[hw])
   · intro w hw;simp at hw
     rcases hw with rfl|hw
     · simp[r2 a (by simp),l3.2.1,l4.2.1]
     · exact r2 w (by simp[hw])
  refine⟨π,λ i hi=>?_,v,λ h=>by omega,?_⟩
  · obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A6] at hw
    rcases hw with rfl|hwU
    · exact⟨a,by simp,by simp only[π,if_pos rfl];rw[h5 hi];exact hs⟩
    · have b0:w≠a:=λ e=>ha (e ▸ hwU);exact⟨w,by simp[hwU],by simpa only [π,if_neg b0] using hs⟩
  · intro q8 i1 i2 j1 j2 c b1 b2 l1 l2 l3 l4 hcS hb1 hb2 hpc hpb1 hpb2 r1 r2 u1 u2 u3 u4;have q5:t=0:=by omega
    have q0:=ht0' q5
    have c0:b1=a:=by
     by_contra hne';have q6:b1∈U:=by simp at hb1;exact hb1.resolve_left hne'
     have q3:=q0 b1 (by simp[q6]);simp only[π,if_neg hne',q3] at hpb1;simp at hpb1
    have c3:b2=a:=by
     by_contra hne';have q7:b2∈U:=by simp at hb2;exact hb2.resolve_left hne'
     have q4:=q0 b2 (by simp[q7]);simp only[π,if_neg hne',q4] at hpb2;simp at hpb2
    subst b1;subst b2;have h3:c≠a:=λ e=>by rw[e,hpb1] at hpc;simp at hpc
    exact v l1 l2 l3 l4 hcS hb1 h3 r1 r2 u1 u2 u3 u4
 | @bi k t d x y U hxy hal hl ih =>
  obtain⟨hx,hy,hf,hc',h4⟩:=bf hxy hal hl hm (by omega);obtain⟨π',hcov',hrect',ht0',ht1'⟩:=ih h4.2 hc';let π:ℕ->J:=λ c=>if c=x∨c=y then π' (op d x y) else π' c
  have j:∀ c,π c=π' (if c=x∨c=y then op d x y else c):=by intro c;dsimp only[π];split_ifs<;>rfl
  have f:∀ {c i:ℕ},Lg N m T i->c∈insert x (insert y U)->dm N π (insert x (insert y U)) c i ->
    dm N π' (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i:=by
   intro c i hi hcS hu
   by_cases h0:c=x∨c=y
   · rw[if_pos h0]
     have hU:∀ w∈U,f3 N (π' w) w i=false:=by
      intro w hw;have h6:w≠x:=λ e=>hx (e ▸ hw);have h7:w≠y:=λ e=>hy (e ▸ hw);have b3:w≠c:=by rintro rfl;rcases h0 with rfl|rfl;exacts [hx hw,hy hw]
      have h2:=hu.2 w (by simp[hw]) b3;simpa only [π,h6,h7,or_self,if_false] using h2
     obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A6] at hw
     rcases hw with rfl|hw
     · refine⟨hs,λ z hz hne'=>?_⟩;simp only[A6] at hz;exact hU z (hz.resolve_left hne')
     · rw[hU w hw] at hs;simp at hs
   · rw[if_neg h0];push Not at h0;refine⟨by have h1:=hu.1;simpa only [π,h0.1,h0.2,or_self,if_false] using h1,λ w hw hne'=>?_⟩;simp only[A6] at hw
     rcases hw with rfl|hw
     · have a1:=hu.2 x (by simp) (C9 h0.1);have a3:=hu.2 y (by simp) (C9 h0.2);simp only[π,true_or,or_true,if_true] at a1 a3;revert a1 a3;unfold f3;simp only[c6]
       cases π' (op d x y)<;>cases d<;>cases x.testBit i<;>cases x.testBit (N+i) <;>
        cases y.testBit i<;>cases y.testBit (N+i)<;>simp
     · have h6:w≠x:=λ e=>hx (e ▸ hw);have h7:w≠y:=λ e=>hy (e ▸ hw);have h2:=hu.2 w (by simp[hw]) hne';simpa only [π,h6,h7,or_self,if_false] using h2
  refine⟨π,λ i hi=>?_,?_,?_,?_⟩
  · obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A6] at hw
    rcases hw with rfl|hw
    · by_cases a2:f3 N (π' (op d x y)) x i=true
      · exact⟨x,by simp,by simpa only [π,true_or,if_true] using a2⟩
      · refine⟨y,by simp,?_⟩;simp only[π,or_true,if_true];revert hs a2;unfold f3;simp only[c6]
        cases π' (op d x y)<;>cases d<;>cases x.testBit i<;>cases x.testBit (N+i) <;>
         cases y.testBit i<;>cases y.testBit (N+i)<;>simp
    · have h6:w≠x:=λ e=>hx (e ▸ hw);have h7:w≠y:=λ e=>hy (e ▸ hw);exact⟨w,by simp[hw],by simpa only [π,h6,h7,or_self,if_false] using hs⟩
  · intro i1 i2 j1 j2 c1 c2 l1 l2 l3 l4 h1 h2 h12 r1 r2 u1 u2 u3 u4
    by_cases n:(c1=x∨c1=y)∧(c2=x∨c2=y)
    · have v1:=(f l1 h1 u1).1;have v2:=(f l2 h2 u2).1;have v3:=(f l3 h1 u3).1;have v4:=(f l4 h2 u4).1;rw[if_pos n.1] at v1 v3;rw[if_pos n.2] at v2 v4
      have q2:op d x y=op d c1 c2:=by
       rcases n with ⟨rfl|rfl,rfl|rfl⟩
       · exact absurd rfl h12
       · rfl
       · exact i7 _ _ _
       · exact absurd rfl h12
      have q3:π c1=π' (op d c1 c2):=by rw[<-q2];simp only[π,n.1,if_true]
      have q4:π c2=π' (op d c1 c2):=by rw[<-q2];simp only[π,n.2,if_true]
      rw[q2] at v1 v2 v3 v4;have e1:=r1 c2 h2;have e2:=r2 c2 h2;have n1:=u1.2 c2 h2 (C9 h12);have n3:=u3.2 c2 h2 (C9 h12);have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;rw[q3] at s1 s3;rw[q4] at s2 s4 n1 n3;revert e1 e2 n1 n3 s1 s2 s3 s4 v1 v2 v3 v4;unfold f3;simp only[c6]
      cases π' (op d c1 c2)<;>cases d<;>simp<;>grind
    · refine hrect' l1 l2 l3 l4 (d5 h1) (d5 h2) (dg hf h1 h2 h12 n) ?_ ?_
       (f l1 h1 u1) (f l2 h2 u2) (f l3 h1 u3) (f l4 h2 u4)
      · intro w hw;simp at hw
        rcases hw with rfl|hw
        · simp only[c6,r1 x (by simp),r1 y (by simp)]
        · exact r1 w (by simp[hw])
      · intro w hw;simp at hw
        rcases hw with rfl|hw
        · simp only[c6,r2 x (by simp),r2 y (by simp)]
        · exact r2 w (by simp[hw])
  · intro q5 w hw;rw[j];exact ht0' q5 _ (d5 hw)
  · intro q8 i1 i2 j1 j2 c b1 b2 l1 l2 l3 l4 hcS hb1 hb2 hpc hpb1 hpb2 r1 r2 u1 u2 u3 u4
    refine ht1' q8 l1 l2 l3 l4 (d5 hcS) (d5 hb1) (d5 hb2)
     (by rwa[<-j]) (by rwa[<-j]) (by rwa[<-j]) ?_ ?_
     (f l1 hcS u1) (f l2 hb1 u2) (f l3 hcS u3) (f l4 hb2 u4)
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[c6,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[c6,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
lemma bz {k0 t:ℕ}{d:J}{x y:ℕ}{U:I ℕ}(h5:x≠y)(y2:Al R d x y)(h6:Live R m T k0 t (insert (op d x y) U))(hm:b4 m T (k0+1) t (C m ((insert x (insert y U):I ℕ):Set ℕ)))(b1:x∈U)(q4:y∉U)(hc:(insert x (insert y U)).card+t=k0+1){w0 a b:ℕ}(w2:w0∈insert x (insert y U))(q8:ic N m T (insert x (insert y U)) w0)(ha:a∈insert x (insert y U))(hb:b∈insert x (insert y U))(q5:a≠b)(b0:Ht N m T true (insert x (insert y U)) a b):False:=by
 have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨h5,U,rfl,rfl,y2⟩;have z1:op d x y∉insert x (insert y U):=λ h=>hu.fresh h6 hm (c7 _ _ (by simpa using h));have hf:op d x y∉U:=λ h=>z1 (by simp[h]);have eS:insert x (insert y U)=insert y U:=B5 (by simp[b1]);have h9:=hu.min h6 hm
 have h0:(insert (op d x y) U).card+t=k0+1:=by rw[A2 hf];rw[eS,A2 q4] at hc;omega
 have hw0x:w0=x:=by by_contra hne;obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=nf h5 h6 w2 (λ e=>absurd e hne) (λ_=>q4) q8;have n:=dz h6 h9.2 h0 li lj (d5 w2) ui uj;rw[pi,pj] at n;simp at n
 subst w0;obtain⟨π,hcov',hrect',-⟩:=dj h6 h9.2 h0
 have h4:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) x i ->
   (π x=x.testBit i∧f3 N (π x) x i=true) ∨
   (π (op d x y)=x.testBit i∧f3 N (π (op d x y)) (op d x y) i=true):=by
  intro i hi uxi;obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A6] at hw
  rcases hw with rfl|hw
  · right;have f2:=d9 hs;have c4:=n6 hs;have n:=kp uxi.1 (uxi.2 y (by simp) (C9 h5)) f2;rw[c4] at n;exact⟨n,hs⟩
  · by_cases q3:w=x
    · subst w;left;exact⟨(n6 hs).symm,hs⟩
    · exfalso;have:=uxi.2 w (by simp[hw]) q3;rw[d9 hs] at this;simp at this
 have h7:π x≠π (op d x y):=by
  obtain⟨ip,ineg,lip,b2,uip,c2,pip,b3⟩:=q8;have h1:=h4 lip uip;rw[pip] at h1;have h2:=h4 b2 c2;rw[b3] at h2
  rcases h1 with ⟨p1,_⟩|⟨p1,_⟩<;>rcases h2 with ⟨p2,_⟩|⟨p2,_⟩<;>simp_all
 have h3:∀ {c:ℕ},c∈insert x (insert y U)->x≠c->Ht N m T true (insert x (insert y U)) x c->False:=by
  intro c hcS hxc hht';obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hht'
  have w1:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) x i ->
    dm N π (insert (op d x y) U) (if π x=x.testBit i then x else op d x y) i:=by
   intro i hi uxi
   have hU:∀ w∈U,w≠x->f3 N (π w) w i=false:=by intro w hw q3;by_contra k;rw[E1] at k;have:=uxi.2 w (by simp[hw]) q3;rw[d9 k] at this;simp at this
   have q6:π x≠x.testBit i->f3 N (π x) x i=false:=by intro f;by_contra k;rw[E1] at k;exact f (n6 k).symm
   have q0:π (op d x y)≠x.testBit i->f3 N (π (op d x y)) (op d x y) i=false:=by intro f;by_contra k;rw[E1] at k;have n:=kp uxi.1 (uxi.2 y (by simp) (C9 h5)) (d9 k);rw[n6 k] at n;exact f n
   rcases h4 hi uxi with ⟨q1,q2⟩|⟨q1,q2⟩
   · rw[if_pos q1];refine⟨q2,λ w hw f=>?_⟩;simp only[A6] at hw
     rcases hw with rfl|hw
     · exact q0 (by rw[<-q1];exact h7.symm)
     · exact hU w hw f
   · have x0:π x≠x.testBit i:=by rw[<-q1];exact h7
     rw[if_neg x0];refine⟨q2,λ w hw f=>?_⟩;simp only[A6] at hw
     rcases hw with rfl|hw
     · exact absurd rfl f
     · by_cases q3:w=x
       · subst w;exact q6 x0
       · exact hU w hw q3
  have g2:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) c i ->
    dm N π (insert (op d x y) U) (if c=y then op d x y else c) i:=by
   intro i hi uci;have v:=f5 (A9 rfl) h6 hi hcS (λ e=>absurd e hxc.symm) (λ_=>q4) uci;simp only[hxc.symm,H6] at v;obtain⟨w,hw,hs⟩:=hcov' i hi
   have hweq:w=(if c=y then op d x y else c):=by by_contra f;have:=v.2 w hw f;rw[d9 hs] at this;simp at this
   subst w;refine⟨hs,λ z hz f=>?_⟩;by_contra k;rw[E1] at k;have:=v.2 z hz f;rw[d9 k] at this;simp at this
  have x1:=w1 l1 u1;have c3:=w1 l3 u3;rw[<-p1] at c3;have c0:=g2 l2 u2;have c1:=g2 l4 u4;let zx:=if π x=x.testBit i1 then x else op d x y;let zc:=if c=y then op d x y else c;have z3:zx∈insert (op d x y) U:=by dsimp only[zx];split_ifs<;>simp[b1]
  have z2:zc∈insert (op d x y) U:=by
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
    obtain⟨hzx',hcy⟩:=q7;subst c;have a1:dm N π (insert (op d x y) U) zx i1:=x1;have a2:dm N π (insert (op d x y) U) zx j1:=c3;rw[hzx'] at a1 a2;have v1:c5 N true (op d x y) i1=true:=d9 a1.1;have v3:c5 N true (op d x y) j1=true:=d9 a2.1;have v2:c5 N true (op d x y) i2=true:=d9 (by simp only[if_pos rfl] at c0;exact c0.1);have v4:c5 N true (op d x y) j2=true:=d9 (by simp only[if_pos rfl] at c1;exact c1.1);have e1:=r1 x (by simp);have e2:=r2 x (by simp);have x2:=r1 y (by simp);have x8:=r2 y (by simp);have n1:=u1.2 y (by simp) (C9 h5);have n3:=u3.2 y (by simp) (C9 h5);have n2:=u2.2 x (by simp) h5;have n4:=u4.2 x (by simp) h5;have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;revert e1 e2 x2 x8 n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2;unfold c5;simp only[c6,B3]
    cases d<;>simp<;>grind
  · refine hrect' l1 l2 l3 l4 z3 z2 h8 ?_ ?_ x1 c0 c3 c1
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[c6,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[c6,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
 by_cases a3:a=x
 · subst a;exact h3 hb q5 b0
 · by_cases a4:b=x
   · subst b;exact h3 ha q5.symm b0.symm
   · have f0:=gd h5 (A9 rfl) h6 ha hb (λ e=>absurd e a3) (λ_=>q4) (λ e=>absurd e a4) (λ_=>q4) b0;simp only[a3,a4,H6] at f0;have y1:a=y∨a∈U:=by rw[eS] at ha;simpa using ha
     have z0:b=y∨b∈U:=by rw[eS] at hb;simpa using hb
     have f:(if a=y then op d x y else a)≠(if b=y then op d x y else b):=by
      split_ifs with p q q
      · exact absurd (p.trans q.symm) q5
      · intro e;exact hf (e ▸ z0.resolve_left q)
      · intro e;exact hf (e ▸ y1.resolve_left p)
      · exact q5
     obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,_,_⟩:=f0;exact yk h6 h9.2 h0 l1 l2 l3 l4 (by simpa[a3] using d5 ha) (by simpa[a4] using d5 hb) f r1 r2 u1 u2 u3 u4
lemma yp {π:ℕ->J}{S:I ℕ}{c i:ℕ}(d:∃ w∈S,f3 N (π w) w i=true)(h:∀ w∈S,w≠c->c5 N true w i=true->f3 N (π w) w i=false):dm N π S c i:=by
 obtain⟨w,hw,hs⟩:=d;refine⟨?_,λ w' hw' hne=>?_⟩
 · by_contra hc;rw[Bool.not_eq_true] at hc;have:=h w hw (λ e=>by rw[e] at hs;rw[hs] at hc;simp at hc) (d9 hs);rw[hs] at this;simp at this
 · by_contra hc;rw[E1] at hc;have:=h w' hw' hne (d9 hc);rw[hc] at this;simp at this
lemma af1 {k0 t0 x:ℕ}{U:I ℕ}(hl:Live R m T k0 t0 (insert (x^^^m) U))(hm:b4 m T (k0+1) (t0+1) (C m ((insert x U:I ℕ):Set ℕ)))(h8:x∈U)(f:(insert x U).card+(t0+1)=k0+1){w0 a b:ℕ}(h3:w0∈insert x U)(n:ic N m T (insert x U) w0)(ha:a∈insert x U)(hb:b∈insert x U)(h5:a≠b)(h0:Ht N m T true (insert x U) a b):False:=by
 have hu:Un m x (insert x U) (insert (x^^^m) U):=⟨U,rfl,rfl⟩;have hf:x^^^m∉U:=λ h=>hu.fresh hl hm (c7 _ _ (by simp[h]));have k:=hu.min hl hm;have eS:insert x U=U:=B5 h8;have ht:(insert (x^^^m) U).card+t0=k0+1:=by rw[A2 hf];rw[eS] at f;omega
 have tu:∀ {c i},c≠x->Lg N m T i->c∈insert x U->Uq N true (insert x U) c i->Uq N true (insert (x^^^m) U) c i :=λ d hi f h=>by simpa[d] using k7 hi (λ e=>absurd e d) f h
 have mU:∀ {c},c∈insert x U->c∈insert (x^^^m) U:=λ h=>by rw[eS] at h;simp[h]
 have q4:w0=x:=by by_contra hne;obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=n;have v:=dz hl k.2 ht li lj (mU h3) (tu hne li h3 ui) (tu hne lj h3 uj);rw[pi,pj] at v;simp at v
 subst w0;obtain⟨π,hcov',hrect',-⟩:=dj hl k.2 ht
 have d:∀ {i},Lg N m T i->Uq N true (insert x U) x i ->
   f3 N (π x) x i=true∨f3 N (π (x^^^m)) (x^^^m) i=true:=by
  intro i hi u;obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A6] at hw
  rcases hw with rfl|hw
  · exact A8 hs
  · by_cases h4:w=x
    · subst w;exact A9 hs
    · have:=u.2 w (by simp[hw]) h4;rw[d9 hs] at this;simp at this
 have hp:π (x^^^m)=π x:=by
  obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=n;have h1:=d li ui;have h2:=d lj uj;have q1:=ui.1;have q2:=uj.1;revert h1 h2 q1 q2;unfold f3 c5;simp only[B8,li.1,li.2.1,lj.1,lj.2.1,pi,pj]
  cases π x<;>cases π (x^^^m)<;>cases x.testBit (N+i)<;>cases x.testBit (N+j)<;>simp
 have q0:∀ {i},Lg N m T i->Uq N true (insert x U) x i ->
   dm N π (insert (x^^^m) U) (if x.testBit i=π x then x else x^^^m) i:=by
  intro i hi u;refine yp (hcov' i hi) λ w hw hne hsw=>?_;by_contra f;rw[E1] at f;have h6:=n6 f;simp only[A6] at hw
  rcases hw with rfl|hw
  · rw[hp,B8,hi.1] at h6;rw[if_neg (by cases x.testBit i<;>cases π x<;>simp_all)] at hne;exact hne rfl
  · by_cases h4:w=x
    · subst w;rw[if_pos h6] at hne;exact hne rfl
    · have:=u.2 w (by simp[hw]) h4;rw[hsw] at this;simp at this
 have h9:∀ {c i},c≠x->c∈insert x U->Lg N m T i->Uq N true (insert x U) c i->dm N π (insert (x^^^m) U) c i :=λ{c i} d f hi u=>yp (hcov' i hi) λ w hw hne hsw=>by have:=(tu d hi f u).2 w hw hne;rw[hsw] at this;simp at this
 have q3:∀ {c},c∈insert x U->c≠x->Ht N m T true (insert x U) x c->False:=by
  intro c f d hh;obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,_⟩:=hh;have z3:=q0 l3 u3;rw[<-p1] at z3;refine hrect' l1 l2 l3 l4 ?_ (mU f) ?_ (fh l1.1 l2.1 r1) (fh l3.2.1 l4.2.1 r2) (q0 l1 u1) (h9 d f l2 u2) z3 (h9 d f l4 u4)
  · split_ifs<;>simp[h8]
  · rw[eS] at f
    split_ifs<;>intro e
    · exact d e.symm
    · exact hf (e ▸ f)
 by_cases z:a=x
 · subst a;exact q3 hb (C9 h5) h0
 · by_cases h7:b=x
   · subst b;exact q3 ha z h0.symm
   · have hh:=xr ha hb (λ e=>absurd e z) (λ e=>absurd e h7) h0;simp only[z,h7,if_false] at hh;obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,_,_⟩:=hh;exact yk hl k.2 ht l1 l2 l3 l4 (mU ha) (mU hb) h5 r1 r2 u1 u2 u3 u4
lemma jj {k t:ℕ}{S:I ℕ}(j:Live R m T k t S):0< t -> b4 m T k t (C m (S:Set ℕ))->S.card+t=k -> ∀ {w0 a b:ℕ},w0∈S->ic N m T S w0 -> a∈S->b∈S->a≠b->Ht N m T true S a b->False:=by
 induction j with
 | stop=>intro h;omega
 | @un k0 t0 x U j ih =>
  intro _ hm hc w0 a b hw0 hbad ha hb hab hht
  by_cases e:x∈U
  · exact af1 j hm e (by omega) hw0 hbad ha hb hab hht
  rcases H4 t0 with rfl|ht0
  · exact e (x7 j hw0 hbad).2
  have hu:Un m x (insert x U) (insert (x^^^m) U):=⟨U,rfl,rfl⟩;have hf:x^^^m∉U:=λ h=>hu.fresh j hm (c7 _ _ (by simp[h]))
  exact ih ht0 (hu.min j hm).2 (by rw[A2 hf];rw[A2 e] at hc;omega)
   (dl hw0) (jq hw0 (λ_=>e) hbad) (dl ha) (dl hb) (ag5 hf ha hb hab)
   (xr ha hb (λ_=>e) (λ_=>e) hht)
 | @bi k0 t0 d x y U hxy hal j ih =>
  intro htp hm hc w0 a b hw0 hbad ha hb hab hht;have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨hxy,U,rfl,rfl,hal⟩;have h1:op d x y∉insert x (insert y U):=λ h=>hu.fresh j hm (c7 _ _ (by simpa using h));have hf:op d x y∉U:=λ h=>h1 (by simp[h]);have v:=hu.min j hm
  by_cases e:x∈U
  · by_cases f:y∈U
    · have eS:insert x (insert y U)=U:=by rw[B5 f,B5 e]
      have h2:=v.size.1;rw[A2 hf] at h2;rw[eS] at hc;omega
    · exact bz hxy hal j hm e f hc hw0 hbad ha hb hab hht
  · by_cases f:y∈U
    · have z:insert x (insert y U)=insert y (insert x U):=E9 _ _ _;rw[i7] at j;rw[z] at hm hc hw0 hbad ha hb hht;exact bz hxy.symm hal.symm j hm f e hc hw0 hbad ha hb hab hht
    · have h0:(insert (op d x y) U).card+t0=k0:=by
       rw[A2 (by simp[hxy,e]),A2 f] at hc;rw[A2 hf];omega
      by_cases n:(a=x∨a=y)∧(b=x∨b=y)
      · have:Ht N m T true (insert x (insert y U)) x y:=by
         rcases n with ⟨rfl|rfl,rfl|rfl⟩
         · exact absurd rfl hab
         · exact hht
         · exact hht.symm
         · exact absurd rfl hab
        exact ls hxy (A9 rfl) j e f this
      · exact ih htp v.2 h0 (d5 hw0) (nf hxy j hw0 (λ_=>e) (λ_=>f) hbad)
         (d5 ha) (d5 hb) (dg hf ha hb hab n)
         (gd hxy (A9 rfl) j ha hb (λ_=>e) (λ_=>f) (λ_=>e) (λ_=>f) hht)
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
def NN : Nat:=0x2fe
def AA : Nat:=0x1fffbffdfffbffefff7ff7ffbfffbffefff7ff7ffdffeffefffbffbffeffdffdfff7ff7ffbff7ff7feffdff7efbfbfdfeffdfdff7fefffbff7eff7fdffeff7fdffefffbfddffbf7fdff7fefdffefefbfbfeffefefeffefff0000000000000000
def HX : Nat:=0x810404020100202008010004008100802001008020010004022004080200801020010104040100101010010000000000000000000
def HY : Nat:=0x200040020004001000800800400040010008008002001001000400400100200200080080040080080100200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable section core
def xu (l s a b c r:Nat):W := (λ p=>(λ q=>(λ pq=>⟨s,a,b,c,r,p,q,Nat.xor p pq,Nat.xor q pq,Nat.xor p q⟩) (Nat.land p q)) (Nat.land (Nat.shiftRight s NN) l)) (Nat.land s l)
def we (d:Bool)(w:W):Nat:=@Bool.rec (λ_=>Nat) w.sp0 w.sp1 d
def zn (v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ_ _ ih=>Nat.succ ih) v
def yy (d:Bool)(v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ w _ ih=>Nat.lor (we d w) ih) v
def jv (l:Nat)(v:List W):Nat->Nat->Nat->(Nat->Nat->Bool)->Bool := @List.rec _ (λ_=>Nat->Nat->Nat->(Nat->Nat->Bool)->Bool) (λ a b c3 k=>@Bool.rec (λ_=>Bool) false (k (Nat.xor l b) (Nat.xor b c3)) (Nat.beq a l)) (λ w _ ih a b c3 k=>ih (Nat.lor a w.sp1) (Nat.lor b (Nat.land a w.sp1)) (Nat.lor c3 (Nat.land b w.sp1)) k) v
def ju (l:Nat)(v:List W):Nat->Nat->(Nat->Bool)->Bool := @List.rec _ (λ_=>Nat->Nat->(Nat->Bool)->Bool) (λ a b k=>@Bool.rec (λ_=>Bool) false (k (Nat.xor l b)) (Nat.beq a l)) (λ w _ ih a b k=>ih (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k) v
def st (n:Nat)(f:Nat->Bool):Bool:=@Nat.rec (λ_=>Bool) (f 0) (λ m _=>f m) (Nat.add n 1)
def sp (d:Bool)(l s:Nat):Nat := @Bool.rec (λ_=>Nat) ((λ x=>Nat.xor x (Nat.land x (Nat.shiftRight s NN))) (Nat.land s l)) (Nat.land (Nat.xor s (Nat.shiftRight s NN)) l) d
def cov (d:Bool)(l:Nat)(v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>Nat.lor (sp d l w.s) ih) v
def n0 (d:Bool)(l:Nat)(v:List W):Nat->Nat->Nat := @List.rec _ (λ_=>Nat->Nat->Nat) (λ_ b=>b) (λ w _ ih a b=>(λ u=>ih (Nat.lor a u) (Nat.lor b (Nat.land a u))) (sp d l w.s)) v
def tw (d:Bool)(l:Nat)(v:List W):Nat:=n0 d l v 0 0
def ga (f e:Nat):Bool:=@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land (Nat.land f e) HY) 0)) false (Nat.beq (Nat.land (Nat.land f HX) e) 0)
def zl (f:Nat)(m:List Nat):Bool:=(@List.rec _ (λ_=>Bool) (false) (λ e _ ih=>(@Bool.rec (λ_=>Bool) (ih) (true) (ga f e))) (m))
def ln (d:Bool)(l o:Nat)(w:W):Nat:=Nat.add (Nat.land (sp d l w.s) o) AA
def dv (d:Bool)(l o:Nat)(w:W):Nat := (λ u=>@Bool.rec (λ_=>Nat) (Nat.add u AA) (@Bool.rec (λ_=>Nat) (Nat.add u AA) (ln true l o w) (Nat.beq u 0)) d) (Nat.land (sp false l w.s) o)
def g7 (f:Nat):HF:=⟨Nat.land f HX,Nat.land f HY⟩
def d8 (a b:HF):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land a.y b.y) 0)) false (Nat.beq (Nat.land a.x b.x) 0)
def d6 (f:HF)(m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ e _ ih => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true ih (Nat.beq (Nat.land f.y e.y) 0)) ih (Nat.beq (Nat.land f.x e.x) 0)) m
def s8 (f:HF)(m:List HF):List HF := @List.rec _ (λ_=>List HF) [] (λ e _ ih => @Bool.rec (λ_=>List HF) (@Bool.rec (λ_=>List HF) (e :: ih) ih (Nat.beq (Nat.land f.y e.y) 0)) ih (Nat.beq (Nat.land f.x e.x) 0)) m
def qk (x y:List HF):List HF:=@List.rec _ (λ_=>List HF) y (λ e _ ih=>e :: ih) x
def yu (m:List HF):Bool:=@List.rec _ (λ_=>Bool) false (λ f t ih=>@Bool.rec (λ_=>Bool) ih true (d6 f t)) m
def am7 (m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (yu (s8 f t))) t1) t) m
def xe (m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (am7 (s8 f t))) t2) t1) t) m
def xf (m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ t3 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (xe (s8 f t))) t3) t2) t1) t) m
def yx (m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ t3 _ => @List.rec _ (λ_=>Bool) false (λ_ t4 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (xf (s8 f t))) t4) t3) t2) t1) t) m
def au (xs:List HF):Bool:=@List.rec _ (λ_=>Bool) true (λ_ _ _=>false) xs
def i6 (xs:List HF):Bool:=@List.rec _ (λ_=>Bool) true (λ_ t _=>au t) xs
def ai (xs:List HF):Bool:=@List.rec _ (λ_=>Bool) true (λ_ t _=>i6 t) xs
def i8 (cs:List Cm):Bool->Bool := @List.rec _ (λ_=>Bool->Bool) (λ_=>true) (λ c _ ih s=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (ih true) (i6 c.b)) (ih true) (i6 c.a)) false s) (ih s) (au c.b)) cs
def aw (k:List Cm->Nat)(f:HF)(cs:List Cm):List HF->List HF->List Cm->Nat := @List.rec _ (λ_=>List HF->List HF->List Cm->Nat) (λ S O R=>k (⟨S,O⟩ :: R)) (λ c _ ih S O R=>@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (ih S O (c :: R)) (ih (qk c.a S) (qk c.b O) R) (d6 f c.b)) (@Bool.rec (λ_=>Nat) (ih (qk c.b S) (qk c.a O) R) 0 (d6 f c.b)) (d6 f c.a)) cs
def il (m:List HF):List Cm->Nat := @List.rec _ (λ_=>List Cm->Nat) (λ cs=>@Bool.rec (λ_=>Nat) 2 1 (i8 cs false)) (λ f _ ih cs=>aw ih f cs [f] [] []) m
def az (d:Bool)(o:Nat)(v:List W):List HF->Bool := @List.rec _ (λ_=>List HF->Bool) (λ_=>false) (λ w _ ih m=>(λ u=>@Bool.rec (λ_=>Bool) ((λ f=>@Bool.rec (λ_=>Bool) (ih (f :: m)) true (d6 f m)) (g7 (Nat.add u AA))) (ih m) (Nat.beq u 0)) (Nat.land (we d w) o)) v
def j0 (d:Bool)(o:Nat)(v:List W):List HF := @List.rec _ (λ_=>List HF) [] (λ w _ ih=>(λ u0 => @Bool.rec (λ_=>List HF) (g7 (Nat.add u0 AA) :: ih) (@Bool.rec (λ_=>List HF) ih ((λ u1=>@Bool.rec (λ_=>List HF) (g7 (Nat.add u1 AA) :: ih) ih (Nat.beq u1 0)) (Nat.land w.spN o)) d) (Nat.beq u0 0)) (Nat.land w.sp0 o)) v
def mkX (d:Bool)(o tw2:Nat)(v:List W):List X := @List.rec _ (λ_=>List X) [] (λ w _ ih=>(λ u=>⟨w,w.s,w.p,w.q,u,Nat.beq w.r 0,Nat.beq u 0,Nat.land w.sp0 tw2,Nat.land w.spN tw2⟩ :: ih) (Nat.land (we d w) o)) v
def x5 (x:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w t ih h=>@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (h t) (Nat.beq w.s x)) v
def rm (x y:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w t ih h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (x5 x t h) (Nat.beq w.s y)) (x5 y t h) (Nat.beq w.s x)) v
def bc (o:W)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h [o]) (λ w t ih h=>@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (@Bool.rec (λ_=>Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def cy (o:W)(x:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h [o]) (λ w t ih h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (bc o t h) (Nat.beq w.s x)) (@Bool.rec (λ_=>Bool) (x5 x (w :: t) (λ r=>h (o :: r))) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def cz (o:W)(x y:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h [o]) (λ w t ih h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (cy o x t h) (Nat.beq w.s y)) (cy o y t h) (Nat.beq w.s x)) (@Bool.rec (λ_=>Bool) (rm x y (w :: t) (λ r=>h (o :: r))) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def d7 (f:Nat->Nat->List W->Bool)(g n':Nat)(mk:(List W->Bool)->Bool)(z:Nat):Bool := @Bool.rec (λ_=>Bool) false (st z (λ z=>mk (f n' z))) (Nat.beq (Nat.land z g) g)
def vs (f:Nat->Nat->List W->Bool)(g e n z x y a c':Nat)(oa oc ok2:Bool)(r0:List W):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false ((λ za => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (d7 f g (Nat.succ n) (x5 a r0) (Nat.sub z y)) oa) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (d7 f g (Nat.succ (Nat.succ n)) (λ h=>h r0) (Nat.sub za y)) (Nat.ble (Nat.succ (Nat.succ n)) e)) true (@Bool.rec (λ_=>Bool) false (d7 f g (Nat.succ n) (x5 a r0) (Nat.sub z y)) oa)) true (@Bool.rec (λ_=>Bool) false (x5 c' r0 (f (Nat.succ n) za)) oc)) (Nat.beq (Nat.land za g) g)) (Nat.sub z x)) (Nat.ble (Nat.succ n) e)) true (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (rm a c' r0 (f n z)) ok2) oc) oa)
def mid (f:Nat->Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc ok2:Bool)(s p q x y:Nat):Bool := (λ w=>(λ z0=>(λ zb => @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) ((λ pq=>bc ⟨s,x,y,w,0,p,q,Nat.xor p pq,Nat.xor q pq,Nat.xor p q⟩ v (vs f g e n z0 a.c c.c a.s c.s oa oc ok2)) (Nat.land p q)) false (Nat.beq s m)) false (Nat.beq s 0)) (Nat.beq (Nat.land zb g) g)) (@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub z0 a.c) c.c) (Nat.sub z0 a.c) oc) (@Bool.rec (λ_=>Nat) (Nat.sub z0 c.c) z0 oc) oa)) (Nat.sub (Nat.add z (Nat.land a.c c.c)) w)) (Nat.lor x y)
def vv (thr:Nat)(f:Nat->Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc ok2:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) (mid f m g e n z v a c oa oc ok2 s p q x y) false (Nat.ble s thr)
def yc (u s':Nat):Bool:=@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land u s') u) true (Nat.beq u 0)
def yd (u q':Nat):Bool:=@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land u q') 0) true (Nat.beq u 0)
def f1 (h:W->W->Bool->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:W)(oa oc ok2:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (h a c false true ok2 s p q x y) oc) (h a c true oc ok2 s p q x y) oa
def mi (d:Bool)(h:W->W->Bool->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:X):Bool := (λ ok2 => @Bool.rec (λ_=>Bool) (h a.w c.w (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.q) 0) true a.u0) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.q) 0) true c.u0) ok2 (Nat.lor a.s c.s) (Nat.lor a.p c.p) (Nat.lor a.q c.q) (Nat.land a.w.a c.w.a) (Nat.lor a.w.b c.w.b)) true (h a.w c.w (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.p) a.u) true a.u0) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.p) c.u) true c.u0) ok2 (Nat.land a.s c.s) (Nat.land a.p c.p) (Nat.land a.q c.q) (Nat.lor a.w.a c.w.a) (Nat.land a.w.b c.w.b))) (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.tN c.w.sp0) 0) (Nat.beq (Nat.land a.t0 c.w.spN) 0)) d)
def rc (d:Bool)(f:Nat->Nat->List W->Bool)(m g n' z:Nat)(v:List W)(a c:X):Bool := @Bool.rec (λ_=>Bool) false ((λ z_ac => (λ go => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (go (Nat.lor a.s c.s) (Nat.lor a.p c.p) (Nat.lor a.q c.q) (Nat.land a.w.a c.w.a) (Nat.lor a.w.b c.w.b)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.q) 0) true c.u0)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.q) 0) true a.u0)) true (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (go (Nat.land a.s c.s) (Nat.land a.p c.p) (Nat.land a.q c.q) (Nat.lor a.w.a c.w.a) (Nat.land a.w.b c.w.b)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.p) c.u) true c.u0)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.p) a.u) true a.u0))) (λ sn pn qn x y => (λ w=>(λ z0 => @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (st z0 λ z0=>st sn λ sn=>st x λ x=>st y λ y => (λ pq=>cz ⟨sn,x,y,Nat.lor x y,0,pn,qn,Nat.xor pn pq,Nat.xor qn pq,Nat.xor pn qn⟩ a.s c.s v (f n' z0)) (Nat.land pn qn)) false (Nat.beq sn m)) false (Nat.beq sn 0)) (Nat.beq (Nat.land z0 g) g)) (Nat.sub z_ac w)) (Nat.lor x y))) (Nat.add z (Nat.land a.w.c c.w.c))) (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.tN c.w.sp0) 0) (Nat.beq (Nat.land a.t0 c.w.spN) 0)) d)
def kf (thr:Nat)(d:Bool)(f:Nat->Nat->List W->Bool)(m g n' z:Nat)(v:List W)(a c:X):Bool := @Bool.rec (λ_=>Bool) false ((λ z_ac => (λ go => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (go (Nat.lor a.s c.s) (Nat.lor a.p c.p) (Nat.lor a.q c.q) (Nat.land a.w.a c.w.a) (Nat.lor a.w.b c.w.b)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.q) 0) true c.u0)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.q) 0) true a.u0)) true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (go (Nat.land a.s c.s) (Nat.land a.p c.p) (Nat.land a.q c.q) (Nat.lor a.w.a c.w.a) (Nat.land a.w.b c.w.b)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.p) c.u) true c.u0)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.p) a.u) true a.u0)) false (Nat.ble c.s thr)) false (Nat.ble a.s thr))) (λ sn pn qn x y => @Bool.rec (λ_=>Bool) ((λ w=>(λ z0 => @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) (st z0 λ z0=>st sn λ sn=>st x λ x=>st y λ y => (λ pq=>cz ⟨sn,x,y,Nat.lor x y,0,pn,qn,Nat.xor pn pq,Nat.xor qn pq,Nat.xor pn qn⟩ a.s c.s v (f n' z0)) (Nat.land pn qn)) false (Nat.beq sn m)) (Nat.beq (Nat.land z0 g) g)) (Nat.sub z_ac w)) (Nat.lor x y)) false (Nat.ble sn thr))) (Nat.add z (Nat.land a.w.c c.w.c))) (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.tN c.w.sp0) 0) (Nat.beq (Nat.land a.t0 c.w.spN) 0)) d)
def x6 (p:X->Bool)(xs:List X):Bool:=(@List.rec _ (λ_=>Bool) (false) (λ c _ jh=>(@Bool.rec (λ_=>Bool) (jh) (true) (p c))) (xs))
def ml (h:X->X->Bool)(xs:List X):Bool := (@List.rec _ (λ_=>Bool) (false) (λ a r ih=>(@Bool.rec (λ_=>Bool) (ih) (true) (x6 (h a) r))) (xs))
def kj (q:Nat)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih (x6 (λ c=>@Bool.rec (λ_=>Bool) (h a c) false (Nat.beq c.s q)) xs) (Nat.beq a.s q)) xs
def km (q q':Nat)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih (@List.rec _ (λ_=>Bool) false (λ c _ jh=>@Bool.rec (λ_=>Bool) jh (h a c) (Nat.beq c.s q')) xs) (Nat.beq a.s q)) xs
def fs (xs:List X):List X:=@List.rec _ (λ_=>List X) [] (λ a _ ih=>@Bool.rec (λ_=>List X) (a :: ih) ih a.r0) xs
def gr (h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>List X->Bool) (λ_=>false) (λ a r ih zs=>@Bool.rec (λ_=>Bool) (ih (a :: zs)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih zs) true (x6 (h a) zs)) true (x6 (h a) r)) a.r0) xs []
def pz (h:X->X->Bool)(xs:List X):Bool:=ml h (fs xs)
def vy (f:Nat->Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v r:List W):Bool := (@List.rec _ (λ_=>Bool) (false) (λ a _ ih=>(@Bool.rec (λ_=>Bool) (ih) (true) ((@Bool.rec (λ_=>Bool) ((st (Nat.xor a.s m) (λ s=>(st (Nat.sub z a.c) (λ z=>bc ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0,a.sp1⟩ v (λ v=>(@Bool.rec (λ_=>Bool) ((@Bool.rec (λ_=>Bool) (false) (d7 (f s) g (Nat.succ n) (λ h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((@Bool.rec (λ_=>Bool) (false) (d7 (f s) g n (x5 a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def bh (l:Nat)(v:List W):Nat->Nat->(Nat->Nat->Bool)->Bool := @List.rec _ (λ_=>Nat->Nat->(Nat->Nat->Bool)->Bool) (λ a b k=>k a (Nat.xor l b)) (λ w _ ih a b k=>ih (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k) v
def bw (f:Nat->Nat->Nat->List W->Bool)(l m g e n z q miss o0:Nat)(v r:List W):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false ((λ okRm=>(λ okKp => @Bool.rec (λ_=>Bool) false (st (Nat.xor a.s m) (λ s=>st (Nat.sub z a.c) (λ z1 => bc ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0,a.sp1⟩ v (λ v' => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (d7 (f s) g (Nat.succ n) (λ h=>h v') (Nat.sub z1 a.c)) okKp) true (@Bool.rec (λ_=>Bool) false (d7 (f s) g n (x5 a.s v') z1) okRm))))) (@Bool.rec (λ_=>Bool) okKp true okRm)) (Nat.ble (Nat.succ n) e)) (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))) (Nat.beq (Nat.land a.spN miss) miss)) false (Nat.beq (Nat.succ a.s) q))) r
def yb (f:Nat->Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v:List W):Bool := bh l v 0 0 (λ c0 o0=>bw f l m g e n z q (Nat.xor l c0) o0 v v)
def pos (t:Nat):Bool:=match t with|0=>false|_+1=>true
def e7 (d:Bool)(l:Nat)(v:List W):Nat:=Nat.xor l (tw d l v)
def ab (f:Nat->Nat->List W->Bool)(d:Bool)(m g e n o tw2 z:Nat)(v:List W)(go:(X->X->Bool)->List X->Bool):Bool := @Bool.rec (λ_=>Bool) (go (rc d f m g (Nat.pred n) z v) (mkX d o tw2 v)) ((λ h=>@Bool.rec (λ_=>Bool) (go (mi d (f1 h)) (mkX d o tw2 v)) (go (mi d h) (mkX d o tw2 v)) (Nat.ble (Nat.succ n) e)) (mid f m g e (Nat.pred n) z v)) (Nat.ble n e)
def jc (thr:Nat)(f:Nat->Nat->List W->Bool)(d:Bool)(m g e n o tw2 z:Nat)(v:List W)(go:(X->X->Bool)->List X->Bool):Bool := @Bool.rec (λ_=>Bool) (go (kf thr d f m g (Nat.pred n) z v) (mkX d o tw2 v)) ((λ h=>@Bool.rec (λ_=>Bool) (go (mi d (f1 h)) (mkX d o tw2 v)) (go (mi d h) (mkX d o tw2 v)) (Nat.ble (Nat.succ n) e)) (vv thr f m g e (Nat.pred n) z v)) (Nat.ble n e)
def frz (v:List W):List W := @List.rec _ (λ_=>List W) [] (λ w _ ih=>⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN,w.sp1⟩ :: ih) v
def l0 (v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>@Bool.rec (λ_=>Nat) ih (@Bool.rec (λ_=>Nat) w.s ih (Nat.ble w.s ih)) (Nat.beq w.r 0)) v
def prd (t:Nat)(h:Nat->Bool):Bool:=match t with|0=>false|n+1=>h n
def cv (d:Bool)(l:Nat)(v:List W)(b:Bool):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false b (Nat.beq (yy d v) l)) b d
def g3 (l o:Nat)(w:W):Bool := (λ u=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land u w.s) u)) false (Nat.beq (Nat.land u w.s) 0)) (Nat.land (sp true l w.s) o)
def k8 (l o:Nat)(v:List W):Bool := @List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (g3 l o w)) v
def g5 (l o:Nat)(v:List W):Bool->Bool := @List.rec _ (λ_=>Bool->Bool) (λ_=>false) (λ w _ ih seen=>@Bool.rec (λ_=>Bool) (ih seen) (@Bool.rec (λ_=>Bool) (ih true) true seen) (g3 l o w)) v
def g4 (d:Bool)(l e n:Nat)(v:List W):Bool:=@Bool.rec (λ_=>Bool) false (Nat.beq (yy d v) l) (Nat.ble n e)
def b9 (a b:BV):Bool := @Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land a.g0 b.g0) 0)) false (Nat.beq (Nat.land a.g1 b.g1) 0)) (Nat.beq (Nat.land a.g0 b.g1) 0)) (Nat.beq (Nat.land a.g1 b.g0) 0)
def f6 (f:BV)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ e _ ih => @Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true ih (Nat.beq (Nat.land f.g0 e.g0) 0)) ih (Nat.beq (Nat.land f.g1 e.g1) 0)) (Nat.beq (Nat.land f.g0 e.g1) 0)) (Nat.beq (Nat.land f.g1 e.g0) 0)) m
def aj (m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih=>@Bool.rec (λ_=>Bool) ih true (f6 f t)) m
def bl (f:BV)(m:List BV):List BV := @List.rec _ (λ_=>List BV) [] (λ e _ ih => @Bool.rec (λ_=>List BV) (e :: ih) (@Bool.rec (λ_=>List BV) (e :: ih) (@Bool.rec (λ_=>List BV) (@Bool.rec (λ_=>List BV) (e :: ih) ih (Nat.beq (Nat.land f.g0 e.g0) 0)) ih (Nat.beq (Nat.land f.g1 e.g1) 0)) (Nat.beq (Nat.land f.g0 e.g1) 0)) (Nat.beq (Nat.land f.g1 e.g0) 0)) m
def af7 (m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (aj (bl f t))) t1) t) m
def ld (m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (af7 (bl f t))) t2) t1) t) m
def k9 (x y:List BV):List BV := @List.rec _ (λ_=>List BV) y (λ e _ ih=>e :: ih) x
def gi (k:List CmB->Bool)(f:BV)(cs:List CmB):List BV->List BV->List CmB->Bool := @List.rec _ (λ_=>List BV->List BV->List CmB->Bool) (λ S O R=>k (⟨S,O⟩ :: R)) (λ c _ ih S O R=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih S O (c :: R)) (ih (k9 c.a S) (k9 c.b O) R) (f6 f c.b)) (@Bool.rec (λ_=>Bool) (ih (k9 c.b S) (k9 c.a O) R) false (f6 f c.b)) (f6 f c.a)) cs
def ng (m:List BV):List CmB->Bool := @List.rec _ (λ_=>List CmB->Bool) (λ_=>true) (λ f _ ih cs=>gi ih f cs [f] [] []) m
def m7 (ρ:BV->BV->Bool)(f:BV)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ e _ ih=>@Bool.rec (λ_=>Bool) ih true (ρ f e)) m
def qj (ρ:BV->BV->Bool)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih=>@Bool.rec (λ_=>Bool) ih true (m7 ρ f t)) m
def it (ρ:BV->BV->Bool)(f:BV)(m:List BV):List BV := @List.rec _ (λ_=>List BV) [] (λ e _ ih=>@Bool.rec (λ_=>List BV) ih (e :: ih) (ρ f e)) m
def af8 (ρ:BV->BV->Bool)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (qj ρ (it ρ f t))) t1) t) m
def qp (ρ:BV->BV->Bool)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (af8 ρ (it ρ f t))) t2) t1) t) m
def bv (ρ:BV->BV->Bool)(k:List CmB->Bool)(f:BV)(cs:List CmB):List BV->List BV->List CmB->Bool := @List.rec _ (λ_=>List BV->List BV->List CmB->Bool) (λ S O R=>k (⟨S,O⟩ :: R)) (λ c _ ih S O R=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih S O (c :: R)) (ih (k9 c.a S) (k9 c.b O) R) (m7 ρ f c.b)) (@Bool.rec (λ_=>Bool) (ih (k9 c.b S) (k9 c.a O) R) false (m7 ρ f c.b)) (m7 ρ f c.a)) cs
def ue (ρ:BV->BV->Bool)(m:List BV):List CmB->Bool := @List.rec _ (λ_=>List CmB->Bool) (λ_=>true) (λ f _ ih cs=>bv ρ ih f cs [f] [] []) m
def b6 (o:Nat)(v:List W):Nat->Bool := @List.rec _ (λ_=>Nat->Bool) (λ k=>Nat.beq k 0) (λ w _ ih k=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (Nat.pred k)) true (Nat.beq k 1)) (ih k) (Nat.beq (Nat.land w.spN o) 0)) (ih k) (Nat.beq (Nat.land w.sp0 o) 0)) v
def i5 (o:Nat)(w:W):BV := (λ fp fn=>⟨Nat.lor (Nat.land fp HX) (Nat.land fn HY),Nat.lor (Nat.land fn HX) (Nat.land fp HY)⟩) (Nat.add (Nat.land w.sp0 o) AA) (Nat.add (Nat.land w.spN o) AA)
def c9 (o:Nat)(v:List W):List BV := @List.rec _ (λ_=>List BV) [] (λ w _ ih=>(λ u0=>@Bool.rec (λ_=>List BV) ((λ u1=>@Bool.rec (λ_=>List BV) ((λ fp fn=>⟨Nat.lor (Nat.land fp HX) (Nat.land fn HY),Nat.lor (Nat.land fn HX) (Nat.land fp HY)⟩ :: ih) (Nat.add u0 AA) (Nat.add u1 AA)) ih (Nat.beq u1 0)) (Nat.land w.spN o)) ih (Nat.beq u0 0)) (Nat.land w.sp0 o)) v
def t5 (o:Nat)(v:List W):List HF->Bool := @List.rec _ (λ_=>List HF->Bool) (λ_=>false) (λ w _ ih m => (λ u0=>(λ u1 => @Bool.rec (λ_=>Bool) ((λ f0=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) ((λ f1=>@Bool.rec (λ_=>Bool) (ih (f1 :: f0 :: m)) true (d6 f1 m)) (g7 (Nat.add u1 AA))) (ih (f0 :: m)) (Nat.beq u1 0)) true (d6 f0 m)) (g7 (Nat.add u0 AA))) (@Bool.rec (λ_=>Bool) ((λ f1=>@Bool.rec (λ_=>Bool) (ih (f1 :: m)) true (d6 f1 m)) (g7 (Nat.add u1 AA))) (ih m) (Nat.beq u1 0)) (Nat.beq u0 0)) (Nat.land w.spN o)) (Nat.land w.sp0 o)) v
def z7 (b:BV):BV:=⟨b.g0,b.g1⟩
def yv (m:List BV):List CmB->Bool := @List.rec _ (λ_=>List CmB->Bool) (λ_=>true) (λ f _ ih cs=>bv b9 ih f cs [f] [z7 f] []) m
def yw (a b:BV):Bool:=b9 a b&&b9 a (z7 b)
def V4C (o:Nat)(v:List W)(b:Bool):Bool:=@Bool.rec (λ_=>Bool) false b (yv (c9 o v) [])
def wm (xs:List Nat):Nat->Nat->Nat := @List.rec _ (λ_=>Nat->Nat->Nat) (λ_ b=>b) (λ x _ ih a b=>ih (Nat.lor a x) (Nat.lor b (Nat.land a x))) xs
def xh (xs:List Nat):Nat:=@List.rec _ (λ_=>Nat) 0 (λ x _ ih=>Nat.lor x ih) xs
def wf (v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ w _ ih=>Nat.add w.c ih) v
def r0S (o:Nat)(v:List W):Option (List W) := @List.rec _ (λ_=>Option (List W)) (some []) (λ w _ ih=>Option.rec (motive:=λ_=>Option (List W)) none (λ r=>(λ u=>@Bool.rec (λ_=>Option (List W)) (@Bool.rec (λ_=>Option (List W)) none (some ({w with c:=w.sp0} :: r)) (Nat.beq (Nat.land u w.spN) 0)) (@Bool.rec (λ_=>Option (List W)) (some ({w with c:=w.spN} :: r)) (some (w :: r)) (Nat.beq (Nat.land u w.spN) 0)) (Nat.beq (Nat.land u w.sp0) 0)) (Nat.land w.c o)) ih) v
def mr (o:Nat)(v:List W):List Nat->Bool := @List.rec _ (λ_=>List Nat->Bool) (λ_=>false) (λ w _ ih m=>(λ u=>@Bool.rec (λ_=>Bool) ((λ f=>@Bool.rec (λ_=>Bool) (ih (f :: m)) true (zl f m)) (Nat.add u AA)) (ih m) (Nat.beq u 0)) (Nat.land w.c o)) v
def ps (o:Nat)(v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>@Bool.rec (λ_=>Nat) (Nat.lor (Nat.land w.c o) ih) ih (Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0)) v
def ak8 (o:Nat)(v:List W):Bool := (λ u=>@Bool.rec (λ_=>Bool) (@List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (!Nat.beq (Nat.land (Nat.land w.c o) w.sp0) 0&&ga (Nat.add u AA) (Nat.add (Nat.land w.c o) AA))) v) false (Nat.beq u 0)) (ps o v)
def r0F (l t:Nat)(v:List W)(last:Bool)(k:List W->Bool):Bool := (λ xs=>(λ o=>@Bool.rec (λ_=>Bool) true (Option.rec (motive:=λ_=>Bool) true (λ v'=>@Bool.rec (λ_=>Bool) (k v') (mr o v []||(Nat.beq t 1&&ak8 o v)) (last||Nat.beq (wf v') (wf v))) (r0S o v)) (Nat.beq (xh xs) l)) (Nat.xor l (wm xs 0 0))) (v.map W.c)
def r0G (l t fuel:Nat)(v:List W):Bool := @Nat.rec (λ_=>List W->Bool) (λ v=>r0F l t v true (λ_=>false)) (λ_ ih v=>r0F l t v false ih) fuel v
def pl (v:List W):List W:=v.map (λ w=>{w with c:=Nat.lor w.sp0 w.spN})
def bx (d:Bool)(o:Nat)(v:List W)(F:Nat->Bool):Bool := (λ m=>@Bool.rec (λ_=>Bool) ((λ r=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 1) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) (F 1) (b6 o v 2)) d) (Nat.beq r 1)) false (Nat.beq r 0)) (il m [])) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) (F 1) (b6 o v 2)) d) (ai m)) (j0 d o v)
def l6 (o:Nat)(v:List W)(F:Nat->Bool):Bool := (λ m=>@Bool.rec (λ_=>Bool) ((λ r=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 1) (F 0) (Nat.beq r 1)) false (Nat.beq r 0)) (il m [])) (F 0) (ai m)) (j0 true o v)
def g6 (o:Nat)(v:List W)(F:Nat->Bool):List W->List BV->Bool := @List.rec _ (λ_=>List BV->Bool) (λ bs=>@List.rec _ (λ_=>Bool) (l6 o v F) (λ_ t1 _=>@List.rec _ (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) false (t5 o v [])) (λ_ _ _=>@Bool.rec (λ_=>Bool) (F 1) false (t5 o v [])) t1) bs) (λ w _ ih bs=>(λ u0=>@Bool.rec (λ_=>Bool) ((λ u1=>@Bool.rec (λ_=>Bool) ((λ fp fn=>(λ b=>@List.rec _ (λ_=>Bool) (ih [b]) (λ_ _ _=>@Bool.rec (λ_=>Bool) (ih (b :: bs)) false (f6 b bs)) bs) ⟨Nat.lor (Nat.land fp HX) (Nat.land fn HY),Nat.lor (Nat.land fn HX) (Nat.land fp HY)⟩) (Nat.add u0 AA) (Nat.add u1 AA)) (ih bs) (Nat.beq u1 0)) (Nat.land w.spN o)) (ih bs) (Nat.beq u0 0)) (Nat.land w.sp0 o))
def wi (t l:Nat)(d:Bool)(e n o:Nat)(v:List W)(F:Nat->Bool):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (yx (j0 d o v))) (Nat.ble 6 n)) (Nat.beq (Nat.succ (Nat.succ (Nat.succ (Nat.succ n)))) e)) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (xf (j0 d o v))) (Nat.ble 5 n)) false (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (qp yw (c9 o v)) (d&&b6 o v 4)) (@Bool.rec (λ_=>Bool) false (ld (c9 o v)) (b6 o v 4)) (Nat.beq t 1))) (Nat.ble 4 n)) (Nat.beq (Nat.succ (Nat.succ (Nat.succ n))) e)) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (xe (j0 d o v))) (Nat.ble 4 n)) false (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) true false (ue yw (c9 o v) [])) (d&&b6 o v 3)) (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) true false (ng (c9 o v) [])) (b6 o v 3)) (Nat.beq t 1))) (Nat.ble 3 n)) (Nat.beq (Nat.succ (Nat.succ n)) e)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (bx d o v F) (@Bool.rec (λ_=>Bool) (V4C o v (bx d o v F)) false (t5 o v [])) (d&&b6 o v 1)) (g6 o v F v []) (Nat.beq t 1)) (Nat.beq (Nat.succ n) e)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) false (az d o v [])) (@Bool.rec (λ_=>Bool) (F 0) false (b6 o v 1||r0G l t 4 (pl v))) d) (Nat.beq n e)
def ku (t l e n:Nat)(v:List W)(F:Nat->Nat->Nat->Bool):Bool := @Bool.rec (λ_=>Bool) false ((λ d=>@Bool.rec (λ_=>Bool) (ju l v 0 0 (λ o=>wi t l false e n o v (F o 0))) (jv l v 0 0 0 (λ o tw2=>wi t l true e n o v (F o tw2))) d) (pos t)) (Nat.ble n e)
def gm (d:Bool)(l:Nat)(f:Nat->Nat->Nat->List W->Bool)(m g e n z q:Nat)(v:List W):Bool := @Bool.rec (λ_=>Bool) (yb f l m g e n z q v) (vy (λ q n' z v=>cv true l v (f q n' z v)) l m g e n z q v v) d
def mv (F:Nat->Nat->Nat->Nat->List W->Bool)(l m g k t z n o tw2:Nat)(v:List W)(y:Nat):Bool := @Bool.rec (λ_=>Bool) (prd t (λ s=>(λ v'=>gm (pos s) l (λ q n1 z v=>ku s l (Nat.sub k s) n1 v (λ o1 tw1 y => @Bool.rec (λ_=>Bool) (prd s (λ s=>gm (pos s) l (λ q' n2 z v=>ku s l (Nat.sub (Nat.sub k 1) s) n2 v (λ o2 tw2' y => ab (F (Nat.sub k 3) s) (pos s) m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) n2 o2 tw2' z v (km q q'))) m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) n1 z (Nat.succ q) v)) true (ab (F (Nat.sub k 2) s) (pos s) m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) n1 o1 tw1 z v (kj q)))) m g (Nat.sub (Nat.sub k s) y) n z 0 v') (frz v))) true (ab (F (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v gr)
def a8 (l m g:Nat)(fuel:Nat):Nat->Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->Nat->List W->Bool) (λ k t n _ v=>g4 (pos t) l (Nat.sub (Nat.succ k) t) n v) (λ_ ih k t n z v=>@Bool.rec (λ_=>Bool) (ku t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y=>mv ih l m g k t z n o tw2 v y)) (g4 (pos t) l (Nat.sub (Nat.succ k) t) n v) (Nat.ble n 1)) fuel
def a6 (l m g K:Nat)(fuel:Nat):Nat->Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->Nat->List W->Bool) (λ k t n _ v=>g4 (pos t) l (Nat.sub (Nat.succ k) t) n v) (λ_ ih k t n z v=>@Bool.rec (λ_=>Bool) (ku t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y => @Bool.rec (λ_=>Bool) (mv (a8 l m g K) l m g k t z n o tw2 v y) true (jc (l0 v) (ih (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v pz))) (g4 (pos t) l (Nat.sub (Nat.succ k) t) n v) (Nat.ble n 1)) fuel
end core
lemma bR (c e t:J):(@Bool.rec (λ_=>J) e t c:J)=bif c then t else e:=by cases c<;>rfl
lemma ae (n:ℕ)(f:ℕ->J):st n f=f n:=by cases n<;>rfl
lemma qw (v:Y W):zn v=v.length:=by
 induction v with
 | nil=>rfl
 | cons _ v ih=>change Nat.succ (zn v)=_;rw[ih];rfl
lemma nl (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma no (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma nx (a b:ℕ):Nat.xor a b=a^^^b:=rfl
lemma wl (a b:ℕ):Nat.shiftRight a b=a >>> b:=rfl
lemma c8 (d:J)(l s i:ℕ):(sp d l s).testBit i=(l.testBit i&&c5 NN d s i):=by
 cases d<;>simp[sp,c5,nl,nx,wl,D6] <;>
  cases l.testBit i<;>cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma j9 (d:J)(l i:ℕ)(v:Y W):(cov d l v).testBit i=true ↔ ∃ w∈v,(sp d l w.s).testBit i=true:=by
 induction v with
 | nil=>simp[cov]
 | cons w v ih =>change(Nat.lor (sp d l w.s) (cov d l v)).testBit i=true ↔ _;simp[no,ih]
lemma my (d:J)(l i:ℕ)(v:Y W) : ∀ a b,(n0 d l v a b).testBit i=false -> b.testBit i=false ∧ (∀ w∈v,¬ (a.testBit i=true∧(sp d l w.s).testBit i=true)) ∧ v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)):=by
 induction v with
 | nil=>intro a b h;exact⟨h,by simp,by simp⟩
 | cons w v ih =>
  intro a b h;change(n0 d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)))).testBit i=false at h;obtain⟨hb,ha,hp⟩:=ih _ _ h;simp only[no,nl,D5,A7,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at hb;refine⟨hb.1,?_,C4.2 ⟨λ w' hw' ⟨h1,h2⟩=>?_,hp⟩⟩
  · intro x hx ⟨hax,hsx⟩;simp only[A3] at hx
    rcases hx with rfl|hx
    · rcases hb.2 with h1|h1<;>simp_all
    · exact ha x hx ⟨by simp[no,hax],hsx⟩
  · exact ha w' hw' ⟨by simp[no,h1],h2⟩
lemma wk (d:J)(l i:ℕ)(v:Y W)(h:(tw d l v).testBit i=false) : v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
 (my d l i v 0 0 h).2.2
def y4 (v:List W)(S:Finset ℕ):Prop:=(v.map W.s).Nodup∧(v.map W.s).toFinset=S
lemma y4.mem {v:Y W}{S:I ℕ}(h:y4 v S){x:ℕ}:x∈S ↔ ∃ w∈v,w.s=x:=by rw[<-h.2];simp
lemma y4.inj {v:Y W}{S:I ℕ}(h:y4 v S){w f:W}(j:w∈v)(d:f∈v)(e:w.s=f.s):w=f :=
 List.inj_on_of_nodup_map h.1 j d e
lemma y4.card {v:Y W}{S:I ℕ}(h:y4 v S):S.card=v.length:=by rw[<-h.2,J8 h.1,G4]
lemma w3 {d:J}{l i:ℕ}{v:Y W}{S:I ℕ}(h:y4 v S){w:W}(j:w∈v)(f:(Nat.land (sp d l w.s) (e7 d l v)).testBit i=true):l.testBit i=true∧Uq NN d S w.s i:=by
 simp only[nl,e7,nx,A7,B8,B2,c8] at f;obtain⟨⟨hl,hs⟩,ht⟩:=f;have ht:(tw d l v).testBit i=false:=by simpa[hl] using ht
 refine⟨hl,hs,λ c hc hne=>?_⟩;obtain⟨w',hw',rfl⟩:=h.mem.1 hc;have hp:=wk d l i v ht
 haveI:Std.Symm (λ w w':W=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
  ⟨λ a b h h'=>h h'.symm⟩
 have:=hp.forall j hw' (λ e=>hne (by rw[e]));simp only[c8,hl,hs,C0,true_and] at this;simpa using this
lemma iu {r:Y W}{S:I ℕ}{d:J}{l:ℕ}(k:y4 r S){w:W}(n:w∈r) : ∃ u p,dv d l (e7 d l r) w=u+AA ∧ (∀ i,u.testBit i=true->l.testBit i=true∧Uq NN d S w.s i∧w.s.testBit i=p):=by
 cases d
 · refine⟨Nat.land (sp false l w.s) (e7 false l r),true,rfl,λ i hi=>?_⟩;obtain⟨q1,q2⟩:=w3 k n (d:=false) hi;refine⟨q1,q2,?_⟩;simp only[nl,A7,c8,B2] at hi;have hs:=hi.1.2;revert hs;simp only[c5,cond_false];cases w.s.testBit i<;>simp
 · change ∃ u p,(@Bool.rec (λ_=>ℕ) (ln false l (e7 true l r) w) (ln true l (e7 true l r) w)
      (Nat.beq (Nat.land (sp false l w.s) (e7 true l r)) 0):ℕ)=u+AA∧_
   cases h0:Nat.beq (Nat.land (sp false l w.s) (e7 true l r)) 0
   · refine⟨Nat.land (sp false l w.s) (e7 true l r),true,rfl,λ i hi=>?_⟩;have e:=hi;simp only[nl,A7,c8,B2] at e
     obtain⟨q1,q2⟩:=w3 k n (d:=true) (by
      simp only[nl,A7,c8,B2]
      exact⟨⟨e.1.1,v9 _ e.1.2⟩,e.2⟩)
     refine⟨q1,q2,?_⟩;have hs:=e.1.2;revert hs;simp only[c5,cond_false];cases w.s.testBit i<;>simp
   · refine⟨Nat.land (sp true l w.s) (e7 true l r),false,rfl,λ i hi=>?_⟩;obtain⟨q1,q2⟩:=w3 k n (d:=true) hi;refine⟨q1,q2,?_⟩;have hz:Nat.land (sp false l w.s) (e7 true l r)=0:=A5 h0;by_contra hwt;have j:w.s.testBit i=true:=by cases h:w.s.testBit i<;>simp_all
     have e:=hi;simp only[nl,A7,c8,B2] at e
     have f:(Nat.land (sp false l w.s) (e7 true l r)).testBit i=true:=by simp only[nl,A7,c8,B2];refine⟨⟨e.1.1,?_⟩,e.2⟩;have hs:=e.1.2;revert hs;simp only[c5,cond_true,cond_false,j];cases w.s.testBit (NN+i)<;>simp
     rw[hz] at f;simp at f
def mu : List (ℕ × ℕ):=[(63,76),(76,88),(88,96),(96,104),(104,116),(116,126),(126,134),(134,140),(140,148),(148,161),(161,168),(168,179),(179,189),(189,199),(199,206),(206,217),(217,221),(221,230),(230,244),(244,257),(257,267),(267,276),(276,289),(289,299),(299,308),(308,315),(315,326),(326,340),(340,351),(351,361),(361,369),(369,380),(380,389),(389,398),(398,406),(406,412),(412,419)]
def mw : List (ℕ × ℕ):=[(419,429),(429,440),(440,451),(451,463),(463,474),(474,487),(487,499),(499,513),(513,525),(525,536),(536,550),(550,562),(562,576),(576,588),(588,601),(601,615),(615,627),(627,640),(640,654),(654,670),(670,683),(683,695),(695,708),(708,722),(722,737),(737,750),(750,765)]
def tq (s:ℕ × ℕ):Bool:=decide (s.1< s.2)&&decide (AA % 2 ^ s.2+2 ^ (s.1+1)=2 ^ s.2+AA % 2 ^ s.1) && !AA.testBit s.1&&!AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l7 : mu.all tq=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma l8 : mw.all tq=true:=by decide +kernel
def fm (L:List (ℕ × ℕ)):ℕ:=L.foldr (λ s x=>2 ^ s.2|||x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma af2 : HX=fm mu:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma af3 : HY=fm mw:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wn : HX&&&HY=0:=by decide +kernel
lemma w5 {L:Y (ℕ × ℕ)}{h:ℕ}(d:(fm L).testBit h=true):∃ s∈L,s.2=h:=by
 induction L with
 | nil=>simp[fm] at d
 | cons s L ih =>
  change(2 ^ s.2|||fm L).testBit h=true at d;rw[D5,Nat.testBit_two_pow,F1] at d
  rcases d with d|d
  · exact⟨s,by simp,by simpa using d⟩
  · obtain⟨s',hs',e⟩:=ih d;exact⟨s',by simp[hs'],e⟩
lemma am5 {u A p h:ℕ}(v:p< h)(n:A % 2 ^ h+2 ^ (p+1)=2 ^ h+A % 2 ^ p)(d:A.testBit h=false)(f:u.testBit h=false)(j:u.testBit p=false)(k:(u+A).testBit h=true) : ∃ i,p< i∧i< h∧u.testBit i=true:=by
 by_contra hno;push Not at hno
 have e1:u % 2 ^ h=u % 2 ^ p:=by
  apply B1;intro i;simp only[J3]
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
  rw[this,H8 _ e];simp
 have b1:(u / 2 ^ h).testBit 0=false:=by rw[<-f,K4];simp
 have b2:(A / 2 ^ h).testBit 0=false:=by rw[<-d,K4];simp
 rw[e2] at k;simp[Nat.testBit_zero] at k b1 b2;omega
def am2 (L:List (ℕ × ℕ))(i j:ℕ):Prop:=∃ s∈L,s.1< i∧i< s.2∧s.1< j∧j< s.2
def fk (l s:ℕ):Prop:=(∀ i j,am2 mu i j->l.testBit i=true->l.testBit j=true->s.testBit i=s.testBit j) ∧ (∀ i j,am2 mw i j->l.testBit i=true->l.testBit j=true->s.testBit (NN+i)=s.testBit (NN+j))
lemma d4 {L:Y (ℕ × ℕ)}(e:L.all tq=true){u:ℕ}(d:∀ i,u.testBit i=true->AA.testBit i=true){s:ℕ × ℕ}(f:s∈L)(hb:(u+AA).testBit s.2=true):∃ i,s.1< i∧i< s.2∧u.testBit i=true:=by
 have h:=E7.1 e s f;simp only[tq,B2,G3,F6] at h;refine am5 h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
 · by_contra hc;have:=d _ (by simpa using hc);rw[h.2] at this;simp at this
 · by_contra hc;have:=d _ (by simpa using hc);rw[h.1.2] at this;simp at this
lemma gb (a b:ℕ):ga a b=ga b a:=by
 have h1:Nat.land (Nat.land a HX) b=Nat.land (Nat.land b HX) a:=by apply B1;intro i;simp only[nl,A7];cases a.testBit i<;>cases b.testBit i<;>cases HX.testBit i<;>rfl
 have h2:Nat.land a b=Nat.land b a:=F8 a b;simp only[ga,h1,h2]
lemma bp {f e:ℕ}(h:ga f e=true) : (∃ s∈mu,f.testBit s.2=true∧e.testBit s.2=true)∧(∃ s∈mw,f.testBit s.2=true∧e.testBit s.2=true):=by
 have d:∀ H,Nat.beq (Nat.land (Nat.land f e) H) 0=false->∃ i,f.testBit i=true∧e.testBit i=true∧H.testBit i=true:=by
  intro H hH;have n:(f&&&e&&&H)≠0:=λ h0=>by rw[nl,nl,h0] at hH;simp at hH
  obtain⟨i,hi⟩:=E2 n;simp at hi;exact⟨i,hi.1.1,hi.1.2,hi.2⟩
 have k:Nat.land (Nat.land f HX) e=Nat.land (Nat.land f e) HX:=by apply B1;intro i;simp only[nl,A7];cases f.testBit i<;>cases e.testBit i<;>cases HX.testBit i<;>rfl
 simp only[ga,k,bR] at h
 cases h1:Nat.beq (Nat.land (Nat.land f e) HX) 0 with
 | true=>rw[h1] at h;simp only[cond_true,F9] at h
 | false =>
  cases h2:Nat.beq (Nat.land (Nat.land f e) HY) 0 with
  | true=>rw[h1,h2] at h;simp only[cond_true,cond_false,F9] at h
  | false =>obtain⟨i,a1,a2,a3⟩:=d _ h1;obtain⟨j,b1,b2,b3⟩:=d _ h2;rw[af2] at a3;rw[af3] at b3;obtain⟨s,hs,rfl⟩:=w5 a3;obtain⟨s',hs',rfl⟩:=w5 b3;exact⟨⟨s,hs,a1,a2⟩,⟨s',hs',b1,b2⟩⟩
lemma pg {f:ℕ}{m:Y ℕ}(h:∀ e∈m,ga f e=false):zl f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>change(@Bool.rec (λ_=>J) (zl f m) true (ga f e):J)=false;rw[bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
lemma Live.pos {m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):0< S.card:=by
 cases h with
 | stop=>simp
 | un=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
 | bi=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n:ℕ)(f:ℕ->ℕ):ℕ:=∑ j∈Finset.range n,f j*2 ^ (5*j)
lemma fe (n:ℕ)(f:ℕ->ℕ):pk (n+1) f=2 ^ (5*n)*f n+pk n f:=by rw[pk,Finset.sum_range_succ,<-pk];ring
lemma af9 {n:ℕ}{f:ℕ->ℕ}(h:∀ j< n,f j< 32):pk n f< 2 ^ (5*n):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>have:=ih (λ j hj=>h j (by omega));have h2:=h n (by omega);rw[fe,show 5*(n+1)=5*n+5 by ring,pow_add];have:2 ^ (5*n)*f n≤ 2 ^ (5*n)*31:=Nat.mul_le_mul_left _ (by omega);omega
lemma qf (n:ℕ)(f g:ℕ->ℕ):pk n f+pk n g=pk n (λ j=>f j+g j):=by simp[pk,<-Finset.sum_add_distrib,add_mul]
lemma j6 {n:ℕ}{f g:ℕ->ℕ}(h:∀ j< n,f j=g j):pk n f=pk n g :=
 Finset.sum_congr rfl λ j hj=>by rw[h j (by simpa using hj)]
lemma x3 {n:ℕ}{f g:ℕ->ℕ}(h:∀ j< n,g j≤ f j):pk n f - pk n g=pk n (λ j=>f j - g j):=by
 have:pk n (λ j=>f j - g j)+pk n g=pk n f:=by rw[qf];exact j6 λ j hj=>Nat.sub_add_cancel (h j hj)
 omega
lemma mn {n:ℕ}{f:ℕ->ℕ}(h:∀ j< n,16≤ f j∧f j< 32) : pk n f&&&pk n (λ_=>16)=pk n (λ_=>16):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>
  have ih:=ih (λ j hj=>h j (by omega));have h1:pk n f< 2 ^ (5*n):=af9 λ j hj=>(h j (by omega)).2;have h2:pk n (λ_=>16)< 2 ^ (5*n):=af9 λ_ _=>by omega
  have h3:f n&&&16=16:=by
   obtain⟨a,b⟩:=h n (by omega);generalize f n=x at *
   interval_cases x<;>rfl
  rw[fe,fe];apply B1;intro i;rw[A7,H8 _ h1,H8 _ h2]
  split_ifs with hi
  · rw[<-A7,ih]
  · rw[<-A7,h3]
def gg (n x:ℕ):Prop:=∀ i,x.testBit i=true->i % 5=0∧i / 5< n
lemma ag0 {n:ℕ}:∀ {x:ℕ},gg n x->x=pk n (λ j=>(x.testBit (5*j)).toNat):=by
 induction n with
 | zero =>intro x h;simp only[pk,Finset.range_zero,Finset.sum_empty];apply B1;intro i;by_contra hc;have:=h i (by simpa using hc);omega
 | succ n ih =>
  intro x h
  have hm:gg n (x % 2 ^ (5*n)):=by intro i hi;simp only[J3,B2,G3] at hi;exact⟨(h i hi.2).1,by omega⟩
  have e:=ih hm
  have hd:x / 2 ^ (5*n)=(x.testBit (5*n)).toNat:=by
   apply B1;intro i;rw[K4]
   cases i with
   | zero=>cases hb:x.testBit (5*n)<;>simp[hb]
   | succ i =>
    have e1:x.testBit (i+1+5*n)=false:=by by_contra hc;have:=h _ (by simpa using hc);omega
    rw[e1]
    cases x.testBit (5*n)<;>simp[Nat.testBit_succ]
  rw[fe,<-hd]
  have e2:pk n (λ j=>(x.testBit (5*j)).toNat)=x % 2 ^ (5*n):=by
   conv_rhs=>rw[e]
   refine j6 λ j hj=>?_;rw[J3];simp[show 5*j< 5*n by omega]
  rw[e2];exact(Nat.div_add_mod x _).symm
lemma gh {n x y:ℕ}(d:gg n x):gg n (x&&&y):=λ i hi=>d i (by simp at hi;exact hi.1)
lemma kd {n x y:ℕ}(d:gg n x)(e:gg n y):gg n (x|||y):=λ i hi=>by
 simp at hi;exact hi.elim (d i) (e i)
def fl (w:W)(j:ℕ):ℕ:=(w.c.testBit (5*j)).toNat
lemma m6 (w:W)(j:ℕ):fl w j≤ 1:=by unfold fl;cases w.c.testBit (5*j)<;>simp
def cnt (v:List W)(j:ℕ):ℕ:=(v.map (λ w=>fl w j)).sum
lemma i9 (w:W)(v:Y W)(j:ℕ):cnt (w :: v) j=fl w j+cnt v j:=by simp[cnt]
lemma j8 {v d:Y W}(h:v.Perm d)(j:ℕ):cnt v j=cnt d j:=(h.map _).sum_eq
structure WOk (P:List ℕ) (w:W):Prop where
 pa:gg P.length w.a
 pb:gg P.length w.b
 ec:w.c=w.a|||w.b
 ca:∀ j< P.length,w.a.testBit (5*j)=true->w.s&&&P.getD j 0=0
 cb:∀ j< P.length,w.b.testBit (5*j)=true->w.s&&&P.getD j 0=P.getD j 0
lemma WOk.pc {P:Y ℕ}{w:W}(h:WOk P w):gg P.length w.c:=by rw[h.ec];exact kd h.pa h.pb
lemma WOk.cst {P:Y ℕ}{w:W}(h:WOk P w){j:ℕ}(e:j< P.length)(d:w.c.testBit (5*j)=true) : n9 (P.getD j 0) w.s:=by rw[h.ec,D5,F1] at d;exact d.elim (λ h1=>A9 (h.ca j e h1)) (λ h1=>A8 (h.cb j e h1))
def Cl (P:List ℕ)(T k:ℕ)(b:ℕ->ℕ)(u:ℕ)(S:Finset ℕ):Prop:=∀ j< P.length,∀ q,q+b j< k -> ¬ SolB (P.getD j 0) (T&&&P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure SpOk (l:ℕ) (w:W):Prop where
 ep:w.p=Nat.land w.s l
 eq:w.q=Nat.land (Nat.shiftRight w.s NN) l
 es0:w.sp0=sp false l w.s
 esN:w.spN=Nat.xor w.q (Nat.land w.p w.q)
 es1:w.sp1=Nat.xor w.p w.q
lemma vw (l s a b c r:ℕ):SpOk l (xu l s a b c r):=by
 refine⟨rfl,rfl,?_,rfl,rfl⟩;apply B1;intro i;simp only[xu,c8,nl,nx,wl,B8,A7,D6]
 cases l.testBit i
 · simp
 · simp only[B7,C0,c5,B4]
   cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma gy {l:ℕ}{w:W}(h:SpOk l w)(d:J):we d w=sp d l w.s:=by
 cases d
 · exact h.es0
 · apply B1;intro i;change w.sp1.testBit i=(sp true l w.s).testBit i;rw[h.es1,h.ep,h.eq];simp only[c8,nl,nx,wl,B8,A7,D6]
   cases l.testBit i
   · simp
   · simp only[B7,C0,c5,B3]
lemma jw {d:J}{l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w):yy d v=cov d l v:=by
 induction v with
 | nil=>rfl
 | cons w v ih =>change Nat.lor (we d w) (yy d v)=Nat.lor (sp d l w.s) (cov d l v);rw[gy (e w (by simp)),ih (λ u hu=>e u (by simp[hu]))]
def af (v:List W):ℕ->ℕ->ℕ->ℕ := @List.rec _ (λ_=>ℕ->ℕ->ℕ->ℕ) (λ_ b c3=>Nat.xor b c3) (λ w _ ih a b c3=>ih (Nat.lor a w.sp1) (Nat.lor b (Nat.land a w.sp1)) (Nat.lor c3 (Nat.land b w.sp1))) v
def g8 (d:Bool)(v:List W):ℕ:=bif d then af v 0 0 0 else 0
lemma nj {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w) : ∀ a b k,ju l v a b k=@Bool.rec (λ_=>J) false (k (Nat.xor l (n0 false l v a b))) (Nat.beq (Nat.lor a (cov false l v)) l):=by
 induction v with
 | nil=>intro a b k;change @Bool.rec (λ_=>J) false (k (Nat.xor l b)) (Nat.beq a l)=_;rw[show Nat.lor a (cov false l [])=a from Nat.or_zero a];rfl
 | cons w v ih =>intro a b k;change ju l v (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k=_;rw[(d w (by simp)).es0,ih (λ u hu=>d u (by simp[hu]))];change @Bool.rec (λ_=>J) false (k (Nat.xor l (n0 false l (w :: v) a b))) (Nat.beq (Nat.lor (Nat.lor a (sp false l w.s)) (cov false l v)) l)=_;rw[show Nat.lor (Nat.lor a (sp false l w.s)) (cov false l v)=Nat.lor a (Nat.lor (sp false l w.s) (cov false l v)) from Nat.or_assoc _ _ _];rfl
lemma nm {l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : ∀ a b c3 k,jv l v a b c3 k=@Bool.rec (λ_=>J) false (k (Nat.xor l (n0 true l v a b)) (af v a b c3)) (Nat.beq (Nat.lor a (cov true l v)) l):=by
 induction v with
 | nil=>intro a b c3 k;change @Bool.rec (λ_=>J) false (k (Nat.xor l b) (Nat.xor b c3)) (Nat.beq a l)=_;rw[show Nat.lor a (cov true l [])=a from Nat.or_zero a];rfl
 | cons w v ih =>intro a b c3 k;have hw:w.sp1=sp true l w.s:=gy (d:=true) (e w (by simp));change jv l v (Nat.lor a w.sp1) (Nat.lor b (Nat.land a w.sp1)) (Nat.lor c3 (Nat.land b w.sp1)) k=_;rw[ih (λ u hu=>e u (by simp[hu]))];change @Bool.rec (λ_=>J) false (k (Nat.xor l (n0 true l v (Nat.lor a w.sp1) (Nat.lor b (Nat.land a w.sp1)))) (af (w :: v) a b c3)) (Nat.beq (Nat.lor (Nat.lor a w.sp1) (cov true l v)) l)=_;rw[hw];change @Bool.rec (λ_=>J) false (k (Nat.xor l (n0 true l (w :: v) a b)) (af (w :: v) a b c3)) (Nat.beq (Nat.lor (Nat.lor a (sp true l w.s)) (cov true l v)) l)=_;rw[show Nat.lor (Nat.lor a (sp true l w.s)) (cov true l v)=Nat.lor a (Nat.lor (sp true l w.s) (cov true l v)) from Nat.or_assoc _ _ _];rfl
def st3 (k:ℕ):Bool × Bool × Bool:=match k with|0=>(false,false,false)|1=>(true,false,false)|2=>(true,true,false)|_=>(true,true,true)
lemma wj (i:ℕ)(v:Y W):∀ k a b c3,(a.testBit i,b.testBit i,c3.testBit i)=st3 k -> (af v a b c3).testBit i=decide (k+(v.filter (λ w=>w.sp1.testBit i)).length=2):=by
 induction v with
 | nil =>intro k a b c3 h;change(Nat.xor b c3).testBit i=decide (k+0=2);rw[nx,B8];rcases k with _|_|_|k<;>simp_all[st3]
 | cons w v ih =>
  intro k a b c3 h;change(af v (Nat.lor a w.sp1) (Nat.lor b (Nat.land a w.sp1)) (Nat.lor c3 (Nat.land b w.sp1))).testBit i=_;rw[D1]
  cases hw:w.sp1.testBit i with
  | false =>
   have h':((Nat.lor a w.sp1).testBit i,(Nat.lor b (Nat.land a w.sp1)).testBit i,(Nat.lor c3 (Nat.land b w.sp1)).testBit i)=st3 k:=by simp only[no,nl,D5,A7,hw,Bool.and_false,Bool.or_false];exact h
   simpa[hw] using ih k _ _ _ h'
  | true =>
   have h':((Nat.lor a w.sp1).testBit i,(Nat.lor b (Nat.land a w.sp1)).testBit i,(Nat.lor c3 (Nat.land b w.sp1)).testBit i)=st3 (k+1):=by
    simp only[no,nl,D5,A7,hw,B7,Bool.or_true]
    rcases k with _|_|_|k<;>simp_all[st3]
   have:=ih (k+1) _ _ _ h';simp only[hw,ite_true,G9] at this⊢;rwa[show k+((v.filter (λ w=>w.sp1.testBit i)).length+1)=k+1+(v.filter (λ w=>w.sp1.testBit i)).length by omega]
lemma ae9 {v:Y W}{i:ℕ}(h:(af v 0 0 0).testBit i=true):(v.filter (λ w=>w.sp1.testBit i)).length=2:=by have:=wj i v 0 0 0 0 (by simp[st3]);rw[h] at this;simpa using this.symm
lemma yn {l m:ℕ}{w:W}(e:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true)(h:SpOk l w) : w.spN=sp false l (w.s^^^m):=by
 rw[h.esN,h.ep,h.eq];apply B1;intro i;simp only[nl,nx,wl,B8,A7,D6,c8]
 cases d:l.testBit i
 · simp
 · obtain⟨f,j⟩:=e i d;simp only[d,C0,B7,c5,B4,B8,f,j]
   cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
structure StOk (P:List ℕ) (T l k t z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:y4 v S
 wok:∀ w∈v,WOk P w
 good:∀ w∈v,fk l w.s
 spok:∀ w∈v,SpOk l w
 bud:∃ b:ℕ->ℕ,(∀ j< P.length,b j≤ 15)∧Cl P T k b t S∧z=pk P.length (λ j=>16+b j - cnt v j)
structure Ctx (P:List ℕ) (l m g T:ℕ):Prop where
 lg:∀ i,l.testBit i=true->Lg NN m T i∧AA.testBit i=true
 hP:∀ j< P.length,P.getD j 0&&&m=P.getD j 0∧T&&&P.getD j 0≠0∧T&&&P.getD j 0≠P.getD j 0
 hg:g=pk P.length (λ_=>16)
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma am {k n t:ℕ}{v:Y W}{S:I ℕ}{b:ℕ->ℕ}(d:y4 v S)(f:∀ w∈v,WOk P w)(z:Cl P T k b t S)(hm:Min R m T n t S)(hk:n≤ k):∀ j< P.length,cnt v j≤ b j:=by
 intro j hj;obtain⟨p1,p2,p3⟩:=X.hP j hj;obtain⟨q,hq,hs⟩:=hm.const p1 p2 p3;have h0:¬ q+b j< k:=λ h=>z j hj q h hs
 have:cnt v j≤ (S.filter (n9 (P.getD j 0))).card:=by
  have e:cnt v j=(v.filter (λ w=>w.c.testBit (5*j))).length:=by
   clear d f
   induction v with
   | nil=>rfl
   | cons w v ih =>
    rw[i9,ih,D1,fl]
    cases w.c.testBit (5*j)<;>simp;omega
  rw[e,<-G4 W.s,<-J8 (d.1.sublist (E6.map _))];apply G7;intro x hx;simp only[F4,D9,C3] at hx;obtain⟨w,⟨h1,h2⟩,rfl⟩:=hx;rw[Finset.mem_filter];exact⟨d.mem.2 ⟨w,h1,rfl⟩,(f w h1).cst hj h2⟩
 omega
lemma xp {k f t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S)(n:Min R m T f t S)(h:f≤ k) : Nat.beq (Nat.land z g) g=true:=by
 obtain⟨b,hb,hc,hz⟩:=e.bud;have d:=am X e.rep e.wok hc n h;rw[nl,hz,X.hg,mn];· simp
 intro j hj;have:=hb j hj;have:=d j hj;omega
lemma g9 {f:ℕ->ℕ->Y W->J}{n z t k e:ℕ}{r:Y W}{S:I ℕ}{j:(Y W->J)->J}(d:∀ h,j h=h r)(hr:StOk P T l k t z r S)(hm:Min R m T e t S)(v:e≤ k)(h:d7 f g n j z=false):f n z r=false:=by simp only[d7,bR,ae,xp X hr hm v,cond_true,d] at h;exact h
end sound
lemma di (x:ℕ){v:Y W}(j:(v.map W.s).Nodup):∀ h,x5 x v h=h (v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s x))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h;simp only[B9,C7] at j;change(@Bool.rec (λ_=>J) (x5 x v (λ r=>h (w :: r))) (h v) (Nat.beq w.s x):J)=_;rw[bR,D1]
  cases k:Nat.beq w.s x with
  | false=>simp[ih j.2]
  | true =>
   have d:=A5 k
   have hf:v.filter (λ u=>!Nat.beq u.s x)=v:=List.filter_eq_self.2 λ u hu=>by
    have f:u.s≠x:=λ e=>j.1 (by rw[d,<-e];exact D0 hu);simp[C1.2 λ h0=>f (A5 h0)]
   simp[hf]
lemma an7 (x y:ℕ){v:Y W}(f:(v.map W.s).Nodup):∀ h,rm x y v h=h (v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s y))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h;simp only[B9,C7] at f;change(@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (rm x y v (λ r=>h (w :: r))) (x5 x v h) (Nat.beq w.s y)) (x5 y v h) (Nat.beq w.s x):J)=_;rw[bR,bR,D1]
  cases n:Nat.beq w.s x with
  | true =>have j:=A5 n;simp only[Bool.true_or,J6,B3,di y f.2];congr 1;apply List.filter_congr;intro u hu;have d:u.s≠x:=λ e=>f.1 (by rw[j,<-e];exact D0 hu);simp[C1.2 λ h0=>d (A5 h0)]
  | false =>
   cases z:Nat.beq w.s y with
   | true =>have k:=A5 z;simp only[Bool.false_or,J6,B4,B3,di x f.2];congr 1;apply List.filter_congr;intro u hu;have d:u.s≠y:=λ e=>f.1 (by rw[k,<-e];exact D0 hu);simp[C1.2 λ h0=>d (A5 h0)]
   | false=>simp[ih f.2]
lemma v7 (o:W)(x:ℕ)(n:o.s≠x){v:Y W}(f:(v.map W.s).Nodup)(j:∀ w∈v,w.s≠o.s) : ∀ h,cy o x v h=bc o v (λ r0=>x5 x r0 h):=by
 have d:Nat.beq o.s x=false:=C1.2 λ h0=>n (A5 h0)
 induction v with
 | nil=>intro h;change h [o]=@Bool.rec (λ_=>J) (h [o]) (h []) (Nat.beq o.s x);rw[d]
 | cons w t ih =>
  intro h;simp only[B9,C7] at f;have e:∀ u∈t,u.s≠o.s:=λ u hu=>j u (by simp[hu])
  change @Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J) (cy o x t (λ r=>h (w :: r))) (bc o t h) (Nat.beq w.s x))
   (@Bool.rec (λ_=>J) (x5 x (w :: t) (λ r=>h (o :: r))) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) =
   @Bool.rec (λ_=>J)
    (bc o t (λ r=>@Bool.rec (λ_=>J) (x5 x r (λ r'=>h (w :: r'))) (h r) (Nat.beq w.s x)))
    (@Bool.rec (λ_=>J) (x5 x (o :: w :: t) h) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)
  cases Nat.ble w.s o.s with
  | false =>
   cases k:Nat.beq w.s x with
   | false=>exact ih f.2 e _
   | true=>rfl
  | true =>
   cases Nat.beq o.s w.s
   · change x5 x (w :: t) (λ r=>h (o :: r))=@Bool.rec (λ_=>J) (x5 x (w :: t) (λ r=>h (o :: r))) (h (w :: t)) (Nat.beq o.s x);rw[d]
   · rfl
lemma iz (o:W)(x y:ℕ)(k:o.s≠x)(n:o.s≠y){v:Y W}(j:(v.map W.s).Nodup)(z:∀ w∈v,w.s≠o.s) : ∀ h,cz o x y v h=bc o v (λ r0=>rm x y r0 h):=by
 have e:Nat.beq o.s x=false:=C1.2 λ h0=>k (A5 h0);have f:Nat.beq o.s y=false:=C1.2 λ h0=>n (A5 h0)
 induction v with
 | nil =>intro h;change h [o]=@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (h [o]) (h []) (Nat.beq o.s y)) (h []) (Nat.beq o.s x);rw[e,f]
 | cons w t ih =>
  intro h;simp only[B9,C7] at j;have d:∀ u∈t,u.s≠o.s:=λ u hu=>z u (by simp[hu])
  change @Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (cz o x y t (λ r=>h (w :: r))) (cy o x t h) (Nat.beq w.s y)) (cy o y t h) (Nat.beq w.s x))
   (@Bool.rec (λ_=>J) (rm x y (w :: t) (λ r=>h (o :: r))) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) =
   @Bool.rec (λ_=>J)
    (bc o t (λ r=>@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (rm x y r (λ r'=>h (w :: r'))) (x5 x r h) (Nat.beq w.s y)) (x5 y r h) (Nat.beq w.s x)))
    (@Bool.rec (λ_=>J) (rm x y (o :: w :: t) h) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)
  cases Nat.ble w.s o.s with
  | false =>
   cases Nat.beq w.s x with
   | true=>exact v7 o y n j.2 d _
   | false =>
    cases Nat.beq w.s y with
    | true=>exact v7 o x k j.2 d _
    | false=>exact ih j.2 d _
  | true =>
   cases Nat.beq o.s w.s
   · change rm x y (w :: t) (λ r=>h (o :: r))=@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (rm x y (w :: t) (λ r=>h (o :: r))) (x5 x (w :: t) h) (Nat.beq o.s y)) (x5 y (w :: t) h) (Nat.beq o.s x);rw[e,f]
   · rfl
lemma gf (o:W)(v:Y W)(d:∀ w∈v,w.s≠o.s):∃ r:Y W,r.Perm (o :: v)∧∀ h,bc o v h=h r:=by
 induction v with
 | nil=>exact⟨[o],List.Perm.refl _,λ h=>rfl⟩
 | cons w v ih =>
  obtain⟨r,hp,hr⟩:=ih λ w' hw'=>d w' (by simp[hw'])
  have e:∀ h,bc o (w :: v) h=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else bc o v (λ r=>h (w :: r)):=by
   intro h
   change(@Bool.rec (λ_=>J) (bc o v (λ r=>h (w :: r)))
    (@Bool.rec (λ_=>J) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s):J)=_
   rw[bR,bR]
  cases hb:Nat.ble w.s o.s with
  | true =>refine⟨o :: w :: v,List.Perm.refl _,λ h=>?_⟩;have:Nat.beq o.s w.s=false:=C1.2 λ h=>d w (by simp) (A5 h).symm;rw[e,hb,this];rfl
  | false =>refine⟨w :: r,(List.Perm.cons w hp).trans (List.Perm.swap _ _ _),λ h=>?_⟩;rw[e,hb,hr];rfl
lemma f4 {v:Y W}(j:(v.map W.s).Nodup){a:W}(d:a∈v) : (a :: v.filter (λ w=>!Nat.beq w.s a.s)).Perm v:=by
 induction v with
 | nil=>simp at d
 | cons w v ih =>
  simp only[B9,C7,D9,not_exists,not_and] at j;have f:∀ x y:ℕ,x≠y->Nat.beq x y=false:=λ x y h=>C1.2 λ h'=>h (A5 h');simp only[A3] at d
  rcases d with rfl|d
  · have:v.filter (λ w=>!Nat.beq w.s a.s)=v:=by
     rw[List.filter_eq_self];intro w' hw';rw[f _ _ (j.1 w' hw')];rfl
    rw[D1,this];simp
  · rw[D1,f w.s a.s (λ e=>j.1 a d e.symm)];simp only[C2,if_true];exact(List.Perm.swap _ _ _).trans ((ih j.2 d).cons w)
lemma yz {v:Y W}{x y:ℕ}:v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s y)) = (v.filter (λ w=>!Nat.beq w.s x)).filter (λ w=>!Nat.beq w.s y):=by rw[List.filter_filter];congr 1;funext w;cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>rfl
lemma ew {v:Y W}{x:ℕ}:v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s x))=v.filter (λ w=>!Nat.beq w.s x):=by congr 1;funext w;cases Nat.beq w.s x<;>rfl
inductive Shape (o a c:W) (v:List W):Bool->Bool->List W->Prop
 | ff {r}:(a :: c :: r).Perm (o :: v)->Shape o a c v false false r
 | tf {r}:(c :: r).Perm (o :: v)->Shape o a c v true false r
 | ft {r}:(a :: r).Perm (o :: v)->Shape o a c v false true r
 | tt {r}:r.Perm (o :: v)->Shape o a c v true true r
lemma Shape.cnt {o a c:W}{v r:Y W}{ka d:J}(h:Shape o a c v ka d r)(j:ℕ) : cnt r j+(bif ka then 0 else fl a j)+(bif d then 0 else fl c j)=fl o j+cnt v j:=by
 cases h with
 | ff h=>have:=j8 h j;simp only[i9] at this;simp;omega
 | tf h=>have:=j8 h j;simp only[i9] at this;simp;omega
 | ft h=>have:=j8 h j;simp only[i9] at this;simp;omega
 | tt h=>have:=j8 h j;simp only[i9] at this;simp;omega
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
lemma Shape.rep {o a c:W}{v r:Y W}{ka kc:J}(h:Shape o a c v ka kc r){S S':I ℕ}(hr:y4 v S)(ha:a∈v)(hc:c∈v)(h2:a.s≠c.s)(ho:o.s∉S)(n:∀ x,x∈S' ↔ x=o.s∨(x∈S∧(x=a.s->ka=true)∧(x=c.s->kc=true))):y4 r S':=by
 have d:((o :: v).map W.s).Nodup:=by simp only[B9,C7];refine⟨λ hm=>ho ?_,hr.1⟩;rw[<-hr.2];simpa using hm
 have f:∀ x,x∈v.map W.s ↔ x∈S:=λ x=>by rw[<-hr.2];simp
 have hm:∀ x,x∈(o :: v).map W.s ↔ x=o.s∨x∈S:=λ x=>by simp only[B9,A3,f]
 have z:=(f a.s).1 (D0 ha);have h0:=(f c.s).1 (D0 hc);have j:a.s≠o.s:=λ e=>ho (e ▸ z);have k:c.s≠o.s:=λ e=>ho (e ▸ h0)
 cases h with
 | ff h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[B9,C7,A3,not_or] at hn;refine⟨hn.2.2,J5 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[B9,A3] at hx;rw[F4,n];constructor
  · intro h1;have n1:x≠a.s:=λ e=>hn.1.2 (e ▸ h1);have n2:x≠c.s:=λ e=>hn.2.1 (e ▸ h1)
    rcases hx.1 (A8 (A8 h1)) with e|e
    · exact A9 e
    · exact A8 ⟨e,λ e=>absurd e n1,λ e=>absurd e n2⟩
  · rintro (e|⟨e,f1,f2⟩)
    · rcases hx.2 (A9 e) with e'|e'|e'
      · exact absurd (e'.symm.trans e) j
      · exact absurd (e'.symm.trans e) k
      · exact e'
    · rcases hx.2 (A8 e) with e'|e'|e'
      · exact absurd (f1 e') (by simp)
      · exact absurd (f2 e') (by simp)
      · exact e'
 | tf h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[B9,C7] at hn;refine⟨hn.2,J5 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[B9,A3] at hx;rw[F4,n];constructor
  · intro h1;have n2:x≠c.s:=λ e=>hn.1 (e ▸ h1)
    rcases hx.1 (A8 h1) with e|e
    · exact A9 e
    · exact A8 ⟨e,λ_=>rfl,λ e=>absurd e n2⟩
  · rintro (e|⟨e,f1,f2⟩)
    · exact(hx.2 (A9 e)).resolve_left λ e'=>k (e'.symm.trans e)
    · exact(hx.2 (A8 e)).resolve_left λ e'=>by simpa using f2 e'
 | ft h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[B9,C7] at hn;refine⟨hn.2,J5 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[B9,A3] at hx;rw[F4,n];constructor
  · intro h1;have n2:x≠a.s:=λ e=>hn.1 (e ▸ h1)
    rcases hx.1 (A8 h1) with e|e
    · exact A9 e
    · exact A8 ⟨e,λ e=>absurd e n2,λ_=>rfl⟩
  · rintro (e|⟨e,f1,f2⟩)
    · exact(hx.2 (A9 e)).resolve_left λ e'=>j (e'.symm.trans e)
    · exact(hx.2 (A8 e)).resolve_left λ e'=>by simpa using f1 e'
 | tt h =>have hn:=(h.map W.s).nodup_iff.2 d;refine⟨hn,J5 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;rw[F4,n,hx];simp
lemma wd {o a c:W}{v r:Y W}(ho:∀ w∈v,w.s≠o.s)(e:r.Perm (o :: v))(hv:(v.map W.s).Nodup)(n:a∈v)(z:c∈v)(k:a.s≠c.s) : Shape o a c v false false (r.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s c.s))) ∧ Shape o a c v true false (r.filter (λ w=>!(Nat.beq w.s c.s||Nat.beq w.s c.s))) ∧ Shape o a c v false true (r.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s)))∧Shape o a c v true true r:=by
 have d:(r.map W.s).Nodup:=by refine(e.map W.s).nodup_iff.2 ?_;simp only[B9,C7,D9,not_exists,not_and];exact⟨λ w hw=>ho w hw,hv⟩
 have f:a∈r:=e.symm.subset (by simp[n]);have j:c∈r:=e.symm.subset (by simp[z]);refine⟨.ff ?_,.tf ?_,.ft ?_,.tt e⟩
 · rw[yz];have h1:=f4 d f
   have h2:c∈r.filter (λ w=>!Nat.beq w.s a.s):=by rw[C3];refine⟨j,?_⟩;rw[C1.2 λ h=>k (A5 h).symm];rfl
   exact((f4 (d.sublist (E6.map _)) h2).cons a).trans (h1.trans e)
 · rw[ew];exact(f4 d j).trans e
 · rw[ew];exact(f4 d f).trans e
lemma qr {v:Y W}{a c:W}(f:a∈v)(k:c∈v)(e:(v.map W.s).Nodup)(d:a.s≠c.s)(j:ℕ) : fl a j+fl c j≤ cnt v j:=by
 have h1:=j8 (f4 e f) j
 have h2:c∈v.filter (λ w=>!Nat.beq w.s a.s):=by rw[C3];refine⟨k,?_⟩;rw[C1.2 λ h=>d (A5 h).symm];rfl
 have h3:=j8 (f4 (e.sublist (E6.map _)) h2) j;simp only[i9] at h1 h3;omega
lemma qq {v:Y W}{a:W}(d:a∈v)(e:(v.map W.s).Nodup)(j:ℕ):fl a j≤ cnt v j:=by have h1:=j8 (f4 e d) j;simp only[i9] at h1;omega
def pv (nr:ℕ)(d:Bool)(a c:W):W := bif d then (λ p q=>(λ pq=>⟨a.s|||c.s,a.a&&&c.a,a.b|||c.b,(a.a&&&c.a)|||(a.b|||c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq,Nat.xor p q⟩) (Nat.land p q)) (Nat.lor a.p c.p) (Nat.lor a.q c.q) else (λ p q=>(λ pq=>⟨a.s&&&c.s,a.a|||c.a,a.b&&&c.b,(a.a|||c.a)|||(a.b&&&c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq,Nat.xor p q⟩) (Nat.land p q)) (Nat.land a.p c.p) (Nat.land a.q c.q)
def b5 (d:Bool)(a c:W):W:=pv 0 d a c
lemma gn (e:ℕ)(d:J)(a c:W):(pv e d a c).s=op d a.s c.s:=by cases d<;>rfl
lemma ye {l:ℕ}{a c:W}(d:J)(f:SpOk l a)(h:SpOk l c):SpOk l (b5 d a c):=by
 have ep:(b5 d a c).p=Nat.land (b5 d a c).s l:=by cases d<;>(apply B1;intro i;simp only[b5,pv,B4,B3,nl,no,A7,D5,f.ep,h.ep];cases a.s.testBit i<;>cases c.s.testBit i<;>cases l.testBit i<;>rfl)
 have eq:(b5 d a c).q=Nat.land (Nat.shiftRight (b5 d a c).s NN) l:=by cases d<;>(apply B1;intro i;simp only[b5,pv,B4,B3,nl,no,wl,A7,D5,D6,f.eq,h.eq];cases a.s.testBit (NN+i)<;>cases c.s.testBit (NN+i)<;>cases l.testBit i<;>rfl)
 refine⟨ep,eq,?_,by cases d<;>rfl,by cases d<;>rfl⟩
 have e:(b5 d a c).sp0=Nat.xor (b5 d a c).p (Nat.land (b5 d a c).p (b5 d a c).q):=by cases d<;>rfl
 rw[e,ep,eq];apply B1;intro i;simp only[nl,nx,wl,c8,B8,A7,D6]
 cases l.testBit i
 · simp
 · simp only[B7,C0,c5,B4]
   cases (b5 d a c).s.testBit i<;>cases (b5 d a c).s.testBit (NN+i)<;>rfl
lemma y0 (d:J)(a c:W):(b5 d a c).s=op d a.s c.s:=gn 0 d a c
lemma zr {P:Y ℕ}{a c:W}(k:ℕ)(d:J)(e:WOk P a)(f:WOk P c):WOk P (pv k d a c):=by
 cases d
 · refine⟨kd e.pa f.pa,gh e.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   · have h:(a.a|||c.a).testBit (5*j)=true:=h;rw[D5,F1] at h;rw[gn k,al]
     rcases h with h|h
     · rw[e.ca j hj h];simp[op]
     · rw[f.ca j hj h];simp[op]
   · have h:(a.b&&&c.b).testBit (5*j)=true:=h;rw[A7,B2] at h;rw[gn k,al,e.cb j hj h.1,f.cb j hj h.2,fd]
 · refine⟨gh e.pa,kd e.pb f.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   · have h:(a.a&&&c.a).testBit (5*j)=true:=h;rw[A7,B2] at h;rw[gn k,al,e.ca j hj h.1,f.ca j hj h.2,fd]
   · have h:(a.b|||c.b).testBit (5*j)=true:=h;rw[D5,F1] at h;rw[gn k,al]
     rcases h with h|h
     · rw[e.cb j hj h];apply B1;intro i;simp[op]
     · rw[f.cb j hj h];apply B1;intro i;simp[op]
lemma ak9 {P:Y ℕ}{a c:W}(d:J)(e:WOk P a)(f:WOk P c):WOk P (b5 d a c):=zr 0 d e f
lemma zt {l x y:ℕ}(d:J)(e:fk l x)(f:fk l y):fk l (op d x y):=by
 refine⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
 · rw[c6,c6,e.1 i j h h1 h2,f.1 i j h h1 h2]
 · rw[c6,c6,e.2 i j h h1 h2,f.2 i j h h1 h2]
lemma ak1 {P:Y ℕ}{a c:W}(d:WOk P a):a.c&&&c.c=pk P.length (λ j=>fl a j*fl c j):=by rw[ag0 (gh (y:=c.c) d.pc)];refine j6 λ j _=>?_;rw[A7];unfold fl;cases a.c.testBit (5*j)<;>cases c.c.testBit (5*j)<;>rfl
lemma du {P:Y ℕ}{a:W}(d:WOk P a):a.c=pk P.length (fl a):=ag0 d.pc
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma la {k k' t z:ℕ}{v r:Y W}{S S':I ℕ}{f:J}{a c:W}{ka kc:J}(n:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hb:Bi R f a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(a3:ka=decide (a.s∈S'))(a4:kc=decide (c.s∈S'))(h3:Shape (b5 f a c) a c v ka kc r) : StOk P T l k t (z+(a.c&&&c.c) - (b5 f a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧ (∀ da dc:J,(da=false->ka=true)->(dc=false->kc=true) -> Nat.beq (Nat.land (z+(a.c&&&c.c) - (b5 f a c).c - (bif da then 0 else a.c) - (bif dc then 0 else c.c)) g) g=true):=by
 obtain⟨b,h1,h9,hz⟩:=n.bud;have b0:=am X n.rep n.wok h9 hm (by omega);have h8:a.s≠c.s:=hb.1;have b3:=hb.fresh hl hm.2;have a2:(b5 f a c).s∉S:=by rw[y0];exact λ h=>b3 (c7 _ _ (by simpa using h))
 have wa:=n.wok a ha;have wc:=n.wok c hc;have wo:=ak9 f wa wc
 have h6:y4 r S':=by
  refine h3.rep n.rep ha hc h8 a2 λ x=>?_;obtain⟨_,U,e1,e2,_⟩:=hb;rw[y0] at a2⊢
  rw[e2,A6];constructor
  · rintro (h|h)
    · exact A9 h
    · refine A8 ⟨by rw[e1];simp[h],?_,?_⟩
      · rintro rfl;rw[a3,e2];simp[h]
      · rintro rfl;rw[a4,e2];simp[h]
  · rintro (h|⟨h,f1,f2⟩)
    · exact A9 h
    · rw[e1] at h;simp only[A6] at h
      rcases h with h|h|h
      · have:=f1 h;rw[a3,G3,e2,A6] at this;rw[h];exact this
      · have:=f2 h;rw[a4,G3,e2,A6] at this;rw[h];exact this
      · exact A8 h
 have h7:∀ w∈r,WOk P w:=λ w hw=>(h3.mem hw).elim (λ e=>e ▸ wo) (n.wok w)
 have q0:∀ w∈r,fk l w.s:=λ w hw=>by
  rcases h3.mem hw with rfl|h
  · rw[y0];exact zt _ (n.good a ha) (n.good c hc)
  · exact n.good w h
 let b':ℕ->ℕ:=λ j=>b j - max (fl a j) (fl c j)
 have h4:Cl P T k b' t S':=by
  intro j hj q hq hsol;have c1:=b0 j hj;have h2:=qr ha hc n.rep.1 h8 j;simp only[b'] at hq
  by_cases d:a.c.testBit (5*j)=true∨c.c.testBit (5*j)=true
  · refine h9 j hj q ?_ (hb.kill (d.imp (wa.cst hj) (wc.cst hj)) hsol)
    have:1≤ max (fl a j) (fl c j):=by rcases d with h|h<;>simp[fl,h]
    have:=m6 a j;have:=m6 c j;omega
  · push Not at d;refine h9 j hj (q+1) ?_ (hb.im hsol);have e1:fl a j=0:=by simp[fl,d.1]
    have e2:fl c j=0:=by simp[fl,d.2]
    rw[e1,e2] at hq;simp at hq;omega
 have b1:=hb.min hl hm.2;have h5:=am X h6 h7 h4 b1 hk
 have h0:∀ j< P.length,1≤ 16+b j - cnt v j+fl a j*fl c j∧fl (b5 f a c) j≤ 1 ∧
   16≤ 16+b j - cnt v j+fl a j*fl c j - fl (b5 f a c) j∧16+b j - cnt v j+fl a j*fl c j - fl (b5 f a c) j< 32 ∧
   16+b j - cnt v j+fl a j*fl c j - fl (b5 f a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0)=16+b' j - cnt r j:=by
  intro j hj;have q1:=b0 j hj;have q2:=h5 j hj;have q3:=qr ha hc n.rep.1 h8 j;have q4:=h1 j hj;have q5:=h3.cnt j;have q6:=m6 a j;have q7:=m6 c j;have q8:=m6 (b5 f a c) j;simp only[b'] at q2⊢
  generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (b5 f a c) j=fo at *
  interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5⊢<;>omega
 have e1:z+(a.c&&&c.c) - (b5 f a c).c=pk P.length (λ j=>16+b j - cnt v j+fl a j*fl c j - fl (b5 f a c) j):=by rw[hz,ak1 wa,du wo,qf,x3];intro j hj;have:=h0 j hj;omega
 have a1:∀ w∈r,SpOk l w:=λ w hw=>by
  rcases h3.mem hw with rfl|hw;exact ye f (n.spok a ha) (n.spok c hc);exact n.spok w hw
 refine⟨⟨h6,h7,q0,a1,b',λ j hj=>?_,h4,?_⟩,?_⟩
 · have:=h1 j hj;simp only[b'];omega
 · rw[e1]
   have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):=by
    cases ka
    · simp[pk]
    · exact du wa
   have ec:(bif kc then c.c else 0)=pk P.length (λ j=>bif kc then fl c j else 0):=by
    cases kc
    · simp[pk]
    · exact du wc
   have b2:∀ j,(bif ka then fl a j else 0)≤ 1:=λ j=>by cases ka<;>simp[m6]
   have c0:∀ j,(bif kc then fl c j else 0)≤ 1:=λ j=>by cases kc<;>simp[m6]
   rw[ea,ec,x3,x3]
   · exact j6 λ j hj=>(h0 j hj).2.2.2.2
   · intro j hj;have:=h0 j hj;have:=b2 j;have:=c0 j;omega
   · intro j hj;have:=h0 j hj;have:=b2 j;omega
 · intro da dc hda hdc;have e2:(bif da then 0 else a.c)=pk P.length (λ j=>bif da then 0 else fl a j):=by cases da with|false=>exact du wa|true=>simp[pk]
   have e3:(bif dc then 0 else c.c)=pk P.length (λ j=>bif dc then 0 else fl c j):=by cases dc with|false=>exact du wc|true=>simp[pk]
   rw[e1,e2,e3,x3,x3,nl,X.hg,mn];· simp
   · intro j hj;have q2:=h5 j hj;have q4:=h1 j hj;have q6:=m6 a j;have q7:=m6 c j;have hn:=h0 j hj;simp only[b'] at q2 hn
     cases da<;>cases dc<;>cases ka<;>cases kc<;>simp at hda hdc hn⊢<;>omega
   · intro j hj;have:=h0 j hj;have:=m6 a j;have:=m6 c j;cases da<;>cases dc<;>simp<;>omega
   · intro j hj;have:=h0 j hj;have:=m6 a j;cases da<;>simp<;>omega
lemma qs {k' t:ℕ}{v:Y W}{S S':I ℕ}{f:J}{a c:W}{i:ℕ}(hr:y4 v S)(hb:Bi R f a.s c.s S S')(hl:Live R m T k' t S')(z:a∈v)(hk:a.s∉S')(hu:(Nat.land (sp (pos' t) l a.s) (e7 (pos' t) l v)).testBit i=true) : bif f then c.s.testBit (NN+i)=false else c.s.testBit i=true:=by
 obtain⟨n,u1,u2⟩:=w3 hr z hu;obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i n;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;have j:c.s≠a.s:=hb.1.symm;have d:=hb.sub.2.2 hw;rw[A6] at d
 have hg:c5 NN (pos' t) (op f a.s c.s) i=true:=by
  rcases d with rfl|h
  · exact hs
  · have:=u2 w h (λ e=>hk (e ▸ hw));rw[this] at hs;simp at hs
 have k:=u2 c.s hb.sub.2.1 j;revert hg k u1;unfold c5;simp only[c6]
 cases pos' t<;>cases f<;>cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>cases c.s.testBit i <;>
  cases c.s.testBit (NN+i)<;>simp
end sound
def bd (d:Bool)(l o tw2:ℕ)(w:W):X := ⟨w,w.s,w.p,w.q,Nat.land (sp d l w.s) o,Nat.beq w.r 0,Nat.beq (Nat.land (sp d l w.s) o) 0,Nat.land w.sp0 tw2,Nat.land w.spN tw2⟩
lemma jb {d:J}{l o e:ℕ}{v:Y W}(f:∀ w∈v,SpOk l w) : mkX d o e v=v.map (bd d l o e):=by
 induction v with
 | nil=>rfl
 | cons w t ih =>change ⟨w,w.s,w.p,w.q,Nat.land (we d w) o,Nat.beq w.r 0,Nat.beq (Nat.land (we d w) o) 0,Nat.land w.sp0 e,Nat.land w.spN e⟩ :: mkX d o e t=bd d l o e w :: t.map (bd d l o e);rw[ih (λ u hu=>f u (by simp[hu])),gy (f w (by simp))];rfl
lemma uv {l o:ℕ}{w:W}(e:SpOk l w)(f:Nat.beq (Nat.land w.sp0 o) 0=true) : Nat.add (Nat.land w.spN o) AA=dv true l o w:=by
 have d:Nat.land (sp false l w.s) o=0:=by rw[<-e.es0];exact A5 f
 unfold dv;dsimp only;rw[d,F7];dsimp only;unfold ln;congr 1;apply B1;intro i;have b0:=congrArg (λ n=>n.testBit i) d;rw[e.esN,e.ep,e.eq];simp only[c8,c5,B4,B3,nl,nx,wl,A7,B8,D6,G0] at b0⊢
 cases hl:l.testBit i<;>cases h:w.s.testBit i<;>cases j:w.s.testBit (NN+i)<;>cases ho:o.testBit i<;>simp_all
lemma hitHF_mkHF' (f e:ℕ):d8 (g7 f) (g7 e)=ga f e:=by
 have ex:(f&&&HX)&&&(e&&&HX)=(f&&&HX)&&&e:=by rw[<-F2,Nat.and_right_comm f HX e,F2,J1,Nat.and_right_comm]
 have ey:(f&&&HY)&&&(e&&&HY)=(f&&&e)&&&HY:=by rw[<-F2,Nat.and_right_comm f HY e,F2,J1]
 unfold d8 g7 ga;simp only[nl];rw[ex,ey]
lemma s9 (a b:HF):d8 a b=d8 b a:=by unfold d8;simp only[bR,nl];rw[F8 a.x b.x,F8 a.y b.y]
lemma gc (f:HF):d6 f []=false:=by cases f;rfl
lemma dx (f e:HF)(m:Y HF):d6 f (e :: m)=@Bool.rec (λ_=>J) (d6 f m) true (d8 f e):=by
 cases f;cases e;unfold d6 d8;dsimp only
 cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>rfl
lemma np (f:HF):s8 f []=[]:=by cases f;rfl
lemma lm (f e:HF)(m:Y HF):s8 f (e :: m)=@Bool.rec (λ_=>Y HF) (s8 f m) (e :: s8 f m) (d8 f e):=by
 cases f;cases e;unfold s8 d8;dsimp only
 cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>rfl
lemma hitsHF_false' {f:HF}{m:Y HF}(h:∀ e∈m,d8 f e=false):d6 f m=false:=by
 induction m with
 | nil=>exact gc f
 | cons e m ih=>rw[dx,bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
lemma bu {f:HF}{m:Y HF}(h:d6 f m=true):∃ e∈m,d8 f e=true:=by
 induction m with
 | nil=>rw[gc] at h;simp at h
 | cons e m ih =>
  rw[dx] at h
  cases h1:d8 f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
lemma dw {d:J}{l o:ℕ}{v:Y W}(f:∀ w∈v,SpOk l w) : j0 d o v=(v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0))).map (λ w=>g7 (dv d l o w)):=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  have hw:=f w (by simp);have e:=ih (λ u hu=>f u (by simp[hu]))
  change @Bool.rec (λ_=>Y HF) (g7 (Nat.add (Nat.land w.sp0 o) AA) :: j0 d o v)
   (@Bool.rec (λ_=>Y HF) (j0 d o v)
    (@Bool.rec (λ_=>Y HF) (g7 (Nat.add (Nat.land w.spN o) AA) :: j0 d o v) (j0 d o v) (Nat.beq (Nat.land w.spN o) 0)) d)
   (Nat.beq (Nat.land w.sp0 o) 0)=_
  rw[e]
  cases h0:Nat.beq (Nat.land w.sp0 o) 0 with
  | false =>simp only[D1,h0,C2,Bool.true_or,B3,B9];congr 2;unfold dv;dsimp only;rw[<-hw.es0,h0];cases d<;>rfl
  | true =>
   cases d with
   | false=>simp only[D1,h0,J6,Bool.false_and,Bool.or_self,B4];rfl
   | true =>
    cases h1:Nat.beq (Nat.land w.spN o) 0 with
    | true=>simp only[D1,h0,h1,J6,Bool.and_false,Bool.or_self,B4];rfl
    | false =>simp only[D1,h0,h1,J6,C2,C0,Bool.false_or,B3,B9];congr 2;exact uv hw h0
lemma kq {d:J}{l o:ℕ}{v:Y W}{m:Y HF}(k:∀ w∈v,SpOk l w)(h:v.Pairwise (λ a b=>ga (ln d l o b) (ln d l o a)=false))(j:∀ f∈m,∀ w∈v,d8 f (g7 (ln d l o w))=false) : az d o v m=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[C4] at h;have hw:=k w (by simp);have e:∀ u∈v,SpOk l u:=λ u hu=>k u (by simp[hu])
  change @Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J) (az d o v (g7 (Nat.add (Nat.land (we d w) o) AA) :: m)) true (d6 (g7 (Nat.add (Nat.land (we d w) o) AA)) m))
   (az d o v m) (Nat.beq (Nat.land (we d w) o) 0)=false
  cases hu:Nat.beq (Nat.land (we d w) o) 0 with
  | true=>exact ih e h.2 (λ f hf u hu'=>j f hf u (by simp[hu']))
  | false =>
   have ef:Nat.add (Nat.land (we d w) o) AA=ln d l o w:=by rw[gy hw];rfl
   rw[ef,hitsHF_false' (λ f hf=>by rw[s9];exact j f hf w (by simp))]
   exact ih e h.2 (λ f hf u hu'=>by
    simp only[A3] at hf
    rcases hf with rfl|hf
    · rw[s9,hitHF_mkHF'];exact h.1 u hu'
    · exact j f hf u (by simp[hu']))
lemma jz {d:Y HF}(h:au d=false):d≠[]:=by cases d<;>simp[au] at h⊢
lemma x9 {d:Y HF}(h:i6 d=false):2≤ d.length:=by rcases d with _|⟨_,_|_⟩<;>simp[i6,au] at h⊢
lemma jn (x y:Y HF):qk x y=x++y:=by induction x with|nil=>rfl|cons a r ih=>change a :: qk r y=a :: (r++y);rw[ih]
def fj (F0:W->HF)(col:ℕ->ℕ)(c:Cm)(A B:List W):Prop := c.a=A.map F0∧c.b=B.map F0 ∧ (∃ κ:ℕ,κ≤ 1∧(∀ u∈A,col u.s=κ)∧(∀ u∈B,col u.s=1 - κ)) ∧ (B=[]->A.length=1) ∧ (B≠[]->(∀ u∈A,∃ v∈B,d8 (F0 u) (F0 v)=true)∧(∀ v∈B,∃ u∈A,d8 (F0 u) (F0 v)=true))
def fi (F0:W->HF)(r:List W)(col:ℕ->ℕ)(cs:List Cm):Prop := ∃ ws:List (List W × List W), List.Forall₂ (λ c p=>fj F0 col c p.1 p.2) cs ws ∧ (ws.flatMap (λ p=>p.1++p.2)).Nodup ∧ (∀ w∈ws.flatMap (λ p=>p.1++p.2),w∈r)
lemma lw {F0:W->HF}{r:Y W}{col:ℕ->ℕ}{w:W}(c0:col w.s≤ 1)(a3:∀ w'∈r,d8 (F0 w) (F0 w')=true->col w.s≠col w'.s) : ∀ (cs:Y Cm) (S O:Y HF) (Q:Y Cm) (A0 B0:Y W) (wsC wsQ:Y (Y W × Y W)), List.Forall₂ (λ c p=>fj F0 col c p.1 p.2) cs wsC -> List.Forall₂ (λ c p=>fj F0 col c p.1 p.2) Q wsQ -> S=A0.map F0->O=B0.map F0 -> (∀ u∈A0,col u.s=col w.s)->(∀ u∈B0,col u.s=1 - col w.s) -> w∈A0->(B0=[]->A0=[w]) -> (B0≠[]->(∀ u∈A0,∃ v∈B0,d8 (F0 u) (F0 v)=true)∧(∀ v∈B0,∃ u∈A0,d8 (F0 u) (F0 v)=true)) -> (A0++B0++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup -> (∀ u∈A0++B0,u∈w :: r) -> (∀ u∈wsC.flatMap (λ p=>p.1++p.2),u∈r) -> (∀ u∈wsQ.flatMap (λ p=>p.1++p.2),u∈r) -> ∃ cs',fi F0 (w :: r) col cs'∧∀ k,aw k (F0 w) cs S O Q=k cs':=by
 classical
 intro cs;induction cs with
 | nil =>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW
  refine⟨⟨S,O⟩ :: Q,⟨(A0,B0) :: wsQ,List.Forall₂.cons ⟨hS,hO,⟨col w.s,c0,hAc,hBc⟩,λ h=>by rw[hB0eq h];rfl,hAB⟩ hqW,?_,?_⟩,λ k=>rfl⟩
  · simpa[D8,H7] using hnd
  · intro u hu;simp only[D8,D4] at hu
    rcases hu with (h|h)|h
    · exact hABr u (by simp[h])
    · exact hABr u (by simp[h])
    · exact E0 _ (hQr u h)
 | cons c cs ih =>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW with
  | cons hc0 hcsW =>
   rename_i p0 wsC
   rcases p0 with ⟨Ca,Cb⟩
   obtain⟨q4,q5,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩:=hc0;have h4:∀ u∈Ca,u∈r:=λ u hu=>hCr u (by simp[D8,hu]);have n:∀ u∈Cb,u∈r:=λ u hu=>hCr u (by simp[D8,hu])
   have q3:d6 (F0 w) c.a=true->∃ (k1:ℕ),∃ u0∈Ca,d8 (F0 w) (F0 u0)=true:=by intro h;rw[q4] at h;obtain⟨e,he,q0⟩:=bu h;obtain⟨u0,f,rfl⟩:=D9.1 he;exact⟨col u0.s,u0,f,q0⟩
   have h3:d6 (F0 w) c.b=true->∃ (k2:ℕ),∃ u0∈Cb,d8 (F0 w) (F0 u0)=true:=by intro h;rw[q5] at h;obtain⟨e,he,q0⟩:=bu h;obtain⟨u0,f,rfl⟩:=D9.1 he;exact⟨col u0.s,u0,f,q0⟩
   have h0:∀ k,aw k (F0 w) (c :: cs) S O Q =
     @Bool.rec (λ_=>Nat)
      (@Bool.rec (λ_=>Nat) (aw k (F0 w) cs S O (c :: Q)) (aw k (F0 w) cs (qk c.a S) (qk c.b O) Q) (d6 (F0 w) c.b))
      (@Bool.rec (λ_=>Nat) (aw k (F0 w) cs (qk c.b S) (qk c.a O) Q) 0 (d6 (F0 w) c.b)) (d6 (F0 w) c.a):=λ_=>rfl
   set d:=wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2);have q1:(A0++B0++Ca++Cb++d).Nodup:=by simpa[d,D8,H7] using hnd
   cases h1:d6 (F0 w) c.a with
   | true =>
    obtain⟨k1,u0,f,j⟩:=q3 h1;have hκne:col w.s≠κ:=by have:=a3 u0 (h4 u0 f) j;rwa[hκa u0 f] at this
    cases h2:d6 (F0 w) c.b with
    | true =>obtain⟨k2,u1,b1,b2⟩:=h3 h2;have:=a3 u1 (n u1 b1) b2;rw[hκb u1 b1] at this;omega
    | false =>
     have q6:(A0++B0++Ca++Cb++d).Perm ((Cb++A0)++(Ca++B0)++d):=by
      have p1:(A0++B0++Ca++Cb).Perm ((Cb++A0)++(Ca++B0)):=by rw[K7];intro x;simp[List.count_append];omega
      exact p1.append_right d
     have z:((Cb++A0)++(Ca++B0)++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q6.nodup_iff.1 q1;simpa[d,H7] using this
     obtain⟨cs',q2,h9⟩:=ih (qk c.b S) (qk c.a O) Q (Cb++A0) (Ca++B0) wsC wsQ hcsW hqW
      (by rw[jn,q5,hS,J7]) (by rw[jn,q4,hO,J7])
      (λ u hu=>by simp only[D4] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only[D4] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hBc u hu)
      (by simp[hwA])
      (λ hnil=>absurd (G1 B0 f) (by rw[hnil];simp))
      (λ_=>⟨λ u hu=>by
        simp only[D4] at hu
        rcases hu with hu|hu
        · obtain⟨v,hv,h6⟩:=(hCab (J9 hu)).2 u hu;exact⟨v,by simp[hv],by rwa[s9]⟩
        · by_cases h7:B0=[]
          · have a2:u=w:=by rw[hB0eq h7] at hu;simpa using hu
            exact⟨u0,by simp[f],a2 ▸ j⟩
          · obtain⟨v,hv,h6⟩:=(hAB h7).1 u hu;exact⟨v,by simp[hv],h6⟩,
       λ v hv=>by
        simp only[D4] at hv
        rcases hv with hv|hv
        · by_cases a4:Cb=[]
          · have a1:=hCb0 a4
            rcases Ca with _|⟨x,_|_⟩
            · simp at a1
            · have b3:v=x:=by simpa using hv
              have b0:u0=x:=by simpa using f
              exact⟨w,by simp[hwA],by rw[b3,<-b0];exact j⟩
            · simp at a1
          · obtain⟨u,hu,h5⟩:=(hCab a4).1 v hv;exact⟨u,by simp[hu],by rwa[s9]⟩
        · obtain⟨u,hu,h5⟩:=(hAB (J9 hv)).2 v hv
          exact⟨u,by simp[hu],h5⟩⟩)
      z
      (λ u hu=>by simp only[D4] at hu;rcases hu with (h|h)|(h|h);exact E0 _ (n u h);exact hABr u (by simp[h]);exact E0 _ (h4 u h);exact hABr u (by simp[h]))
      (λ u hu=>hCr u (by simp[D8,hu])) hQr
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
   | false =>
    cases h2:d6 (F0 w) c.b with
    | true =>
     obtain⟨k2,u0,f,j⟩:=h3 h2;have h8:Cb≠[]:=J9 f;have hκeq:col w.s=κ:=by have:=a3 u0 (n u0 f) j;rw[hκb u0 f] at this;omega
     have q7:(A0++B0++Ca++Cb++d).Perm ((Ca++A0)++(Cb++B0)++d):=by
      have p2:(A0++B0++Ca++Cb).Perm ((Ca++A0)++(Cb++B0)):=by rw[K7];intro x;simp[List.count_append];omega
      exact p2.append_right d
     have z:((Ca++A0)++(Cb++B0)++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q7.nodup_iff.1 q1;simpa[d,H7] using this
     obtain⟨cs',q2,h9⟩:=ih (qk c.a S) (qk c.b O) Q (Ca++A0) (Cb++B0) wsC wsQ hcsW hqW
      (by rw[jn,q4,hS,J7]) (by rw[jn,q5,hO,J7])
      (λ u hu=>by simp only[D4] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only[D4] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hBc u hu)
      (by simp[hwA])
      (λ hnil=>absurd (G1 B0 f) (by rw[hnil];simp))
      (λ_=>⟨λ u hu=>by
        simp only[D4] at hu
        rcases hu with hu|hu
        · obtain⟨v,hv,h6⟩:=(hCab h8).1 u hu;exact⟨v,by simp[hv],h6⟩
        · by_cases h7:B0=[]
          · have a2:u=w:=by rw[hB0eq h7] at hu;simpa using hu
            exact⟨u0,by simp[f],a2 ▸ j⟩
          · obtain⟨v,hv,h6⟩:=(hAB h7).1 u hu;exact⟨v,by simp[hv],h6⟩,
       λ v hv=>by
        simp only[D4] at hv
        rcases hv with hv|hv
        · obtain⟨u,hu,h5⟩:=(hCab h8).2 v hv;exact⟨u,by simp[hu],h5⟩
        · obtain⟨u,hu,h5⟩:=(hAB (J9 hv)).2 v hv;exact⟨u,by simp[hu],h5⟩⟩)
      z
      (λ u hu=>by simp only[D4] at hu;rcases hu with (h|h)|(h|h);exact E0 _ (h4 u h);exact hABr u (by simp[h]);exact E0 _ (n u h);exact hABr u (by simp[h]))
      (λ u hu=>hCr u (by simp[D8,hu])) hQr
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
    | false =>
     have q8:(A0++B0++Ca++Cb++d).Perm (A0++B0++wsC.flatMap (λ p=>p.1++p.2)++(Ca++Cb)++wsQ.flatMap (λ p=>p.1++p.2)):=by rw[K7];intro x;simp[d,List.count_append];omega
     have z:(A0++B0++wsC.flatMap (λ p=>p.1++p.2)++((Ca,Cb) :: wsQ).flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q8.nodup_iff.1 q1;simpa[D8,H7] using this
     obtain⟨cs',q2,h9⟩:=ih S O (c :: Q) A0 B0 wsC ((Ca,Cb) :: wsQ) hcsW
      (List.Forall₂.cons ⟨q4,q5,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩ hqW)
      hS hO hAc hBc hwA hB0eq hAB z hABr
      (λ u hu=>hCr u (by simp[D8,hu]))
      (λ u hu=>by simp only[D8,D4] at hu;rcases hu with (h|h)|h;exact h4 u h;exact n u h;exact hQr u h)
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
lemma nh {F0:W->HF}{col:ℕ->ℕ}:∀ (v r:Y W) (cs:Y Cm), (∀ w∈v,col w.s≤ 1)->fi F0 r col cs -> (v++r).Nodup -> (∀ w∈v,∀ w'∈r,d8 (F0 w) (F0 w')=true->col w.s≠col w'.s) -> v.Pairwise (λ a b=>d8 (F0 b) (F0 a)=true->col b.s≠col a.s) -> ∃ cs',fi F0 (v++r) col cs'∧il (v.map F0) cs=(bif i8 cs' false then 1 else 2):=by
 intro v;induction v with
 | nil=>intro r cs _ hok _ _ _;exact⟨cs,hok,by simp only[List.map_nil,il];cases i8 cs false<;>rfl⟩
 | cons w v ih =>
  intro r cs h1 hok hnd h3 h4;rw[C4] at h4;obtain⟨ws,q2,h0,j⟩:=hok
  have e:w∉v∧w∉r∧(v++r).Nodup:=by have k:=C7.1 hnd;exact⟨λ hv=>k.1 (G1 r hv),λ hr=>k.1 (H0 v hr),k.2⟩
  have d:w∉ws.flatMap (λ p:Y W × Y W=>p.1++p.2):=λ h=>e.2.1 (j w h)
  have z:([w]++[]++ws.flatMap (λ p:Y W × Y W=>p.1++p.2)++([]:Y (Y W × Y W)).flatMap (λ p:Y W × Y W=>p.1++p.2)).Nodup:=by simpa using C7.2 ⟨d,h0⟩
  obtain⟨q0,h8,h5⟩:=lw (F0:=F0) (r:=r) (col:=col) (w:=w) (h1 w (by simp)) (h3 w (by simp))
   cs [F0 w] [] [] [w] [] ws [] q2 List.Forall₂.nil rfl rfl
   (by simp) (by simp) (by simp) (λ_=>rfl) (by simp) z (by simp) j (by simp)
  have h7:(v++(w :: r)).Nodup:=(List.perm_middle (l₁:=v) (l₂:=r) (a:=w)).symm.nodup_iff.1 hnd
  obtain⟨q1,h9,h6⟩:=ih (w :: r) q0 (λ x hx=>h1 x (by simp[hx])) h8 h7
   (λ x hx w' hw'=>by
    simp only[A3] at hw';rcases hw' with rfl|hw'
    · exact h4.1 x hx
    · exact h3 x (by simp[hx]) w' hw') h4.2
  obtain⟨q3,h2,f,n⟩:=h9
  refine⟨q1,⟨q3,h2,f,λ u hu=>by
   have:=n u hu;simp only[D4,A3] at this⊢
   rcases this with h|rfl|h;exact A9 (A8 h);exact A9 (A9 rfl);exact A8 h⟩,?_⟩
  change aw (il (v.map F0)) (F0 w) cs [F0 w] [] []=_;rw[h5,h6]
lemma t7 {F0:W->HF}{col:ℕ->ℕ}{c:Cm}{A B:Y W}(j:fj F0 col c A B)(v:B≠[])(n:W)(d:n∉A++B) : ∃ p q:W,p∈A++B∧q∈A++B∧p≠q∧p≠n∧q≠n∧d8 (F0 p) (F0 q)=true:=by
 obtain⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=j;obtain⟨y,hy⟩:=List.exists_mem_of_ne_nil B v;obtain⟨x,hx,k⟩:=(hAB v).2 y hy;have f:x≠y:=λ e=>by have h1:=hκa x hx;have h2:=hκb y hy;rw[e] at h1;omega
 exact⟨x,y,by simp[hx],by simp[hy],f,λ e=>d (by simp[e ▸ hx]),λ e=>d (by simp[e ▸ hy]),k⟩
lemma ev {F0:W->HF}{col:ℕ->ℕ}{c:Cm}{A B:Y W}(h4:fj F0 col c A B)(v:(A++B).Nodup)(h0:2≤ A.length)(f:2≤ B.length)(k:W) : ∃ p q:W,p∈A++B∧q∈A++B∧p≠q∧p≠k∧q≠k∧d8 (F0 p) (F0 q)=true:=by
 obtain⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=h4;have j:B≠[]:=by intro e;rw[e] at f;simp at f
 have h1:A.Nodup:=(K1.1 v).1;have h2:B.Nodup:=(K1.1 v).2.1;have d:∀ x∈A,x∉B:=λ x hx hB=>(K1.1 v).2.2 x hx x hB rfl
 by_cases h3:k∈A
 · rcases A with _|⟨x1,_|⟨x2,At⟩⟩
   · simp at h0
   · simp at h0
   · have n:x1≠x2:=λ e=>(C7.1 h1).1 (by simp[e])
     obtain⟨x,hx,h5⟩:∃ x∈x1 :: x2 :: At,x≠k:=by by_cases h:x1=k;exact⟨x2,by simp,λ e=>n (h.trans e.symm)⟩;exact⟨x1,by simp,h⟩
     obtain⟨y,hy,z⟩:=(hAB j).1 x hx;exact⟨x,y,G1 _ hx,H0 _ hy,λ e=>d x hx (e ▸ hy),h5,λ e=>d k h3 (e ▸ hy),z⟩
 · rcases B with _|⟨y1,_|⟨y2,Bt⟩⟩
   · simp at f
   · simp at f
   · have n:y1≠y2:=λ e=>(C7.1 h2).1 (by simp[e])
     obtain⟨y,hy,h6⟩:∃ y∈y1 :: y2 :: Bt,y≠k:=by by_cases h:y1=k;exact⟨y2,by simp,λ e=>n (h.trans e.symm)⟩;exact⟨y1,by simp,h⟩
     obtain⟨x,hx,z⟩:=(hAB j).2 y hy;exact⟨x,y,G1 _ hx,H0 _ hy,λ e=>d x hx (e ▸ hy),λ e=>h3 (e ▸ hx),h6,z⟩
lemma eu {F0:W->HF}{r:Y W}{col:ℕ->ℕ} : ∀ (cs:Y Cm) (ws:Y (Y W × Y W)) (s:J) (wa:W), List.Forall₂ (λ c p=>fj F0 col c p.1 p.2) cs ws -> (ws.flatMap (λ p=>p.1++p.2)).Nodup -> (∀ w∈ws.flatMap (λ p=>p.1++p.2),w∈r) -> (s=true->∃ c0 A0 B0,fj F0 col c0 A0 B0∧B0≠[]∧(∀ u∈A0++B0,u∈r)∧(∀ u∈A0++B0,u∉ws.flatMap (λ p=>p.1++p.2))) -> i8 cs s=false -> ∃ p q:W,p∈r∧q∈r∧p≠q∧p≠wa∧q≠wa∧d8 (F0 p) (F0 q)=true:=by
 intro cs;induction cs with
 | nil=>intro _ s _ _ _ _ _ h;simp[i8] at h
 | cons c cs ih =>
  intro ws s wa hcw hnd hr hs hst
  cases hcw with
  | cons hc0 hcsW =>
   rename_i p ws
   rcases p with ⟨A,B⟩
   rw[D8] at hnd;have d:=K1.1 hnd;have f:∀ u∈A++B,u∈r:=λ u hu=>hr u (by rw[D8];exact G1 _ hu);have h5:∀ u∈ws.flatMap (λ p=>p.1++p.2),u∈r:=λ u hu=>hr u (by rw[D8];exact H0 _ hu)
   have j:∀ u∈A++B,u∉ws.flatMap (λ p=>p.1++p.2) :=λ u hu hmem=>d.2.2 u hu u hmem rfl
   change(@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (i8 cs true) (i6 c.b)) (i8 cs true) (i6 c.a))
     false s)
    (i8 cs s) (au c.b):J)=false at hst
   cases n:au c.b with
   | true =>
    rw[n] at hst
    exact ih ws s wa hcsW d.2.1 h5 (λ hs1=>by
     obtain⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs hs1
     exact⟨c0,A0,B0,h1,h2,h3,λ u hu hmem=>h4 u hu (by rw[D8];exact H0 _ hmem)⟩) hst
   | false =>
    have k:B≠[]:=by intro e;have:=jz n;rw[hc0.2.1,e] at this;exact this rfl
    rw[n] at hst
    cases s with
    | true =>
     obtain⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs rfl
     by_cases h6:wa∈A0++B0
     · have h9:wa∉A++B:=λ h=>h4 wa h6 (by rw[D8];exact G1 _ h);obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=t7 hc0 k wa h9;exact⟨p,q,f p hp,f q hq,v,z,h0,hh⟩
     · obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=t7 h1 h2 wa h6;exact⟨p,q,h3 p hp,h3 q hq,v,z,h0,hh⟩
    | false =>
     dsimp only at hst
     cases h7:i6 c.a with
     | true =>rw[h7] at hst;exact ih ws true wa hcsW d.2.1 h5 (λ_=>⟨c,A,B,hc0,k,f,j⟩) hst
     | false =>
      rw[h7] at hst;dsimp only at hst
      cases h8:i6 c.b with
      | true =>rw[h8] at hst;exact ih ws true wa hcsW d.2.1 h5 (λ_=>⟨c,A,B,hc0,k,f,j⟩) hst
      | false =>
       have q0:2≤ A.length:=by have:=x9 h7;rw[hc0.1,G4] at this;exact this
       have q1:2≤ B.length:=by have:=x9 h8;rw[hc0.2.1,G4] at this;exact this
       obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=ev hc0 d.1 q0 q1 wa;exact⟨p,q,f p hp,f q hq,v,z,h0,hh⟩
lemma de (u d:ℕ):yc u d=Nat.beq (Nat.xor (Nat.land u d) u) 0:=by
 unfold yc;rw[bR]
 cases hu:Nat.beq u 0 with
 | true=>have e:=A5 hu;subst e;simp[nl,nx]
 | false =>
  simp only[B4]
  cases h:Nat.beq (Nat.land u d) u with
  | true =>have e:u&&&d=u:=A5 h;symm;change Nat.beq ((u&&&d)^^^u) 0=true;rw[e,Nat.xor_self];rfl
  | false =>
   symm;apply C1.2;intro h0;have e0:(u&&&d)^^^u=0:=A5 h0
   have f:u&&&d=u:=by
    apply B1;intro i;have:=congrArg (λ n=>n.testBit i) e0;simp only[B8,G0] at this
    cases h1:(u&&&d).testBit i<;>cases h2:u.testBit i<;>simp_all
   rw[show Nat.land u d=u from f,F7] at h;simp at h
lemma df (u d:ℕ):yd u d=Nat.beq (Nat.land u d) 0:=by
 unfold yd;rw[bR]
 cases hu:Nat.beq u 0 with
 | true=>have e:=A5 hu;subst e;simp[nl]
 | false=>rfl
def ij (d:Bool)(tw2:ℕ)(a c:W):Bool := bif d then (Nat.beq (Nat.land (Nat.land a.sp0 tw2) c.spN) 0&&Nat.beq (Nat.land (Nat.land a.spN tw2) c.sp0) 0) else true
def ax (useO:Bool)(thr:ℕ)(d:Bool)(f:ℕ->ℕ->List W->Bool)(m g e n z:ℕ)(v:List W):X->X->Bool := bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then mi d (bif useO then vv thr f m g e (Nat.pred n) z v else mid f m g e (Nat.pred n) z v) else mi d (f1 (bif useO then vv thr f m g e (Nat.pred n) z v else mid f m g e (Nat.pred n) z v))) else (bif useO then kf thr d f m g (Nat.pred n) z v else rc d f m g (Nat.pred n) z v)
lemma zq (f:ℕ->ℕ->Y W->J)(d:J)(l m g e n o h z:ℕ)(v:Y W)(j:∀ w∈v,SpOk l w)(go:(X->X->J)->Y X->J) : ab f d m g e n o h z v go=go (ax false 0 d f m g e n z v) (v.map (bd d l o h)):=by
 rw[<-jb j];unfold ab ax
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma ya (h:ℕ)(f:ℕ->ℕ->Y W->J)(d:J)(l m g e n o j z:ℕ)(v:Y W)(k:∀ w∈v,SpOk l w)(go:(X->X->J)->Y X->J) : jc h f d m g e n o j z v go=go (ax true h d f m g e n z v) (v.map (bd d l o j)):=by
 rw[<-jb k];unfold jc ax
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
def ak (d d':Bool)(l o:ℕ)(a c:W):ℕ:=bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN) else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma vt {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : Nat.land (Nat.land (sp d l a.s) o) c.p=Nat.land (Nat.land (sp d l a.s) o) c.s:=by rw[e.ep];apply B1;intro i;simp only[nl,c8,A7];cases l.testBit i<;>simp
lemma vu {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : Nat.land (Nat.land (sp d l a.s) o) c.q=Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):=by rw[e.eq];apply B1;intro i;simp only[nl,wl,c8,A7];cases l.testBit i<;>simp
lemma jd {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : yc (Nat.land (sp d l a.s) o) c.p=yc (Nat.land (sp d l a.s) o) c.s:=by unfold yc;rw[vt e]
lemma je {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : yd (Nat.land (sp d l a.s) o) c.q=yd (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):=by unfold yd;rw[vu e]
lemma ke (d:J)(e:ℕ)(a c:W) : (@Bool.rec (λ_=>J) true (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land (Nat.land a.spN e) c.sp0) 0) (Nat.beq (Nat.land (Nat.land a.sp0 e) c.spN) 0)) d:J)=ij d e a c:=by cases d<;>simp only[ij,bR]<;>cases Nat.beq (Nat.land (Nat.land a.sp0 e) c.spN) 0<;>rfl
lemma gq {h:W->W->J->J->J->ℕ->ℕ->ℕ->ℕ->ℕ->J}{d:J}{l o e:ℕ}{a c:W}(ha:SpOk l a)(hc:SpOk l c)(j:mi d h (bd d l o e a) (bd d l o e c)=false)(f:J) : h a c (Nat.beq (ak d f l o a c) 0) (Nat.beq (ak d f l o c a) 0) (ij d e a c) (b5 f a c).s (b5 f a c).p (b5 f a c).q (b5 f a c).a (b5 f a c).b=false:=by
 unfold mi at j;dsimp only[bd] at j;have v:=ke d e a c;rw[v] at j
 have k:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.p) (Nat.land (sp d l a.s) o)) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (ak d false l o a c) 0:=by change yc (Nat.land (sp d l a.s) o) c.p=_;rw[jd hc,de];rfl
 have n:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.p) (Nat.land (sp d l c.s) o)) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (ak d false l o c a) 0:=by change yc (Nat.land (sp d l c.s) o) a.p=_;rw[jd ha,de];rfl
 have z:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.q) 0) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (ak d true l o a c) 0:=by change yd (Nat.land (sp d l a.s) o) c.q=_;rw[je hc,df];rfl
 have h0:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.q) 0) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (ak d true l o c a) 0:=by change yd (Nat.land (sp d l c.s) o) a.q=_;rw[je ha,df];rfl
 rw[k,n,z,h0,bR,Bool.cond_eq_ite] at j
 split_ifs at j with h1
 · cases f
   · rw[Bool.not_eq_true] at h1;exact h1
   · exact j
lemma db {f:ℕ->ℕ->Y W->J}{m g e n z:ℕ}{v r0:Y W}{a c:W}{k j h4:J}{d:J}(h:mid f m g e n z v a c k j h4 (b5 d a c).s (b5 d a c).p (b5 d a c).q (b5 d a c).a (b5 d a c).b=false)(h9:(b5 d a c).s≠0)(q0:(b5 d a c).s≠m)(h8:Nat.beq (Nat.land (z+(a.c&&&c.c) - (b5 d a c).c - (bif k then 0 else a.c) - (bif j then 0 else c.c)) g) g=true)(h3:∀ h',bc (b5 d a c) v h'=h' r0) : vs f g e n (z+(a.c&&&c.c) - (b5 d a c).c) a.c c.c a.s c.s k j h4 r0=false:=by
 have h5:Nat.beq (b5 d a c).s 0=false:=C1.2 λ h0=>h9 (A5 h0);have h6:Nat.beq (b5 d a c).s m=false:=C1.2 λ h1=>q0 (A5 h1)
 have h7:(⟨(b5 d a c).s,(b5 d a c).a,(b5 d a c).b,(b5 d a c).c,0,(b5 d a c).p,(b5 d a c).q,Nat.xor (b5 d a c).p (Nat.land (b5 d a c).p (b5 d a c).q),Nat.xor (b5 d a c).q (Nat.land (b5 d a c).p (b5 d a c).q),Nat.xor (b5 d a c).p (b5 d a c).q⟩:W)=b5 d a c:=by cases d<;>rfl
 have q1:Nat.lor (b5 d a c).a (b5 d a c).b=(b5 d a c).c:=by cases d<;>rfl
 have q2:(@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (b5 d a c).c) a.c) c.c) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (b5 d a c).c) a.c) j) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (b5 d a c).c) c.c) (Nat.sub (Nat.add z (Nat.land a.c c.c)) (b5 d a c).c) j) k) =
   z+(a.c&&&c.c) - (b5 d a c).c - (bif k then 0 else a.c) - (bif j then 0 else c.c):=by
  cases k<;>cases j<;>simp
 unfold mid at h;simp only[q1,q2,bR] at h;have h2:Nat.beq (Nat.land (z+(a.c&&&c.c) - (b5 d a c).c - (bif k then 0 else a.c) - (bif j then 0 else c.c)) g) g=true:=h8;rw[h2] at h;simp only[B3,h5,h6,B4] at h;rw[h7,h3] at h;exact h
lemma gk {j:ℕ}{f:ℕ->ℕ->Y W->J}{m g e n z:ℕ}{v r0:Y W}{a c:W}{da dc h1:J}{d:J}(h:vv j f m g e n z v a c da dc h1 (b5 d a c).s (b5 d a c).p (b5 d a c).q (b5 d a c).a (b5 d a c).b=false)(h6:j< (b5 d a c).s)(h4:(b5 d a c).s≠0)(h5:(b5 d a c).s≠m)(h3:Nat.beq (Nat.land (z+(a.c&&&c.c) - (b5 d a c).c - (bif da then 0 else a.c) - (bif dc then 0 else c.c)) g) g=true)(k:∀ h',bc (b5 d a c) v h'=h' r0) : vs f g e n (z+(a.c&&&c.c) - (b5 d a c).c) a.c c.c a.s c.s da dc h1 r0=false:=by
 have h2:Nat.ble (b5 d a c).s j=false:=C1.2 λ h0=>by have:=E5 h0;omega
 unfold vv at h;rw[bR,h2,B4] at h;exact db h h4 h5 h3 k
lemma mj {d:J}{f:ℕ->ℕ->Y W->J}{l o h2 m g n' z:ℕ}{v r0:Y W}{a c:W}{e:J}(ha:SpOk l a)(hc:SpOk l c)(hv:(v.map W.s).Nodup)(ho:∀ w∈v,w.s≠(b5 e a c).s)(hp:rc d f m g n' z v (bd d l o h2 a) (bd d l o h2 c)=false)(h3:Nat.beq (ak d e l o a c) 0=true)(h4:Nat.beq (ak d e l o c a) 0=true)(h6:ij d h2 a c=true)(q3:(b5 e a c).s≠0)(q4:(b5 e a c).s≠m)(k:(b5 e a c).s≠a.s)(n:(b5 e a c).s≠c.s)(q2:Nat.beq (Nat.land (z+(a.c&&&c.c) - (b5 e a c).c) g) g=true)(h5:∀ h',bc (b5 e a c) v h'=h' r0) : rm a.s c.s r0 (f n' (z+(a.c&&&c.c) - (b5 e a c).c))=false:=by
 have h7:Nat.beq (b5 e a c).s 0=false:=C1.2 λ h0=>q3 (A5 h0);have h8:Nat.beq (b5 e a c).s m=false:=C1.2 λ h1=>q4 (A5 h1)
 have h9:(⟨(b5 e a c).s,(b5 e a c).a,(b5 e a c).b,(b5 e a c).c,0,(b5 e a c).p,(b5 e a c).q,Nat.xor (b5 e a c).p (Nat.land (b5 e a c).p (b5 e a c).q),Nat.xor (b5 e a c).q (Nat.land (b5 e a c).p (b5 e a c).q),Nat.xor (b5 e a c).p (b5 e a c).q⟩:W)=b5 e a c:=by cases e<;>rfl
 have q5:Nat.lor (b5 e a c).a (b5 e a c).b=(b5 e a c).c:=by cases e<;>rfl
 unfold rc at hp;dsimp only[bd] at hp;rw[ke,h6] at hp;dsimp only at hp
 have q0:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.p) (Nat.land (sp d l a.s) o)) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (ak d false l o a c) 0:=by change yc (Nat.land (sp d l a.s) o) c.p=_;rw[jd hc,de];rfl
 have q1:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.p) (Nat.land (sp d l c.s) o)) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (ak d false l o c a) 0:=by change yc (Nat.land (sp d l c.s) o) a.p=_;rw[jd ha,de];rfl
 have q7:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.q) 0) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (ak d true l o a c) 0:=by change yd (Nat.land (sp d l a.s) o) c.q=_;rw[je hc,df];rfl
 have q8:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.q) 0) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (ak d true l o c a) 0:=by change yd (Nat.land (sp d l c.s) o) a.q=_;rw[je ha,df];rfl
 rw[q0,q1,q7,q8] at hp;have q6:∀ {x y:J},(@Bool.rec (λ_=>J) y true x:J)=false->x=false∧y=false:=λ{x _} h=>by cases x<;>simp_all
 obtain⟨hF,hT⟩:=q6 hp
 have j:(λ sn pn qn x y =>
   @Bool.rec (λ_=>J) false
    (@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J)
      (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) λ z0=>st sn λ sn=>st x λ x=>st y λ y =>
       (λ pq=>cz ⟨sn,x,y,Nat.lor x y,0,pn,qn,Nat.xor pn pq,Nat.xor qn pq,Nat.xor pn qn⟩ a.s c.s v (f n' z0)) (Nat.land pn qn))
      false (Nat.beq sn m))
     false (Nat.beq sn 0))
    (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
   (b5 e a c).s (b5 e a c).p (b5 e a c).q (b5 e a c).a (b5 e a c).b=false:=by
  cases e
  · rw[h3,h4] at hF;exact hF
  · rw[h3,h4] at hT;exact hT
 dsimp only at j;simp only[ae,q5,bR] at j;have a1:Nat.sub (Nat.add z (Nat.land a.c c.c)) (b5 e a c).c=z+(a.c&&&c.c) - (b5 e a c).c:=rfl;rw[a1,q2,h7,h8] at j;simp only[B3,B4] at j;rw[h9,iz _ _ _ k n hv ho,h5] at j;exact j
lemma kg {k:ℕ}{d:J}{f:ℕ->ℕ->Y W->J}{l o h6 m g n' z:ℕ}{v r0:Y W}{a c:W}{e:J}(ha:SpOk l a)(hc:SpOk l c)(hv:(v.map W.s).Nodup)(ho:∀ w∈v,w.s≠(b5 e a c).s)(hp:kf k d f m g n' z v (bd d l o h6 a) (bd d l o h6 c)=false)(h7:Nat.beq (ak d e l o a c) 0=true)(h8:Nat.beq (ak d e l o c a) 0=true)(q0:ij d h6 a c=true)(b0:k< (b5 e a c).s)(q7:(b5 e a c).s≠m)(h3:(b5 e a c).s≠a.s)(h5:(b5 e a c).s≠c.s)(q6:Nat.beq (Nat.land (z+(a.c&&&c.c) - (b5 e a c).c) g) g=true)(h9:∀ h',bc (b5 e a c) v h'=h' r0) : rm a.s c.s r0 (f n' (z+(a.c&&&c.c) - (b5 e a c).c))=false:=by
 have q2:Nat.ble (b5 e a c).s k=false:=C1.2 λ h0=>by have:=E5 h0;omega
 have q1:Nat.beq (b5 e a c).s m=false:=C1.2 λ h1=>q7 (A5 h1)
 have q3:(⟨(b5 e a c).s,(b5 e a c).a,(b5 e a c).b,(b5 e a c).c,0,(b5 e a c).p,(b5 e a c).q,Nat.xor (b5 e a c).p (Nat.land (b5 e a c).p (b5 e a c).q),Nat.xor (b5 e a c).q (Nat.land (b5 e a c).p (b5 e a c).q),Nat.xor (b5 e a c).p (b5 e a c).q⟩:W)=b5 e a c:=by cases e<;>rfl
 have q8:Nat.lor (b5 e a c).a (b5 e a c).b=(b5 e a c).c:=by cases e<;>rfl
 unfold kf at hp;dsimp only[bd] at hp;rw[ke,q0] at hp;dsimp only at hp
 have q4:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.p) (Nat.land (sp d l a.s) o)) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (ak d false l o a c) 0:=by change yc (Nat.land (sp d l a.s) o) c.p=_;rw[jd hc,de];rfl
 have q5:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.p) (Nat.land (sp d l c.s) o)) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (ak d false l o c a) 0:=by change yc (Nat.land (sp d l c.s) o) a.p=_;rw[jd ha,de];rfl
 have a2:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.q) 0) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (ak d true l o a c) 0:=by change yd (Nat.land (sp d l a.s) o) c.q=_;rw[je hc,df];rfl
 have a3:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.q) 0) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (ak d true l o c a) 0:=by change yd (Nat.land (sp d l c.s) o) a.q=_;rw[je ha,df];rfl
 rw[q4,q5,a2,a3] at hp;have a1:∀ {x y:J},(@Bool.rec (λ_=>J) y true x:J)=false->x=false∧y=false:=λ{x _} h=>by cases x<;>simp_all
 obtain⟨hF,hT⟩:=a1 hp
 have j:(λ sn pn qn x y =>
   @Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) false
     (@Bool.rec (λ_=>J)
      (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) λ z0=>st sn λ sn=>st x λ x=>st y λ y =>
       (λ pq=>cz ⟨sn,x,y,Nat.lor x y,0,pn,qn,Nat.xor pn pq,Nat.xor qn pq,Nat.xor pn qn⟩ a.s c.s v (f n' z0)) (Nat.land pn qn))
      false (Nat.beq sn m))
     (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
    false (Nat.ble sn k))
   (b5 e a c).s (b5 e a c).p (b5 e a c).q (b5 e a c).a (b5 e a c).b=false:=by
  cases e
  · have n:Nat.ble a.s k=false:=C1.2 λ h0=>by
     have h1:=E5 h0;have h2:(b5 false a c).s≤ a.s:=Nat.and_le_left;omega
    have h4:Nat.ble c.s k=false:=C1.2 λ h0=>by
     have h1:=E5 h0;have h2:(b5 false a c).s≤ c.s:=Nat.and_le_right;omega
    rw[n,h4,h7,h8] at hF;exact hF
  · rw[h7,h8] at hT;exact hT
 dsimp only at j;simp only[ae,q8,bR] at j;have a4:Nat.sub (Nat.add z (Nat.land a.c c.c)) (b5 e a c).c=z+(a.c&&&c.c) - (b5 e a c).c:=rfl;rw[a4,q2,q6,q1] at j;simp only[B3,B4] at j;rw[q3,iz _ _ _ h3 h5 hv ho,h9] at j;exact j
lemma m8 {h2:J}{q7:ℕ}{d:J}{l o h8 n e:ℕ}{f:ℕ->ℕ->Y W->J}{m g z:ℕ}{v r0:Y W}{a c:W}{j:J}(ha:SpOk l a)(hc:SpOk l c)(hv:(v.map W.s).Nodup)(ho:∀ w∈v,w.s≠(b5 j a c).s)(hf:ax h2 q7 d f m g e n z v (bd d l o h8 a) (bd d l o h8 c)=false)(q5:h2=true->q7< (b5 j a c).s)(h7:(b5 j a c).s≠0)(h4:(b5 j a c).s≠m)(h5:(b5 j a c).s≠a.s)(h6:(b5 j a c).s≠c.s)(h3:Nat.beq (Nat.land (z+(a.c&&&c.c) - (b5 j a c).c - (bif Nat.beq (ak d j l o a c) 0 then 0 else a.c) - (bif Nat.beq (ak d j l o c a) 0 then 0 else c.c)) g) g=true)(k:∀ h',bc (b5 j a c) v h'=h' r0)(h0:¬ n≤ e->Nat.beq (ak d j l o a c) 0=true∧Nat.beq (ak d j l o c a) 0=true∧ij d h8 a c=true)(h1:¬ n+1≤ e->Nat.beq (ak d j l o a c) 0=true∨Nat.beq (ak d j l o c a) 0=true) : (¬ n≤ e->rm a.s c.s r0 (f (Nat.pred n) (z+(a.c&&&c.c) - (b5 j a c).c))=false) ∧ (n≤ e->vs f g e (Nat.pred n) (z+(a.c&&&c.c) - (b5 j a c).c) a.c c.c a.s c.s (Nat.beq (ak d j l o a c) 0) (Nat.beq (ak d j l o c a) 0) (ij d h8 a c) r0=false):=by
 unfold ax at hf
 cases b1:Nat.ble n e with
 | false =>
  have q1:¬ n≤ e:=λ h=>by rw[C5 h] at b1;simp at b1
  obtain⟨q3,q4,q2⟩:=h0 q1;rw[b1,B4] at hf
  have h9:Nat.beq (Nat.land (z+(a.c&&&c.c) - (b5 j a c).c) g) g=true:=by rw[q3,q4] at h3;simpa using h3
  refine⟨λ_=>?_,λ h=>absurd h q1⟩
  cases h2
  · exact mj ha hc hv ho hf q3 q4 q2 h7 h4 h5 h6 h9 k
  · exact kg ha hc hv ho hf q3 q4 q2 (q5 rfl) h4 h5 h6 h9 k
 | true =>
  have a1:n≤ e:=E5 b1;refine⟨λ hn=>absurd a1 hn,λ_=>?_⟩
  cases b2:Nat.ble (Nat.succ n) e with
  | false =>
   have q6:¬ n+1≤ e:=λ h=>by rw[C5 h] at b2;simp at b2
   rw[b1,b2,B3,B4] at hf;have hp:=gq ha hc hf j
   have q8:∀ (h:W->W->J->J->J->ℕ->ℕ->ℕ->ℕ->ℕ->J) oa oc ok2 s p q x y,
     (oa=true∨oc=true)->f1 h a c oa oc ok2 s p q x y=h a c oa oc ok2 s p q x y:=by
    intro h oa oc ok2 s p q x y hor;cases oa<;>cases oc<;>simp_all[f1]
   have q0:(bif h2 then vv q7 f m g e (Nat.pred n) z v else mid f m g e (Nat.pred n) z v) a c (Nat.beq (ak d j l o a c) 0) (Nat.beq (ak d j l o c a) 0) (ij d h8 a c) (b5 j a c).s (b5 j a c).p (b5 j a c).q (b5 j a c).a (b5 j a c).b=false:=by rw[q8 _ _ _ _ _ _ _ _ _ (h1 q6)] at hp;exact hp
   cases h2
   · exact db q0 h7 h4 h3 k
   · exact gk q0 (q5 rfl) h7 h4 h3 k
  | true =>
   rw[b1,b2,B3,B3] at hf;have hp:=gq ha hc hf j
   cases h2
   · exact db hp h7 h4 h3 k
   · exact gk hp (q5 rfl) h7 h4 h3 k
lemma w8 {f:ℕ->ℕ->Y W->J}{g e n z x y a c:ℕ}{k v j:J}{r0:Y W}(h:vs f g e n z x y a c k v j r0=false) : (k=true->v=true->j=true->rm a c r0 (f n z)=false) ∧ (v=true->n+1≤ e->Nat.beq (Nat.land (z - x) g) g=true->x5 c r0 (f (n+1) (z - x))=false) ∧ (k=true->n+1≤ e->d7 f g (n+1) (x5 a r0) (z - y)=false) ∧ (n+2≤ e->Nat.beq (Nat.land (z - x) g) g=true->d7 f g (n+2) (λ h=>h r0) (z - x - y)=false):=by
 simp only[vs,bR] at h;have b1:n+1≤ e->Nat.ble (Nat.succ n) e=true:=λ h=>C5 h;have b2:n+2≤ e->Nat.ble (Nat.succ (Nat.succ n)) e=true:=λ h=>C5 h;refine⟨?_,?_,?_,?_⟩
 · intro h1 h2 h3;subst h1 h2 h3;revert h;simp only[B3];cases rm a c r0 (f n z)<;>simp
 · intro h1 h2 hg;subst h1;rw[b1 h2] at h;have d:Nat.beq (Nat.land (Nat.sub z x) g) g=true:=hg;rw[d] at h;revert h;simp only[B3]
   cases x5 c r0 (f (Nat.succ n) (Nat.sub z x))<;>simp
 · intro h1 h2;subst h1;rw[b1 h2] at h
   cases d:Nat.beq (Nat.land (Nat.sub z x) g) g<;>rw[d] at h<;>revert h<;>simp only[B3,B4]
   · cases d7 f g (Nat.succ n) (x5 a r0) (Nat.sub z y)<;>simp
   · cases d7 f g (Nat.succ n) (x5 a r0) (Nat.sub z y)<;>simp
 · intro h2 hg;rw[b1 (by omega),b2 h2] at h;have d:Nat.beq (Nat.land (Nat.sub z x) g) g=true:=hg;rw[d] at h;revert h;simp only[B3]
   cases d7 f g (Nat.succ (Nat.succ n)) (λ h=>h r0) (Nat.sub (Nat.sub z x) y)<;>simp
lemma Live.rel {R':ℕ->ℕ}{m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S)(e:∀ d a b,Al R d a b->Al R' d a b):Live R' m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab hal _ ih=>exact .bi hab (e _ _ _ hal) ih
lemma Bi.rel {R':ℕ->ℕ}{a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(j:∀ d a b,Al R d a b->Al R' d a b):Bi R' d a b S S':=by obtain⟨e,U,e1,e2,f⟩:=h;exact⟨e,U,e1,e2,j _ _ _ f⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma ab8 {t k k' z:ℕ}{r:Y W}{S:I ℕ}(e:StOk P T l k t z r S)(n:Min R m T k' t S)(hk:k'≤ k)(hn:r.length+t=k+1):az (pos' t) (e7 (pos' t) l r) r []=false:=by
 cases f:az (pos' t) (e7 (pos' t) l r) r [] with
 | false=>rfl
 | true =>
   exfalso;have hs:=n.size;have v:=e.rep.card;have h1:0< S.card:=n.1.pos;have d:S.card+t=k'+1:=by omega
   rw[kq e.spok] at f;· simp at f
   · have h0:r.Pairwise (λ a b=>a.s≠b.s):=D7.1 e.rep.1;refine h0.imp_of_mem λ{a b} ha hb' hab=>?_;by_contra hhit;rw[E1] at hhit;obtain⟨⟨s,j,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=bp hhit
     have hu:∀ w,∀ i,(Nat.land (sp (pos' t) l w) (e7 (pos' t) l r)).testBit i=true->AA.testBit i=true:=by intro w i hi;simp only[nl,A7,c8,B2] at hi;exact(X.lg i hi.1.1).2
     obtain⟨i2,b1,b2,b3⟩:=d4 l7 (hu b.s) j x1;obtain⟨i1,a1,a2,a3⟩:=d4 l7 (hu a.s) j x2;obtain⟨j2,d1,d2,d3⟩:=d4 l8 (hu b.s) hs2 y1;obtain⟨j1,c1,c2,c3⟩:=d4 l8 (hu a.s) hs2 y2;obtain⟨l1,u1⟩:=w3 e.rep ha a3;obtain⟨l2,u2⟩:=w3 e.rep hb' b3;obtain⟨l3,u3⟩:=w3 e.rep ha c3;obtain⟨l4,u4⟩:=w3 e.rep hb' d3
     have g1:∀ w∈S,w.testBit i1=w.testBit i2:=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').1 _ _ ⟨s,j,a1,a2,b1,b2⟩ l1 l2
     have g2:∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
     have ma:=e.rep.mem.2 ⟨a,ha,rfl⟩;have mb:=e.rep.mem.2 ⟨b,hb',rfl⟩
     rcases H4 t with rfl|htp
     · have h:pos' 0=false:=by simp[pos']
       rw[h] at u1 u2 u3 u4
       exact an6 n.1 n.2 (by simpa using d) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
     · have h:pos' t=true:=by simp[pos',htp]
       rw[h] at u1 u2 u3 u4
       exact yk n.1 n.2 d (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
   · simp
lemma xq {k t z:ℕ}{r:Y W}{S:I ℕ}{d:J}(n:StOk P T l k t z r S){a b:W}(ha:a∈r)(hb:b∈r)(h:ga (dv d l (e7 d l r) a) (dv d l (e7 d l r) b)=true):Ht NN m T d S a.s b.s:=by
 obtain⟨ua,pa,h1,f⟩:=iu n.rep ha;obtain⟨ub,pb,h2,j⟩:=iu n.rep hb;rw[h1,h2] at h;obtain⟨⟨s,e,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=bp h;have v:∀ i,ua.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (f i hi).1).2;have h0:∀ i,ub.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (j i hi).1).2;obtain⟨i1,a1,a2,a3⟩:=d4 l7 v e x1;obtain⟨i2,b1,b2,b3⟩:=d4 l7 h0 e x2;obtain⟨j1,c1,c2,c3⟩:=d4 l8 v hs2 y1;obtain⟨j2,d1,d2,d3⟩:=d4 l8 h0 hs2 y2;obtain⟨l1,u1,p1⟩:=f i1 a3;obtain⟨l2,u2,p2⟩:=j i2 b3;obtain⟨l3,u3,p3⟩:=f j1 c3;obtain⟨l4,u4,p4⟩:=j j2 d3;refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=n.rep.mem.1 hw;exact(n.good w' hw').1 _ _ ⟨s,e,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=n.rep.mem.1 hw;exact(n.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
end sound
lemma nd : ∀ {m:Y HF},m.Pairwise (λ p q=>d8 p q=false)->yu m=false:=by
 intro m
 induction m with
 | nil=>intro _;rfl
 | cons f t ih =>intro h;rw[C4] at h;change(@Bool.rec (λ_=>J) (yu t) true (d6 f t):J)=false;rw[bR,hitsHF_false' h.1,ih h.2];rfl
lemma uu (F:W->HF)(f:HF)(t:Y W):s8 f (t.map F)=(t.filter (λ q=>d8 f (F q))).map F:=by
 induction t with
 | nil=>exact np f
 | cons x t ih =>
  rw[B9,lm,D1]
  cases d8 f (F x)<;>simp[ih]
lemma wq {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 0)(e:v.Pairwise (λ a b=>d8 (F a) (F b)=true->col a.s≠col b.s)):yu (v.map F)=false:=by
 refine nd ?_;rw[D7];refine e.imp_of_mem λ{a b} ha hb h=>?_
 cases hh:d8 (F a) (F b)
 · rfl
 · exfalso;have:=h hh;have:=d a ha;have:=d b hb;omega
lemma bg {d g:Y HF->J}{c:ℕ}(h:d []=false)(j:∀ a t,d (a :: t)=false∨d (a :: t)=@Bool.rec (λ_=>J) (d t) true (g (s8 a t)))(hg:∀ {F:W->HF} {col:ℕ->ℕ} {v:Y W},(∀ w∈v,col w.s≤ c) -> v.Pairwise (λ a b=>d8 (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false){F:W->HF}{col:ℕ->ℕ}:∀ {v:Y W},(∀ w∈v,col w.s≤ c+1) -> v.Pairwise (λ a b=>d8 (F a) (F b)=true->col a.s≠col b.s) -> d (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact h
 | cons w t ih =>
  intro hc hp;rw[C4] at hp
  rcases j (F w) (t.map F) with h0|h1
  · exact h0
  · rw[B9,h1,bR,uu]
    have f:g ((t.filter (λ q=>d8 (F w) (F q))).map F)=false:=by
     let e:ℕ->ℕ:=λ x=>if col x< col w.s then col x else col x - 1;refine hg (col:=e) ?_ ?_
     · intro u hu;rw[C3] at hu;have h0:=hc w (by simp);have h1:=hc u (by simp[hu.1]);have h2:=hp.1 u hu.1 hu.2;dsimp only[e];split_ifs<;>omega
     · refine(hp.2.sublist E6).imp_of_mem λ{a b} ha hb hab hh=>?_;rw[C3] at ha hb;have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh;dsimp only[e];split_ifs<;>omega
    rw[f,B4];exact ih (λ u hu=>hc u (by simp[hu])) hp.2
lemma xd {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 1)(e:v.Pairwise (λ a b=>d8 (F a) (F b)=true->col a.s≠col b.s)):am7 (v.map F)=false :=
 bg (c:=0) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>wq h1 h2) d e
lemma lf {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 2)(e:v.Pairwise (λ a b=>d8 (F a) (F b)=true->col a.s≠col b.s)):xe (v.map F)=false :=
 bg (c:=1) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>xd h1 h2) d e
lemma lh {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 3)(e:v.Pairwise (λ a b=>d8 (F a) (F b)=true->col a.s≠col b.s)):xf (v.map F)=false :=
 bg (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩<;>[left;left;left;left;right]<;>rfl) (λ h1 h2=>lf h1 h2) d e
lemma xg {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 4)(e:v.Pairwise (λ a b=>d8 (F a) (F b)=true->col a.s≠col b.s)):yx (v.map F)=false :=
 bg (c:=3) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩⟩<;>[left;left;left;left;left;right]<;>rfl) (λ h1 h2=>lh h1 h2) d e
def NK (R:ℕ->ℕ)(m T k' t:ℕ)(S:Finset ℕ):Prop := (∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->S1.card< S.card) ∧ ∀ a S1 k0 t0,k'=k0+1->t=t0+1->Un m a S S1->Live R m T k0 t0 S1->S1.card≤ S.card
lemma y4.nodup {v:Y W}{S:I ℕ}(h:y4 v S):v.Nodup:=List.Nodup.of_map _ h.1
lemma xy {R:ℕ->ℕ}{m T k' t:ℕ}{S:I ℕ}(hm:Min R m T k' t S)(hx:k'≤ S.card+t)(av:∀ a:ℕ,a∈S->∃ p q:ℕ,p∈S∧q∈S∧p≠q∧p≠a∧q≠a∧Ht NN m T (pos' t) S p q):NK R m T k' t S:=by
 have he:∀ t',pos' t=true∨t=t'->pos' t=true∨t'=0:=by
  intro t' h;rcases h with h|h;exact A9 h;subst h
  rcases H4 t with h|h;exact A8 h;exact A9 (by simp[pos',h])
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U)->S1=insert (op d a b) U->a∈U->b∉U->False:=by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha j;have z:=hb.1;have h0:op d a b∉insert a (insert b U):=λ h=>hb.fresh hl hm.2 (c7 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h0 (by simp[h]);have eS:insert a (insert b U)=insert b U:=B5 (by simp[ha]);obtain⟨x,f,h1,h2,h3⟩:=lc (N:=NN) (e:=pos' t) hl (hb.min hl hm.2).2 (he t (A8 rfl));rw[A2 hf] at h1;rw[eS,A2 j] at hx;obtain⟨p,q,hp,hq,v,k,n,hh⟩:=av a (by simp);have:=gd z (A8 rfl) hl hp hq (λ e=>absurd e k) (λ_=>j) (λ e=>absurd e n) (λ_=>j) hh;have m1:=d5 (g:=op d a b) hp;have m2:=d5 (g:=op d a b) hq
  have h7:(if p=a∨p=b then op d a b else p)≠(if q=a∨q=b then op d a b else q):=by
   simp only[k,n,H6];have h5:p=b∨p∈U:=by simp at hp;grind
   have h6:q=b∨q∈U:=by simp at hq;grind
   split_ifs with r s s
   · exact absurd (r.trans s.symm) v
   · intro e;exact hf (e ▸ h6.resolve_left s)
   · intro e;exact hf (e ▸ h5.resolve_left r)
   · exact v
  have k1:=h3 _ m1 _ m2 h7 this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
 constructor
 · intro d a b S1 k0 hk' hb hl;by_contra hc;obtain⟨z,U,e1,e2,h9⟩:=id hb;have h0:op d a b∉S:=λ h=>hb.fresh hl (by rw[<-hk'];exact hm.2) (c7 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h0 (by rw[e1];simp[h]);have q0:=(hb.min hl (by rw[<-hk'];exact hm.2)).size.1;have h8:S1.card=U.card+1:=by rw[e2,A2 hf]
   by_cases ha:a∈U
   · by_cases j:b∈U
     · have:S=U:=by rw[e1,B5 j,B5 ha]
       rw[this] at hx;omega
     · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha j
   · by_cases j:b∈U
     · exact kb d b a S1 k0 hk' hb.symm hl U (by rw[e1,E9]) (by rw[e2,i7]) j ha
     · have:S.card=U.card+2:=by rw[e1,A2 (by simp[z,ha]),A2 j]
       omega
 · rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc;obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm.2 (c7 _ _ (by simp[h]));have ha:a∈U:=by by_contra ha;rw[A2 hf,A2 ha] at hc;omega
   have eS:insert a U=U:=B5 ha;obtain⟨x,f,h1,h2,h3⟩:=lc (N:=NN) (e:=true) hl (hu.min hl hm.2).2 (A9 rfl);rw[A2 hf] at h1;rw[eS] at hx;obtain⟨p,q,hp,hq,v,k,n,hh⟩:=av a (by simp);have h4:pos' (t0+1)=true:=by simp[pos']
   rw[h4] at hh;have:=xr hp hq (λ e=>absurd e k) (λ e=>absurd e n) hh;simp only[k,n,if_false] at this;have m1:p∈insert (a^^^m) U:=by rw[eS] at hp;simp[hp]
   have m2:q∈insert (a^^^m) U:=by rw[eS] at hq;simp[hq]
   have k1:=h3 _ m1 _ m2 v this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma f7 {k k' t z:ℕ}{v:Y W}{S:I ℕ}(j:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k) : g4 (pos' t) l (k+1 - t) v.length v=true:=by
 have e:Nat.beq (cov (pos' t) l v) l=true:=by
  rw[H2];apply B1;intro i
  cases d:l.testBit i with
  | false =>
   cases hc:(cov (pos' t) l v).testBit i with
   | false=>rfl
   | true =>obtain⟨w,_,hw⟩:=(j9 _ _ _ _).1 hc;rw[c8,d] at hw;simp at hw
  | true =>obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i d;obtain⟨a,ha,n⟩:=hm.1.cov m1 m2 t1 t2;obtain⟨w,hw,rfl⟩:=j.rep.mem.1 ha;exact(j9 _ _ _ _).2 ⟨w,hw,by rw[c8,d,n];rfl⟩
 have h0:=hm.size;have f:=j.rep.card;have h:v.length≤ k+1 - t:=by omega
 simp only[g4,bR,jw j.spok,C5 h,e,B3]
omit X in
lemma y9 {l o:ℕ}{v:Y W}{S:I ℕ}(z:y4 v S){w:W}(hw:w∈v)(ho:o=e7 true l v)(hb:g3 l o w=true) : ∃ i j,l.testBit i=true∧l.testBit j=true∧Uq NN true S w.s i∧Uq NN true S w.s j ∧ w.s.testBit i≠w.s.testBit j:=by
 subst ho;unfold g3 at hb;dsimp only at hb;rw[bR,bR] at hb;generalize hu:Nat.land (sp true l w.s) (e7 true l v)=u at hb
 cases h0:Nat.beq (Nat.land u w.s) 0 with
 | true=>rw[h0] at hb;simp at hb
 | false =>
  cases h1:Nat.beq (Nat.land u w.s) u with
  | true=>rw[h0,h1] at hb;simp at hb
  | false =>
   have d:(u&&&w.s)≠0:=λ e=>by rw[nl,e] at h0;simp at h0
   have f:(u&&&w.s)≠u:=λ e=>by rw[nl,e] at h1;simp at h1
   obtain⟨i,hi⟩:=E2 d;rw[A7,B2] at hi
   obtain⟨j,hj⟩:∃ j,(u&&&w.s).testBit j≠u.testBit j:=by by_contra hc;push Not at hc;exact f (B1 hc)
   rw[A7] at hj;have k:u.testBit j=true:=by cases h:u.testBit j<;>simp[h] at hj⊢
   have n:w.s.testBit j=false:=by cases h:w.s.testBit j<;>simp[h,k] at hj⊢
   subst hu;obtain⟨li,ui⟩:=w3 z hw hi.1;obtain⟨lj,uj⟩:=w3 z hw k;exact⟨i,j,li,lj,ui,uj,by rw[hi.2,n];decide⟩
omit X in
lemma y7 {l o:ℕ}:∀ {v:Y W},k8 l o v=true->∃ w∈v,g3 l o w=true
 | [],h=>by simp[k8] at h
 | w :: v,h=>by
  change(@Bool.rec (λ_=>J) (k8 l o v) true (g3 l o w):J)=true at h;rw[bR] at h
  cases hb:g3 l o w with
  | true=>exact⟨w,H5,hb⟩
  | false =>rw[hb,B4] at h;obtain⟨w',hw',h'⟩:=y7 h;exact⟨w',E0 _ hw',h'⟩
omit X in
lemma j7 {l o:ℕ}:∀ {v:Y W} {seen:J},g5 l o v seen=true -> (seen=true∧∃ w∈v,g3 l o w=true) ∨ (∃ w1 w2,[w1,w2].Sublist v∧g3 l o w1=true∧g3 l o w2=true)
 | [],_,h=>by simp[g5] at h
 | w :: v,seen,h=>by
  change(@Bool.rec (λ_=>J) (g5 l o v seen) (@Bool.rec (λ_=>J) (g5 l o v true) true seen) (g3 l o w):J)=true at h;rw[bR,bR] at h
  cases hb:g3 l o w with
  | false =>
   rw[hb,B4] at h
   rcases j7 h with ⟨hs,w',hw',h'⟩|⟨w1,w2,hsub,h1,h2⟩
   · exact A9 ⟨hs,w',E0 _ hw',h'⟩
   · exact A8 ⟨w1,w2,hsub.cons w,h1,h2⟩
  | true =>
   rw[hb,B3] at h
   cases seen with
   | true=>exact A9 ⟨rfl,w,H5,hb⟩
   | false =>
    rw[B4] at h
    rcases j7 h with ⟨_,w',hw',h'⟩|⟨w1,w2,hsub,h1,h2⟩
    · exact A8 ⟨w,w',(List.singleton_sublist.2 hw').cons_cons w,hb,h'⟩
    · exact A8 ⟨w1,w2,hsub.cons w,h1,h2⟩
lemma jm {t k k' z:ℕ}{r:Y W}{S:I ℕ}(hr:StOk P T l k t z r S)(n:Min R m T k' t S)(hk:k'≤ k)(hn:r.length+t=k+1)(h0:pos' t=true):k8 l (e7 (pos' t) l r) r=false:=by
 cases h:k8 l (e7 (pos' t) l r) r with
 | false=>rfl
 | true =>
  exfalso;rw[h0] at h;obtain⟨w,hw,e⟩:=y7 h;obtain⟨i,j,li,lj,ui,uj,v⟩:=y9 hr.rep hw rfl e;have hs:=n.size;have f:=hr.rep.card;have d:S.card+t=k'+1:=by omega
  exact v (dz n.1 n.2 d (X.lg _ li).1 (X.lg _ lj).1 (hr.rep.mem.2 ⟨w,hw,rfl⟩) ui uj)
lemma dd {k k' t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(hm:Min R m T k' t S)(hx:k'≤ S.card+t)(q5:pos' t=true)(h2:g5 l (e7 (pos' t) l v) v false=true) : NK R m T k' t S:=by
 rw[q5] at h2
 obtain⟨w1,w2,h5,q3,q4⟩:∃ w1 w2,[w1,w2].Sublist v∧g3 l (e7 true l v) w1=true ∧
   g3 l (e7 true l v) w2=true:=by
  rcases j7 h2 with ⟨hc,_⟩|h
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
  · obtain⟨i,j,li,lj,ui,uj,n⟩:=y9 hs.rep q2 rfl q4;exact⟨w2.s,hs.rep.mem.2 ⟨w2,q2,rfl⟩,λ e=>q0 (h1.trans e.symm),i,j,(X.lg _ li).1,(X.lg _ lj).1,ui,uj,n⟩
  · obtain⟨i,j,li,lj,ui,uj,n⟩:=y9 hs.rep q1 rfl q3;exact⟨w1.s,hs.rep.mem.2 ⟨w1,q1,rfl⟩,h1,i,j,(X.lg _ li).1,(X.lg _ lj).1,ui,uj,n⟩
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U) ->
   S1=insert (op d a b) U->a∈U->b∉U->False:=by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha f;have h7:=hb.1;have h9:op d a b∉insert a (insert b U):=λ h=>hb.fresh hl hm.2 (c7 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h9 (by simp[h]);have eS:insert a (insert b U)=insert b U:=B5 (by simp[ha]);have h3:=hb.min hl hm.2;have h6:=h3.size.1;rw[A2 hf] at h6;rw[eS,A2 f] at hx;have h0:(insert (op d a b) U).card+t=k0+1:=by rw[A2 hf];omega
  obtain⟨p,hp,h4,i,j,li,lj,ui,uj,n⟩:=av a;have vi:=f5 (A9 rfl) hl li hp (λ e=>absurd e h4) (λ_=>f) ui;have vj:=f5 (A9 rfl) hl lj hp (λ e=>absurd e h4) (λ_=>f) uj;have h8:=dz hl h3.2 h0 li lj (d5 (g:=op d a b) hp) vi vj;rw[k5 h7 ui vi,k5 h7 uj vj] at h8;exact n h8
 constructor
 · intro d a b S1 k0 hk' hb hl;by_contra hc;obtain⟨h7,U,e1,e2,_⟩:=id hb;have h9:op d a b∉S:=λ h=>hb.fresh hl (by rw[<-hk'];exact hm.2) (c7 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h9 (by rw[e1];simp[h]);have q7:=(hb.min hl (by rw[<-hk'];exact hm.2)).size.1;have q6:S1.card=U.card+1:=by rw[e2,A2 hf]
   by_cases ha:a∈U
   · by_cases f:b∈U
     · have:S=U:=by rw[e1,B5 f,B5 ha]
       rw[this] at hx;omega
     · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha f
   · by_cases f:b∈U
     · exact kb d b a S1 k0 hk' hb.symm hl U (by rw[e1,E9]) (by rw[e2,i7]) f ha
     · have:S.card=U.card+2:=by
        rw[e1,A2 (by simp[h7,ha]),A2 f]
       omega
 · rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc;obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm.2 (c7 _ _ (by simp[h]))
   have ha:a∈U:=by by_contra ha;rw[A2 hf,A2 ha] at hc;omega
   have eS:insert a U=U:=B5 ha;have h3:=hu.min hl hm.2;have h6:=h3.size.1;rw[A2 hf] at h6;rw[eS] at hx;have h0:(insert (a^^^m) U).card+t0=k0+1:=by rw[A2 hf];omega
   obtain⟨p,hp,h4,i,j,li,lj,ui,uj,n⟩:=av a;have vi:=k7 li (λ e=>absurd e h4) hp ui;have vj:=k7 lj (λ e=>absurd e h4) hp uj;simp only[h4,if_false] at vi vj;have mp:p∈insert (a^^^m) U:=by rw[eS] at hp;simp[hp]
   exact n (dz hl h3.2 h0 li lj mp vi vj)
omit X in
lemma ds (a b:BV):b9 a b=b9 b a:=by
 unfold b9;simp only[bR,nl];rw[F8 b.g1 a.g0,F8 b.g0 a.g1,F8 b.g1 a.g1,F8 b.g0 a.g0]
 cases Nat.beq (a.g1&&&b.g0) 0<;>cases Nat.beq (a.g0&&&b.g1) 0<;>rfl
omit X in
lemma iy (f:BV):f6 f []=false:=by cases f;rfl
omit X in
lemma w7 (f e:BV)(m:Y BV):f6 f (e :: m)=@Bool.rec (λ_=>J) (f6 f m) true (b9 f e):=by
 cases f;cases e;unfold f6 b9;dsimp only
 cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>rfl
omit X in
lemma ut (f:BV):bl f []=[]:=by cases f;rfl
omit X in
lemma nn (f e:BV)(m:Y BV):bl f (e :: m)=@Bool.rec (λ_=>Y BV) (bl f m) (e :: bl f m) (b9 f e):=by
 cases f;cases e;unfold bl b9;dsimp only
 cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>rfl
omit X in
lemma lq {f:BV}{m:Y BV}(h:∀ e∈m,b9 f e=false):f6 f m=false:=by
 induction m with
 | nil=>exact iy f
 | cons e m ih=>rw[w7,bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
omit X in
lemma aq {f:BV}{m:Y BV}(h:f6 f m=true):∃ e∈m,b9 f e=true:=by
 induction m with
 | nil=>rw[iy] at h;simp at h
 | cons e m ih =>
  rw[w7] at h
  cases h1:b9 f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
omit X in
lemma dn : ∀ {m:Y BV},m.Pairwise (λ p q=>b9 p q=false)->aj m=false
 | [],_=>rfl
 | f :: t,h=>by
  rw[C4] at h;change(@Bool.rec (λ_=>J) (aj t) true (f6 f t):J)=false;rw[bR,lq h.1,dn h.2];rfl
omit X in
lemma xj (F:W->BV)(f:BV)(t:Y W) : bl f (t.map F)=(t.filter (λ q=>b9 f (F q))).map F:=by
 induction t with
 | nil=>exact ut f
 | cons x t ih =>
  rw[B9,nn,D1]
  cases b9 f (F x)<;>simp[ih]
omit X in
lemma ik {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 1)(e:v.Pairwise (λ a b=>b9 (F a) (F b)=true->col a.s≠col b.s)):aj (v.map F)=false:=by
 refine dn ?_;rw[D7];refine e.imp_of_mem λ{a b} ha hb h=>?_
 cases hh:b9 (F a) (F b)
 · rfl
 · exfalso;have:=h hh;have:=d a ha;have:=d b hb;omega
omit X in
lemma iq {d g:Y BV->J}{c:ℕ}(h:d []=false)(j:∀ a t,d (a :: t)=false∨d (a :: t)=@Bool.rec (λ_=>J) (d t) true (g (bl a t)))(hg:∀ {F:W->BV} {col:ℕ->ℕ} {v:Y W},(∀ w∈v,col w.s< c) -> v.Pairwise (λ a b=>b9 (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false){F:W->BV}{col:ℕ->ℕ}:∀ {v:Y W},(∀ w∈v,col w.s< c+1) -> v.Pairwise (λ a b=>b9 (F a) (F b)=true->col a.s≠col b.s) -> d (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact h
 | cons w t ih =>
  intro hc hp;rw[C4] at hp
  rcases j (F w) (t.map F) with h0|h1
  · exact h0
  · rw[B9,h1,bR,xj]
    have f:g ((t.filter (λ q=>b9 (F w) (F q))).map F)=false:=by
     let e:ℕ->ℕ:=λ x=>if col x< col w.s then col x else col x - 1;refine hg (col:=e) ?_ ?_
     · intro u hu;rw[C3] at hu;have h0:=hc w (by simp);have h1:=hc u (by simp[hu.1]);have h2:=hp.1 u hu.1 hu.2;dsimp only[e];split_ifs<;>omega
     · refine(hp.2.sublist E6).imp_of_mem λ{a b} ha hb hab hh=>?_;rw[C3] at ha hb;have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh;dsimp only[e];split_ifs<;>omega
    rw[f,B4];exact ih (λ u hu=>hc u (by simp[hu])) hp.2
omit X in
lemma ul {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 2)(e:v.Pairwise (λ a b=>b9 (F a) (F b)=true->col a.s≠col b.s)):af7 (v.map F)=false :=
 iq (c:=1) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>ik h1 h2) d e
omit X in
lemma up {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 3)(e:v.Pairwise (λ a b=>b9 (F a) (F b)=true->col a.s≠col b.s)):ld (v.map F)=false :=
 iq (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>ul h1 h2) d e
omit X in
lemma m0 {x y:Y BV}{e:BV}:e∈k9 x y ↔ e∈x∨e∈y:=by
 induction x with
 | nil=>simp[k9]
 | cons a x ih=>change e∈a :: k9 x y ↔ _;simp only[A3,ih,or_assoc]
def n8 (F:W->BV)(r:List W)(col:ℕ->ℕ)(c:CmB):Prop := ∃ κ≤ 1,(∀ e∈c.a,∃ w∈r,F w=e∧col w.s=κ) ∧ ∀ e∈c.b,∃ w∈r,F w=e∧col w.s=1 - κ
omit X in
lemma xt {F:W->BV}{r:Y W}{col:ℕ->ℕ}{w:W}(q5:col w.s< 2)(h7:∀ w'∈r,b9 (F w) (F w')=true->col w.s≠col w'.s) : ∀ (cs:Y CmB) (S O:Y BV) (Q:Y CmB), (∀ c∈cs,n8 F r col c)->(∀ c∈Q,n8 F (w :: r) col c) -> (∀ e∈S,∃ u∈w :: r,F u=e∧col u.s=col w.s) -> (∀ e∈O,∃ u∈w :: r,F u=e∧col u.s=1 - col w.s) -> ∃ cs',(∀ c∈cs',n8 F (w :: r) col c)∧∀ k,gi k (F w) cs S O Q=k cs':=by
 intro cs;induction cs with
 | nil =>
  intro S O Q _ hQ hS hO;refine⟨⟨S,O⟩ :: Q,λ c hc=>?_,λ k=>rfl⟩;simp only[A3] at hc
  rcases hc with rfl|hc
  · exact⟨col w.s,by omega,hS,hO⟩
  · exact hQ c hc
 | cons c cs ih =>
  intro S O Q hcs hQ hS hO;obtain⟨κ,hκ,h0,f⟩:=hcs c (by simp);have j:∀ c'∈cs,n8 F r col c':=λ c' hc'=>hcs c' (by simp[hc'])
  have d:∀ k,gi k (F w) (c :: cs) S O Q =
    @Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (gi k (F w) cs S O (c :: Q)) (gi k (F w) cs (k9 c.a S) (k9 c.b O) Q) (f6 (F w) c.b))
     (@Bool.rec (λ_=>J) (gi k (F w) cs (k9 c.b S) (k9 c.a O) Q) false (f6 (F w) c.b))
     (f6 (F w) c.a):=λ_=>rfl
  cases h1:f6 (F w) c.a with
  | true =>
   obtain⟨ea,q1,q3⟩:=aq h1;obtain⟨ua,q2,rfl,h8⟩:=h0 ea q1;have q4:col w.s≠κ:=by rw[<-h8];exact h7 ua q2 q3
   cases h2:f6 (F w) c.b with
   | true =>
    obtain⟨eb,h4,h6⟩:=aq h2;obtain⟨ub,h5,rfl,n⟩:=f eb h4;have h9:col w.s≠1 - κ:=by rw[<-n];exact h7 ub h5 h6
    omega
   | false =>
    obtain⟨cs',z,v⟩:=ih (k9 c.b S) (k9 c.a O) Q j hQ
     (λ e he=>by
      rcases m0.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=f e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases m0.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=h0 e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
  | false =>
   cases h2:f6 (F w) c.b with
   | true =>
    obtain⟨eb,h4,h6⟩:=aq h2;obtain⟨ub,h5,rfl,n⟩:=f eb h4;have h9:col w.s≠1 - κ:=by rw[<-n];exact h7 ub h5 h6
    obtain⟨cs',z,v⟩:=ih (k9 c.a S) (k9 c.b O) Q j hQ
     (λ e he=>by
      rcases m0.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=h0 e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases m0.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=f e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
   | false =>
    have q0:n8 F (w :: r) col c :=
     ⟨κ,hκ,λ e he=>by obtain⟨u,hu,h1',h2'⟩:=h0 e he;exact⟨u,by simp[hu],h1',h2'⟩,
      λ e he=>by obtain⟨u,hu,h1',h2'⟩:=f e he;exact⟨u,by simp[hu],h1',h2'⟩⟩
    obtain⟨cs',z,v⟩:=ih S O (c :: Q) j (λ c' hc'=>by simp at hc';rcases hc' with rfl|hc';exact q0;exact hQ c' hc') hS hO
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
omit X in
lemma js {F:W->BV}{col:ℕ->ℕ}:∀ (v r:Y W) (cs:Y CmB), (∀ w∈v,col w.s< 2)->(∀ c∈cs,n8 F r col c) -> (∀ w∈v,∀ w'∈r,b9 (F w) (F w')=true->col w.s≠col w'.s) -> v.Pairwise (λ a b=>b9 (F b) (F a)=true->col b.s≠col a.s) -> ng (v.map F) cs=true:=by
 intro v;induction v with
 | nil=>intros;rfl
 | cons w v ih =>
  intro r cs hc hcs hvr hpw;rw[C4] at hpw
  obtain⟨f,e,d⟩:=xt (F:=F) (r:=r) (col:=col) (w:=w) (hc w (by simp)) (hvr w (by simp))
   cs [F w] [] [] hcs (by simp) (by simp) (by simp)
  change gi (ng (v.map F)) (F w) cs [F w] [] []=true;rw[d]
  exact ih (w :: r) f (λ u hu=>hc u (by simp[hu])) e
   (λ u hu w' hw'=>by
    simp only[A3] at hw';rcases hw' with rfl|hw'
    · exact hpw.1 u hu
    · exact hvr u (by simp[hu]) w' hw') hpw.2
omit X in
lemma wt {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 2)(e:v.Pairwise (λ a b=>b9 (F a) (F b)=true->col a.s≠col b.s)) : ng (v.map F) []=true :=
 js v [] [] d (by simp) (by simp) (e.imp λ h hh=>C9 (h (by rwa[ds])))
omit X in
lemma lr {ρ:BV->BV->J}{f:BV}{m:Y BV}(h:∀ e∈m,ρ f e=false):m7 ρ f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>change(@Bool.rec (λ_=>J) (m7 ρ f m) true (ρ f e):J)=false;rw[bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
omit X in
lemma ar {ρ:BV->BV->J}{f:BV}{m:Y BV}(h:m7 ρ f m=true):∃ e∈m,ρ f e=true:=by
 induction m with
 | nil=>simp[m7] at h
 | cons e m ih =>
  change(@Bool.rec (λ_=>J) (m7 ρ f m) true (ρ f e):J)=true at h
  cases h1:ρ f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
omit X in
lemma dp {ρ:BV->BV->J}:∀ {m:Y BV},m.Pairwise (λ p q=>ρ p q=false)->qj ρ m=false
 | [],_=>rfl
 | f :: t,h=>by
  rw[C4] at h;change(@Bool.rec (λ_=>J) (qj ρ t) true (m7 ρ f t):J)=false;rw[bR,lr h.1,dp h.2];rfl
omit X in
lemma xk {ρ:BV->BV->J}(F:W->BV)(f:BV)(t:Y W) : it ρ f (t.map F)=(t.filter (λ q=>ρ f (F q))).map F:=by
 induction t with
 | nil=>rfl
 | cons x t ih =>
  change(@Bool.rec (λ_=>Y BV) (it ρ f (t.map F)) (F x :: it ρ f (t.map F)) (ρ f (F x)):Y BV)=_;rw[D1]
  cases ρ f (F x)<;>simp[ih]
omit X in
lemma ud {ρ:BV->BV->J}{F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 1)(e:v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s)):qj ρ (v.map F)=false:=by
 refine dp ?_;rw[D7];refine e.imp_of_mem λ{a b} ha hb h=>?_
 cases hh:ρ (F a) (F b)
 · rfl
 · exfalso;have:=h hh;have:=d a ha;have:=d b hb;omega
omit X in
lemma ir {ρ:BV->BV->J}{d g:Y BV->J}{c:ℕ}(h:d []=false)(j:∀ a t,d (a :: t)=false∨d (a :: t)=@Bool.rec (λ_=>J) (d t) true (g (it ρ a t)))(hg:∀ {F:W->BV} {col:ℕ->ℕ} {v:Y W},(∀ w∈v,col w.s< c) -> v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false){F:W->BV}{col:ℕ->ℕ}:∀ {v:Y W},(∀ w∈v,col w.s< c+1) -> v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s) -> d (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact h
 | cons w t ih =>
  intro hc hp;rw[C4] at hp
  rcases j (F w) (t.map F) with h0|h1
  · exact h0
  · rw[B9,h1,bR,xk]
    have f:g ((t.filter (λ q=>ρ (F w) (F q))).map F)=false:=by
     let e:ℕ->ℕ:=λ x=>if col x< col w.s then col x else col x - 1;refine hg (col:=e) ?_ ?_
     · intro u hu;rw[C3] at hu;have h0:=hc w (by simp);have h1:=hc u (by simp[hu.1]);have h2:=hp.1 u hu.1 hu.2;dsimp only[e];split_ifs<;>omega
     · refine(hp.2.sublist E6).imp_of_mem λ{a b} ha hb hab hh=>?_;rw[C3] at ha hb;have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh;dsimp only[e];split_ifs<;>omega
    rw[f,B4];exact ih (λ u hu=>hc u (by simp[hu])) hp.2
omit X in
lemma um {ρ:BV->BV->J}{F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 2)(e:v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s)):af8 ρ (v.map F)=false :=
 ir (c:=1) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>ud h1 h2) d e
omit X in
lemma ur {ρ:BV->BV->J}{F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 3)(e:v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s)):qp ρ (v.map F)=false :=
 ir (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>um h1 h2) d e
omit X in
lemma lv {ρ:BV->BV->J}{F:W->BV}{r:Y W}{col:ℕ->ℕ}{w:W}(q5:col w.s< 2)(h7:∀ w'∈r,ρ (F w) (F w')=true->col w.s≠col w'.s) : ∀ (cs:Y CmB) (S O:Y BV) (Q:Y CmB), (∀ c∈cs,n8 F r col c)->(∀ c∈Q,n8 F (w :: r) col c) -> (∀ e∈S,∃ u∈w :: r,F u=e∧col u.s=col w.s) -> (∀ e∈O,∃ u∈w :: r,F u=e∧col u.s=1 - col w.s) -> ∃ cs',(∀ c∈cs',n8 F (w :: r) col c)∧∀ k,bv ρ k (F w) cs S O Q=k cs':=by
 intro cs;induction cs with
 | nil =>
  intro S O Q _ hQ hS hO;refine⟨⟨S,O⟩ :: Q,λ c hc=>?_,λ k=>rfl⟩;simp only[A3] at hc
  rcases hc with rfl|hc
  · exact⟨col w.s,by omega,hS,hO⟩
  · exact hQ c hc
 | cons c cs ih =>
  intro S O Q hcs hQ hS hO;obtain⟨κ,hκ,h0,f⟩:=hcs c (by simp);have j:∀ c'∈cs,n8 F r col c':=λ c' hc'=>hcs c' (by simp[hc'])
  have d:∀ k,bv ρ k (F w) (c :: cs) S O Q =
    @Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (bv ρ k (F w) cs S O (c :: Q)) (bv ρ k (F w) cs (k9 c.a S) (k9 c.b O) Q) (m7 ρ (F w) c.b))
     (@Bool.rec (λ_=>J) (bv ρ k (F w) cs (k9 c.b S) (k9 c.a O) Q) false (m7 ρ (F w) c.b))
     (m7 ρ (F w) c.a):=λ_=>rfl
  cases h1:m7 ρ (F w) c.a with
  | true =>
   obtain⟨ea,q1,q3⟩:=ar h1;obtain⟨ua,q2,rfl,h8⟩:=h0 ea q1;have q4:col w.s≠κ:=by rw[<-h8];exact h7 ua q2 q3
   cases h2:m7 ρ (F w) c.b with
   | true =>
    obtain⟨eb,h4,h6⟩:=ar h2;obtain⟨ub,h5,rfl,n⟩:=f eb h4;have h9:col w.s≠1 - κ:=by rw[<-n];exact h7 ub h5 h6
    omega
   | false =>
    obtain⟨cs',z,v⟩:=ih (k9 c.b S) (k9 c.a O) Q j hQ
     (λ e he=>by
      rcases m0.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=f e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases m0.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=h0 e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
  | false =>
   cases h2:m7 ρ (F w) c.b with
   | true =>
    obtain⟨eb,h4,h6⟩:=ar h2;obtain⟨ub,h5,rfl,n⟩:=f eb h4;have h9:col w.s≠1 - κ:=by rw[<-n];exact h7 ub h5 h6
    obtain⟨cs',z,v⟩:=ih (k9 c.a S) (k9 c.b O) Q j hQ
     (λ e he=>by
      rcases m0.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=h0 e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases m0.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=f e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
   | false =>
    have q0:n8 F (w :: r) col c :=
     ⟨κ,hκ,λ e he=>by obtain⟨u,hu,h1',h2'⟩:=h0 e he;exact⟨u,by simp[hu],h1',h2'⟩,
      λ e he=>by obtain⟨u,hu,h1',h2'⟩:=f e he;exact⟨u,by simp[hu],h1',h2'⟩⟩
    obtain⟨cs',z,v⟩:=ih S O (c :: Q) j (λ c' hc'=>by simp at hc';rcases hc' with rfl|hc';exact q0;exact hQ c' hc') hS hO
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
omit X in
lemma jt {ρ:BV->BV->J}{F:W->BV}{col:ℕ->ℕ}:∀ (v r:Y W) (cs:Y CmB), (∀ w∈v,col w.s< 2)->(∀ c∈cs,n8 F r col c) -> (∀ w∈v,∀ w'∈r,ρ (F w) (F w')=true->col w.s≠col w'.s) -> v.Pairwise (λ a b=>ρ (F b) (F a)=true->col b.s≠col a.s) -> ue ρ (v.map F) cs=true:=by
 intro v;induction v with
 | nil=>intros;rfl
 | cons w v ih =>
  intro r cs hc hcs hvr hpw;rw[C4] at hpw
  obtain⟨f,e,d⟩:=lv (F:=F) (r:=r) (col:=col) (w:=w) (hc w (by simp)) (hvr w (by simp))
   cs [F w] [] [] hcs (by simp) (by simp) (by simp)
  change bv ρ (ue ρ (v.map F)) (F w) cs [F w] [] []=true;rw[d]
  exact ih (w :: r) f (λ u hu=>hc u (by simp[hu])) e
   (λ u hu w' hw'=>by
    simp only[A3] at hw';rcases hw' with rfl|hw'
    · exact hpw.1 u hu
    · exact hvr u (by simp[hu]) w' hw') hpw.2
def tkF (G:W->BV)(u:W):BV:=if u.s % 2=0 then G u else z7 (G u)
def tkC (σ:ℕ->Bool)(n:ℕ):ℕ:=if σ (n / 2)=decide (n % 2=0) then 1 else 0
omit X in
lemma na {F:W->BV}{r:Y W}{col:ℕ->ℕ}{c:CmB}{u:W}(h:n8 F r col c):n8 F (u :: r) col c:=by obtain⟨κ,hκ,h1,h2⟩:=h;exact⟨κ,hκ,λ e he=>let ⟨w,hw,hh⟩:=h1 e he;⟨w,by simp[hw],hh⟩,λ e he=>let ⟨w,hw,hh⟩:=h2 e he;⟨w,by simp[hw],hh⟩⟩
omit X in
lemma wu {G:W->BV}{σ:ℕ->J}(j:∀ w n,G {w with s:=n}=G w) :
  ∀ (v r:Y W) (cs:Y CmB),(∀ c∈cs,n8 (tkF G) r (tkC σ) c) ->
  (∀ w∈v,∀ w'∈r,b9 (G w) (tkF G w')=true->tkC σ (2*w.s)≠tkC σ w'.s) ->
  v.Pairwise (λ a b=>(b9 (G b) (G a)=true->σ b.s≠σ a.s)∧(b9 (G b) (z7 (G a))=true->σ b.s=σ a.s)) ->
  yv (v.map G) cs=true:=by
 intro v;induction v with
 | nil=>intros;rfl
 | cons w v ih =>
  intro r cs hcs hvr hpw;rw[C4] at hpw;have e0:tkF G {w with s:=2*w.s}=G w:=by simp[tkF,j]
  have e1:tkF G {w with s:=2*w.s+1}=z7 (G w):=by simp[tkF,j,Nat.add_mod]
  have c0:∀ s,tkC σ (2*s)=if σ s=true then 1 else 0:=by intro s;simp[tkC]
  have c1:∀ s,tkC σ (2*s+1)=if σ s=false then 1 else 0:=by
   intro s;have:(2*s+1) / 2=s:=by omega
   simp[tkC,this,Nat.add_mod]
  obtain⟨h,f,d⟩:=lv (ρ:=b9) (F:=tkF G) (r:={w with s:=2*w.s+1} :: r) (col:=tkC σ) (w:={w with s:=2*w.s})
   (by dsimp only;rw[c0];split_ifs<;>omega)
   (λ w' hw' hc=>by
    simp only[A3] at hw'
    rcases hw' with rfl|hw'
    · dsimp only;rw[c0,c1];cases σ w.s<;>simp
    · rw[e0] at hc;exact hvr w (by simp) w' hw' hc)
   cs [G w] [z7 (G w)] [] (λ c hc=>na (hcs c hc)) (by simp)
   (by simp only[A1];rintro e rfl;exact⟨_,H5 ..,e0,rfl⟩)
   (by simp only[A1];rintro e rfl;exact⟨_,E0 _ (H5 ..),e1,by dsimp only;rw[c0,c1];cases σ w.s<;>simp⟩)
  rw[e0] at d;change bv b9 (yv (v.map G)) (G w) cs [G w] [z7 (G w)] []=true;rw[d];refine ih _ h f (λ u hu w' hw' hc=>?_) hpw.2;simp only[A3] at hw'
  rcases hw' with rfl|rfl|hw'
  · rw[e0] at hc;have:=(hpw.1 u hu).1 hc;dsimp only;rw[c0,c0];revert this;cases σ u.s<;>cases σ w.s<;>simp
  · rw[e1] at hc;have:=(hpw.1 u hu).2 hc;dsimp only;rw[c0,c1];revert this;cases σ u.s<;>cases σ w.s<;>simp
  · exact hvr u (by simp[hu]) w' hw' hc
def b7 (o:Nat)(w:W):Bool:=!Nat.beq (Nat.land w.sp0 o) 0&&!Nat.beq (Nat.land w.spN o) 0
omit X in
lemma m3 (o:ℕ)(v:Y W):c9 o v=(v.filter (b7 o)).map (i5 o):=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  change @Bool.rec (λ_=>Y BV)
   (@Bool.rec (λ_=>Y BV) (i5 o w :: c9 o v) (c9 o v) (Nat.beq (Nat.land w.spN o) 0))
   (c9 o v) (Nat.beq (Nat.land w.sp0 o) 0)=_
  rw[ih,D1];unfold b7
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0<;>simp[h0,h1]
omit X in
lemma m9 {l:ℕ}{w:W}(h:SpOk l w)(i:ℕ) : w.sp0.testBit i=(l.testBit i&&w.s.testBit i&&!w.s.testBit (NN+i)):=by
 rw[h.es0,c8];simp only[c5,B4]
 cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
omit X in
lemma t6 {l:ℕ}{w:W}(h:SpOk l w)(i:ℕ) : w.spN.testBit i=(l.testBit i&&!w.s.testBit i&&w.s.testBit (NN+i)):=by
 rw[h.esN,h.ep,h.eq];simp only[nl,nx,wl,B8,A7,D6]
 cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
omit X in
lemma e8 {l i:ℕ}{v:Y W}{S:I ℕ}(j:y4 v S){w:W}(k:w∈v)(f:SpOk l w)(h:(Nat.land w.sp0 (e7 true l v)).testBit i=true) : l.testBit i=true∧Uq NN true S w.s i∧w.s.testBit i=true∧w.s.testBit (NN+i)=false:=by
 simp only[nl,A7,m9 f,B2,F6] at h;obtain⟨⟨⟨d,e⟩,hs2⟩,hoi⟩:=h
 have hu:(Nat.land (sp true l w.s) (e7 true l v)).testBit i=true:=by simp only[nl,A7,c8,c5,B3,d,e,hs2,hoi];rfl
 obtain⟨_,uq⟩:=w3 j k hu;exact⟨d,uq,e,hs2⟩
omit X in
lemma e9 {l i:ℕ}{v:Y W}{S:I ℕ}(j:y4 v S){w:W}(k:w∈v)(f:SpOk l w)(h:(Nat.land w.spN (e7 true l v)).testBit i=true) : l.testBit i=true∧Uq NN true S w.s i∧w.s.testBit i=false∧w.s.testBit (NN+i)=true:=by
 simp only[nl,A7,t6 f,B2,F6] at h;obtain⟨⟨⟨d,e⟩,hs2⟩,hoi⟩:=h
 have hu:(Nat.land (sp true l w.s) (e7 true l v)).testBit i=true:=by simp only[nl,A7,c8,c5,B3,d,e,hs2,hoi];rfl
 obtain⟨_,uq⟩:=w3 j k hu;exact⟨d,uq,e,hs2⟩
omit X in
lemma v8 {l o:ℕ}{w:W}(e:SpOk l w):b7 o w=g3 l o w:=by
 have d:Nat.land (Nat.land (sp true l w.s) o) w.s=Nat.land w.sp0 o:=by
  apply B1;intro i;simp only[nl,A7,c8,m9 e,c5,B3]
  cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>cases o.testBit i<;>rfl
 have z:Nat.beq (Nat.land (Nat.land (sp true l w.s) o) w.s) (Nat.land (sp true l w.s) o)=Nat.beq (Nat.land w.spN o) 0:=by
  rw[d];cases h:Nat.beq (Nat.land w.spN o) 0 with
  | true =>
   have h0:w.spN&&&o=0:=A5 h;rw[H2];apply B1;intro i;have b:=congrArg (λ n=>n.testBit i) h0;simp only[A7,G0,t6 e] at b;simp only[nl,A7,m9 e,c8,c5,B3]
   cases f:l.testBit i<;>cases j:w.s.testBit i<;>cases k:w.s.testBit (NN+i)<;>cases v:o.testBit i<;>simp_all
  | false =>
   apply C1.2;intro h1;have h2:=A5 h1
   have h0:w.spN&&&o=0:=by
    apply B1;intro i;have b:=congrArg (λ n=>n.testBit i) h2;simp only[nl,A7,m9 e,c8,c5,B3] at b;simp only[A7,G0,t6 e]
    cases f:l.testBit i<;>cases j:w.s.testBit i<;>cases k:w.s.testBit (NN+i)<;>cases v:o.testBit i<;>simp_all
   rw[show Nat.land w.spN o=0 from h0,F7] at h;simp at h
 unfold b7 g3;dsimp only;rw[bR,bR,z,d]
 cases Nat.beq (Nat.land w.sp0 o) 0<;>cases Nat.beq (Nat.land w.spN o) 0<;>rfl
omit X in
lemma n5 (o:ℕ)(v:Y W):∀ k,b6 o v k=decide (k≤ (v.filter (b7 o)).length):=by
 induction v with
 | nil=>intro k;cases k<;>rfl
 | cons w v ih =>
  intro k
  change(@Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) (b6 o v (Nat.pred k)) true (Nat.beq k 1))
    (b6 o v k) (Nat.beq (Nat.land w.spN o) 0))
   (b6 o v k) (Nat.beq (Nat.land w.sp0 o) 0):J)=_
  rw[D1]
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0
  · have d:b7 o w=true:=by unfold b7;rw[h0,h1];rfl
    simp only[d,ite_true,G9]
    cases k with
    | zero=>change b6 o v 0=_;rw[ih 0];simp
    | succ k' =>
     cases k' with
     | zero=>rfl
     | succ k'' =>
      have e:Nat.beq (k''+2) 1=false:=by rfl
      change @Bool.rec (λ_=>J) (b6 o v (k''+1)) true (Nat.beq (k''+2) 1)=_;rw[e];simp only[ih];simp
  · have d:b7 o w=false:=by unfold b7;rw[h0,h1];rfl
    simp only[d,F9,K2];exact ih k
  · have d:b7 o w=false:=by unfold b7;rw[h0,h1];rfl
    simp only[d,F9,K2];exact ih k
  · have d:b7 o w=false:=by unfold b7;rw[h0,h1];rfl
    simp only[d,F9,K2];exact ih k
omit X in
lemma k4 {l o:ℕ}{v:Y W}(f:∀ w∈v,SpOk l w)(h:b6 o v 2=true):g5 l o v false=true:=by
 rw[n5,G3] at h
 have e:∀ {u:Y W} {seen:J},(∀ w∈u,SpOk l w) ->
   (seen=true∧(u.filter (b7 o)).length ≥ 1∨(u.filter (b7 o)).length ≥ 2) ->
   g5 l o u seen=true:=by
  intro u;induction u with
  | nil=>intro seen _ hs;simp at hs
  | cons w u ih =>
   intro seen hu hs;have hw:=hu w (by simp);have d:∀ x∈u,SpOk l x:=λ x hx=>hu x (by simp[hx]);change(@Bool.rec (λ_=>J) (g5 l o u seen) (@Bool.rec (λ_=>J) (g5 l o u true) true seen) (g3 l o w):J)=true;rw[bR,bR,<-v8 hw];rw[D1] at hs
   cases hb:b7 o w with
   | false =>
    rw[hb] at hs;simp only[F9,K2,B4] at hs⊢
    exact ih d hs
   | true =>
    rw[hb] at hs;simp only[ite_true,B3,G9] at hs⊢
    cases seen with
    | true=>rfl
    | false =>
     simp only[B4];refine ih d (A9 ⟨rfl,?_⟩)
     rcases hs with ⟨hc,_⟩|h2;simp at hc;omega
 exact e f (A8 h)
lemma i0 {k t z:ℕ}{v:Y W}{S:I ℕ}(h:StOk P T l k t z v S){w:W}(n:w∈v)(hb:b7 (e7 true l v) w=true):ic NN m T S w.s:=by
 unfold b7 at hb;simp only[B2,F6] at hb;have d:(Nat.land w.sp0 (e7 true l v))≠0:=λ e=>by rw[e,F7] at hb;simp at hb
 have f:(Nat.land w.spN (e7 true l v))≠0:=λ e=>by rw[e,F7] at hb;simp at hb
 obtain⟨i,hi⟩:=E2 d;obtain⟨j,hj⟩:=E2 f;obtain⟨li,ui,pi,_⟩:=e8 h.rep n (h.spok w n) hi;obtain⟨lj,uj,pj,_⟩:=e9 h.rep n (h.spok w n) hj;exact⟨i,j,(X.lg i li).1,(X.lg j lj).1,ui,uj,pi,pj⟩
lemma e5 {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(f:a∈v)(hb:b∈v){va vb:J}(h:((bif va then Nat.land a.sp0 (e7 true l v) else Nat.land a.spN (e7 true l v))+AA&&&HX) &&& ((bif vb then Nat.land b.sp0 (e7 true l v) else Nat.land b.spN (e7 true l v))+AA&&&HX)≠0) : w4 NN m T S a.s b.s va vb:=by
 obtain⟨k0,e⟩:=E2 h;simp only[A7,B2] at e;rw[af2] at e;obtain⟨s,j,rfl⟩:=w5 e.1.2
 have n:∀ i,(bif va then Nat.land a.sp0 (e7 true l v) else Nat.land a.spN (e7 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases va with
  | true=>exact(X.lg i (e8 d.rep f (d.spok a f) hi).1).2
  | false=>exact(X.lg i (e9 d.rep f (d.spok a f) hi).1).2
 have h0:∀ i,(bif vb then Nat.land b.sp0 (e7 true l v) else Nat.land b.spN (e7 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases vb with
  | true=>exact(X.lg i (e8 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (e9 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨i1,a1,a2,a3⟩:=d4 l7 n j e.1.1;obtain⟨i2,b1,b2,b3⟩:=d4 l7 h0 j e.2.1
 have qa:l.testBit i1=true∧Uq NN true S a.s i1∧a.s.testBit i1=va:=by
  cases va with
  | true=>obtain⟨l1,u1,p1,_⟩:=e8 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=e9 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
 have qb:l.testBit i2=true∧Uq NN true S b.s i2∧b.s.testBit i2=vb:=by
  cases vb with
  | true=>obtain⟨l2,u2,p2,_⟩:=e8 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
  | false=>obtain⟨l2,u2,p2,_⟩:=e9 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
 refine A9 ⟨i1,i2,(X.lg i1 qa.1).1,(X.lg i2 qb.1).1,?_,qa.2.1,qb.2.1,qa.2.2,qb.2.2⟩;intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').1 _ _ ⟨s,j,a1,a2,b1,b2⟩ qa.1 qb.1
lemma e6 {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(f:a∈v)(hb:b∈v){va vb:J}(h:((bif va then Nat.land a.spN (e7 true l v) else Nat.land a.sp0 (e7 true l v))+AA&&&HY) &&& ((bif vb then Nat.land b.spN (e7 true l v) else Nat.land b.sp0 (e7 true l v))+AA&&&HY)≠0) : w4 NN m T S a.s b.s va vb:=by
 obtain⟨k0,e⟩:=E2 h;simp only[A7,B2] at e;rw[af3] at e;obtain⟨s,j,rfl⟩:=w5 e.1.2
 have n:∀ i,(bif va then Nat.land a.spN (e7 true l v) else Nat.land a.sp0 (e7 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases va with
  | true=>exact(X.lg i (e9 d.rep f (d.spok a f) hi).1).2
  | false=>exact(X.lg i (e8 d.rep f (d.spok a f) hi).1).2
 have h0:∀ i,(bif vb then Nat.land b.spN (e7 true l v) else Nat.land b.sp0 (e7 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases vb with
  | true=>exact(X.lg i (e9 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (e8 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨j1,a1,a2,a3⟩:=d4 l8 n j e.1.1;obtain⟨j2,b1,b2,b3⟩:=d4 l8 h0 j e.2.1
 have qa:l.testBit j1=true∧Uq NN true S a.s j1∧a.s.testBit (NN+j1)=va:=by
  cases va with
  | true=>obtain⟨l1,u1,_,p1⟩:=e9 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,_,p1⟩:=e8 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
 have qb:l.testBit j2=true∧Uq NN true S b.s j2∧b.s.testBit (NN+j2)=vb:=by
  cases vb with
  | true=>obtain⟨l2,u2,_,p2⟩:=e9 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
  | false=>obtain⟨l2,u2,_,p2⟩:=e8 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
 refine A8 ⟨j1,j2,(X.lg j1 qa.1).1,(X.lg j2 qb.1).1,?_,qa.2.1,qb.2.1,qa.2.2,qb.2.2⟩;intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').2 _ _ ⟨s,j,a1,a2,b1,b2⟩ qa.1 qb.1
omit X in
lemma f8 {a b c d:ℕ}(h:((a&&&HX)|||(b&&&HY))&&&((c&&&HX)|||(d&&&HY))≠0) : (a&&&HX)&&&(c&&&HX)≠0∨(b&&&HY)&&&(d&&&HY)≠0:=by
 obtain⟨i,hi⟩:=E2 h;have hd:=congrArg (λ n=>n.testBit i) wn;simp only[A7,D5,G0,B2,F1] at hi hd
 rcases hi.1 with hx|hy
 · left;intro e;have h0:=congrArg (λ n=>n.testBit i) e;simp only[A7,G0] at h0;rcases hi.2 with hx2|hy2<;>simp_all
 · right;intro e;have h0:=congrArg (λ n=>n.testBit i) e;simp only[A7,G0] at h0;rcases hi.2 with hx2|hy2<;>simp_all
omit X in
lemma dt {a b:BV}(d:b9 a b=true) : a.g1&&&b.g0≠0∨a.g0&&&b.g1≠0∨(a.g1&&&b.g1≠0∧a.g0&&&b.g0≠0):=by
 have bn:∀ x:ℕ,Nat.beq x 0=false->x≠0:=λ x h e=>by rw[e,F7] at h;simp at h
 unfold b9 at d;simp only[bR,nl] at d
 cases h1:Nat.beq (a.g1&&&b.g0) 0;· exact A9 (bn _ h1)
 cases h2:Nat.beq (a.g0&&&b.g1) 0;· exact A8 (A9 (bn _ h2))
 rw[h1,h2] at d;simp only[B3] at d
 cases h3:Nat.beq (a.g1&&&b.g1) 0
 · rw[h3] at d;simp only[B4] at d
   cases h4:Nat.beq (a.g0&&&b.g0) 0
   · exact A8 (A8 ⟨bn _ h3,bn _ h4⟩)
   · rw[h4] at d;simp at d
 · rw[h3] at d;simp at d
lemma z4 {k t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S){a b:W}(d:a∈v)(hb:b∈v)(f:b9 (i5 (e7 true l v) a) (i5 (e7 true l v) b)=true) : nc NN m T S a.s b.s:=by
 rcases dt f with h|h|⟨h1,h2⟩
 · rcases f8 h with h|h
   · exact A9 (e5 X e d hb (va:=true) (vb:=false) h)
   · exact A9 (e6 X e d hb (va:=true) (vb:=false) h)
 · rcases f8 h with h|h
   · exact A8 (A9 (e5 X e d hb (va:=false) (vb:=true) h))
   · exact A8 (A9 (e6 X e d hb (va:=false) (vb:=true) h))
 · rcases f8 h1 with h1|h1<;>rcases f8 h2 with h2|h2
   · exact A8 (A8 ⟨e5 X e d hb (va:=true) (vb:=true) h1,e5 X e d hb (va:=false) (vb:=false) h2⟩)
   · exact A8 (A8 ⟨e5 X e d hb (va:=true) (vb:=true) h1,e6 X e d hb (va:=false) (vb:=false) h2⟩)
   · exact A8 (A8 ⟨e6 X e d hb (va:=true) (vb:=true) h1,e5 X e d hb (va:=false) (vb:=false) h2⟩)
   · exact A8 (A8 ⟨e6 X e d hb (va:=true) (vb:=true) h1,e6 X e d hb (va:=false) (vb:=false) h2⟩)
lemma fq {k t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S){a b:W}(d:a∈v)(hb:b∈v)(f:b9 (i5 (e7 true l v) a) (z7 (i5 (e7 true l v) b))=true):Cf NN m T S a.s b.s true:=by
 rcases dt f with h|h|⟨h1,h2⟩
 · rcases f8 h with h|h
   · exact A9 (e5 X e d hb (va:=true) (vb:=true) h)
   · exact A9 (e6 X e d hb (va:=true) (vb:=true) h)
 · rcases f8 h with h|h
   · exact A8 (A9 (e5 X e d hb (va:=false) (vb:=false) h))
   · exact A8 (A9 (e6 X e d hb (va:=false) (vb:=false) h))
 · rcases f8 h1 with h1|h1<;>rcases f8 h2 with h2|h2
   · exact A8 (A8 ⟨e5 X e d hb (va:=true) (vb:=false) h1,e5 X e d hb (va:=false) (vb:=true) h2⟩)
   · exact A8 (A8 ⟨e5 X e d hb (va:=true) (vb:=false) h1,e6 X e d hb (va:=false) (vb:=true) h2⟩)
   · exact A8 (A8 ⟨e6 X e d hb (va:=true) (vb:=false) h1,e5 X e d hb (va:=false) (vb:=true) h2⟩)
   · exact A8 (A8 ⟨e6 X e d hb (va:=true) (vb:=false) h1,e6 X e d hb (va:=false) (vb:=true) h2⟩)
lemma qm {k k' t z:ℕ}{v:Y W}{S:I ℕ}(j:StOk P T l k t z v S)(hm:Min R m T k' t S)(ht:0< t) : ∃ f:ℕ->ℕ,(∀ w∈v.filter (b7 (e7 true l v)),f w.s< k'+1 - t - S.card) ∧ ∀ a∈v.filter (b7 (e7 true l v)),∀ b∈v.filter (b7 (e7 true l v)),a.s≠b.s -> yw (i5 (e7 true l v) a) (i5 (e7 true l v) b)=true->f a.s≠f b.s:=by
 obtain⟨f,σ,h⟩:=ni (N:=NN) hm.1 hm.2 ht
 have hb:∀ {w},w∈v.filter (b7 (e7 true l v))->w∈v∧w.s∈S∧ic NN m T S w.s:=λ hw =>
  ⟨F3 hw,j.rep.mem.2 ⟨_,F3 hw,rfl⟩,i0 X j (F3 hw) (C3.1 hw).2⟩
 refine⟨f,λ w hw=>(h _ (hb hw).2.1 (hb hw).2.2).1,λ a ha b hb' hab hc hf=>?_⟩;obtain⟨d,n,ba⟩:=hb ha;obtain⟨e,h0,bb⟩:=hb hb';simp only[yw,B2] at hc;have q:=(h _ n ba).2 _ h0 hab bb hf;have h2:=(q true (fq X j d e hc.2)).1;rw[(q false (z4 X j d e hc.1)).1] at h2;simp at h2
lemma ix {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(e:a∈v)(hb:b∈v){pa pb:J}(n:ga ((bif pa then Nat.land a.sp0 (e7 true l v) else Nat.land a.spN (e7 true l v))+AA) ((bif pb then Nat.land b.sp0 (e7 true l v) else Nat.land b.spN (e7 true l v))+AA)=true) : Ht NN m T true S a.s b.s:=by
 obtain⟨⟨s,f,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=bp n
 have h:∀ i,(bif pa then Nat.land a.sp0 (e7 true l v) else Nat.land a.spN (e7 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases pa with
  | true=>exact(X.lg i (e8 d.rep e (d.spok a e) hi).1).2
  | false=>exact(X.lg i (e9 d.rep e (d.spok a e) hi).1).2
 have j:∀ i,(bif pb then Nat.land b.sp0 (e7 true l v) else Nat.land b.spN (e7 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases pb with
  | true=>exact(X.lg i (e8 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (e9 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨i1,a1,a2,a3⟩:=d4 l7 h f x1;obtain⟨i2,b1,b2,b3⟩:=d4 l7 j f x2;obtain⟨j1,c1,c2,c3⟩:=d4 l8 h hs2 y1;obtain⟨j2,d1,d2,d3⟩:=d4 l8 j hs2 y2
 have qa:∀ {i},(bif pa then Nat.land a.sp0 (e7 true l v) else Nat.land a.spN (e7 true l v)).testBit i=true ->
   l.testBit i=true∧Uq NN true S a.s i∧a.s.testBit i=pa:=by
  intro i hi;cases pa with
  | true=>obtain⟨l1,u1,p1,_⟩:=e8 d.rep e (d.spok a e) hi;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=e9 d.rep e (d.spok a e) hi;exact⟨l1,u1,p1⟩
 have qb:∀ {i},(bif pb then Nat.land b.sp0 (e7 true l v) else Nat.land b.spN (e7 true l v)).testBit i=true ->
   l.testBit i=true∧Uq NN true S b.s i∧b.s.testBit i=pb:=by
  intro i hi;cases pb with
  | true=>obtain⟨l1,u1,p1,_⟩:=e8 d.rep hb (d.spok b hb) hi;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=e9 d.rep hb (d.spok b hb) hi;exact⟨l1,u1,p1⟩
 obtain⟨l1,u1,p1⟩:=qa a3;obtain⟨l2,u2,p2⟩:=qb b3;obtain⟨l3,u3,p3⟩:=qa c3;obtain⟨l4,u4,p4⟩:=qb d3;refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').1 _ _ ⟨s,f,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
omit X in
lemma bq {f:ℕ}{m:Y ℕ}(h:∀ e∈m,ga f e=false) : d6 (g7 f) (m.map g7)=false :=
 hitsHF_false' λ e he=>by obtain⟨e',he',rfl⟩:=D9.1 he;rw[hitHF_mkHF'];exact h e' he'
omit X in
lemma z8 {l o:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : b6 o v 1=k8 l o v:=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  have hw:=e w (by simp);have d:∀ u∈v,SpOk l u:=λ u hu=>e u (by simp[hu]);have hb:b7 o w=g3 l o w:=v8 hw;rw[n5,D1];change _=(@Bool.rec (λ_=>J) (k8 l o v) true (g3 l o w):J);rw[bR,<-hb]
  cases f:b7 o w
  · simp only[B4,F9,K2];rw[<-ih d,n5]
  · simp only[B3,ite_true,G9,G3];omega
omit X in
lemma ed {o:ℕ}{v:Y W}{m:Y ℕ}(h:v.Pairwise (λ a b => ∀ pa pb:J,ga ((bif pa then Nat.land a.sp0 o else Nat.land a.spN o)+AA) ((bif pb then Nat.land b.sp0 o else Nat.land b.spN o)+AA)=false))(n:∀ f∈m,∀ w∈v,∀ p:J,ga ((bif p then Nat.land w.sp0 o else Nat.land w.spN o)+AA) f=false) : t5 o v (m.map g7)=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[C4] at h
  change(@Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (t5 o v (g7 (Nat.add (Nat.land w.spN o) AA) :: g7 (Nat.add (Nat.land w.sp0 o) AA) :: m.map g7)) true (d6 (g7 (Nat.add (Nat.land w.spN o) AA)) (m.map g7)))
     (t5 o v (g7 (Nat.add (Nat.land w.sp0 o) AA) :: m.map g7)) (Nat.beq (Nat.land w.spN o) 0))
    true (d6 (g7 (Nat.add (Nat.land w.sp0 o) AA)) (m.map g7)))
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) (t5 o v (g7 (Nat.add (Nat.land w.spN o) AA) :: m.map g7)) true (d6 (g7 (Nat.add (Nat.land w.spN o) AA)) (m.map g7)))
    (t5 o v (m.map g7)) (Nat.beq (Nat.land w.spN o) 0))
   (Nat.beq (Nat.land w.sp0 o) 0):J)=false
  have j:d6 (g7 (Nat.add (Nat.land w.sp0 o) AA)) (m.map g7)=false :=bq λ f hf=>n f hf w (by simp) true
  have k:d6 (g7 (Nat.add (Nat.land w.spN o) AA)) (m.map g7)=false :=bq λ f hf=>n f hf w (by simp) false
  have d:∀ (p0:J) (m':Y ℕ),
    (∀ f∈m',∀ u∈v,∀ p:J,ga ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false) ->
    ∀ f∈((bif p0 then Nat.land w.sp0 o else Nat.land w.spN o)+AA) :: m',
    ∀ u∈v,∀ p:J,ga ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false:=by
   intro p0 m' hm' f hf u hu p;simp only[A3] at hf
   rcases hf with rfl|hf
   · rw[gb];exact h.1 u hu p0 p
   · exact hm' f hf u hu p
  have e:∀ f∈m,∀ u∈v,∀ p:J,ga ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false :=λ f hf u hu p=>n f hf u (by simp[hu]) p
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0
  · simp only[j,k];exact ih h.2 (d false _ (d true m e))
  · simp only[j];exact ih h.2 (d true m e)
  · simp only[k];exact ih h.2 (d false m e)
  · exact ih h.2 e
omit X in
lemma kw (o:ℕ)(v:Y W)(F:ℕ->J)(w:W)(u:Y W)(d:Y BV) : g6 o v F (w :: u) d = @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (@List.rec _ (λ_=>J) (g6 o v F u [i5 o w]) (λ_ _ _=>@Bool.rec (λ_=>J) (g6 o v F u (i5 o w :: d)) false (f6 (i5 o w) d)) d) (g6 o v F u d) (Nat.beq (Nat.land w.spN o) 0)) (g6 o v F u d) (Nat.beq (Nat.land w.sp0 o) 0):=rfl
omit X in
lemma y8 (o:ℕ)(v:Y W)(F:ℕ->J):∀ (u:Y W) (bs:Y BV), aj ((u.filter (b7 o)).map (i5 o))=false -> (∀ b∈(u.filter (b7 o)).map (i5 o),f6 b bs=false) -> g6 o v F u bs=@List.rec _ (λ_=>J) (l6 o v F) (λ_ t1 _=>@List.rec _ (λ_=>J) (@Bool.rec (λ_=>J) (F 0) false (t5 o v [])) (λ_ _ _=>@Bool.rec (λ_=>J) (F 1) false (t5 o v [])) t1) (((u.filter (b7 o)).map (i5 o)).reverse++bs):=by
 have n:∀ (g:Y BV->J) (b:BV) (bs:Y BV),f6 b bs=false ->
   @List.rec _ (λ_=>J) (g [b])
    (λ_ _ _=>@Bool.rec (λ_=>J) (g (b :: bs)) false (f6 b bs)) bs=g (b :: bs):=by
  intro g b bs h;cases bs with|nil=>rfl|cons _ _=>dsimp only;rw[h]
 intro u;induction u with
 | nil=>intro bs _ _;rfl
 | cons w u ih =>
  intro bs h1 h2;rw[kw];rw[D1] at h1 h2⊢
  cases z:Nat.beq (Nat.land w.sp0 o) 0 with
  | true =>
   have f:b7 o w=false:=by unfold b7;rw[z];rfl
   simp only[f,F9,K2] at h1 h2⊢
   exact ih bs h1 h2
  | false =>
   cases h0:Nat.beq (Nat.land w.spN o) 0 with
   | true =>
    have f:b7 o w=false:=by unfold b7;rw[z,h0];rfl
    simp only[f,F9,K2] at h1 h2⊢
    exact ih bs h1 h2
   | false =>
    have f:b7 o w=true:=by unfold b7;rw[z,h0];rfl
    simp only[f,ite_true,B9,List.reverse_cons,H7,List.singleton_append] at h1 h2⊢
    change @Bool.rec (λ_=>J) (aj ((u.filter (b7 o)).map (i5 o))) true (f6 (i5 o w) ((u.filter (b7 o)).map (i5 o)))=false at h1;rw[bR] at h1
    have k:f6 (i5 o w) ((u.filter (b7 o)).map (i5 o))=false:=by cases hh:f6 (i5 o w) ((u.filter (b7 o)).map (i5 o))<;>simp_all
    have j:aj ((u.filter (b7 o)).map (i5 o))=false:=by rw[k] at h1;exact h1
    have h3:f6 (i5 o w) bs=false:=h2 (i5 o w) (by simp)
    have d:∀ b∈(u.filter (b7 o)).map (i5 o),f6 b (i5 o w :: bs)=false:=by
     intro b hb;rw[w7,bR,h2 b (by simp[hb])]
     have h5:b9 b (i5 o w)=false:=by
      by_contra hc;rw[E1] at hc;have h4:b9 (i5 o w) b=true:=by rwa[ds]
      have:f6 (i5 o w) ((u.filter (b7 o)).map (i5 o))=true:=by
       clear k j h3 h1 h2;generalize (u.filter (b7 o)).map (i5 o)=ms at hb⊢
       induction ms with
       | nil=>simp at hb
       | cons e m ihm =>
        rw[w7,bR];simp only[A3] at hb
        rcases hb with rfl|hb
        · rw[h4];rfl
        · rw[ihm hb];cases b9 (i5 o w) e<;>rfl
      rw[this] at k;simp at k
     rw[h5];rfl
    rw[n (g6 o v F u) (i5 o w) bs h3];exact ih (i5 o w :: bs) j d
omit X in
lemma af0 {i:ℕ}:∀ (xs:Y ℕ) (a b:ℕ),(wm xs a b).testBit i=false -> b.testBit i=false∧(∀ x∈xs,¬(a.testBit i=true∧x.testBit i=true)) ∧ xs.Pairwise (λ x y=>¬(x.testBit i=true∧y.testBit i=true)):=by
 intro xs;induction xs with
 | nil=>intro a b h;exact⟨h,by simp,by simp⟩
 | cons x xs ih =>
  intro a b h;change(wm xs (Nat.lor a x) (Nat.lor b (Nat.land a x))).testBit i=false at h;obtain⟨hb,ha,hp⟩:=ih _ _ h;simp only[no,nl,D5,A7,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at hb;refine⟨hb.1,λ y hy ⟨h1,h2⟩=>?_,C4.2 ⟨λ y hy ⟨h1,h2⟩=>ha y hy ⟨by simp[no,h1],h2⟩,hp⟩⟩;simp only[A3] at hy
  rcases hy with rfl|hy
  · rcases hb.2 with h3|h3<;>simp_all
  · exact ha y hy ⟨by simp[no,h1],h2⟩
omit X in
lemma xi {i:ℕ}:∀ xs:Y ℕ,(xh xs).testBit i=true ↔ ∃ x∈xs,x.testBit i=true:=by
 intro xs;induction xs with
 | nil=>simp[xh]
 | cons x xs ih=>change(Nat.lor x (xh xs)).testBit i=true ↔ _;simp[no,ih]
omit X in
def PP (π:ℕ->Bool)(w:W):Prop:=SpOk l w∧(∀ i,w.c.testBit i=true->(w.sp0|||w.spN).testBit i=true) ∧ ∀ i,l.testBit i=true->f3 NN (π w.s) w.s i=true->w.c.testBit i=true
omit X in
lemma PP.lb {π:ℕ->J}{w:W}(h:PP (l:=l) π w){i:ℕ}(hi:w.c.testBit i=true):l.testBit i=true:=by have:=h.2.1 i hi;simp only[D5,m9 h.1,t6 h.1] at this;revert this;cases l.testBit i<;>simp
lemma uqA {π:ℕ->J}{S:I ℕ}{u:Y W}(n:y4 u S)(f:∀ w∈u,PP (l:=l) π w)
  (hcov:∀ i,Lg NN m T i->∃ w∈S,f3 NN (π w) w i=true) {w:W} (hw:w∈u) {i:ℕ}
  (h:(Nat.land w.c (Nat.xor l (wm (u.map W.c) 0 0))).testBit i=true):l.testBit i=true∧dm NN π S w.s i:=by
 simp only[nl,nx,A7,B8,B2] at h;have hl:=(f w hw).lb h.1;have k:(wm (u.map W.c) 0 0).testBit i=false:=by simpa[hl] using h.2
 have j:=D7.1 (af0 _ 0 0 k).2.2
 haveI:Std.Symm (λ x y:W=>¬(x.c.testBit i=true∧y.c.testBit i=true)):=⟨λ_ _ h h'=>h ⟨h'.2,h'.1⟩⟩
 have d:∀ {a},a∈u->a.s≠w.s->a.c.testBit i=true->False :=λ ha hab h1=>j.forall ha hw (λ e=>hab (congrArg W.s e)) ⟨h1,h.1⟩
 obtain⟨c,hc,hs⟩:=hcov i (X.lg i hl).1;obtain⟨w',hw',rfl⟩:=n.mem.1 hc;have e:w'.s=w.s:=by by_contra hne;exact d hw' hne ((f w' hw').2.2 i hl hs)
 refine⟨hl,by rw[<-e];exact hs,λ c' hc' hne=>?_⟩;obtain⟨w'',hw'',rfl⟩:=n.mem.1 hc';by_contra h3;rw[E1] at h3;exact d hw'' hne ((f w'' hw'').2.2 i hl h3)
omit X in
lemma dh {π:ℕ->J}{S:I ℕ}{w:W}{o:ℕ}(d:SpOk l w)(q:∀ i,(Nat.land w.c o).testBit i=true->dm NN π S w.s i){b:J}(h:Nat.beq (Nat.land (Nat.land w.c o) (bif b then w.sp0 else w.spN)) 0=false):π w.s=b:=by
 obtain⟨i,hi⟩:=E2 (Nat.ne_of_beq_eq_false h);simp only[nl,A7,B2] at hi;have h1:=n6 (q i (by simp[nl,A7,hi.1.1,hi.1.2])).1;have h2:=hi.2
 cases b<;>simp only[B3,B4,m9 d,t6 d,B2] at h2<;>simp_all
lemma al2 {π:ℕ->J}{S:I ℕ}{u:Y W}(j:y4 u S)(f:∀ w∈u,PP (l:=l) π w)
  (hcov:∀ i,Lg NN m T i->∃ w∈S,f3 NN (π w) w i=true):∀ u0:Y W,(∀ w∈u0,w∈u) ->
  ∃ u',r0S (Nat.xor l (wm (u.map W.c) 0 0)) u0=some u'∧u'.map W.s=u0.map W.s∧∀ w∈u',PP (l:=l) π w:=by
 intro u0;induction u0 with
 | nil=>intro _;exact⟨[],rfl,rfl,by simp⟩
 | cons w u0 ih =>
  intro hsub;obtain⟨u',h1,h2,h3⟩:=ih λ x hx=>hsub x (by simp[hx]);have hw:=hsub w (by simp);have d:=f w hw;have q:=λ i hi=>(uqA X j f hcov hw (i:=i) hi).2;simp only[r0S] at h1⊢;rw[h1];dsimp only
  have sp:∀ x,PP (l:=l) π {w with c:=x} ↔ (∀ i,x.testBit i=true->(w.sp0|||w.spN).testBit i=true) ∧
    ∀ i,l.testBit i=true->f3 NN (π w.s) w.s i=true->x.testBit i=true :=
   λ x=>⟨λ h=>h.2,λ h=>⟨by cases d.1;constructor<;>assumption,h⟩⟩
  have fx:∀ b:J,π w.s=b->PP (l:=l) π {w with c:=bif b then w.sp0 else w.spN}:=by
   intro b hb;rw[sp];refine⟨λ i hi=>by cases b<;>simp_all[D5],λ i hl hs=>?_⟩
   rw[hb] at hs;revert hs
   cases b<;>simp[f3,m9 d.1,t6 d.1,hl]
  cases h0:Nat.beq (Nat.land (Nat.land w.c (Nat.xor l (wm (u.map W.c) 0 0))) w.sp0) 0 <;>
   cases e:Nat.beq (Nat.land (Nat.land w.c (Nat.xor l (wm (u.map W.c) 0 0))) w.spN) 0
  · have:=(dh d.1 q (b:=true) h0).symm.trans (dh d.1 q (b:=false) e);simp at this
  · exact⟨_,rfl,by simp[h2],by simpa using ⟨fx true (dh d.1 q (b:=true) h0),h3⟩⟩
  · exact⟨_,rfl,by simp[h2],by simpa using ⟨fx false (dh d.1 q (b:=false) e),h3⟩⟩
  · exact⟨_,rfl,by simp[h2],by simpa using ⟨d,h3⟩⟩
lemma qv {k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){j n:ℕ}(e:∀ i,j.testBit i=true->l.testBit i=true)(f:∀ i,n.testBit i=true->l.testBit i=true)(hh:ga (j+AA) (n+AA)=true) : ∃ i1 i2 j1 j2,j.testBit i1=true∧n.testBit i2=true∧j.testBit j1=true∧n.testBit j2=true ∧ (∀ w∈S,w.testBit i1=w.testBit i2)∧∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):=by
 have hu:∀ {u:ℕ},(∀ i,u.testBit i=true->l.testBit i=true)->∀ i,u.testBit i=true->AA.testBit i=true :=λ h i hi=>(X.lg i (h i hi)).2
 obtain⟨⟨s,d,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=bp hh;obtain⟨i1,a1,a2,a3⟩:=d4 l7 (hu e) d x1;obtain⟨i2,b1,b2,b3⟩:=d4 l7 (hu f) d x2;obtain⟨j1,c1,c2,c3⟩:=d4 l8 (hu e) hs2 y1;obtain⟨j2,d1,d2,d3⟩:=d4 l8 (hu f) hs2 y2;refine⟨i1,i2,j1,j2,a3,b3,c3,d3,λ w hw=>?_,λ w hw=>?_⟩<;>obtain⟨w',hw',rfl⟩:=hs.rep.mem.1 hw
 · exact(hs.good w' hw').1 _ _ ⟨s,d,a1,a2,b1,b2⟩ (e _ a3) (f _ b3)
 · exact(hs.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ (e _ c3) (f _ d3)
omit X in
lemma mt {o:ℕ}{v:Y W}{m:Y ℕ}(d:v.Pairwise (λ a b=>ga ((b.c&&&o)+AA) ((a.c&&&o)+AA)=false))(e:∀ f∈m,∀ w∈v,ga f ((w.c&&&o)+AA)=false):mr o v m=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[C4] at d
  change @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (mr o v (Nat.add (Nat.land w.c o) AA :: m)) true
   (zl (Nat.add (Nat.land w.c o) AA) m)) (mr o v m) (Nat.beq (Nat.land w.c o) 0)=false
  cases Nat.beq (Nat.land w.c o) 0
  · rw[pg (λ f hf=>by rw[gb];exact e f hf w (by simp))]
    exact ih d.2 (λ f hf u hu=>by
     simp only[A3] at hf
     rcases hf with rfl|hf
     · rw[gb];exact d.1 u hu
     · exact e f hf u (by simp[hu]))
  · exact ih d.2 (λ f hf u hu=>e f hf u (by simp[hu]))
omit X in
lemma am4 {f:W->J}:∀ {u:Y W},(∀ w∈u,f w=false) -> @List.rec _ (λ_=>J) false (λ w _ ih=>@Bool.rec (λ_=>J) ih true (f w)) u=false
 | [],_=>rfl
 | w :: u,h=>by
  change @Bool.rec (λ_=>J) _ true (f w)=false;rw[h w (by simp)];exact am4 (λ x hx=>h x (by simp[hx]))
omit X in
lemma gl {o i:ℕ}:∀ {u:Y W},(ps o u).testBit i=true -> ∃ w∈u,Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0=false∧(Nat.land w.c o).testBit i=true
 | [],h=>by simp[ps] at h
 | w :: u,h=>by
  change(@Bool.rec (λ_=>Nat) (Nat.lor (Nat.land w.c o) (ps o u)) (ps o u)
   (Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0)).testBit i=true at h
  cases hb:Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0<;>rw[hb] at h
  · simp only[no,D5,F1] at h
    rcases h with h|h
    · exact⟨w,by simp,hb,h⟩
    · obtain⟨x,hx,h'⟩:=gl h;exact⟨x,by simp[hx],h'⟩
  · obtain⟨x,hx,h'⟩:=gl h;exact⟨x,by simp[hx],h'⟩
lemma an5 {t k k' z:ℕ}{v:Y W}{S:I ℕ}(f:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k)(hn:v.length+t=k+1)(q6:pos' t=true):r0G l t 4 (pl v)=false:=by
 have q5:=hm.size;have h6:=f.rep.card;obtain⟨π,d,e,-,q0⟩:=dj (N:=NN) hm.1 hm.2 (by have:=hm.1.pos;omega)
 have h5:∀ u:Y W,y4 u S->(∀ w∈u,PP (l:=l) π w)->∀ last (kk:Y W->J),
   (∀ u',y4 u' S->(∀ w∈u',PP (l:=l) π w)->kk u'=false)->r0F l t u last kk=false:=by
  intro u hr hp last kk hkk;have q:=λ{w} (hw:w∈u) {i} (hi:_)=>uqA X hr hp d hw (i:=i) hi
  have hc:Nat.beq (xh (u.map W.c)) l=true:=by
   rw[H2];apply B1;intro i;rw[Bool.eq_iff_iff,xi];refine⟨λ⟨x,hx,h⟩=>?_,λ h=>?_⟩
   · obtain⟨w,hw,rfl⟩:=D9.1 hx;exact(hp w hw).lb h
   · obtain⟨c,hc,f⟩:=d i (X.lg i h).1;obtain⟨w,hw,rfl⟩:=hr.mem.1 hc;exact⟨w.c,D0 hw,(hp w hw).2.2 i h f⟩
  obtain⟨u',h1,h2,h3⟩:=al2 X hr hp d u (λ_ h=>h);have h8:y4 u' S:=by unfold y4;rw[h2];exact hr
  have h7:=D7.1 hr.1
  have hR:mr (Nat.xor l (wm (u.map W.c) 0 0)) u []=false:=by
   refine mt (h7.imp_of_mem λ{a b} ha hb hab=>?_) (by simp);by_contra hh;rw[E1] at hh;obtain⟨i1,i2,j1,j2,e1,e2,e3,e4,r1,r2⟩:=qv X f (λ i h=>(q hb h).1) (λ i h=>(q ha h).1) hh
   exact e (X.lg _ (q hb e1).1).1 (X.lg _ (q ha e2).1).1 (X.lg _ (q hb e3).1).1 (X.lg _ (q ha e4).1).1
    (hr.mem.2 ⟨b,hb,rfl⟩) (hr.mem.2 ⟨a,ha,rfl⟩) (C9 hab) r1 r2 (q hb e1).2 (q ha e2).2 (q hb e3).2 (q ha e4).2
  have hN:Nat.beq t 1=true->ak8 (Nat.xor l (wm (u.map W.c) 0 0)) u=false:=by
   intro h1t;unfold ak8;dsimp only
   cases q4:Nat.beq (ps (Nat.xor l (wm (u.map W.c) 0 0)) u) 0
   · refine am4 (λ w hw=>?_);by_contra hcon;rw[E1,B2,F6] at hcon
     have hb:∀ {i},(ps (Nat.xor l (wm (u.map W.c) 0 0)) u).testBit i=true->∃ x∈u,π x.s=false∧(l.testBit i=true∧dm NN π S x.s i):=by intro i h;obtain⟨x,hx,hn,hi⟩:=gl h;exact⟨x,hx,dh (hp x hx).1 (λ j hj=>(q hx hj).2) (b:=false) hn,q hx hi⟩
     obtain⟨i1,i2,j1,j2,e1,e2,e3,e4,r1,r2⟩:=qv X f (λ i h=>let ⟨_,_,_,h'⟩:=hb h;h'.1) (λ i h=>(q hw h).1) hcon.2;obtain⟨x1,q2,p1,l1,u1⟩:=hb e1;obtain⟨x2,q3,p2,l2,u2⟩:=hb e3
     exact q0 (A5 h1t) (X.lg _ (q hw e2).1).1 (X.lg _ l1).1 (X.lg _ (q hw e4).1).1 (X.lg _ l2).1 (hr.mem.2 ⟨w,hw,rfl⟩)
      (hr.mem.2 ⟨x1,q2,rfl⟩) (hr.mem.2 ⟨x2,q3,rfl⟩) (dh (hp w hw).1 (λ j hj=>(q hw hj).2) (b:=true) hcon.1) p1 p2
      (λ x hx=>(r1 x hx).symm) (λ x hx=>(r2 x hx).symm) (q hw e2).2 u1 (q hw e4).2 u2
   · rfl
  unfold r0F;dsimp only;rw[hc,h1];dsimp only;rw[hkk u' h8 h3,hR]
  cases h:Nat.beq t 1
  · cases (last||Nat.beq (wf u') (wf u))<;>rfl
  · rw[hN h];cases (last||Nat.beq (wf u') (wf u))<;>rfl
 have h4:∀ w∈pl v,PP (l:=l) π w:=by
  intro w hw;obtain⟨w0,q1,rfl⟩:=D9.1 hw;have h0:=f.spok w0 q1;refine⟨by cases h0;constructor<;>assumption,λ i h=>h,λ i hl hsp=>?_⟩
  have:=d9 hsp;dsimp only at this⊢
  simp only[c5,B3] at this;rw[no,D5,m9 h0,t6 h0,hl];revert this
  cases w0.s.testBit i<;>cases w0.s.testBit (NN+i)<;>simp
 have h9:y4 (pl v) S:=by unfold y4 pl;rw[List.map_map];exact f.rep
 have kG:∀ n u,y4 u S->(∀ w∈u,PP (l:=l) π w)->r0G l t n u=false:=by
  intro n;induction n with
  | zero=>intro u hr hp;exact h5 u hr hp true _ (λ_ _ _=>rfl)
  | succ n ih=>intro u hr hp;exact h5 u hr hp false _ ih
 exact kG 4 _ h9 h4
lemma n7 {k k' t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k) : ∃ y,(∀ F:ℕ->ℕ->ℕ->J,ku t l (k+1 - t) v.length v F=F (e7 (pos' t) l v) (g8 (pos' t) v) y)∧(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):=by
 have hsz:=hm.size;have hcard:=hs.rep.card;let d:=pos' t;let o:=e7 d l v;let v':=v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0));let F0:W->HF:=λ w=>g7 (dv d l o w);have n:v'.Sublist v:=E6
 have c2:∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k'+1∧(∀ a∈S,f a≤ x) ∧
   v'.Pairwise (λ a b=>d8 (F0 a) (F0 b)=true->f a.s≠f b.s):=by
  obtain⟨x,f,q1,q2,q3⟩:=lc (N:=NN) (e:=d) hm.1 hm.2 (by
   rcases H4 t with h|h;exact A8 h;exact A9 (by simp[d,pos',h]))
  have u1:v.Pairwise (λ a b=>a.s≠b.s):=D7.1 hs.rep.1;refine⟨x,f,q1,q2,(u1.sublist n).imp_of_mem λ{a b} ha hb hab hh=>?_⟩;rw[hitHF_mkHF'] at hh;exact q3 a.s (hs.rep.mem.2 ⟨a,n.subset ha,rfl⟩) b.s (hs.rep.mem.2 ⟨b,n.subset hb,rfl⟩) hab (xq X hs (n.subset ha) (n.subset hb) hh)
 let o1:=e7 true l v;let vb:=v.filter (b7 o1);let FB:W->BV:=i5 o1;have h0:vb.Sublist v:=E6
 have v1:∀ {x:J},(d&&x)=true->0< t∧o=o1:=by
  intro x hx;have h7:d=true:=by simp only[B2] at hx;exact hx.1
  exact⟨by revert h7;dsimp only[d,pos'];simp,by dsimp only[o,o1];rw[h7]⟩
 have a4:t=1->∃ (x:ℕ) (f:ℕ->ℕ),S.card+x=k'∧(∀ w∈vb,f w.s< x) ∧
   vb.Pairwise (λ a b=>b9 (FB a) (FB b)=true->f a.s≠f b.s):=by
  rintro rfl;obtain⟨x,f,q1,q2,q3⟩:=ag6 (N:=NN) hm.1 hm.2;have u1:v.Pairwise (λ a b=>a.s≠b.s):=D7.1 hs.rep.1;refine⟨x,f,q1,λ w hw=>?_,(u1.sublist h0).imp_of_mem λ{a b} ha hb hab hc=>?_⟩
  · have hwv:=h0.subset hw;have hwb:b7 o1 w=true:=(C3.1 hw).2;exact q2 w.s (hs.rep.mem.2 ⟨w,hwv,rfl⟩) (i0 X hs hwv hwb)
  · have q5:=h0.subset ha;have q6:=h0.subset hb
    exact q3 a.s (hs.rep.mem.2 ⟨a,q5,rfl⟩) b.s (hs.rep.mem.2 ⟨b,q6,rfl⟩) hab
     (i0 X hs q5 (C3.1 ha).2) (i0 X hs q6 (C3.1 hb).2)
     (z4 X hs q5 q6 hc)
 have c0:=f7 X hs hm hk;simp only[g4,bR,jw hs.spok] at c0;have x2:Nat.ble v.length (k+1 - t)=true:=by cases h:Nat.ble v.length (k+1 - t)<;>simp_all
 have x8:Nat.beq (cov (pos' t) l v) l=true:=by rw[x2] at c0;simpa using c0
 have e:∀ F:ℕ->J,wi t l d (k+1 - t) v.length o v F =
   bif Nat.beq v.length (k+1 - t) then (bif pos' t then (bif (b6 o v 1||r0G l t 4 (pl v)) then false else F 0) else (bif az (pos' t) o v [] then false else F 0)) else
   (bif Nat.beq (v.length+1) (k+1 - t) then
    (bif Nat.beq t 1 then g6 o v F v [] else (bif (d&&b6 o v 1) then (bif t5 o v [] then false else V4C o v (bx d o v F)) else bx d o v F)) else
   (bif Nat.beq (v.length+2) (k+1 - t) then
    (bif Nat.ble 3 v.length then
     (bif (bif Nat.beq t 1 then (bif b6 o v 3 then (bif ng (c9 o v) [] then false else true) else false) else (bif (d&&b6 o v 3) then (bif ue yw (c9 o v) [] then false else true) else false)) then false else
      (bif Nat.ble 4 v.length then (bif xe (v'.map F0) then false else F 0) else F 0))
    else F 0) else
   (bif Nat.beq (v.length+3) (k+1 - t) then
    (bif Nat.ble 4 v.length then
     (bif (bif Nat.beq t 1 then (bif b6 o v 4 then ld (c9 o v) else false) else (bif (d&&b6 o v 4) then qp yw (c9 o v) else false)) then false else
      (bif Nat.ble 5 v.length then (bif xf (v'.map F0) then false else F 0) else F 0))
    else F 0) else
   (bif Nat.beq (v.length+4) (k+1 - t) then (bif Nat.ble 6 v.length then (bif yx (v'.map F0) then false else F 0) else F 0) else F 0)))):=by
  intro F;unfold wi;simp only[dw hs.spok,bR];dsimp only[d,v',F0];all_goals (cases pos' t<;>cases b6 o v 1<;>try rfl)
 have etst:∀ F:ℕ->ℕ->ℕ->J,ku t l (k+1 - t) v.length v F=wi t l d (k+1 - t) v.length o v (F o (g8 d v)):=by
  intro F;have hpe:pos t=pos' t:=by cases t<;>simp[pos,pos']
  unfold ku;dsimp only;rw[bR,x2,B3,hpe]
  cases v2:pos' t
  · dsimp only[d,o,g8];rw[v2];rw[nj hs.spok,show Nat.lor 0 (cov false l v)=cov false l v from Nat.zero_or _];have z0:Nat.beq (cov false l v) l=true:=by rwa[v2] at x8
    rw[z0];rfl
  · dsimp only[d,o,g8];rw[v2];rw[nm hs.spok,show Nat.lor 0 (cov true l v)=cov true l v from Nat.zero_or _];have z0:Nat.beq (cov true l v) l=true:=by rwa[v2] at x8
    rw[z0];rfl
 suffices ∃ y,(∀ F:ℕ->J,wi t l d (k+1 - t) v.length o v F=F y)∧(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)) by
  obtain⟨y,hy,hk'⟩:=this;exact⟨y,λ F=>(etst F).trans (hy (F o (g8 d v))),hk'⟩
 cases h1:Nat.beq v.length (k+1 - t) with
 | true =>
  have h1':=A5 h1;have hr:=ab8 X hs hm hk (by omega)
  have hb:pos' t=true->(b6 o v 1||r0G l t 4 (pl v))=false:=λ h7=>by
   have q:b6 o v 1=false:=by rw[z8 hs.spok];exact jm X hs hm hk (by omega) h7
   rw[q,an5 X hs hm hk (by omega) h7];rfl
  exact⟨0,λ F=>by rw[e,h1,hr];cases h7:pos' t;rfl;rw[hb h7];rfl,A9 rfl⟩
 | false =>
  cases h2:Nat.beq (v.length+1) (k+1 - t) with
  | true =>
   have h2':=A5 h2
   have c3:∃ y,(∀ F:ℕ->J,bx d o v F=F y) ∧
     (y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):=by
    have c4:∀ F:ℕ->J,bx d o v F =
      (bif ai (v'.map F0) then (bif (pos' t&&b6 o v 2) then F 1 else F 0) else
       (λ r=>bif Nat.beq r 0 then false else bif Nat.beq r 1 then (bif (pos' t&&b6 o v 2) then F 1 else F 0) else F 1) (il (v'.map F0) [])):=by
     intro F;unfold bx;simp only[dw hs.spok,bR];dsimp only[d,v',F0];cases pos' t<;>cases b6 o v 2<;>rfl
    cases a1:ai (v'.map F0) with
    | true =>
     cases hg:(pos' t&&b6 o v 2) with
     | false=>exact⟨0,λ F=>by rw[c4,a1,hg];rfl,A9 rfl⟩
     | true =>
      obtain⟨h7,y2⟩:pos' t=true∧b6 o v 2=true:=by simpa using hg
      exact⟨1,λ F=>by rw[c4,a1,hg];rfl,A8 ⟨rfl,by omega,dd X hs hm (by omega) h7 (k4 hs.spok y2)⟩⟩
    | false =>
     obtain⟨x,f,q1,q2,q3⟩:=c2
     have u2:v'.Pairwise (λ a b=>d8 (F0 b) (F0 a)=true->f b.s≠f a.s) :=q3.imp λ h hh=>C9 (h (by rwa[s9]))
     have hnd':(v'++[]).Nodup:=by simpa using hs.rep.nodup.sublist n
     obtain⟨cs,z1,q0⟩:=nh (F0:=F0) (col:=f) v' [] [] (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega)
      ⟨[],List.Forall₂.nil,List.nodup_nil,by simp⟩ hnd' (by simp) u2
     cases x0:i8 cs false with
     | true =>
      cases hg:(pos' t&&b6 o v 2) with
      | false=>exact⟨0,λ F=>by rw[c4,a1,q0,x0,hg];rfl,A9 rfl⟩
      | true =>
       obtain⟨h7,y2⟩:pos' t=true∧b6 o v 2=true:=by simpa using hg
       exact⟨1,λ F=>by rw[c4,a1,q0,x0,hg];rfl,A8 ⟨rfl,by omega,dd X hs hm (by omega) h7 (k4 hs.spok y2)⟩⟩
     | false =>
      refine⟨1,λ F=>by rw[c4,a1,q0,x0];rfl,A8 ⟨rfl,by omega,xy hm (by omega) λ a ha=>?_⟩⟩
      obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 ha;obtain⟨ws,hcw,z3,hrws⟩:=z1;obtain⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=eu cs ws false wa hcw z3 hrws (by simp) x0;have v4:p∈v:=n.subset (by simpa using hp);have w2:q∈v:=n.subset (by simpa using hq)
      exact⟨p.s,q.s,hs.rep.mem.2 ⟨p,v4,rfl⟩,hs.rep.mem.2 ⟨q,w2,rfl⟩,
       λ eq=>hpq (hs.rep.inj v4 w2 eq),λ eq=>hpw (hs.rep.inj v4 hwa eq),
       λ eq=>hqw (hs.rep.inj w2 hwa eq),xq X hs v4 w2 (by rwa[hitHF_mkHF'] at hh)⟩
   cases q8:Nat.beq t 1 with
   | false =>
    obtain⟨y,f0,hy⟩:=c3
    have h4:(d&&b6 o v 1)=true->t5 o v []=false∧∀ b,V4C o v b=b:=by
     intro hb;obtain⟨h7,hb1⟩:d=true∧b6 o v 1=true:=by simpa using hb
     have ht:0< t:=by revert h7;dsimp only[d,pos'];simp
     have h8:o=o1:=by dsimp only[o,o1];rw[h7]
     rw[h8,n5,G3] at hb1;obtain⟨w0,u4⟩:=List.exists_mem_of_length_pos hb1;have q4:w0∈v:=h0.subset u4;have h9:ic NN m T S w0.s:=i0 X hs q4 (C3.1 u4).2
     have c1:S.card+t=k':=by by_contra hne;obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h9;have a2:=dz hm.1 hm.2 (by omega) li lj (hs.rep.mem.2 ⟨w0,q4,rfl⟩) ui uj;rw[pi,pj] at a2;simp at a2
     have hsig:yv (c9 o1 v) []=true:=by
      obtain⟨f,σ,hsg⟩:=ni (N:=NN) hm.1 hm.2 ht;rw[m3];refine wu (σ:=σ) (λ_ _=>rfl) _ [] [] (by simp) (by simp) (((D7.1 hs.rep.1).sublist h0).imp_of_mem λ{a b} ha hb hab=>?_);have q5:=h0.subset ha;have q6:=h0.subset hb;have ba:=i0 X hs q5 (C3.1 ha).2;have bb:=i0 X hs q6 (C3.1 hb).2;have hS:∀ {w},w∈v->w.s∈S:=λ hw=>hs.rep.mem.2 ⟨_,hw,rfl⟩;have q:=(hsg b.s (hS q6) bb).2 a.s (hS q5) (C9 hab) ba (by have:=(hsg b.s (hS q6) bb).1;have:=(hsg a.s (hS q5) ba).1;omega);refine⟨λ hc=>?_,λ hc=>?_⟩
      · have:=(q false (z4 X hs q6 q5 hc)).1;revert this;cases σ b.s<;>cases σ a.s<;>simp
      · have:=(q true (fq X hs q6 q5 hc)).1;revert this;cases σ b.s<;>cases σ a.s<;>simp
     rw[h8];refine⟨ed (m:=[]) ((D7.1 hs.rep.1).imp_of_mem λ{a b} ha hb hab pa pb=>?_) (by simp),λ_=>by unfold V4C;rw[hsig]⟩
     by_contra hh;rw[E1] at hh
     exact jj hm.1 ht hm.2 c1 (hs.rep.mem.2 ⟨w0,q4,rfl⟩) h9
      (hs.rep.mem.2 ⟨a,ha,rfl⟩) (hs.rep.mem.2 ⟨b,hb,rfl⟩) hab (ix X hs ha hb hh)
    refine⟨y,λ F=>?_,hy⟩;rw[e,h1,h2,q8]
    cases hb:(d&&b6 o v 1)
    · exact f0 F
    · rw[(h4 hb).1,(h4 hb).2];exact f0 F
   | true =>
    have h6:t=1:=A5 q8;have z2:d=true:=by dsimp only[d];rw[h6];rfl
    have h8:o=o1:=by dsimp only[o,o1];rw[z2]
    cases a3:vb with
    | nil =>
     obtain⟨y,f0,hy⟩:=c3;rw[z2] at f0;have hhb2:b6 o v 2=false:=by rw[h8,n5];change decide (2≤ vb.length)=false;rw[a3];rfl
     have v3:∀ F:ℕ->J,l6 o v F=bx true o v F:=λ F=>by
      unfold l6 bx;rw[hhb2]
     have f2:∀ F:ℕ->J,g6 o v F v []=l6 o v F:=λ F=>by
      rw[h8];have:=y8 o1 v F v [] (by change aj (vb.map FB)=false;rw[a3];rfl) (λ_ _=>rfl);change g6 o1 v F v []=@List.rec _ (λ_=>J) (l6 o1 v F) _ ((vb.map FB).reverse++[]) at this;rw[a3] at this;exact this
     exact⟨y,λ F=>by rw[e,h1,h2,q8];change g6 o v F v []=_;rw[f2 F,v3 F];exact f0 F,hy⟩
    | cons w0 wr =>
     have u4:w0∈vb:=by rw[a3];simp
     have q4:w0∈v:=h0.subset u4;have h9:ic NN m T S w0.s:=i0 X hs q4 (C3.1 u4).2
     have c1:S.card+1=k':=by
      by_contra hne;have x1:S.card+t=k'+1:=by omega
      obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h9;have a2:=dz hm.1 hm.2 x1 li lj (hs.rep.mem.2 ⟨w0,q4,rfl⟩) ui uj;rw[pi,pj] at a2;simp at a2
     have y1:t5 o v []=false:=by
      rw[h8];have u1:v.Pairwise (λ a b=>a.s≠b.s):=D7.1 hs.rep.1;refine ed (m:=[]) ?_ (by simp);refine u1.imp_of_mem λ{a b} ha hb hab pa pb=>?_;by_contra hh;rw[E1] at hh;subst h6
      exact jj hm.1 (by omega) hm.2 c1 (hs.rep.mem.2 ⟨w0,q4,rfl⟩) h9
       (hs.rep.mem.2 ⟨a,ha,rfl⟩) (hs.rep.mem.2 ⟨b,hb,rfl⟩) hab (ix X hs ha hb hh)
     cases wr with
     | nil =>
      have f2:∀ F:ℕ->J,g6 o v F v []=@Bool.rec (λ_=>J) (F 0) false (t5 o v []):=λ F=>by
       rw[h8];have:=y8 o1 v F v [] (by change aj (vb.map FB)=false;rw[a3];rfl) (λ_ _=>rfl);change g6 o1 v F v []=@List.rec _ (λ_=>J) _ _ ((vb.map FB).reverse++[]) at this;rw[a3] at this;exact this
      exact⟨0,λ F=>by rw[e,h1,h2,q8];change g6 o v F v []=_;rw[f2 F,y1],A9 rfl⟩
     | cons w1 wr' =>
      obtain⟨x,f,q1,q2,q3⟩:=a4 h6;have hEB:aj (vb.map FB)=false:=ik (col:=f) (λ w hw=>by have:=q2 w hw;omega) q3
      have f2:∀ F:ℕ->J,g6 o v F v []=@Bool.rec (λ_=>J) (F 1) false (t5 o v []):=λ F=>by
       rw[h8];have:=y8 o1 v F v [] hEB (λ_ _=>rfl);change g6 o1 v F v []=@List.rec _ (λ_=>J) _ _ ((vb.map FB).reverse++[]) at this;have q7:2≤ ((vb.map FB).reverse++[]).length:=by simp[a3]
       rcases u3:(vb.map FB).reverse++[] with _|⟨b0,_|⟨b1,br⟩⟩
       · rw[u3] at q7;simp at q7
       · rw[u3] at q7;simp at q7
       · rw[u3] at this;exact this
      have hb2:b6 o v 2=true:=by rw[h8,n5,G3];change 2≤ vb.length;rw[a3];simp
      have h2bp:g5 l (e7 (pos' t) l v) v false=true :=k4 hs.spok hb2
      exact⟨1,λ F=>by rw[e,h1,h2,q8];change g6 o v F v []=_;rw[f2 F,y1],
       A8 ⟨rfl,by omega,dd X hs hm (by omega) z2 h2bp⟩⟩
  | false =>
   cases h3:Nat.beq (v.length+2) (k+1 - t) with
   | true =>
    have h3':=A5 h3;obtain⟨x,f,q1,q2,q3⟩:=c2;have g2:xe (v'.map F0)=false:=lf (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
    have hv3r2:(bif Nat.beq t 1 then (bif b6 o v 3 then (bif ng (c9 o v) [] then false else true) else false) else (bif (d&&b6 o v 3) then (bif ue yw (c9 o v) [] then false else true) else false))=false:=by
     cases q8:Nat.beq t 1 with
     | false =>
      cases hb:(d&&b6 o v 3)
      · rfl
      obtain⟨fB,b2,b3⟩:=qm X hs hm (v1 hb).1
      have q0:ue yw (c9 o v) []=true:=by
       rw[(v1 hb).2,m3]
       exact jt _ [] [] (λ w hw=>by have:=b2 w hw;omega) (by simp) (by simp)
        (((D7.1 hs.rep.1).sublist h0).imp_of_mem λ{a b} ha hb hab=>b3 b hb a ha (C9 hab))
      simp[q0]
     | true =>
      have h6:=A5 q8;have h8:o=o1:=by dsimp only[o,o1,d];rw[h6];rfl
      obtain⟨xB,fB,b1,b2,b3⟩:=a4 h6
      have q0:ng (c9 o v) []=true:=by rw[h8,m3];exact wt (col:=fB) (λ w hw=>by have:=b2 w hw;omega) b3
      simp[q0]
    exact⟨0,λ F=>by rw[e,h1,h2,h3,hv3r2];cases Nat.ble 3 v.length<;>cases Nat.ble 4 v.length<;>simp[g2],A9 rfl⟩
   | false =>
    cases h4:Nat.beq (v.length+3) (k+1 - t) with
    | true =>
     have h4':=A5 h4;obtain⟨x,f,q1,q2,q3⟩:=c2;have g2:xf (v'.map F0)=false:=lh (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
     have hv3r3:(bif Nat.beq t 1 then (bif b6 o v 4 then ld (c9 o v) else false) else (bif (d&&b6 o v 4) then qp yw (c9 o v) else false))=false:=by
      cases q8:Nat.beq t 1 with
      | false =>
       cases hb:(d&&b6 o v 4)
       · rfl
       obtain⟨fB,b2,b3⟩:=qm X hs hm (v1 hb).1;rw[(v1 hb).2,m3]
       exact ur (λ w hw=>by have:=b2 w hw;omega)
        (((D7.1 hs.rep.1).sublist h0).imp_of_mem λ{a b} ha hb hab=>b3 a ha b hb hab)
      | true =>
       have h6:=A5 q8;have h8:o=o1:=by dsimp only[o,o1,d];rw[h6];rfl
       obtain⟨xB,fB,b1,b2,b3⟩:=a4 h6
       have hclB:ld (c9 o v)=false:=by rw[h8,m3];exact up (col:=fB) (λ w hw=>by have:=b2 w hw;omega) b3
       simp[hclB]
     exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,hv3r3];cases Nat.ble 4 v.length<;>cases Nat.ble 5 v.length<;>simp[g2],A9 rfl⟩
    | false =>
     cases h5:Nat.beq (v.length+4) (k+1 - t) with
     | true =>
      have h5':=A5 h5;obtain⟨x,f,q1,q2,q3⟩:=c2;have g2:yx (v'.map F0)=false:=xg (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
      exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,h5];cases Nat.ble 6 v.length<;>simp[g2],A9 rfl⟩
     | false=>exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,h5];rfl,A9 rfl⟩
lemma am9 {t k k' z:ℕ}{v:Y W}{S:I ℕ}{b:J}(j:StOk P T l k t z v S)(n:Live R m T k' t S)(h:cv (pos' t) l v b=false):b=false:=by
 have e:Nat.beq (cov (pos' t) l v) l=true:=by
  rw[H2];apply B1;intro i
  cases d:l.testBit i with
  | false =>by_contra hc;obtain⟨w,_,hw⟩:=(j9 _ _ _ _).1 (by simpa using hc);rw[c8,d] at hw;simp at hw
  | true =>rw[j9];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i d;obtain⟨w,hw,f⟩:=n.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=j.rep.mem.1 hw;exact⟨w',hw',by rw[c8,d,f];rfl⟩
 simp only[cv,bR,jw j.spok,e,cond_true] at h
 cases hp:pos' t<;>rw[hp] at h<;>simpa using h
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma us {d':J}{k' t:ℕ}{v:Y W}{S S':I ℕ}{a c:W}(h:y4 v S)(f:∀ w∈v,SpOk l w)(hb:Bi R d' a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(h9:a.s∉S')(q0:c.s∉S') : ij (pos' t) (g8 (pos' t) v) a c=true:=by
 cases b3:pos' t with
 | false=>rfl
 | true =>
  unfold ij g8;simp only[B3,B2,H2]
  have h7:∀ {x y:W},x∈v->y∈v->x.s≠y.s->x.s∉S'->y.s∉S' ->
    Bi R d' x.s y.s S S'->Nat.land (Nat.land x.sp0 (af v 0 0 0)) y.spN=0:=by
   intro x y hx hy hxy hnx hny hbi;apply B1;intro i;simp only[G0]
   cases h0:(Nat.land (Nat.land x.sp0 (af v 0 0 0)) y.spN).testBit i
   · rfl
   · exfalso;simp only[nl,A7,B2] at h0;obtain⟨⟨b2,a4⟩,hyN⟩:=h0;have h1:=(m9 (f x hx) i).symm.trans b2;have h4:=(t6 (f y hy) i).symm.trans hyN;simp only[B2,F6] at h1 h4;obtain⟨⟨n,q3⟩,hx2⟩:=h1;obtain⟨⟨_,q5⟩,hy2⟩:=h4;have h8:=ae9 a4;obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i n;obtain⟨z,hz,a3⟩:=hl.cov m1 m2 t1 t2;have k:c5 NN true z i=true:=v9 _ a3;have q6:=hbi.sub.2.2 hz;simp only[A6] at q6
     rcases q6 with rfl|hzS
     · simp only[c5,B3,c6,q3,hx2,q5,hy2] at k
       cases d'<;>simp at k
     · obtain⟨w,q2,h6⟩:=h.mem.1 hzS;have b0:w≠x:=λ e=>hnx (by rw[<-e,h6];exact hz);have b1:w≠y:=λ e=>hny (by rw[<-e,h6];exact hz);have q4:x≠y:=λ e=>hxy (congrArg W.s e)
       have j:∀ u∈v,u.sp1.testBit i=(l.testBit i&&c5 NN true u.s i):=λ u hu=>by
        change(we true u).testBit i=_;rw[gy (d:=true) (f u hu),c8]
       have q8:x∈v.filter (λ u=>u.sp1.testBit i):=C3.2 ⟨hx,by rw[j x hx,n,c5,B3,q3,hx2];rfl⟩;have a1:y∈v.filter (λ u=>u.sp1.testBit i):=C3.2 ⟨hy,by rw[j y hy,n,c5,B3,q5,hy2];rfl⟩;have q7:w∈v.filter (λ u=>u.sp1.testBit i):=C3.2 ⟨q2,by rw[j w q2,n,h6,k];rfl⟩;have a2:(v.filter (λ u=>u.sp1.testBit i)).Nodup:=h.nodup.sublist E6
       classical
       have q1:({x,y,w}:I W)⊆(v.filter (λ u=>u.sp1.testBit i)).toFinset:=by
        intro u hu;simp only[A6,Finset.mem_singleton,F4] at hu⊢
        rcases hu with rfl|rfl|rfl;exacts [q8,a1,q7]
       have h3:=G7 q1;rw[J8 a2,h8] at h3;rw[A2 (by simp[q4,C9 b0]),A2 (by simp[C9 b1]),Finset.card_singleton] at h3;omega
  refine⟨h7 ha hc hb.1 h9 q0 hb,?_⟩;have h2:=h7 hc ha (C9 hb.1) q0 h9 hb.symm
  have h5:Nat.land (Nat.land a.spN (af v 0 0 0)) c.sp0=Nat.land (Nat.land c.sp0 (af v 0 0 0)) a.spN:=by simp only[nl];rw[F8 a.spN,F2,F8 _ c.sp0,<-F2,F8 c.sp0]
  rw[h5];exact h2
lemma w6 {a3:J}{f0:ℕ}{f:ℕ->ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{a c:W}{d':J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(g2:S'.card≤ e)(hb:Bi R d' a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(q6:a3=true->f0< (b5 d' a c).s)(hp:ax a3 f0 d f m g e n z v (bd d l (e7 d l v) (g8 d v) a) (bd d l (e7 d l v) (g8 d v) c)=false) : ∃ z' r,f r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=b5 d' a c∨w∈v:=by
 subst hd hn;have c0:=hb.min hl hm.2;have f2:=hl.pos;have a4:=hb.fresh hl hm.2
 have j:∀ w∈v,w.s≠(b5 d' a c).s:=λ w hw e=>a4 (by
  rw[<-y0,<-e];exact c7 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have q7:(b5 d' a c).s≠0:=λ e=>a4 (by rw[<-y0,e];simp[C]);have q8:(b5 d' a c).s≠m:=λ e=>a4 (by rw[<-y0,e];simp[C]);obtain⟨r0,c2,q4⟩:=gf (b5 d' a c) v j
 have h8:(r0.map W.s).Nodup:=by refine(c2.map W.s).nodup_iff.2 ?_;simp only[B9,C7,D9,not_exists,not_and];exact⟨λ w hw=>j w hw,hs.rep.1⟩
 obtain⟨s1,s2,s3,s4⟩:=wd j c2 hs.rep.1 ha hc hb.1;generalize hoa:Nat.beq (ak (pos' t) d' l (e7 (pos' t) l v) a c) 0=da;generalize hoc:Nat.beq (ak (pos' t) d' l (e7 (pos' t) l v) c a) 0=dc
 have a1:∀ {x y:W},(∀ i,(Nat.land (sp (pos' t) l x.s) (e7 (pos' t) l v)).testBit i=true->bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) ->
   ak (pos' t) d' l (e7 (pos' t) l v) x y=0:=by
  intro x y hu;unfold ak;generalize Nat.land (sp (pos' t) l x.s) (e7 (pos' t) l v)=u at *
  cases d'
  · simp only[B4,nl,nx] at hu⊢
    apply B1;intro i;have:=hu i;rw[B8,A7];cases h1:u.testBit i<;>simp_all
  · simp only[B3,nl,wl] at hu⊢
    apply B1;intro i;have:=hu i;rw[A7,D6];cases h1:u.testBit i<;>simp_all
 have fa:a.s∉S'->da=true:=λ h=>by
  rw[<-hoa,a1 λ i hi=>qs X hs.rep hb hl ha h hi];rfl
 have fc:c.s∉S'->dc=true:=λ h=>by
  rw[<-hoc,a1 λ i hi=>qs X hs.rep hb.symm hl hc h hi];rfl
 have u2:2≤ v.length:=by
  rw[<-hs.rep.card]
  have:({a.s,c.s}:I ℕ)⊆S:=by intro x hx;simp at hx;rcases hx with rfl|rfl;exacts [hb.sub.1,hb.sub.2.1]
  have h2:=G7 this;rwa[Finset.card_pair hb.1] at h2
 have u1:Nat.pred v.length+1=v.length:=by simp[Nat.pred_eq_sub_one];omega
 have q5:∀ {ka kc:J} {r:Y W},ka=decide (a.s∈S')->kc=decide (c.s∈S')->Shape (b5 d' a c) a c v ka kc r ->
   r.length=S'.card∧StOk P T l k t (z+(a.c&&&c.c) - (b5 d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
   ∀ w∈r,w=b5 d' a c∨w∈v:=by
  intro ka kc r h1 h2 h3;have:=(la X hs hm hk hb hl ha hc h1 h2 h3).1;exact⟨this.rep.card.symm,this,λ w hw=>h3.mem hw⟩
 have b1:∀ {n' z':ℕ} {r:Y W} {mk:(Y W->J)->J},n'=r.length->(∀ h,mk h=h r)->StOk P T l k t z' r S'->(∀ w∈r,w=b5 d' a c∨w∈v) ->
   d7 f g n' mk z'=false->∃ z' r,f r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=b5 d' a c∨w∈v :=
  λ{n' z' r mk} hn' h1 h2 h3 h4=>⟨z',r,hn' ▸ g9 X h1 h2 c0 hk h4,h2,h3⟩
 have h5:(b5 d' a c).s≠a.s:=(j a ha).symm;have h6:(b5 d' a c).s≠c.s:=(j c hc).symm
 by_cases q1:a.s∈S'<;>by_cases q2:c.s∈S'
 · obtain⟨c1,c3,c4⟩:=q5 (by simp[q1]) (by simp[q2]) s4;have h0:=s4.len;simp at h0;have h7:=(la X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s4).2;have b0:Nat.beq (Nat.land (z+(a.c&&&c.c) - (b5 d' a c).c - a.c) g) g=true:=by simpa using h7 false true (λ_=>rfl) (λ h=>by simp at h)
   have h9:=(m8 (hs.spok a ha) (hs.spok c hc) hs.rep.1 j hp q6 q7 q8 h5 h6 (by rw[hoa,hoc];exact h7 da dc (λ_=>rfl) (λ_=>rfl)) q4 (λ h=>by omega) (λ h=>by omega)).2 (by omega)
   exact b1 (by omega) (λ_=>rfl) c3 c4 ((w8 h9).2.2.2 (by omega) b0)
 · obtain⟨c1,c3,c4⟩:=q5 (by simp[q1]) (by simp[q2]) s2;have h0:=s2.len;simp only[B3,B4] at h0;have h7:=(la X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s2).2;have b0:Nat.beq (Nat.land (z+(a.c&&&c.c) - (b5 d' a c).c - a.c) g) g=true:=by simpa using h7 false true (λ_=>rfl) (λ h=>by simp at h)
   have h9:=(m8 (hs.spok a ha) (hs.spok c hc) hs.rep.1 j hp q6 q7 q8 h5 h6 (by rw[hoa,hoc];exact h7 da dc (λ_=>rfl) (λ h=>by rw[fc q2] at h;simp at h)) q4 (λ h=>by omega) (λ h=>A8 (by rw[hoc];exact fc q2))).2 (by omega)
   have q0:=(w8 h9).2.1 (by rw[hoc];exact fc q2) (by omega) b0;rw[di c.s h8] at q0;have q3:Nat.pred v.length+1=(r0.filter (λ w=>!(Nat.beq w.s c.s||Nat.beq w.s c.s))).length:=by omega
   rw[q3] at q0;exact⟨_,_,q0,by simpa using c3,c4⟩
 · obtain⟨c1,c3,c4⟩:=q5 (by simp[q1]) (by simp[q2]) s3;have h0:=s3.len;simp only[B3,B4] at h0;have h7:=(la X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s3).2;have h9:=(m8 (hs.spok a ha) (hs.spok c hc) hs.rep.1 j hp q6 q7 q8 h5 h6 (by rw[hoa,hoc];exact h7 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ_=>rfl)) q4 (λ h=>by omega) (λ h=>A9 (by rw[hoa];exact fa q1))).2 (by omega)
   exact b1 (by omega) (λ h=>di a.s h8 h) (by simpa using c3) c4 ((w8 h9).2.2.1 (by rw[hoa];exact fa q1) (by omega))
 · obtain⟨c1,c3,c4⟩:=q5 (by simp[q1]) (by simp[q2]) s1;have h0:=s1.len;simp only[B4] at h0;have h7:=(la X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s1).2;have a2:=us X hs.rep hs.spok hb hl ha hc q1 q2;have b3:=m8 (hs.spok a ha) (hs.spok c hc) hs.rep.1 j hp q6 q7 q8 h5 h6 (by rw[hoa,hoc];exact h7 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ h=>by rw[fc q2] at h;simp at h)) q4 (λ h=>⟨by rw[hoa];exact fa q1,by rw[hoc];exact fc q2,a2⟩) (λ h=>A9 (by rw[hoa];exact fa q1))
   have q0:rm a.s c.s r0 (f (Nat.pred v.length) (z+(a.c&&&c.c) - (b5 d' a c).c))=false:=by
    by_cases b2:v.length≤ e
    · exact(w8 (b3.2 b2)).1 (by rw[hoa];exact fa q1) (by rw[hoc];exact fc q2) a2
    · exact b3.1 b2
   rw[an7 a.s c.s h8] at q0;have q3:Nat.pred v.length=(r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s c.s))).length:=by omega
   rw[q3] at q0;exact⟨_,_,q0,by simpa using c3,c4⟩
end sound
def j5 (l m:ℕ)(a:W):W:=⟨a.s^^^m,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0,a.sp1⟩
lemma vx {l m:ℕ}{a:W}(f:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true)(d:SpOk l a) : SpOk l (j5 l m a):=by
 have ep:(j5 l m a).p=Nat.land (j5 l m a).s l:=by
  change Nat.xor a.p l=Nat.land (a.s^^^m) l;rw[d.ep];apply B1;intro i;simp only[nl,nx,B8,A7]
  cases e:l.testBit i;· simp
  · simp[(f i e).1]
 have eq:(j5 l m a).q=Nat.land (Nat.shiftRight (j5 l m a).s NN) l:=by
  change Nat.xor a.q l=Nat.land (Nat.shiftRight (a.s^^^m) NN) l;rw[d.eq];apply B1;intro i;simp only[nl,nx,wl,B8,A7,D6]
  cases e:l.testBit i;· simp
  · simp[(f i e).2]
 refine⟨ep,eq,yn f d,?_,?_⟩;change a.sp0=Nat.xor (Nat.xor a.q l) (Nat.land (Nat.xor a.p l) (Nat.xor a.q l));rw[d.es0,d.ep,d.eq];apply B1;intro i;simp only[nl,nx,wl,c8,B8,A7,D6]
 cases l.testBit i
 · simp
 · simp only[B7,C0,c5,B4]
   cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>rfl
 change a.sp1=Nat.xor (Nat.xor a.p l) (Nat.xor a.q l);rw[d.es1];apply B1;intro i;simp only[nx,B8]
 cases a.p.testBit i<;>cases a.q.testBit i<;>cases l.testBit i<;>rfl
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma tx {k k' t z:ℕ}{v r:Y W}{S S':I ℕ}{a:W}{ka:J}(n:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(a4:ka=decide (a.s∈S'))(d:bif ka then r.Perm (j5 l m a :: v) else (a :: r).Perm (j5 l m a :: v)) : StOk P T l k t (z - a.c - (bif ka then a.c else 0)) r S':=by
 obtain⟨b,h6,q7,hz⟩:=n.bud;have h5:=am X n.rep n.wok q7 hm (by omega);have b3:=hb.fresh hl hm.2;have a3:a.s^^^m∉S:=λ h=>b3 (c7 _ _ (by simpa using h));have wa:=n.wok a ha;have b2:a.s∈S:=hb.sub.1
 have wo:WOk P (j5 l m a):=by
  refine⟨wa.pb,wa.pa,by rw[Nat.or_comm];exact wa.ec,λ j hj h=>?_,λ j hj h=>?_⟩
  · change(a.s^^^m)&&&_=_;rw[ah (X.hP j hj).1,wa.cb j hj h];simp
  · change(a.s^^^m)&&&_=_;rw[ah (X.hP j hj).1,wa.ca j hj h];simp
 have b1:((j5 l m a :: v).map W.s).Nodup:=by simp only[B9,C7];refine⟨λ hm=>a3 ?_,n.rep.1⟩;rw[<-n.rep.2];simpa[j5] using hm
 have h8:∀ x,x∈(j5 l m a :: v).map W.s ↔ x=a.s^^^m∨x∈S:=λ x=>by
  rw[<-n.rep.2];simp[j5]
 have h4:∀ x,x∈S' ↔ x=a.s^^^m∨(x∈S∧(x=a.s->ka=true)):=by
  intro x;obtain⟨U,e1,e2⟩:=hb;rw[e2,A6];constructor
  · rintro (h|h)
    · exact A9 h
    · refine A8 ⟨by rw[e1];simp[h],?_⟩;rintro rfl;rw[a4,e2];simp[h]
  · rintro (h|⟨h,f1⟩)
    · exact A9 h
    · rw[e1] at h;simp only[A6] at h
      rcases h with h|h
      · have:=f1 h;rw[a4,G3,e2,A6] at this;rw[h];exact this
      · exact A8 h
 have c0:a.s≠a.s^^^m:=λ e=>a3 (e ▸ b2)
 have h9:y4 r S':=by
  cases h0:ka with
  | true =>rw[h0] at d h4;have hn:=(d.map W.s).nodup_iff.2 b1;refine⟨hn,J5 λ x=>?_⟩;rw[F4,(d.map W.s).mem_iff,h8,h4];simp
  | false =>
   rw[h0] at d h4;have hn:=(d.map W.s).nodup_iff.2 b1;simp only[B9,C7] at hn;refine⟨hn.2,J5 λ x=>?_⟩;have hx:=(d.map W.s).mem_iff (a:=x);rw[h8] at hx;simp only[B9,A3] at hx;rw[F4,h4];constructor
   · intro h1
     rcases hx.1 (A8 h1) with e|e
     · exact A9 e
     · exact A8 ⟨e,λ e=>absurd (e ▸ h1) hn.1⟩
   · rintro (e|⟨e,f1⟩)
     · exact(hx.2 (A9 e)).resolve_left λ e'=>c0 (e'.symm.trans e)
     · exact(hx.2 (A8 e)).resolve_left λ e'=>by simpa using f1 e'
 have h3:∀ w∈r,w=j5 l m a∨w∈v:=by
  intro w hw
  have:w∈j5 l m a :: v:=by
   cases h0:ka<;>rw[h0] at d
   · exact List.Perm.subset d (by simp[hw])
   · exact List.Perm.subset d hw
  simpa using this
 have a2:∀ j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:=by
  intro j;have ef:fl (j5 l m a) j=fl a j:=rfl
  cases h0:ka<;>rw[h0] at d
  · have:=j8 d j;simp only[i9,ef] at this;simp;omega
  · have:=j8 d j;simp only[i9,ef] at this;simp;omega
 have q0:∀ w∈r,WOk P w:=λ w hw=>(h3 w hw).elim (λ e=>e ▸ wo) (n.wok w)
 have q8:∀ w∈r,fk l w.s:=λ w hw=>by
  rcases h3 w hw with rfl|h
  · have hg:=n.good a ha;refine⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
    · change(a.s^^^m).testBit i=(a.s^^^m).testBit j;rw[B8,B8,hg.1 i j h h1 h2,(X.lg i h1).1.1,(X.lg j h2).1.1]
    · change(a.s^^^m).testBit (NN+i)=(a.s^^^m).testBit (NN+j);rw[B8,B8,hg.2 i j h h1 h2,(X.lg i h1).1.2.1,(X.lg j h2).1.2.1]
  · exact n.good w h
 let b':ℕ->ℕ:=λ j=>b j - fl a j
 have h7:Cl P T k b' t S':=by
  intro j hj q hq hsol;have c2:=h5 j hj;have h2:=qq ha n.rep.1 j;simp only[b'] at hq
  by_cases f:a.c.testBit (5*j)=true
  · refine q7 j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj f) hsol);have:fl a j=1:=by simp[fl,f]
    omega
  · refine q7 j hj (q+1) ?_ (hb.im (X.hP j hj).1 hsol);have e1:fl a j=0:=by simp[fl,f]
    omega
 have b0:=am X h9 q0 h7 (hb.min hl hm.2) hk
 have a1:∀ w∈r,SpOk l w:=λ w hw=>by
  rcases h3 w hw with rfl|hw;exact vx (λ i hi=>⟨(X.lg i hi).1.1,(X.lg i hi).1.2.1⟩) (n.spok a ha);exact n.spok w hw
 refine⟨h9,q0,q8,a1,b',λ j hj=>?_,h7,?_⟩
 · have:=h6 j hj;simp only[b'];omega
 · have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):=by
    cases ka
    · simp[pk]
    · exact du wa
   have c1:∀ j,(bif ka then fl a j else 0)≤ 1:=λ j=>by cases ka<;>simp[m6]
   rw[ea,hz]
   conv_lhs=>rw[du wa]
   rw[x3,x3]
   · refine j6 λ j hj=>?_;have q1:=h5 j hj;have q2:=b0 j hj;have q3:=qq ha n.rep.1 j;have q4:=h6 j hj;have q5:=a2 j;have q6:=m6 a j;simp only[b'] at q2⊢
     cases ka<;>simp at q5⊢<;>omega
   · intro j hj;have:=h5 j hj;have:=c1 j;have:=m6 a j;omega
   · intro j hj;have:=h5 j hj;have:=m6 a j;omega
end sound
lemma pt {f:ℕ->ℕ->ℕ->Y W->J}{l m g e n z q:ℕ}{v r:Y W}(h:vy f l m g e n z q v r=false){a:W}(d:a∈r)(j:a.s+1≠q):bc (j5 l m a) v (λ v => (bif (bif Nat.ble n e then d7 (f (a.s^^^m)) g n (x5 a.s v) (z - a.c) else false) then true else (bif Nat.ble (n+1) e then d7 (f (a.s^^^m)) g (n+1) (λ h=>h v) (z - a.c - a.c) else false)))=false:=by
 induction r with
 | nil=>simp at d
 | cons w r ih =>
  change(@Bool.rec (λ_=>J) (vy f l m g e n z q v r) true (@Bool.rec (λ_=>J)
   (st (Nat.xor w.s m) (λ s=>st (Nat.sub z w.c) (λ z=>bc ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0,w.sp1⟩ v (λ v =>
    @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false
     (d7 (f s) g (Nat.succ n) (λ h=>h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
     (@Bool.rec (λ_=>J) false (d7 (f s) g n (x5 w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)):J)=false at h
  rw[bR,bR] at h;simp only[ae,bR] at h;simp only[A3] at d
  rcases d with rfl|d
  · rw[C1.2 λ h=>j (A5 h),B4] at h
    cases hh:bc (j5 l m a) v (λ v =>
     (bif (bif Nat.ble n e then d7 (f (a.s^^^m)) g n (x5 a.s v) (z - a.c) else false) then true else
     (bif Nat.ble (n+1) e then d7 (f (a.s^^^m)) g (n+1) (λ h=>h v) (z - a.c - a.c) else false))) with
    | false=>rfl
    | true =>
     have h:(bif bc (j5 l m a) v (λ v =>
      (bif (bif Nat.ble n e then d7 (f (a.s^^^m)) g n (x5 a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n+1) e then d7 (f (a.s^^^m)) g (n+1) (λ h=>h v) (z - a.c - a.c) else false))) then true
      else vy f l m g e n z q v r)=false:=h
     rw[hh] at h;simp at h
  · refine ih ?_ d;revert h
    cases vy f l m g e n z q v r<;>simp
lemma lk {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w) : ∀ a b k,bh l v a b k=k (Nat.lor a (cov false l v)) (Nat.xor l (n0 false l v a b)):=by
 induction v with
 | nil=>intro a b k;change k a (Nat.xor l b)=k (Nat.lor a 0) (Nat.xor l b);simp[no]
 | cons w v ih =>intro a b k;have hw:=(d w (by simp)).es0;change bh l v (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k=_;rw[hw,ih (λ u hu=>d u (by simp[hu]))];congr 1;change Nat.lor (Nat.lor a (sp false l w.s)) (cov false l v)=Nat.lor a (Nat.lor (sp false l w.s) (cov false l v));simp[no,Nat.or_assoc]
lemma ie {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w)(k:ℕ->ℕ->J) : bh l v 0 0 k=k (cov false l v) (e7 false l v):=by rw[lk d];simp[no,e7,tw]
lemma ii {R:ℕ->ℕ}{l m T k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(f:∀ i,l.testBit i=true->Lg NN m T i)(h0:SpOk l a)(j:y4 v S)(hb:Un m a.s S S')(hl:Live R m T k' 0 S') : Nat.beq (Nat.land a.spN (Nat.xor l (cov false l v))) (Nat.xor l (cov false l v))=true:=by
 have z:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true:=λ i hi=>⟨(f i hi).1,(f i hi).2.1⟩;rw[yn z h0,H2];apply B1;intro i;simp only[nl,nx,A7,B8]
 cases d:l.testBit i
 · have k:(cov false l v).testBit i=false:=by
    cases hc:(cov false l v).testBit i;rfl
    obtain⟨w,_,hw⟩:=(j9 false l i v).1 hc;rw[c8,d] at hw;simp at hw
   simp[k]
 · cases hc:(cov false l v).testBit i
   · simp only[Bool.bne_false,B7];obtain⟨m1,m2,t1,t2⟩:=f i d;obtain⟨w,hw,h⟩:=hl.cov m1 m2 t1 t2;change c5 NN false w i=true at h;have e:=hb.sub.2 hw;simp only[A6] at e
     rcases e with rfl|hwS
     · rw[c8,d,h];rfl
     · obtain⟨w',e,rfl⟩:=j.mem.1 hwS;have n:(cov false l v).testBit i=true:=(j9 false l i v).2 ⟨w',e,by rw[c8,d,h];rfl⟩;rw[n] at hc;simp at hc
   · simp
lemma mh {R:ℕ->ℕ}{l m T k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(k:∀ i,l.testBit i=true->Lg NN m T i)(h0:SpOk l a)(h:y4 v S)(hb:Un m a.s S S')(hl:Live R m T k' 0 S')(ha:a∈v)(z:a.s∉S') : Nat.beq (Nat.land a.sp0 (e7 false l v)) 0=true:=by
 rw[h0.es0,H2];apply B1;intro i;simp only[G0]
 cases hu:(Nat.land (sp false l a.s) (e7 false l v)).testBit i
 · rfl
 · exfalso;obtain⟨n,d,h3⟩:=w3 h ha hu;obtain⟨m1,m2,t1,t2⟩:=k i n;obtain⟨w,hw,f⟩:=hl.cov m1 m2 t1 t2;change c5 NN false w i=true at f;have j:=hb.sub.2 hw;simp only[A6] at j
   rcases j with rfl|hwS
   · simp only[c5,B4,B8,m1,m2] at d f
     cases h1:a.s.testBit i<;>cases h2:a.s.testBit (NN+i)<;>simp[h1,h2] at d f
   · exact absurd f (by rw[h3 w hwS (λ e=>z (e ▸ hw))];simp)
lemma lu {o:W}:∀ {u:Y W} {P1 P2:Y W->J}, (∀ x,P1 x=true->P2 x=true)->bc o u P1=true->bc o u P2=true:=by
 intro u;induction u with
 | nil=>intro P1 P2 hi h;exact hi _ h
 | cons x t ihu =>
  intro P1 P2 hi h
  change(@Bool.rec (λ_=>J) (bc o t (λ r=>P1 (x :: r)))
   (@Bool.rec (λ_=>J) (P1 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s):J)=true at h
  change(@Bool.rec (λ_=>J) (bc o t (λ r=>P2 (x :: r)))
   (@Bool.rec (λ_=>J) (P2 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s):J)=true
  cases e:Nat.ble x.s o.s with
  | false=>rw[e] at h;exact ihu (λ r hr=>hi _ hr) h
  | true =>
   rw[e] at h
   cases d:Nat.beq o.s x.s with
   | true=>rw[d] at h;exact h
   | false=>rw[d] at h;exact hi _ h
lemma ig {f:ℕ->ℕ->ℕ->Y W->J}{l m g e n z q d k:ℕ}{v r:Y W}(h:bw f l m g e n z q d k v r=false){a:W}(ha:a∈r)(hq:a.s+1≠q)(h0:Nat.beq (Nat.land a.spN d) d=true) : (Nat.ble n e=true->Nat.beq (Nat.land a.sp0 k) 0=true -> bc (j5 l m a) v (λ v'=>d7 (f (a.s^^^m)) g n (x5 a.s v') (z - a.c))=false) ∧ (Nat.ble (n+1) e=true -> bc (j5 l m a) v (λ v'=>d7 (f (a.s^^^m)) g (n+1) (λ h=>h v') (z - a.c - a.c))=false):=by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change(@Bool.rec (λ_=>J) (bw f l m g e n z q d k v r) true
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) false
     ((λ okRm=>(λ okKp =>
      @Bool.rec (λ_=>J) false
       (st (Nat.xor w.s m) (λ s=>st (Nat.sub z w.c) (λ z1 =>
        bc ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0,w.sp1⟩ v (λ v' =>
         @Bool.rec (λ_=>J)
          (@Bool.rec (λ_=>J) false (d7 (f s) g (Nat.succ n) (λ h=>h v') (Nat.sub z1 w.c)) okKp)
          true
          (@Bool.rec (λ_=>J) false (d7 (f s) g n (x5 w.s v') z1) okRm)))))
       (@Bool.rec (λ_=>J) okKp true okRm))
      (Nat.ble (Nat.succ n) e))
      (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land w.sp0 k) 0) (Nat.ble n e)))
     (Nat.beq (Nat.land w.spN d) d))
    false (Nat.beq (Nat.succ w.s) q)):J)=false at h
  rw[bR] at h;simp only[A3] at ha
  rcases ha with rfl|ha
  · have h4:Nat.beq (Nat.succ a.s) q=false:=C1.2 λ e=>hq (A5 e)
    have h1:(@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) false
      ((λ okRm=>(λ okKp =>
       @Bool.rec (λ_=>J) false
        (st (Nat.xor a.s m) (λ s=>st (Nat.sub z a.c) (λ z1 =>
         bc ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0,a.sp1⟩ v (λ v' =>
          @Bool.rec (λ_=>J)
           (@Bool.rec (λ_=>J) false (d7 (f s) g (Nat.succ n) (λ h=>h v') (Nat.sub z1 a.c)) okKp)
           true
           (@Bool.rec (λ_=>J) false (d7 (f s) g n (x5 a.s v') z1) okRm)))))
        (@Bool.rec (λ_=>J) okKp true okRm))
       (Nat.ble (Nat.succ n) e))
       (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e)))
      (Nat.beq (Nat.land a.spN d) d))
     false (Nat.beq (Nat.succ a.s) q):J)=false:=by revert h;cases bw f l m g e n z q d k v r<;>simp
    rw[h4] at h1;dsimp only at h1;rw[h0] at h1;dsimp only at h1;constructor
    · intro hne hrm;rw[hne] at h1;dsimp only at h1;rw[hrm] at h1;simp only[ae] at h1;by_contra hc
      have j:=lu (P2:=λ v'=>@Bool.rec (λ_=>J)
       (@Bool.rec (λ_=>J) false (d7 (f (a.s^^^m)) g (Nat.succ n) (λ h=>h v') (z - a.c - a.c)) (Nat.ble (Nat.succ n) e))
       true (d7 (f (a.s^^^m)) g n (x5 a.s v') (z - a.c)))
       (λ v' hv'=>by rw[bR,hv',B3]) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (j.symm.trans h1)
    · intro hkp;have h2:Nat.ble (Nat.succ n) e=true:=hkp;rw[h2] at h1;dsimp only at h1
      have h3:@Bool.rec (λ_=>J) true true (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e))=true:=by cases @Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e)<;>rfl
      rw[h3] at h1;simp only[ae] at h1;by_contra hc
      have j:=lu (P2:=λ v'=>@Bool.rec (λ_=>J)
       (d7 (f (a.s^^^m)) g (Nat.succ n) (λ h=>h v') (z - a.c - a.c)) true
       (@Bool.rec (λ_=>J) false (d7 (f (a.s^^^m)) g n (x5 a.s v') (z - a.c))
        (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e))))
       (λ v' hv'=>by
        rw[hv']
        cases @Bool.rec (λ_=>J) false (d7 (f (a.s^^^m)) g n (x5 a.s v') (z - a.c))
         (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e))<;>rfl) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (j.symm.trans h1)
  · refine ih ?_ ha;revert h;cases bw f l m g e n z q d k v r<;>simp
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma pu {f:ℕ->ℕ->ℕ->Y W->J}{e n z q t k k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(hs:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hn:n=v.length)(q4:S'.card≤ e)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hq:a.s+1≠q){rr:Y W}(h6:a∈rr)(hp:vy f l m g e n z q v rr=false):∃ z' r,f (a.s^^^m) r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=j5 l m a∨w∈v:=by
 subst hn;have h2:=hb.min hl hm.2;have q2:=hb.fresh hl hm.2
 have h3:∀ w∈v,w.s≠(j5 l m a).s:=λ w hw e=>q2 (by
  change a.s^^^m∈_;have:w.s=a.s^^^m:=e
  rw[<-this];exact c7 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain⟨r0,j,h7⟩:=gf (j5 l m a) v h3;have h:=pt hp h6 hq;rw[h7] at h;have q3:r0.length=v.length+1:=by rw[j.length_eq];simp
 have h9:(r0.map W.s).Nodup:=by refine(j.map W.s).nodup_iff.2 ?_;simp only[B9,C7,D9,not_exists,not_and];exact⟨λ w hw=>h3 w hw,hs.rep.1⟩
 have q0:a∈r0:=j.symm.subset (by simp[ha]);have h1:∀ w∈r0,w=j5 l m a∨w∈v:=λ w hw=>by simpa using j.subset hw
 by_cases q1:a.s∈S'
 · have d:=tx X hs hm hk hb hl ha (ka:=true) (by simp[q1]) j;have hc:=d.rep.card;have h4:Nat.ble (v.length+1) e=true:=C5 (by omega);rw[h4] at h
   have h:d7 (f (a.s^^^m)) g (v.length+1) (λ h=>h r0) (z - a.c - a.c)=false:=by
    revert h;simp only[B3]
    cases d7 (f (a.s^^^m)) g (v.length+1) (λ h=>h r0) (z - a.c - a.c)<;>simp
   exact⟨_,_,q3 ▸ g9 X (λ h=>rfl) d h2 hk h,d,h1⟩
 · have h0:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (j5 l m a :: v):=by
    rw[ew];exact(f4 h9 q0).trans j
   have d:=tx X hs hm hk hb hl ha (ka:=false) (by simp[q1]) h0;simp only[B4,Nat.sub_zero] at d;have hc:=d.rep.card;have h8:=h0.length_eq;simp only[G9] at h8;have h4:Nat.ble v.length e=true:=C5 (by omega);rw[h4] at h
   have h:d7 (f (a.s^^^m)) g v.length (x5 a.s r0) (z - a.c)=false:=by
    revert h;simp only[B3]
    cases d7 (f (a.s^^^m)) g v.length (x5 a.s r0) (z - a.c)<;>simp
   have h5:v.length=(r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).length:=by omega
   exact⟨_,_,h5 ▸ g9 X (di _ h9) d h2 hk h,d,λ w hw=>h1 w (F3 hw)⟩
lemma ac {f:ℕ->ℕ->ℕ->Y W->J}{e n z q t k k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(hs:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hn:n=v.length)(q2:S'.card≤ e)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hq:a.s+1≠q)(hp:gm (pos' t) l f m g e n z q v=false) : ∃ z' r,f (a.s^^^m) r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=j5 l m a∨w∈v:=by
 cases t with
 | succ t0 =>obtain⟨z',r,hf,d,j⟩:=pu X hs hm hk hn q2 hb hl ha hq ha hp;exact⟨z',r,am9 X d hl hf,d,j⟩
 | zero =>
  subst hn;change yb f l m g e v.length z q v=false at hp;unfold yb at hp;rw[ie hs.spok] at hp;have h3:=hb.min hl hm.2;have q4:=hb.fresh hl hm.2
  have h4:∀ w∈v,w.s≠(j5 l m a).s:=λ w hw e=>q4 (by
   change a.s^^^m∈_;have:w.s=a.s^^^m:=e
   rw[<-this];exact c7 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
  obtain⟨r0,h0,h2⟩:=gf (j5 l m a) v h4;have h6:=ii (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl;obtain⟨q0,h9⟩:=ig hp ha hq h6;have q5:r0.length=v.length+1:=by rw[h0.length_eq];simp
  have h8:(r0.map W.s).Nodup:=by refine(h0.map W.s).nodup_iff.2 ?_;simp only[B9,C7,D9,not_exists,not_and];exact⟨λ w hw=>h4 w hw,hs.rep.1⟩
  have q3:a∈r0:=h0.symm.subset (by simp[ha]);have j:∀ w∈r0,w=j5 l m a∨w∈v:=λ w hw=>by simpa using h0.subset hw
  by_cases q1:a.s∈S'
  · have d:=tx X hs hm hk hb hl ha (ka:=true) (by simp[q1]) h0;have hc:=d.rep.card;have h:=h9 (C5 (by omega));rw[h2] at h;exact⟨_,_,q5 ▸ g9 X (λ h=>rfl) d h3 hk h,d,j⟩
  · have h1:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (j5 l m a :: v):=by
     rw[ew];exact(f4 h8 q3).trans h0
    have d:=tx X hs hm hk hb hl ha (ka:=false) (by simp[q1]) h1;simp only[B4,Nat.sub_zero] at d;have hc:=d.rep.card;have h7:=h1.length_eq;simp only[G9] at h7;have h:=q0 (C5 (by omega)) (mh (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl ha q1);rw[h2] at h;have h5:v.length=(r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).length:=by omega
    exact⟨_,_,h5 ▸ g9 X (di _ h8) d h3 hk h,d,λ w hw=>j w (F3 hw)⟩
end sound
lemma l5 {p:X->J}{d:Y X}(h:x6 p d=false):∀ c∈d,p c=false:=by
 induction d with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (x6 p r) true (p a):J)=false at h;rw[bR] at h;intro c hc;simp only[A3] at hc
  rcases hc with rfl|hc
  · revert h;cases p c<;>simp
  · refine ih ?_ c hc;revert h;cases x6 p r<;>simp
lemma mm {h:X->X->J}{e:Y X}(d:ml h e=false):e.Pairwise (λ a c=>h a c=false):=by
 induction e with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (ml h r) true (x6 (h a) r):J)=false at d;rw[bR] at d;rw[C4];constructor
  · apply l5;revert d;cases x6 (h a) r<;>simp
  · apply ih;revert d;cases ml h r<;>simp
lemma dq {x y:ℕ}(h:x≠y):Nat.beq x y=false:=C1.2 λ h'=>h (A5 h')
lemma kl {h:X->X->J}{d:Y X}{q:ℕ}{a c:X}(k:(d.map X.s).Nodup)(hp:kj q h d=false)(z:a∈d)(v:a.s=q)(hc:c∈d)(j:c.s≠q):h a c=false:=by
 have f:∀ ys,(ys.map X.s).Nodup->a∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ ih=>@Bool.rec (λ_=>J) ih (x6 (λ c=>@Bool.rec (λ_=>J) (h u c) false (Nat.beq c.s q)) d) (Nat.beq u.s q)) ys=false ->
   x6 (λ c=>@Bool.rec (λ_=>J) (h a c) false (Nat.beq c.s q)) d=false:=by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp';simp only[B9,C7,D9] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s q)=false at hp';simp only[A3] at ha'
   rcases ha' with rfl|ha'
   · rw[v,F7] at hp';exact hp'
   · have n:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',v.trans e.symm⟩;rw[dq n] at hp';exact ih hnd'.2 ha' hp'
 have h2:=l5 (f d k z hp) c hc;beta_reduce at h2;rw[bR,dq j,B4] at h2;exact h2
lemma kn {h:X->X->J}{d:Y X}{q j:ℕ}{a c:X}(z:(d.map X.s).Nodup)(hp:km q j h d=false)(ha:a∈d)(hq:a.s=q)(hc:c∈d)(v:c.s=j):h a c=false:=by
 have k:∀ ys,(ys.map X.s).Nodup->a∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ ih=>@Bool.rec (λ_=>J) ih (@List.rec _ (λ_=>J) false (λ c _ jh=>@Bool.rec (λ_=>J) jh (h u c) (Nat.beq c.s j)) d) (Nat.beq u.s q)) ys=false ->
   @List.rec _ (λ_=>J) false (λ c _ jh=>@Bool.rec (λ_=>J) jh (h a c) (Nat.beq c.s j)) d=false:=by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp';simp only[B9,C7,D9] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s q)=false at hp';simp only[A3] at ha'
   rcases ha' with rfl|ha'
   · rw[hq,F7] at hp';exact hp'
   · have f:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',hq.trans e.symm⟩;rw[dq f] at hp';exact ih hnd'.2 ha' hp'
 have n:∀ ys,(ys.map X.s).Nodup->c∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ jh=>@Bool.rec (λ_=>J) jh (h a u) (Nat.beq u.s j)) ys=false->h a c=false:=by
  intro ys;induction ys with
  | nil=>intro _ hc';simp at hc'
  | cons u ys ih =>
   intro hnd' hc' hp';simp only[B9,C7,D9] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s j)=false at hp';simp only[A3] at hc'
   rcases hc' with rfl|hc'
   · rw[v,F7] at hp';exact hp'
   · have f:u.s≠j:=λ e=>hnd'.1 ⟨c,hc',v.trans e.symm⟩;rw[dq f] at hp';exact ih hnd'.2 hc' hp'
 exact n d z hc (k d z ha hp)
lemma ad (t:ℕ):pos t=pos' t:=by cases t<;>simp[pos,pos']
lemma jy {e:Y X}{a:X}(d:a∈e)(h:a.r0=false):a∈fs e:=by
 induction e with
 | nil=>simp at d
 | cons x e ih =>
  change a∈@Bool.rec (λ_=>Y X) (x :: fs e) (fs e) x.r0;simp only[A3] at d
  rcases d with rfl|d
  · rw[h];simp
  · cases x.r0
    · exact E0 _ (ih d)
    · exact ih d
lemma vz {h:X->X->J}{f:Y X}(n:ml h f=false){a c:X}(j:a∈f)(k:c∈f)(d:a≠c) : h a c=false∨h c a=false:=by have e:=mm n;have:Std.Symm (λ a c:V_meta_127690__k14.X=>h a c=false∨h c a=false):=⟨λ a b h=>h.symm⟩;exact(e.imp (S:=λ a c=>h a c=false∨h c a=false) λ h=>A9 h).forall j k d
lemma py {h:X->X->J}:∀ (xs zs:Y X), @List.rec _ (λ_=>Y X->J) (λ_=>false) (λ a r ih zs=>@Bool.rec (λ_=>J) (ih (a :: zs)) (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (ih zs) true (x6 (h a) zs)) true (x6 (h a) r)) a.r0) xs zs=false -> (∀ a∈xs,a.r0=true->∀ c∈zs,h a c=false) ∧ (∀ a∈xs,∀ c∈xs,a≠c->(a.r0=true∨c.r0=true)->h a c=false∨h c a=false):=by
 intro xs;induction xs with
 | nil=>intro zs _;exact⟨by simp,by simp⟩
 | cons u r ih =>
  intro zs hp;change @Bool.rec (λ_=>J) _ _ u.r0=false at hp
  cases hu:u.r0 with
  | false =>
   rw[hu] at hp;dsimp only at hp;obtain⟨h1,h2⟩:=ih (u :: zs) hp;have f:u.r0≠true:=by rw[hu];simp
   refine⟨λ a ha ha0 c hc=>?_,λ a ha c hc hne hr=>?_⟩
   · simp only[A3] at ha;rcases ha with rfl|ha;exact absurd ha0 f;exact h1 a ha ha0 c (by simp[hc])
   · simp only[A3] at ha hc
     rcases ha with rfl|ha<;>rcases hc with rfl|hc
     · exact absurd rfl hne
     · exact A8 (h1 c hc (hr.resolve_left f) a (by simp))
     · exact A9 (h1 a ha (hr.resolve_right f) c (by simp))
     · exact h2 a ha c hc hne hr
  | true =>
   rw[hu] at hp;dsimp only at hp
   cases d:x6 (h u) r with
   | true=>rw[d] at hp;simp at hp
   | false =>
    rw[d] at hp;dsimp only at hp
    cases e:x6 (h u) zs with
    | true=>rw[e] at hp;simp at hp
    | false =>
     rw[e] at hp;dsimp only at hp;obtain⟨h1,h2⟩:=ih zs hp;refine⟨λ a ha ha0 c hc=>?_,λ a ha c hc hne hr=>?_⟩
     · simp only[A3] at ha;rcases ha with rfl|ha;exact l5 e c hc;exact h1 a ha ha0 c hc
     · simp only[A3] at ha hc
       rcases ha with rfl|ha<;>rcases hc with rfl|hc
       · exact absurd rfl hne
       · exact A9 (l5 d c hc)
       · exact A8 (l5 d a ha)
       · exact h2 a ha c hc hne hr
lemma ki {h:X->X->J}{d:Y X}(k:gr h d=false){a c:X}(f:a∈d)(j:c∈d)(e:a≠c)(n:a.r0=true∨c.r0=true):h a c=false∨h c a=false :=
 (py d [] k).2 a f c j e n
def Cod (R:ℕ->ℕ)(v:List W):Prop:=∀ w∈v,w.r=0∨w.r=R w.s
def RR (R:ℕ->ℕ):Prop:=∀ d a b,R a≠0->R b≠0->¬ Al R d a b
lemma qy (d:J)(a c:W):(b5 d a c).r=0:=by cases d<;>rfl
lemma iw (v:Y W):(frz v).map W.s=v.map W.s:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change w.s :: (frz v).map W.s=_;rw[ih];rfl
lemma qt (v:Y W):(frz v).length=v.length:=by have:=congrArg List.length (iw v);simpa using this
lemma ez {v:Y W}{w:W}(d:w∈frz v):∃ w0∈v,w=⟨w0.s,w0.a,w0.b,w0.c,3,w0.p,w0.q,w0.sp0,w0.spN,w0.sp1⟩:=by
 induction v with
 | nil=>simp[frz] at d
 | cons u v ih =>
  change w∈(⟨u.s,u.a,u.b,u.c,3,u.p,u.q,u.sp0,u.spN,u.sp1⟩ :: frz v) at d;simp only[A3] at d
  rcases d with rfl|d
  · exact⟨u,by simp,rfl⟩
  · obtain⟨w0,h1,h2⟩:=ih d;exact⟨w0,by simp[h1],h2⟩
lemma ze (v:Y W)(j:ℕ):cnt (frz v) j=cnt v j:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change fl ⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN,w.sp1⟩ j+cnt (frz v) j=_;rw[ih];rfl
lemma zf {v:Y W}{S:I ℕ}(h:y4 v S):y4 (frz v) S:=by refine⟨?_,?_⟩<;>rw[iw];exact h.1;exact h.2
lemma zg {P:Y ℕ}{v:Y W}(h:∀ w∈v,WOk P w):∀ w∈frz v,WOk P w:=by intro w hw;obtain⟨w0,d,rfl⟩:=ez hw;have h0:=h w0 d;exact⟨h0.pa,h0.pb,h0.ec,h0.ca,h0.cb⟩
lemma xm {l:ℕ}{v:Y W}(h:∀ w∈v,fk l w.s):∀ w∈frz v,fk l w.s:=by intro w hw;obtain⟨w0,d,rfl⟩:=ez hw;exact h w0 d
lemma xn {l:ℕ}{v:Y W}(h:∀ w∈v,SpOk l w):∀ w∈frz v,SpOk l w:=by intro w hw;obtain⟨w0,d,rfl⟩:=ez hw;have h0:=h w0 d;exact⟨h0.ep,h0.eq,h0.es0,h0.esN,h0.es1⟩
lemma qx {v:Y W}{d:ℕ}(h:∀ w∈v,w.r=0->w.s≤ d):l0 v≤ d:=by
 induction v with
 | nil=>simp[l0]
 | cons w v ih =>
  change(@Bool.rec (λ_=>ℕ) (l0 v) (@Bool.rec (λ_=>ℕ) w.s (l0 v) (Nat.ble w.s (l0 v))) (Nat.beq w.r 0):ℕ)≤ d;have e:=ih λ u hu=>h u (by simp[hu])
  cases hr:Nat.beq w.r 0 with
  | false=>exact e
  | true =>
   have hw:=h w (by simp) (A5 hr)
   cases Nat.ble w.s (l0 v)<;>simpa using (by omega:_)
lemma md {v:Y W}{w:W}(d:w∈v)(f:w.r=0):w.s≤ l0 v:=by
 induction v with
 | nil=>simp at d
 | cons u v ih =>
  change w.s≤ @Bool.rec (λ_=>ℕ) (l0 v) (@Bool.rec (λ_=>ℕ) u.s (l0 v) (Nat.ble u.s (l0 v))) (Nat.beq u.r 0);simp only[A3] at d
  rcases d with rfl|d
  · rw[f,F7]
    cases hb:Nat.ble w.s (l0 v)
    · exact le_rfl
    · exact E5 hb
  · have e:=ih d
    cases Nat.beq u.r 0
    · exact e
    · cases hb:Nat.ble u.s (l0 v)
      · have:l0 v< u.s:=by by_contra hc;rw[C5 (by omega)] at hb;simp at hb
        change w.s≤ u.s;omega
      · exact e
lemma ja {v:Y W}(h:∀ w∈v,w.r≠0):l0 v=0 :=
 Nat.eq_zero_of_le_zero (qx λ w hw hr=>absurd hr (h w hw))
lemma ak2 {R0 R1:ℕ->ℕ}{m T:ℕ}(h2:∀ d a b,(R1 a=0∨R1 b=0)->Al R1 d a b){k t:ℕ}{S:I ℕ}(hl:Live R0 m T k t S)(hm:b4 m T k t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) : Live R1 m T k t S∨∃ k0 d a b S1,k=k0+1∧R1 a≠0∧R1 b≠0∧Bi R0 d a b S S1∧Live R0 m T k0 t S1:=by
 induction hl with
 | stop=>exact A9 .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ
  have j:a^^^m∉C m (Q∪((insert a U:I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[F5,E4,G6] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A9 (A8 (by simp[hx]))
  have v:a^^^m∉U:=λ h=>j (A9 (A8 (by simp[h])));have f:R1 (a^^^m)=0:=by by_contra h;exact j (A9 (A9 h))
  have h0:b4 m T k t (C m (Q∪((insert (a^^^m) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (A9 (A8 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A8 (A9 (A9 hx))
   · simp only[F5,E4,G6] at hx
     rcases hx with rfl|hx
     · exact A9 rfl
     · exact A8 (A9 (A8 (by simp[hx])))
   · exact A8 (A8 hx)
  rcases ih h0 with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,n⟩,hl1⟩
  · exact A9 (.un h)
  · have nx:x≠a^^^m:=λ e=>hx (e ▸ f);have ny:y≠a^^^m:=λ e=>hy (e ▸ f)
    have h1:a^^^m∈V:=by
     have:a^^^m∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
     ext z;by_cases hz:z=a^^^m
     · subst hz;simp[v,C9 nx,C9 ny]
     · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A6,hz,H6,H3,ne_eq,H1,true_and] at this⊢
       exact this
    refine A8 ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,n⟩,?_⟩
    · rw[eU];ext z;simp only[A6];grind
    · ext z;simp only[A6];grind
    · refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[E9,E3 h1]
      rw[this];exact hl1
 | @bi k t d0 a b U hab hal0 hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ;have h3:Bi R0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,hal0⟩
  by_cases hW:R1 a≠0∧R1 b≠0
  · exact A8 ⟨k,d0,a,b,_,rfl,hW.1,hW.2,h3,hl⟩
  have n:Al R1 d0 a b:=h2 _ _ _ (by by_contra hc;push Not at hc;exact hW hc)
  have j:op d0 a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[F5,E4,G6] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A9 (A8 (by simp[hx]))
  have v:op d0 a b∉U:=λ h=>j (A9 (A8 (by simp[h])));have f:R1 (op d0 a b)=0:=by by_contra h;exact j (A9 (A9 h))
  have h0:b4 m T k t (C m (Q∪((insert (op d0 a b) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (A9 (A8 (by simp))) (A9 (A8 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A8 (A9 (A9 hx))
   · simp only[F5,E4,G6] at hx
     rcases hx with rfl|hx
     · exact A9 rfl
     · exact A8 (A9 (A8 (by simp[hx])))
   · exact A8 (A8 hx)
  rcases ih h0 with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
  · exact A9 (.bi hab n h)
  · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ f);have ny:y≠o:=λ e=>hy (e ▸ f)
    have h1:o∈V:=by
     have:o∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase o)):=by
     ext z;by_cases hz:z=o
     · subst hz;simp[v,C9 nx,C9 ny]
     · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A6,hz,H6,H3,ne_eq,H1,true_and] at this⊢
       exact this
    refine A8 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
     ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
    · rw[eU];ext z;simp only[A6];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
    · ext z;simp only[A6];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
    · refine .bi hab hal0 ?_
      have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E9,<-ho,E3 h1]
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
 | bi hab _ _ ih=>exact .bi hab (yt _ _ _) ih
lemma LiveGt.mono {R:ℕ->ℕ}{e f m T k t:ℕ}{S:I ℕ}(h:LiveGt R f m T k t S)(j:e≤ f):LiveGt R e m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi _ _ d _ _ _ hab hg _ ih=>exact .bi (d:=d) hab (hg.imp id λ hh=>by omega) ih
lemma Live.toGt {R:ℕ->ℕ}(f:RR R){e m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):LiveGt R e m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi k t d a b U hab hal _ ih =>refine .bi hab (A9 ?_) ih;by_contra hc;push Not at hc;exact f d a b hc.1 hc.2 hal
lemma Live.toGt0 {R:ℕ->ℕ}{m T k t:ℕ}{S:I ℕ}(f:Live Z0 m T k t S)(h:b4 m T k t (C m S)):LiveGt R 0 m T k t S:=by
 induction f with
 | stop=>exact .stop
 | @un k t a U f ih =>have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;exact .un (ih (hu.min f h).2)
 | @bi k t d a b U hab hal f ih =>have hb:Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have h0:op d a b≠0:=λ e=>hb.fresh f h (by rw[e];simp[C]);exact .bi hab (A8 (by omega)) (ih (hb.min f h).2)
lemma zd {R:ℕ->ℕ}(hR:RR R)(h7:∀ d a b,(R a=0∨R b=0)->Al R d a b){h4 m T:ℕ}{k t:ℕ}{S:I ℕ}(hl:LiveGt R h4 m T k t S)(hm:b4 m T k t (C m ({x|R x≠0}∪(S:Set ℕ)))) : Live R m T k t S∨∃ k0 d a b S1,k=k0+1∧R a≠0∧R b≠0∧h4< op d a b ∧ Bi Z0 d a b S S1∧LiveGt R (op d a b) m T k0 t S1:=by
 induction hl with
 | stop=>exact A9 .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ
  have j:a^^^m∉C m (Q∪((insert a U:I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.toZ0.steps.widen λ x hx=>?_;simp only[F5,E4,G6] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A9 (A8 (by simp[hx]))
  have h0:a^^^m∉U:=λ h=>j (A9 (A8 (by simp[h])));have f:R (a^^^m)=0:=by by_contra h;exact j (A9 (A9 h))
  have n:b4 m T k t (C m (Q∪((insert (a^^^m) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (A9 (A8 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A8 (A9 (A9 hx))
   · simp only[F5,E4,G6] at hx
     rcases hx with rfl|hx
     · exact A9 rfl
     · exact A8 (A9 (A8 (by simp[hx])))
   · exact A8 (A8 hx)
  rcases ih n with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt,⟨hxy,V,e1,rfl,h2⟩,hl1⟩
  · exact A9 (.un h)
  · have nx:x≠a^^^m:=λ e=>hx (e ▸ f);have ny:y≠a^^^m:=λ e=>hy (e ▸ f)
    have v:a^^^m∈V:=by
     have:a^^^m∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
     ext z;by_cases hz:z=a^^^m
     · subst hz;simp[h0,C9 nx,C9 ny]
     · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A6,hz,H6,H3,ne_eq,H1,true_and] at this⊢
       exact this
    refine A8 ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,hgt,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,h2⟩,?_⟩
    · rw[eU];ext z;simp only[A6];grind
    · ext z;simp only[A6];grind
    · refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[E9,E3 v]
      rw[this];exact hl1
 | @bi k t d0 a b U hab hgt0 hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ;have h6:Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,yt _ _ _⟩
  have j:op d0 a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.toZ0.steps.widen λ x hx=>?_;simp only[F5,E4,G6] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A9 (A8 (by simp[hx]))
  have h0:op d0 a b∉U:=λ h=>j (A9 (A8 (by simp[h])));have f:R (op d0 a b)=0:=by by_contra h;exact j (A9 (A9 h))
  have n:b4 m T k t (C m (Q∪((insert (op d0 a b) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (A9 (A8 (by simp))) (A9 (A8 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A8 (A9 (A9 hx))
   · simp only[F5,E4,G6] at hx
     rcases hx with rfl|hx
     · exact A9 rfl
     · exact A8 (A9 (A8 (by simp[hx])))
   · exact A8 (A8 hx)
  by_cases hW:R a≠0∧R b≠0
  · have h1:h4< op d0 a b:=hgt0.resolve_left (by push Not;exact hW)
    rcases ih n with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    · exact A8 ⟨k,d0,a,b,_,rfl,hW.1,hW.2,h1,h6,h.toGt hR⟩
    · have h3:op d x y≠op d0 a b:=by
       intro e;have h8:Bi Z0 d x y (insert (op d0 a b) U) (insert (op d x y) V):=⟨hxy,V,e1,rfl,hal'⟩;exact h8.fresh hl1.toZ0 (n.mono (y5 G8)) (c7 _ _ (by rw[e];simp))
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
         · subst hz;simp[h0,C9 nx,C9 ny]
         · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
           simp only[A6,hz,H6,H3,ne_eq,H1,true_and] at this⊢
           exact this
        refine A8 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
         ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
        · rw[eU];ext z;simp only[A6];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
        · ext z;simp only[A6];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
        · refine .bi (d:=d0) hab (A8 hlt) ?_
          have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E9,<-ho,E3 v]
          rw[this];exact hl1
      · refine A8 ⟨k0+1,d0,a,b,insert (op d0 a b) U,rfl,hW.1,hW.2,h1,h6,?_⟩;rw[e1];exact .bi (d:=d) hxy (A8 hgt) (hl1.mono (le_of_lt hgt))
  · have h5:R a=0∨R b=0:=by by_contra hc;push Not at hc;exact hW hc
    have h2:Al R d0 a b:=h7 _ _ _ h5
    rcases ih n with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    · exact A9 (.bi hab h2 h)
    · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ f);have ny:y≠o:=λ e=>hy (e ▸ f)
      have v:o∈V:=by
       have:o∈insert x (insert y V):=by rw[<-e1];simp
       simp at this;rcases this with h|h|h
       · exact absurd h.symm nx
       · exact absurd h.symm ny
       · exact h
      have eU:U=insert x (insert y (V.erase o)):=by
       ext z;by_cases hz:z=o
       · subst hz;simp[h0,C9 nx,C9 ny]
       · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
         simp only[A6,hz,H6,H3,ne_eq,H1,true_and] at this⊢
         exact this
      refine A8 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
       ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
      · rw[eU];ext z;simp only[A6];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
      · ext z;simp only[A6];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
      · refine .bi (d:=d0) hab (A9 h5) ?_
        have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E9,<-ho,E3 v]
        rw[this];exact hl1
lemma iv {R0 R1:ℕ->ℕ}{m T:ℕ}(h0:∀ d a b,(R1 a=0∨R1 b=0)->Al R1 d a b){k t:ℕ}{f:J}{a b:ℕ}{S S1:I ℕ}(h5:R1 a=0∨R1 b=0)(hb:Bi R0 f a b S S1)(hl:Live R0 m T k t S1)(hm:b4 m T (k+1) t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) : Live R1 m T k t S1∨∃ k0 d x y S',k+1=k0+1∧R1 x≠0∧R1 y≠0∧Bi R0 d x y S S'∧Live R0 m T k0 t S':=by
 obtain⟨h1,U,rfl,rfl,j⟩:=hb;set Q:Set ℕ:={x|R1 x≠0} with hQ
 have v:op f a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
  intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[F5,E4,G6] at hx
  rcases hx with rfl|hx
  · exact hg
  · exact A9 (A8 (by simp[hx]))
 have h2:op f a b∉U:=λ h=>v (A9 (A8 (by simp[h])));have n:R1 (op f a b)=0:=by by_contra h;exact v (A9 (A9 h))
 have h3:b4 m T k t (C m (Q∪((insert (op f a b) U:I ℕ):Set ℕ))):=by
  intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=f) (a:=a) (b:=b) (A9 (A8 (by simp))) (A9 (A8 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
  · exact A8 (A9 (A9 hx))
  · simp only[F5,E4,G6] at hx
    rcases hx with rfl|hx
    · exact A9 rfl
    · exact A8 (A9 (A8 (by simp[hx])))
  · exact A8 (A8 hx)
 rcases ak2 h0 hl h3 with h|⟨k0,d,x,y,S2,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
 · exact A9 h
 · set o:=op f a b with ho;have nx:x≠o:=λ e=>hx (e ▸ n);have ny:y≠o:=λ e=>hy (e ▸ n)
   have h4:o∈V:=by
    have:o∈insert x (insert y V):=by rw[<-e1];simp
    simp at this;rcases this with h|h|h
    · exact absurd h.symm nx
    · exact absurd h.symm ny
    · exact h
   have eU:U=insert x (insert y (V.erase o)):=by
    ext z;by_cases hz:z=o
    · subst hz;simp[h2,C9 nx,C9 ny]
    · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
      simp only[A6,hz,H6,H3,ne_eq,H1,true_and] at this⊢
      exact this
   refine A8 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
    ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
   · rw[eU];ext z;simp only[A6];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
   · ext z;simp only[A6];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
   · refine .bi h1 j ?_
     have:insert (op f a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E9,<-ho,E3 h4]
     rw[this];exact hl1
lemma an {R0:ℕ->ℕ}{m T a k t:ℕ}{d:J}{x y:ℕ}{S S1 S2:I ℕ}(hu:Un m a S S1)(f:a^^^m∉S)(nx:x≠a^^^m)(ny:y≠a^^^m)(hb:Bi R0 d x y S1 S2)(hl:Live R0 m T k t S2) : ∃ S',Bi R0 d x y S S'∧Live R0 m T (k+1) (t+1) S':=by
 obtain⟨U,eS,e⟩:=hu;obtain⟨v,V,e1,e2,hal'⟩:=hb;have j:a^^^m∉U:=λ h=>f (by rw[eS];simp[h])
 have n:a^^^m∈V:=by
  have:a^^^m∈insert x (insert y V):=by rw[<-e1,e];simp
  simp at this;rcases this with h|h|h
  · exact absurd h.symm nx
  · exact absurd h.symm ny
  · exact h
 have eU:U=insert x (insert y (V.erase (a^^^m))):=by
  ext z;by_cases hz:z=a^^^m
  · subst hz;simp[j,C9 nx,C9 ny]
  · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[<-e,e1]
    simp only[A6,hz,H6,H3,ne_eq,H1,true_and] at this⊢
    exact this
 refine⟨insert a (insert (op d x y) (V.erase (a^^^m))),
  ⟨v,insert a (V.erase (a^^^m)),?_,?_,hal'⟩,?_⟩
 · rw[eS,eU];ext z;simp only[A6];grind
 · ext z;simp only[A6];grind
 · refine .un ?_
   have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[E9,E3 n]
   rw[this,<-e2];exact hl
lemma StOk.frz {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S):StOk P T l k t z (frz v) S:=by obtain⟨b,h1,h2,h3⟩:=d.bud;refine⟨zf d.rep,zg d.wok,xm d.good,xn d.spok,b,h1,h2,?_⟩;rw[h3];exact j6 λ j _=>by rw[ze]
lemma xx (F:ℕ->ℕ->ℕ->ℕ->Y W->J)(l m g k t z n o d:ℕ)(v:Y W)(y:ℕ)(h:mv F l m g k t z n o d v y=false) : ab (F (k - 1) t) (pos' t) m g (k - t - y) n o d z v gr=false ∧ ∀ s,t=s+1->gm (pos' s) l (λ q n1 z v=>ku s l (k - s) n1 v (λ o1 tw1 y => bif ab (F (k - 2) s) (pos' s) m g (k - 1 - s - y) n1 o1 tw1 z v (kj q) then true else prd s (λ s=>gm (pos' s) l (λ q' n2 z v=>ku s l (k - 1 - s) n2 v (λ o2 tw2' y => ab (F (k - 3) s) (pos' s) m g (k - 2 - s - y) n2 o2 tw2' z v (km q q'))) m g (k - 1 - s - y) n1 z (q+1) v))) m g (k - s - y) n z 0 (frz v)=false:=by
 change(@Bool.rec (λ_=>J) (prd t (λ s=>(λ v'=>gm (pos s) l (λ q n1 z v=>ku s l (k - s) n1 v (λ o1 tw1 y =>
   (@Bool.rec (λ_=>J) (prd s (λ s=>gm (pos s) l (λ q' n2 z v=>ku s l (k - 1 - s) n2 v (λ o2 tw2' y =>
    ab (F (k - 3) s) (pos s) m g (k - 2 - s - y) n2 o2 tw2' z v (km q q')))
    m g (k - 1 - s - y) n1 z (q+1) v)) true
    (ab (F (k - 2) s) (pos s) m g (k - 1 - s - y) n1 o1 tw1 z v (kj q)):J))) m g (k - s - y) n z 0 v')
   (frz v))) true
   (ab (F (k - 1) t) (pos t) m g (k - t - y) n o d z v gr):J)=false at h
 simp only[bR,ad] at h
 cases h1:ab (F (k - 1) t) (pos' t) m g (k - t - y) n o d z v gr with
 | true=>rw[h1] at h;simp at h
 | false =>
  rw[h1,B4] at h;refine⟨rfl,?_⟩;rintro s rfl;dsimp only[prd] at h
  cases hp:pos' s<;>simp only[hp,cond_true,cond_false] at h⊢<;>exact h
lemma NK.sizeB {m T k e t:ℕ}{S S1:I ℕ}{d:J}{a b n y:ℕ}(hn:S.card=n)(h:Min R m T (e+1) t S)(v:e+1≤ k)(hb:Bi R d a b S S1)(f:Live R m T e t S1)(j:y=0∨(y=1∧n+t=k∧NK R m T (e+1) t S)):S1.card≤ k - t - y:=by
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
lemma xz {h4:ℕ}{f:ℕ->ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_127690__k14.X->V_meta_127690__k14.X->J)->Y V_meta_127690__k14.X->J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(j:S'.card≤ e)(hb:Bi R d' x y S S')(hl:Live R m T k' t S')(h0:h4< op d' x y)(h5:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (bd d l (e7 d l v) (g8 d v)) -> h (bd d l (e7 d l v) (g8 d v) a) (bd d l (e7 d l v) (g8 d v) c)=false∨h (bd d l (e7 d l v) (g8 d v) c) (bd d l (e7 d l v) (g8 d v) a)=false)(hp:jc h4 f d m g e n (e7 d l v) (g8 d v) z v go=false):∃ z' r,f r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw[ya _ _ _ l _ _ _ _ _ _ _ _ hs.spok] at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases h5 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=w6 X hs hm hk hd hn j hb hl ha hc (λ_=>by rw[y0];exact h0) h
   exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,y0],by rw[e,qy]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=w6 X hs hm hk hd hn j hb.symm hl hc ha (λ_=>by rw[y0,i7];exact h0) h
   exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,y0,i7],by rw[e,qy]⟩) id⟩
lemma fb {f:ℕ->ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_127690__k14.X->V_meta_127690__k14.X->J)->Y V_meta_127690__k14.X->J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(j:S'.card≤ e)(hb:Bi R d' x y S S')(hl:Live R m T k' t S')(h4:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (bd d l (e7 d l v) (g8 d v)) -> h (bd d l (e7 d l v) (g8 d v) a) (bd d l (e7 d l v) (g8 d v) c)=false∨h (bd d l (e7 d l v) (g8 d v) c) (bd d l (e7 d l v) (g8 d v) a)=false)(hp:ab f d m g e n (e7 d l v) (g8 d v) z v go=false):∃ z' r,f r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw[zq _ _ l _ _ _ _ _ _ _ _ hs.spok] at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases h4 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=w6 X hs hm hk hd hn j hb hl ha hc (λ h0=>by simp at h0) h
   exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,y0],by rw[e,qy]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=w6 X hs hm hk hd hn j hb.symm hl hc ha (λ h0=>by simp at h0) h
   exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,y0,i7],by rw[e,qy]⟩) id⟩
lemma mg {R:ℕ->ℕ}(hR:RR R){F:ℕ->ℕ->ℕ->ℕ->Y W->J}(hF:∀ {R':ℕ->ℕ},RR R'->∀ (k t z:ℕ) (v:Y W) (S:I ℕ),F k t v.length z v=false->StOk P T l k t z v S->Cod R' v->∀ k'≤ k,¬ Min R' m T k' t S){k t z y:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(a1:Cod R v)(z0:2≤ v.length)(h:mv F l m g k t z v.length (e7 (pos' t) l v) (g8 (pos' t) v) v y=false):∀ k'≤ k,Min R m T k' t S->(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S))->False:=by
 intro k' hk hm hy;obtain⟨hA,hN⟩:=xx F l m g k t z v.length (e7 (pos' t) l v) (g8 (pos' t) v) v y h;have q0:=hs.rep.card
 have q6:∀ {R':ℕ->ℕ} {v r:Y W} {o:ℕ},Cod R' v->(∀ w∈r,(w.s=o∧w.r=0)∨w∈v)->Cod R' r:=by
  intro R' v r o hv hr w hw
  rcases hr w hw with ⟨_,h⟩|h
  · exact A9 h
  · exact hv w h
 have q7:∀ {R':ℕ->ℕ} {v r:Y W} {a:W},Cod R' v->(∀ w∈r,w=j5 l m a∨w∈v)->Cod R' r:=by
  intro R' v r o hv hr w hw
  rcases hr w hw with h|h
  · exact A9 (by rw[h];rfl)
  · exact hv w h
 have q3:∀ {k0:ℕ} {d:J} {a b:ℕ} {S1:I ℕ},k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->False:=by
  intro k0 d a b S1 hk' hb hl;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
  obtain⟨z',r,hf,b0,h0⟩:=fb X hs hm (by omega) rfl rfl (NK.sizeB q0 hm hk hb hl hy) hb hl (λ h xs hp a c ha hc hax hcy hxs=>by
   subst hxs;refine ki hp (D0 ha) (D0 hc) ?_ ?_
   · intro e;have:a.s=c.s:=congrArg V_meta_127690__k14.X.s e;exact hb.1 (by rw[<-hax,<-hcy,this])
   · by_contra hc';push Not at hc';obtain⟨_,U,_,_,q8⟩:=hb;have g1:a.r≠0:=λ e=>hc'.1 (by change Nat.beq a.r 0=true;rw[e];rfl);have g2:c.r≠0:=λ e=>hc'.2 (by change Nat.beq c.r 0=true;rw[e];rfl);have h1:a.r=R a.s:=(a1 a ha).resolve_left g1;have h2:c.r=R c.s:=(a1 c hc).resolve_left g2;rw[<-hax,<-hcy] at q8
     exact hR _ _ _ (by rw[<-h1];exact g1) (by rw[<-h2];exact g2) q8) hA
  exact hF hR _ _ _ _ _ hf b0 (q6 a1 h0) k0 (by simpa using hk) (hb.min hl hm.2)
 classical
 let R1:ℕ->ℕ:=λ x=>if x∈S then 3 else 0
 have v2:RR R1:=by
  intro d' x y hx hy q8;have x2:x∈S:=by by_contra h';simp[R1,h'] at hx
  have b1:y∈S:=by by_contra h';simp[R1,h'] at hy
  simp only[Al,R1,if_pos x2,if_pos b1] at q8
  cases d'<;>simp at q8
 have h5:∀ d' x y,(R1 x=0∨R1 y=0)->Al R1 d' x y:=by intro d' x y hxy;unfold Al;rcases hxy with h|h<;>rw[h]<;>cases d'<;>simp
 have a2:Cod R1 (frz v):=by intro w hw;right;obtain⟨w0,x0,rfl⟩:=ez hw;have x1:w0.s∈S:=hs.rep.mem.2 ⟨w0,x0,rfl⟩;simp[R1,x1]
 rcases nq k' t S hm (by omega) with
  ⟨k0,d,a,b,S1,rfl,hb,hl⟩|⟨k0,t0,a,d,c,S1,S2,rfl,rfl,hu,hb,hl⟩ |
  ⟨k0,t0,a,a',d,S1,S2,S3,rfl,rfl,hu,hne,hu',hb,hl⟩
 · exact q3 rfl hb hl
 · obtain⟨k,rfl⟩:∃ j,k=j+2:=⟨k - 2,by omega⟩;have q1:=hb.live hl;have h4:a^^^m∉S:=λ h=>hu.fresh q1 hm.2 (c7 _ _ (by simpa using h))
   have v3:b4 m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S1:Set ℕ))):=by
    intro q u hu' hq hqt hsol;refine hm.2 (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (c7 _ _ (by simpa using hu.sub.1)) (hsol.widen ?_));rintro x ((hx|hx)|hx)
    · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
      exact A8 (A9 h9)
    · have q5:=hu.sub.2 hx;simp only[A6] at q5
      rcases q5 with rfl|q5
      · exact A9 rfl
      · exact A8 (A9 q5)
    · exact A8 (A8 hx)
   have f2:R1 (a^^^m)=0∨R1 c=0:=A9 (by simp[R1,h4])
   rcases iv h5 f2 hb hl v3 with hl'|⟨k1,d',x,y,S1',hk1,hx,b1,f,hl1'⟩
   · have f:Bi R1 d (a^^^m) c S1 S2:=by
      obtain⟨c4,U,e1,e2,_⟩:=hb;exact⟨c4,U,e1,e2,h5 _ _ _ (A9 (by simp[R1,h4]))⟩
     have a4:=hs.frz;obtain⟨wa,u4,rfl⟩:=a4.rep.mem.1 hu.sub.1;have h2:=hN t0 rfl;obtain⟨z1,r1,h3,n,q2⟩:=ac X (k:=k+1) a4 hm (by omega) (qt v).symm (NK.sizeU q0 hm hk hu q1 hy) hu q1 u4 (by omega) h2;have h6:Min R1 m T (k0+1) t0 S1:=⟨f.live hl',(hu.min q1 hm.2).2⟩;obtain⟨y1,c3,v1⟩:=n7 X n h6 (by omega);have h3:=(c3 _).symm.trans h3;beta_reduce at h3;rw[Bool.cond_eq_ite] at h3
     split_ifs at h3 with hf2
     rw[Bool.not_eq_true] at hf2
     obtain⟨z',r,hf,b0,h0⟩:=fb X n h6 (by omega) rfl rfl (NK.sizeB n.rep.card h6 (by omega) f hl' v1) f hl' (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact A9 (kl (by rw[List.map_map];simpa[Function.comp_def,bd] using n.rep.1) hp (D0 ha) hax (D0 hc) (λ e=>f.1 (by rw[<-hcy,<-e];rfl)))) hf2
     exact hF v2 _ _ _ _ _ hf b0 (q6 (q7 a2 q2) h0) k0 (by simpa using hk) (f.min hl' h6.2)
   · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
     have c0:y∈S:=by by_contra h';simp[R1,h'] at b1
     obtain⟨S',f0,u1⟩:=an hu h4 (λ e=>h4 (e ▸ h9)) (λ e=>h4 (e ▸ c0)) f hl1';exact q3 (by omega) f0 u1
 · obtain⟨k,rfl⟩:∃ j,k=j+3:=⟨k - 3,by omega⟩;have q1:=hb.live hl;have a3:=hu'.live q1;have h4:a^^^m∉S:=λ h=>hu.fresh a3 hm.2 (c7 _ _ (by simpa using h));have c2:a'^^^m∉S1:=λ h=>hu'.fresh q1 (hu.min a3 hm.2).2 (c7 _ _ (by simpa using h))
   have c1:a'^^^m∉S:=by
    intro h0
    have u3:a'^^^m≠a:=by intro eq;apply hne;have:=congrArg (·^^^m) eq;rw[Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at this;exact this
    obtain⟨U,eS,w1⟩:=hu;rw[eS,A6] at h0
    rcases h0 with h1|h1
    · exact u3 h1
    · exact c2 (by rw[w1];simp[h1])
   have v4:b4 m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S2:Set ℕ))):=by
    intro q u hu1 hq hqt hsol
    refine hm.2 (q+2) (u+2) (by omega) (by omega) (by omega)
     (.un (a:=a) (c7 _ _ (by simpa using hu.sub.1))
      (.un (a:=a') (by
       have h1:=hu.sub.2 hu'.sub.1;simp only[A6] at h1
       rcases h1 with rfl|h1
       · exact A9 rfl
       · exact A8 (c7 _ _ (by simpa using h1))) (hsol.widen ?_)))
    rintro x ((hx|hx)|hx)
    · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
      exact A8 (A8 (A9 h9))
    · have h8:=hu'.sub.2 hx;simp only[A6] at h8
      rcases h8 with rfl|h8
      · exact A9 rfl
      · have h7:=hu.sub.2 h8;simp only[A6] at h7
        rcases h7 with rfl|h7
        · exact A8 (A9 rfl)
        · exact A8 (A8 (A9 h7))
    · exact A8 (A8 (A8 hx))
   have f2:R1 (a^^^m)=0∨R1 (a'^^^m)=0:=A9 (by simp[R1,h4])
   rcases iv h5 f2 hb hl v4 with hl'|⟨k1,d',x,y,S2',hk1,hx,b1,hb2,hl2'⟩
   · have f:Bi R1 d (a^^^m) (a'^^^m) S2 S3:=by
      obtain⟨c4,U,e1,e2,_⟩:=hb;exact⟨c4,U,e1,e2,h5 _ _ _ (A9 (by simp[R1,h4]))⟩
     have a4:=hs.frz;obtain⟨wa,u4,rfl⟩:=a4.rep.mem.1 hu.sub.1;have h2:=hN (t0+1) rfl;obtain⟨z1,r1,h3,n,q2⟩:=ac X (k:=k+2) a4 hm (by omega) (qt v).symm (NK.sizeU q0 hm hk hu a3 hy) hu a3 u4 (by omega) h2;have h6:Min R1 m T (k0+2) (t0+1) S1:=⟨hu'.live (f.live hl'),(hu.min a3 hm.2).2⟩;obtain⟨y1,c3,v1⟩:=n7 X n h6 (by omega);have h3:=(c3 _).symm.trans h3;beta_reduce at h3;rw[Bool.cond_eq_ite] at h3
     split_ifs at h3 with hf2
     obtain⟨wa',hwa',rfl⟩:=n.rep.mem.1 hu'.sub.1;obtain⟨z2,r2,b2,q4,u2⟩:=ac X (k:=k+1) n h6 (by omega) rfl (NK.sizeU n.rep.card h6 (by omega) hu' (f.live hl') v1) hu' (f.live hl') hwa' (by omega) h3;have b3:Min R1 m T (k0+1) t0 S2:=⟨f.live hl',(hu'.min (f.live hl') h6.2).2⟩;obtain⟨y2,w2,x8⟩:=n7 X q4 b3 (by omega);have b2:=(w2 _).symm.trans b2;beta_reduce at b2
     obtain⟨z',r,hf,b0,h0⟩:=fb X q4 b3 (by omega) rfl rfl (NK.sizeB q4.rep.card b3 (by omega) f hl' x8) f hl' (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact A9 (kn (by rw[List.map_map];simpa[Function.comp_def,bd] using q4.rep.1) hp (D0 ha) hax (D0 hc) hcy)) b2
     exact hF v2 _ _ _ _ _ hf b0 (q6 (q7 (q7 a2 q2) u2) h0) k0 (by simpa using hk) (f.min hl' b3.2)
   · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
     have c0:y∈S:=by by_contra h';simp[R1,h'] at b1
     obtain⟨S1',hb1',hl1'⟩:=an hu' c2 (λ e=>c1 (e ▸ h9)) (λ e=>c1 (e ▸ c0)) hb2 hl2';obtain⟨S',f0,u1⟩:=an hu h4 (λ e=>h4 (e ▸ h9)) (λ e=>h4 (e ▸ c0)) hb1' hl1';exact q3 (by omega) f0 u1
theorem pm : ∀ (fuel:ℕ) {R:ℕ->ℕ},RR R->∀ (k t z:ℕ) (v:Y W) (S:I ℕ),a8 l m g fuel k t v.length z v=false->StOk P T l k t z v S->Cod R v -> ∀ k'≤ k,¬ Min R m T k' t S:=by
 intro fuel
 induction fuel with
 | zero =>intro R _ k t z v S h hs _ k' hk hm;change g4 (pos t) l (k+1 - t) v.length v=false at h;rw[ad,f7 X hs hm hk] at h;exact Bool.noConfusion h
 | succ fuel ih =>
  intro R hR k t z v S h hs hcod k' hk hm;change(@Bool.rec (λ_=>J) (ku t l (k+1 - t) v.length v (λ o tw2 y=>mv (a8 l m g fuel) l m g k t z v.length o tw2 v y)) (g4 (pos t) l (k+1 - t) v.length v) (Nat.ble v.length 1):J)=false at h;rw[bR,ad] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw[h0,B3,f7 X hs hm hk] at h;exact Bool.noConfusion h
  | false =>
   rw[h0,cond_false] at h
   have d:2≤ v.length:=by by_contra hc;rw[C5 (by omega)] at h0;simp at h0
   obtain⟨y,e,f⟩:=n7 X hs hm hk;have hy:=(e _).symm.trans h;beta_reduce at hy;exact mg X hR (λ hR'=>ih hR') hs hcod d hy k' hk hm f
end sound
lemma NK.toR {m T k t:ℕ}{S:I ℕ}(h:NK Z0 m T k t S):NK R m T k t S :=
 ⟨λ d a b S1 k0 e hb hl=>h.1 d a b S1 k0 e (hb.rel λ d a b _=>yt d a b) (hl.rel λ d a b _=>yt d a b),
  λ a S1 k0 t0 e e' hu hl=>h.2 a S1 k0 t0 e e' hu (hl.rel λ d a b _=>yt d a b)⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma jf {R:ℕ->ℕ}(hR:RR R)(h8:∀ d a b,(R a=0∨R b=0)->Al R d a b){K:ℕ}{f:ℕ->ℕ->ℕ->ℕ->Y W->J}(hF:∀ (k t z:ℕ) (v:Y W) (S:I ℕ),f k t v.length z v=false->StOk P T l k t z v S->(∀ w∈v,w.r=R w.s) -> ∀ n≤ k,LiveGt R (l0 v) m T n t S->b4 m T n t (C m ({x|R x≠0}∪(S:Set ℕ)))->False){k t z y:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(h3:∀ w∈v,w.r=R w.s)(h6:2≤ v.length){n:ℕ}(hk:n≤ k)(hl:LiveGt R (l0 v) m T n t S)(h0:b4 m T n t (C m ({x|R x≠0}∪(S:Set ℕ))))(hy:y=0∨(y=1∧v.length+t=k∧NK Z0 m T n t S))(h2:mv (a8 l m g K) l m g k t z v.length (e7 (pos' t) l v) (g8 (pos' t) v) v y=false)(h1:∀ (k0:ℕ) (d:J) (a b:ℕ) (S1:I ℕ),n=k0+1->R a≠0->R b≠0->l0 v< op d a b -> Bi Z0 d a b S S1->Live Z0 m T k0 t S1 -> ∃ z' r,f (k - 1) t r.length z' r=false∧StOk P T l (k - 1) t z' r S1∧∀ w∈r,(w.s=op d a b∧w.r=0)∨w∈v):False:=by
 have h7:Min Z0 m T n t S:=⟨hl.toZ0,h0.mono (y5 G8)⟩
 rcases zd hR h8 hl h0 with hlR|⟨k0,d,a,b,S1,rfl,ha,hb',hlt,hb,hl1⟩
 · exact mg X hR (λ hR'=>pm X K hR') hs (λ w hw=>A8 (h3 w hw)) h6 h2 n hk ⟨hlR,h7.2⟩ (hy.imp id λ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 · obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;obtain⟨z',r,hf,q0,h4⟩:=h1 k0 d a b S1 rfl ha hb' hlt hb hl1.toZ0
   have h9:R (op d a b)=0:=by
    by_contra hne;refine h0 k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen λ x hx=>?_);have e:=hb.sub.2.2 hx;simp only[A6] at e
    rcases e with rfl|e
    · exact A9 (A9 hne)
    · exact A9 (A8 e)
   have h5:l0 r≤ op d a b:=qx λ w hw hr0=>by
    rcases h4 w hw with ⟨e1,_⟩|hwv
    · omega
    · have q4:w.s≤ l0 v:=md hwv hr0;omega
   refine hF _ _ _ _ _ hf q0 ?_ k0 (by simpa using hk) (hl1.mono h5) ?_
   · intro w hw
     rcases h4 w hw with ⟨e1,e2⟩|h
     · rw[e1,e2,h9]
     · exact h3 w h
   · intro q u hu' hq hqt hs';refine h0 (q+1) u hu' (by omega) (by omega) (.bi (d:=d) (a:=a) (b:=b) (A9 (A8 hb.sub.1)) (A9 (A8 hb.sub.2.1)) (hs'.widen ?_));rintro x ((hx|hx)|hx)
     · exact A8 (A9 (A9 hx))
     · have e:=hb.sub.2.2 hx;simp only[A6] at e
       rcases e with rfl|e
       · exact A9 rfl
       · exact A8 (A9 (A8 e))
     · exact A8 (A8 hx)
lemma or_false' {a b:J}(h:(@Bool.rec (λ_=>J) b true a:J)=false):a=false∧b=false:=by
 clear X
 cases a<;>simp_all
theorem ly {R:ℕ->ℕ}(hR:RR R)(h4:∀ d a b,(R a=0∨R b=0)->Al R d a b){K:ℕ}:∀ (fuel k t z:ℕ) (v:Y W) (S:I ℕ), a6 l m g K fuel k t v.length z v=false->StOk P T l k t z v S->(∀ w∈v,w.r=R w.s) -> ∀ k'≤ k,LiveGt R (l0 v) m T k' t S->b4 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))->False:=by
 intro fuel
 induction fuel with
 | zero =>intro k t z v S h hs _ k' hk hl hmW;change g4 (pos t) l (k+1 - t) v.length v=false at h;have f:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (y5 G8)⟩;rw[ad,f7 X hs f hk] at h;exact Bool.noConfusion h
 | succ fuel ih =>
  intro k t z v S h hs hcod k' hk hl hmW
  change(@Bool.rec (λ_=>J) (ku t l (k+1 - t) v.length v (λ o tw2 y=>@Bool.rec (λ_=>J) (mv (a8 l m g K) l m g k t z v.length o tw2 v y) true
    (jc (l0 v) (a6 l m g K fuel (k - 1) t) (pos t) m g (k - t - y) v.length o tw2 z v pz))) (g4 (pos t) l (k+1 - t) v.length v) (Nat.ble v.length 1):J)=false at h
  rw[bR,ad] at h
  cases h0:Nat.ble v.length 1 with
  | true =>have f:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (y5 G8)⟩;rw[h0,B3,f7 X hs f hk] at h;exact Bool.noConfusion h
  | false =>
   rw[h0,cond_false] at h
   have h1:2≤ v.length:=by by_contra hc;rw[C5 (by omega)] at h0;simp at h0
   have f:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (y5 G8)⟩;obtain⟨y,h3,h2⟩:=n7 X hs f hk;have hy:=(h3 _).symm.trans h;beta_reduce at hy;obtain⟨h7,h8⟩:=or_false' X hy;refine jf X hR h4 ih hs hcod h1 hk hl hmW h2 h8 λ k0 d a b S1 hk' ha hb' hlt hb hl1=>?_;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;have n:=hs.rep.card
   exact xz X hs f (by omega) rfl rfl (NK.sizeB n f hk hb hl1 h2) hb hl1 hlt (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs;have h5:wa.r≠0:=by rw[hcod wa hwa,hax];exact ha
    have h6:wc.r≠0:=by rw[hcod wc hwc,hcy];exact hb'
    exact vz hp (jy (D0 hwa) (dq h5)) (jy (D0 hwc) (dq h6)) (λ e=>hb.1 (by rw[<-hax,<-hcy];exact congrArg V_meta_127690__k14.X.s e))) h7
end sound
def rawP : List ℕ:=[0x7ffe0007ffefff8000001ffe00000003ffdffc0000003ff8000ffe0003ff0007ffdffdffeffdffdffbff7fdfa8a8a7002ab6459195acbaefd2a952f52fa65594cfab3eff17bea55f0a5efa97f7a29e9e07827a7a782780bc000000000000000136e8aa14eea9bc46813459b14d009a0b4e34e14c0a60fd42a03f50a80ff0881b705d07f03f05d03c0fc1f07e0003fc00ffc00007fefffbff00007fdffe00001ffefffbfc1ff807fc007fe01ffe000000000000000000000aaaaaaaaaaaaaaaa,0x7ffe0003ffc000000fffe0003ffc001fff0000000000ffefff8000007ffc001ffe001ffc003ff00098e003b2a800571415e8a105acb840bd0823d4147af02845b3010006d33576bd222043610ae9023e823b709080000000000000001a242c09ebf2508f5f2a04d03ebe9508feb1287eb814489853237ebfdc460309fbb48877e9147ed088ef8427ef803fdfe001fc007fe0003ff7e007fc000ff001ffe0003fdc00007fdff7fefc00000f803fe000fe00ffe000cccccccccccccccc,0x7ffe0007ffefff8000001ffe00000003ffdffc00000000000000000000000007ffdffc000001ffdff800001fa8a8a0002a064591902c80ef52a9528524265594c22b08cd171a8408001c721787209a9a04004272700200100000000000000001cb7b151b37b65e9924ca6e5a7242650db35b32b115880e49cc02714e80b95d1ddd6fd2240286fe5fc050147efbf80000001fdff0000003ff7eff000000ff7fc0000003fddffbf000007fefdffefefbf800000fefe000000f0f0f0f0f0f0f0f0,0x7ffefff00000000000001ffefffefff80000000000003ffbffe0000000000007ffdffdffeffc000000000012b2cecd4d33d00600003020b39cbe5ce7cf080601040c10ae55dcf58e5c40400444083cfcd73b7040410412200000000000000001f3f3e7dc243810e047007f9bfcf3f9c9c01c04c20610dfaff723827108c0621fee7ee7bf3be4881104a0887efbfbfdfeffc00000000003ff7eff7fdffe000000000003fddffbf7fdff0000000000fbfbfeffe0000000000ff00ff00ff00ff00,0x7ffefff7ffefffbffdffc000000000000000000000003ffbffeffefffbff7ff000000000000000000000001c3cf2f671bce797e5e73f3cc00030000608301806083020f066e0f9f06f9b83e7783f002018238080823823c00000000000000001fc7bf99fc7bf9efe67f270138083800e026027001800efcff83bf3fe0ef9fc11f00f04382300f01e08c1107efbfbfdfeffdfdff7fefff8000000000000000000000003fddffbf7fdff7fefdffefe0000000000000000000ffff0000ffff0000,0x7ffefff7ffefffbffdffdffefffefffbffdffdfff7ff8000000000000000000000000000000000000000001f3efcf87e3f07e7f9f83fc0fc1f3f9f07f03f9fe7f03fc0c00700c000701c0307803020c0e03c030303c03c000000000000000001ff83fe1ff83fe0ff87fc7fe3ff03fe0ffc7fc7fc1fe0f00e003c03800f01801e007007c03c0700600f01e07efbfbfdfeffdfdff7fefffbff7eff7fdffeff7fdffefff800000000000000000000000000000000000000000ffffffff00000000]
def xw (e:ℕ × ℕ):ℕ:=rawP.getD e.1 0|||rawP.getD e.2 0
def x4 (E:List (ℕ × ℕ)):List ℕ:=rawP++E.map xw
def six : List (ℕ × ℕ):=[]
def zu : List ℕ:=x4 six
def FPM : ℕ:=2 ^ 64 - 1
def am0 : ℕ:=2 ^ NN - 1
def TG : ℕ:=0x1fffbffdfffbffefff7ff7ffbfffbffefff7ff7ffdffeffefffbffbffeffdffdfff7ff7ffbff7ff7feffdff7efbfbfdfeffdfdff7fefffbff7eff7fdffeff7fdffefffbfddffbf7fdff7fefdffefefbfbfeffefefeffefffde5ada5afcf05555
def KL : List ℕ:=[0x1fff8aa1fffbffe4681347ff94d009a0fff7ff14c0a60ffe2a03ff8a80ffc881fff7ff7ffbff7ff7feffdff7ea2a3fc00ffd91647fefffbff4aa57fdffe99565ffefffbfc5ffa97fc297fea5ffe8a7a781e09e9e9e09e02faaaaaaaaaaaaaaaa,0x1a242c09fffa508fff2a04d03fff9508fff1287ffc1448985323ffbffe460309fff4887ff9147ff088ffc427ef803fdfe001fc507fe2843ff7e107fc208ff051ffe0a13fdc04007fdff7fefc88810f843fe408fe08ffe242cccccccccccccccc,0x1fffb151fffbffe9924ca7ffa7242650fff7ff2b115880e49cc02714e80b95d1fff7ff2240287ff7fe050147efbfa8000a81fdff640b203ff7eff4a1490ff7fd308ac23fddffbf020007fefdffefefbf810010fefe008004f0f0f0f0f0f0f0f0,0x1fffbffdc243810e047007ffbfffbffe9c01c04c20610ffefffa3827108c0621fff7ff7ffbff4881104a0887efbfbfdfeffc0180000c083ff7eff7fdffe201804103043fddffbf7fdff0100111020fbfbfeffe1010410488ff00ff00ff00ff00,0x1fffbffdfffbffefff7ff70138083800e026027001800ffefffbffbffeffdffd1f00f04382300f01e08c1107efbfbfdfeffdfdff7fefffb0000c0001820c0601820c083fddffbf7fdff7fefdffefe0080608e020208e08f0ffff0000ffff0000,0x1fffbffdfffbffefff7ff7ffbfffbffefff7ff7ffdffef00e003c03800f01801e007007c03c0700600f01e07efbfbfdfeffdfdff7fefffbff7eff7fdffeff7fdffefffb001c030001c0700c1e00c0830380f00c0c0f00f00ffffffff00000000,0x2c917ffeb115643ffffffa64ffffffff4b1cb1fffffff02bfffc0affff00fffe48fa2f80fc0fa2fc3f03e0f81fffd63ff553ffff9a94d1440ffffb42b41ffffecc1530403e107fa83ff841fe021fffffffffffffffffffff5555555555555555,0x3ffffffe140ffff0a0ffffffc1417fff014fff8147fffffffffc814023fffffe044fff8817ff812fff107ffd9c7ff1355ffea3ffa85fffe94d1ffd0bfff0affe143fffe933ffffe4b32a250bfffff27fd45fff05ff123fff3333333333333333,0x23487ffe4c849a1ffffff91a7fffffff24ca4cfffffffffffffffffffffffffe222902ffffff901a03fffff815d5fffffffe6e9bffffffc42b55affffff66a9bffffffccba395efffff8e37a1e37d9597fffff6363ffffff0f0f0f0f0f0f0f0f,0x20c0c183fffffffffffff8064030c063fffffffffffff205008ffffffffffffe011811840c41fffffffffffb534c4cacb30bffffffffffd318d068c60c3fffffffffffd46a88c29c68effffffffff0c0ca3123ffffffffff00ff00ff00ff00ff,0x20384066038406101980dffffffffffffffffffffffff103007c40c01f10603ffffffffffffffffffffffff8f0c3426390c61a06863030ffffffffffffffffffffffffc3e647c183e4191f0621f03fffffffffffffffffff0000ffff0000ffff,0x2007c01e007c01f007803801c00fc01f003803803e01fffffffffffffffffffffffffffffffffffffffffff83040c1e0703e060181f00fc0f830183e03f0180603f00fffffffffffffffffffffffffffffffffffffffffff00000000ffffffff]
def ba6 : List ℕ->ℕ->ℕ:=@List.rec _ (λ_=>ℕ->ℕ) (λ_=>0) (λ k _ ih Z=>Nat.lor (@Bool.rec (λ_=>ℕ) 0 k (Nat.beq (Nat.land Z 1) 1)) (ih (Nat.shiftRight Z 1)))
def kz (Z:Nat):Nat:=ba6 KL Z
def lz (Z:ℕ):ℕ:=Nat.land AA (Nat.xor (kz Z) am0)
def fz (Z:ℕ):ℕ:=Nat.land FPM (Nat.xor (kz Z) am0)
def mz (Z:ℕ):ℕ:=Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z:ℕ):ℕ:=Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma al9 : AA&&&TG=AA:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma am3 : TG< 2 ^ NN:=by decide +kernel
lemma dy (Z i:ℕ)(h:(lz Z).testBit i=true):Lg NN (mz Z) (tz Z) i∧AA.testBit i=true:=by
 have hA:AA.testBit i=true:=by simp only[lz,nl,A7,B2] at h;exact h.1
 have hT:TG.testBit i=true:=by have:=congrArg (λ x=>x.testBit i) al9;simp[hA] at this;exact this
 have m1:(mz Z).testBit i=true:=by simp[mz,no,h]
 have m2:(mz Z).testBit (NN+i)=true:=by simp only[mz,no,D5,Nat.shiftLeft_eq,F1];right;change(lz Z <<< NN).testBit (NN+i)=true;rw[Nat.testBit_shiftLeft];simp[h]
 refine⟨⟨m1,m2,?_,?_⟩,hA⟩
 · simp only[tz,nl,A7,hT,m1];rfl
 · simp only[tz,nl,A7];rw[K5 (lt_of_lt_of_le am3 (Nat.pow_le_pow_right (by omega) (by omega)))];rfl
def fg (w o:ℕ)(s:ℕ × ℕ):Bool := Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) 0||Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yh : zu.all (λ w=>mu.all (fg w 0)&&mw.all (fg w NN))=true:=by decide +kernel
lemma gx {w o:ℕ}{s:ℕ × ℕ}(h:fg w o s=true){i j:ℕ}(e:s.1< i)(f:i< s.2)(k:s.1< j)(n:j< s.2) : w.testBit (o+i)=w.testBit (o+j):=by
 have d:∀ i,s.1< i->i< s.2->w.testBit (o+i)=((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1):=by intro i e f;rw[J3,D6,show o+s.1+1+(i - s.1 - 1)=o+i by omega];simp[show i - s.1 - 1< s.2 - s.1 - 1 by omega]
 rw[d i e f,d j k n];simp only[fg,F1,H2] at h
 rcases h with h|h<;>rw[h]
 · simp
 · rw[Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one];simp[show i - s.1 - 1< s.2 - s.1 - 1 by omega,show j - s.1 - 1< s.2 - s.1 - 1 by omega]
lemma jk {w:ℕ}(d:w∈zu)(Z:ℕ):fk (lz Z) (w&&&mz Z):=by
 have h:=E7.1 yh w d;simp only[B2,E7] at h;refine⟨λ i j hij h1 h2=>?_,λ i j hij h1 h2=>?_⟩<;>obtain⟨s,hs,a1,a2,a3,a4⟩:=hij
 · have:=gx (h.1 s hs) a1 a2 a3 a4;simp only[Nat.zero_add] at this;rw[A7,A7,this,(dy Z i h1).1.1,(dy Z j h2).1.1]
 · have:=gx (h.2 s hs) a1 a2 a3 a4;rw[A7,A7,this,(dy Z i h1).1.2.1,(dy Z j h2).1.2.1]
noncomputable section
def pL (L:List ℕ):ℕ:=@List.rec _ (λ_=>ℕ) 0 (λ d _ ih=>Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma ra (d:ℕ)(L:Y ℕ):pL (d :: L)=2 ^ 5*pL L+d:=by change(pL L <<< 5)+d=_;rw[Nat.shiftLeft_eq];ring
lemma yg (L:Y ℕ):pL L=pk L.length (λ j=>L.getD j 0):=by
 induction L with
 | nil=>simp[pL,pk]
 | cons d L ih =>rw[ra,ih,pk,pk,G9,Finset.sum_range_succ',Finset.mul_sum];simp only[Nat.mul_zero,pow_zero,mul_one,List.getD_cons_zero,List.getD_cons_succ];congr 1;refine Finset.sum_congr rfl λ j _=>?_;rw[show 5*(j+1)=5*j+5 by ring,pow_add];ring
lemma yf {L:Y ℕ}(h:∀ d∈L,d≤ 1):∀ i,(pL L).testBit i=true ↔ (i % 5=0∧i / 5< L.length∧L.getD (i / 5) 0=1):=by
 induction L with
 | nil=>intro i;simp[pL]
 | cons d L ih =>
  intro i;have hd:=h d (by simp);have ih:=ih λ x hx=>h x (by simp[hx]);rw[ra,H8 _ (by omega)]
  split_ifs with hi
  · have:i / 5=0:=by omega
    rw[this]
    rcases H4 i with rfl|hp
    · interval_cases d<;>simp
    · constructor
      · intro hb;have:d.testBit i=false:=K5 (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)));rw[this] at hb;simp at hb
      · intro hb;omega
  · rw[ih,show i / 5=(i - 5) / 5+1 by omega];simp only[G9,List.getD_cons_succ];constructor
    · rintro ⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
    · rintro ⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
lemma rb {L:Y ℕ}(h:∀ d∈L,d≤ 1):gg L.length (pL L):=λ i hi=>by
 have:=(yf h i).1 hi;exact⟨this.1,this.2.1⟩
def dr (b:Bool):ℕ:=bif b then 1 else 0
def yq (l:ℕ)(P:List ℕ)(s:ℕ):W:=xu l s (pL (P.map λ n=>dr (Nat.beq (Nat.land s n) 0))) (pL (P.map λ n=>dr (Nat.beq (Nat.land s n) n))) (Nat.lor (pL (P.map λ n=>dr (Nat.beq (Nat.land s n) 0))) (pL (P.map λ n=>dr (Nat.beq (Nat.land s n) n)))) 3
lemma me (l:ℕ)(P:Y ℕ)(s:ℕ):SpOk l (yq l P s):=vw l _ _ _ _ _
lemma xv (l:ℕ)(P:Y ℕ)(s:ℕ):WOk P (yq l P s):=by
 have e:∀ f:ℕ->J,∀ d∈P.map (λ n=>dr (f n)),d≤ 1:=by intro f d hd;simp only[D9] at hd;obtain⟨n,_,rfl⟩:=hd;cases f n<;>simp[dr]
 have bt:∀ f:ℕ->J,∀ j< P.length,(pL (P.map λ n=>dr (f n))).testBit (5*j)=true->f (P.getD j 0)=true:=by
  intro f j hj h;have h:=((yf (e f) _).1 h).2.2;rw[show 5*j / 5=j by omega,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj] at h;rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];simp at h⊢
  cases hf:f P[j]<;>simp[dr,hf] at h⊢
 refine⟨?_,?_,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
 · have:=rb (e λ n=>Nat.beq (Nat.land s n) 0);rwa[G4] at this
 · have:=rb (e λ n=>Nat.beq (Nat.land s n) n);rwa[G4] at this
 · exact A5 (bt (λ n=>Nat.beq (Nat.land s n) 0) j hj h)
 · exact A5 (bt (λ n=>Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def ee (o:W)(v:List W):List W:=@List.rec _ (λ_=>List W) [o] (λ w t ih=>@Bool.rec (λ_=>List W) (w :: ih) (@Bool.rec (λ_=>List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def jp (l:ℕ)(P:List ℕ)(m:ℕ)(L:List ℕ):List W:=@List.rec _ (λ_=>List W) [] (λ w _ ih=>@Bool.rec (λ_=>List W) (@Bool.rec (λ_=>List W) (ee (yq l P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v:List W):(List W->Bool)->Bool:=@List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w _ ih h=>st w.s λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>ih λ r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN,w.sp1⟩ :: r)) v
def cc (d:Bool)(l:ℕ)(v:List W):ℕ->(List W->Bool)->Bool:=@List.rec _ (λ_=>ℕ->(List W->Bool)->Bool) (λ c h=>@Bool.rec (λ_=>Bool) false (h []) (Nat.beq c l)) (λ w t ih c h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true (st (Nat.lor c (sp d l w.s)) λ c=>ih c λ r=>h (w :: r))) v
def kr (v:List W):ℕ:=@List.rec _ (λ_=>ℕ) 0 (λ w _ ih=>Nat.add w.c ih) v
def MM : ℕ:=33
def hb (H x:ℕ):Bool:=Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def ay (H:ℕ)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a r ih=>@Bool.rec (λ_=>Bool) ih true (x6 (λ x=>@Bool.rec (λ_=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def wg (l m g K H ph k t n z:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) (ku t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (mv (a8 l m g K) l m g k t z n o tw2 v y) (Nat.beq ph 1)) true (ab (a6 l m g K K (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v (λ h xs=>ay H h (fs xs))))) true (Nat.ble n 1)
def vr (p:ℕ)(v:List W):Bool:=@Bool.rec (λ_=>Bool) (@List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def qg (l m g B K t p H ph:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) false ((λ n=>@Bool.rec (λ_=>Bool) false (d7 (λ n z r=>wg l m g K H ph K t n z r) g n (λ h=>h v) (Nat.sub B (kr v))) (Nat.ble n (Nat.sub (Nat.succ K) t))) (zn v)) (vr p v)
end
lemma ns (v:Y W):∀ h,frc v h=h v:=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>intro h;change st w.s (λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>frc v λ r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN,w.sp1⟩ :: r))=_;simp only[ae];rw[ih]
lemma be {d:J}{l:ℕ}{v:Y W}:∀ {c:ℕ} {h:Y W->J},(∀ i,c.testBit i=true->l.testBit i=true)->cc d l v c h=false -> ∀ r,r.Sublist v->(∀ i,l.testBit i=true->c.testBit i=true∨(cov d l r).testBit i=true)->h r=false:=by
 induction v with
 | nil =>
  intro c h hcl hh r hr hcov;have n:=List.sublist_nil.1 hr;subst n
  have j:Nat.beq c l=true:=by
   rw[H2];apply B1;intro i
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
  change(@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (cc d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
   (st (Nat.lor c (sp d l w.s)) λ c=>cc d l v c λ r=>h (w :: r)):J)=false at hh
  rw[bR,bR,ae] at hh
  cases h1:cc d l v (Nat.lor c (sp d l w.s)) (λ r=>h (w :: r)) with
  | true=>rw[h1] at hh;simp at hh
  | false =>
   rw[h1,B4] at hh
   have f:∀ i,(cov d l v).testBit i=true->l.testBit i=true:=by intro i hi;obtain⟨w',_,hw'⟩:=(j9 _ _ _ _).1 hi;rw[c8,B2] at hw';exact hw'.1
   cases hr with
   | cons _ hr =>
    have:Nat.beq (Nat.lor c (cov d l v)) l=true:=by
     rw[H2];apply B1;intro i;rw[no,D5]
     cases e:l.testBit i with
     | false =>
      by_contra hc;rw[E1,F1] at hc
      rcases hc with h|h
      · rw[hcl i h] at e;simp at e
      · rw[f i h] at e;simp at e
     | true =>
      rcases hcov i e with h|h
      · rw[h];rfl
      · obtain⟨w',hw',h2⟩:=(j9 _ _ _ _).1 h;rw[(j9 d l i v).2 ⟨w',hr.subset hw',h2⟩];simp
    rw[this,B3] at hh;exact ih hcl hh r hr hcov
   | cons_cons _ hr =>
    rename_i r'
    refine ih (c:=Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
    · intro i hi;rw[no,D5,F1] at hi
      rcases hi with h|h
      · exact hcl i h
      · rw[c8,B2] at h;exact h.1
    · intro i hi;rw[no,D5,F1]
      rcases hcov i hi with h|h
      · exact A9 (A9 h)
      · change(Nat.lor (sp d l w.s) (cov d l r')).testBit i=true at h;rw[no,D5,F1] at h
        rcases h with h|h
        · exact A9 (A8 h)
        · exact A8 h
lemma ty (o w:W)(t:Y W):ee o (w :: t)=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: ee o t:=by
 change @Bool.rec (λ_=>Y W) (w :: ee o t) (@Bool.rec (λ_=>Y W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)=_
 cases Nat.ble w.s o.s<;>cases Nat.beq o.s w.s<;>rfl
def Srt (v:List W):Prop:=v.Pairwise (λ a b=>b.s< a.s)
lemma uc {o:W}{v:Y W}(f:Srt v):Srt (ee o v)∧(∀ w∈ee o v,w=o∨w∈v) ∧ (∃ w∈ee o v,w.s=o.s)∧∀ w∈v,w∈ee o v:=by
 induction v with
 | nil=>exact⟨List.pairwise_singleton _ _,by simp[ee],⟨o,by simp[ee],rfl⟩,by simp⟩
 | cons x t ih =>
  have hp:=C4.1 f;obtain⟨i1,i2,i3,i4⟩:=ih hp.2;rw[ty]
  cases h1:Nat.ble x.s o.s with
  | true =>
   have j:=E5 h1
   cases h2:Nat.beq o.s x.s with
   | true=>exact⟨f,λ w hw=>A8 hw,⟨x,by simp,(A5 h2).symm⟩,λ w hw=>hw⟩
   | false =>
    have k:o.s≠x.s:=λ e=>by rw[e,F7] at h2;simp at h2
    refine⟨C4.2 ⟨λ w hw=>?_,f⟩,λ w hw=>by simpa using hw,⟨o,by simp,rfl⟩,λ w hw=>by simp at hw⊢;grind⟩
    simp only[A3] at hw
    rcases hw with rfl|hw
    · omega
    · have:=hp.1 w hw;omega
  | false =>
   have d:o.s< x.s:=by by_contra hc;rw[C5 (by omega)] at h1;simp at h1
   refine⟨C4.2 ⟨λ w hw=>?_,i1⟩,λ w hw=>?_,?_,λ w hw=>?_⟩
   · rcases i2 w hw with rfl|h
     · exact d
     · exact hp.1 w h
   · simp only[B4,A3] at hw⊢
     rcases hw with rfl|hw
     · simp
     · rcases i2 w hw with h|h<;>simp[h]
   · obtain⟨w,hw,e⟩:=i3;exact⟨w,by simp[hw],e⟩
   · simp only[B4,A3] at hw⊢
     rcases hw with rfl|hw
     · simp
     · exact A8 (i4 w hw)
lemma kv (l:ℕ)(P:Y ℕ)(m:ℕ)(L:Y ℕ):Srt (jp l P m L)∧(∀ w∈jp l P m L,∃ x∈L,w=yq l P (x&&&m)) ∧ ∀ x∈L,x&&&m≠0->x&&&m≠m->∃ w∈jp l P m L,w.s=x&&&m:=by
 induction L with
 | nil=>exact⟨List.Pairwise.nil,by simp[jp],by simp⟩
 | cons y L ih =>
  obtain⟨i1,i2,i3⟩:=ih
  have e:jp l P m (y :: L)=bif Nat.beq (Nat.land y m) 0 then jp l P m L else bif Nat.beq (Nat.land y m) m then jp l P m L else ee (yq l P (Nat.land y m)) (jp l P m L):=by
   change @Bool.rec (λ_=>Y W) (@Bool.rec (λ_=>Y W) (ee (yq l P (Nat.land y m)) (jp l P m L)) (jp l P m L) (Nat.beq (Nat.land y m) m)) (jp l P m L) (Nat.beq (Nat.land y m) 0)=_
   cases Nat.beq (Nat.land y m) 0<;>cases Nat.beq (Nat.land y m) m<;>rfl
  have d:∀ w∈jp l P m L,∃ x∈y :: L,w=yq l P (x&&&m):=λ w hw=>by
   obtain⟨x,hx,e⟩:=i2 w hw;exact⟨x,by simp[hx],e⟩
  rw[e]
  cases h1:Nat.beq (Nat.land y m) 0 with
  | true =>
   refine⟨i1,d,λ x hx h2 h3=>?_⟩;simp only[A3] at hx
   rcases hx with rfl|hx
   · exact absurd (A5 h1) h2
   · exact i3 x hx h2 h3
  | false =>
   cases f:Nat.beq (Nat.land y m) m with
   | true =>
    refine⟨i1,d,λ x hx h2 h3=>?_⟩;simp only[A3] at hx
    rcases hx with rfl|hx
    · exact absurd (A5 f) h3
    · exact i3 x hx h2 h3
   | false =>
    obtain⟨j1,j2,j3,j4⟩:=uc (o:=yq l P (Nat.land y m)) i1;refine⟨j1,λ w hw=>?_,λ x hx h2 h3=>?_⟩
    · rcases j2 w hw with rfl|h
      · exact⟨y,by simp,rfl⟩
      · exact d w h
    · simp only[A3] at hx
      rcases hx with rfl|hx
      · exact j3
      · obtain⟨w,hw,e⟩:=i3 x hx h2 h3;exact⟨w,j4 w hw,e⟩
lemma kh {H:ℕ}{h:X->X->J}{e:Y X}(d:ay H h e=false) : e.Pairwise (λ a b=>hb H (a.s+b.s)=true->h a b=false):=by
 induction e with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (ay H h r) true
   (x6 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r):J)=false at d
  rw[bR] at d;rw[C4];constructor
  · intro b hbm hi
    have h1:x6 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r=false:=by
     revert d
     cases x6 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r<;>simp
    have h2:=l5 h1 b hbm;beta_reduce at h2;rw[bR] at h2;have h3:hb H (Nat.add a.s b.s)=true:=hi;rwa[h3,B3] at h2
  · apply ih;revert d;cases ay H h r<;>simp
def mFull (M:List (ℕ × ℕ)):Bool:=(List.range MM).all (λ r=>M.any (λ p=>hb p.1 r))&&M.any (λ p=>Nat.beq p.2 1)
lemma ak5 (H x:ℕ):hb H x=hb H (x % MM):=by unfold hb;change Nat.beq ((H >>> (x % MM))&&&1) 1=Nat.beq ((H >>> (x % MM % MM))&&&1) 1;rw[Nat.mod_mod]
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma ia (hR:RR R)(h4:∀ d a b,(R a=0∨R b=0)->Al R d a b){K k t z:ℕ}{v:Y W}{S:I ℕ}{M:Y (ℕ × ℕ)}(hM:mFull M=true)(h:∀ p∈M,wg l m g K p.1 p.2 k t v.length z v=false)(hs:StOk P T l k t z v S)(h1:∀ w∈v,w.r=R w.s)(h3:l0 v=0){k':ℕ}(hk:k'≤ k)(hl:Live Z0 m T k' t S)(h6:b4 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))):False:=by
 simp only[mFull,B2,E7,K6,K3] at hM;obtain⟨q2,p0,h7,q5⟩:=hM
 have un:∀ p∈M,2≤ v.length∧ku t l (k+1 - t) v.length v (λ o tw2 y =>
   @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (mv (a8 l m g K) l m g k t z v.length o tw2 v y) (Nat.beq p.2 1)) true
   (ab (a6 l m g K K (k - 1) t) (pos' t) m g (k - t - y) v.length o tw2 z v (λ h xs=>ay p.1 h (fs xs))))=false:=by
  intro p hp;have h:=h p hp
  change(@Bool.rec (λ_=>J) (ku t l (k+1 - t) v.length v (λ o tw2 y =>
   @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (mv (a8 l m g K) l m g k t z v.length o tw2 v y) (Nat.beq p.2 1)) true
   (ab (a6 l m g K K (k - 1) t) (pos t) m g (k - t - y) v.length o tw2 z v (λ h xs=>ay p.1 h (fs xs))))) true (Nat.ble v.length 1):J)=false at h
  rw[bR,ad] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw[h0] at h;simp at h
  | false =>rw[h0,cond_false] at h;refine⟨?_,h⟩;by_contra hc;rw[C5 (by omega)] at h0;simp at h0
 have n:Min Z0 m T k' t S:=⟨hl,h6.mono (y5 G8)⟩;obtain⟨y,q1,h9⟩:=n7 X hs n hk;have q0:=λ p hp=>(q1 _).symm.trans (un p hp).2;have h5:LiveGt R (l0 v) m T k' t S:=by rw[h3];exact hl.toGt0 n.2
 refine jf X hR h4 (K:=K) (f:=a6 l m g K K) (ly X hR h4 (K:=K) K) hs h1 (un p0 h7).1 hk h5 h6 h9 ?_ ?_
 · have:=(or_false' X (q0 p0 h7)).2;rw[bR,q5,cond_true] at this;exact this
 · intro k0 d a b S1 hk' ha hb' _ hbi hl1;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;have h2:=hs.rep.card;obtain⟨p,q6,h8⟩:=q2 ((a+b) % MM) (Nat.mod_lt _ (by decide));rw[<-ak5] at h8
   exact fb X hs n (by omega) rfl rfl (NK.sizeB h2 n hk hbi hl1 h9) hbi hl1 (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs;have q3:wa.r≠0:=by rw[h1 wa hwa,hax];exact ha
    have q4:wc.r≠0:=by rw[h1 wc hwc,hcy];exact hb'
    have q7:=kh hp
    have:Std.Symm (λ u w:V_meta_127690__k14.X=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)) :=
     ⟨λ u w h e=>(h (by rw[Nat.add_comm];exact e)).symm⟩
    exact(q7.imp (S:=λ u w=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)) λ h e=>A9 (h e)).forall
     (jy (D0 hwa) (dq q3)) (jy (D0 hwc) (dq q4))
     (λ e=>hbi.1 (by rw[<-hax,<-hcy];exact congrArg V_meta_127690__k14.X.s e)) (by change hb p.1 (wa.s+wc.s)=true;rw[hax,hcy];exact h8)) (or_false' X (q0 p q6)).1
end sound
def WZ (E:List (ℕ × ℕ))(Z:ℕ):Set ℕ:={x|∃ w∈x4 E,x=w&&&mz Z}
def Imp (E:List (ℕ × ℕ))(Z L:ℕ):Prop:=∀ q< L,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def ImpB (E:List (ℕ × ℕ))(u Z L:ℕ):Prop:=∀ q< L,¬ SolB (mz Z) (tz Z) q u (C (mz Z) (WZ E Z))
lemma Imp.toB {E:Y (ℕ × ℕ)}{Z L u:ℕ}(h:Imp E Z L):ImpB E u Z L:=λ q hq hs=>h q hq (SolB.sol hs)
lemma ImpB.mono {E:Y (ℕ × ℕ)}{Z L u t:ℕ}(h:ImpB E u Z L)(d:t≤ u):ImpB E t Z L :=
 λ q hq hs=>h q hq (hs.mono le_rfl d J4)
def PZ (Q:List (ℕ × ℕ)):List ℕ:=Q.map (λ e=>mz e.1)
def pOk (Z:ℕ)(Q:List (ℕ × ℕ)):Bool:=!Nat.beq (tz Z) 0&&!Nat.beq (tz Z) (mz Z)&&Q.all (λ e=>Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) && !Nat.beq (tz e.1) 0&&!Nat.beq (tz e.1) (mz e.1))
def yr (E:List (ℕ × ℕ))(Z:ℕ):ℕ:=(E.map λ e=>Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool := (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => frc (jp l P m (x4 E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => cc (pos t) l v 0 (λ r=>qg l m g B K t p H ph r))) (yr E Z)) (pL (Q.map λ e=>16+(K - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma ag {Z Z':ℕ}(h:mz Z'&&&mz Z=mz Z'):tz Z&&&mz Z'=tz Z':=by simp only[tz,nl,F2];rw[F8 (mz Z),h]
lemma af4 {E:Y (ℕ × ℕ)}{Z Z':ℕ}(h:mz Z'&&&mz Z=mz Z'){S:I ℕ}(d:(S:Set ℕ)⊆WZ E Z):Im (mz Z') S⊆WZ E Z':=by rintro x ⟨y,hy,rfl⟩;obtain⟨w,hw,rfl⟩:=d hy;exact⟨w,hw,by simp only[F2];rw[F8 (mz Z),h]⟩
lemma tv {P:Y ℕ}{v:Y W}(d:∀ w∈v,WOk P w):kr v=pk P.length (cnt v):=by
 induction v with
 | nil=>simp[kr,pk,cnt]
 | cons w v ih =>change w.c+kr v=_;rw[ih λ x hx=>d x (by simp[hx]),du (d w (by simp)),qf];exact j6 λ j _=>by rw[i9]
lemma an4 (Q:Y (ℕ × ℕ))(K:ℕ):pL (Q.map λ e=>16+(K - e.2))=pk (PZ Q).length (λ j=>16+(K - (Q.getD j (0,K)).2)):=by rw[yg,PZ,G4,G4];refine j6 λ j hj=>?_;simp only[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
open Classical in
noncomputable def RZ (E:List (ℕ × ℕ))(Z:ℕ):ℕ->ℕ:=λ s=>if s∈WZ E Z then 3 else 0
lemma wp (E:Y (ℕ × ℕ))(Z:ℕ):{x|RZ E Z x≠0}=WZ E Z:=by ext x;simp only[RZ,Set.mem_setOf_eq];split_ifs with h<;>simp[h]
lemma am1 (E:Y (ℕ × ℕ))(Z:ℕ):RR (RZ E Z):=by
 intro d a b ha hb h
 have h3:∀ x,RZ E Z x≠0->RZ E Z x=3:=by
  intro x hx;unfold RZ at hx⊢;split_ifs at hx⊢ with h
  · rfl
  · simp at hx
 unfold Al at h;rw[h3 a ha,h3 b hb] at h
 cases d<;>simp at h
lemma af5 (E:Y (ℕ × ℕ))(Z:ℕ):∀ d a b,(RZ E Z a=0∨RZ E Z b=0)->Al (RZ E Z) d a b:=by
 intro d a b h;unfold Al
 rcases h with h|h<;>rw[h]<;>simp
lemma qu {p:ℕ}{v:Y W}(h:p=0∨∃ w∈v,w.s=p):vr p v=true:=by
 unfold vr;rw[bR]
 rcases h with rfl|⟨w,hw,rfl⟩
 · rfl
 · have:(@List.rec _ (λ_=>J) false (λ w' _ ih=>@Bool.rec (λ_=>J) ih true (Nat.beq w'.s w.s)) v:J)=true:=by
    induction v with
    | nil=>simp at hw
    | cons x v ih =>
     change(@Bool.rec (λ_=>J) (@List.rec _ (λ_=>J) false (λ w' _ ih=>@Bool.rec (λ_=>J) ih true (Nat.beq w'.s w.s)) v:J) true (Nat.beq x.s w.s):J)=true;rw[bR];simp only[A3] at hw
     rcases hw with rfl|hw
     · rw[F7];rfl
     · rw[ih hw];cases Nat.beq x.s w.s<;>rfl
   rw[this];cases Nat.beq w.s 0<;>rfl
lemma mq {E:Y (ℕ × ℕ)}(f:∀ e∈E,e∈six){w:ℕ}(d:w∈x4 E):w∈zu:=by
 simp only[zu,x4,D4,D9] at d⊢
 rcases d with h|⟨e,he,rfl⟩
 · exact A9 h
 · exact A8 ⟨e,f e he,rfl⟩
theorem imp_of_live {E Q:Y (ℕ × ℕ)}{Z L k t:ℕ}{S:I ℕ}(hE:E=[]∨∃ e∈six,E=[e]∧Imp [] Z L)(hp:pOk Z Q=true)(hL:L≤ 15)(hI:∀ e∈Q,ImpB E t e.1 e.2)(hk:k< L)(hS:(S:Set ℕ)⊆C (mz Z) (WZ E Z))(hl:Live Z0 (mz Z) (tz Z) k t S)(b1:b4 (mz Z) (tz Z) k t (C (mz Z) (WZ E Z)))(hb:(∃ e∈Q,L≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk E Q Z (L - 1) t p.1 p.2=false):False:=by
 simp only[pOk,B2,F6,E7] at hp;obtain⟨⟨f0,f2⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,F7] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,F2,J1]
 have c0:∀ e∈E,e∈six:=by
  rcases hE with rfl|⟨e,he,rfl,_⟩
  · simp
  · intro e' he';simp only[A1] at he';rw[he'];exact he
 classical
 have b3:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ E Z):=by
  rintro x (hx|hx)
  · exact hS hx
  · exact A8 hx
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,b1.mono b3⟩
 have c2:∀ x∈S,x&&&mz Z=x:=by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩|h
  · rw[F2,J1]
  · simp at h;rcases h with rfl|rfl<;>simp
 obtain⟨h0,h1⟩:=hm.proper hT (nb f0) (nb f2) c2
 have h9:(S:Set ℕ)⊆WZ E Z:=by
  intro x hx
  rcases hS hx with h|h
  · exact h
  · simp at h;rcases h with rfl|rfl
    · exact absurd hx h0
    · exact absurd hx h1
 have h5:∀ e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:=by intro e he;obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨A5 a,nb b,nb c⟩
 have b0:∀ e∈Q,∀ q< e.2,¬ SolB (mz e.1) (tz Z&&&mz e.1) q t (C (mz e.1) (Im (mz e.1) S)):=by intro e he q hq hs;have h3:=(h5 e he).1;rw[ag h3] at hs;exact hI e he q hq (hs.mono le_rfl le_rfl (y5 (af4 h3 h9)))
 have u3:=hm.size.2
 rcases hb with ⟨e,he,a4⟩|hb
 · have h3:=h5 e he;obtain⟨q',u1,hs'⟩:=hm.const h3.1 (by rw[ag h3.1];exact h3.2.1) (by rw[ag h3.1];exact h3.2.2);exact b0 e he q' (by omega) hs'
 have g2:yr E Z=0∨yr E Z∈S:=by
  rcases hE with rfl|⟨e,he,rfl,hraw⟩
  · exact A9 rfl
  · by_contra hc;push Not at hc;refine hraw k (by omega) (hl.sol.mono le_rfl ?_);intro x hx;obtain⟨w,hw,rfl⟩:=h9 hx;simp only[x4,D4,B9,List.map_nil,A1] at hw
    rcases hw with hw|rfl
    · exact A9 ⟨w,by simp[x4,hw],rfl⟩
    · have hx:xw e&&&mz Z∈S:=by simpa using hx
      exact absurd (show yr [e] Z∈S from hx) hc.2
 obtain⟨M,c1,q4⟩:=hb;obtain⟨a1,a2,a3⟩:=kv (lz Z) (PZ Q) (mz Z) (x4 E);set v:=(jp (lz Z) (PZ Q) (mz Z) (x4 E)).filter (λ w=>decide (w.s∈S)) with hv;have d:v.Sublist (jp (lz Z) (PZ Q) (mz Z) (x4 E)):=E6
 have c4:(v.map W.s).Nodup:=by rw[List.Nodup,D7];exact(a1.sublist d).imp λ h=>Nat.ne_of_gt h
 have h4:y4 v S:=by
  refine⟨c4,J5 λ x=>?_⟩;rw[F4,D9];constructor
  · rintro ⟨w,hw,rfl⟩;rw[hv,C3] at hw;simpa using hw.2
  · intro hx;obtain⟨w,hw,rfl⟩:=h9 hx;obtain⟨w',hw',e⟩:=a3 w hw (λ e=>h0 (e ▸ hx)) (λ e=>h1 (e ▸ hx));exact⟨w',by rw[hv,C3];exact⟨hw',by simpa[e] using hx⟩,e⟩
 have h8:∀ w∈v,WOk (PZ Q) w:=by intro w hw;obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact xv _ _ _
 have q6:∀ w∈v,w.r=RZ E Z w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);have:x&&&mz Z∈WZ E Z:=⟨x,hx,rfl⟩;change 3=RZ E Z (x&&&mz Z);rw[RZ,if_pos this]
 have q0:∀ w∈v,fk (lz Z) w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);exact jk (mq c0 hx) Z
 have h7:(PZ Q).length=Q.length:=by simp[PZ]
 have h6:∀ j< (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1∧Q.getD j (0,L - 1)∈Q:=by intro j hj;rw[h7] at hj;simp[PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ_=>16)) (tz Z):=by
  refine⟨λ i hi=>dy Z i hi,λ j hj=>?_,?_⟩
  · obtain⟨e1,e2⟩:=h6 j hj;have h3:=h5 _ e2;rw[e1,ag h3.1];exact h3
  · rw[yg,G4,h7];refine j6 λ j hj=>?_;rw[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have q5:Cl (PZ Q) (tz Z) (L - 1) (λ j=>L - 1 - (Q.getD j (0,L - 1)).2) t S:=by intro j hj q hq;obtain⟨e1,e2⟩:=h6 j hj;have u1:q+(L - 1 - (Q.getD j (0,L - 1)).2)< L - 1:=hq;rw[e1];exact b0 _ e2 q (by omega)
 have a4:=am X h4 h8 q5 hm (by omega)
 have b2:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - e.2)) - kr v) v S:=by
  have q2:∀ w∈v,SpOk (lz Z) w:=λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact me _ _ _
  refine⟨h4,h8,q0,q2,_,λ j _=>by omega,q5,?_⟩
  rw[tv h8,an4,x3];intro j hj;have:=a4 j hj;omega
 have q7:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:=by intro i hli;right;rw[j9];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=dy Z i hli;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=h4.mem.1 hw;exact⟨w',hw',by rw[c8,hli,ad,hs];rfl⟩
 have u2:=hm.size.1;have c3:=h4.card
 have q3:Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=C5 (by
  change v.length≤ L - 1+1 - t;omega)
 have q8:vr (yr E Z) v=true:=qu (g2.imp id λ h=>h4.mem.1 h)
 have all:∀ p∈M,wg (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1) p.1 p.2 (L - 1) t v.length (pL (Q.map λ e=>16+(L - 1 - e.2)) - kr v) v=false:=by intro p hpM;have h2:=q4 p hpM;simp only[chk,ns,ae] at h2;have h3:=be (by simp) h2 v d q7;simp only[qg,bR,qw,q8,q3,B3] at h3;exact g9 X (f:=λ n z r=>wg (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t n z r) (λ h=>rfl) b2 hm (by omega) h3
 have q1:l0 v=0:=ja λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);simp[yq,xu]
 refine ia X (am1 E Z) (af5 E Z) c1 all b2 q6 q1 (by omega) hl ?_;intro q u hu hq hqt hs;rw[wp] at hs;refine b1 q u hu hq hqt (hs.widen ?_);rintro x ((hx|hx)|hx)
 · exact A9 hx
 · exact A9 (h9 hx)
 · exact A8 hx
theorem imp_of {E Q:Y (ℕ × ℕ)}{Z L:ℕ}(hE:E=[]∨∃ e∈six,E=[e]∧Imp [] Z L)(hp:pOk Z Q=true)(hL:L≤ 15)(hI:∀ e∈Q,Imp E e.1 e.2)(hb:(∃ e∈Q,L≤ e.2)∨∀ t< L,∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk E Q Z (L - 1) t p.1 p.2=false):Imp E Z L:=by
 intro q hq hsol;simp only[pOk,B2,F6,E7] at hp;obtain⟨⟨f2,g2⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,F7] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,F2,J1]
 have c1:∀ e∈E,e∈six:=by
  rcases hE with rfl|⟨e,he,rfl,_⟩
  · simp
  · intro e' he';simp only[A1] at he';rw[he'];exact he
 classical
 have h4:∃ q,Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)):=⟨q,hsol⟩;have u3:Nat.find h4< L:=lt_of_le_of_lt (Nat.find_min' h4 hsol) hq;obtain⟨k,hk,t,S,hS,hl⟩:=(Nat.find_spec h4).live
 have c0:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ E Z):=by
  rintro x (hx|hx)
  · exact hS hx
  · exact A8 hx
 have u2:k=Nat.find h4:=le_antisymm hk (Nat.find_min' h4 (hl.sol.mono le_rfl hS));have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,(b4.of_sol λ q' b2=>Nat.find_min h4 (by omega)).mono c0⟩
 have c3:∀ x∈S,x&&&mz Z=x:=by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩|h
  · rw[F2,J1]
  · simp at h;rcases h with rfl|rfl<;>simp
 obtain⟨h0,h1⟩:=hm.proper hT (nb f2) (nb g2) c3
 have q0:(S:Set ℕ)⊆WZ E Z:=by
  intro x hx
  rcases hS hx with h|h
  · exact h
  · simp at h;rcases h with rfl|rfl
    · exact absurd hx h0
    · exact absurd hx h1
 have h6:∀ e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:=by intro e he;obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨A5 a,nb b,nb c⟩
 have b1:∀ e∈Q,∀ q< e.2,¬ SolB (mz e.1) (tz Z&&&mz e.1) q t (C (mz e.1) (Im (mz e.1) S)):=by intro e he q hq hs;have h3:=(h6 e he).1;rw[ag h3] at hs;exact hI e he q hq (SolB.sol (hs.mono le_rfl le_rfl (y5 (af4 h3 q0))))
 have v1:=hm.size.2
 rcases hb with ⟨e,he,b0⟩|hb
 · have h3:=h6 e he;obtain⟨q',b2,hs'⟩:=hm.const h3.1 (by rw[ag h3.1];exact h3.2.1) (by rw[ag h3.1];exact h3.2.2);exact b1 e he q' (by omega) hs'
 have u1:yr E Z=0∨yr E Z∈S:=by
  rcases hE with rfl|⟨e,he,rfl,hraw⟩
  · exact A9 rfl
  · by_contra hc;push Not at hc;refine hraw k (by omega) (hl.sol.mono le_rfl ?_);intro x hx;obtain⟨w,hw,rfl⟩:=q0 hx;simp only[x4,D4,B9,List.map_nil,A1] at hw
    rcases hw with hw|rfl
    · exact A9 ⟨w,by simp[x4,hw],rfl⟩
    · have hx:xw e&&&mz Z∈S:=by simpa using hx
      exact absurd (show yr [e] Z∈S from hx) hc.2
 obtain⟨M,c2,q5⟩:=hb t (by omega);obtain⟨a1,a2,a3⟩:=kv (lz Z) (PZ Q) (mz Z) (x4 E);set v:=(jp (lz Z) (PZ Q) (mz Z) (x4 E)).filter (λ w=>decide (w.s∈S)) with hv;have d:v.Sublist (jp (lz Z) (PZ Q) (mz Z) (x4 E)):=E6
 have f0:(v.map W.s).Nodup:=by rw[List.Nodup,D7];exact(a1.sublist d).imp λ h=>Nat.ne_of_gt h
 have h5:y4 v S:=by
  refine⟨f0,J5 λ x=>?_⟩;rw[F4,D9];constructor
  · rintro ⟨w,hw,rfl⟩;rw[hv,C3] at hw;simpa using hw.2
  · intro hx;obtain⟨w,hw,rfl⟩:=q0 hx;obtain⟨w',hw',e⟩:=a3 w hw (λ e=>h0 (e ▸ hx)) (λ e=>h1 (e ▸ hx));exact⟨w',by rw[hv,C3];exact⟨hw',by simpa[e] using hx⟩,e⟩
 have h9:∀ w∈v,WOk (PZ Q) w:=by intro w hw;obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact xv _ _ _
 have q7:∀ w∈v,w.r=RZ E Z w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);have:x&&&mz Z∈WZ E Z:=⟨x,hx,rfl⟩;change 3=RZ E Z (x&&&mz Z);rw[RZ,if_pos this]
 have q1:∀ w∈v,fk (lz Z) w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);exact jk (mq c1 hx) Z
 have h8:(PZ Q).length=Q.length:=by simp[PZ]
 have h7:∀ j< (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1∧Q.getD j (0,L - 1)∈Q:=by intro j hj;rw[h8] at hj;simp[PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ_=>16)) (tz Z):=by
  refine⟨λ i hi=>dy Z i hi,λ j hj=>?_,?_⟩
  · obtain⟨e1,e2⟩:=h7 j hj;have h3:=h6 _ e2;rw[e1,ag h3.1];exact h3
  · rw[yg,G4,h8];refine j6 λ j hj=>?_;rw[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have q6:Cl (PZ Q) (tz Z) (L - 1) (λ j=>L - 1 - (Q.getD j (0,L - 1)).2) t S:=by intro j hj q hq;obtain⟨e1,e2⟩:=h7 j hj;have b2:q+(L - 1 - (Q.getD j (0,L - 1)).2)< L - 1:=hq;rw[e1];exact b1 _ e2 q (by omega)
 have b0:=am X h5 h9 q6 hm (by omega)
 have b3:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - e.2)) - kr v) v S:=by
  have q3:∀ w∈v,SpOk (lz Z) w:=λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact me _ _ _
  refine⟨h5,h9,q1,q3,_,λ j _=>by omega,q6,?_⟩
  rw[tv h9,an4,x3];intro j hj;have:=b0 j hj;omega
 have q8:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:=by intro i hli;right;rw[j9];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=dy Z i hli;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=h5.mem.1 hw;exact⟨w',hw',by rw[c8,hli,ad,hs];rfl⟩
 have u4:=hm.size.1;have c4:=h5.card
 have q4:Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=C5 (by
  change v.length≤ L - 1+1 - t;omega)
 have a4:vr (yr E Z) v=true:=qu (u1.imp id λ h=>h5.mem.1 h)
 have all:∀ p∈M,wg (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1) p.1 p.2 (L - 1) t v.length (pL (Q.map λ e=>16+(L - 1 - e.2)) - kr v) v=false:=by intro p hpM;have h2:=q5 p hpM;simp only[chk,ns,ae] at h2;have h3:=be (by simp) h2 v d q8;simp only[qg,bR,qw,a4,q4,B3] at h3;exact g9 X (f:=λ n z r=>wg (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t n z r) (λ h=>rfl) b3 hm (by omega) h3
 have q2:l0 v=0:=ja λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);simp[yq,xu]
 refine ia X (am1 E Z) (af5 E Z) c2 all b3 q7 q2 (by omega) hl ?_;intro q u _ hq _ hs;rw[wp] at hs;refine Nat.find_min h4 (show q< Nat.find h4 by omega) (hs.sol.mono le_rfl ?_);rintro x ((hx|hx)|hx)
 · exact A9 hx
 · exact A9 (q0 hx)
 · exact A8 hx
def FF : ℕ:=2 ^ MM - 1
lemma ffull : mFull [(FF,1)]=true:=by decide +kernel
noncomputable def okT (E Q:List (ℕ × ℕ))(Z L:ℕ)(ts:List ℕ):Bool:=ts.all (λ t=>!chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q:List (ℕ × ℕ))(e:ℕ × ℕ):Bool:=pOk e.1 Q&&Nat.ble e.2 15&&(Q.any (λ x=>Nat.ble e.2 x.2)||okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q:Y (ℕ × ℕ)}{e:ℕ × ℕ}(d:E=[]∨∃ e'∈six,E=[e']∧Imp [] e.1 e.2)(h:okE E Q e=true)(f:∀ e'∈Q,Imp E e'.1 e'.2):Imp E e.1 e.2:=by
 simp only[okE,okT,B2,F1,K3,E7,K6,F6] at h
 refine imp_of d h.1.1 (E5 h.1.2) f (h.2.imp (λ⟨x,hx,hx2⟩=>⟨x,hx,E5 hx2⟩) λ h t ht =>
  ⟨[(FF,1)],ffull,λ p hp=>?_⟩)
 simp only[A1] at hp;subst hp;exact h t ht
def pr (T:List (ℕ × ℕ))(Z:ℕ):List (ℕ × ℕ):=T.filter (λ e=>Nat.beq (Nat.land Z e.1) Z&&!Nat.beq Z e.1)
lemma okAll {T U:Y (ℕ × ℕ)}(h:U.all (λ e=>okE [] (pr T e.1) e)=true)(d:∀ e∈T,Imp [] e.1 e.2):∀ e∈U,Imp [] e.1 e.2:=λ e he=>imp_okE
 (A9 rfl) (E7.1 h e he) (λ e' h'=>d e' (F3 h'))
lemma apI {E A B:Y (ℕ × ℕ)}(d:∀ e∈A,Imp E e.1 e.2)(hb:∀ e∈B,Imp E e.1 e.2):∀ e∈A++B,Imp E e.1 e.2:=λ e he =>
 (D4.1 he).elim (d e) (hb e)
noncomputable def okS (T:List (ℕ × ℕ))(Z K:ℕ)(p:ℕ × ℕ × ℕ):Bool:=!chk [] (pr T Z) Z K p.1 p.2.1 p.2.2
def al8 (M:List (ℕ × ℕ × ℕ))(t:ℕ):List (ℕ × ℕ):=(M.filter (λ p=>Nat.beq p.1 t)).map Prod.snd
def okP (T:List (ℕ × ℕ))(Z L:ℕ)(M:List (ℕ × ℕ × ℕ)):Bool:=pOk Z (pr T Z)&&Nat.ble L 15&&(List.range L).all (λ t=>mFull (al8 M t))
lemma imp_run {T:Y (ℕ × ℕ)}{Z L:ℕ}(M:Y (ℕ × ℕ × ℕ))(k:∀ e∈T,Imp [] e.1 e.2)(d:okP T Z L M=true)(h:M.all (okS T Z (L - 1))=true):Imp [] Z L:=by simp only[okP,B2,E7,K6] at d;refine imp_of (A9 rfl) d.1.1 (E5 d.1.2) (λ e he=>k e (F3 he)) (A8 λ t ht=>⟨al8 M t,d.2 t ht,λ p hq=>?_⟩);simp only[al8,D9,C3] at hq;obtain⟨q,⟨f,j⟩,rfl⟩:=hq;have h1:=E7.1 h q f;have h2:q.1=t:=A5 j;simp only[okS,F6] at h1;rw[<-h2];exact h1
lemma appS {T:Y (ℕ × ℕ)}{Z K:ℕ}{A B:Y (ℕ × ℕ × ℕ)}(d:A.all (okS T Z K)=true)(hb:B.all (okS T Z K)=true):(A++B).all (okS T Z K)=true:=by rw[List.all_append,d,hb];rfl
def m4 (x:ℕ):List ℕ->Bool
 | r :: s :: l=>(!x.testBit r||x.testBit s)&&m4 x (s :: l)
 | _=>true
def k3 (x:ℕ):List ℕ->ℕ
 | r :: s :: l=>(bif x.testBit r&&!x.testBit s then 1 else 0)+k3 x (s :: l)
 | _=>0
lemma f9 (x r s:ℕ)(l:Y ℕ) : m4 x (r :: s :: l)=((!x.testBit r||x.testBit s)&&m4 x (s :: l)):=rfl
lemma ll (x r s:ℕ)(l:Y ℕ) : k3 x (r :: s :: l)=(bif x.testBit r&&!x.testBit s then 1 else 0)+k3 x (s :: l):=rfl
lemma m5 (x:ℕ)(b:J):∀ l:Y ℕ,(∀ r∈l,x.testBit r=b)->m4 x l=true
 | []=>λ_=>rfl
 | [_]=>λ_=>rfl
 | r :: s :: l=>λ h=>by
  have hr:=h r (by simp);have hs:=h s (by simp);have ih:=m5 x b (s :: l) (λ q hq=>h q (E0 _ hq));rw[f9,ih,hr,hs]
  cases b<;>rfl
lemma mf (d:J)(a b:ℕ):∀ l:Y ℕ,m4 a l=true->m4 b l=true->m4 (op d a b) l=true
 | []=>λ_ _=>rfl
 | [_]=>λ_ _=>rfl
 | r :: s :: l=>λ ha hb=>by
  rw[f9,B2] at ha hb⊢
  refine⟨?_,mf d a b (s :: l) ha.2 hb.2⟩;have h1:=ha.1;have h2:=hb.1;rw[c6,c6]
  cases d<;>cases ha':a.testBit r<;>cases hb':b.testBit r<;>cases ha'':a.testBit s <;>
   cases hb'':b.testBit s<;>simp_all
lemma w9 (x:ℕ):∀ l1 l2:Y ℕ,m4 x (l1++l2)=true->m4 x l1=true∧m4 x l2=true
 | [],l2=>λ h=>⟨rfl,h⟩
 | [_],[]=>λ_=>⟨rfl,rfl⟩
 | [r],s :: l2=>λ h=>by
  have h':m4 x (r :: s :: l2)=true:=h;rw[f9,B2] at h';exact⟨rfl,h'.2⟩
 | r :: s :: l1,l2=>λ h=>by
  have h':m4 x (r :: s :: (l1++l2))=true:=h;rw[f9,B2] at h';have ih:=w9 x (s :: l1) l2 h'.2;refine⟨?_,ih.2⟩;rw[f9,B2];exact⟨h'.1,ih.1⟩
lemma fv (x:ℕ):∀ l:Y ℕ,m4 x l=true->k3 x l=0
 | []=>λ_=>rfl
 | [_]=>λ_=>rfl
 | r :: s :: l=>λ h=>by
  rw[f9,B2] at h;have ih:=fv x (s :: l) h.2;rw[ll,ih,Nat.add_zero];have h1:=h.1
  cases hr:x.testBit r<;>cases hs:x.testBit s<;>simp_all
lemma bk (x:ℕ):∀ l1 l2:Y ℕ,k3 x (l1++l2)≤ k3 x l1+k3 x l2+1
 | [],l2=>by
  show k3 x l2≤ 0+k3 x l2+1
  omega
 | [_],[]=>by
  show (0:ℕ)≤ 0+0+1
  omega
 | [r],s :: l2=>by
  show (bif x.testBit r&&!x.testBit s then 1 else 0)+k3 x (s :: l2)≤ 0+k3 x (s :: l2)+1
  cases (x.testBit r&&!x.testBit s)<;>simp<;>omega
 | r :: s :: l1,l2=>by
  have ih:k3 x (s :: (l1++l2))≤ k3 x (s :: l1)+k3 x l2+1:=bk x (s :: l1) l2
  show (bif x.testBit r&&!x.testBit s then 1 else 0)+k3 x (s :: (l1++l2)) ≤
   ((bif x.testBit r&&!x.testBit s then 1 else 0)+k3 x (s :: l1))+k3 x l2+1
  omega
lemma z9 (a:ℕ):∀ l':Y ℕ,∀ s',a.testBit s'=true->m4 a (s' :: l')=true -> ∀ q∈s' :: l',a.testBit q=true
 | []=>λ s' hs' _ q hq=>by
  rcases A3.1 hq with rfl|hq'
  · exact hs'
  · simp at hq'
 | u :: l''=>λ s' hs' hm' q hq=>by
  rw[f9,B2] at hm';have hu:a.testBit u=true:=by have:=hm'.1;rw[hs'] at this;simpa using this
  rcases A3.1 hq with rfl|hq'
  · exact hs'
  · exact z9 a l'' u hu hm'.2 q hq'
lemma gz (a:ℕ):∀ l:Y ℕ,m4 a l=true -> ∃ l1 l2:Y ℕ,l=l1++l2∧(∀ r∈l1,a.testBit r=false)∧(∀ r∈l2,a.testBit r=true)
 | []=>λ_=>⟨[],[],rfl,by simp,by simp⟩
 | [r]=>λ_=>by
  cases h:a.testBit r with
  | false=>exact⟨[r],[],rfl,by simp[h],by simp⟩
  | true=>exact⟨[],[r],rfl,by simp,by simp[h]⟩
 | r :: s :: l=>λ hm=>by
  have hm0:=hm;rw[f9,B2] at hm
  cases h:a.testBit r with
  | true =>exact⟨[],r :: s :: l,rfl,by simp,z9 a (s :: l) r h hm0⟩
  | false =>
   obtain⟨l1,l2,he,h1,h2⟩:=gz a (s :: l) hm.2;refine⟨r :: l1,l2,by rw[he];rfl,?_,h2⟩;intro q hq
   rcases A3.1 hq with rfl|hq'
   · exact h
   · exact h1 q hq'
theorem mc {m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S) : ∀ l:Y ℕ,(∀ r∈l,m.testBit r=true)->(∀ x∈S,m4 x l=true)->k3 T l+1≤ 2 ^ t:=by
 induction h with
 | stop =>intro l _ hS;have:=fv T l (hS T (by simp));simp[this]
 | @un k t a U _ ih =>
  intro l hm hS;obtain⟨l1,l2,rfl,h1,h2⟩:=gz a l (hS a (by simp));have e:∀ r∈l1,m.testBit r=true:=λ r hr=>hm r (G1 _ hr);have f:∀ r∈l2,m.testBit r=true:=λ r hr=>hm r (H0 _ hr)
  have e1:=ih l1 e (by
   intro x hx
   rcases A6.1 hx with rfl|hx'
   · apply m5 _ true;intro r hr;simp[B8,h1 r hr,e r hr]
   · exact(w9 x l1 l2 (hS x (J2 hx'))).1)
  have e2:=ih l2 f (by
   intro x hx
   rcases A6.1 hx with rfl|hx'
   · apply m5 _ false;intro r hr;simp[B8,h2 r hr,f r hr]
   · exact(w9 x l1 l2 (hS x (J2 hx'))).2)
  have ea:=bk T l1 l2;rw[Nat.pow_succ];generalize 2 ^ t=P at *
  omega
 | @bi k t d a b U _ _ _ ih =>
  intro l hm hS;apply ih l hm;intro x hx
  rcases A6.1 hx with rfl|hx'
  · exact mf d a b l (hS a (by simp)) (hS b (by simp))
  · exact hS x (J2 (J2 hx'))
theorem al5 {Q:Y (ℕ × ℕ)}{u K:ℕ}(z:pOk 0 Q=true)(n:K≤ 15)(j:∀ e∈Q,ImpB [] u e.1 e.2)(f:∀ k t (S:I ℕ),(S:Set ℕ)⊆C (mz 0) (WZ [] 0)->Live Z0 (mz 0) (tz 0) k t S->2≤ t)(hb:∀ t≤ u,2≤ t->(∃ e∈Q,K≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk [] Q 0 (K - 1) t p.1 p.2=false) : ∀ q< K,¬ SolB (mz 0) (tz 0) q u (C (mz 0) (WZ [] 0)):=by
 intro q hq hsol
 classical
 have d:∃ q,SolB (mz 0) (tz 0) q u (C (mz 0) (WZ [] 0)):=⟨q,hsol⟩;have v:Nat.find d≤ q:=Nat.find_min' d hsol;obtain⟨k,hk,t,ht,S,hS,hl⟩:=(Nat.find_spec d).live
 have h:b4 (mz 0) (tz 0) k t (C (mz 0) (WZ [] 0)):=by intro q' u' hu' hq' _ hst;exact Nat.find_min d (show q'< Nat.find d by omega) (hst.solB.mono le_rfl (by omega) J4)
 exact imp_of_live (A9 rfl) z n (λ e he=>(j e he).mono ht) (by omega) hS hl h (hb t ht (f k t S hS hl))
abbrev y6:=ℕ->ℕ->ℕ->ℕ->List W->Bool
def ak6 (a b:W):Bool:=Nat.beq a.s b.s&&Nat.beq a.a b.a&&Nat.beq a.b b.b&&Nat.beq a.c b.c&&Nat.beq a.r b.r && Nat.beq a.p b.p&&Nat.beq a.q b.q&&Nat.beq a.sp0 b.sp0&&Nat.beq a.spN b.spN&&Nat.beq a.sp1 b.sp1
lemma zm {a b:W}(h:ak6 a b=true):a=b:=by
 cases a;cases b
 simp only[ak6,B2,H2] at h;obtain⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩:=h;subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10;rfl
def gj : List W->List W->Bool
 | [],[]=>true
 | a :: u,b :: v=>ak6 a b&&gj u v
 | _,_=>false
lemma lx : ∀ {u v:Y W},gj u v=true->u=v
 | [],[]=>λ_=>rfl
 | a :: u,b :: v=>λ h=>by
  simp only[gj,B2] at h;rw[zm h.1,lx h.2]
 | [],_ :: _=>λ h=>by simp[gj] at h
 | _ :: _,[]=>λ h=>by simp[gj] at h
def am8 (F:y6)(L:List (ℕ × ℕ × ℕ × ℕ × List W)):y6:=λ k t n z v => bif L.any (λ s=>Nat.beq s.1 k&&Nat.beq s.2.1 t&&Nat.beq s.2.2.1 n&&Nat.beq s.2.2.2.1 z&&gj s.2.2.2.2 v) then false else F k t n z v
lemma a9 {F:y6}{L:Y (ℕ × ℕ × ℕ × ℕ × Y W)}(h:∀ s∈L,F s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false):am8 F L=F:=by
 funext k t n z v;unfold am8
 cases hb:L.any (λ s=>Nat.beq s.1 k&&Nat.beq s.2.1 t&&Nat.beq s.2.2.1 n&&Nat.beq s.2.2.2.1 z&&gj s.2.2.2.2 v) with
 | false=>rfl
 | true =>obtain⟨s,hs,hd⟩:=K3.1 hb;simp only[B2,H2] at hd;obtain⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩:=hd;have e:=h s hs;rw[h1,h2,h3,h4,lx h5] at e;rw[e];rfl
noncomputable section
def wh (p q:y6)(l m g K H ph k t n z:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) (ku t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (mv p l m g k t z n o tw2 v y) (Nat.beq ph 1)) true (ab (q (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v (λ h xs=>ay H h (fs xs))))) true (Nat.ble n 1)
def mx (p0 q0:y6)(l m g B K t p H ph:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) false ((λ n=>@Bool.rec (λ_=>Bool) false (d7 (λ n z r=>wh p0 q0 l m g K H ph K t n z r) g n (λ h=>h v) (Nat.sub B (kr v))) (Nat.ble n (Nat.sub (Nat.succ K) t))) (zn v)) (vr p v)
end
noncomputable def gw (p0 q0:y6)(E Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool := (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => frc (jp l P m (x4 E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => cc (pos t) l v 0 (λ r=>mx p0 q0 l m g B K t p H ph r))) (yr E Z)) (pL (Q.map λ e=>16+(K - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma a7 (E Q:Y (ℕ × ℕ))(Z K t H d:ℕ) : gw (a8 (lz Z) (mz Z) (pL (Q.map λ_=>16)) K) (a6 (lz Z) (mz Z) (pL (Q.map λ_=>16)) K K) E Q Z K t H d = chk E Q Z K t H d:=by unfold gw chk;simp only[ns,ae];rfl
noncomputable def ak7 (l m g:Nat)(p q:y6):y6:=λ k t n z v=>@Bool.rec (λ_=>Bool) (ku t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y=>@Bool.rec (λ_=>Bool) (mv p l m g k t z n o tw2 v y) true (jc (l0 v) (q (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v pz))) (g4 (pos t) l (Nat.sub (Nat.succ k) t) n v) (Nat.ble n 1)
lemma b8 (l m g K f:ℕ):a6 l m g K (f+1)=ak7 l m g (a8 l m g K) (a6 l m g K f):=rfl
def xl (w:W):W:=⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN,w.sp1⟩
def dW : W:=⟨0,0,0,0,0,0,0,0,0,0⟩
def aW (x y:W):W:=pv 0 false x y
def oW (x y:W):W:=pv 0 true x y
def nW (z:ℕ)(x:W):W:=j5 (lz z) (mz z) x
def cut0 : List (ℕ × ℕ):=[]
lemma bounds0 : ∀ e∈cut0,Imp [] e.1 e.2:=by simp[cut0]
def ap : List (ℕ × ℕ):=[(514,9),(528,8),(2560,7),(576,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fw : ap.all (λ e=>okE [] (pr cut0 e.1) e)=true:=by decide +kernel
lemma eg : ∀ e∈ap,Imp [] e.1 e.2:=okAll fw bounds0
def cut1:=(ap)++cut0
lemma bounds1 : ∀ e∈cut1,Imp [] e.1 e.2:=apI (eg) bounds0
def z5 : List (ℕ × ℕ):=[(512,13)]
def t8 : List (ℕ × ℕ × ℕ):=[(1,0x1ee7a7fd5,0)]
def a0 (i:ℕ):W:=(jp (lz 512) (PZ (pr cut1 512)) (mz 512) (x4 [])).getD i dW
abbrev a5 : ℕ:=pL ((pr cut1 512).map λ_=>16)
def ag4 : List (ℕ × ℕ × ℕ × ℕ × List W):=[(9,1,6,0x94672,[oW (a0 0) (a0 2),a0 1,a0 3,aW (a0 0) (a0 3),aW (a0 0) (a0 2),a0 4]),(9,1,7,0x9c652,[oW (a0 0) (a0 1),a0 1,a0 2,a0 3,aW (a0 0) (a0 3),aW (a0 0) (a0 2),a0 4]),(9,1,7,0x94a52,[a0 0,oW (a0 1) (a0 2),a0 1,a0 3,aW (a0 0) (a0 3),aW (a0 0) (a0 2),a0 4]),(9,1,7,0x9ca71,[a0 0,a0 1,oW (a0 3) (a0 4),a0 2,aW (a0 0) (a0 3),aW (a0 0) (a0 2),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ba2 : ∀ s∈ag4,a6 (lz 512) (mz 512) a5 12 10 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[ag4,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
def ag3 : List (ℕ × ℕ × ℕ × ℕ × List W):=[(9,1,7,0x9ca72,[a0 0,oW (a0 1) (aW (a0 0) (a0 2)),a0 2,a0 3,aW (a0 0) (a0 3),aW (a0 0) (a0 2),a0 4]),(9,1,7,0x9ca72,[a0 0,oW (a0 1) (aW (a0 0) (a0 3)),a0 2,a0 3,aW (a0 0) (a0 3),aW (a0 0) (a0 2),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ba1 : ∀ s∈ag3,a8 (lz 512) (mz 512) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[ag3,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl
 · decide +kernel
 · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sc3 : a6 (lz 512) (mz 512) a5 12 (10+1) 10 1 7 0x9ca72 [a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 3),aW (a0 0) (a0 2),a0 4]=false:=by rw[b8,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 10) ba2,<-a9 (F:=a8 (lz 512) (mz 512) a5 12) ba1];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ba7 : a6 (lz 512) (mz 512) a5 12 11 10 1 6 0x9ca52 [oW (a0 0) (a0 1),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ba8 : a6 (lz 512) (mz 512) a5 12 11 10 1 7 0x94e72 [a0 0,a0 1,a0 2,a0 3,aW (a0 2) (a0 3),aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ba9 : a6 (lz 512) (mz 512) a5 12 11 10 1 7 0x9ce71 [a0 0,a0 1,oW (a0 3) (a0 4),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bb0 : a8 (lz 512) (mz 512) a5 12 10 1 6 0x9ce72 [a0 0,oW (a0 1) (aW (a0 0) (a0 2)),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bb1 : a6 (lz 512) (mz 512) a5 12 11 10 1 7 0x9c652 [oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bb2 : a8 (lz 512) (mz 512) a5 12 10 1 7 0x9ce72 [a0 0,a0 1,a0 2,oW (a0 3) (aW (a0 0) (a0 2)),a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bb3 : a6 (lz 512) (mz 512) a5 12 11 10 1 6 0x94e52 [a0 0,oW (a0 1) (a0 2),a0 1,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bb4 : a6 (lz 512) (mz 512) a5 12 11 10 1 7 0x9ce52 [a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bb5 : a6 (lz 512) (mz 512) a5 12 11 10 1 6 0x9ca72 [oW (a0 0) (a0 3),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bb6 : a8 (lz 512) (mz 512) a5 12 10 1 7 0x9ce72 [a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),aW (a0 3) (aW (a0 0) (a0 2)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bb7 : a6 (lz 512) (mz 512) a5 12 11 10 1 7 0x9ce51 [a0 0,oW (a0 1) (a0 4),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bb8 : a6 (lz 512) (mz 512) a5 12 11 10 1 7 0x9c672 [oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bb9 : a6 (lz 512) (mz 512) a5 12 11 10 1 7 0x9ca32 [a0 0,a0 1,aW (a0 0) (a0 1),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bc0 : a8 (lz 512) (mz 512) a5 12 10 1 7 0x9ce71 [a0 0,a0 1,oW (a0 4) (aW (a0 0) (a0 2)),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bc1 : a6 (lz 512) (mz 512) a5 12 11 10 1 6 0x94672 [oW (a0 0) (a0 2),a0 0,a0 1,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bc2 : a6 (lz 512) (mz 512) a5 12 11 10 1 7 0x8ce71 [a0 0,a0 1,oW (a0 2) (a0 4),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
def ag2 : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,1,7,0x9ca72,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 3),aW (a0 0) (a0 2),a0 4]),(10,1,6,0x9ca52,[oW (a0 0) (a0 1),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,1,7,0x94e72,[a0 0,a0 1,a0 2,a0 3,aW (a0 2) (a0 3),aW (a0 0) (a0 2),a0 4]),(10,1,7,0x9ce71,[a0 0,a0 1,oW (a0 3) (a0 4),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,1,7,0x9c652,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,1,6,0x94e52,[a0 0,oW (a0 1) (a0 2),a0 1,a0 3,aW (a0 0) (a0 2),a0 4]),(10,1,7,0x9ce52,[a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,1,7,0x8ce52,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,1,7,0x8ce72,[a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,1,6,0x9ca72,[oW (a0 0) (a0 3),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,1,7,0x9ce51,[a0 0,oW (a0 1) (a0 4),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,1,7,0x9c672,[oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,1,7,0x9ca32,[a0 0,a0 1,aW (a0 0) (a0 1),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,1,6,0x94672,[oW (a0 0) (a0 2),a0 0,a0 1,a0 3,aW (a0 0) (a0 2),a0 4]),(10,1,7,0x8ce71,[a0 0,a0 1,oW (a0 2) (a0 4),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,1,7,0x9c671,[oW (a0 0) (a0 4),a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ay4 : ∀ s∈ag2,a6 (lz 512) (mz 512) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[ag2,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact sc3
 · exact ba7
 · exact ba8
 · exact ba9
 · exact bb1
 · exact bb3
 · exact bb4
 · decide +kernel
 · decide +kernel
 · exact bb5
 · exact bb7
 · exact bb8
 · exact bb9
 · exact bc1
 · exact bc2
 · decide +kernel
def ag1 : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,1,6,0x9ce72,[a0 0,oW (a0 1) (aW (a0 0) (a0 2)),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,1,7,0x9ce72,[a0 0,a0 1,a0 2,oW (a0 3) (aW (a0 0) (a0 2)),a0 3,aW (a0 0) (a0 2),a0 4]),(10,1,7,0x9ce52,[a0 0,oW (a0 1) (aW (a0 0) (a0 2)),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,1,7,0x9ce72,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),aW (a0 3) (aW (a0 0) (a0 2)),a0 4]),(10,1,7,0x9ce71,[a0 0,a0 1,oW (a0 4) (aW (a0 0) (a0 2)),a0 2,a0 3,aW (a0 0) (a0 2),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ay3 : ∀ s∈ag1,a8 (lz 512) (mz 512) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[ag1,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · exact bb0
 · exact bb2
 · decide +kernel
 · exact bb6
 · exact bc0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sc2 : a6 (lz 512) (mz 512) a5 12 (11+1) 11 1 6 0x9ce72 [a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by rw[b8,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 11) ay4,<-a9 (F:=a8 (lz 512) (mz 512) a5 12) ay3];decide +kernel
def yi : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,1,6,0x9ce72,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4])]
lemma al3 : ∀ s∈yi,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[yi,A3,A1,A4,B6] at hs;subst hs;exact sc2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ba5 : chk [] (pr cut1 512) 512 12 1 0x1ee7a7fd5 0=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) al3];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eh : t8.all (okS cut1 512 12)=true:=by simp only[t8,C6,D3,okS,ba5,C2,B7,C0]
def t9 : List (ℕ × ℕ × ℕ):=[(2,0x1ee7a7fd5,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bc4 : a6 (lz 512) (mz 512) a5 12 11 10 2 6 0x9ca52 [oW (a0 0) (a0 1),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bc5 : a6 (lz 512) (mz 512) a5 12 11 10 2 7 0x9ca72 [a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 3),aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bc6 : a6 (lz 512) (mz 512) a5 12 11 10 2 6 0x94e52 [a0 0,oW (a0 1) (a0 2),a0 1,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bc7 : a8 (lz 512) (mz 512) a5 12 10 2 6 0x9ce72 [a0 0,oW (a0 1) (aW (a0 0) (a0 2)),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bc8 : a6 (lz 512) (mz 512) a5 12 11 10 2 7 0x94e72 [a0 0,a0 1,a0 2,a0 3,aW (a0 2) (a0 3),aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bc9 : a6 (lz 512) (mz 512) a5 12 11 10 2 7 0x8ce52 [a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bd0 : a6 (lz 512) (mz 512) a5 12 11 10 2 7 0x9ce52 [a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bd1 : a6 (lz 512) (mz 512) a5 12 11 10 2 7 0x9c672 [oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bd2 : a6 (lz 512) (mz 512) a5 12 11 10 2 6 0x94672 [oW (a0 0) (a0 2),a0 0,a0 1,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bd3 : a6 (lz 512) (mz 512) a5 12 11 10 2 7 0x9ce51 [a0 0,oW (a0 1) (a0 4),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bd4 : a8 (lz 512) (mz 512) a5 12 10 2 7 0x9ce72 [a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),aW (a0 3) (aW (a0 0) (a0 2)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bd5 : a6 (lz 512) (mz 512) a5 12 11 10 2 7 0x8ce72 [a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bd6 : a8 (lz 512) (mz 512) a5 12 10 2 6 0x9ce72 [a0 0,a0 1,a0 2,oW (a0 3) (aW (a0 0) (a0 2)),a0 3,a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bd7 : a8 (lz 512) (mz 512) a5 12 10 2 7 0x9ce71 [a0 0,a0 1,oW (a0 4) (aW (a0 0) (a0 2)),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bd8 : a8 (lz 512) (mz 512) a5 12 10 2 5 0x9ce72 [a0 0,oW (a0 1) (aW (a0 0) (a0 2)),a0 2,a0 3,a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bd9 : a6 (lz 512) (mz 512) a5 12 11 10 2 6 0x8ca72 [oW (a0 0) (a0 2),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma be0 : a8 (lz 512) (mz 512) a5 12 10 2 7 0x9ce70 [a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4,aW (a0 4) (aW (a0 0) (a0 2))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma be1 : a6 (lz 512) (mz 512) a5 12 11 10 2 7 0x9ca32 [a0 0,a0 1,aW (a0 0) (a0 1),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma be2 : a6 (lz 512) (mz 512) a5 12 11 10 2 7 0x9c671 [oW (a0 0) (a0 4),a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma be3 : a6 (lz 512) (mz 512) a5 12 11 10 2 7 0x8c672 [oW (a0 0) (a0 2),a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma be4 : a8 (lz 512) (mz 512) a5 12 10 2 6 0x9ce52 [a0 0,oW (a0 1) (aW (a0 0) (a0 2)),a0 1,a0 2,a0 3,a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma be5 : a6 (lz 512) (mz 512) a5 12 11 10 2 7 0x8ce71 [a0 0,a0 1,oW (a0 2) (a0 4),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma be6 : a8 (lz 512) (mz 512) a5 12 9 1 6 0x9ce52 [a0 0,a0 2,a0 3,nW 512 (aW (a0 0) (a0 2)),aW (a0 1) (nW 512 (aW (a0 0) (a0 2))),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma be7 : a8 (lz 512) (mz 512) a5 12 10 2 7 0x9ce32 [a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),aW (a0 1) (aW (a0 0) (a0 2)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma be8 : a8 (lz 512) (mz 512) a5 12 9 1 7 0x9ce72 [a0 0,a0 1,a0 2,a0 3,nW 512 (aW (a0 0) (a0 2)),a0 4,aW (a0 3) (nW 512 (aW (a0 0) (a0 2)))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma be9 : a8 (lz 512) (mz 512) a5 12 9 1 6 0x9ce52 [a0 0,a0 2,a0 3,xl (aW (a0 0) (a0 2)),aW (a0 1) (nW 512 (aW (a0 0) (a0 2))),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bf0 : a8 (lz 512) (mz 512) a5 12 9 1 7 0x9ce32 [a0 0,a0 1,a0 2,xl (aW (a0 0) (a0 2)),nW 512 (a0 3),aW (a0 1) (nW 512 (a0 3)),a0 4]=false:=by decide +kernel
def ym : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,2,6,0x9ca52,[oW (a0 0) (a0 1),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,2,7,0x9ca72,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 3),aW (a0 0) (a0 2),a0 4]),(10,2,6,0x94e52,[a0 0,oW (a0 1) (a0 2),a0 1,a0 3,aW (a0 0) (a0 2),a0 4]),(10,2,6,0x9ca72,[oW (a0 0) (a0 3),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,2,7,0x9c652,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,2,7,0x9ce71,[a0 0,a0 1,oW (a0 3) (a0 4),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,2,7,0x94e72,[a0 0,a0 1,a0 2,a0 3,aW (a0 2) (a0 3),aW (a0 0) (a0 2),a0 4]),(10,2,7,0x8ce52,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,2,7,0x9ce52,[a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,2,7,0x9c672,[oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,2,6,0x94672,[oW (a0 0) (a0 2),a0 0,a0 1,a0 3,aW (a0 0) (a0 2),a0 4]),(10,2,7,0x9ce51,[a0 0,oW (a0 1) (a0 4),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,2,7,0x8ce72,[a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,2,6,0x8ca72,[oW (a0 0) (a0 2),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,2,7,0x9ca32,[a0 0,a0 1,aW (a0 0) (a0 1),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,2,7,0x9c671,[oW (a0 0) (a0 4),a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,2,7,0x8c672,[oW (a0 0) (a0 2),a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,2,7,0x8ce71,[a0 0,a0 1,oW (a0 2) (a0 4),a0 2,a0 3,aW (a0 0) (a0 2),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma al7 : ∀ s∈ym,a6 (lz 512) (mz 512) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[ym,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact bc4
 · exact bc5
 · exact bc6
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · exact bc8
 · exact bc9
 · exact bd0
 · exact bd1
 · exact bd2
 · exact bd3
 · exact bd5
 · exact bd9
 · exact be1
 · exact be2
 · exact be3
 · exact be5
def yl : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,2,6,0x9ce72,[a0 0,oW (a0 1) (aW (a0 0) (a0 2)),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,2,7,0x9ce52,[a0 0,oW (a0 1) (aW (a0 0) (a0 2)),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,2,7,0x9ce72,[a0 0,a0 1,a0 2,oW (a0 3) (aW (a0 0) (a0 2)),a0 3,aW (a0 0) (a0 2),a0 4]),(10,2,7,0x9ce72,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),aW (a0 3) (aW (a0 0) (a0 2)),a0 4]),(10,2,6,0x9ce72,[a0 0,a0 1,a0 2,oW (a0 3) (aW (a0 0) (a0 2)),a0 3,a0 4]),(10,2,7,0x9ce71,[a0 0,a0 1,oW (a0 4) (aW (a0 0) (a0 2)),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,2,5,0x9ce72,[a0 0,oW (a0 1) (aW (a0 0) (a0 2)),a0 2,a0 3,a0 4]),(10,2,7,0x9ce70,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4,aW (a0 4) (aW (a0 0) (a0 2))]),(10,2,6,0x9ce52,[a0 0,oW (a0 1) (aW (a0 0) (a0 2)),a0 1,a0 2,a0 3,a0 4]),(9,1,6,0x9ce52,[a0 0,a0 2,a0 3,nW 512 (aW (a0 0) (a0 2)),aW (a0 1) (nW 512 (aW (a0 0) (a0 2))),a0 4]),(10,2,7,0x9ce32,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),aW (a0 1) (aW (a0 0) (a0 2)),a0 4]),(9,1,7,0x9ce72,[a0 0,a0 1,a0 2,a0 3,nW 512 (aW (a0 0) (a0 2)),a0 4,aW (a0 3) (nW 512 (aW (a0 0) (a0 2)))]),(9,1,6,0x9ce52,[a0 0,a0 2,a0 3,xl (aW (a0 0) (a0 2)),aW (a0 1) (nW 512 (aW (a0 0) (a0 2))),a0 4]),(9,1,7,0x9ce32,[a0 0,a0 1,a0 2,xl (aW (a0 0) (a0 2)),nW 512 (a0 3),aW (a0 1) (nW 512 (a0 3)),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma al6 : ∀ s∈yl,a8 (lz 512) (mz 512) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[yl,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact bc7
 · decide +kernel
 · decide +kernel
 · exact bd4
 · exact bd6
 · exact bd7
 · exact bd8
 · exact be0
 · exact be4
 · exact be6
 · exact be7
 · exact be8
 · exact be9
 · exact bf0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bc3 : a6 (lz 512) (mz 512) a5 12 (11+1) 11 2 6 0x9ce72 [a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by rw[b8,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 11) al7,<-a9 (F:=a8 (lz 512) (mz 512) a5 12) al6];decide +kernel
def yj : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,2,6,0x9ce72,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4])]
lemma al4 : ∀ s∈yj,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[yj,A3,A1,A4,B6] at hs;subst hs;exact bc3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma an0 : chk [] (pr cut1 512) 512 12 2 0x1ee7a7fd5 0=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) al4];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ei : t9.all (okS cut1 512 12)=true:=by simp only[t9,C6,D3,okS,an0,C2,B7,C0]
def u5 : List (ℕ × ℕ × ℕ):=[(2,0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bf1 : a8 (lz 512) (mz 512) a5 12 10 1 6 0xa4a72 [oW (a0 0) (nW 512 (a0 3)),a0 0,a0 1,a0 2,nW 512 (a0 3),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bf2 : a8 (lz 512) (mz 512) a5 12 10 1 6 0x95272 [oW (a0 3) (nW 512 (a0 2)),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bf3 : a8 (lz 512) (mz 512) a5 12 10 1 6 0x94a72 [oW (a0 0) (nW 512 (a0 2)),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bf4 : a8 (lz 512) (mz 512) a5 12 10 1 7 0xa4671 [a0 0,a0 1,a0 2,a0 3,oW (a0 4) (nW 512 (a0 0)),a0 4,nW 512 (a0 0)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bf5 : a8 (lz 512) (mz 512) a5 12 10 1 6 0x9d272 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 2) (nW 512 (a0 3))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bf6 : a8 (lz 512) (mz 512) a5 12 10 1 6 0x94a72 [oW (a0 0) (nW 512 (a0 2)),a0 0,a0 1,a0 3,nW 512 (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bf7 : a8 (lz 512) (mz 512) a5 12 10 1 6 0xa5230 [a0 0,nW 512 (a0 4),a0 1,aW (a0 1) (nW 512 (a0 4)),a0 2,a0 3]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bf8 : a8 (lz 512) (mz 512) a5 12 10 1 6 0x8d272 [a0 0,a0 1,a0 3,nW 512 (a0 2),a0 4,aW (a0 3) (nW 512 (a0 2))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bf9 : a8 (lz 512) (mz 512) a5 12 10 1 6 0xa5270 [a0 0,nW 512 (a0 4),a0 1,a0 2,a0 3,aW (a0 3) (nW 512 (a0 4))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bg0 : a8 (lz 512) (mz 512) a5 12 10 1 7 0x85232 [a0 0,a0 1,a0 2,a0 3,nW 512 (a0 2),aW (a0 1) (nW 512 (a0 2)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bg1 : a8 (lz 512) (mz 512) a5 12 10 1 7 0x9d272 [a0 0,a0 1,a0 2,a0 3,nW 512 (a0 3),a0 4,aW (a0 2) (nW 512 (a0 3))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bg2 : a8 (lz 512) (mz 512) a5 12 10 1 6 0xa4672 [a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0),aW (a0 3) (nW 512 (a0 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bg3 : a8 (lz 512) (mz 512) a5 12 10 1 7 0xa4232 [a0 0,a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0),aW (a0 1) (nW 512 (a0 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bg4 : a8 (lz 512) (mz 512) a5 12 10 1 6 0x8d232 [a0 0,a0 1,a0 3,nW 512 (a0 2),aW (a0 1) (nW 512 (a0 2)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bg5 : a8 (lz 512) (mz 512) a5 12 10 1 7 0x95272 [oW (a0 2) (nW 512 (a0 3)),a0 0,a0 1,a0 2,a0 3,nW 512 (a0 3),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bg6 : a8 (lz 512) (mz 512) a5 12 10 1 6 0x9c672 [a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0),aW (a0 2) (nW 512 (a0 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bg7 : a8 (lz 512) (mz 512) a5 12 10 1 7 0x85272 [a0 0,a0 1,a0 2,a0 3,nW 512 (a0 2),a0 4,aW (a0 3) (nW 512 (a0 2))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bg8 : a8 (lz 512) (mz 512) a5 12 10 1 6 0xa5271 [a0 0,a0 1,a0 2,a0 3,oW (a0 4) (nW 512 (a0 3)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma an8 : a8 (lz 512) (mz 512) a5 12 10 1 6 0x8d232 [a0 0,a0 1,a0 2,a0 3,aW (a0 1) (nW 512 (a0 2)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma an9 : a8 (lz 512) (mz 512) a5 12 10 1 6 0xa4a72 [a0 0,a0 1,oW (a0 3) (nW 512 (a0 0)),a0 2,a0 3,a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ap0 : a8 (lz 512) (mz 512) a5 12 10 1 7 0xa4e72 [a0 0,a0 1,a0 2,a0 3,nW 512 (a0 3),aW (a0 0) (nW 512 (a0 3)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ap1 : a8 (lz 512) (mz 512) a5 12 10 1 6 0xa5270 [a0 0,a0 1,a0 2,a0 3,aW (a0 3) (nW 512 (a0 4)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ap2 : a8 (lz 512) (mz 512) a5 12 10 1 6 0xa4632 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 1) (nW 512 (a0 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ap3 : a8 (lz 512) (mz 512) a5 12 10 1 6 0xa4e72 [a0 0,a0 1,a0 2,a0 3,aW (a0 0) (nW 512 (a0 3)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ap4 : a8 (lz 512) (mz 512) a5 12 10 1 7 0xa5271 [a0 0,a0 1,a0 2,a0 3,oW (a0 4) (nW 512 (a0 3)),nW 512 (a0 3),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ap5 : a8 (lz 512) (mz 512) a5 12 10 1 6 0x95272 [oW (a0 2) (nW 512 (a0 3)),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ap6 : a8 (lz 512) (mz 512) a5 12 10 1 7 0xa4272 [a0 0,a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0),aW (a0 3) (nW 512 (a0 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ap7 : a8 (lz 512) (mz 512) a5 12 10 1 7 0x8d252 [a0 0,oW (a0 1) (nW 512 (a0 2)),a0 1,a0 2,a0 3,nW 512 (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ap8 : a8 (lz 512) (mz 512) a5 12 10 1 6 0xa4a71 [a0 0,a0 1,a0 2,a0 3,oW (a0 4) (nW 512 (a0 0)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ap9 : a8 (lz 512) (mz 512) a5 12 10 1 6 0x8ce72 [a0 0,a0 1,a0 3,nW 512 (a0 2),aW (a0 0) (nW 512 (a0 2)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aq0 : a8 (lz 512) (mz 512) a5 12 10 1 6 0x8d272 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 3) (nW 512 (a0 2))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aq1 : a8 (lz 512) (mz 512) a5 12 10 1 6 0xa5232 [a0 0,a0 1,a0 2,a0 3,aW (a0 1) (nW 512 (a0 3)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aq2 : a8 (lz 512) (mz 512) a5 12 10 1 6 0x94a72 [a0 0,a0 1,oW (a0 2) (nW 512 (a0 0)),a0 2,a0 3,a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aq3 : a8 (lz 512) (mz 512) a5 12 10 1 7 0xa4a72 [oW (a0 0) (nW 512 (a0 3)),a0 0,a0 1,a0 2,a0 3,nW 512 (a0 3),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aq4 : a8 (lz 512) (mz 512) a5 12 10 1 6 0xa4a52 [oW (a0 1) (nW 512 (a0 0)),a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aq5 : a8 (lz 512) (mz 512) a5 12 10 1 6 0x9d270 [a0 0,nW 512 (a0 4),a0 1,a0 2,aW (a0 2) (nW 512 (a0 4)),a0 3]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aq6 : a8 (lz 512) (mz 512) a5 12 10 1 6 0xa4e70 [a0 0,nW 512 (a0 4),aW (a0 0) (nW 512 (a0 4)),a0 1,a0 2,a0 3]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aq7 : a8 (lz 512) (mz 512) a5 12 10 1 6 0x9d232 [a0 0,a0 1,a0 2,a0 3,aW (a0 2) (nW 512 (a0 1)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aq8 : a8 (lz 512) (mz 512) a5 12 10 1 6 0x95252 [a0 0,oW (a0 1) (nW 512 (a0 2)),a0 1,a0 3,nW 512 (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aq9 : a8 (lz 512) (mz 512) a5 12 10 1 6 0xa5252 [a0 0,oW (a0 1) (nW 512 (a0 3)),a0 1,a0 2,nW 512 (a0 3),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ar0 : a8 (lz 512) (mz 512) a5 12 10 1 7 0x84e72 [a0 0,a0 1,a0 2,a0 3,nW 512 (a0 2),aW (a0 0) (nW 512 (a0 2)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ar1 : a8 (lz 512) (mz 512) a5 12 10 1 7 0x9c272 [a0 0,a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0),aW (a0 2) (nW 512 (a0 0))]=false:=by decide +kernel
def re : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,1,6,0xa5232,[a0 0,a0 1,a0 2,nW 512 (a0 3),aW (a0 1) (nW 512 (a0 3)),a0 4]),(10,1,6,0xa4a71,[a0 1,a0 2,a0 3,oW (a0 4) (nW 512 (a0 0)),a0 4,nW 512 (a0 0)]),(10,1,6,0x95272,[oW (a0 3) (nW 512 (a0 2)),a0 0,a0 1,a0 3,nW 512 (a0 2),a0 4]),(10,1,7,0x8ca72,[oW (a0 0) (nW 512 (a0 2)),a0 0,a0 1,a0 2,a0 3,nW 512 (a0 2),a0 4]),(10,1,7,0xa4672,[a0 0,a0 1,oW (a0 3) (nW 512 (a0 0)),a0 2,a0 3,a0 4,nW 512 (a0 0)]),(10,1,6,0xa4e72,[a0 0,a0 1,a0 2,nW 512 (a0 3),aW (a0 0) (nW 512 (a0 3)),a0 4]),(10,1,6,0xa4632,[a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0),aW (a0 1) (nW 512 (a0 0))]),(10,1,6,0x95272,[oW (a0 2) (nW 512 (a0 3)),a0 0,a0 1,a0 2,nW 512 (a0 3),a0 4]),(10,1,6,0xa5271,[a0 0,a0 1,a0 2,oW (a0 4) (nW 512 (a0 3)),nW 512 (a0 3),a0 4]),(10,1,6,0xa4a72,[a0 1,oW (a0 3) (nW 512 (a0 0)),a0 2,a0 3,a0 4,nW 512 (a0 0)]),(10,1,7,0xa5232,[a0 0,a0 1,a0 2,a0 3,nW 512 (a0 3),aW (a0 1) (nW 512 (a0 3)),a0 4]),(10,1,6,0x9d272,[a0 0,a0 1,a0 2,nW 512 (a0 3),a0 4,aW (a0 2) (nW 512 (a0 3))]),(10,1,7,0x8d272,[oW (a0 3) (nW 512 (a0 2)),a0 0,a0 1,a0 2,a0 3,nW 512 (a0 2),a0 4]),(10,1,7,0x94672,[a0 0,a0 1,oW (a0 2) (nW 512 (a0 0)),a0 2,a0 3,a0 4,nW 512 (a0 0)]),(10,1,6,0xa4a72,[oW (a0 0) (nW 512 (a0 3)),a0 0,a0 1,a0 2,nW 512 (a0 3),a0 4]),(10,1,6,0x95272,[oW (a0 3) (nW 512 (a0 2)),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,1,6,0x94a72,[oW (a0 0) (nW 512 (a0 2)),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,1,7,0xa4671,[a0 0,a0 1,a0 2,a0 3,oW (a0 4) (nW 512 (a0 0)),a0 4,nW 512 (a0 0)]),(10,1,6,0x9d272,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 2) (nW 512 (a0 3))]),(10,1,6,0x94a72,[oW (a0 0) (nW 512 (a0 2)),a0 0,a0 1,a0 3,nW 512 (a0 2),a0 4]),(10,1,6,0xa5230,[a0 0,nW 512 (a0 4),a0 1,aW (a0 1) (nW 512 (a0 4)),a0 2,a0 3]),(10,1,6,0x8d272,[a0 0,a0 1,a0 3,nW 512 (a0 2),a0 4,aW (a0 3) (nW 512 (a0 2))]),(10,1,6,0xa5270,[a0 0,nW 512 (a0 4),a0 1,a0 2,a0 3,aW (a0 3) (nW 512 (a0 4))]),(10,1,7,0x85232,[a0 0,a0 1,a0 2,a0 3,nW 512 (a0 2),aW (a0 1) (nW 512 (a0 2)),a0 4]),(10,1,7,0x9d272,[a0 0,a0 1,a0 2,a0 3,nW 512 (a0 3),a0 4,aW (a0 2) (nW 512 (a0 3))]),(10,1,6,0x94a72,[a0 1,oW (a0 2) (nW 512 (a0 0)),a0 2,a0 3,a0 4,nW 512 (a0 0)]),(10,1,6,0xa4672,[a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0),aW (a0 3) (nW 512 (a0 0))]),(10,1,7,0xa4232,[a0 0,a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0),aW (a0 1) (nW 512 (a0 0))]),(10,1,6,0x8d232,[a0 0,a0 1,a0 3,nW 512 (a0 2),aW (a0 1) (nW 512 (a0 2)),a0 4]),(10,1,7,0x95272,[oW (a0 2) (nW 512 (a0 3)),a0 0,a0 1,a0 2,a0 3,nW 512 (a0 3),a0 4]),(10,1,6,0x9c672,[a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0),aW (a0 2) (nW 512 (a0 0))]),(10,1,7,0x85272,[a0 0,a0 1,a0 2,a0 3,nW 512 (a0 2),a0 4,aW (a0 3) (nW 512 (a0 2))]),(10,1,6,0xa5271,[a0 0,a0 1,a0 2,a0 3,oW (a0 4) (nW 512 (a0 3)),a0 4]),(10,1,6,0x8d232,[a0 0,a0 1,a0 2,a0 3,aW (a0 1) (nW 512 (a0 2)),a0 4]),(10,1,6,0xa4a72,[a0 0,a0 1,oW (a0 3) (nW 512 (a0 0)),a0 2,a0 3,a0 4]),(10,1,7,0xa4e72,[a0 0,a0 1,a0 2,a0 3,nW 512 (a0 3),aW (a0 0) (nW 512 (a0 3)),a0 4]),(10,1,6,0xa5270,[a0 0,a0 1,a0 2,a0 3,aW (a0 3) (nW 512 (a0 4)),a0 4]),(10,1,6,0xa4632,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 1) (nW 512 (a0 0))]),(10,1,6,0xa4e72,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (nW 512 (a0 3)),a0 4]),(10,1,7,0xa5271,[a0 0,a0 1,a0 2,a0 3,oW (a0 4) (nW 512 (a0 3)),nW 512 (a0 3),a0 4]),(10,1,6,0x95272,[oW (a0 2) (nW 512 (a0 3)),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,1,7,0xa4272,[a0 0,a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0),aW (a0 3) (nW 512 (a0 0))]),(10,1,7,0x8d252,[a0 0,oW (a0 1) (nW 512 (a0 2)),a0 1,a0 2,a0 3,nW 512 (a0 2),a0 4]),(10,1,6,0xa4a71,[a0 0,a0 1,a0 2,a0 3,oW (a0 4) (nW 512 (a0 0)),a0 4]),(10,1,6,0x8ce72,[a0 0,a0 1,a0 3,nW 512 (a0 2),aW (a0 0) (nW 512 (a0 2)),a0 4]),(10,1,6,0x8d272,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 3) (nW 512 (a0 2))]),(10,1,6,0xa5232,[a0 0,a0 1,a0 2,a0 3,aW (a0 1) (nW 512 (a0 3)),a0 4]),(10,1,6,0x94a72,[a0 0,a0 1,oW (a0 2) (nW 512 (a0 0)),a0 2,a0 3,a0 4]),(10,1,7,0xa4a72,[oW (a0 0) (nW 512 (a0 3)),a0 0,a0 1,a0 2,a0 3,nW 512 (a0 3),a0 4]),(10,1,6,0xa4a52,[oW (a0 1) (nW 512 (a0 0)),a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0)]),(10,1,6,0x9d270,[a0 0,nW 512 (a0 4),a0 1,a0 2,aW (a0 2) (nW 512 (a0 4)),a0 3]),(10,1,6,0xa4e70,[a0 0,nW 512 (a0 4),aW (a0 0) (nW 512 (a0 4)),a0 1,a0 2,a0 3]),(10,1,6,0x9d232,[a0 0,a0 1,a0 2,a0 3,aW (a0 2) (nW 512 (a0 1)),a0 4]),(10,1,6,0x95252,[a0 0,oW (a0 1) (nW 512 (a0 2)),a0 1,a0 3,nW 512 (a0 2),a0 4]),(10,1,6,0xa5252,[a0 0,oW (a0 1) (nW 512 (a0 3)),a0 1,a0 2,nW 512 (a0 3),a0 4]),(10,1,7,0x84e72,[a0 0,a0 1,a0 2,a0 3,nW 512 (a0 2),aW (a0 0) (nW 512 (a0 2)),a0 4]),(10,1,7,0x9c272,[a0 0,a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0),aW (a0 2) (nW 512 (a0 0))])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zv : ∀ s∈re,a8 (lz 512) (mz 512) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[re,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · exact bf1
 · exact bf2
 · exact bf3
 · exact bf4
 · exact bf5
 · exact bf6
 · exact bf7
 · exact bf8
 · exact bf9
 · exact bg0
 · exact bg1
 · decide +kernel
 · exact bg2
 · exact bg3
 · exact bg4
 · exact bg5
 · exact bg6
 · exact bg7
 · exact bg8
 · exact an8
 · exact an9
 · exact ap0
 · exact ap1
 · exact ap2
 · exact ap3
 · exact ap4
 · exact ap5
 · exact ap6
 · exact ap7
 · exact ap8
 · exact ap9
 · exact aq0
 · exact aq1
 · exact aq2
 · exact aq3
 · exact aq4
 · exact aq5
 · exact aq6
 · exact aq7
 · exact aq8
 · exact aq9
 · exact ar0
 · exact ar1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma an1 : chk [] (pr cut1 512) 512 12 2 0x0 1=false:=by rw[<-a7,<-a9 (F:=a8 (lz 512) (mz 512) a5 12) zv];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ej : u5.all (okS cut1 512 12)=true:=by simp only[u5,C6,D3,okS,an1,C2,B7,C0]
def u6 : List (ℕ × ℕ × ℕ):=[(3,0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ar2 : a8 (lz 512) (mz 512) a5 12 10 2 6 0x94a72 [oW (a0 0) (nW 512 (a0 2)),a0 0,a0 1,a0 3,nW 512 (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ar3 : a8 (lz 512) (mz 512) a5 12 10 2 7 0x8ca72 [oW (a0 0) (nW 512 (a0 2)),a0 0,a0 1,a0 2,a0 3,nW 512 (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ar4 : a8 (lz 512) (mz 512) a5 12 10 2 6 0x8d232 [a0 0,a0 1,a0 2,a0 3,aW (a0 1) (nW 512 (a0 2)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ar5 : a8 (lz 512) (mz 512) a5 12 10 2 6 0xa4a12 [oW (a0 0) (nW 512 (a0 1)),a0 0,a0 2,a0 3,nW 512 (a0 1),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ar6 : a8 (lz 512) (mz 512) a5 12 10 2 6 0xa5232 [a0 0,a0 1,a0 2,a0 3,aW (a0 1) (nW 512 (a0 3)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ar7 : a8 (lz 512) (mz 512) a5 12 10 2 6 0xa5270 [a0 0,nW 512 (a0 4),a0 1,a0 2,a0 3,aW (a0 3) (nW 512 (a0 4))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ar8 : a8 (lz 512) (mz 512) a5 12 10 2 7 0xa4672 [a0 0,a0 1,oW (a0 3) (nW 512 (a0 0)),a0 2,a0 3,a0 4,nW 512 (a0 0)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ar9 : a8 (lz 512) (mz 512) a5 12 10 2 6 0x8ce72 [a0 0,a0 1,a0 3,nW 512 (a0 2),aW (a0 0) (nW 512 (a0 2)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma as0 : a8 (lz 512) (mz 512) a5 12 10 2 6 0x94a72 [a0 1,oW (a0 2) (nW 512 (a0 0)),a0 2,a0 3,a0 4,nW 512 (a0 0)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma as1 : a8 (lz 512) (mz 512) a5 12 10 2 6 0x8ce72 [a0 0,a0 1,a0 2,a0 3,aW (a0 0) (nW 512 (a0 2)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma as2 : a8 (lz 512) (mz 512) a5 12 10 2 6 0xa5230 [a0 0,a0 1,aW (a0 1) (nW 512 (a0 4)),a0 2,a0 3,a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma as3 : a8 (lz 512) (mz 512) a5 12 10 2 7 0xa4272 [a0 0,a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0),aW (a0 3) (nW 512 (a0 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma as4 : a8 (lz 512) (mz 512) a5 12 10 2 6 0x9d232 [a0 0,a0 1,a0 2,a0 3,aW (a0 2) (nW 512 (a0 1)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma as5 : a8 (lz 512) (mz 512) a5 12 10 2 6 0x94a72 [a0 0,a0 1,oW (a0 2) (nW 512 (a0 0)),a0 2,a0 3,a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma as6 : a8 (lz 512) (mz 512) a5 12 10 2 6 0x9d232 [a0 0,a0 2,a0 3,nW 512 (a0 1),aW (a0 2) (nW 512 (a0 1)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma as7 : a8 (lz 512) (mz 512) a5 12 10 2 6 0xa5270 [a0 0,a0 1,a0 2,a0 3,aW (a0 3) (nW 512 (a0 4)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma as8 : a8 (lz 512) (mz 512) a5 12 10 2 6 0xa5211 [a0 0,a0 2,a0 3,oW (a0 4) (nW 512 (a0 1)),nW 512 (a0 1),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma as9 : a8 (lz 512) (mz 512) a5 12 10 2 6 0xa5211 [a0 0,a0 1,a0 2,a0 3,oW (a0 4) (nW 512 (a0 1)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma at0 : a8 (lz 512) (mz 512) a5 12 10 2 6 0xa4a72 [oW (a0 0) (nW 512 (a0 3)),a0 0,a0 1,a0 2,nW 512 (a0 3),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma at1 : a8 (lz 512) (mz 512) a5 12 10 2 6 0xa4a72 [oW (a0 0) (nW 512 (a0 3)),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma at2 : a8 (lz 512) (mz 512) a5 12 10 2 6 0xa5212 [a0 0,oW (a0 3) (nW 512 (a0 1)),a0 2,a0 3,nW 512 (a0 1),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma at3 : a8 (lz 512) (mz 512) a5 12 10 2 6 0x95272 [oW (a0 2) (nW 512 (a0 3)),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma at4 : a8 (lz 512) (mz 512) a5 12 9 1 6 0x94a72 [a0 1,a0 3,oW (nW 512 (a0 0)) (nW 512 (a0 2)),nW 512 (a0 2),a0 4,nW 512 (a0 0)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma at5 : a8 (lz 512) (mz 512) a5 12 10 2 6 0x95252 [a0 0,oW (a0 1) (nW 512 (a0 2)),a0 1,a0 3,nW 512 (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma at6 : a8 (lz 512) (mz 512) a5 12 9 1 6 0x94a72 [a0 1,a0 3,oW (nW 512 (a0 0)) (nW 512 (a0 2)),nW 512 (a0 2),a0 4,nW 512 (a0 0)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma at7 : a8 (lz 512) (mz 512) a5 12 10 2 7 0x8d272 [oW (a0 3) (nW 512 (a0 2)),a0 0,a0 1,a0 2,a0 3,nW 512 (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma at8 : a8 (lz 512) (mz 512) a5 12 10 2 6 0x95272 [oW (a0 2) (nW 512 (a0 3)),a0 0,a0 1,a0 2,nW 512 (a0 3),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma at9 : a8 (lz 512) (mz 512) a5 12 9 1 6 0x94a72 [a0 1,a0 2,a0 3,oW (nW 512 (a0 0)) (nW 512 (a0 2)),a0 4,nW 512 (a0 0)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma au0 : a8 (lz 512) (mz 512) a5 12 10 2 6 0xa5212 [a0 0,a0 1,oW (a0 3) (nW 512 (a0 1)),a0 2,a0 3,a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma au1 : a8 (lz 512) (mz 512) a5 12 10 2 6 0x8d272 [a0 0,a0 1,a0 3,nW 512 (a0 2),a0 4,aW (a0 3) (nW 512 (a0 2))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma au2 : a8 (lz 512) (mz 512) a5 12 9 1 6 0x94a72 [a0 1,a0 2,a0 3,oW (nW 512 (a0 0)) (nW 512 (a0 2)),a0 4,nW 512 (a0 0)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma au3 : a8 (lz 512) (mz 512) a5 12 10 2 6 0xa4a71 [a0 0,a0 1,a0 2,a0 3,oW (a0 4) (nW 512 (a0 0)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma au4 : a8 (lz 512) (mz 512) a5 12 10 2 6 0xa4a52 [oW (a0 1) (nW 512 (a0 0)),a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma au5 : a8 (lz 512) (mz 512) a5 12 10 2 6 0xa4672 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 3) (nW 512 (a0 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma au6 : a8 (lz 512) (mz 512) a5 12 10 2 6 0x95212 [a0 0,oW (a0 2) (nW 512 (a0 1)),a0 2,a0 3,nW 512 (a0 1),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma au7 : a8 (lz 512) (mz 512) a5 12 10 2 7 0x9c272 [a0 0,a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0),aW (a0 2) (nW 512 (a0 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma au8 : a8 (lz 512) (mz 512) a5 12 10 2 6 0x95212 [a0 0,a0 1,oW (a0 2) (nW 512 (a0 1)),a0 2,a0 3,a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma au9 : a8 (lz 512) (mz 512) a5 12 10 2 7 0x85232 [a0 0,a0 1,a0 2,a0 3,nW 512 (a0 2),aW (a0 1) (nW 512 (a0 2)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma av0 : a8 (lz 512) (mz 512) a5 12 10 2 7 0x85272 [a0 0,a0 1,a0 2,a0 3,nW 512 (a0 2),a0 4,aW (a0 3) (nW 512 (a0 2))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma av1 : a8 (lz 512) (mz 512) a5 12 10 2 6 0xa4e32 [a0 0,a0 2,a0 3,nW 512 (a0 1),aW (a0 0) (nW 512 (a0 1)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma av2 : a8 (lz 512) (mz 512) a5 12 10 2 7 0x9d272 [a0 0,a0 1,a0 2,a0 3,nW 512 (a0 3),a0 4,aW (a0 2) (nW 512 (a0 3))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma av3 : a8 (lz 512) (mz 512) a5 12 9 1 6 0xa4632 [a0 0,a0 2,a0 3,nW 512 (a0 1),a0 4,aW (nW 512 (a0 0)) (nW 512 (a0 1))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma av4 : a8 (lz 512) (mz 512) a5 12 9 1 6 0xa4632 [a0 0,a0 2,a0 3,nW 512 (a0 1),a0 4,aW (nW 512 (a0 0)) (nW 512 (a0 1))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma av5 : a8 (lz 512) (mz 512) a5 12 10 2 6 0x8d272 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 3) (nW 512 (a0 2))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma av6 : a8 (lz 512) (mz 512) a5 12 10 2 6 0x95271 [a0 0,a0 1,a0 2,a0 3,oW (a0 4) (nW 512 (a0 2)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma av7 : a8 (lz 512) (mz 512) a5 12 10 2 7 0xa5232 [a0 0,a0 1,a0 2,a0 3,nW 512 (a0 3),aW (a0 1) (nW 512 (a0 3)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma av8 : a8 (lz 512) (mz 512) a5 12 10 2 6 0x9d270 [a0 0,nW 512 (a0 4),a0 1,a0 2,aW (a0 2) (nW 512 (a0 4)),a0 3]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma av9 : a8 (lz 512) (mz 512) a5 12 10 2 6 0xa4e32 [a0 0,a0 1,a0 2,a0 3,aW (a0 0) (nW 512 (a0 1)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aw0 : a8 (lz 512) (mz 512) a5 12 10 2 6 0xa4a52 [a0 0,oW (a0 1) (nW 512 (a0 0)),a0 1,a0 2,a0 3,a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aw1 : a8 (lz 512) (mz 512) a5 12 9 1 6 0xa4632 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 512 (a0 0)) (nW 512 (a0 1))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aw2 : a8 (lz 512) (mz 512) a5 12 9 1 6 0x94a72 [a0 0,a0 1,a0 3,oW (nW 512 (a0 0)) (nW 512 (a0 2)),nW 512 (a0 2),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aw3 : a8 (lz 512) (mz 512) a5 12 10 2 7 0xa4e12 [a0 0,a0 1,a0 2,a0 3,nW 512 (a0 1),aW (a0 0) (nW 512 (a0 1)),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aw4 : a8 (lz 512) (mz 512) a5 12 9 1 6 0xa4632 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 512 (a0 0)) (nW 512 (a0 1))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aw5 : a8 (lz 512) (mz 512) a5 12 9 1 6 0x94a72 [a0 0,a0 1,a0 3,oW (nW 512 (a0 0)) (nW 512 (a0 2)),nW 512 (a0 2),a0 4]=false:=by decide +kernel
def rf : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,2,6,0xa4632,[a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0),aW (a0 1) (nW 512 (a0 0))]),(10,2,6,0x95272,[oW (a0 3) (nW 512 (a0 2)),a0 0,a0 1,a0 3,nW 512 (a0 2),a0 4]),(10,2,6,0xa4a72,[a0 1,oW (a0 3) (nW 512 (a0 0)),a0 2,a0 3,a0 4,nW 512 (a0 0)]),(10,2,6,0x94a72,[oW (a0 0) (nW 512 (a0 2)),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,6,0xa4632,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 1) (nW 512 (a0 0))]),(10,2,6,0x95272,[oW (a0 3) (nW 512 (a0 2)),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,6,0x9d272,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 2) (nW 512 (a0 3))]),(10,2,6,0x9c672,[a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0),aW (a0 2) (nW 512 (a0 0))]),(10,2,6,0xa5232,[a0 0,a0 1,a0 2,nW 512 (a0 3),aW (a0 1) (nW 512 (a0 3)),a0 4]),(10,2,6,0x9d272,[a0 0,a0 1,a0 2,nW 512 (a0 3),a0 4,aW (a0 2) (nW 512 (a0 3))]),(10,2,6,0xa4e72,[a0 0,a0 1,a0 2,nW 512 (a0 3),aW (a0 0) (nW 512 (a0 3)),a0 4]),(10,2,6,0xa5230,[a0 0,nW 512 (a0 4),a0 1,aW (a0 1) (nW 512 (a0 4)),a0 2,a0 3]),(10,2,6,0xa5271,[a0 0,a0 1,a0 2,a0 3,oW (a0 4) (nW 512 (a0 3)),a0 4]),(10,2,6,0xa4a12,[oW (a0 0) (nW 512 (a0 1)),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,6,0xa5271,[a0 0,a0 1,a0 2,oW (a0 4) (nW 512 (a0 3)),nW 512 (a0 3),a0 4]),(10,2,7,0xa4232,[a0 0,a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0),aW (a0 1) (nW 512 (a0 0))]),(10,2,6,0x9c672,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 2) (nW 512 (a0 0))]),(10,2,7,0x94672,[a0 0,a0 1,oW (a0 2) (nW 512 (a0 0)),a0 2,a0 3,a0 4,nW 512 (a0 0)]),(10,2,6,0xa4e72,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (nW 512 (a0 3)),a0 4]),(10,2,6,0x8d232,[a0 0,a0 1,a0 3,nW 512 (a0 2),aW (a0 1) (nW 512 (a0 2)),a0 4]),(10,2,6,0xa4672,[a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0),aW (a0 3) (nW 512 (a0 0))]),(10,2,6,0xa4a71,[a0 1,a0 2,a0 3,oW (a0 4) (nW 512 (a0 0)),a0 4,nW 512 (a0 0)]),(10,2,6,0xa4a72,[a0 0,a0 1,oW (a0 3) (nW 512 (a0 0)),a0 2,a0 3,a0 4]),(10,2,6,0x94a72,[oW (a0 0) (nW 512 (a0 2)),a0 0,a0 1,a0 3,nW 512 (a0 2),a0 4]),(10,2,7,0x8ca72,[oW (a0 0) (nW 512 (a0 2)),a0 0,a0 1,a0 2,a0 3,nW 512 (a0 2),a0 4]),(10,2,6,0x8d232,[a0 0,a0 1,a0 2,a0 3,aW (a0 1) (nW 512 (a0 2)),a0 4]),(10,2,6,0xa4a12,[oW (a0 0) (nW 512 (a0 1)),a0 0,a0 2,a0 3,nW 512 (a0 1),a0 4]),(10,2,6,0xa5232,[a0 0,a0 1,a0 2,a0 3,aW (a0 1) (nW 512 (a0 3)),a0 4]),(10,2,6,0xa5270,[a0 0,nW 512 (a0 4),a0 1,a0 2,a0 3,aW (a0 3) (nW 512 (a0 4))]),(10,2,7,0xa4672,[a0 0,a0 1,oW (a0 3) (nW 512 (a0 0)),a0 2,a0 3,a0 4,nW 512 (a0 0)]),(10,2,6,0x8ce72,[a0 0,a0 1,a0 3,nW 512 (a0 2),aW (a0 0) (nW 512 (a0 2)),a0 4]),(10,2,6,0x94a72,[a0 1,oW (a0 2) (nW 512 (a0 0)),a0 2,a0 3,a0 4,nW 512 (a0 0)]),(10,2,6,0x8ce72,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (nW 512 (a0 2)),a0 4]),(10,2,6,0xa5230,[a0 0,a0 1,aW (a0 1) (nW 512 (a0 4)),a0 2,a0 3,a0 4]),(10,2,7,0xa4272,[a0 0,a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0),aW (a0 3) (nW 512 (a0 0))]),(10,2,6,0x9d232,[a0 0,a0 1,a0 2,a0 3,aW (a0 2) (nW 512 (a0 1)),a0 4]),(10,2,6,0x94a72,[a0 0,a0 1,oW (a0 2) (nW 512 (a0 0)),a0 2,a0 3,a0 4]),(10,2,6,0x9d232,[a0 0,a0 2,a0 3,nW 512 (a0 1),aW (a0 2) (nW 512 (a0 1)),a0 4]),(10,2,6,0xa5270,[a0 0,a0 1,a0 2,a0 3,aW (a0 3) (nW 512 (a0 4)),a0 4]),(10,2,6,0xa5211,[a0 0,a0 2,a0 3,oW (a0 4) (nW 512 (a0 1)),nW 512 (a0 1),a0 4]),(10,2,6,0xa5211,[a0 0,a0 1,a0 2,a0 3,oW (a0 4) (nW 512 (a0 1)),a0 4]),(10,2,6,0xa4a72,[oW (a0 0) (nW 512 (a0 3)),a0 0,a0 1,a0 2,nW 512 (a0 3),a0 4]),(10,2,6,0xa4a72,[oW (a0 0) (nW 512 (a0 3)),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,6,0xa5212,[a0 0,oW (a0 3) (nW 512 (a0 1)),a0 2,a0 3,nW 512 (a0 1),a0 4]),(10,2,6,0x95252,[a0 0,oW (a0 1) (nW 512 (a0 2)),a0 1,a0 2,a0 3,a0 4]),(10,2,6,0x95272,[oW (a0 2) (nW 512 (a0 3)),a0 0,a0 1,a0 2,a0 3,a0 4]),(9,1,6,0x94a72,[a0 1,a0 3,oW (nW 512 (a0 0)) (nW 512 (a0 2)),nW 512 (a0 2),a0 4,nW 512 (a0 0)]),(10,2,6,0x95252,[a0 0,oW (a0 1) (nW 512 (a0 2)),a0 1,a0 3,nW 512 (a0 2),a0 4]),(9,1,6,0x94a72,[a0 1,a0 3,oW (nW 512 (a0 0)) (nW 512 (a0 2)),nW 512 (a0 2),a0 4,nW 512 (a0 0)]),(10,2,7,0x8d272,[oW (a0 3) (nW 512 (a0 2)),a0 0,a0 1,a0 2,a0 3,nW 512 (a0 2),a0 4]),(10,2,6,0x95272,[oW (a0 2) (nW 512 (a0 3)),a0 0,a0 1,a0 2,nW 512 (a0 3),a0 4]),(9,1,6,0x94a72,[a0 1,a0 2,a0 3,oW (nW 512 (a0 0)) (nW 512 (a0 2)),a0 4,nW 512 (a0 0)]),(10,2,6,0xa5212,[a0 0,a0 1,oW (a0 3) (nW 512 (a0 1)),a0 2,a0 3,a0 4]),(10,2,6,0x8d272,[a0 0,a0 1,a0 3,nW 512 (a0 2),a0 4,aW (a0 3) (nW 512 (a0 2))]),(9,1,6,0x94a72,[a0 1,a0 2,a0 3,oW (nW 512 (a0 0)) (nW 512 (a0 2)),a0 4,nW 512 (a0 0)]),(10,2,6,0xa4a71,[a0 0,a0 1,a0 2,a0 3,oW (a0 4) (nW 512 (a0 0)),a0 4]),(10,2,6,0xa4a52,[oW (a0 1) (nW 512 (a0 0)),a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0)]),(10,2,6,0xa4672,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 3) (nW 512 (a0 0))]),(10,2,6,0x95212,[a0 0,oW (a0 2) (nW 512 (a0 1)),a0 2,a0 3,nW 512 (a0 1),a0 4]),(10,2,7,0x9c272,[a0 0,a0 1,a0 2,a0 3,a0 4,nW 512 (a0 0),aW (a0 2) (nW 512 (a0 0))]),(10,2,6,0x95212,[a0 0,a0 1,oW (a0 2) (nW 512 (a0 1)),a0 2,a0 3,a0 4]),(10,2,7,0x85232,[a0 0,a0 1,a0 2,a0 3,nW 512 (a0 2),aW (a0 1) (nW 512 (a0 2)),a0 4]),(10,2,7,0x85272,[a0 0,a0 1,a0 2,a0 3,nW 512 (a0 2),a0 4,aW (a0 3) (nW 512 (a0 2))]),(10,2,6,0xa4e32,[a0 0,a0 2,a0 3,nW 512 (a0 1),aW (a0 0) (nW 512 (a0 1)),a0 4]),(10,2,7,0x9d272,[a0 0,a0 1,a0 2,a0 3,nW 512 (a0 3),a0 4,aW (a0 2) (nW 512 (a0 3))]),(9,1,6,0xa4632,[a0 0,a0 2,a0 3,nW 512 (a0 1),a0 4,aW (nW 512 (a0 0)) (nW 512 (a0 1))]),(9,1,6,0xa4632,[a0 0,a0 2,a0 3,nW 512 (a0 1),a0 4,aW (nW 512 (a0 0)) (nW 512 (a0 1))]),(10,2,6,0x8d272,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 3) (nW 512 (a0 2))]),(10,2,6,0x95271,[a0 0,a0 1,a0 2,a0 3,oW (a0 4) (nW 512 (a0 2)),a0 4]),(10,2,7,0xa5232,[a0 0,a0 1,a0 2,a0 3,nW 512 (a0 3),aW (a0 1) (nW 512 (a0 3)),a0 4]),(10,2,6,0x9d270,[a0 0,nW 512 (a0 4),a0 1,a0 2,aW (a0 2) (nW 512 (a0 4)),a0 3]),(10,2,6,0xa4e32,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (nW 512 (a0 1)),a0 4]),(10,2,6,0xa4a52,[a0 0,oW (a0 1) (nW 512 (a0 0)),a0 1,a0 2,a0 3,a0 4]),(9,1,6,0xa4632,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 512 (a0 0)) (nW 512 (a0 1))]),(9,1,6,0x94a72,[a0 0,a0 1,a0 3,oW (nW 512 (a0 0)) (nW 512 (a0 2)),nW 512 (a0 2),a0 4]),(10,2,7,0xa4e12,[a0 0,a0 1,a0 2,a0 3,nW 512 (a0 1),aW (a0 0) (nW 512 (a0 1)),a0 4]),(9,1,6,0xa4632,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (nW 512 (a0 0)) (nW 512 (a0 1))]),(9,1,6,0x94a72,[a0 0,a0 1,a0 3,oW (nW 512 (a0 0)) (nW 512 (a0 2)),nW 512 (a0 2),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zw : ∀ s∈rf,a8 (lz 512) (mz 512) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[rf,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · exact ar2
 · exact ar3
 · exact ar4
 · exact ar5
 · exact ar6
 · exact ar7
 · exact ar8
 · exact ar9
 · exact as0
 · exact as1
 · exact as2
 · exact as3
 · exact as4
 · exact as5
 · exact as6
 · exact as7
 · exact as8
 · exact as9
 · exact at0
 · exact at1
 · exact at2
 · decide +kernel
 · exact at3
 · exact at4
 · exact at5
 · exact at6
 · exact at7
 · exact at8
 · exact at9
 · exact au0
 · exact au1
 · exact au2
 · exact au3
 · exact au4
 · exact au5
 · exact au6
 · exact au7
 · exact au8
 · exact au9
 · exact av0
 · exact av1
 · exact av2
 · exact av3
 · exact av4
 · exact av5
 · exact av6
 · exact av7
 · exact av8
 · exact av9
 · exact aw0
 · exact aw1
 · exact aw2
 · exact aw3
 · exact aw4
 · exact aw5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ag9 : chk [] (pr cut1 512) 512 12 3 0x0 1=false:=by rw[<-a7,<-a9 (F:=a8 (lz 512) (mz 512) a5 12) zw];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ek : u6.all (okS cut1 512 12)=true:=by simp only[u6,C6,D3,okS,ag9,C2,B7,C0]
def u7 : List (ℕ × ℕ × ℕ):=[(1,0x20,0)]
def sf : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,1,7,0x94a52,[oW (a0 0) (a0 1),a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]),(10,1,6,0x95271,[a0 0,a0 1,oW (a0 3) (a0 4),oW (a0 2) (a0 3),a0 2,a0 4]),(10,1,7,0x94a72,[oW (a0 0) (a0 3),a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]),(10,1,7,0x95271,[a0 0,a0 1,oW (a0 3) (a0 4),oW (a0 2) (a0 3),a0 2,a0 3,a0 4]),(10,1,7,0x95252,[a0 0,oW (a0 1) (a0 3),a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac2 : ∀ s∈sf,a6 (lz 512) (mz 512) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[sf,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
def se : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,1,6,0x94e72,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (oW (a0 2) (a0 3)),a0 4]),(10,1,7,0x8ce72,[a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,aW (a0 0) (oW (a0 2) (a0 3)),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac1 : ∀ s∈se,a8 (lz 512) (mz 512) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[se,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl
 · decide +kernel
 · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aw6 : a6 (lz 512) (mz 512) a5 12 (11+1) 11 1 6 0x95272 [a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]=false:=by rw[b8,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 11) ac2,<-a9 (F:=a8 (lz 512) (mz 512) a5 12) ac1];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aw8 : a6 (lz 512) (mz 512) a5 12 11 10 1 7 0x8d252 [a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,aW (a0 2) (a0 3),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aw9 : a6 (lz 512) (mz 512) a5 12 11 10 1 7 0x8d272 [a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,aW (a0 2) (a0 3),a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ax0 : a6 (lz 512) (mz 512) a5 12 11 10 1 6 0x95272 [a0 0,a0 1,oW (a0 2) (a0 3),a0 3,aW (a0 2) (a0 3),a0 4]=false:=by decide +kernel
def sg : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,1,7,0x9ca52,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,aW (a0 2) (a0 3),a0 4]),(10,1,7,0x8d252,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,aW (a0 2) (a0 3),a0 4]),(10,1,7,0x8d272,[a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,aW (a0 2) (a0 3),a0 4]),(10,1,6,0x95272,[a0 0,a0 1,oW (a0 2) (a0 3),a0 3,aW (a0 2) (a0 3),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac3 : ∀ s∈sg,a6 (lz 512) (mz 512) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[sg,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · decide +kernel
 · exact aw8
 · exact aw9
 · exact ax0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aw7 : a6 (lz 512) (mz 512) a5 12 (11+1) 11 1 6 0x9d272 [a0 0,a0 1,a0 2,a0 3,aW (a0 2) (a0 3),a0 4]=false:=by rw[b8,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 11) ac3];decide +kernel
def rg : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,1,6,0x95272,[a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]),(11,1,6,0x9d272,[a0 0,a0 1,a0 2,a0 3,aW (a0 2) (a0 3),a0 4])]
lemma zy : ∀ s∈rg,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[rg,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl
 · exact aw6
 · exact aw7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ah0 : chk [] (pr cut1 512) 512 12 1 0x20 0=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) zy];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma el : u7.all (okS cut1 512 12)=true:=by simp only[u7,C6,D3,okS,ah0,C2,B7,C0]
def u8 : List (ℕ × ℕ × ℕ):=[(3,0x1ee7a7fd5,0)]
def si : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,3,6,0x9ca52,[oW (a0 0) (a0 1),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,3,6,0x94e52,[a0 0,oW (a0 1) (a0 2),a0 1,a0 3,aW (a0 0) (a0 2),a0 4]),(10,3,6,0x9ca72,[oW (a0 0) (a0 3),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,3,7,0x9ca72,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 3),aW (a0 0) (a0 2),a0 4]),(10,3,7,0x9c652,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,3,7,0x8ce52,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,3,7,0x9ce52,[a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,3,7,0x9ce51,[a0 0,oW (a0 1) (a0 4),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,3,7,0x94e72,[a0 0,a0 1,a0 2,a0 3,aW (a0 2) (a0 3),aW (a0 0) (a0 2),a0 4]),(10,3,7,0x9ce71,[a0 0,a0 1,oW (a0 3) (a0 4),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,3,7,0x9c672,[oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,3,6,0x94672,[oW (a0 0) (a0 2),a0 0,a0 1,a0 3,aW (a0 0) (a0 2),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac5 : ∀ s∈si,a6 (lz 512) (mz 512) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[si,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
def sh : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,3,6,0x9ce72,[a0 0,oW (a0 1) (aW (a0 0) (a0 2)),a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,3,7,0x9ce52,[a0 0,oW (a0 1) (aW (a0 0) (a0 2)),a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]),(10,3,7,0x9ce72,[a0 0,a0 1,a0 2,oW (a0 3) (aW (a0 0) (a0 2)),a0 3,aW (a0 0) (a0 2),a0 4]),(10,3,6,0x9ce72,[a0 0,a0 1,a0 2,oW (a0 3) (aW (a0 0) (a0 2)),a0 3,a0 4]),(9,2,6,0x9ce52,[a0 0,a0 2,a0 3,xl (aW (a0 0) (a0 2)),aW (a0 1) (nW 512 (aW (a0 0) (a0 2))),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac4 : ∀ s∈sh,a8 (lz 512) (mz 512) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[sh,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ax1 : a6 (lz 512) (mz 512) a5 12 (11+1) 11 3 6 0x9ce72 [a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4]=false:=by rw[b8,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 11) ac5,<-a9 (F:=a8 (lz 512) (mz 512) a5 12) ac4];decide +kernel
def rh : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,3,6,0x9ce72,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4])]
lemma zz : ∀ s∈rh,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[rh,A3,A1,A4,B6] at hs;subst hs;exact ax1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ah1 : chk [] (pr cut1 512) 512 12 3 0x1ee7a7fd5 0=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) zz];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma em : u8.all (okS cut1 512 12)=true:=by simp only[u8,C6,D3,okS,ah1,C2,B7,C0]
def u9 : List (ℕ × ℕ × ℕ):=[(1,0x40000,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ax3 : a6 (lz 512) (mz 512) a5 12 11 10 1 7 0x94672 [oW (a0 0) (a0 2),a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 3),a0 4]=false:=by decide +kernel
def sk : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,1,7,0x94e52,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,aW (a0 0) (a0 3),a0 4]),(10,1,7,0xa4652,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 3),a0 4]),(10,1,7,0x94e72,[a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,aW (a0 0) (a0 3),a0 4]),(10,1,6,0xa4e71,[a0 0,a0 1,oW (a0 3) (a0 4),a0 2,aW (a0 0) (a0 3),a0 4]),(10,1,7,0xa4672,[oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 3),a0 4]),(10,1,7,0xa4e52,[a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,aW (a0 0) (a0 3),a0 4]),(10,1,7,0x94672,[oW (a0 0) (a0 2),a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 3),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac7 : ∀ s∈sk,a6 (lz 512) (mz 512) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[sk,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · exact ax3
def sj : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,1,6,0xa4e72,[a0 0,oW (a0 1) (aW (a0 0) (a0 3)),a0 2,a0 3,aW (a0 0) (a0 3),a0 4]),(10,1,5,0xa4e72,[a0 0,oW (a0 1) (aW (a0 0) (a0 3)),a0 2,a0 3,a0 4]),(10,1,7,0x94e72,[a0 0,a0 1,oW (a0 2) (aW (a0 0) (a0 3)),a0 2,a0 3,aW (a0 0) (a0 3),a0 4]),(10,1,7,0xa4e52,[a0 0,oW (a0 1) (aW (a0 0) (a0 3)),a0 1,a0 2,a0 3,aW (a0 0) (a0 3),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac6 : ∀ s∈sj,a8 (lz 512) (mz 512) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[sj,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ax2 : a6 (lz 512) (mz 512) a5 12 (11+1) 11 1 6 0xa4e72 [a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 3),a0 4]=false:=by rw[b8,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 11) ac7,<-a9 (F:=a8 (lz 512) (mz 512) a5 12) ac6];decide +kernel
def ri : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,1,6,0xa4e72,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 3),a0 4])]
lemma aa0 : ∀ s∈ri,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[ri,A3,A1,A4,B6] at hs;subst hs;exact ax2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ah2 : chk [] (pr cut1 512) 512 12 1 0x40000 0=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) aa0];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma en : u9.all (okS cut1 512 12)=true:=by simp only[u9,C6,D3,okS,ah2,C2,B7,C0]
def v0 : List (ℕ × ℕ × ℕ):=[(1,0x800000,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ax5 : a6 (lz 512) (mz 512) a5 12 11 10 1 6 0x94a52 [oW (a0 0) (a0 1),a0 0,oW (a0 1) (a0 2),a0 2,a0 3,a0 4]=false:=by decide +kernel
def ss : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,1,6,0x94a52,[oW (a0 0) (a0 1),a0 0,oW (a0 1) (a0 2),a0 2,a0 3,a0 4]),(10,1,7,0x94a32,[oW (a0 0) (a0 1),a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]),(10,1,7,0x94a52,[oW (a0 0) (a0 3),a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac9 : ∀ s∈ss,a6 (lz 512) (mz 512) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[ss,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl
 · exact ax5
 · decide +kernel
 · decide +kernel
def sq : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,1,7,0x8ce52,[a0 0,oW (a0 1) (a0 2),aW (a0 0) (oW (a0 1) (a0 2)),a0 1,a0 2,a0 3,a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac8 : ∀ s∈sq,a8 (lz 512) (mz 512) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[sq,A3,A1,A4,B6] at hs;subst hs;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ax4 : a6 (lz 512) (mz 512) a5 12 (11+1) 11 1 6 0x95252 [a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]=false:=by rw[b8,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 11) ac9,<-a9 (F:=a8 (lz 512) (mz 512) a5 12) ac8];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ax6 : a6 (lz 512) (mz 512) a5 12 12 11 1 6 0x9d232 [a0 0,a0 1,a0 2,a0 3,aW (a0 1) (a0 2),a0 4]=false:=by decide +kernel
def rj : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,1,6,0x95252,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]),(11,1,6,0x9d232,[a0 0,a0 1,a0 2,a0 3,aW (a0 1) (a0 2),a0 4])]
lemma aa1 : ∀ s∈rj,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[rj,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl
 · exact ax4
 · exact ax6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ah3 : chk [] (pr cut1 512) 512 12 1 0x800000 0=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) aa1];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma er : v0.all (okS cut1 512 12)=true:=by simp only[v0,C6,D3,okS,ah3,C2,B7,C0]
def v5 : List (ℕ × ℕ × ℕ):=[(2,0x20,0)]
def sv : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,2,7,0x94a52,[oW (a0 0) (a0 1),a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]),(10,2,6,0x95271,[a0 0,a0 1,oW (a0 3) (a0 4),oW (a0 2) (a0 3),a0 2,a0 4]),(10,2,7,0x94a72,[oW (a0 0) (a0 3),a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]),(10,2,7,0x95271,[a0 0,a0 1,oW (a0 3) (a0 4),oW (a0 2) (a0 3),a0 2,a0 3,a0 4]),(10,2,7,0x95252,[a0 0,oW (a0 1) (a0 3),a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]),(10,2,7,0x85252,[a0 0,oW (a0 1) (a0 2),a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad1 : ∀ s∈sv,a6 (lz 512) (mz 512) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[sv,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
def su : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,2,6,0x94e72,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (oW (a0 2) (a0 3)),a0 4]),(10,2,7,0x8ce72,[a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,aW (a0 0) (oW (a0 2) (a0 3)),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad0 : ∀ s∈su,a8 (lz 512) (mz 512) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[su,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl
 · decide +kernel
 · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ax7 : a6 (lz 512) (mz 512) a5 12 (11+1) 11 2 6 0x95272 [a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]=false:=by rw[b8,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 11) ad1,<-a9 (F:=a8 (lz 512) (mz 512) a5 12) ad0];decide +kernel
def sw : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,2,7,0x9ca52,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,aW (a0 2) (a0 3),a0 4]),(10,2,7,0x8d252,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,aW (a0 2) (a0 3),a0 4]),(10,2,6,0x8d272,[a0 0,a0 1,oW (a0 2) (a0 3),a0 2,aW (a0 2) (a0 3),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad2 : ∀ s∈sw,a6 (lz 512) (mz 512) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[sw,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ax8 : a6 (lz 512) (mz 512) a5 12 (11+1) 11 2 6 0x9d272 [a0 0,a0 1,a0 2,a0 3,aW (a0 2) (a0 3),a0 4]=false:=by rw[b8,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 11) ad2];decide +kernel
def rk : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,2,6,0x95272,[a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]),(11,2,6,0x9d272,[a0 0,a0 1,a0 2,a0 3,aW (a0 2) (a0 3),a0 4])]
lemma aa2 : ∀ s∈rk,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[rk,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl
 · exact ax7
 · exact ax8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ah4 : chk [] (pr cut1 512) 512 12 2 0x20 0=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) aa2];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma es : v5.all (okS cut1 512 12)=true:=by simp only[v5,C6,D3,okS,ah4,C2,B7,C0]
def v6 : List (ℕ × ℕ × ℕ):=[(1,0x1000000,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ay0 : a6 (lz 512) (mz 512) a5 12 11 10 1 7 0x9ce32 [a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),aW (a0 1) (a0 3),a0 4]=false:=by decide +kernel
def sy : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,1,7,0x9ce32,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),aW (a0 1) (a0 3),a0 4]),(10,1,7,0x95232,[a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,aW (a0 1) (a0 3),a0 4]),(10,1,6,0xa4e32,[a0 0,a0 1,a0 2,aW (a0 0) (a0 3),aW (a0 1) (a0 3),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad4 : ∀ s∈sy,a6 (lz 512) (mz 512) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[sy,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl
 · exact ay0
 · decide +kernel
 · decide +kernel
def sx : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,1,6,0xa4a32,[oW (a0 0) (aW (a0 1) (a0 3)),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,1,7,0xa4a12,[oW (a0 0) (aW (a0 1) (a0 3)),a0 0,a0 1,a0 2,a0 3,aW (a0 1) (a0 3),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad3 : ∀ s∈sx,a8 (lz 512) (mz 512) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[sx,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl
 · decide +kernel
 · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ax9 : a6 (lz 512) (mz 512) a5 12 (11+1) 11 1 6 0xa5232 [a0 0,a0 1,a0 2,a0 3,aW (a0 1) (a0 3),a0 4]=false:=by rw[b8,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 11) ad4,<-a9 (F:=a8 (lz 512) (mz 512) a5 12) ad3];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ay1 : a6 (lz 512) (mz 512) a5 12 12 11 1 6 0xa5252 [a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4]=false:=by decide +kernel
def rl : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,1,6,0xa5232,[a0 0,a0 1,a0 2,a0 3,aW (a0 1) (a0 3),a0 4]),(11,1,6,0xa5252,[a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4])]
lemma aa3 : ∀ s∈rl,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[rl,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl
 · exact ax9
 · exact ay1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ah5 : chk [] (pr cut1 512) 512 12 1 0x1000000 0=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) aa3];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma et : v6.all (okS cut1 512 12)=true:=by simp only[v6,C6,D3,okS,ah5,C2,B7,C0]
def p6 : List (ℕ × ℕ × ℕ):=[(2,0x8,0)]
def sz : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,2,7,0xa4652,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,aW (a0 3) (oW (a0 0) (a0 1)),a0 4]),(10,2,6,0xa4651,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,aW (a0 4) (oW (a0 0) (a0 1))]),(10,2,6,0xa4652,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,aW (a0 3) (oW (a0 0) (a0 1)),a0 4]),(10,2,7,0x9c652,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,aW (a0 2) (oW (a0 0) (a0 1)),a0 3,a0 4]),(10,2,7,0x94252,[oW (a0 2) (oW (a0 0) (a0 1)),oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,5,0xa4a52,[a0 0,a0 1,a0 2,aW (a0 3) (oW (a0 0) (a0 1)),a0 4]),(10,2,6,0x94652,[oW (a0 2) (oW (a0 0) (a0 1)),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,6,0xa4a52,[a0 0,a0 1,a0 2,a0 3,aW (a0 3) (oW (a0 0) (a0 1)),a0 4]),(10,2,6,0x9ca52,[a0 0,a0 1,a0 2,aW (a0 2) (oW (a0 0) (a0 1)),a0 3,a0 4]),(10,2,7,0xa4650,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 4) (oW (a0 0) (a0 1))])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad5 : ∀ s∈sz,a8 (lz 512) (mz 512) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[sz,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ay2 : a6 (lz 512) (mz 512) a5 12 (11+1) 11 2 6 0xa4a52 [oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by rw[b8,<-a9 (F:=a8 (lz 512) (mz 512) a5 12) ad5];decide +kernel
def rn : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,2,6,0xa4a52,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4])]
lemma aa4 : ∀ s∈rn,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[rn,A3,A1,A4,B6] at hs;subst hs;exact ay2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ah6 : chk [] (pr cut1 512) 512 12 2 0x8 0=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) aa4];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ce : p6.all (okS cut1 512 12)=true:=by simp only[p6,C6,D3,okS,ah6,C2,B7,C0]
def p7 : List (ℕ × ℕ × ℕ):=[(2,0x800000,0)]
def tc : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,2,6,0x94a52,[oW (a0 0) (a0 1),a0 0,oW (a0 1) (a0 2),a0 2,a0 3,a0 4]),(10,2,7,0x94a32,[oW (a0 0) (a0 1),a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]),(10,2,7,0x94a51,[oW (a0 0) (a0 4),a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad7 : ∀ s∈tc,a6 (lz 512) (mz 512) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[tc,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
def ta : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,2,6,0x8d251,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,aW (a0 4) (oW (a0 1) (a0 2))]),(10,2,7,0x8ce52,[a0 0,oW (a0 1) (a0 2),aW (a0 0) (oW (a0 1) (a0 2)),a0 1,a0 2,a0 3,a0 4]),(10,2,7,0x8d252,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,aW (a0 3) (oW (a0 1) (a0 2)),a0 4]),(10,2,6,0x8ca52,[oW (a0 0) (oW (a0 1) (a0 2)),a0 0,a0 1,a0 2,a0 3,a0 4]),(10,2,7,0x8d250,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4,aW (a0 4) (oW (a0 1) (a0 2))]),(10,2,5,0x95251,[a0 0,a0 1,a0 2,a0 3,aW (a0 4) (oW (a0 1) (a0 2))])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad6 : ∀ s∈ta,a8 (lz 512) (mz 512) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[ta,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ay5 : a6 (lz 512) (mz 512) a5 12 (11+1) 11 2 6 0x95252 [a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]=false:=by rw[b8,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 11) ad7,<-a9 (F:=a8 (lz 512) (mz 512) a5 12) ad6];decide +kernel
def rp : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,2,6,0x95252,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4])]
lemma aa5 : ∀ s∈rp,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[rp,A3,A1,A4,B6] at hs;subst hs;exact ay5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ah7 : chk [] (pr cut1 512) 512 12 2 0x800000 0=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) aa5];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cf : p7.all (okS cut1 512 12)=true:=by simp only[p7,C6,D3,okS,ah7,C2,B7,C0]
def p8 : List (ℕ × ℕ × ℕ):=[(2,0x40000,0)]
def te : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,2,7,0x94e52,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,aW (a0 0) (a0 3),a0 4]),(10,2,7,0xa4652,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 3),a0 4]),(10,2,7,0xa4672,[oW (a0 0) (a0 3),a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 3),a0 4]),(10,2,7,0xa4e52,[a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,aW (a0 0) (a0 3),a0 4]),(10,2,7,0x94e72,[a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,aW (a0 0) (a0 3),a0 4]),(10,2,7,0x94672,[oW (a0 0) (a0 2),a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 3),a0 4]),(10,2,6,0xa4e71,[a0 0,a0 1,oW (a0 3) (a0 4),a0 2,aW (a0 0) (a0 3),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad9 : ∀ s∈te,a6 (lz 512) (mz 512) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[te,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
def td : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,2,6,0xa4e72,[a0 0,oW (a0 1) (aW (a0 0) (a0 3)),a0 2,a0 3,aW (a0 0) (a0 3),a0 4]),(10,2,5,0xa4e72,[a0 0,oW (a0 1) (aW (a0 0) (a0 3)),a0 2,a0 3,a0 4]),(10,2,7,0xa4e52,[a0 0,oW (a0 1) (aW (a0 0) (a0 3)),a0 1,a0 2,a0 3,aW (a0 0) (a0 3),a0 4]),(10,2,7,0x94e72,[a0 0,a0 1,oW (a0 2) (aW (a0 0) (a0 3)),a0 2,a0 3,aW (a0 0) (a0 3),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad8 : ∀ s∈td,a8 (lz 512) (mz 512) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[td,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ay6 : a6 (lz 512) (mz 512) a5 12 (11+1) 11 2 6 0xa4e72 [a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 3),a0 4]=false:=by rw[b8,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 11) ad9,<-a9 (F:=a8 (lz 512) (mz 512) a5 12) ad8];decide +kernel
def rq : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,2,6,0xa4e72,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 3),a0 4])]
lemma aa6 : ∀ s∈rq,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[rq,A3,A1,A4,B6] at hs;subst hs;exact ay6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ah8 : chk [] (pr cut1 512) 512 12 2 0x40000 0=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) aa6];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cg : p8.all (okS cut1 512 12)=true:=by simp only[p8,C6,D3,okS,ah8,C2,B7,C0]
def p9 : List (ℕ × ℕ × ℕ):=[(1,0x10000,0)]
def th : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,1,7,0x95251,[a0 0,oW (a0 1) (a0 2),a0 1,oW (a0 3) (a0 4),a0 2,a0 3,a0 4]),(10,1,7,0xa4a51,[oW (a0 0) (a0 1),a0 0,a0 1,oW (a0 3) (a0 4),a0 2,a0 3,a0 4]),(10,1,6,0xa5251,[a0 0,oW (a0 1) (a0 3),a0 1,oW (a0 3) (a0 4),a0 2,a0 4]),(10,1,7,0xa5251,[a0 0,oW (a0 1) (a0 3),a0 1,oW (a0 3) (a0 4),a0 2,a0 3,a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ae1 : ∀ s∈th,a6 (lz 512) (mz 512) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[th,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
def tg : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,1,6,0xa5231,[a0 0,a0 1,a0 2,a0 3,aW (a0 1) (oW (a0 3) (a0 4)),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ae0 : ∀ s∈tg,a8 (lz 512) (mz 512) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[tg,A3,A1,A4,B6] at hs;subst hs;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ay7 : a6 (lz 512) (mz 512) a5 12 (11+1) 11 1 6 0xa5271 [a0 0,a0 1,oW (a0 3) (a0 4),a0 2,a0 3,a0 4]=false:=by rw[b8,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 11) ae1,<-a9 (F:=a8 (lz 512) (mz 512) a5 12) ae0];decide +kernel
def rs : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,1,6,0xa5271,[a0 0,a0 1,oW (a0 3) (a0 4),a0 2,a0 3,a0 4])]
lemma aa7 : ∀ s∈rs,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[rs,A3,A1,A4,B6] at hs;subst hs;exact ay7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ah9 : chk [] (pr cut1 512) 512 12 1 0x10000 0=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) aa7];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch : p9.all (okS cut1 512 12)=true:=by simp only[p9,C6,D3,okS,ah9,C2,B7,C0]
def q9 : List (ℕ × ℕ × ℕ):=[(1,0x2,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ay9 : a6 (lz 512) (mz 512) a5 12 11 10 1 7 0x9ce30 [a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4,aW (a0 1) (a0 4)]=false:=by decide +kernel
def ti : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,1,7,0x9ce30,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4,aW (a0 1) (a0 4)]),(10,1,6,0xa4a30,[oW (a0 0) (a0 1),a0 0,a0 2,a0 3,a0 4,aW (a0 1) (a0 4)]),(10,1,7,0xa4e30,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 3),a0 4,aW (a0 1) (a0 4)]),(10,1,7,0xa4a10,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 1) (a0 4)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ae2 : ∀ s∈ti,a6 (lz 512) (mz 512) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[ti,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact ay9
 · decide +kernel
 · decide +kernel
 · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ay8 : a6 (lz 512) (mz 512) a5 12 (11+1) 11 1 6 0xa5230 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 1) (a0 4)]=false:=by rw[b8,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 11) ae2];decide +kernel
def rt : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,1,6,0xa5230,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 1) (a0 4)])]
lemma aa8 : ∀ s∈rt,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[rt,A3,A1,A4,B6] at hs;subst hs;exact ay8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai0 : chk [] (pr cut1 512) 512 12 1 0x2 0=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) aa8];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ci : q9.all (okS cut1 512 12)=true:=by simp only[q9,C6,D3,okS,ai0,C2,B7,C0]
def r3 : List (ℕ × ℕ × ℕ):=[(2,0x1000000,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma az0 : a6 (lz 512) (mz 512) a5 12 12 11 2 6 0xa5252 [a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma az1 : a6 (lz 512) (mz 512) a5 12 12 11 2 6 0xa5232 [a0 0,a0 1,a0 2,a0 3,aW (a0 1) (a0 3),a0 4]=false:=by decide +kernel
def ru : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,2,6,0xa5252,[a0 0,oW (a0 1) (a0 3),a0 1,a0 2,a0 3,a0 4]),(11,2,6,0xa5232,[a0 0,a0 1,a0 2,a0 3,aW (a0 1) (a0 3),a0 4])]
lemma aa9 : ∀ s∈ru,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[ru,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl
 · exact az0
 · exact az1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai1 : chk [] (pr cut1 512) 512 12 2 0x1000000 0=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) aa9];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cj : r3.all (okS cut1 512 12)=true:=by simp only[r3,C6,D3,okS,ai1,C2,B7,C0]
def r4 : List (ℕ × ℕ × ℕ):=[(1,0x8000,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma az2 : a6 (lz 512) (mz 512) a5 12 12 11 1 6 0x9d270 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 2) (a0 4)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma az3 : a6 (lz 512) (mz 512) a5 12 12 11 1 6 0x95271 [a0 0,a0 1,oW (a0 2) (a0 4),a0 2,a0 3,a0 4]=false:=by decide +kernel
def rv : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,1,6,0x9d270,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 2) (a0 4)]),(11,1,6,0x95271,[a0 0,a0 1,oW (a0 2) (a0 4),a0 2,a0 3,a0 4])]
lemma ab0 : ∀ s∈rv,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[rv,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl
 · exact az2
 · exact az3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai2 : chk [] (pr cut1 512) 512 12 1 0x8000 0=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) ab0];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ck : r4.all (okS cut1 512 12)=true:=by simp only[r4,C6,D3,okS,ai2,C2,B7,C0]
def r5 : List (ℕ × ℕ × ℕ):=[(3,0x1000008,0),(0,0x1ffffffff,1),(5,0x1ffffffff,1),(6,0x1ffffffff,1),(7,0x1ffffffff,1),(8,0x1ffffffff,1),(9,0x1ffffffff,1),(10,0x1ffffffff,1),(11,0x1ffffffff,1),(12,0x1ffffffff,1)]
def tj : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,3,6,0xa4651,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,aW (a0 4) (oW (a0 0) (a0 1))]),(10,3,6,0xa4652,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,aW (a0 3) (oW (a0 0) (a0 1)),a0 4]),(10,3,7,0xa4652,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,aW (a0 3) (oW (a0 0) (a0 1)),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ae3 : ∀ s∈tj,a8 (lz 512) (mz 512) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[tj,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma az4 : a6 (lz 512) (mz 512) a5 12 (11+1) 11 3 6 0xa4a52 [oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by rw[b8,<-a9 (F:=a8 (lz 512) (mz 512) a5 12) ae3];decide +kernel
def rx : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,3,6,0xa4a52,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4])]
lemma ab1 : ∀ s∈rx,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[rx,A3,A1,A4,B6] at hs;subst hs;exact az4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai3 : chk [] (pr cut1 512) 512 12 3 0x1000008 0=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) ab1];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai4 : chk [] (pr cut1 512) 512 12 0 0x1ffffffff 1=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai5 : chk [] (pr cut1 512) 512 12 5 0x1ffffffff 1=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai6 : chk [] (pr cut1 512) 512 12 6 0x1ffffffff 1=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai7 : chk [] (pr cut1 512) 512 12 7 0x1ffffffff 1=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai8 : chk [] (pr cut1 512) 512 12 8 0x1ffffffff 1=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ai9 : chk [] (pr cut1 512) 512 12 9 0x1ffffffff 1=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aj0 : chk [] (pr cut1 512) 512 12 10 0x1ffffffff 1=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aj1 : chk [] (pr cut1 512) 512 12 11 0x1ffffffff 1=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aj2 : chk [] (pr cut1 512) 512 12 12 0x1ffffffff 1=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cl : r5.all (okS cut1 512 12)=true:=by simp only[r5,C6,D3,okS,ai3,ai4,ai5,ai6,ai7,ai8,ai9,aj0,aj1,aj2,C2,B7,C0]
def r6 : List (ℕ × ℕ × ℕ):=[(1,0x8,0)]
def tk : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,1,7,0xa4652,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,aW (a0 3) (oW (a0 0) (a0 1)),a0 4]),(10,1,7,0x9c652,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,aW (a0 2) (oW (a0 0) (a0 1)),a0 3,a0 4]),(10,1,6,0xa4652,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,aW (a0 3) (oW (a0 0) (a0 1)),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ae4 : ∀ s∈tk,a8 (lz 512) (mz 512) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[tk,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma az5 : a6 (lz 512) (mz 512) a5 12 (11+1) 11 1 6 0xa4a52 [oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4]=false:=by rw[b8,<-a9 (F:=a8 (lz 512) (mz 512) a5 12) ae4];decide +kernel
def ry : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,1,6,0xa4a52,[oW (a0 0) (a0 1),a0 0,a0 1,a0 2,a0 3,a0 4])]
lemma ab2 : ∀ s∈ry,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[ry,A3,A1,A4,B6] at hs;subst hs;exact az5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aj3 : chk [] (pr cut1 512) 512 12 1 0x8 0=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) ab2];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cm : r6.all (okS cut1 512 12)=true:=by simp only[r6,C6,D3,okS,aj3,C2,B7,C0]
def r7 : List (ℕ × ℕ × ℕ):=[(2,0x10000,0)]
def tn : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,2,7,0xa4a51,[oW (a0 0) (a0 1),a0 0,a0 1,oW (a0 3) (a0 4),a0 2,a0 3,a0 4]),(10,2,7,0x95251,[a0 0,oW (a0 1) (a0 2),a0 1,oW (a0 3) (a0 4),a0 2,a0 3,a0 4]),(10,2,6,0xa5251,[a0 0,oW (a0 1) (a0 3),a0 1,oW (a0 3) (a0 4),a0 2,a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ae6 : ∀ s∈tn,a6 (lz 512) (mz 512) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[tn,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
def tm : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,2,6,0xa5231,[a0 0,a0 1,a0 2,a0 3,aW (a0 1) (oW (a0 3) (a0 4)),a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ae5 : ∀ s∈tm,a8 (lz 512) (mz 512) a5 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[tm,A3,A1,A4,B6] at hs;subst hs;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma az6 : a6 (lz 512) (mz 512) a5 12 (11+1) 11 2 6 0xa5271 [a0 0,a0 1,oW (a0 3) (a0 4),a0 2,a0 3,a0 4]=false:=by rw[b8,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 11) ae6,<-a9 (F:=a8 (lz 512) (mz 512) a5 12) ae5];decide +kernel
def rz : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,2,6,0xa5271,[a0 0,a0 1,oW (a0 3) (a0 4),a0 2,a0 3,a0 4])]
lemma ab3 : ∀ s∈rz,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[rz,A3,A1,A4,B6] at hs;subst hs;exact az6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aj4 : chk [] (pr cut1 512) 512 12 2 0x10000 0=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) ab3];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cn : r7.all (okS cut1 512 12)=true:=by simp only[r7,C6,D3,okS,aj4,C2,B7,C0]
def r8 : List (ℕ × ℕ × ℕ):=[(3,0x800020,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma az7 : a6 (lz 512) (mz 512) a5 12 12 11 3 6 0x95252 [a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma az8 : a6 (lz 512) (mz 512) a5 12 12 11 3 6 0x95272 [a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4]=false:=by decide +kernel
def sa : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,3,6,0x95252,[a0 0,oW (a0 1) (a0 2),a0 1,a0 2,a0 3,a0 4]),(11,3,6,0x95272,[a0 0,a0 1,oW (a0 2) (a0 3),a0 2,a0 3,a0 4])]
lemma ab4 : ∀ s∈sa,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[sa,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl
 · exact az7
 · exact az8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aj5 : chk [] (pr cut1 512) 512 12 3 0x800020 0=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) ab4];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cp : r8.all (okS cut1 512 12)=true:=by simp only[r8,C6,D3,okS,aj5,C2,B7,C0]
def r9 : List (ℕ × ℕ × ℕ):=[(3,0x10058002,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma az9 : a6 (lz 512) (mz 512) a5 12 12 11 3 6 0xa4e72 [a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 3),a0 4]=false:=by decide +kernel
def sb : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,3,6,0xa4e72,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 3),a0 4]),(11,3,6,0xa5271,[a0 0,a0 1,oW (a0 3) (a0 4),a0 2,a0 3,a0 4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ab5 : ∀ s∈sb,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[sb,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl
 · exact az9
 · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aj6 : chk [] (pr cut1 512) 512 12 3 0x10058002 0=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) ab5];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cq : r9.all (okS cut1 512 12)=true:=by simp only[r9,C6,D3,okS,aj6,C2,B7,C0]
def s0 : List (ℕ × ℕ × ℕ):=[(2,0x2,0)]
def tp : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,2,6,0xa4a30,[oW (a0 0) (a0 1),a0 0,a0 2,a0 3,a0 4,aW (a0 1) (a0 4)]),(10,2,7,0x9ce30,[a0 0,a0 1,a0 2,a0 3,aW (a0 0) (a0 2),a0 4,aW (a0 1) (a0 4)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ae7 : ∀ s∈tp,a6 (lz 512) (mz 512) a5 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[tp,A3,A1,A4,B6] at hs
 rcases hs with rfl|rfl
 · decide +kernel
 · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ba0 : a6 (lz 512) (mz 512) a5 12 (11+1) 11 2 6 0xa5230 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 1) (a0 4)]=false:=by rw[b8,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 11) ae7];decide +kernel
def sc : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,2,6,0xa5230,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 1) (a0 4)])]
lemma ab6 : ∀ s∈sc,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[sc,A3,A1,A4,B6] at hs;subst hs;exact ba0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aj7 : chk [] (pr cut1 512) 512 12 2 0x2 0=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) ab6];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cr : s0.all (okS cut1 512 12)=true:=by simp only[s0,C6,D3,okS,aj7,C2,B7,C0]
def s5 : List (ℕ × ℕ × ℕ):=[(4,0x1ffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aj8 : chk [] (pr cut1 512) 512 12 4 0x1ffffffff 1=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ct : s5.all (okS cut1 512 12)=true:=by simp only[s5,C6,D3,okS,aj8,C2,B7,C0]
def s6 : List (ℕ × ℕ × ℕ):=[(1,0x10000000,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ba3 : a6 (lz 512) (mz 512) a5 12 12 11 1 6 0xa4e70 [a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 0) (a0 4)]=false:=by decide +kernel
def sd : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,1,6,0xa4e70,[a0 0,a0 1,a0 2,a0 3,a0 4,aW (a0 0) (a0 4)])]
lemma ab7 : ∀ s∈sd,a6 (lz 512) (mz 512) a5 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[sd,A3,A1,A4,B6] at hs;subst hs;exact ba3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aj9 : chk [] (pr cut1 512) 512 12 1 0x10000000 1=false:=by rw[<-a7,<-a9 (F:=a6 (lz 512) (mz 512) a5 12 12) ab7];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cu : s6.all (okS cut1 512 12)=true:=by simp only[s6,C6,D3,okS,aj9,C2,B7,C0]
def s7 : List (ℕ × ℕ × ℕ):=[(2,0x8000,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ak0 : chk [] (pr cut1 512) 512 12 2 0x8000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cw : s7.all (okS cut1 512 12)=true:=by simp only[s7,C6,D3,okS,ak0,C2,B7,C0]
def z6 : List (ℕ × ℕ × ℕ):=[(2,0x10000000,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cx : z6.all (okS cut1 512 12)=true:=by decide +kernel
def jx:=t8++(t9++(u5++(u6++(u7++(u8++(u9++(v0++(v5++(v6++(p6++(p7++(p8++(p9++(q9++(r3++(r4++(r5++(r6++(r7++(r8++(r9++(s0++(s5++(s6++(s7++(z6))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fy : Imp [] 512 13:=imp_run jx bounds1 (by decide +kernel) (appS eh (appS ei (appS ej (appS ek (appS el (appS em (appS en (appS er (appS es (appS et (appS ce (appS cf (appS cg (appS ch (appS ci (appS cj (appS ck (appS cl (appS cm (appS cn (appS cp (appS cq (appS cr (appS ct (appS cu (appS cw (cx)))))))))))))))))))))))))))
lemma cd : ∀ e∈z5,Imp [] e.1 e.2:=by intro e he;simp only[z5,A1] at he;subst he;exact fy
def cut2:=(z5)++cut1
lemma bounds2 : ∀ e∈cut2,Imp [] e.1 e.2:=apI (cd) bounds1
lemma bounds_all : ∀ e∈cut2,Imp [] e.1 e.2:=bounds2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootOk : pOk 0 (pr cut2 0)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uw : chk [] (pr cut2 0) 0 13 2 0x1ffffffff 1=false:=by decide +kernel
def gm2 : List (ℕ × ℕ):=[(0x1ffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vg : mFull gm2=true:=by decide +kernel
lemma wv : ∀ p∈gm2,chk [] (pr cut2 0) 0 13 2 p.1 p.2=false:=by intro p hp;simp only[gm2,A3,A1,A4,B6] at hp;subst hp;exact uw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ux : chk [] (pr cut2 0) 0 13 3 0x1ffffffff 1=false:=by decide +kernel
def gm3 : List (ℕ × ℕ):=[(0x1ffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vh : mFull gm3=true:=by decide +kernel
lemma ww : ∀ p∈gm3,chk [] (pr cut2 0) 0 13 3 p.1 p.2=false:=by intro p hp;simp only[gm3,A3,A1,A4,B6] at hp;subst hp;exact ux
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uy : chk [] (pr cut2 0) 0 13 4 0x1ffffffff 1=false:=by decide +kernel
def gm4 : List (ℕ × ℕ):=[(0x1ffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vk : mFull gm4=true:=by decide +kernel
lemma wx : ∀ p∈gm4,chk [] (pr cut2 0) 0 13 4 p.1 p.2=false:=by intro p hp;simp only[gm4,A3,A1,A4,B6] at hp;subst hp;exact uy
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uz : chk [] (pr cut2 0) 0 13 5 0x1ffffffff 1=false:=by decide +kernel
def gm5 : List (ℕ × ℕ):=[(0x1ffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vl : mFull gm5=true:=by decide +kernel
lemma wy : ∀ p∈gm5,chk [] (pr cut2 0) 0 13 5 p.1 p.2=false:=by intro p hp;simp only[gm5,A3,A1,A4,B6] at hp;subst hp;exact uz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vc : chk [] (pr cut2 0) 0 13 6 0x1ffffffff 1=false:=by decide +kernel
def gm6 : List (ℕ × ℕ):=[(0x1ffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vm : mFull gm6=true:=by decide +kernel
lemma wz : ∀ p∈gm6,chk [] (pr cut2 0) 0 13 6 p.1 p.2=false:=by intro p hp;simp only[gm6,A3,A1,A4,B6] at hp;subst hp;exact vc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vd : chk [] (pr cut2 0) 0 13 7 0x1ffffffff 1=false:=by decide +kernel
def gm7 : List (ℕ × ℕ):=[(0x1ffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vn : mFull gm7=true:=by decide +kernel
lemma xa : ∀ p∈gm7,chk [] (pr cut2 0) 0 13 7 p.1 p.2=false:=by intro p hp;simp only[gm7,A3,A1,A4,B6] at hp;subst hp;exact vd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ve : chk [] (pr cut2 0) 0 13 8 0x1ffffffff 1=false:=by decide +kernel
def gm8 : List (ℕ × ℕ):=[(0x1ffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vp : mFull gm8=true:=by decide +kernel
lemma xb : ∀ p∈gm8,chk [] (pr cut2 0) 0 13 8 p.1 p.2=false:=by intro p hp;simp only[gm8,A3,A1,A4,B6] at hp;subst hp;exact ve
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vf : chk [] (pr cut2 0) 0 13 9 0x1ffffffff 1=false:=by decide +kernel
def gm9 : List (ℕ × ℕ):=[(0x1ffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vq : mFull gm9=true:=by decide +kernel
lemma xc : ∀ p∈gm9,chk [] (pr cut2 0) 0 13 9 p.1 p.2=false:=by intro p hp;simp only[gm9,A3,A1,A4,B6] at hp;subst hp;exact vf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nt : chk [] (pr cut2 0) 0 13 10 0x1ffffffff 1=false:=by decide +kernel
def zh : List (ℕ × ℕ):=[(0x1ffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nz : mFull zh=true:=by decide +kernel
lemma uf : ∀ p∈zh,chk [] (pr cut2 0) 0 13 10 p.1 p.2=false:=by intro p hp;simp only[zh,A3,A1,A4,B6] at hp;subst hp;exact nt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nu : chk [] (pr cut2 0) 0 13 11 0x1ffffffff 1=false:=by decide +kernel
def zi : List (ℕ × ℕ):=[(0x1ffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pd : mFull zi=true:=by decide +kernel
lemma ug : ∀ p∈zi,chk [] (pr cut2 0) 0 13 11 p.1 p.2=false:=by intro p hp;simp only[zi,A3,A1,A4,B6] at hp;subst hp;exact nu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nv : chk [] (pr cut2 0) 0 13 12 0x1ffffffff 1=false:=by decide +kernel
def zj : List (ℕ × ℕ):=[(0x1ffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pe : mFull zj=true:=by decide +kernel
lemma uh : ∀ p∈zj,chk [] (pr cut2 0) 0 13 12 p.1 p.2=false:=by intro p hp;simp only[zj,A3,A1,A4,B6] at hp;subst hp;exact nv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nw : chk [] (pr cut2 0) 0 13 13 0x1ffffffff 1=false:=by decide +kernel
def zk : List (ℕ × ℕ):=[(0x1ffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pf : mFull zk=true:=by decide +kernel
lemma uk : ∀ p∈zk,chk [] (pr cut2 0) 0 13 13 p.1 p.2=false:=by intro p hp;simp only[zk,A3,A1,A4,B6] at hp;subst hp;exact nw
lemma rootAll : ∀ t≤ 13,2≤ t->(∃ e∈(pr cut2 0),14≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk [] (pr cut2 0) 0 13 t p.1 p.2=false:=by
 intro t ht h2
 interval_cases t
 · exact A8 ⟨gm2,vg,wv⟩
 · exact A8 ⟨gm3,vh,ww⟩
 · exact A8 ⟨gm4,vk,wx⟩
 · exact A8 ⟨gm5,vl,wy⟩
 · exact A8 ⟨gm6,vm,wz⟩
 · exact A8 ⟨gm7,vn,xa⟩
 · exact A8 ⟨gm8,vp,xb⟩
 · exact A8 ⟨gm9,vq,xc⟩
 · exact A8 ⟨zh,nz,uf⟩
 · exact A8 ⟨zi,pd,ug⟩
 · exact A8 ⟨zj,pe,uh⟩
 · exact A8 ⟨zk,pf,uk⟩
def CH : List ℕ:=[0,1,21,53]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chM : CH.all (λ r=>(mz 0).testBit r)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chW : (x4 []).all (λ w=>m4 (w&&&mz 0) CH)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chD : k3 (tz 0) CH=2:=by decide +kernel
theorem zp : ∀ k t (S:I ℕ),(S:Set ℕ)⊆C (mz 0) (WZ [] 0)->Live Z0 (mz 0) (tz 0) k t S->2≤ t:=by
 intro k t S hS hl;have hm:∀ r∈CH,(mz 0).testBit r=true:=λ r hr=>E7.1 chM r hr
 have h:=mc hl CH hm (by
  intro x hx
  rcases hS hx with ⟨w,hw,rfl⟩|hc
  · exact E7.1 chW w hw
  · rcases hc with eq|eq
    · change x=0 at eq;subst eq;exact m5 0 false CH (λ r _=>G0 r)
    · rw[show x=mz 0 from eq]
      exact m5 (mz 0) true CH hm)
 rw[chD] at h
 rcases t with _|_|t
 · simp at h
 · simp at h
 · omega
theorem iroot : ∀ q< 14,¬ SolB (mz 0) (tz 0) q 13 (C (mz 0) (WZ [] 0)) :=
 al5 rootOk (by decide) (λ e he=>(bounds_all e (F3 he)).toB) zp rootAll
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
lemma bm {S:Set ℕ}{w:Y ℕ}(e:∀ x∈w,x∈S)(d:0∈S)(i:ℕ):w.getD i 0∈S:=by
 rw[List.getD_eq_getElem?_getD]
 by_cases h:i< w.length
 · rw[List.getElem?_eq_getElem h];exact e _ (List.getElem_mem h)
 · rw[List.getElem?_eq_none (by omega)];exact d
lemma ak4 {w:Y ℕ}(d:∀ x∈w,x&&&m=x)(g:Gate):gv m w g&&&m=gv m w g:=by
 have rd:∀ i,w.getD i 0&&&m=w.getD i 0:=λ i=>bm (S:={x|x&&&m=x}) d (by simp) i;unfold gv
 split
 · simp
 · exact rd _
 · rw[F2,rd]
 · simp
 · exact rd _
 · rw[Nat.and_or_distrib_right,rd,rd]
 · simp
 · rw[ah (J1 m),rd]
 · simp
lemma ag8 {d:Y Gate}:∀ {w:Y ℕ},(∀ x∈w,x&&&m=x)->∀ x∈ex m d w,x&&&m=x:=by
 induction d with
 | nil=>intro w hw;exact hw
 | cons g d ih =>
  intro w hw;refine ih (w:=w++[gv m w g]) λ x hx=>?_;simp only[D4,A1] at hx
  rcases hx with hx|rfl
  · exact hw x hx
  · exact ak4 m hw g
lemma lp (w:Y ℕ)(b i:ℕ):(w.map (λ x=>x.testBit b)).getD i false=(w.getD i 0).testBit b:=by
 rw[List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
 cases w[i]?<;>simp
lemma ak3 {b:ℕ}(hb:m.testBit b=true)(w:Y ℕ)(g:Gate)(hg:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) : (gv m w g).testBit b=g.op.eval (g.inputs.map λ i=>(w.map (λ x=>x.testBit b)).getD i false):=by
 have e1:∀ l,GateOp.and.eval l=l.all id:=λ_=>rfl;have e2:∀ l,GateOp.or.eval l=l.any id:=λ_=>rfl;have e3:∀ l,GateOp.not.eval l=!(l.headD false):=λ_=>rfl;obtain⟨o,l⟩:=g;obtain⟨e,d⟩:=hg;simp only[lp];simp only[E4,Set.mem_singleton_iff] at e;simp only at d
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
lemma ag7 {b:ℕ}(hb:m.testBit b=true)(d:Y Gate):∀ (w:Y ℕ), (∀ g∈d,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> (ex m d w).map (λ x=>x.testBit b) = d.foldl (λ w g=>w++[g.op.eval (g.inputs.map λ i=>w.getD i false)]) (w.map (λ x=>x.testBit b)):=by
 induction d with
 | nil=>intro w _;rfl
 | cons g d ih =>intro w hg;rw[List.foldl_cons,<-ak3 m hb w g (hg g H5)];have:=ih (w++[gv m w g]) (λ x hx=>hg x (E0 _ hx));rw[J7] at this;exact this
def isN : GateOp->Bool
 | .not=>true
 | _=>false
def nN (gs:List Gate):ℕ:=(gs.filter λ g=>isN g.op).length
lemma an3 (D:Circuit):nN D.gates=PEqualNP.NotBracket.notCount D:=by unfold nN PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma ex_solB {T:ℕ}(f:Y Gate):∀ (w:Y ℕ) (S:Set ℕ) (u:ℕ),(∀ x∈w,x∈S)->0∈S->m∈S -> (∀ g∈f,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> nN f≤ u -> (∃ i,(ex m f w).getD i 0=T)->SolB m T f.length u S:=by
 induction f with
 | nil =>rintro w S u hw h0 _ _ _ ⟨i,rfl⟩;exact .done (bm hw h0 i)
 | cons g f ih =>
  intro w S u hw h0 hm hg hu hT;have n:=λ x hx=>hg x (E0 _ hx);have rd:=λ i=>bm hw h0 i
  have k:nN f≤ u :=le_trans (((List.sublist_cons_self g f).filter (λ g=>isN g.op)).length_le) hu
  have e:gv m w g∈S->SolB m T (g :: f).length u S:=λ h =>
   (ih (w++[gv m w g]) S u (λ x hx=>by
    simp only[D4,A1] at hx
    rcases hx with hx|rfl
    · exact hw x hx
    · exact h) h0 hm n k hT).mono (by simp) le_rfl J4
  have go:∀ u',nN f≤ u' ->
    SolB m T f.length u' (insert (gv m w g) S):=λ u' hu2=>ih (w++[gv m w g]) _ u' (λ x hx=>by
    simp only[D4,A1] at hx
    rcases hx with hx|rfl
    · exact A8 (hw x hx)
    · exact A9 rfl) (A8 h0) (A8 hm) n hu2 hT
  obtain⟨z,h1⟩:=hg g H5;obtain⟨o,l⟩:=g;simp only[E4,Set.mem_singleton_iff] at z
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
     have h2:nN f+1≤ u:=by simpa[nN,D1,isN] using hu
     obtain⟨v,rfl⟩:∃ v,u=v+1:=⟨u - 1,by omega⟩;exact .un (rd i) (go v (by omega))
end circuit
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma an2 : mz 0< 2 ^ (2*NN):=by decide +kernel
def ac0 (r:ℕ):Fin 6->Bool:=λ i=>r.testBit i.val
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ab9 : (List.range (2*NN)).all (λ k=>!(mz 0).testBit k || (List.range 64).any λ r => (rawP.map (λ x=>x.testBit k) == List.ofFn (ac0 r)) && (TG.testBit k == Nat.testBit 16022358708649481557 (PEqualNP.MetaComplexity.tableIndex (ac0 r))))=true:=by decide +kernel
theorem al1 (gates:Y Gate)(o:ℕ)(hD:FanInTwo ⟨gates,o⟩)(hf:∀ y:Fin 6->J,Circuit.eval ⟨gates,o⟩ (List.ofFn y)=Nat.testBit 16022358708649481557 (PEqualNP.MetaComplexity.tableIndex y)) : (ex (mz 0) gates (rawP.map (·&&&mz 0))).getD o 0=tz 0:=by
 have d:∀ x∈rawP.map (·&&&mz 0),x&&&mz 0=x:=by intro x hx;simp only[D9] at hx;obtain⟨w,_,rfl⟩:=hx;rw[F2,J1]
 have n:∀ x∈ex (mz 0) gates (rawP.map (·&&&mz 0)),x&&&mz 0=x:=ag8 (mz 0) d;have h:=bm (S:={x|x&&&mz 0=x}) n (by simp) o;apply B1;intro k;have e1:=congrArg (λ x=>x.testBit k) h;simp only[A7] at e1;rw[<-e1];have v:(tz 0).testBit k=(TG.testBit k&&(mz 0).testBit k):=by simp only[tz,nl,A7]
 rw[v]
 cases hk:(mz 0).testBit k with
 | false=>simp only[Bool.and_false]
 | true =>
  simp only[B7]
  have f:k< 2*NN:=by
   by_contra hge
   have z:(mz 0).testBit k=false :=K5 (lt_of_lt_of_le an2 (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
   rw[z] at hk;exact Bool.noConfusion hk
  have hm:=E7.1 ab9 k (K6.2 f);simp only[hk,J6,Bool.false_or,K3,B2,beq_iff_eq] at hm;obtain⟨r,_,j,h0⟩:=hm
  have e:(rawP.map (·&&&mz 0)).map (λ x=>x.testBit k)=List.ofFn (ac0 r):=by rw[<-j];simp only[List.map_map,Function.comp_def,A7,hk,B7]
  rw[<-lp,ag7 (mz 0) hk gates _ hD,e,h0];exact hf (ac0 r)
theorem bridgeB (D:Circuit)(d:FanInTwo D)(u:ℕ)(f:PEqualNP.NotBracket.notCount D≤ u)(e:∀ y:Fin 6->J,D.eval (List.ofFn y)=Nat.testBit 16022358708649481557 (PEqualNP.MetaComplexity.tableIndex y)) : SolB (mz 0) (tz 0) D.size u (C (mz 0) (WZ [] 0)):=by
 obtain⟨gates,o⟩:=D
 exact ex_solB (mz 0) gates (rawP.map (·&&&mz 0)) (C (mz 0) (WZ [] 0)) u
  (λ x hx=>by
   simp only[D9] at hx;obtain⟨w,hw,rfl⟩:=hx
   exact A9 ⟨w,by simp[x4,hw],rfl⟩)
  (A8 (Set.mem_insert _ _)) (A8 (Set.mem_insert_of_mem _ rfl)) d
  (by rw[show nN gates=PEqualNP.NotBracket.notCount ⟨gates,o⟩ from an3 ⟨gates,o⟩];exact f) ⟨o,al1 gates o d e⟩
theorem ncount_le (D:Circuit):PEqualNP.NotBracket.notCount D≤ D.size :=
 List.length_filter_le _ _
section sixin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def qh : (Fin 6->Bool)->Bool:=λ x=>(16022358708649481557:ℕ).testBit (tableIndex x)
def witness : Circuit := ⟨[⟨.and,[3,1]⟩,⟨.or,[5,4]⟩,⟨.and,[6,4]⟩,⟨.not,[7]⟩,⟨.and,[6,5]⟩,⟨.or,[2,9]⟩,⟨.or,[5,9]⟩,⟨.and,[0,12]⟩,⟨.or,[13,11]⟩,⟨.and,[13,11]⟩,⟨.or,[14,8]⟩,⟨.not,[15]⟩,⟨.or,[17,10]⟩,⟨.and,[16,18]⟩],19⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem kt : ∀ x:Fin 6->Bool,witness.eval (List.ofFn x)=qh x:=by decide +kernel
theorem upper : HasCircuitSize 6 qh 14 :=
 ⟨witness,by simp[FanInTwo,witness],by decide,kt⟩
theorem lower (s:ℕ)(h:HasCircuitSize 6 qh s):14≤ s:=by by_contra hlt;obtain⟨C,e,size,d⟩:=h;exact iroot C.size (by omega) ((bridgeB C e C.size (ncount_le C) (λ y=>d y)).mono le_rfl (by omega) J4)
end sixin
end PEqualNP.Outside.V_meta_127690__k14
theorem PEqualNP.Outside.V_meta_127690__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16022358708649481557 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16022358708649481557 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127690__k14.upper, PEqualNP.Outside.V_meta_127690__k14.lower⟩
