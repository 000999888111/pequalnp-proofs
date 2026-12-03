import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_124738__k15
abbrev I:=Finset
abbrev J:=Bool
abbrev Y:=List
abbrev A1:=@Finset.card_insert_of_notMem
abbrev A2:=@Nat.eq_of_beq_eq_true
abbrev A3:=@Nat.testBit_and
abbrev A4:=@Finset.mem_insert
abbrev A5:=@Or.inl
abbrev A6:=@Or.inr
abbrev A7:=@Nat.eq_of_testBit_eq
abbrev A8:=@Bool.cond_true
abbrev A9:=@Bool.cond_false
abbrev B1:=@Bool.and_eq_true
abbrev B2:=@Finset.insert_eq_of_mem
abbrev B3:=@List.mem_cons
abbrev B4:=@List.mem_singleton
abbrev B5:=@Bool.eq_false_iff
abbrev B6:=@List.map_cons
abbrev B7:=@Nat.testBit_xor
abbrev B8:=@List.nodup_cons
abbrev B9:=@Nat.ble_eq_true_of_le
abbrev C0:=@Finset.card_insert_le
abbrev C1:=@Ne.symm
abbrev C2:=@List.mem_map_of_mem
abbrev C3:=@Finset.filter_insert
abbrev C4:=@List.pairwise_cons
abbrev C5:=@List.filter_cons
abbrev C6:=@List.mem_append
abbrev C7:=@Nat.testBit_or
abbrev C8:=@Nat.testBit_shiftRight
abbrev C9:=@List.flatMap_cons
abbrev D0:=@List.mem_filter
abbrev D1:=@List.mem_map
abbrev D2:=@Nat.exists_testBit_of_ne_zero
abbrev D3:=@Finset.insert_erase
abbrev D4:=@Set.mem_insert_iff
abbrev D5:=@Nat.le_of_ble_eq_true
abbrev D6:=@ite_eq_left
abbrev D7:=@List.mem_cons_of_mem
abbrev D8:=@Finset.insert_comm
abbrev D9:=@Bool.or_eq_true
abbrev E0:=@Bool.not_eq_false
abbrev E1:=@List.all_eq_true
abbrev E2:=@List.filter_sublist
abbrev E3:=@Finset.coe_insert
abbrev E4:=@Nat.and_comm
abbrev E5:=@Bool.false_eq_true
abbrev E6:=@false_or
abbrev E7:=@Nat.and_assoc
abbrev E8:=@ite_eq_right
abbrev E9:=@Nat.beq_refl
abbrev F1:=@List.pairwise_map
abbrev F2:=@List.mem_toFinset
abbrev F3:=@Bool.not_eq_true'
abbrev F4:=@Nat.zero_testBit
abbrev F5:=@Bool.and_true
abbrev F6:=@Set.insert_subset_insert
abbrev F7:=@Finset.mem_coe
abbrev F8:=@List.mem_append_left
abbrev F9:=@decide_eq_true_eq
abbrev G0:=@List.length_map
abbrev G1:=@Finset.card_le_card
abbrev G2:=@Set.subset_union_right
abbrev G3:=@List.length_cons
abbrev G4:=@or_false
abbrev G5:=@not_false_eq_true
abbrev G6:=@Nat.beq_eq
abbrev G7:=@Finset.mem_erase
abbrev G8:=@List.mem_of_mem_filter
abbrev G9:=@List.mem_append_right
abbrev H0:=@List.append_assoc
abbrev H1:=@Nat.testBit_two_pow_mul_add
abbrev H2:=@Finset.filter_subset_filter
abbrev H3:=@Finset.subset_insert
abbrev H4:=@Bool.true_and
abbrev H5:=@Nat.testBit_mod_two_pow
abbrev H6:=@subset_rfl
abbrev H7:=@List.not_mem_nil
abbrev H8:=@Bool.not_true
abbrev H9:=@List.map_append
abbrev J0:=@Nat.and_self
abbrev J1:=@List.toFinset_card_of_nodup
abbrev J2:=@Finset.ext
abbrev J3:=@Bool.not_false
abbrev J4:=@Nat.eq_zero_or_pos
abbrev J5:=@List.ne_nil_of_mem
abbrev J6:=@List.mem_cons_self
abbrev J7:=@Set.subset_insert
abbrev J8:=@List.nodup_append
abbrev J9:=@ite_false
abbrev K0:=@List.any_eq_true
abbrev K1:=@Nat.testBit_div_two_pow
abbrev K2:=@Nat.testBit_lt_two_pow
abbrev K3:=@List.mem_range
abbrev K4:=@List.perm_iff_count
variable {R:ℕ->ℕ}
def op (d:Bool)(a b:ℕ):ℕ:=bif d then a|||b else a&&&b
lemma f9 (d:J)(a b:ℕ):op d a b=op d b a:=by cases d<;>simp[op,E4,Nat.or_comm]
lemma a9 (d:J)(a b i:ℕ):(op d a b).testBit i = bif d then a.testBit i||b.testBit i else a.testBit i&&b.testBit i:=by cases d<;>simp[op]
lemma aq (d:J)(a:ℕ):op d a a=a:=by cases d<;>simp[op]
def Al (R:ℕ->ℕ)(d:Bool)(a b:ℕ):Prop:=(R a&&&R b)≤ (bif d then 1 else 0)
lemma Al.symm {d:J}{a b:ℕ}(h:Al R d a b):Al R d b a:=by unfold Al at *;rwa[E4]
def Z0 : ℕ->ℕ:=λ_=>0
lemma ti (d:J)(a b:ℕ):Al Z0 d a b:=by simp[Al,Z0]
inductive Sol (R:ℕ->ℕ) (m T:ℕ):ℕ->Set ℕ->Prop
 | done {q:ℕ} {S:Set ℕ}:T∈S->Sol R m T q S
 | un {q:ℕ} {S:Set ℕ} {a:ℕ}:a∈S->Sol R m T q (insert (a^^^m) S)->Sol R m T (q+1) S
 | bi {q:ℕ} {S:Set ℕ} {d:Bool} {a b:ℕ}:a∈S->b∈S->Al R d a b ->
   Sol R m T q (insert (op d a b) S)->Sol R m T (q+1) S
lemma Sol.mono {m T q:ℕ}{S:Set ℕ}(h:Sol R m T q S) : ∀ {q':ℕ} {S':Set ℕ},q≤ q'->S⊆S'->Sol R m T q' S':=by
 induction h with
 | done h=>intro q' S' _ hs;exact .done (hs h)
 | un h _ ih =>intro q' S' hq hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .un (hs h) (ih (by omega) (F6 hs))
 | bi h1 h2 ha _ ih =>intro q' S' hq hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .bi (hs h1) (hs h2) ha (ih (by omega) (F6 hs))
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
 | un ha _ ih=>intro _ hs;exact .un (hs ha) (ih (F6 hs))
 | bi ha hb _ ih=>intro _ hs;exact .bi (hs ha) (hs hb) (ih (F6 hs))
lemma Steps.sol {m T q u S}(h:Steps m T q u S):Sol Z0 m T q S:=by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb (ti _ _ _) ih
def a5 (m T k t:ℕ)(S:Set ℕ):Prop := ∀ q u,u≤ t->q< k->q+t≤ k+u->¬ Steps m T q u S
lemma a5.mono {m T k t:ℕ}{S S':Set ℕ}(h:a5 m T k t S')(d:S⊆S'):a5 m T k t S :=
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
 | @bi k t d a b U _ _ _ ih =>refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (ti _ _ _) (ih.mono le_rfl ?_);intro x hx;simp at hx⊢;grind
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
  · refine⟨k+1,by omega,t+1,insert a (S1.erase (a^^^m)),?_,.un (by rwa[D3 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    · exact ha
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
 | @bi q S d a b ha hb hal _ ih =>
  obtain⟨k,hk,t,S1,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  · by_cases f:a=b
    · subst f;rw[aq] at hs;exact⟨k,by omega,t,S1,λ x hx=>(hs hx).elim (λ e=>e ▸ ha) id,hl⟩
    refine⟨k+1,by omega,t,insert a (insert b (S1.erase (op d a b))),?_,.bi f hal (by rwa[D3 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    · exact ha
    · exact hb
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
def C (m:ℕ)(S:Set ℕ):Set ℕ:=S∪{0,m}
lemma t9 {m:ℕ}{S S':Set ℕ}(h:S⊆S'):C m S⊆C m S':=Set.union_subset_union_left _ h
lemma a8 (m:ℕ)(S:Set ℕ):S⊆C m S:=Set.subset_union_left
def Un (m a:ℕ)(S S':Finset ℕ):Prop:=∃ U,S=insert a U∧S'=insert (a^^^m) U
def Bi (R:ℕ->ℕ)(d:Bool)(a b:ℕ)(S S':Finset ℕ):Prop := a≠b∧∃ U,S=insert a (insert b U)∧S'=insert (op d a b) U∧Al R d a b
lemma Un.live {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S') : Live R m T (k+1) (t+1) S:=by obtain⟨U,rfl,rfl⟩:=h;exact .un d
lemma Bi.live {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(n:Live R m T k t S') : Live R m T (k+1) t S:=by obtain⟨e,U,rfl,rfl,f⟩:=h;exact .bi e f n
lemma Bi.symm {a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S'):Bi R d b a S S':=by obtain⟨e,U,rfl,rfl,f⟩:=h;exact⟨e.symm,U,D8 _ _ _,by rw[f9],f.symm⟩
lemma Un.sub {m a:ℕ}{S S':I ℕ}(h:Un m a S S'):a∈S∧S'⊆insert (a^^^m) S:=by obtain⟨U,rfl,rfl⟩:=h;exact⟨by simp,Finset.insert_subset_insert _ (H3 _ _)⟩
lemma Bi.sub {a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S') : a∈S∧b∈S∧S'⊆insert (op d a b) S:=by obtain⟨_,U,rfl,rfl,_⟩:=h;refine⟨by simp,by simp,Finset.insert_subset_insert _ ?_⟩;intro x hx;simp[hx]
def Min (R:ℕ->ℕ)(m T k t:ℕ)(S:Finset ℕ):Prop:=Live R m T k t S∧a5 m T k t (C m S)
lemma Un.steps {m T a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:Steps m T q u (C m S')) : Steps m T (q+1) (u+1) (C m S):=by
 obtain⟨ha,d⟩:=h.sub;refine .un (a:=a) (a8 _ _ (by simpa using ha)) (e.widen ?_);intro x hx
 rcases hx with hx|hx
 · have:=d hx;simp at this
   rcases this with rfl|h'
   · exact A5 rfl
   · exact A6 (A5 h')
 · exact A6 (A6 hx)
lemma Bi.steps {m T a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(f:Steps m T q u (C m S')) : Steps m T (q+1) u (C m S):=by
 obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (a:=a) (b:=b) (a8 _ _ (by simpa using ha)) (a8 _ _ (by simpa using hb)) (f.widen ?_);intro x hx
 rcases hx with hx|hx
 · have:=e hx;simp at this
   rcases this with rfl|h'
   · exact A5 rfl
   · exact A6 (A5 h')
 · exact A6 (A6 hx)
lemma Un.min {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S')(e:a5 m T (k+1) (t+1) (C m S)):Min R m T k t S' :=
 ⟨d,λ q u hu hq hqt hs=>e (q+1) (u+1) (by omega) (by omega) (by omega) (h.steps hs)⟩
lemma Bi.min {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:Live R m T k t S')(f:a5 m T (k+1) t (C m S)):Min R m T k t S' :=
 ⟨e,λ q u hu hq hqt hs=>f (q+1) u hu (by omega) (by omega) (h.steps hs)⟩
lemma Un.fresh {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S')(e:a5 m T (k+1) (t+1) (C m S)):a^^^m∉C m S:=by
 intro hg;apply e k t (by omega) (by omega) (by omega);refine d.steps.widen λ x hx=>?_;have:=h.sub.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact A5 h'
lemma Bi.fresh {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:Live R m T k t S')(f:a5 m T (k+1) t (C m S)):op d a b∉C m S:=by
 intro hg;apply f k t le_rfl (by omega) (by omega);refine e.steps.widen λ x hx=>?_;have:=h.sub.2.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact A5 h'
lemma Min.size {m T:ℕ}:∀ {k t:ℕ} {S:I ℕ},Min R m T k t S->S.card+t≤ k+1∧t≤ k:=by
 intro k t S ⟨hl,hm⟩
 induction hl with
 | stop=>simp
 | @un k t a U hl ih =>have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have ih:=ih (hu.min hl hm).2;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (a8 _ _ (by simp[h]));have h1:=C0 a U;rw[A1 hf] at ih;omega
 | @bi k t d a b U hab hal hl ih =>have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have ih:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (a8 _ _ (by simp[h]));have h1:=C0 a (insert b U);have h2:=C0 b U;rw[A1 hf] at ih;omega
def ja (a n:ℕ)(X:Finset ℕ):Finset ℕ:=insert a (X.erase n)
lemma jc {m a n c:ℕ}{X X':I ℕ}(h:Un m c X X')(d:c≠n)(e:c^^^m≠n) : Un m c (ja a n X) (ja a n X'):=by obtain⟨U,rfl,rfl⟩:=h;refine⟨insert a (U.erase n),?_,?_⟩<;>ext x<;>simp[ja]<;>grind
lemma jb {a n b c:ℕ}{d:J}{X X':I ℕ}(h:Bi R d b c X X')(k:b≠n)(t:c≠n)(v:op d b c≠n):Bi R d b c (ja a n X) (ja a n X'):=by obtain⟨e,U,rfl,rfl,f⟩:=h;refine⟨e,insert a (U.erase n),?_,?_,f⟩<;>ext x<;>simp[ja]<;>grind
lemma bx {m a:ℕ}{X:I ℕ}(h:a^^^m∈X):Un m a (ja a (a^^^m) X) X :=
 ⟨X.erase (a^^^m),rfl,by rw[D3 h]⟩
lemma lk {m a:ℕ}{S S':I ℕ}(h:Un m a S S')(hn:a^^^m∉S):ja a (a^^^m) S'=S:=by obtain⟨U,rfl,rfl⟩:=h;simp at hn;simp[ja,hn.2]
lemma er {m c n:ℕ}{X X':I ℕ}(h:Un m c X X')(hn:n∈X)(d:c≠n):n∈X':=by obtain⟨U,rfl,rfl⟩:=h;simp at hn⊢;exact A6 (hn.resolve_left (C1 d))
lemma dq {b c n:ℕ}{d:J}{X X':I ℕ}(h:Bi R d b c X X')(hn:n∈X)(e:b≠n)(f:c≠n):n∈X':=by
 obtain⟨_,U,rfl,rfl,_⟩:=h;simp at hn⊢;rcases hn with h|h|h
 · exact absurd h.symm e
 · exact absurd h.symm f
 · exact A6 h
lemma ij {m T:ℕ}:∀ (k t:ℕ) (S:I ℕ),Min R m T k t S->2≤ S.card -> (∃ k0 d a b S1,k=k0+1∧Bi R d a b S S1∧Live R m T k0 t S1) ∨ (∃ k0 t0 a d c S1 S2,k=k0+2∧t=t0+1∧Un m a S S1∧Bi R d (a^^^m) c S1 S2∧Live R m T k0 t0 S2) ∨ (∃ k0 t0 a a' d S1 S2 S3,k=k0+3∧t=t0+2∧Un m a S S1∧a'≠a^^^m∧Un m a' S1 S2 ∧ Bi R d (a^^^m) (a'^^^m) S2 S3∧Live R m T k0 t0 S3):=by
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih =>
 intro t S hS hc;obtain⟨hl,hm⟩:=hS
 cases hl with
 | stop=>simp at hc
 | @bi k t d a b U hab hal hl=>exact A5 ⟨k,d,a,b,_,rfl,⟨hab,U,rfl,rfl,hal⟩,hl⟩
 | @un k t a U hl =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:=hu.fresh hl hm;have hn:a^^^m∉insert a U:=λ h=>hf (a8 _ _ (by simpa using h));have f:=hu.min hl hm;have q2:∀ c:ℕ,c^^^m^^^m=c:=λ c=>by simp
  have q3:2≤ (insert (a^^^m) U).card:=by have h1:=C0 a U;rw[A1 (λ h=>hn (by simp[h]))];omega
  generalize hS1:insert (a^^^m) U=S1 at *
  have n:a^^^m∈S1:=by rw[<-hS1];simp
  have h6:=lk hu hn
  have h8:∀ {c k2 t2 S2},Un m c S1 S2->Live R m T k2 t2 S2->k=k2+1->t=t2+1->c≠a^^^m∧c^^^m≠a^^^m:=by
   intro c k2 t2 S2 h2 hl2 hk ht';constructor
   · rintro rfl;have v:=h2.sub.2;rw[q2] at v;apply hm (k2+1) (t2+1) (by omega) (by omega) (by omega);refine .un (a:=a) (a8 _ _ (by simp)) (hl2.steps.widen λ x hx=>?_);have h3:=v hx;have h4:x∈insert a (insert (a^^^m) U):=by rw[hS1];exact h3
     simp at h4
     rcases h4 with rfl|rfl|h4
     · exact A6 (a8 _ _ (by simp))
     · exact A5 rfl
     · exact A6 (a8 _ _ (by simp[h4]))
   · intro e;exact h2.fresh hl2 (by rw[<-hk,<-ht'];exact f.2) (a8 _ _ (by rw[e];simpa using n))
  rcases ih k (by omega) t S1 f q3 with
   ⟨k0,d,x,y,S2,rfl,hb,hl2⟩|⟨k0,t0,c,d,y,S2,S3,rfl,rfl,h1,hb,hl2⟩ |
   ⟨k0,t0,c,c',d,S2,S3,S4,rfl,rfl,h1,hne,h2,hb,hl2⟩
  · by_cases hx:x=a^^^m
    · subst hx;exact A6 (A5 ⟨k0,t,a,d,y,S1,S2,rfl,rfl,hu,hb,hl2⟩)
    by_cases hy:y=a^^^m
    · subst hy;exact A6 (A5 ⟨k0,t,a,d,x,S1,S2,rfl,rfl,hu,hb.symm,hl2⟩)
    have hg:op d x y≠a^^^m:=λ e=>hb.fresh hl2 f.2 (a8 _ _ (by rw[e];simpa using n));refine A5 ⟨k0+1,d,x,y,ja a (a^^^m) S2,rfl,?_,?_⟩
    · rw[<-h6];exact jb hb hx hy hg
    · exact(bx (dq hb n hx hy)).live hl2
  · have z:=hb.live hl2;obtain⟨n1,n2⟩:=h8 h1 z rfl rfl;have h5:=h1.min z f.2
    by_cases hy:y=a^^^m
    · subst hy;exact A6 (A6 ⟨k0,t0,a,c,d,S1,S2,S3,rfl,rfl,hu,n1,h1,hb.symm,hl2⟩)
    have h0:=er h1 n n1;have hg:op d (c^^^m) y≠a^^^m:=λ e=>hb.fresh hl2 h5.2 (a8 _ _ (by rw[e];simpa using h0));refine A6 (A5 ⟨k0+1,t0+1,c,d,y,ja a (a^^^m) S2,ja a (a^^^m) S3,rfl,rfl,?_,jb hb n2 hy hg,?_⟩)
    · rw[<-h6];exact jc h1 n1 n2
    · exact(bx (dq hb h0 n2 hy)).live hl2
  · have z:=hb.live hl2;have h9:=h2.live z;obtain⟨n1,n2⟩:=h8 h1 h9 rfl rfl;have h5:=h1.min h9 f.2;have h0:=er h1 n n1;have q5:=h2.min z h5.2
    have n3:c'≠a^^^m:=by
     rintro rfl;have v:=h2.sub.2;rw[q2] at v;obtain⟨q4,h7⟩:=h1.sub
     have q0:c∈insert a U:=by
      have:c∈insert (a^^^m) U:=by rw[hS1];exact q4
      simp at this⊢;exact A6 (this.resolve_left n1)
     apply hm (k0+1+1+1) (t0+2) (by omega) (by omega) (by omega);refine .un (a:=a) (a8 _ _ (by simp)) (.un (a:=c) (A6 (a8 _ _ (by simpa using q0))) (z.steps.widen λ x hx=>?_))
     have h3:x=a∨x=c^^^m∨x∈S1:=by
      have:=v hx;simp at this
      rcases this with h|h
      · exact A5 h
      · have:=h7 h;simp at this;exact A6 this
     rcases h3 with rfl|rfl|h3
     · exact A6 (A6 (a8 _ _ (by simp)))
     · exact A5 rfl
     · rw[<-hS1] at h3;simp at h3
       rcases h3 with rfl|h3
       · exact A6 (A5 rfl)
       · exact A6 (A6 (a8 _ _ (by simp[h3])))
    have n4:c'^^^m≠a^^^m:=λ e=>h2.fresh z h5.2 (a8 _ _ (by rw[e];simpa using h0));have q1:=er h2 h0 n3;have hg:op d (c^^^m) (c'^^^m)≠a^^^m:=λ e=>hb.fresh hl2 q5.2 (a8 _ _ (by rw[e];simpa using q1))
    refine A6 (A6 ⟨k0+1,t0+1,c,c',d,ja a (a^^^m) S2,ja a (a^^^m) S3,ja a (a^^^m) S4,rfl,rfl,?_,hne,
     jc h2 n3 n4,jb hb n2 n4 hg,?_⟩)
    · rw[<-h6];exact jc h1 n1 n2
    · exact(bx (dq hb q1 n2 n4)).live hl2
lemma u5 (d:J)(a b n:ℕ):op d a b&&&n=op d (a&&&n) (b&&&n):=by
 apply A7;intro i
 cases d<;>simp[a9]<;>grind
lemma s9 {m n:ℕ}(hn:n&&&m=n)(a:ℕ):(a^^^m)&&&n=(a&&&n)^^^n:=by
 apply A7;intro i;have:=congrArg (λ x=>x.testBit i) hn;simp at this⊢
 grind
abbrev l7 (n x:ℕ):Prop:=x&&&n=0∨x&&&n=n
def Im (n:ℕ)(S:Finset ℕ):Set ℕ:=(λ x=>x&&&n) '' (S:Set ℕ)
lemma l8 {n x:ℕ}{S:I ℕ}(h:x∈S):x&&&n∈C n (Im n S):=A5 ⟨x,by simpa using h,rfl⟩
lemma jg {n x:ℕ}{S:Set ℕ}(h:l7 n x):x&&&n∈C n S:=by rcases h with h|h<;>simp[C,h]
lemma dk {m n a:ℕ}(hn:n&&&m=n):l7 n (a^^^m) ↔ l7 n a:=by
 unfold l7;rw[s9 hn];constructor
 · rintro (h|h)
   · right;have:=congrArg (·^^^n) h;simpa using this
   · left;have:=congrArg (·^^^n) h;simpa using this
 · rintro (h|h)<;>simp[h]
lemma ix {n a b:ℕ}(d:J)(e:l7 n a) : op d a b&&&n=0∨op d a b&&&n=n∨op d a b&&&n=b&&&n:=by
 rw[u5]
 rcases e with h|h<;>rw[h]<;>cases d
 · left;simp[op]
 · right;right;simp[op]
 · right;right;apply A7;intro i;simp[op]
 · right;left;apply A7;intro i;simp[op]
lemma jz {n a b:ℕ}(d:J)(e:l7 n a)(hb:l7 n b):l7 n (op d a b):=by
 rcases ix (b:=b) d e with h|h|h
 · exact A5 h
 · exact A6 h
 · unfold l7 at hb⊢;rw[h];exact hb
lemma bu {n a b:ℕ}{S:I ℕ}(d:J)(h:l7 n a∨l7 n b)(f:a∈S)(hb:b∈S) : op d a b&&&n∈C n (Im n S):=by
 rcases h with h|h
 · rcases ix (b:=b) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact l8 hb
 · rw[f9]
   rcases ix (b:=a) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact l8 f
lemma k5 {n g:ℕ}{S S':I ℕ}{Q:Set ℕ}(h:S'⊆insert g S)(hg:g&&&n∈Q)(d:C n (Im n S)⊆Q):C n (Im n S')⊆Q:=by
 rintro x (⟨y,hy,rfl⟩|hx)
 · have:=h hy;simp at this
   rcases this with rfl|h'
   · exact hg
   · exact d (l8 h')
 · exact d (A6 hx)
inductive SolB (m T:ℕ):ℕ->ℕ->Set ℕ->Prop
 | done {q u:ℕ} {S:Set ℕ}:T∈S->SolB m T q u S
 | un {q u:ℕ} {S:Set ℕ} {a:ℕ}:a∈S->SolB m T q u (insert (a^^^m) S)->SolB m T (q+1) (u+1) S
 | bi {q u:ℕ} {S:Set ℕ} {d:Bool} {a b:ℕ}:a∈S->b∈S ->
   SolB m T q u (insert (op d a b) S)->SolB m T (q+1) u S
lemma SolB.mono {m T q u:ℕ}{S:Set ℕ}(h:SolB m T q u S) : ∀ {q' u':ℕ} {S':Set ℕ},q≤ q'->u≤ u'->S⊆S'->SolB m T q' u' S':=by
 induction h with
 | done h=>intro q' u' S' _ _ hs;exact .done (hs h)
 | un h _ ih =>intro q' u' S' hq hu hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;obtain⟨v,rfl⟩:∃ v,u'=v+1:=⟨u' - 1,by omega⟩;exact .un (hs h) (ih (by omega) (by omega) (F6 hs))
 | bi h1 h2 _ ih =>intro q' u' S' hq hu hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .bi (hs h1) (hs h2) (ih (by omega) hu (F6 hs))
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
  · refine⟨k+1,by omega,t+1,by omega,insert a (S1.erase (a^^^m)),?_,.un (by rwa[D3 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    · exact ha
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,by omega,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
 | @bi q u S d a b ha hb _ ih =>
  obtain⟨k,hk,t,ht,S1,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  · by_cases f:a=b
    · subst f;rw[aq] at hs;exact⟨k,by omega,t,ht,S1,λ x hx=>(hs hx).elim (λ e=>e ▸ ha) id,hl⟩
    refine⟨k+1,by omega,t,ht,insert a (insert b (S1.erase (op d a b))),?_,.bi f (ti _ _ _) (by rwa[D3 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    · exact ha
    · exact hb
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,ht,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
lemma SolB.sol {m T q u:ℕ}{S:Set ℕ}(h:SolB m T q u S):Sol Z0 m T q S:=by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb (ti _ _ _) ih
lemma Live.t_le {m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):t≤ k:=by induction h<;>omega
section proj
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.im {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:SolB n (T&&&n) q u (C n (Im n S'))) : SolB n (T&&&n) (q+1) (u+1) (C n (Im n S)):=by obtain⟨ha,d⟩:=h.sub;refine .un (l8 ha) (e.mono le_rfl le_rfl (k5 d ?_ (J7 _ _)));rw[s9 hn];exact A5 rfl
omit hn in
lemma Bi.im {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(f:SolB n (T&&&n) q u (C n (Im n S'))) : SolB n (T&&&n) (q+1) u (C n (Im n S)):=by obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (l8 ha) (l8 hb) (f.mono le_rfl le_rfl (k5 e ?_ (J7 _ _)));rw[u5];exact A5 rfl
lemma Un.kill {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(d:l7 n a)(e:SolB n (T&&&n) q u (C n (Im n S'))) : SolB n (T&&&n) q (u+1) (C n (Im n S)) :=
 e.mono le_rfl (Nat.le_succ u) (k5 h.sub.2 (jg ((dk hn).2 d)) H6)
omit hn in
lemma Bi.kill {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:l7 n a∨l7 n b)(f:SolB n (T&&&n) q u (C n (Im n S'))):SolB n (T&&&n) q u (C n (Im n S)) :=
 f.mono le_rfl le_rfl (k5 h.sub.2.2 (bu d e h.sub.1 h.sub.2.1) H6)
lemma Min.const (v:T&&&n≠0)(z:T&&&n≠n){k t:ℕ}{S:I ℕ}(h:Min R m T k t S) : ∃ q,q+(S.filter (l7 n)).card≤ k∧SolB n (T&&&n) q t (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine⟨0,?_,.done (l8 (by simp))⟩;rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx;rintro (h|h);exacts [v h,z h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2
  have h1:(U.filter (l7 n)).card≤ ((insert (a^^^m) U).filter (l7 n)).card :=G1 (H2 _ (H3 _ _))
  by_cases hc:l7 n a
  · refine⟨q,?_,hu.kill hn hc hs⟩;rw[C3,D6 hc];have:=C0 a (U.filter (l7 n));omega
  · refine⟨q+1,?_,hu.im hn hs⟩;rw[C3,E8 hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (a8 _ _ (by simp[h]))
  have h1:(U.filter (l7 n)).card≤ ((insert (op d a b) U).filter (l7 n)).card :=G1 (H2 _ (H3 _ _))
  have ca:=C0 a (U.filter (l7 n));have cb:=C0 b (U.filter (l7 n))
  by_cases f:l7 n a
  · refine⟨q,?_,hu.kill (A5 f) hs⟩;rw[C3,D6 f,C3]
    by_cases e:l7 n b
    · rw[D6 e];rw[C3,D6 (jz d f e),A1 (by simp[hf])] at hq;have:=C0 a (insert b (U.filter (l7 n)));omega
    · rw[E8 e];omega
  · rw[C3,E8 f,C3]
    by_cases e:l7 n b
    · refine⟨q,?_,hu.kill (A6 e) hs⟩;rw[D6 e];omega
    · refine⟨q+1,?_,hu.im hs⟩;rw[E8 e];omega
end proj
section countProjection
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.stepIm {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) (u+1) (C n (Im n S)):=by obtain⟨ha,d⟩:=h.sub;refine .un (l8 ha) (e.widen (k5 d ?_ (J7 _ _)));rw[s9 hn];exact A5 rfl
omit hn in
lemma Bi.stepIm {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(f:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) u (C n (Im n S)):=by obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (l8 ha) (l8 hb) (f.widen (k5 e ?_ (J7 _ _)));rw[u5];exact A5 rfl
lemma Un.stepKill {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(d:l7 n a)(e:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 e.widen (k5 h.sub.2 (jg ((dk hn).2 d)) H6)
omit hn in
lemma Bi.stepKill {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:l7 n a∨l7 n b)(f:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 f.widen (k5 h.sub.2.2 (bu d e h.sub.1 h.sub.2.1) H6)
lemma Min.projectCount (v:T&&&n≠0)(z:T&&&n≠n){k t:ℕ}{S:I ℕ}(h:Min R m T k t S) : ∃ q u,u≤ t∧q+(S.filter (l7 n)).card+t≤ k+u∧Steps n (T&&&n) q u (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine⟨0,0,le_rfl,?_,.done (l8 (by simp))⟩;rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx;rintro (h|h);exacts [v h,z h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (a8 _ _ (by simp[h]))
  have h1:(U.filter (l7 n)).card≤ ((insert (a^^^m) U).filter (l7 n)).card :=G1 (H2 _ (H3 _ _))
  by_cases hc:l7 n a
  · refine⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩;rw[C3,D6 ((dk hn).2 hc),A1 (by simp[hf])] at hq;rw[C3,D6 hc];have:=C0 a (U.filter (l7 n));omega
  · refine⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩;rw[C3,E8 hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (a8 _ _ (by simp[h]))
  have h1:(U.filter (l7 n)).card≤ ((insert (op d a b) U).filter (l7 n)).card :=G1 (H2 _ (H3 _ _))
  have ca:=C0 a (U.filter (l7 n));have cb:=C0 b (U.filter (l7 n))
  by_cases f:l7 n a
  · refine⟨q,u,hu',?_,hu.stepKill (A5 f) hs⟩;rw[C3,D6 f,C3]
    by_cases e:l7 n b
    · rw[D6 e];rw[C3,D6 (jz d f e),A1 (by simp[hf])] at hq;have:=C0 a (insert b (U.filter (l7 n)));omega
    · rw[E8 e];omega
  · rw[C3,E8 f,C3]
    by_cases e:l7 n b
    · refine⟨q,u,hu',?_,hu.stepKill (A6 e) hs⟩;rw[D6 e];omega
    · refine⟨q+1,u,hu',?_,hu.stepIm hs⟩;rw[E8 e];omega
end countProjection
lemma Min.proper {m T k t:ℕ}(e:T&&&m=T)(v:T≠0)(z:T≠m){S:I ℕ}(f:∀ x∈S,x&&&m=x)(h:Min R m T k t S):0∉S∧m∉S:=by
 obtain⟨q,u,hu,hq,hs⟩:=h.projectCount (n:=m) (by simp) (by rwa[e]) (by rwa[e])
 have hi:Im m S=(S:Set ℕ):=by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩;have:=f y hy;simp only;rw[this];exact hy
  · intro hx;exact⟨x,hx,f x hx⟩
 rw[hi,e] at hs
 have d:∀ x∈S,¬ l7 m x:=by intro x hx hc;have:0< (S.filter (l7 m)).card:=Finset.card_pos.2 ⟨x,by simp[hx,hc]⟩;exact h.2 q u hu (by omega) (by omega) hs
 exact⟨λ h0=>d 0 h0 (A5 (by simp)),λ h1=>d m h1 (A6 (by simp))⟩
def a6 (N:ℕ)(d:Bool)(w i:ℕ):Bool := bif d then xor (w.testBit i) (w.testBit (N+i)) else w.testBit i&&!w.testBit (N+i)
def pos' (t:ℕ):Bool:=decide (0< t)
section cov
variable {N m T i:ℕ} (m1:m.testBit i=true) (m2:m.testBit (N+i)=true)
 (t1:T.testBit i=true) (t2:T.testBit (N+i)=false)
include t1 t2 m1 m2
lemma Live.cov {k t:ℕ}{S:I ℕ}(h:Live R m T k t S):∃ w∈S,a6 N (pos' t) w i=true:=by
 induction h with
 | stop=>exact⟨T,by simp,by simp[a6,pos',t1,t2]⟩
 | @un k t a U _ ih =>
  obtain⟨w,hw,hs⟩:=ih
  have e:a6 N true w i=true:=by revert hs;cases pos' t<;>simp[a6]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
  simp at hw
  rcases hw with rfl|hw
  · refine⟨a,by simp,?_⟩;revert e;simp[a6,pos',m1,m2]
  · exact⟨w,by simp[hw],by simpa[pos'] using e⟩
 | @bi k t d a b U _ _ _ ih =>
  obtain⟨w,hw,hs⟩:=ih;simp at hw
  rcases hw with rfl|hw
  · by_cases ha:a6 N (pos' t) a i=true
    · exact⟨a,by simp,ha⟩
    · refine⟨b,by simp,?_⟩;revert hs ha;unfold a6;simp only[a9]
      cases pos' t<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
  · exact⟨w,by simp[hw],hs⟩
end cov
def Uq (N:ℕ)(e:Bool)(S:Finset ℕ)(a i:ℕ):Prop := a6 N e a i=true∧∀ c∈S,c≠a->a6 N e c i=false
lemma n0 {N w i:ℕ}(e:J)(h:a6 N e w i=true):a6 N true w i=true:=by revert h;cases e<;>simp[a6]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
section rect
variable {N m T:ℕ}
def Lg (N m T i:ℕ):Prop:=m.testBit i=true∧m.testBit (N+i)=true∧T.testBit i=true∧T.testBit (N+i)=false
lemma jj {a b k t c i:ℕ}{d e:J}{U:I ℕ}(z:e=true∨e=pos' t)(hl:Live R m T k t (insert (op d a b) U))(v:a∉U)(hb:b∉U)(n:Lg N m T i)(hc:c∈insert a (insert b U))(h:Uq N e (insert a (insert b U)) c i) : Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=hl.cov n.1 n.2.1 n.2.2.1 n.2.2.2
 have hs:a6 N e w i=true:=by
  rcases z with rfl|rfl
  · exact n0 _ hs
  · exact hs
 by_cases f:c=a∨c=b
 · rw[D6 f]
   have hU:∀ x∈U,a6 N e x i=false:=by
    intro x hx;refine h.2 x (by simp[hx]) ?_;rintro rfl
    rcases f with rfl|rfl;exacts [v hx,hb hx]
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,λ x hx hne=>?_⟩;simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw] at hs;simp at hs
 · rw[E8 f];push Not at f;refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · have h1:=h.2 a (by simp) (C1 f.1);have h2:=h.2 b (by simp) (C1 f.2);revert h1 h2;unfold a6;simp only[a9]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma q9 {a c i:ℕ}{U:I ℕ}(f:Lg N m T i)(k:a∉U)(n:c∈insert a U)(h:Uq N true (insert a U) c i) : Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 have hn:a6 N true (a^^^m) i=a6 N true a i:=by simp[a6,f.1,f.2.1]
 by_cases d:c=a
 · rw[D6 d];subst d;refine⟨by rw[hn];exact h.1,λ x hx hne=>?_⟩;simp at hx;exact h.2 x (by simp[hx.resolve_left hne]) (λ e=>k (e ▸ hx.resolve_left hne))
 · rw[E8 d];refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (C1 d)
   · exact h.2 x (by simp[hx]) hne
lemma c6 {x y g c:ℕ}{U:I ℕ}(d:c∈insert x (insert y U)) : (if c=x∨c=y then g else c)∈insert g U:=by
 split_ifs with h
 · simp
 · simp only[A4] at d⊢;grind
lemma y9 {x y g a b:ℕ}{U:I ℕ}(hg:g∉U)(e:a∈insert x (insert y U))(hb:b∈insert x (insert y U))(d:a≠b)(h:¬ ((a=x∨a=y)∧(b=x∨b=y))) : (if a=x∨a=y then g else a)≠(if b=x∨b=y then g else b):=by
 simp only[A4] at e hb
 split_ifs with p q q
 · exact absurd ⟨p,q⟩ h
 · rintro rfl;grind
 · rintro rfl;grind
 · exact d
lemma w7 {a b k t:ℕ}{d:J}{U:I ℕ}(f:a≠b)(n:Al R d a b)(z:Live R m T k t (insert (op d a b) U))(hm:a5 m T (k+1) t (C m ((insert a (insert b U):I ℕ):Set ℕ)))(v:(insert a (insert b U)).card+t=k+2) : a∉U∧b∉U∧op d a b∉U∧(insert (op d a b) U).card+t=k+1∧Min R m T k t (insert (op d a b) U):=by
 have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨f,U,rfl,rfl,n⟩;have hf:op d a b∉U:=λ h=>hu.fresh z hm (a8 _ _ (by simp[h]));have e:=hu.min z hm;have hs:=e.size.1;rw[A1 hf] at hs⊢
 have h1:=C0 a (insert b U);have h2:=C0 b U;have ha:a∉insert b U:=λ h=>by rw[B2 h] at v;omega
 have hb:b∉U:=λ h=>by rw[B2 h] at v h1;omega
 exact⟨λ h=>ha (by simp[h]),hb,hf,by omega,e⟩
lemma cf {a k t:ℕ}{U:I ℕ}(e:Live R m T k t (insert (a^^^m) U))(f:a5 m T (k+1) (t+1) (C m ((insert a U:I ℕ):Set ℕ)))(n:(insert a U).card+(t+1)=k+2) : a∉U∧a^^^m∉U∧(insert (a^^^m) U).card+t=k+1∧Min R m T k t (insert (a^^^m) U):=by
 have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh e f (a8 _ _ (by simp[h]));have d:=hu.min e f;have hs:=d.size.1;rw[A1 hf] at hs⊢
 have h1:=C0 a U;have ha:a∉U:=λ h=>by rw[B2 h] at n;omega
 exact⟨ha,hf,by omega,d⟩
lemma yw {k:ℕ}{S:I ℕ}(f:Live R m T k 0 S)(hm:a5 m T k 0 (C m (S:Set ℕ)))(v:S.card=k+1){i1 i2 j1 j2:ℕ}(h1:Lg N m T i1)(h2:Lg N m T i2)(h3:Lg N m T j1)(h4:Lg N m T j2) : ∀ {a b:ℕ},a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> Uq N false S a i1->Uq N false S b i2->Uq N false S a j1->Uq N false S b j2->False:=by
 generalize ht:0=t at f
 induction f with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | un=>omega
 | @bi k t d x y U hxy hal f ih =>
  subst ht;intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',n⟩:=w7 hxy hal f hm (by simpa using v)
  have tr:∀ {c i},Lg N m T i->c∈insert x (insert y U)->Uq N false (insert x (insert y U)) c i ->
    Uq N false (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi v h=>jj (A6 (by simp[pos'])) f hx hy hi v h
  by_cases e:(a=x∨a=y)∧(b=x∨b=y)
  · have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4;rw[D6 e.1] at v1 v3;rw[D6 e.2] at v2 v4
    have z:op d x y=op d a b:=by
     rcases e with ⟨rfl|rfl,rfl|rfl⟩
     · exact absurd rfl hab
     · rfl
     · exact f9 _ _ _
     · exact absurd rfl hab
    rw[z] at v1 v2 v3 v4;have e1:=r1 b hb;have e2:=r2 b hb;have n1:=u1.2 b hb (C1 hab);have n3:=u3.2 b hb (C1 hab);have s1:=v1.1;have s3:=v3.1;have s2:=u2.1;have s4:=u4.1;revert e1 e2 n1 n3 s1 s3 s2 s4;unfold a6;simp only[a9]
    cases d<;>simp<;>grind
  · refine ih n.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    · exact c6 ha
    · exact c6 hb
    · exact y9 hg ha hb hab e
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[a9,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[a9,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
lemma dh {k t:ℕ}{S:I ℕ}(f:Live R m T k t S)(hm:a5 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1){i j:ℕ}(v:Lg N m T i)(z:Lg N m T j) : ∀ {a:ℕ},a∈S->Uq N true S a i->Uq N true S a j->a.testBit i=a.testBit j:=by
 induction f with
 | stop=>intro a ha _ _;simp at ha;subst ha;rw[v.2.2.1,z.2.2.1]
 | @un k t x U f ih =>
  intro a ha u1 u2;obtain⟨hx,hg,hc',e⟩:=cf f hm (by omega)
  have:=ih e.2 hc' (a:=if a=x then x^^^m else a) (by split_ifs with h<;>simp at ha⊢;grind)
   (q9 v hx ha u1) (q9 z hx ha u2)
  split_ifs at this with h
  · subst h;simpa[v.1,z.1] using this
  · exact this
 | @bi k t d x y U hxy hal f ih =>
  intro a ha u1 u2;obtain⟨hx,hy,hg,hc',e⟩:=w7 hxy hal f hm (by omega);have v1:=jj (A5 rfl) f hx hy v ha u1;have v2:=jj (A5 rfl) f hx hy z ha u2;have:=ih e.2 hc' (c6 ha) v1 v2
  split_ifs at this v1 v2 with h
  · obtain⟨b,hb,n,h0⟩:∃ b∈insert x (insert y U),b≠a∧op d x y=op d a b:=by
     rcases h with rfl|rfl
     · exact⟨y,by simp,C1 hxy,rfl⟩
     · exact⟨x,by simp,hxy,f9 _ _ _⟩
    rw[h0] at this v1 v2;have n1:=u1.2 b hb n;have n2:=u2.2 b hb n;have s1:=v1.1;have s2:=v2.1;have p1:=u1.1;have p2:=u2.1;revert this n1 n2 s1 s2 p1 p2;unfold a6;simp only[a9]
    cases d<;>simp<;>grind
  · exact this
lemma yx {k t:ℕ}{S:I ℕ}(z:Live R m T k t S)(hm:a5 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1){i1 i2 j1 j2:ℕ}(h1:Lg N m T i1)(h2:Lg N m T i2)(h3:Lg N m T j1)(h4:Lg N m T j2) : ∀ {a b:ℕ},a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> Uq N true S a i1->Uq N true S b i2->Uq N true S a j1->Uq N true S b j2->False:=by
 induction z with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t x U z ih =>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hg,hc',n⟩:=cf z hm (by omega);refine ih n.2 hc' ?_ ?_ ?_ ?_ ?_ (q9 h1 hx ha u1) (q9 h2 hx hb u2) (q9 h3 hx ha u3) (q9 h4 hx hb u4)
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
  intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',n⟩:=w7 hxy hal z hm (by omega)
  have tr:∀ {c i},Lg N m T i->c∈insert x (insert y U)->Uq N true (insert x (insert y U)) c i ->
    Uq N true (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi hc h=>jj (A5 rfl) z hx hy hi hc h
  by_cases f:(a=x∨a=y)∧(b=x∨b=y)
  · have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4;rw[D6 f.1] at v1 v3;rw[D6 f.2] at v2 v4;have v:=dh z n.2 hc' h1 h3 (by simp) v1 v3
    have h6:op d x y=op d a b:=by
     rcases f with ⟨rfl|rfl,rfl|rfl⟩
     · exact absurd rfl hab
     · rfl
     · exact f9 _ _ _
     · exact absurd rfl hab
    rw[h6] at v1 v2 v3 v4 v;have e1:=r1 a ha;have e2:=r2 a ha;have h0:=r1 b hb;have h5:=r2 b hb;have n1:=u1.2 b hb (C1 hab);have n3:=u3.2 b hb (C1 hab);have n2:=u2.2 a ha hab;have n4:=u4.2 a ha hab;have s1:=v1.1;have s3:=v3.1;have s2:=v2.1;have s4:=v4.1;have p1:=u1.1;have p2:=u2.1;have p3:=u3.1;have p4:=u4.1;revert e1 e2 h0 h5 n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 v;unfold a6;simp only[a9]
    cases d<;>simp<;>grind
  · refine ih n.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    · exact c6 ha
    · exact c6 hb
    · exact y9 hg ha hb hab f
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[a9,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[a9,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
end rect
section ev
variable {N m T:ℕ}
def Ht (N m T:ℕ)(e:Bool)(S:Finset ℕ)(a b:ℕ):Prop:=∃ i1 i2 j1 j2,Lg N m T i1∧Lg N m T i2∧Lg N m T j1∧Lg N m T j2 ∧ (∀ w∈S,w.testBit i1=w.testBit i2)∧(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧ Uq N e S a i1∧Uq N e S b i2∧Uq N e S a j1∧Uq N e S b j2∧a.testBit i1=a.testBit j1∧b.testBit i2=b.testBit j2
lemma Ht.symm {e:J}{S:I ℕ}{a b:ℕ}(h:Ht N m T e S a b):Ht N m T e S b a:=by obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;exact⟨i2,i1,j2,j1,l2,l1,l4,l3,λ w hw=>(r1 w hw).symm,λ w hw=>(r2 w hw).symm,u2,u1,u4,u3,p2,p1⟩
lemma d8 {a b k t c i:ℕ}{d e:J}{U:I ℕ}(he:e=true∨e=pos' t)(hl:Live R m T k t (insert (op d a b) U))(n:Lg N m T i)(hc:c∈insert a (insert b U))(v:c=a->a∉U)(z:c=b->b∉U)(h:Uq N e (insert a (insert b U)) c i) : Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=hl.cov n.1 n.2.1 n.2.2.1 n.2.2.2
 have hs:a6 N e w i=true:=by
  rcases he with rfl|rfl
  · exact n0 _ hs
  · exact hs
 by_cases f:c=a∨c=b
 · rw[D6 f]
   have h0:c∉U:=by rcases f with rfl|rfl;exacts [v rfl,z rfl]
   have hU:∀ x∈U,a6 N e x i=false:=by intro x hx;refine h.2 x (by simp[hx]) ?_;rintro rfl;exact h0 hx
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,λ x hx hne=>?_⟩;simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw] at hs;simp at hs
 · rw[E8 f];push Not at f;refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · have v:=h.2 a (by simp) (C1 f.1);have z:=h.2 b (by simp) (C1 f.2);revert v z;unfold a6;simp only[a9]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma el {a b i:ℕ}{d e:J}(f:a6 N e a i=true)(hb:a6 N e b i=false)(h:a6 N e (op d a b) i=true) : (op d a b).testBit i=a.testBit i:=by
 revert f hb h;unfold a6;simp only[a9]
 cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
  cases b.testBit (N+i)<;>simp
lemma i7 {a b c i:ℕ}{d e:J}{U:I ℕ}(k:a≠b)(h:Uq N e (insert a (insert b U)) c i)(n:Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i) : (if c=a∨c=b then op d a b else c).testBit i=c.testBit i:=by
 by_cases f:c=a∨c=b
 · rw[D6 f] at n⊢
   rcases f with rfl|rfl
   · exact el h.1 (h.2 b (by simp) (C1 k)) n.1
   · rw[f9] at n⊢
     exact el h.1 (h.2 a (by simp) k) n.1
 · rw[E8 f]
lemma be {a b k t n v:ℕ}{d e:J}{U:I ℕ}(f:a≠b)(he:e=true∨e=pos' t)(hl:Live R m T k t (insert (op d a b) U))(h3:n∈insert a (insert b U))(h4:v∈insert a (insert b U))(h1:n=a->a∉U)(z:n=b->b∉U)(h2:v=a->a∉U)(h0:v=b->b∉U)(h:Ht N m T e (insert a (insert b U)) n v) : Ht N m T e (insert (op d a b) U) (if n=a∨n=b then op d a b else n) (if v=a∨v=b then op d a b else v):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=d8 he hl l1 h3 h1 z u1;have v2:=d8 he hl l2 h4 h2 h0 u2;have v3:=d8 he hl l3 h3 h1 z u3;have v4:=d8 he hl l4 h4 h2 h0 u4;refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,v1,v2,v3,v4,?_,?_⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[a9,r1 a (by simp),r1 b (by simp)]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[a9,r2 a (by simp),r2 b (by simp)]
   · exact r2 w (by simp[hw])
 · rw[i7 f u1 v1,i7 f u3 v3,p1]
 · rw[i7 f u2 v2,i7 f u4 v4,p2]
lemma fq {a b k t:ℕ}{d e:J}{U:I ℕ}(f:a≠b)(v:e=true∨e=pos' t)(z:Live R m T k t (insert (op d a b) U))(n:a∉U)(hb:b∉U)(h:Ht N m T e (insert a (insert b U)) a b):False:=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=(d8 v z l1 (by simp) (λ_=>n) (λ_=>hb) u1).1;have v2:=(d8 v z l2 (by simp) (λ_=>n) (λ_=>hb) u2).1;have v3:=(d8 v z l3 (by simp) (λ_=>n) (λ_=>hb) u3).1;have v4:=(d8 v z l4 (by simp) (λ_=>n) (λ_=>hb) u4).1;simp only[true_or,or_true,if_true] at v1 v2 v3 v4;have e1:=r1 a (by simp);have e2:=r2 a (by simp);have h0:=r1 b (by simp);have h1:=r2 b (by simp);have n1:=u1.2 b (by simp) (C1 f);have n3:=u3.2 b (by simp) (C1 f);have n2:=u2.2 a (by simp) f;have n4:=u4.2 a (by simp) f;have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;revert e1 e2 h0 h1 n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2;unfold a6;simp only[a9]
 cases e<;>cases d<;>simp<;>grind
lemma s8 {a c i:ℕ}{U:I ℕ}(e:Lg N m T i)(f:c=a->a∉U)(k:c∈insert a U)(h:Uq N true (insert a U) c i) : Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 by_cases d:c=a
 · exact q9 e (f d) k h
 · rw[E8 d];have hn:a6 N true (a^^^m) i=a6 N true a i:=by simp[a6,e.1,e.2.1]
   refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (C1 d)
   · exact h.2 x (by simp[hx]) hne
lemma am2 {a d e:ℕ}{U:I ℕ}(f:d∈insert a U)(k:e∈insert a U)(n:d=a->a∉U)(t:e=a->a∉U)(h:Ht N m T true (insert a U) d e) : Ht N m T true (insert (a^^^m) U) (if d=a then a^^^m else d) (if e=a then a^^^m else e):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have pp:∀ {c i j:ℕ},m.testBit i=true->m.testBit j=true->c.testBit i=c.testBit j ->
   (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:=by
  intro c i j m1 m2 p
  split_ifs with h
  · subst h;simp[m1,m2,p]
  · exact p
 refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,s8 l1 n f u1,s8 l2 t k u2,s8 l3 n f u3,s8 l4 t k u4,
  pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r1 a (by simp),l1.1,l2.1]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r2 a (by simp),l3.2.1,l4.2.1]
   · exact r2 w (by simp[hw])
lemma ev {e:J}{k t:ℕ}{S:I ℕ}(z:Live R m T k t S)(hm:a5 m T k t (C m (S:Set ℕ)))(he:e=true∨t=0) : ∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k+1∧(∀ a∈S,f a≤ x)∧∀ a∈S,∀ b∈S,a≠b->Ht N m T e S a b->f a≠f b:=by
 induction z with
 | stop =>refine⟨0,λ_=>0,by simp,by simp,?_⟩;intro a ha b hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U z ih =>
  have h7:e=true:=he.resolve_right (by omega);subst h7;have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh z hm (a8 _ _ (by simp[h]));have h3:=hu.min z hm;obtain⟨x,f,hx,n,hc⟩:=ih h3.2 (A5 rfl);rw[A1 hf] at hx
  have sm:∀ {i1 i2:ℕ},m.testBit i1=true->m.testBit i2=true->(∀ w∈insert a U,w.testBit i1=w.testBit i2) ->
    ∀ w∈insert (a^^^m) U,w.testBit i1=w.testBit i2:=by
   intro i1 i2 m1 m2 r w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r a (by simp),m1,m2]
   · exact r w (by simp[hw])
  by_cases ha:a∈U
  · have eS:insert a U=U:=B2 ha;refine⟨x+1,λ c=>if c=a then x+1 else f c,by rw[eS];omega,?_,?_⟩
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
           · have hn:a6 N true (a^^^m) i=a6 N true a i:=by simp[a6,hi.1,hi.2.1]
             rw[hn];exact h.2 a (by simp) (C1 v)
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
      exact⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,q9 l1 ha h1 u1,q9 l2 ha h2 u2,q9 l3 ha h1 u3,q9 l4 ha h2 u4,
       pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 | @bi k t d a b U hab hal z ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have h8:op d a b∉insert a (insert b U):=λ h=>hu.fresh z hm (a8 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h8 (by simp[h]);have h3:=hu.min z hm
  have h0:e=true∨e=pos' t:=by
   rcases he with h|h
   · exact A5 h
   · subst h;cases e<;>simp[pos']
  obtain⟨x,f,hx,n,hc⟩:=ih h3.2 he;rw[A1 hf] at hx;have mem:∀ {c:ℕ},c∈insert a (insert b U)->(if c=a∨c=b then op d a b else c)∈insert (op d a b) U:=λ h=>c6 h
  by_cases ha:a∈U
  · by_cases hb:b∈U
    · have eS:insert a (insert b U)=U:=by rw[B2 hb,B2 ha]
      refine⟨x+2,λ c=>if c=a then x+2 else if c=b then x+1 else f c,by rw[eS];omega,?_,?_⟩
      · intro c hcS;rw[eS] at hcS;have:=n c (by simp[hcS]);dsimp only;split_ifs<;>omega
      · intro c1 h1 c2 h2 h12 hh;have k1:=h1;have k2:=h2;rw[eS] at h1 h2;have f1:=n c1 (by simp[h1]);have f2:=n c2 (by simp[h2])
        by_cases q1:c1=a
        · have q2:c2≠a:=λ e=>h12 (q1.trans e.symm);simp only[q1,q2,if_true,if_false];split_ifs<;>omega
        · by_cases q2:c2=a
          · simp only[q1,q2,if_true,if_false];split_ifs<;>omega
          · by_cases q3:c1=b
            · have q4:c2≠b:=λ e=>h12 (q3.trans e.symm);simp only[q1,q2,q3,q4,if_true,if_false];rw[if_neg (C1 hab)];omega
            · by_cases q4:c2=b
              · simp only[q1,q2,q3,q4,if_true,if_false];rw[if_neg (C1 hab)];omega
              · simp only[q1,q2,q3,q4,if_false];have:=be hab h0 z k1 k2 (λ e=>absurd e q1) (λ e=>absurd e q3) (λ e=>absurd e q2) (λ e=>absurd e q4) hh;simp only[q1,q2,q3,q4,or_self,if_false] at this;exact hc c1 (by simp[h1]) c2 (by simp[h2]) h12 this
    · have eS:insert a (insert b U)=insert b U:=B2 (by simp[ha]);refine⟨x+1,λ c=>if c=a then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[eS,A1 hb];omega
      · intro c hcS;have:=n _ (mem hcS);dsimp only;by_cases v:c=a
        · simp[v]
        · simp only[v,if_false,E6] at this⊢;omega
      · intro c1 h1 c2 h2 h12 hh;have f1:=n _ (mem h1);have f2:=n _ (mem h2)
        by_cases q1:c1=a
        · have q2:c2≠a:=λ e=>h12 (q1.trans e.symm);simp only[q1,q2,if_true,if_false,E6] at f2⊢;omega
        · by_cases q2:c2=a
          · simp only[q1,q2,if_true,if_false,E6] at f1⊢;omega
          · have:=be hab h0 z h1 h2 (λ e=>absurd e q1) (λ_=>hb) (λ e=>absurd e q2) (λ_=>hb) hh;simp only[q1,q2,if_false,E6] at this f1 f2⊢
            refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ this;have h5:c1=b∨c1∈U:=by simp at h1;grind
            have h6:c2=b∨c2∈U:=by simp at h2;grind
            split_ifs with p q q
            · exact absurd (p.trans q.symm) h12
            · intro e;exact hf (e ▸ h6.resolve_left q)
            · intro e;exact hf (e ▸ h5.resolve_left p)
            · exact h12
  · by_cases hb:b∈U
    · have eS:insert a (insert b U)=insert a U:=by rw[B2 hb]
      refine⟨x+1,λ c=>if c=b then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[eS,A1 ha];omega
      · intro c hcS;have:=n _ (mem hcS);dsimp only;by_cases v:c=b
        · simp[v]
        · simp only[v,if_false,G4] at this⊢;omega
      · intro c1 h1 c2 h2 h12 hh;have f1:=n _ (mem h1);have f2:=n _ (mem h2)
        by_cases q1:c1=b
        · have q2:c2≠b:=λ e=>h12 (q1.trans e.symm);simp only[q1,q2,if_true,if_false,G4] at f2⊢;omega
        · by_cases q2:c2=b
          · simp only[q1,q2,if_true,if_false,G4] at f1⊢;omega
          · have:=be hab h0 z h1 h2 (λ_=>ha) (λ e=>absurd e q1) (λ_=>ha) (λ e=>absurd e q2) hh;simp only[q1,q2,if_false,G4] at this f1 f2⊢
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
          exact fq hab h0 z ha hb this
        · exact hc _ (mem h1) _ (mem h2) (y9 hf h1 h2 h12 h4)
           (be hab h0 z h1 h2 (λ_=>ha) (λ_=>hb) (λ_=>ha) (λ_=>hb) hh)
end ev
section v3
variable {N m T:ℕ}
def th (N m T:ℕ)(S:Finset ℕ)(a:ℕ):Prop := ∃ i j,Lg N m T i∧Lg N m T j∧Uq N true S a i∧Uq N true S a j ∧ a.testBit i=true∧a.testBit j=false
lemma z5 {k:ℕ}{S:I ℕ}(e:Live R m T k 0 S){i a:ℕ}(d:Lg N m T i)(n:a∈S)(f:Uq N true S a i):a.testBit i=true:=by
 obtain⟨w,hw,hs⟩:=e.cov d.1 d.2.1 d.2.2.1 d.2.2.2
 have h:w=a:=by by_contra hne;have:=f.2 w hw hne;rw[n0 _ hs] at this;simp at this
 subst w;simp[a6,pos'] at hs;exact hs.1
lemma gr {k:ℕ}{S:I ℕ}(h:Live R m T k 0 S){i a:ℕ}(f:Lg N m T i)(e:a∈S)(d:Uq N true S a i):Uq N false S a i:=by
 have hp:=z5 h f e d;refine⟨?_,λ c hc hne=>?_⟩
 · have h1:=d.1;revert h1;simp[a6,hp]
 · have h2:=d.2 c hc hne;revert h2;simp[a6]
   cases c.testBit i<;>cases c.testBit (N+i)<;>simp
lemma d6 {a b k t c:ℕ}{d:J}{U:I ℕ}(e:a≠b)(z:Live R m T k t (insert (op d a b) U))(v:c∈insert a (insert b U))(f:c=a->a∉U)(n:c=b->b∉U)(h:th N m T (insert a (insert b U)) c) : th N m T (insert (op d a b) U) (if c=a∨c=b then op d a b else c):=by obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h;have vi:=d8 (A5 rfl) z li v f n ui;have vj:=d8 (A5 rfl) z lj v f n uj;exact⟨i,j,li,lj,vi,vj,by rw[i7 e ui vi,pi],by rw[i7 e uj vj,pj]⟩
def ag (N m T:ℕ)(S:Finset ℕ)(a b:ℕ)(va vb:Bool):Prop := (∃ i1 i2,Lg N m T i1∧Lg N m T i2∧(∀ w∈S,w.testBit i1=w.testBit i2) ∧ Uq N true S a i1∧Uq N true S b i2∧a.testBit i1=va∧b.testBit i2=vb) ∨ (∃ j1 j2,Lg N m T j1∧Lg N m T j2∧(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧ Uq N true S a j1∧Uq N true S b j2∧a.testBit (N+j1)=va∧b.testBit (N+j2)=vb)
lemma ag.symm {S:I ℕ}{a b:ℕ}{va vb:J}(h:ag N m T S a b va vb) : ag N m T S b a vb va:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · exact A5 ⟨i2,i1,l2,l1,λ w hw=>(r w hw).symm,u2,u1,p2,p1⟩
 · exact A6 ⟨j2,j1,l2,l1,λ w hw=>(r w hw).symm,u2,u1,p2,p1⟩
def dj (N m T:ℕ)(S:Finset ℕ)(a b:ℕ):Prop := ag N m T S a b true false∨ag N m T S a b false true ∨ (ag N m T S a b true true∧ag N m T S a b false false)
lemma dj.symm {S:I ℕ}{a b:ℕ}(h:dj N m T S a b):dj N m T S b a:=by
 rcases h with h|h|⟨h1,h2⟩
 · exact A6 (A5 h.symm)
 · exact A5 h.symm
 · exact A6 (A6 ⟨h1.symm,h2.symm⟩)
lemma dg {a b c j:ℕ}{d:J}{U:I ℕ}(e:a≠b)(h:Uq N true (insert a (insert b U)) c j)(f:Uq N true (insert (op d a b) U) (if c=a∨c=b then op d a b else c) j) : (if c=a∨c=b then op d a b else c).testBit (N+j)=c.testBit (N+j):=by
 have h1:=i7 e h f;have s1:=h.1;have s2:=f.1;revert h1 s1 s2;unfold a6;simp only[A8];generalize (if c=a∨c=b then op d a b else c)=c'
 cases c.testBit j<;>cases c.testBit (N+j)<;>cases c'.testBit j<;>cases c'.testBit (N+j)<;>simp
lemma aw {a b k t f n:ℕ}{d va vb:J}{U:I ℕ}(e:a≠b)(hl:Live R m T k t (insert (op d a b) U))(h0:f∈insert a (insert b U))(h3:n∈insert a (insert b U))(h1:f=a->a∉U)(v:f=b->b∉U)(h2:n=a->a∉U)(z:n=b->b∉U)(h:ag N m T (insert a (insert b U)) f n va vb) : ag N m T (insert (op d a b) U) (if f=a∨f=b then op d a b else f) (if n=a∨n=b then op d a b else n) va vb:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · have v1:=d8 (A5 rfl) hl l1 h0 h1 v u1;have v2:=d8 (A5 rfl) hl l2 h3 h2 z u2;refine A5 ⟨i1,i2,l1,l2,?_,v1,v2,by rw[i7 e u1 v1,p1],by rw[i7 e u2 v2,p2]⟩;intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[a9,r a (by simp),r b (by simp)]
   · exact r w (by simp[hw])
 · have v1:=d8 (A5 rfl) hl l1 h0 h1 v u1;have v2:=d8 (A5 rfl) hl l2 h3 h2 z u2;refine A6 ⟨j1,j2,l1,l2,?_,v1,v2,by rw[dg e u1 v1,p1],by rw[dg e u2 v2,p2]⟩;intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[a9,r a (by simp),r b (by simp)]
   · exact r w (by simp[hw])
lemma ak {a b k t c1 c2:ℕ}{d:J}{U:I ℕ}(n:a≠b)(hl:Live R m T k t (insert (op d a b) U))(v:c1∈insert a (insert b U))(z:c2∈insert a (insert b U))(h1:c1=a->a∉U)(e:c1=b->b∉U)(h2:c2=a->a∉U)(f:c2=b->b∉U)(h:dj N m T (insert a (insert b U)) c1 c2) : dj N m T (insert (op d a b) U) (if c1=a∨c1=b then op d a b else c1) (if c2=a∨c2=b then op d a b else c2):=by
 rcases h with h|h|⟨ha1,hb1⟩
 · exact A5 (aw n hl v z h1 e h2 f h)
 · exact A6 (A5 (aw n hl v z h1 e h2 f h))
 · exact A6 (A6 ⟨aw n hl v z h1 e h2 f ha1,aw n hl v z h1 e h2 f hb1⟩)
lemma i8 {a b k t:ℕ}{d va vb:J}{U:I ℕ}(e:a≠b)(n:Live R m T k t (insert (op d a b) U))(f:a∉U)(hb:b∉U)(h:ag N m T (insert a (insert b U)) a b va vb) : d=!vb∧d=!va:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · have v1:=(d8 (A5 rfl) n l1 (by simp) (λ_=>f) (λ_=>hb) u1).1;have v2:=(d8 (A5 rfl) n l2 (by simp) (λ_=>f) (λ_=>hb) u2).1;simp only[true_or,or_true,if_true] at v1 v2;have e1:=r a (by simp);have e2:=r b (by simp);have n1:=u1.2 b (by simp) (C1 e);have n2:=u2.2 a (by simp) e;have s1:=u1.1;have s2:=u2.1;revert e1 e2 n1 n2 s1 s2 v1 v2 p1 p2;unfold a6;simp only[a9,A8]
   cases d<;>cases va<;>cases vb<;>simp<;>grind
 · have v1:=(d8 (A5 rfl) n l1 (by simp) (λ_=>f) (λ_=>hb) u1).1;have v2:=(d8 (A5 rfl) n l2 (by simp) (λ_=>f) (λ_=>hb) u2).1;simp only[true_or,or_true,if_true] at v1 v2;have e1:=r a (by simp);have e2:=r b (by simp);have n1:=u1.2 b (by simp) (C1 e);have n2:=u2.2 a (by simp) e;have s1:=u1.1;have s2:=u2.1;revert e1 e2 n1 n2 s1 s2 v1 v2 p1 p2;unfold a6;simp only[a9,A8]
   cases d<;>cases va<;>cases vb<;>simp<;>grind
lemma gz {a b k t:ℕ}{d:J}{U:I ℕ}(e:a≠b)(n:Live R m T k t (insert (op d a b) U))(f:a∉U)(hb:b∉U)(h:dj N m T (insert a (insert b U)) a b):False:=by
 rcases h with h|h|⟨h1,h2⟩
 · have:=i8 e n f hb h;simp at this
 · have:=i8 e n f hb h;simp at this
 · have q1:=i8 e n f hb h1;have q2:=i8 e n f hb h2;simp_all
lemma i9 {t a c:ℕ}{U:I ℕ}(n:Live R m T t 0 (insert (a^^^m) U))(h:c∈insert a U)(hb:th N m T (insert a U) c):c=a∧a∈U:=by
 obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=hb
 by_cases f:c=a
 · subst c;refine⟨rfl,?_⟩;by_contra haU;have vi:=q9 li haU h ui;rw[if_pos rfl] at vi;have d:=z5 n li (by simp) vi;rw[B7,pi,li.1] at d;simp at d
 · exfalso;have vj:=s8 lj (λ e=>absurd e f) h uj;rw[if_neg f] at vj;have k:c∈U:=by simp at h;exact h.resolve_left f
   have d:=z5 n lj (by simp[k]) vj;rw[pj] at d;simp at d
lemma zd {k:ℕ}{S:I ℕ}(z:Live R m T k 1 S)(hm:a5 m T k 1 (C m (S:Set ℕ))) : ∃ (x:ℕ) (f:ℕ->ℕ),S.card+x=k∧(∀ a∈S,th N m T S a->f a< x) ∧ ∀ a∈S,∀ b∈S,a≠b->th N m T S a->th N m T S b->dj N m T S a b->f a≠f b:=by
 generalize ht:1=t at z hm
 induction z with
 | stop=>omega
 | @un k0 t0 a U z _ =>
  obtain rfl:t0=0:=by omega
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh z hm (a8 _ _ (by simp[h]));have q7:=(hu.min z hm).size.1;rw[A1 hf] at q7
  by_cases ha:a∈U
  · have eS:insert a U=U:=B2 ha;refine⟨k0+1 - U.card,λ_=>0,by rw[eS];omega,λ c _ _=>by dsimp only;omega,?_⟩
    intro c1 h1 c2 h2 h12 hb1 hb2 _;have q1:=(i9 z h1 hb1).1;have q2:=(i9 z h2 hb2).1;exact absurd (q1.trans q2.symm) h12
  · refine⟨k0+1 - (U.card+1),λ_=>0,by rw[A1 ha];omega,?_,?_⟩
    · intro c hc hb;exact absurd (i9 z hc hb).2 ha
    · intro c1 h1 _ _ _ hb1 _ _;exact absurd (i9 z h1 hb1).2 ha
 | @bi k0 t0 d a b U hab hal z ih =>
  subst ht;have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have q6:op d a b∉insert a (insert b U):=λ h=>hu.fresh z hm (a8 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>q6 (by simp[h]);have q5:=hu.min z hm;obtain⟨x,f,hx,h0,hc⟩:=ih rfl q5.2;rw[A1 hf] at hx;have mem:∀ {c:ℕ},c∈insert a (insert b U)->(if c=a∨c=b then op d a b else c)∈insert (op d a b) U:=λ h=>c6 h
  by_cases ha:a∈U
  · by_cases hb:b∈U
    · have eS:insert a (insert b U)=U:=by rw[B2 hb,B2 ha]
      refine⟨x+2,λ c=>if c=a then x+1 else if c=b then x else f c,by rw[eS];omega,?_,?_⟩
      · intro c hcS hbc;dsimp only
        by_cases q1:c=a
        · simp[q1]
        · by_cases q2:c=b
          · simp[q1,q2,C1 hab]
          · simp only[q1,q2,if_false];have h4:=d6 hab z hcS (λ e=>absurd e q1) (λ e=>absurd e q2) hbc;simp only[q1,q2,or_self,if_false] at h4;have:=h0 c (by rw[eS] at hcS;simp[hcS]) h4;omega
      · intro c1 h1 c2 h2 h12 hb1 hb2 hh
        by_cases q1:c1=a
        · have q2:c2≠a:=λ e=>h12 (q1.trans e.symm);dsimp only;simp only[q1,q2,if_true,if_false]
          by_cases q4:c2=b
          · simp[q4]
          · simp only[q4,if_false];have v:=d6 hab z h2 (λ e=>absurd e q2) (λ e=>absurd e q4) hb2;simp only[q2,q4,or_self,if_false] at v;have:=h0 c2 (by rw[eS] at h2;simp[h2]) v;omega
        · by_cases q2:c2=a
          · dsimp only;simp only[q1,q2,if_true,if_false]
            by_cases q3:c1=b
            · simp[q3]
            · simp only[q3,if_false];have n:=d6 hab z h1 (λ e=>absurd e q1) (λ e=>absurd e q3) hb1;simp only[q1,q3,or_self,if_false] at n;have:=h0 c1 (by rw[eS] at h1;simp[h1]) n;omega
          · by_cases q3:c1=b
            · have q4:c2≠b:=λ e=>h12 (q3.trans e.symm);dsimp only;simp only[q1,q2,q3,q4,if_true,if_false];have v:=d6 hab z h2 (λ e=>absurd e q2) (λ e=>absurd e q4) hb2;simp only[q2,q4,or_self,if_false] at v;have:=h0 c2 (by rw[eS] at h2;simp[h2]) v;simp only[C1 hab,if_false];omega
            · by_cases q4:c2=b
              · dsimp only;simp only[q1,q2,q3,q4,if_true,if_false];have n:=d6 hab z h1 (λ e=>absurd e q1) (λ e=>absurd e q3) hb1;simp only[q1,q3,or_self,if_false] at n;have:=h0 c1 (by rw[eS] at h1;simp[h1]) n;simp only[C1 hab,if_false];omega
              · dsimp only;simp only[q1,q2,q3,q4,if_false];have n:=d6 hab z h1 (λ e=>absurd e q1) (λ e=>absurd e q3) hb1;have v:=d6 hab z h2 (λ e=>absurd e q2) (λ e=>absurd e q4) hb2;have h3:=ak hab z h1 h2 (λ e=>absurd e q1) (λ e=>absurd e q3) (λ e=>absurd e q2) (λ e=>absurd e q4) hh;simp only[q1,q2,q3,q4,or_self,if_false] at n v h3;exact hc c1 (by rw[eS] at h1;simp[h1]) c2 (by rw[eS] at h2;simp[h2]) h12 n v h3
    · have eS:insert a (insert b U)=insert b U:=B2 (by simp[ha]);refine⟨x+1,λ c=>if c=a then x else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[eS,A1 hb];omega
      · intro c hcS hbc;dsimp only;by_cases h6:c=a
        · simp[h6]
        · simp only[h6,if_false,E6];have h4:=d6 hab z hcS (λ e=>absurd e h6) (λ_=>hb) hbc;have:=h0 _ (mem hcS) h4;simp only[h6,E6] at this;omega
      · intro c1 h1 c2 h2 h12 hb1 hb2 hh
        by_cases q1:c1=a
        · have q2:c2≠a:=λ e=>h12 (q1.trans e.symm);dsimp only;simp only[q1,q2,if_true,if_false,E6];have v:=d6 hab z h2 (λ e=>absurd e q2) (λ_=>hb) hb2;have:=h0 _ (mem h2) v;simp only[q2,E6] at this;omega
        · by_cases q2:c2=a
          · dsimp only;simp only[q1,q2,if_true,if_false,E6];have n:=d6 hab z h1 (λ e=>absurd e q1) (λ_=>hb) hb1;have:=h0 _ (mem h1) n;simp only[q1,E6] at this;omega
          · dsimp only;simp only[q1,q2,if_false,E6];have n:=d6 hab z h1 (λ e=>absurd e q1) (λ_=>hb) hb1;have v:=d6 hab z h2 (λ e=>absurd e q2) (λ_=>hb) hb2;have h3:=ak hab z h1 h2 (λ e=>absurd e q1) (λ_=>hb) (λ e=>absurd e q2) (λ_=>hb) hh;simp only[q1,q2,E6] at n v h3;refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ n v h3;have h8:c1=b∨c1∈U:=by rw[eS] at h1;simpa using h1
            have h9:c2=b∨c2∈U:=by rw[eS] at h2;simpa using h2
            split_ifs with p q q
            · exact absurd (p.trans q.symm) h12
            · intro e;exact hf (e ▸ h9.resolve_left q)
            · intro e;exact hf (e ▸ h8.resolve_left p)
            · exact h12
  · by_cases hb:b∈U
    · have eS:insert a (insert b U)=insert a U:=by rw[B2 hb]
      refine⟨x+1,λ c=>if c=b then x else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[eS,A1 ha];omega
      · intro c hcS hcb;dsimp only;by_cases h5:c=b
        · simp[h5]
        · simp only[h5,if_false,G4];have q0:=d6 hab z hcS (λ_=>ha) (λ e=>absurd e h5) hcb;have:=h0 _ (mem hcS) q0;simp only[h5,G4] at this;omega
      · intro c1 h1 c2 h2 h12 hb1 hb2 hh
        by_cases q1:c1=b
        · have q2:c2≠b:=λ e=>h12 (q1.trans e.symm);dsimp only;simp only[q1,q2,if_true,if_false,G4];have v:=d6 hab z h2 (λ_=>ha) (λ e=>absurd e q2) hb2;have:=h0 _ (mem h2) v;simp only[q2,G4] at this;omega
        · by_cases q2:c2=b
          · dsimp only;simp only[q1,q2,if_true,if_false,G4];have n:=d6 hab z h1 (λ_=>ha) (λ e=>absurd e q1) hb1;have:=h0 _ (mem h1) n;simp only[q1,G4] at this;omega
          · dsimp only;simp only[q1,q2,if_false,G4];have n:=d6 hab z h1 (λ_=>ha) (λ e=>absurd e q1) hb1;have v:=d6 hab z h2 (λ_=>ha) (λ e=>absurd e q2) hb2;have h3:=ak hab z h1 h2 (λ_=>ha) (λ e=>absurd e q1) (λ_=>ha) (λ e=>absurd e q2) hh;simp only[q1,q2,G4] at n v h3;refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ n v h3;have h8:c1=a∨c1∈U:=by rw[eS] at h1;simpa using h1
            have h9:c2=a∨c2∈U:=by rw[eS] at h2;simpa using h2
            split_ifs with p q q
            · exact absurd (p.trans q.symm) h12
            · intro e;exact hf (e ▸ h9.resolve_left q)
            · intro e;exact hf (e ▸ h8.resolve_left p)
            · exact h12
    · refine⟨x,λ c=>f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[A1 (by simp[hab,ha]),A1 hb];omega
      · intro c hcS hbc;exact h0 _ (mem hcS) (d6 hab z hcS (λ_=>ha) (λ_=>hb) hbc)
      · intro c1 h1 c2 h2 h12 hb1 hb2 hh
        by_cases h7:(c1=a∨c1=b)∧(c2=a∨c2=b)
        · exfalso
          have:dj N m T (insert a (insert b U)) a b:=by
           rcases h7 with ⟨rfl|rfl,rfl|rfl⟩
           · exact absurd rfl h12
           · exact hh
           · exact hh.symm
           · exact absurd rfl h12
          exact gz hab z ha hb this
        · exact hc _ (mem h1) _ (mem h2) (y9 hf h1 h2 h12 h7)
           (d6 hab z h1 (λ_=>ha) (λ_=>hb) hb1)
           (d6 hab z h2 (λ_=>ha) (λ_=>hb) hb2)
           (ak hab z h1 h2 (λ_=>ha) (λ_=>hb) (λ_=>ha) (λ_=>hb) hh)
def e6 (N:ℕ)(p:Bool)(w i:ℕ):Bool := bif p then w.testBit i&&!w.testBit (N+i) else !w.testBit i&&w.testBit (N+i)
def az (N:ℕ)(π:ℕ->Bool)(S:Finset ℕ)(a i:ℕ):Prop := e6 N (π a) a i=true∧∀ c∈S,c≠a->e6 N (π c) c i=false
lemma d4 {p:J}{w i:ℕ}(h:e6 N p w i=true):a6 N true w i=true:=by revert h;unfold e6 a6;cases p<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
lemma m9 {p:J}{w i:ℕ}(h:e6 N p w i=true):w.testBit i=p:=by revert h;unfold e6;cases p<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
lemma di {k t:ℕ}{S:I ℕ}(hl:Live R m T k t S)(hm:a5 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1) : ∃ π:ℕ->J, (∀ i,Lg N m T i->∃ w∈S,e6 N (π w) w i=true) ∧ (∀ {i1 i2 j1 j2 a b:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 -> a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> az N π S a i1->az N π S b i2->az N π S a j1->az N π S b j2->False) ∧ (t=0->∀ w∈S,π w=true) ∧ (t=1->∀ {i1 i2 j1 j2 a b1 b2:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 -> a∈S->b1∈S->b2∈S->π a=true->π b1=false->π b2=false -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> az N π S a i1->az N π S b1 i2->az N π S a j1->az N π S b2 j2->False):=by
 induction hl with
 | stop =>
  refine⟨λ_=>true,λ i hi=>⟨T,by simp,by simp[e6,hi.2.2.1,hi.2.2.2]⟩,?_,λ_ _ _=>rfl,λ h=>by omega⟩
  intro _ _ _ _ a b _ _ _ _ ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U hl ih =>
  obtain⟨ha,hf,hc',h5⟩:=cf hl hm (by omega);obtain⟨π',hcov',hrect',ht0',_⟩:=ih h5.2 hc';let π:ℕ->J:=λ c=>if c=a then !π' (a^^^m) else π' c
  have h6:∀ {i:ℕ},Lg N m T i->e6 N (!π' (a^^^m)) a i=e6 N (π' (a^^^m)) (a^^^m) i:=by
   intro i hi;unfold e6;simp only[B7,hi.1,hi.2.1]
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
  have f:∀ {c i:ℕ},Lg N m T i->c∈insert a U->az N π (insert a U) c i ->
    az N π' (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
   intro c i hi hcS hu
   by_cases h4:c=a
   · subst c;rw[if_pos rfl];refine⟨by have h1:=hu.1;simp only[π,if_pos rfl] at h1;rwa[<-h6 hi],λ x hx hne'=>?_⟩;simp only[A4] at hx;have h9:x∈U:=hx.resolve_left hne';have q0:x≠a:=λ e=>ha (e ▸ h9);have h2:=hu.2 x (by simp[h9]) q0;simpa only [π,if_neg q0] using h2
   · rw[if_neg h4];refine⟨by have h1:=hu.1;simpa only [π,if_neg h4] using h1,λ x hx hne'=>?_⟩;simp only[A4] at hx
     rcases hx with rfl|h9
     · have h2:=hu.2 a (by simp) (C1 h4);simp only[π,if_pos rfl] at h2;rwa[<-h6 hi]
     · have q0:x≠a:=λ e=>ha (e ▸ h9);have h2:=hu.2 x (by simp[h9]) hne';simpa only [π,if_neg q0] using h2
  have h0:∀ {i1 i2 j1 j2 c1 c2:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 ->
    c1∈insert a U->c2∈insert a U->c1≠c2 ->
    (∀ w∈insert a U,w.testBit i1=w.testBit i2)->(∀ w∈insert a U,w.testBit (N+j1)=w.testBit (N+j2)) ->
    az N π (insert a U) c1 i1->az N π (insert a U) c2 i2->az N π (insert a U) c1 j1->az N π (insert a U) c2 j2->False:=by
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
  obtain⟨hx,hy,hf,hc',h5⟩:=w7 hxy hal hl hm (by omega);obtain⟨π',hcov',hrect',ht0',ht1'⟩:=ih h5.2 hc';let π:ℕ->J:=λ c=>if c=x∨c=y then π' (op d x y) else π' c
  have n:∀ c,π c=π' (if c=x∨c=y then op d x y else c):=by intro c;dsimp only[π];split_ifs<;>rfl
  have f:∀ {c i:ℕ},Lg N m T i->c∈insert x (insert y U)->az N π (insert x (insert y U)) c i ->
    az N π' (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i:=by
   intro c i hi hcS hu
   by_cases h3:c=x∨c=y
   · rw[if_pos h3]
     have hU:∀ w∈U,e6 N (π' w) w i=false:=by
      intro w hw;have h7:w≠x:=λ e=>hx (e ▸ hw);have h8:w≠y:=λ e=>hy (e ▸ hw);have c0:w≠c:=by rintro rfl;rcases h3 with rfl|rfl;exacts [hx hw,hy hw]
      have h2:=hu.2 w (by simp[hw]) c0;simpa only [π,h7,h8,or_self,if_false] using h2
     obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
     rcases hw with rfl|hw
     · refine⟨hs,λ z hz hne'=>?_⟩;simp only[A4] at hz;exact hU z (hz.resolve_left hne')
     · rw[hU w hw] at hs;simp at hs
   · rw[if_neg h3];push Not at h3;refine⟨by have h1:=hu.1;simpa only [π,h3.1,h3.2,or_self,if_false] using h1,λ w hw hne'=>?_⟩;simp only[A4] at hw
     rcases hw with rfl|hw
     · have a2:=hu.2 x (by simp) (C1 h3.1);have a4:=hu.2 y (by simp) (C1 h3.2);simp only[π,true_or,or_true,if_true] at a2 a4;revert a2 a4;unfold e6;simp only[a9]
       cases π' (op d x y)<;>cases d<;>cases x.testBit i<;>cases x.testBit (N+i) <;>
        cases y.testBit i<;>cases y.testBit (N+i)<;>simp
     · have h7:w≠x:=λ e=>hx (e ▸ hw);have h8:w≠y:=λ e=>hy (e ▸ hw);have h2:=hu.2 w (by simp[hw]) hne';simpa only [π,h7,h8,or_self,if_false] using h2
  refine⟨π,λ i hi=>?_,?_,?_,?_⟩
  · obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
    rcases hw with rfl|hw
    · by_cases a3:e6 N (π' (op d x y)) x i=true
      · exact⟨x,by simp,by simpa only [π,true_or,if_true] using a3⟩
      · refine⟨y,by simp,?_⟩;simp only[π,or_true,if_true];revert hs a3;unfold e6;simp only[a9]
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
       · exact f9 _ _ _
       · exact absurd rfl h12
      have q4:π c1=π' (op d c1 c2):=by rw[<-q3];simp only[π,v.1,if_true]
      have q5:π c2=π' (op d c1 c2):=by rw[<-q3];simp only[π,v.2,if_true]
      rw[q3] at v1 v2 v3 v4;have e1:=r1 c2 h2;have e2:=r2 c2 h2;have n1:=u1.2 c2 h2 (C1 h12);have n3:=u3.2 c2 h2 (C1 h12);have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;rw[q4] at s1 s3;rw[q5] at s2 s4 n1 n3;revert e1 e2 n1 n3 s1 s2 s3 s4 v1 v2 v3 v4;unfold e6;simp only[a9]
      cases π' (op d c1 c2)<;>cases d<;>simp<;>grind
    · refine hrect' l1 l2 l3 l4 (c6 h1) (c6 h2) (y9 hf h1 h2 h12 v) ?_ ?_
       (f l1 h1 u1) (f l2 h2 u2) (f l3 h1 u3) (f l4 h2 u4)
      · intro w hw;simp at hw
        rcases hw with rfl|hw
        · simp only[a9,r1 x (by simp),r1 y (by simp)]
        · exact r1 w (by simp[hw])
      · intro w hw;simp at hw
        rcases hw with rfl|hw
        · simp only[a9,r2 x (by simp),r2 y (by simp)]
        · exact r2 w (by simp[hw])
  · intro q6 w hw;rw[n];exact ht0' q6 _ (c6 hw)
  · intro a1 i1 i2 j1 j2 c b1 b2 l1 l2 l3 l4 hcS hb1 hb2 hpc hpb1 hpb2 r1 r2 u1 u2 u3 u4
    refine ht1' a1 l1 l2 l3 l4 (c6 hcS) (c6 hb1) (c6 hb2)
     (by rwa[<-n]) (by rwa[<-n]) (by rwa[<-n]) ?_ ?_
     (f l1 hcS u1) (f l2 hb1 u2) (f l3 hcS u3) (f l4 hb2 u4)
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[a9,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[a9,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
lemma x8 {k0:ℕ}{d:J}{x y:ℕ}{U:I ℕ}(h4:x≠y)(z0:Al R d x y)(h5:Live R m T k0 1 (insert (op d x y) U))(hm:a5 m T (k0+1) 1 (C m ((insert x (insert y U):I ℕ):Set ℕ)))(b0:x∈U)(q3:y∉U)(hc:(insert x (insert y U)).card+1=k0+1){w0 a b:ℕ}(w1:w0∈insert x (insert y U))(q7:th N m T (insert x (insert y U)) w0)(ha:a∈insert x (insert y U))(hb:b∈insert x (insert y U))(q4:a≠b)(a4:Ht N m T true (insert x (insert y U)) a b):False:=by
 have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨h4,U,rfl,rfl,z0⟩;have z2:op d x y∉insert x (insert y U):=λ h=>hu.fresh h5 hm (a8 _ _ (by simpa using h));have hf:op d x y∉U:=λ h=>z2 (by simp[h]);have eS:insert x (insert y U)=insert y U:=B2 (by simp[b0]);have h8:=hu.min h5 hm
 have t:(insert (op d x y) U).card+1=k0+1:=by rw[A1 hf];rw[eS,A1 q3] at hc;omega
 have hw0x:w0=x:=by by_contra hne;obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=d6 h4 h5 w1 (λ e=>absurd e hne) (λ_=>q3) q7;have n:=dh h5 h8.2 t li lj (c6 w1) ui uj;rw[pi,pj] at n;simp at n
 subst w0;obtain⟨π,hcov',hrect',-⟩:=di h5 h8.2 t
 have h3:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) x i ->
   (π x=x.testBit i∧e6 N (π x) x i=true) ∨
   (π (op d x y)=x.testBit i∧e6 N (π (op d x y)) (op d x y) i=true):=by
  intro i hi uxi;obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
  rcases hw with rfl|hw
  · right;have f0:=d4 hs;have c3:=m9 hs;have n:=el uxi.1 (uxi.2 y (by simp) (C1 h4)) f0;rw[c3] at n;exact⟨n,hs⟩
  · by_cases q0:w=x
    · subst w;left;exact⟨(m9 hs).symm,hs⟩
    · exfalso;have:=uxi.2 w (by simp[hw]) q0;rw[d4 hs] at this;simp at this
 have h6:π x≠π (op d x y):=by
  obtain⟨ip,ineg,lip,b1,uip,c1,pip,b2⟩:=q7;have h1:=h3 lip uip;rw[pip] at h1;have h2:=h3 b1 c1;rw[b2] at h2
  rcases h1 with ⟨p1,_⟩|⟨p1,_⟩<;>rcases h2 with ⟨p2,_⟩|⟨p2,_⟩<;>simp_all
 have h0:∀ {c:ℕ},c∈insert x (insert y U)->x≠c->Ht N m T true (insert x (insert y U)) x c->False:=by
  intro c hcS hxc hht';obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hht'
  have g2:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) x i ->
    az N π (insert (op d x y) U) (if π x=x.testBit i then x else op d x y) i:=by
   intro i hi uxi
   have hU:∀ w∈U,w≠x->e6 N (π w) w i=false:=by intro w hw q0;by_contra k;rw[E0] at k;have:=uxi.2 w (by simp[hw]) q0;rw[d4 k] at this;simp at this
   have q5:π x≠x.testBit i->e6 N (π x) x i=false:=by intro f;by_contra k;rw[E0] at k;exact f (m9 k).symm
   have h9:π (op d x y)≠x.testBit i->e6 N (π (op d x y)) (op d x y) i=false:=by intro f;by_contra k;rw[E0] at k;have n:=el uxi.1 (uxi.2 y (by simp) (C1 h4)) (d4 k);rw[m9 k] at n;exact f n
   rcases h3 hi uxi with ⟨q1,q2⟩|⟨q1,q2⟩
   · rw[if_pos q1];refine⟨q2,λ w hw f=>?_⟩;simp only[A4] at hw
     rcases hw with rfl|hw
     · exact h9 (by rw[<-q1];exact h6.symm)
     · exact hU w hw f
   · have w2:π x≠x.testBit i:=by rw[<-q1];exact h6
     rw[if_neg w2];refine⟨q2,λ w hw f=>?_⟩;simp only[A4] at hw
     rcases hw with rfl|hw
     · exact absurd rfl f
     · by_cases q0:w=x
       · subst w;exact q5 w2
       · exact hU w hw q0
  have f2:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) c i ->
    az N π (insert (op d x y) U) (if c=y then op d x y else c) i:=by
   intro i hi uci;have v:=d8 (A5 rfl) h5 hi hcS (λ e=>absurd e hxc.symm) (λ_=>q3) uci;simp only[hxc.symm,E6] at v;obtain⟨w,hw,hs⟩:=hcov' i hi
   have hweq:w=(if c=y then op d x y else c):=by by_contra f;have:=v.2 w hw f;rw[d4 hs] at this;simp at this
   subst w;refine⟨hs,λ z hz f=>?_⟩;by_contra k;rw[E0] at k;have:=v.2 z hz f;rw[d4 k] at this;simp at this
  have x1:=g2 l1 u1;have c2:=g2 l3 u3;rw[<-p1] at c2;have b3:=f2 l2 u2;have c0:=f2 l4 u4;let zx:=if π x=x.testBit i1 then x else op d x y;let zc:=if c=y then op d x y else c;have hzx:zx∈insert (op d x y) U:=by dsimp only[zx];split_ifs<;>simp[b0]
  have hzc:zc∈insert (op d x y) U:=by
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
    obtain⟨hzx',hcy⟩:=q6;subst c;have q8:az N π (insert (op d x y) U) zx i1:=x1;have a1:az N π (insert (op d x y) U) zx j1:=c2;rw[hzx'] at q8 a1;have v1:a6 N true (op d x y) i1=true:=d4 q8.1;have v3:a6 N true (op d x y) j1=true:=d4 a1.1;have v2:a6 N true (op d x y) i2=true:=d4 (by simp only[if_pos rfl] at b3;exact b3.1);have v4:a6 N true (op d x y) j2=true:=d4 (by simp only[if_pos rfl] at c0;exact c0.1);have e1:=r1 x (by simp);have e2:=r2 x (by simp);have x2:=r1 y (by simp);have y1:=r2 y (by simp);have n1:=u1.2 y (by simp) (C1 h4);have n3:=u3.2 y (by simp) (C1 h4);have n2:=u2.2 x (by simp) h4;have n4:=u4.2 x (by simp) h4;have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;revert e1 e2 x2 y1 n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2;unfold a6;simp only[a9,A8]
    cases d<;>simp<;>grind
  · refine hrect' l1 l2 l3 l4 hzx hzc h7 ?_ ?_ x1 b3 c2 c0
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[a9,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[a9,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
 by_cases a2:a=x
 · subst a;exact h0 hb q4 a4
 · by_cases a3:b=x
   · subst b;exact h0 ha q4.symm a4.symm
   · have c4:=be h4 (A5 rfl) h5 ha hb (λ e=>absurd e a2) (λ_=>q3) (λ e=>absurd e a3) (λ_=>q3) a4;simp only[a2,a3,E6] at c4;have y2:a=y∨a∈U:=by rw[eS] at ha;simpa using ha
     have z1:b=y∨b∈U:=by rw[eS] at hb;simpa using hb
     have f:(if a=y then op d x y else a)≠(if b=y then op d x y else b):=by
      split_ifs with p q q
      · exact absurd (p.trans q.symm) q4
      · intro e;exact hf (e ▸ z1.resolve_left q)
      · intro e;exact hf (e ▸ y2.resolve_left p)
      · exact q4
     obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,_,_⟩:=c4;exact yx h5 h8.2 t l1 l2 l3 l4 (by simpa[a2] using c6 ha) (by simpa[a3] using c6 hb) f r1 r2 u1 u2 u3 u4
lemma lu {k:ℕ}{S:I ℕ}(hl:Live R m T k 1 S) : a5 m T k 1 (C m (S:Set ℕ))->S.card+1=k -> ∀ {w0 a b:ℕ},w0∈S->th N m T S w0 -> a∈S->b∈S->a≠b->Ht N m T true S a b->False:=by
 generalize ht:1=t at hl
 induction hl with
 | stop=>omega
 | @un k0 t0 x U hl _ =>
  obtain rfl:t0=0:=by omega
  intro hm hc w0 a b hw0 hbad ha hb hab hht;have hu:Un m x (insert x U) (insert (x^^^m) U):=⟨U,rfl,rfl⟩;have hf:x^^^m∉U:=λ h=>hu.fresh hl hm (a8 _ _ (by simp[h]));have f:x∈U:=(i9 hl hw0 hbad).2;have eS:insert x U=U:=B2 f;have h4:=hu.min hl hm
  have h5:(insert (x^^^m) U).card=k0+1:=by rw[A1 hf];rw[eS] at hc;omega
  obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hht
  have tr:∀ {c i:ℕ},Lg N m T i->c∈insert x U->Uq N true (insert x U) c i ->
    Uq N false (insert (x^^^m) U) (if c=x then (if x.testBit i then x else x^^^m) else c) i:=by
   intro c i hi hcS uci
   by_cases h8:c=x
   · subst c;rw[if_pos rfl]
     have q1:∀ w∈U,w≠x->a6 N false w i=false:=by intro w hw h9;have h2:=uci.2 w (by simp[hw]) h9;revert h2;unfold a6;cases w.testBit i<;>cases w.testBit (N+i)<;>simp
     cases h6:x.testBit i with
     | true =>
      rw[if_pos rfl]
      have q0:a6 N false x i=true:=by have h1:=uci.1;revert h1;unfold a6;simp[h6]
      refine⟨q0,λ w hw hne'=>?_⟩;simp only[A4] at hw
      rcases hw with rfl|hw
      · simp[a6,B7,h6,hi.1]
      · exact q1 w hw hne'
     | false =>
      rw[if_neg (by simp)]
      have q0:a6 N false (x^^^m) i=true:=by have h1:=uci.1;revert h1;unfold a6;simp[B7,h6,hi.1,hi.2.1]
      refine⟨q0,λ w hw hne'=>?_⟩;simp only[A4] at hw
      rcases hw with rfl|hw
      · exact absurd rfl hne'
      · by_cases h9:w=x
        · subst w;simp[a6,h6]
        · exact q1 w hw h9
   · rw[if_neg h8];have v:=s8 hi (λ e=>absurd e h8) hcS uci;rw[if_neg h8] at v;rw[eS] at hcS;exact gr hl hi (by simp[hcS]) v
  have v1:=tr l1 ha u1;have v2:=tr l2 hb u2;have v3:=tr l3 ha u3;have v4:=tr l4 hb u4
  have e3:(if a=x then if x.testBit j1=true then x else x^^^m else a) =
    (if a=x then if x.testBit i1=true then x else x^^^m else a):=by
   by_cases n:a=x
   · rw[if_pos n,if_pos n];rw[n] at p1;rw[p1]
   · rw[if_neg n,if_neg n]
  have e4:(if b=x then if x.testBit j2=true then x else x^^^m else b) =
    (if b=x then if x.testBit i2=true then x else x^^^m else b):=by
   by_cases z:b=x
   · rw[if_pos z,if_pos z];rw[z] at p2;rw[p2]
   · rw[if_neg z,if_neg z]
  rw[e3] at v3;rw[e4] at v4
  have q2:(if a=x then if x.testBit i1=true then x else x^^^m else a)∈insert (x^^^m) U:=by rw[eS] at ha;split_ifs<;>simp[ha,f]
  have q3:(if b=x then if x.testBit i2=true then x else x^^^m else b)∈insert (x^^^m) U:=by rw[eS] at hb;split_ifs<;>simp[hb,f]
  have h3:(if a=x then if x.testBit i1=true then x else x^^^m else a) ≠
    (if b=x then if x.testBit i2=true then x else x^^^m else b):=by
   rw[eS] at ha hb
   by_cases n:a=x
   · have z:b≠x:=λ e=>hab (n.trans e.symm);rw[if_pos n,if_neg z]
     split_ifs
     · exact λ e=>z e.symm
     · intro e;exact hf (e ▸ hb)
   · by_cases z:b=x
     · rw[if_neg n,if_pos z]
       split_ifs
       · exact n
       · intro e;exact hf (e.symm ▸ ha)
     · rw[if_neg n,if_neg z];exact hab
  refine yw hl h4.2 h5 l1 l2 l3 l4 q2 q3 h3 ?_ ?_ v1 v2 v3 v4
  · intro w hw;simp at hw
    rcases hw with rfl|hw
    · simp[r1 x (by simp),l1.1,l2.1]
    · exact r1 w (by simp[hw])
  · intro w hw;simp at hw
    rcases hw with rfl|hw
    · simp[r2 x (by simp),l3.2.1,l4.2.1]
    · exact r2 w (by simp[hw])
 | @bi k0 t0 d x y U hxy hal hl ih =>
  subst ht;intro hm hc w0 a b hw0 hbad ha hb hab hht;have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨hxy,U,rfl,rfl,hal⟩;have q5:op d x y∉insert x (insert y U):=λ h=>hu.fresh hl hm (a8 _ _ (by simpa using h));have hf:op d x y∉U:=λ h=>q5 (by simp[h]);have h4:=hu.min hl hm
  by_cases f:x∈U
  · by_cases h0:y∈U
    · have eS:insert x (insert y U)=U:=by rw[B2 h0,B2 f]
      have q6:=h4.size.1;rw[A1 hf] at q6;rw[eS] at hc;omega
    · exact x8 hxy hal hl hm f h0 hc hw0 hbad ha hb hab hht
  · by_cases h0:y∈U
    · have h7:insert x (insert y U)=insert y (insert x U):=D8 _ _ _;rw[f9] at hl;rw[h7] at hm hc hw0 hbad ha hb hht;exact x8 hxy.symm hal.symm hl hm h0 f hc hw0 hbad ha hb hab hht
    · have q4:(insert (op d x y) U).card+1=k0:=by
       rw[A1 (by simp[hxy,f]),A1 h0] at hc;rw[A1 hf];omega
      by_cases h3:(a=x∨a=y)∧(b=x∨b=y)
      · have:Ht N m T true (insert x (insert y U)) x y:=by
         rcases h3 with ⟨rfl|rfl,rfl|rfl⟩
         · exact absurd rfl hab
         · exact hht
         · exact hht.symm
         · exact absurd rfl hab
        exact fq hxy (A5 rfl) hl f h0 this
      · exact ih rfl h4.2 q4 (c6 hw0) (d6 hxy hl hw0 (λ_=>f) (λ_=>h0) hbad)
         (c6 ha) (c6 hb) (y9 hf ha hb hab h3)
         (be hxy (A5 rfl) hl ha hb (λ_=>f) (λ_=>h0) (λ_=>f) (λ_=>h0) hht)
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
def xz (l s a b c r:Nat):W := (λ p=>(λ q=>(λ pq=>⟨s,a,b,c,r,p,q,Nat.xor p pq,Nat.xor q pq,Nat.xor p q⟩) (Nat.land p q)) (Nat.land (Nat.shiftRight s NN) l)) (Nat.land s l)
def lm (d:Bool)(w:W):Nat:=@Bool.rec (λ_=>Nat) w.sp0 w.sp1 d
def xv (v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ_ _ ih=>Nat.succ ih) v
def tm (d:Bool)(v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ w _ ih=>Nat.lor (lm d w) ih) v
def dt (l:Nat)(v:List W):Nat->Nat->Nat->(Nat->Nat->Bool)->Bool := @List.rec _ (λ_=>Nat->Nat->Nat->(Nat->Nat->Bool)->Bool) (λ a b c3 k=>@Bool.rec (λ_=>Bool) false (k (Nat.xor l b) (Nat.xor b c3)) (Nat.beq a l)) (λ w _ ih a b c3 k=>ih (Nat.lor a w.sp1) (Nat.lor b (Nat.land a w.sp1)) (Nat.lor c3 (Nat.land b w.sp1)) k) v
def ds (l:Nat)(v:List W):Nat->Nat->(Nat->Bool)->Bool := @List.rec _ (λ_=>Nat->Nat->(Nat->Bool)->Bool) (λ a b k=>@Bool.rec (λ_=>Bool) false (k (Nat.xor l b)) (Nat.beq a l)) (λ w _ ih a b k=>ih (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k) v
def st (n:Nat)(f:Nat->Bool):Bool:=@Nat.rec (λ_=>Bool) (f 0) (λ m _=>f m) (Nat.add n 1)
def sp (d:Bool)(l s:Nat):Nat := @Bool.rec (λ_=>Nat) ((λ x=>Nat.xor x (Nat.land x (Nat.shiftRight s NN))) (Nat.land s l)) (Nat.land (Nat.xor s (Nat.shiftRight s NN)) l) d
def cov (d:Bool)(l:Nat)(v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>Nat.lor (sp d l w.s) ih) v
def l5 (d:Bool)(l:Nat)(v:List W):Nat->Nat->Nat := @List.rec _ (λ_=>Nat->Nat->Nat) (λ_ b=>b) (λ w _ ih a b=>(λ u=>ih (Nat.lor a u) (Nat.lor b (Nat.land a u))) (sp d l w.s)) v
def kh (d:Bool)(l:Nat)(v:List W):Nat:=l5 d l v 0 0
def bb (f e:Nat):Bool:=@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land (Nat.land f e) HY) 0)) false (Nat.beq (Nat.land (Nat.land f HX) e) 0)
def xt (f:Nat)(m:List Nat):Bool:=(@List.rec _ (λ_=>Bool) (false) (λ e _ ih=>(@Bool.rec (λ_=>Bool) (ih) (true) (bb f e))) (m))
def fi (d:Bool)(l o:Nat)(w:W):Nat:=Nat.add (Nat.land (sp d l w.s) o) AA
def ad (d:Bool)(l o:Nat)(w:W):Nat := (λ u=>@Bool.rec (λ_=>Nat) (Nat.add u AA) (@Bool.rec (λ_=>Nat) (Nat.add u AA) (fi true l o w) (Nat.beq u 0)) d) (Nat.land (sp false l w.s) o)
def f5 (f:Nat):HF:=⟨Nat.land f HX,Nat.land f HY⟩
def c5 (a b:HF):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land a.y b.y) 0)) false (Nat.beq (Nat.land a.x b.x) 0)
def b8 (f:HF)(m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ e _ ih => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true ih (Nat.beq (Nat.land f.y e.y) 0)) ih (Nat.beq (Nat.land f.x e.x) 0)) m
def l9 (f:HF)(m:List HF):List HF := @List.rec _ (λ_=>List HF) [] (λ e _ ih => @Bool.rec (λ_=>List HF) (@Bool.rec (λ_=>List HF) (e :: ih) ih (Nat.beq (Nat.land f.y e.y) 0)) ih (Nat.beq (Nat.land f.x e.x) 0)) m
def ji (x y:List HF):List HF:=@List.rec _ (λ_=>List HF) y (λ e _ ih=>e :: ih) x
def tj (m:List HF):Bool:=@List.rec _ (λ_=>Bool) false (λ f t ih=>@Bool.rec (λ_=>Bool) ih true (b8 f t)) m
def ad7 (m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (tj (l9 f t))) t1) t) m
def mg (m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (ad7 (l9 f t))) t2) t1) t) m
def mh (m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ t3 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (mg (l9 f t))) t3) t2) t1) t) m
def tk (m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ t3 _ => @List.rec _ (λ_=>Bool) false (λ_ t4 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (mh (l9 f t))) t4) t3) t2) t1) t) m
def u9 (xs:List HF):Bool:=@List.rec _ (λ_=>Bool) true (λ_ _ _=>false) xs
def f8 (xs:List HF):Bool:=@List.rec _ (λ_=>Bool) true (λ_ t _=>u9 t) xs
def t5 (xs:List HF):Bool:=@List.rec _ (λ_=>Bool) true (λ_ t _=>f8 t) xs
def g3 (cs:List Cm):Bool->Bool := @List.rec _ (λ_=>Bool->Bool) (λ_=>true) (λ c _ ih s=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (ih true) (f8 c.b)) (ih true) (f8 c.a)) false s) (ih s) (u9 c.b)) cs
def v5 (k:List Cm->Nat)(f:HF)(cs:List Cm):List HF->List HF->List Cm->Nat := @List.rec _ (λ_=>List HF->List HF->List Cm->Nat) (λ S O R=>k (⟨S,O⟩ :: R)) (λ c _ ih S O R=>@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (ih S O (c :: R)) (ih (ji c.a S) (ji c.b O) R) (b8 f c.b)) (@Bool.rec (λ_=>Nat) (ih (ji c.b S) (ji c.a O) R) 0 (b8 f c.b)) (b8 f c.a)) cs
def cp (m:List HF):List Cm->Nat := @List.rec _ (λ_=>List Cm->Nat) (λ cs=>@Bool.rec (λ_=>Nat) 2 1 (g3 cs false)) (λ f _ ih cs=>v5 ih f cs [f] [] []) m
def w3 (d:Bool)(o:Nat)(v:List W):List HF->Bool := @List.rec _ (λ_=>List HF->Bool) (λ_=>false) (λ w _ ih m=>(λ u=>@Bool.rec (λ_=>Bool) ((λ f=>@Bool.rec (λ_=>Bool) (ih (f :: m)) true (b8 f m)) (f5 (Nat.add u AA))) (ih m) (Nat.beq u 0)) (Nat.land (lm d w) o)) v
def g5 (d:Bool)(o:Nat)(v:List W):List HF := @List.rec _ (λ_=>List HF) [] (λ w _ ih=>(λ u0 => @Bool.rec (λ_=>List HF) (f5 (Nat.add u0 AA) :: ih) (@Bool.rec (λ_=>List HF) ih ((λ u1=>@Bool.rec (λ_=>List HF) (f5 (Nat.add u1 AA) :: ih) ih (Nat.beq u1 0)) (Nat.land w.spN o)) d) (Nat.beq u0 0)) (Nat.land w.sp0 o)) v
def yp (d:Bool)(o tw2:Nat)(v:List W):List X := @List.rec _ (λ_=>List X) [] (λ w _ ih=>(λ u=>⟨w,w.s,w.p,w.q,u,Nat.beq w.r 0,Nat.beq u 0,Nat.land w.sp0 tw2,Nat.land w.spN tw2⟩ :: ih) (Nat.land (lm d w) o)) v
def p6 (x:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w t ih h=>@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (h t) (Nat.beq w.s x)) v
def rm (x y:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w t ih h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (p6 x t h) (Nat.beq w.s y)) (p6 y t h) (Nat.beq w.s x)) v
def w4 (o:W)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h [o]) (λ w t ih h=>@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (@Bool.rec (λ_=>Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def y3 (o:W)(x:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h [o]) (λ w t ih h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (w4 o t h) (Nat.beq w.s x)) (@Bool.rec (λ_=>Bool) (p6 x (w :: t) (λ r=>h (o :: r))) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def y4 (o:W)(x y:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h [o]) (λ w t ih h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (y3 o x t h) (Nat.beq w.s y)) (y3 o y t h) (Nat.beq w.s x)) (@Bool.rec (λ_=>Bool) (rm x y (w :: t) (λ r=>h (o :: r))) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def b9 (f:Nat->Nat->List W->Bool)(g n':Nat)(mk:(List W->Bool)->Bool)(z:Nat):Bool := @Bool.rec (λ_=>Bool) false (st z (λ z=>mk (f n' z))) (Nat.beq (Nat.land z g) g)
def ku (f:Nat->Nat->List W->Bool)(g e n z x y a c':Nat)(oa oc ok2:Bool)(r0:List W):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false ((λ za => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (b9 f g (Nat.succ n) (p6 a r0) (Nat.sub z y)) oa) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (b9 f g (Nat.succ (Nat.succ n)) (λ h=>h r0) (Nat.sub za y)) (Nat.ble (Nat.succ (Nat.succ n)) e)) true (@Bool.rec (λ_=>Bool) false (b9 f g (Nat.succ n) (p6 a r0) (Nat.sub z y)) oa)) true (@Bool.rec (λ_=>Bool) false (p6 c' r0 (f (Nat.succ n) za)) oc)) (Nat.beq (Nat.land za g) g)) (Nat.sub z x)) (Nat.ble (Nat.succ n) e)) true (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (rm a c' r0 (f n z)) ok2) oc) oa)
def mid (f:Nat->Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc ok2:Bool)(s p q x y:Nat):Bool := (λ w=>(λ z0=>(λ zb => @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) ((λ pq=>w4 ⟨s,x,y,w,0,p,q,Nat.xor p pq,Nat.xor q pq,Nat.xor p q⟩ v (ku f g e n z0 a.c c.c a.s c.s oa oc ok2)) (Nat.land p q)) false (Nat.beq s m)) false (Nat.beq s 0)) (Nat.beq (Nat.land zb g) g)) (@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub z0 a.c) c.c) (Nat.sub z0 a.c) oc) (@Bool.rec (λ_=>Nat) (Nat.sub z0 c.c) z0 oc) oa)) (Nat.sub (Nat.add z (Nat.land a.c c.c)) w)) (Nat.lor x y)
def ky (thr:Nat)(f:Nat->Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc ok2:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) (mid f m g e n z v a c oa oc ok2 s p q x y) false (Nat.ble s thr)
def sx (u s':Nat):Bool:=@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land u s') u) true (Nat.beq u 0)
def sy (u q':Nat):Bool:=@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land u q') 0) true (Nat.beq u 0)
def f1 (h:W->W->Bool->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:W)(oa oc ok2:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (h a c false true ok2 s p q x y) oc) (h a c true oc ok2 s p q x y) oa
def gd (d:Bool)(h:W->W->Bool->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:X):Bool := (λ ok2 => @Bool.rec (λ_=>Bool) (h a.w c.w (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.q) 0) true a.u0) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.q) 0) true c.u0) ok2 (Nat.lor a.s c.s) (Nat.lor a.p c.p) (Nat.lor a.q c.q) (Nat.land a.w.a c.w.a) (Nat.lor a.w.b c.w.b)) true (h a.w c.w (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.p) a.u) true a.u0) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.p) c.u) true c.u0) ok2 (Nat.land a.s c.s) (Nat.land a.p c.p) (Nat.land a.q c.q) (Nat.lor a.w.a c.w.a) (Nat.land a.w.b c.w.b))) (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.tN c.w.sp0) 0) (Nat.beq (Nat.land a.t0 c.w.spN) 0)) d)
def kf (d:Bool)(f:Nat->Nat->List W->Bool)(m g n' z:Nat)(v:List W)(a c:X):Bool := @Bool.rec (λ_=>Bool) false ((λ z_ac => (λ go => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (go (Nat.lor a.s c.s) (Nat.lor a.p c.p) (Nat.lor a.q c.q) (Nat.land a.w.a c.w.a) (Nat.lor a.w.b c.w.b)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.q) 0) true c.u0)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.q) 0) true a.u0)) true (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (go (Nat.land a.s c.s) (Nat.land a.p c.p) (Nat.land a.q c.q) (Nat.lor a.w.a c.w.a) (Nat.land a.w.b c.w.b)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.p) c.u) true c.u0)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.p) a.u) true a.u0))) (λ sn pn qn x y => (λ w=>(λ z0 => @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (st z0 λ z0=>st sn λ sn=>st x λ x=>st y λ y => (λ pq=>y4 ⟨sn,x,y,Nat.lor x y,0,pn,qn,Nat.xor pn pq,Nat.xor qn pq,Nat.xor pn qn⟩ a.s c.s v (f n' z0)) (Nat.land pn qn)) false (Nat.beq sn m)) false (Nat.beq sn 0)) (Nat.beq (Nat.land z0 g) g)) (Nat.sub z_ac w)) (Nat.lor x y))) (Nat.add z (Nat.land a.w.c c.w.c))) (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.tN c.w.sp0) 0) (Nat.beq (Nat.land a.t0 c.w.spN) 0)) d)
def dz (thr:Nat)(d:Bool)(f:Nat->Nat->List W->Bool)(m g n' z:Nat)(v:List W)(a c:X):Bool := @Bool.rec (λ_=>Bool) false ((λ z_ac => (λ go => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (go (Nat.lor a.s c.s) (Nat.lor a.p c.p) (Nat.lor a.q c.q) (Nat.land a.w.a c.w.a) (Nat.lor a.w.b c.w.b)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.q) 0) true c.u0)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.q) 0) true a.u0)) true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (go (Nat.land a.s c.s) (Nat.land a.p c.p) (Nat.land a.q c.q) (Nat.lor a.w.a c.w.a) (Nat.land a.w.b c.w.b)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land c.u a.p) c.u) true c.u0)) (@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land a.u c.p) a.u) true a.u0)) false (Nat.ble c.s thr)) false (Nat.ble a.s thr))) (λ sn pn qn x y => @Bool.rec (λ_=>Bool) ((λ w=>(λ z0 => @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) (st z0 λ z0=>st sn λ sn=>st x λ x=>st y λ y => (λ pq=>y4 ⟨sn,x,y,Nat.lor x y,0,pn,qn,Nat.xor pn pq,Nat.xor qn pq,Nat.xor pn qn⟩ a.s c.s v (f n' z0)) (Nat.land pn qn)) false (Nat.beq sn m)) (Nat.beq (Nat.land z0 g) g)) (Nat.sub z_ac w)) (Nat.lor x y)) false (Nat.ble sn thr))) (Nat.add z (Nat.land a.w.c c.w.c))) (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.tN c.w.sp0) 0) (Nat.beq (Nat.land a.t0 c.w.spN) 0)) d)
def p7 (p:X->Bool)(xs:List X):Bool:=(@List.rec _ (λ_=>Bool) (false) (λ c _ jh=>(@Bool.rec (λ_=>Bool) (jh) (true) (p c))) (xs))
def gg (h:X->X->Bool)(xs:List X):Bool := (@List.rec _ (λ_=>Bool) (false) (λ a r ih=>(@Bool.rec (λ_=>Bool) (ih) (true) (p7 (h a) r))) (xs))
def eh (q:Nat)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih (p7 (λ c=>@Bool.rec (λ_=>Bool) (h a c) false (Nat.beq c.s q)) xs) (Nat.beq a.s q)) xs
def ej (q q':Nat)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih (@List.rec _ (λ_=>Bool) false (λ c _ jh=>@Bool.rec (λ_=>Bool) jh (h a c) (Nat.beq c.s q')) xs) (Nat.beq a.s q)) xs
def fs (xs:List X):List X:=@List.rec _ (λ_=>List X) [] (λ a _ ih=>@Bool.rec (λ_=>List X) (a :: ih) ih a.r0) xs
def bw (h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>List X->Bool) (λ_=>false) (λ a r ih zs=>@Bool.rec (λ_=>Bool) (ih (a :: zs)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih zs) true (p7 (h a) zs)) true (p7 (h a) r)) a.r0) xs []
def iz (h:X->X->Bool)(xs:List X):Bool:=gg h (fs xs)
def ld (f:Nat->Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v r:List W):Bool := (@List.rec _ (λ_=>Bool) (false) (λ a _ ih=>(@Bool.rec (λ_=>Bool) (ih) (true) ((@Bool.rec (λ_=>Bool) ((st (Nat.xor a.s m) (λ s=>(st (Nat.sub z a.c) (λ z=>w4 ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0,a.sp1⟩ v (λ v=>(@Bool.rec (λ_=>Bool) ((@Bool.rec (λ_=>Bool) (false) (b9 (f s) g (Nat.succ n) (λ h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((@Bool.rec (λ_=>Bool) (false) (b9 (f s) g n (p6 a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def w9 (l:Nat)(v:List W):Nat->Nat->(Nat->Nat->Bool)->Bool := @List.rec _ (λ_=>Nat->Nat->(Nat->Nat->Bool)->Bool) (λ a b k=>k a (Nat.xor l b)) (λ w _ ih a b k=>ih (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k) v
def x7 (f:Nat->Nat->Nat->List W->Bool)(l m g e n z q miss o0:Nat)(v r:List W):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false ((λ okRm=>(λ okKp => @Bool.rec (λ_=>Bool) false (st (Nat.xor a.s m) (λ s=>st (Nat.sub z a.c) (λ z1 => w4 ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0,a.sp1⟩ v (λ v' => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (b9 (f s) g (Nat.succ n) (λ h=>h v') (Nat.sub z1 a.c)) okKp) true (@Bool.rec (λ_=>Bool) false (b9 (f s) g n (p6 a.s v') z1) okRm))))) (@Bool.rec (λ_=>Bool) okKp true okRm)) (Nat.ble (Nat.succ n) e)) (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))) (Nat.beq (Nat.land a.spN miss) miss)) false (Nat.beq (Nat.succ a.s) q))) r
def sw (f:Nat->Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v:List W):Bool := w9 l v 0 0 (λ c0 o0=>x7 f l m g e n z q (Nat.xor l c0) o0 v v)
def pos (t:Nat):Bool:=match t with|0=>false|_+1=>true
def d5 (d:Bool)(l:Nat)(v:List W):Nat:=Nat.xor l (kh d l v)
def s0 (f:Nat->Nat->List W->Bool)(d:Bool)(m g e n o tw2 z:Nat)(v:List W)(go:(X->X->Bool)->List X->Bool):Bool := @Bool.rec (λ_=>Bool) (go (kf d f m g (Nat.pred n) z v) (yp d o tw2 v)) ((λ h=>@Bool.rec (λ_=>Bool) (go (gd d (f1 h)) (yp d o tw2 v)) (go (gd d h) (yp d o tw2 v)) (Nat.ble (Nat.succ n) e)) (mid f m g e (Nat.pred n) z v)) (Nat.ble n e)
def db (thr:Nat)(f:Nat->Nat->List W->Bool)(d:Bool)(m g e n o tw2 z:Nat)(v:List W)(go:(X->X->Bool)->List X->Bool):Bool := @Bool.rec (λ_=>Bool) (go (dz thr d f m g (Nat.pred n) z v) (yp d o tw2 v)) ((λ h=>@Bool.rec (λ_=>Bool) (go (gd d (f1 h)) (yp d o tw2 v)) (go (gd d h) (yp d o tw2 v)) (Nat.ble (Nat.succ n) e)) (ky thr f m g e (Nat.pred n) z v)) (Nat.ble n e)
def frz (v:List W):List W := @List.rec _ (λ_=>List W) [] (λ w _ ih=>⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN,w.sp1⟩ :: ih) v
def k6 (v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>@Bool.rec (λ_=>Nat) ih (@Bool.rec (λ_=>Nat) w.s ih (Nat.ble w.s ih)) (Nat.beq w.r 0)) v
def prd (t:Nat)(h:Nat->Bool):Bool:=match t with|0=>false|n+1=>h n
def cv (d:Bool)(l:Nat)(v:List W)(b:Bool):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false b (Nat.beq (tm d v) l)) b d
def e7 (l o:Nat)(w:W):Bool := (λ u=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land u w.s) u)) false (Nat.beq (Nat.land u w.s) 0)) (Nat.land (sp true l w.s) o)
def j0 (l o:Nat)(v:List W):Bool := @List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (e7 l o w)) v
def f3 (l o:Nat)(v:List W):Bool->Bool := @List.rec _ (λ_=>Bool->Bool) (λ_=>false) (λ w _ ih seen=>@Bool.rec (λ_=>Bool) (ih seen) (@Bool.rec (λ_=>Bool) (ih true) true seen) (e7 l o w)) v
def e9 (d:Bool)(l e n:Nat)(v:List W):Bool:=@Bool.rec (λ_=>Bool) false (Nat.beq (tm d v) l) (Nat.ble n e)
def b5 (a b:BV):Bool := @Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land a.g0 b.g0) 0)) false (Nat.beq (Nat.land a.g1 b.g1) 0)) (Nat.beq (Nat.land a.g0 b.g1) 0)) (Nat.beq (Nat.land a.g1 b.g0) 0)
def d9 (f:BV)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ e _ ih => @Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true ih (Nat.beq (Nat.land f.g0 e.g0) 0)) ih (Nat.beq (Nat.land f.g1 e.g1) 0)) (Nat.beq (Nat.land f.g0 e.g1) 0)) (Nat.beq (Nat.land f.g1 e.g0) 0)) m
def t6 (m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih=>@Bool.rec (λ_=>Bool) ih true (d9 f t)) m
def x0 (f:BV)(m:List BV):List BV := @List.rec _ (λ_=>List BV) [] (λ e _ ih => @Bool.rec (λ_=>List BV) (e :: ih) (@Bool.rec (λ_=>List BV) (e :: ih) (@Bool.rec (λ_=>List BV) (@Bool.rec (λ_=>List BV) (e :: ih) ih (Nat.beq (Nat.land f.g0 e.g0) 0)) ih (Nat.beq (Nat.land f.g1 e.g1) 0)) (Nat.beq (Nat.land f.g0 e.g1) 0)) (Nat.beq (Nat.land f.g1 e.g0) 0)) m
def yn (m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (t6 (x0 f t))) t1) t) m
def ew (m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (yn (x0 f t))) t2) t1) t) m
def u6 (x y:List BV):List BV := @List.rec _ (λ_=>List BV) y (λ e _ ih=>e :: ih) x
def bj (k:List CmB->Bool)(f:BV)(cs:List CmB):List BV->List BV->List CmB->Bool := @List.rec _ (λ_=>List BV->List BV->List CmB->Bool) (λ S O R=>k (⟨S,O⟩ :: R)) (λ c _ ih S O R=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih S O (c :: R)) (ih (u6 c.a S) (u6 c.b O) R) (d9 f c.b)) (@Bool.rec (λ_=>Bool) (ih (u6 c.b S) (u6 c.a O) R) false (d9 f c.b)) (d9 f c.a)) cs
def gx (m:List BV):List CmB->Bool := @List.rec _ (λ_=>List CmB->Bool) (λ_=>true) (λ f _ ih cs=>bj ih f cs [f] [] []) m
def b7 (o:Nat)(v:List W):Nat->Bool := @List.rec _ (λ_=>Nat->Bool) (λ k=>Nat.beq k 0) (λ w _ ih k=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (Nat.pred k)) true (Nat.beq k 1)) (ih k) (Nat.beq (Nat.land w.spN o) 0)) (ih k) (Nat.beq (Nat.land w.sp0 o) 0)) v
def g6 (o:Nat)(w:W):BV := (λ fp fn=>⟨Nat.lor (Nat.land fp HX) (Nat.land fn HY),Nat.lor (Nat.land fn HX) (Nat.land fp HY)⟩) (Nat.add (Nat.land w.sp0 o) AA) (Nat.add (Nat.land w.spN o) AA)
def e8 (o:Nat)(v:List W):List BV := @List.rec _ (λ_=>List BV) [] (λ w _ ih=>(λ u0=>@Bool.rec (λ_=>List BV) ((λ u1=>@Bool.rec (λ_=>List BV) ((λ fp fn=>⟨Nat.lor (Nat.land fp HX) (Nat.land fn HY),Nat.lor (Nat.land fn HX) (Nat.land fp HY)⟩ :: ih) (Nat.add u0 AA) (Nat.add u1 AA)) ih (Nat.beq u1 0)) (Nat.land w.spN o)) ih (Nat.beq u0 0)) (Nat.land w.sp0 o)) v
def r3 (o:Nat)(v:List W):List HF->Bool := @List.rec _ (λ_=>List HF->Bool) (λ_=>false) (λ w _ ih m => (λ u0=>(λ u1 => @Bool.rec (λ_=>Bool) ((λ f0=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) ((λ f1=>@Bool.rec (λ_=>Bool) (ih (f1 :: f0 :: m)) true (b8 f1 m)) (f5 (Nat.add u1 AA))) (ih (f0 :: m)) (Nat.beq u1 0)) true (b8 f0 m)) (f5 (Nat.add u0 AA))) (@Bool.rec (λ_=>Bool) ((λ f1=>@Bool.rec (λ_=>Bool) (ih (f1 :: m)) true (b8 f1 m)) (f5 (Nat.add u1 AA))) (ih m) (Nat.beq u1 0)) (Nat.beq u0 0)) (Nat.land w.spN o)) (Nat.land w.sp0 o)) v
def lx (xs:List Nat):Nat->Nat->Nat := @List.rec _ (λ_=>Nat->Nat->Nat) (λ_ b=>b) (λ x _ ih a b=>ih (Nat.lor a x) (Nat.lor b (Nat.land a x))) xs
def mj (xs:List Nat):Nat:=@List.rec _ (λ_=>Nat) 0 (λ x _ ih=>Nat.lor x ih) xs
def ln (v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ w _ ih=>Nat.add w.c ih) v
def r0S (o:Nat)(v:List W):Option (List W) := @List.rec _ (λ_=>Option (List W)) (some []) (λ w _ ih=>Option.rec (motive:=λ_=>Option (List W)) none (λ r=>(λ u=>@Bool.rec (λ_=>Option (List W)) (@Bool.rec (λ_=>Option (List W)) none (some ({w with c:=w.sp0} :: r)) (Nat.beq (Nat.land u w.spN) 0)) (@Bool.rec (λ_=>Option (List W)) (some ({w with c:=w.spN} :: r)) (some (w :: r)) (Nat.beq (Nat.land u w.spN) 0)) (Nat.beq (Nat.land u w.sp0) 0)) (Nat.land w.c o)) ih) v
def gj (o:Nat)(v:List W):List Nat->Bool := @List.rec _ (λ_=>List Nat->Bool) (λ_=>false) (λ w _ ih m=>(λ u=>@Bool.rec (λ_=>Bool) ((λ f=>@Bool.rec (λ_=>Bool) (ih (f :: m)) true (xt f m)) (Nat.add u AA)) (ih m) (Nat.beq u 0)) (Nat.land w.c o)) v
def it (o:Nat)(v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>@Bool.rec (λ_=>Nat) (Nat.lor (Nat.land w.c o) ih) ih (Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0)) v
def ac3 (o:Nat)(v:List W):Bool := (λ u=>@Bool.rec (λ_=>Bool) (@List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (!Nat.beq (Nat.land (Nat.land w.c o) w.sp0) 0&&bb (Nat.add u AA) (Nat.add (Nat.land w.c o) AA))) v) false (Nat.beq u 0)) (it o v)
def r0F (l t:Nat)(v:List W)(last:Bool)(k:List W->Bool):Bool := (λ xs=>(λ o=>@Bool.rec (λ_=>Bool) true (Option.rec (motive:=λ_=>Bool) true (λ v'=>@Bool.rec (λ_=>Bool) (k v') (gj o v []||(Nat.beq t 1&&ac3 o v)) (last||Nat.beq (ln v') (ln v))) (r0S o v)) (Nat.beq (mj xs) l)) (Nat.xor l (lx xs 0 0))) (v.map W.c)
def r0G (l t fuel:Nat)(v:List W):Bool := @Nat.rec (λ_=>List W->Bool) (λ v=>r0F l t v true (λ_=>false)) (λ_ ih v=>r0F l t v false ih) fuel v
def il (v:List W):List W:=v.map (λ w=>{w with c:=Nat.lor w.sp0 w.spN})
def ce (d:Bool)(o:Nat)(v:List W)(F:Nat->Bool):Bool := (λ m=>@Bool.rec (λ_=>Bool) ((λ r=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 1) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) (F 1) (b7 o v 2)) d) (Nat.beq r 1)) false (Nat.beq r 0)) (cp m [])) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) (F 1) (b7 o v 2)) d) (t5 m)) (g5 d o v)
def j8 (o:Nat)(v:List W)(F:Nat->Bool):Bool := (λ m=>@Bool.rec (λ_=>Bool) ((λ r=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 1) (F 0) (Nat.beq r 1)) false (Nat.beq r 0)) (cp m [])) (F 0) (t5 m)) (g5 true o v)
def f4 (o:Nat)(v:List W)(F:Nat->Bool):List W->List BV->Bool := @List.rec _ (λ_=>List BV->Bool) (λ bs=>@List.rec _ (λ_=>Bool) (j8 o v F) (λ_ t1 _=>@List.rec _ (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) false (r3 o v [])) (λ_ _ _=>@Bool.rec (λ_=>Bool) (F 1) false (r3 o v [])) t1) bs) (λ w _ ih bs=>(λ u0=>@Bool.rec (λ_=>Bool) ((λ u1=>@Bool.rec (λ_=>Bool) ((λ fp fn=>(λ b=>@List.rec _ (λ_=>Bool) (ih [b]) (λ_ _ _=>@Bool.rec (λ_=>Bool) (ih (b :: bs)) false (d9 b bs)) bs) ⟨Nat.lor (Nat.land fp HX) (Nat.land fn HY),Nat.lor (Nat.land fn HX) (Nat.land fp HY)⟩) (Nat.add u0 AA) (Nat.add u1 AA)) (ih bs) (Nat.beq u1 0)) (Nat.land w.spN o)) (ih bs) (Nat.beq u0 0)) (Nat.land w.sp0 o))
def lq (t l:Nat)(d:Bool)(e n o:Nat)(v:List W)(F:Nat->Bool):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (tk (g5 d o v))) (Nat.ble 6 n)) (Nat.beq (Nat.succ (Nat.succ (Nat.succ (Nat.succ n)))) e)) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (mh (g5 d o v))) (Nat.ble 5 n)) false (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (ew (e8 o v)) (b7 o v 4)) (Nat.beq t 1))) (Nat.ble 4 n)) (Nat.beq (Nat.succ (Nat.succ (Nat.succ n))) e)) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (mg (g5 d o v))) (Nat.ble 4 n)) false (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) true false (gx (e8 o v) [])) (b7 o v 3)) (Nat.beq t 1))) (Nat.ble 3 n)) (Nat.beq (Nat.succ (Nat.succ n)) e)) (@Bool.rec (λ_=>Bool) (ce d o v F) (f4 o v F v []) (Nat.beq t 1)) (Nat.beq (Nat.succ n) e)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) false (w3 d o v [])) (@Bool.rec (λ_=>Bool) (F 0) false (b7 o v 1||r0G l t 4 (il v))) d) (Nat.beq n e)
def es (t l e n:Nat)(v:List W)(F:Nat->Nat->Nat->Bool):Bool := @Bool.rec (λ_=>Bool) false ((λ d=>@Bool.rec (λ_=>Bool) (ds l v 0 0 (λ o=>lq t l false e n o v (F o 0))) (dt l v 0 0 0 (λ o tw2=>lq t l true e n o v (F o tw2))) d) (pos t)) (Nat.ble n e)
def bp (d:Bool)(l:Nat)(f:Nat->Nat->Nat->List W->Bool)(m g e n z q:Nat)(v:List W):Bool := @Bool.rec (λ_=>Bool) (sw f l m g e n z q v) (ld (λ q n' z v=>cv true l v (f q n' z v)) l m g e n z q v v) d
def mv (F:Nat->Nat->Nat->Nat->List W->Bool)(l m g k t z n o tw2:Nat)(v:List W)(y:Nat):Bool := @Bool.rec (λ_=>Bool) (prd t (λ s=>(λ v'=>bp (pos s) l (λ q n1 z v=>es s l (Nat.sub k s) n1 v (λ o1 tw1 y => @Bool.rec (λ_=>Bool) (prd s (λ s=>bp (pos s) l (λ q' n2 z v=>es s l (Nat.sub (Nat.sub k 1) s) n2 v (λ o2 tw2' y => s0 (F (Nat.sub k 3) s) (pos s) m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) n2 o2 tw2' z v (ej q q'))) m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) n1 z (Nat.succ q) v)) true (s0 (F (Nat.sub k 2) s) (pos s) m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) n1 o1 tw1 z v (eh q)))) m g (Nat.sub (Nat.sub k s) y) n z 0 v') (frz v))) true (s0 (F (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v bw)
def ci (l m g:Nat)(fuel:Nat):Nat->Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->Nat->List W->Bool) (λ k t n _ v=>e9 (pos t) l (Nat.sub (Nat.succ k) t) n v) (λ_ ih k t n z v=>@Bool.rec (λ_=>Bool) (es t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y=>mv ih l m g k t z n o tw2 v y)) (e9 (pos t) l (Nat.sub (Nat.succ k) t) n v) (Nat.ble n 1)) fuel
def f7 (l m g K:Nat)(fuel:Nat):Nat->Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->Nat->List W->Bool) (λ k t n _ v=>e9 (pos t) l (Nat.sub (Nat.succ k) t) n v) (λ_ ih k t n z v=>@Bool.rec (λ_=>Bool) (es t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y => @Bool.rec (λ_=>Bool) (mv (ci l m g K) l m g k t z n o tw2 v y) true (db (k6 v) (ih (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v iz))) (e9 (pos t) l (Nat.sub (Nat.succ k) t) n v) (Nat.ble n 1)) fuel
end core
lemma bR (c e t:J):(@Bool.rec (λ_=>J) e t c:J)=bif c then t else e:=by cases c<;>rfl
lemma t8 (n:ℕ)(f:ℕ->J):st n f=f n:=by cases n<;>rfl
lemma xx (v:Y W):xv v=v.length:=by
 induction v with
 | nil=>rfl
 | cons _ v ih=>change Nat.succ (xv v)=_;rw[ih];rfl
lemma nl (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma no (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma nx (a b:ℕ):Nat.xor a b=a^^^b:=rfl
lemma lw (a b:ℕ):Nat.shiftRight a b=a >>> b:=rfl
lemma b4 (d:J)(l s i:ℕ):(sp d l s).testBit i=(l.testBit i&&a6 NN d s i):=by
 cases d<;>simp[sp,a6,nl,nx,lw,C8] <;>
  cases l.testBit i<;>cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma j9 (d:J)(l i:ℕ)(v:Y W):(cov d l v).testBit i=true ↔ ∃ w∈v,(sp d l w.s).testBit i=true:=by
 induction v with
 | nil=>simp[cov]
 | cons w v ih =>change(Nat.lor (sp d l w.s) (cov d l v)).testBit i=true ↔ _;simp[no,ih]
lemma gp (d:J)(l i:ℕ)(v:Y W) : ∀ a b,(l5 d l v a b).testBit i=false -> b.testBit i=false ∧ (∀ w∈v,¬ (a.testBit i=true∧(sp d l w.s).testBit i=true)) ∧ v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)):=by
 induction v with
 | nil=>intro a b h;exact⟨h,by simp,by simp⟩
 | cons w v ih =>
  intro a b h;change(l5 d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)))).testBit i=false at h;obtain⟨hb,ha,hp⟩:=ih _ _ h;simp only[no,nl,C7,A3,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at hb;refine⟨hb.1,?_,C4.2 ⟨λ w' hw' ⟨h1,h2⟩=>?_,hp⟩⟩
  · intro x hx ⟨hax,hsx⟩;simp only[B3] at hx
    rcases hx with rfl|hx
    · rcases hb.2 with h1|h1<;>simp_all
    · exact ha x hx ⟨by simp[no,hax],hsx⟩
  · exact ha w' hw' ⟨by simp[no,h1],h2⟩
lemma ls (d:J)(l i:ℕ)(v:Y W)(h:(kh d l v).testBit i=false) : v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
 (gp d l i v 0 0 h).2.2
def r4 (v:List W)(S:Finset ℕ):Prop:=(v.map W.s).Nodup∧(v.map W.s).toFinset=S
lemma r4.mem {v:Y W}{S:I ℕ}(h:r4 v S){x:ℕ}:x∈S ↔ ∃ w∈v,w.s=x:=by rw[<-h.2];simp
lemma r4.inj {v:Y W}{S:I ℕ}(h:r4 v S){w f:W}(k:w∈v)(d:f∈v)(e:w.s=f.s):w=f :=
 List.inj_on_of_nodup_map h.1 k d e
lemma r4.card {v:Y W}{S:I ℕ}(h:r4 v S):S.card=v.length:=by rw[<-h.2,J1 h.1,G0]
lemma n5 {d:J}{l i:ℕ}{v:Y W}{S:I ℕ}(h:r4 v S){w:W}(k:w∈v)(f:(Nat.land (sp d l w.s) (d5 d l v)).testBit i=true):l.testBit i=true∧Uq NN d S w.s i:=by
 simp only[nl,d5,nx,A3,B7,B1,b4] at f;obtain⟨⟨hl,hs⟩,ht⟩:=f;have ht:(kh d l v).testBit i=false:=by simpa[hl] using ht
 refine⟨hl,hs,λ c hc hne=>?_⟩;obtain⟨w',hw',rfl⟩:=h.mem.1 hc;have hp:=ls d l i v ht
 haveI:Std.Symm (λ w w':W=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
  ⟨λ a b h h'=>h h'.symm⟩
 have:=hp.forall k hw' (λ e=>hne (by rw[e]));simp only[b4,hl,hs,H4,true_and] at this;simpa using this
lemma cr {r:Y W}{S:I ℕ}{d:J}{l:ℕ}(n:r4 r S){w:W}(t:w∈r) : ∃ u p,ad d l (d5 d l r) w=u+AA ∧ (∀ i,u.testBit i=true->l.testBit i=true∧Uq NN d S w.s i∧w.s.testBit i=p):=by
 cases d
 · refine⟨Nat.land (sp false l w.s) (d5 false l r),true,rfl,λ i hi=>?_⟩;obtain⟨q1,q2⟩:=n5 n t (d:=false) hi;refine⟨q1,q2,?_⟩;simp only[nl,A3,b4,B1] at hi;have hs:=hi.1.2;revert hs;simp only[a6,cond_false];cases w.s.testBit i<;>simp
 · change ∃ u p,(@Bool.rec (λ_=>ℕ) (fi false l (d5 true l r) w) (fi true l (d5 true l r) w)
      (Nat.beq (Nat.land (sp false l w.s) (d5 true l r)) 0):ℕ)=u+AA∧_
   cases h0:Nat.beq (Nat.land (sp false l w.s) (d5 true l r)) 0
   · refine⟨Nat.land (sp false l w.s) (d5 true l r),true,rfl,λ i hi=>?_⟩;have e:=hi;simp only[nl,A3,b4,B1] at e
     obtain⟨q1,q2⟩:=n5 n t (d:=true) (by
      simp only[nl,A3,b4,B1]
      exact⟨⟨e.1.1,n0 _ e.1.2⟩,e.2⟩)
     refine⟨q1,q2,?_⟩;have hs:=e.1.2;revert hs;simp only[a6,cond_false];cases w.s.testBit i<;>simp
   · refine⟨Nat.land (sp true l w.s) (d5 true l r),false,rfl,λ i hi=>?_⟩;obtain⟨q1,q2⟩:=n5 n t (d:=true) hi;refine⟨q1,q2,?_⟩;have hz:Nat.land (sp false l w.s) (d5 true l r)=0:=A2 h0;by_contra hwt;have k:w.s.testBit i=true:=by cases h:w.s.testBit i<;>simp_all
     have e:=hi;simp only[nl,A3,b4,B1] at e
     have f:(Nat.land (sp false l w.s) (d5 true l r)).testBit i=true:=by simp only[nl,A3,b4,B1];refine⟨⟨e.1.1,?_⟩,e.2⟩;have hs:=e.1.2;revert hs;simp only[a6,cond_true,cond_false,k];cases w.s.testBit (NN+i)<;>simp
     rw[hz] at f;simp at f
def gl : List (ℕ × ℕ):=[(35,56),(56,77),(77,98),(98,119),(119,140),(140,161),(161,182),(182,203),(203,224),(224,245),(245,266),(266,287),(287,308),(308,329),(329,350),(350,371)]
def gm : List (ℕ × ℕ):=[(371,388),(388,405),(405,422),(422,439),(439,456),(456,473),(473,490),(490,507),(507,524),(524,541),(541,558),(558,575),(575,592),(592,609),(609,626),(626,643),(643,660),(660,677),(677,694),(694,711)]
def kg (s:ℕ × ℕ):Bool:=decide (s.1< s.2)&&decide (AA % 2 ^ s.2+2 ^ (s.1+1)=2 ^ s.2+AA % 2 ^ s.1) && !AA.testBit s.1&&!AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k3 : gl.all kg=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k4 : gm.all kg=true:=by decide +kernel
def ba (L:List (ℕ × ℕ)):ℕ:=L.foldr (λ s x=>2 ^ s.2|||x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yl : HX=ba gl:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ym : HY=ba gm:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ly : HX&&&HY=0:=by decide +kernel
lemma n6 {L:Y (ℕ × ℕ)}{h:ℕ}(d:(ba L).testBit h=true):∃ s∈L,s.2=h:=by
 induction L with
 | nil=>simp[ba] at d
 | cons s L ih =>
  change(2 ^ s.2|||ba L).testBit h=true at d;rw[C7,Nat.testBit_two_pow,D9] at d
  rcases d with d|d
  · exact⟨s,by simp,by simpa using d⟩
  · obtain⟨s',hs',e⟩:=ih d;exact⟨s',by simp[hs'],e⟩
lemma ad6 {u A p h:ℕ}(v:p< h)(t:A % 2 ^ h+2 ^ (p+1)=2 ^ h+A % 2 ^ p)(d:A.testBit h=false)(f:u.testBit h=false)(k:u.testBit p=false)(n:(u+A).testBit h=true) : ∃ i,p< i∧i< h∧u.testBit i=true:=by
 by_contra hno;push Not at hno
 have e1:u % 2 ^ h=u % 2 ^ p:=by
  apply A7;intro i;simp only[H5]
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
  rw[this,H1 _ e];simp
 have b1:(u / 2 ^ h).testBit 0=false:=by rw[<-f,K1];simp
 have b2:(A / 2 ^ h).testBit 0=false:=by rw[<-d,K1];simp
 rw[e2] at n;simp[Nat.testBit_zero] at n b1 b2;omega
def ad3 (L:List (ℕ × ℕ))(i j:ℕ):Prop:=∃ s∈L,s.1< i∧i< s.2∧s.1< j∧j< s.2
def cg (l s:ℕ):Prop:=(∀ i j,ad3 gl i j->l.testBit i=true->l.testBit j=true->s.testBit i=s.testBit j) ∧ (∀ i j,ad3 gm i j->l.testBit i=true->l.testBit j=true->s.testBit (NN+i)=s.testBit (NN+j))
lemma b6 {L:Y (ℕ × ℕ)}(e:L.all kg=true){u:ℕ}(d:∀ i,u.testBit i=true->AA.testBit i=true){s:ℕ × ℕ}(f:s∈L)(hb:(u+AA).testBit s.2=true):∃ i,s.1< i∧i< s.2∧u.testBit i=true:=by
 have h:=E1.1 e s f;simp only[kg,B1,F9,F3] at h;refine ad6 h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
 · by_contra hc;have:=d _ (by simpa using hc);rw[h.2] at this;simp at this
 · by_contra hc;have:=d _ (by simpa using hc);rw[h.1.2] at this;simp at this
lemma bc (a b:ℕ):bb a b=bb b a:=by
 have h1:Nat.land (Nat.land a HX) b=Nat.land (Nat.land b HX) a:=by apply A7;intro i;simp only[nl,A3];cases a.testBit i<;>cases b.testBit i<;>cases HX.testBit i<;>rfl
 have h2:Nat.land a b=Nat.land b a:=E4 a b;simp only[bb,h1,h2]
lemma x4 {f e:ℕ}(h:bb f e=true) : (∃ s∈gl,f.testBit s.2=true∧e.testBit s.2=true)∧(∃ s∈gm,f.testBit s.2=true∧e.testBit s.2=true):=by
 have d:∀ H,Nat.beq (Nat.land (Nat.land f e) H) 0=false->∃ i,f.testBit i=true∧e.testBit i=true∧H.testBit i=true:=by
  intro H hH;have n:(f&&&e&&&H)≠0:=λ h0=>by rw[nl,nl,h0] at hH;simp at hH
  obtain⟨i,hi⟩:=D2 n;simp at hi;exact⟨i,hi.1.1,hi.1.2,hi.2⟩
 have k:Nat.land (Nat.land f HX) e=Nat.land (Nat.land f e) HX:=by apply A7;intro i;simp only[nl,A3];cases f.testBit i<;>cases e.testBit i<;>cases HX.testBit i<;>rfl
 simp only[bb,k,bR] at h
 cases h1:Nat.beq (Nat.land (Nat.land f e) HX) 0 with
 | true=>rw[h1] at h;simp only[cond_true,E5] at h
 | false =>
  cases h2:Nat.beq (Nat.land (Nat.land f e) HY) 0 with
  | true=>rw[h1,h2] at h;simp only[cond_true,cond_false,E5] at h
  | false =>obtain⟨i,a1,a2,a3⟩:=d _ h1;obtain⟨j,b1,b2,b3⟩:=d _ h2;rw[yl] at a3;rw[ym] at b3;obtain⟨s,hs,rfl⟩:=n6 a3;obtain⟨s',hs',rfl⟩:=n6 b3;exact⟨⟨s,hs,a1,a2⟩,⟨s',hs',b1,b2⟩⟩
lemma ik {f:ℕ}{m:Y ℕ}(h:∀ e∈m,bb f e=false):xt f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>change(@Bool.rec (λ_=>J) (xt f m) true (bb f e):J)=false;rw[bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
lemma Live.pos {m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):0< S.card:=by
 cases h with
 | stop=>simp
 | un=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
 | bi=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n:ℕ)(f:ℕ->ℕ):ℕ:=∑ j∈Finset.range n,f j*2 ^ (5*j)
lemma ar (n:ℕ)(f:ℕ->ℕ):pk (n+1) f=2 ^ (5*n)*f n+pk n f:=by rw[pk,Finset.sum_range_succ,<-pk];ring
lemma yr {n:ℕ}{f:ℕ->ℕ}(h:∀ j< n,f j< 32):pk n f< 2 ^ (5*n):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>have:=ih (λ j hj=>h j (by omega));have h2:=h n (by omega);rw[ar,show 5*(n+1)=5*n+5 by ring,pow_add];have:2 ^ (5*n)*f n≤ 2 ^ (5*n)*31:=Nat.mul_le_mul_left _ (by omega);omega
lemma jd (n:ℕ)(f g:ℕ->ℕ):pk n f+pk n g=pk n (λ j=>f j+g j):=by simp[pk,<-Finset.sum_add_distrib,add_mul]
lemma i6 {n:ℕ}{f g:ℕ->ℕ}(h:∀ j< n,f j=g j):pk n f=pk n g :=
 Finset.sum_congr rfl λ j hj=>by rw[h j (by simpa using hj)]
lemma s6 {n:ℕ}{f g:ℕ->ℕ}(h:∀ j< n,g j≤ f j):pk n f - pk n g=pk n (λ j=>f j - g j):=by
 have:pk n (λ j=>f j - g j)+pk n g=pk n f:=by rw[jd];exact i6 λ j hj=>Nat.sub_add_cancel (h j hj)
 omega
lemma gi {n:ℕ}{f:ℕ->ℕ}(h:∀ j< n,16≤ f j∧f j< 32) : pk n f&&&pk n (λ_=>16)=pk n (λ_=>16):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>
  have ih:=ih (λ j hj=>h j (by omega));have h1:pk n f< 2 ^ (5*n):=yr λ j hj=>(h j (by omega)).2;have h2:pk n (λ_=>16)< 2 ^ (5*n):=yr λ_ _=>by omega
  have h3:f n&&&16=16:=by
   obtain⟨a,b⟩:=h n (by omega);generalize f n=x at *
   interval_cases x<;>rfl
  rw[ar,ar];apply A7;intro i;rw[A3,H1 _ h1,H1 _ h2]
  split_ifs with hi
  · rw[<-A3,ih]
  · rw[<-A3,h3]
def bg (n x:ℕ):Prop:=∀ i,x.testBit i=true->i % 5=0∧i / 5< n
lemma yt {n:ℕ}:∀ {x:ℕ},bg n x->x=pk n (λ j=>(x.testBit (5*j)).toNat):=by
 induction n with
 | zero =>intro x h;simp only[pk,Finset.range_zero,Finset.sum_empty];apply A7;intro i;by_contra hc;have:=h i (by simpa using hc);omega
 | succ n ih =>
  intro x h
  have hm:bg n (x % 2 ^ (5*n)):=by intro i hi;simp only[H5,B1,F9] at hi;exact⟨(h i hi.2).1,by omega⟩
  have e:=ih hm
  have hd:x / 2 ^ (5*n)=(x.testBit (5*n)).toNat:=by
   apply A7;intro i;rw[K1]
   cases i with
   | zero=>cases hb:x.testBit (5*n)<;>simp[hb]
   | succ i =>
    have e1:x.testBit (i+1+5*n)=false:=by by_contra hc;have:=h _ (by simpa using hc);omega
    rw[e1]
    cases x.testBit (5*n)<;>simp[Nat.testBit_succ]
  rw[ar,<-hd]
  have e2:pk n (λ j=>(x.testBit (5*j)).toNat)=x % 2 ^ (5*n):=by
   conv_rhs=>rw[e]
   refine i6 λ j hj=>?_;rw[H5];simp[show 5*j< 5*n by omega]
  rw[e2];exact(Nat.div_add_mod x _).symm
lemma bh {n x y:ℕ}(d:bg n x):bg n (x&&&y):=λ i hi=>d i (by simp at hi;exact hi.1)
lemma dx {n x y:ℕ}(d:bg n x)(e:bg n y):bg n (x|||y):=λ i hi=>by
 simp at hi;exact hi.elim (d i) (e i)
def fl (w:W)(j:ℕ):ℕ:=(w.c.testBit (5*j)).toNat
lemma k8 (w:W)(j:ℕ):fl w j≤ 1:=by unfold fl;cases w.c.testBit (5*j)<;>simp
def cnt (v:List W)(j:ℕ):ℕ:=(v.map (λ w=>fl w j)).sum
lemma g4 (w:W)(v:Y W)(j:ℕ):cnt (w :: v) j=fl w j+cnt v j:=by simp[cnt]
lemma i0 {v d:Y W}(h:v.Perm d)(j:ℕ):cnt v j=cnt d j:=(h.map _).sum_eq
structure WOk (P:List ℕ) (w:W):Prop where
 pa:bg P.length w.a
 pb:bg P.length w.b
 ec:w.c=w.a|||w.b
 ca:∀ j< P.length,w.a.testBit (5*j)=true->w.s&&&P.getD j 0=0
 cb:∀ j< P.length,w.b.testBit (5*j)=true->w.s&&&P.getD j 0=P.getD j 0
lemma WOk.pc {P:Y ℕ}{w:W}(h:WOk P w):bg P.length w.c:=by rw[h.ec];exact dx h.pa h.pb
lemma WOk.cst {P:Y ℕ}{w:W}(h:WOk P w){j:ℕ}(e:j< P.length)(d:w.c.testBit (5*j)=true) : l7 (P.getD j 0) w.s:=by rw[h.ec,C7,D9] at d;exact d.elim (λ h1=>A5 (h.ca j e h1)) (λ h1=>A6 (h.cb j e h1))
def Cl (P:List ℕ)(T k:ℕ)(b:ℕ->ℕ)(u:ℕ)(S:Finset ℕ):Prop:=∀ j< P.length,∀ q,q+b j< k -> ¬ SolB (P.getD j 0) (T&&&P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure SpOk (l:ℕ) (w:W):Prop where
 ep:w.p=Nat.land w.s l
 eq:w.q=Nat.land (Nat.shiftRight w.s NN) l
 es0:w.sp0=sp false l w.s
 esN:w.spN=Nat.xor w.q (Nat.land w.p w.q)
 es1:w.sp1=Nat.xor w.p w.q
lemma la (l s a b c r:ℕ):SpOk l (xz l s a b c r):=by
 refine⟨rfl,rfl,?_,rfl,rfl⟩;apply A7;intro i;simp only[xz,b4,nl,nx,lw,B7,A3,C8]
 cases l.testBit i
 · simp
 · simp only[F5,H4,a6,A9]
   cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma cd {l:ℕ}{w:W}(h:SpOk l w)(d:J):lm d w=sp d l w.s:=by
 cases d
 · exact h.es0
 · apply A7;intro i;change w.sp1.testBit i=(sp true l w.s).testBit i;rw[h.es1,h.ep,h.eq];simp only[b4,nl,nx,lw,B7,A3,C8]
   cases l.testBit i
   · simp
   · simp only[F5,H4,a6,A8]
lemma du {d:J}{l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w):tm d v=cov d l v:=by
 induction v with
 | nil=>rfl
 | cons w v ih =>change Nat.lor (lm d w) (tm d v)=Nat.lor (sp d l w.s) (cov d l v);rw[cd (e w (by simp)),ih (λ u hu=>e u (by simp[hu]))]
def s7 (v:List W):ℕ->ℕ->ℕ->ℕ := @List.rec _ (λ_=>ℕ->ℕ->ℕ->ℕ) (λ_ b c3=>Nat.xor b c3) (λ w _ ih a b c3=>ih (Nat.lor a w.sp1) (Nat.lor b (Nat.land a w.sp1)) (Nat.lor c3 (Nat.land b w.sp1))) v
def f6 (d:Bool)(v:List W):ℕ:=bif d then s7 v 0 0 0 else 0
lemma ia {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w) : ∀ a b k,ds l v a b k=@Bool.rec (λ_=>J) false (k (Nat.xor l (l5 false l v a b))) (Nat.beq (Nat.lor a (cov false l v)) l):=by
 induction v with
 | nil=>intro a b k;change @Bool.rec (λ_=>J) false (k (Nat.xor l b)) (Nat.beq a l)=_;rw[show Nat.lor a (cov false l [])=a from Nat.or_zero a];rfl
 | cons w v ih =>intro a b k;change ds l v (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k=_;rw[(d w (by simp)).es0,ih (λ u hu=>d u (by simp[hu]))];change @Bool.rec (λ_=>J) false (k (Nat.xor l (l5 false l (w :: v) a b))) (Nat.beq (Nat.lor (Nat.lor a (sp false l w.s)) (cov false l v)) l)=_;rw[show Nat.lor (Nat.lor a (sp false l w.s)) (cov false l v)=Nat.lor a (Nat.lor (sp false l w.s) (cov false l v)) from Nat.or_assoc _ _ _];rfl
lemma ib {l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : ∀ a b c3 k,dt l v a b c3 k=@Bool.rec (λ_=>J) false (k (Nat.xor l (l5 true l v a b)) (s7 v a b c3)) (Nat.beq (Nat.lor a (cov true l v)) l):=by
 induction v with
 | nil=>intro a b c3 k;change @Bool.rec (λ_=>J) false (k (Nat.xor l b) (Nat.xor b c3)) (Nat.beq a l)=_;rw[show Nat.lor a (cov true l [])=a from Nat.or_zero a];rfl
 | cons w v ih =>intro a b c3 k;have hw:w.sp1=sp true l w.s:=cd (d:=true) (e w (by simp));change dt l v (Nat.lor a w.sp1) (Nat.lor b (Nat.land a w.sp1)) (Nat.lor c3 (Nat.land b w.sp1)) k=_;rw[ih (λ u hu=>e u (by simp[hu]))];change @Bool.rec (λ_=>J) false (k (Nat.xor l (l5 true l v (Nat.lor a w.sp1) (Nat.lor b (Nat.land a w.sp1)))) (s7 (w :: v) a b c3)) (Nat.beq (Nat.lor (Nat.lor a w.sp1) (cov true l v)) l)=_;rw[hw];change @Bool.rec (λ_=>J) false (k (Nat.xor l (l5 true l (w :: v) a b)) (s7 (w :: v) a b c3)) (Nat.beq (Nat.lor (Nat.lor a (sp true l w.s)) (cov true l v)) l)=_;rw[show Nat.lor (Nat.lor a (sp true l w.s)) (cov true l v)=Nat.lor a (Nat.lor (sp true l w.s) (cov true l v)) from Nat.or_assoc _ _ _];rfl
def st3 (k:ℕ):Bool × Bool × Bool:=match k with|0=>(false,false,false)|1=>(true,false,false)|2=>(true,true,false)|_=>(true,true,true)
lemma lr (i:ℕ)(v:Y W):∀ k a b c3,(a.testBit i,b.testBit i,c3.testBit i)=st3 k -> (s7 v a b c3).testBit i=decide (k+(v.filter (λ w=>w.sp1.testBit i)).length=2):=by
 induction v with
 | nil =>intro k a b c3 h;change(Nat.xor b c3).testBit i=decide (k+0=2);rw[nx,B7];rcases k with _|_|_|k<;>simp_all[st3]
 | cons w v ih =>
  intro k a b c3 h;change(s7 v (Nat.lor a w.sp1) (Nat.lor b (Nat.land a w.sp1)) (Nat.lor c3 (Nat.land b w.sp1))).testBit i=_;rw[C5]
  cases hw:w.sp1.testBit i with
  | false =>
   have h':((Nat.lor a w.sp1).testBit i,(Nat.lor b (Nat.land a w.sp1)).testBit i,(Nat.lor c3 (Nat.land b w.sp1)).testBit i)=st3 k:=by simp only[no,nl,C7,A3,hw,Bool.and_false,Bool.or_false];exact h
   simpa[hw] using ih k _ _ _ h'
  | true =>
   have h':((Nat.lor a w.sp1).testBit i,(Nat.lor b (Nat.land a w.sp1)).testBit i,(Nat.lor c3 (Nat.land b w.sp1)).testBit i)=st3 (k+1):=by
    simp only[no,nl,C7,A3,hw,F5,Bool.or_true]
    rcases k with _|_|_|k<;>simp_all[st3]
   have:=ih (k+1) _ _ _ h';simp only[hw,ite_true,G3] at this⊢;rwa[show k+((v.filter (λ w=>w.sp1.testBit i)).length+1)=k+1+(v.filter (λ w=>w.sp1.testBit i)).length by omega]
lemma yi {v:Y W}{i:ℕ}(h:(s7 v 0 0 0).testBit i=true):(v.filter (λ w=>w.sp1.testBit i)).length=2:=by have:=lr i v 0 0 0 0 (by simp[st3]);rw[h] at this;simpa using this.symm
lemma te {l m:ℕ}{w:W}(e:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true)(h:SpOk l w) : w.spN=sp false l (w.s^^^m):=by
 rw[h.esN,h.ep,h.eq];apply A7;intro i;simp only[nl,nx,lw,B7,A3,C8,b4]
 cases d:l.testBit i
 · simp
 · obtain⟨f,k⟩:=e i d;simp only[d,H4,F5,a6,A9,B7,f,k]
   cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
structure StOk (P:List ℕ) (T l k t z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:r4 v S
 wok:∀ w∈v,WOk P w
 good:∀ w∈v,cg l w.s
 spok:∀ w∈v,SpOk l w
 bud:∃ b:ℕ->ℕ,(∀ j< P.length,b j≤ 15)∧Cl P T k b t S∧z=pk P.length (λ j=>16+b j - cnt v j)
structure Ctx (P:List ℕ) (l m g T:ℕ):Prop where
 lg:∀ i,l.testBit i=true->Lg NN m T i∧AA.testBit i=true
 hP:∀ j< P.length,P.getD j 0&&&m=P.getD j 0∧T&&&P.getD j 0≠0∧T&&&P.getD j 0≠P.getD j 0
 hg:g=pk P.length (λ_=>16)
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma y0 {k n t:ℕ}{v:Y W}{S:I ℕ}{b:ℕ->ℕ}(d:r4 v S)(f:∀ w∈v,WOk P w)(z:Cl P T k b t S)(hm:Min R m T n t S)(hk:n≤ k):∀ j< P.length,cnt v j≤ b j:=by
 intro j hj;obtain⟨p1,p2,p3⟩:=X.hP j hj;obtain⟨q,hq,hs⟩:=hm.const p1 p2 p3;have h0:¬ q+b j< k:=λ h=>z j hj q h hs
 have:cnt v j≤ (S.filter (l7 (P.getD j 0))).card:=by
  have e:cnt v j=(v.filter (λ w=>w.c.testBit (5*j))).length:=by
   clear d f
   induction v with
   | nil=>rfl
   | cons w v ih =>
    rw[g4,ih,C5,fl]
    cases w.c.testBit (5*j)<;>simp;omega
  rw[e,<-G0 W.s,<-J1 (d.1.sublist (E2.map _))];apply G1;intro x hx;simp only[F2,D1,D0] at hx;obtain⟨w,⟨h1,h2⟩,rfl⟩:=hx;rw[Finset.mem_filter];exact⟨d.mem.2 ⟨w,h1,rfl⟩,(f w h1).cst hj h2⟩
 omega
lemma sg {k f t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S)(n:Min R m T f t S)(h:f≤ k) : Nat.beq (Nat.land z g) g=true:=by
 obtain⟨b,hb,hc,hz⟩:=e.bud;have d:=y0 X e.rep e.wok hc n h;rw[nl,hz,X.hg,gi];· simp
 intro j hj;have:=hb j hj;have:=d j hj;omega
lemma g9 {f:ℕ->ℕ->Y W->J}{v z t k e:ℕ}{r:Y W}{S:I ℕ}{n:(Y W->J)->J}(d:∀ h,n h=h r)(hr:StOk P T l k t z r S)(hm:Min R m T e t S)(hk:e≤ k)(h:b9 f g v n z=false):f v z r=false:=by simp only[b9,bR,t8,sg X hr hm hk,cond_true,d] at h;exact h
end sound
lemma z4 (x:ℕ){v:Y W}(k:(v.map W.s).Nodup):∀ h,p6 x v h=h (v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s x))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h;simp only[B6,B8] at k;change(@Bool.rec (λ_=>J) (p6 x v (λ r=>h (w :: r))) (h v) (Nat.beq w.s x):J)=_;rw[bR,C5]
  cases n:Nat.beq w.s x with
  | false=>simp[ih k.2]
  | true =>
   have d:=A2 n
   have hf:v.filter (λ u=>!Nat.beq u.s x)=v:=List.filter_eq_self.2 λ u hu=>by
    have f:u.s≠x:=λ e=>k.1 (by rw[d,<-e];exact C2 hu);simp[B5.2 λ h0=>f (A2 h0)]
   simp[hf]
lemma am8 (x y:ℕ){v:Y W}(f:(v.map W.s).Nodup):∀ h,rm x y v h=h (v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s y))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h;simp only[B6,B8] at f;change(@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (rm x y v (λ r=>h (w :: r))) (p6 x v h) (Nat.beq w.s y)) (p6 y v h) (Nat.beq w.s x):J)=_;rw[bR,bR,C5]
  cases t:Nat.beq w.s x with
  | true =>have k:=A2 t;simp only[Bool.true_or,H8,A8,z4 y f.2];congr 1;apply List.filter_congr;intro u hu;have d:u.s≠x:=λ e=>f.1 (by rw[k,<-e];exact C2 hu);simp[B5.2 λ h0=>d (A2 h0)]
  | false =>
   cases z:Nat.beq w.s y with
   | true =>have n:=A2 z;simp only[Bool.false_or,H8,A9,A8,z4 x f.2];congr 1;apply List.filter_congr;intro u hu;have d:u.s≠y:=λ e=>f.1 (by rw[n,<-e];exact C2 hu);simp[B5.2 λ h0=>d (A2 h0)]
   | false=>simp[ih f.2]
lemma m7 (o:W)(x:ℕ)(z:o.s≠x){v:Y W}(f:(v.map W.s).Nodup)(k:∀ w∈v,w.s≠o.s) : ∀ h,y3 o x v h=w4 o v (λ r0=>p6 x r0 h):=by
 have d:Nat.beq o.s x=false:=B5.2 λ h0=>z (A2 h0)
 induction v with
 | nil=>intro h;change h [o]=@Bool.rec (λ_=>J) (h [o]) (h []) (Nat.beq o.s x);rw[d]
 | cons w t ih =>
  intro h;simp only[B6,B8] at f;have e:∀ u∈t,u.s≠o.s:=λ u hu=>k u (by simp[hu])
  change @Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J) (y3 o x t (λ r=>h (w :: r))) (w4 o t h) (Nat.beq w.s x))
   (@Bool.rec (λ_=>J) (p6 x (w :: t) (λ r=>h (o :: r))) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) =
   @Bool.rec (λ_=>J)
    (w4 o t (λ r=>@Bool.rec (λ_=>J) (p6 x r (λ r'=>h (w :: r'))) (h r) (Nat.beq w.s x)))
    (@Bool.rec (λ_=>J) (p6 x (o :: w :: t) h) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)
  cases Nat.ble w.s o.s with
  | false =>
   cases n:Nat.beq w.s x with
   | false=>exact ih f.2 e _
   | true=>rfl
  | true =>
   cases Nat.beq o.s w.s
   · change p6 x (w :: t) (λ r=>h (o :: r))=@Bool.rec (λ_=>J) (p6 x (w :: t) (λ r=>h (o :: r))) (h (w :: t)) (Nat.beq o.s x);rw[d]
   · rfl
lemma cx (o:W)(x y:ℕ)(n:o.s≠x)(z:o.s≠y){v:Y W}(k:(v.map W.s).Nodup)(ho:∀ w∈v,w.s≠o.s) : ∀ h,y4 o x y v h=w4 o v (λ r0=>rm x y r0 h):=by
 have e:Nat.beq o.s x=false:=B5.2 λ h0=>n (A2 h0);have f:Nat.beq o.s y=false:=B5.2 λ h0=>z (A2 h0)
 induction v with
 | nil =>intro h;change h [o]=@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (h [o]) (h []) (Nat.beq o.s y)) (h []) (Nat.beq o.s x);rw[e,f]
 | cons w t ih =>
  intro h;simp only[B6,B8] at k;have d:∀ u∈t,u.s≠o.s:=λ u hu=>ho u (by simp[hu])
  change @Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (y4 o x y t (λ r=>h (w :: r))) (y3 o x t h) (Nat.beq w.s y)) (y3 o y t h) (Nat.beq w.s x))
   (@Bool.rec (λ_=>J) (rm x y (w :: t) (λ r=>h (o :: r))) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) =
   @Bool.rec (λ_=>J)
    (w4 o t (λ r=>@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (rm x y r (λ r'=>h (w :: r'))) (p6 x r h) (Nat.beq w.s y)) (p6 y r h) (Nat.beq w.s x)))
    (@Bool.rec (λ_=>J) (rm x y (o :: w :: t) h) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)
  cases Nat.ble w.s o.s with
  | false =>
   cases Nat.beq w.s x with
   | true=>exact m7 o y z k.2 d _
   | false =>
    cases Nat.beq w.s y with
    | true=>exact m7 o x n k.2 d _
    | false=>exact ih k.2 d _
  | true =>
   cases Nat.beq o.s w.s
   · change rm x y (w :: t) (λ r=>h (o :: r))=@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (rm x y (w :: t) (λ r=>h (o :: r))) (p6 x (w :: t) h) (Nat.beq o.s y)) (p6 y (w :: t) h) (Nat.beq o.s x);rw[e,f]
   · rfl
lemma bf (o:W)(v:Y W)(d:∀ w∈v,w.s≠o.s):∃ r:Y W,r.Perm (o :: v)∧∀ h,w4 o v h=h r:=by
 induction v with
 | nil=>exact⟨[o],List.Perm.refl _,λ h=>rfl⟩
 | cons w v ih =>
  obtain⟨r,hp,hr⟩:=ih λ w' hw'=>d w' (by simp[hw'])
  have e:∀ h,w4 o (w :: v) h=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else w4 o v (λ r=>h (w :: r)):=by
   intro h
   change(@Bool.rec (λ_=>J) (w4 o v (λ r=>h (w :: r)))
    (@Bool.rec (λ_=>J) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s):J)=_
   rw[bR,bR]
  cases hb:Nat.ble w.s o.s with
  | true =>refine⟨o :: w :: v,List.Perm.refl _,λ h=>?_⟩;have:Nat.beq o.s w.s=false:=B5.2 λ h=>d w (by simp) (A2 h).symm;rw[e,hb,this];rfl
  | false =>refine⟨w :: r,(List.Perm.cons w hp).trans (List.Perm.swap _ _ _),λ h=>?_⟩;rw[e,hb,hr];rfl
lemma d7 {v:Y W}(k:(v.map W.s).Nodup){a:W}(d:a∈v) : (a :: v.filter (λ w=>!Nat.beq w.s a.s)).Perm v:=by
 induction v with
 | nil=>simp at d
 | cons w v ih =>
  simp only[B6,B8,D1,not_exists,not_and] at k;have f:∀ x y:ℕ,x≠y->Nat.beq x y=false:=λ x y h=>B5.2 λ h'=>h (A2 h');simp only[B3] at d
  rcases d with rfl|d
  · have:v.filter (λ w=>!Nat.beq w.s a.s)=v:=by
     rw[List.filter_eq_self];intro w' hw';rw[f _ _ (k.1 w' hw')];rfl
    rw[C5,this];simp
  · rw[C5,f w.s a.s (λ e=>k.1 a d e.symm)];simp only[J3,if_true];exact(List.Perm.swap _ _ _).trans ((ih k.2 d).cons w)
lemma xl {v:Y W}{x y:ℕ}:v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s y)) = (v.filter (λ w=>!Nat.beq w.s x)).filter (λ w=>!Nat.beq w.s y):=by rw[List.filter_filter];congr 1;funext w;cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>rfl
lemma am {v:Y W}{x:ℕ}:v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s x))=v.filter (λ w=>!Nat.beq w.s x):=by congr 1;funext w;cases Nat.beq w.s x<;>rfl
inductive Shape (o a c:W) (v:List W):Bool->Bool->List W->Prop
 | ff {r}:(a :: c :: r).Perm (o :: v)->Shape o a c v false false r
 | tf {r}:(c :: r).Perm (o :: v)->Shape o a c v true false r
 | ft {r}:(a :: r).Perm (o :: v)->Shape o a c v false true r
 | tt {r}:r.Perm (o :: v)->Shape o a c v true true r
lemma Shape.cnt {o a c:W}{v r:Y W}{ka d:J}(h:Shape o a c v ka d r)(j:ℕ) : cnt r j+(bif ka then 0 else fl a j)+(bif d then 0 else fl c j)=fl o j+cnt v j:=by
 cases h with
 | ff h=>have:=i0 h j;simp only[g4] at this;simp;omega
 | tf h=>have:=i0 h j;simp only[g4] at this;simp;omega
 | ft h=>have:=i0 h j;simp only[g4] at this;simp;omega
 | tt h=>have:=i0 h j;simp only[g4] at this;simp;omega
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
lemma Shape.rep {o a c:W}{v r:Y W}{ka kc:J}(h:Shape o a c v ka kc r){S S':I ℕ}(hr:r4 v S)(ha:a∈v)(hc:c∈v)(h2:a.s≠c.s)(ho:o.s∉S)(t:∀ x,x∈S' ↔ x=o.s∨(x∈S∧(x=a.s->ka=true)∧(x=c.s->kc=true))):r4 r S':=by
 have d:((o :: v).map W.s).Nodup:=by simp only[B6,B8];refine⟨λ hm=>ho ?_,hr.1⟩;rw[<-hr.2];simpa using hm
 have f:∀ x,x∈v.map W.s ↔ x∈S:=λ x=>by rw[<-hr.2];simp
 have hm:∀ x,x∈(o :: v).map W.s ↔ x=o.s∨x∈S:=λ x=>by simp only[B6,B3,f]
 have z:=(f a.s).1 (C2 ha);have h0:=(f c.s).1 (C2 hc);have k:a.s≠o.s:=λ e=>ho (e ▸ z);have n:c.s≠o.s:=λ e=>ho (e ▸ h0)
 cases h with
 | ff h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[B6,B8,B3,not_or] at hn;refine⟨hn.2.2,J2 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[B6,B3] at hx;rw[F2,t];constructor
  · intro h1;have n1:x≠a.s:=λ e=>hn.1.2 (e ▸ h1);have n2:x≠c.s:=λ e=>hn.2.1 (e ▸ h1)
    rcases hx.1 (A6 (A6 h1)) with e|e
    · exact A5 e
    · exact A6 ⟨e,λ e=>absurd e n1,λ e=>absurd e n2⟩
  · rintro (e|⟨e,f1,f2⟩)
    · rcases hx.2 (A5 e) with e'|e'|e'
      · exact absurd (e'.symm.trans e) k
      · exact absurd (e'.symm.trans e) n
      · exact e'
    · rcases hx.2 (A6 e) with e'|e'|e'
      · exact absurd (f1 e') (by simp)
      · exact absurd (f2 e') (by simp)
      · exact e'
 | tf h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[B6,B8] at hn;refine⟨hn.2,J2 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[B6,B3] at hx;rw[F2,t];constructor
  · intro h1;have n2:x≠c.s:=λ e=>hn.1 (e ▸ h1)
    rcases hx.1 (A6 h1) with e|e
    · exact A5 e
    · exact A6 ⟨e,λ_=>rfl,λ e=>absurd e n2⟩
  · rintro (e|⟨e,f1,f2⟩)
    · exact(hx.2 (A5 e)).resolve_left λ e'=>n (e'.symm.trans e)
    · exact(hx.2 (A6 e)).resolve_left λ e'=>by simpa using f2 e'
 | ft h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[B6,B8] at hn;refine⟨hn.2,J2 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[B6,B3] at hx;rw[F2,t];constructor
  · intro h1;have n2:x≠a.s:=λ e=>hn.1 (e ▸ h1)
    rcases hx.1 (A6 h1) with e|e
    · exact A5 e
    · exact A6 ⟨e,λ e=>absurd e n2,λ_=>rfl⟩
  · rintro (e|⟨e,f1,f2⟩)
    · exact(hx.2 (A5 e)).resolve_left λ e'=>k (e'.symm.trans e)
    · exact(hx.2 (A6 e)).resolve_left λ e'=>by simpa using f1 e'
 | tt h =>have hn:=(h.map W.s).nodup_iff.2 d;refine⟨hn,J2 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;rw[F2,t,hx];simp
lemma ll {o a c:W}{v r:Y W}(ho:∀ w∈v,w.s≠o.s)(e:r.Perm (o :: v))(hv:(v.map W.s).Nodup)(t:a∈v)(z:c∈v)(n:a.s≠c.s) : Shape o a c v false false (r.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s c.s))) ∧ Shape o a c v true false (r.filter (λ w=>!(Nat.beq w.s c.s||Nat.beq w.s c.s))) ∧ Shape o a c v false true (r.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s)))∧Shape o a c v true true r:=by
 have d:(r.map W.s).Nodup:=by refine(e.map W.s).nodup_iff.2 ?_;simp only[B6,B8,D1,not_exists,not_and];exact⟨λ w hw=>ho w hw,hv⟩
 have f:a∈r:=e.symm.subset (by simp[t]);have k:c∈r:=e.symm.subset (by simp[z]);refine⟨.ff ?_,.tf ?_,.ft ?_,.tt e⟩
 · rw[xl];have h1:=d7 d f
   have h2:c∈r.filter (λ w=>!Nat.beq w.s a.s):=by rw[D0];refine⟨k,?_⟩;rw[B5.2 λ h=>n (A2 h).symm];rfl
   exact((d7 (d.sublist (E2.map _)) h2).cons a).trans (h1.trans e)
 · rw[am];exact(d7 d k).trans e
 · rw[am];exact(d7 d f).trans e
lemma jl {v:Y W}{a c:W}(f:a∈v)(k:c∈v)(e:(v.map W.s).Nodup)(d:a.s≠c.s)(j:ℕ) : fl a j+fl c j≤ cnt v j:=by
 have h1:=i0 (d7 e f) j
 have h2:c∈v.filter (λ w=>!Nat.beq w.s a.s):=by rw[D0];refine⟨k,?_⟩;rw[B5.2 λ h=>d (A2 h).symm];rfl
 have h3:=i0 (d7 (e.sublist (E2.map _)) h2) j;simp only[g4] at h1 h3;omega
lemma jk {v:Y W}{a:W}(d:a∈v)(e:(v.map W.s).Nodup)(j:ℕ):fl a j≤ cnt v j:=by have h1:=i0 (d7 e d) j;simp only[g4] at h1;omega
def lf (nr:ℕ)(d:Bool)(a c:W):W := bif d then (λ p q=>(λ pq=>⟨a.s|||c.s,a.a&&&c.a,a.b|||c.b,(a.a&&&c.a)|||(a.b|||c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq,Nat.xor p q⟩) (Nat.land p q)) (Nat.lor a.p c.p) (Nat.lor a.q c.q) else (λ p q=>(λ pq=>⟨a.s&&&c.s,a.a|||c.a,a.b&&&c.b,(a.a|||c.a)|||(a.b&&&c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq,Nat.xor p q⟩) (Nat.land p q)) (Nat.land a.p c.p) (Nat.land a.q c.q)
def a0 (d:Bool)(a c:W):W:=lf 0 d a c
lemma bq (e:ℕ)(d:J)(a c:W):(lf e d a c).s=op d a.s c.s:=by cases d<;>rfl
lemma sz {l:ℕ}{a c:W}(d:J)(f:SpOk l a)(h:SpOk l c):SpOk l (a0 d a c):=by
 have ep:(a0 d a c).p=Nat.land (a0 d a c).s l:=by cases d<;>(apply A7;intro i;simp only[a0,lf,A9,A8,nl,no,A3,C7,f.ep,h.ep];cases a.s.testBit i<;>cases c.s.testBit i<;>cases l.testBit i<;>rfl)
 have eq:(a0 d a c).q=Nat.land (Nat.shiftRight (a0 d a c).s NN) l:=by cases d<;>(apply A7;intro i;simp only[a0,lf,A9,A8,nl,no,lw,A3,C7,C8,f.eq,h.eq];cases a.s.testBit (NN+i)<;>cases c.s.testBit (NN+i)<;>cases l.testBit i<;>rfl)
 refine⟨ep,eq,?_,by cases d<;>rfl,by cases d<;>rfl⟩
 have e:(a0 d a c).sp0=Nat.xor (a0 d a c).p (Nat.land (a0 d a c).p (a0 d a c).q):=by cases d<;>rfl
 rw[e,ep,eq];apply A7;intro i;simp only[nl,nx,lw,b4,B7,A3,C8]
 cases l.testBit i
 · simp
 · simp only[F5,H4,a6,A9]
   cases (a0 d a c).s.testBit i<;>cases (a0 d a c).s.testBit (NN+i)<;>rfl
lemma p9 (d:J)(a c:W):(a0 d a c).s=op d a.s c.s:=bq 0 d a c
lemma yb {P:Y ℕ}{a c:W}(k:ℕ)(d:J)(e:WOk P a)(f:WOk P c):WOk P (lf k d a c):=by
 cases d
 · refine⟨dx e.pa f.pa,bh e.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   · have h:(a.a|||c.a).testBit (5*j)=true:=h;rw[C7,D9] at h;rw[bq k,u5]
     rcases h with h|h
     · rw[e.ca j hj h];simp[op]
     · rw[f.ca j hj h];simp[op]
   · have h:(a.b&&&c.b).testBit (5*j)=true:=h;rw[A3,B1] at h;rw[bq k,u5,e.cb j hj h.1,f.cb j hj h.2,aq]
 · refine⟨bh e.pa,dx e.pb f.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   · have h:(a.a&&&c.a).testBit (5*j)=true:=h;rw[A3,B1] at h;rw[bq k,u5,e.ca j hj h.1,f.ca j hj h.2,aq]
   · have h:(a.b|||c.b).testBit (5*j)=true:=h;rw[C7,D9] at h;rw[bq k,u5]
     rcases h with h|h
     · rw[e.cb j hj h];apply A7;intro i;simp[op]
     · rw[f.cb j hj h];apply A7;intro i;simp[op]
lemma ac4 {P:Y ℕ}{a c:W}(d:J)(e:WOk P a)(f:WOk P c):WOk P (a0 d a c):=yb 0 d e f
lemma yc {l x y:ℕ}(d:J)(e:cg l x)(f:cg l y):cg l (op d x y):=by
 refine⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
 · rw[a9,a9,e.1 i j h h1 h2,f.1 i j h h1 h2]
 · rw[a9,a9,e.2 i j h h1 h2,f.2 i j h h1 h2]
lemma ab4 {P:Y ℕ}{a c:W}(d:WOk P a):a.c&&&c.c=pk P.length (λ j=>fl a j*fl c j):=by rw[yt (bh (y:=c.c) d.pc)];refine i6 λ j _=>?_;rw[A3];unfold fl;cases a.c.testBit (5*j)<;>cases c.c.testBit (5*j)<;>rfl
lemma ac {P:Y ℕ}{a:W}(d:WOk P a):a.c=pk P.length (fl a):=yt d.pc
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma eu {k k' t z:ℕ}{v r:Y W}{S S':I ℕ}{f:J}{a c:W}{ka kc:J}(n:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hb:Bi R f a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(a3:ka=decide (a.s∈S'))(a4:kc=decide (c.s∈S'))(h3:Shape (a0 f a c) a c v ka kc r) : StOk P T l k t (z+(a.c&&&c.c) - (a0 f a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧ (∀ da dc:J,(da=false->ka=true)->(dc=false->kc=true) -> Nat.beq (Nat.land (z+(a.c&&&c.c) - (a0 f a c).c - (bif da then 0 else a.c) - (bif dc then 0 else c.c)) g) g=true):=by
 obtain⟨b,h1,h9,hz⟩:=n.bud;have b0:=y0 X n.rep n.wok h9 hm (by omega);have h8:a.s≠c.s:=hb.1;have b3:=hb.fresh hl hm.2;have a2:(a0 f a c).s∉S:=by rw[p9];exact λ h=>b3 (a8 _ _ (by simpa using h))
 have wa:=n.wok a ha;have wc:=n.wok c hc;have wo:=ac4 f wa wc
 have h6:r4 r S':=by
  refine h3.rep n.rep ha hc h8 a2 λ x=>?_;obtain⟨_,U,e1,e2,_⟩:=hb;rw[p9] at a2⊢
  rw[e2,A4];constructor
  · rintro (h|h)
    · exact A5 h
    · refine A6 ⟨by rw[e1];simp[h],?_,?_⟩
      · rintro rfl;rw[a3,e2];simp[h]
      · rintro rfl;rw[a4,e2];simp[h]
  · rintro (h|⟨h,f1,f2⟩)
    · exact A5 h
    · rw[e1] at h;simp only[A4] at h
      rcases h with h|h|h
      · have:=f1 h;rw[a3,F9,e2,A4] at this;rw[h];exact this
      · have:=f2 h;rw[a4,F9,e2,A4] at this;rw[h];exact this
      · exact A6 h
 have h7:∀ w∈r,WOk P w:=λ w hw=>(h3.mem hw).elim (λ e=>e ▸ wo) (n.wok w)
 have q0:∀ w∈r,cg l w.s:=λ w hw=>by
  rcases h3.mem hw with rfl|h
  · rw[p9];exact yc _ (n.good a ha) (n.good c hc)
  · exact n.good w h
 let b':ℕ->ℕ:=λ j=>b j - max (fl a j) (fl c j)
 have h4:Cl P T k b' t S':=by
  intro j hj q hq hsol;have c1:=b0 j hj;have h2:=jl ha hc n.rep.1 h8 j;simp only[b'] at hq
  by_cases d:a.c.testBit (5*j)=true∨c.c.testBit (5*j)=true
  · refine h9 j hj q ?_ (hb.kill (d.imp (wa.cst hj) (wc.cst hj)) hsol)
    have:1≤ max (fl a j) (fl c j):=by rcases d with h|h<;>simp[fl,h]
    have:=k8 a j;have:=k8 c j;omega
  · push Not at d;refine h9 j hj (q+1) ?_ (hb.im hsol);have e1:fl a j=0:=by simp[fl,d.1]
    have e2:fl c j=0:=by simp[fl,d.2]
    rw[e1,e2] at hq;simp at hq;omega
 have b1:=hb.min hl hm.2;have h5:=y0 X h6 h7 h4 b1 hk
 have h0:∀ j< P.length,1≤ 16+b j - cnt v j+fl a j*fl c j∧fl (a0 f a c) j≤ 1 ∧
   16≤ 16+b j - cnt v j+fl a j*fl c j - fl (a0 f a c) j∧16+b j - cnt v j+fl a j*fl c j - fl (a0 f a c) j< 32 ∧
   16+b j - cnt v j+fl a j*fl c j - fl (a0 f a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0)=16+b' j - cnt r j:=by
  intro j hj;have q1:=b0 j hj;have q2:=h5 j hj;have q3:=jl ha hc n.rep.1 h8 j;have q4:=h1 j hj;have q5:=h3.cnt j;have q6:=k8 a j;have q7:=k8 c j;have q8:=k8 (a0 f a c) j;simp only[b'] at q2⊢
  generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (a0 f a c) j=fo at *
  interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5⊢<;>omega
 have e1:z+(a.c&&&c.c) - (a0 f a c).c=pk P.length (λ j=>16+b j - cnt v j+fl a j*fl c j - fl (a0 f a c) j):=by rw[hz,ab4 wa,ac wo,jd,s6];intro j hj;have:=h0 j hj;omega
 have a1:∀ w∈r,SpOk l w:=λ w hw=>by
  rcases h3.mem hw with rfl|hw;exact sz f (n.spok a ha) (n.spok c hc);exact n.spok w hw
 refine⟨⟨h6,h7,q0,a1,b',λ j hj=>?_,h4,?_⟩,?_⟩
 · have:=h1 j hj;simp only[b'];omega
 · rw[e1]
   have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):=by
    cases ka
    · simp[pk]
    · exact ac wa
   have ec:(bif kc then c.c else 0)=pk P.length (λ j=>bif kc then fl c j else 0):=by
    cases kc
    · simp[pk]
    · exact ac wc
   have b2:∀ j,(bif ka then fl a j else 0)≤ 1:=λ j=>by cases ka<;>simp[k8]
   have c0:∀ j,(bif kc then fl c j else 0)≤ 1:=λ j=>by cases kc<;>simp[k8]
   rw[ea,ec,s6,s6]
   · exact i6 λ j hj=>(h0 j hj).2.2.2.2
   · intro j hj;have:=h0 j hj;have:=b2 j;have:=c0 j;omega
   · intro j hj;have:=h0 j hj;have:=b2 j;omega
 · intro da dc hda hdc;have e2:(bif da then 0 else a.c)=pk P.length (λ j=>bif da then 0 else fl a j):=by cases da with|false=>exact ac wa|true=>simp[pk]
   have e3:(bif dc then 0 else c.c)=pk P.length (λ j=>bif dc then 0 else fl c j):=by cases dc with|false=>exact ac wc|true=>simp[pk]
   rw[e1,e2,e3,s6,s6,nl,X.hg,gi];· simp
   · intro j hj;have q2:=h5 j hj;have q4:=h1 j hj;have q6:=k8 a j;have q7:=k8 c j;have hn:=h0 j hj;simp only[b'] at q2 hn
     cases da<;>cases dc<;>cases ka<;>cases kc<;>simp at hda hdc hn⊢<;>omega
   · intro j hj;have:=h0 j hj;have:=k8 a j;have:=k8 c j;cases da<;>cases dc<;>simp<;>omega
   · intro j hj;have:=h0 j hj;have:=k8 a j;cases da<;>simp<;>omega
lemma jm {k' t:ℕ}{v:Y W}{S S':I ℕ}{f:J}{a c:W}{i:ℕ}(hr:r4 v S)(hb:Bi R f a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hk:a.s∉S')(hu:(Nat.land (sp (pos' t) l a.s) (d5 (pos' t) l v)).testBit i=true) : bif f then c.s.testBit (NN+i)=false else c.s.testBit i=true:=by
 obtain⟨z,u1,u2⟩:=n5 hr ha hu;obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i z;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;have k:c.s≠a.s:=hb.1.symm;have d:=hb.sub.2.2 hw;rw[A4] at d
 have hg:a6 NN (pos' t) (op f a.s c.s) i=true:=by
  rcases d with rfl|h
  · exact hs
  · have:=u2 w h (λ e=>hk (e ▸ hw));rw[this] at hs;simp at hs
 have n:=u2 c.s hb.sub.2.1 k;revert hg n u1;unfold a6;simp only[a9]
 cases pos' t<;>cases f<;>cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>cases c.s.testBit i <;>
  cases c.s.testBit (NN+i)<;>simp
end sound
def w5 (d:Bool)(l o tw2:ℕ)(w:W):X := ⟨w,w.s,w.p,w.q,Nat.land (sp d l w.s) o,Nat.beq w.r 0,Nat.beq (Nat.land (sp d l w.s) o) 0,Nat.land w.sp0 tw2,Nat.land w.spN tw2⟩
lemma cz {d:J}{l o e:ℕ}{v:Y W}(f:∀ w∈v,SpOk l w) : yp d o e v=v.map (w5 d l o e):=by
 induction v with
 | nil=>rfl
 | cons w t ih =>change ⟨w,w.s,w.p,w.q,Nat.land (lm d w) o,Nat.beq w.r 0,Nat.beq (Nat.land (lm d w) o) 0,Nat.land w.sp0 e,Nat.land w.spN e⟩ :: yp d o e t=w5 d l o e w :: t.map (w5 d l o e);rw[ih (λ u hu=>f u (by simp[hu])),cd (f w (by simp))];rfl
lemma ks {l o:ℕ}{w:W}(e:SpOk l w)(f:Nat.beq (Nat.land w.sp0 o) 0=true) : Nat.add (Nat.land w.spN o) AA=ad true l o w:=by
 have d:Nat.land (sp false l w.s) o=0:=by rw[<-e.es0];exact A2 f
 unfold ad;dsimp only;rw[d,E9];dsimp only;unfold fi;congr 1;apply A7;intro i;have b0:=congrArg (λ n=>n.testBit i) d;rw[e.esN,e.ep,e.eq];simp only[b4,a6,A9,A8,nl,nx,lw,A3,B7,C8,F4] at b0⊢
 cases hl:l.testBit i<;>cases h:w.s.testBit i<;>cases k:w.s.testBit (NN+i)<;>cases ho:o.testBit i<;>simp_all
lemma hitHF_mkHF' (f e:ℕ):c5 (f5 f) (f5 e)=bb f e:=by
 have ex:(f&&&HX)&&&(e&&&HX)=(f&&&HX)&&&e:=by rw[<-E7,Nat.and_right_comm f HX e,E7,J0,Nat.and_right_comm]
 have ey:(f&&&HY)&&&(e&&&HY)=(f&&&e)&&&HY:=by rw[<-E7,Nat.and_right_comm f HY e,E7,J0]
 unfold c5 f5 bb;simp only[nl];rw[ex,ey]
lemma m0 (a b:HF):c5 a b=c5 b a:=by unfold c5;simp only[bR,nl];rw[E4 a.x b.x,E4 a.y b.y]
lemma bd (f:HF):b8 f []=false:=by cases f;rfl
lemma af (f e:HF)(m:Y HF):b8 f (e :: m)=@Bool.rec (λ_=>J) (b8 f m) true (c5 f e):=by
 cases f;cases e;unfold b8 c5;dsimp only
 cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>rfl
lemma ii (f:HF):l9 f []=[]:=by cases f;rfl
lemma fh (f e:HF)(m:Y HF):l9 f (e :: m)=@Bool.rec (λ_=>Y HF) (l9 f m) (e :: l9 f m) (c5 f e):=by
 cases f;cases e;unfold l9 c5;dsimp only
 cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>rfl
lemma hitsHF_false' {f:HF}{m:Y HF}(h:∀ e∈m,c5 f e=false):b8 f m=false:=by
 induction m with
 | nil=>exact bd f
 | cons e m ih=>rw[af,bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
lemma x6 {f:HF}{m:Y HF}(h:b8 f m=true):∃ e∈m,c5 f e=true:=by
 induction m with
 | nil=>rw[bd] at h;simp at h
 | cons e m ih =>
  rw[af] at h
  cases h1:c5 f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
lemma ae {d:J}{l o:ℕ}{v:Y W}(f:∀ w∈v,SpOk l w) : g5 d o v=(v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0))).map (λ w=>f5 (ad d l o w)):=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  have hw:=f w (by simp);have e:=ih (λ u hu=>f u (by simp[hu]))
  change @Bool.rec (λ_=>Y HF) (f5 (Nat.add (Nat.land w.sp0 o) AA) :: g5 d o v)
   (@Bool.rec (λ_=>Y HF) (g5 d o v)
    (@Bool.rec (λ_=>Y HF) (f5 (Nat.add (Nat.land w.spN o) AA) :: g5 d o v) (g5 d o v) (Nat.beq (Nat.land w.spN o) 0)) d)
   (Nat.beq (Nat.land w.sp0 o) 0)=_
  rw[e]
  cases h0:Nat.beq (Nat.land w.sp0 o) 0 with
  | false =>simp only[C5,h0,J3,Bool.true_or,A8,B6];congr 2;unfold ad;dsimp only;rw[<-hw.es0,h0];cases d<;>rfl
  | true =>
   cases d with
   | false=>simp only[C5,h0,H8,Bool.false_and,Bool.or_self,A9];rfl
   | true =>
    cases h1:Nat.beq (Nat.land w.spN o) 0 with
    | true=>simp only[C5,h0,h1,H8,Bool.and_false,Bool.or_self,A9];rfl
    | false =>simp only[C5,h0,h1,H8,J3,H4,Bool.false_or,A8,B6];congr 2;exact ks hw h0
lemma em {d:J}{l o:ℕ}{v:Y W}{m:Y HF}(n:∀ w∈v,SpOk l w)(h:v.Pairwise (λ a b=>bb (fi d l o b) (fi d l o a)=false))(k:∀ f∈m,∀ w∈v,c5 f (f5 (fi d l o w))=false) : w3 d o v m=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[C4] at h;have hw:=n w (by simp);have e:∀ u∈v,SpOk l u:=λ u hu=>n u (by simp[hu])
  change @Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J) (w3 d o v (f5 (Nat.add (Nat.land (lm d w) o) AA) :: m)) true (b8 (f5 (Nat.add (Nat.land (lm d w) o) AA)) m))
   (w3 d o v m) (Nat.beq (Nat.land (lm d w) o) 0)=false
  cases hu:Nat.beq (Nat.land (lm d w) o) 0 with
  | true=>exact ih e h.2 (λ f hf u hu'=>k f hf u (by simp[hu']))
  | false =>
   have ef:Nat.add (Nat.land (lm d w) o) AA=fi d l o w:=by rw[cd hw];rfl
   rw[ef,hitsHF_false' (λ f hf=>by rw[m0];exact k f hf w (by simp))]
   exact ih e h.2 (λ f hf u hu'=>by
    simp only[B3] at hf
    rcases hf with rfl|hf
    · rw[m0,hitHF_mkHF'];exact h.1 u hu'
    · exact k f hf u (by simp[hu']))
lemma dw {d:Y HF}(h:u9 d=false):d≠[]:=by cases d<;>simp[u9] at h⊢
lemma p8 {d:Y HF}(h:f8 d=false):2≤ d.length:=by rcases d with _|⟨_,_|_⟩<;>simp[f8,u9] at h⊢
lemma dn (x y:Y HF):ji x y=x++y:=by induction x with|nil=>rfl|cons a r ih=>change a :: ji r y=a :: (r++y);rw[ih]
def ay (F0:W->HF)(col:ℕ->ℕ)(c:Cm)(A B:List W):Prop := c.a=A.map F0∧c.b=B.map F0 ∧ (∃ κ:ℕ,κ≤ 1∧(∀ u∈A,col u.s=κ)∧(∀ u∈B,col u.s=1 - κ)) ∧ (B=[]->A.length=1) ∧ (B≠[]->(∀ u∈A,∃ v∈B,c5 (F0 u) (F0 v)=true)∧(∀ v∈B,∃ u∈A,c5 (F0 u) (F0 v)=true))
def ax (F0:W->HF)(r:List W)(col:ℕ->ℕ)(cs:List Cm):Prop := ∃ ws:List (List W × List W), List.Forall₂ (λ c p=>ay F0 col c p.1 p.2) cs ws ∧ (ws.flatMap (λ p=>p.1++p.2)).Nodup ∧ (∀ w∈ws.flatMap (λ p=>p.1++p.2),w∈r)
lemma fv {F0:W->HF}{r:Y W}{col:ℕ->ℕ}{w:W}(c0:col w.s≤ 1)(a3:∀ w'∈r,c5 (F0 w) (F0 w')=true->col w.s≠col w'.s) : ∀ (cs:Y Cm) (S O:Y HF) (Q:Y Cm) (A0 B0:Y W) (wsC wsQ:Y (Y W × Y W)), List.Forall₂ (λ c p=>ay F0 col c p.1 p.2) cs wsC -> List.Forall₂ (λ c p=>ay F0 col c p.1 p.2) Q wsQ -> S=A0.map F0->O=B0.map F0 -> (∀ u∈A0,col u.s=col w.s)->(∀ u∈B0,col u.s=1 - col w.s) -> w∈A0->(B0=[]->A0=[w]) -> (B0≠[]->(∀ u∈A0,∃ v∈B0,c5 (F0 u) (F0 v)=true)∧(∀ v∈B0,∃ u∈A0,c5 (F0 u) (F0 v)=true)) -> (A0++B0++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup -> (∀ u∈A0++B0,u∈w :: r) -> (∀ u∈wsC.flatMap (λ p=>p.1++p.2),u∈r) -> (∀ u∈wsQ.flatMap (λ p=>p.1++p.2),u∈r) -> ∃ cs',ax F0 (w :: r) col cs'∧∀ k,v5 k (F0 w) cs S O Q=k cs':=by
 classical
 intro cs;induction cs with
 | nil =>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW
  refine⟨⟨S,O⟩ :: Q,⟨(A0,B0) :: wsQ,List.Forall₂.cons ⟨hS,hO,⟨col w.s,c0,hAc,hBc⟩,λ h=>by rw[hB0eq h];rfl,hAB⟩ hqW,?_,?_⟩,λ k=>rfl⟩
  · simpa[C9,H0] using hnd
  · intro u hu;simp only[C9,C6] at hu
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
   obtain⟨q4,q5,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩:=hc0;have h4:∀ u∈Ca,u∈r:=λ u hu=>hCr u (by simp[C9,hu]);have t:∀ u∈Cb,u∈r:=λ u hu=>hCr u (by simp[C9,hu])
   have q3:b8 (F0 w) c.a=true->∃ (k1:ℕ),∃ u0∈Ca,c5 (F0 w) (F0 u0)=true:=by intro h;rw[q4] at h;obtain⟨e,he,q0⟩:=x6 h;obtain⟨u0,f,rfl⟩:=D1.1 he;exact⟨col u0.s,u0,f,q0⟩
   have h3:b8 (F0 w) c.b=true->∃ (k2:ℕ),∃ u0∈Cb,c5 (F0 w) (F0 u0)=true:=by intro h;rw[q5] at h;obtain⟨e,he,q0⟩:=x6 h;obtain⟨u0,f,rfl⟩:=D1.1 he;exact⟨col u0.s,u0,f,q0⟩
   have h0:∀ k,v5 k (F0 w) (c :: cs) S O Q =
     @Bool.rec (λ_=>Nat)
      (@Bool.rec (λ_=>Nat) (v5 k (F0 w) cs S O (c :: Q)) (v5 k (F0 w) cs (ji c.a S) (ji c.b O) Q) (b8 (F0 w) c.b))
      (@Bool.rec (λ_=>Nat) (v5 k (F0 w) cs (ji c.b S) (ji c.a O) Q) 0 (b8 (F0 w) c.b)) (b8 (F0 w) c.a):=λ_=>rfl
   set d:=wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2);have q1:(A0++B0++Ca++Cb++d).Nodup:=by simpa[d,C9,H0] using hnd
   cases h1:b8 (F0 w) c.a with
   | true =>
    obtain⟨k1,u0,f,n⟩:=q3 h1;have hκne:col w.s≠κ:=by have:=a3 u0 (h4 u0 f) n;rwa[hκa u0 f] at this
    cases h2:b8 (F0 w) c.b with
    | true =>obtain⟨k2,u1,b1,b2⟩:=h3 h2;have:=a3 u1 (t u1 b1) b2;rw[hκb u1 b1] at this;omega
    | false =>
     have q6:(A0++B0++Ca++Cb++d).Perm ((Cb++A0)++(Ca++B0)++d):=by
      have p1:(A0++B0++Ca++Cb).Perm ((Cb++A0)++(Ca++B0)):=by rw[K4];intro x;simp[List.count_append];omega
      exact p1.append_right d
     have z:((Cb++A0)++(Ca++B0)++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q6.nodup_iff.1 q1;simpa[d,H0] using this
     obtain⟨cs',q2,h9⟩:=ih (ji c.b S) (ji c.a O) Q (Cb++A0) (Ca++B0) wsC wsQ hcsW hqW
      (by rw[dn,q5,hS,H9]) (by rw[dn,q4,hO,H9])
      (λ u hu=>by simp only[C6] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only[C6] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hBc u hu)
      (by simp[hwA])
      (λ hnil=>absurd (F8 B0 f) (by rw[hnil];simp))
      (λ_=>⟨λ u hu=>by
        simp only[C6] at hu
        rcases hu with hu|hu
        · obtain⟨v,hv,h6⟩:=(hCab (J5 hu)).2 u hu;exact⟨v,by simp[hv],by rwa[m0]⟩
        · by_cases h7:B0=[]
          · have a2:u=w:=by rw[hB0eq h7] at hu;simpa using hu
            exact⟨u0,by simp[f],a2 ▸ n⟩
          · obtain⟨v,hv,h6⟩:=(hAB h7).1 u hu;exact⟨v,by simp[hv],h6⟩,
       λ v hv=>by
        simp only[C6] at hv
        rcases hv with hv|hv
        · by_cases a4:Cb=[]
          · have a1:=hCb0 a4
            rcases Ca with _|⟨x,_|_⟩
            · simp at a1
            · have b3:v=x:=by simpa using hv
              have b0:u0=x:=by simpa using f
              exact⟨w,by simp[hwA],by rw[b3,<-b0];exact n⟩
            · simp at a1
          · obtain⟨u,hu,h5⟩:=(hCab a4).1 v hv;exact⟨u,by simp[hu],by rwa[m0]⟩
        · obtain⟨u,hu,h5⟩:=(hAB (J5 hv)).2 v hv
          exact⟨u,by simp[hu],h5⟩⟩)
      z
      (λ u hu=>by simp only[C6] at hu;rcases hu with (h|h)|(h|h);exact D7 _ (t u h);exact hABr u (by simp[h]);exact D7 _ (h4 u h);exact hABr u (by simp[h]))
      (λ u hu=>hCr u (by simp[C9,hu])) hQr
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
   | false =>
    cases h2:b8 (F0 w) c.b with
    | true =>
     obtain⟨k2,u0,f,n⟩:=h3 h2;have h8:Cb≠[]:=J5 f;have hκeq:col w.s=κ:=by have:=a3 u0 (t u0 f) n;rw[hκb u0 f] at this;omega
     have q7:(A0++B0++Ca++Cb++d).Perm ((Ca++A0)++(Cb++B0)++d):=by
      have p2:(A0++B0++Ca++Cb).Perm ((Ca++A0)++(Cb++B0)):=by rw[K4];intro x;simp[List.count_append];omega
      exact p2.append_right d
     have z:((Ca++A0)++(Cb++B0)++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q7.nodup_iff.1 q1;simpa[d,H0] using this
     obtain⟨cs',q2,h9⟩:=ih (ji c.a S) (ji c.b O) Q (Ca++A0) (Cb++B0) wsC wsQ hcsW hqW
      (by rw[dn,q4,hS,H9]) (by rw[dn,q5,hO,H9])
      (λ u hu=>by simp only[C6] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only[C6] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hBc u hu)
      (by simp[hwA])
      (λ hnil=>absurd (F8 B0 f) (by rw[hnil];simp))
      (λ_=>⟨λ u hu=>by
        simp only[C6] at hu
        rcases hu with hu|hu
        · obtain⟨v,hv,h6⟩:=(hCab h8).1 u hu;exact⟨v,by simp[hv],h6⟩
        · by_cases h7:B0=[]
          · have a2:u=w:=by rw[hB0eq h7] at hu;simpa using hu
            exact⟨u0,by simp[f],a2 ▸ n⟩
          · obtain⟨v,hv,h6⟩:=(hAB h7).1 u hu;exact⟨v,by simp[hv],h6⟩,
       λ v hv=>by
        simp only[C6] at hv
        rcases hv with hv|hv
        · obtain⟨u,hu,h5⟩:=(hCab h8).2 v hv;exact⟨u,by simp[hu],h5⟩
        · obtain⟨u,hu,h5⟩:=(hAB (J5 hv)).2 v hv;exact⟨u,by simp[hu],h5⟩⟩)
      z
      (λ u hu=>by simp only[C6] at hu;rcases hu with (h|h)|(h|h);exact D7 _ (h4 u h);exact hABr u (by simp[h]);exact D7 _ (t u h);exact hABr u (by simp[h]))
      (λ u hu=>hCr u (by simp[C9,hu])) hQr
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
    | false =>
     have q8:(A0++B0++Ca++Cb++d).Perm (A0++B0++wsC.flatMap (λ p=>p.1++p.2)++(Ca++Cb)++wsQ.flatMap (λ p=>p.1++p.2)):=by rw[K4];intro x;simp[d,List.count_append];omega
     have z:(A0++B0++wsC.flatMap (λ p=>p.1++p.2)++((Ca,Cb) :: wsQ).flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q8.nodup_iff.1 q1;simpa[C9,H0] using this
     obtain⟨cs',q2,h9⟩:=ih S O (c :: Q) A0 B0 wsC ((Ca,Cb) :: wsQ) hcsW
      (List.Forall₂.cons ⟨q4,q5,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩ hqW)
      hS hO hAc hBc hwA hB0eq hAB z hABr
      (λ u hu=>hCr u (by simp[C9,hu]))
      (λ u hu=>by simp only[C9,C6] at hu;rcases hu with (h|h)|h;exact h4 u h;exact t u h;exact hQr u h)
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
lemma gy {F0:W->HF}{col:ℕ->ℕ}:∀ (v r:Y W) (cs:Y Cm), (∀ w∈v,col w.s≤ 1)->ax F0 r col cs -> (v++r).Nodup -> (∀ w∈v,∀ w'∈r,c5 (F0 w) (F0 w')=true->col w.s≠col w'.s) -> v.Pairwise (λ a b=>c5 (F0 b) (F0 a)=true->col b.s≠col a.s) -> ∃ cs',ax F0 (v++r) col cs'∧cp (v.map F0) cs=(bif g3 cs' false then 1 else 2):=by
 intro v;induction v with
 | nil=>intro r cs _ hok _ _ _;exact⟨cs,hok,by simp only[List.map_nil,cp];cases g3 cs false<;>rfl⟩
 | cons w v ih =>
  intro r cs h1 hok hnd h3 h4;rw[C4] at h4;obtain⟨ws,q2,h0,k⟩:=hok
  have e:w∉v∧w∉r∧(v++r).Nodup:=by have n:=B8.1 hnd;exact⟨λ hv=>n.1 (F8 r hv),λ hr=>n.1 (G9 v hr),n.2⟩
  have d:w∉ws.flatMap (λ p:Y W × Y W=>p.1++p.2):=λ h=>e.2.1 (k w h)
  have z:([w]++[]++ws.flatMap (λ p:Y W × Y W=>p.1++p.2)++([]:Y (Y W × Y W)).flatMap (λ p:Y W × Y W=>p.1++p.2)).Nodup:=by simpa using B8.2 ⟨d,h0⟩
  obtain⟨q0,h8,h5⟩:=fv (F0:=F0) (r:=r) (col:=col) (w:=w) (h1 w (by simp)) (h3 w (by simp))
   cs [F0 w] [] [] [w] [] ws [] q2 List.Forall₂.nil rfl rfl
   (by simp) (by simp) (by simp) (λ_=>rfl) (by simp) z (by simp) k (by simp)
  have h7:(v++(w :: r)).Nodup:=(List.perm_middle (l₁:=v) (l₂:=r) (a:=w)).symm.nodup_iff.1 hnd
  obtain⟨q1,h9,h6⟩:=ih (w :: r) q0 (λ x hx=>h1 x (by simp[hx])) h8 h7
   (λ x hx w' hw'=>by
    simp only[B3] at hw';rcases hw' with rfl|hw'
    · exact h4.1 x hx
    · exact h3 x (by simp[hx]) w' hw') h4.2
  obtain⟨q3,h2,f,t⟩:=h9
  refine⟨q1,⟨q3,h2,f,λ u hu=>by
   have:=t u hu;simp only[C6,B3] at this⊢
   rcases this with h|rfl|h;exact A5 (A6 h);exact A5 (A5 rfl);exact A6 h⟩,?_⟩
  change v5 (cp (v.map F0)) (F0 w) cs [F0 w] [] []=_;rw[h5,h6]
lemma m5 {F0:W->HF}{col:ℕ->ℕ}{c:Cm}{A B:Y W}(k:ay F0 col c A B)(v:B≠[])(t:W)(d:t∉A++B) : ∃ p q:W,p∈A++B∧q∈A++B∧p≠q∧p≠t∧q≠t∧c5 (F0 p) (F0 q)=true:=by
 obtain⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=k;obtain⟨y,hy⟩:=List.exists_mem_of_ne_nil B v;obtain⟨x,hx,n⟩:=(hAB v).2 y hy;have f:x≠y:=λ e=>by have h1:=hκa x hx;have h2:=hκb y hy;rw[e] at h1;omega
 exact⟨x,y,by simp[hx],by simp[hy],f,λ e=>d (by simp[e ▸ hx]),λ e=>d (by simp[e ▸ hy]),n⟩
lemma aj {F0:W->HF}{col:ℕ->ℕ}{c:Cm}{A B:Y W}(h4:ay F0 col c A B)(v:(A++B).Nodup)(h0:2≤ A.length)(f:2≤ B.length)(n:W) : ∃ p q:W,p∈A++B∧q∈A++B∧p≠q∧p≠n∧q≠n∧c5 (F0 p) (F0 q)=true:=by
 obtain⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=h4;have k:B≠[]:=by intro e;rw[e] at f;simp at f
 have h1:A.Nodup:=(J8.1 v).1;have h2:B.Nodup:=(J8.1 v).2.1;have d:∀ x∈A,x∉B:=λ x hx hB=>(J8.1 v).2.2 x hx x hB rfl
 by_cases h3:n∈A
 · rcases A with _|⟨x1,_|⟨x2,At⟩⟩
   · simp at h0
   · simp at h0
   · have t:x1≠x2:=λ e=>(B8.1 h1).1 (by simp[e])
     obtain⟨x,hx,h5⟩:∃ x∈x1 :: x2 :: At,x≠n:=by by_cases h:x1=n;exact⟨x2,by simp,λ e=>t (h.trans e.symm)⟩;exact⟨x1,by simp,h⟩
     obtain⟨y,hy,z⟩:=(hAB k).1 x hx;exact⟨x,y,F8 _ hx,G9 _ hy,λ e=>d x hx (e ▸ hy),h5,λ e=>d n h3 (e ▸ hy),z⟩
 · rcases B with _|⟨y1,_|⟨y2,Bt⟩⟩
   · simp at f
   · simp at f
   · have t:y1≠y2:=λ e=>(B8.1 h2).1 (by simp[e])
     obtain⟨y,hy,h6⟩:∃ y∈y1 :: y2 :: Bt,y≠n:=by by_cases h:y1=n;exact⟨y2,by simp,λ e=>t (h.trans e.symm)⟩;exact⟨y1,by simp,h⟩
     obtain⟨x,hx,z⟩:=(hAB k).2 y hy;exact⟨x,y,F8 _ hx,G9 _ hy,λ e=>d x hx (e ▸ hy),λ e=>h3 (e ▸ hx),h6,z⟩
lemma ai {F0:W->HF}{r:Y W}{col:ℕ->ℕ} : ∀ (cs:Y Cm) (ws:Y (Y W × Y W)) (s:J) (wa:W), List.Forall₂ (λ c p=>ay F0 col c p.1 p.2) cs ws -> (ws.flatMap (λ p=>p.1++p.2)).Nodup -> (∀ w∈ws.flatMap (λ p=>p.1++p.2),w∈r) -> (s=true->∃ c0 A0 B0,ay F0 col c0 A0 B0∧B0≠[]∧(∀ u∈A0++B0,u∈r)∧(∀ u∈A0++B0,u∉ws.flatMap (λ p=>p.1++p.2))) -> g3 cs s=false -> ∃ p q:W,p∈r∧q∈r∧p≠q∧p≠wa∧q≠wa∧c5 (F0 p) (F0 q)=true:=by
 intro cs;induction cs with
 | nil=>intro _ s _ _ _ _ _ h;simp[g3] at h
 | cons c cs ih =>
  intro ws s wa hcw hnd hr hs hst
  cases hcw with
  | cons hc0 hcsW =>
   rename_i p ws
   rcases p with ⟨A,B⟩
   rw[C9] at hnd;have d:=J8.1 hnd;have f:∀ u∈A++B,u∈r:=λ u hu=>hr u (by rw[C9];exact F8 _ hu);have h5:∀ u∈ws.flatMap (λ p=>p.1++p.2),u∈r:=λ u hu=>hr u (by rw[C9];exact G9 _ hu)
   have k:∀ u∈A++B,u∉ws.flatMap (λ p=>p.1++p.2) :=λ u hu hmem=>d.2.2 u hu u hmem rfl
   change(@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (g3 cs true) (f8 c.b)) (g3 cs true) (f8 c.a))
     false s)
    (g3 cs s) (u9 c.b):J)=false at hst
   cases t:u9 c.b with
   | true =>
    rw[t] at hst
    exact ih ws s wa hcsW d.2.1 h5 (λ hs1=>by
     obtain⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs hs1
     exact⟨c0,A0,B0,h1,h2,h3,λ u hu hmem=>h4 u hu (by rw[C9];exact G9 _ hmem)⟩) hst
   | false =>
    have n:B≠[]:=by intro e;have:=dw t;rw[hc0.2.1,e] at this;exact this rfl
    rw[t] at hst
    cases s with
    | true =>
     obtain⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs rfl
     by_cases h6:wa∈A0++B0
     · have h9:wa∉A++B:=λ h=>h4 wa h6 (by rw[C9];exact F8 _ h);obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=m5 hc0 n wa h9;exact⟨p,q,f p hp,f q hq,v,z,h0,hh⟩
     · obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=m5 h1 h2 wa h6;exact⟨p,q,h3 p hp,h3 q hq,v,z,h0,hh⟩
    | false =>
     dsimp only at hst
     cases h7:f8 c.a with
     | true =>rw[h7] at hst;exact ih ws true wa hcsW d.2.1 h5 (λ_=>⟨c,A,B,hc0,n,f,k⟩) hst
     | false =>
      rw[h7] at hst;dsimp only at hst
      cases h8:f8 c.b with
      | true =>rw[h8] at hst;exact ih ws true wa hcsW d.2.1 h5 (λ_=>⟨c,A,B,hc0,n,f,k⟩) hst
      | false =>
       have q0:2≤ A.length:=by have:=p8 h7;rw[hc0.1,G0] at this;exact this
       have q1:2≤ B.length:=by have:=p8 h8;rw[hc0.2.1,G0] at this;exact this
       obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=aj hc0 d.1 q0 q1 wa;exact⟨p,q,f p hp,f q hq,v,z,h0,hh⟩
lemma y7 (u d:ℕ):sx u d=Nat.beq (Nat.xor (Nat.land u d) u) 0:=by
 unfold sx;rw[bR]
 cases hu:Nat.beq u 0 with
 | true=>have e:=A2 hu;subst e;simp[nl,nx]
 | false =>
  simp only[A9]
  cases h:Nat.beq (Nat.land u d) u with
  | true =>have e:u&&&d=u:=A2 h;symm;change Nat.beq ((u&&&d)^^^u) 0=true;rw[e,Nat.xor_self];rfl
  | false =>
   symm;apply B5.2;intro h0;have e0:(u&&&d)^^^u=0:=A2 h0
   have f:u&&&d=u:=by
    apply A7;intro i;have:=congrArg (λ n=>n.testBit i) e0;simp only[B7,F4] at this
    cases h1:(u&&&d).testBit i<;>cases h2:u.testBit i<;>simp_all
   rw[show Nat.land u d=u from f,E9] at h;simp at h
lemma y8 (u d:ℕ):sy u d=Nat.beq (Nat.land u d) 0:=by
 unfold sy;rw[bR]
 cases hu:Nat.beq u 0 with
 | true=>have e:=A2 hu;subst e;simp[nl]
 | false=>rfl
def cl (d:Bool)(tw2:ℕ)(a c:W):Bool := bif d then (Nat.beq (Nat.land (Nat.land a.sp0 tw2) c.spN) 0&&Nat.beq (Nat.land (Nat.land a.spN tw2) c.sp0) 0) else true
def v6 (useO:Bool)(thr:ℕ)(d:Bool)(f:ℕ->ℕ->List W->Bool)(m g e n z:ℕ)(v:List W):X->X->Bool := bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then gd d (bif useO then ky thr f m g e (Nat.pred n) z v else mid f m g e (Nat.pred n) z v) else gd d (f1 (bif useO then ky thr f m g e (Nat.pred n) z v else mid f m g e (Nat.pred n) z v))) else (bif useO then dz thr d f m g (Nat.pred n) z v else kf d f m g (Nat.pred n) z v)
lemma ya (f:ℕ->ℕ->Y W->J)(d:J)(l m g e n o h z:ℕ)(v:Y W)(k:∀ w∈v,SpOk l w)(go:(X->X->J)->Y X->J) : s0 f d m g e n o h z v go=go (v6 false 0 d f m g e n z v) (v.map (w5 d l o h)):=by
 rw[<-cz k];unfold s0 v6
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma sv (h:ℕ)(f:ℕ->ℕ->Y W->J)(d:J)(l m g e n o k z:ℕ)(v:Y W)(t:∀ w∈v,SpOk l w)(go:(X->X->J)->Y X->J) : db h f d m g e n o k z v go=go (v6 true h d f m g e n z v) (v.map (w5 d l o k)):=by
 rw[<-cz t];unfold db v6
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
def t7 (d d':Bool)(l o:ℕ)(a c:W):ℕ:=bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN) else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma kv {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : Nat.land (Nat.land (sp d l a.s) o) c.p=Nat.land (Nat.land (sp d l a.s) o) c.s:=by rw[e.ep];apply A7;intro i;simp only[nl,b4,A3];cases l.testBit i<;>simp
lemma kw {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : Nat.land (Nat.land (sp d l a.s) o) c.q=Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):=by rw[e.eq];apply A7;intro i;simp only[nl,lw,b4,A3];cases l.testBit i<;>simp
lemma dd {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : sx (Nat.land (sp d l a.s) o) c.p=sx (Nat.land (sp d l a.s) o) c.s:=by unfold sx;rw[kv e]
lemma de {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : sy (Nat.land (sp d l a.s) o) c.q=sy (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):=by unfold sy;rw[kw e]
lemma dy (d:J)(e:ℕ)(a c:W) : (@Bool.rec (λ_=>J) true (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land (Nat.land a.spN e) c.sp0) 0) (Nat.beq (Nat.land (Nat.land a.sp0 e) c.spN) 0)) d:J)=cl d e a c:=by cases d<;>simp only[cl,bR]<;>cases Nat.beq (Nat.land (Nat.land a.sp0 e) c.spN) 0<;>rfl
lemma bv {h:W->W->J->J->J->ℕ->ℕ->ℕ->ℕ->ℕ->J}{d:J}{l o e:ℕ}{a c:W}(ha:SpOk l a)(hc:SpOk l c)(k:gd d h (w5 d l o e a) (w5 d l o e c)=false)(f:J) : h a c (Nat.beq (t7 d f l o a c) 0) (Nat.beq (t7 d f l o c a) 0) (cl d e a c) (a0 f a c).s (a0 f a c).p (a0 f a c).q (a0 f a c).a (a0 f a c).b=false:=by
 unfold gd at k;dsimp only[w5] at k;have v:=dy d e a c;rw[v] at k
 have n:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.p) (Nat.land (sp d l a.s) o)) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (t7 d false l o a c) 0:=by change sx (Nat.land (sp d l a.s) o) c.p=_;rw[dd hc,y7];rfl
 have t:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.p) (Nat.land (sp d l c.s) o)) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (t7 d false l o c a) 0:=by change sx (Nat.land (sp d l c.s) o) a.p=_;rw[dd ha,y7];rfl
 have z:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.q) 0) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (t7 d true l o a c) 0:=by change sy (Nat.land (sp d l a.s) o) c.q=_;rw[de hc,y8];rfl
 have h0:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.q) 0) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (t7 d true l o c a) 0:=by change sy (Nat.land (sp d l c.s) o) a.q=_;rw[de ha,y8];rfl
 rw[n,t,z,h0,bR,Bool.cond_eq_ite] at k
 split_ifs at k with h1
 · cases f
   · rw[Bool.not_eq_true] at h1;exact h1
   · exact k
lemma y5 {f:ℕ->ℕ->Y W->J}{m g e n z:ℕ}{v r0:Y W}{a c:W}{t k h4:J}{d:J}(h:mid f m g e n z v a c t k h4 (a0 d a c).s (a0 d a c).p (a0 d a c).q (a0 d a c).a (a0 d a c).b=false)(h9:(a0 d a c).s≠0)(q0:(a0 d a c).s≠m)(h8:Nat.beq (Nat.land (z+(a.c&&&c.c) - (a0 d a c).c - (bif t then 0 else a.c) - (bif k then 0 else c.c)) g) g=true)(h3:∀ h',w4 (a0 d a c) v h'=h' r0) : ku f g e n (z+(a.c&&&c.c) - (a0 d a c).c) a.c c.c a.s c.s t k h4 r0=false:=by
 have h5:Nat.beq (a0 d a c).s 0=false:=B5.2 λ h0=>h9 (A2 h0);have h6:Nat.beq (a0 d a c).s m=false:=B5.2 λ h1=>q0 (A2 h1)
 have h7:(⟨(a0 d a c).s,(a0 d a c).a,(a0 d a c).b,(a0 d a c).c,0,(a0 d a c).p,(a0 d a c).q,Nat.xor (a0 d a c).p (Nat.land (a0 d a c).p (a0 d a c).q),Nat.xor (a0 d a c).q (Nat.land (a0 d a c).p (a0 d a c).q),Nat.xor (a0 d a c).p (a0 d a c).q⟩:W)=a0 d a c:=by cases d<;>rfl
 have q1:Nat.lor (a0 d a c).a (a0 d a c).b=(a0 d a c).c:=by cases d<;>rfl
 have q2:(@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (a0 d a c).c) a.c) c.c) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (a0 d a c).c) a.c) k) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (a0 d a c).c) c.c) (Nat.sub (Nat.add z (Nat.land a.c c.c)) (a0 d a c).c) k) t) =
   z+(a.c&&&c.c) - (a0 d a c).c - (bif t then 0 else a.c) - (bif k then 0 else c.c):=by
  cases t<;>cases k<;>simp
 unfold mid at h;simp only[q1,q2,bR] at h;have h2:Nat.beq (Nat.land (z+(a.c&&&c.c) - (a0 d a c).c - (bif t then 0 else a.c) - (bif k then 0 else c.c)) g) g=true:=h8;rw[h2] at h;simp only[A8,h5,h6,A9] at h;rw[h7,h3] at h;exact h
lemma bl {k:ℕ}{f:ℕ->ℕ->Y W->J}{m g e n z:ℕ}{v r0:Y W}{a c:W}{da dc h1:J}{d:J}(h:ky k f m g e n z v a c da dc h1 (a0 d a c).s (a0 d a c).p (a0 d a c).q (a0 d a c).a (a0 d a c).b=false)(h6:k< (a0 d a c).s)(h4:(a0 d a c).s≠0)(h5:(a0 d a c).s≠m)(h3:Nat.beq (Nat.land (z+(a.c&&&c.c) - (a0 d a c).c - (bif da then 0 else a.c) - (bif dc then 0 else c.c)) g) g=true)(t:∀ h',w4 (a0 d a c) v h'=h' r0) : ku f g e n (z+(a.c&&&c.c) - (a0 d a c).c) a.c c.c a.s c.s da dc h1 r0=false:=by
 have h2:Nat.ble (a0 d a c).s k=false:=B5.2 λ h0=>by have:=D5 h0;omega
 unfold ky at h;rw[bR,h2,A9] at h;exact y5 h h4 h5 h3 t
lemma gf {d:J}{f:ℕ->ℕ->Y W->J}{l o h2 m g n' z:ℕ}{v r0:Y W}{a c:W}{e:J}(ha:SpOk l a)(hc:SpOk l c)(hv:(v.map W.s).Nodup)(ho:∀ w∈v,w.s≠(a0 e a c).s)(hp:kf d f m g n' z v (w5 d l o h2 a) (w5 d l o h2 c)=false)(h3:Nat.beq (t7 d e l o a c) 0=true)(h4:Nat.beq (t7 d e l o c a) 0=true)(h6:cl d h2 a c=true)(q3:(a0 e a c).s≠0)(q4:(a0 e a c).s≠m)(n:(a0 e a c).s≠a.s)(t:(a0 e a c).s≠c.s)(q2:Nat.beq (Nat.land (z+(a.c&&&c.c) - (a0 e a c).c) g) g=true)(h5:∀ h',w4 (a0 e a c) v h'=h' r0) : rm a.s c.s r0 (f n' (z+(a.c&&&c.c) - (a0 e a c).c))=false:=by
 have h7:Nat.beq (a0 e a c).s 0=false:=B5.2 λ h0=>q3 (A2 h0);have h8:Nat.beq (a0 e a c).s m=false:=B5.2 λ h1=>q4 (A2 h1)
 have h9:(⟨(a0 e a c).s,(a0 e a c).a,(a0 e a c).b,(a0 e a c).c,0,(a0 e a c).p,(a0 e a c).q,Nat.xor (a0 e a c).p (Nat.land (a0 e a c).p (a0 e a c).q),Nat.xor (a0 e a c).q (Nat.land (a0 e a c).p (a0 e a c).q),Nat.xor (a0 e a c).p (a0 e a c).q⟩:W)=a0 e a c:=by cases e<;>rfl
 have q5:Nat.lor (a0 e a c).a (a0 e a c).b=(a0 e a c).c:=by cases e<;>rfl
 unfold kf at hp;dsimp only[w5] at hp;rw[dy,h6] at hp;dsimp only at hp
 have q0:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.p) (Nat.land (sp d l a.s) o)) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (t7 d false l o a c) 0:=by change sx (Nat.land (sp d l a.s) o) c.p=_;rw[dd hc,y7];rfl
 have q1:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.p) (Nat.land (sp d l c.s) o)) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (t7 d false l o c a) 0:=by change sx (Nat.land (sp d l c.s) o) a.p=_;rw[dd ha,y7];rfl
 have q7:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.q) 0) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (t7 d true l o a c) 0:=by change sy (Nat.land (sp d l a.s) o) c.q=_;rw[de hc,y8];rfl
 have q8:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.q) 0) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (t7 d true l o c a) 0:=by change sy (Nat.land (sp d l c.s) o) a.q=_;rw[de ha,y8];rfl
 rw[q0,q1,q7,q8] at hp;have q6:∀ {x y:J},(@Bool.rec (λ_=>J) y true x:J)=false->x=false∧y=false:=λ{x _} h=>by cases x<;>simp_all
 obtain⟨hF,hT⟩:=q6 hp
 have k:(λ sn pn qn x y =>
   @Bool.rec (λ_=>J) false
    (@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J)
      (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) λ z0=>st sn λ sn=>st x λ x=>st y λ y =>
       (λ pq=>y4 ⟨sn,x,y,Nat.lor x y,0,pn,qn,Nat.xor pn pq,Nat.xor qn pq,Nat.xor pn qn⟩ a.s c.s v (f n' z0)) (Nat.land pn qn))
      false (Nat.beq sn m))
     false (Nat.beq sn 0))
    (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
   (a0 e a c).s (a0 e a c).p (a0 e a c).q (a0 e a c).a (a0 e a c).b=false:=by
  cases e
  · rw[h3,h4] at hF;exact hF
  · rw[h3,h4] at hT;exact hT
 dsimp only at k;simp only[t8,q5,bR] at k;have a1:Nat.sub (Nat.add z (Nat.land a.c c.c)) (a0 e a c).c=z+(a.c&&&c.c) - (a0 e a c).c:=rfl;rw[a1,q2,h7,h8] at k;simp only[A8,A9] at k;rw[h9,cx _ _ _ n t hv ho,h5] at k;exact k
lemma ed {n:ℕ}{d:J}{f:ℕ->ℕ->Y W->J}{l o h6 m g n' z:ℕ}{v r0:Y W}{a c:W}{e:J}(ha:SpOk l a)(hc:SpOk l c)(hv:(v.map W.s).Nodup)(ho:∀ w∈v,w.s≠(a0 e a c).s)(hp:dz n d f m g n' z v (w5 d l o h6 a) (w5 d l o h6 c)=false)(h7:Nat.beq (t7 d e l o a c) 0=true)(h8:Nat.beq (t7 d e l o c a) 0=true)(q0:cl d h6 a c=true)(b0:n< (a0 e a c).s)(q7:(a0 e a c).s≠m)(h3:(a0 e a c).s≠a.s)(h5:(a0 e a c).s≠c.s)(q6:Nat.beq (Nat.land (z+(a.c&&&c.c) - (a0 e a c).c) g) g=true)(h9:∀ h',w4 (a0 e a c) v h'=h' r0) : rm a.s c.s r0 (f n' (z+(a.c&&&c.c) - (a0 e a c).c))=false:=by
 have q2:Nat.ble (a0 e a c).s n=false:=B5.2 λ h0=>by have:=D5 h0;omega
 have q1:Nat.beq (a0 e a c).s m=false:=B5.2 λ h1=>q7 (A2 h1)
 have q3:(⟨(a0 e a c).s,(a0 e a c).a,(a0 e a c).b,(a0 e a c).c,0,(a0 e a c).p,(a0 e a c).q,Nat.xor (a0 e a c).p (Nat.land (a0 e a c).p (a0 e a c).q),Nat.xor (a0 e a c).q (Nat.land (a0 e a c).p (a0 e a c).q),Nat.xor (a0 e a c).p (a0 e a c).q⟩:W)=a0 e a c:=by cases e<;>rfl
 have q8:Nat.lor (a0 e a c).a (a0 e a c).b=(a0 e a c).c:=by cases e<;>rfl
 unfold dz at hp;dsimp only[w5] at hp;rw[dy,q0] at hp;dsimp only at hp
 have q4:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.p) (Nat.land (sp d l a.s) o)) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (t7 d false l o a c) 0:=by change sx (Nat.land (sp d l a.s) o) c.p=_;rw[dd hc,y7];rfl
 have q5:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.p) (Nat.land (sp d l c.s) o)) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (t7 d false l o c a) 0:=by change sx (Nat.land (sp d l c.s) o) a.p=_;rw[dd ha,y7];rfl
 have a2:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l a.s) o) c.q) 0) true (Nat.beq (Nat.land (sp d l a.s) o) 0):J)=Nat.beq (t7 d true l o a c) 0:=by change sy (Nat.land (sp d l a.s) o) c.q=_;rw[de hc,y8];rfl
 have a3:(@Bool.rec (λ_=>J) (Nat.beq (Nat.land (Nat.land (sp d l c.s) o) a.q) 0) true (Nat.beq (Nat.land (sp d l c.s) o) 0):J)=Nat.beq (t7 d true l o c a) 0:=by change sy (Nat.land (sp d l c.s) o) a.q=_;rw[de ha,y8];rfl
 rw[q4,q5,a2,a3] at hp;have a1:∀ {x y:J},(@Bool.rec (λ_=>J) y true x:J)=false->x=false∧y=false:=λ{x _} h=>by cases x<;>simp_all
 obtain⟨hF,hT⟩:=a1 hp
 have k:(λ sn pn qn x y =>
   @Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) false
     (@Bool.rec (λ_=>J)
      (st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) λ z0=>st sn λ sn=>st x λ x=>st y λ y =>
       (λ pq=>y4 ⟨sn,x,y,Nat.lor x y,0,pn,qn,Nat.xor pn pq,Nat.xor qn pq,Nat.xor pn qn⟩ a.s c.s v (f n' z0)) (Nat.land pn qn))
      false (Nat.beq sn m))
     (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
    false (Nat.ble sn n))
   (a0 e a c).s (a0 e a c).p (a0 e a c).q (a0 e a c).a (a0 e a c).b=false:=by
  cases e
  · have t:Nat.ble a.s n=false:=B5.2 λ h0=>by
     have h1:=D5 h0;have h2:(a0 false a c).s≤ a.s:=Nat.and_le_left;omega
    have h4:Nat.ble c.s n=false:=B5.2 λ h0=>by
     have h1:=D5 h0;have h2:(a0 false a c).s≤ c.s:=Nat.and_le_right;omega
    rw[t,h4,h7,h8] at hF;exact hF
  · rw[h7,h8] at hT;exact hT
 dsimp only at k;simp only[t8,q8,bR] at k;have a4:Nat.sub (Nat.add z (Nat.land a.c c.c)) (a0 e a c).c=z+(a.c&&&c.c) - (a0 e a c).c:=rfl;rw[a4,q2,q6,q1] at k;simp only[A8,A9] at k;rw[q3,cx _ _ _ h3 h5 hv ho,h9] at k;exact k
lemma k9 {h2:J}{q7:ℕ}{d:J}{l o h8 n e:ℕ}{f:ℕ->ℕ->Y W->J}{m g z:ℕ}{v r0:Y W}{a c:W}{k:J}(ha:SpOk l a)(hc:SpOk l c)(hv:(v.map W.s).Nodup)(ho:∀ w∈v,w.s≠(a0 k a c).s)(hf:v6 h2 q7 d f m g e n z v (w5 d l o h8 a) (w5 d l o h8 c)=false)(q5:h2=true->q7< (a0 k a c).s)(h7:(a0 k a c).s≠0)(h4:(a0 k a c).s≠m)(h5:(a0 k a c).s≠a.s)(h6:(a0 k a c).s≠c.s)(h3:Nat.beq (Nat.land (z+(a.c&&&c.c) - (a0 k a c).c - (bif Nat.beq (t7 d k l o a c) 0 then 0 else a.c) - (bif Nat.beq (t7 d k l o c a) 0 then 0 else c.c)) g) g=true)(t:∀ h',w4 (a0 k a c) v h'=h' r0)(h0:¬ n≤ e->Nat.beq (t7 d k l o a c) 0=true∧Nat.beq (t7 d k l o c a) 0=true∧cl d h8 a c=true)(h1:¬ n+1≤ e->Nat.beq (t7 d k l o a c) 0=true∨Nat.beq (t7 d k l o c a) 0=true) : (¬ n≤ e->rm a.s c.s r0 (f (Nat.pred n) (z+(a.c&&&c.c) - (a0 k a c).c))=false) ∧ (n≤ e->ku f g e (Nat.pred n) (z+(a.c&&&c.c) - (a0 k a c).c) a.c c.c a.s c.s (Nat.beq (t7 d k l o a c) 0) (Nat.beq (t7 d k l o c a) 0) (cl d h8 a c) r0=false):=by
 unfold v6 at hf
 cases b1:Nat.ble n e with
 | false =>
  have q1:¬ n≤ e:=λ h=>by rw[B9 h] at b1;simp at b1
  obtain⟨q3,q4,q2⟩:=h0 q1;rw[b1,A9] at hf
  have h9:Nat.beq (Nat.land (z+(a.c&&&c.c) - (a0 k a c).c) g) g=true:=by rw[q3,q4] at h3;simpa using h3
  refine⟨λ_=>?_,λ h=>absurd h q1⟩
  cases h2
  · exact gf ha hc hv ho hf q3 q4 q2 h7 h4 h5 h6 h9 t
  · exact ed ha hc hv ho hf q3 q4 q2 (q5 rfl) h4 h5 h6 h9 t
 | true =>
  have a1:n≤ e:=D5 b1;refine⟨λ hn=>absurd a1 hn,λ_=>?_⟩
  cases b2:Nat.ble (Nat.succ n) e with
  | false =>
   have q6:¬ n+1≤ e:=λ h=>by rw[B9 h] at b2;simp at b2
   rw[b1,b2,A8,A9] at hf;have hp:=bv ha hc hf k
   have q8:∀ (h:W->W->J->J->J->ℕ->ℕ->ℕ->ℕ->ℕ->J) oa oc ok2 s p q x y,
     (oa=true∨oc=true)->f1 h a c oa oc ok2 s p q x y=h a c oa oc ok2 s p q x y:=by
    intro h oa oc ok2 s p q x y hor;cases oa<;>cases oc<;>simp_all[f1]
   have q0:(bif h2 then ky q7 f m g e (Nat.pred n) z v else mid f m g e (Nat.pred n) z v) a c (Nat.beq (t7 d k l o a c) 0) (Nat.beq (t7 d k l o c a) 0) (cl d h8 a c) (a0 k a c).s (a0 k a c).p (a0 k a c).q (a0 k a c).a (a0 k a c).b=false:=by rw[q8 _ _ _ _ _ _ _ _ _ (h1 q6)] at hp;exact hp
   cases h2
   · exact y5 q0 h7 h4 h3 t
   · exact bl q0 (q5 rfl) h7 h4 h3 t
  | true =>
   rw[b1,b2,A8,A8] at hf;have hp:=bv ha hc hf k
   cases h2
   · exact y5 hp h7 h4 h3 t
   · exact bl hp (q5 rfl) h7 h4 h3 t
lemma p5 {f:ℕ->ℕ->Y W->J}{g e n z x y a c:ℕ}{t v k:J}{r0:Y W}(h:ku f g e n z x y a c t v k r0=false) : (t=true->v=true->k=true->rm a c r0 (f n z)=false) ∧ (v=true->n+1≤ e->Nat.beq (Nat.land (z - x) g) g=true->p6 c r0 (f (n+1) (z - x))=false) ∧ (t=true->n+1≤ e->b9 f g (n+1) (p6 a r0) (z - y)=false) ∧ (n+2≤ e->Nat.beq (Nat.land (z - x) g) g=true->b9 f g (n+2) (λ h=>h r0) (z - x - y)=false):=by
 simp only[ku,bR] at h;have b1:n+1≤ e->Nat.ble (Nat.succ n) e=true:=λ h=>B9 h;have b2:n+2≤ e->Nat.ble (Nat.succ (Nat.succ n)) e=true:=λ h=>B9 h;refine⟨?_,?_,?_,?_⟩
 · intro h1 h2 h3;subst h1 h2 h3;revert h;simp only[A8];cases rm a c r0 (f n z)<;>simp
 · intro h1 h2 hg;subst h1;rw[b1 h2] at h;have d:Nat.beq (Nat.land (Nat.sub z x) g) g=true:=hg;rw[d] at h;revert h;simp only[A8]
   cases p6 c r0 (f (Nat.succ n) (Nat.sub z x))<;>simp
 · intro h1 h2;subst h1;rw[b1 h2] at h
   cases d:Nat.beq (Nat.land (Nat.sub z x) g) g<;>rw[d] at h<;>revert h<;>simp only[A8,A9]
   · cases b9 f g (Nat.succ n) (p6 a r0) (Nat.sub z y)<;>simp
   · cases b9 f g (Nat.succ n) (p6 a r0) (Nat.sub z y)<;>simp
 · intro h2 hg;rw[b1 (by omega),b2 h2] at h;have d:Nat.beq (Nat.land (Nat.sub z x) g) g=true:=hg;rw[d] at h;revert h;simp only[A8]
   cases b9 f g (Nat.succ (Nat.succ n)) (λ h=>h r0) (Nat.sub (Nat.sub z x) y)<;>simp
lemma Live.rel {R':ℕ->ℕ}{m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S)(e:∀ d a b,Al R d a b->Al R' d a b):Live R' m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab hal _ ih=>exact .bi hab (e _ _ _ hal) ih
lemma Bi.rel {R':ℕ->ℕ}{a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(k:∀ d a b,Al R d a b->Al R' d a b):Bi R' d a b S S':=by obtain⟨e,U,e1,e2,f⟩:=h;exact⟨e,U,e1,e2,k _ _ _ f⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma ye {t k k' z:ℕ}{r:Y W}{S:I ℕ}(e:StOk P T l k t z r S)(v:Min R m T k' t S)(hk:k'≤ k)(hn:r.length+t=k+1):w3 (pos' t) (d5 (pos' t) l r) r []=false:=by
 cases f:w3 (pos' t) (d5 (pos' t) l r) r [] with
 | false=>rfl
 | true =>
   exfalso;have hs:=v.size;have h0:=e.rep.card;have h2:0< S.card:=v.1.pos;have d:S.card+t=k'+1:=by omega
   rw[em e.spok] at f;· simp at f
   · have h1:r.Pairwise (λ a b=>a.s≠b.s):=F1.1 e.rep.1;refine h1.imp_of_mem λ{a b} ha hb' hab=>?_;by_contra hhit;rw[E0] at hhit;obtain⟨⟨s,n,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=x4 hhit
     have hu:∀ w,∀ i,(Nat.land (sp (pos' t) l w) (d5 (pos' t) l r)).testBit i=true->AA.testBit i=true:=by intro w i hi;simp only[nl,A3,b4,B1] at hi;exact(X.lg i hi.1.1).2
     obtain⟨i2,b1,b2,b3⟩:=b6 k3 (hu b.s) n x1;obtain⟨i1,a1,a2,a3⟩:=b6 k3 (hu a.s) n x2;obtain⟨j2,d1,d2,d3⟩:=b6 k4 (hu b.s) hs2 y1;obtain⟨j1,c1,c2,c3⟩:=b6 k4 (hu a.s) hs2 y2;obtain⟨l1,u1⟩:=n5 e.rep ha a3;obtain⟨l2,u2⟩:=n5 e.rep hb' b3;obtain⟨l3,u3⟩:=n5 e.rep ha c3;obtain⟨l4,u4⟩:=n5 e.rep hb' d3
     have g1:∀ w∈S,w.testBit i1=w.testBit i2:=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').1 _ _ ⟨s,n,a1,a2,b1,b2⟩ l1 l2
     have g2:∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
     have ma:=e.rep.mem.2 ⟨a,ha,rfl⟩;have mb:=e.rep.mem.2 ⟨b,hb',rfl⟩
     rcases J4 t with rfl|htp
     · have h:pos' 0=false:=by simp[pos']
       rw[h] at u1 u2 u3 u4
       exact yw v.1 v.2 (by simpa using d) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
     · have h:pos' t=true:=by simp[pos',htp]
       rw[h] at u1 u2 u3 u4
       exact yx v.1 v.2 d (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
   · simp
lemma si {k t z:ℕ}{r:Y W}{S:I ℕ}{d:J}(v:StOk P T l k t z r S){a b:W}(ha:a∈r)(hb:b∈r)(h:bb (ad d l (d5 d l r) a) (ad d l (d5 d l r) b)=true):Ht NN m T d S a.s b.s:=by
 obtain⟨ua,pa,h2,f⟩:=cr v.rep ha;obtain⟨ub,pb,h3,n⟩:=cr v.rep hb;rw[h2,h3] at h;obtain⟨⟨s,e,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=x4 h;have h0:∀ i,ua.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (f i hi).1).2;have h1:∀ i,ub.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (n i hi).1).2;obtain⟨i1,a1,a2,a3⟩:=b6 k3 h0 e x1;obtain⟨i2,b1,b2,b3⟩:=b6 k3 h1 e x2;obtain⟨j1,c1,c2,c3⟩:=b6 k4 h0 hs2 y1;obtain⟨j2,d1,d2,d3⟩:=b6 k4 h1 hs2 y2;obtain⟨l1,u1,p1⟩:=f i1 a3;obtain⟨l2,u2,p2⟩:=n i2 b3;obtain⟨l3,u3,p3⟩:=f j1 c3;obtain⟨l4,u4,p4⟩:=n j2 d3;refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=v.rep.mem.1 hw;exact(v.good w' hw').1 _ _ ⟨s,e,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=v.rep.mem.1 hw;exact(v.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
end sound
lemma gw : ∀ {m:Y HF},m.Pairwise (λ p q=>c5 p q=false)->tj m=false:=by
 intro m
 induction m with
 | nil=>intro _;rfl
 | cons f t ih =>intro h;rw[C4] at h;change(@Bool.rec (λ_=>J) (tj t) true (b8 f t):J)=false;rw[bR,hitsHF_false' h.1,ih h.2];rfl
lemma kr (F:W->HF)(f:HF)(t:Y W):l9 f (t.map F)=(t.filter (λ q=>c5 f (F q))).map F:=by
 induction t with
 | nil=>exact ii f
 | cons x t ih =>
  rw[B6,fh,C5]
  cases c5 f (F x)<;>simp[ih]
lemma mc {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 0)(e:v.Pairwise (λ a b=>c5 (F a) (F b)=true->col a.s≠col b.s)):tj (v.map F)=false:=by
 refine gw ?_;rw[F1];refine e.imp_of_mem λ{a b} ha hb h=>?_
 cases hh:c5 (F a) (F b)
 · rfl
 · exfalso;have:=h hh;have:=d a ha;have:=d b hb;omega
lemma w8 {d g:Y HF->J}{c:ℕ}(h:d []=false)(k:∀ a t,d (a :: t)=false∨d (a :: t)=@Bool.rec (λ_=>J) (d t) true (g (l9 a t)))(hg:∀ {F:W->HF} {col:ℕ->ℕ} {v:Y W},(∀ w∈v,col w.s≤ c) -> v.Pairwise (λ a b=>c5 (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false){F:W->HF}{col:ℕ->ℕ}:∀ {v:Y W},(∀ w∈v,col w.s≤ c+1) -> v.Pairwise (λ a b=>c5 (F a) (F b)=true->col a.s≠col b.s) -> d (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact h
 | cons w t ih =>
  intro hc hp;rw[C4] at hp
  rcases k (F w) (t.map F) with h0|h1
  · exact h0
  · rw[B6,h1,bR,kr]
    have f:g ((t.filter (λ q=>c5 (F w) (F q))).map F)=false:=by
     let e:ℕ->ℕ:=λ x=>if col x< col w.s then col x else col x - 1;refine hg (col:=e) ?_ ?_
     · intro u hu;rw[D0] at hu;have h0:=hc w (by simp);have h1:=hc u (by simp[hu.1]);have h2:=hp.1 u hu.1 hu.2;dsimp only[e];split_ifs<;>omega
     · refine(hp.2.sublist E2).imp_of_mem λ{a b} ha hb hab hh=>?_;rw[D0] at ha hb;have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh;dsimp only[e];split_ifs<;>omega
    rw[f,A9];exact ih (λ u hu=>hc u (by simp[hu])) hp.2
lemma mf {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 1)(e:v.Pairwise (λ a b=>c5 (F a) (F b)=true->col a.s≠col b.s)):ad7 (v.map F)=false :=
 w8 (c:=0) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>mc h1 h2) d e
lemma ez {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 2)(e:v.Pairwise (λ a b=>c5 (F a) (F b)=true->col a.s≠col b.s)):mg (v.map F)=false :=
 w8 (c:=1) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>mf h1 h2) d e
lemma fb {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 3)(e:v.Pairwise (λ a b=>c5 (F a) (F b)=true->col a.s≠col b.s)):mh (v.map F)=false :=
 w8 (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩<;>[left;left;left;left;right]<;>rfl) (λ h1 h2=>ez h1 h2) d e
lemma mi {F:W->HF}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 4)(e:v.Pairwise (λ a b=>c5 (F a) (F b)=true->col a.s≠col b.s)):tk (v.map F)=false :=
 w8 (c:=3) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩⟩<;>[left;left;left;left;left;right]<;>rfl) (λ h1 h2=>fb h1 h2) d e
def NK (R:ℕ->ℕ)(m T k' t:ℕ)(S:Finset ℕ):Prop := (∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->S1.card< S.card) ∧ ∀ a S1 k0 t0,k'=k0+1->t=t0+1->Un m a S S1->Live R m T k0 t0 S1->S1.card≤ S.card
lemma r4.nodup {v:Y W}{S:I ℕ}(h:r4 v S):v.Nodup:=List.Nodup.of_map _ h.1
lemma ss {R:ℕ->ℕ}{m T k' t:ℕ}{S:I ℕ}(hm:Min R m T k' t S)(hx:k'≤ S.card+t)(av:∀ a:ℕ,a∈S->∃ p q:ℕ,p∈S∧q∈S∧p≠q∧p≠a∧q≠a∧Ht NN m T (pos' t) S p q):NK R m T k' t S:=by
 have he:∀ t',pos' t=true∨t=t'->pos' t=true∨t'=0:=by
  intro t' h;rcases h with h|h;exact A5 h;subst h
  rcases J4 t with h|h;exact A6 h;exact A5 (by simp[pos',h])
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U)->S1=insert (op d a b) U->a∈U->b∉U->False:=by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha k;have h0:=hb.1;have h4:op d a b∉insert a (insert b U):=λ h=>hb.fresh hl hm.2 (a8 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h4 (by simp[h]);have eS:insert a (insert b U)=insert b U:=B2 (by simp[ha]);obtain⟨x,f,h1,h2,h3⟩:=ev (N:=NN) (e:=pos' t) hl (hb.min hl hm.2).2 (he t (A6 rfl));rw[A1 hf] at h1;rw[eS,A1 k] at hx;obtain⟨p,q,hp,hq,z,n,v,hh⟩:=av a (by simp);have:=be h0 (A6 rfl) hl hp hq (λ e=>absurd e n) (λ_=>k) (λ e=>absurd e v) (λ_=>k) hh;have m1:=c6 (g:=op d a b) hp;have m2:=c6 (g:=op d a b) hq
  have h8:(if p=a∨p=b then op d a b else p)≠(if q=a∨q=b then op d a b else q):=by
   simp only[n,v,E6];have h6:p=b∨p∈U:=by simp at hp;grind
   have h7:q=b∨q∈U:=by simp at hq;grind
   split_ifs with r s s
   · exact absurd (r.trans s.symm) z
   · intro e;exact hf (e ▸ h7.resolve_left s)
   · intro e;exact hf (e ▸ h6.resolve_left r)
   · exact z
  have k1:=h3 _ m1 _ m2 h8 this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
 constructor
 · intro d a b S1 k0 hk' hb hl;by_contra hc;obtain⟨h0,U,e1,e2,q0⟩:=id hb;have h4:op d a b∉S:=λ h=>hb.fresh hl (by rw[<-hk'];exact hm.2) (a8 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h4 (by rw[e1];simp[h]);have q1:=(hb.min hl (by rw[<-hk'];exact hm.2)).size.1;have h9:S1.card=U.card+1:=by rw[e2,A1 hf]
   by_cases ha:a∈U
   · by_cases k:b∈U
     · have:S=U:=by rw[e1,B2 k,B2 ha]
       rw[this] at hx;omega
     · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha k
   · by_cases k:b∈U
     · exact kb d b a S1 k0 hk' hb.symm hl U (by rw[e1,D8]) (by rw[e2,f9]) k ha
     · have:S.card=U.card+2:=by rw[e1,A1 (by simp[h0,ha]),A1 k]
       omega
 · rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc;obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm.2 (a8 _ _ (by simp[h]));have ha:a∈U:=by by_contra ha;rw[A1 hf,A1 ha] at hc;omega
   have eS:insert a U=U:=B2 ha;obtain⟨x,f,h1,h2,h3⟩:=ev (N:=NN) (e:=true) hl (hu.min hl hm.2).2 (A5 rfl);rw[A1 hf] at h1;rw[eS] at hx;obtain⟨p,q,hp,hq,z,n,v,hh⟩:=av a (by simp);have h5:pos' (t0+1)=true:=by simp[pos']
   rw[h5] at hh;have:=am2 hp hq (λ e=>absurd e n) (λ e=>absurd e v) hh;simp only[n,v,if_false] at this;have m1:p∈insert (a^^^m) U:=by rw[eS] at hp;simp[hp]
   have m2:q∈insert (a^^^m) U:=by rw[eS] at hq;simp[hq]
   have k1:=h3 _ m1 _ m2 z this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma e5 {k k' t z:ℕ}{v:Y W}{S:I ℕ}(n:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k) : e9 (pos' t) l (k+1 - t) v.length v=true:=by
 have e:Nat.beq (cov (pos' t) l v) l=true:=by
  rw[G6];apply A7;intro i
  cases d:l.testBit i with
  | false =>
   cases hc:(cov (pos' t) l v).testBit i with
   | false=>rfl
   | true =>obtain⟨w,_,hw⟩:=(j9 _ _ _ _).1 hc;rw[b4,d] at hw;simp at hw
  | true =>obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i d;obtain⟨a,ha,h0⟩:=hm.1.cov m1 m2 t1 t2;obtain⟨w,hw,rfl⟩:=n.rep.mem.1 ha;exact(j9 _ _ _ _).2 ⟨w,hw,by rw[b4,d,h0];rfl⟩
 have h1:=hm.size;have f:=n.rep.card;have h:v.length≤ k+1 - t:=by omega
 simp only[e9,bR,du n.spok,B9 h,e,A8]
omit X in
lemma r8 {l o:ℕ}{v:Y W}{S:I ℕ}(t:r4 v S){w:W}(z:w∈v)(ho:o=d5 true l v)(hb:e7 l o w=true) : ∃ i j,l.testBit i=true∧l.testBit j=true∧Uq NN true S w.s i∧Uq NN true S w.s j ∧ w.s.testBit i≠w.s.testBit j:=by
 subst ho;unfold e7 at hb;dsimp only at hb;rw[bR,bR] at hb;generalize hu:Nat.land (sp true l w.s) (d5 true l v)=u at hb
 cases h0:Nat.beq (Nat.land u w.s) 0 with
 | true=>rw[h0] at hb;simp at hb
 | false =>
  cases h1:Nat.beq (Nat.land u w.s) u with
  | true=>rw[h0,h1] at hb;simp at hb
  | false =>
   have d:(u&&&w.s)≠0:=λ e=>by rw[nl,e] at h0;simp at h0
   have f:(u&&&w.s)≠u:=λ e=>by rw[nl,e] at h1;simp at h1
   obtain⟨i,hi⟩:=D2 d;rw[A3,B1] at hi
   obtain⟨j,hj⟩:∃ j,(u&&&w.s).testBit j≠u.testBit j:=by by_contra hc;push Not at hc;exact f (A7 hc)
   rw[A3] at hj;have k:u.testBit j=true:=by cases h:u.testBit j<;>simp[h] at hj⊢
   have n:w.s.testBit j=false:=by cases h:w.s.testBit j<;>simp[h,k] at hj⊢
   subst hu;obtain⟨li,ui⟩:=n5 t z hi.1;obtain⟨lj,uj⟩:=n5 t z k;exact⟨i,j,li,lj,ui,uj,by rw[hi.2,n];decide⟩
omit X in
lemma r6 {l o:ℕ}:∀ {v:Y W},j0 l o v=true->∃ w∈v,e7 l o w=true
 | [],h=>by simp[j0] at h
 | w :: v,h=>by
  change(@Bool.rec (λ_=>J) (j0 l o v) true (e7 l o w):J)=true at h;rw[bR] at h
  cases hb:e7 l o w with
  | true=>exact⟨w,J6,hb⟩
  | false =>rw[hb,A9] at h;obtain⟨w',hw',h'⟩:=r6 h;exact⟨w',D7 _ hw',h'⟩
omit X in
lemma g8 {l o:ℕ}:∀ {v:Y W} {seen:J},f3 l o v seen=true -> (seen=true∧∃ w∈v,e7 l o w=true) ∨ (∃ w1 w2,[w1,w2].Sublist v∧e7 l o w1=true∧e7 l o w2=true)
 | [],_,h=>by simp[f3] at h
 | w :: v,seen,h=>by
  change(@Bool.rec (λ_=>J) (f3 l o v seen) (@Bool.rec (λ_=>J) (f3 l o v true) true seen) (e7 l o w):J)=true at h;rw[bR,bR] at h
  cases hb:e7 l o w with
  | false =>
   rw[hb,A9] at h
   rcases g8 h with ⟨hs,w',hw',h'⟩|⟨w1,w2,hsub,h1,h2⟩
   · exact A5 ⟨hs,w',D7 _ hw',h'⟩
   · exact A6 ⟨w1,w2,hsub.cons w,h1,h2⟩
  | true =>
   rw[hb,A8] at h
   cases seen with
   | true=>exact A5 ⟨rfl,w,J6,hb⟩
   | false =>
    rw[A9] at h
    rcases g8 h with ⟨_,w',hw',h'⟩|⟨w1,w2,hsub,h1,h2⟩
    · exact A6 ⟨w,w',(List.singleton_sublist.2 hw').cons_cons w,hb,h'⟩
    · exact A6 ⟨w1,w2,hsub.cons w,h1,h2⟩
lemma dl {t k k' z:ℕ}{r:Y W}{S:I ℕ}(hr:StOk P T l k t z r S)(n:Min R m T k' t S)(hk:k'≤ k)(hn:r.length+t=k+1)(h0:pos' t=true):j0 l (d5 (pos' t) l r) r=false:=by
 cases h:j0 l (d5 (pos' t) l r) r with
 | false=>rfl
 | true =>
  exfalso;rw[h0] at h;obtain⟨w,hw,e⟩:=r6 h;obtain⟨i,j,li,lj,ui,uj,v⟩:=r8 hr.rep hw rfl e;have hs:=n.size;have f:=hr.rep.card;have d:S.card+t=k'+1:=by omega
  exact v (dh n.1 n.2 d (X.lg _ li).1 (X.lg _ lj).1 (hr.rep.mem.2 ⟨w,hw,rfl⟩) ui uj)
lemma y6 {k k' t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(hm:Min R m T k' t S)(hx:k'≤ S.card+t)(q5:pos' t=true)(h2:f3 l (d5 (pos' t) l v) v false=true) : NK R m T k' t S:=by
 rw[q5] at h2
 obtain⟨w1,w2,h5,q3,q4⟩:∃ w1 w2,[w1,w2].Sublist v∧e7 l (d5 true l v) w1=true ∧
   e7 l (d5 true l v) w2=true:=by
  rcases g8 h2 with ⟨hc,_⟩|h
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
  · obtain⟨i,j,li,lj,ui,uj,n⟩:=r8 hs.rep q2 rfl q4;exact⟨w2.s,hs.rep.mem.2 ⟨w2,q2,rfl⟩,λ e=>q0 (h1.trans e.symm),i,j,(X.lg _ li).1,(X.lg _ lj).1,ui,uj,n⟩
  · obtain⟨i,j,li,lj,ui,uj,n⟩:=r8 hs.rep q1 rfl q3;exact⟨w1.s,hs.rep.mem.2 ⟨w1,q1,rfl⟩,h1,i,j,(X.lg _ li).1,(X.lg _ lj).1,ui,uj,n⟩
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U) ->
   S1=insert (op d a b) U->a∈U->b∉U->False:=by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha f;have h7:=hb.1;have h9:op d a b∉insert a (insert b U):=λ h=>hb.fresh hl hm.2 (a8 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h9 (by simp[h]);have eS:insert a (insert b U)=insert b U:=B2 (by simp[ha]);have h3:=hb.min hl hm.2;have h6:=h3.size.1;rw[A1 hf] at h6;rw[eS,A1 f] at hx;have h0:(insert (op d a b) U).card+t=k0+1:=by rw[A1 hf];omega
  obtain⟨p,hp,h4,i,j,li,lj,ui,uj,n⟩:=av a;have vi:=d8 (A5 rfl) hl li hp (λ e=>absurd e h4) (λ_=>f) ui;have vj:=d8 (A5 rfl) hl lj hp (λ e=>absurd e h4) (λ_=>f) uj;have h8:=dh hl h3.2 h0 li lj (c6 (g:=op d a b) hp) vi vj;rw[i7 h7 ui vi,i7 h7 uj vj] at h8;exact n h8
 constructor
 · intro d a b S1 k0 hk' hb hl;by_contra hc;obtain⟨h7,U,e1,e2,_⟩:=id hb;have h9:op d a b∉S:=λ h=>hb.fresh hl (by rw[<-hk'];exact hm.2) (a8 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h9 (by rw[e1];simp[h]);have q7:=(hb.min hl (by rw[<-hk'];exact hm.2)).size.1;have q6:S1.card=U.card+1:=by rw[e2,A1 hf]
   by_cases ha:a∈U
   · by_cases f:b∈U
     · have:S=U:=by rw[e1,B2 f,B2 ha]
       rw[this] at hx;omega
     · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha f
   · by_cases f:b∈U
     · exact kb d b a S1 k0 hk' hb.symm hl U (by rw[e1,D8]) (by rw[e2,f9]) f ha
     · have:S.card=U.card+2:=by
        rw[e1,A1 (by simp[h7,ha]),A1 f]
       omega
 · rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc;obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm.2 (a8 _ _ (by simp[h]))
   have ha:a∈U:=by by_contra ha;rw[A1 hf,A1 ha] at hc;omega
   have eS:insert a U=U:=B2 ha;have h3:=hu.min hl hm.2;have h6:=h3.size.1;rw[A1 hf] at h6;rw[eS] at hx;have h0:(insert (a^^^m) U).card+t0=k0+1:=by rw[A1 hf];omega
   obtain⟨p,hp,h4,i,j,li,lj,ui,uj,n⟩:=av a;have vi:=s8 li (λ e=>absurd e h4) hp ui;have vj:=s8 lj (λ e=>absurd e h4) hp uj;simp only[h4,if_false] at vi vj;have mp:p∈insert (a^^^m) U:=by rw[eS] at hp;simp[hp]
   exact n (dh hl h3.2 h0 li lj mp vi vj)
omit X in
lemma ab (a b:BV):b5 a b=b5 b a:=by
 unfold b5;simp only[bR,nl];rw[E4 b.g1 a.g0,E4 b.g0 a.g1,E4 b.g1 a.g1,E4 b.g0 a.g0]
 cases Nat.beq (a.g1&&&b.g0) 0<;>cases Nat.beq (a.g0&&&b.g1) 0<;>rfl
omit X in
lemma cw (f:BV):d9 f []=false:=by cases f;rfl
omit X in
lemma n8 (f e:BV)(m:Y BV):d9 f (e :: m)=@Bool.rec (λ_=>J) (d9 f m) true (b5 f e):=by
 cases f;cases e;unfold d9 b5;dsimp only
 cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>rfl
omit X in
lemma kq (f:BV):x0 f []=[]:=by cases f;rfl
omit X in
lemma ig (f e:BV)(m:Y BV):x0 f (e :: m)=@Bool.rec (λ_=>Y BV) (x0 f m) (e :: x0 f m) (b5 f e):=by
 cases f;cases e;unfold x0 b5;dsimp only
 cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>cases Nat.beq (Nat.land _ _) 0<;>rfl
omit X in
lemma fm {f:BV}{m:Y BV}(h:∀ e∈m,b5 f e=false):d9 f m=false:=by
 induction m with
 | nil=>exact cw f
 | cons e m ih=>rw[n8,bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
omit X in
lemma u8 {f:BV}{m:Y BV}(h:d9 f m=true):∃ e∈m,b5 f e=true:=by
 induction m with
 | nil=>rw[cw] at h;simp at h
 | cons e m ih =>
  rw[n8] at h
  cases h1:b5 f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
omit X in
lemma z6 : ∀ {m:Y BV},m.Pairwise (λ p q=>b5 p q=false)->t6 m=false
 | [],_=>rfl
 | f :: t,h=>by
  rw[C4] at h;change(@Bool.rec (λ_=>J) (t6 t) true (d9 f t):J)=false;rw[bR,fm h.1,z6 h.2];rfl
omit X in
lemma sc (F:W->BV)(f:BV)(t:Y W) : x0 f (t.map F)=(t.filter (λ q=>b5 f (F q))).map F:=by
 induction t with
 | nil=>exact kq f
 | cons x t ih =>
  rw[B6,ig,C5]
  cases b5 f (F x)<;>simp[ih]
omit X in
lemma cn {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 1)(e:v.Pairwise (λ a b=>b5 (F a) (F b)=true->col a.s≠col b.s)):t6 (v.map F)=false:=by
 refine z6 ?_;rw[F1];refine e.imp_of_mem λ{a b} ha hb h=>?_
 cases hh:b5 (F a) (F b)
 · rfl
 · exfalso;have:=h hh;have:=d a ha;have:=d b hb;omega
omit X in
lemma cq {d g:Y BV->J}{c:ℕ}(h:d []=false)(k:∀ a t,d (a :: t)=false∨d (a :: t)=@Bool.rec (λ_=>J) (d t) true (g (x0 a t)))(hg:∀ {F:W->BV} {col:ℕ->ℕ} {v:Y W},(∀ w∈v,col w.s< c) -> v.Pairwise (λ a b=>b5 (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false){F:W->BV}{col:ℕ->ℕ}:∀ {v:Y W},(∀ w∈v,col w.s< c+1) -> v.Pairwise (λ a b=>b5 (F a) (F b)=true->col a.s≠col b.s) -> d (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact h
 | cons w t ih =>
  intro hc hp;rw[C4] at hp
  rcases k (F w) (t.map F) with h0|h1
  · exact h0
  · rw[B6,h1,bR,sc]
    have f:g ((t.filter (λ q=>b5 (F w) (F q))).map F)=false:=by
     let e:ℕ->ℕ:=λ x=>if col x< col w.s then col x else col x - 1;refine hg (col:=e) ?_ ?_
     · intro u hu;rw[D0] at hu;have h0:=hc w (by simp);have h1:=hc u (by simp[hu.1]);have h2:=hp.1 u hu.1 hu.2;dsimp only[e];split_ifs<;>omega
     · refine(hp.2.sublist E2).imp_of_mem λ{a b} ha hb hab hh=>?_;rw[D0] at ha hb;have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh;dsimp only[e];split_ifs<;>omega
    rw[f,A9];exact ih (λ u hu=>hc u (by simp[hu])) hp.2
omit X in
lemma km {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 2)(e:v.Pairwise (λ a b=>b5 (F a) (F b)=true->col a.s≠col b.s)):yn (v.map F)=false :=
 cq (c:=1) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>cn h1 h2) d e
omit X in
lemma kn {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 3)(e:v.Pairwise (λ a b=>b5 (F a) (F b)=true->col a.s≠col b.s)):ew (v.map F)=false :=
 cq (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>km h1 h2) d e
omit X in
lemma w6 {x y:Y BV}{e:BV}:e∈u6 x y ↔ e∈x∨e∈y:=by
 induction x with
 | nil=>simp[u6]
 | cons a x ih=>change e∈a :: u6 x y ↔ _;simp only[B3,ih,or_assoc]
def cm (F:W->BV)(r:List W)(col:ℕ->ℕ)(c:CmB):Prop := ∃ κ≤ 1,(∀ e∈c.a,∃ w∈r,F w=e∧col w.s=κ) ∧ ∀ e∈c.b,∃ w∈r,F w=e∧col w.s=1 - κ
omit X in
lemma sj {F:W->BV}{r:Y W}{col:ℕ->ℕ}{w:W}(q5:col w.s< 2)(h7:∀ w'∈r,b5 (F w) (F w')=true->col w.s≠col w'.s) : ∀ (cs:Y CmB) (S O:Y BV) (Q:Y CmB), (∀ c∈cs,cm F r col c)->(∀ c∈Q,cm F (w :: r) col c) -> (∀ e∈S,∃ u∈w :: r,F u=e∧col u.s=col w.s) -> (∀ e∈O,∃ u∈w :: r,F u=e∧col u.s=1 - col w.s) -> ∃ cs',(∀ c∈cs',cm F (w :: r) col c)∧∀ k,bj k (F w) cs S O Q=k cs':=by
 intro cs;induction cs with
 | nil =>
  intro S O Q _ hQ hS hO;refine⟨⟨S,O⟩ :: Q,λ c hc=>?_,λ k=>rfl⟩;simp only[B3] at hc
  rcases hc with rfl|hc
  · exact⟨col w.s,by omega,hS,hO⟩
  · exact hQ c hc
 | cons c cs ih =>
  intro S O Q hcs hQ hS hO;obtain⟨κ,hκ,h0,f⟩:=hcs c (by simp);have n:∀ c'∈cs,cm F r col c':=λ c' hc'=>hcs c' (by simp[hc'])
  have d:∀ k,bj k (F w) (c :: cs) S O Q =
    @Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (bj k (F w) cs S O (c :: Q)) (bj k (F w) cs (u6 c.a S) (u6 c.b O) Q) (d9 (F w) c.b))
     (@Bool.rec (λ_=>J) (bj k (F w) cs (u6 c.b S) (u6 c.a O) Q) false (d9 (F w) c.b))
     (d9 (F w) c.a):=λ_=>rfl
  cases h1:d9 (F w) c.a with
  | true =>
   obtain⟨ea,q1,q3⟩:=u8 h1;obtain⟨ua,q2,rfl,h8⟩:=h0 ea q1;have q4:col w.s≠κ:=by rw[<-h8];exact h7 ua q2 q3
   cases h2:d9 (F w) c.b with
   | true =>
    obtain⟨eb,h4,h6⟩:=u8 h2;obtain⟨ub,h5,rfl,t⟩:=f eb h4;have h9:col w.s≠1 - κ:=by rw[<-t];exact h7 ub h5 h6
    omega
   | false =>
    obtain⟨cs',z,v⟩:=ih (u6 c.b S) (u6 c.a O) Q n hQ
     (λ e he=>by
      rcases w6.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=f e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases w6.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=h0 e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
  | false =>
   cases h2:d9 (F w) c.b with
   | true =>
    obtain⟨eb,h4,h6⟩:=u8 h2;obtain⟨ub,h5,rfl,t⟩:=f eb h4;have h9:col w.s≠1 - κ:=by rw[<-t];exact h7 ub h5 h6
    obtain⟨cs',z,v⟩:=ih (u6 c.a S) (u6 c.b O) Q n hQ
     (λ e he=>by
      rcases w6.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=h0 e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases w6.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=f e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
   | false =>
    have q0:cm F (w :: r) col c :=
     ⟨κ,hκ,λ e he=>by obtain⟨u,hu,h1',h2'⟩:=h0 e he;exact⟨u,by simp[hu],h1',h2'⟩,
      λ e he=>by obtain⟨u,hu,h1',h2'⟩:=f e he;exact⟨u,by simp[hu],h1',h2'⟩⟩
    obtain⟨cs',z,v⟩:=ih S O (c :: Q) n (λ c' hc'=>by simp at hc';rcases hc' with rfl|hc';exact q0;exact hQ c' hc') hS hO
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
omit X in
lemma dr {F:W->BV}{col:ℕ->ℕ}:∀ (v r:Y W) (cs:Y CmB), (∀ w∈v,col w.s< 2)->(∀ c∈cs,cm F r col c) -> (∀ w∈v,∀ w'∈r,b5 (F w) (F w')=true->col w.s≠col w'.s) -> v.Pairwise (λ a b=>b5 (F b) (F a)=true->col b.s≠col a.s) -> gx (v.map F) cs=true:=by
 intro v;induction v with
 | nil=>intros;rfl
 | cons w v ih =>
  intro r cs hc hcs hvr hpw;rw[C4] at hpw
  obtain⟨f,e,d⟩:=sj (F:=F) (r:=r) (col:=col) (w:=w) (hc w (by simp)) (hvr w (by simp))
   cs [F w] [] [] hcs (by simp) (by simp) (by simp)
  change bj (gx (v.map F)) (F w) cs [F w] [] []=true;rw[d]
  exact ih (w :: r) f (λ u hu=>hc u (by simp[hu])) e
   (λ u hu w' hw'=>by
    simp only[B3] at hw';rcases hw' with rfl|hw'
    · exact hpw.1 u hu
    · exact hvr u (by simp[hu]) w' hw') hpw.2
omit X in
lemma me {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 2)(e:v.Pairwise (λ a b=>b5 (F a) (F b)=true->col a.s≠col b.s)) : gx (v.map F) []=true :=
 dr v [] [] d (by simp) (by simp) (e.imp λ h hh=>C1 (h (by rwa[ab])))
def a7 (o:Nat)(w:W):Bool:=!Nat.beq (Nat.land w.sp0 o) 0&&!Nat.beq (Nat.land w.spN o) 0
omit X in
lemma z7 (o:ℕ)(v:Y W):e8 o v=(v.filter (a7 o)).map (g6 o):=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  change @Bool.rec (λ_=>Y BV)
   (@Bool.rec (λ_=>Y BV) (g6 o w :: e8 o v) (e8 o v) (Nat.beq (Nat.land w.spN o) 0))
   (e8 o v) (Nat.beq (Nat.land w.sp0 o) 0)=_
  rw[ih,C5];unfold a7
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0<;>simp[h0,h1]
omit X in
lemma l0 {l:ℕ}{w:W}(h:SpOk l w)(i:ℕ) : w.sp0.testBit i=(l.testBit i&&w.s.testBit i&&!w.s.testBit (NN+i)):=by
 rw[h.es0,b4];simp only[a6,A9]
 cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
omit X in
lemma m4 {l:ℕ}{w:W}(h:SpOk l w)(i:ℕ) : w.spN.testBit i=(l.testBit i&&!w.s.testBit i&&w.s.testBit (NN+i)):=by
 rw[h.esN,h.ep,h.eq];simp only[nl,nx,lw,B7,A3,C8]
 cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
omit X in
lemma c8 {l i:ℕ}{v:Y W}{S:I ℕ}(k:r4 v S){w:W}(n:w∈v)(f:SpOk l w)(h:(Nat.land w.sp0 (d5 true l v)).testBit i=true) : l.testBit i=true∧Uq NN true S w.s i∧w.s.testBit i=true∧w.s.testBit (NN+i)=false:=by
 simp only[nl,A3,l0 f,B1,F3] at h;obtain⟨⟨⟨d,e⟩,hs2⟩,hoi⟩:=h
 have hu:(Nat.land (sp true l w.s) (d5 true l v)).testBit i=true:=by simp only[nl,A3,b4,a6,A8,d,e,hs2,hoi];rfl
 obtain⟨_,uq⟩:=n5 k n hu;exact⟨d,uq,e,hs2⟩
omit X in
lemma c9 {l i:ℕ}{v:Y W}{S:I ℕ}(k:r4 v S){w:W}(n:w∈v)(f:SpOk l w)(h:(Nat.land w.spN (d5 true l v)).testBit i=true) : l.testBit i=true∧Uq NN true S w.s i∧w.s.testBit i=false∧w.s.testBit (NN+i)=true:=by
 simp only[nl,A3,m4 f,B1,F3] at h;obtain⟨⟨⟨d,e⟩,hs2⟩,hoi⟩:=h
 have hu:(Nat.land (sp true l w.s) (d5 true l v)).testBit i=true:=by simp only[nl,A3,b4,a6,A8,d,e,hs2,hoi];rfl
 obtain⟨_,uq⟩:=n5 k n hu;exact⟨d,uq,e,hs2⟩
omit X in
lemma m8 {l o:ℕ}{w:W}(e:SpOk l w):a7 o w=e7 l o w:=by
 have d:Nat.land (Nat.land (sp true l w.s) o) w.s=Nat.land w.sp0 o:=by
  apply A7;intro i;simp only[nl,A3,b4,l0 e,a6,A8]
  cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>cases o.testBit i<;>rfl
 have z:Nat.beq (Nat.land (Nat.land (sp true l w.s) o) w.s) (Nat.land (sp true l w.s) o)=Nat.beq (Nat.land w.spN o) 0:=by
  rw[d];cases h:Nat.beq (Nat.land w.spN o) 0 with
  | true =>
   have h0:w.spN&&&o=0:=A2 h;rw[G6];apply A7;intro i;have b:=congrArg (λ n=>n.testBit i) h0;simp only[A3,F4,m4 e] at b;simp only[nl,A3,l0 e,b4,a6,A8]
   cases f:l.testBit i<;>cases k:w.s.testBit i<;>cases t:w.s.testBit (NN+i)<;>cases v:o.testBit i<;>simp_all
  | false =>
   apply B5.2;intro h1;have h2:=A2 h1
   have h0:w.spN&&&o=0:=by
    apply A7;intro i;have b:=congrArg (λ n=>n.testBit i) h2;simp only[nl,A3,l0 e,b4,a6,A8] at b;simp only[A3,F4,m4 e]
    cases f:l.testBit i<;>cases k:w.s.testBit i<;>cases t:w.s.testBit (NN+i)<;>cases v:o.testBit i<;>simp_all
   rw[show Nat.land w.spN o=0 from h0,E9] at h;simp at h
 unfold a7 e7;dsimp only;rw[bR,bR,z,d]
 cases Nat.beq (Nat.land w.sp0 o) 0<;>cases Nat.beq (Nat.land w.spN o) 0<;>rfl
omit X in
lemma m6 (o:ℕ)(v:Y W):∀ k,b7 o v k=decide (k≤ (v.filter (a7 o)).length):=by
 induction v with
 | nil=>intro k;cases k<;>rfl
 | cons w v ih =>
  intro k
  change(@Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) (b7 o v (Nat.pred k)) true (Nat.beq k 1))
    (b7 o v k) (Nat.beq (Nat.land w.spN o) 0))
   (b7 o v k) (Nat.beq (Nat.land w.sp0 o) 0):J)=_
  rw[C5]
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0
  · have d:a7 o w=true:=by unfold a7;rw[h0,h1];rfl
    simp only[d,ite_true,G3]
    cases k with
    | zero=>change b7 o v 0=_;rw[ih 0];simp
    | succ k' =>
     cases k' with
     | zero=>rfl
     | succ k'' =>
      have e:Nat.beq (k''+2) 1=false:=by rfl
      change @Bool.rec (λ_=>J) (b7 o v (k''+1)) true (Nat.beq (k''+2) 1)=_;rw[e];simp only[ih];simp
  · have d:a7 o w=false:=by unfold a7;rw[h0,h1];rfl
    simp only[d,E5,J9];exact ih k
  · have d:a7 o w=false:=by unfold a7;rw[h0,h1];rfl
    simp only[d,E5,J9];exact ih k
  · have d:a7 o w=false:=by unfold a7;rw[h0,h1];rfl
    simp only[d,E5,J9];exact ih k
omit X in
lemma i5 {l o:ℕ}{v:Y W}(f:∀ w∈v,SpOk l w)(h:b7 o v 2=true):f3 l o v false=true:=by
 rw[m6,F9] at h
 have e:∀ {u:Y W} {seen:J},(∀ w∈u,SpOk l w) ->
   (seen=true∧(u.filter (a7 o)).length ≥ 1∨(u.filter (a7 o)).length ≥ 2) ->
   f3 l o u seen=true:=by
  intro u;induction u with
  | nil=>intro seen _ hs;simp at hs
  | cons w u ih =>
   intro seen hu hs;have hw:=hu w (by simp);have d:∀ x∈u,SpOk l x:=λ x hx=>hu x (by simp[hx]);change(@Bool.rec (λ_=>J) (f3 l o u seen) (@Bool.rec (λ_=>J) (f3 l o u true) true seen) (e7 l o w):J)=true;rw[bR,bR,<-m8 hw];rw[C5] at hs
   cases hb:a7 o w with
   | false =>
    rw[hb] at hs;simp only[E5,J9,A9] at hs⊢
    exact ih d hs
   | true =>
    rw[hb] at hs;simp only[ite_true,A8,G3] at hs⊢
    cases seen with
    | true=>rfl
    | false =>
     simp only[A9];refine ih d (A5 ⟨rfl,?_⟩)
     rcases hs with ⟨hc,_⟩|h2;simp at hc;omega
 exact e f (A6 h)
lemma n9 {k t z:ℕ}{v:Y W}{S:I ℕ}(h:StOk P T l k t z v S){w:W}(n:w∈v)(hb:a7 (d5 true l v) w=true):th NN m T S w.s:=by
 unfold a7 at hb;simp only[B1,F3] at hb;have d:(Nat.land w.sp0 (d5 true l v))≠0:=λ e=>by rw[e,E9] at hb;simp at hb
 have f:(Nat.land w.spN (d5 true l v))≠0:=λ e=>by rw[e,E9] at hb;simp at hb
 obtain⟨i,hi⟩:=D2 d;obtain⟨j,hj⟩:=D2 f;obtain⟨li,ui,pi,_⟩:=c8 h.rep n (h.spok w n) hi;obtain⟨lj,uj,pj,_⟩:=c9 h.rep n (h.spok w n) hj;exact⟨i,j,(X.lg i li).1,(X.lg j lj).1,ui,uj,pi,pj⟩
lemma j6 {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(f:a∈v)(hb:b∈v){va vb:J}(h:((bif va then Nat.land a.sp0 (d5 true l v) else Nat.land a.spN (d5 true l v))+AA&&&HX) &&& ((bif vb then Nat.land b.sp0 (d5 true l v) else Nat.land b.spN (d5 true l v))+AA&&&HX)≠0) : ag NN m T S a.s b.s va vb:=by
 obtain⟨k0,e⟩:=D2 h;simp only[A3,B1] at e;rw[yl] at e;obtain⟨s,n,rfl⟩:=n6 e.1.2
 have h0:∀ i,(bif va then Nat.land a.sp0 (d5 true l v) else Nat.land a.spN (d5 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases va with
  | true=>exact(X.lg i (c8 d.rep f (d.spok a f) hi).1).2
  | false=>exact(X.lg i (c9 d.rep f (d.spok a f) hi).1).2
 have h1:∀ i,(bif vb then Nat.land b.sp0 (d5 true l v) else Nat.land b.spN (d5 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases vb with
  | true=>exact(X.lg i (c8 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (c9 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨i1,a1,a2,a3⟩:=b6 k3 h0 n e.1.1;obtain⟨i2,b1,b2,b3⟩:=b6 k3 h1 n e.2.1
 have qa:l.testBit i1=true∧Uq NN true S a.s i1∧a.s.testBit i1=va:=by
  cases va with
  | true=>obtain⟨l1,u1,p1,_⟩:=c8 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=c9 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
 have qb:l.testBit i2=true∧Uq NN true S b.s i2∧b.s.testBit i2=vb:=by
  cases vb with
  | true=>obtain⟨l2,u2,p2,_⟩:=c8 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
  | false=>obtain⟨l2,u2,p2,_⟩:=c9 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
 refine A5 ⟨i1,i2,(X.lg i1 qa.1).1,(X.lg i2 qb.1).1,?_,qa.2.1,qb.2.1,qa.2.2,qb.2.2⟩;intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').1 _ _ ⟨s,n,a1,a2,b1,b2⟩ qa.1 qb.1
lemma j7 {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(f:a∈v)(hb:b∈v){va vb:J}(h:((bif va then Nat.land a.spN (d5 true l v) else Nat.land a.sp0 (d5 true l v))+AA&&&HY) &&& ((bif vb then Nat.land b.spN (d5 true l v) else Nat.land b.sp0 (d5 true l v))+AA&&&HY)≠0) : ag NN m T S a.s b.s va vb:=by
 obtain⟨k0,e⟩:=D2 h;simp only[A3,B1] at e;rw[ym] at e;obtain⟨s,n,rfl⟩:=n6 e.1.2
 have h0:∀ i,(bif va then Nat.land a.spN (d5 true l v) else Nat.land a.sp0 (d5 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases va with
  | true=>exact(X.lg i (c9 d.rep f (d.spok a f) hi).1).2
  | false=>exact(X.lg i (c8 d.rep f (d.spok a f) hi).1).2
 have h1:∀ i,(bif vb then Nat.land b.spN (d5 true l v) else Nat.land b.sp0 (d5 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases vb with
  | true=>exact(X.lg i (c9 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (c8 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨j1,a1,a2,a3⟩:=b6 k4 h0 n e.1.1;obtain⟨j2,b1,b2,b3⟩:=b6 k4 h1 n e.2.1
 have qa:l.testBit j1=true∧Uq NN true S a.s j1∧a.s.testBit (NN+j1)=va:=by
  cases va with
  | true=>obtain⟨l1,u1,_,p1⟩:=c9 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,_,p1⟩:=c8 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
 have qb:l.testBit j2=true∧Uq NN true S b.s j2∧b.s.testBit (NN+j2)=vb:=by
  cases vb with
  | true=>obtain⟨l2,u2,_,p2⟩:=c9 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
  | false=>obtain⟨l2,u2,_,p2⟩:=c8 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
 refine A6 ⟨j1,j2,(X.lg j1 qa.1).1,(X.lg j2 qb.1).1,?_,qa.2.1,qb.2.1,qa.2.2,qb.2.2⟩;intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').2 _ _ ⟨s,n,a1,a2,b1,b2⟩ qa.1 qb.1
omit X in
lemma m3 {a b c d:ℕ}(h:((a&&&HX)|||(b&&&HY))&&&((c&&&HX)|||(d&&&HY))≠0) : (a&&&HX)&&&(c&&&HX)≠0∨(b&&&HY)&&&(d&&&HY)≠0:=by
 obtain⟨i,hi⟩:=D2 h;have hd:=congrArg (λ n=>n.testBit i) ly;simp only[A3,C7,F4,B1,D9] at hi hd
 rcases hi.1 with hx|hy
 · left;intro e;have h0:=congrArg (λ n=>n.testBit i) e;simp only[A3,F4] at h0;rcases hi.2 with hx2|hy2<;>simp_all
 · right;intro e;have h0:=congrArg (λ n=>n.testBit i) e;simp only[A3,F4] at h0;rcases hi.2 with hx2|hy2<;>simp_all
omit X in
lemma fe {a b:BV}(d:b5 a b=true) : a.g1&&&b.g0≠0∨a.g0&&&b.g1≠0∨(a.g1&&&b.g1≠0∧a.g0&&&b.g0≠0):=by
 have bn:∀ x:ℕ,Nat.beq x 0=false->x≠0:=λ x h e=>by rw[e,E9] at h;simp at h
 unfold b5 at d;simp only[bR,nl] at d
 cases h1:Nat.beq (a.g1&&&b.g0) 0;· exact A5 (bn _ h1)
 cases h2:Nat.beq (a.g0&&&b.g1) 0;· exact A6 (A5 (bn _ h2))
 rw[h1,h2] at d;simp only[A8] at d
 cases h3:Nat.beq (a.g1&&&b.g1) 0
 · rw[h3] at d;simp only[A9] at d
   cases h4:Nat.beq (a.g0&&&b.g0) 0
   · exact A6 (A6 ⟨bn _ h3,bn _ h4⟩)
   · rw[h4] at d;simp at d
 · rw[h3] at d;simp at d
lemma fd {k t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S){a b:W}(d:a∈v)(hb:b∈v)(f:b5 (g6 (d5 true l v) a) (g6 (d5 true l v) b)=true) : dj NN m T S a.s b.s:=by
 rcases fe f with h|h|⟨h1,h2⟩
 · rcases m3 h with h|h
   · exact A5 (j6 X e d hb (va:=true) (vb:=false) h)
   · exact A5 (j7 X e d hb (va:=true) (vb:=false) h)
 · rcases m3 h with h|h
   · exact A6 (A5 (j6 X e d hb (va:=false) (vb:=true) h))
   · exact A6 (A5 (j7 X e d hb (va:=false) (vb:=true) h))
 · rcases m3 h1 with h1|h1<;>rcases m3 h2 with h2|h2
   · exact A6 (A6 ⟨j6 X e d hb (va:=true) (vb:=true) h1,j6 X e d hb (va:=false) (vb:=false) h2⟩)
   · exact A6 (A6 ⟨j6 X e d hb (va:=true) (vb:=true) h1,j7 X e d hb (va:=false) (vb:=false) h2⟩)
   · exact A6 (A6 ⟨j7 X e d hb (va:=true) (vb:=true) h1,j6 X e d hb (va:=false) (vb:=false) h2⟩)
   · exact A6 (A6 ⟨j7 X e d hb (va:=true) (vb:=true) h1,j7 X e d hb (va:=false) (vb:=false) h2⟩)
lemma kt {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(e:a∈v)(hb:b∈v){pa pb:J}(hh:bb ((bif pa then Nat.land a.sp0 (d5 true l v) else Nat.land a.spN (d5 true l v))+AA) ((bif pb then Nat.land b.sp0 (d5 true l v) else Nat.land b.spN (d5 true l v))+AA)=true) : Ht NN m T true S a.s b.s:=by
 obtain⟨⟨s,f,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=x4 hh
 have h:∀ i,(bif pa then Nat.land a.sp0 (d5 true l v) else Nat.land a.spN (d5 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases pa with
  | true=>exact(X.lg i (c8 d.rep e (d.spok a e) hi).1).2
  | false=>exact(X.lg i (c9 d.rep e (d.spok a e) hi).1).2
 have n:∀ i,(bif pb then Nat.land b.sp0 (d5 true l v) else Nat.land b.spN (d5 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases pb with
  | true=>exact(X.lg i (c8 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (c9 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨i1,a1,a2,a3⟩:=b6 k3 h f x1;obtain⟨i2,b1,b2,b3⟩:=b6 k3 n f x2;obtain⟨j1,c1,c2,c3⟩:=b6 k4 h hs2 y1;obtain⟨j2,d1,d2,d3⟩:=b6 k4 n hs2 y2
 have qa:∀ {i},(bif pa then Nat.land a.sp0 (d5 true l v) else Nat.land a.spN (d5 true l v)).testBit i=true ->
   l.testBit i=true∧Uq NN true S a.s i∧a.s.testBit i=pa:=by
  intro i hi;cases pa with
  | true=>obtain⟨l1,u1,p1,_⟩:=c8 d.rep e (d.spok a e) hi;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=c9 d.rep e (d.spok a e) hi;exact⟨l1,u1,p1⟩
 have qb:∀ {i},(bif pb then Nat.land b.sp0 (d5 true l v) else Nat.land b.spN (d5 true l v)).testBit i=true ->
   l.testBit i=true∧Uq NN true S b.s i∧b.s.testBit i=pb:=by
  intro i hi;cases pb with
  | true=>obtain⟨l1,u1,p1,_⟩:=c8 d.rep hb (d.spok b hb) hi;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=c9 d.rep hb (d.spok b hb) hi;exact⟨l1,u1,p1⟩
 obtain⟨l1,u1,p1⟩:=qa a3;obtain⟨l2,u2,p2⟩:=qb b3;obtain⟨l3,u3,p3⟩:=qa c3;obtain⟨l4,u4,p4⟩:=qb d3;refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').1 _ _ ⟨s,f,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
omit X in
lemma x5 {f:ℕ}{m:Y ℕ}(h:∀ e∈m,bb f e=false) : b8 (f5 f) (m.map f5)=false :=
 hitsHF_false' λ e he=>by obtain⟨e',he',rfl⟩:=D1.1 he;rw[hitHF_mkHF'];exact h e' he'
omit X in
lemma r9 {l o:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : b7 o v 1=j0 l o v:=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  have hw:=e w (by simp);have d:∀ u∈v,SpOk l u:=λ u hu=>e u (by simp[hu]);have hb:a7 o w=e7 l o w:=m8 hw;rw[m6,C5];change _=(@Bool.rec (λ_=>J) (j0 l o v) true (e7 l o w):J);rw[bR,<-hb]
  cases f:a7 o w
  · simp only[A9,E5,J9];rw[<-ih d,m6]
  · simp only[A8,ite_true,G3,F9];omega
omit X in
lemma gu {o:ℕ}{v:Y W}{m:Y ℕ}(h:v.Pairwise (λ a b => ∀ pa pb:J,bb ((bif pa then Nat.land a.sp0 o else Nat.land a.spN o)+AA) ((bif pb then Nat.land b.sp0 o else Nat.land b.spN o)+AA)=false))(t:∀ f∈m,∀ w∈v,∀ p:J,bb ((bif p then Nat.land w.sp0 o else Nat.land w.spN o)+AA) f=false) : r3 o v (m.map f5)=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[C4] at h
  change(@Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (r3 o v (f5 (Nat.add (Nat.land w.spN o) AA) :: f5 (Nat.add (Nat.land w.sp0 o) AA) :: m.map f5)) true (b8 (f5 (Nat.add (Nat.land w.spN o) AA)) (m.map f5)))
     (r3 o v (f5 (Nat.add (Nat.land w.sp0 o) AA) :: m.map f5)) (Nat.beq (Nat.land w.spN o) 0))
    true (b8 (f5 (Nat.add (Nat.land w.sp0 o) AA)) (m.map f5)))
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) (r3 o v (f5 (Nat.add (Nat.land w.spN o) AA) :: m.map f5)) true (b8 (f5 (Nat.add (Nat.land w.spN o) AA)) (m.map f5)))
    (r3 o v (m.map f5)) (Nat.beq (Nat.land w.spN o) 0))
   (Nat.beq (Nat.land w.sp0 o) 0):J)=false
  have k:b8 (f5 (Nat.add (Nat.land w.sp0 o) AA)) (m.map f5)=false :=x5 λ f hf=>t f hf w (by simp) true
  have n:b8 (f5 (Nat.add (Nat.land w.spN o) AA)) (m.map f5)=false :=x5 λ f hf=>t f hf w (by simp) false
  have d:∀ (p0:J) (m':Y ℕ),
    (∀ f∈m',∀ u∈v,∀ p:J,bb ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false) ->
    ∀ f∈((bif p0 then Nat.land w.sp0 o else Nat.land w.spN o)+AA) :: m',
    ∀ u∈v,∀ p:J,bb ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false:=by
   intro p0 m' hm' f hf u hu p;simp only[B3] at hf
   rcases hf with rfl|hf
   · rw[bc];exact h.1 u hu p0 p
   · exact hm' f hf u hu p
  have e:∀ f∈m,∀ u∈v,∀ p:J,bb ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false :=λ f hf u hu p=>t f hf u (by simp[hu]) p
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0
  · simp only[k,n];exact ih h.2 (d false _ (d true m e))
  · simp only[k];exact ih h.2 (d true m e)
  · simp only[n];exact ih h.2 (d false m e)
  · exact ih h.2 e
omit X in
lemma et (o:ℕ)(v:Y W)(F:ℕ->J)(w:W)(u:Y W)(d:Y BV) : f4 o v F (w :: u) d = @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (@List.rec _ (λ_=>J) (f4 o v F u [g6 o w]) (λ_ _ _=>@Bool.rec (λ_=>J) (f4 o v F u (g6 o w :: d)) false (d9 (g6 o w) d)) d) (f4 o v F u d) (Nat.beq (Nat.land w.spN o) 0)) (f4 o v F u d) (Nat.beq (Nat.land w.sp0 o) 0):=rfl
omit X in
lemma r7 (o:ℕ)(v:Y W)(F:ℕ->J):∀ (u:Y W) (bs:Y BV), t6 ((u.filter (a7 o)).map (g6 o))=false -> (∀ b∈(u.filter (a7 o)).map (g6 o),d9 b bs=false) -> f4 o v F u bs=@List.rec _ (λ_=>J) (j8 o v F) (λ_ t1 _=>@List.rec _ (λ_=>J) (@Bool.rec (λ_=>J) (F 0) false (r3 o v [])) (λ_ _ _=>@Bool.rec (λ_=>J) (F 1) false (r3 o v [])) t1) (((u.filter (a7 o)).map (g6 o)).reverse++bs):=by
 have t:∀ (g:Y BV->J) (b:BV) (bs:Y BV),d9 b bs=false ->
   @List.rec _ (λ_=>J) (g [b])
    (λ_ _ _=>@Bool.rec (λ_=>J) (g (b :: bs)) false (d9 b bs)) bs=g (b :: bs):=by
  intro g b bs h;cases bs with|nil=>rfl|cons _ _=>dsimp only;rw[h]
 intro u;induction u with
 | nil=>intro bs _ _;rfl
 | cons w u ih =>
  intro bs h1 h2;rw[et];rw[C5] at h1 h2⊢
  cases z:Nat.beq (Nat.land w.sp0 o) 0 with
  | true =>
   have f:a7 o w=false:=by unfold a7;rw[z];rfl
   simp only[f,E5,J9] at h1 h2⊢
   exact ih bs h1 h2
  | false =>
   cases h0:Nat.beq (Nat.land w.spN o) 0 with
   | true =>
    have f:a7 o w=false:=by unfold a7;rw[z,h0];rfl
    simp only[f,E5,J9] at h1 h2⊢
    exact ih bs h1 h2
   | false =>
    have f:a7 o w=true:=by unfold a7;rw[z,h0];rfl
    simp only[f,ite_true,B6,List.reverse_cons,H0,List.singleton_append] at h1 h2⊢
    change @Bool.rec (λ_=>J) (t6 ((u.filter (a7 o)).map (g6 o))) true (d9 (g6 o w) ((u.filter (a7 o)).map (g6 o)))=false at h1;rw[bR] at h1
    have n:d9 (g6 o w) ((u.filter (a7 o)).map (g6 o))=false:=by cases hh:d9 (g6 o w) ((u.filter (a7 o)).map (g6 o))<;>simp_all
    have k:t6 ((u.filter (a7 o)).map (g6 o))=false:=by rw[n] at h1;exact h1
    have h3:d9 (g6 o w) bs=false:=h2 (g6 o w) (by simp)
    have d:∀ b∈(u.filter (a7 o)).map (g6 o),d9 b (g6 o w :: bs)=false:=by
     intro b hb;rw[n8,bR,h2 b (by simp[hb])]
     have h5:b5 b (g6 o w)=false:=by
      by_contra hc;rw[E0] at hc;have h4:b5 (g6 o w) b=true:=by rwa[ab]
      have:d9 (g6 o w) ((u.filter (a7 o)).map (g6 o))=true:=by
       clear n k h3 h1 h2;generalize (u.filter (a7 o)).map (g6 o)=ms at hb⊢
       induction ms with
       | nil=>simp at hb
       | cons e m ihm =>
        rw[n8,bR];simp only[B3] at hb
        rcases hb with rfl|hb
        · rw[h4];rfl
        · rw[ihm hb];cases b5 (g6 o w) e<;>rfl
      rw[this] at n;simp at n
     rw[h5];rfl
    rw[t (f4 o v F u) (g6 o w) bs h3];exact ih (g6 o w :: bs) k d
omit X in
lemma yj {i:ℕ}:∀ (xs:Y ℕ) (a b:ℕ),(lx xs a b).testBit i=false -> b.testBit i=false∧(∀ x∈xs,¬(a.testBit i=true∧x.testBit i=true)) ∧ xs.Pairwise (λ x y=>¬(x.testBit i=true∧y.testBit i=true)):=by
 intro xs;induction xs with
 | nil=>intro a b h;exact⟨h,by simp,by simp⟩
 | cons x xs ih =>
  intro a b h;change(lx xs (Nat.lor a x) (Nat.lor b (Nat.land a x))).testBit i=false at h;obtain⟨hb,ha,hp⟩:=ih _ _ h;simp only[no,nl,C7,A3,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at hb;refine⟨hb.1,λ y hy ⟨h1,h2⟩=>?_,C4.2 ⟨λ y hy ⟨h1,h2⟩=>ha y hy ⟨by simp[no,h1],h2⟩,hp⟩⟩;simp only[B3] at hy
  rcases hy with rfl|hy
  · rcases hb.2 with h3|h3<;>simp_all
  · exact ha y hy ⟨by simp[no,h1],h2⟩
omit X in
lemma ml {i:ℕ}:∀ xs:Y ℕ,(mj xs).testBit i=true ↔ ∃ x∈xs,x.testBit i=true:=by
 intro xs;induction xs with
 | nil=>simp[mj]
 | cons x xs ih=>change(Nat.lor x (mj xs)).testBit i=true ↔ _;simp[no,ih]
omit X in
def PP (π:ℕ->Bool)(w:W):Prop:=SpOk l w∧(∀ i,w.c.testBit i=true->(w.sp0|||w.spN).testBit i=true) ∧ ∀ i,l.testBit i=true->e6 NN (π w.s) w.s i=true->w.c.testBit i=true
omit X in
lemma PP.lb {π:ℕ->J}{w:W}(h:PP (l:=l) π w){i:ℕ}(hi:w.c.testBit i=true):l.testBit i=true:=by have:=h.2.1 i hi;simp only[C7,l0 h.1,m4 h.1] at this;revert this;cases l.testBit i<;>simp
lemma uqA {π:ℕ->J}{S:I ℕ}{u:Y W}(t:r4 u S)(f:∀ w∈u,PP (l:=l) π w)
  (hcov:∀ i,Lg NN m T i->∃ w∈S,e6 NN (π w) w i=true) {w:W} (hw:w∈u) {i:ℕ}
  (h:(Nat.land w.c (Nat.xor l (lx (u.map W.c) 0 0))).testBit i=true):l.testBit i=true∧az NN π S w.s i:=by
 simp only[nl,nx,A3,B7,B1] at h;have hl:=(f w hw).lb h.1;have n:(lx (u.map W.c) 0 0).testBit i=false:=by simpa[hl] using h.2
 have k:=F1.1 (yj _ 0 0 n).2.2
 haveI:Std.Symm (λ x y:W=>¬(x.c.testBit i=true∧y.c.testBit i=true)):=⟨λ_ _ h h'=>h ⟨h'.2,h'.1⟩⟩
 have d:∀ {a},a∈u->a.s≠w.s->a.c.testBit i=true->False :=λ ha hab h1=>k.forall ha hw (λ e=>hab (congrArg W.s e)) ⟨h1,h.1⟩
 obtain⟨c,hc,hs⟩:=hcov i (X.lg i hl).1;obtain⟨w',hw',rfl⟩:=t.mem.1 hc;have e:w'.s=w.s:=by by_contra hne;exact d hw' hne ((f w' hw').2.2 i hl hs)
 refine⟨hl,by rw[<-e];exact hs,λ c' hc' hne=>?_⟩;obtain⟨w'',hw'',rfl⟩:=t.mem.1 hc';by_contra h3;rw[E0] at h3;exact d hw'' hne ((f w'' hw'').2.2 i hl h3)
omit X in
lemma z3 {π:ℕ->J}{S:I ℕ}{w:W}{o:ℕ}(d:SpOk l w)(q:∀ i,(Nat.land w.c o).testBit i=true->az NN π S w.s i){b:J}(h:Nat.beq (Nat.land (Nat.land w.c o) (bif b then w.sp0 else w.spN)) 0=false):π w.s=b:=by
 obtain⟨i,hi⟩:=D2 (Nat.ne_of_beq_eq_false h);simp only[nl,A3,B1] at hi;have h1:=m9 (q i (by simp[nl,A3,hi.1.1,hi.1.2])).1;have h2:=hi.2
 cases b<;>simp only[A8,A9,l0 d,m4 d,B1] at h2<;>simp_all
lemma ac6 {π:ℕ->J}{S:I ℕ}{u:Y W}(k:r4 u S)(f:∀ w∈u,PP (l:=l) π w)
  (hcov:∀ i,Lg NN m T i->∃ w∈S,e6 NN (π w) w i=true):∀ u0:Y W,(∀ w∈u0,w∈u) ->
  ∃ u',r0S (Nat.xor l (lx (u.map W.c) 0 0)) u0=some u'∧u'.map W.s=u0.map W.s∧∀ w∈u',PP (l:=l) π w:=by
 intro u0;induction u0 with
 | nil=>intro _;exact⟨[],rfl,rfl,by simp⟩
 | cons w u0 ih =>
  intro hsub;obtain⟨u',h1,h2,h3⟩:=ih λ x hx=>hsub x (by simp[hx]);have hw:=hsub w (by simp);have d:=f w hw;have q:=λ i hi=>(uqA X k f hcov hw (i:=i) hi).2;simp only[r0S] at h1⊢;rw[h1];dsimp only
  have sp:∀ x,PP (l:=l) π {w with c:=x} ↔ (∀ i,x.testBit i=true->(w.sp0|||w.spN).testBit i=true) ∧
    ∀ i,l.testBit i=true->e6 NN (π w.s) w.s i=true->x.testBit i=true :=
   λ x=>⟨λ h=>h.2,λ h=>⟨by cases d.1;constructor<;>assumption,h⟩⟩
  have fx:∀ b:J,π w.s=b->PP (l:=l) π {w with c:=bif b then w.sp0 else w.spN}:=by
   intro b hb;rw[sp];refine⟨λ i hi=>by cases b<;>simp_all[C7],λ i hl hs=>?_⟩
   rw[hb] at hs;revert hs
   cases b<;>simp[e6,l0 d.1,m4 d.1,hl]
  cases h0:Nat.beq (Nat.land (Nat.land w.c (Nat.xor l (lx (u.map W.c) 0 0))) w.sp0) 0 <;>
   cases e:Nat.beq (Nat.land (Nat.land w.c (Nat.xor l (lx (u.map W.c) 0 0))) w.spN) 0
  · have:=(z3 d.1 q (b:=true) h0).symm.trans (z3 d.1 q (b:=false) e);simp at this
  · exact⟨_,rfl,by simp[h2],by simpa using ⟨fx true (z3 d.1 q (b:=true) h0),h3⟩⟩
  · exact⟨_,rfl,by simp[h2],by simpa using ⟨fx false (z3 d.1 q (b:=false) e),h3⟩⟩
  · exact⟨_,rfl,by simp[h2],by simpa using ⟨d,h3⟩⟩
lemma jw {k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){n u2:ℕ}(e:∀ i,n.testBit i=true->l.testBit i=true)(f:∀ i,u2.testBit i=true->l.testBit i=true)(hh:bb (n+AA) (u2+AA)=true) : ∃ i1 i2 j1 j2,n.testBit i1=true∧u2.testBit i2=true∧n.testBit j1=true∧u2.testBit j2=true ∧ (∀ w∈S,w.testBit i1=w.testBit i2)∧∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):=by
 have hu:∀ {u:ℕ},(∀ i,u.testBit i=true->l.testBit i=true)->∀ i,u.testBit i=true->AA.testBit i=true :=λ h i hi=>(X.lg i (h i hi)).2
 obtain⟨⟨s,d,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=x4 hh;obtain⟨i1,a1,a2,a3⟩:=b6 k3 (hu e) d x1;obtain⟨i2,b1,b2,b3⟩:=b6 k3 (hu f) d x2;obtain⟨j1,c1,c2,c3⟩:=b6 k4 (hu e) hs2 y1;obtain⟨j2,d1,d2,d3⟩:=b6 k4 (hu f) hs2 y2;refine⟨i1,i2,j1,j2,a3,b3,c3,d3,λ w hw=>?_,λ w hw=>?_⟩<;>obtain⟨w',hw',rfl⟩:=hs.rep.mem.1 hw
 · exact(hs.good w' hw').1 _ _ ⟨s,d,a1,a2,b1,b2⟩ (e _ a3) (f _ b3)
 · exact(hs.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ (e _ c3) (f _ d3)
omit X in
lemma gk {o:ℕ}{v:Y W}{m:Y ℕ}(d:v.Pairwise (λ a b=>bb ((b.c&&&o)+AA) ((a.c&&&o)+AA)=false))(e:∀ f∈m,∀ w∈v,bb f ((w.c&&&o)+AA)=false):gj o v m=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[C4] at d
  change @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (gj o v (Nat.add (Nat.land w.c o) AA :: m)) true
   (xt (Nat.add (Nat.land w.c o) AA) m)) (gj o v m) (Nat.beq (Nat.land w.c o) 0)=false
  cases Nat.beq (Nat.land w.c o) 0
  · rw[ik (λ f hf=>by rw[bc];exact e f hf w (by simp))]
    exact ih d.2 (λ f hf u hu=>by
     simp only[B3] at hf
     rcases hf with rfl|hf
     · rw[bc];exact d.1 u hu
     · exact e f hf u (by simp[hu]))
  · exact ih d.2 (λ f hf u hu=>e f hf u (by simp[hu]))
omit X in
lemma ad5 {f:W->J}:∀ {u:Y W},(∀ w∈u,f w=false) -> @List.rec _ (λ_=>J) false (λ w _ ih=>@Bool.rec (λ_=>J) ih true (f w)) u=false
 | [],_=>rfl
 | w :: u,h=>by
  change @Bool.rec (λ_=>J) _ true (f w)=false;rw[h w (by simp)];exact ad5 (λ x hx=>h x (by simp[hx]))
omit X in
lemma bm {o i:ℕ}:∀ {u:Y W},(it o u).testBit i=true -> ∃ w∈u,Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0=false∧(Nat.land w.c o).testBit i=true
 | [],h=>by simp[it] at h
 | w :: u,h=>by
  change(@Bool.rec (λ_=>Nat) (Nat.lor (Nat.land w.c o) (it o u)) (it o u)
   (Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0)).testBit i=true at h
  cases hb:Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0<;>rw[hb] at h
  · simp only[no,C7,D9] at h
    rcases h with h|h
    · exact⟨w,by simp,hb,h⟩
    · obtain⟨x,hx,h'⟩:=bm h;exact⟨x,by simp[hx],h'⟩
  · obtain⟨x,hx,h'⟩:=bm h;exact⟨x,by simp[hx],h'⟩
lemma am5 {t k k' z:ℕ}{v:Y W}{S:I ℕ}(f:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k)(hn:v.length+t=k+1)(q6:pos' t=true):r0G l t 4 (il v)=false:=by
 have q5:=hm.size;have h6:=f.rep.card;obtain⟨π,d,e,-,q0⟩:=di (N:=NN) hm.1 hm.2 (by have:=hm.1.pos;omega)
 have h5:∀ u:Y W,r4 u S->(∀ w∈u,PP (l:=l) π w)->∀ last (kk:Y W->J),
   (∀ u',r4 u' S->(∀ w∈u',PP (l:=l) π w)->kk u'=false)->r0F l t u last kk=false:=by
  intro u hr hp last kk hkk;have q:=λ{w} (hw:w∈u) {i} (hi:_)=>uqA X hr hp d hw (i:=i) hi
  have hc:Nat.beq (mj (u.map W.c)) l=true:=by
   rw[G6];apply A7;intro i;rw[Bool.eq_iff_iff,ml];refine⟨λ⟨x,hx,h⟩=>?_,λ h=>?_⟩
   · obtain⟨w,hw,rfl⟩:=D1.1 hx;exact(hp w hw).lb h
   · obtain⟨c,hc,f⟩:=d i (X.lg i h).1;obtain⟨w,hw,rfl⟩:=hr.mem.1 hc;exact⟨w.c,C2 hw,(hp w hw).2.2 i h f⟩
  obtain⟨u',h1,h2,h3⟩:=ac6 X hr hp d u (λ_ h=>h);have h8:r4 u' S:=by unfold r4;rw[h2];exact hr
  have h7:=F1.1 hr.1
  have hR:gj (Nat.xor l (lx (u.map W.c) 0 0)) u []=false:=by
   refine gk (h7.imp_of_mem λ{a b} ha hb hab=>?_) (by simp);by_contra hh;rw[E0] at hh;obtain⟨i1,i2,j1,j2,e1,e2,e3,e4,r1,r2⟩:=jw X f (λ i h=>(q hb h).1) (λ i h=>(q ha h).1) hh
   exact e (X.lg _ (q hb e1).1).1 (X.lg _ (q ha e2).1).1 (X.lg _ (q hb e3).1).1 (X.lg _ (q ha e4).1).1
    (hr.mem.2 ⟨b,hb,rfl⟩) (hr.mem.2 ⟨a,ha,rfl⟩) (C1 hab) r1 r2 (q hb e1).2 (q ha e2).2 (q hb e3).2 (q ha e4).2
  have hN:Nat.beq t 1=true->ac3 (Nat.xor l (lx (u.map W.c) 0 0)) u=false:=by
   intro h1t;unfold ac3;dsimp only
   cases q4:Nat.beq (it (Nat.xor l (lx (u.map W.c) 0 0)) u) 0
   · refine ad5 (λ w hw=>?_);by_contra hcon;rw[E0,B1,F3] at hcon
     have hb:∀ {i},(it (Nat.xor l (lx (u.map W.c) 0 0)) u).testBit i=true->∃ x∈u,π x.s=false∧(l.testBit i=true∧az NN π S x.s i):=by intro i h;obtain⟨x,hx,hn,hi⟩:=bm h;exact⟨x,hx,z3 (hp x hx).1 (λ j hj=>(q hx hj).2) (b:=false) hn,q hx hi⟩
     obtain⟨i1,i2,j1,j2,e1,e2,e3,e4,r1,r2⟩:=jw X f (λ i h=>let ⟨_,_,_,h'⟩:=hb h;h'.1) (λ i h=>(q hw h).1) hcon.2;obtain⟨x1,q2,p1,l1,u1⟩:=hb e1;obtain⟨x2,q3,p2,l2,u2⟩:=hb e3
     exact q0 (A2 h1t) (X.lg _ (q hw e2).1).1 (X.lg _ l1).1 (X.lg _ (q hw e4).1).1 (X.lg _ l2).1 (hr.mem.2 ⟨w,hw,rfl⟩)
      (hr.mem.2 ⟨x1,q2,rfl⟩) (hr.mem.2 ⟨x2,q3,rfl⟩) (z3 (hp w hw).1 (λ j hj=>(q hw hj).2) (b:=true) hcon.1) p1 p2
      (λ x hx=>(r1 x hx).symm) (λ x hx=>(r2 x hx).symm) (q hw e2).2 u1 (q hw e4).2 u2
   · rfl
  unfold r0F;dsimp only;rw[hc,h1];dsimp only;rw[hkk u' h8 h3,hR]
  cases h:Nat.beq t 1
  · cases (last||Nat.beq (ln u') (ln u))<;>rfl
  · rw[hN h];cases (last||Nat.beq (ln u') (ln u))<;>rfl
 have h4:∀ w∈il v,PP (l:=l) π w:=by
  intro w hw;obtain⟨w0,q1,rfl⟩:=D1.1 hw;have h0:=f.spok w0 q1;refine⟨by cases h0;constructor<;>assumption,λ i h=>h,λ i hl hsp=>?_⟩
  have:=d4 hsp;dsimp only at this⊢
  simp only[a6,A8] at this;rw[no,C7,l0 h0,m4 h0,hl];revert this
  cases w0.s.testBit i<;>cases w0.s.testBit (NN+i)<;>simp
 have h9:r4 (il v) S:=by unfold r4 il;rw[List.map_map];exact f.rep
 have kG:∀ n u,r4 u S->(∀ w∈u,PP (l:=l) π w)->r0G l t n u=false:=by
  intro n;induction n with
  | zero=>intro u hr hp;exact h5 u hr hp true _ (λ_ _ _=>rfl)
  | succ n ih=>intro u hr hp;exact h5 u hr hp false _ ih
 exact kG 4 _ h9 h4
lemma l6 {k k' t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k) : ∃ y,(∀ F:ℕ->ℕ->ℕ->J,es t l (k+1 - t) v.length v F=F (d5 (pos' t) l v) (f6 (pos' t) v) y)∧(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):=by
 have hsz:=hm.size;have hcard:=hs.rep.card;let d:=pos' t;let o:=d5 d l v;let v':=v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0));let F0:W->HF:=λ w=>f5 (ad d l o w);have n:v'.Sublist v:=E2
 have a1:∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k'+1∧(∀ a∈S,f a≤ x) ∧
   v'.Pairwise (λ a b=>c5 (F0 a) (F0 b)=true->f a.s≠f b.s):=by
  obtain⟨x,f,q1,q2,q3⟩:=ev (N:=NN) (e:=d) hm.1 hm.2 (by
   rcases J4 t with h|h;exact A6 h;exact A5 (by simp[d,pos',h]))
  have c2:v.Pairwise (λ a b=>a.s≠b.s):=F1.1 hs.rep.1;refine⟨x,f,q1,q2,(c2.sublist n).imp_of_mem λ{a b} ha hb hab hh=>?_⟩;rw[hitHF_mkHF'] at hh;exact q3 a.s (hs.rep.mem.2 ⟨a,n.subset ha,rfl⟩) b.s (hs.rep.mem.2 ⟨b,n.subset hb,rfl⟩) hab (si X hs (n.subset ha) (n.subset hb) hh)
 let o1:=d5 true l v;let vb:=v.filter (a7 o1);let FB:W->BV:=g6 o1;have h0:vb.Sublist v:=E2
 have q7:t=1->∃ (x:ℕ) (f:ℕ->ℕ),S.card+x=k'∧(∀ w∈vb,f w.s< x) ∧
   vb.Pairwise (λ a b=>b5 (FB a) (FB b)=true->f a.s≠f b.s):=by
  rintro rfl;obtain⟨x,f,q1,q2,q3⟩:=zd (N:=NN) hm.1 hm.2;have c2:v.Pairwise (λ a b=>a.s≠b.s):=F1.1 hs.rep.1;refine⟨x,f,q1,λ w hw=>?_,(c2.sublist h0).imp_of_mem λ{a b} ha hb hab hc=>?_⟩
  · have hwv:=h0.subset hw;have hwb:a7 o1 w=true:=(D0.1 hw).2;exact q2 w.s (hs.rep.mem.2 ⟨w,hwv,rfl⟩) (n9 X hs hwv hwb)
  · have x2:=h0.subset ha;have y1:=h0.subset hb
    exact q3 a.s (hs.rep.mem.2 ⟨a,x2,rfl⟩) b.s (hs.rep.mem.2 ⟨b,y1,rfl⟩) hab
     (n9 X hs x2 (D0.1 ha).2) (n9 X hs y1 (D0.1 hb).2)
     (fd X hs x2 y1 hc)
 have q8:=e5 X hs hm hk;simp only[e9,bR,du hs.spok] at q8;have v2:Nat.ble v.length (k+1 - t)=true:=by cases h:Nat.ble v.length (k+1 - t)<;>simp_all
 have v3:Nat.beq (cov (pos' t) l v) l=true:=by rw[v2] at q8;simpa using q8
 have e:∀ F:ℕ->J,lq t l d (k+1 - t) v.length o v F =
   bif Nat.beq v.length (k+1 - t) then (bif pos' t then (bif (b7 o v 1||r0G l t 4 (il v)) then false else F 0) else (bif w3 (pos' t) o v [] then false else F 0)) else
   (bif Nat.beq (v.length+1) (k+1 - t) then
    (bif Nat.beq t 1 then f4 o v F v [] else ce d o v F) else
   (bif Nat.beq (v.length+2) (k+1 - t) then
    (bif Nat.ble 3 v.length then
     (bif (bif Nat.beq t 1 then (bif b7 o v 3 then (bif gx (e8 o v) [] then false else true) else false) else false) then false else
      (bif Nat.ble 4 v.length then (bif mg (v'.map F0) then false else F 0) else F 0))
    else F 0) else
   (bif Nat.beq (v.length+3) (k+1 - t) then
    (bif Nat.ble 4 v.length then
     (bif (bif Nat.beq t 1 then (bif b7 o v 4 then ew (e8 o v) else false) else false) then false else
      (bif Nat.ble 5 v.length then (bif mh (v'.map F0) then false else F 0) else F 0))
    else F 0) else
   (bif Nat.beq (v.length+4) (k+1 - t) then (bif Nat.ble 6 v.length then (bif tk (v'.map F0) then false else F 0) else F 0) else F 0)))):=by
  intro F;unfold lq;simp only[ae hs.spok,bR];dsimp only[d,v',F0];all_goals (cases pos' t<;>cases b7 o v 1<;>try rfl)
 have etst:∀ F:ℕ->ℕ->ℕ->J,es t l (k+1 - t) v.length v F=lq t l d (k+1 - t) v.length o v (F o (f6 d v)):=by
  intro F;have hpe:pos t=pos' t:=by cases t<;>simp[pos,pos']
  unfold es;dsimp only;rw[bR,v2,A8,hpe]
  cases g2:pos' t
  · dsimp only[d,o,f6];rw[g2];rw[ia hs.spok,show Nat.lor 0 (cov false l v)=cov false l v from Nat.zero_or _];have y2:Nat.beq (cov false l v) l=true:=by rwa[g2] at v3
    rw[y2];rfl
  · dsimp only[d,o,f6];rw[g2];rw[ib hs.spok,show Nat.lor 0 (cov true l v)=cov true l v from Nat.zero_or _];have y2:Nat.beq (cov true l v) l=true:=by rwa[g2] at v3
    rw[y2];rfl
 suffices ∃ y,(∀ F:ℕ->J,lq t l d (k+1 - t) v.length o v F=F y)∧(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)) by
  obtain⟨y,hy,hk'⟩:=this;exact⟨y,λ F=>(etst F).trans (hy (F o (f6 d v))),hk'⟩
 cases h1:Nat.beq v.length (k+1 - t) with
 | true =>
  have h1':=A2 h1;have hr:=ye X hs hm hk (by omega)
  have hb:pos' t=true->(b7 o v 1||r0G l t 4 (il v))=false:=λ q5=>by
   have q:b7 o v 1=false:=by rw[r9 hs.spok];exact dl X hs hm hk (by omega) q5
   rw[q,am5 X hs hm hk (by omega) q5];rfl
  exact⟨0,λ F=>by rw[e,h1,hr];cases q5:pos' t;rfl;rw[hb q5];rfl,A5 rfl⟩
 | false =>
  cases h2:Nat.beq (v.length+1) (k+1 - t) with
  | true =>
   have h2':=A2 h2
   have a2:∃ y,(∀ F:ℕ->J,ce d o v F=F y) ∧
     (y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):=by
    have a3:∀ F:ℕ->J,ce d o v F =
      (bif t5 (v'.map F0) then (bif (pos' t&&b7 o v 2) then F 1 else F 0) else
       (λ r=>bif Nat.beq r 0 then false else bif Nat.beq r 1 then (bif (pos' t&&b7 o v 2) then F 1 else F 0) else F 1) (cp (v'.map F0) [])):=by
     intro F;unfold ce;simp only[ae hs.spok,bR];dsimp only[d,v',F0];cases pos' t<;>cases b7 o v 2<;>rfl
    cases q4:t5 (v'.map F0) with
    | true =>
     cases hg:(pos' t&&b7 o v 2) with
     | false=>exact⟨0,λ F=>by rw[a3,q4,hg];rfl,A5 rfl⟩
     | true =>
      obtain⟨q5,x1⟩:pos' t=true∧b7 o v 2=true:=by simpa using hg
      exact⟨1,λ F=>by rw[a3,q4,hg];rfl,A6 ⟨rfl,by omega,y6 X hs hm (by omega) q5 (i5 hs.spok x1)⟩⟩
    | false =>
     obtain⟨x,f,q1,q2,q3⟩:=a1
     have c3:v'.Pairwise (λ a b=>c5 (F0 b) (F0 a)=true->f b.s≠f a.s) :=q3.imp λ h hh=>C1 (h (by rwa[m0]))
     have hnd':(v'++[]).Nodup:=by simpa using hs.rep.nodup.sublist n
     obtain⟨cs,z0,q0⟩:=gy (F0:=F0) (col:=f) v' [] [] (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega)
      ⟨[],List.Forall₂.nil,List.nodup_nil,by simp⟩ hnd' (by simp) c3
     cases u4:g3 cs false with
     | true =>
      cases hg:(pos' t&&b7 o v 2) with
      | false=>exact⟨0,λ F=>by rw[a3,q4,q0,u4,hg];rfl,A5 rfl⟩
      | true =>
       obtain⟨q5,x1⟩:pos' t=true∧b7 o v 2=true:=by simpa using hg
       exact⟨1,λ F=>by rw[a3,q4,q0,u4,hg];rfl,A6 ⟨rfl,by omega,y6 X hs hm (by omega) q5 (i5 hs.spok x1)⟩⟩
     | false =>
      refine⟨1,λ F=>by rw[a3,q4,q0,u4];rfl,A6 ⟨rfl,by omega,ss hm (by omega) λ a ha=>?_⟩⟩
      obtain⟨wa,hwa,rfl⟩:=hs.rep.mem.1 ha;obtain⟨ws,hcw,hndws,hrws⟩:=z0;obtain⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=ai cs ws false wa hcw hndws hrws (by simp) u4;have u2:p∈v:=n.subset (by simpa using hp);have u3:q∈v:=n.subset (by simpa using hq)
      exact⟨p.s,q.s,hs.rep.mem.2 ⟨p,u2,rfl⟩,hs.rep.mem.2 ⟨q,u3,rfl⟩,
       λ eq=>hpq (hs.rep.inj u2 u3 eq),λ eq=>hpw (hs.rep.inj u2 hwa eq),
       λ eq=>hqw (hs.rep.inj u3 hwa eq),si X hs u2 u3 (by rwa[hitHF_mkHF'] at hh)⟩
   cases h9:Nat.beq t 1 with
   | false =>obtain⟨y,f2,hy⟩:=a2;exact⟨y,λ F=>by rw[e,h1,h2,h9];exact f2 F,hy⟩
   | true =>
    have h6:t=1:=A2 h9;have z1:d=true:=by dsimp only[d];rw[h6];rfl
    have h7:o=o1:=by dsimp only[o,o1];rw[z1]
    cases q6:vb with
    | nil =>
     obtain⟨y,f2,hy⟩:=a2;rw[z1] at f2;have hhb2:b7 o v 2=false:=by rw[h7,m6];change decide (2≤ vb.length)=false;rw[q6];rfl
     have u1:∀ F:ℕ->J,j8 o v F=ce true o v F:=λ F=>by
      unfold j8 ce;rw[hhb2]
     have c0:∀ F:ℕ->J,f4 o v F v []=j8 o v F:=λ F=>by
      rw[h7];have:=r7 o1 v F v [] (by change t6 (vb.map FB)=false;rw[q6];rfl) (λ_ _=>rfl);change f4 o1 v F v []=@List.rec _ (λ_=>J) (j8 o1 v F) _ ((vb.map FB).reverse++[]) at this;rw[q6] at this;exact this
     exact⟨y,λ F=>by rw[e,h1,h2,h9];change f4 o v F v []=_;rw[c0 F,u1 F];exact f2 F,hy⟩
    | cons w0 wr =>
     have hw0:w0∈vb:=by rw[q6];simp
     have f0:w0∈v:=h0.subset hw0;have a4:th NN m T S w0.s:=n9 X hs f0 (D0.1 hw0).2
     have z2:S.card+1=k':=by
      by_contra hne;have v1:S.card+t=k'+1:=by omega
      obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=a4;have v4:=dh hm.1 hm.2 v1 li lj (hs.rep.mem.2 ⟨w0,f0,rfl⟩) ui uj;rw[pi,pj] at v4;simp at v4
     have w2:r3 o v []=false:=by
      rw[h7];have c2:v.Pairwise (λ a b=>a.s≠b.s):=F1.1 hs.rep.1;refine gu (m:=[]) ?_ (by simp);refine c2.imp_of_mem λ{a b} ha hb hab pa pb=>?_;by_contra hh;rw[E0] at hh;subst h6
      exact lu hm.1 hm.2 z2 (hs.rep.mem.2 ⟨w0,f0,rfl⟩) a4
       (hs.rep.mem.2 ⟨a,ha,rfl⟩) (hs.rep.mem.2 ⟨b,hb,rfl⟩) hab (kt X hs ha hb hh)
     cases wr with
     | nil =>
      have c0:∀ F:ℕ->J,f4 o v F v []=@Bool.rec (λ_=>J) (F 0) false (r3 o v []):=λ F=>by
       rw[h7];have:=r7 o1 v F v [] (by change t6 (vb.map FB)=false;rw[q6];rfl) (λ_ _=>rfl);change f4 o1 v F v []=@List.rec _ (λ_=>J) _ _ ((vb.map FB).reverse++[]) at this;rw[q6] at this;exact this
      exact⟨0,λ F=>by rw[e,h1,h2,h9];change f4 o v F v []=_;rw[c0 F,w2],A5 rfl⟩
     | cons w1 wr' =>
      obtain⟨x,f,q1,q2,q3⟩:=q7 h6;have hEB:t6 (vb.map FB)=false:=cn (col:=f) (λ w hw=>by have:=q2 w hw;omega) q3
      have c0:∀ F:ℕ->J,f4 o v F v []=@Bool.rec (λ_=>J) (F 1) false (r3 o v []):=λ F=>by
       rw[h7];have:=r7 o1 v F v [] hEB (λ_ _=>rfl);change f4 o1 v F v []=@List.rec _ (λ_=>J) _ _ ((vb.map FB).reverse++[]) at this;have h8:2≤ ((vb.map FB).reverse++[]).length:=by simp[q6]
       rcases c4:(vb.map FB).reverse++[] with _|⟨b0,_|⟨b1,br⟩⟩
       · rw[c4] at h8;simp at h8
       · rw[c4] at h8;simp at h8
       · rw[c4] at this;exact this
      have hb2:b7 o v 2=true:=by rw[h7,m6,F9];change 2≤ vb.length;rw[q6];simp
      have h2bp:f3 l (d5 (pos' t) l v) v false=true :=i5 hs.spok hb2
      exact⟨1,λ F=>by rw[e,h1,h2,h9];change f4 o v F v []=_;rw[c0 F,w2],
       A6 ⟨rfl,by omega,y6 X hs hm (by omega) z1 h2bp⟩⟩
  | false =>
   cases h3:Nat.beq (v.length+2) (k+1 - t) with
   | true =>
    have h3':=A2 h3;obtain⟨x,f,q1,q2,q3⟩:=a1;have c1:mg (v'.map F0)=false:=ez (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
    have hv3r2:(bif Nat.beq t 1 then (bif b7 o v 3 then (bif gx (e8 o v) [] then false else true) else false) else false)=false:=by
     cases h9:Nat.beq t 1 with
     | false=>rfl
     | true =>
      have h6:=A2 h9;have h7:o=o1:=by dsimp only[o,o1,d];rw[h6];rfl
      obtain⟨xB,fB,b1,b2,b3⟩:=q7 h6
      have q0:gx (e8 o v) []=true:=by rw[h7,z7];exact me (col:=fB) (λ w hw=>by have:=b2 w hw;omega) b3
      simp[q0]
    exact⟨0,λ F=>by rw[e,h1,h2,h3,hv3r2];cases Nat.ble 3 v.length<;>cases Nat.ble 4 v.length<;>simp[c1],A5 rfl⟩
   | false =>
    cases h4:Nat.beq (v.length+3) (k+1 - t) with
    | true =>
     have h4':=A2 h4;obtain⟨x,f,q1,q2,q3⟩:=a1;have c1:mh (v'.map F0)=false:=fb (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
     have hv3r3:(bif Nat.beq t 1 then (bif b7 o v 4 then ew (e8 o v) else false) else false)=false:=by
      cases h9:Nat.beq t 1 with
      | false=>rfl
      | true =>
       have h6:=A2 h9;have h7:o=o1:=by dsimp only[o,o1,d];rw[h6];rfl
       obtain⟨xB,fB,b1,b2,b3⟩:=q7 h6
       have hclB:ew (e8 o v)=false:=by rw[h7,z7];exact kn (col:=fB) (λ w hw=>by have:=b2 w hw;omega) b3
       simp[hclB]
     exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,hv3r3];cases Nat.ble 4 v.length<;>cases Nat.ble 5 v.length<;>simp[c1],A5 rfl⟩
    | false =>
     cases h5:Nat.beq (v.length+4) (k+1 - t) with
     | true =>
      have h5':=A2 h5;obtain⟨x,f,q1,q2,q3⟩:=a1;have c1:tk (v'.map F0)=false:=mi (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
      exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,h5];cases Nat.ble 6 v.length<;>simp[c1],A5 rfl⟩
     | false=>exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,h5];rfl,A5 rfl⟩
lemma ad9 {t k k' z:ℕ}{v:Y W}{S:I ℕ}{b:J}(n:StOk P T l k t z v S)(hl:Live R m T k' t S)(h:cv (pos' t) l v b=false):b=false:=by
 have e:Nat.beq (cov (pos' t) l v) l=true:=by
  rw[G6];apply A7;intro i
  cases d:l.testBit i with
  | false =>by_contra hc;obtain⟨w,_,hw⟩:=(j9 _ _ _ _).1 (by simpa using hc);rw[b4,d] at hw;simp at hw
  | true =>rw[j9];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i d;obtain⟨w,hw,f⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=n.rep.mem.1 hw;exact⟨w',hw',by rw[b4,d,f];rfl⟩
 simp only[cv,bR,du n.spok,e,cond_true] at h
 cases hp:pos' t<;>rw[hp] at h<;>simpa using h
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma kp {d':J}{k' t:ℕ}{v:Y W}{S S':I ℕ}{a c:W}(h:r4 v S)(f:∀ w∈v,SpOk l w)(hb:Bi R d' a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(q0:a.s∉S')(q1:c.s∉S') : cl (pos' t) (f6 (pos' t) v) a c=true:=by
 cases c0:pos' t with
 | false=>rfl
 | true =>
  unfold cl f6;simp only[A8,B1,G6]
  have h8:∀ {x y:W},x∈v->y∈v->x.s≠y.s->x.s∉S'->y.s∉S' ->
    Bi R d' x.s y.s S S'->Nat.land (Nat.land x.sp0 (s7 v 0 0 0)) y.spN=0:=by
   intro x y hx hy hxy hnx hny hbi;apply A7;intro i;simp only[F4]
   cases h1:(Nat.land (Nat.land x.sp0 (s7 v 0 0 0)) y.spN).testBit i
   · rfl
   · exfalso;simp only[nl,A3,B1] at h1;obtain⟨⟨b3,b0⟩,hyN⟩:=h1;have h4:=(l0 (f x hx) i).symm.trans b3;have h5:=(m4 (f y hy) i).symm.trans hyN;simp only[B1,F3] at h4 h5;obtain⟨⟨h0,q4⟩,hx2⟩:=h4;obtain⟨⟨_,q6⟩,hy2⟩:=h5;have h9:=yi b0;obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i h0;obtain⟨z,hz,a4⟩:=hl.cov m1 m2 t1 t2;have n:a6 NN true z i=true:=n0 _ a4;have q7:=hbi.sub.2.2 hz;simp only[A4] at q7
     rcases q7 with rfl|hzS
     · simp only[a6,A8,a9,q4,hx2,q6,hy2] at n
       cases d'<;>simp at n
     · obtain⟨w,q3,h7⟩:=h.mem.1 hzS;have b1:w≠x:=λ e=>hnx (by rw[<-e,h7];exact hz);have b2:w≠y:=λ e=>hny (by rw[<-e,h7];exact hz);have q5:x≠y:=λ e=>hxy (congrArg W.s e)
       have k:∀ u∈v,u.sp1.testBit i=(l.testBit i&&a6 NN true u.s i):=λ u hu=>by
        change(lm true u).testBit i=_;rw[cd (d:=true) (f u hu),b4]
       have a1:x∈v.filter (λ u=>u.sp1.testBit i):=D0.2 ⟨hx,by rw[k x hx,h0,a6,A8,q4,hx2];rfl⟩;have a2:y∈v.filter (λ u=>u.sp1.testBit i):=D0.2 ⟨hy,by rw[k y hy,h0,a6,A8,q6,hy2];rfl⟩;have q8:w∈v.filter (λ u=>u.sp1.testBit i):=D0.2 ⟨q3,by rw[k w q3,h0,h7,n];rfl⟩;have a3:(v.filter (λ u=>u.sp1.testBit i)).Nodup:=h.nodup.sublist E2
       classical
       have q2:({x,y,w}:I W)⊆(v.filter (λ u=>u.sp1.testBit i)).toFinset:=by
        intro u hu;simp only[A4,Finset.mem_singleton,F2] at hu⊢
        rcases hu with rfl|rfl|rfl;exacts [a1,a2,q8]
       have h3:=G1 q2;rw[J1 a3,h9] at h3;rw[A1 (by simp[q5,C1 b1]),A1 (by simp[C1 b2]),Finset.card_singleton] at h3;omega
  refine⟨h8 ha hc hb.1 q0 q1 hb,?_⟩;have h2:=h8 hc ha (C1 hb.1) q1 q0 hb.symm
  have h6:Nat.land (Nat.land a.spN (s7 v 0 0 0)) c.sp0=Nat.land (Nat.land c.sp0 (s7 v 0 0 0)) a.spN:=by simp only[nl];rw[E4 a.spN,E7,E4 _ c.sp0,<-E7,E4 c.sp0]
  rw[h6];exact h2
lemma n7 {a4:J}{f2:ℕ}{f:ℕ->ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{a c:W}{d':J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(u1:S'.card≤ e)(hb:Bi R d' a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(q7:a4=true->f2< (a0 d' a c).s)(hp:v6 a4 f2 d f m g e n z v (w5 d l (d5 d l v) (f6 d v) a) (w5 d l (d5 d l v) (f6 d v) c)=false) : ∃ z' r,f r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=a0 d' a c∨w∈v:=by
 subst hd hn;have c2:=hb.min hl hm.2;have g2:=hl.pos;have b0:=hb.fresh hl hm.2
 have h0:∀ w∈v,w.s≠(a0 d' a c).s:=λ w hw e=>b0 (by
  rw[<-p9,<-e];exact a8 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have q8:(a0 d' a c).s≠0:=λ e=>b0 (by rw[<-p9,e];simp[C]);have a1:(a0 d' a c).s≠m:=λ e=>b0 (by rw[<-p9,e];simp[C]);obtain⟨r0,f0,q5⟩:=bf (a0 d' a c) v h0
 have h9:(r0.map W.s).Nodup:=by refine(f0.map W.s).nodup_iff.2 ?_;simp only[B6,B8,D1,not_exists,not_and];exact⟨λ w hw=>h0 w hw,hs.rep.1⟩
 obtain⟨s1,s2,s3,s4⟩:=ll h0 f0 hs.rep.1 ha hc hb.1;generalize hoa:Nat.beq (t7 (pos' t) d' l (d5 (pos' t) l v) a c) 0=da;generalize hoc:Nat.beq (t7 (pos' t) d' l (d5 (pos' t) l v) c a) 0=dc
 have a2:∀ {x y:W},(∀ i,(Nat.land (sp (pos' t) l x.s) (d5 (pos' t) l v)).testBit i=true->bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) ->
   t7 (pos' t) d' l (d5 (pos' t) l v) x y=0:=by
  intro x y hu;unfold t7;generalize Nat.land (sp (pos' t) l x.s) (d5 (pos' t) l v)=u at *
  cases d'
  · simp only[A9,nl,nx] at hu⊢
    apply A7;intro i;have:=hu i;rw[B7,A3];cases h1:u.testBit i<;>simp_all
  · simp only[A8,nl,lw] at hu⊢
    apply A7;intro i;have:=hu i;rw[A3,C8];cases h1:u.testBit i<;>simp_all
 have fa:a.s∉S'->da=true:=λ h=>by
  rw[<-hoa,a2 λ i hi=>jm X hs.rep hb hl ha h hi];rfl
 have fc:c.s∉S'->dc=true:=λ h=>by
  rw[<-hoc,a2 λ i hi=>jm X hs.rep hb.symm hl hc h hi];rfl
 have u3:2≤ v.length:=by
  rw[<-hs.rep.card]
  have:({a.s,c.s}:I ℕ)⊆S:=by intro x hx;simp at hx;rcases hx with rfl|rfl;exacts [hb.sub.1,hb.sub.2.1]
  have h2:=G1 this;rwa[Finset.card_pair hb.1] at h2
 have u2:Nat.pred v.length+1=v.length:=by simp[Nat.pred_eq_sub_one];omega
 have q6:∀ {ka kc:J} {r:Y W},ka=decide (a.s∈S')->kc=decide (c.s∈S')->Shape (a0 d' a c) a c v ka kc r ->
   r.length=S'.card∧StOk P T l k t (z+(a.c&&&c.c) - (a0 d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
   ∀ w∈r,w=a0 d' a c∨w∈v:=by
  intro ka kc r h1 h2 h3;have:=(eu X hs hm hk hb hl ha hc h1 h2 h3).1;exact⟨this.rep.card.symm,this,λ w hw=>h3.mem hw⟩
 have b2:∀ {n' z':ℕ} {r:Y W} {mk:(Y W->J)->J},n'=r.length->(∀ h,mk h=h r)->StOk P T l k t z' r S'->(∀ w∈r,w=a0 d' a c∨w∈v) ->
   b9 f g n' mk z'=false->∃ z' r,f r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=a0 d' a c∨w∈v :=
  λ{n' z' r mk} hn' h1 h2 h3 h4=>⟨z',r,hn' ▸ g9 X h1 h2 c2 hk h4,h2,h3⟩
 have h6:(a0 d' a c).s≠a.s:=(h0 a ha).symm;have h7:(a0 d' a c).s≠c.s:=(h0 c hc).symm
 by_cases q1:a.s∈S'<;>by_cases q2:c.s∈S'
 · obtain⟨c1,c3,c4⟩:=q6 (by simp[q1]) (by simp[q2]) s4;have h5:=s4.len;simp at h5;have h8:=(eu X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s4).2;have b1:Nat.beq (Nat.land (z+(a.c&&&c.c) - (a0 d' a c).c - a.c) g) g=true:=by simpa using h8 false true (λ_=>rfl) (λ h=>by simp at h)
   have q0:=(k9 (hs.spok a ha) (hs.spok c hc) hs.rep.1 h0 hp q7 q8 a1 h6 h7 (by rw[hoa,hoc];exact h8 da dc (λ_=>rfl) (λ_=>rfl)) q5 (λ h=>by omega) (λ h=>by omega)).2 (by omega)
   exact b2 (by omega) (λ_=>rfl) c3 c4 ((p5 q0).2.2.2 (by omega) b1)
 · obtain⟨c1,c3,c4⟩:=q6 (by simp[q1]) (by simp[q2]) s2;have h5:=s2.len;simp only[A8,A9] at h5;have h8:=(eu X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s2).2;have b1:Nat.beq (Nat.land (z+(a.c&&&c.c) - (a0 d' a c).c - a.c) g) g=true:=by simpa using h8 false true (λ_=>rfl) (λ h=>by simp at h)
   have q0:=(k9 (hs.spok a ha) (hs.spok c hc) hs.rep.1 h0 hp q7 q8 a1 h6 h7 (by rw[hoa,hoc];exact h8 da dc (λ_=>rfl) (λ h=>by rw[fc q2] at h;simp at h)) q5 (λ h=>by omega) (λ h=>A6 (by rw[hoc];exact fc q2))).2 (by omega)
   have q3:=(p5 q0).2.1 (by rw[hoc];exact fc q2) (by omega) b1;rw[z4 c.s h9] at q3;have q4:Nat.pred v.length+1=(r0.filter (λ w=>!(Nat.beq w.s c.s||Nat.beq w.s c.s))).length:=by omega
   rw[q4] at q3;exact⟨_,_,q3,by simpa using c3,c4⟩
 · obtain⟨c1,c3,c4⟩:=q6 (by simp[q1]) (by simp[q2]) s3;have h5:=s3.len;simp only[A8,A9] at h5;have h8:=(eu X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s3).2;have q0:=(k9 (hs.spok a ha) (hs.spok c hc) hs.rep.1 h0 hp q7 q8 a1 h6 h7 (by rw[hoa,hoc];exact h8 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ_=>rfl)) q5 (λ h=>by omega) (λ h=>A5 (by rw[hoa];exact fa q1))).2 (by omega)
   exact b2 (by omega) (λ h=>z4 a.s h9 h) (by simpa using c3) c4 ((p5 q0).2.2.1 (by rw[hoa];exact fa q1) (by omega))
 · obtain⟨c1,c3,c4⟩:=q6 (by simp[q1]) (by simp[q2]) s1;have h5:=s1.len;simp only[A9] at h5;have h8:=(eu X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s1).2;have a3:=kp X hs.rep hs.spok hb hl ha hc q1 q2;have c0:=k9 (hs.spok a ha) (hs.spok c hc) hs.rep.1 h0 hp q7 q8 a1 h6 h7 (by rw[hoa,hoc];exact h8 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ h=>by rw[fc q2] at h;simp at h)) q5 (λ h=>⟨by rw[hoa];exact fa q1,by rw[hoc];exact fc q2,a3⟩) (λ h=>A5 (by rw[hoa];exact fa q1))
   have q3:rm a.s c.s r0 (f (Nat.pred v.length) (z+(a.c&&&c.c) - (a0 d' a c).c))=false:=by
    by_cases b3:v.length≤ e
    · exact(p5 (c0.2 b3)).1 (by rw[hoa];exact fa q1) (by rw[hoc];exact fc q2) a3
    · exact c0.1 b3
   rw[am8 a.s c.s h9] at q3;have q4:Nat.pred v.length=(r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s c.s))).length:=by omega
   rw[q4] at q3;exact⟨_,_,q3,by simpa using c3,c4⟩
end sound
def g7 (l m:ℕ)(a:W):W:=⟨a.s^^^m,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0,a.sp1⟩
lemma lc {l m:ℕ}{a:W}(f:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true)(d:SpOk l a) : SpOk l (g7 l m a):=by
 have ep:(g7 l m a).p=Nat.land (g7 l m a).s l:=by
  change Nat.xor a.p l=Nat.land (a.s^^^m) l;rw[d.ep];apply A7;intro i;simp only[nl,nx,B7,A3]
  cases e:l.testBit i;· simp
  · simp[(f i e).1]
 have eq:(g7 l m a).q=Nat.land (Nat.shiftRight (g7 l m a).s NN) l:=by
  change Nat.xor a.q l=Nat.land (Nat.shiftRight (a.s^^^m) NN) l;rw[d.eq];apply A7;intro i;simp only[nl,nx,lw,B7,A3,C8]
  cases e:l.testBit i;· simp
  · simp[(f i e).2]
 refine⟨ep,eq,te f d,?_,?_⟩;change a.sp0=Nat.xor (Nat.xor a.q l) (Nat.land (Nat.xor a.p l) (Nat.xor a.q l));rw[d.es0,d.ep,d.eq];apply A7;intro i;simp only[nl,nx,lw,b4,B7,A3,C8]
 cases l.testBit i
 · simp
 · simp only[F5,H4,a6,A9]
   cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>rfl
 change a.sp1=Nat.xor (Nat.xor a.p l) (Nat.xor a.q l);rw[d.es1];apply A7;intro i;simp only[nx,B7]
 cases a.p.testBit i<;>cases a.q.testBit i<;>cases l.testBit i<;>rfl
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma ki {k k' t z:ℕ}{v r:Y W}{S S':I ℕ}{a:W}{ka:J}(n:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(a4:ka=decide (a.s∈S'))(d:bif ka then r.Perm (g7 l m a :: v) else (a :: r).Perm (g7 l m a :: v)) : StOk P T l k t (z - a.c - (bif ka then a.c else 0)) r S':=by
 obtain⟨b,h6,q7,hz⟩:=n.bud;have h5:=y0 X n.rep n.wok q7 hm (by omega);have b3:=hb.fresh hl hm.2;have a3:a.s^^^m∉S:=λ h=>b3 (a8 _ _ (by simpa using h));have wa:=n.wok a ha;have b2:a.s∈S:=hb.sub.1
 have wo:WOk P (g7 l m a):=by
  refine⟨wa.pb,wa.pa,by rw[Nat.or_comm];exact wa.ec,λ j hj h=>?_,λ j hj h=>?_⟩
  · change(a.s^^^m)&&&_=_;rw[s9 (X.hP j hj).1,wa.cb j hj h];simp
  · change(a.s^^^m)&&&_=_;rw[s9 (X.hP j hj).1,wa.ca j hj h];simp
 have b1:((g7 l m a :: v).map W.s).Nodup:=by simp only[B6,B8];refine⟨λ hm=>a3 ?_,n.rep.1⟩;rw[<-n.rep.2];simpa[g7] using hm
 have h8:∀ x,x∈(g7 l m a :: v).map W.s ↔ x=a.s^^^m∨x∈S:=λ x=>by
  rw[<-n.rep.2];simp[g7]
 have h4:∀ x,x∈S' ↔ x=a.s^^^m∨(x∈S∧(x=a.s->ka=true)):=by
  intro x;obtain⟨U,e1,e2⟩:=hb;rw[e2,A4];constructor
  · rintro (h|h)
    · exact A5 h
    · refine A6 ⟨by rw[e1];simp[h],?_⟩;rintro rfl;rw[a4,e2];simp[h]
  · rintro (h|⟨h,f1⟩)
    · exact A5 h
    · rw[e1] at h;simp only[A4] at h
      rcases h with h|h
      · have:=f1 h;rw[a4,F9,e2,A4] at this;rw[h];exact this
      · exact A6 h
 have c0:a.s≠a.s^^^m:=λ e=>a3 (e ▸ b2)
 have h9:r4 r S':=by
  cases h0:ka with
  | true =>rw[h0] at d h4;have hn:=(d.map W.s).nodup_iff.2 b1;refine⟨hn,J2 λ x=>?_⟩;rw[F2,(d.map W.s).mem_iff,h8,h4];simp
  | false =>
   rw[h0] at d h4;have hn:=(d.map W.s).nodup_iff.2 b1;simp only[B6,B8] at hn;refine⟨hn.2,J2 λ x=>?_⟩;have hx:=(d.map W.s).mem_iff (a:=x);rw[h8] at hx;simp only[B6,B3] at hx;rw[F2,h4];constructor
   · intro h1
     rcases hx.1 (A6 h1) with e|e
     · exact A5 e
     · exact A6 ⟨e,λ e=>absurd (e ▸ h1) hn.1⟩
   · rintro (e|⟨e,f1⟩)
     · exact(hx.2 (A5 e)).resolve_left λ e'=>c0 (e'.symm.trans e)
     · exact(hx.2 (A6 e)).resolve_left λ e'=>by simpa using f1 e'
 have h3:∀ w∈r,w=g7 l m a∨w∈v:=by
  intro w hw
  have:w∈g7 l m a :: v:=by
   cases h0:ka<;>rw[h0] at d
   · exact List.Perm.subset d (by simp[hw])
   · exact List.Perm.subset d hw
  simpa using this
 have a2:∀ j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:=by
  intro j;have ef:fl (g7 l m a) j=fl a j:=rfl
  cases h0:ka<;>rw[h0] at d
  · have:=i0 d j;simp only[g4,ef] at this;simp;omega
  · have:=i0 d j;simp only[g4,ef] at this;simp;omega
 have q0:∀ w∈r,WOk P w:=λ w hw=>(h3 w hw).elim (λ e=>e ▸ wo) (n.wok w)
 have q8:∀ w∈r,cg l w.s:=λ w hw=>by
  rcases h3 w hw with rfl|h
  · have hg:=n.good a ha;refine⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
    · change(a.s^^^m).testBit i=(a.s^^^m).testBit j;rw[B7,B7,hg.1 i j h h1 h2,(X.lg i h1).1.1,(X.lg j h2).1.1]
    · change(a.s^^^m).testBit (NN+i)=(a.s^^^m).testBit (NN+j);rw[B7,B7,hg.2 i j h h1 h2,(X.lg i h1).1.2.1,(X.lg j h2).1.2.1]
  · exact n.good w h
 let b':ℕ->ℕ:=λ j=>b j - fl a j
 have h7:Cl P T k b' t S':=by
  intro j hj q hq hsol;have c2:=h5 j hj;have h2:=jk ha n.rep.1 j;simp only[b'] at hq
  by_cases f:a.c.testBit (5*j)=true
  · refine q7 j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj f) hsol);have:fl a j=1:=by simp[fl,f]
    omega
  · refine q7 j hj (q+1) ?_ (hb.im (X.hP j hj).1 hsol);have e1:fl a j=0:=by simp[fl,f]
    omega
 have b0:=y0 X h9 q0 h7 (hb.min hl hm.2) hk
 have a1:∀ w∈r,SpOk l w:=λ w hw=>by
  rcases h3 w hw with rfl|hw;exact lc (λ i hi=>⟨(X.lg i hi).1.1,(X.lg i hi).1.2.1⟩) (n.spok a ha);exact n.spok w hw
 refine⟨h9,q0,q8,a1,b',λ j hj=>?_,h7,?_⟩
 · have:=h6 j hj;simp only[b'];omega
 · have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):=by
    cases ka
    · simp[pk]
    · exact ac wa
   have c1:∀ j,(bif ka then fl a j else 0)≤ 1:=λ j=>by cases ka<;>simp[k8]
   rw[ea,hz]
   conv_lhs=>rw[ac wa]
   rw[s6,s6]
   · refine i6 λ j hj=>?_;have q1:=h5 j hj;have q2:=b0 j hj;have q3:=jk ha n.rep.1 j;have q4:=h6 j hj;have q5:=a2 j;have q6:=k8 a j;simp only[b'] at q2⊢
     cases ka<;>simp at q5⊢<;>omega
   · intro j hj;have:=h5 j hj;have:=c1 j;have:=k8 a j;omega
   · intro j hj;have:=h5 j hj;have:=k8 a j;omega
end sound
lemma iu {f:ℕ->ℕ->ℕ->Y W->J}{l m g e n z q:ℕ}{v r:Y W}(h:ld f l m g e n z q v r=false){a:W}(d:a∈r)(k:a.s+1≠q):w4 (g7 l m a) v (λ v => (bif (bif Nat.ble n e then b9 (f (a.s^^^m)) g n (p6 a.s v) (z - a.c) else false) then true else (bif Nat.ble (n+1) e then b9 (f (a.s^^^m)) g (n+1) (λ h=>h v) (z - a.c - a.c) else false)))=false:=by
 induction r with
 | nil=>simp at d
 | cons w r ih =>
  change(@Bool.rec (λ_=>J) (ld f l m g e n z q v r) true (@Bool.rec (λ_=>J)
   (st (Nat.xor w.s m) (λ s=>st (Nat.sub z w.c) (λ z=>w4 ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0,w.sp1⟩ v (λ v =>
    @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false
     (b9 (f s) g (Nat.succ n) (λ h=>h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
     (@Bool.rec (λ_=>J) false (b9 (f s) g n (p6 w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)):J)=false at h
  rw[bR,bR] at h;simp only[t8,bR] at h;simp only[B3] at d
  rcases d with rfl|d
  · rw[B5.2 λ h=>k (A2 h),A9] at h
    cases hh:w4 (g7 l m a) v (λ v =>
     (bif (bif Nat.ble n e then b9 (f (a.s^^^m)) g n (p6 a.s v) (z - a.c) else false) then true else
     (bif Nat.ble (n+1) e then b9 (f (a.s^^^m)) g (n+1) (λ h=>h v) (z - a.c - a.c) else false))) with
    | false=>rfl
    | true =>
     have h:(bif w4 (g7 l m a) v (λ v =>
      (bif (bif Nat.ble n e then b9 (f (a.s^^^m)) g n (p6 a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n+1) e then b9 (f (a.s^^^m)) g (n+1) (λ h=>h v) (z - a.c - a.c) else false))) then true
      else ld f l m g e n z q v r)=false:=h
     rw[hh] at h;simp at h
  · refine ih ?_ d;revert h
    cases ld f l m g e n z q v r<;>simp
lemma fg {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w) : ∀ a b k,w9 l v a b k=k (Nat.lor a (cov false l v)) (Nat.xor l (l5 false l v a b)):=by
 induction v with
 | nil=>intro a b k;change k a (Nat.xor l b)=k (Nat.lor a 0) (Nat.xor l b);simp[no]
 | cons w v ih =>intro a b k;have hw:=(d w (by simp)).es0;change w9 l v (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k=_;rw[hw,ih (λ u hu=>d u (by simp[hu]))];congr 1;change Nat.lor (Nat.lor a (sp false l w.s)) (cov false l v)=Nat.lor a (Nat.lor (sp false l w.s) (cov false l v));simp[no,Nat.or_assoc]
lemma ch {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w)(k:ℕ->ℕ->J) : w9 l v 0 0 k=k (cov false l v) (d5 false l v):=by rw[fg d];simp[no,d5,kh]
lemma ck {R:ℕ->ℕ}{l m T k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(f:∀ i,l.testBit i=true->Lg NN m T i)(h0:SpOk l a)(k:r4 v S)(hb:Un m a.s S S')(hl:Live R m T k' 0 S') : Nat.beq (Nat.land a.spN (Nat.xor l (cov false l v))) (Nat.xor l (cov false l v))=true:=by
 have z:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true:=λ i hi=>⟨(f i hi).1,(f i hi).2.1⟩;rw[te z h0,G6];apply A7;intro i;simp only[nl,nx,A3,B7]
 cases d:l.testBit i
 · have n:(cov false l v).testBit i=false:=by
    cases hc:(cov false l v).testBit i;rfl
    obtain⟨w,_,hw⟩:=(j9 false l i v).1 hc;rw[b4,d] at hw;simp at hw
   simp[n]
 · cases hc:(cov false l v).testBit i
   · simp only[Bool.bne_false,F5];obtain⟨m1,m2,t1,t2⟩:=f i d;obtain⟨w,hw,h⟩:=hl.cov m1 m2 t1 t2;change a6 NN false w i=true at h;have e:=hb.sub.2 hw;simp only[A4] at e
     rcases e with rfl|hwS
     · rw[b4,d,h];rfl
     · obtain⟨w',e,rfl⟩:=k.mem.1 hwS;have t:(cov false l v).testBit i=true:=(j9 false l i v).2 ⟨w',e,by rw[b4,d,h];rfl⟩;rw[t] at hc;simp at hc
   · simp
lemma gc {R:ℕ->ℕ}{l m T k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(n:∀ i,l.testBit i=true->Lg NN m T i)(h0:SpOk l a)(h:r4 v S)(hb:Un m a.s S S')(hl:Live R m T k' 0 S')(ha:a∈v)(z:a.s∉S') : Nat.beq (Nat.land a.sp0 (d5 false l v)) 0=true:=by
 rw[h0.es0,G6];apply A7;intro i;simp only[F4]
 cases hu:(Nat.land (sp false l a.s) (d5 false l v)).testBit i
 · rfl
 · exfalso;obtain⟨t,d,h3⟩:=n5 h ha hu;obtain⟨m1,m2,t1,t2⟩:=n i t;obtain⟨w,hw,f⟩:=hl.cov m1 m2 t1 t2;change a6 NN false w i=true at f;have k:=hb.sub.2 hw;simp only[A4] at k
   rcases k with rfl|hwS
   · simp only[a6,A9,B7,m1,m2] at d f
     cases h1:a.s.testBit i<;>cases h2:a.s.testBit (NN+i)<;>simp[h1,h2] at d f
   · exact absurd f (by rw[h3 w hwS (λ e=>z (e ▸ hw))];simp)
lemma fu {o:W}:∀ {u:Y W} {P1 P2:Y W->J}, (∀ x,P1 x=true->P2 x=true)->w4 o u P1=true->w4 o u P2=true:=by
 intro u;induction u with
 | nil=>intro P1 P2 hi h;exact hi _ h
 | cons x t ihu =>
  intro P1 P2 hi h
  change(@Bool.rec (λ_=>J) (w4 o t (λ r=>P1 (x :: r)))
   (@Bool.rec (λ_=>J) (P1 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s):J)=true at h
  change(@Bool.rec (λ_=>J) (w4 o t (λ r=>P2 (x :: r)))
   (@Bool.rec (λ_=>J) (P2 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s):J)=true
  cases e:Nat.ble x.s o.s with
  | false=>rw[e] at h;exact ihu (λ r hr=>hi _ hr) h
  | true =>
   rw[e] at h
   cases d:Nat.beq o.s x.s with
   | true=>rw[d] at h;exact h
   | false=>rw[d] at h;exact hi _ h
lemma cj {f:ℕ->ℕ->ℕ->Y W->J}{l m g e n z q d t:ℕ}{v r:Y W}(h:x7 f l m g e n z q d t v r=false){a:W}(ha:a∈r)(hq:a.s+1≠q)(h0:Nat.beq (Nat.land a.spN d) d=true) : (Nat.ble n e=true->Nat.beq (Nat.land a.sp0 t) 0=true -> w4 (g7 l m a) v (λ v'=>b9 (f (a.s^^^m)) g n (p6 a.s v') (z - a.c))=false) ∧ (Nat.ble (n+1) e=true -> w4 (g7 l m a) v (λ v'=>b9 (f (a.s^^^m)) g (n+1) (λ h=>h v') (z - a.c - a.c))=false):=by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change(@Bool.rec (λ_=>J) (x7 f l m g e n z q d t v r) true
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) false
     ((λ okRm=>(λ okKp =>
      @Bool.rec (λ_=>J) false
       (st (Nat.xor w.s m) (λ s=>st (Nat.sub z w.c) (λ z1 =>
        w4 ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0,w.sp1⟩ v (λ v' =>
         @Bool.rec (λ_=>J)
          (@Bool.rec (λ_=>J) false (b9 (f s) g (Nat.succ n) (λ h=>h v') (Nat.sub z1 w.c)) okKp)
          true
          (@Bool.rec (λ_=>J) false (b9 (f s) g n (p6 w.s v') z1) okRm)))))
       (@Bool.rec (λ_=>J) okKp true okRm))
      (Nat.ble (Nat.succ n) e))
      (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land w.sp0 t) 0) (Nat.ble n e)))
     (Nat.beq (Nat.land w.spN d) d))
    false (Nat.beq (Nat.succ w.s) q)):J)=false at h
  rw[bR] at h;simp only[B3] at ha
  rcases ha with rfl|ha
  · have h4:Nat.beq (Nat.succ a.s) q=false:=B5.2 λ e=>hq (A2 e)
    have h1:(@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) false
      ((λ okRm=>(λ okKp =>
       @Bool.rec (λ_=>J) false
        (st (Nat.xor a.s m) (λ s=>st (Nat.sub z a.c) (λ z1 =>
         w4 ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0,a.sp1⟩ v (λ v' =>
          @Bool.rec (λ_=>J)
           (@Bool.rec (λ_=>J) false (b9 (f s) g (Nat.succ n) (λ h=>h v') (Nat.sub z1 a.c)) okKp)
           true
           (@Bool.rec (λ_=>J) false (b9 (f s) g n (p6 a.s v') z1) okRm)))))
        (@Bool.rec (λ_=>J) okKp true okRm))
       (Nat.ble (Nat.succ n) e))
       (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 t) 0) (Nat.ble n e)))
      (Nat.beq (Nat.land a.spN d) d))
     false (Nat.beq (Nat.succ a.s) q):J)=false:=by revert h;cases x7 f l m g e n z q d t v r<;>simp
    rw[h4] at h1;dsimp only at h1;rw[h0] at h1;dsimp only at h1;constructor
    · intro hne hrm;rw[hne] at h1;dsimp only at h1;rw[hrm] at h1;simp only[t8] at h1;by_contra hc
      have k:=fu (P2:=λ v'=>@Bool.rec (λ_=>J)
       (@Bool.rec (λ_=>J) false (b9 (f (a.s^^^m)) g (Nat.succ n) (λ h=>h v') (z - a.c - a.c)) (Nat.ble (Nat.succ n) e))
       true (b9 (f (a.s^^^m)) g n (p6 a.s v') (z - a.c)))
       (λ v' hv'=>by rw[bR,hv',A8]) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (k.symm.trans h1)
    · intro hkp;have h2:Nat.ble (Nat.succ n) e=true:=hkp;rw[h2] at h1;dsimp only at h1
      have h3:@Bool.rec (λ_=>J) true true (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 t) 0) (Nat.ble n e))=true:=by cases @Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 t) 0) (Nat.ble n e)<;>rfl
      rw[h3] at h1;simp only[t8] at h1;by_contra hc
      have k:=fu (P2:=λ v'=>@Bool.rec (λ_=>J)
       (b9 (f (a.s^^^m)) g (Nat.succ n) (λ h=>h v') (z - a.c - a.c)) true
       (@Bool.rec (λ_=>J) false (b9 (f (a.s^^^m)) g n (p6 a.s v') (z - a.c))
        (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 t) 0) (Nat.ble n e))))
       (λ v' hv'=>by
        rw[hv']
        cases @Bool.rec (λ_=>J) false (b9 (f (a.s^^^m)) g n (p6 a.s v') (z - a.c))
         (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 t) 0) (Nat.ble n e))<;>rfl) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (k.symm.trans h1)
  · refine ih ?_ ha;revert h;cases x7 f l m g e n z q d t v r<;>simp
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma iv {f:ℕ->ℕ->ℕ->Y W->J}{e n z q t k k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(hs:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hn:n=v.length)(q5:S'.card≤ e)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hq:a.s+1≠q){rr:Y W}(h7:a∈rr)(hp:ld f l m g e n z q v rr=false):∃ z' r,f (a.s^^^m) r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=g7 l m a∨w∈v:=by
 subst hn;have h3:=hb.min hl hm.2;have q3:=hb.fresh hl hm.2
 have h4:∀ w∈v,w.s≠(g7 l m a).s:=λ w hw e=>q3 (by
  change a.s^^^m∈_;have:w.s=a.s^^^m:=e
  rw[<-this];exact a8 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain⟨r0,h0,h8⟩:=bf (g7 l m a) v h4;have h:=iu hp h7 hq;rw[h8] at h;have q4:r0.length=v.length+1:=by rw[h0.length_eq];simp
 have q0:(r0.map W.s).Nodup:=by refine(h0.map W.s).nodup_iff.2 ?_;simp only[B6,B8,D1,not_exists,not_and];exact⟨λ w hw=>h4 w hw,hs.rep.1⟩
 have q2:a∈r0:=h0.symm.subset (by simp[ha]);have h2:∀ w∈r0,w=g7 l m a∨w∈v:=λ w hw=>by simpa using h0.subset hw
 by_cases q1:a.s∈S'
 · have d:=ki X hs hm hk hb hl ha (ka:=true) (by simp[q1]) h0;have hc:=d.rep.card;have h5:Nat.ble (v.length+1) e=true:=B9 (by omega);rw[h5] at h
   have h:b9 (f (a.s^^^m)) g (v.length+1) (λ h=>h r0) (z - a.c - a.c)=false:=by
    revert h;simp only[A8]
    cases b9 (f (a.s^^^m)) g (v.length+1) (λ h=>h r0) (z - a.c - a.c)<;>simp
   exact⟨_,_,q4 ▸ g9 X (λ h=>rfl) d h3 hk h,d,h2⟩
 · have h1:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (g7 l m a :: v):=by
    rw[am];exact(d7 q0 q2).trans h0
   have d:=ki X hs hm hk hb hl ha (ka:=false) (by simp[q1]) h1;simp only[A9,Nat.sub_zero] at d;have hc:=d.rep.card;have h9:=h1.length_eq;simp only[G3] at h9;have h5:Nat.ble v.length e=true:=B9 (by omega);rw[h5] at h
   have h:b9 (f (a.s^^^m)) g v.length (p6 a.s r0) (z - a.c)=false:=by
    revert h;simp only[A8]
    cases b9 (f (a.s^^^m)) g v.length (p6 a.s r0) (z - a.c)<;>simp
   have h6:v.length=(r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).length:=by omega
   exact⟨_,_,h6 ▸ g9 X (z4 _ q0) d h3 hk h,d,λ w hw=>h2 w (G8 hw)⟩
lemma s5 {f:ℕ->ℕ->ℕ->Y W->J}{e n z q t k k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(hs:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hn:n=v.length)(q3:S'.card≤ e)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hq:a.s+1≠q)(hp:bp (pos' t) l f m g e n z q v=false) : ∃ z' r,f (a.s^^^m) r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=g7 l m a∨w∈v:=by
 cases t with
 | succ t0 =>obtain⟨z',r,hf,d,h0⟩:=iv X hs hm hk hn q3 hb hl ha hq ha hp;exact⟨z',r,ad9 X d hl hf,d,h0⟩
 | zero =>
  subst hn;change sw f l m g e v.length z q v=false at hp;unfold sw at hp;rw[ch hs.spok] at hp;have h4:=hb.min hl hm.2;have q5:=hb.fresh hl hm.2
  have h5:∀ w∈v,w.s≠(g7 l m a).s:=λ w hw e=>q5 (by
   change a.s^^^m∈_;have:w.s=a.s^^^m:=e
   rw[<-this];exact a8 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
  obtain⟨r0,h1,h3⟩:=bf (g7 l m a) v h5;have h7:=ck (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl;obtain⟨q2,q0⟩:=cj hp ha hq h7;have q6:r0.length=v.length+1:=by rw[h1.length_eq];simp
  have h9:(r0.map W.s).Nodup:=by refine(h1.map W.s).nodup_iff.2 ?_;simp only[B6,B8,D1,not_exists,not_and];exact⟨λ w hw=>h5 w hw,hs.rep.1⟩
  have q4:a∈r0:=h1.symm.subset (by simp[ha]);have h0:∀ w∈r0,w=g7 l m a∨w∈v:=λ w hw=>by simpa using h1.subset hw
  by_cases q1:a.s∈S'
  · have d:=ki X hs hm hk hb hl ha (ka:=true) (by simp[q1]) h1;have hc:=d.rep.card;have h:=q0 (B9 (by omega));rw[h3] at h;exact⟨_,_,q6 ▸ g9 X (λ h=>rfl) d h4 hk h,d,h0⟩
  · have h2:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (g7 l m a :: v):=by
     rw[am];exact(d7 h9 q4).trans h1
    have d:=ki X hs hm hk hb hl ha (ka:=false) (by simp[q1]) h2;simp only[A9,Nat.sub_zero] at d;have hc:=d.rep.card;have h8:=h2.length_eq;simp only[G3] at h8;have h:=q2 (B9 (by omega)) (gc (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl ha q1);rw[h3] at h;have h6:v.length=(r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).length:=by omega
    exact⟨_,_,h6 ▸ g9 X (z4 _ h9) d h4 hk h,d,λ w hw=>h0 w (G8 hw)⟩
end sound
lemma j5 {p:X->J}{d:Y X}(h:p7 p d=false):∀ c∈d,p c=false:=by
 induction d with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (p7 p r) true (p a):J)=false at h;rw[bR] at h;intro c hc;simp only[B3] at hc
  rcases hc with rfl|hc
  · revert h;cases p c<;>simp
  · refine ih ?_ c hc;revert h;cases p7 p r<;>simp
lemma gh {h:X->X->J}{e:Y X}(d:gg h e=false):e.Pairwise (λ a c=>h a c=false):=by
 induction e with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (gg h r) true (p7 (h a) r):J)=false at d;rw[bR] at d;rw[C4];constructor
  · apply j5;revert d;cases p7 (h a) r<;>simp
  · apply ih;revert d;cases gg h r<;>simp
lemma z8 {x y:ℕ}(h:x≠y):Nat.beq x y=false:=B5.2 λ h'=>h (A2 h')
lemma ei {h:X->X->J}{d:Y X}{q:ℕ}{a c:X}(n:(d.map X.s).Nodup)(hp:eh q h d=false)(z:a∈d)(v:a.s=q)(hc:c∈d)(k:c.s≠q):h a c=false:=by
 have f:∀ ys,(ys.map X.s).Nodup->a∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ ih=>@Bool.rec (λ_=>J) ih (p7 (λ c=>@Bool.rec (λ_=>J) (h u c) false (Nat.beq c.s q)) d) (Nat.beq u.s q)) ys=false ->
   p7 (λ c=>@Bool.rec (λ_=>J) (h a c) false (Nat.beq c.s q)) d=false:=by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp';simp only[B6,B8,D1] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s q)=false at hp';simp only[B3] at ha'
   rcases ha' with rfl|ha'
   · rw[v,E9] at hp';exact hp'
   · have t:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',v.trans e.symm⟩;rw[z8 t] at hp';exact ih hnd'.2 ha' hp'
 have h2:=j5 (f d n z hp) c hc;beta_reduce at h2;rw[bR,z8 k,A9] at h2;exact h2
lemma ek {h:X->X->J}{d:Y X}{q k:ℕ}{a c:X}(z:(d.map X.s).Nodup)(hp:ej q k h d=false)(ha:a∈d)(hq:a.s=q)(hc:c∈d)(v:c.s=k):h a c=false:=by
 have n:∀ ys,(ys.map X.s).Nodup->a∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ ih=>@Bool.rec (λ_=>J) ih (@List.rec _ (λ_=>J) false (λ c _ jh=>@Bool.rec (λ_=>J) jh (h u c) (Nat.beq c.s k)) d) (Nat.beq u.s q)) ys=false ->
   @List.rec _ (λ_=>J) false (λ c _ jh=>@Bool.rec (λ_=>J) jh (h a c) (Nat.beq c.s k)) d=false:=by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp';simp only[B6,B8,D1] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s q)=false at hp';simp only[B3] at ha'
   rcases ha' with rfl|ha'
   · rw[hq,E9] at hp';exact hp'
   · have f:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',hq.trans e.symm⟩;rw[z8 f] at hp';exact ih hnd'.2 ha' hp'
 have t:∀ ys,(ys.map X.s).Nodup->c∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ jh=>@Bool.rec (λ_=>J) jh (h a u) (Nat.beq u.s k)) ys=false->h a c=false:=by
  intro ys;induction ys with
  | nil=>intro _ hc';simp at hc'
  | cons u ys ih =>
   intro hnd' hc' hp';simp only[B6,B8,D1] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s k)=false at hp';simp only[B3] at hc'
   rcases hc' with rfl|hc'
   · rw[v,E9] at hp';exact hp'
   · have f:u.s≠k:=λ e=>hnd'.1 ⟨c,hc',v.trans e.symm⟩;rw[z8 f] at hp';exact ih hnd'.2 hc' hp'
 exact t d z hc (n d z ha hp)
lemma v8 (t:ℕ):pos t=pos' t:=by cases t<;>simp[pos,pos']
lemma dv {e:Y X}{a:X}(d:a∈e)(h:a.r0=false):a∈fs e:=by
 induction e with
 | nil=>simp at d
 | cons x e ih =>
  change a∈@Bool.rec (λ_=>Y X) (x :: fs e) (fs e) x.r0;simp only[B3] at d
  rcases d with rfl|d
  · rw[h];simp
  · cases x.r0
    · exact D7 _ (ih d)
    · exact ih d
lemma lh {h:X->X->J}{f:Y X}(t:gg h f=false){a c:X}(k:a∈f)(n:c∈f)(d:a≠c) : h a c=false∨h c a=false:=by have e:=gh t;have:Std.Symm (λ a c:V_meta_124738__k15.X=>h a c=false∨h c a=false):=⟨λ a b h=>h.symm⟩;exact(e.imp (S:=λ a c=>h a c=false∨h c a=false) λ h=>A5 h).forall k n d
lemma iy {h:X->X->J}:∀ (xs zs:Y X), @List.rec _ (λ_=>Y X->J) (λ_=>false) (λ a r ih zs=>@Bool.rec (λ_=>J) (ih (a :: zs)) (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (ih zs) true (p7 (h a) zs)) true (p7 (h a) r)) a.r0) xs zs=false -> (∀ a∈xs,a.r0=true->∀ c∈zs,h a c=false) ∧ (∀ a∈xs,∀ c∈xs,a≠c->(a.r0=true∨c.r0=true)->h a c=false∨h c a=false):=by
 intro xs;induction xs with
 | nil=>intro zs _;exact⟨by simp,by simp⟩
 | cons u r ih =>
  intro zs hp;change @Bool.rec (λ_=>J) _ _ u.r0=false at hp
  cases hu:u.r0 with
  | false =>
   rw[hu] at hp;dsimp only at hp;obtain⟨h1,h2⟩:=ih (u :: zs) hp;have f:u.r0≠true:=by rw[hu];simp
   refine⟨λ a ha ha0 c hc=>?_,λ a ha c hc hne hr=>?_⟩
   · simp only[B3] at ha;rcases ha with rfl|ha;exact absurd ha0 f;exact h1 a ha ha0 c (by simp[hc])
   · simp only[B3] at ha hc
     rcases ha with rfl|ha<;>rcases hc with rfl|hc
     · exact absurd rfl hne
     · exact A6 (h1 c hc (hr.resolve_left f) a (by simp))
     · exact A5 (h1 a ha (hr.resolve_right f) c (by simp))
     · exact h2 a ha c hc hne hr
  | true =>
   rw[hu] at hp;dsimp only at hp
   cases d:p7 (h u) r with
   | true=>rw[d] at hp;simp at hp
   | false =>
    rw[d] at hp;dsimp only at hp
    cases e:p7 (h u) zs with
    | true=>rw[e] at hp;simp at hp
    | false =>
     rw[e] at hp;dsimp only at hp;obtain⟨h1,h2⟩:=ih zs hp;refine⟨λ a ha ha0 c hc=>?_,λ a ha c hc hne hr=>?_⟩
     · simp only[B3] at ha;rcases ha with rfl|ha;exact j5 e c hc;exact h1 a ha ha0 c hc
     · simp only[B3] at ha hc
       rcases ha with rfl|ha<;>rcases hc with rfl|hc
       · exact absurd rfl hne
       · exact A5 (j5 d c hc)
       · exact A6 (j5 d a ha)
       · exact h2 a ha c hc hne hr
lemma eg {h:X->X->J}{d:Y X}(n:bw h d=false){a c:X}(f:a∈d)(k:c∈d)(e:a≠c)(t:a.r0=true∨c.r0=true):h a c=false∨h c a=false :=
 (iy d [] n).2 a f c k e t
def yk (R:ℕ->ℕ)(v:List W):Prop:=∀ w∈v,w.r=0∨w.r=R w.s
def RR (R:ℕ->ℕ):Prop:=∀ d a b,R a≠0->R b≠0->¬ Al R d a b
lemma jy (d:J)(a c:W):(a0 d a c).r=0:=by cases d<;>rfl
lemma cu (v:Y W):(frz v).map W.s=v.map W.s:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change w.s :: (frz v).map W.s=_;rw[ih];rfl
lemma jv (v:Y W):(frz v).length=v.length:=by have:=congrArg List.length (cu v);simpa using this
lemma an {v:Y W}{w:W}(d:w∈frz v):∃ w0∈v,w=⟨w0.s,w0.a,w0.b,w0.c,3,w0.p,w0.q,w0.sp0,w0.spN,w0.sp1⟩:=by
 induction v with
 | nil=>simp[frz] at d
 | cons u v ih =>
  change w∈(⟨u.s,u.a,u.b,u.c,3,u.p,u.q,u.sp0,u.spN,u.sp1⟩ :: frz v) at d;simp only[B3] at d
  rcases d with rfl|d
  · exact⟨u,by simp,rfl⟩
  · obtain⟨w0,h1,h2⟩:=ih d;exact⟨w0,by simp[h1],h2⟩
lemma xn (v:Y W)(j:ℕ):cnt (frz v) j=cnt v j:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change fl ⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN,w.sp1⟩ j+cnt (frz v) j=_;rw[ih];rfl
lemma xp {v:Y W}{S:I ℕ}(h:r4 v S):r4 (frz v) S:=by refine⟨?_,?_⟩<;>rw[cu];exact h.1;exact h.2
lemma xq {P:Y ℕ}{v:Y W}(h:∀ w∈v,WOk P w):∀ w∈frz v,WOk P w:=by intro w hw;obtain⟨w0,d,rfl⟩:=an hw;have h0:=h w0 d;exact⟨h0.pa,h0.pb,h0.ec,h0.ca,h0.cb⟩
lemma se {l:ℕ}{v:Y W}(h:∀ w∈v,cg l w.s):∀ w∈frz v,cg l w.s:=by intro w hw;obtain⟨w0,d,rfl⟩:=an hw;exact h w0 d
lemma sf {l:ℕ}{v:Y W}(h:∀ w∈v,SpOk l w):∀ w∈frz v,SpOk l w:=by intro w hw;obtain⟨w0,d,rfl⟩:=an hw;have h0:=h w0 d;exact⟨h0.ep,h0.eq,h0.es0,h0.esN,h0.es1⟩
lemma jx {v:Y W}{d:ℕ}(h:∀ w∈v,w.r=0->w.s≤ d):k6 v≤ d:=by
 induction v with
 | nil=>simp[k6]
 | cons w v ih =>
  change(@Bool.rec (λ_=>ℕ) (k6 v) (@Bool.rec (λ_=>ℕ) w.s (k6 v) (Nat.ble w.s (k6 v))) (Nat.beq w.r 0):ℕ)≤ d;have e:=ih λ u hu=>h u (by simp[hu])
  cases hr:Nat.beq w.r 0 with
  | false=>exact e
  | true =>
   have hw:=h w (by simp) (A2 hr)
   cases Nat.ble w.s (k6 v)<;>simpa using (by omega:_)
lemma ga {v:Y W}{w:W}(d:w∈v)(f:w.r=0):w.s≤ k6 v:=by
 induction v with
 | nil=>simp at d
 | cons u v ih =>
  change w.s≤ @Bool.rec (λ_=>ℕ) (k6 v) (@Bool.rec (λ_=>ℕ) u.s (k6 v) (Nat.ble u.s (k6 v))) (Nat.beq u.r 0);simp only[B3] at d
  rcases d with rfl|d
  · rw[f,E9]
    cases hb:Nat.ble w.s (k6 v)
    · exact le_rfl
    · exact D5 hb
  · have e:=ih d
    cases Nat.beq u.r 0
    · exact e
    · cases hb:Nat.ble u.s (k6 v)
      · have:k6 v< u.s:=by by_contra hc;rw[B9 (by omega)] at hb;simp at hb
        change w.s≤ u.s;omega
      · exact e
lemma kx {v:Y W}(h:∀ w∈v,w.r≠0):k6 v=0 :=
 Nat.eq_zero_of_le_zero (jx λ w hw hr=>absurd hr (h w hw))
lemma ab5 {R0 R1:ℕ->ℕ}{m T:ℕ}(h3:∀ d a b,(R1 a=0∨R1 b=0)->Al R1 d a b){k t:ℕ}{S:I ℕ}(hl:Live R0 m T k t S)(hm:a5 m T k t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) : Live R1 m T k t S∨∃ k0 d a b S1,k=k0+1∧R1 a≠0∧R1 b≠0∧Bi R0 d a b S S1∧Live R0 m T k0 t S1:=by
 induction hl with
 | stop=>exact A5 .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ
  have n:a^^^m∉C m (Q∪((insert a U:I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[E3,D4,F7] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A5 (A6 (by simp[hx]))
  have h0:a^^^m∉U:=λ h=>n (A5 (A6 (by simp[h])));have f:R1 (a^^^m)=0:=by by_contra h;exact n (A5 (A5 h))
  have h1:a5 m T k t (C m (Q∪((insert (a^^^m) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (A5 (A6 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A6 (A5 (A5 hx))
   · simp only[E3,D4,F7] at hx
     rcases hx with rfl|hx
     · exact A5 rfl
     · exact A6 (A5 (A6 (by simp[hx])))
   · exact A6 (A6 hx)
  rcases ih h1 with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,v⟩,hl1⟩
  · exact A5 (.un h)
  · have nx:x≠a^^^m:=λ e=>hx (e ▸ f);have ny:y≠a^^^m:=λ e=>hy (e ▸ f)
    have h2:a^^^m∈V:=by
     have:a^^^m∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
     ext z;by_cases hz:z=a^^^m
     · subst hz;simp[h0,C1 nx,C1 ny]
     · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A4,hz,E6,G7,ne_eq,G5,true_and] at this⊢
       exact this
    refine A6 ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,v⟩,?_⟩
    · rw[eU];ext z;simp only[A4];grind
    · ext z;simp only[A4];grind
    · refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[D8,D3 h2]
      rw[this];exact hl1
 | @bi k t d0 a b U hab hal0 hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ;have h4:Bi R0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,hal0⟩
  by_cases hW:R1 a≠0∧R1 b≠0
  · exact A6 ⟨k,d0,a,b,_,rfl,hW.1,hW.2,h4,hl⟩
  have v:Al R1 d0 a b:=h3 _ _ _ (by by_contra hc;push Not at hc;exact hW hc)
  have n:op d0 a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[E3,D4,F7] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A5 (A6 (by simp[hx]))
  have h0:op d0 a b∉U:=λ h=>n (A5 (A6 (by simp[h])));have f:R1 (op d0 a b)=0:=by by_contra h;exact n (A5 (A5 h))
  have h1:a5 m T k t (C m (Q∪((insert (op d0 a b) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (A5 (A6 (by simp))) (A5 (A6 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A6 (A5 (A5 hx))
   · simp only[E3,D4,F7] at hx
     rcases hx with rfl|hx
     · exact A5 rfl
     · exact A6 (A5 (A6 (by simp[hx])))
   · exact A6 (A6 hx)
  rcases ih h1 with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
  · exact A5 (.bi hab v h)
  · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ f);have ny:y≠o:=λ e=>hy (e ▸ f)
    have h2:o∈V:=by
     have:o∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase o)):=by
     ext z;by_cases hz:z=o
     · subst hz;simp[h0,C1 nx,C1 ny]
     · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A4,hz,E6,G7,ne_eq,G5,true_and] at this⊢
       exact this
    refine A6 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
     ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
    · rw[eU];ext z;simp only[A4];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
    · ext z;simp only[A4];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
    · refine .bi hab hal0 ?_
      have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[D8,<-ho,D3 h2]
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
 | bi hab _ _ ih=>exact .bi hab (ti _ _ _) ih
lemma LiveGt.mono {R:ℕ->ℕ}{e f m T k t:ℕ}{S:I ℕ}(h:LiveGt R f m T k t S)(n:e≤ f):LiveGt R e m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi _ _ d _ _ _ hab hg _ ih=>exact .bi (d:=d) hab (hg.imp id λ hh=>by omega) ih
lemma Live.toGt {R:ℕ->ℕ}(f:RR R){e m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):LiveGt R e m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi k t d a b U hab hal _ ih =>refine .bi hab (A5 ?_) ih;by_contra hc;push Not at hc;exact f d a b hc.1 hc.2 hal
lemma Live.toGt0 {R:ℕ->ℕ}{m T k t:ℕ}{S:I ℕ}(f:Live Z0 m T k t S)(h:a5 m T k t (C m S)):LiveGt R 0 m T k t S:=by
 induction f with
 | stop=>exact .stop
 | @un k t a U f ih =>have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;exact .un (ih (hu.min f h).2)
 | @bi k t d a b U hab hal f ih =>have hb:Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have h0:op d a b≠0:=λ e=>hb.fresh f h (by rw[e];simp[C]);exact .bi hab (A6 (by omega)) (ih (hb.min f h).2)
lemma xm {R:ℕ->ℕ}(hR:RR R)(h8:∀ d a b,(R a=0∨R b=0)->Al R d a b){h5 m T:ℕ}{k t:ℕ}{S:I ℕ}(hl:LiveGt R h5 m T k t S)(hm:a5 m T k t (C m ({x|R x≠0}∪(S:Set ℕ)))) : Live R m T k t S∨∃ k0 d a b S1,k=k0+1∧R a≠0∧R b≠0∧h5< op d a b ∧ Bi Z0 d a b S S1∧LiveGt R (op d a b) m T k0 t S1:=by
 induction hl with
 | stop=>exact A5 .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ
  have n:a^^^m∉C m (Q∪((insert a U:I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.toZ0.steps.widen λ x hx=>?_;simp only[E3,D4,F7] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A5 (A6 (by simp[hx]))
  have h1:a^^^m∉U:=λ h=>n (A5 (A6 (by simp[h])));have f:R (a^^^m)=0:=by by_contra h;exact n (A5 (A5 h))
  have v:a5 m T k t (C m (Q∪((insert (a^^^m) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (A5 (A6 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A6 (A5 (A5 hx))
   · simp only[E3,D4,F7] at hx
     rcases hx with rfl|hx
     · exact A5 rfl
     · exact A6 (A5 (A6 (by simp[hx])))
   · exact A6 (A6 hx)
  rcases ih v with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt,⟨hxy,V,e1,rfl,h3⟩,hl1⟩
  · exact A5 (.un h)
  · have nx:x≠a^^^m:=λ e=>hx (e ▸ f);have ny:y≠a^^^m:=λ e=>hy (e ▸ f)
    have h0:a^^^m∈V:=by
     have:a^^^m∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
     ext z;by_cases hz:z=a^^^m
     · subst hz;simp[h1,C1 nx,C1 ny]
     · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A4,hz,E6,G7,ne_eq,G5,true_and] at this⊢
       exact this
    refine A6 ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,hgt,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,h3⟩,?_⟩
    · rw[eU];ext z;simp only[A4];grind
    · ext z;simp only[A4];grind
    · refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[D8,D3 h0]
      rw[this];exact hl1
 | @bi k t d0 a b U hab hgt0 hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ;have h7:Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,ti _ _ _⟩
  have n:op d0 a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.toZ0.steps.widen λ x hx=>?_;simp only[E3,D4,F7] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A5 (A6 (by simp[hx]))
  have h1:op d0 a b∉U:=λ h=>n (A5 (A6 (by simp[h])));have f:R (op d0 a b)=0:=by by_contra h;exact n (A5 (A5 h))
  have v:a5 m T k t (C m (Q∪((insert (op d0 a b) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (A5 (A6 (by simp))) (A5 (A6 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A6 (A5 (A5 hx))
   · simp only[E3,D4,F7] at hx
     rcases hx with rfl|hx
     · exact A5 rfl
     · exact A6 (A5 (A6 (by simp[hx])))
   · exact A6 (A6 hx)
  by_cases hW:R a≠0∧R b≠0
  · have h2:h5< op d0 a b:=hgt0.resolve_left (by push Not;exact hW)
    rcases ih v with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    · exact A6 ⟨k,d0,a,b,_,rfl,hW.1,hW.2,h2,h7,h.toGt hR⟩
    · have h4:op d x y≠op d0 a b:=by
       intro e;have h9:Bi Z0 d x y (insert (op d0 a b) U) (insert (op d x y) V):=⟨hxy,V,e1,rfl,hal'⟩;exact h9.fresh hl1.toZ0 (v.mono (t9 G2)) (a8 _ _ (by rw[e];simp))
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
         · subst hz;simp[h1,C1 nx,C1 ny]
         · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
           simp only[A4,hz,E6,G7,ne_eq,G5,true_and] at this⊢
           exact this
        refine A6 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
         ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
        · rw[eU];ext z;simp only[A4];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
        · ext z;simp only[A4];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
        · refine .bi (d:=d0) hab (A6 hlt) ?_
          have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[D8,<-ho,D3 h0]
          rw[this];exact hl1
      · refine A6 ⟨k0+1,d0,a,b,insert (op d0 a b) U,rfl,hW.1,hW.2,h2,h7,?_⟩;rw[e1];exact .bi (d:=d) hxy (A6 hgt) (hl1.mono (le_of_lt hgt))
  · have h6:R a=0∨R b=0:=by by_contra hc;push Not at hc;exact hW hc
    have h3:Al R d0 a b:=h8 _ _ _ h6
    rcases ih v with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    · exact A5 (.bi hab h3 h)
    · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ f);have ny:y≠o:=λ e=>hy (e ▸ f)
      have h0:o∈V:=by
       have:o∈insert x (insert y V):=by rw[<-e1];simp
       simp at this;rcases this with h|h|h
       · exact absurd h.symm nx
       · exact absurd h.symm ny
       · exact h
      have eU:U=insert x (insert y (V.erase o)):=by
       ext z;by_cases hz:z=o
       · subst hz;simp[h1,C1 nx,C1 ny]
       · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
         simp only[A4,hz,E6,G7,ne_eq,G5,true_and] at this⊢
         exact this
      refine A6 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
       ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
      · rw[eU];ext z;simp only[A4];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
      · ext z;simp only[A4];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
      · refine .bi (d:=d0) hab (A5 h6) ?_
        have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[D8,<-ho,D3 h0]
        rw[this];exact hl1
lemma ct {R0 R1:ℕ->ℕ}{m T:ℕ}(h1:∀ d a b,(R1 a=0∨R1 b=0)->Al R1 d a b){k t:ℕ}{f:J}{a b:ℕ}{S S1:I ℕ}(h6:R1 a=0∨R1 b=0)(hb:Bi R0 f a b S S1)(hl:Live R0 m T k t S1)(hm:a5 m T (k+1) t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) : Live R1 m T k t S1∨∃ k0 d x y S',k+1=k0+1∧R1 x≠0∧R1 y≠0∧Bi R0 d x y S S'∧Live R0 m T k0 t S':=by
 obtain⟨h2,U,rfl,rfl,n⟩:=hb;set Q:Set ℕ:={x|R1 x≠0} with hQ
 have h0:op f a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
  intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[E3,D4,F7] at hx
  rcases hx with rfl|hx
  · exact hg
  · exact A5 (A6 (by simp[hx]))
 have h3:op f a b∉U:=λ h=>h0 (A5 (A6 (by simp[h])));have v:R1 (op f a b)=0:=by by_contra h;exact h0 (A5 (A5 h))
 have h4:a5 m T k t (C m (Q∪((insert (op f a b) U:I ℕ):Set ℕ))):=by
  intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=f) (a:=a) (b:=b) (A5 (A6 (by simp))) (A5 (A6 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
  · exact A6 (A5 (A5 hx))
  · simp only[E3,D4,F7] at hx
    rcases hx with rfl|hx
    · exact A5 rfl
    · exact A6 (A5 (A6 (by simp[hx])))
  · exact A6 (A6 hx)
 rcases ab5 h1 hl h4 with h|⟨k0,d,x,y,S2,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
 · exact A5 h
 · set o:=op f a b with ho;have nx:x≠o:=λ e=>hx (e ▸ v);have ny:y≠o:=λ e=>hy (e ▸ v)
   have h5:o∈V:=by
    have:o∈insert x (insert y V):=by rw[<-e1];simp
    simp at this;rcases this with h|h|h
    · exact absurd h.symm nx
    · exact absurd h.symm ny
    · exact h
   have eU:U=insert x (insert y (V.erase o)):=by
    ext z;by_cases hz:z=o
    · subst hz;simp[h3,C1 nx,C1 ny]
    · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
      simp only[A4,hz,E6,G7,ne_eq,G5,true_and] at this⊢
      exact this
   refine A6 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
    ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
   · rw[eU];ext z;simp only[A4];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
   · ext z;simp only[A4];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
   · refine .bi h2 n ?_
     have:insert (op f a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[D8,<-ho,D3 h5]
     rw[this];exact hl1
lemma u7 {R0:ℕ->ℕ}{m T a k t:ℕ}{d:J}{x y:ℕ}{S S1 S2:I ℕ}(hu:Un m a S S1)(f:a^^^m∉S)(nx:x≠a^^^m)(ny:y≠a^^^m)(hb:Bi R0 d x y S1 S2)(hl:Live R0 m T k t S2) : ∃ S',Bi R0 d x y S S'∧Live R0 m T (k+1) (t+1) S':=by
 obtain⟨U,eS,e⟩:=hu;obtain⟨h0,V,e1,e2,hal'⟩:=hb;have n:a^^^m∉U:=λ h=>f (by rw[eS];simp[h])
 have v:a^^^m∈V:=by
  have:a^^^m∈insert x (insert y V):=by rw[<-e1,e];simp
  simp at this;rcases this with h|h|h
  · exact absurd h.symm nx
  · exact absurd h.symm ny
  · exact h
 have eU:U=insert x (insert y (V.erase (a^^^m))):=by
  ext z;by_cases hz:z=a^^^m
  · subst hz;simp[n,C1 nx,C1 ny]
  · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[<-e,e1]
    simp only[A4,hz,E6,G7,ne_eq,G5,true_and] at this⊢
    exact this
 refine⟨insert a (insert (op d x y) (V.erase (a^^^m))),
  ⟨h0,insert a (V.erase (a^^^m)),?_,?_,hal'⟩,?_⟩
 · rw[eS,eU];ext z;simp only[A4];grind
 · ext z;simp only[A4];grind
 · refine .un ?_
   have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[D8,D3 v]
   rw[this,<-e2];exact hl
lemma StOk.frz {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S):StOk P T l k t z (frz v) S:=by obtain⟨b,h1,h2,h3⟩:=d.bud;refine⟨xp d.rep,xq d.wok,se d.good,sf d.spok,b,h1,h2,?_⟩;rw[h3];exact i6 λ j _=>by rw[xn]
lemma sq (F:ℕ->ℕ->ℕ->ℕ->Y W->J)(l m g k t z n o d:ℕ)(v:Y W)(y:ℕ)(h:mv F l m g k t z n o d v y=false) : s0 (F (k - 1) t) (pos' t) m g (k - t - y) n o d z v bw=false ∧ ∀ s,t=s+1->bp (pos' s) l (λ q n1 z v=>es s l (k - s) n1 v (λ o1 tw1 y => bif s0 (F (k - 2) s) (pos' s) m g (k - 1 - s - y) n1 o1 tw1 z v (eh q) then true else prd s (λ s=>bp (pos' s) l (λ q' n2 z v=>es s l (k - 1 - s) n2 v (λ o2 tw2' y => s0 (F (k - 3) s) (pos' s) m g (k - 2 - s - y) n2 o2 tw2' z v (ej q q'))) m g (k - 1 - s - y) n1 z (q+1) v))) m g (k - s - y) n z 0 (frz v)=false:=by
 change(@Bool.rec (λ_=>J) (prd t (λ s=>(λ v'=>bp (pos s) l (λ q n1 z v=>es s l (k - s) n1 v (λ o1 tw1 y =>
   (@Bool.rec (λ_=>J) (prd s (λ s=>bp (pos s) l (λ q' n2 z v=>es s l (k - 1 - s) n2 v (λ o2 tw2' y =>
    s0 (F (k - 3) s) (pos s) m g (k - 2 - s - y) n2 o2 tw2' z v (ej q q')))
    m g (k - 1 - s - y) n1 z (q+1) v)) true
    (s0 (F (k - 2) s) (pos s) m g (k - 1 - s - y) n1 o1 tw1 z v (eh q)):J))) m g (k - s - y) n z 0 v')
   (frz v))) true
   (s0 (F (k - 1) t) (pos t) m g (k - t - y) n o d z v bw):J)=false at h
 simp only[bR,v8] at h
 cases h1:s0 (F (k - 1) t) (pos' t) m g (k - t - y) n o d z v bw with
 | true=>rw[h1] at h;simp at h
 | false =>
  rw[h1,A9] at h;refine⟨rfl,?_⟩;rintro s rfl;dsimp only[prd] at h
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
lemma su {h5:ℕ}{f:ℕ->ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_124738__k15.X->V_meta_124738__k15.X->J)->Y V_meta_124738__k15.X->J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(h0:S'.card≤ e)(hb:Bi R d' x y S S')(hl:Live R m T k' t S')(h4:h5< op d' x y)(h6:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (w5 d l (d5 d l v) (f6 d v)) -> h (w5 d l (d5 d l v) (f6 d v) a) (w5 d l (d5 d l v) (f6 d v) c)=false∨h (w5 d l (d5 d l v) (f6 d v) c) (w5 d l (d5 d l v) (f6 d v) a)=false)(hp:db h5 f d m g e n (d5 d l v) (f6 d v) z v go=false):∃ z' r,f r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw[sv _ _ _ l _ _ _ _ _ _ _ _ hs.spok] at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases h6 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=n7 X hs hm hk hd hn h0 hb hl ha hc (λ_=>by rw[p9];exact h4) h
   exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,p9],by rw[e,jy]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=n7 X hs hm hk hd hn h0 hb.symm hl hc ha (λ_=>by rw[p9,f9];exact h4) h
   exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,p9,f9],by rw[e,jy]⟩) id⟩
lemma ap {f:ℕ->ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_124738__k15.X->V_meta_124738__k15.X->J)->Y V_meta_124738__k15.X->J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(h4:S'.card≤ e)(hb:Bi R d' x y S S')(hl:Live R m T k' t S')(h5:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (w5 d l (d5 d l v) (f6 d v)) -> h (w5 d l (d5 d l v) (f6 d v) a) (w5 d l (d5 d l v) (f6 d v) c)=false∨h (w5 d l (d5 d l v) (f6 d v) c) (w5 d l (d5 d l v) (f6 d v) a)=false)(hp:s0 f d m g e n (d5 d l v) (f6 d v) z v go=false):∃ z' r,f r.length z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw[ya _ _ l _ _ _ _ _ _ _ _ hs.spok] at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases h5 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=n7 X hs hm hk hd hn h4 hb hl ha hc (λ h0=>by simp at h0) h
   exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,p9],by rw[e,jy]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=n7 X hs hm hk hd hn h4 hb.symm hl hc ha (λ h0=>by simp at h0) h
   exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,p9,f9],by rw[e,jy]⟩) id⟩
lemma gb {R:ℕ->ℕ}(hR:RR R){F:ℕ->ℕ->ℕ->ℕ->Y W->J}(hF:∀ {R':ℕ->ℕ},RR R'->∀ (k t z:ℕ) (v:Y W) (S:I ℕ),F k t v.length z v=false->StOk P T l k t z v S->yk R' v->∀ k'≤ k,¬ Min R' m T k' t S){k t z y:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(a1:yk R v)(hlen:2≤ v.length)(h:mv F l m g k t z v.length (d5 (pos' t) l v) (f6 (pos' t) v) v y=false):∀ k'≤ k,Min R m T k' t S->(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S))->False:=by
 intro k' hk hm hy;obtain⟨hA,hN⟩:=sq F l m g k t z v.length (d5 (pos' t) l v) (f6 (pos' t) v) v y h;have q0:=hs.rep.card
 have q6:∀ {R':ℕ->ℕ} {v r:Y W} {o:ℕ},yk R' v->(∀ w∈r,(w.s=o∧w.r=0)∨w∈v)->yk R' r:=by
  intro R' v r o hv hr w hw
  rcases hr w hw with ⟨_,h⟩|h
  · exact A5 h
  · exact hv w h
 have q7:∀ {R':ℕ->ℕ} {v r:Y W} {a:W},yk R' v->(∀ w∈r,w=g7 l m a∨w∈v)->yk R' r:=by
  intro R' v r o hv hr w hw
  rcases hr w hw with h|h
  · exact A5 (by rw[h];rfl)
  · exact hv w h
 have q3:∀ {k0:ℕ} {d:J} {a b:ℕ} {S1:I ℕ},k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->False:=by
  intro k0 d a b S1 hk' hb hl;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
  obtain⟨z',r,hf,b0,h0⟩:=ap X hs hm (by omega) rfl rfl (NK.sizeB q0 hm hk hb hl hy) hb hl (λ h xs hp a c ha hc hax hcy hxs=>by
   subst hxs;refine eg hp (C2 ha) (C2 hc) ?_ ?_
   · intro e;have:a.s=c.s:=congrArg V_meta_124738__k15.X.s e;exact hb.1 (by rw[<-hax,<-hcy,this])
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
 have a2:yk R1 (frz v):=by intro w hw;right;obtain⟨w0,x1,rfl⟩:=an hw;have x2:w0.s∈S:=hs.rep.mem.2 ⟨w0,x1,rfl⟩;simp[R1,x2]
 rcases ij k' t S hm (by omega) with
  ⟨k0,d,a,b,S1,rfl,hb,hl⟩|⟨k0,t0,a,d,c,S1,S2,rfl,rfl,hu,hb,hl⟩ |
  ⟨k0,t0,a,a',d,S1,S2,S3,rfl,rfl,hu,hne,hu',hb,hl⟩
 · exact q3 rfl hb hl
 · obtain⟨k,rfl⟩:∃ j,k=j+2:=⟨k - 2,by omega⟩;have q1:=hb.live hl;have h4:a^^^m∉S:=λ h=>hu.fresh q1 hm.2 (a8 _ _ (by simpa using h))
   have v3:a5 m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S1:Set ℕ))):=by
    intro q u hu' hq hqt hsol;refine hm.2 (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (a8 _ _ (by simpa using hu.sub.1)) (hsol.widen ?_));rintro x ((hx|hx)|hx)
    · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
      exact A6 (A5 h9)
    · have q5:=hu.sub.2 hx;simp only[A4] at q5
      rcases q5 with rfl|q5
      · exact A5 rfl
      · exact A6 (A5 q5)
    · exact A6 (A6 hx)
   have f2:R1 (a^^^m)=0∨R1 c=0:=A5 (by simp[R1,h4])
   rcases ct h5 f2 hb hl v3 with hl'|⟨k1,d',x,y,S1',hk1,hx,b1,f,hl1'⟩
   · have f:Bi R1 d (a^^^m) c S1 S2:=by
      obtain⟨c4,U,e1,e2,_⟩:=hb;exact⟨c4,U,e1,e2,h5 _ _ _ (A5 (by simp[R1,h4]))⟩
     have a4:=hs.frz;obtain⟨wa,u4,rfl⟩:=a4.rep.mem.1 hu.sub.1;have h2:=hN t0 rfl;obtain⟨z1,r1,h3,n,q2⟩:=s5 X (k:=k+1) a4 hm (by omega) (jv v).symm (NK.sizeU q0 hm hk hu q1 hy) hu q1 u4 (by omega) h2;have h6:Min R1 m T (k0+1) t0 S1:=⟨f.live hl',(hu.min q1 hm.2).2⟩;obtain⟨y1,c3,v1⟩:=l6 X n h6 (by omega);have h3:=(c3 _).symm.trans h3;beta_reduce at h3;rw[Bool.cond_eq_ite] at h3
     split_ifs at h3 with hf2
     rw[Bool.not_eq_true] at hf2
     obtain⟨z',r,hf,b0,h0⟩:=ap X n h6 (by omega) rfl rfl (NK.sizeB n.rep.card h6 (by omega) f hl' v1) f hl' (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact A5 (ei (by rw[List.map_map];simpa[Function.comp_def,w5] using n.rep.1) hp (C2 ha) hax (C2 hc) (λ e=>f.1 (by rw[<-hcy,<-e];rfl)))) hf2
     exact hF v2 _ _ _ _ _ hf b0 (q6 (q7 a2 q2) h0) k0 (by simpa using hk) (f.min hl' h6.2)
   · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
     have c0:y∈S:=by by_contra h';simp[R1,h'] at b1
     obtain⟨S',f0,u1⟩:=u7 hu h4 (λ e=>h4 (e ▸ h9)) (λ e=>h4 (e ▸ c0)) f hl1';exact q3 (by omega) f0 u1
 · obtain⟨k,rfl⟩:∃ j,k=j+3:=⟨k - 3,by omega⟩;have q1:=hb.live hl;have a3:=hu'.live q1;have h4:a^^^m∉S:=λ h=>hu.fresh a3 hm.2 (a8 _ _ (by simpa using h));have c2:a'^^^m∉S1:=λ h=>hu'.fresh q1 (hu.min a3 hm.2).2 (a8 _ _ (by simpa using h))
   have c1:a'^^^m∉S:=by
    intro h0
    have u3:a'^^^m≠a:=by intro eq;apply hne;have:=congrArg (·^^^m) eq;rw[Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at this;exact this
    obtain⟨U,eS,w1⟩:=hu;rw[eS,A4] at h0
    rcases h0 with h1|h1
    · exact u3 h1
    · exact c2 (by rw[w1];simp[h1])
   have v4:a5 m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S2:Set ℕ))):=by
    intro q u hu1 hq hqt hsol
    refine hm.2 (q+2) (u+2) (by omega) (by omega) (by omega)
     (.un (a:=a) (a8 _ _ (by simpa using hu.sub.1))
      (.un (a:=a') (by
       have h1:=hu.sub.2 hu'.sub.1;simp only[A4] at h1
       rcases h1 with rfl|h1
       · exact A5 rfl
       · exact A6 (a8 _ _ (by simpa using h1))) (hsol.widen ?_)))
    rintro x ((hx|hx)|hx)
    · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
      exact A6 (A6 (A5 h9))
    · have h8:=hu'.sub.2 hx;simp only[A4] at h8
      rcases h8 with rfl|h8
      · exact A5 rfl
      · have h7:=hu.sub.2 h8;simp only[A4] at h7
        rcases h7 with rfl|h7
        · exact A6 (A5 rfl)
        · exact A6 (A6 (A5 h7))
    · exact A6 (A6 (A6 hx))
   have f2:R1 (a^^^m)=0∨R1 (a'^^^m)=0:=A5 (by simp[R1,h4])
   rcases ct h5 f2 hb hl v4 with hl'|⟨k1,d',x,y,S2',hk1,hx,b1,hb2,hl2'⟩
   · have f:Bi R1 d (a^^^m) (a'^^^m) S2 S3:=by
      obtain⟨c4,U,e1,e2,_⟩:=hb;exact⟨c4,U,e1,e2,h5 _ _ _ (A5 (by simp[R1,h4]))⟩
     have a4:=hs.frz;obtain⟨wa,u4,rfl⟩:=a4.rep.mem.1 hu.sub.1;have h2:=hN (t0+1) rfl;obtain⟨z1,r1,h3,n,q2⟩:=s5 X (k:=k+2) a4 hm (by omega) (jv v).symm (NK.sizeU q0 hm hk hu a3 hy) hu a3 u4 (by omega) h2;have h6:Min R1 m T (k0+2) (t0+1) S1:=⟨hu'.live (f.live hl'),(hu.min a3 hm.2).2⟩;obtain⟨y1,c3,v1⟩:=l6 X n h6 (by omega);have h3:=(c3 _).symm.trans h3;beta_reduce at h3;rw[Bool.cond_eq_ite] at h3
     split_ifs at h3 with hf2
     obtain⟨wa',hwa',rfl⟩:=n.rep.mem.1 hu'.sub.1;obtain⟨z2,r2,b2,q4,u2⟩:=s5 X (k:=k+1) n h6 (by omega) rfl (NK.sizeU n.rep.card h6 (by omega) hu' (f.live hl') v1) hu' (f.live hl') hwa' (by omega) h3;have b3:Min R1 m T (k0+1) t0 S2:=⟨f.live hl',(hu'.min (f.live hl') h6.2).2⟩;obtain⟨y2,w2,hy2⟩:=l6 X q4 b3 (by omega);have b2:=(w2 _).symm.trans b2;beta_reduce at b2
     obtain⟨z',r,hf,b0,h0⟩:=ap X q4 b3 (by omega) rfl rfl (NK.sizeB q4.rep.card b3 (by omega) f hl' hy2) f hl' (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact A5 (ek (by rw[List.map_map];simpa[Function.comp_def,w5] using q4.rep.1) hp (C2 ha) hax (C2 hc) hcy)) b2
     exact hF v2 _ _ _ _ _ hf b0 (q6 (q7 (q7 a2 q2) u2) h0) k0 (by simpa using hk) (f.min hl' b3.2)
   · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
     have c0:y∈S:=by by_contra h';simp[R1,h'] at b1
     obtain⟨S1',hb1',hl1'⟩:=u7 hu' c2 (λ e=>c1 (e ▸ h9)) (λ e=>c1 (e ▸ c0)) hb2 hl2';obtain⟨S',f0,u1⟩:=u7 hu h4 (λ e=>h4 (e ▸ h9)) (λ e=>h4 (e ▸ c0)) hb1' hl1';exact q3 (by omega) f0 u1
theorem ir : ∀ (fuel:ℕ) {R:ℕ->ℕ},RR R->∀ (k t z:ℕ) (v:Y W) (S:I ℕ),ci l m g fuel k t v.length z v=false->StOk P T l k t z v S->yk R v -> ∀ k'≤ k,¬ Min R m T k' t S:=by
 intro fuel
 induction fuel with
 | zero =>intro R _ k t z v S h hs _ k' hk hm;change e9 (pos t) l (k+1 - t) v.length v=false at h;rw[v8,e5 X hs hm hk] at h;exact Bool.noConfusion h
 | succ fuel ih =>
  intro R hR k t z v S h hs hcod k' hk hm;change(@Bool.rec (λ_=>J) (es t l (k+1 - t) v.length v (λ o tw2 y=>mv (ci l m g fuel) l m g k t z v.length o tw2 v y)) (e9 (pos t) l (k+1 - t) v.length v) (Nat.ble v.length 1):J)=false at h;rw[bR,v8] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw[h0,A8,e5 X hs hm hk] at h;exact Bool.noConfusion h
  | false =>
   rw[h0,cond_false] at h
   have d:2≤ v.length:=by by_contra hc;rw[B9 (by omega)] at h0;simp at h0
   obtain⟨y,e,f⟩:=l6 X hs hm hk;have hy:=(e _).symm.trans h;beta_reduce at hy;exact gb X hR (λ hR'=>ih hR') hs hcod d hy k' hk hm f
end sound
lemma NK.toR {m T k t:ℕ}{S:I ℕ}(h:NK Z0 m T k t S):NK R m T k t S :=
 ⟨λ d a b S1 k0 e hb hl=>h.1 d a b S1 k0 e (hb.rel λ d a b _=>ti d a b) (hl.rel λ d a b _=>ti d a b),
  λ a S1 k0 t0 e e' hu hl=>h.2 a S1 k0 t0 e e' hu (hl.rel λ d a b _=>ti d a b)⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma df {R:ℕ->ℕ}(hR:RR R)(h8:∀ d a b,(R a=0∨R b=0)->Al R d a b){K:ℕ}{f:ℕ->ℕ->ℕ->ℕ->Y W->J}(hF:∀ (k t z:ℕ) (v:Y W) (S:I ℕ),f k t v.length z v=false->StOk P T l k t z v S->(∀ w∈v,w.r=R w.s) -> ∀ n≤ k,LiveGt R (k6 v) m T n t S->a5 m T n t (C m ({x|R x≠0}∪(S:Set ℕ)))->False){k t z y:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(h3:∀ w∈v,w.r=R w.s)(h6:2≤ v.length){n:ℕ}(hk:n≤ k)(hl:LiveGt R (k6 v) m T n t S)(h0:a5 m T n t (C m ({x|R x≠0}∪(S:Set ℕ))))(hy:y=0∨(y=1∧v.length+t=k∧NK Z0 m T n t S))(h2:mv (ci l m g K) l m g k t z v.length (d5 (pos' t) l v) (f6 (pos' t) v) v y=false)(h1:∀ (k0:ℕ) (d:J) (a b:ℕ) (S1:I ℕ),n=k0+1->R a≠0->R b≠0->k6 v< op d a b -> Bi Z0 d a b S S1->Live Z0 m T k0 t S1 -> ∃ z' r,f (k - 1) t r.length z' r=false∧StOk P T l (k - 1) t z' r S1∧∀ w∈r,(w.s=op d a b∧w.r=0)∨w∈v):False:=by
 have h7:Min Z0 m T n t S:=⟨hl.toZ0,h0.mono (t9 G2)⟩
 rcases xm hR h8 hl h0 with hlR|⟨k0,d,a,b,S1,rfl,ha,hb',hlt,hb,hl1⟩
 · exact gb X hR (λ hR'=>ir X K hR') hs (λ w hw=>A6 (h3 w hw)) h6 h2 n hk ⟨hlR,h7.2⟩ (hy.imp id λ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 · obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;obtain⟨z',r,hf,q0,h4⟩:=h1 k0 d a b S1 rfl ha hb' hlt hb hl1.toZ0
   have h9:R (op d a b)=0:=by
    by_contra hne;refine h0 k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen λ x hx=>?_);have e:=hb.sub.2.2 hx;simp only[A4] at e
    rcases e with rfl|e
    · exact A5 (A5 hne)
    · exact A5 (A6 e)
   have h5:k6 r≤ op d a b:=jx λ w hw hr0=>by
    rcases h4 w hw with ⟨e1,_⟩|hwv
    · omega
    · have q4:w.s≤ k6 v:=ga hwv hr0;omega
   refine hF _ _ _ _ _ hf q0 ?_ k0 (by simpa using hk) (hl1.mono h5) ?_
   · intro w hw
     rcases h4 w hw with ⟨e1,e2⟩|h
     · rw[e1,e2,h9]
     · exact h3 w h
   · intro q u hu' hq hqt hs';refine h0 (q+1) u hu' (by omega) (by omega) (.bi (d:=d) (a:=a) (b:=b) (A5 (A6 hb.sub.1)) (A5 (A6 hb.sub.2.1)) (hs'.widen ?_));rintro x ((hx|hx)|hx)
     · exact A6 (A5 (A5 hx))
     · have e:=hb.sub.2.2 hx;simp only[A4] at e
       rcases e with rfl|e
       · exact A5 rfl
       · exact A6 (A5 (A6 e))
     · exact A6 (A6 hx)
lemma or_false' {a b:J}(h:(@Bool.rec (λ_=>J) b true a:J)=false):a=false∧b=false:=by
 clear X
 cases a<;>simp_all
theorem fy {R:ℕ->ℕ}(hR:RR R)(h4:∀ d a b,(R a=0∨R b=0)->Al R d a b){K:ℕ}:∀ (fuel k t z:ℕ) (v:Y W) (S:I ℕ), f7 l m g K fuel k t v.length z v=false->StOk P T l k t z v S->(∀ w∈v,w.r=R w.s) -> ∀ k'≤ k,LiveGt R (k6 v) m T k' t S->a5 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))->False:=by
 intro fuel
 induction fuel with
 | zero =>intro k t z v S h hs _ k' hk hl hmW;change e9 (pos t) l (k+1 - t) v.length v=false at h;have f:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (t9 G2)⟩;rw[v8,e5 X hs f hk] at h;exact Bool.noConfusion h
 | succ fuel ih =>
  intro k t z v S h hs hcod k' hk hl hmW
  change(@Bool.rec (λ_=>J) (es t l (k+1 - t) v.length v (λ o tw2 y=>@Bool.rec (λ_=>J) (mv (ci l m g K) l m g k t z v.length o tw2 v y) true
    (db (k6 v) (f7 l m g K fuel (k - 1) t) (pos t) m g (k - t - y) v.length o tw2 z v iz))) (e9 (pos t) l (k+1 - t) v.length v) (Nat.ble v.length 1):J)=false at h
  rw[bR,v8] at h
  cases h0:Nat.ble v.length 1 with
  | true =>have f:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (t9 G2)⟩;rw[h0,A8,e5 X hs f hk] at h;exact Bool.noConfusion h
  | false =>
   rw[h0,cond_false] at h
   have h1:2≤ v.length:=by by_contra hc;rw[B9 (by omega)] at h0;simp at h0
   have f:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (t9 G2)⟩;obtain⟨y,h3,h2⟩:=l6 X hs f hk;have hy:=(h3 _).symm.trans h;beta_reduce at hy;obtain⟨h7,h8⟩:=or_false' X hy;refine df X hR h4 ih hs hcod h1 hk hl hmW h2 h8 λ k0 d a b S1 hk' ha hb' hlt hb hl1=>?_;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;have n:=hs.rep.card
   exact su X hs f (by omega) rfl rfl (NK.sizeB n f hk hb hl1 h2) hb hl1 hlt (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs;have h5:wa.r≠0:=by rw[hcod wa hwa,hax];exact ha
    have h6:wc.r≠0:=by rw[hcod wc hwc,hcy];exact hb'
    exact lh hp (dv (C2 hwa) (z8 h5)) (dv (C2 hwc) (z8 h6)) (λ e=>hb.1 (by rw[<-hax,<-hcy];exact congrArg V_meta_124738__k15.X.s e))) h7
end sound
def rawP : List ℕ:=[0x1fffeffff0000180000c00006000030000180000c00006000030000180000c00006000030000180000c000060000300000000000078003c001e000f00078003c001e000f00078003c001e000f00078003c001e000f00078003c001e000f0000000000000000000000000000000000000000000000000000000000000007ffffbffffdffffefffff00000003f,0x7fffbfffdfffeffff7fffbfffc000000000007e0003f0001f8000fc0007e0003f0001f8000fc0007e0003f0001f8000fc0007e0003f0001f8000fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0,0x3fffdfffeffff000000000000000000000000000000000000380001c0000e000070000380001c0000e000070000380001c0000e000070000380001c0000e00007000000000000038001c000e000700038001c000e000700038001c000e000700038001c000e000700038001c000e00070000000000000000000000000000000000000000000000003ffffdffffefffff00000000000000000000000003f000,0x1fffeffff7fff8000000000000000000000000000000000000000000000001c0000e000070000380001c0000e000070000380001c0000e000070000380001c0000e000070000380000000000001c000e000700038001c000e000700038001c000e000700038001c000e000700038001c000e000700038000000000000000000000000000000001ffffefffff7ffff8000000000000000000000000000000000000000fc0000,0x7fffbfffc0000000000000000000000000000000000000000000000000000000000006000030000180000c00006000030000180000c00006000030000180000c00006000030000180000c0000000000001e000f00078003c001e000f00078003c001e000f00078003c001e000f00078003c001e000f00078003c0000000000001ffffefffff7ffffbffffc000000000000000000000000000000000000000000000000000003f000000,0x7fffbfffdfffeffff00000000000000000000000000000000000000000000000000000000000000000000780003c0001e0000f0000780003c0001e0000f0000780003c0001e0000f0000780003c0001e0000f00000000000006000300018000c0006000300018000c0006000300018000c0006000300018000c0006000300018000c0007ffffbffffc0000000000000000000000000000000000000000000000000000000000000000000000000fc0000000,0x3fffc000000007fff80000000000000000000000000000000003fffc000000000240201201009008048040240201201009008048040240201201009008048040240201201009008048040000000002008900448022401120089004480224011200890044802240112008900448022401120089004480224011000003ffffc00000000000000000000000000000000000000000000000fffff0000000000000000fffff041041041,0xffff0000000000000ffff000000000000000007fff800000000000000884004420022100110800884004420022100110800884004420022100110800884004420022100110800000000042012100908048402420121009080484024201210090804840242012100908048402420121009080484027ffff8000000000000000000003ffffc000000000000000000000000000000000000000001ffffe00000082082082,0xffff00000000000000000000000001fffe00000000000000000ffff0000000000000000008108040840204201021008108040840204201021008108040840204201021008108040840204201021000000000004420221011080884044202210110808840442022101108088404420221011080884044202210110808840000000000000000000007ffff80000000000000007ffff8000000000000000000003ffffc0000000000104104104,0x1fffe0000000000001fffe000000000000000000000000000001fffe00000000000000000ffff11010888084440422202111010888084440422202111010888084440422202111010888084440422202100000000008100408020401020081004080204010200810040802040102008100408020401020081004080204010200000000000000000fffff00000000000000000000000000000001ffffe00000000000000000000000000208208208,0x3fffc000000007fff80000000000000000000000000000000003fffc000000000000000000000000024020120100900804804024020120100900804804024020120100900804804024020120100900804804000000000000a4005200290014800a4005200290014800a4005200290014800a4005200290014800a400520029001480000000000000000000000000000000000000fffff000003ffffc00000000007ffff8000000000000000410410410,0x7fff80000000000000000000000000000000003fffc000000007fff8000000000000000000001fffe0000402412012090090480482402412012090090480482402412012090090480482402412012090090480482000000000110008800440022001100088004400220011000880044002200110008800440022001100088004400220000000000001ffffe0000000000000001ffffe00000000000000000000000000000000000000000000000820820820]
def xw (e:ℕ × ℕ):ℕ:=rawP.getD e.1 0|||rawP.getD e.2 0
def v9 (E:List (ℕ × ℕ)):List ℕ:=rawP++E.map xw
def six : List (ℕ × ℕ):=[]
def yd : List ℕ:=v9 six
def FPM : ℕ:=2 ^ 36 - 1
def ad0 : ℕ:=2 ^ NN - 1
def TG : ℕ:=0x7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7fffbfffdfffeffff7ffffbffffdffffefffff7ffffbffffdffffefffff7ffffbffffdffffefffff7ffffbffffdffffefffff0eed19017
def KL : List ℕ:=[0x78003c001e000f00078003c001e000f00078003c001e000f00078003c001e000f00078003dfffeffff0000180000c00006000030000180000c00006000030000180000c00006000037ffffbffffdffffefffff00000003f,0x7fffbfffdfffeffff7fffbfffc000000000007e0003f0001f8000fc0007e0003f0001f8000fc0007e0003f0001f8000fc0007e0003f0001f8000fc000000fc0,0x38001c000e000700038001c000e0007000383fffdfffeffff0038001c000e000700038001c000e0007000380001c0000e000070000380001c0000e0000700003803ffffdffffefffff00380001c0000e000070000003f000,0x1c000e000700038001c000e01fffeffff7fff80e000700038001c000e000700038001c000e000700038001c0000e000070000380001c0000e001ffffefffff7ffff80e000070000380001c0000e0000700003800000fc0000,0x1e000f00078003c007fffbfffc78003c001e000f00078003c001e000f00078003c001e000f00078003c0006000030001ffffefffff7ffffbffffc180000c00006000030000180000c00006000030000180000c00003f000000,0x7fffbfffdfffeffff6000300018000c0006000300018000c0006000300018000c0006000300018000c0007ffffbffffde0000f0000780003c0001e0000f0000780003c0001e0000f0000780003c0001e0000f0000fc0000000,0x200890044802240112008bfffc802240117fff9004480224011200890044802240112008bfffc80224011024023ffffc09008048040240201201009008048040240201201009008fffff0240201201009008fffff041041041,0x420121009080484024201210090804ffff4201210090804ffff420121009080484027fffa1009080484027ffff8044200221001108008843ffffc022100110800884004420022100110800884004421ffffe01108082082082,0x442022101108ffff04420221011080884044202211fffe08840442022101108ffff044202210110808840810804084020420102107ffff84084020420102107ffff8408402042010210081083ffffc2042010210104104104,0x81004081fffe1020081004081fffe102008100408020401020081004081fffe10200810040802040ffff1101088808444042fffff11010888084440422202111010888085ffffe22021110108880844404222021208208208,0xa43fffc029001487fff805200290014800a4005200290014800a43fffc0290014800a400520029001482402012010090080480402402012010090080fffff240203ffffc90080480407ffff9201009008048040410410410,0x7fff88800440022001100088004400220011003fffc440022007fff8880044002200110008801fffe220040241201209ffffe8048240241201209ffffe80482402412012090090480482402412012090090480482820820820]
def ap3 : List ℕ->ℕ->ℕ:=@List.rec _ (λ_=>ℕ->ℕ) (λ_=>0) (λ k _ ih Z=>Nat.lor (@Bool.rec (λ_=>ℕ) 0 k (Nat.beq (Nat.land Z 1) 1)) (ih (Nat.shiftRight Z 1)))
def kz (Z:Nat):Nat:=ap3 KL Z
def lz (Z:ℕ):ℕ:=Nat.land AA (Nat.xor (kz Z) ad0)
def fz (Z:ℕ):ℕ:=Nat.land FPM (Nat.xor (kz Z) ad0)
def mz (Z:ℕ):ℕ:=Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z:ℕ):ℕ:=Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac9 : AA&&&TG=AA:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad4 : TG< 2 ^ NN:=by decide +kernel
lemma cy (Z i:ℕ)(h:(lz Z).testBit i=true):Lg NN (mz Z) (tz Z) i∧AA.testBit i=true:=by
 have hA:AA.testBit i=true:=by simp only[lz,nl,A3,B1] at h;exact h.1
 have hT:TG.testBit i=true:=by have:=congrArg (λ x=>x.testBit i) ac9;simp[hA] at this;exact this
 have m1:(mz Z).testBit i=true:=by simp[mz,no,h]
 have m2:(mz Z).testBit (NN+i)=true:=by simp only[mz,no,C7,Nat.shiftLeft_eq,D9];right;change(lz Z <<< NN).testBit (NN+i)=true;rw[Nat.testBit_shiftLeft];simp[h]
 refine⟨⟨m1,m2,?_,?_⟩,hA⟩
 · simp only[tz,nl,A3,hT,m1];rfl
 · simp only[tz,nl,A3];rw[K2 (lt_of_lt_of_le ad4 (Nat.pow_le_pow_right (by omega) (by omega)))];rfl
def au (w o:ℕ)(s:ℕ × ℕ):Bool := Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) 0||Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tc : yd.all (λ w=>gl.all (au w 0)&&gm.all (au w NN))=true:=by decide +kernel
lemma cc {w o:ℕ}{s:ℕ × ℕ}(h:au w o s=true){i j:ℕ}(e:s.1< i)(f:i< s.2)(k:s.1< j)(n:j< s.2) : w.testBit (o+i)=w.testBit (o+j):=by
 have d:∀ i,s.1< i->i< s.2->w.testBit (o+i)=((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1):=by intro i e f;rw[H5,C8,show o+s.1+1+(i - s.1 - 1)=o+i by omega];simp[show i - s.1 - 1< s.2 - s.1 - 1 by omega]
 rw[d i e f,d j k n];simp only[au,D9,G6] at h
 rcases h with h|h<;>rw[h]
 · simp
 · rw[Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one];simp[show i - s.1 - 1< s.2 - s.1 - 1 by omega,show j - s.1 - 1< s.2 - s.1 - 1 by omega]
lemma lv {w:ℕ}(d:w∈yd)(Z:ℕ):cg (lz Z) (w&&&mz Z):=by
 have h:=E1.1 tc w d;simp only[B1,E1] at h;refine⟨λ i j hij h1 h2=>?_,λ i j hij h1 h2=>?_⟩<;>obtain⟨s,hs,a1,a2,a3,a4⟩:=hij
 · have:=cc (h.1 s hs) a1 a2 a3 a4;simp only[Nat.zero_add] at this;rw[A3,A3,this,(cy Z i h1).1.1,(cy Z j h2).1.1]
 · have:=cc (h.2 s hs) a1 a2 a3 a4;rw[A3,A3,this,(cy Z i h1).1.2.1,(cy Z j h2).1.2.1]
noncomputable section
def pL (L:List ℕ):ℕ:=@List.rec _ (λ_=>ℕ) 0 (λ d _ ih=>Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma kd (d:ℕ)(L:Y ℕ):pL (d :: L)=2 ^ 5*pL L+d:=by change(pL L <<< 5)+d=_;rw[Nat.shiftLeft_eq];ring
lemma yq (L:Y ℕ):pL L=pk L.length (λ j=>L.getD j 0):=by
 induction L with
 | nil=>simp[pL,pk]
 | cons d L ih =>rw[kd,ih,pk,pk,G3,Finset.sum_range_succ',Finset.mul_sum];simp only[Nat.mul_zero,pow_zero,mul_one,List.getD_cons_zero,List.getD_cons_succ];congr 1;refine Finset.sum_congr rfl λ j _=>?_;rw[show 5*(j+1)=5*j+5 by ring,pow_add];ring
lemma ta {L:Y ℕ}(h:∀ d∈L,d≤ 1):∀ i,(pL L).testBit i=true ↔ (i % 5=0∧i / 5< L.length∧L.getD (i / 5) 0=1):=by
 induction L with
 | nil=>intro i;simp[pL]
 | cons d L ih =>
  intro i;have hd:=h d (by simp);have ih:=ih λ x hx=>h x (by simp[hx]);rw[kd,H1 _ (by omega)]
  split_ifs with hi
  · have:i / 5=0:=by omega
    rw[this]
    rcases J4 i with rfl|hp
    · interval_cases d<;>simp
    · constructor
      · intro hb;have:d.testBit i=false:=K2 (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)));rw[this] at hb;simp at hb
      · intro hb;omega
  · rw[ih,show i / 5=(i - 5) / 5+1 by omega];simp only[G3,List.getD_cons_succ];constructor
    · rintro ⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
    · rintro ⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
lemma ke {L:Y ℕ}(h:∀ d∈L,d≤ 1):bg L.length (pL L):=λ i hi=>by
 have:=(ta h i).1 hi;exact⟨this.1,this.2.1⟩
def z9 (b:Bool):ℕ:=bif b then 1 else 0
def xy (l:ℕ)(P:List ℕ)(s:ℕ):W:=xz l s (pL (P.map λ n=>z9 (Nat.beq (Nat.land s n) 0))) (pL (P.map λ n=>z9 (Nat.beq (Nat.land s n) n))) (Nat.lor (pL (P.map λ n=>z9 (Nat.beq (Nat.land s n) 0))) (pL (P.map λ n=>z9 (Nat.beq (Nat.land s n) n)))) 3
lemma sk (l:ℕ)(P:Y ℕ)(s:ℕ):SpOk l (xy l P s):=la l _ _ _ _ _
lemma ac2 (l:ℕ)(P:Y ℕ)(s:ℕ):WOk P (xy l P s):=by
 have e:∀ f:ℕ->J,∀ d∈P.map (λ n=>z9 (f n)),d≤ 1:=by intro f d hd;simp only[D1] at hd;obtain⟨n,_,rfl⟩:=hd;cases f n<;>simp[z9]
 have bt:∀ f:ℕ->J,∀ j< P.length,(pL (P.map λ n=>z9 (f n))).testBit (5*j)=true->f (P.getD j 0)=true:=by
  intro f j hj h;have h:=((ta (e f) _).1 h).2.2;rw[show 5*j / 5=j by omega,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj] at h;rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];simp at h⊢
  cases hf:f P[j]<;>simp[z9,hf] at h⊢
 refine⟨?_,?_,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
 · have:=ke (e λ n=>Nat.beq (Nat.land s n) 0);rwa[G0] at this
 · have:=ke (e λ n=>Nat.beq (Nat.land s n) n);rwa[G0] at this
 · exact A2 (bt (λ n=>Nat.beq (Nat.land s n) 0) j hj h)
 · exact A2 (bt (λ n=>Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def ah (o:W)(v:List W):List W:=@List.rec _ (λ_=>List W) [o] (λ w t ih=>@Bool.rec (λ_=>List W) (w :: ih) (@Bool.rec (λ_=>List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def dp (l:ℕ)(P:List ℕ)(m:ℕ)(L:List ℕ):List W:=@List.rec _ (λ_=>List W) [] (λ w _ ih=>@Bool.rec (λ_=>List W) (@Bool.rec (λ_=>List W) (ah (xy l P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v:List W):(List W->Bool)->Bool:=@List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w _ ih h=>st w.s λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>ih λ r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN,w.sp1⟩ :: r)) v
def x9 (d:Bool)(l:ℕ)(v:List W):ℕ->(List W->Bool)->Bool:=@List.rec _ (λ_=>ℕ->(List W->Bool)->Bool) (λ c h=>@Bool.rec (λ_=>Bool) false (h []) (Nat.beq c l)) (λ w t ih c h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true (st (Nat.lor c (sp d l w.s)) λ c=>ih c λ r=>h (w :: r))) v
def je (v:List W):ℕ:=@List.rec _ (λ_=>ℕ) 0 (λ w _ ih=>Nat.add w.c ih) v
def MM : ℕ:=799
def hb (H x:ℕ):Bool:=Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def v7 (H:ℕ)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a r ih=>@Bool.rec (λ_=>Bool) ih true (p7 (λ x=>@Bool.rec (λ_=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def yh (l m g K H ph k t n z:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) (es t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (mv (ci l m g K) l m g k t z n o tw2 v y) (Nat.beq ph 1)) true (s0 (f7 l m g K K (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v (λ h xs=>v7 H h (fs xs))))) true (Nat.ble n 1)
def sh (p:ℕ)(v:List W):Bool:=@Bool.rec (λ_=>Bool) (@List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def tg (l m g B K t p H ph:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) false ((λ n=>@Bool.rec (λ_=>Bool) false (b9 (λ n z r=>yh l m g K H ph K t n z r) g n (λ h=>h v) (Nat.sub B (je v))) (Nat.ble n (Nat.sub (Nat.succ K) t))) (xv v)) (sh p v)
end
lemma sd (v:Y W):∀ h,frc v h=h v:=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>intro h;change st w.s (λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>frc v λ r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN,w.sp1⟩ :: r))=_;simp only[t8];rw[ih]
lemma dm {d:J}{l:ℕ}{v:Y W}:∀ {c:ℕ} {h:Y W->J},(∀ i,c.testBit i=true->l.testBit i=true)->x9 d l v c h=false -> ∀ r,r.Sublist v->(∀ i,l.testBit i=true->c.testBit i=true∨(cov d l r).testBit i=true)->h r=false:=by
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
  change(@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (x9 d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
   (st (Nat.lor c (sp d l w.s)) λ c=>x9 d l v c λ r=>h (w :: r)):J)=false at hh
  rw[bR,bR,t8] at hh
  cases h1:x9 d l v (Nat.lor c (sp d l w.s)) (λ r=>h (w :: r)) with
  | true=>rw[h1] at hh;simp at hh
  | false =>
   rw[h1,A9] at hh
   have f:∀ i,(cov d l v).testBit i=true->l.testBit i=true:=by intro i hi;obtain⟨w',_,hw'⟩:=(j9 _ _ _ _).1 hi;rw[b4,B1] at hw';exact hw'.1
   cases hr with
   | cons _ hr =>
    have:Nat.beq (Nat.lor c (cov d l v)) l=true:=by
     rw[G6];apply A7;intro i;rw[no,C7]
     cases e:l.testBit i with
     | false =>
      by_contra hc;rw[E0,D9] at hc
      rcases hc with h|h
      · rw[hcl i h] at e;simp at e
      · rw[f i h] at e;simp at e
     | true =>
      rcases hcov i e with h|h
      · rw[h];rfl
      · obtain⟨w',hw',h2⟩:=(j9 _ _ _ _).1 h;rw[(j9 d l i v).2 ⟨w',hr.subset hw',h2⟩];simp
    rw[this,A8] at hh;exact ih hcl hh r hr hcov
   | cons_cons _ hr =>
    rename_i r'
    refine ih (c:=Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
    · intro i hi;rw[no,C7,D9] at hi
      rcases hi with h|h
      · exact hcl i h
      · rw[b4,B1] at h;exact h.1
    · intro i hi;rw[no,C7,D9]
      rcases hcov i hi with h|h
      · exact A5 (A5 h)
      · change(Nat.lor (sp d l w.s) (cov d l r')).testBit i=true at h;rw[no,C7,D9] at h
        rcases h with h|h
        · exact A5 (A6 h)
        · exact A6 h
lemma kj (o w:W)(t:Y W):ah o (w :: t)=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: ah o t:=by
 change @Bool.rec (λ_=>Y W) (w :: ah o t) (@Bool.rec (λ_=>Y W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)=_
 cases Nat.ble w.s o.s<;>cases Nat.beq o.s w.s<;>rfl
def Srt (v:List W):Prop:=v.Pairwise (λ a b=>b.s< a.s)
lemma kl {o:W}{v:Y W}(f:Srt v):Srt (ah o v)∧(∀ w∈ah o v,w=o∨w∈v) ∧ (∃ w∈ah o v,w.s=o.s)∧∀ w∈v,w∈ah o v:=by
 induction v with
 | nil=>exact⟨List.pairwise_singleton _ _,by simp[ah],⟨o,by simp[ah],rfl⟩,by simp⟩
 | cons x t ih =>
  have hp:=C4.1 f;obtain⟨i1,i2,i3,i4⟩:=ih hp.2;rw[kj]
  cases h1:Nat.ble x.s o.s with
  | true =>
   have k:=D5 h1
   cases h2:Nat.beq o.s x.s with
   | true=>exact⟨f,λ w hw=>A6 hw,⟨x,by simp,(A2 h2).symm⟩,λ w hw=>hw⟩
   | false =>
    have n:o.s≠x.s:=λ e=>by rw[e,E9] at h2;simp at h2
    refine⟨C4.2 ⟨λ w hw=>?_,f⟩,λ w hw=>by simpa using hw,⟨o,by simp,rfl⟩,λ w hw=>by simp at hw⊢;grind⟩
    simp only[B3] at hw
    rcases hw with rfl|hw
    · omega
    · have:=hp.1 w hw;omega
  | false =>
   have d:o.s< x.s:=by by_contra hc;rw[B9 (by omega)] at h1;simp at h1
   refine⟨C4.2 ⟨λ w hw=>?_,i1⟩,λ w hw=>?_,?_,λ w hw=>?_⟩
   · rcases i2 w hw with rfl|h
     · exact d
     · exact hp.1 w h
   · simp only[A9,B3] at hw⊢
     rcases hw with rfl|hw
     · simp
     · rcases i2 w hw with h|h<;>simp[h]
   · obtain⟨w,hw,e⟩:=i3;exact⟨w,by simp[hw],e⟩
   · simp only[A9,B3] at hw⊢
     rcases hw with rfl|hw
     · simp
     · exact A6 (i4 w hw)
lemma md (l:ℕ)(P:Y ℕ)(m:ℕ)(L:Y ℕ):Srt (dp l P m L)∧(∀ w∈dp l P m L,∃ x∈L,w=xy l P (x&&&m)) ∧ ∀ x∈L,x&&&m≠0->x&&&m≠m->∃ w∈dp l P m L,w.s=x&&&m:=by
 induction L with
 | nil=>exact⟨List.Pairwise.nil,by simp[dp],by simp⟩
 | cons y L ih =>
  obtain⟨i1,i2,i3⟩:=ih
  have e:dp l P m (y :: L)=bif Nat.beq (Nat.land y m) 0 then dp l P m L else bif Nat.beq (Nat.land y m) m then dp l P m L else ah (xy l P (Nat.land y m)) (dp l P m L):=by
   change @Bool.rec (λ_=>Y W) (@Bool.rec (λ_=>Y W) (ah (xy l P (Nat.land y m)) (dp l P m L)) (dp l P m L) (Nat.beq (Nat.land y m) m)) (dp l P m L) (Nat.beq (Nat.land y m) 0)=_
   cases Nat.beq (Nat.land y m) 0<;>cases Nat.beq (Nat.land y m) m<;>rfl
  have d:∀ w∈dp l P m L,∃ x∈y :: L,w=xy l P (x&&&m):=λ w hw=>by
   obtain⟨x,hx,e⟩:=i2 w hw;exact⟨x,by simp[hx],e⟩
  rw[e]
  cases h1:Nat.beq (Nat.land y m) 0 with
  | true =>
   refine⟨i1,d,λ x hx h2 h3=>?_⟩;simp only[B3] at hx
   rcases hx with rfl|hx
   · exact absurd (A2 h1) h2
   · exact i3 x hx h2 h3
  | false =>
   cases f:Nat.beq (Nat.land y m) m with
   | true =>
    refine⟨i1,d,λ x hx h2 h3=>?_⟩;simp only[B3] at hx
    rcases hx with rfl|hx
    · exact absurd (A2 f) h3
    · exact i3 x hx h2 h3
   | false =>
    obtain⟨j1,j2,j3,j4⟩:=kl (o:=xy l P (Nat.land y m)) i1;refine⟨j1,λ w hw=>?_,λ x hx h2 h3=>?_⟩
    · rcases j2 w hw with rfl|h
      · exact⟨y,by simp,rfl⟩
      · exact d w h
    · simp only[B3] at hx
      rcases hx with rfl|hx
      · exact j3
      · obtain⟨w,hw,e⟩:=i3 x hx h2 h3;exact⟨w,j4 w hw,e⟩
lemma ee {H:ℕ}{h:X->X->J}{e:Y X}(d:v7 H h e=false) : e.Pairwise (λ a b=>hb H (a.s+b.s)=true->h a b=false):=by
 induction e with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (v7 H h r) true
   (p7 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r):J)=false at d
  rw[bR] at d;rw[C4];constructor
  · intro b hbm hi
    have h1:p7 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r=false:=by
     revert d
     cases p7 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r<;>simp
    have h2:=j5 h1 b hbm;beta_reduce at h2;rw[bR] at h2;have h3:hb H (Nat.add a.s b.s)=true:=hi;rwa[h3,A8] at h2
  · apply ih;revert d;cases v7 H h r<;>simp
def mFull (M:List (ℕ × ℕ)):Bool:=(List.range MM).all (λ r=>M.any (λ p=>hb p.1 r))&&M.any (λ p=>Nat.beq p.2 1)
lemma ab9 (H x:ℕ):hb H x=hb H (x % MM):=by unfold hb;change Nat.beq ((H >>> (x % MM))&&&1) 1=Nat.beq ((H >>> (x % MM % MM))&&&1) 1;rw[Nat.mod_mod]
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma jf (hR:RR R)(h4:∀ d a b,(R a=0∨R b=0)->Al R d a b){K k t z:ℕ}{v:Y W}{S:I ℕ}{M:Y (ℕ × ℕ)}(hM:mFull M=true)(h:∀ p∈M,yh l m g K p.1 p.2 k t v.length z v=false)(hs:StOk P T l k t z v S)(h1:∀ w∈v,w.r=R w.s)(h3:k6 v=0){k':ℕ}(hk:k'≤ k)(hl:Live Z0 m T k' t S)(h6:a5 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))):False:=by
 simp only[mFull,B1,E1,K3,K0] at hM;obtain⟨q2,p0,h7,q5⟩:=hM
 have un:∀ p∈M,2≤ v.length∧es t l (k+1 - t) v.length v (λ o tw2 y =>
   @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (mv (ci l m g K) l m g k t z v.length o tw2 v y) (Nat.beq p.2 1)) true
   (s0 (f7 l m g K K (k - 1) t) (pos' t) m g (k - t - y) v.length o tw2 z v (λ h xs=>v7 p.1 h (fs xs))))=false:=by
  intro p hp;have h:=h p hp
  change(@Bool.rec (λ_=>J) (es t l (k+1 - t) v.length v (λ o tw2 y =>
   @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (mv (ci l m g K) l m g k t z v.length o tw2 v y) (Nat.beq p.2 1)) true
   (s0 (f7 l m g K K (k - 1) t) (pos t) m g (k - t - y) v.length o tw2 z v (λ h xs=>v7 p.1 h (fs xs))))) true (Nat.ble v.length 1):J)=false at h
  rw[bR,v8] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw[h0] at h;simp at h
  | false =>rw[h0,cond_false] at h;refine⟨?_,h⟩;by_contra hc;rw[B9 (by omega)] at h0;simp at h0
 have n:Min Z0 m T k' t S:=⟨hl,h6.mono (t9 G2)⟩;obtain⟨y,q1,h9⟩:=l6 X hs n hk;have q0:=λ p hp=>(q1 _).symm.trans (un p hp).2;have h5:LiveGt R (k6 v) m T k' t S:=by rw[h3];exact hl.toGt0 n.2
 refine df X hR h4 (K:=K) (f:=f7 l m g K K) (fy X hR h4 (K:=K) K) hs h1 (un p0 h7).1 hk h5 h6 h9 ?_ ?_
 · have:=(or_false' X (q0 p0 h7)).2;rw[bR,q5,cond_true] at this;exact this
 · intro k0 d a b S1 hk' ha hb' _ hbi hl1;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;have h2:=hs.rep.card;obtain⟨p,q6,h8⟩:=q2 ((a+b) % MM) (Nat.mod_lt _ (by decide));rw[<-ab9] at h8
   exact ap X hs n (by omega) rfl rfl (NK.sizeB h2 n hk hbi hl1 h9) hbi hl1 (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs;have q3:wa.r≠0:=by rw[h1 wa hwa,hax];exact ha
    have q4:wc.r≠0:=by rw[h1 wc hwc,hcy];exact hb'
    have q7:=ee hp
    have:Std.Symm (λ u w:V_meta_124738__k15.X=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)) :=
     ⟨λ u w h e=>(h (by rw[Nat.add_comm];exact e)).symm⟩
    exact(q7.imp (S:=λ u w=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)) λ h e=>A5 (h e)).forall
     (dv (C2 hwa) (z8 q3)) (dv (C2 hwc) (z8 q4))
     (λ e=>hbi.1 (by rw[<-hax,<-hcy];exact congrArg V_meta_124738__k15.X.s e)) (by change hb p.1 (wa.s+wc.s)=true;rw[hax,hcy];exact h8)) (or_false' X (q0 p q6)).1
end sound
def WZ (E:List (ℕ × ℕ))(Z:ℕ):Set ℕ:={x|∃ w∈v9 E,x=w&&&mz Z}
def Imp (E:List (ℕ × ℕ))(Z L:ℕ):Prop:=∀ q< L,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def ImpB (E:List (ℕ × ℕ))(u Z L:ℕ):Prop:=∀ q< L,¬ SolB (mz Z) (tz Z) q u (C (mz Z) (WZ E Z))
lemma ImpB.mono {E:Y (ℕ × ℕ)}{Z L u t:ℕ}(h:ImpB E u Z L)(d:t≤ u):ImpB E t Z L :=
 λ q hq hs=>h q hq (hs.mono le_rfl d H6)
def PZ (Q:List (ℕ × ℕ)):List ℕ:=Q.map (λ e=>mz e.1)
def pOk (Z:ℕ)(Q:List (ℕ × ℕ)):Bool:=!Nat.beq (tz Z) 0&&!Nat.beq (tz Z) (mz Z)&&Q.all (λ e=>Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) && !Nat.beq (tz e.1) 0&&!Nat.beq (tz e.1) (mz e.1))
def pwr (E:List (ℕ × ℕ))(Z:ℕ):ℕ:=(E.map λ e=>Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool := (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => frc (dp l P m (v9 E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => x9 (pos t) l v 0 (λ r=>tg l m g B K t p H ph r))) (pwr E Z)) (pL (Q.map λ e=>16+(K - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma en {Z Z':ℕ}(h:mz Z'&&&mz Z=mz Z'):tz Z&&&mz Z'=tz Z':=by simp only[tz,nl,E7];rw[E4 (mz Z),h]
lemma ad1 {E:Y (ℕ × ℕ)}{Z Z':ℕ}(h:mz Z'&&&mz Z=mz Z'){S:I ℕ}(d:(S:Set ℕ)⊆WZ E Z):Im (mz Z') S⊆WZ E Z':=by rintro x ⟨y,hy,rfl⟩;obtain⟨w,hw,rfl⟩:=d hy;exact⟨w,hw,by simp only[E7];rw[E4 (mz Z),h]⟩
lemma yg {P:Y ℕ}{v:Y W}(d:∀ w∈v,WOk P w):je v=pk P.length (cnt v):=by
 induction v with
 | nil=>simp[je,pk,cnt]
 | cons w v ih =>change w.c+je v=_;rw[ih λ x hx=>d x (by simp[hx]),ac (d w (by simp)),jd];exact i6 λ j _=>by rw[g4]
lemma ap4 (Q:Y (ℕ × ℕ))(K:ℕ):pL (Q.map λ e=>16+(K - e.2))=pk (PZ Q).length (λ j=>16+(K - (Q.getD j (0,K)).2)):=by rw[yq,PZ,G0,G0];refine i6 λ j hj=>?_;simp only[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
open Classical in
noncomputable def RZ (E:List (ℕ × ℕ))(Z:ℕ):ℕ->ℕ:=λ s=>if s∈WZ E Z then 3 else 0
lemma yz (E:Y (ℕ × ℕ))(Z:ℕ):{x|RZ E Z x≠0}=WZ E Z:=by ext x;simp only[RZ,Set.mem_setOf_eq];split_ifs with h<;>simp[h]
lemma an0 (E:Y (ℕ × ℕ))(Z:ℕ):RR (RZ E Z):=by
 intro d a b ha hb h
 have h3:∀ x,RZ E Z x≠0->RZ E Z x=3:=by
  intro x hx;unfold RZ at hx⊢;split_ifs at hx⊢ with h
  · rfl
  · simp at hx
 unfold Al at h;rw[h3 a ha,h3 b hb] at h
 cases d<;>simp at h
lemma ad2 (E:Y (ℕ × ℕ))(Z:ℕ):∀ d a b,(RZ E Z a=0∨RZ E Z b=0)->Al (RZ E Z) d a b:=by
 intro d a b h;unfold Al
 rcases h with h|h<;>rw[h]<;>simp
lemma xr {p:ℕ}{v:Y W}(h:p=0∨∃ w∈v,w.s=p):sh p v=true:=by
 unfold sh;rw[bR]
 rcases h with rfl|⟨w,hw,rfl⟩
 · rfl
 · have:(@List.rec _ (λ_=>J) false (λ w' _ ih=>@Bool.rec (λ_=>J) ih true (Nat.beq w'.s w.s)) v:J)=true:=by
    induction v with
    | nil=>simp at hw
    | cons x v ih =>
     change(@Bool.rec (λ_=>J) (@List.rec _ (λ_=>J) false (λ w' _ ih=>@Bool.rec (λ_=>J) ih true (Nat.beq w'.s w.s)) v:J) true (Nat.beq x.s w.s):J)=true;rw[bR];simp only[B3] at hw
     rcases hw with rfl|hw
     · rw[E9];rfl
     · rw[ih hw];cases Nat.beq x.s w.s<;>rfl
   rw[this];cases Nat.beq w.s 0<;>rfl
lemma tb {E:Y (ℕ × ℕ)}(f:∀ e∈E,e∈six){w:ℕ}(d:w∈v9 E):w∈yd:=by
 simp only[yd,v9,C6,D1] at d⊢
 rcases d with h|⟨e,he,rfl⟩
 · exact A5 h
 · exact A6 ⟨e,f e he,rfl⟩
theorem imp_of_live {E Q:Y (ℕ × ℕ)}{Z L k t:ℕ}{S:I ℕ}(hE:E=[]∨∃ e∈six,E=[e]∧Imp [] Z L)(hp:pOk Z Q=true)(hL:L≤ 15)(hI:∀ e∈Q,ImpB E t e.1 e.2)(hk:k< L)(hS:(S:Set ℕ)⊆C (mz Z) (WZ E Z))(hl:Live Z0 (mz Z) (tz Z) k t S)(b1:a5 (mz Z) (tz Z) k t (C (mz Z) (WZ E Z)))(hb:(∃ e∈Q,L≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk E Q Z (L - 1) t p.1 p.2=false):False:=by
 simp only[pOk,B1,F3,E1] at hp;obtain⟨⟨f0,f2⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,E9] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,E7,J0]
 have c0:∀ e∈E,e∈six:=by
  rcases hE with rfl|⟨e,he,rfl,_⟩
  · simp
  · intro e' he';simp only[B4] at he';rw[he'];exact he
 classical
 have b3:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ E Z):=by
  rintro x (hx|hx)
  · exact hS hx
  · exact A6 hx
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,b1.mono b3⟩
 have c2:∀ x∈S,x&&&mz Z=x:=by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩|h
  · rw[E7,J0]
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
 have b0:∀ e∈Q,∀ q< e.2,¬ SolB (mz e.1) (tz Z&&&mz e.1) q t (C (mz e.1) (Im (mz e.1) S)):=by intro e he q hq hs;have h3:=(h5 e he).1;rw[en h3] at hs;exact hI e he q hq (hs.mono le_rfl le_rfl (t9 (ad1 h3 h9)))
 have u3:=hm.size.2
 rcases hb with ⟨e,he,a4⟩|hb
 · have h3:=h5 e he;obtain⟨q',u1,hs'⟩:=hm.const h3.1 (by rw[en h3.1];exact h3.2.1) (by rw[en h3.1];exact h3.2.2);exact b0 e he q' (by omega) hs'
 have g2:pwr E Z=0∨pwr E Z∈S:=by
  rcases hE with rfl|⟨e,he,rfl,hraw⟩
  · exact A5 rfl
  · by_contra hc;push Not at hc;refine hraw k (by omega) (hl.sol.mono le_rfl ?_);intro x hx;obtain⟨w,hw,rfl⟩:=h9 hx;simp only[v9,C6,B6,List.map_nil,B4] at hw
    rcases hw with hw|rfl
    · exact A5 ⟨w,by simp[v9,hw],rfl⟩
    · have hx:xw e&&&mz Z∈S:=by simpa using hx
      exact absurd (show pwr [e] Z∈S from hx) hc.2
 obtain⟨M,c1,q4⟩:=hb;obtain⟨a1,a2,a3⟩:=md (lz Z) (PZ Q) (mz Z) (v9 E);set v:=(dp (lz Z) (PZ Q) (mz Z) (v9 E)).filter (λ w=>decide (w.s∈S)) with hv;have d:v.Sublist (dp (lz Z) (PZ Q) (mz Z) (v9 E)):=E2
 have c4:(v.map W.s).Nodup:=by rw[List.Nodup,F1];exact(a1.sublist d).imp λ h=>Nat.ne_of_gt h
 have h4:r4 v S:=by
  refine⟨c4,J2 λ x=>?_⟩;rw[F2,D1];constructor
  · rintro ⟨w,hw,rfl⟩;rw[hv,D0] at hw;simpa using hw.2
  · intro hx;obtain⟨w,hw,rfl⟩:=h9 hx;obtain⟨w',hw',e⟩:=a3 w hw (λ e=>h0 (e ▸ hx)) (λ e=>h1 (e ▸ hx));exact⟨w',by rw[hv,D0];exact⟨hw',by simpa[e] using hx⟩,e⟩
 have h8:∀ w∈v,WOk (PZ Q) w:=by intro w hw;obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact ac2 _ _ _
 have q6:∀ w∈v,w.r=RZ E Z w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);have:x&&&mz Z∈WZ E Z:=⟨x,hx,rfl⟩;change 3=RZ E Z (x&&&mz Z);rw[RZ,if_pos this]
 have q0:∀ w∈v,cg (lz Z) w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);exact lv (tb c0 hx) Z
 have h7:(PZ Q).length=Q.length:=by simp[PZ]
 have h6:∀ j< (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1∧Q.getD j (0,L - 1)∈Q:=by intro j hj;rw[h7] at hj;simp[PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ_=>16)) (tz Z):=by
  refine⟨λ i hi=>cy Z i hi,λ j hj=>?_,?_⟩
  · obtain⟨e1,e2⟩:=h6 j hj;have h3:=h5 _ e2;rw[e1,en h3.1];exact h3
  · rw[yq,G0,h7];refine i6 λ j hj=>?_;rw[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have q5:Cl (PZ Q) (tz Z) (L - 1) (λ j=>L - 1 - (Q.getD j (0,L - 1)).2) t S:=by intro j hj q hq;obtain⟨e1,e2⟩:=h6 j hj;have u1:q+(L - 1 - (Q.getD j (0,L - 1)).2)< L - 1:=hq;rw[e1];exact b0 _ e2 q (by omega)
 have a4:=y0 X h4 h8 q5 hm (by omega)
 have b2:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - e.2)) - je v) v S:=by
  have q2:∀ w∈v,SpOk (lz Z) w:=λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact sk _ _ _
  refine⟨h4,h8,q0,q2,_,λ j _=>by omega,q5,?_⟩
  rw[yg h8,ap4,s6];intro j hj;have:=a4 j hj;omega
 have q7:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:=by intro i hli;right;rw[j9];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=cy Z i hli;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=h4.mem.1 hw;exact⟨w',hw',by rw[b4,hli,v8,hs];rfl⟩
 have u2:=hm.size.1;have c3:=h4.card
 have q3:Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=B9 (by
  change v.length≤ L - 1+1 - t;omega)
 have q8:sh (pwr E Z) v=true:=xr (g2.imp id λ h=>h4.mem.1 h)
 have all:∀ p∈M,yh (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1) p.1 p.2 (L - 1) t v.length (pL (Q.map λ e=>16+(L - 1 - e.2)) - je v) v=false:=by intro p hpM;have h2:=q4 p hpM;simp only[chk,sd,t8] at h2;have h3:=dm (by simp) h2 v d q7;simp only[tg,bR,xx,q8,q3,A8] at h3;exact g9 X (f:=λ n z r=>yh (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t n z r) (λ h=>rfl) b2 hm (by omega) h3
 have q1:k6 v=0:=kx λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);simp[xy,xz]
 refine jf X (an0 E Z) (ad2 E Z) c1 all b2 q6 q1 (by omega) hl ?_;intro q u hu hq hqt hs;rw[yz] at hs;refine b1 q u hu hq hqt (hs.widen ?_);rintro x ((hx|hx)|hx)
 · exact A5 hx
 · exact A5 (h9 hx)
 · exact A6 hx
def FF : ℕ:=2 ^ MM - 1
lemma ffull : mFull [(FF,1)]=true:=by decide +kernel
def pr (T:List (ℕ × ℕ))(Z:ℕ):List (ℕ × ℕ):=T.filter (λ e=>Nat.beq (Nat.land Z e.1) Z&&!Nat.beq Z e.1)
noncomputable def okS (T:List (ℕ × ℕ))(Z K:ℕ)(p:ℕ × ℕ × ℕ):Bool:=!chk [] (pr T Z) Z K p.1 p.2.1 p.2.2
def ac8 (M:List (ℕ × ℕ × ℕ))(t:ℕ):List (ℕ × ℕ):=(M.filter (λ p=>Nat.beq p.1 t)).map Prod.snd
lemma appS {T:Y (ℕ × ℕ)}{Z K:ℕ}{A B:Y (ℕ × ℕ × ℕ)}(d:A.all (okS T Z K)=true)(hb:B.all (okS T Z K)=true):(A++B).all (okS T Z K)=true:=by rw[List.all_append,d,hb];rfl
theorem impB_run {Q:Y (ℕ × ℕ)}{Z u L:ℕ}(z:pOk Z Q=true)(n:L≤ 15)(h:∀ e∈Q,ImpB [] u e.1 e.2)(hb:∀ t≤ u,t< L->(∃ e∈Q,L≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk [] Q Z (L - 1) t p.1 p.2=false) : ImpB [] u Z L:=by
 intro q hq hsol
 classical
 have d:∃ q,SolB (mz Z) (tz Z) q u (C (mz Z) (WZ [] Z)):=⟨q,hsol⟩;have v:Nat.find d≤ q:=Nat.find_min' d hsol;obtain⟨k,hk,t,ht,S,hS,hl⟩:=(Nat.find_spec d).live
 have f:a5 (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z)):=by intro q' u' hu' hq' _ hst;exact Nat.find_min d (show q'< Nat.find d by omega) (hst.solB.mono le_rfl (by omega) H6)
 have h0:t≤ k:=hl.t_le;exact imp_of_live (A5 rfl) z n (λ e he=>(h e he).mono ht) (by omega) hS hl f (hb t ht (by omega))
noncomputable def okEB (u:ℕ)(Q:List (ℕ × ℕ))(e:ℕ × ℕ):Bool:=pOk e.1 Q&&Nat.ble e.2 15 && (Q.any (λ x=>Nat.ble e.2 x.2)||(List.range (min (u+1) e.2)).all (λ t=>!chk [] Q e.1 (e.2 - 1) t FF 1))
lemma impB_okE {Q:Y (ℕ × ℕ)}{u:ℕ}{e:ℕ × ℕ}(h:okEB u Q e=true)(d:∀ e'∈Q,ImpB [] u e'.1 e'.2) : ImpB [] u e.1 e.2:=by
 simp only[okEB,B1,D9,K0,E1,K3,F3] at h;refine impB_run h.1.1 (D5 h.1.2) d (λ t ht htL=>?_)
 rcases h.2 with ⟨x,hx,hx2⟩|h2
 · exact A5 ⟨x,hx,D5 hx2⟩
 · refine A6 ⟨[(FF,1)],ffull,λ p hp=>?_⟩;simp only[B4] at hp;subst hp;exact h2 t (by omega)
lemma okAllB {T U:Y (ℕ × ℕ)}{u:ℕ}(h:U.all (λ e=>okEB u (pr T e.1) e)=true)(d:∀ e∈T,ImpB [] u e.1 e.2):∀ e∈U,ImpB [] u e.1 e.2:=λ e he=>impB_okE
 (E1.1 h e he) (λ e' h'=>d e' (G8 h'))
lemma apIB {u:ℕ}{A B:Y (ℕ × ℕ)}(d:∀ e∈A,ImpB [] u e.1 e.2)(hb:∀ e∈B,ImpB [] u e.1 e.2) : ∀ e∈A++B,ImpB [] u e.1 e.2:=λ e he=>(C6.1 he).elim (d e) (hb e)
def okPB (u:ℕ)(T:List (ℕ × ℕ))(Z L:ℕ)(M:List (ℕ × ℕ × ℕ)):Bool := pOk Z (pr T Z)&&Nat.ble L 15&&(List.range (min (u+1) L)).all (λ t=>mFull (ac8 M t))
lemma imp_runB {T:Y (ℕ × ℕ)}{Z u L:ℕ}(M:Y (ℕ × ℕ × ℕ))(n:∀ e∈T,ImpB [] u e.1 e.2)(d:okPB u T Z L M=true)(h:M.all (okS T Z (L - 1))=true):ImpB [] u Z L:=by
 simp only[okPB,B1,E1,K3] at d
 refine impB_run d.1.1 (D5 d.1.2) (λ e he=>n e (G8 he))
  (λ t ht htL=>A6 ⟨ac8 M t,d.2 t (by omega),λ p hq=>?_⟩)
 simp only[ac8,D1,D0] at hq;obtain⟨q,⟨f,k⟩,rfl⟩:=hq;have h1:=E1.1 h q f;have h2:q.1=t:=A2 k;simp only[okS,F3] at h1;rw[<-h2];exact h1
theorem rootB {Q:Y (ℕ × ℕ)}{u K:ℕ}(z:pOk 0 Q=true)(n:K≤ 15)(h:∀ e∈Q,ImpB [] u e.1 e.2)(hb:∀ t≤ u,(∃ e∈Q,K≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk [] Q 0 (K - 1) t p.1 p.2=false) : ∀ q< K,¬ SolB (mz 0) (tz 0) q u (C (mz 0) (WZ [] 0)):=by
 intro q hq hsol
 classical
 have d:∃ q,SolB (mz 0) (tz 0) q u (C (mz 0) (WZ [] 0)):=⟨q,hsol⟩;have v:Nat.find d≤ q:=Nat.find_min' d hsol;obtain⟨k,hk,t,ht,S,hS,hl⟩:=(Nat.find_spec d).live
 have f:a5 (mz 0) (tz 0) k t (C (mz 0) (WZ [] 0)):=by intro q' u' hu' hq' _ hst;exact Nat.find_min d (show q'< Nat.find d by omega) (hst.solB.mono le_rfl (by omega) H6)
 exact imp_of_live (A5 rfl) z n (λ e he=>(h e he).mono ht) (by omega) hS hl f (hb t ht)
abbrev r5:=ℕ->ℕ->ℕ->ℕ->List W->Bool
def ac0 (a b:W):Bool:=Nat.beq a.s b.s&&Nat.beq a.a b.a&&Nat.beq a.b b.b&&Nat.beq a.c b.c&&Nat.beq a.r b.r && Nat.beq a.p b.p&&Nat.beq a.q b.q&&Nat.beq a.sp0 b.sp0&&Nat.beq a.spN b.spN&&Nat.beq a.sp1 b.sp1
lemma xu {a b:W}(h:ac0 a b=true):a=b:=by
 cases a;cases b
 simp only[ac0,B1,G6] at h;obtain⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩:=h;subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10;rfl
def bk : List W->List W->Bool
 | [],[]=>true
 | a :: u,b :: v=>ac0 a b&&bk u v
 | _,_=>false
lemma fw : ∀ {u v:Y W},bk u v=true->u=v
 | [],[]=>λ_=>rfl
 | a :: u,b :: v=>λ h=>by
  simp only[bk,B1] at h;rw[xu h.1,fw h.2]
 | [],_ :: _=>λ h=>by simp[bk] at h
 | _ :: _,[]=>λ h=>by simp[bk] at h
def ad8 (F:r5)(L:List (ℕ × ℕ × ℕ × ℕ × List W)):r5:=λ k t n z v => bif L.any (λ s=>Nat.beq s.1 k&&Nat.beq s.2.1 t&&Nat.beq s.2.2.1 n&&Nat.beq s.2.2.2.1 z&&bk s.2.2.2.2 v) then false else F k t n z v
lemma al {F:r5}{L:Y (ℕ × ℕ × ℕ × ℕ × Y W)}(h:∀ s∈L,F s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false):ad8 F L=F:=by
 funext k t n z v;unfold ad8
 cases hb:L.any (λ s=>Nat.beq s.1 k&&Nat.beq s.2.1 t&&Nat.beq s.2.2.1 n&&Nat.beq s.2.2.2.1 z&&bk s.2.2.2.2 v) with
 | false=>rfl
 | true =>obtain⟨s,hs,hd⟩:=K0.1 hb;simp only[B1,G6] at hd;obtain⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩:=hd;have e:=h s hs;rw[h1,h2,h3,h4,fw h5] at e;rw[e];rfl
noncomputable section
def lp (p q:r5)(l m g K H ph k t n z:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) (es t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (mv p l m g k t z n o tw2 v y) (Nat.beq ph 1)) true (s0 (q (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v (λ h xs=>v7 H h (fs xs))))) true (Nat.ble n 1)
def gn (p0 q0:r5)(l m g B K t p H ph:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) false ((λ n=>@Bool.rec (λ_=>Bool) false (b9 (λ n z r=>lp p0 q0 l m g K H ph K t n z r) g n (λ h=>h v) (Nat.sub B (je v))) (Nat.ble n (Nat.sub (Nat.succ K) t))) (xv v)) (sh p v)
end
noncomputable def bz (p0 q0:r5)(E Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool := (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => frc (dp l P m (v9 E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => x9 (pos t) l v 0 (λ r=>gn p0 q0 l m g B K t p H ph r))) (pwr E Z)) (pL (Q.map λ e=>16+(K - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma k7 (E Q:Y (ℕ × ℕ))(Z K t H d:ℕ) : bz (ci (lz Z) (mz Z) (pL (Q.map λ_=>16)) K) (f7 (lz Z) (mz Z) (pL (Q.map λ_=>16)) K K) E Q Z K t H d = chk E Q Z K t H d:=by unfold bz chk;simp only[sd,t8];rfl
noncomputable def ac1 (l m g:Nat)(p q:r5):r5:=λ k t n z v=>@Bool.rec (λ_=>Bool) (es t l (Nat.sub (Nat.succ k) t) n v (λ o tw2 y=>@Bool.rec (λ_=>Bool) (mv p l m g k t z n o tw2 v y) true (db (k6 v) (q (Nat.sub k 1) t) (pos t) m g (Nat.sub (Nat.sub k t) y) n o tw2 z v iz))) (e9 (pos t) l (Nat.sub (Nat.succ k) t) n v) (Nat.ble n 1)
lemma iq (l m g K f:ℕ):f7 l m g K (f+1)=ac1 l m g (ci l m g K) (f7 l m g K f):=rfl
def dW : W:=⟨0,0,0,0,0,0,0,0,0,0⟩
def oW (x y:W):W:=lf 0 true x y
def cut0 : List (ℕ × ℕ):=[]
lemma bnd0 : ∀ e∈cut0,ImpB [] 1 e.1 e.2:=by simp[cut0]
def zg : List (ℕ × ℕ):=[(422,8),(775,8),(779,8),(787,8),(803,8),(835,8),(899,8),(902,8),(1202,8),(2150,7),(654,7),(2374,7)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ae1 : zg.all (λ e=>okEB 1 (pr cut0 e.1) e)=true:=by decide +kernel
lemma ae0 : ∀ e∈zg,ImpB [] 1 e.1 e.2:=okAllB ae1 bnd0
def zh : List (ℕ × ℕ):=[(1442,8),(1795,8),(1826,8),(2371,8),(2567,8),(2571,8),(2579,8),(2595,8),(2627,8),(2226,7),(2386,7),(3206,7)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ae3 : zh.all (λ e=>okEB 1 (pr cut0 e.1) e)=true:=by decide +kernel
lemma ae2 : ∀ e∈zh,ImpB [] 1 e.1 e.2:=okAllB ae3 bnd0
def zi : List (ℕ × ℕ):=[(2691,8),(2819,8),(3203,8),(3587,8),(2330,7),(3086,7),(342,7),(484,7),(744,7),(837,7),(852,7),(865,7),(872,7),(913,7),(929,7),(932,7),(1448,7),(1620,7),(1684,7),(1712,7),(1797,7),(1801,7),(1828,7),(2392,7),(2401,7),(2404,7),(2629,7),(2657,7),(2705,7),(2721,7),(2825,7),(2833,7),(3212,7),(3233,7),(3248,7),(3218,7)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ae5 : zi.all (λ e=>okEB 1 (pr cut0 e.1) e)=true:=by decide +kernel
lemma ae4 : ∀ e∈zi,ImpB [] 1 e.1 e.2:=okAllB ae5 bnd0
def zj : List (ℕ × ℕ):=[(3589,7),(3593,7),(2162,7),(2214,7),(2318,7),(3098,7),(481,7),(868,7),(2280,7),(2408,7),(3368,7)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ae7 : zj.all (λ e=>okEB 1 (pr cut0 e.1) e)=true:=by decide +kernel
lemma ae6 : ∀ e∈zj,ImpB [] 1 e.1 e.2:=okAllB ae7 bnd0
def cut1:=(((zg++zh)++(zi++zj)))++cut0
lemma bnd1 : ∀ e∈cut1,ImpB [] 1 e.1 e.2:=apIB ((apIB (apIB ae0 ae2) (apIB ae4 ae6))) bnd0
def zk : List (ℕ × ℕ):=[(354,10)]
def mm : List (ℕ × ℕ × ℕ):=[(1,2^19+2^83+2^137+2^201+2^241+2^537,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma tn : mm.all (okS cut1 354 9)=true:=by decide +kernel
def mn : List (ℕ × ℕ × ℕ):=[(1,0x40000000100000000000000000000000000000400000000000000800000002000020000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma tp : mn.all (okS cut1 354 9)=true:=by decide +kernel
def mq : List (ℕ × ℕ × ℕ):=[(1,(FF^^^0x40000000100000000000000000000000000000400000000000200800000002000020000000000000000000000000000000000000000000000000800000002000000000200000000000000020000000000000800000000000000080000),1),(0,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma tq : mq.all (okS cut1 354 9)=true:=by decide +kernel
def af0:=(mm++(mn++mq))
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ae9 : ImpB [] 1 354 10:=imp_runB af0 bnd1 (by decide +kernel) ((appS tn (appS tp tq)))
lemma ae8 : ∀ e∈zk,ImpB [] 1 e.1 e.2:=by intro e he;simp only[zk,B4] at he;subst he;exact ae9
def zl : List (ℕ × ℕ):=[(2115,10)]
def mr : List (ℕ × ℕ × ℕ):=[(1,2^161+2^208+2^367+2^738+2^742,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ts : mr.all (okS cut1 2115 9)=true:=by decide +kernel
def mt : List (ℕ × ℕ × ℕ):=[(1,0x20000000000000000000000000000010000000004000000022000000800000000000002000000000000000000000001000000000002000000000000000000000000000000000000000000000000000000000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma tu : mt.all (okS cut1 2115 9)=true:=by decide +kernel
def mu : List (ℕ × ℕ × ℕ):=[(1,(FF^^^0x440000000000000000020000000000000000000000000000010000000004000000022000000800000000000002000080000000000000000001000000000002000000010000000000020000000000000000000000000000000000000000),1),(0,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma tv : mu.all (okS cut1 2115 9)=true:=by decide +kernel
def af3:=(mr++(mt++mu))
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma af2 : ImpB [] 1 2115 10:=imp_runB af3 bnd1 (by decide +kernel) ((appS ts (appS tu tv)))
lemma af1 : ∀ e∈zl,ImpB [] 1 e.1 e.2:=by intro e he;simp only[zl,B4] at he;subst he;exact af2
def zm : List (ℕ × ℕ):=[(2179,10)]
def mw : List (ℕ × ℕ × ℕ):=[(1,2^23+2^54+2^476+2^533+2^592,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma tw : mw.all (okS cut1 2179 9)=true:=by decide +kernel
def mx : List (ℕ × ℕ × ℕ):=[(1,0x201000000020000000000000800000000000020000000000000000000000000000000000000000040000000000200000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000002000000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma tx : mx.all (okS cut1 2179 9)=true:=by decide +kernel
def my : List (ℕ × ℕ × ℕ):=[(1,0x7ffffdfefffffffdfffffffffffff7ffffffffffffdffffffffeffffffffffffffdfffffffffffffefffbffffffffffdfffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffdfff7fffff,1),(0,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ty : my.all (okS cut1 2179 9)=true:=by decide +kernel
def af6:=(mw++(mx++my))
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma af5 : ImpB [] 1 2179 10:=imp_runB af6 bnd1 (by decide +kernel) ((appS tw (appS tx ty)))
lemma af4 : ∀ e∈zm,ImpB [] 1 e.1 e.2:=by intro e he;simp only[zm,B4] at he;subst he;exact af5
def zn : List (ℕ × ℕ):=[(3075,10)]
def na : List (ℕ × ℕ × ℕ):=[(1,2^37+2^47+2^156+2^291+2^301+2^636,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma uc : na.all (okS cut1 3075 9)=true:=by decide +kernel
def nc : List (ℕ × ℕ × ℕ):=[(1,0x40000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000040000000000000000000000000040000000000000002000000000000000010000000080000000800000000000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ud : nc.all (okS cut1 3075 9)=true:=by decide +kernel
def nd : List (ℕ × ℕ × ℕ):=[(1,(FF^^^0x40000000000000000000000001000000010000000000000000000000000000000000000000000000000000000000040000000000000002008000000040000000000000002000000001000000010000000080000000800802000000000),1),(0,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ue : nd.all (okS cut1 3075 9)=true:=by decide +kernel
def af9:=(na++(nc++nd))
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma af8 : ImpB [] 1 3075 10:=imp_runB af9 bnd1 (by decide +kernel) ((appS uc (appS ud ue)))
lemma af7 : ∀ e∈zn,ImpB [] 1 e.1 e.2:=by intro e he;simp only[zn,B4] at he;subst he;exact af8
def zp : List (ℕ × ℕ):=[(582,9),(771,10),(226,9),(170,8),(2313,8),(1314,9),(2307,9)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ag1 : zp.all (λ e=>okEB 1 (pr cut1 e.1) e)=true:=by decide +kernel
lemma ag0 : ∀ e∈zp,ImpB [] 1 e.1 e.2:=okAllB ag1 bnd1
def zq : List (ℕ × ℕ):=[(2563,10),(674,9),(1542,9),(778,9),(202,8),(550,8)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ag3 : zq.all (λ e=>okEB 1 (pr cut1 e.1) e)=true:=by decide +kernel
lemma ag2 : ∀ e∈zq,ImpB [] 1 e.1 e.2:=okAllB ag3 bnd1
def zr : List (ℕ × ℕ):=[(1106,9),(2122,9),(2186,9),(3106,9),(2160,8),(2212,8)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ag5 : zr.all (λ e=>okEB 1 (pr cut1 e.1) e)=true:=by decide +kernel
lemma ag4 : ∀ e∈zr,ImpB [] 1 e.1 e.2:=okAllB ag5 bnd1
def zt : List (ℕ × ℕ):=[(338,9),(2146,9),(2210,9),(2314,9),(786,9),(1541,8)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ag7 : zt.all (λ e=>okEB 1 (pr cut1 e.1) e)=true:=by decide +kernel
lemma ag6 : ∀ e∈zt,ImpB [] 1 e.1 e.2:=okAllB ag7 bnd1
def zu : List (ℕ × ℕ):=[(3082,9),(178,9),(166,9),(646,9),(1548,8),(240,8),(368,8),(432,8),(780,8),(1188,8),(2316,8),(3096,8),(774,9),(2328,8)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ag9 : zu.all (λ e=>okEB 1 (pr cut1 e.1) e)=true:=by decide +kernel
lemma ag8 : ∀ e∈zu,ImpB [] 1 e.1 e.2:=okAllB ag9 bnd1
def cut2:=((((zk++zl)++(zm++zn))++((zp++zq)++(zr++(zt++zu)))))++cut1
lemma bnd2 : ∀ e∈cut2,ImpB [] 1 e.1 e.2:=apIB ((apIB (apIB (apIB ae8 af1) (apIB af4 af7)) (apIB (apIB ag0 ag2) (apIB ag4 (apIB ag6 ag8))))) bnd1
def zv : List (ℕ × ℕ):=[(162,11)]
def nf : List (ℕ × ℕ × ℕ):=[(1,0x4000000000000000000000000000000000000000000000000000000000080000000000000000100000000084000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000008000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma uf : nf.all (okS cut2 162 10)=true:=by decide +kernel
def ng : List (ℕ × ℕ × ℕ):=[(1,0x2000000000000000000000000000000000000000000000000000000000000000000002020000200200000000000000001000000100000000000000000000000000000000000000000000000010000000000000000000080000000022000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ug : ng.all (okS cut2 162 10)=true:=by decide +kernel
def nh : List (ℕ × ℕ × ℕ):=[(1,(FF^^^0x600000000000000000000000000000000000000000000000000000000008000000000202000030020000008400000000100000010000000000000000000000000000000000000000000000001000000000000400000008000000002a000000),1),(0,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma uh : nh.all (okS cut2 162 10)=true:=by decide +kernel
def ah2:=(nf++(ng++nh))
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ah1 : ImpB [] 1 162 11:=imp_runB ah2 bnd2 (by decide +kernel) ((appS uf (appS ug uh)))
lemma ah0 : ∀ e∈zv,ImpB [] 1 e.1 e.2:=by intro e he;simp only[zv,B4] at he;subst he;exact ah1
def zw : List (ℕ × ℕ):=[(352,11)]
def ni : List (ℕ × ℕ × ℕ):=[(1,0x80000000000000000000000000000001080000002800008000000080000000000000000000000000000000010000000020000000000000200000000040000000040000000400000000000000000000000000000000000000000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma uk : ni.all (okS cut2 352 10)=true:=by decide +kernel
def nj : List (ℕ × ℕ × ℕ):=[(1,2^63+2^150+2^735+2^787,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ul : nj.all (okS cut2 352 10)=true:=by decide +kernel
def nk : List (ℕ × ℕ × ℕ):=[(0,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma um : nk.all (okS cut2 352 10)=true:=by decide +kernel
def nm : List (ℕ × ℕ × ℕ):=[(1,0x7ff7ffffffffffff7f7ffffffffffffffffffffffffffffffef7ffffffd7ffff7fffffff7ffffffffffffffffffffffffffffffffeffffffffdfffffffffffffdfffffffffbffffffffbfffffffbffffffbfffffffffffffffffffff7fffffffffffffff,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma up : nm.all (okS cut2 352 10)=true:=by decide +kernel
def ah5:=((ni++nj)++(nk++nm))
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ah4 : ImpB [] 1 352 11:=imp_runB ah5 bnd2 (by decide +kernel) ((appS (appS uk ul) (appS um up)))
lemma ah3 : ∀ e∈zw,ImpB [] 1 e.1 e.2:=by intro e he;simp only[zw,B4] at he;subst he;exact ah4
def zy : List (ℕ × ℕ):=[(518,11)]
def nn : List (ℕ × ℕ × ℕ):=[(1,2^156+2^330+2^644+2^701,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ur : nn.all (okS cut2 518 10)=true:=by decide +kernel
def np : List (ℕ × ℕ × ℕ):=[(1,2^103+2^150+2^278+2^337+2^401+2^591,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma us : np.all (okS cut2 518 10)=true:=by decide +kernel
def nq : List (ℕ × ℕ × ℕ):=[(1,0x4000000000000000000000000200000000800000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000102000000000000000a0000000000000000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ut : nq.all (okS cut2 518 10)=true:=by decide +kernel
def ns : List (ℕ × ℕ × ℕ):=[(1,0x400000004000040040000000000000000000000102000000000000000200000200000000141000000000200000000000000000001000000000000000000000000000000000800000000001000000000000000140000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma uu : ns.all (okS cut2 518 10)=true:=by decide +kernel
def nt : List (ℕ × ℕ × ℕ):=[(1,0x7fbfffffffffffffffffffffdfbdffffffbf7febffbfffffffff7ffffffffffffefdfffffffffffffffdfffff5ffffffffe9efffffffffdffffdfbffffffffffffafffffffffffffffffffffffffffffefaf5fffffffff7effff5ffffffffffebfffffff,1),(0,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma uv : nt.all (okS cut2 518 10)=true:=by decide +kernel
def ah8:=((nn++np)++(nq++(ns++nt)))
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ah7 : ImpB [] 1 518 11:=imp_runB ah8 bnd2 (by decide +kernel) ((appS (appS ur us) (appS ut (appS uu uv))))
lemma ah6 : ∀ e∈zy,ImpB [] 1 e.1 e.2:=by intro e he;simp only[zy,B4] at he;subst he;exact ah7
def zz : List (ℕ × ℕ):=[(2058,11)]
def nu : List (ℕ × ℕ × ℕ):=[(1,0x80000000000000000400000000000000200000000000000000000000000000000001000000000000000804000100040000000000000000000000000000000000000000000000000000000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma uw : nu.all (okS cut2 2058 10)=true:=by decide +kernel
def nv : List (ℕ × ℕ × ℕ):=[(1,2^50+2^180+2^381+2^423+2^748,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ux : nv.all (okS cut2 2058 10)=true:=by decide +kernel
def nw : List (ℕ × ℕ × ℕ):=[(1,2^3+2^64+2^320,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma uy : nw.all (okS cut2 2058 10)=true:=by decide +kernel
def nz : List (ℕ × ℕ × ℕ):=[(1,(FF^^^0x10000000000000000000000000000000000080000000000000000400000000000000200000000000008000000000200000000001000100000000000804000100040000000000001000000000000000000000000000010004000000000008),1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma uz : nz.all (okS cut2 2058 10)=true:=by decide +kernel
def pd : List (ℕ × ℕ × ℕ):=[(0,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma vc : pd.all (okS cut2 2058 10)=true:=by decide +kernel
def ai1:=((nu++nv)++(nw++(nz++pd)))
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ai0 : ImpB [] 1 2058 11:=imp_runB ai1 bnd2 (by decide +kernel) ((appS (appS uw ux) (appS uy (appS uz vc))))
lemma ah9 : ∀ e∈zz,ImpB [] 1 e.1 e.2:=by intro e he;simp only[zz,B4] at he;subst he;exact ai0
def aa0 : List (ℕ × ℕ):=[(3074,11)]
def pe : List (ℕ × ℕ × ℕ):=[(1,0x20000000000000000000000000000000000000000000002000000000040000000002000000000040000040000000000000008000000000000000008000000000000000000100000000000000000002000000000000000000000020000000000000000,0),(0,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma vd : pe.all (okS cut2 3074 10)=true:=by decide +kernel
def pf : List (ℕ × ℕ × ℕ):=[(1,0x7ffdfffffffffffffffffffffffffffffffffffffffffffffdffffffffffbfffffffffdffffffffffbfffffbfffffffffffffff7fffffffffffffffff7ffffffffffffffffffefffffffffffffffffffdffffffffffffffffffffffdffffffffffffffff,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ve : pf.all (okS cut2 3074 10)=true:=by decide +kernel
def ai4:=(pe++pf)
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ai3 : ImpB [] 1 3074 11:=imp_runB ai4 bnd2 (by decide +kernel) ((appS vd ve))
lemma ai2 : ∀ e∈aa0,ImpB [] 1 e.1 e.2:=by intro e he;simp only[aa0,B4] at he;subst he;exact ai3
def aa1 : List (ℕ × ℕ):=[(336,10),(644,10),(3080,10),(1072,9),(2053,9),(2057,9),(2060,9),(2072,9),(2084,9),(2096,9),(2116,9),(2192,9),(2320,9),(3076,9),(3088,9)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ai6 : aa1.all (λ e=>okEB 1 (pr cut2 e.1) e)=true:=by decide +kernel
lemma ai5 : ∀ e∈aa1,ImpB [] 1 e.1 e.2:=okAllB ai6 bnd2
def aa2 : List (ℕ × ℕ):=[(2184,10),(2120,10),(3104,10),(2065,9)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ai8 : aa2.all (λ e=>okEB 1 (pr cut2 e.1) e)=true:=by decide +kernel
lemma ai7 : ∀ e∈aa2,ImpB [] 1 e.1 e.2:=okAllB ai8 bnd2
def aa3 : List (ℕ × ℕ):=[(164,10),(176,10),(784,10),(776,10),(580,10)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma aj0 : aa3.all (λ e=>okEB 1 (pr cut2 e.1) e)=true:=by decide +kernel
lemma ai9 : ∀ e∈aa3,ImpB [] 1 e.1 e.2:=okAllB aj0 bnd2
def aa4 : List (ℕ × ℕ):=[(1034,10),(2066,10),(146,10),(224,10),(2208,10),(672,10),(2144,10),(2312,10),(1540,10),(280,9)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma aj2 : aa4.all (λ e=>okEB 1 (pr cut2 e.1) e)=true:=by decide +kernel
lemma aj1 : ∀ e∈aa4,ImpB [] 1 e.1 e.2:=okAllB aj2 bnd2
def cut3:=((((zv++zw)++(zy++zz))++((aa0++aa1)++(aa2++(aa3++aa4)))))++cut2
lemma bnd3 : ∀ e∈cut3,ImpB [] 1 e.1 e.2:=apIB ((apIB (apIB (apIB ah0 ah3) (apIB ah6 ah9)) (apIB (apIB ai2 ai5) (apIB ai7 (apIB ai9 aj1))))) bnd2
def aa5 : List (ℕ × ℕ):=[(18,12)]
def pg : List (ℕ × ℕ × ℕ):=[(1,2^59+2^81+2^125+2^461+2^482+2^601,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma vf : pg.all (okS cut3 18 11)=true:=by decide +kernel
def pl : List (ℕ × ℕ × ℕ):=[(1,2^24+2^188+2^245+2^765,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma vg : pl.all (okS cut3 18 11)=true:=by decide +kernel
def pm : List (ℕ × ℕ × ℕ):=[(1,2^289+2^296+2^516,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma vh : pm.all (okS cut3 18 11)=true:=by decide +kernel
def ps : List (ℕ × ℕ × ℕ):=[(1,2^460+2^680+2^681,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma vk : ps.all (okS cut3 18 11)=true:=by decide +kernel
def pt : List (ℕ × ℕ × ℕ):=[(1,0x402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000400000004000000000040000100000000200000000000000000000000000000001000080000000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma vl : pt.all (okS cut3 18 11)=true:=by decide +kernel
def pu : List (ℕ × ℕ × ℕ):=[(1,(FF^^^0x602000000000000000000300000000000000000002000000000000000000001000000004000030000000000000000000000040000000000400000106000000000060000100000000300000000000000020000000000200001800080001000000),1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma vm : pu.all (okS cut3 18 11)=true:=by decide +kernel
def pv : List (ℕ × ℕ × ℕ):=[(0,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma vn : pv.all (okS cut3 18 11)=true:=by decide +kernel
def aj5:=((pg++(pl++pm))++((ps++pt)++(pu++pv)))
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma aj4 : ImpB [] 1 18 12:=imp_runB aj5 bnd3 (by decide +kernel) ((appS (appS vf (appS vg vh)) (appS (appS vk vl) (appS vm vn))))
lemma aj3 : ∀ e∈aa5,ImpB [] 1 e.1 e.2:=by intro e he;simp only[aa5,B4] at he;subst he;exact aj4
def aa6 : List (ℕ × ℕ):=[(160,12)]
def px : List (ℕ × ℕ × ℕ):=[(1,0x20000000000000000000000000000000009100000000000000000000000000000000000000040102000000000000000000000000000000002800000000000000000000000000000000000000000000000000000000000000000000000000080000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma vp : px.all (okS cut3 160 11)=true:=by decide +kernel
def py : List (ℕ × ℕ × ℕ):=[(0,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma vq : py.all (okS cut3 160 11)=true:=by decide +kernel
def pz : List (ℕ × ℕ × ℕ):=[(1,0x7ffdfffffffffffffffffffffffffffffffff6efffffffffffffffffffffffffffffffffffffffbfefdffffffffffffffffffffffffffffffffd7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffff,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma vr : pz.all (okS cut3 160 11)=true:=by decide +kernel
def aj8:=(px++(py++pz))
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma aj7 : ImpB [] 1 160 12:=imp_runB aj8 bnd3 (by decide +kernel) ((appS vp (appS vq vr)))
lemma aj6 : ∀ e∈aa6,ImpB [] 1 e.1 e.2:=by intro e he;simp only[aa6,B4] at he;subst he;exact aj7
def aa7 : List (ℕ × ℕ):=[(516,12)]
def qc : List (ℕ × ℕ × ℕ):=[(0,0x400000000000000000000001800006020000000100000000000000004030000000180000000000000000000000000004040000000020000000000008080020000000108000000000000040040100200000808000000001000000000000001004,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma vs : qc.all (okS cut3 516 11)=true:=by decide +kernel
def qd : List (ℕ × ℕ × ℕ):=[(1,0x800000000000000000000000000000000000000000000000000000008020000200000000000000000000000000000000004000000000000000000000000000000000000000000000010000000100000000000000000000000000000000000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma vt : qd.all (okS cut3 516 11)=true:=by decide +kernel
def qe : List (ℕ × ℕ × ℕ):=[(1,0x40000000100000000000000000000000000100000000000000000000001000000040000000020000000000000088020000000100000000000000000040400000000000000000002000000000000000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma vu : qe.all (okS cut3 516 11)=true:=by decide +kernel
def qf : List (ℕ × ℕ × ℕ):=[(1,2^2+2^45+2^144+2^491+2^641,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma vv : qf.all (okS cut3 516 11)=true:=by decide +kernel
def qg : List (ℕ × ℕ × ℕ):=[(1,2^12+2^111+2^261+2^483+2^499+2^532,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma vw : qg.all (okS cut3 516 11)=true:=by decide +kernel
def qh : List (ℕ × ℕ × ℕ):=[(0,(FF^^^0x400000000000000000000001800006020000000100000000000000004030000000180000000000000000000000000004040000000020000000000008080020000000108000000000000040040100200000808000000001000000000000001004),1),(1,(FF^^^0x800000000000000000000000000000060000000100000000000000008030000200180808000000000000000001000000044000000020000000000000088020200000100000000000010000040501000000008000000002000000200000001004),1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma vx : qh.all (okS cut3 516 11)=true:=by decide +kernel
def ak1:=((qc++(qd++qe))++(qf++(qg++qh)))
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ak0 : ImpB [] 1 516 12:=imp_runB ak1 bnd3 (by decide +kernel) ((appS (appS vs (appS vt vu)) (appS vv (appS vw vx))))
lemma aj9 : ∀ e∈aa7,ImpB [] 1 e.1 e.2:=by intro e he;simp only[aa7,B4] at he;subst he;exact ak0
def aa8 : List (ℕ × ℕ):=[(2049,12)]
def qi : List (ℕ × ℕ × ℕ):=[(1,2^423+2^506+2^642+2^654,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma vy : qi.all (okS cut3 2049 11)=true:=by decide +kernel
def qj : List (ℕ × ℕ × ℕ):=[(1,0x40000000000000000000000000000000000000001000000100000000000200001000000000000000000000000200000000000102002000000000000000000008000000000000000000000000000000000400000000000000000000000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma vz : qj.all (okS cut3 2049 11)=true:=by decide +kernel
def qk : List (ℕ × ℕ × ℕ):=[(1,(FF^^^0x40000000000000000000000040040000000000001000000100000000000204001000000000000000008000000200000000000102002000000000000000000008000000000000000000000000000000000400000000000000000000000000),1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma wb : qk.all (okS cut3 2049 11)=true:=by decide +kernel
def ql : List (ℕ × ℕ × ℕ):=[(0,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma wd : ql.all (okS cut3 2049 11)=true:=by decide +kernel
def ak4:=((qi++qj)++(qk++ql))
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ak3 : ImpB [] 1 2049 12:=imp_runB ak4 bnd3 (by decide +kernel) ((appS (appS vy vz) (appS wb wd)))
lemma ak2 : ∀ e∈aa8,ImpB [] 1 e.1 e.2:=by intro e he;simp only[aa8,B4] at he;subst he;exact ak3
def aa9 : List (ℕ × ℕ):=[(2056,12)]
def qm : List (ℕ × ℕ × ℕ):=[(1,2^47+2^154+2^178+2^195+2^378+2^423,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma we : qm.all (okS cut3 2056 11)=true:=by decide +kernel
def qp : List (ℕ × ℕ × ℕ):=[(1,0x400000000000000008000000000000000000002000000000000000000040000000000000100800010000000000000000000000000000000100000002000000000000000040000040000000000000000000000000000008040008000000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma wf : qp.all (okS cut3 2056 11)=true:=by decide +kernel
def qq : List (ℕ × ℕ × ℕ):=[(1,0x8000008000000000000002000000000000020000000000000000000000000400000000000000000004000000000000000000002000000008000000000000000000080000000000000000000000000000000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma wg : qq.all (okS cut3 2056 11)=true:=by decide +kernel
def qr : List (ℕ × ℕ × ℕ):=[(0,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma wh : qr.all (okS cut3 2056 11)=true:=by decide +kernel
def qs : List (ℕ × ℕ × ℕ):=[(1,(FF^^^0x400000000000000008000008000008000000002000002000000000000060000000000000100800010008400000000040000000004000000100000002000002000000008040008040400000400080000000000000000008040808000000000),1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma wi : qs.all (okS cut3 2056 11)=true:=by decide +kernel
def ak7:=((qm++qp)++(qq++(qr++qs)))
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ak6 : ImpB [] 1 2056 12:=imp_runB ak7 bnd3 (by decide +kernel) ((appS (appS we wf) (appS wg (appS wh wi))))
lemma ak5 : ∀ e∈aa9,ImpB [] 1 e.1 e.2:=by intro e he;simp only[aa9,B4] at he;subst he;exact ak6
def ab0 : List (ℕ × ℕ):=[(3072,12)]
def qt : List (ℕ × ℕ × ℕ):=[(1,2^73+2^247+2^252+2^472,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma wj : qt.all (okS cut3 3072 11)=true:=by decide +kernel
def qu : List (ℕ × ℕ × ℕ):=[(1,0x4000000000010000000000000000000000000000002000000000000000000000000200000000000400000000800000000008000000000000000000000000000000000000000000000000000000000000000000020000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma wk : qu.all (okS cut3 3072 11)=true:=by decide +kernel
def qv : List (ℕ × ℕ × ℕ):=[(0,0x204000000004000000000040000000000008000000008020000000020000000003001000000004014000004000000000000000400000800000000000000000000000081000000001000800000002000000000200000000000c02400000400004000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma wl : qv.all (okS cut3 3072 11)=true:=by decide +kernel
def qw : List (ℕ × ℕ × ℕ):=[(1,2^83+2^129+2^216+2^470+2^569,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma wm : qw.all (okS cut3 3072 11)=true:=by decide +kernel
def qx : List (ℕ × ℕ × ℕ):=[(1,(FF^^^0x4000000000010000000000000000000020000000002000000000000014000000000200000000000400000000800000000008000000000001080000001000000000000000000000200000000000802000000000020000000),1),(0,0x7fdfbffffffffbffffffffffbffffffffffff7ffffffff7fdffffffffdfffffffffcffeffffffffbfebfffffbfffffffffffffffbfffff7ffffffffffffffffffffffff7effffffffefff7fffffffdfffffffffdfffffffffff3fdbfffffbffffbffffff,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma wn : qx.all (okS cut3 3072 11)=true:=by decide +kernel
def al1:=((qt++qu)++(qv++(qw++qx)))
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ak9 : ImpB [] 1 3072 12:=imp_runB al1 bnd3 (by decide +kernel) ((appS (appS wj wk) (appS wl (appS wm wn))))
lemma ak8 : ∀ e∈ab0,ImpB [] 1 e.1 e.2:=by intro e he;simp only[ab0,B4] at he;subst he;exact ak9
def ab1 : List (ℕ × ℕ):=[(528,11),(80,11),(1032,11),(24,10)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma al3 : ab1.all (λ e=>okEB 1 (pr cut3 e.1) e)=true:=by decide +kernel
lemma al2 : ∀ e∈ab1,ImpB [] 1 e.1 e.2:=okAllB al3 bnd3
def cut4:=(((aa5++(aa6++aa7))++((aa8++aa9)++(ab0++ab1))))++cut3
lemma bnd4 : ∀ e∈cut4,ImpB [] 1 e.1 e.2:=apIB ((apIB (apIB aj3 (apIB aj6 aj9)) (apIB (apIB ak2 ak5) (apIB ak8 al2)))) bnd3
def ab2 : List (ℕ × ℕ):=[(2,14)]
def ic : List (ℕ × ℕ × ℕ):=[(1,2^544,0)]
def v0 (i:ℕ):W:=(dp (lz 2) (PZ (pr cut4 2)) (mz 2) (v9 [])).getD i dW
abbrev ab6 : ℕ:=pL ((pr cut4 2).map λ_=>16)
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sc1 : f7 (lz 2) (mz 2) ab6 13 13 12 1 9 0x2739ce729ce5294a739ca5294a518c6729c6318c6318c6318c65194a5194a5194a318c651946118c6308ca318c210 [v0 0,v0 2,v0 3,v0 4,oW (v0 5) (v0 8),v0 6,v0 7,v0 9,v0 10]=false:=by decide +kernel
def yu : List (ℕ × ℕ × ℕ × ℕ × List W):=[(12,1,9,0x2739ce729ce5294a739ca5294a518c6729c6318c6318c6318c65194a5194a5194a318c651946118c6308ca318c210,[v0 0,v0 2,v0 3,v0 4,oW (v0 5) (v0 8),v0 6,v0 7,v0 9,v0 10]),(12,1,10,0x25294a5294a318c652946318c6318c652946318c6318c6318c6318c6318c63194a318c23194611842108c63084210,[v0 0,v0 1,v0 2,v0 3,v0 4,oW (v0 5) (v0 8),v0 6,v0 7,v0 9,v0 10])]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma am6 : ∀ s∈yu,f7 (lz 2) (mz 2) ab6 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[yu,B3,B4,H7,G4] at hs
 rcases hs with rfl|rfl
 · exact sc1
 · decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma an1 : chk [] (pr cut4 2) 2 13 1 (2^544) 0=false:=by rw[<-k7,<-al (F:=f7 (lz 2) (mz 2) ab6 13 13) am6];decide +kernel
lemma wp : ic.all (okS cut4 2 13)=true:=by simp only[ic,List.all_cons,List.all_nil,okS,an1,J3,F5]
def qy : List (ℕ × ℕ × ℕ):=[(1,2^398,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma wq : qy.all (okS cut4 2 13)=true:=by decide +kernel
def rf : List (ℕ × ℕ × ℕ):=[(1,2^363+2^791,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma wt : rf.all (okS cut4 2 13)=true:=by decide +kernel
def rg : List (ℕ × ℕ × ℕ):=[(1,2^446+2^733,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma wu : rg.all (okS cut4 2 13)=true:=by decide +kernel
def rh : List (ℕ × ℕ × ℕ):=[(1,2^64+2^570+2^582+2^616+2^713,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma wv : rh.all (okS cut4 2 13)=true:=by decide +kernel
def ri : List (ℕ × ℕ × ℕ):=[(1,2^379+2^494+2^538,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ww : ri.all (okS cut4 2 13)=true:=by decide +kernel
def rj : List (ℕ × ℕ × ℕ):=[(1,0x8020000000000000002000000000000000000000000010000000000000000000000000000000000000000000000020000080000000000200000000008000000000000000000000000000000000000000000200000010000000000000000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma wx : rj.all (okS cut4 2 13)=true:=by decide +kernel
def rk : List (ℕ × ℕ × ℕ):=[(1,2^34+2^337+2^496+2^586+2^711,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma wy : rk.all (okS cut4 2 13)=true:=by decide +kernel
def rl : List (ℕ × ℕ × ℕ):=[(1,2^132+2^181,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma wz : rl.all (okS cut4 2 13)=true:=by decide +kernel
def rn : List (ℕ × ℕ × ℕ):=[(1,2^151+2^484,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma xa : rn.all (okS cut4 2 13)=true:=by decide +kernel
def jn : List (ℕ × ℕ × ℕ):=[(1,2^295+2^347,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma qz : jn.all (okS cut4 2 13)=true:=by decide +kernel
def jp : List (ℕ × ℕ × ℕ):=[(1,2^197+2^216+2^510,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ra : jp.all (okS cut4 2 13)=true:=by decide +kernel
def jq : List (ℕ × ℕ × ℕ):=[(1,2^207+2^628,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma rb : jq.all (okS cut4 2 13)=true:=by decide +kernel
def jr : List (ℕ × ℕ × ℕ):=[(1,2^305+2^701,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma rc : jr.all (okS cut4 2 13)=true:=by decide +kernel
def js : List (ℕ × ℕ × ℕ):=[(1,0x7f7fffffff7fdfffdffffd7fdfffdfffffffffffffeffefffffffbaffbfffffefbffffffbffebfefffffffffbfffffffffffbfdff7ff77fff7fdfffdfffdff7fff7ffffffffffffffeff7fdfffdfffffff7fffeffffffdffffffeffefffffffbffffffff,1),(0,FF,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma re : js.all (okS cut4 2 13)=true:=by decide +kernel
def al6:=(((ic++(qy++rf))++((rg++rh)++(ri++rj)))++(((rk++rl)++(rn++jn))++((jp++jq)++(jr++js))))
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma al5 : ImpB [] 1 2 14:=imp_runB al6 bnd4 (by decide +kernel) ((appS (appS (appS wp (appS wq wt)) (appS (appS wu wv) (appS ww wx))) (appS (appS (appS wy wz) (appS xa qz)) (appS (appS ra rb) (appS rc re)))))
lemma al4 : ∀ e∈ab2,ImpB [] 1 e.1 e.2:=by intro e he;simp only[ab2,B4] at he;subst he;exact al5
def ab3 : List (ℕ × ℕ):=[(16,13)]
def ie : List (ℕ × ℕ × ℕ):=[(0,2^733,0)]
def c7 (i:ℕ):W:=(dp (lz 16) (PZ (pr cut4 16)) (mz 16) (v9 [])).getD i dW
abbrev fk : ℕ:=pL ((pr cut4 16).map λ_=>16)
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sc6 : f7 (lz 16) (mz 16) fk 12 11 10 0 9 0x252946108c6318465294a11846318c6318c6318c610846318c6308c210 [c7 0,oW (c7 1) (c7 10),c7 2,c7 3,c7 4,oW (c7 5) (c7 7),c7 6,c7 8,c7 10]=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sc7 : f7 (lz 16) (mz 16) fk 12 11 10 0 9 0x252946318c6108c23294a318c6318c6318c6318c6108c6318c6308c210 [c7 0,c7 1,c7 2,c7 3,oW (c7 4) (c7 8),oW (c7 5) (c7 7),c7 6,c7 8,c7 10]=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sc8 : f7 (lz 16) (mz 16) fk 12 11 10 0 9 0x252946318c6108c23294a318c6318c6318c6318c6108c6318c6308c210 [c7 0,oW (c7 1) (c7 8),c7 2,c7 3,c7 4,oW (c7 5) (c7 7),c7 6,c7 8,c7 10]=false:=by decide +kernel
def yy : List (ℕ × ℕ × ℕ × ℕ × List W):=[(10,0,9,0x252946108c6318465294a11846318c6318c6318c610846318c6308c210,[c7 0,oW (c7 1) (c7 10),c7 2,c7 3,c7 4,oW (c7 5) (c7 7),c7 6,c7 8,c7 10]),(10,0,9,0x252946318c6108c23294a318c6318c6318c6318c6108c6318c6308c210,[c7 0,c7 1,c7 2,c7 3,oW (c7 4) (c7 8),oW (c7 5) (c7 7),c7 6,c7 8,c7 10]),(10,0,9,0x252946318c6108c23294a318c6318c6318c6318c6108c6318c6308c210,[c7 0,oW (c7 1) (c7 8),c7 2,c7 3,c7 4,oW (c7 5) (c7 7),c7 6,c7 8,c7 10]),(10,0,8,0x252946318c6318c65294a318c6318c6318c6318c6108c6318c6308c210,[c7 0,c7 1,c7 2,c7 3,oW (c7 4) (c7 8),oW (c7 5) (c7 7),c7 6,c7 10]),(10,0,9,0x252946108c6318465294a11846318c6318c6318c610846318c6308c210,[c7 0,c7 1,c7 2,oW (c7 3) (c7 10),c7 4,oW (c7 5) (c7 7),c7 6,c7 8,c7 10])]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma am9 : ∀ s∈yy,f7 (lz 16) (mz 16) fk 12 11 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by
 intro s hs;simp only[yy,B3,B4,H7,G4] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · exact sc6
 · exact sc7
 · exact sc8
 · decide +kernel
 · decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma sc5 : f7 (lz 16) (mz 16) fk 12 (11+1) 11 0 9 0x252946318c6318c65294a318c6318c6318c6318c6108c6318c6308c210 [c7 0,c7 1,c7 2,c7 3,c7 4,oW (c7 5) (c7 7),c7 6,c7 8,c7 10]=false:=by rw[iq,<-al (F:=f7 (lz 16) (mz 16) fk 12 11) am9];decide +kernel
def yv : List (ℕ × ℕ × ℕ × ℕ × List W):=[(11,0,9,0x252946318c6318c65294a318c6318c6318c6318c6108c6318c6308c210,[c7 0,c7 1,c7 2,c7 3,c7 4,oW (c7 5) (c7 7),c7 6,c7 8,c7 10])]
lemma am7 : ∀ s∈yv,f7 (lz 16) (mz 16) fk 12 12 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[yv,B3,B4,H7,G4] at hs;subst hs;exact sc5
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma am0 : chk [] (pr cut4 16) 16 12 0 (2^733) 0=false:=by rw[<-k7,<-al (F:=f7 (lz 16) (mz 16) fk 12 12) am7];decide +kernel
lemma xb : ie.all (okS cut4 16 12)=true:=by simp only[ie,List.all_cons,List.all_nil,okS,am0,J3,F5]
def rp : List (ℕ × ℕ × ℕ):=[(1,0x100000000000000000000000000000000000800000000000000020000000001000000000000000000010000000000000008000000080000000000004000000000000000000000400002000800000000000800000000000000000000000200,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma xc : rp.all (okS cut4 16 12)=true:=by decide +kernel
def rt : List (ℕ × ℕ × ℕ):=[(1,2^637+2^733,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma xd : rt.all (okS cut4 16 12)=true:=by decide +kernel
def ru : List (ℕ × ℕ × ℕ):=[(1,2^154+2^297+2^327+2^571+2^772,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma xe : ru.all (okS cut4 16 12)=true:=by decide +kernel
def rv : List (ℕ × ℕ × ℕ):=[(0,0x800410000000000000000814000001000080002000100002000000880081000000480001002000040008000000010000000000000008080000080000008100006000000000000000000080400002000840000000000800020000400400000020000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma xf : rv.all (okS cut4 16 12)=true:=by decide +kernel
def rx : List (ℕ × ℕ × ℕ):=[(1,2^105+2^251+2^355+2^493,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma xg : rx.all (okS cut4 16 12)=true:=by decide +kernel
def ry : List (ℕ × ℕ × ℕ):=[(1,2^119+2^791,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma xh : ry.all (okS cut4 16 12)=true:=by decide +kernel
def rz : List (ℕ × ℕ × ℕ):=[(0,2^105+2^119+2^124+2^327+2^742,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma xi : rz.all (okS cut4 16 12)=true:=by decide +kernel
def sa : List (ℕ × ℕ × ℕ):=[(1,2^89+2^124+2^199+2^303+2^523+2^620,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma xj : sa.all (okS cut4 16 12)=true:=by decide +kernel
def sb : List (ℕ × ℕ × ℕ):=[(1,0x400000000010000000000080000000000002000000000080000000400000000000040000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000200000400000010000000,0)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma xk : sb.all (okS cut4 16 12)=true:=by decide +kernel
def jt : List (ℕ × ℕ × ℕ):=[(0,0x7f7ffbefffffffbfdffffff7ebfffffeffff7fffdfffeffffdffffff77ff7effffffb7fffeffdffffbfff7fffffffefffffffffffffff7f7fffff77fffff7effff9fffffffffffffffffff7fbffffdfff7bfffffef7ff5fffdffffbffbffffffdfffffff,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma rq : jt.all (okS cut4 16 12)=true:=by decide +kernel
def ju : List (ℕ × ℕ × ℕ):=[(1,0x7f7fffeffffeffbfdfffffffefffffffffff7fffdfffeff7fdfffffff7ff7ffdffffb7fffeffdffffbfffffffffffefffffffffffffff7f7fffff77fffff7dffffbffffff7fff7ffffffff7fbffffdfff3ffffffef7ff5fffdfdfffffbffffffeffffdff,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma rs : ju.all (okS cut4 16 12)=true:=by decide +kernel
def al9:=(((ie++(rp++rt))++(ru++(rv++rx)))++((ry++(rz++sa))++(sb++(jt++ju))))
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma al8 : ImpB [] 1 16 13:=imp_runB al9 bnd4 (by decide +kernel) ((appS (appS (appS xb (appS xc xd)) (appS xe (appS xf xg))) (appS (appS xh (appS xi xj)) (appS xk (appS rq rs)))))
lemma al7 : ∀ e∈ab3,ImpB [] 1 e.1 e.2:=by intro e he;simp only[ab3,B4] at he;subst he;exact al8
def cut5:=((ab2++ab3))++cut4
lemma bnd5 : ∀ e∈cut5,ImpB [] 1 e.1 e.2:=apIB ((apIB al4 al7)) bnd4
lemma bAll : ∀ e∈cut5,ImpB [] 1 e.1 e.2:=bnd5
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma rOk : pOk 0 (pr cut5 0)=true:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma an2 : chk [] (pr cut5 0) 0 14 0 FF 1=false:=by decide +kernel
def gm0 : List (ℕ × ℕ):=[(FF,1)]
lemma gc0 : mFull gm0=true:=ffull
lemma gk0 : ∀ p∈gm0,chk [] (pr cut5 0) 0 14 0 p.1 p.2=false:=by intro p hp;simp only[gm0,B4] at hp;subst hp;exact an2
def iw (i:ℕ):W:=(dp (lz 0) (PZ (pr cut5 0)) (mz 0) (v9 [])).getD i dW
abbrev gq : ℕ:=pL ((pr cut5 0).map λ_=>16)
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ap5 : f7 (lz 0) (mz 0) gq 14 14 13 1 9 0x139ce52a52949ce939ce739ce739ce7294a5294a5294a5294a53a52739ce94a4e739ce7294a93a4a5294a5294a729ce5294a5294a5394a739ca739ce729ce5294a729ce5194a528ca329465194e518c6319ca529ce739ce739ce729463294611946318c63084610 [iw 0,iw 2,iw 3,iw 4,iw 5,iw 6,iw 7,oW (iw 8) (iw 9),iw 11]=false:=by decide +kernel
def td : List (ℕ × ℕ × ℕ × ℕ × List W):=[(13,1,9,0x139ce52a52949ce939ce739ce739ce7294a5294a5294a5294a53a52739ce94a4e739ce7294a93a4a5294a5294a729ce5294a5294a5394a739ca739ce729ce5294a729ce5194a528ca329465194e518c6319ca529ce739ce739ce729463294611946318c63084610,[iw 0,iw 2,iw 3,iw 4,iw 5,iw 6,iw 7,oW (iw 8) (iw 9),iw 11])]
lemma ac7 : ∀ s∈td,f7 (lz 0) (mz 0) gq 14 14 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2=false:=by intro s hs;simp only[td,B3,B4,H7,G4] at hs;subst hs;exact ap5
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma an3 : chk [] (pr cut5 0) 0 14 1 (2^233) 0=false:=by rw[<-k7,<-al (F:=f7 (lz 0) (mz 0) gq 14 14) ac7];decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma an4 : chk [] (pr cut5 0) 0 14 1 (2^118) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma an5 : chk [] (pr cut5 0) 0 14 1 (2^210) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma an6 : chk [] (pr cut5 0) 0 14 1 (2^158+2^316+2^520) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma an7 : chk [] (pr cut5 0) 0 14 1 (2^40+2^504+2^603) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma an8 : chk [] (pr cut5 0) 0 14 1 (2^59+2^237+2^784) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma an9 : chk [] (pr cut5 0) 0 14 1 (2^313+2^667+2^786) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ap0 : chk [] (pr cut5 0) 0 14 1 (2^61+2^331+2^332+2^765) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ap1 : chk [] (pr cut5 0) 0 14 1 (2^142+2^178+2^273+2^335+2^350+2^627) 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma ap2 : chk [] (pr cut5 0) 0 14 1 0x400000000000008800000000000001000002000000000000000000004000000000000000000000000000000010002000200000000000000000000000000000000000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma am1 : chk [] (pr cut5 0) 0 14 1 0x7ffaffffdffffffffffffffffffffffff7ffffbffff7fffff7ff77fffffffffffffefefffcffffffffffffffffffffbfffffffffffffffffbfff67ffedffffefffddffdfffffddfffffbfffffffbffffbfffbfffffbfffffffffffffd7fffeffffffffff 1=false:=by decide +kernel
def gm1 : List (ℕ × ℕ):=[(2^233,0),(2^118,0),(2^210,0),(2^158+2^316+2^520,0),(2^40+2^504+2^603,0),(2^59+2^237+2^784,0),(2^313+2^667+2^786,0),(2^61+2^331+2^332+2^765,0),(2^142+2^178+2^273+2^335+2^350+2^627,0),(0x400000000000008800000000000001000002000000000000000000004000000000000000000000000000000010002000200000000000000000000000000000000000000000000000000000000000000000,0),(0x7ffaffffdffffffffffffffffffffffff7ffffbffff7fffff7ff77fffffffffffffefefffcffffffffffffffffffffbfffffffffffffffffbfff67ffedffffefffddffdfffffddfffffbfffffffbffffbfffbfffffbfffffffffffffd7fffeffffffffff,1)]
set_option maxRecDepth 20000000 in
set_option maxHeartbeats 200000000 in
lemma gc1 : mFull gm1=true:=by decide +kernel
lemma gk1 : ∀ p∈gm1,chk [] (pr cut5 0) 0 14 1 p.1 p.2=false:=by
 intro p hp;simp only[gm1,B3,B4,H7,G4] at hp
 rcases hp with h|h|h|h|h|h|h|h|h|h|h
 · subst h;exact an3
 · subst h;exact an4
 · subst h;exact an5
 · subst h;exact an6
 · subst h;exact an7
 · subst h;exact an8
 · subst h;exact an9
 · subst h;exact ap0
 · subst h;exact ap1
 · subst h;exact ap2
 · subst h;exact am1
lemma rAll : ∀ t≤ 1,(∃ e∈(pr cut5 0),15≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk [] (pr cut5 0) 0 14 t p.1 p.2=false:=by
 intro t ht
 interval_cases t
 · exact A6 ⟨gm0,gc0,gk0⟩
 · exact A6 ⟨gm1,gc1,gk1⟩
theorem iroot : ∀ q< 15,¬ SolB (mz 0) (tz 0) q 1 (C (mz 0) (WZ [] 0)) :=
 rootB rOk (by decide) (λ e he=>bAll e (G8 he)) rAll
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
lemma x3 {S:Set ℕ}{w:Y ℕ}(e:∀ x∈w,x∈S)(d:0∈S)(i:ℕ):w.getD i 0∈S:=by
 rw[List.getD_eq_getElem?_getD]
 by_cases h:i< w.length
 · rw[List.getElem?_eq_getElem h];exact e _ (List.getElem_mem h)
 · rw[List.getElem?_eq_none (by omega)];exact d
lemma ab8 {w:Y ℕ}(d:∀ x∈w,x&&&m=x)(g:Gate):gv m w g&&&m=gv m w g:=by
 have rd:∀ i,w.getD i 0&&&m=w.getD i 0:=λ i=>x3 (S:={x|x&&&m=x}) d (by simp) i;unfold gv
 split
 · simp
 · exact rd _
 · rw[E7,rd]
 · simp
 · exact rd _
 · rw[Nat.and_or_distrib_right,rd,rd]
 · simp
 · rw[s9 (J0 m),rd]
 · simp
lemma zf {d:Y Gate}:∀ {w:Y ℕ},(∀ x∈w,x&&&m=x)->∀ x∈ex m d w,x&&&m=x:=by
 induction d with
 | nil=>intro w hw;exact hw
 | cons g d ih =>
  intro w hw;refine ih (w:=w++[gv m w g]) λ x hx=>?_;simp only[C6,B4] at hx
  rcases hx with hx|rfl
  · exact hw x hx
  · exact ab8 m hw g
lemma fj (w:Y ℕ)(b i:ℕ):(w.map (λ x=>x.testBit b)).getD i false=(w.getD i 0).testBit b:=by
 rw[List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
 cases w[i]?<;>simp
lemma ab7 {b:ℕ}(hb:m.testBit b=true)(w:Y ℕ)(g:Gate)(hg:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) : (gv m w g).testBit b=g.op.eval (g.inputs.map λ i=>(w.map (λ x=>x.testBit b)).getD i false):=by
 have e1:∀ l,GateOp.and.eval l=l.all id:=λ_=>rfl;have e2:∀ l,GateOp.or.eval l=l.any id:=λ_=>rfl;have e3:∀ l,GateOp.not.eval l=!(l.headD false):=λ_=>rfl;obtain⟨o,l⟩:=g;obtain⟨e,d⟩:=hg;simp only[fj];simp only[D4,Set.mem_singleton_iff] at e;simp only at d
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
lemma ze {b:ℕ}(hb:m.testBit b=true)(d:Y Gate):∀ (w:Y ℕ), (∀ g∈d,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> (ex m d w).map (λ x=>x.testBit b) = d.foldl (λ w g=>w++[g.op.eval (g.inputs.map λ i=>w.getD i false)]) (w.map (λ x=>x.testBit b)):=by
 induction d with
 | nil=>intro w _;rfl
 | cons g d ih =>intro w hg;rw[List.foldl_cons,<-ab7 m hb w g (hg g J6)];have:=ih (w++[gv m w g]) (λ x hx=>hg x (D7 _ hx));rw[H9] at this;exact this
def isN : GateOp->Bool
 | .not=>true
 | _=>false
def nN (gs:List Gate):ℕ:=(gs.filter λ g=>isN g.op).length
lemma am4 (D:Circuit):nN D.gates=PEqualNP.NotBracket.notCount D:=by unfold nN PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma ex_solB {T:ℕ}(f:Y Gate):∀ (w:Y ℕ) (S:Set ℕ) (u:ℕ),(∀ x∈w,x∈S)->0∈S->m∈S -> (∀ g∈f,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> nN f≤ u -> (∃ i,(ex m f w).getD i 0=T)->SolB m T f.length u S:=by
 induction f with
 | nil =>rintro w S u hw h0 _ _ _ ⟨i,rfl⟩;exact .done (x3 hw h0 i)
 | cons g f ih =>
  intro w S u hw h0 hm hg hu hT;have n:=λ x hx=>hg x (D7 _ hx);have rd:=λ i=>x3 hw h0 i
  have k:nN f≤ u :=le_trans (((List.sublist_cons_self g f).filter (λ g=>isN g.op)).length_le) hu
  have e:gv m w g∈S->SolB m T (g :: f).length u S:=λ h =>
   (ih (w++[gv m w g]) S u (λ x hx=>by
    simp only[C6,B4] at hx
    rcases hx with hx|rfl
    · exact hw x hx
    · exact h) h0 hm n k hT).mono (by simp) le_rfl H6
  have go:∀ u',nN f≤ u' ->
    SolB m T f.length u' (insert (gv m w g) S):=λ u' hu2=>ih (w++[gv m w g]) _ u' (λ x hx=>by
    simp only[C6,B4] at hx
    rcases hx with hx|rfl
    · exact A6 (hw x hx)
    · exact A5 rfl) (A6 h0) (A6 hm) n hu2 hT
  obtain⟨t,z⟩:=hg g J6;obtain⟨o,l⟩:=g;simp only[D4,Set.mem_singleton_iff] at t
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
lemma am3 : mz 0< 2 ^ (2*NN):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yf : (List.range (2*NN)).all (λ k=>!(mz 0).testBit k || (List.finRange 6).any λ i=>(List.finRange 6).any λ j => (rawP.map (λ x=>x.testBit k) == PEqualNP.Represents.oneEach i j) && (TG.testBit k == Nat.testBit 4006711319 (6*i.val+j.val)))=true:=by decide +kernel
theorem ac5 (gates:Y Gate)(o:ℕ)(hD:FanInTwo ⟨gates,o⟩)(hf:∀ i j:Fin 6,Circuit.eval ⟨gates,o⟩ (PEqualNP.Represents.oneEach i j)=Nat.testBit 4006711319 (6*i.val+j.val)) : (ex (mz 0) gates (rawP.map (·&&&mz 0))).getD o 0=tz 0:=by
 have d:∀ x∈rawP.map (·&&&mz 0),x&&&mz 0=x:=by intro x hx;simp only[D1] at hx;obtain⟨w,_,rfl⟩:=hx;rw[E7,J0]
 have t:∀ x∈ex (mz 0) gates (rawP.map (·&&&mz 0)),x&&&mz 0=x:=zf (mz 0) d;have h:=x3 (S:={x|x&&&mz 0=x}) t (by simp) o;apply A7;intro k;have e1:=congrArg (λ x=>x.testBit k) h;simp only[A3] at e1;rw[<-e1];have v:(tz 0).testBit k=(TG.testBit k&&(mz 0).testBit k):=by simp only[tz,nl,A3]
 rw[v]
 cases hk:(mz 0).testBit k with
 | false=>simp only[Bool.and_false]
 | true =>
  simp only[F5]
  have f:k< 2*NN:=by
   by_contra hge
   have z:(mz 0).testBit k=false :=K2 (lt_of_lt_of_le am3 (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
   rw[z] at hk;exact Bool.noConfusion hk
  have hm:=E1.1 yf k (K3.2 f);simp only[hk,H8,Bool.false_or,K0,B1,beq_iff_eq] at hm;obtain⟨i,_,j,_,n,h0⟩:=hm
  have e:(rawP.map (·&&&mz 0)).map (λ x=>x.testBit k)=PEqualNP.Represents.oneEach i j:=by rw[<-n];simp only[List.map_map,Function.comp_def,A3,hk,F5]
  rw[<-fj,ze (mz 0) hk gates _ hD,e,h0];exact hf i j
theorem bridgeB (D:Circuit)(d:FanInTwo D)(u:ℕ)(f:PEqualNP.NotBracket.notCount D≤ u)(e:∀ i j:Fin 6,D.eval (PEqualNP.Represents.oneEach i j)=Nat.testBit 4006711319 (6*i.val+j.val)) : SolB (mz 0) (tz 0) D.size u (C (mz 0) (WZ [] 0)):=by
 obtain⟨gates,o⟩:=D
 exact ex_solB (mz 0) gates (rawP.map (·&&&mz 0)) (C (mz 0) (WZ [] 0)) u
  (λ x hx=>by
   simp only[D1] at hx;obtain⟨w,hw,rfl⟩:=hx
   exact A5 ⟨w,by simp[v9,hw],rfl⟩)
  (A6 (Set.mem_insert _ _)) (A6 (Set.mem_insert_of_mem _ rfl)) d
  (by rw[show nN gates=PEqualNP.NotBracket.notCount ⟨gates,o⟩ from am4 ⟨gates,o⟩];exact f) ⟨o,ac5 gates o d e⟩
def witness : PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[3,10]⟩,⟨.or,[4,7]⟩,⟨.or,[9,13]⟩,⟨.or,[2,12]⟩,⟨.or,[12,13]⟩,⟨.and,[0,8]⟩,⟨.or,[5,14]⟩,⟨.and,[15,18]⟩,⟨.or,[16,17]⟩,⟨.or,[6,19]⟩,⟨.and,[16,21]⟩,⟨.or,[1,22]⟩,⟨.or,[20,21]⟩,⟨.not,[23]⟩,⟨.and,[24,25]⟩],26⟩
def wOp (m:Bool):PEqualNP.CircuitLowerBounds.GateOp->Bool|.and=>true|.or=>true|.not=>!m|_=>false
lemma w_chk : witness.gates.all (λ g=>wOp false g.op&&Nat.ble g.inputs.length 2)=true:=by decide +kernel
lemma w_ok : PEqualNP.MetaComplexity.FanInTwo witness:=by intro g hg;have h:=E1.1 w_chk g hg;simp only[B1,Nat.ble_eq] at h;obtain⟨op,l⟩:=g;cases op<;>simp_all[wOp]
lemma w_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness:=by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack;decide +kernel
lemma w_nc : PEqualNP.NotBracket.notCount witness≤ 1:=by decide +kernel
lemma w_size : witness.size≤ 15:=by decide +kernel
lemma w_rep : PEqualNP.Represents.Represents (λ(i j:Fin 6)=>Nat.testBit 4006711319 (6*i.val+j.val)) witness:=by unfold PEqualNP.Represents.Represents;decide +kernel
theorem lower : (∀ C:PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C -> PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C -> PEqualNP.NotBracket.notCount C≤ 1 -> PEqualNP.Represents.Represents (λ(i j:Fin 6)=>Nat.testBit 4006711319 (6*i.val+j.val)) C -> 15≤ C.size) :=
 λ D hD _ hn hf=>by
  by_contra hlt;exact iroot D.size (by omega) (bridgeB D hD 1 hn hf)
end PEqualNP.Outside.V_meta_124738__k15
open PEqualNP.Outside.V_meta_124738__k15 in
theorem PEqualNP.Outside.V_meta_124738__k15 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4006711319 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4006711319 (6 * i.val + j.val)) C →
  15 ≤ C.size)) :=
  ⟨⟨witness,w_ok,w_rb,w_nc,w_size,w_rep⟩, lower⟩
