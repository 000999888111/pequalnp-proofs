import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127460__k14
abbrev I:=Finset
abbrev J:=Bool
abbrev Y:=List
abbrev A1:=@Finset.card_insert_of_notMem
abbrev A2:=@Or.inr
abbrev A3:=@Or.inl
abbrev A4:=@Finset.mem_insert
abbrev A5:=@Nat.testBit_and
abbrev A6:=@List.mem_cons
abbrev A7:=@Nat.eq_of_testBit_eq
abbrev A8:=@Bool.and_eq_true
abbrev A9:=@Nat.eq_of_beq_eq_true
abbrev B1:=@List.mem_singleton
abbrev B2:=@Bool.cond_false
abbrev B3:=@Bool.cond_true
abbrev B4:=@Finset.insert_eq_of_mem
abbrev B5:=@List.not_mem_nil
abbrev B6:=@Nat.testBit_xor
abbrev B7:=@List.map_cons
abbrev B8:=@Nat.ble_eq_true_of_le
abbrev B9:=@List.mem_map_of_mem
abbrev C0:=@Finset.card_insert_le
abbrev C1:=@List.pairwise_cons
abbrev C2:=@Finset.filter_insert
abbrev C3:=@List.mem_append
abbrev C4:=@Ne.symm
abbrev C5:=@Nat.exists_testBit_of_ne_zero
abbrev C6:=@List.mem_filter
abbrev C7:=@Nat.testBit_shiftRight
abbrev C8:=@Nat.testBit_or
abbrev C9:=@List.filter_cons
abbrev D0:=@List.flatMap_cons
abbrev D1:=@List.nodup_cons
abbrev D2:=@List.mem_map
abbrev D3:=@List.mem_cons_of_mem
abbrev D4:=@List.pairwise_map
abbrev D5:=@Bool.not_eq_true'
abbrev D6:=@Bool.eq_false_iff
abbrev D7:=@Finset.insert_erase
abbrev D8:=@or_false
abbrev D9:=@Set.mem_insert_iff
abbrev E0:=@Bool.not_eq_false
abbrev E1:=@ite_eq_left
abbrev E2:=@Finset.insert_comm
abbrev E3:=@Nat.beq_refl
abbrev E4:=@Bool.or_eq_true
abbrev E5:=@List.all_eq_true
abbrev E6:=@List.filter_sublist
abbrev E7:=@Finset.coe_insert
abbrev E8:=@List.mem_append_left
abbrev E9:=@Nat.and_assoc
abbrev F1:=@ite_eq_right
abbrev F2:=@Nat.and_comm
abbrev F3:=@decide_eq_true_eq
abbrev F4:=@List.mem_toFinset
abbrev F5:=@List.mem_of_mem_filter
abbrev F6:=@List.length_map
abbrev F7:=@Set.insert_subset_insert
abbrev F8:=@Finset.mem_coe
abbrev F9:=@Finset.card_le_card
abbrev G0:=@Set.subset_union_right
abbrev G1:=@Bool.false_eq_true
abbrev G2:=@List.mem_append_right
abbrev G3:=@not_false_eq_true
abbrev G4:=@List.length_cons
abbrev G5:=@Finset.mem_erase
abbrev G6:=@Nat.eq_zero_or_pos
abbrev G7:=@List.mem_cons_self
abbrev G8:=@false_or
abbrev G9:=@Bool.true_and
abbrev H0:=@Bool.and_true
abbrev H1:=@Nat.le_of_ble_eq_true
abbrev H2:=@Nat.testBit_two_pow_mul_add
abbrev H3:=@Finset.filter_subset_filter
abbrev H4:=@Nat.beq_eq
abbrev H5:=@Finset.subset_insert
abbrev H6:=@Nat.and_self
abbrev H7:=@Nat.zero_testBit
abbrev H8:=@Finset.mem_insert_of_mem
abbrev H9:=@Nat.testBit_mod_two_pow
abbrev J0:=@List.append_assoc
abbrev J1:=@Nat.ne_of_beq_eq_false
abbrev J2:=@subset_rfl
abbrev J3:=@Finset.ext
abbrev J4:=@List.map_append
abbrev J5:=@List.ne_nil_of_mem
abbrev J6:=@Set.subset_insert
abbrev J7:=@List.nodup_append
abbrev J8:=@Bool.not_true
abbrev J9:=@List.any_eq_true
abbrev K0:=@Nat.testBit_div_two_pow
abbrev K1:=@Nat.testBit_lt_two_pow
abbrev K2:=@List.perm_iff_count
variable {R:ℕ->ℕ}
def op (d:Bool)(a b:ℕ):ℕ:=bif d then a|||b else a&&&b
lemma g4 (d:J)(a b:ℕ):op d a b=op d b a:=by cases d<;>simp[op,F2,Nat.or_comm]
lemma a9 (d:J)(a b i:ℕ):(op d a b).testBit i = bif d then a.testBit i||b.testBit i else a.testBit i&&b.testBit i:=by cases d<;>simp[op]
lemma bp (d:J)(a:ℕ):op d a a=a:=by cases d<;>simp[op]
def Al (R:ℕ->ℕ)(d:Bool)(a b:ℕ):Prop:=(R a&&&R b)≤ (bif d then 1 else 0)
lemma Al.symm {d:J}{a b:ℕ}(h:Al R d a b):Al R d b a:=by unfold Al at *;rwa[F2]
def Z0 : ℕ->ℕ:=λ_=>0
lemma tj (d:J)(a b:ℕ):Al Z0 d a b:=by simp[Al,Z0]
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
 | bi ha hb _ ih=>exact .bi ha hb (tj _ _ _) ih
def a0 (m T k t:ℕ)(S:Set ℕ):Prop := ∀ q u,u≤ t->q< k->q+t≤ k+u->¬ Steps m T q u S
lemma a0.of_sol {m T k t:ℕ}{S:Set ℕ}(h:∀ q< k,¬ Sol Z0 m T q S):a0 m T k t S :=
 λ q _ _ hq _ hs=>h q hq hs.sol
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
 | @bi k t d a b U _ _ _ ih =>refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (tj _ _ _) (ih.mono le_rfl ?_);intro x hx;simp at hx⊢;grind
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
  · refine⟨k+1,by omega,t+1,insert a (S1.erase (a^^^m)),?_,.un (by rwa[D7 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    · exact ha
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
 | @bi q S d a b ha hb hal _ ih =>
  obtain⟨k,hk,t,S1,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  · by_cases f:a=b
    · subst f;rw[bp] at hs;exact⟨k,by omega,t,S1,λ x hx=>(hs hx).elim (λ e=>e ▸ ha) id,hl⟩
    refine⟨k+1,by omega,t,insert a (insert b (S1.erase (op d a b))),?_,.bi f hal (by rwa[D7 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    · exact ha
    · exact hb
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
def C (m:ℕ)(S:Set ℕ):Set ℕ:=S∪{0,m}
lemma r6 {m:ℕ}{S S':Set ℕ}(h:S⊆S'):C m S⊆C m S':=Set.union_subset_union_left _ h
lemma a8 (m:ℕ)(S:Set ℕ):S⊆C m S:=Set.subset_union_left
def Un (m a:ℕ)(S S':Finset ℕ):Prop:=∃ U,S=insert a U∧S'=insert (a^^^m) U
def Bi (R:ℕ->ℕ)(d:Bool)(a b:ℕ)(S S':Finset ℕ):Prop := a≠b∧∃ U,S=insert a (insert b U)∧S'=insert (op d a b) U∧Al R d a b
lemma Un.live {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S') : Live R m T (k+1) (t+1) S:=by obtain⟨U,rfl,rfl⟩:=h;exact .un d
lemma Bi.live {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(j:Live R m T k t S') : Live R m T (k+1) t S:=by obtain⟨e,U,rfl,rfl,f⟩:=h;exact .bi e f j
lemma Bi.symm {a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S'):Bi R d b a S S':=by obtain⟨e,U,rfl,rfl,f⟩:=h;exact⟨e.symm,U,E2 _ _ _,by rw[g4],f.symm⟩
lemma Un.sub {m a:ℕ}{S S':I ℕ}(h:Un m a S S'):a∈S∧S'⊆insert (a^^^m) S:=by obtain⟨U,rfl,rfl⟩:=h;exact⟨by simp,Finset.insert_subset_insert _ (H5 _ _)⟩
lemma Bi.sub {a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S') : a∈S∧b∈S∧S'⊆insert (op d a b) S:=by obtain⟨_,U,rfl,rfl,_⟩:=h;refine⟨by simp,by simp,Finset.insert_subset_insert _ ?_⟩;intro x hx;simp[hx]
def Min (R:ℕ->ℕ)(m T k t:ℕ)(S:Finset ℕ):Prop:=Live R m T k t S∧a0 m T k t (C m S)
lemma Un.steps {m T a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:Steps m T q u (C m S')) : Steps m T (q+1) (u+1) (C m S):=by
 obtain⟨ha,d⟩:=h.sub;refine .un (a:=a) (a8 _ _ (by simpa using ha)) (e.widen ?_);intro x hx
 rcases hx with hx|hx
 · have:=d hx;simp at this
   rcases this with rfl|h'
   · exact A3 rfl
   · exact A2 (A3 h')
 · exact A2 (A2 hx)
lemma Bi.steps {m T a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(f:Steps m T q u (C m S')) : Steps m T (q+1) u (C m S):=by
 obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (a:=a) (b:=b) (a8 _ _ (by simpa using ha)) (a8 _ _ (by simpa using hb)) (f.widen ?_);intro x hx
 rcases hx with hx|hx
 · have:=e hx;simp at this
   rcases this with rfl|h'
   · exact A3 rfl
   · exact A2 (A3 h')
 · exact A2 (A2 hx)
lemma Un.min {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S')(e:a0 m T (k+1) (t+1) (C m S)):Min R m T k t S' :=
 ⟨d,λ q u hu hq hqt hs=>e (q+1) (u+1) (by omega) (by omega) (by omega) (h.steps hs)⟩
lemma Bi.min {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:Live R m T k t S')(f:a0 m T (k+1) t (C m S)):Min R m T k t S' :=
 ⟨e,λ q u hu hq hqt hs=>f (q+1) u hu (by omega) (by omega) (h.steps hs)⟩
lemma Un.fresh {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S')(e:a0 m T (k+1) (t+1) (C m S)):a^^^m∉C m S:=by
 intro hg;apply e k t (by omega) (by omega) (by omega);refine d.steps.widen λ x hx=>?_;have:=h.sub.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact A3 h'
lemma Bi.fresh {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:Live R m T k t S')(f:a0 m T (k+1) t (C m S)):op d a b∉C m S:=by
 intro hg;apply f k t le_rfl (by omega) (by omega);refine e.steps.widen λ x hx=>?_;have:=h.sub.2.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact A3 h'
lemma Min.size {m T:ℕ}:∀ {k t:ℕ} {S:I ℕ},Min R m T k t S->S.card+t≤ k+1∧t≤ k:=by
 intro k t S ⟨hl,hm⟩
 induction hl with
 | stop=>simp
 | @un k t a U hl ih =>have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have ih:=ih (hu.min hl hm).2;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (a8 _ _ (by simp[h]));have h1:=C0 a U;rw[A1 hf] at ih;omega
 | @bi k t d a b U hab hal hl ih =>have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have ih:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (a8 _ _ (by simp[h]));have h1:=C0 a (insert b U);have h2:=C0 b U;rw[A1 hf] at ih;omega
def kr (a n:ℕ)(X:Finset ℕ):Finset ℕ:=insert a (X.erase n)
lemma kt {m a n c:ℕ}{X X':I ℕ}(h:Un m c X X')(d:c≠n)(e:c^^^m≠n) : Un m c (kr a n X) (kr a n X'):=by obtain⟨U,rfl,rfl⟩:=h;refine⟨insert a (U.erase n),?_,?_⟩<;>ext x<;>simp[kr]<;>grind
lemma ks {a n b c:ℕ}{d:J}{X X':I ℕ}(h:Bi R d b c X X')(j:b≠n)(k:c≠n)(u:op d b c≠n):Bi R d b c (kr a n X) (kr a n X'):=by obtain⟨e,U,rfl,rfl,f⟩:=h;refine⟨e,insert a (U.erase n),?_,?_,f⟩<;>ext x<;>simp[kr]<;>grind
lemma cw {m a:ℕ}{X:I ℕ}(h:a^^^m∈X):Un m a (kr a (a^^^m) X) X :=
 ⟨X.erase (a^^^m),rfl,by rw[D7 h]⟩
lemma qi {m a:ℕ}{S S':I ℕ}(h:Un m a S S')(hn:a^^^m∉S):kr a (a^^^m) S'=S:=by obtain⟨U,rfl,rfl⟩:=h;simp at hn;simp[kr,hn.2]
lemma fx {m c n:ℕ}{X X':I ℕ}(h:Un m c X X')(hn:n∈X)(d:c≠n):n∈X':=by obtain⟨U,rfl,rfl⟩:=h;simp at hn⊢;exact A2 (hn.resolve_left (C4 d))
lemma eu {b c n:ℕ}{d:J}{X X':I ℕ}(h:Bi R d b c X X')(hn:n∈X)(e:b≠n)(f:c≠n):n∈X':=by
 obtain⟨_,U,rfl,rfl,_⟩:=h;simp at hn⊢;rcases hn with h|h|h
 · exact absurd h.symm e
 · exact absurd h.symm f
 · exact A2 h
lemma jl {m T:ℕ}:∀ (k t:ℕ) (S:I ℕ),Min R m T k t S->2≤ S.card -> (∃ k0 d a b S1,k=k0+1∧Bi R d a b S S1∧Live R m T k0 t S1) ∨ (∃ k0 t0 a d c S1 S2,k=k0+2∧t=t0+1∧Un m a S S1∧Bi R d (a^^^m) c S1 S2∧Live R m T k0 t0 S2) ∨ (∃ k0 t0 a a' d S1 S2 S3,k=k0+3∧t=t0+2∧Un m a S S1∧a'≠a^^^m∧Un m a' S1 S2 ∧ Bi R d (a^^^m) (a'^^^m) S2 S3∧Live R m T k0 t0 S3):=by
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih =>
 intro t S hS hc;obtain⟨hl,hm⟩:=hS
 cases hl with
 | stop=>simp at hc
 | @bi k t d a b U hab hal hl=>exact A3 ⟨k,d,a,b,_,rfl,⟨hab,U,rfl,rfl,hal⟩,hl⟩
 | @un k t a U hl =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:=hu.fresh hl hm;have hn:a^^^m∉insert a U:=λ h=>hf (a8 _ _ (by simpa using h));have f:=hu.min hl hm;have q0:∀ c:ℕ,c^^^m^^^m=c:=λ c=>by simp
  have q1:2≤ (insert (a^^^m) U).card:=by have h1:=C0 a U;rw[A1 (λ h=>hn (by simp[h]))];omega
  generalize hS1:insert (a^^^m) U=S1 at *
  have j:a^^^m∈S1:=by rw[<-hS1];simp
  have h0:=qi hu hn
  have h6:∀ {c k2 t2 S2},Un m c S1 S2->Live R m T k2 t2 S2->k=k2+1->t=t2+1->c≠a^^^m∧c^^^m≠a^^^m:=by
   intro c k2 t2 S2 h2 hl2 hk ht';constructor
   · rintro rfl;have n:=h2.sub.2;rw[q0] at n;apply hm (k2+1) (t2+1) (by omega) (by omega) (by omega);refine .un (a:=a) (a8 _ _ (by simp)) (hl2.steps.widen λ x hx=>?_);have h3:=n hx;have h4:x∈insert a (insert (a^^^m) U):=by rw[hS1];exact h3
     simp at h4
     rcases h4 with rfl|rfl|h4
     · exact A2 (a8 _ _ (by simp))
     · exact A3 rfl
     · exact A2 (a8 _ _ (by simp[h4]))
   · intro e;exact h2.fresh hl2 (by rw[<-hk,<-ht'];exact f.2) (a8 _ _ (by rw[e];simpa using j))
  rcases ih k (by omega) t S1 f q1 with
   ⟨k0,d,x,y,S2,rfl,hb,hl2⟩|⟨k0,t0,c,d,y,S2,S3,rfl,rfl,h1,hb,hl2⟩ |
   ⟨k0,t0,c,c',d,S2,S3,S4,rfl,rfl,h1,hne,h2,hb,hl2⟩
  · by_cases hx:x=a^^^m
    · subst hx;exact A2 (A3 ⟨k0,t,a,d,y,S1,S2,rfl,rfl,hu,hb,hl2⟩)
    by_cases hy:y=a^^^m
    · subst hy;exact A2 (A3 ⟨k0,t,a,d,x,S1,S2,rfl,rfl,hu,hb.symm,hl2⟩)
    have hg:op d x y≠a^^^m:=λ e=>hb.fresh hl2 f.2 (a8 _ _ (by rw[e];simpa using j));refine A3 ⟨k0+1,d,x,y,kr a (a^^^m) S2,rfl,?_,?_⟩
    · rw[<-h0];exact ks hb hx hy hg
    · exact(cw (eu hb j hx hy)).live hl2
  · have u:=hb.live hl2;obtain⟨n1,n2⟩:=h6 h1 u rfl rfl;have z:=h1.min u f.2
    by_cases hy:y=a^^^m
    · subst hy;exact A2 (A2 ⟨k0,t0,a,c,d,S1,S2,S3,rfl,rfl,hu,n1,h1,hb.symm,hl2⟩)
    have v:=fx h1 j n1;have hg:op d (c^^^m) y≠a^^^m:=λ e=>hb.fresh hl2 z.2 (a8 _ _ (by rw[e];simpa using v));refine A2 (A3 ⟨k0+1,t0+1,c,d,y,kr a (a^^^m) S2,kr a (a^^^m) S3,rfl,rfl,?_,ks hb n2 hy hg,?_⟩)
    · rw[<-h0];exact kt h1 n1 n2
    · exact(cw (eu hb v n2 hy)).live hl2
  · have u:=hb.live hl2;have h7:=h2.live u;obtain⟨n1,n2⟩:=h6 h1 h7 rfl rfl;have z:=h1.min h7 f.2;have v:=fx h1 j n1;have q3:=h2.min u z.2
    have n3:c'≠a^^^m:=by
     rintro rfl;have n:=h2.sub.2;rw[q0] at n;obtain⟨q2,h5⟩:=h1.sub
     have h8:c∈insert a U:=by
      have:c∈insert (a^^^m) U:=by rw[hS1];exact q2
      simp at this⊢;exact A2 (this.resolve_left n1)
     apply hm (k0+1+1+1) (t0+2) (by omega) (by omega) (by omega);refine .un (a:=a) (a8 _ _ (by simp)) (.un (a:=c) (A2 (a8 _ _ (by simpa using h8))) (u.steps.widen λ x hx=>?_))
     have h3:x=a∨x=c^^^m∨x∈S1:=by
      have:=n hx;simp at this
      rcases this with h|h
      · exact A3 h
      · have:=h5 h;simp at this;exact A2 this
     rcases h3 with rfl|rfl|h3
     · exact A2 (A2 (a8 _ _ (by simp)))
     · exact A3 rfl
     · rw[<-hS1] at h3;simp at h3
       rcases h3 with rfl|h3
       · exact A2 (A3 rfl)
       · exact A2 (A2 (a8 _ _ (by simp[h3])))
    have n4:c'^^^m≠a^^^m:=λ e=>h2.fresh u z.2 (a8 _ _ (by rw[e];simpa using v));have h9:=fx h2 v n3;have hg:op d (c^^^m) (c'^^^m)≠a^^^m:=λ e=>hb.fresh hl2 q3.2 (a8 _ _ (by rw[e];simpa using h9))
    refine A2 (A2 ⟨k0+1,t0+1,c,c',d,kr a (a^^^m) S2,kr a (a^^^m) S3,kr a (a^^^m) S4,rfl,rfl,?_,hne,
     kt h2 n3 n4,ks hb n2 n4 hg,?_⟩)
    · rw[<-h0];exact kt h1 n1 n2
    · exact(cw (eu hb h9 n2 n4)).live hl2
lemma u7 (d:J)(a b n:ℕ):op d a b&&&n=op d (a&&&n) (b&&&n):=by
 apply A7;intro i
 cases d<;>simp[a9]<;>grind
lemma t8 {m n:ℕ}(hn:n&&&m=n)(a:ℕ):(a^^^m)&&&n=(a&&&n)^^^n:=by
 apply A7;intro i;have:=congrArg (λ x=>x.testBit i) hn;simp at this⊢
 grind
abbrev m0 (n x:ℕ):Prop:=x&&&n=0∨x&&&n=n
def Im (n:ℕ)(S:Finset ℕ):Set ℕ:=(λ x=>x&&&n) '' (S:Set ℕ)
lemma m3 {n x:ℕ}{S:I ℕ}(h:x∈S):x&&&n∈C n (Im n S):=A3 ⟨x,by simpa using h,rfl⟩
lemma lc {n x:ℕ}{S:Set ℕ}(h:m0 n x):x&&&n∈C n S:=by rcases h with h|h<;>simp[C,h]
lemma em {m n a:ℕ}(hn:n&&&m=n):m0 n (a^^^m) ↔ m0 n a:=by
 unfold m0;rw[t8 hn];constructor
 · rintro (h|h)
   · right;have:=congrArg (·^^^n) h;simpa using this
   · left;have:=congrArg (·^^^n) h;simpa using this
 · rintro (h|h)<;>simp[h]
lemma kn {n a b:ℕ}(d:J)(e:m0 n a) : op d a b&&&n=0∨op d a b&&&n=n∨op d a b&&&n=b&&&n:=by
 rw[u7]
 rcases e with h|h<;>rw[h]<;>cases d
 · left;simp[op]
 · right;right;simp[op]
 · right;right;apply A7;intro i;simp[op]
 · right;left;apply A7;intro i;simp[op]
lemma lv {n a b:ℕ}(d:J)(e:m0 n a)(hb:m0 n b):m0 n (op d a b):=by
 rcases kn (b:=b) d e with h|h|h
 · exact A3 h
 · exact A2 h
 · unfold m0 at hb⊢;rw[h];exact hb
lemma cr {n a b:ℕ}{S:I ℕ}(d:J)(h:m0 n a∨m0 n b)(f:a∈S)(hb:b∈S) : op d a b&&&n∈C n (Im n S):=by
 rcases h with h|h
 · rcases kn (b:=b) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact m3 hb
 · rw[g4]
   rcases kn (b:=a) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact m3 f
lemma k8 {n g:ℕ}{S S':I ℕ}{Q:Set ℕ}(h:S'⊆insert g S)(hg:g&&&n∈Q)(d:C n (Im n S)⊆Q):C n (Im n S')⊆Q:=by
 rintro x (⟨y,hy,rfl⟩|hx)
 · have:=h hy;simp at this
   rcases this with rfl|h'
   · exact hg
   · exact d (m3 h')
 · exact d (A2 hx)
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
  · refine⟨k+1,by omega,t+1,by omega,insert a (S1.erase (a^^^m)),?_,.un (by rwa[D7 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    · exact ha
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,by omega,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
 | @bi q u S d a b ha hb _ ih =>
  obtain⟨k,hk,t,ht,S1,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  · by_cases f:a=b
    · subst f;rw[bp] at hs;exact⟨k,by omega,t,ht,S1,λ x hx=>(hs hx).elim (λ e=>e ▸ ha) id,hl⟩
    refine⟨k+1,by omega,t,ht,insert a (insert b (S1.erase (op d a b))),?_,.bi f (tj _ _ _) (by rwa[D7 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    · exact ha
    · exact hb
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,ht,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
lemma SolB.sol {m T q u:ℕ}{S:Set ℕ}(h:SolB m T q u S):Sol Z0 m T q S:=by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb (tj _ _ _) ih
section proj
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.im {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:SolB n (T&&&n) q u (C n (Im n S'))) : SolB n (T&&&n) (q+1) (u+1) (C n (Im n S)):=by obtain⟨ha,d⟩:=h.sub;refine .un (m3 ha) (e.mono le_rfl le_rfl (k8 d ?_ (J6 _ _)));rw[t8 hn];exact A3 rfl
omit hn in
lemma Bi.im {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(f:SolB n (T&&&n) q u (C n (Im n S'))) : SolB n (T&&&n) (q+1) u (C n (Im n S)):=by obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (m3 ha) (m3 hb) (f.mono le_rfl le_rfl (k8 e ?_ (J6 _ _)));rw[u7];exact A3 rfl
lemma Un.kill {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(d:m0 n a)(e:SolB n (T&&&n) q u (C n (Im n S'))) : SolB n (T&&&n) q (u+1) (C n (Im n S)) :=
 e.mono le_rfl (Nat.le_succ u) (k8 h.sub.2 (lc ((em hn).2 d)) J2)
omit hn in
lemma Bi.kill {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:m0 n a∨m0 n b)(f:SolB n (T&&&n) q u (C n (Im n S'))):SolB n (T&&&n) q u (C n (Im n S)) :=
 f.mono le_rfl le_rfl (k8 h.sub.2.2 (cr d e h.sub.1 h.sub.2.1) J2)
lemma Min.const (j:T&&&n≠0)(u:T&&&n≠n){k t:ℕ}{S:I ℕ}(h:Min R m T k t S) : ∃ q,q+(S.filter (m0 n)).card≤ k∧SolB n (T&&&n) q t (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine⟨0,?_,.done (m3 (by simp))⟩;rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx;rintro (h|h);exacts [j h,u h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2
  have h1:(U.filter (m0 n)).card≤ ((insert (a^^^m) U).filter (m0 n)).card :=F9 (H3 _ (H5 _ _))
  by_cases hc:m0 n a
  · refine⟨q,?_,hu.kill hn hc hs⟩;rw[C2,E1 hc];have:=C0 a (U.filter (m0 n));omega
  · refine⟨q+1,?_,hu.im hn hs⟩;rw[C2,F1 hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (a8 _ _ (by simp[h]))
  have h1:(U.filter (m0 n)).card≤ ((insert (op d a b) U).filter (m0 n)).card :=F9 (H3 _ (H5 _ _))
  have ca:=C0 a (U.filter (m0 n));have cb:=C0 b (U.filter (m0 n))
  by_cases f:m0 n a
  · refine⟨q,?_,hu.kill (A3 f) hs⟩;rw[C2,E1 f,C2]
    by_cases e:m0 n b
    · rw[E1 e];rw[C2,E1 (lv d f e),A1 (by simp[hf])] at hq;have:=C0 a (insert b (U.filter (m0 n)));omega
    · rw[F1 e];omega
  · rw[C2,F1 f,C2]
    by_cases e:m0 n b
    · refine⟨q,?_,hu.kill (A2 e) hs⟩;rw[E1 e];omega
    · refine⟨q+1,?_,hu.im hs⟩;rw[F1 e];omega
end proj
section countProjection
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.stepIm {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) (u+1) (C n (Im n S)):=by obtain⟨ha,d⟩:=h.sub;refine .un (m3 ha) (e.widen (k8 d ?_ (J6 _ _)));rw[t8 hn];exact A3 rfl
omit hn in
lemma Bi.stepIm {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(f:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) u (C n (Im n S)):=by obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (m3 ha) (m3 hb) (f.widen (k8 e ?_ (J6 _ _)));rw[u7];exact A3 rfl
lemma Un.stepKill {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(d:m0 n a)(e:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 e.widen (k8 h.sub.2 (lc ((em hn).2 d)) J2)
omit hn in
lemma Bi.stepKill {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:m0 n a∨m0 n b)(f:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 f.widen (k8 h.sub.2.2 (cr d e h.sub.1 h.sub.2.1) J2)
lemma Min.projectCount (j:T&&&n≠0)(v:T&&&n≠n){k t:ℕ}{S:I ℕ}(h:Min R m T k t S) : ∃ q u,u≤ t∧q+(S.filter (m0 n)).card+t≤ k+u∧Steps n (T&&&n) q u (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine⟨0,0,le_rfl,?_,.done (m3 (by simp))⟩;rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx;rintro (h|h);exacts [j h,v h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (a8 _ _ (by simp[h]))
  have h1:(U.filter (m0 n)).card≤ ((insert (a^^^m) U).filter (m0 n)).card :=F9 (H3 _ (H5 _ _))
  by_cases hc:m0 n a
  · refine⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩;rw[C2,E1 ((em hn).2 hc),A1 (by simp[hf])] at hq;rw[C2,E1 hc];have:=C0 a (U.filter (m0 n));omega
  · refine⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩;rw[C2,F1 hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (a8 _ _ (by simp[h]))
  have h1:(U.filter (m0 n)).card≤ ((insert (op d a b) U).filter (m0 n)).card :=F9 (H3 _ (H5 _ _))
  have ca:=C0 a (U.filter (m0 n));have cb:=C0 b (U.filter (m0 n))
  by_cases f:m0 n a
  · refine⟨q,u,hu',?_,hu.stepKill (A3 f) hs⟩;rw[C2,E1 f,C2]
    by_cases e:m0 n b
    · rw[E1 e];rw[C2,E1 (lv d f e),A1 (by simp[hf])] at hq;have:=C0 a (insert b (U.filter (m0 n)));omega
    · rw[F1 e];omega
  · rw[C2,F1 f,C2]
    by_cases e:m0 n b
    · refine⟨q,u,hu',?_,hu.stepKill (A2 e) hs⟩;rw[E1 e];omega
    · refine⟨q+1,u,hu',?_,hu.stepIm hs⟩;rw[F1 e];omega
end countProjection
lemma Min.proper {m T k t:ℕ}(e:T&&&m=T)(j:T≠0)(v:T≠m){S:I ℕ}(f:∀ x∈S,x&&&m=x)(h:Min R m T k t S):0∉S∧m∉S:=by
 obtain⟨q,u,hu,hq,hs⟩:=h.projectCount (n:=m) (by simp) (by rwa[e]) (by rwa[e])
 have hi:Im m S=(S:Set ℕ):=by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩;have:=f y hy;simp only;rw[this];exact hy
  · intro hx;exact⟨x,hx,f x hx⟩
 rw[hi,e] at hs
 have d:∀ x∈S,¬ m0 m x:=by intro x hx hc;have:0< (S.filter (m0 m)).card:=Finset.card_pos.2 ⟨x,by simp[hx,hc]⟩;exact h.2 q u hu (by omega) (by omega) hs
 exact⟨λ h0=>d 0 h0 (A3 (by simp)),λ h1=>d m h1 (A2 (by simp))⟩
def b4 (N:ℕ)(d:Bool)(w i:ℕ):Bool := bif d then xor (w.testBit i) (w.testBit (N+i)) else w.testBit i&&!w.testBit (N+i)
def pos' (t:ℕ):Bool:=decide (0< t)
section cov
variable {N m T i:ℕ} (m1:m.testBit i=true) (m2:m.testBit (N+i)=true)
 (t1:T.testBit i=true) (t2:T.testBit (N+i)=false)
include t1 t2 m1 m2
lemma Live.cov {k t:ℕ}{S:I ℕ}(h:Live R m T k t S):∃ w∈S,b4 N (pos' t) w i=true:=by
 induction h with
 | stop=>exact⟨T,by simp,by simp[b4,pos',t1,t2]⟩
 | @un k t a U _ ih =>
  obtain⟨w,hw,hs⟩:=ih
  have e:b4 N true w i=true:=by revert hs;cases pos' t<;>simp[b4]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
  simp at hw
  rcases hw with rfl|hw
  · refine⟨a,by simp,?_⟩;revert e;simp[b4,pos',m1,m2]
  · exact⟨w,by simp[hw],by simpa[pos'] using e⟩
 | @bi k t d a b U _ _ _ ih =>
  obtain⟨w,hw,hs⟩:=ih;simp at hw
  rcases hw with rfl|hw
  · by_cases ha:b4 N (pos' t) a i=true
    · exact⟨a,by simp,ha⟩
    · refine⟨b,by simp,?_⟩;revert hs ha;unfold b4;simp only[a9]
      cases pos' t<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
  · exact⟨w,by simp[hw],hs⟩
end cov
def Uq (N:ℕ)(e:Bool)(S:Finset ℕ)(a i:ℕ):Prop := b4 N e a i=true∧∀ c∈S,c≠a->b4 N e c i=false
lemma t9 {N w i:ℕ}(e:J)(h:b4 N e w i=true):b4 N true w i=true:=by revert h;cases e<;>simp[b4]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
section rect
variable {N m T:ℕ}
def Lg (N m T i:ℕ):Prop:=m.testBit i=true∧m.testBit (N+i)=true∧T.testBit i=true∧T.testBit (N+i)=false
lemma lf {a b k t c i:ℕ}{d e:J}{U:I ℕ}(u:e=true∨e=pos' t)(v:Live R m T k t (insert (op d a b) U))(n:a∉U)(hb:b∉U)(j:Lg N m T i)(z:c∈insert a (insert b U))(h:Uq N e (insert a (insert b U)) c i) : Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=v.cov j.1 j.2.1 j.2.2.1 j.2.2.2
 have hs:b4 N e w i=true:=by
  rcases u with rfl|rfl
  · exact t9 _ hs
  · exact hs
 by_cases f:c=a∨c=b
 · rw[E1 f]
   have hU:∀ x∈U,b4 N e x i=false:=by
    intro x hx;refine h.2 x (by simp[hx]) ?_;rintro rfl
    rcases f with rfl|rfl;exacts [n hx,hb hx]
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,λ x hx hne=>?_⟩;simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw] at hs;simp at hs
 · rw[F1 f];push Not at f;refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · have h1:=h.2 a (by simp) (C4 f.1);have h2:=h.2 b (by simp) (C4 f.2);revert h1 h2;unfold b4;simp only[a9]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma r5 {a c i:ℕ}{U:I ℕ}(f:Lg N m T i)(j:a∉U)(k:c∈insert a U)(h:Uq N true (insert a U) c i) : Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 have hn:b4 N true (a^^^m) i=b4 N true a i:=by simp[b4,f.1,f.2.1]
 by_cases d:c=a
 · rw[E1 d];subst d;refine⟨by rw[hn];exact h.1,λ x hx hne=>?_⟩;simp at hx;exact h.2 x (by simp[hx.resolve_left hne]) (λ e=>j (e ▸ hx.resolve_left hne))
 · rw[F1 d];refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (C4 d)
   · exact h.2 x (by simp[hx]) hne
lemma d4 {x y g c:ℕ}{U:I ℕ}(d:c∈insert x (insert y U)) : (if c=x∨c=y then g else c)∈insert g U:=by
 split_ifs with h
 · simp
 · simp only[A4] at d⊢;grind
lemma ae {x y g a b:ℕ}{U:I ℕ}(hg:g∉U)(e:a∈insert x (insert y U))(hb:b∈insert x (insert y U))(d:a≠b)(h:¬ ((a=x∨a=y)∧(b=x∨b=y))) : (if a=x∨a=y then g else a)≠(if b=x∨b=y then g else b):=by
 simp only[A4] at e hb
 split_ifs with p q q
 · exact absurd ⟨p,q⟩ h
 · rintro rfl;grind
 · rintro rfl;grind
 · exact d
lemma x5 {a b k t:ℕ}{d:J}{U:I ℕ}(f:a≠b)(j:Al R d a b)(u:Live R m T k t (insert (op d a b) U))(v:a0 m T (k+1) t (C m ((insert a (insert b U):I ℕ):Set ℕ)))(n:(insert a (insert b U)).card+t=k+2) : a∉U∧b∉U∧op d a b∉U∧(insert (op d a b) U).card+t=k+1∧Min R m T k t (insert (op d a b) U):=by
 have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨f,U,rfl,rfl,j⟩;have hf:op d a b∉U:=λ h=>hu.fresh u v (a8 _ _ (by simp[h]));have e:=hu.min u v;have hs:=e.size.1;rw[A1 hf] at hs⊢
 have h1:=C0 a (insert b U);have h2:=C0 b U;have ha:a∉insert b U:=λ h=>by rw[B4 h] at n;omega
 have hb:b∉U:=λ h=>by rw[B4 h] at n h1;omega
 exact⟨λ h=>ha (by simp[h]),hb,hf,by omega,e⟩
lemma dh {a k t:ℕ}{U:I ℕ}(e:Live R m T k t (insert (a^^^m) U))(f:a0 m T (k+1) (t+1) (C m ((insert a U:I ℕ):Set ℕ)))(j:(insert a U).card+(t+1)=k+2) : a∉U∧a^^^m∉U∧(insert (a^^^m) U).card+t=k+1∧Min R m T k t (insert (a^^^m) U):=by
 have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh e f (a8 _ _ (by simp[h]));have d:=hu.min e f;have hs:=d.size.1;rw[A1 hf] at hs⊢
 have h1:=C0 a U;have ha:a∉U:=λ h=>by rw[B4 h] at j;omega
 exact⟨ha,hf,by omega,d⟩
lemma yf {k:ℕ}{S:I ℕ}(f:Live R m T k 0 S)(hm:a0 m T k 0 (C m (S:Set ℕ)))(n:S.card=k+1){v z j1 j2:ℕ}(h1:Lg N m T v)(h2:Lg N m T z)(h3:Lg N m T j1)(h4:Lg N m T j2) : ∀ {a b:ℕ},a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit v=w.testBit z)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> Uq N false S a v->Uq N false S b z->Uq N false S a j1->Uq N false S b j2->False:=by
 generalize ht:0=t at f
 induction f with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | un=>omega
 | @bi k t d x y U hxy hal f ih =>
  subst ht;intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',j⟩:=x5 hxy hal f hm (by simpa using n)
  have tr:∀ {c i},Lg N m T i->c∈insert x (insert y U)->Uq N false (insert x (insert y U)) c i ->
    Uq N false (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi n h=>lf (A2 (by simp[pos'])) f hx hy hi n h
  by_cases e:(a=x∨a=y)∧(b=x∨b=y)
  · have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4;rw[E1 e.1] at v1 v3;rw[E1 e.2] at v2 v4
    have u:op d x y=op d a b:=by
     rcases e with ⟨rfl|rfl,rfl|rfl⟩
     · exact absurd rfl hab
     · rfl
     · exact g4 _ _ _
     · exact absurd rfl hab
    rw[u] at v1 v2 v3 v4;have e1:=r1 b hb;have e2:=r2 b hb;have n1:=u1.2 b hb (C4 hab);have n3:=u3.2 b hb (C4 hab);have s1:=v1.1;have s3:=v3.1;have s2:=u2.1;have s4:=u4.1;revert e1 e2 n1 n3 s1 s3 s2 s4;unfold b4;simp only[a9]
    cases d<;>simp<;>grind
  · refine ih j.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    · exact d4 ha
    · exact d4 hb
    · exact ae hg ha hb hab e
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[a9,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[a9,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
lemma aw {k t:ℕ}{S:I ℕ}(f:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1){i j:ℕ}(u:Lg N m T i)(v:Lg N m T j) : ∀ {a:ℕ},a∈S->Uq N true S a i->Uq N true S a j->a.testBit i=a.testBit j:=by
 induction f with
 | stop=>intro a ha _ _;simp at ha;subst ha;rw[u.2.2.1,v.2.2.1]
 | @un k t x U f ih =>
  intro a ha u1 u2;obtain⟨hx,hg,hc',e⟩:=dh f hm (by omega)
  have:=ih e.2 hc' (a:=if a=x then x^^^m else a) (by split_ifs with h<;>simp at ha⊢;grind)
   (r5 u hx ha u1) (r5 v hx ha u2)
  split_ifs at this with h
  · subst h;simpa[u.1,v.1] using this
  · exact this
 | @bi k t d x y U hxy hal f ih =>
  intro a ha u1 u2;obtain⟨hx,hy,hg,hc',e⟩:=x5 hxy hal f hm (by omega);have v1:=lf (A3 rfl) f hx hy u ha u1;have v2:=lf (A3 rfl) f hx hy v ha u2;have:=ih e.2 hc' (d4 ha) v1 v2
  split_ifs at this v1 v2 with h
  · obtain⟨b,hb,n,z⟩:∃ b∈insert x (insert y U),b≠a∧op d x y=op d a b:=by
     rcases h with rfl|rfl
     · exact⟨y,by simp,C4 hxy,rfl⟩
     · exact⟨x,by simp,hxy,g4 _ _ _⟩
    rw[z] at this v1 v2;have n1:=u1.2 b hb n;have n2:=u2.2 b hb n;have s1:=v1.1;have s2:=v2.1;have p1:=u1.1;have p2:=u2.1;revert this n1 n2 s1 s2 p1 p2;unfold b4;simp only[a9]
    cases d<;>simp<;>grind
  · exact this
lemma sw {k t:ℕ}{S:I ℕ}(u:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1){i1 i2 j1 j2:ℕ}(v:Lg N m T i1)(h2:Lg N m T i2)(z:Lg N m T j1)(h4:Lg N m T j2) : ∀ {a b:ℕ},a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> Uq N true S a i1->Uq N true S b i2->Uq N true S a j1->Uq N true S b j2->False:=by
 induction u with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t x U u ih =>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hg,hc',j⟩:=dh u hm (by omega);refine ih j.2 hc' ?_ ?_ ?_ ?_ ?_ (r5 v hx ha u1) (r5 h2 hx hb u2) (r5 z hx ha u3) (r5 h4 hx hb u4)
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
  intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',j⟩:=x5 hxy hal u hm (by omega)
  have tr:∀ {c i},Lg N m T i->c∈insert x (insert y U)->Uq N true (insert x (insert y U)) c i ->
    Uq N true (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi hc h=>lf (A3 rfl) u hx hy hi hc h
  by_cases f:(a=x∨a=y)∧(b=x∨b=y)
  · have v1:=tr v ha u1;have v2:=tr h2 hb u2;have v3:=tr z ha u3;have v4:=tr h4 hb u4;rw[E1 f.1] at v1 v3;rw[E1 f.2] at v2 v4;have n:=aw u j.2 hc' v z (by simp) v1 v3
    have h6:op d x y=op d a b:=by
     rcases f with ⟨rfl|rfl,rfl|rfl⟩
     · exact absurd rfl hab
     · rfl
     · exact g4 _ _ _
     · exact absurd rfl hab
    rw[h6] at v1 v2 v3 v4 n;have e1:=r1 a ha;have e2:=r2 a ha;have h0:=r1 b hb;have h5:=r2 b hb;have n1:=u1.2 b hb (C4 hab);have n3:=u3.2 b hb (C4 hab);have n2:=u2.2 a ha hab;have n4:=u4.2 a ha hab;have s1:=v1.1;have s3:=v3.1;have s2:=v2.1;have s4:=v4.1;have p1:=u1.1;have p2:=u2.1;have p3:=u3.1;have p4:=u4.1;revert e1 e2 h0 h5 n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 n;unfold b4;simp only[a9]
    cases d<;>simp<;>grind
  · refine ih j.2 hc' ?_ ?_ ?_ ?_ ?_ (tr v ha u1) (tr h2 hb u2) (tr z ha u3) (tr h4 hb u4)
    · exact d4 ha
    · exact d4 hb
    · exact ae hg ha hb hab f
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[a9,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[a9,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
end rect
section gg
variable {N m T:ℕ}
def Ht (N m T:ℕ)(e:Bool)(S:Finset ℕ)(a b:ℕ):Prop:=∃ i1 i2 j1 j2,Lg N m T i1∧Lg N m T i2∧Lg N m T j1∧Lg N m T j2 ∧ (∀ w∈S,w.testBit i1=w.testBit i2)∧(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧ Uq N e S a i1∧Uq N e S b i2∧Uq N e S a j1∧Uq N e S b j2∧a.testBit i1=a.testBit j1∧b.testBit i2=b.testBit j2
lemma Ht.symm {e:J}{S:I ℕ}{a b:ℕ}(h:Ht N m T e S a b):Ht N m T e S b a:=by obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;exact⟨i2,i1,j2,j1,l2,l1,l4,l3,λ w hw=>(r1 w hw).symm,λ w hw=>(r2 w hw).symm,u2,u1,u4,u3,p2,p1⟩
lemma e4 {a b k t c i:ℕ}{d e:J}{U:I ℕ}(z:e=true∨e=pos' t)(hl:Live R m T k t (insert (op d a b) U))(j:Lg N m T i)(hc:c∈insert a (insert b U))(n:c=a->a∉U)(u:c=b->b∉U)(h:Uq N e (insert a (insert b U)) c i) : Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=hl.cov j.1 j.2.1 j.2.2.1 j.2.2.2
 have hs:b4 N e w i=true:=by
  rcases z with rfl|rfl
  · exact t9 _ hs
  · exact hs
 by_cases f:c=a∨c=b
 · rw[E1 f]
   have v:c∉U:=by rcases f with rfl|rfl;exacts [n rfl,u rfl]
   have hU:∀ x∈U,b4 N e x i=false:=by intro x hx;refine h.2 x (by simp[hx]) ?_;rintro rfl;exact v hx
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,λ x hx hne=>?_⟩;simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw] at hs;simp at hs
 · rw[F1 f];push Not at f;refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · have n:=h.2 a (by simp) (C4 f.1);have u:=h.2 b (by simp) (C4 f.2);revert n u;unfold b4;simp only[a9]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma fq {a b i:ℕ}{d e:J}(f:b4 N e a i=true)(hb:b4 N e b i=false)(h:b4 N e (op d a b) i=true) : (op d a b).testBit i=a.testBit i:=by
 revert f hb h;unfold b4;simp only[a9]
 cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
  cases b.testBit (N+i)<;>simp
lemma j7 {a b c i:ℕ}{d e:J}{U:I ℕ}(j:a≠b)(h:Uq N e (insert a (insert b U)) c i)(k:Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i) : (if c=a∨c=b then op d a b else c).testBit i=c.testBit i:=by
 by_cases f:c=a∨c=b
 · rw[E1 f] at k⊢
   rcases f with rfl|rfl
   · exact fq h.1 (h.2 b (by simp) (C4 j)) k.1
   · rw[g4] at k⊢
     exact fq h.1 (h.2 a (by simp) j) k.1
 · rw[F1 f]
lemma ck {a b k t j n:ℕ}{d e:J}{U:I ℕ}(f:a≠b)(he:e=true∨e=pos' t)(hl:Live R m T k t (insert (op d a b) U))(z:j∈insert a (insert b U))(h0:n∈insert a (insert b U))(h1:j=a->a∉U)(u:j=b->b∉U)(h2:n=a->a∉U)(v:n=b->b∉U)(h:Ht N m T e (insert a (insert b U)) j n) : Ht N m T e (insert (op d a b) U) (if j=a∨j=b then op d a b else j) (if n=a∨n=b then op d a b else n):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=e4 he hl l1 z h1 u u1;have v2:=e4 he hl l2 h0 h2 v u2;have v3:=e4 he hl l3 z h1 u u3;have v4:=e4 he hl l4 h0 h2 v u4;refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,v1,v2,v3,v4,?_,?_⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[a9,r1 a (by simp),r1 b (by simp)]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[a9,r2 a (by simp),r2 b (by simp)]
   · exact r2 w (by simp[hw])
 · rw[j7 f u1 v1,j7 f u3 v3,p1]
 · rw[j7 f u2 v2,j7 f u4 v4,p2]
lemma gw {a b k t:ℕ}{d e:J}{U:I ℕ}(f:a≠b)(n:e=true∨e=pos' t)(u:Live R m T k t (insert (op d a b) U))(j:a∉U)(hb:b∉U)(h:Ht N m T e (insert a (insert b U)) a b):False:=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=(e4 n u l1 (by simp) (λ_=>j) (λ_=>hb) u1).1;have v2:=(e4 n u l2 (by simp) (λ_=>j) (λ_=>hb) u2).1;have v3:=(e4 n u l3 (by simp) (λ_=>j) (λ_=>hb) u3).1;have v4:=(e4 n u l4 (by simp) (λ_=>j) (λ_=>hb) u4).1;simp only[true_or,or_true,if_true] at v1 v2 v3 v4;have e1:=r1 a (by simp);have e2:=r2 a (by simp);have v:=r1 b (by simp);have z:=r2 b (by simp);have n1:=u1.2 b (by simp) (C4 f);have n3:=u3.2 b (by simp) (C4 f);have n2:=u2.2 a (by simp) f;have n4:=u4.2 a (by simp) f;have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;revert e1 e2 v z n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2;unfold b4;simp only[a9]
 cases e<;>cases d<;>simp<;>grind
lemma j9 {a c i:ℕ}{U:I ℕ}(e:Lg N m T i)(f:c=a->a∉U)(j:c∈insert a U)(h:Uq N true (insert a U) c i) : Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 by_cases d:c=a
 · exact r5 e (f d) j h
 · rw[F1 d];have hn:b4 N true (a^^^m) i=b4 N true a i:=by simp[b4,e.1,e.2.1]
   refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (C4 d)
   · exact h.2 x (by simp[hx]) hne
lemma rq {a d e:ℕ}{U:I ℕ}(f:d∈insert a U)(k:e∈insert a U)(n:d=a->a∉U)(u:e=a->a∉U)(h:Ht N m T true (insert a U) d e) : Ht N m T true (insert (a^^^m) U) (if d=a then a^^^m else d) (if e=a then a^^^m else e):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have pp:∀ {c i j:ℕ},m.testBit i=true->m.testBit j=true->c.testBit i=c.testBit j ->
   (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:=by
  intro c i j m1 m2 p
  split_ifs with h
  · subst h;simp[m1,m2,p]
  · exact p
 refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,j9 l1 n f u1,j9 l2 u k u2,j9 l3 n f u3,j9 l4 u k u4,
  pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r1 a (by simp),l1.1,l2.1]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r2 a (by simp),l3.2.1,l4.2.1]
   · exact r2 w (by simp[hw])
lemma gg {e:J}{k t:ℕ}{S:I ℕ}(v:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(he:e=true∨t=0) : ∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k+1∧(∀ a∈S,f a≤ x)∧∀ a∈S,∀ b∈S,a≠b->Ht N m T e S a b->f a≠f b:=by
 induction v with
 | stop =>refine⟨0,λ_=>0,by simp,by simp,?_⟩;intro a ha b hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U v ih =>
  have h6:e=true:=he.resolve_right (by omega);subst h6;have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh v hm (a8 _ _ (by simp[h]));have h0:=hu.min v hm;obtain⟨x,f,hx,n,hc⟩:=ih h0.2 (A3 rfl);rw[A1 hf] at hx
  have sm:∀ {i1 i2:ℕ},m.testBit i1=true->m.testBit i2=true->(∀ w∈insert a U,w.testBit i1=w.testBit i2) ->
    ∀ w∈insert (a^^^m) U,w.testBit i1=w.testBit i2:=by
   intro i1 i2 m1 m2 r w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r a (by simp),m1,m2]
   · exact r w (by simp[hw])
  by_cases ha:a∈U
  · have eS:insert a U=U:=B4 ha;refine⟨x+1,λ c=>if c=a then x+1 else f c,by rw[eS];omega,?_,?_⟩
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
           · have hn:b4 N true (a^^^m) i=b4 N true a i:=by simp[b4,hi.1,hi.2.1]
             rw[hn];exact h.2 a (by simp) (C4 u)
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
      exact⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,r5 l1 ha h1 u1,r5 l2 ha h2 u2,r5 l3 ha h1 u3,r5 l4 ha h2 u4,
       pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 | @bi k t d a b U hab hal v ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have h7:op d a b∉insert a (insert b U):=λ h=>hu.fresh v hm (a8 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h7 (by simp[h]);have h0:=hu.min v hm
  have z:e=true∨e=pos' t:=by
   rcases he with h|h
   · exact A3 h
   · subst h;cases e<;>simp[pos']
  obtain⟨x,f,hx,n,hc⟩:=ih h0.2 he;rw[A1 hf] at hx;have mem:∀ {c:ℕ},c∈insert a (insert b U)->(if c=a∨c=b then op d a b else c)∈insert (op d a b) U:=λ h=>d4 h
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
            · have q4:c2≠b:=λ e=>h12 (q3.trans e.symm);simp only[q1,q2,q3,q4,if_true,if_false];rw[if_neg (C4 hab)];omega
            · by_cases q4:c2=b
              · simp only[q1,q2,q3,q4,if_true,if_false];rw[if_neg (C4 hab)];omega
              · simp only[q1,q2,q3,q4,if_false];have:=ck hab z v k1 k2 (λ e=>absurd e q1) (λ e=>absurd e q3) (λ e=>absurd e q2) (λ e=>absurd e q4) hh;simp only[q1,q2,q3,q4,or_self,if_false] at this;exact hc c1 (by simp[h1]) c2 (by simp[h2]) h12 this
    · have eS:insert a (insert b U)=insert b U:=B4 (by simp[ha]);refine⟨x+1,λ c=>if c=a then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[eS,A1 hb];omega
      · intro c hcS;have:=n _ (mem hcS);dsimp only;by_cases u:c=a
        · simp[u]
        · simp only[u,if_false,G8] at this⊢;omega
      · intro c1 h1 c2 h2 h12 hh;have f1:=n _ (mem h1);have f2:=n _ (mem h2)
        by_cases q1:c1=a
        · have q2:c2≠a:=λ e=>h12 (q1.trans e.symm);simp only[q1,q2,if_true,if_false,G8] at f2⊢;omega
        · by_cases q2:c2=a
          · simp only[q1,q2,if_true,if_false,G8] at f1⊢;omega
          · have:=ck hab z v h1 h2 (λ e=>absurd e q1) (λ_=>hb) (λ e=>absurd e q2) (λ_=>hb) hh;simp only[q1,q2,if_false,G8] at this f1 f2⊢
            refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ this;have h4:c1=b∨c1∈U:=by simp at h1;grind
            have h5:c2=b∨c2∈U:=by simp at h2;grind
            split_ifs with p q q
            · exact absurd (p.trans q.symm) h12
            · intro e;exact hf (e ▸ h5.resolve_left q)
            · intro e;exact hf (e ▸ h4.resolve_left p)
            · exact h12
  · by_cases hb:b∈U
    · have eS:insert a (insert b U)=insert a U:=by rw[B4 hb]
      refine⟨x+1,λ c=>if c=b then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[eS,A1 ha];omega
      · intro c hcS;have:=n _ (mem hcS);dsimp only;by_cases u:c=b
        · simp[u]
        · simp only[u,if_false,D8] at this⊢;omega
      · intro c1 h1 c2 h2 h12 hh;have f1:=n _ (mem h1);have f2:=n _ (mem h2)
        by_cases q1:c1=b
        · have q2:c2≠b:=λ e=>h12 (q1.trans e.symm);simp only[q1,q2,if_true,if_false,D8] at f2⊢;omega
        · by_cases q2:c2=b
          · simp only[q1,q2,if_true,if_false,D8] at f1⊢;omega
          · have:=ck hab z v h1 h2 (λ_=>ha) (λ e=>absurd e q1) (λ_=>ha) (λ e=>absurd e q2) hh;simp only[q1,q2,if_false,D8] at this f1 f2⊢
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
          exact gw hab z v ha hb this
        · exact hc _ (mem h1) _ (mem h2) (ae hf h1 h2 h12 h3)
           (ck hab z v h1 h2 (λ_=>ha) (λ_=>hb) (λ_=>ha) (λ_=>hb) hh)
end gg
section v3
variable {N m T:ℕ}
def di (N m T:ℕ)(S:Finset ℕ)(a:ℕ):Prop := ∃ i j,Lg N m T i∧Lg N m T j∧Uq N true S a i∧Uq N true S a j ∧ a.testBit i=true∧a.testBit j=false
lemma ej {k:ℕ}{S:I ℕ}(e:Live R m T k 0 S){i a:ℕ}(d:Lg N m T i)(j:a∈S)(f:Uq N true S a i):a.testBit i=true:=by
 obtain⟨w,hw,hs⟩:=e.cov d.1 d.2.1 d.2.2.1 d.2.2.2
 have h:w=a:=by by_contra hne;have:=f.2 w hw hne;rw[t9 _ hs] at this;simp at this
 subst w;simp[b4,pos'] at hs;exact hs.1
lemma jg {a b k t c:ℕ}{d:J}{U:I ℕ}(e:a≠b)(v:Live R m T k t (insert (op d a b) U))(u:c∈insert a (insert b U))(f:c=a->a∉U)(n:c=b->b∉U)(h:di N m T (insert a (insert b U)) c) : di N m T (insert (op d a b) U) (if c=a∨c=b then op d a b else c):=by obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h;have vi:=e4 (A3 rfl) v li u f n ui;have vj:=e4 (A3 rfl) v lj u f n uj;exact⟨i,j,li,lj,vi,vj,by rw[j7 e ui vi,pi],by rw[j7 e uj vj,pj]⟩
def n9 (N m T:ℕ)(S:Finset ℕ)(a b:ℕ)(va vb:Bool):Prop := (∃ i1 i2,Lg N m T i1∧Lg N m T i2∧(∀ w∈S,w.testBit i1=w.testBit i2) ∧ Uq N true S a i1∧Uq N true S b i2∧a.testBit i1=va∧b.testBit i2=vb) ∨ (∃ j1 j2,Lg N m T j1∧Lg N m T j2∧(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧ Uq N true S a j1∧Uq N true S b j2∧a.testBit (N+j1)=va∧b.testBit (N+j2)=vb)
lemma n9.symm {S:I ℕ}{a b:ℕ}{va vb:J}(h:n9 N m T S a b va vb) : n9 N m T S b a vb va:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · exact A3 ⟨i2,i1,l2,l1,λ w hw=>(r w hw).symm,u2,u1,p2,p1⟩
 · exact A2 ⟨j2,j1,l2,l1,λ w hw=>(r w hw).symm,u2,u1,p2,p1⟩
def je (N m T:ℕ)(S:Finset ℕ)(a b:ℕ):Prop := n9 N m T S a b true false∨n9 N m T S a b false true ∨ (n9 N m T S a b true true∧n9 N m T S a b false false)
lemma je.symm {S:I ℕ}{a b:ℕ}(h:je N m T S a b):je N m T S b a:=by
 rcases h with h|h|⟨h1,h2⟩
 · exact A2 (A3 h.symm)
 · exact A3 h.symm
 · exact A2 (A2 ⟨h1.symm,h2.symm⟩)
lemma ee {a b c j:ℕ}{d:J}{U:I ℕ}(e:a≠b)(h:Uq N true (insert a (insert b U)) c j)(f:Uq N true (insert (op d a b) U) (if c=a∨c=b then op d a b else c) j) : (if c=a∨c=b then op d a b else c).testBit (N+j)=c.testBit (N+j):=by
 have h1:=j7 e h f;have s1:=h.1;have s2:=f.1;revert h1 s1 s2;unfold b4;simp only[B3];generalize (if c=a∨c=b then op d a b else c)=c'
 cases c.testBit j<;>cases c.testBit (N+j)<;>cases c'.testBit j<;>cases c'.testBit (N+j)<;>simp
lemma vc {a b k t f j:ℕ}{d va vb:J}{U:I ℕ}(e:a≠b)(hl:Live R m T k t (insert (op d a b) U))(v:f∈insert a (insert b U))(z:j∈insert a (insert b U))(h1:f=a->a∉U)(n:f=b->b∉U)(h2:j=a->a∉U)(u:j=b->b∉U)(h:n9 N m T (insert a (insert b U)) f j va vb) : n9 N m T (insert (op d a b) U) (if f=a∨f=b then op d a b else f) (if j=a∨j=b then op d a b else j) va vb:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · have v1:=e4 (A3 rfl) hl l1 v h1 n u1;have v2:=e4 (A3 rfl) hl l2 z h2 u u2;refine A3 ⟨i1,i2,l1,l2,?_,v1,v2,by rw[j7 e u1 v1,p1],by rw[j7 e u2 v2,p2]⟩;intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[a9,r a (by simp),r b (by simp)]
   · exact r w (by simp[hw])
 · have v1:=e4 (A3 rfl) hl l1 v h1 n u1;have v2:=e4 (A3 rfl) hl l2 z h2 u u2;refine A2 ⟨j1,j2,l1,l2,?_,v1,v2,by rw[ee e u1 v1,p1],by rw[ee e u2 v2,p2]⟩;intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[a9,r a (by simp),r b (by simp)]
   · exact r w (by simp[hw])
lemma j8 {a b k t:ℕ}{d va vb:J}{U:I ℕ}(e:a≠b)(j:Live R m T k t (insert (op d a b) U))(f:a∉U)(hb:b∉U)(h:n9 N m T (insert a (insert b U)) a b va vb) : d=!vb∧d=!va:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · have v1:=(e4 (A3 rfl) j l1 (by simp) (λ_=>f) (λ_=>hb) u1).1;have v2:=(e4 (A3 rfl) j l2 (by simp) (λ_=>f) (λ_=>hb) u2).1;simp only[true_or,or_true,if_true] at v1 v2;have e1:=r a (by simp);have e2:=r b (by simp);have n1:=u1.2 b (by simp) (C4 e);have n2:=u2.2 a (by simp) e;have s1:=u1.1;have s2:=u2.1;revert e1 e2 n1 n2 s1 s2 v1 v2 p1 p2;unfold b4;simp only[a9,B3]
   cases d<;>cases va<;>cases vb<;>simp<;>grind
 · have v1:=(e4 (A3 rfl) j l1 (by simp) (λ_=>f) (λ_=>hb) u1).1;have v2:=(e4 (A3 rfl) j l2 (by simp) (λ_=>f) (λ_=>hb) u2).1;simp only[true_or,or_true,if_true] at v1 v2;have e1:=r a (by simp);have e2:=r b (by simp);have n1:=u1.2 b (by simp) (C4 e);have n2:=u2.2 a (by simp) e;have s1:=u1.1;have s2:=u2.1;revert e1 e2 n1 n2 s1 s2 v1 v2 p1 p2;unfold b4;simp only[a9,B3]
   cases d<;>cases va<;>cases vb<;>simp<;>grind
lemma cd {a b k t:ℕ}{d:J}{U:I ℕ}(e:a≠b)(j:Live R m T k t (insert (op d a b) U))(f:a∉U)(hb:b∉U)(h:je N m T (insert a (insert b U)) a b):False:=by
 rcases h with h|h|⟨h1,h2⟩
 · have:=j8 e j f hb h;simp at this
 · have:=j8 e j f hb h;simp at this
 · have q1:=j8 e j f hb h1;have q2:=j8 e j f hb h2;simp_all
lemma r3 {u a c:ℕ}{U:I ℕ}(n:Live R m T u 0 (insert (a^^^m) U))(h:c∈insert a U)(hb:di N m T (insert a U) c):c=a∧a∈U:=by
 obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=hb
 by_cases f:c=a
 · subst c;refine⟨rfl,?_⟩;by_contra haU;have vi:=r5 li haU h ui;rw[if_pos rfl] at vi;have d:=ej n li (by simp) vi;rw[B6,pi,li.1] at d;simp at d
 · exfalso;have vj:=j9 lj (λ e=>absurd e f) h uj;rw[if_neg f] at vj;have k:c∈U:=by simp at h;exact h.resolve_left f
   have d:=ej n lj (by simp[k]) vj;rw[pj] at d;simp at d
lemma bu {a d e:ℕ}{U:I ℕ}(f:m.testBit d=true)(h:m.testBit e=true)(r:∀ w∈insert a U,w.testBit d=w.testBit e):∀ w∈insert (a^^^m) U,w.testBit d=w.testBit e:=by
 intro w hw;simp at hw
 rcases hw with rfl|hw
 · simp[r a (by simp),f,h]
 · exact r w (by simp[hw])
lemma ai {a c:ℕ}{U:I ℕ}(h:c∈insert a U):(if c=a then a^^^m else c)∈insert (a^^^m) U:=by split_ifs with e<;>simp at h⊢;grind
lemma vz {a f h:ℕ}{U:I ℕ}(n:a^^^m∉U)(j:f∈insert a U)(k:h∈insert a U)(d:f≠h) : (if f=a then a^^^m else f)≠(if h=a then a^^^m else h):=by
 simp only[A4] at j k
 split_ifs with p q q
 · exact absurd (p.trans q.symm) d
 · intro e;exact n (e ▸ k.resolve_left q)
 · intro e;exact n (e ▸ j.resolve_left p)
 · exact d
lemma ah {a c i:ℕ}(d:m.testBit i=true):(if c=a then a^^^m else c).testBit i=(c.testBit i ^^ decide (c=a)):=by split_ifs with h<;>simp[h,B6,d]
lemma et {a c:ℕ}{U:I ℕ}(f:c∈insert a U)(e:c=a->a∉U)(h:di N m T (insert a U) c) : di N m T (insert (a^^^m) U) (if c=a then a^^^m else c):=by
 obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h;have vi:=j9 li e f ui;have vj:=j9 lj e f uj;have bi:=ah (c:=c) (a:=a) li.1;have bj:=ah (c:=c) (a:=a) lj.1;rw[pi] at bi;rw[pj] at bj;generalize (if c=a then a^^^m else c)=c' at vi vj bi bj
 by_cases d:c=a<;>simp[d] at bi bj
 · exact⟨j,i,lj,li,vj,vi,bj,bi⟩
 · exact⟨i,j,li,lj,vi,vj,bi,bj⟩
def Cf (N m T:ℕ)(S:Finset ℕ)(a b:ℕ)(p:Bool):Prop := n9 N m T S a b true p∨n9 N m T S a b false (!p)∨(n9 N m T S a b true (!p)∧n9 N m T S a b false p)
lemma vm {a d e:ℕ}{p:J}{U:I ℕ}(f:d∈insert a U)(j:e∈insert a U)(k:d=a->a∉U)(n:e=a->a∉U)(h:Cf N m T (insert a U) d e p) : Cf N m T (insert (a^^^m) U) (if d=a then a^^^m else d) (if e=a then a^^^m else e) (p ^^ (decide (d=a) ^^ decide (e=a))):=by
 have q:∀ {va vb},n9 N m T (insert a U) d e va vb->n9 N m T (insert (a^^^m) U)
   (if d=a then a^^^m else d) (if e=a then a^^^m else e) (va ^^ decide (d=a)) (vb ^^ decide (e=a)):=by
  intro va vb h
  rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
  · exact A3 ⟨i1,i2,l1,l2,bu l1.1 l2.1 r,j9 l1 k f u1,j9 l2 n j u2,by rw[ah l1.1,p1],by rw[ah l2.1,p2]⟩
  · exact A2 ⟨j1,j2,l1,l2,bu l1.2.1 l2.2.1 r,j9 l1 k f u1,j9 l2 n j u2,by rw[ah l1.2.1,p1],by rw[ah l2.2.1,p2]⟩
 generalize decide (d=a)=e1 at q⊢
 generalize decide (e=a)=e2 at q⊢
 unfold Cf at h⊢
 rcases h with h|h|⟨h,h'⟩
 · have r:=q h;cases e1<;>cases e2<;>cases p<;>simp at r⊢<;>grind
 · have r:=q h;cases e1<;>cases e2<;>cases p<;>simp at r⊢<;>grind
 · have r:=q h;have r':=q h';cases e1<;>cases e2<;>cases p<;>simp at r r'⊢<;>grind
lemma xv {a b k t e f:ℕ}{d p:J}{U:I ℕ}(u:a≠b)(hl:Live R m T k t (insert (op d a b) U))(v:e∈insert a (insert b U))(z:f∈insert a (insert b U))(h1:e=a->a∉U)(j:e=b->b∉U)(h2:f=a->a∉U)(n:f=b->b∉U)(h:Cf N m T (insert a (insert b U)) e f p) : Cf N m T (insert (op d a b) U) (if e=a∨e=b then op d a b else e) (if f=a∨f=b then op d a b else f) p:=by
 have q:=λ{va vb:J} (h:n9 N m T _ e f va vb)=>vc u hl v z h1 j h2 n h
 rcases h with h|h|⟨h,h'⟩
 · exact A3 (q h)
 · exact A2 (A3 (q h))
 · exact A2 (A2 ⟨q h,q h'⟩)
def SG (N m T:ℕ)(S:Finset ℕ)(B:ℕ)(f:ℕ->ℕ)(σ:ℕ->Bool)(q:Bool):Prop := ∀ a∈S,di N m T S a->f a< B∧∀ b∈S,a≠b->di N m T S b->f a=f b->∀ p,Cf N m T S a b p->(σ a ^^ σ b)=!p∧(q->p)
lemma SG.mono {S:I ℕ}{B B':ℕ}{f:ℕ->ℕ}{σ:ℕ->J}{q:J}(h:SG N m T S B f σ q)(d:B≤ B'):SG N m T S B' f σ q :=
 λ a ha hb=>⟨by have:=(h a ha hb).1;omega,(h a ha hb).2⟩
lemma yp {k t x y B:ℕ}{d q:J}{U:I ℕ}{f:ℕ->ℕ}{σ:ℕ->J}(h0:x≠y)(hl:Live R m T k t (insert (op d x y) U))(hf:op d x y∉U)(h:SG N m T (insert (op d x y) U) B f σ q) : SG N m T (insert x (insert y U)) (B+(if x∈U then 1 else 0)+(if y∈U then 1 else 0)) (λ c=>if c=x∧x∈U then B+(if y∈U then 1 else 0) else if c=y∧y∈U then B else f (if c=x∨c=y then op d x y else c)) (λ c=>σ (if c=x∨c=y then op d x y else c)) q:=by
 have nk:∀ {c},c∈insert x (insert y U)->¬(c=x∧x∈U)->¬(c=y∧y∈U)->di N m T (insert x (insert y U)) c ->
   (c=x->x∉U)∧(c=y->y∉U)∧di N m T (insert (op d x y) U) (if c=x∨c=y then op d x y else c) ∧
   f (if c=x∨c=y then op d x y else c)< B:=by
  intro c hc n1 n2 hb;have q1:c=x->x∉U:=λ e hx=>n1 ⟨e,hx⟩;have q2:c=y->y∉U:=λ e hy=>n2 ⟨e,hy⟩;have v:=jg h0 hl hc q1 q2 hb;exact⟨q1,q2,v,(h _ (d4 hc) v).1⟩
 intro c hc hbc
 have kb:∀ {b},b∈insert x (insert y U)->di N m T (insert x (insert y U)) b->¬(b=x∧x∈U)->¬(b=y∧y∈U) ->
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
     · exact cd h0 hl (q1 rfl) (r2 rfl) hp
     · exact cd h0 hl (r1 rfl) (q2 rfl) (je.symm hp)
     · exact hcb rfl
   · simp
 · exact(h _ (d4 hc) v).2 _ (d4 hb) (ae hf hc hb hcb z) hbb' hfe p (xv h0 hl hc hb q1 q2 r1 r2 hp)
lemma jk {k t:ℕ}{S:I ℕ}(v:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(ht:0< t) : ∃ f σ,SG N m T S (k+1 - t - S.card) f σ (decide (t=1)):=by
 induction v with
 | stop=>omega
 | @un k0 t0 a U v ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh v hm (a8 _ _ (by simp[h]));have h0:=(hu.min v hm).size.1;rw[A1 hf] at h0
  rcases G6 t0 with rfl|ht0
  · refine⟨λ_=>0,λ_=>true,λ c hc hbc=>?_⟩;obtain⟨rfl,ha⟩:=r3 v hc hbc;refine⟨by rw[B4 ha];dsimp only;omega,λ b hb hcb hbb=>absurd (r3 v hb hbb).1.symm hcb⟩
  obtain⟨f,σ,h⟩:=ih (hu.min v hm).2 ht0;rw[A1 hf] at h;have hq:∀ {p:J},decide (t0+1=1)=true->p=true:=λ e=>by simp at e;omega
  by_cases ha:a∈U
  · have eS:insert a U=U:=B4 ha
    have tb:∀ {c},c∈U->c≠a->di N m T U c->di N m T (insert (a^^^m) U) c∧f c< k0+1 - t0 - (U.card+1):=by intro c hc j hbc;have n:=et (by simp[hc]:c∈insert a U) (λ e=>absurd e j) (by rwa[eS]);rw[if_neg j] at n;exact⟨n,(h c (by simp[hc]) n).1⟩
    rw[eS];refine⟨λ c=>if c=a then k0 - t0 - U.card else f c,σ,λ c hc hbc=>?_⟩
    by_cases j:c=a
    · subst j;refine⟨by simp;omega,λ b hb hcb hbb hfe=>?_⟩;have:=(tb hb (C4 hcb) hbb).2;simp[C4 hcb] at hfe;omega
    · obtain⟨n,h3⟩:=tb hc j hbc;refine⟨by simp[j];omega,λ b hb hcb hbb hfe p hp=>?_⟩
      by_cases u:b=a
      · subst u;simp[j] at hfe;omega
      · simp only[j,u,if_false] at hfe;have h1:=vm (by simp[hc]:c∈insert a U) (by simp[hb]:b∈insert a U) (λ e=>absurd e j) (λ e=>absurd e u) (by rwa[eS]);simp only[j,u,if_false,decide_false,Bool.xor_false] at h1;exact⟨((h c (by simp[hc]) n).2 b (by simp[hb]) hcb (tb hb u hbb).1 hfe p h1).1,hq⟩
  · refine⟨λ c=>f (if c=a then a^^^m else c),λ c=>σ (if c=a then a^^^m else c) ^^ decide (c=a),λ c hc hbc=>?_⟩;have n:=et hc (λ_=>ha) hbc;refine⟨by have:=(h _ (ai hc) n).1;rw[A1 ha];dsimp only;omega,λ b hb hcb hbb hfe p hp=>⟨?_,hq⟩⟩;have:=((h _ (ai hc) n).2 _ (ai hb) (vz hf hc hb hcb) (et hb (λ_=>ha) hbb) hfe _ (vm hc hb (λ_=>ha) (λ_=>ha) hp)).1;dsimp only;generalize σ (if c=a then a^^^m else c)=s1 at this⊢
    generalize σ (if b=a then a^^^m else b)=s2 at this⊢
    generalize decide (c=a)=e1 at this⊢
    generalize decide (b=a)=e2 at this⊢
    revert this;cases s1<;>cases s2<;>cases e1<;>cases e2<;>cases p<;>decide
 | @bi k0 t0 d x y U hxy hal v ih =>
  have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨hxy,U,rfl,rfl,hal⟩;have hf:op d x y∉U:=λ h=>hu.fresh v hm (a8 _ _ (by simp[h]));have z:=hu.min v hm;have h0:=z.size.1;obtain⟨f,σ,h⟩:=ih z.2 ht;rw[A1 hf] at h h0;refine⟨_,_,(yp hxy v hf h).mono ?_⟩
  have h2:(insert x (insert y U)).card+(if x∈U then 1 else 0)+(if y∈U then 1 else 0)=U.card+2:=by by_cases hx:x∈U<;>by_cases hy:y∈U<;>simp[hx,hy,A1,hxy]
  split_ifs at h2⊢<;>omega
lemma wb {k:ℕ}{S:I ℕ}(d:Live R m T k 1 S)(e:a0 m T k 1 (C m (S:Set ℕ))) : ∃ (x:ℕ) (f:ℕ->ℕ),S.card+x=k∧(∀ a∈S,di N m T S a->f a< x) ∧ ∀ a∈S,∀ b∈S,a≠b->di N m T S a->di N m T S b->je N m T S a b->f a≠f b:=by obtain⟨f,σ,h⟩:=jk (N:=N) d e one_pos;refine⟨k+1 - 1 - S.card,f,by have:=(Min.size ⟨d,e⟩).1;omega,λ a ha hb=>(h a ha hb).1,λ a ha b hb hab hba hbb hc hf=>?_⟩;have:=((h a ha hba).2 b hb hab hbb hf false hc).2 rfl;simp at this
def c5 (N:ℕ)(p:Bool)(w i:ℕ):Bool := bif p then w.testBit i&&!w.testBit (N+i) else !w.testBit i&&w.testBit (N+i)
def dp (N:ℕ)(π:ℕ->Bool)(S:Finset ℕ)(a i:ℕ):Prop := c5 N (π a) a i=true∧∀ c∈S,c≠a->c5 N (π c) c i=false
lemma c6 {p:J}{w i:ℕ}(h:c5 N p w i=true):b4 N true w i=true:=by revert h;unfold c5 b4;cases p<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
lemma g5 {p:J}{w i:ℕ}(h:c5 N p w i=true):w.testBit i=p:=by revert h;unfold c5;cases p<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
lemma ag {k t:ℕ}{S:I ℕ}(hl:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1) : ∃ π:ℕ->J, (∀ i,Lg N m T i->∃ w∈S,c5 N (π w) w i=true) ∧ (∀ {i1 i2 j1 j2 a b:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 -> a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> dp N π S a i1->dp N π S b i2->dp N π S a j1->dp N π S b j2->False):=by
 induction hl with
 | stop =>refine⟨λ_=>true,λ i hi=>⟨T,by simp,by simp[c5,hi.2.2.1,hi.2.2.2]⟩,?_⟩;intro _ _ _ _ a b _ _ _ _ ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U hl ih =>
  obtain⟨ha,hf,hc',u⟩:=dh hl hm (by omega);obtain⟨π',hcov',hrect'⟩:=ih u.2 hc';let π:ℕ->J:=λ c=>if c=a then !π' (a^^^m) else π' c
  have v:∀ {i:ℕ},Lg N m T i->c5 N (!π' (a^^^m)) a i=c5 N (π' (a^^^m)) (a^^^m) i:=by
   intro i hi;unfold c5;simp only[B6,hi.1,hi.2.1]
   cases π' (a^^^m)<;>cases a.testBit i<;>cases a.testBit (N+i)<;>rfl
  have h6:∀ {c:ℕ},c∈insert a U->(if c=a then a^^^m else c)∈insert (a^^^m) U:=by intro c hcS;split_ifs with h<;>simp at hcS⊢;grind
  have q2:∀ {c1 c2:ℕ},c1∈insert a U->c2∈insert a U->c1≠c2 ->
    (if c1=a then a^^^m else c1)≠(if c2=a then a^^^m else c2):=by
   intro c1 c2 h1 h2 h12;simp only[A4] at h1 h2
   split_ifs with p q q
   · exact absurd (p.trans q.symm) h12
   · intro e;exact hf (e ▸ h2.resolve_left q)
   · intro e;exact hf (e ▸ h1.resolve_left p)
   · exact h12
  have f:∀ {c i:ℕ},Lg N m T i->c∈insert a U->dp N π (insert a U) c i ->
    dp N π' (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
   intro c i hi hcS hu
   by_cases h7:c=a
   · subst c;rw[if_pos rfl];refine⟨by have h1:=hu.1;simp only[π,if_pos rfl] at h1;rwa[<-v hi],λ x hx hne'=>?_⟩;simp only[A4] at hx;have h4:x∈U:=hx.resolve_left hne';have h5:x≠a:=λ e=>ha (e ▸ h4);have h2:=hu.2 x (by simp[h4]) h5;simpa only [π,if_neg h5] using h2
   · rw[if_neg h7];refine⟨by have h1:=hu.1;simpa only [π,if_neg h7] using h1,λ x hx hne'=>?_⟩;simp only[A4] at hx
     rcases hx with rfl|h4
     · have h2:=hu.2 a (by simp) (C4 h7);simp only[π,if_pos rfl] at h2;rwa[<-v hi]
     · have h5:x≠a:=λ e=>ha (e ▸ h4);have h2:=hu.2 x (by simp[h4]) hne';simpa only [π,if_neg h5] using h2
  refine⟨π,λ i hi=>?_,?_⟩
  · obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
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
  obtain⟨hx,hy,hf,hc',u⟩:=x5 hxy hal hl hm (by omega);obtain⟨π',hcov',hrect'⟩:=ih u.2 hc';let π:ℕ->J:=λ c=>if c=x∨c=y then π' (op d x y) else π' c
  have f:∀ {c i:ℕ},Lg N m T i->c∈insert x (insert y U)->dp N π (insert x (insert y U)) c i ->
    dp N π' (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i:=by
   intro c i hi hcS hu
   by_cases n:c=x∨c=y
   · rw[if_pos n]
     have hU:∀ w∈U,c5 N (π' w) w i=false:=by
      intro w hw;have h0:w≠x:=λ e=>hx (e ▸ hw);have h3:w≠y:=λ e=>hy (e ▸ hw);have q6:w≠c:=by rintro rfl;rcases n with rfl|rfl;exacts [hx hw,hy hw]
      have h2:=hu.2 w (by simp[hw]) q6;simpa only [π,h0,h3,or_self,if_false] using h2
     obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
     rcases hw with rfl|hw
     · refine⟨hs,λ z hz hne'=>?_⟩;simp only[A4] at hz;exact hU z (hz.resolve_left hne')
     · rw[hU w hw] at hs;simp at hs
   · rw[if_neg n];push Not at n;refine⟨by have h1:=hu.1;simpa only [π,n.1,n.2,or_self,if_false] using h1,λ w hw hne'=>?_⟩;simp only[A4] at hw
     rcases hw with rfl|hw
     · have h9:=hu.2 x (by simp) (C4 n.1);have q1:=hu.2 y (by simp) (C4 n.2);simp only[π,true_or,or_true,if_true] at h9 q1;revert h9 q1;unfold c5;simp only[a9]
       cases π' (op d x y)<;>cases d<;>cases x.testBit i<;>cases x.testBit (N+i) <;>
        cases y.testBit i<;>cases y.testBit (N+i)<;>simp
     · have h0:w≠x:=λ e=>hx (e ▸ hw);have h3:w≠y:=λ e=>hy (e ▸ hw);have h2:=hu.2 w (by simp[hw]) hne';simpa only [π,h0,h3,or_self,if_false] using h2
  refine⟨π,λ i hi=>?_,?_⟩
  · obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
    rcases hw with rfl|hw
    · by_cases q0:c5 N (π' (op d x y)) x i=true
      · exact⟨x,by simp,by simpa only [π,true_or,if_true] using q0⟩
      · refine⟨y,by simp,?_⟩;simp only[π,or_true,if_true];revert hs q0;unfold c5;simp only[a9]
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
       · exact g4 _ _ _
       · exact absurd rfl h12
      have q3:π c1=π' (op d c1 c2):=by rw[<-h8];simp only[π,j.1,if_true]
      have q4:π c2=π' (op d c1 c2):=by rw[<-h8];simp only[π,j.2,if_true]
      rw[h8] at v1 v2 v3 v4;have e1:=r1 c2 h2;have e2:=r2 c2 h2;have n1:=u1.2 c2 h2 (C4 h12);have n3:=u3.2 c2 h2 (C4 h12);have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;rw[q3] at s1 s3;rw[q4] at s2 s4 n1 n3;revert e1 e2 n1 n3 s1 s2 s3 s4 v1 v2 v3 v4;unfold c5;simp only[a9]
      cases π' (op d c1 c2)<;>cases d<;>simp<;>grind
    · refine hrect' l1 l2 l3 l4 (d4 h1) (d4 h2) (ae hf h1 h2 h12 j) ?_ ?_
       (f l1 h1 u1) (f l2 h2 u2) (f l3 h1 u3) (f l4 h2 u4)
      · intro w hw;simp at hw
        rcases hw with rfl|hw
        · simp only[a9,r1 x (by simp),r1 y (by simp)]
        · exact r1 w (by simp[hw])
      · intro w hw;simp at hw
        rcases hw with rfl|hw
        · simp only[a9,r2 x (by simp),r2 y (by simp)]
        · exact r2 w (by simp[hw])
lemma z7 {k0 t:ℕ}{d:J}{x y:ℕ}{U:I ℕ}(h4:x≠y)(x8:Al R d x y)(h5:Live R m T k0 t (insert (op d x y) U))(hm:a0 m T (k0+1) t (C m ((insert x (insert y U):I ℕ):Set ℕ)))(b0:x∈U)(q3:y∉U)(hc:(insert x (insert y U)).card+t=k0+1){w0 a b:ℕ}(w1:w0∈insert x (insert y U))(q7:di N m T (insert x (insert y U)) w0)(ha:a∈insert x (insert y U))(hb:b∈insert x (insert y U))(q4:a≠b)(a4:Ht N m T true (insert x (insert y U)) a b):False:=by
 have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨h4,U,rfl,rfl,x8⟩;have y1:op d x y∉insert x (insert y U):=λ h=>hu.fresh h5 hm (a8 _ _ (by simpa using h));have hf:op d x y∉U:=λ h=>y1 (by simp[h]);have eS:insert x (insert y U)=insert y U:=B4 (by simp[b0]);have h8:=hu.min h5 hm
 have u:(insert (op d x y) U).card+t=k0+1:=by rw[A1 hf];rw[eS,A1 q3] at hc;omega
 have hw0x:w0=x:=by by_contra hne;obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=jg h4 h5 w1 (λ e=>absurd e hne) (λ_=>q3) q7;have n:=aw h5 h8.2 u li lj (d4 w1) ui uj;rw[pi,pj] at n;simp at n
 subst w0;obtain⟨π,hcov',hrect'⟩:=ag h5 h8.2 u
 have h3:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) x i ->
   (π x=x.testBit i∧c5 N (π x) x i=true) ∨
   (π (op d x y)=x.testBit i∧c5 N (π (op d x y)) (op d x y) i=true):=by
  intro i hi uxi;obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
  rcases hw with rfl|hw
  · right;have g1:=c6 hs;have c3:=g5 hs;have n:=fq uxi.1 (uxi.2 y (by simp) (C4 h4)) g1;rw[c3] at n;exact⟨n,hs⟩
  · by_cases q0:w=x
    · subst w;left;exact⟨(g5 hs).symm,hs⟩
    · exfalso;have:=uxi.2 w (by simp[hw]) q0;rw[c6 hs] at this;simp at this
 have h6:π x≠π (op d x y):=by
  obtain⟨ip,ineg,z1,b1,z3,c1,z2,b2⟩:=q7;have h1:=h3 z1 z3;rw[z2] at h1;have h2:=h3 b1 c1;rw[b2] at h2
  rcases h1 with ⟨p1,_⟩|⟨p1,_⟩<;>rcases h2 with ⟨p2,_⟩|⟨p2,_⟩<;>simp_all
 have h0:∀ {c:ℕ},c∈insert x (insert y U)->x≠c->Ht N m T true (insert x (insert y U)) x c->False:=by
  intro c hcS hxc hht';obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hht'
  have u0:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) x i ->
    dp N π (insert (op d x y) U) (if π x=x.testBit i then x else op d x y) i:=by
   intro i hi uxi
   have hU:∀ w∈U,w≠x->c5 N (π w) w i=false:=by intro w hw q0;by_contra k;rw[E0] at k;have:=uxi.2 w (by simp[hw]) q0;rw[c6 k] at this;simp at this
   have q5:π x≠x.testBit i->c5 N (π x) x i=false:=by intro f;by_contra k;rw[E0] at k;exact f (g5 k).symm
   have h9:π (op d x y)≠x.testBit i->c5 N (π (op d x y)) (op d x y) i=false:=by intro f;by_contra k;rw[E0] at k;have n:=fq uxi.1 (uxi.2 y (by simp) (C4 h4)) (c6 k);rw[g5 k] at n;exact f n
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
  have g2:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) c i ->
    dp N π (insert (op d x y) U) (if c=y then op d x y else c) i:=by
   intro i hi uci;have v:=e4 (A3 rfl) h5 hi hcS (λ e=>absurd e hxc.symm) (λ_=>q3) uci;simp only[hxc.symm,G8] at v;obtain⟨w,hw,hs⟩:=hcov' i hi
   have hweq:w=(if c=y then op d x y else c):=by by_contra f;have:=v.2 w hw f;rw[c6 hs] at this;simp at this
   subst w;refine⟨hs,λ z hz f=>?_⟩;by_contra k;rw[E0] at k;have:=v.2 z hz f;rw[c6 k] at this;simp at this
  have x0:=u0 l1 u1;have c2:=u0 l3 u3;rw[<-p1] at c2;have b3:=g2 l2 u2;have c0:=g2 l4 u4;let zx:=if π x=x.testBit i1 then x else op d x y;let zc:=if c=y then op d x y else c;have z0:zx∈insert (op d x y) U:=by dsimp only[zx];split_ifs<;>simp[b0]
  have y2:zc∈insert (op d x y) U:=by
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
    obtain⟨hzx',hcy⟩:=q6;subst c;have q8:dp N π (insert (op d x y) U) zx i1:=x0;have a1:dp N π (insert (op d x y) U) zx j1:=c2;rw[hzx'] at q8 a1;have v1:b4 N true (op d x y) i1=true:=c6 q8.1;have v3:b4 N true (op d x y) j1=true:=c6 a1.1;have v2:b4 N true (op d x y) i2=true:=c6 (by simp only[if_pos rfl] at b3;exact b3.1);have v4:b4 N true (op d x y) j2=true:=c6 (by simp only[if_pos rfl] at c0;exact c0.1);have e1:=r1 x (by simp);have e2:=r2 x (by simp);have x1:=r1 y (by simp);have x2:=r2 y (by simp);have n1:=u1.2 y (by simp) (C4 h4);have n3:=u3.2 y (by simp) (C4 h4);have n2:=u2.2 x (by simp) h4;have n4:=u4.2 x (by simp) h4;have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;revert e1 e2 x1 x2 n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2;unfold b4;simp only[a9,B3]
    cases d<;>simp<;>grind
  · refine hrect' l1 l2 l3 l4 z0 y2 h7 ?_ ?_ x0 b3 c2 c0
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
   · have c4:=ck h4 (A3 rfl) h5 ha hb (λ e=>absurd e a2) (λ_=>q3) (λ e=>absurd e a3) (λ_=>q3) a4;simp only[a2,a3,G8] at c4;have x4:a=y∨a∈U:=by rw[eS] at ha;simpa using ha
     have y0:b=y∨b∈U:=by rw[eS] at hb;simpa using hb
     have f:(if a=y then op d x y else a)≠(if b=y then op d x y else b):=by
      split_ifs with p q q
      · exact absurd (p.trans q.symm) q4
      · intro e;exact hf (e ▸ y0.resolve_left q)
      · intro e;exact hf (e ▸ x4.resolve_left p)
      · exact q4
     obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,_,_⟩:=c4;exact sw h5 h8.2 u l1 l2 l3 l4 (by simpa[a2] using d4 ha) (by simpa[a3] using d4 hb) f r1 r2 u1 u2 u3 u4
lemma te {π:ℕ->J}{S:I ℕ}{c i:ℕ}(d:∃ w∈S,c5 N (π w) w i=true)(h:∀ w∈S,w≠c->b4 N true w i=true->c5 N (π w) w i=false):dp N π S c i:=by
 obtain⟨w,hw,hs⟩:=d;refine⟨?_,λ w' hw' hne=>?_⟩
 · by_contra hc;rw[Bool.not_eq_true] at hc;have:=h w hw (λ e=>by rw[e] at hs;rw[hs] at hc;simp at hc) (c6 hs);rw[hs] at this;simp at this
 · by_contra hc;rw[E0] at hc;have:=h w' hw' hne (c6 hc);rw[hc] at this;simp at this
lemma ve {k0 t0 x:ℕ}{U:I ℕ}(hl:Live R m T k0 t0 (insert (x^^^m) U))(hm:a0 m T (k0+1) (t0+1) (C m ((insert x U:I ℕ):Set ℕ)))(h8:x∈U)(f:(insert x U).card+(t0+1)=k0+1){w0 a b:ℕ}(h3:w0∈insert x U)(n:di N m T (insert x U) w0)(ha:a∈insert x U)(hb:b∈insert x U)(h5:a≠b)(h0:Ht N m T true (insert x U) a b):False:=by
 have hu:Un m x (insert x U) (insert (x^^^m) U):=⟨U,rfl,rfl⟩;have hf:x^^^m∉U:=λ h=>hu.fresh hl hm (a8 _ _ (by simp[h]));have k:=hu.min hl hm;have eS:insert x U=U:=B4 h8;have ht:(insert (x^^^m) U).card+t0=k0+1:=by rw[A1 hf];rw[eS] at f;omega
 have tu:∀ {c i},c≠x->Lg N m T i->c∈insert x U->Uq N true (insert x U) c i->Uq N true (insert (x^^^m) U) c i :=λ d hi f h=>by simpa[d] using j9 hi (λ e=>absurd e d) f h
 have mU:∀ {c},c∈insert x U->c∈insert (x^^^m) U:=λ h=>by rw[eS] at h;simp[h]
 have q4:w0=x:=by by_contra hne;obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=n;have v:=aw hl k.2 ht li lj (mU h3) (tu hne li h3 ui) (tu hne lj h3 uj);rw[pi,pj] at v;simp at v
 subst w0;obtain⟨π,hcov',hrect'⟩:=ag hl k.2 ht
 have d:∀ {i},Lg N m T i->Uq N true (insert x U) x i ->
   c5 N (π x) x i=true∨c5 N (π (x^^^m)) (x^^^m) i=true:=by
  intro i hi u;obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A4] at hw
  rcases hw with rfl|hw
  · exact A2 hs
  · by_cases h4:w=x
    · subst w;exact A3 hs
    · have:=u.2 w (by simp[hw]) h4;rw[c6 hs] at this;simp at this
 have hp:π (x^^^m)=π x:=by
  obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=n;have h1:=d li ui;have h2:=d lj uj;have q1:=ui.1;have q2:=uj.1;revert h1 h2 q1 q2;unfold c5 b4;simp only[B6,li.1,li.2.1,lj.1,lj.2.1,pi,pj]
  cases π x<;>cases π (x^^^m)<;>cases x.testBit (N+i)<;>cases x.testBit (N+j)<;>simp
 have q0:∀ {i},Lg N m T i->Uq N true (insert x U) x i ->
   dp N π (insert (x^^^m) U) (if x.testBit i=π x then x else x^^^m) i:=by
  intro i hi u;refine te (hcov' i hi) λ w hw hne hsw=>?_;by_contra f;rw[E0] at f;have h6:=g5 f;simp only[A4] at hw
  rcases hw with rfl|hw
  · rw[hp,B6,hi.1] at h6;rw[if_neg (by cases x.testBit i<;>cases π x<;>simp_all)] at hne;exact hne rfl
  · by_cases h4:w=x
    · subst w;rw[if_pos h6] at hne;exact hne rfl
    · have:=u.2 w (by simp[hw]) h4;rw[hsw] at this;simp at this
 have h9:∀ {c i},c≠x->c∈insert x U->Lg N m T i->Uq N true (insert x U) c i->dp N π (insert (x^^^m) U) c i :=λ{c i} d f hi u=>te (hcov' i hi) λ w hw hne hsw=>by have:=(tu d hi f u).2 w hw hne;rw[hsw] at this;simp at this
 have q3:∀ {c},c∈insert x U->c≠x->Ht N m T true (insert x U) x c->False:=by
  intro c f d hh;obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,_⟩:=hh;have z3:=q0 l3 u3;rw[<-p1] at z3;refine hrect' l1 l2 l3 l4 ?_ (mU f) ?_ (bu l1.1 l2.1 r1) (bu l3.2.1 l4.2.1 r2) (q0 l1 u1) (h9 d f l2 u2) z3 (h9 d f l4 u4)
  · split_ifs<;>simp[h8]
  · rw[eS] at f
    split_ifs<;>intro e
    · exact d e.symm
    · exact hf (e ▸ f)
 by_cases z:a=x
 · subst a;exact q3 hb (C4 h5) h0
 · by_cases h7:b=x
   · subst b;exact q3 ha z h0.symm
   · have hh:=rq ha hb (λ e=>absurd e z) (λ e=>absurd e h7) h0;simp only[z,h7,if_false] at hh;obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,_,_⟩:=hh;exact sw hl k.2 ht l1 l2 l3 l4 (mU ha) (mU hb) h5 r1 r2 u1 u2 u3 u4
lemma ek {k t:ℕ}{S:I ℕ}(j:Live R m T k t S):0< t -> a0 m T k t (C m (S:Set ℕ))->S.card+t=k -> ∀ {w0 a b:ℕ},w0∈S->di N m T S w0 -> a∈S->b∈S->a≠b->Ht N m T true S a b->False:=by
 induction j with
 | stop=>intro h;omega
 | @un k0 t0 x U j ih =>
  intro _ hm hc w0 a b hw0 hbad ha hb hab hht
  by_cases e:x∈U
  · exact ve j hm e (by omega) hw0 hbad ha hb hab hht
  rcases G6 t0 with rfl|ht0
  · exact e (r3 j hw0 hbad).2
  have hu:Un m x (insert x U) (insert (x^^^m) U):=⟨U,rfl,rfl⟩;have hf:x^^^m∉U:=λ h=>hu.fresh j hm (a8 _ _ (by simp[h]))
  exact ih ht0 (hu.min j hm).2 (by rw[A1 hf];rw[A1 e] at hc;omega)
   (ai hw0) (et hw0 (λ_=>e) hbad) (ai ha) (ai hb) (vz hf ha hb hab)
   (rq ha hb (λ_=>e) (λ_=>e) hht)
 | @bi k0 t0 d x y U hxy hal j ih =>
  intro htp hm hc w0 a b hw0 hbad ha hb hab hht;have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨hxy,U,rfl,rfl,hal⟩;have h0:op d x y∉insert x (insert y U):=λ h=>hu.fresh j hm (a8 _ _ (by simpa using h));have hf:op d x y∉U:=λ h=>h0 (by simp[h]);have u:=hu.min j hm
  by_cases e:x∈U
  · by_cases f:y∈U
    · have eS:insert x (insert y U)=U:=by rw[B4 f,B4 e]
      have h1:=u.size.1;rw[A1 hf] at h1;rw[eS] at hc;omega
    · exact z7 hxy hal j hm e f hc hw0 hbad ha hb hab hht
  · by_cases f:y∈U
    · have v:insert x (insert y U)=insert y (insert x U):=E2 _ _ _;rw[g4] at j;rw[v] at hm hc hw0 hbad ha hb hht;exact z7 hxy.symm hal.symm j hm f e hc hw0 hbad ha hb hab hht
    · have z:(insert (op d x y) U).card+t0=k0:=by
       rw[A1 (by simp[hxy,e]),A1 f] at hc;rw[A1 hf];omega
      by_cases n:(a=x∨a=y)∧(b=x∨b=y)
      · have:Ht N m T true (insert x (insert y U)) x y:=by
         rcases n with ⟨rfl|rfl,rfl|rfl⟩
         · exact absurd rfl hab
         · exact hht
         · exact hht.symm
         · exact absurd rfl hab
        exact gw hxy (A3 rfl) j e f this
      · exact ih htp u.2 z (d4 hw0) (jg hxy j hw0 (λ_=>e) (λ_=>f) hbad)
         (d4 ha) (d4 hb) (ae hf ha hb hab n)
         (ck hxy (A3 rfl) j ha hb (λ_=>e) (λ_=>f) (λ_=>e) (λ_=>f) hht)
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
def NN : Nat:=0x2b2
def AA : Nat:=0x1feffdfdfff7fdffdffbfefff7fdfdffbfbffdfeffeffbfefffbfefff7ffdfffbffdffeffefffdffdff7f7ff7fbffbffdff7f7ffbfdffbeffefdff7effdf7fbf7ef7bf7efdffbfbf7fbf7effdf77f0000000000000000
def HX : Nat:=0x200200808008040040020080800402004100102008100208040810840810200404080408100208800000000000000000
def HY : Nat:=0x20100202000802002004010008020200404002010010040100040100080020004002001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable section core
def rt (l s a b c r:Nat):W := (λ p=>(λ q=>(λ pq=>⟨s,a,b,c,r,p,q,Nat.xor p pq,Nat.xor q pq⟩) (Nat.land p q)) (Nat.land (Nat.shiftRight s NN) l)) (Nat.land s l)
def qj (d:Bool)(w:W):Nat:=@Bool.rec (λ_=>Nat) w.sp0 (Nat.lor w.sp0 w.spN) d
def dg (d:Bool)(v:List W):Nat->Nat->Nat := @List.rec _ (λ_=>Nat->Nat->Nat) (λ_ b=>b) (λ w _ ih a b=>(λ u=>ih (Nat.lor a u) (Nat.lor b (Nat.land a u))) (qj d w)) v
def dn (d:Bool)(l:Nat)(v:List W):Nat:=Nat.xor l (dg d v 0 0)
def st (n:Nat)(f:Nat->Bool):Bool:=f n
def sp (d:Bool)(l s:Nat):Nat := @Bool.rec (λ_=>Nat) ((λ x=>Nat.xor x (Nat.land x (Nat.shiftRight s NN))) (Nat.land s l)) (Nat.land (Nat.xor s (Nat.shiftRight s NN)) l) d
def cov (d:Bool)(l:Nat)(v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>Nat.lor (sp d l w.s) ih) v
def u5 (d:Bool)(l:Nat)(v:List W):Nat->Nat->Nat := @List.rec _ (λ_=>Nat->Nat->Nat) (λ_ b=>b) (λ w _ ih a b=>(λ u=>ih (Nat.lor a u) (Nat.lor b (Nat.land a u))) (sp d l w.s)) v
def ja (d:Bool)(l:Nat)(v:List W):Nat:=u5 d l v 0 0
def k9 (f e:Nat):Bool:=@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land (Nat.land f e) HY) 0)) false (Nat.beq (Nat.land (Nat.land f HX) e) 0)
def m5 (f:Nat)(m:List Nat):Bool:=(@List.rec _ (λ_=>Bool) (false) (λ e _ ih=>(@Bool.rec (λ_=>Bool) (ih) (true) (k9 f e))) (m))
def gp (d:Bool)(l o:Nat)(w:W):Nat:=Nat.add (Nat.land (sp d l w.s) o) AA
def ap (d:Bool)(l o:Nat)(w:W):Nat := (λ u=>@Bool.rec (λ_=>Nat) (Nat.add u AA) (@Bool.rec (λ_=>Nat) (Nat.add u AA) (gp true l o w) (Nat.beq u 0)) d) (Nat.land (sp false l w.s) o)
def ld (x y:List Nat):List Nat:=@List.rec _ (λ_=>List Nat) y (λ e _ ih=>e :: ih) x
def tk (m:List Nat):Bool:=@List.rec _ (λ_=>Bool) false (λ f t ih=>@Bool.rec (λ_=>Bool) ih true (m5 f t)) m
def gn (f:Nat)(m:List Nat):List Nat := @List.rec _ (λ_=>List Nat) [] (λ e _ ih=>@Bool.rec (λ_=>List Nat) ih (e :: ih) (k9 f e)) m
def xx (m:List Nat):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (tk (gn f t))) t1) t) m
def rg (m:List Nat):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (xx (gn f t))) t2) t1) t) m
def rh (m:List Nat):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ t3 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (rg (gn f t))) t3) t2) t1) t) m
def tp (m:List Nat):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ t3 _ => @List.rec _ (λ_=>Bool) false (λ_ t4 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (rh (gn f t))) t4) t3) t2) t1) t) m
def w3 (xs:List Nat):Bool:=@List.rec _ (λ_=>Bool) true (λ_ _ _=>false) xs
def g3 (xs:List Nat):Bool:=@List.rec _ (λ_=>Bool) true (λ_ t _=>w3 t) xs
def z9 (xs:List Nat):Bool:=@List.rec _ (λ_=>Bool) true (λ_ t _=>g3 t) xs
def g6 (cs:List Cm):Bool->Bool := @List.rec _ (λ_=>Bool->Bool) (λ_=>true) (λ c _ ih s=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (ih true) (g3 c.b)) (ih true) (g3 c.a)) false s) (ih s) (w3 c.b)) cs
def w4 (k:List Cm->Nat)(f:Nat)(cs:List Cm):List Nat->List Nat->List Cm->Nat := @List.rec _ (λ_=>List Nat->List Nat->List Cm->Nat) (λ S O R=>k (⟨S,O⟩ :: R)) (λ c _ ih S O R=>@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (ih S O (c :: R)) (ih (ld c.a S) (ld c.b O) R) (m5 f c.b)) (@Bool.rec (λ_=>Nat) (ih (ld c.b S) (ld c.a O) R) 0 (m5 f c.b)) (m5 f c.a)) cs
def gf (m:List Nat):List Cm->Nat := @List.rec _ (λ_=>List Cm->Nat) (λ cs=>@Bool.rec (λ_=>Nat) 2 1 (g6 cs false)) (λ f _ ih cs=>w4 ih f cs [f] [] []) m
def w7 (d:Bool)(o:Nat)(v:List W):List Nat->Bool := @List.rec _ (λ_=>List Nat->Bool) (λ_=>false) (λ w _ ih m=>(λ u=>@Bool.rec (λ_=>Bool) ((λ f=>@Bool.rec (λ_=>Bool) (ih (f :: m)) true (m5 f m)) (Nat.add u AA)) (ih m) (Nat.beq u 0)) (Nat.land (qj d w) o)) v
def j0 (d:Bool)(o:Nat)(v:List W):List Nat := @List.rec _ (λ_=>List Nat) [] (λ w _ ih=>(λ u0 => @Bool.rec (λ_=>List Nat) (Nat.add u0 AA :: ih) (@Bool.rec (λ_=>List Nat) ih ((λ u1=>@Bool.rec (λ_=>List Nat) (Nat.add u1 AA :: ih) ih (Nat.beq u1 0)) (Nat.land w.spN o)) d) (Nat.beq u0 0)) (Nat.land w.sp0 o)) v
def ya (d:Bool)(_l o:Nat)(v:List W):List X := @List.rec _ (λ_=>List X) [] (λ w _ ih=>⟨w,w.s,w.p,w.q,Nat.land (qj d w) o⟩ :: ih) v
def rm (x y:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w _ ih h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def be (x:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w _ ih h=>@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (ih h) (Nat.beq w.s x)) v
def dk (o:W)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h [o]) (λ w t ih h=>@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (@Bool.rec (λ_=>Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def b8 (f:Nat->List W->Bool)(g:Nat)(mk:(List W->Bool)->Bool)(z:Nat):Bool := @Bool.rec (λ_=>Bool) false (st z (λ z=>mk (f z))) (Nat.beq (Nat.land z g) g)
def rs (f:Nat->List W->Bool)(g e n z x y a c':Nat)(oa oc:Bool)(r0:List W):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false ((λ za => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (b8 f g (be a r0) (Nat.sub z y)) oa) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (b8 f g (λ h=>h r0) (Nat.sub za y)) (Nat.ble (Nat.succ (Nat.succ n)) e)) true (@Bool.rec (λ_=>Bool) false (b8 f g (be a r0) (Nat.sub z y)) oa)) true (@Bool.rec (λ_=>Bool) false (be c' r0 (f za)) oc)) (Nat.beq (Nat.land za g) g)) (Nat.sub z x)) (Nat.ble (Nat.succ n) e)) true (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (rm a c' r0 (f z)) oc) oa)
def wn (nr:Nat)(f:Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := (λ w=>(λ z0=>(λ zb => @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) ((λ pq=>dk ⟨s,x,y,w,nr,p,q,Nat.xor p pq,Nat.xor q pq⟩ v (rs f g e n z0 a.c c.c a.s c.s oa oc)) (Nat.land p q)) false (Nat.beq s m)) false (Nat.beq s 0)) (Nat.beq (Nat.land zb g) g)) (@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub z0 a.c) c.c) (Nat.sub z0 a.c) oc) (@Bool.rec (λ_=>Nat) (Nat.sub z0 c.c) z0 oc) oa)) (Nat.sub (Nat.add z (Nat.land a.c c.c)) w)) (Nat.lor x y)
def vq (f:Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := wn 0 f m g e n z v a c oa oc s p q x y
def wp (u s':Nat):Bool:=@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land u s') u) true (Nat.beq u 0)
def wq (u q':Nat):Bool:=@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land u q') 0) true (Nat.beq u 0)
def f0 (h:W->W->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (h a c true true s p q x y) oc) oa
def f1 (h:W->W->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (h a c false true s p q x y) oc) (h a c true oc s p q x y) oa
def f2 (h:W->W->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool:=h a c oa oc s p q x y
def ad (h:W->W->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:X):Bool := X.rec (motive:=λ_=>Bool) (λ a s p q u=>X.rec (motive:=λ_=>Bool) (λ c s' p' q' u'=>(@Bool.rec (λ_=>Bool) (h a c (wq u q') (wq u' q) (Nat.lor s s') (Nat.lor p p') (Nat.lor q q') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (wp u p') (wp u' p) (Nat.land s s') (Nat.land p p') (Nat.land q q') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def p9 (p:X->Bool)(xs:List X):Bool:=(@List.rec _ (λ_=>Bool) (false) (λ c _ jh=>(@Bool.rec (λ_=>Bool) (jh) (true) (p c))) (xs))
def il (h:X->X->Bool)(xs:List X):Bool := (@List.rec _ (λ_=>Bool) (false) (λ a r ih=>(@Bool.rec (λ_=>Bool) (ih) (true) (p9 (h a) r))) (xs))
def fi (q:Nat)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih (p9 (λ c=>@Bool.rec (λ_=>Bool) (h a c) false (Nat.beq c.s q)) xs) (Nat.beq a.s q)) xs
def fk (q q':Nat)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih (@List.rec _ (λ_=>Bool) false (λ c _ jh=>@Bool.rec (λ_=>Bool) jh (h a c) (Nat.beq c.s q')) xs) (Nat.beq a.s q)) xs
def fs (xs:List X):List X:=@List.rec _ (λ_=>List X) [] (λ a _ ih=>@Bool.rec (λ_=>List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def cu (h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>List X->Bool) (λ_=>false) (λ a r ih zs=>@Bool.rec (λ_=>Bool) (ih (a :: zs)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih zs) true (p9 (h a) zs)) true (p9 (h a) r)) (Nat.beq a.w.r 0)) xs []
def kq (h:X->X->Bool)(xs:List X):Bool:=il h (fs xs)
def qf (f:Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v r:List W):Bool := (@List.rec _ (λ_=>Bool) (false) (λ a _ ih=>(@Bool.rec (λ_=>Bool) (ih) (true) ((@Bool.rec (λ_=>Bool) ((st (Nat.xor a.s m) (λ s=>(st (Nat.sub z a.c) (λ z=>dk ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v=>(@Bool.rec (λ_=>Bool) ((@Bool.rec (λ_=>Bool) (false) (b8 (f s) g (λ h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((@Bool.rec (λ_=>Bool) (false) (b8 (f s) g (be a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def x9 (l:Nat)(v:List W):Nat->Nat->(Nat->Nat->Bool)->Bool := @List.rec _ (λ_=>Nat->Nat->(Nat->Nat->Bool)->Bool) (λ a b k=>k a (Nat.xor l b)) (λ w _ ih a b k=>ih (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k) v
def z4 (f:Nat->Nat->List W->Bool)(l m g e n z q miss o0:Nat)(v r:List W):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false ((λ okRm=>(λ okKp => @Bool.rec (λ_=>Bool) false (st (Nat.xor a.s m) (λ s=>st (Nat.sub z a.c) (λ z1 => dk ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v' => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (b8 (f s) g (λ h=>h v') (Nat.sub z1 a.c)) okKp) true (@Bool.rec (λ_=>Bool) false (b8 (f s) g (be a.s v') z1) okRm))))) (@Bool.rec (λ_=>Bool) okKp true okRm)) (Nat.ble (Nat.succ n) e)) (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))) (Nat.beq (Nat.land a.spN miss) miss)) false (Nat.beq (Nat.succ a.s) q))) r
def sb (f:Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v:List W):Bool := x9 l v 0 0 (λ c0 o0=>z4 f l m g e n z q (Nat.xor l c0) o0 v v)
def pos (t:Nat):Bool:=match t with|0=>false|_+1=>true
def c9 (d:Bool)(l:Nat)(v:List W):Nat:=Nat.xor l (ja d l v)
def s8 (f:Nat->List W->Bool)(d:Bool)(l m g e n z:Nat)(v:List W)(go:(X->X->Bool)->List X->Bool):Bool := (λ h=>(λ xs=>@Bool.rec (λ_=>Bool) (go (ad (f0 h)) xs) (@Bool.rec (λ_=>Bool) (go (ad (f1 h)) xs) (go (ad (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e)) (ya d l (dn d l v) v)) (vq f m g e (Nat.pred n) z v)
def frz (v:List W):List W := @List.rec _ (λ_=>List W) [] (λ w _ ih=>⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN⟩ :: ih) v
def k4 (v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>@Bool.rec (λ_=>Nat) ih (@Bool.rec (λ_=>Nat) w.s ih (Nat.ble w.s ih)) (Nat.beq w.r 0)) v
def ki (thr:Nat)(f:Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) (vq f m g e n z v a c oa oc s p q x y) false (Nat.ble s thr)
def dz (thr:Nat)(f:Nat->List W->Bool)(d:Bool)(l m g e n z:Nat)(v:List W)(go:(X->X->Bool)->List X->Bool):Bool := (λ h=>(λ xs=>@Bool.rec (λ_=>Bool) (go (ad (f0 h)) xs) (@Bool.rec (λ_=>Bool) (go (ad (f1 h)) xs) (go (ad (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e)) (ya d l (dn d l v) v)) (ki thr f m g e (Nat.pred n) z v)
def xm (t:Nat)(h:Nat->Bool):Bool:=match t with|0=>false|n+1=>h n
def cv (d:Bool)(l:Nat)(v:List W)(b:Bool):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false b (Nat.beq (cov d l v) l)) b d
def f3 (l o:Nat)(w:W):Bool := (λ u=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land u w.s) u)) false (Nat.beq (Nat.land u w.s) 0)) (Nat.land (sp true l w.s) o)
def k3 (l o:Nat)(v:List W):Bool := @List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (f3 l o w)) v
def f6 (l o:Nat)(v:List W):Bool->Bool := @List.rec _ (λ_=>Bool->Bool) (λ_=>false) (λ w _ ih seen=>@Bool.rec (λ_=>Bool) (ih seen) (@Bool.rec (λ_=>Bool) (ih true) true seen) (f3 l o w)) v
def j6 (v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ_ _ ih=>Nat.succ ih) v
def f5 (d:Bool)(l e:Nat)(v:List W):Bool:=Nat.ble (j6 v) e&&Nat.beq (cov d l v) l
def e5 (a b:BV):Bool := @Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land a.g0y b.g0y) 0)) (Nat.beq (Nat.land a.g0x b.g0x) 0)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land a.g0y b.g0y) 0)) (Nat.beq (Nat.land a.g0x b.g0x) 0)) false (Nat.beq (Nat.land a.g1y b.g1y) 0)) (Nat.beq (Nat.land a.g1x b.g1x) 0)) (Nat.beq (Nat.land a.g0y b.g1y) 0)) (Nat.beq (Nat.land a.g0x b.g1x) 0)) (Nat.beq (Nat.land a.g1y b.g0y) 0)) (Nat.beq (Nat.land a.g1x b.g0x) 0)
def l8 (ρ:BV->BV->Bool)(f:BV)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ e _ ih=>@Bool.rec (λ_=>Bool) ih true (ρ f e)) m
def gb (ρ:BV->BV->Bool)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih=>@Bool.rec (λ_=>Bool) ih true (l8 ρ f t)) m
def dt (ρ:BV->BV->Bool)(f:BV)(m:List BV):List BV := @List.rec _ (λ_=>List BV) [] (λ e _ ih=>@Bool.rec (λ_=>List BV) ih (e :: ih) (ρ f e)) m
def vn (ρ:BV->BV->Bool)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (gb ρ (dt ρ f t))) t1) t) m
def gh (ρ:BV->BV->Bool)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (vn ρ (dt ρ f t))) t2) t1) t) m
def u8 (x y:List BV):List BV := @List.rec _ (λ_=>List BV) y (λ e _ ih=>e :: ih) x
def y8 (ρ:BV->BV->Bool)(k:List CmB->Bool)(f:BV)(cs:List CmB):List BV->List BV->List CmB->Bool := @List.rec _ (λ_=>List BV->List BV->List CmB->Bool) (λ S O R=>k (⟨S,O⟩ :: R)) (λ c _ ih S O R=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih S O (c :: R)) (ih (u8 c.a S) (u8 c.b O) R) (l8 ρ f c.b)) (@Bool.rec (λ_=>Bool) (ih (u8 c.b S) (u8 c.a O) R) false (l8 ρ f c.b)) (l8 ρ f c.a)) cs
def ji (ρ:BV->BV->Bool)(m:List BV):List CmB->Bool := @List.rec _ (λ_=>List CmB->Bool) (λ_=>true) (λ f _ ih cs=>y8 ρ ih f cs [f] [] []) m
def qr (m:List BV):Bool:=gb e5 m
def lk (m:List BV):Bool:=gh e5 m
def qt (m:List BV)(cs:List CmB):Bool:=ji e5 m cs
def a6 (o:Nat)(v:List W):Nat->Bool := @List.rec _ (λ_=>Nat->Bool) (λ k=>Nat.beq k 0) (λ w _ ih k=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (Nat.pred k)) true (Nat.beq k 1)) (ih k) (Nat.beq (Nat.land w.spN o) 0)) (ih k) (Nat.beq (Nat.land w.sp0 o) 0)) v
def fb (o:Nat)(w:W):BV := (λ fp fn=>⟨Nat.land fp HX,Nat.land fn HY,Nat.land fn HX,Nat.land fp HY⟩) (Nat.add (Nat.land w.sp0 o) AA) (Nat.add (Nat.land w.spN o) AA)
def a7 (o:Nat)(v:List W):List BV := @List.rec _ (λ_=>List BV) [] (λ w _ ih=>(λ u0=>@Bool.rec (λ_=>List BV) ((λ u1=>@Bool.rec (λ_=>List BV) ((λ fp fn=>⟨Nat.land fp HX,Nat.land fn HY,Nat.land fn HX,Nat.land fp HY⟩ :: ih) (Nat.add u0 AA) (Nat.add u1 AA)) ih (Nat.beq u1 0)) (Nat.land w.spN o)) ih (Nat.beq u0 0)) (Nat.land w.sp0 o)) v
def s5 (b:BV):BV:=⟨b.g0x,b.g0y,b.g1x,b.g1y⟩
def tm (m:List BV):List CmB->Bool := @List.rec _ (λ_=>List CmB->Bool) (λ_=>true) (λ f _ ih cs=>y8 e5 ih f cs [f] [s5 f] []) m
def tn (a b:BV):Bool:=e5 a b&&e5 a (s5 b)
def yu (o:Nat)(v:List W)(b:Bool):Bool:=@Bool.rec (λ_=>Bool) false b (tm (a7 o v) [])
def lq (a b:HF):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land a.y b.y) 0)) false (Nat.beq (Nat.land a.x b.x) 0)
def m9 (f:HF)(m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ e _ ih=>@Bool.rec (λ_=>Bool) ih true (lq f e)) m
def i0 (f:Nat):HF:=⟨Nat.land f HX,Nat.land f HY⟩
def n8 (o:Nat)(v:List W):List HF->Bool := @List.rec _ (λ_=>List HF->Bool) (λ_=>false) (λ w _ ih m => (λ u0=>(λ u1 => @Bool.rec (λ_=>Bool) ((λ f0=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) ((λ f1=>@Bool.rec (λ_=>Bool) (ih (f1 :: f0 :: m)) true (m9 f1 m)) (i0 (Nat.add u1 AA))) (ih (f0 :: m)) (Nat.beq u1 0)) true (m9 f0 m)) (i0 (Nat.add u0 AA))) (@Bool.rec (λ_=>Bool) ((λ f1=>@Bool.rec (λ_=>Bool) (ih (f1 :: m)) true (m9 f1 m)) (i0 (Nat.add u1 AA))) (ih m) (Nat.beq u1 0)) (Nat.beq u0 0)) (Nat.land w.spN o)) (Nat.land w.sp0 o)) v
def z6 (d:Bool)(o:Nat)(v:List W)(F:Nat->Bool):Bool := (λ m=>@Bool.rec (λ_=>Bool) ((λ r=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 1) (@Bool.rec (λ_=>Bool) (F 0) (F 1) (d&&a6 o v 2)) (Nat.beq r 1)) false (Nat.beq r 0)) (gf m [])) (@Bool.rec (λ_=>Bool) (F 0) (F 1) (d&&a6 o v 2)) (z9 m)) (j0 d o v)
def kg {α β:Type}(f:α->β)(xs:List α):List β:=@List.rec _ (λ_=>List β) [] (λ x _ ih=>f x :: ih) xs
def wl {α:Type}(p:α->Bool)(xs:List α):Bool:=@List.rec _ (λ_=>Bool) false (λ x _ ih=>p x||ih) xs
def g0 (w:W)(p:Nat):Nat := @Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (Nat.lor w.sp0 w.spN) w.spN (Nat.beq p 2)) w.sp0 (Nat.beq p 1)
def th (xs:List Nat):Nat:=@List.rec _ (λ_=>Nat) 0 (λ x _ ih=>Nat.lor x ih) xs
def yr (xs:List Nat):Nat:=@List.rec _ (λ_=>Nat) 0 (λ x r ih=>Nat.lor (Nat.land x (th r)) ih) xs
def ls (l:Nat)(vp:List (W × Nat)):Nat:=Nat.xor l (yr (kg (λ x=>g0 x.1 x.2) vp))
def ww (w:W)(p u:Nat):Nat := @Bool.rec (λ_=>Nat) p (@Bool.rec (λ_=>Nat) 1 (@Bool.rec (λ_=>Nat) 2 0 (Nat.beq (Nat.land u w.spN) 0)) (Nat.beq (Nat.land u w.sp0) 0)) (Nat.beq p 0)
def ei (l:Nat)(vp:List (W × Nat)):List (W × Nat) := (λ o=>kg (λ x=>(x.1,ww x.1 x.2 (Nat.land (g0 x.1 x.2) o))) vp) (ls l vp)
def kv (l:Nat)(vp:List (W × Nat)):Bool := (λ o=>!Nat.beq (th (kg (λ x=>g0 x.1 x.2) vp)) l || wl (λ x=>!Nat.beq (Nat.land (Nat.land (g0 x.1 x.2) o) x.1.sp0) 0 && !Nat.beq (Nat.land (Nat.land (g0 x.1 x.2) o) x.1.spN) 0) vp) (ls l vp)
def eg (o:Nat)(vp:List (W × Nat)):List Nat->Bool := @List.rec _ (λ_=>List Nat->Bool) (λ_=>false) (λ x _ ih m=>(λ u=>@Bool.rec (λ_=>Bool) ((λ f=>@Bool.rec (λ_=>Bool) (ih (f :: m)) true (m5 f m)) (Nat.add u AA)) (ih m) (Nat.beq u 0)) (Nat.land (g0 x.1 x.2) o)) vp
def ut (l:Nat)(n:Nat):List (W × Nat)->Bool := @Nat.rec (λ_=>List (W × Nat)->Bool) (λ vp=>kv l vp||eg (ls l vp) vp []) (λ_ ih vp=>kv l vp||ih (ei l vp)) n
def yt (d:Bool)(l:Nat)(v:List W)(b:Bool):Bool := @Bool.rec (λ_=>Bool) b (@Bool.rec (λ_=>Bool) b false (ut l 4 (kg (λ w=>(w,0)) v))) d
def yq (t l e:Nat)(v:List W)(F:Nat->Bool):Bool := (λ d=>(λ n=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (tp (j0 d (dn d l v) v))) (Nat.ble 6 n)) (Nat.beq (Nat.succ (Nat.succ (Nat.succ (Nat.succ n)))) e)) (@Bool.rec (λ_=>Bool) (F 0) ((λ o=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (rh (j0 d o v))) (Nat.ble 5 n)) false (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (gh tn (a7 o v)) (d&&a6 o v 4)) (@Bool.rec (λ_=>Bool) false (lk (a7 o v)) (a6 o v 4)) (Nat.beq t 1))) (dn d l v)) (Nat.ble 4 n)) (Nat.beq (Nat.succ (Nat.succ (Nat.succ n))) e)) (@Bool.rec (λ_=>Bool) (F 0) ((λ o=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (rg (j0 d o v))) (Nat.ble 4 n)) false (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) true false (ji tn (a7 o v) [])) (d&&a6 o v 3)) (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) true false (qt (a7 o v) [])) (a6 o v 3)) (Nat.beq t 1))) (dn d l v)) (Nat.ble 3 n)) (Nat.beq (Nat.succ (Nat.succ n)) e)) ((λ o=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (z6 d o v F) (@Bool.rec (λ_=>Bool) (yu o v (z6 d o v F)) false (n8 o v [])) (d&&a6 o v 1)) ((λ bs=>@List.rec _ (λ_=>Bool) (z6 true o v F) (λ_ t1 _=>@List.rec _ (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) false (n8 o v [])) (λ_ _ _=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 1) false (n8 o v [])) false (qr bs)) t1) bs) (a7 o v)) (Nat.beq t 1)) (dn d l v)) (Nat.beq (Nat.succ n) e)) ((λ o=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (yt d l v (F 0)) false (w7 d o v [])) false (d&&a6 o v 1)) (dn d l v)) (Nat.beq n e)) (j6 v)) (pos t)
def ga (t l e:Nat)(v:List W)(F:Nat->Bool):Bool := @Bool.rec (λ_=>Bool) false (yq t l e v F) (f5 (pos t) l e v)
def cp (d:Bool)(l:Nat)(f:Nat->Nat->List W->Bool)(m g e n z q:Nat)(v:List W):Bool := @Bool.rec (λ_=>Bool) (sb f l m g e n z q v) (qf (λ q z v=>cv true l v (f q z v)) l m g e n z q v v) d
def mv (F:Nat->Nat->Nat->List W->Bool)(l m g k t z:Nat)(v:List W)(y:Nat):Bool := (λ n=>@Bool.rec (λ_=>Bool) (xm t (λ s=>(λ v'=>cp (pos s) l (λ q z v=>ga s l (Nat.sub k s) v (λ y => @Bool.rec (λ_=>Bool) (xm s (λ s=>cp (pos s) l (λ q' z v=>ga s l (Nat.sub (Nat.sub k 1) s) v (λ y => s8 (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) (j6 v) z v (fk q q'))) m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) (j6 v) z (Nat.succ q) v)) true (s8 (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) (j6 v) z v (fi q)))) m g (Nat.sub (Nat.sub k s) y) n z 0 v') (frz v))) true (s8 (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v cu)) (j6 v)
def a5 (l m g:Nat)(fuel:Nat):Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->List W->Bool) (λ k t _ v=>f5 (pos t) l (k+1 - t) v) (λ_ ih k t z v=>@Bool.rec (λ_=>Bool) (ga t l (Nat.sub (Nat.succ k) t) v (λ y=>mv ih l m g k t z v y)) (f5 (pos t) l (k+1 - t) v) (Nat.ble (j6 v) 1)) fuel
def b7 (l m g K:Nat)(fuel:Nat):Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->List W->Bool) (λ k t _ v=>f5 (pos t) l (k+1 - t) v) (λ_ ih k t z v=>@Bool.rec (λ_=>Bool) (ga t l (Nat.sub (Nat.succ k) t) v (λ y => @Bool.rec (λ_=>Bool) (mv (a5 l m g K) l m g k t z v y) true (dz (k4 v) (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) (j6 v) z v kq))) (f5 (pos t) l (k+1 - t) v) (Nat.ble (j6 v) 1)) fuel
end core
lemma m6 (v:Y W):j6 v=v.length:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>show Nat.succ (j6 v)=_;rw[ih];rfl
lemma bR (c e t:J):(@Bool.rec (λ_=>J) e t c:J)=bif c then t else e:=by cases c<;>rfl
lemma z5 (n:ℕ)(f:ℕ->J):st n f=f n:=by cases n<;>rfl
lemma nl (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma no (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma nx (a b:ℕ):Nat.xor a b=a^^^b:=rfl
lemma qp (a b:ℕ):Nat.shiftRight a b=a >>> b:=rfl
lemma b5 (d:J)(l s i:ℕ):(sp d l s).testBit i=(l.testBit i&&b4 NN d s i):=by
 cases d<;>simp[sp,b4,nl,nx,qp,C7] <;>
  cases l.testBit i<;>cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma i8 (d:J)(l i:ℕ)(v:Y W):(cov d l v).testBit i=true ↔ ∃ w∈v,(sp d l w.s).testBit i=true:=by
 induction v with
 | nil=>simp[cov]
 | cons w v ih =>change(Nat.lor (sp d l w.s) (cov d l v)).testBit i=true ↔ _;simp[no,ih]
lemma jc (d:J)(l i:ℕ)(v:Y W) : ∀ a b,(u5 d l v a b).testBit i=false -> b.testBit i=false ∧ (∀ w∈v,¬ (a.testBit i=true∧(sp d l w.s).testBit i=true)) ∧ v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)):=by
 induction v with
 | nil=>intro a b h;exact⟨h,by simp,by simp⟩
 | cons w v ih =>
  intro a b h;change(u5 d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)))).testBit i=false at h;obtain⟨hb,ha,hp⟩:=ih _ _ h;simp only[no,nl,C8,A5,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at hb;refine⟨hb.1,?_,C1.2 ⟨λ w' hw' ⟨h1,h2⟩=>?_,hp⟩⟩
  · intro x hx ⟨hax,hsx⟩;simp only[A6] at hx
    rcases hx with rfl|hx
    · rcases hb.2 with h1|h1<;>simp_all
    · exact ha x hx ⟨by simp[no,hax],hsx⟩
  · exact ha w' hw' ⟨by simp[no,h1],h2⟩
lemma qm (d:J)(l i:ℕ)(v:Y W)(h:(ja d l v).testBit i=false) : v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
 (jc d l i v 0 0 h).2.2
def aj (v:List W)(S:Finset ℕ):Prop:=(v.map W.s).Nodup∧(v.map W.s).toFinset=S
lemma aj.mem {v:Y W}{S:I ℕ}(h:aj v S){x:ℕ}:x∈S ↔ ∃ w∈v,w.s=x:=by rw[<-h.2];simp
lemma aj.inj {v:Y W}{S:I ℕ}(h:aj v S){w f:W}(j:w∈v)(d:f∈v)(e:w.s=f.s):w=f :=
 List.inj_on_of_nodup_map h.1 j d e
lemma aj.card {v:Y W}{S:I ℕ}(h:aj v S):S.card=v.length:=by rw[<-h.2,List.toFinset_card_of_nodup h.1,F6]
lemma n7 {d:J}{l i:ℕ}{v:Y W}{S:I ℕ}(h:aj v S){w:W}(j:w∈v)(f:(Nat.land (sp d l w.s) (c9 d l v)).testBit i=true):l.testBit i=true∧Uq NN d S w.s i:=by
 simp only[nl,c9,nx,A5,B6,A8,b5] at f;obtain⟨⟨hl,hs⟩,ht⟩:=f;have ht:(ja d l v).testBit i=false:=by simpa[hl] using ht
 refine⟨hl,hs,λ c hc hne=>?_⟩;obtain⟨w',hw',rfl⟩:=h.mem.1 hc;have hp:=qm d l i v ht
 haveI:Std.Symm (λ w w':W=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
  ⟨λ a b h h'=>h h'.symm⟩
 have:=hp.forall j hw' (λ e=>hne (by rw[e]));simp only[b5,hl,hs,G9,true_and] at this;simpa using this
lemma du {r:Y W}{S:I ℕ}{d:J}{l:ℕ}(k:aj r S){w:W}(n:w∈r) : ∃ u p,ap d l (c9 d l r) w=u+AA ∧ (∀ i,u.testBit i=true->l.testBit i=true∧Uq NN d S w.s i∧w.s.testBit i=p):=by
 cases d
 · refine⟨Nat.land (sp false l w.s) (c9 false l r),true,rfl,λ i hi=>?_⟩;obtain⟨q1,q2⟩:=n7 k n (d:=false) hi;refine⟨q1,q2,?_⟩;simp only[nl,A5,b5,A8] at hi;have hs:=hi.1.2;revert hs;simp only[b4,cond_false];cases w.s.testBit i<;>simp
 · change ∃ u p,(@Bool.rec (λ_=>ℕ) (gp false l (c9 true l r) w) (gp true l (c9 true l r) w)
      (Nat.beq (Nat.land (sp false l w.s) (c9 true l r)) 0):ℕ)=u+AA∧_
   cases h0:Nat.beq (Nat.land (sp false l w.s) (c9 true l r)) 0
   · refine⟨Nat.land (sp false l w.s) (c9 true l r),true,rfl,λ i hi=>?_⟩;have e:=hi;simp only[nl,A5,b5,A8] at e
     obtain⟨q1,q2⟩:=n7 k n (d:=true) (by
      simp only[nl,A5,b5,A8]
      exact⟨⟨e.1.1,t9 _ e.1.2⟩,e.2⟩)
     refine⟨q1,q2,?_⟩;have hs:=e.1.2;revert hs;simp only[b4,cond_false];cases w.s.testBit i<;>simp
   · refine⟨Nat.land (sp true l w.s) (c9 true l r),false,rfl,λ i hi=>?_⟩;obtain⟨q1,q2⟩:=n7 k n (d:=true) hi;refine⟨q1,q2,?_⟩;have hz:Nat.land (sp false l w.s) (c9 true l r)=0:=A9 h0;by_contra hwt;have j:w.s.testBit i=true:=by cases h:w.s.testBit i<;>simp_all
     have e:=hi;simp only[nl,A5,b5,A8] at e
     have f:(Nat.land (sp false l w.s) (c9 true l r)).testBit i=true:=by simp only[nl,A5,b5,A8];refine⟨⟨e.1.1,?_⟩,e.2⟩;have hs:=e.1.2;revert hs;simp only[b4,cond_true,cond_false,j];cases w.s.testBit (NN+i)<;>simp
     rw[hz] at f;simp at f
def iv : List (ℕ × ℕ):=[(63,71),(71,75),(75,81),(81,92),(92,99),(99,106),(106,115),(115,122),(122,130),(130,141),(141,148),(148,155),(155,162),(162,167),(167,172),(172,179),(179,186),(186,195),(195,201),(201,212),(212,219),(219,229),(229,236),(236,248),(248,254),(254,265),(265,274),(274,287),(287,295),(295,305),(305,318),(318,330),(330,339),(339,351),(351,359),(359,369),(369,381)]
def ix : List (ℕ × ℕ):=[(381,396),(396,408),(408,421),(421,434),(434,449),(449,463),(463,476),(476,486),(486,500),(500,510),(510,520),(520,532),(532,541),(541,554),(554,562),(562,573),(573,581),(581,591),(591,604),(604,614),(614,625),(625,637),(637,647),(647,661),(661,669),(669,680),(680,689)]
def md (s:ℕ × ℕ):Bool:=decide (s.1< s.2)&&decide (AA % 2 ^ s.2+2 ^ (s.1+1)=2 ^ s.2+AA % 2 ^ s.1) && !AA.testBit s.1&&!AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k6 : iv.all md=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma k7 : ix.all md=true:=by decide +kernel
def bz (L:List (ℕ × ℕ)):ℕ:=L.foldr (λ s x=>2 ^ s.2|||x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vg : HX=bz iv:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vh : HY=bz ix:=by decide +kernel
lemma p5 {L:Y (ℕ × ℕ)}{h:ℕ}(d:(bz L).testBit h=true):∃ s∈L,s.2=h:=by
 induction L with
 | nil=>simp[bz] at d
 | cons s L ih =>
  change(2 ^ s.2|||bz L).testBit h=true at d;rw[C8,Nat.testBit_two_pow,E4] at d
  rcases d with d|d
  · exact⟨s,by simp,by simpa using d⟩
  · obtain⟨s',hs',e⟩:=ih d;exact⟨s',by simp[hs'],e⟩
lemma xu {u A p h:ℕ}(v:p< h)(n:A % 2 ^ h+2 ^ (p+1)=2 ^ h+A % 2 ^ p)(d:A.testBit h=false)(f:u.testBit h=false)(j:u.testBit p=false)(k:(u+A).testBit h=true) : ∃ i,p< i∧i< h∧u.testBit i=true:=by
 by_contra hno;push Not at hno
 have e1:u % 2 ^ h=u % 2 ^ p:=by
  apply A7;intro i;simp only[H9]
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
  rw[this,H2 _ e];simp
 have b1:(u / 2 ^ h).testBit 0=false:=by rw[<-f,K0];simp
 have b2:(A / 2 ^ h).testBit 0=false:=by rw[<-d,K0];simp
 rw[e2] at k;simp[Nat.testBit_zero] at k b1 b2;omega
def xr (L:List (ℕ × ℕ))(i j:ℕ):Prop:=∃ s∈L,s.1< i∧i< s.2∧s.1< j∧j< s.2
def bx (l s:ℕ):Prop:=(∀ i j,xr iv i j->l.testBit i=true->l.testBit j=true->s.testBit i=s.testBit j) ∧ (∀ i j,xr ix i j->l.testBit i=true->l.testBit j=true->s.testBit (NN+i)=s.testBit (NN+j))
lemma b9 {L:Y (ℕ × ℕ)}(e:L.all md=true){u:ℕ}(d:∀ i,u.testBit i=true->AA.testBit i=true){s:ℕ × ℕ}(f:s∈L)(hb:(u+AA).testBit s.2=true):∃ i,s.1< i∧i< s.2∧u.testBit i=true:=by
 have h:=E5.1 e s f;simp only[md,A8,F3,D5] at h;refine xu h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
 · by_contra hc;have:=d _ (by simpa using hc);rw[h.2] at this;simp at this
 · by_contra hc;have:=d _ (by simpa using hc);rw[h.1.2] at this;simp at this
lemma l0 (a b:ℕ):k9 a b=k9 b a:=by
 have h1:Nat.land (Nat.land a HX) b=Nat.land (Nat.land b HX) a:=by apply A7;intro i;simp only[nl,A5];cases a.testBit i<;>cases b.testBit i<;>cases HX.testBit i<;>rfl
 have h2:Nat.land a b=Nat.land b a:=F2 a b;simp only[k9,h1,h2]
lemma y5 {f e:ℕ}(h:k9 f e=true) : (∃ s∈iv,f.testBit s.2=true∧e.testBit s.2=true)∧(∃ s∈ix,f.testBit s.2=true∧e.testBit s.2=true):=by
 have d:∀ H,Nat.beq (Nat.land (Nat.land f e) H) 0=false->∃ i,f.testBit i=true∧e.testBit i=true∧H.testBit i=true:=by
  intro H hH;have n:(f&&&e&&&H)≠0:=λ h0=>by rw[nl,nl,h0] at hH;simp at hH
  obtain⟨i,hi⟩:=C5 n;simp at hi;exact⟨i,hi.1.1,hi.1.2,hi.2⟩
 have k:Nat.land (Nat.land f HX) e=Nat.land (Nat.land f e) HX:=by apply A7;intro i;simp only[nl,A5];cases f.testBit i<;>cases e.testBit i<;>cases HX.testBit i<;>rfl
 simp only[k9,k,bR] at h
 cases h1:Nat.beq (Nat.land (Nat.land f e) HX) 0 with
 | true=>rw[h1] at h;simp only[cond_true,G1] at h
 | false =>
  cases h2:Nat.beq (Nat.land (Nat.land f e) HY) 0 with
  | true=>rw[h1,h2] at h;simp only[cond_true,cond_false,G1] at h
  | false =>obtain⟨i,a1,a2,a3⟩:=d _ h1;obtain⟨j,b1,b2,b3⟩:=d _ h2;rw[vg] at a3;rw[vh] at b3;obtain⟨s,hs,rfl⟩:=p5 a3;obtain⟨s',hs',rfl⟩:=p5 b3;exact⟨⟨s,hs,a1,a2⟩,⟨s',hs',b1,b2⟩⟩
lemma v9 {f:ℕ}{m:Y ℕ}(h:∀ e∈m,k9 f e=false):m5 f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>change(@Bool.rec (λ_=>J) (m5 f m) true (k9 f e):J)=false;rw[bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
lemma Live.pos {m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):0< S.card:=by
 cases h with
 | stop=>simp
 | un=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
 | bi=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n:ℕ)(f:ℕ->ℕ):ℕ:=∑ j∈Finset.range n,f j*2 ^ (5*j)
lemma bq (n:ℕ)(f:ℕ->ℕ):pk (n+1) f=2 ^ (5*n)*f n+pk n f:=by rw[pk,Finset.sum_range_succ,<-pk];ring
lemma vt {n:ℕ}{f:ℕ->ℕ}(h:∀ j< n,f j< 32):pk n f< 2 ^ (5*n):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>have:=ih (λ j hj=>h j (by omega));have h2:=h n (by omega);rw[bq,show 5*(n+1)=5*n+5 by ring,pow_add];have:2 ^ (5*n)*f n≤ 2 ^ (5*n)*31:=Nat.mul_le_mul_left _ (by omega);omega
lemma ku (n:ℕ)(f g:ℕ->ℕ):pk n f+pk n g=pk n (λ j=>f j+g j):=by simp[pk,<-Finset.sum_add_distrib,add_mul]
lemma g9 {n:ℕ}{f g:ℕ->ℕ}(h:∀ j< n,f j=g j):pk n f=pk n g :=
 Finset.sum_congr rfl λ j hj=>by rw[h j (by simpa using hj)]
lemma p7 {n:ℕ}{f g:ℕ->ℕ}(h:∀ j< n,g j≤ f j):pk n f - pk n g=pk n (λ j=>f j - g j):=by
 have:pk n (λ j=>f j - g j)+pk n g=pk n f:=by rw[ku];exact g9 λ j hj=>Nat.sub_add_cancel (h j hj)
 omega
lemma ir {n:ℕ}{f:ℕ->ℕ}(h:∀ j< n,16≤ f j∧f j< 32) : pk n f&&&pk n (λ_=>16)=pk n (λ_=>16):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>
  have ih:=ih (λ j hj=>h j (by omega));have h1:pk n f< 2 ^ (5*n):=vt λ j hj=>(h j (by omega)).2;have h2:pk n (λ_=>16)< 2 ^ (5*n):=vt λ_ _=>by omega
  have h3:f n&&&16=16:=by
   obtain⟨a,b⟩:=h n (by omega);generalize f n=x at *
   interval_cases x<;>rfl
  rw[bq,bq];apply A7;intro i;rw[A5,H2 _ h1,H2 _ h2]
  split_ifs with hi
  · rw[<-A5,ih]
  · rw[<-A5,h3]
def cl (n x:ℕ):Prop:=∀ i,x.testBit i=true->i % 5=0∧i / 5< n
lemma vu {n:ℕ}:∀ {x:ℕ},cl n x->x=pk n (λ j=>(x.testBit (5*j)).toNat):=by
 induction n with
 | zero =>intro x h;simp only[pk,Finset.range_zero,Finset.sum_empty];apply A7;intro i;by_contra hc;have:=h i (by simpa using hc);omega
 | succ n ih =>
  intro x h
  have hm:cl n (x % 2 ^ (5*n)):=by intro i hi;simp only[H9,A8,F3] at hi;exact⟨(h i hi.2).1,by omega⟩
  have e:=ih hm
  have hd:x / 2 ^ (5*n)=(x.testBit (5*n)).toNat:=by
   apply A7;intro i;rw[K0]
   cases i with
   | zero=>cases hb:x.testBit (5*n)<;>simp[hb]
   | succ i =>
    have e1:x.testBit (i+1+5*n)=false:=by by_contra hc;have:=h _ (by simpa using hc);omega
    rw[e1]
    cases x.testBit (5*n)<;>simp[Nat.testBit_succ]
  rw[bq,<-hd]
  have e2:pk n (λ j=>(x.testBit (5*j)).toNat)=x % 2 ^ (5*n):=by
   conv_rhs=>rw[e]
   refine g9 λ j hj=>?_;rw[H9];simp[show 5*j< 5*n by omega]
  rw[e2];exact(Nat.div_add_mod x _).symm
lemma cm {n x y:ℕ}(d:cl n x):cl n (x&&&y):=λ i hi=>d i (by simp at hi;exact hi.1)
lemma ez {n x y:ℕ}(d:cl n x)(e:cl n y):cl n (x|||y):=λ i hi=>by
 simp at hi;exact hi.elim (d i) (e i)
def fl (w:W)(j:ℕ):ℕ:=(w.c.testBit (5*j)).toNat
lemma l7 (w:W)(j:ℕ):fl w j≤ 1:=by unfold fl;cases w.c.testBit (5*j)<;>simp
def cnt (v:List W)(j:ℕ):ℕ:=(v.map (λ w=>fl w j)).sum
lemma g7 (w:W)(v:Y W)(j:ℕ):cnt (w :: v) j=fl w j+cnt v j:=by simp[cnt]
lemma i7 {v d:Y W}(h:v.Perm d)(j:ℕ):cnt v j=cnt d j:=(h.map _).sum_eq
structure WOk (P:List ℕ) (w:W):Prop where
 pa:cl P.length w.a
 pb:cl P.length w.b
 ec:w.c=w.a|||w.b
 ca:∀ j< P.length,w.a.testBit (5*j)=true->w.s&&&P.getD j 0=0
 cb:∀ j< P.length,w.b.testBit (5*j)=true->w.s&&&P.getD j 0=P.getD j 0
lemma WOk.pc {P:Y ℕ}{w:W}(h:WOk P w):cl P.length w.c:=by rw[h.ec];exact ez h.pa h.pb
lemma WOk.cst {P:Y ℕ}{w:W}(h:WOk P w){j:ℕ}(e:j< P.length)(d:w.c.testBit (5*j)=true) : m0 (P.getD j 0) w.s:=by rw[h.ec,C8,E4] at d;exact d.elim (λ h1=>A3 (h.ca j e h1)) (λ h1=>A2 (h.cb j e h1))
def Cl (P:List ℕ)(T k:ℕ)(b:ℕ->ℕ)(u:ℕ)(S:Finset ℕ):Prop:=∀ j< P.length,∀ q,q+b j< k -> ¬ SolB (P.getD j 0) (T&&&P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure SpOk (l:ℕ) (w:W):Prop where
 ep:w.p=Nat.land w.s l
 eq:w.q=Nat.land (Nat.shiftRight w.s NN) l
 es0:w.sp0=sp false l w.s
 esN:w.spN=Nat.xor w.q (Nat.land w.p w.q)
lemma qc (l s a b c r:ℕ):SpOk l (rt l s a b c r):=by
 refine⟨rfl,rfl,?_,rfl⟩;apply A7;intro i;simp only[rt,b5,nl,nx,qp,B6,A5,C7]
 cases l.testBit i
 · simp
 · simp only[H0,G9,b4,B2]
   cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma fv {l:ℕ}{w:W}(h:SpOk l w)(d:J):qj d w=sp d l w.s:=by
 cases d
 · exact h.es0
 · apply A7;intro i;have e:=congrArg (λ n=>n.testBit i) h.es0;have f:=congrArg (λ n=>n.testBit i) h.esN;have j:=congrArg (λ n=>n.testBit i) h.ep;have k:=congrArg (λ n=>n.testBit i) h.eq;change(w.sp0|||w.spN).testBit i=(sp true l w.s).testBit i;simp only[C8,e,f,j,k,b5,nl,nx,qp,B6,A5,C7]
   cases l.testBit i
   · simp
   · simp only[H0,G9,b4,B2,B3]
     cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
lemma td {l m:ℕ}{w:W}(e:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true)(h:SpOk l w) : w.spN=sp false l (w.s^^^m):=by
 rw[h.esN,h.ep,h.eq];apply A7;intro i;simp only[nl,nx,qp,B6,A5,C7,b5]
 cases d:l.testBit i
 · simp
 · obtain⟨f,j⟩:=e i d;simp only[d,G9,H0,b4,B2,B6,f,j]
   cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
lemma jb {d:J}{l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : ∀ a b,dg d v a b=u5 d l v a b:=by
 induction v with
 | nil=>intro a b;rfl
 | cons w v ih =>intro a b;change dg d v (Nat.lor a (qj d w)) (Nat.lor b (Nat.land a (qj d w)))=u5 d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)));rw[fv (e w (by simp)),ih (λ u hu=>e u (by simp[hu]))]
lemma mg {d:J}{l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w):dn d l v=c9 d l v:=by unfold dn c9 ja;rw[jb e]
structure StOk (P:List ℕ) (T l k t z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:aj v S
 wok:∀ w∈v,WOk P w
 good:∀ w∈v,bx l w.s
 spok:∀ w∈v,SpOk l w
 bud:∃ b:ℕ->ℕ,(∀ j< P.length,b j≤ 15)∧Cl P T k b t S∧z=pk P.length (λ j=>16+b j - cnt v j)
structure Ctx (P:List ℕ) (l m g T:ℕ):Prop where
 lg:∀ i,l.testBit i=true->Lg NN m T i∧AA.testBit i=true
 hP:∀ j< P.length,P.getD j 0&&&m=P.getD j 0∧T&&&P.getD j 0≠0∧T&&&P.getD j 0≠P.getD j 0
 hg:g=pk P.length (λ_=>16)
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma u9 {k n t:ℕ}{v:Y W}{S:I ℕ}{b:ℕ->ℕ}(d:aj v S)(f:∀ w∈v,WOk P w)(u:Cl P T k b t S)(z:Min R m T n t S)(hk:n≤ k):∀ j< P.length,cnt v j≤ b j:=by
 intro j hj;obtain⟨p1,p2,p3⟩:=X.hP j hj;obtain⟨q,hq,hs⟩:=z.const p1 p2 p3;have h0:¬ q+b j< k:=λ h=>u j hj q h hs
 have:cnt v j≤ (S.filter (m0 (P.getD j 0))).card:=by
  have e:cnt v j=(v.filter (λ w=>w.c.testBit (5*j))).length:=by
   clear d f
   induction v with
   | nil=>rfl
   | cons w v ih =>
    rw[g7,ih,C9,fl]
    cases w.c.testBit (5*j)<;>simp;omega
  rw[e,<-F6 W.s,<-List.toFinset_card_of_nodup (d.1.sublist (E6.map _))];apply F9;intro x hx;simp only[F4,D2,C6] at hx;obtain⟨w,⟨h1,h2⟩,rfl⟩:=hx;rw[Finset.mem_filter];exact⟨d.mem.2 ⟨w,h1,rfl⟩,(f w h1).cst hj h2⟩
 omega
lemma rn {k f t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S)(n:Min R m T f t S)(h:f≤ k) : Nat.beq (Nat.land z g) g=true:=by
 obtain⟨b,hb,hc,hz⟩:=e.bud;have d:=u9 X e.rep e.wok hc n h;rw[nl,hz,X.hg,ir];· simp
 intro j hj;have:=hb j hj;have:=d j hj;omega
lemma e7 {f:ℕ->Y W->J}{z t k e:ℕ}{r:Y W}{S:I ℕ}{j:(Y W->J)->J}(d:∀ h,j h=h r)(v:StOk P T l k t z r S)(u:Min R m T e t S)(n:e≤ k)(h:b8 f g j z=false):f z r=false:=by simp only[b8,bR,z5,rn X v u n,cond_true,d] at h;exact h
end sound
lemma vv (x y:ℕ)(v:Y W):∀ h,rm x y v h=h (v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s y))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h
  change(@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (rm x y v (λ r=>h (w :: r)))
   (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x):J)=_
  rw[bR,bR,ih,ih,C9]
  cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>simp
lemma af (x:ℕ)(v:Y W):∀ h,be x v h=h (v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s x))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h;change(@Bool.rec (λ_=>J) (be x v (λ r=>h (w :: r))) (be x v h) (Nat.beq w.s x):J)=_;rw[bR,ih,ih,C9]
  cases Nat.beq w.s x<;>simp
lemma y7 (o:W)(v:Y W)(d:∀ w∈v,w.s≠o.s):∃ r:Y W,r.Perm (o :: v)∧∀ h,dk o v h=h r:=by
 induction v with
 | nil=>exact⟨[o],List.Perm.refl _,λ h=>rfl⟩
 | cons w v ih =>
  obtain⟨r,hp,hr⟩:=ih λ w' hw'=>d w' (by simp[hw'])
  have e:∀ h,dk o (w :: v) h=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else dk o v (λ r=>h (w :: r)):=by
   intro h
   change(@Bool.rec (λ_=>J) (dk o v (λ r=>h (w :: r)))
    (@Bool.rec (λ_=>J) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s):J)=_
   rw[bR,bR]
  cases hb:Nat.ble w.s o.s with
  | true =>refine⟨o :: w :: v,List.Perm.refl _,λ h=>?_⟩;have:Nat.beq o.s w.s=false:=D6.2 λ h=>d w (by simp) (A9 h).symm;rw[e,hb,this];rfl
  | false =>refine⟨w :: r,(List.Perm.cons w hp).trans (List.Perm.swap _ _ _),λ h=>?_⟩;rw[e,hb,hr];rfl
lemma d9 {v:Y W}(j:(v.map W.s).Nodup){a:W}(d:a∈v) : (a :: v.filter (λ w=>!Nat.beq w.s a.s)).Perm v:=by
 induction v with
 | nil=>simp at d
 | cons w v ih =>
  simp only[B7,D1,D2,not_exists,not_and] at j;have f:∀ x y:ℕ,x≠y->Nat.beq x y=false:=λ x y h=>D6.2 λ h'=>h (A9 h');simp only[A6] at d
  rcases d with rfl|d
  · have:v.filter (λ w=>!Nat.beq w.s a.s)=v:=by
     rw[List.filter_eq_self];intro w' hw';rw[f _ _ (j.1 w' hw')];rfl
    rw[C9,this];simp
  · rw[C9,f w.s a.s (λ e=>j.1 a d e.symm)];simp only[Bool.not_false,if_true];exact(List.Perm.swap _ _ _).trans ((ih j.2 d).cons w)
lemma tv {v:Y W}{x y:ℕ}:v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s y)) = (v.filter (λ w=>!Nat.beq w.s x)).filter (λ w=>!Nat.beq w.s y):=by rw[List.filter_filter];congr 1;funext w;cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>rfl
lemma bk {v:Y W}{x:ℕ}:v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s x))=v.filter (λ w=>!Nat.beq w.s x):=by congr 1;funext w;cases Nat.beq w.s x<;>rfl
inductive Shape (o a c:W) (v:List W):Bool->Bool->List W->Prop
 | ff {r}:(a :: c :: r).Perm (o :: v)->Shape o a c v false false r
 | tf {r}:(c :: r).Perm (o :: v)->Shape o a c v true false r
 | ft {r}:(a :: r).Perm (o :: v)->Shape o a c v false true r
 | tt {r}:r.Perm (o :: v)->Shape o a c v true true r
lemma Shape.cnt {o a c:W}{v r:Y W}{ka d:J}(h:Shape o a c v ka d r)(j:ℕ) : cnt r j+(bif ka then 0 else fl a j)+(bif d then 0 else fl c j)=fl o j+cnt v j:=by
 cases h with
 | ff h=>have:=i7 h j;simp only[g7] at this;simp;omega
 | tf h=>have:=i7 h j;simp only[g7] at this;simp;omega
 | ft h=>have:=i7 h j;simp only[g7] at this;simp;omega
 | tt h=>have:=i7 h j;simp only[g7] at this;simp;omega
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
lemma Shape.rep {o a c:W}{v r:Y W}{ka kc:J}(h:Shape o a c v ka kc r){S S':I ℕ}(hr:aj v S)(ha:a∈v)(hc:c∈v)(h0:a.s≠c.s)(ho:o.s∉S)(n:∀ x,x∈S' ↔ x=o.s∨(x∈S∧(x=a.s->ka=true)∧(x=c.s->kc=true))):aj r S':=by
 have d:((o :: v).map W.s).Nodup:=by simp only[B7,D1];refine⟨λ hm=>ho ?_,hr.1⟩;rw[<-hr.2];simpa using hm
 have f:∀ x,x∈v.map W.s ↔ x∈S:=λ x=>by rw[<-hr.2];simp
 have hm:∀ x,x∈(o :: v).map W.s ↔ x=o.s∨x∈S:=λ x=>by simp only[B7,A6,f]
 have u:=(f a.s).1 (B9 ha);have z:=(f c.s).1 (B9 hc);have j:a.s≠o.s:=λ e=>ho (e ▸ u);have k:c.s≠o.s:=λ e=>ho (e ▸ z)
 cases h with
 | ff h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[B7,D1,A6,not_or] at hn;refine⟨hn.2.2,J3 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[B7,A6] at hx;rw[F4,n];constructor
  · intro h1;have n1:x≠a.s:=λ e=>hn.1.2 (e ▸ h1);have n2:x≠c.s:=λ e=>hn.2.1 (e ▸ h1)
    rcases hx.1 (A2 (A2 h1)) with e|e
    · exact A3 e
    · exact A2 ⟨e,λ e=>absurd e n1,λ e=>absurd e n2⟩
  · rintro (e|⟨e,f1,f2⟩)
    · rcases hx.2 (A3 e) with e'|e'|e'
      · exact absurd (e'.symm.trans e) j
      · exact absurd (e'.symm.trans e) k
      · exact e'
    · rcases hx.2 (A2 e) with e'|e'|e'
      · exact absurd (f1 e') (by simp)
      · exact absurd (f2 e') (by simp)
      · exact e'
 | tf h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[B7,D1] at hn;refine⟨hn.2,J3 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[B7,A6] at hx;rw[F4,n];constructor
  · intro h1;have n2:x≠c.s:=λ e=>hn.1 (e ▸ h1)
    rcases hx.1 (A2 h1) with e|e
    · exact A3 e
    · exact A2 ⟨e,λ_=>rfl,λ e=>absurd e n2⟩
  · rintro (e|⟨e,f1,f2⟩)
    · exact(hx.2 (A3 e)).resolve_left λ e'=>k (e'.symm.trans e)
    · exact(hx.2 (A2 e)).resolve_left λ e'=>by simpa using f2 e'
 | ft h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[B7,D1] at hn;refine⟨hn.2,J3 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[B7,A6] at hx;rw[F4,n];constructor
  · intro h1;have n2:x≠a.s:=λ e=>hn.1 (e ▸ h1)
    rcases hx.1 (A2 h1) with e|e
    · exact A3 e
    · exact A2 ⟨e,λ e=>absurd e n2,λ_=>rfl⟩
  · rintro (e|⟨e,f1,f2⟩)
    · exact(hx.2 (A3 e)).resolve_left λ e'=>j (e'.symm.trans e)
    · exact(hx.2 (A2 e)).resolve_left λ e'=>by simpa using f1 e'
 | tt h =>have hn:=(h.map W.s).nodup_iff.2 d;refine⟨hn,J3 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;rw[F4,n,hx];simp
lemma eh {o a c:W}{v r:Y W}(z:∀ w∈v,w.s≠o.s)(e:r.Perm (o :: v))(hv:(v.map W.s).Nodup)(n:a∈v)(u:c∈v)(k:a.s≠c.s) : Shape o a c v false false (r.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s c.s))) ∧ Shape o a c v true false (r.filter (λ w=>!(Nat.beq w.s c.s||Nat.beq w.s c.s))) ∧ Shape o a c v false true (r.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s)))∧Shape o a c v true true r:=by
 have d:(r.map W.s).Nodup:=by refine(e.map W.s).nodup_iff.2 ?_;simp only[B7,D1,D2,not_exists,not_and];exact⟨λ w hw=>z w hw,hv⟩
 have f:a∈r:=e.symm.subset (by simp[n]);have j:c∈r:=e.symm.subset (by simp[u]);refine⟨.ff ?_,.tf ?_,.ft ?_,.tt e⟩
 · rw[tv];have h1:=d9 d f
   have h2:c∈r.filter (λ w=>!Nat.beq w.s a.s):=by rw[C6];refine⟨j,?_⟩;rw[D6.2 λ h=>k (A9 h).symm];rfl
   exact((d9 (d.sublist (E6.map _)) h2).cons a).trans (h1.trans e)
 · rw[bk];exact(d9 d j).trans e
 · rw[bk];exact(d9 d f).trans e
lemma lm {v:Y W}{a c:W}(f:a∈v)(k:c∈v)(e:(v.map W.s).Nodup)(d:a.s≠c.s)(j:ℕ) : fl a j+fl c j≤ cnt v j:=by
 have h1:=i7 (d9 e f) j
 have h2:c∈v.filter (λ w=>!Nat.beq w.s a.s):=by rw[C6];refine⟨k,?_⟩;rw[D6.2 λ h=>d (A9 h).symm];rfl
 have h3:=i7 (d9 (e.sublist (E6.map _)) h2) j;simp only[g7] at h1 h3;omega
lemma ll {v:Y W}{a:W}(d:a∈v)(e:(v.map W.s).Nodup)(j:ℕ):fl a j≤ cnt v j:=by have h1:=i7 (d9 e d) j;simp only[g7] at h1;omega
def fd (nr:ℕ)(d:Bool)(a c:W):W := bif d then (λ p q=>(λ pq=>⟨a.s|||c.s,a.a&&&c.a,a.b|||c.b,(a.a&&&c.a)|||(a.b|||c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq⟩) (Nat.land p q)) (Nat.lor a.p c.p) (Nat.lor a.q c.q) else (λ p q=>(λ pq=>⟨a.s&&&c.s,a.a|||c.a,a.b&&&c.b,(a.a|||c.a)|||(a.b&&&c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq⟩) (Nat.land p q)) (Nat.land a.p c.p) (Nat.land a.q c.q)
def c8 (d:Bool)(a c:W):W:=fd 0 d a c
lemma cq (e:ℕ)(d:J)(a c:W):(fd e d a c).s=op d a.s c.s:=by cases d<;>rfl
lemma se {l:ℕ}{a c:W}(d:J)(f:SpOk l a)(h:SpOk l c):SpOk l (c8 d a c):=by
 have ep:(c8 d a c).p=Nat.land (c8 d a c).s l:=by cases d<;>(apply A7;intro i;simp only[c8,fd,B2,B3,nl,no,A5,C8,f.ep,h.ep];cases a.s.testBit i<;>cases c.s.testBit i<;>cases l.testBit i<;>rfl)
 have eq:(c8 d a c).q=Nat.land (Nat.shiftRight (c8 d a c).s NN) l:=by cases d<;>(apply A7;intro i;simp only[c8,fd,B2,B3,nl,no,qp,A5,C8,C7,f.eq,h.eq];cases a.s.testBit (NN+i)<;>cases c.s.testBit (NN+i)<;>cases l.testBit i<;>rfl)
 refine⟨ep,eq,?_,by cases d<;>rfl⟩
 have e:(c8 d a c).sp0=Nat.xor (c8 d a c).p (Nat.land (c8 d a c).p (c8 d a c).q):=by cases d<;>rfl
 rw[e,ep,eq];apply A7;intro i;simp only[nl,nx,qp,b5,B6,A5,C7]
 cases l.testBit i
 · simp
 · simp only[H0,G9,b4,B2]
   cases (c8 d a c).s.testBit i<;>cases (c8 d a c).s.testBit (NN+i)<;>rfl
lemma m4 (d:J)(a c:W):(c8 d a c).s=op d a.s c.s:=cq 0 d a c
lemma ur {P:Y ℕ}{a c:W}(k:ℕ)(d:J)(e:WOk P a)(f:WOk P c):WOk P (fd k d a c):=by
 cases d
 · refine⟨ez e.pa f.pa,cm e.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   · have h:(a.a|||c.a).testBit (5*j)=true:=h;rw[C8,E4] at h;rw[cq k,u7]
     rcases h with h|h
     · rw[e.ca j hj h];simp[op]
     · rw[f.ca j hj h];simp[op]
   · have h:(a.b&&&c.b).testBit (5*j)=true:=h;rw[A5,A8] at h;rw[cq k,u7,e.cb j hj h.1,f.cb j hj h.2,bp]
 · refine⟨cm e.pa,ez e.pb f.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   · have h:(a.a&&&c.a).testBit (5*j)=true:=h;rw[A5,A8] at h;rw[cq k,u7,e.ca j hj h.1,f.ca j hj h.2,bp]
   · have h:(a.b|||c.b).testBit (5*j)=true:=h;rw[C8,E4] at h;rw[cq k,u7]
     rcases h with h|h
     · rw[e.cb j hj h];apply A7;intro i;simp[op]
     · rw[f.cb j hj h];apply A7;intro i;simp[op]
lemma wu {P:Y ℕ}{a c:W}(d:J)(e:WOk P a)(f:WOk P c):WOk P (c8 d a c):=ur 0 d e f
lemma us {l x y:ℕ}(d:J)(e:bx l x)(f:bx l y):bx l (op d x y):=by
 refine⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
 · rw[a9,a9,e.1 i j h h1 h2,f.1 i j h h1 h2]
 · rw[a9,a9,e.2 i j h h1 h2,f.2 i j h h1 h2]
lemma wf {P:Y ℕ}{a c:W}(d:WOk P a):a.c&&&c.c=pk P.length (λ j=>fl a j*fl c j):=by rw[vu (cm (y:=c.c) d.pc)];refine g9 λ j _=>?_;rw[A5];unfold fl;cases a.c.testBit (5*j)<;>cases c.c.testBit (5*j)<;>rfl
lemma an {P:Y ℕ}{a:W}(d:WOk P a):a.c=pk P.length (fl a):=vu d.pc
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma u6 {k k' t z:ℕ}{v r:Y W}{S S':I ℕ}{f:J}{a c:W}{ka kc:J}(n:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hb:Bi R f a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(a2:ka=decide (a.s∈S'))(a3:kc=decide (c.s∈S'))(h1:Shape (c8 f a c) a c v ka kc r) : StOk P T l k t (z+(a.c&&&c.c) - (c8 f a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧ (∀ da dc:J,(da=false->ka=true)->(dc=false->kc=true) -> Nat.beq (Nat.land (z+(a.c&&&c.c) - (c8 f a c).c - (bif da then 0 else a.c) - (bif dc then 0 else c.c)) g) g=true):=by
 obtain⟨b,h0,h8,hz⟩:=n.bud;have a4:=u9 X n.rep n.wok h8 hm (by omega);have h7:a.s≠c.s:=hb.1;have b2:=hb.fresh hl hm.2;have a1:(c8 f a c).s∉S:=by rw[m4];exact λ h=>b2 (a8 _ _ (by simpa using h))
 have wa:=n.wok a ha;have wc:=n.wok c hc;have wo:=wu f wa wc
 have h5:aj r S':=by
  refine h1.rep n.rep ha hc h7 a1 λ x=>?_;obtain⟨_,U,e1,e2,_⟩:=hb;rw[m4] at a1⊢
  rw[e2,A4];constructor
  · rintro (h|h)
    · exact A3 h
    · refine A2 ⟨by rw[e1];simp[h],?_,?_⟩
      · rintro rfl;rw[a2,e2];simp[h]
      · rintro rfl;rw[a3,e2];simp[h]
  · rintro (h|⟨h,f1,f2⟩)
    · exact A3 h
    · rw[e1] at h;simp only[A4] at h
      rcases h with h|h|h
      · have:=f1 h;rw[a2,F3,e2,A4] at this;rw[h];exact this
      · have:=f2 h;rw[a3,F3,e2,A4] at this;rw[h];exact this
      · exact A2 h
 have h6:∀ w∈r,WOk P w:=λ w hw=>(h1.mem hw).elim (λ e=>e ▸ wo) (n.wok w)
 have h9:∀ w∈r,bx l w.s:=λ w hw=>by
  rcases h1.mem hw with rfl|h
  · rw[m4];exact us _ (n.good a ha) (n.good c hc)
  · exact n.good w h
 let b':ℕ->ℕ:=λ j=>b j - max (fl a j) (fl c j)
 have h3:Cl P T k b' t S':=by
  intro j hj q hq hsol;have c0:=a4 j hj;have h2:=lm ha hc n.rep.1 h7 j;simp only[b'] at hq
  by_cases d:a.c.testBit (5*j)=true∨c.c.testBit (5*j)=true
  · refine h8 j hj q ?_ (hb.kill (d.imp (wa.cst hj) (wc.cst hj)) hsol)
    have:1≤ max (fl a j) (fl c j):=by rcases d with h|h<;>simp[fl,h]
    have:=l7 a j;have:=l7 c j;omega
  · push Not at d;refine h8 j hj (q+1) ?_ (hb.im hsol);have e1:fl a j=0:=by simp[fl,d.1]
    have e2:fl c j=0:=by simp[fl,d.2]
    rw[e1,e2] at hq;simp at hq;omega
 have b0:=hb.min hl hm.2;have h4:=u9 X h5 h6 h3 b0 hk
 have u:∀ j< P.length,1≤ 16+b j - cnt v j+fl a j*fl c j∧fl (c8 f a c) j≤ 1 ∧
   16≤ 16+b j - cnt v j+fl a j*fl c j - fl (c8 f a c) j∧16+b j - cnt v j+fl a j*fl c j - fl (c8 f a c) j< 32 ∧
   16+b j - cnt v j+fl a j*fl c j - fl (c8 f a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0)=16+b' j - cnt r j:=by
  intro j hj;have q1:=a4 j hj;have q2:=h4 j hj;have q3:=lm ha hc n.rep.1 h7 j;have q4:=h0 j hj;have q5:=h1.cnt j;have q6:=l7 a j;have q7:=l7 c j;have q8:=l7 (c8 f a c) j;simp only[b'] at q2⊢
  generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (c8 f a c) j=fo at *
  interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5⊢<;>omega
 have e1:z+(a.c&&&c.c) - (c8 f a c).c=pk P.length (λ j=>16+b j - cnt v j+fl a j*fl c j - fl (c8 f a c) j):=by rw[hz,wf wa,an wo,ku,p7];intro j hj;have:=u j hj;omega
 have q0:∀ w∈r,SpOk l w:=λ w hw=>by
  rcases h1.mem hw with rfl|hw;exact se f (n.spok a ha) (n.spok c hc);exact n.spok w hw
 refine⟨⟨h5,h6,h9,q0,b',λ j hj=>?_,h3,?_⟩,?_⟩
 · have:=h0 j hj;simp only[b'];omega
 · rw[e1]
   have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):=by
    cases ka
    · simp[pk]
    · exact an wa
   have ec:(bif kc then c.c else 0)=pk P.length (λ j=>bif kc then fl c j else 0):=by
    cases kc
    · simp[pk]
    · exact an wc
   have b1:∀ j,(bif ka then fl a j else 0)≤ 1:=λ j=>by cases ka<;>simp[l7]
   have b3:∀ j,(bif kc then fl c j else 0)≤ 1:=λ j=>by cases kc<;>simp[l7]
   rw[ea,ec,p7,p7]
   · exact g9 λ j hj=>(u j hj).2.2.2.2
   · intro j hj;have:=u j hj;have:=b1 j;have:=b3 j;omega
   · intro j hj;have:=u j hj;have:=b1 j;omega
 · intro da dc hda hdc;have e2:(bif da then 0 else a.c)=pk P.length (λ j=>bif da then 0 else fl a j):=by cases da with|false=>exact an wa|true=>simp[pk]
   have e3:(bif dc then 0 else c.c)=pk P.length (λ j=>bif dc then 0 else fl c j):=by cases dc with|false=>exact an wc|true=>simp[pk]
   rw[e1,e2,e3,p7,p7,nl,X.hg,ir];· simp
   · intro j hj;have q2:=h4 j hj;have q4:=h0 j hj;have q6:=l7 a j;have q7:=l7 c j;have hn:=u j hj;simp only[b'] at q2 hn
     cases da<;>cases dc<;>cases ka<;>cases kc<;>simp at hda hdc hn⊢<;>omega
   · intro j hj;have:=u j hj;have:=l7 a j;have:=l7 c j;cases da<;>cases dc<;>simp<;>omega
   · intro j hj;have:=u j hj;have:=l7 a j;cases da<;>simp<;>omega
lemma bh {k' t:ℕ}{v:Y W}{S S':I ℕ}{f:J}{a c:W}{i:ℕ}(hr:aj v S)(hb:Bi R f a.s c.s S S')(hl:Live R m T k' t S')(u:a∈v)(z:a.s∉S')(hu:(Nat.land (sp (pos' t) l a.s) (c9 (pos' t) l v)).testBit i=true) : bif f then c.s.testBit (NN+i)=false else c.s.testBit i=true:=by
 obtain⟨n,u1,u2⟩:=n7 hr u hu;obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i n;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;have j:c.s≠a.s:=hb.1.symm;have d:=hb.sub.2.2 hw;rw[A4] at d
 have hg:b4 NN (pos' t) (op f a.s c.s) i=true:=by
  rcases d with rfl|h
  · exact hs
  · have:=u2 w h (λ e=>z (e ▸ hw));rw[this] at hs;simp at hs
 have k:=u2 c.s hb.sub.2.1 j;revert hg k u1;unfold b4;simp only[a9]
 cases pos' t<;>cases f<;>cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>cases c.s.testBit i <;>
  cases c.s.testBit (NN+i)<;>simp
end sound
def ab (d:Bool)(l o:ℕ)(w:W):X:=⟨w,w.s,w.p,w.q,Nat.land (sp d l w.s) o⟩
lemma qd {d:J}{l o:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : ya d l o v=v.map (ab d l o):=by
 induction v with
 | nil=>rfl
 | cons w t ih =>change ⟨w,w.s,w.p,w.q,Nat.land (qj d w) o⟩ :: ya d l o t=ab d l o w :: t.map (ab d l o);rw[ih (λ u hu=>e u (by simp[hu])),fv (e w (by simp))];rfl
lemma rv {d:J}{l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : ya d l (dn d l v) v=v.map (ab d l (c9 d l v)):=by rw[mg e];exact qd e
lemma mr {l o:ℕ}{w:W}(e:SpOk l w)(f:Nat.beq (Nat.land w.sp0 o) 0=true) : Nat.add (Nat.land w.spN o) AA=ap true l o w:=by
 have d:Nat.land (sp false l w.s) o=0:=by rw[<-e.es0];exact A9 f
 unfold ap;dsimp only;rw[d,E3];dsimp only;unfold gp;congr 1;rw[<-fv e true];apply A7;intro i;have b0:=congrArg (λ n=>n.testBit i) d;rw[<-e.es0] at b0;simp only[qj,nl,no,A5,C8,H7] at b0⊢
 cases h:w.sp0.testBit i<;>cases j:w.spN.testBit i<;>cases ho:o.testBit i<;>simp_all
lemma aq {d:J}{l o:ℕ}{v:Y W}(f:∀ w∈v,SpOk l w) : j0 d o v=(v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0))).map (λ w=>ap d l o w):=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  have hw:=f w (by simp);have e:=ih (λ u hu=>f u (by simp[hu]))
  change @Bool.rec (λ_=>Y Nat) (Nat.add (Nat.land w.sp0 o) AA :: j0 d o v)
   (@Bool.rec (λ_=>Y Nat) (j0 d o v)
    (@Bool.rec (λ_=>Y Nat) (Nat.add (Nat.land w.spN o) AA :: j0 d o v) (j0 d o v) (Nat.beq (Nat.land w.spN o) 0)) d)
   (Nat.beq (Nat.land w.sp0 o) 0)=_
  rw[e]
  cases h0:Nat.beq (Nat.land w.sp0 o) 0 with
  | false =>simp only[C9,h0,Bool.not_false,Bool.true_or,B3,B7];congr 1;dsimp only;unfold ap;dsimp only;rw[<-hw.es0,h0];cases d<;>rfl
  | true =>
   cases d with
   | false=>simp only[C9,h0,J8,Bool.false_and,Bool.or_self,B2];rfl
   | true =>
    cases h1:Nat.beq (Nat.land w.spN o) 0 with
    | true=>simp only[C9,h0,h1,J8,Bool.and_false,Bool.or_self,B2];rfl
    | false =>simp only[C9,h0,h1,J8,Bool.not_false,G9,Bool.false_or,B3,B7];congr 1;exact mr hw h0
lemma fu {d:J}{l o:ℕ}{v:Y W}{m:Y ℕ}(k:∀ w∈v,SpOk l w)(h:v.Pairwise (λ a b=>k9 (gp d l o b) (gp d l o a)=false))(j:∀ f∈m,∀ w∈v,k9 f (gp d l o w)=false) : w7 d o v m=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[C1] at h;have hw:=k w (by simp);have e:∀ u∈v,SpOk l u:=λ u hu=>k u (by simp[hu])
  change @Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J) (w7 d o v (Nat.add (Nat.land (qj d w) o) AA :: m)) true (m5 (Nat.add (Nat.land (qj d w) o) AA) m))
   (w7 d o v m) (Nat.beq (Nat.land (qj d w) o) 0)=false
  cases hu:Nat.beq (Nat.land (qj d w) o) 0 with
  | true=>exact ih e h.2 (λ f hf u hu'=>j f hf u (by simp[hu']))
  | false =>
   have ef:Nat.add (Nat.land (qj d w) o) AA=gp d l o w:=by rw[fv hw];rfl
   rw[ef,v9 (λ f hf=>by rw[l0];exact j f hf w (by simp))]
   exact ih e h.2 (λ f hf u hu'=>by
    simp only[A6] at hf
    rcases hf with rfl|hf
    · rw[l0];exact h.1 u hu'
    · exact j f hf u (by simp[hu']))
lemma cj {f:ℕ}{m:Y ℕ}(h:m5 f m=true):∃ e∈m,k9 f e=true:=by
 induction m with
 | nil=>simp[m5] at h
 | cons e m ih =>
  change(@Bool.rec (λ_=>J) (m5 f m) true (k9 f e):J)=true at h
  cases h1:k9 f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
lemma ew {d:Y ℕ}(h:w3 d=false):d≠[]:=by cases d<;>simp[w3] at h⊢
lemma r4 {d:Y ℕ}(h:g3 d=false):2≤ d.length:=by rcases d with _|⟨_,_|_⟩<;>simp[g3,w3] at h⊢
lemma er (x y:Y ℕ):ld x y=x++y:=by induction x with|nil=>rfl|cons a r ih=>change a :: ld r y=a :: (r++y);rw[ih]
def bw (F0:W->ℕ)(col:ℕ->ℕ)(c:Cm)(A B:List W):Prop := c.a=A.map F0∧c.b=B.map F0 ∧ (∃ κ:ℕ,κ≤ 1∧(∀ u∈A,col u.s=κ)∧(∀ u∈B,col u.s=1 - κ)) ∧ (B=[]->A.length=1) ∧ (B≠[]->(∀ u∈A,∃ v∈B,k9 (F0 u) (F0 v)=true)∧(∀ v∈B,∃ u∈A,k9 (F0 u) (F0 v)=true))
def bv (F0:W->ℕ)(r:List W)(col:ℕ->ℕ)(cs:List Cm):Prop := ∃ ws:List (List W × List W), List.Forall₂ (λ c p=>bw F0 col c p.1 p.2) cs ws ∧ (ws.flatMap (λ p=>p.1++p.2)).Nodup ∧ (∀ w∈ws.flatMap (λ p=>p.1++p.2),w∈r)
lemma gz {F0:W->ℕ}{r:Y W}{col:ℕ->ℕ}{w:W}(c0:col w.s≤ 1)(a3:∀ w'∈r,k9 (F0 w) (F0 w')=true->col w.s≠col w'.s) : ∀ (cs:Y Cm) (S O:Y ℕ) (Q:Y Cm) (A0 B0:Y W) (wsC wsQ:Y (Y W × Y W)), List.Forall₂ (λ c p=>bw F0 col c p.1 p.2) cs wsC -> List.Forall₂ (λ c p=>bw F0 col c p.1 p.2) Q wsQ -> S=A0.map F0->O=B0.map F0 -> (∀ u∈A0,col u.s=col w.s)->(∀ u∈B0,col u.s=1 - col w.s) -> w∈A0->(B0=[]->A0=[w]) -> (B0≠[]->(∀ u∈A0,∃ v∈B0,k9 (F0 u) (F0 v)=true)∧(∀ v∈B0,∃ u∈A0,k9 (F0 u) (F0 v)=true)) -> (A0++B0++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup -> (∀ u∈A0++B0,u∈w :: r) -> (∀ u∈wsC.flatMap (λ p=>p.1++p.2),u∈r) -> (∀ u∈wsQ.flatMap (λ p=>p.1++p.2),u∈r) -> ∃ cs',bv F0 (w :: r) col cs'∧∀ k,w4 k (F0 w) cs S O Q=k cs':=by
 classical
 intro cs;induction cs with
 | nil =>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW
  refine⟨⟨S,O⟩ :: Q,⟨(A0,B0) :: wsQ,List.Forall₂.cons ⟨hS,hO,⟨col w.s,c0,hAc,hBc⟩,λ h=>by rw[hB0eq h];rfl,hAB⟩ hqW,?_,?_⟩,λ k=>rfl⟩
  · simpa[D0,J0] using hnd
  · intro u hu;simp only[D0,C3] at hu
    rcases hu with (h|h)|h
    · exact hABr u (by simp[h])
    · exact hABr u (by simp[h])
    · exact D3 _ (hQr u h)
 | cons c cs ih =>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW with
  | cons hc0 hcsW =>
   rename_i p0 wsC
   rcases p0 with ⟨Ca,Cb⟩
   obtain⟨q4,q5,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩:=hc0;have h4:∀ u∈Ca,u∈r:=λ u hu=>hCr u (by simp[D0,hu]);have n:∀ u∈Cb,u∈r:=λ u hu=>hCr u (by simp[D0,hu])
   have q3:m5 (F0 w) c.a=true->∃ (k1:ℕ),∃ u0∈Ca,k9 (F0 w) (F0 u0)=true:=by intro h;rw[q4] at h;obtain⟨e,he,q0⟩:=cj h;obtain⟨u0,f,rfl⟩:=D2.1 he;exact⟨col u0.s,u0,f,q0⟩
   have h3:m5 (F0 w) c.b=true->∃ (k2:ℕ),∃ u0∈Cb,k9 (F0 w) (F0 u0)=true:=by intro h;rw[q5] at h;obtain⟨e,he,q0⟩:=cj h;obtain⟨u0,f,rfl⟩:=D2.1 he;exact⟨col u0.s,u0,f,q0⟩
   have h0:∀ k,w4 k (F0 w) (c :: cs) S O Q =
     @Bool.rec (λ_=>Nat)
      (@Bool.rec (λ_=>Nat) (w4 k (F0 w) cs S O (c :: Q)) (w4 k (F0 w) cs (ld c.a S) (ld c.b O) Q) (m5 (F0 w) c.b))
      (@Bool.rec (λ_=>Nat) (w4 k (F0 w) cs (ld c.b S) (ld c.a O) Q) 0 (m5 (F0 w) c.b)) (m5 (F0 w) c.a):=λ_=>rfl
   set d:=wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2);have q1:(A0++B0++Ca++Cb++d).Nodup:=by simpa[d,D0,J0] using hnd
   cases h1:m5 (F0 w) c.a with
   | true =>
    obtain⟨k1,u0,f,j⟩:=q3 h1;have hκne:col w.s≠κ:=by have:=a3 u0 (h4 u0 f) j;rwa[hκa u0 f] at this
    cases h2:m5 (F0 w) c.b with
    | true =>obtain⟨k2,u1,b1,b2⟩:=h3 h2;have:=a3 u1 (n u1 b1) b2;rw[hκb u1 b1] at this;omega
    | false =>
     have q6:(A0++B0++Ca++Cb++d).Perm ((Cb++A0)++(Ca++B0)++d):=by
      have p1:(A0++B0++Ca++Cb).Perm ((Cb++A0)++(Ca++B0)):=by rw[K2];intro x;simp[List.count_append];omega
      exact p1.append_right d
     have z:((Cb++A0)++(Ca++B0)++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q6.nodup_iff.1 q1;simpa[d,J0] using this
     obtain⟨cs',q2,h9⟩:=ih (ld c.b S) (ld c.a O) Q (Cb++A0) (Ca++B0) wsC wsQ hcsW hqW
      (by rw[er,q5,hS,J4]) (by rw[er,q4,hO,J4])
      (λ u hu=>by simp only[C3] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only[C3] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hBc u hu)
      (by simp[hwA])
      (λ hnil=>absurd (E8 B0 f) (by rw[hnil];simp))
      (λ_=>⟨λ u hu=>by
        simp only[C3] at hu
        rcases hu with hu|hu
        · obtain⟨v,hv,h6⟩:=(hCab (J5 hu)).2 u hu;exact⟨v,by simp[hv],by rwa[l0]⟩
        · by_cases h7:B0=[]
          · have a2:u=w:=by rw[hB0eq h7] at hu;simpa using hu
            exact⟨u0,by simp[f],a2 ▸ j⟩
          · obtain⟨v,hv,h6⟩:=(hAB h7).1 u hu;exact⟨v,by simp[hv],h6⟩,
       λ v hv=>by
        simp only[C3] at hv
        rcases hv with hv|hv
        · by_cases a4:Cb=[]
          · have a1:=hCb0 a4
            rcases Ca with _|⟨x,_|_⟩
            · simp at a1
            · have b3:v=x:=by simpa using hv
              have b0:u0=x:=by simpa using f
              exact⟨w,by simp[hwA],by rw[b3,<-b0];exact j⟩
            · simp at a1
          · obtain⟨u,hu,h5⟩:=(hCab a4).1 v hv;exact⟨u,by simp[hu],by rwa[l0]⟩
        · obtain⟨u,hu,h5⟩:=(hAB (J5 hv)).2 v hv
          exact⟨u,by simp[hu],h5⟩⟩)
      z
      (λ u hu=>by simp only[C3] at hu;rcases hu with (h|h)|(h|h);exact D3 _ (n u h);exact hABr u (by simp[h]);exact D3 _ (h4 u h);exact hABr u (by simp[h]))
      (λ u hu=>hCr u (by simp[D0,hu])) hQr
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
   | false =>
    cases h2:m5 (F0 w) c.b with
    | true =>
     obtain⟨k2,u0,f,j⟩:=h3 h2;have h8:Cb≠[]:=J5 f;have hκeq:col w.s=κ:=by have:=a3 u0 (n u0 f) j;rw[hκb u0 f] at this;omega
     have q7:(A0++B0++Ca++Cb++d).Perm ((Ca++A0)++(Cb++B0)++d):=by
      have p2:(A0++B0++Ca++Cb).Perm ((Ca++A0)++(Cb++B0)):=by rw[K2];intro x;simp[List.count_append];omega
      exact p2.append_right d
     have z:((Ca++A0)++(Cb++B0)++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q7.nodup_iff.1 q1;simpa[d,J0] using this
     obtain⟨cs',q2,h9⟩:=ih (ld c.a S) (ld c.b O) Q (Ca++A0) (Cb++B0) wsC wsQ hcsW hqW
      (by rw[er,q4,hS,J4]) (by rw[er,q5,hO,J4])
      (λ u hu=>by simp only[C3] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only[C3] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hBc u hu)
      (by simp[hwA])
      (λ hnil=>absurd (E8 B0 f) (by rw[hnil];simp))
      (λ_=>⟨λ u hu=>by
        simp only[C3] at hu
        rcases hu with hu|hu
        · obtain⟨v,hv,h6⟩:=(hCab h8).1 u hu;exact⟨v,by simp[hv],h6⟩
        · by_cases h7:B0=[]
          · have a2:u=w:=by rw[hB0eq h7] at hu;simpa using hu
            exact⟨u0,by simp[f],a2 ▸ j⟩
          · obtain⟨v,hv,h6⟩:=(hAB h7).1 u hu;exact⟨v,by simp[hv],h6⟩,
       λ v hv=>by
        simp only[C3] at hv
        rcases hv with hv|hv
        · obtain⟨u,hu,h5⟩:=(hCab h8).2 v hv;exact⟨u,by simp[hu],h5⟩
        · obtain⟨u,hu,h5⟩:=(hAB (J5 hv)).2 v hv;exact⟨u,by simp[hu],h5⟩⟩)
      z
      (λ u hu=>by simp only[C3] at hu;rcases hu with (h|h)|(h|h);exact D3 _ (h4 u h);exact hABr u (by simp[h]);exact D3 _ (n u h);exact hABr u (by simp[h]))
      (λ u hu=>hCr u (by simp[D0,hu])) hQr
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
    | false =>
     have q8:(A0++B0++Ca++Cb++d).Perm (A0++B0++wsC.flatMap (λ p=>p.1++p.2)++(Ca++Cb)++wsQ.flatMap (λ p=>p.1++p.2)):=by rw[K2];intro x;simp[d,List.count_append];omega
     have z:(A0++B0++wsC.flatMap (λ p=>p.1++p.2)++((Ca,Cb) :: wsQ).flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q8.nodup_iff.1 q1;simpa[D0,J0] using this
     obtain⟨cs',q2,h9⟩:=ih S O (c :: Q) A0 B0 wsC ((Ca,Cb) :: wsQ) hcsW
      (List.Forall₂.cons ⟨q4,q5,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩ hqW)
      hS hO hAc hBc hwA hB0eq hAB z hABr
      (λ u hu=>hCr u (by simp[D0,hu]))
      (λ u hu=>by simp only[D0,C3] at hu;rcases hu with (h|h)|h;exact h4 u h;exact n u h;exact hQr u h)
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
lemma jj {F0:W->ℕ}{col:ℕ->ℕ}:∀ (v r:Y W) (cs:Y Cm), (∀ w∈v,col w.s≤ 1)->bv F0 r col cs -> (v++r).Nodup -> (∀ w∈v,∀ w'∈r,k9 (F0 w) (F0 w')=true->col w.s≠col w'.s) -> v.Pairwise (λ a b=>k9 (F0 b) (F0 a)=true->col b.s≠col a.s) -> ∃ cs',bv F0 (v++r) col cs'∧gf (v.map F0) cs=(bif g6 cs' false then 1 else 2):=by
 intro v;induction v with
 | nil=>intro r cs _ hok _ _ _;exact⟨cs,hok,by simp only[List.map_nil,gf];cases g6 cs false<;>rfl⟩
 | cons w v ih =>
  intro r cs h1 hok hnd h3 h4;rw[C1] at h4;obtain⟨ws,q2,h0,j⟩:=hok
  have e:w∉v∧w∉r∧(v++r).Nodup:=by have k:=D1.1 hnd;exact⟨λ hv=>k.1 (E8 r hv),λ hr=>k.1 (G2 v hr),k.2⟩
  have d:w∉ws.flatMap (λ p:Y W × Y W=>p.1++p.2):=λ h=>e.2.1 (j w h)
  have z:([w]++[]++ws.flatMap (λ p:Y W × Y W=>p.1++p.2)++([]:Y (Y W × Y W)).flatMap (λ p:Y W × Y W=>p.1++p.2)).Nodup:=by simpa using D1.2 ⟨d,h0⟩
  obtain⟨q0,h8,h5⟩:=gz (F0:=F0) (r:=r) (col:=col) (w:=w) (h1 w (by simp)) (h3 w (by simp))
   cs [F0 w] [] [] [w] [] ws [] q2 List.Forall₂.nil rfl rfl
   (by simp) (by simp) (by simp) (λ_=>rfl) (by simp) z (by simp) j (by simp)
  have h7:(v++(w :: r)).Nodup:=(List.perm_middle (l₁:=v) (l₂:=r) (a:=w)).symm.nodup_iff.1 hnd
  obtain⟨q1,h9,h6⟩:=ih (w :: r) q0 (λ x hx=>h1 x (by simp[hx])) h8 h7
   (λ x hx w' hw'=>by
    simp only[A6] at hw';rcases hw' with rfl|hw'
    · exact h4.1 x hx
    · exact h3 x (by simp[hx]) w' hw') h4.2
  obtain⟨q3,h2,f,n⟩:=h9
  refine⟨q1,⟨q3,h2,f,λ u hu=>by
   have:=n u hu;simp only[C3,A6] at this⊢
   rcases this with h|rfl|h;exact A3 (A2 h);exact A3 (A3 rfl);exact A2 h⟩,?_⟩
  change w4 (gf (v.map F0)) (F0 w) cs [F0 w] [] []=_;rw[h5,h6]
lemma m8 {F0:W->ℕ}{col:ℕ->ℕ}{c:Cm}{A B:Y W}(j:bw F0 col c A B)(u:B≠[])(n:W)(d:n∉A++B) : ∃ p q:W,p∈A++B∧q∈A++B∧p≠q∧p≠n∧q≠n∧k9 (F0 p) (F0 q)=true:=by
 obtain⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=j;obtain⟨y,hy⟩:=List.exists_mem_of_ne_nil B u;obtain⟨x,hx,k⟩:=(hAB u).2 y hy;have f:x≠y:=λ e=>by have h1:=hκa x hx;have h2:=hκb y hy;rw[e] at h1;omega
 exact⟨x,y,by simp[hx],by simp[hy],f,λ e=>d (by simp[e ▸ hx]),λ e=>d (by simp[e ▸ hy]),k⟩
lemma bg {F0:W->ℕ}{col:ℕ->ℕ}{c:Cm}{A B:Y W}(h3:bw F0 col c A B)(u:(A++B).Nodup)(z:2≤ A.length)(f:2≤ B.length)(k:W) : ∃ p q:W,p∈A++B∧q∈A++B∧p≠q∧p≠k∧q≠k∧k9 (F0 p) (F0 q)=true:=by
 obtain⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=h3;have j:B≠[]:=by intro e;rw[e] at f;simp at f
 have h0:A.Nodup:=(J7.1 u).1;have h1:B.Nodup:=(J7.1 u).2.1;have d:∀ x∈A,x∉B:=λ x hx hB=>(J7.1 u).2.2 x hx x hB rfl
 by_cases h2:k∈A
 · rcases A with _|⟨x1,_|⟨x2,At⟩⟩
   · simp at z
   · simp at z
   · have n:x1≠x2:=λ e=>(D1.1 h0).1 (by simp[e])
     obtain⟨x,hx,h4⟩:∃ x∈x1 :: x2 :: At,x≠k:=by by_cases h:x1=k;exact⟨x2,by simp,λ e=>n (h.trans e.symm)⟩;exact⟨x1,by simp,h⟩
     obtain⟨y,hy,v⟩:=(hAB j).1 x hx;exact⟨x,y,E8 _ hx,G2 _ hy,λ e=>d x hx (e ▸ hy),h4,λ e=>d k h2 (e ▸ hy),v⟩
 · rcases B with _|⟨y1,_|⟨y2,Bt⟩⟩
   · simp at f
   · simp at f
   · have n:y1≠y2:=λ e=>(D1.1 h1).1 (by simp[e])
     obtain⟨y,hy,h5⟩:∃ y∈y1 :: y2 :: Bt,y≠k:=by by_cases h:y1=k;exact⟨y2,by simp,λ e=>n (h.trans e.symm)⟩;exact⟨y1,by simp,h⟩
     obtain⟨x,hx,v⟩:=(hAB j).2 y hy;exact⟨x,y,E8 _ hx,G2 _ hy,λ e=>d x hx (e ▸ hy),λ e=>h2 (e ▸ hx),h5,v⟩
lemma bf {F0:W->ℕ}{r:Y W}{col:ℕ->ℕ} : ∀ (cs:Y Cm) (ws:Y (Y W × Y W)) (s:J) (wa:W), List.Forall₂ (λ c p=>bw F0 col c p.1 p.2) cs ws -> (ws.flatMap (λ p=>p.1++p.2)).Nodup -> (∀ w∈ws.flatMap (λ p=>p.1++p.2),w∈r) -> (s=true->∃ c0 A0 B0,bw F0 col c0 A0 B0∧B0≠[]∧(∀ u∈A0++B0,u∈r)∧(∀ u∈A0++B0,u∉ws.flatMap (λ p=>p.1++p.2))) -> g6 cs s=false -> ∃ p q:W,p∈r∧q∈r∧p≠q∧p≠wa∧q≠wa∧k9 (F0 p) (F0 q)=true:=by
 intro cs;induction cs with
 | nil=>intro _ s _ _ _ _ _ h;simp[g6] at h
 | cons c cs ih =>
  intro ws s wa hcw hnd hr hs hst
  cases hcw with
  | cons hc0 hcsW =>
   rename_i p ws
   rcases p with ⟨A,B⟩
   rw[D0] at hnd;have d:=J7.1 hnd;have f:∀ u∈A++B,u∈r:=λ u hu=>hr u (by rw[D0];exact E8 _ hu);have h5:∀ u∈ws.flatMap (λ p=>p.1++p.2),u∈r:=λ u hu=>hr u (by rw[D0];exact G2 _ hu)
   have j:∀ u∈A++B,u∉ws.flatMap (λ p=>p.1++p.2) :=λ u hu hmem=>d.2.2 u hu u hmem rfl
   change(@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (g6 cs true) (g3 c.b)) (g6 cs true) (g3 c.a))
     false s)
    (g6 cs s) (w3 c.b):J)=false at hst
   cases n:w3 c.b with
   | true =>
    rw[n] at hst
    exact ih ws s wa hcsW d.2.1 h5 (λ hs1=>by
     obtain⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs hs1
     exact⟨c0,A0,B0,h1,h2,h3,λ u hu hmem=>h4 u hu (by rw[D0];exact G2 _ hmem)⟩) hst
   | false =>
    have k:B≠[]:=by intro e;have:=ew n;rw[hc0.2.1,e] at this;exact this rfl
    rw[n] at hst
    cases s with
    | true =>
     obtain⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs rfl
     by_cases h6:wa∈A0++B0
     · have h9:wa∉A++B:=λ h=>h4 wa h6 (by rw[D0];exact E8 _ h);obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=m8 hc0 k wa h9;exact⟨p,q,f p hp,f q hq,v,z,h0,hh⟩
     · obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=m8 h1 h2 wa h6;exact⟨p,q,h3 p hp,h3 q hq,v,z,h0,hh⟩
    | false =>
     dsimp only at hst
     cases h7:g3 c.a with
     | true =>rw[h7] at hst;exact ih ws true wa hcsW d.2.1 h5 (λ_=>⟨c,A,B,hc0,k,f,j⟩) hst
     | false =>
      rw[h7] at hst;dsimp only at hst
      cases h8:g3 c.b with
      | true =>rw[h8] at hst;exact ih ws true wa hcsW d.2.1 h5 (λ_=>⟨c,A,B,hc0,k,f,j⟩) hst
      | false =>
       have q0:2≤ A.length:=by have:=r4 h7;rw[hc0.1,F6] at this;exact this
       have q1:2≤ B.length:=by have:=r4 h8;rw[hc0.2.1,F6] at this;exact this
       obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=bg hc0 d.1 q0 q1 wa;exact⟨p,q,f p hp,f q hq,v,z,h0,hh⟩
lemma sc (u d:ℕ):wp u d=Nat.beq (Nat.xor (Nat.land u d) u) 0:=by
 unfold wp;rw[bR]
 cases hu:Nat.beq u 0 with
 | true=>have e:=A9 hu;subst e;simp[nl,nx]
 | false =>
  simp only[B2]
  cases h:Nat.beq (Nat.land u d) u with
  | true =>have e:u&&&d=u:=A9 h;symm;change Nat.beq ((u&&&d)^^^u) 0=true;rw[e,Nat.xor_self];rfl
  | false =>
   symm;apply D6.2;intro h0;have e0:(u&&&d)^^^u=0:=A9 h0
   have f:u&&&d=u:=by
    apply A7;intro i;have:=congrArg (λ n=>n.testBit i) e0;simp only[B6,H7] at this
    cases h1:(u&&&d).testBit i<;>cases h2:u.testBit i<;>simp_all
   rw[show Nat.land u d=u from f,E3] at h;simp at h
lemma sd (u d:ℕ):wq u d=Nat.beq (Nat.land u d) 0:=by
 unfold wq;rw[bR]
 cases hu:Nat.beq u 0 with
 | true=>have e:=A9 hu;subst e;simp[nl]
 | false=>rfl
def n6 (n e:ℕ):(W->W->Bool->Bool->ℕ->ℕ->ℕ->ℕ->ℕ->Bool)->W->W->Bool->Bool->ℕ->ℕ->ℕ->ℕ->ℕ->Bool := bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma up (f:ℕ->Y W->J)(d:J)(l m g e n z:ℕ)(v:Y W)(h:∀ w∈v,SpOk l w)(go:(X->X->J)->Y X->J) : s8 f d l m g e n z v go=go (ad (n6 n e (vq f m g e (Nat.pred n) z v))) (v.map (ab d l (c9 d l v))):=by
 rw[<-rv h];unfold s8 n6
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma e8 {n e:ℕ}{h:W->W->J->J->ℕ->ℕ->ℕ->ℕ->ℕ->J}{a c:W}{f j:J}{s p q x y:ℕ}(d:n6 n e h a c f j s p q x y=false)(k:¬ n≤ e->f=true∧j=true)(u:¬ n+1≤ e->f=true∨j=true) : h a c f j s p q x y=false:=by
 unfold n6 at d
 cases b1:Nat.ble n e with
 | false =>
  have:=k (λ h=>by rw[B8 h] at b1;simp at b1)
  rw[b1,this.1,this.2] at d;rw[this.1,this.2];exact d
 | true =>
  cases b2:Nat.ble (Nat.succ n) e with
  | false =>
   have:=u (λ h=>by rw[B8 h] at b2;simp at b2)
   rw[b1,b2] at d
   rcases this with rfl|rfl
   · exact d
   · cases f<;>exact d
  | true=>rw[b1,b2] at d;exact d
def qn (d d':Bool)(l o:ℕ)(a c:W):ℕ:=bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN) else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma py {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : Nat.land (Nat.land (sp d l a.s) o) c.p=Nat.land (Nat.land (sp d l a.s) o) c.s:=by rw[e.ep];apply A7;intro i;simp only[nl,b5,A5];cases l.testBit i<;>simp
lemma pz {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : Nat.land (Nat.land (sp d l a.s) o) c.q=Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):=by rw[e.eq];apply A7;intro i;simp only[nl,qp,b5,A5];cases l.testBit i<;>simp
lemma vr {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : wp (Nat.land (sp d l a.s) o) c.p=wp (Nat.land (sp d l a.s) o) c.s:=by unfold wp;rw[py e]
lemma vs {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : wq (Nat.land (sp d l a.s) o) c.q=wq (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):=by unfold wq;rw[pz e]
lemma ct {h:W->W->J->J->ℕ->ℕ->ℕ->ℕ->ℕ->J}{d:J}{l o:ℕ}{a c:W}(j:SpOk l a)(k:SpOk l c)(f:ad h (ab d l o a) (ab d l o c)=false)(e:J) : h a c (Nat.beq (qn d e l o a c) 0) (Nat.beq (qn d e l o c a) 0) (c8 e a c).s (c8 e a c).p (c8 e a c).q (c8 e a c).a (c8 e a c).b=false:=by
 simp only[ad,ab,bR] at f;rw[Bool.cond_eq_ite] at f
 split_ifs at f with h1
 · cases e
   · rw[Bool.not_eq_true,vr k,vr j,sc,sc] at h1;exact h1
   · rw[vs k,vs j,sd,sd] at f;exact f
lemma kj {nr:ℕ}{f:ℕ->Y W->J}{m g e n z:ℕ}{v r0:Y W}{a c:W}{k j:J}{d:J}(h:wn nr f m g e n z v a c k j (c8 d a c).s (c8 d a c).p (c8 d a c).q (c8 d a c).a (c8 d a c).b=false)(h7:(c8 d a c).s≠0)(h8:(c8 d a c).s≠m)(h6:Nat.beq (Nat.land (z+(a.c&&&c.c) - (c8 d a c).c - (bif k then 0 else a.c) - (bif j then 0 else c.c)) g) g=true)(h2:∀ h',dk (fd nr d a c) v h'=h' r0) : rs f g e n (z+(a.c&&&c.c) - (c8 d a c).c) a.c c.c a.s c.s k j r0=false:=by
 have h3:Nat.beq (c8 d a c).s 0=false:=D6.2 λ h0=>h7 (A9 h0);have h4:Nat.beq (c8 d a c).s m=false:=D6.2 λ h1=>h8 (A9 h1)
 have h5:(⟨(c8 d a c).s,(c8 d a c).a,(c8 d a c).b,(c8 d a c).c,nr,(c8 d a c).p,(c8 d a c).q,Nat.xor (c8 d a c).p (Nat.land (c8 d a c).p (c8 d a c).q),Nat.xor (c8 d a c).q (Nat.land (c8 d a c).p (c8 d a c).q)⟩:W)=fd nr d a c:=by cases d<;>rfl
 have h9:Nat.lor (c8 d a c).a (c8 d a c).b=(c8 d a c).c:=by cases d<;>rfl
 have q0:(@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (c8 d a c).c) a.c) c.c) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (c8 d a c).c) a.c) j) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (c8 d a c).c) c.c) (Nat.sub (Nat.add z (Nat.land a.c c.c)) (c8 d a c).c) j) k) =
   z+(a.c&&&c.c) - (c8 d a c).c - (bif k then 0 else a.c) - (bif j then 0 else c.c):=by
  cases k<;>cases j<;>simp
 unfold wn at h;simp only[h9,q0,bR] at h;have u:Nat.beq (Nat.land (z+(a.c&&&c.c) - (c8 d a c).c - (bif k then 0 else a.c) - (bif j then 0 else c.c)) g) g=true:=h6;rw[u] at h;simp only[B3,h3,h4,B2] at h;rw[h5,h2] at h;exact h
lemma i6 {f:ℕ->Y W->J}{m g e n z:ℕ}{v r0:Y W}{a c:W}{k u:J}{d:J}(h:vq f m g e n z v a c k u (c8 d a c).s (c8 d a c).p (c8 d a c).q (c8 d a c).a (c8 d a c).b=false)(h1:(c8 d a c).s≠0)(h2:(c8 d a c).s≠m)(h0:Nat.beq (Nat.land (z+(a.c&&&c.c) - (c8 d a c).c - (bif k then 0 else a.c) - (bif u then 0 else c.c)) g) g=true)(j:∀ h',dk (c8 d a c) v h'=h' r0) : rs f g e n (z+(a.c&&&c.c) - (c8 d a c).c) a.c c.c a.s c.s k u r0=false :=
 kj h h1 h2 h0 j
lemma f9 {f:ℕ->Y W->J}{g e n z x y a c:ℕ}{k u:J}{j:Y W}(h:rs f g e n z x y a c k u j=false) : (k=true->u=true->rm a c j (f z)=false) ∧ (u=true->n+1≤ e->Nat.beq (Nat.land (z - x) g) g=true->be c j (f (z - x))=false) ∧ (k=true->n+1≤ e->b8 f g (be a j) (z - y)=false) ∧ (n+2≤ e->Nat.beq (Nat.land (z - x) g) g=true->b8 f g (λ h=>h j) (z - x - y)=false):=by
 simp only[rs,bR] at h;have b1:n+1≤ e->Nat.ble (Nat.succ n) e=true:=λ h=>B8 h;have b2:n+2≤ e->Nat.ble (Nat.succ (Nat.succ n)) e=true:=λ h=>B8 h;refine⟨?_,?_,?_,?_⟩
 · intro h1 h2;subst h1 h2;revert h;simp only[B3];cases rm a c j (f z)<;>simp
 · intro h1 h2 hg;subst h1;rw[b1 h2] at h;have d:Nat.beq (Nat.land (Nat.sub z x) g) g=true:=hg;rw[d] at h;revert h;simp only[B3]
   cases be c j (f (Nat.sub z x))<;>simp
 · intro h1 h2;subst h1;rw[b1 h2] at h
   cases d:Nat.beq (Nat.land (Nat.sub z x) g) g<;>rw[d] at h<;>revert h<;>simp only[B3,B2]
   · cases b8 f g (be a j) (Nat.sub z y)<;>simp
   · cases b8 f g (be a j) (Nat.sub z y)<;>simp
 · intro h2 hg;rw[b1 (by omega),b2 h2] at h;have d:Nat.beq (Nat.land (Nat.sub z x) g) g=true:=hg;rw[d] at h;revert h;simp only[B3]
   cases b8 f g (λ h=>h j) (Nat.sub (Nat.sub z x) y)<;>simp
lemma Live.rel {R':ℕ->ℕ}{m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S)(e:∀ d a b,Al R d a b->Al R' d a b):Live R' m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab hal _ ih=>exact .bi hab (e _ _ _ hal) ih
lemma Bi.rel {R':ℕ->ℕ}{a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(j:∀ d a b,Al R d a b->Al R' d a b):Bi R' d a b S S':=by obtain⟨e,U,e1,e2,f⟩:=h;exact⟨e,U,e1,e2,j _ _ _ f⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma uw {t k k' z:ℕ}{r:Y W}{S:I ℕ}(e:StOk P T l k t z r S)(n:Min R m T k' t S)(hk:k'≤ k)(hn:r.length+t=k+1):w7 (pos' t) (c9 (pos' t) l r) r []=false:=by
 cases f:w7 (pos' t) (c9 (pos' t) l r) r [] with
 | false=>rfl
 | true =>
   exfalso;have hs:=n.size;have u:=e.rep.card;have h0:0< S.card:=n.1.pos;have d:S.card+t=k'+1:=by omega
   rw[fu e.spok] at f;· simp at f
   · have v:r.Pairwise (λ a b=>a.s≠b.s):=D4.1 e.rep.1;refine v.imp_of_mem λ{a b} ha hb' hab=>?_;by_contra hhit;rw[E0] at hhit;obtain⟨⟨s,j,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=y5 hhit
     have hu:∀ w,∀ i,(Nat.land (sp (pos' t) l w) (c9 (pos' t) l r)).testBit i=true->AA.testBit i=true:=by intro w i hi;simp only[nl,A5,b5,A8] at hi;exact(X.lg i hi.1.1).2
     obtain⟨i2,b1,b2,b3⟩:=b9 k6 (hu b.s) j x1;obtain⟨i1,a1,a2,a3⟩:=b9 k6 (hu a.s) j x2;obtain⟨j2,d1,d2,d3⟩:=b9 k7 (hu b.s) hs2 y1;obtain⟨j1,c1,c2,c3⟩:=b9 k7 (hu a.s) hs2 y2;obtain⟨l1,u1⟩:=n7 e.rep ha a3;obtain⟨l2,u2⟩:=n7 e.rep hb' b3;obtain⟨l3,u3⟩:=n7 e.rep ha c3;obtain⟨l4,u4⟩:=n7 e.rep hb' d3
     have g1:∀ w∈S,w.testBit i1=w.testBit i2:=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').1 _ _ ⟨s,j,a1,a2,b1,b2⟩ l1 l2
     have g2:∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
     have ma:=e.rep.mem.2 ⟨a,ha,rfl⟩;have mb:=e.rep.mem.2 ⟨b,hb',rfl⟩
     rcases G6 t with rfl|htp
     · have h:pos' 0=false:=by simp[pos']
       rw[h] at u1 u2 u3 u4
       exact yf n.1 n.2 (by simpa using d) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
     · have h:pos' t=true:=by simp[pos',htp]
       rw[h] at u1 u2 u3 u4
       exact sw n.1 n.2 d (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
   · simp
lemma rp {k t z:ℕ}{r:Y W}{S:I ℕ}{d:J}(n:StOk P T l k t z r S){a b:W}(ha:a∈r)(hb:b∈r)(h:k9 (ap d l (c9 d l r) a) (ap d l (c9 d l r) b)=true):Ht NN m T d S a.s b.s:=by
 obtain⟨ua,pa,h0,f⟩:=du n.rep ha;obtain⟨ub,pb,h1,j⟩:=du n.rep hb;rw[h0,h1] at h;obtain⟨⟨s,e,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=y5 h;have u:∀ i,ua.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (f i hi).1).2;have v:∀ i,ub.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (j i hi).1).2;obtain⟨i1,a1,a2,a3⟩:=b9 k6 u e x1;obtain⟨i2,b1,b2,b3⟩:=b9 k6 v e x2;obtain⟨j1,c1,c2,c3⟩:=b9 k7 u hs2 y1;obtain⟨j2,d1,d2,d3⟩:=b9 k7 v hs2 y2;obtain⟨l1,u1,p1⟩:=f i1 a3;obtain⟨l2,u2,p2⟩:=j i2 b3;obtain⟨l3,u3,p3⟩:=f j1 c3;obtain⟨l4,u4,p4⟩:=j j2 d3;refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=n.rep.mem.1 hw;exact(n.good w' hw').1 _ _ ⟨s,e,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=n.rep.mem.1 hw;exact(n.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
end sound
lemma jf : ∀ {m:Y ℕ},m.Pairwise (λ p q=>k9 p q=false)->tk m=false:=by
 intro m
 induction m with
 | nil=>intro _;rfl
 | cons f t ih =>intro h;rw[C1] at h;change(@Bool.rec (λ_=>J) (tk t) true (m5 f t):J)=false;rw[bR,v9 h.1,ih h.2];rfl
lemma tq (F:W->ℕ)(f:ℕ)(t:Y W):gn f (t.map F)=(t.filter (λ q=>k9 f (F q))).map F:=by
 induction t with
 | nil=>rfl
 | cons x t ih =>
  change(@Bool.rec (λ_=>Y ℕ) (gn f (t.map F)) (F x :: gn f (t.map F)) (k9 f (F x)):Y ℕ)=_;rw[C9]
  cases k9 f (F x)<;>simp[ih]
lemma qs {F:W->ℕ}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 0)(e:v.Pairwise (λ a b=>k9 (F a) (F b)=true->col a.s≠col b.s)):tk (v.map F)=false:=by
 refine jf ?_;rw[D4];refine e.imp_of_mem λ{a b} ha hb h=>?_
 cases hh:k9 (F a) (F b)
 · rfl
 · exfalso;have:=h hh;have:=d a ha;have:=d b hb;omega
lemma x7 {d g:Y ℕ->J}{c:ℕ}(h:d []=false)(j:∀ a t,d (a :: t)=false∨d (a :: t)=@Bool.rec (λ_=>J) (d t) true (g (gn a t)))(hg:∀ {F:W->ℕ} {col:ℕ->ℕ} {v:Y W},(∀ w∈v,col w.s≤ c) -> v.Pairwise (λ a b=>k9 (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false){F:W->ℕ}{col:ℕ->ℕ}:∀ {v:Y W},(∀ w∈v,col w.s≤ c+1) -> v.Pairwise (λ a b=>k9 (F a) (F b)=true->col a.s≠col b.s) -> d (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact h
 | cons w t ih =>
  intro hc hp;rw[C1] at hp
  rcases j (F w) (t.map F) with h0|h1
  · exact h0
  · rw[B7,h1,bR,tq]
    have f:g ((t.filter (λ q=>k9 (F w) (F q))).map F)=false:=by
     let e:ℕ->ℕ:=λ x=>if col x< col w.s then col x else col x - 1;refine hg (col:=e) ?_ ?_
     · intro u hu;rw[C6] at hu;have h0:=hc w (by simp);have h1:=hc u (by simp[hu.1]);have h2:=hp.1 u hu.1 hu.2;dsimp only[e];split_ifs<;>omega
     · refine(hp.2.sublist E6).imp_of_mem λ{a b} ha hb hab hh=>?_;rw[C6] at ha hb;have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh;dsimp only[e];split_ifs<;>omega
    rw[f,B2];exact ih (λ u hu=>hc u (by simp[hu])) hp.2
lemma rf {F:W->ℕ}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 1)(e:v.Pairwise (λ a b=>k9 (F a) (F b)=true->col a.s≠col b.s)):xx (v.map F)=false :=
 x7 (c:=0) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>qs h1 h2) d e
lemma gi {F:W->ℕ}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 2)(e:v.Pairwise (λ a b=>k9 (F a) (F b)=true->col a.s≠col b.s)):rg (v.map F)=false :=
 x7 (c:=1) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>rf h1 h2) d e
lemma gj {F:W->ℕ}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 3)(e:v.Pairwise (λ a b=>k9 (F a) (F b)=true->col a.s≠col b.s)):rh (v.map F)=false :=
 x7 (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩<;>[left;left;left;left;right]<;>rfl) (λ h1 h2=>gi h1 h2) d e
lemma ri {F:W->ℕ}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 4)(e:v.Pairwise (λ a b=>k9 (F a) (F b)=true->col a.s≠col b.s)):tp (v.map F)=false :=
 x7 (c:=3) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩⟩<;>[left;left;left;left;left;right]<;>rfl) (λ h1 h2=>gj h1 h2) d e
def NK (R:ℕ->ℕ)(m T k' t:ℕ)(S:Finset ℕ):Prop := (∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->S1.card< S.card) ∧ ∀ a S1 k0 t0,k'=k0+1->t=t0+1->Un m a S S1->Live R m T k0 t0 S1->S1.card≤ S.card
lemma aj.nodup {v:Y W}{S:I ℕ}(h:aj v S):v.Nodup:=List.Nodup.of_map _ h.1
lemma ry {R:ℕ->ℕ}{m T k' t:ℕ}{S:I ℕ}(hm:Min R m T k' t S)(hx:k'≤ S.card+t)(av:∀ a:ℕ,a∈S->∃ p q:ℕ,p∈S∧q∈S∧p≠q∧p≠a∧q≠a∧Ht NN m T (pos' t) S p q):NK R m T k' t S:=by
 have he:∀ t',pos' t=true∨t=t'->pos' t=true∨t'=0:=by
  intro t' h;rcases h with h|h;exact A3 h;subst h
  rcases G6 t with h|h;exact A2 h;exact A3 (by simp[pos',h])
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U)->S1=insert (op d a b) U->a∈U->b∉U->False:=by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha j;have v:=hb.1;have z:op d a b∉insert a (insert b U):=λ h=>hb.fresh hl hm.2 (a8 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>z (by simp[h]);have eS:insert a (insert b U)=insert b U:=B4 (by simp[ha]);obtain⟨x,f,h1,h2,h3⟩:=gg (N:=NN) (e:=pos' t) hl (hb.min hl hm.2).2 (he t (A2 rfl));rw[A1 hf] at h1;rw[eS,A1 j] at hx;obtain⟨p,q,hp,hq,u,k,n,hh⟩:=av a (by simp);have:=ck v (A2 rfl) hl hp hq (λ e=>absurd e k) (λ_=>j) (λ e=>absurd e n) (λ_=>j) hh;have m1:=d4 (g:=op d a b) hp;have m2:=d4 (g:=op d a b) hq
  have h6:(if p=a∨p=b then op d a b else p)≠(if q=a∨q=b then op d a b else q):=by
   simp only[k,n,G8];have h4:p=b∨p∈U:=by simp at hp;grind
   have h5:q=b∨q∈U:=by simp at hq;grind
   split_ifs with r s s
   · exact absurd (r.trans s.symm) u
   · intro e;exact hf (e ▸ h5.resolve_left s)
   · intro e;exact hf (e ▸ h4.resolve_left r)
   · exact u
  have k1:=h3 _ m1 _ m2 h6 this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
 constructor
 · intro d a b S1 k0 hk' hb hl;by_contra hc;obtain⟨v,U,e1,e2,h8⟩:=id hb;have z:op d a b∉S:=λ h=>hb.fresh hl (by rw[<-hk'];exact hm.2) (a8 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>z (by rw[e1];simp[h]);have h9:=(hb.min hl (by rw[<-hk'];exact hm.2)).size.1;have h7:S1.card=U.card+1:=by rw[e2,A1 hf]
   by_cases ha:a∈U
   · by_cases j:b∈U
     · have:S=U:=by rw[e1,B4 j,B4 ha]
       rw[this] at hx;omega
     · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha j
   · by_cases j:b∈U
     · exact kb d b a S1 k0 hk' hb.symm hl U (by rw[e1,E2]) (by rw[e2,g4]) j ha
     · have:S.card=U.card+2:=by rw[e1,A1 (by simp[v,ha]),A1 j]
       omega
 · rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc;obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm.2 (a8 _ _ (by simp[h]));have ha:a∈U:=by by_contra ha;rw[A1 hf,A1 ha] at hc;omega
   have eS:insert a U=U:=B4 ha;obtain⟨x,f,h1,h2,h3⟩:=gg (N:=NN) (e:=true) hl (hu.min hl hm.2).2 (A3 rfl);rw[A1 hf] at h1;rw[eS] at hx;obtain⟨p,q,hp,hq,u,k,n,hh⟩:=av a (by simp);have h0:pos' (t0+1)=true:=by simp[pos']
   rw[h0] at hh;have:=rq hp hq (λ e=>absurd e k) (λ e=>absurd e n) hh;simp only[k,n,if_false] at this;have m1:p∈insert (a^^^m) U:=by rw[eS] at hp;simp[hp]
   have m2:q∈insert (a^^^m) U:=by rw[eS] at hq;simp[hq]
   have k1:=h3 _ m1 _ m2 u this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma e6 {k k' t z:ℕ}{v:Y W}{S:I ℕ}(u:StOk P T l k t z v S)(n:Min R m T k' t S)(hk:k'≤ k) : f5 (pos' t) l (k+1 - t) v=true:=by
 have e:Nat.beq (cov (pos' t) l v) l=true:=by
  rw[H4];apply A7;intro i
  cases d:l.testBit i with
  | false =>
   cases hc:(cov (pos' t) l v).testBit i with
   | false=>rfl
   | true =>obtain⟨w,_,hw⟩:=(i8 _ _ _ _).1 hc;rw[b5,d] at hw;simp at hw
  | true =>obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i d;obtain⟨a,ha,j⟩:=n.1.cov m1 m2 t1 t2;obtain⟨w,hw,rfl⟩:=u.rep.mem.1 ha;exact(i8 _ _ _ _).2 ⟨w,hw,by rw[b5,d,j];rfl⟩
 have h0:=n.size;have f:=u.rep.card;have h:v.length≤ k+1 - t:=by omega
 simp only[f5,m6,B8 h,e,Bool.and_self]
omit X in
lemma r9 {l o:ℕ}{v:Y W}{S:I ℕ}(z:aj v S){w:W}(hw:w∈v)(ho:o=c9 true l v)(hb:f3 l o w=true) : ∃ i j,l.testBit i=true∧l.testBit j=true∧Uq NN true S w.s i∧Uq NN true S w.s j ∧ w.s.testBit i≠w.s.testBit j:=by
 subst ho;unfold f3 at hb;dsimp only at hb;rw[bR,bR] at hb;generalize hu:Nat.land (sp true l w.s) (c9 true l v)=u at hb
 cases h0:Nat.beq (Nat.land u w.s) 0 with
 | true=>rw[h0] at hb;simp at hb
 | false =>
  cases h1:Nat.beq (Nat.land u w.s) u with
  | true=>rw[h0,h1] at hb;simp at hb
  | false =>
   have d:(u&&&w.s)≠0:=λ e=>by rw[nl,e] at h0;simp at h0
   have f:(u&&&w.s)≠u:=λ e=>by rw[nl,e] at h1;simp at h1
   obtain⟨i,hi⟩:=C5 d;rw[A5,A8] at hi
   obtain⟨j,hj⟩:∃ j,(u&&&w.s).testBit j≠u.testBit j:=by by_contra hc;push Not at hc;exact f (A7 hc)
   rw[A5] at hj;have k:u.testBit j=true:=by cases h:u.testBit j<;>simp[h] at hj⊢
   have n:w.s.testBit j=false:=by cases h:w.s.testBit j<;>simp[h,k] at hj⊢
   subst hu;obtain⟨li,ui⟩:=n7 z hw hi.1;obtain⟨lj,uj⟩:=n7 z hw k;exact⟨i,j,li,lj,ui,uj,by rw[hi.2,n];decide⟩
omit X in
lemma r8 {l o:ℕ}:∀ {v:Y W},k3 l o v=true->∃ w∈v,f3 l o w=true
 | [],h=>by simp[k3] at h
 | w :: v,h=>by
  change(@Bool.rec (λ_=>J) (k3 l o v) true (f3 l o w):J)=true at h;rw[bR] at h
  cases hb:f3 l o w with
  | true=>exact⟨w,G7,hb⟩
  | false =>rw[hb,B2] at h;obtain⟨w',hw',h'⟩:=r8 h;exact⟨w',D3 _ hw',h'⟩
omit X in
lemma i5 {l o:ℕ}:∀ {v:Y W} {seen:J},f6 l o v seen=true -> (seen=true∧∃ w∈v,f3 l o w=true) ∨ (∃ w1 w2,[w1,w2].Sublist v∧f3 l o w1=true∧f3 l o w2=true)
 | [],_,h=>by simp[f6] at h
 | w :: v,seen,h=>by
  change(@Bool.rec (λ_=>J) (f6 l o v seen) (@Bool.rec (λ_=>J) (f6 l o v true) true seen) (f3 l o w):J)=true at h;rw[bR,bR] at h
  cases hb:f3 l o w with
  | false =>
   rw[hb,B2] at h
   rcases i5 h with ⟨hs,w',hw',h'⟩|⟨w1,w2,hsub,h1,h2⟩
   · exact A3 ⟨hs,w',D3 _ hw',h'⟩
   · exact A2 ⟨w1,w2,hsub.cons w,h1,h2⟩
  | true =>
   rw[hb,B3] at h
   cases seen with
   | true=>exact A3 ⟨rfl,w,G7,hb⟩
   | false =>
    rw[B2] at h
    rcases i5 h with ⟨_,w',hw',h'⟩|⟨w1,w2,hsub,h1,h2⟩
    · exact A2 ⟨w,w',(List.singleton_sublist.2 hw').cons_cons w,hb,h'⟩
    · exact A2 ⟨w1,w2,hsub.cons w,h1,h2⟩
lemma en {t k k' z:ℕ}{r:Y W}{S:I ℕ}(v:StOk P T l k t z r S)(n:Min R m T k' t S)(hk:k'≤ k)(hn:r.length+t=k+1)(h0:pos' t=true):k3 l (c9 (pos' t) l r) r=false:=by
 cases h:k3 l (c9 (pos' t) l r) r with
 | false=>rfl
 | true =>
  exfalso;rw[h0] at h;obtain⟨w,hw,e⟩:=r8 h;obtain⟨i,j,li,lj,ui,uj,u⟩:=r9 v.rep hw rfl e;have hs:=n.size;have f:=v.rep.card;have d:S.card+t=k'+1:=by omega
  exact u (aw n.1 n.2 d (X.lg _ li).1 (X.lg _ lj).1 (v.rep.mem.2 ⟨w,hw,rfl⟩) ui uj)
lemma ac {k k' t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(hm:Min R m T k' t S)(hx:k'≤ S.card+t)(q4:pos' t=true)(h2:f6 l (c9 (pos' t) l v) v false=true) : NK R m T k' t S:=by
 rw[q4] at h2
 obtain⟨w1,w2,h4,q2,q3⟩:∃ w1 w2,[w1,w2].Sublist v∧f3 l (c9 true l v) w1=true ∧
   f3 l (c9 true l v) w2=true:=by
  rcases i5 h2 with ⟨hc,_⟩|h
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
  · obtain⟨i,j,li,lj,ui,uj,n⟩:=r9 hs.rep q1 rfl q3;exact⟨w2.s,hs.rep.mem.2 ⟨w2,q1,rfl⟩,λ e=>h9 (h1.trans e.symm),i,j,(X.lg _ li).1,(X.lg _ lj).1,ui,uj,n⟩
  · obtain⟨i,j,li,lj,ui,uj,n⟩:=r9 hs.rep q0 rfl q2;exact⟨w1.s,hs.rep.mem.2 ⟨w1,q0,rfl⟩,h1,i,j,(X.lg _ li).1,(X.lg _ lj).1,ui,uj,n⟩
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U) ->
   S1=insert (op d a b) U->a∈U->b∉U->False:=by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha f;have h6:=hb.1;have h8:op d a b∉insert a (insert b U):=λ h=>hb.fresh hl hm.2 (a8 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h8 (by simp[h]);have eS:insert a (insert b U)=insert b U:=B4 (by simp[ha]);have h0:=hb.min hl hm.2;have h5:=h0.size.1;rw[A1 hf] at h5;rw[eS,A1 f] at hx;have u:(insert (op d a b) U).card+t=k0+1:=by rw[A1 hf];omega
  obtain⟨p,hp,h3,i,j,li,lj,ui,uj,n⟩:=av a;have vi:=e4 (A3 rfl) hl li hp (λ e=>absurd e h3) (λ_=>f) ui;have vj:=e4 (A3 rfl) hl lj hp (λ e=>absurd e h3) (λ_=>f) uj;have h7:=aw hl h0.2 u li lj (d4 (g:=op d a b) hp) vi vj;rw[j7 h6 ui vi,j7 h6 uj vj] at h7;exact n h7
 constructor
 · intro d a b S1 k0 hk' hb hl;by_contra hc;obtain⟨h6,U,e1,e2,_⟩:=id hb;have h8:op d a b∉S:=λ h=>hb.fresh hl (by rw[<-hk'];exact hm.2) (a8 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h8 (by rw[e1];simp[h]);have q6:=(hb.min hl (by rw[<-hk'];exact hm.2)).size.1;have q5:S1.card=U.card+1:=by rw[e2,A1 hf]
   by_cases ha:a∈U
   · by_cases f:b∈U
     · have:S=U:=by rw[e1,B4 f,B4 ha]
       rw[this] at hx;omega
     · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha f
   · by_cases f:b∈U
     · exact kb d b a S1 k0 hk' hb.symm hl U (by rw[e1,E2]) (by rw[e2,g4]) f ha
     · have:S.card=U.card+2:=by
        rw[e1,A1 (by simp[h6,ha]),A1 f]
       omega
 · rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc;obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm.2 (a8 _ _ (by simp[h]))
   have ha:a∈U:=by by_contra ha;rw[A1 hf,A1 ha] at hc;omega
   have eS:insert a U=U:=B4 ha;have h0:=hu.min hl hm.2;have h5:=h0.size.1;rw[A1 hf] at h5;rw[eS] at hx;have u:(insert (a^^^m) U).card+t0=k0+1:=by rw[A1 hf];omega
   obtain⟨p,hp,h3,i,j,li,lj,ui,uj,n⟩:=av a;have vi:=j9 li (λ e=>absurd e h3) hp ui;have vj:=j9 lj (λ e=>absurd e h3) hp uj;simp only[h3,if_false] at vi vj;have mp:p∈insert (a^^^m) U:=by rw[eS] at hp;simp[hp]
   exact n (aw hl h0.2 u li lj mp vi vj)
omit X in
lemma gk (a b:BV):e5 a b=e5 b a:=by
 unfold e5;simp only[bR,nl]
 rw[F2 b.g1x a.g0x,F2 b.g1y a.g0y,F2 b.g0x a.g1x,F2 b.g0y a.g1y,
   F2 b.g1x a.g1x,F2 b.g1y a.g1y,F2 b.g0x a.g0x,F2 b.g0y a.g0y]
 cases Nat.beq (a.g1x&&&b.g0x) 0<;>cases Nat.beq (a.g1y&&&b.g0y) 0 <;>
 cases Nat.beq (a.g0x&&&b.g1x) 0<;>cases Nat.beq (a.g0y&&&b.g1y) 0<;>rfl
omit X in
lemma gu {ρ:BV->BV->J}{f:BV}{m:Y BV}(h:∀ e∈m,ρ f e=false):l8 ρ f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>change(@Bool.rec (λ_=>J) (l8 ρ f m) true (ρ f e):J)=false;rw[bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
omit X in
lemma v8 {ρ:BV->BV->J}{f:BV}{m:Y BV}(h:l8 ρ f m=true):∃ e∈m,ρ f e=true:=by
 induction m with
 | nil=>simp[l8] at h
 | cons e m ih =>
  change(@Bool.rec (λ_=>J) (l8 ρ f m) true (ρ f e):J)=true at h
  cases h1:ρ f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
omit X in
lemma ak {ρ:BV->BV->J}:∀ {m:Y BV},m.Pairwise (λ p q=>ρ p q=false)->gb ρ m=false
 | [],_=>rfl
 | f :: t,h=>by
  rw[C1] at h;change(@Bool.rec (λ_=>J) (gb ρ t) true (l8 ρ f t):J)=false;rw[bR,gu h.1,ak h.2];rfl
omit X in
lemma rj {ρ:BV->BV->J}(F:W->BV)(f:BV)(t:Y W) : dt ρ f (t.map F)=(t.filter (λ q=>ρ f (F q))).map F:=by
 induction t with
 | nil=>rfl
 | cons x t ih =>
  change(@Bool.rec (λ_=>Y BV) (dt ρ f (t.map F)) (F x :: dt ρ f (t.map F)) (ρ f (F x)):Y BV)=_;rw[C9]
  cases ρ f (F x)<;>simp[ih]
omit X in
lemma dq {ρ:BV->BV->J}{F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 1)(e:v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s)):gb ρ (v.map F)=false:=by
 refine ak ?_;rw[D4];refine e.imp_of_mem λ{a b} ha hb h=>?_
 cases hh:ρ (F a) (F b)
 · rfl
 · exfalso;have:=h hh;have:=d a ha;have:=d b hb;omega
omit X in
lemma ds {ρ:BV->BV->J}{d g:Y BV->J}{c:ℕ}(h:d []=false)(j:∀ a t,d (a :: t)=false∨d (a :: t)=@Bool.rec (λ_=>J) (d t) true (g (dt ρ a t)))(hg:∀ {F:W->BV} {col:ℕ->ℕ} {v:Y W},(∀ w∈v,col w.s< c) -> v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false){F:W->BV}{col:ℕ->ℕ}:∀ {v:Y W},(∀ w∈v,col w.s< c+1) -> v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s) -> d (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact h
 | cons w t ih =>
  intro hc hp;rw[C1] at hp
  rcases j (F w) (t.map F) with h0|h1
  · exact h0
  · rw[B7,h1,bR,rj]
    have f:g ((t.filter (λ q=>ρ (F w) (F q))).map F)=false:=by
     let e:ℕ->ℕ:=λ x=>if col x< col w.s then col x else col x - 1;refine hg (col:=e) ?_ ?_
     · intro u hu;rw[C6] at hu;have h0:=hc w (by simp);have h1:=hc u (by simp[hu.1]);have h2:=hp.1 u hu.1 hu.2;dsimp only[e];split_ifs<;>omega
     · refine(hp.2.sublist E6).imp_of_mem λ{a b} ha hb hab hh=>?_;rw[C6] at ha hb;have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh;dsimp only[e];split_ifs<;>omega
    rw[f,B2];exact ih (λ u hu=>hc u (by simp[hu])) hp.2
omit X in
lemma mq {ρ:BV->BV->J}{F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 2)(e:v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s)):vn ρ (v.map F)=false :=
 ds (c:=1) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>dq h1 h2) d e
omit X in
lemma dr {ρ:BV->BV->J}{F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 3)(e:v.Pairwise (λ a b=>ρ (F a) (F b)=true->col a.s≠col b.s)):gh ρ (v.map F)=false :=
 ds (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>mq h1 h2) d e
omit X in
lemma x3 {x y:Y BV}{e:BV}:e∈u8 x y ↔ e∈x∨e∈y:=by
 induction x with
 | nil=>simp[u8]
 | cons a x ih=>change e∈a :: u8 x y ↔ _;simp only[A6,ih,or_assoc]
def w8 (F:W->BV)(r:List W)(col:ℕ->ℕ)(c:CmB):Prop := ∃ κ≤ 1,(∀ e∈c.a,∃ w∈r,F w=e∧col w.s=κ) ∧ ∀ e∈c.b,∃ w∈r,F w=e∧col w.s=1 - κ
omit X in
lemma gy {ρ:BV->BV->J}{F:W->BV}{r:Y W}{col:ℕ->ℕ}{w:W}(q5:col w.s< 2)(h7:∀ w'∈r,ρ (F w) (F w')=true->col w.s≠col w'.s) : ∀ (cs:Y CmB) (S O:Y BV) (Q:Y CmB), (∀ c∈cs,w8 F r col c)->(∀ c∈Q,w8 F (w :: r) col c) -> (∀ e∈S,∃ u∈w :: r,F u=e∧col u.s=col w.s) -> (∀ e∈O,∃ u∈w :: r,F u=e∧col u.s=1 - col w.s) -> ∃ cs',(∀ c∈cs',w8 F (w :: r) col c)∧∀ k,y8 ρ k (F w) cs S O Q=k cs':=by
 intro cs;induction cs with
 | nil =>
  intro S O Q _ hQ hS hO;refine⟨⟨S,O⟩ :: Q,λ c hc=>?_,λ k=>rfl⟩;simp only[A6] at hc
  rcases hc with rfl|hc
  · exact⟨col w.s,by omega,hS,hO⟩
  · exact hQ c hc
 | cons c cs ih =>
  intro S O Q hcs hQ hS hO;obtain⟨κ,hκ,h0,f⟩:=hcs c (by simp);have j:∀ c'∈cs,w8 F r col c':=λ c' hc'=>hcs c' (by simp[hc'])
  have d:∀ k,y8 ρ k (F w) (c :: cs) S O Q =
    @Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (y8 ρ k (F w) cs S O (c :: Q)) (y8 ρ k (F w) cs (u8 c.a S) (u8 c.b O) Q) (l8 ρ (F w) c.b))
     (@Bool.rec (λ_=>J) (y8 ρ k (F w) cs (u8 c.b S) (u8 c.a O) Q) false (l8 ρ (F w) c.b))
     (l8 ρ (F w) c.a):=λ_=>rfl
  cases h1:l8 ρ (F w) c.a with
  | true =>
   obtain⟨ea,q1,q3⟩:=v8 h1;obtain⟨ua,q2,rfl,h8⟩:=h0 ea q1;have q4:col w.s≠κ:=by rw[<-h8];exact h7 ua q2 q3
   cases h2:l8 ρ (F w) c.b with
   | true =>
    obtain⟨eb,h4,h6⟩:=v8 h2;obtain⟨ub,h5,rfl,n⟩:=f eb h4;have h9:col w.s≠1 - κ:=by rw[<-n];exact h7 ub h5 h6
    omega
   | false =>
    obtain⟨cs',z,v⟩:=ih (u8 c.b S) (u8 c.a O) Q j hQ
     (λ e he=>by
      rcases x3.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=f e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases x3.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=h0 e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
  | false =>
   cases h2:l8 ρ (F w) c.b with
   | true =>
    obtain⟨eb,h4,h6⟩:=v8 h2;obtain⟨ub,h5,rfl,n⟩:=f eb h4;have h9:col w.s≠1 - κ:=by rw[<-n];exact h7 ub h5 h6
    obtain⟨cs',z,v⟩:=ih (u8 c.a S) (u8 c.b O) Q j hQ
     (λ e he=>by
      rcases x3.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=h0 e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases x3.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=f e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
   | false =>
    have q0:w8 F (w :: r) col c :=
     ⟨κ,hκ,λ e he=>by obtain⟨u,hu,h1',h2'⟩:=h0 e he;exact⟨u,by simp[hu],h1',h2'⟩,
      λ e he=>by obtain⟨u,hu,h1',h2'⟩:=f e he;exact⟨u,by simp[hu],h1',h2'⟩⟩
    obtain⟨cs',z,v⟩:=ih S O (c :: Q) j (λ c' hc'=>by simp at hc';rcases hc' with rfl|hc';exact q0;exact hQ c' hc') hS hO
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
omit X in
lemma x6 {ρ:BV->BV->J}{F:W->BV}{col:ℕ->ℕ}:∀ (v r:Y W) (cs:Y CmB), (∀ w∈v,col w.s< 2)->(∀ c∈cs,w8 F r col c) -> (∀ w∈v,∀ w'∈r,ρ (F w) (F w')=true->col w.s≠col w'.s) -> v.Pairwise (λ a b=>ρ (F b) (F a)=true->col b.s≠col a.s) -> ji ρ (v.map F) cs=true:=by
 intro v;induction v with
 | nil=>intros;rfl
 | cons w v ih =>
  intro r cs hc hcs hvr hpw;rw[C1] at hpw
  obtain⟨f,e,d⟩:=gy (F:=F) (r:=r) (col:=col) (w:=w) (hc w (by simp)) (hvr w (by simp))
   cs [F w] [] [] hcs (by simp) (by simp) (by simp)
  change y8 ρ (ji ρ (v.map F)) (F w) cs [F w] [] []=true;rw[d]
  exact ih (w :: r) f (λ u hu=>hc u (by simp[hu])) e
   (λ u hu w' hw'=>by
    simp only[A6] at hw';rcases hw' with rfl|hw'
    · exact hpw.1 u hu
    · exact hvr u (by simp[hu]) w' hw') hpw.2
omit X in
lemma qu {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 2)(e:v.Pairwise (λ a b=>e5 (F a) (F b)=true->col a.s≠col b.s)) : qt (v.map F) []=true :=
 x6 v [] [] d (by simp) (by simp) (e.imp λ h hh=>C4 (h (by rwa[gk])))
def xl (G:W->BV)(u:W):BV:=if u.s % 2=0 then G u else s5 (G u)
def vy (σ:ℕ->Bool)(n:ℕ):ℕ:=if σ (n / 2)=decide (n % 2=0) then 1 else 0
omit X in
lemma jd {F:W->BV}{r:Y W}{col:ℕ->ℕ}{c:CmB}{u:W}(h:w8 F r col c):w8 F (u :: r) col c:=by obtain⟨κ,hκ,h1,h2⟩:=h;exact⟨κ,hκ,λ e he=>let ⟨w,hw,hh⟩:=h1 e he;⟨w,by simp[hw],hh⟩,λ e he=>let ⟨w,hw,hh⟩:=h2 e he;⟨w,by simp[hw],hh⟩⟩
omit X in
lemma qv {G:W->BV}{σ:ℕ->J}(j:∀ w n,G {w with s:=n}=G w) :
  ∀ (v r:Y W) (cs:Y CmB),(∀ c∈cs,w8 (xl G) r (vy σ) c) ->
  (∀ w∈v,∀ w'∈r,e5 (G w) (xl G w')=true->vy σ (2*w.s)≠vy σ w'.s) ->
  v.Pairwise (λ a b=>(e5 (G b) (G a)=true->σ b.s≠σ a.s)∧(e5 (G b) (s5 (G a))=true->σ b.s=σ a.s)) ->
  tm (v.map G) cs=true:=by
 intro v;induction v with
 | nil=>intros;rfl
 | cons w v ih =>
  intro r cs hcs hvr hpw;rw[C1] at hpw;have e0:xl G {w with s:=2*w.s}=G w:=by simp[xl,j]
  have e1:xl G {w with s:=2*w.s+1}=s5 (G w):=by simp[xl,j,Nat.add_mod]
  have c0:∀ s,vy σ (2*s)=if σ s=true then 1 else 0:=by intro s;simp[vy]
  have c1:∀ s,vy σ (2*s+1)=if σ s=false then 1 else 0:=by
   intro s;have:(2*s+1) / 2=s:=by omega
   simp[vy,this,Nat.add_mod]
  obtain⟨h,f,d⟩:=gy (ρ:=e5) (F:=xl G) (r:={w with s:=2*w.s+1} :: r) (col:=vy σ) (w:={w with s:=2*w.s})
   (by dsimp only;rw[c0];split_ifs<;>omega)
   (λ w' hw' hc=>by
    simp only[A6] at hw'
    rcases hw' with rfl|hw'
    · dsimp only;rw[c0,c1];cases σ w.s<;>simp
    · rw[e0] at hc;exact hvr w (by simp) w' hw' hc)
   cs [G w] [s5 (G w)] [] (λ c hc=>jd (hcs c hc)) (by simp)
   (by simp only[B1];rintro e rfl;exact⟨_,G7 ..,e0,rfl⟩)
   (by simp only[B1];rintro e rfl;exact⟨_,D3 _ (G7 ..),e1,by dsimp only;rw[c0,c1];cases σ w.s<;>simp⟩)
  rw[e0] at d;change y8 e5 (tm (v.map G)) (G w) cs [G w] [s5 (G w)] []=true;rw[d];refine ih _ h f (λ u hu w' hw' hc=>?_) hpw.2;simp only[A6] at hw'
  rcases hw' with rfl|rfl|hw'
  · rw[e0] at hc;have:=(hpw.1 u hu).1 hc;dsimp only;rw[c0,c0];revert this;cases σ u.s<;>cases σ w.s<;>simp
  · rw[e1] at hc;have:=(hpw.1 u hu).2 hc;dsimp only;rw[c0,c1];revert this;cases σ u.s<;>cases σ w.s<;>simp
  · exact hvr u (by simp[hu]) w' hw' hc
def c7 (o:Nat)(w:W):Bool:=!Nat.beq (Nat.land w.sp0 o) 0&&!Nat.beq (Nat.land w.spN o) 0
omit X in
lemma f7 (o:ℕ)(v:Y W):a7 o v=(v.filter (c7 o)).map (fb o):=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  change @Bool.rec (λ_=>Y BV)
   (@Bool.rec (λ_=>Y BV) (fb o w :: a7 o v) (a7 o v) (Nat.beq (Nat.land w.spN o) 0))
   (a7 o v) (Nat.beq (Nat.land w.sp0 o) 0)=_
  rw[ih,C9];unfold c7
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0<;>simp[h0,h1]
omit X in
lemma m7 {l:ℕ}{w:W}(h:SpOk l w)(i:ℕ) : w.sp0.testBit i=(l.testBit i&&w.s.testBit i&&!w.s.testBit (NN+i)):=by
 rw[h.es0,b5];simp only[b4,B2]
 cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
omit X in
lemma q9 {l:ℕ}{w:W}(h:SpOk l w)(i:ℕ) : w.spN.testBit i=(l.testBit i&&!w.s.testBit i&&w.s.testBit (NN+i)):=by
 rw[h.esN,h.ep,h.eq];simp only[nl,nx,qp,B6,A5,C7]
 cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
omit X in
lemma d7 {l i:ℕ}{v:Y W}{S:I ℕ}(j:aj v S){w:W}(k:w∈v)(f:SpOk l w)(h:(Nat.land w.sp0 (c9 true l v)).testBit i=true) : l.testBit i=true∧Uq NN true S w.s i∧w.s.testBit i=true∧w.s.testBit (NN+i)=false:=by
 simp only[nl,A5,m7 f,A8,D5] at h;obtain⟨⟨⟨d,e⟩,hs2⟩,hoi⟩:=h
 have hu:(Nat.land (sp true l w.s) (c9 true l v)).testBit i=true:=by simp only[nl,A5,b5,b4,B3,d,e,hs2,hoi];rfl
 obtain⟨_,uq⟩:=n7 j k hu;exact⟨d,uq,e,hs2⟩
omit X in
lemma d8 {l i:ℕ}{v:Y W}{S:I ℕ}(j:aj v S){w:W}(k:w∈v)(f:SpOk l w)(h:(Nat.land w.spN (c9 true l v)).testBit i=true) : l.testBit i=true∧Uq NN true S w.s i∧w.s.testBit i=false∧w.s.testBit (NN+i)=true:=by
 simp only[nl,A5,q9 f,A8,D5] at h;obtain⟨⟨⟨d,e⟩,hs2⟩,hoi⟩:=h
 have hu:(Nat.land (sp true l w.s) (c9 true l v)).testBit i=true:=by simp only[nl,A5,b5,b4,B3,d,e,hs2,hoi];rfl
 obtain⟨_,uq⟩:=n7 j k hu;exact⟨d,uq,e,hs2⟩
omit X in
lemma n5 {l o:ℕ}{w:W}(e:SpOk l w):c7 o w=f3 l o w:=by
 have d:Nat.land (Nat.land (sp true l w.s) o) w.s=Nat.land w.sp0 o:=by
  apply A7;intro i;simp only[nl,A5,b5,m7 e,b4,B3]
  cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>cases o.testBit i<;>rfl
 have v:Nat.beq (Nat.land (Nat.land (sp true l w.s) o) w.s) (Nat.land (sp true l w.s) o)=Nat.beq (Nat.land w.spN o) 0:=by
  rw[d];cases h:Nat.beq (Nat.land w.spN o) 0 with
  | true =>
   have h0:w.spN&&&o=0:=A9 h;rw[H4];apply A7;intro i;have b:=congrArg (λ n=>n.testBit i) h0;simp only[A5,H7,q9 e] at b;simp only[nl,A5,m7 e,b5,b4,B3]
   cases f:l.testBit i<;>cases j:w.s.testBit i<;>cases k:w.s.testBit (NN+i)<;>cases u:o.testBit i<;>simp_all
  | false =>
   apply D6.2;intro h1;have h2:=A9 h1
   have h0:w.spN&&&o=0:=by
    apply A7;intro i;have b:=congrArg (λ n=>n.testBit i) h2;simp only[nl,A5,m7 e,b5,b4,B3] at b;simp only[A5,H7,q9 e]
    cases f:l.testBit i<;>cases j:w.s.testBit i<;>cases k:w.s.testBit (NN+i)<;>cases u:o.testBit i<;>simp_all
   rw[show Nat.land w.spN o=0 from h0,E3] at h;simp at h
 unfold c7 f3;dsimp only;rw[bR,bR,v,d]
 cases Nat.beq (Nat.land w.sp0 o) 0<;>cases Nat.beq (Nat.land w.spN o) 0<;>rfl
omit X in
lemma n0 (o:ℕ)(v:Y W):∀ k,a6 o v k=decide (k≤ (v.filter (c7 o)).length):=by
 induction v with
 | nil=>intro k;cases k<;>rfl
 | cons w v ih =>
  intro k
  change(@Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) (a6 o v (Nat.pred k)) true (Nat.beq k 1))
    (a6 o v k) (Nat.beq (Nat.land w.spN o) 0))
   (a6 o v k) (Nat.beq (Nat.land w.sp0 o) 0):J)=_
  rw[C9]
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0
  · have d:c7 o w=true:=by unfold c7;rw[h0,h1];rfl
    simp only[d,ite_true,G4]
    cases k with
    | zero=>change a6 o v 0=_;rw[ih 0];simp
    | succ k' =>
     cases k' with
     | zero=>rfl
     | succ k'' =>
      have e:Nat.beq (k''+2) 1=false:=by rfl
      change @Bool.rec (λ_=>J) (a6 o v (k''+1)) true (Nat.beq (k''+2) 1)=_;rw[e];simp only[ih];simp
  · have d:c7 o w=false:=by unfold c7;rw[h0,h1];rfl
    simp only[d,G1,ite_false];exact ih k
  · have d:c7 o w=false:=by unfold c7;rw[h0,h1];rfl
    simp only[d,G1,ite_false];exact ih k
  · have d:c7 o w=false:=by unfold c7;rw[h0,h1];rfl
    simp only[d,G1,ite_false];exact ih k
omit X in
lemma j5 {l o:ℕ}{v:Y W}(f:∀ w∈v,SpOk l w)(h:a6 o v 2=true):f6 l o v false=true:=by
 rw[n0,F3] at h
 have e:∀ {u:Y W} {seen:J},(∀ w∈u,SpOk l w) ->
   (seen=true∧(u.filter (c7 o)).length ≥ 1∨(u.filter (c7 o)).length ≥ 2) ->
   f6 l o u seen=true:=by
  intro u;induction u with
  | nil=>intro seen _ hs;simp at hs
  | cons w u ih =>
   intro seen hu hs;have hw:=hu w (by simp);have d:∀ x∈u,SpOk l x:=λ x hx=>hu x (by simp[hx]);change(@Bool.rec (λ_=>J) (f6 l o u seen) (@Bool.rec (λ_=>J) (f6 l o u true) true seen) (f3 l o w):J)=true;rw[bR,bR,<-n5 hw];rw[C9] at hs
   cases hb:c7 o w with
   | false =>
    rw[hb] at hs;simp only[G1,ite_false,B2] at hs⊢
    exact ih d hs
   | true =>
    rw[hb] at hs;simp only[ite_true,B3,G4] at hs⊢
    cases seen with
    | true=>rfl
    | false =>
     simp only[B2];refine ih d (A3 ⟨rfl,?_⟩)
     rcases hs with ⟨hc,_⟩|h2;simp at hc;omega
 exact e f (A2 h)
lemma f8 {k t z:ℕ}{v:Y W}{S:I ℕ}(h:StOk P T l k t z v S){w:W}(n:w∈v)(hb:c7 (c9 true l v) w=true):di NN m T S w.s:=by
 unfold c7 at hb;simp only[A8,D5] at hb;have d:(Nat.land w.sp0 (c9 true l v))≠0:=λ e=>by rw[e,E3] at hb;simp at hb
 have f:(Nat.land w.spN (c9 true l v))≠0:=λ e=>by rw[e,E3] at hb;simp at hb
 obtain⟨i,hi⟩:=C5 d;obtain⟨j,hj⟩:=C5 f;obtain⟨li,ui,pi,_⟩:=d7 h.rep n (h.spok w n) hi;obtain⟨lj,uj,pj,_⟩:=d8 h.rep n (h.spok w n) hj;exact⟨i,j,(X.lg i li).1,(X.lg j lj).1,ui,uj,pi,pj⟩
lemma d5 {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(f:a∈v)(hb:b∈v){va vb:J}(h:((bif va then Nat.land a.sp0 (c9 true l v) else Nat.land a.spN (c9 true l v))+AA&&&HX) &&& ((bif vb then Nat.land b.sp0 (c9 true l v) else Nat.land b.spN (c9 true l v))+AA&&&HX)≠0) : n9 NN m T S a.s b.s va vb:=by
 obtain⟨k0,e⟩:=C5 h;simp only[A5,A8] at e;rw[vg] at e;obtain⟨s,j,rfl⟩:=p5 e.1.2
 have n:∀ i,(bif va then Nat.land a.sp0 (c9 true l v) else Nat.land a.spN (c9 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases va with
  | true=>exact(X.lg i (d7 d.rep f (d.spok a f) hi).1).2
  | false=>exact(X.lg i (d8 d.rep f (d.spok a f) hi).1).2
 have u:∀ i,(bif vb then Nat.land b.sp0 (c9 true l v) else Nat.land b.spN (c9 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases vb with
  | true=>exact(X.lg i (d7 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (d8 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨i1,a1,a2,a3⟩:=b9 k6 n j e.1.1;obtain⟨i2,b1,b2,b3⟩:=b9 k6 u j e.2.1
 have qa:l.testBit i1=true∧Uq NN true S a.s i1∧a.s.testBit i1=va:=by
  cases va with
  | true=>obtain⟨l1,u1,p1,_⟩:=d7 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=d8 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
 have qb:l.testBit i2=true∧Uq NN true S b.s i2∧b.s.testBit i2=vb:=by
  cases vb with
  | true=>obtain⟨l2,u2,p2,_⟩:=d7 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
  | false=>obtain⟨l2,u2,p2,_⟩:=d8 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
 refine A3 ⟨i1,i2,(X.lg i1 qa.1).1,(X.lg i2 qb.1).1,?_,qa.2.1,qb.2.1,qa.2.2,qb.2.2⟩;intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').1 _ _ ⟨s,j,a1,a2,b1,b2⟩ qa.1 qb.1
lemma d6 {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(f:a∈v)(hb:b∈v){va vb:J}(h:((bif va then Nat.land a.spN (c9 true l v) else Nat.land a.sp0 (c9 true l v))+AA&&&HY) &&& ((bif vb then Nat.land b.spN (c9 true l v) else Nat.land b.sp0 (c9 true l v))+AA&&&HY)≠0) : n9 NN m T S a.s b.s va vb:=by
 obtain⟨k0,e⟩:=C5 h;simp only[A5,A8] at e;rw[vh] at e;obtain⟨s,j,rfl⟩:=p5 e.1.2
 have n:∀ i,(bif va then Nat.land a.spN (c9 true l v) else Nat.land a.sp0 (c9 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases va with
  | true=>exact(X.lg i (d8 d.rep f (d.spok a f) hi).1).2
  | false=>exact(X.lg i (d7 d.rep f (d.spok a f) hi).1).2
 have u:∀ i,(bif vb then Nat.land b.spN (c9 true l v) else Nat.land b.sp0 (c9 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases vb with
  | true=>exact(X.lg i (d8 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (d7 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨j1,a1,a2,a3⟩:=b9 k7 n j e.1.1;obtain⟨j2,b1,b2,b3⟩:=b9 k7 u j e.2.1
 have qa:l.testBit j1=true∧Uq NN true S a.s j1∧a.s.testBit (NN+j1)=va:=by
  cases va with
  | true=>obtain⟨l1,u1,_,p1⟩:=d8 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,_,p1⟩:=d7 d.rep f (d.spok a f) a3;exact⟨l1,u1,p1⟩
 have qb:l.testBit j2=true∧Uq NN true S b.s j2∧b.s.testBit (NN+j2)=vb:=by
  cases vb with
  | true=>obtain⟨l2,u2,_,p2⟩:=d8 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
  | false=>obtain⟨l2,u2,_,p2⟩:=d7 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
 refine A2 ⟨j1,j2,(X.lg j1 qa.1).1,(X.lg j2 qb.1).1,?_,qa.2.1,qb.2.1,qa.2.2,qb.2.2⟩;intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').2 _ _ ⟨s,j,a1,a2,b1,b2⟩ qa.1 qb.1
omit X in
lemma am {a b:BV}(d:e5 a b=true) : (a.g1x&&&b.g0x≠0∨a.g1y&&&b.g0y≠0∨a.g0x&&&b.g1x≠0∨a.g0y&&&b.g1y≠0) ∨ ((a.g1x&&&b.g1x≠0∨a.g1y&&&b.g1y≠0)∧(a.g0x&&&b.g0x≠0∨a.g0y&&&b.g0y≠0)):=by
 have bn:∀ x:ℕ,Nat.beq x 0=false->x≠0:=λ x h e=>by rw[e,E3] at h;simp at h
 unfold e5 at d;simp only[bR,nl] at d
 cases h1:Nat.beq (a.g1x&&&b.g0x) 0
 · exact A3 (A3 (bn _ h1))
 cases h2:Nat.beq (a.g1y&&&b.g0y) 0
 · exact A3 (A2 (A3 (bn _ h2)))
 cases h3:Nat.beq (a.g0x&&&b.g1x) 0
 · exact A3 (A2 (A2 (A3 (bn _ h3))))
 cases h4:Nat.beq (a.g0y&&&b.g1y) 0
 · exact A3 (A2 (A2 (A2 (bn _ h4))))
 rw[h1,h2,h3,h4] at d;simp only[B3] at d
 cases h5:Nat.beq (a.g1x&&&b.g1x) 0
 · rw[h5] at d;simp only[B2] at d
   cases h7:Nat.beq (a.g0x&&&b.g0x) 0
   · exact A2 ⟨A3 (bn _ h5),A3 (bn _ h7)⟩
   cases h8:Nat.beq (a.g0y&&&b.g0y) 0
   · exact A2 ⟨A3 (bn _ h5),A2 (bn _ h8)⟩
   rw[h7,h8] at d;simp at d
 · cases h6:Nat.beq (a.g1y&&&b.g1y) 0
   · rw[h5,h6] at d;simp only[B3,B2] at d
     cases h7:Nat.beq (a.g0x&&&b.g0x) 0
     · exact A2 ⟨A2 (bn _ h6),A3 (bn _ h7)⟩
     cases h8:Nat.beq (a.g0y&&&b.g0y) 0
     · exact A2 ⟨A2 (bn _ h6),A2 (bn _ h8)⟩
     rw[h7,h8] at d;simp at d
   · rw[h5,h6] at d;simp at d
lemma s0 {k t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S){a b:W}(d:a∈v)(hb:b∈v)(f:e5 (fb (c9 true l v) a) (fb (c9 true l v) b)=true) : je NN m T S a.s b.s:=by
 rcases am f with (h|h|h|h)|⟨h1|h1,h2|h2⟩
 · exact A3 (d5 X e d hb (va:=true) (vb:=false) h)
 · exact A3 (d6 X e d hb (va:=true) (vb:=false) h)
 · exact A2 (A3 (d5 X e d hb (va:=false) (vb:=true) h))
 · exact A2 (A3 (d6 X e d hb (va:=false) (vb:=true) h))
 · exact A2 (A2 ⟨d5 X e d hb (va:=true) (vb:=true) h1,d5 X e d hb (va:=false) (vb:=false) h2⟩)
 · exact A2 (A2 ⟨d5 X e d hb (va:=true) (vb:=true) h1,d6 X e d hb (va:=false) (vb:=false) h2⟩)
 · exact A2 (A2 ⟨d6 X e d hb (va:=true) (vb:=true) h1,d5 X e d hb (va:=false) (vb:=false) h2⟩)
 · exact A2 (A2 ⟨d6 X e d hb (va:=true) (vb:=true) h1,d6 X e d hb (va:=false) (vb:=false) h2⟩)
lemma cc {k t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S){a b:W}(d:a∈v)(hb:b∈v)(f:e5 (fb (c9 true l v) a) (s5 (fb (c9 true l v) b))=true):Cf NN m T S a.s b.s true:=by
 rcases am f with (h|h|h|h)|⟨h1|h1,h2|h2⟩
 · exact A3 (d5 X e d hb (va:=true) (vb:=true) h)
 · exact A3 (d6 X e d hb (va:=true) (vb:=true) h)
 · exact A2 (A3 (d5 X e d hb (va:=false) (vb:=false) h))
 · exact A2 (A3 (d6 X e d hb (va:=false) (vb:=false) h))
 · exact A2 (A2 ⟨d5 X e d hb (va:=true) (vb:=false) h1,d5 X e d hb (va:=false) (vb:=true) h2⟩)
 · exact A2 (A2 ⟨d5 X e d hb (va:=true) (vb:=false) h1,d6 X e d hb (va:=false) (vb:=true) h2⟩)
 · exact A2 (A2 ⟨d6 X e d hb (va:=true) (vb:=false) h1,d5 X e d hb (va:=false) (vb:=true) h2⟩)
 · exact A2 (A2 ⟨d6 X e d hb (va:=true) (vb:=false) h1,d6 X e d hb (va:=false) (vb:=true) h2⟩)
lemma lh {k k' t z:ℕ}{v:Y W}{S:I ℕ}(j:StOk P T l k t z v S)(hm:Min R m T k' t S)(ht:0< t) : ∃ f:ℕ->ℕ,(∀ w∈v.filter (c7 (c9 true l v)),f w.s< k'+1 - t - S.card) ∧ ∀ a∈v.filter (c7 (c9 true l v)),∀ b∈v.filter (c7 (c9 true l v)),a.s≠b.s -> tn (fb (c9 true l v) a) (fb (c9 true l v) b)=true->f a.s≠f b.s:=by
 obtain⟨f,σ,h⟩:=jk (N:=NN) hm.1 hm.2 ht
 have hb:∀ {w},w∈v.filter (c7 (c9 true l v))->w∈v∧w.s∈S∧di NN m T S w.s:=λ hw =>
  ⟨F5 hw,j.rep.mem.2 ⟨_,F5 hw,rfl⟩,f8 X j (F5 hw) (C6.1 hw).2⟩
 refine⟨f,λ w hw=>(h _ (hb hw).2.1 (hb hw).2.2).1,λ a ha b hb' hab hc hf=>?_⟩;obtain⟨d,n,ba⟩:=hb ha;obtain⟨e,u,bb⟩:=hb hb';simp only[tn,A8] at hc;have q:=(h _ n ba).2 _ u hab bb hf;have h2:=(q true (cc X j d e hc.2)).1;rw[(q false (s0 X j d e hc.1)).1] at h2;simp at h2
lemma dx {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(e:a∈v)(hb:b∈v){pa pb:J}(n:k9 ((bif pa then Nat.land a.sp0 (c9 true l v) else Nat.land a.spN (c9 true l v))+AA) ((bif pb then Nat.land b.sp0 (c9 true l v) else Nat.land b.spN (c9 true l v))+AA)=true) : Ht NN m T true S a.s b.s:=by
 obtain⟨⟨s,f,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=y5 n
 have h:∀ i,(bif pa then Nat.land a.sp0 (c9 true l v) else Nat.land a.spN (c9 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases pa with
  | true=>exact(X.lg i (d7 d.rep e (d.spok a e) hi).1).2
  | false=>exact(X.lg i (d8 d.rep e (d.spok a e) hi).1).2
 have j:∀ i,(bif pb then Nat.land b.sp0 (c9 true l v) else Nat.land b.spN (c9 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases pb with
  | true=>exact(X.lg i (d7 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (d8 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨i1,a1,a2,a3⟩:=b9 k6 h f x1;obtain⟨i2,b1,b2,b3⟩:=b9 k6 j f x2;obtain⟨j1,c1,c2,c3⟩:=b9 k7 h hs2 y1;obtain⟨j2,d1,d2,d3⟩:=b9 k7 j hs2 y2
 have qa:∀ {i},(bif pa then Nat.land a.sp0 (c9 true l v) else Nat.land a.spN (c9 true l v)).testBit i=true ->
   l.testBit i=true∧Uq NN true S a.s i∧a.s.testBit i=pa:=by
  intro i hi;cases pa with
  | true=>obtain⟨l1,u1,p1,_⟩:=d7 d.rep e (d.spok a e) hi;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=d8 d.rep e (d.spok a e) hi;exact⟨l1,u1,p1⟩
 have qb:∀ {i},(bif pb then Nat.land b.sp0 (c9 true l v) else Nat.land b.spN (c9 true l v)).testBit i=true ->
   l.testBit i=true∧Uq NN true S b.s i∧b.s.testBit i=pb:=by
  intro i hi;cases pb with
  | true=>obtain⟨l1,u1,p1,_⟩:=d7 d.rep hb (d.spok b hb) hi;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=d8 d.rep hb (d.spok b hb) hi;exact⟨l1,u1,p1⟩
 obtain⟨l1,u1,p1⟩:=qa a3;obtain⟨l2,u2,p2⟩:=qb b3;obtain⟨l3,u3,p3⟩:=qa c3;obtain⟨l4,u4,p4⟩:=qb d3;refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').1 _ _ ⟨s,f,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
omit X in
lemma kf (f e:ℕ):lq (i0 f) (i0 e)=k9 f e:=by
 have ex:(f&&&HX)&&&(e&&&HX)=(f&&&HX)&&&e:=by rw[<-E9,Nat.and_right_comm f HX e,E9,H6,Nat.and_right_comm]
 have ey:(f&&&HY)&&&(e&&&HY)=(f&&&e)&&&HY:=by rw[<-E9,Nat.and_right_comm f HY e,E9,H6]
 unfold lq i0 k9;simp only[nl];rw[ex,ey]
omit X in
lemma y6 {f:ℕ}{m:Y ℕ}(h:∀ e∈m,k9 f e=false) : m9 (i0 f) (m.map i0)=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>change(@Bool.rec (λ_=>J) (m9 (i0 f) (m.map i0)) true (lq (i0 f) (i0 e)):J)=false;rw[bR,kf,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
omit X in
lemma s6 {l o:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : a6 o v 1=k3 l o v:=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  have hw:=e w (by simp);have d:∀ u∈v,SpOk l u:=λ u hu=>e u (by simp[hu]);have hb:c7 o w=f3 l o w:=n5 hw;rw[n0,C9];change _=(@Bool.rec (λ_=>J) (k3 l o v) true (f3 l o w):J);rw[bR,<-hb]
  cases f:c7 o w
  · simp only[B2,G1,ite_false];rw[<-ih d,n0]
  · simp only[B3,ite_true,G4,F3];omega
omit X in
lemma ax {o:ℕ}{v:Y W}{m:Y ℕ}(h:v.Pairwise (λ a b => ∀ pa pb:J,k9 ((bif pa then Nat.land a.sp0 o else Nat.land a.spN o)+AA) ((bif pb then Nat.land b.sp0 o else Nat.land b.spN o)+AA)=false))(n:∀ f∈m,∀ w∈v,∀ p:J,k9 ((bif p then Nat.land w.sp0 o else Nat.land w.spN o)+AA) f=false) : n8 o v (m.map i0)=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[C1] at h
  change(@Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (n8 o v (i0 (Nat.add (Nat.land w.spN o) AA) :: i0 (Nat.add (Nat.land w.sp0 o) AA) :: m.map i0)) true (m9 (i0 (Nat.add (Nat.land w.spN o) AA)) (m.map i0)))
     (n8 o v (i0 (Nat.add (Nat.land w.sp0 o) AA) :: m.map i0)) (Nat.beq (Nat.land w.spN o) 0))
    true (m9 (i0 (Nat.add (Nat.land w.sp0 o) AA)) (m.map i0)))
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) (n8 o v (i0 (Nat.add (Nat.land w.spN o) AA) :: m.map i0)) true (m9 (i0 (Nat.add (Nat.land w.spN o) AA)) (m.map i0)))
    (n8 o v (m.map i0)) (Nat.beq (Nat.land w.spN o) 0))
   (Nat.beq (Nat.land w.sp0 o) 0):J)=false
  have j:m9 (i0 (Nat.add (Nat.land w.sp0 o) AA)) (m.map i0)=false :=y6 λ f hf=>n f hf w (by simp) true
  have k:m9 (i0 (Nat.add (Nat.land w.spN o) AA)) (m.map i0)=false :=y6 λ f hf=>n f hf w (by simp) false
  have d:∀ (p0:J) (m':Y ℕ),
    (∀ f∈m',∀ u∈v,∀ p:J,k9 ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false) ->
    ∀ f∈((bif p0 then Nat.land w.sp0 o else Nat.land w.spN o)+AA) :: m',
    ∀ u∈v,∀ p:J,k9 ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false:=by
   intro p0 m' hm' f hf u hu p;simp only[A6] at hf
   rcases hf with rfl|hf
   · rw[l0];exact h.1 u hu p0 p
   · exact hm' f hf u hu p
  have e:∀ f∈m,∀ u∈v,∀ p:J,k9 ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false :=λ f hf u hu p=>n f hf u (by simp[hu]) p
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0
  · simp only[j,k];exact ih h.2 (d false _ (d true m e))
  · simp only[j];exact ih h.2 (d true m e)
  · simp only[k];exact ih h.2 (d false m e)
  · exact ih h.2 e
omit X in
lemma y9 {α β:Type}(f:α->β)(d:Y α):kg f d=d.map f:=by
 induction d with
 | nil=>rfl
 | cons x r ih=>change f x :: kg f r=_;rw[ih];rfl
omit X in
lemma uk {α:Type}(p:α->J)(d:Y α):wl p d=d.any p:=by
 induction d with
 | nil=>rfl
 | cons x r ih=>change(p x||wl p r)=_;rw[ih];rfl
omit X in
lemma wt (l:ℕ)(d:Y (W × ℕ)):ls l d=Nat.xor l (yr (d.map (λ x=>g0 x.1 x.2))):=by unfold ls;rw[y9]
omit X in
lemma iz (l:ℕ)(d:Y (W × ℕ)) : ei l d=d.map (λ x=>(x.1,ww x.1 x.2 (Nat.land (g0 x.1 x.2) (ls l d)))):=by unfold ei;simp only[y9]
omit X in
lemma ux (l:ℕ)(d:Y (W × ℕ)):kv l d=(!Nat.beq (th (d.map (λ x=>g0 x.1 x.2))) l || d.any (λ x=>!Nat.beq (Nat.land (Nat.land (g0 x.1 x.2) (ls l d)) x.1.sp0) 0 && !Nat.beq (Nat.land (Nat.land (g0 x.1 x.2) (ls l d)) x.1.spN) 0)):=by unfold kv;simp only[y9,uk]
omit X in
lemma db (w:W)(p:ℕ):(p=1∧g0 w p=w.sp0)∨(p=2∧g0 w p=w.spN) ∨ (p≠1∧p≠2∧g0 w p=Nat.lor w.sp0 w.spN):=by
 rcases (show p=1∨p=2∨(p≠1∧p≠2) by omega) with rfl|rfl|⟨hp1,hp2⟩
 · exact A3 ⟨rfl,rfl⟩
 · exact A2 (A3 ⟨rfl,rfl⟩)
 · have e1:Nat.beq p 1=false:=D6.2 (λ e=>hp1 (A9 e));have e2:Nat.beq p 2=false:=D6.2 (λ e=>hp2 (A9 e));refine A2 (A2 ⟨hp1,hp2,?_⟩);unfold g0;rw[e1,e2]
omit X in
lemma cz {l:ℕ}{w:W}(d:SpOk l w)(p i:ℕ)(h:(g0 w p).testBit i=true) : l.testBit i=true∧(p=1->c5 NN true w.s i=true)∧(p=2->c5 NN false w.s i=true):=by
 have h0:=m7 d i;have hN:=q9 d i
 rcases db w p with ⟨rfl,e⟩|⟨rfl,e⟩|⟨hp1,hp2,e⟩<;>rw[e] at h
 · rw[h0] at h;simp only[A8,D5] at h;exact⟨h.1.1,λ_=>by simp[c5,h.1.2,h.2],λ e=>by simp at e⟩
 · rw[hN] at h;simp only[A8,D5] at h;exact⟨h.1.1,λ e=>by simp at e,λ_=>by simp[c5,h.1.2,h.2]⟩
 · rw[no,C8] at h;refine⟨?_,λ e=>absurd e hp1,λ e=>absurd e hp2⟩
   rcases Bool.or_eq_true_iff.1 h with h|h
   · rw[h0] at h;simp only[A8] at h;exact h.1.1
   · rw[hN] at h;simp only[A8] at h;exact h.1.1
omit X in
lemma mc {l:ℕ}{w:W}(h:SpOk l w){p i:ℕ}{b:J}(j:(p=1->b=true)∧(p=2->b=false))(d:l.testBit i=true)(f:c5 NN b w.s i=true):(g0 w p).testBit i=true:=by
 have h0:=m7 h i;have hN:=q9 h i
 cases b<;>simp only[c5,B3,B2,A8,D5] at f <;>
  rcases db w p with ⟨rfl,e⟩|⟨rfl,e⟩|⟨hp1,hp2,e⟩<;>rw[e]
 · simp at j
 · rw[hN,d,f.1,f.2];rfl
 · rw[no,C8,hN,d,f.1,f.2];simp
 · rw[h0,d,f.1,f.2];rfl
 · simp at j
 · rw[no,C8,h0,d,f.1,f.2];simp
omit X in
lemma fe (d:Y ℕ)(i:ℕ):(th d).testBit i=true ↔ ∃ x∈d,x.testBit i=true:=by
 induction d with
 | nil=>simp[th]
 | cons x r ih =>change(Nat.lor x (th r)).testBit i=true ↔ _;rw[no,C8,E4,ih];simp
omit X in
lemma vd (d:Y ℕ)(i:ℕ)(h:(yr d).testBit i=false) : d.Pairwise (λ a b=>¬ (a.testBit i=true∧b.testBit i=true)):=by
 induction d with
 | nil=>simp
 | cons x r ih =>change(Nat.lor (Nat.land x (th r)) (yr r)).testBit i=false at h;rw[no,C8,Bool.or_eq_false_iff,nl,A5] at h;rw[C1];refine⟨λ b hb hh=>?_,ih h.2⟩;have:(th r).testBit i=true:=(fe r i).2 ⟨b,hb,hh.2⟩;rw[hh.1,this] at h;simp at h
omit X in
lemma iu {o:ℕ}{d:Y (W × ℕ)}{m:Y ℕ}(e:d.Pairwise (λ a b=>k9 (Nat.add (Nat.land (g0 b.1 b.2) o) AA) (Nat.add (Nat.land (g0 a.1 a.2) o) AA)=false))(h:∀ f∈m,∀ x∈d,k9 f (Nat.add (Nat.land (g0 x.1 x.2) o) AA)=false) : eg o d m=false:=by
 induction d generalizing m with
 | nil=>rfl
 | cons x d ih =>
  rw[C1] at e
  change @Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J) (eg o d (Nat.add (Nat.land (g0 x.1 x.2) o) AA :: m)) true
    (m5 (Nat.add (Nat.land (g0 x.1 x.2) o) AA) m))
   (eg o d m) (Nat.beq (Nat.land (g0 x.1 x.2) o) 0)=false
  cases Nat.beq (Nat.land (g0 x.1 x.2) o) 0 with
  | true=>exact ih e.2 (λ f hf u hu'=>h f hf u (by simp[hu']))
  | false =>
   rw[v9 (λ f hf=>by rw[l0];exact h f hf x (by simp))]
   exact ih e.2 (λ f hf u hu'=>by
    simp only[A6] at hf
    rcases hf with rfl|hf
    · rw[l0];exact e.1 u hu'
    · exact h f hf u (by simp[hu']))
lemma t7 {π:ℕ->J}{k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){f:Y (W × ℕ)}(hf:f.map Prod.fst=v)(hc:∀ x∈f,(x.2=1->π x.1.s=true)∧(x.2=2->π x.1.s=false))(h0:∀ i,Lg NN m T i->∃ w∈S,c5 NN (π w) w i=true){x:W × ℕ}(hx:x∈f){i:ℕ}(hi:(Nat.land (g0 x.1 x.2) (ls l f)).testBit i=true) : l.testBit i=true∧dp NN π S x.1.s i:=by
 have h4:∀ y∈f,y.1∈v:=λ y hy=>by rw[<-hf];exact B9 hy
 have h1:∀ y∈f,SpOk l y.1:=λ y hy=>hs.spok _ (h4 y hy);rw[nl,A5,A8] at hi;obtain⟨e,-,-⟩:=cz (h1 x hx) _ _ hi.1
 have h6:(yr (f.map (λ x=>g0 x.1 x.2))).testBit i=false:=by have h2:=hi.2;rw[wt] at h2;rw[nx,B6,e] at h2;simpa using h2
 have h5:=D4.1 (vd _ i h6)
 have h9:Std.Symm (λ a b:W × ℕ=>¬ ((g0 a.1 a.2).testBit i=true∧(g0 b.1 b.2).testBit i=true)) :=⟨λ a b h h'=>h ⟨h'.2,h'.1⟩⟩
 have j:∀ c∈S,c5 NN (π c) c i=true->∃ y∈f,y.1.s=c∧(g0 y.1 y.2).testBit i=true:=by intro c hcS hcp;obtain⟨w,hw,rfl⟩:=hs.rep.mem.1 hcS;rw[<-hf] at hw;obtain⟨y,hy,rfl⟩:=D2.1 hw;exact⟨y,hy,rfl,mc (h1 y hy) (hc y hy) e hcp⟩
 have d:∀ y∈f,(g0 y.1 y.2).testBit i=true->y=x:=by intro y hy u;by_contra hne;exact h5.forall hy hx hne ⟨u,hi.1⟩
 obtain⟨w0,h7,n⟩:=h0 i (X.lg i e).1;obtain⟨y0,h8,e0,h3⟩:=j w0 h7 n;have:=d y0 h8 h3;subst this;refine⟨e,by rw[<-e0] at n;exact n,λ c hcS hne=>?_⟩;by_contra hcp;rw[E0] at hcp;obtain⟨y,hy,ey,u⟩:=j c hcS hcp;exact hne (by rw[<-ey,d y hy u])
lemma cx {π:ℕ->J}{k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){h:Y (W × ℕ)}(n:h.map Prod.fst=v)(hc:∀ x∈h,(x.2=1->π x.1.s=true)∧(x.2=2->π x.1.s=false))(d:∀ i,Lg NN m T i->∃ w∈S,c5 NN (π w) w i=true):kv l h=false:=by
 have h1:∀ y∈h,y.1∈v:=λ y hy=>by rw[<-n];exact B9 hy
 have f:∀ y∈h,SpOk l y.1:=λ y hy=>hs.spok _ (h1 y hy)
 have h0:th (h.map (λ x=>g0 x.1 x.2))=l:=by
  apply A7;intro i
  cases e:l.testBit i with
  | false =>
   cases hb:(th (h.map (λ x=>g0 x.1 x.2))).testBit i with
   | false=>rfl
   | true =>obtain⟨u,hu,h3⟩:=(fe _ i).1 hb;obtain⟨y,hy,rfl⟩:=D2.1 hu;rw[(cz (f y hy) _ _ h3).1] at e;simp at e
  | true =>obtain⟨w0,h4,h2⟩:=d i (X.lg i e).1;obtain⟨w,hw,rfl⟩:=hs.rep.mem.1 h4;rw[<-n] at hw;obtain⟨y,hy,rfl⟩:=D2.1 hw;exact(fe _ i).2 ⟨_,B9 hy,mc (f y hy) (hc y hy) e h2⟩
 rw[ux];rw[h0,show Nat.beq l l=true from E3 l,J8,Bool.false_or,List.any_eq_false];intro x hx hb;simp only[A8,D5] at hb;obtain⟨i,hi⟩:=C5 (J1 hb.1);obtain⟨j,hj⟩:=C5 (J1 hb.2);rw[nl,A5] at hi hj;simp only[A8] at hi hj;have u1:=(t7 X hs n hc d hx hi.1).2.1;have u2:=(t7 X hs n hc d hx hj.1).2.1;have b1:=g5 u1;have b2:=g5 u2;rw[m7 (f x hx)] at hi;rw[q9 (f x hx)] at hj;simp only[A8,D5] at hi hj;rw[hi.2.1.2] at b1;rw[hj.2.1.2] at b2;rw[<-b1] at b2;simp at b2
lemma la {π:ℕ->J}{k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){h:Y (W × ℕ)}(u:h.map Prod.fst=v)(n:∀ x∈h,(x.2=1->π x.1.s=true)∧(x.2=2->π x.1.s=false))(d:∀ i,Lg NN m T i->∃ w∈S,c5 NN (π w) w i=true) : ∀ y∈ei l h,(y.2=1->π y.1.s=true)∧(y.2=2->π y.1.s=false):=by
 have h3:∀ y∈h,y.1∈v:=λ y hy=>by rw[<-u];exact B9 hy
 have j:∀ y∈h,SpOk l y.1:=λ y hy=>hs.spok _ (h3 y hy);intro y hy;rw[iz] at hy;obtain⟨x,hx,rfl⟩:=D2.1 hy;simp only;unfold ww
 cases h0:Nat.beq x.2 0 with
 | false=>exact n x hx
 | true =>
  dsimp only
  cases h1:Nat.beq (Nat.land (Nat.land (g0 x.1 x.2) (ls l h)) x.1.sp0) 0 with
  | false =>
   dsimp only;refine⟨λ_=>?_,λ e=>by simp at e⟩
   have f:=J1 h1;obtain⟨i,hi⟩:=C5 f;rw[nl,A5,A8] at hi;have b1:=g5 (t7 X hs u n d hx hi.1).2.1;rw[m7 (j x hx)] at hi;simp only[A8,D5] at hi;rw[hi.2.1.2] at b1;exact b1.symm
  | true =>
   dsimp only
   cases h2:Nat.beq (Nat.land (Nat.land (g0 x.1 x.2) (ls l h)) x.1.spN) 0 with
   | true=>dsimp only;exact⟨λ e=>by simp at e,λ e=>by simp at e⟩
   | false =>
    dsimp only;refine⟨λ e=>by simp at e,λ_=>?_⟩
    have f:=J1 h2;obtain⟨i,hi⟩:=C5 f;rw[nl,A5,A8] at hi;have b1:=g5 (t7 X hs u n d hx hi.1).2.1;rw[q9 (j x hx)] at hi;simp only[A8,D5] at hi;rw[hi.2.1.2] at b1;exact b1.symm
lemma sx {π:ℕ->J}{k t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S){f:Y (W × ℕ)}(u:f.map Prod.fst=v)(hc:∀ x∈f,(x.2=1->π x.1.s=true)∧(x.2=2->π x.1.s=false))(d:∀ i,Lg NN m T i->∃ w∈S,c5 NN (π w) w i=true)(j:∀ {i1 i2 j1 j2 a b:ℕ},Lg NN m T i1->Lg NN m T i2->Lg NN m T j1->Lg NN m T j2 -> a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2)) -> dp NN π S a i1->dp NN π S b i2->dp NN π S a j1->dp NN π S b j2->False) : eg (ls l f) f []=false:=by
 have h:∀ y∈f,y.1∈v:=λ y hy=>by rw[<-u];exact B9 hy
 apply iu _ (by simp)
 have h0:f.Pairwise (λ a b=>a.1.s≠b.1.s):=by have h1:=e.rep.1;rw[<-u,List.map_map] at h1;exact D4.1 h1
 refine h0.imp_of_mem λ{a b} ha hb' hab=>?_;by_contra hhit;rw[E0] at hhit;obtain⟨⟨s,n,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=y5 hhit
 have hu:∀ y∈f,∀ i,(Nat.land (g0 y.1 y.2) (ls l f)).testBit i=true->AA.testBit i=true:=by intro y hy i hi;rw[nl,A5,A8] at hi;exact(X.lg i (cz (e.spok _ (h y hy)) _ _ hi.1).1).2
 obtain⟨i2,b1,b2,b3⟩:=b9 k6 (hu b hb') n x1;obtain⟨i1,a1,a2,a3⟩:=b9 k6 (hu a ha) n x2;obtain⟨j2,d1,d2,d3⟩:=b9 k7 (hu b hb') hs2 y1;obtain⟨j1,c1,c2,c3⟩:=b9 k7 (hu a ha) hs2 y2;obtain⟨l1,u1⟩:=t7 X e u hc d ha a3;obtain⟨l2,u2⟩:=t7 X e u hc d hb' b3;obtain⟨l3,u3⟩:=t7 X e u hc d ha c3;obtain⟨l4,u4⟩:=t7 X e u hc d hb' d3
 have g1:∀ w∈S,w.testBit i1=w.testBit i2:=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').1 _ _ ⟨s,n,a1,a2,b1,b2⟩ l1 l2
 have g2:∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
 exact j (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
  (e.rep.mem.2 ⟨a.1,h a ha,rfl⟩) (e.rep.mem.2 ⟨b.1,h b hb',rfl⟩) hab g1 g2 u1 u2 u3 u4
lemma ye {t k k' z:ℕ}{v:Y W}{S:I ℕ}(j:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k)(hn:v.length+t=k+1):ut l 4 (kg (λ w=>(w,0)) v)=false:=by
 have h1:=hm.size;have u:=j.rep.card;have f:S.card+t=k'+1:=by omega
 obtain⟨π,d,h⟩:=ag (N:=NN) hm.1 hm.2 f
 suffices H:∀ n (vp:Y (W × ℕ)),vp.map Prod.fst=v ->
   (∀ x∈vp,(x.2=1->π x.1.s=true)∧(x.2=2->π x.1.s=false))->ut l n vp=false by
  refine H 4 _ (by rw[y9];simp[Function.comp_def]) ?_;intro x hx;rw[y9] at hx;simp only[D2] at hx;obtain⟨w,_,rfl⟩:=hx;exact⟨λ e=>by simp at e,λ e=>by simp at e⟩
 intro n
 induction n with
 | zero =>intro vp hf hc;change(kv l vp||eg (ls l vp) vp [])=false;rw[cx X j hf hc d,sx X j hf hc d h];rfl
 | succ n ih =>
  intro vp hf hc;change(kv l vp||ut l n (ei l vp))=false;have h0:(ei l vp).map Prod.fst=v:=by rw[<-hf,iz];simp[Function.comp_def]
  rw[cx X j hf hc d,ih _ h0 (la X j hf hc d)];rfl
lemma l9 {k k' t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k) : ∃ y,(∀ F:ℕ->J,ga t l (k+1 - t) v F=F y)∧(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):=by
 have hsz:=hm.size;have hcard:=hs.rep.card;let d:=pos' t;let o:=c9 d l v;let v':=v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0));let F0:W->ℕ:=λ w=>ap d l o w;have n:v'.Sublist v:=E6
 have a3:∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k'+1∧(∀ a∈S,f a≤ x) ∧
   v'.Pairwise (λ a b=>k9 (F0 a) (F0 b)=true->f a.s≠f b.s):=by
  obtain⟨x,f,q1,q2,q3⟩:=gg (N:=NN) (e:=d) hm.1 hm.2 (by
   rcases G6 t with h|h;exact A2 h;exact A3 (by simp[d,pos',h]))
  have c3:v.Pairwise (λ a b=>a.s≠b.s):=D4.1 hs.rep.1;refine⟨x,f,q1,q2,(c3.sublist n).imp_of_mem λ{a b} ha hb hab hh=>?_⟩;exact q3 a.s (hs.rep.mem.2 ⟨a,n.subset ha,rfl⟩) b.s (hs.rep.mem.2 ⟨b,n.subset hb,rfl⟩) hab (rp X hs (n.subset ha) (n.subset hb) hh)
 let o1:=c9 true l v;let vb:=v.filter (c7 o1);let FB:W->BV:=fb o1;have u:vb.Sublist v:=E6
 have u0:∀ {x:J},(d&&x)=true->0< t∧o=o1:=by
  intro x hx;have h9:d=true:=by simp only[A8] at hx;exact hx.1
  exact⟨by revert h9;dsimp only[d,pos'];simp,by dsimp only[o,o1];rw[h9]⟩
 have a1:t=1->∃ (x:ℕ) (f:ℕ->ℕ),S.card+x=k'∧(∀ w∈vb,f w.s< x) ∧
   vb.Pairwise (λ a b=>e5 (FB a) (FB b)=true->f a.s≠f b.s):=by
  rintro rfl;obtain⟨x,f,q1,q2,q3⟩:=wb (N:=NN) hm.1 hm.2;have c3:v.Pairwise (λ a b=>a.s≠b.s):=D4.1 hs.rep.1;refine⟨x,f,q1,λ w hw=>?_,(c3.sublist u).imp_of_mem λ{a b} ha hb hab hc=>?_⟩
  · have hwv:=u.subset hw;have hwb:c7 o1 w=true:=(C6.1 hw).2;exact q2 w.s (hs.rep.mem.2 ⟨w,hwv,rfl⟩) (f8 X hs hwv hwb)
  · have q4:=u.subset ha;have q5:=u.subset hb
    exact q3 a.s (hs.rep.mem.2 ⟨a,q4,rfl⟩) b.s (hs.rep.mem.2 ⟨b,q5,rfl⟩) hab
     (f8 X hs q4 (C6.1 ha).2) (f8 X hs q5 (C6.1 hb).2)
     (s0 X hs q4 q5 hc)
 have e:∀ F:ℕ->J,ga t l (k+1 - t) v F =
   bif Nat.beq v.length (k+1 - t) then (bif (pos' t&&a6 o v 1) then false else (bif w7 (pos' t) o v [] then false else yt (pos' t) l v (F 0))) else
   (bif Nat.beq (v.length+1) (k+1 - t) then
    (bif Nat.beq t 1 then
     ((λ bs=>@List.rec _ (λ_=>J) (z6 true o v F)
      (λ_ t1 _=>@List.rec _ (λ_=>J)
       (bif n8 o v [] then false else F 0)
       (λ_ _ _=>bif qr bs then false else (bif n8 o v [] then false else F 1)) t1) bs) (a7 o v))
    else (bif (d&&a6 o v 1) then (bif n8 o v [] then false else yu o v (z6 d o v F)) else z6 d o v F)) else
   (bif Nat.beq (v.length+2) (k+1 - t) then
    (bif Nat.ble 3 v.length then
     (bif (bif Nat.beq t 1 then (bif a6 o v 3 then (bif qt (a7 o v) [] then false else true) else false) else (bif (d&&a6 o v 3) then (bif ji tn (a7 o v) [] then false else true) else false)) then false else
      (bif Nat.ble 4 v.length then (bif rg (v'.map F0) then false else F 0) else F 0))
    else F 0) else
   (bif Nat.beq (v.length+3) (k+1 - t) then
    (bif Nat.ble 4 v.length then
     (bif (bif Nat.beq t 1 then (bif a6 o v 4 then lk (a7 o v) else false) else (bif (d&&a6 o v 4) then gh tn (a7 o v) else false)) then false else
      (bif Nat.ble 5 v.length then (bif rh (v'.map F0) then false else F 0) else F 0))
    else F 0) else
   (bif Nat.beq (v.length+4) (k+1 - t) then (bif Nat.ble 6 v.length then (bif tp (v'.map F0) then false else F 0) else F 0) else F 0)))):=by
  intro F;have z0:pos t=pos' t:=by cases t<;>simp[pos,pos']
  unfold ga;rw[z0,e6 X hs hm hk];unfold yq;simp only[z0,mg hs.spok,aq hs.spok,bR,m6];rfl
 cases h1:Nat.beq v.length (k+1 - t) with
 | true =>
  have h1':=A9 h1;have hr:=uw X hs hm hk (by omega)
  have y0:(pos' t&&a6 o v 1)=false:=by
   rw[s6 hs.spok]
   cases h9:pos' t with
   | false=>rfl
   | true=>rw[G9];exact en X hs hm hk (by omega) h9
  have h41:∀ b,yt (pos' t) l v b=b:=λ b=>by
   unfold yt;rw[ye X hs hm hk (by omega)];cases pos' t<;>rfl
  exact⟨0,λ F=>by rw[e,h1,y0,hr,h41];rfl,A3 rfl⟩
 | false =>
  cases h2:Nat.beq (v.length+1) (k+1 - t) with
  | true =>
   have h2':=A9 h2
   have a4:∃ y,(∀ F:ℕ->J,z6 d o v F=F y) ∧
     (y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):=by
    have c0:∀ F:ℕ->J,z6 d o v F =
      (bif z9 (v'.map F0) then (bif (pos' t&&a6 o v 2) then F 1 else F 0) else
       (λ r=>bif Nat.beq r 0 then false else bif Nat.beq r 1 then (bif (pos' t&&a6 o v 2) then F 1 else F 0) else F 1) (gf (v'.map F0) [])):=by
     intro F;unfold z6;simp only[aq hs.spok,bR];rfl
    cases q7:z9 (v'.map F0) with
    | true =>
     cases hg:(pos' t&&a6 o v 2) with
     | false=>exact⟨0,λ F=>by rw[c0,q7,hg];rfl,A3 rfl⟩
     | true =>
      obtain⟨h9,v2⟩:pos' t=true∧a6 o v 2=true:=by simpa using hg
      exact⟨1,λ F=>by rw[c0,q7,hg];rfl,A2 ⟨rfl,by omega,ac X hs hm (by omega) h9 (j5 hs.spok v2)⟩⟩
    | false =>
     obtain⟨x,f,q1,q2,q3⟩:=a3
     have c4:v'.Pairwise (λ a b=>k9 (F0 b) (F0 a)=true->f b.s≠f a.s) :=q3.imp λ h hh=>C4 (h (by rwa[l0]))
     have y2:(v'++[]).Nodup:=by simpa using hs.rep.nodup.sublist n
     obtain⟨cs,v3,h7⟩:=jj (F0:=F0) (col:=f) v' [] [] (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega)
      ⟨[],List.Forall₂.nil,List.nodup_nil,by simp⟩ y2 (by simp) c4
     cases u3:g6 cs false with
     | true =>
      cases hg:(pos' t&&a6 o v 2) with
      | false=>exact⟨0,λ F=>by rw[c0,q7,h7,u3,hg];rfl,A3 rfl⟩
      | true =>
       obtain⟨h9,v2⟩:pos' t=true∧a6 o v 2=true:=by simpa using hg
       exact⟨1,λ F=>by rw[c0,q7,h7,u3,hg];rfl,A2 ⟨rfl,by omega,ac X hs hm (by omega) h9 (j5 hs.spok v2)⟩⟩
     | false =>
      refine⟨1,λ F=>by rw[c0,q7,h7,u3];rfl,A2 ⟨rfl,by omega,ry hm (by omega) λ a ha=>?_⟩⟩
      obtain⟨wa,z3,rfl⟩:=hs.rep.mem.1 ha;obtain⟨ws,hcw,w2,z1⟩:=v3;obtain⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=bf cs ws false wa hcw w2 z1 (by simp) u3;have u1:p∈v:=n.subset (by simpa using hp);have u2:q∈v:=n.subset (by simpa using hq)
      exact⟨p.s,q.s,hs.rep.mem.2 ⟨p,u1,rfl⟩,hs.rep.mem.2 ⟨q,u2,rfl⟩,
       λ eq=>hpq (hs.rep.inj u1 u2 eq),λ eq=>hpw (hs.rep.inj u1 z3 eq),
       λ eq=>hqw (hs.rep.inj u2 z3 eq),rp X hs u1 u2 hh⟩
   cases q6:Nat.beq t 1 with
   | false =>
    obtain⟨y,c1,hy⟩:=a4
    have h4:(d&&a6 o v 1)=true->n8 o v []=false∧∀ b,yu o v b=b:=by
     intro hb;obtain⟨h9,x8⟩:d=true∧a6 o v 1=true:=by simpa using hb
     have ht:0< t:=by revert h9;dsimp only[d,pos'];simp
     have h8:o=o1:=by dsimp only[o,o1];rw[h9]
     rw[h8,n0,F3] at x8;obtain⟨w0,g1⟩:=List.exists_mem_of_length_pos x8;have q0:w0∈v:=u.subset g1;have h6:di NN m T S w0.s:=f8 X hs q0 (C6.1 g1).2
     have a2:S.card+t=k':=by by_contra hne;obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h6;have q8:=aw hm.1 hm.2 (by omega) li lj (hs.rep.mem.2 ⟨w0,q0,rfl⟩) ui uj;rw[pi,pj] at q8;simp at q8
     have z2:tm (a7 o1 v) []=true:=by
      obtain⟨f,σ,x0⟩:=jk (N:=NN) hm.1 hm.2 ht;rw[f7];refine qv (σ:=σ) (λ_ _=>rfl) _ [] [] (by simp) (by simp) (((D4.1 hs.rep.1).sublist u).imp_of_mem λ{a b} ha hb hab=>?_);have q4:=u.subset ha;have q5:=u.subset hb;have ba:=f8 X hs q4 (C6.1 ha).2;have bb:=f8 X hs q5 (C6.1 hb).2;have hS:∀ {w},w∈v->w.s∈S:=λ hw=>hs.rep.mem.2 ⟨_,hw,rfl⟩;have q:=(x0 b.s (hS q5) bb).2 a.s (hS q4) (C4 hab) ba (by have:=(x0 b.s (hS q5) bb).1;have:=(x0 a.s (hS q4) ba).1;omega);refine⟨λ hc=>?_,λ hc=>?_⟩
      · have:=(q false (s0 X hs q5 q4 hc)).1;revert this;cases σ b.s<;>cases σ a.s<;>simp
      · have:=(q true (cc X hs q5 q4 hc)).1;revert this;cases σ b.s<;>cases σ a.s<;>simp
     rw[h8];refine⟨ax (m:=[]) ((D4.1 hs.rep.1).imp_of_mem λ{a b} ha hb hab pa pb=>?_) (by simp),λ_=>by unfold yu;rw[z2]⟩
     by_contra hh;rw[E0] at hh
     exact ek hm.1 ht hm.2 a2 (hs.rep.mem.2 ⟨w0,q0,rfl⟩) h6
      (hs.rep.mem.2 ⟨a,ha,rfl⟩) (hs.rep.mem.2 ⟨b,hb,rfl⟩) hab (dx X hs ha hb hh)
    refine⟨y,λ F=>?_,hy⟩;rw[e,h1,h2,q6]
    cases hb:(d&&a6 o v 1)
    · exact c1 F
    · rw[(h4 hb).1,(h4 hb).2];exact c1 F
   | true =>
    have h0:t=1:=A9 q6;have v4:d=true:=by dsimp only[d];rw[h0];rfl
    have h8:o=o1:=by dsimp only[o,o1];rw[v4]
    have g2:a7 o v=vb.map FB:=by rw[h8,f7]
    cases b0:vb with
    | nil =>obtain⟨y,c1,hy⟩:=a4;rw[v4] at c1;exact⟨y,λ F=>by rw[e,h1,h2,q6,g2,b0];exact c1 F,hy⟩
    | cons w0 wr =>
     have g1:w0∈vb:=by rw[b0];simp
     have q0:w0∈v:=u.subset g1;have h6:di NN m T S w0.s:=f8 X hs q0 (C6.1 g1).2
     have a2:S.card+1=k':=by
      by_contra hne;have u4:S.card+t=k'+1:=by omega
      obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h6;have q8:=aw hm.1 hm.2 u4 li lj (hs.rep.mem.2 ⟨w0,q0,rfl⟩) ui uj;rw[pi,pj] at q8;simp at q8
     have v1:n8 o v []=false:=by
      rw[h8];have c3:v.Pairwise (λ a b=>a.s≠b.s):=D4.1 hs.rep.1;refine ax (m:=[]) ?_ (by simp);refine c3.imp_of_mem λ{a b} ha hb hab pa pb=>?_;by_contra hh;rw[E0] at hh;subst h0
      exact ek hm.1 (by omega) hm.2 a2 (hs.rep.mem.2 ⟨w0,q0,rfl⟩) h6
       (hs.rep.mem.2 ⟨a,ha,rfl⟩) (hs.rep.mem.2 ⟨b,hb,rfl⟩) hab (dx X hs ha hb hh)
     cases wr with
     | nil =>exact⟨0,λ F=>by rw[e,h1,h2,q6,g2,b0];simp[v1],A3 rfl⟩
     | cons w1 wr' =>
      obtain⟨x,f,q1,q2,q3⟩:=a1 h0
      have hEB:qr (a7 o v)=false:=by rw[h8,f7];exact dq (col:=f) (λ w hw=>by have:=q2 w hw;omega) q3
      have hb2:a6 o v 2=true:=by rw[h8,n0,F3];change 2≤ vb.length;rw[b0];simp
      have x4:f6 l (c9 (pos' t) l v) v false=true :=j5 hs.spok hb2
      exact⟨1,λ F=>by rw[e,h1,h2,q6];dsimp only;rw[g2,b0];simp only[B7];rw[<-B7,<-B7,<-b0,<-g2,hEB,v1];rfl,
       A2 ⟨rfl,by omega,ac X hs hm (by omega) v4 x4⟩⟩
  | false =>
   cases h3:Nat.beq (v.length+2) (k+1 - t) with
   | true =>
    have h3':=A9 h3;obtain⟨x,f,q1,q2,q3⟩:=a3;have c2:rg (v'.map F0)=false:=gi (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
    have x1:(bif Nat.beq t 1 then (bif a6 o v 3 then (bif qt (a7 o v) [] then false else true) else false) else (bif (d&&a6 o v 3) then (bif ji tn (a7 o v) [] then false else true) else false))=false:=by
     cases q6:Nat.beq t 1 with
     | false =>
      cases hb:(d&&a6 o v 3)
      · rfl
      obtain⟨fB,b2,b3⟩:=lh X hs hm (u0 hb).1
      have h7:ji tn (a7 o v) []=true:=by
       rw[(u0 hb).2,f7]
       exact x6 _ [] [] (λ w hw=>by have:=b2 w hw;omega) (by simp) (by simp)
        (((D4.1 hs.rep.1).sublist u).imp_of_mem λ{a b} ha hb hab=>b3 b hb a ha (C4 hab))
      simp[h7]
     | true =>
      have h0:=A9 q6;have h8:o=o1:=by dsimp only[o,o1,d];rw[h0];rfl
      obtain⟨xB,fB,b1,b2,b3⟩:=a1 h0
      have h7:qt (a7 o v) []=true:=by rw[h8,f7];exact qu (col:=fB) (λ w hw=>by have:=b2 w hw;omega) b3
      simp[h7]
    exact⟨0,λ F=>by rw[e,h1,h2,h3,x1];cases Nat.ble 3 v.length<;>cases Nat.ble 4 v.length<;>simp[c2],A3 rfl⟩
   | false =>
    cases h4:Nat.beq (v.length+3) (k+1 - t) with
    | true =>
     have h4':=A9 h4;obtain⟨x,f,q1,q2,q3⟩:=a3;have c2:rh (v'.map F0)=false:=gj (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
     have x2:(bif Nat.beq t 1 then (bif a6 o v 4 then lk (a7 o v) else false) else (bif (d&&a6 o v 4) then gh tn (a7 o v) else false))=false:=by
      cases q6:Nat.beq t 1 with
      | false =>
       cases hb:(d&&a6 o v 4)
       · rfl
       obtain⟨fB,b2,b3⟩:=lh X hs hm (u0 hb).1;rw[(u0 hb).2,f7]
       exact dr (λ w hw=>by have:=b2 w hw;omega)
        (((D4.1 hs.rep.1).sublist u).imp_of_mem λ{a b} ha hb hab=>b3 a ha b hb hab)
      | true =>
       have h0:=A9 q6;have h8:o=o1:=by dsimp only[o,o1,d];rw[h0];rfl
       obtain⟨xB,fB,b1,b2,b3⟩:=a1 h0
       have y1:lk (a7 o v)=false:=by rw[h8,f7];exact dr (col:=fB) (λ w hw=>by have:=b2 w hw;omega) b3
       simp[y1]
     exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,x2];cases Nat.ble 4 v.length<;>cases Nat.ble 5 v.length<;>simp[c2],A3 rfl⟩
    | false =>
     cases h5:Nat.beq (v.length+4) (k+1 - t) with
     | true =>
      have h5':=A9 h5;obtain⟨x,f,q1,q2,q3⟩:=a3;have c2:tp (v'.map F0)=false:=ri (col:=f) (λ w hw=>by have:=q2 w.s (hs.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
      exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,h5];cases Nat.ble 6 v.length<;>simp[c2],A3 rfl⟩
     | false=>exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,h5];rfl,A3 rfl⟩
lemma xz {t k u z:ℕ}{v:Y W}{S:I ℕ}{b:J}(n:StOk P T l k t z v S)(j:Live R m T u t S)(h:cv (pos' t) l v b=false):b=false:=by
 have e:Nat.beq (cov (pos' t) l v) l=true:=by
  rw[H4];apply A7;intro i
  cases d:l.testBit i with
  | false =>by_contra hc;obtain⟨w,_,hw⟩:=(i8 _ _ _ _).1 (by simpa using hc);rw[b5,d] at hw;simp at hw
  | true =>rw[i8];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i d;obtain⟨w,hw,f⟩:=j.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=n.rep.mem.1 hw;exact⟨w',hw',by rw[b5,d,f];rfl⟩
 simp only[cv,bR,e,cond_true] at h
 cases hp:pos' t<;>rw[hp] at h<;>simpa using h
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma ci {f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{a c:W}{d':J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(a3:S'.card≤ e)(hb:Bi R d' a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(hp:ad (n6 n e (vq f m g e (Nat.pred n) z v)) (ab d l (c9 d l v) a) (ab d l (c9 d l v) c)=false) : ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=c8 d' a c∨w∈v:=by
 subst hd hn;have q8:=hb.min hl hm.2;have a2:=hl.pos;have q5:=hb.fresh hl hm.2
 have q4:∀ w∈v,w.s≠(c8 d' a c).s:=λ w hw e=>q5 (by
  rw[<-m4,<-e];exact a8 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have h9:(c8 d' a c).s≠0:=λ e=>q5 (by rw[<-m4,e];simp[C]);have q0:(c8 d' a c).s≠m:=λ e=>q5 (by rw[<-m4,e];simp[C]);obtain⟨r0,a1,h6⟩:=y7 (c8 d' a c) v q4;obtain⟨s1,s2,s3,s4⟩:=eh q4 a1 hs.rep.1 ha hc hb.1;have hp:=ct (hs.spok a ha) (hs.spok c hc) hp d';generalize hoa:Nat.beq (qn (pos' t) d' l (c9 (pos' t) l v) a c) 0=da at hp;generalize hoc:Nat.beq (qn (pos' t) d' l (c9 (pos' t) l v) c a) 0=dc at hp
 have q3:∀ {x y:W},(∀ i,(Nat.land (sp (pos' t) l x.s) (c9 (pos' t) l v)).testBit i=true->bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) ->
   qn (pos' t) d' l (c9 (pos' t) l v) x y=0:=by
  intro x y hu;unfold qn;generalize Nat.land (sp (pos' t) l x.s) (c9 (pos' t) l v)=u at *
  cases d'
  · simp only[B2,nl,nx] at hu⊢
    apply A7;intro i;have:=hu i;rw[B6,A5];cases h1:u.testBit i<;>simp_all
  · simp only[B3,nl,qp] at hu⊢
    apply A7;intro i;have:=hu i;rw[A5,C7];cases h1:u.testBit i<;>simp_all
 have fa:a.s∉S'->da=true:=λ h=>by
  rw[<-hoa,q3 λ i hi=>bh X hs.rep hb hl ha h hi];rfl
 have fc:c.s∉S'->dc=true:=λ h=>by
  rw[<-hoc,q3 λ i hi=>bh X hs.rep hb.symm hl hc h hi];rfl
 have b0:2≤ v.length:=by
  rw[<-hs.rep.card]
  have:({a.s,c.s}:I ℕ)⊆S:=by intro x hx;simp at hx;rcases hx with rfl|rfl;exacts [hb.sub.1,hb.sub.2.1]
  have h2:=F9 this;rwa[Finset.card_pair hb.1] at h2
 have a4:Nat.pred v.length+1=v.length:=by simp[Nat.pred_eq_sub_one];omega
 have h7:∀ {ka kc:J} {r:Y W},ka=decide (a.s∈S')->kc=decide (c.s∈S')->Shape (c8 d' a c) a c v ka kc r ->
   r.length=S'.card∧StOk P T l k t (z+(a.c&&&c.c) - (c8 d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
   ∀ w∈r,w=c8 d' a c∨w∈v:=by
  intro ka kc r h1 h2 h3;have:=(u6 X hs hm hk hb hl ha hc h1 h2 h3).1;exact⟨this.rep.card.symm,this,λ w hw=>h3.mem hw⟩
 have q7:∀ {z':ℕ} {r:Y W} {mk:(Y W->J)->J},(∀ h,mk h=h r)->StOk P T l k t z' r S'->(∀ w∈r,w=c8 d' a c∨w∈v) ->
   b8 f g mk z'=false->∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=c8 d' a c∨w∈v :=
  λ{z' r mk} h1 h2 h3 h4=>⟨z',r,e7 X h1 h2 q8 hk h4,h2,h3⟩
 by_cases q1:a.s∈S'<;>by_cases q2:c.s∈S'
 · obtain⟨c1,c3,c4⟩:=h7 (by simp[q1]) (by simp[q2]) s4;have j:=s4.len;simp at j;have h5:=(u6 X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s4).2;have q6:Nat.beq (Nat.land (z+(a.c&&&c.c) - (c8 d' a c).c - a.c) g) g=true:=by simpa using h5 false true (λ_=>rfl) (λ h=>by simp at h)
   have h0:=i6 (e8 hp (λ h=>by omega) (λ h=>by omega)) h9 q0 (h5 da dc (λ_=>rfl) (λ_=>rfl)) h6
   exact q7 (λ_=>rfl) c3 c4 ((f9 h0).2.2.2 (by omega) q6)
 · obtain⟨c1,c3,c4⟩:=h7 (by simp[q1]) (by simp[q2]) s2;have j:=s2.len;simp only[B3,B2] at j;have h5:=(u6 X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s2).2;have q6:Nat.beq (Nat.land (z+(a.c&&&c.c) - (c8 d' a c).c - a.c) g) g=true:=by simpa using h5 false true (λ_=>rfl) (λ h=>by simp at h)
   have h0:=i6 (e8 hp (λ h=>by omega) (λ h=>A2 (fc q2))) h9 q0 (h5 da dc (λ_=>rfl) (λ h=>by rw[fc q2] at h;simp at h)) h6
   have h8:=(f9 h0).2.1 (fc q2) (by omega) q6;rw[af] at h8;exact⟨_,_,h8,by simpa using c3,c4⟩
 · obtain⟨c1,c3,c4⟩:=h7 (by simp[q1]) (by simp[q2]) s3;have j:=s3.len;simp only[B3,B2] at j;have h5:=(u6 X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s3).2;have h0:=i6 (e8 hp (λ h=>by omega) (λ h=>A3 (fa q1))) h9 q0 (h5 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ_=>rfl)) h6
   exact q7 (λ h=>af _ _ h) (by simpa using c3) c4 ((f9 h0).2.2.1 (fa q1) (by omega))
 · obtain⟨c1,c3,c4⟩:=h7 (by simp[q1]) (by simp[q2]) s1;have j:=s1.len;simp only[B2] at j;have h5:=(u6 X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s1).2;have h0:=i6 (e8 hp (λ h=>⟨fa q1,fc q2⟩) (λ h=>A3 (fa q1))) h9 q0 (h5 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ h=>by rw[fc q2] at h;simp at h)) h6
   have h8:=(f9 h0).1 (fa q1) (fc q2);rw[vv] at h8;exact⟨_,_,h8,by simpa using c3,c4⟩
end sound
def g8 (l m:ℕ)(a:W):W:=⟨a.s^^^m,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩
lemma qe {l m:ℕ}{a:W}(e:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true)(f:SpOk l a) : SpOk l (g8 l m a):=by
 have ep:(g8 l m a).p=Nat.land (g8 l m a).s l:=by
  change Nat.xor a.p l=Nat.land (a.s^^^m) l;rw[f.ep];apply A7;intro i;simp only[nl,nx,B6,A5]
  cases d:l.testBit i;· simp
  · simp[(e i d).1]
 have eq:(g8 l m a).q=Nat.land (Nat.shiftRight (g8 l m a).s NN) l:=by
  change Nat.xor a.q l=Nat.land (Nat.shiftRight (a.s^^^m) NN) l;rw[f.eq];apply A7;intro i;simp only[nl,nx,qp,B6,A5,C7]
  cases d:l.testBit i;· simp
  · simp[(e i d).2]
 refine⟨ep,eq,td e f,?_⟩;change a.sp0=Nat.xor (Nat.xor a.q l) (Nat.land (Nat.xor a.p l) (Nat.xor a.q l));rw[f.es0,f.ep,f.eq];apply A7;intro i;simp only[nl,nx,qp,b5,B6,A5,C7]
 cases l.testBit i
 · simp
 · simp only[H0,G9,b4,B2]
   cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>rfl
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma mf {k k' t z:ℕ}{v r:Y W}{S S':I ℕ}{a:W}{ka:J}(n:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(a3:ka=decide (a.s∈S'))(d:bif ka then r.Perm (g8 l m a :: v) else (a :: r).Perm (g8 l m a :: v)) : StOk P T l k t (z - a.c - (bif ka then a.c else 0)) r S':=by
 obtain⟨b,h5,q0,hz⟩:=n.bud;have h4:=u9 X n.rep n.wok q0 hm (by omega);have b2:=hb.fresh hl hm.2;have a2:a.s^^^m∉S:=λ h=>b2 (a8 _ _ (by simpa using h));have wa:=n.wok a ha;have b1:a.s∈S:=hb.sub.1
 have wo:WOk P (g8 l m a):=by
  refine⟨wa.pb,wa.pa,by rw[Nat.or_comm];exact wa.ec,λ j hj h=>?_,λ j hj h=>?_⟩
  · change(a.s^^^m)&&&_=_;rw[t8 (X.hP j hj).1,wa.cb j hj h];simp
  · change(a.s^^^m)&&&_=_;rw[t8 (X.hP j hj).1,wa.ca j hj h];simp
 have b0:((g8 l m a :: v).map W.s).Nodup:=by simp only[B7,D1];refine⟨λ hm=>a2 ?_,n.rep.1⟩;rw[<-n.rep.2];simpa[g8] using hm
 have h7:∀ x,x∈(g8 l m a :: v).map W.s ↔ x=a.s^^^m∨x∈S:=λ x=>by
  rw[<-n.rep.2];simp[g8]
 have h3:∀ x,x∈S' ↔ x=a.s^^^m∨(x∈S∧(x=a.s->ka=true)):=by
  intro x;obtain⟨U,e1,e2⟩:=hb;rw[e2,A4];constructor
  · rintro (h|h)
    · exact A3 h
    · refine A2 ⟨by rw[e1];simp[h],?_⟩;rintro rfl;rw[a3,e2];simp[h]
  · rintro (h|⟨h,f1⟩)
    · exact A3 h
    · rw[e1] at h;simp only[A4] at h
      rcases h with h|h
      · have:=f1 h;rw[a3,F3,e2,A4] at this;rw[h];exact this
      · exact A2 h
 have b3:a.s≠a.s^^^m:=λ e=>a2 (e ▸ b1)
 have h8:aj r S':=by
  cases u:ka with
  | true =>rw[u] at d h3;have hn:=(d.map W.s).nodup_iff.2 b0;refine⟨hn,J3 λ x=>?_⟩;rw[F4,(d.map W.s).mem_iff,h7,h3];simp
  | false =>
   rw[u] at d h3;have hn:=(d.map W.s).nodup_iff.2 b0;simp only[B7,D1] at hn;refine⟨hn.2,J3 λ x=>?_⟩;have hx:=(d.map W.s).mem_iff (a:=x);rw[h7] at hx;simp only[B7,A6] at hx;rw[F4,h3];constructor
   · intro h1
     rcases hx.1 (A2 h1) with e|e
     · exact A3 e
     · exact A2 ⟨e,λ e=>absurd (e ▸ h1) hn.1⟩
   · rintro (e|⟨e,f1⟩)
     · exact(hx.2 (A3 e)).resolve_left λ e'=>b3 (e'.symm.trans e)
     · exact(hx.2 (A2 e)).resolve_left λ e'=>by simpa using f1 e'
 have h0:∀ w∈r,w=g8 l m a∨w∈v:=by
  intro w hw
  have:w∈g8 l m a :: v:=by
   cases u:ka<;>rw[u] at d
   · exact List.Perm.subset d (by simp[hw])
   · exact List.Perm.subset d hw
  simpa using this
 have a1:∀ j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:=by
  intro j;have ef:fl (g8 l m a) j=fl a j:=rfl
  cases u:ka<;>rw[u] at d
  · have:=i7 d j;simp only[g7,ef] at this;simp;omega
  · have:=i7 d j;simp only[g7,ef] at this;simp;omega
 have h9:∀ w∈r,WOk P w:=λ w hw=>(h0 w hw).elim (λ e=>e ▸ wo) (n.wok w)
 have q7:∀ w∈r,bx l w.s:=λ w hw=>by
  rcases h0 w hw with rfl|h
  · have hg:=n.good a ha;refine⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
    · change(a.s^^^m).testBit i=(a.s^^^m).testBit j;rw[B6,B6,hg.1 i j h h1 h2,(X.lg i h1).1.1,(X.lg j h2).1.1]
    · change(a.s^^^m).testBit (NN+i)=(a.s^^^m).testBit (NN+j);rw[B6,B6,hg.2 i j h h1 h2,(X.lg i h1).1.2.1,(X.lg j h2).1.2.1]
  · exact n.good w h
 let b':ℕ->ℕ:=λ j=>b j - fl a j
 have h6:Cl P T k b' t S':=by
  intro j hj q hq hsol;have c1:=h4 j hj;have h2:=ll ha n.rep.1 j;simp only[b'] at hq
  by_cases f:a.c.testBit (5*j)=true
  · refine q0 j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj f) hsol);have:fl a j=1:=by simp[fl,f]
    omega
  · refine q0 j hj (q+1) ?_ (hb.im (X.hP j hj).1 hsol);have e1:fl a j=0:=by simp[fl,f]
    omega
 have a4:=u9 X h8 h9 h6 (hb.min hl hm.2) hk
 have q8:∀ w∈r,SpOk l w:=λ w hw=>by
  rcases h0 w hw with rfl|hw;exact qe (λ i hi=>⟨(X.lg i hi).1.1,(X.lg i hi).1.2.1⟩) (n.spok a ha);exact n.spok w hw
 refine⟨h8,h9,q7,q8,b',λ j hj=>?_,h6,?_⟩
 · have:=h5 j hj;simp only[b'];omega
 · have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):=by
    cases ka
    · simp[pk]
    · exact an wa
   have c0:∀ j,(bif ka then fl a j else 0)≤ 1:=λ j=>by cases ka<;>simp[l7]
   rw[ea,hz]
   conv_lhs=>rw[an wa]
   rw[p7,p7]
   · refine g9 λ j hj=>?_;have q1:=h4 j hj;have q2:=a4 j hj;have q3:=ll ha n.rep.1 j;have q4:=h5 j hj;have q5:=a1 j;have q6:=l7 a j;simp only[b'] at q2⊢
     cases ka<;>simp at q5⊢<;>omega
   · intro j hj;have:=h4 j hj;have:=c0 j;have:=l7 a j;omega
   · intro j hj;have:=h4 j hj;have:=l7 a j;omega
end sound
lemma kl {f:ℕ->ℕ->Y W->J}{l m g e n z q:ℕ}{v r:Y W}(h:qf f l m g e n z q v r=false){a:W}(d:a∈r)(j:a.s+1≠q):dk (g8 l m a) v (λ v => (bif (bif Nat.ble n e then b8 (f (a.s^^^m)) g (be a.s v) (z - a.c) else false) then true else (bif Nat.ble (n+1) e then b8 (f (a.s^^^m)) g (λ h=>h v) (z - a.c - a.c) else false)))=false:=by
 induction r with
 | nil=>simp at d
 | cons w r ih =>
  change(@Bool.rec (λ_=>J) (qf f l m g e n z q v r) true (@Bool.rec (λ_=>J)
   (st (Nat.xor w.s m) (λ s=>st (Nat.sub z w.c) (λ z=>dk ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (λ v =>
    @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false
     (b8 (f s) g (λ h=>h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
     (@Bool.rec (λ_=>J) false (b8 (f s) g (be w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)):J)=false at h
  rw[bR,bR] at h;simp only[z5,bR] at h;simp only[A6] at d
  rcases d with rfl|d
  · rw[D6.2 λ h=>j (A9 h),B2] at h
    cases hh:dk (g8 l m a) v (λ v =>
     (bif (bif Nat.ble n e then b8 (f (a.s^^^m)) g (be a.s v) (z - a.c) else false) then true else
     (bif Nat.ble (n+1) e then b8 (f (a.s^^^m)) g (λ h=>h v) (z - a.c - a.c) else false))) with
    | false=>rfl
    | true =>
     have h:(bif dk (g8 l m a) v (λ v =>
      (bif (bif Nat.ble n e then b8 (f (a.s^^^m)) g (be a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n+1) e then b8 (f (a.s^^^m)) g (λ h=>h v) (z - a.c - a.c) else false))) then true
      else qf f l m g e n z q v r)=false:=h
     rw[hh] at h;simp at h
  · refine ih ?_ d;revert h
    cases qf f l m g e n z q v r<;>simp
lemma gl {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w) : ∀ a b k,x9 l v a b k=k (Nat.lor a (cov false l v)) (Nat.xor l (u5 false l v a b)):=by
 induction v with
 | nil=>intro a b k;change k a (Nat.xor l b)=k (Nat.lor a 0) (Nat.xor l b);simp[no]
 | cons w v ih =>intro a b k;have hw:=(d w (by simp)).es0;change x9 l v (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k=_;rw[hw,ih (λ u hu=>d u (by simp[hu]))];congr 1;change Nat.lor (Nat.lor a (sp false l w.s)) (cov false l v)=Nat.lor a (Nat.lor (sp false l w.s) (cov false l v));simp[no,Nat.or_assoc]
lemma dj {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w)(k:ℕ->ℕ->J) : x9 l v 0 0 k=k (cov false l v) (c9 false l v):=by rw[gl d];simp[no,c9,ja]
lemma dm {R:ℕ->ℕ}{l m T k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(f:∀ i,l.testBit i=true->Lg NN m T i)(z:SpOk l a)(j:aj v S)(hb:Un m a.s S S')(hl:Live R m T k' 0 S') : Nat.beq (Nat.land a.spN (Nat.xor l (cov false l v))) (Nat.xor l (cov false l v))=true:=by
 have u:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true:=λ i hi=>⟨(f i hi).1,(f i hi).2.1⟩;rw[td u z,H4];apply A7;intro i;simp only[nl,nx,A5,B6]
 cases d:l.testBit i
 · have k:(cov false l v).testBit i=false:=by
    cases hc:(cov false l v).testBit i;rfl
    obtain⟨w,_,hw⟩:=(i8 false l i v).1 hc;rw[b5,d] at hw;simp at hw
   simp[k]
 · cases hc:(cov false l v).testBit i
   · simp only[Bool.bne_false,H0];obtain⟨m1,m2,t1,t2⟩:=f i d;obtain⟨w,hw,h⟩:=hl.cov m1 m2 t1 t2;change b4 NN false w i=true at h;have e:=hb.sub.2 hw;simp only[A4] at e
     rcases e with rfl|hwS
     · rw[b5,d,h];rfl
     · obtain⟨w',e,rfl⟩:=j.mem.1 hwS;have n:(cov false l v).testBit i=true:=(i8 false l i v).2 ⟨w',e,by rw[b5,d,h];rfl⟩;rw[n] at hc;simp at hc
   · simp
lemma ik {R:ℕ->ℕ}{l m T k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(k:∀ i,l.testBit i=true->Lg NN m T i)(z:SpOk l a)(h:aj v S)(hb:Un m a.s S S')(hl:Live R m T k' 0 S')(ha:a∈v)(u:a.s∉S') : Nat.beq (Nat.land a.sp0 (c9 false l v)) 0=true:=by
 rw[z.es0,H4];apply A7;intro i;simp only[H7]
 cases hu:(Nat.land (sp false l a.s) (c9 false l v)).testBit i
 · rfl
 · exfalso;obtain⟨n,d,h0⟩:=n7 h ha hu;obtain⟨m1,m2,t1,t2⟩:=k i n;obtain⟨w,hw,f⟩:=hl.cov m1 m2 t1 t2;change b4 NN false w i=true at f;have j:=hb.sub.2 hw;simp only[A4] at j
   rcases j with rfl|hwS
   · simp only[b4,B2,B6,m1,m2] at d f
     cases h1:a.s.testBit i<;>cases h2:a.s.testBit (NN+i)<;>simp[h1,h2] at d f
   · exact absurd f (by rw[h0 w hwS (λ e=>u (e ▸ hw))];simp)
lemma gx {o:W}:∀ {u:Y W} {P1 P2:Y W->J}, (∀ x,P1 x=true->P2 x=true)->dk o u P1=true->dk o u P2=true:=by
 intro u;induction u with
 | nil=>intro P1 P2 hi h;exact hi _ h
 | cons x t ihu =>
  intro P1 P2 hi h
  change(@Bool.rec (λ_=>J) (dk o t (λ r=>P1 (x :: r)))
   (@Bool.rec (λ_=>J) (P1 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s):J)=true at h
  change(@Bool.rec (λ_=>J) (dk o t (λ r=>P2 (x :: r)))
   (@Bool.rec (λ_=>J) (P2 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s):J)=true
  cases e:Nat.ble x.s o.s with
  | false=>rw[e] at h;exact ihu (λ r hr=>hi _ hr) h
  | true =>
   rw[e] at h
   cases d:Nat.beq o.s x.s with
   | true=>rw[d] at h;exact h
   | false=>rw[d] at h;exact hi _ h
lemma dl {f:ℕ->ℕ->Y W->J}{l m g e n z q d k:ℕ}{v r:Y W}(h:z4 f l m g e n z q d k v r=false){a:W}(ha:a∈r)(hq:a.s+1≠q)(u:Nat.beq (Nat.land a.spN d) d=true) : (Nat.ble n e=true->Nat.beq (Nat.land a.sp0 k) 0=true -> dk (g8 l m a) v (λ v'=>b8 (f (a.s^^^m)) g (be a.s v') (z - a.c))=false) ∧ (Nat.ble (n+1) e=true -> dk (g8 l m a) v (λ v'=>b8 (f (a.s^^^m)) g (λ h=>h v') (z - a.c - a.c))=false):=by
 induction r with
 | nil=>simp at ha
 | cons w r ih =>
  change(@Bool.rec (λ_=>J) (z4 f l m g e n z q d k v r) true
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) false
     ((λ okRm=>(λ okKp =>
      @Bool.rec (λ_=>J) false
       (st (Nat.xor w.s m) (λ s=>st (Nat.sub z w.c) (λ z1 =>
        dk ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (λ v' =>
         @Bool.rec (λ_=>J)
          (@Bool.rec (λ_=>J) false (b8 (f s) g (λ h=>h v') (Nat.sub z1 w.c)) okKp)
          true
          (@Bool.rec (λ_=>J) false (b8 (f s) g (be w.s v') z1) okRm)))))
       (@Bool.rec (λ_=>J) okKp true okRm))
      (Nat.ble (Nat.succ n) e))
      (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land w.sp0 k) 0) (Nat.ble n e)))
     (Nat.beq (Nat.land w.spN d) d))
    false (Nat.beq (Nat.succ w.s) q)):J)=false at h
  rw[bR] at h;simp only[A6] at ha
  rcases ha with rfl|ha
  · have h3:Nat.beq (Nat.succ a.s) q=false:=D6.2 λ e=>hq (A9 e)
    have h1:(@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) false
      ((λ okRm=>(λ okKp =>
       @Bool.rec (λ_=>J) false
        (st (Nat.xor a.s m) (λ s=>st (Nat.sub z a.c) (λ z1 =>
         dk ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v' =>
          @Bool.rec (λ_=>J)
           (@Bool.rec (λ_=>J) false (b8 (f s) g (λ h=>h v') (Nat.sub z1 a.c)) okKp)
           true
           (@Bool.rec (λ_=>J) false (b8 (f s) g (be a.s v') z1) okRm)))))
        (@Bool.rec (λ_=>J) okKp true okRm))
       (Nat.ble (Nat.succ n) e))
       (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e)))
      (Nat.beq (Nat.land a.spN d) d))
     false (Nat.beq (Nat.succ a.s) q):J)=false:=by revert h;cases z4 f l m g e n z q d k v r<;>simp
    rw[h3] at h1;dsimp only at h1;rw[u] at h1;dsimp only at h1;constructor
    · intro hne hrm;rw[hne] at h1;dsimp only at h1;rw[hrm] at h1;dsimp only[z5] at h1;by_contra hc
      have j:=gx (P2:=λ v'=>@Bool.rec (λ_=>J)
       (@Bool.rec (λ_=>J) false (b8 (f (a.s^^^m)) g (λ h=>h v') (z - a.c - a.c)) (Nat.ble (Nat.succ n) e))
       true (b8 (f (a.s^^^m)) g (be a.s v') (z - a.c)))
       (λ v' hv'=>by rw[bR,hv',B3]) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (j.symm.trans h1)
    · intro hkp;have h0:Nat.ble (Nat.succ n) e=true:=hkp;rw[h0] at h1;dsimp only at h1
      have h2:@Bool.rec (λ_=>J) true true (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e))=true:=by cases @Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e)<;>rfl
      rw[h2] at h1;dsimp only[z5] at h1;by_contra hc
      have j:=gx (P2:=λ v'=>@Bool.rec (λ_=>J)
       (b8 (f (a.s^^^m)) g (λ h=>h v') (z - a.c - a.c)) true
       (@Bool.rec (λ_=>J) false (b8 (f (a.s^^^m)) g (be a.s v') (z - a.c))
        (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e))))
       (λ v' hv'=>by
        rw[hv']
        cases @Bool.rec (λ_=>J) false (b8 (f (a.s^^^m)) g (be a.s v') (z - a.c))
         (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e))<;>rfl) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (j.symm.trans h1)
  · refine ih ?_ ha;revert h;cases z4 f l m g e n z q d k v r<;>simp
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma km {f:ℕ->ℕ->Y W->J}{e n z q t k k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(hs:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hn:n=v.length)(q0:S'.card≤ e)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hq:a.s+1≠q){rr:Y W}(h4:a∈rr)(hp:qf f l m g e n z q v rr=false):∃ z' r,f (a.s^^^m) z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=g8 l m a∨w∈v:=by
 subst hn;have h1:=hb.min hl hm.2;have h8:=hb.fresh hl hm.2
 have h2:∀ w∈v,w.s≠(g8 l m a).s:=λ w hw e=>h8 (by
  change a.s^^^m∈_;have:w.s=a.s^^^m:=e
  rw[<-this];exact a8 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain⟨r0,j,h5⟩:=y7 (g8 l m a) v h2;have h:=kl hp h4 hq;rw[h5] at h;have q2:r0.length=v.length+1:=by rw[j.length_eq];simp
 have h9:(r0.map W.s).Nodup:=by refine(j.map W.s).nodup_iff.2 ?_;simp only[B7,D1,D2,not_exists,not_and];exact⟨λ w hw=>h2 w hw,hs.rep.1⟩
 have h7:a∈r0:=j.symm.subset (by simp[ha]);have h0:∀ w∈r0,w=g8 l m a∨w∈v:=λ w hw=>by simpa using j.subset hw
 by_cases q1:a.s∈S'
 · have d:=mf X hs hm hk hb hl ha (ka:=true) (by simp[q1]) j;have hc:=d.rep.card;have h3:Nat.ble (v.length+1) e=true:=B8 (by omega);rw[h3] at h
   have h:b8 (f (a.s^^^m)) g (λ h=>h r0) (z - a.c - a.c)=false:=by
    revert h;simp only[B3]
    cases b8 (f (a.s^^^m)) g (λ h=>h r0) (z - a.c - a.c)<;>simp
   exact⟨_,_,e7 X (λ h=>rfl) d h1 hk h,d,h0⟩
 · have u:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (g8 l m a :: v):=by
    rw[bk];exact(d9 h9 h7).trans j
   have d:=mf X hs hm hk hb hl ha (ka:=false) (by simp[q1]) u;simp only[B2,Nat.sub_zero] at d;have hc:=d.rep.card;have h6:=u.length_eq;simp only[G4] at h6;have h3:Nat.ble v.length e=true:=B8 (by omega);rw[h3] at h
   have h:b8 (f (a.s^^^m)) g (be a.s r0) (z - a.c)=false:=by
    revert h;simp only[B3]
    cases b8 (f (a.s^^^m)) g (be a.s r0) (z - a.c)<;>simp
   exact⟨_,_,e7 X (af _ _) d h1 hk h,d,λ w hw=>h0 w (F5 hw)⟩
lemma s9 {f:ℕ->ℕ->Y W->J}{e n z q t k k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(hs:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hn:n=v.length)(h8:S'.card≤ e)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hq:a.s+1≠q)(hp:cp (pos' t) l f m g e n z q v=false) : ∃ z' r,f (a.s^^^m) z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=g8 l m a∨w∈v:=by
 cases t with
 | succ t0 =>obtain⟨z',r,hf,d,j⟩:=km X hs hm hk hn h8 hb hl ha hq ha hp;exact⟨z',r,xz X d hl hf,d,j⟩
 | zero =>
  subst hn;change sb f l m g e v.length z q v=false at hp;unfold sb at hp;rw[dj hs.spok] at hp;have h2:=hb.min hl hm.2;have q0:=hb.fresh hl hm.2
  have h3:∀ w∈v,w.s≠(g8 l m a).s:=λ w hw e=>q0 (by
   change a.s^^^m∈_;have:w.s=a.s^^^m:=e
   rw[<-this];exact a8 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
  obtain⟨r0,u,h1⟩:=y7 (g8 l m a) v h3;have h4:=dm (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl;obtain⟨h7,h6⟩:=dl hp ha hq h4;have q3:r0.length=v.length+1:=by rw[u.length_eq];simp
  have q2:(r0.map W.s).Nodup:=by refine(u.map W.s).nodup_iff.2 ?_;simp only[B7,D1,D2,not_exists,not_and];exact⟨λ w hw=>h3 w hw,hs.rep.1⟩
  have h9:a∈r0:=u.symm.subset (by simp[ha]);have j:∀ w∈r0,w=g8 l m a∨w∈v:=λ w hw=>by simpa using u.subset hw
  by_cases q1:a.s∈S'
  · have d:=mf X hs hm hk hb hl ha (ka:=true) (by simp[q1]) u;have hc:=d.rep.card;have h:=h6 (B8 (by omega));rw[h1] at h;exact⟨_,_,e7 X (λ h=>rfl) d h2 hk h,d,j⟩
  · have h0:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (g8 l m a :: v):=by
     rw[bk];exact(d9 q2 h9).trans u
    have d:=mf X hs hm hk hb hl ha (ka:=false) (by simp[q1]) h0;simp only[B2,Nat.sub_zero] at d;have hc:=d.rep.card;have h5:=h0.length_eq;simp only[G4] at h5;have h:=h7 (B8 (by omega)) (ik (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl ha q1);rw[h1] at h;exact⟨_,_,e7 X (af _ _) d h2 hk h,d,λ w hw=>j w (F5 hw)⟩
end sound
lemma k5 {p:X->J}{d:Y X}(h:p9 p d=false):∀ c∈d,p c=false:=by
 induction d with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (p9 p r) true (p a):J)=false at h;rw[bR] at h;intro c hc;simp only[A6] at hc
  rcases hc with rfl|hc
  · revert h;cases p c<;>simp
  · refine ih ?_ c hc;revert h;cases p9 p r<;>simp
lemma iq {h:X->X->J}{e:Y X}(d:il h e=false):e.Pairwise (λ a c=>h a c=false):=by
 induction e with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (il h r) true (p9 (h a) r):J)=false at d;rw[bR] at d;rw[C1];constructor
  · apply k5;revert d;cases p9 (h a) r<;>simp
  · apply ih;revert d;cases il h r<;>simp
lemma gd {x y:ℕ}(h:x≠y):Nat.beq x y=false:=D6.2 λ h'=>h (A9 h')
lemma fj {h:X->X->J}{d:Y X}{q:ℕ}{a c:X}(k:(d.map X.s).Nodup)(hp:fi q h d=false)(z:a∈d)(v:a.s=q)(hc:c∈d)(j:c.s≠q):h a c=false:=by
 have f:∀ ys,(ys.map X.s).Nodup->a∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ ih=>@Bool.rec (λ_=>J) ih (p9 (λ c=>@Bool.rec (λ_=>J) (h u c) false (Nat.beq c.s q)) d) (Nat.beq u.s q)) ys=false ->
   p9 (λ c=>@Bool.rec (λ_=>J) (h a c) false (Nat.beq c.s q)) d=false:=by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp';simp only[B7,D1,D2] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s q)=false at hp';simp only[A6] at ha'
   rcases ha' with rfl|ha'
   · rw[v,E3] at hp';exact hp'
   · have n:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',v.trans e.symm⟩;rw[gd n] at hp';exact ih hnd'.2 ha' hp'
 have h2:=k5 (f d k z hp) c hc;beta_reduce at h2;rw[bR,gd j,B2] at h2;exact h2
lemma fm {h:X->X->J}{d:Y X}{q j:ℕ}{a c:X}(z:(d.map X.s).Nodup)(hp:fk q j h d=false)(ha:a∈d)(hq:a.s=q)(hc:c∈d)(v:c.s=j):h a c=false:=by
 have k:∀ ys,(ys.map X.s).Nodup->a∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ ih=>@Bool.rec (λ_=>J) ih (@List.rec _ (λ_=>J) false (λ c _ jh=>@Bool.rec (λ_=>J) jh (h u c) (Nat.beq c.s j)) d) (Nat.beq u.s q)) ys=false ->
   @List.rec _ (λ_=>J) false (λ c _ jh=>@Bool.rec (λ_=>J) jh (h a c) (Nat.beq c.s j)) d=false:=by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp';simp only[B7,D1,D2] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s q)=false at hp';simp only[A6] at ha'
   rcases ha' with rfl|ha'
   · rw[hq,E3] at hp';exact hp'
   · have f:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',hq.trans e.symm⟩;rw[gd f] at hp';exact ih hnd'.2 ha' hp'
 have n:∀ ys,(ys.map X.s).Nodup->c∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ jh=>@Bool.rec (λ_=>J) jh (h a u) (Nat.beq u.s j)) ys=false->h a c=false:=by
  intro ys;induction ys with
  | nil=>intro _ hc';simp at hc'
  | cons u ys ih =>
   intro hnd' hc' hp';simp only[B7,D1,D2] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s j)=false at hp';simp only[A6] at hc'
   rcases hc' with rfl|hc'
   · rw[v,E3] at hp';exact hp'
   · have f:u.s≠j:=λ e=>hnd'.1 ⟨c,hc',v.trans e.symm⟩;rw[gd f] at hp';exact ih hnd'.2 hc' hp'
 exact n d z hc (k d z ha hp)
lemma t5 (t:ℕ):pos t=pos' t:=by cases t<;>simp[pos,pos']
lemma ev {e:Y X}{a:X}(d:a∈e)(h:a.w.r≠0):a∈fs e:=by
 induction e with
 | nil=>simp at d
 | cons x e ih =>
  change a∈@Bool.rec (λ_=>Y X) (x :: fs e) (fs e) (Nat.beq x.w.r 0);simp only[A6] at d
  rcases d with rfl|d
  · rw[gd h];simp
  · cases Nat.beq x.w.r 0
    · exact D3 _ (ih d)
    · exact ih d
lemma qh {h:X->X->J}{f:Y X}(n:il h f=false){a c:X}(j:a∈f)(k:c∈f)(d:a≠c) : h a c=false∨h c a=false:=by have e:=iq n;have:Std.Symm (λ a c:V_meta_127460__k14.X=>h a c=false∨h c a=false):=⟨λ a b h=>h.symm⟩;exact(e.imp (S:=λ a c=>h a c=false∨h c a=false) λ h=>A3 h).forall j k d
lemma kp {h:X->X->J}:∀ (xs zs:Y X), @List.rec _ (λ_=>Y X->J) (λ_=>false) (λ a r ih zs=>@Bool.rec (λ_=>J) (ih (a :: zs)) (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (ih zs) true (p9 (h a) zs)) true (p9 (h a) r)) (Nat.beq a.w.r 0)) xs zs=false -> (∀ a∈xs,a.w.r=0->∀ c∈zs,h a c=false) ∧ (∀ a∈xs,∀ c∈xs,a≠c->(a.w.r=0∨c.w.r=0)->h a c=false∨h c a=false):=by
 intro xs;induction xs with
 | nil=>intro zs _;exact⟨by simp,by simp⟩
 | cons u r ih =>
  intro zs hp;change @Bool.rec (λ_=>J) _ _ (Nat.beq u.w.r 0)=false at hp
  cases hu:Nat.beq u.w.r 0 with
  | false =>
   rw[hu] at hp;dsimp only at hp;obtain⟨h1,h2⟩:=ih (u :: zs) hp;have j:u.w.r≠0:=λ e=>by rw[e,E3] at hu;simp at hu
   refine⟨λ a ha ha0 c hc=>?_,λ a ha c hc hne hr=>?_⟩
   · simp only[A6] at ha;rcases ha with rfl|ha;exact absurd ha0 j;exact h1 a ha ha0 c (by simp[hc])
   · simp only[A6] at ha hc
     rcases ha with rfl|ha<;>rcases hc with rfl|hc
     · exact absurd rfl hne
     · exact A2 (h1 c hc (hr.resolve_left j) a (by simp))
     · exact A3 (h1 a ha (hr.resolve_right j) c (by simp))
     · exact h2 a ha c hc hne hr
  | true =>
   rw[hu] at hp;dsimp only at hp
   cases d:p9 (h u) r with
   | true=>rw[d] at hp;simp at hp
   | false =>
    rw[d] at hp;dsimp only at hp
    cases f:p9 (h u) zs with
    | true=>rw[f] at hp;simp at hp
    | false =>
     rw[f] at hp;dsimp only at hp;obtain⟨h1,h2⟩:=ih zs hp;refine⟨λ a ha ha0 c hc=>?_,λ a ha c hc hne hr=>?_⟩
     · simp only[A6] at ha;rcases ha with rfl|ha;exact k5 f c hc;exact h1 a ha ha0 c hc
     · simp only[A6] at ha hc
       rcases ha with rfl|ha<;>rcases hc with rfl|hc
       · exact absurd rfl hne
       · exact A3 (k5 d c hc)
       · exact A2 (k5 d a ha)
       · exact h2 a ha c hc hne hr
lemma fh {h:X->X->J}{d:Y X}(k:cu h d=false){a c:X}(f:a∈d)(j:c∈d)(e:a≠c)(n:a.w.r=0∨c.w.r=0):h a c=false∨h c a=false :=
 (kp d [] k).2 a f c j e n
def vf (R:ℕ->ℕ)(v:List W):Prop:=∀ w∈v,w.r=0∨w.r=R w.s
def RR (R:ℕ->ℕ):Prop:=∀ d a b,R a≠0->R b≠0->¬ Al R d a b
lemma lu (d:J)(a c:W):(c8 d a c).r=0:=by cases d<;>rfl
lemma dw (v:Y W):(frz v).map W.s=v.map W.s:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change w.s :: (frz v).map W.s=_;rw[ih];rfl
lemma ln (v:Y W):(frz v).length=v.length:=by have:=congrArg List.length (dw v);simpa using this
lemma bl {v:Y W}{w:W}(d:w∈frz v):∃ w0∈v,w=⟨w0.s,w0.a,w0.b,w0.c,3,w0.p,w0.q,w0.sp0,w0.spN⟩:=by
 induction v with
 | nil=>simp[frz] at d
 | cons u v ih =>
  change w∈(⟨u.s,u.a,u.b,u.c,3,u.p,u.q,u.sp0,u.spN⟩ :: frz v) at d;simp only[A6] at d
  rcases d with rfl|d
  · exact⟨u,by simp,rfl⟩
  · obtain⟨w0,h1,h2⟩:=ih d;exact⟨w0,by simp[h1],h2⟩
lemma tx (v:Y W)(j:ℕ):cnt (frz v) j=cnt v j:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change fl ⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN⟩ j+cnt (frz v) j=_;rw[ih];rfl
lemma ty {v:Y W}{S:I ℕ}(h:aj v S):aj (frz v) S:=by refine⟨?_,?_⟩<;>rw[dw];exact h.1;exact h.2
lemma uc {P:Y ℕ}{v:Y W}(h:∀ w∈v,WOk P w):∀ w∈frz v,WOk P w:=by intro w hw;obtain⟨w0,d,rfl⟩:=bl hw;have h0:=h w0 d;exact⟨h0.pa,h0.pb,h0.ec,h0.ca,h0.cb⟩
lemma rk {l:ℕ}{v:Y W}(h:∀ w∈v,bx l w.s):∀ w∈frz v,bx l w.s:=by intro w hw;obtain⟨w0,d,rfl⟩:=bl hw;exact h w0 d
lemma rl {l:ℕ}{v:Y W}(h:∀ w∈v,SpOk l w):∀ w∈frz v,SpOk l w:=by intro w hw;obtain⟨w0,d,rfl⟩:=bl hw;have h0:=h w0 d;exact⟨h0.ep,h0.eq,h0.es0,h0.esN⟩
lemma lr {v:Y W}{d:ℕ}(h:∀ w∈v,w.r=0->w.s≤ d):k4 v≤ d:=by
 induction v with
 | nil=>simp[k4]
 | cons w v ih =>
  change(@Bool.rec (λ_=>ℕ) (k4 v) (@Bool.rec (λ_=>ℕ) w.s (k4 v) (Nat.ble w.s (k4 v))) (Nat.beq w.r 0):ℕ)≤ d;have e:=ih λ u hu=>h u (by simp[hu])
  cases hr:Nat.beq w.r 0 with
  | false=>exact e
  | true =>
   have hw:=h w (by simp) (A9 hr)
   cases Nat.ble w.s (k4 v)<;>simpa using (by omega:_)
lemma ie {v:Y W}{w:W}(d:w∈v)(f:w.r=0):w.s≤ k4 v:=by
 induction v with
 | nil=>simp at d
 | cons u v ih =>
  change w.s≤ @Bool.rec (λ_=>ℕ) (k4 v) (@Bool.rec (λ_=>ℕ) u.s (k4 v) (Nat.ble u.s (k4 v))) (Nat.beq u.r 0);simp only[A6] at d
  rcases d with rfl|d
  · rw[f,E3]
    cases hb:Nat.ble w.s (k4 v)
    · exact le_rfl
    · exact H1 hb
  · have e:=ih d
    cases Nat.beq u.r 0
    · exact e
    · cases hb:Nat.ble u.s (k4 v)
      · have:k4 v< u.s:=by by_contra hc;rw[B8 (by omega)] at hb;simp at hb
        change w.s≤ u.s;omega
      · exact e
lemma dy {v:Y W}(h:∀ w∈v,w.r≠0):k4 v=0 :=
 Nat.eq_zero_of_le_zero (lr λ w hw hr=>absurd hr (h w hw))
lemma sa (h:ℕ)(f:ℕ->Y W->J)(d:J)(l m g e n z:ℕ)(v:Y W)(j:∀ w∈v,SpOk l w)(go:(X->X->J)->Y X->J) : dz h f d l m g e n z v go=go (ad (n6 n e (ki h f m g e (Nat.pred n) z v))) (v.map (ab d l (c9 d l v))):=by
 rw[<-rv j];unfold dz n6
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma um {d:ℕ}{f:ℕ->Y W->J}{m g e n z:ℕ}{v:Y W}{a c:W}{j k:J}{s p q x y:ℕ}(u:d< s) : ki d f m g e n z v a c j k s p q x y=vq f m g e n z v a c j k s p q x y:=by
 have hb:Nat.ble s d=false:=D6.2 λ h=>by have:=H1 h;omega
 unfold ki;rw[hb]
lemma kk {d n e:ℕ}{f:ℕ->Y W->J}{m g n' z:ℕ}{v:Y W}{a c:W}{k u:J}{s p q x y:ℕ}(j:d< s)(h:n6 n e (ki d f m g e n' z v) a c k u s p q x y=false) : n6 n e (vq f m g e n' z v) a c k u s p q x y=false:=by
 unfold n6 at h⊢
 cases b1:Nat.ble n e<;>cases b2:Nat.ble (Nat.succ n) e<;>simp only[b1,b2,B2,B3,f0,f1,f2,bR,um j] at h⊢<;>exact h
lemma qg {j n e:ℕ}{f:ℕ->Y W->J}{m g u z:ℕ}{v:Y W}{d h:J}{l o:ℕ}{a c:W}(ha:SpOk l a)(hc:SpOk l c)(k:j< (c8 h a c).s)(hp:ad (n6 n e (ki j f m g e u z v)) (ab d l o a) (ab d l o c)=false) : n6 n e (vq f m g e u z v) a c (Nat.beq (qn d h l o a c) 0) (Nat.beq (qn d h l o c a) 0) (c8 h a c).s (c8 h a c).p (c8 h a c).q (c8 h a c).a (c8 h a c).b=false :=
 kk k (ct ha hc hp h)
lemma wg {R0 R1:ℕ->ℕ}{m T:ℕ}(h2:∀ d a b,(R1 a=0∨R1 b=0)->Al R1 d a b){k t:ℕ}{S:I ℕ}(hl:Live R0 m T k t S)(hm:a0 m T k t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) : Live R1 m T k t S∨∃ k0 d a b S1,k=k0+1∧R1 a≠0∧R1 b≠0∧Bi R0 d a b S S1∧Live R0 m T k0 t S1:=by
 induction hl with
 | stop=>exact A3 .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ
  have j:a^^^m∉C m (Q∪((insert a U:I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[E7,D9,F8] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A3 (A2 (by simp[hx]))
  have v:a^^^m∉U:=λ h=>j (A3 (A2 (by simp[h])));have f:R1 (a^^^m)=0:=by by_contra h;exact j (A3 (A3 h))
  have h0:a0 m T k t (C m (Q∪((insert (a^^^m) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (A3 (A2 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A2 (A3 (A3 hx))
   · simp only[E7,D9,F8] at hx
     rcases hx with rfl|hx
     · exact A3 rfl
     · exact A2 (A3 (A2 (by simp[hx])))
   · exact A2 (A2 hx)
  rcases ih h0 with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,n⟩,hl1⟩
  · exact A3 (.un h)
  · have nx:x≠a^^^m:=λ e=>hx (e ▸ f);have ny:y≠a^^^m:=λ e=>hy (e ▸ f)
    have h1:a^^^m∈V:=by
     have:a^^^m∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
     ext z;by_cases hz:z=a^^^m
     · subst hz;simp[v,C4 nx,C4 ny]
     · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A4,hz,G8,G5,ne_eq,G3,true_and] at this⊢
       exact this
    refine A2 ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,n⟩,?_⟩
    · rw[eU];ext z;simp only[A4];grind
    · ext z;simp only[A4];grind
    · refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[E2,D7 h1]
      rw[this];exact hl1
 | @bi k t d0 a b U hab hal0 hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ;have h3:Bi R0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,hal0⟩
  by_cases hW:R1 a≠0∧R1 b≠0
  · exact A2 ⟨k,d0,a,b,_,rfl,hW.1,hW.2,h3,hl⟩
  have n:Al R1 d0 a b:=h2 _ _ _ (by by_contra hc;push Not at hc;exact hW hc)
  have j:op d0 a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[E7,D9,F8] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A3 (A2 (by simp[hx]))
  have v:op d0 a b∉U:=λ h=>j (A3 (A2 (by simp[h])));have f:R1 (op d0 a b)=0:=by by_contra h;exact j (A3 (A3 h))
  have h0:a0 m T k t (C m (Q∪((insert (op d0 a b) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (A3 (A2 (by simp))) (A3 (A2 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A2 (A3 (A3 hx))
   · simp only[E7,D9,F8] at hx
     rcases hx with rfl|hx
     · exact A3 rfl
     · exact A2 (A3 (A2 (by simp[hx])))
   · exact A2 (A2 hx)
  rcases ih h0 with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
  · exact A3 (.bi hab n h)
  · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ f);have ny:y≠o:=λ e=>hy (e ▸ f)
    have h1:o∈V:=by
     have:o∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase o)):=by
     ext z;by_cases hz:z=o
     · subst hz;simp[v,C4 nx,C4 ny]
     · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A4,hz,G8,G5,ne_eq,G3,true_and] at this⊢
       exact this
    refine A2 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
     ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
    · rw[eU];ext z;simp only[A4];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
    · ext z;simp only[A4];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
    · refine .bi hab hal0 ?_
      have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E2,<-ho,D7 h1]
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
 | bi hab _ _ ih=>exact .bi hab (tj _ _ _) ih
lemma LiveGt.mono {R:ℕ->ℕ}{e f m T k t:ℕ}{S:I ℕ}(h:LiveGt R f m T k t S)(j:e≤ f):LiveGt R e m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi _ _ d _ _ _ hab hg _ ih=>exact .bi (d:=d) hab (hg.imp id λ hh=>by omega) ih
lemma Live.toGt {R:ℕ->ℕ}(f:RR R){e m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):LiveGt R e m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi k t d a b U hab hal _ ih =>refine .bi hab (A3 ?_) ih;by_contra hc;push Not at hc;exact f d a b hc.1 hc.2 hal
lemma Live.toGt0 {R:ℕ->ℕ}{m T k t:ℕ}{S:I ℕ}(f:Live Z0 m T k t S)(h:a0 m T k t (C m S)):LiveGt R 0 m T k t S:=by
 induction f with
 | stop=>exact .stop
 | @un k t a U f ih =>have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;exact .un (ih (hu.min f h).2)
 | @bi k t d a b U hab hal f ih =>have hb:Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have h0:op d a b≠0:=λ e=>hb.fresh f h (by rw[e];simp[C]);exact .bi hab (A2 (by omega)) (ih (hb.min f h).2)
lemma tw {R:ℕ->ℕ}(hR:RR R)(h7:∀ d a b,(R a=0∨R b=0)->Al R d a b){h4 m T:ℕ}{k t:ℕ}{S:I ℕ}(hl:LiveGt R h4 m T k t S)(hm:a0 m T k t (C m ({x|R x≠0}∪(S:Set ℕ)))) : Live R m T k t S∨∃ k0 d a b S1,k=k0+1∧R a≠0∧R b≠0∧h4< op d a b ∧ Bi Z0 d a b S S1∧LiveGt R (op d a b) m T k0 t S1:=by
 induction hl with
 | stop=>exact A3 .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ
  have j:a^^^m∉C m (Q∪((insert a U:I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.toZ0.steps.widen λ x hx=>?_;simp only[E7,D9,F8] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A3 (A2 (by simp[hx]))
  have h0:a^^^m∉U:=λ h=>j (A3 (A2 (by simp[h])));have f:R (a^^^m)=0:=by by_contra h;exact j (A3 (A3 h))
  have n:a0 m T k t (C m (Q∪((insert (a^^^m) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (A3 (A2 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A2 (A3 (A3 hx))
   · simp only[E7,D9,F8] at hx
     rcases hx with rfl|hx
     · exact A3 rfl
     · exact A2 (A3 (A2 (by simp[hx])))
   · exact A2 (A2 hx)
  rcases ih n with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt,⟨hxy,V,e1,rfl,h2⟩,hl1⟩
  · exact A3 (.un h)
  · have nx:x≠a^^^m:=λ e=>hx (e ▸ f);have ny:y≠a^^^m:=λ e=>hy (e ▸ f)
    have v:a^^^m∈V:=by
     have:a^^^m∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
     ext z;by_cases hz:z=a^^^m
     · subst hz;simp[h0,C4 nx,C4 ny]
     · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A4,hz,G8,G5,ne_eq,G3,true_and] at this⊢
       exact this
    refine A2 ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,hgt,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,h2⟩,?_⟩
    · rw[eU];ext z;simp only[A4];grind
    · ext z;simp only[A4];grind
    · refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[E2,D7 v]
      rw[this];exact hl1
 | @bi k t d0 a b U hab hgt0 hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ;have h6:Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,tj _ _ _⟩
  have j:op d0 a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.toZ0.steps.widen λ x hx=>?_;simp only[E7,D9,F8] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A3 (A2 (by simp[hx]))
  have h0:op d0 a b∉U:=λ h=>j (A3 (A2 (by simp[h])));have f:R (op d0 a b)=0:=by by_contra h;exact j (A3 (A3 h))
  have n:a0 m T k t (C m (Q∪((insert (op d0 a b) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (A3 (A2 (by simp))) (A3 (A2 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A2 (A3 (A3 hx))
   · simp only[E7,D9,F8] at hx
     rcases hx with rfl|hx
     · exact A3 rfl
     · exact A2 (A3 (A2 (by simp[hx])))
   · exact A2 (A2 hx)
  by_cases hW:R a≠0∧R b≠0
  · have h1:h4< op d0 a b:=hgt0.resolve_left (by push Not;exact hW)
    rcases ih n with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    · exact A2 ⟨k,d0,a,b,_,rfl,hW.1,hW.2,h1,h6,h.toGt hR⟩
    · have h3:op d x y≠op d0 a b:=by
       intro e;have h8:Bi Z0 d x y (insert (op d0 a b) U) (insert (op d x y) V):=⟨hxy,V,e1,rfl,hal'⟩;exact h8.fresh hl1.toZ0 (n.mono (r6 G0)) (a8 _ _ (by rw[e];simp))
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
         · subst hz;simp[h0,C4 nx,C4 ny]
         · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
           simp only[A4,hz,G8,G5,ne_eq,G3,true_and] at this⊢
           exact this
        refine A2 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
         ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
        · rw[eU];ext z;simp only[A4];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
        · ext z;simp only[A4];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
        · refine .bi (d:=d0) hab (A2 hlt) ?_
          have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E2,<-ho,D7 v]
          rw[this];exact hl1
      · refine A2 ⟨k0+1,d0,a,b,insert (op d0 a b) U,rfl,hW.1,hW.2,h1,h6,?_⟩;rw[e1];exact .bi (d:=d) hxy (A2 hgt) (hl1.mono (le_of_lt hgt))
  · have h5:R a=0∨R b=0:=by by_contra hc;push Not at hc;exact hW hc
    have h2:Al R d0 a b:=h7 _ _ _ h5
    rcases ih n with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    · exact A3 (.bi hab h2 h)
    · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ f);have ny:y≠o:=λ e=>hy (e ▸ f)
      have v:o∈V:=by
       have:o∈insert x (insert y V):=by rw[<-e1];simp
       simp at this;rcases this with h|h|h
       · exact absurd h.symm nx
       · exact absurd h.symm ny
       · exact h
      have eU:U=insert x (insert y (V.erase o)):=by
       ext z;by_cases hz:z=o
       · subst hz;simp[h0,C4 nx,C4 ny]
       · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
         simp only[A4,hz,G8,G5,ne_eq,G3,true_and] at this⊢
         exact this
      refine A2 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
       ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
      · rw[eU];ext z;simp only[A4];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
      · ext z;simp only[A4];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
      · refine .bi (d:=d0) hab (A3 h5) ?_
        have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E2,<-ho,D7 v]
        rw[this];exact hl1
lemma dv {R0 R1:ℕ->ℕ}{m T:ℕ}(h0:∀ d a b,(R1 a=0∨R1 b=0)->Al R1 d a b){k t:ℕ}{f:J}{a b:ℕ}{S S1:I ℕ}(h5:R1 a=0∨R1 b=0)(hb:Bi R0 f a b S S1)(hl:Live R0 m T k t S1)(hm:a0 m T (k+1) t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) : Live R1 m T k t S1∨∃ k0 d x y S',k+1=k0+1∧R1 x≠0∧R1 y≠0∧Bi R0 d x y S S'∧Live R0 m T k0 t S':=by
 obtain⟨h1,U,rfl,rfl,j⟩:=hb;set Q:Set ℕ:={x|R1 x≠0} with hQ
 have v:op f a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
  intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[E7,D9,F8] at hx
  rcases hx with rfl|hx
  · exact hg
  · exact A3 (A2 (by simp[hx]))
 have h2:op f a b∉U:=λ h=>v (A3 (A2 (by simp[h])));have n:R1 (op f a b)=0:=by by_contra h;exact v (A3 (A3 h))
 have h3:a0 m T k t (C m (Q∪((insert (op f a b) U:I ℕ):Set ℕ))):=by
  intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=f) (a:=a) (b:=b) (A3 (A2 (by simp))) (A3 (A2 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
  · exact A2 (A3 (A3 hx))
  · simp only[E7,D9,F8] at hx
    rcases hx with rfl|hx
    · exact A3 rfl
    · exact A2 (A3 (A2 (by simp[hx])))
  · exact A2 (A2 hx)
 rcases wg h0 hl h3 with h|⟨k0,d,x,y,S2,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
 · exact A3 h
 · set o:=op f a b with ho;have nx:x≠o:=λ e=>hx (e ▸ n);have ny:y≠o:=λ e=>hy (e ▸ n)
   have h4:o∈V:=by
    have:o∈insert x (insert y V):=by rw[<-e1];simp
    simp at this;rcases this with h|h|h
    · exact absurd h.symm nx
    · exact absurd h.symm ny
    · exact h
   have eU:U=insert x (insert y (V.erase o)):=by
    ext z;by_cases hz:z=o
    · subst hz;simp[h2,C4 nx,C4 ny]
    · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
      simp only[A4,hz,G8,G5,ne_eq,G3,true_and] at this⊢
      exact this
   refine A2 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
    ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
   · rw[eU];ext z;simp only[A4];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
   · ext z;simp only[A4];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
   · refine .bi h1 j ?_
     have:insert (op f a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E2,<-ho,D7 h4]
     rw[this];exact hl1
lemma v0 {R0:ℕ->ℕ}{m T a k t:ℕ}{d:J}{x y:ℕ}{S S1 S2:I ℕ}(hu:Un m a S S1)(f:a^^^m∉S)(nx:x≠a^^^m)(v:y≠a^^^m)(hb:Bi R0 d x y S1 S2)(hl:Live R0 m T k t S2) : ∃ S',Bi R0 d x y S S'∧Live R0 m T (k+1) (t+1) S':=by
 obtain⟨U,eS,e⟩:=hu;obtain⟨u,V,e1,e2,hal'⟩:=hb;have j:a^^^m∉U:=λ h=>f (by rw[eS];simp[h])
 have n:a^^^m∈V:=by
  have:a^^^m∈insert x (insert y V):=by rw[<-e1,e];simp
  simp at this;rcases this with h|h|h
  · exact absurd h.symm nx
  · exact absurd h.symm v
  · exact h
 have eU:U=insert x (insert y (V.erase (a^^^m))):=by
  ext z;by_cases hz:z=a^^^m
  · subst hz;simp[j,C4 nx,C4 v]
  · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[<-e,e1]
    simp only[A4,hz,G8,G5,ne_eq,G3,true_and] at this⊢
    exact this
 refine⟨insert a (insert (op d x y) (V.erase (a^^^m))),
  ⟨u,insert a (V.erase (a^^^m)),?_,?_,hal'⟩,?_⟩
 · rw[eS,eU];ext z;simp only[A4];grind
 · ext z;simp only[A4];grind
 · refine .un ?_
   have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[E2,D7 n]
   rw[this,<-e2];exact hl
lemma StOk.frz {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S):StOk P T l k t z (frz v) S:=by obtain⟨b,h1,h2,h3⟩:=d.bud;refine⟨ty d.rep,uc d.wok,rk d.good,rl d.spok,b,h1,h2,?_⟩;rw[h3];exact g9 λ j _=>by rw[tx]
lemma rx (F:ℕ->ℕ->ℕ->Y W->J)(l m g k t z:ℕ)(v:Y W)(y:ℕ)(h:mv F l m g k t z v y=false) : s8 (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v cu=false ∧ ∀ s,t=s+1->cp (pos' s) l (λ q z v=>ga s l (k - s) v (λ y => bif s8 (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (fi q) then true else xm s (λ s=>cp (pos' s) l (λ q' z v=>ga s l (k - 1 - s) v (λ y => s8 (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (fk q q'))) m g (k - 1 - s - y) v.length z (q+1) v))) m g (k - s - y) v.length z 0 (frz v)=false:=by
 change(@Bool.rec (λ_=>J) (xm t (λ s=>(λ v'=>cp (pos s) l (λ q z v=>ga s l (k - s) v (λ y =>
   (@Bool.rec (λ_=>J) (xm s (λ s=>cp (pos s) l (λ q' z v=>ga s l (k - 1 - s) v (λ y =>
    s8 (F (k - 3) s) (pos s) l m g (k - 2 - s - y) (j6 v) z v (fk q q')))
    m g (k - 1 - s - y) (j6 v) z (q+1) v)) true
    (s8 (F (k - 2) s) (pos s) l m g (k - 1 - s - y) (j6 v) z v (fi q)):J))) m g (k - s - y) (j6 v) z 0 v')
   (frz v))) true
   (s8 (F (k - 1) t) (pos t) l m g (k - t - y) (j6 v) z v cu):J)=false at h
 simp only[m6] at h;simp only[bR,t5] at h
 cases h1:s8 (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v cu with
 | true=>rw[h1] at h;simp at h
 | false =>
  rw[h1,B2] at h;refine⟨rfl,?_⟩;rintro s rfl;dsimp only[xm] at h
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
lemma bm {f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_127460__k14.X->V_meta_127460__k14.X->J)->Y V_meta_127460__k14.X->J}(u:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(j:S'.card≤ e)(hb:Bi R d' x y S S')(hl:Live R m T k' t S')(h0:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (ab d l (c9 d l v)) -> h (ab d l (c9 d l v) a) (ab d l (c9 d l v) c)=false∨h (ab d l (c9 d l v) c) (ab d l (c9 d l v) a)=false)(hp:s8 f d l m g e n z v go=false):∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw[up _ _ _ _ _ _ _ _ _ u.spok] at hp;obtain⟨a,ha,rfl⟩:=u.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=u.rep.mem.1 hb.sub.2.1
 rcases h0 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=ci X u hm hk hd hn j hb hl ha hc h;exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,m4],by rw[e,lu]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=ci X u hm hk hd hn j hb.symm hl hc ha h;exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,m4,g4],by rw[e,lu]⟩) id⟩
lemma ar {a1:ℕ}{f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{a c:W}{d':J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(b0:S'.card≤ e)(hb:Bi R d' a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(a2:a1< (c8 d' a c).s)(hp:ad (n6 n e (ki a1 f m g e (Nat.pred n) z v)) (ab d l (c9 d l v) a) (ab d l (c9 d l v) c)=false) : ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=c8 d' a c∨w∈v:=by
 subst hd hn;have q8:=hb.min hl hm.2;have a4:=hl.pos;have q5:=hb.fresh hl hm.2
 have q4:∀ w∈v,w.s≠(c8 d' a c).s:=λ w hw e=>q5 (by
  rw[<-m4,<-e];exact a8 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 have h9:(c8 d' a c).s≠0:=λ e=>q5 (by rw[<-m4,e];simp[C]);have q0:(c8 d' a c).s≠m:=λ e=>q5 (by rw[<-m4,e];simp[C]);obtain⟨r0,a3,h6⟩:=y7 (c8 d' a c) v q4;obtain⟨s1,s2,s3,s4⟩:=eh q4 a3 hs.rep.1 ha hc hb.1;have hp:=qg (hs.spok a ha) (hs.spok c hc) a2 hp;generalize hoa:Nat.beq (qn (pos' t) d' l (c9 (pos' t) l v) a c) 0=da at hp;generalize hoc:Nat.beq (qn (pos' t) d' l (c9 (pos' t) l v) c a) 0=dc at hp
 have q3:∀ {x y:W},(∀ i,(Nat.land (sp (pos' t) l x.s) (c9 (pos' t) l v)).testBit i=true->bif d' then y.s.testBit (NN+i)=false else y.s.testBit i=true) ->
   qn (pos' t) d' l (c9 (pos' t) l v) x y=0:=by
  intro x y hu;unfold qn;generalize Nat.land (sp (pos' t) l x.s) (c9 (pos' t) l v)=u at *
  cases d'
  · simp only[B2,nl,nx] at hu⊢;apply A7;intro i;have:=hu i;rw[B6,A5];cases h1:u.testBit i<;>simp_all
  · simp only[B3,nl,qp] at hu⊢;apply A7;intro i;have:=hu i;rw[A5,C7];cases h1:u.testBit i<;>simp_all
 have fa:a.s∉S'->da=true:=λ h=>by
  rw[<-hoa,q3 λ i hi=>bh X hs.rep hb hl ha h hi];rfl
 have fc:c.s∉S'->dc=true:=λ h=>by
  rw[<-hoc,q3 λ i hi=>bh X hs.rep hb.symm hl hc h hi];rfl
 have b2:2≤ v.length:=by
  rw[<-hs.rep.card];have:({a.s,c.s}:I ℕ)⊆S:=by intro x hx;simp at hx;rcases hx with rfl|rfl;exacts [hb.sub.1,hb.sub.2.1]
  have h2:=F9 this;rwa[Finset.card_pair hb.1] at h2
 have b1:Nat.pred v.length+1=v.length:=by simp[Nat.pred_eq_sub_one];omega
 have h7:∀ {ka kc:J} {r:Y W},ka=decide (a.s∈S')->kc=decide (c.s∈S')->Shape (c8 d' a c) a c v ka kc r ->
   r.length=S'.card∧StOk P T l k t (z+(a.c&&&c.c) - (c8 d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
   ∀ w∈r,w=c8 d' a c∨w∈v:=by
  intro ka kc r h1 h2 h3;have:=(u6 X hs hm hk hb hl ha hc h1 h2 h3).1;exact⟨this.rep.card.symm,this,λ w hw=>h3.mem hw⟩
 have q7:∀ {z':ℕ} {r:Y W} {mk:(Y W->J)->J},(∀ h,mk h=h r)->StOk P T l k t z' r S'->(∀ w∈r,w=c8 d' a c∨w∈v) ->
   b8 f g mk z'=false->∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=c8 d' a c∨w∈v :=
  λ{z' r mk} h1 h2 h3 h4=>⟨z',r,e7 X h1 h2 q8 hk h4,h2,h3⟩
 by_cases q1:a.s∈S'<;>by_cases q2:c.s∈S'
 · obtain⟨c1,c3,c4⟩:=h7 (by simp[q1]) (by simp[q2]) s4;have j:=s4.len;simp at j;have h5:=(u6 X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s4).2;have q6:Nat.beq (Nat.land (z+(a.c&&&c.c) - (c8 d' a c).c - a.c) g) g=true:=by simpa using h5 false true (λ_=>rfl) (λ h=>by simp at h)
   have h0:=i6 (e8 hp (λ h=>by omega) (λ h=>by omega)) h9 q0 (h5 da dc (λ_=>rfl) (λ_=>rfl)) h6
   exact q7 (λ_=>rfl) c3 c4 ((f9 h0).2.2.2 (by omega) q6)
 · obtain⟨c1,c3,c4⟩:=h7 (by simp[q1]) (by simp[q2]) s2;have j:=s2.len;simp only[B3,B2] at j;have h5:=(u6 X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s2).2;have q6:Nat.beq (Nat.land (z+(a.c&&&c.c) - (c8 d' a c).c - a.c) g) g=true:=by simpa using h5 false true (λ_=>rfl) (λ h=>by simp at h)
   have h0:=i6 (e8 hp (λ h=>by omega) (λ h=>A2 (fc q2))) h9 q0 (h5 da dc (λ_=>rfl) (λ h=>by rw[fc q2] at h;simp at h)) h6
   have h8:=(f9 h0).2.1 (fc q2) (by omega) q6;rw[af] at h8;exact⟨_,_,h8,by simpa using c3,c4⟩
 · obtain⟨c1,c3,c4⟩:=h7 (by simp[q1]) (by simp[q2]) s3;have j:=s3.len;simp only[B3,B2] at j;have h5:=(u6 X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s3).2;have h0:=i6 (e8 hp (λ h=>by omega) (λ h=>A3 (fa q1))) h9 q0 (h5 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ_=>rfl)) h6
   exact q7 (λ h=>af _ _ h) (by simpa using c3) c4 ((f9 h0).2.2.1 (fa q1) (by omega))
 · obtain⟨c1,c3,c4⟩:=h7 (by simp[q1]) (by simp[q2]) s1;have j:=s1.len;simp only[B2] at j;have h5:=(u6 X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s1).2;have h0:=i6 (e8 hp (λ h=>⟨fa q1,fc q2⟩) (λ h=>A3 (fa q1))) h9 q0 (h5 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ h=>by rw[fc q2] at h;simp at h)) h6
   have h8:=(f9 h0).1 (fa q1) (fc q2);rw[vv] at h8;exact⟨_,_,h8,by simpa using c3,c4⟩
lemma rz {h0:ℕ}{f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_127460__k14.X->V_meta_127460__k14.X->J)->Y V_meta_127460__k14.X->J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(j:S'.card≤ e)(hb:Bi R d' x y S S')(hl:Live R m T k' t S')(u:h0< op d' x y)(h4:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (ab d l (c9 d l v)) -> h (ab d l (c9 d l v) a) (ab d l (c9 d l v) c)=false∨h (ab d l (c9 d l v) c) (ab d l (c9 d l v) a)=false)(hp:dz h0 f d l m g e n z v go=false):∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw[sa _ _ _ _ _ _ _ _ _ _ hs.spok] at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases h4 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=ar X hs hm hk hd hn j hb hl ha hc (by rw[m4];exact u) h;exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,m4],by rw[e,lu]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=ar X hs hm hk hd hn j hb.symm hl hc ha (by rw[m4,g4];exact u) h;exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,m4,g4],by rw[e,lu]⟩) id⟩
lemma ij {R:ℕ->ℕ}(hR:RR R){F:ℕ->ℕ->ℕ->Y W->J}(hF:∀ {R':ℕ->ℕ},RR R'->∀ (k t z:ℕ) (v:Y W) (S:I ℕ),F k t z v=false->StOk P T l k t z v S->vf R' v->∀ k'≤ k,¬ Min R' m T k' t S){k t z y:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(a1:vf R v)(y0:2≤ v.length)(h:mv F l m g k t z v y=false):∀ k'≤ k,Min R m T k' t S->(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S))->False:=by
 intro k' hk hm hy;obtain⟨hA,hN⟩:=rx F l m g k t z v y h;have q0:=hs.rep.card
 have q6:∀ {R':ℕ->ℕ} {v r:Y W} {o:ℕ},vf R' v->(∀ w∈r,(w.s=o∧w.r=0)∨w∈v)->vf R' r:=by
  intro R' v r o hv hr w hw
  rcases hr w hw with ⟨_,h⟩|h
  · exact A3 h
  · exact hv w h
 have q7:∀ {R':ℕ->ℕ} {v r:Y W} {a:W},vf R' v->(∀ w∈r,w=g8 l m a∨w∈v)->vf R' r:=by
  intro R' v r o hv hr w hw
  rcases hr w hw with h|h
  · exact A3 (by rw[h];rfl)
  · exact hv w h
 have q3:∀ {k0:ℕ} {d:J} {a b:ℕ} {S1:I ℕ},k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->False:=by
  intro k0 d a b S1 hk' hb hl;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩
  obtain⟨z',r,hf,b0,h0⟩:=bm X hs hm (by omega) rfl rfl (NK.sizeB q0 hm hk hb hl hy) hb hl (λ h xs hp a c ha hc hax hcy hxs=>by
   subst hxs;refine fh hp (B9 ha) (B9 hc) ?_ ?_
   · intro e;have:a.s=c.s:=congrArg V_meta_127460__k14.X.s e;exact hb.1 (by rw[<-hax,<-hcy,this])
   · by_contra hc';push Not at hc';obtain⟨_,U,_,_,q8⟩:=hb;have h1:a.r=R a.s:=(a1 a ha).resolve_left hc'.1;have h2:c.r=R c.s:=(a1 c hc).resolve_left hc'.2;have g1:a.r≠0:=hc'.1;have g2:c.r≠0:=hc'.2;rw[<-hax,<-hcy] at q8
     exact hR _ _ _ (by rw[<-h1];exact g1) (by rw[<-h2];exact g2) q8) hA
  exact hF hR _ _ _ _ _ hf b0 (q6 a1 h0) k0 (by simpa using hk) (hb.min hl hm.2)
 classical
 let R1:ℕ->ℕ:=λ x=>if x∈S then 3 else 0
 have v3:RR R1:=by
  intro d' x y hx hy q8;have x4:x∈S:=by by_contra h';simp[R1,h'] at hx
  have b1:y∈S:=by by_contra h';simp[R1,h'] at hy
  simp only[Al,R1,if_pos x4,if_pos b1] at q8
  cases d'<;>simp at q8
 have h5:∀ d' x y,(R1 x=0∨R1 y=0)->Al R1 d' x y:=by intro d' x y hxy;unfold Al;rcases hxy with h|h<;>rw[h]<;>cases d'<;>simp
 have a2:vf R1 (frz v):=by intro w hw;right;obtain⟨w0,x1,rfl⟩:=bl hw;have x2:w0.s∈S:=hs.rep.mem.2 ⟨w0,x1,rfl⟩;simp[R1,x2]
 rcases jl k' t S hm (by omega) with
  ⟨k0,d,a,b,S1,rfl,hb,hl⟩|⟨k0,t0,a,d,c,S1,S2,rfl,rfl,hu,hb,hl⟩ |
  ⟨k0,t0,a,a',d,S1,S2,S3,rfl,rfl,hu,hne,hu',hb,hl⟩
 · exact q3 rfl hb hl
 · obtain⟨k,rfl⟩:∃ j,k=j+2:=⟨k - 2,by omega⟩;have q1:=hb.live hl;have h4:a^^^m∉S:=λ h=>hu.fresh q1 hm.2 (a8 _ _ (by simpa using h))
   have v4:a0 m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S1:Set ℕ))):=by
    intro q u hu' hq hqt hsol;refine hm.2 (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (a8 _ _ (by simpa using hu.sub.1)) (hsol.widen ?_));rintro x ((hx|hx)|hx)
    · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
      exact A2 (A3 h9)
    · have q5:=hu.sub.2 hx;simp only[A4] at q5
      rcases q5 with rfl|q5
      · exact A3 rfl
      · exact A2 (A3 q5)
    · exact A2 (A2 hx)
   have u1:R1 (a^^^m)=0∨R1 c=0:=A3 (by simp[R1,h4])
   rcases dv h5 u1 hb hl v4 with hl'|⟨k1,d',x,y,S1',hk1,hx,b1,f,hl1'⟩
   · have f:Bi R1 d (a^^^m) c S1 S2:=by
      obtain⟨c4,U,e1,e2,_⟩:=hb;exact⟨c4,U,e1,e2,h5 _ _ _ (A3 (by simp[R1,h4]))⟩
     have a4:=hs.frz;obtain⟨wa,v1,rfl⟩:=a4.rep.mem.1 hu.sub.1;have h2:=hN t0 rfl;obtain⟨z1,r1,h3,n,q2⟩:=s9 X (k:=k+1) a4 hm (by omega) (ln v).symm (NK.sizeU q0 hm hk hu q1 hy) hu q1 v1 (by omega) h2;have h6:Min R1 m T (k0+1) t0 S1:=⟨f.live hl',(hu.min q1 hm.2).2⟩;obtain⟨y1,c3,v2⟩:=l9 X n h6 (by omega);have h3:=(c3 _).symm.trans h3;beta_reduce at h3;rw[Bool.cond_eq_ite] at h3
     split_ifs at h3 with hf2
     rw[Bool.not_eq_true] at hf2
     obtain⟨z',r,hf,b0,h0⟩:=bm X n h6 (by omega) rfl rfl (NK.sizeB n.rep.card h6 (by omega) f hl' v2) f hl' (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact A3 (fj (by rw[List.map_map];simpa[Function.comp_def,ab] using n.rep.1) hp (B9 ha) hax (B9 hc) (λ e=>f.1 (by rw[<-hcy,<-e];rfl)))) hf2
     exact hF v3 _ _ _ _ _ hf b0 (q6 (q7 a2 q2) h0) k0 (by simpa using hk) (f.min hl' h6.2)
   · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
     have c0:y∈S:=by by_contra h';simp[R1,h'] at b1
     obtain⟨S',u0,u2⟩:=v0 hu h4 (λ e=>h4 (e ▸ h9)) (λ e=>h4 (e ▸ c0)) f hl1';exact q3 (by omega) u0 u2
 · obtain⟨k,rfl⟩:∃ j,k=j+3:=⟨k - 3,by omega⟩;have q1:=hb.live hl;have a3:=hu'.live q1;have h4:a^^^m∉S:=λ h=>hu.fresh a3 hm.2 (a8 _ _ (by simpa using h));have c2:a'^^^m∉S1:=λ h=>hu'.fresh q1 (hu.min a3 hm.2).2 (a8 _ _ (by simpa using h))
   have c1:a'^^^m∉S:=by
    intro h0
    have u4:a'^^^m≠a:=by intro eq;apply hne;have:=congrArg (·^^^m) eq;rw[Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at this;exact this
    obtain⟨U,eS,w2⟩:=hu;rw[eS,A4] at h0
    rcases h0 with h1|h1
    · exact u4 h1
    · exact c2 (by rw[w2];simp[h1])
   have w1:a0 m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S2:Set ℕ))):=by
    intro q u hu1 hq hqt hsol
    refine hm.2 (q+2) (u+2) (by omega) (by omega) (by omega)
     (.un (a:=a) (a8 _ _ (by simpa using hu.sub.1))
      (.un (a:=a') (by
       have h1:=hu.sub.2 hu'.sub.1;simp only[A4] at h1
       rcases h1 with rfl|h1
       · exact A3 rfl
       · exact A2 (a8 _ _ (by simpa using h1))) (hsol.widen ?_)))
    rintro x ((hx|hx)|hx)
    · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
      exact A2 (A2 (A3 h9))
    · have h8:=hu'.sub.2 hx;simp only[A4] at h8
      rcases h8 with rfl|h8
      · exact A3 rfl
      · have h7:=hu.sub.2 h8;simp only[A4] at h7
        rcases h7 with rfl|h7
        · exact A2 (A3 rfl)
        · exact A2 (A2 (A3 h7))
    · exact A2 (A2 (A2 hx))
   have u1:R1 (a^^^m)=0∨R1 (a'^^^m)=0:=A3 (by simp[R1,h4])
   rcases dv h5 u1 hb hl w1 with hl'|⟨k1,d',x,y,S2',hk1,hx,b1,hb2,hl2'⟩
   · have f:Bi R1 d (a^^^m) (a'^^^m) S2 S3:=by
      obtain⟨c4,U,e1,e2,_⟩:=hb;exact⟨c4,U,e1,e2,h5 _ _ _ (A3 (by simp[R1,h4]))⟩
     have a4:=hs.frz;obtain⟨wa,v1,rfl⟩:=a4.rep.mem.1 hu.sub.1;have h2:=hN (t0+1) rfl;obtain⟨z1,r1,h3,n,q2⟩:=s9 X (k:=k+2) a4 hm (by omega) (ln v).symm (NK.sizeU q0 hm hk hu a3 hy) hu a3 v1 (by omega) h2;have h6:Min R1 m T (k0+2) (t0+1) S1:=⟨hu'.live (f.live hl'),(hu.min a3 hm.2).2⟩;obtain⟨y1,c3,v2⟩:=l9 X n h6 (by omega);have h3:=(c3 _).symm.trans h3;beta_reduce at h3;rw[Bool.cond_eq_ite] at h3
     split_ifs at h3 with hf2
     obtain⟨wa',hwa',rfl⟩:=n.rep.mem.1 hu'.sub.1;obtain⟨z2,r2,b2,q4,u3⟩:=s9 X (k:=k+1) n h6 (by omega) rfl (NK.sizeU n.rep.card h6 (by omega) hu' (f.live hl') v2) hu' (f.live hl') hwa' (by omega) h3;have b3:Min R1 m T (k0+1) t0 S2:=⟨f.live hl',(hu'.min (f.live hl') h6.2).2⟩;obtain⟨y2,x0,x8⟩:=l9 X q4 b3 (by omega);have b2:=(x0 _).symm.trans b2;beta_reduce at b2
     obtain⟨z',r,hf,b0,h0⟩:=bm X q4 b3 (by omega) rfl rfl (NK.sizeB q4.rep.card b3 (by omega) f hl' x8) f hl' (λ h xs hp a c ha hc hax hcy hxs=>by
      subst hxs
      exact A3 (fm (by rw[List.map_map];simpa[Function.comp_def,ab] using q4.rep.1) hp (B9 ha) hax (B9 hc) hcy)) b2
     exact hF v3 _ _ _ _ _ hf b0 (q6 (q7 (q7 a2 q2) u3) h0) k0 (by simpa using hk) (f.min hl' b3.2)
   · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
     have c0:y∈S:=by by_contra h';simp[R1,h'] at b1
     obtain⟨S1',hb1',hl1'⟩:=v0 hu' c2 (λ e=>c1 (e ▸ h9)) (λ e=>c1 (e ▸ c0)) hb2 hl2';obtain⟨S',u0,u2⟩:=v0 hu h4 (λ e=>h4 (e ▸ h9)) (λ e=>h4 (e ▸ c0)) hb1' hl1';exact q3 (by omega) u0 u2
theorem kh : ∀ (fuel:ℕ) {R:ℕ->ℕ},RR R->∀ (k t z:ℕ) (v:Y W) (S:I ℕ),a5 l m g fuel k t z v=false->StOk P T l k t z v S->vf R v -> ∀ k'≤ k,¬ Min R m T k' t S:=by
 intro fuel
 induction fuel with
 | zero =>intro R _ k t z v S h hs _ k' hk hm;change f5 (pos t) l (k+1 - t) v=false at h;rw[t5,e6 X hs hm hk] at h;exact Bool.noConfusion h
 | succ fuel ih =>
  intro R hR k t z v S h hs hcod k' hk hm;change(@Bool.rec (λ_=>J) (ga t l (k+1 - t) v (λ y=>mv (a5 l m g fuel) l m g k t z v y)) (f5 (pos t) l (k+1 - t) v) (Nat.ble (j6 v) 1):J)=false at h;simp only[m6] at h;rw[bR,t5] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw[h0,B3,e6 X hs hm hk] at h;exact Bool.noConfusion h
  | false =>
   rw[h0,cond_false] at h
   have d:2≤ v.length:=by by_contra hc;rw[B8 (by omega)] at h0;simp at h0
   obtain⟨y,e,f⟩:=l9 X hs hm hk;have hy:=(e _).symm.trans h;beta_reduce at hy;exact ij X hR (λ hR'=>ih hR') hs hcod d hy k' hk hm f
end sound
lemma NK.toR {m T k t:ℕ}{S:I ℕ}(h:NK Z0 m T k t S):NK R m T k t S :=
 ⟨λ d a b S1 k0 e hb hl=>h.1 d a b S1 k0 e (hb.rel λ d a b _=>tj d a b) (hl.rel λ d a b _=>tj d a b),
  λ a S1 k0 t0 e e' hu hl=>h.2 a S1 k0 t0 e e' hu (hl.rel λ d a b _=>tj d a b)⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma ed {R:ℕ->ℕ}(hR:RR R)(h8:∀ d a b,(R a=0∨R b=0)->Al R d a b){K:ℕ}{f:ℕ->ℕ->ℕ->Y W->J}(hF:∀ (k t z:ℕ) (v:Y W) (S:I ℕ),f k t z v=false->StOk P T l k t z v S->(∀ w∈v,w.r=R w.s) -> ∀ n≤ k,LiveGt R (k4 v) m T n t S->a0 m T n t (C m ({x|R x≠0}∪(S:Set ℕ)))->False){k t z y:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(h3:∀ w∈v,w.r=R w.s)(h6:2≤ v.length){n:ℕ}(hk:n≤ k)(hl:LiveGt R (k4 v) m T n t S)(h0:a0 m T n t (C m ({x|R x≠0}∪(S:Set ℕ))))(hy:y=0∨(y=1∧v.length+t=k∧NK Z0 m T n t S))(h2:mv (a5 l m g K) l m g k t z v y=false)(h1:∀ (k0:ℕ) (d:J) (a b:ℕ) (S1:I ℕ),n=k0+1->R a≠0->R b≠0->k4 v< op d a b -> Bi Z0 d a b S S1->Live Z0 m T k0 t S1 -> ∃ z' r,f (k - 1) t z' r=false∧StOk P T l (k - 1) t z' r S1∧∀ w∈r,(w.s=op d a b∧w.r=0)∨w∈v):False:=by
 have h7:Min Z0 m T n t S:=⟨hl.toZ0,h0.mono (r6 G0)⟩
 rcases tw hR h8 hl h0 with hlR|⟨k0,d,a,b,S1,rfl,ha,hb',hlt,hb,hl1⟩
 · exact ij X hR (λ hR'=>kh X K hR') hs (λ w hw=>A2 (h3 w hw)) h6 h2 n hk ⟨hlR,h7.2⟩ (hy.imp id λ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 · obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;obtain⟨z',r,hf,q0,h4⟩:=h1 k0 d a b S1 rfl ha hb' hlt hb hl1.toZ0
   have h9:R (op d a b)=0:=by
    by_contra hne;refine h0 k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen λ x hx=>?_);have e:=hb.sub.2.2 hx;simp only[A4] at e
    rcases e with rfl|e
    · exact A3 (A3 hne)
    · exact A3 (A2 e)
   have h5:k4 r≤ op d a b:=lr λ w hw hr0=>by
    rcases h4 w hw with ⟨e1,_⟩|hwv
    · omega
    · have q4:w.s≤ k4 v:=ie hwv hr0;omega
   refine hF _ _ _ _ _ hf q0 ?_ k0 (by simpa using hk) (hl1.mono h5) ?_
   · intro w hw
     rcases h4 w hw with ⟨e1,e2⟩|h
     · rw[e1,e2,h9]
     · exact h3 w h
   · intro q u hu' hq hqt hs';refine h0 (q+1) u hu' (by omega) (by omega) (.bi (d:=d) (a:=a) (b:=b) (A3 (A2 hb.sub.1)) (A3 (A2 hb.sub.2.1)) (hs'.widen ?_));rintro x ((hx|hx)|hx)
     · exact A2 (A3 (A3 hx))
     · have e:=hb.sub.2.2 hx;simp only[A4] at e
       rcases e with rfl|e
       · exact A3 rfl
       · exact A2 (A3 (A2 e))
     · exact A2 (A2 hx)
lemma or_false' {a b:J}(h:(@Bool.rec (λ_=>J) b true a:J)=false):a=false∧b=false:=by
 clear X
 cases a<;>simp_all
theorem ib {R:ℕ->ℕ}(hR:RR R)(h3:∀ d a b,(R a=0∨R b=0)->Al R d a b){K:ℕ}:∀ (fuel k t z:ℕ) (v:Y W) (S:I ℕ), b7 l m g K fuel k t z v=false->StOk P T l k t z v S->(∀ w∈v,w.r=R w.s) -> ∀ k'≤ k,LiveGt R (k4 v) m T k' t S->a0 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))->False:=by
 intro fuel
 induction fuel with
 | zero =>intro k t z v S h hs _ k' hk hl hmW;change f5 (pos t) l (k+1 - t) v=false at h;have f:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (r6 G0)⟩;rw[t5,e6 X hs f hk] at h;exact Bool.noConfusion h
 | succ fuel ih =>
  intro k t z v S h hs hcod k' hk hl hmW
  change(@Bool.rec (λ_=>J) (ga t l (k+1 - t) v (λ y=>@Bool.rec (λ_=>J) (mv (a5 l m g K) l m g k t z v y) true
    (dz (k4 v) (b7 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) (j6 v) z v kq))) (f5 (pos t) l (k+1 - t) v) (Nat.ble (j6 v) 1):J)=false at h
  simp only[m6] at h;rw[bR,t5] at h
  cases h0:Nat.ble v.length 1 with
  | true =>have f:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (r6 G0)⟩;rw[h0,B3,e6 X hs f hk] at h;exact Bool.noConfusion h
  | false =>
   rw[h0,cond_false] at h
   have u:2≤ v.length:=by by_contra hc;rw[B8 (by omega)] at h0;simp at h0
   have f:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (r6 G0)⟩;obtain⟨y,h2,h1⟩:=l9 X hs f hk;have hy:=(h2 _).symm.trans h;beta_reduce at hy;obtain⟨h6,h7⟩:=or_false' X hy;refine ed X hR h3 ih hs hcod u hk hl hmW h1 h7 λ k0 d a b S1 hk' ha hb' hlt hb hl1=>?_;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;have n:=hs.rep.card
   exact rz X hs f (by omega) rfl rfl (NK.sizeB n f hk hb hl1 h1) hb hl1 hlt (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs;have h4:wa.r≠0:=by rw[hcod wa hwa,hax];exact ha
    have h5:wc.r≠0:=by rw[hcod wc hwc,hcy];exact hb'
    exact qh hp (ev (B9 hwa) h4) (ev (B9 hwc) h5) (λ e=>hb.1 (by rw[<-hax,<-hcy];exact congrArg V_meta_127460__k14.X.s e))) h6
end sound
def rawP : List ℕ:=[0x3ff007ffc007ff000003ffc00007fe00fff003ff800003ffe000000000000000000000000002ab34958801d62406aa2d1a8200fa04860002e2016100744041a21800c36100d0f02041c040418000000000000000001b0fdd21df7611dec84392f7f511c9fda43efcc4f7a222e4fde948a3a139109d31a84b49b44559ffdff7f0007f8003ffdff7f0003fc003e000fc007e001f003f7ef7807efc003fbf003f7e001f700aaaaaaaaaaaaaaaa,0x7f800007ffdff000000ff8000007f00000fff7f800000ff8000003ffc0007ffefff7ffbffbfff4d5595add7c80482b35565d5f5e10092baf780415bbbf2086ac13c22d78120eee244ebc08977c43c0000000000000001fad8141efb779841083dee48601f9c8203f75ec610403f4b84180f6a2201bd93b29ea4fa4ed51ffdff7f7ff000003ffdff7f7ff800003effe00007effc0003f00f0007e00003f80003f00001f000cccccccccccccccc,0x7fbff7f000000000000ffbffdff7f7fefe00000000000ffbffeffbffdfff0000fff0003ff800071e6fc311b11a8ecdc77bc18c646331cdb7ab777c02144108f5f90c71abb7ba084088f9fbfe088c80000000000000001bcded758a042108010316c5d435dddeaeac2080420042c6b1f11cbb33b381103dcc8c0bf80061ffdff00000000003ffdff00000000003effefdff000000003f7e00007efdff8000003f7effc0000f0f0f0f0f0f0f0f0,0x7fbff7f7ffdff7ff7fe000000007f7fefefff7fbffbfe0000000000000000000fff7ff80000007e7701c9e41e4f10ff91c1e1788bc5e0eba33a7a5ebe67df201021081f3d7ccfcfdfc1081045111000000000000000013e9f57d0bd43d0f41ea048100219d9f2f28788e47c0f0802080103c03c201e03ff0ff82c00981ffc0000000000003ffc0000000000003effefdff7effdf7f800000007efdffbfbf7f80000000000ff00ff00ff00ff00,0x7fbff7f7ffdff7ff7feffbffdff000000000000000000000000003ffdfff7ffe00000000000007f87e5f5f99f8fe6e0060101810c0600f3dc3d7d9d3d879ecf9db9ef8020410808100211218200600000000000000001deef9f9f3e7bdef9df3e6f9e7b911100830410884088300c10200ffc7fc1dfe1e00f003008e01ffdff7f7ff7fbff80000000000000003effefdff7effdf7fbf7ef7bf00000000000000000000000ffff0000ffff0000,0x7fbff7f7ffdff7ff7feffbffdff7f7fefefff7fbffbfeffbffeff8000000000000000000000007ff7f9f9fe1feff8ffe7f9f9fe0ff7fce3e03e7e1e3e07df0c1e218c1c3e7e0f0f9f0c1e3e0419800000000000000001e0f0181fc07c1f01e03f8fe07c1e1e0303f81f0f80f03f8fe03e0c004001e002001000c00f001ffdff7f7ff7fbffbffdff7f7ffbfdff800000000000000000000000000000000000000000000000ffffffff00000000]
def xw (e:ℕ × ℕ):ℕ:=rawP.getD e.1 0|||rawP.getD e.2 0
def p8 (E:List (ℕ × ℕ)):List ℕ:=rawP++E.map xw
def xk : List (ℕ × ℕ):=[]
def uu : List ℕ:=p8 xk
def FPM : ℕ:=2 ^ 64 - 1
def xp : ℕ:=2 ^ NN - 1
def TG : ℕ:=0x1feffdfdfff7fdffdffbfefff7fdfdffbfbffdfeffeffbfefffbfefff7ffdfffbffdffeffefffdffdff7f7ff7fbffbffdff7f7ffbfdffbeffefdff7effdf7fbf7ef7bf7efdffbfbf7fbf7effdf77f808f808fffabbbbb
def KL : List ℕ:=[0x1b0ffd21fff611ffc84392fff511c9ffa43ffcc4ffe222e4fff948a3a139109d31a84b49b44559ffdff7f2007f8903ffdff7f0803fc123e000fc807e401f103f7ef7807efc403fbf083f7e101f700aaaaaaaaaaaaaaaa,0x1fed8141fff7fd841083fee48601fdc8203ffdfe610403feb84180fff2201fffbffdffeffefffdffdff7f7ff20120bffdff7f7ff84024beffe01057effc821bf04f08b7e0483bf8913bf0225df10fcccccccccccccccc,0x1feffdfd8a0421080103fefff7fdfdffbfac2080420043fefffbfefff7ffc1103ffc8c0ffe0061ffdff0c46c46a3b3ffdff0631918cc73effefdff008510423f7e431c7efdff8210223f7effc2232f0f0f0f0f0f0f0f0,0x1feffdfdfff7fdffdffa04810021fdffbfbffdfeffeff8802080103c03c201e03ffdffe2c00981ffdc072790793c43ffc70785e22f1783effefdff7effdf7f804084207efdffbfbf7f84204114444ff00ff00ff00ff00,0x1feffdfdfff7fdffdffbfefff7fd11100830410884088300c10200fff7ffdfff9e00f003008e01ffdff7f7ff7fbffb8018040604301803effefdff7effdf7fbf7ef7bf00810420204008448608018ffff0000ffff0000,0x1feffdfdfff7fdffdffbfefff7fdfdffbfbffdfeffeffbfefffbfec004001e002001000c00f001ffdff7f7ff7fbffbffdff7f7ffbfdffb8f80f9f878f81f7c3078863070f9f83c3e7c3078f810660ffffffff00000000,0x3ff023fe208ffe213fffff080ffffe027fc103ff085fffff0217ffffffffffffffffffffffffff5532da9fff8a7ffe5574b95fffc17ffe7fff47ffa7ffe2ffef9779ffcf27ffcbc3ffef8fffef9ff5555555555555555,0x205ffffe104887fffffc21fffffe07ffffc08a13fffffc0bffffff095fffe426c4d615b05b12aecaa9a948a0fffffd32aa68a8287ffffd1421ffff91103fffd4ff0fffa1ffffc47fffd0ffffe0fff3333333333333333,0x2432128bfffffffffffce93a2bca2221517ffffffffffd394e0ee344cc4c7fffc233fff407fffe38640ffffffffffc8e210ffffffffffc92152220ffffffffc281ffff9512117fffffc181007ffff0f0f0f0f0f0f0f0f,0x2c160a82f42bc2f0be17fffffffe6260d0d78771b83f0fffffffffffffffffffc00f007ffffffe063ffffffffffffc01bffffffffffffc51731616850660837fffffff830a0cc0c080fffffffffff00ff00ff00ff00ff,0x221106060c184210620c19061847ffffffffffffffffffffffffff003803e201fffffffffffffe01e068281981c067fffffffffffffffc308f0a098b09e184c1891841fffffffffffffffffffffff0000ffff0000ffff,0x21f0fe7e03f83e0fe1fc0701f83e1e1fcfc07e0f07f0fc0701fc1ffffffffffffffffffffffffe002018180780401c0060181807c0200ffffffffffffffffffffffffffffffffffffffffffffffff00000000ffffffff]
def zk : List ℕ->ℕ->ℕ:=@List.rec _ (λ_=>ℕ->ℕ) (λ_=>0) (λ k _ ih Z=>Nat.lor (@Bool.rec (λ_=>ℕ) 0 k (Nat.beq (Nat.land Z 1) 1)) (ih (Nat.shiftRight Z 1)))
def kz (Z:Nat):Nat:=zk KL Z
def lz (Z:ℕ):ℕ:=Nat.land AA (Nat.xor (kz Z) xp)
def fz (Z:ℕ):ℕ:=Nat.land FPM (Nat.xor (kz Z) xp)
def mz (Z:ℕ):ℕ:=Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z:ℕ):ℕ:=Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xn : AA&&&TG=AA:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xt : TG< 2 ^ NN:=by decide +kernel
lemma au (Z i:ℕ)(h:(lz Z).testBit i=true):Lg NN (mz Z) (tz Z) i∧AA.testBit i=true:=by
 have hA:AA.testBit i=true:=by simp only[lz,nl,A5,A8] at h;exact h.1
 have hT:TG.testBit i=true:=by have:=congrArg (λ x=>x.testBit i) xn;simp[hA] at this;exact this
 have m1:(mz Z).testBit i=true:=by simp[mz,no,h]
 have m2:(mz Z).testBit (NN+i)=true:=by simp only[mz,no,C8,Nat.shiftLeft_eq,E4];right;change(lz Z <<< NN).testBit (NN+i)=true;rw[Nat.testBit_shiftLeft];simp[h]
 refine⟨⟨m1,m2,?_,?_⟩,hA⟩
 · simp only[tz,nl,A5,hT,m1];rfl
 · simp only[tz,nl,A5];rw[K1 (lt_of_lt_of_le xt (Nat.pow_le_pow_right (by omega) (by omega)))];rfl
def br (w o:ℕ)(s:ℕ × ℕ):Bool := Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) 0||Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sh : uu.all (λ w=>iv.all (br w 0)&&ix.all (br w NN))=true:=by decide +kernel
lemma dd {w o:ℕ}{s:ℕ × ℕ}(h:br w o s=true){i j:ℕ}(e:s.1< i)(f:i< s.2)(k:s.1< j)(n:j< s.2) : w.testBit (o+i)=w.testBit (o+j):=by
 have d:∀ i,s.1< i->i< s.2->w.testBit (o+i)=((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1):=by intro i e f;rw[H9,C7,show o+s.1+1+(i - s.1 - 1)=o+i by omega];simp[show i - s.1 - 1< s.2 - s.1 - 1 by omega]
 rw[d i e f,d j k n];simp only[br,E4,H4] at h
 rcases h with h|h<;>rw[h]
 · simp
 · rw[Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one];simp[show i - s.1 - 1< s.2 - s.1 - 1 by omega,show j - s.1 - 1< s.2 - s.1 - 1 by omega]
lemma el {w:ℕ}(d:w∈uu)(Z:ℕ):bx (lz Z) (w&&&mz Z):=by
 have h:=E5.1 sh w d;simp only[A8,E5] at h;refine⟨λ i j hij h1 h2=>?_,λ i j hij h1 h2=>?_⟩<;>obtain⟨s,hs,a1,a2,a3,a4⟩:=hij
 · have:=dd (h.1 s hs) a1 a2 a3 a4;simp only[Nat.zero_add] at this;rw[A5,A5,this,(au Z i h1).1.1,(au Z j h2).1.1]
 · have:=dd (h.2 s hs) a1 a2 a3 a4;rw[A5,A5,this,(au Z i h1).1.2.1,(au Z j h2).1.2.1]
noncomputable section
def pL (L:List ℕ):ℕ:=@List.rec _ (λ_=>ℕ) 0 (λ d _ ih=>Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma lw (d:ℕ)(L:Y ℕ):pL (d :: L)=2 ^ 5*pL L+d:=by change(pL L <<< 5)+d=_;rw[Nat.shiftLeft_eq];ring
lemma sg (L:Y ℕ):pL L=pk L.length (λ j=>L.getD j 0):=by
 induction L with
 | nil=>simp[pL,pk]
 | cons d L ih =>rw[lw,ih,pk,pk,G4,Finset.sum_range_succ',Finset.mul_sum];simp only[Nat.mul_zero,pow_zero,mul_one,List.getD_cons_zero,List.getD_cons_succ];congr 1;refine Finset.sum_congr rfl λ j _=>?_;rw[show 5*(j+1)=5*j+5 by ring,pow_add];ring
lemma sf {L:Y ℕ}(h:∀ d∈L,d≤ 1):∀ i,(pL L).testBit i=true ↔ (i % 5=0∧i / 5< L.length∧L.getD (i / 5) 0=1):=by
 induction L with
 | nil=>intro i;simp[pL]
 | cons d L ih =>
  intro i;have hd:=h d (by simp);have ih:=ih λ x hx=>h x (by simp[hx]);rw[lw,H2 _ (by omega)]
  split_ifs with hi
  · have:i / 5=0:=by omega
    rw[this]
    rcases G6 i with rfl|hp
    · interval_cases d<;>simp
    · constructor
      · intro hb;have:d.testBit i=false:=K1 (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)));rw[this] at hb;simp at hb
      · intro hb;omega
  · rw[ih,show i / 5=(i - 5) / 5+1 by omega];simp only[G4,List.getD_cons_succ];constructor
    · rintro ⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
    · rintro ⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
lemma lx {L:Y ℕ}(h:∀ d∈L,d≤ 1):cl L.length (pL L):=λ i hi=>by
 have:=(sf h i).1 hi;exact⟨this.1,this.2.1⟩
def al (b:Bool):ℕ:=bif b then 1 else 0
def tg (l:ℕ)(P:List ℕ)(s:ℕ):W:=rt l s (pL (P.map λ n=>al (Nat.beq (Nat.land s n) 0))) (pL (P.map λ n=>al (Nat.beq (Nat.land s n) n))) (Nat.lor (pL (P.map λ n=>al (Nat.beq (Nat.land s n) 0))) (pL (P.map λ n=>al (Nat.beq (Nat.land s n) n)))) 3
lemma ig (l:ℕ)(P:Y ℕ)(s:ℕ):SpOk l (tg l P s):=qc l _ _ _ _ _
lemma ru (l:ℕ)(P:Y ℕ)(s:ℕ):WOk P (tg l P s):=by
 have e:∀ f:ℕ->J,∀ d∈P.map (λ n=>al (f n)),d≤ 1:=by intro f d hd;simp only[D2] at hd;obtain⟨n,_,rfl⟩:=hd;cases f n<;>simp[al]
 have bt:∀ f:ℕ->J,∀ j< P.length,(pL (P.map λ n=>al (f n))).testBit (5*j)=true->f (P.getD j 0)=true:=by
  intro f j hj h;have h:=((sf (e f) _).1 h).2.2;rw[show 5*j / 5=j by omega,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj] at h;rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];simp at h⊢
  cases hf:f P[j]<;>simp[al,hf] at h⊢
 refine⟨?_,?_,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
 · have:=lx (e λ n=>Nat.beq (Nat.land s n) 0);rwa[F6] at this
 · have:=lx (e λ n=>Nat.beq (Nat.land s n) n);rwa[F6] at this
 · exact A9 (bt (λ n=>Nat.beq (Nat.land s n) 0) j hj h)
 · exact A9 (bt (λ n=>Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def ay (o:W)(v:List W):List W:=@List.rec _ (λ_=>List W) [o] (λ w t ih=>@Bool.rec (λ_=>List W) (w :: ih) (@Bool.rec (λ_=>List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def es (l:ℕ)(P:List ℕ)(m:ℕ)(L:List ℕ):List W:=@List.rec _ (λ_=>List W) [] (λ w _ ih=>@Bool.rec (λ_=>List W) (@Bool.rec (λ_=>List W) (ay (tg l P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def yv (v:List W):(List W->Bool)->Bool:=@List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w _ ih h=>st w.s λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>ih λ r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN⟩ :: r)) v
def z8 (d:Bool)(l:ℕ)(v:List W):ℕ->(List W->Bool)->Bool:=@List.rec _ (λ_=>ℕ->(List W->Bool)->Bool) (λ c h=>@Bool.rec (λ_=>Bool) false (h []) (Nat.beq c l)) (λ w t ih c h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true (st (Nat.lor c (sp d l w.s)) λ c=>ih c λ r=>h (w :: r))) v
def fw (v:List W):ℕ:=@List.rec _ (λ_=>ℕ) 0 (λ w _ ih=>Nat.add w.c ih) v
def MM : ℕ:=29
def hb (H x:ℕ):Bool:=Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def w6 (H:ℕ)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a r ih=>@Bool.rec (λ_=>Bool) ih true (p9 (λ x=>@Bool.rec (λ_=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def qk (l m g K H ph k t z:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) (ga t l (Nat.sub (Nat.succ k) t) v (λ y => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (mv (a5 l m g K) l m g k t z v y) (Nat.beq ph 1)) true (s8 (b7 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) (j6 v) z v (λ h xs=>w6 H h (fs xs))))) true (Nat.ble (j6 v) 1)
def px (p:ℕ)(v:List W):Bool:=@Bool.rec (λ_=>Bool) (@List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def kw (l m g B K t p H ph:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (b8 (λ z r=>qk l m g K H ph K t z r) g (λ h=>h v) (Nat.sub B (fw v))) (Nat.ble (j6 v) (Nat.sub (Nat.succ K) t))) (px p v)
end
lemma jm (v:Y W):∀ h,yv v h=h v:=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>intro h;change st w.s (λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>yv v λ r=>h (⟨s,a,b,c,w.r,w.p,w.q,w.sp0,w.spN⟩ :: r))=_;simp only[z5];rw[ih]
lemma w9 {d:J}{l:ℕ}{v:Y W}:∀ {c:ℕ} {h:Y W->J},(∀ i,c.testBit i=true->l.testBit i=true)->z8 d l v c h=false -> ∀ r,r.Sublist v->(∀ i,l.testBit i=true->c.testBit i=true∨(cov d l r).testBit i=true)->h r=false:=by
 induction v with
 | nil =>
  intro c h hcl hh r hr hcov;have n:=List.sublist_nil.1 hr;subst n
  have j:Nat.beq c l=true:=by
   rw[H4];apply A7;intro i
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
  change(@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (z8 d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
   (st (Nat.lor c (sp d l w.s)) λ c=>z8 d l v c λ r=>h (w :: r)):J)=false at hh
  rw[bR,bR,z5] at hh
  cases h1:z8 d l v (Nat.lor c (sp d l w.s)) (λ r=>h (w :: r)) with
  | true=>rw[h1] at hh;simp at hh
  | false =>
   rw[h1,B2] at hh
   have f:∀ i,(cov d l v).testBit i=true->l.testBit i=true:=by intro i hi;obtain⟨w',_,hw'⟩:=(i8 _ _ _ _).1 hi;rw[b5,A8] at hw';exact hw'.1
   cases hr with
   | cons _ hr =>
    have:Nat.beq (Nat.lor c (cov d l v)) l=true:=by
     rw[H4];apply A7;intro i;rw[no,C8]
     cases e:l.testBit i with
     | false =>
      by_contra hc;rw[E0,E4] at hc
      rcases hc with h|h
      · rw[hcl i h] at e;simp at e
      · rw[f i h] at e;simp at e
     | true =>
      rcases hcov i e with h|h
      · rw[h];rfl
      · obtain⟨w',hw',h2⟩:=(i8 _ _ _ _).1 h;rw[(i8 d l i v).2 ⟨w',hr.subset hw',h2⟩];simp
    rw[this,B3] at hh;exact ih hcl hh r hr hcov
   | cons_cons _ hr =>
    rename_i r'
    refine ih (c:=Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
    · intro i hi;rw[no,C8,E4] at hi
      rcases hi with h|h
      · exact hcl i h
      · rw[b5,A8] at h;exact h.1
    · intro i hi;rw[no,C8,E4]
      rcases hcov i hi with h|h
      · exact A3 (A3 h)
      · change(Nat.lor (sp d l w.s) (cov d l r')).testBit i=true at h;rw[no,C8,E4] at h
        rcases h with h|h
        · exact A3 (A2 h)
        · exact A2 h
lemma mh (o w:W)(t:Y W):ay o (w :: t)=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: ay o t:=by
 change @Bool.rec (λ_=>Y W) (w :: ay o t) (@Bool.rec (λ_=>Y W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)=_
 cases Nat.ble w.s o.s<;>cases Nat.beq o.s w.s<;>rfl
def zh (v:List W):Prop:=v.Pairwise (λ a b=>b.s< a.s)
lemma mi {o:W}{v:Y W}(f:zh v):zh (ay o v)∧(∀ w∈ay o v,w=o∨w∈v) ∧ (∃ w∈ay o v,w.s=o.s)∧∀ w∈v,w∈ay o v:=by
 induction v with
 | nil=>exact⟨List.pairwise_singleton _ _,by simp[ay],⟨o,by simp[ay],rfl⟩,by simp⟩
 | cons x t ih =>
  have hp:=C1.1 f;obtain⟨i1,i2,i3,i4⟩:=ih hp.2;rw[mh]
  cases h1:Nat.ble x.s o.s with
  | true =>
   have j:=H1 h1
   cases h2:Nat.beq o.s x.s with
   | true=>exact⟨f,λ w hw=>A2 hw,⟨x,by simp,(A9 h2).symm⟩,λ w hw=>hw⟩
   | false =>
    have k:o.s≠x.s:=λ e=>by rw[e,E3] at h2;simp at h2
    refine⟨C1.2 ⟨λ w hw=>?_,f⟩,λ w hw=>by simpa using hw,⟨o,by simp,rfl⟩,λ w hw=>by simp at hw⊢;grind⟩
    simp only[A6] at hw
    rcases hw with rfl|hw
    · omega
    · have:=hp.1 w hw;omega
  | false =>
   have d:o.s< x.s:=by by_contra hc;rw[B8 (by omega)] at h1;simp at h1
   refine⟨C1.2 ⟨λ w hw=>?_,i1⟩,λ w hw=>?_,?_,λ w hw=>?_⟩
   · rcases i2 w hw with rfl|h
     · exact d
     · exact hp.1 w h
   · simp only[B2,A6] at hw⊢
     rcases hw with rfl|hw
     · simp
     · rcases i2 w hw with h|h<;>simp[h]
   · obtain⟨w,hw,e⟩:=i3;exact⟨w,by simp[hw],e⟩
   · simp only[B2,A6] at hw⊢
     rcases hw with rfl|hw
     · simp
     · exact A2 (i4 w hw)
lemma gc (l:ℕ)(P:Y ℕ)(m:ℕ)(L:Y ℕ):zh (es l P m L)∧(∀ w∈es l P m L,∃ x∈L,w=tg l P (x&&&m)) ∧ ∀ x∈L,x&&&m≠0->x&&&m≠m->∃ w∈es l P m L,w.s=x&&&m:=by
 induction L with
 | nil=>exact⟨List.Pairwise.nil,by simp[es],by simp⟩
 | cons y L ih =>
  obtain⟨i1,i2,i3⟩:=ih
  have e:es l P m (y :: L)=bif Nat.beq (Nat.land y m) 0 then es l P m L else bif Nat.beq (Nat.land y m) m then es l P m L else ay (tg l P (Nat.land y m)) (es l P m L):=by
   change @Bool.rec (λ_=>Y W) (@Bool.rec (λ_=>Y W) (ay (tg l P (Nat.land y m)) (es l P m L)) (es l P m L) (Nat.beq (Nat.land y m) m)) (es l P m L) (Nat.beq (Nat.land y m) 0)=_
   cases Nat.beq (Nat.land y m) 0<;>cases Nat.beq (Nat.land y m) m<;>rfl
  have d:∀ w∈es l P m L,∃ x∈y :: L,w=tg l P (x&&&m):=λ w hw=>by
   obtain⟨x,hx,e⟩:=i2 w hw;exact⟨x,by simp[hx],e⟩
  rw[e]
  cases h1:Nat.beq (Nat.land y m) 0 with
  | true =>
   refine⟨i1,d,λ x hx h2 h3=>?_⟩;simp only[A6] at hx
   rcases hx with rfl|hx
   · exact absurd (A9 h1) h2
   · exact i3 x hx h2 h3
  | false =>
   cases f:Nat.beq (Nat.land y m) m with
   | true =>
    refine⟨i1,d,λ x hx h2 h3=>?_⟩;simp only[A6] at hx
    rcases hx with rfl|hx
    · exact absurd (A9 f) h3
    · exact i3 x hx h2 h3
   | false =>
    obtain⟨j1,j2,j3,j4⟩:=mi (o:=tg l P (Nat.land y m)) i1;refine⟨j1,λ w hw=>?_,λ x hx h2 h3=>?_⟩
    · rcases j2 w hw with rfl|h
      · exact⟨y,by simp,rfl⟩
      · exact d w h
    · simp only[A6] at hx
      rcases hx with rfl|hx
      · exact j3
      · obtain⟨w,hw,e⟩:=i3 x hx h2 h3;exact⟨w,j4 w hw,e⟩
lemma fg {H:ℕ}{h:X->X->J}{e:Y X}(d:w6 H h e=false) : e.Pairwise (λ a b=>hb H (a.s+b.s)=true->h a b=false):=by
 induction e with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (w6 H h r) true
   (p9 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r):J)=false at d
  rw[bR] at d;rw[C1];constructor
  · intro b hbm hi
    have h1:p9 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r=false:=by
     revert d
     cases p9 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r<;>simp
    have h2:=k5 h1 b hbm;beta_reduce at h2;rw[bR] at h2;have h3:hb H (Nat.add a.s b.s)=true:=hi;rwa[h3,B3] at h2
  · apply ih;revert d;cases w6 H h r<;>simp
def mFull (M:List (ℕ × ℕ)):Bool:=(List.range MM).all (λ r=>M.any (λ p=>hb p.1 r))&&M.any (λ p=>Nat.beq p.2 1)
lemma wj (H x:ℕ):hb H x=hb H (x % MM):=by unfold hb;change Nat.beq ((H >>> (x % MM))&&&1) 1=Nat.beq ((H >>> (x % MM % MM))&&&1) 1;rw[Nat.mod_mod]
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma df (hR:RR R)(h4:∀ d a b,(R a=0∨R b=0)->Al R d a b){K k t z:ℕ}{v:Y W}{S:I ℕ}{M:Y (ℕ × ℕ)}(hM:mFull M=true)(h:∀ p∈M,qk l m g K p.1 p.2 k t z v=false)(hs:StOk P T l k t z v S)(h1:∀ w∈v,w.r=R w.s)(h3:k4 v=0){k':ℕ}(hk:k'≤ k)(hl:Live Z0 m T k' t S)(h6:a0 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))):False:=by
 simp only[mFull,A8,E5,List.mem_range,J9] at hM;obtain⟨q2,p0,h7,q5⟩:=hM
 have un:∀ p∈M,2≤ v.length∧ga t l (k+1 - t) v (λ y =>
   @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (mv (a5 l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
   (s8 (b7 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (λ h xs=>w6 p.1 h (fs xs))))=false:=by
  intro p hp;have h:=h p hp
  change(@Bool.rec (λ_=>J) (ga t l (k+1 - t) v (λ y =>
   @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (mv (a5 l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
   (s8 (b7 l m g K K (k - 1) t) (pos t) l m g (k - t - y) (j6 v) z v (λ h xs=>w6 p.1 h (fs xs))))) true (Nat.ble (j6 v) 1):J)=false at h
  simp only[m6] at h;rw[bR,t5] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw[h0] at h;simp at h
  | false =>rw[h0,cond_false] at h;refine⟨?_,h⟩;by_contra hc;rw[B8 (by omega)] at h0;simp at h0
 have n:Min Z0 m T k' t S:=⟨hl,h6.mono (r6 G0)⟩;obtain⟨y,q1,h9⟩:=l9 X hs n hk;have q0:=λ p hp=>(q1 _).symm.trans (un p hp).2;have h5:LiveGt R (k4 v) m T k' t S:=by rw[h3];exact hl.toGt0 n.2
 refine ed X hR h4 (K:=K) (f:=b7 l m g K K) (ib X hR h4 (K:=K) K) hs h1 (un p0 h7).1 hk h5 h6 h9 ?_ ?_
 · have:=(or_false' X (q0 p0 h7)).2;rw[bR,q5,cond_true] at this;exact this
 · intro k0 d a b S1 hk' ha hb' _ hbi hl1;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;have h2:=hs.rep.card;obtain⟨p,q6,h8⟩:=q2 ((a+b) % MM) (Nat.mod_lt _ (by decide));rw[<-wj] at h8
   exact bm X hs n (by omega) rfl rfl (NK.sizeB h2 n hk hbi hl1 h9) hbi hl1 (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs;have q3:wa.r≠0:=by rw[h1 wa hwa,hax];exact ha
    have q4:wc.r≠0:=by rw[h1 wc hwc,hcy];exact hb'
    have q7:=fg hp
    have:Std.Symm (λ u w:V_meta_127460__k14.X=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)) :=
     ⟨λ u w h e=>(h (by rw[Nat.add_comm];exact e)).symm⟩
    exact(q7.imp (S:=λ u w=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)) λ h e=>A3 (h e)).forall
     (ev (B9 hwa) q3) (ev (B9 hwc) q4)
     (λ e=>hbi.1 (by rw[<-hax,<-hcy];exact congrArg V_meta_127460__k14.X.s e)) (by change hb p.1 (wa.s+wc.s)=true;rw[hax,hcy];exact h8)) (or_false' X (q0 p q6)).1
end sound
def WZ (E:List (ℕ × ℕ))(Z:ℕ):Set ℕ:={x|∃ w∈p8 E,x=w&&&mz Z}
def Imp (E:List (ℕ × ℕ))(Z L:ℕ):Prop:=∀ q< L,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def ImpB (E:List (ℕ × ℕ))(u Z L:ℕ):Prop:=∀ q< L,¬ SolB (mz Z) (tz Z) q u (C (mz Z) (WZ E Z))
lemma Imp.toB {E:Y (ℕ × ℕ)}{Z L u:ℕ}(h:Imp E Z L):ImpB E u Z L:=λ q hq hs=>h q hq (SolB.sol hs)
lemma ImpB.mono {E:Y (ℕ × ℕ)}{Z L u t:ℕ}(h:ImpB E u Z L)(d:t≤ u):ImpB E t Z L :=
 λ q hq hs=>h q hq (hs.mono le_rfl d J2)
def PZ (Q:List (ℕ × ℕ)):List ℕ:=Q.map (λ e=>mz e.1)
def pOk (Z:ℕ)(Q:List (ℕ × ℕ)):Bool:=!Nat.beq (tz Z) 0&&!Nat.beq (tz Z) (mz Z)&&Q.all (λ e=>Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) && !Nat.beq (tz e.1) 0&&!Nat.beq (tz e.1) (mz e.1))
def ti (E:List (ℕ × ℕ))(Z:ℕ):ℕ:=(E.map λ e=>Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool := (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => yv (es l P m (p8 E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => z8 (pos t) l v 0 (λ r=>kw l m g B K t p H ph r))) (ti E Z)) (pL (Q.map λ e=>16+(K - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma t6 {Z Z':ℕ}(h:mz Z'&&&mz Z=mz Z'):tz Z&&&mz Z'=tz Z':=by simp only[tz,nl,E9];rw[F2 (mz Z),h]
lemma vk {E:Y (ℕ × ℕ)}{Z Z':ℕ}(h:mz Z'&&&mz Z=mz Z'){S:I ℕ}(d:(S:Set ℕ)⊆WZ E Z):Im (mz Z') S⊆WZ E Z':=by rintro x ⟨y,hy,rfl⟩;obtain⟨w,hw,rfl⟩:=d hy;exact⟨w,hw,by simp only[E9];rw[F2 (mz Z),h]⟩
lemma me {P:Y ℕ}{v:Y W}(d:∀ w∈v,WOk P w):fw v=pk P.length (cnt v):=by
 induction v with
 | nil=>simp[fw,pk,cnt]
 | cons w v ih =>change w.c+fw v=_;rw[ih λ x hx=>d x (by simp[hx]),an (d w (by simp)),ku];exact g9 λ j _=>by rw[g7]
lemma yd (Q:Y (ℕ × ℕ))(K:ℕ):pL (Q.map λ e=>16+(K - e.2))=pk (PZ Q).length (λ j=>16+(K - (Q.getD j (0,K)).2)):=by rw[sg,PZ,F6,F6];refine g9 λ j hj=>?_;simp only[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
open Classical in
noncomputable def RZ (E:List (ℕ × ℕ))(Z:ℕ):ℕ->ℕ:=λ s=>if s∈WZ E Z then 3 else 0
lemma qq (E:Y (ℕ × ℕ))(Z:ℕ):{x|RZ E Z x≠0}=WZ E Z:=by ext x;simp only[RZ,Set.mem_setOf_eq];split_ifs with h<;>simp[h]
lemma xq (E:Y (ℕ × ℕ))(Z:ℕ):RR (RZ E Z):=by
 intro d a b ha hb h
 have h3:∀ x,RZ E Z x≠0->RZ E Z x=3:=by
  intro x hx;unfold RZ at hx⊢;split_ifs at hx⊢ with h
  · rfl
  · simp at hx
 unfold Al at h;rw[h3 a ha,h3 b hb] at h
 cases d<;>simp at h
lemma vl (E:Y (ℕ × ℕ))(Z:ℕ):∀ d a b,(RZ E Z a=0∨RZ E Z b=0)->Al (RZ E Z) d a b:=by
 intro d a b h;unfold Al
 rcases h with h|h<;>rw[h]<;>simp
lemma lp {p:ℕ}{v:Y W}(h:p=0∨∃ w∈v,w.s=p):px p v=true:=by
 unfold px;rw[bR]
 rcases h with rfl|⟨w,hw,rfl⟩
 · rfl
 · have:(@List.rec _ (λ_=>J) false (λ w' _ ih=>@Bool.rec (λ_=>J) ih true (Nat.beq w'.s w.s)) v:J)=true:=by
    induction v with
    | nil=>simp at hw
    | cons x v ih =>
     change(@Bool.rec (λ_=>J) (@List.rec _ (λ_=>J) false (λ w' _ ih=>@Bool.rec (λ_=>J) ih true (Nat.beq w'.s w.s)) v:J) true (Nat.beq x.s w.s):J)=true;rw[bR];simp only[A6] at hw
     rcases hw with rfl|hw
     · rw[E3];rfl
     · rw[ih hw];cases Nat.beq x.s w.s<;>rfl
   rw[this];cases Nat.beq w.s 0<;>rfl
lemma it {E:Y (ℕ × ℕ)}(f:∀ e∈E,e∈xk){w:ℕ}(d:w∈p8 E):w∈uu:=by
 simp only[uu,p8,C3,D2] at d⊢
 rcases d with h|⟨e,he,rfl⟩
 · exact A3 h
 · exact A2 ⟨e,f e he,rfl⟩
theorem imp_of_live {E Q:Y (ℕ × ℕ)}{Z L k t:ℕ}{S:I ℕ}(hE:E=[]∨∃ e∈xk,E=[e]∧Imp [] Z L)(hp:pOk Z Q=true)(hL:L≤ 15)(hI:∀ e∈Q,ImpB E t e.1 e.2)(hk:k< L)(hS:(S:Set ℕ)⊆C (mz Z) (WZ E Z))(hl:Live Z0 (mz Z) (tz Z) k t S)(b0:a0 (mz Z) (tz Z) k t (C (mz Z) (WZ E Z)))(hb:(∃ e∈Q,L≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk E Q Z (L - 1) t p.1 p.2=false):False:=by
 simp only[pOk,A8,D5,E5] at hp;obtain⟨⟨c4,g1⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,E3] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,E9,H6]
 have b3:∀ e∈E,e∈xk:=by
  rcases hE with rfl|⟨e,he,rfl,_⟩
  · simp
  · intro e' he';simp only[B1] at he';rw[he'];exact he
 classical
 have b2:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ E Z):=by
  rintro x (hx|hx)
  · exact hS hx
  · exact A2 hx
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,b0.mono b2⟩
 have c1:∀ x∈S,x&&&mz Z=x:=by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩|h
  · rw[E9,H6]
  · simp at h;rcases h with rfl|rfl<;>simp
 obtain⟨h0,h1⟩:=hm.proper hT (nb c4) (nb g1) c1
 have h8:(S:Set ℕ)⊆WZ E Z:=by
  intro x hx
  rcases hS hx with h|h
  · exact h
  · simp at h;rcases h with rfl|rfl
    · exact absurd hx h0
    · exact absurd hx h1
 have h4:∀ e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:=by intro e he;obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨A9 a,nb b,nb c⟩
 have a4:∀ e∈Q,∀ q< e.2,¬ SolB (mz e.1) (tz Z&&&mz e.1) q t (C (mz e.1) (Im (mz e.1) S)):=by intro e he q hq hs;have h3:=(h4 e he).1;rw[t6 h3] at hs;exact hI e he q hq (hs.mono le_rfl le_rfl (r6 (vk h3 h8)))
 have u2:=hm.size.2
 rcases hb with ⟨e,he,q8⟩|hb
 · have h3:=h4 e he;obtain⟨q',u0,hs'⟩:=hm.const h3.1 (by rw[t6 h3.1];exact h3.2.1) (by rw[t6 h3.1];exact h3.2.2);exact a4 e he q' (by omega) hs'
 have g2:ti E Z=0∨ti E Z∈S:=by
  rcases hE with rfl|⟨e,he,rfl,hraw⟩
  · exact A3 rfl
  · by_contra hc;push Not at hc;refine hraw k (by omega) (hl.sol.mono le_rfl ?_);intro x hx;obtain⟨w,hw,rfl⟩:=h8 hx;simp only[p8,C3,B7,List.map_nil,B1] at hw
    rcases hw with hw|rfl
    · exact A3 ⟨w,by simp[p8,hw],rfl⟩
    · have hx:xw e&&&mz Z∈S:=by simpa using hx
      exact absurd (show ti [e] Z∈S from hx) hc.2
 obtain⟨M,c0,q3⟩:=hb;obtain⟨a1,a2,a3⟩:=gc (lz Z) (PZ Q) (mz Z) (p8 E);set v:=(es (lz Z) (PZ Q) (mz Z) (p8 E)).filter (λ w=>decide (w.s∈S)) with hv;have d:v.Sublist (es (lz Z) (PZ Q) (mz Z) (p8 E)):=E6
 have c3:(v.map W.s).Nodup:=by rw[List.Nodup,D4];exact(a1.sublist d).imp λ h=>Nat.ne_of_gt h
 have n:aj v S:=by
  refine⟨c3,J3 λ x=>?_⟩;rw[F4,D2];constructor
  · rintro ⟨w,hw,rfl⟩;rw[hv,C6] at hw;simpa using hw.2
  · intro hx;obtain⟨w,hw,rfl⟩:=h8 hx;obtain⟨w',hw',e⟩:=a3 w hw (λ e=>h0 (e ▸ hx)) (λ e=>h1 (e ▸ hx));exact⟨w',by rw[hv,C6];exact⟨hw',by simpa[e] using hx⟩,e⟩
 have h7:∀ w∈v,WOk (PZ Q) w:=by intro w hw;obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact ru _ _ _
 have q5:∀ w∈v,w.r=RZ E Z w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);have:x&&&mz Z∈WZ E Z:=⟨x,hx,rfl⟩;change 3=RZ E Z (x&&&mz Z);rw[RZ,if_pos this]
 have h9:∀ w∈v,bx (lz Z) w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);exact el (it b3 hx) Z
 have h6:(PZ Q).length=Q.length:=by simp[PZ]
 have h5:∀ j< (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1∧Q.getD j (0,L - 1)∈Q:=by intro j hj;rw[h6] at hj;simp[PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ_=>16)) (tz Z):=by
  refine⟨λ i hi=>au Z i hi,λ j hj=>?_,?_⟩
  · obtain⟨e1,e2⟩:=h5 j hj;have h3:=h4 _ e2;rw[e1,t6 h3.1];exact h3
  · rw[sg,F6,h6];refine g9 λ j hj=>?_;rw[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have q4:Cl (PZ Q) (tz Z) (L - 1) (λ j=>L - 1 - (Q.getD j (0,L - 1)).2) t S:=by intro j hj q hq;obtain⟨e1,e2⟩:=h5 j hj;have u0:q+(L - 1 - (Q.getD j (0,L - 1)).2)< L - 1:=hq;rw[e1];exact a4 _ e2 q (by omega)
 have q8:=u9 X n h7 q4 hm (by omega)
 have b1:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - e.2)) - fw v) v S:=by
  have q1:∀ w∈v,SpOk (lz Z) w:=λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact ig _ _ _
  refine⟨n,h7,h9,q1,_,λ j _=>by omega,q4,?_⟩
  rw[me h7,yd,p7];intro j hj;have:=q8 j hj;omega
 have q6:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:=by intro i hli;right;rw[i8];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=au Z i hli;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=n.mem.1 hw;exact⟨w',hw',by rw[b5,hli,t5,hs];rfl⟩
 have u1:=hm.size.1;have c2:=n.card
 have q2:Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=B8 (by
  change v.length≤ L - 1+1 - t;omega)
 have q7:px (ti E Z) v=true:=lp (g2.imp id λ h=>n.mem.1 h)
 have all:∀ p∈M,qk (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map λ e=>16+(L - 1 - e.2)) - fw v) v=false:=by intro p hpM;have h2:=q3 p hpM;simp only[chk,jm,z5] at h2;have h3:=w9 (by simp) h2 v d q6;simp only[kw,bR,m6,q7,q2,B3] at h3;exact e7 X (f:=λ z r=>qk (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (λ h=>rfl) b1 hm (by omega) h3
 have q0:k4 v=0:=dy λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);simp[tg,rt]
 refine df X (xq E Z) (vl E Z) c0 all b1 q5 q0 (by omega) hl ?_;intro q u hu hq hqt hs;rw[qq] at hs;refine b0 q u hu hq hqt (hs.widen ?_);rintro x ((hx|hx)|hx)
 · exact A3 hx
 · exact A3 (h8 hx)
 · exact A2 hx
theorem imp_of {E Q:Y (ℕ × ℕ)}{Z L:ℕ}(hE:E=[]∨∃ e∈xk,E=[e]∧Imp [] Z L)(hp:pOk Z Q=true)(hL:L≤ 15)(hI:∀ e∈Q,Imp E e.1 e.2)(hb:(∃ e∈Q,L≤ e.2)∨∀ t< L,∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk E Q Z (L - 1) t p.1 p.2=false):Imp E Z L:=by
 intro q hq hsol;simp only[pOk,A8,D5,E5] at hp;obtain⟨⟨g1,g2⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,E3] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,E9,H6]
 have c0:∀ e∈E,e∈xk:=by
  rcases hE with rfl|⟨e,he,rfl,_⟩
  · simp
  · intro e' he';simp only[B1] at he';rw[he'];exact he
 classical
 have n:∃ q,Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)):=⟨q,hsol⟩;have u2:Nat.find n< L:=lt_of_le_of_lt (Nat.find_min' n hsol) hq;obtain⟨k,hk,t,S,hS,hl⟩:=(Nat.find_spec n).live
 have b3:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ E Z):=by
  rintro x (hx|hx)
  · exact hS hx
  · exact A2 hx
 have u1:k=Nat.find n:=le_antisymm hk (Nat.find_min' n (hl.sol.mono le_rfl hS));have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,(a0.of_sol λ q' b1=>Nat.find_min n (by omega)).mono b3⟩
 have c2:∀ x∈S,x&&&mz Z=x:=by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩|h
  · rw[E9,H6]
  · simp at h;rcases h with rfl|rfl<;>simp
 obtain⟨h0,h1⟩:=hm.proper hT (nb g1) (nb g2) c2
 have h9:(S:Set ℕ)⊆WZ E Z:=by
  intro x hx
  rcases hS hx with h|h
  · exact h
  · simp at h;rcases h with rfl|rfl
    · exact absurd hx h0
    · exact absurd hx h1
 have h5:∀ e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:=by intro e he;obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨A9 a,nb b,nb c⟩
 have b0:∀ e∈Q,∀ q< e.2,¬ SolB (mz e.1) (tz Z&&&mz e.1) q t (C (mz e.1) (Im (mz e.1) S)):=by intro e he q hq hs;have h3:=(h5 e he).1;rw[t6 h3] at hs;exact hI e he q hq (SolB.sol (hs.mono le_rfl le_rfl (r6 (vk h3 h9))))
 have u4:=hm.size.2
 rcases hb with ⟨e,he,a4⟩|hb
 · have h3:=h5 e he;obtain⟨q',b1,hs'⟩:=hm.const h3.1 (by rw[t6 h3.1];exact h3.2.1) (by rw[t6 h3.1];exact h3.2.2);exact b0 e he q' (by omega) hs'
 have u0:ti E Z=0∨ti E Z∈S:=by
  rcases hE with rfl|⟨e,he,rfl,hraw⟩
  · exact A3 rfl
  · by_contra hc;push Not at hc;refine hraw k (by omega) (hl.sol.mono le_rfl ?_);intro x hx;obtain⟨w,hw,rfl⟩:=h9 hx;simp only[p8,C3,B7,List.map_nil,B1] at hw
    rcases hw with hw|rfl
    · exact A3 ⟨w,by simp[p8,hw],rfl⟩
    · have hx:xw e&&&mz Z∈S:=by simpa using hx
      exact absurd (show ti [e] Z∈S from hx) hc.2
 obtain⟨M,c1,q4⟩:=hb t (by omega);obtain⟨a1,a2,a3⟩:=gc (lz Z) (PZ Q) (mz Z) (p8 E);set v:=(es (lz Z) (PZ Q) (mz Z) (p8 E)).filter (λ w=>decide (w.s∈S)) with hv;have d:v.Sublist (es (lz Z) (PZ Q) (mz Z) (p8 E)):=E6
 have c4:(v.map W.s).Nodup:=by rw[List.Nodup,D4];exact(a1.sublist d).imp λ h=>Nat.ne_of_gt h
 have h4:aj v S:=by
  refine⟨c4,J3 λ x=>?_⟩;rw[F4,D2];constructor
  · rintro ⟨w,hw,rfl⟩;rw[hv,C6] at hw;simpa using hw.2
  · intro hx;obtain⟨w,hw,rfl⟩:=h9 hx;obtain⟨w',hw',e⟩:=a3 w hw (λ e=>h0 (e ▸ hx)) (λ e=>h1 (e ▸ hx));exact⟨w',by rw[hv,C6];exact⟨hw',by simpa[e] using hx⟩,e⟩
 have h8:∀ w∈v,WOk (PZ Q) w:=by intro w hw;obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact ru _ _ _
 have q6:∀ w∈v,w.r=RZ E Z w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);have:x&&&mz Z∈WZ E Z:=⟨x,hx,rfl⟩;change 3=RZ E Z (x&&&mz Z);rw[RZ,if_pos this]
 have q0:∀ w∈v,bx (lz Z) w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);exact el (it c0 hx) Z
 have h7:(PZ Q).length=Q.length:=by simp[PZ]
 have h6:∀ j< (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1∧Q.getD j (0,L - 1)∈Q:=by intro j hj;rw[h7] at hj;simp[PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ_=>16)) (tz Z):=by
  refine⟨λ i hi=>au Z i hi,λ j hj=>?_,?_⟩
  · obtain⟨e1,e2⟩:=h6 j hj;have h3:=h5 _ e2;rw[e1,t6 h3.1];exact h3
  · rw[sg,F6,h7];refine g9 λ j hj=>?_;rw[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have q5:Cl (PZ Q) (tz Z) (L - 1) (λ j=>L - 1 - (Q.getD j (0,L - 1)).2) t S:=by intro j hj q hq;obtain⟨e1,e2⟩:=h6 j hj;have b1:q+(L - 1 - (Q.getD j (0,L - 1)).2)< L - 1:=hq;rw[e1];exact b0 _ e2 q (by omega)
 have a4:=u9 X h4 h8 q5 hm (by omega)
 have b2:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - e.2)) - fw v) v S:=by
  have q2:∀ w∈v,SpOk (lz Z) w:=λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact ig _ _ _
  refine⟨h4,h8,q0,q2,_,λ j _=>by omega,q5,?_⟩
  rw[me h8,yd,p7];intro j hj;have:=a4 j hj;omega
 have q7:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:=by intro i hli;right;rw[i8];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=au Z i hli;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=h4.mem.1 hw;exact⟨w',hw',by rw[b5,hli,t5,hs];rfl⟩
 have u3:=hm.size.1;have c3:=h4.card
 have q3:Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t)=true:=B8 (by
  change v.length≤ L - 1+1 - t;omega)
 have q8:px (ti E Z) v=true:=lp (u0.imp id λ h=>h4.mem.1 h)
 have all:∀ p∈M,qk (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map λ e=>16+(L - 1 - e.2)) - fw v) v=false:=by intro p hpM;have h2:=q4 p hpM;simp only[chk,jm,z5] at h2;have h3:=w9 (by simp) h2 v d q7;simp only[kw,bR,m6,q8,q3,B3] at h3;exact e7 X (f:=λ z r=>qk (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (λ h=>rfl) b2 hm (by omega) h3
 have q1:k4 v=0:=dy λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);simp[tg,rt]
 refine df X (xq E Z) (vl E Z) c1 all b2 q6 q1 (by omega) hl ?_;intro q u _ hq _ hs;rw[qq] at hs;refine Nat.find_min n (show q< Nat.find n by omega) (hs.sol.mono le_rfl ?_);rintro x ((hx|hx)|hx)
 · exact A3 hx
 · exact A3 (h9 hx)
 · exact A2 hx
def FF : ℕ:=2 ^ MM - 1
lemma ffull : mFull [(FF,1)]=true:=by decide +kernel
noncomputable def okT (E Q:List (ℕ × ℕ))(Z L:ℕ)(ts:List ℕ):Bool:=ts.all (λ t=>!chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q:List (ℕ × ℕ))(e:ℕ × ℕ):Bool:=pOk e.1 Q&&Nat.ble e.2 15&&(Q.any (λ x=>Nat.ble e.2 x.2)||okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q:Y (ℕ × ℕ)}{e:ℕ × ℕ}(d:E=[]∨∃ e'∈xk,E=[e']∧Imp [] e.1 e.2)(h:okE E Q e=true)(f:∀ e'∈Q,Imp E e'.1 e'.2):Imp E e.1 e.2:=by
 simp only[okE,okT,A8,E4,J9,E5,List.mem_range,D5] at h
 refine imp_of d h.1.1 (H1 h.1.2) f (h.2.imp (λ⟨x,hx,hx2⟩=>⟨x,hx,H1 hx2⟩) λ h t ht =>
  ⟨[(FF,1)],ffull,λ p hp=>?_⟩)
 simp only[B1] at hp;subst hp;exact h t ht
def pr (T:List (ℕ × ℕ))(Z:ℕ):List (ℕ × ℕ):=T.filter (λ e=>Nat.beq (Nat.land Z e.1) Z&&!Nat.beq Z e.1)
lemma okAll {T U:Y (ℕ × ℕ)}(h:U.all (λ e=>okE [] (pr T e.1) e)=true)(d:∀ e∈T,Imp [] e.1 e.2):∀ e∈U,Imp [] e.1 e.2:=λ e he=>imp_okE
 (A3 rfl) (E5.1 h e he) (λ e' h'=>d e' (F5 h'))
lemma apI {E A B:Y (ℕ × ℕ)}(d:∀ e∈A,Imp E e.1 e.2)(hb:∀ e∈B,Imp E e.1 e.2):∀ e∈A++B,Imp E e.1 e.2:=λ e he =>
 (C3.1 he).elim (d e) (hb e)
def l5 (x:ℕ):List ℕ->Bool
 | r :: s :: l=>(!x.testBit r||x.testBit s)&&l5 x (s :: l)
 | _=>true
def i9 (x:ℕ):List ℕ->ℕ
 | r :: s :: l=>(bif x.testBit r&&!x.testBit s then 1 else 0)+i9 x (s :: l)
 | _=>0
lemma e9 (x r s:ℕ)(l:Y ℕ) : l5 x (r :: s :: l)=((!x.testBit r||x.testBit s)&&l5 x (s :: l)):=rfl
lemma gm (x r s:ℕ)(l:Y ℕ) : i9 x (r :: s :: l)=(bif x.testBit r&&!x.testBit s then 1 else 0)+i9 x (s :: l):=rfl
lemma l6 (x:ℕ)(b:J):∀ l:Y ℕ,(∀ r∈l,x.testBit r=b)->l5 x l=true
 | []=>λ_=>rfl
 | [_]=>λ_=>rfl
 | r :: s :: l=>λ h=>by
  have hr:=h r (by simp);have hs:=h s (by simp);have ih:=l6 x b (s :: l) (λ q hq=>h q (D3 _ hq));rw[e9,ih,hr,hs]
  cases b<;>rfl
lemma ii (d:J)(a b:ℕ):∀ l:Y ℕ,l5 a l=true->l5 b l=true->l5 (op d a b) l=true
 | []=>λ_ _=>rfl
 | [_]=>λ_ _=>rfl
 | r :: s :: l=>λ ha hb=>by
  rw[e9,A8] at ha hb⊢
  refine⟨?_,ii d a b (s :: l) ha.2 hb.2⟩;have h1:=ha.1;have h2:=hb.1;rw[a9,a9]
  cases d<;>cases ha':a.testBit r<;>cases hb':b.testBit r<;>cases ha'':a.testBit s <;>
   cases hb'':b.testBit s<;>simp_all
lemma p6 (x:ℕ):∀ l1 l2:Y ℕ,l5 x (l1++l2)=true->l5 x l1=true∧l5 x l2=true
 | [],l2=>λ h=>⟨rfl,h⟩
 | [_],[]=>λ_=>⟨rfl,rfl⟩
 | [r],s :: l2=>λ h=>by
  have h':l5 x (r :: s :: l2)=true:=h;rw[e9,A8] at h';exact⟨rfl,h'.2⟩
 | r :: s :: l1,l2=>λ h=>by
  have h':l5 x (r :: s :: (l1++l2))=true:=h;rw[e9,A8] at h';have ih:=p6 x (s :: l1) l2 h'.2;refine⟨?_,ih.2⟩;rw[e9,A8];exact⟨h'.1,ih.1⟩
lemma ce (x:ℕ):∀ l:Y ℕ,l5 x l=true->i9 x l=0
 | []=>λ_=>rfl
 | [_]=>λ_=>rfl
 | r :: s :: l=>λ h=>by
  rw[e9,A8] at h;have ih:=ce x (s :: l) h.2;rw[gm,ih,Nat.add_zero];have h1:=h.1
  cases hr:x.testBit r<;>cases hs:x.testBit s<;>simp_all
lemma y3 (x:ℕ):∀ l1 l2:Y ℕ,i9 x (l1++l2)≤ i9 x l1+i9 x l2+1
 | [],l2=>by
  show i9 x l2≤ 0+i9 x l2+1
  omega
 | [_],[]=>by
  show (0:ℕ)≤ 0+0+1
  omega
 | [r],s :: l2=>by
  show (bif x.testBit r&&!x.testBit s then 1 else 0)+i9 x (s :: l2)≤ 0+i9 x (s :: l2)+1
  cases (x.testBit r&&!x.testBit s)<;>simp<;>omega
 | r :: s :: l1,l2=>by
  have ih:i9 x (s :: (l1++l2))≤ i9 x (s :: l1)+i9 x l2+1:=y3 x (s :: l1) l2
  show (bif x.testBit r&&!x.testBit s then 1 else 0)+i9 x (s :: (l1++l2)) ≤
   ((bif x.testBit r&&!x.testBit s then 1 else 0)+i9 x (s :: l1))+i9 x l2+1
  omega
lemma s7 (a:ℕ):∀ l':Y ℕ,∀ s',a.testBit s'=true->l5 a (s' :: l')=true -> ∀ q∈s' :: l',a.testBit q=true
 | []=>λ s' hs' _ q hq=>by
  rcases A6.1 hq with rfl|hq'
  · exact hs'
  · simp at hq'
 | u :: l''=>λ s' hs' hm' q hq=>by
  rw[e9,A8] at hm';have hu:a.testBit u=true:=by have:=hm'.1;rw[hs'] at this;simpa using this
  rcases A6.1 hq with rfl|hq'
  · exact hs'
  · exact s7 a l'' u hu hm'.2 q hq'
lemma de (a:ℕ):∀ l:Y ℕ,l5 a l=true -> ∃ l1 l2:Y ℕ,l=l1++l2∧(∀ r∈l1,a.testBit r=false)∧(∀ r∈l2,a.testBit r=true)
 | []=>λ_=>⟨[],[],rfl,by simp,by simp⟩
 | [r]=>λ_=>by
  cases h:a.testBit r with
  | false=>exact⟨[r],[],rfl,by simp[h],by simp⟩
  | true=>exact⟨[],[r],rfl,by simp,by simp[h]⟩
 | r :: s :: l=>λ hm=>by
  have hm0:=hm;rw[e9,A8] at hm
  cases h:a.testBit r with
  | true =>exact⟨[],r :: s :: l,rfl,by simp,s7 a (s :: l) r h hm0⟩
  | false =>
   obtain⟨l1,l2,he,h1,h2⟩:=de a (s :: l) hm.2;refine⟨r :: l1,l2,by rw[he];rfl,?_,h2⟩;intro q hq
   rcases A6.1 hq with rfl|hq'
   · exact h
   · exact h1 q hq'
theorem ic {m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S) : ∀ l:Y ℕ,(∀ r∈l,m.testBit r=true)->(∀ x∈S,l5 x l=true)->i9 T l+1≤ 2 ^ t:=by
 induction h with
 | stop =>intro l _ hS;have:=ce T l (hS T (by simp));simp[this]
 | @un k t a U _ ih =>
  intro l hm hS;obtain⟨l1,l2,rfl,h1,h2⟩:=de a l (hS a (by simp));have e:∀ r∈l1,m.testBit r=true:=λ r hr=>hm r (E8 _ hr);have f:∀ r∈l2,m.testBit r=true:=λ r hr=>hm r (G2 _ hr)
  have e1:=ih l1 e (by
   intro x hx
   rcases A4.1 hx with rfl|hx'
   · apply l6 _ true;intro r hr;simp[B6,h1 r hr,e r hr]
   · exact(p6 x l1 l2 (hS x (H8 hx'))).1)
  have e2:=ih l2 f (by
   intro x hx
   rcases A4.1 hx with rfl|hx'
   · apply l6 _ false;intro r hr;simp[B6,h2 r hr,f r hr]
   · exact(p6 x l1 l2 (hS x (H8 hx'))).2)
  have ea:=y3 T l1 l2;rw[Nat.pow_succ];generalize 2 ^ t=P at *
  omega
 | @bi k t d a b U _ _ _ ih =>
  intro l hm hS;apply ih l hm;intro x hx
  rcases A4.1 hx with rfl|hx'
  · exact ii d a b l (hS a (by simp)) (hS b (by simp))
  · exact hS x (H8 (H8 hx'))
theorem xf {Q:Y (ℕ × ℕ)}{u K:ℕ}(z:pOk 0 Q=true)(n:K≤ 15)(j:∀ e∈Q,ImpB [] u e.1 e.2)(f:∀ k t (S:I ℕ),(S:Set ℕ)⊆C (mz 0) (WZ [] 0)->Live Z0 (mz 0) (tz 0) k t S->2≤ t)(hb:∀ t≤ u,2≤ t->(∃ e∈Q,K≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk [] Q 0 (K - 1) t p.1 p.2=false) : ∀ q< K,¬ SolB (mz 0) (tz 0) q u (C (mz 0) (WZ [] 0)):=by
 intro q hq hsol
 classical
 have d:∃ q,SolB (mz 0) (tz 0) q u (C (mz 0) (WZ [] 0)):=⟨q,hsol⟩;have v:Nat.find d≤ q:=Nat.find_min' d hsol;obtain⟨k,hk,t,ht,S,hS,hl⟩:=(Nat.find_spec d).live
 have h:a0 (mz 0) (tz 0) k t (C (mz 0) (WZ [] 0)):=by intro q' u' hu' hq' _ hst;exact Nat.find_min d (show q'< Nat.find d by omega) (hst.solB.mono le_rfl (by omega) J2)
 exact imp_of_live (A3 rfl) z n (λ e he=>(j e he).mono ht) (by omega) hS hl h (hb t ht (f k t S hS hl))
abbrev r7:=ℕ->ℕ->ℕ->List W->Bool
def wk (a b:W):Bool:=Nat.beq a.s b.s&&Nat.beq a.a b.a&&Nat.beq a.b b.b&&Nat.beq a.c b.c&&Nat.beq a.r b.r && Nat.beq a.p b.p&&Nat.beq a.q b.q&&Nat.beq a.sp0 b.sp0&&Nat.beq a.spN b.spN
lemma uh {a b:W}(h:wk a b=true):a=b:=by
 cases a;cases b
 simp only[wk,A8,H4] at h;obtain⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩:=h;subst h1 h2 h3 h4 h5 h6 h7 h8 h9;rfl
def cn : List W->List W->Bool
 | [],[]=>true
 | a :: u,b :: v=>wk a b&&cn u v
 | _,_=>false
lemma ia : ∀ {u v:Y W},cn u v=true->u=v
 | [],[]=>λ_=>rfl
 | a :: u,b :: v=>λ h=>by
  simp only[cn,A8] at h;rw[uh h.1,ia h.2]
 | [],_ :: _=>λ h=>by simp[cn] at h
 | _ :: _,[]=>λ h=>by simp[cn] at h
def xy (F:r7)(L:List (ℕ × ℕ × ℕ × List W)):r7:=λ k t z v => bif L.any (λ s=>Nat.beq s.1 k&&Nat.beq s.2.1 t&&Nat.beq s.2.2.1 z&&cn s.2.2.2 v) then false else F k t z v
lemma f4 {F:r7}{L:Y (ℕ × ℕ × ℕ × Y W)}(h:∀ s∈L,F s.1 s.2.1 s.2.2.1 s.2.2.2=false) : xy F L=F:=by
 funext k t z v;unfold xy
 cases hb:L.any (λ s=>Nat.beq s.1 k&&Nat.beq s.2.1 t&&Nat.beq s.2.2.1 z&&cn s.2.2.2 v) with
 | false=>rfl
 | true =>obtain⟨s,hs,hd⟩:=J9.1 hb;simp only[A8,H4] at hd;obtain⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=hd;have e:=h s hs;rw[h1,h2,h3,ia h4] at e;rw[e];rfl
noncomputable section
def ql (p q:r7)(l m g K H ph k t z:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) (ga t l (Nat.sub (Nat.succ k) t) v (λ y => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (mv p l m g k t z v y) (Nat.beq ph 1)) true (s8 (q (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) (j6 v) z v (λ h xs=>w6 H h (fs xs))))) true (Nat.ble (j6 v) 1)
def iy (p0 q0:r7)(l m g B K t p H ph:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (b8 (λ z r=>ql p0 q0 l m g K H ph K t z r) g (λ h=>h v) (Nat.sub B (fw v))) (Nat.ble (j6 v) (Nat.sub (Nat.succ K) t))) (px p v)
end
noncomputable def cy (p0 q0:r7)(E Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool := (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => yv (es l P m (p8 E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => z8 (pos t) l v 0 (λ r=>iy p0 q0 l m g B K t p H ph r))) (ti E Z)) (pL (Q.map λ e=>16+(K - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma b6 (E Q:Y (ℕ × ℕ))(Z K t H d:ℕ) : cy (a5 (lz Z) (mz Z) (pL (Q.map λ_=>16)) K) (b7 (lz Z) (mz Z) (pL (Q.map λ_=>16)) K K) E Q Z K t H d = chk E Q Z K t H d:=by unfold cy chk;simp only[jm,z5];rfl
noncomputable def wm (l m g:Nat)(p q:r7):r7:=λ k t z v=>@Bool.rec (λ_=>Bool) (ga t l (Nat.sub (Nat.succ k) t) v (λ y => @Bool.rec (λ_=>Bool) (mv p l m g k t z v y) true (dz (k4 v) (q (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) (j6 v) z v kq))) (f5 (pos t) l (k+1 - t) v) (Nat.ble (j6 v) 1)
lemma w5 (l m g K n:ℕ):b7 l m g K (n+1)=wm l m g (a5 l m g K) (b7 l m g K n):=rfl
def zi (w:W):W:=⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN⟩
def dW : W:=⟨0,0,0,0,0,0,0,0,0⟩
def aW (x y:W):W:=fd 0 false x y
def oW (x y:W):W:=fd 0 true x y
def nW (z:ℕ)(x:W):W:=g8 (lz z) (mz z) x
def cut0 : List (ℕ × ℕ):=[]
lemma bounds0 : ∀ e∈cut0,Imp [] e.1 e.2:=by simp[cut0]
def v5 : List (ℕ × ℕ):=[(1029,6),(21,5),(25,5),(259,4),(266,4),(517,4),(532,4),(769,4),(1033,4),(1034,4),(133,5),(148,4),(152,3),(265,3),(273,2),(280,4),(289,4),(290,3),(296,3),(304,2),(336,2),(385,3),(529,2),(545,2),(548,3),(560,2),(592,3),(641,2),(644,3),(656,3),(784,4),(800,3),(896,3),(1036,3),(1057,3),(1058,3),(1060,3),(1064,3),(1090,3),(1153,5),(1156,5),(1160,3),(1282,3),(1288,3),(1344,2),(1408,3),(1600,3),(1664,3),(1792,3),(2051,2),(2053,1),(2066,2),(2072,3),(2114,2)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cf : v5.all (λ e=>okE [] (pr cut0 e.1) e)=true:=by decide +kernel
lemma az : ∀ e∈v5,Imp [] e.1 e.2:=okAll cf bounds0
def cut1:=(v5)++cut0
lemma bounds1 : ∀ e∈cut1,Imp [] e.1 e.2:=apI (az) bounds0
def v6 : List (ℕ × ℕ):=[(1152,8),(257,6),(24,7),(264,6),(528,6),(768,6),(1026,6),(1032,7),(129,6),(132,6),(144,6),(258,5),(288,5),(384,4),(516,5),(640,5),(1025,7),(1028,7),(1056,4),(1088,5),(1280,5),(1536,4),(2064,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cg : v6.all (λ e=>okE [] (pr cut1 e.1) e)=true:=by decide +kernel
lemma bc : ∀ e∈v6,Imp [] e.1 e.2:=okAll cg bounds1
def cut2:=(v6)++cut1
lemma bounds2 : ∀ e∈cut2,Imp [] e.1 e.2:=apI (bc) bounds1
def v7 : List (ℕ × ℕ):=[(1024,11),(1,10),(256,9),(8,9),(512,8),(16,9),(128,9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch : v7.all (λ e=>okE [] (pr cut2 e.1) e)=true:=by decide +kernel
lemma bd : ∀ e∈v7,Imp [] e.1 e.2:=okAll ch bounds2
def cut3:=(v7)++cut2
lemma bounds3 : ∀ e∈cut3,Imp [] e.1 e.2:=apI (bd) bounds2
lemma bounds_all : ∀ e∈cut3,Imp [] e.1 e.2:=bounds3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootOk : pOk 0 (pr cut3 0)=true:=by decide +kernel
def iw (i:ℕ):W:=(es (lz 0) (PZ (pr cut3 0)) (mz 0) (p8 [])).getD i dW
abbrev gq : ℕ:=pL ((pr cut3 0).map λ_=>16)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sc2 : b7 (lz 0) (mz 0) gq 13 12 11 2 0xb56d7b5695a5ab3ace95a52b5ad274a52b5a4e96a5a939ca96ad6939d694a4a54a4eb5a5ab3a4e9494a93a4e739ce7394a7294651 [oW (iw 2) (iw 3),iw 0,iw 1,iw 2,iw 3,iw 4,aW (iw 0) (iw 4),iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sc3 : a5 (lz 0) (mz 0) gq 13 11 2 0xb56d8b5695b62d5ad295a56b5b5294a52b5ad2b6b62d4ad2b8b56b49d694a4e94ad2b5b5ab4a4e96a5294a4e739d27594a7294e51 [iw 0,iw 1,oW (iw 2) (aW (iw 0) (iw 4)),iw 2,iw 3,iw 4,iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sc4 : a5 (lz 0) (mz 0) gq 13 11 2 0xadab8adab6aded4ace74a5294b5a96b5af7ad2b8b62b4a4ed8bdab49d6d6b4e75aceb6ad6939d6d69ce94a4e55ad6958ca749ce50 [iw 0,oW (iw 1) (aW (iw 0) (iw 4)),iw 2,iw 3,iw 4,aW (iw 0) (iw 4),iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sc5 : a5 (lz 0) (mz 0) gq 13 11 2 0xa5a96a5ad7aded3b4a939ce73ad675b52f7a4e98ade939cab7b5a7295ab4a4a559cab7ada72a569594a92a5234ad29494a749ca51 [iw 0,iw 1,iw 2,iw 3,iw 4,aW (iw 0) (iw 4),aW (iw 3) (aW (iw 0) (iw 4)),iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sc6 : b7 (lz 0) (mz 0) gq 13 12 11 2 0xb52d6b56b6adeb4a4a959ceb5ad274ad2d6aceb7adeb3a4e97ad27295294a4a739cab6adab2a52959ce92a4a73a4e5494a738ca51 [iw 0,iw 1,iw 2,iw 3,aW (iw 2) (iw 3),iw 4,aW (iw 0) (iw 4),iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sc7 : b7 (lz 0) (mz 0) gq 13 12 11 2 0xb5296b56b6a5ab3aca74a4e94ad694a52f5a4ed6ada94a4e96b52729d6b4a4e739ca76a56929d6959ce52a4e549d2548ca349ca50 [iw 0,iw 1,iw 2,iw 3,aW (iw 1) (iw 3),iw 4,aW (iw 0) (iw 4),iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sc8 : b7 (lz 0) (mz 0) gq 13 12 11 2 0xa5296a5ed5b5af5b5273a5293bda96b5ad5ad297adab4a4ad7b5ab3a56b6ad274a4e77b52949d6d69d2949d275ad69494a749ce31 [oW (iw 0) (iw 5),iw 0,iw 1,iw 2,iw 3,iw 4,aW (iw 0) (iw 4),iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sc9 : a5 (lz 0) (mz 0) gq 13 11 2 0xa5ab7a5ed5b5af4b5273a5293bda96b5ad5ad297adab4a4ad7b5ab39d6b6ace54a4eb7b52949d6d69ce949d255ad69494a749ce31 [iw 0,iw 1,iw 2,iw 3,oW (iw 5) (aW (iw 0) (iw 4)),iw 4,aW (iw 0) (iw 4),iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zl : a5 (lz 0) (mz 0) gq 13 11 2 0xadad7aded5b5af5b5274ad6b4bdab6b5ad5b56b7adad5aced7b5ab3a56b6ad274a4eb7b52b49d6d6a52949d275ad69494a749ce31 [iw 0,iw 1,iw 2,iw 3,oW (iw 5) (aW (iw 0) (iw 4)),iw 4,iw 5]=false:=by decide +kernel
def vx : List (ℕ × ℕ × ℕ × List W):=[(11,2,0xb56d7b5695a5ab3ace95a52b5ad274a52b5a4e96a5a939ca96ad6939d694a4a54a4eb5a5ab3a4e9494a93a4e739ce7394a7294651,[oW (iw 2) (iw 3),iw 0,iw 1,iw 2,iw 3,iw 4,aW (iw 0) (iw 4),iw 5]),(11,2,0xa5296a5695b62d5ad2959d294b5274a52b5a4e96b62b3a4eb8b56b49d694a4e94ad275b5a94a4e969d294a4e739d27594a7294e51,[oW (iw 0) (iw 2),iw 0,iw 1,iw 2,iw 3,iw 4,aW (iw 0) (iw 4),iw 5]),(11,2,0xad2b7adab6b62b5a52959ce73ad675ad6d6a4e97b62939ca98ad2b4952b5aca93ad296b5a74a52b695294a4a74a4e5594a738ce51,[iw 0,iw 1,iw 2,aW (iw 0) (iw 2),iw 3,iw 4,aW (iw 0) (iw 4),iw 5]),(11,2,0xa56d7ad695b5ad5ad273a56b4b5274a52b5a4e96adad4aceb7ad6b39d294a4e73a4eb5b52b49ce96a52949ce739d27494a7294e31,[iw 0,iw 1,oW (iw 2) (iw 5),iw 2,iw 3,iw 4,aW (iw 0) (iw 4),iw 5]),(11,2,0xb5298b5695adeb4a4e749d294ad694a56d5a52b6b5a93ad296ad274952b4aca939ce75ad6939d2b6a5254a4a549ce558ca338ce50,[iw 0,iw 1,iw 2,aW (iw 1) (iw 2),iw 3,iw 4,aW (iw 0) (iw 4),iw 5]),(11,2,0xadad7adeb5adaf5ace74ad6b4bd6b6ad6d5b56b7adad5aced7b5693a56b6ad274a4eb7b52b49d2d5a52739d275ad6948c6749ce31,[iw 0,iw 1,iw 2,iw 3,oW (iw 4) (iw 5),aW (iw 0) (iw 4),iw 5]),(11,2,0xad6b6adad7aded4b4a959ce73ad675b52f7a4e98ade939cab7b5a72a5ab4a4e759ca97ada72a569594e92a5274ad29494a749ca51,[iw 0,iw 1,iw 2,iw 3,aW (iw 0) (iw 3),iw 4,aW (iw 0) (iw 4),iw 5]),(11,2,0xa5ad7adab6aded4ace74a5294b5ab6b5ad6b56b7aded5aced7b5ab39d6b6ad274a4eb6ad6939d6d6a52949ce55ad6948ca749ce30,[iw 0,oW (iw 1) (iw 5),iw 2,iw 3,iw 4,aW (iw 0) (iw 4),iw 5]),(11,2,0xa56b6a5ab6aded4ace74a5294b5a96b5af7ad2b8b62b4a4ed8bdab49d6d6b5295ace96ad6939d6d69d294a4e55ad6958ca749ce50,[oW (iw 0) (iw 1),iw 0,iw 2,iw 3,iw 4,aW (iw 0) (iw 4),iw 5]),(11,2,0xb52d6b56b6adeb4a4a959ceb5ad274ad2d6aceb7adeb3a4e97ad27295294a4a739cab6adab2a52959ce92a4a73a4e5494a738ca51,[iw 0,iw 1,iw 2,iw 3,aW (iw 2) (iw 3),iw 4,aW (iw 0) (iw 4),iw 5]),(11,2,0xb5296b56b6a5ab3aca74a4e94ad694a52f5a4ed6ada94a4e96b52729d6b4a4e739ca76a56929d6959ce52a4e549d2548ca349ca50,[iw 0,iw 1,iw 2,iw 3,aW (iw 1) (iw 3),iw 4,aW (iw 0) (iw 4),iw 5]),(11,2,0xa5296a5ed5b5af5b5273a5293bda96b5ad5ad297adab4a4ad7b5ab3a56b6ad274a4e77b52949d6d69d2949d275ad69494a749ce31,[oW (iw 0) (iw 5),iw 0,iw 1,iw 2,iw 3,iw 4,aW (iw 0) (iw 4),iw 5])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yn : ∀ s∈vx,b7 (lz 0) (mz 0) gq 13 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[vx,A6,B1,B5,D8] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact sc2
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · exact sc6
 · exact sc7
 · exact sc8
def vw : List (ℕ × ℕ × ℕ × List W):=[(11,2,0xad6b8ad695b62d4ad2949d294b5274a52b5a4e96b62b3a4eb8b56b495694a4a74ad2b5b5a94a4e969ce94a4e539d27594a7294e51,[iw 0,iw 1,oW (iw 2) (aW (iw 0) (iw 4)),iw 2,iw 3,iw 4,aW (iw 0) (iw 4),iw 5]),(11,2,0xb56d8b5695b62d5ad295a56b5b5294a52b5ad2b6b62d4ad2b8b56b49d694a4e94ad2b5b5ab4a4e96a5294a4e739d27594a7294e51,[iw 0,iw 1,oW (iw 2) (aW (iw 0) (iw 4)),iw 2,iw 3,iw 4,iw 5]),(11,2,0xadab8adab6aded4ace74a5294b5a96b5af7ad2b8b62b4a4ed8bdab49d6d6b4e75aceb6ad6939d6d69ce94a4e55ad6958ca749ce50,[iw 0,oW (iw 1) (aW (iw 0) (iw 4)),iw 2,iw 3,iw 4,aW (iw 0) (iw 4),iw 5]),(11,2,0xa5a96a5ad7aded3b4a939ce73ad675b52f7a4e98ade939cab7b5a7295ab4a4a559cab7ada72a569594a92a5234ad29494a749ca51,[iw 0,iw 1,iw 2,iw 3,iw 4,aW (iw 0) (iw 4),aW (iw 3) (aW (iw 0) (iw 4)),iw 5]),(11,2,0xa5ab7a5ed5b5af4b5273a5293bda96b5ad5ad297adab4a4ad7b5ab39d6b6ace54a4eb7b52949d6d69ce949d255ad69494a749ce31,[iw 0,iw 1,iw 2,iw 3,oW (iw 5) (aW (iw 0) (iw 4)),iw 4,aW (iw 0) (iw 4),iw 5]),(11,2,0xadad7aded5b5af5b5274ad6b4bdab6b5ad5b56b7adad5aced7b5ab3a56b6ad274a4eb7b52b49d6d6a52949d275ad69494a749ce31,[iw 0,iw 1,iw 2,iw 3,oW (iw 5) (aW (iw 0) (iw 4)),iw 4,iw 5])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ym : ∀ s∈vw,a5 (lz 0) (mz 0) gq 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[vw,A6,B1,B5,D8] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · decide +kernel
 · exact sc3
 · exact sc4
 · exact sc5
 · exact sc9
 · exact zl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sc1 : b7 (lz 0) (mz 0) gq 13 (12+1) 12 2 0xb5ad8b5ed7b62f5b5295ad6b5bdab6b5af7b56d8b62d5ad2d8bdab4a5ad6b5295ad2b7b5ab4a56d6a5294a5275ad69594a749ce51 [iw 0,iw 1,iw 2,iw 3,iw 4,aW (iw 0) (iw 4),iw 5]=false:=by rw[w5,<-f4 (F:=b7 (lz 0) (mz 0) gq 13 12) yn,<-f4 (F:=a5 (lz 0) (mz 0) gq 13) ym];decide +kernel
def si : List (ℕ × ℕ × ℕ × List W):=[(12,2,0xb5ad8b5ed7b62f5b5295ad6b5bdab6b5af7b56d8b62d5ad2d8bdab4a5ad6b5295ad2b7b5ab4a56d6a5294a5275ad69594a749ce51,[iw 0,iw 1,iw 2,iw 3,iw 4,aW (iw 0) (iw 4),iw 5])]
lemma wx : ∀ s∈si,b7 (lz 0) (mz 0) gq 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[si,A6,B1,B5,D8] at hs;subst hs;exact sc1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ms : chk [] (pr cut3 0) 0 13 2 0x180ff1a3 0=false:=by rw[<-b6,<-f4 (F:=b7 (lz 0) (mz 0) gq 13 13) wx];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zn : b7 (lz 0) (mz 0) gq 13 12 11 2 0xb5ad7b5695a5ab4ace95b56b7a52b4a52b5b52d6a5ad5a5296ad6939d6939ce749cad5a5af2a4e74a4e93a4e739ce7394a7294651 [oW (iw 2) (iw 3),iw 0,iw 1,iw 2,iw 4,aW (iw 3) (iw 4),iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zp : b7 (lz 0) (mz 0) gq 13 12 11 2 0xb5697b5295a5a94a4a74ad2969d2b3a52d5b52f6ad6b4ad675a5253952929ca938c695a56d19d275ad253a4a539ca548ca338ca50 [iw 0,iw 1,iw 2,aW (iw 1) (iw 2),iw 3,iw 4,aW (iw 3) (iw 4),iw 5]=false:=by decide +kernel
def sz : List (ℕ × ℕ × ℕ × List W):=[(11,2,0xb5ad7b5695a5ab4ace95b56b7a52b4a52b5b52d6a5ad5a5296ad6939d6939ce749cad5a5af2a4e74a4e93a4e739ce7394a7294651,[oW (iw 2) (iw 3),iw 0,iw 1,iw 2,iw 4,aW (iw 3) (iw 4),iw 5]),(11,2,0xb5697b5295a5a94a4a74ad2969d2b3a52d5b52f6ad6b4ad675a5253952929ca938c695a56d19d275ad253a4a539ca548ca338ca50,[iw 0,iw 1,iw 2,aW (iw 1) (iw 2),iw 3,iw 4,aW (iw 3) (iw 4),iw 5]),(11,2,0xad6b6ad6b6ade95a4e95ace759d294ad2d6b4ed7adeb49ce77a5293952939ca939cab6adab2a52759d293a4a73a4a5494a738ca51,[iw 0,iw 1,iw 2,aW (iw 0) (iw 2),iw 3,iw 4,aW (iw 3) (iw 4),iw 5]),(11,2,0xa5695a5295adeb5ace95ad296a4e93a4eb5b4ed6aded4a5297ad6939d67294e949ca95adad2a4e55a5293a4e729ce7494a7294a51,[oW (iw 0) (iw 2),iw 0,iw 1,iw 2,iw 3,iw 4,aW (iw 3) (iw 4),iw 5]),(11,2,0xad6b5adab7a5ed5aca75b5296ad2b5ad2d7bd2f8a5ed5a52b7b5672a5ab4a52959ca97adad2a5294a52729d274ad2948c6749ca51,[oW (iw 0) (iw 4),iw 0,iw 1,iw 2,iw 3,aW (iw 3) (iw 4),iw 5]),(11,2,0xa5695a5ad5ad6d5b4e73b5295ad6b5b56d5bd2d7a56d5a4eb6ada92a56949d27494697ad2d29d695a52939d274ad29394a749ca31,[oW (iw 0) (iw 5),iw 0,iw 1,iw 2,iw 3,iw 4,aW (iw 3) (iw 4),iw 5])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xh : ∀ s∈sz,b7 (lz 0) (mz 0) gq 13 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sz,A6,B1,B5,D8] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact zn
 · exact zp
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
def sy : List (ℕ × ℕ × ℕ × List W):=[(10,1,0xa5695a5ad7a5ed5b4e95a4e74ad275b56f7aceb8a5e939cab7b5a93a5ab4a52959ca97ada92a569495293a5274ad29494a749ca51,[iw 1,iw 2,iw 3,iw 4,oW (aW (iw 3) (iw 4)) (nW 0 (iw 0)),iw 5,nW 0 (iw 0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xg : ∀ s∈sy,a5 (lz 0) (mz 0) gq 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[sy,A6,B1,B5,D8] at hs;subst hs;decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zm : b7 (lz 0) (mz 0) gq 13 (12+1) 12 2 0xb5ed7b5ad7aded5b4e95bd6b7ad6d5b56f7c5718adef6ad6b7b5a93a5ab4a52959cad7adaf2a5695ad293a5274ad29494a749ca51 [iw 0,iw 1,iw 2,iw 3,iw 4,aW (iw 3) (iw 4),iw 5]=false:=by rw[w5,<-f4 (F:=b7 (lz 0) (mz 0) gq 13 12) xh,<-f4 (F:=a5 (lz 0) (mz 0) gq 13) xg];decide +kernel
def sj : List (ℕ × ℕ × ℕ × List W):=[(12,2,0xb5ed7b5ad7aded5b4e95bd6b7ad6d5b56f7c5718adef6ad6b7b5a93a5ab4a52959cad7adaf2a5695ad293a5274ad29494a749ca51,[iw 0,iw 1,iw 2,iw 3,iw 4,aW (iw 3) (iw 4),iw 5])]
lemma wy : ∀ s∈sj,b7 (lz 0) (mz 0) gq 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[sj,A6,B1,B5,D8] at hs;subst hs;exact zm
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mt : chk [] (pr cut3 0) 0 13 2 0x40 0=false:=by rw[<-b6,<-f4 (F:=b7 (lz 0) (mz 0) gq 13 13) wy];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zq : b7 (lz 0) (mz 0) gq 13 13 12 2 0xb56d7b56b5be2d7b56b7adad6b56b4ad6d5b56d6be2f5b56b8b5ad5ad694a56d4ad295b5ad4a5297adab5aceb39d2759ce7294e51 [oW (iw 0) (iw 2),iw 0,iw 1,iw 2,iw 3,iw 4,iw 5]=false:=by decide +kernel
def sk : List (ℕ × ℕ × ℕ × List W):=[(12,2,0xb56d7b56b5be2d7b56b7adad6b56b4ad6d5b56d6be2f5b56b8b5ad5ad694a56d4ad295b5ad4a5297adab5aceb39d2759ce7294e51,[oW (iw 0) (iw 2),iw 0,iw 1,iw 2,iw 3,iw 4,iw 5])]
lemma wz : ∀ s∈sk,b7 (lz 0) (mz 0) gq 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[sk,A6,B1,B5,D8] at hs;subst hs;exact zq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mu : chk [] (pr cut3 0) 0 13 2 0x800 0=false:=by rw[<-b6,<-f4 (F:=b7 (lz 0) (mz 0) gq 13 13) wz];decide +kernel
def tc : List (ℕ × ℕ × ℕ × List W):=[(11,2,0xb56f6b5294a5694ace96ad6d6a5694ad6d5ad2b6adab4a4e96adab4a5294a5294a4ab49d6d29d2959d2b4aca939ce7394e7294650,[oW (iw 0) (iw 1),oW (iw 2) (iw 3),iw 0,iw 2,iw 3,iw 4,iw 5])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xj : ∀ s∈tc,b7 (lz 0) (mz 0) gq 13 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[tc,A6,B1,B5,D8] at hs;subst hs;decide +kernel
def ta : List (ℕ × ℕ × ℕ × List W):=[(11,2,0xbd6f7bd6b5adab5b52b7a52b5a5694ad6d5ad2b6adab4a4e96adab4ad694a5294a4eb5a5ab3a52959d2b4aceb39ce739ce7294651,[iw 0,aW (iw 0) (oW (iw 2) (iw 3)),iw 1,iw 2,iw 3,iw 4,iw 5]),(11,2,0xc56f8c56b5adab5b52b7b5af7ad6b4ad6d5b56d6adad5ad296ad694ad694a52939ceb5a5af3a5295a5294aceb39ce539ce5294651,[iw 0,aW (iw 1) (oW (iw 2) (iw 3)),iw 2,iw 3,iw 4,iw 5]),(10,1,0xb52d6b52b5a5694b52b79d294ad273ad6d59ce76a56939ca75a5ab4ad674a4e74a4e959da93a529494eb4aceb29ca729ce7294251,[zi (oW (iw 2) (iw 3)),iw 1,iw 2,oW (iw 3) (nW 0 (iw 0)),iw 4,iw 5,nW 0 (iw 0)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xi : ∀ s∈ta,a5 (lz 0) (mz 0) gq 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[ta,A6,B1,B5,D8] at hs
 rcases hs with rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zr : b7 (lz 0) (mz 0) gq 13 (12+1) 12 2 0xc5b18c56b5adab5b52b7b5af7ad6b4ad6d5b56d6adad5ad296adab4ad694a5294a4ed5a5af3a5295a52b4aceb39ce739ce7294651 [oW (iw 2) (iw 3),iw 0,iw 1,iw 2,iw 3,iw 4,iw 5]=false:=by rw[w5,<-f4 (F:=b7 (lz 0) (mz 0) gq 13 12) xj,<-f4 (F:=a5 (lz 0) (mz 0) gq 13) xi];decide +kernel
def sn : List (ℕ × ℕ × ℕ × List W):=[(12,2,0xc5b18c56b5adab5b52b7b5af7ad6b4ad6d5b56d6adad5ad296adab4ad694a5294a4ed5a5af3a5295a52b4aceb39ce739ce7294651,[oW (iw 2) (iw 3),iw 0,iw 1,iw 2,iw 3,iw 4,iw 5])]
lemma xa : ∀ s∈sn,b7 (lz 0) (mz 0) gq 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[sn,A6,B1,B5,D8] at hs;subst hs;exact zr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mw : chk [] (pr cut3 0) 0 13 2 0x10 0=false:=by rw[<-b6,<-f4 (F:=b7 (lz 0) (mz 0) gq 13 13) xa];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zt : b7 (lz 0) (mz 0) gq 13 13 12 2 0xb5ed7b5ed6b5ef5b5275bdeb5bdaf6b5ad6c5ed6adf17ad2d6adab3a5296a52939cad7b56f4956d6b52949d275ad69394a749ce11 [iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,aW (iw 4) (iw 5)]=false:=by decide +kernel
def sq : List (ℕ × ℕ × ℕ × List W):=[(12,2,0xb5ed7b5ed6b5ef5b5275bdeb5bdaf6b5ad6c5ed6adf17ad2d6adab3a5296a52939cad7b56f4956d6b52949d275ad69394a749ce11,[iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,aW (iw 4) (iw 5)])]
lemma xb : ∀ s∈sq,b7 (lz 0) (mz 0) gq 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[sq,A6,B1,B5,D8] at hs;subst hs;exact zt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mx : chk [] (pr cut3 0) 0 13 2 0x1000000 0=false:=by rw[<-b6,<-f4 (F:=b7 (lz 0) (mz 0) gq 13 13) xb];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zu : b7 (lz 0) (mz 0) gq 13 13 12 2 0xbdaf7bdaf7b5ed6bceb7ad6b5adab5bd717b56d8b5ed5ad2b7b5e93b5ab4a56b59cab7adab2a5a96a56b3ad2b4ad2949ce749ca51 [iw 0,iw 1,iw 2,iw 3,aW (iw 0) (iw 3),iw 4,iw 5]=false:=by decide +kernel
def ss : List (ℕ × ℕ × ℕ × List W):=[(12,2,0xbdaf7bdaf7b5ed6bceb7ad6b5adab5bd717b56d8b5ed5ad2b7b5e93b5ab4a56b59cab7adab2a5a96a56b3ad2b4ad2949ce749ca51,[iw 0,iw 1,iw 2,iw 3,aW (iw 0) (iw 3),iw 4,iw 5])]
lemma xc : ∀ s∈ss,b7 (lz 0) (mz 0) gq 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[ss,A6,B1,B5,D8] at hs;subst hs;exact zu
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma my : chk [] (pr cut3 0) 0 13 2 0x100000 0=false:=by rw[<-b6,<-f4 (F:=b7 (lz 0) (mz 0) gq 13 13) xc];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma na : chk [] (pr cut3 0) 0 13 2 0x200 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nc : chk [] (pr cut3 0) 0 13 2 0x800000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nd : chk [] (pr cut3 0) 0 13 2 0x4 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nf : chk [] (pr cut3 0) 0 13 2 0x400000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js : chk [] (pr cut3 0) 0 13 2 0x4000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jt : chk [] (pr cut3 0) 0 13 2 0x200000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ju : chk [] (pr cut3 0) 0 13 2 0x8 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jv : chk [] (pr cut3 0) 0 13 2 0x400 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jw : chk [] (pr cut3 0) 0 13 2 0x2000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zv : a5 (lz 0) (mz 0) gq 13 11 1 0xad2b6aded7b62f5b5295ad695bdab6b5af7b56d8b62d5a52d8bdab4a5ad6b5295ad277b5ab4a56d6a5294a5275ad69594a749ce51 [iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 4) (nW 0 (iw 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zw : a5 (lz 0) (mz 0) gq 13 11 1 0xa4e95a5ed7b62f5b5295a5274bda96b5af7ad2b8b62b49ced8bdab4a5ad6b5295ad257b5a94a56d69d294a5275ad69594a749ce51 [iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 4) (nW 0 (iw 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zy : a5 (lz 0) (mz 0) gq 13 11 1 0xad2b5ad6f7adab5bd2b79ce73b5674bdb17a4e98ada939ca96adeb4b5a95ad295a4e77a5a73a5ab5952b4ad2b3ace939ce749c651 [iw 0,iw 1,iw 2,oW (iw 3) (nW 0 (iw 0)),iw 3,iw 4,iw 5,nW 0 (iw 0)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma zz : a5 (lz 0) (mz 0) gq 13 11 1 0xad6d6adef7be2f7bd6b7ad6b5bdeb5b5f16b56d7bded5ad2b7bdab5b5ad5b5ad4a5297b5ab4a5ad7a5a95ad2b5a56759ce549ce51 [iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 1) (nW 0 (iw 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aa0 : a5 (lz 0) (mz 0) gq 13 11 1 0xa4e95a5ad6be2b7ad6b79d294ada75b5af6a4e97be2b3a4e98ad6d5a52b5ad2d3ad256b5a94a56b79dab5acab4a4e559ce738ce51 [iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 2) (nW 0 (iw 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aa1 : a5 (lz 0) (mz 0) gq 13 11 1 0xad2b6aded7b62f5b5295ad695bdab6b5af7b56d8b62d5a52d8bdab4a5ad6b5295ad277b5ab4a56d6a5294a5275ad69594a749ce51 [iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,aW (iw 4) (nW 0 (iw 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aa2 : a5 (lz 0) (mz 0) gq 13 11 1 0xb52d7b56b5be2d7b56b7a5294b5694ad6d5ad2b6be2b4a4eb8b5ad5ad694a56d4ad295b5a94a52979dab5aceb39d2759ce7294e51 [iw 1,oW (iw 2) (nW 0 (iw 0)),iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aa3 : a5 (lz 0) (mz 0) gq 13 11 1 0xaceb6ad6b5be2d7b56b79ce73b5674ad6d5a4e96be2939cab8b5ad5ad694a56d4ad275b5a74a529795ab5aceb39d2759ce7294e51 [iw 0,iw 1,oW (iw 2) (nW 0 (iw 0)),iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aa4 : a5 (lz 0) (mz 0) gq 13 11 1 0xad2b6adad6b5ed6b5296a5294b5eb4adf15ad6d6bdab5ad296bd695ad6d4b5ad39ce76ad6939dad7a5a75ace959d65594e349ce50 [iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 1) (nW 0 (iw 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aa5 : a5 (lz 0) (mz 0) gq 13 11 1 0xad6b7adeb7ae2f4ace74b5a96bd6d6ad6d7bdaf8ae2f6a56d8bd6939dad6b4e75ad297b5ad4a52d5ace739d255ad6958c6749ce51 [oW (iw 0) (nW 0 (iw 4)),iw 0,iw 1,iw 2,iw 3,nW 0 (iw 4),iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aa6 : a5 (lz 0) (mz 0) gq 13 11 1 0xad6d6adef5bdaf7bd695a5294bde96bdef5ad2b7b5ab4a4ed7b5ed4b56b6adab4a4e97b52949dad79dab5a52b5ad6949ce749ce31 [iw 1,iw 2,iw 3,iw 4,oW (iw 5) (nW 0 (iw 0)),iw 5,nW 0 (iw 0)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aa7 : a5 (lz 0) (mz 0) gq 13 11 1 0xa4e95a5ad6b5ed6b52969ce73b5e94adf15a52b6bda94a4e96bd695ad6d4b5ad39ce56ad6739dad79da75ace959d65594e349ce50 [iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 1) (nW 0 (iw 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aa8 : a5 (lz 0) (mz 0) gq 13 11 1 0xad6b7adeb7ae2f4ace74b5a96bd6d6ad6d7bdaf8ae2f6a56d8bd6939dad6b4e75ad297b5ad4a52d5ace739d255ad6958c6749ce51 [oW (iw 0) (nW 0 (iw 4)),iw 0,iw 1,iw 2,iw 3,iw 4,iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aa9 : a5 (lz 0) (mz 0) gq 13 11 1 0xbd2f8bd294be2b7ad6b7a56b5ad293a52b4ad2b5be2d4ad298ad6d5a52739d2d3ad2b4b5ab4a4e77a5ab5acab294e559ce718ce51 [iw 0,iw 1,iw 3,iw 4,iw 5,nW 0 (iw 2),aW (iw 0) (nW 0 (iw 2))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ab0 : a5 (lz 0) (mz 0) gq 13 11 1 0xa52b5a5ef5bdaf7bd6959ce73bde76bdef5a4e97b5a939cad7b5ed4b56b6adab4a4e77b52749dad795ab5a52b5ad6949ce749ce31 [iw 0,iw 1,iw 2,iw 3,iw 4,oW (iw 5) (nW 0 (iw 0)),iw 5,nW 0 (iw 0)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ab1 : a5 (lz 0) (mz 0) gq 13 11 1 0xad2b6adaf7b5ed6bceb7ad2b5ada95bd717b52d8b5eb4a4eb7b5e93b5ab4a56b59ca77adab2a5a969d6b3ad2b4ad2949ce749ca51 [iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 3) (nW 0 (iw 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ab2 : a5 (lz 0) (mz 0) gq 13 11 1 0xad2b6adef6bdef7bd676ad6b4bdeb6bded6b56b6aded5aced6aded3b5296a5a939ca77b56b495ad7a5ab59d2b5ad6939ce749ce11 [iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 5) (nW 0 (iw 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ab3 : a5 (lz 0) (mz 0) gq 13 11 1 0xa4e95a5ef6bdef7bd676a5293bde96bded6ad296adeb4a4ad6aded3b5296a5a939ca57b569495ad79dab59d2b5ad6939ce749ce11 [iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 5) (nW 0 (iw 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ab4 : a5 (lz 0) (mz 0) gq 13 11 1 0xb56d6b56f7adab5bd2b7a5294b5694bdb17ad2b8adab4a4e96adeb4b5a95ad295a4e97a5a93a5ab59d2b4ad2b3ace939ce749c651 [iw 0,iw 1,iw 2,oW (iw 3) (nW 0 (iw 0)),iw 3,iw 4,iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ab5 : a5 (lz 0) (mz 0) gq 13 11 1 0xb52d7b56b5be2d7b56b7a5294b5694ad6d5ad2b6be2b4a4eb8b5ad5ad694a56d4ad295b5a94a52979dab5aceb39d2759ce7294e51 [iw 0,iw 1,oW (iw 2) (nW 0 (iw 0)),iw 2,iw 3,iw 4,iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ab6 : a5 (lz 0) (mz 0) gq 13 11 1 0xad6d6adef7be2f7bd6b7ad6b5bdeb5b5f16b56d7bded5ad2b7bdab5b5ad5b5ad4a5297b5ab4a5ad7a5a95ad2b5a56759ce549ce51 [iw 0,iw 2,iw 3,iw 4,iw 5,aW (iw 1) (nW 0 (iw 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ab7 : a5 (lz 0) (mz 0) gq 13 11 1 0xadab9ad695ae2d4a4e74b5e97b52b4a52b5b56d6ae316a5ab8b52939d694a4e74ad2d5b5af4a4e95b4e739ce539d2758c67294e51 [iw 0,iw 1,oW (iw 2) (nW 0 (iw 4)),iw 2,iw 3,nW 0 (iw 4),iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ab8 : a5 (lz 0) (mz 0) gq 13 11 1 0xa4e95a5af7b5ed6bceb7a4e94ada75bd717aceb8b5e939cab7b5e93b5ab4a56b59ca57ada92a5a96956b3ad2b4ad2949ce749ca51 [iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 3) (nW 0 (iw 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ab9 : a5 (lz 0) (mz 0) gq 13 11 1 0xadab9ad695ae2d4a4e74b5e97b52b4a52b5b56d6ae316a5ab8b52939d694a4e74ad2d5b5af4a4e95b4e739ce539d2758c67294e51 [iw 0,iw 1,oW (iw 2) (nW 0 (iw 4)),iw 2,iw 3,iw 4,iw 5]=false:=by decide +kernel
def su : List (ℕ × ℕ × ℕ × List W):=[(11,1,0xad2b6aded7b62f5b5295ad695bdab6b5af7b56d8b62d5a52d8bdab4a5ad6b5295ad277b5ab4a56d6a5294a5275ad69594a749ce51,[iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 4) (nW 0 (iw 0))]),(11,1,0xa4e95a5ed7b62f5b5295a5274bda96b5af7ad2b8b62b49ced8bdab4a5ad6b5295ad257b5a94a56d69d294a5275ad69594a749ce51,[iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 4) (nW 0 (iw 0))]),(11,1,0xb56d6b56f7adab5bd2b7a5294b5694bdb17ad2b8adab4a4e96adeb4b5a95ad295a4e97a5a93a5ab59d2b4ad2b3ace939ce749c651,[iw 1,iw 2,oW (iw 3) (nW 0 (iw 0)),iw 3,iw 4,iw 5,nW 0 (iw 0)]),(11,1,0xa52b5a5ef7be2f7bd6b7a5294bde95b5f16ad2b7bdeb4a4eb7bdab5b5ad5b5ad4a5277b5a94a5ad79da95ad2b5a56759ce549ce51,[iw 0,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 1) (nW 0 (iw 0))]),(11,1,0xa5296a5eb7ae2f6ace769ce73bd676ad6d7a4e98ae2939cad8bd693adad6b56b5ad277b5a74a52d5956739d295ad6958c6749ce51,[iw 0,iw 1,iw 2,iw 3,oW (iw 4) (nW 0 (iw 0)),iw 4,iw 5,nW 0 (iw 0)]),(11,1,0xad6b7adeb7ae2f6ace76a5294bd696ad6d7ad2b8ae2b4a4ed8bd693adad6b56b5ad297b5a94a52d59d6739d295ad6958c6749ce51,[iw 1,iw 2,iw 3,oW (iw 4) (nW 0 (iw 0)),iw 4,iw 5,nW 0 (iw 0)]),(11,1,0xad2b5ad6f7adab5bd2b79ce73b5674bdb17a4e98ada939ca96adeb4b5a95ad295a4e77a5a73a5ab5952b4ad2b3ace939ce749c651,[iw 0,iw 1,iw 2,oW (iw 3) (nW 0 (iw 0)),iw 3,iw 4,iw 5,nW 0 (iw 0)]),(11,1,0xad6d6adef7be2f7bd6b7ad6b5bdeb5b5f16b56d7bded5ad2b7bdab5b5ad5b5ad4a5297b5ab4a5ad7a5a95ad2b5a56759ce549ce51,[iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 1) (nW 0 (iw 0))]),(11,1,0xa4e95a5ad6be2b7ad6b79d294ada75b5af6a4e97be2b3a4e98ad6d5a52b5ad2d3ad256b5a94a56b79dab5acab4a4e559ce738ce51,[iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 2) (nW 0 (iw 0))]),(11,1,0xad2b6adad6be2b7ad6b7a56b5ada95b5af6ad2b7be2d4ad298ad6d5a52b5ad2d3ad276b5ab4a56b7a5ab5acab4a4e559ce738ce51,[iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 2) (nW 0 (iw 0))]),(11,1,0xad2b6aded7b62f5b5295ad695bdab6b5af7b56d8b62d5a52d8bdab4a5ad6b5295ad277b5ab4a56d6a5294a5275ad69594a749ce51,[iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,aW (iw 4) (nW 0 (iw 0))]),(11,1,0xb52d7b56b5be2d7b56b7a5294b5694ad6d5ad2b6be2b4a4eb8b5ad5ad694a56d4ad295b5a94a52979dab5aceb39d2759ce7294e51,[iw 1,oW (iw 2) (nW 0 (iw 0)),iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0)]),(11,1,0xaceb6ad6b5be2d7b56b79ce73b5674ad6d5a4e96be2939cab8b5ad5ad694a56d4ad275b5a74a529795ab5aceb39d2759ce7294e51,[iw 0,iw 1,oW (iw 2) (nW 0 (iw 0)),iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0)]),(11,1,0xad2b6adad6b5ed6b5296a5294b5eb4adf15ad6d6bdab5ad296bd695ad6d4b5ad39ce76ad6939dad7a5a75ace959d65594e349ce50,[iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 1) (nW 0 (iw 0))]),(11,1,0xad6b7adeb7ae2f4ace74b5a96bd6d6ad6d7bdaf8ae2f6a56d8bd6939dad6b4e75ad297b5ad4a52d5ace739d255ad6958c6749ce51,[oW (iw 0) (nW 0 (iw 4)),iw 0,iw 1,iw 2,iw 3,nW 0 (iw 4),iw 5]),(11,1,0xad6d6adef5bdaf7bd695a5294bde96bdef5ad2b7b5ab4a4ed7b5ed4b56b6adab4a4e97b52949dad79dab5a52b5ad6949ce749ce31,[iw 1,iw 2,iw 3,iw 4,oW (iw 5) (nW 0 (iw 0)),iw 5,nW 0 (iw 0)]),(11,1,0xa4e95a5ad6b5ed6b52969ce73b5e94adf15a52b6bda94a4e96bd695ad6d4b5ad39ce56ad6739dad79da75ace959d65594e349ce50,[iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 1) (nW 0 (iw 0))]),(11,1,0xad6b7adeb7ae2f4ace74b5a96bd6d6ad6d7bdaf8ae2f6a56d8bd6939dad6b4e75ad297b5ad4a52d5ace739d255ad6958c6749ce51,[oW (iw 0) (nW 0 (iw 4)),iw 0,iw 1,iw 2,iw 3,iw 4,iw 5]),(11,1,0xbd2f8bd294be2b7ad6b7a56b5ad293a52b4ad2b5be2d4ad298ad6d5a52739d2d3ad2b4b5ab4a4e77a5ab5acab294e559ce718ce51,[iw 0,iw 1,iw 3,iw 4,iw 5,nW 0 (iw 2),aW (iw 0) (nW 0 (iw 2))]),(11,1,0xa52b5a5ef5bdaf7bd6959ce73bde76bdef5a4e97b5a939cad7b5ed4b56b6adab4a4e77b52749dad795ab5a52b5ad6949ce749ce31,[iw 0,iw 1,iw 2,iw 3,iw 4,oW (iw 5) (nW 0 (iw 0)),iw 5,nW 0 (iw 0)]),(11,1,0xad2b6adaf7b5ed6bceb7ad2b5ada95bd717b52d8b5eb4a4eb7b5e93b5ab4a56b59ca77adab2a5a969d6b3ad2b4ad2949ce749ca51,[iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 3) (nW 0 (iw 0))]),(11,1,0xad2b6adef6bdef7bd676ad6b4bdeb6bded6b56b6aded5aced6aded3b5296a5a939ca77b56b495ad7a5ab59d2b5ad6939ce749ce11,[iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 5) (nW 0 (iw 0))]),(11,1,0xa4e95a5ef6bdef7bd676a5293bde96bded6ad296adeb4a4ad6aded3b5296a5a939ca57b569495ad79dab59d2b5ad6939ce749ce11,[iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 5) (nW 0 (iw 0))]),(11,1,0xb56d6b56f7adab5bd2b7a5294b5694bdb17ad2b8adab4a4e96adeb4b5a95ad295a4e97a5a93a5ab59d2b4ad2b3ace939ce749c651,[iw 0,iw 1,iw 2,oW (iw 3) (nW 0 (iw 0)),iw 3,iw 4,iw 5]),(11,1,0xb52d7b56b5be2d7b56b7a5294b5694ad6d5ad2b6be2b4a4eb8b5ad5ad694a56d4ad295b5a94a52979dab5aceb39d2759ce7294e51,[iw 0,iw 1,oW (iw 2) (nW 0 (iw 0)),iw 2,iw 3,iw 4,iw 5]),(11,1,0xad6d6adef7be2f7bd6b7ad6b5bdeb5b5f16b56d7bded5ad2b7bdab5b5ad5b5ad4a5297b5ab4a5ad7a5a95ad2b5a56759ce549ce51,[iw 0,iw 2,iw 3,iw 4,iw 5,aW (iw 1) (nW 0 (iw 0))]),(11,1,0xadab9ad695ae2d4a4e74b5e97b52b4a52b5b56d6ae316a5ab8b52939d694a4e74ad2d5b5af4a4e95b4e739ce539d2758c67294e51,[iw 0,iw 1,oW (iw 2) (nW 0 (iw 4)),iw 2,iw 3,nW 0 (iw 4),iw 5]),(11,1,0xa4e95a5af7b5ed6bceb7a4e94ada75bd717aceb8b5e939cab7b5e93b5ab4a56b59ca57ada92a5a96956b3ad2b4ad2949ce749ca51,[iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 3) (nW 0 (iw 0))]),(11,1,0xadab9ad695ae2d4a4e74b5e97b52b4a52b5b56d6ae316a5ab8b52939d694a4e74ad2d5b5af4a4e95b4e739ce539d2758c67294e51,[iw 0,iw 1,oW (iw 2) (nW 0 (iw 4)),iw 2,iw 3,iw 4,iw 5])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma xd : ∀ s∈su,a5 (lz 0) (mz 0) gq 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[su,A6,B1,B5,D8] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact zv
 · exact zw
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · exact zy
 · exact zz
 · exact aa0
 · decide +kernel
 · exact aa1
 · exact aa2
 · exact aa3
 · exact aa4
 · exact aa5
 · exact aa6
 · exact aa7
 · exact aa8
 · exact aa9
 · exact ab0
 · exact ab1
 · exact ab2
 · exact ab3
 · exact ab4
 · exact ab5
 · exact ab6
 · exact ab7
 · exact ab8
 · exact ab9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx : chk [] (pr cut3 0) 0 13 2 0x0 1=false:=by rw[<-b6,<-f4 (F:=a5 (lz 0) (mz 0) gq 13) xd];decide +kernel
def yw : List (ℕ × ℕ):=[(0x180ff1a3,0),(0x40,0),(0x800,0),(0x10,0),(0x1000000,0),(0x100000,0),(0x200,0),(0x800000,0),(0x4,0),(0x400000,0),(0x4000000,0),(0x200000,0),(0x8,0),(0x400,0),(0x2000000,0),(0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pg : mFull yw=true:=by decide +kernel
lemma qw : ∀ p∈yw,chk [] (pr cut3 0) 0 13 2 p.1 p.2=false:=by
 intro p hp;simp only[yw,A6,B1,B5,D8] at hp
 rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
 · subst h;exact ms
 · subst h;exact mt
 · subst h;exact mu
 · subst h;exact mw
 · subst h;exact mx
 · subst h;exact my
 · subst h;exact na
 · subst h;exact nc
 · subst h;exact nd
 · subst h;exact nf
 · subst h;exact js
 · subst h;exact jt
 · subst h;exact ju
 · subst h;exact jv
 · subst h;exact jw
 · subst h;exact jx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac0 : b7 (lz 0) (mz 0) gq 13 13 12 3 0xb5ad8b5ed7b62f5b5295ad6b5bdab6b5af7b56d8b62d5ad2d8bdab4a5ad6b5295ad2b7b5ab4a56d6a5294a5275ad69594a749ce51 [iw 0,iw 1,iw 2,iw 3,iw 4,aW (iw 0) (iw 4),iw 5]=false:=by decide +kernel
def sv : List (ℕ × ℕ × ℕ × List W):=[(12,3,0xb5ad8b5ed7b62f5b5295ad6b5bdab6b5af7b56d8b62d5ad2d8bdab4a5ad6b5295ad2b7b5ab4a56d6a5294a5275ad69594a749ce51,[iw 0,iw 1,iw 2,iw 3,iw 4,aW (iw 0) (iw 4),iw 5])]
lemma xe : ∀ s∈sv,b7 (lz 0) (mz 0) gq 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[sv,A6,B1,B5,D8] at hs;subst hs;exact ac0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ng : chk [] (pr cut3 0) 0 13 3 0x180ff1a3 0=false:=by rw[<-b6,<-f4 (F:=b7 (lz 0) (mz 0) gq 13 13) xe];decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nh : chk [] (pr cut3 0) 0 13 3 0x800 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ni : chk [] (pr cut3 0) 0 13 3 0x40 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nj : chk [] (pr cut3 0) 0 13 3 0x100000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nm : chk [] (pr cut3 0) 0 13 3 0x2000018 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nn : chk [] (pr cut3 0) 0 13 3 0x4000200 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma np : chk [] (pr cut3 0) 0 13 3 0x1200000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nq : chk [] (pr cut3 0) 0 13 3 0x800400 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ns : chk [] (pr cut3 0) 0 13 3 0x400004 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac1 : a5 (lz 0) (mz 0) gq 13 11 2 0xb52d7b56b5be2d7b56b7a5294b5694ad6d5ad2b6be2b4a4eb8b5ad5ad694a56d4ad295b5a94a52979dab5aceb39d2759ce7294e51 [iw 0,iw 1,oW (iw 2) (nW 0 (iw 0)),iw 2,iw 3,iw 4,iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac2 : a5 (lz 0) (mz 0) gq 13 11 2 0xa4e95a5ed7b62f5b5295a5274bda96b5af7ad2b8b62b49ced8bdab4a5ad6b5295ad257b5a94a56d69d294a5275ad69594a749ce51 [iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 4) (nW 0 (iw 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac3 : a5 (lz 0) (mz 0) gq 13 11 2 0xa52b5a5ef7be2f7bd6b7a5294bde95b5f16ad2b7bdeb4a4eb7bdab5b5ad5b5ad4a5277b5a94a5ad79da95ad2b5a56759ce549ce51 [iw 0,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 1) (nW 0 (iw 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac4 : a5 (lz 0) (mz 0) gq 13 11 2 0xad6d6adef5bdaf7bd695a5294bde96bdef5ad2b7b5ab4a4ed7b5ed4b56b6adab4a4e97b52949dad79dab5a52b5ad6949ce749ce31 [iw 1,iw 2,iw 3,iw 4,oW (iw 5) (nW 0 (iw 0)),iw 5,nW 0 (iw 0)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac5 : a5 (lz 0) (mz 0) gq 13 11 2 0xbd2f8bd294be2b7ad6b7a56b5ad293a52b4ad2b5be2d4ad298ad6d5a52739d2d3ad2b4b5ab4a4e77a5ab5acab294e559ce718ce51 [iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,aW (iw 0) (nW 0 (iw 2))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac6 : a5 (lz 0) (mz 0) gq 13 11 2 0xad6d6adef7be2f7bd6b7ad6b5bdeb5b5f16b56d7bded5ad2b7bdab5b5ad5b5ad4a5297b5ab4a5ad7a5a95ad2b5a56759ce549ce51 [iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 1) (nW 0 (iw 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac7 : a5 (lz 0) (mz 0) gq 13 11 2 0xa5296a5eb7ae2f6ace769ce73bd676ad6d7a4e98ae2939cad8bd693adad6b56b5ad277b5a74a52d5956739d295ad6958c6749ce51 [iw 0,iw 1,iw 2,iw 3,oW (iw 4) (nW 0 (iw 0)),iw 4,iw 5,nW 0 (iw 0)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac8 : a5 (lz 0) (mz 0) gq 13 11 2 0xad6d6adef5bdaf7bd695a5294bde96bdef5ad2b7b5ab4a4ed7b5ed4b56b6adab4a4e97b52949dad79dab5a52b5ad6949ce749ce31 [iw 0,iw 1,iw 2,iw 3,iw 4,oW (iw 5) (nW 0 (iw 0)),iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ac9 : a5 (lz 0) (mz 0) gq 13 11 2 0xad2b6adad6be2b7ad6b7a56b5ada95b5af6ad2b7be2d4ad298ad6d5a52b5ad2d3ad276b5ab4a56b7a5ab5acab4a4e559ce738ce51 [iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 2) (nW 0 (iw 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad0 : a5 (lz 0) (mz 0) gq 13 11 2 0xa4e95a5ad6be2b7ad6b79d294ada75b5af6a4e97be2b3a4e98ad6d5a52b5ad2d3ad256b5a94a56b79dab5acab4a4e559ce738ce51 [iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 2) (nW 0 (iw 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad1 : a5 (lz 0) (mz 0) gq 13 11 2 0xad6b7adeb7ae2f6ace76a5294bd696ad6d7ad2b8ae2b4a4ed8bd693adad6b56b5ad297b5a94a52d59d6739d295ad6958c6749ce51 [iw 0,iw 1,iw 2,iw 3,oW (iw 4) (nW 0 (iw 0)),iw 4,iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad2 : a5 (lz 0) (mz 0) gq 13 11 2 0xad6d6adef7be2f7bd6b7ad6b5bdeb5b5f16b56d7bded5ad2b7bdab5b5ad5b5ad4a5297b5ab4a5ad7a5a95ad2b5a56759ce549ce51 [iw 0,iw 2,iw 3,iw 4,iw 5,aW (iw 1) (nW 0 (iw 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad3 : a5 (lz 0) (mz 0) gq 13 11 2 0xad2b5ad6f7adab5bd2b79ce73b5674bdb17a4e98ada939ca96adeb4b5a95ad295a4e77a5a73a5ab5952b4ad2b3ace939ce749c651 [iw 0,iw 1,iw 2,oW (iw 3) (nW 0 (iw 0)),iw 3,iw 4,iw 5,nW 0 (iw 0)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad4 : a5 (lz 0) (mz 0) gq 13 11 2 0xadaf7b5ef5bdaf7bd675bdef5bdef5b5ed5bded6adaf7bd2b6adab3b5295a5a939cab7b52f495ad7b5a959d2b5a56739ce549ce11 [iw 0,iw 2,iw 3,nW 0 (iw 5),aW (iw 1) (nW 0 (iw 5)),iw 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad5 : a5 (lz 0) (mz 0) gq 13 11 2 0xc5318c52b5ada95a52b7a5af7a5293ad2d5b52d6adad4ad276a52b49ce739ce92a4ed5a5af3a5275a52b4ac6b29ca339ce7284651 [iw 0,iw 1,oW (iw 3) (nW 0 (iw 2)),iw 3,iw 4,iw 5,nW 0 (iw 2)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad6 : a5 (lz 0) (mz 0) gq 13 11 2 0xbdaf6bd2f7a5694bceb7ad2b5ad293bd717b52d8a56b4a4e75a5e93b5a74a4e759cab79dab2a5a949ceb3ad2b2aca929ce749c251 [iw 0,iw 1,iw 2,iw 4,iw 5,nW 0 (iw 3),aW (iw 0) (nW 0 (iw 3))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad7 : a5 (lz 0) (mz 0) gq 13 11 2 0xadaf6adef4bd6f7bd674ad6b4bdeb6bded4b56b6ad6d5aced6aded3b5296a5a939cab7b4eb495ad7a5ab59d2b5ad6939ce749ce11 [iw 0,iw 1,iw 2,iw 3,aW (iw 0) (nW 0 (iw 5)),iw 4,iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad8 : a5 (lz 0) (mz 0) gq 13 11 2 0xbdaf6bd2f7a5694bceb7ad2b5ad293bd717b52d8a56b4a4e75a5e93b5a74a4e759cab79dab2a5a949ceb3ad2b2aca929ce749c251 [iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,aW (iw 0) (nW 0 (iw 3))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ad9 : a5 (lz 0) (mz 0) gq 13 11 2 0xaded7aded4b56f5b5254bdeb5bdaf6b5ab4c5ed6a5717ad2d6adab2a5296a52739cad7b4ef4956d6b529495275ad69394a749ce11 [iw 0,iw 1,iw 2,iw 3,nW 0 (iw 5),iw 4,aW (iw 4) (nW 0 (iw 5))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ae0 : a5 (lz 0) (mz 0) gq 13 11 2 0xadaf6adef4bd6f7bd674ad6b4bdeb6bded4b56b6ad6d5aced6aded3b5296a5a939cab7b4eb495ad7a5ab59d2b5ad6939ce749ce11 [iw 0,iw 1,iw 2,iw 3,nW 0 (iw 5),aW (iw 0) (nW 0 (iw 5)),iw 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ae1 : a5 (lz 0) (mz 0) gq 13 11 2 0xaceb6ad6b5be2d7b56b79ce73b5674ad6d5a4e96be2939cab8b5ad5ad694a56d4ad275b5a74a529795ab5aceb39d2759ce7294e51 [iw 0,iw 1,oW (iw 2) (nW 0 (iw 0)),iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ae2 : a5 (lz 0) (mz 0) gq 13 11 2 0xad2b6adad6be2b7ad6b7a56b5ada95b5af6ad2b7be2d4ad298ad6d5a52b5ad2d3ad276b5ab4a56b7a5ab5acab4a4e559ce738ce51 [iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,aW (iw 2) (nW 0 (iw 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ae3 : a5 (lz 0) (mz 0) gq 13 11 2 0xadab9ad695ae2d4a4e74b5e97b52b4a52b5b56d6ae316a5ab8b52939d694a4e74ad2d5b5af4a4e95b4e739ce539d2758c67294e51 [iw 0,iw 1,oW (iw 2) (nW 0 (iw 4)),iw 2,iw 3,nW 0 (iw 4),iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ae4 : a5 (lz 0) (mz 0) gq 13 11 2 0xc52d9c5294b5e96a5296a5ad6a5293a52b4ad2b5bdad5bda76ad2959ce739d2d29ce94ad6d39ce77b5a75ac69294e3594e318ce50 [iw 0,iw 1,iw 3,iw 4,iw 5,nW 0 (iw 2),aW (iw 1) (nW 0 (iw 2))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ae5 : a5 (lz 0) (mz 0) gq 13 11 2 0xadab8ade97a62f5a4a55ad695bd2b6a52b7b56d8a62d5a52d8bd272a5ad6b5295ad2b7b5ab4a4ed4a525295275ad695842749ce51 [iw 0,iw 1,iw 2,iw 3,nW 0 (iw 4),aW (iw 0) (nW 0 (iw 4)),iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ae6 : a5 (lz 0) (mz 0) gq 13 11 2 0xadaf7b5ef5bdaf7bd675bdef5bdef5b5ed5bded6adaf7bd2b6adab3b5295a5a939cab7b52f495ad7b5a959d2b5a56739ce549ce11 [iw 0,iw 2,iw 3,aW (iw 1) (nW 0 (iw 5)),iw 4,iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ae7 : a5 (lz 0) (mz 0) gq 13 11 2 0xc5b16c52b5ada95b4ab7b52f7a5293ad2d5b52d6adad4ad276a5a72ad6739ce94946d5a5af1a5275a52b2aceb29ca739ce7294651 [iw 0,iw 1,oW (iw 2) (nW 0 (iw 3)),iw 2,iw 4,iw 5,nW 0 (iw 3)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ae8 : a5 (lz 0) (mz 0) gq 13 11 2 0xadeb8adeb5adaf4ace54bde96bd6f6ad6b5c5ef7a5b17a56d7b56929d6b6ace74a4ed7b52f49d2d5b4e7395255ad6948c6749ce31 [iw 0,iw 1,iw 2,iw 3,oW (iw 5) (nW 0 (iw 4)),nW 0 (iw 4),iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ae9 : a5 (lz 0) (mz 0) gq 13 11 2 0xadab9ad695ae2d4a4e74b5e97b52b4a52b5b56d6ae316a5ab8b52939d694a4e74ad2d5b5af4a4e95b4e739ce539d2758c67294e51 [iw 0,iw 1,oW (iw 2) (nW 0 (iw 4)),iw 2,iw 3,iw 4,iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma af0 : a5 (lz 0) (mz 0) gq 13 11 2 0xb52d7b56b5be297a56b7a5ad6a5694ad6d5ad2b6be2f4b5678a52d59ce94a4ed2ad295b5ad4a5297adab5ac6b39ca359ce7284e51 [oW (iw 0) (nW 0 (iw 2)),iw 0,iw 1,iw 3,iw 4,iw 5,nW 0 (iw 2)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma af1 : a5 (lz 0) (mz 0) gq 13 11 2 0xb56d9b5294b62b5a5295adeb7ad293a52b4ad2b5b6315ada98ad2b49d2739ce93ad2d4b5af4a4e76b5294a4a7294e5594a718ce51 [iw 0,iw 1,iw 3,iw 4,iw 5,nW 0 (iw 2),aW (iw 4) (nW 0 (iw 2))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma af2 : a5 (lz 0) (mz 0) gq 13 11 2 0xbdef6bd6b7a5ab4aca76bd2d7a52b4ad2d7c5318a5ad5a5296ad672ada939ce75946d7a5af1a5274a4e729d293ace938c6749c651 [iw 0,iw 1,iw 2,oW (iw 4) (nW 0 (iw 3)),iw 4,iw 5,nW 0 (iw 3)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma af3 : a5 (lz 0) (mz 0) gq 13 11 2 0xb5ed7b5a97a5ed4a4a55bd6b7ad2d5a52b7c5718a5ef6a56b7b5272a5ab4a4e759cad7adaf2a4e94ace5295274ad294842749ca51 [iw 0,iw 1,iw 2,iw 3,nW 0 (iw 4),aW (iw 3) (nW 0 (iw 4)),iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma af4 : a5 (lz 0) (mz 0) gq 13 11 2 0xad2b6adaf7b5ed6bceb7ad2b5ada95bd717b52d8b5eb4a4eb7b5e93b5ab4a56b59ca77adab2a5a969d6b3ad2b4ad2949ce749ca51 [iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 3) (nW 0 (iw 0))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma af5 : a5 (lz 0) (mz 0) gq 13 11 2 0xb5318bd6b4bda97a5695a5ef6a56b4ad6b4b56b5b5b14bd677a52d49ce749ceb2a4ed5b52f49d297b5ab5a46b39ca349ce7284e31 [iw 0,iw 1,iw 3,iw 4,oW (iw 5) (nW 0 (iw 2)),iw 5,nW 0 (iw 2)]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yg : a5 (lz 0) (mz 0) gq 13 11 2 0xc5717c5294b5e96aceb7ad6f7a5293a52b4ad2b5b5ef4b5677a5693a52739ceb39cad4adaf2a4e76ad6b3acab294a549ce718ca51 [iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,aW (iw 3) (nW 0 (iw 2))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yh : a5 (lz 0) (mz 0) gq 13 11 2 0xb56d9b5294b62b5a5295adeb7ad293a52b4ad2b5b6315ada98ad2b49d2739ce93ad2d4b5af4a4e76b5294a4a7294e5594a718ce51 [iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,aW (iw 4) (nW 0 (iw 2))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yi : a5 (lz 0) (mz 0) gq 13 11 2 0xad717b5ad4bd6b7ad674adef5adad5b5ab4bdab5ad715bd296a56d3a4e759d2929cad6b4ef4956b7b5ab59cab4a4e539ce738ce11 [iw 0,iw 1,iw 2,iw 3,nW 0 (iw 5),aW (iw 2) (nW 0 (iw 5)),iw 4]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yj : a5 (lz 0) (mz 0) gq 13 11 2 0xad717b5ad4bd6b7ad674adef5adad5b5ab4bdab5ad715bd296a56d3a4e759d2929cad6b4ef4956b7b5ab59cab4a4e539ce738ce11 [iw 0,iw 1,iw 2,iw 3,aW (iw 2) (nW 0 (iw 5)),iw 4,iw 5]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yk : a5 (lz 0) (mz 0) gq 13 11 2 0xc5717c5294b5e96aceb7ad6f7a5293a52b4ad2b5b5ef4b5677a5693a52739ceb39cad4adaf2a4e76ad6b3acab294a549ce718ca51 [iw 0,iw 1,iw 3,iw 4,iw 5,nW 0 (iw 2),aW (iw 3) (nW 0 (iw 2))]=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yl : a5 (lz 0) (mz 0) gq 13 11 2 0xbdef6bd6b7a5ab4aca76bd2d7a52b4ad2d7c5318a5ad5a5296ad672ada939ce75946d7a5af1a5274a4e729d293ace938c6749c651 [iw 0,iw 1,iw 2,iw 3,oW (iw 4) (nW 0 (iw 3)),iw 4,iw 5]=false:=by decide +kernel
def ly : List (ℕ × ℕ × ℕ × List W):=[(11,2,0xad2b6aded7b62f5b5295ad695bdab6b5af7b56d8b62d5a52d8bdab4a5ad6b5295ad277b5ab4a56d6a5294a5275ad69594a749ce51,[iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 4) (nW 0 (iw 0))]),(11,2,0xad2b6aded7b62f5b5295ad695bdab6b5af7b56d8b62d5a52d8bdab4a5ad6b5295ad277b5ab4a56d6a5294a5275ad69594a749ce51,[iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,aW (iw 4) (nW 0 (iw 0))]),(11,2,0xad6b7adeb7ae2f4ace74b5a96bd6d6ad6d7bdaf8ae2f6a56d8bd6939dad6b4e75ad297b5ad4a52d5ace739d255ad6958c6749ce51,[oW (iw 0) (nW 0 (iw 4)),iw 0,iw 1,iw 2,iw 3,nW 0 (iw 4),iw 5]),(11,2,0xad6b7adeb7ae2f4ace74b5a96bd6d6ad6d7bdaf8ae2f6a56d8bd6939dad6b4e75ad297b5ad4a52d5ace739d255ad6958c6749ce51,[oW (iw 0) (nW 0 (iw 4)),iw 0,iw 1,iw 2,iw 3,iw 4,iw 5]),(11,2,0xb56d6b56f7adab5bd2b7a5294b5694bdb17ad2b8adab4a4e96adeb4b5a95ad295a4e97a5a93a5ab59d2b4ad2b3ace939ce749c651,[iw 1,iw 2,oW (iw 3) (nW 0 (iw 0)),iw 3,iw 4,iw 5,nW 0 (iw 0)]),(11,2,0xb52d7b56b5be2d7b56b7a5294b5694ad6d5ad2b6be2b4a4eb8b5ad5ad694a56d4ad295b5a94a52979dab5aceb39d2759ce7294e51,[iw 1,oW (iw 2) (nW 0 (iw 0)),iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0)]),(11,2,0xad6b7adeb7ae2f6ace76a5294bd696ad6d7ad2b8ae2b4a4ed8bd693adad6b56b5ad297b5a94a52d59d6739d295ad6958c6749ce51,[iw 1,iw 2,iw 3,oW (iw 4) (nW 0 (iw 0)),iw 4,iw 5,nW 0 (iw 0)]),(11,2,0xb56d6b56f7adab5bd2b7a5294b5694bdb17ad2b8adab4a4e96adeb4b5a95ad295a4e97a5a93a5ab59d2b4ad2b3ace939ce749c651,[iw 0,iw 1,iw 2,oW (iw 3) (nW 0 (iw 0)),iw 3,iw 4,iw 5]),(11,2,0xbd2f8bd294be2b7ad6b7a56b5ad293a52b4ad2b5be2d4ad298ad6d5a52739d2d3ad2b4b5ab4a4e77a5ab5acab294e559ce718ce51,[iw 0,iw 1,iw 3,iw 4,iw 5,nW 0 (iw 2),aW (iw 0) (nW 0 (iw 2))]),(11,2,0xb52d7b56b5be2d7b56b7a5294b5694ad6d5ad2b6be2b4a4eb8b5ad5ad694a56d4ad295b5a94a52979dab5aceb39d2759ce7294e51,[iw 0,iw 1,oW (iw 2) (nW 0 (iw 0)),iw 2,iw 3,iw 4,iw 5]),(11,2,0xa4e95a5ed7b62f5b5295a5274bda96b5af7ad2b8b62b49ced8bdab4a5ad6b5295ad257b5a94a56d69d294a5275ad69594a749ce51,[iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 4) (nW 0 (iw 0))]),(11,2,0xa52b5a5ef7be2f7bd6b7a5294bde95b5f16ad2b7bdeb4a4eb7bdab5b5ad5b5ad4a5277b5a94a5ad79da95ad2b5a56759ce549ce51,[iw 0,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 1) (nW 0 (iw 0))]),(11,2,0xad6d6adef5bdaf7bd695a5294bde96bdef5ad2b7b5ab4a4ed7b5ed4b56b6adab4a4e97b52949dad79dab5a52b5ad6949ce749ce31,[iw 1,iw 2,iw 3,iw 4,oW (iw 5) (nW 0 (iw 0)),iw 5,nW 0 (iw 0)]),(11,2,0xbd2f8bd294be2b7ad6b7a56b5ad293a52b4ad2b5be2d4ad298ad6d5a52739d2d3ad2b4b5ab4a4e77a5ab5acab294e559ce718ce51,[iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,aW (iw 0) (nW 0 (iw 2))]),(11,2,0xad6d6adef7be2f7bd6b7ad6b5bdeb5b5f16b56d7bded5ad2b7bdab5b5ad5b5ad4a5297b5ab4a5ad7a5a95ad2b5a56759ce549ce51,[iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 1) (nW 0 (iw 0))]),(11,2,0xa5296a5eb7ae2f6ace769ce73bd676ad6d7a4e98ae2939cad8bd693adad6b56b5ad277b5a74a52d5956739d295ad6958c6749ce51,[iw 0,iw 1,iw 2,iw 3,oW (iw 4) (nW 0 (iw 0)),iw 4,iw 5,nW 0 (iw 0)]),(11,2,0xad6d6adef5bdaf7bd695a5294bde96bdef5ad2b7b5ab4a4ed7b5ed4b56b6adab4a4e97b52949dad79dab5a52b5ad6949ce749ce31,[iw 0,iw 1,iw 2,iw 3,iw 4,oW (iw 5) (nW 0 (iw 0)),iw 5]),(11,2,0xad2b6adad6be2b7ad6b7a56b5ada95b5af6ad2b7be2d4ad298ad6d5a52b5ad2d3ad276b5ab4a56b7a5ab5acab4a4e559ce738ce51,[iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 2) (nW 0 (iw 0))]),(11,2,0xa4e95a5ad6be2b7ad6b79d294ada75b5af6a4e97be2b3a4e98ad6d5a52b5ad2d3ad256b5a94a56b79dab5acab4a4e559ce738ce51,[iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 2) (nW 0 (iw 0))]),(11,2,0xad6b7adeb7ae2f6ace76a5294bd696ad6d7ad2b8ae2b4a4ed8bd693adad6b56b5ad297b5a94a52d59d6739d295ad6958c6749ce51,[iw 0,iw 1,iw 2,iw 3,oW (iw 4) (nW 0 (iw 0)),iw 4,iw 5]),(11,2,0xad6d6adef7be2f7bd6b7ad6b5bdeb5b5f16b56d7bded5ad2b7bdab5b5ad5b5ad4a5297b5ab4a5ad7a5a95ad2b5a56759ce549ce51,[iw 0,iw 2,iw 3,iw 4,iw 5,aW (iw 1) (nW 0 (iw 0))]),(11,2,0xad2b5ad6f7adab5bd2b79ce73b5674bdb17a4e98ada939ca96adeb4b5a95ad295a4e77a5a73a5ab5952b4ad2b3ace939ce749c651,[iw 0,iw 1,iw 2,oW (iw 3) (nW 0 (iw 0)),iw 3,iw 4,iw 5,nW 0 (iw 0)]),(11,2,0xadaf7b5ef5bdaf7bd675bdef5bdef5b5ed5bded6adaf7bd2b6adab3b5295a5a939cab7b52f495ad7b5a959d2b5a56739ce549ce11,[iw 0,iw 2,iw 3,nW 0 (iw 5),aW (iw 1) (nW 0 (iw 5)),iw 4]),(11,2,0xc5318c52b5ada95a52b7a5af7a5293ad2d5b52d6adad4ad276a52b49ce739ce92a4ed5a5af3a5275a52b4ac6b29ca339ce7284651,[iw 0,iw 1,oW (iw 3) (nW 0 (iw 2)),iw 3,iw 4,iw 5,nW 0 (iw 2)]),(11,2,0xbdaf6bd2f7a5694bceb7ad2b5ad293bd717b52d8a56b4a4e75a5e93b5a74a4e759cab79dab2a5a949ceb3ad2b2aca929ce749c251,[iw 0,iw 1,iw 2,iw 4,iw 5,nW 0 (iw 3),aW (iw 0) (nW 0 (iw 3))]),(11,2,0xadaf6adef4bd6f7bd674ad6b4bdeb6bded4b56b6ad6d5aced6aded3b5296a5a939cab7b4eb495ad7a5ab59d2b5ad6939ce749ce11,[iw 0,iw 1,iw 2,iw 3,aW (iw 0) (nW 0 (iw 5)),iw 4,iw 5]),(11,2,0xbdaf6bd2f7a5694bceb7ad2b5ad293bd717b52d8a56b4a4e75a5e93b5a74a4e759cab79dab2a5a949ceb3ad2b2aca929ce749c251,[iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,aW (iw 0) (nW 0 (iw 3))]),(11,2,0xaded7aded4b56f5b5254bdeb5bdaf6b5ab4c5ed6a5717ad2d6adab2a5296a52739cad7b4ef4956d6b529495275ad69394a749ce11,[iw 0,iw 1,iw 2,iw 3,nW 0 (iw 5),iw 4,aW (iw 4) (nW 0 (iw 5))]),(11,2,0xadaf6adef4bd6f7bd674ad6b4bdeb6bded4b56b6ad6d5aced6aded3b5296a5a939cab7b4eb495ad7a5ab59d2b5ad6939ce749ce11,[iw 0,iw 1,iw 2,iw 3,nW 0 (iw 5),aW (iw 0) (nW 0 (iw 5)),iw 4]),(11,2,0xaceb6ad6b5be2d7b56b79ce73b5674ad6d5a4e96be2939cab8b5ad5ad694a56d4ad275b5a74a529795ab5aceb39d2759ce7294e51,[iw 0,iw 1,oW (iw 2) (nW 0 (iw 0)),iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0)]),(11,2,0xad2b6adad6be2b7ad6b7a56b5ada95b5af6ad2b7be2d4ad298ad6d5a52b5ad2d3ad276b5ab4a56b7a5ab5acab4a4e559ce738ce51,[iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,aW (iw 2) (nW 0 (iw 0))]),(11,2,0xadab9ad695ae2d4a4e74b5e97b52b4a52b5b56d6ae316a5ab8b52939d694a4e74ad2d5b5af4a4e95b4e739ce539d2758c67294e51,[iw 0,iw 1,oW (iw 2) (nW 0 (iw 4)),iw 2,iw 3,nW 0 (iw 4),iw 5]),(11,2,0xc52d9c5294b5e96a5296a5ad6a5293a52b4ad2b5bdad5bda76ad2959ce739d2d29ce94ad6d39ce77b5a75ac69294e3594e318ce50,[iw 0,iw 1,iw 3,iw 4,iw 5,nW 0 (iw 2),aW (iw 1) (nW 0 (iw 2))]),(11,2,0xadab8ade97a62f5a4a55ad695bd2b6a52b7b56d8a62d5a52d8bd272a5ad6b5295ad2b7b5ab4a4ed4a525295275ad695842749ce51,[iw 0,iw 1,iw 2,iw 3,nW 0 (iw 4),aW (iw 0) (nW 0 (iw 4)),iw 5]),(11,2,0xadaf7b5ef5bdaf7bd675bdef5bdef5b5ed5bded6adaf7bd2b6adab3b5295a5a939cab7b52f495ad7b5a959d2b5a56739ce549ce11,[iw 0,iw 2,iw 3,aW (iw 1) (nW 0 (iw 5)),iw 4,iw 5]),(11,2,0xc5b16c52b5ada95b4ab7b52f7a5293ad2d5b52d6adad4ad276a5a72ad6739ce94946d5a5af1a5275a52b2aceb29ca739ce7294651,[iw 0,iw 1,oW (iw 2) (nW 0 (iw 3)),iw 2,iw 4,iw 5,nW 0 (iw 3)]),(11,2,0xadeb8adeb5adaf4ace54bde96bd6f6ad6b5c5ef7a5b17a56d7b56929d6b6ace74a4ed7b52f49d2d5b4e7395255ad6948c6749ce31,[iw 0,iw 1,iw 2,iw 3,oW (iw 5) (nW 0 (iw 4)),nW 0 (iw 4),iw 5]),(11,2,0xadab9ad695ae2d4a4e74b5e97b52b4a52b5b56d6ae316a5ab8b52939d694a4e74ad2d5b5af4a4e95b4e739ce539d2758c67294e51,[iw 0,iw 1,oW (iw 2) (nW 0 (iw 4)),iw 2,iw 3,iw 4,iw 5]),(11,2,0xb52d7b56b5be297a56b7a5ad6a5694ad6d5ad2b6be2f4b5678a52d59ce94a4ed2ad295b5ad4a5297adab5ac6b39ca359ce7284e51,[oW (iw 0) (nW 0 (iw 2)),iw 0,iw 1,iw 3,iw 4,iw 5,nW 0 (iw 2)]),(11,2,0xb56d9b5294b62b5a5295adeb7ad293a52b4ad2b5b6315ada98ad2b49d2739ce93ad2d4b5af4a4e76b5294a4a7294e5594a718ce51,[iw 0,iw 1,iw 3,iw 4,iw 5,nW 0 (iw 2),aW (iw 4) (nW 0 (iw 2))]),(11,2,0xbdef6bd6b7a5ab4aca76bd2d7a52b4ad2d7c5318a5ad5a5296ad672ada939ce75946d7a5af1a5274a4e729d293ace938c6749c651,[iw 0,iw 1,iw 2,oW (iw 4) (nW 0 (iw 3)),iw 4,iw 5,nW 0 (iw 3)]),(11,2,0xb5ed7b5a97a5ed4a4a55bd6b7ad2d5a52b7c5718a5ef6a56b7b5272a5ab4a4e759cad7adaf2a4e94ace5295274ad294842749ca51,[iw 0,iw 1,iw 2,iw 3,nW 0 (iw 4),aW (iw 3) (nW 0 (iw 4)),iw 5]),(11,2,0xad2b6adaf7b5ed6bceb7ad2b5ada95bd717b52d8b5eb4a4eb7b5e93b5ab4a56b59ca77adab2a5a969d6b3ad2b4ad2949ce749ca51,[iw 1,iw 2,iw 3,iw 4,iw 5,nW 0 (iw 0),aW (iw 3) (nW 0 (iw 0))]),(11,2,0xb5318bd6b4bda97a5695a5ef6a56b4ad6b4b56b5b5b14bd677a52d49ce749ceb2a4ed5b52f49d297b5ab5a46b39ca349ce7284e31,[iw 0,iw 1,iw 3,iw 4,oW (iw 5) (nW 0 (iw 2)),iw 5,nW 0 (iw 2)]),(11,2,0xc5717c5294b5e96aceb7ad6f7a5293a52b4ad2b5b5ef4b5677a5693a52739ceb39cad4adaf2a4e76ad6b3acab294a549ce718ca51,[iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,aW (iw 3) (nW 0 (iw 2))]),(11,2,0xb56d9b5294b62b5a5295adeb7ad293a52b4ad2b5b6315ada98ad2b49d2739ce93ad2d4b5af4a4e76b5294a4a7294e5594a718ce51,[iw 0,iw 1,iw 2,iw 3,iw 4,iw 5,aW (iw 4) (nW 0 (iw 2))]),(11,2,0xad717b5ad4bd6b7ad674adef5adad5b5ab4bdab5ad715bd296a56d3a4e759d2929cad6b4ef4956b7b5ab59cab4a4e539ce738ce11,[iw 0,iw 1,iw 2,iw 3,nW 0 (iw 5),aW (iw 2) (nW 0 (iw 5)),iw 4]),(11,2,0xad717b5ad4bd6b7ad674adef5adad5b5ab4bdab5ad715bd296a56d3a4e759d2929cad6b4ef4956b7b5ab59cab4a4e539ce738ce11,[iw 0,iw 1,iw 2,iw 3,aW (iw 2) (nW 0 (iw 5)),iw 4,iw 5]),(11,2,0xc5717c5294b5e96aceb7ad6f7a5293a52b4ad2b5b5ef4b5677a5693a52739ceb39cad4adaf2a4e76ad6b3acab294a549ce718ca51,[iw 0,iw 1,iw 3,iw 4,iw 5,nW 0 (iw 2),aW (iw 3) (nW 0 (iw 2))]),(11,2,0xbdef6bd6b7a5ab4aca76bd2d7a52b4ad2d7c5318a5ad5a5296ad672ada939ce75946d7a5af1a5274a4e729d293ace938c6749c651,[iw 0,iw 1,iw 2,iw 3,oW (iw 4) (nW 0 (iw 3)),iw 4,iw 5])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uv : ∀ s∈ly,a5 (lz 0) (mz 0) gq 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[ly,A6,B1,B5,D8] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · decide +kernel
 · exact ac1
 · exact ac2
 · exact ac3
 · exact ac4
 · exact ac5
 · exact ac6
 · exact ac7
 · exact ac8
 · exact ac9
 · exact ad0
 · exact ad1
 · exact ad2
 · exact ad3
 · exact ad4
 · exact ad5
 · exact ad6
 · exact ad7
 · exact ad8
 · exact ad9
 · exact ae0
 · exact ae1
 · exact ae2
 · exact ae3
 · exact ae4
 · exact ae5
 · exact ae6
 · exact ae7
 · exact ae8
 · exact ae9
 · exact af0
 · exact af1
 · exact af2
 · exact af3
 · exact af4
 · exact af5
 · exact yg
 · exact yh
 · exact yi
 · exact yj
 · exact yk
 · exact yl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nt : chk [] (pr cut3 0) 0 13 3 0x0 1=false:=by rw[<-b6,<-f4 (F:=a5 (lz 0) (mz 0) gq 13) uv];decide +kernel
def yx : List (ℕ × ℕ):=[(0x180ff1a3,0),(0x800,0),(0x40,0),(0x100000,0),(0x2000018,0),(0x4000200,0),(0x1200000,0),(0x800400,0),(0x400004,0),(0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pl : mFull yx=true:=by decide +kernel
lemma qx : ∀ p∈yx,chk [] (pr cut3 0) 0 13 3 p.1 p.2=false:=by
 intro p hp;simp only[yx,A6,B1,B5,D8] at hp
 rcases hp with h|h|h|h|h|h|h|h|h|h
 · subst h;exact ng
 · subst h;exact nh
 · subst h;exact ni
 · subst h;exact nj
 · subst h;exact nm
 · subst h;exact nn
 · subst h;exact np
 · subst h;exact nq
 · subst h;exact ns
 · subst h;exact nt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nu : chk [] (pr cut3 0) 0 13 4 0x1fffffff 0=false:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nv : chk [] (pr cut3 0) 0 13 4 0x0 1=false:=by decide +kernel
def yy : List (ℕ × ℕ):=[(0x1fffffff,0),(0x0,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pm : mFull yy=true:=by decide +kernel
lemma qy : ∀ p∈yy,chk [] (pr cut3 0) 0 13 4 p.1 p.2=false:=by
 intro p hp;simp only[yy,A6,B1,B5,D8] at hp
 rcases hp with h|h
 · subst h;exact nu
 · subst h;exact nv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nw : chk [] (pr cut3 0) 0 13 5 0x1fffffff 1=false:=by decide +kernel
def yz : List (ℕ × ℕ):=[(0x1fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pn : mFull yz=true:=by decide +kernel
lemma qz : ∀ p∈yz,chk [] (pr cut3 0) 0 13 5 p.1 p.2=false:=by intro p hp;simp only[yz,A6,B1,B5,D8] at hp;subst hp;exact nw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nz : chk [] (pr cut3 0) 0 13 6 0x1fffffff 1=false:=by decide +kernel
def zd : List (ℕ × ℕ):=[(0x1fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ps : mFull zd=true:=by decide +kernel
lemma ra : ∀ p∈zd,chk [] (pr cut3 0) 0 13 6 p.1 p.2=false:=by intro p hp;simp only[zd,A6,B1,B5,D8] at hp;subst hp;exact nz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pd : chk [] (pr cut3 0) 0 13 7 0x1fffffff 1=false:=by decide +kernel
def ze : List (ℕ × ℕ):=[(0x1fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pt : mFull ze=true:=by decide +kernel
lemma rb : ∀ p∈ze,chk [] (pr cut3 0) 0 13 7 p.1 p.2=false:=by intro p hp;simp only[ze,A6,B1,B5,D8] at hp;subst hp;exact pd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pe : chk [] (pr cut3 0) 0 13 8 0x1fffffff 1=false:=by decide +kernel
def zf : List (ℕ × ℕ):=[(0x1fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pu : mFull zf=true:=by decide +kernel
lemma rc : ∀ p∈zf,chk [] (pr cut3 0) 0 13 8 p.1 p.2=false:=by intro p hp;simp only[zf,A6,B1,B5,D8] at hp;subst hp;exact pe
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pf : chk [] (pr cut3 0) 0 13 9 0x1fffffff 1=false:=by decide +kernel
def zg : List (ℕ × ℕ):=[(0x1fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma pv : mFull zg=true:=by decide +kernel
lemma re : ∀ p∈zg,chk [] (pr cut3 0) 0 13 9 p.1 p.2=false:=by intro p hp;simp only[zg,A6,B1,B5,D8] at hp;subst hp;exact pf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jn : chk [] (pr cut3 0) 0 13 10 0x1fffffff 1=false:=by decide +kernel
def ud : List (ℕ × ℕ):=[(0x1fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jy : mFull ud=true:=by decide +kernel
lemma mj : ∀ p∈ud,chk [] (pr cut3 0) 0 13 10 p.1 p.2=false:=by intro p hp;simp only[ud,A6,B1,B5,D8] at hp;subst hp;exact jn
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jp : chk [] (pr cut3 0) 0 13 11 0x1fffffff 1=false:=by decide +kernel
def ue : List (ℕ × ℕ):=[(0x1fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jz : mFull ue=true:=by decide +kernel
lemma ml : ∀ p∈ue,chk [] (pr cut3 0) 0 13 11 p.1 p.2=false:=by intro p hp;simp only[ue,A6,B1,B5,D8] at hp;subst hp;exact jp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jq : chk [] (pr cut3 0) 0 13 12 0x1fffffff 1=false:=by decide +kernel
def uf : List (ℕ × ℕ):=[(0x1fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kd : mFull uf=true:=by decide +kernel
lemma mm : ∀ p∈uf,chk [] (pr cut3 0) 0 13 12 p.1 p.2=false:=by intro p hp;simp only[uf,A6,B1,B5,D8] at hp;subst hp;exact jq
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jr : chk [] (pr cut3 0) 0 13 13 0x1fffffff 1=false:=by decide +kernel
def ug : List (ℕ × ℕ):=[(0x1fffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ke : mFull ug=true:=by decide +kernel
lemma mn : ∀ p∈ug,chk [] (pr cut3 0) 0 13 13 p.1 p.2=false:=by intro p hp;simp only[ug,A6,B1,B5,D8] at hp;subst hp;exact jr
lemma rootAll : ∀ t≤ 13,2≤ t->(∃ e∈(pr cut3 0),14≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk [] (pr cut3 0) 0 13 t p.1 p.2=false:=by
 intro t ht h2
 interval_cases t
 · exact A2 ⟨yw,pg,qw⟩
 · exact A2 ⟨yx,pl,qx⟩
 · exact A2 ⟨yy,pm,qy⟩
 · exact A2 ⟨yz,pn,qz⟩
 · exact A2 ⟨zd,ps,ra⟩
 · exact A2 ⟨ze,pt,rb⟩
 · exact A2 ⟨zf,pu,rc⟩
 · exact A2 ⟨zg,pv,re⟩
 · exact A2 ⟨ud,jy,mj⟩
 · exact A2 ⟨ue,jz,ml⟩
 · exact A2 ⟨uf,kd,mm⟩
 · exact A2 ⟨ug,ke,mn⟩
def CH : List ℕ:=[0,2,3,43]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chM : CH.all (λ r=>(mz 0).testBit r)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chW : (p8 []).all (λ w=>l5 (w&&&mz 0) CH)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chD : i9 (tz 0) CH=2:=by decide +kernel
theorem ul : ∀ k t (S:I ℕ),(S:Set ℕ)⊆C (mz 0) (WZ [] 0)->Live Z0 (mz 0) (tz 0) k t S->2≤ t:=by
 intro k t S hS hl;have hm:∀ r∈CH,(mz 0).testBit r=true:=λ r hr=>E5.1 chM r hr
 have h:=ic hl CH hm (by
  intro x hx
  rcases hS hx with ⟨w,hw,rfl⟩|hc
  · exact E5.1 chW w hw
  · rcases hc with eq|eq
    · change x=0 at eq;subst eq;exact l6 0 false CH (λ r _=>H7 r)
    · rw[show x=mz 0 from eq]
      exact l6 (mz 0) true CH hm)
 rw[chD] at h
 rcases t with _|_|t
 · simp at h
 · simp at h
 · omega
theorem iroot : ∀ q< 14,¬ SolB (mz 0) (tz 0) q 13 (C (mz 0) (WZ [] 0)) :=
 xf rootOk (by decide) (λ e he=>(bounds_all e (F5 he)).toB) ul rootAll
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
lemma y4 {S:Set ℕ}{w:Y ℕ}(e:∀ x∈w,x∈S)(d:0∈S)(i:ℕ):w.getD i 0∈S:=by
 rw[List.getD_eq_getElem?_getD]
 by_cases h:i< w.length
 · rw[List.getElem?_eq_getElem h];exact e _ (List.getElem_mem h)
 · rw[List.getElem?_eq_none (by omega)];exact d
lemma wi {w:Y ℕ}(d:∀ x∈w,x&&&m=x)(g:Gate):gv m w g&&&m=gv m w g:=by
 have rd:∀ i,w.getD i 0&&&m=w.getD i 0:=λ i=>y4 (S:={x|x&&&m=x}) d (by simp) i;unfold gv
 split
 · simp
 · exact rd _
 · rw[E9,rd]
 · simp
 · exact rd _
 · rw[Nat.and_or_distrib_right,rd,rd]
 · simp
 · rw[t8 (H6 m),rd]
 · simp
lemma we {d:Y Gate}:∀ {w:Y ℕ},(∀ x∈w,x&&&m=x)->∀ x∈ex m d w,x&&&m=x:=by
 induction d with
 | nil=>intro w hw;exact hw
 | cons g d ih =>
  intro w hw;refine ih (w:=w++[gv m w g]) λ x hx=>?_;simp only[C3,B1] at hx
  rcases hx with hx|rfl
  · exact hw x hx
  · exact wi m hw g
lemma gr (w:Y ℕ)(b i:ℕ):(w.map (λ x=>x.testBit b)).getD i false=(w.getD i 0).testBit b:=by
 rw[List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
 cases w[i]?<;>simp
lemma wh {b:ℕ}(hb:m.testBit b=true)(w:Y ℕ)(g:Gate)(hg:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) : (gv m w g).testBit b=g.op.eval (g.inputs.map λ i=>(w.map (λ x=>x.testBit b)).getD i false):=by
 have e1:∀ l,GateOp.and.eval l=l.all id:=λ_=>rfl;have e2:∀ l,GateOp.or.eval l=l.any id:=λ_=>rfl;have e3:∀ l,GateOp.not.eval l=!(l.headD false):=λ_=>rfl;obtain⟨o,l⟩:=g;obtain⟨e,d⟩:=hg;simp only[gr];simp only[D9,Set.mem_singleton_iff] at e;simp only at d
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
lemma wd {b:ℕ}(hb:m.testBit b=true)(d:Y Gate):∀ (w:Y ℕ), (∀ g∈d,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> (ex m d w).map (λ x=>x.testBit b) = d.foldl (λ w g=>w++[g.op.eval (g.inputs.map λ i=>w.getD i false)]) (w.map (λ x=>x.testBit b)):=by
 induction d with
 | nil=>intro w _;rfl
 | cons g d ih =>intro w hg;rw[List.foldl_cons,<-wh m hb w g (hg g G7)];have:=ih (w++[gv m w g]) (λ x hx=>hg x (D3 _ hx));rw[J4] at this;exact this
def zj : GateOp->Bool
 | .not=>true
 | _=>false
def nN (gs:List Gate):ℕ:=(gs.filter λ g=>zj g.op).length
lemma yc (D:Circuit):nN D.gates=PEqualNP.NotBracket.notCount D:=by unfold nN PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _;cases g.op<;>rfl
lemma ex_solB {T:ℕ}(f:Y Gate):∀ (w:Y ℕ) (S:Set ℕ) (u:ℕ),(∀ x∈w,x∈S)->0∈S->m∈S -> (∀ g∈f,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> nN f≤ u -> (∃ i,(ex m f w).getD i 0=T)->SolB m T f.length u S:=by
 induction f with
 | nil =>rintro w S u hw h0 _ _ _ ⟨i,rfl⟩;exact .done (y4 hw h0 i)
 | cons g f ih =>
  intro w S u hw h0 hm hg hu hT;have n:=λ x hx=>hg x (D3 _ hx);have rd:=λ i=>y4 hw h0 i
  have k:nN f≤ u :=le_trans (((List.sublist_cons_self g f).filter (λ g=>zj g.op)).length_le) hu
  have e:gv m w g∈S->SolB m T (g :: f).length u S:=λ h =>
   (ih (w++[gv m w g]) S u (λ x hx=>by
    simp only[C3,B1] at hx
    rcases hx with hx|rfl
    · exact hw x hx
    · exact h) h0 hm n k hT).mono (by simp) le_rfl J2
  have go:∀ u',nN f≤ u' ->
    SolB m T f.length u' (insert (gv m w g) S):=λ u' hu2=>ih (w++[gv m w g]) _ u' (λ x hx=>by
    simp only[C3,B1] at hx
    rcases hx with hx|rfl
    · exact A2 (hw x hx)
    · exact A3 rfl) (A2 h0) (A2 hm) n hu2 hT
  obtain⟨z,h1⟩:=hg g G7;obtain⟨o,l⟩:=g;simp only[D9,Set.mem_singleton_iff] at z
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
     have h2:nN f+1≤ u:=by simpa[nN,C9,zj] using hu
     obtain⟨v,rfl⟩:∃ v,u=v+1:=⟨u - 1,by omega⟩;exact .un (rd i) (go v (by omega))
end circuit
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yb : mz 0< 2 ^ (2*NN):=by decide +kernel
def uz (r:ℕ):Fin 6->Bool:=λ i=>r.testBit i.val
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uy : (List.range (2*NN)).all (λ k=>!(mz 0).testBit k || (List.range 64).any λ r => (rawP.map (λ x=>x.testBit k) == List.ofFn (uz r)) && (TG.testBit k == Nat.testBit 9263764314482523067 (PEqualNP.MetaComplexity.tableIndex (uz r))))=true:=by decide +kernel
theorem wv (gates:Y Gate)(o:ℕ)(hD:FanInTwo ⟨gates,o⟩)(hf:∀ y:Fin 6->J,Circuit.eval ⟨gates,o⟩ (List.ofFn y)=Nat.testBit 9263764314482523067 (PEqualNP.MetaComplexity.tableIndex y)) : (ex (mz 0) gates (rawP.map (·&&&mz 0))).getD o 0=tz 0:=by
 have d:∀ x∈rawP.map (·&&&mz 0),x&&&mz 0=x:=by intro x hx;simp only[D2] at hx;obtain⟨w,_,rfl⟩:=hx;rw[E9,H6]
 have n:∀ x∈ex (mz 0) gates (rawP.map (·&&&mz 0)),x&&&mz 0=x:=we (mz 0) d;have h:=y4 (S:={x|x&&&mz 0=x}) n (by simp) o;apply A7;intro k;have e1:=congrArg (λ x=>x.testBit k) h;simp only[A5] at e1;rw[<-e1];have u:(tz 0).testBit k=(TG.testBit k&&(mz 0).testBit k):=by simp only[tz,nl,A5]
 rw[u]
 cases hk:(mz 0).testBit k with
 | false=>simp only[Bool.and_false]
 | true =>
  simp only[H0]
  have f:k< 2*NN:=by
   by_contra hge
   have v:(mz 0).testBit k=false :=K1 (lt_of_lt_of_le yb (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
   rw[v] at hk;exact Bool.noConfusion hk
  have hm:=E5.1 uy k (List.mem_range.2 f);simp only[hk,J8,Bool.false_or,J9,A8,beq_iff_eq] at hm;obtain⟨r,_,j,z⟩:=hm
  have e:(rawP.map (·&&&mz 0)).map (λ x=>x.testBit k)=List.ofFn (uz r):=by rw[<-j];simp only[List.map_map,Function.comp_def,A5,hk,H0]
  rw[<-gr,wd (mz 0) hk gates _ hD,e,z];exact hf (uz r)
theorem bridgeB (D:Circuit)(d:FanInTwo D)(u:ℕ)(f:PEqualNP.NotBracket.notCount D≤ u)(e:∀ y:Fin 6->J,D.eval (List.ofFn y)=Nat.testBit 9263764314482523067 (PEqualNP.MetaComplexity.tableIndex y)) : SolB (mz 0) (tz 0) D.size u (C (mz 0) (WZ [] 0)):=by
 obtain⟨gates,o⟩:=D
 exact ex_solB (mz 0) gates (rawP.map (·&&&mz 0)) (C (mz 0) (WZ [] 0)) u
  (λ x hx=>by
   simp only[D2] at hx;obtain⟨w,hw,rfl⟩:=hx
   exact A3 ⟨w,by simp[p8,hw],rfl⟩)
  (A2 (Set.mem_insert _ _)) (A2 (Set.mem_insert_of_mem _ rfl)) d
  (by rw[show nN gates=PEqualNP.NotBracket.notCount ⟨gates,o⟩ from yc ⟨gates,o⟩];exact f) ⟨o,wv gates o d e⟩
theorem ncount_le (D:Circuit):PEqualNP.NotBracket.notCount D≤ D.size :=
 List.length_filter_le _ _
section sixin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def lb : (Fin 6->Bool)->Bool:=λ x=>(9263764314482523067:ℕ).testBit (tableIndex x)
def witness : Circuit := ⟨[⟨.or,[2,3]⟩,⟨.or,[0,5]⟩,⟨.and,[4,6]⟩,⟨.or,[8,1]⟩,⟨.and,[6,5]⟩,⟨.and,[3,8]⟩,⟨.not,[9]⟩,⟨.or,[11,7]⟩,⟨.not,[10]⟩,⟨.and,[2,1]⟩,⟨.and,[0,15]⟩,⟨.or,[16,14]⟩,⟨.or,[12,13]⟩,⟨.and,[18,17]⟩],19⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem fy : ∀ x:Fin 6->Bool,witness.eval (List.ofFn x)=lb x:=by decide +kernel
theorem upper : HasCircuitSize 6 lb 14 :=
 ⟨witness,by simp[FanInTwo,witness],by decide,fy⟩
theorem lower (s:ℕ)(h:HasCircuitSize 6 lb s):14≤ s:=by by_contra hlt;obtain⟨C,e,size,d⟩:=h;exact iroot C.size (by omega) ((bridgeB C e C.size (ncount_le C) (λ y=>d y)).mono le_rfl (by omega) J2)
end sixin
end PEqualNP.Outside.V_meta_127460__k14
theorem PEqualNP.Outside.V_meta_127460__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9263764314482523067 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9263764314482523067 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127460__k14.upper, PEqualNP.Outside.V_meta_127460__k14.lower⟩
