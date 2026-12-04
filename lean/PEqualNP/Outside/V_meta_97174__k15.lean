import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_97174__k15
abbrev I:=Finset
abbrev J:=Bool
abbrev Y:=List
abbrev A1:=@Finset.card_insert_of_notMem
abbrev A2:=@Nat.testBit_and
abbrev A3:=@Or.inl
abbrev A4:=@Or.inr
abbrev A5:=@Nat.eq_of_beq_eq_true
abbrev A6:=@Finset.mem_insert
abbrev A7:=@Nat.eq_of_testBit_eq
abbrev A8:=@List.mem_cons
abbrev A9:=@List.mem_of_mem_filter
abbrev B1:=@List.mem_map
abbrev B2:=@Bool.and_eq_true
abbrev B3:=@Bool.cond_false
abbrev B4:=@Bool.cond_true
abbrev B5:=@Finset.insert_eq_of_mem
abbrev B6:=@Nat.testBit_xor
abbrev B7:=@List.mem_singleton
abbrev B8:=@Set.mem_insert_iff
abbrev B9:=@Nat.ble_eq_true_of_le
abbrev C0:=@Nat.and_assoc
abbrev C1:=@List.mem_map_of_mem
abbrev C2:=@Nat.and_self
abbrev C3:=@List.mem_append
abbrev C4:=@Finset.insert_erase
abbrev C5:=@List.mem_cons_of_mem
abbrev C6:=@List.ofFn
abbrev C7:=@Finset.card_insert_le
abbrev C8:=@List.map_cons
abbrev C9:=@Nat.testBit_or
abbrev D0:=@List.filter_cons
abbrev D1:=@Finset.filter_insert
abbrev D2:=@Ne.symm
abbrev D3:=@Set.mem_singleton_iff
abbrev D4:=@List.pairwise_cons
abbrev D5:=@List.all_eq_true
abbrev D6:=@List.mem_filter
abbrev D7:=@List.flatMap_cons
abbrev D8:=@List.nodup_cons
abbrev D9:=@Nat.beq_refl
abbrev E0:=@Nat.testBit_shiftRight
abbrev E1:=@List.not_mem_nil
abbrev E2:=@Bool.eq_false_iff
abbrev E3:=@Set.subset_union_right
abbrev E4:=@Finset.insert_comm
abbrev E5:=@Finset.image_insert
abbrev E6:=@Bool.and_true
abbrev E7:=@Finset.coe_insert
abbrev E8:=@Bool.not_eq_true'
abbrev E9:=@or_false
abbrev F1:=@ite_eq_left
abbrev F2:=@Nat.exists_testBit_of_ne_zero
abbrev F3:=@List.mem_cons_self
abbrev F4:=@Finset.mem_coe
abbrev F5:=@List.filter_sublist
abbrev F6:=@List.pairwise_map
abbrev F7:=@List.mem_append_left
abbrev F8:=@Bool.or_eq_true
abbrev F9:=@List.any_eq_true
abbrev G0:=@false_or
abbrev G1:=@List.mem_toFinset
abbrev G2:=@Bool.not_eq_false
abbrev G3:=@Nat.and_comm
abbrev G4:=@List.length_map
abbrev G5:=@List.length_cons
abbrev G6:=@Finset.mem_erase
abbrev G7:=@ite_eq_right
abbrev G8:=@decide_eq_true_eq
abbrev G9:=@Nat.le_of_ble_eq_true
abbrev H0:=@not_false_eq_true
abbrev H1:=@Bool.and_false
abbrev H2:=@List.length_append
abbrev H3:=@Bool.false_eq_true
abbrev H4:=@List.mem_append_right
abbrev H5:=@Finset.card_le_card
abbrev H6:=@Bool.true_and
abbrev H7:=@Nat.testBit_two_pow_mul_add
abbrev H8:=@Finset.filter_subset_filter
abbrev H9:=@subset_rfl
abbrev J0:=@Finset.subset_insert
abbrev J1:=@List.map_map
abbrev J2:=@Bool.not_true
abbrev J3:=@Set.insert_subset_insert
abbrev J4:=@Finset.mem_insert_of_mem
abbrev J5:=@Nat.beq_eq
abbrev J6:=@Finset.ext
abbrev J7:=@Nat.testBit_mod_two_pow
abbrev J8:=@List.append_assoc
abbrev J9:=@List.length_singleton
abbrev K0:=@Nat.zero_testBit
abbrev K1:=@Nat.find_min'
abbrev K3:=@List.map_append
abbrev K4:=@Nat.xor_self
abbrev K5:=@Bool.not_false
abbrev K6:=@Nat.eq_zero_or_pos
abbrev K7:=@List.ne_nil_of_mem
abbrev K8:=@Set.subset_insert
abbrev K9:=@List.nodup_append
abbrev L0:=@Nat.find_spec
abbrev L1:=@Bool.false_or
abbrev L2:=@Set.union_subset
abbrev L3:=@Option.getD_some
abbrev L4:=@Nat.testBit_div_two_pow
abbrev L5:=@Set.mem_insert_of_mem
abbrev L6:=@List.mem_range
abbrev L7:=@List.perm_iff_count
variable {R:ℕ->ℕ}
def op (d:Bool)(a b:ℕ):ℕ:=bif d then a|||b else a&&&b
lemma f8 (d:J)(a b:ℕ):op d a b=op d b a:=by cases d<;>simp[op,G3,Nat.or_comm]
lemma c6 (d:J)(a b i:ℕ):(op d a b).testBit i = bif d then a.testBit i||b.testBit i else a.testBit i&&b.testBit i:=by cases d<;>simp[op]
lemma v9 (d:J)(a:ℕ):op d a a=a:=by cases d<;>simp[op]
def Al (R:ℕ->ℕ)(d:Bool)(a b:ℕ):Prop:=(R a&&&R b)≤ (bif d then 1 else 0)
lemma Al.symm {d:J}{a b:ℕ}(h:Al R d a b):Al R d b a:=by unfold Al at *;rwa[G3]
def Z0 : ℕ->ℕ:=λ_=>0
lemma fd (d:J)(a b:ℕ):Al Z0 d a b:=by simp[Al,Z0]
inductive Sol (R:ℕ->ℕ) (m T:ℕ):ℕ->Set ℕ->Prop
 | done {q:ℕ} {S:Set ℕ}:T∈S->Sol R m T q S
 | un {q:ℕ} {S:Set ℕ} {a:ℕ}:a∈S->Sol R m T q (insert (a^^^m) S)->Sol R m T (q+1) S
 | bi {q:ℕ} {S:Set ℕ} {d:Bool} {a b:ℕ}:a∈S->b∈S->Al R d a b ->
   Sol R m T q (insert (op d a b) S)->Sol R m T (q+1) S
lemma Sol.mono {m T q:ℕ}{S:Set ℕ}(h:Sol R m T q S) : ∀ {q':ℕ} {S':Set ℕ},q≤ q'->S⊆S'->Sol R m T q' S':=by
 induction h with
 | done h=>intro q' S' _ hs;exact .done (hs h)
 | un h _ ih =>intro q' S' hq hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .un (hs h) (ih (by omega) (J3 hs))
 | bi h1 h2 ha _ ih =>intro q' S' hq hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .bi (hs h1) (hs h2) ha (ih (by omega) (J3 hs))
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
 | un ha _ ih=>intro _ hs;exact .un (hs ha) (ih (J3 hs))
 | bi ha hb _ ih=>intro _ hs;exact .bi (hs ha) (hs hb) (ih (J3 hs))
lemma Steps.sol {m T q u S}(h:Steps m T q u S):Sol Z0 m T q S:=by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb (fd _ _ _) ih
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
 | @bi k t d a b U _ _ _ ih =>refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (fd _ _ _) (ih.mono le_rfl ?_);intro x hx;simp at hx⊢;grind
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
  · refine⟨k+1,by omega,t+1,insert a (S1.erase (a^^^m)),?_,.un (by rwa[C4 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    · exact ha
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
 | @bi q S d a b ha hb hal _ ih =>
  obtain⟨k,hk,t,S1,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  · by_cases j:a=b
    · subst j;rw[v9] at hs;exact⟨k,by omega,t,S1,λ x hx=>(hs hx).elim (λ e=>e ▸ ha) id,hl⟩
    refine⟨k+1,by omega,t,insert a (insert b (S1.erase (op d a b))),?_,.bi j hal (by rwa[C4 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    · exact ha
    · exact hb
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
def C (m:ℕ)(S:Set ℕ):Set ℕ:=S∪{0,m}
lemma g8 {m:ℕ}{S S':Set ℕ}(h:S⊆S'):C m S⊆C m S':=Set.union_subset_union_left _ h
lemma b6 (m:ℕ)(S:Set ℕ):S⊆C m S:=Set.subset_union_left
def Un (m a:ℕ)(S S':Finset ℕ):Prop:=∃ U,S=insert a U∧S'=insert (a^^^m) U
def Bi (R:ℕ->ℕ)(d:Bool)(a b:ℕ)(S S':Finset ℕ):Prop := a≠b∧∃ U,S=insert a (insert b U)∧S'=insert (op d a b) U∧Al R d a b
lemma Un.live {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S') : Live R m T (k+1) (t+1) S:=by obtain⟨U,rfl,rfl⟩:=h;exact .un d
lemma Bi.live {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(n:Live R m T k t S') : Live R m T (k+1) t S:=by obtain⟨e,U,rfl,rfl,j⟩:=h;exact .bi e j n
lemma Bi.symm {a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S'):Bi R d b a S S':=by obtain⟨e,U,rfl,rfl,j⟩:=h;exact⟨e.symm,U,E4 _ _ _,by rw[f8],j.symm⟩
lemma Un.sub {m a:ℕ}{S S':I ℕ}(h:Un m a S S'):a∈S∧S'⊆insert (a^^^m) S:=by obtain⟨U,rfl,rfl⟩:=h;exact⟨by simp,Finset.insert_subset_insert _ (J0 _ _)⟩
lemma Bi.sub {a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S') : a∈S∧b∈S∧S'⊆insert (op d a b) S:=by obtain⟨_,U,rfl,rfl,_⟩:=h;refine⟨by simp,by simp,Finset.insert_subset_insert _ ?_⟩;intro x hx;simp[hx]
def Min (R:ℕ->ℕ)(m T k t:ℕ)(S:Finset ℕ):Prop:=Live R m T k t S∧a0 m T k t (C m S)
lemma Un.steps {m T a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:Steps m T q u (C m S')) : Steps m T (q+1) (u+1) (C m S):=by
 obtain⟨ha,d⟩:=h.sub;refine .un (a:=a) (b6 _ _ (by simpa using ha)) (e.widen ?_);intro x hx
 rcases hx with hx|hx
 · have:=d hx;simp at this
   rcases this with rfl|h'
   · exact A3 rfl
   · exact A4 (A3 h')
 · exact A4 (A4 hx)
lemma Bi.steps {m T a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(j:Steps m T q u (C m S')) : Steps m T (q+1) u (C m S):=by
 obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (a:=a) (b:=b) (b6 _ _ (by simpa using ha)) (b6 _ _ (by simpa using hb)) (j.widen ?_);intro x hx
 rcases hx with hx|hx
 · have:=e hx;simp at this
   rcases this with rfl|h'
   · exact A3 rfl
   · exact A4 (A3 h')
 · exact A4 (A4 hx)
lemma Un.min {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S')(e:a0 m T (k+1) (t+1) (C m S)):Min R m T k t S' :=
 ⟨d,λ q u hu hq hqt hs=>e (q+1) (u+1) (by omega) (by omega) (by omega) (h.steps hs)⟩
lemma Bi.min {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:Live R m T k t S')(j:a0 m T (k+1) t (C m S)):Min R m T k t S' :=
 ⟨e,λ q u hu hq hqt hs=>j (q+1) u hu (by omega) (by omega) (h.steps hs)⟩
lemma Un.fresh {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S')(e:a0 m T (k+1) (t+1) (C m S)):a^^^m∉C m S:=by
 intro hg;apply e k t (by omega) (by omega) (by omega);refine d.steps.widen λ x hx=>?_;have:=h.sub.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact A3 h'
lemma Bi.fresh {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:Live R m T k t S')(j:a0 m T (k+1) t (C m S)):op d a b∉C m S:=by
 intro hg;apply j k t le_rfl (by omega) (by omega);refine e.steps.widen λ x hx=>?_;have:=h.sub.2.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact A3 h'
lemma Min.size {m T:ℕ}:∀ {k t:ℕ} {S:I ℕ},Min R m T k t S->S.card+t≤ k+1∧t≤ k:=by
 intro k t S ⟨hl,hm⟩
 induction hl with
 | stop=>simp
 | @un k t a U hl ih =>have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have ih:=ih (hu.min hl hm).2;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (b6 _ _ (by simp[h]));have h1:=C7 a U;rw[A1 hf] at ih;omega
 | @bi k t d a b U hab hal hl ih =>have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have ih:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (b6 _ _ (by simp[h]));have h1:=C7 a (insert b U);have h2:=C7 b U;rw[A1 hf] at ih;omega
def tq (a n:ℕ)(X:Finset ℕ):Finset ℕ:=insert a (X.erase n)
lemma tv {m a n c:ℕ}{X X':I ℕ}(h:Un m c X X')(d:c≠n)(e:c^^^m≠n) : Un m c (tq a n X) (tq a n X'):=by obtain⟨U,rfl,rfl⟩:=h;refine⟨insert a (U.erase n),?_,?_⟩<;>ext x<;>simp[tq]<;>grind
lemma tu {a n b c:ℕ}{d:J}{X X':I ℕ}(h:Bi R d b c X X')(k:b≠n)(t:c≠n)(u:op d b c≠n):Bi R d b c (tq a n X) (tq a n X'):=by obtain⟨e,U,rfl,rfl,j⟩:=h;refine⟨e,insert a (U.erase n),?_,?_,j⟩<;>ext x<;>simp[tq]<;>grind
lemma jp {m a:ℕ}{X:I ℕ}(h:a^^^m∈X):Un m a (tq a (a^^^m) X) X :=
 ⟨X.erase (a^^^m),rfl,by rw[C4 h]⟩
lemma xh {m a:ℕ}{S S':I ℕ}(h:Un m a S S')(hn:a^^^m∉S):tq a (a^^^m) S'=S:=by obtain⟨U,rfl,rfl⟩:=h;simp at hn;simp[tq,hn.2]
lemma ns {m c n:ℕ}{X X':I ℕ}(h:Un m c X X')(hn:n∈X)(d:c≠n):n∈X':=by obtain⟨U,rfl,rfl⟩:=h;simp at hn⊢;exact A4 (hn.resolve_left (D2 d))
lemma ll {b c n:ℕ}{d:J}{X X':I ℕ}(h:Bi R d b c X X')(hn:n∈X)(e:b≠n)(j:c≠n):n∈X':=by
 obtain⟨_,U,rfl,rfl,_⟩:=h;simp at hn⊢;rcases hn with h|h|h
 · exact absurd h.symm e
 · exact absurd h.symm j
 · exact A4 h
lemma sx {m T:ℕ}:∀ (k t:ℕ) (S:I ℕ),Min R m T k t S->2≤ S.card -> (∃ k0 d a b S1,k=k0+1∧Bi R d a b S S1∧Live R m T k0 t S1) ∨ (∃ k0 t0 a d c S1 S2,k=k0+2∧t=t0+1∧Un m a S S1∧Bi R d (a^^^m) c S1 S2∧Live R m T k0 t0 S2) ∨ (∃ k0 t0 a a' d S1 S2 S3,k=k0+3∧t=t0+2∧Un m a S S1∧a'≠a^^^m∧Un m a' S1 S2 ∧ Bi R d (a^^^m) (a'^^^m) S2 S3∧Live R m T k0 t0 S3):=by
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih =>
 intro t S hS hc;obtain⟨hl,hm⟩:=hS
 cases hl with
 | stop=>simp at hc
 | @bi k t d a b U hab hal hl=>exact A3 ⟨k,d,a,b,_,rfl,⟨hab,U,rfl,rfl,hal⟩,hl⟩
 | @un k t a U hl =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:=hu.fresh hl hm;have hn:a^^^m∉insert a U:=λ h=>hf (b6 _ _ (by simpa using h));have j:=hu.min hl hm;have q1:∀ c:ℕ,c^^^m^^^m=c:=λ c=>by simp
  have q2:2≤ (insert (a^^^m) U).card:=by have h1:=C7 a U;rw[A1 (λ h=>hn (by simp[h]))];omega
  generalize hS1:insert (a^^^m) U=S1 at *
  have n:a^^^m∈S1:=by rw[<-hS1];simp
  have h5:=xh hu hn
  have h7:∀ {c k2 t2 S2},Un m c S1 S2->Live R m T k2 t2 S2->k=k2+1->t=t2+1->c≠a^^^m∧c^^^m≠a^^^m:=by
   intro c k2 t2 S2 h2 hl2 hk ht';constructor
   · rintro rfl;have u:=h2.sub.2;rw[q1] at u;apply hm (k2+1) (t2+1) (by omega) (by omega) (by omega);refine .un (a:=a) (b6 _ _ (by simp)) (hl2.steps.widen λ x hx=>?_);have h3:=u hx;have h4:x∈insert a (insert (a^^^m) U):=by rw[hS1];exact h3
     simp at h4
     rcases h4 with rfl|rfl|h4
     · exact A4 (b6 _ _ (by simp))
     · exact A3 rfl
     · exact A4 (b6 _ _ (by simp[h4]))
   · intro e;exact h2.fresh hl2 (by rw[<-hk,<-ht'];exact j.2) (b6 _ _ (by rw[e];simpa using n))
  rcases ih k (by omega) t S1 j q2 with
   ⟨k0,d,x,y,S2,rfl,hb,hl2⟩|⟨k0,t0,c,d,y,S2,S3,rfl,rfl,h1,hb,hl2⟩ |
   ⟨k0,t0,c,c',d,S2,S3,S4,rfl,rfl,h1,hne,h2,hb,hl2⟩
  · by_cases hx:x=a^^^m
    · subst hx;exact A4 (A3 ⟨k0,t,a,d,y,S1,S2,rfl,rfl,hu,hb,hl2⟩)
    by_cases hy:y=a^^^m
    · subst hy;exact A4 (A3 ⟨k0,t,a,d,x,S1,S2,rfl,rfl,hu,hb.symm,hl2⟩)
    have hg:op d x y≠a^^^m:=λ e=>hb.fresh hl2 j.2 (b6 _ _ (by rw[e];simpa using n));refine A3 ⟨k0+1,d,x,y,tq a (a^^^m) S2,rfl,?_,?_⟩
    · rw[<-h5];exact tu hb hx hy hg
    · exact(jp (ll hb n hx hy)).live hl2
  · have v:=hb.live hl2;obtain⟨n1,n2⟩:=h7 h1 v rfl rfl;have h0:=h1.min v j.2
    by_cases hy:y=a^^^m
    · subst hy;exact A4 (A4 ⟨k0,t0,a,c,d,S1,S2,S3,rfl,rfl,hu,n1,h1,hb.symm,hl2⟩)
    have z:=ns h1 n n1;have hg:op d (c^^^m) y≠a^^^m:=λ e=>hb.fresh hl2 h0.2 (b6 _ _ (by rw[e];simpa using z));refine A4 (A3 ⟨k0+1,t0+1,c,d,y,tq a (a^^^m) S2,tq a (a^^^m) S3,rfl,rfl,?_,tu hb n2 hy hg,?_⟩)
    · rw[<-h5];exact tv h1 n1 n2
    · exact(jp (ll hb z n2 hy)).live hl2
  · have v:=hb.live hl2;have h8:=h2.live v;obtain⟨n1,n2⟩:=h7 h1 h8 rfl rfl;have h0:=h1.min h8 j.2;have z:=ns h1 n n1;have q4:=h2.min v h0.2
    have n3:c'≠a^^^m:=by
     rintro rfl;have u:=h2.sub.2;rw[q1] at u;obtain⟨q3,h6⟩:=h1.sub
     have h9:c∈insert a U:=by
      have:c∈insert (a^^^m) U:=by rw[hS1];exact q3
      simp at this⊢;exact A4 (this.resolve_left n1)
     apply hm (k0+1+1+1) (t0+2) (by omega) (by omega) (by omega);refine .un (a:=a) (b6 _ _ (by simp)) (.un (a:=c) (A4 (b6 _ _ (by simpa using h9))) (v.steps.widen λ x hx=>?_))
     have h3:x=a∨x=c^^^m∨x∈S1:=by
      have:=u hx;simp at this
      rcases this with h|h
      · exact A3 h
      · have:=h6 h;simp at this;exact A4 this
     rcases h3 with rfl|rfl|h3
     · exact A4 (A4 (b6 _ _ (by simp)))
     · exact A3 rfl
     · rw[<-hS1] at h3;simp at h3
       rcases h3 with rfl|h3
       · exact A4 (A3 rfl)
       · exact A4 (A4 (b6 _ _ (by simp[h3])))
    have n4:c'^^^m≠a^^^m:=λ e=>h2.fresh v h0.2 (b6 _ _ (by rw[e];simpa using z));have q0:=ns h2 z n3;have hg:op d (c^^^m) (c'^^^m)≠a^^^m:=λ e=>hb.fresh hl2 q4.2 (b6 _ _ (by rw[e];simpa using q0))
    refine A4 (A4 ⟨k0+1,t0+1,c,c',d,tq a (a^^^m) S2,tq a (a^^^m) S3,tq a (a^^^m) S4,rfl,rfl,?_,hne,
     tv h2 n3 n4,tu hb n2 n4 hg,?_⟩)
    · rw[<-h5];exact tv h1 n1 n2
    · exact(jp (ll hb q0 n2 n4)).live hl2
lemma bu (d:J)(a b n:ℕ):op d a b&&&n=op d (a&&&n) (b&&&n):=by
 apply A7;intro i
 cases d<;>simp[c6]<;>grind
lemma az {m n:ℕ}(hn:n&&&m=n)(a:ℕ):(a^^^m)&&&n=(a&&&n)^^^n:=by
 apply A7;intro i;have:=congrArg (λ x=>x.testBit i) hn;simp at this⊢
 grind
abbrev s9 (n x:ℕ):Prop:=x&&&n=0∨x&&&n=n
def Im (n:ℕ)(S:Finset ℕ):Set ℕ:=(λ x=>x&&&n) '' (S:Set ℕ)
lemma t5 {n x:ℕ}{S:I ℕ}(h:x∈S):x&&&n∈C n (Im n S):=A3 ⟨x,by simpa using h,rfl⟩
lemma vc {n x:ℕ}{S:Set ℕ}(h:s9 n x):x&&&n∈C n S:=by rcases h with h|h<;>simp[C,h]
lemma lf {m n a:ℕ}(hn:n&&&m=n):s9 n (a^^^m) ↔ s9 n a:=by
 unfold s9;rw[az hn];constructor
 · rintro (h|h)
   · right;have:=congrArg (·^^^n) h;simpa using this
   · left;have:=congrArg (·^^^n) h;simpa using this
 · rintro (h|h)<;>simp[h]
lemma tp {n a b:ℕ}(d:J)(e:s9 n a) : op d a b&&&n=0∨op d a b&&&n=n∨op d a b&&&n=b&&&n:=by
 rw[bu]
 rcases e with h|h<;>rw[h]<;>cases d
 · left;simp[op]
 · right;right;simp[op]
 · right;right;apply A7;intro i;simp[op]
 · right;left;apply A7;intro i;simp[op]
lemma vu {n a b:ℕ}(d:J)(e:s9 n a)(hb:s9 n b):s9 n (op d a b):=by
 rcases tp (b:=b) d e with h|h|h
 · exact A3 h
 · exact A4 h
 · unfold s9 at hb⊢;rw[h];exact hb
lemma jl {n a b:ℕ}{S:I ℕ}(d:J)(h:s9 n a∨s9 n b)(j:a∈S)(hb:b∈S) : op d a b&&&n∈C n (Im n S):=by
 rcases h with h|h
 · rcases tp (b:=b) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact t5 hb
 · rw[f8]
   rcases tp (b:=a) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact t5 j
lemma r6 {n g:ℕ}{S S':I ℕ}{Q:Set ℕ}(h:S'⊆insert g S)(hg:g&&&n∈Q)(d:C n (Im n S)⊆Q):C n (Im n S')⊆Q:=by
 rintro x (⟨y,hy,rfl⟩|hx)
 · have:=h hy;simp at this
   rcases this with rfl|h'
   · exact hg
   · exact d (t5 h')
 · exact d (A4 hx)
section proj
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.im {a q:ℕ}{S S':I ℕ}(h:Un m a S S')(e:Sol Z0 n (T&&&n) q (C n (Im n S'))) : Sol Z0 n (T&&&n) (q+1) (C n (Im n S)):=by obtain⟨ha,d⟩:=h.sub;refine .un (t5 ha) (e.mono le_rfl (r6 d ?_ (K8 _ _)));rw[az hn];exact A3 rfl
omit hn in
lemma Bi.im {a b q:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(j:Sol Z0 n (T&&&n) q (C n (Im n S'))) : Sol Z0 n (T&&&n) (q+1) (C n (Im n S)):=by obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (t5 ha) (t5 hb) (fd _ _ _) (j.mono le_rfl (r6 e ?_ (K8 _ _)));rw[bu];exact A3 rfl
lemma Un.kill {a q:ℕ}{S S':I ℕ}(h:Un m a S S')(d:s9 n a)(e:Sol Z0 n (T&&&n) q (C n (Im n S'))) : Sol Z0 n (T&&&n) q (C n (Im n S)) :=
 e.mono le_rfl (r6 h.sub.2 (vc ((lf hn).2 d)) H9)
omit hn in
lemma Bi.kill {a b q:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:s9 n a∨s9 n b)(j:Sol Z0 n (T&&&n) q (C n (Im n S'))):Sol Z0 n (T&&&n) q (C n (Im n S)) :=
 j.mono le_rfl (r6 h.sub.2.2 (jl d e h.sub.1 h.sub.2.1) H9)
lemma Min.const (u:T&&&n≠0)(v:T&&&n≠n){k t:ℕ}{S:I ℕ}(h:Min R m T k t S) : ∃ q,q+(S.filter (s9 n)).card≤ k∧Sol Z0 n (T&&&n) q (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine⟨0,?_,.done (t5 (by simp))⟩;rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx;rintro (h|h);exacts [u h,v h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2
  have h1:(U.filter (s9 n)).card≤ ((insert (a^^^m) U).filter (s9 n)).card :=H5 (H8 _ (J0 _ _))
  by_cases hc:s9 n a
  · refine⟨q,?_,hu.kill hn hc hs⟩;rw[D1,F1 hc];have:=C7 a (U.filter (s9 n));omega
  · refine⟨q+1,?_,hu.im hn hs⟩;rw[D1,G7 hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (b6 _ _ (by simp[h]))
  have h1:(U.filter (s9 n)).card≤ ((insert (op d a b) U).filter (s9 n)).card :=H5 (H8 _ (J0 _ _))
  have ca:=C7 a (U.filter (s9 n));have cb:=C7 b (U.filter (s9 n))
  by_cases j:s9 n a
  · refine⟨q,?_,hu.kill (A3 j) hs⟩;rw[D1,F1 j,D1]
    by_cases e:s9 n b
    · rw[F1 e];rw[D1,F1 (vu d j e),A1 (by simp[hf])] at hq;have:=C7 a (insert b (U.filter (s9 n)));omega
    · rw[G7 e];omega
  · rw[D1,G7 j,D1]
    by_cases e:s9 n b
    · refine⟨q,?_,hu.kill (A4 e) hs⟩;rw[F1 e];omega
    · refine⟨q+1,?_,hu.im hs⟩;rw[G7 e];omega
end proj
section countProjection
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.stepIm {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) (u+1) (C n (Im n S)):=by obtain⟨ha,d⟩:=h.sub;refine .un (t5 ha) (e.widen (r6 d ?_ (K8 _ _)));rw[az hn];exact A3 rfl
omit hn in
lemma Bi.stepIm {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(j:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) u (C n (Im n S)):=by obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (t5 ha) (t5 hb) (j.widen (r6 e ?_ (K8 _ _)));rw[bu];exact A3 rfl
lemma Un.stepKill {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(d:s9 n a)(e:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 e.widen (r6 h.sub.2 (vc ((lf hn).2 d)) H9)
omit hn in
lemma Bi.stepKill {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:s9 n a∨s9 n b)(j:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 j.widen (r6 h.sub.2.2 (jl d e h.sub.1 h.sub.2.1) H9)
lemma Min.projectCount (v:T&&&n≠0)(z:T&&&n≠n){k t:ℕ}{S:I ℕ}(h:Min R m T k t S) : ∃ q u,u≤ t∧q+(S.filter (s9 n)).card+t≤ k+u∧Steps n (T&&&n) q u (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine⟨0,0,le_rfl,?_,.done (t5 (by simp))⟩;rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx;rintro (h|h);exacts [v h,z h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (b6 _ _ (by simp[h]))
  have h1:(U.filter (s9 n)).card≤ ((insert (a^^^m) U).filter (s9 n)).card :=H5 (H8 _ (J0 _ _))
  by_cases hc:s9 n a
  · refine⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩;rw[D1,F1 ((lf hn).2 hc),A1 (by simp[hf])] at hq;rw[D1,F1 hc];have:=C7 a (U.filter (s9 n));omega
  · refine⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩;rw[D1,G7 hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (b6 _ _ (by simp[h]))
  have h1:(U.filter (s9 n)).card≤ ((insert (op d a b) U).filter (s9 n)).card :=H5 (H8 _ (J0 _ _))
  have ca:=C7 a (U.filter (s9 n));have cb:=C7 b (U.filter (s9 n))
  by_cases j:s9 n a
  · refine⟨q,u,hu',?_,hu.stepKill (A3 j) hs⟩;rw[D1,F1 j,D1]
    by_cases e:s9 n b
    · rw[F1 e];rw[D1,F1 (vu d j e),A1 (by simp[hf])] at hq;have:=C7 a (insert b (U.filter (s9 n)));omega
    · rw[G7 e];omega
  · rw[D1,G7 j,D1]
    by_cases e:s9 n b
    · refine⟨q,u,hu',?_,hu.stepKill (A4 e) hs⟩;rw[F1 e];omega
    · refine⟨q+1,u,hu',?_,hu.stepIm hs⟩;rw[G7 e];omega
end countProjection
lemma Min.proper {m T k t:ℕ}(e:T&&&m=T)(v:T≠0)(z:T≠m){S:I ℕ}(j:∀ x∈S,x&&&m=x)(h:Min R m T k t S):0∉S∧m∉S:=by
 obtain⟨q,u,hu,hq,hs⟩:=h.projectCount (n:=m) (by simp) (by rwa[e]) (by rwa[e])
 have hi:Im m S=(S:Set ℕ):=by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩;have:=j y hy;simp only;rw[this];exact hy
  · intro hx;exact⟨x,hx,j x hx⟩
 rw[hi,e] at hs
 have d:∀ x∈S,¬ s9 m x:=by intro x hx hc;have:0< (S.filter (s9 m)).card:=Finset.card_pos.2 ⟨x,by simp[hx,hc]⟩;exact h.2 q u hu (by omega) (by omega) hs
 exact⟨λ h0=>d 0 h0 (A3 (by simp)),λ h1=>d m h1 (A4 (by simp))⟩
def b8 (N:ℕ)(d:Bool)(w i:ℕ):Bool := bif d then xor (w.testBit i) (w.testBit (N+i)) else w.testBit i&&!w.testBit (N+i)
def pos' (t:ℕ):Bool:=decide (0< t)
section cov
variable {N m T i:ℕ} (m1:m.testBit i=true) (m2:m.testBit (N+i)=true)
 (t1:T.testBit i=true) (t2:T.testBit (N+i)=false)
include t1 t2 m1 m2
lemma Live.cov {k t:ℕ}{S:I ℕ}(h:Live R m T k t S):∃ w∈S,b8 N (pos' t) w i=true:=by
 induction h with
 | stop=>exact⟨T,by simp,by simp[b8,pos',t1,t2]⟩
 | @un k t a U _ ih =>
  obtain⟨w,hw,hs⟩:=ih
  have e:b8 N true w i=true:=by revert hs;cases pos' t<;>simp[b8]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
  simp at hw
  rcases hw with rfl|hw
  · refine⟨a,by simp,?_⟩;revert e;simp[b8,pos',m1,m2]
  · exact⟨w,by simp[hw],by simpa[pos'] using e⟩
 | @bi k t d a b U _ _ _ ih =>
  obtain⟨w,hw,hs⟩:=ih;simp at hw
  rcases hw with rfl|hw
  · by_cases ha:b8 N (pos' t) a i=true
    · exact⟨a,by simp,ha⟩
    · refine⟨b,by simp,?_⟩;revert hs ha;unfold b8;simp only[c6]
      cases pos' t<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
  · exact⟨w,by simp[hw],hs⟩
end cov
def Uq (N:ℕ)(e:Bool)(S:Finset ℕ)(a i:ℕ):Prop := b8 N e a i=true∧∀ c∈S,c≠a->b8 N e c i=false
lemma bg {N w i:ℕ}(e:J)(h:b8 N e w i=true):b8 N true w i=true:=by revert h;cases e<;>simp[b8]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
section rect
variable {N m T:ℕ}
def Lg (N m T i:ℕ):Prop:=m.testBit i=true∧m.testBit (N+i)=true∧T.testBit i=true∧T.testBit (N+i)=false
lemma ve {a b k t c i:ℕ}{d e:J}{U:I ℕ}(v:e=true∨e=pos' t)(z:Live R m T k t (insert (op d a b) U))(u:a∉U)(hb:b∉U)(n:Lg N m T i)(hc:c∈insert a (insert b U))(h:Uq N e (insert a (insert b U)) c i) : Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=z.cov n.1 n.2.1 n.2.2.1 n.2.2.2
 have hs:b8 N e w i=true:=by
  rcases v with rfl|rfl
  · exact bg _ hs
  · exact hs
 by_cases j:c=a∨c=b
 · rw[F1 j]
   have hU:∀ x∈U,b8 N e x i=false:=by
    intro x hx;refine h.2 x (by simp[hx]) ?_;rintro rfl
    rcases j with rfl|rfl;exacts [u hx,hb hx]
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,λ x hx hne=>?_⟩;simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw] at hs;simp at hs
 · rw[G7 j];push Not at j;refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · have h1:=h.2 a (by simp) (D2 j.1);have h2:=h.2 b (by simp) (D2 j.2);revert h1 h2;unfold b8;simp only[c6]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma al {a c i:ℕ}{U:I ℕ}(j:Lg N m T i)(k:a∉U)(n:c∈insert a U)(h:Uq N true (insert a U) c i) : Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 have hn:b8 N true (a^^^m) i=b8 N true a i:=by simp[b8,j.1,j.2.1]
 by_cases d:c=a
 · rw[F1 d];subst d;refine⟨by rw[hn];exact h.1,λ x hx hne=>?_⟩;simp at hx;exact h.2 x (by simp[hx.resolve_left hne]) (λ e=>k (e ▸ hx.resolve_left hne))
 · rw[G7 d];refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (D2 d)
   · exact h.2 x (by simp[hx]) hne
lemma f3 {x y g c:ℕ}{U:I ℕ}(d:c∈insert x (insert y U)) : (if c=x∨c=y then g else c)∈insert g U:=by
 split_ifs with h
 · simp
 · simp only[A6] at d⊢;grind
lemma ds {x y g a b:ℕ}{U:I ℕ}(hg:g∉U)(e:a∈insert x (insert y U))(hb:b∈insert x (insert y U))(d:a≠b)(h:¬ ((a=x∨a=y)∧(b=x∨b=y))) : (if a=x∨a=y then g else a)≠(if b=x∨b=y then g else b):=by
 simp only[A6] at e hb
 split_ifs with p q q
 · exact absurd ⟨p,q⟩ h
 · rintro rfl;grind
 · rintro rfl;grind
 · exact d
lemma cq {a b k t:ℕ}{d:J}{U:I ℕ}(j:a≠b)(n:Al R d a b)(v:Live R m T k t (insert (op d a b) U))(z:a0 m T (k+1) t (C m ((insert a (insert b U):I ℕ):Set ℕ)))(u:(insert a (insert b U)).card+t=k+2) : a∉U∧b∉U∧op d a b∉U∧(insert (op d a b) U).card+t=k+1∧Min R m T k t (insert (op d a b) U):=by
 have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨j,U,rfl,rfl,n⟩;have hf:op d a b∉U:=λ h=>hu.fresh v z (b6 _ _ (by simp[h]));have e:=hu.min v z;have hs:=e.size.1;rw[A1 hf] at hs⊢
 have h1:=C7 a (insert b U);have h2:=C7 b U;have ha:a∉insert b U:=λ h=>by rw[B5 h] at u;omega
 have hb:b∉U:=λ h=>by rw[B5 h] at u h1;omega
 exact⟨λ h=>ha (by simp[h]),hb,hf,by omega,e⟩
lemma jz {a k t:ℕ}{U:I ℕ}(e:Live R m T k t (insert (a^^^m) U))(j:a0 m T (k+1) (t+1) (C m ((insert a U:I ℕ):Set ℕ)))(n:(insert a U).card+(t+1)=k+2) : a∉U∧a^^^m∉U∧(insert (a^^^m) U).card+t=k+1∧Min R m T k t (insert (a^^^m) U):=by
 have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh e j (b6 _ _ (by simp[h]));have d:=hu.min e j;have hs:=d.size.1;rw[A1 hf] at hs⊢
 have h1:=C7 a U;have ha:a∉U:=λ h=>by rw[B5 h] at n;omega
 exact⟨ha,hf,by omega,d⟩
lemma ag0 {k:ℕ}{S:I ℕ}(j:Live R m T k 0 S)(hm:a0 m T k 0 (C m (S:Set ℕ)))(u:S.card=k+1){z i2 j1 j2:ℕ}(h1:Lg N m T z)(h2:Lg N m T i2)(h3:Lg N m T j1)(h4:Lg N m T j2) : ∀ {a b:ℕ},a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit z=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> Uq N false S a z->Uq N false S b i2->Uq N false S a j1->Uq N false S b j2->False:=by
 generalize ht:0=t at j
 induction j with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | un=>omega
 | @bi k t d x y U hxy hal j ih =>
  subst ht;intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',n⟩:=cq hxy hal j hm (by simpa using u)
  have tr:∀ {c i},Lg N m T i->c∈insert x (insert y U)->Uq N false (insert x (insert y U)) c i ->
    Uq N false (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi u h=>ve (A4 (by simp[pos'])) j hx hy hi u h
  by_cases e:(a=x∨a=y)∧(b=x∨b=y)
  · have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4;rw[F1 e.1] at v1 v3;rw[F1 e.2] at v2 v4
    have v:op d x y=op d a b:=by
     rcases e with ⟨rfl|rfl,rfl|rfl⟩
     · exact absurd rfl hab
     · rfl
     · exact f8 _ _ _
     · exact absurd rfl hab
    rw[v] at v1 v2 v3 v4;have e1:=r1 b hb;have e2:=r2 b hb;have n1:=u1.2 b hb (D2 hab);have n3:=u3.2 b hb (D2 hab);have s1:=v1.1;have s3:=v3.1;have s2:=u2.1;have s4:=u4.1;revert e1 e2 n1 n3 s1 s3 s2 s4;unfold b8;simp only[c6]
    cases d<;>simp<;>grind
  · refine ih n.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    · exact f3 ha
    · exact f3 hb
    · exact ds hg ha hb hab e
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[c6,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[c6,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
lemma ky {k t:ℕ}{S:I ℕ}(n:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1){i j:ℕ}(v:Lg N m T i)(z:Lg N m T j) : ∀ {a:ℕ},a∈S->Uq N true S a i->Uq N true S a j->a.testBit i=a.testBit j:=by
 induction n with
 | stop=>intro a ha _ _;simp at ha;subst ha;rw[v.2.2.1,z.2.2.1]
 | @un k t x U n ih =>
  intro a ha u1 u2;obtain⟨hx,hg,hc',e⟩:=jz n hm (by omega)
  have:=ih e.2 hc' (a:=if a=x then x^^^m else a) (by split_ifs with h<;>simp at ha⊢;grind)
   (al v hx ha u1) (al z hx ha u2)
  split_ifs at this with h
  · subst h;simpa[v.1,z.1] using this
  · exact this
 | @bi k t d x y U hxy hal n ih =>
  intro a ha u1 u2;obtain⟨hx,hy,hg,hc',e⟩:=cq hxy hal n hm (by omega);have v1:=ve (A3 rfl) n hx hy v ha u1;have v2:=ve (A3 rfl) n hx hy z ha u2;have:=ih e.2 hc' (f3 ha) v1 v2
  split_ifs at this v1 v2 with h
  · obtain⟨b,hb,u,h0⟩:∃ b∈insert x (insert y U),b≠a∧op d x y=op d a b:=by
     rcases h with rfl|rfl
     · exact⟨y,by simp,D2 hxy,rfl⟩
     · exact⟨x,by simp,hxy,f8 _ _ _⟩
    rw[h0] at this v1 v2;have n1:=u1.2 b hb u;have n2:=u2.2 b hb u;have s1:=v1.1;have s2:=v2.1;have p1:=u1.1;have p2:=u2.1;revert this n1 n2 s1 s2 p1 p2;unfold b8;simp only[c6]
    cases d<;>simp<;>grind
  · exact this
lemma ag1 {k t:ℕ}{S:I ℕ}(v:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1){i1 i2 j1 j2:ℕ}(z:Lg N m T i1)(h2:Lg N m T i2)(h3:Lg N m T j1)(h4:Lg N m T j2) : ∀ {a b:ℕ},a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> Uq N true S a i1->Uq N true S b i2->Uq N true S a j1->Uq N true S b j2->False:=by
 induction v with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t x U v ih =>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hg,hc',n⟩:=jz v hm (by omega);refine ih n.2 hc' ?_ ?_ ?_ ?_ ?_ (al z hx ha u1) (al h2 hx hb u2) (al h3 hx ha u3) (al h4 hx hb u4)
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
  intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',n⟩:=cq hxy hal v hm (by omega)
  have tr:∀ {c i},Lg N m T i->c∈insert x (insert y U)->Uq N true (insert x (insert y U)) c i ->
    Uq N true (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi hc h=>ve (A3 rfl) v hx hy hi hc h
  by_cases j:(a=x∨a=y)∧(b=x∨b=y)
  · have v1:=tr z ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4;rw[F1 j.1] at v1 v3;rw[F1 j.2] at v2 v4;have u:=ky v n.2 hc' z h3 (by simp) v1 v3
    have h6:op d x y=op d a b:=by
     rcases j with ⟨rfl|rfl,rfl|rfl⟩
     · exact absurd rfl hab
     · rfl
     · exact f8 _ _ _
     · exact absurd rfl hab
    rw[h6] at v1 v2 v3 v4 u;have e1:=r1 a ha;have e2:=r2 a ha;have h0:=r1 b hb;have h5:=r2 b hb;have n1:=u1.2 b hb (D2 hab);have n3:=u3.2 b hb (D2 hab);have n2:=u2.2 a ha hab;have n4:=u4.2 a ha hab;have s1:=v1.1;have s3:=v3.1;have s2:=v2.1;have s4:=v4.1;have p1:=u1.1;have p2:=u2.1;have p3:=u3.1;have p4:=u4.1;revert e1 e2 h0 h5 n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 u;unfold b8;simp only[c6]
    cases d<;>simp<;>grind
  · refine ih n.2 hc' ?_ ?_ ?_ ?_ ?_ (tr z ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    · exact f3 ha
    · exact f3 hb
    · exact ds hg ha hb hab j
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[c6,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[c6,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
end rect
section py
variable {N m T:ℕ}
def Ht (N m T:ℕ)(e:Bool)(S:Finset ℕ)(a b:ℕ):Prop:=∃ i1 i2 j1 j2,Lg N m T i1∧Lg N m T i2∧Lg N m T j1∧Lg N m T j2 ∧ (∀ w∈S,w.testBit i1=w.testBit i2)∧(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧ Uq N e S a i1∧Uq N e S b i2∧Uq N e S a j1∧Uq N e S b j2∧a.testBit i1=a.testBit j1∧b.testBit i2=b.testBit j2
lemma Ht.symm {e:J}{S:I ℕ}{a b:ℕ}(h:Ht N m T e S a b):Ht N m T e S b a:=by obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;exact⟨i2,i1,j2,j1,l2,l1,l4,l3,λ w hw=>(r1 w hw).symm,λ w hw=>(r2 w hw).symm,u2,u1,u4,u3,p2,p1⟩
lemma i9 {a b k t c i:ℕ}{d e:J}{U:I ℕ}(he:e=true∨e=pos' t)(hl:Live R m T k t (insert (op d a b) U))(n:Lg N m T i)(hc:c∈insert a (insert b U))(u:c=a->a∉U)(v:c=b->b∉U)(h:Uq N e (insert a (insert b U)) c i) : Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=hl.cov n.1 n.2.1 n.2.2.1 n.2.2.2
 have hs:b8 N e w i=true:=by
  rcases he with rfl|rfl
  · exact bg _ hs
  · exact hs
 by_cases j:c=a∨c=b
 · rw[F1 j]
   have z:c∉U:=by rcases j with rfl|rfl;exacts [u rfl,v rfl]
   have hU:∀ x∈U,b8 N e x i=false:=by intro x hx;refine h.2 x (by simp[hx]) ?_;rintro rfl;exact z hx
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,λ x hx hne=>?_⟩;simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw] at hs;simp at hs
 · rw[G7 j];push Not at j;refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · have u:=h.2 a (by simp) (D2 j.1);have v:=h.2 b (by simp) (D2 j.2);revert u v;unfold b8;simp only[c6]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma my {a b i:ℕ}{d e:J}(h:b8 N e a i=true)(hb:b8 N e b i=false)(j:b8 N e (op d a b) i=true) : (op d a b).testBit i=a.testBit i:=by
 revert h hb j;unfold b8;simp only[c6]
 cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
  cases b.testBit (N+i)<;>simp
lemma n8 {a b c i:ℕ}{d e:J}{U:I ℕ}(k:a≠b)(h:Uq N e (insert a (insert b U)) c i)(n:Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i) : (if c=a∨c=b then op d a b else c).testBit i=c.testBit i:=by
 by_cases j:c=a∨c=b
 · rw[F1 j] at n⊢
   rcases j with rfl|rfl
   · exact my h.1 (h.2 b (by simp) (D2 k)) n.1
   · rw[f8] at n⊢
     exact my h.1 (h.2 a (by simp) k) n.1
 · rw[G7 j]
lemma iz {a b k t n u:ℕ}{d e:J}{U:I ℕ}(j:a≠b)(he:e=true∨e=pos' t)(hl:Live R m T k t (insert (op d a b) U))(h0:n∈insert a (insert b U))(h3:u∈insert a (insert b U))(h1:n=a->a∉U)(v:n=b->b∉U)(h2:u=a->a∉U)(z:u=b->b∉U)(h:Ht N m T e (insert a (insert b U)) n u) : Ht N m T e (insert (op d a b) U) (if n=a∨n=b then op d a b else n) (if u=a∨u=b then op d a b else u):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=i9 he hl l1 h0 h1 v u1;have v2:=i9 he hl l2 h3 h2 z u2;have v3:=i9 he hl l3 h0 h1 v u3;have v4:=i9 he hl l4 h3 h2 z u4;refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,v1,v2,v3,v4,?_,?_⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[c6,r1 a (by simp),r1 b (by simp)]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[c6,r2 a (by simp),r2 b (by simp)]
   · exact r2 w (by simp[hw])
 · rw[n8 j u1 v1,n8 j u3 v3,p1]
 · rw[n8 j u2 v2,n8 j u4 v4,p2]
lemma qt {a b k t:ℕ}{d e:J}{U:I ℕ}(j:a≠b)(u:e=true∨e=pos' t)(v:Live R m T k t (insert (op d a b) U))(n:a∉U)(hb:b∉U)(h:Ht N m T e (insert a (insert b U)) a b):False:=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=(i9 u v l1 (by simp) (λ_=>n) (λ_=>hb) u1).1;have v2:=(i9 u v l2 (by simp) (λ_=>n) (λ_=>hb) u2).1;have v3:=(i9 u v l3 (by simp) (λ_=>n) (λ_=>hb) u3).1;have v4:=(i9 u v l4 (by simp) (λ_=>n) (λ_=>hb) u4).1;simp only[true_or,or_true,if_true] at v1 v2 v3 v4;have e1:=r1 a (by simp);have e2:=r2 a (by simp);have z:=r1 b (by simp);have h0:=r2 b (by simp);have n1:=u1.2 b (by simp) (D2 j);have n3:=u3.2 b (by simp) (D2 j);have n2:=u2.2 a (by simp) j;have n4:=u4.2 a (by simp) j;have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;revert e1 e2 z h0 n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2;unfold b8;simp only[c6]
 cases e<;>cases d<;>simp<;>grind
lemma ay {a c i:ℕ}{U:I ℕ}(e:Lg N m T i)(j:c=a->a∉U)(k:c∈insert a U)(h:Uq N true (insert a U) c i) : Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 by_cases d:c=a
 · exact al e (j d) k h
 · rw[G7 d];have hn:b8 N true (a^^^m) i=b8 N true a i:=by simp[b8,e.1,e.2.1]
   refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (D2 d)
   · exact h.2 x (by simp[hx]) hne
lemma am9 {a d e:ℕ}{U:I ℕ}(k:d∈insert a U)(n:e∈insert a U)(t:d=a->a∉U)(u:e=a->a∉U)(h:Ht N m T true (insert a U) d e) : Ht N m T true (insert (a^^^m) U) (if d=a then a^^^m else d) (if e=a then a^^^m else e):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have pp:∀ {c i j:ℕ},m.testBit i=true->m.testBit j=true->c.testBit i=c.testBit j ->
   (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:=by
  intro c i j m1 m2 p
  split_ifs with h
  · subst h;simp[m1,m2,p]
  · exact p
 refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,ay l1 t k u1,ay l2 u n u2,ay l3 t k u3,ay l4 u n u4,
  pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r1 a (by simp),l1.1,l2.1]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r2 a (by simp),l3.2.1,l4.2.1]
   · exact r2 w (by simp[hw])
lemma py {e:J}{k t:ℕ}{S:I ℕ}(v:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(he:e=true∨t=0) : ∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k+1∧(∀ a∈S,f a≤ x)∧∀ a∈S,∀ b∈S,a≠b->Ht N m T e S a b->f a≠f b:=by
 induction v with
 | stop =>refine⟨0,λ_=>0,by simp,by simp,?_⟩;intro a ha b hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U v ih =>
  have h6:e=true:=he.resolve_right (by omega);subst h6;have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh v hm (b6 _ _ (by simp[h]));have h0:=hu.min v hm;obtain⟨x,f,hx,n,hc⟩:=ih h0.2 (A3 rfl);rw[A1 hf] at hx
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
           · have hn:b8 N true (a^^^m) i=b8 N true a i:=by simp[b8,hi.1,hi.2.1]
             rw[hn];exact h.2 a (by simp) (D2 u)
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
      exact⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,al l1 ha h1 u1,al l2 ha h2 u2,al l3 ha h1 u3,al l4 ha h2 u4,
       pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 | @bi k t d a b U hab hal v ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have h7:op d a b∉insert a (insert b U):=λ h=>hu.fresh v hm (b6 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h7 (by simp[h]);have h0:=hu.min v hm
  have z:e=true∨e=pos' t:=by
   rcases he with h|h
   · exact A3 h
   · subst h;cases e<;>simp[pos']
  obtain⟨x,f,hx,n,hc⟩:=ih h0.2 he;rw[A1 hf] at hx;have mem:∀ {c:ℕ},c∈insert a (insert b U)->(if c=a∨c=b then op d a b else c)∈insert (op d a b) U:=λ h=>f3 h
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
            · have q4:c2≠b:=λ e=>h12 (q3.trans e.symm);simp only[q1,q2,q3,q4,if_true,if_false];rw[if_neg (D2 hab)];omega
            · by_cases q4:c2=b
              · simp only[q1,q2,q3,q4,if_true,if_false];rw[if_neg (D2 hab)];omega
              · simp only[q1,q2,q3,q4,if_false];have:=iz hab z v k1 k2 (λ e=>absurd e q1) (λ e=>absurd e q3) (λ e=>absurd e q2) (λ e=>absurd e q4) hh;simp only[q1,q2,q3,q4,or_self,if_false] at this;exact hc c1 (by simp[h1]) c2 (by simp[h2]) h12 this
    · have eS:insert a (insert b U)=insert b U:=B5 (by simp[ha]);refine⟨x+1,λ c=>if c=a then x+1 else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[eS,A1 hb];omega
      · intro c hcS;have:=n _ (mem hcS);dsimp only;by_cases u:c=a
        · simp[u]
        · simp only[u,if_false,G0] at this⊢;omega
      · intro c1 h1 c2 h2 h12 hh;have f1:=n _ (mem h1);have f2:=n _ (mem h2)
        by_cases q1:c1=a
        · have q2:c2≠a:=λ e=>h12 (q1.trans e.symm);simp only[q1,q2,if_true,if_false,G0] at f2⊢;omega
        · by_cases q2:c2=a
          · simp only[q1,q2,if_true,if_false,G0] at f1⊢;omega
          · have:=iz hab z v h1 h2 (λ e=>absurd e q1) (λ_=>hb) (λ e=>absurd e q2) (λ_=>hb) hh;simp only[q1,q2,if_false,G0] at this f1 f2⊢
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
        · simp only[u,if_false,E9] at this⊢;omega
      · intro c1 h1 c2 h2 h12 hh;have f1:=n _ (mem h1);have f2:=n _ (mem h2)
        by_cases q1:c1=b
        · have q2:c2≠b:=λ e=>h12 (q1.trans e.symm);simp only[q1,q2,if_true,if_false,E9] at f2⊢;omega
        · by_cases q2:c2=b
          · simp only[q1,q2,if_true,if_false,E9] at f1⊢;omega
          · have:=iz hab z v h1 h2 (λ_=>ha) (λ e=>absurd e q1) (λ_=>ha) (λ e=>absurd e q2) hh;simp only[q1,q2,if_false,E9] at this f1 f2⊢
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
          exact qt hab z v ha hb this
        · exact hc _ (mem h1) _ (mem h2) (ds hf h1 h2 h12 h3)
           (iz hab z v h1 h2 (λ_=>ha) (λ_=>hb) (λ_=>ha) (λ_=>hb) hh)
end py
section v3
variable {N m T:ℕ}
def Bad (N m T:ℕ)(S:Finset ℕ)(a:ℕ):Prop := ∃ i j,Lg N m T i∧Lg N m T j∧Uq N true S a i∧Uq N true S a j ∧ a.testBit i=true∧a.testBit j=false
lemma dx {k:ℕ}{S:I ℕ}(e:Live R m T k 0 S){i a:ℕ}(d:Lg N m T i)(n:a∈S)(h:Uq N true S a i):a.testBit i=true:=by
 obtain⟨w,hw,hs⟩:=e.cov d.1 d.2.1 d.2.2.1 d.2.2.2
 have j:w=a:=by by_contra hne;have:=h.2 w hw hne;rw[bg _ hs] at this;simp at this
 subst w;simp[b8,pos'] at hs;exact hs.1
lemma sc {k:ℕ}{S:I ℕ}(j:Live R m T k 0 S){i a:ℕ}(h:Lg N m T i)(e:a∈S)(d:Uq N true S a i):Uq N false S a i:=by
 have hp:=dx j h e d;refine⟨?_,λ c hc hne=>?_⟩
 · have h1:=d.1;revert h1;simp[b8,hp]
 · have h2:=d.2 c hc hne;revert h2;simp[b8]
   cases c.testBit i<;>cases c.testBit (N+i)<;>simp
lemma i5 {a b k t c:ℕ}{d:J}{U:I ℕ}(e:a≠b)(z:Live R m T k t (insert (op d a b) U))(v:c∈insert a (insert b U))(n:c=a->a∉U)(u:c=b->b∉U)(h:Bad N m T (insert a (insert b U)) c) : Bad N m T (insert (op d a b) U) (if c=a∨c=b then op d a b else c):=by obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h;have vi:=i9 (A3 rfl) z li v n u ui;have vj:=i9 (A3 rfl) z lj v n u uj;exact⟨i,j,li,lj,vi,vj,by rw[n8 e ui vi,pi],by rw[n8 e uj vj,pj]⟩
def ez (N m T:ℕ)(S:Finset ℕ)(a b:ℕ)(va vb:Bool):Prop := (∃ i1 i2,Lg N m T i1∧Lg N m T i2∧(∀ w∈S,w.testBit i1=w.testBit i2) ∧ Uq N true S a i1∧Uq N true S b i2∧a.testBit i1=va∧b.testBit i2=vb) ∨ (∃ j1 j2,Lg N m T j1∧Lg N m T j2∧(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧ Uq N true S a j1∧Uq N true S b j2∧a.testBit (N+j1)=va∧b.testBit (N+j2)=vb)
lemma ez.symm {S:I ℕ}{a b:ℕ}{va vb:J}(h:ez N m T S a b va vb) : ez N m T S b a vb va:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · exact A3 ⟨i2,i1,l2,l1,λ w hw=>(r w hw).symm,u2,u1,p2,p1⟩
 · exact A4 ⟨j2,j1,l2,l1,λ w hw=>(r w hw).symm,u2,u1,p2,p1⟩
def ld (N m T:ℕ)(S:Finset ℕ)(a b:ℕ):Prop := ez N m T S a b true false∨ez N m T S a b false true ∨ (ez N m T S a b true true∧ez N m T S a b false false)
lemma ld.symm {S:I ℕ}{a b:ℕ}(h:ld N m T S a b):ld N m T S b a:=by
 rcases h with h|h|⟨h1,h2⟩
 · exact A4 (A3 h.symm)
 · exact A3 h.symm
 · exact A4 (A4 ⟨h1.symm,h2.symm⟩)
lemma kx {a b c j:ℕ}{d:J}{U:I ℕ}(e:a≠b)(h:Uq N true (insert a (insert b U)) c j)(k:Uq N true (insert (op d a b) U) (if c=a∨c=b then op d a b else c) j) : (if c=a∨c=b then op d a b else c).testBit (N+j)=c.testBit (N+j):=by
 have h1:=n8 e h k;have s1:=h.1;have s2:=k.1;revert h1 s1 s2;unfold b8;simp only[B4];generalize (if c=a∨c=b then op d a b else c)=c'
 cases c.testBit j<;>cases c.testBit (N+j)<;>cases c'.testBit j<;>cases c'.testBit (N+j)<;>simp
lemma gm {a b k t j n:ℕ}{d va vb:J}{U:I ℕ}(e:a≠b)(hl:Live R m T k t (insert (op d a b) U))(z:j∈insert a (insert b U))(h0:n∈insert a (insert b U))(h1:j=a->a∉U)(u:j=b->b∉U)(h2:n=a->a∉U)(v:n=b->b∉U)(h:ez N m T (insert a (insert b U)) j n va vb) : ez N m T (insert (op d a b) U) (if j=a∨j=b then op d a b else j) (if n=a∨n=b then op d a b else n) va vb:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · have v1:=i9 (A3 rfl) hl l1 z h1 u u1;have v2:=i9 (A3 rfl) hl l2 h0 h2 v u2;refine A3 ⟨i1,i2,l1,l2,?_,v1,v2,by rw[n8 e u1 v1,p1],by rw[n8 e u2 v2,p2]⟩;intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[c6,r a (by simp),r b (by simp)]
   · exact r w (by simp[hw])
 · have v1:=i9 (A3 rfl) hl l1 z h1 u u1;have v2:=i9 (A3 rfl) hl l2 h0 h2 v u2;refine A4 ⟨j1,j2,l1,l2,?_,v1,v2,by rw[kx e u1 v1,p1],by rw[kx e u2 v2,p2]⟩;intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[c6,r a (by simp),r b (by simp)]
   · exact r w (by simp[hw])
lemma fw {a b k t z c2:ℕ}{d:J}{U:I ℕ}(n:a≠b)(hl:Live R m T k t (insert (op d a b) U))(u:z∈insert a (insert b U))(v:c2∈insert a (insert b U))(h1:z=a->a∉U)(e:z=b->b∉U)(h2:c2=a->a∉U)(j:c2=b->b∉U)(h:ld N m T (insert a (insert b U)) z c2) : ld N m T (insert (op d a b) U) (if z=a∨z=b then op d a b else z) (if c2=a∨c2=b then op d a b else c2):=by
 rcases h with h|h|⟨ha1,hb1⟩
 · exact A3 (gm n hl u v h1 e h2 j h)
 · exact A4 (A3 (gm n hl u v h1 e h2 j h))
 · exact A4 (A4 ⟨gm n hl u v h1 e h2 j ha1,gm n hl u v h1 e h2 j hb1⟩)
lemma n9 {a b k t:ℕ}{d va vb:J}{U:I ℕ}(e:a≠b)(n:Live R m T k t (insert (op d a b) U))(j:a∉U)(hb:b∉U)(h:ez N m T (insert a (insert b U)) a b va vb) : d=!vb∧d=!va:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · have v1:=(i9 (A3 rfl) n l1 (by simp) (λ_=>j) (λ_=>hb) u1).1;have v2:=(i9 (A3 rfl) n l2 (by simp) (λ_=>j) (λ_=>hb) u2).1;simp only[true_or,or_true,if_true] at v1 v2;have e1:=r a (by simp);have e2:=r b (by simp);have n1:=u1.2 b (by simp) (D2 e);have n2:=u2.2 a (by simp) e;have s1:=u1.1;have s2:=u2.1;revert e1 e2 n1 n2 s1 s2 v1 v2 p1 p2;unfold b8;simp only[c6,B4]
   cases d<;>cases va<;>cases vb<;>simp<;>grind
 · have v1:=(i9 (A3 rfl) n l1 (by simp) (λ_=>j) (λ_=>hb) u1).1;have v2:=(i9 (A3 rfl) n l2 (by simp) (λ_=>j) (λ_=>hb) u2).1;simp only[true_or,or_true,if_true] at v1 v2;have e1:=r a (by simp);have e2:=r b (by simp);have n1:=u1.2 b (by simp) (D2 e);have n2:=u2.2 a (by simp) e;have s1:=u1.1;have s2:=u2.1;revert e1 e2 n1 n2 s1 s2 v1 v2 p1 p2;unfold b8;simp only[c6,B4]
   cases d<;>cases va<;>cases vb<;>simp<;>grind
lemma si {a b k t:ℕ}{d:J}{U:I ℕ}(e:a≠b)(n:Live R m T k t (insert (op d a b) U))(j:a∉U)(hb:b∉U)(h:ld N m T (insert a (insert b U)) a b):False:=by
 rcases h with h|h|⟨h1,h2⟩
 · have:=n9 e n j hb h;simp at this
 · have:=n9 e n j hb h;simp at this
 · have q1:=n9 e n j hb h1;have q2:=n9 e n j hb h2;simp_all
lemma p6 {u a c:ℕ}{U:I ℕ}(t:Live R m T u 0 (insert (a^^^m) U))(k:c∈insert a U)(hb:Bad N m T (insert a U) c):c=a∧a∈U:=by
 obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=hb
 by_cases h:c=a
 · subst c;refine⟨rfl,?_⟩;by_contra haU;have vi:=al li haU k ui;rw[if_pos rfl] at vi;have d:=dx t li (by simp) vi;rw[B6,pi,li.1] at d;simp at d
 · exfalso;have vj:=ay lj (λ e=>absurd e h) k uj;rw[if_neg h] at vj;have n:c∈U:=by simp at k;exact k.resolve_left h
   have d:=dx t lj (by simp[n]) vj;rw[pj] at d;simp at d
lemma ag3 {k:ℕ}{S:I ℕ}(u:Live R m T k 1 S)(hm:a0 m T k 1 (C m (S:Set ℕ))) : ∃ (x:ℕ) (f:ℕ->ℕ),S.card+x=k∧(∀ a∈S,Bad N m T S a->f a< x) ∧ ∀ a∈S,∀ b∈S,a≠b->Bad N m T S a->Bad N m T S b->ld N m T S a b->f a≠f b:=by
 generalize ht:1=t at u hm
 induction u with
 | stop=>omega
 | @un k0 t0 a U u _ =>
  obtain rfl:t0=0:=by omega
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh u hm (b6 _ _ (by simp[h]));have q5:=(hu.min u hm).size.1;rw[A1 hf] at q5
  by_cases ha:a∈U
  · have eS:insert a U=U:=B5 ha;refine⟨k0+1 - U.card,λ_=>0,by rw[eS];omega,λ c _ _=>by dsimp only;omega,?_⟩
    intro c1 h1 c2 h2 h12 hb1 hb2 _;have q1:=(p6 u h1 hb1).1;have q2:=(p6 u h2 hb2).1;exact absurd (q1.trans q2.symm) h12
  · refine⟨k0+1 - (U.card+1),λ_=>0,by rw[A1 ha];omega,?_,?_⟩
    · intro c hc hb;exact absurd (p6 u hc hb).2 ha
    · intro c1 h1 _ _ _ hb1 _ _;exact absurd (p6 u h1 hb1).2 ha
 | @bi k0 t0 d a b U hab hal u ih =>
  subst ht;have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have q0:op d a b∉insert a (insert b U):=λ h=>hu.fresh u hm (b6 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>q0 (by simp[h]);have h9:=hu.min u hm;obtain⟨x,f,hx,v,hc⟩:=ih rfl h9.2;rw[A1 hf] at hx;have mem:∀ {c:ℕ},c∈insert a (insert b U)->(if c=a∨c=b then op d a b else c)∈insert (op d a b) U:=λ h=>f3 h
  by_cases ha:a∈U
  · by_cases hb:b∈U
    · have eS:insert a (insert b U)=U:=by rw[B5 hb,B5 ha]
      refine⟨x+2,λ c=>if c=a then x+1 else if c=b then x else f c,by rw[eS];omega,?_,?_⟩
      · intro c hcS hbc;dsimp only
        by_cases q1:c=a
        · simp[q1]
        · by_cases q2:c=b
          · simp[q1,q2,D2 hab]
          · simp only[q1,q2,if_false];have h0:=i5 hab u hcS (λ e=>absurd e q1) (λ e=>absurd e q2) hbc;simp only[q1,q2,or_self,if_false] at h0;have:=v c (by rw[eS] at hcS;simp[hcS]) h0;omega
      · intro c1 h1 c2 h2 h12 hb1 hb2 hh
        by_cases q1:c1=a
        · have q2:c2≠a:=λ e=>h12 (q1.trans e.symm);dsimp only;simp only[q1,q2,if_true,if_false]
          by_cases q4:c2=b
          · simp[q4]
          · simp only[q4,if_false];have n:=i5 hab u h2 (λ e=>absurd e q2) (λ e=>absurd e q4) hb2;simp only[q2,q4,or_self,if_false] at n;have:=v c2 (by rw[eS] at h2;simp[h2]) n;omega
        · by_cases q2:c2=a
          · dsimp only;simp only[q1,q2,if_true,if_false]
            by_cases q3:c1=b
            · simp[q3]
            · simp only[q3,if_false];have j:=i5 hab u h1 (λ e=>absurd e q1) (λ e=>absurd e q3) hb1;simp only[q1,q3,or_self,if_false] at j;have:=v c1 (by rw[eS] at h1;simp[h1]) j;omega
          · by_cases q3:c1=b
            · have q4:c2≠b:=λ e=>h12 (q3.trans e.symm);dsimp only;simp only[q1,q2,q3,q4,if_true,if_false];have n:=i5 hab u h2 (λ e=>absurd e q2) (λ e=>absurd e q4) hb2;simp only[q2,q4,or_self,if_false] at n;have:=v c2 (by rw[eS] at h2;simp[h2]) n;simp only[D2 hab,if_false];omega
            · by_cases q4:c2=b
              · dsimp only;simp only[q1,q2,q3,q4,if_true,if_false];have j:=i5 hab u h1 (λ e=>absurd e q1) (λ e=>absurd e q3) hb1;simp only[q1,q3,or_self,if_false] at j;have:=v c1 (by rw[eS] at h1;simp[h1]) j;simp only[D2 hab,if_false];omega
              · dsimp only;simp only[q1,q2,q3,q4,if_false];have j:=i5 hab u h1 (λ e=>absurd e q1) (λ e=>absurd e q3) hb1;have n:=i5 hab u h2 (λ e=>absurd e q2) (λ e=>absurd e q4) hb2;have z:=fw hab u h1 h2 (λ e=>absurd e q1) (λ e=>absurd e q3) (λ e=>absurd e q2) (λ e=>absurd e q4) hh;simp only[q1,q2,q3,q4,or_self,if_false] at j n z;exact hc c1 (by rw[eS] at h1;simp[h1]) c2 (by rw[eS] at h2;simp[h2]) h12 j n z
    · have eS:insert a (insert b U)=insert b U:=B5 (by simp[ha]);refine⟨x+1,λ c=>if c=a then x else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[eS,A1 hb];omega
      · intro c hcS hbc;dsimp only;by_cases h4:c=a
        · simp[h4]
        · simp only[h4,if_false,G0];have h0:=i5 hab u hcS (λ e=>absurd e h4) (λ_=>hb) hbc;have:=v _ (mem hcS) h0;simp only[h4,G0] at this;omega
      · intro c1 h1 c2 h2 h12 hb1 hb2 hh
        by_cases q1:c1=a
        · have q2:c2≠a:=λ e=>h12 (q1.trans e.symm);dsimp only;simp only[q1,q2,if_true,if_false,G0];have n:=i5 hab u h2 (λ e=>absurd e q2) (λ_=>hb) hb2;have:=v _ (mem h2) n;simp only[q2,G0] at this;omega
        · by_cases q2:c2=a
          · dsimp only;simp only[q1,q2,if_true,if_false,G0];have j:=i5 hab u h1 (λ e=>absurd e q1) (λ_=>hb) hb1;have:=v _ (mem h1) j;simp only[q1,G0] at this;omega
          · dsimp only;simp only[q1,q2,if_false,G0];have j:=i5 hab u h1 (λ e=>absurd e q1) (λ_=>hb) hb1;have n:=i5 hab u h2 (λ e=>absurd e q2) (λ_=>hb) hb2;have z:=fw hab u h1 h2 (λ e=>absurd e q1) (λ_=>hb) (λ e=>absurd e q2) (λ_=>hb) hh;simp only[q1,q2,G0] at j n z;refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ j n z;have h6:c1=b∨c1∈U:=by rw[eS] at h1;simpa using h1
            have h7:c2=b∨c2∈U:=by rw[eS] at h2;simpa using h2
            split_ifs with p q q
            · exact absurd (p.trans q.symm) h12
            · intro e;exact hf (e ▸ h7.resolve_left q)
            · intro e;exact hf (e ▸ h6.resolve_left p)
            · exact h12
  · by_cases hb:b∈U
    · have eS:insert a (insert b U)=insert a U:=by rw[B5 hb]
      refine⟨x+1,λ c=>if c=b then x else f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[eS,A1 ha];omega
      · intro c hcS hcb;dsimp only;by_cases h3:c=b
        · simp[h3]
        · simp only[h3,if_false,E9];have h8:=i5 hab u hcS (λ_=>ha) (λ e=>absurd e h3) hcb;have:=v _ (mem hcS) h8;simp only[h3,E9] at this;omega
      · intro c1 h1 c2 h2 h12 hb1 hb2 hh
        by_cases q1:c1=b
        · have q2:c2≠b:=λ e=>h12 (q1.trans e.symm);dsimp only;simp only[q1,q2,if_true,if_false,E9];have n:=i5 hab u h2 (λ_=>ha) (λ e=>absurd e q2) hb2;have:=v _ (mem h2) n;simp only[q2,E9] at this;omega
        · by_cases q2:c2=b
          · dsimp only;simp only[q1,q2,if_true,if_false,E9];have j:=i5 hab u h1 (λ_=>ha) (λ e=>absurd e q1) hb1;have:=v _ (mem h1) j;simp only[q1,E9] at this;omega
          · dsimp only;simp only[q1,q2,if_false,E9];have j:=i5 hab u h1 (λ_=>ha) (λ e=>absurd e q1) hb1;have n:=i5 hab u h2 (λ_=>ha) (λ e=>absurd e q2) hb2;have z:=fw hab u h1 h2 (λ_=>ha) (λ e=>absurd e q1) (λ_=>ha) (λ e=>absurd e q2) hh;simp only[q1,q2,E9] at j n z;refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ j n z;have h6:c1=a∨c1∈U:=by rw[eS] at h1;simpa using h1
            have h7:c2=a∨c2∈U:=by rw[eS] at h2;simpa using h2
            split_ifs with p q q
            · exact absurd (p.trans q.symm) h12
            · intro e;exact hf (e ▸ h7.resolve_left q)
            · intro e;exact hf (e ▸ h6.resolve_left p)
            · exact h12
    · refine⟨x,λ c=>f (if c=a∨c=b then op d a b else c),?_,?_,?_⟩
      · rw[A1 (by simp[hab,ha]),A1 hb];omega
      · intro c hcS hbc;exact v _ (mem hcS) (i5 hab u hcS (λ_=>ha) (λ_=>hb) hbc)
      · intro c1 h1 c2 h2 h12 hb1 hb2 hh
        by_cases h5:(c1=a∨c1=b)∧(c2=a∨c2=b)
        · exfalso
          have:ld N m T (insert a (insert b U)) a b:=by
           rcases h5 with ⟨rfl|rfl,rfl|rfl⟩
           · exact absurd rfl h12
           · exact hh
           · exact hh.symm
           · exact absurd rfl h12
          exact si hab u ha hb this
        · exact hc _ (mem h1) _ (mem h2) (ds hf h1 h2 h12 h5)
           (i5 hab u h1 (λ_=>ha) (λ_=>hb) hb1)
           (i5 hab u h2 (λ_=>ha) (λ_=>hb) hb2)
           (fw hab u h1 h2 (λ_=>ha) (λ_=>hb) (λ_=>ha) (λ_=>hb) hh)
def j9 (N:ℕ)(p:Bool)(w i:ℕ):Bool := bif p then w.testBit i&&!w.testBit (N+i) else !w.testBit i&&w.testBit (N+i)
def gz (N:ℕ)(π:ℕ->Bool)(S:Finset ℕ)(a i:ℕ):Prop := j9 N (π a) a i=true∧∀ c∈S,c≠a->j9 N (π c) c i=false
lemma i0 {p:J}{w i:ℕ}(h:j9 N p w i=true):b8 N true w i=true:=by revert h;unfold j9 b8;cases p<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
lemma x6 {p:J}{w i:ℕ}(h:j9 N p w i=true):w.testBit i=p:=by revert h;unfold j9;cases p<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
lemma la {k t:ℕ}{S:I ℕ}(hl:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1) : ∃ π:ℕ->J, (∀ i,Lg N m T i->∃ w∈S,j9 N (π w) w i=true) ∧ (∀ {i1 i2 j1 j2 a b:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 -> a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> gz N π S a i1->gz N π S b i2->gz N π S a j1->gz N π S b j2->False) ∧ (t=0->∀ w∈S,π w=true) ∧ (t=1->∀ {i1 i2 j1 j2 a b1 b2:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 -> a∈S->b1∈S->b2∈S->π a=true->π b1=false->π b2=false -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> gz N π S a i1->gz N π S b1 i2->gz N π S a j1->gz N π S b2 j2->False):=by
 induction hl with
 | stop =>
  refine⟨λ_=>true,λ i hi=>⟨T,by simp,by simp[j9,hi.2.2.1,hi.2.2.2]⟩,?_,λ_ _ _=>rfl,λ h=>by omega⟩
  intro _ _ _ _ a b _ _ _ _ ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U hl ih =>
  obtain⟨ha,hf,hc',h4⟩:=jz hl hm (by omega);obtain⟨π',hcov',hrect',ht0',_⟩:=ih h4.2 hc';let π:ℕ->J:=λ c=>if c=a then !π' (a^^^m) else π' c
  have h5:∀ {i:ℕ},Lg N m T i->j9 N (!π' (a^^^m)) a i=j9 N (π' (a^^^m)) (a^^^m) i:=by
   intro i hi;unfold j9;simp only[B6,hi.1,hi.2.1]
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
  have j:∀ {c i:ℕ},Lg N m T i->c∈insert a U->gz N π (insert a U) c i ->
    gz N π' (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
   intro c i hi hcS hu
   by_cases h3:c=a
   · subst c;rw[if_pos rfl];refine⟨by have h1:=hu.1;simp only[π,if_pos rfl] at h1;rwa[<-h5 hi],λ x hx hne'=>?_⟩;simp only[A6] at hx;have h8:x∈U:=hx.resolve_left hne';have h9:x≠a:=λ e=>ha (e ▸ h8);have h2:=hu.2 x (by simp[h8]) h9;simpa only [π,if_neg h9] using h2
   · rw[if_neg h3];refine⟨by have h1:=hu.1;simpa only [π,if_neg h3] using h1,λ x hx hne'=>?_⟩;simp only[A6] at hx
     rcases hx with rfl|h8
     · have h2:=hu.2 a (by simp) (D2 h3);simp only[π,if_pos rfl] at h2;rwa[<-h5 hi]
     · have h9:x≠a:=λ e=>ha (e ▸ h8);have h2:=hu.2 x (by simp[h8]) hne';simpa only [π,if_neg h9] using h2
  have v:∀ {i1 i2 j1 j2 c1 c2:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 ->
    c1∈insert a U->c2∈insert a U->c1≠c2 ->
    (∀ w∈insert a U,w.testBit i1=w.testBit i2)->(∀ w∈insert a U,w.testBit (N+j1)=w.testBit (N+j2)) ->
    gz N π (insert a U) c1 i1->gz N π (insert a U) c2 i2->gz N π (insert a U) c1 j1->gz N π (insert a U) c2 j2->False:=by
   intro i1 i2 j1 j2 c1 c2 l1 l2 l3 l4 h1 h2 h12 r1 r2 u1 u2 u3 u4
   refine hrect' l1 l2 l3 l4 (q1 h1) (q1 h2) (a4 h1 h2 h12) ?_ ?_
    (j l1 h1 u1) (j l2 h2 u2) (j l3 h1 u3) (j l4 h2 u4)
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
  obtain⟨hx,hy,hf,hc',h4⟩:=cq hxy hal hl hm (by omega);obtain⟨π',hcov',hrect',ht0',ht1'⟩:=ih h4.2 hc';let π:ℕ->J:=λ c=>if c=x∨c=y then π' (op d x y) else π' c
  have n:∀ c,π c=π' (if c=x∨c=y then op d x y else c):=by intro c;dsimp only[π];split_ifs<;>rfl
  have j:∀ {c i:ℕ},Lg N m T i->c∈insert x (insert y U)->gz N π (insert x (insert y U)) c i ->
    gz N π' (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i:=by
   intro c i hi hcS hu
   by_cases h0:c=x∨c=y
   · rw[if_pos h0]
     have hU:∀ w∈U,j9 N (π' w) w i=false:=by
      intro w hw;have h6:w≠x:=λ e=>hx (e ▸ hw);have h7:w≠y:=λ e=>hy (e ▸ hw);have b3:w≠c:=by rintro rfl;rcases h0 with rfl|rfl;exacts [hx hw,hy hw]
      have h2:=hu.2 w (by simp[hw]) b3;simpa only [π,h6,h7,or_self,if_false] using h2
     obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A6] at hw
     rcases hw with rfl|hw
     · refine⟨hs,λ z hz hne'=>?_⟩;simp only[A6] at hz;exact hU z (hz.resolve_left hne')
     · rw[hU w hw] at hs;simp at hs
   · rw[if_neg h0];push Not at h0;refine⟨by have h1:=hu.1;simpa only [π,h0.1,h0.2,or_self,if_false] using h1,λ w hw hne'=>?_⟩;simp only[A6] at hw
     rcases hw with rfl|hw
     · have a1:=hu.2 x (by simp) (D2 h0.1);have a3:=hu.2 y (by simp) (D2 h0.2);simp only[π,true_or,or_true,if_true] at a1 a3;revert a1 a3;unfold j9;simp only[c6]
       cases π' (op d x y)<;>cases d<;>cases x.testBit i<;>cases x.testBit (N+i) <;>
        cases y.testBit i<;>cases y.testBit (N+i)<;>simp
     · have h6:w≠x:=λ e=>hx (e ▸ hw);have h7:w≠y:=λ e=>hy (e ▸ hw);have h2:=hu.2 w (by simp[hw]) hne';simpa only [π,h6,h7,or_self,if_false] using h2
  refine⟨π,λ i hi=>?_,?_,?_,?_⟩
  · obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A6] at hw
    rcases hw with rfl|hw
    · by_cases a2:j9 N (π' (op d x y)) x i=true
      · exact⟨x,by simp,by simpa only [π,true_or,if_true] using a2⟩
      · refine⟨y,by simp,?_⟩;simp only[π,or_true,if_true];revert hs a2;unfold j9;simp only[c6]
        cases π' (op d x y)<;>cases d<;>cases x.testBit i<;>cases x.testBit (N+i) <;>
         cases y.testBit i<;>cases y.testBit (N+i)<;>simp
    · have h6:w≠x:=λ e=>hx (e ▸ hw);have h7:w≠y:=λ e=>hy (e ▸ hw);exact⟨w,by simp[hw],by simpa only [π,h6,h7,or_self,if_false] using hs⟩
  · intro i1 i2 j1 j2 c1 c2 l1 l2 l3 l4 h1 h2 h12 r1 r2 u1 u2 u3 u4
    by_cases u:(c1=x∨c1=y)∧(c2=x∨c2=y)
    · have v1:=(j l1 h1 u1).1;have v2:=(j l2 h2 u2).1;have v3:=(j l3 h1 u3).1;have v4:=(j l4 h2 u4).1;rw[if_pos u.1] at v1 v3;rw[if_pos u.2] at v2 v4
      have q2:op d x y=op d c1 c2:=by
       rcases u with ⟨rfl|rfl,rfl|rfl⟩
       · exact absurd rfl h12
       · rfl
       · exact f8 _ _ _
       · exact absurd rfl h12
      have q3:π c1=π' (op d c1 c2):=by rw[<-q2];simp only[π,u.1,if_true]
      have q4:π c2=π' (op d c1 c2):=by rw[<-q2];simp only[π,u.2,if_true]
      rw[q2] at v1 v2 v3 v4;have e1:=r1 c2 h2;have e2:=r2 c2 h2;have n1:=u1.2 c2 h2 (D2 h12);have n3:=u3.2 c2 h2 (D2 h12);have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;rw[q3] at s1 s3;rw[q4] at s2 s4 n1 n3;revert e1 e2 n1 n3 s1 s2 s3 s4 v1 v2 v3 v4;unfold j9;simp only[c6]
      cases π' (op d c1 c2)<;>cases d<;>simp<;>grind
    · refine hrect' l1 l2 l3 l4 (f3 h1) (f3 h2) (ds hf h1 h2 h12 u) ?_ ?_
       (j l1 h1 u1) (j l2 h2 u2) (j l3 h1 u3) (j l4 h2 u4)
      · intro w hw;simp at hw
        rcases hw with rfl|hw
        · simp only[c6,r1 x (by simp),r1 y (by simp)]
        · exact r1 w (by simp[hw])
      · intro w hw;simp at hw
        rcases hw with rfl|hw
        · simp only[c6,r2 x (by simp),r2 y (by simp)]
        · exact r2 w (by simp[hw])
  · intro q5 w hw;rw[n];exact ht0' q5 _ (f3 hw)
  · intro q8 i1 i2 j1 j2 c b1 b2 l1 l2 l3 l4 hcS hb1 hb2 hpc hpb1 hpb2 r1 r2 u1 u2 u3 u4
    refine ht1' q8 l1 l2 l3 l4 (f3 hcS) (f3 hb1) (f3 hb2)
     (by rwa[<-n]) (by rwa[<-n]) (by rwa[<-n]) ?_ ?_
     (j l1 hcS u1) (j l2 hb1 u2) (j l3 hcS u3) (j l4 hb2 u4)
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[c6,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[c6,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
lemma dh {k0:ℕ}{d:J}{x y:ℕ}{U:I ℕ}(h4:x≠y)(y1:Al R d x y)(h5:Live R m T k0 1 (insert (op d x y) U))(hm:a0 m T (k0+1) 1 (C m ((insert x (insert y U):I ℕ):Set ℕ)))(b0:x∈U)(q3:y∉U)(hc:(insert x (insert y U)).card+1=k0+1){w0 a b:ℕ}(w1:w0∈insert x (insert y U))(q7:Bad N m T (insert x (insert y U)) w0)(ha:a∈insert x (insert y U))(hb:b∈insert x (insert y U))(q4:a≠b)(a4:Ht N m T true (insert x (insert y U)) a b):False:=by
 have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨h4,U,rfl,rfl,y1⟩;have z0:op d x y∉insert x (insert y U):=λ h=>hu.fresh h5 hm (b6 _ _ (by simpa using h));have hf:op d x y∉U:=λ h=>z0 (by simp[h]);have eS:insert x (insert y U)=insert y U:=B5 (by simp[b0]);have h8:=hu.min h5 hm
 have u:(insert (op d x y) U).card+1=k0+1:=by rw[A1 hf];rw[eS,A1 q3] at hc;omega
 have hw0x:w0=x:=by by_contra hne;obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=i5 h4 h5 w1 (λ e=>absurd e hne) (λ_=>q3) q7;have t:=ky h5 h8.2 u li lj (f3 w1) ui uj;rw[pi,pj] at t;simp at t
 subst w0;obtain⟨π,hcov',hrect',-⟩:=la h5 h8.2 u
 have h3:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) x i ->
   (π x=x.testBit i∧j9 N (π x) x i=true) ∨
   (π (op d x y)=x.testBit i∧j9 N (π (op d x y)) (op d x y) i=true):=by
  intro i hi uxi;obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A6] at hw
  rcases hw with rfl|hw
  · right;have g1:=i0 hs;have c3:=x6 hs;have t:=my uxi.1 (uxi.2 y (by simp) (D2 h4)) g1;rw[c3] at t;exact⟨t,hs⟩
  · by_cases q0:w=x
    · subst w;left;exact⟨(x6 hs).symm,hs⟩
    · exfalso;have:=uxi.2 w (by simp[hw]) q0;rw[i0 hs] at this;simp at this
 have h6:π x≠π (op d x y):=by
  obtain⟨ip,ineg,z3,b1,uip,c1,pip,b2⟩:=q7;have h1:=h3 z3 uip;rw[pip] at h1;have h2:=h3 b1 c1;rw[b2] at h2
  rcases h1 with ⟨p1,_⟩|⟨p1,_⟩<;>rcases h2 with ⟨p2,_⟩|⟨p2,_⟩<;>simp_all
 have h0:∀ {c:ℕ},c∈insert x (insert y U)->x≠c->Ht N m T true (insert x (insert y U)) x c->False:=by
  intro c hcS hxc hht';obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hht'
  have u0:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) x i ->
    gz N π (insert (op d x y) U) (if π x=x.testBit i then x else op d x y) i:=by
   intro i hi uxi
   have hU:∀ w∈U,w≠x->j9 N (π w) w i=false:=by intro w hw q0;by_contra n;rw[G2] at n;have:=uxi.2 w (by simp[hw]) q0;rw[i0 n] at this;simp at this
   have q5:π x≠x.testBit i->j9 N (π x) x i=false:=by intro k;by_contra n;rw[G2] at n;exact k (x6 n).symm
   have h9:π (op d x y)≠x.testBit i->j9 N (π (op d x y)) (op d x y) i=false:=by intro k;by_contra n;rw[G2] at n;have t:=my uxi.1 (uxi.2 y (by simp) (D2 h4)) (i0 n);rw[x6 n] at t;exact k t
   rcases h3 hi uxi with ⟨q1,q2⟩|⟨q1,q2⟩
   · rw[if_pos q1];refine⟨q2,λ w hw k=>?_⟩;simp only[A6] at hw
     rcases hw with rfl|hw
     · exact h9 (by rw[<-q1];exact h6.symm)
     · exact hU w hw k
   · have w2:π x≠x.testBit i:=by rw[<-q1];exact h6
     rw[if_neg w2];refine⟨q2,λ w hw k=>?_⟩;simp only[A6] at hw
     rcases hw with rfl|hw
     · exact absurd rfl k
     · by_cases q0:w=x
       · subst w;exact q5 w2
       · exact hU w hw q0
  have g2:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) c i ->
    gz N π (insert (op d x y) U) (if c=y then op d x y else c) i:=by
   intro i hi uci;have v:=i9 (A3 rfl) h5 hi hcS (λ e=>absurd e hxc.symm) (λ_=>q3) uci;simp only[hxc.symm,G0] at v;obtain⟨w,hw,hs⟩:=hcov' i hi
   have hweq:w=(if c=y then op d x y else c):=by by_contra k;have:=v.2 w hw k;rw[i0 hs] at this;simp at this
   subst w;refine⟨hs,λ z hz k=>?_⟩;by_contra n;rw[G2] at n;have:=v.2 z hz k;rw[i0 n] at this;simp at this
  have x0:=u0 l1 u1;have c2:=u0 l3 u3;rw[<-p1] at c2;have b3:=g2 l2 u2;have c0:=g2 l4 u4;let zx:=if π x=x.testBit i1 then x else op d x y;let zc:=if c=y then op d x y else c;have z2:zx∈insert (op d x y) U:=by dsimp only[zx];split_ifs<;>simp[b0]
  have z1:zc∈insert (op d x y) U:=by
   have n:c=y∨c∈U:=by rw[eS] at hcS;simpa using hcS
   dsimp only[zc];split_ifs with h;simp;simp[n.resolve_left h]
  by_cases h7:zx=zc
  · have q6:zx=op d x y∧c=y:=by
     dsimp only[zx,zc] at h7;have n:c=y∨c∈U:=by rw[eS] at hcS;simpa using hcS
     split_ifs at h7 with q1 q2 q2
     · exfalso;exact hf (h7 ▸ b0)
     · exact absurd h7 hxc
     · exact⟨by dsimp only[zx];rw[if_neg q1],q2⟩
     · exfalso;exact hf (h7.symm ▸ n.resolve_left q2)
    obtain⟨hzx',hcy⟩:=q6;subst c;have q8:gz N π (insert (op d x y) U) zx i1:=x0;have a1:gz N π (insert (op d x y) U) zx j1:=c2;rw[hzx'] at q8 a1;have v1:b8 N true (op d x y) i1=true:=i0 q8.1;have v3:b8 N true (op d x y) j1=true:=i0 a1.1;have v2:b8 N true (op d x y) i2=true:=i0 (by simp only[if_pos rfl] at b3;exact b3.1);have v4:b8 N true (op d x y) j2=true:=i0 (by simp only[if_pos rfl] at c0;exact c0.1);have e1:=r1 x (by simp);have e2:=r2 x (by simp);have x1:=r1 y (by simp);have x2:=r2 y (by simp);have n1:=u1.2 y (by simp) (D2 h4);have n3:=u3.2 y (by simp) (D2 h4);have n2:=u2.2 x (by simp) h4;have n4:=u4.2 x (by simp) h4;have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;revert e1 e2 x1 x2 n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2;unfold b8;simp only[c6,B4]
    cases d<;>simp<;>grind
  · refine hrect' l1 l2 l3 l4 z2 z1 h7 ?_ ?_ x0 b3 c2 c0
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[c6,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[c6,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
 by_cases a2:a=x
 · subst a;exact h0 hb q4 a4
 · by_cases a3:b=x
   · subst b;exact h0 ha q4.symm a4.symm
   · have c4:=iz h4 (A3 rfl) h5 ha hb (λ e=>absurd e a2) (λ_=>q3) (λ e=>absurd e a3) (λ_=>q3) a4;simp only[a2,a3,G0] at c4;have x8:a=y∨a∈U:=by rw[eS] at ha;simpa using ha
     have y2:b=y∨b∈U:=by rw[eS] at hb;simpa using hb
     have k:(if a=y then op d x y else a)≠(if b=y then op d x y else b):=by
      split_ifs with p q q
      · exact absurd (p.trans q.symm) q4
      · intro e;exact hf (e ▸ y2.resolve_left q)
      · intro e;exact hf (e ▸ x8.resolve_left p)
      · exact q4
     obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,_,_⟩:=c4;exact ag1 h5 h8.2 u l1 l2 l3 l4 (by simpa[a2] using f3 ha) (by simpa[a3] using f3 hb) k r1 r2 u1 u2 u3 u4
lemma xz {k:ℕ}{S:I ℕ}(hl:Live R m T k 1 S) : a0 m T k 1 (C m (S:Set ℕ))->S.card+1=k -> ∀ {w0 a b:ℕ},w0∈S->Bad N m T S w0 -> a∈S->b∈S->a≠b->Ht N m T true S a b->False:=by
 generalize ht:1=t at hl
 induction hl with
 | stop=>omega
 | @un k0 t0 x U hl _ =>
  obtain rfl:t0=0:=by omega
  intro hm hc w0 a b hw0 hbad ha hb hab hht;have hu:Un m x (insert x U) (insert (x^^^m) U):=⟨U,rfl,rfl⟩;have hf:x^^^m∉U:=λ h=>hu.fresh hl hm (b6 _ _ (by simp[h]));have j:x∈U:=(p6 hl hw0 hbad).2;have eS:insert x U=U:=B5 j;have h3:=hu.min hl hm
  have h4:(insert (x^^^m) U).card=k0+1:=by rw[A1 hf];rw[eS] at hc;omega
  obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hht
  have tr:∀ {c i:ℕ},Lg N m T i->c∈insert x U->Uq N true (insert x U) c i ->
    Uq N false (insert (x^^^m) U) (if c=x then (if x.testBit i then x else x^^^m) else c) i:=by
   intro c i hi hcS uci
   by_cases h7:c=x
   · subst c;rw[if_pos rfl]
     have q0:∀ w∈U,w≠x->b8 N false w i=false:=by intro w hw h8;have h2:=uci.2 w (by simp[hw]) h8;revert h2;unfold b8;cases w.testBit i<;>cases w.testBit (N+i)<;>simp
     cases h5:x.testBit i with
     | true =>
      rw[if_pos rfl]
      have h9:b8 N false x i=true:=by have h1:=uci.1;revert h1;unfold b8;simp[h5]
      refine⟨h9,λ w hw hne'=>?_⟩;simp only[A6] at hw
      rcases hw with rfl|hw
      · simp[b8,B6,h5,hi.1]
      · exact q0 w hw hne'
     | false =>
      rw[if_neg (by simp)]
      have h9:b8 N false (x^^^m) i=true:=by have h1:=uci.1;revert h1;unfold b8;simp[B6,h5,hi.1,hi.2.1]
      refine⟨h9,λ w hw hne'=>?_⟩;simp only[A6] at hw
      rcases hw with rfl|hw
      · exact absurd rfl hne'
      · by_cases h8:w=x
        · subst w;simp[b8,h5]
        · exact q0 w hw h8
   · rw[if_neg h7];have v:=ay hi (λ e=>absurd e h7) hcS uci;rw[if_neg h7] at v;rw[eS] at hcS;exact sc hl hi (by simp[hcS]) v
  have v1:=tr l1 ha u1;have v2:=tr l2 hb u2;have v3:=tr l3 ha u3;have v4:=tr l4 hb u4
  have e3:(if a=x then if x.testBit j1=true then x else x^^^m else a) =
    (if a=x then if x.testBit i1=true then x else x^^^m else a):=by
   by_cases n:a=x
   · rw[if_pos n,if_pos n];rw[n] at p1;rw[p1]
   · rw[if_neg n,if_neg n]
  have e4:(if b=x then if x.testBit j2=true then x else x^^^m else b) =
    (if b=x then if x.testBit i2=true then x else x^^^m else b):=by
   by_cases u:b=x
   · rw[if_pos u,if_pos u];rw[u] at p2;rw[p2]
   · rw[if_neg u,if_neg u]
  rw[e3] at v3;rw[e4] at v4
  have q1:(if a=x then if x.testBit i1=true then x else x^^^m else a)∈insert (x^^^m) U:=by rw[eS] at ha;split_ifs<;>simp[ha,j]
  have q2:(if b=x then if x.testBit i2=true then x else x^^^m else b)∈insert (x^^^m) U:=by rw[eS] at hb;split_ifs<;>simp[hb,j]
  have h0:(if a=x then if x.testBit i1=true then x else x^^^m else a) ≠
    (if b=x then if x.testBit i2=true then x else x^^^m else b):=by
   rw[eS] at ha hb
   by_cases n:a=x
   · have u:b≠x:=λ e=>hab (n.trans e.symm);rw[if_pos n,if_neg u]
     split_ifs
     · exact λ e=>u e.symm
     · intro e;exact hf (e ▸ hb)
   · by_cases u:b=x
     · rw[if_neg n,if_pos u]
       split_ifs
       · exact n
       · intro e;exact hf (e.symm ▸ ha)
     · rw[if_neg n,if_neg u];exact hab
  refine ag0 hl h3.2 h4 l1 l2 l3 l4 q1 q2 h0 ?_ ?_ v1 v2 v3 v4
  · intro w hw;simp at hw
    rcases hw with rfl|hw
    · simp[r1 x (by simp),l1.1,l2.1]
    · exact r1 w (by simp[hw])
  · intro w hw;simp at hw
    rcases hw with rfl|hw
    · simp[r2 x (by simp),l3.2.1,l4.2.1]
    · exact r2 w (by simp[hw])
 | @bi k0 t0 d x y U hxy hal hl ih =>
  subst ht;intro hm hc w0 a b hw0 hbad ha hb hab hht;have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨hxy,U,rfl,rfl,hal⟩;have q4:op d x y∉insert x (insert y U):=λ h=>hu.fresh hl hm (b6 _ _ (by simpa using h));have hf:op d x y∉U:=λ h=>q4 (by simp[h]);have h3:=hu.min hl hm
  by_cases j:x∈U
  · by_cases z:y∈U
    · have eS:insert x (insert y U)=U:=by rw[B5 z,B5 j]
      have q5:=h3.size.1;rw[A1 hf] at q5;rw[eS] at hc;omega
    · exact dh hxy hal hl hm j z hc hw0 hbad ha hb hab hht
  · by_cases z:y∈U
    · have h6:insert x (insert y U)=insert y (insert x U):=E4 _ _ _;rw[f8] at hl;rw[h6] at hm hc hw0 hbad ha hb hht;exact dh hxy.symm hal.symm hl hm z j hc hw0 hbad ha hb hab hht
    · have q3:(insert (op d x y) U).card+1=k0:=by
       rw[A1 (by simp[hxy,j]),A1 z] at hc;rw[A1 hf];omega
      by_cases h0:(a=x∨a=y)∧(b=x∨b=y)
      · have:Ht N m T true (insert x (insert y U)) x y:=by
         rcases h0 with ⟨rfl|rfl,rfl|rfl⟩
         · exact absurd rfl hab
         · exact hht
         · exact hht.symm
         · exact absurd rfl hab
        exact qt hxy (A3 rfl) hl j z this
      · exact ih rfl h3.2 q3 (f3 hw0) (i5 hxy hl hw0 (λ_=>j) (λ_=>z) hbad)
         (f3 ha) (f3 hb) (ds hf ha hb hab h0)
         (iz hxy (A3 rfl) hl ha hb (λ_=>j) (λ_=>z) (λ_=>j) (λ_=>z) hht)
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
def NN : Nat:=0x25a
def AA : Nat:=0x1fd5ad6edbffb76eb75d7feebb7feed75ffaeebbb7feeeffdb7fedffbff7ffb7ffb6db6dfff56db6dfff756eeb6db6fffbbb575fff6b7ffd5775ab700000000000000000000000000000000
def HX : Nat:=0x8004800492492000a924920008a91149249000444a8a000948002a88a54800000000000000000000000000000000
def HY : Nat:=0x202a52912400489148a2801144801128a0051144480111002480120040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable section core
def te (l s a b c r:Nat):W := (λ p=>(λ q=>(λ pq=>⟨s,a,b,c,r,p,q,Nat.xor p pq,Nat.xor q pq⟩) (Nat.land p q)) (Nat.land (Nat.shiftRight s NN) l)) (Nat.land s l)
def tx (d:Bool)(w:W):Nat:=@Bool.rec (λ_=>Nat) w.sp0 (Nat.lor w.sp0 w.spN) d
def jy (d:Bool)(v:List W):Nat->Nat->Nat := @List.rec _ (λ_=>Nat->Nat->Nat) (λ_ b=>b) (λ w _ ih a b=>(λ u=>ih (Nat.lor a u) (Nat.lor b (Nat.land a u))) (tx d w)) v
def dz (d:Bool)(l:Nat)(v:List W):Nat:=Nat.xor l (jy d v 0 0)
def k4 (v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ_ _ ih=>Nat.succ ih) v
def ag4 (d:Bool)(v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ w _ ih=>Nat.lor (tx d w) ih) v
def aj1 (v:List W):List Nat:=@List.rec _ (λ_=>List Nat) [] (λ w _ ih=>w.c :: ih) v
def st (n:Nat)(f:Nat->Bool):Bool:=@Nat.rec (λ_=>Bool) (f 0) (λ m _=>f m) (Nat.add n 1)
def sp (d:Bool)(l s:Nat):Nat := @Bool.rec (λ_=>Nat) ((λ x=>Nat.xor x (Nat.land x (Nat.shiftRight s NN))) (Nat.land s l)) (Nat.land (Nat.xor s (Nat.shiftRight s NN)) l) d
def cov (d:Bool)(l:Nat)(v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>Nat.lor (sp d l w.s) ih) v
def s8 (d:Bool)(l:Nat)(v:List W):Nat->Nat->Nat := @List.rec _ (λ_=>Nat->Nat->Nat) (λ_ b=>b) (λ w _ ih a b=>(λ u=>ih (Nat.lor a u) (Nat.lor b (Nat.land a u))) (sp d l w.s)) v
def lc (d:Bool)(l:Nat)(v:List W):Nat:=s8 d l v 0 0
def p8 (f e:Nat):Bool:=@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land (Nat.land f e) HY) 0)) false (Nat.beq (Nat.land (Nat.land f HX) e) 0)
def u8 (f:Nat)(m:List Nat):Bool:=(@List.rec _ (λ_=>Bool) (false) (λ e _ ih=>(@Bool.rec (λ_=>Bool) (ih) (true) (p8 f e))) (m))
def ql (d:Bool)(l o:Nat)(w:W):Nat:=Nat.add (Nat.land (sp d l w.s) o) AA
def eh (d:Bool)(l o:Nat)(w:W):Nat := (λ u=>@Bool.rec (λ_=>Nat) (Nat.add u AA) (@Bool.rec (λ_=>Nat) (Nat.add u AA) (ql true l o w) (Nat.beq u 0)) d) (Nat.land (sp false l w.s) o)
def vd (x y:List Nat):List Nat:=@List.rec _ (λ_=>List Nat) y (λ e _ ih=>e :: ih) x
def ab4 (m:List Nat):Bool:=@List.rec _ (λ_=>Bool) false (λ f t ih=>@Bool.rec (λ_=>Bool) ih true (u8 f t)) m
def qk (f:Nat)(m:List Nat):List Nat := @List.rec _ (λ_=>List Nat) [] (λ e _ ih=>@Bool.rec (λ_=>List Nat) ih (e :: ih) (p8 f e)) m
def ak6 (m:List Nat):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (ab4 (qk f t))) t1) t) m
def yk (m:List Nat):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (ak6 (qk f t))) t2) t1) t) m
def yl (m:List Nat):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ t3 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (yk (qk f t))) t3) t2) t1) t) m
def ab5 (m:List Nat):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ t3 _ => @List.rec _ (λ_=>Bool) false (λ_ t4 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (yl (qk f t))) t4) t3) t2) t1) t) m
def cg (xs:List Nat):Bool:=@List.rec _ (λ_=>Bool) true (λ_ _ _=>false) xs
def l0 (xs:List Nat):Bool:=@List.rec _ (λ_=>Bool) true (λ_ t _=>cg t) xs
def dl (xs:List Nat):Bool:=@List.rec _ (λ_=>Bool) true (λ_ t _=>l0 t) xs
def l6 (cs:List Cm):Bool->Bool := @List.rec _ (λ_=>Bool->Bool) (λ_=>true) (λ c _ ih s=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (ih true) (l0 c.b)) (ih true) (l0 c.a)) false s) (ih s) (cg c.b)) cs
def ch (k:List Cm->Nat)(f:Nat)(cs:List Cm):List Nat->List Nat->List Cm->Nat := @List.rec _ (λ_=>List Nat->List Nat->List Cm->Nat) (λ S O R=>k (⟨S,O⟩ :: R)) (λ c _ ih S O R=>@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (ih S O (c :: R)) (ih (vd c.a S) (vd c.b O) R) (u8 f c.b)) (@Bool.rec (λ_=>Nat) (ih (vd c.b S) (vd c.a O) R) 0 (u8 f c.b)) (u8 f c.a)) cs
def pv (m:List Nat):List Cm->Nat := @List.rec _ (λ_=>List Cm->Nat) (λ cs=>@Bool.rec (λ_=>Nat) 2 1 (l6 cs false)) (λ f _ ih cs=>ch ih f cs [f] [] []) m
def cl (d:Bool)(o:Nat)(v:List W):List Nat->Bool := @List.rec _ (λ_=>List Nat->Bool) (λ_=>false) (λ w _ ih m=>(λ u=>@Bool.rec (λ_=>Bool) ((λ f=>@Bool.rec (λ_=>Bool) (ih (f :: m)) true (u8 f m)) (Nat.add u AA)) (ih m) (Nat.beq u 0)) (Nat.land (tx d w) o)) v
def n5 (d:Bool)(o:Nat)(v:List W):List Nat := @List.rec _ (λ_=>List Nat) [] (λ w _ ih=>(λ u0 => @Bool.rec (λ_=>List Nat) (Nat.add u0 AA :: ih) (@Bool.rec (λ_=>List Nat) ih ((λ u1=>@Bool.rec (λ_=>List Nat) (Nat.add u1 AA :: ih) ih (Nat.beq u1 0)) (Nat.land w.spN o)) d) (Nat.beq u0 0)) (Nat.land w.sp0 o)) v
def mkX (d:Bool)(_l o:Nat)(v:List W):List X := @List.rec _ (λ_=>List X) [] (λ w _ ih=>⟨w,w.s,w.p,w.q,Nat.land (tx d w) o⟩ :: ih) v
def rm (x y:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w _ ih h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def du (x:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w _ ih h=>@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (ih h) (Nat.beq w.s x)) v
def kd (o:W)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h [o]) (λ w t ih h=>@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (@Bool.rec (λ_=>Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def c7 (f:Nat->List W->Bool)(g:Nat)(mk:(List W->Bool)->Bool)(z:Nat):Bool := @Bool.rec (λ_=>Bool) false (st z (λ z=>mk (f z))) (Nat.beq (Nat.land z g) g)
def ad7 (f:Nat->List W->Bool)(g e n z x y a c':Nat)(oa oc:Bool)(r0:List W):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false ((λ za => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (c7 f g (du a r0) (Nat.sub z y)) oa) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (c7 f g (λ h=>h r0) (Nat.sub za y)) (Nat.ble (Nat.succ (Nat.succ n)) e)) true (@Bool.rec (λ_=>Bool) false (c7 f g (du a r0) (Nat.sub z y)) oa)) true (@Bool.rec (λ_=>Bool) false (du c' r0 (f za)) oc)) (Nat.beq (Nat.land za g) g)) (Nat.sub z x)) (Nat.ble (Nat.succ n) e)) true (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (rm a c' r0 (f z)) oc) oa)
def u9 (nr:Nat)(f:Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := (λ w=>(λ z0=>(λ zb => @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) ((λ pq=>kd ⟨s,x,y,w,nr,p,q,Nat.xor p pq,Nat.xor q pq⟩ v (ad7 f g e n z0 a.c c.c a.s c.s oa oc)) (Nat.land p q)) false (Nat.beq s m)) false (Nat.beq s 0)) (Nat.beq (Nat.land zb g) g)) (@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub z0 a.c) c.c) (Nat.sub z0 a.c) oc) (@Bool.rec (λ_=>Nat) (Nat.sub z0 c.c) z0 oc) oa)) (Nat.sub (Nat.add z (Nat.land a.c c.c)) w)) (Nat.lor x y)
def mid (f:Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := u9 0 f m g e n z v a c oa oc s p q x y
def oaF (u s':Nat):Bool:=@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land u s') u) true (Nat.beq u 0)
def oaT (u q':Nat):Bool:=@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land u q') 0) true (Nat.beq u 0)
def f0 (h:W->W->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (h a c true true s p q x y) oc) oa
def f1 (h:W->W->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (h a c false true s p q x y) oc) (h a c true oc s p q x y) oa
def f2 (h:W->W->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool:=h a c oa oc s p q x y
def m7 (h:W->W->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:X):Bool := X.rec (motive:=λ_=>Bool) (λ a s p q u=>X.rec (motive:=λ_=>Bool) (λ c s' p' q' u'=>(@Bool.rec (λ_=>Bool) (h a c (oaT u q') (oaT u' q) (Nat.lor s s') (Nat.lor p p') (Nat.lor q q') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (oaF u p') (oaF u' p) (Nat.land s s') (Nat.land p p') (Nat.land q q') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def l7 (p:X->Bool)(xs:List X):Bool:=(@List.rec _ (λ_=>Bool) (false) (λ c _ jh=>(@Bool.rec (λ_=>Bool) (jh) (true) (p c))) (xs))
def rc (h:X->X->Bool)(xs:List X):Bool := (@List.rec _ (λ_=>Bool) (false) (λ a r ih=>(@Bool.rec (λ_=>Bool) (ih) (true) (l7 (h a) r))) (xs))
def jm (q:Nat)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih (l7 (λ c=>@Bool.rec (λ_=>Bool) (h a c) false (Nat.beq c.s q)) xs) (Nat.beq a.s q)) xs
def jn (q q':Nat)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih (@List.rec _ (λ_=>Bool) false (λ c _ jh=>@Bool.rec (λ_=>Bool) jh (h a c) (Nat.beq c.s q')) xs) (Nat.beq a.s q)) xs
def fs (xs:List X):List X:=@List.rec _ (λ_=>List X) [] (λ a _ ih=>@Bool.rec (λ_=>List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def aj3 (h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>List X->Bool) (λ_=>false) (λ a r ih zs=>@Bool.rec (λ_=>Bool) (ih (a :: zs)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih zs) true (l7 (h a) zs)) true (l7 (h a) r)) (Nat.beq a.w.r 0)) xs []
def ax (h:X->X->Bool)(xs:List X):Bool:=rc h (fs xs)
def qz (f:Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v r:List W):Bool := (@List.rec _ (λ_=>Bool) (false) (λ a _ ih=>(@Bool.rec (λ_=>Bool) (ih) (true) ((@Bool.rec (λ_=>Bool) ((st (Nat.xor a.s m) (λ s=>(st (Nat.sub z a.c) (λ z=>kd ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v=>(@Bool.rec (λ_=>Bool) ((@Bool.rec (λ_=>Bool) (false) (c7 (f s) g (λ h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((@Bool.rec (λ_=>Bool) (false) (c7 (f s) g (du a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def aq (l:Nat)(v:List W):Nat->Nat->(Nat->Nat->Bool)->Bool := @List.rec _ (λ_=>Nat->Nat->(Nat->Nat->Bool)->Bool) (λ a b k=>k a (Nat.xor l b)) (λ w _ ih a b k=>ih (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k) v
def ac (f:Nat->Nat->List W->Bool)(l m g e n z q miss o0:Nat)(v r:List W):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false ((λ okRm=>(λ okKp => @Bool.rec (λ_=>Bool) false (st (Nat.xor a.s m) (λ s=>st (Nat.sub z a.c) (λ z1 => kd ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v' => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (c7 (f s) g (λ h=>h v') (Nat.sub z1 a.c)) okKp) true (@Bool.rec (λ_=>Bool) false (c7 (f s) g (du a.s v') z1) okRm))))) (@Bool.rec (λ_=>Bool) okKp true okRm)) (Nat.ble (Nat.succ n) e)) (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))) (Nat.beq (Nat.land a.spN miss) miss)) false (Nat.beq (Nat.succ a.s) q))) r
def ra (f:Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v:List W):Bool := aq l v 0 0 (λ c0 o0=>ac f l m g e n z q (Nat.xor l c0) o0 v v)
def pos (t:Nat):Bool:=match t with|0=>false|_+1=>true
def d4 (d:Bool)(l:Nat)(v:List W):Nat:=Nat.xor l (lc d l v)
def fj (f:Nat->List W->Bool)(d:Bool)(l m g e n z:Nat)(v:List W)(go:(X->X->Bool)->List X->Bool):Bool := (λ h=>(λ xs=>@Bool.rec (λ_=>Bool) (go (m7 (f0 h)) xs) (@Bool.rec (λ_=>Bool) (go (m7 (f1 h)) xs) (go (m7 (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e)) (mkX d l (dz d l v) v)) (mid f m g e (Nat.pred n) z v)
def frz (v:List W):List W := @List.rec _ (λ_=>List W) [] (λ w _ ih=>⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN⟩ :: ih) v
def m3 (v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>@Bool.rec (λ_=>Nat) ih (@Bool.rec (λ_=>Nat) w.s ih (Nat.ble w.s ih)) (Nat.beq w.r 0)) v
def wz (thr:Nat)(f:Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) (mid f m g e n z v a c oa oc s p q x y) false (Nat.ble s thr)
def jk (thr:Nat)(f:Nat->List W->Bool)(d:Bool)(l m g e n z:Nat)(v:List W)(go:(X->X->Bool)->List X->Bool):Bool := (λ h=>(λ xs=>@Bool.rec (λ_=>Bool) (go (m7 (f0 h)) xs) (@Bool.rec (λ_=>Bool) (go (m7 (f1 h)) xs) (go (m7 (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e)) (mkX d l (dz d l v) v)) (wz thr f m g e (Nat.pred n) z v)
def prd (t:Nat)(h:Nat->Bool):Bool:=match t with|0=>false|n+1=>h n
def cv (d:Bool)(l:Nat)(v:List W)(b:Bool):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false b (Nat.beq (cov d l v) l)) b d
def k3 (l o:Nat)(w:W):Bool := (λ u=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land u w.s) u)) false (Nat.beq (Nat.land u w.s) 0)) (Nat.land (sp true l w.s) o)
def p7 (l o:Nat)(v:List W):Bool := @List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (k3 l o w)) v
def k8 (l o:Nat)(v:List W):Bool->Bool := @List.rec _ (λ_=>Bool->Bool) (λ_=>false) (λ w _ ih seen=>@Bool.rec (λ_=>Bool) (ih seen) (@Bool.rec (λ_=>Bool) (ih true) true seen) (k3 l o w)) v
def g3 (d:Bool)(l e:Nat)(v:List W):Bool:=@Bool.rec (λ_=>Bool) false (Nat.beq (ag4 d v) l) (Nat.ble (k4 v) e)
def d8 (a b:BV):Bool := @Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land a.g0y b.g0y) 0)) (Nat.beq (Nat.land a.g0x b.g0x) 0)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land a.g0y b.g0y) 0)) (Nat.beq (Nat.land a.g0x b.g0x) 0)) false (Nat.beq (Nat.land a.g1y b.g1y) 0)) (Nat.beq (Nat.land a.g1x b.g1x) 0)) (Nat.beq (Nat.land a.g0y b.g1y) 0)) (Nat.beq (Nat.land a.g0x b.g1x) 0)) (Nat.beq (Nat.land a.g1y b.g0y) 0)) (Nat.beq (Nat.land a.g1x b.g0x) 0)
def s5 (f:BV)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ e _ ih=>@Bool.rec (λ_=>Bool) ih true (d8 f e)) m
def ia (m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih=>@Bool.rec (λ_=>Bool) ih true (s5 f t)) m
def kp (f:BV)(m:List BV):List BV := @List.rec _ (λ_=>List BV) [] (λ e _ ih=>@Bool.rec (λ_=>List BV) ih (e :: ih) (d8 f e)) m
def af1 (m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (ia (kp f t))) t1) t) m
def pz (m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (af1 (kp f t))) t2) t1) t) m
def bv (x y:List BV):List BV := @List.rec _ (λ_=>List BV) y (λ e _ ih=>e :: ih) x
def jd (k:List CmB->Bool)(f:BV)(cs:List CmB):List BV->List BV->List CmB->Bool := @List.rec _ (λ_=>List BV->List BV->List CmB->Bool) (λ S O R=>k (⟨S,O⟩ :: R)) (λ c _ ih S O R=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih S O (c :: R)) (ih (bv c.a S) (bv c.b O) R) (s5 f c.b)) (@Bool.rec (λ_=>Bool) (ih (bv c.b S) (bv c.a O) R) false (s5 f c.b)) (s5 f c.a)) cs
def sf (m:List BV):List CmB->Bool := @List.rec _ (λ_=>List CmB->Bool) (λ_=>true) (λ f _ ih cs=>jd ih f cs [f] [] []) m
def f4 (o:Nat)(v:List W):Nat->Bool := @List.rec _ (λ_=>Nat->Bool) (λ k=>Nat.beq k 0) (λ w _ ih k=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (Nat.pred k)) true (Nat.beq k 1)) (ih k) (Nat.beq (Nat.land w.spN o) 0)) (ih k) (Nat.beq (Nat.land w.sp0 o) 0)) v
def zv (o:Nat)(w:W):BV := (λ fp fn=>⟨Nat.land fp HX,Nat.land fn HY,Nat.land fn HX,Nat.land fp HY⟩) (Nat.add (Nat.land w.sp0 o) AA) (Nat.add (Nat.land w.spN o) AA)
def g0 (o:Nat)(v:List W):List BV := @List.rec _ (λ_=>List BV) [] (λ w _ ih=>(λ u0=>@Bool.rec (λ_=>List BV) ((λ u1=>@Bool.rec (λ_=>List BV) ((λ fp fn=>⟨Nat.land fp HX,Nat.land fn HY,Nat.land fn HX,Nat.land fp HY⟩ :: ih) (Nat.add u0 AA) (Nat.add u1 AA)) ih (Nat.beq u1 0)) (Nat.land w.spN o)) ih (Nat.beq u0 0)) (Nat.land w.sp0 o)) v
def vp (a b:HF):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land a.y b.y) 0)) false (Nat.beq (Nat.land a.x b.x) 0)
def w7 (f:HF)(m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ e _ ih=>@Bool.rec (λ_=>Bool) ih true (vp f e)) m
def m5 (f:Nat):HF:=⟨Nat.land f HX,Nat.land f HY⟩
def br (o:Nat)(v:List W):List HF->Bool := @List.rec _ (λ_=>List HF->Bool) (λ_=>false) (λ w _ ih m => (λ u0=>(λ u1 => @Bool.rec (λ_=>Bool) ((λ f0=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) ((λ f1=>@Bool.rec (λ_=>Bool) (ih (f1 :: f0 :: m)) true (w7 f1 m)) (m5 (Nat.add u1 AA))) (ih (f0 :: m)) (Nat.beq u1 0)) true (w7 f0 m)) (m5 (Nat.add u0 AA))) (@Bool.rec (λ_=>Bool) ((λ f1=>@Bool.rec (λ_=>Bool) (ih (f1 :: m)) true (w7 f1 m)) (m5 (Nat.add u1 AA))) (ih m) (Nat.beq u1 0)) (Nat.beq u0 0)) (Nat.land w.spN o)) (Nat.land w.sp0 o)) v
def yc (xs:List Nat):Nat->Nat->Nat := @List.rec _ (λ_=>Nat->Nat->Nat) (λ_ b=>b) (λ x _ ih a b=>ih (Nat.lor a x) (Nat.lor b (Nat.land a x))) xs
def yn (xs:List Nat):Nat:=@List.rec _ (λ_=>Nat) 0 (λ x _ ih=>Nat.lor x ih) xs
def xj (v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ w _ ih=>Nat.add w.c ih) v
def r0S (o:Nat)(v:List W):Option (List W) := @List.rec _ (λ_=>Option (List W)) (some []) (λ w _ ih=>Option.rec (motive:=λ_=>Option (List W)) none (λ r=>(λ u=>@Bool.rec (λ_=>Option (List W)) (@Bool.rec (λ_=>Option (List W)) none (some ({w with c:=w.sp0} :: r)) (Nat.beq (Nat.land u w.spN) 0)) (@Bool.rec (λ_=>Option (List W)) (some ({w with c:=w.spN} :: r)) (some (w :: r)) (Nat.beq (Nat.land u w.spN) 0)) (Nat.beq (Nat.land u w.sp0) 0)) (Nat.land w.c o)) ih) v
def ri (o:Nat)(v:List W):List Nat->Bool := @List.rec _ (λ_=>List Nat->Bool) (λ_=>false) (λ w _ ih m=>(λ u=>@Bool.rec (λ_=>Bool) ((λ f=>@Bool.rec (λ_=>Bool) (ih (f :: m)) true (u8 f m)) (Nat.add u AA)) (ih m) (Nat.beq u 0)) (Nat.land w.c o)) v
def ti (o:Nat)(v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>@Bool.rec (λ_=>Nat) (Nat.lor (Nat.land w.c o) ih) ih (Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0)) v
def aj2 (o:Nat)(v:List W):Bool := (λ u=>@Bool.rec (λ_=>Bool) (@List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (!Nat.beq (Nat.land (Nat.land w.c o) w.sp0) 0&&p8 (Nat.add u AA) (Nat.add (Nat.land w.c o) AA))) v) false (Nat.beq u 0)) (ti o v)
def r0F (l t:Nat)(v:List W)(last:Bool)(k:List W->Bool):Bool := (λ xs=>(λ o=>@Bool.rec (λ_=>Bool) true (Option.rec (motive:=λ_=>Bool) true (λ v'=>@Bool.rec (λ_=>Bool) (k v') (ri o v []||(Nat.beq t 1&&aj2 o v)) (last||Nat.beq (xj v') (xj v))) (r0S o v)) (Nat.beq (yn xs) l)) (Nat.xor l (yc xs 0 0))) (aj1 v)
def r0G (l t fuel:Nat)(v:List W):Bool := @Nat.rec (λ_=>List W->Bool) (λ v=>r0F l t v true (λ_=>false)) (λ_ ih v=>r0F l t v false ih) fuel v
def qu (v:List W):List W:=@List.rec _ (λ_=>List W) [] (λ w _ ih=>{w with c:=Nat.lor w.sp0 w.spN} :: ih) v
lemma vr (v:Y W):qu v=v.map (λ w=>{w with c:=Nat.lor w.sp0 w.spN}):=by
 induction v with
 | nil=>rfl
 | cons _ _ ih=>change _ :: qu _=_;rw[ih];rfl
def jx (d:Bool)(o:Nat)(v:List W)(F:Nat->Bool):Bool := (λ m=>@Bool.rec (λ_=>Bool) ((λ r=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 1) (@Bool.rec (λ_=>Bool) (F 0) (F 1) (d&&f4 o v 2)) (Nat.beq r 1)) false (Nat.beq r 0)) (pv m [])) (@Bool.rec (λ_=>Bool) (F 0) (F 1) (d&&f4 o v 2)) (dl m)) (n5 d o v)
def ap4 (t l e:Nat)(v:List W)(F:Nat->Bool):Bool := (λ d=>(λ n=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (ab5 (n5 d (dz d l v) v))) (Nat.ble 6 n)) (Nat.beq (Nat.succ (Nat.succ (Nat.succ (Nat.succ n)))) e)) (@Bool.rec (λ_=>Bool) (F 0) ((λ o=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (yl (n5 d o v))) (Nat.ble 5 n)) false (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (pz (g0 o v)) (f4 o v 4)) (Nat.beq t 1))) (dz d l v)) (Nat.ble 4 n)) (Nat.beq (Nat.succ (Nat.succ (Nat.succ n))) e)) (@Bool.rec (λ_=>Bool) (F 0) ((λ o=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (yk (n5 d o v))) (Nat.ble 4 n)) false (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) true false (sf (g0 o v) [])) (f4 o v 3)) (Nat.beq t 1))) (dz d l v)) (Nat.ble 3 n)) (Nat.beq (Nat.succ (Nat.succ n)) e)) ((λ o=>@Bool.rec (λ_=>Bool) (jx d o v F) ((λ bs=>@List.rec _ (λ_=>Bool) (jx true o v F) (λ_ t1 _=>@List.rec _ (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) false (br o v [])) (λ_ _ _=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 1) false (br o v [])) false (ia bs)) t1) bs) (g0 o v)) (Nat.beq t 1)) (dz d l v)) (Nat.beq (Nat.succ n) e)) ((λ o=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) false (cl d o v [])) (@Bool.rec (λ_=>Bool) (F 0) false (f4 o v 1||r0G l t 4 (qu v))) d) (dz d l v)) (Nat.beq n e)) (k4 v)) (pos t)
def fv (t l e:Nat)(v:List W)(F:Nat->Bool):Bool := @Bool.rec (λ_=>Bool) false (ap4 t l e v F) (g3 (pos t) l e v)
def bp (d:Bool)(l:Nat)(f:Nat->Nat->List W->Bool)(m g e n z q:Nat)(v:List W):Bool := @Bool.rec (λ_=>Bool) (ra f l m g e n z q v) (qz (λ q z v=>cv true l v (f q z v)) l m g e n z q v v) d
def mv (F:Nat->Nat->Nat->List W->Bool)(l m g k t z:Nat)(v:List W)(y:Nat):Bool := (λ n=>@Bool.rec (λ_=>Bool) (prd t (λ s=>(λ v'=>bp (pos s) l (λ q z v=>fv s l (Nat.sub k s) v (λ y => @Bool.rec (λ_=>Bool) (prd s (λ s=>bp (pos s) l (λ q' z v=>fv s l (Nat.sub (Nat.sub k 1) s) v (λ y => fj (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (jn q q'))) m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v)) true (fj (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (jm q)))) m g (Nat.sub (Nat.sub k s) y) n z 0 v') (frz v))) true (fj (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v aj3)) v.length
def look (l m g:Nat)(fuel:Nat):Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->List W->Bool) (λ k t _ v=>g3 (pos t) l (k+1 - t) v) (λ_ ih k t z v=>@Bool.rec (λ_=>Bool) (fv t l (Nat.sub (Nat.succ k) t) v (λ y=>mv ih l m g k t z v y)) (g3 (pos t) l (k+1 - t) v) (Nat.ble v.length 1)) fuel
def look1 (l m g K:Nat)(fuel:Nat):Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->List W->Bool) (λ k t _ v=>g3 (pos t) l (k+1 - t) v) (λ_ ih k t z v=>@Bool.rec (λ_=>Bool) (fv t l (Nat.sub (Nat.succ k) t) v (λ y => @Bool.rec (λ_=>Bool) (mv (look l m g K) l m g k t z v y) true (jk (m3 v) (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v ax))) (g3 (pos t) l (k+1 - t) v) (Nat.ble v.length 1)) fuel
end core
lemma bR (c e t:J):(@Bool.rec (λ_=>J) e t c:J)=bif c then t else e:=by cases c<;>rfl
lemma n7 (v:Y W):k4 v=v.length:=by
 induction v with
 | nil=>rfl
 | cons _ _ ih=>change Nat.succ (k4 _)=_;rw[ih];rfl
lemma ad8 (v:Y W):aj1 v=v.map W.c:=by
 induction v with
 | nil=>rfl
 | cons _ _ ih=>change _ :: aj1 _=_;rw[ih];rfl
lemma p5 (n:ℕ)(f:ℕ->J):st n f=f n:=rfl
lemma nl (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma no (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma nx (a b:ℕ):Nat.xor a b=a^^^b:=rfl
lemma nsr (a b:ℕ):Nat.shiftRight a b=a >>> b:=rfl
lemma c8 (d:J)(l s i:ℕ):(sp d l s).testBit i=(l.testBit i&&b8 NN d s i):=by
 cases d<;>simp[sp,b8,nl,nx,nsr,E0] <;>
  cases l.testBit i<;>cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma m4 (d:J)(l i:ℕ)(v:Y W):(cov d l v).testBit i=true ↔ ∃ w∈v,(sp d l w.s).testBit i=true:=by
 induction v with
 | nil=>simp[cov]
 | cons w v ih =>change(Nat.lor (sp d l w.s) (cov d l v)).testBit i=true ↔ _;simp[no,ih]
lemma sb (d:J)(l i:ℕ)(v:Y W) : ∀ a b,(s8 d l v a b).testBit i=false -> b.testBit i=false ∧ (∀ w∈v,¬ (a.testBit i=true∧(sp d l w.s).testBit i=true)) ∧ v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)):=by
 induction v with
 | nil=>intro a b h;exact⟨h,by simp,by simp⟩
 | cons w v ih =>
  intro a b h;change(s8 d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)))).testBit i=false at h;obtain⟨hb,ha,hp⟩:=ih _ _ h;simp only[no,nl,C9,A2,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at hb;refine⟨hb.1,?_,D4.2 ⟨λ w' hw' ⟨h1,h2⟩=>?_,hp⟩⟩
  · intro x hx ⟨hax,hsx⟩;simp only[A8] at hx
    rcases hx with rfl|hx
    · rcases hb.2 with h1|h1<;>simp_all
    · exact ha x hx ⟨by simp[no,hax],hsx⟩
  · exact ha w' hw' ⟨by simp[no,h1],h2⟩
lemma xk (d:J)(l i:ℕ)(v:Y W)(h:(lc d l v).testBit i=false) : v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
 (sb d l i v 0 0 h).2.2
def ai (v:List W)(S:Finset ℕ):Prop:=(v.map W.s).Nodup∧(v.map W.s).toFinset=S
lemma ai.mem {v:Y W}{S:I ℕ}(h:ai v S){x:ℕ}:x∈S ↔ ∃ w∈v,w.s=x:=by rw[<-h.2];simp
lemma ai.inj {v:Y W}{S:I ℕ}(h:ai v S){w j:W}(k:w∈v)(d:j∈v)(e:w.s=j.s):w=j :=
 List.inj_on_of_nodup_map h.1 k d e
lemma ai.card {v:Y W}{S:I ℕ}(h:ai v S):S.card=v.length:=by rw[<-h.2,List.toFinset_card_of_nodup h.1,G4]
lemma y4 {d:J}{l i:ℕ}{v:Y W}{S:I ℕ}(h:ai v S){w:W}(k:w∈v)(j:(Nat.land (sp d l w.s) (d4 d l v)).testBit i=true):l.testBit i=true∧Uq NN d S w.s i:=by
 simp only[nl,d4,nx,A2,B6,B2,c8] at j;obtain⟨⟨hl,hs⟩,ht⟩:=j;have ht:(lc d l v).testBit i=false:=by simpa[hl] using ht
 refine⟨hl,hs,λ c hc hne=>?_⟩;obtain⟨w',hw',rfl⟩:=h.mem.1 hc;have hp:=xk d l i v ht
 haveI:Std.Symm (λ w w':W=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
  ⟨λ a b h h'=>h h'.symm⟩
 have:=hp.forall k hw' (λ e=>hne (by rw[e]));simp only[c8,hl,hs,H6,true_and] at this;simpa using this
lemma kq {r:Y W}{S:I ℕ}{d:J}{l:ℕ}(n:ai r S){w:W}(t:w∈r) : ∃ u p,eh d l (d4 d l r) w=u+AA ∧ (∀ i,u.testBit i=true->l.testBit i=true∧Uq NN d S w.s i∧w.s.testBit i=p):=by
 cases d
 · refine⟨Nat.land (sp false l w.s) (d4 false l r),true,rfl,λ i hi=>?_⟩;obtain⟨q1,q2⟩:=y4 n t (d:=false) hi;refine⟨q1,q2,?_⟩;simp only[nl,A2,c8,B2] at hi;have hs:=hi.1.2;revert hs;simp only[b8,cond_false];cases w.s.testBit i<;>simp
 · change ∃ u p,(@Bool.rec (λ_=>ℕ) (ql false l (d4 true l r) w) (ql true l (d4 true l r) w)
      (Nat.beq (Nat.land (sp false l w.s) (d4 true l r)) 0):ℕ)=u+AA∧_
   cases h0:Nat.beq (Nat.land (sp false l w.s) (d4 true l r)) 0
   · refine⟨Nat.land (sp false l w.s) (d4 true l r),true,rfl,λ i hi=>?_⟩;have e:=hi;simp only[nl,A2,c8,B2] at e
     obtain⟨q1,q2⟩:=y4 n t (d:=true) (by
      simp only[nl,A2,c8,B2]
      exact⟨⟨e.1.1,bg _ e.1.2⟩,e.2⟩)
     refine⟨q1,q2,?_⟩;have hs:=e.1.2;revert hs;simp only[b8,cond_false];cases w.s.testBit i<;>simp
   · refine⟨Nat.land (sp true l w.s) (d4 true l r),false,rfl,λ i hi=>?_⟩;obtain⟨q1,q2⟩:=y4 n t (d:=true) hi;refine⟨q1,q2,?_⟩;have hz:Nat.land (sp false l w.s) (d4 true l r)=0:=A5 h0;by_contra hwt;have k:w.s.testBit i=true:=by cases h:w.s.testBit i<;>simp_all
     have e:=hi;simp only[nl,A2,c8,B2] at e
     have j:(Nat.land (sp false l w.s) (d4 true l r)).testBit i=true:=by simp only[nl,A2,c8,B2];refine⟨⟨e.1.1,?_⟩,e.2⟩;have hs:=e.1.2;revert hs;simp only[b8,cond_true,cond_false,k];cases w.s.testBit (NN+i)<;>simp
     rw[hz] at j;simp at j
def rp : List (ℕ × ℕ):=[(127,131),(131,134),(134,136),(136,138),(138,141),(141,143),(143,147),(147,151),(151,153),(153,155),(155,157),(157,171),(171,174),(174,176),(176,179),(179,193),(193,195),(195,199),(199,201),(201,203),(203,206),(206,210),(210,214),(214,228),(228,231),(231,234),(234,237),(237,240),(240,243),(243,246),(246,248),(248,252),(252,256),(256,259),(259,261),(261,263),(263,267),(267,281),(281,284),(284,287),(287,290),(290,293),(293,296),(296,299),(299,301),(301,303),(303,317),(317,320),(320,323),(323,326),(326,329),(329,332),(332,335),(335,338),(338,351),(351,354),(354,367)]
def rq : List (ℕ × ℕ):=[(367,378),(378,389),(389,392),(392,403),(403,406),(406,409),(409,420),(420,424),(424,428),(428,439),(439,442),(442,446),(446,450),(450,452),(452,456),(456,460),(460,462),(462,473),(473,475),(475,479),(479,481),(481,484),(484,488),(488,499),(499,502),(502,506),(506,508),(508,512),(512,523),(523,525),(525,529),(529,531),(531,535),(535,538),(538,540),(540,544),(544,547),(547,551),(551,554),(554,566),(566,569),(569,572),(572,576),(576,579),(579,581),(581,584),(584,586),(586,589),(589,591),(591,593),(593,601)]
def vy (s:ℕ × ℕ):Bool:=decide (s.1< s.2)&&decide (AA % 2 ^ s.2+2 ^ (s.1+1)=2 ^ s.2+AA % 2 ^ s.1) && !AA.testBit s.1&&!AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r4 : rp.all vy=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r5 : rq.all vy=true:=by decide +kernel
def ie (L:List (ℕ × ℕ)):ℕ:=L.foldr (λ s x=>2 ^ s.2|||x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ae9 : HX=ie rp:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma af0 : HY=ie rq:=by decide +kernel
lemma y8 {L:Y (ℕ × ℕ)}{h:ℕ}(d:(ie L).testBit h=true):∃ s∈L,s.2=h:=by
 induction L with
 | nil=>simp[ie] at d
 | cons s L ih =>
  change(2 ^ s.2|||ie L).testBit h=true at d;rw[C9,Nat.testBit_two_pow,F8] at d
  rcases d with d|d
  · exact⟨s,by simp,by simpa using d⟩
  · obtain⟨s',hs',e⟩:=ih d;exact⟨s',by simp[hs'],e⟩
lemma ak5 {u A p h:ℕ}(v:p< h)(t:A % 2 ^ h+2 ^ (p+1)=2 ^ h+A % 2 ^ p)(d:A.testBit h=false)(j:u.testBit h=false)(k:u.testBit p=false)(n:(u+A).testBit h=true) : ∃ i,p< i∧i< h∧u.testBit i=true:=by
 by_contra hno;push Not at hno
 have e1:u % 2 ^ h=u % 2 ^ p:=by
  apply A7;intro i;simp only[J7]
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
  rw[this,H7 _ e];simp
 have b1:(u / 2 ^ h).testBit 0=false:=by rw[<-j,L4];simp
 have b2:(A / 2 ^ h).testBit 0=false:=by rw[<-d,L4];simp
 rw[e2] at n;simp[Nat.testBit_zero] at n b1 b2;omega
def aj8 (L:List (ℕ × ℕ))(i j:ℕ):Prop:=∃ s∈L,s.1< i∧i< s.2∧s.1< j∧j< s.2
def bk (l s:ℕ):Prop:=(∀ i j,aj8 rp i j->l.testBit i=true->l.testBit j=true->s.testBit i=s.testBit j) ∧ (∀ i j,aj8 rq i j->l.testBit i=true->l.testBit j=true->s.testBit (NN+i)=s.testBit (NN+j))
lemma d5 {L:Y (ℕ × ℕ)}(e:L.all vy=true){u:ℕ}(d:∀ i,u.testBit i=true->AA.testBit i=true){s:ℕ × ℕ}(j:s∈L)(hb:(u+AA).testBit s.2=true):∃ i,s.1< i∧i< s.2∧u.testBit i=true:=by
 have h:=D5.1 e s j;simp only[vy,B2,G8,E8] at h;refine ak5 h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
 · by_contra hc;have:=d _ (by simpa using hc);rw[h.2] at this;simp at this
 · by_contra hc;have:=d _ (by simpa using hc);rw[h.1.2] at this;simp at this
lemma r8 (a b:ℕ):p8 a b=p8 b a:=by
 have h1:Nat.land (Nat.land a HX) b=Nat.land (Nat.land b HX) a:=by apply A7;intro i;simp only[nl,A2];cases a.testBit i<;>cases b.testBit i<;>cases HX.testBit i<;>rfl
 have h2:Nat.land a b=Nat.land b a:=G3 a b;simp only[p8,h1,h2]
lemma cy {f e:ℕ}(h:p8 f e=true) : (∃ s∈rp,f.testBit s.2=true∧e.testBit s.2=true)∧(∃ s∈rq,f.testBit s.2=true∧e.testBit s.2=true):=by
 have d:∀ H,Nat.beq (Nat.land (Nat.land f e) H) 0=false->∃ i,f.testBit i=true∧e.testBit i=true∧H.testBit i=true:=by
  intro H hH;have n:(f&&&e&&&H)≠0:=λ h0=>by rw[nl,nl,h0] at hH;simp at hH
  obtain⟨i,hi⟩:=F2 n;simp at hi;exact⟨i,hi.1.1,hi.1.2,hi.2⟩
 have k:Nat.land (Nat.land f HX) e=Nat.land (Nat.land f e) HX:=by apply A7;intro i;simp only[nl,A2];cases f.testBit i<;>cases e.testBit i<;>cases HX.testBit i<;>rfl
 simp only[p8,k,bR] at h
 cases h1:Nat.beq (Nat.land (Nat.land f e) HX) 0 with
 | true=>rw[h1] at h;simp only[cond_true,H3] at h
 | false =>
  cases h2:Nat.beq (Nat.land (Nat.land f e) HY) 0 with
  | true=>rw[h1,h2] at h;simp only[cond_true,cond_false,H3] at h
  | false =>obtain⟨i,a1,a2,a3⟩:=d _ h1;obtain⟨j,b1,b2,b3⟩:=d _ h2;rw[ae9] at a3;rw[af0] at b3;obtain⟨s,hs,rfl⟩:=y8 a3;obtain⟨s',hs',rfl⟩:=y8 b3;exact⟨⟨s,hs,a1,a2⟩,⟨s',hs',b1,b2⟩⟩
lemma cf {f:ℕ}{m:Y ℕ}(h:∀ e∈m,p8 f e=false):u8 f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>change(@Bool.rec (λ_=>J) (u8 f m) true (p8 f e):J)=false;rw[bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
lemma Live.pos {m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):0< S.card:=by
 cases h with
 | stop=>simp
 | un=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
 | bi=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n:ℕ)(f:ℕ->ℕ):ℕ:=∑ j∈Finset.range n,f j*2 ^ (5*j)
lemma gk (n:ℕ)(f:ℕ->ℕ):pk (n+1) f=2 ^ (5*n)*f n+pk n f:=by rw[pk,Finset.sum_range_succ,<-pk];ring
lemma af5 {n:ℕ}{f:ℕ->ℕ}(h:∀ j< n,f j< 32):pk n f< 2 ^ (5*n):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>have:=ih (λ j hj=>h j (by omega));have h2:=h n (by omega);rw[gk,show 5*(n+1)=5*n+5 by ring,pow_add];have:2 ^ (5*n)*f n≤ 2 ^ (5*n)*31:=Nat.mul_le_mul_left _ (by omega);omega
lemma tw (n:ℕ)(f g:ℕ->ℕ):pk n f+pk n g=pk n (λ j=>f j+g j):=by simp[pk,<-Finset.sum_add_distrib,add_mul]
lemma i8 {n:ℕ}{f g:ℕ->ℕ}(h:∀ j< n,f j=g j):pk n f=pk n g :=
 Finset.sum_congr rfl λ j hj=>by rw[h j (by simpa using hj)]
lemma ad {n:ℕ}{f g:ℕ->ℕ}(h:∀ j< n,g j≤ f j):pk n f - pk n g=pk n (λ j=>f j - g j):=by
 have:pk n (λ j=>f j - g j)+pk n g=pk n f:=by rw[tw];exact i8 λ j hj=>Nat.sub_add_cancel (h j hj)
 omega
lemma rg {n:ℕ}{f:ℕ->ℕ}(h:∀ j< n,16≤ f j∧f j< 32) : pk n f&&&pk n (λ_=>16)=pk n (λ_=>16):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>
  have ih:=ih (λ j hj=>h j (by omega));have h1:pk n f< 2 ^ (5*n):=af5 λ j hj=>(h j (by omega)).2;have h2:pk n (λ_=>16)< 2 ^ (5*n):=af5 λ_ _=>by omega
  have h3:f n&&&16=16:=by
   obtain⟨a,b⟩:=h n (by omega);generalize f n=x at *
   interval_cases x<;>rfl
  rw[gk,gk];apply A7;intro i;rw[A2,H7 _ h1,H7 _ h2]
  split_ifs with hi
  · rw[<-A2,ih]
  · rw[<-A2,h3]
def jb (n x:ℕ):Prop:=∀ i,x.testBit i=true->i % 5=0∧i / 5< n
lemma af6 {n:ℕ}:∀ {x:ℕ},jb n x->x=pk n (λ j=>(x.testBit (5*j)).toNat):=by
 induction n with
 | zero =>intro x h;simp only[pk,Finset.range_zero,Finset.sum_empty];apply A7;intro i;by_contra hc;have:=h i (by simpa using hc);omega
 | succ n ih =>
  intro x h
  have hm:jb n (x % 2 ^ (5*n)):=by intro i hi;simp only[J7,B2,G8] at hi;exact⟨(h i hi.2).1,by omega⟩
  have e:=ih hm
  have hd:x / 2 ^ (5*n)=(x.testBit (5*n)).toNat:=by
   apply A7;intro i;rw[L4]
   cases i with
   | zero=>cases hb:x.testBit (5*n)<;>simp[hb]
   | succ i =>
    have e1:x.testBit (i+1+5*n)=false:=by by_contra hc;have:=h _ (by simpa using hc);omega
    rw[e1]
    cases x.testBit (5*n)<;>simp[Nat.testBit_succ]
  rw[gk,<-hd]
  have e2:pk n (λ j=>(x.testBit (5*j)).toNat)=x % 2 ^ (5*n):=by
   conv_rhs=>rw[e]
   refine i8 λ j hj=>?_;rw[J7];simp[show 5*j< 5*n by omega]
  rw[e2];exact(Nat.div_add_mod x _).symm
lemma jc {n x y:ℕ}(d:jb n x):jb n (x&&&y):=λ i hi=>d i (by simp at hi;exact hi.1)
lemma mn {n x y:ℕ}(d:jb n x)(e:jb n y):jb n (x|||y):=λ i hi=>by
 simp at hi;exact hi.elim (d i) (e i)
def fl (w:W)(j:ℕ):ℕ:=(w.c.testBit (5*j)).toNat
lemma v6 (w:W)(j:ℕ):fl w j≤ 1:=by unfold fl;cases w.c.testBit (5*j)<;>simp
def cnt (v:List W)(j:ℕ):ℕ:=(v.map (λ w=>fl w j)).sum
lemma l8 (w:W)(v:Y W)(j:ℕ):cnt (w :: v) j=fl w j+cnt v j:=by simp[cnt]
lemma n0 {v d:Y W}(h:v.Perm d)(j:ℕ):cnt v j=cnt d j:=(h.map _).sum_eq
structure WOk (P:List ℕ) (w:W):Prop where
 pa:jb P.length w.a
 pb:jb P.length w.b
 ec:w.c=w.a|||w.b
 ca:∀ j< P.length,w.a.testBit (5*j)=true->w.s&&&P.getD j 0=0
 cb:∀ j< P.length,w.b.testBit (5*j)=true->w.s&&&P.getD j 0=P.getD j 0
lemma WOk.pc {P:Y ℕ}{w:W}(h:WOk P w):jb P.length w.c:=by rw[h.ec];exact mn h.pa h.pb
lemma WOk.cst {P:Y ℕ}{w:W}(h:WOk P w){j:ℕ}(e:j< P.length)(d:w.c.testBit (5*j)=true) : s9 (P.getD j 0) w.s:=by rw[h.ec,C9,F8] at d;exact d.elim (λ h1=>A3 (h.ca j e h1)) (λ h1=>A4 (h.cb j e h1))
def Cl (P:List ℕ)(T k:ℕ)(b:ℕ->ℕ)(S:Finset ℕ):Prop:=∀ j< P.length,∀ q,q+b j< k -> ¬ Sol Z0 (P.getD j 0) (T&&&P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure SpOk (l:ℕ) (w:W):Prop where
 ep:w.p=Nat.land w.s l
 eq:w.q=Nat.land (Nat.shiftRight w.s NN) l
 es0:w.sp0=sp false l w.s
 esN:w.spN=Nat.xor w.q (Nat.land w.p w.q)
lemma xb (l s a b c r:ℕ):SpOk l (te l s a b c r):=by
 refine⟨rfl,rfl,?_,rfl⟩;apply A7;intro i;simp only[te,c8,nl,nx,nsr,B6,A2,E0]
 cases l.testBit i
 · simp
 · simp only[E6,H6,b8,B3]
   cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma jv {l:ℕ}{w:W}(h:SpOk l w)(d:J):tx d w=sp d l w.s:=by
 cases d
 · exact h.es0
 · apply A7;intro i;have e:=congrArg (λ n=>n.testBit i) h.es0;have j:=congrArg (λ n=>n.testBit i) h.esN;have k:=congrArg (λ n=>n.testBit i) h.ep;have t:=congrArg (λ n=>n.testBit i) h.eq;change(w.sp0|||w.spN).testBit i=(sp true l w.s).testBit i;simp only[C9,e,j,k,t,c8,nl,nx,nsr,B6,A2,E0]
   cases l.testBit i
   · simp
   · simp only[E6,H6,b8,B3,B4]
     cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
lemma ab7 {d:J}{l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w):ag4 d v=cov d l v:=by
 induction v with
 | nil=>rfl
 | cons w t ih =>change Nat.lor (tx d w) (ag4 d t)=Nat.lor (sp d l w.s) (cov d l t);rw[jv (e w (F3 ..)),ih (λ x hx=>e x (C5 _ hx))]
lemma ab1 {l m:ℕ}{w:W}(e:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true)(h:SpOk l w) : w.spN=sp false l (w.s^^^m):=by
 rw[h.esN,h.ep,h.eq];apply A7;intro i;simp only[nl,nx,nsr,B6,A2,E0,c8]
 cases d:l.testBit i
 · simp
 · obtain⟨j,k⟩:=e i d;simp only[d,H6,E6,b8,B3,B6,j,k]
   cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
lemma sa {d:J}{l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : ∀ a b,jy d v a b=s8 d l v a b:=by
 induction v with
 | nil=>intro a b;rfl
 | cons w v ih =>intro a b;change jy d v (Nat.lor a (tx d w)) (Nat.lor b (Nat.land a (tx d w)))=s8 d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)));rw[jv (e w (by simp)),ih (λ u hu=>e u (by simp[hu]))]
lemma wb {d:J}{l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w):dz d l v=d4 d l v:=by unfold dz d4 lc;rw[sa e]
structure StOk (P:List ℕ) (T l k z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:ai v S
 wok:∀ w∈v,WOk P w
 good:∀ w∈v,bk l w.s
 spok:∀ w∈v,SpOk l w
 bud:∃ b:ℕ->ℕ,(∀ j< P.length,b j≤ 15)∧Cl P T k b S∧z=pk P.length (λ j=>16+b j - cnt v j)
structure Ctx (P:List ℕ) (l m g T:ℕ):Prop where
 lg:∀ i,l.testBit i=true->Lg NN m T i∧AA.testBit i=true
 hP:∀ j< P.length,P.getD j 0&&&m=P.getD j 0∧T&&&P.getD j 0≠0∧T&&&P.getD j 0≠P.getD j 0
 hg:g=pk P.length (λ_=>16)
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
end sound
lemma ap3 (x y:ℕ)(v:Y W):∀ h,rm x y v h=h (v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s y))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h
  change(@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (rm x y v (λ r=>h (w :: r)))
   (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x):J)=_
  rw[bR,bR,ih,ih,D0]
  cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>simp
lemma nc (x:ℕ)(v:Y W):∀ h,du x v h=h (v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s x))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h;change(@Bool.rec (λ_=>J) (du x v (λ r=>h (w :: r))) (du x v h) (Nat.beq w.s x):J)=_;rw[bR,ih,ih,D0]
  cases Nat.beq w.s x<;>simp
lemma ja (o:W)(v:Y W)(d:∀ w∈v,w.s≠o.s):∃ r:Y W,r.Perm (o :: v)∧∀ h,kd o v h=h r:=by
 induction v with
 | nil=>exact⟨[o],List.Perm.refl _,λ h=>rfl⟩
 | cons w v ih =>
  obtain⟨r,hp,hr⟩:=ih λ w' hw'=>d w' (by simp[hw'])
  have e:∀ h,kd o (w :: v) h=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else kd o v (λ r=>h (w :: r)):=by
   intro h
   change(@Bool.rec (λ_=>J) (kd o v (λ r=>h (w :: r)))
    (@Bool.rec (λ_=>J) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s):J)=_
   rw[bR,bR]
  cases hb:Nat.ble w.s o.s with
  | true =>refine⟨o :: w :: v,List.Perm.refl _,λ h=>?_⟩;have:Nat.beq o.s w.s=false:=E2.2 λ h=>d w (by simp) (A5 h).symm;rw[e,hb,this];rfl
  | false =>refine⟨w :: r,(List.Perm.cons w hp).trans (List.Perm.swap _ _ _),λ h=>?_⟩;rw[e,hb,hr];rfl
lemma i7 {v:Y W}(k:(v.map W.s).Nodup){a:W}(d:a∈v) : (a :: v.filter (λ w=>!Nat.beq w.s a.s)).Perm v:=by
 induction v with
 | nil=>simp at d
 | cons w v ih =>
  simp only[C8,D8,B1,not_exists,not_and] at k;have j:∀ x y:ℕ,x≠y->Nat.beq x y=false:=λ x y h=>E2.2 λ h'=>h (A5 h');simp only[A8] at d
  rcases d with rfl|d
  · have:v.filter (λ w=>!Nat.beq w.s a.s)=v:=by
     rw[List.filter_eq_self];intro w' hw';rw[j _ _ (k.1 w' hw')];rfl
    rw[D0,this];simp
  · rw[D0,j w.s a.s (λ e=>k.1 a d e.symm)];simp only[K5,if_true];exact(List.Perm.swap _ _ _).trans ((ih k.2 d).cons w)
lemma ac3 {v:Y W}{x y:ℕ}:v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s y)) = (v.filter (λ w=>!Nat.beq w.s x)).filter (λ w=>!Nat.beq w.s y):=by rw[List.filter_filter];congr 1;funext w;cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>rfl
lemma ga {v:Y W}{x:ℕ}:v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s x))=v.filter (λ w=>!Nat.beq w.s x):=by congr 1;funext w;cases Nat.beq w.s x<;>rfl
inductive Shape (o a c:W) (v:List W):Bool->Bool->List W->Prop
 | ff {r}:(a :: c :: r).Perm (o :: v)->Shape o a c v false false r
 | tf {r}:(c :: r).Perm (o :: v)->Shape o a c v true false r
 | ft {r}:(a :: r).Perm (o :: v)->Shape o a c v false true r
 | tt {r}:r.Perm (o :: v)->Shape o a c v true true r
lemma Shape.cnt {o a c:W}{v r:Y W}{ka d:J}(h:Shape o a c v ka d r)(j:ℕ) : cnt r j+(bif ka then 0 else fl a j)+(bif d then 0 else fl c j)=fl o j+cnt v j:=by
 cases h with
 | ff h=>have:=n0 h j;simp only[l8] at this;simp;omega
 | tf h=>have:=n0 h j;simp only[l8] at this;simp;omega
 | ft h=>have:=n0 h j;simp only[l8] at this;simp;omega
 | tt h=>have:=n0 h j;simp only[l8] at this;simp;omega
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
lemma Shape.rep {o a c:W}{v r:Y W}{ka kc:J}(h:Shape o a c v ka kc r){S S':I ℕ}(hr:ai v S)(ha:a∈v)(hc:c∈v)(h0:a.s≠c.s)(ho:o.s∉S)(t:∀ x,x∈S' ↔ x=o.s∨(x∈S∧(x=a.s->ka=true)∧(x=c.s->kc=true))):ai r S':=by
 have d:((o :: v).map W.s).Nodup:=by simp only[C8,D8];refine⟨λ hm=>ho ?_,hr.1⟩;rw[<-hr.2];simpa using hm
 have j:∀ x,x∈v.map W.s ↔ x∈S:=λ x=>by rw[<-hr.2];simp
 have hm:∀ x,x∈(o :: v).map W.s ↔ x=o.s∨x∈S:=λ x=>by simp only[C8,A8,j]
 have u:=(j a.s).1 (C1 ha);have z:=(j c.s).1 (C1 hc);have k:a.s≠o.s:=λ e=>ho (e ▸ u);have n:c.s≠o.s:=λ e=>ho (e ▸ z)
 cases h with
 | ff h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[C8,D8,A8,not_or] at hn;refine⟨hn.2.2,J6 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[C8,A8] at hx;rw[G1,t];constructor
  · intro h1;have n1:x≠a.s:=λ e=>hn.1.2 (e ▸ h1);have n2:x≠c.s:=λ e=>hn.2.1 (e ▸ h1)
    rcases hx.1 (A4 (A4 h1)) with e|e
    · exact A3 e
    · exact A4 ⟨e,λ e=>absurd e n1,λ e=>absurd e n2⟩
  · rintro (e|⟨e,f1,f2⟩)
    · rcases hx.2 (A3 e) with e'|e'|e'
      · exact absurd (e'.symm.trans e) k
      · exact absurd (e'.symm.trans e) n
      · exact e'
    · rcases hx.2 (A4 e) with e'|e'|e'
      · exact absurd (f1 e') (by simp)
      · exact absurd (f2 e') (by simp)
      · exact e'
 | tf h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[C8,D8] at hn;refine⟨hn.2,J6 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[C8,A8] at hx;rw[G1,t];constructor
  · intro h1;have n2:x≠c.s:=λ e=>hn.1 (e ▸ h1)
    rcases hx.1 (A4 h1) with e|e
    · exact A3 e
    · exact A4 ⟨e,λ_=>rfl,λ e=>absurd e n2⟩
  · rintro (e|⟨e,f1,f2⟩)
    · exact(hx.2 (A3 e)).resolve_left λ e'=>n (e'.symm.trans e)
    · exact(hx.2 (A4 e)).resolve_left λ e'=>by simpa using f2 e'
 | ft h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[C8,D8] at hn;refine⟨hn.2,J6 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[C8,A8] at hx;rw[G1,t];constructor
  · intro h1;have n2:x≠a.s:=λ e=>hn.1 (e ▸ h1)
    rcases hx.1 (A4 h1) with e|e
    · exact A3 e
    · exact A4 ⟨e,λ e=>absurd e n2,λ_=>rfl⟩
  · rintro (e|⟨e,f1,f2⟩)
    · exact(hx.2 (A3 e)).resolve_left λ e'=>k (e'.symm.trans e)
    · exact(hx.2 (A4 e)).resolve_left λ e'=>by simpa using f1 e'
 | tt h =>have hn:=(h.map W.s).nodup_iff.2 d;refine⟨hn,J6 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;rw[G1,t,hx];simp
lemma xi {o a c:W}{v r:Y W}(z:∀ w∈v,w.s≠o.s)(e:r.Perm (o :: v))(hv:(v.map W.s).Nodup)(t:a∈v)(u:c∈v)(n:a.s≠c.s) : Shape o a c v false false (r.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s c.s))) ∧ Shape o a c v true false (r.filter (λ w=>!(Nat.beq w.s c.s||Nat.beq w.s c.s))) ∧ Shape o a c v false true (r.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s)))∧Shape o a c v true true r:=by
 have d:(r.map W.s).Nodup:=by refine(e.map W.s).nodup_iff.2 ?_;simp only[C8,D8,B1,not_exists,not_and];exact⟨λ w hw=>z w hw,hv⟩
 have j:a∈r:=e.symm.subset (by simp[t]);have k:c∈r:=e.symm.subset (by simp[u]);refine⟨.ff ?_,.tf ?_,.ft ?_,.tt e⟩
 · rw[ac3];have h1:=i7 d j
   have h2:c∈r.filter (λ w=>!Nat.beq w.s a.s):=by rw[D6];refine⟨k,?_⟩;rw[E2.2 λ h=>n (A5 h).symm];rfl
   exact((i7 (d.sublist (F5.map _)) h2).cons a).trans (h1.trans e)
 · rw[ga];exact(i7 d k).trans e
 · rw[ga];exact(i7 d j).trans e
lemma vf {v:Y W}{a c:W}(k:a∈v)(n:c∈v)(e:(v.map W.s).Nodup)(d:a.s≠c.s)(j:ℕ) : fl a j+fl c j≤ cnt v j:=by
 have h1:=n0 (i7 e k) j
 have h2:c∈v.filter (λ w=>!Nat.beq w.s a.s):=by rw[D6];refine⟨n,?_⟩;rw[E2.2 λ h=>d (A5 h).symm];rfl
 have h3:=n0 (i7 (e.sublist (F5.map _)) h2) j;simp only[l8] at h1 h3;omega
lemma ab6 {v:Y W}{a:W}(d:a∈v)(e:(v.map W.s).Nodup)(j:ℕ):fl a j≤ cnt v j:=by have h1:=n0 (i7 e d) j;simp only[l8] at h1;omega
def b5 (nr:ℕ)(d:Bool)(a c:W):W := bif d then (λ p q=>(λ pq=>⟨a.s|||c.s,a.a&&&c.a,a.b|||c.b,(a.a&&&c.a)|||(a.b|||c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq⟩) (Nat.land p q)) (Nat.lor a.p c.p) (Nat.lor a.q c.q) else (λ p q=>(λ pq=>⟨a.s&&&c.s,a.a|||c.a,a.b&&&c.b,(a.a|||c.a)|||(a.b&&&c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq⟩) (Nat.land p q)) (Nat.land a.p c.p) (Nat.land a.q c.q)
def f5 (d:Bool)(a c:W):W:=b5 0 d a c
lemma m6 (nr:ℕ)(d:J)(a c:W):(b5 nr d a c).s=op d a.s c.s:=by cases d<;>rfl
lemma dq (nr:ℕ)(d:J)(a c:W):(b5 nr d a c).r=nr:=by cases d<;>rfl
lemma mt (nr:ℕ)(d:J)(a c:W):(b5 nr d a c).c=(f5 d a c).c:=by cases d<;>rfl
lemma aa4 {l:ℕ}{a c:W}(d:J)(h:SpOk l a)(j:SpOk l c):SpOk l (f5 d a c):=by
 have ep:(f5 d a c).p=Nat.land (f5 d a c).s l:=by cases d<;>(apply A7;intro i;simp only[f5,b5,B3,B4,nl,no,A2,C9,h.ep,j.ep];cases a.s.testBit i<;>cases c.s.testBit i<;>cases l.testBit i<;>rfl)
 have eq:(f5 d a c).q=Nat.land (Nat.shiftRight (f5 d a c).s NN) l:=by cases d<;>(apply A7;intro i;simp only[f5,b5,B3,B4,nl,no,nsr,A2,C9,E0,h.eq,j.eq];cases a.s.testBit (NN+i)<;>cases c.s.testBit (NN+i)<;>cases l.testBit i<;>rfl)
 refine⟨ep,eq,?_,by cases d<;>rfl⟩
 have e:(f5 d a c).sp0=Nat.xor (f5 d a c).p (Nat.land (f5 d a c).p (f5 d a c).q):=by cases d<;>rfl
 rw[e,ep,eq];apply A7;intro i;simp only[nl,nx,nsr,c8,B6,A2,E0]
 cases l.testBit i
 · simp
 · simp only[E6,H6,b8,B3]
   cases (f5 d a c).s.testBit i<;>cases (f5 d a c).s.testBit (NN+i)<;>rfl
lemma xg {l:ℕ}{a c:W}(nr:ℕ)(d:J)(e:SpOk l a)(j:SpOk l c):SpOk l (b5 nr d a c):=by have h:=aa4 d e j;cases d<;>exact⟨h.ep,h.eq,h.es0,h.esN⟩
lemma s6 (d:J)(a c:W):(f5 d a c).s=op d a.s c.s:=m6 0 d a c
lemma ae1 {P:Y ℕ}{a c:W}(nr:ℕ)(d:J)(e:WOk P a)(k:WOk P c):WOk P (b5 nr d a c):=by
 cases d
 · refine⟨mn e.pa k.pa,jc e.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   · have h:(a.a|||c.a).testBit (5*j)=true:=h;rw[C9,F8] at h;rw[m6 nr,bu]
     rcases h with h|h
     · rw[e.ca j hj h];simp[op]
     · rw[k.ca j hj h];simp[op]
   · have h:(a.b&&&c.b).testBit (5*j)=true:=h;rw[A2,B2] at h;rw[m6 nr,bu,e.cb j hj h.1,k.cb j hj h.2,v9]
 · refine⟨jc e.pa,mn e.pb k.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   · have h:(a.a&&&c.a).testBit (5*j)=true:=h;rw[A2,B2] at h;rw[m6 nr,bu,e.ca j hj h.1,k.ca j hj h.2,v9]
   · have h:(a.b|||c.b).testBit (5*j)=true:=h;rw[C9,F8] at h;rw[m6 nr,bu]
     rcases h with h|h
     · rw[e.cb j hj h];apply A7;intro i;simp[op]
     · rw[k.cb j hj h];apply A7;intro i;simp[op]
lemma ae2 {l x y:ℕ}(d:J)(e:bk l x)(k:bk l y):bk l (op d x y):=by
 refine⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
 · rw[c6,c6,e.1 i j h h1 h2,k.1 i j h h1 h2]
 · rw[c6,c6,e.2 i j h h1 h2,k.2 i j h h1 h2]
lemma ai5 {P:Y ℕ}{a c:W}(d:WOk P a):a.c&&&c.c=pk P.length (λ j=>fl a j*fl c j):=by rw[af6 (jc (y:=c.c) d.pc)];refine i8 λ j _=>?_;rw[A2];unfold fl;cases a.c.testBit (5*j)<;>cases c.c.testBit (5*j)<;>rfl
lemma iw {P:Y ℕ}{a:W}(d:WOk P a):a.c=pk P.length (fl a):=af6 d.pc
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma vg {k' t:ℕ}{v:Y W}{S S':I ℕ}{j:J}{a c:W}{i:ℕ}(hr:ai v S)(hb:Bi R j a.s c.s S S')(hl:Live R m T k' t S')(z:a∈v)(hk:a.s∉S')(hu:(Nat.land (sp (pos' t) l a.s) (d4 (pos' t) l v)).testBit i=true) : bif j then c.s.testBit (NN+i)=false else c.s.testBit i=true:=by
 obtain⟨u,u1,u2⟩:=y4 hr z hu;obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i u;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;have k:c.s≠a.s:=hb.1.symm;have d:=hb.sub.2.2 hw;rw[A6] at d
 have hg:b8 NN (pos' t) (op j a.s c.s) i=true:=by
  rcases d with rfl|h
  · exact hs
  · have:=u2 w h (λ e=>hk (e ▸ hw));rw[this] at hs;simp at hs
 have n:=u2 c.s hb.sub.2.1 k;revert hg n u1;unfold b8;simp only[c6]
 cases pos' t<;>cases j<;>cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>cases c.s.testBit i <;>
  cases c.s.testBit (NN+i)<;>simp
end sound
def t8 (d:Bool)(l o:ℕ)(w:W):X:=⟨w,w.s,w.p,w.q,Nat.land (sp d l w.s) o⟩
lemma xc {d:J}{l o:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : mkX d l o v=v.map (t8 d l o):=by
 induction v with
 | nil=>rfl
 | cons w t ih =>change ⟨w,w.s,w.p,w.q,Nat.land (tx d w) o⟩ :: mkX d l o t=t8 d l o w :: t.map (t8 d l o);rw[ih (λ u hu=>e u (by simp[hu])),jv (e w (by simp))];rfl
lemma jg {d:J}{l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : mkX d l (dz d l v) v=v.map (t8 d l (d4 d l v)):=by rw[wb e];exact xc e
lemma wk {l o:ℕ}{w:W}(e:SpOk l w)(h:Nat.beq (Nat.land w.sp0 o) 0=true) : Nat.add (Nat.land w.spN o) AA=eh true l o w:=by
 have d:Nat.land (sp false l w.s) o=0:=by rw[<-e.es0];exact A5 h
 unfold eh;dsimp only;rw[d,D9];dsimp only;unfold ql;congr 1;rw[<-jv e true];apply A7;intro i;have b0:=congrArg (λ n=>n.testBit i) d;rw[<-e.es0] at b0;simp only[tx,nl,no,A2,C9,K0] at b0⊢
 cases j:w.sp0.testBit i<;>cases k:w.spN.testBit i<;>cases ho:o.testBit i<;>simp_all
lemma ei {d:J}{l o:ℕ}{v:Y W}(h:∀ w∈v,SpOk l w) : n5 d o v=(v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0))).map (λ w=>eh d l o w):=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  have hw:=h w (by simp);have e:=ih (λ u hu=>h u (by simp[hu]))
  change @Bool.rec (λ_=>Y Nat) (Nat.add (Nat.land w.sp0 o) AA :: n5 d o v)
   (@Bool.rec (λ_=>Y Nat) (n5 d o v)
    (@Bool.rec (λ_=>Y Nat) (Nat.add (Nat.land w.spN o) AA :: n5 d o v) (n5 d o v) (Nat.beq (Nat.land w.spN o) 0)) d)
   (Nat.beq (Nat.land w.sp0 o) 0)=_
  rw[e]
  cases h0:Nat.beq (Nat.land w.sp0 o) 0 with
  | false =>simp only[D0,h0,K5,Bool.true_or,B4,C8];congr 1;dsimp only;unfold eh;dsimp only;rw[<-hw.es0,h0];cases d<;>rfl
  | true =>
   cases d with
   | false=>simp only[D0,h0,J2,Bool.false_and,Bool.or_self,B3];rfl
   | true =>
    cases h1:Nat.beq (Nat.land w.spN o) 0 with
    | true=>simp only[D0,h0,h1,J2,H1,Bool.or_self,B3];rfl
    | false =>simp only[D0,h0,h1,J2,K5,H6,L1,B4,C8];congr 1;exact wk hw h0
lemma na {d:J}{l o:ℕ}{v:Y W}{m:Y ℕ}(k:∀ w∈v,SpOk l w)(h:v.Pairwise (λ a b=>p8 (ql d l o b) (ql d l o a)=false))(j:∀ f∈m,∀ w∈v,p8 f (ql d l o w)=false) : cl d o v m=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[D4] at h;have hw:=k w (by simp);have e:∀ u∈v,SpOk l u:=λ u hu=>k u (by simp[hu])
  change @Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J) (cl d o v (Nat.add (Nat.land (tx d w) o) AA :: m)) true (u8 (Nat.add (Nat.land (tx d w) o) AA) m))
   (cl d o v m) (Nat.beq (Nat.land (tx d w) o) 0)=false
  cases hu:Nat.beq (Nat.land (tx d w) o) 0 with
  | true=>exact ih e h.2 (λ f hf u hu'=>j f hf u (by simp[hu']))
  | false =>
   have ef:Nat.add (Nat.land (tx d w) o) AA=ql d l o w:=by rw[jv hw];rfl
   rw[ef,cf (λ f hf=>by rw[r8];exact j f hf w (by simp))]
   exact ih e h.2 (λ f hf u hu'=>by
    simp only[A8] at hf
    rcases hf with rfl|hf
    · rw[r8];exact h.1 u hu'
    · exact j f hf u (by simp[hu']))
lemma iy {f:ℕ}{m:Y ℕ}(h:u8 f m=true):∃ e∈m,p8 f e=true:=by
 induction m with
 | nil=>simp[u8] at h
 | cons e m ih =>
  change(@Bool.rec (λ_=>J) (u8 f m) true (p8 f e):J)=true at h
  cases h1:p8 f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
lemma mm {d:Y ℕ}(h:cg d=false):d≠[]:=by cases d<;>simp[cg] at h⊢
lemma aj {d:Y ℕ}(h:l0 d=false):2≤ d.length:=by rcases d with _|⟨_,_|_⟩<;>simp[l0,cg] at h⊢
lemma lk (x y:Y ℕ):vd x y=x++y:=by induction x with|nil=>rfl|cons a r ih=>change a :: vd r y=a :: (r++y);rw[ih]
def gx (F0:W->ℕ)(col:ℕ->ℕ)(c:Cm)(A B:List W):Prop := c.a=A.map F0∧c.b=B.map F0 ∧ (∃ κ:ℕ,κ≤ 1∧(∀ u∈A,col u.s=κ)∧(∀ u∈B,col u.s=1 - κ)) ∧ (B=[]->A.length=1) ∧ (B≠[]->(∀ u∈A,∃ v∈B,p8 (F0 u) (F0 v)=true)∧(∀ v∈B,∃ u∈A,p8 (F0 u) (F0 v)=true))
def gw (F0:W->ℕ)(r:List W)(col:ℕ->ℕ)(cs:List Cm):Prop := ∃ ws:List (List W × List W), List.Forall₂ (λ c p=>gx F0 col c p.1 p.2) cs ws ∧ (ws.flatMap (λ p=>p.1++p.2)).Nodup ∧ (∀ w∈ws.flatMap (λ p=>p.1++p.2),w∈r)
lemma qw {F0:W->ℕ}{r:Y W}{col:ℕ->ℕ}{w:W}(c0:col w.s≤ 1)(a3:∀ w'∈r,p8 (F0 w) (F0 w')=true->col w.s≠col w'.s) : ∀ (cs:Y Cm) (S O:Y ℕ) (Q:Y Cm) (A0 B0:Y W) (wsC wsQ:Y (Y W × Y W)), List.Forall₂ (λ c p=>gx F0 col c p.1 p.2) cs wsC -> List.Forall₂ (λ c p=>gx F0 col c p.1 p.2) Q wsQ -> S=A0.map F0->O=B0.map F0 -> (∀ u∈A0,col u.s=col w.s)->(∀ u∈B0,col u.s=1 - col w.s) -> w∈A0->(B0=[]->A0=[w]) -> (B0≠[]->(∀ u∈A0,∃ v∈B0,p8 (F0 u) (F0 v)=true)∧(∀ v∈B0,∃ u∈A0,p8 (F0 u) (F0 v)=true)) -> (A0++B0++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup -> (∀ u∈A0++B0,u∈w :: r) -> (∀ u∈wsC.flatMap (λ p=>p.1++p.2),u∈r) -> (∀ u∈wsQ.flatMap (λ p=>p.1++p.2),u∈r) -> ∃ cs',gw F0 (w :: r) col cs'∧∀ k,ch k (F0 w) cs S O Q=k cs':=by
 classical
 intro cs;induction cs with
 | nil =>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW
  refine⟨⟨S,O⟩ :: Q,⟨(A0,B0) :: wsQ,List.Forall₂.cons ⟨hS,hO,⟨col w.s,c0,hAc,hBc⟩,λ h=>by rw[hB0eq h];rfl,hAB⟩ hqW,?_,?_⟩,λ k=>rfl⟩
  · simpa[D7,J8] using hnd
  · intro u hu;simp only[D7,C3] at hu
    rcases hu with (h|h)|h
    · exact hABr u (by simp[h])
    · exact hABr u (by simp[h])
    · exact C5 _ (hQr u h)
 | cons c cs ih =>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW with
  | cons hc0 hcsW =>
   rename_i p0 wsC
   rcases p0 with ⟨Ca,Cb⟩
   obtain⟨q4,q5,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩:=hc0;have h4:∀ u∈Ca,u∈r:=λ u hu=>hCr u (by simp[D7,hu]);have t:∀ u∈Cb,u∈r:=λ u hu=>hCr u (by simp[D7,hu])
   have q3:u8 (F0 w) c.a=true->∃ (k1:ℕ),∃ u0∈Ca,p8 (F0 w) (F0 u0)=true:=by intro h;rw[q4] at h;obtain⟨e,he,q0⟩:=iy h;obtain⟨u0,j,rfl⟩:=B1.1 he;exact⟨col u0.s,u0,j,q0⟩
   have h3:u8 (F0 w) c.b=true->∃ (k2:ℕ),∃ u0∈Cb,p8 (F0 w) (F0 u0)=true:=by intro h;rw[q5] at h;obtain⟨e,he,q0⟩:=iy h;obtain⟨u0,j,rfl⟩:=B1.1 he;exact⟨col u0.s,u0,j,q0⟩
   have h0:∀ k,ch k (F0 w) (c :: cs) S O Q =
     @Bool.rec (λ_=>Nat)
      (@Bool.rec (λ_=>Nat) (ch k (F0 w) cs S O (c :: Q)) (ch k (F0 w) cs (vd c.a S) (vd c.b O) Q) (u8 (F0 w) c.b))
      (@Bool.rec (λ_=>Nat) (ch k (F0 w) cs (vd c.b S) (vd c.a O) Q) 0 (u8 (F0 w) c.b)) (u8 (F0 w) c.a):=λ_=>rfl
   set d:=wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2);have q1:(A0++B0++Ca++Cb++d).Nodup:=by simpa[d,D7,J8] using hnd
   cases h1:u8 (F0 w) c.a with
   | true =>
    obtain⟨k1,u0,j,n⟩:=q3 h1;have hκne:col w.s≠κ:=by have:=a3 u0 (h4 u0 j) n;rwa[hκa u0 j] at this
    cases h2:u8 (F0 w) c.b with
    | true =>obtain⟨k2,u1,b1,b2⟩:=h3 h2;have:=a3 u1 (t u1 b1) b2;rw[hκb u1 b1] at this;omega
    | false =>
     have q6:(A0++B0++Ca++Cb++d).Perm ((Cb++A0)++(Ca++B0)++d):=by
      have p1:(A0++B0++Ca++Cb).Perm ((Cb++A0)++(Ca++B0)):=by rw[L7];intro x;simp[List.count_append];omega
      exact p1.append_right d
     have z:((Cb++A0)++(Ca++B0)++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q6.nodup_iff.1 q1;simpa[d,J8] using this
     obtain⟨cs',q2,h9⟩:=ih (vd c.b S) (vd c.a O) Q (Cb++A0) (Ca++B0) wsC wsQ hcsW hqW
      (by rw[lk,q5,hS,K3]) (by rw[lk,q4,hO,K3])
      (λ u hu=>by simp only[C3] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only[C3] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hBc u hu)
      (by simp[hwA])
      (λ hnil=>absurd (F7 B0 j) (by rw[hnil];simp))
      (λ_=>⟨λ u hu=>by
        simp only[C3] at hu
        rcases hu with hu|hu
        · obtain⟨v,hv,h6⟩:=(hCab (K7 hu)).2 u hu;exact⟨v,by simp[hv],by rwa[r8]⟩
        · by_cases h7:B0=[]
          · have a2:u=w:=by rw[hB0eq h7] at hu;simpa using hu
            exact⟨u0,by simp[j],a2 ▸ n⟩
          · obtain⟨v,hv,h6⟩:=(hAB h7).1 u hu;exact⟨v,by simp[hv],h6⟩,
       λ v hv=>by
        simp only[C3] at hv
        rcases hv with hv|hv
        · by_cases a4:Cb=[]
          · have a1:=hCb0 a4
            rcases Ca with _|⟨x,_|_⟩
            · simp at a1
            · have b3:v=x:=by simpa using hv
              have b0:u0=x:=by simpa using j
              exact⟨w,by simp[hwA],by rw[b3,<-b0];exact n⟩
            · simp at a1
          · obtain⟨u,hu,h5⟩:=(hCab a4).1 v hv;exact⟨u,by simp[hu],by rwa[r8]⟩
        · obtain⟨u,hu,h5⟩:=(hAB (K7 hv)).2 v hv
          exact⟨u,by simp[hu],h5⟩⟩)
      z
      (λ u hu=>by simp only[C3] at hu;rcases hu with (h|h)|(h|h);exact C5 _ (t u h);exact hABr u (by simp[h]);exact C5 _ (h4 u h);exact hABr u (by simp[h]))
      (λ u hu=>hCr u (by simp[D7,hu])) hQr
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
   | false =>
    cases h2:u8 (F0 w) c.b with
    | true =>
     obtain⟨k2,u0,j,n⟩:=h3 h2;have h8:Cb≠[]:=K7 j;have hκeq:col w.s=κ:=by have:=a3 u0 (t u0 j) n;rw[hκb u0 j] at this;omega
     have q7:(A0++B0++Ca++Cb++d).Perm ((Ca++A0)++(Cb++B0)++d):=by
      have p2:(A0++B0++Ca++Cb).Perm ((Ca++A0)++(Cb++B0)):=by rw[L7];intro x;simp[List.count_append];omega
      exact p2.append_right d
     have z:((Ca++A0)++(Cb++B0)++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q7.nodup_iff.1 q1;simpa[d,J8] using this
     obtain⟨cs',q2,h9⟩:=ih (vd c.a S) (vd c.b O) Q (Ca++A0) (Cb++B0) wsC wsQ hcsW hqW
      (by rw[lk,q4,hS,K3]) (by rw[lk,q5,hO,K3])
      (λ u hu=>by simp only[C3] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only[C3] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hBc u hu)
      (by simp[hwA])
      (λ hnil=>absurd (F7 B0 j) (by rw[hnil];simp))
      (λ_=>⟨λ u hu=>by
        simp only[C3] at hu
        rcases hu with hu|hu
        · obtain⟨v,hv,h6⟩:=(hCab h8).1 u hu;exact⟨v,by simp[hv],h6⟩
        · by_cases h7:B0=[]
          · have a2:u=w:=by rw[hB0eq h7] at hu;simpa using hu
            exact⟨u0,by simp[j],a2 ▸ n⟩
          · obtain⟨v,hv,h6⟩:=(hAB h7).1 u hu;exact⟨v,by simp[hv],h6⟩,
       λ v hv=>by
        simp only[C3] at hv
        rcases hv with hv|hv
        · obtain⟨u,hu,h5⟩:=(hCab h8).2 v hv;exact⟨u,by simp[hu],h5⟩
        · obtain⟨u,hu,h5⟩:=(hAB (K7 hv)).2 v hv;exact⟨u,by simp[hu],h5⟩⟩)
      z
      (λ u hu=>by simp only[C3] at hu;rcases hu with (h|h)|(h|h);exact C5 _ (h4 u h);exact hABr u (by simp[h]);exact C5 _ (t u h);exact hABr u (by simp[h]))
      (λ u hu=>hCr u (by simp[D7,hu])) hQr
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
    | false =>
     have q8:(A0++B0++Ca++Cb++d).Perm (A0++B0++wsC.flatMap (λ p=>p.1++p.2)++(Ca++Cb)++wsQ.flatMap (λ p=>p.1++p.2)):=by rw[L7];intro x;simp[d,List.count_append];omega
     have z:(A0++B0++wsC.flatMap (λ p=>p.1++p.2)++((Ca,Cb) :: wsQ).flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q8.nodup_iff.1 q1;simpa[D7,J8] using this
     obtain⟨cs',q2,h9⟩:=ih S O (c :: Q) A0 B0 wsC ((Ca,Cb) :: wsQ) hcsW
      (List.Forall₂.cons ⟨q4,q5,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩ hqW)
      hS hO hAc hBc hwA hB0eq hAB z hABr
      (λ u hu=>hCr u (by simp[D7,hu]))
      (λ u hu=>by simp only[D7,C3] at hu;rcases hu with (h|h)|h;exact h4 u h;exact t u h;exact hQr u h)
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
lemma sg {F0:W->ℕ}{col:ℕ->ℕ}:∀ (v r:Y W) (cs:Y Cm), (∀ w∈v,col w.s≤ 1)->gw F0 r col cs -> (v++r).Nodup -> (∀ w∈v,∀ w'∈r,p8 (F0 w) (F0 w')=true->col w.s≠col w'.s) -> v.Pairwise (λ a b=>p8 (F0 b) (F0 a)=true->col b.s≠col a.s) -> ∃ cs',gw F0 (v++r) col cs'∧pv (v.map F0) cs=(bif l6 cs' false then 1 else 2):=by
 intro v;induction v with
 | nil=>intro r cs _ hok _ _ _;exact⟨cs,hok,by simp only[List.map_nil,pv];cases l6 cs false<;>rfl⟩
 | cons w v ih =>
  intro r cs h1 hok hnd h3 h4;rw[D4] at h4;obtain⟨ws,q2,h0,k⟩:=hok
  have e:w∉v∧w∉r∧(v++r).Nodup:=by have n:=D8.1 hnd;exact⟨λ hv=>n.1 (F7 r hv),λ hr=>n.1 (H4 v hr),n.2⟩
  have d:w∉ws.flatMap (λ p:Y W × Y W=>p.1++p.2):=λ h=>e.2.1 (k w h)
  have z:([w]++[]++ws.flatMap (λ p:Y W × Y W=>p.1++p.2)++([]:Y (Y W × Y W)).flatMap (λ p:Y W × Y W=>p.1++p.2)).Nodup:=by simpa using D8.2 ⟨d,h0⟩
  obtain⟨q0,h8,h5⟩:=qw (F0:=F0) (r:=r) (col:=col) (w:=w) (h1 w (by simp)) (h3 w (by simp))
   cs [F0 w] [] [] [w] [] ws [] q2 List.Forall₂.nil rfl rfl
   (by simp) (by simp) (by simp) (λ_=>rfl) (by simp) z (by simp) k (by simp)
  have h7:(v++(w :: r)).Nodup:=(List.perm_middle (l₁:=v) (l₂:=r) (a:=w)).symm.nodup_iff.1 hnd
  obtain⟨q1,h9,h6⟩:=ih (w :: r) q0 (λ x hx=>h1 x (by simp[hx])) h8 h7
   (λ x hx w' hw'=>by
    simp only[A8] at hw';rcases hw' with rfl|hw'
    · exact h4.1 x hx
    · exact h3 x (by simp[hx]) w' hw') h4.2
  obtain⟨q3,h2,j,t⟩:=h9
  refine⟨q1,⟨q3,h2,j,λ u hu=>by
   have:=t u hu;simp only[C3,A8] at this⊢
   rcases this with h|rfl|h;exact A3 (A4 h);exact A3 (A3 rfl);exact A4 h⟩,?_⟩
  change ch (pv (v.map F0)) (F0 w) cs [F0 w] [] []=_;rw[h5,h6]
lemma w5 {F0:W->ℕ}{col:ℕ->ℕ}{c:Cm}{A B:Y W}(k:gx F0 col c A B)(u:B≠[])(t:W)(d:t∉A++B) : ∃ p q:W,p∈A++B∧q∈A++B∧p≠q∧p≠t∧q≠t∧p8 (F0 p) (F0 q)=true:=by
 obtain⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=k;obtain⟨y,hy⟩:=List.exists_mem_of_ne_nil B u;obtain⟨x,hx,n⟩:=(hAB u).2 y hy;have j:x≠y:=λ e=>by have h1:=hκa x hx;have h2:=hκb y hy;rw[e] at h1;omega
 exact⟨x,y,by simp[hx],by simp[hy],j,λ e=>d (by simp[e ▸ hx]),λ e=>d (by simp[e ▸ hy]),n⟩
lemma fq {F0:W->ℕ}{col:ℕ->ℕ}{c:Cm}{A B:Y W}(h3:gx F0 col c A B)(u:(A++B).Nodup)(z:2≤ A.length)(j:2≤ B.length)(n:W) : ∃ p q:W,p∈A++B∧q∈A++B∧p≠q∧p≠n∧q≠n∧p8 (F0 p) (F0 q)=true:=by
 obtain⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=h3;have k:B≠[]:=by intro e;rw[e] at j;simp at j
 have h0:A.Nodup:=(K9.1 u).1;have h1:B.Nodup:=(K9.1 u).2.1;have d:∀ x∈A,x∉B:=λ x hx hB=>(K9.1 u).2.2 x hx x hB rfl
 by_cases h2:n∈A
 · rcases A with _|⟨x1,_|⟨x2,At⟩⟩
   · simp at z
   · simp at z
   · have t:x1≠x2:=λ e=>(D8.1 h0).1 (by simp[e])
     obtain⟨x,hx,h4⟩:∃ x∈x1 :: x2 :: At,x≠n:=by by_cases h:x1=n;exact⟨x2,by simp,λ e=>t (h.trans e.symm)⟩;exact⟨x1,by simp,h⟩
     obtain⟨y,hy,v⟩:=(hAB k).1 x hx;exact⟨x,y,F7 _ hx,H4 _ hy,λ e=>d x hx (e ▸ hy),h4,λ e=>d n h2 (e ▸ hy),v⟩
 · rcases B with _|⟨y1,_|⟨y2,Bt⟩⟩
   · simp at j
   · simp at j
   · have t:y1≠y2:=λ e=>(D8.1 h1).1 (by simp[e])
     obtain⟨y,hy,h5⟩:∃ y∈y1 :: y2 :: Bt,y≠n:=by by_cases h:y1=n;exact⟨y2,by simp,λ e=>t (h.trans e.symm)⟩;exact⟨y1,by simp,h⟩
     obtain⟨x,hx,v⟩:=(hAB k).2 y hy;exact⟨x,y,F7 _ hx,H4 _ hy,λ e=>d x hx (e ▸ hy),λ e=>h2 (e ▸ hx),h5,v⟩
lemma fm {F0:W->ℕ}{r:Y W}{col:ℕ->ℕ} : ∀ (cs:Y Cm) (ws:Y (Y W × Y W)) (s:J) (wa:W), List.Forall₂ (λ c p=>gx F0 col c p.1 p.2) cs ws -> (ws.flatMap (λ p=>p.1++p.2)).Nodup -> (∀ w∈ws.flatMap (λ p=>p.1++p.2),w∈r) -> (s=true->∃ c0 A0 B0,gx F0 col c0 A0 B0∧B0≠[]∧(∀ u∈A0++B0,u∈r)∧(∀ u∈A0++B0,u∉ws.flatMap (λ p=>p.1++p.2))) -> l6 cs s=false -> ∃ p q:W,p∈r∧q∈r∧p≠q∧p≠wa∧q≠wa∧p8 (F0 p) (F0 q)=true:=by
 intro cs;induction cs with
 | nil=>intro _ s _ _ _ _ _ h;simp[l6] at h
 | cons c cs ih =>
  intro ws s wa hcw hnd hr hs hst
  cases hcw with
  | cons hc0 hcsW =>
   rename_i p ws
   rcases p with ⟨A,B⟩
   rw[D7] at hnd;have d:=K9.1 hnd;have j:∀ u∈A++B,u∈r:=λ u hu=>hr u (by rw[D7];exact F7 _ hu);have h5:∀ u∈ws.flatMap (λ p=>p.1++p.2),u∈r:=λ u hu=>hr u (by rw[D7];exact H4 _ hu)
   have k:∀ u∈A++B,u∉ws.flatMap (λ p=>p.1++p.2) :=λ u hu hmem=>d.2.2 u hu u hmem rfl
   change(@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (l6 cs true) (l0 c.b)) (l6 cs true) (l0 c.a))
     false s)
    (l6 cs s) (cg c.b):J)=false at hst
   cases t:cg c.b with
   | true =>
    rw[t] at hst
    exact ih ws s wa hcsW d.2.1 h5 (λ hs1=>by
     obtain⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs hs1
     exact⟨c0,A0,B0,h1,h2,h3,λ u hu hmem=>h4 u hu (by rw[D7];exact H4 _ hmem)⟩) hst
   | false =>
    have n:B≠[]:=by intro e;have:=mm t;rw[hc0.2.1,e] at this;exact this rfl
    rw[t] at hst
    cases s with
    | true =>
     obtain⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs rfl
     by_cases h6:wa∈A0++B0
     · have h9:wa∉A++B:=λ h=>h4 wa h6 (by rw[D7];exact F7 _ h);obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=w5 hc0 n wa h9;exact⟨p,q,j p hp,j q hq,v,z,h0,hh⟩
     · obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=w5 h1 h2 wa h6;exact⟨p,q,h3 p hp,h3 q hq,v,z,h0,hh⟩
    | false =>
     dsimp only at hst
     cases h7:l0 c.a with
     | true =>rw[h7] at hst;exact ih ws true wa hcsW d.2.1 h5 (λ_=>⟨c,A,B,hc0,n,j,k⟩) hst
     | false =>
      rw[h7] at hst;dsimp only at hst
      cases h8:l0 c.b with
      | true =>rw[h8] at hst;exact ih ws true wa hcsW d.2.1 h5 (λ_=>⟨c,A,B,hc0,n,j,k⟩) hst
      | false =>
       have q0:2≤ A.length:=by have:=aj h7;rw[hc0.1,G4] at this;exact this
       have q1:2≤ B.length:=by have:=aj h8;rw[hc0.2.1,G4] at this;exact this
       obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=fq hc0 d.1 q0 q1 wa;exact⟨p,q,j p hp,j q hq,v,z,h0,hh⟩
lemma aa2 (u d:ℕ):oaF u d=Nat.beq (Nat.xor (Nat.land u d) u) 0:=by
 unfold oaF;rw[bR]
 cases hu:Nat.beq u 0 with
 | true=>have e:=A5 hu;subst e;simp[nl,nx]
 | false =>
  simp only[B3]
  cases h:Nat.beq (Nat.land u d) u with
  | true =>have e:u&&&d=u:=A5 h;symm;change Nat.beq ((u&&&d)^^^u) 0=true;rw[e,K4];rfl
  | false =>
   symm;apply E2.2;intro h0;have e0:(u&&&d)^^^u=0:=A5 h0
   have j:u&&&d=u:=by
    apply A7;intro i;have:=congrArg (λ n=>n.testBit i) e0;simp only[B6,K0] at this
    cases h1:(u&&&d).testBit i<;>cases h2:u.testBit i<;>simp_all
   rw[show Nat.land u d=u from j,D9] at h;simp at h
lemma aa3 (u d:ℕ):oaT u d=Nat.beq (Nat.land u d) 0:=by
 unfold oaT;rw[bR]
 cases hu:Nat.beq u 0 with
 | true=>have e:=A5 hu;subst e;simp[nl]
 | false=>rfl
def f6 (n e:ℕ):(W->W->Bool->Bool->ℕ->ℕ->ℕ->ℕ->ℕ->Bool)->W->W->Bool->Bool->ℕ->ℕ->ℕ->ℕ->ℕ->Bool := bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma ae0 (f:ℕ->Y W->J)(d:J)(l m g e n z:ℕ)(v:Y W)(h:∀ w∈v,SpOk l w)(go:(X->X->J)->Y X->J) : fj f d l m g e n z v go=go (m7 (f6 n e (mid f m g e (Nat.pred n) z v))) (v.map (t8 d l (d4 d l v))):=by
 rw[<-jg h];unfold fj f6
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma v8 {n e:ℕ}{h:W->W->J->J->ℕ->ℕ->ℕ->ℕ->ℕ->J}{a c:W}{j k:J}{s p q x y:ℕ}(d:f6 n e h a c j k s p q x y=false)(t:¬ n≤ e->j=true∧k=true)(u:¬ n+1≤ e->j=true∨k=true) : h a c j k s p q x y=false:=by
 unfold f6 at d
 cases b1:Nat.ble n e with
 | false =>
  have:=t (λ h=>by rw[B9 h] at b1;simp at b1)
  rw[b1,this.1,this.2] at d;rw[this.1,this.2];exact d
 | true =>
  cases b2:Nat.ble (Nat.succ n) e with
  | false =>
   have:=u (λ h=>by rw[B9 h] at b2;simp at b2)
   rw[b1,b2] at d
   rcases this with rfl|rfl
   · exact d
   · cases j<;>exact d
  | true=>rw[b1,b2] at d;exact d
def kn (d d':Bool)(l o:ℕ)(a c:W):ℕ:=bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN) else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma wx {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : Nat.land (Nat.land (sp d l a.s) o) c.p=Nat.land (Nat.land (sp d l a.s) o) c.s:=by rw[e.ep];apply A7;intro i;simp only[nl,c8,A2];cases l.testBit i<;>simp
lemma wy {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : Nat.land (Nat.land (sp d l a.s) o) c.q=Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):=by rw[e.eq];apply A7;intro i;simp only[nl,nsr,c8,A2];cases l.testBit i<;>simp
lemma af3 {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : oaF (Nat.land (sp d l a.s) o) c.p=oaF (Nat.land (sp d l a.s) o) c.s:=by unfold oaF;rw[wx e]
lemma af4 {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : oaT (Nat.land (sp d l a.s) o) c.q=oaT (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):=by unfold oaT;rw[wy e]
lemma k5 {h:W->W->J->J->ℕ->ℕ->ℕ->ℕ->ℕ->J}{d:J}{l o:ℕ}{a c:W}(k:SpOk l a)(n:SpOk l c)(j:m7 h (t8 d l o a) (t8 d l o c)=false)(e:J) : h a c (Nat.beq (kn d e l o a c) 0) (Nat.beq (kn d e l o c a) 0) (f5 e a c).s (f5 e a c).p (f5 e a c).q (f5 e a c).a (f5 e a c).b=false:=by
 simp only[m7,t8,bR] at j;rw[Bool.cond_eq_ite] at j
 split_ifs at j with h1
 · cases e
   · rw[Bool.not_eq_true,af3 n,af3 k,aa2,aa2] at h1;exact h1
   · rw[af4 n,af4 k,aa3,aa3] at j;exact j
lemma z9 {nr:ℕ}{f:ℕ->Y W->J}{m g e n z:ℕ}{v r0:Y W}{a c:W}{k j:J}{d:J}(h:u9 nr f m g e n z v a c k j (f5 d a c).s (f5 d a c).p (f5 d a c).q (f5 d a c).a (f5 d a c).b=false)(h6:(f5 d a c).s≠0)(h7:(f5 d a c).s≠m)(h5:Nat.beq (Nat.land (z+(a.c&&&c.c) - (f5 d a c).c - (bif k then 0 else a.c) - (bif j then 0 else c.c)) g) g=true)(u:∀ h',kd (b5 nr d a c) v h'=h' r0) : ad7 f g e n (z+(a.c&&&c.c) - (f5 d a c).c) a.c c.c a.s c.s k j r0=false:=by
 have h2:Nat.beq (f5 d a c).s 0=false:=E2.2 λ h0=>h6 (A5 h0);have h3:Nat.beq (f5 d a c).s m=false:=E2.2 λ h1=>h7 (A5 h1)
 have h4:(⟨(f5 d a c).s,(f5 d a c).a,(f5 d a c).b,(f5 d a c).c,nr,(f5 d a c).p,(f5 d a c).q,Nat.xor (f5 d a c).p (Nat.land (f5 d a c).p (f5 d a c).q),Nat.xor (f5 d a c).q (Nat.land (f5 d a c).p (f5 d a c).q)⟩:W)=b5 nr d a c:=by cases d<;>rfl
 have h8:Nat.lor (f5 d a c).a (f5 d a c).b=(f5 d a c).c:=by cases d<;>rfl
 have h9:(@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (f5 d a c).c) a.c) c.c) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (f5 d a c).c) a.c) j) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (f5 d a c).c) c.c) (Nat.sub (Nat.add z (Nat.land a.c c.c)) (f5 d a c).c) j) k) =
   z+(a.c&&&c.c) - (f5 d a c).c - (bif k then 0 else a.c) - (bif j then 0 else c.c):=by
  cases k<;>cases j<;>simp
 unfold u9 at h;simp only[h8,h9,bR] at h;have t:Nat.beq (Nat.land (z+(a.c&&&c.c) - (f5 d a c).c - (bif k then 0 else a.c) - (bif j then 0 else c.c)) g) g=true:=h5;rw[t] at h;simp only[B4,h2,h3,B3] at h;rw[h4,u] at h;exact h
lemma z8 {f:ℕ->Y W->J}{g e n z x y a c:ℕ}{k t:J}{j:Y W}(h:ad7 f g e n z x y a c k t j=false) : (k=true->t=true->rm a c j (f z)=false) ∧ (t=true->n+1≤ e->Nat.beq (Nat.land (z - x) g) g=true->du c j (f (z - x))=false) ∧ (k=true->n+1≤ e->c7 f g (du a j) (z - y)=false) ∧ (n+2≤ e->Nat.beq (Nat.land (z - x) g) g=true->c7 f g (λ h=>h j) (z - x - y)=false):=by
 simp only[ad7,bR] at h;have b1:n+1≤ e->Nat.ble (Nat.succ n) e=true:=λ h=>B9 h;have b2:n+2≤ e->Nat.ble (Nat.succ (Nat.succ n)) e=true:=λ h=>B9 h;refine⟨?_,?_,?_,?_⟩
 · intro h1 h2;subst h1 h2;revert h;simp only[B4];cases rm a c j (f z)<;>simp
 · intro h1 h2 hg;subst h1;rw[b1 h2] at h;have d:Nat.beq (Nat.land (Nat.sub z x) g) g=true:=hg;rw[d] at h;revert h;simp only[B4]
   cases du c j (f (Nat.sub z x))<;>simp
 · intro h1 h2;subst h1;rw[b1 h2] at h
   cases d:Nat.beq (Nat.land (Nat.sub z x) g) g<;>rw[d] at h<;>revert h<;>simp only[B4,B3]
   · cases c7 f g (du a j) (Nat.sub z y)<;>simp
   · cases c7 f g (du a j) (Nat.sub z y)<;>simp
 · intro h2 hg;rw[b1 (by omega),b2 h2] at h;have d:Nat.beq (Nat.land (Nat.sub z x) g) g=true:=hg;rw[d] at h;revert h;simp only[B4]
   cases c7 f g (λ h=>h j) (Nat.sub (Nat.sub z x) y)<;>simp
lemma Live.rel {R':ℕ->ℕ}{m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S)(e:∀ d a b,Al R d a b->Al R' d a b):Live R' m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | bi hab hal _ ih=>exact .bi hab (e _ _ _ hal) ih
lemma Bi.rel {R':ℕ->ℕ}{a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(k:∀ d a b,Al R d a b->Al R' d a b):Bi R' d a b S S':=by obtain⟨e,U,e1,e2,j⟩:=h;exact⟨e,U,e1,e2,k _ _ _ j⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
end sound
lemma se : ∀ {m:Y ℕ},m.Pairwise (λ p q=>p8 p q=false)->ab4 m=false:=by
 intro m
 induction m with
 | nil=>intro _;rfl
 | cons f t ih =>intro h;rw[D4] at h;change(@Bool.rec (λ_=>J) (ab4 t) true (u8 f t):J)=false;rw[bR,cf h.1,ih h.2];rfl
lemma ac2 (F:W->ℕ)(f:ℕ)(t:Y W):qk f (t.map F)=(t.filter (λ q=>p8 f (F q))).map F:=by
 induction t with
 | nil=>rfl
 | cons x t ih =>
  change(@Bool.rec (λ_=>Y ℕ) (qk f (t.map F)) (F x :: qk f (t.map F)) (p8 f (F x)):Y ℕ)=_;rw[D0]
  cases p8 f (F x)<;>simp[ih]
lemma yg {F:W->ℕ}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 0)(e:v.Pairwise (λ a b=>p8 (F a) (F b)=true->col a.s≠col b.s)):ab4 (v.map F)=false:=by
 refine se ?_;rw[F6];refine e.imp_of_mem λ{a b} ha hb h=>?_
 cases hh:p8 (F a) (F b)
 · rfl
 · exfalso;have:=h hh;have:=d a ha;have:=d b hb;omega
lemma cr {d g:Y ℕ->J}{c:ℕ}(j:d []=false)(k:∀ a t,d (a :: t)=false∨d (a :: t)=@Bool.rec (λ_=>J) (d t) true (g (qk a t)))(hg:∀ {F:W->ℕ} {col:ℕ->ℕ} {v:Y W},(∀ w∈v,col w.s≤ c) -> v.Pairwise (λ a b=>p8 (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false){F:W->ℕ}{col:ℕ->ℕ}:∀ {v:Y W},(∀ w∈v,col w.s≤ c+1) -> v.Pairwise (λ a b=>p8 (F a) (F b)=true->col a.s≠col b.s) -> d (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact j
 | cons w t ih =>
  intro hc hp;rw[D4] at hp
  rcases k (F w) (t.map F) with h0|h1
  · exact h0
  · rw[C8,h1,bR,ac2]
    have h:g ((t.filter (λ q=>p8 (F w) (F q))).map F)=false:=by
     let e:ℕ->ℕ:=λ x=>if col x< col w.s then col x else col x - 1;refine hg (col:=e) ?_ ?_
     · intro u hu;rw[D6] at hu;have h0:=hc w (by simp);have h1:=hc u (by simp[hu.1]);have h2:=hp.1 u hu.1 hu.2;dsimp only[e];split_ifs<;>omega
     · refine(hp.2.sublist F5).imp_of_mem λ{a b} ha hb hab hh=>?_;rw[D6] at ha hb;have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh;dsimp only[e];split_ifs<;>omega
    rw[h,B3];exact ih (λ u hu=>hc u (by simp[hu])) hp.2
lemma yj {F:W->ℕ}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 1)(e:v.Pairwise (λ a b=>p8 (F a) (F b)=true->col a.s≠col b.s)):ak6 (v.map F)=false :=
 cr (c:=0) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>yg h1 h2) d e
lemma qc {F:W->ℕ}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 2)(e:v.Pairwise (λ a b=>p8 (F a) (F b)=true->col a.s≠col b.s)):yk (v.map F)=false :=
 cr (c:=1) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>yj h1 h2) d e
lemma qd {F:W->ℕ}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 3)(e:v.Pairwise (λ a b=>p8 (F a) (F b)=true->col a.s≠col b.s)):yl (v.map F)=false :=
 cr (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩<;>[left;left;left;left;right]<;>rfl) (λ h1 h2=>qc h1 h2) d e
lemma ym {F:W->ℕ}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 4)(e:v.Pairwise (λ a b=>p8 (F a) (F b)=true->col a.s≠col b.s)):ab5 (v.map F)=false :=
 cr (c:=3) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩⟩<;>[left;left;left;left;left;right]<;>rfl) (λ h1 h2=>qd h1 h2) d e
def NK (R:ℕ->ℕ)(m T k' t:ℕ)(S:Finset ℕ):Prop := (∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->S1.card< S.card) ∧ ∀ a S1 k0 t0,k'=k0+1->t=t0+1->Un m a S S1->Live R m T k0 t0 S1->S1.card≤ S.card
lemma ai.nodup {v:Y W}{S:I ℕ}(h:ai v S):v.Nodup:=List.Nodup.of_map _ h.1
lemma zy {R:ℕ->ℕ}{m T k' t:ℕ}{S:I ℕ}(hm:Min R m T k' t S)(hx:k'≤ S.card+t)(av:∀ a:ℕ,a∈S->∃ p q:ℕ,p∈S∧q∈S∧p≠q∧p≠a∧q≠a∧Ht NN m T (pos' t) S p q):NK R m T k' t S:=by
 have he:∀ t',pos' t=true∨t=t'->pos' t=true∨t'=0:=by
  intro t' h;rcases h with h|h;exact A3 h;subst h
  rcases K6 t with h|h;exact A4 h;exact A3 (by simp[pos',h])
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U)->S1=insert (op d a b) U->a∈U->b∉U->False:=by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha j;have v:=hb.1;have z:op d a b∉insert a (insert b U):=λ h=>hb.fresh hl hm.2 (b6 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>z (by simp[h]);have eS:insert a (insert b U)=insert b U:=B5 (by simp[ha]);obtain⟨x,f,h1,h2,h3⟩:=py (N:=NN) (e:=pos' t) hl (hb.min hl hm.2).2 (he t (A4 rfl));rw[A1 hf] at h1;rw[eS,A1 j] at hx;obtain⟨p,q,hp,hq,u,k,n,hh⟩:=av a (by simp);have:=iz v (A4 rfl) hl hp hq (λ e=>absurd e k) (λ_=>j) (λ e=>absurd e n) (λ_=>j) hh;have m1:=f3 (g:=op d a b) hp;have m2:=f3 (g:=op d a b) hq
  have h6:(if p=a∨p=b then op d a b else p)≠(if q=a∨q=b then op d a b else q):=by
   simp only[k,n,G0];have h4:p=b∨p∈U:=by simp at hp;grind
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
     · exact kb d b a S1 k0 hk' hb.symm hl U (by rw[e1,E4]) (by rw[e2,f8]) j ha
     · have:S.card=U.card+2:=by rw[e1,A1 (by simp[v,ha]),A1 j]
       omega
 · rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc;obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm.2 (b6 _ _ (by simp[h]));have ha:a∈U:=by by_contra ha;rw[A1 hf,A1 ha] at hc;omega
   have eS:insert a U=U:=B5 ha;obtain⟨x,f,h1,h2,h3⟩:=py (N:=NN) (e:=true) hl (hu.min hl hm.2).2 (A3 rfl);rw[A1 hf] at h1;rw[eS] at hx;obtain⟨p,q,hp,hq,u,k,n,hh⟩:=av a (by simp);have h0:pos' (t0+1)=true:=by simp[pos']
   rw[h0] at hh;have:=am9 hp hq (λ e=>absurd e k) (λ e=>absurd e n) hh;simp only[k,n,if_false] at this;have m1:p∈insert (a^^^m) U:=by rw[eS] at hp;simp[hp]
   have m2:q∈insert (a^^^m) U:=by rw[eS] at hq;simp[hq]
   have k1:=h3 _ m1 _ m2 u this;have c1:=h2 _ m1;have c2:=h2 _ m2;omega
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
end sound
def g5 (l m:ℕ)(a:W):W:=⟨a.s^^^m,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩
lemma xf {l m:ℕ}{a:W}(e:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true)(h:SpOk l a) : SpOk l (g5 l m a):=by
 have ep:(g5 l m a).p=Nat.land (g5 l m a).s l:=by
  change Nat.xor a.p l=Nat.land (a.s^^^m) l;rw[h.ep];apply A7;intro i;simp only[nl,nx,B6,A2]
  cases d:l.testBit i;· simp
  · simp[(e i d).1]
 have eq:(g5 l m a).q=Nat.land (Nat.shiftRight (g5 l m a).s NN) l:=by
  change Nat.xor a.q l=Nat.land (Nat.shiftRight (a.s^^^m) NN) l;rw[h.eq];apply A7;intro i;simp only[nl,nx,nsr,B6,A2,E0]
  cases d:l.testBit i;· simp
  · simp[(e i d).2]
 refine⟨ep,eq,ab1 e h,?_⟩;change a.sp0=Nat.xor (Nat.xor a.q l) (Nat.land (Nat.xor a.p l) (Nat.xor a.q l));rw[h.es0,h.ep,h.eq];apply A7;intro i;simp only[nl,nx,nsr,c8,B6,A2,E0]
 cases l.testBit i
 · simp
 · simp only[E6,H6,b8,B3]
   cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>rfl
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
end sound
lemma qh {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w) : ∀ a b k,aq l v a b k=k (Nat.lor a (cov false l v)) (Nat.xor l (s8 false l v a b)):=by
 induction v with
 | nil=>intro a b k;change k a (Nat.xor l b)=k (Nat.lor a 0) (Nat.xor l b);simp[no]
 | cons w v ih =>intro a b k;have hw:=(d w (by simp)).es0;change aq l v (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k=_;rw[hw,ih (λ u hu=>d u (by simp[hu]))];congr 1;change Nat.lor (Nat.lor a (sp false l w.s)) (cov false l v)=Nat.lor a (Nat.lor (sp false l w.s) (cov false l v));simp[no,Nat.or_assoc]
lemma ke {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w)(k:ℕ->ℕ->J) : aq l v 0 0 k=k (cov false l v) (d4 false l v):=by rw[qh d];simp[no,d4,lc]
lemma kh {R:ℕ->ℕ}{l m T k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(h:∀ i,l.testBit i=true->Lg NN m T i)(z:SpOk l a)(k:ai v S)(hb:Un m a.s S S')(hl:Live R m T k' 0 S') : Nat.beq (Nat.land a.spN (Nat.xor l (cov false l v))) (Nat.xor l (cov false l v))=true:=by
 have u:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true:=λ i hi=>⟨(h i hi).1,(h i hi).2.1⟩;rw[ab1 u z,J5];apply A7;intro i;simp only[nl,nx,A2,B6]
 cases d:l.testBit i
 · have n:(cov false l v).testBit i=false:=by
    cases hc:(cov false l v).testBit i;rfl
    obtain⟨w,_,hw⟩:=(m4 false l i v).1 hc;rw[c8,d] at hw;simp at hw
   simp[n]
 · cases hc:(cov false l v).testBit i
   · simp only[Bool.bne_false,E6];obtain⟨m1,m2,t1,t2⟩:=h i d;obtain⟨w,hw,j⟩:=hl.cov m1 m2 t1 t2;change b8 NN false w i=true at j;have e:=hb.sub.2 hw;simp only[A6] at e
     rcases e with rfl|hwS
     · rw[c8,d,j];rfl
     · obtain⟨w',e,rfl⟩:=k.mem.1 hwS;have t:(cov false l v).testBit i=true:=(m4 false l i v).2 ⟨w',e,by rw[c8,d,j];rfl⟩;rw[t] at hc;simp at hc
   · simp
lemma rb {R:ℕ->ℕ}{l m T k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(n:∀ i,l.testBit i=true->Lg NN m T i)(z:SpOk l a)(j:ai v S)(hb:Un m a.s S S')(hl:Live R m T k' 0 S')(ha:a∈v)(u:a.s∉S') : Nat.beq (Nat.land a.sp0 (d4 false l v)) 0=true:=by
 rw[z.es0,J5];apply A7;intro i;simp only[K0]
 cases hu:(Nat.land (sp false l a.s) (d4 false l v)).testBit i
 · rfl
 · exfalso;obtain⟨t,d,h0⟩:=y4 j ha hu;obtain⟨m1,m2,t1,t2⟩:=n i t;obtain⟨w,hw,h⟩:=hl.cov m1 m2 t1 t2;change b8 NN false w i=true at h;have k:=hb.sub.2 hw;simp only[A6] at k
   rcases k with rfl|hwS
   · simp only[b8,B3,B6,m1,m2] at d h
     cases h1:a.s.testBit i<;>cases h2:a.s.testBit (NN+i)<;>simp[h1,h2] at d h
   · exact absurd h (by rw[h0 w hwS (λ e=>u (e ▸ hw))];simp)
lemma qv {o:W}:∀ {u:Y W} {P1 P2:Y W->J}, (∀ x,P1 x=true->P2 x=true)->kd o u P1=true->kd o u P2=true:=by
 intro u;induction u with
 | nil=>intro P1 P2 hi h;exact hi _ h
 | cons x t ihu =>
  intro P1 P2 hi h
  change(@Bool.rec (λ_=>J) (kd o t (λ r=>P1 (x :: r)))
   (@Bool.rec (λ_=>J) (P1 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s):J)=true at h
  change(@Bool.rec (λ_=>J) (kd o t (λ r=>P2 (x :: r)))
   (@Bool.rec (λ_=>J) (P2 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s):J)=true
  cases e:Nat.ble x.s o.s with
  | false=>rw[e] at h;exact ihu (λ r hr=>hi _ hr) h
  | true =>
   rw[e] at h
   cases d:Nat.beq o.s x.s with
   | true=>rw[d] at h;exact h
   | false=>rw[d] at h;exact hi _ h
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
end sound
lemma j5 {p:X->J}{d:Y X}(h:l7 p d=false):∀ c∈d,p c=false:=by
 induction d with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (l7 p r) true (p a):J)=false at h;rw[bR] at h;intro c hc;simp only[A8] at hc
  rcases hc with rfl|hc
  · revert h;cases p c<;>simp
  · refine ih ?_ c hc;revert h;cases l7 p r<;>simp
lemma rf {h:X->X->J}{e:Y X}(d:rc h e=false):e.Pairwise (λ a c=>h a c=false):=by
 induction e with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (rc h r) true (l7 (h a) r):J)=false at d;rw[bR] at d;rw[D4];constructor
  · apply j5;revert d;cases l7 (h a) r<;>simp
  · apply ih;revert d;cases rc h r<;>simp
lemma kl {x y:ℕ}(h:x≠y):Nat.beq x y=false:=E2.2 λ h'=>h (A5 h')
lemma de {h:X->X->J}{d:Y X}{q:ℕ}{a c:X}(n:(d.map X.s).Nodup)(hp:jm q h d=false)(z:a∈d)(v:a.s=q)(hc:c∈d)(k:c.s≠q):h a c=false:=by
 have j:∀ ys,(ys.map X.s).Nodup->a∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ ih=>@Bool.rec (λ_=>J) ih (l7 (λ c=>@Bool.rec (λ_=>J) (h u c) false (Nat.beq c.s q)) d) (Nat.beq u.s q)) ys=false ->
   l7 (λ c=>@Bool.rec (λ_=>J) (h a c) false (Nat.beq c.s q)) d=false:=by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp';simp only[C8,D8,B1] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s q)=false at hp';simp only[A8] at ha'
   rcases ha' with rfl|ha'
   · rw[v,D9] at hp';exact hp'
   · have t:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',v.trans e.symm⟩;rw[kl t] at hp';exact ih hnd'.2 ha' hp'
 have h2:=j5 (j d n z hp) c hc;beta_reduce at h2;rw[bR,kl k,B3] at h2;exact h2
lemma mx {h:X->X->J}{d:Y X}{q k:ℕ}{a c:X}(z:(d.map X.s).Nodup)(hp:jn q k h d=false)(ha:a∈d)(hq:a.s=q)(hc:c∈d)(v:c.s=k):h a c=false:=by
 have n:∀ ys,(ys.map X.s).Nodup->a∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ ih=>@Bool.rec (λ_=>J) ih (@List.rec _ (λ_=>J) false (λ c _ jh=>@Bool.rec (λ_=>J) jh (h u c) (Nat.beq c.s k)) d) (Nat.beq u.s q)) ys=false ->
   @List.rec _ (λ_=>J) false (λ c _ jh=>@Bool.rec (λ_=>J) jh (h a c) (Nat.beq c.s k)) d=false:=by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp';simp only[C8,D8,B1] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s q)=false at hp';simp only[A8] at ha'
   rcases ha' with rfl|ha'
   · rw[hq,D9] at hp';exact hp'
   · have j:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',hq.trans e.symm⟩;rw[kl j] at hp';exact ih hnd'.2 ha' hp'
 have t:∀ ys,(ys.map X.s).Nodup->c∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ jh=>@Bool.rec (λ_=>J) jh (h a u) (Nat.beq u.s k)) ys=false->h a c=false:=by
  intro ys;induction ys with
  | nil=>intro _ hc';simp at hc'
  | cons u ys ih =>
   intro hnd' hc' hp';simp only[C8,D8,B1] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s k)=false at hp';simp only[A8] at hc'
   rcases hc' with rfl|hc'
   · rw[v,D9] at hp';exact hp'
   · have j:u.s≠k:=λ e=>hnd'.1 ⟨c,hc',v.trans e.symm⟩;rw[kl j] at hp';exact ih hnd'.2 hc' hp'
 exact t d z hc (n d z ha hp)
lemma t9 (t:ℕ):pos t=pos' t:=by cases t<;>simp[pos,pos']
lemma dj {e:Y X}{a:X}(d:a∈e)(h:a.w.r≠0):a∈fs e:=by
 induction e with
 | nil=>simp at d
 | cons x e ih =>
  change a∈@Bool.rec (λ_=>Y X) (x :: fs e) (fs e) (Nat.beq x.w.r 0);simp only[A8] at d
  rcases d with rfl|d
  · rw[kl h];simp
  · cases Nat.beq x.w.r 0
    · exact C5 _ (ih d)
    · exact ih d
lemma kw {h:X->X->J}{j:Y X}(t:rc h j=false){a c:X}(k:a∈j)(n:c∈j)(d:a≠c) : h a c=false∨h c a=false:=by have e:=rf t;have:Std.Symm (λ a c:V_meta_97174__k15.X=>h a c=false∨h c a=false):=⟨λ a b h=>h.symm⟩;exact(e.imp (S:=λ a c=>h a c=false∨h c a=false) λ h=>A3 h).forall k n d
def RR (R:ℕ->ℕ):Prop:=∀ d a b,R a≠0->R b≠0->¬ Al R d a b
lemma kv (d:J)(a c:W):(f5 d a c).r=0:=by cases d<;>rfl
lemma ks (v:Y W):(frz v).map W.s=v.map W.s:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change w.s :: (frz v).map W.s=_;rw[ih];rfl
lemma vl (v:Y W):(frz v).length=v.length:=by have:=congrArg List.length (ks v);simpa using this
lemma gh {v:Y W}{w:W}(d:w∈frz v):∃ w0∈v,w=⟨w0.s,w0.a,w0.b,w0.c,3,w0.p,w0.q,w0.sp0,w0.spN⟩:=by
 induction v with
 | nil=>simp[frz] at d
 | cons u v ih =>
  change w∈(⟨u.s,u.a,u.b,u.c,3,u.p,u.q,u.sp0,u.spN⟩ :: frz v) at d;simp only[A8] at d
  rcases d with rfl|d
  · exact⟨u,by simp,rfl⟩
  · obtain⟨w0,h1,h2⟩:=ih d;exact⟨w0,by simp[h1],h2⟩
lemma vk (v:Y W)(j:ℕ):cnt (frz v) j=cnt v j:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change fl ⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN⟩ j+cnt (frz v) j=_;rw[ih];rfl
lemma vm {v:Y W}{S:I ℕ}(h:ai v S):ai (frz v) S:=by refine⟨?_,?_⟩<;>rw[ks];exact h.1;exact h.2
lemma vn {P:Y ℕ}{v:Y W}(h:∀ w∈v,WOk P w):∀ w∈frz v,WOk P w:=by intro w hw;obtain⟨w0,d,rfl⟩:=gh hw;have h0:=h w0 d;exact⟨h0.pa,h0.pb,h0.ec,h0.ca,h0.cb⟩
lemma qn {l:ℕ}{v:Y W}(h:∀ w∈v,bk l w.s):∀ w∈frz v,bk l w.s:=by intro w hw;obtain⟨w0,d,rfl⟩:=gh hw;exact h w0 d
lemma qp {l:ℕ}{v:Y W}(h:∀ w∈v,SpOk l w):∀ w∈frz v,SpOk l w:=by intro w hw;obtain⟨w0,d,rfl⟩:=gh hw;have h0:=h w0 d;exact⟨h0.ep,h0.eq,h0.es0,h0.esN⟩
lemma mq {v:Y W}{d:ℕ}(h:∀ w∈v,w.r=0->w.s≤ d):m3 v≤ d:=by
 induction v with
 | nil=>simp[m3]
 | cons w v ih =>
  change(@Bool.rec (λ_=>ℕ) (m3 v) (@Bool.rec (λ_=>ℕ) w.s (m3 v) (Nat.ble w.s (m3 v))) (Nat.beq w.r 0):ℕ)≤ d;have e:=ih λ u hu=>h u (by simp[hu])
  cases hr:Nat.beq w.r 0 with
  | false=>exact e
  | true =>
   have hw:=h w (by simp) (A5 hr)
   cases Nat.ble w.s (m3 v)<;>simpa using (by omega:_)
lemma en {v:Y W}{w:W}(d:w∈v)(h:w.r=0):w.s≤ m3 v:=by
 induction v with
 | nil=>simp at d
 | cons u v ih =>
  change w.s≤ @Bool.rec (λ_=>ℕ) (m3 v) (@Bool.rec (λ_=>ℕ) u.s (m3 v) (Nat.ble u.s (m3 v))) (Nat.beq u.r 0);simp only[A8] at d
  rcases d with rfl|d
  · rw[h,D9]
    cases hb:Nat.ble w.s (m3 v)
    · exact le_rfl
    · exact G9 hb
  · have e:=ih d
    cases Nat.beq u.r 0
    · exact e
    · cases hb:Nat.ble u.s (m3 v)
      · have:m3 v< u.s:=by by_contra hc;rw[B9 (by omega)] at hb;simp at hb
        change w.s≤ u.s;omega
      · exact e
lemma dm {v:Y W}(h:∀ w∈v,w.r≠0):m3 v=0 :=
 Nat.eq_zero_of_le_zero (mq λ w hw hr=>absurd hr (h w hw))
lemma aa1 (h:ℕ)(f:ℕ->Y W->J)(d:J)(l m g e n z:ℕ)(v:Y W)(j:∀ w∈v,SpOk l w)(go:(X->X->J)->Y X->J) : jk h f d l m g e n z v go=go (m7 (f6 n e (wz h f m g e (Nat.pred n) z v))) (v.map (t8 d l (d4 d l v))):=by
 rw[<-jg j];unfold jk f6
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma ad9 {d:ℕ}{f:ℕ->Y W->J}{m g e n z:ℕ}{v:Y W}{a c:W}{j k:J}{s p q x y:ℕ}(t:d< s) : wz d f m g e n z v a c j k s p q x y=mid f m g e n z v a c j k s p q x y:=by
 have hb:Nat.ble s d=false:=E2.2 λ h=>by have:=G9 h;omega
 unfold wz;rw[hb]
lemma th {d n e:ℕ}{f:ℕ->Y W->J}{m g u z:ℕ}{v:Y W}{a c:W}{k t:J}{s p q x y:ℕ}(j:d< s)(h:f6 n e (wz d f m g e u z v) a c k t s p q x y=false) : f6 n e (mid f m g e u z v) a c k t s p q x y=false:=by
 unfold f6 at h⊢
 cases b1:Nat.ble n e<;>cases b2:Nat.ble (Nat.succ n) e<;>simp only[b1,b2,B3,B4,f0,f1,f2,bR,ad9 j] at h⊢<;>exact h
lemma ai6 {R0 R1:ℕ->ℕ}{m T:ℕ}(h3:∀ d a b,(R1 a=0∨R1 b=0)->Al R1 d a b){k t:ℕ}{S:I ℕ}(hl:Live R0 m T k t S)(hm:a0 m T k t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) : Live R1 m T k t S∨∃ k0 d a b S1,k=k0+1∧R1 a≠0∧R1 b≠0∧Bi R0 d a b S S1∧Live R0 m T k0 t S1:=by
 induction hl with
 | stop=>exact A3 .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ
  have n:a^^^m∉C m (Q∪((insert a U:I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[E7,B8,F4] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A3 (A4 (by simp[hx]))
  have h0:a^^^m∉U:=λ h=>n (A3 (A4 (by simp[h])));have j:R1 (a^^^m)=0:=by by_contra h;exact n (A3 (A3 h))
  have h1:a0 m T k t (C m (Q∪((insert (a^^^m) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (A3 (A4 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A4 (A3 (A3 hx))
   · simp only[E7,B8,F4] at hx
     rcases hx with rfl|hx
     · exact A3 rfl
     · exact A4 (A3 (A4 (by simp[hx])))
   · exact A4 (A4 hx)
  rcases ih h1 with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,v⟩,hl1⟩
  · exact A3 (.un h)
  · have nx:x≠a^^^m:=λ e=>hx (e ▸ j);have ny:y≠a^^^m:=λ e=>hy (e ▸ j)
    have h2:a^^^m∈V:=by
     have:a^^^m∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
     ext z;by_cases hz:z=a^^^m
     · subst hz;simp[h0,D2 nx,D2 ny]
     · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A6,hz,G0,G6,ne_eq,H0,true_and] at this⊢
       exact this
    refine A4 ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,v⟩,?_⟩
    · rw[eU];ext z;simp only[A6];grind
    · ext z;simp only[A6];grind
    · refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[E4,C4 h2]
      rw[this];exact hl1
 | @bi k t d0 a b U hab hal0 hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ;have h4:Bi R0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,hal0⟩
  by_cases hW:R1 a≠0∧R1 b≠0
  · exact A4 ⟨k,d0,a,b,_,rfl,hW.1,hW.2,h4,hl⟩
  have v:Al R1 d0 a b:=h3 _ _ _ (by by_contra hc;push Not at hc;exact hW hc)
  have n:op d0 a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[E7,B8,F4] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A3 (A4 (by simp[hx]))
  have h0:op d0 a b∉U:=λ h=>n (A3 (A4 (by simp[h])));have j:R1 (op d0 a b)=0:=by by_contra h;exact n (A3 (A3 h))
  have h1:a0 m T k t (C m (Q∪((insert (op d0 a b) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (A3 (A4 (by simp))) (A3 (A4 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A4 (A3 (A3 hx))
   · simp only[E7,B8,F4] at hx
     rcases hx with rfl|hx
     · exact A3 rfl
     · exact A4 (A3 (A4 (by simp[hx])))
   · exact A4 (A4 hx)
  rcases ih h1 with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
  · exact A3 (.bi hab v h)
  · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ j);have ny:y≠o:=λ e=>hy (e ▸ j)
    have h2:o∈V:=by
     have:o∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase o)):=by
     ext z;by_cases hz:z=o
     · subst hz;simp[h0,D2 nx,D2 ny]
     · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A6,hz,G0,G6,ne_eq,H0,true_and] at this⊢
       exact this
    refine A4 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
     ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
    · rw[eU];ext z;simp only[A6];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
    · ext z;simp only[A6];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
    · refine .bi hab hal0 ?_
      have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E4,<-ho,C4 h2]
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
 | bi hab _ _ ih=>exact .bi hab (fd _ _ _) ih
lemma LiveGt.mono {R:ℕ->ℕ}{e j m T k t:ℕ}{S:I ℕ}(h:LiveGt R j m T k t S)(n:e≤ j):LiveGt R e m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi _ _ d _ _ _ hab hg _ ih=>exact .bi (d:=d) hab (hg.imp id λ hh=>by omega) ih
lemma Live.toGt {R:ℕ->ℕ}(j:RR R){e m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):LiveGt R e m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi k t d a b U hab hal _ ih =>refine .bi hab (A3 ?_) ih;by_contra hc;push Not at hc;exact j d a b hc.1 hc.2 hal
lemma Live.toGt0 {R:ℕ->ℕ}{m T k t:ℕ}{S:I ℕ}(h:Live Z0 m T k t S)(j:a0 m T k t (C m S)):LiveGt R 0 m T k t S:=by
 induction h with
 | stop=>exact .stop
 | @un k t a U h ih =>have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;exact .un (ih (hu.min h j).2)
 | @bi k t d a b U hab hal h ih =>have hb:Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have h0:op d a b≠0:=λ e=>hb.fresh h j (by rw[e];simp[C]);exact .bi hab (A4 (by omega)) (ih (hb.min h j).2)
lemma gg {R:ℕ->ℕ}(hR:RR R)(h8:∀ d a b,(R a=0∨R b=0)->Al R d a b){h5 m T:ℕ}{k t:ℕ}{S:I ℕ}(hl:LiveGt R h5 m T k t S)(hm:a0 m T k t (C m ({x|R x≠0}∪(S:Set ℕ)))) : Live R m T k t S∨∃ k0 d a b S1,k=k0+1∧R a≠0∧R b≠0∧h5< op d a b ∧ Bi Z0 d a b S S1∧LiveGt R (op d a b) m T k0 t S1:=by
 induction hl with
 | stop=>exact A3 .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ
  have n:a^^^m∉C m (Q∪((insert a U:I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.toZ0.steps.widen λ x hx=>?_;simp only[E7,B8,F4] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A3 (A4 (by simp[hx]))
  have h1:a^^^m∉U:=λ h=>n (A3 (A4 (by simp[h])));have j:R (a^^^m)=0:=by by_contra h;exact n (A3 (A3 h))
  have v:a0 m T k t (C m (Q∪((insert (a^^^m) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (A3 (A4 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A4 (A3 (A3 hx))
   · simp only[E7,B8,F4] at hx
     rcases hx with rfl|hx
     · exact A3 rfl
     · exact A4 (A3 (A4 (by simp[hx])))
   · exact A4 (A4 hx)
  rcases ih v with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt,⟨hxy,V,e1,rfl,h3⟩,hl1⟩
  · exact A3 (.un h)
  · have nx:x≠a^^^m:=λ e=>hx (e ▸ j);have ny:y≠a^^^m:=λ e=>hy (e ▸ j)
    have h0:a^^^m∈V:=by
     have:a^^^m∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
     ext z;by_cases hz:z=a^^^m
     · subst hz;simp[h1,D2 nx,D2 ny]
     · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A6,hz,G0,G6,ne_eq,H0,true_and] at this⊢
       exact this
    refine A4 ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,hgt,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,h3⟩,?_⟩
    · rw[eU];ext z;simp only[A6];grind
    · ext z;simp only[A6];grind
    · refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[E4,C4 h0]
      rw[this];exact hl1
 | @bi k t d0 a b U hab hgt0 hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ;have h7:Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,fd _ _ _⟩
  have n:op d0 a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.toZ0.steps.widen λ x hx=>?_;simp only[E7,B8,F4] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A3 (A4 (by simp[hx]))
  have h1:op d0 a b∉U:=λ h=>n (A3 (A4 (by simp[h])));have j:R (op d0 a b)=0:=by by_contra h;exact n (A3 (A3 h))
  have v:a0 m T k t (C m (Q∪((insert (op d0 a b) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (A3 (A4 (by simp))) (A3 (A4 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A4 (A3 (A3 hx))
   · simp only[E7,B8,F4] at hx
     rcases hx with rfl|hx
     · exact A3 rfl
     · exact A4 (A3 (A4 (by simp[hx])))
   · exact A4 (A4 hx)
  by_cases hW:R a≠0∧R b≠0
  · have h2:h5< op d0 a b:=hgt0.resolve_left (by push Not;exact hW)
    rcases ih v with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    · exact A4 ⟨k,d0,a,b,_,rfl,hW.1,hW.2,h2,h7,h.toGt hR⟩
    · have h4:op d x y≠op d0 a b:=by
       intro e;have h9:Bi Z0 d x y (insert (op d0 a b) U) (insert (op d x y) V):=⟨hxy,V,e1,rfl,hal'⟩;exact h9.fresh hl1.toZ0 (v.mono (g8 E3)) (b6 _ _ (by rw[e];simp))
      rcases lt_or_gt_of_ne h4 with hlt|hgt
      · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ j);have ny:y≠o:=λ e=>hy (e ▸ j)
        have h0:o∈V:=by
         have:o∈insert x (insert y V):=by rw[<-e1];simp
         simp at this;rcases this with h|h|h
         · exact absurd h.symm nx
         · exact absurd h.symm ny
         · exact h
        have eU:U=insert x (insert y (V.erase o)):=by
         ext z;by_cases hz:z=o
         · subst hz;simp[h1,D2 nx,D2 ny]
         · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
           simp only[A6,hz,G0,G6,ne_eq,H0,true_and] at this⊢
           exact this
        refine A4 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
         ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
        · rw[eU];ext z;simp only[A6];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
        · ext z;simp only[A6];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
        · refine .bi (d:=d0) hab (A4 hlt) ?_
          have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E4,<-ho,C4 h0]
          rw[this];exact hl1
      · refine A4 ⟨k0+1,d0,a,b,insert (op d0 a b) U,rfl,hW.1,hW.2,h2,h7,?_⟩;rw[e1];exact .bi (d:=d) hxy (A4 hgt) (hl1.mono (le_of_lt hgt))
  · have h6:R a=0∨R b=0:=by by_contra hc;push Not at hc;exact hW hc
    have h3:Al R d0 a b:=h8 _ _ _ h6
    rcases ih v with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    · exact A3 (.bi hab h3 h)
    · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ j);have ny:y≠o:=λ e=>hy (e ▸ j)
      have h0:o∈V:=by
       have:o∈insert x (insert y V):=by rw[<-e1];simp
       simp at this;rcases this with h|h|h
       · exact absurd h.symm nx
       · exact absurd h.symm ny
       · exact h
      have eU:U=insert x (insert y (V.erase o)):=by
       ext z;by_cases hz:z=o
       · subst hz;simp[h1,D2 nx,D2 ny]
       · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
         simp only[A6,hz,G0,G6,ne_eq,H0,true_and] at this⊢
         exact this
      refine A4 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
       ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
      · rw[eU];ext z;simp only[A6];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
      · ext z;simp only[A6];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
      · refine .bi (d:=d0) hab (A3 h6) ?_
        have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E4,<-ho,C4 h0]
        rw[this];exact hl1
lemma kr {R0 R1:ℕ->ℕ}{m T:ℕ}(h1:∀ d a b,(R1 a=0∨R1 b=0)->Al R1 d a b){k t:ℕ}{j:J}{a b:ℕ}{S S1:I ℕ}(h6:R1 a=0∨R1 b=0)(hb:Bi R0 j a b S S1)(hl:Live R0 m T k t S1)(hm:a0 m T (k+1) t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) : Live R1 m T k t S1∨∃ k0 d x y S',k+1=k0+1∧R1 x≠0∧R1 y≠0∧Bi R0 d x y S S'∧Live R0 m T k0 t S':=by
 obtain⟨h2,U,rfl,rfl,n⟩:=hb;set Q:Set ℕ:={x|R1 x≠0} with hQ
 have h0:op j a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
  intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[E7,B8,F4] at hx
  rcases hx with rfl|hx
  · exact hg
  · exact A3 (A4 (by simp[hx]))
 have h3:op j a b∉U:=λ h=>h0 (A3 (A4 (by simp[h])));have v:R1 (op j a b)=0:=by by_contra h;exact h0 (A3 (A3 h))
 have h4:a0 m T k t (C m (Q∪((insert (op j a b) U:I ℕ):Set ℕ))):=by
  intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=j) (a:=a) (b:=b) (A3 (A4 (by simp))) (A3 (A4 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
  · exact A4 (A3 (A3 hx))
  · simp only[E7,B8,F4] at hx
    rcases hx with rfl|hx
    · exact A3 rfl
    · exact A4 (A3 (A4 (by simp[hx])))
  · exact A4 (A4 hx)
 rcases ai6 h1 hl h4 with h|⟨k0,d,x,y,S2,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
 · exact A3 h
 · set o:=op j a b with ho;have nx:x≠o:=λ e=>hx (e ▸ v);have ny:y≠o:=λ e=>hy (e ▸ v)
   have h5:o∈V:=by
    have:o∈insert x (insert y V):=by rw[<-e1];simp
    simp at this;rcases this with h|h|h
    · exact absurd h.symm nx
    · exact absurd h.symm ny
    · exact h
   have eU:U=insert x (insert y (V.erase o)):=by
    ext z;by_cases hz:z=o
    · subst hz;simp[h3,D2 nx,D2 ny]
    · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
      simp only[A6,hz,G0,G6,ne_eq,H0,true_and] at this⊢
      exact this
   refine A4 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
    ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
   · rw[eU];ext z;simp only[A6];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
   · ext z;simp only[A6];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
   · refine .bi h2 n ?_
     have:insert (op j a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E4,<-ho,C4 h5]
     rw[this];exact hl1
lemma bw {R0:ℕ->ℕ}{m T a k t:ℕ}{d:J}{x y:ℕ}{S S1 S2:I ℕ}(hu:Un m a S S1)(j:a^^^m∉S)(nx:x≠a^^^m)(ny:y≠a^^^m)(hb:Bi R0 d x y S1 S2)(hl:Live R0 m T k t S2) : ∃ S',Bi R0 d x y S S'∧Live R0 m T (k+1) (t+1) S':=by
 obtain⟨U,eS,e⟩:=hu;obtain⟨v,V,e1,e2,hal'⟩:=hb;have n:a^^^m∉U:=λ h=>j (by rw[eS];simp[h])
 have u:a^^^m∈V:=by
  have:a^^^m∈insert x (insert y V):=by rw[<-e1,e];simp
  simp at this;rcases this with h|h|h
  · exact absurd h.symm nx
  · exact absurd h.symm ny
  · exact h
 have eU:U=insert x (insert y (V.erase (a^^^m))):=by
  ext z;by_cases hz:z=a^^^m
  · subst hz;simp[n,D2 nx,D2 ny]
  · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[<-e,e1]
    simp only[A6,hz,G0,G6,ne_eq,H0,true_and] at this⊢
    exact this
 refine⟨insert a (insert (op d x y) (V.erase (a^^^m))),
  ⟨v,insert a (V.erase (a^^^m)),?_,?_,hal'⟩,?_⟩
 · rw[eS,eU];ext z;simp only[A6];grind
 · ext z;simp only[A6];grind
 · refine .un ?_
   have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[E4,C4 u]
   rw[this,<-e2];exact hl
lemma StOk.frz {k z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k z v S):StOk P T l k z (frz v) S:=by obtain⟨b,h1,h2,h3⟩:=d.bud;refine⟨vm d.rep,vn d.wok,qn d.good,qp d.spok,b,h1,h2,?_⟩;rw[h3];exact i8 λ j _=>by rw[vk]
lemma NK.sizeB {m T k e t:ℕ}{S S1:I ℕ}{d:J}{a b n y:ℕ}(hn:S.card=n)(j:Min R m T (e+1) t S)(v:e+1≤ k)(hb:Bi R d a b S S1)(h:Live R m T e t S1)(u:y=0∨(y=1∧n+t=k∧NK R m T (e+1) t S)):S1.card≤ k - t - y:=by
 have hs:=(hb.min h j.2).size.1
 rcases u with rfl|⟨rfl,h1,h2⟩
 · omega
 · have:=h2.1 d a b S1 e rfl hb h;omega
lemma NK.sizeU {m T k d t:ℕ}{S S1:I ℕ}{a n y:ℕ}(hn:S.card=n)(h:Min R m T (d+1) (t+1) S)(u:d+1≤ k)(hb:Un m a S S1)(e:Live R m T d t S1)(j:y=0∨(y=1∧n+(t+1)=k∧NK R m T (d+1) (t+1) S)):S1.card≤ k - t - y:=by
 have hs:=(hb.min e h.2).size.1
 rcases j with rfl|⟨rfl,h1,h2⟩
 · omega
 · have:=h2.2 a S1 d t rfl rfl hb e;omega
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
end sound
lemma NK.toR {m T k t:ℕ}{S:I ℕ}(h:NK Z0 m T k t S):NK R m T k t S :=
 ⟨λ d a b S1 k0 e hb hl=>h.1 d a b S1 k0 e (hb.rel λ d a b _=>fd d a b) (hl.rel λ d a b _=>fd d a b),
  λ a S1 k0 t0 e e' hu hl=>h.2 a S1 k0 t0 e e' hu (hl.rel λ d a b _=>fd d a b)⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma or_false' {a b:J}(h:(@Bool.rec (λ_=>J) b true a:J)=false):a=false∧b=false:=by
 clear X
 cases a<;>simp_all
end sound
def rawP : List ℕ:=[0x7f1085b86000c1b8c105ffba0c003841000bbaeedff838006dffb7feffdd2e152e4b6096e5c5824b6e5c10bb8c125a46e22d5d493d854ef145c2adc0000000000000000000000000000000164420261a30b02630405726835846105608661995960eb109596565acb7ff800000d801fff16000dfff040ee30006000003074000607ffc1070237aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x7f40b43b0000dd820174003aedffbb017fe83a0ec00380006dffb7feffd4ce5cce192586d9d09619439c558ba4b0cb3ce0e51c56bc8d30f15c46a5c00000000000000000000000000000000d90050ac1251360800d30ca1933aac00cf20a82b348e06c1236a8da9b500007ff860061fff4018600000060e80c30fff838471fff0300004701887cccccccccccccccccccccccccccccccc,0x7f5605836ffe01badc05ff82e0003b5c000b82e0dffbbbff0c003000ffdb329f32c249b5664526c27e65c1b8893613d72e094569c52dcf941dd02c400000000000000000000000000000000b508140c95e804a93012ba0b8294cc30a4aa0a822e66659c32d0cb416e00007ffb0006c000001b01fff706e000d80fffb80500000037ffd07740b0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x7f56b0036ffedc02dd700002edff835d7fe002ee0003bbff600037fe001ed4dad4906d259a91b4907ba9d5012da483bd4eec0876e9a9b3241dd68080000000000000000000000000000000138528005a9f2500355442c0aa4da055537000bb04c8aa9e584e0d3b2707ffb000001b0000006c001fff7500036000fffbbb001fff6800000775a00ff00ff00ff00ff00ff00ff00ff00ff00,0x7f56b5b800000002dd75ffb80000035d7febb8000003bbff6dff8000001d58dd58db00062b01b6db4cb080120db6da598440105af1ad5bc54890010000000000000000000000000000000018d5ad6c03018000a65d6c6c0060c096599aec00060cccc79b63c18c3187ffb7ffb6c00000006db6c0000000036db6000000001fff6b7ffd5000000ffff0000ffff0000ffff0000ffff0000,0x7f56b5bb6ffeddb8000000000000035d7febbaeedff8000000000000001e60de60db6db7cc14000070c100200db6db9e0eed5d6300019c00010008000000000000000000000000000000001d15ad6ed3e6376c00007080007100d75de2ceb3b77000e8007401d03a07ffb7ffb6db6dfff5000000000000036db6fffbbb5740000000000000000ffffffff00000000ffffffff00000000,0x7f56b5bb6ffeddbadd75ffbaedffb800000000000000000000000000001f80df80db6db7f015b6db7f01d5bba00003e00880007c0001e000100400000000000000000000000000000000001e15ad6e9bf8366eb7597f0eb37e0e001e000000078000f0007801e03c07ffb7ffb6db6dfff56db6dfff756ee800000000000000000000000000000ffffffffffffffff0000000000000000]
def xw (e:ℕ × ℕ):ℕ:=rawP.getD e.1 0|||rawP.getD e.2 0
def u5 (E:List (ℕ × ℕ)):List ℕ:=rawP++E.map xw
def six : List (ℕ × ℕ):=[]
def ae4 : List ℕ:=u5 six
def FPM : ℕ:=2 ^ 128 - 1
def aj7 : ℕ:=2 ^ NN - 1
def TG : ℕ:=0x1fd5ad6edbffb76eb75d7feebb7feed75ffaeebbb7feeeffdb7fedffbff7ffb7ffb6db6dfff56db6dfff756eeb6db6fffbbb575fff6b7ffd5775ab70357035f0357337f0357575f0777777f
def kz (Z:Nat):Nat:=Nat.lor (0x1fc4216e1a30b06e30417fee83584e10560aeebbb7fe0eb11b7fedffbff7ff854b92d825fff16092dfff042ee3049691b88b57524f617ffc5170ab7aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa*(Z % 2)) (Nat.lor (0x1fd02d0ec1253760805d30cebb7feec05ffa0e83b348e06c1b7fedffbff53397ff864961fff4258650e71562e92c32fff839471fff234c3c5711a97cccccccccccccccccccccccccccccccc*(Z / 2 % 2)) (Nat.lor (0x1fd58160dbff806eb7017fe0b8294ed70a4ae0b837feeeffc32d0cb43ff6cca7ffb0926d599149b09fff706e224d84fffb82515a714b7ffd07740b1f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0*(Z / 4 % 2)) (Nat.lor (0x1fd5ac00dbffb700b75c42c0bb7fe0d75ff800bb84c8eeffd84e0dffa707ffb6b5241b4966a46d241fff75404b6920fffbbb021fff6a6cc90775a02ff00ff00ff00ff00ff00ff00ff00ff00*(Z / 8 % 2)) (Nat.lor (0x1fd5ad6e03018000b75d7fee0060c0d75ffaee00060ceeffdb7fe18c3187ffb7ffb6c0018ac06db6d32c2004836db6966110041fff6b7ffd5224004ffff0000ffff0000ffff0000ffff0000*(Z / 16 % 2)) (Nat.lor (0x1fd5ad6edbffb76e00007080007100d75ffaeebbb7fe00e8007401d03a07ffb7ffb6db6dfff500001c304008036db6fffbbb5758c00067000040020ffffffff00000000ffffffff00000000*(Z / 32 % 2)) (Nat.lor (0x1fd5ad6edbffb76eb75d7feebb7fee001e000000078000f0007801e03c07ffb7ffb6db6dfff56db6dfff756ee80000f80220001f000078000401000ffffffffffffffff0000000000000000*(Z / 64 % 2)) (Nat.lor (0x29bbdfd9e7ffcfd9cfbfa8d97cfff9efbfff99e66a69f1fff6a69a9a5348b47fffff27fe468e9fff2468fbf11cfff9fffffcf8bfff9fac43ef8fdc855555555555555555555555555555555*(Z / 128 % 2)) (Nat.lor (0x326ffaf53fffec9f7ff2fff5e6cc553ff30df57d4fff1fffedc9572564affff8cc79ff9e498bfe79ffffff9f17f3cf30c7c7b8ea50fcffffb8fe77833333333333333333333333333333333*(Z / 256 % 2)) (Nat.lor (0x34af7ebf36a17fb56cfed45f47fff33cfffd5f57dd1999a63cfff3ffe91ffff8334fff93fffffe4fe0668f91fff27f0a347faffffffc8c1af88bf4f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f*(Z / 512 % 2)) (Nat.lor (0x2c7ad7ffa560daffcaabffff55b25faaac8fff44ffff5561a7fff2c4fff84acfffffe4ffffff93ffe1158afffc9fff10ac44ffe24597fffff88a5ff00ff00ff00ff00ff00ff00ff00ff00ff*(Z / 1024 % 2)) (Nat.lor (0x272a5293ffffffff59a29393ffffff69a66513ffffff3338649c3ffffff8a9c8a9c93fffffff92493ffffffffc9249ffffffffe94394a90eaffffff0000ffff0000ffff0000ffff0000ffff*(Z / 2048 % 2)) (Nat.lor (0x22ea52912c19c893ffffffffffffff28a21d314c488ffffffffffffffff867c867c924920cfafffffffffffffc9249187c44a8bffffffffffffffff00000000ffffffff00000000ffffffff*(Z / 4096 % 2)) (0x21ea52916407c99148a680f14c81f1fffffffffffffffffffffffffffff81fc81fc9249203fa9249203f8a9117fffffffffffffffffffffffffffff0000000000000000ffffffffffffffff*(Z / 8192 % 2))))))))))))))
def lz (Z:ℕ):ℕ:=Nat.land AA (Nat.xor (kz Z) aj7)
def fz (Z:ℕ):ℕ:=Nat.land FPM (Nat.xor (kz Z) aj7)
def mz (Z:ℕ):ℕ:=Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z:ℕ):ℕ:=Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aj6 : AA&&&TG=AA:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aj9 : TG< 2 ^ NN:=by decide +kernel
lemma v7 (Z i:ℕ)(h:(lz Z).testBit i=true):Lg NN (mz Z) (tz Z) i∧AA.testBit i=true:=by
 have hA:AA.testBit i=true:=by simp only[lz,nl,A2,B2] at h;exact h.1
 have hT:TG.testBit i=true:=by have:=congrArg (λ x=>x.testBit i) aj6;simp[hA] at this;exact this
 have m1:(mz Z).testBit i=true:=by simp[mz,no,h]
 have m2:(mz Z).testBit (NN+i)=true:=by simp only[mz,no,C9,Nat.shiftLeft_eq,F8];right;change(lz Z <<< NN).testBit (NN+i)=true;rw[Nat.testBit_shiftLeft];simp[h]
 refine⟨⟨m1,m2,?_,?_⟩,hA⟩
 · simp only[tz,nl,A2,hT,m1];rfl
 · simp only[tz,nl,A2];rw[Nat.testBit_lt_two_pow (lt_of_lt_of_le aj9 (Nat.pow_le_pow_right (by omega) (by omega)))];rfl
def gl (w o:ℕ)(s:ℕ × ℕ):Bool := Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) 0||Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aa7 : ae4.all (λ w=>rp.all (gl w 0)&&rq.all (gl w NN))=true:=by decide +kernel
lemma ju {w o:ℕ}{s:ℕ × ℕ}(h:gl w o s=true){i j:ℕ}(e:s.1< i)(k:i< s.2)(n:s.1< j)(t:j< s.2) : w.testBit (o+i)=w.testBit (o+j):=by
 have d:∀ i,s.1< i->i< s.2->w.testBit (o+i)=((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1):=by intro i e k;rw[J7,E0,show o+s.1+1+(i - s.1 - 1)=o+i by omega];simp[show i - s.1 - 1< s.2 - s.1 - 1 by omega]
 rw[d i e k,d j n t];simp only[gl,F8,J5] at h
 rcases h with h|h<;>rw[h]
 · simp
 · rw[Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one];simp[show i - s.1 - 1< s.2 - s.1 - 1 by omega,show j - s.1 - 1< s.2 - s.1 - 1 by omega]
lemma dy {w:ℕ}(d:w∈ae4)(Z:ℕ):bk (lz Z) (w&&&mz Z):=by
 have h:=D5.1 aa7 w d;simp only[B2,D5] at h;refine⟨λ i j hij h1 h2=>?_,λ i j hij h1 h2=>?_⟩<;>obtain⟨s,hs,a1,a2,a3,a4⟩:=hij
 · have:=ju (h.1 s hs) a1 a2 a3 a4;simp only[Nat.zero_add] at this;rw[A2,A2,this,(v7 Z i h1).1.1,(v7 Z j h2).1.1]
 · have:=ju (h.2 s hs) a1 a2 a3 a4;rw[A2,A2,this,(v7 Z i h1).1.2.1,(v7 Z j h2).1.2.1]
noncomputable section
def pL (L:List ℕ):ℕ:=@List.rec _ (λ_=>ℕ) 0 (λ d _ ih=>Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma vv (d:ℕ)(L:Y ℕ):pL (d :: L)=2 ^ 5*pL L+d:=by change(pL L <<< 5)+d=_;rw[Nat.shiftLeft_eq];ring
lemma vx (L:Y ℕ):pL L=pk L.length (λ j=>L.getD j 0):=by
 induction L with
 | nil=>simp[pL,pk]
 | cons d L ih =>rw[vv,ih,pk,pk,G5,Finset.sum_range_succ',Finset.mul_sum];simp only[Nat.mul_zero,pow_zero,mul_one,List.getD_cons_zero,List.getD_cons_succ];congr 1;refine Finset.sum_congr rfl λ j _=>?_;rw[show 5*(j+1)=5*j+5 by ring,pow_add];ring
lemma aa5 {L:Y ℕ}(h:∀ d∈L,d≤ 1):∀ i,(pL L).testBit i=true ↔ (i % 5=0∧i / 5< L.length∧L.getD (i / 5) 0=1):=by
 induction L with
 | nil=>intro i;simp[pL]
 | cons d L ih =>
  intro i;have hd:=h d (by simp);have ih:=ih λ x hx=>h x (by simp[hx]);rw[vv,H7 _ (by omega)]
  split_ifs with hi
  · have:i / 5=0:=by omega
    rw[this]
    rcases K6 i with rfl|hp
    · interval_cases d<;>simp
    · constructor
      · intro hb;have:d.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)));rw[this] at hb;simp at hb
      · intro hb;omega
  · rw[ih,show i / 5=(i - 5) / 5+1 by omega];simp only[G5,List.getD_cons_succ];constructor
    · rintro ⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
    · rintro ⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
lemma vw {L:Y ℕ}(h:∀ d∈L,d≤ 1):jb L.length (pL L):=λ i hi=>by
 have:=(aa5 h i).1 hi;exact⟨this.1,this.2.1⟩
def eg (b:Bool):ℕ:=bif b then 1 else 0
def yb (l:ℕ)(P:List ℕ)(s:ℕ):W:=te l s (pL (P.map λ n=>eg (Nat.beq (Nat.land s n) 0))) (pL (P.map λ n=>eg (Nat.beq (Nat.land s n) n))) (Nat.lor (pL (P.map λ n=>eg (Nat.beq (Nat.land s n) 0))) (pL (P.map λ n=>eg (Nat.beq (Nat.land s n) n)))) 3
lemma jf (l:ℕ)(P:Y ℕ)(s:ℕ):SpOk l (yb l P s):=xb l _ _ _ _ _
lemma tg (l:ℕ)(P:Y ℕ)(s:ℕ):WOk P (yb l P s):=by
 have e:∀ f:ℕ->J,∀ d∈P.map (λ n=>eg (f n)),d≤ 1:=by intro f d hd;simp only[B1] at hd;obtain⟨n,_,rfl⟩:=hd;cases f n<;>simp[eg]
 have bt:∀ f:ℕ->J,∀ j< P.length,(pL (P.map λ n=>eg (f n))).testBit (5*j)=true->f (P.getD j 0)=true:=by
  intro f j hj h;have h:=((aa5 (e f) _).1 h).2.2;rw[show 5*j / 5=j by omega,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj] at h;rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];simp at h⊢
  cases hf:f P[j]<;>simp[eg,hf] at h⊢
 refine⟨?_,?_,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
 · have:=vw (e λ n=>Nat.beq (Nat.land s n) 0);rwa[G4] at this
 · have:=vw (e λ n=>Nat.beq (Nat.land s n) n);rwa[G4] at this
 · exact A5 (bt (λ n=>Nat.beq (Nat.land s n) 0) j hj h)
 · exact A5 (bt (λ n=>Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def fb (o:W)(v:List W):List W:=@List.rec _ (λ_=>List W) [o] (λ w t ih=>@Bool.rec (λ_=>List W) (w :: ih) (@Bool.rec (λ_=>List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def ee (l:ℕ)(P:List ℕ)(m:ℕ)(L:List ℕ):List W:=@List.rec _ (λ_=>List W) [] (λ w _ ih=>@Bool.rec (λ_=>List W) (@Bool.rec (λ_=>List W) (fb (yb l P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def ya (v:List W):(List W->Bool)->Bool:=@List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w _ ih h=>st w.s λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>st w.p λ p=>st w.q λ q=>st w.sp0 λ s0=>st w.spN λ sN=>ih λ r=>h (⟨s,a,b,c,w.r,p,q,s0,sN⟩ :: r)) v
def w6 (d:Bool)(l:ℕ)(v:List W):ℕ->(List W->Bool)->Bool:=@List.rec _ (λ_=>ℕ->(List W->Bool)->Bool) (λ c h=>@Bool.rec (λ_=>Bool) false (h []) (Nat.beq c l)) (λ w t ih c h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true (st (Nat.lor c (sp d l w.s)) λ c=>ih c λ r=>h (w :: r))) v
def df (v:List W):ℕ:=@List.rec _ (λ_=>ℕ) 0 (λ w _ ih=>Nat.add w.c ih) v
def MM : ℕ:=255
def hb (H x:ℕ):Bool:=Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def dr (H:ℕ)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a r ih=>@Bool.rec (λ_=>Bool) ih true (l7 (λ x=>@Bool.rec (λ_=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def qr (p:ℕ)(v:List W):Bool:=@Bool.rec (λ_=>Bool) (@List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def dn (H:Nat)(f:Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) false (mid f m g e n z v a c oa oc s p q x y) (hb H s)
def ab (H:Nat)(f:Nat->List W->Bool)(d:Bool)(l m g e n z:Nat)(v:List W)(go:(X->X->Bool)->List X->Bool):Bool := (λ h=>(λ xs=>@Bool.rec (λ_=>Bool) (go (m7 (f0 h)) xs) (@Bool.rec (λ_=>Bool) (go (m7 (f1 h)) xs) (go (m7 (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e)) (mkX d l (dz d l v) v)) (dn H f m g e (Nat.pred n) z v)
end
lemma t6 (v:Y W):∀ h,ya v h=h v:=by
 induction v with
 | nil=>intro h;rfl
 | cons w t ih =>intro h;change st w.s (λ s=>st w.a (λ a=>st w.b (λ b=>st w.c (λ c=>st w.p (λ p=>st w.q (λ q=>st w.sp0 (λ s0=>st w.spN (λ sN=>ya t λ r=>h (⟨s,a,b,c,w.r,p,q,s0,sN⟩ :: r)))))))))=h (w :: t);simp only[p5];rw[ih]
lemma y7 {d:J}{l:ℕ}{v:Y W}:∀ {c:ℕ} {h:Y W->J},(∀ i,c.testBit i=true->l.testBit i=true)->w6 d l v c h=false -> ∀ r,r.Sublist v->(∀ i,l.testBit i=true->c.testBit i=true∨(cov d l r).testBit i=true)->h r=false:=by
 induction v with
 | nil =>
  intro c h hcl hh r hr hcov;have t:=List.sublist_nil.1 hr;subst t
  have k:Nat.beq c l=true:=by
   rw[J5];apply A7;intro i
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
  change(@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (w6 d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
   (st (Nat.lor c (sp d l w.s)) λ c=>w6 d l v c λ r=>h (w :: r)):J)=false at hh
  rw[bR,bR,p5] at hh
  cases h1:w6 d l v (Nat.lor c (sp d l w.s)) (λ r=>h (w :: r)) with
  | true=>rw[h1] at hh;simp at hh
  | false =>
   rw[h1,B3] at hh
   have j:∀ i,(cov d l v).testBit i=true->l.testBit i=true:=by intro i hi;obtain⟨w',_,hw'⟩:=(m4 _ _ _ _).1 hi;rw[c8,B2] at hw';exact hw'.1
   cases hr with
   | cons _ hr =>
    have:Nat.beq (Nat.lor c (cov d l v)) l=true:=by
     rw[J5];apply A7;intro i;rw[no,C9]
     cases e:l.testBit i with
     | false =>
      by_contra hc;rw[G2,F8] at hc
      rcases hc with h|h
      · rw[hcl i h] at e;simp at e
      · rw[j i h] at e;simp at e
     | true =>
      rcases hcov i e with h|h
      · rw[h];rfl
      · obtain⟨w',hw',h2⟩:=(m4 _ _ _ _).1 h;rw[(m4 d l i v).2 ⟨w',hr.subset hw',h2⟩];simp
    rw[this,B4] at hh;exact ih hcl hh r hr hcov
   | cons_cons _ hr =>
    rename_i r'
    refine ih (c:=Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
    · intro i hi;rw[no,C9,F8] at hi
      rcases hi with h|h
      · exact hcl i h
      · rw[c8,B2] at h;exact h.1
    · intro i hi;rw[no,C9,F8]
      rcases hcov i hi with h|h
      · exact A3 (A3 h)
      · change(Nat.lor (sp d l w.s) (cov d l r')).testBit i=true at h;rw[no,C9,F8] at h
        rcases h with h|h
        · exact A3 (A4 h)
        · exact A4 h
lemma wd (o w:W)(t:Y W):fb o (w :: t)=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: fb o t:=by
 change @Bool.rec (λ_=>Y W) (w :: fb o t) (@Bool.rec (λ_=>Y W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)=_
 cases Nat.ble w.s o.s<;>cases Nat.beq o.s w.s<;>rfl
def Srt (v:List W):Prop:=v.Pairwise (λ a b=>b.s< a.s)
lemma we {o:W}{v:Y W}(j:Srt v):Srt (fb o v)∧(∀ w∈fb o v,w=o∨w∈v) ∧ (∃ w∈fb o v,w.s=o.s)∧∀ w∈v,w∈fb o v:=by
 induction v with
 | nil=>exact⟨List.pairwise_singleton _ _,by simp[fb],⟨o,by simp[fb],rfl⟩,by simp⟩
 | cons x t ih =>
  have hp:=D4.1 j;obtain⟨i1,i2,i3,i4⟩:=ih hp.2;rw[wd]
  cases h1:Nat.ble x.s o.s with
  | true =>
   have k:=G9 h1
   cases h2:Nat.beq o.s x.s with
   | true=>exact⟨j,λ w hw=>A4 hw,⟨x,by simp,(A5 h2).symm⟩,λ w hw=>hw⟩
   | false =>
    have n:o.s≠x.s:=λ e=>by rw[e,D9] at h2;simp at h2
    refine⟨D4.2 ⟨λ w hw=>?_,j⟩,λ w hw=>by simpa using hw,⟨o,by simp,rfl⟩,λ w hw=>by simp at hw⊢;grind⟩
    simp only[A8] at hw
    rcases hw with rfl|hw
    · omega
    · have:=hp.1 w hw;omega
  | false =>
   have d:o.s< x.s:=by by_contra hc;rw[B9 (by omega)] at h1;simp at h1
   refine⟨D4.2 ⟨λ w hw=>?_,i1⟩,λ w hw=>?_,?_,λ w hw=>?_⟩
   · rcases i2 w hw with rfl|h
     · exact d
     · exact hp.1 w h
   · simp only[B3,A8] at hw⊢
     rcases hw with rfl|hw
     · simp
     · rcases i2 w hw with h|h<;>simp[h]
   · obtain⟨w,hw,e⟩:=i3;exact⟨w,by simp[hw],e⟩
   · simp only[B3,A8] at hw⊢
     rcases hw with rfl|hw
     · simp
     · exact A4 (i4 w hw)
lemma ib (l:ℕ)(P:Y ℕ)(m:ℕ)(L:Y ℕ):Srt (ee l P m L)∧(∀ w∈ee l P m L,∃ x∈L,w=yb l P (x&&&m)) ∧ ∀ x∈L,x&&&m≠0->x&&&m≠m->∃ w∈ee l P m L,w.s=x&&&m:=by
 induction L with
 | nil=>exact⟨List.Pairwise.nil,by simp[ee],by simp⟩
 | cons y L ih =>
  obtain⟨i1,i2,i3⟩:=ih
  have e:ee l P m (y :: L)=bif Nat.beq (Nat.land y m) 0 then ee l P m L else bif Nat.beq (Nat.land y m) m then ee l P m L else fb (yb l P (Nat.land y m)) (ee l P m L):=by
   change @Bool.rec (λ_=>Y W) (@Bool.rec (λ_=>Y W) (fb (yb l P (Nat.land y m)) (ee l P m L)) (ee l P m L) (Nat.beq (Nat.land y m) m)) (ee l P m L) (Nat.beq (Nat.land y m) 0)=_
   cases Nat.beq (Nat.land y m) 0<;>cases Nat.beq (Nat.land y m) m<;>rfl
  have d:∀ w∈ee l P m L,∃ x∈y :: L,w=yb l P (x&&&m):=λ w hw=>by
   obtain⟨x,hx,e⟩:=i2 w hw;exact⟨x,by simp[hx],e⟩
  rw[e]
  cases h1:Nat.beq (Nat.land y m) 0 with
  | true =>
   refine⟨i1,d,λ x hx h2 h3=>?_⟩;simp only[A8] at hx
   rcases hx with rfl|hx
   · exact absurd (A5 h1) h2
   · exact i3 x hx h2 h3
  | false =>
   cases j:Nat.beq (Nat.land y m) m with
   | true =>
    refine⟨i1,d,λ x hx h2 h3=>?_⟩;simp only[A8] at hx
    rcases hx with rfl|hx
    · exact absurd (A5 j) h3
    · exact i3 x hx h2 h3
   | false =>
    obtain⟨j1,j2,j3,j4⟩:=we (o:=yb l P (Nat.land y m)) i1;refine⟨j1,λ w hw=>?_,λ x hx h2 h3=>?_⟩
    · rcases j2 w hw with rfl|h
      · exact⟨y,by simp,rfl⟩
      · exact d w h
    · simp only[A8] at hx
      rcases hx with rfl|hx
      · exact j3
      · obtain⟨w,hw,e⟩:=i3 x hx h2 h3;exact⟨w,j4 w hw,e⟩
lemma mu {H:ℕ}{h:X->X->J}{e:Y X}(d:dr H h e=false) : e.Pairwise (λ a b=>hb H (a.s+b.s)=true->h a b=false):=by
 induction e with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (dr H h r) true
   (l7 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r):J)=false at d
  rw[bR] at d;rw[D4];constructor
  · intro b hbm hi
    have h1:l7 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r=false:=by
     revert d
     cases l7 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r<;>simp
    have h2:=j5 h1 b hbm;beta_reduce at h2;rw[bR] at h2;have h3:hb H (Nat.add a.s b.s)=true:=hi;rwa[h3,B4] at h2
  · apply ih;revert d;cases dr H h r<;>simp
def mFull (M:List (ℕ × ℕ)):Bool:=(List.range MM).all (λ r=>M.any (λ p=>hb p.1 r))&&M.any (λ p=>Nat.beq p.2 1)
lemma ai9 (H x:ℕ):hb H x=hb H (x % MM):=by unfold hb;change Nat.beq ((H >>> (x % MM))&&&1) 1=Nat.beq ((H >>> (x % MM % MM))&&&1) 1;rw[Nat.mod_mod]
lemma Live.toZ0 {R:ℕ->ℕ}{m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):Live Z0 m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi _ _ d _ _ _ hab _ _ ih=>exact .bi (d:=d) hab (fd _ _ _) ih
lemma tk (H:ℕ)(f:ℕ->Y W->J)(d:J)(l m g e n z:ℕ)(v:Y W)(h:∀ w∈v,SpOk l w)(go:(X->X->J)->Y X->J) : ab H f d l m g e n z v go=go (m7 (f6 n e (dn H f m g e (Nat.pred n) z v))) (v.map (t8 d l (d4 d l v))):=by
 rw[<-jg h];unfold ab f6
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma xa {H:ℕ}{f:ℕ->Y W->J}{m g e n z:ℕ}{v:Y W}{a c:W}{d h:J}{s p q x y:ℕ}(j:hb H s=true) : dn H f m g e n z v a c d h s p q x y=mid f m g e n z v a c d h s p q x y:=by unfold dn;rw[j]
lemma mr {H n e:ℕ}{f:ℕ->Y W->J}{m g k z:ℕ}{v:Y W}{a c:W}{d j:J}{s p q x y:ℕ}(t:hb H s=true)(h:f6 n e (dn H f m g e k z v) a c d j s p q x y=false) : f6 n e (mid f m g e k z v) a c d j s p q x y=false:=by
 unfold f6 at h⊢
 cases b1:Nat.ble n e<;>cases b2:Nat.ble (Nat.succ n) e<;>simp only[b1,b2,B3,B4,f0,f1,f2,bR,xa t] at h⊢<;>exact h
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
end sound
def WZ (E:List (ℕ × ℕ))(Z:ℕ):Set ℕ:={x|∃ w∈u5 E,x=w&&&mz Z}
def Imp (E:List (ℕ × ℕ))(Z L:ℕ):Prop:=∀ q< L,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q:List (ℕ × ℕ)):List ℕ:=Q.map (λ e=>mz e.1)
def pOk (Z:ℕ)(Q:List (ℕ × ℕ)):Bool:=!Nat.beq (tz Z) 0&&!Nat.beq (tz Z) (mz Z)&&Q.all (λ e=>Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) && !Nat.beq (tz e.1) 0&&!Nat.beq (tz e.1) (mz e.1))
def pwr (E:List (ℕ × ℕ))(Z:ℕ):ℕ:=(E.map λ e=>Nat.land (xw e) (mz Z)).headD 0
lemma ah {Z Z':ℕ}(h:mz Z'&&&mz Z=mz Z'):tz Z&&&mz Z'=tz Z':=by simp only[tz,nl,C0];rw[G3 (mz Z),h]
lemma ye {E:Y (ℕ × ℕ)}{Z Z':ℕ}(h:mz Z'&&&mz Z=mz Z'){S:I ℕ}(d:(S:Set ℕ)⊆WZ E Z):Im (mz Z') S⊆WZ E Z':=by rintro x ⟨y,hy,rfl⟩;obtain⟨w,hw,rfl⟩:=d hy;exact⟨w,hw,by simp only[C0];rw[G3 (mz Z),h]⟩
lemma ng {P:Y ℕ}{v:Y W}(d:∀ w∈v,WOk P w):df v=pk P.length (cnt v):=by
 induction v with
 | nil=>simp[df,pk,cnt]
 | cons w v ih =>change w.c+df v=_;rw[ih λ x hx=>d x (by simp[hx]),iw (d w (by simp)),tw];exact i8 λ j _=>by rw[l8]
lemma aj4 (Q:Y (ℕ × ℕ))(K:ℕ):pL (Q.map λ e=>16+(K - e.2))=pk (PZ Q).length (λ j=>16+(K - (Q.getD j (0,K)).2)):=by rw[vx,PZ,G4,G4];refine i8 λ j hj=>?_;simp only[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
open Classical in
noncomputable def RZ (E:List (ℕ × ℕ))(Z:ℕ):ℕ->ℕ:=λ s=>if s∈WZ E Z then 3 else 0
lemma gy (E:Y (ℕ × ℕ))(Z:ℕ):{x|RZ E Z x≠0}=WZ E Z:=by ext x;simp only[RZ,Set.mem_setOf_eq];split_ifs with h<;>simp[h]
lemma yf (E:Y (ℕ × ℕ))(Z:ℕ):RR (RZ E Z):=by
 intro d a b ha hb h
 have h3:∀ x,RZ E Z x≠0->RZ E Z x=3:=by
  intro x hx;unfold RZ at hx⊢;split_ifs at hx⊢ with h
  · rfl
  · simp at hx
 unfold Al at h;rw[h3 a ha,h3 b hb] at h
 cases d<;>simp at h
lemma pt (E:Y (ℕ × ℕ))(Z:ℕ):∀ d a b,(RZ E Z a=0∨RZ E Z b=0)->Al (RZ E Z) d a b:=by
 intro d a b h;unfold Al
 rcases h with h|h<;>rw[h]<;>simp
lemma ml {p:ℕ}{v:Y W}(h:p=0∨∃ w∈v,w.s=p):qr p v=true:=by
 unfold qr;rw[bR]
 rcases h with rfl|⟨w,hw,rfl⟩
 · rfl
 · have:(@List.rec _ (λ_=>J) false (λ w' _ ih=>@Bool.rec (λ_=>J) ih true (Nat.beq w'.s w.s)) v:J)=true:=by
    induction v with
    | nil=>simp at hw
    | cons x v ih =>
     change(@Bool.rec (λ_=>J) (@List.rec _ (λ_=>J) false (λ w' _ ih=>@Bool.rec (λ_=>J) ih true (Nat.beq w'.s w.s)) v:J) true (Nat.beq x.s w.s):J)=true;rw[bR];simp only[A8] at hw
     rcases hw with rfl|hw
     · rw[D9];rfl
     · rw[ih hw];cases Nat.beq x.s w.s<;>rfl
   rw[this];cases Nat.beq w.s 0<;>rfl
lemma jr {E:Y (ℕ × ℕ)}(j:∀ e∈E,e∈six){w:ℕ}(d:w∈u5 E):w∈ae4:=by
 simp only[ae4,u5,C3,B1] at d⊢
 rcases d with h|⟨e,he,rfl⟩
 · exact A3 h
 · exact A4 ⟨e,j e he,rfl⟩
lemma Live.map_perm {m T:ℕ}(P:ℕ->ℕ)(e:∀ x,P (P x)=x)(u:∀ d a b,P (op d a b)=op d (P a) (P b))(n:∀ a,P (a^^^m)=P a^^^m)(v:P T=T) : ∀ {k t:ℕ} {S:I ℕ},Live Z0 m T k t S->Live Z0 m T k t (S.image P):=by
 have j:Function.Injective P:=λ x y h=>by have:=congrArg P h;rwa[e,e] at this
 intro k t S hl
 induction hl with
 | stop=>rw[Finset.image_singleton,v];exact .stop
 | @un k t a U _ ih =>rw[E5];refine .un ?_;rw[<-n,<-E5];exact ih
 | @bi k t d a b U hab _ _ ih =>rw[E5,E5];refine .bi (d:=d) (j.ne hab) (fd _ _ _) ?_;rw[<-u,<-E5];exact ih
lemma bl {R:ℕ->ℕ}(hR:RR R)(h6:∀ d a b,(R a=0∨R b=0)->Al R d a b){m T k t:ℕ}{j:J}{a b:ℕ}{S S1:I ℕ}(hW:R a≠0∧R b≠0)(h7:Bi Z0 j a b S S1)(h3:Live Z0 m T k t S1)(hm:a0 m T (k+1) t (C m ({x|R x≠0}∪(S:Set ℕ)))) : ∃ d x y S',R x≠0∧R y≠0∧op d x y≤ op j a b∧Bi Z0 d x y S S'∧LiveGt R (op d x y) m T k t S':=by
 obtain⟨h0,U,rfl,rfl,_⟩:=h7;have n:Bi Z0 j a b (insert a (insert b U)) (insert (op j a b) U):=⟨h0,U,rfl,rfl,fd _ _ _⟩;set Q:Set ℕ:={x|R x≠0} with hQ
 have h2:op j a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
  intro hg;apply hm k t (by omega) (by omega) (by omega);refine h3.steps.widen λ x hx=>?_;simp only[E7,B8,F4] at hx
  rcases hx with rfl|hx
  · exact hg
  · exact A3 (A4 (by simp[hx]))
 have h9:op j a b∉U:=λ h=>h2 (A3 (A4 (by simp[h])));have h1:R (op j a b)=0:=by by_contra h;exact h2 (A3 (A3 h))
 have h5:a0 m T k t (C m (Q∪((insert (op j a b) U:I ℕ):Set ℕ))):=by
  intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=j) (a:=a) (b:=b) (A3 (A4 (by simp))) (A3 (A4 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
  · exact A4 (A3 (A3 hx))
  · simp only[E7,B8,F4] at hx
    rcases hx with rfl|hx
    · exact A3 rfl
    · exact A4 (A3 (A4 (by simp[hx])))
  · exact A4 (A4 hx)
 have h4:LiveGt R 0 m T k t (insert (op j a b) U):=h3.toGt0 (h5.mono (g8 E3))
 rcases gg hR h6 h4 h5 with h|⟨k0,d,x,y,S2,hk0,hx,hy,_,⟨hxy,V,e1,rfl,hal'⟩,hl2⟩
 · exact⟨j,a,b,insert (op j a b) U,hW.1,hW.2,le_rfl,n,h.toGt hR⟩
 · have v:op d x y≠op j a b:=by
    intro e;have h8:Bi Z0 d x y (insert (op j a b) U) (insert (op d x y) V):=⟨hxy,V,e1,rfl,hal'⟩;have q0:a0 m T (k0+1) t (C m (Q∪((insert (op j a b) U:I ℕ):Set ℕ))):=by rwa[<-hk0]
    exact h8.fresh hl2.toZ0 (q0.mono (g8 E3)) (b6 _ _ (by rw[e];simp))
   rcases lt_or_gt_of_ne v with hlt|hgt
   · set o:=op j a b with ho;have nx:x≠o:=λ e=>hx (e ▸ h1);have ny:y≠o:=λ e=>hy (e ▸ h1)
     have q1:o∈V:=by
      have:o∈insert x (insert y V):=by rw[<-e1];simp
      simp at this;rcases this with h|h|h
      · exact absurd h.symm nx
      · exact absurd h.symm ny
      · exact h
     have eU:U=insert x (insert y (V.erase o)):=by
      ext z;by_cases hz:z=o
      · subst hz;simp[h9,D2 nx,D2 ny]
      · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
        simp only[A6,hz,G0,G6,ne_eq,H0,true_and] at this⊢
        exact this
     refine⟨d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),hx,hy,le_of_lt hlt,
      ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
     · rw[eU];ext z;simp only[A6];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
     · ext z;simp only[A6];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
     · subst hk0;refine .bi (d:=j) h0 (A4 hlt) ?_
       have:insert (op j a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E4,<-ho,C4 q1]
       rw[this];exact hl2
   · refine⟨j,a,b,insert (op j a b) U,hW.1,hW.2,le_rfl,n,?_⟩;subst hk0;rw[e1];exact .bi (d:=d) hxy (A4 hgt) (hl2.mono (le_of_lt hgt))
lemma rt {Z:ℕ}(P:ℕ->ℕ)(j:∀ x,P (P x)=x)(h3:∀ d a b,P (op d a b)=op d (P a) (P b))(q3:∀ a,P (a^^^mz Z)=P a^^^mz Z)(hT:P (tz Z)=tz Z)(h1:∀ x∈WZ [] Z,P x∈WZ [] Z){k t:ℕ}{S:I ℕ}(hS:(S:Set ℕ)⊆WZ [] Z)(hl:Live Z0 (mz Z) (tz Z) k t S)(q1:a0 (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z))) : (∃ S0:I ℕ,(S0:Set ℕ)⊆WZ [] Z∧Live (RZ [] Z) (mz Z) (tz Z) k t S0) ∨ (∃ S0:I ℕ,(S0:Set ℕ)⊆WZ [] Z∧∃ k0 d a b S1,k=k0+1 ∧ a∈WZ [] Z∧b∈WZ [] Z∧op d a b≤ P (op d a b) ∧ Bi Z0 d a b S0 S1∧LiveGt (RZ [] Z) (op d a b) (mz Z) (tz Z) k0 t S1):=by
 classical
 by_cases h4:∃ S0:I ℕ,(S0:Set ℕ)⊆WZ [] Z∧Live (RZ [] Z) (mz Z) (tz Z) k t S0
 · exact A3 h4
 · right
   have h0:∀ S0:I ℕ,(S0:Set ℕ)⊆WZ [] Z ->
     a0 (mz Z) (tz Z) k t (C (mz Z) ({x|RZ [] Z x≠0}∪(S0:Set ℕ))):=by
    intro S0 n;refine q1.mono (g8 ?_);rw[gy];exact L2 Set.Subset.rfl n
   have e:∀ x,RZ [] Z x≠0 ↔ x∈WZ [] Z:=by intro x;change x∈{y|RZ [] Z y≠0} ↔ x∈WZ [] Z;rw[gy]
   let Qbi:ℕ->Prop:=λ g =>
    ∃ S0:I ℕ,(S0:Set ℕ)⊆WZ [] Z∧∃ k0 d a b S1,k=k0+1 ∧
     a∈WZ [] Z∧b∈WZ [] Z∧op d a b=g ∧
     Bi Z0 d a b S0 S1∧LiveGt (RZ [] Z) g (mz Z) (tz Z) k0 t S1
   have h2:∃ g,Qbi g:=by
    have q8:LiveGt (RZ [] Z) 0 (mz Z) (tz Z) k t S:=hl.toGt0 (q1.mono (g8 hS))
    rcases gg (yf [] Z) (pt [] Z) q8 (h0 S hS) with hR|⟨k0,d,a,b,S1,hk,ha,hb,_,u,v⟩
    · exact absurd ⟨S,hS,hR⟩ h4
    · exact⟨op d a b,S,hS,k0,d,a,b,S1,hk,(e a).1 ha,(e b).1 hb,rfl,u,v⟩
   let g:=Nat.find h2;obtain⟨S0,n,k0,d,a,b,S1,hk,h5,h6,q6,u,v⟩:=L0 h2;refine⟨S0,n,k0,d,a,b,S1,hk,h5,h6,?_,u,q6 ▸ v⟩;have h9:Function.Injective P:=λ x y h=>by have:=congrArg P h;rwa[j,j] at this
   have z:((S0.image P:I ℕ):Set ℕ)⊆WZ [] Z:=by intro x hx;simp only[Finset.coe_image,Set.mem_image,F4] at hx;obtain⟨y,hy,rfl⟩:=hx;exact h1 y (n hy)
   have h8:Bi Z0 d (P a) (P b) (S0.image P) (S1.image P):=by
    obtain⟨q5,U,e1,e2,_⟩:=u;refine⟨h9.ne q5,U.image P,?_,?_,fd _ _ _⟩
    · rw[e1,E5,E5]
    · rw[e2,E5,h3]
   have q0:Live Z0 (mz Z) (tz Z) k0 t (S1.image P):=v.toZ0.map_perm P j h3 q3 hT
   have q2:a0 (mz Z) (tz Z) (k0+1) t (C (mz Z) ({x|RZ [] Z x≠0}∪((S0.image P:I ℕ):Set ℕ))):=by rw[<-hk];exact h0 (S0.image P) z
   obtain⟨d2,x,y,S2,hx,hy,a2,h7,q7⟩ :=
    bl (yf [] Z) (pt [] Z) ⟨(e _).2 (h1 a h5),(e _).2 (h1 b h6)⟩ h8 q0 q2
   have a1:Qbi (op d2 x y):=⟨S0.image P,z,k0,d2,x,y,S2,hk,(e x).1 hx,(e y).1 hy,rfl,h7,q7⟩;have q4:g≤ op d2 x y:=K1 h2 a1;rw[h3];omega
abbrev y6:=ℕ->ℕ->ℕ->List W->Bool
def eqW (a b:W):Bool := Nat.beq a.s b.s&&Nat.beq a.a b.a&&Nat.beq a.b b.b&&Nat.beq a.c b.c&&Nat.beq a.r b.r && Nat.beq a.p b.p&&Nat.beq a.q b.q&&Nat.beq a.sp0 b.sp0&&Nat.beq a.spN b.spN
lemma ag7 {a b:W}(h:eqW a b=true):a=b:=by
 cases a;cases b
 simp only[eqW,B2] at h;obtain⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩:=h;have e1:=A5 h1;have e2:=A5 h2;have e3:=A5 h3;have e4:=A5 h4;have e5:=A5 h5;have e6:=A5 h6;have e7:=A5 h7;have e8:=A5 h8;have e9:=A5 h9;subst e1 e2 e3 e4 e5 e6 e7 e8 e9;rfl
def sn : List W->List W->Bool
 | [],[]=>true
 | a :: u,b :: v=>eqW a b&&sn u v
 | _,_=>false
lemma vh : ∀ {u v:Y W},sn u v=true->u=v
 | [],[],_=>rfl
 | a :: u,b :: v,h=>by
  simp only[sn,B2] at h;rw[ag7 h.1,vh h.2]
 | [],_ :: _,h=>by simp[sn] at h
 | _ :: _,[],h=>by simp[sn] at h
def qi (F:y6)(L:List (ℕ × ℕ × ℕ × List W)):y6:=λ k t z v => bif L.any (λ s=>Nat.beq s.1 k&&Nat.beq s.2.1 t&&Nat.beq s.2.2.1 z&&sn s.2.2.2 v) then false else F k t z v
lemma ba {F:y6}{L:Y (ℕ × ℕ × ℕ × Y W)}(h:∀ s∈L,F s.1 s.2.1 s.2.2.1 s.2.2.2=false) : qi F L=F:=by
 funext k t z v;unfold qi
 cases hb:L.any (λ s=>Nat.beq s.1 k&&Nat.beq s.2.1 t&&Nat.beq s.2.2.1 z&&sn s.2.2.2 v) with
 | false=>rfl
 | true =>obtain⟨s,hs,hd⟩:=F9.1 hb;simp only[B2] at hd;have h1:=A5 hd.1.1.1;have h2:=A5 hd.1.1.2;have h3:=A5 hd.1.2;have h4:=vh hd.2;have e:=h s hs;rw[h1,h2,h3,h4] at e;rw[e];rfl
def r2W (w:W):W:=⟨w.s,w.a,w.b,w.c,2,w.p,w.q,w.sp0,w.spN⟩
def dW : W:=⟨0,0,0,0,0,0,0,0,0⟩
lemma s7 {F:ℕ->ℕ->ℕ->y6}{l m g k t z:ℕ}{v:Y W}(h:st l (λ l=>st m (λ m=>st g (λ g=>ya v (λ v=>F l m g k t z v))))=false) : F l m g k t z v=false:=by simpa only [p5,t6] using h
def qm (L:List (ℕ × ℕ × ℕ × List W)):(List (ℕ × ℕ × ℕ × List W)->Bool)->Bool := @List.rec _ (λ_=>(List (ℕ × ℕ × ℕ × List W)->Bool)->Bool) (λ h=>h []) (λ s _ ih h=>st s.1 λ k=>st s.2.1 λ t=>st s.2.2.1 λ z=>ya s.2.2.2 λ v=>ih λ r=>h ((k,t,z,v) :: r)) L
lemma md (L:Y (ℕ × ℕ × ℕ × Y W)):∀ h,qm L h=h L:=by
 induction L with
 | nil=>intro h;rfl
 | cons s t ih =>intro h;change st s.1 (λ k=>st s.2.1 (λ t'=>st s.2.2.1 (λ z=>ya s.2.2.2 (λ v=>qm t λ r=>h ((k,t',z,v) :: r)))))=h (s :: t);simp only[p5,t6];rw[ih]
lemma Steps.liveCount {m T q u S}(h:Steps m T q u S) : ∃ k t,∃ S0:I ℕ,k≤ q∧t≤ u∧u+k≤ q+t ∧ (S0:Set ℕ)⊆S∧Live Z0 m T k t S0:=by
 induction h with
 | @done S h=>exact⟨0,0,{T},le_rfl,le_rfl,le_rfl,by simpa using h,.stop⟩
 | @un q u S a ha _ ih =>
  obtain⟨k,t,S1,hk,ht,hc,hs,hl⟩:=ih
  by_cases hg:a^^^m∈S1
  · refine⟨k+1,t+1,insert a (S1.erase (a^^^m)),by omega,by omega,by omega,?_,.un (by rwa[C4 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|⟨h1,h2⟩
    · exact ha
    · exact(hs h1).resolve_left h2
  · exact⟨k,t,S1,by omega,by omega,by omega,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
 | @bi q u S d a b ha hb _ ih =>
  obtain⟨k,t,S1,hk,ht,hc,hs,hl⟩:=ih
  by_cases hg:op d a b∈S1
  · by_cases j:a=b
    · subst j;rw[v9] at hs;exact⟨k,t,S1,by omega,by omega,by omega,λ x hx=>(hs hx).elim (λ e=>e ▸ ha) id,hl⟩
    refine⟨k+1,t,insert a (insert b (S1.erase (op d a b))),by omega,by omega,by omega,?_,.bi j (fd _ _ _) (by rwa[C4 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    · exact ha
    · exact hb
    · exact(hs h1).resolve_left h2
  · exact⟨k,t,S1,by omega,by omega,by omega,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
namespace BinarySearch
noncomputable section core
def qz (f:Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v r:List W):Bool := (@List.rec _ (λ_=>Bool) (false) (λ a _ ih=>(@Bool.rec (λ_=>Bool) (ih) (true) ((@Bool.rec (λ_=>Bool) ((st (Nat.xor a.s m) (λ s=>(st z (λ z=>kd ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v=>(@Bool.rec (λ_=>Bool) ((@Bool.rec (λ_=>Bool) (false) (c7 (f s) g (λ h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((@Bool.rec (λ_=>Bool) (false) (c7 (f s) g (du a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def ac (f:Nat->Nat->List W->Bool)(l m g e n z q miss o0:Nat)(v r:List W):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false ((λ okRm=>(λ okKp => @Bool.rec (λ_=>Bool) false (st (Nat.xor a.s m) (λ s=>st z (λ z => kd ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v' => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (c7 (f s) g (λ h=>h v') (Nat.sub z a.c)) okKp) true (@Bool.rec (λ_=>Bool) false (c7 (f s) g (du a.s v') z) okRm))))) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land (Nat.sub z a.c) g) g) okKp) true okRm)) (Nat.ble (Nat.succ n) e)) (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))) (Nat.beq (Nat.land a.spN miss) miss)) false (Nat.beq (Nat.succ a.s) q))) r
def ra (f:Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v:List W):Bool := aq l v 0 0 (λ c0 o0=>ac f l m g e n z q (Nat.xor l c0) o0 v v)
def bp (d:Bool)(l:Nat)(f:Nat->Nat->List W->Bool)(m g e n z q:Nat)(v:List W):Bool := @Bool.rec (λ_=>Bool) (ra f l m g e n z q v) (qz (λ q z v=>cv true l v (f q z v)) l m g e n z q v v) d
def a6 (w:W):W:=@Bool.rec (λ_=>W) w ⟨w.s,w.a,w.b,w.c,0,w.p,w.q,w.sp0,w.spN⟩ (Nat.beq w.r 2)
def k6 (v:List W):List W:=@List.rec _ (λ_=>List W) [] (λ w _ ih=>a6 w :: ih) v
def el (v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ w _ ih=>@Bool.rec (λ_=>Nat) ih w.s (Nat.beq w.r 2)) v
def qx (thr:Nat)(f:Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) (u9 2 f m g e n z v a c oa oc s p q x y) false (Nat.ble s thr)
def kt (f:Nat->List W->Bool)(d:Bool)(l m g e n z:Nat)(v:List W)(go:(V_meta_97174__k15.X->V_meta_97174__k15.X->Bool)->List V_meta_97174__k15.X->Bool):Bool := (λ h=>(λ xs=>@Bool.rec (λ_=>Bool) (go (m7 (f0 h)) xs) (@Bool.rec (λ_=>Bool) (go (m7 (f1 h)) xs) (go (m7 (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e)) (mkX d l (dz d l v) v)) (u9 2 f m g e (Nat.pred n) z v)
def bf (hf ho:V_meta_97174__k15.X->V_meta_97174__k15.X->Bool)(xs:List V_meta_97174__k15.X):Bool := @List.rec _ (λ_=>List V_meta_97174__k15.X->List V_meta_97174__k15.X->Bool) (λ_ _=>false) (λ a r ih z0 z3 => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih z0 (a :: z3)) true (l7 (ho a) z0)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (a :: z0) z3) true (l7 (ho a) z3)) true (l7 (ho a) z0)) (Nat.beq a.w.r 0)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih z0 z3) true (l7 (hf a) z3)) true (l7 (hf a) z0)) true (l7 (hf a) r)) (Nat.beq a.w.r 2)) xs [] []
def ck (f:Nat->List W->Bool)(d:Bool)(l m g e n z:Nat)(v:List W):Bool := (λ v1=>(λ thr=>(λ hf=>(λ ho=>(λ xs => @Bool.rec (λ_=>Bool) (bf (m7 (f0 hf)) (m7 (f0 ho)) xs) (@Bool.rec (λ_=>Bool) (bf (m7 (f1 hf)) (m7 (f1 ho)) xs) (bf (m7 (f2 hf)) (m7 (f2 ho)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e)) (mkX d l (dz d l v) v)) (qx thr f m g e (Nat.pred n) z v1)) (u9 2 f m g e (Nat.pred n) z v1)) (el v)) (k6 v)
def mv (F:Nat->Nat->Nat->List W->Bool)(l m g k t z:Nat)(v:List W)(y:Nat):Bool := (λ n=>@Bool.rec (λ_=>Bool) (prd t (λ s=>(λ v'=>bp (pos s) l (λ q z v=>fv s l (Nat.sub k s) v (λ y => @Bool.rec (λ_=>Bool) (prd s (λ s=>bp (pos s) l (λ q' z v=>fv s l (Nat.sub (Nat.sub k 1) s) v (λ y => fj (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) (k4 v) z v (jn q q'))) m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) (k4 v) z (Nat.succ q) v)) true (kt (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) (k4 v) z v (jm q)))) m g (Nat.sub (Nat.sub k s) y) n z 0 v') (frz v))) true (ck (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v)) (k4 v)
def look (l m g:Nat)(fuel:Nat):Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->List W->Bool) (λ k t _ v=>g3 (pos t) l (k+1 - t) v) (λ_ ih k t z v=>@Bool.rec (λ_=>Bool) (fv t l (Nat.sub (Nat.succ k) t) v (λ y=>mv ih l m g k t z v y)) (g3 (pos t) l (k+1 - t) v) (Nat.ble (k4 v) 1)) fuel
def look1 (l m g K:Nat)(fuel:Nat):Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->List W->Bool) (λ k t _ v=>g3 (pos t) l (k+1 - t) v) (λ_ ih k t z v=>@Bool.rec (λ_=>Bool) (fv t l (Nat.sub (Nat.succ k) t) v (λ y => @Bool.rec (λ_=>Bool) (mv (look l m g K) l m g k t z v y) true (jk (m3 v) (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) (k4 v) z v ax))) (g3 (pos t) l (k+1 - t) v) (Nat.ble (k4 v) 1)) fuel
end core
def Cl (P:List ℕ)(T k t:ℕ)(b:ℕ->ℕ)(S:Finset ℕ):Prop := ∀ j< P.length,∀ q u,u≤ t->q+b j+t< k+u -> ¬ Steps (P.getD j 0) (T&&&P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P:List ℕ) (T l k t z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:ai v S
 wok:∀ w∈v,WOk P w
 good:∀ w∈v,bk l w.s
 spok:∀ w∈v,SpOk l w
 bud:∃ b:ℕ->ℕ,(∀ j< P.length,b j≤ 15)∧Cl P T k t b S∧z=pk P.length (λ j=>16+b j - cnt v j)
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma ap {k z t:ℕ}{v:Y W}{S:I ℕ}{b:ℕ->ℕ}(d:ai v S)(n:∀ w∈v,WOk P w)(hc:Cl P T k t b S)(hm:Min R m T z t S)(hk:z≤ k):∀ j< P.length,cnt v j≤ b j:=by
 intro j hj;obtain⟨p1,p2,p3⟩:=X.hP j hj;obtain⟨q,u,hu,hq,hs⟩:=hm.projectCount p1 p2 p3;have h0:¬ q+b j+t< k+u:=λ h=>hc j hj q u hu h hs
 have:cnt v j≤ (S.filter (s9 (P.getD j 0))).card:=by
  have e:cnt v j=(v.filter (λ w=>w.c.testBit (5*j))).length:=by
   clear d n
   induction v with
   | nil=>rfl
   | cons w v ih =>
    rw[l8,ih,D0,fl]
    cases w.c.testBit (5*j)<;>simp;omega
  rw[e,<-G4 W.s,<-List.toFinset_card_of_nodup (d.1.sublist (F5.map _))];apply H5;intro x hx;simp only[G1,B1,D6] at hx;obtain⟨w,⟨h1,h2⟩,rfl⟩:=hx;rw[Finset.mem_filter];exact⟨d.mem.2 ⟨w,h1,rfl⟩,(n w h1).cst hj h2⟩
 omega
lemma qq {k h t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S)(u:Min R m T h t S)(n:h≤ k) : Nat.beq (Nat.land z g) g=true:=by
 obtain⟨b,hb,hc,hz⟩:=e.bud;have d:=ap X e.rep e.wok hc u n;rw[nl,hz,X.hg,rg];· simp
 intro j hj;have:=hb j hj;have:=d j hj;omega
lemma j8 {f:ℕ->Y W->J}{z t k e:ℕ}{r:Y W}{S:I ℕ}{mk:(Y W->J)->J}(d:∀ h,mk h=h r)(u:StOk P T l k t z r S)(n:Min R m T e t S)(j:e≤ k)(h:c7 f g mk z=false):f z r=false:=by simp only[c7,bR,p5,qq X u n j,cond_true,d] at h;exact h
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma pu {nr k k' t z:ℕ}{v r:Y W}{S S':I ℕ}{n:J}{a c:W}{ka kc:J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hb:Bi R n a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(a4:ka=decide (a.s∈S'))(b0:kc=decide (c.s∈S'))(h3:Shape (b5 nr n a c) a c v ka kc r) : StOk P T l k t (z+(a.c&&&c.c) - (f5 n a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧ (∀ da dc:J,(da=false->ka=true)->(dc=false->kc=true) -> Nat.beq (Nat.land (z+(a.c&&&c.c) - (f5 n a c).c - (bif da then 0 else a.c) - (bif dc then 0 else c.c)) g) g=true):=by
 obtain⟨b,h1,h9,hz⟩:=hs.bud;have b1:=ap X hs.rep hs.wok h9 hm (by omega);have h8:a.s≠c.s:=hb.1;have c0:=hb.fresh hl hm.2;have a3:(b5 nr n a c).s∉S:=by rw[m6];exact λ h=>c0 (b6 _ _ (by simpa using h))
 have wa:=hs.wok a ha;have wc:=hs.wok c hc;have wo:=ae1 nr n wa wc
 have h6:ai r S':=by
  refine h3.rep hs.rep ha hc h8 a3 λ x=>?_;obtain⟨_,U,e1,e2,_⟩:=hb;rw[m6] at a3⊢
  rw[e2,A6];constructor
  · rintro (h|h)
    · exact A3 h
    · refine A4 ⟨by rw[e1];simp[h],?_,?_⟩
      · rintro rfl;rw[a4,e2];simp[h]
      · rintro rfl;rw[b0,e2];simp[h]
  · rintro (h|⟨h,f1,f2⟩)
    · exact A3 h
    · rw[e1] at h;simp only[A6] at h
      rcases h with h|h|h
      · have:=f1 h;rw[a4,G8,e2,A6] at this;rw[h];exact this
      · have:=f2 h;rw[b0,G8,e2,A6] at this;rw[h];exact this
      · exact A4 h
 have h7:∀ w∈r,WOk P w:=λ w hw=>(h3.mem hw).elim (λ e=>e ▸ wo) (hs.wok w)
 have q0:∀ w∈r,bk l w.s:=λ w hw=>by
  rcases h3.mem hw with rfl|h
  · rw[m6];exact ae2 _ (hs.good a ha) (hs.good c hc)
  · exact hs.good w h
 let b':ℕ->ℕ:=λ j=>b j - max (fl a j) (fl c j)
 have h4:Cl P T k t b' S':=by
  intro j hj q u hu hq hsol;have c2:=b1 j hj;have h2:=vf ha hc hs.rep.1 h8 j;simp only[b'] at hq
  by_cases d:a.c.testBit (5*j)=true∨c.c.testBit (5*j)=true
  · refine h9 j hj q u hu ?_ (hb.stepKill (d.imp (wa.cst hj) (wc.cst hj)) hsol)
    have:1≤ max (fl a j) (fl c j):=by rcases d with h|h<;>simp[fl,h]
    have:=v6 a j;have:=v6 c j;omega
  · push Not at d;refine h9 j hj (q+1) u hu ?_ (hb.stepIm hsol);have e1:fl a j=0:=by simp[fl,d.1]
    have e2:fl c j=0:=by simp[fl,d.2]
    rw[e1,e2] at hq;simp at hq;omega
 have b2:=hb.min hl hm.2;have h5:=ap X h6 h7 h4 b2 hk
 have h0:∀ j< P.length,1≤ 16+b j - cnt v j+fl a j*fl c j∧fl (f5 n a c) j≤ 1 ∧
   16≤ 16+b j - cnt v j+fl a j*fl c j - fl (f5 n a c) j∧16+b j - cnt v j+fl a j*fl c j - fl (f5 n a c) j< 32 ∧
   16+b j - cnt v j+fl a j*fl c j - fl (f5 n a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0)=16+b' j - cnt r j:=by
  intro j hj;have q1:=b1 j hj;have q2:=h5 j hj;have q3:=vf ha hc hs.rep.1 h8 j;have q4:=h1 j hj;have q5:=h3.cnt j;have q6:=v6 a j;have q7:=v6 c j;have q8:fl (b5 nr n a c) j≤ 1:=v6 (b5 nr n a c) j;have a2:fl (b5 nr n a c) j=fl (f5 n a c) j:=by simp[fl,mt]
  rw[a2] at q5 q8;simp only[b'] at q2⊢
  generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (f5 n a c) j=fo at *
  interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5⊢<;>omega
 have e1:z+(a.c&&&c.c) - (f5 n a c).c=pk P.length (λ j=>16+b j - cnt v j+fl a j*fl c j - fl (f5 n a c) j):=by
  rw[hz,ai5 wa,<-mt nr,iw wo,tw,ad]
  · exact i8 λ j _=>by simp[fl,mt]
  · intro j hj;have:=h0 j hj;simp[fl,mt] at *;omega
 have a1:∀ w∈r,SpOk l w:=λ w hw=>by
  rcases h3.mem hw with rfl|hw;exact xg nr n (hs.spok a ha) (hs.spok c hc);exact hs.spok w hw
 refine⟨⟨h6,h7,q0,a1,b',λ j hj=>?_,h4,?_⟩,?_⟩
 · have:=h1 j hj;simp only[b'];omega
 · rw[e1]
   have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):=by
    cases ka
    · simp[pk]
    · exact iw wa
   have ec:(bif kc then c.c else 0)=pk P.length (λ j=>bif kc then fl c j else 0):=by
    cases kc
    · simp[pk]
    · exact iw wc
   have b3:∀ j,(bif ka then fl a j else 0)≤ 1:=λ j=>by cases ka<;>simp[v6]
   have c1:∀ j,(bif kc then fl c j else 0)≤ 1:=λ j=>by cases kc<;>simp[v6]
   rw[ea,ec,ad,ad]
   · exact i8 λ j hj=>(h0 j hj).2.2.2.2
   · intro j hj;have:=h0 j hj;have:=b3 j;have:=c1 j;omega
   · intro j hj;have:=h0 j hj;have:=b3 j;omega
 · intro da dc hda hdc;have e2:(bif da then 0 else a.c)=pk P.length (λ j=>bif da then 0 else fl a j):=by cases da with|false=>exact iw wa|true=>simp[pk]
   have e3:(bif dc then 0 else c.c)=pk P.length (λ j=>bif dc then 0 else fl c j):=by cases dc with|false=>exact iw wc|true=>simp[pk]
   rw[e1,e2,e3,ad,ad,nl,X.hg,rg];· simp
   · intro j hj;have q2:=h5 j hj;have q4:=h1 j hj;have q6:=v6 a j;have q7:=v6 c j;have hn:=h0 j hj;simp only[b'] at q2 hn
     cases da<;>cases dc<;>cases ka<;>cases kc<;>simp at hda hdc hn⊢<;>omega
   · intro j hj;have:=h0 j hj;have:=v6 a j;have:=v6 c j;cases da<;>cases dc<;>simp<;>omega
   · intro j hj;have:=h0 j hj;have:=v6 a j;cases da<;>simp<;>omega
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma ae5 {t k k' z:ℕ}{r:Y W}{S:I ℕ}(e:StOk P T l k t z r S)(u:Min R m T k' t S)(hk:k'≤ k)(hn:r.length+t=k+1):cl (pos' t) (d4 (pos' t) l r) r []=false:=by
 cases h:cl (pos' t) (d4 (pos' t) l r) r [] with
 | false=>rfl
 | true =>
   exfalso;have hs:=u.size;have v:=e.rep.card;have h1:0< S.card:=u.1.pos;have d:S.card+t=k'+1:=by omega
   rw[na e.spok] at h;· simp at h
   · have h0:r.Pairwise (λ a b=>a.s≠b.s):=F6.1 e.rep.1;refine h0.imp_of_mem λ{a b} ha hb' hab=>?_;by_contra hhit;rw[G2] at hhit;obtain⟨⟨s,n,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=cy hhit
     have hu:∀ w,∀ i,(Nat.land (sp (pos' t) l w) (d4 (pos' t) l r)).testBit i=true->AA.testBit i=true:=by intro w i hi;simp only[nl,A2,c8,B2] at hi;exact(X.lg i hi.1.1).2
     obtain⟨i2,b1,b2,b3⟩:=d5 r4 (hu b.s) n x1;obtain⟨i1,a1,a2,a3⟩:=d5 r4 (hu a.s) n x2;obtain⟨j2,d1,d2,d3⟩:=d5 r5 (hu b.s) hs2 y1;obtain⟨j1,c1,c2,c3⟩:=d5 r5 (hu a.s) hs2 y2;obtain⟨l1,u1⟩:=y4 e.rep ha a3;obtain⟨l2,u2⟩:=y4 e.rep hb' b3;obtain⟨l3,u3⟩:=y4 e.rep ha c3;obtain⟨l4,u4⟩:=y4 e.rep hb' d3
     have g1:∀ w∈S,w.testBit i1=w.testBit i2:=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').1 _ _ ⟨s,n,a1,a2,b1,b2⟩ l1 l2
     have g2:∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
     have ma:=e.rep.mem.2 ⟨a,ha,rfl⟩;have mb:=e.rep.mem.2 ⟨b,hb',rfl⟩
     rcases K6 t with rfl|htp
     · have j:pos' 0=false:=by simp[pos']
       rw[j] at u1 u2 u3 u4
       exact ag0 u.1 u.2 (by simpa using d) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
     · have j:pos' t=true:=by simp[pos',htp]
       rw[j] at u1 u2 u3 u4
       exact ag1 u.1 u.2 d (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
   · simp
lemma zh {k t z:ℕ}{r:Y W}{S:I ℕ}{d:J}(u:StOk P T l k t z r S){a b:W}(ha:a∈r)(hb:b∈r)(h:p8 (eh d l (d4 d l r) a) (eh d l (d4 d l r) b)=true):Ht NN m T d S a.s b.s:=by
 obtain⟨ua,pa,h1,j⟩:=kq u.rep ha;obtain⟨ub,pb,h2,n⟩:=kq u.rep hb;rw[h1,h2] at h;obtain⟨⟨s,e,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=cy h;have v:∀ i,ua.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (j i hi).1).2;have h0:∀ i,ub.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (n i hi).1).2;obtain⟨i1,a1,a2,a3⟩:=d5 r4 v e x1;obtain⟨i2,b1,b2,b3⟩:=d5 r4 h0 e x2;obtain⟨j1,c1,c2,c3⟩:=d5 r5 v hs2 y1;obtain⟨j2,d1,d2,d3⟩:=d5 r5 h0 hs2 y2;obtain⟨l1,u1,p1⟩:=j i1 a3;obtain⟨l2,u2,p2⟩:=n i2 b3;obtain⟨l3,u3,p3⟩:=j j1 c3;obtain⟨l4,u4,p4⟩:=n j2 d3;refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=u.rep.mem.1 hw;exact(u.good w' hw').1 _ _ ⟨s,e,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=u.rep.mem.1 hw;exact(u.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma j7 {k k' t z:ℕ}{v:Y W}{S:I ℕ}(n:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k) : g3 (pos' t) l (k+1 - t) v=true:=by
 have e:Nat.beq (cov (pos' t) l v) l=true:=by
  rw[J5];apply A7;intro i
  cases d:l.testBit i with
  | false =>
   cases hc:(cov (pos' t) l v).testBit i with
   | false=>rfl
   | true =>obtain⟨w,_,hw⟩:=(m4 _ _ _ _).1 hc;rw[c8,d] at hw;simp at hw
  | true =>obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i d;obtain⟨a,ha,u⟩:=hm.1.cov m1 m2 t1 t2;obtain⟨w,hw,rfl⟩:=n.rep.mem.1 ha;exact(m4 _ _ _ _).2 ⟨w,hw,by rw[c8,d,u];rfl⟩
 have h0:=hm.size;have h:=n.rep.card;have j:v.length≤ k+1 - t:=by omega
 unfold g3;rw[n7,B9 j,ab7 n.spok,e]
omit X in
lemma an {l o:ℕ}{v:Y W}{S:I ℕ}(z:ai v S){w:W}(hw:w∈v)(ho:o=d4 true l v)(hb:k3 l o w=true) : ∃ i j,l.testBit i=true∧l.testBit j=true∧Uq NN true S w.s i∧Uq NN true S w.s j ∧ w.s.testBit i≠w.s.testBit j:=by
 subst ho;unfold k3 at hb;dsimp only at hb;rw[bR,bR] at hb;generalize hu:Nat.land (sp true l w.s) (d4 true l v)=u at hb
 cases h0:Nat.beq (Nat.land u w.s) 0 with
 | true=>rw[h0] at hb;simp at hb
 | false =>
  cases h1:Nat.beq (Nat.land u w.s) u with
  | true=>rw[h0,h1] at hb;simp at hb
  | false =>
   have d:(u&&&w.s)≠0:=λ e=>by rw[nl,e] at h0;simp at h0
   have k:(u&&&w.s)≠u:=λ e=>by rw[nl,e] at h1;simp at h1
   obtain⟨i,hi⟩:=F2 d;rw[A2,B2] at hi
   obtain⟨j,hj⟩:∃ j,(u&&&w.s).testBit j≠u.testBit j:=by by_contra hc;push Not at hc;exact k (A7 hc)
   rw[A2] at hj;have n:u.testBit j=true:=by cases h:u.testBit j<;>simp[h] at hj⊢
   have t:w.s.testBit j=false:=by cases h:w.s.testBit j<;>simp[h,n] at hj⊢
   subst hu;obtain⟨li,ui⟩:=y4 z hw hi.1;obtain⟨lj,uj⟩:=y4 z hw n;exact⟨i,j,li,lj,ui,uj,by rw[hi.2,t];decide⟩
omit X in
lemma am {l o:ℕ}:∀ {v:Y W},p7 l o v=true->∃ w∈v,k3 l o w=true
 | [],h=>by simp[p7] at h
 | w :: v,h=>by
  change(@Bool.rec (λ_=>J) (p7 l o v) true (k3 l o w):J)=true at h;rw[bR] at h
  cases hb:k3 l o w with
  | true=>exact⟨w,F3,hb⟩
  | false =>rw[hb,B3] at h;obtain⟨w',hw',h'⟩:=am h;exact⟨w',C5 _ hw',h'⟩
omit X in
lemma m8 {l o:ℕ}:∀ {v:Y W} {seen:J},k8 l o v seen=true -> (seen=true∧∃ w∈v,k3 l o w=true) ∨ (∃ w1 w2,[w1,w2].Sublist v∧k3 l o w1=true∧k3 l o w2=true)
 | [],_,h=>by simp[k8] at h
 | w :: v,seen,h=>by
  change(@Bool.rec (λ_=>J) (k8 l o v seen) (@Bool.rec (λ_=>J) (k8 l o v true) true seen) (k3 l o w):J)=true at h;rw[bR,bR] at h
  cases hb:k3 l o w with
  | false =>
   rw[hb,B3] at h
   rcases m8 h with ⟨hs,w',hw',h'⟩|⟨w1,w2,hsub,h1,h2⟩
   · exact A3 ⟨hs,w',C5 _ hw',h'⟩
   · exact A4 ⟨w1,w2,hsub.cons w,h1,h2⟩
  | true =>
   rw[hb,B4] at h
   cases seen with
   | true=>exact A3 ⟨rfl,w,F3,hb⟩
   | false =>
    rw[B3] at h
    rcases m8 h with ⟨_,w',hw',h'⟩|⟨w1,w2,hsub,h1,h2⟩
    · exact A4 ⟨w,w',(List.singleton_sublist.2 hw').cons_cons w,hb,h'⟩
    · exact A4 ⟨w1,w2,hsub.cons w,h1,h2⟩
lemma lh {t k k' z:ℕ}{r:Y W}{S:I ℕ}(hr:StOk P T l k t z r S)(u:Min R m T k' t S)(hk:k'≤ k)(hn:r.length+t=k+1)(h0:pos' t=true):p7 l (d4 (pos' t) l r) r=false:=by
 cases h:p7 l (d4 (pos' t) l r) r with
 | false=>rfl
 | true =>
  exfalso;rw[h0] at h;obtain⟨w,hw,e⟩:=am h;obtain⟨i,j,li,lj,ui,uj,v⟩:=an hr.rep hw rfl e;have hs:=u.size;have n:=hr.rep.card;have d:S.card+t=k'+1:=by omega
  exact v (ky u.1 u.2 d (X.lg _ li).1 (X.lg _ lj).1 (hr.rep.mem.2 ⟨w,hw,rfl⟩) ui uj)
lemma dp {k k' t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(hm:Min R m T k' t S)(hx:k'≤ S.card+t)(q5:pos' t=true)(h2:k8 l (d4 (pos' t) l v) v false=true) : NK R m T k' t S:=by
 rw[q5] at h2
 obtain⟨w1,w2,h5,q3,q4⟩:∃ w1 w2,[w1,w2].Sublist v∧k3 l (d4 true l v) w1=true ∧
   k3 l (d4 true l v) w2=true:=by
  rcases m8 h2 with ⟨hc,_⟩|h
  · simp at hc
  · exact h
 have q1:w1∈v:=h5.subset (by simp);have q2:w2∈v:=h5.subset (by simp)
 have q0:w1.s≠w2.s:=by
  have u:w1≠w2:=by have:=hs.rep.nodup.sublist h5;simpa using this
  exact λ e=>u (hs.rep.inj q1 q2 e)
 have av:∀ a:ℕ,∃ p∈S,p≠a∧∃ i j,Lg NN m T i∧Lg NN m T j∧Uq NN true S p i∧Uq NN true S p j ∧
   p.testBit i≠p.testBit j:=by
  intro a
  by_cases h1:w1.s=a
  · obtain⟨i,j,li,lj,ui,uj,u⟩:=an hs.rep q2 rfl q4;exact⟨w2.s,hs.rep.mem.2 ⟨w2,q2,rfl⟩,λ e=>q0 (h1.trans e.symm),i,j,(X.lg _ li).1,(X.lg _ lj).1,ui,uj,u⟩
  · obtain⟨i,j,li,lj,ui,uj,u⟩:=an hs.rep q1 rfl q3;exact⟨w1.s,hs.rep.mem.2 ⟨w1,q1,rfl⟩,h1,i,j,(X.lg _ li).1,(X.lg _ lj).1,ui,uj,u⟩
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U) ->
   S1=insert (op d a b) U->a∈U->b∉U->False:=by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha n;have h7:=hb.1;have h9:op d a b∉insert a (insert b U):=λ h=>hb.fresh hl hm.2 (b6 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h9 (by simp[h]);have eS:insert a (insert b U)=insert b U:=B5 (by simp[ha]);have h3:=hb.min hl hm.2;have h6:=h3.size.1;rw[A1 hf] at h6;rw[eS,A1 n] at hx;have h0:(insert (op d a b) U).card+t=k0+1:=by rw[A1 hf];omega
  obtain⟨p,hp,h4,i,j,li,lj,ui,uj,u⟩:=av a;have vi:=i9 (A3 rfl) hl li hp (λ e=>absurd e h4) (λ_=>n) ui;have vj:=i9 (A3 rfl) hl lj hp (λ e=>absurd e h4) (λ_=>n) uj;have h8:=ky hl h3.2 h0 li lj (f3 (g:=op d a b) hp) vi vj;rw[n8 h7 ui vi,n8 h7 uj vj] at h8;exact u h8
 constructor
 · intro d a b S1 k0 hk' hb hl;by_contra hc;obtain⟨h7,U,e1,e2,_⟩:=id hb;have h9:op d a b∉S:=λ h=>hb.fresh hl (by rw[<-hk'];exact hm.2) (b6 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h9 (by rw[e1];simp[h]);have q7:=(hb.min hl (by rw[<-hk'];exact hm.2)).size.1;have q6:S1.card=U.card+1:=by rw[e2,A1 hf]
   by_cases ha:a∈U
   · by_cases n:b∈U
     · have:S=U:=by rw[e1,B5 n,B5 ha]
       rw[this] at hx;omega
     · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha n
   · by_cases n:b∈U
     · exact kb d b a S1 k0 hk' hb.symm hl U (by rw[e1,E4]) (by rw[e2,f8]) n ha
     · have:S.card=U.card+2:=by
        rw[e1,A1 (by simp[h7,ha]),A1 n]
       omega
 · rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc;obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm.2 (b6 _ _ (by simp[h]))
   have ha:a∈U:=by by_contra ha;rw[A1 hf,A1 ha] at hc;omega
   have eS:insert a U=U:=B5 ha;have h3:=hu.min hl hm.2;have h6:=h3.size.1;rw[A1 hf] at h6;rw[eS] at hx;have h0:(insert (a^^^m) U).card+t0=k0+1:=by rw[A1 hf];omega
   obtain⟨p,hp,h4,i,j,li,lj,ui,uj,u⟩:=av a;have vi:=ay li (λ e=>absurd e h4) hp ui;have vj:=ay lj (λ e=>absurd e h4) hp uj;simp only[h4,if_false] at vi vj;have mp:p∈insert (a^^^m) U:=by rw[eS] at hp;simp[hp]
   exact u (ky hl h3.2 h0 li lj mp vi vj)
omit X in
lemma qf (a b:BV):d8 a b=d8 b a:=by
 unfold d8;simp only[bR,nl]
 rw[G3 b.g1x a.g0x,G3 b.g1y a.g0y,G3 b.g0x a.g1x,G3 b.g0y a.g1y,
   G3 b.g1x a.g1x,G3 b.g1y a.g1y,G3 b.g0x a.g0x,G3 b.g0y a.g0y]
 cases Nat.beq (a.g1x&&&b.g0x) 0<;>cases Nat.beq (a.g1y&&&b.g0y) 0 <;>
 cases Nat.beq (a.g0x&&&b.g1x) 0<;>cases Nat.beq (a.g0y&&&b.g1y) 0<;>rfl
omit X in
lemma qs {f:BV}{m:Y BV}(h:∀ e∈m,d8 f e=false):s5 f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>change(@Bool.rec (λ_=>J) (s5 f m) true (d8 f e):J)=false;rw[bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
omit X in
lemma ce {f:BV}{m:Y BV}(h:s5 f m=true):∃ e∈m,d8 f e=true:=by
 induction m with
 | nil=>simp[s5] at h
 | cons e m ih =>
  change(@Bool.rec (λ_=>J) (s5 f m) true (d8 f e):J)=true at h
  cases h1:d8 f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
omit X in
lemma ed : ∀ {m:Y BV},m.Pairwise (λ p q=>d8 p q=false)->ia m=false
 | [],_=>rfl
 | f :: t,h=>by
  rw[D4] at h;change(@Bool.rec (λ_=>J) (ia t) true (s5 f t):J)=false;rw[bR,qs h.1,ed h.2];rfl
omit X in
lemma yz (F:W->BV)(f:BV)(t:Y W) : kp f (t.map F)=(t.filter (λ q=>d8 f (F q))).map F:=by
 induction t with
 | nil=>rfl
 | cons x t ih =>
  change(@Bool.rec (λ_=>Y BV) (kp f (t.map F)) (F x :: kp f (t.map F)) (d8 f (F x)):Y BV)=_;rw[D0]
  cases d8 f (F x)<;>simp[ih]
omit X in
lemma kj {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 1)(e:v.Pairwise (λ a b=>d8 (F a) (F b)=true->col a.s≠col b.s)):ia (v.map F)=false:=by
 refine ed ?_;rw[F6];refine e.imp_of_mem λ{a b} ha hb h=>?_
 cases hh:d8 (F a) (F b)
 · rfl
 · exfalso;have:=h hh;have:=d a ha;have:=d b hb;omega
omit X in
lemma km {d g:Y BV->J}{c:ℕ}(j:d []=false)(k:∀ a t,d (a :: t)=false∨d (a :: t)=@Bool.rec (λ_=>J) (d t) true (g (kp a t)))(hg:∀ {F:W->BV} {col:ℕ->ℕ} {v:Y W},(∀ w∈v,col w.s< c) -> v.Pairwise (λ a b=>d8 (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false){F:W->BV}{col:ℕ->ℕ}:∀ {v:Y W},(∀ w∈v,col w.s< c+1) -> v.Pairwise (λ a b=>d8 (F a) (F b)=true->col a.s≠col b.s) -> d (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact j
 | cons w t ih =>
  intro hc hp;rw[D4] at hp
  rcases k (F w) (t.map F) with h0|h1
  · exact h0
  · rw[C8,h1,bR,yz]
    have h:g ((t.filter (λ q=>d8 (F w) (F q))).map F)=false:=by
     let e:ℕ->ℕ:=λ x=>if col x< col w.s then col x else col x - 1;refine hg (col:=e) ?_ ?_
     · intro u hu;rw[D6] at hu;have h0:=hc w (by simp);have h1:=hc u (by simp[hu.1]);have h2:=hp.1 u hu.1 hu.2;dsimp only[e];split_ifs<;>omega
     · refine(hp.2.sublist F5).imp_of_mem λ{a b} ha hb hab hh=>?_;rw[D6] at ha hb;have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh;dsimp only[e];split_ifs<;>omega
    rw[h,B3];exact ih (λ u hu=>hc u (by simp[hu])) hp.2
omit X in
lemma wf {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 2)(e:v.Pairwise (λ a b=>d8 (F a) (F b)=true->col a.s≠col b.s)):af1 (v.map F)=false :=
 km (c:=1) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>kj h1 h2) d e
omit X in
lemma wg {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 3)(e:v.Pairwise (λ a b=>d8 (F a) (F b)=true->col a.s≠col b.s)):pz (v.map F)=false :=
 km (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>wf h1 h2) d e
omit X in
lemma cp {x y:Y BV}{e:BV}:e∈bv x y ↔ e∈x∨e∈y:=by
 induction x with
 | nil=>simp[bv]
 | cons a x ih=>change e∈a :: bv x y ↔ _;simp only[A8,ih,or_assoc]
def ki (F:W->BV)(r:List W)(col:ℕ->ℕ)(c:CmB):Prop := ∃ κ≤ 1,(∀ e∈c.a,∃ w∈r,F w=e∧col w.s=κ) ∧ ∀ e∈c.b,∃ w∈r,F w=e∧col w.s=1 - κ
omit X in
lemma zr {F:W->BV}{r:Y W}{col:ℕ->ℕ}{w:W}(q5:col w.s< 2)(h7:∀ w'∈r,d8 (F w) (F w')=true->col w.s≠col w'.s) : ∀ (cs:Y CmB) (S O:Y BV) (Q:Y CmB), (∀ c∈cs,ki F r col c)->(∀ c∈Q,ki F (w :: r) col c) -> (∀ e∈S,∃ u∈w :: r,F u=e∧col u.s=col w.s) -> (∀ e∈O,∃ u∈w :: r,F u=e∧col u.s=1 - col w.s) -> ∃ cs',(∀ c∈cs',ki F (w :: r) col c)∧∀ k,jd k (F w) cs S O Q=k cs':=by
 intro cs;induction cs with
 | nil =>
  intro S O Q _ hQ hS hO;refine⟨⟨S,O⟩ :: Q,λ c hc=>?_,λ k=>rfl⟩;simp only[A8] at hc
  rcases hc with rfl|hc
  · exact⟨col w.s,by omega,hS,hO⟩
  · exact hQ c hc
 | cons c cs ih =>
  intro S O Q hcs hQ hS hO;obtain⟨κ,hκ,h0,j⟩:=hcs c (by simp);have n:∀ c'∈cs,ki F r col c':=λ c' hc'=>hcs c' (by simp[hc'])
  have d:∀ k,jd k (F w) (c :: cs) S O Q =
    @Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (jd k (F w) cs S O (c :: Q)) (jd k (F w) cs (bv c.a S) (bv c.b O) Q) (s5 (F w) c.b))
     (@Bool.rec (λ_=>J) (jd k (F w) cs (bv c.b S) (bv c.a O) Q) false (s5 (F w) c.b))
     (s5 (F w) c.a):=λ_=>rfl
  cases h1:s5 (F w) c.a with
  | true =>
   obtain⟨ea,q1,q3⟩:=ce h1;obtain⟨ua,q2,rfl,h8⟩:=h0 ea q1;have q4:col w.s≠κ:=by rw[<-h8];exact h7 ua q2 q3
   cases h2:s5 (F w) c.b with
   | true =>
    obtain⟨eb,h4,h6⟩:=ce h2;obtain⟨ub,h5,rfl,t⟩:=j eb h4;have h9:col w.s≠1 - κ:=by rw[<-t];exact h7 ub h5 h6
    omega
   | false =>
    obtain⟨cs',z,v⟩:=ih (bv c.b S) (bv c.a O) Q n hQ
     (λ e he=>by
      rcases cp.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=j e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases cp.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=h0 e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
  | false =>
   cases h2:s5 (F w) c.b with
   | true =>
    obtain⟨eb,h4,h6⟩:=ce h2;obtain⟨ub,h5,rfl,t⟩:=j eb h4;have h9:col w.s≠1 - κ:=by rw[<-t];exact h7 ub h5 h6
    obtain⟨cs',z,v⟩:=ih (bv c.a S) (bv c.b O) Q n hQ
     (λ e he=>by
      rcases cp.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=h0 e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases cp.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=j e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
   | false =>
    have q0:ki F (w :: r) col c :=
     ⟨κ,hκ,λ e he=>by obtain⟨u,hu,h1',h2'⟩:=h0 e he;exact⟨u,by simp[hu],h1',h2'⟩,
      λ e he=>by obtain⟨u,hu,h1',h2'⟩:=j e he;exact⟨u,by simp[hu],h1',h2'⟩⟩
    obtain⟨cs',z,v⟩:=ih S O (c :: Q) n (λ c' hc'=>by simp at hc';rcases hc' with rfl|hc';exact q0;exact hQ c' hc') hS hO
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
omit X in
lemma lm {F:W->BV}{col:ℕ->ℕ}:∀ (v r:Y W) (cs:Y CmB), (∀ w∈v,col w.s< 2)->(∀ c∈cs,ki F r col c) -> (∀ w∈v,∀ w'∈r,d8 (F w) (F w')=true->col w.s≠col w'.s) -> v.Pairwise (λ a b=>d8 (F b) (F a)=true->col b.s≠col a.s) -> sf (v.map F) cs=true:=by
 intro v;induction v with
 | nil=>intros;rfl
 | cons w v ih =>
  intro r cs hc hcs hvr hpw;rw[D4] at hpw
  obtain⟨h,e,d⟩:=zr (F:=F) (r:=r) (col:=col) (w:=w) (hc w (by simp)) (hvr w (by simp))
   cs [F w] [] [] hcs (by simp) (by simp) (by simp)
  change jd (sf (v.map F)) (F w) cs [F w] [] []=true;rw[d]
  exact ih (w :: r) h (λ u hu=>hc u (by simp[hu])) e
   (λ u hu w' hw'=>by
    simp only[A8] at hw';rcases hw' with rfl|hw'
    · exact hpw.1 u hu
    · exact hvr u (by simp[hu]) w' hw') hpw.2
omit X in
lemma yi {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 2)(e:v.Pairwise (λ a b=>d8 (F a) (F b)=true->col a.s≠col b.s)) : sf (v.map F) []=true :=
 lm v [] [] d (by simp) (by simp) (e.imp λ h hh=>D2 (h (by rwa[qf])))
def i6 (o:Nat)(w:W):Bool:=!Nat.beq (Nat.land w.sp0 o) 0&&!Nat.beq (Nat.land w.spN o) 0
omit X in
lemma v5 (o:ℕ)(v:Y W):g0 o v=(v.filter (i6 o)).map (zv o):=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  change @Bool.rec (λ_=>Y BV)
   (@Bool.rec (λ_=>Y BV) (zv o w :: g0 o v) (g0 o v) (Nat.beq (Nat.land w.spN o) 0))
   (g0 o v) (Nat.beq (Nat.land w.sp0 o) 0)=_
  rw[ih,D0];unfold i6
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0<;>simp[h0,h1]
omit X in
lemma w4 {l:ℕ}{w:W}(h:SpOk l w)(i:ℕ) : w.sp0.testBit i=(l.testBit i&&w.s.testBit i&&!w.s.testBit (NN+i)):=by
 rw[h.es0,c8];simp only[b8,B3]
 cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
omit X in
lemma ae {l:ℕ}{w:W}(h:SpOk l w)(i:ℕ) : w.spN.testBit i=(l.testBit i&&!w.s.testBit i&&w.s.testBit (NN+i)):=by
 rw[h.esN,h.ep,h.eq];simp only[nl,nx,nsr,B6,A2,E0]
 cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
omit X in
lemma g6 {l i:ℕ}{v:Y W}{S:I ℕ}(k:ai v S){w:W}(n:w∈v)(h:SpOk l w)(j:(Nat.land w.sp0 (d4 true l v)).testBit i=true) : l.testBit i=true∧Uq NN true S w.s i∧w.s.testBit i=true∧w.s.testBit (NN+i)=false:=by
 simp only[nl,A2,w4 h,B2,E8] at j;obtain⟨⟨⟨d,e⟩,hs2⟩,hoi⟩:=j
 have hu:(Nat.land (sp true l w.s) (d4 true l v)).testBit i=true:=by simp only[nl,A2,c8,b8,B4,d,e,hs2,hoi];rfl
 obtain⟨_,uq⟩:=y4 k n hu;exact⟨d,uq,e,hs2⟩
omit X in
lemma g7 {l i:ℕ}{v:Y W}{S:I ℕ}(k:ai v S){w:W}(n:w∈v)(h:SpOk l w)(j:(Nat.land w.spN (d4 true l v)).testBit i=true) : l.testBit i=true∧Uq NN true S w.s i∧w.s.testBit i=false∧w.s.testBit (NN+i)=true:=by
 simp only[nl,A2,ae h,B2,E8] at j;obtain⟨⟨⟨d,e⟩,hs2⟩,hoi⟩:=j
 have hu:(Nat.land (sp true l w.s) (d4 true l v)).testBit i=true:=by simp only[nl,A2,c8,b8,B4,d,e,hs2,hoi];rfl
 obtain⟨_,uq⟩:=y4 k n hu;exact⟨d,uq,e,hs2⟩
omit X in
lemma x5 {l o:ℕ}{w:W}(e:SpOk l w):i6 o w=k3 l o w:=by
 have d:Nat.land (Nat.land (sp true l w.s) o) w.s=Nat.land w.sp0 o:=by
  apply A7;intro i;simp only[nl,A2,c8,w4 e,b8,B4]
  cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>cases o.testBit i<;>rfl
 have v:Nat.beq (Nat.land (Nat.land (sp true l w.s) o) w.s) (Nat.land (sp true l w.s) o)=Nat.beq (Nat.land w.spN o) 0:=by
  rw[d];cases h:Nat.beq (Nat.land w.spN o) 0 with
  | true =>
   have h0:w.spN&&&o=0:=A5 h;rw[J5];apply A7;intro i;have b:=congrArg (λ n=>n.testBit i) h0;simp only[A2,K0,ae e] at b;simp only[nl,A2,w4 e,c8,b8,B4]
   cases j:l.testBit i<;>cases k:w.s.testBit i<;>cases t:w.s.testBit (NN+i)<;>cases u:o.testBit i<;>simp_all
  | false =>
   apply E2.2;intro h1;have h2:=A5 h1
   have h0:w.spN&&&o=0:=by
    apply A7;intro i;have b:=congrArg (λ n=>n.testBit i) h2;simp only[nl,A2,w4 e,c8,b8,B4] at b;simp only[A2,K0,ae e]
    cases j:l.testBit i<;>cases k:w.s.testBit i<;>cases t:w.s.testBit (NN+i)<;>cases u:o.testBit i<;>simp_all
   rw[show Nat.land w.spN o=0 from h0,D9] at h;simp at h
 unfold i6 k3;dsimp only;rw[bR,bR,v,d]
 cases Nat.beq (Nat.land w.sp0 o) 0<;>cases Nat.beq (Nat.land w.spN o) 0<;>rfl
omit X in
lemma be (o:ℕ)(v:Y W):∀ k,f4 o v k=decide (k≤ (v.filter (i6 o)).length):=by
 induction v with
 | nil=>intro k;cases k<;>rfl
 | cons w v ih =>
  intro k
  change(@Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) (f4 o v (Nat.pred k)) true (Nat.beq k 1))
    (f4 o v k) (Nat.beq (Nat.land w.spN o) 0))
   (f4 o v k) (Nat.beq (Nat.land w.sp0 o) 0):J)=_
  rw[D0]
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0
  · have d:i6 o w=true:=by unfold i6;rw[h0,h1];rfl
    simp only[d,ite_true,G5]
    cases k with
    | zero=>change f4 o v 0=_;rw[ih 0];simp
    | succ k' =>
     cases k' with
     | zero=>rfl
     | succ k'' =>
      have e:Nat.beq (k''+2) 1=false:=by rfl
      change @Bool.rec (λ_=>J) (f4 o v (k''+1)) true (Nat.beq (k''+2) 1)=_;rw[e];simp only[ih];simp
  · have d:i6 o w=false:=by unfold i6;rw[h0,h1];rfl
    simp only[d,H3,ite_false];exact ih k
  · have d:i6 o w=false:=by unfold i6;rw[h0,h1];rfl
    simp only[d,H3,ite_false];exact ih k
  · have d:i6 o w=false:=by unfold i6;rw[h0,h1];rfl
    simp only[d,H3,ite_false];exact ih k
omit X in
lemma n6 {l o:ℕ}{v:Y W}(j:∀ w∈v,SpOk l w)(h:f4 o v 2=true):k8 l o v false=true:=by
 rw[be,G8] at h
 have e:∀ {u:Y W} {seen:J},(∀ w∈u,SpOk l w) ->
   (seen=true∧(u.filter (i6 o)).length ≥ 1∨(u.filter (i6 o)).length ≥ 2) ->
   k8 l o u seen=true:=by
  intro u;induction u with
  | nil=>intro seen _ hs;simp at hs
  | cons w u ih =>
   intro seen hu hs;have hw:=hu w (by simp);have d:∀ x∈u,SpOk l x:=λ x hx=>hu x (by simp[hx]);change(@Bool.rec (λ_=>J) (k8 l o u seen) (@Bool.rec (λ_=>J) (k8 l o u true) true seen) (k3 l o w):J)=true;rw[bR,bR,<-x5 hw];rw[D0] at hs
   cases hb:i6 o w with
   | false =>
    rw[hb] at hs;simp only[H3,ite_false,B3] at hs⊢
    exact ih d hs
   | true =>
    rw[hb] at hs;simp only[ite_true,B4,G5] at hs⊢
    cases seen with
    | true=>rfl
    | false =>
     simp only[B3];refine ih d (A3 ⟨rfl,?_⟩)
     rcases hs with ⟨hc,_⟩|h2;simp at hc;omega
 exact e j (A4 h)
lemma z7 {k t z:ℕ}{v:Y W}{S:I ℕ}(n:StOk P T l k t z v S){w:W}(u:w∈v)(hb:i6 (d4 true l v) w=true):Bad NN m T S w.s:=by
 unfold i6 at hb;simp only[B2,E8] at hb;have d:(Nat.land w.sp0 (d4 true l v))≠0:=λ e=>by rw[e,D9] at hb;simp at hb
 have h:(Nat.land w.spN (d4 true l v))≠0:=λ e=>by rw[e,D9] at hb;simp at hb
 obtain⟨i,hi⟩:=F2 d;obtain⟨j,hj⟩:=F2 h;obtain⟨li,ui,pi,_⟩:=g6 n.rep u (n.spok w u) hi;obtain⟨lj,uj,pj,_⟩:=g7 n.rep u (n.spok w u) hj;exact⟨i,j,(X.lg i li).1,(X.lg j lj).1,ui,uj,pi,pj⟩
lemma p9 {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(j:a∈v)(hb:b∈v){va vb:J}(h:((bif va then Nat.land a.sp0 (d4 true l v) else Nat.land a.spN (d4 true l v))+AA&&&HX) &&& ((bif vb then Nat.land b.sp0 (d4 true l v) else Nat.land b.spN (d4 true l v))+AA&&&HX)≠0) : ez NN m T S a.s b.s va vb:=by
 obtain⟨k0,e⟩:=F2 h;simp only[A2,B2] at e;rw[ae9] at e;obtain⟨s,n,rfl⟩:=y8 e.1.2
 have u:∀ i,(bif va then Nat.land a.sp0 (d4 true l v) else Nat.land a.spN (d4 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases va with
  | true=>exact(X.lg i (g6 d.rep j (d.spok a j) hi).1).2
  | false=>exact(X.lg i (g7 d.rep j (d.spok a j) hi).1).2
 have h0:∀ i,(bif vb then Nat.land b.sp0 (d4 true l v) else Nat.land b.spN (d4 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases vb with
  | true=>exact(X.lg i (g6 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (g7 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨i1,a1,a2,a3⟩:=d5 r4 u n e.1.1;obtain⟨i2,b1,b2,b3⟩:=d5 r4 h0 n e.2.1
 have qa:l.testBit i1=true∧Uq NN true S a.s i1∧a.s.testBit i1=va:=by
  cases va with
  | true=>obtain⟨l1,u1,p1,_⟩:=g6 d.rep j (d.spok a j) a3;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=g7 d.rep j (d.spok a j) a3;exact⟨l1,u1,p1⟩
 have qb:l.testBit i2=true∧Uq NN true S b.s i2∧b.s.testBit i2=vb:=by
  cases vb with
  | true=>obtain⟨l2,u2,p2,_⟩:=g6 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
  | false=>obtain⟨l2,u2,p2,_⟩:=g7 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
 refine A3 ⟨i1,i2,(X.lg i1 qa.1).1,(X.lg i2 qb.1).1,?_,qa.2.1,qb.2.1,qa.2.2,qb.2.2⟩;intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').1 _ _ ⟨s,n,a1,a2,b1,b2⟩ qa.1 qb.1
lemma q9 {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(j:a∈v)(hb:b∈v){va vb:J}(h:((bif va then Nat.land a.spN (d4 true l v) else Nat.land a.sp0 (d4 true l v))+AA&&&HY) &&& ((bif vb then Nat.land b.spN (d4 true l v) else Nat.land b.sp0 (d4 true l v))+AA&&&HY)≠0) : ez NN m T S a.s b.s va vb:=by
 obtain⟨k0,e⟩:=F2 h;simp only[A2,B2] at e;rw[af0] at e;obtain⟨s,n,rfl⟩:=y8 e.1.2
 have u:∀ i,(bif va then Nat.land a.spN (d4 true l v) else Nat.land a.sp0 (d4 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases va with
  | true=>exact(X.lg i (g7 d.rep j (d.spok a j) hi).1).2
  | false=>exact(X.lg i (g6 d.rep j (d.spok a j) hi).1).2
 have h0:∀ i,(bif vb then Nat.land b.spN (d4 true l v) else Nat.land b.sp0 (d4 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases vb with
  | true=>exact(X.lg i (g7 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (g6 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨j1,a1,a2,a3⟩:=d5 r5 u n e.1.1;obtain⟨j2,b1,b2,b3⟩:=d5 r5 h0 n e.2.1
 have qa:l.testBit j1=true∧Uq NN true S a.s j1∧a.s.testBit (NN+j1)=va:=by
  cases va with
  | true=>obtain⟨l1,u1,_,p1⟩:=g7 d.rep j (d.spok a j) a3;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,_,p1⟩:=g6 d.rep j (d.spok a j) a3;exact⟨l1,u1,p1⟩
 have qb:l.testBit j2=true∧Uq NN true S b.s j2∧b.s.testBit (NN+j2)=vb:=by
  cases vb with
  | true=>obtain⟨l2,u2,_,p2⟩:=g7 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
  | false=>obtain⟨l2,u2,_,p2⟩:=g6 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
 refine A4 ⟨j1,j2,(X.lg j1 qa.1).1,(X.lg j2 qb.1).1,?_,qa.2.1,qb.2.1,qa.2.2,qb.2.2⟩;intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').2 _ _ ⟨s,n,a1,a2,b1,b2⟩ qa.1 qb.1
omit X in
lemma qg {a b:BV}(d:d8 a b=true) : (a.g1x&&&b.g0x≠0∨a.g1y&&&b.g0y≠0∨a.g0x&&&b.g1x≠0∨a.g0y&&&b.g1y≠0) ∨ ((a.g1x&&&b.g1x≠0∨a.g1y&&&b.g1y≠0)∧(a.g0x&&&b.g0x≠0∨a.g0y&&&b.g0y≠0)):=by
 have bn:∀ x:ℕ,Nat.beq x 0=false->x≠0:=λ x h e=>by rw[e,D9] at h;simp at h
 unfold d8 at d;simp only[bR,nl] at d
 cases h1:Nat.beq (a.g1x&&&b.g0x) 0
 · exact A3 (A3 (bn _ h1))
 cases h2:Nat.beq (a.g1y&&&b.g0y) 0
 · exact A3 (A4 (A3 (bn _ h2)))
 cases h3:Nat.beq (a.g0x&&&b.g1x) 0
 · exact A3 (A4 (A4 (A3 (bn _ h3))))
 cases h4:Nat.beq (a.g0y&&&b.g1y) 0
 · exact A3 (A4 (A4 (A4 (bn _ h4))))
 rw[h1,h2,h3,h4] at d;simp only[B4] at d
 cases h5:Nat.beq (a.g1x&&&b.g1x) 0
 · rw[h5] at d;simp only[B3] at d
   cases h7:Nat.beq (a.g0x&&&b.g0x) 0
   · exact A4 ⟨A3 (bn _ h5),A3 (bn _ h7)⟩
   cases h8:Nat.beq (a.g0y&&&b.g0y) 0
   · exact A4 ⟨A3 (bn _ h5),A4 (bn _ h8)⟩
   rw[h7,h8] at d;simp at d
 · cases h6:Nat.beq (a.g1y&&&b.g1y) 0
   · rw[h5,h6] at d;simp only[B4,B3] at d
     cases h7:Nat.beq (a.g0x&&&b.g0x) 0
     · exact A4 ⟨A4 (bn _ h6),A3 (bn _ h7)⟩
     cases h8:Nat.beq (a.g0y&&&b.g0y) 0
     · exact A4 ⟨A4 (bn _ h6),A4 (bn _ h8)⟩
     rw[h7,h8] at d;simp at d
   · rw[h5,h6] at d;simp at d
lemma qe {k t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S){a b:W}(d:a∈v)(hb:b∈v)(j:d8 (zv (d4 true l v) a) (zv (d4 true l v) b)=true) : ld NN m T S a.s b.s:=by
 rcases qg j with (h|h|h|h)|⟨h1|h1,h2|h2⟩
 · exact A3 (p9 X e d hb (va:=true) (vb:=false) h)
 · exact A3 (q9 X e d hb (va:=true) (vb:=false) h)
 · exact A4 (A3 (p9 X e d hb (va:=false) (vb:=true) h))
 · exact A4 (A3 (q9 X e d hb (va:=false) (vb:=true) h))
 · exact A4 (A4 ⟨p9 X e d hb (va:=true) (vb:=true) h1,p9 X e d hb (va:=false) (vb:=false) h2⟩)
 · exact A4 (A4 ⟨p9 X e d hb (va:=true) (vb:=true) h1,q9 X e d hb (va:=false) (vb:=false) h2⟩)
 · exact A4 (A4 ⟨q9 X e d hb (va:=true) (vb:=true) h1,p9 X e d hb (va:=false) (vb:=false) h2⟩)
 · exact A4 (A4 ⟨q9 X e d hb (va:=true) (vb:=true) h1,q9 X e d hb (va:=false) (vb:=false) h2⟩)
lemma wm {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(e:a∈v)(hb:b∈v){pa pb:J}(u:p8 ((bif pa then Nat.land a.sp0 (d4 true l v) else Nat.land a.spN (d4 true l v))+AA) ((bif pb then Nat.land b.sp0 (d4 true l v) else Nat.land b.spN (d4 true l v))+AA)=true) : Ht NN m T true S a.s b.s:=by
 obtain⟨⟨s,h,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=cy u
 have j:∀ i,(bif pa then Nat.land a.sp0 (d4 true l v) else Nat.land a.spN (d4 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases pa with
  | true=>exact(X.lg i (g6 d.rep e (d.spok a e) hi).1).2
  | false=>exact(X.lg i (g7 d.rep e (d.spok a e) hi).1).2
 have n:∀ i,(bif pb then Nat.land b.sp0 (d4 true l v) else Nat.land b.spN (d4 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases pb with
  | true=>exact(X.lg i (g6 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (g7 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨i1,a1,a2,a3⟩:=d5 r4 j h x1;obtain⟨i2,b1,b2,b3⟩:=d5 r4 n h x2;obtain⟨j1,c1,c2,c3⟩:=d5 r5 j hs2 y1;obtain⟨j2,d1,d2,d3⟩:=d5 r5 n hs2 y2
 have qa:∀ {i},(bif pa then Nat.land a.sp0 (d4 true l v) else Nat.land a.spN (d4 true l v)).testBit i=true ->
   l.testBit i=true∧Uq NN true S a.s i∧a.s.testBit i=pa:=by
  intro i hi;cases pa with
  | true=>obtain⟨l1,u1,p1,_⟩:=g6 d.rep e (d.spok a e) hi;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=g7 d.rep e (d.spok a e) hi;exact⟨l1,u1,p1⟩
 have qb:∀ {i},(bif pb then Nat.land b.sp0 (d4 true l v) else Nat.land b.spN (d4 true l v)).testBit i=true ->
   l.testBit i=true∧Uq NN true S b.s i∧b.s.testBit i=pb:=by
  intro i hi;cases pb with
  | true=>obtain⟨l1,u1,p1,_⟩:=g6 d.rep hb (d.spok b hb) hi;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=g7 d.rep hb (d.spok b hb) hi;exact⟨l1,u1,p1⟩
 obtain⟨l1,u1,p1⟩:=qa a3;obtain⟨l2,u2,p2⟩:=qb b3;obtain⟨l3,u3,p3⟩:=qa c3;obtain⟨l4,u4,p4⟩:=qb d3;refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').1 _ _ ⟨s,h,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
omit X in
lemma sy (f e:ℕ):vp (m5 f) (m5 e)=p8 f e:=by
 have ex:(f&&&HX)&&&(e&&&HX)=(f&&&HX)&&&e:=by rw[<-C0,Nat.and_right_comm f HX e,C0,C2,Nat.and_right_comm]
 have ey:(f&&&HY)&&&(e&&&HY)=(f&&&e)&&&HY:=by rw[<-C0,Nat.and_right_comm f HY e,C0,C2]
 unfold vp m5 p8;simp only[nl];rw[ex,ey]
omit X in
lemma cz {f:ℕ}{m:Y ℕ}(h:∀ e∈m,p8 f e=false) : w7 (m5 f) (m.map m5)=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>change(@Bool.rec (λ_=>J) (w7 (m5 f) (m.map m5)) true (vp (m5 f) (m5 e)):J)=false;rw[bR,sy,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
omit X in
lemma au {l o:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : f4 o v 1=p7 l o v:=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  have hw:=e w (by simp);have d:∀ u∈v,SpOk l u:=λ u hu=>e u (by simp[hu]);have hb:i6 o w=k3 l o w:=x5 hw;rw[be,D0];change _=(@Bool.rec (λ_=>J) (p7 l o v) true (k3 l o w):J);rw[bR,<-hb]
  cases h:i6 o w
  · simp only[B3,H3,ite_false];rw[<-ih d,be]
  · simp only[B4,ite_true,G5,G8];omega
omit X in
lemma sd {o:ℕ}{v:Y W}{m:Y ℕ}(h:v.Pairwise (λ a b => ∀ pa pb:J,p8 ((bif pa then Nat.land a.sp0 o else Nat.land a.spN o)+AA) ((bif pb then Nat.land b.sp0 o else Nat.land b.spN o)+AA)=false))(n:∀ f∈m,∀ w∈v,∀ p:J,p8 ((bif p then Nat.land w.sp0 o else Nat.land w.spN o)+AA) f=false) : br o v (m.map m5)=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[D4] at h
  change(@Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (br o v (m5 (Nat.add (Nat.land w.spN o) AA) :: m5 (Nat.add (Nat.land w.sp0 o) AA) :: m.map m5)) true (w7 (m5 (Nat.add (Nat.land w.spN o) AA)) (m.map m5)))
     (br o v (m5 (Nat.add (Nat.land w.sp0 o) AA) :: m.map m5)) (Nat.beq (Nat.land w.spN o) 0))
    true (w7 (m5 (Nat.add (Nat.land w.sp0 o) AA)) (m.map m5)))
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) (br o v (m5 (Nat.add (Nat.land w.spN o) AA) :: m.map m5)) true (w7 (m5 (Nat.add (Nat.land w.spN o) AA)) (m.map m5)))
    (br o v (m.map m5)) (Nat.beq (Nat.land w.spN o) 0))
   (Nat.beq (Nat.land w.sp0 o) 0):J)=false
  have j:w7 (m5 (Nat.add (Nat.land w.sp0 o) AA)) (m.map m5)=false :=cz λ f hf=>n f hf w (by simp) true
  have k:w7 (m5 (Nat.add (Nat.land w.spN o) AA)) (m.map m5)=false :=cz λ f hf=>n f hf w (by simp) false
  have d:∀ (p0:J) (m':Y ℕ),
    (∀ f∈m',∀ u∈v,∀ p:J,p8 ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false) ->
    ∀ f∈((bif p0 then Nat.land w.sp0 o else Nat.land w.spN o)+AA) :: m',
    ∀ u∈v,∀ p:J,p8 ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false:=by
   intro p0 m' hm' f hf u hu p;simp only[A8] at hf
   rcases hf with rfl|hf
   · rw[r8];exact h.1 u hu p0 p
   · exact hm' f hf u hu p
  have e:∀ f∈m,∀ u∈v,∀ p:J,p8 ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false :=λ f hf u hu p=>n f hf u (by simp[hu]) p
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0
  · simp only[j,k];exact ih h.2 (d false _ (d true m e))
  · simp only[j];exact ih h.2 (d true m e)
  · simp only[k];exact ih h.2 (d false m e)
  · exact ih h.2 e
omit X in
lemma ae8 {i:ℕ}:∀ (xs:Y ℕ) (a b:ℕ),(yc xs a b).testBit i=false -> b.testBit i=false∧(∀ x∈xs,¬(a.testBit i=true∧x.testBit i=true)) ∧ xs.Pairwise (λ x y=>¬(x.testBit i=true∧y.testBit i=true)):=by
 intro xs;induction xs with
 | nil=>intro a b h;exact⟨h,by simp,by simp⟩
 | cons x xs ih =>
  intro a b h;change(yc xs (Nat.lor a x) (Nat.lor b (Nat.land a x))).testBit i=false at h;obtain⟨hb,ha,hp⟩:=ih _ _ h;simp only[no,nl,C9,A2,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at hb;refine⟨hb.1,λ y hy ⟨h1,h2⟩=>?_,D4.2 ⟨λ y hy ⟨h1,h2⟩=>ha y hy ⟨by simp[no,h1],h2⟩,hp⟩⟩;simp only[A8] at hy
  rcases hy with rfl|hy
  · rcases hb.2 with h3|h3<;>simp_all
  · exact ha y hy ⟨by simp[no,h1],h2⟩
omit X in
lemma yp {i:ℕ}:∀ xs:Y ℕ,(yn xs).testBit i=true ↔ ∃ x∈xs,x.testBit i=true:=by
 intro xs;induction xs with
 | nil=>simp[yn]
 | cons x xs ih=>change(Nat.lor x (yn xs)).testBit i=true ↔ _;simp[no,ih]
omit X in
def PP (π:ℕ->Bool)(w:W):Prop:=SpOk l w∧(∀ i,w.c.testBit i=true->(w.sp0|||w.spN).testBit i=true) ∧ ∀ i,l.testBit i=true->j9 NN (π w.s) w.s i=true->w.c.testBit i=true
omit X in
lemma PP.lb {π:ℕ->J}{w:W}(h:PP (l:=l) π w){i:ℕ}(hi:w.c.testBit i=true):l.testBit i=true:=by have:=h.2.1 i hi;simp only[C9,w4 h.1,ae h.1] at this;revert this;cases l.testBit i<;>simp
lemma uqA {π:ℕ->J}{S:I ℕ}{u:Y W}(t:ai u S)(j:∀ w∈u,PP (l:=l) π w)
  (hcov:∀ i,Lg NN m T i->∃ w∈S,j9 NN (π w) w i=true) {w:W} (hw:w∈u) {i:ℕ}
  (h:(Nat.land w.c (Nat.xor l (yc (u.map W.c) 0 0))).testBit i=true):l.testBit i=true∧gz NN π S w.s i:=by
 simp only[nl,nx,A2,B6,B2] at h;have hl:=(j w hw).lb h.1;have n:(yc (u.map W.c) 0 0).testBit i=false:=by simpa[hl] using h.2
 have k:=F6.1 (ae8 _ 0 0 n).2.2
 haveI:Std.Symm (λ x y:W=>¬(x.c.testBit i=true∧y.c.testBit i=true)):=⟨λ_ _ h h'=>h ⟨h'.2,h'.1⟩⟩
 have d:∀ {a},a∈u->a.s≠w.s->a.c.testBit i=true->False :=λ ha hab h1=>k.forall ha hw (λ e=>hab (congrArg W.s e)) ⟨h1,h.1⟩
 obtain⟨c,hc,hs⟩:=hcov i (X.lg i hl).1;obtain⟨w',hw',rfl⟩:=t.mem.1 hc;have e:w'.s=w.s:=by by_contra hne;exact d hw' hne ((j w' hw').2.2 i hl hs)
 refine⟨hl,by rw[<-e];exact hs,λ c' hc' hne=>?_⟩;obtain⟨w'',hw'',rfl⟩:=t.mem.1 hc';by_contra h3;rw[G2] at h3;exact d hw'' hne ((j w'' hw'').2.2 i hl h3)
omit X in
lemma dt {π:ℕ->J}{S:I ℕ}{w:W}{o:ℕ}(d:SpOk l w)(q:∀ i,(Nat.land w.c o).testBit i=true->gz NN π S w.s i){b:J}(h:Nat.beq (Nat.land (Nat.land w.c o) (bif b then w.sp0 else w.spN)) 0=false):π w.s=b:=by
 obtain⟨i,hi⟩:=F2 (Nat.ne_of_beq_eq_false h);simp only[nl,A2,B2] at hi;have h1:=x6 (q i (by simp[nl,A2,hi.1.1,hi.1.2])).1;have h2:=hi.2
 cases b<;>simp only[B4,B3,w4 d,ae d,B2] at h2<;>simp_all
lemma aj5 {π:ℕ->J}{S:I ℕ}{u:Y W}(k:ai u S)(j:∀ w∈u,PP (l:=l) π w)
  (hcov:∀ i,Lg NN m T i->∃ w∈S,j9 NN (π w) w i=true):∀ u0:Y W,(∀ w∈u0,w∈u) ->
  ∃ u',r0S (Nat.xor l (yc (u.map W.c) 0 0)) u0=some u'∧u'.map W.s=u0.map W.s∧∀ w∈u',PP (l:=l) π w:=by
 intro u0;induction u0 with
 | nil=>intro _;exact⟨[],rfl,rfl,by simp⟩
 | cons w u0 ih =>
  intro hsub;obtain⟨u',h1,h2,h3⟩:=ih λ x hx=>hsub x (by simp[hx]);have hw:=hsub w (by simp);have d:=j w hw;have q:=λ i hi=>(uqA X k j hcov hw (i:=i) hi).2;simp only[r0S] at h1⊢;rw[h1];dsimp only
  have sp:∀ x,PP (l:=l) π {w with c:=x} ↔ (∀ i,x.testBit i=true->(w.sp0|||w.spN).testBit i=true) ∧
    ∀ i,l.testBit i=true->j9 NN (π w.s) w.s i=true->x.testBit i=true :=
   λ x=>⟨λ h=>h.2,λ h=>⟨by cases d.1;constructor<;>assumption,h⟩⟩
  have fx:∀ b:J,π w.s=b->PP (l:=l) π {w with c:=bif b then w.sp0 else w.spN}:=by
   intro b hb;rw[sp];refine⟨λ i hi=>by cases b<;>simp_all[C9],λ i hl hs=>?_⟩
   rw[hb] at hs;revert hs
   cases b<;>simp[j9,w4 d.1,ae d.1,hl]
  cases h0:Nat.beq (Nat.land (Nat.land w.c (Nat.xor l (yc (u.map W.c) 0 0))) w.sp0) 0 <;>
   cases e:Nat.beq (Nat.land (Nat.land w.c (Nat.xor l (yc (u.map W.c) 0 0))) w.spN) 0
  · have:=(dt d.1 q (b:=true) h0).symm.trans (dt d.1 q (b:=false) e);simp at this
  · exact⟨_,rfl,by simp[h2],by simpa using ⟨fx true (dt d.1 q (b:=true) h0),h3⟩⟩
  · exact⟨_,rfl,by simp[h2],by simpa using ⟨fx false (dt d.1 q (b:=false) e),h3⟩⟩
  · exact⟨_,rfl,by simp[h2],by simpa using ⟨d,h3⟩⟩
lemma vq {k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){n u2:ℕ}(e:∀ i,n.testBit i=true->l.testBit i=true)(j:∀ i,u2.testBit i=true->l.testBit i=true)(hh:p8 (n+AA) (u2+AA)=true) : ∃ i1 i2 j1 j2,n.testBit i1=true∧u2.testBit i2=true∧n.testBit j1=true∧u2.testBit j2=true ∧ (∀ w∈S,w.testBit i1=w.testBit i2)∧∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):=by
 have hu:∀ {u:ℕ},(∀ i,u.testBit i=true->l.testBit i=true)->∀ i,u.testBit i=true->AA.testBit i=true :=λ h i hi=>(X.lg i (h i hi)).2
 obtain⟨⟨s,d,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=cy hh;obtain⟨i1,a1,a2,a3⟩:=d5 r4 (hu e) d x1;obtain⟨i2,b1,b2,b3⟩:=d5 r4 (hu j) d x2;obtain⟨j1,c1,c2,c3⟩:=d5 r5 (hu e) hs2 y1;obtain⟨j2,d1,d2,d3⟩:=d5 r5 (hu j) hs2 y2;refine⟨i1,i2,j1,j2,a3,b3,c3,d3,λ w hw=>?_,λ w hw=>?_⟩<;>obtain⟨w',hw',rfl⟩:=hs.rep.mem.1 hw
 · exact(hs.good w' hw').1 _ _ ⟨s,d,a1,a2,b1,b2⟩ (e _ a3) (j _ b3)
 · exact(hs.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ (e _ c3) (j _ d3)
omit X in
lemma rj {o:ℕ}{v:Y W}{m:Y ℕ}(d:v.Pairwise (λ a b=>p8 ((b.c&&&o)+AA) ((a.c&&&o)+AA)=false))(e:∀ f∈m,∀ w∈v,p8 f ((w.c&&&o)+AA)=false):ri o v m=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[D4] at d
  change @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (ri o v (Nat.add (Nat.land w.c o) AA :: m)) true
   (u8 (Nat.add (Nat.land w.c o) AA) m)) (ri o v m) (Nat.beq (Nat.land w.c o) 0)=false
  cases Nat.beq (Nat.land w.c o) 0
  · rw[cf (λ f hf=>by rw[r8];exact e f hf w (by simp))]
    exact ih d.2 (λ f hf u hu=>by
     simp only[A8] at hf
     rcases hf with rfl|hf
     · rw[r8];exact d.1 u hu
     · exact e f hf u (by simp[hu]))
  · exact ih d.2 (λ f hf u hu=>e f hf u (by simp[hu]))
omit X in
lemma ak0 {f:W->J}:∀ {u:Y W},(∀ w∈u,f w=false) -> @List.rec _ (λ_=>J) false (λ w _ ih=>@Bool.rec (λ_=>J) ih true (f w)) u=false
 | [],_=>rfl
 | w :: u,h=>by
  change @Bool.rec (λ_=>J) _ true (f w)=false;rw[h w (by simp)];exact ak0 (λ x hx=>h x (by simp[hx]))
omit X in
lemma jj {o i:ℕ}:∀ {u:Y W},(ti o u).testBit i=true -> ∃ w∈u,Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0=false∧(Nat.land w.c o).testBit i=true
 | [],h=>by simp[ti] at h
 | w :: u,h=>by
  change(@Bool.rec (λ_=>Nat) (Nat.lor (Nat.land w.c o) (ti o u)) (ti o u)
   (Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0)).testBit i=true at h
  cases hb:Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0<;>rw[hb] at h
  · simp only[no,C9,F8] at h
    rcases h with h|h
    · exact⟨w,by simp,hb,h⟩
    · obtain⟨x,hx,h'⟩:=jj h;exact⟨x,by simp[hx],h'⟩
  · obtain⟨x,hx,h'⟩:=jj h;exact⟨x,by simp[hx],h'⟩
lemma an0 {t k k' z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k)(hn:v.length+t=k+1)(q6:pos' t=true):r0G l t 4 (qu v)=false:=by
 have q5:=hm.size;have h6:=hs.rep.card;obtain⟨π,d,e,-,q0⟩:=la (N:=NN) hm.1 hm.2 (by have:=hm.1.pos;omega)
 have h5:∀ u:Y W,ai u S->(∀ w∈u,PP (l:=l) π w)->∀ last (kk:Y W->J),
   (∀ u',ai u' S->(∀ w∈u',PP (l:=l) π w)->kk u'=false)->r0F l t u last kk=false:=by
  intro u hr hp last kk hkk;have q:=λ{w} (hw:w∈u) {i} (hi:_)=>uqA X hr hp d hw (i:=i) hi
  have hc:Nat.beq (yn (u.map W.c)) l=true:=by
   rw[J5];apply A7;intro i;rw[Bool.eq_iff_iff,yp];refine⟨λ⟨x,hx,h⟩=>?_,λ h=>?_⟩
   · obtain⟨w,hw,rfl⟩:=B1.1 hx;exact(hp w hw).lb h
   · obtain⟨c,hc,hs⟩:=d i (X.lg i h).1;obtain⟨w,hw,rfl⟩:=hr.mem.1 hc;exact⟨w.c,C1 hw,(hp w hw).2.2 i h hs⟩
  obtain⟨u',h1,h2,h3⟩:=aj5 X hr hp d u (λ_ h=>h);have h8:ai u' S:=by unfold ai;rw[h2];exact hr
  have h7:=F6.1 hr.1
  have hR:ri (Nat.xor l (yc (u.map W.c) 0 0)) u []=false:=by
   refine rj (h7.imp_of_mem λ{a b} ha hb hab=>?_) (by simp);by_contra hh;rw[G2] at hh;obtain⟨i1,i2,j1,j2,e1,e2,e3,e4,r1,r2⟩:=vq X hs (λ i h=>(q hb h).1) (λ i h=>(q ha h).1) hh
   exact e (X.lg _ (q hb e1).1).1 (X.lg _ (q ha e2).1).1 (X.lg _ (q hb e3).1).1 (X.lg _ (q ha e4).1).1
    (hr.mem.2 ⟨b,hb,rfl⟩) (hr.mem.2 ⟨a,ha,rfl⟩) (D2 hab) r1 r2 (q hb e1).2 (q ha e2).2 (q hb e3).2 (q ha e4).2
  have hN:Nat.beq t 1=true->aj2 (Nat.xor l (yc (u.map W.c) 0 0)) u=false:=by
   intro h1t;unfold aj2;dsimp only
   cases q4:Nat.beq (ti (Nat.xor l (yc (u.map W.c) 0 0)) u) 0
   · refine ak0 (λ w hw=>?_);by_contra hcon;rw[G2,B2,E8] at hcon
     have hb:∀ {i},(ti (Nat.xor l (yc (u.map W.c) 0 0)) u).testBit i=true->∃ x∈u,π x.s=false∧(l.testBit i=true∧gz NN π S x.s i):=by intro i h;obtain⟨x,hx,hn,hi⟩:=jj h;exact⟨x,hx,dt (hp x hx).1 (λ j hj=>(q hx hj).2) (b:=false) hn,q hx hi⟩
     obtain⟨i1,i2,j1,j2,e1,e2,e3,e4,r1,r2⟩:=vq X hs (λ i h=>let ⟨_,_,_,h'⟩:=hb h;h'.1) (λ i h=>(q hw h).1) hcon.2;obtain⟨x1,q2,p1,l1,u1⟩:=hb e1;obtain⟨x2,q3,p2,l2,u2⟩:=hb e3
     exact q0 (A5 h1t) (X.lg _ (q hw e2).1).1 (X.lg _ l1).1 (X.lg _ (q hw e4).1).1 (X.lg _ l2).1 (hr.mem.2 ⟨w,hw,rfl⟩)
      (hr.mem.2 ⟨x1,q2,rfl⟩) (hr.mem.2 ⟨x2,q3,rfl⟩) (dt (hp w hw).1 (λ j hj=>(q hw hj).2) (b:=true) hcon.1) p1 p2
      (λ x hx=>(r1 x hx).symm) (λ x hx=>(r2 x hx).symm) (q hw e2).2 u1 (q hw e4).2 u2
   · rfl
  unfold r0F;rw[ad8];dsimp only;rw[hc,h1];dsimp only;rw[hkk u' h8 h3,hR]
  cases h:Nat.beq t 1
  · cases (last||Nat.beq (xj u') (xj u))<;>rfl
  · rw[hN h];cases (last||Nat.beq (xj u') (xj u))<;>rfl
 have h4:∀ w∈qu v,PP (l:=l) π w:=by
  intro w hw;rw[vr] at hw;obtain⟨w0,q1,rfl⟩:=B1.1 hw;have h0:=hs.spok w0 q1;refine⟨by cases h0;constructor<;>assumption,λ i h=>h,λ i hl hsp=>?_⟩
  have:=i0 hsp;dsimp only at this⊢
  simp only[b8,B4] at this;rw[no,C9,w4 h0,ae h0,hl];revert this
  cases w0.s.testBit i<;>cases w0.s.testBit (NN+i)<;>simp
 have h9:ai (qu v) S:=by unfold ai;rw[vr,J1];exact hs.rep
 have kG:∀ n u,ai u S->(∀ w∈u,PP (l:=l) π w)->r0G l t n u=false:=by
  intro n;induction n with
  | zero=>intro u hr hp;exact h5 u hr hp true _ (λ_ _ _=>rfl)
  | succ n ih=>intro u hr hp;exact h5 u hr hp false _ ih
 exact kG 4 _ h9 h4
lemma m9 {k k' t z:ℕ}{v:Y W}{S:I ℕ}(u:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k) : ∃ y,(∀ F:ℕ->J,fv t l (k+1 - t) v F=F y)∧(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):=by
 have hsz:=hm.size;have hcard:=u.rep.card;let d:=pos' t;let o:=d4 d l v;let v':=v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0));let F0:W->ℕ:=λ w=>eh d l o w;have n:v'.Sublist v:=F5
 have q6:∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k'+1∧(∀ a∈S,f a≤ x) ∧
   v'.Pairwise (λ a b=>p8 (F0 a) (F0 b)=true->f a.s≠f b.s):=by
  obtain⟨x,f,q1,q2,q3⟩:=py (N:=NN) (e:=d) hm.1 hm.2 (by
   rcases K6 t with h|h;exact A4 h;exact A3 (by simp[d,pos',h]))
  have a4:v.Pairwise (λ a b=>a.s≠b.s):=F6.1 u.rep.1;refine⟨x,f,q1,q2,(a4.sublist n).imp_of_mem λ{a b} ha hb hab hh=>?_⟩;exact q3 a.s (u.rep.mem.2 ⟨a,n.subset ha,rfl⟩) b.s (u.rep.mem.2 ⟨b,n.subset hb,rfl⟩) hab (zh X u (n.subset ha) (n.subset hb) hh)
 let o1:=d4 true l v;let vb:=v.filter (i6 o1);let FB:W->BV:=zv o1;have h0:vb.Sublist v:=F5
 have q5:t=1->∃ (x:ℕ) (f:ℕ->ℕ),S.card+x=k'∧(∀ w∈vb,f w.s< x) ∧
   vb.Pairwise (λ a b=>d8 (FB a) (FB b)=true->f a.s≠f b.s):=by
  rintro rfl;obtain⟨x,f,q1,q2,q3⟩:=ag3 (N:=NN) hm.1 hm.2;have a4:v.Pairwise (λ a b=>a.s≠b.s):=F6.1 u.rep.1;refine⟨x,f,q1,λ w hw=>?_,(a4.sublist h0).imp_of_mem λ{a b} ha hb hab hc=>?_⟩
  · have z2:=h0.subset hw;have hwb:i6 o1 w=true:=(D6.1 hw).2;exact q2 w.s (u.rep.mem.2 ⟨w,z2,rfl⟩) (z7 X u z2 hwb)
  · have u3:=h0.subset ha;have u4:=h0.subset hb
    exact q3 a.s (u.rep.mem.2 ⟨a,u3,rfl⟩) b.s (u.rep.mem.2 ⟨b,u4,rfl⟩) hab
     (z7 X u u3 (D6.1 ha).2) (z7 X u u4 (D6.1 hb).2)
     (qe X u u3 u4 hc)
 have e:∀ F:ℕ->J,fv t l (k+1 - t) v F =
   bif Nat.beq v.length (k+1 - t) then (bif pos' t then (bif (f4 o v 1||r0G l t 4 (qu v)) then false else F 0) else (bif cl (pos' t) o v [] then false else F 0)) else
   (bif Nat.beq (v.length+1) (k+1 - t) then
    (bif Nat.beq t 1 then
     ((λ bs=>@List.rec _ (λ_=>J) (jx true o v F)
      (λ_ t1 _=>@List.rec _ (λ_=>J)
       (bif br o v [] then false else F 0)
       (λ_ _ _=>bif ia bs then false else (bif br o v [] then false else F 1)) t1) bs) (g0 o v))
    else jx d o v F) else
   (bif Nat.beq (v.length+2) (k+1 - t) then
    (bif Nat.ble 3 v.length then
     (bif (bif Nat.beq t 1 then (bif f4 o v 3 then (bif sf (g0 o v) [] then false else true) else false) else false) then false else
      (bif Nat.ble 4 v.length then (bif yk (v'.map F0) then false else F 0) else F 0))
    else F 0) else
   (bif Nat.beq (v.length+3) (k+1 - t) then
    (bif Nat.ble 4 v.length then
     (bif (bif Nat.beq t 1 then (bif f4 o v 4 then pz (g0 o v) else false) else false) then false else
      (bif Nat.ble 5 v.length then (bif yl (v'.map F0) then false else F 0) else F 0))
    else F 0) else
   (bif Nat.beq (v.length+4) (k+1 - t) then (bif Nat.ble 6 v.length then (bif ab5 (v'.map F0) then false else F 0) else F 0) else F 0)))):=by
  intro F;have y1:pos t=pos' t:=by cases t<;>simp[pos,pos']
  unfold fv;rw[y1,j7 X u hm hk];unfold ap4;simp only[y1,wb u.spok,ei u.spok,n7,bR];rfl
 cases h1:Nat.beq v.length (k+1 - t) with
 | true =>
  have h1':=A5 h1;have hr:=ae5 X u hm hk (by omega)
  have hb:pos' t=true->(f4 o v 1||r0G l t 4 (qu v))=false:=λ q4=>by
   have q:f4 o v 1=false:=by rw[au u.spok];exact lh X u hm hk (by omega) q4
   rw[q,an0 X u hm hk (by omega) q4];rfl
  exact⟨0,λ F=>by rw[e,h1,hr];cases q4:pos' t;rfl;rw[hb q4];rfl,A3 rfl⟩
 | false =>
  cases h2:Nat.beq (v.length+1) (k+1 - t) with
  | true =>
   have h2':=A5 h2
   have q7:∃ y,(∀ F:ℕ->J,jx d o v F=F y) ∧
     (y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):=by
    have a1:∀ F:ℕ->J,jx d o v F =
      (bif dl (v'.map F0) then (bif (pos' t&&f4 o v 2) then F 1 else F 0) else
       (λ r=>bif Nat.beq r 0 then false else bif Nat.beq r 1 then (bif (pos' t&&f4 o v 2) then F 1 else F 0) else F 1) (pv (v'.map F0) [])):=by
     intro F;unfold jx;simp only[ei u.spok,bR];rfl
    cases h9:dl (v'.map F0) with
    | true =>
     cases hg:(pos' t&&f4 o v 2) with
     | false=>exact⟨0,λ F=>by rw[a1,h9,hg];rfl,A3 rfl⟩
     | true =>
      obtain⟨q4,u2⟩:pos' t=true∧f4 o v 2=true:=by simpa using hg
      exact⟨1,λ F=>by rw[a1,h9,hg];rfl,A4 ⟨rfl,by omega,dp X u hm (by omega) q4 (n6 u.spok u2)⟩⟩
    | false =>
     obtain⟨x,f,q1,q2,q3⟩:=q6
     have b0:v'.Pairwise (λ a b=>p8 (F0 b) (F0 a)=true->f b.s≠f a.s) :=q3.imp λ h hh=>D2 (h (by rwa[r8]))
     have x8:(v'++[]).Nodup:=by simpa using u.rep.nodup.sublist n
     obtain⟨cs,v1,h8⟩:=sg (F0:=F0) (col:=f) v' [] [] (λ w hw=>by have:=q2 w.s (u.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega)
      ⟨[],List.Forall₂.nil,List.nodup_nil,by simp⟩ x8 (by simp) b0
     cases g1:l6 cs false with
     | true =>
      cases hg:(pos' t&&f4 o v 2) with
      | false=>exact⟨0,λ F=>by rw[a1,h9,h8,g1,hg];rfl,A3 rfl⟩
      | true =>
       obtain⟨q4,u2⟩:pos' t=true∧f4 o v 2=true:=by simpa using hg
       exact⟨1,λ F=>by rw[a1,h9,h8,g1,hg];rfl,A4 ⟨rfl,by omega,dp X u hm (by omega) q4 (n6 u.spok u2)⟩⟩
     | false =>
      refine⟨1,λ F=>by rw[a1,h9,h8,g1];rfl,A4 ⟨rfl,by omega,zy hm (by omega) λ a ha=>?_⟩⟩
      obtain⟨wa,z1,rfl⟩:=u.rep.mem.1 ha;obtain⟨ws,hcw,v4,y2⟩:=v1;obtain⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=fm cs ws false wa hcw v4 y2 (by simp) g1;have c3:p∈v:=n.subset (by simpa using hp);have c4:q∈v:=n.subset (by simpa using hq)
      exact⟨p.s,q.s,u.rep.mem.2 ⟨p,c3,rfl⟩,u.rep.mem.2 ⟨q,c4,rfl⟩,
       λ eq=>hpq (u.rep.inj c3 c4 eq),λ eq=>hpw (u.rep.inj c3 z1 eq),
       λ eq=>hqw (u.rep.inj c4 z1 eq),zh X u c3 c4 hh⟩
   cases h7:Nat.beq t 1 with
   | false =>obtain⟨y,c1,hy⟩:=q7;exact⟨y,λ F=>by rw[e,h1,h2,h7];exact c1 F,hy⟩
   | true =>
    have h6:t=1:=A5 h7;have v2:d=true:=by dsimp only[d];rw[h6];rfl
    have q0:o=o1:=by dsimp only[o,o1];rw[v2]
    have c2:g0 o v=vb.map FB:=by rw[q0,v5]
    cases q8:vb with
    | nil =>obtain⟨y,c1,hy⟩:=q7;rw[v2] at c1;exact⟨y,λ F=>by rw[e,h1,h2,h7,c2,q8];exact c1 F,hy⟩
    | cons w0 wr =>
     have z0:w0∈vb:=by rw[q8];simp
     have c0:w0∈v:=h0.subset z0;have a2:Bad NN m T S w0.s:=z7 X u c0 (D6.1 z0).2
     have v3:S.card+1=k':=by
      by_contra hne;have g2:S.card+t=k'+1:=by omega
      obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=a2;have u0:=ky hm.1 hm.2 g2 li lj (u.rep.mem.2 ⟨w0,c0,rfl⟩) ui uj;rw[pi,pj] at u0;simp at u0
     have u1:br o v []=false:=by
      rw[q0];have a4:v.Pairwise (λ a b=>a.s≠b.s):=F6.1 u.rep.1;refine sd (m:=[]) ?_ (by simp);refine a4.imp_of_mem λ{a b} ha hb hab pa pb=>?_;by_contra hh;rw[G2] at hh;subst h6
      exact xz hm.1 hm.2 v3 (u.rep.mem.2 ⟨w0,c0,rfl⟩) a2
       (u.rep.mem.2 ⟨a,ha,rfl⟩) (u.rep.mem.2 ⟨b,hb,rfl⟩) hab (wm X u ha hb hh)
     cases wr with
     | nil =>exact⟨0,λ F=>by rw[e,h1,h2,h7,c2,q8];simp[u1],A3 rfl⟩
     | cons w1 wr' =>
      obtain⟨x,f,q1,q2,q3⟩:=q5 h6
      have z3:ia (g0 o v)=false:=by rw[q0,v5];exact kj (col:=f) (λ w hw=>by have:=q2 w hw;omega) q3
      have hb2:f4 o v 2=true:=by rw[q0,be,G8];change 2≤ vb.length;rw[q8];simp
      have x1:k8 l (d4 (pos' t) l v) v false=true :=n6 u.spok hb2
      exact⟨1,λ F=>by rw[e,h1,h2,h7];dsimp only;rw[c2,q8];simp only[C8];rw[<-C8,<-C8,<-q8,<-c2,z3,u1];rfl,
       A4 ⟨rfl,by omega,dp X u hm (by omega) v2 x1⟩⟩
  | false =>
   cases h3:Nat.beq (v.length+2) (k+1 - t) with
   | true =>
    have h3':=A5 h3;obtain⟨x,f,q1,q2,q3⟩:=q6;have a3:yk (v'.map F0)=false:=qc (col:=f) (λ w hw=>by have:=q2 w.s (u.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
    have w2:(bif Nat.beq t 1 then (bif f4 o v 3 then (bif sf (g0 o v) [] then false else true) else false) else false)=false:=by
     cases h7:Nat.beq t 1 with
     | false=>rfl
     | true =>
      have h6:=A5 h7;have q0:o=o1:=by dsimp only[o,o1,d];rw[h6];rfl
      obtain⟨xB,fB,b1,b2,b3⟩:=q5 h6
      have h8:sf (g0 o v) []=true:=by rw[q0,v5];exact yi (col:=fB) (λ w hw=>by have:=b2 w hw;omega) b3
      simp[h8]
    exact⟨0,λ F=>by rw[e,h1,h2,h3,w2];cases Nat.ble 3 v.length<;>cases Nat.ble 4 v.length<;>simp[a3],A3 rfl⟩
   | false =>
    cases h4:Nat.beq (v.length+3) (k+1 - t) with
    | true =>
     have h4':=A5 h4;obtain⟨x,f,q1,q2,q3⟩:=q6;have a3:yl (v'.map F0)=false:=qd (col:=f) (λ w hw=>by have:=q2 w.s (u.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
     have x0:(bif Nat.beq t 1 then (bif f4 o v 4 then pz (g0 o v) else false) else false)=false:=by
      cases h7:Nat.beq t 1 with
      | false=>rfl
      | true =>
       have h6:=A5 h7;have q0:o=o1:=by dsimp only[o,o1,d];rw[h6];rfl
       obtain⟨xB,fB,b1,b2,b3⟩:=q5 h6
       have x2:pz (g0 o v)=false:=by rw[q0,v5];exact wg (col:=fB) (λ w hw=>by have:=b2 w hw;omega) b3
       simp[x2]
     exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,x0];cases Nat.ble 4 v.length<;>cases Nat.ble 5 v.length<;>simp[a3],A3 rfl⟩
    | false =>
     cases h5:Nat.beq (v.length+4) (k+1 - t) with
     | true =>
      have h5':=A5 h5;obtain⟨x,f,q1,q2,q3⟩:=q6;have a3:ab5 (v'.map F0)=false:=ym (col:=f) (λ w hw=>by have:=q2 w.s (u.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
      exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,h5];cases Nat.ble 6 v.length<;>simp[a3],A3 rfl⟩
     | false=>exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,h5];rfl,A3 rfl⟩
lemma ak7 {t k k' z:ℕ}{v:Y W}{S:I ℕ}{b:J}(u:StOk P T l k t z v S)(n:Live R m T k' t S)(h:cv (pos' t) l v b=false):b=false:=by
 have e:Nat.beq (cov (pos' t) l v) l=true:=by
  rw[J5];apply A7;intro i
  cases d:l.testBit i with
  | false =>by_contra hc;obtain⟨w,_,hw⟩:=(m4 _ _ _ _).1 (by simpa using hc);rw[c8,d] at hw;simp at hw
  | true =>rw[m4];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i d;obtain⟨w,hw,j⟩:=n.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=u.rep.mem.1 hw;exact⟨w',hw',by rw[c8,d,j];rfl⟩
 simp only[cv,bR,e,cond_true] at h
 cases hp:pos' t<;>rw[hp] at h<;>simpa using h
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma d9 {nr:ℕ}{f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{a c:W}{j:J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(a4:S'.card≤ e)(hb:Bi R j a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(hp:f6 n e (u9 nr f m g e (Nat.pred n) z v) a c (Nat.beq (kn d j l (d4 d l v) a c) 0) (Nat.beq (kn d j l (d4 d l v) c a) 0) (f5 j a c).s (f5 j a c).p (f5 j a c).q (f5 j a c).a (f5 j a c).b=false) : ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=b5 nr j a c∨w∈v:=by
 subst hd hn;have a1:=hb.min hl hm.2;have a3:=hl.pos;have q6:=hb.fresh hl hm.2;have q5:∀ w∈v,w.s≠(b5 nr j a c).s:=λ w hw e=>q6 (by rw[<-m6 nr,<-e];exact b6 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩));have q0:(f5 j a c).s≠0:=λ e=>q6 (by rw[<-s6,e];simp[C]);have q3:(f5 j a c).s≠m:=λ e=>q6 (by rw[<-s6,e];simp[C]);obtain⟨r0,a2,h7⟩:=ja (b5 nr j a c) v q5;obtain⟨s1,s2,s3,s4⟩:=xi q5 a2 hs.rep.1 ha hc hb.1;generalize hoa:Nat.beq (kn (pos' t) j l (d4 (pos' t) l v) a c) 0=da at hp;generalize hoc:Nat.beq (kn (pos' t) j l (d4 (pos' t) l v) c a) 0=dc at hp
 have q4:∀ {x y:W},(∀ i,(Nat.land (sp (pos' t) l x.s) (d4 (pos' t) l v)).testBit i=true->bif j then y.s.testBit (NN+i)=false else y.s.testBit i=true) ->
   kn (pos' t) j l (d4 (pos' t) l v) x y=0:=by
  intro x y hu;unfold kn;generalize Nat.land (sp (pos' t) l x.s) (d4 (pos' t) l v)=u at *
  cases j
  · simp only[B3,nl,nx] at hu⊢;apply A7;intro i;have:=hu i;rw[B6,A2];cases h1:u.testBit i<;>simp_all
  · simp only[B4,nl,nsr] at hu⊢;apply A7;intro i;have:=hu i;rw[A2,E0];cases h1:u.testBit i<;>simp_all
 have fa:a.s∉S'->da=true:=λ h=>by rw[<-hoa,q4 λ i hi=>vg X hs.rep hb hl ha h hi];rfl
 have fc:c.s∉S'->dc=true:=λ h=>by rw[<-hoc,q4 λ i hi=>vg X hs.rep hb.symm hl hc h hi];rfl
 have b1:2≤ v.length:=by
  rw[<-hs.rep.card];have:({a.s,c.s}:I ℕ)⊆S:=by intro x hx;simp at hx;rcases hx with rfl|rfl;exacts [hb.sub.1,hb.sub.2.1]
  have h2:=H5 this;rwa[Finset.card_pair hb.1] at h2
 have b0:Nat.pred v.length+1=v.length:=by simp[Nat.pred_eq_sub_one];omega
 have h8:∀ {ka kc:J} {r:Y W},ka=decide (a.s∈S')->kc=decide (c.s∈S')->Shape (b5 nr j a c) a c v ka kc r ->
   r.length=S'.card∧StOk P T l k t (z+(a.c&&&c.c) - (f5 j a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
   ∀ w∈r,w=b5 nr j a c∨w∈v:=by
  intro ka kc r h1 h2 h3;have:=(pu X hs hm hk hb hl ha hc h1 h2 h3).1;exact⟨this.rep.card.symm,this,λ w hw=>h3.mem hw⟩
 have q8:∀ {z':ℕ} {r:Y W} {mk:(Y W->J)->J},(∀ h,mk h=h r)->StOk P T l k t z' r S'->(∀ w∈r,w=b5 nr j a c∨w∈v) ->
   c7 f g mk z'=false->∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=b5 nr j a c∨w∈v :=
  λ{z' r mk} h1 h2 h3 h4=>⟨z',r,j8 X h1 h2 a1 hk h4,h2,h3⟩
 by_cases q1:a.s∈S'<;>by_cases q2:c.s∈S'
 · obtain⟨c1,c3,c4⟩:=h8 (by simp[q1]) (by simp[q2]) s4;have h0:=s4.len;simp at h0;have h6:=(pu X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s4).2;have q7:Nat.beq (Nat.land (z+(a.c&&&c.c) - (f5 j a c).c - a.c) g) g=true:=by simpa using h6 false true (λ_=>rfl) (λ h=>by simp at h)
   have h5:=z9 (v8 hp (λ h=>by omega) (λ h=>by omega)) q0 q3 (h6 da dc (λ_=>rfl) (λ_=>rfl)) h7
   exact q8 (λ_=>rfl) c3 c4 ((z8 h5).2.2.2 (by omega) q7)
 · obtain⟨c1,c3,c4⟩:=h8 (by simp[q1]) (by simp[q2]) s2;have h0:=s2.len;simp only[B4,B3] at h0;have h6:=(pu X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s2).2;have q7:Nat.beq (Nat.land (z+(a.c&&&c.c) - (f5 j a c).c - a.c) g) g=true:=by simpa using h6 false true (λ_=>rfl) (λ h=>by simp at h)
   have h5:=z9 (v8 hp (λ h=>by omega) (λ h=>A4 (fc q2))) q0 q3 (h6 da dc (λ_=>rfl) (λ h=>by rw[fc q2] at h;simp at h)) h7
   have h9:=(z8 h5).2.1 (fc q2) (by omega) q7;rw[nc] at h9;exact⟨_,_,h9,by simpa using c3,c4⟩
 · obtain⟨c1,c3,c4⟩:=h8 (by simp[q1]) (by simp[q2]) s3;have h0:=s3.len;simp only[B4,B3] at h0;have h6:=(pu X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s3).2;have h5:=z9 (v8 hp (λ h=>by omega) (λ h=>A3 (fa q1))) q0 q3 (h6 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ_=>rfl)) h7
   exact q8 (λ h=>nc _ _ h) (by simpa using c3) c4 ((z8 h5).2.2.1 (fa q1) (by omega))
 · obtain⟨c1,c3,c4⟩:=h8 (by simp[q1]) (by simp[q2]) s1;have h0:=s1.len;simp only[B3] at h0;have h6:=(pu X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s1).2;have h5:=z9 (v8 hp (λ h=>⟨fa q1,fc q2⟩) (λ h=>A3 (fa q1))) q0 q3 (h6 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ h=>by rw[fc q2] at h;simp at h)) h7
   have h9:=(z8 h5).1 (fa q1) (fc q2);rw[ap3] at h9;exact⟨_,_,h9,by simpa using c3,c4⟩
lemma ix {f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{a c:W}{h:J}(u:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(j:S'.card≤ e)(hb:Bi R h a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(hp:m7 (f6 n e (mid f m g e (Nat.pred n) z v)) (t8 d l (d4 d l v) a) (t8 d l (d4 d l v) c)=false) : ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=f5 h a c∨w∈v :=
 d9 X (nr:=0) u hm hk hd hn j hb hl ha hc (k5 (u.spok a ha) (u.spok c hc) hp h)
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma vz {k k' t z:ℕ}{v r:Y W}{S S':I ℕ}{a:W}{ka:J}(hs:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(a3:ka=decide (a.s∈S'))(d:bif ka then r.Perm (g5 l m a :: v) else (a :: r).Perm (g5 l m a :: v)) : StOk P T l k t (z - (bif ka then a.c else 0)) r S':=by
 obtain⟨b,h4,h9,hz⟩:=hs.bud;have a4:=ap X hs.rep hs.wok h9 hm (by omega);have b3:=hb.fresh hl hm.2;have a2:a.s^^^m∉S:=λ h=>b3 (b6 _ _ (by simpa using h));have wa:=hs.wok a ha;have b2:a.s∈S:=hb.sub.1
 have wo:WOk P (g5 l m a):=by
  refine⟨wa.pb,wa.pa,by rw[Nat.or_comm];exact wa.ec,λ j hj h=>?_,λ j hj h=>?_⟩
  · change(a.s^^^m)&&&_=_;rw[az (X.hP j hj).1,wa.cb j hj h];simp
  · change(a.s^^^m)&&&_=_;rw[az (X.hP j hj).1,wa.ca j hj h];simp
 have b1:((g5 l m a :: v).map W.s).Nodup:=by simp only[C8,D8];refine⟨λ hm=>a2 ?_,hs.rep.1⟩;rw[<-hs.rep.2];simpa[g5] using hm
 have h6:∀ x,x∈(g5 l m a :: v).map W.s ↔ x=a.s^^^m∨x∈S:=λ x=>by
  rw[<-hs.rep.2];simp[g5]
 have h3:∀ x,x∈S' ↔ x=a.s^^^m∨(x∈S∧(x=a.s->ka=true)):=by
  intro x;obtain⟨U,e1,e2⟩:=hb;rw[e2,A6];constructor
  · rintro (h|h)
    · exact A3 h
    · refine A4 ⟨by rw[e1];simp[h],?_⟩;rintro rfl;rw[a3,e2];simp[h]
  · rintro (h|⟨h,f1⟩)
    · exact A3 h
    · rw[e1] at h;simp only[A6] at h
      rcases h with h|h
      · have:=f1 h;rw[a3,G8,e2,A6] at this;rw[h];exact this
      · exact A4 h
 have c0:a.s≠a.s^^^m:=λ e=>a2 (e ▸ b2)
 have h7:ai r S':=by
  cases n:ka with
  | true =>rw[n] at d h3;have hn:=(d.map W.s).nodup_iff.2 b1;refine⟨hn,J6 λ x=>?_⟩;rw[G1,(d.map W.s).mem_iff,h6,h3];simp
  | false =>
   rw[n] at d h3;have hn:=(d.map W.s).nodup_iff.2 b1;simp only[C8,D8] at hn;refine⟨hn.2,J6 λ x=>?_⟩;have hx:=(d.map W.s).mem_iff (a:=x);rw[h6] at hx;simp only[C8,A8] at hx;rw[G1,h3];constructor
   · intro h1
     rcases hx.1 (A4 h1) with e|e
     · exact A3 e
     · exact A4 ⟨e,λ e=>absurd (e ▸ h1) hn.1⟩
   · rintro (e|⟨e,f1⟩)
     · exact(hx.2 (A3 e)).resolve_left λ e'=>c0 (e'.symm.trans e)
     · exact(hx.2 (A4 e)).resolve_left λ e'=>by simpa using f1 e'
 have h0:∀ w∈r,w=g5 l m a∨w∈v:=by
  intro w hw
  have:w∈g5 l m a :: v:=by
   cases n:ka<;>rw[n] at d
   · exact List.Perm.subset d (by simp[hw])
   · exact List.Perm.subset d hw
  simpa using this
 have a1:∀ j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:=by
  intro j;have ef:fl (g5 l m a) j=fl a j:=rfl
  cases n:ka<;>rw[n] at d
  · have:=n0 d j;simp only[l8,ef] at this;simp;omega
  · have:=n0 d j;simp only[l8,ef] at this;simp;omega
 have h8:∀ w∈r,WOk P w:=λ w hw=>(h0 w hw).elim (λ e=>e ▸ wo) (hs.wok w)
 have q0:∀ w∈r,bk l w.s:=λ w hw=>by
  rcases h0 w hw with rfl|h
  · have hg:=hs.good a ha;refine⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
    · change(a.s^^^m).testBit i=(a.s^^^m).testBit j;rw[B6,B6,hg.1 i j h h1 h2,(X.lg i h1).1.1,(X.lg j h2).1.1]
    · change(a.s^^^m).testBit (NN+i)=(a.s^^^m).testBit (NN+j);rw[B6,B6,hg.2 i j h h1 h2,(X.lg i h1).1.2.1,(X.lg j h2).1.2.1]
  · exact hs.good w h
 let b':ℕ->ℕ:=b
 have h5:Cl P T k t b' S':=by
  intro j hj q u hu hq hsol
  by_cases q7:a.c.testBit (5*j)=true
  · exact h9 j hj q u (by omega) (by dsimp[b'] at hq;omega)
     (hb.stepKill (X.hP j hj).1 (wa.cst hj q7) hsol)
  · exact h9 j hj (q+1) (u+1) (by omega) (by dsimp[b'] at hq;omega)
     (hb.stepIm (X.hP j hj).1 hsol)
 have b0:=ap X h7 h8 h5 (hb.min hl hm.2) hk
 have q8:∀ w∈r,SpOk l w:=λ w hw=>by
  rcases h0 w hw with rfl|hw;exact xf (λ i hi=>⟨(X.lg i hi).1.1,(X.lg i hi).1.2.1⟩) (hs.spok a ha);exact hs.spok w hw
 refine⟨h7,h8,q0,q8,b',λ j hj=>?_,h5,?_⟩
 · have:=h4 j hj;simp only[b'];omega
 · have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):=by
    cases ka
    · simp[pk]
    · exact iw wa
   have c1:∀ j,(bif ka then fl a j else 0)≤ 1:=λ j=>by cases ka<;>simp[v6]
   rw[ea,hz];rw[ad]
   · refine i8 λ j hj=>?_;have q1:=a4 j hj;have q2:=b0 j hj;have q3:=ab6 ha hs.rep.1 j;have q4:=h4 j hj;have q5:=a1 j;have q6:=v6 a j;simp only[b'] at q2⊢
     cases ka<;>simp at q5⊢<;>omega
   · intro j hj;have:=a4 j hj;have:=c1 j;omega
end sound
lemma tm {f:ℕ->ℕ->Y W->J}{l m g e n z q:ℕ}{v r:Y W}(h:qz f l m g e n z q v r=false){a:W}(d:a∈r)(j:a.s+1≠q):kd (g5 l m a) v (λ v => (bif (bif Nat.ble n e then c7 (f (a.s^^^m)) g (du a.s v) z else false) then true else (bif Nat.ble (n+1) e then c7 (f (a.s^^^m)) g (λ h=>h v) (z - a.c) else false)))=false:=by
 induction r with
 | nil=>simp at d
 | cons w r ih =>
  change(@Bool.rec (λ_=>J) (qz f l m g e n z q v r) true (@Bool.rec (λ_=>J)
   (st (Nat.xor w.s m) (λ s=>st z (λ z=>kd ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (λ v =>
    @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false
     (c7 (f s) g (λ h=>h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
     (@Bool.rec (λ_=>J) false (c7 (f s) g (du w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)):J)=false at h
  rw[bR,bR] at h;simp only[p5,bR] at h;simp only[A8] at d
  rcases d with rfl|d
  · rw[E2.2 λ h=>j (A5 h),B3] at h
    cases hh:kd (g5 l m a) v (λ v =>
     (bif (bif Nat.ble n e then c7 (f (a.s^^^m)) g (du a.s v) z else false) then true else
     (bif Nat.ble (n+1) e then c7 (f (a.s^^^m)) g (λ h=>h v) (z - a.c) else false))) with
    | false=>rfl
    | true =>
     have h:(bif kd (g5 l m a) v (λ v =>
      (bif (bif Nat.ble n e then c7 (f (a.s^^^m)) g (du a.s v) z else false) then true else
      (bif Nat.ble (n+1) e then c7 (f (a.s^^^m)) g (λ h=>h v) (z - a.c) else false))) then true
      else qz f l m g e n z q v r)=false:=h
     rw[hh] at h;simp at h
  · refine ih ?_ d;revert h
    cases qz f l m g e n z q v r<;>simp
lemma kg {f:ℕ->ℕ->Y W->J}{l m g e n z q d k:ℕ}{v r:Y W}(h:ac f l m g e n z q d k v r=false){a:W}(u:a∈r)(hq:a.s+1≠q)(t:Nat.beq (Nat.land a.spN d) d=true) : (Nat.ble n e=true->Nat.beq (Nat.land a.sp0 k) 0=true -> kd (g5 l m a) v (λ v'=>c7 (f (a.s^^^m)) g (du a.s v') z)=false) ∧ (Nat.ble (n+1) e=true->Nat.beq (Nat.land (z - a.c) g) g=true -> kd (g5 l m a) v (λ v'=>c7 (f (a.s^^^m)) g (λ h=>h v') (z - a.c))=false):=by
 induction r with
 | nil=>simp at u
 | cons w r ih =>
  change(@Bool.rec (λ_=>J) (ac f l m g e n z q d k v r) true
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) false
     ((λ okRm=>(λ okKp =>
      @Bool.rec (λ_=>J) false
       (st (Nat.xor w.s m) (λ s=>st z (λ z =>
        kd ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (λ v' =>
         @Bool.rec (λ_=>J)
          (@Bool.rec (λ_=>J) false (c7 (f s) g (λ h=>h v') (Nat.sub z w.c)) okKp)
          true
          (@Bool.rec (λ_=>J) false (c7 (f s) g (du w.s v') z) okRm)))))
       (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land (Nat.sub z w.c) g) g) okKp) true okRm))
      (Nat.ble (Nat.succ n) e))
      (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land w.sp0 k) 0) (Nat.ble n e)))
     (Nat.beq (Nat.land w.spN d) d))
    false (Nat.beq (Nat.succ w.s) q)):J)=false at h
  rw[bR] at h;simp only[A8] at u
  rcases u with rfl|u
  · have h4:Nat.beq (Nat.succ a.s) q=false:=E2.2 λ e=>hq (A5 e)
    have h1:(@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) false
      ((λ okRm=>(λ okKp =>
       @Bool.rec (λ_=>J) false
        (st (Nat.xor a.s m) (λ s=>st z (λ z =>
         kd ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v' =>
          @Bool.rec (λ_=>J)
           (@Bool.rec (λ_=>J) false (c7 (f s) g (λ h=>h v') (Nat.sub z a.c)) okKp)
           true
           (@Bool.rec (λ_=>J) false (c7 (f s) g (du a.s v') z) okRm)))))
        (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land (Nat.sub z a.c) g) g) okKp) true okRm))
       (Nat.ble (Nat.succ n) e))
       (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e)))
      (Nat.beq (Nat.land a.spN d) d))
     false (Nat.beq (Nat.succ a.s) q):J)=false:=by revert h;cases ac f l m g e n z q d k v r<;>simp
    rw[h4] at h1;dsimp only at h1;rw[t] at h1;dsimp only at h1;constructor
    · intro hne hrm;rw[hne] at h1;dsimp only at h1;rw[hrm] at h1;dsimp only[p5] at h1;by_contra hc
      have j:=qv (P2:=λ v'=>@Bool.rec (λ_=>J)
       (@Bool.rec (λ_=>J) false (c7 (f (a.s^^^m)) g (λ h=>h v') (z - a.c)) (Nat.ble (Nat.succ n) e))
       true (c7 (f (a.s^^^m)) g (du a.s v') z))
       (λ v' hv'=>by rw[bR,hv',B4]) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (j.symm.trans h1)
    · intro hkp hgd;have h2:Nat.ble (Nat.succ n) e=true:=hkp;have h0:Nat.beq (Nat.land (Nat.sub z a.c) g) g=true:=hgd;rw[h2] at h1;dsimp only at h1;rw[h0] at h1
      have h3:@Bool.rec (λ_=>J) true true (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e))=true:=by cases @Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e)<;>rfl
      rw[h3] at h1;dsimp only[p5] at h1;by_contra hc
      have j:=qv (P2:=λ v'=>@Bool.rec (λ_=>J)
       (c7 (f (a.s^^^m)) g (λ h=>h v') (z - a.c)) true
       (@Bool.rec (λ_=>J) false (c7 (f (a.s^^^m)) g (du a.s v') z)
        (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e))))
       (λ v' hv'=>by
        rw[hv']
        cases @Bool.rec (λ_=>J) false (c7 (f (a.s^^^m)) g (du a.s v') z)
         (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e))<;>rfl) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (j.symm.trans h1)
  · refine ih ?_ u;revert h;cases ac f l m g e n z q d k v r<;>simp
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma tn {f:ℕ->ℕ->Y W->J}{e n z q t k k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(hs:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hn:n=v.length)(q0:S'.card≤ e)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hq:a.s+1≠q){rr:Y W}(h4:a∈rr)(hp:qz f l m g e n z q v rr=false):∃ z' r,f (a.s^^^m) z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=g5 l m a∨w∈v:=by
 subst hn;have h1:=hb.min hl hm.2;have h8:=hb.fresh hl hm.2
 have h2:∀ w∈v,w.s≠(g5 l m a).s:=λ w hw e=>h8 (by
  change a.s^^^m∈_;have:w.s=a.s^^^m:=e
  rw[<-this];exact b6 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain⟨r0,j,h5⟩:=ja (g5 l m a) v h2;have h:=tm hp h4 hq;rw[h5] at h;have q2:r0.length=v.length+1:=by rw[j.length_eq];simp
 have h9:(r0.map W.s).Nodup:=by refine(j.map W.s).nodup_iff.2 ?_;simp only[C8,D8,B1,not_exists,not_and];exact⟨λ w hw=>h2 w hw,hs.rep.1⟩
 have h7:a∈r0:=j.symm.subset (by simp[ha]);have h0:∀ w∈r0,w=g5 l m a∨w∈v:=λ w hw=>by simpa using j.subset hw
 by_cases q1:a.s∈S'
 · have d:=vz X hs hm hk hb hl ha (ka:=true) (by simp[q1]) j;have hc:=d.rep.card;have h3:Nat.ble (v.length+1) e=true:=B9 (by omega);rw[h3] at h
   have h:c7 (f (a.s^^^m)) g (λ h=>h r0) (z - a.c)=false:=by
    revert h;simp only[B4]
    cases c7 (f (a.s^^^m)) g (λ h=>h r0) (z - a.c)<;>simp
   exact⟨_,_,j8 X (λ h=>rfl) d h1 hk h,d,h0⟩
 · have u:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (g5 l m a :: v):=by
    rw[ga];exact(i7 h9 h7).trans j
   have d:=vz X hs hm hk hb hl ha (ka:=false) (by simp[q1]) u;simp only[B3,Nat.sub_zero] at d;have hc:=d.rep.card;have h6:=u.length_eq;simp only[G5] at h6;have h3:Nat.ble v.length e=true:=B9 (by omega);rw[h3] at h
   have h:c7 (f (a.s^^^m)) g (du a.s r0) z=false:=by
    revert h;simp only[B4]
    cases c7 (f (a.s^^^m)) g (du a.s r0) z<;>simp
   exact⟨_,_,j8 X (nc _ _) d h1 hk h,d,λ w hw=>h0 w (A9 hw)⟩
lemma aw {f:ℕ->ℕ->Y W->J}{e n z q t k k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(hs:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hn:n=v.length)(h8:S'.card≤ e)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hq:a.s+1≠q)(hp:bp (pos' t) l f m g e n z q v=false) : ∃ z' r,f (a.s^^^m) z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=g5 l m a∨w∈v:=by
 cases t with
 | succ t0 =>obtain⟨z',r,hf,d,j⟩:=tn X hs hm hk hn h8 hb hl ha hq ha hp;exact⟨z',r,ak7 X d hl hf,d,j⟩
 | zero =>
  subst hn;change ra f l m g e v.length z q v=false at hp;unfold ra at hp;rw[ke hs.spok] at hp;have h0:=hb.min hl hm.2;have q0:=hb.fresh hl hm.2
  have h3:∀ w∈v,w.s≠(g5 l m a).s:=λ w hw e=>q0 (by
   change a.s^^^m∈_;have:w.s=a.s^^^m:=e
   rw[<-this];exact b6 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
  obtain⟨r0,u,h2⟩:=ja (g5 l m a) v h3;have h4:=kh (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl;obtain⟨h7,h6⟩:=kg hp ha hq h4;have q4:r0.length=v.length+1:=by rw[u.length_eq];simp
  have q3:(r0.map W.s).Nodup:=by refine(u.map W.s).nodup_iff.2 ?_;simp only[C8,D8,B1,not_exists,not_and];exact⟨λ w hw=>h3 w hw,hs.rep.1⟩
  have h9:a∈r0:=u.symm.subset (by simp[ha]);have j:∀ w∈r0,w=g5 l m a∨w∈v:=λ w hw=>by simpa using u.subset hw
  by_cases q1:a.s∈S'
  · have d:=vz X hs hm hk hb hl ha (ka:=true) (by simp[q1]) u;have hc:=d.rep.card;have q2:Nat.beq (Nat.land (z - a.c) g) g=true:=qq X d h0 hk;have h:=h6 (B9 (by omega)) q2;rw[h2] at h;exact⟨_,_,j8 X (λ h=>rfl) d h0 hk h,d,j⟩
  · have h1:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (g5 l m a :: v):=by
     rw[ga];exact(i7 q3 h9).trans u
    have d:=vz X hs hm hk hb hl ha (ka:=false) (by simp[q1]) h1;simp only[B3,Nat.sub_zero] at d;have hc:=d.rep.card;have h5:=h1.length_eq;simp only[G5] at h5;have h:=h7 (B9 (by omega)) (rb (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl ha q1);rw[h2] at h;exact⟨_,_,j8 X (nc _ _) d h0 hk h,d,λ w hw=>j w (A9 hw)⟩
end sound
lemma StOk.frz {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S):StOk P T l k t z (frz v) S:=by obtain⟨b,h1,h2,h3⟩:=d.bud;refine⟨vm d.rep,vn d.wok,qn d.good,qp d.spok,b,h1,h2,?_⟩;rw[h3];exact i8 λ j _=>by rw[vk]
lemma c5 (w:W):(a6 w).s=w.s:=by unfold a6;cases Nat.beq w.r 2<;>rfl
lemma y9 (w:W):(a6 w).a=w.a:=by unfold a6;cases Nat.beq w.r 2<;>rfl
lemma z4 (w:W):(a6 w).b=w.b:=by unfold a6;cases Nat.beq w.r 2<;>rfl
lemma lr (w:W):(a6 w).c=w.c:=by unfold a6;cases Nat.beq w.r 2<;>rfl
lemma bb (w:W):(a6 w).p=w.p:=by unfold a6;cases Nat.beq w.r 2<;>rfl
lemma bc (w:W):(a6 w).q=w.q:=by unfold a6;cases Nat.beq w.r 2<;>rfl
lemma wi (w:W):(a6 w).sp0=w.sp0:=by unfold a6;cases Nat.beq w.r 2<;>rfl
lemma wj (w:W):(a6 w).spN=w.spN:=by unfold a6;cases Nat.beq w.r 2<;>rfl
lemma wh (w:W):(a6 w).r≠2:=by
 unfold a6;cases h:Nat.beq w.r 2 with
 | true=>simp
 | false=>exact λ e=>by rw[e,D9] at h;simp at h
lemma ac1 (w:W):(a6 w).r=0∨(a6 w).r=w.r:=by unfold a6;cases Nat.beq w.r 2<;>simp
lemma fy (v:Y W):k6 v=v.map a6:=by induction v with|nil=>rfl|cons w t ih=>change a6 w :: k6 t=_;rw[ih];rfl
lemma ar {v:Y W}{w:W}(e:w∈k6 v):∃ w0∈v,w=a6 w0:=by rw[fy,B1] at e;obtain⟨w0,d,rfl⟩:=e;exact⟨w0,d,rfl⟩
lemma bx (v:Y W):(k6 v).map W.s=v.map W.s:=by rw[fy,J1];exact List.map_congr_left λ w _=>c5 w
lemma yv (v:Y W):(k6 v).length=v.length:=by have:=congrArg List.length (bx v);simpa using this
lemma yu (v:Y W)(j:ℕ):cnt (k6 v) j=cnt v j:=by
 induction v with
 | nil=>rfl
 | cons w t ih=>change fl (a6 w) j+cnt (k6 t) j=fl w j+cnt t j;simp only[fl,lr,ih]
lemma r7 (d:J)(l:ℕ)(v:Y W):d4 d l (k6 v)=d4 d l v:=by
 have e:∀ a b,s8 d l (k6 v) a b=s8 d l v a b:=by
  induction v with
  | nil=>intro a b;rfl
  | cons w t ih =>intro a b;change s8 d l (k6 t) (Nat.lor a (sp d l (a6 w).s)) (Nat.lor b (Nat.land a (sp d l (a6 w).s)))=_;rw[c5,ih];rfl
 unfold d4 lc;exact congrArg (Nat.xor l) (e 0 0)
lemma StOk.dem2_ok {P:Y ℕ}{T l k t z:ℕ}{v:Y W}{S:I ℕ}(u:StOk P T l k t z v S) : StOk P T l k t z (k6 v) S:=by
 have h1:ai (k6 v) S:=⟨by rw[bx];exact u.rep.1,by rw[bx];exact u.rep.2⟩
 have h2:∀ w∈k6 v,WOk P w:=λ w hw=>by
  obtain⟨w0,d,rfl⟩:=ar hw;have h0:=u.wok w0 d
  exact⟨by rw[y9];exact h0.pa,by rw[z4];exact h0.pb,by rw[lr,y9,z4];exact h0.ec,
   λ j hj h=>by rw[c5];exact h0.ca j hj (by rwa[y9] at h),
   λ j hj h=>by rw[c5];exact h0.cb j hj (by rwa[z4] at h)⟩
 have e:∀ w∈k6 v,bk l w.s:=λ w hw=>by
  obtain⟨w0,d,rfl⟩:=ar hw;rw[c5];exact u.good w0 d
 have n:∀ w∈k6 v,SpOk l w:=λ w hw=>by
  obtain⟨w0,d,rfl⟩:=ar hw;have h0:=u.spok w0 d
  exact⟨by rw[bb,c5];exact h0.ep,by rw[bc,c5];exact h0.eq,
   by rw[wi,c5];exact h0.es0,by rw[wj,bc,bb];exact h0.esN⟩
 obtain⟨b,h3,h4,h5⟩:=u.bud;refine⟨h1,h2,e,n,b,h3,h4,?_⟩;rw[h5];exact i8 λ j _=>by rw[yu]
lemma w8 {v:Y W}(h:∀ w∈v,w.r≠2):el v=0:=by
 induction v with
 | nil=>rfl
 | cons w t ih =>change @Bool.rec (λ_=>Nat) (el t) w.s (Nat.beq w.r 2)=0;have d:Nat.beq w.r 2=false:=kl (h w (by simp));rw[d];exact ih (λ u hu=>h u (by simp[hu]))
lemma zt {v:Y W}{d:ℕ}(h:∀ w∈v,w.r=2->w.s=d):el v≤ d:=by
 induction v with
 | nil=>simp[el]
 | cons w t ih =>
  change @Bool.rec (λ_=>Nat) (el t) w.s (Nat.beq w.r 2)≤ d
  cases h2:Nat.beq w.r 2 with
  | true=>simp only[h w (by simp) (A5 h2),le_rfl]
  | false=>exact ih (λ u hu=>h u (by simp[hu]))
lemma td {nr:ℕ}{f:ℕ->Y W->J}{m g e n z:ℕ}{j:Y W}{a c:W}{d h:J}{s p q x y:ℕ} : u9 nr f m g e n z j (a6 a) (a6 c) d h s p q x y=u9 nr f m g e n z j a c d h s p q x y:=by unfold u9;simp only[lr,c5]
lemma l5 {nr n e:ℕ}{f:ℕ->Y W->J}{m g j z:ℕ}{k:Y W}{a c:W}{d h:J}{s p q x y:ℕ} : f6 n e (u9 nr f m g e j z k) (a6 a) (a6 c) d h s p q x y = f6 n e (u9 nr f m g e j z k) a c d h s p q x y:=by
 unfold f6
 cases b1:Nat.ble n e<;>cases b2:Nat.ble (Nat.succ n) e<;>simp only[b1,b2,B3,B4,f0,f1,f2,bR,td]
lemma zu {d:ℕ}{f:ℕ->Y W->J}{m g e n z:ℕ}{v:Y W}{a c:W}{j k:J}{s p q x y:ℕ}(t:d< s) : qx d f m g e n z v a c j k s p q x y=u9 2 f m g e n z v a c j k s p q x y:=by
 have hb:Nat.ble s d=false:=E2.2 λ h=>by have:=G9 h;omega
 unfold qx;rw[hb]
lemma er {d n e:ℕ}{f:ℕ->Y W->J}{m g u z:ℕ}{v:Y W}{a c:W}{k t:J}{s p q x y:ℕ}(j:d< s)(h:f6 n e (qx d f m g e u z v) a c k t s p q x y=false) : f6 n e (u9 2 f m g e u z v) a c k t s p q x y=false:=by
 unfold f6 at h⊢
 cases b1:Nat.ble n e<;>cases b2:Nat.ble (Nat.succ n) e<;>simp only[b1,b2,B3,B4,f0,f1,f2,bR,zu j] at h⊢<;>exact h
lemma zz (f:ℕ->Y W->J)(d:J)(l m g e n z:ℕ)(v:Y W)(h:∀ w∈v,SpOk l w)(go:(V_meta_97174__k15.X->V_meta_97174__k15.X->J)->Y V_meta_97174__k15.X->J) : kt f d l m g e n z v go=go (m7 (f6 n e (u9 2 f m g e (Nat.pred n) z v))) (v.map (t8 d l (d4 d l v))):=by
 rw[<-jg h];unfold kt f6
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma xe (f:ℕ->Y W->J)(d:J)(l m g e n z:ℕ)(v:Y W)(h:∀ w∈v,SpOk l w) : ck f d l m g e n z v = bf (m7 (f6 n e (u9 2 f m g e (Nat.pred n) z (k6 v)))) (m7 (f6 n e (qx (el v) f m g e (Nat.pred n) z (k6 v)))) (v.map (t8 d l (d4 d l v))):=by
 rw[<-jg h];unfold ck f6
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma es {hf t:V_meta_97174__k15.X->V_meta_97174__k15.X->J}:∀ (xs z0 z3:Y V_meta_97174__k15.X), @List.rec _ (λ_=>Y V_meta_97174__k15.X->Y V_meta_97174__k15.X->J) (λ_ _=>false) (λ a r ih z0 z3 => @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (ih z0 (a :: z3)) true (l7 (t a) z0)) (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (ih (a :: z0) z3) true (l7 (t a) z3)) true (l7 (t a) z0)) (Nat.beq a.w.r 0)) (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (ih z0 z3) true (l7 (hf a) z3)) true (l7 (hf a) z0)) true (l7 (hf a) r)) (Nat.beq a.w.r 2)) xs z0 z3=false -> (∀ a∈xs,a.w.r=2->∀ c∈z0,hf a c=false) ∧ (∀ a∈xs,a.w.r=2->∀ c∈z3,hf a c=false) ∧ (∀ a∈xs,a.w.r=0->∀ c∈z0,t a c=false) ∧ (∀ a∈xs,a.w.r=0->∀ c∈z3,t a c=false) ∧ (∀ a∈xs,a.w.r≠2->a.w.r≠0->∀ c∈z0,t a c=false) ∧ (∀ a∈xs,∀ c∈xs,a≠c->(a.w.r=2∨c.w.r=2)->hf a c=false∨hf c a=false) ∧ (∀ a∈xs,∀ c∈xs,a≠c->a.w.r≠2->c.w.r≠2->(a.w.r=0∨c.w.r=0)->t a c=false∨t c a=false):=by
 intro xs;induction xs with
 | nil=>intro z0 z3 _;exact⟨by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩
 | cons u r ih =>
  intro z0 z3 hp;change @Bool.rec (λ_=>J) _ _ (Nat.beq u.w.r 2)=false at hp
  cases z:Nat.beq u.w.r 2 with
  | true =>
   have h1:u.w.r=2:=A5 z;rw[z] at hp;dsimp only at hp
   cases h0:l7 (hf u) r with
   | true=>rw[h0] at hp;simp at hp
   | false =>
    rw[h0] at hp;dsimp only at hp
    cases j:l7 (hf u) z0 with
    | true=>rw[j] at hp;simp at hp
    | false =>
     rw[j] at hp;dsimp only at hp
     cases n:l7 (hf u) z3 with
     | true=>rw[n] at hp;simp at hp
     | false =>
      rw[n] at hp;dsimp only at hp;obtain⟨q1,q2,q3,q4,q5,q6,q7⟩:=ih z0 z3 hp;refine⟨λ a ha ha2 c hc=>?_,λ a ha ha2 c hc=>?_,λ a ha d c hc=>?_,λ a ha d c hc=>?_,λ a ha ha2 d c hc=>?_,λ a ha c hc hne hr=>?_,λ a ha c hc hne ha2 hc2 hr=>?_⟩
      · simp only[A8] at ha;rcases ha with rfl|ha;exact j5 j c hc;exact q1 a ha ha2 c hc
      · simp only[A8] at ha;rcases ha with rfl|ha;exact j5 n c hc;exact q2 a ha ha2 c hc
      · simp only[A8] at ha;rcases ha with rfl|ha;omega;exact q3 a ha d c hc
      · simp only[A8] at ha;rcases ha with rfl|ha;omega;exact q4 a ha d c hc
      · simp only[A8] at ha;rcases ha with rfl|ha;exact absurd h1 ha2;exact q5 a ha ha2 d c hc
      · simp only[A8] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
        · exact absurd rfl hne
        · exact A3 (j5 h0 c hc)
        · exact A4 (j5 h0 a ha)
        · exact q6 a ha c hc hne hr
      · simp only[A8] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
        · exact absurd rfl hne
        · exact absurd h1 ha2
        · exact absurd h1 hc2
        · exact q7 a ha c hc hne ha2 hc2 hr
  | false =>
   have h:u.w.r≠2:=λ e=>by rw[e,D9] at z;simp at z
   rw[z] at hp;dsimp only at hp
   cases v:Nat.beq u.w.r 0 with
   | true =>
    have h3:u.w.r=0:=A5 v;rw[v] at hp;dsimp only at hp
    cases j:l7 (t u) z0 with
    | true=>rw[j] at hp;simp at hp
    | false =>
     rw[j] at hp;dsimp only at hp
     cases n:l7 (t u) z3 with
     | true=>rw[n] at hp;simp at hp
     | false =>
      rw[n] at hp;dsimp only at hp;obtain⟨q1,q2,q3,q4,q5,q6,q7⟩:=ih (u :: z0) z3 hp;refine⟨λ a ha ha2 c hc=>?_,λ a ha ha2 c hc=>?_,λ a ha d c hc=>?_,λ a ha d c hc=>?_,λ a ha ha2 d c hc=>?_,λ a ha c hc hne hr=>?_,λ a ha c hc hne ha2 hc2 hr=>?_⟩
      · simp only[A8] at ha;rcases ha with rfl|ha;exact absurd ha2 h;exact q1 a ha ha2 c (by simp[hc])
      · simp only[A8] at ha;rcases ha with rfl|ha;exact absurd ha2 h;exact q2 a ha ha2 c hc
      · simp only[A8] at ha;rcases ha with rfl|ha;exact j5 j c hc;exact q3 a ha d c (by simp[hc])
      · simp only[A8] at ha;rcases ha with rfl|ha;exact j5 n c hc;exact q4 a ha d c hc
      · simp only[A8] at ha;rcases ha with rfl|ha;exact absurd h3 d;exact q5 a ha ha2 d c (by simp[hc])
      · simp only[A8] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
        · exact absurd rfl hne
        · exact A4 (q1 c hc (hr.resolve_left h) a (by simp))
        · exact A3 (q1 a ha (hr.resolve_right h) c (by simp))
        · exact q6 a ha c hc hne hr
      · simp only[A8] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
        · exact absurd rfl hne
        · by_cases h2:c.w.r=0
          · exact A4 (q3 c hc h2 a (by simp))
          · exact A4 (q5 c hc hc2 h2 a (by simp))
        · by_cases d:a.w.r=0
          · exact A3 (q3 a ha d c (by simp))
          · exact A3 (q5 a ha ha2 d c (by simp))
        · exact q7 a ha c hc hne ha2 hc2 hr
   | false =>
    have k:u.w.r≠0:=λ e=>by rw[e,D9] at v;simp at v
    rw[v] at hp;dsimp only at hp
    cases j:l7 (t u) z0 with
    | true=>rw[j] at hp;simp at hp
    | false =>
     rw[j] at hp;dsimp only at hp;obtain⟨q1,q2,q3,q4,q5,q6,q7⟩:=ih z0 (u :: z3) hp;refine⟨λ a ha ha2 c hc=>?_,λ a ha ha2 c hc=>?_,λ a ha d c hc=>?_,λ a ha d c hc=>?_,λ a ha ha2 d c hc=>?_,λ a ha c hc hne hr=>?_,λ a ha c hc hne ha2 hc2 hr=>?_⟩
     · simp only[A8] at ha;rcases ha with rfl|ha;exact absurd ha2 h;exact q1 a ha ha2 c hc
     · simp only[A8] at ha;rcases ha with rfl|ha;exact absurd ha2 h;exact q2 a ha ha2 c (by simp[hc])
     · simp only[A8] at ha;rcases ha with rfl|ha;exact absurd d k;exact q3 a ha d c hc
     · simp only[A8] at ha;rcases ha with rfl|ha;exact absurd d k;exact q4 a ha d c (by simp[hc])
     · simp only[A8] at ha;rcases ha with rfl|ha;exact j5 j c hc;exact q5 a ha ha2 d c hc
     · simp only[A8] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
       · exact absurd rfl hne
       · exact A4 (q2 c hc (hr.resolve_left h) a (by simp))
       · exact A3 (q2 a ha (hr.resolve_right h) c (by simp))
       · exact q6 a ha c hc hne hr
     · simp only[A8] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
       · exact absurd rfl hne
       · exact A4 (q4 c hc (hr.resolve_left k) a (by simp))
       · exact A3 (q4 a ha (hr.resolve_right k) c (by simp))
       · exact q7 a ha c hc hne ha2 hc2 hr
lemma mw {e n:V_meta_97174__k15.X->V_meta_97174__k15.X->J}{d:Y V_meta_97174__k15.X}(t:bf e n d=false){a c:V_meta_97174__k15.X}(j:a∈d)(k:c∈d)(h:a≠c)(u:a.w.r=2∨c.w.r=2) : e a c=false∨e c a=false:=(es d [] [] t).2.2.2.2.2.1 a j c k h u
lemma re {u k:V_meta_97174__k15.X->V_meta_97174__k15.X->J}{d:Y V_meta_97174__k15.X}(v:bf u k d=false){a c:V_meta_97174__k15.X}(n:a∈d)(t:c∈d)(j:a≠c)(e:a.w.r≠2)(h:c.w.r≠2)(z:a.w.r=0∨c.w.r=0) : k a c=false∨k c a=false:=(es d [] [] v).2.2.2.2.2.2 a n c t j e h z
def y5 (R:ℕ->ℕ)(last:ℕ)(v:List W):Prop := (∀ w∈v,w.r=0∨w.r=2∨w.r=R w.s) ∧ (∀ w∈v,w.r=2->w.s=last∧last≠0) ∧ (last≠0->∀ w∈v,w.s=last->w.r=2)
inductive HasRun (R:ℕ->ℕ) (m T:ℕ):ℕ->ℕ->Finset ℕ->ℕ->Prop
 | zero {k t:ℕ} {S:Finset ℕ}:Live R m T k t S->HasRun R m T k t S 0
 | succ {k t r:ℕ} {d:Bool} {a b:ℕ} {S S1:Finset ℕ} :
   Bi R d a b S S1->HasRun R m T k t S1 r->HasRun R m T (k+1) t S (r+1)
lemma HasRun.live {R:ℕ->ℕ}{m T k t r:ℕ}{S:I ℕ}(h:HasRun R m T k t S r):Live R m T k t S:=by
 induction h with
 | zero hl=>exact hl
 | succ hb _ ih=>exact hb.live ih
lemma HasRun.le {R:ℕ->ℕ}{m T k t r:ℕ}{S:I ℕ}(h:HasRun R m T k t S r):r≤ k:=by
 induction h with
 | zero _=>exact Nat.zero_le _
 | succ _ _ ih=>omega
lemma ae6 {R:ℕ->ℕ}{d1 d2:J}{t u a c:ℕ}{S S1 S2:I ℕ}(h9:Bi R d1 t u S S1)(q0:Bi R d2 a c S1 S2)(h6:op d1 t u∉S)(h1:a≠op d1 t u)(h5:c≠op d1 t u) : ∃ S1',Bi R d2 a c S S1'∧Bi R d1 t u S1' S2:=by
 classical
 obtain⟨q2,U1,eS,h,h2⟩:=h9;obtain⟨h8,U2,eS1',v,h3⟩:=q0;set g1:=op d1 t u;set g2:=op d2 a c
 have h7:a∈S:=by
  have h0:a∈S1:=by rw[eS1'];simp
  rw[h,A6] at h0;have:=h0.resolve_left h1;rw[eS];simp[this]
 have q1:c∈S:=by
  have h4:c∈S1:=by rw[eS1'];simp
  rw[h,A6] at h4;have:=h4.resolve_left h5;rw[eS];simp[this]
 have z:g1∈U2:=by
  have:g1∈S1:=by rw[h];simp
  rw[eS1',A6,A6] at this;exact(this.resolve_left h1.symm).resolve_left h5.symm
 let U1':I ℕ:=S.filter (λ x=>(x≠a∧x≠c)∨x∈S2∨x=t∨x=u);let S1':I ℕ:=insert g2 U1';let U2':I ℕ:=insert g2 (U2.erase g1);refine⟨S1',⟨h8,U1',?_,rfl,h3⟩,⟨q2,U2',?_,?_,h2⟩⟩
 · ext x;simp only[A6,U1',Finset.mem_filter];constructor
   · intro hx;rcases eq_or_ne x a with rfl|hxa;exact A3 rfl
     rcases eq_or_ne x c with rfl|hxc;exact A4 (A3 rfl)
     exact A4 (A4 ⟨hx,A3 ⟨hxa,hxc⟩⟩)
   · rintro (rfl|rfl|⟨hx,_⟩);exact h7;exact q1;exact hx
 · ext x;simp only[S1',U1',U2',A6,Finset.mem_filter,G6]
   rcases eq_or_ne x g2 with rfl|hxg2
   · simp
   · rcases eq_or_ne x t with rfl|hxu
     · have:x∈S:=by rw[eS];simp
       simp[this]
     · rcases eq_or_ne x u with rfl|hxv
       · have:x∈S:=by rw[eS];simp
         simp[this]
       · simp only[hxg2,hxu,hxv,G0,E9];have n:x∈S ↔ x∈U1:=by rw[eS];simp[hxu,hxv]
         constructor
         · rintro ⟨k,hcond⟩;have j:x≠g1:=λ e=>h6 (e ▸ k);have d:x∈S1:=by rw[h];exact J4 (n.1 k)
           refine⟨j,?_⟩;rw[eS1',A6,A6] at d
           rcases hcond with ⟨hxa,hxc⟩|hxS2
           · exact(d.resolve_left hxa).resolve_left hxc
           · rw[v,A6] at hxS2;exact hxS2.resolve_left hxg2
         · rintro ⟨j,hxU2⟩;have d:x∈S1:=by rw[eS1'];exact J4 (J4 hxU2)
           rw[h,A6] at d;have k:x∈S:=n.2 (d.resolve_left j);exact⟨k,A4 (by rw[v];exact J4 hxU2)⟩
 · change S2=insert g1 U2';ext x;simp only[U2',A6,G6,v]
   rcases eq_or_ne x g1 with rfl|hne
   · simp[z]
   · simp[hne]
inductive RunPor (R:ℕ->ℕ) (m T:ℕ):ℕ->ℕ->ℕ->Finset ℕ->Prop
 | stop {last:ℕ}:RunPor R m T last 0 0 {T}
 | bi {last k t:ℕ} {d:Bool} {a b:ℕ} {S S1:Finset ℕ} :
   Bi R d a b S S1->(last=0∨a=last∨b=last∨last< op d a b) ->
   RunPor R m T (op d a b) k t S1->RunPor R m T last (k+1) t S
 | un {last k t:ℕ} {a:ℕ} {S S1:Finset ℕ} :
   Un m a S S1 ->
   (∀ k0 d x y S',k+1=k0+1->Bi R d x y S S'->¬ Live R m T k0 (t+1) S') ->
   Live R m T k t S1->RunPor R m T last (k+1) (t+1) S
lemma RunPor.live {R:ℕ->ℕ}{m T d k t:ℕ}{S:I ℕ}(h:RunPor R m T d k t S):Live R m T k t S:=by
 induction h with
 | stop=>exact .stop
 | bi hb _ _ ih=>exact hb.live ih
 | un hu _ hl=>exact hu.live hl
lemma x4 {R:ℕ->ℕ}{m T:ℕ} : ∀ (r k t last:ℕ) (S:I ℕ), HasRun R m T k t S r->¬ HasRun R m T k t S (r+1) -> a0 m T k t (C m (S:Set ℕ)) -> (last=0∨∀ d a b S1,a≠last->b≠last->k ≥ 1->r ≥ 1->Bi R d a b S S1->HasRun R m T (k - 1) t S1 (r - 1)->last< op d a b) -> RunPor R m T last k t S:=by
 classical
 intro r;induction r with
 | zero =>
  intro k t last S hr hmax _ _
  have n:∀ k0 d x y S',k=k0+1->Bi R d x y S S'->¬ Live R m T k0 t S':=by rintro k0 d x y S' rfl hb hl;exact hmax (.succ hb (.zero hl))
  cases hl:hr.live with
  | stop=>exact .stop
  | bi hab hal hl1=>exact absurd hl1 (n _ _ _ _ _ rfl ⟨hab,_,rfl,rfl,hal⟩)
  | un hl1=>exact .un ⟨_,rfl,rfl⟩ n hl1
 | succ r ih =>
  intro k t last S hr hmax hns hmin
  have h0:∃ g,∃ d a b S1,op d a b=g∧Bi R d a b S S1∧HasRun R m T (k - 1) t S1 r:=by cases hr with|succ hb j=>exact⟨_,_,_,_,_,rfl,hb,j⟩
  let g1:=Nat.find h0;obtain⟨d1,u1,v1,S1,h8,e,j⟩:=L0 h0;have u:k=(k - 1)+1:=by cases hr;simp
  have z:last=0∨u1=last∨v1=last∨last< op d1 u1 v1:=by
   rcases hmin with rfl|hmin;· exact A3 rfl
   by_cases hu:u1=last;· exact A4 (A3 hu)
   by_cases hv:v1=last;· exact A4 (A4 (A3 hv))
   exact A4 (A4 (A4 (hmin d1 u1 v1 S1 hu hv (by omega) (by omega) e j)))
  have h1:¬ HasRun R m T (k - 1) t S1 (r+1):=λ h=>hmax (by rw[u];exact .succ e h);have v:a0 m T (k - 1) t (C m (S1:Set ℕ)):=(e.min j.live (by rw[<-u];exact hns)).2;have h7:op d1 u1 v1∉S:=λ h=>e.fresh j.live (by rw[<-u];exact hns) (b6 _ _ (by simpa using h))
  have h3:op d1 u1 v1=0∨∀ d a b S2,a≠op d1 u1 v1->b≠op d1 u1 v1->k - 1 ≥ 1->r ≥ 1->Bi R d a b S1 S2->HasRun R m T (k - 1 - 1) t S2 (r - 1)->op d1 u1 v1< op d a b:=by
   right;intro d2 a c S2 ha hc hk2 hr2 h5 hr2';obtain⟨S1',hb2',hb1'⟩:=ae6 e h5 h7 ha hc
   have h4:HasRun R m T (k - 1) t S1' r:=by
    have e1:k - 1=(k - 1 - 1)+1:=by omega
    have e2:r=(r - 1)+1:=by omega
    rw[e1,e2];exact .succ hb1' hr2'
   have h9:g1≤ op d2 a c:=K1 h0 ⟨d2,a,c,S1',rfl,hb2',h4⟩
   have q0:op d1 u1 v1≠op d2 a c:=by
    intro eq;have h2:op d1 u1 v1∈S1:=by obtain⟨_,U,_,e2,_⟩:=e;rw[e2];simp
    have e1:k - 1=(k - 1 - 1)+1:=by omega
    have h6:op d2 a c∉S1:=λ h=>h5.fresh hr2'.live (e1 ▸ v) (b6 _ _ (by simpa using h));exact h6 (eq ▸ h2)
   omega
  rw[u];exact .bi e z (ih (k - 1) t (op d1 u1 v1) S1 j h1 v h3)
lemma t7 {R:ℕ->ℕ}{m T k t:ℕ}{S:I ℕ}(z:Live R m T k t S)(v:a0 m T k t (C m (S:Set ℕ))):RunPor R m T 0 k t S:=by
 classical
 have e:∀ n,HasRun R m T k t S (k - n)->∃ r,HasRun R m T k t S r∧¬ HasRun R m T k t S (r+1):=by
  intro n;induction n with
  | zero=>intro h;exact⟨k,by simpa using h,λ h1=>by have:=h1.le;omega⟩
  | succ n ih =>
   intro h
   by_cases h1:HasRun R m T k t S (k - n)
   · exact ih h1
   · by_cases u:k - (n+1)+1=k - n
     · exact⟨k - (n+1),h,by rwa[u]⟩
     · exact ih (by have j:k - (n+1)=k - n:=(by omega);rw[<-j];exact h)
 obtain⟨r,hr,d⟩:=e k (by simp;exact .zero z);exact x4 r k t 0 S hr d v (A3 rfl)
lemma db {R:ℕ->ℕ}{m T e t:ℕ}{d:J}{a b:ℕ}{S S1:I ℕ}(hb:Bi R d a b S S1)(hl:Live R m T e t S1)(h3:a0 m T (e+1) t (C m (S:Set ℕ))) : ∃ d1 x y S2,Bi R d1 x y S S2∧RunPor R m T (op d1 x y) e t S2:=by
 classical
 have k:∀ n,HasRun R m T (e+1) t S (e+1 - n)->∃ r,1≤ r∧HasRun R m T (e+1) t S r∧¬ HasRun R m T (e+1) t S (r+1):=by
  intro n;induction n with
  | zero=>intro h;exact⟨e+1,by omega,by simpa using h,λ h1=>by have:=h1.le;omega⟩
  | succ n ih =>
   intro h
   by_cases h1:HasRun R m T (e+1) t S (e+1 - n)
   · exact ih h1
   · by_cases h2:e+1 - (n+1)+1=e+1 - n
     · have z:1≤ e+1 - (n+1):=by
        by_contra hc;have h0:e+1 - (n+1)=0:=by omega
        have u:e+1 - n=1:=by omega
        exact h1 (by rw[u];exact .succ hb (.zero hl))
       exact⟨e+1 - (n+1),z,h,by rwa[h2]⟩
     · exact ih (by have v:e+1 - (n+1)=e+1 - n:=(by omega);rw[<-v];exact h)
 obtain⟨r,h4,hr,j⟩:=k e (by simp;exact .succ hb (.zero hl))
 cases r with
 | zero=>omega
 | succ r =>
  have hp:=x4 (r+1) (e+1) t 0 S hr j h3 (A3 rfl)
  cases hp with
  | bi hb' _ hr'=>exact⟨_,_,_,_,hb',hr'⟩
  | un _ hnoBi _=>exact absurd hl (hnoBi e d a b S1 rfl hb)
lemma zw (F:ℕ->ℕ->ℕ->Y W->J)(l m g k t z:ℕ)(v:Y W)(y:ℕ)(h:mv F l m g k t z v y=false) : ck (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v=false ∧ ∀ s,t=s+1->bp (pos' s) l (λ q z v=>fv s l (k - s) v (λ y => bif kt (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (jm q) then true else prd s (λ s=>bp (pos' s) l (λ q' z v=>fv s l (k - 1 - s) v (λ y => fj (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (jn q q'))) m g (k - 1 - s - y) v.length z (q+1) v))) m g (k - s - y) v.length z 0 (frz v)=false:=by
 change(@Bool.rec (λ_=>J) (prd t (λ s=>(λ v'=>bp (pos s) l (λ q z v=>fv s l (k - s) v (λ y =>
   (@Bool.rec (λ_=>J) (prd s (λ s=>bp (pos s) l (λ q' z v=>fv s l (k - 1 - s) v (λ y =>
    fj (F (k - 3) s) (pos s) l m g (k - 2 - s - y) (k4 v) z v (jn q q')))
    m g (k - 1 - s - y) (k4 v) z (q+1) v)) true
    (kt (F (k - 2) s) (pos s) l m g (k - 1 - s - y) (k4 v) z v (jm q)):J))) m g (k - s - y) (k4 v) z 0 v')
   (frz v))) true
   (ck (F (k - 1) t) (pos t) l m g (k - t - y) (k4 v) z v):J)=false at h
 simp only[bR,t9,n7] at h
 cases h1:ck (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v with
 | true=>rw[h1] at h;simp at h
 | false =>
  rw[h1,B3] at h;refine⟨rfl,?_⟩;rintro s rfl;dsimp only[prd] at h
  cases hp:pos' s<;>simp only[hp,cond_true,cond_false] at h⊢<;>exact h
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma vt {f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_97174__k15.X->V_meta_97174__k15.X->J)->Y V_meta_97174__k15.X->J}(u:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(j:S'.card≤ e)(hb:Bi R d' x y S S')(hl:Live R m T k' t S')(h0:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (t8 d l (d4 d l v)) -> h (t8 d l (d4 d l v) a) (t8 d l (d4 d l v) c)=false∨h (t8 d l (d4 d l v) c) (t8 d l (d4 d l v) a)=false)(hp:fj f d l m g e n z v go=false):∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw[ae0 _ _ _ _ _ _ _ _ _ u.spok] at hp;obtain⟨a,ha,rfl⟩:=u.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=u.rep.mem.1 hb.sub.2.1
 rcases h0 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=ix X u hm hk hd hn j hb hl ha hc h;exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,s6],by rw[e,kv]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=ix X u hm hk hd hn j hb.symm hl hc ha h;exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,s6,f8],by rw[e,kv]⟩) id⟩
lemma ej {h:ℕ}{f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{a c:W}{j:J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(u:S'.card≤ e)(hb:Bi R j a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(h0:h< (f5 j a c).s)(hp:m7 (f6 n e (wz h f m g e (Nat.pred n) z v)) (t8 d l (d4 d l v) a) (t8 d l (d4 d l v) c)=false) : ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=f5 j a c∨w∈v :=
 d9 X (nr:=0) hs hm hk hd hn u hb hl ha hc (th h0 (k5 (hs.spok a ha) (hs.spok c hc) hp j))
lemma aa0 {h0:ℕ}{f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_97174__k15.X->V_meta_97174__k15.X->J)->Y V_meta_97174__k15.X->J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(j:S'.card≤ e)(hb:Bi R d' x y S S')(hl:Live R m T k' t S')(u:h0< op d' x y)(h4:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (t8 d l (d4 d l v)) -> h (t8 d l (d4 d l v) a) (t8 d l (d4 d l v) c)=false∨h (t8 d l (d4 d l v) c) (t8 d l (d4 d l v) a)=false)(hp:jk h0 f d l m g e n z v go=false):∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw[aa1 _ _ _ _ _ _ _ _ _ _ hs.spok] at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases h4 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=ej X hs hm hk hd hn j hb hl ha hc (by rw[s6];exact u) h;exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,s6],by rw[e,kv]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=ej X hs hm hk hd hn j hb.symm hl hc ha (by rw[s6,f8];exact u) h;exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,s6,f8],by rw[e,kv]⟩) id⟩
lemma bm {H:ℕ}{f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{a c:W}{h:J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(j:S'.card≤ e)(u:Bi R h a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(hh:hb H (f5 h a c).s=true)(hp:m7 (f6 n e (dn H f m g e (Nat.pred n) z v)) (t8 d l (d4 d l v) a) (t8 d l (d4 d l v) c)=false) : ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=f5 h a c∨w∈v :=
 d9 X (nr:=0) hs hm hk hd hn j u hl ha hc (mr hh (k5 (hs.spok a ha) (hs.spok c hc) hp h))
lemma tj {H:ℕ}{f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_97174__k15.X->V_meta_97174__k15.X->J)->Y V_meta_97174__k15.X->J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(u:S'.card≤ e)(j:Bi R d' x y S S')(hl:Live R m T k' t S')(hh:hb H (op d' x y)=true)(h0:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (t8 d l (d4 d l v)) -> h (t8 d l (d4 d l v) a) (t8 d l (d4 d l v) c)=false∨h (t8 d l (d4 d l v) c) (t8 d l (d4 d l v) a)=false)(hp:ab H f d l m g e n z v go=false):∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw[tk _ _ _ _ _ _ _ _ _ _ hs.spok] at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 j.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 j.sub.2.1
 rcases h0 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=bm X hs hm hk hd hn u j hl ha hc (by rw[s6];exact hh) h;exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,s6],by rw[e,kv]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=bm X hs hm hk hd hn u j.symm hl hc ha (by rw[s6,f8];exact hh) h;exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,s6,f8],by rw[e,kv]⟩) id⟩
lemma qy {f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_97174__k15.X->V_meta_97174__k15.X->J)->Y V_meta_97174__k15.X->J}(j:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(u:S'.card≤ e)(hb:Bi R d' x y S S')(hl:Live R m T k' t S')(h0:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (t8 d l (d4 d l v)) -> h (t8 d l (d4 d l v) a) (t8 d l (d4 d l v) c)=false∨h (t8 d l (d4 d l v) c) (t8 d l (d4 d l v) a)=false)(hp:kt f d l m g e n z v go=false):∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=2)∨w∈v:=by
 rw[zz _ _ _ _ _ _ _ _ _ j.spok] at hp;obtain⟨a,ha,rfl⟩:=j.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=j.rep.mem.1 hb.sub.2.1
 rcases h0 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=d9 X (nr:=2) j hm hk hd hn u hb hl ha hc (k5 (j.spok a ha) (j.spok c hc) h d');exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,m6],by rw[e,dq]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=d9 X (nr:=2) j hm hk hd hn u hb.symm hl hc ha (k5 (j.spok c hc) (j.spok a ha) h d');exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,m6,f8],by rw[e,dq]⟩) id⟩
lemma xd {f:ℕ->Y W->J}{d:J}{e n z t k k' q0:ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{j:J}(hR:RR R)(hs:StOk P T l (k+1) t z v S)(h4:y5 R q0 v)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(q4:S'.card≤ e)(hb:Bi R j x y S S')(hl:Live R m T k' t S')(a3:q0=0∨x=q0∨y=q0∨q0< op j x y)(hp:ck f d l m g e n z v=false) : ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧y5 R (op j x y) r:=by
 rw[xe _ _ _ _ _ _ _ _ _ hs.spok] at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1;have q8:t8 d l (d4 d l v) a≠t8 d l (d4 d l v) c:=λ e=>hb.1 (congrArg V_meta_97174__k15.X.s e);have q3:=hs.dem2_ok;have q5:a6 a∈k6 v:=by rw[fy];exact C1 ha
 have q6:a6 c∈k6 v:=by rw[fy];exact C1 hc
 have q7:n=(k6 v).length:=by rw[hn,yv]
 have b2:(f5 j a c).s≠0:=λ e=>hb.fresh hl hm.2 (by rw[<-s6,e];simp[C]);have a2:op j a.s c.s≠0:=by rwa[<-s6]
 have u:∀ {r:Y W},(∀ w∈r,(w.s=op j a.s c.s∧w.r=2)∨w∈k6 v) ->
   (∀ w∈k6 v,w.s≠op j a.s c.s)->y5 R (op j a.s c.s) r:=by
  intro r hr h8;refine⟨λ w hw=>?_,λ w hw hw2=>?_,λ_ w hw hws=>?_⟩
  · rcases hr w hw with ⟨_,e2⟩|hwD
    · exact A4 (A3 e2)
    · obtain⟨w0,b1,rfl⟩:=ar hwD
      rcases ac1 w0 with h0|h0
      · exact A3 h0
      · rw[h0,c5];exact h4.1 w0 b1
  · rcases hr w hw with ⟨e1,_⟩|hwD
    · exact⟨e1,a2⟩
    · obtain⟨w0,_,rfl⟩:=ar hwD;exact absurd hw2 (wh w0)
  · rcases hr w hw with ⟨_,e2⟩|hwD
    · exact e2
    · exact absurd hws (h8 w hwD)
 have h8:∀ w∈k6 v,w.s≠op j a.s c.s:=λ w hw e=>hb.fresh hl hm.2 (by
  rw[<-e];exact b6 _ _ (by simpa using q3.rep.mem.2 ⟨w,hw,rfl⟩))
 have h9:m7 (f6 n e (u9 2 f m g e (Nat.pred n) z (k6 v))) (t8 d l (d4 d l v) a) (t8 d l (d4 d l v) c)=false ∨
   m7 (f6 n e (u9 2 f m g e (Nat.pred n) z (k6 v))) (t8 d l (d4 d l v) c) (t8 d l (d4 d l v) a)=false ->
   ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧y5 R (op j a.s c.s) r:=by
  rintro (h|h)
  · have h7:=k5 (hs.spok a ha) (hs.spok c hc) h j;have q1:f5 j (a6 a) (a6 c)=f5 j a c:=by cases j<;>simp[f5,b5,c5,y9,z4,bb,bc]
    rw[<-l5,<-r7,<-q1] at h7;have h5:Bi R j (a6 a).s (a6 c).s S S':=by simpa[c5] using hb
    have h6:f6 n e (u9 2 f m g e (Nat.pred n) z (k6 v)) (a6 a) (a6 c)
      (Nat.beq (kn d j l (d4 d l (k6 v)) (a6 a) (a6 c)) 0)
      (Nat.beq (kn d j l (d4 d l (k6 v)) (a6 c) (a6 a)) 0)
      (f5 j (a6 a) (a6 c)).s (f5 j (a6 a) (a6 c)).p (f5 j (a6 a) (a6 c)).q
      (f5 j (a6 a) (a6 c)).a (f5 j (a6 a) (a6 c)).b=false:=by
     simpa[kn,c5,r7] using h7
    obtain⟨z',r,h1,h2,h3⟩:=d9 X (nr:=2) q3 hm hk hd q7 q4 h5 hl q5 q6 h6;exact⟨z',r,h1,h2,u (λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,m6,c5,c5],by rw[e,dq]⟩) id) h8⟩
  · have h7:=k5 (hs.spok c hc) (hs.spok a ha) h j;have q1:f5 j (a6 c) (a6 a)=f5 j c a:=by cases j<;>simp[f5,b5,c5,y9,z4,bb,bc]
    rw[<-l5,<-r7,<-q1] at h7;have h5:Bi R j (a6 c).s (a6 a).s S S':=by simpa[c5] using hb.symm
    have h6:f6 n e (u9 2 f m g e (Nat.pred n) z (k6 v)) (a6 c) (a6 a)
      (Nat.beq (kn d j l (d4 d l (k6 v)) (a6 c) (a6 a)) 0)
      (Nat.beq (kn d j l (d4 d l (k6 v)) (a6 a) (a6 c)) 0)
      (f5 j (a6 c) (a6 a)).s (f5 j (a6 c) (a6 a)).p (f5 j (a6 c) (a6 a)).q
      (f5 j (a6 c) (a6 a)).a (f5 j (a6 c) (a6 a)).b=false:=by
     simpa[kn,c5,r7] using h7
    obtain⟨z',r,h1,h2,h3⟩:=d9 X (nr:=2) q3 hm hk hd q7 q4 h5 hl q6 q5 h6;exact⟨z',r,h1,h2,u (λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,m6,c5,c5,f8],by rw[e,dq]⟩) id) h8⟩
 by_cases h2:a.r=2∨c.r=2
 · exact h9 (mw hp (C1 ha) (C1 hc) q8 h2)
 · push Not at h2
   have b0:a.r=0∨c.r=0:=by by_contra h0;push Not at h0;have h1:a.r=R a.s:=((h4.1 a ha).resolve_left h0.1).resolve_left h2.1;have a4:c.r=R c.s:=((h4.1 c hc).resolve_left h0.2).resolve_left h2.2;exact hR _ _ _ (by rw[<-h1];exact h0.1) (by rw[<-a4];exact h0.2) hb.2.choose_spec.2.2
   have a1:el v< op j a.s c.s:=by
    rcases a3 with rfl|rfl|rfl|a1
    · rw[w8 (λ w hw hw2=>(h4.2.1 w hw hw2).2 rfl)];omega
    · by_cases q2:a.s=0
      · rw[w8 (λ w hw hw2=>(h4.2.1 w hw hw2).2 q2)];omega
      · exact absurd (h4.2.2 q2 a ha rfl) h2.1
    · by_cases q2:c.s=0
      · rw[w8 (λ w hw hw2=>(h4.2.1 w hw hw2).2 q2)];omega
      · exact absurd (h4.2.2 q2 c hc rfl) h2.2
    · have:=zt (λ w hw hw2=>(h4.2.1 w hw hw2).1);omega
   rcases re hp (C1 ha) (C1 hc) q8 h2.1 h2.2 b0 with h|h
   · have h7:=er (by simpa[s6] using a1) (k5 (hs.spok a ha) (hs.spok c hc) h j);have q1:f5 j (a6 a) (a6 c)=f5 j a c:=by cases j<;>simp[f5,b5,c5,y9,z4,bb,bc]
     rw[<-l5,<-r7,<-q1] at h7;have h5:Bi R j (a6 a).s (a6 c).s S S':=by simpa[c5] using hb
     have h6:f6 n e (u9 2 f m g e (Nat.pred n) z (k6 v)) (a6 a) (a6 c)
       (Nat.beq (kn d j l (d4 d l (k6 v)) (a6 a) (a6 c)) 0)
       (Nat.beq (kn d j l (d4 d l (k6 v)) (a6 c) (a6 a)) 0)
       (f5 j (a6 a) (a6 c)).s (f5 j (a6 a) (a6 c)).p (f5 j (a6 a) (a6 c)).q
       (f5 j (a6 a) (a6 c)).a (f5 j (a6 a) (a6 c)).b=false:=by
      simpa[kn,c5,r7] using h7
     obtain⟨z',r,h1,h2,h3⟩:=d9 X (nr:=2) q3 hm hk hd q7 q4 h5 hl q5 q6 h6;exact⟨z',r,h1,h2,u (λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,m6,c5,c5],by rw[e,dq]⟩) id) h8⟩
   · have h7:=er (by simpa[s6,f8] using a1) (k5 (hs.spok c hc) (hs.spok a ha) h j);have q1:f5 j (a6 c) (a6 a)=f5 j c a:=by cases j<;>simp[f5,b5,c5,y9,z4,bb,bc]
     rw[<-l5,<-r7,<-q1] at h7;have h5:Bi R j (a6 c).s (a6 a).s S S':=by simpa[c5] using hb.symm
     have h6:f6 n e (u9 2 f m g e (Nat.pred n) z (k6 v)) (a6 c) (a6 a)
       (Nat.beq (kn d j l (d4 d l (k6 v)) (a6 c) (a6 a)) 0)
       (Nat.beq (kn d j l (d4 d l (k6 v)) (a6 a) (a6 c)) 0)
       (f5 j (a6 c) (a6 a)).s (f5 j (a6 c) (a6 a)).p (f5 j (a6 c) (a6 a)).q
       (f5 j (a6 c) (a6 a)).a (f5 j (a6 c) (a6 a)).b=false:=by
      simpa[kn,c5,r7] using h7
     obtain⟨z',r,h1,h2,h3⟩:=d9 X (nr:=2) q3 hm hk hd q7 q4 h5 hl q6 q5 h6;exact⟨z',r,h1,h2,u (λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,m6,c5,c5,f8],by rw[e,dq]⟩) id) h8⟩
lemma ji {R:ℕ->ℕ}(hR:RR R){F:ℕ->ℕ->ℕ->Y W->J}(hF:∀ {R':ℕ->ℕ} {last':ℕ},RR R'->∀ (k t z:ℕ) (v:Y W) (S:I ℕ),F k t z v=false->StOk P T l k t z v S->y5 R' last' v->∀ k'≤ k,RunPor R' m T last' k' t S->a0 m T k' t (C m (S:Set ℕ))->False){k t z y g1:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(x0:y5 R g1 v)(hlen:2≤ v.length)(h:mv F l m g k t z v y=false):∀ k'≤ k,RunPor R m T g1 k' t S->a0 m T k' t (C m (S:Set ℕ))->(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S))->False:=by
 intro k' hk hpor hns hy;obtain⟨hA,hN⟩:=zw F l m g k t z v y h;have q5:=hs.rep.card
 cases hpor with
 | stop =>have:=hs.rep.card;simp at this;omega
 | bi hb hcond hpor1 =>
  rename_i k0 d a b S1
  have hl:=hpor1.live;have hm:Min R m T (k0+1) t S:=⟨hb.live hl,hns⟩;obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;obtain⟨z',r,hf,q6,hcod'⟩:=xd X hR hs x0 hm (by omega) rfl rfl (NK.sizeB q5 hm hk hb hl hy) hb hl hcond hA;exact hF hR _ _ _ _ _ hf q6 hcod' k0 (by simpa using hk) hpor1 (hb.min hl hns).2
 | un hu0 hnoBi hl0 =>
  rename_i k0_u t0_u a0_u S1_u
  have hm:Min R m T (k0_u+1) (t0_u+1) S:=⟨hu0.live hl0,hns⟩
  classical
  let R1:ℕ->ℕ:=λ x=>if x∈S then 3 else 0
  have u0:RR R1:=by
   intro d' x y hx hy hal;have hx':x∈S:=by by_contra h';simp[R1,h'] at hx
   have b2:y∈S:=by by_contra h';simp[R1,h'] at hy
   simp only[Al,R1,if_pos hx',if_pos b2] at hal
   cases d'<;>simp at hal
  have q0:∀ d' x y,(R1 x=0∨R1 y=0)->Al R1 d' x y:=by intro d' x y hxy;unfold Al;rcases hxy with h|h<;>rw[h]<;>cases d'<;>simp
  have q1:∀ w∈frz v,w.r=R1 w.s∧w.r≠2:=by intro w hw;obtain⟨w0,hw0,rfl⟩:=gh hw;have w2:w0.s∈S:=hs.rep.mem.2 ⟨w0,hw0,rfl⟩;exact⟨by simp[R1,w2],by simp⟩
  rcases sx (k0_u+1) (t0_u+1) S hm (by omega) with
   ⟨k0,d,a,b,S1,hk0,hb,hl⟩|⟨k0,t0,a,d,c,S1,S2,hk0,ht0,hu,hb,hl⟩ |
   ⟨k0,t0,a,a',d,S1,S2,S3,hk0,ht0,hu,hne,hu',hb,hl⟩
  · exact hnoBi k0 d a b S1 hk0 hb hl
  · have ek:k0_u=k0+1:=by omega
    have et:t0=t0_u:=by omega
    subst ek et;obtain⟨k,rfl⟩:∃ j,k=j+2:=⟨k - 2,by omega⟩;have q4:=hb.live hl;have h7:a^^^m∉S:=λ h=>hu.fresh q4 hm.2 (b6 _ _ (by simpa using h))
    have x8:a0 m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S1:Set ℕ))):=by
     intro q u hu' hq hqt hsol;refine hm.2 (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (b6 _ _ (by simpa using hu.sub.1)) (hsol.widen ?_));rintro x ((hx|hx)|hx)
     · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
       exact A4 (A3 h9)
     · have q8:=hu.sub.2 hx;simp only[A6] at q8
       rcases q8 with rfl|q8
       · exact A3 rfl
       · exact A4 (A3 q8)
     · exact A4 (A4 hx)
    have u3:R1 (a^^^m)=0∨R1 c=0:=A3 (by simp[R1,h7])
    rcases kr q0 u3 hb hl x8 with hl'|⟨k1,d',x,y,S1',hk1,hx,b2,h5,hl1'⟩
    · have h5:Bi R1 d (a^^^m) c S1 S2:=by
       obtain⟨u1,U,e1,e2,_⟩:=hb;exact⟨u1,U,e1,e2,q0 _ _ _ (A3 (by simp[R1,h7]))⟩
      obtain⟨d1,x1,y1,S2',hb1',a4⟩:=db h5 hl' (hu.min q4 hm.2).2;have h4:=a4.live
      have hxy1:x1=a^^^m∨y1=a^^^m:=by
       by_contra hne';push Not at hne'
       have h9:x1∈S:=by have:=hu.sub.2 hb1'.sub.1;simp only[A6] at this;exact this.resolve_left hne'.1
       have a1:y1∈S:=by have:=hu.sub.2 hb1'.sub.2.1;simp only[A6] at this;exact this.resolve_left hne'.2
       exact u0 d1 x1 y1 (by simp[R1,h9]) (by simp[R1,a1]) hb1'.2.choose_spec.2.2
      have b1:=hs.frz;obtain⟨wa,w1,rfl⟩:=b1.rep.mem.1 hu.sub.1;have h2:=hN t0 rfl;obtain⟨z1,r1,h6,n,h8⟩:=aw X (k:=k+1) b1 hm (by omega) (vl v).symm (NK.sizeU q5 hm hk hu q4 hy) hu q4 w1 (by omega) h2;have h3:Min R1 m T (k0+1) t0 S1:=⟨hb1'.live h4,(hu.min q4 hm.2).2⟩;obtain⟨y1_,g2,c1⟩:=m9 X n h3 (by omega);have h6:=(g2 _).symm.trans h6;beta_reduce at h6;rw[Bool.cond_eq_ite] at h6
      split_ifs at h6 with hf2
      rw[Bool.not_eq_true] at hf2
      have v4:∃ z' r,F k t0 z' r=false∧StOk P T l k t0 z' r S2'∧∀ w∈r,(w.s=op d1 x1 y1∧w.r=2)∨w∈r1:=by
       rcases hxy1 with rfl|rfl
       · exact qy X n h3 (by omega) rfl rfl (NK.sizeB n.rep.card h3 (by omega) hb1' h4 c1) hb1' h4 (λ h xs hp a c ha hc hax hcy hxs=>by
          subst hxs
          exact A3 (de (by rw[J1];simpa[Function.comp_def,t8] using n.rep.1) hp (C1 ha) hax (C1 hc) (λ e=>hb1'.1 (by rw[<-hcy,<-e];rfl)))) hf2
       · obtain⟨z',r,hf,q6,h0⟩:=qy X n h3 (by omega) rfl rfl (NK.sizeB n.rep.card h3 (by omega) hb1'.symm h4 c1) hb1'.symm h4 (λ h xs hp a c ha hc hax hcy hxs=>by
          subst hxs
          exact A3 (de (by rw[J1];simpa[Function.comp_def,t8] using n.rep.1) hp (C1 ha) hax (C1 hc) (λ e=>hb1'.symm.1 (by rw[<-hcy,<-e];rfl)))) hf2
         exact⟨z',r,hf,q6,λ w hw=>(h0 w hw).imp (λ⟨e1,e2⟩=>⟨by rw[e1,f8],e2⟩) id⟩
      obtain⟨z',r,hf,q6,h0⟩:=v4;have x2:op d1 x1 y1≠0:=λ e=>hb1'.fresh h4 h3.2 (by rw[e];simp[C])
      have z3:∀ w∈r1,w.s≠op d1 x1 y1:=λ w hw e=>hb1'.fresh h4 h3.2 (by
       rw[<-e];exact b6 _ _ (by simpa using n.rep.mem.2 ⟨w,hw,rfl⟩))
      have b0:∀ w∈r1,w.r≠2:=λ w hw=>by
       rcases h8 w hw with rfl|hwF
       · simp[g5]
       · exact(q1 w hwF).2
      have u4:y5 R1 (op d1 x1 y1) r:=by
       refine⟨λ w hw=>?_,λ w hw hw2=>?_,λ_ w hw w2=>?_⟩
       · rcases h0 w hw with ⟨_,e2⟩|hw1
         · exact A4 (A3 e2)
         · rcases h8 w hw1 with rfl|hwF
           · exact A3 rfl
           · exact A4 (A4 (q1 w hwF).1)
       · rcases h0 w hw with ⟨e1,_⟩|hw1
         · exact⟨e1,x2⟩
         · exact absurd hw2 (b0 w hw1)
       · rcases h0 w hw with ⟨_,e2⟩|hw1
         · exact e2
         · exact absurd w2 (z3 w hw1)
      exact hF u0 _ _ _ _ _ hf q6 u4 k0 (by simpa using hk) a4 (hb1'.min h4 h3.2).2
    · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
      have a1:y∈S:=by by_contra h';simp[R1,h'] at b2
      obtain⟨S',u2,v2⟩:=bw hu h7 (λ e=>h7 (e ▸ h9)) (λ e=>h7 (e ▸ a1)) h5 hl1';exact hnoBi (k1+1) d' x y S' (by omega) u2 v2
  · have ek:k0_u=k0+2:=by omega
    have et:t0_u=t0+1:=by omega
    subst ek et;obtain⟨k,rfl⟩:∃ j,k=j+3:=⟨k - 3,by omega⟩;have q4:=hb.live hl;have a2:=hu'.live q4;have h7:a^^^m∉S:=λ h=>hu.fresh a2 hm.2 (b6 _ _ (by simpa using h));have c3:a'^^^m∉S1:=λ h=>hu'.fresh q4 (hu.min a2 hm.2).2 (b6 _ _ (by simpa using h))
    have c2:a'^^^m∉S:=by
     intro h0
     have v3:a'^^^m≠a:=by intro eq;apply hne;have:=congrArg (·^^^m) eq;rw[Nat.xor_assoc,K4,Nat.xor_zero] at this;exact this
     obtain⟨U,eS,eS1⟩:=hu;rw[eS,A6] at h0
     rcases h0 with h1|h1
     · exact v3 h1
     · exact c3 (by rw[eS1];simp[h1])
    have z0:a0 m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S2:Set ℕ))):=by
     intro q u hu1 hq hqt hsol
     refine hm.2 (q+2) (u+2) (by omega) (by omega) (by omega)
      (.un (a:=a) (b6 _ _ (by simpa using hu.sub.1))
       (.un (a:=a') (by
        have h1:=hu.sub.2 hu'.sub.1;simp only[A6] at h1
        rcases h1 with rfl|h1
        · exact A3 rfl
        · exact A4 (b6 _ _ (by simpa using h1))) (hsol.widen ?_)))
     rintro x ((hx|hx)|hx)
     · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
       exact A4 (A4 (A3 h9))
     · have q3:=hu'.sub.2 hx;simp only[A6] at q3
       rcases q3 with rfl|q3
       · exact A3 rfl
       · have q2:=hu.sub.2 q3;simp only[A6] at q2
         rcases q2 with rfl|q2
         · exact A4 (A3 rfl)
         · exact A4 (A4 (A3 q2))
     · exact A4 (A4 (A4 hx))
    have u3:R1 (a^^^m)=0∨R1 (a'^^^m)=0:=A3 (by simp[R1,h7])
    rcases kr q0 u3 hb hl z0 with hl'|⟨k1,d',x,y,S2',hk1,hx,b2,hb2,hl2'⟩
    · have h5:Bi R1 d (a^^^m) (a'^^^m) S2 S3:=by
       obtain⟨u1,U,e1,e2,_⟩:=hb;exact⟨u1,U,e1,e2,q0 _ _ _ (A3 (by simp[R1,h7]))⟩
      have b1:=hs.frz;obtain⟨wa,w1,rfl⟩:=b1.rep.mem.1 hu.sub.1;have h2:=hN (t0+1) rfl;obtain⟨z1,r1,h6,n,h8⟩:=aw X (k:=k+2) b1 hm (by omega) (vl v).symm (NK.sizeU q5 hm hk hu a2 hy) hu a2 w1 (by omega) h2;have h3:Min R1 m T (k0+2) (t0+1) S1:=⟨hu'.live (h5.live hl'),(hu.min a2 hm.2).2⟩;obtain⟨y1,g2,c1⟩:=m9 X n h3 (by omega);have h6:=(g2 _).symm.trans h6;beta_reduce at h6;rw[Bool.cond_eq_ite] at h6
      split_ifs at h6 with hf2
      obtain⟨wa',hwa',rfl⟩:=n.rep.mem.1 hu'.sub.1;obtain⟨z2,r2,b3,q7,a3⟩:=aw X (k:=k+1) n h3 (by omega) rfl (NK.sizeU n.rep.card h3 (by omega) hu' (h5.live hl') c1) hu' (h5.live hl') hwa' (by omega) h6;have c0:Min R1 m T (k0+1) t0 S2:=⟨h5.live hl',(hu'.min (h5.live hl') h3.2).2⟩;obtain⟨y2,hF3,hy2⟩:=m9 X q7 c0 (by omega);have b3:=(hF3 _).symm.trans b3;beta_reduce at b3
      obtain⟨z',r,hf,q6,h0⟩:=vt X q7 c0 (by omega) rfl rfl (NK.sizeB q7.rep.card c0 (by omega) h5 hl' hy2) h5 hl' (λ h xs hp a c ha hc hax hcy hxs=>by
       subst hxs
       exact A3 (mx (by rw[J1];simpa[Function.comp_def,t8] using q7.rep.1) hp (C1 ha) hax (C1 hc) hcy)) b3
      have v1:y5 R1 0 r:=by
       refine⟨λ w hw=>?_,λ w hw hw2=>?_,λ h=>absurd rfl h⟩
       · rcases h0 w hw with ⟨_,e0⟩|hw2'
         · exact A3 e0
         · rcases a3 w hw2' with rfl|hw1
           · exact A3 rfl
           · rcases h8 w hw1 with rfl|hwF
             · exact A3 rfl
             · exact A4 (A4 (q1 w hwF).1)
       · rcases h0 w hw with ⟨_,e0⟩|hw2'
         · omega
         · rcases a3 w hw2' with rfl|hw1
           · simp[g5] at hw2
           · rcases h8 w hw1 with rfl|hwF
             · simp[g5] at hw2
             · exact absurd hw2 (q1 w hwF).2
      have c4:=(h5.min hl' c0.2).2;exact hF u0 _ _ _ _ _ hf q6 v1 k0 (by simpa using hk) (t7 hl' c4) c4
    · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
      have a1:y∈S:=by by_contra h';simp[R1,h'] at b2
      obtain⟨S1',hb1',hl1'⟩:=bw hu' c3 (λ e=>c2 (e ▸ h9)) (λ e=>c2 (e ▸ a1)) hb2 hl2';obtain⟨S',u2,v2⟩:=bw hu h7 (λ e=>h7 (e ▸ h9)) (λ e=>h7 (e ▸ a1)) hb1' hl1';exact hnoBi (k1+2) d' x y S' (by omega) u2 v2
theorem je : ∀ (fuel:ℕ) {R:ℕ->ℕ} {last:ℕ},RR R->∀ (k t z:ℕ) (v:Y W) (S:I ℕ), look l m g fuel k t z v=false->StOk P T l k t z v S->y5 R last v -> ∀ k'≤ k,RunPor R m T last k' t S->a0 m T k' t (C m (S:Set ℕ))->False:=by
 intro fuel
 induction fuel with
 | zero =>intro R last _ k t z v S h hs _ k' hk hpor hns;change g3 (pos t) l (k+1 - t) v=false at h;have hm:Min R m T k' t S:=⟨hpor.live,hns⟩;rw[t9,j7 X hs hm hk] at h;exact Bool.noConfusion h
 | succ fuel ih =>
  intro R last hR k t z v S h hs hcod k' hk hpor hns;change(@Bool.rec (λ_=>J) (fv t l (k+1 - t) v (λ y=>mv (look l m g fuel) l m g k t z v y)) (g3 (pos t) l (k+1 - t) v) (Nat.ble (k4 v) 1):J)=false at h;rw[bR,t9] at h;simp only[n7] at h
  cases h0:Nat.ble v.length 1 with
  | true =>have hm:Min R m T k' t S:=⟨hpor.live,hns⟩;rw[h0,B4,j7 X hs hm hk] at h;exact Bool.noConfusion h
  | false =>
   rw[h0,cond_false] at h
   have d:2≤ v.length:=by by_contra hc;rw[B9 (by omega)] at h0;simp at h0
   have hm:Min R m T k' t S:=⟨hpor.live,hns⟩;obtain⟨y,e,j⟩:=m9 X hs hm hk;have hy:=(e _).symm.trans h;beta_reduce at hy;exact ji X hR (λ hR'=>ih hR') hs hcod d hy k' hk hpor hns j
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma ku {R:ℕ->ℕ}(hR:RR R)(h8:∀ d a b,(R a=0∨R b=0)->Al R d a b)(h5:∀ x,R x≠2){K:ℕ}{f:ℕ->ℕ->ℕ->Y W->J}(hF:∀ (k t z:ℕ) (v:Y W) (S:I ℕ),f k t z v=false->StOk P T l k t z v S->(∀ w∈v,w.r=R w.s) -> ∀ k'≤ k,LiveGt R (m3 v) m T k' t S->a0 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))->False){k t z y:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(n:∀ w∈v,w.r=R w.s)(h7:2≤ v.length){k':ℕ}(hk:k'≤ k)(hl:LiveGt R (m3 v) m T k' t S)(h0:a0 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ))))(hy:y=0∨(y=1∧v.length+t=k∧NK Z0 m T k' t S))(h2:mv (look l m g K) l m g k t z v y=false)(h1:∀ (k0:ℕ) (d:J) (a b:ℕ) (S1:I ℕ),k'=k0+1->R a≠0->R b≠0->m3 v< op d a b -> Bi Z0 d a b S S1->Live Z0 m T k0 t S1 -> ∃ z' r,f (k - 1) t z' r=false∧StOk P T l (k - 1) t z' r S1∧∀ w∈r,(w.s=op d a b∧w.r=0)∨w∈v):False:=by
 have h4:Min Z0 m T k' t S:=⟨hl.toZ0,h0.mono (g8 E3)⟩
 rcases gg hR h8 hl h0 with hlR|⟨k0,d,a,b,S1,rfl,ha,hb',hlt,hb,hl1⟩
 · exact ji X hR (λ hR'=>je X K hR') hs ⟨λ w hw=>A4 (A4 (n w hw)),λ w hw h2=>absurd ((n w hw).symm.trans h2) (h5 w.s),λ h=>absurd rfl h⟩ h7 h2 k' hk (t7 hlR h4.2) h4.2 (hy.imp id λ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 · obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;obtain⟨z',r,hf,q0,h3⟩:=h1 k0 d a b S1 rfl ha hb' hlt hb hl1.toZ0
   have h9:R (op d a b)=0:=by
    by_contra hne;refine h0 k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen λ x hx=>?_);have e:=hb.sub.2.2 hx;simp only[A6] at e
    rcases e with rfl|e
    · exact A3 (A3 hne)
    · exact A3 (A4 e)
   have h6:m3 r≤ op d a b:=mq λ w hw hr0=>by
    rcases h3 w hw with ⟨e1,_⟩|hwv
    · omega
    · have q4:w.s≤ m3 v:=en hwv hr0;omega
   refine hF _ _ _ _ _ hf q0 ?_ k0 (by simpa using hk) (hl1.mono h6) ?_
   · intro w hw
     rcases h3 w hw with ⟨e1,e2⟩|h
     · rw[e1,e2,h9]
     · exact n w h
   · intro q u hu' hq hqt hs';refine h0 (q+1) u hu' (by omega) (by omega) (.bi (d:=d) (a:=a) (b:=b) (A3 (A4 hb.sub.1)) (A3 (A4 hb.sub.2.1)) (hs'.widen ?_));rintro x ((hx|hx)|hx)
     · exact A4 (A3 (A3 hx))
     · have e:=hb.sub.2.2 hx;simp only[A6] at e
       rcases e with rfl|e
       · exact A3 rfl
       · exact A4 (A3 (A4 e))
     · exact A4 (A4 hx)
theorem em {R:ℕ->ℕ}(hR:RR R)(h5:∀ d a b,(R a=0∨R b=0)->Al R d a b)(u:∀ x,R x≠2){K:ℕ}:∀ (fuel k t z:ℕ) (v:Y W) (S:I ℕ), look1 l m g K fuel k t z v=false->StOk P T l k t z v S->(∀ w∈v,w.r=R w.s) -> ∀ k'≤ k,LiveGt R (m3 v) m T k' t S->a0 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))->False:=by
 intro fuel
 induction fuel with
 | zero =>intro k t z v S h hs _ k' hk hl hmW;change g3 (pos t) l (k+1 - t) v=false at h;have n:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (g8 E3)⟩;rw[t9,j7 X hs n hk] at h;exact Bool.noConfusion h
 | succ fuel ih =>
  intro k t z v S h hs hcod k' hk hl hmW
  change(@Bool.rec (λ_=>J) (fv t l (k+1 - t) v (λ y=>@Bool.rec (λ_=>J) (mv (look l m g K) l m g k t z v y) true
    (jk (m3 v) (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) (k4 v) z v ax))) (g3 (pos t) l (k+1 - t) v) (Nat.ble (k4 v) 1):J)=false at h
  rw[bR,t9] at h;simp only[n7] at h
  cases h0:Nat.ble v.length 1 with
  | true =>have n:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (g8 E3)⟩;rw[h0,B4,j7 X hs n hk] at h;exact Bool.noConfusion h
  | false =>
   rw[h0,cond_false] at h
   have h2:2≤ v.length:=by by_contra hc;rw[B9 (by omega)] at h0;simp at h0
   have n:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (g8 E3)⟩;obtain⟨y,h4,h3⟩:=m9 X hs n hk;have hy:=(h4 _).symm.trans h;beta_reduce at hy;obtain⟨h8,h9⟩:=or_false' X hy;refine ku X hR h5 u ih hs hcod h2 hk hl hmW h3 h9 λ k0 d a b S1 hk' ha hb' hlt hb hl1=>?_;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;have h1:=hs.rep.card
   exact aa0 X hs n (by omega) rfl rfl (NK.sizeB h1 n hk hb hl1 h3) hb hl1 hlt (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs;have h6:wa.r≠0:=by rw[hcod wa hwa,hax];exact ha
    have h7:wc.r≠0:=by rw[hcod wc hwc,hcy];exact hb'
    exact kw hp (dj (C1 hwa) h6) (dj (C1 hwc) h7) (λ e=>hb.1 (by rw[<-hax,<-hcy];exact congrArg V_meta_97174__k15.X.s e))) h8
end sound
noncomputable section
end
noncomputable section
def ae7 (l m g K H ph k t z:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) (fv t l (Nat.sub (Nat.succ k) t) v (λ y => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true (fj (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) (k4 v) z v (λ h xs=>dr H h (fs xs))))) true (Nat.ble (k4 v) 1)
def ab2 (l m g B K t p H ph:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (c7 (λ z r=>ae7 l m g K H ph K t z r) g (λ h=>h v) (Nat.sub B (df v))) (Nat.ble (k4 v) (Nat.sub (Nat.succ K) t))) (qr p v)
def ag (l m g K H ph k t z:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) (fv t l (Nat.sub (Nat.succ k) t) v (λ y => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true (ab H (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) (k4 v) z v ax))) true (Nat.ble (k4 v) 1)
def bh (l m g B K t p H ph:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (c7 (λ z r=>ag l m g K H ph K t z r) g (λ h=>h v) (Nat.sub B (df v))) (Nat.ble (k4 v) (Nat.sub (Nat.succ K) t))) (qr p v)
end
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma ul (hR:RR R)(h5:∀ d a b,(R a=0∨R b=0)->Al R d a b)(h1:∀ x,R x≠2){K k t z:ℕ}{v:Y W}{S:I ℕ}{M:Y (ℕ × ℕ)}(hM:mFull M=true)(h:∀ p∈M,ae7 l m g K p.1 p.2 k t z v=false)(hs:StOk P T l k t z v S)(h2:∀ w∈v,w.r=R w.s)(h4:m3 v=0){k':ℕ}(hk:k'≤ k)(hl:Live Z0 m T k' t S)(h7:a0 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))):False:=by
 simp only[mFull,B2,D5,L6,F9] at hM;obtain⟨q3,p0,h8,q6⟩:=hM
 have un:∀ p∈M,2≤ v.length∧fv t l (k+1 - t) v (λ y =>
   @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
   (fj (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (λ h xs=>dr p.1 h (fs xs))))=false:=by
  intro p hp;have h:=h p hp
  change(@Bool.rec (λ_=>J) (fv t l (k+1 - t) v (λ y =>
   @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
   (fj (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) (k4 v) z v (λ h xs=>dr p.1 h (fs xs))))) true (Nat.ble (k4 v) 1):J)=false at h
  rw[bR,t9] at h;simp only[n7] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw[h0] at h;simp at h
  | false =>rw[h0,cond_false] at h;refine⟨?_,h⟩;by_contra hc;rw[B9 (by omega)] at h0;simp at h0
 have n:Min Z0 m T k' t S:=⟨hl,h7.mono (g8 E3)⟩;obtain⟨y,q2,q0⟩:=m9 X hs n hk;have q1:=λ p hp=>(q2 _).symm.trans (un p hp).2;have h6:LiveGt R (m3 v) m T k' t S:=by rw[h4];exact hl.toGt0 n.2
 refine ku X hR h5 h1 (K:=K) (f:=look1 l m g K K) (em X hR h5 h1 (K:=K) K) hs h2 (un p0 h8).1 hk h6 h7 q0 ?_ ?_
 · have:=(or_false' X (q1 p0 h8)).2;rw[bR,q6,cond_true] at this;exact this
 · intro k0 d a b S1 hk' ha hb' _ hbi hl1;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;have h3:=hs.rep.card;obtain⟨p,q7,h9⟩:=q3 ((a+b) % MM) (Nat.mod_lt _ (by decide));rw[<-ai9] at h9
   exact vt X hs n (by omega) rfl rfl (NK.sizeB h3 n hk hbi hl1 q0) hbi hl1 (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs;have q4:wa.r≠0:=by rw[h2 wa hwa,hax];exact ha
    have q5:wc.r≠0:=by rw[h2 wc hwc,hcy];exact hb'
    have q8:=mu hp
    have:Std.Symm (λ u w:V_meta_97174__k15.X=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)) :=
     ⟨λ u w h e=>(h (by rw[Nat.add_comm];exact e)).symm⟩
    exact(q8.imp (S:=λ u w=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)) λ h e=>A3 (h e)).forall
     (dj (C1 hwa) q4) (dj (C1 hwc) q5)
     (λ e=>hbi.1 (by rw[<-hax,<-hcy];exact congrArg V_meta_97174__k15.X.s e)) (by change hb p.1 (wa.s+wc.s)=true;rw[hax,hcy];exact h9)) (or_false' X (q1 p q7)).1
lemma y3 (hR:RR R)(h7:∀ d a b,(R a=0∨R b=0)->Al R d a b)(n:∀ x,R x≠2){K k t z:ℕ}{v:Y W}{S:I ℕ}{H:ℕ}(h:ag l m g K H 1 k t z v=false)(hs:StOk P T l k t z v S)(j:∀ w∈v,w.r=R w.s){k':ℕ}(hk:k'≤ k)(u:Live R m T k' t S)(h5:a0 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))):False:=by
 change(@Bool.rec (λ_=>J) (fv t l (k+1 - t) v (λ y =>
  @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (mv (look l m g K) l m g k t z v y) (Nat.beq 1 1)) true
   (ab H (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) (k4 v) z v ax))) true (Nat.ble (k4 v) 1):J)=false at h
 rw[bR,t9] at h;simp only[n7] at h
 cases h0:Nat.ble v.length 1 with
 | true=>rw[h0] at h;simp at h
 | false =>
  rw[h0,cond_false] at h;have h1:2≤ v.length:=by by_contra hc;rw[B9 (by omega)] at h0;simp at h0
  have e:Min Z0 m T k' t S:=⟨u.toZ0,h5.mono (g8 E3)⟩;obtain⟨y,h4,h6⟩:=m9 X hs e hk;have hy:=(h4 _).symm.trans h;beta_reduce at hy;have h3:=(or_false' X hy).2;rw[bR,D9,cond_true] at h3;exact ji X hR (λ hR'=>je X K hR') hs ⟨λ w hw=>A4 (A4 (j w hw)),λ w hw h2=>absurd ((j w hw).symm.trans h2) (n w.s),λ h=>absurd rfl h⟩ h1 h3 k' hk (t7 u e.2) e.2 (h6.imp id λ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
lemma y0 (hR:RR R)(q1:∀ d a b,(R a=0∨R b=0)->Al R d a b)(h6:∀ x,R x≠2){K k t z:ℕ}{v:Y W}{S S1:I ℕ}{H:ℕ}{k0:ℕ}{d:J}{a b:ℕ}(h:ag l m g K H ph k t z v=false)(hh:hb H (op d a b)=true)(hs:StOk P T l k t z v S)(h2:∀ w∈v,w.r=R w.s)(q8:m3 v=0)(hk:k0+1≤ k)(ha:R a≠0)(q5:R b≠0)(h1:Bi Z0 d a b S S1)(h3:LiveGt R (op d a b) m T k0 t S1)(h8:a0 m T (k0+1) t (C m ({x|R x≠0}∪(S:Set ℕ)))):False:=by
 change(@Bool.rec (λ_=>J) (fv t l (k+1 - t) v (λ y =>
  @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
   (ab H (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) (k4 v) z v ax))) true (Nat.ble (k4 v) 1):J)=false at h
 rw[bR,t9] at h;simp only[n7] at h
 cases h0:Nat.ble v.length 1 with
 | true=>rw[h0] at h;simp at h
 | false =>
  rw[h0,cond_false] at h
  have hl:Live Z0 m T (k0+1) t S:=by obtain⟨q2,U,rfl,rfl,q3⟩:=h1;exact .bi q2 q3 h3.toZ0
  have h4:Min Z0 m T (k0+1) t S:=⟨hl,h8.mono (g8 E3)⟩;obtain⟨y,q0,a3⟩:=m9 X hs h4 hk;have hy:=(q0 _).symm.trans h;beta_reduce at hy;have a1:=(or_false' X hy).1;obtain⟨k1,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;have h7:=hs.rep.card
  obtain⟨z',r,hf,a2,h5⟩:=tj X hs h4 (by omega) rfl rfl (NK.sizeB h7 h4 hk h1 h3.toZ0 a3) h1 h3.toZ0 hh (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
   subst hxs;have q4:wa.r≠0:=by rw[h2 wa hwa,hax];exact ha
   have q6:wc.r≠0:=by rw[h2 wc hwc,hcy];exact q5
   exact kw hp (dj (C1 hwa) q4) (dj (C1 hwc) q6) (λ e=>h1.1 (by rw[<-hax,<-hcy];exact congrArg V_meta_97174__k15.X.s e))) a1
  have q7:R (op d a b)=0:=by
   by_contra hne;refine h8 k0 t le_rfl (by omega) (by omega) (h3.toZ0.steps.widen λ x hx=>?_);have n:=h1.sub.2.2 hx;simp only[A6] at n
   rcases n with rfl|n
   · exact A3 (A3 hne)
   · exact A3 (A4 n)
  have h9:m3 r≤ op d a b:=mq λ w hw hr0=>by
   rcases h5 w hw with ⟨e1,_⟩|hwv
   · omega
   · have a4:w.s≤ m3 v:=en hwv hr0;omega
  refine em X hR q1 h6 (K:=K) K k1 t z' r S1 hf a2 ?_ k0 (by omega) (h3.mono h9) ?_
  · intro w hw;rcases h5 w hw with ⟨e1,e2⟩|hwv
    · rw[e1,e2,q7]
    · exact h2 w hwv
  · intro q u hu' hq hqt hs';refine h8 (q+1) u hu' (by omega) (by omega) (.bi (d:=d) (a:=a) (b:=b) (A3 (A4 h1.sub.1)) (A3 (A4 h1.sub.2.1)) (hs'.widen ?_));rintro x ((hx|hx)|hx)
    · exact A4 (A3 (A3 hx))
    · have n:=h1.sub.2.2 hx;simp only[A6] at n
      rcases n with rfl|n
      · exact A3 rfl
      · exact A4 (A3 (A4 n))
    · exact A4 (A4 hx)
end sound
noncomputable def chk (E Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool := (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => ya (ee l P m (u5 E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => w6 (pos t) l v 0 (λ r=>ab2 l m g B K t p H ph r))) (pwr E Z)) (pL (Q.map λ e=>16+(K - t - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma rejectMinimumS {Q:Y (ℕ × ℕ)}{Z L k t:ℕ}{S:I ℕ}(hp:pOk Z Q=true)(hL:L≤ 15)(hk:k< L)(hI:∀ e∈Q,∀ q u,u≤ t->q< e.2+u->¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1)))(h6:(S:Set ℕ)⊆WZ [] Z)(hl:Live Z0 (mz Z) (tz Z) k t S)(lower:a0 (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z)))(M:Y (ℕ × ℕ))(b2:mFull M=true)(q3:∀ p∈M,chk [] Q Z (L-1) t p.1 p.2=false):False:=by
 classical
 simp only[pOk,B2,E8,D5] at hp;obtain⟨⟨c4,g1⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,D9] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,C0,C2]
 have b1:∀ e∈([]:Y (ℕ × ℕ)),e∈six:=by simp
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,lower.mono (g8 h6)⟩
 have b3:∀ x∈S,x&&&mz Z=x:=by intro x hx;obtain⟨w,_,rfl⟩:=h6 hx;rw[C0,C2]
 obtain⟨h0,h1⟩:=hm.proper hT (nb c4) (nb g1) b3
 have h7:∀ e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:=by intro e he;obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨A5 a,nb b,nb c⟩
 have c3:∀ e∈Q,∀ q u,u≤ t->q< e.2+u ->
   ¬ Steps (mz e.1) (tz Z&&&mz e.1) q u (C (mz e.1) (Im (mz e.1) S)):=by
  intro e he q u hu hq hs;have h3:=(h7 e he).1;rw[ah h3] at hs;exact hI e he q u hu hq (hs.widen (g8 (ye h3 h6)))
 have u1:=hm.size.2;have g2:pwr [] Z=0∨pwr [] Z∈S:=A3 rfl;obtain⟨a1,a2,a3⟩:=ib (lz Z) (PZ Q) (mz Z) (u5 []);set v:=(ee (lz Z) (PZ Q) (mz Z) (u5 [])).filter (λ w=>decide (w.s∈S)) with hv;have d:v.Sublist (ee (lz Z) (PZ Q) (mz Z) (u5 [])):=F5
 have c2:(v.map W.s).Nodup:=by rw[List.Nodup,F6];exact(a1.sublist d).imp λ h=>Nat.ne_of_gt h
 have n:ai v S:=by
  refine⟨c2,J6 λ x=>?_⟩;rw[G1,B1];constructor
  · rintro ⟨w,hw,rfl⟩;rw[hv,D6] at hw;simpa using hw.2
  · intro hx;obtain⟨w,hw,rfl⟩:=h6 hx;obtain⟨w',hw',e⟩:=a3 w hw (λ e=>h0 (e ▸ hx)) (λ e=>h1 (e ▸ hx));exact⟨w',by rw[hv,D6];exact⟨hw',by simpa[e] using hx⟩,e⟩
 have h8:∀ w∈v,WOk (PZ Q) w:=by intro w hw;obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact tg _ _ _
 have q5:∀ w∈v,w.r=RZ [] Z w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);have:x&&&mz Z∈WZ [] Z:=⟨x,hx,rfl⟩;change 3=RZ [] Z (x&&&mz Z);rw[RZ,if_pos this]
 have h9:∀ w∈v,bk (lz Z) w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);exact dy (jr b1 hx) Z
 have h5:(PZ Q).length=Q.length:=by simp[PZ]
 have h4:∀ j< (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1∧Q.getD j (0,L - 1)∈Q:=by intro j hj;rw[h5] at hj;simp[PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ_=>16)) (tz Z):=by
  refine⟨λ i hi=>v7 Z i hi,λ j hj=>?_,?_⟩
  · obtain⟨e1,e2⟩:=h4 j hj;have h3:=h7 _ e2;rw[e1,ah h3.1];exact h3
  · rw[vx,G4,h5];refine i8 λ j hj=>?_;rw[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have q4:Cl (PZ Q) (tz Z) (L - 1) t (λ j=>L - 1 - t - (Q.getD j (0,L - 1 - t)).2) S:=by
  intro j hj q u hu hq;obtain⟨e1,e2⟩:=h4 j hj;have a4:j< Q.length:=by simpa[PZ] using hj
  have b0:Q.getD j (0,L-1-t)=Q.getD j (0,L-1):=by simp[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem a4]
  change q+(L-1-t-(Q.getD j (0,L-1-t)).2)+t< L-1+u at hq;rw[b0] at hq;rw[e1];exact c3 _ e2 q u hu (by omega)
 have c1:=ap X n h8 q4 hm (by omega)
 have q8:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - t - e.2)) - df v) v S:=by
  have q1:∀ w∈v,SpOk (lz Z) w:=λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact jf _ _ _
  refine⟨n,h8,h9,q1,_,λ j _=>by omega,q4,?_⟩
  rw[ng h8,aj4,ad];intro j hj;have:=c1 j hj;omega
 have q6:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:=by intro i hli;right;rw[m4];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=v7 Z i hli;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=n.mem.1 hw;exact⟨w',hw',by rw[c8,hli,t9,hs];rfl⟩
 have u0:=hm.size.1;have c0:=n.card
 have q2:Nat.ble (k4 v) (Nat.sub (Nat.succ (L - 1)) t)=true:=B9 (by
  rw[n7];change v.length≤ L - 1+1 - t;omega)
 have q7:qr (pwr [] Z) v=true:=ml (g2.imp id λ h=>n.mem.1 h)
 have all:∀ p∈M,ae7 (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map λ e=>16+(L - 1 - t - e.2)) - df v) v=false:=by intro p hpM;have h2:=q3 p hpM;simp only[chk,t6,p5] at h2;have h3:=y7 (by simp) h2 v d q6;simp only[ab2,bR,q7,q2,B4] at h3;exact j8 X (f:=λ z r=>ae7 (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (λ h=>rfl) q8 hm (by omega) h3
 have q0:m3 v=0:=dm λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);simp[yb,te]
 refine ul X (yf [] Z) (pt [] Z) (λ x=>by simp only[RZ];split_ifs<;>omega) b2 all q8 q5 q0 (by omega) hl ?_
 intro q u hu hq hqt hs;rw[gy] at hs;refine lower q u hu hq hqt (hs.widen ?_);rintro x ((hx|hx)|hx)
 · exact A3 hx
 · exact A3 (h6 hx)
 · exact A4 hx
noncomputable def chkSym (E Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool := (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => ya (ee l P m (u5 E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => w6 (pos t) l v 0 (λ r=>bh l m g B K t p H ph r))) (pwr E Z)) (pL (Q.map λ e=>16+(K - t - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma rejectMinimumS2 {Q:Y (ℕ × ℕ)}{Z L k t:ℕ}{S:I ℕ}(P:ℕ->ℕ)(u1:∀ x,P (P x)=x)(y1:∀ d a b,P (op d a b)=op d (P a) (P b))(u3:∀ a,P (a^^^mz Z)=P a^^^mz Z)(hT:P (tz Z)=tz Z)(v4:∀ x∈WZ [] Z,P x∈WZ [] Z)(hp:pOk Z Q=true)(hL:L≤ 15)(hk:k< L)(hI:∀ e∈Q,∀ q u,u≤ t->q< e.2+u->¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1)))(w0:(S:Set ℕ)⊆WZ [] Z)(hl:Live Z0 (mz Z) (tz Z) k t S)(lower:∀ j< k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))(M:Y (ℕ × ℕ))(q6:∃ p0∈M,Nat.beq p0.2 1=true)(q5:∀ d:J,∀ a∈WZ [] Z,∀ b∈WZ [] Z,a≠b->op d a b≤ P (op d a b)->∃ p∈M,hb p.1 (op d a b)=true)(c4:∀ p∈M,chkSym [] Q Z (L - 1) t p.1 p.2=false):False:=by
 simp only[pOk,B2,E8,D5] at hp;obtain⟨⟨b1,b2⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,D9] at h;simp at h
 have w1:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,C0,C2]
 classical
 have q0:∀ e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:=by intro e he;obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨A5 a,nb b,nb c⟩
 have h6:(PZ Q).length=Q.length:=by simp[PZ]
 have h5:∀ j< (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1∧Q.getD j (0,L - 1)∈Q:=by intro j hj;rw[h6] at hj;simp[PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ_=>16)) (tz Z):=by
  refine⟨λ i hi=>v7 Z i hi,λ j hj=>?_,?_⟩
  · obtain⟨e1,e2⟩:=h5 j hj;have h3:=q0 _ e2;rw[e1,ah h3.1];exact h3
  · rw[vx,G4,h6];refine i8 λ j hj=>?_;rw[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have q4:∀ (S0:I ℕ) (hS0:(S0:Set ℕ)⊆WZ [] Z) (h9:Live Z0 (mz Z) (tz Z) k t S0),
   ∃ v:Y W,StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - t - e.2)) - df v) v S0 ∧
    (∀ w∈v,w.r=RZ [] Z w.s)∧m3 v=0 ∧
    ∀ p∈M,ag (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1) p.1 p.2 (L - 1) t
     (pL (Q.map λ e=>16+(L - 1 - t - e.2)) - df v) v=false:=by
  intro S0 hS0 h9;have hm:Min Z0 (mz Z) (tz Z) k t S0:=⟨h9,(a0.of_sol lower).mono (g8 hS0)⟩;obtain⟨a1,a2,a3⟩:=ib (lz Z) (PZ Q) (mz Z) (u5 [])
  have c2:∀ y∈S0,y&&&mz Z=y:=λ y hy=>by
   obtain⟨u,_,rfl⟩:=hS0 hy;rw[C0,C2]
  obtain⟨v2,v3⟩:=hm.proper w1 (nb b1) (nb b2) c2;set v:=(ee (lz Z) (PZ Q) (mz Z) (u5 [])).filter (λ w=>decide (w.s∈S0)) with hv;have n:v.Sublist (ee (lz Z) (PZ Q) (mz Z) (u5 [])):=F5
  have x2:(v.map W.s).Nodup:=by rw[List.Nodup,F6];exact(a1.sublist n).imp λ h=>Nat.ne_of_gt h
  have h1:ai v S0:=by
   refine⟨x2,J6 λ x=>?_⟩;rw[G1,B1];constructor
   · rintro ⟨w,hw,rfl⟩;rw[hv,D6] at hw;simpa using hw.2
   · intro hx;obtain⟨w,hw,rfl⟩:=hS0 hx;obtain⟨w',hw',e⟩:=a3 w hw (λ e=>v2 (e ▸ hx)) (λ e=>v3 (e ▸ hx));exact⟨w',by rw[hv,D6];exact⟨hw',by simpa[e] using hx⟩,e⟩
  have q1:∀ w∈v,WOk (PZ Q) w:=λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (n.subset hw);exact tg _ _ _
  have h0:∀ w∈v,w.r=RZ [] Z w.s:=λ w hw=>by
   obtain⟨x,hx,rfl⟩:=a2 w (n.subset hw);have b0:x&&&mz Z∈WZ [] Z:=⟨x,hx,rfl⟩;change 3=RZ [] Z (x&&&mz Z);rw[RZ,if_pos b0]
  have q7:∀ w∈v,bk (lz Z) w.s:=λ w hw=>by
   obtain⟨x,hx,rfl⟩:=a2 w (n.subset hw);exact dy (jr (by simp) hx) Z
  have c0:∀ w∈v,SpOk (lz Z) w:=λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (n.subset hw);exact jf _ _ _
  have x8:∀ e∈Q,∀ q u,u≤ t->q< e.2+u->¬ Steps (mz e.1) (tz Z&&&mz e.1) q u (C (mz e.1) (Im (mz e.1) S0)):=by intro e he q u hu hq hs;have h3:=(q0 e he).1;rw[ah h3] at hs;exact hI e he q u hu hq (hs.widen (g8 (ye h3 hS0)))
  have g1:Cl (PZ Q) (tz Z) (L - 1) t (λ j=>L - 1 - t - (Q.getD j (0,L - 1 - t)).2) S0:=by
   intro j hj q u hu hq;obtain⟨e1,e2⟩:=h5 j hj;have u4:j< Q.length:=by simpa[PZ] using hj
   have v1:Q.getD j (0,L - 1 - t)=Q.getD j (0,L - 1):=by simp[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem u4]
   change q+(L - 1 - t - (Q.getD j (0,L - 1 - t)).2)+t< L - 1+u at hq;rw[v1] at hq;rw[e1];exact x8 _ e2 q u hu (by omega)
  have q8:=ap X h1 q1 g1 hm (by omega)
  have h4:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - t - e.2)) - df v) v S0:=by
   refine⟨h1,q1,q7,c0,_,λ j _=>by omega,g1,?_⟩
   rw[ng q1,aj4,ad];intro j hj;have:=q8 j hj;omega
  have g2:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:=by intro i hli;right;rw[m4];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=v7 Z i hli;obtain⟨w,hw,hs⟩:=h9.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=h1.mem.1 hw;exact⟨w',hw',by rw[c8,hli,t9,hs];rfl⟩
  have z0:=hm.size.1;have x1:=h1.card;have c3:Nat.ble (k4 v) (Nat.sub (Nat.succ (L - 1)) t)=true:=B9 (by rw[n7];change v.length≤ L - 1+1 - t;omega);have u0:qr (pwr [] Z) v=true:=ml (A3 rfl);refine⟨v,h4,h0,dm λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (n.subset hw);simp[yb,te],λ p b3=>?_⟩
  have h2:=c4 p b3;simp only[chkSym,t6,p5] at h2;have h3:=y7 (by simp) h2 v n g2;simp only[bh,bR,u0,c3,B4] at h3;exact j8 X (f:=λ z r=>ag (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (λ h=>rfl) h4 hm (by omega) h3
 have q2:∀ S0:I ℕ,(S0:Set ℕ)⊆WZ [] Z ->
   a0 (mz Z) (tz Z) k t (C (mz Z) ({x|RZ [] Z x≠0}∪(S0:Set ℕ))):=by
  intro S0 hS0;refine(a0.of_sol lower).mono (g8 ?_);rw[gy];exact L2 Set.Subset.rfl hS0
 have h7:∀ x,RZ [] Z x≠2:=λ x=>by simp only[RZ];split_ifs<;>omega
 rcases rt P u1 y1 u3 hT v4 w0 hl (a0.of_sol lower) with ⟨S0,hS0,hlR⟩|⟨S0,hS0,k0,d,a,b,S1,hk0,haW,hbW,q8,hbi,hl1⟩
 · obtain⟨v,h4,h0,_,h8⟩:=q4 S0 hS0 hlR.toZ0;obtain⟨p0,b1,b2⟩:=q6;have u2:p0.2=1:=A5 b2;have q3:=h8 p0 b1;rw[u2] at q3;exact y3 X (yf [] Z) (pt [] Z) h7 q3 h4 h0 (by omega) hlR (q2 S0 hS0)
 · have h9:Live Z0 (mz Z) (tz Z) k t S0:=by
    subst hk0;obtain⟨w2,U,rfl,rfl,x0⟩:=hbi;exact .bi w2 x0 hl1.toZ0
   obtain⟨v,h4,h0,a4,h8⟩:=q4 S0 hS0 h9;obtain⟨p,b3,y2⟩:=q5 d a haW b hbW hbi.1 q8;have c1:∀ x,x∈WZ [] Z->RZ [] Z x≠0:=by intro x hx;change x∈{y|RZ [] Z y≠0};rw[gy];exact hx
   subst hk0;exact y0 X (yf [] Z) (pt [] Z) h7 (h8 p b3) y2 h4 h0 a4 (by omega) (c1 a haW) (c1 b hbW) hbi hl1 (q2 S0 hS0)
noncomputable section
def nq (p q:y6)(l m g K H ph k t z:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) (fv t l (Nat.sub (Nat.succ k) t) v (λ y => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (mv p l m g k t z v y) (Nat.beq ph 1)) true (ab H (q (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) (k4 v) z v ax))) true (Nat.ble (k4 v) 1)
def u6 (p0 q0:y6)(l m g B K t p H ph:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (c7 (λ z r=>nq p0 q0 l m g K H ph K t z r) g (λ h=>h v) (Nat.sub B (df v))) (Nat.ble (k4 v) (Nat.sub (Nat.succ K) t))) (qr p v)
end
noncomputable def w9 (p0 q0:y6)(E Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool := (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => ya (ee l P m (u5 E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => w6 (pos t) l v 0 (λ r=>u6 p0 q0 l m g B K t p H ph r))) (pwr E Z)) (pL (Q.map λ e=>16+(K - t - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma cm (E Q:Y (ℕ × ℕ))(Z K t H d:ℕ) : w9 (look (lz Z) (mz Z) (pL (Q.map λ_=>16)) K) (look1 (lz Z) (mz Z) (pL (Q.map λ_=>16)) K K) E Q Z K t H d = chkSym E Q Z K t H d:=by unfold w9 chkSym;simp only[t6,p5];rfl
noncomputable def aj0 (l m g:Nat)(p q:y6):y6:=λ k t z v=>@Bool.rec (λ_=>Bool) (fv t l (Nat.sub (Nat.succ k) t) v (λ y => @Bool.rec (λ_=>Bool) (mv p l m g k t z v y) true (jk (m3 v) (q (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) (k4 v) z v ax))) (g3 (pos t) l (k+1 - t) v) (Nat.ble (k4 v) 1)
lemma rootCachedSym_cut {E Q:Y (ℕ × ℕ)}{Z K t H d:ℕ}{Lq Lp:Y (ℕ × ℕ × ℕ × Y W)}(k:∀ s∈Lq,look1 (lz Z) (mz Z) (pL (Q.map λ_=>16)) K K s.1 s.2.1 s.2.2.1 s.2.2.2=false)(j:∀ s∈Lp,look (lz Z) (mz Z) (pL (Q.map λ_=>16)) K s.1 s.2.1 s.2.2.1 s.2.2.2=false)(h:qm Lq (λ Lq=>qm Lp (λ Lp => (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => ya (ee l P m (u5 E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => w6 (pos t) l v 0 (λ r=>u6 (qi (look l m g K) Lp) (qi (look1 l m g K K) Lq) l m g B K t p H d r))) (pwr E Z)) (pL (Q.map λ e=>16+(K - t - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)))=false) : chkSym E Q Z K t H d=false:=by simp only[md,t6,p5] at h;rw[ba j,ba k] at h;rw[<-cm];unfold w9;simp only[t6,p5];exact h
lemma look1_cut {l m g K n k t z:ℕ}{v:Y W}{Lq Lp:Y (ℕ × ℕ × ℕ × Y W)}(e:∀ s∈Lq,look1 l m g K n s.1 s.2.1 s.2.2.1 s.2.2.2=false)(d:∀ s∈Lp,look l m g K s.1 s.2.1 s.2.2.1 s.2.2.2=false)(h:st l (λ l=>st m (λ m=>st g (λ g=>ya v (λ v=>qm Lq (λ Lq=>qm Lp (λ Lp => aj0 l m g (qi (look l m g K) Lp) (qi (look1 l m g K n) Lq) k t z v))))))=false) : look1 l m g K (n+1) k t z v=false:=by simp only[p5,t6,md] at h;rw[ba d,ba e] at h;exact h
noncomputable def chkSymGen (W0:List ℕ)(Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool := (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => ya (ee l P m W0) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => w6 (pos t) l v 0 (λ r=>bh l m g B K t p H ph r))) 0) (pL (Q.map λ e=>16+(K - t - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma fu {Z:ℕ}{Wset:Set ℕ}{Rfn:ℕ->ℕ}(e:{x|Rfn x≠0}=Wset)(h6:RR Rfn)(h5:∀ d a b,Rfn a=0∨Rfn b=0->Al Rfn d a b)(P:ℕ->ℕ)(n:∀ x,P (P x)=x)(h4:∀ d a b,P (op d a b)=op d (P a) (P b))(q6:∀ a,P (a^^^mz Z)=P a^^^mz Z)(hT:P (tz Z)=tz Z)(h2:∀ x∈Wset,P x∈Wset){k t:ℕ}{S:I ℕ}(hS:(S:Set ℕ)⊆Wset)(hl:Live Z0 (mz Z) (tz Z) k t S)(q4:a0 (mz Z) (tz Z) k t (C (mz Z) Wset)) : (∃ S0:I ℕ,(S0:Set ℕ)⊆Wset∧Live Rfn (mz Z) (tz Z) k t S0) ∨ (∃ S0:I ℕ,(S0:Set ℕ)⊆Wset∧∃ k0 d a b S1,k=k0+1 ∧ a∈Wset∧b∈Wset∧op d a b≤ P (op d a b) ∧ Bi Z0 d a b S0 S1∧LiveGt Rfn (op d a b) (mz Z) (tz Z) k0 t S1):=by
 classical
 by_cases h7:∃ S0:I ℕ,(S0:Set ℕ)⊆Wset∧Live Rfn (mz Z) (tz Z) k t S0
 · exact A3 h7
 · right
   have h1:∀ S0:I ℕ,(S0:Set ℕ)⊆Wset ->
     a0 (mz Z) (tz Z) k t (C (mz Z) ({x|Rfn x≠0}∪(S0:Set ℕ))):=by
    intro S0 u;refine q4.mono (g8 ?_);rw[e];exact L2 Set.Subset.rfl u
   have j:∀ x,Rfn x≠0 ↔ x∈Wset:=by intro x;change x∈{y|Rfn y≠0} ↔ x∈Wset;rw[e]
   let Qbi:ℕ->Prop:=λ g =>
    ∃ S0:I ℕ,(S0:Set ℕ)⊆Wset∧∃ k0 d a b S1,k=k0+1 ∧
     a∈Wset∧b∈Wset∧op d a b=g ∧
     Bi Z0 d a b S0 S1∧LiveGt Rfn g (mz Z) (tz Z) k0 t S1
   have h3:∃ g,Qbi g:=by
    have a3:LiveGt Rfn 0 (mz Z) (tz Z) k t S:=hl.toGt0 (q4.mono (g8 hS))
    rcases gg h6 h5 a3 (h1 S hS) with hR|⟨k0,d,a,b,S1,hk,ha,hb,_,v,z⟩
    · exact absurd ⟨S,hS,hR⟩ h7
    · exact⟨op d a b,S,hS,k0,d,a,b,S1,hk,(j a).1 ha,(j b).1 hb,rfl,v,z⟩
   let g:=Nat.find h3;obtain⟨S0,u,k0,d,a,b,S1,hk,h8,h9,a1,v,z⟩:=L0 h3;refine⟨S0,u,k0,d,a,b,S1,hk,h8,h9,?_,v,a1 ▸ z⟩;have q2:Function.Injective P:=λ x y h=>by have:=congrArg P h;rwa[n,n] at this
   have h0:((S0.image P:I ℕ):Set ℕ)⊆Wset:=by intro x hx;simp only[Finset.coe_image,Set.mem_image,F4] at hx;obtain⟨y,hy,rfl⟩:=hx;exact h2 y (u hy)
   have q1:Bi Z0 d (P a) (P b) (S0.image P) (S1.image P):=by
    obtain⟨q8,U,e1,e2,_⟩:=v;refine⟨q2.ne q8,U.image P,?_,?_,fd _ _ _⟩
    · rw[e1,E5,E5]
    · rw[e2,E5,h4]
   have q3:Live Z0 (mz Z) (tz Z) k0 t (S1.image P):=z.toZ0.map_perm P n h4 q6 hT
   have q5:a0 (mz Z) (tz Z) (k0+1) t (C (mz Z) ({x|Rfn x≠0}∪((S0.image P:I ℕ):Set ℕ))):=by rw[<-hk];exact h1 (S0.image P) h0
   obtain⟨d2,x,y,S2,hx,hy,b0,q0,a2⟩ :=
    bl h6 h5 ⟨(j _).2 (h2 a h8),(j _).2 (h2 b h9)⟩ q1 q3 q5
   have a4:Qbi (op d2 x y):=⟨S0.image P,h0,k0,d2,x,y,S2,hk,(j x).1 hx,(j y).1 hy,rfl,q0,a2⟩;have q7:g≤ op d2 x y:=K1 h3 a4;rw[h4];omega
lemma rejectMinimumS2Gen {W0:Y ℕ}{Q:Y (ℕ × ℕ)}{Z L k t:ℕ}{S:I ℕ}(h6:∀ w∈W0,bk (lz Z) (w&&&mz Z))(P:ℕ->ℕ)(v2:∀ x,P (P x)=x)(z3:∀ d a b,P (op d a b)=op d (P a) (P b))(v4:∀ a,P (a^^^mz Z)=P a^^^mz Z)(hT:P (tz Z)=tz Z)(x1:∀ x,(∃ w∈W0,x=w&&&mz Z)->∃ w∈W0,P x=w&&&mz Z)(hp:pOk Z Q=true)(hL:L≤ 15)(hk:k< L)(hI:∀ e∈Q,∀ q u,u≤ t->q< e.2+u->¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) {x|∃ w∈W0,x=w&&&mz e.1}))(x2:(S:Set ℕ)⊆{x|∃ w∈W0,x=w&&&mz Z})(hl:Live Z0 (mz Z) (tz Z) k t S)(c1:a0 (mz Z) (tz Z) k t (C (mz Z) {x|∃ w∈W0,x=w&&&mz Z}))(M:Y (ℕ × ℕ))(q8:∃ p0∈M,Nat.beq p0.2 1=true)(q7:∀ d:J,∀ a,(∃ w∈W0,a=w&&&mz Z)->∀ b,(∃ w∈W0,b=w&&&mz Z)->a≠b->op d a b≤ P (op d a b)->∃ p∈M,hb p.1 (op d a b)=true)(u2:∀ p∈M,chkSymGen W0 Q Z (L - 1) t p.1 p.2=false):False:=by
 let Wset:ℕ->Set ℕ:=λ z=>{x|∃ w∈W0,x=w&&&mz z};let Rfn:ℕ->ℕ:=λ s=>if s∈Wset Z then 3 else 0;simp only[pOk,B2,E8,D5] at hp;obtain⟨⟨c2,c3⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,D9] at h;simp at h
 have x8:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,C0,C2]
 classical
 have q2:∀ e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:=by intro e he;obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨A5 a,nb b,nb c⟩
 have h9:(PZ Q).length=Q.length:=by simp[PZ]
 have h8:∀ j< (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1∧Q.getD j (0,L - 1)∈Q:=by intro j hj;rw[h9] at hj;simp[PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ_=>16)) (tz Z):=by
  refine⟨λ i hi=>v7 Z i hi,λ j hj=>?_,?_⟩
  · obtain⟨e1,e2⟩:=h8 j hj;have h3:=q2 _ e2;rw[e1,ah h3.1];exact h3
  · rw[vx,G4,h9];refine i8 λ j hj=>?_;rw[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have q6:∀ (S0:I ℕ) (hS0:(S0:Set ℕ)⊆Wset Z) (q1:Live Z0 (mz Z) (tz Z) k t S0),
   ∃ v:Y W,StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - t - e.2)) - df v) v S0 ∧
    (∀ w∈v,w.r=Rfn w.s)∧m3 v=0 ∧
    ∀ p∈M,ag (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1) p.1 p.2 (L - 1) t
     (pL (Q.map λ e=>16+(L - 1 - t - e.2)) - df v) v=false:=by
  intro S0 hS0 q1;have hm:Min Z0 (mz Z) (tz Z) k t S0:=⟨q1,c1.mono (g8 hS0)⟩;obtain⟨a1,a2,a3⟩:=ib (lz Z) (PZ Q) (mz Z) W0
  have u0:∀ y∈S0,y&&&mz Z=y:=λ y hy=>by
   obtain⟨u,_,rfl⟩:=hS0 hy;rw[C0,C2]
  obtain⟨w2,x0⟩:=hm.proper x8 (nb c2) (nb c3) u0;set v:=(ee (lz Z) (PZ Q) (mz Z) W0).filter (λ w=>decide (w.s∈S0)) with hv;have n:v.Sublist (ee (lz Z) (PZ Q) (mz Z) W0):=F5
  have z1:(v.map W.s).Nodup:=by rw[List.Nodup,F6];exact(a1.sublist n).imp λ h=>Nat.ne_of_gt h
  have h5:ai v S0:=by
   refine⟨z1,J6 λ x=>?_⟩;rw[G1,B1];constructor
   · rintro ⟨w,hw,rfl⟩;rw[hv,D6] at hw;simpa using hw.2
   · intro hx;obtain⟨w,hw,rfl⟩:=hS0 hx;obtain⟨w',hw',e⟩:=a3 w hw (λ e=>w2 (e ▸ hx)) (λ e=>x0 (e ▸ hx));exact⟨w',by rw[hv,D6];exact⟨hw',by simpa[e] using hx⟩,e⟩
  have q3:∀ w∈v,WOk (PZ Q) w:=λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (n.subset hw);exact tg _ _ _
  have h1:∀ w∈v,w.r=Rfn w.s:=λ w hw=>by
   obtain⟨x,hx,rfl⟩:=a2 w (n.subset hw);have c0:x&&&mz Z∈Wset Z:=⟨x,hx,rfl⟩;simp only[yb,te,Rfn,if_pos c0]
  have b1:∀ w∈v,bk (lz Z) w.s:=λ w hw=>by
   obtain⟨x,hx,rfl⟩:=a2 w (n.subset hw);exact h6 x hx
  have g1:∀ w∈v,SpOk (lz Z) w:=λ w hw=>by
   obtain⟨x,_,rfl⟩:=a2 w (n.subset hw);exact jf _ _ _
  have z2:∀ e∈Q,∀ q u,u≤ t->q< e.2+u->¬ Steps (mz e.1) (tz Z&&&mz e.1) q u (C (mz e.1) (Im (mz e.1) S0)):=by intro e he q u hu hq hs;have h3:=(q2 e he).1;rw[ah h3] at hs;refine hI e he q u hu hq (hs.widen (g8 ?_));rintro y ⟨a,ha,rfl⟩;obtain⟨w,hw,rfl⟩:=hS0 ha;exact⟨w,hw,by dsimp only;rw[C0,G3 (mz Z),h3]⟩
  have u3:Cl (PZ Q) (tz Z) (L - 1) t (λ j=>L - 1 - t - (Q.getD j (0,L - 1 - t)).2) S0:=by
   intro j hj q u hu hq;obtain⟨e1,e2⟩:=h8 j hj;have w0:j< Q.length:=by simpa[PZ] using hj
   have w1:Q.getD j (0,L - 1 - t)=Q.getD j (0,L - 1):=by simp[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem w0]
   change q+(L - 1 - t - (Q.getD j (0,L - 1 - t)).2)+t< L - 1+u at hq;rw[w1] at hq;rw[e1];exact z2 _ e2 q u hu (by omega)
  have b2:=ap X h5 q3 u3 hm (by omega)
  have h7:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - t - e.2)) - df v) v S0:=by
   refine⟨h5,q3,b1,g1,_,λ j _=>by omega,u3,?_⟩
   rw[ng q3,aj4,ad];intro j hj;have:=b2 j hj;omega
  have u4:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:=by intro i hli;right;rw[m4];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=v7 Z i hli;obtain⟨w,hw,hs⟩:=q1.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=h5.mem.1 hw;exact⟨w',hw',by rw[c8,hli,t9,hs];rfl⟩
  have hsz:=hm.size.1;have z0:=h5.card;have u1:Nat.ble (k4 v) (Nat.sub (Nat.succ (L - 1)) t)=true:=B9 (by rw[n7];change v.length≤ L - 1+1 - t;omega);have v1:qr 0 v=true:=ml (A3 rfl);refine⟨v,h7,h1,dm λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (n.subset hw);simp[yb,te],λ p c4=>?_⟩
  have h2:=u2 p c4;simp only[chkSymGen,t6,p5] at h2;have h3:=y7 (by simp) h2 v n u4;simp only[bh,bR,v1,u1,B4] at h3;exact j8 X (f:=λ z r=>ag (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (λ h=>rfl) h7 hm (by omega) h3
 have h0:{x|Rfn x≠0}=Wset Z:=by ext x;simp[Rfn]
 have b0:RR Rfn:=by
  intro d a b ha hb h
  have h3:∀ x,Rfn x≠0->Rfn x=3:=by intro x hx;simp only[Rfn] at hx⊢;split_ifs at hx⊢ with hm;rfl;simp at hx
  unfold Al at h;rw[h3 a ha,h3 b hb] at h;cases d<;>simp at h
 have a4:∀ d a b,Rfn a=0∨Rfn b=0->Al Rfn d a b:=by intro d a b h;unfold Al;rcases h with h|h<;>rw[h]<;>cases d<;>simp
 have h4:∀ x,Rfn x≠2:=λ x=>by simp only[Rfn];split_ifs<;>omega
 have q4:∀ S0:I ℕ,(S0:Set ℕ)⊆Wset Z ->
   a0 (mz Z) (tz Z) k t (C (mz Z) ({x|Rfn x≠0}∪(S0:Set ℕ))):=by
  intro S0 hS0;refine c1.mono (g8 ?_);rw[h0];exact L2 Set.Subset.rfl hS0
 rcases fu h0 b0 a4 P v2 z3 v4 hT x1 x2 hl c1 with ⟨S0,hS0,hlR⟩|⟨S0,hS0,k0,d,a,b,S1,hk0,haW,hbW,b2,hbi,hl1⟩
 · obtain⟨v,h7,h1,_,q0⟩:=q6 S0 hS0 hlR.toZ0;obtain⟨p0,c2,c3⟩:=q8;have v3:p0.2=1:=A5 c3;have q5:=q0 p0 c2;rw[v3] at q5;exact y3 X b0 a4 h4 q5 h7 h1 (by omega) hlR (q4 S0 hS0)
 · have q1:Live Z0 (mz Z) (tz Z) k t S0:=by
    subst hk0;obtain⟨y1,U,rfl,rfl,y2⟩:=hbi;exact .bi y1 y2 hl1.toZ0
   obtain⟨v,h7,h1,b3,q0⟩:=q6 S0 hS0 q1;obtain⟨p,c4,hpb⟩:=q7 d a haW b hbW hbi.1 b2;have g2:∀ x,x∈Wset Z->Rfn x≠0:=by intro x hx;change x∈{y|Rfn y≠0};rw[h0];exact hx
   subst hk0;exact y0 X b0 a4 h4 (q0 p c4) hpb h7 h1 b3 (by omega) (g2 a haW) (g2 b hbW) hbi hl1 (q4 S0 hS0)
lemma rootCachedSymGen_cut {W0:Y ℕ}{Q:Y (ℕ × ℕ)}{Z K t H d:ℕ}{Lq Lp:Y (ℕ × ℕ × ℕ × Y W)}(k:∀ s∈Lq,look1 (lz Z) (mz Z) (pL (Q.map λ_=>16)) K K s.1 s.2.1 s.2.2.1 s.2.2.2=false)(j:∀ s∈Lp,look (lz Z) (mz Z) (pL (Q.map λ_=>16)) K s.1 s.2.1 s.2.2.1 s.2.2.2=false)(h:qm Lq (λ Lq=>qm Lp (λ Lp => (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => ya (ee l P m W0) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => w6 (pos t) l v 0 (λ r=>u6 (qi (look l m g K) Lp) (qi (look1 l m g K K) Lq) l m g B K t p H d r))) 0) (pL (Q.map λ e=>16+(K - t - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)))=false) : chkSymGen W0 Q Z K t H d=false:=by simp only[md,t6,p5] at h;rw[ba j,ba k] at h;unfold chkSymGen;simp only[t6,p5];exact h
end BinarySearch
lemma Steps.signCount {m T q u S}(h:Steps m T q u S):u≤ q:=by induction h<;>omega
noncomputable def chk (E Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool := BinarySearch.chk E (Q.map λ e=>(e.1,e.2 - t)) Z K t H ph
lemma ae3 (Z:ℕ)(Q:Y (ℕ × ℕ))(t:ℕ):pOk Z (Q.map λ e=>(e.1,e.2 - t))=pOk Z Q:=by simp only[pOk,List.all_map];rfl
theorem imp_of_live {E Q:Y (ℕ × ℕ)}{Z L k t:ℕ}{S:I ℕ}(hE:E=[]∨∃ e∈six,E=[e]∧Imp [] Z L)(hp:pOk Z Q=true)(hL:L≤ 15)(hI:∀ e∈Q,Imp E e.1 e.2)(hk:k< L)(hS:(S:Set ℕ)⊆C (mz Z) (WZ E Z))(hl:Live Z0 (mz Z) (tz Z) k t S)(z:∀ q< k,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)))(hb:(∃ e∈Q,L≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk E Q Z (L - 1) t p.1 p.2=false):False:=by
 rcases hE with rfl|⟨e0,he0,_⟩
 swap
 · simp[six] at he0
 have h4:=hp;simp only[pOk,B2,E8,D5] at hp;obtain⟨⟨h5,h6⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,D9] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,C0,C2]
 classical
 have h2:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ [] Z):=by
  rintro x (hx|hx)
  · exact hS hx
  · exact A4 hx
 have j:a0 (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z)):=a0.of_sol z;have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,j.mono h2⟩
 have h3:∀ x∈S,x&&&mz Z=x:=by
  intro x hx
  rcases hS hx with ⟨w,_,rfl⟩|h
  · rw[C0,C2]
  · simp at h;rcases h with rfl|rfl<;>simp
 obtain⟨h0,h1⟩:=hm.proper hT (nb h5) (nb h6) h3
 have v:(S:Set ℕ)⊆WZ [] Z:=by
  intro x hx
  rcases hS hx with h|h
  · exact h
  · simp at h;rcases h with rfl|rfl
    · exact absurd hx h0
    · exact absurd hx h1
 rcases hb with ⟨e,he,hle⟩|⟨M,hMf,hchk⟩
 · have d:mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:=by
    obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨A5 a,nb b,nb c⟩
   have h7:=hm.size.2;obtain⟨q',hq',hs'⟩:=hm.const d.1 (by rw[ah d.1];exact d.2.1) (by rw[ah d.1];exact d.2.2);rw[ah d.1] at hs';exact hI e he q' (by omega) (hs'.mono le_rfl (g8 (ye d.1 v)))
 · have n:∀ p∈M,BinarySearch.chk [] (Q.map λ e=>(e.1,e.2 - t)) Z (L - 1) t p.1 p.2=false:=hchk;refine BinarySearch.rejectMinimumS (by rw[ae3];exact h4) hL hk ?_ v hl j M hMf n;intro e' he' q u hu hq hs;obtain⟨e,he,rfl⟩:=B1.1 he';have h8:=hs.signCount;exact hI e he q (by simp only at hq;omega) hs.sol
theorem imp_of {E Q:Y (ℕ × ℕ)}{Z L:ℕ}(n:E=[]∨∃ e∈six,E=[e]∧Imp [] Z L)(z:pOk Z Q=true)(v:L≤ 15)(u:∀ e∈Q,Imp E e.1 e.2)(hb:(∃ e∈Q,L≤ e.2)∨∀ t< L,∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk E Q Z (L - 1) t p.1 p.2=false):Imp E Z L:=by
 intro q hq hsol
 classical
 have d:∃ q,Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)):=⟨q,hsol⟩;have h0:Nat.find d< L:=lt_of_le_of_lt (K1 d hsol) hq;obtain⟨k,hk,t,S,hS,hl⟩:=(L0 d).live;have j:k=Nat.find d:=le_antisymm hk (K1 d (hl.sol.mono le_rfl hS))
 have hm:Min Z0 (mz Z) (tz Z) k t S :=⟨hl,(a0.of_sol λ q' hq'=>Nat.find_min d (by omega)).mono (by rintro x (hx|hx);exact hS hx;exact A4 hx)⟩
 have h1:=hm.size.2
 exact imp_of_live n z v u (by omega) hS hl (λ q' hq'=>Nat.find_min d (by omega))
  (hb.imp id (λ h=>h t (by omega)))
lemma Steps.dual {m T q:ℕ}{S:Set ℕ}(h:Steps m T q 0 S) : (∀ x∈S,x&&&m=x)->T&&&m=T -> Steps m (T^^^m) q 0 ((λ x=>x^^^m) '' S):=by
 generalize hu:(0:ℕ)=u at h
 induction h with
 | done hT =>intro _ _;exact .done ⟨_,hT,rfl⟩
 | un=>omega
 | @bi q0 u0 S0 d a b ha hb _ ih =>
  intro hS hT;have j:a&&&m=a:=hS a ha;have k:b&&&m=b:=hS b hb
  have t:op d a b^^^m=op (!d) (a^^^m) (b^^^m):=by
   apply A7;intro i;have e1:=congrArg (λ x=>x.testBit i) j;have e2:=congrArg (λ x=>x.testBit i) k;simp only[A2] at e1 e2
   cases d<;>simp only[op,K5,J2,B3,B4,B6,A2,C9]
   · cases hm:m.testBit i
     · rw[hm,H1] at e1 e2;rw[<-e1,<-e2];rfl
     · cases a.testBit i<;>cases b.testBit i<;>rfl
   · cases hm:m.testBit i
     · rw[hm,H1] at e1 e2;rw[<-e1,<-e2];rfl
     · cases a.testBit i<;>cases b.testBit i<;>rfl
  have n:∀ x∈insert (op d a b) S0,x&&&m=x:=by
   intro x hx;rcases hx with rfl|hx
   · apply A7;intro i;have e1:=congrArg (λ x=>x.testBit i) j;have e2:=congrArg (λ x=>x.testBit i) k;simp only[A2] at e1 e2
     cases hm:m.testBit i
     · rw[hm,H1] at e1 e2;cases d<;>simp[op,<-e1,<-e2,hm]
     · simp[hm]
   · exact hS x hx
  have e:=ih hu n hT;refine .bi (d:=!d) ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ (e.widen ?_);rintro _ ⟨y,hy,rfl⟩
  rcases hy with rfl|hy
  · exact A3 t
  · exact A4 ⟨y,hy,rfl⟩
lemma dk {W0:Y ℕ}{z L:ℕ}(v:∀ w∈W0,∃ u∈rawP,(w&&&mz z)^^^mz z=u&&&mz z)(h:Imp [] z L) : ∀ q u,u≤ 0->q< (L - 1)+u->¬ Steps (mz z) (tz z) q u (C (mz z) {x|∃ w∈W0,x=w&&&mz z}):=by
 intro q u hu hq hst;have e:u=0:=by omega
 subst e
 have j:∀ x∈C (mz z) {x|∃ w∈W0,x=w&&&mz z},x&&&mz z=x:=by
  rintro x (⟨w,_,rfl⟩|hx)
  · rw[C0,C2]
  · simp at hx;rcases hx with rfl|rfl<;>simp
 have k:tz z&&&mz z=tz z:=by simp only[tz,nl,C0,C2]
 have hd:=hst.dual j k
 have n:Steps (mz z) (tz z^^^mz z) q 0 (C (mz z) (WZ [] z)):=hd.widen (by
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with ⟨w,hw,rfl⟩|hx
  · obtain⟨u0,e,t⟩:=v w hw;exact A3 ⟨u0,by simp[u5,e],t⟩
  · simp at hx;rcases hx with rfl|rfl
    · exact A4 (A4 (by simp))
    · exact A4 (A3 (by simp)))
 have d:∀ {q':ℕ} {S':Set ℕ},Sol Z0 (mz z) (tz z^^^mz z) q' S'->Sol Z0 (mz z) (tz z) (q'+1) S':=by
  intro q' S' hs
  induction hs with
  | done hmem=>exact .un hmem (.done (by simp[Nat.xor_assoc,K4]))
  | un ha _ ih=>exact .un ha ih
  | bi ha hb hal _ ih=>exact .bi ha hb hal ih
 exact h (q+1) (by omega) (d n.sol)
lemma Steps.no_mono_of_dual {W0:Y ℕ}{Z K:ℕ}(hW:∀ w∈W0,∃ u∈rawP,(w&&&mz Z)^^^mz Z=u&&&mz Z)(h2:Imp [] Z (K+1)) : ∀ j< K,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) {x|∃ w∈W0,x=w&&&mz Z}):=by
 intro j hj hsol
 have n:∀ x∈C (mz Z) {x|∃ w∈W0,x=w&&&mz Z},x&&&mz Z=x:=by
  rintro x (⟨w,_,rfl⟩|hx)
  · rw[C0,C2]
  · simp at hx;rcases hx with rfl|rfl<;>simp
 have h4:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,C0,C2]
 have h:∀ {q':ℕ} {S':Set ℕ},Sol Z0 (mz Z) (tz Z) q' S' ->
   (∀ x∈S',x&&&mz Z=x)->Sol Z0 (mz Z) (tz Z^^^mz Z) q' ((λ x=>x^^^mz Z) '' S'):=by
  intro q' S' hs
  induction hs with
  | done hmem=>intro _;exact .done ⟨_,hmem,rfl⟩
  | @un q0 S0 a ha _ ih =>
   intro hS
   have k:∀ x∈insert (a^^^mz Z) S0,x&&&mz Z=x:=by
    intro x hx;rcases hx with rfl|hx
    · apply A7;intro i;have e1:=congrArg (λ y=>y.testBit i) (hS a ha);simp only[A2] at e1
      cases hm:(mz Z).testBit i
      · rw[hm,H1] at e1;simp[B6,A2,<-e1,hm]
      · simp[hm]
    · exact hS x hx
   refine .un (a:=a^^^mz Z) ⟨a,ha,rfl⟩ ((ih k).mono le_rfl ?_);rintro _ ⟨y,hy,rfl⟩
   rcases hy with rfl|hy
   · exact A3 rfl
   · exact A4 ⟨y,hy,rfl⟩
  | @bi q0 S0 d a b ha hb _ _ ih =>
   intro hS;have t:=hS a ha;have v:=hS b hb
   have z:op d a b^^^mz Z=op (!d) (a^^^mz Z) (b^^^mz Z):=by
    apply A7;intro i;have e1:=congrArg (λ x=>x.testBit i) t;have e2:=congrArg (λ x=>x.testBit i) v;simp only[A2] at e1 e2
    cases d<;>simp only[op,K5,J2,B3,B4,B6,A2,C9]
    · cases hm:(mz Z).testBit i
      · rw[hm,H1] at e1 e2;rw[<-e1,<-e2];rfl
      · cases a.testBit i<;>cases b.testBit i<;>rfl
    · cases hm:(mz Z).testBit i
      · rw[hm,H1] at e1 e2;rw[<-e1,<-e2];rfl
      · cases a.testBit i<;>cases b.testBit i<;>rfl
   have k:∀ x∈insert (op d a b) S0,x&&&mz Z=x:=by
    intro x hx;rcases hx with rfl|hx
    · apply A7;intro i;have e1:=congrArg (λ x=>x.testBit i) t;have e2:=congrArg (λ x=>x.testBit i) v;simp only[A2] at e1 e2
      cases hm:(mz Z).testBit i
      · rw[hm,H1] at e1 e2;cases d<;>simp[op,<-e1,<-e2,hm]
      · simp[hm]
    · exact hS x hx
   refine .bi (d:=!d) ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ (fd _ _ _) ((ih k).mono le_rfl ?_);rintro _ ⟨y,hy,rfl⟩
   rcases hy with rfl|hy
   · exact A3 z
   · exact A4 ⟨y,hy,rfl⟩
 have h1:Sol Z0 (mz Z) (tz Z^^^mz Z) j (C (mz Z) (WZ [] Z)):=(h hsol n).mono le_rfl (by
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with ⟨w,hw,rfl⟩|hx
  · obtain⟨u0,h3,h0⟩:=hW w hw;exact A3 ⟨u0,by simp[u5,h3],h0⟩
  · simp at hx;rcases hx with rfl|rfl
    · exact A4 (A4 (by simp))
    · exact A4 (A3 (by simp)))
 have e:∀ {q':ℕ} {S':Set ℕ},Sol Z0 (mz Z) (tz Z^^^mz Z) q' S'->Sol Z0 (mz Z) (tz Z) (q'+1) S':=by
  intro q' S' hs
  induction hs with
  | done hmem=>exact .un hmem (.done (by simp[Nat.xor_assoc,K4]))
  | un ha _ ih=>exact .un ha ih
  | bi ha hb hal _ ih=>exact .bi ha hb hal ih
 exact h2 (j+1) (by omega) (e h1)
def FF : ℕ:=2 ^ MM - 1
lemma ffull : mFull [(FF,1)]=true:=by decide +kernel
noncomputable def okT (E Q:List (ℕ × ℕ))(Z L:ℕ)(ts:List ℕ):Bool:=ts.all (λ t=>!chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q:List (ℕ × ℕ))(e:ℕ × ℕ):Bool:=pOk e.1 Q&&Nat.ble e.2 15&&(Q.any (λ x=>Nat.ble e.2 x.2)||okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q:Y (ℕ × ℕ)}{e:ℕ × ℕ}(d:E=[]∨∃ e'∈six,E=[e']∧Imp [] e.1 e.2)(h:okE E Q e=true)(j:∀ e'∈Q,Imp E e'.1 e'.2):Imp E e.1 e.2:=by
 simp only[okE,okT,B2,F8,F9,D5,L6,E8] at h
 refine imp_of d h.1.1 (G9 h.1.2) j (h.2.imp (λ⟨x,hx,hx2⟩=>⟨x,hx,G9 hx2⟩) λ h t ht =>
  ⟨[(FF,1)],ffull,λ p hp=>?_⟩)
 simp only[B7] at hp;subst hp;exact h t ht
def pr (T:List (ℕ × ℕ))(Z:ℕ):List (ℕ × ℕ):=T.filter (λ e=>Nat.beq (Nat.land Z e.1) Z&&!Nat.beq Z e.1)
lemma okAll {T U:Y (ℕ × ℕ)}(h:U.all (λ e=>okE [] (pr T e.1) e)=true)(d:∀ e∈T,Imp [] e.1 e.2):∀ e∈U,Imp [] e.1 e.2:=λ e he=>imp_okE
 (A3 rfl) (D5.1 h e he) (λ e' h'=>d e' (A9 h'))
lemma apI {E A B:Y (ℕ × ℕ)}(d:∀ e∈A,Imp E e.1 e.2)(hb:∀ e∈B,Imp E e.1 e.2):∀ e∈A++B,Imp E e.1 e.2:=λ e he =>
 (C3.1 he).elim (d e) (hb e)
def cut0 : List (ℕ × ℕ):=[]
lemma bounds0 : ∀ e∈cut0,Imp [] e.1 e.2:=by simp[cut0]
def bzc0:=[(168,6),(200,5),(208,5),(224,7),(292,5),(304,5),(324,6),(352,7),(4164,6),(4356,6),(4368,5),(4416,6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bzl0 : bzc0.all (λ e=>okE [] (pr cut0 e.1) e)=true:=by decide +kernel
def bzc1:=[(8232,6),(8328,6),(8336,5),(8352,6),(12304,5)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma bzl1 : bzc1.all (λ e=>okE [] (pr cut0 e.1) e)=true:=by decide +kernel
def bz:=(bzc0++bzc1)
lemma fe : ∀ e∈bz,Imp [] e.1 e.2:=apI (okAll bzl0 bounds0) (okAll bzl1 bounds0)
def cut1:=(bz)++cut0
lemma bounds1 : ∀ e∈cut1,Imp [] e.1 e.2:=apI (fe) bounds0
def ccc0:=[(36,6),(40,7),(48,6),(68,7),(72,6),(80,6),(96,8),(136,7),(160,8),(192,8),(260,7),(288,8)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma ccl0 : ccc0.all (λ e=>okE [] (pr cut1 e.1) e)=true:=by decide +kernel
def ccc1:=[(320,8),(514,8),(544,8),(1025,8),(1088,8),(2080,8),(2112,8),(4100,7),(4112,6),(4160,7),(4352,7),(8200,7)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma ccl1 : ccc1.all (λ e=>okE [] (pr cut1 e.1) e)=true:=by decide +kernel
def ccc2:=[(8208,6),(8224,7),(8320,7),(12288,6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma ccl2 : ccc2.all (λ e=>okE [] (pr cut1 e.1) e)=true:=by decide +kernel
def cc:=(ccc0++(ccc1++ccc2))
lemma fg : ∀ e∈cc,Imp [] e.1 e.2:=apI (okAll ccl0 bounds1) (apI (okAll ccl1 bounds1) (okAll ccl2 bounds1))
def cut2:=(cc)++cut1
lemma bounds2 : ∀ e∈cut2,Imp [] e.1 e.2:=apI (fg) bounds1
def cdc0:=[(1,9),(2,9),(4,8),(8,8),(16,8),(32,11),(64,11),(128,9),(256,9),(512,9),(1024,9),(2048,9)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cdl0 : cdc0.all (λ e=>okE [] (pr cut2 e.1) e)=true:=by decide +kernel
def cdc1:=[(4096,8),(8192,8)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cdl1 : cdc1.all (λ e=>okE [] (pr cut2 e.1) e)=true:=by decide +kernel
def cd:=(cdc0++cdc1)
lemma fh : ∀ e∈cd,Imp [] e.1 e.2:=apI (okAll cdl0 bounds2) (okAll cdl1 bounds2)
def cut3:=(cd)++cut2
lemma bounds3 : ∀ e∈cut3,Imp [] e.1 e.2:=apI (fh) bounds2
def a5 (t:ℕ)(g:ℕ × ℕ):Prop := ∀ q u,u≤ t->q< g.2+u->¬ Steps (mz g.1) (tz g.1) q u (C (mz g.1) (WZ [] g.1))
lemma a9 {z h t:ℕ}(d:Imp [] z h):a5 t (z,h-t):=by intro q u hu hq st;change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at st;change q< h-t+u at hq;have e:=st.signCount;obtain⟨k,v,S,hk,_,_,hS,hl⟩:=st.liveCount;exact d k (by omega) (hl.sol.mono le_rfl hS)
lemma wl {z b t:ℕ}(ht:1≤ t)(h0:tz z≠0)(h1:tz z≠mz z)(hb:a5 t (z,b))(d:a5 (t - 1) (z,b+1))(no:∀ S:I ℕ,(S:Set ℕ)⊆WZ [] z->Live Z0 (mz z) (tz z) (b+t) t S->False) : a5 t (z,b+1):=by
 intro q u hu hq steps;change q< b+1+u at hq;change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at steps
 by_cases h5:u≤ t - 1
 · exact d q u h5 hq steps
 · have eu:u=t:=by omega
   subst u
   by_cases h4:q< b+t
   · exact hb q t le_rfl h4 steps
   · have eq:q=b+t:=by omega
     subst q;obtain⟨k,v,S,hk,hv,hc,hS,hl⟩:=steps.liveCount
     by_cases h6:v≤ t - 1
     · exact d k v h6 (by omega) (hl.steps.widen hS)
     · have ev:v=t:=by omega
       subst v
       by_cases n:k< b+t
       · exact hb k t le_rfl n (hl.steps.widen hS)
       · have ek:k=b+t:=by omega
         subst k
         have h3:a0 (mz z) (tz z) (b+t) t (C (mz z) (WZ [] z)):=by
          intro q' u' hu1 hq1 hqt hs'
          by_cases h2:u'≤ t - 1
          · exact d q' u' h2 (by omega) hs'
          · have:u'=t:=by omega
            subst u';exact hb q' t le_rfl hq1 hs'
         have hm:Min Z0 (mz z) (tz z) (b+t) t S :=⟨hl,h3.mono (by rintro x (hx|hx);exact hS hx;exact A4 hx)⟩
         have j:∀ x∈S,x&&&mz z=x:=by
          intro x hx
          rcases hS hx with ⟨w,_,rfl⟩|c
          · rw[C0,C2]
          · simp at c;rcases c with rfl|rfl<;>simp
         obtain⟨ha,e⟩:=hm.proper (by simp only[tz,nl,C0,C2]) h0 h1 j;refine no S (λ x hx=>?_) hl
         rcases hS hx with h|c
         · exact h
         · simp at c;rcases c with rfl|rfl
           · exact absurd hx ha
           · exact absurd hx e
noncomputable def d6 (t:ℕ)(cur:List (ℕ × ℕ))(e:ℕ × ℕ):Bool := let Q:=pr cur e.1; pOk e.1 Q&&(e.2+t+1≤ 15)&&!BinarySearch.chk [] Q e.1 (e.2+t) t FF 1
lemma ig {t:ℕ}{k:Y (ℕ × ℕ)}{e:ℕ × ℕ}(ht:1≤ t)(hb:a5 t e)(j:a5 (t - 1) (e.1,e.2+1))(n:∀ x∈k,a5 t x)(d:d6 t k e=true):a5 t (e.1,e.2+1):=by
 rcases e with ⟨z,b⟩
 let Q:=pr k z;change pOk z Q&&decide (b+t+1≤ 15)&&!BinarySearch.chk [] Q z (b+t) t FF 1=true at d;simp only[B2,G8,E8] at d;obtain⟨⟨hp,u⟩,chk⟩:=d;have pn:=hp;simp only[pOk,B2,E8,D5] at pn;obtain⟨⟨p0,p1⟩,_⟩:=pn;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,D9] at h;simp at h
 apply wl ht (nb p0) (nb p1) hb j;intro S sw hl
 have h0:a0 (mz z) (tz z) (b+t) t (C (mz z) (WZ [] z)):=by
  intro q' u' hu1 hq1 hqt hs'
  by_cases v:u'≤ t - 1
  · exact j q' u' v (by omega) hs'
  · have:u'=t:=by omega
    subst u';exact hb q' t le_rfl hq1 hs'
 refine BinarySearch.rejectMinimumS (Q:=Q) (L:=b+t+1) hp u (by omega) ?_ sw hl h0 [(FF,1)] ffull ?_
 · intro x hx;exact n x (A9 hx)
 · intro p hp;simp only[B7] at hp;subst p;simpa using chk
lemma g9 {t:ℕ}{k d:Y (ℕ × ℕ)}(u:1≤ t)(hb:∀ e∈d,a5 t e)(j:∀ e∈d,a5 (t - 1) (e.1,e.2+1))(n:∀ x∈k,a5 t x)(h:d.all (d6 t k)=true) : ∀ e∈d.map (λ x=>(x.1,x.2+1)),a5 t e:=by intro e he;obtain⟨x,hx,rfl⟩:=B1.1 he;exact ig u (hb x hx) (j x hx) n (D5.1 h x hx)
lemma c9 {t:ℕ}{a b:Y (ℕ × ℕ)}(d:∀ e∈a,a5 t e)(h:∀ e∈b,a5 t e) : ∀ e∈a++b,a5 t e :=
 λ e he=>(C3.1 he).elim (d e) (h e)
lemma f9 {t:ℕ}{sub j:Y (ℕ × ℕ)}(h:∀ e∈j,a5 t e)(d:sub.all (λ e=>j.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true) : ∀ e∈sub,a5 t e:=by intro e he;have h1:=D5.1 d e he;rw[F9] at h1;obtain⟨x,hx,h2⟩:=h1;simp only[B2] at h2;have e1:x.1=e.1:=A5 h2.1;have e2:x.2=e.2:=A5 h2.2;have:x=e:=Prod.ext e1 e2;exact this ▸ h x hx
lemma f7 {t:ℕ}{sub j:Y (ℕ × ℕ)}(h:∀ e∈j,a5 t e)(d:sub.all (λ e=>j.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true) : ∀ e∈sub,a5 t (e.1,e.2+1):=by intro e he;have h1:=D5.1 d e he;rw[F9] at h1;obtain⟨x,hx,h2⟩:=h1;simp only[B2] at h2;have e1:x.1=e.1:=A5 h2.1;have e2:e.2+1≤ x.2:=G9 h2.2;intro q u hu hq st;exact h x hx q u hu (by change q< x.2+u;change q< e.2+1+u at hq;omega) (by rwa[e1])
def w3 (i:ℕ):ℕ:=i
def x7 (x:ℕ):ℕ:=x
lemma x9 (x:ℕ):x7 (x7 x)=x:=rfl
lemma af (d:J)(a b:ℕ):x7 (op d a b)=op d (x7 a) (x7 b):=rfl
lemma u7 (a:ℕ):x7 (a^^^mz 0)=x7 a^^^mz 0:=rfl
lemma bj : x7 (tz 0)=tz 0:=by dsimp only [x7]
lemma ab3 {i:ℕ}(_:i< 7):x7 (rawP.getD i 0&&&mz 0)=rawP.getD (w3 i) 0&&&mz 0:=rfl
lemma vs {x:ℕ}(e:x∈WZ [] 0):∃ i< 7,x=rawP.getD i 0&&&mz 0:=by
 obtain⟨w,hw,rfl⟩:=e;simp only[u5,List.map_nil,List.append_nil] at hw;obtain⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hw;have d:rawP.length=7:=by decide
 refine⟨i,by omega,?_⟩;simp[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
lemma jw (x:ℕ)(d:x∈WZ [] 0):x7 x∈WZ [] 0:=d
def cn (M:List (ℕ × ℕ)):Bool := st (mz 0) λ m0=>M.any (λ p=>Nat.beq p.2 1) && (List.range 7).all (λ i=>(List.range 7).all (λ j => let a:=rawP.getD i 0&&&m0;let b:=rawP.getD j 0&&&m0; (Nat.beq a b||M.any (λ p=>hb p.1 (a&&&b))) && (Nat.beq a b||M.any (λ p=>hb p.1 (a|||b)))))
lemma k7 {M:Y (ℕ × ℕ)}(h:cn M=true) : (∃ p0∈M,Nat.beq p0.2 1=true) ∧ (∀ d:J,∀ a∈WZ [] 0,∀ b∈WZ [] 0,a≠b->op d a b≤ x7 (op d a b)->∃ p∈M,hb p.1 (op d a b)=true):=by
 simp only[cn,p5,B2,F9,D5,L6] at h;refine⟨h.1,λ d a ha b hb' hne _=>?_⟩;obtain⟨i,hi,rfl⟩:=vs ha;obtain⟨j,hj,rfl⟩:=vs hb';have k:=h.2 i hi j hj
 have e:Nat.beq (rawP.getD i 0&&&mz 0) (rawP.getD j 0&&&mz 0)=false:=by cases n:Nat.beq (rawP.getD i 0&&&mz 0) (rawP.getD j 0&&&mz 0);rfl;exact absurd (A5 n) hne
 cases d with
 | false=>have hc:=k.1;simp only[e,L1,F9] at hc;simpa[op] using hc
 | true=>have hc:=k.2;simp only[e,L1,F9] at hc;simpa[op] using hc
def a8 : List ℕ:=rawP.map (λ w=>(w&&&mz 0)^^^mz 0)
lemma js {i:ℕ}(d:i< 7):a8.getD i 0=(rawP.getD i 0&&&mz 0)^^^mz 0:=by
 have hl:rawP.length=7:=by decide
 simp only[a8,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem (show i< rawP.length by omega),Option.map_some,L3]
lemma rh : ∀ w∈a8,bk (lz 0) (w&&&mz 0):=by
 intro w hw;simp only[a8,B1] at hw;obtain⟨u,hu,rfl⟩:=hw;have hg:=dy (w:=u) (jr (E:=[]) (by simp) (by simp[u5,hu])) 0;refine⟨λ i j hij h1 h2=>?_,λ i j hij h1 h2=>?_⟩
 · have hi:=(v7 0 i h1).1.1;have hj:=(v7 0 j h2).1.1;have d:=hg.1 i j hij h1 h2;simp only[A2,hi,hj,E6] at d;simp only[A2,B6,hi,hj,E6,d]
 · have hi:=(v7 0 i h1).1.2.1;have hj:=(v7 0 j h2).1.2.1;have d:=hg.2 i j hij h1 h2;simp only[A2,hi,hj,E6] at d;simp only[A2,B6,hi,hj,E6,d]
lemma bq (z:ℕ)(h:mz z&&&mz 0=mz z):∀ w∈a8,∃ u∈rawP,(w&&&mz z)^^^mz z=u&&&mz z:=by
 intro w hw;simp only[a8,B1] at hw;obtain⟨u,hu,rfl⟩:=hw;refine⟨u,hu,?_⟩;apply A7;intro k;have d:=congrArg (λ x=>x.testBit k) h;simp only[A2] at d
 cases e:(mz z).testBit k
 · simp[A2,B6,e]
 · rw[e,H6] at d;simp[A2,B6,e,d]
lemma ew : ∀ w∈a8,∃ u∈rawP,(w&&&mz 0)^^^mz 0=u&&&mz 0 :=
 bq 0 (C2 _)
lemma ci {x:ℕ}(d:∃ w∈a8,x=w&&&mz 0):∃ i< 7,x=a8.getD i 0&&&mz 0:=by
 obtain⟨w,hw,rfl⟩:=d;obtain⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hw;have hl:a8.length=7:=by decide
 refine⟨i,by omega,?_⟩;simp[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
lemma x3 {i:ℕ}(e:i< 7):x7 (a8.getD i 0&&&mz 0)=a8.getD (w3 i) 0&&&mz 0:=by
 have d:w3 i< 7:=by interval_cases i<;>decide
 have h1:a8.getD i 0&&&mz 0=(rawP.getD i 0&&&mz 0)^^^mz 0:=by rw[js e];apply A7;intro k;cases hm:(mz 0).testBit k<;>simp[A2,B6,hm]
 have h2:a8.getD (w3 i) 0&&&mz 0=(rawP.getD (w3 i) 0&&&mz 0)^^^mz 0:=by rw[js d];apply A7;intro k;cases hm:(mz 0).testBit k<;>simp[A2,B6,hm]
 rw[h1,h2,u7,ab3 e]
lemma rs (x:ℕ)(e:∃ w∈a8,x=w&&&mz 0):∃ w∈a8,x7 x=w&&&mz 0:=by
 obtain⟨i,hi,rfl⟩:=ci e;rw[x3 hi];have d:w3 i< 7:=by interval_cases i<;>decide
 have hl:a8.length=7:=by decide
 refine⟨a8[w3 i]'(by omega),List.getElem_mem _,?_⟩;simp[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show w3 i< a8.length by omega)]
def dv (M:List (ℕ × ℕ)):Bool := st (mz 0) λ m0=>M.any (λ p=>Nat.beq p.2 1) && (List.range 7).all (λ i=>(List.range 7).all (λ j => let a:=a8.getD i 0&&&m0;let b:=a8.getD j 0&&&m0;let pa:=a8.getD (w3 i) 0&&&m0;let pb:=a8.getD (w3 j) 0&&&m0; (Nat.beq a b||!Nat.ble (a&&&b) (pa&&&pb)||M.any (λ p=>hb p.1 (a&&&b))) && (Nat.beq a b||!Nat.ble (a|||b) (pa|||pb)||M.any (λ p=>hb p.1 (a|||b)))))
lemma dg {M:Y (ℕ × ℕ)}(h:dv M=true) : (∃ p0∈M,Nat.beq p0.2 1=true) ∧ (∀ d:J,∀ a,(∃ w∈a8,a=w&&&mz 0)->∀ b,(∃ w∈a8,b=w&&&mz 0)->a≠b->op d a b≤ x7 (op d a b)->∃ p∈M,hb p.1 (op d a b)=true):=by
 simp only[dv,p5,B2,F9,D5,L6] at h;refine⟨h.1,λ d a ha b hb' hne hle=>?_⟩;obtain⟨i,hi,rfl⟩:=ci ha;obtain⟨j,hj,rfl⟩:=ci hb';have n:=h.2 i hi j hj;rw[af,x3 hi,x3 hj] at hle
 have e:Nat.beq (a8.getD i 0&&&mz 0) (a8.getD j 0&&&mz 0)=false:=by
  cases t:Nat.beq (a8.getD i 0&&&mz 0) (a8.getD j 0&&&mz 0)
  · rfl
  · exact absurd (A5 t) hne
 cases d with
 | false =>
  have hc:=n.1
  have k:Nat.ble ((a8.getD i 0&&&mz 0)&&&(a8.getD j 0&&&mz 0)) ((a8.getD (w3 i) 0&&&mz 0)&&&(a8.getD (w3 j) 0&&&mz 0))=true :=B9 (by simpa[op] using hle)
  simp only[e,k,J2,L1,F9] at hc;simpa[op] using hc
 | true =>
  have hc:=n.2
  have k:Nat.ble ((a8.getD i 0&&&mz 0)|||(a8.getD j 0&&&mz 0)) ((a8.getD (w3 i) 0&&&mz 0)|||(a8.getD (w3 j) 0&&&mz 0))=true :=B9 (by simpa[op] using hle)
  simp only[e,k,J2,L1,F9] at hc;simpa[op] using hc
def jq:=cut3
lemma r3 : ∀ e∈jq,Imp [] e.1 e.2:=bounds3
def j0:=pr (cut3.map λ e=>(e.1,e.2 - 1)) 0
lemma qj : pOk 0 j0=true:=by decide +kernel
lemma ap5 : ∀ e∈j0,∀ q u,u≤ 0->q< e.2+u -> ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) {x|∃ w∈a8,x=w&&&mz e.1}):=by
 intro e he q u hu hq
 have d:mz e.1&&&mz 0=mz e.1:=by have hp:=qj;simp only[pOk,B2,D5] at hp;exact A5 (hp.2 e he).1.1
 simp only[j0,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact dk (bq x.1 d) (bounds3 x hx) q u hu hq
def a7 (i:ℕ):W:=(ee (lz 0) (PZ j0) (mz 0) a8).getD i dW
lemma v0 {Q:Y (ℕ × ℕ)}{L k t:ℕ}{S:I ℕ}(d:pOk 0 Q=true)(n:L≤ 15)(v:k< L)(j:∀ e∈Q,a5 t e)(sw:(S:Set ℕ)⊆WZ [] 0)(z:Live Z0 (mz 0) (tz 0) k t S)(h:a0 (mz 0) (tz 0) k t (C (mz 0) (WZ [] 0)))(u:BinarySearch.chk [] Q 0 (L - 1) t FF 1=false):False :=
 BinarySearch.rejectMinimumS d n v j sw z h [(FF,1)] ffull (by intro p d;simp only[B7] at d;subst d;exact u)
def ls:=pr (cut3.map λ e=>(e.1,e.2 - 0)) 0
lemma ah5 : ∀ e∈ls,a5 0 e:=by intro e he;simp only[ls,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (bounds3 x hx)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma al8 : BinarySearch.chk [] ls 0 13 0 FF 1=false:=by decide +kernel
def it:=pr (cut3.map λ e=>(e.1,e.2 - 1)) 0
lemma ah6 : ∀ e∈it,a5 1 e:=by intro e he;simp only[it,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (bounds3 x hx)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def k13t1_0 : PLift (BinarySearch.chkSym [] it 0 13 1 0x1000201000200200090200010000200000006021440000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def k13t1_1 : PLift (BinarySearch.chkSym [] it 0 13 1 0x200000000000000000000000000000000004000000060000000000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def k13t1_2 : PLift (BinarySearch.chkSym [] it 0 13 1 0x1000004000000000000000000001000000000000000000000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def k13t1_3 : PLift (BinarySearch.chkSym [] it 0 13 1 0x200000000000000000000002000000000000000000000000008000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def k13t1_4 : PLift (BinarySearch.chkSym [] it 0 13 1 0x100004000000000000000000000000000100000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def k13t1_5 : PLift (BinarySearch.chkSym [] it 0 13 1 0x40000000000000000400 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def k13t1_6 : PLift (BinarySearch.chkSym [] it 0 13 1 0x2000000000000040000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def k13t1_7 : PLift (BinarySearch.chkSym [] it 0 13 1 0x10000000000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def k13t1_8 : PLift (BinarySearch.chkSym [] it 0 13 1 0x40000000000000000000000000000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def k13t1_9 : PLift (BinarySearch.chkSym [] it 0 13 1 0x2000000000000000000000000000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def k13t1_10 : PLift (BinarySearch.chkSym [] it 0 13 1 0x4000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def k13t1_11 : PLift (BinarySearch.chkSym [] it 0 13 1 0x0 1=false):=⟨by decide +kernel⟩
def ac4 : List (ℕ × ℕ):=[(25711794878403088080816552993857086988702811649487268137140224,0),(220855883097298041197912187592864814478435804022102537503015591594688512,0),(105312316776964128244641083026828449668114418236697672266469605376,0),(13164036458569648337239753463117260031431718670876253027349594112,0),(95781336679527386373126240118102503046943701305655296,0),(302231454903657293677568,0),(9444732965739290689536,0),(18446744073709551616,0),(348449143727040986586495598010130648530944,0),(10889035741470030830827987437816582766592,0),(67108864,0),(0,1)]
lemma zd : cn ac4=true:=by decide +kernel
lemma ah2 : ∀ p∈ac4,BinarySearch.chkSym [] it 0 13 1 p.1 p.2=false:=by
 intro p hp;simp only[ac4,A8,B7,E1,E9] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact k13t1_0.down
 · exact k13t1_1.down
 · exact k13t1_2.down
 · exact k13t1_3.down
 · exact k13t1_4.down
 · exact k13t1_5.down
 · exact k13t1_6.down
 · exact k13t1_7.down
 · exact k13t1_8.down
 · exact k13t1_9.down
 · exact k13t1_10.down
 · exact k13t1_11.down
def iu:=pr (cut3.map λ e=>(e.1,e.2 - 2)) 0
lemma ah7 : ∀ e∈iu,a5 2 e:=by intro e he;simp only[iu,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (bounds3 x hx)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def k13t2_0 : PLift (BinarySearch.chkSym [] iu 0 13 2 0x1201004201100204200092202010004200000026021540000048400 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def k13t2_1 : PLift (BinarySearch.chkSym [] iu 0 13 2 0x1000000002040000000000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def k13t2_2 : PLift (BinarySearch.chkSym [] iu 0 13 2 0x200000000000000000000000000000000000000000010000000000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def k13t2_3 : PLift (BinarySearch.chkSym [] iu 0 13 2 0x40000000000004000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def k13t2_4 : PLift (BinarySearch.chkSym [] iu 0 13 2 0x40000000000000000000000000000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def k13t2_5 : PLift (BinarySearch.chkSym [] iu 0 13 2 0x0 1=false):=⟨by decide +kernel⟩
def ac5 : List (ℕ × ℕ):=[(118502065030507961006641191318348110295042764717481849445419353088,0),(324518553667945246725190149210112,0),(220855883097298041197912187592864814478435487109452388211944848871129088,0),(302231454903657360785408,0),(348449143727040986586495598010130648530944,0),(0,1)]
lemma ze : cn ac5=true:=by decide +kernel
lemma ah3 : ∀ p∈ac5,BinarySearch.chkSym [] iu 0 13 2 p.1 p.2=false:=by
 intro p hp;simp only[ac5,A8,B7,E1,E9] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
 · exact k13t2_0.down
 · exact k13t2_1.down
 · exact k13t2_2.down
 · exact k13t2_3.down
 · exact k13t2_4.down
 · exact k13t2_5.down
def iv:=pr (cut3.map λ e=>(e.1,e.2 - 3)) 0
lemma ah8 : ∀ e∈iv,a5 3 e:=by intro e he;simp only[iv,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (bounds3 x hx)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma am1 : BinarySearch.chk [] iv 0 13 3 FF 1=false:=by decide +kernel
def lu:=pr (cut3.map λ e=>(e.1,e.2 - 4)) 0
lemma ah9 : ∀ e∈lu,a5 4 e:=by intro e he;simp only[lu,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (bounds3 x hx)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma am2 : BinarySearch.chk [] lu 0 13 4 FF 1=false:=by decide +kernel
def lv:=pr (cut3.map λ e=>(e.1,e.2 - 5)) 0
lemma ai0 : ∀ e∈lv,a5 5 e:=by intro e he;simp only[lv,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (bounds3 x hx)
lemma am3 : BinarySearch.chk [] lv 0 13 5 FF 1=false:=by decide +kernel
def lw:=pr (cut3.map λ e=>(e.1,e.2 - 6)) 0
lemma ai1 : ∀ e∈lw,a5 6 e:=by intro e he;simp only[lw,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (bounds3 x hx)
lemma am4 : BinarySearch.chk [] lw 0 13 6 FF 1=false:=by decide +kernel
def lx:=pr (cut3.map λ e=>(e.1,e.2 - 7)) 0
lemma ai2 : ∀ e∈lx,a5 7 e:=by intro e he;simp only[lx,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (bounds3 x hx)
lemma am5 : BinarySearch.chk [] lx 0 13 7 FF 1=false:=by decide +kernel
def ly:=pr (cut3.map λ e=>(e.1,e.2 - 8)) 0
lemma ai3 : ∀ e∈ly,a5 8 e:=by intro e he;simp only[ly,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (bounds3 x hx)
lemma am6 : BinarySearch.chk [] ly 0 13 8 FF 1=false:=by decide +kernel
def mc:=pr (cut3.map λ e=>(e.1,e.2 - 9)) 0
lemma ai4 : ∀ e∈mc,a5 9 e:=by intro e he;simp only[mc,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (bounds3 x hx)
lemma am7 : BinarySearch.chk [] mc 0 13 9 FF 1=false:=by decide +kernel
def gb:=pr (cut3.map λ e=>(e.1,e.2 - 10)) 0
lemma ac7 : ∀ e∈gb,a5 10 e:=by intro e he;simp only[gb,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (bounds3 x hx)
lemma ag8 : BinarySearch.chk [] gb 0 13 10 FF 1=false:=by decide +kernel
def gc:=pr (cut3.map λ e=>(e.1,e.2 - 11)) 0
lemma ac8 : ∀ e∈gc,a5 11 e:=by intro e he;simp only[gc,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (bounds3 x hx)
lemma ag9 : BinarySearch.chk [] gc 0 13 11 FF 1=false:=by decide +kernel
def gd:=pr (cut3.map λ e=>(e.1,e.2 - 12)) 0
lemma ac9 : ∀ e∈gd,a5 12 e:=by intro e he;simp only[gd,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (bounds3 x hx)
lemma ah0 : BinarySearch.chk [] gd 0 13 12 FF 1=false:=by decide +kernel
def gf:=pr (cut3.map λ e=>(e.1,e.2 - 13)) 0
lemma ad0 : ∀ e∈gf,a5 13 e:=by intro e he;simp only[gf,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (bounds3 x hx)
lemma ah1 : BinarySearch.chk [] gf 0 13 13 FF 1=false:=by decide +kernel
lemma sz (k t:ℕ)(n:k< 14)(u:t< 14){S:Finset ℕ}(h:(S:Set ℕ)⊆WZ [] 0)(e:Live Z0 (mz 0) (tz 0) k t S)(d:∀ j< k,¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))):False:=by
 interval_cases t
 · exact v0 (Q:=ls) (L:=14) (by decide +kernel) (by decide) (by omega) ah5 h e (a0.of_sol d) al8
 · exact BinarySearch.rejectMinimumS2 (Q:=it) (L:=14) x7 x9 af u7 bj jw (by decide +kernel) (by decide) (by omega) ah6 h e d ac4 (k7 zd).1 (k7 zd).2 ah2
 · exact BinarySearch.rejectMinimumS2 (Q:=iu) (L:=14) x7 x9 af u7 bj jw (by decide +kernel) (by decide) (by omega) ah7 h e d ac5 (k7 ze).1 (k7 ze).2 ah3
 · exact v0 (Q:=iv) (L:=14) (by decide +kernel) (by decide) (by omega) ah8 h e (a0.of_sol d) am1
 · exact v0 (Q:=lu) (L:=14) (by decide +kernel) (by decide) (by omega) ah9 h e (a0.of_sol d) am2
 · exact v0 (Q:=lv) (L:=14) (by decide +kernel) (by decide) (by omega) ai0 h e (a0.of_sol d) am3
 · exact v0 (Q:=lw) (L:=14) (by decide +kernel) (by decide) (by omega) ai1 h e (a0.of_sol d) am4
 · exact v0 (Q:=lx) (L:=14) (by decide +kernel) (by decide) (by omega) ai2 h e (a0.of_sol d) am5
 · exact v0 (Q:=ly) (L:=14) (by decide +kernel) (by decide) (by omega) ai3 h e (a0.of_sol d) am6
 · exact v0 (Q:=mc) (L:=14) (by decide +kernel) (by decide) (by omega) ai4 h e (a0.of_sol d) am7
 · exact v0 (Q:=gb) (L:=14) (by decide +kernel) (by decide) (by omega) ac7 h e (a0.of_sol d) ag8
 · exact v0 (Q:=gc) (L:=14) (by decide +kernel) (by decide) (by omega) ac8 h e (a0.of_sol d) ag9
 · exact v0 (Q:=gd) (L:=14) (by decide +kernel) (by decide) (by omega) ac9 h e (a0.of_sol d) ah0
 · exact v0 (Q:=gf) (L:=14) (by decide +kernel) (by decide) (by omega) ad0 h e (a0.of_sol d) ah1
lemma wv {Z L:ℕ}(h2:tz Z≠0)(h3:tz Z≠mz Z)(n:∀ k t,k< L->t< L->∀ {S:I ℕ},(S:Set ℕ)⊆WZ [] Z->Live Z0 (mz Z) (tz Z) k t S -> (∀ j< k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))->False):Imp [] Z L:=by
 intro q hq hsol
 classical
 have d:∃ q,Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z)):=⟨q,hsol⟩;have h5:Nat.find d≤ q:=K1 d hsol;obtain⟨k,hk,t,S,hS,hl⟩:=(L0 d).live;have e:∀ j< k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)):=λ j hj=>Nat.find_min d (by omega);have h4:t< L:=by have:=hl.steps.signCount;omega
 have u:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ [] Z):=by rintro x (hx|hx);exact hS hx;exact A4 hx
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,(a0.of_sol e).mono u⟩
 have z:∀ x∈S,x&&&mz Z=x:=by
  intro x hx;rcases hS hx with ⟨w,_,rfl⟩|h
  · rw[C0,C2]
  · simp only[B8,D3] at h;rcases h with rfl|rfl;exact Nat.zero_and _;exact C2 _
 have v:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,C0,C2]
 obtain⟨h0,h1⟩:=hm.proper v h2 h3 z
 have sw:(S:Set ℕ)⊆WZ [] Z:=by intro x hx;rcases hS hx with h|h;exact h;simp only[B8,D3] at h;rcases h with rfl|rfl;exact absurd hx h0;exact absurd hx h1
 exact n k t (by omega) h4 sw hl e
theorem k9 : Imp [] 0 14 :=
 wv (Z:=0) (L:=14) (by decide +kernel) (by decide +kernel) (λ k t hk ht=>sz k t hk ht)
abbrev xA0:=a7 0
abbrev xA1:=a7 1
abbrev xA2:=a7 2
abbrev xA3:=a7 3
abbrev xA4:=a7 4
abbrev xA5:=a7 5
abbrev xA6:=a7 6
def gJ:=pL (j0.map λ_=>16)
abbrev K1A (z:ℕ)(w:Y W):=BinarySearch.look1 (lz 0) (mz 0) gJ 13 12 11 0 z w=false
abbrev K1B (z:ℕ)(w:Y W):=BinarySearch.look1 (lz 0) (mz 0) gJ 13 13 12 0 z w=false
lemma C1A (z:ℕ)(w:Y W)(h:st (lz 0) (λ l=>st (mz 0) (λ m=>st gJ (λ g=>ya w (λ v=>BinarySearch.look1 l m g 13 12 11 0 z v))))=false):K1A z w:=s7 (F:=λ l m g=>BinarySearch.look1 l m g 13 12) h
lemma C1B (z:ℕ)(w:Y W)(h:st (lz 0) (λ l=>st (mz 0) (λ m=>st gJ (λ g=>ya w (λ v=>BinarySearch.look1 l m g 13 13 12 0 z v))))=false):K1B z w:=s7 (F:=λ l m g=>BinarySearch.look1 l m g 13 13) h
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjF_0 : BinarySearch.chkSymGen a8 j0 0 13 0 0x80000000000000000000000000000000008000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjF_1 : BinarySearch.chkSymGen a8 j0 0 13 0 0x8000000000000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjF_2 : BinarySearch.chkSymGen a8 j0 0 13 0 0x4000000000000000000000000000000000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjF_3 : BinarySearch.chkSymGen a8 j0 0 13 0 0x8000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjF_4 : BinarySearch.chkSymGen a8 j0 0 13 0 0x1000000000000000000000000000000000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjF_5 : BinarySearch.chkSymGen a8 j0 0 13 0 0x8 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjF_6 : BinarySearch.chkSymGen a8 j0 0 13 0 0x400000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjF_7 : BinarySearch.chkSymGen a8 j0 0 13 0 0x1000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjF_8 : BinarySearch.chkSymGen a8 j0 0 13 0 0x80000000000000000000000000000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjF_9 : BinarySearch.chkSymGen a8 j0 0 13 0 0x0 1=false:=by decide +kernel
def cz0:=0x4eb39d2928ca73ad2749ce51ad29594e52a5274aca519ce74a4ed29ca31a52b49d29694a51
def cw0:=[xA0,xA1,xA2,(b5 0 true xA3 xA4),xA3,xA4,xA5,xA6,(b5 0 false xA0 xA6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp0 : K1A cz0 cw0:=C1A cz0 cw0 (by decide +kernel)
def cz1:=0x4eb2a4a928ca95a52749ce73ad2b48ca7394a74a4a539d2b3ad6b39ce73a56939ceb594e93
def cw1:=[xA0,xA1,xA2,xA3,xA4,(b5 0 false xA2 xA4),xA5,xA6,(b5 0 false xA0 xA6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp1 : K1A cz1 cw1:=C1A cz1 cw1 (by decide +kernel)
def cz2:=0x4eb3a4e928ca759d2749ce53ad29394e739ce749ca539ceb2a56929ca73a52729ca9494a93
def cw2:=[xA0,xA1,(b5 0 true xA2 xA4),xA2,xA3,xA4,xA5,xA6,(b5 0 false xA0 xA6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp2 : K1A cz2 cw2:=C1A cz2 cw2 (by decide +kernel)
def cz3:=0x4eb2952928ca94ad2749ce72ad2b58ca31a5274aca529d294ad2d39ce52a56b49d2b694e72
def cw3:=[xA0,xA1,xA2,xA3,xA4,(b5 0 false xA3 xA4),xA5,xA6,(b5 0 false xA0 xA6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp3 : K1A cz3 cw3:=C1A cz3 cw3 (by decide +kernel)
def cz4:=0x4e74a52528c6b5ace729ca939ca939ce739ce329ca33956b4ad2b295272952728ca948d292
def cw4:=[xA0,xA1,xA2,xA3,xA4,xA5,(b5 0 false xA1 xA5),xA6,(b5 0 false xA0 xA6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp4 : K1A cz4 cw4:=C1A cz4 cw4 (by decide +kernel)
def cz5:=0x4eb49ce928cab39d2749ce91ad2d39d2529ce749ca519d672b4e949d231a5a729cad495251
def cw5:=[xA0,xA1,(b5 0 true xA2 xA3),xA2,xA3,xA4,xA5,xA6,(b5 0 false xA0 xA6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp5 : K1A cz5 cw5:=C1A cz5 cw5 (by decide +kernel)
def cz6:=0x4eb49d2728cab3aca749ce91a52d59d252a4a53a4a519d674b4ed49d2319d69494eb595251
def cw6:=[xA0,(b5 0 true xA1 xA3),xA1,xA2,xA3,xA4,xA5,xA6,(b5 0 false xA0 xA6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp6 : K1A cz6 cw6:=C1A cz6 cw6 (by decide +kernel)
def cz7:=0x4eb494a928cab4a52749ce92ad2d49d23194a74a4a529d693b52b49d252a5a939ced595272
def cw7:=[xA0,xA1,xA2,xA3,(b5 0 false xA2 xA3),xA4,xA5,xA6,(b5 0 false xA0 xA6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp7 : K1A cz7 cw7:=C1A cz7 cw7 (by decide +kernel)
def cz8:=0x4e72a52928c695ad2729ca739ca938ca739d273aca33952b4a52b294e7295272952958ce92
def cw8:=[xA0,xA1,xA2,xA3,xA4,xA5,(b5 0 false xA4 xA5),xA6,(b5 0 false xA0 xA6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp8 : K1A cz8 cw8:=C1A cz8 cw8 (by decide +kernel)
def sj_9:=[(11,0,cz0,cw0),(11,0,cz1,cw1),(11,0,cz2,cw2),(11,0,cz3,cw3),(11,0,cz4,cw4),(11,0,cz5,cw5),(11,0,cz6,cw6),(11,0,cz7,cw7),(11,0,cz8,cw8)]
lemma sjl_9 : ∀ s∈sj_9,BinarySearch.look1 (lz 0) (mz 0) gJ 13 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sj_9,A8,B7,E1,E9] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact cp0
 · exact cp1
 · exact cp2
 · exact cp3
 · exact cp4
 · exact cp5
 · exact cp6
 · exact cp7
 · exact cp8
def cz9:=0x4eb4a52928cab5ad2749ce93ad2d59d273a5274aca539d6b4b56d49d273a5ab49d2d695293
def cw9:=[xA0,xA1,xA2,xA3,xA4,xA5,xA6,(b5 0 false xA0 xA6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp9 : K1B cz9 cw9:=BinarySearch.look1_cut (Lq:=sj_9) (Lp:=[]) sjl_9 (by simp) (by decide +kernel)
def lq_0:=[(12,0,cz9,cw9)]
lemma lql_0 : ∀ s∈lq_0,BinarySearch.look1 (lz 0) (mz 0) gJ 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[lq_0,A8,B7,E1,E9] at hs
 rcases hs with rfl
 · exact cp9
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_0 : BinarySearch.chkSymGen a8 j0 0 13 0 0x2 0=false:=BinarySearch.rootCachedSymGen_cut (W0:=a8) (Lq:=lq_0) (Lp:=[]) lql_0 (by simp) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_1 : BinarySearch.chkSymGen a8 j0 0 13 0 0x80000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_2 : BinarySearch.chkSymGen a8 j0 0 13 0 0x40000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_3 : BinarySearch.chkSymGen a8 j0 0 13 0 0x800000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_4 : BinarySearch.chkSymGen a8 j0 0 13 0 0x8000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_5 : BinarySearch.chkSymGen a8 j0 0 13 0 0x1000000000000000000000 0=false:=by decide +kernel
def cz10:=0x5673a4e54946759ce94ad2959ce519ca9494a528d2759d2d39d272a52b49ca31946529d2d4
def cw10:=[xA0,xA1,(b5 0 true xA2 xA4),xA2,xA3,xA4,xA5,(b5 0 false xA1 xA5),xA6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp10 : K1A cz10 cw10:=C1A cz10 cw10 (by decide +kernel)
def cz11:=0x5654a5252946b5ace739d2d594a72a4e939ce529ca539dad5ad2b39d27494e5294e9495293
def cw11:=[xA0,xA1,xA2,xA3,xA4,(b5 0 false xA0 xA5),(b5 0 false xA1 xA5),xA6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp11 : K1A cz11 cw11:=C1A cz11 cw11 (by decide +kernel)
def cz12:=0x5673a525394675ace54a52959ce539ca929ce529ce549d2d59d2b29d2949ca7394e54952b3
def cw12:=[(b5 0 true xA0 xA4),xA0,xA1,xA2,xA3,xA4,xA5,(b5 0 false xA1 xA5),xA6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp12 : K1A cz12 cw12:=C1A cz12 cw12 (by decide +kernel)
def cz13:=0x567494a54946b4a4e94ad2d49ce92a4e528c652952749dab4ace94a5a939d25294a939dab3
def cw13:=[xA0,xA1,xA2,xA3,(b5 0 false xA2 xA3),xA4,xA5,(b5 0 false xA1 xA5),xA6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp13 : K1A cz13 cw13:=C1A cz13 cw13 (by decide +kernel)
def cz14:=0x56729525494694ace94ad2b49ce73946529ce529d2749d6b5a4eb3a56939ce7394e749d6b3
def cw14:=[xA0,xA1,xA2,xA3,xA4,(b5 0 false xA3 xA4),xA5,(b5 0 false xA1 xA5),xA6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp14 : K1A cz14 cw14:=C1A cz14 cw14 (by decide +kernel)
def cz15:=0x56739d25494673ace94ad2939ce539ca739ce529d2739d2959cab2a52729ca7394e549d292
def cw15:=[xA0,xA1,xA2,(b5 0 true xA3 xA4),xA3,xA4,xA5,(b5 0 false xA1 xA5),xA6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp15 : K1A cz15 cw15:=C1A cz15 cw15 (by decide +kernel)
def cz16:=0x56749ce54946b39ce94ad2d39ce91a4e7394a528d2739da93aca74a5a729d231946929da92
def cw16:=[xA0,xA1,(b5 0 true xA2 xA3),xA2,xA3,xA4,xA5,(b5 0 false xA1 xA5),xA6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp16 : K1A cz16 cw16:=C1A cz16 cw16 (by decide +kernel)
def cz17:=0x5672a4a5494695a4e94ad2b59ce72946948c652952759d6d4a5293a56b49ce5294a739d6d4
def cw17:=[xA0,xA1,xA2,xA3,xA4,(b5 0 false xA2 xA4),xA5,(b5 0 false xA1 xA5),xA6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp17 : K1A cz17 cw17:=C1A cz17 cw17 (by decide +kernel)
def sj_18:=[(11,0,cz10,cw10),(11,0,cz11,cw11),(11,0,cz12,cw12),(11,0,cz13,cw13),(11,0,cz14,cw14),(11,0,cz15,cw15),(11,0,cz16,cw16),(11,0,cz17,cw17)]
lemma sjl_18 : ∀ s∈sj_18,BinarySearch.look1 (lz 0) (mz 0) gJ 13 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sj_18,A8,B7,E1,E9] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact cp10
 · exact cp11
 · exact cp12
 · exact cp13
 · exact cp14
 · exact cp15
 · exact cp16
 · exact cp17
def cz18:=0x5674a5254946b5ace94ad2d59ce93a4e949ce529d2759dad5ad2b4a5ab49d27394e949dad4
def cw18:=[xA0,xA1,xA2,xA3,xA4,xA5,(b5 0 false xA1 xA5),xA6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp18 : K1B cz18 cw18:=BinarySearch.look1_cut (Lq:=sj_18) (Lp:=[]) sjl_18 (by simp) (by decide +kernel)
def lq_6:=[(12,0,cz18,cw18)]
lemma lql_6 : ∀ s∈lq_6,BinarySearch.look1 (lz 0) (mz 0) gJ 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[lq_6,A8,B7,E1,E9] at hs
 rcases hs with rfl
 · exact cp18
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_6 : BinarySearch.chkSymGen a8 j0 0 13 0 0x8000000000000000000000 0=false:=BinarySearch.rootCachedSymGen_cut (W0:=a8) (Lq:=lq_6) (Lp:=[]) lql_6 (by simp) (by decide +kernel)
def cz19:=0x56b394e9294a749d2769d694ad6939ce529ce949ca53a52b3a52949ca74ad273a4e9494a93
def cw19:=[xA0,xA1,(b5 0 true xA2 xA4),xA2,xA3,xA4,xA5,xA6,(b5 0 false xA0 xA3)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp19 : K1A cz19 cw19:=C1A cz19 cw19 (by decide +kernel)
def cz20:=0x56b294a9294a94a52769d6b4ad6b494a5294a94a4a53a56b4ad2b59ce74ad694a52b594e93
def cw20:=[xA0,xA1,xA2,xA3,xA4,(b5 0 false xA2 xA4),xA5,xA6,(b5 0 false xA0 xA3)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp20 : K1A cz20 cw20:=C1A cz20 cw20 (by decide +kernel)
def cz21:=0x56729529294694ad2749d2b49ce9394a529d293aca339d6b5a4eb494e739d2739d6958ce92
def cw21:=[xA0,xA1,xA2,xA3,xA4,xA5,(b5 0 false xA4 xA5),xA6,(b5 0 false xA0 xA3)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp21 : K1A cz21 cw21:=C1A cz21 cw21 (by decide +kernel)
def cz22:=0x56b39527294a74aca769d694a56959ce52a4a73a4a53a52b5a52d49ca74a52959d29594a93
def cw22:=[xA0,(b5 0 true xA1 xA4),xA1,xA2,xA3,xA4,xA5,xA6,(b5 0 false xA0 xA3)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp22 : K1A cz22 cw22:=C1A cz22 cw22 (by decide +kernel)
def cz23:=0x567494a92946b4a52749d2d49ce93a4e5294a93a4a339dab4ace94952739d2739d2b48d292
def cw23:=[xA0,xA1,xA2,xA3,xA4,xA5,(b5 0 false xA2 xA5),xA6,(b5 0 false xA0 xA3)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp23 : K1A cz23 cw23:=C1A cz23 cw23 (by decide +kernel)
def cz24:=0x4eb2952928ca94ad2748ce92ad2b594a32a5274ac6539d294ad2d48ca32a56b49d2b68ca73
def cw24:=[xA0,xA1,xA2,xA3,xA4,xA5,xA6,(b5 0 false xA4 xA6),(b5 0 false xA0 xA3)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp24 : K1A cz24 cw24:=C1A cz24 cw24 (by decide +kernel)
def cz25:=0x56b494a5294ab4a4e769d6d49d6d4a525294a529ca53a5ab4b52b69d2749d27494e9495293
def cw25:=[xA0,xA1,xA2,xA3,xA4,xA5,xA6,(b5 0 false xA1 xA2),(b5 0 false xA0 xA3)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp25 : K1A cz25 cw25:=C1A cz25 cw25 (by decide +kernel)
def sj_26:=[(11,0,cz19,cw19),(11,0,cz20,cw20),(11,0,cz21,cw21),(11,0,cz22,cw22),(11,0,cz23,cw23),(11,0,cz24,cw24),(11,0,cz25,cw25)]
lemma sjl_26 : ∀ s∈sj_26,BinarySearch.look1 (lz 0) (mz 0) gJ 13 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sj_26,A8,B7,E1,E9] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact cp19
 · exact cp20
 · exact cp21
 · exact cp22
 · exact cp23
 · exact cp24
 · exact cp25
def cz26:=0x56b49529294ab4ad2769d6d4ad6d5a5252a5294aca53a5ab5b52d69d274adab5a56d695293
def cw26:=[xA0,xA1,xA2,xA3,xA4,xA5,xA6,(b5 0 false xA0 xA3)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp26 : K1B cz26 cw26:=BinarySearch.look1_cut (Lq:=sj_26) (Lp:=[]) sjl_26 (by simp) (by decide +kernel)
def lq_7:=[(12,0,cz26,cw26)]
lemma lql_7 : ∀ s∈lq_7,BinarySearch.look1 (lz 0) (mz 0) gJ 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[lq_7,A8,B7,E1,E9] at hs
 rcases hs with rfl
 · exact cp26
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_7 : BinarySearch.chkSymGen a8 j0 0 13 0 0x1000000000000000000000000000000 0=false:=BinarySearch.rootCachedSymGen_cut (W0:=a8) (Lq:=lq_7) (Lp:=[]) lql_7 (by simp) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_8 : BinarySearch.chkSymGen a8 j0 0 13 0 0x10000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_9 : BinarySearch.chkSymGen a8 j0 0 13 0 0x8000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_10 : BinarySearch.chkSymGen a8 j0 0 13 0 0x400000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_11 : BinarySearch.chkSymGen a8 j0 0 13 0 0x8000000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_12 : BinarySearch.chkSymGen a8 j0 0 13 0 0x20000000000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_13 : BinarySearch.chkSymGen a8 j0 0 13 0 0x40000000000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_14 : BinarySearch.chkSymGen a8 j0 0 13 0 0x100000000000000000000000000000000000000000 0=false:=by decide +kernel
def cz27:=0x56b4a4e9394ab59d256a56d5ad6d3a52929ce949ce74a5ad3b5696a5695ada73a4ed49d6b4
def cw27:=[(b5 0 true xA0 xA2),xA0,xA1,xA2,xA3,xA4,xA5,xA6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp27 : K1B cz27 cw27:=C1B cz27 cw27 (by decide +kernel)
def cz28:=0x56b39d29494a73ad296ad693ad6959ce73a5294ad293a5295a4ed4ad273ad2b5a5696a5293
def cw28:=[xA0,xA1,xA2,(b5 0 true xA3 xA4),xA3,xA4,xA5,xA6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp28 : K1B cz28 cw28:=C1B cz28 cw28 (by decide +kernel)
def lq_15:=[(12,0,cz27,cw27),(12,0,cz28,cw28)]
lemma lql_15 : ∀ s∈lq_15,BinarySearch.look1 (lz 0) (mz 0) gJ 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[lq_15,A8,B7,E1,E9] at hs
 rcases hs with rfl|rfl
 · exact cp27
 · exact cp28
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_15 : BinarySearch.chkSymGen a8 j0 0 13 0 0x800000000000000000000000000000000000000000 0=false:=BinarySearch.rootCachedSymGen_cut (W0:=a8) (Lq:=lq_15) (Lp:=[]) lql_15 (by simp) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_16 : BinarySearch.chkSymGen a8 j0 0 13 0 0x800000000000000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_17 : BinarySearch.chkSymGen a8 j0 0 13 0 0x100000000000000000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_18 : BinarySearch.chkSymGen a8 j0 0 13 0 0x1000000000000000000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_19 : BinarySearch.chkSymGen a8 j0 0 13 0 0x400000000000000000000000000000000000000000000000000 0=false:=by decide +kernel
def cz29:=0x4a74a52928c6b5ad27394a729ce939ce739d273aca33956b4ad2b394e529d273952b58d292
def cw29:=[xA0,xA1,xA2,xA3,xA4,xA5,(b5 0 false xA0 xA6),(b5 0 false xA5 xA6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp29 : K1A cz29 cw29:=C1A cz29 cw29 (by decide +kernel)
def cz30:=0x4e739d2948c673ad2949ce519ce5394a539d273ace7394e749cab29ca319ca739527594e72
def cw30:=[xA0,xA1,xA2,(b5 0 true xA3 xA4),xA3,xA4,xA5,xA6,(b5 0 false xA5 xA6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp30 : K1A cz30 cw30:=C1A cz30 cw30 (by decide +kernel)
def cz31:=0x4e54a52548c6b5ace939ce9394a729ce749ce329ce75956b4ad2b39d27394e528ca94956b4
def cw31:=[xA0,xA1,xA2,xA3,xA4,(b5 0 false xA1 xA5),xA6,(b5 0 false xA5 xA6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp31 : K1A cz31 cw31:=C1A cz31 cw31 (by decide +kernel)
def cz32:=0x4e72a4a948c695a52949ce739ce728c6748ca73a4e75952b3a52939ce739ce5294e94952b4
def cw32:=[xA0,xA1,xA2,xA3,xA4,(b5 0 false xA2 xA4),xA5,xA6,(b5 0 false xA5 xA6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp32 : K1A cz32 cw32:=C1A cz32 cw32 (by decide +kernel)
def cz33:=0x4e7494a948c6b4a52949ce929ce929ce328ca73a4e7495693ace949d2529d25294eb495693
def cw33:=[xA0,xA1,xA2,xA3,(b5 0 false xA2 xA3),xA4,xA5,xA6,(b5 0 false xA5 xA6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp33 : K1A cz33 cw33:=C1A cz33 cw33 (by decide +kernel)
def cz34:=0x4e72952948c694ad2949ce729ce738c6329d273ace7495294a4eb39ce529ce739529595293
def cw34:=[xA0,xA1,xA2,xA3,xA4,(b5 0 false xA3 xA4),xA5,xA6,(b5 0 false xA5 xA6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp34 : K1A cz34 cw34:=C1A cz34 cw34 (by decide +kernel)
def cz35:=0x4e73a4e948c6759d2949ce539ce5194a7494e739ce7594eb29d2729ca739ca3194a7394eb4
def cw35:=[xA0,xA1,(b5 0 true xA2 xA4),xA2,xA3,xA4,xA5,xA6,(b5 0 false xA5 xA6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp35 : K1A cz35 cw35:=C1A cz35 cw35 (by decide +kernel)
def cz36:=0x4e73a52748c675aca949ce5394e5394a749ca52a4e7594eb49d2b29ca7394a538ce7494eb4
def cw36:=[xA0,(b5 0 true xA1 xA4),xA1,xA2,xA3,xA4,xA5,xA6,(b5 0 false xA5 xA6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp36 : K1A cz36 cw36:=C1A cz36 cw36 (by decide +kernel)
def cz37:=0x4e73a52938c675ad25494e539ce5394a729d273aca5494eb49d2b294a539ca73952758ce93
def cw37:=[(b5 0 true xA0 xA4),xA0,xA1,xA2,xA3,xA4,xA5,xA6,(b5 0 false xA5 xA6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp37 : K1A cz37 cw37:=C1A cz37 cw37 (by decide +kernel)
def sj_38:=[(11,0,cz29,cw29),(11,0,cz30,cw30),(11,0,cz31,cw31),(11,0,cz32,cw32),(11,0,cz33,cw33),(11,0,cz34,cw34),(11,0,cz35,cw35),(11,0,cz36,cw36),(11,0,cz37,cw37)]
lemma sjl_38 : ∀ s∈sj_38,BinarySearch.look1 (lz 0) (mz 0) gJ 13 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sj_38,A8,B7,E1,E9] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact cp29
 · exact cp30
 · exact cp31
 · exact cp32
 · exact cp33
 · exact cp34
 · exact cp35
 · exact cp36
 · exact cp37
def cz38:=0x4e74a52948c6b5ad2949ce939ce939ce749d273ace75956b4ad2b49d2739d273952b5956b4
def cw38:=[xA0,xA1,xA2,xA3,xA4,xA5,xA6,(b5 0 false xA5 xA6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp38 : K1B cz38 cw38:=BinarySearch.look1_cut (Lq:=sj_38) (Lp:=[]) sjl_38 (by simp) (by decide +kernel)
def lq_20:=[(12,0,cz38,cw38)]
lemma lql_20 : ∀ s∈lq_20,BinarySearch.look1 (lz 0) (mz 0) gJ 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[lq_20,A8,B7,E1,E9] at hs
 rcases hs with rfl
 · exact cp38
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_20 : BinarySearch.chkSymGen a8 j0 0 13 0 0x8000000000000000000000000000000000000000000000000000 0=false:=BinarySearch.rootCachedSymGen_cut (W0:=a8) (Lq:=lq_20) (Lp:=[]) lql_20 (by simp) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_21 : BinarySearch.chkSymGen a8 j0 0 13 0 0x40000000000000000000000000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_22 : BinarySearch.chkSymGen a8 j0 0 13 0 0x800000000000000000000000000000000000000000000000000000000 0=false:=by decide +kernel
def cz39:=0x567294a9494694a5294ad2b49ce9294a528ca93a52749d6b4a4e94a56939d2529d2949d6b3
def cw39:=[xA0,xA1,xA2,xA3,(b5 0 false xA2 xA3),xA4,xA5,(b5 0 false xA4 xA5),xA6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp39 : K1A cz39 cw39:=C1A cz39 cw39 (by decide +kernel)
def cz40:=0x56729ce94946939d294ad2b39ce9194a7394e939d2739d693a4a74a56729d2319ce939d692
def cw40:=[xA0,xA1,(b5 0 true xA2 xA3),xA2,xA3,xA4,xA5,(b5 0 false xA4 xA5),xA6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp40 : K1A cz40 cw40:=C1A cz40 cw40 (by decide +kernel)
def cz41:=0x56729d27494693aca94ad2b394e9394a739ca72a52739d695a4ab4a567294e53952749d692
def cw41:=[xA0,(b5 0 true xA1 xA3),xA1,xA2,xA3,xA4,xA5,(b5 0 false xA4 xA5),xA6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp41 : K1A cz41 cw41:=C1A cz41 cw41 (by decide +kernel)
def cz42:=0x5672a527394695aca54a52b594e9394a929ca72a4e549d6d5a52b49d29494e5395274952b3
def cw42:=[(b5 0 true xA0 xA1),xA0,xA1,xA2,xA3,xA4,xA5,(b5 0 false xA4 xA5),xA6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp42 : K1A cz42 cw42:=C1A cz42 cw42 (by decide +kernel)
def sj_43:=[(11,0,cz39,cw39),(11,0,cz40,cw40),(11,0,cz41,cw41),(11,0,cz42,cw42)]
lemma sjl_43 : ∀ s∈sj_43,BinarySearch.look1 (lz 0) (mz 0) gJ 13 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[sj_43,A8,B7,E1,E9] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact cp39
 · exact cp40
 · exact cp41
 · exact cp42
def cz43:=0x5672a529494695ad294ad2b59ce9394a949d293ad2759d6d5a52b4a56b49d2739d6959d6d4
def cw43:=[xA0,xA1,xA2,xA3,xA4,xA5,(b5 0 false xA4 xA5),xA6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp43 : K1B cz43 cw43:=BinarySearch.look1_cut (Lq:=sj_43) (Lp:=[]) sjl_43 (by simp) (by decide +kernel)
def lq_23:=[(12,0,cz43,cw43)]
lemma lql_23 : ∀ s∈lq_23,BinarySearch.look1 (lz 0) (mz 0) gJ 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[lq_23,A8,B7,E1,E9] at hs
 rcases hs with rfl
 · exact cp43
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_23 : BinarySearch.chkSymGen a8 j0 0 13 0 0x40000000000000000000000000000000000000000000000000000000000 0=false:=BinarySearch.rootCachedSymGen_cut (W0:=a8) (Lq:=lq_23) (Lp:=[]) lql_23 (by simp) (by decide +kernel)
def cz44:=0x52b4a4e9484ab59d295a52b4aced3952549ce549ca9595293b5695a56949da7394ed495295
def cw44:=[xA0,xA1,(b5 0 true xA2 xA6),xA2,xA3,xA4,xA5,xA6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp44 : K1B cz44 cw44:=C1B cz44 cw44 (by decide +kernel)
def cz45:=0x56b49ce9494ab39d296ad6d3ad6d3a52739ce949d293a5a93b4e96ada73ada73a4ed4a5a93
def cw45:=[xA0,xA1,(b5 0 true xA2 xA3),xA2,xA3,xA4,xA5,xA6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp45 : K1B cz45 cw45:=C1B cz45 cw45 (by decide +kernel)
def cz46:=0x56b2a525494a95ace96ad6b59d6b594a94a4e529d295a56d5ad6d5ad6b59d27594e94a56d5
def cw46:=[xA0,xA1,xA2,xA3,xA4,(b5 0 false xA1 xA4),xA5,xA6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cp46 : K1B cz46 cw46:=C1B cz46 cw46 (by decide +kernel)
def lq_24:=[(12,0,cz44,cw44),(12,0,cz45,cw45),(12,0,cz46,cw46)]
lemma lql_24 : ∀ s∈lq_24,BinarySearch.look1 (lz 0) (mz 0) gJ 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[lq_24,A8,B7,E1,E9] at hs
 rcases hs with rfl|rfl|rfl
 · exact cp44
 · exact cp45
 · exact cp46
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_24 : BinarySearch.chkSymGen a8 j0 0 13 0 0x100000000000000000000000000000000000000000000000000000000000 0=false:=BinarySearch.rootCachedSymGen_cut (W0:=a8) (Lq:=lq_24) (Lp:=[]) lql_24 (by simp) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_25 : BinarySearch.chkSymGen a8 j0 0 13 0 0x400000000000000000000000000000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma cjC_26 : BinarySearch.chkSymGen a8 j0 0 13 0 0x800000000000000000000000000000000000000000000000000000000000 0=false:=by decide +kernel
def rdM : List (ℕ × ℕ):=[(226156424291633194186662080095093570025920534948508494053379859013619941376,0),(2993155353253689176481146537402947624255349848014848,0),(28948022309329048855892746252171976963317496166410141009864396001978282409984,0),(134217728,0),(7237005577332262213973186563042994240829374041602535252466099000494570602496,0),(8,0),(81129638414606681695789005144064,0),(79228162514264337593543950336,0),(55213970774324510299478046898216203619608871777363092441300193790394368,0),(0,1),(2,0),(524288,0),(1073741824,0),(34359738368,0),(9223372036854775808,0),(19342813113834066795298816,0),(154742504910672534362390528,0),(1329227995784915872903807060280344576,0),(21267647932558653966460912964485513216,0),(43556142965880123323311949751266331066368,0),(5575186299632655785383929568162090376495104,0),(178405961588244985132285746181186892047843328,0),(2923003274661805836407369665432566039311865085952,0),(5846006549323611672814739330865132078623730171904,0),(23384026197294446691258957323460528314494920687616,0),(187072209578355573530071658587684226515959365500928,0),(766247770432944429179173513575154591809369561091801088,0),(392318858461667547739736838950479151006397215279002157056,0),(6277101735386680763835789423207666416102355444464034512896,0),(6427752177035961102167848369364650410088811975131171341205504,0),(205688069665150755269371147819668813122841983204197482918576128,0),(6739986666787659948666753771754907668409286105635143120275902562304,0),(215679573337205118357336120696157045389097155380324579848828881993728,0),(27606985387162255149739023449108101809804435888681546220650096895197184,0),(110427941548649020598956093796432407239217743554726184882600387580788736,0),(441711766194596082395824375185729628956870974218904739530401550323154944,0),(883423532389192164791648750371459257913741948437809479060803100646309888,0)]
lemma af9 : dv rdM=true:=by decide +kernel
lemma an9 : ∀ p∈rdM,BinarySearch.chkSymGen a8 j0 0 13 0 p.1 p.2=false:=by
 intro p hp;simp only[rdM,A8,B7,E1,E9] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact cjF_0
 · exact cjF_1
 · exact cjF_2
 · exact cjF_3
 · exact cjF_4
 · exact cjF_5
 · exact cjF_6
 · exact cjF_7
 · exact cjF_8
 · exact cjF_9
 · exact cjC_0
 · exact cjC_1
 · exact cjC_2
 · exact cjC_3
 · exact cjC_4
 · exact cjC_5
 · exact cjC_6
 · exact cjC_7
 · exact cjC_8
 · exact cjC_9
 · exact cjC_10
 · exact cjC_11
 · exact cjC_12
 · exact cjC_13
 · exact cjC_14
 · exact cjC_15
 · exact cjC_16
 · exact cjC_17
 · exact cjC_18
 · exact cjC_19
 · exact cjC_20
 · exact cjC_21
 · exact cjC_22
 · exact cjC_23
 · exact cjC_24
 · exact cjC_25
 · exact cjC_26
lemma tc {S:I ℕ}(e:(S:Set ℕ)⊆{x|∃ w∈a8,x=w&&&mz 0})(d:Live Z0 (mz 0) (tz 0) 13 0 S):False :=
 BinarySearch.rejectMinimumS2Gen (W0:=a8) (Q:=j0) (Z:=0) (L:=14)
  rh x7 x9 af u7 bj rs qj (by decide) (by decide)
  ap5 e d (a0.of_sol (Steps.no_mono_of_dual ew k9)) rdM (dg af9).1 (dg af9).2 an9
lemma fi (m T K2:ℕ){W:Set ℕ}(hW:∀ x∈W,x&&&m=x)(h0:T&&&m=T)(h3:T≠0)(h4:T≠m)(d:∀ j< K2,¬ Sol Z0 m T j (C m W))(e:∀ {S:I ℕ},(S:Set ℕ)⊆W->Live Z0 m T K2 0 S->False)(q:ℕ)(hq:q≤ K2):¬ Steps m T q 0 (C m W):=by
 intro hst;obtain⟨k,t,S,hk,h5,_,hS,hl⟩:=hst.liveCount;have ht:t=0:=by omega
 subst ht
 by_cases h2:k< K2
 · exact d k h2 (hl.steps.sol.mono le_rfl hS)
 · have n:k=K2:=by omega
   rw[n] at hl
   have h1:∀ x∈S,x&&&m=x:=by
    intro x hx;rcases hS hx with hxW|h
    · exact hW x hxW
    · simp only[B8,D3] at h;rcases h with rfl|rfl;exact Nat.zero_and _;exact C2 _
   have z:C m (S:Set ℕ)⊆C m W:=by rintro x (hx|hx);exact hS hx;exact A4 hx
   have hm:Min Z0 m T K2 0 S:=⟨hl,(a0.of_sol d).mono z⟩;obtain⟨u,v⟩:=hm.proper h0 h3 h4 h1
   have sw:(S:Set ℕ)⊆W:=by
    intro x hx;rcases hS hx with h|h;exact h
    simp only[B8,D3] at h;rcases h with rfl|rfl;exact absurd hx u;exact absurd hx v
   exact e sw hl
lemma cj (q:ℕ)(d:q≤ 13):¬ Steps (mz 0) (tz 0) q 0 (C (mz 0) {x|∃ w∈a8,x=w&&&mz 0}) :=
 fi (mz 0) (tz 0) 13 (by rintro x ⟨w,_,rfl⟩;rw[C0,C2])
  (by simp only[tz,nl,C0,C2]) (by decide +kernel) (by decide +kernel)
  (Steps.no_mono_of_dual ew k9) (λ sw hl=>tc sw hl) q d
def am8 : List (ℕ × ℕ):=cut3.map λ e=>(e.1,e.2 - 1)
lemma zg : ∀ e∈am8,a5 1 e:=λ e he=>by obtain⟨x,hx,rfl⟩:=B1.1 he;exact a9 (bounds3 x hx)
def a5base_2 : List (ℕ × ℕ):=cut3.map λ e=>(e.1,e.2 - 2)
lemma a5baselem_2 : ∀ e∈a5base_2,a5 2 e:=λ e he=>by obtain⟨x,hx,rfl⟩:=B1.1 he;exact a9 (bounds3 x hx)
def a5L_2_0_0 : List (ℕ × ℕ):=[(1,7),(2,7),(4,6),(8,6),(16,6),(32,9),(36,4),(40,5),(48,4),(64,9),(68,5),(72,4),(80,4),(96,6),(128,7),(136,5),(160,6),(168,4),(192,6),(200,3),(208,3),(224,5),(256,7),(260,5),(288,6),(292,3),(304,3),(320,6),(324,4),(352,5),(512,7),(514,6),(544,6),(1024,7),(1025,6),(1088,6),(2048,7),(2080,6),(2112,6),(4096,6),(4100,5),(4112,4),(4160,5),(4164,4),(4352,5)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def a5P_2_0_0 : PLift (a5L_2_0_0.all (d6 2 a5base_2)=true):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma a5M_2_0_0 : ∀ e∈a5L_2_0_0.map (λ x=>(x.1,x.2+1)),a5 2 e :=
 g9 (by decide) (f9 a5baselem_2 (by decide +kernel)) (f7 zg (by decide +kernel)) a5baselem_2 a5P_2_0_0.down
def a5L_2_0_1 : List (ℕ × ℕ):=[(4356,4),(4368,3),(4416,4),(8192,6),(8200,5),(8208,4),(8224,5),(8232,4),(8320,5),(8328,4),(8336,3),(8352,4),(12288,4),(12304,3)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def a5P_2_0_1 : PLift (a5L_2_0_1.all (d6 2 a5base_2)=true):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma a5M_2_0_1 : ∀ e∈a5L_2_0_1.map (λ x=>(x.1,x.2+1)),a5 2 e :=
 g9 (by decide) (f9 a5baselem_2 (by decide +kernel)) (f7 zg (by decide +kernel)) a5baselem_2 a5P_2_0_1.down
def a5S_2_0:=((a5L_2_0_0.map λ x=>(x.1,x.2+1))++((a5L_2_0_1.map λ x=>(x.1,x.2+1))++a5base_2))
lemma a5SL_2_0 : ∀ e∈a5S_2_0,a5 2 e:=c9 (a5M_2_0_0) (c9 (a5M_2_0_1) (a5baselem_2))
def rk : List (ℕ × ℕ):=[(1,8),(2,8),(4,7),(8,7),(16,7),(32,10),(36,5),(40,6),(48,5),(64,10),(68,6),(72,5),(80,5),(96,7),(128,8),(136,6),(160,7),(168,5),(192,7),(200,4),(208,4),(224,6),(256,8),(260,6),(288,7),(292,4),(304,4),(320,7),(324,5),(352,6),(512,8),(514,7),(544,7),(1024,8),(1025,7),(1088,7),(2048,8),(2080,7),(2112,7),(4096,7),(4100,6),(4112,5),(4160,6),(4164,5),(4352,6),(4356,5),(4368,4),(4416,5),(8192,7),(8200,6),(8208,5),(8224,6),(8232,5),(8320,6),(8328,5),(8336,4),(8352,5),(12288,5),(12304,4)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma aa8 : ∀ e∈rk,a5 2 e:=f9 a5SL_2_0 (by decide +kernel)
def j6:=pr rk 0
lemma ty : ∀ e∈j6,a5 2 e:=by intro e he;simp only[j6,pr] at he;exact aa8 e (A9 he)
def b7 (i:ℕ):W:=(ee (lz 0) (PZ j6) (mz 0) (u5 [])).getD i dW
def a5base_3 : List (ℕ × ℕ):=cut3.map λ e=>(e.1,e.2 - 3)
lemma a5baselem_3 : ∀ e∈a5base_3,a5 3 e:=λ e he=>by obtain⟨x,hx,rfl⟩:=B1.1 he;exact a9 (bounds3 x hx)
def a5L_3_0_0 : List (ℕ × ℕ):=[(1,6),(2,6),(4,5),(8,5),(16,5),(32,8),(36,3),(40,4),(48,3),(64,8),(68,4),(72,3),(80,3),(96,5),(128,6),(136,4),(160,5),(168,3),(192,5),(200,2),(208,2),(224,4),(256,6),(260,4),(288,5),(292,2),(304,2),(320,5),(324,3),(352,4),(512,6),(514,5),(544,5),(1024,6),(1025,5),(1088,5),(2048,6),(2080,5),(2112,5),(4096,5),(4100,4),(4112,3),(4160,4),(4164,3),(4352,4)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def a5P_3_0_0 : PLift (a5L_3_0_0.all (d6 3 a5base_3)=true):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma a5M_3_0_0 : ∀ e∈a5L_3_0_0.map (λ x=>(x.1,x.2+1)),a5 3 e :=
 g9 (by decide) (f9 a5baselem_3 (by decide +kernel)) (f7 aa8 (by decide +kernel)) a5baselem_3 a5P_3_0_0.down
def a5L_3_0_1 : List (ℕ × ℕ):=[(4356,3),(4368,2),(4416,3),(8192,5),(8200,4),(8208,3),(8224,4),(8232,3),(8320,4),(8328,3),(8336,2),(8352,3),(12288,3),(12304,2)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def a5P_3_0_1 : PLift (a5L_3_0_1.all (d6 3 a5base_3)=true):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma a5M_3_0_1 : ∀ e∈a5L_3_0_1.map (λ x=>(x.1,x.2+1)),a5 3 e :=
 g9 (by decide) (f9 a5baselem_3 (by decide +kernel)) (f7 aa8 (by decide +kernel)) a5baselem_3 a5P_3_0_1.down
def a5S_3_0:=((a5L_3_0_0.map λ x=>(x.1,x.2+1))++((a5L_3_0_1.map λ x=>(x.1,x.2+1))++a5base_3))
lemma a5SL_3_0 : ∀ e∈a5S_3_0,a5 3 e:=c9 (a5M_3_0_0) (c9 (a5M_3_0_1) (a5baselem_3))
def a5L_3_1_0 : List (ℕ × ℕ):=[(1,7),(2,7),(4,6),(8,6),(16,6),(36,4),(40,5),(48,4),(68,5),(72,4),(80,4),(96,6),(128,7),(136,5),(160,6),(168,4),(192,6),(200,3),(208,3),(224,5),(256,7),(260,5),(288,6),(292,3),(304,3),(320,6),(324,4),(352,5),(512,7),(514,6),(544,6),(1024,7),(1025,6),(1088,6),(2048,7),(2080,6),(2112,6),(4096,6),(4100,5),(4112,4),(4160,5),(4164,4),(4352,5),(4356,4),(4368,3)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def a5P_3_1_0 : PLift (a5L_3_1_0.all (d6 3 a5S_3_0)=true):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma a5M_3_1_0 : ∀ e∈a5L_3_1_0.map (λ x=>(x.1,x.2+1)),a5 3 e :=
 g9 (by decide) (f9 a5SL_3_0 (by decide +kernel)) (f7 aa8 (by decide +kernel)) a5SL_3_0 a5P_3_1_0.down
def a5L_3_1_1 : List (ℕ × ℕ):=[(4416,4),(8192,6),(8200,5),(8208,4),(8224,5),(8232,4),(8320,5),(8328,4),(8336,3),(8352,4),(12288,4),(12304,3)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
def a5P_3_1_1 : PLift (a5L_3_1_1.all (d6 3 a5S_3_0)=true):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma a5M_3_1_1 : ∀ e∈a5L_3_1_1.map (λ x=>(x.1,x.2+1)),a5 3 e :=
 g9 (by decide) (f9 a5SL_3_0 (by decide +kernel)) (f7 aa8 (by decide +kernel)) a5SL_3_0 a5P_3_1_1.down
def a5S_3_1:=((a5L_3_1_0.map λ x=>(x.1,x.2+1))++((a5L_3_1_1.map λ x=>(x.1,x.2+1))++a5S_3_0))
lemma a5SL_3_1 : ∀ e∈a5S_3_1,a5 3 e:=c9 (a5M_3_1_0) (c9 (a5M_3_1_1) (a5SL_3_0))
def rl : List (ℕ × ℕ):=[(1,8),(2,8),(4,7),(8,7),(16,7),(32,9),(36,5),(40,6),(48,5),(64,9),(68,6),(72,5),(80,5),(96,7),(128,8),(136,6),(160,7),(168,5),(192,7),(200,4),(208,4),(224,6),(256,8),(260,6),(288,7),(292,4),(304,4),(320,7),(324,5),(352,6),(512,8),(514,7),(544,7),(1024,8),(1025,7),(1088,7),(2048,8),(2080,7),(2112,7),(4096,7),(4100,6),(4112,5),(4160,6),(4164,5),(4352,6),(4356,5),(4368,4),(4416,5),(8192,7),(8200,6),(8208,5),(8224,6),(8232,5),(8320,6),(8328,5),(8336,4),(8352,5),(12288,5),(12304,4)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma aa9 : ∀ e∈rl,a5 3 e:=f9 a5SL_3_1 (by decide +kernel)
def dw:=pr rl 0
lemma uc : ∀ e∈dw,a5 3 e:=by intro e he;simp only[dw,pr] at he;exact aa9 e (A9 he)
def nh:=pr (jq.map λ e=>(e.1,e.2 - 4)) 0
lemma ud : ∀ e∈nh,a5 4 e:=by intro e he;simp only[nh,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (r3 x hx)
abbrev xB0:=b7 0
abbrev xG0:=g5 (lz 0) (mz 0) (b7 0)
abbrev xB1:=b7 1
abbrev xG1:=g5 (lz 0) (mz 0) (b7 1)
abbrev xB2:=b7 2
abbrev xG2:=g5 (lz 0) (mz 0) (b7 2)
abbrev xB3:=b7 3
abbrev xG3:=g5 (lz 0) (mz 0) (b7 3)
abbrev xB4:=b7 4
abbrev xG4:=g5 (lz 0) (mz 0) (b7 4)
abbrev xB5:=b7 5
abbrev xG5:=g5 (lz 0) (mz 0) (b7 5)
abbrev xB6:=b7 6
abbrev xG6:=g5 (lz 0) (mz 0) (b7 6)
def gK:=pL (j6.map λ_=>16)
abbrev K2P (z:ℕ)(w:Y W):=BinarySearch.look (lz 0) (mz 0) gK 14 12 1 z w=false
abbrev K2A (z:ℕ)(w:Y W):=BinarySearch.look1 (lz 0) (mz 0) gK 14 13 12 2 z w=false
abbrev K2B (z:ℕ)(w:Y W):=BinarySearch.look1 (lz 0) (mz 0) gK 14 14 13 2 z w=false
lemma C2P (z:ℕ)(w:Y W)(h:st (lz 0) (λ l=>st (mz 0) (λ m=>st gK (λ g=>ya w (λ v=>BinarySearch.look l m g 14 12 1 z v))))=false):K2P z w:=s7 (F:=λ l m g=>BinarySearch.look l m g 14) h
lemma C2A (z:ℕ)(w:Y W)(h:st (lz 0) (λ l=>st (mz 0) (λ m=>st gK (λ g=>ya w (λ v=>BinarySearch.look1 l m g 14 13 12 2 z v))))=false):K2A z w:=s7 (F:=λ l m g=>BinarySearch.look1 l m g 14 13) h
lemma C2B (z:ℕ)(w:Y W)(h:st (lz 0) (λ l=>st (mz 0) (λ m=>st gK (λ g=>ya w (λ v=>BinarySearch.look1 l m g 14 14 13 2 z v))))=false):K2B z w:=s7 (F:=λ l m g=>BinarySearch.look1 l m g 14 14) h
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2F_0 : BinarySearch.chkSym [] j6 0 14 2 0x1000200000000000090000010000000000006021440000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2F_1 : BinarySearch.chkSym [] j6 0 14 2 0x200000000000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2F_2 : BinarySearch.chkSym [] j6 0 14 2 0x200000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2F_3 : BinarySearch.chkSym [] j6 0 14 2 0x1000000000000000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2F_4 : BinarySearch.chkSym [] j6 0 14 2 0x200000000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2F_5 : BinarySearch.chkSym [] j6 0 14 2 0x8000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2F_6 : BinarySearch.chkSym [] j6 0 14 2 0x20000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2C_0 : BinarySearch.chkSym [] j6 0 14 2 0x400 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2C_1 : BinarySearch.chkSym [] j6 0 14 2 0x40000 0=false:=by decide +kernel
def rz0:=0x56b3a4a72a5654a5694a52b4a4e73946539ce749d6b3a4e549ca5294a759d2359563495271
def rw0:=[xB0,xB1,xB2,xB3,xB4,xB5,xB6,(b5 0 false xB3 xB6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp0 : K2B rz0 rw0:=C2B rz0 rw0 (by decide +kernel)
def rz1:=0x52b4a4e93a5274a5294a5294a46318c6339ce749d2b3a4e74a4e739ce74a52349d6339d273
def rw1:=[xB0,xB1,(b5 0 true xB2 xB3),xB2,xB3,xB4,xB5,xB6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp1 : K2B rz1 rw1:=C2B rz1 rw1 (by decide +kernel)
def rlq_2:=[(13,2,rz0,rw0),(13,2,rz1,rw1)]
lemma rlql_2 : ∀ s∈rlq_2,BinarySearch.look1 (lz 0) (mz 0) gK 14 14 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[rlq_2,A8,B7,E1,E9] at hs
 rcases hs with rfl|rfl
 · exact rp0
 · exact rp1
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2C_2 : BinarySearch.chkSym [] j6 0 14 2 0x4000000 0=false:=BinarySearch.rootCachedSym_cut (Lq:=rlq_2) (Lp:=[]) rlql_2 (by simp) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2C_3 : BinarySearch.chkSym [] j6 0 14 2 0x100000000000 0=false:=by decide +kernel
def rz2:=0x52b4a5294a529494e52a5294a46319ce7394e328ce7194674ace93a4e74ad234a5633a5253
def rw2:=[xB0,xB1,(b5 0 true xB2 xB5),xB2,xB3,xB4,xB5,xB6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp2 : K2B rz2 rw2:=C2B rz2 rw2 (by decide +kernel)
def rz3:=0x56b4aca92a5654a5654952b2a4e7394a5294a729d67394e759ce5394e759ca3594e3494a73
def rw3:=[xB0,xB1,xB2,xB3,xB4,(b5 0 false xB3 xB4),xB5,xB6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp3 : K2B rz3 rw3:=C2B rz3 rw3 (by decide +kernel)
def rlq_4:=[(13,2,rz2,rw2),(13,2,rz3,rw3)]
lemma rlql_4 : ∀ s∈rlq_4,BinarySearch.look1 (lz 0) (mz 0) gK 14 14 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[rlq_4,A8,B7,E1,E9] at hs
 rcases hs with rfl|rfl
 · exact rp2
 · exact rp3
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2C_4 : BinarySearch.chkSym [] j6 0 14 2 0x10000000000000000 0=false:=BinarySearch.rootCachedSym_cut (Lq:=rlq_4) (Lp:=[]) rlql_4 (by simp) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2C_5 : BinarySearch.chkSym [] j6 0 14 2 0x40000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2C_6 : BinarySearch.chkSym [] j6 0 14 2 0x2000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2C_7 : BinarySearch.chkSym [] j6 0 14 2 0x40000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2C_8 : BinarySearch.chkSym [] j6 0 14 2 0x200000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2C_9 : BinarySearch.chkSym [] j6 0 14 2 0x4000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2C_10 : BinarySearch.chkSym [] j6 0 14 2 0x1000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2C_11 : BinarySearch.chkSym [] j6 0 14 2 0x2000000000000000000000000000000 0=false:=by decide +kernel
def rz4:=0x56b3a4e74a5694a5654952b2a4e739c67294a729d67394e54a4a729ca75aca35a4e34a4a71
def rw4:=[xB0,xB1,xB2,xB3,xB4,xB5,xB6,(b5 0 false xB4 xB6)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp4 : K2B rz4 rw4:=C2B rz4 rw4 (by decide +kernel)
def rz5:=0x4eb49ca92a4e54a4e94a5274a4a5294a539ce749ceb3a4e739ce5394e739d2339563295273
def rw5:=[xB0,xB1,xB2,xB3,(b5 0 false xB2 xB3),xB4,xB5,xB6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp5 : K2B rz5 rw5:=C2B rz5 rw5 (by decide +kernel)
def rlq_12:=[(13,2,rz4,rw4),(13,2,rz5,rw5)]
lemma rlql_12 : ∀ s∈rlq_12,BinarySearch.look1 (lz 0) (mz 0) gK 14 14 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[rlq_12,A8,B7,E1,E9] at hs
 rcases hs with rfl|rfl
 · exact rp4
 · exact rp5
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2C_12 : BinarySearch.chkSym [] j6 0 14 2 0x2000000000000000000000000000000000 0=false:=BinarySearch.rootCachedSym_cut (Lq:=rlq_12) (Lp:=[]) rlql_12 (by simp) (by decide +kernel)
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2C_13 : BinarySearch.chkSym [] j6 0 14 2 0x40000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2C_14 : BinarySearch.chkSym [] j6 0 14 2 0x4000000000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2C_15 : BinarySearch.chkSym [] j6 0 14 2 0x100000000000000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2C_16 : BinarySearch.chkSym [] j6 0 14 2 0x4000000000000000000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2C_17 : BinarySearch.chkSym [] j6 0 14 2 0x200000000000000000000000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2C_18 : BinarySearch.chkSym [] j6 0 14 2 0x1000000000000000000000000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2C_19 : BinarySearch.chkSym [] j6 0 14 2 0x200000000000000000000000000000000000000000000000000000000000 0=false:=by decide +kernel
def rz6:=0x52b4a4691a5234a5294a5294a46318c6339ce749d2b3a4e7494e338ce74952348d6338d273
def rw6:=[xB0,xB1,(b5 0 true xB2 xG3),xB2,xB3,xB4,xB5,xB6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp6 : K2P rz6 rw6:=C2P rz6 rw6 (by decide +kernel)
def rz7:=0x52b4a5294a5294a52348d291a46319ce718c6719d2538ce74ace93a4e74ac634a4a33a4673
def rw7:=[xB0,xB1,(b5 0 true xB2 xG4),xB2,xB3,xB4,xB5,xB6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp7 : K2P rz7 rw7:=C2P rz7 rw7 (by decide +kernel)
def rz8:=0x52b4a4691a5234a5294a5294a46318c6339ce749d2b3a4e7494e338ce74952348d6338d273
def rw8:=[xB0,xB1,(b5 0 true xB2 xG3),xB2,xB4,xB5,xB6,xG3]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp8 : K2P rz8 rw8:=C2P rz8 rw8 (by decide +kernel)
def rz9:=0x56b4ac691a563494e52a52b4a4e738c63394e328ce719467594e338ce75952358d6348d253
def rw9:=[xB0,xB1,xB2,xB4,(b5 0 true xB5 xG3),xB5,xB6,xG3]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp9 : K2P rz9 rw9:=C2P rz9 rw9 (by decide +kernel)
def rz10:=0x52b4a5294a5294a52348d291a46319ce718c6719d2538ce74ace93a4e74ac634a4a33a4673
def rw10:=[xB0,xB1,(b5 0 true xB2 xG4),xB2,xB3,xB5,xB6,xG4]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp10 : K2P rz10 rw10:=C2P rz10 rw10 (by decide +kernel)
def rz11:=0x56b29ca54a5694a56348d2b1a4e739ca718c6719d6538ce339c65194675ac635a4a34a4672
def rw11:=[xB0,xB1,xB2,xB3,xB4,xB5,(b5 0 true xB6 xG4),xB6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp11 : K2P rz11 rw11:=C2P rz11 rw11 (by decide +kernel)
def rz12:=0x56b4ac691a563494e52a52b4a4e738c63394e328ce719467594e338ce75952358d6348d253
def rw12:=[xB0,xB1,xB2,xB3,xB4,(b5 0 true xB5 xG3),xB5,xB6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp12 : K2P rz12 rw12:=C2P rz12 rw12 (by decide +kernel)
def rz13:=0x4ab495294a4a94a4a749d253a46319ce718c6739ca939ce72ace93a4e72ace32a5231a4e73
def rw13:=[xB0,xB1,xB3,(b5 0 true xB4 xG2),xB4,xB5,xB6,xG2]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp13 : K2P rz13 rw13:=C2P rz13 rw13 (by decide +kernel)
def rz14:=0x56b29ca54a5694a56348d2b1a4e739ca718c6719d6538ce339c65194675ac635a4a34a4672
def rw14:=[xB0,xB1,xB2,xB3,xB5,(b5 0 true xB6 xG4),xB6,xG4]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp14 : K2P rz14 rw14:=C2P rz14 rw14 (by decide +kernel)
def rz15:=0x4e73ac6919d63494e5294a7294e538c6329ce549d292a4e5594e328ce55952348d2148d273
def rw15:=[xB0,(b5 0 true xB1 xG3),xB1,xB2,xB4,xB5,xB6,xG3]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp15 : K2P rz15 rw15:=C2P rz15 rw15 (by decide +kernel)
def rz16:=0x4e729ca5294e529d6348ceb1a4a7394e718c651956538ce54a4a93a4e54a4615a4a34a4673
def rw16:=[(b5 0 true xB0 xG4),xB0,xB1,xB2,xB3,xB4,xB5,xB6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp16 : K2P rz16 rw16:=C2P rz16 rw16 (by decide +kernel)
def rz17:=0x4e73ac6919d63494e5294a7294e538c6329ce549d292a4e5594e328ce55952348d2148d273
def rw17:=[xB0,(b5 0 true xB1 xG3),xB1,xB2,xB3,xB4,xB5,xB6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp17 : K2P rz17 rw17:=C2P rz17 rw17 (by decide +kernel)
def rz18:=0x4ab495294a4a94a4a749d253a46319ce718c6739ca939ce72ace93a4e72ace32a5231a4e73
def rw18:=[xB0,xB1,xB2,xB3,(b5 0 true xB4 xG2),xB4,xB5,xB6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp18 : K2P rz18 rw18:=C2P rz18 rw18 (by decide +kernel)
def rz19:=0x4ab494e93a4a74a4a94a5254a46318c6339ce749cab3a4e72a4e739ce72a52329d6319d273
def rw19:=[xB0,xB1,xB2,(b5 0 true xB3 xG2),xB3,xB4,xB5,xB6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp19 : K2P rz19 rw19:=C2P rz19 rw19 (by decide +kernel)
def rz20:=0x56b4ac691a5634a56749d2b3a4e738c6318c6739d6939ce7594e338ce7594e358d2348ce73
def rw20:=[xB0,xB1,xB2,xB3,(b5 0 true xB4 xG3),xB4,xB5,xB6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp20 : K2P rz20 rw20:=C2P rz20 rw20 (by decide +kernel)
def rz21:=0x4eb49ca92a4e54a4e94a5274a4a52842139ce749ceb3a4e739ce5394e739d2339563295273
def rw21:=[xB0,xB1,xB2,xB3,xB4,xB5,xB6,(b5 0 false xB2 xG3)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp21 : K2P rz21 rw21:=C2P rz21 rw21 (by decide +kernel)
def rz22:=0x4ab495294a4a9494a52a5254a46319ce7394e328ca7194672ace93a4e72ad232a5631a5253
def rw22:=[xB0,xB1,xB3,xB4,(b5 0 true xB5 xG2),xB5,xB6,xG2]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp22 : K2P rz22 rw22:=C2P rz22 rw22 (by decide +kernel)
def rz23:=0x4ab495294a4a9494a52a5254a46319ce7394e328ca7194672ace93a4e72ad232a5631a5253
def rw23:=[xB0,xB1,xB2,xB3,xB4,(b5 0 true xB5 xG2),xB5,xB6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp23 : K2P rz23 rw23:=C2P rz23 rw23 (by decide +kernel)
def rz24:=0x56b4aca92a5654a5654952b2a4e738421294a729d67394e759ce5394e759ca3594e3494a73
def rw24:=[xB0,xB1,xB2,xB4,xB5,xB6,xG3,(b5 0 false xB4 xG3)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp24 : K2P rz24 rw24:=C2P rz24 rw24 (by decide +kernel)
def rz25:=0x56b4ac691a5634a56749d2b3a4e738c6318c6739d6939ce7594e338ce7594e358d2348ce73
def rw25:=[xB0,xB1,xB2,(b5 0 true xB4 xG3),xB4,xB5,xB6,xG3]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp25 : K2P rz25 rw25:=C2P rz25 rw25 (by decide +kernel)
def rz26:=0x4ab294a54a4a94a4a94a5254a46319ca739ce749cab3a4e329c65194672ad232a5631a5272
def rw26:=[xB0,xB1,xB3,xB4,xB5,(b5 0 true xB6 xG2),xB6,xG2]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp26 : K2P rz26 rw26:=C2P rz26 rw26 (by decide +kernel)
def rz27:=0x4ab494e93a4a74a4a94a5254a46318c6339ce749cab3a4e72a4e739ce72a52329d6319d273
def rw27:=[xB0,xB1,(b5 0 true xB3 xG2),xB3,xB4,xB5,xB6,xG2]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp27 : K2P rz27 rw27:=C2P rz27 rw27 (by decide +kernel)
def rz28:=0x4ab294a54a4a94a4a94a5254a46319ca739ce749cab3a4e329c65194672ad232a5631a5272
def rw28:=[xB0,xB1,xB2,xB3,xB4,xB5,(b5 0 true xB6 xG2),xB6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp28 : K2P rz28 rw28:=C2P rz28 rw28 (by decide +kernel)
def rz29:=0x4e729ca5294e529d6348ceb1a4a7394e718c651956538ce54a4a93a4e54a4615a4a34a4673
def rw29:=[(b5 0 true xB0 xG4),xB0,xB1,xB2,xB3,xB5,xB6,xG4]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp29 : K2P rz29 rw29:=C2P rz29 rw29 (by decide +kernel)
def rz30:=0x4eb49ca92a4e54a4e94a5274a4a52842139ce749ceb3a4e739ce5394e739d2339563295273
def rw30:=[xB0,xB1,xB2,xB4,xB5,xB6,xG3,(b5 0 false xB2 xG3)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp30 : K2P rz30 rw30:=C2P rz30 rw30 (by decide +kernel)
def rz31:=0x56b4aca92a5654a5654952b2a4e7394a50842729d67394e759ce5394e759ca3594e3494a73
def rw31:=[xB0,xB1,xB2,xB3,xB4,xB5,xB6,(b5 0 false xB3 xG4)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp31 : K2P rz31 rw31:=C2P rz31 rw31 (by decide +kernel)
def rz32:=0x56b4aca92a5654a5654952b2a4e738421294a729d67394e759ce5394e759ca3594e3494a73
def rw32:=[xB0,xB1,xB2,xB3,xB4,xB5,xB6,(b5 0 false xB4 xG3)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp32 : K2P rz32 rw32:=C2P rz32 rw32 (by decide +kernel)
def rz33:=0x4eb49d294a4e94a4e5495272a4a529ce70842729ce7394e73ace93a4e73aca33a4e32a4a73
def rw33:=[xB0,xB1,xB2,xB3,xB5,xB6,xG4,(b5 0 false xB2 xG4)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp33 : K2P rz33 rw33:=C2P rz33 rw33 (by decide +kernel)
def rz34:=0x56b4ace93a5674a56348d2b1a4e738c6318c6719d6538ce75a4e739ce75a46359ca349c673
def rw34:=[xB0,xB1,xB2,(b5 0 true xB3 xG4),xB3,xB4,xB5,xB6]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp34 : K2P rz34 rw34:=C2P rz34 rw34 (by decide +kernel)
def rz35:=0x56b4ace93a5674a56348d2b1a4e738c6318c6719d6538ce75a4e739ce75a46359ca349c673
def rw35:=[xB0,xB1,xB2,(b5 0 true xB3 xG4),xB3,xB5,xB6,xG4]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp35 : K2P rz35 rw35:=C2P rz35 rw35 (by decide +kernel)
def rz36:=0x4eb49ca92a4e54a4e94a5274a421094a539ce749ceb3a4e739ce5394e739d2339563295273
def rw36:=[xB0,xB1,xB3,xB4,xB5,xB6,xG2,(b5 0 false xB3 xG2)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp36 : K2P rz36 rw36:=C2P rz36 rw36 (by decide +kernel)
def rz37:=0x56b4aca92a5654a5654952b2a4e7394a50842729d67394e759ce5394e759ca3594e3494a73
def rw37:=[xB0,xB1,xB2,xB3,xB5,xB6,xG4,(b5 0 false xB3 xG4)]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp37 : K2P rz37 rw37:=C2P rz37 rw37 (by decide +kernel)
def rz38:=0x52b4a5294a529494a52a5294a46319ce7384e328ca7194674ace93a4e74ad234a5633a5213
def rw38:=[xB0,xB1,(b5 0 true xB2 xG5),xB2,xB3,xB4,xB6,xG5]
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rp38 : K2P rz38 rw38:=C2P rz38 rw38 (by decide +kernel)
def rlp_20:=[(12,1,rz6,rw6),(12,1,rz7,rw7),(12,1,rz8,rw8),(12,1,rz9,rw9),(12,1,rz10,rw10),(12,1,rz11,rw11),(12,1,rz12,rw12),(12,1,rz13,rw13),(12,1,rz14,rw14),(12,1,rz15,rw15),(12,1,rz16,rw16),(12,1,rz17,rw17),(12,1,rz18,rw18),(12,1,rz19,rw19),(12,1,rz20,rw20),(12,1,rz21,rw21),(12,1,rz22,rw22),(12,1,rz23,rw23),(12,1,rz24,rw24),(12,1,rz25,rw25),(12,1,rz26,rw26),(12,1,rz27,rw27),(12,1,rz28,rw28),(12,1,rz29,rw29),(12,1,rz30,rw30),(12,1,rz31,rw31),(12,1,rz32,rw32),(12,1,rz33,rw33),(12,1,rz34,rw34),(12,1,rz35,rw35),(12,1,rz36,rw36),(12,1,rz37,rw37),(12,1,rz38,rw38)]
lemma rlpl_20 : ∀ s∈rlp_20,BinarySearch.look (lz 0) (mz 0) gK 14 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[rlp_20,A8,B7,E1,E9] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact rp6
 · exact rp7
 · exact rp8
 · exact rp9
 · exact rp10
 · exact rp11
 · exact rp12
 · exact rp13
 · exact rp14
 · exact rp15
 · exact rp16
 · exact rp17
 · exact rp18
 · exact rp19
 · exact rp20
 · exact rp21
 · exact rp22
 · exact rp23
 · exact rp24
 · exact rp25
 · exact rp26
 · exact rp27
 · exact rp28
 · exact rp29
 · exact rp30
 · exact rp31
 · exact rp32
 · exact rp33
 · exact rp34
 · exact rp35
 · exact rp36
 · exact rp37
 · exact rp38
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r2C_20 : BinarySearch.chkSym [] j6 0 14 2 0x0 1=false:=BinarySearch.rootCachedSym_cut (Lq:=[]) (Lp:=rlp_20) (by simp) rlpl_20 (by decide +kernel)
def r2M : List (ℕ × ℕ):=[(25711793345860767744550883529714641677011710345901002320773120,0),(46768052394588893382517914646921056628989841375232,0),(680564733841876926926749214863536422912,0),(1532495540865888858358347027150309183618739122183602176,0),(11417981541647679048466287755595961091061972992,0),(32768,0),(36893488147419103232,0),(1024,0),(262144,0),(67108864,0),(17592186044416,0),(18446744073709551616,0),(73786976294838206464,0),(9444732965739290427392,0),(302231454903657293676544,0),(9903520314283042199192993792,0),(316912650057057350374175801344,0),(324518553658426726783156020576256,0),(2658455991569831745807614120560689152,0),(10889035741470030830827987437816582766592,0),(348449143727040986586495598010130648530944,0),(365375409332725729550921208179070754913983135744,0),(95780971304118053647396689196894323976171195136475136,0),(25108406941546723055343157692830665664409421777856138051584,0),(13164036458569648337239753460458804039861886925068638906788872192,0),(105312291668557186697918027683670432318895095400549111254310977536,0),(220855883097298041197912187592864814478435487109452369765200775161577472,0),(0,1)]
lemma af7 : cn r2M=true:=by decide +kernel
lemma an6 : ∀ p∈r2M,BinarySearch.chkSym [] j6 0 14 2 p.1 p.2=false:=by
 intro p hp;simp only[r2M,A8,B7,E1,E9] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact r2F_0
 · exact r2F_1
 · exact r2F_2
 · exact r2F_3
 · exact r2F_4
 · exact r2F_5
 · exact r2F_6
 · exact r2C_0
 · exact r2C_1
 · exact r2C_2
 · exact r2C_3
 · exact r2C_4
 · exact r2C_5
 · exact r2C_6
 · exact r2C_7
 · exact r2C_8
 · exact r2C_9
 · exact r2C_10
 · exact r2C_11
 · exact r2C_12
 · exact r2C_13
 · exact r2C_14
 · exact r2C_15
 · exact r2C_16
 · exact r2C_17
 · exact r2C_18
 · exact r2C_19
 · exact r2C_20
lemma zi {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 2 S):False :=
 BinarySearch.rejectMinimumS2 (Q:=j6) (L:=15) x7 x9 af u7 bj jw (by decide +kernel) (by decide) (by decide)
  ty e d k9 r2M (k7 af7).1 (k7 af7).2 an6
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r3P_0 : BinarySearch.chkSym [] dw 0 14 3 0x200001201004201100204200092202011004200002066021540000048400 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r3P_1 : BinarySearch.chkSym [] dw 0 14 3 0x40000000000004000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r3P_2 : BinarySearch.chkSym [] dw 0 14 3 0x10000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r3P_3 : BinarySearch.chkSym [] dw 0 14 3 0x40000000000000000000000000000000000 0=false:=by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma r3P_4 : BinarySearch.chkSym [] dw 0 14 3 0x0 1=false:=by decide +kernel
def r3M : List (ℕ × ℕ):=[(220856001599363071705873194234056132826870300705885032493775410730140672,0),(302231454903657360785408,0),(18446744073709551616,0),(348449143727040986586495598010130648530944,0),(0,1)]
lemma af8 : cn r3M=true:=by decide +kernel
lemma an8 : ∀ p∈r3M,BinarySearch.chkSym [] dw 0 14 3 p.1 p.2=false:=by
 intro p hp;simp only[r3M,A8,B7,E1,E9] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl
 · exact r3P_0
 · exact r3P_1
 · exact r3P_2
 · exact r3P_3
 · exact r3P_4
lemma zj {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 3 S):False :=
 BinarySearch.rejectMinimumS2 (Q:=dw) (L:=15) x7 x9 af u7 bj jw (by decide +kernel) (by decide) (by decide)
  uc e d k9 r3M (k7 af8).1 (k7 af8).2 an8
lemma ar6 : BinarySearch.chk [] nh 0 14 4 FF 1=false:=by decide +kernel
lemma zk {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 4 S):False :=
 v0 (Q:=nh) (L:=15) (by decide +kernel) (by decide) (by decide) ud e d (a0.of_sol k9) ar6
def ni:=pr (jq.map λ e=>(e.1,e.2 - 5)) 0
lemma ue : ∀ e∈ni,a5 5 e:=by intro e he;simp only[ni,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (r3 x hx)
lemma ar7 : BinarySearch.chk [] ni 0 14 5 FF 1=false:=by decide +kernel
lemma zl {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 5 S):False :=
 v0 (Q:=ni) (L:=15) (by decide +kernel) (by decide) (by decide) ue e d (a0.of_sol k9) ar7
def nj:=pr (jq.map λ e=>(e.1,e.2 - 6)) 0
lemma uf : ∀ e∈nj,a5 6 e:=by intro e he;simp only[nj,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (r3 x hx)
lemma ar8 : BinarySearch.chk [] nj 0 14 6 FF 1=false:=by decide +kernel
lemma zm {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 6 S):False :=
 v0 (Q:=nj) (L:=15) (by decide +kernel) (by decide) (by decide) uf e d (a0.of_sol k9) ar8
def nk:=pr (jq.map λ e=>(e.1,e.2 - 7)) 0
lemma ug : ∀ e∈nk,a5 7 e:=by intro e he;simp only[nk,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (r3 x hx)
lemma ar9 : BinarySearch.chk [] nk 0 14 7 FF 1=false:=by decide +kernel
lemma zn {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 7 S):False :=
 v0 (Q:=nk) (L:=15) (by decide +kernel) (by decide) (by decide) ug e d (a0.of_sol k9) ar9
def nm:=pr (jq.map λ e=>(e.1,e.2 - 8)) 0
lemma uh : ∀ e∈nm,a5 8 e:=by intro e he;simp only[nm,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (r3 x hx)
lemma as0 : BinarySearch.chk [] nm 0 14 8 FF 1=false:=by decide +kernel
lemma zp {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 8 S):False :=
 v0 (Q:=nm) (L:=15) (by decide +kernel) (by decide) (by decide) uh e d (a0.of_sol k9) as0
def nn:=pr (jq.map λ e=>(e.1,e.2 - 9)) 0
lemma uk : ∀ e∈nn,a5 9 e:=by intro e he;simp only[nn,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (r3 x hx)
lemma as1 : BinarySearch.chk [] nn 0 14 9 FF 1=false:=by decide +kernel
lemma zq {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 9 S):False :=
 v0 (Q:=nn) (L:=15) (by decide +kernel) (by decide) (by decide) uk e d (a0.of_sol k9) as1
def gn:=pr (jq.map λ e=>(e.1,e.2 - 10)) 0
lemma ru : ∀ e∈gn,a5 10 e:=by intro e he;simp only[gn,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (r3 x hx)
lemma an1 : BinarySearch.chk [] gn 0 14 10 FF 1=false:=by decide +kernel
lemma wn {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 10 S):False :=
 v0 (Q:=gn) (L:=15) (by decide +kernel) (by decide) (by decide) ru e d (a0.of_sol k9) an1
def gp:=pr (jq.map λ e=>(e.1,e.2 - 11)) 0
lemma rv : ∀ e∈gp,a5 11 e:=by intro e he;simp only[gp,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (r3 x hx)
lemma an2 : BinarySearch.chk [] gp 0 14 11 FF 1=false:=by decide +kernel
lemma wp {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 11 S):False :=
 v0 (Q:=gp) (L:=15) (by decide +kernel) (by decide) (by decide) rv e d (a0.of_sol k9) an2
def gq:=pr (jq.map λ e=>(e.1,e.2 - 12)) 0
lemma rx : ∀ e∈gq,a5 12 e:=by intro e he;simp only[gq,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (r3 x hx)
lemma an3 : BinarySearch.chk [] gq 0 14 12 FF 1=false:=by decide +kernel
lemma wq {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 12 S):False :=
 v0 (Q:=gq) (L:=15) (by decide +kernel) (by decide) (by decide) rx e d (a0.of_sol k9) an3
def gr:=pr (jq.map λ e=>(e.1,e.2 - 13)) 0
lemma ry : ∀ e∈gr,a5 13 e:=by intro e he;simp only[gr,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (r3 x hx)
lemma an4 : BinarySearch.chk [] gr 0 14 13 FF 1=false:=by decide +kernel
lemma wt {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 13 S):False :=
 v0 (Q:=gr) (L:=15) (by decide +kernel) (by decide) (by decide) ry e d (a0.of_sol k9) an4
def gu:=pr (jq.map λ e=>(e.1,e.2 - 14)) 0
lemma rz : ∀ e∈gu,a5 14 e:=by intro e he;simp only[gu,pr] at he;obtain⟨x,hx,rfl⟩:=B1.1 (A9 he);exact a9 (r3 x hx)
lemma an5 : BinarySearch.chk [] gu 0 14 14 FF 1=false:=by decide +kernel
lemma wu {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 14 S):False :=
 v0 (Q:=gu) (L:=15) (by decide +kernel) (by decide) (by decide) rz e d (a0.of_sol k9) an5
lemma ww (t:ℕ)(h:2≤ t)(j:t< 15){S:I ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 t S):False:=by
 interval_cases t
 · exact zi e d
 · exact zj e d
 · exact zk e d
 · exact zl e d
 · exact zm e d
 · exact zn e d
 · exact zp e d
 · exact zq e d
 · exact wn e d
 · exact wp e d
 · exact wq e d
 · exact wt e d
 · exact wu e d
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
lemma l9 {S:Set ℕ}{w:Y ℕ}(e:∀ x∈w,x∈S)(d:0∈S)(i:ℕ):w.getD i 0∈S:=by
 rw[List.getD_eq_getElem?_getD]
 by_cases h:i< w.length
 · rw[List.getElem?_eq_getElem h];exact e _ (List.getElem_mem h)
 · rw[List.getElem?_eq_none (by omega)];exact d
lemma ex_sol {T:ℕ}(k:Y Gate):∀ (w:Y ℕ) (S:Set ℕ),(∀ x∈w,x∈S)->0∈S->m∈S -> (∀ g∈k,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> (∃ i,(ex m k w).getD i 0=T)->Sol Z0 m T k.length S:=by
 induction k with
 | nil =>rintro w S hw h0 _ _ ⟨i,rfl⟩;exact .done (l9 hw h0 i)
 | cons g k ih =>
  intro w S hw h0 hm hg hT;have n:=λ x hx=>hg x (C5 _ hx);have rd:=λ i=>l9 hw h0 i
  have e:gv m w g∈S->Sol Z0 m T (g :: k).length S:=λ h =>
   (ih (w++[gv m w g]) S (λ x hx=>by
    simp only[C3,B7] at hx
    rcases hx with hx|rfl
    · exact hw x hx
    · exact h) h0 hm n hT).mono (by simp) H9
  have go:Sol Z0 m T k.length (insert (gv m w g) S):=ih (w++[gv m w g]) _ (λ x hx=>by
    simp only[C3,B7] at hx
    rcases hx with hx|rfl
    · exact A4 (hw x hx)
    · exact A3 rfl) (A4 h0) (A4 hm) n hT
  obtain⟨t,u⟩:=hg g F3;obtain⟨o,l⟩:=g;simp only[B8,D3] at t
  rcases t with rfl|rfl|rfl
  · match l with
    | []=>exact e hm
    | [i]=>exact e (rd i)
    | i :: j :: _=>exact .bi (d:=false) (rd i) (rd j) (fd _ _ _) go
  · match l with
    | []=>exact e h0
    | [i]=>exact e (rd i)
    | i :: j :: _=>exact .bi (d:=true) (rd i) (rd j) (fd _ _ _) go
  · match l with
    | []=>exact e hm
    | i :: _=>exact .un (rd i) go
lemma ai8 {w:Y ℕ}(d:∀ x∈w,x&&&m=x)(g:Gate):gv m w g&&&m=gv m w g:=by
 have rd:∀ i,w.getD i 0&&&m=w.getD i 0:=λ i=>l9 (S:={x|x&&&m=x}) d (by simp) i;unfold gv
 split
 · simp
 · exact rd _
 · rw[C0,rd]
 · simp
 · exact rd _
 · rw[Nat.and_or_distrib_right,rd,rd]
 · simp
 · rw[az (C2 m),rd]
 · simp
lemma sv {d:Y Gate}:∀ {w:Y ℕ},(∀ x∈w,x&&&m=x)->∀ x∈ex m d w,x&&&m=x:=by
 induction d with
 | nil=>intro w hw;exact hw
 | cons g d ih =>
  intro w hw;refine ih (w:=w++[gv m w g]) λ x hx=>?_;simp only[C3,B7] at hx
  rcases hx with hx|rfl
  · exact hw x hx
  · exact ai8 m hw g
lemma cx (w:Y ℕ)(b i:ℕ):(w.map (λ x=>x.testBit b)).getD i false=(w.getD i 0).testBit b:=by
 rw[List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
 cases w[i]?<;>simp
lemma ai7 {b:ℕ}(hb:m.testBit b=true)(w:Y ℕ)(g:Gate)(hg:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) : (gv m w g).testBit b=g.op.eval (g.inputs.map λ i=>(w.map (λ x=>x.testBit b)).getD i false):=by
 have e1:∀ l,GateOp.and.eval l=l.all id:=λ_=>rfl;have e2:∀ l,GateOp.or.eval l=l.any id:=λ_=>rfl;have e3:∀ l,GateOp.not.eval l=!(l.headD false):=λ_=>rfl;obtain⟨o,l⟩:=g;obtain⟨e,d⟩:=hg;simp only[cx];simp only[B8,D3] at e;simp only at d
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
lemma sq {b:ℕ}(hb:m.testBit b=true)(d:Y Gate):∀ (w:Y ℕ), (∀ g∈d,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> (ex m d w).map (λ x=>x.testBit b) = d.foldl (λ w g=>w++[g.op.eval (g.inputs.map λ i=>w.getD i false)]) (w.map (λ x=>x.testBit b)):=by
 induction d with
 | nil=>intro w _;rfl
 | cons g d ih =>intro w hg;rw[List.foldl_cons,<-ai7 m hb w g (hg g F3)];have:=ih (w++[gv m w g]) (λ x hx=>hg x (C5 _ hx));rw[K3] at this;exact this
end circuit
def f (x:Fin 7->Bool):Bool:=!(((((((((((x 0 && x 1) && x 2) || ((x 0 && x 1) && x 3)) || ((x 0 && x 1) && x 4)) || ((x 2 && x 3) && x 4)) || ((x 0 && x 2) && x 5)) || (((x 1 && x 3) && x 4) && x 5)) || ((x 1 && x 3) && x 6)) || (((x 0 && x 2) && x 4) && x 6)) || (((x 2 && x 3) && x 5) && x 6)))
def EF : ℕ:=((((((((((((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 2 0) ||| ((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 3 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 4 0)) ||| ((rawP.getD 2 0 &&& rawP.getD 3 0) &&& rawP.getD 4 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 2 0) &&& rawP.getD 5 0)) ||| (((rawP.getD 1 0 &&& rawP.getD 3 0) &&& rawP.getD 4 0) &&& rawP.getD 5 0)) ||| ((rawP.getD 1 0 &&& rawP.getD 3 0) &&& rawP.getD 6 0)) ||| (((rawP.getD 0 0 &&& rawP.getD 2 0) &&& rawP.getD 4 0) &&& rawP.getD 6 0)) ||| (((rawP.getD 2 0 &&& rawP.getD 3 0) &&& rawP.getD 5 0) &&& rawP.getD 6 0))) ^^^ mz 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yd : EF&&&mz 0=tz 0:=by decide +kernel
lemma aa6 : rawP.length=7:=rfl
lemma jt (b:ℕ):C6 (λ v:Fin 7=>(rawP.getD v.val 0).testBit b)=rawP.map (λ x=>x.testBit b):=by
 apply List.ext_getElem
 · simp[aa6]
 · intro i h1 h2;have:i< rawP.length:=by simpa using h2
   rw[List.getElem_ofFn,List.getElem_map,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem this];rfl
lemma yw (k:ℕ)(d:(mz 0).testBit k=true):EF.testBit k=f (λ v:Fin 7=>(rawP.getD v.val 0).testBit k):=by simp only[f,EF,B6,C9,A2,d,Bool.xor_true]<;>rfl
theorem ag2 (D:PEqualNP.CircuitLowerBounds.Circuit)(hD:PEqualNP.MetaComplexity.FanInTwo D)(hf:∀ y:Fin 7->J,D.eval (C6 y)=f y) : Sol Z0 (mz 0) (tz 0) D.size (C (mz 0) (WZ [] 0)):=by
 obtain⟨e,u⟩:=D;let z:ℕ->Fin 7->J:=λ k v=>(rawP.getD v.val 0).testBit k;let d:Y ℕ:=rawP.map (·&&&mz 0)
 have t:∀ x∈d,x&&&mz 0=x:=by intro x hx;simp only[d,B1] at hx;obtain⟨w,_,rfl⟩:=hx;rw[C0,C2]
 have n:∀ x∈d,x∈C (mz 0) (WZ [] 0):=by intro x hx;simp only[d,B1] at hx;obtain⟨w,hw,rfl⟩:=hx;exact A3 ⟨w,by simp[u5,hw],rfl⟩
 have j:∀ k,(mz 0).testBit k=true->d.map (λ x=>x.testBit k)=C6 (z k):=by intro k hk;simp only[d,J1,Function.comp_def,A2,hk,E6];rw[jt]
 have h1:(ex (mz 0) e d).getD u 0=tz 0:=by
  rw[<-yd];have h2:∀ x∈ex (mz 0) e d,x&&&mz 0=x:=sv (mz 0) t;have h0:=l9 (S:={x|x&&&mz 0=x}) h2 (by simp) u;apply A7;intro k;have e1:=congrArg (λ x=>x.testBit k) h0;simp only[A2] at e1;rw[<-e1,A2]
  cases hk:(mz 0).testBit k with
  | false=>simp
  | true =>
   simp only[E6];rw[<-cx,sq (mz 0) hk e d hD,j k hk];have h:=hf (z k)
   change(e.foldl (λ w g=>w++[g.op.eval (g.inputs.map λ i=>w.getD i false)])
    (C6 (z k))).getD u false=f (z k) at h
   rw[h];exact(yw k hk).symm
 exact ex_sol (mz 0) e d (C (mz 0) (WZ [] 0))
  n (A4 (Set.mem_insert _ _)) (A4 (L5 _ rfl))
  hD ⟨u,h1⟩
lemma su {T:ℕ}(m:ℕ)(gs:Y Gate):∀ (w:Y ℕ) (S:Set ℕ), (∀ x∈w,x∈S)->0∈S->m∈S -> (∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> (∃ g∈gs,g.op=GateOp.not) -> (∃ i,(ex m gs w).getD i 0=T) -> Sol Z0 m T (gs.length - 1) S∨∃ t,1≤ t∧∃ S0:I ℕ,(S0:Set ℕ)⊆S∧Live Z0 m T gs.length t S0:=by
 induction gs with
 | nil=>intro _ _ _ _ _ _ hnot;simp at hnot
 | cons g gs ih =>
  intro w S hw h0 hm hg hnot hT;have h4:=λ x hx=>hg x (C5 _ hx);have rd:=λ i=>l9 hw h0 i
  have n:gv m w g∈S->∀ x∈w++[gv m w g],x∈S:=λ h x hx=>by
   simp only[C3,B7] at hx;rcases hx with hx|rfl;exact hw x hx;exact h
  have v:∀ x∈w++[gv m w g],x∈insert (gv m w g) S:=λ x hx=>by
   simp only[C3,B7] at hx;rcases hx with hx|rfl;exact A4 (hw x hx);exact A3 rfl
  obtain⟨h9,q0⟩:=hg g F3;obtain⟨o,l⟩:=g;simp only[B8,D3] at h9
  rcases h9 with rfl|rfl|rfl
  · have u:∃ g'∈gs,g'.op=GateOp.not:=by
     rcases hnot with ⟨g',hg',ho⟩;simp only[A8] at hg';rcases hg' with rfl|hg';simp at ho;exact⟨g',hg',ho⟩
    match l with
    | []=>exact A3 (ex_sol m gs (w++[gv m w ⟨.and,[]⟩]) S (n hm) h0 hm h4 hT)
    | [i]=>exact A3 (ex_sol m gs (w++[gv m w ⟨.and,[i]⟩]) S (n (rd i)) h0 hm h4 hT)
    | i :: j :: _ =>
     rcases ih (w++[gv m w ⟨.and,i :: j :: _⟩]) (insert (op false (w.getD i 0) (w.getD j 0)) S) v (A4 h0) (A4 hm) h4 u hT with hs|⟨t,ht,S1,z,h5⟩
     · exact A3 ((Sol.bi (d:=false) (rd i) (rd j) (fd _ _ _) hs).mono (by cases gs<;>simp at u⊢) H9)
     · by_cases hz:op false (w.getD i 0) (w.getD j 0)∈S1
       · by_cases h6:w.getD i 0=w.getD j 0
         · have h3:(S1:Set ℕ)⊆S:=λ x hx=>(z hx).elim (λ e=>by subst e;rw[h6,v9];exact rd j) id
           exact A3 (h5.sol.mono le_rfl h3)
         · refine A4 ⟨t,ht,insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op false (w.getD i 0) (w.getD j 0)))),?_,Live.bi h6 (fd _ _ _) (by rwa[C4 hz])⟩;intro x hx;simp at hx;rcases hx with rfl|rfl|⟨h1,h2⟩;exact rd i;exact rd j;exact(z h1).resolve_left h2
       · exact A3 (h5.sol.mono le_rfl (λ x hx=>(z hx).resolve_left (λ e=>hz (e ▸ hx))))
  · have u:∃ g'∈gs,g'.op=GateOp.not:=by
     rcases hnot with ⟨g',hg',ho⟩;simp only[A8] at hg';rcases hg' with rfl|hg';simp at ho;exact⟨g',hg',ho⟩
    match l with
    | []=>exact A3 (ex_sol m gs (w++[gv m w ⟨.or,[]⟩]) S (n h0) h0 hm h4 hT)
    | [i]=>exact A3 (ex_sol m gs (w++[gv m w ⟨.or,[i]⟩]) S (n (rd i)) h0 hm h4 hT)
    | i :: j :: _ =>
     rcases ih (w++[gv m w ⟨.or,i :: j :: _⟩]) (insert (op true (w.getD i 0) (w.getD j 0)) S) v (A4 h0) (A4 hm) h4 u hT with hs|⟨t,ht,S1,z,h5⟩
     · exact A3 ((Sol.bi (d:=true) (rd i) (rd j) (fd _ _ _) hs).mono (by cases gs<;>simp at u⊢) H9)
     · by_cases hz:op true (w.getD i 0) (w.getD j 0)∈S1
       · by_cases h6:w.getD i 0=w.getD j 0
         · have h3:(S1:Set ℕ)⊆S:=λ x hx=>(z hx).elim (λ e=>by subst e;rw[h6,v9];exact rd j) id
           exact A3 (h5.sol.mono le_rfl h3)
         · refine A4 ⟨t,ht,insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op true (w.getD i 0) (w.getD j 0)))),?_,Live.bi h6 (fd _ _ _) (by rwa[C4 hz])⟩;intro x hx;simp at hx;rcases hx with rfl|rfl|⟨h1,h2⟩;exact rd i;exact rd j;exact(z h1).resolve_left h2
       · exact A3 (h5.sol.mono le_rfl (λ x hx=>(z hx).resolve_left (λ e=>hz (e ▸ hx))))
  · match l with
    | []=>exact A3 (ex_sol m gs (w++[gv m w ⟨.not,[]⟩]) S (n hm) h0 hm h4 hT)
    | i :: _ =>
     have go:=ex_sol m gs (w++[gv m w ⟨.not,i :: _⟩]) (insert (w.getD i 0^^^m) S) v (A4 h0) (A4 hm) h4 hT;obtain⟨k,hk,t,S1,z,h5⟩:=go.live
     by_cases hz:w.getD i 0^^^m∈S1
     · have h3:((insert (w.getD i 0) (S1.erase (w.getD i 0^^^m)):I ℕ):Set ℕ)⊆S:=by
        intro x hx;simp at hx;rcases hx with rfl|⟨h1,h2⟩;exact rd i;exact(z h1).resolve_left h2
       have h8:Live Z0 m T (k+1) (t+1) (insert (w.getD i 0) (S1.erase (w.getD i 0^^^m))):=Live.un (by rwa[C4 hz])
       by_cases h7:k=gs.length
       · subst h7;exact A4 ⟨t+1,by omega,_,h3,h8⟩
       · exact A3 (h8.sol.mono (by simp;omega) h3)
     · exact A3 (h5.sol.mono (by simp;omega) (λ x hx=>(z hx).resolve_left (λ e=>hz (e ▸ hx))))
section dual7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def g4 : GateOp->Bool
 | .not=>true
 | _=>false
lemma ak (o:GateOp):g4 o=true ↔ o=.not:=by cases o<;>simp[g4]
def dd (gs:List Gate):Prop:=∀ g∈gs,g.op≠.not
def b4 (gs:List Gate)(w:List Bool):List Bool := gs.foldl (λ acc g=>acc++[g.op.eval (g.inputs.map λ i=>acc.getD i false)]) w
lemma r9 (d e:Y Gate)(w:Y J) : b4 (d++e) w=b4 e (b4 d w):=List.foldl_append
lemma b9 {α:Type}(a b:Y α)(d:α)(i:ℕ) : (a++b).getD i d=if i< a.length then a.getD i d else b.getD (i - a.length) d:=by
 simp only[List.getD_eq_getElem?_getD,List.getElem?_append]
 split_ifs<;>rfl
lemma ms (o:GateOp)(n:o=.and∨o=.or)(k e:Y J)(j:k.length=e.length)(d:∀ i,k.getD i false≤ e.getD i false):o.eval k≤ o.eval e:=by
 rcases n with rfl|rfl
 · induction k generalizing e with
   | nil=>cases e<;>simp at j⊢
   | cons a ta ih =>
    cases e with
    | nil=>simp at j
    | cons b tb =>
     have h0:=d 0;simp at h0;have h:=ih tb (by simpa using j) (λ i=>d (i+1));simp only[GateOp.eval,List.all_cons] at h⊢
     cases a<;>cases b<;>first|(exact absurd h0 (by decide))|simp_all
 · induction k generalizing e with
   | nil=>cases e<;>simp at j⊢
   | cons a ta ih =>
    cases e with
    | nil=>simp at j
    | cons b tb =>
     have h0:=d 0;simp at h0;have h:=ih tb (by simpa using j) (λ i=>d (i+1));simp only[GateOp.eval,List.any_cons] at h⊢
     cases a<;>cases b<;>first|(exact absurd h0 (by decide))|simp_all
lemma d7 (d:Y Gate)(e:∀ g∈d,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp))(n:dd d):∀ (w1 w2:Y J),w1.length=w2.length -> (∀ i,w1.getD i false≤ w2.getD i false) -> (b4 d w1).length=(b4 d w2).length ∧ ∀ i,(b4 d w1).getD i false≤ (b4 d w2).getD i false:=by
 induction d with
 | nil=>intro w1 w2 hl hle;exact⟨hl,hle⟩
 | cons g d ih =>
  intro w1 w2 hl hle;have hg:=e g F3;have t:g.op≠.not:=n g F3
  have ho:g.op=.and∨g.op=.or:=by
   simp only[B8,D3] at hg
   rcases hg with h|h|h
   · exact A3 h
   · exact A4 h
   · exact absurd h t
  have j:g.op.eval (g.inputs.map λ i=>w1.getD i false)≤ g.op.eval (g.inputs.map λ i=>w2.getD i false):=by
   apply ms g.op ho _ _ (by simp);intro i
   by_cases hi:i< g.inputs.length
   · simp only[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,L3];exact hle _
   · have h1:(g.inputs.map λ i=>w1.getD i false)[i]?=none:=List.getElem?_eq_none (by simpa using hi);have h2:(g.inputs.map λ i=>w2.getD i false)[i]?=none:=List.getElem?_eq_none (by simpa using hi);rw[List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,h1,h2]
  refine ih (λ x hx=>e x (C5 _ hx)) (λ x hx=>n x (C5 _ hx))
   _ _ (by simp[hl]) (λ i=>?_)
  rw[b9,b9,hl]
  split_ifs with hlt
  · exact hle i
  · cases (i - w2.length) with
    | zero=>simpa using j
    | succ k=>simp
lemma kf {T:ℕ}(m:ℕ)(v:Y Gate):∀ (w:Y ℕ) (S:Set ℕ), (∀ x∈w,x∈S)->0∈S->m∈S -> (∀ g∈v,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> dd v -> (∃ i,(ex m v w).getD i 0=T) -> ∃ q≤ v.length,Steps m T q 0 S:=by
 induction v with
 | nil =>intro w S hw h0 _ _ _ ⟨i,hi⟩;exact⟨0,le_rfl,.done (hi ▸ l9 hw h0 i)⟩
 | cons g v ih =>
  intro w S hw h0 hm hg hnn hT;have u:=λ x hx=>hg x (C5 _ hx);have n:dd v:=λ x hx=>hnn x (C5 _ hx);have rd:=λ i=>l9 hw h0 i
  have e:gv m w g∈S->∀ x∈w++[gv m w g],x∈S:=λ h x hx=>by
   simp only[C3,B7] at hx;rcases hx with hx|rfl;exact hw x hx;exact h
  have t:∀ x∈w++[gv m w g],x∈insert (gv m w g) S:=λ x hx=>by
   simp only[C3,B7] at hx;rcases hx with hx|rfl;exact A4 (hw x hx);exact A3 rfl
  obtain⟨z,h2⟩:=hg g F3;have h1:g.op≠.not:=hnn g F3;obtain⟨o,l⟩:=g;simp only[B8,D3] at z
  rcases z with rfl|rfl|rfl
  · match l with
    | [] =>obtain⟨q,hq,k⟩:=ih (w++[gv m w ⟨.and,[]⟩]) S (e hm) h0 hm u n hT;exact⟨q,by simp;omega,k⟩
    | [i] =>obtain⟨q,hq,k⟩:=ih (w++[gv m w ⟨.and,[i]⟩]) S (e (rd i)) h0 hm u n hT;exact⟨q,by simp;omega,k⟩
    | i :: j :: _ =>obtain⟨q,hq,k⟩:=ih (w++[gv m w ⟨.and,i :: j :: _⟩]) (insert (op false (w.getD i 0) (w.getD j 0)) S) t (A4 h0) (A4 hm) u n hT;exact⟨q+1,by simp;omega,.bi (d:=false) (rd i) (rd j) k⟩
  · match l with
    | [] =>obtain⟨q,hq,k⟩:=ih (w++[gv m w ⟨.or,[]⟩]) S (e h0) h0 hm u n hT;exact⟨q,by simp;omega,k⟩
    | [i] =>obtain⟨q,hq,k⟩:=ih (w++[gv m w ⟨.or,[i]⟩]) S (e (rd i)) h0 hm u n hT;exact⟨q,by simp;omega,k⟩
    | i :: j :: _ =>obtain⟨q,hq,k⟩:=ih (w++[gv m w ⟨.or,i :: j :: _⟩]) (insert (op true (w.getD i 0) (w.getD j 0)) S) t (A4 h0) (A4 hm) u n hT;exact⟨q+1,by simp;omega,.bi (d:=true) (rd i) (rd j) k⟩
  · exact absurd rfl h1
lemma ss {T:ℕ}(m:ℕ)(n:Y Gate):∀ (w:Y ℕ) (S:Set ℕ), (∀ x∈w,x∈S)->0∈S->m∈S -> (∀ g∈n,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> (2≤ (n.filter (λ g=>g4 g.op)).length) -> (∃ i,(ex m n w).getD i 0=T) -> Sol Z0 m T (n.length - 1) S∨∃ t,2≤ t∧∃ S0:I ℕ,(S0:Set ℕ)⊆S∧Live Z0 m T n.length t S0:=by
 induction n with
 | nil=>intro _ _ _ _ _ _ h2;simp at h2
 | cons g n ih =>
  intro w S hw h0 hm hg h2 hT;have v:=λ x hx=>hg x (C5 _ hx);have rd:=λ i=>l9 hw h0 i
  have k:gv m w g∈S->∀ x∈w++[gv m w g],x∈S:=λ h x hx=>by
   simp only[C3,B7] at hx;rcases hx with hx|rfl;exact hw x hx;exact h
  have u:∀ x∈w++[gv m w g],x∈insert (gv m w g) S:=λ x hx=>by
   simp only[C3,B7] at hx;rcases hx with hx|rfl;exact A4 (hw x hx);exact A3 rfl
  obtain⟨h8,q0⟩:=hg g F3;obtain⟨o,l⟩:=g;simp only[B8,D3] at h8
  rcases h8 with rfl|rfl|rfl
  · have h7:2≤ (n.filter (λ g=>g4 g.op)).length:=by simpa[g4] using h2
    have z:1≤ n.length:=by have:=List.length_filter_le (λ g:Gate=>g4 g.op) n;omega
    match l with
    | []=>exact A3 (ex_sol m n (w++[gv m w ⟨.and,[]⟩]) S (k hm) h0 hm v hT)
    | [i]=>exact A3 (ex_sol m n (w++[gv m w ⟨.and,[i]⟩]) S (k (rd i)) h0 hm v hT)
    | i :: j :: _ =>
     rcases ih (w++[gv m w ⟨.and,i :: j :: _⟩]) (insert (op false (w.getD i 0) (w.getD j 0)) S) u (A4 h0) (A4 hm) v h7 hT with hs|⟨t,ht,S1,hS1,hl1⟩
     · exact A3 ((Sol.bi (d:=false) (rd i) (rd j) (fd _ _ _) hs).mono (by simp;omega) H9)
     · by_cases hz:op false (w.getD i 0) (w.getD j 0)∈S1
       · by_cases h3:w.getD i 0=w.getD j 0
         · have h6:(S1:Set ℕ)⊆S:=λ x hx=>(hS1 hx).elim (λ e=>by subst e;rw[h3,v9];exact rd j) id
           exact A3 (hl1.sol.mono le_rfl h6)
         · refine A4 ⟨t,ht,insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op false (w.getD i 0) (w.getD j 0)))),?_,Live.bi h3 (fd _ _ _) (by rwa[C4 hz])⟩;intro x hx;simp at hx;rcases hx with rfl|rfl|⟨h1,h2⟩;exact rd i;exact rd j;exact(hS1 h1).resolve_left h2
       · exact A3 (hl1.sol.mono le_rfl (λ x hx=>(hS1 hx).resolve_left (λ e=>hz (e ▸ hx))))
  · have h7:2≤ (n.filter (λ g=>g4 g.op)).length:=by simpa[g4] using h2
    have z:1≤ n.length:=by have:=List.length_filter_le (λ g:Gate=>g4 g.op) n;omega
    match l with
    | []=>exact A3 (ex_sol m n (w++[gv m w ⟨.or,[]⟩]) S (k h0) h0 hm v hT)
    | [i]=>exact A3 (ex_sol m n (w++[gv m w ⟨.or,[i]⟩]) S (k (rd i)) h0 hm v hT)
    | i :: j :: _ =>
     rcases ih (w++[gv m w ⟨.or,i :: j :: _⟩]) (insert (op true (w.getD i 0) (w.getD j 0)) S) u (A4 h0) (A4 hm) v h7 hT with hs|⟨t,ht,S1,hS1,hl1⟩
     · exact A3 ((Sol.bi (d:=true) (rd i) (rd j) (fd _ _ _) hs).mono (by simp;omega) H9)
     · by_cases hz:op true (w.getD i 0) (w.getD j 0)∈S1
       · by_cases h3:w.getD i 0=w.getD j 0
         · have h6:(S1:Set ℕ)⊆S:=λ x hx=>(hS1 hx).elim (λ e=>by subst e;rw[h3,v9];exact rd j) id
           exact A3 (hl1.sol.mono le_rfl h6)
         · refine A4 ⟨t,ht,insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op true (w.getD i 0) (w.getD j 0)))),?_,Live.bi h3 (fd _ _ _) (by rwa[C4 hz])⟩;intro x hx;simp at hx;rcases hx with rfl|rfl|⟨h1,h2⟩;exact rd i;exact rd j;exact(hS1 h1).resolve_left h2
       · exact A3 (hl1.sol.mono le_rfl (λ x hx=>(hS1 hx).resolve_left (λ e=>hz (e ▸ hx))))
  · have h5:∃ g'∈n,g'.op=GateOp.not:=by
     have h4:1≤ (n.filter (λ g=>g4 g.op)).length:=by simpa[g4] using h2
     have h9:n.filter (λ g=>g4 g.op)≠[]:=by intro he;rw[he] at h4;simp at h4
     obtain⟨g',hg'⟩:=List.exists_mem_of_ne_nil _ h9;rw[D6] at hg';exact⟨g',hg'.1,(ak g'.op).1 hg'.2⟩
    have z:1≤ n.length:=by obtain⟨g',hg',_⟩:=h5;exact List.length_pos_of_mem hg'
    match l with
    | []=>exact A3 (ex_sol m n (w++[gv m w ⟨.not,[]⟩]) S (k hm) h0 hm v hT)
    | i :: _ =>
     rcases su m n (w++[gv m w ⟨.not,i :: _⟩]) (insert (w.getD i 0^^^m) S) u (A4 h0) (A4 hm) v h5 hT with hs|⟨t,ht,S1,hS1,hl1⟩
     · exact A3 ((Sol.un (rd i) hs).mono (by simp;omega) H9)
     · by_cases hz:w.getD i 0^^^m∈S1
       · refine A4 ⟨t+1,by omega,insert (w.getD i 0) (S1.erase (w.getD i 0^^^m)),?_,Live.un (by rwa[C4 hz])⟩;intro x hx;simp at hx;rcases hx with rfl|⟨h1,h2⟩;exact rd i;exact(hS1 h1).resolve_left h2
       · exact A3 (hl1.sol.mono le_rfl (λ x hx=>(hS1 hx).resolve_left (λ e=>hz (e ▸ hx))))
lemma fk (e:Y Gate) : dd e ∨ (∃ pre l post,e=pre++⟨.not,l⟩ :: post∧dd pre∧dd post) ∨ 2≤ (e.filter (λ g=>g4 g.op)).length:=by
 induction e with
 | nil=>exact A3 (λ_ h=>nomatch h)
 | cons g e ih =>
  by_cases d:g.op=.not
  · rcases g with ⟨o,l⟩;simp only at d;subst d
    rcases ih with h0|⟨pre,l2,post,rfl,_,_⟩|h2
    · exact A4 (A3 ⟨[],l,e,rfl,(λ_ h=>nomatch h),h0⟩)
    · right;right;have h1:g4 (Gate.mk .not l).op=true:=rfl;have j:g4 (Gate.mk .not l2).op=true:=rfl;rw[D0,h1,List.filter_append,D0,j];simp only[ite_true,G5,H2];omega
    · right;right;have h1:g4 (Gate.mk .not l).op=true:=rfl;rw[D0,h1];simp only[ite_true,G5];omega
  · have k:g4 g.op=false:=by cases h:g4 g.op;rfl;exact absurd ((ak _).1 h) d
    rcases ih with h0|⟨pre,l,post,rfl,hpre,hpost⟩|h2
    · left;intro x hx;rcases A8.1 hx with rfl|hx;exact d;exact h0 x hx
    · right;left;refine⟨g :: pre,l,post,rfl,?_,hpost⟩;intro x hx;rcases A8.1 hx with rfl|hx;exact d;exact hpre x hx
    · right;right;simp only[D0,k];exact h2
lemma di {f:(Fin 7->J)->J}{d j:Y Gate}{l:Y ℕ}{o:ℕ}(q2:FanInTwo ⟨d++⟨.not,l⟩ :: j,o⟩)(h2:dd d)(t:dd j)(hf:∀ x:Fin 7->J,Circuit.eval ⟨d++⟨.not,l⟩ :: j,o⟩ (C6 x)=f x)(h8:f (λ_=>false)=true)(h9:f (λ_=>true)=false) : ∃ src:ℕ,∀ x:Fin 7->J,(b4 d (C6 x)).getD src false=!(f x):=by
 have q0:∀ g∈d,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) :=λ g hg=>(q2 g (F7 _ hg)).1
 have h5:∀ g∈j,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) :=λ g hg=>(q2 g (H4 _ (C5 _ hg))).1
 have q6:∀ x:Fin 7->J,(b4 (d++⟨.not,l⟩ :: j) (C6 x)).getD o false=f x:=hf
 have n:∀ (x y:Fin 7->J),(∀ i,x i≤ y i) ->
   (C6 x).length=(C6 y).length∧∀ i,(C6 x).getD i false≤ (C6 y).getD i false:=by
  intro x y hxy;refine⟨by simp,λ i=>?_⟩
  by_cases hi:i< 7
  · simp only[List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi,↓reduceDIte,L3];exact hxy ⟨i,hi⟩
  · simp[List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi]
 match l with
 | [] =>
  exfalso;have h4:=n (λ_=>false) (λ_=>true) (λ_=>by decide)
  obtain⟨a1,h7⟩:=d7 d q0 h2 _ _ h4.1 h4.2
  have h3:∀ i,(b4 d (C6 (λ_:Fin 7=>false))++[true]).getD i false ≤
    (b4 d (C6 (λ_:Fin 7=>true))++[true]).getD i false:=by
   intro i;rw[b9,b9,a1]
   split_ifs
   · exact h7 i
   · exact le_refl _
  have v:=(d7 j h5 t _ _ (by simp only[H2,a1]) h3).2 o
  have e0:(b4 j (b4 d (C6 (λ_:Fin 7=>false))++[true])).getD o false=true:=by have:=q6 (λ_=>false);rw[r9] at this;simpa[b4,GateOp.eval,h8] using this
  have e1:(b4 j (b4 d (C6 (λ_:Fin 7=>true))++[true])).getD o false=false:=by have:=q6 (λ_=>true);rw[r9] at this;simpa[b4,GateOp.eval,h9] using this
  rw[e0,e1] at v;exact absurd v (by decide)
 | src :: lrest =>
  refine⟨src,λ x=>?_⟩;let u:(Fin 7->J)->J:=λ y=>(b4 d (C6 y)).getD src false
  have e:∀ y:Fin 7->J,(b4 j (b4 d (C6 y)++[!(u y)])).getD o false=f y:=by intro y;have:=q6 y;rw[r9] at this;simpa[b4,GateOp.eval,u] using this
  have q7:=n (λ_=>false) x (λ_=>by cases x _<;>decide)
  have b1:=n x (λ_=>true) (λ_=>by cases x _<;>decide)
  have h4:=n (λ_=>false) (λ_=>true) (λ_=>by decide)
  obtain⟨q3,a2⟩:=d7 d q0 h2 _ _ q7.1 q7.2;obtain⟨q4,a3⟩:=d7 d q0 h2 _ _ b1.1 b1.2;obtain⟨h0,h6⟩:=d7 d q0 h2 _ _ h4.1 h4.2
  have b0:u (λ_=>false)=false:=by
   by_contra h;have a4:u (λ_=>false)=true:=by cases hu:u (λ_=>false);exact absurd hu h;rfl
   have b2:u (λ_=>true)=true:=by
    have h1:=h6 src;change u (λ_=>false)≤ u (λ_=>true) at h1;rw[a4] at h1
    cases hu:u (λ_=>true);rw[hu] at h1;exact absurd h1 (by decide);rfl
   have z:∀ i,(b4 d (C6 (λ_:Fin 7=>false))++[!(u (λ_=>false))]).getD i false ≤
     (b4 d (C6 (λ_:Fin 7=>true))++[!(u (λ_=>true))]).getD i false:=by
    intro i;rw[b9,b9,h0,a4,b2]
    split_ifs
    · exact h6 i
    · exact le_refl _
   have k:=(d7 j h5 t _ _ (by simp only[H2,J9,h0]) z).2 o;rw[e,e,h8,h9] at k;exact absurd k (by decide)
  have b3:u (λ_=>true)=true:=by
   by_contra h;have q8:u (λ_=>true)=false:=by cases hu:u (λ_=>true);rfl;exact absurd hu h
   have z:∀ i,(b4 d (C6 (λ_:Fin 7=>false))++[!(u (λ_=>false))]).getD i false ≤
     (b4 d (C6 (λ_:Fin 7=>true))++[!(u (λ_=>true))]).getD i false:=by
    intro i;rw[b9,b9,h0,b0,q8]
    split_ifs
    · exact h6 i
    · exact le_refl _
   have k:=(d7 j h5 t _ _ (by simp only[H2,J9,h0]) z).2 o;rw[e,e,h8,h9] at k;exact absurd k (by decide)
  cases q1:u x with
  | false =>
   have z:∀ i,(b4 d (C6 (λ_:Fin 7=>false))++[!(u (λ_=>false))]).getD i false ≤
     (b4 d (C6 x)++[!(u x)]).getD i false:=by
    intro i;rw[b9,b9,q3,b0,q1]
    split_ifs
    · exact a2 i
    · exact le_refl _
   have k:=(d7 j h5 t _ _ (by simp only[H2,J9,q3]) z).2 o;rw[e,e,h8] at k
   cases q5:f x
   · rw[q5] at k;exact absurd k (by decide)
   · exact q1
  | true =>
   have z:∀ i,(b4 d (C6 x)++[!(u x)]).getD i false ≤
     (b4 d (C6 (λ_:Fin 7=>true))++[!(u (λ_=>true))]).getD i false:=by
    intro i;rw[b9,b9,q4,q1,b3]
    split_ifs
    · exact a3 i
    · exact le_refl _
   have k:=(d7 j h5 t _ _ (by simp only[H2,J9,q4]) z).2 o;rw[e,e,h9] at k
   cases q5:f x
   · exact q1
   · rw[q5] at k;exact absurd k (by decide)
end dual7
section sevenin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def np : (Fin 7->Bool)->Bool:=λ x=>(4439482188985402191955306418051446655:ℕ).testBit (tableIndex x)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem yx : ∀ x:Fin 7->Bool,f x=np x:=by decide +kernel
theorem yy : f (λ_=>false)=true:=by decide
theorem af2 : f (λ_=>true)=false:=by decide
def witness : Circuit := ⟨[⟨.or,[4,3]⟩,⟨.or,[2,5]⟩,⟨.or,[6,3]⟩,⟨.and,[8,4]⟩,⟨.or,[10,6]⟩,⟨.and,[1,7]⟩,⟨.and,[4,9]⟩,⟨.or,[1,5]⟩,⟨.and,[11,3]⟩,⟨.or,[2,12]⟩,⟨.or,[0,15]⟩,⟨.or,[14,13]⟩,⟨.and,[17,16]⟩,⟨.and,[19,18]⟩,⟨.not,[20]⟩],21⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem ps : ∀ x:Fin 7->Bool,witness.eval (C6 x)=np x:=by decide +kernel
theorem upper : HasCircuitSize 7 np 15 :=
 ⟨witness,by simp[FanInTwo,witness],by decide,ps⟩
lemma px (e:Y Gate)(u:ℕ)(h0:∀ g∈e,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2)(h3:dd e)(hf:∀ y:Fin 7->J,(b4 e (C6 y)).getD u false=!(f y)) : ∃ q≤ e.length,Steps (mz 0) (tz 0^^^mz 0) q 0 (C (mz 0) (WZ [] 0)):=by
 let z:ℕ->Fin 7->J:=λ k v=>(rawP.getD v.val 0).testBit k;let d:Y ℕ:=rawP.map (·&&&mz 0)
 have t:∀ x∈d,x&&&mz 0=x:=by intro x hx;simp only[d,B1] at hx;obtain⟨w,_,rfl⟩:=hx;rw[C0,C2]
 have n:∀ x∈d,x∈C (mz 0) (WZ [] 0):=by intro x hx;simp only[d,B1] at hx;obtain⟨w,hw,rfl⟩:=hx;exact A3 ⟨w,by simp[u5,hw],rfl⟩
 have j:∀ k,(mz 0).testBit k=true->d.map (λ x=>x.testBit k)=C6 (z k):=by intro k hk;simp only[d,J1,Function.comp_def,A2,hk,E6];rw[jt]
 have h2:(ex (mz 0) e d).getD u 0=tz 0^^^mz 0:=by
  rw[<-yd];have h4:∀ x∈ex (mz 0) e d,x&&&mz 0=x:=sv (mz 0) t;have h1:=l9 (S:={x|x&&&mz 0=x}) h4 (by simp) u;apply A7;intro k;have e1:=congrArg (λ x=>x.testBit k) h1;simp only[A2] at e1;rw[<-e1,B6,A2]
  cases hk:(mz 0).testBit k with
  | false=>simp
  | true =>simp only[E6,Bool.xor_true];rw[<-cx,sq (mz 0) hk e d h0,j k hk];have h:=hf (z k);change(e.foldl (λ w g=>w++[g.op.eval (g.inputs.map λ i=>w.getD i false)]) (C6 (z k))).getD u false=!(f (z k)) at h;rw[h,yw k hk]
 exact kf (mz 0) e d (C (mz 0) (WZ [] 0)) n (A4 (Set.mem_insert _ _)) (A4 (L5 _ rfl)) h0 h3 ⟨u,h2⟩
lemma sh (d:Y Gate)(o:ℕ)(hD:FanInTwo ⟨d,o⟩)(h2:2≤ (d.filter (λ g=>g4 g.op)).length)(hf:∀ y:Fin 7->J,Circuit.eval ⟨d,o⟩ (C6 y)=f y) : Sol Z0 (mz 0) (tz 0) (d.length - 1) (C (mz 0) (WZ [] 0)) ∨ ∃ t,2≤ t∧∃ S0:I ℕ,(S0:Set ℕ)⊆C (mz 0) (WZ [] 0)∧Live Z0 (mz 0) (tz 0) d.length t S0:=by
 let z:ℕ->Fin 7->J:=λ k v=>(rawP.getD v.val 0).testBit k;let e:Y ℕ:=rawP.map (·&&&mz 0)
 have u:∀ x∈e,x&&&mz 0=x:=by intro x hx;simp only[e,B1] at hx;obtain⟨w,_,rfl⟩:=hx;rw[C0,C2]
 have n:∀ x∈e,x∈C (mz 0) (WZ [] 0):=by intro x hx;simp only[e,B1] at hx;obtain⟨w,hw,rfl⟩:=hx;exact A3 ⟨w,by simp[u5,hw],rfl⟩
 have j:∀ k,(mz 0).testBit k=true->e.map (λ x=>x.testBit k)=C6 (z k):=by intro k hk;simp only[e,J1,Function.comp_def,A2,hk,E6];rw[jt]
 have h1:(ex (mz 0) d e).getD o 0=tz 0:=by
  rw[<-yd];have h3:∀ x∈ex (mz 0) d e,x&&&mz 0=x:=sv (mz 0) u;have h0:=l9 (S:={x|x&&&mz 0=x}) h3 (by simp) o;apply A7;intro k;have e1:=congrArg (λ x=>x.testBit k) h0;simp only[A2] at e1;rw[<-e1,A2]
  cases hk:(mz 0).testBit k with
  | false=>simp
  | true =>simp only[E6];rw[<-cx,sq (mz 0) hk d e hD,j k hk];have h:=hf (z k);change(d.foldl (λ w g=>w++[g.op.eval (g.inputs.map λ i=>w.getD i false)]) (C6 (z k))).getD o false=f (z k) at h;rw[h];exact(yw k hk).symm
 exact ss (mz 0) d e (C (mz 0) (WZ [] 0)) n (A4 (Set.mem_insert _ _)) (A4 (L5 _ rfl)) hD h2 ⟨o,h1⟩
lemma nf {m T k t:ℕ}{W:Set ℕ}{S:I ℕ}(hW:∀ x∈W,x&&&m=x)(z:T&&&m=T)(h1:T≠0)(h2:T≠m)(v:(S:Set ℕ)⊆C m W)(hl:Live Z0 m T k t S)(d:∀ j< k,¬ Sol Z0 m T j (C m W)):(S:Set ℕ)⊆W:=by
 have h0:∀ x∈S,x&&&m=x:=by
  intro x hx;rcases v hx with hxW|h
  · exact hW x hxW
  · simp only[B8,D3] at h;rcases h with rfl|rfl;exact Nat.zero_and _;exact C2 _
 have u:C m (S:Set ℕ)⊆C m W:=by rintro x (hx|hx);exact v hx;exact A4 hx
 have hm:Min Z0 m T k t S:=⟨hl,(a0.of_sol d).mono u⟩;obtain⟨e,n⟩:=hm.proper z h1 h2 h0;intro x hx;rcases v hx with h|h
 · exact h
 · simp only[B8,D3] at h;rcases h with rfl|rfl;exact absurd hx e;exact absurd hx n
lemma nd {m T q:ℕ}{W0 W1:Set ℕ}(u:∀ x∈W0,x&&&m=x)(t:T&&&m=T)(n:∀ x∈W0,x^^^m∈W1)(v:Steps m (T^^^m) q 0 (C m W0)):Steps m T q 0 (C m W1):=by
 have h:∀ x∈C m W0,x&&&m=x:=by rintro x (hx|hx);exact u x hx;simp only[B8,D3] at hx;rcases hx with rfl|rfl;exact Nat.zero_and _;exact C2 _
 have j:(T^^^m)&&&m=T^^^m:=by
  apply A7;intro k;have e:=congrArg (λ x=>x.testBit k) t;simp only[A2] at e
  cases hm:m.testBit k
  · rw[hm,H1] at e;simp[A2,B6,hm,<-e]
  · simp[A2,B6,hm]
 have hd:=v.dual h j;have d:(T^^^m)^^^m=T:=by simp[Nat.xor_assoc,K4]
 rw[d] at hd;refine hd.widen ?_;rintro _ ⟨x,hx,rfl⟩
 rcases hx with hx|hx
 · exact A3 (n x hx)
 · simp only[B8,D3] at hx;rcases hx with rfl|rfl
   · exact A4 (A4 (by simp[Nat.zero_xor]))
   · exact A4 (A3 (by simp[K4]))
theorem lower (s:ℕ)(h:HasCircuitSize 7 np s):15≤ s:=by
 by_contra hlt;obtain⟨⟨d,o⟩,fits,size,computes⟩:=h;have h9:Circuit.size ⟨d,o⟩=d.length:=rfl;have hf:∀ y:Fin 7->Bool,Circuit.eval ⟨d,o⟩ (C6 y)=f y:=λ y=>(computes y).trans (yx y).symm
 by_cases z:d.length< 14
 · exact k9 d.length z (ag2 ⟨d,o⟩ fits hf)
 · have j:d.length=14:=by omega
   rcases fk d with h0|⟨pre,l,post,hEq,hpre,hpost⟩|h2
   · have e:(C6 (λ_:Fin 7=>false)).length=(C6 (λ_:Fin 7=>true)).length ∧
        ∀ i,(C6 (λ_:Fin 7=>false)).getD i false≤ (C6 (λ_:Fin 7=>true)).getD i false:=by
      refine⟨by simp,λ i=>?_⟩
      by_cases hi:i< 7
      · simp only[List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi,↓reduceDIte,L3];exact Bool.false_le _
      · simp only[List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi,↓reduceDIte,Option.getD_none,le_refl]
     have hm:=(d7 d (λ g hg=>(fits g hg).1) h0 _ _ e.1 e.2).2 o;have e0:(b4 d (C6 (λ_:Fin 7=>false))).getD o false=true:=(hf _).trans yy;have e1:(b4 d (C6 (λ_:Fin 7=>true))).getD o false=false:=(hf _).trans af2;rw[e0,e1] at hm;exact absurd hm (by decide)
   · subst hEq;obtain⟨h8,h4⟩:=di fits hpre hpost hf yy af2;obtain⟨q,h6,h5⟩:=px pre h8 (λ g hg=>fits g (F7 _ hg)) hpre h4;have u:∀ x∈WZ [] 0,x&&&mz 0=x:=by rintro x ⟨w,_,rfl⟩;rw[C0,C2]
     have n:tz 0&&&mz 0=tz 0:=by simp only[tz,nl,C0,C2]
     have h1:∀ x∈WZ [] 0,x^^^mz 0∈{x|∃ w∈a8,x=w&&&mz 0}:=by rintro x ⟨w,hw,rfl⟩;simp only[u5,List.map_nil,List.append_nil] at hw;refine⟨(w&&&mz 0)^^^mz 0,B1.2 ⟨w,hw,rfl⟩,?_⟩;apply A7;intro k;cases hm:(mz 0).testBit k<;>simp[A2,B6,hm]
     have v:=nd u n h1 h5;have h3:q≤ 13:=by simp only[H2,G5] at j;omega
     exact cj q h3 v
   · rcases sh d o fits h2 hf with hsol|⟨t,ht2,S0,hS0,hl0⟩
     · exact k9 (d.length - 1) (by omega) hsol
     · rw[j] at hl0;have h7:t< 15:=by have:=hl0.steps.signCount;omega
       have u:∀ x∈WZ [] 0,x&&&mz 0=x:=by rintro x ⟨w,_,rfl⟩;rw[C0,C2]
       have n:tz 0&&&mz 0=tz 0:=by simp only[tz,nl,C0,C2]
       have sw:=nf u n (by decide +kernel) (by decide +kernel) hS0 hl0 k9;exact ww t ht2 h7 sw hl0
end sevenin
end PEqualNP.Outside.V_meta_97174__k15
theorem PEqualNP.Outside.V_meta_97174__k15 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439482188985402191955306418051446655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 15 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439482188985402191955306418051446655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 15 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_97174__k15.upper, PEqualNP.Outside.V_meta_97174__k15.lower⟩
