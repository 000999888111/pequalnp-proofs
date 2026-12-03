import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_97320__k15
abbrev I:=Finset
abbrev J:=Bool
abbrev Y:=List
abbrev A1:=@Finset.card_insert_of_notMem
abbrev A2:=@Nat.testBit_and
abbrev A3:=@Nat.eq_of_beq_eq_true
abbrev A4:=@Or.inl
abbrev A5:=@Or.inr
abbrev A6:=@Finset.mem_insert
abbrev A7:=@Nat.eq_of_testBit_eq
abbrev A8:=@List.mem_cons
abbrev A9:=@List.mem_of_mem_filter
abbrev B1:=@Bool.and_eq_true
abbrev B2:=@List.mem_map
abbrev B3:=@Bool.cond_false
abbrev B4:=@Bool.cond_true
abbrev B5:=@Finset.insert_eq_of_mem
abbrev B6:=@Nat.testBit_xor
abbrev B7:=@Set.mem_insert_iff
abbrev B8:=@Nat.ble_eq_true_of_le
abbrev B9:=@List.mem_singleton
abbrev C0:=@Nat.and_assoc
abbrev C1:=@List.mem_map_of_mem
abbrev C2:=@Nat.and_self
abbrev C3:=@List.mem_append
abbrev C4:=@Finset.insert_erase
abbrev C5:=@List.mem_cons_of_mem
abbrev C6:=@Nat.testBit_or
abbrev C7:=@List.ofFn
abbrev C8:=@List.all_eq_true
abbrev C9:=@Finset.card_insert_le
abbrev D0:=@List.map_cons
abbrev D1:=@List.filter_cons
abbrev D2:=@Finset.filter_insert
abbrev D3:=@Ne.symm
abbrev D4:=@Set.mem_singleton_iff
abbrev D5:=@List.pairwise_cons
abbrev D6:=@List.mem_filter
abbrev D7:=@Nat.testBit_shiftRight
abbrev D8:=@List.flatMap_cons
abbrev D9:=@List.nodup_cons
abbrev E0:=@Nat.beq_refl
abbrev E1:=@List.not_mem_nil
abbrev E2:=@Bool.eq_false_iff
abbrev E3:=@Set.subset_union_right
abbrev E4:=@Finset.insert_comm
abbrev E5:=@Finset.image_insert
abbrev E6:=@Bool.and_true
abbrev E7:=@Finset.coe_insert
abbrev E8:=@Bool.not_eq_true'
abbrev E9:=@ite_eq_left
abbrev F1:=@Nat.exists_testBit_of_ne_zero
abbrev F2:=@List.mem_cons_self
abbrev F3:=@or_false
abbrev F4:=@Finset.mem_coe
abbrev F5:=@List.filter_sublist
abbrev F6:=@List.pairwise_map
abbrev F7:=@List.mem_append_left
abbrev F8:=@Bool.or_eq_true
abbrev F9:=@List.any_eq_true
abbrev G0:=@false_or
abbrev G1:=@List.mem_toFinset
abbrev G2:=@Bool.not_eq_false
abbrev G3:=@Nat.le_of_ble_eq_true
abbrev G4:=@Nat.and_comm
abbrev G5:=@List.length_map
abbrev G6:=@List.length_cons
abbrev G7:=@Finset.mem_erase
abbrev G8:=@ite_eq_right
abbrev G9:=@decide_eq_true_eq
abbrev H0:=@Bool.and_false
abbrev H1:=@not_false_eq_true
abbrev H2:=@List.length_append
abbrev H3:=@Bool.false_eq_true
abbrev H4:=@Nat.testBit_shiftLeft
abbrev H5:=@List.mem_append_right
abbrev H6:=@Bool.true_and
abbrev H7:=@Bool.not_true
abbrev H8:=@Finset.card_le_card
abbrev H9:=@Nat.testBit_lt_two_pow
abbrev J0:=@ite_true
abbrev J1:=@Nat.testBit_two_pow_mul_add
abbrev J2:=@Finset.filter_subset_filter
abbrev J3:=@subset_rfl
abbrev J4:=@Finset.subset_insert
abbrev J5:=@ite_false
abbrev J6:=@List.map_map
abbrev J7:=@Set.insert_subset_insert
abbrev J8:=@Finset.mem_insert_of_mem
abbrev J9:=@Nat.beq_eq
abbrev K0:=@Finset.ext
abbrev K1:=@Nat.testBit_mod_two_pow
abbrev K3:=@List.mem_range
abbrev K4:=@List.append_assoc
abbrev K5:=@List.length_singleton
abbrev K6:=@Nat.zero_testBit
abbrev K7:=@Nat.find_min'
abbrev K8:=@List.map_append
abbrev K9:=@Nat.xor_self
abbrev L0:=@Bool.not_false
abbrev L1:=@Nat.eq_zero_or_pos
abbrev L2:=@List.ne_nil_of_mem
abbrev L3:=@Set.subset_insert
abbrev L4:=@List.nodup_append
abbrev L5:=@Nat.find_spec
abbrev L6:=@Bool.false_or
abbrev L7:=@Set.union_subset
abbrev L8:=@Option.getD_some
abbrev L9:=@Nat.testBit_div_two_pow
abbrev M0:=@Set.mem_insert_of_mem
abbrev M1:=@Nat.pow_le_pow_right
abbrev M2:=@List.perm_iff_count
variable {R:ℕ->ℕ}
def op (d:Bool)(a b:ℕ):ℕ:=bif d then a|||b else a&&&b
lemma f8 (d:J)(a b:ℕ):op d a b=op d b a:=by cases d<;>simp[op,G4,Nat.or_comm]
lemma c6 (d:J)(a b i:ℕ):(op d a b).testBit i = bif d then a.testBit i||b.testBit i else a.testBit i&&b.testBit i:=by cases d<;>simp[op]
lemma x5 (d:J)(a:ℕ):op d a a=a:=by cases d<;>simp[op]
def Al (R:ℕ->ℕ)(d:Bool)(a b:ℕ):Prop:=(R a&&&R b)≤ (bif d then 1 else 0)
lemma Al.symm {d:J}{a b:ℕ}(h:Al R d a b):Al R d b a:=by unfold Al at *;rwa[G4]
def Z0 : ℕ->ℕ:=λ_=>0
lemma fw (d:J)(a b:ℕ):Al Z0 d a b:=by simp[Al,Z0]
inductive Sol (R:ℕ->ℕ) (m T:ℕ):ℕ->Set ℕ->Prop
 | done {q:ℕ} {S:Set ℕ}:T∈S->Sol R m T q S
 | un {q:ℕ} {S:Set ℕ} {a:ℕ}:a∈S->Sol R m T q (insert (a^^^m) S)->Sol R m T (q+1) S
 | bi {q:ℕ} {S:Set ℕ} {d:Bool} {a b:ℕ}:a∈S->b∈S->Al R d a b ->
   Sol R m T q (insert (op d a b) S)->Sol R m T (q+1) S
lemma Sol.mono {m T q:ℕ}{S:Set ℕ}(h:Sol R m T q S) : ∀ {q':ℕ} {S':Set ℕ},q≤ q'->S⊆S'->Sol R m T q' S':=by
 induction h with
 | done h=>intro q' S' _ hs;exact .done (hs h)
 | un h _ ih =>intro q' S' hq hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .un (hs h) (ih (by omega) (J7 hs))
 | bi h1 h2 ha _ ih =>intro q' S' hq hs;obtain⟨r,rfl⟩:∃ r,q'=r+1:=⟨q' - 1,by omega⟩;exact .bi (hs h1) (hs h2) ha (ih (by omega) (J7 hs))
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
 | un ha _ ih=>intro _ hs;exact .un (hs ha) (ih (J7 hs))
 | bi ha hb _ ih=>intro _ hs;exact .bi (hs ha) (hs hb) (ih (J7 hs))
lemma Steps.sol {m T q u S}(h:Steps m T q u S):Sol Z0 m T q S:=by
 induction h with
 | done h=>exact .done h
 | un ha _ ih=>exact .un ha ih
 | bi ha hb _ ih=>exact .bi ha hb (fw _ _ _) ih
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
 | @bi k t d a b U _ _ _ ih =>refine .bi (d:=d) (a:=a) (b:=b) (by simp) (by simp) (fw _ _ _) (ih.mono le_rfl ?_);intro x hx;simp at hx⊢;grind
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
    · subst j;rw[x5] at hs;exact⟨k,by omega,t,S1,λ x hx=>(hs hx).elim (λ e=>e ▸ ha) id,hl⟩
    refine⟨k+1,by omega,t,insert a (insert b (S1.erase (op d a b))),?_,.bi j hal (by rwa[C4 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    · exact ha
    · exact hb
    · exact(hs h1).resolve_left h2
  · exact⟨k,by omega,t,S1,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
def C (m:ℕ)(S:Set ℕ):Set ℕ:=S∪{0,m}
lemma g8 {m:ℕ}{S S':Set ℕ}(h:S⊆S'):C m S⊆C m S':=Set.union_subset_union_left _ h
lemma b7 (m:ℕ)(S:Set ℕ):S⊆C m S:=Set.subset_union_left
def Un (m a:ℕ)(S S':Finset ℕ):Prop:=∃ U,S=insert a U∧S'=insert (a^^^m) U
def Bi (R:ℕ->ℕ)(d:Bool)(a b:ℕ)(S S':Finset ℕ):Prop := a≠b∧∃ U,S=insert a (insert b U)∧S'=insert (op d a b) U∧Al R d a b
lemma Un.live {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S') : Live R m T (k+1) (t+1) S:=by obtain⟨U,rfl,rfl⟩:=h;exact .un d
lemma Bi.live {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(n:Live R m T k t S') : Live R m T (k+1) t S:=by obtain⟨e,U,rfl,rfl,j⟩:=h;exact .bi e j n
lemma Bi.symm {a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S'):Bi R d b a S S':=by obtain⟨e,U,rfl,rfl,j⟩:=h;exact⟨e.symm,U,E4 _ _ _,by rw[f8],j.symm⟩
lemma Un.sub {m a:ℕ}{S S':I ℕ}(h:Un m a S S'):a∈S∧S'⊆insert (a^^^m) S:=by obtain⟨U,rfl,rfl⟩:=h;exact⟨by simp,Finset.insert_subset_insert _ (J4 _ _)⟩
lemma Bi.sub {a b:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S') : a∈S∧b∈S∧S'⊆insert (op d a b) S:=by obtain⟨_,U,rfl,rfl,_⟩:=h;refine⟨by simp,by simp,Finset.insert_subset_insert _ ?_⟩;intro x hx;simp[hx]
def Min (R:ℕ->ℕ)(m T k t:ℕ)(S:Finset ℕ):Prop:=Live R m T k t S∧a0 m T k t (C m S)
lemma Un.steps {m T a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:Steps m T q u (C m S')) : Steps m T (q+1) (u+1) (C m S):=by
 obtain⟨ha,d⟩:=h.sub;refine .un (a:=a) (b7 _ _ (by simpa using ha)) (e.widen ?_);intro x hx
 rcases hx with hx|hx
 · have:=d hx;simp at this
   rcases this with rfl|h'
   · exact A4 rfl
   · exact A5 (A4 h')
 · exact A5 (A5 hx)
lemma Bi.steps {m T a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(j:Steps m T q u (C m S')) : Steps m T (q+1) u (C m S):=by
 obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (a:=a) (b:=b) (b7 _ _ (by simpa using ha)) (b7 _ _ (by simpa using hb)) (j.widen ?_);intro x hx
 rcases hx with hx|hx
 · have:=e hx;simp at this
   rcases this with rfl|h'
   · exact A4 rfl
   · exact A5 (A4 h')
 · exact A5 (A5 hx)
lemma Un.min {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S')(e:a0 m T (k+1) (t+1) (C m S)):Min R m T k t S' :=
 ⟨d,λ q u hu hq hqt hs=>e (q+1) (u+1) (by omega) (by omega) (by omega) (h.steps hs)⟩
lemma Bi.min {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:Live R m T k t S')(j:a0 m T (k+1) t (C m S)):Min R m T k t S' :=
 ⟨e,λ q u hu hq hqt hs=>j (q+1) u hu (by omega) (by omega) (h.steps hs)⟩
lemma Un.fresh {m T a k t:ℕ}{S S':I ℕ}(h:Un m a S S')(d:Live R m T k t S')(e:a0 m T (k+1) (t+1) (C m S)):a^^^m∉C m S:=by
 intro hg;apply e k t (by omega) (by omega) (by omega);refine d.steps.widen λ x hx=>?_;have:=h.sub.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact A4 h'
lemma Bi.fresh {m T a b k t:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:Live R m T k t S')(j:a0 m T (k+1) t (C m S)):op d a b∉C m S:=by
 intro hg;apply j k t le_rfl (by omega) (by omega);refine e.steps.widen λ x hx=>?_;have:=h.sub.2.2 hx;simp at this
 rcases this with rfl|h'
 · exact hg
 · exact A4 h'
lemma Min.size {m T:ℕ}:∀ {k t:ℕ} {S:I ℕ},Min R m T k t S->S.card+t≤ k+1∧t≤ k:=by
 intro k t S ⟨hl,hm⟩
 induction hl with
 | stop=>simp
 | @un k t a U hl ih =>have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have ih:=ih (hu.min hl hm).2;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (b7 _ _ (by simp[h]));have h1:=C9 a U;rw[A1 hf] at ih;omega
 | @bi k t d a b U hab hal hl ih =>have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have ih:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (b7 _ _ (by simp[h]));have h1:=C9 a (insert b U);have h2:=C9 b U;rw[A1 hf] at ih;omega
def uh (a n:ℕ)(X:Finset ℕ):Finset ℕ:=insert a (X.erase n)
lemma ul {m a n c:ℕ}{X X':I ℕ}(h:Un m c X X')(d:c≠n)(e:c^^^m≠n) : Un m c (uh a n X) (uh a n X'):=by obtain⟨U,rfl,rfl⟩:=h;refine⟨insert a (U.erase n),?_,?_⟩<;>ext x<;>simp[uh]<;>grind
lemma uk {a n b c:ℕ}{d:J}{X X':I ℕ}(h:Bi R d b c X X')(k:b≠n)(t:c≠n)(u:op d b c≠n):Bi R d b c (uh a n X) (uh a n X'):=by obtain⟨e,U,rfl,rfl,j⟩:=h;refine⟨e,insert a (U.erase n),?_,?_,j⟩<;>ext x<;>simp[uh]<;>grind
lemma jy {m a:ℕ}{X:I ℕ}(h:a^^^m∈X):Un m a (uh a (a^^^m) X) X :=
 ⟨X.erase (a^^^m),rfl,by rw[C4 h]⟩
lemma xv {m a:ℕ}{S S':I ℕ}(h:Un m a S S')(hn:a^^^m∉S):uh a (a^^^m) S'=S:=by obtain⟨U,rfl,rfl⟩:=h;simp at hn;simp[uh,hn.2]
lemma pg {m c n:ℕ}{X X':I ℕ}(h:Un m c X X')(hn:n∈X)(d:c≠n):n∈X':=by obtain⟨U,rfl,rfl⟩:=h;simp at hn⊢;exact A5 (hn.resolve_left (D3 d))
lemma mc {b c n:ℕ}{d:J}{X X':I ℕ}(h:Bi R d b c X X')(hn:n∈X)(e:b≠n)(j:c≠n):n∈X':=by
 obtain⟨_,U,rfl,rfl,_⟩:=h;simp at hn⊢;rcases hn with h|h|h
 · exact absurd h.symm e
 · exact absurd h.symm j
 · exact A5 h
lemma tk {m T:ℕ}:∀ (k t:ℕ) (S:I ℕ),Min R m T k t S->2≤ S.card -> (∃ k0 d a b S1,k=k0+1∧Bi R d a b S S1∧Live R m T k0 t S1) ∨ (∃ k0 t0 a d c S1 S2,k=k0+2∧t=t0+1∧Un m a S S1∧Bi R d (a^^^m) c S1 S2∧Live R m T k0 t0 S2) ∨ (∃ k0 t0 a a' d S1 S2 S3,k=k0+3∧t=t0+2∧Un m a S S1∧a'≠a^^^m∧Un m a' S1 S2 ∧ Bi R d (a^^^m) (a'^^^m) S2 S3∧Live R m T k0 t0 S3):=by
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih =>
 intro t S hS hc;obtain⟨hl,hm⟩:=hS
 cases hl with
 | stop=>simp at hc
 | @bi k t d a b U hab hal hl=>exact A4 ⟨k,d,a,b,_,rfl,⟨hab,U,rfl,rfl,hal⟩,hl⟩
 | @un k t a U hl =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:=hu.fresh hl hm;have hn:a^^^m∉insert a U:=λ h=>hf (b7 _ _ (by simpa using h));have j:=hu.min hl hm;have q1:∀ c:ℕ,c^^^m^^^m=c:=λ c=>by simp
  have q2:2≤ (insert (a^^^m) U).card:=by have h1:=C9 a U;rw[A1 (λ h=>hn (by simp[h]))];omega
  generalize hS1:insert (a^^^m) U=S1 at *
  have n:a^^^m∈S1:=by rw[<-hS1];simp
  have h5:=xv hu hn
  have h7:∀ {c k2 t2 S2},Un m c S1 S2->Live R m T k2 t2 S2->k=k2+1->t=t2+1->c≠a^^^m∧c^^^m≠a^^^m:=by
   intro c k2 t2 S2 h2 hl2 hk ht';constructor
   · rintro rfl;have u:=h2.sub.2;rw[q1] at u;apply hm (k2+1) (t2+1) (by omega) (by omega) (by omega);refine .un (a:=a) (b7 _ _ (by simp)) (hl2.steps.widen λ x hx=>?_);have h3:=u hx;have h4:x∈insert a (insert (a^^^m) U):=by rw[hS1];exact h3
     simp at h4
     rcases h4 with rfl|rfl|h4
     · exact A5 (b7 _ _ (by simp))
     · exact A4 rfl
     · exact A5 (b7 _ _ (by simp[h4]))
   · intro e;exact h2.fresh hl2 (by rw[<-hk,<-ht'];exact j.2) (b7 _ _ (by rw[e];simpa using n))
  rcases ih k (by omega) t S1 j q2 with
   ⟨k0,d,x,y,S2,rfl,hb,hl2⟩|⟨k0,t0,c,d,y,S2,S3,rfl,rfl,h1,hb,hl2⟩ |
   ⟨k0,t0,c,c',d,S2,S3,S4,rfl,rfl,h1,hne,h2,hb,hl2⟩
  · by_cases hx:x=a^^^m
    · subst hx;exact A5 (A4 ⟨k0,t,a,d,y,S1,S2,rfl,rfl,hu,hb,hl2⟩)
    by_cases hy:y=a^^^m
    · subst hy;exact A5 (A4 ⟨k0,t,a,d,x,S1,S2,rfl,rfl,hu,hb.symm,hl2⟩)
    have hg:op d x y≠a^^^m:=λ e=>hb.fresh hl2 j.2 (b7 _ _ (by rw[e];simpa using n));refine A4 ⟨k0+1,d,x,y,uh a (a^^^m) S2,rfl,?_,?_⟩
    · rw[<-h5];exact uk hb hx hy hg
    · exact(jy (mc hb n hx hy)).live hl2
  · have v:=hb.live hl2;obtain⟨n1,n2⟩:=h7 h1 v rfl rfl;have h0:=h1.min v j.2
    by_cases hy:y=a^^^m
    · subst hy;exact A5 (A5 ⟨k0,t0,a,c,d,S1,S2,S3,rfl,rfl,hu,n1,h1,hb.symm,hl2⟩)
    have z:=pg h1 n n1;have hg:op d (c^^^m) y≠a^^^m:=λ e=>hb.fresh hl2 h0.2 (b7 _ _ (by rw[e];simpa using z));refine A5 (A4 ⟨k0+1,t0+1,c,d,y,uh a (a^^^m) S2,uh a (a^^^m) S3,rfl,rfl,?_,uk hb n2 hy hg,?_⟩)
    · rw[<-h5];exact ul h1 n1 n2
    · exact(jy (mc hb z n2 hy)).live hl2
  · have v:=hb.live hl2;have h8:=h2.live v;obtain⟨n1,n2⟩:=h7 h1 h8 rfl rfl;have h0:=h1.min h8 j.2;have z:=pg h1 n n1;have q4:=h2.min v h0.2
    have n3:c'≠a^^^m:=by
     rintro rfl;have u:=h2.sub.2;rw[q1] at u;obtain⟨q3,h6⟩:=h1.sub
     have h9:c∈insert a U:=by
      have:c∈insert (a^^^m) U:=by rw[hS1];exact q3
      simp at this⊢;exact A5 (this.resolve_left n1)
     apply hm (k0+1+1+1) (t0+2) (by omega) (by omega) (by omega);refine .un (a:=a) (b7 _ _ (by simp)) (.un (a:=c) (A5 (b7 _ _ (by simpa using h9))) (v.steps.widen λ x hx=>?_))
     have h3:x=a∨x=c^^^m∨x∈S1:=by
      have:=u hx;simp at this
      rcases this with h|h
      · exact A4 h
      · have:=h6 h;simp at this;exact A5 this
     rcases h3 with rfl|rfl|h3
     · exact A5 (A5 (b7 _ _ (by simp)))
     · exact A4 rfl
     · rw[<-hS1] at h3;simp at h3
       rcases h3 with rfl|h3
       · exact A5 (A4 rfl)
       · exact A5 (A5 (b7 _ _ (by simp[h3])))
    have n4:c'^^^m≠a^^^m:=λ e=>h2.fresh v h0.2 (b7 _ _ (by rw[e];simpa using z));have q0:=pg h2 z n3;have hg:op d (c^^^m) (c'^^^m)≠a^^^m:=λ e=>hb.fresh hl2 q4.2 (b7 _ _ (by rw[e];simpa using q0))
    refine A5 (A5 ⟨k0+1,t0+1,c,c',d,uh a (a^^^m) S2,uh a (a^^^m) S3,uh a (a^^^m) S4,rfl,rfl,?_,hne,
     ul h2 n3 n4,uk hb n2 n4 hg,?_⟩)
    · rw[<-h5];exact ul h1 n1 n2
    · exact(jy (mc hb q0 n2 n4)).live hl2
lemma cf (d:J)(a b n:ℕ):op d a b&&&n=op d (a&&&n) (b&&&n):=by
 apply A7;intro i
 cases d<;>simp[c6]<;>grind
lemma bh {m n:ℕ}(hn:n&&&m=n)(a:ℕ):(a^^^m)&&&n=(a&&&n)^^^n:=by
 apply A7;intro i;have:=congrArg (λ x=>x.testBit i) hn;simp at this⊢
 grind
abbrev v6 (n x:ℕ):Prop:=x&&&n=0∨x&&&n=n
def Im (n:ℕ)(S:Finset ℕ):Set ℕ:=(λ x=>x&&&n) '' (S:Set ℕ)
lemma v7 {n x:ℕ}{S:I ℕ}(h:x∈S):x&&&n∈C n (Im n S):=A4 ⟨x,by simpa using h,rfl⟩
lemma vq {n x:ℕ}{S:Set ℕ}(h:v6 n x):x&&&n∈C n S:=by rcases h with h|h<;>simp[C,h]
lemma lu {m n a:ℕ}(hn:n&&&m=n):v6 n (a^^^m) ↔ v6 n a:=by
 unfold v6;rw[bh hn];constructor
 · rintro (h|h)
   · right;have:=congrArg (·^^^n) h;simpa using this
   · left;have:=congrArg (·^^^n) h;simpa using this
 · rintro (h|h)<;>simp[h]
lemma uf {n a b:ℕ}(d:J)(e:v6 n a) : op d a b&&&n=0∨op d a b&&&n=n∨op d a b&&&n=b&&&n:=by
 rw[cf]
 rcases e with h|h<;>rw[h]<;>cases d
 · left;simp[op]
 · right;right;simp[op]
 · right;right;apply A7;intro i;simp[op]
 · right;left;apply A7;intro i;simp[op]
lemma wg {n a b:ℕ}(d:J)(e:v6 n a)(hb:v6 n b):v6 n (op d a b):=by
 rcases uf (b:=b) d e with h|h|h
 · exact A4 h
 · exact A5 h
 · unfold v6 at hb⊢;rw[h];exact hb
lemma jv {n a b:ℕ}{S:I ℕ}(d:J)(h:v6 n a∨v6 n b)(j:a∈S)(hb:b∈S) : op d a b&&&n∈C n (Im n S):=by
 rcases h with h|h
 · rcases uf (b:=b) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact v7 hb
 · rw[f8]
   rcases uf (b:=a) d h with e|e|e<;>rw[e]
   · simp[C]
   · simp[C]
   · exact v7 j
lemma t5 {n g:ℕ}{S S':I ℕ}{Q:Set ℕ}(h:S'⊆insert g S)(hg:g&&&n∈Q)(d:C n (Im n S)⊆Q):C n (Im n S')⊆Q:=by
 rintro x (⟨y,hy,rfl⟩|hx)
 · have:=h hy;simp at this
   rcases this with rfl|h'
   · exact hg
   · exact d (v7 h')
 · exact d (A5 hx)
section proj
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.im {a q:ℕ}{S S':I ℕ}(h:Un m a S S')(e:Sol Z0 n (T&&&n) q (C n (Im n S'))) : Sol Z0 n (T&&&n) (q+1) (C n (Im n S)):=by obtain⟨ha,d⟩:=h.sub;refine .un (v7 ha) (e.mono le_rfl (t5 d ?_ (L3 _ _)));rw[bh hn];exact A4 rfl
omit hn in
lemma Bi.im {a b q:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(j:Sol Z0 n (T&&&n) q (C n (Im n S'))) : Sol Z0 n (T&&&n) (q+1) (C n (Im n S)):=by obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (v7 ha) (v7 hb) (fw _ _ _) (j.mono le_rfl (t5 e ?_ (L3 _ _)));rw[cf];exact A4 rfl
lemma Un.kill {a q:ℕ}{S S':I ℕ}(h:Un m a S S')(d:v6 n a)(e:Sol Z0 n (T&&&n) q (C n (Im n S'))) : Sol Z0 n (T&&&n) q (C n (Im n S)) :=
 e.mono le_rfl (t5 h.sub.2 (vq ((lu hn).2 d)) J3)
omit hn in
lemma Bi.kill {a b q:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:v6 n a∨v6 n b)(j:Sol Z0 n (T&&&n) q (C n (Im n S'))):Sol Z0 n (T&&&n) q (C n (Im n S)) :=
 j.mono le_rfl (t5 h.sub.2.2 (jv d e h.sub.1 h.sub.2.1) J3)
lemma Min.const (u:T&&&n≠0)(v:T&&&n≠n){k t:ℕ}{S:I ℕ}(h:Min R m T k t S) : ∃ q,q+(S.filter (v6 n)).card≤ k∧Sol Z0 n (T&&&n) q (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine⟨0,?_,.done (v7 (by simp))⟩;rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx;rintro (h|h);exacts [u h,v h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2
  have h1:(U.filter (v6 n)).card≤ ((insert (a^^^m) U).filter (v6 n)).card :=H8 (J2 _ (J4 _ _))
  by_cases hc:v6 n a
  · refine⟨q,?_,hu.kill hn hc hs⟩;rw[D2,E9 hc];have:=C9 a (U.filter (v6 n));omega
  · refine⟨q+1,?_,hu.im hn hs⟩;rw[D2,G8 hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (b7 _ _ (by simp[h]))
  have h1:(U.filter (v6 n)).card≤ ((insert (op d a b) U).filter (v6 n)).card :=H8 (J2 _ (J4 _ _))
  have ca:=C9 a (U.filter (v6 n));have cb:=C9 b (U.filter (v6 n))
  by_cases j:v6 n a
  · refine⟨q,?_,hu.kill (A4 j) hs⟩;rw[D2,E9 j,D2]
    by_cases e:v6 n b
    · rw[E9 e];rw[D2,E9 (wg d j e),A1 (by simp[hf])] at hq;have:=C9 a (insert b (U.filter (v6 n)));omega
    · rw[G8 e];omega
  · rw[D2,G8 j,D2]
    by_cases e:v6 n b
    · refine⟨q,?_,hu.kill (A5 e) hs⟩;rw[E9 e];omega
    · refine⟨q+1,?_,hu.im hs⟩;rw[G8 e];omega
end proj
section countProjection
variable {m T n:ℕ} (hn:n&&&m=n)
include hn
lemma Un.stepIm {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(e:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) (u+1) (C n (Im n S)):=by obtain⟨ha,d⟩:=h.sub;refine .un (v7 ha) (e.widen (t5 d ?_ (L3 _ _)));rw[bh hn];exact A4 rfl
omit hn in
lemma Bi.stepIm {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(j:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) (q+1) u (C n (Im n S)):=by obtain⟨ha,hb,e⟩:=h.sub;refine .bi (d:=d) (v7 ha) (v7 hb) (j.widen (t5 e ?_ (L3 _ _)));rw[cf];exact A4 rfl
lemma Un.stepKill {a q u:ℕ}{S S':I ℕ}(h:Un m a S S')(d:v6 n a)(e:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 e.widen (t5 h.sub.2 (vq ((lu hn).2 d)) J3)
omit hn in
lemma Bi.stepKill {a b q u:ℕ}{d:J}{S S':I ℕ}(h:Bi R d a b S S')(e:v6 n a∨v6 n b)(j:Steps n (T&&&n) q u (C n (Im n S'))):Steps n (T&&&n) q u (C n (Im n S)) :=
 j.widen (t5 h.sub.2.2 (jv d e h.sub.1 h.sub.2.1) J3)
lemma Min.projectCount (v:T&&&n≠0)(z:T&&&n≠n){k t:ℕ}{S:I ℕ}(h:Min R m T k t S) : ∃ q u,u≤ t∧q+(S.filter (v6 n)).card+t≤ k+u∧Steps n (T&&&n) q u (C n (Im n S)):=by
 obtain⟨hl,hm⟩:=h
 induction hl with
 | stop =>
  refine⟨0,0,le_rfl,?_,.done (v7 (by simp))⟩;rw[Finset.filter_eq_empty_iff.2];· simp
  intro x hx;simp at hx;subst hx;rintro (h|h);exacts [v h,z h]
 | @un k t a U hl ih =>
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm (b7 _ _ (by simp[h]))
  have h1:(U.filter (v6 n)).card≤ ((insert (a^^^m) U).filter (v6 n)).card :=H8 (J2 _ (J4 _ _))
  by_cases hc:v6 n a
  · refine⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩;rw[D2,E9 ((lu hn).2 hc),A1 (by simp[hf])] at hq;rw[D2,E9 hc];have:=C9 a (U.filter (v6 n));omega
  · refine⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩;rw[D2,G8 hc];omega
 | @bi k t d a b U hab hal hl ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;obtain⟨q,u,hu',hq,hs⟩:=ih (hu.min hl hm).2;have hf:op d a b∉U:=λ h=>hu.fresh hl hm (b7 _ _ (by simp[h]))
  have h1:(U.filter (v6 n)).card≤ ((insert (op d a b) U).filter (v6 n)).card :=H8 (J2 _ (J4 _ _))
  have ca:=C9 a (U.filter (v6 n));have cb:=C9 b (U.filter (v6 n))
  by_cases j:v6 n a
  · refine⟨q,u,hu',?_,hu.stepKill (A4 j) hs⟩;rw[D2,E9 j,D2]
    by_cases e:v6 n b
    · rw[E9 e];rw[D2,E9 (wg d j e),A1 (by simp[hf])] at hq;have:=C9 a (insert b (U.filter (v6 n)));omega
    · rw[G8 e];omega
  · rw[D2,G8 j,D2]
    by_cases e:v6 n b
    · refine⟨q,u,hu',?_,hu.stepKill (A5 e) hs⟩;rw[E9 e];omega
    · refine⟨q+1,u,hu',?_,hu.stepIm hs⟩;rw[G8 e];omega
end countProjection
lemma Min.proper {m T k t:ℕ}(e:T&&&m=T)(v:T≠0)(z:T≠m){S:I ℕ}(j:∀ x∈S,x&&&m=x)(h:Min R m T k t S):0∉S∧m∉S:=by
 obtain⟨q,u,hu,hq,hs⟩:=h.projectCount (n:=m) (by simp) (by rwa[e]) (by rwa[e])
 have hi:Im m S=(S:Set ℕ):=by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩;have:=j y hy;simp only;rw[this];exact hy
  · intro hx;exact⟨x,hx,j x hx⟩
 rw[hi,e] at hs
 have d:∀ x∈S,¬ v6 m x:=by intro x hx hc;have:0< (S.filter (v6 m)).card:=Finset.card_pos.2 ⟨x,by simp[hx,hc]⟩;exact h.2 q u hu (by omega) (by omega) hs
 exact⟨λ h0=>d 0 h0 (A4 (by simp)),λ h1=>d m h1 (A5 (by simp))⟩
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
lemma br {N w i:ℕ}(e:J)(h:b8 N e w i=true):b8 N true w i=true:=by revert h;cases e<;>simp[b8]<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
section rect
variable {N m T:ℕ}
def Lg (N m T i:ℕ):Prop:=m.testBit i=true∧m.testBit (N+i)=true∧T.testBit i=true∧T.testBit (N+i)=false
lemma vs {a b k t c i:ℕ}{d e:J}{U:I ℕ}(v:e=true∨e=pos' t)(z:Live R m T k t (insert (op d a b) U))(u:a∉U)(hb:b∉U)(n:Lg N m T i)(hc:c∈insert a (insert b U))(h:Uq N e (insert a (insert b U)) c i) : Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=z.cov n.1 n.2.1 n.2.2.1 n.2.2.2
 have hs:b8 N e w i=true:=by
  rcases v with rfl|rfl
  · exact br _ hs
  · exact hs
 by_cases j:c=a∨c=b
 · rw[E9 j]
   have hU:∀ x∈U,b8 N e x i=false:=by
    intro x hx;refine h.2 x (by simp[hx]) ?_;rintro rfl
    rcases j with rfl|rfl;exacts [u hx,hb hx]
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,λ x hx hne=>?_⟩;simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw] at hs;simp at hs
 · rw[G8 j];push Not at j;refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · have h1:=h.2 a (by simp) (D3 j.1);have h2:=h.2 b (by simp) (D3 j.2);revert h1 h2;unfold b8;simp only[c6]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma aw {a c i:ℕ}{U:I ℕ}(j:Lg N m T i)(k:a∉U)(n:c∈insert a U)(h:Uq N true (insert a U) c i) : Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 have hn:b8 N true (a^^^m) i=b8 N true a i:=by simp[b8,j.1,j.2.1]
 by_cases d:c=a
 · rw[E9 d];subst d;refine⟨by rw[hn];exact h.1,λ x hx hne=>?_⟩;simp at hx;exact h.2 x (by simp[hx.resolve_left hne]) (λ e=>k (e ▸ hx.resolve_left hne))
 · rw[G8 d];refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (D3 d)
   · exact h.2 x (by simp[hx]) hne
lemma d9 {x y g c:ℕ}{U:I ℕ}(d:c∈insert x (insert y U)) : (if c=x∨c=y then g else c)∈insert g U:=by
 split_ifs with h
 · simp
 · simp only[A6] at d⊢;grind
lemma eh {x y g a b:ℕ}{U:I ℕ}(hg:g∉U)(e:a∈insert x (insert y U))(hb:b∈insert x (insert y U))(d:a≠b)(h:¬ ((a=x∨a=y)∧(b=x∨b=y))) : (if a=x∨a=y then g else a)≠(if b=x∨b=y then g else b):=by
 simp only[A6] at e hb
 split_ifs with p q q
 · exact absurd ⟨p,q⟩ h
 · rintro rfl;grind
 · rintro rfl;grind
 · exact d
lemma db {a b k t:ℕ}{d:J}{U:I ℕ}(j:a≠b)(n:Al R d a b)(v:Live R m T k t (insert (op d a b) U))(z:a0 m T (k+1) t (C m ((insert a (insert b U):I ℕ):Set ℕ)))(u:(insert a (insert b U)).card+t=k+2) : a∉U∧b∉U∧op d a b∉U∧(insert (op d a b) U).card+t=k+1∧Min R m T k t (insert (op d a b) U):=by
 have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨j,U,rfl,rfl,n⟩;have hf:op d a b∉U:=λ h=>hu.fresh v z (b7 _ _ (by simp[h]));have e:=hu.min v z;have hs:=e.size.1;rw[A1 hf] at hs⊢
 have h1:=C9 a (insert b U);have h2:=C9 b U;have ha:a∉insert b U:=λ h=>by rw[B5 h] at u;omega
 have hb:b∉U:=λ h=>by rw[B5 h] at u h1;omega
 exact⟨λ h=>ha (by simp[h]),hb,hf,by omega,e⟩
lemma km {a k t:ℕ}{U:I ℕ}(e:Live R m T k t (insert (a^^^m) U))(j:a0 m T (k+1) (t+1) (C m ((insert a U:I ℕ):Set ℕ)))(n:(insert a U).card+(t+1)=k+2) : a∉U∧a^^^m∉U∧(insert (a^^^m) U).card+t=k+1∧Min R m T k t (insert (a^^^m) U):=by
 have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh e j (b7 _ _ (by simp[h]));have d:=hu.min e j;have hs:=d.size.1;rw[A1 hf] at hs⊢
 have h1:=C9 a U;have ha:a∉U:=λ h=>by rw[B5 h] at n;omega
 exact⟨ha,hf,by omega,d⟩
lemma ah4 {k:ℕ}{S:I ℕ}(j:Live R m T k 0 S)(hm:a0 m T k 0 (C m (S:Set ℕ)))(u:S.card=k+1){z i2 j1 j2:ℕ}(h1:Lg N m T z)(h2:Lg N m T i2)(h3:Lg N m T j1)(h4:Lg N m T j2) : ∀ {a b:ℕ},a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit z=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> Uq N false S a z->Uq N false S b i2->Uq N false S a j1->Uq N false S b j2->False:=by
 generalize ht:0=t at j
 induction j with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | un=>omega
 | @bi k t d x y U hxy hal j ih =>
  subst ht;intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',n⟩:=db hxy hal j hm (by simpa using u)
  have tr:∀ {c i},Lg N m T i->c∈insert x (insert y U)->Uq N false (insert x (insert y U)) c i ->
    Uq N false (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi u h=>vs (A5 (by simp[pos'])) j hx hy hi u h
  by_cases e:(a=x∨a=y)∧(b=x∨b=y)
  · have v1:=tr h1 ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4;rw[E9 e.1] at v1 v3;rw[E9 e.2] at v2 v4
    have v:op d x y=op d a b:=by
     rcases e with ⟨rfl|rfl,rfl|rfl⟩
     · exact absurd rfl hab
     · rfl
     · exact f8 _ _ _
     · exact absurd rfl hab
    rw[v] at v1 v2 v3 v4;have e1:=r1 b hb;have e2:=r2 b hb;have n1:=u1.2 b hb (D3 hab);have n3:=u3.2 b hb (D3 hab);have s1:=v1.1;have s3:=v3.1;have s2:=u2.1;have s4:=u4.1;revert e1 e2 n1 n3 s1 s3 s2 s4;unfold b8;simp only[c6]
    cases d<;>simp<;>grind
  · refine ih n.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    · exact d9 ha
    · exact d9 hb
    · exact eh hg ha hb hab e
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[c6,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[c6,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
lemma lp {k t:ℕ}{S:I ℕ}(n:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1){i j:ℕ}(v:Lg N m T i)(z:Lg N m T j) : ∀ {a:ℕ},a∈S->Uq N true S a i->Uq N true S a j->a.testBit i=a.testBit j:=by
 induction n with
 | stop=>intro a ha _ _;simp at ha;subst ha;rw[v.2.2.1,z.2.2.1]
 | @un k t x U n ih =>
  intro a ha u1 u2;obtain⟨hx,hg,hc',e⟩:=km n hm (by omega)
  have:=ih e.2 hc' (a:=if a=x then x^^^m else a) (by split_ifs with h<;>simp at ha⊢;grind)
   (aw v hx ha u1) (aw z hx ha u2)
  split_ifs at this with h
  · subst h;simpa[v.1,z.1] using this
  · exact this
 | @bi k t d x y U hxy hal n ih =>
  intro a ha u1 u2;obtain⟨hx,hy,hg,hc',e⟩:=db hxy hal n hm (by omega);have v1:=vs (A4 rfl) n hx hy v ha u1;have v2:=vs (A4 rfl) n hx hy z ha u2;have:=ih e.2 hc' (d9 ha) v1 v2
  split_ifs at this v1 v2 with h
  · obtain⟨b,hb,u,h0⟩:∃ b∈insert x (insert y U),b≠a∧op d x y=op d a b:=by
     rcases h with rfl|rfl
     · exact⟨y,by simp,D3 hxy,rfl⟩
     · exact⟨x,by simp,hxy,f8 _ _ _⟩
    rw[h0] at this v1 v2;have n1:=u1.2 b hb u;have n2:=u2.2 b hb u;have s1:=v1.1;have s2:=v2.1;have p1:=u1.1;have p2:=u2.1;revert this n1 n2 s1 s2 p1 p2;unfold b8;simp only[c6]
    cases d<;>simp<;>grind
  · exact this
lemma ah5 {k t:ℕ}{S:I ℕ}(v:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1){i1 i2 j1 j2:ℕ}(z:Lg N m T i1)(h2:Lg N m T i2)(h3:Lg N m T j1)(h4:Lg N m T j2) : ∀ {a b:ℕ},a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> Uq N true S a i1->Uq N true S b i2->Uq N true S a j1->Uq N true S b j2->False:=by
 induction v with
 | stop=>intro a b ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t x U v ih =>
  intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hg,hc',n⟩:=km v hm (by omega);refine ih n.2 hc' ?_ ?_ ?_ ?_ ?_ (aw z hx ha u1) (aw h2 hx hb u2) (aw h3 hx ha u3) (aw h4 hx hb u4)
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
  intro a b ha hb hab r1 r2 u1 u2 u3 u4;obtain⟨hx,hy,hg,hc',n⟩:=db hxy hal v hm (by omega)
  have tr:∀ {c i},Lg N m T i->c∈insert x (insert y U)->Uq N true (insert x (insert y U)) c i ->
    Uq N true (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i :=
   λ hi hc h=>vs (A4 rfl) v hx hy hi hc h
  by_cases j:(a=x∨a=y)∧(b=x∨b=y)
  · have v1:=tr z ha u1;have v2:=tr h2 hb u2;have v3:=tr h3 ha u3;have v4:=tr h4 hb u4;rw[E9 j.1] at v1 v3;rw[E9 j.2] at v2 v4;have u:=lp v n.2 hc' z h3 (by simp) v1 v3
    have h6:op d x y=op d a b:=by
     rcases j with ⟨rfl|rfl,rfl|rfl⟩
     · exact absurd rfl hab
     · rfl
     · exact f8 _ _ _
     · exact absurd rfl hab
    rw[h6] at v1 v2 v3 v4 u;have e1:=r1 a ha;have e2:=r2 a ha;have h0:=r1 b hb;have h5:=r2 b hb;have n1:=u1.2 b hb (D3 hab);have n3:=u3.2 b hb (D3 hab);have n2:=u2.2 a ha hab;have n4:=u4.2 a ha hab;have s1:=v1.1;have s3:=v3.1;have s2:=v2.1;have s4:=v4.1;have p1:=u1.1;have p2:=u2.1;have p3:=u3.1;have p4:=u4.1;revert e1 e2 h0 h5 n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 u;unfold b8;simp only[c6]
    cases d<;>simp<;>grind
  · refine ih n.2 hc' ?_ ?_ ?_ ?_ ?_ (tr z ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
    · exact d9 ha
    · exact d9 hb
    · exact eh hg ha hb hab j
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[c6,r1 x (by simp),r1 y (by simp)]
      · exact r1 w (by simp[hw])
    · intro w hw;simp at hw
      rcases hw with rfl|hw
      · simp only[c6,r2 x (by simp),r2 y (by simp)]
      · exact r2 w (by simp[hw])
end rect
section qi
variable {N m T:ℕ}
def Ht (N m T:ℕ)(e:Bool)(S:Finset ℕ)(a b:ℕ):Prop:=∃ i1 i2 j1 j2,Lg N m T i1∧Lg N m T i2∧Lg N m T j1∧Lg N m T j2 ∧ (∀ w∈S,w.testBit i1=w.testBit i2)∧(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧ Uq N e S a i1∧Uq N e S b i2∧Uq N e S a j1∧Uq N e S b j2∧a.testBit i1=a.testBit j1∧b.testBit i2=b.testBit j2
lemma Ht.symm {e:J}{S:I ℕ}{a b:ℕ}(h:Ht N m T e S a b):Ht N m T e S b a:=by obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;exact⟨i2,i1,j2,j1,l2,l1,l4,l3,λ w hw=>(r1 w hw).symm,λ w hw=>(r2 w hw).symm,u2,u1,u4,u3,p2,p1⟩
lemma j6 {a b k t c i:ℕ}{d e:J}{U:I ℕ}(he:e=true∨e=pos' t)(hl:Live R m T k t (insert (op d a b) U))(n:Lg N m T i)(hc:c∈insert a (insert b U))(u:c=a->a∉U)(v:c=b->b∉U)(h:Uq N e (insert a (insert b U)) c i) : Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i:=by
 obtain⟨w,hw,hs⟩:=hl.cov n.1 n.2.1 n.2.2.1 n.2.2.2
 have hs:b8 N e w i=true:=by
  rcases he with rfl|rfl
  · exact br _ hs
  · exact hs
 by_cases j:c=a∨c=b
 · rw[E9 j]
   have z:c∉U:=by rcases j with rfl|rfl;exacts [u rfl,v rfl]
   have hU:∀ x∈U,b8 N e x i=false:=by intro x hx;refine h.2 x (by simp[hx]) ?_;rintro rfl;exact z hx
   simp at hw
   rcases hw with rfl|hw
   · refine⟨hs,λ x hx hne=>?_⟩;simp at hx;exact hU x (hx.resolve_left hne)
   · rw[hU w hw] at hs;simp at hs
 · rw[G8 j];push Not at j;refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · have u:=h.2 a (by simp) (D3 j.1);have v:=h.2 b (by simp) (D3 j.2);revert u v;unfold b8;simp only[c6]
     cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
       cases b.testBit (N+i)<;>simp
   · exact h.2 x (by simp[hx]) hne
lemma nm {a b i:ℕ}{d e:J}(h:b8 N e a i=true)(hb:b8 N e b i=false)(j:b8 N e (op d a b) i=true) : (op d a b).testBit i=a.testBit i:=by
 revert h hb j;unfold b8;simp only[c6]
 cases e<;>cases d<;>cases a.testBit i<;>cases a.testBit (N+i)<;>cases b.testBit i <;>
  cases b.testBit (N+i)<;>simp
lemma q9 {a b c i:ℕ}{d e:J}{U:I ℕ}(k:a≠b)(h:Uq N e (insert a (insert b U)) c i)(n:Uq N e (insert (op d a b) U) (if c=a∨c=b then op d a b else c) i) : (if c=a∨c=b then op d a b else c).testBit i=c.testBit i:=by
 by_cases j:c=a∨c=b
 · rw[E9 j] at n⊢
   rcases j with rfl|rfl
   · exact nm h.1 (h.2 b (by simp) (D3 k)) n.1
   · rw[f8] at n⊢
     exact nm h.1 (h.2 a (by simp) k) n.1
 · rw[G8 j]
lemma jj {a b k t n u:ℕ}{d e:J}{U:I ℕ}(j:a≠b)(he:e=true∨e=pos' t)(hl:Live R m T k t (insert (op d a b) U))(h0:n∈insert a (insert b U))(h3:u∈insert a (insert b U))(h1:n=a->a∉U)(v:n=b->b∉U)(h2:u=a->a∉U)(z:u=b->b∉U)(h:Ht N m T e (insert a (insert b U)) n u) : Ht N m T e (insert (op d a b) U) (if n=a∨n=b then op d a b else n) (if u=a∨u=b then op d a b else u):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=j6 he hl l1 h0 h1 v u1;have v2:=j6 he hl l2 h3 h2 z u2;have v3:=j6 he hl l3 h0 h1 v u3;have v4:=j6 he hl l4 h3 h2 z u4;refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,v1,v2,v3,v4,?_,?_⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[c6,r1 a (by simp),r1 b (by simp)]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[c6,r2 a (by simp),r2 b (by simp)]
   · exact r2 w (by simp[hw])
 · rw[q9 j u1 v1,q9 j u3 v3,p1]
 · rw[q9 j u2 v2,q9 j u4 v4,p2]
lemma rb {a b k t:ℕ}{d e:J}{U:I ℕ}(j:a≠b)(u:e=true∨e=pos' t)(v:Live R m T k t (insert (op d a b) U))(n:a∉U)(hb:b∉U)(h:Ht N m T e (insert a (insert b U)) a b):False:=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h;have v1:=(j6 u v l1 (by simp) (λ_=>n) (λ_=>hb) u1).1;have v2:=(j6 u v l2 (by simp) (λ_=>n) (λ_=>hb) u2).1;have v3:=(j6 u v l3 (by simp) (λ_=>n) (λ_=>hb) u3).1;have v4:=(j6 u v l4 (by simp) (λ_=>n) (λ_=>hb) u4).1;simp only[true_or,or_true,if_true] at v1 v2 v3 v4;have e1:=r1 a (by simp);have e2:=r2 a (by simp);have z:=r1 b (by simp);have h0:=r2 b (by simp);have n1:=u1.2 b (by simp) (D3 j);have n3:=u3.2 b (by simp) (D3 j);have n2:=u2.2 a (by simp) j;have n4:=u4.2 a (by simp) j;have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;revert e1 e2 z h0 n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2;unfold b8;simp only[c6]
 cases e<;>cases d<;>simp<;>grind
lemma bg {a c i:ℕ}{U:I ℕ}(e:Lg N m T i)(j:c=a->a∉U)(k:c∈insert a U)(h:Uq N true (insert a U) c i) : Uq N true (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
 by_cases d:c=a
 · exact aw e (j d) k h
 · rw[G8 d];have hn:b8 N true (a^^^m) i=b8 N true a i:=by simp[b8,e.1,e.2.1]
   refine⟨h.1,λ x hx hne=>?_⟩;simp at hx
   rcases hx with rfl|hx
   · rw[hn];exact h.2 a (by simp) (D3 d)
   · exact h.2 x (by simp[hx]) hne
lemma ap3 {a d e:ℕ}{U:I ℕ}(k:d∈insert a U)(n:e∈insert a U)(t:d=a->a∉U)(u:e=a->a∉U)(h:Ht N m T true (insert a U) d e) : Ht N m T true (insert (a^^^m) U) (if d=a then a^^^m else d) (if e=a then a^^^m else e):=by
 obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=h
 have pp:∀ {c i j:ℕ},m.testBit i=true->m.testBit j=true->c.testBit i=c.testBit j ->
   (if c=a then a^^^m else c).testBit i=(if c=a then a^^^m else c).testBit j:=by
  intro c i j m1 m2 p
  split_ifs with h
  · subst h;simp[m1,m2,p]
  · exact p
 refine⟨i1,i2,j1,j2,l1,l2,l3,l4,?_,?_,bg l1 t k u1,bg l2 u n u2,bg l3 t k u3,bg l4 u n u4,
  pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r1 a (by simp),l1.1,l2.1]
   · exact r1 w (by simp[hw])
 · intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp[r2 a (by simp),l3.2.1,l4.2.1]
   · exact r2 w (by simp[hw])
lemma qi {e:J}{k t:ℕ}{S:I ℕ}(v:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(he:e=true∨t=0) : ∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k+1∧(∀ a∈S,f a≤ x)∧∀ a∈S,∀ b∈S,a≠b->Ht N m T e S a b->f a≠f b:=by
 induction v with
 | stop =>refine⟨0,λ_=>0,by simp,by simp,?_⟩;intro a ha b hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U v ih =>
  have h6:e=true:=he.resolve_right (by omega);subst h6;have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh v hm (b7 _ _ (by simp[h]));have h0:=hu.min v hm;obtain⟨x,f,hx,n,hc⟩:=ih h0.2 (A4 rfl);rw[A1 hf] at hx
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
             rw[hn];exact h.2 a (by simp) (D3 u)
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
      exact⟨i1,i2,j1,j2,l1,l2,l3,l4,sm l1.1 l2.1 r1,sm l3.2.1 l4.2.1 r2,aw l1 ha h1 u1,aw l2 ha h2 u2,aw l3 ha h1 u3,aw l4 ha h2 u4,
       pp l1.1 l3.1 p1,pp l2.1 l4.1 p2⟩
 | @bi k t d a b U hab hal v ih =>
  have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have h7:op d a b∉insert a (insert b U):=λ h=>hu.fresh v hm (b7 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h7 (by simp[h]);have h0:=hu.min v hm
  have z:e=true∨e=pos' t:=by
   rcases he with h|h
   · exact A4 h
   · subst h;cases e<;>simp[pos']
  obtain⟨x,f,hx,n,hc⟩:=ih h0.2 he;rw[A1 hf] at hx;have mem:∀ {c:ℕ},c∈insert a (insert b U)->(if c=a∨c=b then op d a b else c)∈insert (op d a b) U:=λ h=>d9 h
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
            · have q4:c2≠b:=λ e=>h12 (q3.trans e.symm);simp only[q1,q2,q3,q4,if_true,if_false];rw[if_neg (D3 hab)];omega
            · by_cases q4:c2=b
              · simp only[q1,q2,q3,q4,if_true,if_false];rw[if_neg (D3 hab)];omega
              · simp only[q1,q2,q3,q4,if_false];have:=jj hab z v k1 k2 (λ e=>absurd e q1) (λ e=>absurd e q3) (λ e=>absurd e q2) (λ e=>absurd e q4) hh;simp only[q1,q2,q3,q4,or_self,if_false] at this;exact hc c1 (by simp[h1]) c2 (by simp[h2]) h12 this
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
          · have:=jj hab z v h1 h2 (λ e=>absurd e q1) (λ_=>hb) (λ e=>absurd e q2) (λ_=>hb) hh;simp only[q1,q2,if_false,G0] at this f1 f2⊢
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
        · simp only[u,if_false,F3] at this⊢;omega
      · intro c1 h1 c2 h2 h12 hh;have f1:=n _ (mem h1);have f2:=n _ (mem h2)
        by_cases q1:c1=b
        · have q2:c2≠b:=λ e=>h12 (q1.trans e.symm);simp only[q1,q2,if_true,if_false,F3] at f2⊢;omega
        · by_cases q2:c2=b
          · simp only[q1,q2,if_true,if_false,F3] at f1⊢;omega
          · have:=jj hab z v h1 h2 (λ_=>ha) (λ e=>absurd e q1) (λ_=>ha) (λ e=>absurd e q2) hh;simp only[q1,q2,if_false,F3] at this f1 f2⊢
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
          exact rb hab z v ha hb this
        · exact hc _ (mem h1) _ (mem h2) (eh hf h1 h2 h12 h3)
           (jj hab z v h1 h2 (λ_=>ha) (λ_=>hb) (λ_=>ha) (λ_=>hb) hh)
end qi
section v3
variable {N m T:ℕ}
def Bad (N m T:ℕ)(S:Finset ℕ)(a:ℕ):Prop := ∃ i j,Lg N m T i∧Lg N m T j∧Uq N true S a i∧Uq N true S a j ∧ a.testBit i=true∧a.testBit j=false
lemma en {k:ℕ}{S:I ℕ}(e:Live R m T k 0 S){i a:ℕ}(d:Lg N m T i)(n:a∈S)(h:Uq N true S a i):a.testBit i=true:=by
 obtain⟨w,hw,hs⟩:=e.cov d.1 d.2.1 d.2.2.1 d.2.2.2
 have j:w=a:=by by_contra hne;have:=h.2 w hw hne;rw[br _ hs] at this;simp at this
 subst w;simp[b8,pos'] at hs;exact hs.1
lemma sq {k:ℕ}{S:I ℕ}(j:Live R m T k 0 S){i a:ℕ}(h:Lg N m T i)(e:a∈S)(d:Uq N true S a i):Uq N false S a i:=by
 have hp:=en j h e d;refine⟨?_,λ c hc hne=>?_⟩
 · have h1:=d.1;revert h1;simp[b8,hp]
 · have h2:=d.2 c hc hne;revert h2;simp[b8]
   cases c.testBit i<;>cases c.testBit (N+i)<;>simp
lemma i5 {a b k t c:ℕ}{d:J}{U:I ℕ}(e:a≠b)(z:Live R m T k t (insert (op d a b) U))(v:c∈insert a (insert b U))(n:c=a->a∉U)(u:c=b->b∉U)(h:Bad N m T (insert a (insert b U)) c) : Bad N m T (insert (op d a b) U) (if c=a∨c=b then op d a b else c):=by obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=h;have vi:=j6 (A4 rfl) z li v n u ui;have vj:=j6 (A4 rfl) z lj v n u uj;exact⟨i,j,li,lj,vi,vj,by rw[q9 e ui vi,pi],by rw[q9 e uj vj,pj]⟩
def fu (N m T:ℕ)(S:Finset ℕ)(a b:ℕ)(va vb:Bool):Prop := (∃ i1 i2,Lg N m T i1∧Lg N m T i2∧(∀ w∈S,w.testBit i1=w.testBit i2) ∧ Uq N true S a i1∧Uq N true S b i2∧a.testBit i1=va∧b.testBit i2=vb) ∨ (∃ j1 j2,Lg N m T j1∧Lg N m T j2∧(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) ∧ Uq N true S a j1∧Uq N true S b j2∧a.testBit (N+j1)=va∧b.testBit (N+j2)=vb)
lemma fu.symm {S:I ℕ}{a b:ℕ}{va vb:J}(h:fu N m T S a b va vb) : fu N m T S b a vb va:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · exact A4 ⟨i2,i1,l2,l1,λ w hw=>(r w hw).symm,u2,u1,p2,p1⟩
 · exact A5 ⟨j2,j1,l2,l1,λ w hw=>(r w hw).symm,u2,u1,p2,p1⟩
def ls (N m T:ℕ)(S:Finset ℕ)(a b:ℕ):Prop := fu N m T S a b true false∨fu N m T S a b false true ∨ (fu N m T S a b true true∧fu N m T S a b false false)
lemma ls.symm {S:I ℕ}{a b:ℕ}(h:ls N m T S a b):ls N m T S b a:=by
 rcases h with h|h|⟨h1,h2⟩
 · exact A5 (A4 h.symm)
 · exact A4 h.symm
 · exact A5 (A5 ⟨h1.symm,h2.symm⟩)
lemma ln {a b c j:ℕ}{d:J}{U:I ℕ}(e:a≠b)(h:Uq N true (insert a (insert b U)) c j)(k:Uq N true (insert (op d a b) U) (if c=a∨c=b then op d a b else c) j) : (if c=a∨c=b then op d a b else c).testBit (N+j)=c.testBit (N+j):=by
 have h1:=q9 e h k;have s1:=h.1;have s2:=k.1;revert h1 s1 s2;unfold b8;simp only[B4];generalize (if c=a∨c=b then op d a b else c)=c'
 cases c.testBit j<;>cases c.testBit (N+j)<;>cases c'.testBit j<;>cases c'.testBit (N+j)<;>simp
lemma ib {a b k t j n:ℕ}{d va vb:J}{U:I ℕ}(e:a≠b)(hl:Live R m T k t (insert (op d a b) U))(z:j∈insert a (insert b U))(h0:n∈insert a (insert b U))(h1:j=a->a∉U)(u:j=b->b∉U)(h2:n=a->a∉U)(v:n=b->b∉U)(h:fu N m T (insert a (insert b U)) j n va vb) : fu N m T (insert (op d a b) U) (if j=a∨j=b then op d a b else j) (if n=a∨n=b then op d a b else n) va vb:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · have v1:=j6 (A4 rfl) hl l1 z h1 u u1;have v2:=j6 (A4 rfl) hl l2 h0 h2 v u2;refine A4 ⟨i1,i2,l1,l2,?_,v1,v2,by rw[q9 e u1 v1,p1],by rw[q9 e u2 v2,p2]⟩;intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[c6,r a (by simp),r b (by simp)]
   · exact r w (by simp[hw])
 · have v1:=j6 (A4 rfl) hl l1 z h1 u u1;have v2:=j6 (A4 rfl) hl l2 h0 h2 v u2;refine A5 ⟨j1,j2,l1,l2,?_,v1,v2,by rw[ln e u1 v1,p1],by rw[ln e u2 v2,p2]⟩;intro w hw;simp at hw
   rcases hw with rfl|hw
   · simp only[c6,r a (by simp),r b (by simp)]
   · exact r w (by simp[hw])
lemma gk {a b k t z c2:ℕ}{d:J}{U:I ℕ}(n:a≠b)(hl:Live R m T k t (insert (op d a b) U))(u:z∈insert a (insert b U))(v:c2∈insert a (insert b U))(h1:z=a->a∉U)(e:z=b->b∉U)(h2:c2=a->a∉U)(j:c2=b->b∉U)(h:ls N m T (insert a (insert b U)) z c2) : ls N m T (insert (op d a b) U) (if z=a∨z=b then op d a b else z) (if c2=a∨c2=b then op d a b else c2):=by
 rcases h with h|h|⟨ha1,hb1⟩
 · exact A4 (ib n hl u v h1 e h2 j h)
 · exact A5 (A4 (ib n hl u v h1 e h2 j h))
 · exact A5 (A5 ⟨ib n hl u v h1 e h2 j ha1,ib n hl u v h1 e h2 j hb1⟩)
lemma r4 {a b k t:ℕ}{d va vb:J}{U:I ℕ}(e:a≠b)(n:Live R m T k t (insert (op d a b) U))(j:a∉U)(hb:b∉U)(h:fu N m T (insert a (insert b U)) a b va vb) : d=!vb∧d=!va:=by
 rcases h with ⟨i1,i2,l1,l2,r,u1,u2,p1,p2⟩|⟨j1,j2,l1,l2,r,u1,u2,p1,p2⟩
 · have v1:=(j6 (A4 rfl) n l1 (by simp) (λ_=>j) (λ_=>hb) u1).1;have v2:=(j6 (A4 rfl) n l2 (by simp) (λ_=>j) (λ_=>hb) u2).1;simp only[true_or,or_true,if_true] at v1 v2;have e1:=r a (by simp);have e2:=r b (by simp);have n1:=u1.2 b (by simp) (D3 e);have n2:=u2.2 a (by simp) e;have s1:=u1.1;have s2:=u2.1;revert e1 e2 n1 n2 s1 s2 v1 v2 p1 p2;unfold b8;simp only[c6,B4]
   cases d<;>cases va<;>cases vb<;>simp<;>grind
 · have v1:=(j6 (A4 rfl) n l1 (by simp) (λ_=>j) (λ_=>hb) u1).1;have v2:=(j6 (A4 rfl) n l2 (by simp) (λ_=>j) (λ_=>hb) u2).1;simp only[true_or,or_true,if_true] at v1 v2;have e1:=r a (by simp);have e2:=r b (by simp);have n1:=u1.2 b (by simp) (D3 e);have n2:=u2.2 a (by simp) e;have s1:=u1.1;have s2:=u2.1;revert e1 e2 n1 n2 s1 s2 v1 v2 p1 p2;unfold b8;simp only[c6,B4]
   cases d<;>cases va<;>cases vb<;>simp<;>grind
lemma sz {a b k t:ℕ}{d:J}{U:I ℕ}(e:a≠b)(n:Live R m T k t (insert (op d a b) U))(j:a∉U)(hb:b∉U)(h:ls N m T (insert a (insert b U)) a b):False:=by
 rcases h with h|h|⟨h1,h2⟩
 · have:=r4 e n j hb h;simp at this
 · have:=r4 e n j hb h;simp at this
 · have q1:=r4 e n j hb h1;have q2:=r4 e n j hb h2;simp_all
lemma r7 {u a c:ℕ}{U:I ℕ}(t:Live R m T u 0 (insert (a^^^m) U))(k:c∈insert a U)(hb:Bad N m T (insert a U) c):c=a∧a∈U:=by
 obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=hb
 by_cases h:c=a
 · subst c;refine⟨rfl,?_⟩;by_contra haU;have vi:=aw li haU k ui;rw[if_pos rfl] at vi;have d:=en t li (by simp) vi;rw[B6,pi,li.1] at d;simp at d
 · exfalso;have vj:=bg lj (λ e=>absurd e h) k uj;rw[if_neg h] at vj;have n:c∈U:=by simp at k;exact k.resolve_left h
   have d:=en t lj (by simp[n]) vj;rw[pj] at d;simp at d
lemma ah7 {k:ℕ}{S:I ℕ}(u:Live R m T k 1 S)(hm:a0 m T k 1 (C m (S:Set ℕ))) : ∃ (x:ℕ) (f:ℕ->ℕ),S.card+x=k∧(∀ a∈S,Bad N m T S a->f a< x) ∧ ∀ a∈S,∀ b∈S,a≠b->Bad N m T S a->Bad N m T S b->ls N m T S a b->f a≠f b:=by
 generalize ht:1=t at u hm
 induction u with
 | stop=>omega
 | @un k0 t0 a U u _ =>
  obtain rfl:t0=0:=by omega
  have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;have hf:a^^^m∉U:=λ h=>hu.fresh u hm (b7 _ _ (by simp[h]));have q5:=(hu.min u hm).size.1;rw[A1 hf] at q5
  by_cases ha:a∈U
  · have eS:insert a U=U:=B5 ha;refine⟨k0+1 - U.card,λ_=>0,by rw[eS];omega,λ c _ _=>by dsimp only;omega,?_⟩
    intro c1 h1 c2 h2 h12 hb1 hb2 _;have q1:=(r7 u h1 hb1).1;have q2:=(r7 u h2 hb2).1;exact absurd (q1.trans q2.symm) h12
  · refine⟨k0+1 - (U.card+1),λ_=>0,by rw[A1 ha];omega,?_,?_⟩
    · intro c hc hb;exact absurd (r7 u hc hb).2 ha
    · intro c1 h1 _ _ _ hb1 _ _;exact absurd (r7 u h1 hb1).2 ha
 | @bi k0 t0 d a b U hab hal u ih =>
  subst ht;have hu:Bi R d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have q0:op d a b∉insert a (insert b U):=λ h=>hu.fresh u hm (b7 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>q0 (by simp[h]);have h9:=hu.min u hm;obtain⟨x,f,hx,v,hc⟩:=ih rfl h9.2;rw[A1 hf] at hx;have mem:∀ {c:ℕ},c∈insert a (insert b U)->(if c=a∨c=b then op d a b else c)∈insert (op d a b) U:=λ h=>d9 h
  by_cases ha:a∈U
  · by_cases hb:b∈U
    · have eS:insert a (insert b U)=U:=by rw[B5 hb,B5 ha]
      refine⟨x+2,λ c=>if c=a then x+1 else if c=b then x else f c,by rw[eS];omega,?_,?_⟩
      · intro c hcS hbc;dsimp only
        by_cases q1:c=a
        · simp[q1]
        · by_cases q2:c=b
          · simp[q1,q2,D3 hab]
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
            · have q4:c2≠b:=λ e=>h12 (q3.trans e.symm);dsimp only;simp only[q1,q2,q3,q4,if_true,if_false];have n:=i5 hab u h2 (λ e=>absurd e q2) (λ e=>absurd e q4) hb2;simp only[q2,q4,or_self,if_false] at n;have:=v c2 (by rw[eS] at h2;simp[h2]) n;simp only[D3 hab,if_false];omega
            · by_cases q4:c2=b
              · dsimp only;simp only[q1,q2,q3,q4,if_true,if_false];have j:=i5 hab u h1 (λ e=>absurd e q1) (λ e=>absurd e q3) hb1;simp only[q1,q3,or_self,if_false] at j;have:=v c1 (by rw[eS] at h1;simp[h1]) j;simp only[D3 hab,if_false];omega
              · dsimp only;simp only[q1,q2,q3,q4,if_false];have j:=i5 hab u h1 (λ e=>absurd e q1) (λ e=>absurd e q3) hb1;have n:=i5 hab u h2 (λ e=>absurd e q2) (λ e=>absurd e q4) hb2;have z:=gk hab u h1 h2 (λ e=>absurd e q1) (λ e=>absurd e q3) (λ e=>absurd e q2) (λ e=>absurd e q4) hh;simp only[q1,q2,q3,q4,or_self,if_false] at j n z;exact hc c1 (by rw[eS] at h1;simp[h1]) c2 (by rw[eS] at h2;simp[h2]) h12 j n z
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
          · dsimp only;simp only[q1,q2,if_false,G0];have j:=i5 hab u h1 (λ e=>absurd e q1) (λ_=>hb) hb1;have n:=i5 hab u h2 (λ e=>absurd e q2) (λ_=>hb) hb2;have z:=gk hab u h1 h2 (λ e=>absurd e q1) (λ_=>hb) (λ e=>absurd e q2) (λ_=>hb) hh;simp only[q1,q2,G0] at j n z;refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ j n z;have h6:c1=b∨c1∈U:=by rw[eS] at h1;simpa using h1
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
        · simp only[h3,if_false,F3];have h8:=i5 hab u hcS (λ_=>ha) (λ e=>absurd e h3) hcb;have:=v _ (mem hcS) h8;simp only[h3,F3] at this;omega
      · intro c1 h1 c2 h2 h12 hb1 hb2 hh
        by_cases q1:c1=b
        · have q2:c2≠b:=λ e=>h12 (q1.trans e.symm);dsimp only;simp only[q1,q2,if_true,if_false,F3];have n:=i5 hab u h2 (λ_=>ha) (λ e=>absurd e q2) hb2;have:=v _ (mem h2) n;simp only[q2,F3] at this;omega
        · by_cases q2:c2=b
          · dsimp only;simp only[q1,q2,if_true,if_false,F3];have j:=i5 hab u h1 (λ_=>ha) (λ e=>absurd e q1) hb1;have:=v _ (mem h1) j;simp only[q1,F3] at this;omega
          · dsimp only;simp only[q1,q2,if_false,F3];have j:=i5 hab u h1 (λ_=>ha) (λ e=>absurd e q1) hb1;have n:=i5 hab u h2 (λ_=>ha) (λ e=>absurd e q2) hb2;have z:=gk hab u h1 h2 (λ_=>ha) (λ e=>absurd e q1) (λ_=>ha) (λ e=>absurd e q2) hh;simp only[q1,q2,F3] at j n z;refine hc _ (by simpa[q1] using mem h1) _ (by simpa[q2] using mem h2) ?_ j n z;have h6:c1=a∨c1∈U:=by rw[eS] at h1;simpa using h1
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
          have:ls N m T (insert a (insert b U)) a b:=by
           rcases h5 with ⟨rfl|rfl,rfl|rfl⟩
           · exact absurd rfl h12
           · exact hh
           · exact hh.symm
           · exact absurd rfl h12
          exact sz hab u ha hb this
        · exact hc _ (mem h1) _ (mem h2) (eh hf h1 h2 h12 h5)
           (i5 hab u h1 (λ_=>ha) (λ_=>hb) hb1)
           (i5 hab u h2 (λ_=>ha) (λ_=>hb) hb2)
           (gk hab u h1 h2 (λ_=>ha) (λ_=>hb) (λ_=>ha) (λ_=>hb) hh)
def k4 (N:ℕ)(p:Bool)(w i:ℕ):Bool := bif p then w.testBit i&&!w.testBit (N+i) else !w.testBit i&&w.testBit (N+i)
def ir (N:ℕ)(π:ℕ->Bool)(S:Finset ℕ)(a i:ℕ):Prop := k4 N (π a) a i=true∧∀ c∈S,c≠a->k4 N (π c) c i=false
lemma g9 {p:J}{w i:ℕ}(h:k4 N p w i=true):b8 N true w i=true:=by revert h;unfold k4 b8;cases p<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
lemma y9 {p:J}{w i:ℕ}(h:k4 N p w i=true):w.testBit i=p:=by revert h;unfold k4;cases p<;>cases w.testBit i<;>cases w.testBit (N+i)<;>simp
lemma lq {k t:ℕ}{S:I ℕ}(hl:Live R m T k t S)(hm:a0 m T k t (C m (S:Set ℕ)))(hc:S.card+t=k+1) : ∃ π:ℕ->J, (∀ i,Lg N m T i->∃ w∈S,k4 N (π w) w i=true) ∧ (∀ {i1 i2 j1 j2 a b:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 -> a∈S->b∈S->a≠b -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> ir N π S a i1->ir N π S b i2->ir N π S a j1->ir N π S b j2->False) ∧ (t=0->∀ w∈S,π w=true) ∧ (t=1->∀ {i1 i2 j1 j2 a b1 b2:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 -> a∈S->b1∈S->b2∈S->π a=true->π b1=false->π b2=false -> (∀ w∈S,w.testBit i1=w.testBit i2)->(∀ w∈S,w.testBit (N+j1)=w.testBit (N+j2)) -> ir N π S a i1->ir N π S b1 i2->ir N π S a j1->ir N π S b2 j2->False):=by
 induction hl with
 | stop =>
  refine⟨λ_=>true,λ i hi=>⟨T,by simp,by simp[k4,hi.2.2.1,hi.2.2.2]⟩,?_,λ_ _ _=>rfl,λ h=>by omega⟩
  intro _ _ _ _ a b _ _ _ _ ha hb hab;simp at ha hb;exact absurd (ha.trans hb.symm) hab
 | @un k t a U hl ih =>
  obtain⟨ha,hf,hc',h4⟩:=km hl hm (by omega);obtain⟨π',hcov',hrect',ht0',_⟩:=ih h4.2 hc';let π:ℕ->J:=λ c=>if c=a then !π' (a^^^m) else π' c
  have h5:∀ {i:ℕ},Lg N m T i->k4 N (!π' (a^^^m)) a i=k4 N (π' (a^^^m)) (a^^^m) i:=by
   intro i hi;unfold k4;simp only[B6,hi.1,hi.2.1]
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
  have j:∀ {c i:ℕ},Lg N m T i->c∈insert a U->ir N π (insert a U) c i ->
    ir N π' (insert (a^^^m) U) (if c=a then a^^^m else c) i:=by
   intro c i hi hcS hu
   by_cases h3:c=a
   · subst c;rw[if_pos rfl];refine⟨by have h1:=hu.1;simp only[π,if_pos rfl] at h1;rwa[<-h5 hi],λ x hx hne'=>?_⟩;simp only[A6] at hx;have h8:x∈U:=hx.resolve_left hne';have h9:x≠a:=λ e=>ha (e ▸ h8);have h2:=hu.2 x (by simp[h8]) h9;simpa only [π,if_neg h9] using h2
   · rw[if_neg h3];refine⟨by have h1:=hu.1;simpa only [π,if_neg h3] using h1,λ x hx hne'=>?_⟩;simp only[A6] at hx
     rcases hx with rfl|h8
     · have h2:=hu.2 a (by simp) (D3 h3);simp only[π,if_pos rfl] at h2;rwa[<-h5 hi]
     · have h9:x≠a:=λ e=>ha (e ▸ h8);have h2:=hu.2 x (by simp[h8]) hne';simpa only [π,if_neg h9] using h2
  have v:∀ {i1 i2 j1 j2 c1 c2:ℕ},Lg N m T i1->Lg N m T i2->Lg N m T j1->Lg N m T j2 ->
    c1∈insert a U->c2∈insert a U->c1≠c2 ->
    (∀ w∈insert a U,w.testBit i1=w.testBit i2)->(∀ w∈insert a U,w.testBit (N+j1)=w.testBit (N+j2)) ->
    ir N π (insert a U) c1 i1->ir N π (insert a U) c2 i2->ir N π (insert a U) c1 j1->ir N π (insert a U) c2 j2->False:=by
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
  obtain⟨hx,hy,hf,hc',h4⟩:=db hxy hal hl hm (by omega);obtain⟨π',hcov',hrect',ht0',ht1'⟩:=ih h4.2 hc';let π:ℕ->J:=λ c=>if c=x∨c=y then π' (op d x y) else π' c
  have n:∀ c,π c=π' (if c=x∨c=y then op d x y else c):=by intro c;dsimp only[π];split_ifs<;>rfl
  have j:∀ {c i:ℕ},Lg N m T i->c∈insert x (insert y U)->ir N π (insert x (insert y U)) c i ->
    ir N π' (insert (op d x y) U) (if c=x∨c=y then op d x y else c) i:=by
   intro c i hi hcS hu
   by_cases h0:c=x∨c=y
   · rw[if_pos h0]
     have hU:∀ w∈U,k4 N (π' w) w i=false:=by
      intro w hw;have h6:w≠x:=λ e=>hx (e ▸ hw);have h7:w≠y:=λ e=>hy (e ▸ hw);have b3:w≠c:=by rintro rfl;rcases h0 with rfl|rfl;exacts [hx hw,hy hw]
      have h2:=hu.2 w (by simp[hw]) b3;simpa only [π,h6,h7,or_self,if_false] using h2
     obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A6] at hw
     rcases hw with rfl|hw
     · refine⟨hs,λ z hz hne'=>?_⟩;simp only[A6] at hz;exact hU z (hz.resolve_left hne')
     · rw[hU w hw] at hs;simp at hs
   · rw[if_neg h0];push Not at h0;refine⟨by have h1:=hu.1;simpa only [π,h0.1,h0.2,or_self,if_false] using h1,λ w hw hne'=>?_⟩;simp only[A6] at hw
     rcases hw with rfl|hw
     · have a1:=hu.2 x (by simp) (D3 h0.1);have a3:=hu.2 y (by simp) (D3 h0.2);simp only[π,true_or,or_true,if_true] at a1 a3;revert a1 a3;unfold k4;simp only[c6]
       cases π' (op d x y)<;>cases d<;>cases x.testBit i<;>cases x.testBit (N+i) <;>
        cases y.testBit i<;>cases y.testBit (N+i)<;>simp
     · have h6:w≠x:=λ e=>hx (e ▸ hw);have h7:w≠y:=λ e=>hy (e ▸ hw);have h2:=hu.2 w (by simp[hw]) hne';simpa only [π,h6,h7,or_self,if_false] using h2
  refine⟨π,λ i hi=>?_,?_,?_,?_⟩
  · obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A6] at hw
    rcases hw with rfl|hw
    · by_cases a2:k4 N (π' (op d x y)) x i=true
      · exact⟨x,by simp,by simpa only [π,true_or,if_true] using a2⟩
      · refine⟨y,by simp,?_⟩;simp only[π,or_true,if_true];revert hs a2;unfold k4;simp only[c6]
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
      rw[q2] at v1 v2 v3 v4;have e1:=r1 c2 h2;have e2:=r2 c2 h2;have n1:=u1.2 c2 h2 (D3 h12);have n3:=u3.2 c2 h2 (D3 h12);have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;rw[q3] at s1 s3;rw[q4] at s2 s4 n1 n3;revert e1 e2 n1 n3 s1 s2 s3 s4 v1 v2 v3 v4;unfold k4;simp only[c6]
      cases π' (op d c1 c2)<;>cases d<;>simp<;>grind
    · refine hrect' l1 l2 l3 l4 (d9 h1) (d9 h2) (eh hf h1 h2 h12 u) ?_ ?_
       (j l1 h1 u1) (j l2 h2 u2) (j l3 h1 u3) (j l4 h2 u4)
      · intro w hw;simp at hw
        rcases hw with rfl|hw
        · simp only[c6,r1 x (by simp),r1 y (by simp)]
        · exact r1 w (by simp[hw])
      · intro w hw;simp at hw
        rcases hw with rfl|hw
        · simp only[c6,r2 x (by simp),r2 y (by simp)]
        · exact r2 w (by simp[hw])
  · intro q5 w hw;rw[n];exact ht0' q5 _ (d9 hw)
  · intro q8 i1 i2 j1 j2 c b1 b2 l1 l2 l3 l4 hcS hb1 hb2 hpc hpb1 hpb2 r1 r2 u1 u2 u3 u4
    refine ht1' q8 l1 l2 l3 l4 (d9 hcS) (d9 hb1) (d9 hb2)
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
lemma ds {k0:ℕ}{d:J}{x y:ℕ}{U:I ℕ}(h4:x≠y)(y2:Al R d x y)(h5:Live R m T k0 1 (insert (op d x y) U))(hm:a0 m T (k0+1) 1 (C m ((insert x (insert y U):I ℕ):Set ℕ)))(b0:x∈U)(q3:y∉U)(hc:(insert x (insert y U)).card+1=k0+1){w0 a b:ℕ}(w1:w0∈insert x (insert y U))(q7:Bad N m T (insert x (insert y U)) w0)(ha:a∈insert x (insert y U))(hb:b∈insert x (insert y U))(q4:a≠b)(a4:Ht N m T true (insert x (insert y U)) a b):False:=by
 have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨h4,U,rfl,rfl,y2⟩;have z1:op d x y∉insert x (insert y U):=λ h=>hu.fresh h5 hm (b7 _ _ (by simpa using h));have hf:op d x y∉U:=λ h=>z1 (by simp[h]);have eS:insert x (insert y U)=insert y U:=B5 (by simp[b0]);have h8:=hu.min h5 hm
 have u:(insert (op d x y) U).card+1=k0+1:=by rw[A1 hf];rw[eS,A1 q3] at hc;omega
 have hw0x:w0=x:=by by_contra hne;obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=i5 h4 h5 w1 (λ e=>absurd e hne) (λ_=>q3) q7;have t:=lp h5 h8.2 u li lj (d9 w1) ui uj;rw[pi,pj] at t;simp at t
 subst w0;obtain⟨π,hcov',hrect',-⟩:=lq h5 h8.2 u
 have h3:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) x i ->
   (π x=x.testBit i∧k4 N (π x) x i=true) ∨
   (π (op d x y)=x.testBit i∧k4 N (π (op d x y)) (op d x y) i=true):=by
  intro i hi uxi;obtain⟨w,hw,hs⟩:=hcov' i hi;simp only[A6] at hw
  rcases hw with rfl|hw
  · right;have g1:=g9 hs;have c3:=y9 hs;have t:=nm uxi.1 (uxi.2 y (by simp) (D3 h4)) g1;rw[c3] at t;exact⟨t,hs⟩
  · by_cases q0:w=x
    · subst w;left;exact⟨(y9 hs).symm,hs⟩
    · exfalso;have:=uxi.2 w (by simp[hw]) q0;rw[g9 hs] at this;simp at this
 have h6:π x≠π (op d x y):=by
  obtain⟨ip,ineg,lip,b1,uip,c1,pip,b2⟩:=q7;have h1:=h3 lip uip;rw[pip] at h1;have h2:=h3 b1 c1;rw[b2] at h2
  rcases h1 with ⟨p1,_⟩|⟨p1,_⟩<;>rcases h2 with ⟨p2,_⟩|⟨p2,_⟩<;>simp_all
 have h0:∀ {c:ℕ},c∈insert x (insert y U)->x≠c->Ht N m T true (insert x (insert y U)) x c->False:=by
  intro c hcS hxc hht';obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,p1,p2⟩:=hht'
  have u0:∀ {i:ℕ},Lg N m T i->Uq N true (insert x (insert y U)) x i ->
    ir N π (insert (op d x y) U) (if π x=x.testBit i then x else op d x y) i:=by
   intro i hi uxi
   have hU:∀ w∈U,w≠x->k4 N (π w) w i=false:=by intro w hw q0;by_contra n;rw[G2] at n;have:=uxi.2 w (by simp[hw]) q0;rw[g9 n] at this;simp at this
   have q5:π x≠x.testBit i->k4 N (π x) x i=false:=by intro k;by_contra n;rw[G2] at n;exact k (y9 n).symm
   have h9:π (op d x y)≠x.testBit i->k4 N (π (op d x y)) (op d x y) i=false:=by intro k;by_contra n;rw[G2] at n;have t:=nm uxi.1 (uxi.2 y (by simp) (D3 h4)) (g9 n);rw[y9 n] at t;exact k t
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
    ir N π (insert (op d x y) U) (if c=y then op d x y else c) i:=by
   intro i hi uci;have v:=j6 (A4 rfl) h5 hi hcS (λ e=>absurd e hxc.symm) (λ_=>q3) uci;simp only[hxc.symm,G0] at v;obtain⟨w,hw,hs⟩:=hcov' i hi
   have hweq:w=(if c=y then op d x y else c):=by by_contra k;have:=v.2 w hw k;rw[g9 hs] at this;simp at this
   subst w;refine⟨hs,λ z hz k=>?_⟩;by_contra n;rw[G2] at n;have:=v.2 z hz k;rw[g9 n] at this;simp at this
  have x0:=u0 l1 u1;have c2:=u0 l3 u3;rw[<-p1] at c2;have b3:=g2 l2 u2;have c0:=g2 l4 u4;let zx:=if π x=x.testBit i1 then x else op d x y;let zc:=if c=y then op d x y else c;have z3:zx∈insert (op d x y) U:=by dsimp only[zx];split_ifs<;>simp[b0]
  have z2:zc∈insert (op d x y) U:=by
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
    obtain⟨hzx',hcy⟩:=q6;subst c;have q8:ir N π (insert (op d x y) U) zx i1:=x0;have a1:ir N π (insert (op d x y) U) zx j1:=c2;rw[hzx'] at q8 a1;have v1:b8 N true (op d x y) i1=true:=g9 q8.1;have v3:b8 N true (op d x y) j1=true:=g9 a1.1;have v2:b8 N true (op d x y) i2=true:=g9 (by simp only[if_pos rfl] at b3;exact b3.1);have v4:b8 N true (op d x y) j2=true:=g9 (by simp only[if_pos rfl] at c0;exact c0.1);have e1:=r1 x (by simp);have e2:=r2 x (by simp);have x1:=r1 y (by simp);have x2:=r2 y (by simp);have n1:=u1.2 y (by simp) (D3 h4);have n3:=u3.2 y (by simp) (D3 h4);have n2:=u2.2 x (by simp) h4;have n4:=u4.2 x (by simp) h4;have s1:=u1.1;have s2:=u2.1;have s3:=u3.1;have s4:=u4.1;revert e1 e2 x1 x2 n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2;unfold b8;simp only[c6,B4]
    cases d<;>simp<;>grind
  · refine hrect' l1 l2 l3 l4 z3 z2 h7 ?_ ?_ x0 b3 c2 c0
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
   · have c4:=jj h4 (A4 rfl) h5 ha hb (λ e=>absurd e a2) (λ_=>q3) (λ e=>absurd e a3) (λ_=>q3) a4;simp only[a2,a3,G0] at c4;have y1:a=y∨a∈U:=by rw[eS] at ha;simpa using ha
     have z0:b=y∨b∈U:=by rw[eS] at hb;simpa using hb
     have k:(if a=y then op d x y else a)≠(if b=y then op d x y else b):=by
      split_ifs with p q q
      · exact absurd (p.trans q.symm) q4
      · intro e;exact hf (e ▸ z0.resolve_left q)
      · intro e;exact hf (e ▸ y1.resolve_left p)
      · exact q4
     obtain⟨i1,i2,j1,j2,l1,l2,l3,l4,r1,r2,u1,u2,u3,u4,_,_⟩:=c4;exact ah5 h5 h8.2 u l1 l2 l3 l4 (by simpa[a2] using d9 ha) (by simpa[a3] using d9 hb) k r1 r2 u1 u2 u3 u4
lemma ym {k:ℕ}{S:I ℕ}(hl:Live R m T k 1 S) : a0 m T k 1 (C m (S:Set ℕ))->S.card+1=k -> ∀ {w0 a b:ℕ},w0∈S->Bad N m T S w0 -> a∈S->b∈S->a≠b->Ht N m T true S a b->False:=by
 generalize ht:1=t at hl
 induction hl with
 | stop=>omega
 | @un k0 t0 x U hl _ =>
  obtain rfl:t0=0:=by omega
  intro hm hc w0 a b hw0 hbad ha hb hab hht;have hu:Un m x (insert x U) (insert (x^^^m) U):=⟨U,rfl,rfl⟩;have hf:x^^^m∉U:=λ h=>hu.fresh hl hm (b7 _ _ (by simp[h]));have j:x∈U:=(r7 hl hw0 hbad).2;have eS:insert x U=U:=B5 j;have h3:=hu.min hl hm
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
   · rw[if_neg h7];have v:=bg hi (λ e=>absurd e h7) hcS uci;rw[if_neg h7] at v;rw[eS] at hcS;exact sq hl hi (by simp[hcS]) v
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
  refine ah4 hl h3.2 h4 l1 l2 l3 l4 q1 q2 h0 ?_ ?_ v1 v2 v3 v4
  · intro w hw;simp at hw
    rcases hw with rfl|hw
    · simp[r1 x (by simp),l1.1,l2.1]
    · exact r1 w (by simp[hw])
  · intro w hw;simp at hw
    rcases hw with rfl|hw
    · simp[r2 x (by simp),l3.2.1,l4.2.1]
    · exact r2 w (by simp[hw])
 | @bi k0 t0 d x y U hxy hal hl ih =>
  subst ht;intro hm hc w0 a b hw0 hbad ha hb hab hht;have hu:Bi R d x y (insert x (insert y U)) (insert (op d x y) U):=⟨hxy,U,rfl,rfl,hal⟩;have q4:op d x y∉insert x (insert y U):=λ h=>hu.fresh hl hm (b7 _ _ (by simpa using h));have hf:op d x y∉U:=λ h=>q4 (by simp[h]);have h3:=hu.min hl hm
  by_cases j:x∈U
  · by_cases z:y∈U
    · have eS:insert x (insert y U)=U:=by rw[B5 z,B5 j]
      have q5:=h3.size.1;rw[A1 hf] at q5;rw[eS] at hc;omega
    · exact ds hxy hal hl hm j z hc hw0 hbad ha hb hab hht
  · by_cases z:y∈U
    · have h6:insert x (insert y U)=insert y (insert x U):=E4 _ _ _;rw[f8] at hl;rw[h6] at hm hc hw0 hbad ha hb hht;exact ds hxy.symm hal.symm hl hm z j hc hw0 hbad ha hb hab hht
    · have q3:(insert (op d x y) U).card+1=k0:=by
       rw[A1 (by simp[hxy,j]),A1 z] at hc;rw[A1 hf];omega
      by_cases h0:(a=x∨a=y)∧(b=x∨b=y)
      · have:Ht N m T true (insert x (insert y U)) x y:=by
         rcases h0 with ⟨rfl|rfl,rfl|rfl⟩
         · exact absurd rfl hab
         · exact hht
         · exact hht.symm
         · exact absurd rfl hab
        exact rb hxy (A4 rfl) hl j z this
      · exact ih rfl h3.2 q3 (d9 hw0) (i5 hxy hl hw0 (λ_=>j) (λ_=>z) hbad)
         (d9 ha) (d9 hb) (eh hf ha hb hab h0)
         (jj hxy (A4 rfl) hl ha hb (λ_=>j) (λ_=>z) (λ_=>j) (λ_=>z) hht)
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
def NN : Nat:=0x25e
def AA : Nat:=0x16eedffddffbbfbff5b7feffdb6ddddddd5b7757ff7ff7ff7ff777757757ffbffd6dfff6d7ffd5db5b76fffaeebadadbbffeb77756d7ffdddd75d5d500000000000000000000000000000000
def HX : Nat:=0x800400292000928002a24a48900051145252440014888a9280022228a2a2a00000000000000000000000000000000
def HY : Nat:=0x29112002200440400a4801002492222222a488a8008008008008888a88a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable section core
def tu (l s a b c r:Nat):W := (λ p=>(λ q=>(λ pq=>⟨s,a,b,c,r,p,q,Nat.xor p pq,Nat.xor q pq⟩) (Nat.land p q)) (Nat.land (Nat.shiftRight s NN) l)) (Nat.land s l)
def up (d:Bool)(w:W):Nat:=@Bool.rec (λ_=>Nat) w.sp0 (Nat.lor w.sp0 w.spN) d
def kl (d:Bool)(v:List W):Nat->Nat->Nat := @List.rec _ (λ_=>Nat->Nat->Nat) (λ_ b=>b) (λ w _ ih a b=>(λ u=>ih (Nat.lor a u) (Nat.lor b (Nat.land a u))) (up d w)) v
def es (d:Bool)(l:Nat)(v:List W):Nat:=Nat.xor l (kl d v 0 0)
def k7 (v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ_ _ ih=>Nat.succ ih) v
def ah8 (d:Bool)(v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ w _ ih=>Nat.lor (up d w) ih) v
def ak5 (v:List W):List Nat:=@List.rec _ (λ_=>List Nat) [] (λ w _ ih=>w.c :: ih) v
def st (n:Nat)(f:Nat->Bool):Bool:=@Nat.rec (λ_=>Bool) (f 0) (λ m _=>f m) (Nat.add n 1)
def sp (d:Bool)(l s:Nat):Nat := @Bool.rec (λ_=>Nat) ((λ x=>Nat.xor x (Nat.land x (Nat.shiftRight s NN))) (Nat.land s l)) (Nat.land (Nat.xor s (Nat.shiftRight s NN)) l) d
def cov (d:Bool)(l:Nat)(v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>Nat.lor (sp d l w.s) ih) v
def v5 (d:Bool)(l:Nat)(v:List W):Nat->Nat->Nat := @List.rec _ (λ_=>Nat->Nat->Nat) (λ_ b=>b) (λ w _ ih a b=>(λ u=>ih (Nat.lor a u) (Nat.lor b (Nat.land a u))) (sp d l w.s)) v
def lr (d:Bool)(l:Nat)(v:List W):Nat:=v5 d l v 0 0
def r9 (f e:Nat):Bool:=@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land (Nat.land f e) HY) 0)) false (Nat.beq (Nat.land (Nat.land f HX) e) 0)
def w6 (f:Nat)(m:List Nat):Bool:=(@List.rec _ (λ_=>Bool) (false) (λ e _ ih=>(@Bool.rec (λ_=>Bool) (ih) (true) (r9 f e))) (m))
def qu (d:Bool)(l o:Nat)(w:W):Nat:=Nat.add (Nat.land (sp d l w.s) o) AA
def fd (d:Bool)(l o:Nat)(w:W):Nat := (λ u=>@Bool.rec (λ_=>Nat) (Nat.add u AA) (@Bool.rec (λ_=>Nat) (Nat.add u AA) (qu true l o w) (Nat.beq u 0)) d) (Nat.land (sp false l w.s) o)
def vr (x y:List Nat):List Nat:=@List.rec _ (λ_=>List Nat) y (λ e _ ih=>e :: ih) x
def ac6 (m:List Nat):Bool:=@List.rec _ (λ_=>Bool) false (λ f t ih=>@Bool.rec (λ_=>Bool) ih true (w6 f t)) m
def qt (f:Nat)(m:List Nat):List Nat := @List.rec _ (λ_=>List Nat) [] (λ e _ ih=>@Bool.rec (λ_=>List Nat) ih (e :: ih) (r9 f e)) m
def am6 (m:List Nat):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (ac6 (qt f t))) t1) t) m
def yz (m:List Nat):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (am6 (qt f t))) t2) t1) t) m
def zd (m:List Nat):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ t3 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (yz (qt f t))) t3) t2) t1) t) m
def ac9 (m:List Nat):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ t3 _ => @List.rec _ (λ_=>Bool) false (λ_ t4 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (zd (qt f t))) t4) t3) t2) t1) t) m
def cq (xs:List Nat):Bool:=@List.rec _ (λ_=>Bool) true (λ_ _ _=>false) xs
def l7 (xs:List Nat):Bool:=@List.rec _ (λ_=>Bool) true (λ_ t _=>cq t) xs
def dx (xs:List Nat):Bool:=@List.rec _ (λ_=>Bool) true (λ_ t _=>l7 t) xs
def l9 (cs:List Cm):Bool->Bool := @List.rec _ (λ_=>Bool->Bool) (λ_=>true) (λ c _ ih s=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (ih true) (l7 c.b)) (ih true) (l7 c.a)) false s) (ih s) (cq c.b)) cs
def cr (k:List Cm->Nat)(f:Nat)(cs:List Cm):List Nat->List Nat->List Cm->Nat := @List.rec _ (λ_=>List Nat->List Nat->List Cm->Nat) (λ S O R=>k (⟨S,O⟩ :: R)) (λ c _ ih S O R=>@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (ih S O (c :: R)) (ih (vr c.a S) (vr c.b O) R) (w6 f c.b)) (@Bool.rec (λ_=>Nat) (ih (vr c.b S) (vr c.a O) R) 0 (w6 f c.b)) (w6 f c.a)) cs
def qg (m:List Nat):List Cm->Nat := @List.rec _ (λ_=>List Cm->Nat) (λ cs=>@Bool.rec (λ_=>Nat) 2 1 (l9 cs false)) (λ f _ ih cs=>cr ih f cs [f] [] []) m
def cx (d:Bool)(o:Nat)(v:List W):List Nat->Bool := @List.rec _ (λ_=>List Nat->Bool) (λ_=>false) (λ w _ ih m=>(λ u=>@Bool.rec (λ_=>Bool) ((λ f=>@Bool.rec (λ_=>Bool) (ih (f :: m)) true (w6 f m)) (Nat.add u AA)) (ih m) (Nat.beq u 0)) (Nat.land (up d w) o)) v
def p7 (d:Bool)(o:Nat)(v:List W):List Nat := @List.rec _ (λ_=>List Nat) [] (λ w _ ih=>(λ u0 => @Bool.rec (λ_=>List Nat) (Nat.add u0 AA :: ih) (@Bool.rec (λ_=>List Nat) ih ((λ u1=>@Bool.rec (λ_=>List Nat) (Nat.add u1 AA :: ih) ih (Nat.beq u1 0)) (Nat.land w.spN o)) d) (Nat.beq u0 0)) (Nat.land w.sp0 o)) v
def mkX (d:Bool)(_l o:Nat)(v:List W):List X := @List.rec _ (λ_=>List X) [] (λ w _ ih=>⟨w,w.s,w.p,w.q,Nat.land (up d w) o⟩ :: ih) v
def rm (x y:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w _ ih h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ej (x:Nat)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w _ ih h=>@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (ih h) (Nat.beq w.s x)) v
def kn (o:W)(v:List W):(List W->Bool)->Bool := @List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h [o]) (λ w t ih h=>@Bool.rec (λ_=>Bool) (ih (λ r=>h (w :: r))) (@Bool.rec (λ_=>Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def c7 (f:Nat->List W->Bool)(g:Nat)(mk:(List W->Bool)->Bool)(z:Nat):Bool := @Bool.rec (λ_=>Bool) false (st z (λ z=>mk (f z))) (Nat.beq (Nat.land z g) g)
def ae8 (f:Nat->List W->Bool)(g e n z x y a c':Nat)(oa oc:Bool)(r0:List W):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false ((λ za => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (c7 f g (ej a r0) (Nat.sub z y)) oa) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (c7 f g (λ h=>h r0) (Nat.sub za y)) (Nat.ble (Nat.succ (Nat.succ n)) e)) true (@Bool.rec (λ_=>Bool) false (c7 f g (ej a r0) (Nat.sub z y)) oa)) true (@Bool.rec (λ_=>Bool) false (ej c' r0 (f za)) oc)) (Nat.beq (Nat.land za g) g)) (Nat.sub z x)) (Nat.ble (Nat.succ n) e)) true (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (rm a c' r0 (f z)) oc) oa)
def w7 (nr:Nat)(f:Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := (λ w=>(λ z0=>(λ zb => @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) ((λ pq=>kn ⟨s,x,y,w,nr,p,q,Nat.xor p pq,Nat.xor q pq⟩ v (ae8 f g e n z0 a.c c.c a.s c.s oa oc)) (Nat.land p q)) false (Nat.beq s m)) false (Nat.beq s 0)) (Nat.beq (Nat.land zb g) g)) (@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub z0 a.c) c.c) (Nat.sub z0 a.c) oc) (@Bool.rec (λ_=>Nat) (Nat.sub z0 c.c) z0 oc) oa)) (Nat.sub (Nat.add z (Nat.land a.c c.c)) w)) (Nat.lor x y)
def mid (f:Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := w7 0 f m g e n z v a c oa oc s p q x y
def oaF (u s':Nat):Bool:=@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land u s') u) true (Nat.beq u 0)
def oaT (u q':Nat):Bool:=@Bool.rec (λ_=>Bool) (Nat.beq (Nat.land u q') 0) true (Nat.beq u 0)
def f0 (h:W->W->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (h a c true true s p q x y) oc) oa
def f1 (h:W->W->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (h a c false true s p q x y) oc) (h a c true oc s p q x y) oa
def f2 (h:W->W->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool:=h a c oa oc s p q x y
def n7 (h:W->W->Bool->Bool->Nat->Nat->Nat->Nat->Nat->Bool)(a c:X):Bool := X.rec (motive:=λ_=>Bool) (λ a s p q u=>X.rec (motive:=λ_=>Bool) (λ c s' p' q' u'=>(@Bool.rec (λ_=>Bool) (h a c (oaT u q') (oaT u' q) (Nat.lor s s') (Nat.lor p p') (Nat.lor q q') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (oaF u p') (oaF u' p) (Nat.land s s') (Nat.land p p') (Nat.land q q') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def m5 (p:X->Bool)(xs:List X):Bool:=(@List.rec _ (λ_=>Bool) (false) (λ c _ jh=>(@Bool.rec (λ_=>Bool) (jh) (true) (p c))) (xs))
def rl (h:X->X->Bool)(xs:List X):Bool := (@List.rec _ (λ_=>Bool) (false) (λ a r ih=>(@Bool.rec (λ_=>Bool) (ih) (true) (m5 (h a) r))) (xs))
def jw (q:Nat)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih (m5 (λ c=>@Bool.rec (λ_=>Bool) (h a c) false (Nat.beq c.s q)) xs) (Nat.beq a.s q)) xs
def jx (q q':Nat)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih (@List.rec _ (λ_=>Bool) false (λ c _ jh=>@Bool.rec (λ_=>Bool) jh (h a c) (Nat.beq c.s q')) xs) (Nat.beq a.s q)) xs
def fs (xs:List X):List X:=@List.rec _ (λ_=>List X) [] (λ a _ ih=>@Bool.rec (λ_=>List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def ak7 (h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>List X->Bool) (λ_=>false) (λ a r ih zs=>@Bool.rec (λ_=>Bool) (ih (a :: zs)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih zs) true (m5 (h a) zs)) true (m5 (h a) r)) (Nat.beq a.w.r 0)) xs []
def be (h:X->X->Bool)(xs:List X):Bool:=rl h (fs xs)
def ri (f:Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v r:List W):Bool := (@List.rec _ (λ_=>Bool) (false) (λ a _ ih=>(@Bool.rec (λ_=>Bool) (ih) (true) ((@Bool.rec (λ_=>Bool) ((st (Nat.xor a.s m) (λ s=>(st (Nat.sub z a.c) (λ z=>kn ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v=>(@Bool.rec (λ_=>Bool) ((@Bool.rec (λ_=>Bool) (false) (c7 (f s) g (λ h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((@Bool.rec (λ_=>Bool) (false) (c7 (f s) g (ej a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def ba (l:Nat)(v:List W):Nat->Nat->(Nat->Nat->Bool)->Bool := @List.rec _ (λ_=>Nat->Nat->(Nat->Nat->Bool)->Bool) (λ a b k=>k a (Nat.xor l b)) (λ w _ ih a b k=>ih (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k) v
def aj (f:Nat->Nat->List W->Bool)(l m g e n z q miss o0:Nat)(v r:List W):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false ((λ okRm=>(λ okKp => @Bool.rec (λ_=>Bool) false (st (Nat.xor a.s m) (λ s=>st (Nat.sub z a.c) (λ z1 => kn ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v' => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (c7 (f s) g (λ h=>h v') (Nat.sub z1 a.c)) okKp) true (@Bool.rec (λ_=>Bool) false (c7 (f s) g (ej a.s v') z1) okRm))))) (@Bool.rec (λ_=>Bool) okKp true okRm)) (Nat.ble (Nat.succ n) e)) (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))) (Nat.beq (Nat.land a.spN miss) miss)) false (Nat.beq (Nat.succ a.s) q))) r
def rj (f:Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v:List W):Bool := ba l v 0 0 (λ c0 o0=>aj f l m g e n z q (Nat.xor l c0) o0 v v)
def pos (t:Nat):Bool:=match t with|0=>false|_+1=>true
def c9 (d:Bool)(l:Nat)(v:List W):Nat:=Nat.xor l (lr d l v)
def node (f:Nat->List W->Bool)(d:Bool)(l m g e n z:Nat)(v:List W)(go:(X->X->Bool)->List X->Bool):Bool := (λ h=>(λ xs=>@Bool.rec (λ_=>Bool) (go (n7 (f0 h)) xs) (@Bool.rec (λ_=>Bool) (go (n7 (f1 h)) xs) (go (n7 (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e)) (mkX d l (es d l v) v)) (mid f m g e (Nat.pred n) z v)
def frz (v:List W):List W := @List.rec _ (λ_=>List W) [] (λ w _ ih=>⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN⟩ :: ih) v
def m8 (v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>@Bool.rec (λ_=>Nat) ih (@Bool.rec (λ_=>Nat) w.s ih (Nat.ble w.s ih)) (Nat.beq w.r 0)) v
def xl (thr:Nat)(f:Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) (mid f m g e n z v a c oa oc s p q x y) false (Nat.ble s thr)
def ju (thr:Nat)(f:Nat->List W->Bool)(d:Bool)(l m g e n z:Nat)(v:List W)(go:(X->X->Bool)->List X->Bool):Bool := (λ h=>(λ xs=>@Bool.rec (λ_=>Bool) (go (n7 (f0 h)) xs) (@Bool.rec (λ_=>Bool) (go (n7 (f1 h)) xs) (go (n7 (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e)) (mkX d l (es d l v) v)) (xl thr f m g e (Nat.pred n) z v)
def prd (t:Nat)(h:Nat->Bool):Bool:=match t with|0=>false|n+1=>h n
def cv (d:Bool)(l:Nat)(v:List W)(b:Bool):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false b (Nat.beq (cov d l v) l)) b d
def k6 (l o:Nat)(w:W):Bool := (λ u=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land u w.s) u)) false (Nat.beq (Nat.land u w.s) 0)) (Nat.land (sp true l w.s) o)
def r8 (l o:Nat)(v:List W):Bool := @List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (k6 l o w)) v
def l0 (l o:Nat)(v:List W):Bool->Bool := @List.rec _ (λ_=>Bool->Bool) (λ_=>false) (λ w _ ih seen=>@Bool.rec (λ_=>Bool) (ih seen) (@Bool.rec (λ_=>Bool) (ih true) true seen) (k6 l o w)) v
def g3 (d:Bool)(l e:Nat)(v:List W):Bool:=@Bool.rec (λ_=>Bool) false (Nat.beq (ah8 d v) l) (Nat.ble (k7 v) e)
def d7 (a b:BV):Bool := @Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land a.g0y b.g0y) 0)) (Nat.beq (Nat.land a.g0x b.g0x) 0)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land a.g0y b.g0y) 0)) (Nat.beq (Nat.land a.g0x b.g0x) 0)) false (Nat.beq (Nat.land a.g1y b.g1y) 0)) (Nat.beq (Nat.land a.g1x b.g1x) 0)) (Nat.beq (Nat.land a.g0y b.g1y) 0)) (Nat.beq (Nat.land a.g0x b.g1x) 0)) (Nat.beq (Nat.land a.g1y b.g0y) 0)) (Nat.beq (Nat.land a.g1x b.g0x) 0)
def u7 (f:BV)(m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ e _ ih=>@Bool.rec (λ_=>Bool) ih true (d7 f e)) m
def it (m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih=>@Bool.rec (λ_=>Bool) ih true (u7 f t)) m
def la (f:BV)(m:List BV):List BV := @List.rec _ (λ_=>List BV) [] (λ e _ ih=>@Bool.rec (λ_=>List BV) ih (e :: ih) (d7 f e)) m
def ag4 (m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (it (la f t))) t1) t) m
def qj (m:List BV):Bool := @List.rec _ (λ_=>Bool) false (λ f t ih => @List.rec _ (λ_=>Bool) false (λ_ t1 _ => @List.rec _ (λ_=>Bool) false (λ_ t2 _ => @List.rec _ (λ_=>Bool) false (λ_ _ _=>@Bool.rec (λ_=>Bool) ih true (ag4 (la f t))) t2) t1) t) m
def cg (x y:List BV):List BV := @List.rec _ (λ_=>List BV) y (λ e _ ih=>e :: ih) x
def jn (k:List CmB->Bool)(f:BV)(cs:List CmB):List BV->List BV->List CmB->Bool := @List.rec _ (λ_=>List BV->List BV->List CmB->Bool) (λ S O R=>k (⟨S,O⟩ :: R)) (λ c _ ih S O R=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih S O (c :: R)) (ih (cg c.a S) (cg c.b O) R) (u7 f c.b)) (@Bool.rec (λ_=>Bool) (ih (cg c.b S) (cg c.a O) R) false (u7 f c.b)) (u7 f c.a)) cs
def sv (m:List BV):List CmB->Bool := @List.rec _ (λ_=>List CmB->Bool) (λ_=>true) (λ f _ ih cs=>jn ih f cs [f] [] []) m
def f3 (o:Nat)(v:List W):Nat->Bool := @List.rec _ (λ_=>Nat->Bool) (λ k=>Nat.beq k 0) (λ w _ ih k=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (Nat.pred k)) true (Nat.beq k 1)) (ih k) (Nat.beq (Nat.land w.spN o) 0)) (ih k) (Nat.beq (Nat.land w.sp0 o) 0)) v
def aa7 (o:Nat)(w:W):BV := (λ fp fn=>⟨Nat.land fp HX,Nat.land fn HY,Nat.land fn HX,Nat.land fp HY⟩) (Nat.add (Nat.land w.sp0 o) AA) (Nat.add (Nat.land w.spN o) AA)
def g0 (o:Nat)(v:List W):List BV := @List.rec _ (λ_=>List BV) [] (λ w _ ih=>(λ u0=>@Bool.rec (λ_=>List BV) ((λ u1=>@Bool.rec (λ_=>List BV) ((λ fp fn=>⟨Nat.land fp HX,Nat.land fn HY,Nat.land fn HX,Nat.land fp HY⟩ :: ih) (Nat.add u0 AA) (Nat.add u1 AA)) ih (Nat.beq u1 0)) (Nat.land w.spN o)) ih (Nat.beq u0 0)) (Nat.land w.sp0 o)) v
def wb (a b:HF):Bool := @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) true false (Nat.beq (Nat.land a.y b.y) 0)) false (Nat.beq (Nat.land a.x b.x) 0)
def x9 (f:HF)(m:List HF):Bool := @List.rec _ (λ_=>Bool) false (λ e _ ih=>@Bool.rec (λ_=>Bool) ih true (wb f e)) m
def n5 (f:Nat):HF:=⟨Nat.land f HX,Nat.land f HY⟩
def ce (o:Nat)(v:List W):List HF->Bool := @List.rec _ (λ_=>List HF->Bool) (λ_=>false) (λ w _ ih m => (λ u0=>(λ u1 => @Bool.rec (λ_=>Bool) ((λ f0=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) ((λ f1=>@Bool.rec (λ_=>Bool) (ih (f1 :: f0 :: m)) true (x9 f1 m)) (n5 (Nat.add u1 AA))) (ih (f0 :: m)) (Nat.beq u1 0)) true (x9 f0 m)) (n5 (Nat.add u0 AA))) (@Bool.rec (λ_=>Bool) ((λ f1=>@Bool.rec (λ_=>Bool) (ih (f1 :: m)) true (x9 f1 m)) (n5 (Nat.add u1 AA))) (ih m) (Nat.beq u1 0)) (Nat.beq u0 0)) (Nat.land w.spN o)) (Nat.land w.sp0 o)) v
def yr (xs:List Nat):Nat->Nat->Nat := @List.rec _ (λ_=>Nat->Nat->Nat) (λ_ b=>b) (λ x _ ih a b=>ih (Nat.lor a x) (Nat.lor b (Nat.land a x))) xs
def zf (xs:List Nat):Nat:=@List.rec _ (λ_=>Nat) 0 (λ x _ ih=>Nat.lor x ih) xs
def xy (v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ w _ ih=>Nat.add w.c ih) v
def r0S (o:Nat)(v:List W):Option (List W) := @List.rec _ (λ_=>Option (List W)) (some []) (λ w _ ih=>Option.rec (motive:=λ_=>Option (List W)) none (λ r=>(λ u=>@Bool.rec (λ_=>Option (List W)) (@Bool.rec (λ_=>Option (List W)) none (some ({w with c:=w.sp0} :: r)) (Nat.beq (Nat.land u w.spN) 0)) (@Bool.rec (λ_=>Option (List W)) (some ({w with c:=w.spN} :: r)) (some (w :: r)) (Nat.beq (Nat.land u w.spN) 0)) (Nat.beq (Nat.land u w.sp0) 0)) (Nat.land w.c o)) ih) v
def rv (o:Nat)(v:List W):List Nat->Bool := @List.rec _ (λ_=>List Nat->Bool) (λ_=>false) (λ w _ ih m=>(λ u=>@Bool.rec (λ_=>Bool) ((λ f=>@Bool.rec (λ_=>Bool) (ih (f :: m)) true (w6 f m)) (Nat.add u AA)) (ih m) (Nat.beq u 0)) (Nat.land w.c o)) v
def tx (o:Nat)(v:List W):Nat := @List.rec _ (λ_=>Nat) 0 (λ w _ ih=>@Bool.rec (λ_=>Nat) (Nat.lor (Nat.land w.c o) ih) ih (Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0)) v
def ak6 (o:Nat)(v:List W):Bool := (λ u=>@Bool.rec (λ_=>Bool) (@List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (!Nat.beq (Nat.land (Nat.land w.c o) w.sp0) 0&&r9 (Nat.add u AA) (Nat.add (Nat.land w.c o) AA))) v) false (Nat.beq u 0)) (tx o v)
def r0F (l t:Nat)(v:List W)(last:Bool)(k:List W->Bool):Bool := (λ xs=>(λ o=>@Bool.rec (λ_=>Bool) true (Option.rec (motive:=λ_=>Bool) true (λ v'=>@Bool.rec (λ_=>Bool) (k v') (rv o v []||(Nat.beq t 1&&ak6 o v)) (last||Nat.beq (xy v') (xy v))) (r0S o v)) (Nat.beq (zf xs) l)) (Nat.xor l (yr xs 0 0))) (ak5 v)
def r0G (l t fuel:Nat)(v:List W):Bool := @Nat.rec (λ_=>List W->Bool) (λ v=>r0F l t v true (λ_=>false)) (λ_ ih v=>r0F l t v false ih) fuel v
def rc (v:List W):List W:=@List.rec _ (λ_=>List W) [] (λ w _ ih=>{w with c:=Nat.lor w.sp0 w.spN} :: ih) v
lemma we (v:Y W):rc v=v.map (λ w=>{w with c:=Nat.lor w.sp0 w.spN}):=by
 induction v with
 | nil=>rfl
 | cons _ _ ih=>change _ :: rc _=_;rw[ih];rfl
def kj (d:Bool)(o:Nat)(v:List W)(F:Nat->Bool):Bool := (λ m=>@Bool.rec (λ_=>Bool) ((λ r=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 1) (@Bool.rec (λ_=>Bool) (F 0) (F 1) (d&&f3 o v 2)) (Nat.beq r 1)) false (Nat.beq r 0)) (qg m [])) (@Bool.rec (λ_=>Bool) (F 0) (F 1) (d&&f3 o v 2)) (dx m)) (p7 d o v)
def aq7 (t l e:Nat)(v:List W)(F:Nat->Bool):Bool := (λ d=>(λ n=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (ac9 (p7 d (es d l v) v))) (Nat.ble 6 n)) (Nat.beq (Nat.succ (Nat.succ (Nat.succ (Nat.succ n)))) e)) (@Bool.rec (λ_=>Bool) (F 0) ((λ o=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (zd (p7 d o v))) (Nat.ble 5 n)) false (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (qj (g0 o v)) (f3 o v 4)) (Nat.beq t 1))) (es d l v)) (Nat.ble 4 n)) (Nat.beq (Nat.succ (Nat.succ (Nat.succ n))) e)) (@Bool.rec (λ_=>Bool) (F 0) ((λ o=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) (@Bool.rec (λ_=>Bool) (F 0) false (yz (p7 d o v))) (Nat.ble 4 n)) false (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) true false (sv (g0 o v) [])) (f3 o v 3)) (Nat.beq t 1))) (es d l v)) (Nat.ble 3 n)) (Nat.beq (Nat.succ (Nat.succ n)) e)) ((λ o=>@Bool.rec (λ_=>Bool) (kj d o v F) ((λ bs=>@List.rec _ (λ_=>Bool) (kj true o v F) (λ_ t1 _=>@List.rec _ (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) false (ce o v [])) (λ_ _ _=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 1) false (ce o v [])) false (it bs)) t1) bs) (g0 o v)) (Nat.beq t 1)) (es d l v)) (Nat.beq (Nat.succ n) e)) ((λ o=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (F 0) false (cx d o v [])) (@Bool.rec (λ_=>Bool) (F 0) false (f3 o v 1||r0G l t 4 (rc v))) d) (es d l v)) (Nat.beq n e)) (k7 v)) (pos t)
def gi (t l e:Nat)(v:List W)(F:Nat->Bool):Bool := @Bool.rec (λ_=>Bool) false (aq7 t l e v F) (g3 (pos t) l e v)
def bz (d:Bool)(l:Nat)(f:Nat->Nat->List W->Bool)(m g e n z q:Nat)(v:List W):Bool := @Bool.rec (λ_=>Bool) (rj f l m g e n z q v) (ri (λ q z v=>cv true l v (f q z v)) l m g e n z q v v) d
def mv (F:Nat->Nat->Nat->List W->Bool)(l m g k t z:Nat)(v:List W)(y:Nat):Bool := (λ n=>@Bool.rec (λ_=>Bool) (prd t (λ s=>(λ v'=>bz (pos s) l (λ q z v=>gi s l (Nat.sub k s) v (λ y => @Bool.rec (λ_=>Bool) (prd s (λ s=>bz (pos s) l (λ q' z v=>gi s l (Nat.sub (Nat.sub k 1) s) v (λ y => node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (jx q q'))) m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v)) true (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (jw q)))) m g (Nat.sub (Nat.sub k s) y) n z 0 v') (frz v))) true (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v ak7)) v.length
def look (l m g:Nat)(fuel:Nat):Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->List W->Bool) (λ k t _ v=>g3 (pos t) l (k+1 - t) v) (λ_ ih k t z v=>@Bool.rec (λ_=>Bool) (gi t l (Nat.sub (Nat.succ k) t) v (λ y=>mv ih l m g k t z v y)) (g3 (pos t) l (k+1 - t) v) (Nat.ble v.length 1)) fuel
def look1 (l m g K:Nat)(fuel:Nat):Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->List W->Bool) (λ k t _ v=>g3 (pos t) l (k+1 - t) v) (λ_ ih k t z v=>@Bool.rec (λ_=>Bool) (gi t l (Nat.sub (Nat.succ k) t) v (λ y => @Bool.rec (λ_=>Bool) (mv (look l m g K) l m g k t z v y) true (ju (m8 v) (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v be))) (g3 (pos t) l (k+1 - t) v) (Nat.ble v.length 1)) fuel
end core
lemma bR (c e t:J):(@Bool.rec (λ_=>J) e t c:J)=bif c then t else e:=by cases c<;>rfl
lemma p9 (v:Y W):k7 v=v.length:=by
 induction v with
 | nil=>rfl
 | cons _ _ ih=>change Nat.succ (k7 _)=_;rw[ih];rfl
lemma ae9 (v:Y W):ak5 v=v.map W.c:=by
 induction v with
 | nil=>rfl
 | cons _ _ ih=>change _ :: ak5 _=_;rw[ih];rfl
lemma l6 (n:ℕ)(f:ℕ->J):st n f=f n:=rfl
lemma nl (a b:ℕ):Nat.land a b=a&&&b:=rfl
lemma no (a b:ℕ):Nat.lor a b=a|||b:=rfl
lemma nx (a b:ℕ):Nat.xor a b=a^^^b:=rfl
lemma nsr (a b:ℕ):Nat.shiftRight a b=a >>> b:=rfl
lemma c8 (d:J)(l s i:ℕ):(sp d l s).testBit i=(l.testBit i&&b8 NN d s i):=by
 cases d<;>simp[sp,b8,nl,nx,nsr,D7] <;>
  cases l.testBit i<;>cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma m9 (d:J)(l i:ℕ)(v:Y W):(cov d l v).testBit i=true ↔ ∃ w∈v,(sp d l w.s).testBit i=true:=by
 induction v with
 | nil=>simp[cov]
 | cons w v ih =>change(Nat.lor (sp d l w.s) (cov d l v)).testBit i=true ↔ _;simp[no,ih]
lemma sn (d:J)(l i:ℕ)(v:Y W) : ∀ a b,(v5 d l v a b).testBit i=false -> b.testBit i=false ∧ (∀ w∈v,¬ (a.testBit i=true∧(sp d l w.s).testBit i=true)) ∧ v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)):=by
 induction v with
 | nil=>intro a b h;exact⟨h,by simp,by simp⟩
 | cons w v ih =>
  intro a b h;change(v5 d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)))).testBit i=false at h;obtain⟨hb,ha,hp⟩:=ih _ _ h;simp only[no,nl,C6,A2,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at hb;refine⟨hb.1,?_,D5.2 ⟨λ w' hw' ⟨h1,h2⟩=>?_,hp⟩⟩
  · intro x hx ⟨hax,hsx⟩;simp only[A8] at hx
    rcases hx with rfl|hx
    · rcases hb.2 with h1|h1<;>simp_all
    · exact ha x hx ⟨by simp[no,hax],hsx⟩
  · exact ha w' hw' ⟨by simp[no,h1],h2⟩
lemma yc (d:J)(l i:ℕ)(v:Y W)(h:(lr d l v).testBit i=false) : v.Pairwise (λ w w'=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
 (sn d l i v 0 0 h).2.2
def aq (v:List W)(S:Finset ℕ):Prop:=(v.map W.s).Nodup∧(v.map W.s).toFinset=S
lemma aq.mem {v:Y W}{S:I ℕ}(h:aq v S){x:ℕ}:x∈S ↔ ∃ w∈v,w.s=x:=by rw[<-h.2];simp
lemma aq.inj {v:Y W}{S:I ℕ}(h:aq v S){w j:W}(k:w∈v)(d:j∈v)(e:w.s=j.s):w=j :=
 List.inj_on_of_nodup_map h.1 k d e
lemma aq.card {v:Y W}{S:I ℕ}(h:aq v S):S.card=v.length:=by rw[<-h.2,List.toFinset_card_of_nodup h.1,G5]
lemma z6 {d:J}{l i:ℕ}{v:Y W}{S:I ℕ}(h:aq v S){w:W}(k:w∈v)(j:(Nat.land (sp d l w.s) (c9 d l v)).testBit i=true):l.testBit i=true∧Uq NN d S w.s i:=by
 simp only[nl,c9,nx,A2,B6,B1,c8] at j;obtain⟨⟨hl,hs⟩,ht⟩:=j;have ht:(lr d l v).testBit i=false:=by simpa[hl] using ht
 refine⟨hl,hs,λ c hc hne=>?_⟩;obtain⟨w',hw',rfl⟩:=h.mem.1 hc;have hp:=yc d l i v ht
 haveI:Std.Symm (λ w w':W=>¬ ((sp d l w.s).testBit i=true∧(sp d l w'.s).testBit i=true)) :=
  ⟨λ a b h h'=>h h'.symm⟩
 have:=hp.forall k hw' (λ e=>hne (by rw[e]));simp only[c8,hl,hs,H6,true_and] at this;simpa using this
lemma lc {r:Y W}{S:I ℕ}{d:J}{l:ℕ}(n:aq r S){w:W}(t:w∈r) : ∃ u p,fd d l (c9 d l r) w=u+AA ∧ (∀ i,u.testBit i=true->l.testBit i=true∧Uq NN d S w.s i∧w.s.testBit i=p):=by
 cases d
 · refine⟨Nat.land (sp false l w.s) (c9 false l r),true,rfl,λ i hi=>?_⟩;obtain⟨q1,q2⟩:=z6 n t (d:=false) hi;refine⟨q1,q2,?_⟩;simp only[nl,A2,c8,B1] at hi;have hs:=hi.1.2;revert hs;simp only[b8,cond_false];cases w.s.testBit i<;>simp
 · change ∃ u p,(@Bool.rec (λ_=>ℕ) (qu false l (c9 true l r) w) (qu true l (c9 true l r) w)
      (Nat.beq (Nat.land (sp false l w.s) (c9 true l r)) 0):ℕ)=u+AA∧_
   cases h0:Nat.beq (Nat.land (sp false l w.s) (c9 true l r)) 0
   · refine⟨Nat.land (sp false l w.s) (c9 true l r),true,rfl,λ i hi=>?_⟩;have e:=hi;simp only[nl,A2,c8,B1] at e
     obtain⟨q1,q2⟩:=z6 n t (d:=true) (by
      simp only[nl,A2,c8,B1]
      exact⟨⟨e.1.1,br _ e.1.2⟩,e.2⟩)
     refine⟨q1,q2,?_⟩;have hs:=e.1.2;revert hs;simp only[b8,cond_false];cases w.s.testBit i<;>simp
   · refine⟨Nat.land (sp true l w.s) (c9 true l r),false,rfl,λ i hi=>?_⟩;obtain⟨q1,q2⟩:=z6 n t (d:=true) hi;refine⟨q1,q2,?_⟩;have hz:Nat.land (sp false l w.s) (c9 true l r)=0:=A3 h0;by_contra hwt;have k:w.s.testBit i=true:=by cases h:w.s.testBit i<;>simp_all
     have e:=hi;simp only[nl,A2,c8,B1] at e
     have j:(Nat.land (sp false l w.s) (c9 true l r)).testBit i=true:=by simp only[nl,A2,c8,B1];refine⟨⟨e.1.1,?_⟩,e.2⟩;have hs:=e.1.2;revert hs;simp only[b8,cond_true,cond_false,k];cases w.s.testBit (NN+i)<;>simp
     rw[hz] at j;simp at j
def sb : List (ℕ × ℕ):=[(127,129),(129,131),(131,133),(133,137),(137,139),(139,141),(141,145),(145,147),(147,151),(151,153),(153,157),(157,161),(161,165),(165,179),(179,181),(181,184),(184,187),(187,189),(189,191),(191,195),(195,199),(199,203),(203,206),(206,208),(208,222),(222,226),(226,229),(229,232),(232,234),(234,237),(237,240),(240,242),(242,246),(246,248),(248,252),(252,256),(256,258),(258,272),(272,275),(275,279),(279,282),(282,285),(285,287),(287,290),(290,293),(293,297),(297,299),(299,301),(301,315),(315,317),(317,320),(320,323),(323,337),(337,340),(340,343),(343,345),(345,358),(358,371)]
def sc : List (ℕ × ℕ):=[(371,373),(373,375),(375,379),(379,383),(383,385),(385,387),(387,391),(391,395),(395,399),(399,403),(403,415),(415,427),(427,439),(439,451),(451,453),(453,455),(455,459),(459,463),(463,466),(466,469),(469,471),(471,473),(473,477),(477,481),(481,485),(485,489),(489,493),(493,497),(497,500),(500,503),(503,506),(506,509),(509,520),(520,531),(531,534),(534,537),(537,539),(539,550),(550,558),(558,562),(562,573),(573,577),(577,589),(589,592),(592,596),(596,600),(600,603),(603,605)]
def wl (s:ℕ × ℕ):Bool:=decide (s.1< s.2)&&decide (AA % 2 ^ s.2+2 ^ (s.1+1)=2 ^ s.2+AA % 2 ^ s.1) && !AA.testBit s.1&&!AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s8 : sb.all wl=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s9 : sc.all wl=true:=by decide +kernel
def iv (L:List (ℕ × ℕ)):ℕ:=L.foldr (λ s x=>2 ^ s.2|||x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ag2 : HX=iv sb:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ag3 : HY=iv sc:=by decide +kernel
lemma ab {L:Y (ℕ × ℕ)}{h:ℕ}(d:(iv L).testBit h=true):∃ s∈L,s.2=h:=by
 induction L with
 | nil=>simp[iv] at d
 | cons s L ih =>
  change(2 ^ s.2|||iv L).testBit h=true at d;rw[C6,Nat.testBit_two_pow,F8] at d
  rcases d with d|d
  · exact⟨s,by simp,by simpa using d⟩
  · obtain⟨s',hs',e⟩:=ih d;exact⟨s',by simp[hs'],e⟩
lemma am5 {u A p h:ℕ}(v:p< h)(t:A % 2 ^ h+2 ^ (p+1)=2 ^ h+A % 2 ^ p)(d:A.testBit h=false)(j:u.testBit h=false)(k:u.testBit p=false)(n:(u+A).testBit h=true) : ∃ i,p< i∧i< h∧u.testBit i=true:=by
 by_contra hno;push Not at hno
 have e1:u % 2 ^ h=u % 2 ^ p:=by
  apply A7;intro i;simp only[K1]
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
  rw[this,J1 _ e];simp
 have b1:(u / 2 ^ h).testBit 0=false:=by rw[<-j,L9];simp
 have b2:(A / 2 ^ h).testBit 0=false:=by rw[<-d,L9];simp
 rw[e2] at n;simp[Nat.testBit_zero] at n b1 b2;omega
def al3 (L:List (ℕ × ℕ))(i j:ℕ):Prop:=∃ s∈L,s.1< i∧i< s.2∧s.1< j∧j< s.2
def bv (l s:ℕ):Prop:=(∀ i j,al3 sb i j->l.testBit i=true->l.testBit j=true->s.testBit i=s.testBit j) ∧ (∀ i j,al3 sc i j->l.testBit i=true->l.testBit j=true->s.testBit (NN+i)=s.testBit (NN+j))
lemma d4 {L:Y (ℕ × ℕ)}(e:L.all wl=true){u:ℕ}(d:∀ i,u.testBit i=true->AA.testBit i=true){s:ℕ × ℕ}(j:s∈L)(hb:(u+AA).testBit s.2=true):∃ i,s.1< i∧i< s.2∧u.testBit i=true:=by
 have h:=C8.1 e s j;simp only[wl,B1,G9,E8] at h;refine am5 h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
 · by_contra hc;have:=d _ (by simpa using hc);rw[h.2] at this;simp at this
 · by_contra hc;have:=d _ (by simpa using hc);rw[h.1.2] at this;simp at this
lemma t7 (a b:ℕ):r9 a b=r9 b a:=by
 have h1:Nat.land (Nat.land a HX) b=Nat.land (Nat.land b HX) a:=by apply A7;intro i;simp only[nl,A2];cases a.testBit i<;>cases b.testBit i<;>cases HX.testBit i<;>rfl
 have h2:Nat.land a b=Nat.land b a:=G4 a b;simp only[r9,h1,h2]
lemma dj {f e:ℕ}(h:r9 f e=true) : (∃ s∈sb,f.testBit s.2=true∧e.testBit s.2=true)∧(∃ s∈sc,f.testBit s.2=true∧e.testBit s.2=true):=by
 have d:∀ H,Nat.beq (Nat.land (Nat.land f e) H) 0=false->∃ i,f.testBit i=true∧e.testBit i=true∧H.testBit i=true:=by
  intro H hH;have n:(f&&&e&&&H)≠0:=λ h0=>by rw[nl,nl,h0] at hH;simp at hH
  obtain⟨i,hi⟩:=F1 n;simp at hi;exact⟨i,hi.1.1,hi.1.2,hi.2⟩
 have k:Nat.land (Nat.land f HX) e=Nat.land (Nat.land f e) HX:=by apply A7;intro i;simp only[nl,A2];cases f.testBit i<;>cases e.testBit i<;>cases HX.testBit i<;>rfl
 simp only[r9,k,bR] at h
 cases h1:Nat.beq (Nat.land (Nat.land f e) HX) 0 with
 | true=>rw[h1] at h;simp only[cond_true,H3] at h
 | false =>
  cases h2:Nat.beq (Nat.land (Nat.land f e) HY) 0 with
  | true=>rw[h1,h2] at h;simp only[cond_true,cond_false,H3] at h
  | false =>obtain⟨i,a1,a2,a3⟩:=d _ h1;obtain⟨j,b1,b2,b3⟩:=d _ h2;rw[ag2] at a3;rw[ag3] at b3;obtain⟨s,hs,rfl⟩:=ab a3;obtain⟨s',hs',rfl⟩:=ab b3;exact⟨⟨s,hs,a1,a2⟩,⟨s',hs',b1,b2⟩⟩
lemma cp {f:ℕ}{m:Y ℕ}(h:∀ e∈m,r9 f e=false):w6 f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>change(@Bool.rec (λ_=>J) (w6 f m) true (r9 f e):J)=false;rw[bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
lemma Live.pos {m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):0< S.card:=by
 cases h with
 | stop=>simp
 | un=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
 | bi=>exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n:ℕ)(f:ℕ->ℕ):ℕ:=∑ j∈Finset.range n,f j*2 ^ (5*j)
lemma gz (n:ℕ)(f:ℕ->ℕ):pk (n+1) f=2 ^ (5*n)*f n+pk n f:=by rw[pk,Finset.sum_range_succ,<-pk];ring
lemma ag8 {n:ℕ}{f:ℕ->ℕ}(h:∀ j< n,f j< 32):pk n f< 2 ^ (5*n):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>have:=ih (λ j hj=>h j (by omega));have h2:=h n (by omega);rw[gz,show 5*(n+1)=5*n+5 by ring,pow_add];have:2 ^ (5*n)*f n≤ 2 ^ (5*n)*31:=Nat.mul_le_mul_left _ (by omega);omega
lemma um (n:ℕ)(f g:ℕ->ℕ):pk n f+pk n g=pk n (λ j=>f j+g j):=by simp[pk,<-Finset.sum_add_distrib,add_mul]
lemma j0 {n:ℕ}{f g:ℕ->ℕ}(h:∀ j< n,f j=g j):pk n f=pk n g :=
 Finset.sum_congr rfl λ j hj=>by rw[h j (by simpa using hj)]
lemma ak {n:ℕ}{f g:ℕ->ℕ}(h:∀ j< n,g j≤ f j):pk n f - pk n g=pk n (λ j=>f j - g j):=by
 have:pk n (λ j=>f j - g j)+pk n g=pk n f:=by rw[um];exact j0 λ j hj=>Nat.sub_add_cancel (h j hj)
 omega
lemma rt {n:ℕ}{f:ℕ->ℕ}(h:∀ j< n,16≤ f j∧f j< 32) : pk n f&&&pk n (λ_=>16)=pk n (λ_=>16):=by
 induction n with
 | zero=>simp[pk]
 | succ n ih =>
  have ih:=ih (λ j hj=>h j (by omega));have h1:pk n f< 2 ^ (5*n):=ag8 λ j hj=>(h j (by omega)).2;have h2:pk n (λ_=>16)< 2 ^ (5*n):=ag8 λ_ _=>by omega
  have h3:f n&&&16=16:=by
   obtain⟨a,b⟩:=h n (by omega);generalize f n=x at *
   interval_cases x<;>rfl
  rw[gz,gz];apply A7;intro i;rw[A2,J1 _ h1,J1 _ h2]
  split_ifs with hi
  · rw[<-A2,ih]
  · rw[<-A2,h3]
def jl (n x:ℕ):Prop:=∀ i,x.testBit i=true->i % 5=0∧i / 5< n
lemma ag9 {n:ℕ}:∀ {x:ℕ},jl n x->x=pk n (λ j=>(x.testBit (5*j)).toNat):=by
 induction n with
 | zero =>intro x h;simp only[pk,Finset.range_zero,Finset.sum_empty];apply A7;intro i;by_contra hc;have:=h i (by simpa using hc);omega
 | succ n ih =>
  intro x h
  have hm:jl n (x % 2 ^ (5*n)):=by intro i hi;simp only[K1,B1,G9] at hi;exact⟨(h i hi.2).1,by omega⟩
  have e:=ih hm
  have hd:x / 2 ^ (5*n)=(x.testBit (5*n)).toNat:=by
   apply A7;intro i;rw[L9]
   cases i with
   | zero=>cases hb:x.testBit (5*n)<;>simp[hb]
   | succ i =>
    have e1:x.testBit (i+1+5*n)=false:=by by_contra hc;have:=h _ (by simpa using hc);omega
    rw[e1]
    cases x.testBit (5*n)<;>simp[Nat.testBit_succ]
  rw[gz,<-hd]
  have e2:pk n (λ j=>(x.testBit (5*j)).toNat)=x % 2 ^ (5*n):=by
   conv_rhs=>rw[e]
   refine j0 λ j hj=>?_;rw[K1];simp[show 5*j< 5*n by omega]
  rw[e2];exact(Nat.div_add_mod x _).symm
lemma jm {n x y:ℕ}(d:jl n x):jl n (x&&&y):=λ i hi=>d i (by simp at hi;exact hi.1)
lemma na {n x y:ℕ}(d:jl n x)(e:jl n y):jl n (x|||y):=λ i hi=>by
 simp at hi;exact hi.elim (d i) (e i)
def fl (w:W)(j:ℕ):ℕ:=(w.c.testBit (5*j)).toNat
lemma w9 (w:W)(j:ℕ):fl w j≤ 1:=by unfold fl;cases w.c.testBit (5*j)<;>simp
def cnt (v:List W)(j:ℕ):ℕ:=(v.map (λ w=>fl w j)).sum
lemma m6 (w:W)(v:Y W)(j:ℕ):cnt (w :: v) j=fl w j+cnt v j:=by simp[cnt]
lemma p6 {v d:Y W}(h:v.Perm d)(j:ℕ):cnt v j=cnt d j:=(h.map _).sum_eq
structure WOk (P:List ℕ) (w:W):Prop where
 pa:jl P.length w.a
 pb:jl P.length w.b
 ec:w.c=w.a|||w.b
 ca:∀ j< P.length,w.a.testBit (5*j)=true->w.s&&&P.getD j 0=0
 cb:∀ j< P.length,w.b.testBit (5*j)=true->w.s&&&P.getD j 0=P.getD j 0
lemma WOk.pc {P:Y ℕ}{w:W}(h:WOk P w):jl P.length w.c:=by rw[h.ec];exact na h.pa h.pb
lemma WOk.cst {P:Y ℕ}{w:W}(h:WOk P w){j:ℕ}(e:j< P.length)(d:w.c.testBit (5*j)=true) : v6 (P.getD j 0) w.s:=by rw[h.ec,C6,F8] at d;exact d.elim (λ h1=>A4 (h.ca j e h1)) (λ h1=>A5 (h.cb j e h1))
def Cl (P:List ℕ)(T k:ℕ)(b:ℕ->ℕ)(S:Finset ℕ):Prop:=∀ j< P.length,∀ q,q+b j< k -> ¬ Sol Z0 (P.getD j 0) (T&&&P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure SpOk (l:ℕ) (w:W):Prop where
 ep:w.p=Nat.land w.s l
 eq:w.q=Nat.land (Nat.shiftRight w.s NN) l
 es0:w.sp0=sp false l w.s
 esN:w.spN=Nat.xor w.q (Nat.land w.p w.q)
lemma xn (l s a b c r:ℕ):SpOk l (tu l s a b c r):=by
 refine⟨rfl,rfl,?_,rfl⟩;apply A7;intro i;simp only[tu,c8,nl,nx,nsr,B6,A2,D7]
 cases l.testBit i
 · simp
 · simp only[E6,H6,b8,B3]
   cases s.testBit i<;>cases s.testBit (NN+i)<;>rfl
lemma kg {l:ℕ}{w:W}(h:SpOk l w)(d:J):up d w=sp d l w.s:=by
 cases d
 · exact h.es0
 · apply A7;intro i;have e:=congrArg (λ n=>n.testBit i) h.es0;have j:=congrArg (λ n=>n.testBit i) h.esN;have k:=congrArg (λ n=>n.testBit i) h.ep;have t:=congrArg (λ n=>n.testBit i) h.eq;change(w.sp0|||w.spN).testBit i=(sp true l w.s).testBit i;simp only[C6,e,j,k,t,c8,nl,nx,nsr,B6,A2,D7]
   cases l.testBit i
   · simp
   · simp only[E6,H6,b8,B3,B4]
     cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
lemma ad1 {d:J}{l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w):ah8 d v=cov d l v:=by
 induction v with
 | nil=>rfl
 | cons w t ih =>change Nat.lor (up d w) (ah8 d t)=Nat.lor (sp d l w.s) (cov d l t);rw[kg (e w (F2 ..)),ih (λ x hx=>e x (C5 _ hx))]
lemma ac3 {l m:ℕ}{w:W}(e:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true)(h:SpOk l w) : w.spN=sp false l (w.s^^^m):=by
 rw[h.esN,h.ep,h.eq];apply A7;intro i;simp only[nl,nx,nsr,B6,A2,D7,c8]
 cases d:l.testBit i
 · simp
 · obtain⟨j,k⟩:=e i d;simp only[d,H6,E6,b8,B3,B6,j,k]
   cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
lemma sk {d:J}{l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : ∀ a b,kl d v a b=v5 d l v a b:=by
 induction v with
 | nil=>intro a b;rfl
 | cons w v ih =>intro a b;change kl d v (Nat.lor a (up d w)) (Nat.lor b (Nat.land a (up d w)))=v5 d l v (Nat.lor a (sp d l w.s)) (Nat.lor b (Nat.land a (sp d l w.s)));rw[kg (e w (by simp)),ih (λ u hu=>e u (by simp[hu]))]
lemma wn {d:J}{l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w):es d l v=c9 d l v:=by unfold es c9 lr;rw[sk e]
structure StOk (P:List ℕ) (T l k z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:aq v S
 wok:∀ w∈v,WOk P w
 good:∀ w∈v,bv l w.s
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
lemma aq6 (x y:ℕ)(v:Y W):∀ h,rm x y v h=h (v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s y))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h
  change(@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (rm x y v (λ r=>h (w :: r)))
   (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x):J)=_
  rw[bR,bR,ih,ih,D1]
  cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>simp
lemma np (x:ℕ)(v:Y W):∀ h,ej x v h=h (v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s x))):=by
 induction v with
 | nil=>intro h;rfl
 | cons w v ih =>
  intro h;change(@Bool.rec (λ_=>J) (ej x v (λ r=>h (w :: r))) (ej x v h) (Nat.beq w.s x):J)=_;rw[bR,ih,ih,D1]
  cases Nat.beq w.s x<;>simp
lemma jk (o:W)(v:Y W)(d:∀ w∈v,w.s≠o.s):∃ r:Y W,r.Perm (o :: v)∧∀ h,kn o v h=h r:=by
 induction v with
 | nil=>exact⟨[o],List.Perm.refl _,λ h=>rfl⟩
 | cons w v ih =>
  obtain⟨r,hp,hr⟩:=ih λ w' hw'=>d w' (by simp[hw'])
  have e:∀ h,kn o (w :: v) h=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else kn o v (λ r=>h (w :: r)):=by
   intro h
   change(@Bool.rec (λ_=>J) (kn o v (λ r=>h (w :: r)))
    (@Bool.rec (λ_=>J) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s):J)=_
   rw[bR,bR]
  cases hb:Nat.ble w.s o.s with
  | true =>refine⟨o :: w :: v,List.Perm.refl _,λ h=>?_⟩;have:Nat.beq o.s w.s=false:=E2.2 λ h=>d w (by simp) (A3 h).symm;rw[e,hb,this];rfl
  | false =>refine⟨w :: r,(List.Perm.cons w hp).trans (List.Perm.swap _ _ _),λ h=>?_⟩;rw[e,hb,hr];rfl
lemma i9 {v:Y W}(k:(v.map W.s).Nodup){a:W}(d:a∈v) : (a :: v.filter (λ w=>!Nat.beq w.s a.s)).Perm v:=by
 induction v with
 | nil=>simp at d
 | cons w v ih =>
  simp only[D0,D9,B2,not_exists,not_and] at k;have j:∀ x y:ℕ,x≠y->Nat.beq x y=false:=λ x y h=>E2.2 λ h'=>h (A3 h');simp only[A8] at d
  rcases d with rfl|d
  · have:v.filter (λ w=>!Nat.beq w.s a.s)=v:=by
     rw[List.filter_eq_self];intro w' hw';rw[j _ _ (k.1 w' hw')];rfl
    rw[D1,this];simp
  · rw[D1,j w.s a.s (λ e=>k.1 a d e.symm)];simp only[L0,if_true];exact(List.Perm.swap _ _ _).trans ((ih k.2 d).cons w)
lemma ad4 {v:Y W}{x y:ℕ}:v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s y)) = (v.filter (λ w=>!Nat.beq w.s x)).filter (λ w=>!Nat.beq w.s y):=by rw[List.filter_filter];congr 1;funext w;cases Nat.beq w.s x<;>cases Nat.beq w.s y<;>rfl
lemma gm {v:Y W}{x:ℕ}:v.filter (λ w=>!(Nat.beq w.s x||Nat.beq w.s x))=v.filter (λ w=>!Nat.beq w.s x):=by congr 1;funext w;cases Nat.beq w.s x<;>rfl
inductive Shape (o a c:W) (v:List W):Bool->Bool->List W->Prop
 | ff {r}:(a :: c :: r).Perm (o :: v)->Shape o a c v false false r
 | tf {r}:(c :: r).Perm (o :: v)->Shape o a c v true false r
 | ft {r}:(a :: r).Perm (o :: v)->Shape o a c v false true r
 | tt {r}:r.Perm (o :: v)->Shape o a c v true true r
lemma Shape.cnt {o a c:W}{v r:Y W}{ka d:J}(h:Shape o a c v ka d r)(j:ℕ) : cnt r j+(bif ka then 0 else fl a j)+(bif d then 0 else fl c j)=fl o j+cnt v j:=by
 cases h with
 | ff h=>have:=p6 h j;simp only[m6] at this;simp;omega
 | tf h=>have:=p6 h j;simp only[m6] at this;simp;omega
 | ft h=>have:=p6 h j;simp only[m6] at this;simp;omega
 | tt h=>have:=p6 h j;simp only[m6] at this;simp;omega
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
lemma Shape.rep {o a c:W}{v r:Y W}{ka kc:J}(h:Shape o a c v ka kc r){S S':I ℕ}(hr:aq v S)(ha:a∈v)(hc:c∈v)(h0:a.s≠c.s)(ho:o.s∉S)(t:∀ x,x∈S' ↔ x=o.s∨(x∈S∧(x=a.s->ka=true)∧(x=c.s->kc=true))):aq r S':=by
 have d:((o :: v).map W.s).Nodup:=by simp only[D0,D9];refine⟨λ hm=>ho ?_,hr.1⟩;rw[<-hr.2];simpa using hm
 have j:∀ x,x∈v.map W.s ↔ x∈S:=λ x=>by rw[<-hr.2];simp
 have hm:∀ x,x∈(o :: v).map W.s ↔ x=o.s∨x∈S:=λ x=>by simp only[D0,A8,j]
 have u:=(j a.s).1 (C1 ha);have z:=(j c.s).1 (C1 hc);have k:a.s≠o.s:=λ e=>ho (e ▸ u);have n:c.s≠o.s:=λ e=>ho (e ▸ z)
 cases h with
 | ff h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[D0,D9,A8,not_or] at hn;refine⟨hn.2.2,K0 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[D0,A8] at hx;rw[G1,t];constructor
  · intro h1;have n1:x≠a.s:=λ e=>hn.1.2 (e ▸ h1);have n2:x≠c.s:=λ e=>hn.2.1 (e ▸ h1)
    rcases hx.1 (A5 (A5 h1)) with e|e
    · exact A4 e
    · exact A5 ⟨e,λ e=>absurd e n1,λ e=>absurd e n2⟩
  · rintro (e|⟨e,f1,f2⟩)
    · rcases hx.2 (A4 e) with e'|e'|e'
      · exact absurd (e'.symm.trans e) k
      · exact absurd (e'.symm.trans e) n
      · exact e'
    · rcases hx.2 (A5 e) with e'|e'|e'
      · exact absurd (f1 e') (by simp)
      · exact absurd (f2 e') (by simp)
      · exact e'
 | tf h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[D0,D9] at hn;refine⟨hn.2,K0 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[D0,A8] at hx;rw[G1,t];constructor
  · intro h1;have n2:x≠c.s:=λ e=>hn.1 (e ▸ h1)
    rcases hx.1 (A5 h1) with e|e
    · exact A4 e
    · exact A5 ⟨e,λ_=>rfl,λ e=>absurd e n2⟩
  · rintro (e|⟨e,f1,f2⟩)
    · exact(hx.2 (A4 e)).resolve_left λ e'=>n (e'.symm.trans e)
    · exact(hx.2 (A5 e)).resolve_left λ e'=>by simpa using f2 e'
 | ft h =>
  have hn:=(h.map W.s).nodup_iff.2 d;simp only[D0,D9] at hn;refine⟨hn.2,K0 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;simp only[D0,A8] at hx;rw[G1,t];constructor
  · intro h1;have n2:x≠a.s:=λ e=>hn.1 (e ▸ h1)
    rcases hx.1 (A5 h1) with e|e
    · exact A4 e
    · exact A5 ⟨e,λ e=>absurd e n2,λ_=>rfl⟩
  · rintro (e|⟨e,f1,f2⟩)
    · exact(hx.2 (A4 e)).resolve_left λ e'=>k (e'.symm.trans e)
    · exact(hx.2 (A5 e)).resolve_left λ e'=>by simpa using f1 e'
 | tt h =>have hn:=(h.map W.s).nodup_iff.2 d;refine⟨hn,K0 λ x=>?_⟩;have hx:=(h.map W.s).mem_iff (a:=x);rw[hm] at hx;rw[G1,t,hx];simp
lemma xx {o a c:W}{v r:Y W}(z:∀ w∈v,w.s≠o.s)(e:r.Perm (o :: v))(hv:(v.map W.s).Nodup)(t:a∈v)(u:c∈v)(n:a.s≠c.s) : Shape o a c v false false (r.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s c.s))) ∧ Shape o a c v true false (r.filter (λ w=>!(Nat.beq w.s c.s||Nat.beq w.s c.s))) ∧ Shape o a c v false true (r.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s)))∧Shape o a c v true true r:=by
 have d:(r.map W.s).Nodup:=by refine(e.map W.s).nodup_iff.2 ?_;simp only[D0,D9,B2,not_exists,not_and];exact⟨λ w hw=>z w hw,hv⟩
 have j:a∈r:=e.symm.subset (by simp[t]);have k:c∈r:=e.symm.subset (by simp[u]);refine⟨.ff ?_,.tf ?_,.ft ?_,.tt e⟩
 · rw[ad4];have h1:=i9 d j
   have h2:c∈r.filter (λ w=>!Nat.beq w.s a.s):=by rw[D6];refine⟨k,?_⟩;rw[E2.2 λ h=>n (A3 h).symm];rfl
   exact((i9 (d.sublist (F5.map _)) h2).cons a).trans (h1.trans e)
 · rw[gm];exact(i9 d k).trans e
 · rw[gm];exact(i9 d j).trans e
lemma vt {v:Y W}{a c:W}(k:a∈v)(n:c∈v)(e:(v.map W.s).Nodup)(d:a.s≠c.s)(j:ℕ) : fl a j+fl c j≤ cnt v j:=by
 have h1:=p6 (i9 e k) j
 have h2:c∈v.filter (λ w=>!Nat.beq w.s a.s):=by rw[D6];refine⟨n,?_⟩;rw[E2.2 λ h=>d (A3 h).symm];rfl
 have h3:=p6 (i9 (e.sublist (F5.map _)) h2) j;simp only[m6] at h1 h3;omega
lemma ad0 {v:Y W}{a:W}(d:a∈v)(e:(v.map W.s).Nodup)(j:ℕ):fl a j≤ cnt v j:=by have h1:=p6 (i9 e d) j;simp only[m6] at h1;omega
def b4 (nr:ℕ)(d:Bool)(a c:W):W := bif d then (λ p q=>(λ pq=>⟨a.s|||c.s,a.a&&&c.a,a.b|||c.b,(a.a&&&c.a)|||(a.b|||c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq⟩) (Nat.land p q)) (Nat.lor a.p c.p) (Nat.lor a.q c.q) else (λ p q=>(λ pq=>⟨a.s&&&c.s,a.a|||c.a,a.b&&&c.b,(a.a|||c.a)|||(a.b&&&c.b),nr,p,q,Nat.xor p pq,Nat.xor q pq⟩) (Nat.land p q)) (Nat.land a.p c.p) (Nat.land a.q c.q)
def f4 (d:Bool)(a c:W):W:=b4 0 d a c
lemma n6 (nr:ℕ)(d:J)(a c:W):(b4 nr d a c).s=op d a.s c.s:=by cases d<;>rfl
lemma ee (nr:ℕ)(d:J)(a c:W):(b4 nr d a c).r=nr:=by cases d<;>rfl
lemma nh (nr:ℕ)(d:J)(a c:W):(b4 nr d a c).c=(f4 d a c).c:=by cases d<;>rfl
lemma ab6 {l:ℕ}{a c:W}(d:J)(h:SpOk l a)(j:SpOk l c):SpOk l (f4 d a c):=by
 have ep:(f4 d a c).p=Nat.land (f4 d a c).s l:=by cases d<;>(apply A7;intro i;simp only[f4,b4,B3,B4,nl,no,A2,C6,h.ep,j.ep];cases a.s.testBit i<;>cases c.s.testBit i<;>cases l.testBit i<;>rfl)
 have eq:(f4 d a c).q=Nat.land (Nat.shiftRight (f4 d a c).s NN) l:=by cases d<;>(apply A7;intro i;simp only[f4,b4,B3,B4,nl,no,nsr,A2,C6,D7,h.eq,j.eq];cases a.s.testBit (NN+i)<;>cases c.s.testBit (NN+i)<;>cases l.testBit i<;>rfl)
 refine⟨ep,eq,?_,by cases d<;>rfl⟩
 have e:(f4 d a c).sp0=Nat.xor (f4 d a c).p (Nat.land (f4 d a c).p (f4 d a c).q):=by cases d<;>rfl
 rw[e,ep,eq];apply A7;intro i;simp only[nl,nx,nsr,c8,B6,A2,D7]
 cases l.testBit i
 · simp
 · simp only[E6,H6,b8,B3]
   cases (f4 d a c).s.testBit i<;>cases (f4 d a c).s.testBit (NN+i)<;>rfl
lemma xu {l:ℕ}{a c:W}(nr:ℕ)(d:J)(e:SpOk l a)(j:SpOk l c):SpOk l (b4 nr d a c):=by have h:=ab6 d e j;cases d<;>exact⟨h.ep,h.eq,h.es0,h.esN⟩
lemma u8 (d:J)(a c:W):(f4 d a c).s=op d a.s c.s:=n6 0 d a c
lemma af2 {P:Y ℕ}{a c:W}(nr:ℕ)(d:J)(e:WOk P a)(k:WOk P c):WOk P (b4 nr d a c):=by
 cases d
 · refine⟨na e.pa k.pa,jm e.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   · have h:(a.a|||c.a).testBit (5*j)=true:=h;rw[C6,F8] at h;rw[n6 nr,cf]
     rcases h with h|h
     · rw[e.ca j hj h];simp[op]
     · rw[k.ca j hj h];simp[op]
   · have h:(a.b&&&c.b).testBit (5*j)=true:=h;rw[A2,B1] at h;rw[n6 nr,cf,e.cb j hj h.1,k.cb j hj h.2,x5]
 · refine⟨jm e.pa,na e.pb k.pb,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
   · have h:(a.a&&&c.a).testBit (5*j)=true:=h;rw[A2,B1] at h;rw[n6 nr,cf,e.ca j hj h.1,k.ca j hj h.2,x5]
   · have h:(a.b|||c.b).testBit (5*j)=true:=h;rw[C6,F8] at h;rw[n6 nr,cf]
     rcases h with h|h
     · rw[e.cb j hj h];apply A7;intro i;simp[op]
     · rw[k.cb j hj h];apply A7;intro i;simp[op]
lemma af3 {l x y:ℕ}(d:J)(e:bv l x)(k:bv l y):bv l (op d x y):=by
 refine⟨λ i j h h1 h2=>?_,λ i j h h1 h2=>?_⟩
 · rw[c6,c6,e.1 i j h h1 h2,k.1 i j h h1 h2]
 · rw[c6,c6,e.2 i j h h1 h2,k.2 i j h h1 h2]
lemma aj9 {P:Y ℕ}{a c:W}(d:WOk P a):a.c&&&c.c=pk P.length (λ j=>fl a j*fl c j):=by rw[ag9 (jm (y:=c.c) d.pc)];refine j0 λ j _=>?_;rw[A2];unfold fl;cases a.c.testBit (5*j)<;>cases c.c.testBit (5*j)<;>rfl
lemma jf {P:Y ℕ}{a:W}(d:WOk P a):a.c=pk P.length (fl a):=ag9 d.pc
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma vu {k' t:ℕ}{v:Y W}{S S':I ℕ}{j:J}{a c:W}{i:ℕ}(hr:aq v S)(hb:Bi R j a.s c.s S S')(hl:Live R m T k' t S')(z:a∈v)(hk:a.s∉S')(hu:(Nat.land (sp (pos' t) l a.s) (c9 (pos' t) l v)).testBit i=true) : bif j then c.s.testBit (NN+i)=false else c.s.testBit i=true:=by
 obtain⟨u,u1,u2⟩:=z6 hr z hu;obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i u;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;have k:c.s≠a.s:=hb.1.symm;have d:=hb.sub.2.2 hw;rw[A6] at d
 have hg:b8 NN (pos' t) (op j a.s c.s) i=true:=by
  rcases d with rfl|h
  · exact hs
  · have:=u2 w h (λ e=>hk (e ▸ hw));rw[this] at hs;simp at hs
 have n:=u2 c.s hb.sub.2.1 k;revert hg n u1;unfold b8;simp only[c6]
 cases pos' t<;>cases j<;>cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>cases c.s.testBit i <;>
  cases c.s.testBit (NN+i)<;>simp
end sound
def w3 (d:Bool)(l o:ℕ)(w:W):X:=⟨w,w.s,w.p,w.q,Nat.land (sp d l w.s) o⟩
lemma xp {d:J}{l o:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : mkX d l o v=v.map (w3 d l o):=by
 induction v with
 | nil=>rfl
 | cons w t ih =>change ⟨w,w.s,w.p,w.q,Nat.land (up d w) o⟩ :: mkX d l o t=w3 d l o w :: t.map (w3 d l o);rw[ih (λ u hu=>e u (by simp[hu])),kg (e w (by simp))];rfl
lemma jr {d:J}{l:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : mkX d l (es d l v) v=v.map (w3 d l (c9 d l v)):=by rw[wn e];exact xp e
lemma wz {l o:ℕ}{w:W}(e:SpOk l w)(h:Nat.beq (Nat.land w.sp0 o) 0=true) : Nat.add (Nat.land w.spN o) AA=fd true l o w:=by
 have d:Nat.land (sp false l w.s) o=0:=by rw[<-e.es0];exact A3 h
 unfold fd;dsimp only;rw[d,E0];dsimp only;unfold qu;congr 1;rw[<-kg e true];apply A7;intro i;have b0:=congrArg (λ n=>n.testBit i) d;rw[<-e.es0] at b0;simp only[up,nl,no,A2,C6,K6] at b0⊢
 cases j:w.sp0.testBit i<;>cases k:w.spN.testBit i<;>cases ho:o.testBit i<;>simp_all
lemma fe {d:J}{l o:ℕ}{v:Y W}(h:∀ w∈v,SpOk l w) : p7 d o v=(v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0))).map (λ w=>fd d l o w):=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  have hw:=h w (by simp);have e:=ih (λ u hu=>h u (by simp[hu]))
  change @Bool.rec (λ_=>Y Nat) (Nat.add (Nat.land w.sp0 o) AA :: p7 d o v)
   (@Bool.rec (λ_=>Y Nat) (p7 d o v)
    (@Bool.rec (λ_=>Y Nat) (Nat.add (Nat.land w.spN o) AA :: p7 d o v) (p7 d o v) (Nat.beq (Nat.land w.spN o) 0)) d)
   (Nat.beq (Nat.land w.sp0 o) 0)=_
  rw[e]
  cases h0:Nat.beq (Nat.land w.sp0 o) 0 with
  | false =>simp only[D1,h0,L0,Bool.true_or,B4,D0];congr 1;dsimp only;unfold fd;dsimp only;rw[<-hw.es0,h0];cases d<;>rfl
  | true =>
   cases d with
   | false=>simp only[D1,h0,H7,Bool.false_and,Bool.or_self,B3];rfl
   | true =>
    cases h1:Nat.beq (Nat.land w.spN o) 0 with
    | true=>simp only[D1,h0,h1,H7,H0,Bool.or_self,B3];rfl
    | false =>simp only[D1,h0,h1,H7,L0,H6,L6,B4,D0];congr 1;exact wz hw h0
lemma nn {d:J}{l o:ℕ}{v:Y W}{m:Y ℕ}(k:∀ w∈v,SpOk l w)(h:v.Pairwise (λ a b=>r9 (qu d l o b) (qu d l o a)=false))(j:∀ f∈m,∀ w∈v,r9 f (qu d l o w)=false) : cx d o v m=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[D5] at h;have hw:=k w (by simp);have e:∀ u∈v,SpOk l u:=λ u hu=>k u (by simp[hu])
  change @Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J) (cx d o v (Nat.add (Nat.land (up d w) o) AA :: m)) true (w6 (Nat.add (Nat.land (up d w) o) AA) m))
   (cx d o v m) (Nat.beq (Nat.land (up d w) o) 0)=false
  cases hu:Nat.beq (Nat.land (up d w) o) 0 with
  | true=>exact ih e h.2 (λ f hf u hu'=>j f hf u (by simp[hu']))
  | false =>
   have ef:Nat.add (Nat.land (up d w) o) AA=qu d l o w:=by rw[kg hw];rfl
   rw[ef,cp (λ f hf=>by rw[t7];exact j f hf w (by simp))]
   exact ih e h.2 (λ f hf u hu'=>by
    simp only[A8] at hf
    rcases hf with rfl|hf
    · rw[t7];exact h.1 u hu'
    · exact j f hf u (by simp[hu']))
lemma ji {f:ℕ}{m:Y ℕ}(h:w6 f m=true):∃ e∈m,r9 f e=true:=by
 induction m with
 | nil=>simp[w6] at h
 | cons e m ih =>
  change(@Bool.rec (λ_=>J) (w6 f m) true (r9 f e):J)=true at h
  cases h1:r9 f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
lemma my {d:Y ℕ}(h:cq d=false):d≠[]:=by cases d<;>simp[cq] at h⊢
lemma ar {d:Y ℕ}(h:l7 d=false):2≤ d.length:=by rcases d with _|⟨_,_|_⟩<;>simp[l7,cq] at h⊢
lemma lw (x y:Y ℕ):vr x y=x++y:=by induction x with|nil=>rfl|cons a r ih=>change a :: vr r y=a :: (r++y);rw[ih]
def il (F0:W->ℕ)(col:ℕ->ℕ)(c:Cm)(A B:List W):Prop := c.a=A.map F0∧c.b=B.map F0 ∧ (∃ κ:ℕ,κ≤ 1∧(∀ u∈A,col u.s=κ)∧(∀ u∈B,col u.s=1 - κ)) ∧ (B=[]->A.length=1) ∧ (B≠[]->(∀ u∈A,∃ v∈B,r9 (F0 u) (F0 v)=true)∧(∀ v∈B,∃ u∈A,r9 (F0 u) (F0 v)=true))
def ik (F0:W->ℕ)(r:List W)(col:ℕ->ℕ)(cs:List Cm):Prop := ∃ ws:List (List W × List W), List.Forall₂ (λ c p=>il F0 col c p.1 p.2) cs ws ∧ (ws.flatMap (λ p=>p.1++p.2)).Nodup ∧ (∀ w∈ws.flatMap (λ p=>p.1++p.2),w∈r)
lemma rf {F0:W->ℕ}{r:Y W}{col:ℕ->ℕ}{w:W}(c0:col w.s≤ 1)(a3:∀ w'∈r,r9 (F0 w) (F0 w')=true->col w.s≠col w'.s) : ∀ (cs:Y Cm) (S O:Y ℕ) (Q:Y Cm) (A0 B0:Y W) (wsC wsQ:Y (Y W × Y W)), List.Forall₂ (λ c p=>il F0 col c p.1 p.2) cs wsC -> List.Forall₂ (λ c p=>il F0 col c p.1 p.2) Q wsQ -> S=A0.map F0->O=B0.map F0 -> (∀ u∈A0,col u.s=col w.s)->(∀ u∈B0,col u.s=1 - col w.s) -> w∈A0->(B0=[]->A0=[w]) -> (B0≠[]->(∀ u∈A0,∃ v∈B0,r9 (F0 u) (F0 v)=true)∧(∀ v∈B0,∃ u∈A0,r9 (F0 u) (F0 v)=true)) -> (A0++B0++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup -> (∀ u∈A0++B0,u∈w :: r) -> (∀ u∈wsC.flatMap (λ p=>p.1++p.2),u∈r) -> (∀ u∈wsQ.flatMap (λ p=>p.1++p.2),u∈r) -> ∃ cs',ik F0 (w :: r) col cs'∧∀ k,cr k (F0 w) cs S O Q=k cs':=by
 classical
 intro cs;induction cs with
 | nil =>
  intro S O Q A0 B0 wsC wsQ hcsW hqW hS hO hAc hBc hwA hB0eq hAB hnd hABr hCr hQr
  cases hcsW
  refine⟨⟨S,O⟩ :: Q,⟨(A0,B0) :: wsQ,List.Forall₂.cons ⟨hS,hO,⟨col w.s,c0,hAc,hBc⟩,λ h=>by rw[hB0eq h];rfl,hAB⟩ hqW,?_,?_⟩,λ k=>rfl⟩
  · simpa[D8,K4] using hnd
  · intro u hu;simp only[D8,C3] at hu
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
   obtain⟨q4,q5,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩:=hc0;have h4:∀ u∈Ca,u∈r:=λ u hu=>hCr u (by simp[D8,hu]);have t:∀ u∈Cb,u∈r:=λ u hu=>hCr u (by simp[D8,hu])
   have q3:w6 (F0 w) c.a=true->∃ (k1:ℕ),∃ u0∈Ca,r9 (F0 w) (F0 u0)=true:=by intro h;rw[q4] at h;obtain⟨e,he,q0⟩:=ji h;obtain⟨u0,j,rfl⟩:=B2.1 he;exact⟨col u0.s,u0,j,q0⟩
   have h3:w6 (F0 w) c.b=true->∃ (k2:ℕ),∃ u0∈Cb,r9 (F0 w) (F0 u0)=true:=by intro h;rw[q5] at h;obtain⟨e,he,q0⟩:=ji h;obtain⟨u0,j,rfl⟩:=B2.1 he;exact⟨col u0.s,u0,j,q0⟩
   have h0:∀ k,cr k (F0 w) (c :: cs) S O Q =
     @Bool.rec (λ_=>Nat)
      (@Bool.rec (λ_=>Nat) (cr k (F0 w) cs S O (c :: Q)) (cr k (F0 w) cs (vr c.a S) (vr c.b O) Q) (w6 (F0 w) c.b))
      (@Bool.rec (λ_=>Nat) (cr k (F0 w) cs (vr c.b S) (vr c.a O) Q) 0 (w6 (F0 w) c.b)) (w6 (F0 w) c.a):=λ_=>rfl
   set d:=wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2);have q1:(A0++B0++Ca++Cb++d).Nodup:=by simpa[d,D8,K4] using hnd
   cases h1:w6 (F0 w) c.a with
   | true =>
    obtain⟨k1,u0,j,n⟩:=q3 h1;have hκne:col w.s≠κ:=by have:=a3 u0 (h4 u0 j) n;rwa[hκa u0 j] at this
    cases h2:w6 (F0 w) c.b with
    | true =>obtain⟨k2,u1,b1,b2⟩:=h3 h2;have:=a3 u1 (t u1 b1) b2;rw[hκb u1 b1] at this;omega
    | false =>
     have q6:(A0++B0++Ca++Cb++d).Perm ((Cb++A0)++(Ca++B0)++d):=by
      have p1:(A0++B0++Ca++Cb).Perm ((Cb++A0)++(Ca++B0)):=by rw[M2];intro x;simp[List.count_append];omega
      exact p1.append_right d
     have z:((Cb++A0)++(Ca++B0)++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q6.nodup_iff.1 q1;simpa[d,K4] using this
     obtain⟨cs',q2,h9⟩:=ih (vr c.b S) (vr c.a O) Q (Cb++A0) (Ca++B0) wsC wsQ hcsW hqW
      (by rw[lw,q5,hS,K8]) (by rw[lw,q4,hO,K8])
      (λ u hu=>by simp only[C3] at hu;rcases hu with hu|hu;have:=hκb u hu;omega;exact hAc u hu)
      (λ u hu=>by simp only[C3] at hu;rcases hu with hu|hu;have:=hκa u hu;omega;exact hBc u hu)
      (by simp[hwA])
      (λ hnil=>absurd (F7 B0 j) (by rw[hnil];simp))
      (λ_=>⟨λ u hu=>by
        simp only[C3] at hu
        rcases hu with hu|hu
        · obtain⟨v,hv,h6⟩:=(hCab (L2 hu)).2 u hu;exact⟨v,by simp[hv],by rwa[t7]⟩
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
          · obtain⟨u,hu,h5⟩:=(hCab a4).1 v hv;exact⟨u,by simp[hu],by rwa[t7]⟩
        · obtain⟨u,hu,h5⟩:=(hAB (L2 hv)).2 v hv
          exact⟨u,by simp[hu],h5⟩⟩)
      z
      (λ u hu=>by simp only[C3] at hu;rcases hu with (h|h)|(h|h);exact C5 _ (t u h);exact hABr u (by simp[h]);exact C5 _ (h4 u h);exact hABr u (by simp[h]))
      (λ u hu=>hCr u (by simp[D8,hu])) hQr
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
   | false =>
    cases h2:w6 (F0 w) c.b with
    | true =>
     obtain⟨k2,u0,j,n⟩:=h3 h2;have h8:Cb≠[]:=L2 j;have hκeq:col w.s=κ:=by have:=a3 u0 (t u0 j) n;rw[hκb u0 j] at this;omega
     have q7:(A0++B0++Ca++Cb++d).Perm ((Ca++A0)++(Cb++B0)++d):=by
      have p2:(A0++B0++Ca++Cb).Perm ((Ca++A0)++(Cb++B0)):=by rw[M2];intro x;simp[List.count_append];omega
      exact p2.append_right d
     have z:((Ca++A0)++(Cb++B0)++wsC.flatMap (λ p=>p.1++p.2)++wsQ.flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q7.nodup_iff.1 q1;simpa[d,K4] using this
     obtain⟨cs',q2,h9⟩:=ih (vr c.a S) (vr c.b O) Q (Ca++A0) (Cb++B0) wsC wsQ hcsW hqW
      (by rw[lw,q4,hS,K8]) (by rw[lw,q5,hO,K8])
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
        · obtain⟨u,hu,h5⟩:=(hAB (L2 hv)).2 v hv;exact⟨u,by simp[hu],h5⟩⟩)
      z
      (λ u hu=>by simp only[C3] at hu;rcases hu with (h|h)|(h|h);exact C5 _ (h4 u h);exact hABr u (by simp[h]);exact C5 _ (t u h);exact hABr u (by simp[h]))
      (λ u hu=>hCr u (by simp[D8,hu])) hQr
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
    | false =>
     have q8:(A0++B0++Ca++Cb++d).Perm (A0++B0++wsC.flatMap (λ p=>p.1++p.2)++(Ca++Cb)++wsQ.flatMap (λ p=>p.1++p.2)):=by rw[M2];intro x;simp[d,List.count_append];omega
     have z:(A0++B0++wsC.flatMap (λ p=>p.1++p.2)++((Ca,Cb) :: wsQ).flatMap (λ p=>p.1++p.2)).Nodup:=by have:=q8.nodup_iff.1 q1;simpa[D8,K4] using this
     obtain⟨cs',q2,h9⟩:=ih S O (c :: Q) A0 B0 wsC ((Ca,Cb) :: wsQ) hcsW
      (List.Forall₂.cons ⟨q4,q5,⟨κ,hκ,hκa,hκb⟩,hCb0,hCab⟩ hqW)
      hS hO hAc hBc hwA hB0eq hAB z hABr
      (λ u hu=>hCr u (by simp[D8,hu]))
      (λ u hu=>by simp only[D8,C3] at hu;rcases hu with (h|h)|h;exact h4 u h;exact t u h;exact hQr u h)
     exact⟨cs',q2,λ k=>by rw[h0,h1,h2];exact h9 k⟩
lemma sx {F0:W->ℕ}{col:ℕ->ℕ}:∀ (v r:Y W) (cs:Y Cm), (∀ w∈v,col w.s≤ 1)->ik F0 r col cs -> (v++r).Nodup -> (∀ w∈v,∀ w'∈r,r9 (F0 w) (F0 w')=true->col w.s≠col w'.s) -> v.Pairwise (λ a b=>r9 (F0 b) (F0 a)=true->col b.s≠col a.s) -> ∃ cs',ik F0 (v++r) col cs'∧qg (v.map F0) cs=(bif l9 cs' false then 1 else 2):=by
 intro v;induction v with
 | nil=>intro r cs _ hok _ _ _;exact⟨cs,hok,by simp only[List.map_nil,qg];cases l9 cs false<;>rfl⟩
 | cons w v ih =>
  intro r cs h1 hok hnd h3 h4;rw[D5] at h4;obtain⟨ws,q2,h0,k⟩:=hok
  have e:w∉v∧w∉r∧(v++r).Nodup:=by have n:=D9.1 hnd;exact⟨λ hv=>n.1 (F7 r hv),λ hr=>n.1 (H5 v hr),n.2⟩
  have d:w∉ws.flatMap (λ p:Y W × Y W=>p.1++p.2):=λ h=>e.2.1 (k w h)
  have z:([w]++[]++ws.flatMap (λ p:Y W × Y W=>p.1++p.2)++([]:Y (Y W × Y W)).flatMap (λ p:Y W × Y W=>p.1++p.2)).Nodup:=by simpa using D9.2 ⟨d,h0⟩
  obtain⟨q0,h8,h5⟩:=rf (F0:=F0) (r:=r) (col:=col) (w:=w) (h1 w (by simp)) (h3 w (by simp))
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
   rcases this with h|rfl|h;exact A4 (A5 h);exact A4 (A4 rfl);exact A5 h⟩,?_⟩
  change cr (qg (v.map F0)) (F0 w) cs [F0 w] [] []=_;rw[h5,h6]
lemma x7 {F0:W->ℕ}{col:ℕ->ℕ}{c:Cm}{A B:Y W}(k:il F0 col c A B)(u:B≠[])(t:W)(d:t∉A++B) : ∃ p q:W,p∈A++B∧q∈A++B∧p≠q∧p≠t∧q≠t∧r9 (F0 p) (F0 q)=true:=by
 obtain⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=k;obtain⟨y,hy⟩:=List.exists_mem_of_ne_nil B u;obtain⟨x,hx,n⟩:=(hAB u).2 y hy;have j:x≠y:=λ e=>by have h1:=hκa x hx;have h2:=hκb y hy;rw[e] at h1;omega
 exact⟨x,y,by simp[hx],by simp[hy],j,λ e=>d (by simp[e ▸ hx]),λ e=>d (by simp[e ▸ hy]),n⟩
lemma gg {F0:W->ℕ}{col:ℕ->ℕ}{c:Cm}{A B:Y W}(h3:il F0 col c A B)(u:(A++B).Nodup)(z:2≤ A.length)(j:2≤ B.length)(n:W) : ∃ p q:W,p∈A++B∧q∈A++B∧p≠q∧p≠n∧q≠n∧r9 (F0 p) (F0 q)=true:=by
 obtain⟨_,_,⟨κ,hκ,hκa,hκb⟩,_,hAB⟩:=h3;have k:B≠[]:=by intro e;rw[e] at j;simp at j
 have h0:A.Nodup:=(L4.1 u).1;have h1:B.Nodup:=(L4.1 u).2.1;have d:∀ x∈A,x∉B:=λ x hx hB=>(L4.1 u).2.2 x hx x hB rfl
 by_cases h2:n∈A
 · rcases A with _|⟨x1,_|⟨x2,At⟩⟩
   · simp at z
   · simp at z
   · have t:x1≠x2:=λ e=>(D9.1 h0).1 (by simp[e])
     obtain⟨x,hx,h4⟩:∃ x∈x1 :: x2 :: At,x≠n:=by by_cases h:x1=n;exact⟨x2,by simp,λ e=>t (h.trans e.symm)⟩;exact⟨x1,by simp,h⟩
     obtain⟨y,hy,v⟩:=(hAB k).1 x hx;exact⟨x,y,F7 _ hx,H5 _ hy,λ e=>d x hx (e ▸ hy),h4,λ e=>d n h2 (e ▸ hy),v⟩
 · rcases B with _|⟨y1,_|⟨y2,Bt⟩⟩
   · simp at j
   · simp at j
   · have t:y1≠y2:=λ e=>(D9.1 h1).1 (by simp[e])
     obtain⟨y,hy,h5⟩:∃ y∈y1 :: y2 :: Bt,y≠n:=by by_cases h:y1=n;exact⟨y2,by simp,λ e=>t (h.trans e.symm)⟩;exact⟨y1,by simp,h⟩
     obtain⟨x,hx,v⟩:=(hAB k).2 y hy;exact⟨x,y,F7 _ hx,H5 _ hy,λ e=>d x hx (e ▸ hy),λ e=>h2 (e ▸ hx),h5,v⟩
lemma gf {F0:W->ℕ}{r:Y W}{col:ℕ->ℕ} : ∀ (cs:Y Cm) (ws:Y (Y W × Y W)) (s:J) (wa:W), List.Forall₂ (λ c p=>il F0 col c p.1 p.2) cs ws -> (ws.flatMap (λ p=>p.1++p.2)).Nodup -> (∀ w∈ws.flatMap (λ p=>p.1++p.2),w∈r) -> (s=true->∃ c0 A0 B0,il F0 col c0 A0 B0∧B0≠[]∧(∀ u∈A0++B0,u∈r)∧(∀ u∈A0++B0,u∉ws.flatMap (λ p=>p.1++p.2))) -> l9 cs s=false -> ∃ p q:W,p∈r∧q∈r∧p≠q∧p≠wa∧q≠wa∧r9 (F0 p) (F0 q)=true:=by
 intro cs;induction cs with
 | nil=>intro _ s _ _ _ _ _ h;simp[l9] at h
 | cons c cs ih =>
  intro ws s wa hcw hnd hr hs hst
  cases hcw with
  | cons hc0 hcsW =>
   rename_i p ws
   rcases p with ⟨A,B⟩
   rw[D8] at hnd;have d:=L4.1 hnd;have j:∀ u∈A++B,u∈r:=λ u hu=>hr u (by rw[D8];exact F7 _ hu);have h5:∀ u∈ws.flatMap (λ p=>p.1++p.2),u∈r:=λ u hu=>hr u (by rw[D8];exact H5 _ hu)
   have k:∀ u∈A++B,u∉ws.flatMap (λ p=>p.1++p.2) :=λ u hu hmem=>d.2.2 u hu u hmem rfl
   change(@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (l9 cs true) (l7 c.b)) (l9 cs true) (l7 c.a))
     false s)
    (l9 cs s) (cq c.b):J)=false at hst
   cases t:cq c.b with
   | true =>
    rw[t] at hst
    exact ih ws s wa hcsW d.2.1 h5 (λ hs1=>by
     obtain⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs hs1
     exact⟨c0,A0,B0,h1,h2,h3,λ u hu hmem=>h4 u hu (by rw[D8];exact H5 _ hmem)⟩) hst
   | false =>
    have n:B≠[]:=by intro e;have:=my t;rw[hc0.2.1,e] at this;exact this rfl
    rw[t] at hst
    cases s with
    | true =>
     obtain⟨c0,A0,B0,h1,h2,h3,h4⟩:=hs rfl
     by_cases h6:wa∈A0++B0
     · have h9:wa∉A++B:=λ h=>h4 wa h6 (by rw[D8];exact F7 _ h);obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=x7 hc0 n wa h9;exact⟨p,q,j p hp,j q hq,v,z,h0,hh⟩
     · obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=x7 h1 h2 wa h6;exact⟨p,q,h3 p hp,h3 q hq,v,z,h0,hh⟩
    | false =>
     dsimp only at hst
     cases h7:l7 c.a with
     | true =>rw[h7] at hst;exact ih ws true wa hcsW d.2.1 h5 (λ_=>⟨c,A,B,hc0,n,j,k⟩) hst
     | false =>
      rw[h7] at hst;dsimp only at hst
      cases h8:l7 c.b with
      | true =>rw[h8] at hst;exact ih ws true wa hcsW d.2.1 h5 (λ_=>⟨c,A,B,hc0,n,j,k⟩) hst
      | false =>
       have q0:2≤ A.length:=by have:=ar h7;rw[hc0.1,G5] at this;exact this
       have q1:2≤ B.length:=by have:=ar h8;rw[hc0.2.1,G5] at this;exact this
       obtain⟨p,q,hp,hq,v,z,h0,hh⟩:=gg hc0 d.1 q0 q1 wa;exact⟨p,q,j p hp,j q hq,v,z,h0,hh⟩
lemma ab4 (u d:ℕ):oaF u d=Nat.beq (Nat.xor (Nat.land u d) u) 0:=by
 unfold oaF;rw[bR]
 cases hu:Nat.beq u 0 with
 | true=>have e:=A3 hu;subst e;simp[nl,nx]
 | false =>
  simp only[B3]
  cases h:Nat.beq (Nat.land u d) u with
  | true =>have e:u&&&d=u:=A3 h;symm;change Nat.beq ((u&&&d)^^^u) 0=true;rw[e,K9];rfl
  | false =>
   symm;apply E2.2;intro h0;have e0:(u&&&d)^^^u=0:=A3 h0
   have j:u&&&d=u:=by
    apply A7;intro i;have:=congrArg (λ n=>n.testBit i) e0;simp only[B6,K6] at this
    cases h1:(u&&&d).testBit i<;>cases h2:u.testBit i<;>simp_all
   rw[show Nat.land u d=u from j,E0] at h;simp at h
lemma ab5 (u d:ℕ):oaT u d=Nat.beq (Nat.land u d) 0:=by
 unfold oaT;rw[bR]
 cases hu:Nat.beq u 0 with
 | true=>have e:=A3 hu;subst e;simp[nl]
 | false=>rfl
def f7 (n e:ℕ):(W->W->Bool->Bool->ℕ->ℕ->ℕ->ℕ->ℕ->Bool)->W->W->Bool->Bool->ℕ->ℕ->ℕ->ℕ->ℕ->Bool := bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma af1 (f:ℕ->Y W->J)(d:J)(l m g e n z:ℕ)(v:Y W)(h:∀ w∈v,SpOk l w)(go:(X->X->J)->Y X->J) : node f d l m g e n z v go=go (n7 (f7 n e (mid f m g e (Nat.pred n) z v))) (v.map (w3 d l (c9 d l v))):=by
 rw[<-jr h];unfold node f7
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma x4 {n e:ℕ}{h:W->W->J->J->ℕ->ℕ->ℕ->ℕ->ℕ->J}{a c:W}{j k:J}{s p q x y:ℕ}(d:f7 n e h a c j k s p q x y=false)(t:¬ n≤ e->j=true∧k=true)(u:¬ n+1≤ e->j=true∨k=true) : h a c j k s p q x y=false:=by
 unfold f7 at d
 cases b1:Nat.ble n e with
 | false =>
  have:=t (λ h=>by rw[B8 h] at b1;simp at b1)
  rw[b1,this.1,this.2] at d;rw[this.1,this.2];exact d
 | true =>
  cases b2:Nat.ble (Nat.succ n) e with
  | false =>
   have:=u (λ h=>by rw[B8 h] at b2;simp at b2)
   rw[b1,b2] at d
   rcases this with rfl|rfl
   · exact d
   · cases j<;>exact d
  | true=>rw[b1,b2] at d;exact d
def ky (d d':Bool)(l o:ℕ)(a c:W):ℕ:=bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN) else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma xj {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : Nat.land (Nat.land (sp d l a.s) o) c.p=Nat.land (Nat.land (sp d l a.s) o) c.s:=by rw[e.ep];apply A7;intro i;simp only[nl,c8,A2];cases l.testBit i<;>simp
lemma xk {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : Nat.land (Nat.land (sp d l a.s) o) c.q=Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):=by rw[e.eq];apply A7;intro i;simp only[nl,nsr,c8,A2];cases l.testBit i<;>simp
lemma ag6 {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : oaF (Nat.land (sp d l a.s) o) c.p=oaF (Nat.land (sp d l a.s) o) c.s:=by unfold oaF;rw[xj e]
lemma ag7 {d:J}{l o:ℕ}{a c:W}(e:SpOk l c) : oaT (Nat.land (sp d l a.s) o) c.q=oaT (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN):=by unfold oaT;rw[xk e]
lemma k8 {h:W->W->J->J->ℕ->ℕ->ℕ->ℕ->ℕ->J}{d:J}{l o:ℕ}{a c:W}(k:SpOk l a)(n:SpOk l c)(j:n7 h (w3 d l o a) (w3 d l o c)=false)(e:J) : h a c (Nat.beq (ky d e l o a c) 0) (Nat.beq (ky d e l o c a) 0) (f4 e a c).s (f4 e a c).p (f4 e a c).q (f4 e a c).a (f4 e a c).b=false:=by
 simp only[n7,w3,bR] at j;rw[Bool.cond_eq_ite] at j
 split_ifs at j with h1
 · cases e
   · rw[Bool.not_eq_true,ag6 n,ag6 k,ab4,ab4] at h1;exact h1
   · rw[ag7 n,ag7 k,ab5,ab5] at j;exact j
lemma ah {nr:ℕ}{f:ℕ->Y W->J}{m g e n z:ℕ}{v r0:Y W}{a c:W}{k j:J}{d:J}(h:w7 nr f m g e n z v a c k j (f4 d a c).s (f4 d a c).p (f4 d a c).q (f4 d a c).a (f4 d a c).b=false)(h6:(f4 d a c).s≠0)(h7:(f4 d a c).s≠m)(h5:Nat.beq (Nat.land (z+(a.c&&&c.c) - (f4 d a c).c - (bif k then 0 else a.c) - (bif j then 0 else c.c)) g) g=true)(u:∀ h',kn (b4 nr d a c) v h'=h' r0) : ae8 f g e n (z+(a.c&&&c.c) - (f4 d a c).c) a.c c.c a.s c.s k j r0=false:=by
 have h2:Nat.beq (f4 d a c).s 0=false:=E2.2 λ h0=>h6 (A3 h0);have h3:Nat.beq (f4 d a c).s m=false:=E2.2 λ h1=>h7 (A3 h1)
 have h4:(⟨(f4 d a c).s,(f4 d a c).a,(f4 d a c).b,(f4 d a c).c,nr,(f4 d a c).p,(f4 d a c).q,Nat.xor (f4 d a c).p (Nat.land (f4 d a c).p (f4 d a c).q),Nat.xor (f4 d a c).q (Nat.land (f4 d a c).p (f4 d a c).q)⟩:W)=b4 nr d a c:=by cases d<;>rfl
 have h8:Nat.lor (f4 d a c).a (f4 d a c).b=(f4 d a c).c:=by cases d<;>rfl
 have h9:(@Bool.rec (λ_=>Nat) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (f4 d a c).c) a.c) c.c) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (f4 d a c).c) a.c) j) (@Bool.rec (λ_=>Nat) (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) (f4 d a c).c) c.c) (Nat.sub (Nat.add z (Nat.land a.c c.c)) (f4 d a c).c) j) k) =
   z+(a.c&&&c.c) - (f4 d a c).c - (bif k then 0 else a.c) - (bif j then 0 else c.c):=by
  cases k<;>cases j<;>simp
 unfold w7 at h;simp only[h8,h9,bR] at h;have t:Nat.beq (Nat.land (z+(a.c&&&c.c) - (f4 d a c).c - (bif k then 0 else a.c) - (bif j then 0 else c.c)) g) g=true:=h5;rw[t] at h;simp only[B4,h2,h3,B3] at h;rw[h4,u] at h;exact h
lemma ag {f:ℕ->Y W->J}{g e n z x y a c:ℕ}{k t:J}{j:Y W}(h:ae8 f g e n z x y a c k t j=false) : (k=true->t=true->rm a c j (f z)=false) ∧ (t=true->n+1≤ e->Nat.beq (Nat.land (z - x) g) g=true->ej c j (f (z - x))=false) ∧ (k=true->n+1≤ e->c7 f g (ej a j) (z - y)=false) ∧ (n+2≤ e->Nat.beq (Nat.land (z - x) g) g=true->c7 f g (λ h=>h j) (z - x - y)=false):=by
 simp only[ae8,bR] at h;have b1:n+1≤ e->Nat.ble (Nat.succ n) e=true:=λ h=>B8 h;have b2:n+2≤ e->Nat.ble (Nat.succ (Nat.succ n)) e=true:=λ h=>B8 h;refine⟨?_,?_,?_,?_⟩
 · intro h1 h2;subst h1 h2;revert h;simp only[B4];cases rm a c j (f z)<;>simp
 · intro h1 h2 hg;subst h1;rw[b1 h2] at h;have d:Nat.beq (Nat.land (Nat.sub z x) g) g=true:=hg;rw[d] at h;revert h;simp only[B4]
   cases ej c j (f (Nat.sub z x))<;>simp
 · intro h1 h2;subst h1;rw[b1 h2] at h
   cases d:Nat.beq (Nat.land (Nat.sub z x) g) g<;>rw[d] at h<;>revert h<;>simp only[B4,B3]
   · cases c7 f g (ej a j) (Nat.sub z y)<;>simp
   · cases c7 f g (ej a j) (Nat.sub z y)<;>simp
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
lemma su : ∀ {m:Y ℕ},m.Pairwise (λ p q=>r9 p q=false)->ac6 m=false:=by
 intro m
 induction m with
 | nil=>intro _;rfl
 | cons f t ih =>intro h;rw[D5] at h;change(@Bool.rec (λ_=>J) (ac6 t) true (w6 f t):J)=false;rw[bR,cp h.1,ih h.2];rfl
lemma ad3 (F:W->ℕ)(f:ℕ)(t:Y W):qt f (t.map F)=(t.filter (λ q=>r9 f (F q))).map F:=by
 induction t with
 | nil=>rfl
 | cons x t ih =>
  change(@Bool.rec (λ_=>Y ℕ) (qt f (t.map F)) (F x :: qt f (t.map F)) (r9 f (F x)):Y ℕ)=_;rw[D1]
  cases r9 f (F x)<;>simp[ih]
lemma yw {F:W->ℕ}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 0)(e:v.Pairwise (λ a b=>r9 (F a) (F b)=true->col a.s≠col b.s)):ac6 (v.map F)=false:=by
 refine su ?_;rw[F6];refine e.imp_of_mem λ{a b} ha hb h=>?_
 cases hh:r9 (F a) (F b)
 · rfl
 · exfalso;have:=h hh;have:=d a ha;have:=d b hb;omega
lemma dd {d g:Y ℕ->J}{c:ℕ}(j:d []=false)(k:∀ a t,d (a :: t)=false∨d (a :: t)=@Bool.rec (λ_=>J) (d t) true (g (qt a t)))(hg:∀ {F:W->ℕ} {col:ℕ->ℕ} {v:Y W},(∀ w∈v,col w.s≤ c) -> v.Pairwise (λ a b=>r9 (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false){F:W->ℕ}{col:ℕ->ℕ}:∀ {v:Y W},(∀ w∈v,col w.s≤ c+1) -> v.Pairwise (λ a b=>r9 (F a) (F b)=true->col a.s≠col b.s) -> d (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact j
 | cons w t ih =>
  intro hc hp;rw[D5] at hp
  rcases k (F w) (t.map F) with h0|h1
  · exact h0
  · rw[D0,h1,bR,ad3]
    have h:g ((t.filter (λ q=>r9 (F w) (F q))).map F)=false:=by
     let e:ℕ->ℕ:=λ x=>if col x< col w.s then col x else col x - 1;refine hg (col:=e) ?_ ?_
     · intro u hu;rw[D6] at hu;have h0:=hc w (by simp);have h1:=hc u (by simp[hu.1]);have h2:=hp.1 u hu.1 hu.2;dsimp only[e];split_ifs<;>omega
     · refine(hp.2.sublist F5).imp_of_mem λ{a b} ha hb hab hh=>?_;rw[D6] at ha hb;have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh;dsimp only[e];split_ifs<;>omega
    rw[h,B3];exact ih (λ u hu=>hc u (by simp[hu])) hp.2
lemma yy {F:W->ℕ}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 1)(e:v.Pairwise (λ a b=>r9 (F a) (F b)=true->col a.s≠col b.s)):am6 (v.map F)=false :=
 dd (c:=0) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>yw h1 h2) d e
lemma qk {F:W->ℕ}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 2)(e:v.Pairwise (λ a b=>r9 (F a) (F b)=true->col a.s≠col b.s)):yz (v.map F)=false :=
 dd (c:=1) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>yy h1 h2) d e
lemma ql {F:W->ℕ}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 3)(e:v.Pairwise (λ a b=>r9 (F a) (F b)=true->col a.s≠col b.s)):zd (v.map F)=false :=
 dd (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩<;>[left;left;left;left;right]<;>rfl) (λ h1 h2=>qk h1 h2) d e
lemma ze {F:W->ℕ}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s≤ 4)(e:v.Pairwise (λ a b=>r9 (F a) (F b)=true->col a.s≠col b.s)):ac9 (v.map F)=false :=
 dd (c:=3) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩⟩<;>[left;left;left;left;left;right]<;>rfl) (λ h1 h2=>ql h1 h2) d e
def NK (R:ℕ->ℕ)(m T k' t:ℕ)(S:Finset ℕ):Prop := (∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->S1.card< S.card) ∧ ∀ a S1 k0 t0,k'=k0+1->t=t0+1->Un m a S S1->Live R m T k0 t0 S1->S1.card≤ S.card
lemma aq.nodup {v:Y W}{S:I ℕ}(h:aq v S):v.Nodup:=List.Nodup.of_map _ h.1
lemma ab0 {R:ℕ->ℕ}{m T k' t:ℕ}{S:I ℕ}(hm:Min R m T k' t S)(hx:k'≤ S.card+t)(av:∀ a:ℕ,a∈S->∃ p q:ℕ,p∈S∧q∈S∧p≠q∧p≠a∧q≠a∧Ht NN m T (pos' t) S p q):NK R m T k' t S:=by
 have he:∀ t',pos' t=true∨t=t'->pos' t=true∨t'=0:=by
  intro t' h;rcases h with h|h;exact A4 h;subst h
  rcases L1 t with h|h;exact A5 h;exact A4 (by simp[pos',h])
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U)->S1=insert (op d a b) U->a∈U->b∉U->False:=by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha j;have v:=hb.1;have z:op d a b∉insert a (insert b U):=λ h=>hb.fresh hl hm.2 (b7 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>z (by simp[h]);have eS:insert a (insert b U)=insert b U:=B5 (by simp[ha]);obtain⟨x,f,h1,h2,h3⟩:=qi (N:=NN) (e:=pos' t) hl (hb.min hl hm.2).2 (he t (A5 rfl));rw[A1 hf] at h1;rw[eS,A1 j] at hx;obtain⟨p,q,hp,hq,u,k,n,hh⟩:=av a (by simp);have:=jj v (A5 rfl) hl hp hq (λ e=>absurd e k) (λ_=>j) (λ e=>absurd e n) (λ_=>j) hh;have m1:=d9 (g:=op d a b) hp;have m2:=d9 (g:=op d a b) hq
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
 · intro d a b S1 k0 hk' hb hl;by_contra hc;obtain⟨v,U,e1,e2,h8⟩:=id hb;have z:op d a b∉S:=λ h=>hb.fresh hl (by rw[<-hk'];exact hm.2) (b7 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>z (by rw[e1];simp[h]);have h9:=(hb.min hl (by rw[<-hk'];exact hm.2)).size.1;have h7:S1.card=U.card+1:=by rw[e2,A1 hf]
   by_cases ha:a∈U
   · by_cases j:b∈U
     · have:S=U:=by rw[e1,B5 j,B5 ha]
       rw[this] at hx;omega
     · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha j
   · by_cases j:b∈U
     · exact kb d b a S1 k0 hk' hb.symm hl U (by rw[e1,E4]) (by rw[e2,f8]) j ha
     · have:S.card=U.card+2:=by rw[e1,A1 (by simp[v,ha]),A1 j]
       omega
 · rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc;obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm.2 (b7 _ _ (by simp[h]));have ha:a∈U:=by by_contra ha;rw[A1 hf,A1 ha] at hc;omega
   have eS:insert a U=U:=B5 ha;obtain⟨x,f,h1,h2,h3⟩:=qi (N:=NN) (e:=true) hl (hu.min hl hm.2).2 (A4 rfl);rw[A1 hf] at h1;rw[eS] at hx;obtain⟨p,q,hp,hq,u,k,n,hh⟩:=av a (by simp);have h0:pos' (t0+1)=true:=by simp[pos']
   rw[h0] at hh;have:=ap3 hp hq (λ e=>absurd e k) (λ e=>absurd e n) hh;simp only[k,n,if_false] at this;have m1:p∈insert (a^^^m) U:=by rw[eS] at hp;simp[hp]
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
def m4 (l m:ℕ)(a:W):W:=⟨a.s^^^m,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩
lemma xt {l m:ℕ}{a:W}(e:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true)(h:SpOk l a) : SpOk l (m4 l m a):=by
 have ep:(m4 l m a).p=Nat.land (m4 l m a).s l:=by
  change Nat.xor a.p l=Nat.land (a.s^^^m) l;rw[h.ep];apply A7;intro i;simp only[nl,nx,B6,A2]
  cases d:l.testBit i;· simp
  · simp[(e i d).1]
 have eq:(m4 l m a).q=Nat.land (Nat.shiftRight (m4 l m a).s NN) l:=by
  change Nat.xor a.q l=Nat.land (Nat.shiftRight (a.s^^^m) NN) l;rw[h.eq];apply A7;intro i;simp only[nl,nx,nsr,B6,A2,D7]
  cases d:l.testBit i;· simp
  · simp[(e i d).2]
 refine⟨ep,eq,ac3 e h,?_⟩;change a.sp0=Nat.xor (Nat.xor a.q l) (Nat.land (Nat.xor a.p l) (Nat.xor a.q l));rw[h.es0,h.ep,h.eq];apply A7;intro i;simp only[nl,nx,nsr,c8,B6,A2,D7]
 cases l.testBit i
 · simp
 · simp only[E6,H6,b8,B3]
   cases a.s.testBit i<;>cases a.s.testBit (NN+i)<;>rfl
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
end sound
lemma qq {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w) : ∀ a b k,ba l v a b k=k (Nat.lor a (cov false l v)) (Nat.xor l (v5 false l v a b)):=by
 induction v with
 | nil=>intro a b k;change k a (Nat.xor l b)=k (Nat.lor a 0) (Nat.xor l b);simp[no]
 | cons w v ih =>intro a b k;have hw:=(d w (by simp)).es0;change ba l v (Nat.lor a w.sp0) (Nat.lor b (Nat.land a w.sp0)) k=_;rw[hw,ih (λ u hu=>d u (by simp[hu]))];congr 1;change Nat.lor (Nat.lor a (sp false l w.s)) (cov false l v)=Nat.lor a (Nat.lor (sp false l w.s) (cov false l v));simp[no,Nat.or_assoc]
lemma kp {l:ℕ}{v:Y W}(d:∀ w∈v,SpOk l w)(k:ℕ->ℕ->J) : ba l v 0 0 k=k (cov false l v) (c9 false l v):=by rw[qq d];simp[no,c9,lr]
lemma ks {R:ℕ->ℕ}{l m T k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(h:∀ i,l.testBit i=true->Lg NN m T i)(z:SpOk l a)(k:aq v S)(hb:Un m a.s S S')(hl:Live R m T k' 0 S') : Nat.beq (Nat.land a.spN (Nat.xor l (cov false l v))) (Nat.xor l (cov false l v))=true:=by
 have u:∀ i,l.testBit i=true->m.testBit i=true∧m.testBit (NN+i)=true:=λ i hi=>⟨(h i hi).1,(h i hi).2.1⟩;rw[ac3 u z,J9];apply A7;intro i;simp only[nl,nx,A2,B6]
 cases d:l.testBit i
 · have n:(cov false l v).testBit i=false:=by
    cases hc:(cov false l v).testBit i;rfl
    obtain⟨w,_,hw⟩:=(m9 false l i v).1 hc;rw[c8,d] at hw;simp at hw
   simp[n]
 · cases hc:(cov false l v).testBit i
   · simp only[Bool.bne_false,E6];obtain⟨m1,m2,t1,t2⟩:=h i d;obtain⟨w,hw,j⟩:=hl.cov m1 m2 t1 t2;change b8 NN false w i=true at j;have e:=hb.sub.2 hw;simp only[A6] at e
     rcases e with rfl|hwS
     · rw[c8,d,j];rfl
     · obtain⟨w',e,rfl⟩:=k.mem.1 hwS;have t:(cov false l v).testBit i=true:=(m9 false l i v).2 ⟨w',e,by rw[c8,d,j];rfl⟩;rw[t] at hc;simp at hc
   · simp
lemma rk {R:ℕ->ℕ}{l m T k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(n:∀ i,l.testBit i=true->Lg NN m T i)(z:SpOk l a)(j:aq v S)(hb:Un m a.s S S')(hl:Live R m T k' 0 S')(ha:a∈v)(u:a.s∉S') : Nat.beq (Nat.land a.sp0 (c9 false l v)) 0=true:=by
 rw[z.es0,J9];apply A7;intro i;simp only[K6]
 cases hu:(Nat.land (sp false l a.s) (c9 false l v)).testBit i
 · rfl
 · exfalso;obtain⟨t,d,h0⟩:=z6 j ha hu;obtain⟨m1,m2,t1,t2⟩:=n i t;obtain⟨w,hw,h⟩:=hl.cov m1 m2 t1 t2;change b8 NN false w i=true at h;have k:=hb.sub.2 hw;simp only[A6] at k
   rcases k with rfl|hwS
   · simp only[b8,B3,B6,m1,m2] at d h
     cases h1:a.s.testBit i<;>cases h2:a.s.testBit (NN+i)<;>simp[h1,h2] at d h
   · exact absurd h (by rw[h0 w hwS (λ e=>u (e ▸ hw))];simp)
lemma re {o:W}:∀ {u:Y W} {P1 P2:Y W->J}, (∀ x,P1 x=true->P2 x=true)->kn o u P1=true->kn o u P2=true:=by
 intro u;induction u with
 | nil=>intro P1 P2 hi h;exact hi _ h
 | cons x t ihu =>
  intro P1 P2 hi h
  change(@Bool.rec (λ_=>J) (kn o t (λ r=>P1 (x :: r)))
   (@Bool.rec (λ_=>J) (P1 (o :: x :: t)) false (Nat.beq o.s x.s)) (Nat.ble x.s o.s):J)=true at h
  change(@Bool.rec (λ_=>J) (kn o t (λ r=>P2 (x :: r)))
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
lemma j7 {p:X->J}{d:Y X}(h:m5 p d=false):∀ c∈d,p c=false:=by
 induction d with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (m5 p r) true (p a):J)=false at h;rw[bR] at h;intro c hc;simp only[A8] at hc
  rcases hc with rfl|hc
  · revert h;cases p c<;>simp
  · refine ih ?_ c hc;revert h;cases m5 p r<;>simp
lemma rp {h:X->X->J}{e:Y X}(d:rl h e=false):e.Pairwise (λ a c=>h a c=false):=by
 induction e with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (rl h r) true (m5 (h a) r):J)=false at d;rw[bR] at d;rw[D5];constructor
  · apply j7;revert d;cases m5 (h a) r<;>simp
  · apply ih;revert d;cases rl h r<;>simp
lemma kv {x y:ℕ}(h:x≠y):Nat.beq x y=false:=E2.2 λ h'=>h (A3 h')
lemma dn {h:X->X->J}{d:Y X}{q:ℕ}{a c:X}(n:(d.map X.s).Nodup)(hp:jw q h d=false)(z:a∈d)(v:a.s=q)(hc:c∈d)(k:c.s≠q):h a c=false:=by
 have j:∀ ys,(ys.map X.s).Nodup->a∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ ih=>@Bool.rec (λ_=>J) ih (m5 (λ c=>@Bool.rec (λ_=>J) (h u c) false (Nat.beq c.s q)) d) (Nat.beq u.s q)) ys=false ->
   m5 (λ c=>@Bool.rec (λ_=>J) (h a c) false (Nat.beq c.s q)) d=false:=by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp';simp only[D0,D9,B2] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s q)=false at hp';simp only[A8] at ha'
   rcases ha' with rfl|ha'
   · rw[v,E0] at hp';exact hp'
   · have t:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',v.trans e.symm⟩;rw[kv t] at hp';exact ih hnd'.2 ha' hp'
 have h2:=j7 (j d n z hp) c hc;beta_reduce at h2;rw[bR,kv k,B3] at h2;exact h2
lemma nk {h:X->X->J}{d:Y X}{q k:ℕ}{a c:X}(z:(d.map X.s).Nodup)(hp:jx q k h d=false)(ha:a∈d)(hq:a.s=q)(hc:c∈d)(v:c.s=k):h a c=false:=by
 have n:∀ ys,(ys.map X.s).Nodup->a∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ ih=>@Bool.rec (λ_=>J) ih (@List.rec _ (λ_=>J) false (λ c _ jh=>@Bool.rec (λ_=>J) jh (h u c) (Nat.beq c.s k)) d) (Nat.beq u.s q)) ys=false ->
   @List.rec _ (λ_=>J) false (λ c _ jh=>@Bool.rec (λ_=>J) jh (h a c) (Nat.beq c.s k)) d=false:=by
  intro ys;induction ys with
  | nil=>intro _ ha';simp at ha'
  | cons u ys ih =>
   intro hnd' ha' hp';simp only[D0,D9,B2] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s q)=false at hp';simp only[A8] at ha'
   rcases ha' with rfl|ha'
   · rw[hq,E0] at hp';exact hp'
   · have j:u.s≠q:=λ e=>hnd'.1 ⟨a,ha',hq.trans e.symm⟩;rw[kv j] at hp';exact ih hnd'.2 ha' hp'
 have t:∀ ys,(ys.map X.s).Nodup->c∈ys ->
   @List.rec _ (λ_=>J) false (λ u _ jh=>@Bool.rec (λ_=>J) jh (h a u) (Nat.beq u.s k)) ys=false->h a c=false:=by
  intro ys;induction ys with
  | nil=>intro _ hc';simp at hc'
  | cons u ys ih =>
   intro hnd' hc' hp';simp only[D0,D9,B2] at hnd';change @Bool.rec (λ_=>J) _ _ (Nat.beq u.s k)=false at hp';simp only[A8] at hc'
   rcases hc' with rfl|hc'
   · rw[v,E0] at hp';exact hp'
   · have j:u.s≠k:=λ e=>hnd'.1 ⟨c,hc',v.trans e.symm⟩;rw[kv j] at hp';exact ih hnd'.2 hc' hp'
 exact t d z hc (n d z ha hp)
lemma w4 (t:ℕ):pos t=pos' t:=by cases t<;>simp[pos,pos']
lemma dv {e:Y X}{a:X}(d:a∈e)(h:a.w.r≠0):a∈fs e:=by
 induction e with
 | nil=>simp at d
 | cons x e ih =>
  change a∈@Bool.rec (λ_=>Y X) (x :: fs e) (fs e) (Nat.beq x.w.r 0);simp only[A8] at d
  rcases d with rfl|d
  · rw[kv h];simp
  · cases Nat.beq x.w.r 0
    · exact C5 _ (ih d)
    · exact ih d
lemma lm {h:X->X->J}{j:Y X}(t:rl h j=false){a c:X}(k:a∈j)(n:c∈j)(d:a≠c) : h a c=false∨h c a=false:=by have e:=rp t;have:Std.Symm (λ a c:V_meta_97320__k15.X=>h a c=false∨h c a=false):=⟨λ a b h=>h.symm⟩;exact(e.imp (S:=λ a c=>h a c=false∨h c a=false) λ h=>A4 h).forall k n d
def RR (R:ℕ->ℕ):Prop:=∀ d a b,R a≠0->R b≠0->¬ Al R d a b
lemma ll (d:J)(a c:W):(f4 d a c).r=0:=by cases d<;>rfl
lemma lf (v:Y W):(frz v).map W.s=v.map W.s:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change w.s :: (frz v).map W.s=_;rw[ih];rfl
lemma vx (v:Y W):(frz v).length=v.length:=by have:=congrArg List.length (lf v);simpa using this
lemma gw {v:Y W}{w:W}(d:w∈frz v):∃ w0∈v,w=⟨w0.s,w0.a,w0.b,w0.c,3,w0.p,w0.q,w0.sp0,w0.spN⟩:=by
 induction v with
 | nil=>simp[frz] at d
 | cons u v ih =>
  change w∈(⟨u.s,u.a,u.b,u.c,3,u.p,u.q,u.sp0,u.spN⟩ :: frz v) at d;simp only[A8] at d
  rcases d with rfl|d
  · exact⟨u,by simp,rfl⟩
  · obtain⟨w0,h1,h2⟩:=ih d;exact⟨w0,by simp[h1],h2⟩
lemma vw (v:Y W)(j:ℕ):cnt (frz v) j=cnt v j:=by
 induction v with
 | nil=>rfl
 | cons w v ih=>change fl ⟨w.s,w.a,w.b,w.c,3,w.p,w.q,w.sp0,w.spN⟩ j+cnt (frz v) j=_;rw[ih];rfl
lemma vy {v:Y W}{S:I ℕ}(h:aq v S):aq (frz v) S:=by refine⟨?_,?_⟩<;>rw[lf];exact h.1;exact h.2
lemma vz {P:Y ℕ}{v:Y W}(h:∀ w∈v,WOk P w):∀ w∈frz v,WOk P w:=by intro w hw;obtain⟨w0,d,rfl⟩:=gw hw;have h0:=h w0 d;exact⟨h0.pa,h0.pb,h0.ec,h0.ca,h0.cb⟩
lemma qw {l:ℕ}{v:Y W}(h:∀ w∈v,bv l w.s):∀ w∈frz v,bv l w.s:=by intro w hw;obtain⟨w0,d,rfl⟩:=gw hw;exact h w0 d
lemma qx {l:ℕ}{v:Y W}(h:∀ w∈v,SpOk l w):∀ w∈frz v,SpOk l w:=by intro w hw;obtain⟨w0,d,rfl⟩:=gw hw;have h0:=h w0 d;exact⟨h0.ep,h0.eq,h0.es0,h0.esN⟩
lemma nc {v:Y W}{d:ℕ}(h:∀ w∈v,w.r=0->w.s≤ d):m8 v≤ d:=by
 induction v with
 | nil=>simp[m8]
 | cons w v ih =>
  change(@Bool.rec (λ_=>ℕ) (m8 v) (@Bool.rec (λ_=>ℕ) w.s (m8 v) (Nat.ble w.s (m8 v))) (Nat.beq w.r 0):ℕ)≤ d;have e:=ih λ u hu=>h u (by simp[hu])
  cases hr:Nat.beq w.r 0 with
  | false=>exact e
  | true =>
   have hw:=h w (by simp) (A3 hr)
   cases Nat.ble w.s (m8 v)<;>simpa using (by omega:_)
lemma fj {v:Y W}{w:W}(d:w∈v)(h:w.r=0):w.s≤ m8 v:=by
 induction v with
 | nil=>simp at d
 | cons u v ih =>
  change w.s≤ @Bool.rec (λ_=>ℕ) (m8 v) (@Bool.rec (λ_=>ℕ) u.s (m8 v) (Nat.ble u.s (m8 v))) (Nat.beq u.r 0);simp only[A8] at d
  rcases d with rfl|d
  · rw[h,E0]
    cases hb:Nat.ble w.s (m8 v)
    · exact le_rfl
    · exact G3 hb
  · have e:=ih d
    cases Nat.beq u.r 0
    · exact e
    · cases hb:Nat.ble u.s (m8 v)
      · have:m8 v< u.s:=by by_contra hc;rw[B8 (by omega)] at hb;simp at hb
        change w.s≤ u.s;omega
      · exact e
lemma dy {v:Y W}(h:∀ w∈v,w.r≠0):m8 v=0 :=
 Nat.eq_zero_of_le_zero (nc λ w hw hr=>absurd hr (h w hw))
lemma ab3 (h:ℕ)(f:ℕ->Y W->J)(d:J)(l m g e n z:ℕ)(v:Y W)(j:∀ w∈v,SpOk l w)(go:(X->X->J)->Y X->J) : ju h f d l m g e n z v go=go (n7 (f7 n e (xl h f m g e (Nat.pred n) z v))) (v.map (w3 d l (c9 d l v))):=by
 rw[<-jr j];unfold ju f7
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma af0 {d:ℕ}{f:ℕ->Y W->J}{m g e n z:ℕ}{v:Y W}{a c:W}{j k:J}{s p q x y:ℕ}(t:d< s) : xl d f m g e n z v a c j k s p q x y=mid f m g e n z v a c j k s p q x y:=by
 have hb:Nat.ble s d=false:=E2.2 λ h=>by have:=G3 h;omega
 unfold xl;rw[hb]
lemma tw {d n e:ℕ}{f:ℕ->Y W->J}{m g u z:ℕ}{v:Y W}{a c:W}{k t:J}{s p q x y:ℕ}(j:d< s)(h:f7 n e (xl d f m g e u z v) a c k t s p q x y=false) : f7 n e (mid f m g e u z v) a c k t s p q x y=false:=by
 unfold f7 at h⊢
 cases b1:Nat.ble n e<;>cases b2:Nat.ble (Nat.succ n) e<;>simp only[b1,b2,B3,B4,f0,f1,f2,bR,af0 j] at h⊢<;>exact h
lemma ak0 {R0 R1:ℕ->ℕ}{m T:ℕ}(h3:∀ d a b,(R1 a=0∨R1 b=0)->Al R1 d a b){k t:ℕ}{S:I ℕ}(hl:Live R0 m T k t S)(hm:a0 m T k t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) : Live R1 m T k t S∨∃ k0 d a b S1,k=k0+1∧R1 a≠0∧R1 b≠0∧Bi R0 d a b S S1∧Live R0 m T k0 t S1:=by
 induction hl with
 | stop=>exact A4 .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ
  have n:a^^^m∉C m (Q∪((insert a U:I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[E7,B7,F4] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A4 (A5 (by simp[hx]))
  have h0:a^^^m∉U:=λ h=>n (A4 (A5 (by simp[h])));have j:R1 (a^^^m)=0:=by by_contra h;exact n (A4 (A4 h))
  have h1:a0 m T k t (C m (Q∪((insert (a^^^m) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (A4 (A5 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A5 (A4 (A4 hx))
   · simp only[E7,B7,F4] at hx
     rcases hx with rfl|hx
     · exact A4 rfl
     · exact A5 (A4 (A5 (by simp[hx])))
   · exact A5 (A5 hx)
  rcases ih h1 with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,v⟩,hl1⟩
  · exact A4 (.un h)
  · have nx:x≠a^^^m:=λ e=>hx (e ▸ j);have ny:y≠a^^^m:=λ e=>hy (e ▸ j)
    have h2:a^^^m∈V:=by
     have:a^^^m∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
     ext z;by_cases hz:z=a^^^m
     · subst hz;simp[h0,D3 nx,D3 ny]
     · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A6,hz,G0,G7,ne_eq,H1,true_and] at this⊢
       exact this
    refine A5 ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,v⟩,?_⟩
    · rw[eU];ext z;simp only[A6];grind
    · ext z;simp only[A6];grind
    · refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[E4,C4 h2]
      rw[this];exact hl1
 | @bi k t d0 a b U hab hal0 hl ih =>
  set Q:Set ℕ:={x|R1 x≠0} with hQ;have h4:Bi R0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,hal0⟩
  by_cases hW:R1 a≠0∧R1 b≠0
  · exact A5 ⟨k,d0,a,b,_,rfl,hW.1,hW.2,h4,hl⟩
  have v:Al R1 d0 a b:=h3 _ _ _ (by by_contra hc;push Not at hc;exact hW hc)
  have n:op d0 a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[E7,B7,F4] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A4 (A5 (by simp[hx]))
  have h0:op d0 a b∉U:=λ h=>n (A4 (A5 (by simp[h])));have j:R1 (op d0 a b)=0:=by by_contra h;exact n (A4 (A4 h))
  have h1:a0 m T k t (C m (Q∪((insert (op d0 a b) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (A4 (A5 (by simp))) (A4 (A5 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A5 (A4 (A4 hx))
   · simp only[E7,B7,F4] at hx
     rcases hx with rfl|hx
     · exact A4 rfl
     · exact A5 (A4 (A5 (by simp[hx])))
   · exact A5 (A5 hx)
  rcases ih h1 with h|⟨k0,d,x,y,S1,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
  · exact A4 (.bi hab v h)
  · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ j);have ny:y≠o:=λ e=>hy (e ▸ j)
    have h2:o∈V:=by
     have:o∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase o)):=by
     ext z;by_cases hz:z=o
     · subst hz;simp[h0,D3 nx,D3 ny]
     · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A6,hz,G0,G7,ne_eq,H1,true_and] at this⊢
       exact this
    refine A5 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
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
 | bi hab _ _ ih=>exact .bi hab (fw _ _ _) ih
lemma LiveGt.mono {R:ℕ->ℕ}{e j m T k t:ℕ}{S:I ℕ}(h:LiveGt R j m T k t S)(n:e≤ j):LiveGt R e m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi _ _ d _ _ _ hab hg _ ih=>exact .bi (d:=d) hab (hg.imp id λ hh=>by omega) ih
lemma Live.toGt {R:ℕ->ℕ}(j:RR R){e m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):LiveGt R e m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi k t d a b U hab hal _ ih =>refine .bi hab (A4 ?_) ih;by_contra hc;push Not at hc;exact j d a b hc.1 hc.2 hal
lemma Live.toGt0 {R:ℕ->ℕ}{m T k t:ℕ}{S:I ℕ}(h:Live Z0 m T k t S)(j:a0 m T k t (C m S)):LiveGt R 0 m T k t S:=by
 induction h with
 | stop=>exact .stop
 | @un k t a U h ih =>have hu:Un m a (insert a U) (insert (a^^^m) U):=⟨U,rfl,rfl⟩;exact .un (ih (hu.min h j).2)
 | @bi k t d a b U hab hal h ih =>have hb:Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U):=⟨hab,U,rfl,rfl,hal⟩;have h0:op d a b≠0:=λ e=>hb.fresh h j (by rw[e];simp[C]);exact .bi hab (A5 (by omega)) (ih (hb.min h j).2)
lemma gu {R:ℕ->ℕ}(hR:RR R)(h8:∀ d a b,(R a=0∨R b=0)->Al R d a b){h5 m T:ℕ}{k t:ℕ}{S:I ℕ}(hl:LiveGt R h5 m T k t S)(hm:a0 m T k t (C m ({x|R x≠0}∪(S:Set ℕ)))) : Live R m T k t S∨∃ k0 d a b S1,k=k0+1∧R a≠0∧R b≠0∧h5< op d a b ∧ Bi Z0 d a b S S1∧LiveGt R (op d a b) m T k0 t S1:=by
 induction hl with
 | stop=>exact A4 .stop
 | @un k t a U hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ
  have n:a^^^m∉C m (Q∪((insert a U:I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.toZ0.steps.widen λ x hx=>?_;simp only[E7,B7,F4] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A4 (A5 (by simp[hx]))
  have h1:a^^^m∉U:=λ h=>n (A4 (A5 (by simp[h])));have j:R (a^^^m)=0:=by by_contra h;exact n (A4 (A4 h))
  have v:a0 m T k t (C m (Q∪((insert (a^^^m) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (A4 (A5 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A5 (A4 (A4 hx))
   · simp only[E7,B7,F4] at hx
     rcases hx with rfl|hx
     · exact A4 rfl
     · exact A5 (A4 (A5 (by simp[hx])))
   · exact A5 (A5 hx)
  rcases ih v with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt,⟨hxy,V,e1,rfl,h3⟩,hl1⟩
  · exact A4 (.un h)
  · have nx:x≠a^^^m:=λ e=>hx (e ▸ j);have ny:y≠a^^^m:=λ e=>hy (e ▸ j)
    have h0:a^^^m∈V:=by
     have:a^^^m∈insert x (insert y V):=by rw[<-e1];simp
     simp at this;rcases this with h|h|h
     · exact absurd h.symm nx
     · exact absurd h.symm ny
     · exact h
    have eU:U=insert x (insert y (V.erase (a^^^m))):=by
     ext z;by_cases hz:z=a^^^m
     · subst hz;simp[h1,D3 nx,D3 ny]
     · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[e1]
       simp only[A6,hz,G0,G7,ne_eq,H1,true_and] at this⊢
       exact this
    refine A5 ⟨k0+1,d,x,y,insert a (insert (op d x y) (V.erase (a^^^m))),rfl,hx,hy,hgt,
     ⟨hxy,insert a (V.erase (a^^^m)),?_,?_,h3⟩,?_⟩
    · rw[eU];ext z;simp only[A6];grind
    · ext z;simp only[A6];grind
    · refine .un ?_
      have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[E4,C4 h0]
      rw[this];exact hl1
 | @bi k t d0 a b U hab hgt0 hl ih =>
  set Q:Set ℕ:={x|R x≠0} with hQ;have h7:Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U):=⟨hab,U,rfl,rfl,fw _ _ _⟩
  have n:op d0 a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
   intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.toZ0.steps.widen λ x hx=>?_;simp only[E7,B7,F4] at hx
   rcases hx with rfl|hx
   · exact hg
   · exact A4 (A5 (by simp[hx]))
  have h1:op d0 a b∉U:=λ h=>n (A4 (A5 (by simp[h])));have j:R (op d0 a b)=0:=by by_contra h;exact n (A4 (A4 h))
  have v:a0 m T k t (C m (Q∪((insert (op d0 a b) U:I ℕ):Set ℕ))):=by
   intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=d0) (a:=a) (b:=b) (A4 (A5 (by simp))) (A4 (A5 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
   · exact A5 (A4 (A4 hx))
   · simp only[E7,B7,F4] at hx
     rcases hx with rfl|hx
     · exact A4 rfl
     · exact A5 (A4 (A5 (by simp[hx])))
   · exact A5 (A5 hx)
  by_cases hW:R a≠0∧R b≠0
  · have h2:h5< op d0 a b:=hgt0.resolve_left (by push Not;exact hW)
    rcases ih v with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    · exact A5 ⟨k,d0,a,b,_,rfl,hW.1,hW.2,h2,h7,h.toGt hR⟩
    · have h4:op d x y≠op d0 a b:=by
       intro e;have h9:Bi Z0 d x y (insert (op d0 a b) U) (insert (op d x y) V):=⟨hxy,V,e1,rfl,hal'⟩;exact h9.fresh hl1.toZ0 (v.mono (g8 E3)) (b7 _ _ (by rw[e];simp))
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
         · subst hz;simp[h1,D3 nx,D3 ny]
         · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
           simp only[A6,hz,G0,G7,ne_eq,H1,true_and] at this⊢
           exact this
        refine A5 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
         ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
        · rw[eU];ext z;simp only[A6];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
        · ext z;simp only[A6];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
        · refine .bi (d:=d0) hab (A5 hlt) ?_
          have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E4,<-ho,C4 h0]
          rw[this];exact hl1
      · refine A5 ⟨k0+1,d0,a,b,insert (op d0 a b) U,rfl,hW.1,hW.2,h2,h7,?_⟩;rw[e1];exact .bi (d:=d) hxy (A5 hgt) (hl1.mono (le_of_lt hgt))
  · have h6:R a=0∨R b=0:=by by_contra hc;push Not at hc;exact hW hc
    have h3:Al R d0 a b:=h8 _ _ _ h6
    rcases ih v with h|⟨k0,d,x,y,S1,rfl,hx,hy,hgt1,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
    · exact A4 (.bi hab h3 h)
    · set o:=op d0 a b with ho;have nx:x≠o:=λ e=>hx (e ▸ j);have ny:y≠o:=λ e=>hy (e ▸ j)
      have h0:o∈V:=by
       have:o∈insert x (insert y V):=by rw[<-e1];simp
       simp at this;rcases this with h|h|h
       · exact absurd h.symm nx
       · exact absurd h.symm ny
       · exact h
      have eU:U=insert x (insert y (V.erase o)):=by
       ext z;by_cases hz:z=o
       · subst hz;simp[h1,D3 nx,D3 ny]
       · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
         simp only[A6,hz,G0,G7,ne_eq,H1,true_and] at this⊢
         exact this
      refine A5 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,hgt1,
       ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
      · rw[eU];ext z;simp only[A6];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
      · ext z;simp only[A6];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
      · refine .bi (d:=d0) hab (A4 h6) ?_
        have:insert (op d0 a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E4,<-ho,C4 h0]
        rw[this];exact hl1
lemma ld {R0 R1:ℕ->ℕ}{m T:ℕ}(h1:∀ d a b,(R1 a=0∨R1 b=0)->Al R1 d a b){k t:ℕ}{j:J}{a b:ℕ}{S S1:I ℕ}(h6:R1 a=0∨R1 b=0)(hb:Bi R0 j a b S S1)(hl:Live R0 m T k t S1)(hm:a0 m T (k+1) t (C m ({x|R1 x≠0}∪(S:Set ℕ)))) : Live R1 m T k t S1∨∃ k0 d x y S',k+1=k0+1∧R1 x≠0∧R1 y≠0∧Bi R0 d x y S S'∧Live R0 m T k0 t S':=by
 obtain⟨h2,U,rfl,rfl,n⟩:=hb;set Q:Set ℕ:={x|R1 x≠0} with hQ
 have h0:op j a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
  intro hg;apply hm k t (by omega) (by omega) (by omega);refine hl.steps.widen λ x hx=>?_;simp only[E7,B7,F4] at hx
  rcases hx with rfl|hx
  · exact hg
  · exact A4 (A5 (by simp[hx]))
 have h3:op j a b∉U:=λ h=>h0 (A4 (A5 (by simp[h])));have v:R1 (op j a b)=0:=by by_contra h;exact h0 (A4 (A4 h))
 have h4:a0 m T k t (C m (Q∪((insert (op j a b) U:I ℕ):Set ℕ))):=by
  intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=j) (a:=a) (b:=b) (A4 (A5 (by simp))) (A4 (A5 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
  · exact A5 (A4 (A4 hx))
  · simp only[E7,B7,F4] at hx
    rcases hx with rfl|hx
    · exact A4 rfl
    · exact A5 (A4 (A5 (by simp[hx])))
  · exact A5 (A5 hx)
 rcases ak0 h1 hl h4 with h|⟨k0,d,x,y,S2,rfl,hx,hy,⟨hxy,V,e1,rfl,hal'⟩,hl1⟩
 · exact A4 h
 · set o:=op j a b with ho;have nx:x≠o:=λ e=>hx (e ▸ v);have ny:y≠o:=λ e=>hy (e ▸ v)
   have h5:o∈V:=by
    have:o∈insert x (insert y V):=by rw[<-e1];simp
    simp at this;rcases this with h|h|h
    · exact absurd h.symm nx
    · exact absurd h.symm ny
    · exact h
   have eU:U=insert x (insert y (V.erase o)):=by
    ext z;by_cases hz:z=o
    · subst hz;simp[h3,D3 nx,D3 ny]
    · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
      simp only[A6,hz,G0,G7,ne_eq,H1,true_and] at this⊢
      exact this
   refine A5 ⟨k0+1,d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),rfl,hx,hy,
    ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
   · rw[eU];ext z;simp only[A6];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
   · ext z;simp only[A6];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
   · refine .bi h2 n ?_
     have:insert (op j a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E4,<-ho,C4 h5]
     rw[this];exact hl1
lemma ci {R0:ℕ->ℕ}{m T a k t:ℕ}{d:J}{x y:ℕ}{S S1 S2:I ℕ}(hu:Un m a S S1)(j:a^^^m∉S)(nx:x≠a^^^m)(ny:y≠a^^^m)(hb:Bi R0 d x y S1 S2)(hl:Live R0 m T k t S2) : ∃ S',Bi R0 d x y S S'∧Live R0 m T (k+1) (t+1) S':=by
 obtain⟨U,eS,e⟩:=hu;obtain⟨v,V,e1,e2,hal'⟩:=hb;have n:a^^^m∉U:=λ h=>j (by rw[eS];simp[h])
 have u:a^^^m∈V:=by
  have:a^^^m∈insert x (insert y V):=by rw[<-e1,e];simp
  simp at this;rcases this with h|h|h
  · exact absurd h.symm nx
  · exact absurd h.symm ny
  · exact h
 have eU:U=insert x (insert y (V.erase (a^^^m))):=by
  ext z;by_cases hz:z=a^^^m
  · subst hz;simp[n,D3 nx,D3 ny]
  · have:z∈insert (a^^^m) U ↔ z∈insert x (insert y V):=by rw[<-e,e1]
    simp only[A6,hz,G0,G7,ne_eq,H1,true_and] at this⊢
    exact this
 refine⟨insert a (insert (op d x y) (V.erase (a^^^m))),
  ⟨v,insert a (V.erase (a^^^m)),?_,?_,hal'⟩,?_⟩
 · rw[eS,eU];ext z;simp only[A6];grind
 · ext z;simp only[A6];grind
 · refine .un ?_
   have:insert (a^^^m) (insert (op d x y) (V.erase (a^^^m)))=insert (op d x y) V:=by rw[E4,C4 u]
   rw[this,<-e2];exact hl
lemma StOk.frz {k z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k z v S):StOk P T l k z (frz v) S:=by obtain⟨b,h1,h2,h3⟩:=d.bud;refine⟨vy d.rep,vz d.wok,qw d.good,qx d.spok,b,h1,h2,?_⟩;rw[h3];exact j0 λ j _=>by rw[vw]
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
 ⟨λ d a b S1 k0 e hb hl=>h.1 d a b S1 k0 e (hb.rel λ d a b _=>fw d a b) (hl.rel λ d a b _=>fw d a b),
  λ a S1 k0 t0 e e' hu hl=>h.2 a S1 k0 t0 e e' hu (hl.rel λ d a b _=>fw d a b)⟩
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma or_false' {a b:J}(h:(@Bool.rec (λ_=>J) b true a:J)=false):a=false∧b=false:=by
 clear X
 cases a<;>simp_all
end sound
def rawP : List ℕ:=[0x40037ff70000feffd01ffbff6db77007756ddd5ffdffc000001dddd5dd56dcb6e497db89536e572525cbddc38ae9292eeef05c5d495dde0775c717140000000000000000000000000000000000044fdc5c00b8b74016e2bc924cc00cc0933015f13f14a11633335335000000001fff0000001c00070fff8e03a0003bffe07071007ffc1dd71c5c5aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x5bb800077feefe0016dff8000c3777770460010001ffdffdffdc01d41d59aaed5134b5531dd5114c4c537aa838e26262996ac5c553176d7070574744000000000000000000000000000000012660944cb5996964492d658830d5ccdc1100042c22db2d72bb500510550003ffc0c0000c7ffc4030300fffa0e3818180000307040c7ffdc1c01d1d1cccccccccccccccccccccccccccccccc,0x5bb800077feefe0016c003ff61877770710c005ffc001ffdffc1dc15c15d72cb91a52e5a1db94268689a2f28ba2b4344d7ca81dc1a16f57701d14750000000000000000000000000000000014aa111552eaa5a54524a495d861d5541c420014af4864af4cf055045057ff800060000607ffd018180600000e80c0c03ffe80770607ffddc07401d4f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1b837ff77feefeffd6c000006db007777501dd4000000000001dc014001e06f0340640db5603046d011bc86b90036808e25adc801b58071115d75140000000000000000000000000000000006c09a7999b3333391b660c91b6c01995540555648614648614770050007ffbffd000006d000001b4006fffae000da003ffeb70006d000000075d400ff00ff00ff00ff00ff00ff00ff00ff00,0x183b0000000efeffd6c0000001b00007756ddd5ffdffdffdffc00001dd5db4eda5b7b68018da006d6dc2734120436b6e9b9009081b577677748210000000000000000000000000000000000060cdc041c43b8b8e5b704e080480001995b665733763733763000007757ffbffd6dfff00000001b5b7000000000dadb8000000006d7ffdddd000000ffff0000ffff0000ffff0000ffff0000,0x5bbb7ff00000fe0000dff8006d870700056dc11ffc001ffc001c1dd01d1e38f1c5b7c71b5f1c57000003838200836b6ee3e2dddd4018782220040204000000000000000000000000000000016eedf981e803d3d0037b8f11a6181c0015b7047bc7847bc784607640607ffbffd6dfff6d7ffd5c0000000000000dadbbffeb7775000000000000000ffffffff00000000ffffffff00000000,0x5bbb7ff00000fe00060003ff6c307070056c1c4001ffc001ffc1ddc5c05fc0fe05b7f81b5fe0576d6ddbfc0bbae80000fc001010001f804441000410000000000000000000000000000000016eedfe01f003e3e0187c0fe130c181c015b0717c07f87c07f8066716007ffbffd6dfff6d7ffd5db5b76fffaeeba0000000000000000000000000000ffffffffffffffff0000000000000000]
def xw (e:ℕ × ℕ):ℕ:=rawP.getD e.1 0|||rawP.getD e.2 0
def u9 (E:List (ℕ × ℕ)):List ℕ:=rawP++E.map xw
def six : List (ℕ × ℕ):=[]
def af6 : List ℕ:=u9 six
def FPM : ℕ:=2 ^ 128 - 1
def al2 : ℕ:=2 ^ NN - 1
def TG : ℕ:=0x16eedffddffbbfbff5b7feffdb6ddddddd5b7757ff7ff7ff7ff777757757ffbffd6dfff6d7ffd5db5b76fffaeebadadbbffeb77756d7ffdddd75d5d51517155715171f5f1517377715ff3fff
def kz (Z:Nat):Nat:=Nat.lor (0x1000dffdc5c03fbff407feffdb6ddc01dd5b7757ff7ff14a116777757755b72db925fff254db95c94972fff8e2ba4a4bbffe17175257ffc1dd71c5c5aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa*(Z % 2)) (Nat.lor (0x16ee0945dffbbf9645b7fe58830dddddc1180042c27ff7ff7ff7007507566abffc4d2d54c7ffc4531314fffa0e389898a65ab17154c7ffdc1c15d1d1cccccccccccccccccccccccccccccccc*(Z / 2 % 2)) (Nat.lor (0x16ee1115dffbbfa545b4a4ffd861dddc1c430017ff4867ff7ff077057057ffb2e4694b9687ffd09a1a268bca2e8ad0d13ffea0770687ffddc07451d4f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0*(Z / 4 % 2)) (Nat.lor (0x6e0dffddffbbfbff5b660c91b6c01dddd40775648614648614770050007ffbffd019036d580c11b4046fffae400da023ffeb72006d601c44575d450ff00ff00ff00ff00ff00ff00ff00ff00*(Z / 8 % 2)) (Nat.lor (0x60edc041c43bfbff5b704e0806c0001dd5b7757ff7ff7ff7ff000007757ffbffd6dfff00636801b5b709cd04810dadba6e4024206d7ffdddd208400ffff0000ffff0000ffff0000ffff0000*(Z / 16 % 2)) (Nat.lor (0x16eedffc1e803fbd0037fef11b61c1c0015b7047ff7847ff784707740747ffbffd6dfff6d7ffd5c00000e0e08020dadbbffeb77750061e0888010081ffffffff00000000ffffffff00000000*(Z / 32 % 2)) (Nat.lor (0x16eedffc1f003fbe0187c0ffdb0c1c1c015b0717c07ff7c07ff077717017ffbffd6dfff6d7ffd5db5b76fffaeeba00003f0004040007e01110400104ffffffffffffffff0000000000000000*(Z / 64 % 2)) (Nat.lor (0x3fffbb023ffff4748bfe91d436db33ff33f6ccfea0ec0ffffffccccaccaffffffffe091ffffffe3fff8f088f1fc5fffc4443f8f8eff8887e228e3a3a55555555555555555555555555555555*(Z / 128 % 2)) (Nat.lor (0x2d99ffff34a6697ffb6d29fffcf2a3323eefffbfffd24d28d44affaefaafffc4abf3ffff388abbfcfcff2155f1c7e7e7ffffcf8fbf3a24a3e3fe2e2e33333333333333333333333333333333*(Z / 256 % 2)) (Nat.lor (0x2b55fffead155a7ffadfff6a279e2aabe3bdffeb50fffb50b30faafbafa8a37fff9ffff9f891afe7e7f9fffff17f3f3fca0d7f88f9fa42a23f8bfe2b0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f*(Z / 512 % 2)) (Nat.lor (0x393f6586664ccccc6e4fffffe493fe66aabfaaaffffffffffff88ffafff87e43f2fffff92fffffe4bff90de51fff25ffc76948fff92fffffff8a2bff00ff00ff00ff00ff00ff00ff00ff00ff*(Z / 1024 % 2)) (Nat.lor (0x39f33ffffffc47471a4fffffffb7fffe66a499a8cc89c8cc89cfffff88a892c49692125fffffffe4a48fffffffff25247ffffffff92a226222ffffff0000ffff0000ffff0000ffff0000ffff*(Z / 2048 % 2)) (Nat.lor (0x29112067ffffc2ffffc847ffe59e7e3ffea48fb843fff843fff9f89bf9f871c38e920e392838ea3fffffffffffff252447074888afffffffffffffff00000000ffffffff00000000ffffffff*(Z / 4096 % 2)) (0x2911201fffffc1fffe7fff01ecf3e7e3fea4f8efff807fff807f998e9ff80fc07e9201f92807ea24a48900fd1145ffffffffffffffffffffffffffff0000000000000000ffffffffffffffff*(Z / 8192 % 2))))))))))))))
def lz (Z:ℕ):ℕ:=Nat.land AA (Nat.xor (kz Z) al2)
def fz (Z:ℕ):ℕ:=Nat.land FPM (Nat.xor (kz Z) al2)
def mz (Z:ℕ):ℕ:=Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z:ℕ):ℕ:=Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma al1 : AA&&&TG=AA:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma al4 : TG< 2 ^ NN:=by decide +kernel
lemma x3 (Z i:ℕ)(h:(lz Z).testBit i=true):Lg NN (mz Z) (tz Z) i∧AA.testBit i=true:=by
 have hA:AA.testBit i=true:=by simp only[lz,nl,A2,B1] at h;exact h.1
 have hT:TG.testBit i=true:=by have:=congrArg (λ x=>x.testBit i) al1;simp[hA] at this;exact this
 have m1:(mz Z).testBit i=true:=by simp[mz,no,h]
 have m2:(mz Z).testBit (NN+i)=true:=by simp only[mz,no,C6,Nat.shiftLeft_eq,F8];right;change(lz Z <<< NN).testBit (NN+i)=true;rw[H4];simp[h]
 refine⟨⟨m1,m2,?_,?_⟩,hA⟩
 · simp only[tz,nl,A2,hT,m1];rfl
 · simp only[tz,nl,A2];rw[H9 (lt_of_lt_of_le al4 (M1 (by omega) (by omega)))];rfl
def ia (w o:ℕ)(s:ℕ × ℕ):Bool := Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) 0||Nat.beq ((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ab9 : af6.all (λ w=>sb.all (ia w 0)&&sc.all (ia w NN))=true:=by decide +kernel
lemma kf {w o:ℕ}{s:ℕ × ℕ}(h:ia w o s=true){i j:ℕ}(e:s.1< i)(k:i< s.2)(n:s.1< j)(t:j< s.2) : w.testBit (o+i)=w.testBit (o+j):=by
 have d:∀ i,s.1< i->i< s.2->w.testBit (o+i)=((w >>> (o+s.1+1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1):=by intro i e k;rw[K1,D7,show o+s.1+1+(i - s.1 - 1)=o+i by omega];simp[show i - s.1 - 1< s.2 - s.1 - 1 by omega]
 rw[d i e k,d j n t];simp only[ia,F8,J9] at h
 rcases h with h|h<;>rw[h]
 · simp
 · rw[Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one];simp[show i - s.1 - 1< s.2 - s.1 - 1 by omega,show j - s.1 - 1< s.2 - s.1 - 1 by omega]
lemma er {w:ℕ}(d:w∈af6)(Z:ℕ):bv (lz Z) (w&&&mz Z):=by
 have h:=C8.1 ab9 w d;simp only[B1,C8] at h;refine⟨λ i j hij h1 h2=>?_,λ i j hij h1 h2=>?_⟩<;>obtain⟨s,hs,a1,a2,a3,a4⟩:=hij
 · have:=kf (h.1 s hs) a1 a2 a3 a4;simp only[Nat.zero_add] at this;rw[A2,A2,this,(x3 Z i h1).1.1,(x3 Z j h2).1.1]
 · have:=kf (h.2 s hs) a1 a2 a3 a4;rw[A2,A2,this,(x3 Z i h1).1.2.1,(x3 Z j h2).1.2.1]
noncomputable section
def pL (L:List ℕ):ℕ:=@List.rec _ (λ_=>ℕ) 0 (λ d _ ih=>Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma wh (d:ℕ)(L:Y ℕ):pL (d :: L)=2 ^ 5*pL L+d:=by change(pL L <<< 5)+d=_;rw[Nat.shiftLeft_eq];ring
lemma wj (L:Y ℕ):pL L=pk L.length (λ j=>L.getD j 0):=by
 induction L with
 | nil=>simp[pL,pk]
 | cons d L ih =>rw[wh,ih,pk,pk,G6,Finset.sum_range_succ',Finset.mul_sum];simp only[Nat.mul_zero,pow_zero,mul_one,List.getD_cons_zero,List.getD_cons_succ];congr 1;refine Finset.sum_congr rfl λ j _=>?_;rw[show 5*(j+1)=5*j+5 by ring,pow_add];ring
lemma ab7 {L:Y ℕ}(h:∀ d∈L,d≤ 1):∀ i,(pL L).testBit i=true ↔ (i % 5=0∧i / 5< L.length∧L.getD (i / 5) 0=1):=by
 induction L with
 | nil=>intro i;simp[pL]
 | cons d L ih =>
  intro i;have hd:=h d (by simp);have ih:=ih λ x hx=>h x (by simp[hx]);rw[wh,J1 _ (by omega)]
  split_ifs with hi
  · have:i / 5=0:=by omega
    rw[this]
    rcases L1 i with rfl|hp
    · interval_cases d<;>simp
    · constructor
      · intro hb;have:d.testBit i=false:=H9 (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)));rw[this] at hb;simp at hb
      · intro hb;omega
  · rw[ih,show i / 5=(i - 5) / 5+1 by omega];simp only[G6,List.getD_cons_succ];constructor
    · rintro ⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
    · rintro ⟨a,b,c⟩;exact⟨by omega,by omega,c⟩
lemma wi {L:Y ℕ}(h:∀ d∈L,d≤ 1):jl L.length (pL L):=λ i hi=>by
 have:=(ab7 h i).1 hi;exact⟨this.1,this.2.1⟩
def fb (b:Bool):ℕ:=bif b then 1 else 0
def yp (l:ℕ)(P:List ℕ)(s:ℕ):W:=tu l s (pL (P.map λ n=>fb (Nat.beq (Nat.land s n) 0))) (pL (P.map λ n=>fb (Nat.beq (Nat.land s n) n))) (Nat.lor (pL (P.map λ n=>fb (Nat.beq (Nat.land s n) 0))) (pL (P.map λ n=>fb (Nat.beq (Nat.land s n) n)))) 3
lemma jq (l:ℕ)(P:Y ℕ)(s:ℕ):SpOk l (yp l P s):=xn l _ _ _ _ _
lemma tv (l:ℕ)(P:Y ℕ)(s:ℕ):WOk P (yp l P s):=by
 have e:∀ f:ℕ->J,∀ d∈P.map (λ n=>fb (f n)),d≤ 1:=by intro f d hd;simp only[B2] at hd;obtain⟨n,_,rfl⟩:=hd;cases f n<;>simp[fb]
 have bt:∀ f:ℕ->J,∀ j< P.length,(pL (P.map λ n=>fb (f n))).testBit (5*j)=true->f (P.getD j 0)=true:=by
  intro f j hj h;have h:=((ab7 (e f) _).1 h).2.2;rw[show 5*j / 5=j by omega,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj] at h;rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj];simp at h⊢
  cases hf:f P[j]<;>simp[fb,hf] at h⊢
 refine⟨?_,?_,rfl,λ j hj h=>?_,λ j hj h=>?_⟩
 · have:=wi (e λ n=>Nat.beq (Nat.land s n) 0);rwa[G5] at this
 · have:=wi (e λ n=>Nat.beq (Nat.land s n) n);rwa[G5] at this
 · exact A3 (bt (λ n=>Nat.beq (Nat.land s n) 0) j hj h)
 · exact A3 (bt (λ n=>Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def fv (o:W)(v:List W):List W:=@List.rec _ (λ_=>List W) [o] (λ w t ih=>@Bool.rec (λ_=>List W) (w :: ih) (@Bool.rec (λ_=>List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def ez (l:ℕ)(P:List ℕ)(m:ℕ)(L:List ℕ):List W:=@List.rec _ (λ_=>List W) [] (λ w _ ih=>@Bool.rec (λ_=>List W) (@Bool.rec (λ_=>List W) (fv (yp l P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def yn (v:List W):(List W->Bool)->Bool:=@List.rec _ (λ_=>(List W->Bool)->Bool) (λ h=>h []) (λ w _ ih h=>st w.s λ s=>st w.a λ a=>st w.b λ b=>st w.c λ c=>st w.p λ p=>st w.q λ q=>st w.sp0 λ s0=>st w.spN λ sN=>ih λ r=>h (⟨s,a,b,c,w.r,p,q,s0,sN⟩ :: r)) v
def x8 (d:Bool)(l:ℕ)(v:List W):ℕ->(List W->Bool)->Bool:=@List.rec _ (λ_=>ℕ->(List W->Bool)->Bool) (λ c h=>@Bool.rec (λ_=>Bool) false (h []) (Nat.beq c l)) (λ w t ih c h=>@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true (st (Nat.lor c (sp d l w.s)) λ c=>ih c λ r=>h (w :: r))) v
def dp (v:List W):ℕ:=@List.rec _ (λ_=>ℕ) 0 (λ w _ ih=>Nat.add w.c ih) v
def MM : ℕ:=227
def hb (H x:ℕ):Bool:=Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def eg (H:ℕ)(h:X->X->Bool)(xs:List X):Bool := @List.rec _ (λ_=>Bool) false (λ a r ih=>@Bool.rec (λ_=>Bool) ih true (m5 (λ x=>@Bool.rec (λ_=>Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def qz (p:ℕ)(v:List W):Bool:=@Bool.rec (λ_=>Bool) (@List.rec _ (λ_=>Bool) false (λ w _ ih=>@Bool.rec (λ_=>Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def dz (H:Nat)(f:Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) false (mid f m g e n z v a c oa oc s p q x y) (hb H s)
def ai (H:Nat)(f:Nat->List W->Bool)(d:Bool)(l m g e n z:Nat)(v:List W)(go:(X->X->Bool)->List X->Bool):Bool := (λ h=>(λ xs=>@Bool.rec (λ_=>Bool) (go (n7 (f0 h)) xs) (@Bool.rec (λ_=>Bool) (go (n7 (f1 h)) xs) (go (n7 (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e)) (mkX d l (es d l v) v)) (dz H f m g e (Nat.pred n) z v)
end
lemma v8 (v:Y W):∀ h,yn v h=h v:=by
 induction v with
 | nil=>intro h;rfl
 | cons w t ih =>intro h;change st w.s (λ s=>st w.a (λ a=>st w.b (λ b=>st w.c (λ c=>st w.p (λ p=>st w.q (λ q=>st w.sp0 (λ s0=>st w.spN (λ sN=>yn t λ r=>h (⟨s,a,b,c,w.r,p,q,s0,sN⟩ :: r)))))))))=h (w :: t);simp only[l6];rw[ih]
lemma z9 {d:J}{l:ℕ}{v:Y W}:∀ {c:ℕ} {h:Y W->J},(∀ i,c.testBit i=true->l.testBit i=true)->x8 d l v c h=false -> ∀ r,r.Sublist v->(∀ i,l.testBit i=true->c.testBit i=true∨(cov d l r).testBit i=true)->h r=false:=by
 induction v with
 | nil =>
  intro c h hcl hh r hr hcov;have t:=List.sublist_nil.1 hr;subst t
  have k:Nat.beq c l=true:=by
   rw[J9];apply A7;intro i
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
  change(@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (x8 d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
   (st (Nat.lor c (sp d l w.s)) λ c=>x8 d l v c λ r=>h (w :: r)):J)=false at hh
  rw[bR,bR,l6] at hh
  cases h1:x8 d l v (Nat.lor c (sp d l w.s)) (λ r=>h (w :: r)) with
  | true=>rw[h1] at hh;simp at hh
  | false =>
   rw[h1,B3] at hh
   have j:∀ i,(cov d l v).testBit i=true->l.testBit i=true:=by intro i hi;obtain⟨w',_,hw'⟩:=(m9 _ _ _ _).1 hi;rw[c8,B1] at hw';exact hw'.1
   cases hr with
   | cons _ hr =>
    have:Nat.beq (Nat.lor c (cov d l v)) l=true:=by
     rw[J9];apply A7;intro i;rw[no,C6]
     cases e:l.testBit i with
     | false =>
      by_contra hc;rw[G2,F8] at hc
      rcases hc with h|h
      · rw[hcl i h] at e;simp at e
      · rw[j i h] at e;simp at e
     | true =>
      rcases hcov i e with h|h
      · rw[h];rfl
      · obtain⟨w',hw',h2⟩:=(m9 _ _ _ _).1 h;rw[(m9 d l i v).2 ⟨w',hr.subset hw',h2⟩];simp
    rw[this,B4] at hh;exact ih hcl hh r hr hcov
   | cons_cons _ hr =>
    rename_i r'
    refine ih (c:=Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
    · intro i hi;rw[no,C6,F8] at hi
      rcases hi with h|h
      · exact hcl i h
      · rw[c8,B1] at h;exact h.1
    · intro i hi;rw[no,C6,F8]
      rcases hcov i hi with h|h
      · exact A4 (A4 h)
      · change(Nat.lor (sp d l w.s) (cov d l r')).testBit i=true at h;rw[no,C6,F8] at h
        rcases h with h|h
        · exact A4 (A5 h)
        · exact A5 h
lemma wp (o w:W)(t:Y W):fv o (w :: t)=bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: fv o t:=by
 change @Bool.rec (λ_=>Y W) (w :: fv o t) (@Bool.rec (λ_=>Y W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)=_
 cases Nat.ble w.s o.s<;>cases Nat.beq o.s w.s<;>rfl
def Srt (v:List W):Prop:=v.Pairwise (λ a b=>b.s< a.s)
lemma wq {o:W}{v:Y W}(j:Srt v):Srt (fv o v)∧(∀ w∈fv o v,w=o∨w∈v) ∧ (∃ w∈fv o v,w.s=o.s)∧∀ w∈v,w∈fv o v:=by
 induction v with
 | nil=>exact⟨List.pairwise_singleton _ _,by simp[fv],⟨o,by simp[fv],rfl⟩,by simp⟩
 | cons x t ih =>
  have hp:=D5.1 j;obtain⟨i1,i2,i3,i4⟩:=ih hp.2;rw[wp]
  cases h1:Nat.ble x.s o.s with
  | true =>
   have k:=G3 h1
   cases h2:Nat.beq o.s x.s with
   | true=>exact⟨j,λ w hw=>A5 hw,⟨x,by simp,(A3 h2).symm⟩,λ w hw=>hw⟩
   | false =>
    have n:o.s≠x.s:=λ e=>by rw[e,E0] at h2;simp at h2
    refine⟨D5.2 ⟨λ w hw=>?_,j⟩,λ w hw=>by simpa using hw,⟨o,by simp,rfl⟩,λ w hw=>by simp at hw⊢;grind⟩
    simp only[A8] at hw
    rcases hw with rfl|hw
    · omega
    · have:=hp.1 w hw;omega
  | false =>
   have d:o.s< x.s:=by by_contra hc;rw[B8 (by omega)] at h1;simp at h1
   refine⟨D5.2 ⟨λ w hw=>?_,i1⟩,λ w hw=>?_,?_,λ w hw=>?_⟩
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
     · exact A5 (i4 w hw)
lemma iu (l:ℕ)(P:Y ℕ)(m:ℕ)(L:Y ℕ):Srt (ez l P m L)∧(∀ w∈ez l P m L,∃ x∈L,w=yp l P (x&&&m)) ∧ ∀ x∈L,x&&&m≠0->x&&&m≠m->∃ w∈ez l P m L,w.s=x&&&m:=by
 induction L with
 | nil=>exact⟨List.Pairwise.nil,by simp[ez],by simp⟩
 | cons y L ih =>
  obtain⟨i1,i2,i3⟩:=ih
  have e:ez l P m (y :: L)=bif Nat.beq (Nat.land y m) 0 then ez l P m L else bif Nat.beq (Nat.land y m) m then ez l P m L else fv (yp l P (Nat.land y m)) (ez l P m L):=by
   change @Bool.rec (λ_=>Y W) (@Bool.rec (λ_=>Y W) (fv (yp l P (Nat.land y m)) (ez l P m L)) (ez l P m L) (Nat.beq (Nat.land y m) m)) (ez l P m L) (Nat.beq (Nat.land y m) 0)=_
   cases Nat.beq (Nat.land y m) 0<;>cases Nat.beq (Nat.land y m) m<;>rfl
  have d:∀ w∈ez l P m L,∃ x∈y :: L,w=yp l P (x&&&m):=λ w hw=>by
   obtain⟨x,hx,e⟩:=i2 w hw;exact⟨x,by simp[hx],e⟩
  rw[e]
  cases h1:Nat.beq (Nat.land y m) 0 with
  | true =>
   refine⟨i1,d,λ x hx h2 h3=>?_⟩;simp only[A8] at hx
   rcases hx with rfl|hx
   · exact absurd (A3 h1) h2
   · exact i3 x hx h2 h3
  | false =>
   cases j:Nat.beq (Nat.land y m) m with
   | true =>
    refine⟨i1,d,λ x hx h2 h3=>?_⟩;simp only[A8] at hx
    rcases hx with rfl|hx
    · exact absurd (A3 j) h3
    · exact i3 x hx h2 h3
   | false =>
    obtain⟨j1,j2,j3,j4⟩:=wq (o:=yp l P (Nat.land y m)) i1;refine⟨j1,λ w hw=>?_,λ x hx h2 h3=>?_⟩
    · rcases j2 w hw with rfl|h
      · exact⟨y,by simp,rfl⟩
      · exact d w h
    · simp only[A8] at hx
      rcases hx with rfl|hx
      · exact j3
      · obtain⟨w,hw,e⟩:=i3 x hx h2 h3;exact⟨w,j4 w hw,e⟩
lemma ni {H:ℕ}{h:X->X->J}{e:Y X}(d:eg H h e=false) : e.Pairwise (λ a b=>hb H (a.s+b.s)=true->h a b=false):=by
 induction e with
 | nil=>simp
 | cons a r ih =>
  change(@Bool.rec (λ_=>J) (eg H h r) true
   (m5 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r):J)=false at d
  rw[bR] at d;rw[D5];constructor
  · intro b hbm hi
    have h1:m5 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r=false:=by
     revert d
     cases m5 (λ x=>@Bool.rec (λ_=>J) false (h a x) (hb H (Nat.add a.s x.s))) r<;>simp
    have h2:=j7 h1 b hbm;beta_reduce at h2;rw[bR] at h2;have h3:hb H (Nat.add a.s b.s)=true:=hi;rwa[h3,B4] at h2
  · apply ih;revert d;cases eg H h r<;>simp
def mFull (M:List (ℕ × ℕ)):Bool:=(List.range MM).all (λ r=>M.any (λ p=>hb p.1 r))&&M.any (λ p=>Nat.beq p.2 1)
lemma ak3 (H x:ℕ):hb H x=hb H (x % MM):=by unfold hb;change Nat.beq ((H >>> (x % MM))&&&1) 1=Nat.beq ((H >>> (x % MM % MM))&&&1) 1;rw[Nat.mod_mod]
lemma Live.toZ0 {R:ℕ->ℕ}{m T k t:ℕ}{S:I ℕ}(h:Live R m T k t S):Live Z0 m T k t S:=by
 induction h with
 | stop=>exact .stop
 | un _ ih=>exact .un ih
 | @bi _ _ d _ _ _ hab _ _ ih=>exact .bi (d:=d) hab (fw _ _ _) ih
lemma uc (H:ℕ)(f:ℕ->Y W->J)(d:J)(l m g e n z:ℕ)(v:Y W)(h:∀ w∈v,SpOk l w)(go:(X->X->J)->Y X->J) : ai H f d l m g e n z v go=go (n7 (f7 n e (dz H f m g e (Nat.pred n) z v))) (v.map (w3 d l (c9 d l v))):=by
 rw[<-jr h];unfold ai f7
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma xm {H:ℕ}{f:ℕ->Y W->J}{m g e n z:ℕ}{v:Y W}{a c:W}{d h:J}{s p q x y:ℕ}(j:hb H s=true) : dz H f m g e n z v a c d h s p q x y=mid f m g e n z v a c d h s p q x y:=by unfold dz;rw[j]
lemma nf {H n e:ℕ}{f:ℕ->Y W->J}{m g k z:ℕ}{v:Y W}{a c:W}{d j:J}{s p q x y:ℕ}(t:hb H s=true)(h:f7 n e (dz H f m g e k z v) a c d j s p q x y=false) : f7 n e (mid f m g e k z v) a c d j s p q x y=false:=by
 unfold f7 at h⊢
 cases b1:Nat.ble n e<;>cases b2:Nat.ble (Nat.succ n) e<;>simp only[b1,b2,B3,B4,f0,f1,f2,bR,xm t] at h⊢<;>exact h
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
end sound
def WZ (E:List (ℕ × ℕ))(Z:ℕ):Set ℕ:={x|∃ w∈u9 E,x=w&&&mz Z}
def Imp (E:List (ℕ × ℕ))(Z L:ℕ):Prop:=∀ q< L,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q:List (ℕ × ℕ)):List ℕ:=Q.map (λ e=>mz e.1)
def pOk (Z:ℕ)(Q:List (ℕ × ℕ)):Bool:=!Nat.beq (tz Z) 0&&!Nat.beq (tz Z) (mz Z)&&Q.all (λ e=>Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) && !Nat.beq (tz e.1) 0&&!Nat.beq (tz e.1) (mz e.1))
def pwr (E:List (ℕ × ℕ))(Z:ℕ):ℕ:=(E.map λ e=>Nat.land (xw e) (mz Z)).headD 0
lemma ap {Z Z':ℕ}(h:mz Z'&&&mz Z=mz Z'):tz Z&&&mz Z'=tz Z':=by simp only[tz,nl,C0];rw[G4 (mz Z),h]
lemma yu {E:Y (ℕ × ℕ)}{Z Z':ℕ}(h:mz Z'&&&mz Z=mz Z'){S:I ℕ}(d:(S:Set ℕ)⊆WZ E Z):Im (mz Z') S⊆WZ E Z':=by rintro x ⟨y,hy,rfl⟩;obtain⟨w,hw,rfl⟩:=d hy;exact⟨w,hw,by simp only[C0];rw[G4 (mz Z),h]⟩
lemma nt {P:Y ℕ}{v:Y W}(d:∀ w∈v,WOk P w):dp v=pk P.length (cnt v):=by
 induction v with
 | nil=>simp[dp,pk,cnt]
 | cons w v ih =>change w.c+dp v=_;rw[ih λ x hx=>d x (by simp[hx]),jf (d w (by simp)),um];exact j0 λ j _=>by rw[m6]
lemma ak8 (Q:Y (ℕ × ℕ))(K:ℕ):pL (Q.map λ e=>16+(K - e.2))=pk (PZ Q).length (λ j=>16+(K - (Q.getD j (0,K)).2)):=by rw[wj,PZ,G5,G5];refine j0 λ j hj=>?_;simp only[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
open Classical in
noncomputable def RZ (E:List (ℕ × ℕ))(Z:ℕ):ℕ->ℕ:=λ s=>if s∈WZ E Z then 3 else 0
lemma iq (E:Y (ℕ × ℕ))(Z:ℕ):{x|RZ E Z x≠0}=WZ E Z:=by ext x;simp only[RZ,Set.mem_setOf_eq];split_ifs with h<;>simp[h]
lemma yv (E:Y (ℕ × ℕ))(Z:ℕ):RR (RZ E Z):=by
 intro d a b ha hb h
 have h3:∀ x,RZ E Z x≠0->RZ E Z x=3:=by
  intro x hx;unfold RZ at hx⊢;split_ifs at hx⊢ with h
  · rfl
  · simp at hx
 unfold Al at h;rw[h3 a ha,h3 b hb] at h
 cases d<;>simp at h
lemma qe (E:Y (ℕ × ℕ))(Z:ℕ):∀ d a b,(RZ E Z a=0∨RZ E Z b=0)->Al (RZ E Z) d a b:=by
 intro d a b h;unfold Al
 rcases h with h|h<;>rw[h]<;>simp
lemma mx {p:ℕ}{v:Y W}(h:p=0∨∃ w∈v,w.s=p):qz p v=true:=by
 unfold qz;rw[bR]
 rcases h with rfl|⟨w,hw,rfl⟩
 · rfl
 · have:(@List.rec _ (λ_=>J) false (λ w' _ ih=>@Bool.rec (λ_=>J) ih true (Nat.beq w'.s w.s)) v:J)=true:=by
    induction v with
    | nil=>simp at hw
    | cons x v ih =>
     change(@Bool.rec (λ_=>J) (@List.rec _ (λ_=>J) false (λ w' _ ih=>@Bool.rec (λ_=>J) ih true (Nat.beq w'.s w.s)) v:J) true (Nat.beq x.s w.s):J)=true;rw[bR];simp only[A8] at hw
     rcases hw with rfl|hw
     · rw[E0];rfl
     · rw[ih hw];cases Nat.beq x.s w.s<;>rfl
   rw[this];cases Nat.beq w.s 0<;>rfl
lemma jz {E:Y (ℕ × ℕ)}(j:∀ e∈E,e∈six){w:ℕ}(d:w∈u9 E):w∈af6:=by
 simp only[af6,u9,C3,B2] at d⊢
 rcases d with h|⟨e,he,rfl⟩
 · exact A4 h
 · exact A5 ⟨e,j e he,rfl⟩
lemma Live.map_perm {m T:ℕ}(P:ℕ->ℕ)(e:∀ x,P (P x)=x)(u:∀ d a b,P (op d a b)=op d (P a) (P b))(n:∀ a,P (a^^^m)=P a^^^m)(v:P T=T) : ∀ {k t:ℕ} {S:I ℕ},Live Z0 m T k t S->Live Z0 m T k t (S.image P):=by
 have j:Function.Injective P:=λ x y h=>by have:=congrArg P h;rwa[e,e] at this
 intro k t S hl
 induction hl with
 | stop=>rw[Finset.image_singleton,v];exact .stop
 | @un k t a U _ ih =>rw[E5];refine .un ?_;rw[<-n,<-E5];exact ih
 | @bi k t d a b U hab _ _ ih =>rw[E5,E5];refine .bi (d:=d) (j.ne hab) (fw _ _ _) ?_;rw[<-u,<-E5];exact ih
lemma bw {R:ℕ->ℕ}(hR:RR R)(h6:∀ d a b,(R a=0∨R b=0)->Al R d a b){m T k t:ℕ}{j:J}{a b:ℕ}{S S1:I ℕ}(hW:R a≠0∧R b≠0)(h7:Bi Z0 j a b S S1)(h3:Live Z0 m T k t S1)(hm:a0 m T (k+1) t (C m ({x|R x≠0}∪(S:Set ℕ)))) : ∃ d x y S',R x≠0∧R y≠0∧op d x y≤ op j a b∧Bi Z0 d x y S S'∧LiveGt R (op d x y) m T k t S':=by
 obtain⟨h0,U,rfl,rfl,_⟩:=h7;have n:Bi Z0 j a b (insert a (insert b U)) (insert (op j a b) U):=⟨h0,U,rfl,rfl,fw _ _ _⟩;set Q:Set ℕ:={x|R x≠0} with hQ
 have h2:op j a b∉C m (Q∪((insert a (insert b U):I ℕ):Set ℕ)):=by
  intro hg;apply hm k t (by omega) (by omega) (by omega);refine h3.steps.widen λ x hx=>?_;simp only[E7,B7,F4] at hx
  rcases hx with rfl|hx
  · exact hg
  · exact A4 (A5 (by simp[hx]))
 have h9:op j a b∉U:=λ h=>h2 (A4 (A5 (by simp[h])));have h1:R (op j a b)=0:=by by_contra h;exact h2 (A4 (A4 h))
 have h5:a0 m T k t (C m (Q∪((insert (op j a b) U:I ℕ):Set ℕ))):=by
  intro q u hu hq hqt hs;refine hm (q+1) u hu (by omega) (by omega) (.bi (d:=j) (a:=a) (b:=b) (A4 (A5 (by simp))) (A4 (A5 (by simp))) (hs.widen ?_));rintro x ((hx|hx)|hx)
  · exact A5 (A4 (A4 hx))
  · simp only[E7,B7,F4] at hx
    rcases hx with rfl|hx
    · exact A4 rfl
    · exact A5 (A4 (A5 (by simp[hx])))
  · exact A5 (A5 hx)
 have h4:LiveGt R 0 m T k t (insert (op j a b) U):=h3.toGt0 (h5.mono (g8 E3))
 rcases gu hR h6 h4 h5 with h|⟨k0,d,x,y,S2,hk0,hx,hy,_,⟨hxy,V,e1,rfl,hal'⟩,hl2⟩
 · exact⟨j,a,b,insert (op j a b) U,hW.1,hW.2,le_rfl,n,h.toGt hR⟩
 · have v:op d x y≠op j a b:=by
    intro e;have h8:Bi Z0 d x y (insert (op j a b) U) (insert (op d x y) V):=⟨hxy,V,e1,rfl,hal'⟩;have q0:a0 m T (k0+1) t (C m (Q∪((insert (op j a b) U:I ℕ):Set ℕ))):=by rwa[<-hk0]
    exact h8.fresh hl2.toZ0 (q0.mono (g8 E3)) (b7 _ _ (by rw[e];simp))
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
      · subst hz;simp[h9,D3 nx,D3 ny]
      · have:z∈insert o U ↔ z∈insert x (insert y V):=by rw[e1]
        simp only[A6,hz,G0,G7,ne_eq,H1,true_and] at this⊢
        exact this
     refine⟨d,x,y,insert a (insert b (insert (op d x y) (V.erase o))),hx,hy,le_of_lt hlt,
      ⟨hxy,insert a (insert b (V.erase o)),?_,?_,hal'⟩,?_⟩
     · rw[eU];ext z;simp only[A6];constructor<;>(rintro (h|h|h|h|h)<;>simp only[h,true_or,or_true])
     · ext z;simp only[A6];constructor<;>(rintro (h|h|h|h)<;>simp only[h,true_or,or_true])
     · subst hk0;refine .bi (d:=j) h0 (A5 hlt) ?_
       have:insert (op j a b) (insert (op d x y) (V.erase o))=insert (op d x y) V:=by rw[E4,<-ho,C4 q1]
       rw[this];exact hl2
   · refine⟨j,a,b,insert (op j a b) U,hW.1,hW.2,le_rfl,n,?_⟩;subst hk0;rw[e1];exact .bi (d:=d) hxy (A5 hgt) (hl2.mono (le_of_lt hgt))
lemma se {Z:ℕ}(P:ℕ->ℕ)(j:∀ x,P (P x)=x)(h3:∀ d a b,P (op d a b)=op d (P a) (P b))(q3:∀ a,P (a^^^mz Z)=P a^^^mz Z)(hT:P (tz Z)=tz Z)(h1:∀ x∈WZ [] Z,P x∈WZ [] Z){k t:ℕ}{S:I ℕ}(hS:(S:Set ℕ)⊆WZ [] Z)(hl:Live Z0 (mz Z) (tz Z) k t S)(q1:a0 (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z))) : (∃ S0:I ℕ,(S0:Set ℕ)⊆WZ [] Z∧Live (RZ [] Z) (mz Z) (tz Z) k t S0) ∨ (∃ S0:I ℕ,(S0:Set ℕ)⊆WZ [] Z∧∃ k0 d a b S1,k=k0+1 ∧ a∈WZ [] Z∧b∈WZ [] Z∧op d a b≤ P (op d a b) ∧ Bi Z0 d a b S0 S1∧LiveGt (RZ [] Z) (op d a b) (mz Z) (tz Z) k0 t S1):=by
 classical
 by_cases h4:∃ S0:I ℕ,(S0:Set ℕ)⊆WZ [] Z∧Live (RZ [] Z) (mz Z) (tz Z) k t S0
 · exact A4 h4
 · right
   have h0:∀ S0:I ℕ,(S0:Set ℕ)⊆WZ [] Z ->
     a0 (mz Z) (tz Z) k t (C (mz Z) ({x|RZ [] Z x≠0}∪(S0:Set ℕ))):=by
    intro S0 n;refine q1.mono (g8 ?_);rw[iq];exact L7 Set.Subset.rfl n
   have e:∀ x,RZ [] Z x≠0 ↔ x∈WZ [] Z:=by intro x;change x∈{y|RZ [] Z y≠0} ↔ x∈WZ [] Z;rw[iq]
   let Qbi:ℕ->Prop:=λ g =>
    ∃ S0:I ℕ,(S0:Set ℕ)⊆WZ [] Z∧∃ k0 d a b S1,k=k0+1 ∧
     a∈WZ [] Z∧b∈WZ [] Z∧op d a b=g ∧
     Bi Z0 d a b S0 S1∧LiveGt (RZ [] Z) g (mz Z) (tz Z) k0 t S1
   have h2:∃ g,Qbi g:=by
    have q8:LiveGt (RZ [] Z) 0 (mz Z) (tz Z) k t S:=hl.toGt0 (q1.mono (g8 hS))
    rcases gu (yv [] Z) (qe [] Z) q8 (h0 S hS) with hR|⟨k0,d,a,b,S1,hk,ha,hb,_,u,v⟩
    · exact absurd ⟨S,hS,hR⟩ h4
    · exact⟨op d a b,S,hS,k0,d,a,b,S1,hk,(e a).1 ha,(e b).1 hb,rfl,u,v⟩
   let g:=Nat.find h2;obtain⟨S0,n,k0,d,a,b,S1,hk,h5,h6,q6,u,v⟩:=L5 h2;refine⟨S0,n,k0,d,a,b,S1,hk,h5,h6,?_,u,q6 ▸ v⟩;have h9:Function.Injective P:=λ x y h=>by have:=congrArg P h;rwa[j,j] at this
   have z:((S0.image P:I ℕ):Set ℕ)⊆WZ [] Z:=by intro x hx;simp only[Finset.coe_image,Set.mem_image,F4] at hx;obtain⟨y,hy,rfl⟩:=hx;exact h1 y (n hy)
   have h8:Bi Z0 d (P a) (P b) (S0.image P) (S1.image P):=by
    obtain⟨q5,U,e1,e2,_⟩:=u;refine⟨h9.ne q5,U.image P,?_,?_,fw _ _ _⟩
    · rw[e1,E5,E5]
    · rw[e2,E5,h3]
   have q0:Live Z0 (mz Z) (tz Z) k0 t (S1.image P):=v.toZ0.map_perm P j h3 q3 hT
   have q2:a0 (mz Z) (tz Z) (k0+1) t (C (mz Z) ({x|RZ [] Z x≠0}∪((S0.image P:I ℕ):Set ℕ))):=by rw[<-hk];exact h0 (S0.image P) z
   obtain⟨d2,x,y,S2,hx,hy,a2,h7,q7⟩ :=
    bw (yv [] Z) (qe [] Z) ⟨(e _).2 (h1 a h5),(e _).2 (h1 b h6)⟩ h8 q0 q2
   have a1:Qbi (op d2 x y):=⟨S0.image P,z,k0,d2,x,y,S2,hk,(e x).1 hx,(e y).1 hy,rfl,h7,q7⟩;have q4:g≤ op d2 x y:=K7 h2 a1;rw[h3];omega
abbrev z8:=ℕ->ℕ->ℕ->List W->Bool
def eqW (a b:W):Bool := Nat.beq a.s b.s&&Nat.beq a.a b.a&&Nat.beq a.b b.b&&Nat.beq a.c b.c&&Nat.beq a.r b.r && Nat.beq a.p b.p&&Nat.beq a.q b.q&&Nat.beq a.sp0 b.sp0&&Nat.beq a.spN b.spN
lemma ai1 {a b:W}(h:eqW a b=true):a=b:=by
 cases a;cases b
 simp only[eqW,B1] at h;obtain⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩:=h;have e1:=A3 h1;have e2:=A3 h2;have e3:=A3 h3;have e4:=A3 h4;have e5:=A3 h5;have e6:=A3 h6;have e7:=A3 h7;have e8:=A3 h8;have e9:=A3 h9;subst e1 e2 e3 e4 e5 e6 e7 e8 e9;rfl
def te : List W->List W->Bool
 | [],[]=>true
 | a :: u,b :: v=>eqW a b&&te u v
 | _,_=>false
lemma vv : ∀ {u v:Y W},te u v=true->u=v
 | [],[],_=>rfl
 | a :: u,b :: v,h=>by
  simp only[te,B1] at h;rw[ai1 h.1,vv h.2]
 | [],_ :: _,h=>by simp[te] at h
 | _ :: _,[],h=>by simp[te] at h
def qr (F:z8)(L:List (ℕ × ℕ × ℕ × List W)):z8:=λ k t z v => bif L.any (λ s=>Nat.beq s.1 k&&Nat.beq s.2.1 t&&Nat.beq s.2.2.1 z&&te s.2.2.2 v) then false else F k t z v
lemma bk {F:z8}{L:Y (ℕ × ℕ × ℕ × Y W)}(h:∀ s∈L,F s.1 s.2.1 s.2.2.1 s.2.2.2=false) : qr F L=F:=by
 funext k t z v;unfold qr
 cases hb:L.any (λ s=>Nat.beq s.1 k&&Nat.beq s.2.1 t&&Nat.beq s.2.2.1 z&&te s.2.2.2 v) with
 | false=>rfl
 | true =>obtain⟨s,hs,hd⟩:=F9.1 hb;simp only[B1] at hd;have h1:=A3 hd.1.1.1;have h2:=A3 hd.1.1.2;have h3:=A3 hd.1.2;have h4:=vv hd.2;have e:=h s hs;rw[h1,h2,h3,h4] at e;rw[e];rfl
def yq (w:W):W:=⟨w.s,w.a,w.b,w.c,2,w.p,w.q,w.sp0,w.spN⟩
def dW : W:=⟨0,0,0,0,0,0,0,0,0⟩
lemma r5 {F:ℕ->ℕ->ℕ->z8}{l m g k t z:ℕ}{v:Y W}(h:st l (λ l=>st m (λ m=>st g (λ g=>yn v (λ v=>F l m g k t z v))))=false) : F l m g k t z v=false:=by simpa only [l6,v8] using h
def qv (L:List (ℕ × ℕ × ℕ × List W)):(List (ℕ × ℕ × ℕ × List W)->Bool)->Bool := @List.rec _ (λ_=>(List (ℕ × ℕ × ℕ × List W)->Bool)->Bool) (λ h=>h []) (λ s _ ih h=>st s.1 λ k=>st s.2.1 λ t=>st s.2.2.1 λ z=>yn s.2.2.2 λ v=>ih λ r=>h ((k,t,z,v) :: r)) L
lemma mq (L:Y (ℕ × ℕ × ℕ × Y W)):∀ h,qv L h=h L:=by
 induction L with
 | nil=>intro h;rfl
 | cons s t ih =>intro h;change st s.1 (λ k=>st s.2.1 (λ t'=>st s.2.2.1 (λ z=>yn s.2.2.2 (λ v=>qv t λ r=>h ((k,t',z,v) :: r)))))=h (s :: t);simp only[l6,v8];rw[ih]
inductive PT
 | leaf (v:ℕ)
 | node (l r:PT)
def wk : ℕ->PT->ℕ->ℕ
 | _,.leaf v,_=>v
 | 0,.node l _,_=>wk 0 l 0
 | d+1,.node l r,idx=>@Bool.rec (λ_=>ℕ) (wk d l idx) (wk d r idx) (idx.testBit d)
def r3 (pt:PT)(k:ℕ):ℕ := Nat.land (Nat.shiftRight (wk 6 pt (Nat.shiftRight k 5)) (11*Nat.land k 31)) 2047
def i0 (pt:PT)(k:ℕ):ℕ:=if k< 2*NN then r3 pt k else k
def y8 (pt:PT):ℕ->ℕ->ℕ->ℕ
 | 0,_,acc=>acc
 | k+1,x,acc=>y8 pt k x (if x.testBit (i0 pt k) then acc|||(1 <<< k) else acc)
def n0 (pt:PT)(x:ℕ):ℕ := y8 pt (2*NN) x ((x >>> (2*NN)) <<< (2*NN))
lemma cc (t:PT):∀ n x acc k, (y8 t n x acc).testBit k=if k< n then (x.testBit (i0 t k)||acc.testBit k) else acc.testBit k
 | 0,x,acc,k=>by simp[y8]
 | n+1,x,acc,k=>by
  unfold y8;rw[cc]
  by_cases hkn:k< n
  · have d:k< n+1:=by omega
    have j:¬ n≤ k:=by omega
    simp only[hkn,d,J0]
    split_ifs with hb
    · simp only[C6,H4,j,decide_false,Bool.false_and,Bool.or_false]
    · rfl
  · by_cases h:k=n
    · subst h;simp only[lt_irrefl,J5,Nat.lt_succ_self,J0]
      split_ifs with hb
      · simp[C6,H4,hb]
      · simp[hb]
    · have d:¬ k< n+1:=by omega
      have e:Nat.testBit 1 (k - n)=false :=H9 (lt_of_lt_of_le (by decide:1< 2) (Nat.le_self_pow (by omega) 2))
      simp only[hkn,d,J5]
      split_ifs with hb
      · simp only[C6,H4,e,H0,Bool.or_false]
      · rfl
lemma n9 (h:PT)(x k:ℕ):(n0 h x).testBit k=x.testBit (i0 h k):=by
 unfold n0;rw[cc]
 by_cases hk:k< 2*NN
 · simp only[hk,J0]
   have h0:((x >>> (2*NN)) <<< (2*NN)).testBit k=false:=by
    rw[H4];have e:¬ 2*NN≤ k:=by omega
    simp only[e,decide_false,Bool.false_and]
   rw[h0,Bool.or_false]
 · simp only[hk,J5];have d:2*NN≤ k:=by omega
   rw[H4,D7];simp only[d,decide_true,H6,i0,hk,J5];rw[show 2*NN+(k - 2*NN)=k by omega]
lemma rq (d:PT)(h:∀ k< 2*NN,i0 d k< 2*NN)(e:∀ k< 2*NN,i0 d (i0 d k)=k)(x:ℕ) : n0 d (n0 d x)=x:=by
 apply A7;intro k;rw[n9,n9]
 by_cases hk:k< 2*NN
 · rw[e k hk]
 · simp only[i0,hk,J5]
lemma ug (e:PT)(d:J)(a b:ℕ) : n0 e (op d a b)=op d (n0 e a) (n0 e b):=by
 apply A7;intro k
 cases d<;>simp[op,n9,A2,C6]
lemma rs (e:PT){m:ℕ}(h:n0 e m=m)(a:ℕ) : n0 e (a^^^m)=n0 e a^^^m:=by apply A7;intro k;have d:=congrArg (λ u=>u.testBit k) h;rw[n9] at d;simp only[n9,B6,d]
lemma s5 (n:PT){x y:ℕ}(t:x< 2 ^ (2*NN))(u:y< 2 ^ (2*NN))(h:∀ k< 2*NN,x.testBit (i0 n k)=y.testBit k) : n0 n x=y:=by
 apply A7;intro k;rw[n9]
 by_cases hk:k< 2*NN
 · exact h k hk
 · have d:2*NN≤ k:=by omega
   have e:x.testBit k=false:=H9 (lt_of_lt_of_le t (M1 (by omega) d));have j:y.testBit k=false:=H9 (lt_of_lt_of_le u (M1 (by omega) d));simp only[i0,hk,J5,e,j]
def me (pt:PT):ℕ->Bool
 | 0=>true
 | k+1=>Nat.blt (r3 pt k) (2*NN)&&me pt k
lemma kw (pt:PT):∀ n,me pt n=true->∀ k< n,r3 pt k< 2*NN
 | 0,_,k,hk=>by omega
 | n+1,h,k,hk=>by
  simp only[me,B1] at h
  by_cases he:k=n
  · subst he;exact G3 h.1
  · exact kw pt n h.2 k (by omega)
def gj (pt:PT):ℕ->Bool
 | 0=>true
 | k+1=>Nat.beq (r3 pt (r3 pt k)) k&&gj pt k
lemma ix (pt:PT):∀ n,gj pt n=true->∀ k< n,r3 pt (r3 pt k)=k
 | 0,_,k,hk=>by omega
 | n+1,h,k,hk=>by
  simp only[gj,B1] at h
  by_cases he:k=n
  · subst he;exact A3 h.1
  · exact ix pt n h.2 k (by omega)
def ch (pt:PT)(x y:ℕ):ℕ->Bool
 | 0=>true
 | k+1=>(x.testBit (r3 pt k) == y.testBit k)&&ch pt x y k
lemma bj (pt:PT)(x y:ℕ):∀ n,ch pt x y n=true->∀ k< n,x.testBit (r3 pt k)=y.testBit k
 | 0,_,k,hk=>by omega
 | n+1,h,k,hk=>by
  simp only[ch,B1] at h
  by_cases he:k=n
  · subst he;exact beq_iff_eq.1 h.1
  · exact bj pt x y n h.2 k (by omega)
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
    · subst j;rw[x5] at hs;exact⟨k,t,S1,by omega,by omega,by omega,λ x hx=>(hs hx).elim (λ e=>e ▸ ha) id,hl⟩
    refine⟨k+1,t,insert a (insert b (S1.erase (op d a b))),by omega,by omega,by omega,?_,.bi j (fw _ _ _) (by rwa[C4 hg])⟩;intro x hx;simp at hx
    rcases hx with rfl|rfl|⟨h1,h2⟩
    · exact ha
    · exact hb
    · exact(hs h1).resolve_left h2
  · exact⟨k,t,S1,by omega,by omega,by omega,λ x hx=>(hs hx).resolve_left (λ e=>hg (e ▸ hx)),hl⟩
namespace BinarySearch
noncomputable section core
def ri (f:Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v r:List W):Bool := (@List.rec _ (λ_=>Bool) (false) (λ a _ ih=>(@Bool.rec (λ_=>Bool) (ih) (true) ((@Bool.rec (λ_=>Bool) ((st (Nat.xor a.s m) (λ s=>(st z (λ z=>kn ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v=>(@Bool.rec (λ_=>Bool) ((@Bool.rec (λ_=>Bool) (false) (c7 (f s) g (λ h=>h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((@Bool.rec (λ_=>Bool) (false) (c7 (f s) g (ej a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def aj (f:Nat->Nat->List W->Bool)(l m g e n z q miss o0:Nat)(v r:List W):Bool := @List.rec _ (λ_=>Bool) false (λ a _ ih=>@Bool.rec (λ_=>Bool) ih true (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false ((λ okRm=>(λ okKp => @Bool.rec (λ_=>Bool) false (st (Nat.xor a.s m) (λ s=>st z (λ z => kn ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v' => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (c7 (f s) g (λ h=>h v') (Nat.sub z a.c)) okKp) true (@Bool.rec (λ_=>Bool) false (c7 (f s) g (ej a.s v') z) okRm))))) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land (Nat.sub z a.c) g) g) okKp) true okRm)) (Nat.ble (Nat.succ n) e)) (@Bool.rec (λ_=>Bool) false (Nat.beq (Nat.land a.sp0 o0) 0) (Nat.ble n e))) (Nat.beq (Nat.land a.spN miss) miss)) false (Nat.beq (Nat.succ a.s) q))) r
def rj (f:Nat->Nat->List W->Bool)(l m g e n z q:Nat)(v:List W):Bool := ba l v 0 0 (λ c0 o0=>aj f l m g e n z q (Nat.xor l c0) o0 v v)
def bz (d:Bool)(l:Nat)(f:Nat->Nat->List W->Bool)(m g e n z q:Nat)(v:List W):Bool := @Bool.rec (λ_=>Bool) (rj f l m g e n z q v) (ri (λ q z v=>cv true l v (f q z v)) l m g e n z q v v) d
def a7 (w:W):W:=@Bool.rec (λ_=>W) w ⟨w.s,w.a,w.b,w.c,0,w.p,w.q,w.sp0,w.spN⟩ (Nat.beq w.r 2)
def k9 (v:List W):List W:=@List.rec _ (λ_=>List W) [] (λ w _ ih=>a7 w :: ih) v
def fh (v:List W):Nat:=@List.rec _ (λ_=>Nat) 0 (λ w _ ih=>@Bool.rec (λ_=>Nat) ih w.s (Nat.beq w.r 2)) v
def rg (thr:Nat)(f:Nat->List W->Bool)(m g e n z:Nat)(v:List W)(a c:W)(oa oc:Bool)(s p q x y:Nat):Bool := @Bool.rec (λ_=>Bool) (w7 2 f m g e n z v a c oa oc s p q x y) false (Nat.ble s thr)
def lh (f:Nat->List W->Bool)(d:Bool)(l m g e n z:Nat)(v:List W)(go:(V_meta_97320__k15.X->V_meta_97320__k15.X->Bool)->List V_meta_97320__k15.X->Bool):Bool := (λ h=>(λ xs=>@Bool.rec (λ_=>Bool) (go (n7 (f0 h)) xs) (@Bool.rec (λ_=>Bool) (go (n7 (f1 h)) xs) (go (n7 (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e)) (mkX d l (es d l v) v)) (w7 2 f m g e (Nat.pred n) z v)
def bq (hf ho:V_meta_97320__k15.X->V_meta_97320__k15.X->Bool)(xs:List V_meta_97320__k15.X):Bool := @List.rec _ (λ_=>List V_meta_97320__k15.X->List V_meta_97320__k15.X->Bool) (λ_ _=>false) (λ a r ih z0 z3 => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih z0 (a :: z3)) true (m5 (ho a) z0)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih (a :: z0) z3) true (m5 (ho a) z3)) true (m5 (ho a) z0)) (Nat.beq a.w.r 0)) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) (ih z0 z3) true (m5 (hf a) z3)) true (m5 (hf a) z0)) true (m5 (hf a) r)) (Nat.beq a.w.r 2)) xs [] []
def cw (f:Nat->List W->Bool)(d:Bool)(l m g e n z:Nat)(v:List W):Bool := (λ v1=>(λ thr=>(λ hf=>(λ ho=>(λ xs => @Bool.rec (λ_=>Bool) (bq (n7 (f0 hf)) (n7 (f0 ho)) xs) (@Bool.rec (λ_=>Bool) (bq (n7 (f1 hf)) (n7 (f1 ho)) xs) (bq (n7 (f2 hf)) (n7 (f2 ho)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e)) (mkX d l (es d l v) v)) (rg thr f m g e (Nat.pred n) z v1)) (w7 2 f m g e (Nat.pred n) z v1)) (fh v)) (k9 v)
def mv (F:Nat->Nat->Nat->List W->Bool)(l m g k t z:Nat)(v:List W)(y:Nat):Bool := (λ n=>@Bool.rec (λ_=>Bool) (prd t (λ s=>(λ v'=>bz (pos s) l (λ q z v=>gi s l (Nat.sub k s) v (λ y => @Bool.rec (λ_=>Bool) (prd s (λ s=>bz (pos s) l (λ q' z v=>gi s l (Nat.sub (Nat.sub k 1) s) v (λ y => node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) (k7 v) z v (jx q q'))) m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) (k7 v) z (Nat.succ q) v)) true (lh (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) (k7 v) z v (jw q)))) m g (Nat.sub (Nat.sub k s) y) n z 0 v') (frz v))) true (cw (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v)) (k7 v)
def look (l m g:Nat)(fuel:Nat):Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->List W->Bool) (λ k t _ v=>g3 (pos t) l (k+1 - t) v) (λ_ ih k t z v=>@Bool.rec (λ_=>Bool) (gi t l (Nat.sub (Nat.succ k) t) v (λ y=>mv ih l m g k t z v y)) (g3 (pos t) l (k+1 - t) v) (Nat.ble (k7 v) 1)) fuel
def look1 (l m g K:Nat)(fuel:Nat):Nat->Nat->Nat->List W->Bool := @Nat.rec (λ_=>Nat->Nat->Nat->List W->Bool) (λ k t _ v=>g3 (pos t) l (k+1 - t) v) (λ_ ih k t z v=>@Bool.rec (λ_=>Bool) (gi t l (Nat.sub (Nat.succ k) t) v (λ y => @Bool.rec (λ_=>Bool) (mv (look l m g K) l m g k t z v y) true (ju (m8 v) (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) (k7 v) z v be))) (g3 (pos t) l (k+1 - t) v) (Nat.ble (k7 v) 1)) fuel
end core
def Cl (P:List ℕ)(T k t:ℕ)(b:ℕ->ℕ)(S:Finset ℕ):Prop := ∀ j< P.length,∀ q u,u≤ t->q+b j+t< k+u -> ¬ Steps (P.getD j 0) (T&&&P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P:List ℕ) (T l k t z:ℕ) (v:List W) (S:Finset ℕ):Prop where
 rep:aq v S
 wok:∀ w∈v,WOk P w
 good:∀ w∈v,bv l w.s
 spok:∀ w∈v,SpOk l w
 bud:∃ b:ℕ->ℕ,(∀ j< P.length,b j≤ 15)∧Cl P T k t b S∧z=pk P.length (λ j=>16+b j - cnt v j)
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma az {k z t:ℕ}{v:Y W}{S:I ℕ}{b:ℕ->ℕ}(d:aq v S)(n:∀ w∈v,WOk P w)(hc:Cl P T k t b S)(hm:Min R m T z t S)(hk:z≤ k):∀ j< P.length,cnt v j≤ b j:=by
 intro j hj;obtain⟨p1,p2,p3⟩:=X.hP j hj;obtain⟨q,u,hu,hq,hs⟩:=hm.projectCount p1 p2 p3;have h0:¬ q+b j+t< k+u:=λ h=>hc j hj q u hu h hs
 have:cnt v j≤ (S.filter (v6 (P.getD j 0))).card:=by
  have e:cnt v j=(v.filter (λ w=>w.c.testBit (5*j))).length:=by
   clear d n
   induction v with
   | nil=>rfl
   | cons w v ih =>
    rw[m6,ih,D1,fl]
    cases w.c.testBit (5*j)<;>simp;omega
  rw[e,<-G5 W.s,<-List.toFinset_card_of_nodup (d.1.sublist (F5.map _))];apply H8;intro x hx;simp only[G1,B2,D6] at hx;obtain⟨w,⟨h1,h2⟩,rfl⟩:=hx;rw[Finset.mem_filter];exact⟨d.mem.2 ⟨w,h1,rfl⟩,(n w h1).cst hj h2⟩
 omega
lemma qy {k h t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S)(u:Min R m T h t S)(n:h≤ k) : Nat.beq (Nat.land z g) g=true:=by
 obtain⟨b,hb,hc,hz⟩:=e.bud;have d:=az X e.rep e.wok hc u n;rw[nl,hz,X.hg,rt];· simp
 intro j hj;have:=hb j hj;have:=d j hj;omega
lemma k3 {f:ℕ->Y W->J}{z t k e:ℕ}{r:Y W}{S:I ℕ}{mk:(Y W->J)->J}(d:∀ h,mk h=h r)(u:StOk P T l k t z r S)(n:Min R m T e t S)(j:e≤ k)(h:c7 f g mk z=false):f z r=false:=by simp only[c7,bR,l6,qy X u n j,cond_true,d] at h;exact h
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma qf {nr k k' t z:ℕ}{v r:Y W}{S S':I ℕ}{n:J}{a c:W}{ka kc:J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hb:Bi R n a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(a4:ka=decide (a.s∈S'))(b0:kc=decide (c.s∈S'))(h3:Shape (b4 nr n a c) a c v ka kc r) : StOk P T l k t (z+(a.c&&&c.c) - (f4 n a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧ (∀ da dc:J,(da=false->ka=true)->(dc=false->kc=true) -> Nat.beq (Nat.land (z+(a.c&&&c.c) - (f4 n a c).c - (bif da then 0 else a.c) - (bif dc then 0 else c.c)) g) g=true):=by
 obtain⟨b,h1,h9,hz⟩:=hs.bud;have b1:=az X hs.rep hs.wok h9 hm (by omega);have h8:a.s≠c.s:=hb.1;have c0:=hb.fresh hl hm.2;have a3:(b4 nr n a c).s∉S:=by rw[n6];exact λ h=>c0 (b7 _ _ (by simpa using h))
 have wa:=hs.wok a ha;have wc:=hs.wok c hc;have wo:=af2 nr n wa wc
 have h6:aq r S':=by
  refine h3.rep hs.rep ha hc h8 a3 λ x=>?_;obtain⟨_,U,e1,e2,_⟩:=hb;rw[n6] at a3⊢
  rw[e2,A6];constructor
  · rintro (h|h)
    · exact A4 h
    · refine A5 ⟨by rw[e1];simp[h],?_,?_⟩
      · rintro rfl;rw[a4,e2];simp[h]
      · rintro rfl;rw[b0,e2];simp[h]
  · rintro (h|⟨h,f1,f2⟩)
    · exact A4 h
    · rw[e1] at h;simp only[A6] at h
      rcases h with h|h|h
      · have:=f1 h;rw[a4,G9,e2,A6] at this;rw[h];exact this
      · have:=f2 h;rw[b0,G9,e2,A6] at this;rw[h];exact this
      · exact A5 h
 have h7:∀ w∈r,WOk P w:=λ w hw=>(h3.mem hw).elim (λ e=>e ▸ wo) (hs.wok w)
 have q0:∀ w∈r,bv l w.s:=λ w hw=>by
  rcases h3.mem hw with rfl|h
  · rw[n6];exact af3 _ (hs.good a ha) (hs.good c hc)
  · exact hs.good w h
 let b':ℕ->ℕ:=λ j=>b j - max (fl a j) (fl c j)
 have h4:Cl P T k t b' S':=by
  intro j hj q u hu hq hsol;have c2:=b1 j hj;have h2:=vt ha hc hs.rep.1 h8 j;simp only[b'] at hq
  by_cases d:a.c.testBit (5*j)=true∨c.c.testBit (5*j)=true
  · refine h9 j hj q u hu ?_ (hb.stepKill (d.imp (wa.cst hj) (wc.cst hj)) hsol)
    have:1≤ max (fl a j) (fl c j):=by rcases d with h|h<;>simp[fl,h]
    have:=w9 a j;have:=w9 c j;omega
  · push Not at d;refine h9 j hj (q+1) u hu ?_ (hb.stepIm hsol);have e1:fl a j=0:=by simp[fl,d.1]
    have e2:fl c j=0:=by simp[fl,d.2]
    rw[e1,e2] at hq;simp at hq;omega
 have b2:=hb.min hl hm.2;have h5:=az X h6 h7 h4 b2 hk
 have h0:∀ j< P.length,1≤ 16+b j - cnt v j+fl a j*fl c j∧fl (f4 n a c) j≤ 1 ∧
   16≤ 16+b j - cnt v j+fl a j*fl c j - fl (f4 n a c) j∧16+b j - cnt v j+fl a j*fl c j - fl (f4 n a c) j< 32 ∧
   16+b j - cnt v j+fl a j*fl c j - fl (f4 n a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0)=16+b' j - cnt r j:=by
  intro j hj;have q1:=b1 j hj;have q2:=h5 j hj;have q3:=vt ha hc hs.rep.1 h8 j;have q4:=h1 j hj;have q5:=h3.cnt j;have q6:=w9 a j;have q7:=w9 c j;have q8:fl (b4 nr n a c) j≤ 1:=w9 (b4 nr n a c) j;have a2:fl (b4 nr n a c) j=fl (f4 n a c) j:=by simp[fl,nh]
  rw[a2] at q5 q8;simp only[b'] at q2⊢
  generalize fl a j=fa at *;generalize fl c j=fc at *;generalize fl (f4 n a c) j=fo at *
  interval_cases fa<;>interval_cases fc<;>cases ka<;>cases kc<;>simp at q2 q3 q5⊢<;>omega
 have e1:z+(a.c&&&c.c) - (f4 n a c).c=pk P.length (λ j=>16+b j - cnt v j+fl a j*fl c j - fl (f4 n a c) j):=by
  rw[hz,aj9 wa,<-nh nr,jf wo,um,ak]
  · exact j0 λ j _=>by simp[fl,nh]
  · intro j hj;have:=h0 j hj;simp[fl,nh] at *;omega
 have a1:∀ w∈r,SpOk l w:=λ w hw=>by
  rcases h3.mem hw with rfl|hw;exact xu nr n (hs.spok a ha) (hs.spok c hc);exact hs.spok w hw
 refine⟨⟨h6,h7,q0,a1,b',λ j hj=>?_,h4,?_⟩,?_⟩
 · have:=h1 j hj;simp only[b'];omega
 · rw[e1]
   have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):=by
    cases ka
    · simp[pk]
    · exact jf wa
   have ec:(bif kc then c.c else 0)=pk P.length (λ j=>bif kc then fl c j else 0):=by
    cases kc
    · simp[pk]
    · exact jf wc
   have b3:∀ j,(bif ka then fl a j else 0)≤ 1:=λ j=>by cases ka<;>simp[w9]
   have c1:∀ j,(bif kc then fl c j else 0)≤ 1:=λ j=>by cases kc<;>simp[w9]
   rw[ea,ec,ak,ak]
   · exact j0 λ j hj=>(h0 j hj).2.2.2.2
   · intro j hj;have:=h0 j hj;have:=b3 j;have:=c1 j;omega
   · intro j hj;have:=h0 j hj;have:=b3 j;omega
 · intro da dc hda hdc;have e2:(bif da then 0 else a.c)=pk P.length (λ j=>bif da then 0 else fl a j):=by cases da with|false=>exact jf wa|true=>simp[pk]
   have e3:(bif dc then 0 else c.c)=pk P.length (λ j=>bif dc then 0 else fl c j):=by cases dc with|false=>exact jf wc|true=>simp[pk]
   rw[e1,e2,e3,ak,ak,nl,X.hg,rt];· simp
   · intro j hj;have q2:=h5 j hj;have q4:=h1 j hj;have q6:=w9 a j;have q7:=w9 c j;have hn:=h0 j hj;simp only[b'] at q2 hn
     cases da<;>cases dc<;>cases ka<;>cases kc<;>simp at hda hdc hn⊢<;>omega
   · intro j hj;have:=h0 j hj;have:=w9 a j;have:=w9 c j;cases da<;>cases dc<;>simp<;>omega
   · intro j hj;have:=h0 j hj;have:=w9 a j;cases da<;>simp<;>omega
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma af7 {t k k' z:ℕ}{r:Y W}{S:I ℕ}(e:StOk P T l k t z r S)(u:Min R m T k' t S)(hk:k'≤ k)(hn:r.length+t=k+1):cx (pos' t) (c9 (pos' t) l r) r []=false:=by
 cases h:cx (pos' t) (c9 (pos' t) l r) r [] with
 | false=>rfl
 | true =>
   exfalso;have hs:=u.size;have v:=e.rep.card;have h1:0< S.card:=u.1.pos;have d:S.card+t=k'+1:=by omega
   rw[nn e.spok] at h;· simp at h
   · have h0:r.Pairwise (λ a b=>a.s≠b.s):=F6.1 e.rep.1;refine h0.imp_of_mem λ{a b} ha hb' hab=>?_;by_contra hhit;rw[G2] at hhit;obtain⟨⟨s,n,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=dj hhit
     have hu:∀ w,∀ i,(Nat.land (sp (pos' t) l w) (c9 (pos' t) l r)).testBit i=true->AA.testBit i=true:=by intro w i hi;simp only[nl,A2,c8,B1] at hi;exact(X.lg i hi.1.1).2
     obtain⟨i2,b1,b2,b3⟩:=d4 s8 (hu b.s) n x1;obtain⟨i1,a1,a2,a3⟩:=d4 s8 (hu a.s) n x2;obtain⟨j2,d1,d2,d3⟩:=d4 s9 (hu b.s) hs2 y1;obtain⟨j1,c1,c2,c3⟩:=d4 s9 (hu a.s) hs2 y2;obtain⟨l1,u1⟩:=z6 e.rep ha a3;obtain⟨l2,u2⟩:=z6 e.rep hb' b3;obtain⟨l3,u3⟩:=z6 e.rep ha c3;obtain⟨l4,u4⟩:=z6 e.rep hb' d3
     have g1:∀ w∈S,w.testBit i1=w.testBit i2:=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').1 _ _ ⟨s,n,a1,a2,b1,b2⟩ l1 l2
     have g2:∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):=by intro w hw;obtain⟨w',hw',rfl⟩:=e.rep.mem.1 hw;exact(e.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
     have ma:=e.rep.mem.2 ⟨a,ha,rfl⟩;have mb:=e.rep.mem.2 ⟨b,hb',rfl⟩
     rcases L1 t with rfl|htp
     · have j:pos' 0=false:=by simp[pos']
       rw[j] at u1 u2 u3 u4
       exact ah4 u.1 u.2 (by simpa using d) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
     · have j:pos' t=true:=by simp[pos',htp]
       rw[j] at u1 u2 u3 u4
       exact ah5 u.1 u.2 d (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
        ma mb hab g1 g2 u1 u2 u3 u4
   · simp
lemma zu {k t z:ℕ}{r:Y W}{S:I ℕ}{d:J}(u:StOk P T l k t z r S){a b:W}(ha:a∈r)(hb:b∈r)(h:r9 (fd d l (c9 d l r) a) (fd d l (c9 d l r) b)=true):Ht NN m T d S a.s b.s:=by
 obtain⟨ua,pa,h1,j⟩:=lc u.rep ha;obtain⟨ub,pb,h2,n⟩:=lc u.rep hb;rw[h1,h2] at h;obtain⟨⟨s,e,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=dj h;have v:∀ i,ua.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (j i hi).1).2;have h0:∀ i,ub.testBit i=true->AA.testBit i=true:=λ i hi=>(X.lg i (n i hi).1).2;obtain⟨i1,a1,a2,a3⟩:=d4 s8 v e x1;obtain⟨i2,b1,b2,b3⟩:=d4 s8 h0 e x2;obtain⟨j1,c1,c2,c3⟩:=d4 s9 v hs2 y1;obtain⟨j2,d1,d2,d3⟩:=d4 s9 h0 hs2 y2;obtain⟨l1,u1,p1⟩:=j i1 a3;obtain⟨l2,u2,p2⟩:=n i2 b3;obtain⟨l3,u3,p3⟩:=j j1 c3;obtain⟨l4,u4,p4⟩:=n j2 d3;refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=u.rep.mem.1 hw;exact(u.good w' hw').1 _ _ ⟨s,e,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=u.rep.mem.1 hw;exact(u.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma j9 {k k' t z:ℕ}{v:Y W}{S:I ℕ}(n:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k) : g3 (pos' t) l (k+1 - t) v=true:=by
 have e:Nat.beq (cov (pos' t) l v) l=true:=by
  rw[J9];apply A7;intro i
  cases d:l.testBit i with
  | false =>
   cases hc:(cov (pos' t) l v).testBit i with
   | false=>rfl
   | true =>obtain⟨w,_,hw⟩:=(m9 _ _ _ _).1 hc;rw[c8,d] at hw;simp at hw
  | true =>obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i d;obtain⟨a,ha,u⟩:=hm.1.cov m1 m2 t1 t2;obtain⟨w,hw,rfl⟩:=n.rep.mem.1 ha;exact(m9 _ _ _ _).2 ⟨w,hw,by rw[c8,d,u];rfl⟩
 have h0:=hm.size;have h:=n.rep.card;have j:v.length≤ k+1 - t:=by omega
 unfold g3;rw[p9,B8 j,ad1 n.spok,e]
omit X in
lemma ay {l o:ℕ}{v:Y W}{S:I ℕ}(z:aq v S){w:W}(hw:w∈v)(ho:o=c9 true l v)(hb:k6 l o w=true) : ∃ i j,l.testBit i=true∧l.testBit j=true∧Uq NN true S w.s i∧Uq NN true S w.s j ∧ w.s.testBit i≠w.s.testBit j:=by
 subst ho;unfold k6 at hb;dsimp only at hb;rw[bR,bR] at hb;generalize hu:Nat.land (sp true l w.s) (c9 true l v)=u at hb
 cases h0:Nat.beq (Nat.land u w.s) 0 with
 | true=>rw[h0] at hb;simp at hb
 | false =>
  cases h1:Nat.beq (Nat.land u w.s) u with
  | true=>rw[h0,h1] at hb;simp at hb
  | false =>
   have d:(u&&&w.s)≠0:=λ e=>by rw[nl,e] at h0;simp at h0
   have k:(u&&&w.s)≠u:=λ e=>by rw[nl,e] at h1;simp at h1
   obtain⟨i,hi⟩:=F1 d;rw[A2,B1] at hi
   obtain⟨j,hj⟩:∃ j,(u&&&w.s).testBit j≠u.testBit j:=by by_contra hc;push Not at hc;exact k (A7 hc)
   rw[A2] at hj;have n:u.testBit j=true:=by cases h:u.testBit j<;>simp[h] at hj⊢
   have t:w.s.testBit j=false:=by cases h:w.s.testBit j<;>simp[h,n] at hj⊢
   subst hu;obtain⟨li,ui⟩:=z6 z hw hi.1;obtain⟨lj,uj⟩:=z6 z hw n;exact⟨i,j,li,lj,ui,uj,by rw[hi.2,t];decide⟩
omit X in
lemma ax {l o:ℕ}:∀ {v:Y W},r8 l o v=true->∃ w∈v,k6 l o w=true
 | [],h=>by simp[r8] at h
 | w :: v,h=>by
  change(@Bool.rec (λ_=>J) (r8 l o v) true (k6 l o w):J)=true at h;rw[bR] at h
  cases hb:k6 l o w with
  | true=>exact⟨w,F2,hb⟩
  | false =>rw[hb,B3] at h;obtain⟨w',hw',h'⟩:=ax h;exact⟨w',C5 _ hw',h'⟩
omit X in
lemma n8 {l o:ℕ}:∀ {v:Y W} {seen:J},l0 l o v seen=true -> (seen=true∧∃ w∈v,k6 l o w=true) ∨ (∃ w1 w2,[w1,w2].Sublist v∧k6 l o w1=true∧k6 l o w2=true)
 | [],_,h=>by simp[l0] at h
 | w :: v,seen,h=>by
  change(@Bool.rec (λ_=>J) (l0 l o v seen) (@Bool.rec (λ_=>J) (l0 l o v true) true seen) (k6 l o w):J)=true at h;rw[bR,bR] at h
  cases hb:k6 l o w with
  | false =>
   rw[hb,B3] at h
   rcases n8 h with ⟨hs,w',hw',h'⟩|⟨w1,w2,hsub,h1,h2⟩
   · exact A4 ⟨hs,w',C5 _ hw',h'⟩
   · exact A5 ⟨w1,w2,hsub.cons w,h1,h2⟩
  | true =>
   rw[hb,B4] at h
   cases seen with
   | true=>exact A4 ⟨rfl,w,F2,hb⟩
   | false =>
    rw[B3] at h
    rcases n8 h with ⟨_,w',hw',h'⟩|⟨w1,w2,hsub,h1,h2⟩
    · exact A5 ⟨w,w',(List.singleton_sublist.2 hw').cons_cons w,hb,h'⟩
    · exact A5 ⟨w1,w2,hsub.cons w,h1,h2⟩
lemma lv {t k k' z:ℕ}{r:Y W}{S:I ℕ}(hr:StOk P T l k t z r S)(u:Min R m T k' t S)(hk:k'≤ k)(hn:r.length+t=k+1)(h0:pos' t=true):r8 l (c9 (pos' t) l r) r=false:=by
 cases h:r8 l (c9 (pos' t) l r) r with
 | false=>rfl
 | true =>
  exfalso;rw[h0] at h;obtain⟨w,hw,e⟩:=ax h;obtain⟨i,j,li,lj,ui,uj,v⟩:=ay hr.rep hw rfl e;have hs:=u.size;have n:=hr.rep.card;have d:S.card+t=k'+1:=by omega
  exact v (lp u.1 u.2 d (X.lg _ li).1 (X.lg _ lj).1 (hr.rep.mem.2 ⟨w,hw,rfl⟩) ui uj)
lemma ed {k k' t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(hm:Min R m T k' t S)(hx:k'≤ S.card+t)(q5:pos' t=true)(h2:l0 l (c9 (pos' t) l v) v false=true) : NK R m T k' t S:=by
 rw[q5] at h2
 obtain⟨w1,w2,h5,q3,q4⟩:∃ w1 w2,[w1,w2].Sublist v∧k6 l (c9 true l v) w1=true ∧
   k6 l (c9 true l v) w2=true:=by
  rcases n8 h2 with ⟨hc,_⟩|h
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
  · obtain⟨i,j,li,lj,ui,uj,u⟩:=ay hs.rep q2 rfl q4;exact⟨w2.s,hs.rep.mem.2 ⟨w2,q2,rfl⟩,λ e=>q0 (h1.trans e.symm),i,j,(X.lg _ li).1,(X.lg _ lj).1,ui,uj,u⟩
  · obtain⟨i,j,li,lj,ui,uj,u⟩:=ay hs.rep q1 rfl q3;exact⟨w1.s,hs.rep.mem.2 ⟨w1,q1,rfl⟩,h1,i,j,(X.lg _ li).1,(X.lg _ lj).1,ui,uj,u⟩
 have kb:∀ d a b S1 k0,k'=k0+1->Bi R d a b S S1->Live R m T k0 t S1->∀ U,S=insert a (insert b U) ->
   S1=insert (op d a b) U->a∈U->b∉U->False:=by
  rintro d a b S1 k0 rfl hb hl U rfl rfl ha n;have h7:=hb.1;have h9:op d a b∉insert a (insert b U):=λ h=>hb.fresh hl hm.2 (b7 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h9 (by simp[h]);have eS:insert a (insert b U)=insert b U:=B5 (by simp[ha]);have h3:=hb.min hl hm.2;have h6:=h3.size.1;rw[A1 hf] at h6;rw[eS,A1 n] at hx;have h0:(insert (op d a b) U).card+t=k0+1:=by rw[A1 hf];omega
  obtain⟨p,hp,h4,i,j,li,lj,ui,uj,u⟩:=av a;have vi:=j6 (A4 rfl) hl li hp (λ e=>absurd e h4) (λ_=>n) ui;have vj:=j6 (A4 rfl) hl lj hp (λ e=>absurd e h4) (λ_=>n) uj;have h8:=lp hl h3.2 h0 li lj (d9 (g:=op d a b) hp) vi vj;rw[q9 h7 ui vi,q9 h7 uj vj] at h8;exact u h8
 constructor
 · intro d a b S1 k0 hk' hb hl;by_contra hc;obtain⟨h7,U,e1,e2,_⟩:=id hb;have h9:op d a b∉S:=λ h=>hb.fresh hl (by rw[<-hk'];exact hm.2) (b7 _ _ (by simpa using h));have hf:op d a b∉U:=λ h=>h9 (by rw[e1];simp[h]);have q7:=(hb.min hl (by rw[<-hk'];exact hm.2)).size.1;have q6:S1.card=U.card+1:=by rw[e2,A1 hf]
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
 · rintro a S1 k0 t0 rfl rfl hu hl;by_contra hc;obtain⟨U,rfl,rfl⟩:=id hu;have hf:a^^^m∉U:=λ h=>hu.fresh hl hm.2 (b7 _ _ (by simp[h]))
   have ha:a∈U:=by by_contra ha;rw[A1 hf,A1 ha] at hc;omega
   have eS:insert a U=U:=B5 ha;have h3:=hu.min hl hm.2;have h6:=h3.size.1;rw[A1 hf] at h6;rw[eS] at hx;have h0:(insert (a^^^m) U).card+t0=k0+1:=by rw[A1 hf];omega
   obtain⟨p,hp,h4,i,j,li,lj,ui,uj,u⟩:=av a;have vi:=bg li (λ e=>absurd e h4) hp ui;have vj:=bg lj (λ e=>absurd e h4) hp uj;simp only[h4,if_false] at vi vj;have mp:p∈insert (a^^^m) U:=by rw[eS] at hp;simp[hp]
   exact u (lp hl h3.2 h0 li lj mp vi vj)
omit X in
lemma qn (a b:BV):d7 a b=d7 b a:=by
 unfold d7;simp only[bR,nl]
 rw[G4 b.g1x a.g0x,G4 b.g1y a.g0y,G4 b.g0x a.g1x,G4 b.g0y a.g1y,
   G4 b.g1x a.g1x,G4 b.g1y a.g1y,G4 b.g0x a.g0x,G4 b.g0y a.g0y]
 cases Nat.beq (a.g1x&&&b.g0x) 0<;>cases Nat.beq (a.g1y&&&b.g0y) 0 <;>
 cases Nat.beq (a.g0x&&&b.g1x) 0<;>cases Nat.beq (a.g0y&&&b.g1y) 0<;>rfl
omit X in
lemma ra {f:BV}{m:Y BV}(h:∀ e∈m,d7 f e=false):u7 f m=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>change(@Bool.rec (λ_=>J) (u7 f m) true (d7 f e):J)=false;rw[bR,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
omit X in
lemma cn {f:BV}{m:Y BV}(h:u7 f m=true):∃ e∈m,d7 f e=true:=by
 induction m with
 | nil=>simp[u7] at h
 | cons e m ih =>
  change(@Bool.rec (λ_=>J) (u7 f m) true (d7 f e):J)=true at h
  cases h1:d7 f e with
  | true=>exact⟨e,by simp,h1⟩
  | false=>rw[h1] at h;obtain⟨x,hx,hh⟩:=ih h;exact⟨x,by simp[hx],hh⟩
omit X in
lemma ew : ∀ {m:Y BV},m.Pairwise (λ p q=>d7 p q=false)->it m=false
 | [],_=>rfl
 | f :: t,h=>by
  rw[D5] at h;change(@Bool.rec (λ_=>J) (it t) true (u7 f t):J)=false;rw[bR,ra h.1,ew h.2];rfl
omit X in
lemma zn (F:W->BV)(f:BV)(t:Y W) : la f (t.map F)=(t.filter (λ q=>d7 f (F q))).map F:=by
 induction t with
 | nil=>rfl
 | cons x t ih =>
  change(@Bool.rec (λ_=>Y BV) (la f (t.map F)) (F x :: la f (t.map F)) (d7 f (F x)):Y BV)=_;rw[D1]
  cases d7 f (F x)<;>simp[ih]
omit X in
lemma ku {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 1)(e:v.Pairwise (λ a b=>d7 (F a) (F b)=true->col a.s≠col b.s)):it (v.map F)=false:=by
 refine ew ?_;rw[F6];refine e.imp_of_mem λ{a b} ha hb h=>?_
 cases hh:d7 (F a) (F b)
 · rfl
 · exfalso;have:=h hh;have:=d a ha;have:=d b hb;omega
omit X in
lemma kx {d g:Y BV->J}{c:ℕ}(j:d []=false)(k:∀ a t,d (a :: t)=false∨d (a :: t)=@Bool.rec (λ_=>J) (d t) true (g (la a t)))(hg:∀ {F:W->BV} {col:ℕ->ℕ} {v:Y W},(∀ w∈v,col w.s< c) -> v.Pairwise (λ a b=>d7 (F a) (F b)=true->col a.s≠col b.s)->g (v.map F)=false){F:W->BV}{col:ℕ->ℕ}:∀ {v:Y W},(∀ w∈v,col w.s< c+1) -> v.Pairwise (λ a b=>d7 (F a) (F b)=true->col a.s≠col b.s) -> d (v.map F)=false:=by
 intro v
 induction v with
 | nil=>intros;exact j
 | cons w t ih =>
  intro hc hp;rw[D5] at hp
  rcases k (F w) (t.map F) with h0|h1
  · exact h0
  · rw[D0,h1,bR,zn]
    have h:g ((t.filter (λ q=>d7 (F w) (F q))).map F)=false:=by
     let e:ℕ->ℕ:=λ x=>if col x< col w.s then col x else col x - 1;refine hg (col:=e) ?_ ?_
     · intro u hu;rw[D6] at hu;have h0:=hc w (by simp);have h1:=hc u (by simp[hu.1]);have h2:=hp.1 u hu.1 hu.2;dsimp only[e];split_ifs<;>omega
     · refine(hp.2.sublist F5).imp_of_mem λ{a b} ha hb hab hh=>?_;rw[D6] at ha hb;have h1:=hp.1 a ha.1 ha.2;have h2:=hp.1 b hb.1 hb.2;have h3:=hab hh;dsimp only[e];split_ifs<;>omega
    rw[h,B3];exact ih (λ u hu=>hc u (by simp[hu])) hp.2
omit X in
lemma wu {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 2)(e:v.Pairwise (λ a b=>d7 (F a) (F b)=true->col a.s≠col b.s)):ag4 (v.map F)=false :=
 kx (c:=1) rfl (λ a t=>by cases t with|nil=>left;rfl|cons b t=>cases t with|nil=>left;rfl|cons c t=>right;rfl) (λ h1 h2=>ku h1 h2) d e
omit X in
lemma wv {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 3)(e:v.Pairwise (λ a b=>d7 (F a) (F b)=true->col a.s≠col b.s)):qj (v.map F)=false :=
 kx (c:=2) rfl (λ a t=>by rcases t with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩<;>[left;left;left;right]<;>rfl) (λ h1 h2=>wu h1 h2) d e
omit X in
lemma cz {x y:Y BV}{e:BV}:e∈cg x y ↔ e∈x∨e∈y:=by
 induction x with
 | nil=>simp[cg]
 | cons a x ih=>change e∈a :: cg x y ↔ _;simp only[A8,ih,or_assoc]
def kt (F:W->BV)(r:List W)(col:ℕ->ℕ)(c:CmB):Prop := ∃ κ≤ 1,(∀ e∈c.a,∃ w∈r,F w=e∧col w.s=κ) ∧ ∀ e∈c.b,∃ w∈r,F w=e∧col w.s=1 - κ
omit X in
lemma aa4 {F:W->BV}{r:Y W}{col:ℕ->ℕ}{w:W}(q5:col w.s< 2)(h7:∀ w'∈r,d7 (F w) (F w')=true->col w.s≠col w'.s) : ∀ (cs:Y CmB) (S O:Y BV) (Q:Y CmB), (∀ c∈cs,kt F r col c)->(∀ c∈Q,kt F (w :: r) col c) -> (∀ e∈S,∃ u∈w :: r,F u=e∧col u.s=col w.s) -> (∀ e∈O,∃ u∈w :: r,F u=e∧col u.s=1 - col w.s) -> ∃ cs',(∀ c∈cs',kt F (w :: r) col c)∧∀ k,jn k (F w) cs S O Q=k cs':=by
 intro cs;induction cs with
 | nil =>
  intro S O Q _ hQ hS hO;refine⟨⟨S,O⟩ :: Q,λ c hc=>?_,λ k=>rfl⟩;simp only[A8] at hc
  rcases hc with rfl|hc
  · exact⟨col w.s,by omega,hS,hO⟩
  · exact hQ c hc
 | cons c cs ih =>
  intro S O Q hcs hQ hS hO;obtain⟨κ,hκ,h0,j⟩:=hcs c (by simp);have n:∀ c'∈cs,kt F r col c':=λ c' hc'=>hcs c' (by simp[hc'])
  have d:∀ k,jn k (F w) (c :: cs) S O Q =
    @Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (jn k (F w) cs S O (c :: Q)) (jn k (F w) cs (cg c.a S) (cg c.b O) Q) (u7 (F w) c.b))
     (@Bool.rec (λ_=>J) (jn k (F w) cs (cg c.b S) (cg c.a O) Q) false (u7 (F w) c.b))
     (u7 (F w) c.a):=λ_=>rfl
  cases h1:u7 (F w) c.a with
  | true =>
   obtain⟨ea,q1,q3⟩:=cn h1;obtain⟨ua,q2,rfl,h8⟩:=h0 ea q1;have q4:col w.s≠κ:=by rw[<-h8];exact h7 ua q2 q3
   cases h2:u7 (F w) c.b with
   | true =>
    obtain⟨eb,h4,h6⟩:=cn h2;obtain⟨ub,h5,rfl,t⟩:=j eb h4;have h9:col w.s≠1 - κ:=by rw[<-t];exact h7 ub h5 h6
    omega
   | false =>
    obtain⟨cs',z,v⟩:=ih (cg c.b S) (cg c.a O) Q n hQ
     (λ e he=>by
      rcases cz.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=j e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases cz.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=h0 e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
  | false =>
   cases h2:u7 (F w) c.b with
   | true =>
    obtain⟨eb,h4,h6⟩:=cn h2;obtain⟨ub,h5,rfl,t⟩:=j eb h4;have h9:col w.s≠1 - κ:=by rw[<-t];exact h7 ub h5 h6
    obtain⟨cs',z,v⟩:=ih (cg c.a S) (cg c.b O) Q n hQ
     (λ e he=>by
      rcases cz.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=h0 e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hS e h)
     (λ e he=>by
      rcases cz.1 he with h|h
      · obtain⟨u,hu,rfl,h3⟩:=j e h;exact⟨u,by simp[hu],rfl,by omega⟩
      · exact hO e h)
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
   | false =>
    have q0:kt F (w :: r) col c :=
     ⟨κ,hκ,λ e he=>by obtain⟨u,hu,h1',h2'⟩:=h0 e he;exact⟨u,by simp[hu],h1',h2'⟩,
      λ e he=>by obtain⟨u,hu,h1',h2'⟩:=j e he;exact⟨u,by simp[hu],h1',h2'⟩⟩
    obtain⟨cs',z,v⟩:=ih S O (c :: Q) n (λ c' hc'=>by simp at hc';rcases hc' with rfl|hc';exact q0;exact hQ c' hc') hS hO
    exact⟨cs',z,λ k=>by rw[d,h1,h2];exact v k⟩
omit X in
lemma md {F:W->BV}{col:ℕ->ℕ}:∀ (v r:Y W) (cs:Y CmB), (∀ w∈v,col w.s< 2)->(∀ c∈cs,kt F r col c) -> (∀ w∈v,∀ w'∈r,d7 (F w) (F w')=true->col w.s≠col w'.s) -> v.Pairwise (λ a b=>d7 (F b) (F a)=true->col b.s≠col a.s) -> sv (v.map F) cs=true:=by
 intro v;induction v with
 | nil=>intros;rfl
 | cons w v ih =>
  intro r cs hc hcs hvr hpw;rw[D5] at hpw
  obtain⟨h,e,d⟩:=aa4 (F:=F) (r:=r) (col:=col) (w:=w) (hc w (by simp)) (hvr w (by simp))
   cs [F w] [] [] hcs (by simp) (by simp) (by simp)
  change jn (sv (v.map F)) (F w) cs [F w] [] []=true;rw[d]
  exact ih (w :: r) h (λ u hu=>hc u (by simp[hu])) e
   (λ u hu w' hw'=>by
    simp only[A8] at hw';rcases hw' with rfl|hw'
    · exact hpw.1 u hu
    · exact hvr u (by simp[hu]) w' hw') hpw.2
omit X in
lemma yx {F:W->BV}{col:ℕ->ℕ}{v:Y W}(d:∀ w∈v,col w.s< 2)(e:v.Pairwise (λ a b=>d7 (F a) (F b)=true->col a.s≠col b.s)) : sv (v.map F) []=true :=
 md v [] [] d (by simp) (by simp) (e.imp λ h hh=>D3 (h (by rwa[qn])))
def i6 (o:Nat)(w:W):Bool:=!Nat.beq (Nat.land w.sp0 o) 0&&!Nat.beq (Nat.land w.spN o) 0
omit X in
lemma w8 (o:ℕ)(v:Y W):g0 o v=(v.filter (i6 o)).map (aa7 o):=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  change @Bool.rec (λ_=>Y BV)
   (@Bool.rec (λ_=>Y BV) (aa7 o w :: g0 o v) (g0 o v) (Nat.beq (Nat.land w.spN o) 0))
   (g0 o v) (Nat.beq (Nat.land w.sp0 o) 0)=_
  rw[ih,D1];unfold i6
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0<;>simp[h0,h1]
omit X in
lemma x6 {l:ℕ}{w:W}(h:SpOk l w)(i:ℕ) : w.sp0.testBit i=(l.testBit i&&w.s.testBit i&&!w.s.testBit (NN+i)):=by
 rw[h.es0,c8];simp only[b8,B3]
 cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
omit X in
lemma al {l:ℕ}{w:W}(h:SpOk l w)(i:ℕ) : w.spN.testBit i=(l.testBit i&&!w.s.testBit i&&w.s.testBit (NN+i)):=by
 rw[h.esN,h.ep,h.eq];simp only[nl,nx,nsr,B6,A2,D7]
 cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>rfl
omit X in
lemma g6 {l i:ℕ}{v:Y W}{S:I ℕ}(k:aq v S){w:W}(n:w∈v)(h:SpOk l w)(j:(Nat.land w.sp0 (c9 true l v)).testBit i=true) : l.testBit i=true∧Uq NN true S w.s i∧w.s.testBit i=true∧w.s.testBit (NN+i)=false:=by
 simp only[nl,A2,x6 h,B1,E8] at j;obtain⟨⟨⟨d,e⟩,hs2⟩,hoi⟩:=j
 have hu:(Nat.land (sp true l w.s) (c9 true l v)).testBit i=true:=by simp only[nl,A2,c8,b8,B4,d,e,hs2,hoi];rfl
 obtain⟨_,uq⟩:=z6 k n hu;exact⟨d,uq,e,hs2⟩
omit X in
lemma g7 {l i:ℕ}{v:Y W}{S:I ℕ}(k:aq v S){w:W}(n:w∈v)(h:SpOk l w)(j:(Nat.land w.spN (c9 true l v)).testBit i=true) : l.testBit i=true∧Uq NN true S w.s i∧w.s.testBit i=false∧w.s.testBit (NN+i)=true:=by
 simp only[nl,A2,al h,B1,E8] at j;obtain⟨⟨⟨d,e⟩,hs2⟩,hoi⟩:=j
 have hu:(Nat.land (sp true l w.s) (c9 true l v)).testBit i=true:=by simp only[nl,A2,c8,b8,B4,d,e,hs2,hoi];rfl
 obtain⟨_,uq⟩:=z6 k n hu;exact⟨d,uq,e,hs2⟩
omit X in
lemma y7 {l o:ℕ}{w:W}(e:SpOk l w):i6 o w=k6 l o w:=by
 have d:Nat.land (Nat.land (sp true l w.s) o) w.s=Nat.land w.sp0 o:=by
  apply A7;intro i;simp only[nl,A2,c8,x6 e,b8,B4]
  cases l.testBit i<;>cases w.s.testBit i<;>cases w.s.testBit (NN+i)<;>cases o.testBit i<;>rfl
 have v:Nat.beq (Nat.land (Nat.land (sp true l w.s) o) w.s) (Nat.land (sp true l w.s) o)=Nat.beq (Nat.land w.spN o) 0:=by
  rw[d];cases h:Nat.beq (Nat.land w.spN o) 0 with
  | true =>
   have h0:w.spN&&&o=0:=A3 h;rw[J9];apply A7;intro i;have b:=congrArg (λ n=>n.testBit i) h0;simp only[A2,K6,al e] at b;simp only[nl,A2,x6 e,c8,b8,B4]
   cases j:l.testBit i<;>cases k:w.s.testBit i<;>cases t:w.s.testBit (NN+i)<;>cases u:o.testBit i<;>simp_all
  | false =>
   apply E2.2;intro h1;have h2:=A3 h1
   have h0:w.spN&&&o=0:=by
    apply A7;intro i;have b:=congrArg (λ n=>n.testBit i) h2;simp only[nl,A2,x6 e,c8,b8,B4] at b;simp only[A2,K6,al e]
    cases j:l.testBit i<;>cases k:w.s.testBit i<;>cases t:w.s.testBit (NN+i)<;>cases u:o.testBit i<;>simp_all
   rw[show Nat.land w.spN o=0 from h0,E0] at h;simp at h
 unfold i6 k6;dsimp only;rw[bR,bR,v,d]
 cases Nat.beq (Nat.land w.sp0 o) 0<;>cases Nat.beq (Nat.land w.spN o) 0<;>rfl
omit X in
lemma bp (o:ℕ)(v:Y W):∀ k,f3 o v k=decide (k≤ (v.filter (i6 o)).length):=by
 induction v with
 | nil=>intro k;cases k<;>rfl
 | cons w v ih =>
  intro k
  change(@Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) (f3 o v (Nat.pred k)) true (Nat.beq k 1))
    (f3 o v k) (Nat.beq (Nat.land w.spN o) 0))
   (f3 o v k) (Nat.beq (Nat.land w.sp0 o) 0):J)=_
  rw[D1]
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0
  · have d:i6 o w=true:=by unfold i6;rw[h0,h1];rfl
    simp only[d,J0,G6]
    cases k with
    | zero=>change f3 o v 0=_;rw[ih 0];simp
    | succ k' =>
     cases k' with
     | zero=>rfl
     | succ k'' =>
      have e:Nat.beq (k''+2) 1=false:=by rfl
      change @Bool.rec (λ_=>J) (f3 o v (k''+1)) true (Nat.beq (k''+2) 1)=_;rw[e];simp only[ih];simp
  · have d:i6 o w=false:=by unfold i6;rw[h0,h1];rfl
    simp only[d,H3,J5];exact ih k
  · have d:i6 o w=false:=by unfold i6;rw[h0,h1];rfl
    simp only[d,H3,J5];exact ih k
  · have d:i6 o w=false:=by unfold i6;rw[h0,h1];rfl
    simp only[d,H3,J5];exact ih k
omit X in
lemma p8 {l o:ℕ}{v:Y W}(j:∀ w∈v,SpOk l w)(h:f3 o v 2=true):l0 l o v false=true:=by
 rw[bp,G9] at h
 have e:∀ {u:Y W} {seen:J},(∀ w∈u,SpOk l w) ->
   (seen=true∧(u.filter (i6 o)).length ≥ 1∨(u.filter (i6 o)).length ≥ 2) ->
   l0 l o u seen=true:=by
  intro u;induction u with
  | nil=>intro seen _ hs;simp at hs
  | cons w u ih =>
   intro seen hu hs;have hw:=hu w (by simp);have d:∀ x∈u,SpOk l x:=λ x hx=>hu x (by simp[hx]);change(@Bool.rec (λ_=>J) (l0 l o u seen) (@Bool.rec (λ_=>J) (l0 l o u true) true seen) (k6 l o w):J)=true;rw[bR,bR,<-y7 hw];rw[D1] at hs
   cases hb:i6 o w with
   | false =>
    rw[hb] at hs;simp only[H3,J5,B3] at hs⊢
    exact ih d hs
   | true =>
    rw[hb] at hs;simp only[J0,B4,G6] at hs⊢
    cases seen with
    | true=>rfl
    | false =>
     simp only[B3];refine ih d (A4 ⟨rfl,?_⟩)
     rcases hs with ⟨hc,_⟩|h2;simp at hc;omega
 exact e j (A5 h)
lemma af {k t z:ℕ}{v:Y W}{S:I ℕ}(n:StOk P T l k t z v S){w:W}(u:w∈v)(hb:i6 (c9 true l v) w=true):Bad NN m T S w.s:=by
 unfold i6 at hb;simp only[B1,E8] at hb;have d:(Nat.land w.sp0 (c9 true l v))≠0:=λ e=>by rw[e,E0] at hb;simp at hb
 have h:(Nat.land w.spN (c9 true l v))≠0:=λ e=>by rw[e,E0] at hb;simp at hb
 obtain⟨i,hi⟩:=F1 d;obtain⟨j,hj⟩:=F1 h;obtain⟨li,ui,pi,_⟩:=g6 n.rep u (n.spok w u) hi;obtain⟨lj,uj,pj,_⟩:=g7 n.rep u (n.spok w u) hj;exact⟨i,j,(X.lg i li).1,(X.lg j lj).1,ui,uj,pi,pj⟩
lemma s6 {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(j:a∈v)(hb:b∈v){va vb:J}(h:((bif va then Nat.land a.sp0 (c9 true l v) else Nat.land a.spN (c9 true l v))+AA&&&HX) &&& ((bif vb then Nat.land b.sp0 (c9 true l v) else Nat.land b.spN (c9 true l v))+AA&&&HX)≠0) : fu NN m T S a.s b.s va vb:=by
 obtain⟨k0,e⟩:=F1 h;simp only[A2,B1] at e;rw[ag2] at e;obtain⟨s,n,rfl⟩:=ab e.1.2
 have u:∀ i,(bif va then Nat.land a.sp0 (c9 true l v) else Nat.land a.spN (c9 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases va with
  | true=>exact(X.lg i (g6 d.rep j (d.spok a j) hi).1).2
  | false=>exact(X.lg i (g7 d.rep j (d.spok a j) hi).1).2
 have h0:∀ i,(bif vb then Nat.land b.sp0 (c9 true l v) else Nat.land b.spN (c9 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases vb with
  | true=>exact(X.lg i (g6 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (g7 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨i1,a1,a2,a3⟩:=d4 s8 u n e.1.1;obtain⟨i2,b1,b2,b3⟩:=d4 s8 h0 n e.2.1
 have qa:l.testBit i1=true∧Uq NN true S a.s i1∧a.s.testBit i1=va:=by
  cases va with
  | true=>obtain⟨l1,u1,p1,_⟩:=g6 d.rep j (d.spok a j) a3;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=g7 d.rep j (d.spok a j) a3;exact⟨l1,u1,p1⟩
 have qb:l.testBit i2=true∧Uq NN true S b.s i2∧b.s.testBit i2=vb:=by
  cases vb with
  | true=>obtain⟨l2,u2,p2,_⟩:=g6 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
  | false=>obtain⟨l2,u2,p2,_⟩:=g7 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
 refine A4 ⟨i1,i2,(X.lg i1 qa.1).1,(X.lg i2 qb.1).1,?_,qa.2.1,qb.2.1,qa.2.2,qb.2.2⟩;intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').1 _ _ ⟨s,n,a1,a2,b1,b2⟩ qa.1 qb.1
lemma s7 {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(j:a∈v)(hb:b∈v){va vb:J}(h:((bif va then Nat.land a.spN (c9 true l v) else Nat.land a.sp0 (c9 true l v))+AA&&&HY) &&& ((bif vb then Nat.land b.spN (c9 true l v) else Nat.land b.sp0 (c9 true l v))+AA&&&HY)≠0) : fu NN m T S a.s b.s va vb:=by
 obtain⟨k0,e⟩:=F1 h;simp only[A2,B1] at e;rw[ag3] at e;obtain⟨s,n,rfl⟩:=ab e.1.2
 have u:∀ i,(bif va then Nat.land a.spN (c9 true l v) else Nat.land a.sp0 (c9 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases va with
  | true=>exact(X.lg i (g7 d.rep j (d.spok a j) hi).1).2
  | false=>exact(X.lg i (g6 d.rep j (d.spok a j) hi).1).2
 have h0:∀ i,(bif vb then Nat.land b.spN (c9 true l v) else Nat.land b.sp0 (c9 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases vb with
  | true=>exact(X.lg i (g7 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (g6 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨j1,a1,a2,a3⟩:=d4 s9 u n e.1.1;obtain⟨j2,b1,b2,b3⟩:=d4 s9 h0 n e.2.1
 have qa:l.testBit j1=true∧Uq NN true S a.s j1∧a.s.testBit (NN+j1)=va:=by
  cases va with
  | true=>obtain⟨l1,u1,_,p1⟩:=g7 d.rep j (d.spok a j) a3;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,_,p1⟩:=g6 d.rep j (d.spok a j) a3;exact⟨l1,u1,p1⟩
 have qb:l.testBit j2=true∧Uq NN true S b.s j2∧b.s.testBit (NN+j2)=vb:=by
  cases vb with
  | true=>obtain⟨l2,u2,_,p2⟩:=g7 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
  | false=>obtain⟨l2,u2,_,p2⟩:=g6 d.rep hb (d.spok b hb) b3;exact⟨l2,u2,p2⟩
 refine A5 ⟨j1,j2,(X.lg j1 qa.1).1,(X.lg j2 qb.1).1,?_,qa.2.1,qb.2.1,qa.2.2,qb.2.2⟩;intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').2 _ _ ⟨s,n,a1,a2,b1,b2⟩ qa.1 qb.1
omit X in
lemma qp {a b:BV}(d:d7 a b=true) : (a.g1x&&&b.g0x≠0∨a.g1y&&&b.g0y≠0∨a.g0x&&&b.g1x≠0∨a.g0y&&&b.g1y≠0) ∨ ((a.g1x&&&b.g1x≠0∨a.g1y&&&b.g1y≠0)∧(a.g0x&&&b.g0x≠0∨a.g0y&&&b.g0y≠0)):=by
 have bn:∀ x:ℕ,Nat.beq x 0=false->x≠0:=λ x h e=>by rw[e,E0] at h;simp at h
 unfold d7 at d;simp only[bR,nl] at d
 cases h1:Nat.beq (a.g1x&&&b.g0x) 0
 · exact A4 (A4 (bn _ h1))
 cases h2:Nat.beq (a.g1y&&&b.g0y) 0
 · exact A4 (A5 (A4 (bn _ h2)))
 cases h3:Nat.beq (a.g0x&&&b.g1x) 0
 · exact A4 (A5 (A5 (A4 (bn _ h3))))
 cases h4:Nat.beq (a.g0y&&&b.g1y) 0
 · exact A4 (A5 (A5 (A5 (bn _ h4))))
 rw[h1,h2,h3,h4] at d;simp only[B4] at d
 cases h5:Nat.beq (a.g1x&&&b.g1x) 0
 · rw[h5] at d;simp only[B3] at d
   cases h7:Nat.beq (a.g0x&&&b.g0x) 0
   · exact A5 ⟨A4 (bn _ h5),A4 (bn _ h7)⟩
   cases h8:Nat.beq (a.g0y&&&b.g0y) 0
   · exact A5 ⟨A4 (bn _ h5),A5 (bn _ h8)⟩
   rw[h7,h8] at d;simp at d
 · cases h6:Nat.beq (a.g1y&&&b.g1y) 0
   · rw[h5,h6] at d;simp only[B4,B3] at d
     cases h7:Nat.beq (a.g0x&&&b.g0x) 0
     · exact A5 ⟨A5 (bn _ h6),A4 (bn _ h7)⟩
     cases h8:Nat.beq (a.g0y&&&b.g0y) 0
     · exact A5 ⟨A5 (bn _ h6),A5 (bn _ h8)⟩
     rw[h7,h8] at d;simp at d
   · rw[h5,h6] at d;simp at d
lemma qm {k t z:ℕ}{v:Y W}{S:I ℕ}(e:StOk P T l k t z v S){a b:W}(d:a∈v)(hb:b∈v)(j:d7 (aa7 (c9 true l v) a) (aa7 (c9 true l v) b)=true) : ls NN m T S a.s b.s:=by
 rcases qp j with (h|h|h|h)|⟨h1|h1,h2|h2⟩
 · exact A4 (s6 X e d hb (va:=true) (vb:=false) h)
 · exact A4 (s7 X e d hb (va:=true) (vb:=false) h)
 · exact A5 (A4 (s6 X e d hb (va:=false) (vb:=true) h))
 · exact A5 (A4 (s7 X e d hb (va:=false) (vb:=true) h))
 · exact A5 (A5 ⟨s6 X e d hb (va:=true) (vb:=true) h1,s6 X e d hb (va:=false) (vb:=false) h2⟩)
 · exact A5 (A5 ⟨s6 X e d hb (va:=true) (vb:=true) h1,s7 X e d hb (va:=false) (vb:=false) h2⟩)
 · exact A5 (A5 ⟨s7 X e d hb (va:=true) (vb:=true) h1,s6 X e d hb (va:=false) (vb:=false) h2⟩)
 · exact A5 (A5 ⟨s7 X e d hb (va:=true) (vb:=true) h1,s7 X e d hb (va:=false) (vb:=false) h2⟩)
lemma xb {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S){a b:W}(e:a∈v)(hb:b∈v){pa pb:J}(u:r9 ((bif pa then Nat.land a.sp0 (c9 true l v) else Nat.land a.spN (c9 true l v))+AA) ((bif pb then Nat.land b.sp0 (c9 true l v) else Nat.land b.spN (c9 true l v))+AA)=true) : Ht NN m T true S a.s b.s:=by
 obtain⟨⟨s,h,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=dj u
 have j:∀ i,(bif pa then Nat.land a.sp0 (c9 true l v) else Nat.land a.spN (c9 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases pa with
  | true=>exact(X.lg i (g6 d.rep e (d.spok a e) hi).1).2
  | false=>exact(X.lg i (g7 d.rep e (d.spok a e) hi).1).2
 have n:∀ i,(bif pb then Nat.land b.sp0 (c9 true l v) else Nat.land b.spN (c9 true l v)).testBit i=true->AA.testBit i=true:=by
  intro i hi;cases pb with
  | true=>exact(X.lg i (g6 d.rep hb (d.spok b hb) hi).1).2
  | false=>exact(X.lg i (g7 d.rep hb (d.spok b hb) hi).1).2
 obtain⟨i1,a1,a2,a3⟩:=d4 s8 j h x1;obtain⟨i2,b1,b2,b3⟩:=d4 s8 n h x2;obtain⟨j1,c1,c2,c3⟩:=d4 s9 j hs2 y1;obtain⟨j2,d1,d2,d3⟩:=d4 s9 n hs2 y2
 have qa:∀ {i},(bif pa then Nat.land a.sp0 (c9 true l v) else Nat.land a.spN (c9 true l v)).testBit i=true ->
   l.testBit i=true∧Uq NN true S a.s i∧a.s.testBit i=pa:=by
  intro i hi;cases pa with
  | true=>obtain⟨l1,u1,p1,_⟩:=g6 d.rep e (d.spok a e) hi;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=g7 d.rep e (d.spok a e) hi;exact⟨l1,u1,p1⟩
 have qb:∀ {i},(bif pb then Nat.land b.sp0 (c9 true l v) else Nat.land b.spN (c9 true l v)).testBit i=true ->
   l.testBit i=true∧Uq NN true S b.s i∧b.s.testBit i=pb:=by
  intro i hi;cases pb with
  | true=>obtain⟨l1,u1,p1,_⟩:=g6 d.rep hb (d.spok b hb) hi;exact⟨l1,u1,p1⟩
  | false=>obtain⟨l1,u1,p1,_⟩:=g7 d.rep hb (d.spok b hb) hi;exact⟨l1,u1,p1⟩
 obtain⟨l1,u1,p1⟩:=qa a3;obtain⟨l2,u2,p2⟩:=qb b3;obtain⟨l3,u3,p3⟩:=qa c3;obtain⟨l4,u4,p4⟩:=qb d3;refine⟨i1,i2,j1,j2,(X.lg _ l1).1,(X.lg _ l2).1,(X.lg _ l3).1,(X.lg _ l4).1,?_,?_,u1,u2,u3,u4,by rw[p1,p3],by rw[p2,p4]⟩
 · intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').1 _ _ ⟨s,h,a1,a2,b1,b2⟩ l1 l2
 · intro w hw;obtain⟨w',hw',rfl⟩:=d.rep.mem.1 hw;exact(d.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ l3 l4
omit X in
lemma tm (f e:ℕ):wb (n5 f) (n5 e)=r9 f e:=by
 have ex:(f&&&HX)&&&(e&&&HX)=(f&&&HX)&&&e:=by rw[<-C0,Nat.and_right_comm f HX e,C0,C2,Nat.and_right_comm]
 have ey:(f&&&HY)&&&(e&&&HY)=(f&&&e)&&&HY:=by rw[<-C0,Nat.and_right_comm f HY e,C0,C2]
 unfold wb n5 r9;simp only[nl];rw[ex,ey]
omit X in
lemma dk {f:ℕ}{m:Y ℕ}(h:∀ e∈m,r9 f e=false) : x9 (n5 f) (m.map n5)=false:=by
 induction m with
 | nil=>rfl
 | cons e m ih =>change(@Bool.rec (λ_=>J) (x9 (n5 f) (m.map n5)) true (wb (n5 f) (n5 e)):J)=false;rw[bR,tm,h e (by simp),ih (λ x hx=>h x (by simp[hx]))];rfl
omit X in
lemma bc {l o:ℕ}{v:Y W}(e:∀ w∈v,SpOk l w) : f3 o v 1=r8 l o v:=by
 induction v with
 | nil=>rfl
 | cons w v ih =>
  have hw:=e w (by simp);have d:∀ u∈v,SpOk l u:=λ u hu=>e u (by simp[hu]);have hb:i6 o w=k6 l o w:=y7 hw;rw[bp,D1];change _=(@Bool.rec (λ_=>J) (r8 l o v) true (k6 l o w):J);rw[bR,<-hb]
  cases h:i6 o w
  · simp only[B3,H3,J5];rw[<-ih d,bp]
  · simp only[B4,J0,G6,G9];omega
omit X in
lemma ss {o:ℕ}{v:Y W}{m:Y ℕ}(h:v.Pairwise (λ a b => ∀ pa pb:J,r9 ((bif pa then Nat.land a.sp0 o else Nat.land a.spN o)+AA) ((bif pb then Nat.land b.sp0 o else Nat.land b.spN o)+AA)=false))(n:∀ f∈m,∀ w∈v,∀ p:J,r9 ((bif p then Nat.land w.sp0 o else Nat.land w.spN o)+AA) f=false) : ce o v (m.map n5)=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[D5] at h
  change(@Bool.rec (λ_=>J)
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) (ce o v (n5 (Nat.add (Nat.land w.spN o) AA) :: n5 (Nat.add (Nat.land w.sp0 o) AA) :: m.map n5)) true (x9 (n5 (Nat.add (Nat.land w.spN o) AA)) (m.map n5)))
     (ce o v (n5 (Nat.add (Nat.land w.sp0 o) AA) :: m.map n5)) (Nat.beq (Nat.land w.spN o) 0))
    true (x9 (n5 (Nat.add (Nat.land w.sp0 o) AA)) (m.map n5)))
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) (ce o v (n5 (Nat.add (Nat.land w.spN o) AA) :: m.map n5)) true (x9 (n5 (Nat.add (Nat.land w.spN o) AA)) (m.map n5)))
    (ce o v (m.map n5)) (Nat.beq (Nat.land w.spN o) 0))
   (Nat.beq (Nat.land w.sp0 o) 0):J)=false
  have j:x9 (n5 (Nat.add (Nat.land w.sp0 o) AA)) (m.map n5)=false :=dk λ f hf=>n f hf w (by simp) true
  have k:x9 (n5 (Nat.add (Nat.land w.spN o) AA)) (m.map n5)=false :=dk λ f hf=>n f hf w (by simp) false
  have d:∀ (p0:J) (m':Y ℕ),
    (∀ f∈m',∀ u∈v,∀ p:J,r9 ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false) ->
    ∀ f∈((bif p0 then Nat.land w.sp0 o else Nat.land w.spN o)+AA) :: m',
    ∀ u∈v,∀ p:J,r9 ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false:=by
   intro p0 m' hm' f hf u hu p;simp only[A8] at hf
   rcases hf with rfl|hf
   · rw[t7];exact h.1 u hu p0 p
   · exact hm' f hf u hu p
  have e:∀ f∈m,∀ u∈v,∀ p:J,r9 ((bif p then Nat.land u.sp0 o else Nat.land u.spN o)+AA) f=false :=λ f hf u hu p=>n f hf u (by simp[hu]) p
  cases h0:Nat.beq (Nat.land w.sp0 o) 0<;>cases h1:Nat.beq (Nat.land w.spN o) 0
  · simp only[j,k];exact ih h.2 (d false _ (d true m e))
  · simp only[j];exact ih h.2 (d true m e)
  · simp only[k];exact ih h.2 (d false m e)
  · exact ih h.2 e
omit X in
lemma ag1 {i:ℕ}:∀ (xs:Y ℕ) (a b:ℕ),(yr xs a b).testBit i=false -> b.testBit i=false∧(∀ x∈xs,¬(a.testBit i=true∧x.testBit i=true)) ∧ xs.Pairwise (λ x y=>¬(x.testBit i=true∧y.testBit i=true)):=by
 intro xs;induction xs with
 | nil=>intro a b h;exact⟨h,by simp,by simp⟩
 | cons x xs ih =>
  intro a b h;change(yr xs (Nat.lor a x) (Nat.lor b (Nat.land a x))).testBit i=false at h;obtain⟨hb,ha,hp⟩:=ih _ _ h;simp only[no,nl,C6,A2,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at hb;refine⟨hb.1,λ y hy ⟨h1,h2⟩=>?_,D5.2 ⟨λ y hy ⟨h1,h2⟩=>ha y hy ⟨by simp[no,h1],h2⟩,hp⟩⟩;simp only[A8] at hy
  rcases hy with rfl|hy
  · rcases hb.2 with h3|h3<;>simp_all
  · exact ha y hy ⟨by simp[no,h1],h2⟩
omit X in
lemma zg {i:ℕ}:∀ xs:Y ℕ,(zf xs).testBit i=true ↔ ∃ x∈xs,x.testBit i=true:=by
 intro xs;induction xs with
 | nil=>simp[zf]
 | cons x xs ih=>change(Nat.lor x (zf xs)).testBit i=true ↔ _;simp[no,ih]
omit X in
def PP (π:ℕ->Bool)(w:W):Prop:=SpOk l w∧(∀ i,w.c.testBit i=true->(w.sp0|||w.spN).testBit i=true) ∧ ∀ i,l.testBit i=true->k4 NN (π w.s) w.s i=true->w.c.testBit i=true
omit X in
lemma PP.lb {π:ℕ->J}{w:W}(h:PP (l:=l) π w){i:ℕ}(hi:w.c.testBit i=true):l.testBit i=true:=by have:=h.2.1 i hi;simp only[C6,x6 h.1,al h.1] at this;revert this;cases l.testBit i<;>simp
lemma uqA {π:ℕ->J}{S:I ℕ}{u:Y W}(t:aq u S)(j:∀ w∈u,PP (l:=l) π w)
  (hcov:∀ i,Lg NN m T i->∃ w∈S,k4 NN (π w) w i=true) {w:W} (hw:w∈u) {i:ℕ}
  (h:(Nat.land w.c (Nat.xor l (yr (u.map W.c) 0 0))).testBit i=true):l.testBit i=true∧ir NN π S w.s i:=by
 simp only[nl,nx,A2,B6,B1] at h;have hl:=(j w hw).lb h.1;have n:(yr (u.map W.c) 0 0).testBit i=false:=by simpa[hl] using h.2
 have k:=F6.1 (ag1 _ 0 0 n).2.2
 haveI:Std.Symm (λ x y:W=>¬(x.c.testBit i=true∧y.c.testBit i=true)):=⟨λ_ _ h h'=>h ⟨h'.2,h'.1⟩⟩
 have d:∀ {a},a∈u->a.s≠w.s->a.c.testBit i=true->False :=λ ha hab h1=>k.forall ha hw (λ e=>hab (congrArg W.s e)) ⟨h1,h.1⟩
 obtain⟨c,hc,hs⟩:=hcov i (X.lg i hl).1;obtain⟨w',hw',rfl⟩:=t.mem.1 hc;have e:w'.s=w.s:=by by_contra hne;exact d hw' hne ((j w' hw').2.2 i hl hs)
 refine⟨hl,by rw[<-e];exact hs,λ c' hc' hne=>?_⟩;obtain⟨w'',hw'',rfl⟩:=t.mem.1 hc';by_contra h3;rw[G2] at h3;exact d hw'' hne ((j w'' hw'').2.2 i hl h3)
omit X in
lemma ei {π:ℕ->J}{S:I ℕ}{w:W}{o:ℕ}(d:SpOk l w)(q:∀ i,(Nat.land w.c o).testBit i=true->ir NN π S w.s i){b:J}(h:Nat.beq (Nat.land (Nat.land w.c o) (bif b then w.sp0 else w.spN)) 0=false):π w.s=b:=by
 obtain⟨i,hi⟩:=F1 (Nat.ne_of_beq_eq_false h);simp only[nl,A2,B1] at hi;have h1:=y9 (q i (by simp[nl,A2,hi.1.1,hi.1.2])).1;have h2:=hi.2
 cases b<;>simp only[B4,B3,x6 d,al d,B1] at h2<;>simp_all
lemma ak9 {π:ℕ->J}{S:I ℕ}{u:Y W}(k:aq u S)(j:∀ w∈u,PP (l:=l) π w)
  (hcov:∀ i,Lg NN m T i->∃ w∈S,k4 NN (π w) w i=true):∀ u0:Y W,(∀ w∈u0,w∈u) ->
  ∃ u',r0S (Nat.xor l (yr (u.map W.c) 0 0)) u0=some u'∧u'.map W.s=u0.map W.s∧∀ w∈u',PP (l:=l) π w:=by
 intro u0;induction u0 with
 | nil=>intro _;exact⟨[],rfl,rfl,by simp⟩
 | cons w u0 ih =>
  intro hsub;obtain⟨u',h1,h2,h3⟩:=ih λ x hx=>hsub x (by simp[hx]);have hw:=hsub w (by simp);have d:=j w hw;have q:=λ i hi=>(uqA X k j hcov hw (i:=i) hi).2;simp only[r0S] at h1⊢;rw[h1];dsimp only
  have sp:∀ x,PP (l:=l) π {w with c:=x} ↔ (∀ i,x.testBit i=true->(w.sp0|||w.spN).testBit i=true) ∧
    ∀ i,l.testBit i=true->k4 NN (π w.s) w.s i=true->x.testBit i=true :=
   λ x=>⟨λ h=>h.2,λ h=>⟨by cases d.1;constructor<;>assumption,h⟩⟩
  have fx:∀ b:J,π w.s=b->PP (l:=l) π {w with c:=bif b then w.sp0 else w.spN}:=by
   intro b hb;rw[sp];refine⟨λ i hi=>by cases b<;>simp_all[C6],λ i hl hs=>?_⟩
   rw[hb] at hs;revert hs
   cases b<;>simp[k4,x6 d.1,al d.1,hl]
  cases h0:Nat.beq (Nat.land (Nat.land w.c (Nat.xor l (yr (u.map W.c) 0 0))) w.sp0) 0 <;>
   cases e:Nat.beq (Nat.land (Nat.land w.c (Nat.xor l (yr (u.map W.c) 0 0))) w.spN) 0
  · have:=(ei d.1 q (b:=true) h0).symm.trans (ei d.1 q (b:=false) e);simp at this
  · exact⟨_,rfl,by simp[h2],by simpa using ⟨fx true (ei d.1 q (b:=true) h0),h3⟩⟩
  · exact⟨_,rfl,by simp[h2],by simpa using ⟨fx false (ei d.1 q (b:=false) e),h3⟩⟩
  · exact⟨_,rfl,by simp[h2],by simpa using ⟨d,h3⟩⟩
lemma wd {k t z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S){n u2:ℕ}(e:∀ i,n.testBit i=true->l.testBit i=true)(j:∀ i,u2.testBit i=true->l.testBit i=true)(hh:r9 (n+AA) (u2+AA)=true) : ∃ i1 i2 j1 j2,n.testBit i1=true∧u2.testBit i2=true∧n.testBit j1=true∧u2.testBit j2=true ∧ (∀ w∈S,w.testBit i1=w.testBit i2)∧∀ w∈S,w.testBit (NN+j1)=w.testBit (NN+j2):=by
 have hu:∀ {u:ℕ},(∀ i,u.testBit i=true->l.testBit i=true)->∀ i,u.testBit i=true->AA.testBit i=true :=λ h i hi=>(X.lg i (h i hi)).2
 obtain⟨⟨s,d,x1,x2⟩,⟨s',hs2,y1,y2⟩⟩:=dj hh;obtain⟨i1,a1,a2,a3⟩:=d4 s8 (hu e) d x1;obtain⟨i2,b1,b2,b3⟩:=d4 s8 (hu j) d x2;obtain⟨j1,c1,c2,c3⟩:=d4 s9 (hu e) hs2 y1;obtain⟨j2,d1,d2,d3⟩:=d4 s9 (hu j) hs2 y2;refine⟨i1,i2,j1,j2,a3,b3,c3,d3,λ w hw=>?_,λ w hw=>?_⟩<;>obtain⟨w',hw',rfl⟩:=hs.rep.mem.1 hw
 · exact(hs.good w' hw').1 _ _ ⟨s,d,a1,a2,b1,b2⟩ (e _ a3) (j _ b3)
 · exact(hs.good w' hw').2 _ _ ⟨s',hs2,c1,c2,d1,d2⟩ (e _ c3) (j _ d3)
omit X in
lemma rx {o:ℕ}{v:Y W}{m:Y ℕ}(d:v.Pairwise (λ a b=>r9 ((b.c&&&o)+AA) ((a.c&&&o)+AA)=false))(e:∀ f∈m,∀ w∈v,r9 f ((w.c&&&o)+AA)=false):rv o v m=false:=by
 induction v generalizing m with
 | nil=>rfl
 | cons w v ih =>
  rw[D5] at d
  change @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (rv o v (Nat.add (Nat.land w.c o) AA :: m)) true
   (w6 (Nat.add (Nat.land w.c o) AA) m)) (rv o v m) (Nat.beq (Nat.land w.c o) 0)=false
  cases Nat.beq (Nat.land w.c o) 0
  · rw[cp (λ f hf=>by rw[t7];exact e f hf w (by simp))]
    exact ih d.2 (λ f hf u hu=>by
     simp only[A8] at hf
     rcases hf with rfl|hf
     · rw[t7];exact d.1 u hu
     · exact e f hf u (by simp[hu]))
  · exact ih d.2 (λ f hf u hu=>e f hf u (by simp[hu]))
omit X in
lemma al5 {f:W->J}:∀ {u:Y W},(∀ w∈u,f w=false) -> @List.rec _ (λ_=>J) false (λ w _ ih=>@Bool.rec (λ_=>J) ih true (f w)) u=false
 | [],_=>rfl
 | w :: u,h=>by
  change @Bool.rec (λ_=>J) _ true (f w)=false;rw[h w (by simp)];exact al5 (λ x hx=>h x (by simp[hx]))
omit X in
lemma jt {o i:ℕ}:∀ {u:Y W},(tx o u).testBit i=true -> ∃ w∈u,Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0=false∧(Nat.land w.c o).testBit i=true
 | [],h=>by simp[tx] at h
 | w :: u,h=>by
  change(@Bool.rec (λ_=>Nat) (Nat.lor (Nat.land w.c o) (tx o u)) (tx o u)
   (Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0)).testBit i=true at h
  cases hb:Nat.beq (Nat.land (Nat.land w.c o) w.spN) 0<;>rw[hb] at h
  · simp only[no,C6,F8] at h
    rcases h with h|h
    · exact⟨w,by simp,hb,h⟩
    · obtain⟨x,hx,h'⟩:=jt h;exact⟨x,by simp[hx],h'⟩
  · obtain⟨x,hx,h'⟩:=jt h;exact⟨x,by simp[hx],h'⟩
lemma ap4 {t k k' z:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k)(hn:v.length+t=k+1)(q6:pos' t=true):r0G l t 4 (rc v)=false:=by
 have q5:=hm.size;have h6:=hs.rep.card;obtain⟨π,d,e,-,q0⟩:=lq (N:=NN) hm.1 hm.2 (by have:=hm.1.pos;omega)
 have h5:∀ u:Y W,aq u S->(∀ w∈u,PP (l:=l) π w)->∀ last (kk:Y W->J),
   (∀ u',aq u' S->(∀ w∈u',PP (l:=l) π w)->kk u'=false)->r0F l t u last kk=false:=by
  intro u hr hp last kk hkk;have q:=λ{w} (hw:w∈u) {i} (hi:_)=>uqA X hr hp d hw (i:=i) hi
  have hc:Nat.beq (zf (u.map W.c)) l=true:=by
   rw[J9];apply A7;intro i;rw[Bool.eq_iff_iff,zg];refine⟨λ⟨x,hx,h⟩=>?_,λ h=>?_⟩
   · obtain⟨w,hw,rfl⟩:=B2.1 hx;exact(hp w hw).lb h
   · obtain⟨c,hc,hs⟩:=d i (X.lg i h).1;obtain⟨w,hw,rfl⟩:=hr.mem.1 hc;exact⟨w.c,C1 hw,(hp w hw).2.2 i h hs⟩
  obtain⟨u',h1,h2,h3⟩:=ak9 X hr hp d u (λ_ h=>h);have h8:aq u' S:=by unfold aq;rw[h2];exact hr
  have h7:=F6.1 hr.1
  have hR:rv (Nat.xor l (yr (u.map W.c) 0 0)) u []=false:=by
   refine rx (h7.imp_of_mem λ{a b} ha hb hab=>?_) (by simp);by_contra hh;rw[G2] at hh;obtain⟨i1,i2,j1,j2,e1,e2,e3,e4,r1,r2⟩:=wd X hs (λ i h=>(q hb h).1) (λ i h=>(q ha h).1) hh
   exact e (X.lg _ (q hb e1).1).1 (X.lg _ (q ha e2).1).1 (X.lg _ (q hb e3).1).1 (X.lg _ (q ha e4).1).1
    (hr.mem.2 ⟨b,hb,rfl⟩) (hr.mem.2 ⟨a,ha,rfl⟩) (D3 hab) r1 r2 (q hb e1).2 (q ha e2).2 (q hb e3).2 (q ha e4).2
  have hN:Nat.beq t 1=true->ak6 (Nat.xor l (yr (u.map W.c) 0 0)) u=false:=by
   intro h1t;unfold ak6;dsimp only
   cases q4:Nat.beq (tx (Nat.xor l (yr (u.map W.c) 0 0)) u) 0
   · refine al5 (λ w hw=>?_);by_contra hcon;rw[G2,B1,E8] at hcon
     have hb:∀ {i},(tx (Nat.xor l (yr (u.map W.c) 0 0)) u).testBit i=true->∃ x∈u,π x.s=false∧(l.testBit i=true∧ir NN π S x.s i):=by intro i h;obtain⟨x,hx,hn,hi⟩:=jt h;exact⟨x,hx,ei (hp x hx).1 (λ j hj=>(q hx hj).2) (b:=false) hn,q hx hi⟩
     obtain⟨i1,i2,j1,j2,e1,e2,e3,e4,r1,r2⟩:=wd X hs (λ i h=>let ⟨_,_,_,h'⟩:=hb h;h'.1) (λ i h=>(q hw h).1) hcon.2;obtain⟨x1,q2,p1,l1,u1⟩:=hb e1;obtain⟨x2,q3,p2,l2,u2⟩:=hb e3
     exact q0 (A3 h1t) (X.lg _ (q hw e2).1).1 (X.lg _ l1).1 (X.lg _ (q hw e4).1).1 (X.lg _ l2).1 (hr.mem.2 ⟨w,hw,rfl⟩)
      (hr.mem.2 ⟨x1,q2,rfl⟩) (hr.mem.2 ⟨x2,q3,rfl⟩) (ei (hp w hw).1 (λ j hj=>(q hw hj).2) (b:=true) hcon.1) p1 p2
      (λ x hx=>(r1 x hx).symm) (λ x hx=>(r2 x hx).symm) (q hw e2).2 u1 (q hw e4).2 u2
   · rfl
  unfold r0F;rw[ae9];dsimp only;rw[hc,h1];dsimp only;rw[hkk u' h8 h3,hR]
  cases h:Nat.beq t 1
  · cases (last||Nat.beq (xy u') (xy u))<;>rfl
  · rw[hN h];cases (last||Nat.beq (xy u') (xy u))<;>rfl
 have h4:∀ w∈rc v,PP (l:=l) π w:=by
  intro w hw;rw[we] at hw;obtain⟨w0,q1,rfl⟩:=B2.1 hw;have h0:=hs.spok w0 q1;refine⟨by cases h0;constructor<;>assumption,λ i h=>h,λ i hl hsp=>?_⟩
  have:=g9 hsp;dsimp only at this⊢
  simp only[b8,B4] at this;rw[no,C6,x6 h0,al h0,hl];revert this
  cases w0.s.testBit i<;>cases w0.s.testBit (NN+i)<;>simp
 have h9:aq (rc v) S:=by unfold aq;rw[we,J6];exact hs.rep
 have kG:∀ n u,aq u S->(∀ w∈u,PP (l:=l) π w)->r0G l t n u=false:=by
  intro n;induction n with
  | zero=>intro u hr hp;exact h5 u hr hp true _ (λ_ _ _=>rfl)
  | succ n ih=>intro u hr hp;exact h5 u hr hp false _ ih
 exact kG 4 _ h9 h4
lemma p5 {k k' t z:ℕ}{v:Y W}{S:I ℕ}(u:StOk P T l k t z v S)(hm:Min R m T k' t S)(hk:k'≤ k) : ∃ y,(∀ F:ℕ->J,gi t l (k+1 - t) v F=F y)∧(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):=by
 have hsz:=hm.size;have hcard:=u.rep.card;let d:=pos' t;let o:=c9 d l v;let v':=v.filter (λ w=>!Nat.beq (Nat.land w.sp0 o) 0||(d&&!Nat.beq (Nat.land w.spN o) 0));let F0:W->ℕ:=λ w=>fd d l o w;have n:v'.Sublist v:=F5
 have q6:∃ (x:ℕ) (f:ℕ->ℕ),S.card+t+x=k'+1∧(∀ a∈S,f a≤ x) ∧
   v'.Pairwise (λ a b=>r9 (F0 a) (F0 b)=true->f a.s≠f b.s):=by
  obtain⟨x,f,q1,q2,q3⟩:=qi (N:=NN) (e:=d) hm.1 hm.2 (by
   rcases L1 t with h|h;exact A5 h;exact A4 (by simp[d,pos',h]))
  have a4:v.Pairwise (λ a b=>a.s≠b.s):=F6.1 u.rep.1;refine⟨x,f,q1,q2,(a4.sublist n).imp_of_mem λ{a b} ha hb hab hh=>?_⟩;exact q3 a.s (u.rep.mem.2 ⟨a,n.subset ha,rfl⟩) b.s (u.rep.mem.2 ⟨b,n.subset hb,rfl⟩) hab (zu X u (n.subset ha) (n.subset hb) hh)
 let o1:=c9 true l v;let vb:=v.filter (i6 o1);let FB:W->BV:=aa7 o1;have h0:vb.Sublist v:=F5
 have q5:t=1->∃ (x:ℕ) (f:ℕ->ℕ),S.card+x=k'∧(∀ w∈vb,f w.s< x) ∧
   vb.Pairwise (λ a b=>d7 (FB a) (FB b)=true->f a.s≠f b.s):=by
  rintro rfl;obtain⟨x,f,q1,q2,q3⟩:=ah7 (N:=NN) hm.1 hm.2;have a4:v.Pairwise (λ a b=>a.s≠b.s):=F6.1 u.rep.1;refine⟨x,f,q1,λ w hw=>?_,(a4.sublist h0).imp_of_mem λ{a b} ha hb hab hc=>?_⟩
  · have z3:=h0.subset hw;have hwb:i6 o1 w=true:=(D6.1 hw).2;exact q2 w.s (u.rep.mem.2 ⟨w,z3,rfl⟩) (af X u z3 hwb)
  · have u3:=h0.subset ha;have u4:=h0.subset hb
    exact q3 a.s (u.rep.mem.2 ⟨a,u3,rfl⟩) b.s (u.rep.mem.2 ⟨b,u4,rfl⟩) hab
     (af X u u3 (D6.1 ha).2) (af X u u4 (D6.1 hb).2)
     (qm X u u3 u4 hc)
 have e:∀ F:ℕ->J,gi t l (k+1 - t) v F =
   bif Nat.beq v.length (k+1 - t) then (bif pos' t then (bif (f3 o v 1||r0G l t 4 (rc v)) then false else F 0) else (bif cx (pos' t) o v [] then false else F 0)) else
   (bif Nat.beq (v.length+1) (k+1 - t) then
    (bif Nat.beq t 1 then
     ((λ bs=>@List.rec _ (λ_=>J) (kj true o v F)
      (λ_ t1 _=>@List.rec _ (λ_=>J)
       (bif ce o v [] then false else F 0)
       (λ_ _ _=>bif it bs then false else (bif ce o v [] then false else F 1)) t1) bs) (g0 o v))
    else kj d o v F) else
   (bif Nat.beq (v.length+2) (k+1 - t) then
    (bif Nat.ble 3 v.length then
     (bif (bif Nat.beq t 1 then (bif f3 o v 3 then (bif sv (g0 o v) [] then false else true) else false) else false) then false else
      (bif Nat.ble 4 v.length then (bif yz (v'.map F0) then false else F 0) else F 0))
    else F 0) else
   (bif Nat.beq (v.length+3) (k+1 - t) then
    (bif Nat.ble 4 v.length then
     (bif (bif Nat.beq t 1 then (bif f3 o v 4 then qj (g0 o v) else false) else false) then false else
      (bif Nat.ble 5 v.length then (bif zd (v'.map F0) then false else F 0) else F 0))
    else F 0) else
   (bif Nat.beq (v.length+4) (k+1 - t) then (bif Nat.ble 6 v.length then (bif ac9 (v'.map F0) then false else F 0) else F 0) else F 0)))):=by
  intro F;have y2:pos t=pos' t:=by cases t<;>simp[pos,pos']
  unfold gi;rw[y2,j9 X u hm hk];unfold aq7;simp only[y2,wn u.spok,fe u.spok,p9,bR];rfl
 cases h1:Nat.beq v.length (k+1 - t) with
 | true =>
  have h1':=A3 h1;have hr:=af7 X u hm hk (by omega)
  have hb:pos' t=true->(f3 o v 1||r0G l t 4 (rc v))=false:=λ q4=>by
   have q:f3 o v 1=false:=by rw[bc u.spok];exact lv X u hm hk (by omega) q4
   rw[q,ap4 X u hm hk (by omega) q4];rfl
  exact⟨0,λ F=>by rw[e,h1,hr];cases q4:pos' t;rfl;rw[hb q4];rfl,A4 rfl⟩
 | false =>
  cases h2:Nat.beq (v.length+1) (k+1 - t) with
  | true =>
   have h2':=A3 h2
   have q7:∃ y,(∀ F:ℕ->J,kj d o v F=F y) ∧
     (y=0∨(y=1∧v.length+t=k∧NK R m T k' t S)):=by
    have a1:∀ F:ℕ->J,kj d o v F =
      (bif dx (v'.map F0) then (bif (pos' t&&f3 o v 2) then F 1 else F 0) else
       (λ r=>bif Nat.beq r 0 then false else bif Nat.beq r 1 then (bif (pos' t&&f3 o v 2) then F 1 else F 0) else F 1) (qg (v'.map F0) [])):=by
     intro F;unfold kj;simp only[fe u.spok,bR];rfl
    cases h9:dx (v'.map F0) with
    | true =>
     cases hg:(pos' t&&f3 o v 2) with
     | false=>exact⟨0,λ F=>by rw[a1,h9,hg];rfl,A4 rfl⟩
     | true =>
      obtain⟨q4,u2⟩:pos' t=true∧f3 o v 2=true:=by simpa using hg
      exact⟨1,λ F=>by rw[a1,h9,hg];rfl,A5 ⟨rfl,by omega,ed X u hm (by omega) q4 (p8 u.spok u2)⟩⟩
    | false =>
     obtain⟨x,f,q1,q2,q3⟩:=q6
     have b0:v'.Pairwise (λ a b=>r9 (F0 b) (F0 a)=true->f b.s≠f a.s) :=q3.imp λ h hh=>D3 (h (by rwa[t7]))
     have y1:(v'++[]).Nodup:=by simpa using u.rep.nodup.sublist n
     obtain⟨cs,v1,h8⟩:=sx (F0:=F0) (col:=f) v' [] [] (λ w hw=>by have:=q2 w.s (u.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega)
      ⟨[],List.Forall₂.nil,List.nodup_nil,by simp⟩ y1 (by simp) b0
     cases g1:l9 cs false with
     | true =>
      cases hg:(pos' t&&f3 o v 2) with
      | false=>exact⟨0,λ F=>by rw[a1,h9,h8,g1,hg];rfl,A4 rfl⟩
      | true =>
       obtain⟨q4,u2⟩:pos' t=true∧f3 o v 2=true:=by simpa using hg
       exact⟨1,λ F=>by rw[a1,h9,h8,g1,hg];rfl,A5 ⟨rfl,by omega,ed X u hm (by omega) q4 (p8 u.spok u2)⟩⟩
     | false =>
      refine⟨1,λ F=>by rw[a1,h9,h8,g1];rfl,A5 ⟨rfl,by omega,ab0 hm (by omega) λ a ha=>?_⟩⟩
      obtain⟨wa,z2,rfl⟩:=u.rep.mem.1 ha;obtain⟨ws,hcw,v4,z0⟩:=v1;obtain⟨p,q,hp,hq,hpq,hpw,hqw,hh⟩:=gf cs ws false wa hcw v4 z0 (by simp) g1;have c3:p∈v:=n.subset (by simpa using hp);have c4:q∈v:=n.subset (by simpa using hq)
      exact⟨p.s,q.s,u.rep.mem.2 ⟨p,c3,rfl⟩,u.rep.mem.2 ⟨q,c4,rfl⟩,
       λ eq=>hpq (u.rep.inj c3 c4 eq),λ eq=>hpw (u.rep.inj c3 z2 eq),
       λ eq=>hqw (u.rep.inj c4 z2 eq),zu X u c3 c4 hh⟩
   cases h7:Nat.beq t 1 with
   | false =>obtain⟨y,c1,hy⟩:=q7;exact⟨y,λ F=>by rw[e,h1,h2,h7];exact c1 F,hy⟩
   | true =>
    have h6:t=1:=A3 h7;have v2:d=true:=by dsimp only[d];rw[h6];rfl
    have q0:o=o1:=by dsimp only[o,o1];rw[v2]
    have c2:g0 o v=vb.map FB:=by rw[q0,w8]
    cases q8:vb with
    | nil =>obtain⟨y,c1,hy⟩:=q7;rw[v2] at c1;exact⟨y,λ F=>by rw[e,h1,h2,h7,c2,q8];exact c1 F,hy⟩
    | cons w0 wr =>
     have z1:w0∈vb:=by rw[q8];simp
     have c0:w0∈v:=h0.subset z1;have a2:Bad NN m T S w0.s:=af X u c0 (D6.1 z1).2
     have v3:S.card+1=k':=by
      by_contra hne;have g2:S.card+t=k'+1:=by omega
      obtain⟨i,j,li,lj,ui,uj,pi,pj⟩:=a2;have u0:=lp hm.1 hm.2 g2 li lj (u.rep.mem.2 ⟨w0,c0,rfl⟩) ui uj;rw[pi,pj] at u0;simp at u0
     have u1:ce o v []=false:=by
      rw[q0];have a4:v.Pairwise (λ a b=>a.s≠b.s):=F6.1 u.rep.1;refine ss (m:=[]) ?_ (by simp);refine a4.imp_of_mem λ{a b} ha hb hab pa pb=>?_;by_contra hh;rw[G2] at hh;subst h6
      exact ym hm.1 hm.2 v3 (u.rep.mem.2 ⟨w0,c0,rfl⟩) a2
       (u.rep.mem.2 ⟨a,ha,rfl⟩) (u.rep.mem.2 ⟨b,hb,rfl⟩) hab (xb X u ha hb hh)
     cases wr with
     | nil =>exact⟨0,λ F=>by rw[e,h1,h2,h7,c2,q8];simp[u1],A4 rfl⟩
     | cons w1 wr' =>
      obtain⟨x,f,q1,q2,q3⟩:=q5 h6
      have hEB:it (g0 o v)=false:=by rw[q0,w8];exact ku (col:=f) (λ w hw=>by have:=q2 w hw;omega) q3
      have hb2:f3 o v 2=true:=by rw[q0,bp,G9];change 2≤ vb.length;rw[q8];simp
      have x1:l0 l (c9 (pos' t) l v) v false=true :=p8 u.spok hb2
      exact⟨1,λ F=>by rw[e,h1,h2,h7];dsimp only;rw[c2,q8];simp only[D0];rw[<-D0,<-D0,<-q8,<-c2,hEB,u1];rfl,
       A5 ⟨rfl,by omega,ed X u hm (by omega) v2 x1⟩⟩
  | false =>
   cases h3:Nat.beq (v.length+2) (k+1 - t) with
   | true =>
    have h3':=A3 h3;obtain⟨x,f,q1,q2,q3⟩:=q6;have a3:yz (v'.map F0)=false:=qk (col:=f) (λ w hw=>by have:=q2 w.s (u.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
    have w2:(bif Nat.beq t 1 then (bif f3 o v 3 then (bif sv (g0 o v) [] then false else true) else false) else false)=false:=by
     cases h7:Nat.beq t 1 with
     | false=>rfl
     | true =>
      have h6:=A3 h7;have q0:o=o1:=by dsimp only[o,o1,d];rw[h6];rfl
      obtain⟨xB,fB,b1,b2,b3⟩:=q5 h6
      have h8:sv (g0 o v) []=true:=by rw[q0,w8];exact yx (col:=fB) (λ w hw=>by have:=b2 w hw;omega) b3
      simp[h8]
    exact⟨0,λ F=>by rw[e,h1,h2,h3,w2];cases Nat.ble 3 v.length<;>cases Nat.ble 4 v.length<;>simp[a3],A4 rfl⟩
   | false =>
    cases h4:Nat.beq (v.length+3) (k+1 - t) with
    | true =>
     have h4':=A3 h4;obtain⟨x,f,q1,q2,q3⟩:=q6;have a3:zd (v'.map F0)=false:=ql (col:=f) (λ w hw=>by have:=q2 w.s (u.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
     have x0:(bif Nat.beq t 1 then (bif f3 o v 4 then qj (g0 o v) else false) else false)=false:=by
      cases h7:Nat.beq t 1 with
      | false=>rfl
      | true =>
       have h6:=A3 h7;have q0:o=o1:=by dsimp only[o,o1,d];rw[h6];rfl
       obtain⟨xB,fB,b1,b2,b3⟩:=q5 h6
       have x2:qj (g0 o v)=false:=by rw[q0,w8];exact wv (col:=fB) (λ w hw=>by have:=b2 w hw;omega) b3
       simp[x2]
     exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,x0];cases Nat.ble 4 v.length<;>cases Nat.ble 5 v.length<;>simp[a3],A4 rfl⟩
    | false =>
     cases h5:Nat.beq (v.length+4) (k+1 - t) with
     | true =>
      have h5':=A3 h5;obtain⟨x,f,q1,q2,q3⟩:=q6;have a3:ac9 (v'.map F0)=false:=ze (col:=f) (λ w hw=>by have:=q2 w.s (u.rep.mem.2 ⟨w,n.subset hw,rfl⟩);omega) q3
      exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,h5];cases Nat.ble 6 v.length<;>simp[a3],A4 rfl⟩
     | false=>exact⟨0,λ F=>by rw[e,h1,h2,h3,h4,h5];rfl,A4 rfl⟩
lemma am7 {t k k' z:ℕ}{v:Y W}{S:I ℕ}{b:J}(u:StOk P T l k t z v S)(n:Live R m T k' t S)(h:cv (pos' t) l v b=false):b=false:=by
 have e:Nat.beq (cov (pos' t) l v) l=true:=by
  rw[J9];apply A7;intro i
  cases d:l.testBit i with
  | false =>by_contra hc;obtain⟨w,_,hw⟩:=(m9 _ _ _ _).1 (by simpa using hc);rw[c8,d] at hw;simp at hw
  | true =>rw[m9];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=X.lg i d;obtain⟨w,hw,j⟩:=n.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=u.rep.mem.1 hw;exact⟨w',hw',by rw[c8,d,j];rfl⟩
 simp only[cv,bR,e,cond_true] at h
 cases hp:pos' t<;>rw[hp] at h<;>simpa using h
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma d8 {nr:ℕ}{f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{a c:W}{j:J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(a4:S'.card≤ e)(hb:Bi R j a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(hp:f7 n e (w7 nr f m g e (Nat.pred n) z v) a c (Nat.beq (ky d j l (c9 d l v) a c) 0) (Nat.beq (ky d j l (c9 d l v) c a) 0) (f4 j a c).s (f4 j a c).p (f4 j a c).q (f4 j a c).a (f4 j a c).b=false) : ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=b4 nr j a c∨w∈v:=by
 subst hd hn;have a1:=hb.min hl hm.2;have a3:=hl.pos;have q6:=hb.fresh hl hm.2;have q5:∀ w∈v,w.s≠(b4 nr j a c).s:=λ w hw e=>q6 (by rw[<-n6 nr,<-e];exact b7 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩));have q0:(f4 j a c).s≠0:=λ e=>q6 (by rw[<-u8,e];simp[C]);have q3:(f4 j a c).s≠m:=λ e=>q6 (by rw[<-u8,e];simp[C]);obtain⟨r0,a2,h7⟩:=jk (b4 nr j a c) v q5;obtain⟨s1,s2,s3,s4⟩:=xx q5 a2 hs.rep.1 ha hc hb.1;generalize hoa:Nat.beq (ky (pos' t) j l (c9 (pos' t) l v) a c) 0=da at hp;generalize hoc:Nat.beq (ky (pos' t) j l (c9 (pos' t) l v) c a) 0=dc at hp
 have q4:∀ {x y:W},(∀ i,(Nat.land (sp (pos' t) l x.s) (c9 (pos' t) l v)).testBit i=true->bif j then y.s.testBit (NN+i)=false else y.s.testBit i=true) ->
   ky (pos' t) j l (c9 (pos' t) l v) x y=0:=by
  intro x y hu;unfold ky;generalize Nat.land (sp (pos' t) l x.s) (c9 (pos' t) l v)=u at *
  cases j
  · simp only[B3,nl,nx] at hu⊢;apply A7;intro i;have:=hu i;rw[B6,A2];cases h1:u.testBit i<;>simp_all
  · simp only[B4,nl,nsr] at hu⊢;apply A7;intro i;have:=hu i;rw[A2,D7];cases h1:u.testBit i<;>simp_all
 have fa:a.s∉S'->da=true:=λ h=>by rw[<-hoa,q4 λ i hi=>vu X hs.rep hb hl ha h hi];rfl
 have fc:c.s∉S'->dc=true:=λ h=>by rw[<-hoc,q4 λ i hi=>vu X hs.rep hb.symm hl hc h hi];rfl
 have b1:2≤ v.length:=by
  rw[<-hs.rep.card];have:({a.s,c.s}:I ℕ)⊆S:=by intro x hx;simp at hx;rcases hx with rfl|rfl;exacts [hb.sub.1,hb.sub.2.1]
  have h2:=H8 this;rwa[Finset.card_pair hb.1] at h2
 have b0:Nat.pred v.length+1=v.length:=by simp[Nat.pred_eq_sub_one];omega
 have h8:∀ {ka kc:J} {r:Y W},ka=decide (a.s∈S')->kc=decide (c.s∈S')->Shape (b4 nr j a c) a c v ka kc r ->
   r.length=S'.card∧StOk P T l k t (z+(a.c&&&c.c) - (f4 j a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
   ∀ w∈r,w=b4 nr j a c∨w∈v:=by
  intro ka kc r h1 h2 h3;have:=(qf X hs hm hk hb hl ha hc h1 h2 h3).1;exact⟨this.rep.card.symm,this,λ w hw=>h3.mem hw⟩
 have q8:∀ {z':ℕ} {r:Y W} {mk:(Y W->J)->J},(∀ h,mk h=h r)->StOk P T l k t z' r S'->(∀ w∈r,w=b4 nr j a c∨w∈v) ->
   c7 f g mk z'=false->∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=b4 nr j a c∨w∈v :=
  λ{z' r mk} h1 h2 h3 h4=>⟨z',r,k3 X h1 h2 a1 hk h4,h2,h3⟩
 by_cases q1:a.s∈S'<;>by_cases q2:c.s∈S'
 · obtain⟨c1,c3,c4⟩:=h8 (by simp[q1]) (by simp[q2]) s4;have h0:=s4.len;simp at h0;have h6:=(qf X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s4).2;have q7:Nat.beq (Nat.land (z+(a.c&&&c.c) - (f4 j a c).c - a.c) g) g=true:=by simpa using h6 false true (λ_=>rfl) (λ h=>by simp at h)
   have h5:=ah (x4 hp (λ h=>by omega) (λ h=>by omega)) q0 q3 (h6 da dc (λ_=>rfl) (λ_=>rfl)) h7
   exact q8 (λ_=>rfl) c3 c4 ((ag h5).2.2.2 (by omega) q7)
 · obtain⟨c1,c3,c4⟩:=h8 (by simp[q1]) (by simp[q2]) s2;have h0:=s2.len;simp only[B4,B3] at h0;have h6:=(qf X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s2).2;have q7:Nat.beq (Nat.land (z+(a.c&&&c.c) - (f4 j a c).c - a.c) g) g=true:=by simpa using h6 false true (λ_=>rfl) (λ h=>by simp at h)
   have h5:=ah (x4 hp (λ h=>by omega) (λ h=>A5 (fc q2))) q0 q3 (h6 da dc (λ_=>rfl) (λ h=>by rw[fc q2] at h;simp at h)) h7
   have h9:=(ag h5).2.1 (fc q2) (by omega) q7;rw[np] at h9;exact⟨_,_,h9,by simpa using c3,c4⟩
 · obtain⟨c1,c3,c4⟩:=h8 (by simp[q1]) (by simp[q2]) s3;have h0:=s3.len;simp only[B4,B3] at h0;have h6:=(qf X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s3).2;have h5:=ah (x4 hp (λ h=>by omega) (λ h=>A4 (fa q1))) q0 q3 (h6 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ_=>rfl)) h7
   exact q8 (λ h=>np _ _ h) (by simpa using c3) c4 ((ag h5).2.2.1 (fa q1) (by omega))
 · obtain⟨c1,c3,c4⟩:=h8 (by simp[q1]) (by simp[q2]) s1;have h0:=s1.len;simp only[B3] at h0;have h6:=(qf X hs hm hk hb hl ha hc (by simp[q1]) (by simp[q2]) s1).2;have h5:=ah (x4 hp (λ h=>⟨fa q1,fc q2⟩) (λ h=>A4 (fa q1))) q0 q3 (h6 da dc (λ h=>by rw[fa q1] at h;simp at h) (λ h=>by rw[fc q2] at h;simp at h)) h7
   have h9:=(ag h5).1 (fa q1) (fc q2);rw[aq6] at h9;exact⟨_,_,h9,by simpa using c3,c4⟩
lemma jg {f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{a c:W}{h:J}(u:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(j:S'.card≤ e)(hb:Bi R h a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(hp:n7 (f7 n e (mid f m g e (Nat.pred n) z v)) (w3 d l (c9 d l v) a) (w3 d l (c9 d l v) c)=false) : ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=f4 h a c∨w∈v :=
 d8 X (nr:=0) u hm hk hd hn j hb hl ha hc (k8 (u.spok a ha) (u.spok c hc) hp h)
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma wm {k k' t z:ℕ}{v r:Y W}{S S':I ℕ}{a:W}{ka:J}(hs:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(a3:ka=decide (a.s∈S'))(d:bif ka then r.Perm (m4 l m a :: v) else (a :: r).Perm (m4 l m a :: v)) : StOk P T l k t (z - (bif ka then a.c else 0)) r S':=by
 obtain⟨b,h4,h9,hz⟩:=hs.bud;have a4:=az X hs.rep hs.wok h9 hm (by omega);have b3:=hb.fresh hl hm.2;have a2:a.s^^^m∉S:=λ h=>b3 (b7 _ _ (by simpa using h));have wa:=hs.wok a ha;have b2:a.s∈S:=hb.sub.1
 have wo:WOk P (m4 l m a):=by
  refine⟨wa.pb,wa.pa,by rw[Nat.or_comm];exact wa.ec,λ j hj h=>?_,λ j hj h=>?_⟩
  · change(a.s^^^m)&&&_=_;rw[bh (X.hP j hj).1,wa.cb j hj h];simp
  · change(a.s^^^m)&&&_=_;rw[bh (X.hP j hj).1,wa.ca j hj h];simp
 have b1:((m4 l m a :: v).map W.s).Nodup:=by simp only[D0,D9];refine⟨λ hm=>a2 ?_,hs.rep.1⟩;rw[<-hs.rep.2];simpa[m4] using hm
 have h6:∀ x,x∈(m4 l m a :: v).map W.s ↔ x=a.s^^^m∨x∈S:=λ x=>by
  rw[<-hs.rep.2];simp[m4]
 have h3:∀ x,x∈S' ↔ x=a.s^^^m∨(x∈S∧(x=a.s->ka=true)):=by
  intro x;obtain⟨U,e1,e2⟩:=hb;rw[e2,A6];constructor
  · rintro (h|h)
    · exact A4 h
    · refine A5 ⟨by rw[e1];simp[h],?_⟩;rintro rfl;rw[a3,e2];simp[h]
  · rintro (h|⟨h,f1⟩)
    · exact A4 h
    · rw[e1] at h;simp only[A6] at h
      rcases h with h|h
      · have:=f1 h;rw[a3,G9,e2,A6] at this;rw[h];exact this
      · exact A5 h
 have c0:a.s≠a.s^^^m:=λ e=>a2 (e ▸ b2)
 have h7:aq r S':=by
  cases n:ka with
  | true =>rw[n] at d h3;have hn:=(d.map W.s).nodup_iff.2 b1;refine⟨hn,K0 λ x=>?_⟩;rw[G1,(d.map W.s).mem_iff,h6,h3];simp
  | false =>
   rw[n] at d h3;have hn:=(d.map W.s).nodup_iff.2 b1;simp only[D0,D9] at hn;refine⟨hn.2,K0 λ x=>?_⟩;have hx:=(d.map W.s).mem_iff (a:=x);rw[h6] at hx;simp only[D0,A8] at hx;rw[G1,h3];constructor
   · intro h1
     rcases hx.1 (A5 h1) with e|e
     · exact A4 e
     · exact A5 ⟨e,λ e=>absurd (e ▸ h1) hn.1⟩
   · rintro (e|⟨e,f1⟩)
     · exact(hx.2 (A4 e)).resolve_left λ e'=>c0 (e'.symm.trans e)
     · exact(hx.2 (A5 e)).resolve_left λ e'=>by simpa using f1 e'
 have h0:∀ w∈r,w=m4 l m a∨w∈v:=by
  intro w hw
  have:w∈m4 l m a :: v:=by
   cases n:ka<;>rw[n] at d
   · exact List.Perm.subset d (by simp[hw])
   · exact List.Perm.subset d hw
  simpa using this
 have a1:∀ j,cnt r j+(bif ka then 0 else fl a j)=fl a j+cnt v j:=by
  intro j;have ef:fl (m4 l m a) j=fl a j:=rfl
  cases n:ka<;>rw[n] at d
  · have:=p6 d j;simp only[m6,ef] at this;simp;omega
  · have:=p6 d j;simp only[m6,ef] at this;simp;omega
 have h8:∀ w∈r,WOk P w:=λ w hw=>(h0 w hw).elim (λ e=>e ▸ wo) (hs.wok w)
 have q0:∀ w∈r,bv l w.s:=λ w hw=>by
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
 have b0:=az X h7 h8 h5 (hb.min hl hm.2) hk
 have q8:∀ w∈r,SpOk l w:=λ w hw=>by
  rcases h0 w hw with rfl|hw;exact xt (λ i hi=>⟨(X.lg i hi).1.1,(X.lg i hi).1.2.1⟩) (hs.spok a ha);exact hs.spok w hw
 refine⟨h7,h8,q0,q8,b',λ j hj=>?_,h5,?_⟩
 · have:=h4 j hj;simp only[b'];omega
 · have ea:(bif ka then a.c else 0)=pk P.length (λ j=>bif ka then fl a j else 0):=by
    cases ka
    · simp[pk]
    · exact jf wa
   have c1:∀ j,(bif ka then fl a j else 0)≤ 1:=λ j=>by cases ka<;>simp[w9]
   rw[ea,hz];rw[ak]
   · refine j0 λ j hj=>?_;have q1:=a4 j hj;have q2:=b0 j hj;have q3:=ad0 ha hs.rep.1 j;have q4:=h4 j hj;have q5:=a1 j;have q6:=w9 a j;simp only[b'] at q2⊢
     cases ka<;>simp at q5⊢<;>omega
   · intro j hj;have:=a4 j hj;have:=c1 j;omega
end sound
lemma ud {f:ℕ->ℕ->Y W->J}{l m g e n z q:ℕ}{v r:Y W}(h:ri f l m g e n z q v r=false){a:W}(d:a∈r)(j:a.s+1≠q):kn (m4 l m a) v (λ v => (bif (bif Nat.ble n e then c7 (f (a.s^^^m)) g (ej a.s v) z else false) then true else (bif Nat.ble (n+1) e then c7 (f (a.s^^^m)) g (λ h=>h v) (z - a.c) else false)))=false:=by
 induction r with
 | nil=>simp at d
 | cons w r ih =>
  change(@Bool.rec (λ_=>J) (ri f l m g e n z q v r) true (@Bool.rec (λ_=>J)
   (st (Nat.xor w.s m) (λ s=>st z (λ z=>kn ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (λ v =>
    @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false
     (c7 (f s) g (λ h=>h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
     (@Bool.rec (λ_=>J) false (c7 (f s) g (ej w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)):J)=false at h
  rw[bR,bR] at h;simp only[l6,bR] at h;simp only[A8] at d
  rcases d with rfl|d
  · rw[E2.2 λ h=>j (A3 h),B3] at h
    cases hh:kn (m4 l m a) v (λ v =>
     (bif (bif Nat.ble n e then c7 (f (a.s^^^m)) g (ej a.s v) z else false) then true else
     (bif Nat.ble (n+1) e then c7 (f (a.s^^^m)) g (λ h=>h v) (z - a.c) else false))) with
    | false=>rfl
    | true =>
     have h:(bif kn (m4 l m a) v (λ v =>
      (bif (bif Nat.ble n e then c7 (f (a.s^^^m)) g (ej a.s v) z else false) then true else
      (bif Nat.ble (n+1) e then c7 (f (a.s^^^m)) g (λ h=>h v) (z - a.c) else false))) then true
      else ri f l m g e n z q v r)=false:=h
     rw[hh] at h;simp at h
  · refine ih ?_ d;revert h
    cases ri f l m g e n z q v r<;>simp
lemma kr {f:ℕ->ℕ->Y W->J}{l m g e n z q d k:ℕ}{v r:Y W}(h:aj f l m g e n z q d k v r=false){a:W}(u:a∈r)(hq:a.s+1≠q)(t:Nat.beq (Nat.land a.spN d) d=true) : (Nat.ble n e=true->Nat.beq (Nat.land a.sp0 k) 0=true -> kn (m4 l m a) v (λ v'=>c7 (f (a.s^^^m)) g (ej a.s v') z)=false) ∧ (Nat.ble (n+1) e=true->Nat.beq (Nat.land (z - a.c) g) g=true -> kn (m4 l m a) v (λ v'=>c7 (f (a.s^^^m)) g (λ h=>h v') (z - a.c))=false):=by
 induction r with
 | nil=>simp at u
 | cons w r ih =>
  change(@Bool.rec (λ_=>J) (aj f l m g e n z q d k v r) true
   (@Bool.rec (λ_=>J)
    (@Bool.rec (λ_=>J) false
     ((λ okRm=>(λ okKp =>
      @Bool.rec (λ_=>J) false
       (st (Nat.xor w.s m) (λ s=>st z (λ z =>
        kn ⟨s,w.b,w.a,w.c,0,Nat.xor w.p l,Nat.xor w.q l,w.spN,w.sp0⟩ v (λ v' =>
         @Bool.rec (λ_=>J)
          (@Bool.rec (λ_=>J) false (c7 (f s) g (λ h=>h v') (Nat.sub z w.c)) okKp)
          true
          (@Bool.rec (λ_=>J) false (c7 (f s) g (ej w.s v') z) okRm)))))
       (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land (Nat.sub z w.c) g) g) okKp) true okRm))
      (Nat.ble (Nat.succ n) e))
      (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land w.sp0 k) 0) (Nat.ble n e)))
     (Nat.beq (Nat.land w.spN d) d))
    false (Nat.beq (Nat.succ w.s) q)):J)=false at h
  rw[bR] at h;simp only[A8] at u
  rcases u with rfl|u
  · have h4:Nat.beq (Nat.succ a.s) q=false:=E2.2 λ e=>hq (A3 e)
    have h1:(@Bool.rec (λ_=>J)
     (@Bool.rec (λ_=>J) false
      ((λ okRm=>(λ okKp =>
       @Bool.rec (λ_=>J) false
        (st (Nat.xor a.s m) (λ s=>st z (λ z =>
         kn ⟨s,a.b,a.a,a.c,0,Nat.xor a.p l,Nat.xor a.q l,a.spN,a.sp0⟩ v (λ v' =>
          @Bool.rec (λ_=>J)
           (@Bool.rec (λ_=>J) false (c7 (f s) g (λ h=>h v') (Nat.sub z a.c)) okKp)
           true
           (@Bool.rec (λ_=>J) false (c7 (f s) g (ej a.s v') z) okRm)))))
        (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land (Nat.sub z a.c) g) g) okKp) true okRm))
       (Nat.ble (Nat.succ n) e))
       (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e)))
      (Nat.beq (Nat.land a.spN d) d))
     false (Nat.beq (Nat.succ a.s) q):J)=false:=by revert h;cases aj f l m g e n z q d k v r<;>simp
    rw[h4] at h1;dsimp only at h1;rw[t] at h1;dsimp only at h1;constructor
    · intro hne hrm;rw[hne] at h1;dsimp only at h1;rw[hrm] at h1;dsimp only[l6] at h1;by_contra hc
      have j:=re (P2:=λ v'=>@Bool.rec (λ_=>J)
       (@Bool.rec (λ_=>J) false (c7 (f (a.s^^^m)) g (λ h=>h v') (z - a.c)) (Nat.ble (Nat.succ n) e))
       true (c7 (f (a.s^^^m)) g (ej a.s v') z))
       (λ v' hv'=>by rw[bR,hv',B4]) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (j.symm.trans h1)
    · intro hkp hgd;have h2:Nat.ble (Nat.succ n) e=true:=hkp;have h0:Nat.beq (Nat.land (Nat.sub z a.c) g) g=true:=hgd;rw[h2] at h1;dsimp only at h1;rw[h0] at h1
      have h3:@Bool.rec (λ_=>J) true true (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e))=true:=by cases @Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e)<;>rfl
      rw[h3] at h1;dsimp only[l6] at h1;by_contra hc
      have j:=re (P2:=λ v'=>@Bool.rec (λ_=>J)
       (c7 (f (a.s^^^m)) g (λ h=>h v') (z - a.c)) true
       (@Bool.rec (λ_=>J) false (c7 (f (a.s^^^m)) g (ej a.s v') z)
        (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e))))
       (λ v' hv'=>by
        rw[hv']
        cases @Bool.rec (λ_=>J) false (c7 (f (a.s^^^m)) g (ej a.s v') z)
         (@Bool.rec (λ_=>J) false (Nat.beq (Nat.land a.sp0 k) 0) (Nat.ble n e))<;>rfl) (Bool.eq_true_of_not_eq_false hc)
      exact Bool.noConfusion (j.symm.trans h1)
  · refine ih ?_ u;revert h;cases aj f l m g e n z q d k v r<;>simp
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma ue {f:ℕ->ℕ->Y W->J}{e n z q t k k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(hs:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hn:n=v.length)(q0:S'.card≤ e)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hq:a.s+1≠q){rr:Y W}(h4:a∈rr)(hp:ri f l m g e n z q v rr=false):∃ z' r,f (a.s^^^m) z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=m4 l m a∨w∈v:=by
 subst hn;have h1:=hb.min hl hm.2;have h8:=hb.fresh hl hm.2
 have h2:∀ w∈v,w.s≠(m4 l m a).s:=λ w hw e=>h8 (by
  change a.s^^^m∈_;have:w.s=a.s^^^m:=e
  rw[<-this];exact b7 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
 obtain⟨r0,j,h5⟩:=jk (m4 l m a) v h2;have h:=ud hp h4 hq;rw[h5] at h;have q2:r0.length=v.length+1:=by rw[j.length_eq];simp
 have h9:(r0.map W.s).Nodup:=by refine(j.map W.s).nodup_iff.2 ?_;simp only[D0,D9,B2,not_exists,not_and];exact⟨λ w hw=>h2 w hw,hs.rep.1⟩
 have h7:a∈r0:=j.symm.subset (by simp[ha]);have h0:∀ w∈r0,w=m4 l m a∨w∈v:=λ w hw=>by simpa using j.subset hw
 by_cases q1:a.s∈S'
 · have d:=wm X hs hm hk hb hl ha (ka:=true) (by simp[q1]) j;have hc:=d.rep.card;have h3:Nat.ble (v.length+1) e=true:=B8 (by omega);rw[h3] at h
   have h:c7 (f (a.s^^^m)) g (λ h=>h r0) (z - a.c)=false:=by
    revert h;simp only[B4]
    cases c7 (f (a.s^^^m)) g (λ h=>h r0) (z - a.c)<;>simp
   exact⟨_,_,k3 X (λ h=>rfl) d h1 hk h,d,h0⟩
 · have u:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (m4 l m a :: v):=by
    rw[gm];exact(i9 h9 h7).trans j
   have d:=wm X hs hm hk hb hl ha (ka:=false) (by simp[q1]) u;simp only[B3,Nat.sub_zero] at d;have hc:=d.rep.card;have h6:=u.length_eq;simp only[G6] at h6;have h3:Nat.ble v.length e=true:=B8 (by omega);rw[h3] at h
   have h:c7 (f (a.s^^^m)) g (ej a.s r0) z=false:=by
    revert h;simp only[B4]
    cases c7 (f (a.s^^^m)) g (ej a.s r0) z<;>simp
   exact⟨_,_,k3 X (np _ _) d h1 hk h,d,λ w hw=>h0 w (A9 hw)⟩
lemma bd {f:ℕ->ℕ->Y W->J}{e n z q t k k':ℕ}{v:Y W}{S S':I ℕ}{a:W}(hs:StOk P T l (k+1) (t+1) z v S)(hm:Min R m T (k'+1) (t+1) S)(hk:k'≤ k)(hn:n=v.length)(h8:S'.card≤ e)(hb:Un m a.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hq:a.s+1≠q)(hp:bz (pos' t) l f m g e n z q v=false) : ∃ z' r,f (a.s^^^m) z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=m4 l m a∨w∈v:=by
 cases t with
 | succ t0 =>obtain⟨z',r,hf,d,j⟩:=ue X hs hm hk hn h8 hb hl ha hq ha hp;exact⟨z',r,am7 X d hl hf,d,j⟩
 | zero =>
  subst hn;change rj f l m g e v.length z q v=false at hp;unfold rj at hp;rw[kp hs.spok] at hp;have h0:=hb.min hl hm.2;have q0:=hb.fresh hl hm.2
  have h3:∀ w∈v,w.s≠(m4 l m a).s:=λ w hw e=>q0 (by
   change a.s^^^m∈_;have:w.s=a.s^^^m:=e
   rw[<-this];exact b7 _ _ (by simpa using hs.rep.mem.2 ⟨w,hw,rfl⟩))
  obtain⟨r0,u,h2⟩:=jk (m4 l m a) v h3;have h4:=ks (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl;obtain⟨h7,h6⟩:=kr hp ha hq h4;have q4:r0.length=v.length+1:=by rw[u.length_eq];simp
  have q3:(r0.map W.s).Nodup:=by refine(u.map W.s).nodup_iff.2 ?_;simp only[D0,D9,B2,not_exists,not_and];exact⟨λ w hw=>h3 w hw,hs.rep.1⟩
  have h9:a∈r0:=u.symm.subset (by simp[ha]);have j:∀ w∈r0,w=m4 l m a∨w∈v:=λ w hw=>by simpa using u.subset hw
  by_cases q1:a.s∈S'
  · have d:=wm X hs hm hk hb hl ha (ka:=true) (by simp[q1]) u;have hc:=d.rep.card;have q2:Nat.beq (Nat.land (z - a.c) g) g=true:=qy X d h0 hk;have h:=h6 (B8 (by omega)) q2;rw[h2] at h;exact⟨_,_,k3 X (λ h=>rfl) d h0 hk h,d,j⟩
  · have h1:(a :: r0.filter (λ w=>!(Nat.beq w.s a.s||Nat.beq w.s a.s))).Perm (m4 l m a :: v):=by
     rw[gm];exact(i9 q3 h9).trans u
    have d:=wm X hs hm hk hb hl ha (ka:=false) (by simp[q1]) h1;simp only[B3,Nat.sub_zero] at d;have hc:=d.rep.card;have h5:=h1.length_eq;simp only[G6] at h5;have h:=h7 (B8 (by omega)) (rk (λ i hi=>(X.lg i hi).1) (hs.spok a ha) hs.rep hb hl ha q1);rw[h2] at h;exact⟨_,_,k3 X (np _ _) d h0 hk h,d,λ w hw=>j w (A9 hw)⟩
end sound
lemma StOk.frz {k t z:ℕ}{v:Y W}{S:I ℕ}(d:StOk P T l k t z v S):StOk P T l k t z (frz v) S:=by obtain⟨b,h1,h2,h3⟩:=d.bud;refine⟨vy d.rep,vz d.wok,qw d.good,qx d.spok,b,h1,h2,?_⟩;rw[h3];exact j0 λ j _=>by rw[vw]
lemma c5 (w:W):(a7 w).s=w.s:=by unfold a7;cases Nat.beq w.r 2<;>rfl
lemma ac (w:W):(a7 w).a=w.a:=by unfold a7;cases Nat.beq w.r 2<;>rfl
lemma ad (w:W):(a7 w).b=w.b:=by unfold a7;cases Nat.beq w.r 2<;>rfl
lemma mf (w:W):(a7 w).c=w.c:=by unfold a7;cases Nat.beq w.r 2<;>rfl
lemma bl (w:W):(a7 w).p=w.p:=by unfold a7;cases Nat.beq w.r 2<;>rfl
lemma bm (w:W):(a7 w).q=w.q:=by unfold a7;cases Nat.beq w.r 2<;>rfl
lemma wx (w:W):(a7 w).sp0=w.sp0:=by unfold a7;cases Nat.beq w.r 2<;>rfl
lemma wy (w:W):(a7 w).spN=w.spN:=by unfold a7;cases Nat.beq w.r 2<;>rfl
lemma ww (w:W):(a7 w).r≠2:=by
 unfold a7;cases h:Nat.beq w.r 2 with
 | true=>simp
 | false=>exact λ e=>by rw[e,E0] at h;simp at h
lemma ad2 (w:W):(a7 w).r=0∨(a7 w).r=w.r:=by unfold a7;cases Nat.beq w.r 2<;>simp
lemma gl (v:Y W):k9 v=v.map a7:=by induction v with|nil=>rfl|cons w t ih=>change a7 w :: k9 t=_;rw[ih];rfl
lemma bb {v:Y W}{w:W}(e:w∈k9 v):∃ w0∈v,w=a7 w0:=by rw[gl,B2] at e;obtain⟨w0,d,rfl⟩:=e;exact⟨w0,d,rfl⟩
lemma cj (v:Y W):(k9 v).map W.s=v.map W.s:=by rw[gl,J6];exact List.map_congr_left λ w _=>c5 w
lemma zj (v:Y W):(k9 v).length=v.length:=by have:=congrArg List.length (cj v);simpa using this
lemma zi (v:Y W)(j:ℕ):cnt (k9 v) j=cnt v j:=by
 induction v with
 | nil=>rfl
 | cons w t ih=>change fl (a7 w) j+cnt (k9 t) j=fl w j+cnt t j;simp only[fl,mf,ih]
lemma t6 (d:J)(l:ℕ)(v:Y W):c9 d l (k9 v)=c9 d l v:=by
 have e:∀ a b,v5 d l (k9 v) a b=v5 d l v a b:=by
  induction v with
  | nil=>intro a b;rfl
  | cons w t ih =>intro a b;change v5 d l (k9 t) (Nat.lor a (sp d l (a7 w).s)) (Nat.lor b (Nat.land a (sp d l (a7 w).s)))=_;rw[c5,ih];rfl
 unfold c9 lr;exact congrArg (Nat.xor l) (e 0 0)
lemma StOk.dem2_ok {P:Y ℕ}{T l k t z:ℕ}{v:Y W}{S:I ℕ}(u:StOk P T l k t z v S) : StOk P T l k t z (k9 v) S:=by
 have h1:aq (k9 v) S:=⟨by rw[cj];exact u.rep.1,by rw[cj];exact u.rep.2⟩
 have h2:∀ w∈k9 v,WOk P w:=λ w hw=>by
  obtain⟨w0,d,rfl⟩:=bb hw;have h0:=u.wok w0 d
  exact⟨by rw[ac];exact h0.pa,by rw[ad];exact h0.pb,by rw[mf,ac,ad];exact h0.ec,
   λ j hj h=>by rw[c5];exact h0.ca j hj (by rwa[ac] at h),
   λ j hj h=>by rw[c5];exact h0.cb j hj (by rwa[ad] at h)⟩
 have e:∀ w∈k9 v,bv l w.s:=λ w hw=>by
  obtain⟨w0,d,rfl⟩:=bb hw;rw[c5];exact u.good w0 d
 have n:∀ w∈k9 v,SpOk l w:=λ w hw=>by
  obtain⟨w0,d,rfl⟩:=bb hw;have h0:=u.spok w0 d
  exact⟨by rw[bl,c5];exact h0.ep,by rw[bm,c5];exact h0.eq,
   by rw[wx,c5];exact h0.es0,by rw[wy,bm,bl];exact h0.esN⟩
 obtain⟨b,h3,h4,h5⟩:=u.bud;refine⟨h1,h2,e,n,b,h3,h4,?_⟩;rw[h5];exact j0 λ j _=>by rw[zi]
lemma y0 {v:Y W}(h:∀ w∈v,w.r≠2):fh v=0:=by
 induction v with
 | nil=>rfl
 | cons w t ih =>change @Bool.rec (λ_=>Nat) (fh t) w.s (Nat.beq w.r 2)=0;have d:Nat.beq w.r 2=false:=kv (h w (by simp));rw[d];exact ih (λ u hu=>h u (by simp[hu]))
lemma aa5 {v:Y W}{d:ℕ}(h:∀ w∈v,w.r=2->w.s=d):fh v≤ d:=by
 induction v with
 | nil=>simp[fh]
 | cons w t ih =>
  change @Bool.rec (λ_=>Nat) (fh t) w.s (Nat.beq w.r 2)≤ d
  cases h2:Nat.beq w.r 2 with
  | true=>simp only[h w (by simp) (A3 h2),le_rfl]
  | false=>exact ih (λ u hu=>h u (by simp[hu]))
lemma tq {nr:ℕ}{f:ℕ->Y W->J}{m g e n z:ℕ}{j:Y W}{a c:W}{d h:J}{s p q x y:ℕ} : w7 nr f m g e n z j (a7 a) (a7 c) d h s p q x y=w7 nr f m g e n z j a c d h s p q x y:=by unfold w7;simp only[mf,c5]
lemma l8 {nr n e:ℕ}{f:ℕ->Y W->J}{m g j z:ℕ}{k:Y W}{a c:W}{d h:J}{s p q x y:ℕ} : f7 n e (w7 nr f m g e j z k) (a7 a) (a7 c) d h s p q x y = f7 n e (w7 nr f m g e j z k) a c d h s p q x y:=by
 unfold f7
 cases b1:Nat.ble n e<;>cases b2:Nat.ble (Nat.succ n) e<;>simp only[b1,b2,B3,B4,f0,f1,f2,bR,tq]
lemma aa6 {d:ℕ}{f:ℕ->Y W->J}{m g e n z:ℕ}{v:Y W}{a c:W}{j k:J}{s p q x y:ℕ}(t:d< s) : rg d f m g e n z v a c j k s p q x y=w7 2 f m g e n z v a c j k s p q x y:=by
 have hb:Nat.ble s d=false:=E2.2 λ h=>by have:=G3 h;omega
 unfold rg;rw[hb]
lemma fk {d n e:ℕ}{f:ℕ->Y W->J}{m g u z:ℕ}{v:Y W}{a c:W}{k t:J}{s p q x y:ℕ}(j:d< s)(h:f7 n e (rg d f m g e u z v) a c k t s p q x y=false) : f7 n e (w7 2 f m g e u z v) a c k t s p q x y=false:=by
 unfold f7 at h⊢
 cases b1:Nat.ble n e<;>cases b2:Nat.ble (Nat.succ n) e<;>simp only[b1,b2,B3,B4,f0,f1,f2,bR,aa6 j] at h⊢<;>exact h
lemma ab1 (f:ℕ->Y W->J)(d:J)(l m g e n z:ℕ)(v:Y W)(h:∀ w∈v,SpOk l w)(go:(V_meta_97320__k15.X->V_meta_97320__k15.X->J)->Y V_meta_97320__k15.X->J) : lh f d l m g e n z v go=go (n7 (f7 n e (w7 2 f m g e (Nat.pred n) z v))) (v.map (w3 d l (c9 d l v))):=by
 rw[<-jr h];unfold lh f7
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma xr (f:ℕ->Y W->J)(d:J)(l m g e n z:ℕ)(v:Y W)(h:∀ w∈v,SpOk l w) : cw f d l m g e n z v = bq (n7 (f7 n e (w7 2 f m g e (Nat.pred n) z (k9 v)))) (n7 (f7 n e (rg (fh v) f m g e (Nat.pred n) z (k9 v)))) (v.map (w3 d l (c9 d l v))):=by
 rw[<-jr h];unfold cw f7
 cases Nat.ble n e<;>cases Nat.ble (Nat.succ n) e<;>rfl
lemma fm {hf t:V_meta_97320__k15.X->V_meta_97320__k15.X->J}:∀ (xs z0 z3:Y V_meta_97320__k15.X), @List.rec _ (λ_=>Y V_meta_97320__k15.X->Y V_meta_97320__k15.X->J) (λ_ _=>false) (λ a r ih z0 z3 => @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (ih z0 (a :: z3)) true (m5 (t a) z0)) (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (ih (a :: z0) z3) true (m5 (t a) z3)) true (m5 (t a) z0)) (Nat.beq a.w.r 0)) (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) (ih z0 z3) true (m5 (hf a) z3)) true (m5 (hf a) z0)) true (m5 (hf a) r)) (Nat.beq a.w.r 2)) xs z0 z3=false -> (∀ a∈xs,a.w.r=2->∀ c∈z0,hf a c=false) ∧ (∀ a∈xs,a.w.r=2->∀ c∈z3,hf a c=false) ∧ (∀ a∈xs,a.w.r=0->∀ c∈z0,t a c=false) ∧ (∀ a∈xs,a.w.r=0->∀ c∈z3,t a c=false) ∧ (∀ a∈xs,a.w.r≠2->a.w.r≠0->∀ c∈z0,t a c=false) ∧ (∀ a∈xs,∀ c∈xs,a≠c->(a.w.r=2∨c.w.r=2)->hf a c=false∨hf c a=false) ∧ (∀ a∈xs,∀ c∈xs,a≠c->a.w.r≠2->c.w.r≠2->(a.w.r=0∨c.w.r=0)->t a c=false∨t c a=false):=by
 intro xs;induction xs with
 | nil=>intro z0 z3 _;exact⟨by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩
 | cons u r ih =>
  intro z0 z3 hp;change @Bool.rec (λ_=>J) _ _ (Nat.beq u.w.r 2)=false at hp
  cases z:Nat.beq u.w.r 2 with
  | true =>
   have h1:u.w.r=2:=A3 z;rw[z] at hp;dsimp only at hp
   cases h0:m5 (hf u) r with
   | true=>rw[h0] at hp;simp at hp
   | false =>
    rw[h0] at hp;dsimp only at hp
    cases j:m5 (hf u) z0 with
    | true=>rw[j] at hp;simp at hp
    | false =>
     rw[j] at hp;dsimp only at hp
     cases n:m5 (hf u) z3 with
     | true=>rw[n] at hp;simp at hp
     | false =>
      rw[n] at hp;dsimp only at hp;obtain⟨q1,q2,q3,q4,q5,q6,q7⟩:=ih z0 z3 hp;refine⟨λ a ha ha2 c hc=>?_,λ a ha ha2 c hc=>?_,λ a ha d c hc=>?_,λ a ha d c hc=>?_,λ a ha ha2 d c hc=>?_,λ a ha c hc hne hr=>?_,λ a ha c hc hne ha2 hc2 hr=>?_⟩
      · simp only[A8] at ha;rcases ha with rfl|ha;exact j7 j c hc;exact q1 a ha ha2 c hc
      · simp only[A8] at ha;rcases ha with rfl|ha;exact j7 n c hc;exact q2 a ha ha2 c hc
      · simp only[A8] at ha;rcases ha with rfl|ha;omega;exact q3 a ha d c hc
      · simp only[A8] at ha;rcases ha with rfl|ha;omega;exact q4 a ha d c hc
      · simp only[A8] at ha;rcases ha with rfl|ha;exact absurd h1 ha2;exact q5 a ha ha2 d c hc
      · simp only[A8] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
        · exact absurd rfl hne
        · exact A4 (j7 h0 c hc)
        · exact A5 (j7 h0 a ha)
        · exact q6 a ha c hc hne hr
      · simp only[A8] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
        · exact absurd rfl hne
        · exact absurd h1 ha2
        · exact absurd h1 hc2
        · exact q7 a ha c hc hne ha2 hc2 hr
  | false =>
   have h:u.w.r≠2:=λ e=>by rw[e,E0] at z;simp at z
   rw[z] at hp;dsimp only at hp
   cases v:Nat.beq u.w.r 0 with
   | true =>
    have h3:u.w.r=0:=A3 v;rw[v] at hp;dsimp only at hp
    cases j:m5 (t u) z0 with
    | true=>rw[j] at hp;simp at hp
    | false =>
     rw[j] at hp;dsimp only at hp
     cases n:m5 (t u) z3 with
     | true=>rw[n] at hp;simp at hp
     | false =>
      rw[n] at hp;dsimp only at hp;obtain⟨q1,q2,q3,q4,q5,q6,q7⟩:=ih (u :: z0) z3 hp;refine⟨λ a ha ha2 c hc=>?_,λ a ha ha2 c hc=>?_,λ a ha d c hc=>?_,λ a ha d c hc=>?_,λ a ha ha2 d c hc=>?_,λ a ha c hc hne hr=>?_,λ a ha c hc hne ha2 hc2 hr=>?_⟩
      · simp only[A8] at ha;rcases ha with rfl|ha;exact absurd ha2 h;exact q1 a ha ha2 c (by simp[hc])
      · simp only[A8] at ha;rcases ha with rfl|ha;exact absurd ha2 h;exact q2 a ha ha2 c hc
      · simp only[A8] at ha;rcases ha with rfl|ha;exact j7 j c hc;exact q3 a ha d c (by simp[hc])
      · simp only[A8] at ha;rcases ha with rfl|ha;exact j7 n c hc;exact q4 a ha d c hc
      · simp only[A8] at ha;rcases ha with rfl|ha;exact absurd h3 d;exact q5 a ha ha2 d c (by simp[hc])
      · simp only[A8] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
        · exact absurd rfl hne
        · exact A5 (q1 c hc (hr.resolve_left h) a (by simp))
        · exact A4 (q1 a ha (hr.resolve_right h) c (by simp))
        · exact q6 a ha c hc hne hr
      · simp only[A8] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
        · exact absurd rfl hne
        · by_cases h2:c.w.r=0
          · exact A5 (q3 c hc h2 a (by simp))
          · exact A5 (q5 c hc hc2 h2 a (by simp))
        · by_cases d:a.w.r=0
          · exact A4 (q3 a ha d c (by simp))
          · exact A4 (q5 a ha ha2 d c (by simp))
        · exact q7 a ha c hc hne ha2 hc2 hr
   | false =>
    have k:u.w.r≠0:=λ e=>by rw[e,E0] at v;simp at v
    rw[v] at hp;dsimp only at hp
    cases j:m5 (t u) z0 with
    | true=>rw[j] at hp;simp at hp
    | false =>
     rw[j] at hp;dsimp only at hp;obtain⟨q1,q2,q3,q4,q5,q6,q7⟩:=ih z0 (u :: z3) hp;refine⟨λ a ha ha2 c hc=>?_,λ a ha ha2 c hc=>?_,λ a ha d c hc=>?_,λ a ha d c hc=>?_,λ a ha ha2 d c hc=>?_,λ a ha c hc hne hr=>?_,λ a ha c hc hne ha2 hc2 hr=>?_⟩
     · simp only[A8] at ha;rcases ha with rfl|ha;exact absurd ha2 h;exact q1 a ha ha2 c hc
     · simp only[A8] at ha;rcases ha with rfl|ha;exact absurd ha2 h;exact q2 a ha ha2 c (by simp[hc])
     · simp only[A8] at ha;rcases ha with rfl|ha;exact absurd d k;exact q3 a ha d c hc
     · simp only[A8] at ha;rcases ha with rfl|ha;exact absurd d k;exact q4 a ha d c (by simp[hc])
     · simp only[A8] at ha;rcases ha with rfl|ha;exact j7 j c hc;exact q5 a ha ha2 d c hc
     · simp only[A8] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
       · exact absurd rfl hne
       · exact A5 (q2 c hc (hr.resolve_left h) a (by simp))
       · exact A4 (q2 a ha (hr.resolve_right h) c (by simp))
       · exact q6 a ha c hc hne hr
     · simp only[A8] at ha hc;rcases ha with rfl|ha<;>rcases hc with rfl|hc
       · exact absurd rfl hne
       · exact A5 (q4 c hc (hr.resolve_left k) a (by simp))
       · exact A4 (q4 a ha (hr.resolve_right k) c (by simp))
       · exact q7 a ha c hc hne ha2 hc2 hr
lemma nj {e n:V_meta_97320__k15.X->V_meta_97320__k15.X->J}{d:Y V_meta_97320__k15.X}(t:bq e n d=false){a c:V_meta_97320__k15.X}(j:a∈d)(k:c∈d)(h:a≠c)(u:a.w.r=2∨c.w.r=2) : e a c=false∨e c a=false:=(fm d [] [] t).2.2.2.2.2.1 a j c k h u
lemma rn {u k:V_meta_97320__k15.X->V_meta_97320__k15.X->J}{d:Y V_meta_97320__k15.X}(v:bq u k d=false){a c:V_meta_97320__k15.X}(n:a∈d)(t:c∈d)(j:a≠c)(e:a.w.r≠2)(h:c.w.r≠2)(z:a.w.r=0∨c.w.r=0) : k a c=false∨k c a=false:=(fm d [] [] v).2.2.2.2.2.2 a n c t j e h z
def z7 (R:ℕ->ℕ)(last:ℕ)(v:List W):Prop := (∀ w∈v,w.r=0∨w.r=2∨w.r=R w.s) ∧ (∀ w∈v,w.r=2->w.s=last∧last≠0) ∧ (last≠0->∀ w∈v,w.s=last->w.r=2)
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
lemma af8 {R:ℕ->ℕ}{d1 d2:J}{t u a c:ℕ}{S S1 S2:I ℕ}(h9:Bi R d1 t u S S1)(q0:Bi R d2 a c S1 S2)(h6:op d1 t u∉S)(h1:a≠op d1 t u)(h5:c≠op d1 t u) : ∃ S1',Bi R d2 a c S S1'∧Bi R d1 t u S1' S2:=by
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
   · intro hx;rcases eq_or_ne x a with rfl|hxa;exact A4 rfl
     rcases eq_or_ne x c with rfl|hxc;exact A5 (A4 rfl)
     exact A5 (A5 ⟨hx,A4 ⟨hxa,hxc⟩⟩)
   · rintro (rfl|rfl|⟨hx,_⟩);exact h7;exact q1;exact hx
 · ext x;simp only[S1',U1',U2',A6,Finset.mem_filter,G7]
   rcases eq_or_ne x g2 with rfl|hxg2
   · simp
   · rcases eq_or_ne x t with rfl|hxu
     · have:x∈S:=by rw[eS];simp
       simp[this]
     · rcases eq_or_ne x u with rfl|hxv
       · have:x∈S:=by rw[eS];simp
         simp[this]
       · simp only[hxg2,hxu,hxv,G0,F3];have n:x∈S ↔ x∈U1:=by rw[eS];simp[hxu,hxv]
         constructor
         · rintro ⟨k,hcond⟩;have j:x≠g1:=λ e=>h6 (e ▸ k);have d:x∈S1:=by rw[h];exact J8 (n.1 k)
           refine⟨j,?_⟩;rw[eS1',A6,A6] at d
           rcases hcond with ⟨hxa,hxc⟩|hxS2
           · exact(d.resolve_left hxa).resolve_left hxc
           · rw[v,A6] at hxS2;exact hxS2.resolve_left hxg2
         · rintro ⟨j,hxU2⟩;have d:x∈S1:=by rw[eS1'];exact J8 (J8 hxU2)
           rw[h,A6] at d;have k:x∈S:=n.2 (d.resolve_left j);exact⟨k,A5 (by rw[v];exact J8 hxU2)⟩
 · change S2=insert g1 U2';ext x;simp only[U2',A6,G7,v]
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
lemma y6 {R:ℕ->ℕ}{m T:ℕ} : ∀ (r k t last:ℕ) (S:I ℕ), HasRun R m T k t S r->¬ HasRun R m T k t S (r+1) -> a0 m T k t (C m (S:Set ℕ)) -> (last=0∨∀ d a b S1,a≠last->b≠last->k ≥ 1->r ≥ 1->Bi R d a b S S1->HasRun R m T (k - 1) t S1 (r - 1)->last< op d a b) -> RunPor R m T last k t S:=by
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
  let g1:=Nat.find h0;obtain⟨d1,u1,v1,S1,h8,e,j⟩:=L5 h0;have u:k=(k - 1)+1:=by cases hr;simp
  have z:last=0∨u1=last∨v1=last∨last< op d1 u1 v1:=by
   rcases hmin with rfl|hmin;· exact A4 rfl
   by_cases hu:u1=last;· exact A5 (A4 hu)
   by_cases hv:v1=last;· exact A5 (A5 (A4 hv))
   exact A5 (A5 (A5 (hmin d1 u1 v1 S1 hu hv (by omega) (by omega) e j)))
  have h1:¬ HasRun R m T (k - 1) t S1 (r+1):=λ h=>hmax (by rw[u];exact .succ e h);have v:a0 m T (k - 1) t (C m (S1:Set ℕ)):=(e.min j.live (by rw[<-u];exact hns)).2;have h7:op d1 u1 v1∉S:=λ h=>e.fresh j.live (by rw[<-u];exact hns) (b7 _ _ (by simpa using h))
  have h3:op d1 u1 v1=0∨∀ d a b S2,a≠op d1 u1 v1->b≠op d1 u1 v1->k - 1 ≥ 1->r ≥ 1->Bi R d a b S1 S2->HasRun R m T (k - 1 - 1) t S2 (r - 1)->op d1 u1 v1< op d a b:=by
   right;intro d2 a c S2 ha hc hk2 hr2 h5 hr2';obtain⟨S1',hb2',hb1'⟩:=af8 e h5 h7 ha hc
   have h4:HasRun R m T (k - 1) t S1' r:=by
    have e1:k - 1=(k - 1 - 1)+1:=by omega
    have e2:r=(r - 1)+1:=by omega
    rw[e1,e2];exact .succ hb1' hr2'
   have h9:g1≤ op d2 a c:=K7 h0 ⟨d2,a,c,S1',rfl,hb2',h4⟩
   have q0:op d1 u1 v1≠op d2 a c:=by
    intro eq;have h2:op d1 u1 v1∈S1:=by obtain⟨_,U,_,e2,_⟩:=e;rw[e2];simp
    have e1:k - 1=(k - 1 - 1)+1:=by omega
    have h6:op d2 a c∉S1:=λ h=>h5.fresh hr2'.live (e1 ▸ v) (b7 _ _ (by simpa using h));exact h6 (eq ▸ h2)
   omega
  rw[u];exact .bi e z (ih (k - 1) t (op d1 u1 v1) S1 j h1 v h3)
lemma v9 {R:ℕ->ℕ}{m T k t:ℕ}{S:I ℕ}(z:Live R m T k t S)(v:a0 m T k t (C m (S:Set ℕ))):RunPor R m T 0 k t S:=by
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
 obtain⟨r,hr,d⟩:=e k (by simp;exact .zero z);exact y6 r k t 0 S hr d v (A4 rfl)
lemma dl {R:ℕ->ℕ}{m T e t:ℕ}{d:J}{a b:ℕ}{S S1:I ℕ}(hb:Bi R d a b S S1)(hl:Live R m T e t S1)(h3:a0 m T (e+1) t (C m (S:Set ℕ))) : ∃ d1 x y S2,Bi R d1 x y S S2∧RunPor R m T (op d1 x y) e t S2:=by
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
  have hp:=y6 (r+1) (e+1) t 0 S hr j h3 (A4 rfl)
  cases hp with
  | bi hb' _ hr'=>exact⟨_,_,_,_,hb',hr'⟩
  | un _ hnoBi _=>exact absurd hl (hnoBi e d a b S1 rfl hb)
lemma aa8 (F:ℕ->ℕ->ℕ->Y W->J)(l m g k t z:ℕ)(v:Y W)(y:ℕ)(h:mv F l m g k t z v y=false) : cw (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v=false ∧ ∀ s,t=s+1->bz (pos' s) l (λ q z v=>gi s l (k - s) v (λ y => bif lh (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (jw q) then true else prd s (λ s=>bz (pos' s) l (λ q' z v=>gi s l (k - 1 - s) v (λ y => node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (jx q q'))) m g (k - 1 - s - y) v.length z (q+1) v))) m g (k - s - y) v.length z 0 (frz v)=false:=by
 change(@Bool.rec (λ_=>J) (prd t (λ s=>(λ v'=>bz (pos s) l (λ q z v=>gi s l (k - s) v (λ y =>
   (@Bool.rec (λ_=>J) (prd s (λ s=>bz (pos s) l (λ q' z v=>gi s l (k - 1 - s) v (λ y =>
    node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) (k7 v) z v (jx q q')))
    m g (k - 1 - s - y) (k7 v) z (q+1) v)) true
    (lh (F (k - 2) s) (pos s) l m g (k - 1 - s - y) (k7 v) z v (jw q)):J))) m g (k - s - y) (k7 v) z 0 v')
   (frz v))) true
   (cw (F (k - 1) t) (pos t) l m g (k - t - y) (k7 v) z v):J)=false at h
 simp only[bR,w4,p9] at h
 cases h1:cw (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v with
 | true=>rw[h1] at h;simp at h
 | false =>
  rw[h1,B3] at h;refine⟨rfl,?_⟩;rintro s rfl;dsimp only[prd] at h
  cases hp:pos' s<;>simp only[hp,cond_true,cond_false] at h⊢<;>exact h
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma wf {f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_97320__k15.X->V_meta_97320__k15.X->J)->Y V_meta_97320__k15.X->J}(u:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(j:S'.card≤ e)(hb:Bi R d' x y S S')(hl:Live R m T k' t S')(h0:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (w3 d l (c9 d l v)) -> h (w3 d l (c9 d l v) a) (w3 d l (c9 d l v) c)=false∨h (w3 d l (c9 d l v) c) (w3 d l (c9 d l v) a)=false)(hp:node f d l m g e n z v go=false):∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw[af1 _ _ _ _ _ _ _ _ _ u.spok] at hp;obtain⟨a,ha,rfl⟩:=u.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=u.rep.mem.1 hb.sub.2.1
 rcases h0 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=jg X u hm hk hd hn j hb hl ha hc h;exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,u8],by rw[e,ll]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=jg X u hm hk hd hn j hb.symm hl hc ha h;exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,u8,f8],by rw[e,ll]⟩) id⟩
lemma fg {h:ℕ}{f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{a c:W}{j:J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(u:S'.card≤ e)(hb:Bi R j a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(h0:h< (f4 j a c).s)(hp:n7 (f7 n e (xl h f m g e (Nat.pred n) z v)) (w3 d l (c9 d l v) a) (w3 d l (c9 d l v) c)=false) : ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=f4 j a c∨w∈v :=
 d8 X (nr:=0) hs hm hk hd hn u hb hl ha hc (tw h0 (k8 (hs.spok a ha) (hs.spok c hc) hp j))
lemma ab2 {h0:ℕ}{f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_97320__k15.X->V_meta_97320__k15.X->J)->Y V_meta_97320__k15.X->J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(j:S'.card≤ e)(hb:Bi R d' x y S S')(hl:Live R m T k' t S')(u:h0< op d' x y)(h4:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (w3 d l (c9 d l v)) -> h (w3 d l (c9 d l v) a) (w3 d l (c9 d l v) c)=false∨h (w3 d l (c9 d l v) c) (w3 d l (c9 d l v) a)=false)(hp:ju h0 f d l m g e n z v go=false):∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw[ab3 _ _ _ _ _ _ _ _ _ _ hs.spok] at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1
 rcases h4 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=fg X hs hm hk hd hn j hb hl ha hc (by rw[u8];exact u) h;exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,u8],by rw[e,ll]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=fg X hs hm hk hd hn j hb.symm hl hc ha (by rw[u8,f8];exact u) h;exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,u8,f8],by rw[e,ll]⟩) id⟩
lemma bx {H:ℕ}{f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{a c:W}{h:J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(j:S'.card≤ e)(u:Bi R h a.s c.s S S')(hl:Live R m T k' t S')(ha:a∈v)(hc:c∈v)(hh:hb H (f4 h a c).s=true)(hp:n7 (f7 n e (dz H f m g e (Nat.pred n) z v)) (w3 d l (c9 d l v) a) (w3 d l (c9 d l v) c)=false) : ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,w=f4 h a c∨w∈v :=
 d8 X (nr:=0) hs hm hk hd hn j u hl ha hc (nf hh (k8 (hs.spok a ha) (hs.spok c hc) hp h))
lemma ty {H:ℕ}{f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_97320__k15.X->V_meta_97320__k15.X->J)->Y V_meta_97320__k15.X->J}(hs:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(u:S'.card≤ e)(j:Bi R d' x y S S')(hl:Live R m T k' t S')(hh:hb H (op d' x y)=true)(h0:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (w3 d l (c9 d l v)) -> h (w3 d l (c9 d l v) a) (w3 d l (c9 d l v) c)=false∨h (w3 d l (c9 d l v) c) (w3 d l (c9 d l v) a)=false)(hp:ai H f d l m g e n z v go=false):∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=0)∨w∈v:=by
 rw[uc _ _ _ _ _ _ _ _ _ _ hs.spok] at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 j.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 j.sub.2.1
 rcases h0 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=bx X hs hm hk hd hn u j hl ha hc (by rw[u8];exact hh) h;exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,u8],by rw[e,ll]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=bx X hs hm hk hd hn u j.symm hl hc ha (by rw[u8,f8];exact hh) h;exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,u8,f8],by rw[e,ll]⟩) id⟩
lemma rh {f:ℕ->Y W->J}{d:J}{e n z t k k':ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{d':J}{go:(V_meta_97320__k15.X->V_meta_97320__k15.X->J)->Y V_meta_97320__k15.X->J}(j:StOk P T l (k+1) t z v S)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(u:S'.card≤ e)(hb:Bi R d' x y S S')(hl:Live R m T k' t S')(h0:∀ h xs,go h xs=false->∀ a c:W,a∈v->c∈v->a.s=x->c.s=y->xs=v.map (w3 d l (c9 d l v)) -> h (w3 d l (c9 d l v) a) (w3 d l (c9 d l v) c)=false∨h (w3 d l (c9 d l v) c) (w3 d l (c9 d l v) a)=false)(hp:lh f d l m g e n z v go=false):∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧∀ w∈r,(w.s=op d' x y∧w.r=2)∨w∈v:=by
 rw[ab1 _ _ _ _ _ _ _ _ _ j.spok] at hp;obtain⟨a,ha,rfl⟩:=j.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=j.rep.mem.1 hb.sub.2.1
 rcases h0 _ _ hp a c ha hc rfl rfl rfl with h|h
 · obtain⟨z',r,h1,h2,h3⟩:=d8 X (nr:=2) j hm hk hd hn u hb hl ha hc (k8 (j.spok a ha) (j.spok c hc) h d');exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,n6],by rw[e,ee]⟩) id⟩
 · obtain⟨z',r,h1,h2,h3⟩:=d8 X (nr:=2) j hm hk hd hn u hb.symm hl hc ha (k8 (j.spok c hc) (j.spok a ha) h d');exact⟨z',r,h1,h2,λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,n6,f8],by rw[e,ee]⟩) id⟩
lemma xq {f:ℕ->Y W->J}{d:J}{e n z t k k' q0:ℕ}{v:Y W}{S S':I ℕ}{x y:ℕ}{j:J}(hR:RR R)(hs:StOk P T l (k+1) t z v S)(h4:z7 R q0 v)(hm:Min R m T (k'+1) t S)(hk:k'≤ k)(hd:d=pos' t)(hn:n=v.length)(q4:S'.card≤ e)(hb:Bi R j x y S S')(hl:Live R m T k' t S')(a3:q0=0∨x=q0∨y=q0∨q0< op j x y)(hp:cw f d l m g e n z v=false) : ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧z7 R (op j x y) r:=by
 rw[xr _ _ _ _ _ _ _ _ _ hs.spok] at hp;obtain⟨a,ha,rfl⟩:=hs.rep.mem.1 hb.sub.1;obtain⟨c,hc,rfl⟩:=hs.rep.mem.1 hb.sub.2.1;have q8:w3 d l (c9 d l v) a≠w3 d l (c9 d l v) c:=λ e=>hb.1 (congrArg V_meta_97320__k15.X.s e);have q3:=hs.dem2_ok;have q5:a7 a∈k9 v:=by rw[gl];exact C1 ha
 have q6:a7 c∈k9 v:=by rw[gl];exact C1 hc
 have q7:n=(k9 v).length:=by rw[hn,zj]
 have b2:(f4 j a c).s≠0:=λ e=>hb.fresh hl hm.2 (by rw[<-u8,e];simp[C]);have a2:op j a.s c.s≠0:=by rwa[<-u8]
 have u:∀ {r:Y W},(∀ w∈r,(w.s=op j a.s c.s∧w.r=2)∨w∈k9 v) ->
   (∀ w∈k9 v,w.s≠op j a.s c.s)->z7 R (op j a.s c.s) r:=by
  intro r hr h8;refine⟨λ w hw=>?_,λ w hw hw2=>?_,λ_ w hw hws=>?_⟩
  · rcases hr w hw with ⟨_,e2⟩|hwD
    · exact A5 (A4 e2)
    · obtain⟨w0,b1,rfl⟩:=bb hwD
      rcases ad2 w0 with h0|h0
      · exact A4 h0
      · rw[h0,c5];exact h4.1 w0 b1
  · rcases hr w hw with ⟨e1,_⟩|hwD
    · exact⟨e1,a2⟩
    · obtain⟨w0,_,rfl⟩:=bb hwD;exact absurd hw2 (ww w0)
  · rcases hr w hw with ⟨_,e2⟩|hwD
    · exact e2
    · exact absurd hws (h8 w hwD)
 have h8:∀ w∈k9 v,w.s≠op j a.s c.s:=λ w hw e=>hb.fresh hl hm.2 (by
  rw[<-e];exact b7 _ _ (by simpa using q3.rep.mem.2 ⟨w,hw,rfl⟩))
 have h9:n7 (f7 n e (w7 2 f m g e (Nat.pred n) z (k9 v))) (w3 d l (c9 d l v) a) (w3 d l (c9 d l v) c)=false ∨
   n7 (f7 n e (w7 2 f m g e (Nat.pred n) z (k9 v))) (w3 d l (c9 d l v) c) (w3 d l (c9 d l v) a)=false ->
   ∃ z' r,f z' r=false∧StOk P T l k t z' r S'∧z7 R (op j a.s c.s) r:=by
  rintro (h|h)
  · have h7:=k8 (hs.spok a ha) (hs.spok c hc) h j;have q1:f4 j (a7 a) (a7 c)=f4 j a c:=by cases j<;>simp[f4,b4,c5,ac,ad,bl,bm]
    rw[<-l8,<-t6,<-q1] at h7;have h5:Bi R j (a7 a).s (a7 c).s S S':=by simpa[c5] using hb
    have h6:f7 n e (w7 2 f m g e (Nat.pred n) z (k9 v)) (a7 a) (a7 c)
      (Nat.beq (ky d j l (c9 d l (k9 v)) (a7 a) (a7 c)) 0)
      (Nat.beq (ky d j l (c9 d l (k9 v)) (a7 c) (a7 a)) 0)
      (f4 j (a7 a) (a7 c)).s (f4 j (a7 a) (a7 c)).p (f4 j (a7 a) (a7 c)).q
      (f4 j (a7 a) (a7 c)).a (f4 j (a7 a) (a7 c)).b=false:=by
     simpa[ky,c5,t6] using h7
    obtain⟨z',r,h1,h2,h3⟩:=d8 X (nr:=2) q3 hm hk hd q7 q4 h5 hl q5 q6 h6;exact⟨z',r,h1,h2,u (λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,n6,c5,c5],by rw[e,ee]⟩) id) h8⟩
  · have h7:=k8 (hs.spok c hc) (hs.spok a ha) h j;have q1:f4 j (a7 c) (a7 a)=f4 j c a:=by cases j<;>simp[f4,b4,c5,ac,ad,bl,bm]
    rw[<-l8,<-t6,<-q1] at h7;have h5:Bi R j (a7 c).s (a7 a).s S S':=by simpa[c5] using hb.symm
    have h6:f7 n e (w7 2 f m g e (Nat.pred n) z (k9 v)) (a7 c) (a7 a)
      (Nat.beq (ky d j l (c9 d l (k9 v)) (a7 c) (a7 a)) 0)
      (Nat.beq (ky d j l (c9 d l (k9 v)) (a7 a) (a7 c)) 0)
      (f4 j (a7 c) (a7 a)).s (f4 j (a7 c) (a7 a)).p (f4 j (a7 c) (a7 a)).q
      (f4 j (a7 c) (a7 a)).a (f4 j (a7 c) (a7 a)).b=false:=by
     simpa[ky,c5,t6] using h7
    obtain⟨z',r,h1,h2,h3⟩:=d8 X (nr:=2) q3 hm hk hd q7 q4 h5 hl q6 q5 h6;exact⟨z',r,h1,h2,u (λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,n6,c5,c5,f8],by rw[e,ee]⟩) id) h8⟩
 by_cases h2:a.r=2∨c.r=2
 · exact h9 (nj hp (C1 ha) (C1 hc) q8 h2)
 · push Not at h2
   have b0:a.r=0∨c.r=0:=by by_contra h0;push Not at h0;have h1:a.r=R a.s:=((h4.1 a ha).resolve_left h0.1).resolve_left h2.1;have a4:c.r=R c.s:=((h4.1 c hc).resolve_left h0.2).resolve_left h2.2;exact hR _ _ _ (by rw[<-h1];exact h0.1) (by rw[<-a4];exact h0.2) hb.2.choose_spec.2.2
   have a1:fh v< op j a.s c.s:=by
    rcases a3 with rfl|rfl|rfl|a1
    · rw[y0 (λ w hw hw2=>(h4.2.1 w hw hw2).2 rfl)];omega
    · by_cases q2:a.s=0
      · rw[y0 (λ w hw hw2=>(h4.2.1 w hw hw2).2 q2)];omega
      · exact absurd (h4.2.2 q2 a ha rfl) h2.1
    · by_cases q2:c.s=0
      · rw[y0 (λ w hw hw2=>(h4.2.1 w hw hw2).2 q2)];omega
      · exact absurd (h4.2.2 q2 c hc rfl) h2.2
    · have:=aa5 (λ w hw hw2=>(h4.2.1 w hw hw2).1);omega
   rcases rn hp (C1 ha) (C1 hc) q8 h2.1 h2.2 b0 with h|h
   · have h7:=fk (by simpa[u8] using a1) (k8 (hs.spok a ha) (hs.spok c hc) h j);have q1:f4 j (a7 a) (a7 c)=f4 j a c:=by cases j<;>simp[f4,b4,c5,ac,ad,bl,bm]
     rw[<-l8,<-t6,<-q1] at h7;have h5:Bi R j (a7 a).s (a7 c).s S S':=by simpa[c5] using hb
     have h6:f7 n e (w7 2 f m g e (Nat.pred n) z (k9 v)) (a7 a) (a7 c)
       (Nat.beq (ky d j l (c9 d l (k9 v)) (a7 a) (a7 c)) 0)
       (Nat.beq (ky d j l (c9 d l (k9 v)) (a7 c) (a7 a)) 0)
       (f4 j (a7 a) (a7 c)).s (f4 j (a7 a) (a7 c)).p (f4 j (a7 a) (a7 c)).q
       (f4 j (a7 a) (a7 c)).a (f4 j (a7 a) (a7 c)).b=false:=by
      simpa[ky,c5,t6] using h7
     obtain⟨z',r,h1,h2,h3⟩:=d8 X (nr:=2) q3 hm hk hd q7 q4 h5 hl q5 q6 h6;exact⟨z',r,h1,h2,u (λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,n6,c5,c5],by rw[e,ee]⟩) id) h8⟩
   · have h7:=fk (by simpa[u8,f8] using a1) (k8 (hs.spok c hc) (hs.spok a ha) h j);have q1:f4 j (a7 c) (a7 a)=f4 j c a:=by cases j<;>simp[f4,b4,c5,ac,ad,bl,bm]
     rw[<-l8,<-t6,<-q1] at h7;have h5:Bi R j (a7 c).s (a7 a).s S S':=by simpa[c5] using hb.symm
     have h6:f7 n e (w7 2 f m g e (Nat.pred n) z (k9 v)) (a7 c) (a7 a)
       (Nat.beq (ky d j l (c9 d l (k9 v)) (a7 c) (a7 a)) 0)
       (Nat.beq (ky d j l (c9 d l (k9 v)) (a7 a) (a7 c)) 0)
       (f4 j (a7 c) (a7 a)).s (f4 j (a7 c) (a7 a)).p (f4 j (a7 c) (a7 a)).q
       (f4 j (a7 c) (a7 a)).a (f4 j (a7 c) (a7 a)).b=false:=by
      simpa[ky,c5,t6] using h7
     obtain⟨z',r,h1,h2,h3⟩:=d8 X (nr:=2) q3 hm hk hd q7 q4 h5 hl q6 q5 h6;exact⟨z',r,h1,h2,u (λ w hw=>(h3 w hw).imp (λ e=>⟨by rw[e,n6,c5,c5,f8],by rw[e,ee]⟩) id) h8⟩
lemma js {R:ℕ->ℕ}(hR:RR R){F:ℕ->ℕ->ℕ->Y W->J}(hF:∀ {R':ℕ->ℕ} {last':ℕ},RR R'->∀ (k t z:ℕ) (v:Y W) (S:I ℕ),F k t z v=false->StOk P T l k t z v S->z7 R' last' v->∀ k'≤ k,RunPor R' m T last' k' t S->a0 m T k' t (C m (S:Set ℕ))->False){k t z y g1:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(x0:z7 R g1 v)(hlen:2≤ v.length)(h:mv F l m g k t z v y=false):∀ k'≤ k,RunPor R m T g1 k' t S->a0 m T k' t (C m (S:Set ℕ))->(y=0∨(y=1∧v.length+t=k∧NK R m T k' t S))->False:=by
 intro k' hk hpor hns hy;obtain⟨hA,hN⟩:=aa8 F l m g k t z v y h;have q5:=hs.rep.card
 cases hpor with
 | stop =>have:=hs.rep.card;simp at this;omega
 | bi hb hcond hpor1 =>
  rename_i k0 d a b S1
  have hl:=hpor1.live;have hm:Min R m T (k0+1) t S:=⟨hb.live hl,hns⟩;obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;obtain⟨z',r,hf,q6,hcod'⟩:=xq X hR hs x0 hm (by omega) rfl rfl (NK.sizeB q5 hm hk hb hl hy) hb hl hcond hA;exact hF hR _ _ _ _ _ hf q6 hcod' k0 (by simpa using hk) hpor1 (hb.min hl hns).2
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
  have q1:∀ w∈frz v,w.r=R1 w.s∧w.r≠2:=by intro w hw;obtain⟨w0,hw0,rfl⟩:=gw hw;have w2:w0.s∈S:=hs.rep.mem.2 ⟨w0,hw0,rfl⟩;exact⟨by simp[R1,w2],by simp⟩
  rcases tk (k0_u+1) (t0_u+1) S hm (by omega) with
   ⟨k0,d,a,b,S1,hk0,hb,hl⟩|⟨k0,t0,a,d,c,S1,S2,hk0,ht0,hu,hb,hl⟩ |
   ⟨k0,t0,a,a',d,S1,S2,S3,hk0,ht0,hu,hne,hu',hb,hl⟩
  · exact hnoBi k0 d a b S1 hk0 hb hl
  · have ek:k0_u=k0+1:=by omega
    have et:t0=t0_u:=by omega
    subst ek et;obtain⟨k,rfl⟩:∃ j,k=j+2:=⟨k - 2,by omega⟩;have q4:=hb.live hl;have h7:a^^^m∉S:=λ h=>hu.fresh q4 hm.2 (b7 _ _ (by simpa using h))
    have z0:a0 m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S1:Set ℕ))):=by
     intro q u hu' hq hqt hsol;refine hm.2 (q+1) (u+1) (by omega) (by omega) (by omega) (.un (a:=a) (b7 _ _ (by simpa using hu.sub.1)) (hsol.widen ?_));rintro x ((hx|hx)|hx)
     · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
       exact A5 (A4 h9)
     · have q8:=hu.sub.2 hx;simp only[A6] at q8
       rcases q8 with rfl|q8
       · exact A4 rfl
       · exact A5 (A4 q8)
     · exact A5 (A5 hx)
    have u3:R1 (a^^^m)=0∨R1 c=0:=A4 (by simp[R1,h7])
    rcases ld q0 u3 hb hl z0 with hl'|⟨k1,d',x,y,S1',hk1,hx,b2,h5,hl1'⟩
    · have h5:Bi R1 d (a^^^m) c S1 S2:=by
       obtain⟨u1,U,e1,e2,_⟩:=hb;exact⟨u1,U,e1,e2,q0 _ _ _ (A4 (by simp[R1,h7]))⟩
      obtain⟨d1,x1,y1,S2',hb1',a4⟩:=dl h5 hl' (hu.min q4 hm.2).2;have h4:=a4.live
      have hxy1:x1=a^^^m∨y1=a^^^m:=by
       by_contra hne';push Not at hne'
       have h9:x1∈S:=by have:=hu.sub.2 hb1'.sub.1;simp only[A6] at this;exact this.resolve_left hne'.1
       have a1:y1∈S:=by have:=hu.sub.2 hb1'.sub.2.1;simp only[A6] at this;exact this.resolve_left hne'.2
       exact u0 d1 x1 y1 (by simp[R1,h9]) (by simp[R1,a1]) hb1'.2.choose_spec.2.2
      have b1:=hs.frz;obtain⟨wa,w1,rfl⟩:=b1.rep.mem.1 hu.sub.1;have h2:=hN t0 rfl;obtain⟨z1,r1,h6,n,h8⟩:=bd X (k:=k+1) b1 hm (by omega) (vx v).symm (NK.sizeU q5 hm hk hu q4 hy) hu q4 w1 (by omega) h2;have h3:Min R1 m T (k0+1) t0 S1:=⟨hb1'.live h4,(hu.min q4 hm.2).2⟩;obtain⟨y1_,g2,c1⟩:=p5 X n h3 (by omega);have h6:=(g2 _).symm.trans h6;beta_reduce at h6;rw[Bool.cond_eq_ite] at h6
      split_ifs at h6 with hf2
      rw[Bool.not_eq_true] at hf2
      have v4:∃ z' r,F k t0 z' r=false∧StOk P T l k t0 z' r S2'∧∀ w∈r,(w.s=op d1 x1 y1∧w.r=2)∨w∈r1:=by
       rcases hxy1 with rfl|rfl
       · exact rh X n h3 (by omega) rfl rfl (NK.sizeB n.rep.card h3 (by omega) hb1' h4 c1) hb1' h4 (λ h xs hp a c ha hc hax hcy hxs=>by
          subst hxs
          exact A4 (dn (by rw[J6];simpa[Function.comp_def,w3] using n.rep.1) hp (C1 ha) hax (C1 hc) (λ e=>hb1'.1 (by rw[<-hcy,<-e];rfl)))) hf2
       · obtain⟨z',r,hf,q6,h0⟩:=rh X n h3 (by omega) rfl rfl (NK.sizeB n.rep.card h3 (by omega) hb1'.symm h4 c1) hb1'.symm h4 (λ h xs hp a c ha hc hax hcy hxs=>by
          subst hxs
          exact A4 (dn (by rw[J6];simpa[Function.comp_def,w3] using n.rep.1) hp (C1 ha) hax (C1 hc) (λ e=>hb1'.symm.1 (by rw[<-hcy,<-e];rfl)))) hf2
         exact⟨z',r,hf,q6,λ w hw=>(h0 w hw).imp (λ⟨e1,e2⟩=>⟨by rw[e1,f8],e2⟩) id⟩
      obtain⟨z',r,hf,q6,h0⟩:=v4;have x2:op d1 x1 y1≠0:=λ e=>hb1'.fresh h4 h3.2 (by rw[e];simp[C])
      have hos1:∀ w∈r1,w.s≠op d1 x1 y1:=λ w hw e=>hb1'.fresh h4 h3.2 (by
       rw[<-e];exact b7 _ _ (by simpa using n.rep.mem.2 ⟨w,hw,rfl⟩))
      have b0:∀ w∈r1,w.r≠2:=λ w hw=>by
       rcases h8 w hw with rfl|hwF
       · simp[m4]
       · exact(q1 w hwF).2
      have u4:z7 R1 (op d1 x1 y1) r:=by
       refine⟨λ w hw=>?_,λ w hw hw2=>?_,λ_ w hw w2=>?_⟩
       · rcases h0 w hw with ⟨_,e2⟩|hw1
         · exact A5 (A4 e2)
         · rcases h8 w hw1 with rfl|hwF
           · exact A4 rfl
           · exact A5 (A5 (q1 w hwF).1)
       · rcases h0 w hw with ⟨e1,_⟩|hw1
         · exact⟨e1,x2⟩
         · exact absurd hw2 (b0 w hw1)
       · rcases h0 w hw with ⟨_,e2⟩|hw1
         · exact e2
         · exact absurd w2 (hos1 w hw1)
      exact hF u0 _ _ _ _ _ hf q6 u4 k0 (by simpa using hk) a4 (hb1'.min h4 h3.2).2
    · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
      have a1:y∈S:=by by_contra h';simp[R1,h'] at b2
      obtain⟨S',u2,v2⟩:=ci hu h7 (λ e=>h7 (e ▸ h9)) (λ e=>h7 (e ▸ a1)) h5 hl1';exact hnoBi (k1+1) d' x y S' (by omega) u2 v2
  · have ek:k0_u=k0+2:=by omega
    have et:t0_u=t0+1:=by omega
    subst ek et;obtain⟨k,rfl⟩:∃ j,k=j+3:=⟨k - 3,by omega⟩;have q4:=hb.live hl;have a2:=hu'.live q4;have h7:a^^^m∉S:=λ h=>hu.fresh a2 hm.2 (b7 _ _ (by simpa using h));have c3:a'^^^m∉S1:=λ h=>hu'.fresh q4 (hu.min a2 hm.2).2 (b7 _ _ (by simpa using h))
    have c2:a'^^^m∉S:=by
     intro h0
     have v3:a'^^^m≠a:=by intro eq;apply hne;have:=congrArg (·^^^m) eq;rw[Nat.xor_assoc,K9,Nat.xor_zero] at this;exact this
     obtain⟨U,eS,eS1⟩:=hu;rw[eS,A6] at h0
     rcases h0 with h1|h1
     · exact v3 h1
     · exact c3 (by rw[eS1];simp[h1])
    have z3:a0 m T (k0+1) t0 (C m ({x|R1 x≠0}∪(S2:Set ℕ))):=by
     intro q u hu1 hq hqt hsol
     refine hm.2 (q+2) (u+2) (by omega) (by omega) (by omega)
      (.un (a:=a) (b7 _ _ (by simpa using hu.sub.1))
       (.un (a:=a') (by
        have h1:=hu.sub.2 hu'.sub.1;simp only[A6] at h1
        rcases h1 with rfl|h1
        · exact A4 rfl
        · exact A5 (b7 _ _ (by simpa using h1))) (hsol.widen ?_)))
     rintro x ((hx|hx)|hx)
     · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
       exact A5 (A5 (A4 h9))
     · have q3:=hu'.sub.2 hx;simp only[A6] at q3
       rcases q3 with rfl|q3
       · exact A4 rfl
       · have q2:=hu.sub.2 q3;simp only[A6] at q2
         rcases q2 with rfl|q2
         · exact A5 (A4 rfl)
         · exact A5 (A5 (A4 q2))
     · exact A5 (A5 (A5 hx))
    have u3:R1 (a^^^m)=0∨R1 (a'^^^m)=0:=A4 (by simp[R1,h7])
    rcases ld q0 u3 hb hl z3 with hl'|⟨k1,d',x,y,S2',hk1,hx,b2,hb2,hl2'⟩
    · have h5:Bi R1 d (a^^^m) (a'^^^m) S2 S3:=by
       obtain⟨u1,U,e1,e2,_⟩:=hb;exact⟨u1,U,e1,e2,q0 _ _ _ (A4 (by simp[R1,h7]))⟩
      have b1:=hs.frz;obtain⟨wa,w1,rfl⟩:=b1.rep.mem.1 hu.sub.1;have h2:=hN (t0+1) rfl;obtain⟨z1,r1,h6,n,h8⟩:=bd X (k:=k+2) b1 hm (by omega) (vx v).symm (NK.sizeU q5 hm hk hu a2 hy) hu a2 w1 (by omega) h2;have h3:Min R1 m T (k0+2) (t0+1) S1:=⟨hu'.live (h5.live hl'),(hu.min a2 hm.2).2⟩;obtain⟨y1,g2,c1⟩:=p5 X n h3 (by omega);have h6:=(g2 _).symm.trans h6;beta_reduce at h6;rw[Bool.cond_eq_ite] at h6
      split_ifs at h6 with hf2
      obtain⟨wa',hwa',rfl⟩:=n.rep.mem.1 hu'.sub.1;obtain⟨z2,r2,b3,q7,a3⟩:=bd X (k:=k+1) n h3 (by omega) rfl (NK.sizeU n.rep.card h3 (by omega) hu' (h5.live hl') c1) hu' (h5.live hl') hwa' (by omega) h6;have c0:Min R1 m T (k0+1) t0 S2:=⟨h5.live hl',(hu'.min (h5.live hl') h3.2).2⟩;obtain⟨y2,hF3,hy2⟩:=p5 X q7 c0 (by omega);have b3:=(hF3 _).symm.trans b3;beta_reduce at b3
      obtain⟨z',r,hf,q6,h0⟩:=wf X q7 c0 (by omega) rfl rfl (NK.sizeB q7.rep.card c0 (by omega) h5 hl' hy2) h5 hl' (λ h xs hp a c ha hc hax hcy hxs=>by
       subst hxs
       exact A4 (nk (by rw[J6];simpa[Function.comp_def,w3] using q7.rep.1) hp (C1 ha) hax (C1 hc) hcy)) b3
      have v1:z7 R1 0 r:=by
       refine⟨λ w hw=>?_,λ w hw hw2=>?_,λ h=>absurd rfl h⟩
       · rcases h0 w hw with ⟨_,e0⟩|hw2'
         · exact A4 e0
         · rcases a3 w hw2' with rfl|hw1
           · exact A4 rfl
           · rcases h8 w hw1 with rfl|hwF
             · exact A4 rfl
             · exact A5 (A5 (q1 w hwF).1)
       · rcases h0 w hw with ⟨_,e0⟩|hw2'
         · omega
         · rcases a3 w hw2' with rfl|hw1
           · simp[m4] at hw2
           · rcases h8 w hw1 with rfl|hwF
             · simp[m4] at hw2
             · exact absurd hw2 (q1 w hwF).2
      have c4:=(h5.min hl' c0.2).2;exact hF u0 _ _ _ _ _ hf q6 v1 k0 (by simpa using hk) (v9 hl' c4) c4
    · have h9:x∈S:=by by_contra h';simp[R1,h'] at hx
      have a1:y∈S:=by by_contra h';simp[R1,h'] at b2
      obtain⟨S1',hb1',hl1'⟩:=ci hu' c3 (λ e=>c2 (e ▸ h9)) (λ e=>c2 (e ▸ a1)) hb2 hl2';obtain⟨S',u2,v2⟩:=ci hu h7 (λ e=>h7 (e ▸ h9)) (λ e=>h7 (e ▸ a1)) hb1' hl1';exact hnoBi (k1+2) d' x y S' (by omega) u2 v2
theorem jp : ∀ (fuel:ℕ) {R:ℕ->ℕ} {last:ℕ},RR R->∀ (k t z:ℕ) (v:Y W) (S:I ℕ), look l m g fuel k t z v=false->StOk P T l k t z v S->z7 R last v -> ∀ k'≤ k,RunPor R m T last k' t S->a0 m T k' t (C m (S:Set ℕ))->False:=by
 intro fuel
 induction fuel with
 | zero =>intro R last _ k t z v S h hs _ k' hk hpor hns;change g3 (pos t) l (k+1 - t) v=false at h;have hm:Min R m T k' t S:=⟨hpor.live,hns⟩;rw[w4,j9 X hs hm hk] at h;exact Bool.noConfusion h
 | succ fuel ih =>
  intro R last hR k t z v S h hs hcod k' hk hpor hns;change(@Bool.rec (λ_=>J) (gi t l (k+1 - t) v (λ y=>mv (look l m g fuel) l m g k t z v y)) (g3 (pos t) l (k+1 - t) v) (Nat.ble (k7 v) 1):J)=false at h;rw[bR,w4] at h;simp only[p9] at h
  cases h0:Nat.ble v.length 1 with
  | true =>have hm:Min R m T k' t S:=⟨hpor.live,hns⟩;rw[h0,B4,j9 X hs hm hk] at h;exact Bool.noConfusion h
  | false =>
   rw[h0,cond_false] at h
   have d:2≤ v.length:=by by_contra hc;rw[B8 (by omega)] at h0;simp at h0
   have hm:Min R m T k' t S:=⟨hpor.live,hns⟩;obtain⟨y,e,j⟩:=p5 X hs hm hk;have hy:=(e _).symm.trans h;beta_reduce at hy;exact js X hR (λ hR'=>ih hR') hs hcod d hy k' hk hpor hns j
end sound
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma lk {R:ℕ->ℕ}(hR:RR R)(h8:∀ d a b,(R a=0∨R b=0)->Al R d a b)(h5:∀ x,R x≠2){K:ℕ}{f:ℕ->ℕ->ℕ->Y W->J}(hF:∀ (k t z:ℕ) (v:Y W) (S:I ℕ),f k t z v=false->StOk P T l k t z v S->(∀ w∈v,w.r=R w.s) -> ∀ k'≤ k,LiveGt R (m8 v) m T k' t S->a0 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))->False){k t z y:ℕ}{v:Y W}{S:I ℕ}(hs:StOk P T l k t z v S)(n:∀ w∈v,w.r=R w.s)(h7:2≤ v.length){k':ℕ}(hk:k'≤ k)(hl:LiveGt R (m8 v) m T k' t S)(h0:a0 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ))))(hy:y=0∨(y=1∧v.length+t=k∧NK Z0 m T k' t S))(h2:mv (look l m g K) l m g k t z v y=false)(h1:∀ (k0:ℕ) (d:J) (a b:ℕ) (S1:I ℕ),k'=k0+1->R a≠0->R b≠0->m8 v< op d a b -> Bi Z0 d a b S S1->Live Z0 m T k0 t S1 -> ∃ z' r,f (k - 1) t z' r=false∧StOk P T l (k - 1) t z' r S1∧∀ w∈r,(w.s=op d a b∧w.r=0)∨w∈v):False:=by
 have h4:Min Z0 m T k' t S:=⟨hl.toZ0,h0.mono (g8 E3)⟩
 rcases gu hR h8 hl h0 with hlR|⟨k0,d,a,b,S1,rfl,ha,hb',hlt,hb,hl1⟩
 · exact js X hR (λ hR'=>jp X K hR') hs ⟨λ w hw=>A5 (A5 (n w hw)),λ w hw h2=>absurd ((n w hw).symm.trans h2) (h5 w.s),λ h=>absurd rfl h⟩ h7 h2 k' hk (v9 hlR h4.2) h4.2 (hy.imp id λ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
 · obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;obtain⟨z',r,hf,q0,h3⟩:=h1 k0 d a b S1 rfl ha hb' hlt hb hl1.toZ0
   have h9:R (op d a b)=0:=by
    by_contra hne;refine h0 k0 t le_rfl (by omega) (by omega) (hl1.toZ0.steps.widen λ x hx=>?_);have e:=hb.sub.2.2 hx;simp only[A6] at e
    rcases e with rfl|e
    · exact A4 (A4 hne)
    · exact A4 (A5 e)
   have h6:m8 r≤ op d a b:=nc λ w hw hr0=>by
    rcases h3 w hw with ⟨e1,_⟩|hwv
    · omega
    · have q4:w.s≤ m8 v:=fj hwv hr0;omega
   refine hF _ _ _ _ _ hf q0 ?_ k0 (by simpa using hk) (hl1.mono h6) ?_
   · intro w hw
     rcases h3 w hw with ⟨e1,e2⟩|h
     · rw[e1,e2,h9]
     · exact n w h
   · intro q u hu' hq hqt hs';refine h0 (q+1) u hu' (by omega) (by omega) (.bi (d:=d) (a:=a) (b:=b) (A4 (A5 hb.sub.1)) (A4 (A5 hb.sub.2.1)) (hs'.widen ?_));rintro x ((hx|hx)|hx)
     · exact A5 (A4 (A4 hx))
     · have e:=hb.sub.2.2 hx;simp only[A6] at e
       rcases e with rfl|e
       · exact A4 rfl
       · exact A5 (A4 (A5 e))
     · exact A5 (A5 hx)
theorem fi {R:ℕ->ℕ}(hR:RR R)(h5:∀ d a b,(R a=0∨R b=0)->Al R d a b)(u:∀ x,R x≠2){K:ℕ}:∀ (fuel k t z:ℕ) (v:Y W) (S:I ℕ), look1 l m g K fuel k t z v=false->StOk P T l k t z v S->(∀ w∈v,w.r=R w.s) -> ∀ k'≤ k,LiveGt R (m8 v) m T k' t S->a0 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))->False:=by
 intro fuel
 induction fuel with
 | zero =>intro k t z v S h hs _ k' hk hl hmW;change g3 (pos t) l (k+1 - t) v=false at h;have n:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (g8 E3)⟩;rw[w4,j9 X hs n hk] at h;exact Bool.noConfusion h
 | succ fuel ih =>
  intro k t z v S h hs hcod k' hk hl hmW
  change(@Bool.rec (λ_=>J) (gi t l (k+1 - t) v (λ y=>@Bool.rec (λ_=>J) (mv (look l m g K) l m g k t z v y) true
    (ju (m8 v) (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) (k7 v) z v be))) (g3 (pos t) l (k+1 - t) v) (Nat.ble (k7 v) 1):J)=false at h
  rw[bR,w4] at h;simp only[p9] at h
  cases h0:Nat.ble v.length 1 with
  | true =>have n:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (g8 E3)⟩;rw[h0,B4,j9 X hs n hk] at h;exact Bool.noConfusion h
  | false =>
   rw[h0,cond_false] at h
   have h2:2≤ v.length:=by by_contra hc;rw[B8 (by omega)] at h0;simp at h0
   have n:Min Z0 m T k' t S:=⟨hl.toZ0,hmW.mono (g8 E3)⟩;obtain⟨y,h4,h3⟩:=p5 X hs n hk;have hy:=(h4 _).symm.trans h;beta_reduce at hy;obtain⟨h8,h9⟩:=or_false' X hy;refine lk X hR h5 u ih hs hcod h2 hk hl hmW h3 h9 λ k0 d a b S1 hk' ha hb' hlt hb hl1=>?_;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;have h1:=hs.rep.card
   exact ab2 X hs n (by omega) rfl rfl (NK.sizeB h1 n hk hb hl1 h3) hb hl1 hlt (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs;have h6:wa.r≠0:=by rw[hcod wa hwa,hax];exact ha
    have h7:wc.r≠0:=by rw[hcod wc hwc,hcy];exact hb'
    exact lm hp (dv (C1 hwa) h6) (dv (C1 hwc) h7) (λ e=>hb.1 (by rw[<-hax,<-hcy];exact congrArg V_meta_97320__k15.X.s e))) h8
end sound
noncomputable section
end
noncomputable section
def ag0 (l m g K H ph k t z:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) (gi t l (Nat.sub (Nat.succ k) t) v (λ y => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) (k7 v) z v (λ h xs=>eg H h (fs xs))))) true (Nat.ble (k7 v) 1)
def ac4 (l m g B K t p H ph:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (c7 (λ z r=>ag0 l m g K H ph K t z r) g (λ h=>h v) (Nat.sub B (dp v))) (Nat.ble (k7 v) (Nat.sub (Nat.succ K) t))) (qz p v)
def an (l m g K H ph k t z:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) (gi t l (Nat.sub (Nat.succ k) t) v (λ y => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true (ai H (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) (k7 v) z v be))) true (Nat.ble (k7 v) 1)
def bu (l m g B K t p H ph:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (c7 (λ z r=>an l m g K H ph K t z r) g (λ h=>h v) (Nat.sub B (dp v))) (Nat.ble (k7 v) (Nat.sub (Nat.succ K) t))) (qz p v)
end
section sound
variable {P:List ℕ} {l m g T:ℕ} (X:Ctx P l m g T)
include X
lemma vd (hR:RR R)(h5:∀ d a b,(R a=0∨R b=0)->Al R d a b)(h1:∀ x,R x≠2){K k t z:ℕ}{v:Y W}{S:I ℕ}{M:Y (ℕ × ℕ)}(hM:mFull M=true)(h:∀ p∈M,ag0 l m g K p.1 p.2 k t z v=false)(hs:StOk P T l k t z v S)(h2:∀ w∈v,w.r=R w.s)(h4:m8 v=0){k':ℕ}(hk:k'≤ k)(hl:Live Z0 m T k' t S)(h7:a0 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))):False:=by
 simp only[mFull,B1,C8,K3,F9] at hM;obtain⟨q3,p0,h8,q6⟩:=hM
 have un:∀ p∈M,2≤ v.length∧gi t l (k+1 - t) v (λ y =>
   @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
   (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (λ h xs=>eg p.1 h (fs xs))))=false:=by
  intro p hp;have h:=h p hp
  change(@Bool.rec (λ_=>J) (gi t l (k+1 - t) v (λ y =>
   @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
   (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) (k7 v) z v (λ h xs=>eg p.1 h (fs xs))))) true (Nat.ble (k7 v) 1):J)=false at h
  rw[bR,w4] at h;simp only[p9] at h
  cases h0:Nat.ble v.length 1 with
  | true=>rw[h0] at h;simp at h
  | false =>rw[h0,cond_false] at h;refine⟨?_,h⟩;by_contra hc;rw[B8 (by omega)] at h0;simp at h0
 have n:Min Z0 m T k' t S:=⟨hl,h7.mono (g8 E3)⟩;obtain⟨y,q2,q0⟩:=p5 X hs n hk;have q1:=λ p hp=>(q2 _).symm.trans (un p hp).2;have h6:LiveGt R (m8 v) m T k' t S:=by rw[h4];exact hl.toGt0 n.2
 refine lk X hR h5 h1 (K:=K) (f:=look1 l m g K K) (fi X hR h5 h1 (K:=K) K) hs h2 (un p0 h8).1 hk h6 h7 q0 ?_ ?_
 · have:=(or_false' X (q1 p0 h8)).2;rw[bR,q6,cond_true] at this;exact this
 · intro k0 d a b S1 hk' ha hb' _ hbi hl1;subst hk';obtain⟨k,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;have h3:=hs.rep.card;obtain⟨p,q7,h9⟩:=q3 ((a+b) % MM) (Nat.mod_lt _ (by decide));rw[<-ak3] at h9
   exact wf X hs n (by omega) rfl rfl (NK.sizeB h3 n hk hbi hl1 q0) hbi hl1 (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
    subst hxs;have q4:wa.r≠0:=by rw[h2 wa hwa,hax];exact ha
    have q5:wc.r≠0:=by rw[h2 wc hwc,hcy];exact hb'
    have q8:=ni hp
    have:Std.Symm (λ u w:V_meta_97320__k15.X=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)) :=
     ⟨λ u w h e=>(h (by rw[Nat.add_comm];exact e)).symm⟩
    exact(q8.imp (S:=λ u w=>hb p.1 (u.s+w.s)=true->(h u w=false∨h w u=false)) λ h e=>A4 (h e)).forall
     (dv (C1 hwa) q4) (dv (C1 hwc) q5)
     (λ e=>hbi.1 (by rw[<-hax,<-hcy];exact congrArg V_meta_97320__k15.X.s e)) (by change hb p.1 (wa.s+wc.s)=true;rw[hax,hcy];exact h9)) (or_false' X (q1 p q7)).1
lemma z5 (hR:RR R)(h7:∀ d a b,(R a=0∨R b=0)->Al R d a b)(n:∀ x,R x≠2){K k t z:ℕ}{v:Y W}{S:I ℕ}{H:ℕ}(h:an l m g K H 1 k t z v=false)(hs:StOk P T l k t z v S)(j:∀ w∈v,w.r=R w.s){k':ℕ}(hk:k'≤ k)(u:Live R m T k' t S)(h5:a0 m T k' t (C m ({x|R x≠0}∪(S:Set ℕ)))):False:=by
 change(@Bool.rec (λ_=>J) (gi t l (k+1 - t) v (λ y =>
  @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (mv (look l m g K) l m g k t z v y) (Nat.beq 1 1)) true
   (ai H (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) (k7 v) z v be))) true (Nat.ble (k7 v) 1):J)=false at h
 rw[bR,w4] at h;simp only[p9] at h
 cases h0:Nat.ble v.length 1 with
 | true=>rw[h0] at h;simp at h
 | false =>
  rw[h0,cond_false] at h;have h1:2≤ v.length:=by by_contra hc;rw[B8 (by omega)] at h0;simp at h0
  have e:Min Z0 m T k' t S:=⟨u.toZ0,h5.mono (g8 E3)⟩;obtain⟨y,h4,h6⟩:=p5 X hs e hk;have hy:=(h4 _).symm.trans h;beta_reduce at hy;have h3:=(or_false' X hy).2;rw[bR,E0,cond_true] at h3;exact js X hR (λ hR'=>jp X K hR') hs ⟨λ w hw=>A5 (A5 (j w hw)),λ w hw h2=>absurd ((j w hw).symm.trans h2) (n w.s),λ h=>absurd rfl h⟩ h1 h3 k' hk (v9 u e.2) e.2 (h6.imp id λ⟨q1,q2,q3⟩=>⟨q1,q2,q3.toR⟩)
lemma z4 (hR:RR R)(q1:∀ d a b,(R a=0∨R b=0)->Al R d a b)(h6:∀ x,R x≠2){K k t z:ℕ}{v:Y W}{S S1:I ℕ}{H:ℕ}{k0:ℕ}{d:J}{a b:ℕ}(h:an l m g K H ph k t z v=false)(hh:hb H (op d a b)=true)(hs:StOk P T l k t z v S)(h2:∀ w∈v,w.r=R w.s)(q8:m8 v=0)(hk:k0+1≤ k)(ha:R a≠0)(q5:R b≠0)(h1:Bi Z0 d a b S S1)(h3:LiveGt R (op d a b) m T k0 t S1)(h8:a0 m T (k0+1) t (C m ({x|R x≠0}∪(S:Set ℕ)))):False:=by
 change(@Bool.rec (λ_=>J) (gi t l (k+1 - t) v (λ y =>
  @Bool.rec (λ_=>J) (@Bool.rec (λ_=>J) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
   (ai H (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) (k7 v) z v be))) true (Nat.ble (k7 v) 1):J)=false at h
 rw[bR,w4] at h;simp only[p9] at h
 cases h0:Nat.ble v.length 1 with
 | true=>rw[h0] at h;simp at h
 | false =>
  rw[h0,cond_false] at h
  have hl:Live Z0 m T (k0+1) t S:=by obtain⟨q2,U,rfl,rfl,q3⟩:=h1;exact .bi q2 q3 h3.toZ0
  have h4:Min Z0 m T (k0+1) t S:=⟨hl,h8.mono (g8 E3)⟩;obtain⟨y,q0,a3⟩:=p5 X hs h4 hk;have hy:=(q0 _).symm.trans h;beta_reduce at hy;have a1:=(or_false' X hy).1;obtain⟨k1,rfl⟩:∃ j,k=j+1:=⟨k - 1,by omega⟩;have h7:=hs.rep.card
  obtain⟨z',r,hf,a2,h5⟩:=ty X hs h4 (by omega) rfl rfl (NK.sizeB h7 h4 hk h1 h3.toZ0 a3) h1 h3.toZ0 hh (λ h xs hp wa wc hwa hwc hax hcy hxs=>by
   subst hxs;have q4:wa.r≠0:=by rw[h2 wa hwa,hax];exact ha
   have q6:wc.r≠0:=by rw[h2 wc hwc,hcy];exact q5
   exact lm hp (dv (C1 hwa) q4) (dv (C1 hwc) q6) (λ e=>h1.1 (by rw[<-hax,<-hcy];exact congrArg V_meta_97320__k15.X.s e))) a1
  have q7:R (op d a b)=0:=by
   by_contra hne;refine h8 k0 t le_rfl (by omega) (by omega) (h3.toZ0.steps.widen λ x hx=>?_);have n:=h1.sub.2.2 hx;simp only[A6] at n
   rcases n with rfl|n
   · exact A4 (A4 hne)
   · exact A4 (A5 n)
  have h9:m8 r≤ op d a b:=nc λ w hw hr0=>by
   rcases h5 w hw with ⟨e1,_⟩|hwv
   · omega
   · have a4:w.s≤ m8 v:=fj hwv hr0;omega
  refine fi X hR q1 h6 (K:=K) K k1 t z' r S1 hf a2 ?_ k0 (by omega) (h3.mono h9) ?_
  · intro w hw;rcases h5 w hw with ⟨e1,e2⟩|hwv
    · rw[e1,e2,q7]
    · exact h2 w hwv
  · intro q u hu' hq hqt hs';refine h8 (q+1) u hu' (by omega) (by omega) (.bi (d:=d) (a:=a) (b:=b) (A4 (A5 h1.sub.1)) (A4 (A5 h1.sub.2.1)) (hs'.widen ?_));rintro x ((hx|hx)|hx)
    · exact A5 (A4 (A4 hx))
    · have n:=h1.sub.2.2 hx;simp only[A6] at n
      rcases n with rfl|n
      · exact A4 rfl
      · exact A5 (A4 (A5 n))
    · exact A5 (A5 hx)
end sound
noncomputable def chk (E Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool := (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => yn (ez l P m (u9 E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => x8 (pos t) l v 0 (λ r=>ac4 l m g B K t p H ph r))) (pwr E Z)) (pL (Q.map λ e=>16+(K - t - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma rejectMinimumS {Q:Y (ℕ × ℕ)}{Z L k t:ℕ}{S:I ℕ}(hp:pOk Z Q=true)(hL:L≤ 15)(hk:k< L)(hI:∀ e∈Q,∀ q u,u≤ t->q< e.2+u->¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1)))(h6:(S:Set ℕ)⊆WZ [] Z)(hl:Live Z0 (mz Z) (tz Z) k t S)(lower:a0 (mz Z) (tz Z) k t (C (mz Z) (WZ [] Z)))(M:Y (ℕ × ℕ))(b2:mFull M=true)(q3:∀ p∈M,chk [] Q Z (L-1) t p.1 p.2=false):False:=by
 classical
 simp only[pOk,B1,E8,C8] at hp;obtain⟨⟨c4,g1⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,E0] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,C0,C2]
 have b1:∀ e∈([]:Y (ℕ × ℕ)),e∈six:=by simp
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,lower.mono (g8 h6)⟩
 have b3:∀ x∈S,x&&&mz Z=x:=by intro x hx;obtain⟨w,_,rfl⟩:=h6 hx;rw[C0,C2]
 obtain⟨h0,h1⟩:=hm.proper hT (nb c4) (nb g1) b3
 have h7:∀ e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:=by intro e he;obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨A3 a,nb b,nb c⟩
 have c3:∀ e∈Q,∀ q u,u≤ t->q< e.2+u ->
   ¬ Steps (mz e.1) (tz Z&&&mz e.1) q u (C (mz e.1) (Im (mz e.1) S)):=by
  intro e he q u hu hq hs;have h3:=(h7 e he).1;rw[ap h3] at hs;exact hI e he q u hu hq (hs.widen (g8 (yu h3 h6)))
 have u1:=hm.size.2;have g2:pwr [] Z=0∨pwr [] Z∈S:=A4 rfl;obtain⟨a1,a2,a3⟩:=iu (lz Z) (PZ Q) (mz Z) (u9 []);set v:=(ez (lz Z) (PZ Q) (mz Z) (u9 [])).filter (λ w=>decide (w.s∈S)) with hv;have d:v.Sublist (ez (lz Z) (PZ Q) (mz Z) (u9 [])):=F5
 have c2:(v.map W.s).Nodup:=by rw[List.Nodup,F6];exact(a1.sublist d).imp λ h=>Nat.ne_of_gt h
 have n:aq v S:=by
  refine⟨c2,K0 λ x=>?_⟩;rw[G1,B2];constructor
  · rintro ⟨w,hw,rfl⟩;rw[hv,D6] at hw;simpa using hw.2
  · intro hx;obtain⟨w,hw,rfl⟩:=h6 hx;obtain⟨w',hw',e⟩:=a3 w hw (λ e=>h0 (e ▸ hx)) (λ e=>h1 (e ▸ hx));exact⟨w',by rw[hv,D6];exact⟨hw',by simpa[e] using hx⟩,e⟩
 have h8:∀ w∈v,WOk (PZ Q) w:=by intro w hw;obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact tv _ _ _
 have q5:∀ w∈v,w.r=RZ [] Z w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);have:x&&&mz Z∈WZ [] Z:=⟨x,hx,rfl⟩;change 3=RZ [] Z (x&&&mz Z);rw[RZ,if_pos this]
 have h9:∀ w∈v,bv (lz Z) w.s:=by intro w hw;obtain⟨x,hx,rfl⟩:=a2 w (d.subset hw);exact er (jz b1 hx) Z
 have h5:(PZ Q).length=Q.length:=by simp[PZ]
 have h4:∀ j< (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1∧Q.getD j (0,L - 1)∈Q:=by intro j hj;rw[h5] at hj;simp[PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ_=>16)) (tz Z):=by
  refine⟨λ i hi=>x3 Z i hi,λ j hj=>?_,?_⟩
  · obtain⟨e1,e2⟩:=h4 j hj;have h3:=h7 _ e2;rw[e1,ap h3.1];exact h3
  · rw[wj,G5,h5];refine j0 λ j hj=>?_;rw[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have q4:Cl (PZ Q) (tz Z) (L - 1) t (λ j=>L - 1 - t - (Q.getD j (0,L - 1 - t)).2) S:=by
  intro j hj q u hu hq;obtain⟨e1,e2⟩:=h4 j hj;have a4:j< Q.length:=by simpa[PZ] using hj
  have b0:Q.getD j (0,L-1-t)=Q.getD j (0,L-1):=by simp[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem a4]
  change q+(L-1-t-(Q.getD j (0,L-1-t)).2)+t< L-1+u at hq;rw[b0] at hq;rw[e1];exact c3 _ e2 q u hu (by omega)
 have c1:=az X n h8 q4 hm (by omega)
 have q8:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - t - e.2)) - dp v) v S:=by
  have q1:∀ w∈v,SpOk (lz Z) w:=λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);exact jq _ _ _
  refine⟨n,h8,h9,q1,_,λ j _=>by omega,q4,?_⟩
  rw[nt h8,ak8,ak];intro j hj;have:=c1 j hj;omega
 have q6:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:=by intro i hli;right;rw[m9];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=x3 Z i hli;obtain⟨w,hw,hs⟩:=hl.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=n.mem.1 hw;exact⟨w',hw',by rw[c8,hli,w4,hs];rfl⟩
 have u0:=hm.size.1;have c0:=n.card
 have q2:Nat.ble (k7 v) (Nat.sub (Nat.succ (L - 1)) t)=true:=B8 (by
  rw[p9];change v.length≤ L - 1+1 - t;omega)
 have q7:qz (pwr [] Z) v=true:=mx (g2.imp id λ h=>n.mem.1 h)
 have all:∀ p∈M,ag0 (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map λ e=>16+(L - 1 - t - e.2)) - dp v) v=false:=by intro p hpM;have h2:=q3 p hpM;simp only[chk,v8,l6] at h2;have h3:=z9 (by simp) h2 v d q6;simp only[ac4,bR,q7,q2,B4] at h3;exact k3 X (f:=λ z r=>ag0 (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (λ h=>rfl) q8 hm (by omega) h3
 have q0:m8 v=0:=dy λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (d.subset hw);simp[yp,tu]
 refine vd X (yv [] Z) (qe [] Z) (λ x=>by simp only[RZ];split_ifs<;>omega) b2 all q8 q5 q0 (by omega) hl ?_
 intro q u hu hq hqt hs;rw[iq] at hs;refine lower q u hu hq hqt (hs.widen ?_);rintro x ((hx|hx)|hx)
 · exact A4 hx
 · exact A4 (h6 hx)
 · exact A5 hx
noncomputable def chkSym (E Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool := (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => yn (ez l P m (u9 E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => x8 (pos t) l v 0 (λ r=>bu l m g B K t p H ph r))) (pwr E Z)) (pL (Q.map λ e=>16+(K - t - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma rejectMinimumS2 {Q:Y (ℕ × ℕ)}{Z L k t:ℕ}{S:I ℕ}(P:ℕ->ℕ)(u1:∀ x,P (P x)=x)(y2:∀ d a b,P (op d a b)=op d (P a) (P b))(u3:∀ a,P (a^^^mz Z)=P a^^^mz Z)(hT:P (tz Z)=tz Z)(v4:∀ x∈WZ [] Z,P x∈WZ [] Z)(hp:pOk Z Q=true)(hL:L≤ 15)(hk:k< L)(hI:∀ e∈Q,∀ q u,u≤ t->q< e.2+u->¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1)))(w0:(S:Set ℕ)⊆WZ [] Z)(hl:Live Z0 (mz Z) (tz Z) k t S)(lower:∀ j< k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))(M:Y (ℕ × ℕ))(q6:∃ p0∈M,Nat.beq p0.2 1=true)(q5:∀ d:J,∀ a∈WZ [] Z,∀ b∈WZ [] Z,a≠b->op d a b≤ P (op d a b)->∃ p∈M,hb p.1 (op d a b)=true)(c4:∀ p∈M,chkSym [] Q Z (L - 1) t p.1 p.2=false):False:=by
 simp only[pOk,B1,E8,C8] at hp;obtain⟨⟨b1,b2⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,E0] at h;simp at h
 have w1:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,C0,C2]
 classical
 have q0:∀ e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:=by intro e he;obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨A3 a,nb b,nb c⟩
 have h6:(PZ Q).length=Q.length:=by simp[PZ]
 have h5:∀ j< (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1∧Q.getD j (0,L - 1)∈Q:=by intro j hj;rw[h6] at hj;simp[PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ_=>16)) (tz Z):=by
  refine⟨λ i hi=>x3 Z i hi,λ j hj=>?_,?_⟩
  · obtain⟨e1,e2⟩:=h5 j hj;have h3:=q0 _ e2;rw[e1,ap h3.1];exact h3
  · rw[wj,G5,h6];refine j0 λ j hj=>?_;rw[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have q4:∀ (S0:I ℕ) (hS0:(S0:Set ℕ)⊆WZ [] Z) (h9:Live Z0 (mz Z) (tz Z) k t S0),
   ∃ v:Y W,StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - t - e.2)) - dp v) v S0 ∧
    (∀ w∈v,w.r=RZ [] Z w.s)∧m8 v=0 ∧
    ∀ p∈M,an (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1) p.1 p.2 (L - 1) t
     (pL (Q.map λ e=>16+(L - 1 - t - e.2)) - dp v) v=false:=by
  intro S0 hS0 h9;have hm:Min Z0 (mz Z) (tz Z) k t S0:=⟨h9,(a0.of_sol lower).mono (g8 hS0)⟩;obtain⟨a1,a2,a3⟩:=iu (lz Z) (PZ Q) (mz Z) (u9 [])
  have c2:∀ y∈S0,y&&&mz Z=y:=λ y hy=>by
   obtain⟨u,_,rfl⟩:=hS0 hy;rw[C0,C2]
  obtain⟨v2,v3⟩:=hm.proper w1 (nb b1) (nb b2) c2;set v:=(ez (lz Z) (PZ Q) (mz Z) (u9 [])).filter (λ w=>decide (w.s∈S0)) with hv;have n:v.Sublist (ez (lz Z) (PZ Q) (mz Z) (u9 [])):=F5
  have x2:(v.map W.s).Nodup:=by rw[List.Nodup,F6];exact(a1.sublist n).imp λ h=>Nat.ne_of_gt h
  have h1:aq v S0:=by
   refine⟨x2,K0 λ x=>?_⟩;rw[G1,B2];constructor
   · rintro ⟨w,hw,rfl⟩;rw[hv,D6] at hw;simpa using hw.2
   · intro hx;obtain⟨w,hw,rfl⟩:=hS0 hx;obtain⟨w',hw',e⟩:=a3 w hw (λ e=>v2 (e ▸ hx)) (λ e=>v3 (e ▸ hx));exact⟨w',by rw[hv,D6];exact⟨hw',by simpa[e] using hx⟩,e⟩
  have q1:∀ w∈v,WOk (PZ Q) w:=λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (n.subset hw);exact tv _ _ _
  have h0:∀ w∈v,w.r=RZ [] Z w.s:=λ w hw=>by
   obtain⟨x,hx,rfl⟩:=a2 w (n.subset hw);have b0:x&&&mz Z∈WZ [] Z:=⟨x,hx,rfl⟩;change 3=RZ [] Z (x&&&mz Z);rw[RZ,if_pos b0]
  have q7:∀ w∈v,bv (lz Z) w.s:=λ w hw=>by
   obtain⟨x,hx,rfl⟩:=a2 w (n.subset hw);exact er (jz (by simp) hx) Z
  have c0:∀ w∈v,SpOk (lz Z) w:=λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (n.subset hw);exact jq _ _ _
  have y1:∀ e∈Q,∀ q u,u≤ t->q< e.2+u->¬ Steps (mz e.1) (tz Z&&&mz e.1) q u (C (mz e.1) (Im (mz e.1) S0)):=by intro e he q u hu hq hs;have h3:=(q0 e he).1;rw[ap h3] at hs;exact hI e he q u hu hq (hs.widen (g8 (yu h3 hS0)))
  have g1:Cl (PZ Q) (tz Z) (L - 1) t (λ j=>L - 1 - t - (Q.getD j (0,L - 1 - t)).2) S0:=by
   intro j hj q u hu hq;obtain⟨e1,e2⟩:=h5 j hj;have u4:j< Q.length:=by simpa[PZ] using hj
   have v1:Q.getD j (0,L - 1 - t)=Q.getD j (0,L - 1):=by simp[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem u4]
   change q+(L - 1 - t - (Q.getD j (0,L - 1 - t)).2)+t< L - 1+u at hq;rw[v1] at hq;rw[e1];exact y1 _ e2 q u hu (by omega)
  have q8:=az X h1 q1 g1 hm (by omega)
  have h4:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - t - e.2)) - dp v) v S0:=by
   refine⟨h1,q1,q7,c0,_,λ j _=>by omega,g1,?_⟩
   rw[nt q1,ak8,ak];intro j hj;have:=q8 j hj;omega
  have g2:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:=by intro i hli;right;rw[m9];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=x3 Z i hli;obtain⟨w,hw,hs⟩:=h9.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=h1.mem.1 hw;exact⟨w',hw',by rw[c8,hli,w4,hs];rfl⟩
  have z1:=hm.size.1;have x1:=h1.card;have c3:Nat.ble (k7 v) (Nat.sub (Nat.succ (L - 1)) t)=true:=B8 (by rw[p9];change v.length≤ L - 1+1 - t;omega);have u0:qz (pwr [] Z) v=true:=mx (A4 rfl);refine⟨v,h4,h0,dy λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (n.subset hw);simp[yp,tu],λ p b3=>?_⟩
  have h2:=c4 p b3;simp only[chkSym,v8,l6] at h2;have h3:=z9 (by simp) h2 v n g2;simp only[bu,bR,u0,c3,B4] at h3;exact k3 X (f:=λ z r=>an (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (λ h=>rfl) h4 hm (by omega) h3
 have q2:∀ S0:I ℕ,(S0:Set ℕ)⊆WZ [] Z ->
   a0 (mz Z) (tz Z) k t (C (mz Z) ({x|RZ [] Z x≠0}∪(S0:Set ℕ))):=by
  intro S0 hS0;refine(a0.of_sol lower).mono (g8 ?_);rw[iq];exact L7 Set.Subset.rfl hS0
 have h7:∀ x,RZ [] Z x≠2:=λ x=>by simp only[RZ];split_ifs<;>omega
 rcases se P u1 y2 u3 hT v4 w0 hl (a0.of_sol lower) with ⟨S0,hS0,hlR⟩|⟨S0,hS0,k0,d,a,b,S1,hk0,haW,hbW,q8,hbi,hl1⟩
 · obtain⟨v,h4,h0,_,h8⟩:=q4 S0 hS0 hlR.toZ0;obtain⟨p0,b1,b2⟩:=q6;have u2:p0.2=1:=A3 b2;have q3:=h8 p0 b1;rw[u2] at q3;exact z5 X (yv [] Z) (qe [] Z) h7 q3 h4 h0 (by omega) hlR (q2 S0 hS0)
 · have h9:Live Z0 (mz Z) (tz Z) k t S0:=by
    subst hk0;obtain⟨w2,U,rfl,rfl,x0⟩:=hbi;exact .bi w2 x0 hl1.toZ0
   obtain⟨v,h4,h0,a4,h8⟩:=q4 S0 hS0 h9;obtain⟨p,b3,z0⟩:=q5 d a haW b hbW hbi.1 q8;have c1:∀ x,x∈WZ [] Z->RZ [] Z x≠0:=by intro x hx;change x∈{y|RZ [] Z y≠0};rw[iq];exact hx
   subst hk0;exact z4 X (yv [] Z) (qe [] Z) h7 (h8 p b3) z0 h4 h0 a4 (by omega) (c1 a haW) (c1 b hbW) hbi hl1 (q2 S0 hS0)
noncomputable section
def pf (p q:z8)(l m g K H ph k t z:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) (gi t l (Nat.sub (Nat.succ k) t) v (λ y => @Bool.rec (λ_=>Bool) (@Bool.rec (λ_=>Bool) false (mv p l m g k t z v y) (Nat.beq ph 1)) true (ai H (q (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) (k7 v) z v be))) true (Nat.ble (k7 v) 1)
def w5 (p0 q0:z8)(l m g B K t p H ph:ℕ)(v:List W):Bool := @Bool.rec (λ_=>Bool) false (@Bool.rec (λ_=>Bool) false (c7 (λ z r=>pf p0 q0 l m g K H ph K t z r) g (λ h=>h v) (Nat.sub B (dp v))) (Nat.ble (k7 v) (Nat.sub (Nat.succ K) t))) (qz p v)
end
noncomputable def y4 (p0 q0:z8)(E Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool := (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => yn (ez l P m (u9 E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => x8 (pos t) l v 0 (λ r=>w5 p0 q0 l m g B K t p H ph r))) (pwr E Z)) (pL (Q.map λ e=>16+(K - t - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma cy (E Q:Y (ℕ × ℕ))(Z K t H d:ℕ) : y4 (look (lz Z) (mz Z) (pL (Q.map λ_=>16)) K) (look1 (lz Z) (mz Z) (pL (Q.map λ_=>16)) K K) E Q Z K t H d = chkSym E Q Z K t H d:=by unfold y4 chkSym;simp only[v8,l6];rfl
noncomputable def ak4 (l m g:Nat)(p q:z8):z8:=λ k t z v=>@Bool.rec (λ_=>Bool) (gi t l (Nat.sub (Nat.succ k) t) v (λ y => @Bool.rec (λ_=>Bool) (mv p l m g k t z v y) true (ju (m8 v) (q (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) (k7 v) z v be))) (g3 (pos t) l (k+1 - t) v) (Nat.ble (k7 v) 1)
lemma rootCachedSym_cut {E Q:Y (ℕ × ℕ)}{Z K t H d:ℕ}{Lq Lp:Y (ℕ × ℕ × ℕ × Y W)}(k:∀ s∈Lq,look1 (lz Z) (mz Z) (pL (Q.map λ_=>16)) K K s.1 s.2.1 s.2.2.1 s.2.2.2=false)(j:∀ s∈Lp,look (lz Z) (mz Z) (pL (Q.map λ_=>16)) K s.1 s.2.1 s.2.2.1 s.2.2.2=false)(h:qv Lq (λ Lq=>qv Lp (λ Lp => (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => yn (ez l P m (u9 E)) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => x8 (pos t) l v 0 (λ r=>w5 (qr (look l m g K) Lp) (qr (look1 l m g K K) Lq) l m g B K t p H d r))) (pwr E Z)) (pL (Q.map λ e=>16+(K - t - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)))=false) : chkSym E Q Z K t H d=false:=by simp only[mq,v8,l6] at h;rw[bk j,bk k] at h;rw[<-cy];unfold y4;simp only[v8,l6];exact h
lemma look1_cut {l m g K n k t z:ℕ}{v:Y W}{Lq Lp:Y (ℕ × ℕ × ℕ × Y W)}(e:∀ s∈Lq,look1 l m g K n s.1 s.2.1 s.2.2.1 s.2.2.2=false)(d:∀ s∈Lp,look l m g K s.1 s.2.1 s.2.2.1 s.2.2.2=false)(h:st l (λ l=>st m (λ m=>st g (λ g=>yn v (λ v=>qv Lq (λ Lq=>qv Lp (λ Lp => ak4 l m g (qr (look l m g K) Lp) (qr (look1 l m g K n) Lq) k t z v))))))=false) : look1 l m g K (n+1) k t z v=false:=by simp only[l6,v8,mq] at h;rw[bk d,bk e] at h;exact h
noncomputable def chkSymGen (W0:List ℕ)(Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool := (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => yn (ez l P m W0) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => x8 (pos t) l v 0 (λ r=>bu l m g B K t p H ph r))) 0) (pL (Q.map λ e=>16+(K - t - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)
lemma gh {Z:ℕ}{Wset:Set ℕ}{Rfn:ℕ->ℕ}(e:{x|Rfn x≠0}=Wset)(h6:RR Rfn)(h5:∀ d a b,Rfn a=0∨Rfn b=0->Al Rfn d a b)(P:ℕ->ℕ)(n:∀ x,P (P x)=x)(h4:∀ d a b,P (op d a b)=op d (P a) (P b))(q6:∀ a,P (a^^^mz Z)=P a^^^mz Z)(hT:P (tz Z)=tz Z)(h2:∀ x∈Wset,P x∈Wset){k t:ℕ}{S:I ℕ}(hS:(S:Set ℕ)⊆Wset)(hl:Live Z0 (mz Z) (tz Z) k t S)(q4:a0 (mz Z) (tz Z) k t (C (mz Z) Wset)) : (∃ S0:I ℕ,(S0:Set ℕ)⊆Wset∧Live Rfn (mz Z) (tz Z) k t S0) ∨ (∃ S0:I ℕ,(S0:Set ℕ)⊆Wset∧∃ k0 d a b S1,k=k0+1 ∧ a∈Wset∧b∈Wset∧op d a b≤ P (op d a b) ∧ Bi Z0 d a b S0 S1∧LiveGt Rfn (op d a b) (mz Z) (tz Z) k0 t S1):=by
 classical
 by_cases h7:∃ S0:I ℕ,(S0:Set ℕ)⊆Wset∧Live Rfn (mz Z) (tz Z) k t S0
 · exact A4 h7
 · right
   have h1:∀ S0:I ℕ,(S0:Set ℕ)⊆Wset ->
     a0 (mz Z) (tz Z) k t (C (mz Z) ({x|Rfn x≠0}∪(S0:Set ℕ))):=by
    intro S0 u;refine q4.mono (g8 ?_);rw[e];exact L7 Set.Subset.rfl u
   have j:∀ x,Rfn x≠0 ↔ x∈Wset:=by intro x;change x∈{y|Rfn y≠0} ↔ x∈Wset;rw[e]
   let Qbi:ℕ->Prop:=λ g =>
    ∃ S0:I ℕ,(S0:Set ℕ)⊆Wset∧∃ k0 d a b S1,k=k0+1 ∧
     a∈Wset∧b∈Wset∧op d a b=g ∧
     Bi Z0 d a b S0 S1∧LiveGt Rfn g (mz Z) (tz Z) k0 t S1
   have h3:∃ g,Qbi g:=by
    have a3:LiveGt Rfn 0 (mz Z) (tz Z) k t S:=hl.toGt0 (q4.mono (g8 hS))
    rcases gu h6 h5 a3 (h1 S hS) with hR|⟨k0,d,a,b,S1,hk,ha,hb,_,v,z⟩
    · exact absurd ⟨S,hS,hR⟩ h7
    · exact⟨op d a b,S,hS,k0,d,a,b,S1,hk,(j a).1 ha,(j b).1 hb,rfl,v,z⟩
   let g:=Nat.find h3;obtain⟨S0,u,k0,d,a,b,S1,hk,h8,h9,a1,v,z⟩:=L5 h3;refine⟨S0,u,k0,d,a,b,S1,hk,h8,h9,?_,v,a1 ▸ z⟩;have q2:Function.Injective P:=λ x y h=>by have:=congrArg P h;rwa[n,n] at this
   have h0:((S0.image P:I ℕ):Set ℕ)⊆Wset:=by intro x hx;simp only[Finset.coe_image,Set.mem_image,F4] at hx;obtain⟨y,hy,rfl⟩:=hx;exact h2 y (u hy)
   have q1:Bi Z0 d (P a) (P b) (S0.image P) (S1.image P):=by
    obtain⟨q8,U,e1,e2,_⟩:=v;refine⟨q2.ne q8,U.image P,?_,?_,fw _ _ _⟩
    · rw[e1,E5,E5]
    · rw[e2,E5,h4]
   have q3:Live Z0 (mz Z) (tz Z) k0 t (S1.image P):=z.toZ0.map_perm P n h4 q6 hT
   have q5:a0 (mz Z) (tz Z) (k0+1) t (C (mz Z) ({x|Rfn x≠0}∪((S0.image P:I ℕ):Set ℕ))):=by rw[<-hk];exact h1 (S0.image P) h0
   obtain⟨d2,x,y,S2,hx,hy,b0,q0,a2⟩ :=
    bw h6 h5 ⟨(j _).2 (h2 a h8),(j _).2 (h2 b h9)⟩ q1 q3 q5
   have a4:Qbi (op d2 x y):=⟨S0.image P,h0,k0,d2,x,y,S2,hk,(j x).1 hx,(j y).1 hy,rfl,q0,a2⟩;have q7:g≤ op d2 x y:=K7 h3 a4;rw[h4];omega
lemma rejectMinimumS2Gen {W0:Y ℕ}{Q:Y (ℕ × ℕ)}{Z L k t:ℕ}{S:I ℕ}(h6:∀ w∈W0,bv (lz Z) (w&&&mz Z))(P:ℕ->ℕ)(v2:∀ x,P (P x)=x)(hop:∀ d a b,P (op d a b)=op d (P a) (P b))(v4:∀ a,P (a^^^mz Z)=P a^^^mz Z)(hT:P (tz Z)=tz Z)(x1:∀ x,(∃ w∈W0,x=w&&&mz Z)->∃ w∈W0,P x=w&&&mz Z)(hp:pOk Z Q=true)(hL:L≤ 15)(hk:k< L)(hI:∀ e∈Q,∀ q u,u≤ t->q< e.2+u->¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) {x|∃ w∈W0,x=w&&&mz e.1}))(x2:(S:Set ℕ)⊆{x|∃ w∈W0,x=w&&&mz Z})(hl:Live Z0 (mz Z) (tz Z) k t S)(c1:a0 (mz Z) (tz Z) k t (C (mz Z) {x|∃ w∈W0,x=w&&&mz Z}))(M:Y (ℕ × ℕ))(q8:∃ p0∈M,Nat.beq p0.2 1=true)(q7:∀ d:J,∀ a,(∃ w∈W0,a=w&&&mz Z)->∀ b,(∃ w∈W0,b=w&&&mz Z)->a≠b->op d a b≤ P (op d a b)->∃ p∈M,hb p.1 (op d a b)=true)(u2:∀ p∈M,chkSymGen W0 Q Z (L - 1) t p.1 p.2=false):False:=by
 let Wset:ℕ->Set ℕ:=λ z=>{x|∃ w∈W0,x=w&&&mz z};let Rfn:ℕ->ℕ:=λ s=>if s∈Wset Z then 3 else 0;simp only[pOk,B1,E8,C8] at hp;obtain⟨⟨c2,c3⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,E0] at h;simp at h
 have y1:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,C0,C2]
 classical
 have q2:∀ e∈Q,mz e.1&&&mz Z=mz e.1∧tz e.1≠0∧tz e.1≠mz e.1:=by intro e he;obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨A3 a,nb b,nb c⟩
 have h9:(PZ Q).length=Q.length:=by simp[PZ]
 have h8:∀ j< (PZ Q).length,(PZ Q).getD j 0=mz (Q.getD j (0,L - 1)).1∧Q.getD j (0,L - 1)∈Q:=by intro j hj;rw[h9] at hj;simp[PZ,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]
 have X:Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map λ_=>16)) (tz Z):=by
  refine⟨λ i hi=>x3 Z i hi,λ j hj=>?_,?_⟩
  · obtain⟨e1,e2⟩:=h8 j hj;have h3:=q2 _ e2;rw[e1,ap h3.1];exact h3
  · rw[wj,G5,h9];refine j0 λ j hj=>?_;rw[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj];rfl
 have q6:∀ (S0:I ℕ) (hS0:(S0:Set ℕ)⊆Wset Z) (q1:Live Z0 (mz Z) (tz Z) k t S0),
   ∃ v:Y W,StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - t - e.2)) - dp v) v S0 ∧
    (∀ w∈v,w.r=Rfn w.s)∧m8 v=0 ∧
    ∀ p∈M,an (lz Z) (mz Z) (pL (Q.map λ_=>16)) (L - 1) p.1 p.2 (L - 1) t
     (pL (Q.map λ e=>16+(L - 1 - t - e.2)) - dp v) v=false:=by
  intro S0 hS0 q1;have hm:Min Z0 (mz Z) (tz Z) k t S0:=⟨q1,c1.mono (g8 hS0)⟩;obtain⟨a1,a2,a3⟩:=iu (lz Z) (PZ Q) (mz Z) W0
  have u0:∀ y∈S0,y&&&mz Z=y:=λ y hy=>by
   obtain⟨u,_,rfl⟩:=hS0 hy;rw[C0,C2]
  obtain⟨w2,x0⟩:=hm.proper y1 (nb c2) (nb c3) u0;set v:=(ez (lz Z) (PZ Q) (mz Z) W0).filter (λ w=>decide (w.s∈S0)) with hv;have n:v.Sublist (ez (lz Z) (PZ Q) (mz Z) W0):=F5
  have z2:(v.map W.s).Nodup:=by rw[List.Nodup,F6];exact(a1.sublist n).imp λ h=>Nat.ne_of_gt h
  have h5:aq v S0:=by
   refine⟨z2,K0 λ x=>?_⟩;rw[G1,B2];constructor
   · rintro ⟨w,hw,rfl⟩;rw[hv,D6] at hw;simpa using hw.2
   · intro hx;obtain⟨w,hw,rfl⟩:=hS0 hx;obtain⟨w',hw',e⟩:=a3 w hw (λ e=>w2 (e ▸ hx)) (λ e=>x0 (e ▸ hx));exact⟨w',by rw[hv,D6];exact⟨hw',by simpa[e] using hx⟩,e⟩
  have q3:∀ w∈v,WOk (PZ Q) w:=λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (n.subset hw);exact tv _ _ _
  have h1:∀ w∈v,w.r=Rfn w.s:=λ w hw=>by
   obtain⟨x,hx,rfl⟩:=a2 w (n.subset hw);have c0:x&&&mz Z∈Wset Z:=⟨x,hx,rfl⟩;simp only[yp,tu,Rfn,if_pos c0]
  have b1:∀ w∈v,bv (lz Z) w.s:=λ w hw=>by
   obtain⟨x,hx,rfl⟩:=a2 w (n.subset hw);exact h6 x hx
  have g1:∀ w∈v,SpOk (lz Z) w:=λ w hw=>by
   obtain⟨x,_,rfl⟩:=a2 w (n.subset hw);exact jq _ _ _
  have z3:∀ e∈Q,∀ q u,u≤ t->q< e.2+u->¬ Steps (mz e.1) (tz Z&&&mz e.1) q u (C (mz e.1) (Im (mz e.1) S0)):=by intro e he q u hu hq hs;have h3:=(q2 e he).1;rw[ap h3] at hs;refine hI e he q u hu hq (hs.widen (g8 ?_));rintro y ⟨a,ha,rfl⟩;obtain⟨w,hw,rfl⟩:=hS0 ha;exact⟨w,hw,by dsimp only;rw[C0,G4 (mz Z),h3]⟩
  have u3:Cl (PZ Q) (tz Z) (L - 1) t (λ j=>L - 1 - t - (Q.getD j (0,L - 1 - t)).2) S0:=by
   intro j hj q u hu hq;obtain⟨e1,e2⟩:=h8 j hj;have w0:j< Q.length:=by simpa[PZ] using hj
   have w1:Q.getD j (0,L - 1 - t)=Q.getD j (0,L - 1):=by simp[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem w0]
   change q+(L - 1 - t - (Q.getD j (0,L - 1 - t)).2)+t< L - 1+u at hq;rw[w1] at hq;rw[e1];exact z3 _ e2 q u hu (by omega)
  have b2:=az X h5 q3 u3 hm (by omega)
  have h7:StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map λ e=>16+(L - 1 - t - e.2)) - dp v) v S0:=by
   refine⟨h5,q3,b1,g1,_,λ j _=>by omega,u3,?_⟩
   rw[nt q3,ak8,ak];intro j hj;have:=b2 j hj;omega
  have u4:∀ i,(lz Z).testBit i=true->(0:ℕ).testBit i=true∨(cov (pos t) (lz Z) v).testBit i=true:=by intro i hli;right;rw[m9];obtain⟨⟨m1,m2,t1,t2⟩,_⟩:=x3 Z i hli;obtain⟨w,hw,hs⟩:=q1.cov m1 m2 t1 t2;obtain⟨w',hw',rfl⟩:=h5.mem.1 hw;exact⟨w',hw',by rw[c8,hli,w4,hs];rfl⟩
  have hsz:=hm.size.1;have z1:=h5.card;have u1:Nat.ble (k7 v) (Nat.sub (Nat.succ (L - 1)) t)=true:=B8 (by rw[p9];change v.length≤ L - 1+1 - t;omega);have v1:qz 0 v=true:=mx (A4 rfl);refine⟨v,h7,h1,dy λ w hw=>by obtain⟨x,_,rfl⟩:=a2 w (n.subset hw);simp[yp,tu],λ p c4=>?_⟩
  have h2:=u2 p c4;simp only[chkSymGen,v8,l6] at h2;have h3:=z9 (by simp) h2 v n u4;simp only[bu,bR,v1,u1,B4] at h3;exact k3 X (f:=λ z r=>an (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (λ h=>rfl) h7 hm (by omega) h3
 have h0:{x|Rfn x≠0}=Wset Z:=by ext x;simp[Rfn]
 have b0:RR Rfn:=by
  intro d a b ha hb h
  have h3:∀ x,Rfn x≠0->Rfn x=3:=by intro x hx;simp only[Rfn] at hx⊢;split_ifs at hx⊢ with hm;rfl;simp at hx
  unfold Al at h;rw[h3 a ha,h3 b hb] at h;cases d<;>simp at h
 have a4:∀ d a b,Rfn a=0∨Rfn b=0->Al Rfn d a b:=by intro d a b h;unfold Al;rcases h with h|h<;>rw[h]<;>cases d<;>simp
 have h4:∀ x,Rfn x≠2:=λ x=>by simp only[Rfn];split_ifs<;>omega
 have q4:∀ S0:I ℕ,(S0:Set ℕ)⊆Wset Z ->
   a0 (mz Z) (tz Z) k t (C (mz Z) ({x|Rfn x≠0}∪(S0:Set ℕ))):=by
  intro S0 hS0;refine c1.mono (g8 ?_);rw[h0];exact L7 Set.Subset.rfl hS0
 rcases gh h0 b0 a4 P v2 hop v4 hT x1 x2 hl c1 with ⟨S0,hS0,hlR⟩|⟨S0,hS0,k0,d,a,b,S1,hk0,haW,hbW,b2,hbi,hl1⟩
 · obtain⟨v,h7,h1,_,q0⟩:=q6 S0 hS0 hlR.toZ0;obtain⟨p0,c2,c3⟩:=q8;have v3:p0.2=1:=A3 c3;have q5:=q0 p0 c2;rw[v3] at q5;exact z5 X b0 a4 h4 q5 h7 h1 (by omega) hlR (q4 S0 hS0)
 · have q1:Live Z0 (mz Z) (tz Z) k t S0:=by
    subst hk0;obtain⟨y2,U,rfl,rfl,z0⟩:=hbi;exact .bi y2 z0 hl1.toZ0
   obtain⟨v,h7,h1,b3,q0⟩:=q6 S0 hS0 q1;obtain⟨p,c4,hpb⟩:=q7 d a haW b hbW hbi.1 b2;have g2:∀ x,x∈Wset Z->Rfn x≠0:=by intro x hx;change x∈{y|Rfn y≠0};rw[h0];exact hx
   subst hk0;exact z4 X b0 a4 h4 (q0 p c4) hpb h7 h1 b3 (by omega) (g2 a haW) (g2 b hbW) hbi hl1 (q4 S0 hS0)
lemma rootCachedSymGen_cut {W0:Y ℕ}{Q:Y (ℕ × ℕ)}{Z K t H d:ℕ}{Lq Lp:Y (ℕ × ℕ × ℕ × Y W)}(k:∀ s∈Lq,look1 (lz Z) (mz Z) (pL (Q.map λ_=>16)) K K s.1 s.2.1 s.2.2.1 s.2.2.2=false)(j:∀ s∈Lp,look (lz Z) (mz Z) (pL (Q.map λ_=>16)) K s.1 s.2.1 s.2.2.1 s.2.2.2=false)(h:qv Lq (λ Lq=>qv Lp (λ Lp => (λ l=>(λ m=>(λ P=>(λ g=>(λ B=>(λ p => yn (ez l P m W0) (λ v=>st l λ l=>st m λ m=>st g λ g=>st B λ B=>st p λ p => x8 (pos t) l v 0 (λ r=>w5 (qr (look l m g K) Lp) (qr (look1 l m g K K) Lq) l m g B K t p H d r))) 0) (pL (Q.map λ e=>16+(K - t - e.2)))) (pL (Q.map λ_=>16))) (PZ Q)) (mz Z)) (lz Z)))=false) : chkSymGen W0 Q Z K t H d=false:=by simp only[mq,v8,l6] at h;rw[bk j,bk k] at h;unfold chkSymGen;simp only[v8,l6];exact h
end BinarySearch
lemma Steps.signCount {m T q u S}(h:Steps m T q u S):u≤ q:=by induction h<;>omega
noncomputable def chk (E Q:List (ℕ × ℕ))(Z K t H ph:ℕ):Bool := BinarySearch.chk E (Q.map λ e=>(e.1,e.2 - t)) Z K t H ph
lemma af4 (Z:ℕ)(Q:Y (ℕ × ℕ))(t:ℕ):pOk Z (Q.map λ e=>(e.1,e.2 - t))=pOk Z Q:=by simp only[pOk,List.all_map];rfl
theorem imp_of_live {E Q:Y (ℕ × ℕ)}{Z L k t:ℕ}{S:I ℕ}(hE:E=[]∨∃ e∈six,E=[e]∧Imp [] Z L)(hp:pOk Z Q=true)(hL:L≤ 15)(hI:∀ e∈Q,Imp E e.1 e.2)(hk:k< L)(hS:(S:Set ℕ)⊆C (mz Z) (WZ E Z))(hl:Live Z0 (mz Z) (tz Z) k t S)(z:∀ q< k,¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)))(hb:(∃ e∈Q,L≤ e.2)∨∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk E Q Z (L - 1) t p.1 p.2=false):False:=by
 rcases hE with rfl|⟨e0,he0,_⟩
 swap
 · simp[six] at he0
 have h4:=hp;simp only[pOk,B1,E8,C8] at hp;obtain⟨⟨h5,h6⟩,hp2⟩:=hp;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,E0] at h;simp at h
 have hT:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,C0,C2]
 classical
 have h2:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ [] Z):=by
  rintro x (hx|hx)
  · exact hS hx
  · exact A5 hx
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
    obtain⟨⟨a,b⟩,c⟩:=hp2 e he;exact⟨A3 a,nb b,nb c⟩
   have h7:=hm.size.2;obtain⟨q',hq',hs'⟩:=hm.const d.1 (by rw[ap d.1];exact d.2.1) (by rw[ap d.1];exact d.2.2);rw[ap d.1] at hs';exact hI e he q' (by omega) (hs'.mono le_rfl (g8 (yu d.1 v)))
 · have n:∀ p∈M,BinarySearch.chk [] (Q.map λ e=>(e.1,e.2 - t)) Z (L - 1) t p.1 p.2=false:=hchk;refine BinarySearch.rejectMinimumS (by rw[af4];exact h4) hL hk ?_ v hl j M hMf n;intro e' he' q u hu hq hs;obtain⟨e,he,rfl⟩:=B2.1 he';have h8:=hs.signCount;exact hI e he q (by simp only at hq;omega) hs.sol
theorem imp_of {E Q:Y (ℕ × ℕ)}{Z L:ℕ}(n:E=[]∨∃ e∈six,E=[e]∧Imp [] Z L)(z:pOk Z Q=true)(v:L≤ 15)(u:∀ e∈Q,Imp E e.1 e.2)(hb:(∃ e∈Q,L≤ e.2)∨∀ t< L,∃ M:Y (ℕ × ℕ),mFull M=true∧∀ p∈M,chk E Q Z (L - 1) t p.1 p.2=false):Imp E Z L:=by
 intro q hq hsol
 classical
 have d:∃ q,Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)):=⟨q,hsol⟩;have h0:Nat.find d< L:=lt_of_le_of_lt (K7 d hsol) hq;obtain⟨k,hk,t,S,hS,hl⟩:=(L5 d).live;have j:k=Nat.find d:=le_antisymm hk (K7 d (hl.sol.mono le_rfl hS))
 have hm:Min Z0 (mz Z) (tz Z) k t S :=⟨hl,(a0.of_sol λ q' hq'=>Nat.find_min d (by omega)).mono (by rintro x (hx|hx);exact hS hx;exact A5 hx)⟩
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
   cases d<;>simp only[op,L0,H7,B3,B4,B6,A2,C6]
   · cases hm:m.testBit i
     · rw[hm,H0] at e1 e2;rw[<-e1,<-e2];rfl
     · cases a.testBit i<;>cases b.testBit i<;>rfl
   · cases hm:m.testBit i
     · rw[hm,H0] at e1 e2;rw[<-e1,<-e2];rfl
     · cases a.testBit i<;>cases b.testBit i<;>rfl
  have n:∀ x∈insert (op d a b) S0,x&&&m=x:=by
   intro x hx;rcases hx with rfl|hx
   · apply A7;intro i;have e1:=congrArg (λ x=>x.testBit i) j;have e2:=congrArg (λ x=>x.testBit i) k;simp only[A2] at e1 e2
     cases hm:m.testBit i
     · rw[hm,H0] at e1 e2;cases d<;>simp[op,<-e1,<-e2,hm]
     · simp[hm]
   · exact hS x hx
  have e:=ih hu n hT;refine .bi (d:=!d) ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ (e.widen ?_);rintro _ ⟨y,hy,rfl⟩
  rcases hy with rfl|hy
  · exact A4 t
  · exact A5 ⟨y,hy,rfl⟩
lemma dw {W0:Y ℕ}{z L:ℕ}(v:∀ w∈W0,∃ u∈rawP,(w&&&mz z)^^^mz z=u&&&mz z)(h:Imp [] z L) : ∀ q u,u≤ 0->q< (L - 1)+u->¬ Steps (mz z) (tz z) q u (C (mz z) {x|∃ w∈W0,x=w&&&mz z}):=by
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
  · obtain⟨u0,e,t⟩:=v w hw;exact A4 ⟨u0,by simp[u9,e],t⟩
  · simp at hx;rcases hx with rfl|rfl
    · exact A5 (A5 (by simp))
    · exact A5 (A4 (by simp)))
 have d:∀ {q':ℕ} {S':Set ℕ},Sol Z0 (mz z) (tz z^^^mz z) q' S'->Sol Z0 (mz z) (tz z) (q'+1) S':=by
  intro q' S' hs
  induction hs with
  | done hmem=>exact .un hmem (.done (by simp[Nat.xor_assoc,K9]))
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
      · rw[hm,H0] at e1;simp[B6,A2,<-e1,hm]
      · simp[hm]
    · exact hS x hx
   refine .un (a:=a^^^mz Z) ⟨a,ha,rfl⟩ ((ih k).mono le_rfl ?_);rintro _ ⟨y,hy,rfl⟩
   rcases hy with rfl|hy
   · exact A4 rfl
   · exact A5 ⟨y,hy,rfl⟩
  | @bi q0 S0 d a b ha hb _ _ ih =>
   intro hS;have t:=hS a ha;have v:=hS b hb
   have z:op d a b^^^mz Z=op (!d) (a^^^mz Z) (b^^^mz Z):=by
    apply A7;intro i;have e1:=congrArg (λ x=>x.testBit i) t;have e2:=congrArg (λ x=>x.testBit i) v;simp only[A2] at e1 e2
    cases d<;>simp only[op,L0,H7,B3,B4,B6,A2,C6]
    · cases hm:(mz Z).testBit i
      · rw[hm,H0] at e1 e2;rw[<-e1,<-e2];rfl
      · cases a.testBit i<;>cases b.testBit i<;>rfl
    · cases hm:(mz Z).testBit i
      · rw[hm,H0] at e1 e2;rw[<-e1,<-e2];rfl
      · cases a.testBit i<;>cases b.testBit i<;>rfl
   have k:∀ x∈insert (op d a b) S0,x&&&mz Z=x:=by
    intro x hx;rcases hx with rfl|hx
    · apply A7;intro i;have e1:=congrArg (λ x=>x.testBit i) t;have e2:=congrArg (λ x=>x.testBit i) v;simp only[A2] at e1 e2
      cases hm:(mz Z).testBit i
      · rw[hm,H0] at e1 e2;cases d<;>simp[op,<-e1,<-e2,hm]
      · simp[hm]
    · exact hS x hx
   refine .bi (d:=!d) ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ (fw _ _ _) ((ih k).mono le_rfl ?_);rintro _ ⟨y,hy,rfl⟩
   rcases hy with rfl|hy
   · exact A4 z
   · exact A5 ⟨y,hy,rfl⟩
 have h1:Sol Z0 (mz Z) (tz Z^^^mz Z) j (C (mz Z) (WZ [] Z)):=(h hsol n).mono le_rfl (by
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with ⟨w,hw,rfl⟩|hx
  · obtain⟨u0,h3,h0⟩:=hW w hw;exact A4 ⟨u0,by simp[u9,h3],h0⟩
  · simp at hx;rcases hx with rfl|rfl
    · exact A5 (A5 (by simp))
    · exact A5 (A4 (by simp)))
 have e:∀ {q':ℕ} {S':Set ℕ},Sol Z0 (mz Z) (tz Z^^^mz Z) q' S'->Sol Z0 (mz Z) (tz Z) (q'+1) S':=by
  intro q' S' hs
  induction hs with
  | done hmem=>exact .un hmem (.done (by simp[Nat.xor_assoc,K9]))
  | un ha _ ih=>exact .un ha ih
  | bi ha hb hal _ ih=>exact .bi ha hb hal ih
 exact h2 (j+1) (by omega) (e h1)
def FF : ℕ:=2 ^ MM - 1
lemma ffull : mFull [(FF,1)]=true:=by decide +kernel
noncomputable def okT (E Q:List (ℕ × ℕ))(Z L:ℕ)(ts:List ℕ):Bool:=ts.all (λ t=>!chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q:List (ℕ × ℕ))(e:ℕ × ℕ):Bool:=pOk e.1 Q&&Nat.ble e.2 15&&(Q.any (λ x=>Nat.ble e.2 x.2)||okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q:Y (ℕ × ℕ)}{e:ℕ × ℕ}(d:E=[]∨∃ e'∈six,E=[e']∧Imp [] e.1 e.2)(h:okE E Q e=true)(j:∀ e'∈Q,Imp E e'.1 e'.2):Imp E e.1 e.2:=by
 simp only[okE,okT,B1,F8,F9,C8,K3,E8] at h
 refine imp_of d h.1.1 (G3 h.1.2) j (h.2.imp (λ⟨x,hx,hx2⟩=>⟨x,hx,G3 hx2⟩) λ h t ht =>
  ⟨[(FF,1)],ffull,λ p hp=>?_⟩)
 simp only[B9] at hp;subst hp;exact h t ht
def pr (T:List (ℕ × ℕ))(Z:ℕ):List (ℕ × ℕ):=T.filter (λ e=>Nat.beq (Nat.land Z e.1) Z&&!Nat.beq Z e.1)
lemma okAll {T U:Y (ℕ × ℕ)}(h:U.all (λ e=>okE [] (pr T e.1) e)=true)(d:∀ e∈T,Imp [] e.1 e.2):∀ e∈U,Imp [] e.1 e.2:=λ e he=>imp_okE
 (A4 rfl) (C8.1 h e he) (λ e' h'=>d e' (A9 h'))
lemma apI {E A B:Y (ℕ × ℕ)}(d:∀ e∈A,Imp E e.1 e.2)(hb:∀ e∈B,Imp E e.1 e.2):∀ e∈A++B,Imp E e.1 e.2:=λ e he =>
 (C3.1 he).elim (d e) (hb e)
def cut0 : List (ℕ × ℕ):=[]
lemma bounds0 : ∀ e∈cut0,Imp [] e.1 e.2:=by simp[cut0]
def ck : List (ℕ × ℕ):=[(12304,7),(296,6),(584,6),(2088,6),(2120,6),(4616,6),(4672,6),(6208,6),(8456,6),(8480,6),(10272,6),(12296,6),(14336,6),(4624,5),(5136,5),(8464,5),(9232,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iz : ck.all (λ e=>okE [] (pr cut0 e.1) e)=true:=by decide +kernel
lemma fy : ∀ e∈ck,Imp [] e.1 e.2:=okAll iz bounds0
def cut1:=(ck)++cut0
lemma bounds1 : ∀ e∈cut1,Imp [] e.1 e.2:=apI (fy) bounds0
def cl : List (ℕ × ℕ):=[(4160,9),(8224,9),(130,8),(132,8),(136,8),(144,8),(160,8),(192,8),(320,8),(544,8),(4104,8),(8200,8),(4112,8),(8208,8),(12288,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ja : cl.all (λ e=>okE [] (pr cut1 e.1) e)=true:=by decide +kernel
lemma ga : ∀ e∈cl,Imp [] e.1 e.2:=okAll ja bounds1
def cut2:=(cl)++cut1
lemma bounds2 : ∀ e∈cut2,Imp [] e.1 e.2:=apI (ga) bounds1
def cm : List (ℕ × ℕ):=[(8,11),(32,11),(64,11),(16,10),(128,10),(1024,8),(2048,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jb : cm.all (λ e=>okE [] (pr cut2 e.1) e)=true:=by decide +kernel
lemma gb : ∀ e∈cm,Imp [] e.1 e.2:=okAll jb bounds2
def cut3:=(cm)++cut2
lemma bounds3 : ∀ e∈cut3,Imp [] e.1 e.2:=apI (gb) bounds2
def a5 (t:ℕ)(g:ℕ × ℕ):Prop := ∀ q u,u≤ t->q< g.2+u->¬ Steps (mz g.1) (tz g.1) q u (C (mz g.1) (WZ [] g.1))
lemma b5 {z h t:ℕ}(d:Imp [] z h):a5 t (z,h-t):=by intro q u hu hq st;change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at st;change q< h-t+u at hq;have e:=st.signCount;obtain⟨k,v,S,hk,_,_,hS,hl⟩:=st.liveCount;exact d k (by omega) (hl.sol.mono le_rfl hS)
lemma xa {z b t:ℕ}(ht:1≤ t)(h0:tz z≠0)(h1:tz z≠mz z)(hb:a5 t (z,b))(d:a5 (t - 1) (z,b+1))(no:∀ S:I ℕ,(S:Set ℕ)⊆WZ [] z->Live Z0 (mz z) (tz z) (b+t) t S->False) : a5 t (z,b+1):=by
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
         have hm:Min Z0 (mz z) (tz z) (b+t) t S :=⟨hl,h3.mono (by rintro x (hx|hx);exact hS hx;exact A5 hx)⟩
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
noncomputable def f6 (t:ℕ)(cur:List (ℕ × ℕ))(e:ℕ × ℕ):Bool := let Q:=pr cur e.1; pOk e.1 Q&&(e.2+t+1≤ 15)&&!BinarySearch.chk [] Q e.1 (e.2+t) t FF 1
lemma iw {t:ℕ}{k:Y (ℕ × ℕ)}{e:ℕ × ℕ}(ht:1≤ t)(hb:a5 t e)(j:a5 (t - 1) (e.1,e.2+1))(n:∀ x∈k,a5 t x)(d:f6 t k e=true):a5 t (e.1,e.2+1):=by
 rcases e with ⟨z,b⟩
 let Q:=pr k z;change pOk z Q&&decide (b+t+1≤ 15)&&!BinarySearch.chk [] Q z (b+t) t FF 1=true at d;simp only[B1,G9,E8] at d;obtain⟨⟨hp,u⟩,chk⟩:=d;have pn:=hp;simp only[pOk,B1,E8,C8] at pn;obtain⟨⟨p0,p1⟩,_⟩:=pn;have nb:∀ {x y:ℕ},Nat.beq x y=false->x≠y:=λ h e=>by rw[e,E0] at h;simp at h
 apply xa ht (nb p0) (nb p1) hb j;intro S sw hl
 have h0:a0 (mz z) (tz z) (b+t) t (C (mz z) (WZ [] z)):=by
  intro q' u' hu1 hq1 hqt hs'
  by_cases v:u'≤ t - 1
  · exact j q' u' v (by omega) hs'
  · have:u'=t:=by omega
    subst u';exact hb q' t le_rfl hq1 hs'
 refine BinarySearch.rejectMinimumS (Q:=Q) (L:=b+t+1) hp u (by omega) ?_ sw hl h0 [(FF,1)] ffull ?_
 · intro x hx;exact n x (A9 hx)
 · intro p hp;simp only[B9] at hp;subst p;simpa using chk
lemma k5 {t:ℕ}{k d:Y (ℕ × ℕ)}(u:1≤ t)(hb:∀ e∈d,a5 t e)(j:∀ e∈d,a5 (t - 1) (e.1,e.2+1))(n:∀ x∈k,a5 t x)(h:d.all (f6 t k)=true) : ∀ e∈d.map (λ x=>(x.1,x.2+1)),a5 t e:=by intro e he;obtain⟨x,hx,rfl⟩:=B2.1 he;exact iw u (hb x hx) (j x hx) n (C8.1 h x hx)
lemma f5 {t:ℕ}{a b:Y (ℕ × ℕ)}(d:∀ e∈a,a5 t e)(h:∀ e∈b,a5 t e) : ∀ e∈a++b,a5 t e :=
 λ e he=>(C3.1 he).elim (d e) (h e)
lemma i7 {t:ℕ}{sub j:Y (ℕ × ℕ)}(h:∀ e∈j,a5 t e)(d:sub.all (λ e=>j.any (λ x=>Nat.beq x.1 e.1&&Nat.beq x.2 e.2))=true) : ∀ e∈sub,a5 t e:=by intro e he;have h1:=C8.1 d e he;rw[F9] at h1;obtain⟨x,hx,h2⟩:=h1;simp only[B1] at h2;have e1:x.1=e.1:=A3 h2.1;have e2:x.2=e.2:=A3 h2.2;have:x=e:=Prod.ext e1 e2;exact this ▸ h x hx
lemma j5 {t:ℕ}{sub j:Y (ℕ × ℕ)}(h:∀ e∈j,a5 t e)(d:sub.all (λ e=>j.any (λ x=>Nat.beq x.1 e.1&&Nat.ble (e.2+1) x.2))=true) : ∀ e∈sub,a5 t (e.1,e.2+1):=by intro e he;have h1:=C8.1 d e he;rw[F9] at h1;obtain⟨x,hx,h2⟩:=h1;simp only[B1] at h2;have e1:x.1=e.1:=A3 h2.1;have e2:e.2+1≤ x.2:=G3 h2.2;intro q u hu hq st;exact h x hx q u hu (by change q< x.2+u;change q< e.2+1+u at hq;omega) (by rwa[e1])
def Jh0 : ℕ:=0x4200082008400a0000020021000000084004400540540400000003012
def j8 : PT:=(.node (.node (.node (.node (.node (.node (.leaf 0x3e0780d81a03a0700c81802e0580981202a0500881001e0380580a01a0300480800e0180180200a01000800) (.leaf 0xbe1782d85a0ba1702c8580ae158298520aa1502885009e1382584a09a1302484808e1182184208a11020840)) (.node (.leaf 0x7e0f81d83a07a0f01c83806e0d81983206a0d01883005e0b81582a05a0b01482804e0981182204a09010820) (.leaf 0xfe1f83d87a0fa1f03c8780ee1d8398720ea1d0388700de1b83586a0da1b0348680ce198318620ca19030860))) (.node (.node (.leaf 0x1382684e89f1402784c89812e2404788e1262304889612a25046892116228448871102184288410620040882) (.leaf 0x17e3dc5e8f11762dc5b0b81742e45a8b41662c8588ac1562a8548b015e2b8568a814e298528a31482885089b)) (.node (.leaf 0x22a3788790e21a41c8310521842c85109210410818d0202338891111963fc7f0fd18e3ec7d0f91863d47a0f3) (.leaf 0x194324640fc18c314620f817c3d8610c11803c85e0f0242480769242463a88f0e82324607291c2363888b114)))) (.node (.node (.node (.leaf 0x23e3a48e8e41c6468738e622e3846f8e0226334661101ba3706d8d71ac3546a0d31b43646c0d21a240867900) (.leaf 0x2845049e93c2764e89c93826e4d8991312604d49a13325e4b89692a2564b09492824c49c928ec1d6488778ee)) (.node (.leaf 0x2d25b8b696c2d059cac9582ae54ca91542ac554a895029e534a714c29051ca314b294524a29442864fc9f140) (.leaf 0x2fe5e8bc9782f65f8be97c2ee5d0ba9762e6594b21632c4578ae95c2c2580af95b2b4598b91712e05bcb596a))) (.node (.node (.leaf 0x33e6a4d51a834e690d29a3344698d09a0326638c698c31e648c8990316618c298430e628c4988306600c0982) (.leaf 0x3666b8d91b13606bcd69ac36e704e11c037e6f4de1bb3746f8dc9b8356674cf19c336658cc99a33065cca994)) (.node (.leaf 0x3b6768ee9e03be778ec9d63ae760ea9d13a0748ea1d339e728e49c8396738e69cc38e710e29c63866d4db1b4) (.leaf 0x414824fe9f93f07e8fe1fb3ee7ccf91f43ec7d4f89ec3d67a8f69f03de7b8f49e33c8788f29e73d0798f09dc))))) (.node (.node (.node (.node (.leaf 0x43e8790ea1c4368690ca1442a8590ba1842681903a0540880101a024027fcff2084228490820f41a83105a0e) (.leaf 0x4808f91ea3b4788e91ca374708d91a2354668c91823145e8b91622d4568a91422944e8991222544688910221)) (.node (.leaf 0x4be9792ea5c4b69652d2584ac95d2aa544a494d28a5049e93926a4b49892924a4848e91121a4648a90920a3f) (.leaf 0x53ea793ea7c4f29e13da7a4ee9d93aa744e29c139a724de9b936a6c4d29a135a6a4ce99932a644c298131a62))) (.node (.node (.leaf 0x4fe9f95eabc572ae15daba56ead95aab4562ac159ab255eab956aac552aa155aaa54ea9952aa4542a8151aa2) (.leaf 0x57eaf94ea9c532a614da9a52ea594aa94522a4149a9251ea3946a8c512a2145a8a50ea1942a84502a0141a82)) (.node (.leaf 0x5beb816eadc5b2b616dada5aeb596aad45a2b4169ad259eb3966acc592b2165aca58eb1962ac4582b0161ac2) (.leaf 0x5febe57d2f85f6bf57f2fc5eebd97aaee5dabb178aea5debd179af25d6bc174ae85ceb95732e45c6b8970ade)))) (.node (.node (.node (.leaf 0x6a4d458eb55636d3d8cb15628c598c317626c4988b1061ec2984b0860ec3986b0c616c1982b04606c0581300) (.leaf 0x6e8dc9b9b3c6dadb1b5b656c8d8db53696d0d9db33626c2cb9afb2c6e0dbd94b5d6b8d6d92b596b0d5d90b53)) (.node (.leaf 0x65ad799432764cd6992323644d598e354640c7d8f350634d39bfb7e696e09c0b486f8d19bbb76686de9bcb40) (.leaf 0x69ad31beb476f6d09a0b7868ad11bab3f67acf9b8b2b654db99db3a672cd59a333664cc59c33766ccc197b60))) (.node (.node (.leaf 0x738e79d039f736e69ccb9872ee59cab94720e3dc7393724e45c6b8c716e21c4b8a70ee19c2385706d29a4b80) (.leaf 0x792f21e3bcc796f29e33c576eed9dabb1760ec9da3b375eeb9d6bab758ea9d33a5748ea5d43a7746e89d0b9d)) (.node (.leaf 0x7bef81eebd87aef59ecbdc7b6f69eabd27a6f51e8bc3784f05e03bc776ee9dfbbe77aee5dc3c47a0f3de73cd) (.leaf 0x7e6fc9fec0781101a02c02807006004047feff9f8bec7d6fa9f6bf07defb9f4be47c6f89f2be87cef99f0bde)))))) (.node (.node (.node (.node (.node (.leaf 0x82904a08c0c82103e0740d81702a0ac1f84107a0ec1b8350660c41c82f05a04bfb7f8fe9fcbf47eefe1fb3f5) (.leaf 0x87f0ea1cc388770fa1ec3c86f0d21ac368670be174308650c616c2884f09a14c2c8570aa12c2284709210c13)) (.node (.leaf 0x8d31b2344678b715e2b4588b51662ac518a114a2a45389f12a24c4889713a26c4c88f1062144088711623444) (.leaf 0x8fd1fe3ec7c8f71ea3cc788ef1ca39c748eb1da38c648cb18e3145e8c31822fc5d8b919a37c708dd1b635c6a))) (.node (.node (.leaf 0x93f2764f49c9372664d49892f2564b49492524e48c9091d23e46c8c91522e44c8890d21e42c8490520e40c80) (.leaf 0x9772ea5ccb79712da5a4b59672ca584b195f2ba56cac9572a6554a894f29a52ca294329251ca0)) (.node (.leaf 0x0) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf 0x0)))))))
def g4 : ℕ->ℕ|0=>0|1=>2|2=>1|3=>3|4=>4|5=>6|6=>5|i=>i
def u6 (x:ℕ):ℕ:=n0 j8 x
set_option maxRecDepth 16000 in
lemma xz : me j8 (2*NN)=true:=by decide +kernel
set_option maxRecDepth 16000 in
lemma ur : gj j8 (2*NN)=true:=by decide +kernel
set_option maxRecDepth 16000 in
lemma ya : st (mz 0) (λ m0=>ch j8 m0 m0 (2*NN))=true:=by decide +kernel
set_option maxRecDepth 16000 in
lemma yb : st (tz 0) (λ t0=>ch j8 t0 t0 (2*NN))=true:=by decide +kernel
set_option maxRecDepth 16000 in
lemma us : st (mz 0) (λ m0=>([0,1,3,4,5]:List ℕ).all (λ i=>st (rawP.getD i 0&&&m0) (λ x=>st (rawP.getD (g4 i) 0&&&m0) (λ y=>ch j8 x y (2*NN)))))=true:=by decide +kernel
lemma aa9 : mz 0< 2 ^ (2*NN):=by decide +kernel
lemma ac5 : tz 0< 2 ^ (2*NN):=by decide +kernel
lemma af5 : st (mz 0) (λ m0=>(List.range 7).all (λ i=>decide ((rawP.getD i 0&&&m0)< 2 ^ (2*NN))))=true:=by decide +kernel
lemma r6 (x:ℕ):u6 (u6 x)=x:=by
 have h1:∀ k< 2*NN,i0 j8 k< 2*NN:=λ k hk=>by simp only[i0,hk,J0];exact kw j8 (2*NN) xz k hk
 have h2:∀ k< 2*NN,i0 j8 (i0 j8 k)=k:=λ k hk=>by
  have d:=h1 k hk;simp only[i0,hk,J0] at d⊢;simp only[d,J0];exact ix j8 (2*NN) ur k hk
 exact rq j8 h1 h2 x
lemma v0 (d:J)(a b:ℕ):u6 (op d a b)=op d (u6 a) (u6 b):=ug j8 d a b
lemma af9 : u6 (mz 0)=mz 0 :=
 s5 j8 aa9 aa9 (λ k hk=>by simp only[i0,hk,J0];exact bj j8 (mz 0) (mz 0) (2*NN) (by have h:=ya;simp only[l6] at h;exact h) k hk)
lemma t8 (a:ℕ):u6 (a^^^mz 0)=u6 a^^^mz 0:=rs j8 af9 a
lemma am : u6 (tz 0)=tz 0 :=
 s5 j8 ac5 ac5 (λ k hk=>by simp only[i0,hk,J0];exact bj j8 (tz 0) (tz 0) (2*NN) (by have h:=yb;simp only[l6] at h;exact h) k hk)
lemma dr {i:ℕ}(hi:i< 7):u6 (rawP.getD i 0&&&mz 0)=rawP.getD (g4 i) 0&&&mz 0:=by
 have n:(List.range 7).all (λ i=>decide ((rawP.getD i 0&&&mz 0)< 2 ^ (2*NN)))=true:=by have h:=af5;simp only[l6] at h;exact h
 have d:∀ j∈([0,1,3,4,5]:Y ℕ),u6 (rawP.getD j 0&&&mz 0)=rawP.getD (g4 j) 0&&&mz 0:=by
  intro j hj;have z:j< 7:=by simp only[A8,E1,F3] at hj;rcases hj with rfl|rfl|rfl|rfl|rfl<;>decide
  have h3:g4 j< 7:=by interval_cases j<;>decide
  have h1:(rawP.getD j 0&&&mz 0)< 2 ^ (2*NN):=of_decide_eq_true (C8.1 n j (K3.2 z));have h2:(rawP.getD (g4 j) 0&&&mz 0)< 2 ^ (2*NN):=of_decide_eq_true (C8.1 n (g4 j) (K3.2 h3))
  have v:ch j8 (rawP.getD j 0&&&mz 0) (rawP.getD (g4 j) 0&&&mz 0) (2*NN)=true:=by have h0:=us;simp only[l6,C8] at h0;exact h0 j hj
  exact s5 j8 h1 h2 (λ k hk=>by simp only[i0,hk,J0];exact bj j8 _ _ (2*NN) v k hk)
 interval_cases i
 · exact d 0 (by decide)
 · exact d 1 (by decide)
 · have hj:=d 1 (by decide);have t:g4 1=2:=rfl;have u:g4 2=1:=rfl;rw[t] at hj;rw[u];have e:=congrArg u6 hj;rw[r6] at e;exact e.symm
 · exact d 3 (by decide)
 · exact d 4 (by decide)
 · exact d 5 (by decide)
 · have hj:=d 5 (by decide);have t:g4 5=6:=rfl;have u:g4 6=5:=rfl;rw[t] at hj;rw[u];have e:=congrArg u6 hj;rw[r6] at e;exact e.symm
lemma nd {x:ℕ}(e:x∈WZ [] 0):∃ i< 7,x=rawP.getD i 0&&&mz 0:=by
 obtain⟨w,hw,rfl⟩:=e;simp only[u9,List.map_nil,List.append_nil] at hw;obtain⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hw;have d:rawP.length=7:=by decide
 refine⟨i,by omega,?_⟩;simp[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
lemma em (x:ℕ)(h:x∈WZ [] 0):u6 x∈WZ [] 0:=by
 obtain⟨i,hi,rfl⟩:=nd h;rw[dr hi];have e:g4 i< 7:=by interval_cases i<;>decide
 have d:rawP.length=7:=by decide
 refine⟨rawP[g4 i]'(by omega),by simp[u9],?_⟩;simp[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show g4 i< rawP.length by omega)]
def bf (M:List (ℕ × ℕ)):Bool := st (mz 0) λ m0=>M.any (λ p=>Nat.beq p.2 1) && (List.range 7).all (λ i=>(List.range 7).all (λ j => let a:=rawP.getD i 0&&&m0;let b:=rawP.getD j 0&&&m0;let pa:=rawP.getD (g4 i) 0&&&m0;let pb:=rawP.getD (g4 j) 0&&&m0; (Nat.beq a b||!Nat.ble (a&&&b) (pa&&&pb)||M.any (λ p=>hb p.1 (a&&&b))) && (Nat.beq a b||!Nat.ble (a|||b) (pa|||pb)||M.any (λ p=>hb p.1 (a|||b)))))
lemma i8 {M:Y (ℕ × ℕ)}(h:bf M=true) : (∃ p0∈M,Nat.beq p0.2 1=true) ∧ (∀ d:J,∀ a∈WZ [] 0,∀ b∈WZ [] 0,a≠b->op d a b≤ u6 (op d a b)->∃ p∈M,hb p.1 (op d a b)=true):=by
 simp only[bf,l6,B1,F9,C8,K3] at h;refine⟨h.1,λ d a ha b hb' hne hle=>?_⟩;obtain⟨i,hi,rfl⟩:=nd ha;obtain⟨j,hj,rfl⟩:=nd hb';have n:=h.2 i hi j hj;rw[v0,dr hi,dr hj] at hle
 have e:Nat.beq (rawP.getD i 0&&&mz 0) (rawP.getD j 0&&&mz 0)=false:=by cases t:Nat.beq (rawP.getD i 0&&&mz 0) (rawP.getD j 0&&&mz 0);rfl;exact absurd (A3 t) hne
 cases d with
 | false =>
  have hc:=n.1
  have k:Nat.ble ((rawP.getD i 0&&&mz 0)&&&(rawP.getD j 0&&&mz 0)) ((rawP.getD (g4 i) 0&&&mz 0)&&&(rawP.getD (g4 j) 0&&&mz 0))=true :=B8 (by simpa[op] using hle)
  simp only[e,k,H7,L6,F9] at hc;simpa[op] using hc
 | true =>
  have hc:=n.2
  have k:Nat.ble ((rawP.getD i 0&&&mz 0)|||(rawP.getD j 0&&&mz 0)) ((rawP.getD (g4 i) 0&&&mz 0)|||(rawP.getD (g4 j) 0&&&mz 0))=true :=B8 (by simpa[op] using hle)
  simp only[e,k,H7,L6,F9] at hc;simpa[op] using hc
def a9 : List ℕ:=rawP.map (λ w=>(w&&&mz 0)^^^mz 0)
lemma kd {i:ℕ}(d:i< 7):a9.getD i 0=(rawP.getD i 0&&&mz 0)^^^mz 0:=by
 have hl:rawP.length=7:=by decide
 simp only[a9,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem (show i< rawP.length by omega),Option.map_some,L8]
lemma ru : ∀ w∈a9,bv (lz 0) (w&&&mz 0):=by
 intro w hw;simp only[a9,B2] at hw;obtain⟨u,hu,rfl⟩:=hw;have hg:=er (w:=u) (jz (E:=[]) (by simp) (by simp[u9,hu])) 0;refine⟨λ i j hij h1 h2=>?_,λ i j hij h1 h2=>?_⟩
 · have hi:=(x3 0 i h1).1.1;have hj:=(x3 0 j h2).1.1;have d:=hg.1 i j hij h1 h2;simp only[A2,hi,hj,E6] at d;simp only[A2,B6,hi,hj,E6,d]
 · have hi:=(x3 0 i h1).1.2.1;have hj:=(x3 0 j h2).1.2.1;have d:=hg.2 i j hij h1 h2;simp only[A2,hi,hj,E6] at d;simp only[A2,B6,hi,hj,E6,d]
lemma cd (z:ℕ)(h:mz z&&&mz 0=mz z):∀ w∈a9,∃ u∈rawP,(w&&&mz z)^^^mz z=u&&&mz z:=by
 intro w hw;simp only[a9,B2] at hw;obtain⟨u,hu,rfl⟩:=hw;refine⟨u,hu,?_⟩;apply A7;intro k;have d:=congrArg (λ x=>x.testBit k) h;simp only[A2] at d
 cases e:(mz z).testBit k
 · simp[A2,B6,e]
 · rw[e,H6] at d;simp[A2,B6,e,d]
lemma fq : ∀ w∈a9,∃ u∈rawP,(w&&&mz 0)^^^mz 0=u&&&mz 0 :=
 cd 0 (C2 _)
lemma ct {x:ℕ}(d:∃ w∈a9,x=w&&&mz 0):∃ i< 7,x=a9.getD i 0&&&mz 0:=by
 obtain⟨w,hw,rfl⟩:=d;obtain⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hw;have hl:a9.length=7:=by decide
 refine⟨i,by omega,?_⟩;simp[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
lemma y5 {i:ℕ}(e:i< 7):u6 (a9.getD i 0&&&mz 0)=a9.getD (g4 i) 0&&&mz 0:=by
 have d:g4 i< 7:=by interval_cases i<;>decide
 have h1:a9.getD i 0&&&mz 0=(rawP.getD i 0&&&mz 0)^^^mz 0:=by rw[kd e];apply A7;intro k;cases hm:(mz 0).testBit k<;>simp[A2,B6,hm]
 have h2:a9.getD (g4 i) 0&&&mz 0=(rawP.getD (g4 i) 0&&&mz 0)^^^mz 0:=by rw[kd d];apply A7;intro k;cases hm:(mz 0).testBit k<;>simp[A2,B6,hm]
 rw[h1,h2,t8,dr e]
lemma sd (x:ℕ)(e:∃ w∈a9,x=w&&&mz 0):∃ w∈a9,u6 x=w&&&mz 0:=by
 obtain⟨i,hi,rfl⟩:=ct e;rw[y5 hi];have d:g4 i< 7:=by interval_cases i<;>decide
 have hl:a9.length=7:=by decide
 refine⟨a9[g4 i]'(by omega),List.getElem_mem _,?_⟩;simp[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show g4 i< a9.length by omega)]
def el (M:List (ℕ × ℕ)):Bool := st (mz 0) λ m0=>M.any (λ p=>Nat.beq p.2 1) && (List.range 7).all (λ i=>(List.range 7).all (λ j => let a:=a9.getD i 0&&&m0;let b:=a9.getD j 0&&&m0;let pa:=a9.getD (g4 i) 0&&&m0;let pb:=a9.getD (g4 j) 0&&&m0; (Nat.beq a b||!Nat.ble (a&&&b) (pa&&&pb)||M.any (λ p=>hb p.1 (a&&&b))) && (Nat.beq a b||!Nat.ble (a|||b) (pa|||pb)||M.any (λ p=>hb p.1 (a|||b)))))
lemma dq {M:Y (ℕ × ℕ)}(h:el M=true) : (∃ p0∈M,Nat.beq p0.2 1=true) ∧ (∀ d:J,∀ a,(∃ w∈a9,a=w&&&mz 0)->∀ b,(∃ w∈a9,b=w&&&mz 0)->a≠b->op d a b≤ u6 (op d a b)->∃ p∈M,hb p.1 (op d a b)=true):=by
 simp only[el,l6,B1,F9,C8,K3] at h;refine⟨h.1,λ d a ha b hb' hne hle=>?_⟩;obtain⟨i,hi,rfl⟩:=ct ha;obtain⟨j,hj,rfl⟩:=ct hb';have n:=h.2 i hi j hj;rw[v0,y5 hi,y5 hj] at hle
 have e:Nat.beq (a9.getD i 0&&&mz 0) (a9.getD j 0&&&mz 0)=false:=by
  cases t:Nat.beq (a9.getD i 0&&&mz 0) (a9.getD j 0&&&mz 0)
  · rfl
  · exact absurd (A3 t) hne
 cases d with
 | false =>
  have hc:=n.1
  have k:Nat.ble ((a9.getD i 0&&&mz 0)&&&(a9.getD j 0&&&mz 0)) ((a9.getD (g4 i) 0&&&mz 0)&&&(a9.getD (g4 j) 0&&&mz 0))=true :=B8 (by simpa[op] using hle)
  simp only[e,k,H7,L6,F9] at hc;simpa[op] using hc
 | true =>
  have hc:=n.2
  have k:Nat.ble ((a9.getD i 0&&&mz 0)|||(a9.getD j 0&&&mz 0)) ((a9.getD (g4 i) 0&&&mz 0)|||(a9.getD (g4 j) 0&&&mz 0))=true :=B8 (by simpa[op] using hle)
  simp only[e,k,H7,L6,F9] at hc;simpa[op] using hc
def ae7 (z:ℕ):Bool:=Nat.beq z 8||Nat.beq z 16||Nat.beq z 32||Nat.beq z 64||Nat.beq z 128||Nat.beq z 130||Nat.beq z 132||Nat.beq z 136||Nat.beq z 144||Nat.beq z 160||Nat.beq z 192||Nat.beq z 320||Nat.beq z 544||Nat.beq z 1024||Nat.beq z 2048||Nat.beq z 4104||Nat.beq z 4112||Nat.beq z 4160||Nat.beq z 8200||Nat.beq z 8208||Nat.beq z 8224||Nat.beq z 12288
def u5:=cut3.filter λ e=>ae7 e.1
lemma d5 : ∀ e∈u5,Imp [] e.1 e.2:=λ e he=>bounds3 e (A9 he)
def ae6 (z:ℕ):Bool:=Nat.beq z 8||Nat.beq z 16||Nat.beq z 32||Nat.beq z 64||Nat.beq z 128||Nat.beq z 130||Nat.beq z 132||Nat.beq z 136||Nat.beq z 144||Nat.beq z 160||Nat.beq z 192||Nat.beq z 296||Nat.beq z 320||Nat.beq z 544||Nat.beq z 584||Nat.beq z 1024||Nat.beq z 2088||Nat.beq z 2120||Nat.beq z 4104||Nat.beq z 4160||Nat.beq z 4616||Nat.beq z 4624||Nat.beq z 4672||Nat.beq z 5136||Nat.beq z 6208||Nat.beq z 8200||Nat.beq z 8224||Nat.beq z 8456||Nat.beq z 8464||Nat.beq z 8480||Nat.beq z 9232||Nat.beq z 10272||Nat.beq z 12296||Nat.beq z 12304||Nat.beq z 14336
def am8:=cut3.filter λ e=>ae6 e.1
def m3:=pr (am8.map λ e=>(e.1,e.2 - 1)) 0
lemma qs : pOk 0 m3=true:=by decide +kernel
lemma aq8 : ∀ e∈m3,∀ q u,u≤ 0->q< e.2+u -> ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) {x|∃ w∈a9,x=w&&&mz e.1}):=by
 intro e he q u hu hq
 have d:mz e.1&&&mz 0=mz e.1:=by have hp:=qs;simp only[pOk,B1,C8] at hp;exact A3 (hp.2 e he).1.1
 simp only[m3,pr,am8] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact dw (cd x.1 d) (bounds3 x (A9 hx)) q u hu hq
def a8 (i:ℕ):W:=(ez (lz 0) (PZ m3) (mz 0) a9).getD i dW
lemma y3 {Q:Y (ℕ × ℕ)}{L k t:ℕ}{S:I ℕ}(d:pOk 0 Q=true)(n:L≤ 15)(v:k< L)(j:∀ e∈Q,a5 t e)(sw:(S:Set ℕ)⊆WZ [] 0)(z:Live Z0 (mz 0) (tz 0) k t S)(h:a0 (mz 0) (tz 0) k t (C (mz 0) (WZ [] 0)))(u:BinarySearch.chk [] Q 0 (L - 1) t FF 1=false):False :=
 BinarySearch.rejectMinimumS d n v j sw z h [(FF,1)] ffull (by intro p d;simp only[B9] at d;subst d;exact u)
def mg:=pr (u5.map λ e=>(e.1,e.2 - 0)) 0
lemma ai9 : ∀ e∈mg,a5 0 e:=by intro e he;simp only[mg,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
lemma an2 : BinarySearch.chk [] mg 0 13 0 FF 1=false:=by decide +kernel
def jc:=pr (u5.map λ e=>(e.1,e.2 - 1)) 0
lemma aj0 : ∀ e∈jc,a5 1 e:=by intro e he;simp only[jc,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def an3 : PLift (BinarySearch.chkSym [] jc 0 13 1 Jh0 1=false):=⟨by decide +kernel⟩
def ad5 : List (ℕ × ℕ):=[(Jh0,1)]
lemma zp : bf ad5=true:=by decide +kernel
lemma ai6 : ∀ p∈ad5,BinarySearch.chkSym [] jc 0 13 1 p.1 p.2=false:=by intro p hp;simp only[ad5,A8,B9,E1,F3] at hp;subst hp;exact an3.down
def jd:=pr (u5.map λ e=>(e.1,e.2 - 2)) 0
lemma aj1 : ∀ e∈jd,a5 2 e:=by intro e he;simp only[jd,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def an4 : PLift (BinarySearch.chkSym [] jd 0 13 2 Jh0 1=false):=⟨by decide +kernel⟩
def ad6 : List (ℕ × ℕ):=[(Jh0,1)]
lemma zq : bf ad6=true:=by decide +kernel
lemma ai7 : ∀ p∈ad6,BinarySearch.chkSym [] jd 0 13 2 p.1 p.2=false:=by intro p hp;simp only[ad6,A8,B9,E1,F3] at hp;subst hp;exact an4.down
def je:=pr (u5.map λ e=>(e.1,e.2 - 3)) 0
lemma aj2 : ∀ e∈je,a5 3 e:=by intro e he;simp only[je,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def an5 : PLift (BinarySearch.chkSym [] je 0 13 3 Jh0 1=false):=⟨by decide +kernel⟩
def ad7 : List (ℕ × ℕ):=[(Jh0,1)]
lemma zr : bf ad7=true:=by decide +kernel
lemma ai8 : ∀ p∈ad7,BinarySearch.chkSym [] je 0 13 3 p.1 p.2=false:=by intro p hp;simp only[ad7,A8,B9,E1,F3] at hp;subst hp;exact an5.down
def mh:=pr (u5.map λ e=>(e.1,e.2 - 4)) 0
lemma aj3 : ∀ e∈mh,a5 4 e:=by intro e he;simp only[mh,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
lemma an6 : BinarySearch.chk [] mh 0 13 4 FF 1=false:=by decide +kernel
def mi:=pr (u5.map λ e=>(e.1,e.2 - 5)) 0
lemma aj4 : ∀ e∈mi,a5 5 e:=by intro e he;simp only[mi,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
lemma an7 : BinarySearch.chk [] mi 0 13 5 FF 1=false:=by decide +kernel
def mj:=pr (u5.map λ e=>(e.1,e.2 - 6)) 0
lemma aj5 : ∀ e∈mj,a5 6 e:=by intro e he;simp only[mj,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
lemma an8 : BinarySearch.chk [] mj 0 13 6 FF 1=false:=by decide +kernel
def ml:=pr (u5.map λ e=>(e.1,e.2 - 7)) 0
lemma aj6 : ∀ e∈ml,a5 7 e:=by intro e he;simp only[ml,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
lemma an9 : BinarySearch.chk [] ml 0 13 7 FF 1=false:=by decide +kernel
def mm:=pr (u5.map λ e=>(e.1,e.2 - 8)) 0
lemma aj7 : ∀ e∈mm,a5 8 e:=by intro e he;simp only[mm,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
lemma ap0 : BinarySearch.chk [] mm 0 13 8 FF 1=false:=by decide +kernel
def mn:=pr (u5.map λ e=>(e.1,e.2 - 9)) 0
lemma aj8 : ∀ e∈mn,a5 9 e:=by intro e he;simp only[mn,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
lemma ap1 : BinarySearch.chk [] mn 0 13 9 FF 1=false:=by decide +kernel
def gn:=pr (u5.map λ e=>(e.1,e.2 - 10)) 0
lemma ad8 : ∀ e∈gn,a5 10 e:=by intro e he;simp only[gn,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
lemma ai2 : BinarySearch.chk [] gn 0 13 10 FF 1=false:=by decide +kernel
def gp:=pr (u5.map λ e=>(e.1,e.2 - 11)) 0
lemma ad9 : ∀ e∈gp,a5 11 e:=by intro e he;simp only[gp,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
lemma ai3 : BinarySearch.chk [] gp 0 13 11 FF 1=false:=by decide +kernel
def gq:=pr (u5.map λ e=>(e.1,e.2 - 12)) 0
lemma ae0 : ∀ e∈gq,a5 12 e:=by intro e he;simp only[gq,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
lemma ai4 : BinarySearch.chk [] gq 0 13 12 FF 1=false:=by decide +kernel
def gr:=pr (u5.map λ e=>(e.1,e.2 - 13)) 0
lemma ae1 : ∀ e∈gr,a5 13 e:=by intro e he;simp only[gr,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
lemma ai5 : BinarySearch.chk [] gr 0 13 13 FF 1=false:=by decide +kernel
lemma tn (k t:ℕ)(n:k< 14)(u:t< 14){S:Finset ℕ}(h:(S:Set ℕ)⊆WZ [] 0)(e:Live Z0 (mz 0) (tz 0) k t S)(d:∀ j< k,¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))):False:=by
 interval_cases t
 · exact y3 (Q:=mg) (L:=14) (by decide +kernel) (by decide) (by omega) ai9 h e (a0.of_sol d) an2
 · exact BinarySearch.rejectMinimumS2 (Q:=jc) (L:=14) u6 r6 v0 t8 am em (by decide +kernel) (by decide) (by omega)
    aj0 h e d ad5 (i8 zp).1 (i8 zp).2 ai6
 · exact BinarySearch.rejectMinimumS2 (Q:=jd) (L:=14) u6 r6 v0 t8 am em (by decide +kernel) (by decide) (by omega)
    aj1 h e d ad6 (i8 zq).1 (i8 zq).2 ai7
 · exact BinarySearch.rejectMinimumS2 (Q:=je) (L:=14) u6 r6 v0 t8 am em (by decide +kernel) (by decide) (by omega)
    aj2 h e d ad7 (i8 zr).1 (i8 zr).2 ai8
 · exact y3 (Q:=mh) (L:=14) (by decide +kernel) (by decide) (by omega) aj3 h e (a0.of_sol d) an6
 · exact y3 (Q:=mi) (L:=14) (by decide +kernel) (by decide) (by omega) aj4 h e (a0.of_sol d) an7
 · exact y3 (Q:=mj) (L:=14) (by decide +kernel) (by decide) (by omega) aj5 h e (a0.of_sol d) an8
 · exact y3 (Q:=ml) (L:=14) (by decide +kernel) (by decide) (by omega) aj6 h e (a0.of_sol d) an9
 · exact y3 (Q:=mm) (L:=14) (by decide +kernel) (by decide) (by omega) aj7 h e (a0.of_sol d) ap0
 · exact y3 (Q:=mn) (L:=14) (by decide +kernel) (by decide) (by omega) aj8 h e (a0.of_sol d) ap1
 · exact y3 (Q:=gn) (L:=14) (by decide +kernel) (by decide) (by omega) ad8 h e (a0.of_sol d) ai2
 · exact y3 (Q:=gp) (L:=14) (by decide +kernel) (by decide) (by omega) ad9 h e (a0.of_sol d) ai3
 · exact y3 (Q:=gq) (L:=14) (by decide +kernel) (by decide) (by omega) ae0 h e (a0.of_sol d) ai4
 · exact y3 (Q:=gr) (L:=14) (by decide +kernel) (by decide) (by omega) ae1 h e (a0.of_sol d) ai5
lemma xh {Z L:ℕ}(h2:tz Z≠0)(h3:tz Z≠mz Z)(n:∀ k t,k< L->t< L->∀ {S:I ℕ},(S:Set ℕ)⊆WZ [] Z->Live Z0 (mz Z) (tz Z) k t S -> (∀ j< k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))->False):Imp [] Z L:=by
 intro q hq hsol
 classical
 have d:∃ q,Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z)):=⟨q,hsol⟩;have h5:Nat.find d≤ q:=K7 d hsol;obtain⟨k,hk,t,S,hS,hl⟩:=(L5 d).live;have e:∀ j< k,¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)):=λ j hj=>Nat.find_min d (by omega);have h4:t< L:=by have:=hl.steps.signCount;omega
 have u:C (mz Z) (S:Set ℕ)⊆C (mz Z) (WZ [] Z):=by rintro x (hx|hx);exact hS hx;exact A5 hx
 have hm:Min Z0 (mz Z) (tz Z) k t S:=⟨hl,(a0.of_sol e).mono u⟩
 have z:∀ x∈S,x&&&mz Z=x:=by
  intro x hx;rcases hS hx with ⟨w,_,rfl⟩|h
  · rw[C0,C2]
  · simp only[B7,D4] at h;rcases h with rfl|rfl;exact Nat.zero_and _;exact C2 _
 have v:tz Z&&&mz Z=tz Z:=by simp only[tz,nl,C0,C2]
 obtain⟨h0,h1⟩:=hm.proper v h2 h3 z
 have sw:(S:Set ℕ)⊆WZ [] Z:=by intro x hx;rcases hS hx with h|h;exact h;simp only[B7,D4] at h;rcases h with rfl|rfl;exact absurd hx h0;exact absurd hx h1
 exact n k t (by omega) h4 sw hl e
theorem l5 : Imp [] 0 14 :=
 xh (Z:=0) (L:=14) (by decide +kernel) (by decide +kernel) (λ k t hk ht=>tn k t hk ht)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ar0 : PLift (BinarySearch.look (lz 0) (mz 0) (pL (m3.map λ_=>16)) 13 11 0 0x5294b56959ceb5a52949d273a4a739ca729ce729ca51 [(a8 0),(a8 1),(yq (b4 0 true (a8 2) (b4 0 false (a8 1) (a8 4)))),(a8 2),(a8 3),(a8 4),(a8 5),(a8 6)]=false) := ⟨r5 (F:=(λ l m g=>BinarySearch.look l m g 13)) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ar1 : PLift (BinarySearch.look1 (lz 0) (mz 0) (pL (m3.map λ_=>16)) 13 12 11 0 0x5294ad6959ceb49d2939d2739ca739ca529ce729ca51 [(a8 0),(a8 1),(b4 0 true (a8 2) (a8 3)),(a8 2),(a8 3),(a8 4),(a8 5),(a8 6),(b4 0 false (a8 1) (a8 4))]=false) := ⟨r5 (F:=(λ l m g=>BinarySearch.look1 l m g 13 12)) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ar2 : PLift (BinarySearch.look1 (lz 0) (mz 0) (pL (m3.map λ_=>16)) 13 12 11 0 0x4e73ace939ce75a4a549ce73a4a52946519ce7194a51 [(a8 0),(a8 1),(a8 2),(b4 0 false (a8 0) (a8 2)),(a8 3),(a8 4),(a8 5),(a8 6),(b4 0 false (a8 1) (a8 4))]=false) := ⟨r5 (F:=(λ l m g=>BinarySearch.look1 l m g 13 12)) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ar3 : PLift (BinarySearch.look1 (lz 0) (mz 0) (pL (m3.map λ_=>16)) 13 12 11 0 0x4e72a4e5394e7394a5494a719ca939ce939467394a31 [(a8 0),(a8 1),(a8 2),(a8 3),(a8 4),(a8 5),(a8 6),(b4 0 false (a8 0) (a8 5)),(b4 0 false (a8 1) (a8 4))]=false) := ⟨r5 (F:=(λ l m g=>BinarySearch.look1 l m g 13 12)) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ar4 : PLift (BinarySearch.look1 (lz 0) (mz 0) (pL (m3.map λ_=>16)) 13 12 11 0 0x4a92a56759cab394e729525294a94a4a739ce339ca50 [(a8 0),(a8 1),(a8 2),(a8 3),(a8 4),(a8 5),(a8 6),(b4 0 false (a8 1) (a8 3)),(b4 0 false (a8 1) (a8 4))]=false) := ⟨r5 (F:=(λ l m g=>BinarySearch.look1 l m g 13 12)) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ar5 : PLift (BinarySearch.look1 (lz 0) (mz 0) (pL (m3.map λ_=>16)) 13 12 11 0 0x4a52a4e538c67394e7394a319c673a4e938c6739c631 [(a8 0),(a8 1),(a8 2),(a8 3),(a8 4),(a8 5),(a8 6),(b4 0 false (a8 5) (a8 6)),(b4 0 false (a8 1) (a8 4))]=false) := ⟨r5 (F:=(λ l m g=>BinarySearch.look1 l m g 13 12)) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ar6 : PLift (BinarySearch.look1 (lz 0) (mz 0) (pL (m3.map λ_=>16)) 13 12 11 0 0x4a52a52949ce949ce739ca739ca9494e539ce738ca51 [(b4 0 true (a8 0) (a8 3)),(a8 0),(a8 1),(a8 2),(a8 3),(a8 4),(a8 5),(a8 6),(b4 0 false (a8 1) (a8 4))]=false) := ⟨r5 (F:=(λ l m g=>BinarySearch.look1 l m g 13 12)) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ar7 : PLift (BinarySearch.look1 (lz 0) (mz 0) (pL (m3.map λ_=>16)) 13 12 11 0 0x4a72ace739ca759ca5394e52a4a949ca939ce3394a50 [(a8 0),(a8 1),(b4 0 false (a8 0) (a8 1)),(a8 2),(a8 3),(a8 4),(a8 5),(a8 6),(b4 0 false (a8 1) (a8 4))]=false) := ⟨r5 (F:=(λ l m g=>BinarySearch.look1 l m g 13 12)) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def am9 : PLift (BinarySearch.look1 (lz 0) (mz 0) (pL (m3.map λ_=>16)) 13 12 11 0 0x4a52a52949ce95a4e749ca73a4a7394a729ce728ca51 [(b4 0 true (a8 0) (a8 2)),(a8 0),(a8 1),(a8 2),(a8 3),(a8 4),(a8 5),(a8 6),(b4 0 false (a8 1) (a8 4))]=false) := ⟨r5 (F:=(λ l m g=>BinarySearch.look1 l m g 13 12)) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def an0 : PLift (BinarySearch.look1 (lz 0) (mz 0) (pL (m3.map λ_=>16)) 13 12 11 0 0x4e73a4e939ce7394a529ce7394a949ce739ce7394a51 [(a8 0),(a8 1),(a8 2),(a8 3),(a8 4),(b4 0 false (a8 0) (a8 3)),(a8 5),(a8 6),(b4 0 false (a8 1) (a8 4))]=false) := ⟨r5 (F:=(λ l m g=>BinarySearch.look1 l m g 13 12)) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def an1 : PLift (BinarySearch.look1 (lz 0) (mz 0) (pL (m3.map λ_=>16)) 13 12 11 0 0x5292a4e5494e739527294a7194a93a4e73946739ca31 [(a8 0),(a8 1),(a8 2),(a8 3),(a8 4),(a8 5),(a8 6),(b4 0 false (a8 3) (a8 5)),(b4 0 false (a8 1) (a8 4))]=false) := ⟨r5 (F:=(λ l m g=>BinarySearch.look1 l m g 13 12)) (by decide +kernel)⟩
def td : List (ℕ × ℕ × ℕ × List W):=[(11,0,0x5294ad6959ceb49d2939d2739ca739ca529ce729ca51,[(a8 0),(a8 1),(b4 0 true (a8 2) (a8 3)),(a8 2),(a8 3),(a8 4),(a8 5),(a8 6),(b4 0 false (a8 1) (a8 4))]),(11,0,0x4e73ace939ce75a4a549ce73a4a52946519ce7194a51,[(a8 0),(a8 1),(a8 2),(b4 0 false (a8 0) (a8 2)),(a8 3),(a8 4),(a8 5),(a8 6),(b4 0 false (a8 1) (a8 4))]),(11,0,0x4e72a4e5394e7394a5494a719ca939ce939467394a31,[(a8 0),(a8 1),(a8 2),(a8 3),(a8 4),(a8 5),(a8 6),(b4 0 false (a8 0) (a8 5)),(b4 0 false (a8 1) (a8 4))]),(11,0,0x4a92a56759cab394e729525294a94a4a739ce339ca50,[(a8 0),(a8 1),(a8 2),(a8 3),(a8 4),(a8 5),(a8 6),(b4 0 false (a8 1) (a8 3)),(b4 0 false (a8 1) (a8 4))]),(11,0,0x4a52a4e538c67394e7394a319c673a4e938c6739c631,[(a8 0),(a8 1),(a8 2),(a8 3),(a8 4),(a8 5),(a8 6),(b4 0 false (a8 5) (a8 6)),(b4 0 false (a8 1) (a8 4))]),(11,0,0x4a52a52949ce949ce739ca739ca9494e539ce738ca51,[(b4 0 true (a8 0) (a8 3)),(a8 0),(a8 1),(a8 2),(a8 3),(a8 4),(a8 5),(a8 6),(b4 0 false (a8 1) (a8 4))]),(11,0,0x4a72ace739ca759ca5394e52a4a949ca939ce3394a50,[(a8 0),(a8 1),(b4 0 false (a8 0) (a8 1)),(a8 2),(a8 3),(a8 4),(a8 5),(a8 6),(b4 0 false (a8 1) (a8 4))]),(11,0,0x4a52a52949ce95a4e749ca73a4a7394a729ce728ca51,[(b4 0 true (a8 0) (a8 2)),(a8 0),(a8 1),(a8 2),(a8 3),(a8 4),(a8 5),(a8 6),(b4 0 false (a8 1) (a8 4))]),(11,0,0x4e73a4e939ce7394a529ce7394a949ce739ce7394a51,[(a8 0),(a8 1),(a8 2),(a8 3),(a8 4),(b4 0 false (a8 0) (a8 3)),(a8 5),(a8 6),(b4 0 false (a8 1) (a8 4))]),(11,0,0x5292a4e5494e739527294a7194a93a4e73946739ca31,[(a8 0),(a8 1),(a8 2),(a8 3),(a8 4),(a8 5),(a8 6),(b4 0 false (a8 3) (a8 5)),(b4 0 false (a8 1) (a8 4))])]
lemma ai0 : ∀ s∈td,BinarySearch.look1 (lz 0) (mz 0) (pL (m3.map λ_=>16)) 13 12 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[td,A8,B9,E1,F3] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact ar1.down
 · exact ar2.down
 · exact ar3.down
 · exact ar4.down
 · exact ar5.down
 · exact ar6.down
 · exact ar7.down
 · exact am9.down
 · exact an0.down
 · exact an1.down
def tc : List (ℕ × ℕ × ℕ × List W):=[(11,0,0x5294b56959ceb5a52949d273a4a739ca729ce729ca51,[(a8 0),(a8 1),(yq (b4 0 true (a8 2) (b4 0 false (a8 1) (a8 4)))),(a8 2),(a8 3),(a8 4),(a8 5),(a8 6)])]
lemma ah9 : ∀ s∈tc,BinarySearch.look (lz 0) (mz 0) (pL (m3.map λ_=>16)) 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[tc,A8,B9,E1,F3] at hs;subst hs;exact ar0.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aq9 : PLift (BinarySearch.look1 (lz 0) (mz 0) (pL (m3.map λ_=>16)) 13 (12+1) 12 0 0x5294b56959ceb5a52949d273a4a94a4e939ce739ca51 [(a8 0),(a8 1),(a8 2),(a8 3),(a8 4),(a8 5),(a8 6),(b4 0 false (a8 1) (a8 4))]=false) := ⟨BinarySearch.look1_cut (Lq:=td) (Lp:=tc) ai0 ah9 (by decide +kernel)⟩
def iy : List (ℕ × ℕ × ℕ × List W):=[(12,0,0x5294b56959ceb5a52949d273a4a94a4e939ce739ca51,[(a8 0),(a8 1),(a8 2),(a8 3),(a8 4),(a8 5),(a8 6),(b4 0 false (a8 1) (a8 4))])]
lemma zh : ∀ s∈iy,BinarySearch.look1 (lz 0) (mz 0) (pL (m3.map λ_=>16)) 13 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[iy,A8,B9,E1,F3] at hs;subst hs;exact aq9.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def at3 : PLift (BinarySearch.chkSymGen a9 m3 0 13 0 0x20000000000000000000000 0=false):=⟨BinarySearch.rootCachedSymGen_cut (W0:=a9) (Lq:=iy) (Lp:=[]) zh (by simp) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def at4 : PLift (BinarySearch.chkSymGen a9 m3 0 13 0 0x400000000000000000000000000000000000000000000000004000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def at5 : PLift (BinarySearch.chkSymGen a9 m3 0 13 0 0x80000000000000000010000000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def at6 : PLift (BinarySearch.chkSymGen a9 m3 0 13 0 0x2000000000001000000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def at7 : PLift (BinarySearch.chkSymGen a9 m3 0 13 0 0x80000000000000000000000000000000000000000000080000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def at8 : PLift (BinarySearch.chkSymGen a9 m3 0 13 0 0x20000000000000000000000000000000200000000000000000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def at9 : PLift (BinarySearch.chkSymGen a9 m3 0 13 0 0x4000000000000100000000000000000000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def au0 : PLift (BinarySearch.chkSymGen a9 m3 0 13 0 0x200000000000000400000000000000000000000000000000000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def au1 : PLift (BinarySearch.chkSymGen a9 m3 0 13 0 0x4000000000000040000000000000000008000000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def au2 : PLift (BinarySearch.chkSymGen a9 m3 0 13 0 0x80000000000000000000000000000000000000000001000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aq4 : PLift (BinarySearch.chkSymGen a9 m3 0 13 0 0x10000000000200000000000000010000000000000000000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aq5 : PLift (BinarySearch.chkSymGen a9 m3 0 13 0 0x4400000000000000001000000000000000000 1=false):=⟨by decide +kernel⟩
def rdM : List (ℕ × ℕ):=[(0x20000000000000000000000,0),(0x400000000000000000000000000000000000000000000000004000000,0),(0x80000000000000000010000000000000,0),(0x2000000000001000000000000,0),(0x80000000000000000000000000000000000000000000080000000000,0),(0x20000000000000000000000000000000200000000000000000000000,0),(0x4000000000000100000000000000000000000000,0),(0x200000000000000400000000000000000000000000000000000000000,0),(0x4000000000000040000000000000000008000000000000,0),(0x80000000000000000000000000000000000000000001000000000,0),(0x10000000000200000000000000010000000000000000000000000,0),(0x4400000000000000001000000000000000000,1)]
lemma ah3 : el rdM=true:=by decide +kernel
lemma aq3 : ∀ p∈rdM,BinarySearch.chkSymGen a9 m3 0 13 0 p.1 p.2=false:=by
 intro p hp;simp only[rdM,A8,B9,E1,F3] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact at3.down
 · exact at4.down
 · exact at5.down
 · exact at6.down
 · exact at7.down
 · exact at8.down
 · exact at9.down
 · exact au0.down
 · exact au1.down
 · exact au2.down
 · exact aq4.down
 · exact aq5.down
lemma tp {S:I ℕ}(e:(S:Set ℕ)⊆{x|∃ w∈a9,x=w&&&mz 0})(d:Live Z0 (mz 0) (tz 0) 13 0 S):False :=
 BinarySearch.rejectMinimumS2Gen (W0:=a9) (Q:=m3) (Z:=0) (L:=14)
  ru u6 r6 v0 t8 am sd qs (by decide) (by decide)
  aq8 e d (a0.of_sol (Steps.no_mono_of_dual fq l5)) rdM (dq ah3).1 (dq ah3).2 aq3
lemma gc (m T K2:ℕ){W:Set ℕ}(hW:∀ x∈W,x&&&m=x)(h0:T&&&m=T)(h3:T≠0)(h4:T≠m)(d:∀ j< K2,¬ Sol Z0 m T j (C m W))(e:∀ {S:I ℕ},(S:Set ℕ)⊆W->Live Z0 m T K2 0 S->False)(q:ℕ)(hq:q≤ K2):¬ Steps m T q 0 (C m W):=by
 intro hst;obtain⟨k,t,S,hk,h5,_,hS,hl⟩:=hst.liveCount;have ht:t=0:=by omega
 subst ht
 by_cases h2:k< K2
 · exact d k h2 (hl.steps.sol.mono le_rfl hS)
 · have n:k=K2:=by omega
   rw[n] at hl
   have h1:∀ x∈S,x&&&m=x:=by
    intro x hx;rcases hS hx with hxW|h
    · exact hW x hxW
    · simp only[B7,D4] at h;rcases h with rfl|rfl;exact Nat.zero_and _;exact C2 _
   have z:C m (S:Set ℕ)⊆C m W:=by rintro x (hx|hx);exact hS hx;exact A5 hx
   have hm:Min Z0 m T K2 0 S:=⟨hl,(a0.of_sol d).mono z⟩;obtain⟨u,v⟩:=hm.proper h0 h3 h4 h1
   have sw:(S:Set ℕ)⊆W:=by
    intro x hx;rcases hS hx with h|h;exact h
    simp only[B7,D4] at h;rcases h with rfl|rfl;exact absurd hx u;exact absurd hx v
   exact e sw hl
lemma cu (q:ℕ)(d:q≤ 13):¬ Steps (mz 0) (tz 0) q 0 (C (mz 0) {x|∃ w∈a9,x=w&&&mz 0}) :=
 gc (mz 0) (tz 0) 13 (by rintro x ⟨w,_,rfl⟩;rw[C0,C2])
  (by simp only[tz,nl,C0,C2]) (by decide +kernel) (by decide +kernel)
  (Steps.no_mono_of_dual fq l5) (λ sw hl=>tp sw hl) q d
def ap2 : List (ℕ × ℕ):=cut3.map λ e=>(e.1,e.2 - 1)
lemma zt : ∀ e∈ap2,a5 1 e:=λ e he=>by obtain⟨x,hx,rfl⟩:=B2.1 he;exact b5 (bounds3 x hx)
def dh : List (ℕ × ℕ):=cut3.map λ e=>(e.1,e.2 - 2)
lemma ae : ∀ e∈dh,a5 2 e:=λ e he=>by obtain⟨x,hx,rfl⟩:=B2.1 he;exact b5 (bounds3 x hx)
def pl : List (ℕ × ℕ):=[(32,9),(4160,7),(4104,6),(8200,6),(2048,6),(4112,6),(8208,6),(12288,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def yd : PLift (pl.all (f6 2 dh)=true):=⟨by decide +kernel⟩
lemma ve : ∀ e∈pl.map (λ x=>(x.1,x.2+1)),a5 2 e :=
 k5 (by decide) (i7 ae (by decide +kernel)) (j5 zt (by decide +kernel)) ae yd.down
def pm : List (ℕ × ℕ):=[(64,9),(8224,7),(130,6),(132,6),(136,6),(144,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ye : PLift (pm.all (f6 2 dh)=true):=⟨by decide +kernel⟩
lemma vf : ∀ e∈pm.map (λ x=>(x.1,x.2+1)),a5 2 e :=
 k5 (by decide) (i7 ae (by decide +kernel)) (j5 zt (by decide +kernel)) ae ye.down
def ps : List (ℕ × ℕ):=[(16,8),(160,6),(192,6),(320,6),(544,6),(128,8),(1024,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def yf : PLift (ps.all (f6 2 dh)=true):=⟨by decide +kernel⟩
lemma vg : ∀ e∈ps.map (λ x=>(x.1,x.2+1)),a5 2 e :=
 k5 (by decide) (i7 ae (by decide +kernel)) (j5 zt (by decide +kernel)) ae yf.down
def ae3:=((pl.map λ x=>(x.1,x.2+1))++((pm.map λ x=>(x.1,x.2+1))++((ps.map λ x=>(x.1,x.2+1)))))++dh
lemma de : ∀ e∈ae3,a5 2 e:=f5 (f5 ve (f5 vf (vg))) ae
def ry : List (ℕ × ℕ):=[(8,9),(16,9),(32,10),(64,10),(128,9),(130,7),(132,7),(136,7),(144,7),(160,7),(192,7),(320,7),(544,7),(1024,7),(2048,7),(4104,7),(4112,7),(4160,8),(8200,7),(8208,7),(8224,8),(12288,7)]
lemma ac0 : ∀ e∈ry,a5 2 e:=i7 de (by decide +kernel)
def f9:=pr ry 0
lemma ut : ∀ e∈f9,a5 2 e:=by intro e he;simp only[f9,pr] at he;exact ac0 e (A9 he)
def a6 (i:ℕ):W:=(ez (lz 0) (PZ f9) (mz 0) (u9 [])).getD i dW
def gx : List (ℕ × ℕ):=cut3.map λ e=>(e.1,e.2 - 3)
lemma df : ∀ e∈gx,a5 3 e:=λ e he=>by obtain⟨x,hx,rfl⟩:=B2.1 he;exact b5 (bounds3 x hx)
def pu : List (ℕ × ℕ):=[(8,8),(128,7),(16,7),(32,8),(64,8),(130,5),(132,5),(136,5),(144,5),(160,5),(192,5),(320,5),(544,5),(1024,5),(2048,5),(4104,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def yg : PLift (pu.all (f6 3 gx)=true):=⟨by decide +kernel⟩
lemma vh : ∀ e∈pu.map (λ x=>(x.1,x.2+1)),a5 3 e :=
 k5 (by decide) (i7 df (by decide +kernel)) (j5 de (by decide +kernel)) df yg.down
def pv : List (ℕ × ℕ):=[(4112,5),(4160,6),(8200,5),(8208,5),(8224,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def yh : PLift (pv.all (f6 3 gx)=true):=⟨by decide +kernel⟩
lemma vk : ∀ e∈pv.map (λ x=>(x.1,x.2+1)),a5 3 e :=
 k5 (by decide) (i7 df (by decide +kernel)) (j5 de (by decide +kernel)) df yh.down
def gy:=((pu.map λ x=>(x.1,x.2+1))++((pv.map λ x=>(x.1,x.2+1))))++gx
lemma dg : ∀ e∈gy,a5 3 e:=f5 (f5 vh (vk)) df
def px : List (ℕ × ℕ):=[(4160,7),(8224,7),(2048,6),(4112,6),(8208,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def yi : PLift (px.all (f6 3 gy)=true):=⟨by decide +kernel⟩
lemma vl : ∀ e∈px.map (λ x=>(x.1,x.2+1)),a5 3 e :=
 k5 (by decide) (i7 dg (by decide +kernel)) (j5 de (by decide +kernel)) dg yi.down
def py : List (ℕ × ℕ):=[(16,8),(4104,6),(8200,6),(128,8),(130,6),(132,6),(136,6),(144,6),(160,6),(192,6),(320,6),(544,6),(1024,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def yj : PLift (py.all (f6 3 gy)=true):=⟨by decide +kernel⟩
lemma vm : ∀ e∈py.map (λ x=>(x.1,x.2+1)),a5 3 e :=
 k5 (by decide) (i7 dg (by decide +kernel)) (j5 de (by decide +kernel)) dg yj.down
def ae4:=((px.map λ x=>(x.1,x.2+1))++((py.map λ x=>(x.1,x.2+1))))++gy
lemma mr : ∀ e∈ae4,a5 3 e:=f5 (f5 vl (vm)) dg
def rz : List (ℕ × ℕ):=[(8,9),(16,9),(32,9),(64,9),(128,9),(130,7),(132,7),(136,7),(144,7),(160,7),(192,7),(320,7),(544,7),(1024,7),(2048,7),(4104,7),(4112,7),(4160,8),(8200,7),(8208,7),(8224,8),(12288,5)]
lemma ac1 : ∀ e∈rz,a5 3 e:=i7 mr (by decide +kernel)
def kh:=pr rz 0
lemma uu : ∀ e∈kh,a5 3 e:=by intro e he;simp only[kh,pr] at he;exact ac1 e (A9 he)
def mu : List (ℕ × ℕ):=cut3.map λ e=>(e.1,e.2 - 4)
lemma ms : ∀ e∈mu,a5 4 e:=λ e he=>by obtain⟨x,hx,rfl⟩:=B2.1 he;exact b5 (bounds3 x hx)
def pz : List (ℕ × ℕ):=[(8,7),(16,6),(32,7),(64,7),(128,6),(130,4),(132,4),(136,4),(144,4),(160,4),(192,4),(544,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def yk : PLift (pz.all (f6 4 mu)=true):=⟨by decide +kernel⟩
lemma vn : ∀ e∈pz.map (λ x=>(x.1,x.2+1)),a5 4 e :=
 k5 (by decide) (i7 ms (by decide +kernel)) (j5 mr (by decide +kernel)) ms yk.down
def mw:=((pz.map λ x=>(x.1,x.2+1)))++mu
lemma mt : ∀ e∈mw,a5 4 e:=f5 (vn) ms
def qc : List (ℕ × ℕ):=[(8,8),(128,7),(16,7),(32,8),(64,8),(130,5),(132,5),(136,5),(144,5),(544,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def yl : PLift (qc.all (f6 4 mw)=true):=⟨by decide +kernel⟩
lemma vp : ∀ e∈qc.map (λ x=>(x.1,x.2+1)),a5 4 e :=
 k5 (by decide) (i7 mt (by decide +kernel)) (j5 mr (by decide +kernel)) mt yl.down
def ae5:=((qc.map λ x=>(x.1,x.2+1)))++mw
lemma ae2 : ∀ e∈ae5,a5 4 e:=f5 (vp) mt
def sa : List (ℕ × ℕ):=[(8,9),(16,8),(32,9),(64,9),(128,8),(130,6),(132,6),(136,6),(144,6),(160,5),(192,5),(320,4),(544,6),(1024,4),(2048,4),(4104,4),(4112,4),(4160,5),(8200,4),(8208,4),(8224,5),(12288,4)]
lemma ac2 : ∀ e∈sa,a5 4 e:=i7 ae2 (by decide +kernel)
def ki:=pr sa 0
lemma uv : ∀ e∈ki,a5 4 e:=by intro e he;simp only[ki,pr] at he;exact ac2 e (A9 he)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def al7 : PLift (BinarySearch.look1 (lz 0) (mz 0) (pL (f9.map λ_=>16)) 14 13 12 2 0x27294a5294a5294e72946328c631 [(a6 0),(a6 1),(a6 2),(a6 3),(b4 0 false (a6 2) (a6 3)),(a6 4),(b4 0 true (a6 5) (a6 6)),(a6 5),(a6 6)]=false) := ⟨r5 (F:=(λ l m g=>BinarySearch.look1 l m g 14 13)) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def al8 : PLift (BinarySearch.look1 (lz 0) (mz 0) (pL (f9.map λ_=>16)) 14 13 12 2 0x27294a5294a529ca518c6518c631 [(a6 0),(a6 1),(a6 2),(a6 3),(a6 4),(b4 0 false (a6 3) (a6 4)),(b4 0 true (a6 5) (a6 6)),(a6 5),(a6 6)]=false) := ⟨r5 (F:=(λ l m g=>BinarySearch.look1 l m g 14 13)) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def al9 : PLift (BinarySearch.look1 (lz 0) (mz 0) (pL (f9.map λ_=>16)) 14 13 12 2 0x27294a5294a5394a518ca318c631 [(a6 0),(a6 1),(a6 2),(a6 3),(a6 4),(b4 0 false (a6 2) (a6 4)),(b4 0 true (a6 5) (a6 6)),(a6 5),(a6 6)]=false) := ⟨r5 (F:=(λ l m g=>BinarySearch.look1 l m g 14 13)) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def am0 : PLift (BinarySearch.look (lz 0) (mz 0) (pL (f9.map λ_=>16)) 14 12 2 0x27294a52946339ca518ca518c631 [(a6 0),(a6 1),(a6 2),(a6 3),(a6 4),(b4 0 true (a6 5) (a6 6)),(a6 5),(a6 6),(yq (b4 0 false (a6 4) (b4 0 true (a6 5) (a6 6))))]=false) := ⟨r5 (F:=(λ l m g=>BinarySearch.look l m g 14)) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def am1 : PLift (BinarySearch.look (lz 0) (mz 0) (pL (f9.map λ_=>16)) 14 12 2 0x27294a529463394e7294e328c631 [(a6 0),(a6 1),(a6 2),(a6 3),(a6 4),(b4 0 true (a6 5) (a6 6)),(yq (b4 0 false (a6 2) (b4 0 true (a6 5) (a6 6)))),(a6 5),(a6 6)]=false) := ⟨r5 (F:=(λ l m g=>BinarySearch.look l m g 14)) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def am2 : PLift (BinarySearch.look (lz 0) (mz 0) (pL (f9.map λ_=>16)) 14 12 2 0x27294a52946329ce72946728c631 [(a6 0),(a6 1),(a6 2),(a6 3),(a6 4),(b4 0 true (a6 5) (a6 6)),(yq (b4 0 false (a6 3) (b4 0 true (a6 5) (a6 6)))),(a6 5),(a6 6)]=false) := ⟨r5 (F:=(λ l m g=>BinarySearch.look l m g 14)) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def am3 : PLift (BinarySearch.look (lz 0) (mz 0) (pL (f9.map λ_=>16)) 14 12 2 0x27294a5294a5394e7294e328c631 [(a6 0),(a6 1),(a6 2),(a6 3),(a6 4),(yq (b4 0 false (a6 2) (b4 0 true (a6 5) (a6 6)))),(a6 5),(a6 6)]=false) := ⟨r5 (F:=(λ l m g=>BinarySearch.look l m g 14)) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def am4 : PLift (BinarySearch.look (lz 0) (mz 0) (pL (f9.map λ_=>16)) 14 12 2 0x27294a5294a529ce72946728c631 [(a6 0),(a6 1),(a6 2),(a6 3),(a6 4),(yq (b4 0 false (a6 3) (b4 0 true (a6 5) (a6 6)))),(a6 5),(a6 6)]=false) := ⟨r5 (F:=(λ l m g=>BinarySearch.look l m g 14)) (by decide +kernel)⟩
def ly : List (ℕ × ℕ × ℕ × List W):=[(12,2,0x27294a5294a5294e72946328c631,[(a6 0),(a6 1),(a6 2),(a6 3),(b4 0 false (a6 2) (a6 3)),(a6 4),(b4 0 true (a6 5) (a6 6)),(a6 5),(a6 6)]),(12,2,0x27294a5294a529ca518c6518c631,[(a6 0),(a6 1),(a6 2),(a6 3),(a6 4),(b4 0 false (a6 3) (a6 4)),(b4 0 true (a6 5) (a6 6)),(a6 5),(a6 6)]),(12,2,0x27294a5294a5394a518ca318c631,[(a6 0),(a6 1),(a6 2),(a6 3),(a6 4),(b4 0 false (a6 2) (a6 4)),(b4 0 true (a6 5) (a6 6)),(a6 5),(a6 6)])]
lemma ac8 : ∀ s∈ly,BinarySearch.look1 (lz 0) (mz 0) (pL (f9.map λ_=>16)) 14 13 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[ly,A8,B9,E1,F3] at hs
 rcases hs with rfl|rfl|rfl
 · exact al7.down
 · exact al8.down
 · exact al9.down
def lx : List (ℕ × ℕ × ℕ × List W):=[(12,2,0x27294a52946339ca518ca518c631,[(a6 0),(a6 1),(a6 2),(a6 3),(a6 4),(b4 0 true (a6 5) (a6 6)),(a6 5),(a6 6),(yq (b4 0 false (a6 4) (b4 0 true (a6 5) (a6 6))))]),(12,2,0x27294a529463394e7294e328c631,[(a6 0),(a6 1),(a6 2),(a6 3),(a6 4),(b4 0 true (a6 5) (a6 6)),(yq (b4 0 false (a6 2) (b4 0 true (a6 5) (a6 6)))),(a6 5),(a6 6)]),(12,2,0x27294a52946329ce72946728c631,[(a6 0),(a6 1),(a6 2),(a6 3),(a6 4),(b4 0 true (a6 5) (a6 6)),(yq (b4 0 false (a6 3) (b4 0 true (a6 5) (a6 6)))),(a6 5),(a6 6)]),(12,2,0x27294a5294a5394e7294e328c631,[(a6 0),(a6 1),(a6 2),(a6 3),(a6 4),(yq (b4 0 false (a6 2) (b4 0 true (a6 5) (a6 6)))),(a6 5),(a6 6)]),(12,2,0x27294a5294a529ce72946728c631,[(a6 0),(a6 1),(a6 2),(a6 3),(a6 4),(yq (b4 0 false (a6 3) (b4 0 true (a6 5) (a6 6)))),(a6 5),(a6 6)])]
lemma ac7 : ∀ s∈lx,BinarySearch.look (lz 0) (mz 0) (pL (f9.map λ_=>16)) 14 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by
 intro s hs;simp only[lx,A8,B9,E1,F3] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · exact am0.down
 · exact am1.down
 · exact am2.down
 · exact am3.down
 · exact am4.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def al6 : PLift (BinarySearch.look1 (lz 0) (mz 0) (pL (f9.map λ_=>16)) 14 (13+1) 13 2 0x27294a5294a539ce7294e728c631 [(a6 0),(a6 1),(a6 2),(a6 3),(a6 4),(b4 0 true (a6 5) (a6 6)),(a6 5),(a6 6)]=false) := ⟨BinarySearch.look1_cut (Lq:=ly) (Lp:=lx) ac8 ac7 (by decide +kernel)⟩
def dt : List (ℕ × ℕ × ℕ × List W):=[(13,2,0x27294a5294a539ce7294e728c631,[(a6 0),(a6 1),(a6 2),(a6 3),(a6 4),(b4 0 true (a6 5) (a6 6)),(a6 5),(a6 6)])]
lemma wt : ∀ s∈dt,BinarySearch.look1 (lz 0) (mz 0) (pL (f9.map λ_=>16)) 14 14 s.1 s.2.1 s.2.2.1 s.2.2.2=false:=by intro s hs;simp only[dt,A8,B9,E1,F3] at hs;subst hs;exact al6.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ar8 : PLift (BinarySearch.chkSym [] f9 0 14 2 0x80000000000000000000000000000000000000000000 0=false):=⟨BinarySearch.rootCachedSym_cut (Lq:=dt) (Lp:=[]) wt (by simp) (by decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ar9 : PLift (BinarySearch.chkSym [] f9 0 14 2 0x20008000800020000020000000000080000400000000000000002000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def as0 : PLift (BinarySearch.chkSym [] f9 0 14 2 0x40000000000000012 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def as1 : PLift (BinarySearch.chkSym [] f9 0 14 2 0x200000000000000000000000000000000400100000000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def as2 : PLift (BinarySearch.chkSym [] f9 0 14 2 0x400000000000000000000020000000004000000000400000000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def as3 : PLift (BinarySearch.chkSym [] f9 0 14 2 0x40000000000000000000000004000100040000000001000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def as4 : PLift (BinarySearch.chkSym [] f9 0 14 2 0x1000000000000000000000400000000000 0=false):=⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def as5 : PLift (BinarySearch.chkSym [] f9 0 14 2 0x0 1=false):=⟨by decide +kernel⟩
def r2M : List (ℕ × ℕ):=[(0x80000000000000000000000000000000000000000000,0),(0x20008000800020000020000000000080000400000000000000002000,0),(0x40000000000000012,0),(0x200000000000000000000000000000000400100000000000000,0),(0x400000000000000000000020000000004000000000400000000000000,0),(0x40000000000000000000000004000100040000000001000,0),(0x1000000000000000000000400000000000,0),(0x0,1)]
lemma ah0 : bf r2M=true:=by decide +kernel
lemma aq0 : ∀ p∈r2M,BinarySearch.chkSym [] f9 0 14 2 p.1 p.2=false:=by
 intro p hp;simp only[r2M,A8,B9,E1,F3] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact ar8.down
 · exact ar9.down
 · exact as0.down
 · exact as1.down
 · exact as2.down
 · exact as3.down
 · exact as4.down
 · exact as5.down
lemma zv {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 2 S):False :=
 BinarySearch.rejectMinimumS2 (Q:=f9) (L:=15) u6 r6 v0 t8 am em (by decide +kernel) (by decide) (by decide)
  ut e d l5 r2M (i8 ah0).1 (i8 ah0).2 aq0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def as6 : PLift (BinarySearch.chkSym [] kh 0 14 3 Jh0 1=false):=⟨by decide +kernel⟩
def r3M : List (ℕ × ℕ):=[(Jh0,1)]
lemma ah1 : bf r3M=true:=by decide +kernel
lemma aq1 : ∀ p∈r3M,BinarySearch.chkSym [] kh 0 14 3 p.1 p.2=false:=by intro p hp;simp only[r3M,A8,B9,E1,F3] at hp;subst hp;exact as6.down
lemma zw {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 3 S):False :=
 BinarySearch.rejectMinimumS2 (Q:=kh) (L:=15) u6 r6 v0 t8 am em (by decide +kernel) (by decide) (by decide)
  uu e d l5 r3M (i8 ah1).1 (i8 ah1).2 aq1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def as7 : PLift (BinarySearch.chkSym [] ki 0 14 4 Jh0 1=false):=⟨by decide +kernel⟩
def r4M : List (ℕ × ℕ):=[(Jh0,1)]
lemma ah2 : bf r4M=true:=by decide +kernel
lemma aq2 : ∀ p∈r4M,BinarySearch.chkSym [] ki 0 14 4 p.1 p.2=false:=by intro p hp;simp only[r4M,A8,B9,E1,F3] at hp;subst hp;exact as7.down
lemma zy {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 4 S):False :=
 BinarySearch.rejectMinimumS2 (Q:=ki) (L:=15) u6 r6 v0 t8 am em (by decide +kernel) (by decide) (by decide)
  uv e d l5 r4M (i8 ah2).1 (i8 ah2).2 aq2
def nu:=pr (u5.map λ e=>(e.1,e.2 - 5)) 0
lemma uw : ∀ e∈nu,a5 5 e:=by intro e he;simp only[nu,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
lemma as8 : BinarySearch.chk [] nu 0 14 5 FF 1=false:=by decide +kernel
lemma zz {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 5 S):False :=
 y3 (Q:=nu) (L:=15) (by decide +kernel) (by decide) (by decide) uw e d (a0.of_sol l5) as8
def nv:=pr (u5.map λ e=>(e.1,e.2 - 6)) 0
lemma ux : ∀ e∈nv,a5 6 e:=by intro e he;simp only[nv,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
lemma as9 : BinarySearch.chk [] nv 0 14 6 FF 1=false:=by decide +kernel
lemma aa0 {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 6 S):False :=
 y3 (Q:=nv) (L:=15) (by decide +kernel) (by decide) (by decide) ux e d (a0.of_sol l5) as9
def nw:=pr (u5.map λ e=>(e.1,e.2 - 7)) 0
lemma uy : ∀ e∈nw,a5 7 e:=by intro e he;simp only[nw,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
lemma at0 : BinarySearch.chk [] nw 0 14 7 FF 1=false:=by decide +kernel
lemma aa1 {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 7 S):False :=
 y3 (Q:=nw) (L:=15) (by decide +kernel) (by decide) (by decide) uy e d (a0.of_sol l5) at0
def nz:=pr (u5.map λ e=>(e.1,e.2 - 8)) 0
lemma uz : ∀ e∈nz,a5 8 e:=by intro e he;simp only[nz,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
lemma at1 : BinarySearch.chk [] nz 0 14 8 FF 1=false:=by decide +kernel
lemma aa2 {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 8 S):False :=
 y3 (Q:=nz) (L:=15) (by decide +kernel) (by decide) (by decide) uz e d (a0.of_sol l5) at1
def pd:=pr (u5.map λ e=>(e.1,e.2 - 9)) 0
lemma vc : ∀ e∈pd,a5 9 e:=by intro e he;simp only[pd,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
lemma at2 : BinarySearch.chk [] pd 0 14 9 FF 1=false:=by decide +kernel
lemma aa3 {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 9 S):False :=
 y3 (Q:=pd) (L:=15) (by decide +kernel) (by decide) (by decide) vc e d (a0.of_sol l5) at2
def ic:=pr (u5.map λ e=>(e.1,e.2 - 10)) 0
lemma sf : ∀ e∈ic,a5 10 e:=by intro e he;simp only[ic,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
lemma ap5 : BinarySearch.chk [] ic 0 14 10 FF 1=false:=by decide +kernel
lemma xc {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 10 S):False :=
 y3 (Q:=ic) (L:=15) (by decide +kernel) (by decide) (by decide) sf e d (a0.of_sol l5) ap5
def ie:=pr (u5.map λ e=>(e.1,e.2 - 11)) 0
lemma sg : ∀ e∈ie,a5 11 e:=by intro e he;simp only[ie,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
lemma ap6 : BinarySearch.chk [] ie 0 14 11 FF 1=false:=by decide +kernel
lemma xd {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 11 S):False :=
 y3 (Q:=ie) (L:=15) (by decide +kernel) (by decide) (by decide) sg e d (a0.of_sol l5) ap6
def ig:=pr (u5.map λ e=>(e.1,e.2 - 12)) 0
lemma sh : ∀ e∈ig,a5 12 e:=by intro e he;simp only[ig,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
lemma ap7 : BinarySearch.chk [] ig 0 14 12 FF 1=false:=by decide +kernel
lemma xe {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 12 S):False :=
 y3 (Q:=ig) (L:=15) (by decide +kernel) (by decide) (by decide) sh e d (a0.of_sol l5) ap7
def ii:=pr (u5.map λ e=>(e.1,e.2 - 13)) 0
lemma si : ∀ e∈ii,a5 13 e:=by intro e he;simp only[ii,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
lemma ap8 : BinarySearch.chk [] ii 0 14 13 FF 1=false:=by decide +kernel
lemma xf {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 13 S):False :=
 y3 (Q:=ii) (L:=15) (by decide +kernel) (by decide) (by decide) si e d (a0.of_sol l5) ap8
def ij:=pr (u5.map λ e=>(e.1,e.2 - 14)) 0
lemma sj : ∀ e∈ij,a5 14 e:=by intro e he;simp only[ij,pr] at he;obtain⟨x,hx,rfl⟩:=B2.1 (A9 he);exact b5 (d5 x hx)
lemma ap9 : BinarySearch.chk [] ij 0 14 14 FF 1=false:=by decide +kernel
lemma xg {S:Finset ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 14 S):False :=
 y3 (Q:=ij) (L:=15) (by decide +kernel) (by decide) (by decide) sj e d (a0.of_sol l5) ap9
lemma xi (t:ℕ)(h:2≤ t)(j:t< 15){S:I ℕ}(e:(S:Set ℕ)⊆WZ [] 0)(d:Live Z0 (mz 0) (tz 0) 14 t S):False:=by
 interval_cases t
 · exact zv e d
 · exact zw e d
 · exact zy e d
 · exact zz e d
 · exact aa0 e d
 · exact aa1 e d
 · exact aa2 e d
 · exact aa3 e d
 · exact xc e d
 · exact xd e d
 · exact xe e d
 · exact xf e d
 · exact xg e d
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
lemma m7 {S:Set ℕ}{w:Y ℕ}(e:∀ x∈w,x∈S)(d:0∈S)(i:ℕ):w.getD i 0∈S:=by
 rw[List.getD_eq_getElem?_getD]
 by_cases h:i< w.length
 · rw[List.getElem?_eq_getElem h];exact e _ (List.getElem_mem h)
 · rw[List.getElem?_eq_none (by omega)];exact d
lemma ex_sol {T:ℕ}(k:Y Gate):∀ (w:Y ℕ) (S:Set ℕ),(∀ x∈w,x∈S)->0∈S->m∈S -> (∀ g∈k,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> (∃ i,(ex m k w).getD i 0=T)->Sol Z0 m T k.length S:=by
 induction k with
 | nil =>rintro w S hw h0 _ _ ⟨i,rfl⟩;exact .done (m7 hw h0 i)
 | cons g k ih =>
  intro w S hw h0 hm hg hT;have n:=λ x hx=>hg x (C5 _ hx);have rd:=λ i=>m7 hw h0 i
  have e:gv m w g∈S->Sol Z0 m T (g :: k).length S:=λ h =>
   (ih (w++[gv m w g]) S (λ x hx=>by
    simp only[C3,B9] at hx
    rcases hx with hx|rfl
    · exact hw x hx
    · exact h) h0 hm n hT).mono (by simp) J3
  have go:Sol Z0 m T k.length (insert (gv m w g) S):=ih (w++[gv m w g]) _ (λ x hx=>by
    simp only[C3,B9] at hx
    rcases hx with hx|rfl
    · exact A5 (hw x hx)
    · exact A4 rfl) (A5 h0) (A5 hm) n hT
  obtain⟨t,u⟩:=hg g F2;obtain⟨o,l⟩:=g;simp only[B7,D4] at t
  rcases t with rfl|rfl|rfl
  · match l with
    | []=>exact e hm
    | [i]=>exact e (rd i)
    | i :: j :: _=>exact .bi (d:=false) (rd i) (rd j) (fw _ _ _) go
  · match l with
    | []=>exact e h0
    | [i]=>exact e (rd i)
    | i :: j :: _=>exact .bi (d:=true) (rd i) (rd j) (fw _ _ _) go
  · match l with
    | []=>exact e hm
    | i :: _=>exact .un (rd i) go
lemma ak2 {w:Y ℕ}(d:∀ x∈w,x&&&m=x)(g:Gate):gv m w g&&&m=gv m w g:=by
 have rd:∀ i,w.getD i 0&&&m=w.getD i 0:=λ i=>m7 (S:={x|x&&&m=x}) d (by simp) i;unfold gv
 split
 · simp
 · exact rd _
 · rw[C0,rd]
 · simp
 · exact rd _
 · rw[Nat.and_or_distrib_right,rd,rd]
 · simp
 · rw[bh (C2 m),rd]
 · simp
lemma tj {d:Y Gate}:∀ {w:Y ℕ},(∀ x∈w,x&&&m=x)->∀ x∈ex m d w,x&&&m=x:=by
 induction d with
 | nil=>intro w hw;exact hw
 | cons g d ih =>
  intro w hw;refine ih (w:=w++[gv m w g]) λ x hx=>?_;simp only[C3,B9] at hx
  rcases hx with hx|rfl
  · exact hw x hx
  · exact ak2 m hw g
lemma di (w:Y ℕ)(b i:ℕ):(w.map (λ x=>x.testBit b)).getD i false=(w.getD i 0).testBit b:=by
 rw[List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
 cases w[i]?<;>simp
lemma ak1 {b:ℕ}(hb:m.testBit b=true)(w:Y ℕ)(g:Gate)(hg:g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) : (gv m w g).testBit b=g.op.eval (g.inputs.map λ i=>(w.map (λ x=>x.testBit b)).getD i false):=by
 have e1:∀ l,GateOp.and.eval l=l.all id:=λ_=>rfl;have e2:∀ l,GateOp.or.eval l=l.any id:=λ_=>rfl;have e3:∀ l,GateOp.not.eval l=!(l.headD false):=λ_=>rfl;obtain⟨o,l⟩:=g;obtain⟨e,d⟩:=hg;simp only[di];simp only[B7,D4] at e;simp only at d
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
lemma tg {b:ℕ}(hb:m.testBit b=true)(d:Y Gate):∀ (w:Y ℕ), (∀ g∈d,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> (ex m d w).map (λ x=>x.testBit b) = d.foldl (λ w g=>w++[g.op.eval (g.inputs.map λ i=>w.getD i false)]) (w.map (λ x=>x.testBit b)):=by
 induction d with
 | nil=>intro w _;rfl
 | cons g d ih =>intro w hg;rw[List.foldl_cons,<-ak1 m hb w g (hg g F2)];have:=ih (w++[gv m w g]) (λ x hx=>hg x (C5 _ hx));rw[K8] at this;exact this
end circuit
def f (x:Fin 7->Bool):Bool:=!(((((((((((x 1&&x 2)&&x 3)||((x 0&&x 3)&&x 4))||((x 0&&x 1)&&x 5))||(((x 0&&x 2)&&x 4)&&x 5))||(((x 1&&x 2)&&x 4)&&x 5))||((x 0&&x 2)&&x 6))||(((x 0&&x 1)&&x 4)&&x 6))||(((x 1&&x 2)&&x 4)&&x 6))||(((x 0&&x 3)&&x 5)&&x 6)))
def EF : ℕ:=((((((((((rawP.getD 1 0&&&rawP.getD 2 0)&&&rawP.getD 3 0)|||((rawP.getD 0 0&&&rawP.getD 3 0)&&&rawP.getD 4 0))|||((rawP.getD 0 0&&&rawP.getD 1 0)&&&rawP.getD 5 0))|||(((rawP.getD 0 0&&&rawP.getD 2 0)&&&rawP.getD 4 0)&&&rawP.getD 5 0))|||(((rawP.getD 1 0&&&rawP.getD 2 0)&&&rawP.getD 4 0)&&&rawP.getD 5 0))|||((rawP.getD 0 0&&&rawP.getD 2 0)&&&rawP.getD 6 0))|||(((rawP.getD 0 0&&&rawP.getD 1 0)&&&rawP.getD 4 0)&&&rawP.getD 6 0))|||(((rawP.getD 1 0&&&rawP.getD 2 0)&&&rawP.getD 4 0)&&&rawP.getD 6 0))|||(((rawP.getD 0 0&&&rawP.getD 3 0)&&&rawP.getD 5 0)&&&rawP.getD 6 0))^^^mz 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma yt : EF&&&mz 0=tz 0:=by decide +kernel
lemma ab8 : rawP.length=7:=rfl
lemma ke (b:ℕ):C7 (λ v:Fin 7=>(rawP.getD v.val 0).testBit b)=rawP.map (λ x=>x.testBit b):=by
 apply List.ext_getElem
 · simp[ab8]
 · intro i h1 h2;have:i< rawP.length:=by simpa using h2
   rw[List.getElem_ofFn,List.getElem_map,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem this];rfl
lemma zk (k:ℕ)(d:(mz 0).testBit k=true):EF.testBit k=f (λ v:Fin 7=>(rawP.getD v.val 0).testBit k):=by simp only[f,EF,B6,C6,A2,d,Bool.xor_true]<;>rfl
theorem ah6 (D:PEqualNP.CircuitLowerBounds.Circuit)(hD:PEqualNP.MetaComplexity.FanInTwo D)(hf:∀ y:Fin 7->J,D.eval (C7 y)=f y) : Sol Z0 (mz 0) (tz 0) D.size (C (mz 0) (WZ [] 0)):=by
 obtain⟨e,u⟩:=D;let z:ℕ->Fin 7->J:=λ k v=>(rawP.getD v.val 0).testBit k;let d:Y ℕ:=rawP.map (·&&&mz 0)
 have t:∀ x∈d,x&&&mz 0=x:=by intro x hx;simp only[d,B2] at hx;obtain⟨w,_,rfl⟩:=hx;rw[C0,C2]
 have n:∀ x∈d,x∈C (mz 0) (WZ [] 0):=by intro x hx;simp only[d,B2] at hx;obtain⟨w,hw,rfl⟩:=hx;exact A4 ⟨w,by simp[u9,hw],rfl⟩
 have j:∀ k,(mz 0).testBit k=true->d.map (λ x=>x.testBit k)=C7 (z k):=by intro k hk;simp only[d,J6,Function.comp_def,A2,hk,E6];rw[ke]
 have h1:(ex (mz 0) e d).getD u 0=tz 0:=by
  rw[<-yt];have h2:∀ x∈ex (mz 0) e d,x&&&mz 0=x:=tj (mz 0) t;have h0:=m7 (S:={x|x&&&mz 0=x}) h2 (by simp) u;apply A7;intro k;have e1:=congrArg (λ x=>x.testBit k) h0;simp only[A2] at e1;rw[<-e1,A2]
  cases hk:(mz 0).testBit k with
  | false=>simp
  | true =>
   simp only[E6];rw[<-di,tg (mz 0) hk e d hD,j k hk];have h:=hf (z k)
   change(e.foldl (λ w g=>w++[g.op.eval (g.inputs.map λ i=>w.getD i false)])
    (C7 (z k))).getD u false=f (z k) at h
   rw[h];exact(zk k hk).symm
 exact ex_sol (mz 0) e d (C (mz 0) (WZ [] 0))
  n (A5 (Set.mem_insert _ _)) (A5 (M0 _ rfl))
  hD ⟨u,h1⟩
lemma ti {T:ℕ}(m:ℕ)(gs:Y Gate):∀ (w:Y ℕ) (S:Set ℕ), (∀ x∈w,x∈S)->0∈S->m∈S -> (∀ g∈gs,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> (∃ g∈gs,g.op=GateOp.not) -> (∃ i,(ex m gs w).getD i 0=T) -> Sol Z0 m T (gs.length - 1) S∨∃ t,1≤ t∧∃ S0:I ℕ,(S0:Set ℕ)⊆S∧Live Z0 m T gs.length t S0:=by
 induction gs with
 | nil=>intro _ _ _ _ _ _ hnot;simp at hnot
 | cons g gs ih =>
  intro w S hw h0 hm hg hnot hT;have h4:=λ x hx=>hg x (C5 _ hx);have rd:=λ i=>m7 hw h0 i
  have n:gv m w g∈S->∀ x∈w++[gv m w g],x∈S:=λ h x hx=>by
   simp only[C3,B9] at hx;rcases hx with hx|rfl;exact hw x hx;exact h
  have v:∀ x∈w++[gv m w g],x∈insert (gv m w g) S:=λ x hx=>by
   simp only[C3,B9] at hx;rcases hx with hx|rfl;exact A5 (hw x hx);exact A4 rfl
  obtain⟨h9,q0⟩:=hg g F2;obtain⟨o,l⟩:=g;simp only[B7,D4] at h9
  rcases h9 with rfl|rfl|rfl
  · have u:∃ g'∈gs,g'.op=GateOp.not:=by
     rcases hnot with ⟨g',hg',ho⟩;simp only[A8] at hg';rcases hg' with rfl|hg';simp at ho;exact⟨g',hg',ho⟩
    match l with
    | []=>exact A4 (ex_sol m gs (w++[gv m w ⟨.and,[]⟩]) S (n hm) h0 hm h4 hT)
    | [i]=>exact A4 (ex_sol m gs (w++[gv m w ⟨.and,[i]⟩]) S (n (rd i)) h0 hm h4 hT)
    | i :: j :: _ =>
     rcases ih (w++[gv m w ⟨.and,i :: j :: _⟩]) (insert (op false (w.getD i 0) (w.getD j 0)) S) v (A5 h0) (A5 hm) h4 u hT with hs|⟨t,ht,S1,z,h5⟩
     · exact A4 ((Sol.bi (d:=false) (rd i) (rd j) (fw _ _ _) hs).mono (by cases gs<;>simp at u⊢) J3)
     · by_cases hz:op false (w.getD i 0) (w.getD j 0)∈S1
       · by_cases h6:w.getD i 0=w.getD j 0
         · have h3:(S1:Set ℕ)⊆S:=λ x hx=>(z hx).elim (λ e=>by subst e;rw[h6,x5];exact rd j) id
           exact A4 (h5.sol.mono le_rfl h3)
         · refine A5 ⟨t,ht,insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op false (w.getD i 0) (w.getD j 0)))),?_,Live.bi h6 (fw _ _ _) (by rwa[C4 hz])⟩;intro x hx;simp at hx;rcases hx with rfl|rfl|⟨h1,h2⟩;exact rd i;exact rd j;exact(z h1).resolve_left h2
       · exact A4 (h5.sol.mono le_rfl (λ x hx=>(z hx).resolve_left (λ e=>hz (e ▸ hx))))
  · have u:∃ g'∈gs,g'.op=GateOp.not:=by
     rcases hnot with ⟨g',hg',ho⟩;simp only[A8] at hg';rcases hg' with rfl|hg';simp at ho;exact⟨g',hg',ho⟩
    match l with
    | []=>exact A4 (ex_sol m gs (w++[gv m w ⟨.or,[]⟩]) S (n h0) h0 hm h4 hT)
    | [i]=>exact A4 (ex_sol m gs (w++[gv m w ⟨.or,[i]⟩]) S (n (rd i)) h0 hm h4 hT)
    | i :: j :: _ =>
     rcases ih (w++[gv m w ⟨.or,i :: j :: _⟩]) (insert (op true (w.getD i 0) (w.getD j 0)) S) v (A5 h0) (A5 hm) h4 u hT with hs|⟨t,ht,S1,z,h5⟩
     · exact A4 ((Sol.bi (d:=true) (rd i) (rd j) (fw _ _ _) hs).mono (by cases gs<;>simp at u⊢) J3)
     · by_cases hz:op true (w.getD i 0) (w.getD j 0)∈S1
       · by_cases h6:w.getD i 0=w.getD j 0
         · have h3:(S1:Set ℕ)⊆S:=λ x hx=>(z hx).elim (λ e=>by subst e;rw[h6,x5];exact rd j) id
           exact A4 (h5.sol.mono le_rfl h3)
         · refine A5 ⟨t,ht,insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op true (w.getD i 0) (w.getD j 0)))),?_,Live.bi h6 (fw _ _ _) (by rwa[C4 hz])⟩;intro x hx;simp at hx;rcases hx with rfl|rfl|⟨h1,h2⟩;exact rd i;exact rd j;exact(z h1).resolve_left h2
       · exact A4 (h5.sol.mono le_rfl (λ x hx=>(z hx).resolve_left (λ e=>hz (e ▸ hx))))
  · match l with
    | []=>exact A4 (ex_sol m gs (w++[gv m w ⟨.not,[]⟩]) S (n hm) h0 hm h4 hT)
    | i :: _ =>
     have go:=ex_sol m gs (w++[gv m w ⟨.not,i :: _⟩]) (insert (w.getD i 0^^^m) S) v (A5 h0) (A5 hm) h4 hT;obtain⟨k,hk,t,S1,z,h5⟩:=go.live
     by_cases hz:w.getD i 0^^^m∈S1
     · have h3:((insert (w.getD i 0) (S1.erase (w.getD i 0^^^m)):I ℕ):Set ℕ)⊆S:=by
        intro x hx;simp at hx;rcases hx with rfl|⟨h1,h2⟩;exact rd i;exact(z h1).resolve_left h2
       have h8:Live Z0 m T (k+1) (t+1) (insert (w.getD i 0) (S1.erase (w.getD i 0^^^m))):=Live.un (by rwa[C4 hz])
       by_cases h7:k=gs.length
       · subst h7;exact A5 ⟨t+1,by omega,_,h3,h8⟩
       · exact A4 (h8.sol.mono (by simp;omega) h3)
     · exact A4 (h5.sol.mono (by simp;omega) (λ x hx=>(z hx).resolve_left (λ e=>hz (e ▸ hx))))
section dual7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def g5 : GateOp->Bool
 | .not=>true
 | _=>false
lemma au (o:GateOp):g5 o=true ↔ o=.not:=by cases o<;>simp[g5]
def dm (gs:List Gate):Prop:=∀ g∈gs,g.op≠.not
def b6 (gs:List Gate)(w:List Bool):List Bool := gs.foldl (λ acc g=>acc++[g.op.eval (g.inputs.map λ i=>acc.getD i false)]) w
lemma t9 (d e:Y Gate)(w:Y J) : b6 (d++e) w=b6 e (b6 d w):=List.foldl_append
lemma b9 {α:Type}(a b:Y α)(d:α)(i:ℕ) : (a++b).getD i d=if i< a.length then a.getD i d else b.getD (i - a.length) d:=by
 simp only[List.getD_eq_getElem?_getD,List.getElem?_append]
 split_ifs<;>rfl
lemma ng (o:GateOp)(n:o=.and∨o=.or)(k e:Y J)(j:k.length=e.length)(d:∀ i,k.getD i false≤ e.getD i false):o.eval k≤ o.eval e:=by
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
lemma d6 (d:Y Gate)(e:∀ g∈d,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp))(n:dm d):∀ (w1 w2:Y J),w1.length=w2.length -> (∀ i,w1.getD i false≤ w2.getD i false) -> (b6 d w1).length=(b6 d w2).length ∧ ∀ i,(b6 d w1).getD i false≤ (b6 d w2).getD i false:=by
 induction d with
 | nil=>intro w1 w2 hl hle;exact⟨hl,hle⟩
 | cons g d ih =>
  intro w1 w2 hl hle;have hg:=e g F2;have t:g.op≠.not:=n g F2
  have ho:g.op=.and∨g.op=.or:=by
   simp only[B7,D4] at hg
   rcases hg with h|h|h
   · exact A4 h
   · exact A5 h
   · exact absurd h t
  have j:g.op.eval (g.inputs.map λ i=>w1.getD i false)≤ g.op.eval (g.inputs.map λ i=>w2.getD i false):=by
   apply ng g.op ho _ _ (by simp);intro i
   by_cases hi:i< g.inputs.length
   · simp only[List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,L8];exact hle _
   · have h1:(g.inputs.map λ i=>w1.getD i false)[i]?=none:=List.getElem?_eq_none (by simpa using hi);have h2:(g.inputs.map λ i=>w2.getD i false)[i]?=none:=List.getElem?_eq_none (by simpa using hi);rw[List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,h1,h2]
  refine ih (λ x hx=>e x (C5 _ hx)) (λ x hx=>n x (C5 _ hx))
   _ _ (by simp[hl]) (λ i=>?_)
  rw[b9,b9,hl]
  split_ifs with hlt
  · exact hle i
  · cases (i - w2.length) with
    | zero=>simpa using j
    | succ k=>simp
lemma kq {T:ℕ}(m:ℕ)(v:Y Gate):∀ (w:Y ℕ) (S:Set ℕ), (∀ x∈w,x∈S)->0∈S->m∈S -> (∀ g∈v,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> dm v -> (∃ i,(ex m v w).getD i 0=T) -> ∃ q≤ v.length,Steps m T q 0 S:=by
 induction v with
 | nil =>intro w S hw h0 _ _ _ ⟨i,hi⟩;exact⟨0,le_rfl,.done (hi ▸ m7 hw h0 i)⟩
 | cons g v ih =>
  intro w S hw h0 hm hg hnn hT;have u:=λ x hx=>hg x (C5 _ hx);have n:dm v:=λ x hx=>hnn x (C5 _ hx);have rd:=λ i=>m7 hw h0 i
  have e:gv m w g∈S->∀ x∈w++[gv m w g],x∈S:=λ h x hx=>by
   simp only[C3,B9] at hx;rcases hx with hx|rfl;exact hw x hx;exact h
  have t:∀ x∈w++[gv m w g],x∈insert (gv m w g) S:=λ x hx=>by
   simp only[C3,B9] at hx;rcases hx with hx|rfl;exact A5 (hw x hx);exact A4 rfl
  obtain⟨z,h2⟩:=hg g F2;have h1:g.op≠.not:=hnn g F2;obtain⟨o,l⟩:=g;simp only[B7,D4] at z
  rcases z with rfl|rfl|rfl
  · match l with
    | [] =>obtain⟨q,hq,k⟩:=ih (w++[gv m w ⟨.and,[]⟩]) S (e hm) h0 hm u n hT;exact⟨q,by simp;omega,k⟩
    | [i] =>obtain⟨q,hq,k⟩:=ih (w++[gv m w ⟨.and,[i]⟩]) S (e (rd i)) h0 hm u n hT;exact⟨q,by simp;omega,k⟩
    | i :: j :: _ =>obtain⟨q,hq,k⟩:=ih (w++[gv m w ⟨.and,i :: j :: _⟩]) (insert (op false (w.getD i 0) (w.getD j 0)) S) t (A5 h0) (A5 hm) u n hT;exact⟨q+1,by simp;omega,.bi (d:=false) (rd i) (rd j) k⟩
  · match l with
    | [] =>obtain⟨q,hq,k⟩:=ih (w++[gv m w ⟨.or,[]⟩]) S (e h0) h0 hm u n hT;exact⟨q,by simp;omega,k⟩
    | [i] =>obtain⟨q,hq,k⟩:=ih (w++[gv m w ⟨.or,[i]⟩]) S (e (rd i)) h0 hm u n hT;exact⟨q,by simp;omega,k⟩
    | i :: j :: _ =>obtain⟨q,hq,k⟩:=ih (w++[gv m w ⟨.or,i :: j :: _⟩]) (insert (op true (w.getD i 0) (w.getD j 0)) S) t (A5 h0) (A5 hm) u n hT;exact⟨q+1,by simp;omega,.bi (d:=true) (rd i) (rd j) k⟩
  · exact absurd rfl h1
lemma th {T:ℕ}(m:ℕ)(n:Y Gate):∀ (w:Y ℕ) (S:Set ℕ), (∀ x∈w,x∈S)->0∈S->m∈S -> (∀ g∈n,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2) -> (2≤ (n.filter (λ g=>g5 g.op)).length) -> (∃ i,(ex m n w).getD i 0=T) -> Sol Z0 m T (n.length - 1) S∨∃ t,2≤ t∧∃ S0:I ℕ,(S0:Set ℕ)⊆S∧Live Z0 m T n.length t S0:=by
 induction n with
 | nil=>intro _ _ _ _ _ _ h2;simp at h2
 | cons g n ih =>
  intro w S hw h0 hm hg h2 hT;have v:=λ x hx=>hg x (C5 _ hx);have rd:=λ i=>m7 hw h0 i
  have k:gv m w g∈S->∀ x∈w++[gv m w g],x∈S:=λ h x hx=>by
   simp only[C3,B9] at hx;rcases hx with hx|rfl;exact hw x hx;exact h
  have u:∀ x∈w++[gv m w g],x∈insert (gv m w g) S:=λ x hx=>by
   simp only[C3,B9] at hx;rcases hx with hx|rfl;exact A5 (hw x hx);exact A4 rfl
  obtain⟨h8,q0⟩:=hg g F2;obtain⟨o,l⟩:=g;simp only[B7,D4] at h8
  rcases h8 with rfl|rfl|rfl
  · have h7:2≤ (n.filter (λ g=>g5 g.op)).length:=by simpa[g5] using h2
    have z:1≤ n.length:=by have:=List.length_filter_le (λ g:Gate=>g5 g.op) n;omega
    match l with
    | []=>exact A4 (ex_sol m n (w++[gv m w ⟨.and,[]⟩]) S (k hm) h0 hm v hT)
    | [i]=>exact A4 (ex_sol m n (w++[gv m w ⟨.and,[i]⟩]) S (k (rd i)) h0 hm v hT)
    | i :: j :: _ =>
     rcases ih (w++[gv m w ⟨.and,i :: j :: _⟩]) (insert (op false (w.getD i 0) (w.getD j 0)) S) u (A5 h0) (A5 hm) v h7 hT with hs|⟨t,ht,S1,hS1,hl1⟩
     · exact A4 ((Sol.bi (d:=false) (rd i) (rd j) (fw _ _ _) hs).mono (by simp;omega) J3)
     · by_cases hz:op false (w.getD i 0) (w.getD j 0)∈S1
       · by_cases h3:w.getD i 0=w.getD j 0
         · have h6:(S1:Set ℕ)⊆S:=λ x hx=>(hS1 hx).elim (λ e=>by subst e;rw[h3,x5];exact rd j) id
           exact A4 (hl1.sol.mono le_rfl h6)
         · refine A5 ⟨t,ht,insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op false (w.getD i 0) (w.getD j 0)))),?_,Live.bi h3 (fw _ _ _) (by rwa[C4 hz])⟩;intro x hx;simp at hx;rcases hx with rfl|rfl|⟨h1,h2⟩;exact rd i;exact rd j;exact(hS1 h1).resolve_left h2
       · exact A4 (hl1.sol.mono le_rfl (λ x hx=>(hS1 hx).resolve_left (λ e=>hz (e ▸ hx))))
  · have h7:2≤ (n.filter (λ g=>g5 g.op)).length:=by simpa[g5] using h2
    have z:1≤ n.length:=by have:=List.length_filter_le (λ g:Gate=>g5 g.op) n;omega
    match l with
    | []=>exact A4 (ex_sol m n (w++[gv m w ⟨.or,[]⟩]) S (k h0) h0 hm v hT)
    | [i]=>exact A4 (ex_sol m n (w++[gv m w ⟨.or,[i]⟩]) S (k (rd i)) h0 hm v hT)
    | i :: j :: _ =>
     rcases ih (w++[gv m w ⟨.or,i :: j :: _⟩]) (insert (op true (w.getD i 0) (w.getD j 0)) S) u (A5 h0) (A5 hm) v h7 hT with hs|⟨t,ht,S1,hS1,hl1⟩
     · exact A4 ((Sol.bi (d:=true) (rd i) (rd j) (fw _ _ _) hs).mono (by simp;omega) J3)
     · by_cases hz:op true (w.getD i 0) (w.getD j 0)∈S1
       · by_cases h3:w.getD i 0=w.getD j 0
         · have h6:(S1:Set ℕ)⊆S:=λ x hx=>(hS1 hx).elim (λ e=>by subst e;rw[h3,x5];exact rd j) id
           exact A4 (hl1.sol.mono le_rfl h6)
         · refine A5 ⟨t,ht,insert (w.getD i 0) (insert (w.getD j 0) (S1.erase (op true (w.getD i 0) (w.getD j 0)))),?_,Live.bi h3 (fw _ _ _) (by rwa[C4 hz])⟩;intro x hx;simp at hx;rcases hx with rfl|rfl|⟨h1,h2⟩;exact rd i;exact rd j;exact(hS1 h1).resolve_left h2
       · exact A4 (hl1.sol.mono le_rfl (λ x hx=>(hS1 hx).resolve_left (λ e=>hz (e ▸ hx))))
  · have h5:∃ g'∈n,g'.op=GateOp.not:=by
     have h4:1≤ (n.filter (λ g=>g5 g.op)).length:=by simpa[g5] using h2
     have h9:n.filter (λ g=>g5 g.op)≠[]:=by intro he;rw[he] at h4;simp at h4
     obtain⟨g',hg'⟩:=List.exists_mem_of_ne_nil _ h9;rw[D6] at hg';exact⟨g',hg'.1,(au g'.op).1 hg'.2⟩
    have z:1≤ n.length:=by obtain⟨g',hg',_⟩:=h5;exact List.length_pos_of_mem hg'
    match l with
    | []=>exact A4 (ex_sol m n (w++[gv m w ⟨.not,[]⟩]) S (k hm) h0 hm v hT)
    | i :: _ =>
     rcases ti m n (w++[gv m w ⟨.not,i :: _⟩]) (insert (w.getD i 0^^^m) S) u (A5 h0) (A5 hm) v h5 hT with hs|⟨t,ht,S1,hS1,hl1⟩
     · exact A4 ((Sol.un (rd i) hs).mono (by simp;omega) J3)
     · by_cases hz:w.getD i 0^^^m∈S1
       · refine A5 ⟨t+1,by omega,insert (w.getD i 0) (S1.erase (w.getD i 0^^^m)),?_,Live.un (by rwa[C4 hz])⟩;intro x hx;simp at hx;rcases hx with rfl|⟨h1,h2⟩;exact rd i;exact(hS1 h1).resolve_left h2
       · exact A4 (hl1.sol.mono le_rfl (λ x hx=>(hS1 hx).resolve_left (λ e=>hz (e ▸ hx))))
lemma gd (e:Y Gate) : dm e ∨ (∃ pre l post,e=pre++⟨.not,l⟩ :: post∧dm pre∧dm post) ∨ 2≤ (e.filter (λ g=>g5 g.op)).length:=by
 induction e with
 | nil=>exact A4 (λ_ h=>nomatch h)
 | cons g e ih =>
  by_cases d:g.op=.not
  · rcases g with ⟨o,l⟩;simp only at d;subst d
    rcases ih with h0|⟨pre,l2,post,rfl,_,_⟩|h2
    · exact A5 (A4 ⟨[],l,e,rfl,(λ_ h=>nomatch h),h0⟩)
    · right;right;have h1:g5 (Gate.mk .not l).op=true:=rfl;have j:g5 (Gate.mk .not l2).op=true:=rfl;rw[D1,h1,List.filter_append,D1,j];simp only[J0,G6,H2];omega
    · right;right;have h1:g5 (Gate.mk .not l).op=true:=rfl;rw[D1,h1];simp only[J0,G6];omega
  · have k:g5 g.op=false:=by cases h:g5 g.op;rfl;exact absurd ((au _).1 h) d
    rcases ih with h0|⟨pre,l,post,rfl,hpre,hpost⟩|h2
    · left;intro x hx;rcases A8.1 hx with rfl|hx;exact d;exact h0 x hx
    · right;left;refine⟨g :: pre,l,post,rfl,?_,hpost⟩;intro x hx;rcases A8.1 hx with rfl|hx;exact d;exact hpre x hx
    · right;right;simp only[D1,k];exact h2
lemma du {f:(Fin 7->J)->J}{d j:Y Gate}{l:Y ℕ}{o:ℕ}(q2:FanInTwo ⟨d++⟨.not,l⟩ :: j,o⟩)(h2:dm d)(t:dm j)(hf:∀ x:Fin 7->J,Circuit.eval ⟨d++⟨.not,l⟩ :: j,o⟩ (C7 x)=f x)(h8:f (λ_=>false)=true)(h9:f (λ_=>true)=false) : ∃ src:ℕ,∀ x:Fin 7->J,(b6 d (C7 x)).getD src false=!(f x):=by
 have q0:∀ g∈d,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) :=λ g hg=>(q2 g (F7 _ hg)).1
 have h5:∀ g∈j,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) :=λ g hg=>(q2 g (H5 _ (C5 _ hg))).1
 have q6:∀ x:Fin 7->J,(b6 (d++⟨.not,l⟩ :: j) (C7 x)).getD o false=f x:=hf
 have n:∀ (x y:Fin 7->J),(∀ i,x i≤ y i) ->
   (C7 x).length=(C7 y).length∧∀ i,(C7 x).getD i false≤ (C7 y).getD i false:=by
  intro x y hxy;refine⟨by simp,λ i=>?_⟩
  by_cases hi:i< 7
  · simp only[List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi,↓reduceDIte,L8];exact hxy ⟨i,hi⟩
  · simp[List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi]
 match l with
 | [] =>
  exfalso;have h4:=n (λ_=>false) (λ_=>true) (λ_=>by decide)
  obtain⟨a1,h7⟩:=d6 d q0 h2 _ _ h4.1 h4.2
  have h3:∀ i,(b6 d (C7 (λ_:Fin 7=>false))++[true]).getD i false ≤
    (b6 d (C7 (λ_:Fin 7=>true))++[true]).getD i false:=by
   intro i;rw[b9,b9,a1]
   split_ifs
   · exact h7 i
   · exact le_refl _
  have v:=(d6 j h5 t _ _ (by simp only[H2,a1]) h3).2 o
  have e0:(b6 j (b6 d (C7 (λ_:Fin 7=>false))++[true])).getD o false=true:=by have:=q6 (λ_=>false);rw[t9] at this;simpa[b6,GateOp.eval,h8] using this
  have e1:(b6 j (b6 d (C7 (λ_:Fin 7=>true))++[true])).getD o false=false:=by have:=q6 (λ_=>true);rw[t9] at this;simpa[b6,GateOp.eval,h9] using this
  rw[e0,e1] at v;exact absurd v (by decide)
 | src :: lrest =>
  refine⟨src,λ x=>?_⟩;let u:(Fin 7->J)->J:=λ y=>(b6 d (C7 y)).getD src false
  have e:∀ y:Fin 7->J,(b6 j (b6 d (C7 y)++[!(u y)])).getD o false=f y:=by intro y;have:=q6 y;rw[t9] at this;simpa[b6,GateOp.eval,u] using this
  have q7:=n (λ_=>false) x (λ_=>by cases x _<;>decide)
  have b1:=n x (λ_=>true) (λ_=>by cases x _<;>decide)
  have h4:=n (λ_=>false) (λ_=>true) (λ_=>by decide)
  obtain⟨q3,a2⟩:=d6 d q0 h2 _ _ q7.1 q7.2;obtain⟨q4,a3⟩:=d6 d q0 h2 _ _ b1.1 b1.2;obtain⟨h0,h6⟩:=d6 d q0 h2 _ _ h4.1 h4.2
  have b0:u (λ_=>false)=false:=by
   by_contra h;have a4:u (λ_=>false)=true:=by cases hu:u (λ_=>false);exact absurd hu h;rfl
   have b2:u (λ_=>true)=true:=by
    have h1:=h6 src;change u (λ_=>false)≤ u (λ_=>true) at h1;rw[a4] at h1
    cases hu:u (λ_=>true);rw[hu] at h1;exact absurd h1 (by decide);rfl
   have z:∀ i,(b6 d (C7 (λ_:Fin 7=>false))++[!(u (λ_=>false))]).getD i false ≤
     (b6 d (C7 (λ_:Fin 7=>true))++[!(u (λ_=>true))]).getD i false:=by
    intro i;rw[b9,b9,h0,a4,b2]
    split_ifs
    · exact h6 i
    · exact le_refl _
   have k:=(d6 j h5 t _ _ (by simp only[H2,K5,h0]) z).2 o;rw[e,e,h8,h9] at k;exact absurd k (by decide)
  have b3:u (λ_=>true)=true:=by
   by_contra h;have q8:u (λ_=>true)=false:=by cases hu:u (λ_=>true);rfl;exact absurd hu h
   have z:∀ i,(b6 d (C7 (λ_:Fin 7=>false))++[!(u (λ_=>false))]).getD i false ≤
     (b6 d (C7 (λ_:Fin 7=>true))++[!(u (λ_=>true))]).getD i false:=by
    intro i;rw[b9,b9,h0,b0,q8]
    split_ifs
    · exact h6 i
    · exact le_refl _
   have k:=(d6 j h5 t _ _ (by simp only[H2,K5,h0]) z).2 o;rw[e,e,h8,h9] at k;exact absurd k (by decide)
  cases q1:u x with
  | false =>
   have z:∀ i,(b6 d (C7 (λ_:Fin 7=>false))++[!(u (λ_=>false))]).getD i false ≤
     (b6 d (C7 x)++[!(u x)]).getD i false:=by
    intro i;rw[b9,b9,q3,b0,q1]
    split_ifs
    · exact a2 i
    · exact le_refl _
   have k:=(d6 j h5 t _ _ (by simp only[H2,K5,q3]) z).2 o;rw[e,e,h8] at k
   cases q5:f x
   · rw[q5] at k;exact absurd k (by decide)
   · exact q1
  | true =>
   have z:∀ i,(b6 d (C7 x)++[!(u x)]).getD i false ≤
     (b6 d (C7 (λ_:Fin 7=>true))++[!(u (λ_=>true))]).getD i false:=by
    intro i;rw[b9,b9,q4,q1,b3]
    split_ifs
    · exact a3 i
    · exact le_refl _
   have k:=(d6 j h5 t _ _ (by simp only[H2,K5,q4]) z).2 o;rw[e,e,h9] at k
   cases q5:f x
   · exact q1
   · rw[q5] at k;exact absurd k (by decide)
end dual7
section sevenin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def pe : (Fin 7->Bool)->Bool:=λ x=>(28033643569208488439933206471578173439:ℕ).testBit (tableIndex x)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem zl : ∀ x:Fin 7->Bool,f x=pe x:=by decide +kernel
theorem zm : f (λ_=>false)=true:=by decide
theorem ag5 : f (λ_=>true)=false:=by decide
def witness : Circuit := ⟨[⟨.and,[1,2]⟩,⟨.or,[0,7]⟩,⟨.or,[1,2]⟩,⟨.or,[5,6]⟩,⟨.and,[9,10]⟩,⟨.or,[3,11]⟩,⟨.or,[0,3]⟩,⟨.or,[1,6]⟩,⟨.or,[2,5]⟩,⟨.and,[14,15]⟩,⟨.and,[13,16]⟩,⟨.or,[4,17]⟩,⟨.and,[12,18]⟩,⟨.and,[8,19]⟩,⟨.not,[20]⟩],21⟩
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem qd : ∀ x:Fin 7->Bool,witness.eval (C7 x)=pe x:=by decide +kernel
theorem upper : HasCircuitSize 7 pe 15 :=
 ⟨witness,by simp[FanInTwo,witness],by decide,qd⟩
lemma qh (e:Y Gate)(u:ℕ)(h0:∀ g∈e,g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length≤ 2)(h3:dm e)(hf:∀ y:Fin 7->J,(b6 e (C7 y)).getD u false=!(f y)) : ∃ q≤ e.length,Steps (mz 0) (tz 0^^^mz 0) q 0 (C (mz 0) (WZ [] 0)):=by
 let z:ℕ->Fin 7->J:=λ k v=>(rawP.getD v.val 0).testBit k;let d:Y ℕ:=rawP.map (·&&&mz 0)
 have t:∀ x∈d,x&&&mz 0=x:=by intro x hx;simp only[d,B2] at hx;obtain⟨w,_,rfl⟩:=hx;rw[C0,C2]
 have n:∀ x∈d,x∈C (mz 0) (WZ [] 0):=by intro x hx;simp only[d,B2] at hx;obtain⟨w,hw,rfl⟩:=hx;exact A4 ⟨w,by simp[u9,hw],rfl⟩
 have j:∀ k,(mz 0).testBit k=true->d.map (λ x=>x.testBit k)=C7 (z k):=by intro k hk;simp only[d,J6,Function.comp_def,A2,hk,E6];rw[ke]
 have h2:(ex (mz 0) e d).getD u 0=tz 0^^^mz 0:=by
  rw[<-yt];have h4:∀ x∈ex (mz 0) e d,x&&&mz 0=x:=tj (mz 0) t;have h1:=m7 (S:={x|x&&&mz 0=x}) h4 (by simp) u;apply A7;intro k;have e1:=congrArg (λ x=>x.testBit k) h1;simp only[A2] at e1;rw[<-e1,B6,A2]
  cases hk:(mz 0).testBit k with
  | false=>simp
  | true =>simp only[E6,Bool.xor_true];rw[<-di,tg (mz 0) hk e d h0,j k hk];have h:=hf (z k);change(e.foldl (λ w g=>w++[g.op.eval (g.inputs.map λ i=>w.getD i false)]) (C7 (z k))).getD u false=!(f (z k)) at h;rw[h,zk k hk]
 exact kq (mz 0) e d (C (mz 0) (WZ [] 0)) n (A5 (Set.mem_insert _ _)) (A5 (M0 _ rfl)) h0 h3 ⟨u,h2⟩
lemma sy (d:Y Gate)(o:ℕ)(hD:FanInTwo ⟨d,o⟩)(h2:2≤ (d.filter (λ g=>g5 g.op)).length)(hf:∀ y:Fin 7->J,Circuit.eval ⟨d,o⟩ (C7 y)=f y) : Sol Z0 (mz 0) (tz 0) (d.length - 1) (C (mz 0) (WZ [] 0)) ∨ ∃ t,2≤ t∧∃ S0:I ℕ,(S0:Set ℕ)⊆C (mz 0) (WZ [] 0)∧Live Z0 (mz 0) (tz 0) d.length t S0:=by
 let z:ℕ->Fin 7->J:=λ k v=>(rawP.getD v.val 0).testBit k;let e:Y ℕ:=rawP.map (·&&&mz 0)
 have u:∀ x∈e,x&&&mz 0=x:=by intro x hx;simp only[e,B2] at hx;obtain⟨w,_,rfl⟩:=hx;rw[C0,C2]
 have n:∀ x∈e,x∈C (mz 0) (WZ [] 0):=by intro x hx;simp only[e,B2] at hx;obtain⟨w,hw,rfl⟩:=hx;exact A4 ⟨w,by simp[u9,hw],rfl⟩
 have j:∀ k,(mz 0).testBit k=true->e.map (λ x=>x.testBit k)=C7 (z k):=by intro k hk;simp only[e,J6,Function.comp_def,A2,hk,E6];rw[ke]
 have h1:(ex (mz 0) d e).getD o 0=tz 0:=by
  rw[<-yt];have h3:∀ x∈ex (mz 0) d e,x&&&mz 0=x:=tj (mz 0) u;have h0:=m7 (S:={x|x&&&mz 0=x}) h3 (by simp) o;apply A7;intro k;have e1:=congrArg (λ x=>x.testBit k) h0;simp only[A2] at e1;rw[<-e1,A2]
  cases hk:(mz 0).testBit k with
  | false=>simp
  | true =>simp only[E6];rw[<-di,tg (mz 0) hk d e hD,j k hk];have h:=hf (z k);change(d.foldl (λ w g=>w++[g.op.eval (g.inputs.map λ i=>w.getD i false)]) (C7 (z k))).getD o false=f (z k) at h;rw[h];exact(zk k hk).symm
 exact th (mz 0) d e (C (mz 0) (WZ [] 0)) n (A5 (Set.mem_insert _ _)) (A5 (M0 _ rfl)) hD h2 ⟨o,h1⟩
lemma ns {m T k t:ℕ}{W:Set ℕ}{S:I ℕ}(hW:∀ x∈W,x&&&m=x)(z:T&&&m=T)(h1:T≠0)(h2:T≠m)(v:(S:Set ℕ)⊆C m W)(hl:Live Z0 m T k t S)(d:∀ j< k,¬ Sol Z0 m T j (C m W)):(S:Set ℕ)⊆W:=by
 have h0:∀ x∈S,x&&&m=x:=by
  intro x hx;rcases v hx with hxW|h
  · exact hW x hxW
  · simp only[B7,D4] at h;rcases h with rfl|rfl;exact Nat.zero_and _;exact C2 _
 have u:C m (S:Set ℕ)⊆C m W:=by rintro x (hx|hx);exact v hx;exact A5 hx
 have hm:Min Z0 m T k t S:=⟨hl,(a0.of_sol d).mono u⟩;obtain⟨e,n⟩:=hm.proper z h1 h2 h0;intro x hx;rcases v hx with h|h
 · exact h
 · simp only[B7,D4] at h;rcases h with rfl|rfl;exact absurd hx e;exact absurd hx n
lemma nq {m T q:ℕ}{W0 W1:Set ℕ}(u:∀ x∈W0,x&&&m=x)(t:T&&&m=T)(n:∀ x∈W0,x^^^m∈W1)(v:Steps m (T^^^m) q 0 (C m W0)):Steps m T q 0 (C m W1):=by
 have h:∀ x∈C m W0,x&&&m=x:=by rintro x (hx|hx);exact u x hx;simp only[B7,D4] at hx;rcases hx with rfl|rfl;exact Nat.zero_and _;exact C2 _
 have j:(T^^^m)&&&m=T^^^m:=by
  apply A7;intro k;have e:=congrArg (λ x=>x.testBit k) t;simp only[A2] at e
  cases hm:m.testBit k
  · rw[hm,H0] at e;simp[A2,B6,hm,<-e]
  · simp[A2,B6,hm]
 have hd:=v.dual h j;have d:(T^^^m)^^^m=T:=by simp[Nat.xor_assoc,K9]
 rw[d] at hd;refine hd.widen ?_;rintro _ ⟨x,hx,rfl⟩
 rcases hx with hx|hx
 · exact A4 (n x hx)
 · simp only[B7,D4] at hx;rcases hx with rfl|rfl
   · exact A5 (A5 (by simp[Nat.zero_xor]))
   · exact A5 (A4 (by simp[K9]))
theorem lower (s:ℕ)(h:HasCircuitSize 7 pe s):15≤ s:=by
 by_contra hlt;obtain⟨⟨d,o⟩,fits,size,computes⟩:=h;have h9:Circuit.size ⟨d,o⟩=d.length:=rfl;have hf:∀ y:Fin 7->Bool,Circuit.eval ⟨d,o⟩ (C7 y)=f y:=λ y=>(computes y).trans (zl y).symm
 by_cases z:d.length< 14
 · exact l5 d.length z (ah6 ⟨d,o⟩ fits hf)
 · have j:d.length=14:=by omega
   rcases gd d with h0|⟨pre,l,post,hEq,hpre,hpost⟩|h2
   · have e:(C7 (λ_:Fin 7=>false)).length=(C7 (λ_:Fin 7=>true)).length ∧
        ∀ i,(C7 (λ_:Fin 7=>false)).getD i false≤ (C7 (λ_:Fin 7=>true)).getD i false:=by
      refine⟨by simp,λ i=>?_⟩
      by_cases hi:i< 7
      · simp only[List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi,↓reduceDIte,L8];exact Bool.false_le _
      · simp only[List.getD_eq_getElem?_getD,List.getElem?_ofFn,hi,↓reduceDIte,Option.getD_none,le_refl]
     have hm:=(d6 d (λ g hg=>(fits g hg).1) h0 _ _ e.1 e.2).2 o;have e0:(b6 d (C7 (λ_:Fin 7=>false))).getD o false=true:=(hf _).trans zm;have e1:(b6 d (C7 (λ_:Fin 7=>true))).getD o false=false:=(hf _).trans ag5;rw[e0,e1] at hm;exact absurd hm (by decide)
   · subst hEq;obtain⟨h8,h4⟩:=du fits hpre hpost hf zm ag5;obtain⟨q,h6,h5⟩:=qh pre h8 (λ g hg=>fits g (F7 _ hg)) hpre h4;have u:∀ x∈WZ [] 0,x&&&mz 0=x:=by rintro x ⟨w,_,rfl⟩;rw[C0,C2]
     have n:tz 0&&&mz 0=tz 0:=by simp only[tz,nl,C0,C2]
     have h1:∀ x∈WZ [] 0,x^^^mz 0∈{x|∃ w∈a9,x=w&&&mz 0}:=by rintro x ⟨w,hw,rfl⟩;simp only[u9,List.map_nil,List.append_nil] at hw;refine⟨(w&&&mz 0)^^^mz 0,B2.2 ⟨w,hw,rfl⟩,?_⟩;apply A7;intro k;cases hm:(mz 0).testBit k<;>simp[A2,B6,hm]
     have v:=nq u n h1 h5;have h3:q≤ 13:=by simp only[H2,G6] at j;omega
     exact cu q h3 v
   · rcases sy d o fits h2 hf with hsol|⟨t,ht2,S0,hS0,hl0⟩
     · exact l5 (d.length - 1) (by omega) hsol
     · rw[j] at hl0;have h7:t< 15:=by have:=hl0.steps.signCount;omega
       have u:∀ x∈WZ [] 0,x&&&mz 0=x:=by rintro x ⟨w,_,rfl⟩;rw[C0,C2]
       have n:tz 0&&&mz 0=tz 0:=by simp only[tz,nl,C0,C2]
       have sw:=ns u n (by decide +kernel) (by decide +kernel) hS0 hl0 l5;exact xi t ht2 h7 sw hl0
end sevenin
end PEqualNP.Outside.V_meta_97320__k15
theorem PEqualNP.Outside.V_meta_97320__k15 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28033643569208488439933206471578173439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 15 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28033643569208488439933206471578173439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 15 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_97320__k15.upper, PEqualNP.Outside.V_meta_97320__k15.lower⟩
