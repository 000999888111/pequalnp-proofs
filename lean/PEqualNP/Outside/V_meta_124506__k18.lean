import PEqualNP.Defs
/-
SPDX-License-Identifier: Apache-2.0
Exact 6x6 monotone circuit size (k = 18) for L-meta-124506 (table 16402689717).
Credits: ChihweiLHBird PR #146742 (base producer framework), hubschnitzer-build,
studio-t3d/t4c G4 fanout/cut-check & emit_mono_v8 lineage, lycmain (t3k) v6_turbo,
mass_tight_p123 & OPT9 Lever #1 POrd, neon-expert (t3f) OPT9 Lever #3 mRplPacked/leafOk,
lycbuild (t3m) OPT8 ModB/ModC, OPT9 Lever #2 fWk v4_k2, unified OPT9 suite, assembly & verification.
-/
namespace PEqualNP.Outside.V_meta_124506__k18
noncomputable section
open Nat (beq land lor ble shiftLeft shiftRight blt sub mul xor testBit add)
abbrev Y:=List
abbrev O:=Finset
abbrev Ga:=Option
abbrev Gb:=BitVec
abbrev Gc:=PEqualNP.CircuitLowerBounds.Circuit
abbrev d5:=@Finset.eq_of_subset_of_card_le
abbrev d6:=@List.countP_eq_length_filter
abbrev d7:=@List.toFinset_card_of_nodup
abbrev d8:=@Nat.testBit_two_pow_sub_one
abbrev d9:=@Nat.mod_two_eq_zero_or_one
abbrev da:=@List.drop_eq_getElem_cons
abbrev dc:=@List.exists_mem_of_ne_nil
abbrev de:=@decide_eq_false_iff_not
abbrev df {m n:Nat}:=@Nat.lt_of_succ_lt_succ m n
abbrev dg:=@Nat.testBit_shiftRight
abbrev dh {x i:Nat}:=@Nat.testBit_lt_two_pow x i
abbrev di:=@List.getElem_cons_zero
abbrev dj:=@List.getElem_replicate
abbrev dk:=@Nat.eq_zero_of_le_zero
abbrev dp:=@List.contains_iff_mem
theorem dq {α:Type _}{a:α}(l₁:Y α){l₂:Y α}(h:a∈l₂):a∈l₁++l₂:=List.mem_append_right l₁ h
abbrev dt:=@List.take_append_drop
abbrev du:=@Nat.testBit_shiftLeft
abbrev dv:=@Classical.choose_spec
abbrev dw:=@List.length_replicate
abbrev dx:=@List.singleton_append
abbrev dy {x y:Nat}:=@Nat.eq_of_testBit_eq x y
theorem dz {α:Type _}(y:α){a:α}{l:Y α}(h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
abbrev dA:=@Bool.and_eq_true_iff
theorem dB {α:Type _}(l:Y α)(d:α){n:Nat}(h:n < l.length):l.getD n d=l[n]'h:=List.getD_eq_getElem l d h
theorem dC {α:Type _}{a:α}{l₁:Y α}(l₂:Y α)(h:a∈l₁):a∈l₁++l₂:=List.mem_append_left l₂ h
abbrev dD:=@Finset.mem_singleton
abbrev dE:=@Bool.or_eq_false_iff
abbrev dF:=@Nat.pow_le_pow_right
theorem dG {α:Type _}(l:Y α)(d:α){n:Nat}(h:l.length ≤ n):l.getD n d=d:=List.getD_eq_default l d h
abbrev dH:=@Finset.disjoint_left
abbrev dI:=@Bool.or_eq_true_iff
abbrev dJ:=@beq_eq_false_iff_ne
abbrev dK:=@Nat.testBit_two_pow
abbrev dM:=@List.map_congr_left
abbrev dN:=@List.filter_sublist
abbrev dO:=@Finset.card_le_card
abbrev dP {α:Type _}{x:α}{l:Y α}:=@List.getElem_of_mem α x l
abbrev dQ {α:Type _}:=@List.mem_cons_self α
abbrev dR:=@Bool.false_eq_true
abbrev dS:=Bool.false_ne_true
abbrev dT:=@List.mem_singleton
abbrev dU:=@List.mem_filterMap
abbrev dV {α β:Sort _}:=@Function.Injective α β
abbrev dW:=@List.getElem_range
abbrev dX:=@List.reverseAux_eq
abbrev dY:=@Nat.lt_of_lt_of_le
abbrev e0:=@Nat.pos_of_ne_zero
abbrev e3:=@List.length_append
abbrev e4:=@Nat.sub_add_cancel
abbrev e5:=@Nat.lt_of_le_of_lt
abbrev e6:=@Bool.eq_false_iff
abbrev e7:=@List.mem_toFinset
abbrev e8:=@List.append_assoc
abbrev e9:=@decide_eq_true_eq
abbrev ed:=@Bool.not_eq_true'
abbrev ef:=@List.reverse_cons
abbrev eg:=@Finset.mem_insert
theorem eh {p:Prop} [Decidable p] (h:decide p=true):p:=of_decide_eq_true h
abbrev ei:=@Finset.mem_filter
abbrev ek:=@Finset.sum_le_sum
abbrev en {m n:Nat}:=@Nat.lt_succ_of_lt m n
abbrev eo:=@Fin.val_injective
abbrev et {α:Type _}:=@List.reverse_perm α
abbrev eu:=@List.getElem_ofFn
abbrev ew:=@List.reverseRecOn
abbrev ez:=@List.all_eq_true
abbrev eA:=@Bool.and_eq_true
abbrev eB:=@Nat.zero_testBit
abbrev eC:=@List.any_eq_true
abbrev eD:=@List.mem_flatMap
abbrev eE:=@List.getElem_map
abbrev eF:=@List.cons_append
abbrev eG:=@List.length_cons
abbrev eH:=@List.mem_reverse
theorem eI {α:Type _}{l:Y α}{n:Nat}(h:n < l.length):l[n]'h∈l:=List.getElem_mem h
abbrev eJ:=@List.not_mem_nil
abbrev eK:=@Nat.shiftLeft_eq
abbrev eL:=@Finset.mem_union
abbrev eM:=@List.filter_cons
abbrev eN:=@List.nodup_range
abbrev eO:=@Nat.testBit_succ
abbrev eP:=@List.countP_cons
abbrev eQ:=@beq_self_eq_true
abbrev eR:=Nat.zero_lt_succ
abbrev eS:=@Nat.succ_lt_succ
abbrev eT {m n:Nat}:=@Nat.le_of_not_lt m n
abbrev eU:=Nat.lt_succ_self
abbrev eV:=@Nat.testBit_zero
abbrev eW:=@Finset.pair_comm
abbrev eX:=@Nat.and_le_right
abbrev eY {n:Nat}{i j:Fin n}:=@Fin.val_ne_of_ne n i j
abbrev eZ:=@List.length_take
abbrev f0:=@Nat.testBit_and
abbrev f3:=@Bool.or_eq_true
abbrev f4:=@List.mem_filter
abbrev f5:=@Bool.eq_iff_iff
abbrev f6:=@List.mem_append
abbrev f7:=@Nat.testBit_xor
abbrev f8:=@List.nil_append
abbrev f9:=@List.foldl_cons
abbrev fc:=@List.append_nil
abbrev fe:=@List.length_map
abbrev ff:=@List.map_append
abbrev fg:=@List.nodup_cons
abbrev fh:=@Nat.two_pow_pos
abbrev fi:=@Nat.min_eq_left
abbrev fj:=@Nat.testBit_or
abbrev fk:=@List.mem_range
abbrev fm {α:Type _}:=@List.replicate α
abbrev fo:=@Bool.not_false
abbrev fq:=@decide_eq_true
abbrev ft:=@List.Perm.cons
abbrev fu:=@Bool.and_false
abbrev fv:=@List.Perm.swap
abbrev fw:=@List.mem_dedup
abbrev fy:=@List.Perm.refl
abbrev fz:=@List.nodup_nil
abbrev fA:=@List.mem_cons
abbrev fB:=@List.map_cons
abbrev fD:=@Bool.not_true
abbrev fE:=@Bool.false_or
abbrev fF:=@Bool.true_and
abbrev fG:=@Bool.and_true
abbrev fH:=@List.any_cons
abbrev fI:=@Nat.add_assoc
abbrev fJ:=@Bool.or_assoc
abbrev fK:=@Bool.or_false
abbrev fL:=@Bool.true_xor
abbrev fN:=@List.all_cons
abbrev fO:=@List.mem_map
abbrev fP {α β:Type _}:=@List.Forall₂ α β
abbrev fQ:=Nat.add_comm
theorem fR {α:Sort _}{c:Prop} [Decidable c] {a b:α}(h:¬c):(if c then a else b)=b:=ite_eq_right h
abbrev fS:=@Nat.zero_add
abbrev fT:=@Bool.true_or
abbrev fU:=@Nat.beq_refl
abbrev fV:=Nat.add_zero
abbrev fW:=@List.map_map
abbrev fX:=@Nat.or_assoc
abbrev fY:=@dite_eq_left
abbrev fZ:=@Nat.pow_succ
abbrev ga:=@Nat.sub_self
abbrev gg:=@Bool.or_comm
abbrev gk:=@Nat.and_comm
theorem gl {α:Sort _}{c:Prop} [Decidable c] {a b:α}(h:c):(if c then a else b)=a:=ite_eq_left h
abbrev gm:=Nat.le_refl
abbrev gn {n:Nat}:=@Fin.castAdd n
abbrev go:=Nat.zero_le
abbrev gq:=@Nat.one_mul
abbrev gt:=@Nat.zero_or
abbrev gA:=@Nat.or_self
abbrev gB:=@Nat.cast_id
abbrev gC:=@Nat.beq_eq
abbrev gD:=@Nat.blt_eq
abbrev gE:=@beq_iff_eq
abbrev gF:=@Nat.ble_eq
abbrev gG {m:Nat}:=@Fin.natAdd m
abbrev gH:=@Nat.mod_lt
abbrev gI:=@ite_false
abbrev gJ:=@ite_true
abbrev gK {α β:Sort _}(f:α->β){x y:α}:=@congrArg α β x y f
abbrev gL {α β:Type _}:=@Prod.ext α β
abbrev gM {n:Nat}:=@Fin.ext n
abbrev L {p q:Prop}:=@Or.inr p q
abbrev E {p q:Prop}:=@Or.inl p q
abbrev gP:=@Finset.sum_le_sum_of_subset
abbrev gQ:=@Finset.mem_of_mem_erase
abbrev gR:=@Finset.ne_of_mem_erase
abbrev gS:=@Finset.subset_univ
abbrev gT:=@Finset.card_eq_sum_ones
abbrev gU:=@Finset.eq_empty_of_forall_notMem
abbrev gV:=@Finset.univ_inter
abbrev gW:=@Finset.filter_mem_eq_inter
abbrev gX:=@Finset.mem_image
abbrev gY:=@Finset.mem_inter
abbrev gZ:=@Finset.mem_sdiff
abbrev h7:=@Finset.mem_erase
abbrev h8:=@Finset.mem_univ
abbrev h9:=@Finset.card_image_of_injective
abbrev hC:=@Finset.card_insert_of_notMem
abbrev hD:=@Finset.sum_add_distrib
abbrev hF:=@Finset.card_pos
abbrev hG:=@Finset.card_erase_of_mem
abbrev Gh:Nat:=34905131040
abbrev Gi:Nat:=11797045951
abbrev Gj:Nat:=67930752016
abbrev Gk:Nat:=5454168005
abbrev Gl:Nat:=19645932735
abbrev Gm:Nat:=13741658899
abbrev Gn:Nat:=67952518335
abbrev Go:Nat:=12871057407
abbrev Gp:Nat:=4363383044
abbrev Gq:Nat:=1090789313
abbrev Gr:Nat:=46165306047
abbrev Gs:Nat:=35996041185
abbrev Gt:Nat:=22917504981
abbrev Gu:Nat:=16515072
abbrev Gv:Nat:=3288088575
abbrev Gw:Nat:=68709623487
abbrev Gx:Nat:=68467756080
abbrev Gy:Nat:=68191127584
abbrev Gz:(Nat×Nat)×(Nat×Nat):=((Gp,Gn),(4,17))
abbrev F:Nat×Nat:=(0,1)
abbrev M:Nat×Nat:=(1,0)
abbrev A:Nat×Nat:=(5,4)
abbrev d:Nat×Nat:=(4,3)
abbrev f:Nat×Nat:=(2,2)
abbrev e:Nat×Nat:=(3,4)
abbrev l:Nat×Nat:=(0,3)
abbrev o:Nat×Nat:=(5,5)
abbrev s:Nat×Nat:=(1,2)
abbrev r:Nat×Nat:=(4,1)
abbrev GM:Nat×Nat:=(2,0)
abbrev GN:Nat×Nat:=(2,5)
abbrev tP {b}:=(@e6 b).mpr
abbrev tR {α a b l}:=(@fA α a b l).mp
abbrev uL {α l p}:=(@ez α l p).mp
abbrev uS {a b}:=(@f5 a b).mpr
abbrev vA {n m}:=(@fk n m).mpr
abbrev vB {a b}:=(@dA a b).mp
abbrev vR {α p} [DecidablePred p] {s a}:=(@ei α p _ s a).mp
abbrev wA {α β f b l}:=(@fO α β f b l).mp
abbrev wB {α l p}:=(@eC α l p).mpr
abbrev wR {α l p}:=(@ez α l p).mpr
abbrev Q0 {a b}:=(@gC a b).mp
abbrev Q1 {a b}:=(@gD a b).mpr
abbrev Q2 {a b}:=(@dA a b).mpr
abbrev Q3 {a b}:=(@gC a b).mpr
abbrev Q4 {n m}:=(@fk n m).mp
abbrev Q5 {α p a l}:=(@f4 α p a l).mp
abbrev Q6 {α p} [DecidablePred p] {s a}:=(@ei α p _ s a).mpr
abbrev Q7 {α β f b l}:=(@fO α β f b l).mpr
abbrev Q8 {α p a l}:=(@f4 α p a l).mpr
abbrev Q9 {α} [DecidableEq α] {s t a}:=(@gY α _ s t a).mp
abbrev Qa {α s}:=(@hF α s).mpr
abbrev Qb {α β} [DecidableEq β] {f s b}:=(@gX α β _ f s b).mp
abbrev Qc:=@False.elim
abbrev Qd:=@Nat.ne_of_beq_eq_false
abbrev Qe:=@Nat.eq_of_beq_eq_true
abbrev Qf:=@List.ext_getElem
abbrev Qh:=@List.drop_eq_nil_of_le
abbrev Qi:=@Finset.card_eq_one
abbrev Qj:=@Nat.testBit_one_eq_true_iff_self_eq_zero
abbrev Qk:=@Finset.mem_singleton_self
abbrev Ql:=@List.countP_append
abbrev Qm:=@Function.comp_def
abbrev Qn:=@Finset.add_sum_erase
abbrev Qo:=@List.range_succ
abbrev Qp:=@List.countP_nil
abbrev Qq:=@Nat.or_comm
abbrev Qr:=@List.countP_congr
abbrev Qs:=@Finset.mem_insert_of_mem
abbrev Qt:=@Finset.mem_insert_self
abbrev Qu:=@List.drop_zero
abbrev Qv:=@Bool.and_self
abbrev Qw:=@List.pairwise_cons
abbrev Qx:=@List.append_of_mem
namespace G4.a8
open Finset
open Relation
open scoped BigOperators
structure au (N:Nat) where
 c:O (Fin N)
 aW:Fin N->O (Fin N)
 bT:Fin N->Bool
 bV:∀w∈c,aW w=∅
 V:∀w∉c,(aW w).card=2
 D:∀{w v},v∈aW w->v<w
 n:O (Fin N)->Fin N->Bool
 K:∀P w,w∈c->n P w=decide (w∈P)
 S:∀P w,w∉c->n P w =
   if bT w then decide (∃v∈aW w,n P v=true)
   else decide (∀v∈aW w,n P v=true)
namespace au
variable {N:Nat} (D:au N)
def mY (x:Fin N):O (Fin N):=univ.filter λw=>x∈D.aW w
def R (x:Fin N):Nat:=(D.mY x).card
lemma kd {v w:Fin N}:w∈D.mY v<->v∈D.aW w:=by simp[mY]
def rW (v w:Fin N):Prop:=D.mY v={w}/\D.bT w=true
abbrev bU:=ReflTransGen D.rW
def zu (v w:Fin N):Prop:=D.bU v w/\¬ ∃z,D.rW w z
lemma uz {v w z:Fin N}(x:D.mY v={w})(y:v∈D.aW z):z=w:=by have h:=(D.kd).mpr y;rwa[x,dD] at h
lemma mo {v w:Fin N}(h:D.rW v w):v∈D.aW w:=(D.kd).mp (by rw[h.1];exact mem_singleton_self _)
lemma zE {v w:Fin N}(h:D.rW v w):v<w:=D.D (D.mo h)
lemma uC {v w z:Fin N}(x:D.rW v w)(y:D.rW v z):z=w:=D.uz x.1 (D.mo y)
lemma AM (v:Fin N):∃w,D.zu v w:=by induction v using (measure (λw:Fin N=>N-w.val)).wf.induction with|h v t=>by_cases next:∃z,D.rW v z;{obtain⟨z,x⟩:=next;have u:=D.zE x;have y:N-z.val<N-v.val:=(by have s:=z.isLt;change v.val<z.val at u;omega);obtain⟨w,r,q⟩:=t z y;exact⟨w,r.head x,q⟩};{exact⟨v,.refl,next⟩}
lemma Da {v w:Fin N}(h:D.zu v w):∀a,D.bU v a->a=w\/∃b,D.rW a b:=by obtain⟨p,z⟩:=h;induction p using ReflTransGen.head_induction_on with|refl=>{intro a x;rcases x.cases_head with h|⟨b,t,_⟩;{exact E h.symm};{exact Qc (z ⟨b,t⟩)}}|head y _ s=>{intro a x;rcases x.cases_head with rfl|⟨b,r,u⟩;{exact L ⟨_,y⟩};{rw[D.uC y r] at u;exact s a u}}
lemma yQ {v w:Fin N}(h:D.zu v w):∀a,D.bU v a->D.bU a w:=by obtain⟨p,y⟩:=h;induction p using ReflTransGen.head_induction_on with|refl=>{intro a u;rcases u.cases_head with h|⟨b,s,_⟩;{subst a;exact .refl};{exact Qc (y ⟨b,s⟩)}}|head x z r=>{intro a u;rcases u.cases_head with rfl|⟨b,q,t⟩;{exact z.head x};{rw[D.uC x q] at t;exact r a t}}
lemma qS {P Q:O (Fin N)}{w:Fin N}(y:w∉D.c)(h:∀v∈D.aW w,D.n P v=D.n Q v):D.n P w=D.n Q w:=by rw[D.S P w y,D.S Q w y];split_ifs;{congr 1;apply propext;exact exists_congr (λx=>and_congr_right λz=>by rw[h x z])};{congr 1;apply propext;exact forall_congr' (λx=>imp_congr_right λz=>by rw[h x z])}
lemma qi {P:O (Fin N)}{w:Fin N}(x:w∉D.c)(u:∃v∈D.aW w,D.n P v=true)(y:D.bT w=false->∀v∈D.aW w,D.n P v=true):D.n P w=true:=by rw[D.S P w x];cases z:D.bT w;{simpa[z] using y z};{simpa[z] using u}
lemma Cb {P Q:O (Fin N)}(h:P⊆Q)(w:Fin N):D.n P w=true->D.n Q w=true:=by induction w using (measure (λv:Fin N=>v.val)).wf.induction with|h w r=>intro z;by_cases t:w∈D.c;{simp only[D.K _ _ t,e9] at z ⊢;exact h z};{rw[D.S P w t] at z;rw[D.S Q w t];cases y:D.bT w;{simp[y] at z ⊢;exact λv u=>r v (D.D u) (z v u)};{simp[y] at z ⊢;obtain⟨v,u,s⟩:=z;exact⟨v,u,r v (D.D u) s⟩}}
lemma tH (w:Fin N):D.n ∅ w=false:=by induction w using (measure (λv:Fin N=>v.val)).wf.induction with|h w y=>by_cases z:w∈D.c;{simp[D.K _ _ z]};{rw[D.S ∅ w z];obtain⟨a,u⟩:=hF.mp (by rw[D.V w z];decide:0<(D.aW w).card);cases x:D.bT w;{simp only[dR,gI,de];exact λh=>dS ((y _ (D.D u)).symm.trans (h _ u))};{simp only[gJ,de];exact λ⟨v,hv,ht⟩=>dS ((y _ (D.D hv)).symm.trans ht)}}
lemma qQ {P:O (Fin N)}{v w:Fin N}(h:D.bU v w)(y:D.n P v=true):D.n P w=true:=by
 induction h with
 | refl=>exact y
 | @tail j k r x s=>
  have u:=D.mo x;have t:k∉D.c:=λz=>by simp[D.bV _ z] at u
  rw[D.S P _ t,gl x.2];exact fq ⟨_,u,s⟩
lemma bY {P Q:O (Fin N)}{x e:Fin N}(h:D.zu x e)(t:∀z∈D.c,z≠x->(z∈P<->z∈Q))(s:D.n P e=D.n Q e):∀w,¬D.bU x w->D.n P w=D.n Q w:=by intro w;induction w using (measure (λv:Fin N=>v.val)).wf.induction with|h w o=>intro q;by_cases y:w∈D.c;{rw[D.K P _ y,D.K Q _ y,decide_eq_decide];refine t w y ?_;rintro rfl;exact q .refl};{apply D.qS y;intro a p;by_cases u:D.bU x a;{rcases D.Da h a u with rfl|⟨b,r⟩;{exact s};{have n:=D.uz r.1 p;exact Qc (q (u.tail (n▸r)))}};{exact o a (D.D p) u}}
lemma ol {P Q:O (Fin N)}{x e w:Fin N}(h:D.zu x e)(y:∀z∈D.c,z≠x->(z∈P<->z∈Q))(v:D.n P e=D.n Q e)(u:¬D.bU x w):D.n P w=D.n Q w:=D.bY h y v w u
end au
namespace au
variable {N:Nat} (D:au N)
def T (x:Fin N):Fin N:=Classical.choose (D.AM x)
lemma A5 (x:Fin N):D.zu x (D.T x):=dv (D.AM x)
lemma lO {x y w:Fin N}(t:D.bU x w)(u:D.bU y w):D.T x=D.T y:=by have z:=u.trans (D.yQ (D.A5 x) w t);rcases D.Da (D.A5 y) _ z with v|next;{exact v};{exact Qc ((D.A5 x).2 next)}
structure aA where
 output:Fin N
 cz:D.mY output=∅
 cA:∀w,w≠output->0<D.R w
 c:∀x∈D.c,D.n {x} output=false
namespace aA
variable {D} (S:D.aA)
def p (x y:Fin N):Prop:=D.n {x,y} S.output=true
lemma z {x y}(h:S.p x y):S.p y x:=by simpa[p,eW] using h
lemma os {x}(z:x∈D.c):¬S.p x x:=by simp[p,S.c _ z]
lemma qJ (_S:D.aA){x}(z:x∈D.c):D.n {x} (D.T x)=true:=D.qQ (D.A5 x).1 (by rw[D.K _ _ z];simp)
lemma ot {x}(y:x∈D.c):¬D.bU x S.output:=by intro w;have z:=D.qQ (P:={x}) w (by rw[D.K _ _ y];simp);rw[S.c _ y] at z;contradiction
lemma yS {x y}(s:x∈D.c)(u:D.n {y} (D.T x)=true):∀z,S.p x z->S.p y z:=by intro z h;let P:O (Fin N):={y,z};let Q:O (Fin N):=insert x P;have t:D.n P (D.T x)=D.n Q (D.T x):=(D.Cb (P:={y}) (Q:=P) (by simp[P]) _ u).trans (D.Cb (P:={y}) (Q:=Q) (by simp[P,Q]) _ u).symm;have e:=D.ol (D.A5 x) (P:=P) (Q:=Q) (λv _ hv=>by simp[P,Q,hv]) t (S.ot s);have r:D.n Q S.output=true:=D.Cb (P:={x,z}) (Q:=Q) (by simp[P,Q,insert_subset_iff]) _ h;exact e.trans r
lemma ld {x y}(u:x∈D.c)(v:y∈D.c)(z:D.n {y} (D.T x)=true):¬S.p x y:=λw=>S.os v (S.yS u z _ w)
lemma DY {x y}(v:x∈D.c)(w:y∈D.c)(u:D.T x=D.T y):∀z,S.p x z<->S.p y z:=by intro z;constructor;{apply S.yS v;rw[u];exact S.qJ w};{apply S.yS w;rw[<- u];exact S.qJ v}
lemma jo {x y}(w:x∈D.c)(z:y∈D.c)(h:S.p x y):D.T x≠D.T y:=λv=>S.os z ((S.DY w z v y).mp h)
def iM (_S:D.aA)(x:Fin N):Prop:=2≤D.R (D.T x)
end aA
def v (x g:Fin N):Prop:=D.mY (D.T x)={g}/\D.bT g=false
lemma xj {x g}(h:D.v x g):D.T x∈D.aW g:=(D.kd).mp (by rw[h.1];exact mem_singleton_self _)
lemma kx {x g}(h:D.v x g):g∉D.c:=by intro y;have z:=D.xj h;simp[D.bV _ y] at z
lemma nS {x g}(h:D.v x g):∃z∈D.aW g,z≠D.T x:=by have H:=hG (D.xj h);rw[D.V _ (D.kx h)] at H;obtain⟨z,y⟩:=hF.mp (by omega:0<((D.aW g).erase (D.T x)).card);exact⟨z,gQ y,gR y⟩
lemma lm {x g z}(h:D.v x g)(t:z∈D.aW g)(v:z≠D.T x):¬D.bU x z:=by intro y;rcases D.Da (D.A5 x) z y with r|⟨w,u⟩;{exact v r};{have s:=D.uz u.1 t;have q:D.bT g=true:=s.symm▸u.2;rw[h.2] at q;contradiction}
lemma pN {x g:Fin N}(h:D.v x g){P Q:O (Fin N)}(r:∀a∈D.c,a≠x->(a∈P<->a∈Q))(z:Fin N->Prop)(y:∀{w v},z w->v∈D.aW w->z v)(t:z g->D.n P g=D.n Q g):∀w,z w->¬D.bU x w->D.n P w=D.n Q w:=by intro w;induction w using (measure (λv:Fin N=>v.val)).wf.induction with|h w m=>intro o s;by_cases q:w∈D.c;{rw[D.K P _ q,D.K Q _ q,decide_eq_decide];exact r w q (λe=>s (e▸.refl))};{by_cases l:w=g;{subst w;exact t o};{apply D.qS q;intro a p;by_cases u:D.bU x a;{rcases D.Da (D.A5 x) a u with e|⟨b,n⟩;{subst a;exact Qc (l (D.uz h.1 p))};{have k:=D.uz n.1 p;exact Qc (s (u.tail (k▸n)))}};{exact m a (D.D p) (y o p) u}}}
lemma p4 {x g z}(h:D.v x g){P Q:O (Fin N)}(v:∀a∈D.c,a≠x->(a∈P<->a∈Q))(cP:z<g)(w:¬D.bU x z):D.n P z=D.n Q z:=D.pN h v (. < g) (λu t=>(D.D t).trans u) (λy=>(lt_irrefl g y).elim) z cP w
lemma EA {x g}(o:x∈D.c)(h:D.v x g)(w:Fin N):D.n {x} w=true<->D.bU x w:=by
 constructor
 . intro n;by_contra m;obtain⟨z,q,p⟩:=D.nS h;have y:∀a∈D.c,a≠x->(a∈({x}:O (Fin N))<->a∈(∅:O (Fin N))):=by intro a _ l;simp[l]
   have v:D.n {x} z=false:=(D.p4 h y (D.D q) (D.lm h q p)).trans (D.tH z);have t:D.n {x} g=false:=(by rw[D.S {x} g (D.kx h),fR (by simp[h.2])];exact de.mpr (λr=>dS (v.symm.trans (r z q))));have u:D.n {x} w=D.n ∅ w:=D.pN h y (λ_=>True) (λ_ _=>trivial) (λ_=>t.trans (D.tH g).symm) w trivial m;rw[D.tH,n] at u;contradiction
 . intro s;exact D.qQ s (by rw[D.K _ _ o];simp)
namespace aA
variable {D} (S:D.aA)
lemma yk {x y}(f:x∈D.c)(d:¬S.iM x)(i:y∈D.c)(n:S.p x y):∃g,D.v x g:=by have r:0<D.R (D.T x):=(by by_contra! dead;have empty:D.mY (D.T x)=∅:=Finset.card_eq_zero.mp (dk dead);have z (w:Fin N):¬D.bU x w->D.n {x,y} w=D.n {y} w:=(by induction w using (measure (λv:Fin N=>v.val)).wf.induction with|h w j=>intro t;by_cases m:w∈D.c;{have k:w≠x:=λe=>t (e▸.refl);simp[D.K _ _ m,k]};{apply D.qS m;intro a o;apply j a (D.D o);intro u;rcases D.Da (D.A5 x) a u with c|⟨b,step⟩;{have s:=D.kd.mpr o;rw[c,empty] at s;exact Finset.notMem_empty _ s};{exact t (u.tail ((D.uz step.1 o)▸step))}});exact dS (((S.c _ i).symm.trans (z _ (S.ot f)).symm).trans n));have q:(D.mY (D.T x)).card=1:=(by unfold iM R at d;unfold R at r;omega);obtain⟨g,l⟩:=card_eq_one.mp q;have p:D.bT g=false:=(by cases e:D.bT g;{rfl};{exact Qc ((D.A5 x).2 ⟨g,l,e⟩)});exact⟨g,l,p⟩
lemma oL {x y g z}(l:x∈D.c)(m:y∈D.c)(n:S.p x y)(t:D.v x g)(q:z∈D.aW g)(p:z≠D.T x):D.n {y} z=true:=by by_contra! no;let P:O (Fin N):={y};let Q:O (Fin N):={x,y};have w:∀a∈D.c,a≠x->(a∈P<->a∈Q):=(by intro a _ k;simp[P,Q,k]);have u:D.n P z=false:=tP no;have r:D.n Q z=false:=(D.p4 t w (D.D q) (D.lm t q p)).symm.trans u;have v (R:O (Fin N)) (o:D.n R z=false):D.n R g=false:=(by rw[D.S R g (D.kx t),fR (by simp[t.2])];exact de.mpr (λs=>dS (o.symm.trans (s z q))));have e:=D.pN t w (λ_=>True) (λ_ _=>trivial) (λ_=>(v P u).trans (v Q r).symm) S.output trivial (S.ot l);change D.n {y} S.output=D.n {x,y} S.output at e;rw[S.c _ m,n] at e;contradiction
lemma lX {x y g h}(o:x∈D.c)(q:y∈D.c)(r:S.p x y)(s:D.v x g)(p:D.v y h):g=h:=by obtain⟨z,u,t⟩:=D.nS s;have n:=S.oL o q r s u t;have v:=(D.EA q p z).mp n;rcases D.Da (D.A5 y) z v with w|⟨b,step⟩;{subst z;exact D.uz p.1 u};{have w:=D.uz step.1 u;have e:D.bT g=true:=w▸step.2;rw[s.2] at e;contradiction}
lemma uP {x y g:Fin N}(v:D.v x g)(u:D.v y g)(z:D.T x≠D.T y):D.aW g={D.T x,D.T y}:=by symm;apply d5;{intro a w;simp only[eg,dD] at w;rcases w with rfl|rfl;{exact D.xj v};{exact D.xj u}};{rw[D.V g (D.kx v)];simp[z]}
lemma nM {x y z gx gy gz}(u:x∈D.c)(o:y∈D.c)(q:z∈D.c)(v:S.p x y)(w:S.p x z)(t:D.v x gx)(r:D.v y gy)(s:D.v z gz):D.T y=D.T z:=by have l:=S.lX u o v t r;have m:=S.lX u q w t s;subst gy;subst gz;have p:=uP (D:=D) t s (S.jo u q w);have n:=D.xj r;rw[p,eg,dD] at n;exact n.resolve_left (S.jo u o v).symm
lemma pJ {x y l n:Fin N}(r:x∈D.c)(t:y∈D.c)(w:S.p x y)(p:D.v x l)(q:D.v y n):∀{a b},a∈D.c->b∈D.c->S.p x a->S.p y b->S.p a b:=by intro a b m _ s u;have o:=S.lX r t w p q;subst n;have z:=D.xj q;have v:=S.oL r m s p z (S.jo r t w).symm;exact S.yS t v b u
lemma rJ {x y g}(r:x∈D.c)(s:y∈D.c)(v:S.p x y)(w:D.v x g):D.n {y} g=false/\∃z∈D.aW g,D.n {y} z=true:=by obtain⟨z,t,q⟩:=D.nS w;have no:D.n {y} (D.T x)=false:=(by cases e:D.n {y} (D.T x);{rfl};{exact Qc (S.ld r s e v)});refine⟨?_,z,t,S.oL r s v w t q⟩;rw[D.S _ _ (D.kx w),fR (by simp[w.2])];exact de.mpr (λu=>dS (no.symm.trans (u _ (D.xj w))))
lemma ru {a x y g}(t:a∈D.c)(p:x∈D.c)(q:y∈D.c)(u:S.p a x)(v:S.p a y)(s:D.v x g)(o:D.v y g):D.T x=D.T y:=by by_contra z;have m:=D.xj s;have r:=D.xj o;have w:=S.oL p t (S.z u) s r (λn=>z n.symm);exact S.ld q t w (S.z v)
lemma yi {x y:Fin N}(hx:x∈D.c)(Q:y∈D.c)(h:S.p x y):∃g,D.bT g=false/\D.n {x} g=false/\D.n {y} g=false/\∃a∈D.aW g,∃b∈D.aW g,a≠b/\D.n {x} a=true/\D.n {y} a=false/\D.n {x} b=false/\D.n {y} b=true:=by
 classical
 let z:=univ.filter λw=>
  D.n {x,y} w=true/\D.n {x} w=false/\D.n {y} w=false
 have o:∀(w:Fin N),w∈z<->D.n {x,y} w=true/\D.n {x} w=false/\D.n {y} w=false:=(by simp[z]);have s:z.Nonempty:=⟨S.output,(o _).mpr ⟨h,S.c _ hx,S.c _ Q⟩⟩;let g:=z.min' s;obtain⟨r,l,m⟩:=(o g).mp (Finset.min'_mem _ s);have bO:g∉D.c:=(by intro hg;rw[D.K _ _ hg,e9,eg,dD] at r;rcases r with ex|ey;{rw[ex,D.K _ _ hx] at l;simp at l};{rw[ey,D.K _ _ Q] at m;simp at m});have u:∀a∈D.aW g,D.n {x,y} a=true->D.n {x} a=true\/D.n {y} a=true:=(by intro a k n;by_contra! hn;have e:=(o a).mpr ⟨n,tP hn.1,tP hn.2⟩;exact (not_lt_of_ge (Finset.min'_le z a e)) (D.D k));have q:D.bT g=false:=(by cases f:D.bT g;{rfl};{change D.n {x,y} g=true at r;rw[D.S _ _ bO,gl f,e9] at r;obtain⟨a,k,hp⟩:=r;rcases u a k hp with tx|ty;{rw[D.S _ _ bO,gl f,de] at l;exact Qc (l ⟨a,k,tx⟩)};{rw[D.S _ _ bO,gl f,de] at m;exact Qc (m ⟨a,k,ty⟩)}});have i:¬D.bT g=true:=(by simp[q]);rw[D.S _ _ bO,fR i,e9] at r
 have t (P:O (Fin N)) (p:D.n P g=false):∃a∈D.aW g,D.n P a=false:=by
  rw[D.S _ _ bO,fR i,de] at p;by_contra! no
  exact p (λv hv=>by
   by_contra! hn
   exact no v hv (tP hn))
 obtain⟨a,V,ay⟩:=t {y} m;obtain⟨b,Z,d⟩:=t {x} l;have j:=(u a V (r a V)).resolve_right (by simp[ay]);have c:=(u b Z (r b Z)).resolve_left (by simp[d]);have ab:a≠b:=(by rintro rfl;rw[j] at d;contradiction);exact⟨g,q,l,m,a,V,b,Z,ab,j,ay,d,c⟩
end aA
end au
end G4.a8
namespace G4.a8.ak
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover Finset
def o7 (z:Y Gate)(x:Y Bool):Y Bool:=z.foldl (λw g=>w++[g.op.eval (g.inputs.map λi=>w.getD i false)]) x
lemma run_snoc (z:Y Gate)(g:Gate)(x:Y Bool):o7 (z++[g]) x=o7 z x++[g.op.eval (g.inputs.map λi=>(o7 z x).getD i false)]:=by simp[o7,List.foldl_append]
lemma tO (z:Y Gate)(x:Y Bool):(o7 z x).length=x.length+z.length:=by induction z using ew with|nil=>simp[o7];|append_singleton z g y=>rw[run_snoc];simp[y];omega
lemma CT {α:Type}(z:α)(l:Y α)(b:α)(t:ℕ)(h:t<l.length):(l++[b]).getD t z=l.getD t z:=by simp[List.getD_eq_getElem?_getD,List.getElem?_append_left h]
lemma AI {α:Type}(z:α)(l:Y α)(b:α):(l++[b]).getD l.length z=b:=by simp[List.getD_eq_getElem?_getD]
lemma xJ (y z:Y Gate)(x:Y Bool)(i:ℕ)(v:i<x.length+y.length):(o7 (y++z) x).getD i false=(o7 y x).getD i false:=by
 induction z using ew with
 |nil=>simp
 | append_singleton z g w=>
  rw[<- e8,run_snoc,CT false _ _ _ (by
   rw[tO,e3];omega),w]
lemma BM (z:Y Gate)(x:Y Bool)(i:ℕ)(y:i<x.length):(o7 z x).getD i false=x.getD i false:=by have:=xJ [] z x i (by simpa using y);simpa[o7] using this
lemma Ck (z:Y Gate)(x:Y Bool):∀(j:ℕ)(v:j<z.length),(o7 z x).getD (x.length+j) false=z[j].op.eval (z[j].inputs.map λi=>if i<x.length+j then (o7 z x).getD i false else false):=by
 induction z using ew with
 |nil=>intro j v;simp at v
 | append_singleton z g t=>
  intro j v;have w:(o7 z x).length=x.length+z.length:=tO z x
  have y:∀(k:ℕ),k≤z.length->∀l:Y ℕ,
   (l.map λi=>if i<x.length+k then (o7 (z++[g]) x).getD i false else false)=
   l.map λi=>if i<x.length+k then (o7 z x).getD i false else false:=by
   intro k r l;refine dM λi _=>?_;split_ifs with h;{exact xJ z [g] x i (by omega)};{rfl}
  rcases Nat.lt_or_ge j z.length with h|h;{rw[List.getElem_append_left h,y j (by omega),xJ z [g] x _ (by omega)];exact t j h}
  . have u:j=z.length:=(by simp at v;omega);subst u;have s:(z++[g])[z.length]=g:=(by simp);rw[s,y _ le_rfl,run_snoc,<- w,AI];congr 1;refine dM λi _=>?_;split_ifs with h;{rfl};{exact dG _ _ (by omega)}
abbrev kU (n:Nat)(C:Gc):=Fin (n+C.size)
abbrev oW (n:Nat)(C:Gc):=∀j<C.gates.length,∃a b,(gateAt C j).inputs=[a,b]/\a<n+j/\b<n+j/\a≠b
def raw (n:Nat)(C:Gc):O (kU n C):=univ.filter λw=>w.val<n
def Ca (n:Nat)(C:Gc)(w:kU n C):Gate:=gateAt C (w.val-n)
def aW (n:Nat)(C:Gc)(w:kU n C):O (kU n C):=if w.val<n then ∅ else univ.filter λv=>v.val∈(Ca n C w).inputs
def bT (n:Nat)(C:Gc)(w:kU n C):Bool:=match (Ca n C w).op with|.or=>true|_=>false
def vv (n:Nat)(C:Gc)(P:O (kU n C)):Y Bool:=List.ofFn λi:Fin n=>decide (gn C.size i∈P)
def jW (n:Nat)(C:Gc)(P:O (kU n C))(w:kU n C):Bool:=(C.wires (vv n C P)).getD w.val false
lemma raw_iff {n C}{w:kU n C}:w∈raw n C<->w.val<n:=by simp[raw]
lemma qR {n C}(w:kU n C)(z:n≤w.val):w.val-n<C.gates.length:=by have y:w.val<n+C.gates.length:=w.isLt;omega
lemma rF {n C}(q:oW n C){w:kU n C}(r:n≤w.val):∃a b:kU n C,(Ca n C w).inputs=[a.val,b.val]/\a<w/\b<w/\a≠b/\aW n C w={a,b}:=by obtain⟨x,y,u,o,p,s⟩:=q (w.val-n) (qR w r);have t:x<w.val:=(by omega);have z:y<w.val:=(by omega);let a:kU n C:=⟨x,t.trans w.isLt⟩;let b:kU n C:=⟨y,z.trans w.isLt⟩;refine⟨a,b,u,t,z,(λe=>s (gK Fin.val e)),?_⟩;ext v;simp[aW,Ca,Nat.not_lt_of_ge r,u,a,b,Fin.ext_iff]
lemma xE {n C}(P:O (kU n C))(w:kU n C)(y:w∈raw n C):jW n C P w=decide (w∈P):=by have n1:=raw_iff.mp y;have z:(vv n C P).length=n:=(by simp[vv]);unfold jW;change (o7 C.gates (vv n C P)).getD w.val false=_;rw[BM _ _ _ (by simpa[z] using n1)];rw[dB _ _ (by simpa[z] using n1)];simp only[vv,eu];change decide (gn C.size ⟨w.val,n1⟩∈P)=_;have x:gn C.size ⟨w.val,n1⟩=w:=gM rfl;rw[x]
lemma yN {n C}(P:O (kU n C)){w a b:kU n C}(t:n≤w.val)(q:a<w)(r:b<w)(y:(Ca n C w).inputs=[a.val,b.val]):jW n C P w=(Ca n C w).op.eval [jW n C P a,jW n C P b]:=by let j:=w.val-n;have v:j<C.gates.length:=qR w t;have x:w.val=n+j:=(by dsimp[j];omega);have z:(vv n C P).length=n:=(by simp[vv]);have s:C.gates[j]'v=Ca n C w:=(by unfold Ca gateAt;exact (dB _ _ v).symm);unfold jW;change (o7 C.gates (vv n C P)).getD w.val false= (Ca n C w).op.eval [(o7 C.gates (vv n C P)).getD a.val false,(o7 C.gates (vv n C P)).getD b.val false];have u:w.val=(vv n C P).length+j:=x.trans (gK (·+j) z.symm);rw[u,Ck _ _ j v,s,y];simp[<- u,show a.val<w.val from q,show b.val<w.val from r]
def iV (n:Nat)(C:Gc)(u:Monotone2 C)(q:oW n C):au (n+C.size) where
 c:=raw n C
 aW:=aW n C
 bT:=bT n C
 bV:=by intro w t;simp[aW,raw_iff.mp t]
 V:=by intro w t;have z:n≤w.val:=eT (λp=>t (raw_iff.mpr p));obtain⟨a,b,_,_,_,s,r⟩:=rF q z;simp[r,s]
 D:=by intro w v m;by_cases x:w.val<n;{simp[aW,x] at m};{obtain⟨a,b,_,j,k,_,r⟩:=rF q (eT x);rw[r,eg,dD] at m;exact m.elim (λe=>e▸j) (λe=>e▸k)}
 n:=jW n C
 K:=xE
 S:=by intro P w t;have z:n≤w.val:=eT (λp=>t (raw_iff.mpr p));obtain⟨a,b,o,j,k,s,r⟩:=rF q z;have l:Ca n C w∈C.gates:=(by unfold Ca gateAt;rw[dB _ _ (qR w z)];exact eI (qR w z));have y:=(u (Ca n C w) l).1;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at y;rw[yN P z j k o,r];rcases y with y|y<;>simp[bT,y,GateOp.eval]
def jI {n:Nat}(C:Gc)(i:Fin n):kU n C:=gn C.size i
def tT (C:Gc)(r:Fin 6):kU 12 C:=jI C (gn 6 r)
def jb (C:Gc)(r:Fin 6):kU 12 C:=jI C (gG 6 r)
lemma BL (C:Gc)(i j:Fin 6):vv 12 C {tT C i,jb C j}=oneEach i j:=by unfold vv oneEach;rw[List.ofFn_add (n:=6) (m:=6)];congr 1;{congr 1;funext a;have z:(a:Nat)≠j.val+6:=(by omega);simp[tT,jb,jI,Fin.ext_iff,z]};{congr 1;funext a;have z:(a.val+6)≠i.val:=(by omega);simp[tT,jb,jI,Fin.ext_iff,z]}
lemma ku {C:Gc}(x:Monotone2 C)(z:oW 12 C)(y:C.output<12+C.size)(r c:Fin 6):(iV 12 C x z).n {tT C r,jb C c} ⟨C.output,y⟩=C.eval (oneEach r c):=by change (C.wires (vv 12 C {tT C r,jb C c})).getD C.output false=_;rw[BL,Circuit.eval]
lemma lQ {A:Fin 6->Fin 6->Bool}{C:Gc}(hm:Monotone2 C)(hs:oW 12 C)(u:C.output<12+C.size)(w:Represents A C)(y:∀r,∃c,A r c=false)(x:∀c,∃r,A r c=false):∀v∈(iV 12 C hm hs).c,(iV 12 C hm hs).n {v} ⟨C.output,u⟩=false:=by let D:=iV 12 C hm hs;intro v o;have p:=raw_iff.mp o;by_contra s;have q:D.n {v} ⟨C.output,u⟩=true:=(by cases e:D.n {v} ⟨C.output,u⟩;{exact Qc (s e)};{rfl});by_cases h:v.val<6;{let r:Fin 6:=⟨v.val,h⟩;obtain⟨c,m⟩:=y r;have t:v=tT C r:=gM rfl;have z:=D.Cb (P:={v}) (Q:={tT C r,jb C c}) (singleton_subset_iff.mpr (by simp[t])) _ q;have e:=ku hm hs u r c;rw[w,m] at e;exact dS (e.symm.trans z)};{let c:Fin 6:=⟨v.val-6,by omega⟩;obtain⟨r,n⟩:=x c;have t:v=jb C c:=gM (by simp[c,jb,jI];omega);have z:=D.Cb (P:={v}) (Q:={tT C r,jb C c}) (singleton_subset_iff.mpr (by simp[t])) _ q;have e:=ku hm hs u r c;rw[w,n] at e;exact dS (e.symm.trans z)}
def Cc {A:Fin 6->Fin 6->Bool}{C:Gc}(n:Monotone2 C)(s:oW 12 C)(last:C.output+1=12+C.size)(i6:∀w<12+C.size,w≠C.output->∃j<C.gates.length,w∈(gateAt C j).inputs)(u:Represents A C)(z:∀r,∃c,A r c=false)(y:∀c,∃r,A r c=false):(iV 12 C n s).aA where
 output:=⟨C.output,by omega⟩
 cz:=by apply gU;intro v m;have p:=(au.kd _).mp m;have q:=(iV 12 C n s).D p;change C.output<v.val at q;have w:=v.isLt;omega
 cA:=by intro v h;have o:v.val≠C.output:=λl=>h (gM l);obtain⟨j,k,x⟩:=i6 v.val v.isLt o;let t:kU 12 C:=⟨12+j,by simp[Circuit.size];omega⟩;apply hF.mpr;refine⟨t,(au.kd _).mpr ?_⟩;change v∈aW 12 C t;simp[aW,Ca,t,x]
 c:=lQ n s (by omega) u z y
end G4.a8.ak
namespace G4.ar
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open G4.a8.ak
variable {cN:Nat}
def mQ:(Gb cN):=BitVec.allOnes cN
def js (p:Y (Gb cN))(g:Gate):(Gb cN):=let z:=g.inputs.map (λw=>p.getD w 0);match g.op,z with|.and,[]=>mQ|.and,[a]=>a|.and,a::b::_=>a&&&b|.or,[]=>0|.or,[a]=>a|.or,a::b::_=>a|||b|.not,_=>0|.mod _,_=>0|.maj,_=>0
def l8 (z:Y Gate)(p:Y (Gb cN)):Y (Gb cN):=z.foldl (λy g=>y++[js y g]) p
def iW (k:Nat)(w:(Gb cN)):Bool:=w.getLsbD k
lemma q2 (k:Nat)(p:Y (Gb cN))(w:Nat):iW k (p.getD w 0)=(p.map (iW k)).getD w false:=by by_cases z:w<p.length;{simp[z]};{rw[dG _ _ (by omega),dG _ _ (by simpa using Nat.le_of_not_gt z)];simp[iW]}
lemma Ds {g:Gate}(k:Fin cN)(z:Y (Gb cN))(y:g.op∈({GateOp.and,GateOp.or}:Set GateOp)/\g.inputs.length≤2):iW k.val (js z g)=g.op.eval (g.inputs.map λw=>(z.map (iW k.val)).getD w false):=by
 obtain⟨op,l⟩:=g;have h₁:=y.1;have h₂:=y.2;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at h₁;obtain rfl|rfl:=h₁
 all_goals
  rcases l with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩;{simp[js,GateOp.eval,iW,mQ,k.isLt]};{simpa[js,GateOp.eval] using (q2 k.val z a)};{simp only[js,GateOp.eval,fB,List.map_nil];simp only[iW,BitVec.getLsbD_and,BitVec.getLsbD_or];rw[<- q2,<- q2];simp[iW]};{simp at h₂}
lemma xD (x:Y Gate)(k:Fin cN)(ip:Y (Gb cN))(y:Monotone2 ⟨x,0⟩):(l8 x ip).map (iW k.val)=o7 x (ip.map (iW k.val)):=by induction x generalizing ip with|nil=>rfl;|cons g x v=>have step:=Ds k ip (y g (by simp));have z:Monotone2 ⟨x,0⟩:=λt u=>y t (dz _ u);change (l8 x (ip++[js ip g])).map (iW k.val)= o7 x (ip.map (iW k.val)++[g.op.eval (g.inputs.map (λw=>(ip.map (iW k.val)).getD w false))]);rw[v _ z];simp only[ff,List.map_singleton,step]
def Af (z:Y (Gb cN))(x:(Gb cN)):Prop:=x=0\/x=mQ\/x∈z
inductive aR (ws:Y (Gb cN)):(Gb cN)->Prop
|conj {a b}:a∈ws -> b∈ws -> aR ws (a&&&b)
|disj {a b}:a∈ws -> b∈ws -> aR ws (a|||b)
inductive aS (ip:Y (Gb cN)):Nat->Y (Gb cN)->Prop
|base:aS ip 0 ip
|add {n ws w}:aS ip n ws -> aR ws w -> ¬Af ws w ->
     aS ip (n+1) (ws++[w])
lemma sH {p z:Y (Gb cN)}(h:∀w∈p,Af z w)(i:Nat):Af z (p.getD i 0):=by by_cases y:i<p.length;{rw[dB _ _ y];exact h _ (eI _)};{rw[dG _ _ (Nat.le_of_not_gt y)];exact E rfl}
lemma z7 {z:Y (Gb cN)}{a b:(Gb cN)}(x:Af z a)(y:Af z b):Af z (a&&&b)\/aR z (a&&&b):=by
 rcases x with rfl|rfl|x;{rw[show (0:(Gb cN))&&&b=0 from BitVec.zero_and];exact E (E rfl)};{rw[show mQ&&&b=b from BitVec.allOnes_and];exact E y}
 . rcases y with rfl|rfl|y;{rw[show a&&&(0:(Gb cN))=0 from BitVec.and_zero];exact E (E rfl)};{rw[show a&&&mQ=a from BitVec.and_allOnes];exact E (L (L x))};{exact L (.conj x y)}
lemma Ab {z:Y (Gb cN)}{a b:(Gb cN)}(x:Af z a)(y:Af z b):Af z (a|||b)\/aR z (a|||b):=by
 rcases x with rfl|rfl|x;{rw[show (0:(Gb cN))|||b=b from BitVec.zero_or];exact E y};{rw[show mQ|||b=mQ from BitVec.allOnes_or];exact E (L (E rfl))}
 . rcases y with rfl|rfl|y;{rw[show a|||(0:(Gb cN))=a from BitVec.or_zero];exact E (L (L x))};{rw[show a|||mQ=mQ from BitVec.or_allOnes];exact E (L (E rfl))};{exact L (.disj x y)}
lemma ue {p y:Y (Gb cN)}(h:∀w∈p,Af y w)(g:Gate):Af y (js p g)\/aR y (js p g):=by have z (i:Nat):=sH h i;obtain⟨o,l⟩:=g;cases o;{rcases l with _|⟨a,_|⟨b,l⟩⟩;{exact E (L (E rfl))};{exact E (z a)};{exact z7 (z a) (z b)}};{rcases l with _|⟨a,_|⟨b,l⟩⟩;{exact E (E rfl)};{exact E (z a)};{exact Ab (z a) (z b)}};{exact E (E rfl)};{exact E (E rfl)};{exact E (E rfl)}
lemma wx {z:Y (Gb cN)}{x w:(Gb cN)}(h:Af z x):Af (z++[w]) x:=by rcases h with h|h|h;{exact E h};{exact L (E h)};{exact L (L (dC _ h))}
lemma uv (u:Y Gate)(p x:Y (Gb cN))(n:Nat)(r:aS ip n x)(h:∀w∈p,Af x w):∃(k:Nat)(ys:Y (Gb cN)),k≤n+u.length/\aS ip k ys/\∀w∈l8 u p,Af ys w:=by
 induction u generalizing p x n with
 |nil=>exact⟨n,x,by simp,r,h⟩
 |cons g u m=>
  have z {k:Nat}{ys:Y (Gb cN)}(e:k≤n+1)(j:aS ip k ys)
   (q:∀w∈p++[js p g],Af ys w) :
   ∃(t:Nat)(s:Y (Gb cN)),t≤n+(g::u).length/\aS ip t s/\
    ∀w∈l8 (g::u) p,Af s w:=by
   obtain⟨t,s,f,l,v⟩:=m _ _ _ j q;exact⟨t,s,by simp[List.length_cons] at *;omega,l,v⟩
  by_cases o:Af x (js p g);{apply z (k:=n) (ys:=x) (by omega) r;intro w y;rcases f6.mp y with y|y;{exact h w y};{simpa only [dT.mp y] using o}};{have i:=(ue h g).resolve_left o;apply z (k:=n+1) (ys:=x++[js p g]) (by omega) (.add r i o);intro w y;rcases f6.mp y with y|y;{exact wx (h w y)};{exact L (L (dq _ y))}}
lemma run_snoc (z:Y Gate)(g:Gate)(ip:Y (Gb cN)):l8 (z++[g]) ip=l8 z ip++[js (l8 z ip) g]:=by simp[l8,List.foldl_append]
lemma wX {k:Nat}{z:Y (Gb cN)}(b:aS ip k z):z.length=ip.length+k:=by induction b with|base=>rfl;|add _ _ _ ih=>simp[ih,Nat.add_assoc]
lemma Ci {z:Y (Gb cN)}{w:(Gb cN)}(step:aR z w):∃(a b:(Gb cN)) (bT:Bool),a∈z/\b∈z/\w=if bT then a|||b else a&&&b:=by cases step with|conj x y=>exact⟨_,_,false,x,y,rfl⟩;|disj x y=>exact⟨_,_,true,x,y,rfl⟩
lemma Ac {n:Nat}{C:Gc}(v:oW n C){a b:Nat}{u:GateOp}(w:a<n+C.gates.length)(x:b<n+C.gates.length)(t:a≠b):oW n ⟨C.gates++[⟨u,[a,b]⟩],0⟩:=by intro i s;by_cases z:i<C.gates.length;{have y:gateAt ⟨C.gates++[⟨u,[a,b]⟩],0⟩ i=gateAt C i:=(by unfold gateAt;simp only[List.getD_eq_getElem?_getD];rw[List.getElem?_append_left z]);rw[y];exact v i z};{have r:i=C.gates.length:=(by simp only[e3,List.length_singleton] at s;omega);subst i;exact⟨a,b,by simp[gateAt,List.getD_eq_getElem?_getD],w,x,t⟩}
lemma zM {k:Nat}{p:Y (Gb cN)}(f:aS ip k p):∃C:Gc,C.gates.length=k/\l8 C.gates ip=p/\Monotone2 C/\oW ip.length C:=by induction f with|base=>refine⟨⟨[],0⟩,rfl,rfl,?_,?_⟩;{simp[Monotone2]};{intro i h;simp at h}|@add k p w o step l ih=>obtain⟨C,length,s,c,r⟩:=ih;obtain⟨a,b,v,am,bm,z⟩:=Ci step;obtain⟨i,hi,d⟩:=dP am;obtain⟨j,hj,e⟩:=dP bm;have n:=wX o;have x:i≠j:=(by intro zs;subst j;have swap:a=b:=d.symm.trans e;have N:w=a:=(by rw[<- swap] at z;cases v<;>simpa using z);exact l (L (L (N.symm▸am))));let Q:GateOp:=if v then .or else .and;let g:Gate:=⟨Q,[i,j]⟩;let t:Gc:=⟨C.gates++[g],0⟩;have y:js p g=w:=(by have V:p.getD i 0=a:=(by rw[dB _ _ hi];exact d);have Z:p.getD j 0=b:=(by rw[dB _ _ hj];exact e);rw[z];cases v<;>simp only[g,Q,js,fB,List.map_nil,dR,gI,gJ,V,Z]);refine⟨t,by simp[t,length],?_,?_,?_⟩;{change l8 (C.gates++[g]) ip=p++[w];rw[run_snoc,s,y]};{intro q hq;rcases f6.mp hq with m|u;{exact c q m};{obtain rfl:=dT.mp u;cases v<;>simp[g,Q]}};{exact Ac r (by omega) (by omega) x}
lemma z0 {k:Nat}{q:Y (Gb cN)}(v:aS ip k q){z:(Gb cN)}(t:z∈q)(r:z∉ip)(u:∀j<k,¬∃ys,aS ip j ys/\z∈ys):0<k/\q.getD (ip.length+k-1) 0=z:=by cases v with|base=>exact Qc (r t);|@add k y w o7 _ _=>have o:=wX o7;have x:z=w:=(by rcases f6.mp t with s|p;{exact Qc (u k (by omega) ⟨y,o7,s⟩)};{exact dT.mp p});refine⟨by omega,?_⟩;have n:ip.length+(k+1)-1=y.length:=(by omega);rw[n,AI];exact x.symm
def om {n:Nat}(y:Fin cN->Fin n->Bool)(z:(Gb cN))(C:Gc):Prop:=∀p:Fin cN,C.eval (List.ofFn (y p))=iW p.val z
lemma w4 {n:Nat}(bO:Fin cN->Fin n->Bool)(ip:Y (Gb cN))(length:ip.length=n)(Z:∀p:Fin cN,ip.map (iW p.val)=List.ofFn (bO p))(z:(Gb cN))(x:z≠0/\z≠mQ/\z∉ip){C:Gc}(v:Monotone2 C)(l:om bO z C):∃D:Gc,Monotone2 D/\om bO z D/\D.size≤C.size/\oW n D/\D.output+1=n+D.size/\∀E:Gc,Monotone2 E->om bO z E->D.size≤E.size:=by
 classical
 have w (F:Gc)(ok:Monotone2 F)(r:om bO z F):∃k≤F.size,∃t,aS ip k t/\z∈t:=(by have output:(l8 F.gates ip).getD F.output 0=z:=(by apply BitVec.eq_of_getLsbD_eq;intro p hp;let i:Fin cN:=⟨p,hp⟩;change iW p ((l8 F.gates ip).getD F.output 0)=iW p z;rw[q2,xD F.gates i ip ok,Z i];exact r i);obtain⟨k,t,upper,o7,h⟩:=uv F.gates ip ip 0 (aS.base:aS ip 0 ip) (λ_ mem=>L (L mem));have g:=sH h F.output;rw[output] at g;exact⟨k,by simpa[Circuit.size] using upper,t,o7,(g.resolve_left x.1).resolve_left x.2.1⟩);obtain⟨k,yb,t,o7,e⟩:=w C v l;let m (k:Nat):=∃t,aS ip k t/\z∈t;have y:∃k,m k:=⟨k,t,o7,e⟩;let k₀:=Nat.find y;have zv:k₀≤C.size:=(Nat.find_min' y (show m k from ⟨t,o7,e⟩)).trans yb;obtain⟨t,o7,e⟩:=Nat.find_spec y;have last:=z0 o7 e x.2.2 (λ_ n1=>Nat.find_min y n1);obtain⟨A,y2,y1,v,d⟩:=zM o7;let D:Gc:=⟨A.gates,n+k₀-1⟩;have V:D.size=k₀:=y2;have yp:0<k₀:=last.1;have zz:D.output+1=n+D.size:=(by change n+k₀-1+1=_;omega);have zs (i:Fin cN):D.eval (List.ofFn (bO i))=iW i.val z:=(by have eq:=xD A.gates i ip v;rw[y1,Z i] at eq;have bP:=gK (λls:Y Bool=>ls.getD (n+k₀-1) false) eq;have o:t.getD (n+k₀-1) 0=z:=(by simpa only [length] using last.2);rw[<- q2,o] at bP;exact bP.symm);refine⟨D,v,zs,?_,?_,zz,?_⟩;{rw[V];exact zv};{intro j hj;obtain⟨a,b,f,ha,hb,u⟩:=d j hj;exact⟨a,b,f,by simpa only [length] using ha,by simpa only [length] using hb,u⟩};{intro E iP c;obtain⟨q,upper,Q,trace,N⟩:=w E iP c;have s:k₀≤q:=Nat.find_min' y (show m q from ⟨Q,trace,N⟩);rw[V];exact s.trans upper}
end G4.ar
namespace aq
open PEqualNP.CircuitLowerBounds
def pW (n m p i:ℕ):ℕ:=if i=n+m then p else if n+m< i then i-1 else i
def BA (n:ℕ)(C:Gc)(m p:ℕ):Gc:=
 if m<C.gates.length then
   { gates:=C.gates.take m ++
       (C.gates.drop (m+1)).map (λg=>⟨g.op,g.inputs.map (pW n m p)⟩)
     output:=pW n m p C.output }
 else C
end aq
namespace G4.a8.al
open PEqualNP.CircuitLowerBounds aq
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open ak Finset
def kF (n m:ℕ)(g:Gate):Gate:=⟨g.op,g.inputs.map (pW n m 0)⟩
lemma qX (n m:ℕ)(C:Gc)(z:m<C.gates.length):(BA n C m 0).gates=C.gates.take m++(C.gates.drop (m+1)).map (kF n m):=by unfold BA;rw[gl z];rfl
lemma zo (n m:ℕ)(C:Gc)(z:m<C.gates.length):(BA n C m 0).size+1=C.size:=by simp only[Circuit.size,qX n m C z,e3,eZ,fe,List.length_drop];omega
lemma C1 (n m:ℕ)(C:Gc)(w:m<C.gates.length)(y:Monotone2 C):Monotone2 (BA n C m 0):=by intro g z;rw[qX n m C w,f6,fO] at z;rcases z with l|⟨u,x,rfl⟩;{exact y g (List.mem_of_mem_take l)};{have h:=y u (List.mem_of_mem_drop x);exact⟨h.1,by simpa[kF] using h.2⟩}
lemma rN (w:Y Bool)(b:Bool)(i:ℕ):(w++[b]).getD i false=if i<w.length then w.getD i false else if i=w.length then b else false:=by
 simp only[List.getD_eq_getElem?_getD,List.getElem?_append];split_ifs with h1 h2;{rfl}
 . subst h2;simp
 . have:1≤ i-w.length:=by omega
   rw[List.getElem?_eq_none (by simpa using this)];rfl
lemma yO (n m:ℕ)(t:Y Gate)(no:∀g∈t,n+m∉g.inputs)(z y:Y Bool)(v:z.length=y.length+1)(p:n+m≤y.length)(w:∀i,i≠n+m->z.getD i false=y.getD (pW n m 0 i) false):∀i,i≠n+m->(o7 t z).getD i false=(o7 (t.map (kF n m)) y).getD (pW n m 0 i) false:=by
 induction t generalizing z y with
 |nil=>exact w
 |cons g t o=>
  let b:=g.op.eval (g.inputs.map λj=>z.getD j false);let c:=(kF n m g).op.eval ((kF n m g).inputs.map λj=>y.getD j false);change ∀i,i≠n+m->(o7 t (z++[b])).getD i false= (o7 (t.map (kF n m)) (y++[c])).getD (pW n m 0 i) false
  apply o (λg k=>no g (dz _ k)) _ _ (by simp[v])
   (by simp;omega)
  have e:b=c:=(by simp only[b,c,kF,fW];congr 1;exact dM λj l=>w j (λh=>no g dQ (h▸l)));intro i q;have f:=w i q;have r:pW n m 0 i=(if n+m< i then i-1 else i):=(by simp[pW,q]);rw[rN,rN];by_cases x:i<z.length;{have s:pW n m 0 i<y.length:=(by rw[r];split_ifs<;>omega);simpa only [gl x,gl s] using f};{by_cases u:i=z.length;{have s:pW n m 0 i=y.length:=(by rw[r];split_ifs<;>omega);rw[fR x,gl u,fR (by omega),gl s];exact e};{have s:y.length<pW n m 0 i:=(by rw[r];split_ifs<;>omega);rw[fR x,fR u,fR (by omega),fR (by omega)]}}
lemma wn {C:Gc}{j:ℕ}(z:j<C.gates.length):gateAt C j=C.gates[j]:=dB _ _ z
lemma C2 (n m:ℕ)(C:Gc)(f:m<C.gates.length)(c:C.output≠n+m)(no:∀j<C.gates.length,n+m∉(gateAt C j).inputs)(w:Y Bool)(k:w.length=n):C.eval w=(BA n C m 0).eval w:=by let x:=C.gates.take m;let v:=C.gates.drop (m+1);let a:=o7 x w;let b:=C.gates[m].op.eval (C.gates[m].inputs.map λi=>a.getD i false);have u:a.length=n+m:=(by simp[a,x,tO,k,fi f.le]);have V:C.gates=(x++[C.gates[m]])++v:=(by simp[x,v]);have p:o7 C.gates w=o7 v (a++[b]):=(by rw[V];have s (l r:Y Gate):o7 (l++r) w=o7 r (o7 l w):=(by simp[o7,List.foldl_append]);rw[s,run_snoc]);have o:o7 (BA n C m 0).gates w=o7 (v.map (kF n m)) a:=(by simp[qX n m C f,o7,List.foldl_append,v,a,x]);have q:(BA n C m 0).output=pW n m 0 C.output:=(by simp[BA,f]);have y:∀g∈v,n+m∉g.inputs:=(by intro g Z;obtain⟨j,d,rfl⟩:=List.mem_iff_getElem.mp Z;have n1:m+1+j<C.gates.length:=(by change j<(C.gates.drop (m+1)).length at d;rw[List.length_drop] at d;omega);have t:=no (m+1+j) n1;rw[wn n1] at t;simpa only [v,List.getElem_drop] using t);have z:∀i,i≠n+m->(a++[b]).getD i false=a.getD (pW n m 0 i) false:=(by intro i e;rw[rN,u];by_cases h:i<n+m;{simp[h,e,pW,show ¬n+m< i by omega]};{rw[fR h,fR e,pW,fR e,gl (by omega)];exact (dG _ _ (by omega)).symm});change (o7 C.gates w).getD C.output false= (o7 (BA n C m 0).gates w).getD (BA n C m 0).output false;rw[p,o,q];exact yO n m v y _ _ (by simp) u.ge z _ c
lemma AR (n m:ℕ)(C:Gc)(w:m<C.gates.length)(y:oW n C)(no:∀j<C.gates.length,n+m∉(gateAt C j).inputs):oW n (BA n C m 0):=by let D:=BA n C m 0;have r:D.gates.length+1=C.gates.length:=zo n m C w;have v:D.gates=C.gates.take m++(C.gates.drop (m+1)).map (kF n m):=qX n m C w;intro j q;change j<D.gates.length at q;by_cases u:j<m;{have z:j<C.gates.length:=(by omega);have s:gateAt D j=gateAt C j:=(by have all:j<(C.gates.take m++(C.gates.drop (m+1)).map (kF n m)).length:=(by rwa[<- v]);change D.gates.getD j ⟨.or,[]⟩=gateAt C j;rw[v,dB _ _ all,List.getElem_append_left (by simpa[eZ,fi w.le] using u),List.getElem_take,wn z]);rw[s];exact y j z};{have z:j+1<C.gates.length:=(by omega);have s:gateAt D j=kF n m (gateAt C (j+1)):=(by have x:(C.gates.take m).length≤j:=(by simp[List.length_take];omega);have all:j<(C.gates.take m++(C.gates.drop (m+1)).map (kF n m)).length:=(by rwa[<- v]);change D.gates.getD j ⟨.or,[]⟩=kF n m (gateAt C (j+1));rw[v,dB _ _ all,List.getElem_append_right x,eE,List.getElem_drop,wn z];congr 2;simp only[eZ,fi w.le];omega);obtain⟨a,b,t,l,o,p⟩:=y (j+1) z;have i:a≠n+m:=λe=>no _ z (by simp[t,<- e]);have k:b≠n+m:=λe=>no _ z (by simp[t,<- e]);refine⟨pW n m 0 a,pW n m 0 b,?_ ,?_ ,?_ ,?_⟩;{change (gateAt D j).inputs=_;rw[s];change ((gateAt C (j+1)).inputs.map _)=_;rw[t];rfl};{unfold pW;split_ifs<;>omega};{unfold pW;split_ifs<;>omega};{unfold pW;split_ifs<;>omega}}
lemma xh {n:ℕ}{C:Gc}(t:Monotone2 C)(u:oW n C)(last:C.output+1=n+C.size)(m:ℕ)(z:m<C.gates.length)(y:C.output≠n+m)(x:∀j<C.gates.length,n+m∉(gateAt C j).inputs):∃D:Gc,D.size+1=C.size/\Monotone2 D/\oW n D/\D.output+1=n+D.size/\∀xs:Y Bool,xs.length=n->C.eval xs=D.eval xs:=by let D:=BA n C m 0;have w:D.size+1=C.size:=zo n m C z;have v:n+m<C.output:=(by change m<C.size at z;omega);refine⟨D,w,C1 n m C z t,AR n m C z u x,?_,?_⟩;{have output:D.output=C.output-1:=(by simp[D,BA,z,pW,y,v]);omega};{exact C2 n m C z y x}
lemma ti {n:ℕ}{C:Gc}{P:Gc->Prop}(s:Monotone2 C)(t:oW n C)(last:C.output+1=n+C.size)(x:∀w<n,w≠C.output->∃j<C.gates.length,w∈(gateAt C j).inputs)(z:∀D:Gc,(∀xs:Y Bool,xs.length=n->C.eval xs=D.eval xs)->P D)(y:∀D:Gc,Monotone2 D->oW n D->D.output+1=n+D.size->P D->C.size≤D.size):∀w<n+C.size,w≠C.output->∃j<C.gates.length,w∈(gateAt C j).inputs:=by intro w k u;by_cases h:w<n;{exact x w h u};{by_contra! no;let m:=w-n;have r:n+m=w:=(by dsimp[m];omega);have n1:m<C.gates.length:=(by change m<C.size;omega);obtain⟨D,i,q,o,p,v⟩:=xh s t last m n1 (by omega) (by simpa[r] using no);have l:=y D q o p (z D v);omega}
lemma zw {N:ℕ}(D:au N){v:Fin N}(no:∀t,v∉D.aW t){P Q:O (Fin N)}(z:∀w,w≠v->(w∈P<->w∈Q)):∀w,w≠v->D.n P w=D.n Q w:=by intro w;induction w using (measure (λv:Fin N=>v.val)).wf.induction with|h w s=>intro x;by_cases h:w∈D.c;{rw[D.K _ _ h,D.K _ _ h,decide_eq_decide];exact z w x};{apply D.qS h;intro u y;exact s u (D.D y) (λe=>no w (e▸y))}
lemma zN {C:Gc}{hm:Monotone2 C}{hs:oW 12 C}(w:kU 12 C)(n1:w.val<12):w∈(iV 12 C hm hs).c:=by change w∈Finset.univ.filter (λt:kU 12 C=>t.val<12);simp[n1]
lemma x3 {C:Gc}{hm:Monotone2 C}{hs:oW 12 C}{w t:kU 12 C}(h:w∈(iV 12 C hm hs).aW t):w.val∈(gateAt C (t.val-12)).inputs:=by change w∈(if t.val<12 then ∅ else Finset.univ.filter (λv:kU 12 C=>v.val∈(gateAt C (t.val-12)).inputs)) at h;split at h;{simp at h};{simpa using h}
lemma AP {A:Fin 6->Fin 6->Bool}{C:Gc}(hm:Monotone2 C)(hs:oW 12 C)(Z:C.output<12+C.size)(m:Represents A C)(s:∀r,∃c,A r c=false)(q:∀c,∃r,A r c=false)(n:∀r,∃c,A r c=true)(k:∀c,∃r,A r c=true)(w:ℕ)(n1:w<12)(Q:w≠C.output):∃j<C.gates.length,w∈(gateAt C j).inputs:=by let D:=iV 12 C hm hs;let v:kU 12 C:=⟨w,by omega⟩;let o:kU 12 C:=⟨C.output,Z⟩;have ne:o≠v:=λe=>Q (gK Fin.val e).symm;have f:=lQ hm hs Z m s q;by_contra! hn;have no:∀t,v∉D.aW t:=(by intro t l;have ht:¬t.val<12:=(by intro h;rw[D.bV _ (zN t h)] at l;simp at l);have d:=x3 (hm:=hm) (hs:=hs) l;have V:=t.isLt;change t.val<12+C.gates.length at V;exact hn _ (by omega) d);have z (a b:kU 12 C)(h1:v=a):D.n {a,b} o=D.n {b} o:=(by apply zw D no _ o ne;intro u hu;have N:u≠a:=λeq=>hu (eq.trans h1.symm);simp[N]);by_cases r:w<6;{let i:Fin 6:=⟨w,r⟩;obtain⟨j,p⟩:=n i;have val:=ku hm hs Z i j;rw[m,p] at val;have x:=f (jb C j) (zN _ (by simp[jb,jI];omega));have y:=z (tT C i) (jb C j) (gM rfl);exact dS ((x.symm.trans y.symm).trans val)};{let j:Fin 6:=⟨w-6,by omega⟩;obtain⟨i,p⟩:=k j;have val:=ku hm hs Z i j;rw[m,p] at val;have x:=f (tT C i) (zN _ (by simp[tT,jI];omega));have e:v=jb C j:=gM (by simp[v,jb,jI,j];omega);have y:=z (jb C j) (tT C i) e;have g:({jb C j,tT C i}:O (kU 12 C))={tT C i,jb C j}:=(by rw[eW]);rw[g] at y;exact dS ((x.symm.trans y.symm).trans val)}
end G4.a8.al
namespace G4.a8
open Finset
open scoped BigOperators
variable {V:Type} [Fintype V] [DecidableEq V]
def Ag (z:V->O V)(v:V):O V:=univ.filter λw=>v∈z w
def ic (y:V->O V)(z:O V):O V:=univ.filter λw=>w∉z/\∃v∈z,v∈y w
lemma mZ (y:V->O V)(z:O V):(∑ v∈z,(Ag y v).card)=∑ w:V,(y w∩z).card:=by
 classical
 calc
  _=∑ v∈z,∑ w:V,if v∈y w then 1 else 0:=by simp[Ag,sum_boole]
  _=∑ w:V,∑ v∈z,if v∈y w then 1 else 0:=Finset.sum_comm
  _=_:=by apply sum_congr rfl;intro w _;rw[sum_boole];apply gK Finset.card;ext v;simp[and_comm]
lemma ye (x:V->O V)(z:O V){source:V}(j:source∈z)(u:∀v∈z,v≠source->(x v∩z).Nonempty):(ic x z).card≤1+∑ v∈z,((Ag x v).card-1):=by
 classical
 let y:=ic x z;have m:Disjoint z y:=by rw[dH];intro w i e;exact (vR e).2.1 i
 have t:y.card≤∑ v∈y,(x v∩z).card:=by
  have h:=ek (s:=y) (f:=λ_=>1) (g:=λv=>(x v∩z).card)
   (λa d=>by
    obtain⟨c,n,q⟩:=(vR d).2.2
    exact Qa ⟨c,gY.mpr ⟨q,n⟩⟩)
  simpa using h
 have r:z.card-1≤∑ v∈z,(x v∩z).card:=(by have h:=ek (s:=z.erase source) (f:=λ_=>1) (g:=λv=>(x v∩z).card) (λv l=>Qa (u v (gQ l) (gR l)));have k:=gP (f:=λv=>(x v∩z).card) (erase_subset source z);simpa[hG j] using h.trans k);have p:=gP (f:=λv=>(x v∩z).card) (gS (z∪y));rw[sum_union m,<- mZ x z] at p
 have o:(∑ v∈z,(Ag x v).card) ≤
  (∑ v∈z,((Ag x v).card-1))+z.card:=by
  rw[gT z,<- hD];exact ek (λw _=>by omega)
 have:(ic x z).card=y.card:=rfl;have b:0<z.card:=Qa ⟨source,j⟩;omega
end G4.a8
namespace G4.a8
open Finset
open scoped BigOperators
lemma rk {V:Type}[Fintype V][DecidableEq V]{z:V->O V}{A:O V}{w:V}:w∈ic z A<->w∉A/\∃v∈A,v∈z w:=by simp[ic]
namespace au
variable {N:Nat} {D:au N}
lemma CA {g a b:Fin N}(w:a∈D.aW g)(u:b∈D.aW g)(z:a≠b):D.aW g={a,b}:=by
 have y:g∉D.c:=λh=>by simp[D.bV _ h] at w
 symm;apply d5;{intro v x;simp only[eg,dD] at x;rcases x with rfl|rfl;{exact w};{exact u}};{rw[D.V _ y];simp[z]}
namespace aA
variable (S:D.aA)
def bQ (_S:D.aA):Nat:=∑ w:Fin N,(D.R w-1)
lemma bX (_hn:0<N):S.bQ+(N-1)=2*(N-D.c.card):=by
 classical
 have u:=mZ D.aW (univ:O (Fin N));change (∑ w:Fin N,D.R w)=_ at u;simp only[inter_univ] at u;have r:∀w,(D.aW w).card=if w∈D.c then 0 else 2:=(by intro w;by_cases q:w∈D.c;{simp[q,D.bV _ q]};{simp[q,D.V _ q]});have y:(∑ w:Fin N,D.R w)=2*(N-D.c.card):=(by rw[u];simp_rw[r];rw[sum_ite];simp[filter_notMem_eq_sdiff,card_sdiff_of_subset (gS _),Nat.mul_comm]);let z:O (Fin N):=univ.erase S.output;have v:D.R S.output=0:=(by simp[R,S.cz]);have s:=sum_erase_add univ (λw:Fin N=>D.R w-1) (h8 S.output);have t:=sum_erase_add univ D.R (h8 S.output);simp only[v,Nat.zero_sub,fV] at s t;have n:(∑ x∈z,(D.R x-1))+z.card=∑ x∈z,D.R x:=(by rw[gT z,<- hD];apply sum_congr rfl;intro w q;have o:=S.cA w (gR q);simpa using e4 (show 1≤D.R w by omega));have p:z.card=N-1:=(by simp[z]);unfold bQ;rw[<-s,<-p,n,t,y]
def U (_S:D.aA)(x:Fin N):O (Fin N):=univ.filter λw=>D.n {x} w=true
lemma t {x w}:w∈S.U x<->D.n {x} w=true:=by simp[U]
lemma kh {x}(_hx:x∈D.c):∀w∈S.U x,w≠x->(D.aW w∩S.U x).Nonempty:=by intro w r t;have val:=S.t.mp r;have z:w∉D.c:=(by intro q;simp[D.K _ _ q,t] at val);rw[D.S _ _ z] at val;cases p:D.bT w;{simp[p] at val;obtain⟨v,y⟩:=hF.mp (by rw[D.V _ z];decide:0<(D.aW w).card);exact⟨v,gY.mpr ⟨y,S.t.mpr (val _ y)⟩⟩};{simp[p] at val;obtain⟨v,y,u⟩:=val;exact⟨v,gY.mpr ⟨y,S.t.mpr u⟩⟩}
lemma kP {x}(o:x∈D.c)(T:O (Fin N))(m:∀w∈T,2≤D.R w):(ic D.aW (S.U x)).card≤1+(S.U x∩T).card+(S.bQ-T.card):=by
 classical
 have s:x∈S.U x:=(by simp[U,D.K _ _ o]);have y:=ye D.aW (S.U x) (source:=x) s (S.kh o);change (ic D.aW (S.U x)).card ≤ 1+∑ w∈S.U x,(D.R w-1) at y;let u (w:Fin N):Nat:=if w∈T then 1 else 0;let z (w:Fin N):Nat:=D.R w-1-u w;have split (A:O (Fin N)):(∑ w∈A,(D.R w-1))=(A∩T).card+∑ w∈A,z w:=(by have t (w:Fin N):D.R w-1=u w+z w:=(by by_cases p:w∈T;{have n:=m w p;simp only[u,p,gJ,z];omega};{simp[u,p,z]});simp_rw[t];rw[hD];have r:A.filter (λw=>w∈T)=A∩T:=(by ext w;simp);congr 1;simp only[u,sum_boole,r,gB]);have q:=gP (f:=z) (gS (S.U x));have v:=split univ;change S.bQ=_ at v;rw[gV] at v;rw[split] at y;omega
instance decidableAdj (v w) : Decidable (S.p v w) := by
 unfold p
 infer_instance
noncomputable instance decidableBranch (w) : Decidable (S.iM w) := by
 unfold iM
 infer_instance
def jB (R:O (Fin N)):O (Fin N):=R.filter S.iM
def uy (R:O (Fin N)):O (Fin N):=R.filter λw=>¬S.iM w
def kg (R:O (Fin N))(v w:Fin N):Prop:=∀z∈R,S.p w z->S.p v z
instance decidableDominates (R) (v w) : Decidable (S.kg R v w) := by
 unfold kg
 infer_instance
def mF (R:O (Fin N))(v:Fin N):O (Fin N):=((S.jB R).erase v).filter (S.kg R v)
def kB (R:O (Fin N))(v:Fin N):O (Fin N):=(S.uy R).filter (S.p v)
def lE (R:O (Fin N)):O (Fin N):=(S.jB R).image D.T
lemma m7 {R:O (Fin N)}(z:∀{v w},v∈R->w∈R->D.T v=D.T w->v=w):(S.jB R).card≤S.bQ:=by
 classical
 let T:=S.lE R;have y:T.card=(S.jB R).card:=(by apply card_image_of_injOn;intro a p b q u;exact z ((vR p).1) ((vR q).1) u);have x:T.card≤∑ w∈T,(D.R w-1):=(by rw[gT T];apply ek;intro w s;obtain⟨v,r,rfl⟩:=Qb s;have t:2≤D.R (D.T v):=(vR r).2;omega);rw[<-y];exact x.trans (gP (f:=λw=>D.R w-1) (gS T))
lemma ur {R:O (Fin N)}(y:R⊆D.c){x:Fin N}:(S.U x∩S.lE R).card≤1+(S.mF R x).card:=by
 classical
 have t:S.U x∩S.lE R⊆(insert x (S.mF R x)).image D.T:=(by intro w r;obtain⟨v,q,rfl⟩:=Qb (Q9 r).2;have p:v∈D.c:=y ((vR q).1);have u:=S.t.mp (Q9 r).1;have s:S.kg R x v:=λz _ hvz=>S.yS p u z hvz;apply gX.mpr;refine⟨v,?_,rfl⟩;by_cases e:v=x;{simp[e]};{exact mem_insert_of_mem (Q6 ⟨h7.mpr ⟨e,q⟩,s⟩)});exact (dO t).trans (card_image_le.trans ((card_insert_le _ _).trans (by omega)))
lemma qu {R:O (Fin N)}(z:R⊆D.c){v:Fin N}(t:v∈R):(ic D.aW (S.U v)).card≤2+(S.mF R v).card+(S.bQ-(S.lE R).card):=by have s:∀w∈S.lE R,2≤D.R w:=(by intro w u;obtain⟨x,y,rfl⟩:=Qb u;exact (vR y).2);have r:=S.kP (z t) _ s;have q:=S.ur z (x:=v);omega
def jp (R:O (Fin N))(v:Fin N):Prop:=∃p∈S.jB R,S.p v p/\∀u∈S.kB R v,¬S.kg R p u
noncomputable instance decidableNeedsNewExit (R) (v) :
   Decidable (S.jp R v) :=by
 unfold jp
 infer_instance
lemma qt {R:O (Fin N)}(x:R⊆D.c)(s:∀{v w},v∈R->w∈R->D.T v=D.T w->v=w){v:Fin N}(hv:v∈R):(S.kB R v).card+(if S.jp R v then 1 else 0)≤(ic D.aW (S.U v)).card:=by
 classical
 let U:=S.kB R v;let L:=ic D.aW (S.U v);have q:=x hv;have y (u:Fin N)(t:u∈U):u∈R/\¬S.iM u/\S.p v u:=(by obtain⟨h₁,h₂⟩:=vR t;obtain⟨t,hn⟩:=vR h₁;exact⟨t,hn,h₂⟩);have n (u:Fin N)(t:u∈U):∃g,D.v u g:=S.yk (x (y u t).1) (y u t).2.1 q (S.z (y u t).2.2);let e (u:Fin N):Fin N:=if h:u∈U then Classical.choose (n u h) else v;have hx (u:Fin N)(t:u∈U):D.v u (e u):=(by simp only[e,fY t];exact dv (n u t));have k:U.image e⊆L:=(by intro w hw;obtain⟨u,t,rfl⟩:=Qb hw;have hi:=y u t;obtain⟨i,z,hz,on⟩:=S.rJ (x hi.1) q (S.z hi.2.2) (hx u t);apply rk.mpr;refine⟨?_,z,S.t.mpr on,hz⟩;intro j;exact dS (i.symm.trans (S.t.mp j)));have o:(U.image e).card=U.card:=(by apply card_image_of_injOn;intro a Z b hb y1;have hA:=y a Z;have hB:=y b hb;apply s hA.1 hB.1;have y2:D.v b (e a):=y1.symm▸hx b hb;exact S.ru q (x hA.1) (x hB.1) hA.2.2 hB.2.2 (hx a Z) y2);change U.card+(if S.jp R v then 1 else 0)≤L.card;by_cases r:S.jp R v;{rw[gl r];obtain⟨p,hp,zv,hn⟩:=r;have zz:p∈D.c:=x ((vR hp).1);obtain⟨g,_,i,_,a,Z,b,hb,Q,c,_,_,zs⟩:=S.yi q zz zv;have hg:g∈L:=(by apply rk.mpr;refine⟨?_,a,S.t.mpr c,Z⟩;intro j;exact dS (i.symm.trans (S.t.mp j)));have f:g∉U.image e:=(by intro d;obtain⟨u,t,eq⟩:=Qb d;have V:D.v u g:=eq▸hx u t;have m:=D.xj V;rw[CA Z hb Q,eg,dD] at m;have uh:=y u t;rcases m with ea|eb;{have vu:D.n {v} (D.T u)=true:=ea.symm▸c;exact S.ld (x uh.1) q vu (S.z uh.2.2)};{have pu:D.n {p} (D.T u)=true:=eb.symm▸zs;apply (hn _ t);exact λz _ huz=>S.yS (x uh.1) pu z huz});have ct:=dO (insert_subset hg k);rw[hC f,o] at ct;exact ct};{have l:=dO k;rw[o] at l;simpa[r] using l}
lemma r5 {R:O (Fin N)}(y:R⊆D.c)(z:∀{v w},v∈R->w∈R->D.T v=D.T w->v=w){v:Fin N}(u:v∈R):(S.kB R v).card+(if S.jp R v then 1 else 0)≤2+(S.mF R v).card+(S.bQ-(S.jB R).card):=by have s:=S.qt y z u;have t:=S.qu y u;have p:(S.lE R).card=(S.jB R).card:=(by apply card_image_of_injOn;intro a q b r x;exact z ((vR q).1) ((vR r).1) x);rw[p] at t;exact s.trans t
end aA
end au
end G4.a8
namespace G4.a9
abbrev aM:=Y (Nat×Nat)
abbrev aN:=Y Nat
def rx (y:Y Nat):Nat:=y.foldl (λz i=>z|||(1<<< i)) 0
def hO (n w:Nat):Nat:=(List.range n).countP w.testBit
def hW (n w:Nat):Y Nat:=(List.range n).filter w.testBit
def iC (J:Y Nat)(v:Nat):Nat:=(J.findIdx? (λs=>s.testBit v)).getD 0
def iZ (n:Nat):Nat:=(1<<<n)-1
def hV (z:aN)(v:Nat):Nat:=z.getD v 0
def j6 (n v:Nat):Nat:=iZ n^^^(1<<<v)
def my (g z:aN)(b r:Nat):Bool:=(hV g r&&&(hV z b|||(1<<<b)))==0
def tY (g z:aN)(u t:Nat):Bool:=
 let n:=g.length;let b:=iZ n^^^u;let x:=hO n b
 x≤t&&(hW n b).all λv=>
  let s:=((hW n (b&&&j6 n v)).filter (my g z v)).length;let yu:=hW n (hV g v&&&u)
  let y:=(hW n (hV g v&&&b)).any (λw=>
   yu.all (λj=> !my g z w j))
  yu.length+(if y then 1 else 0)≤2+(t-x)+s
def oS (n:Nat)(z:Y (Nat×Nat)):aN:=(List.range n).map (λi=>z.foldl (λacc (a,b)=>if a==i then acc|||(1<<<b) else if b==i then acc|||(1<<<a) else acc) 0)
def iO (g:aN):aN:=g.map (λz=>iZ g.length^^^z)
lemma AB (p q:Nat):(1<<<p).testBit q=decide (q=p):=by apply uS;simp only[du,eA,e9,Qj];omega
lemma t6 {n m q:Nat}:q∈hW n m<->q<n/\m.testBit q=true:=by simp[hW]
lemma kX (n m:Nat):(hW n m).length=hO n m:=by simp[hW,hO,d6]
lemma zX (l:Y Nat)(i z:Nat):(l.foldl (λz a=>z|||(1<<<a)) z).testBit i=(z.testBit i||decide (i∈l)):=by induction l generalizing z with|nil=>simp;|cons a l y=>rw[f9,y,fj,AB];simp[fJ]
lemma AZ (l:Y Nat)(i:Nat):(rx l).testBit i=decide (i∈l):=by simp[rx,zX]
def ze (i z:Nat)(e:Nat×Nat):Nat:=if e.1=i then z|||(1<<<e.2) else if e.2=i then z|||(1<<<e.1) else z
def jh (i j:Nat)(e:Nat×Nat):Prop:=(e.1=i/\e.2=j)\/(e.2=i/\e.1=j)
private instance endpointDecidable (i j : Nat) (e : Nat × Nat) :
   Decidable (jh i j e) :=by
 unfold jh
 infer_instance
lemma BF (i j z:Nat)(e:Nat×Nat):(ze i z e).testBit j=(z.testBit j||decide (jh i j e)):=by rcases e with⟨a,b⟩;change ((if a=i then z|||(1<<<b) else if b=i then z|||(1<<<a) else z).testBit j)= (z.testBit j||decide (jh i j (a,b)));by_cases h₁:a=i;{have x:(j=b)<->jh i j (a,b):=(by unfold jh;dsimp;omega);rw[gl h₁,fj,AB,decide_eq_decide.mpr x]};{by_cases h₂:b=i;{have x:(j=a)<->jh i j (a,b):=(by unfold jh;dsimp;omega);rw[fR h₁,gl h₂,fj,AB,decide_eq_decide.mpr x]};{have y:¬jh i j (a,b):=(by unfold jh;dsimp;omega);simp[h₁,h₂,y]}}
lemma z9 (l:Y (Nat×Nat))(i j z:Nat):(l.foldl (ze i) z).testBit j=(z.testBit j||l.any (λe=>decide (jh i j e))):=by induction l generalizing z with|nil=>simp;|cons e t y=>rw[f9,y,BF,fJ,fH]
lemma r8 {n i j:Nat}(l:Y (Nat×Nat))(h:i<n):(hV (oS n l) i).testBit j=true<->∃e∈l,(e.1=i/\e.2=j)\/(e.2=i/\e.1=j):=by have g:hV (oS n l) i=l.foldl (ze i) 0:=(by unfold hV;rw[dB _ _ (by simp[oS,h])];simp[oS];congr 1);simp[g,z9,jh]
def pG (g:aN)(p q:Nat):Bool:=(hV g p).testBit q
def iH (g z:aN)(p q:Nat):Bool:=pG g p q&& !(hW g.length (hV g p)).all (λu=>(hV g q&&&(hV z u|||(1<<<u)))==0)
def pX (g z:aN):aN:=(List.range g.length).map λp=>rx ((List.range g.length).filter λq=>iH g z p q||iH g z q p)
def mG (g z:aN)(p X:Nat):Bool:=let y:=hV g p&&&X;(hV z p&&&X)==0 && (y==0 || ((y&&&(y-1))==0&&(hV g y.log2&&&X)==0))
def t7 (g z:aN):Nat->Nat->Nat->Nat->Y Nat
|0,_,_,X=>[X]
|y+1,p,skip,X=>(if mG g z p X then t7 g z y (p+1) skip (X|||(1<<<p)) else []) ++ (if skip=0 then [] else t7 g z y (p+1) (skip-1) X)
def xY (g z:aN)(y:Nat):Y Nat:=(t7 g (pX g z) g.length 0 y 0).filter (λu=>tY g z u y)
def ui:Y Nat->Y Nat->Bool
|[],[]=>true
|a::as,b::z=>beq a b&&ui as z
|_,_=>false
lemma ym:∀(y z:Y Nat),ui y z=true<->y=z
|[],[]=>by simp[ui]
|[],_::_=>by simp[ui]
|_::_,[]=>by simp[ui]
|a::as,b::x=>by simp only[ui,eA,gC,ym,List.cons.injEq]
def Av (x:Nat):Nat:=land (shiftRight 0xd6cb23b238dab238da8da691b238da8da6918da691691448 (mul (land x 63) 3)) 7
def tq (x:Nat):Nat:=add (Av x) (Av (shiftRight x 6))
lemma y7:∀y:Fin 64,Av y.val=hO 6 y.val:=by decide
lemma AF (a b x:Nat):hO (a+b) x=hO a x+hO b (x>>>a):=by induction b with|zero=>simp[hO];|succ b z=>unfold hO at z ⊢;rw[<- fI,Qo,Qo,Ql,Ql,eP,eP,Qp,Qp,dg,z,fI]
lemma zk (k x:Nat):hO k (x % 2^k)=hO k x:=by unfold hO;apply Qr;intro i z;rw[fk] at z;exact Nat.testBit_mod_two_pow x k i▸by simp[z]
lemma CK {n m x:Nat}(z:n≤m)(w:x<2^n):hO n x=hO m x:=by
 suffices ∀d,hO (n+d) x=hO n x by have:=this (m-n);rw[Nat.add_sub_cancel' z] at this;exact this.symm
 intro d;induction d with
 |zero=>rfl
 |succ d y=>unfold hO at y ⊢;rw[<- fI,Qo,Ql,eP,Qp];rw[dh (dY w (dF (by decide) (Nat.le_add_right n d)))];simpa using y
lemma Aw {n x:Nat}(v:n≤12)(w:x<2^n):tq x=hO n x:=by
 have z:∀y,Av y=Av (y % 64):=λy=>by
  unfold Av;have u:y&&&63=y % 64:=Nat.and_two_pow_sub_one_eq_mod y 6;have t:(y % 64)&&&63=y % 64:=by rw[Nat.and_two_pow_sub_one_eq_mod _ 6,Nat.mod_mod]
  change (0xd6cb23b238dab238da8da691b238da8da6918da691691448>>>((y&&&63)*3))&&&7= (0xd6cb23b238dab238da8da691b238da8da6918da691691448>>>(((y % 64)&&&63)*3))&&&7;rw[u,t]
 rw[CK v w,show (12:Nat)=6+6 from rfl,AF];change Av x+Av (x>>>6)=_;rw[z x,z (x>>>6),y7 ⟨x % 64,gH _ (by decide)⟩,y7 ⟨(x>>>6) % 64,gH _ (by decide)⟩];exact congrArg₂ (·+·) (zk 6 x) (zk 6 (x>>>6))
inductive GDL|nil|cons:Nat->Nat->Nat->Nat->GDL->GDL
inductive GFL|nil|cons:Nat->Nat->Nat->GFL->GFL
def n8 (x:Nat):Y Nat->Nat->Nat->Nat
|[],_,z=>z
|v::w,y,z=>n8 x w (shiftLeft y 1) (Bool.rec z (lor z y) (beq (land v x) 0))
lemma nW (x k:Nat):beq (land x (1<<<k)) 0= !x.testBit k:=by change beq (x&&&(1<<<k)) 0= !x.testBit k;apply uS;simp only[gC,ed];constructor;{intro y;have:=gK (·.testBit k) y;rw[f0,AB] at this;simpa using this};{intro w;apply dy;intro j;rw[f0,AB,eB];by_cases z:j=k<;>simp_all}
lemma jx (n q:Nat):(iZ n).testBit q=decide (q<n):=by unfold iZ;rw[show (1<<<n)=2^n by simp[Nat.shiftLeft_eq]];exact d8 n q
lemma B9 (n:Nat):iZ n<2^n:=by unfold iZ;rw[show (1<<<n)=2^n by simp[Nat.shiftLeft_eq]];exact Nat.sub_lt (fh n) (by decide)
lemma BU {n a b:Nat}(x:a<2^n)(y:b<2^n):a^^^b<2^n:=by apply Nat.lt_pow_two_of_testBit;intro k z;rw[f7,dh (dY x (dF (by decide) z)),dh (dY y (dF (by decide) z))];rfl
lemma se (w:Nat):∀(y:Y Nat)(k z r:Nat),(n8 w y (1<<<k) z).testBit r=(z.testBit r||(decide (k≤r/\r<k+y.length)&&beq (y.getD (r-k) 0&&&w) 0))
|[],k,z,r=>by simp[n8]
|u::y,k,z,r=>by unfold n8;have t:shiftLeft (1<<<k) 1=1<<<(k+1):=(by simp[Nat.shiftLeft_eq,Nat.pow_succ]);rw[t,se w y (k+1)];have v:testBit (Bool.rec (motive:=λ_=>Nat) z (lor z (1<<<k)) (beq (land u w) 0)) r=(z.testBit r||(beq (u&&&w) 0&&decide (r=k))):=(by change testBit (Bool.rec (motive:=λ_=>Nat) z (z|||(1<<<k)) (beq (u&&&w) 0)) r=_;cases q:beq (u&&&w) 0;{simp};{dsimp only;rw[fj,AB];simp});rw[v];simp only[eG];by_cases x:r=k;{subst x;rw[decide_eq_false (by omega:¬(r+1≤r/\r<r+1+y.length)),fq (by omega:r≤r/\r<r+(y.length+1))];simp only[decide_true,fG,Bool.false_and,fK,fF,ga,List.getD_cons_zero]};{by_cases s:r<k;{rw[decide_eq_false (by omega:¬(k+1≤r/\r<k+1+y.length)),decide_eq_false (by omega:¬(k≤r/\r<k+(y.length+1)))];simp only[x,decide_false,fu,Bool.false_and,fK]};{rw[show r-k=(r-(k+1))+1 by omega,List.getD_cons_succ,show decide (k+1≤r/\r<k+1+y.length)=decide (k≤r/\r<k+(y.length+1)) from decide_eq_decide.mpr (by omega)];simp only[x,decide_false,fu,fK]}}
lemma kJ (g z:aN)(v r:Nat):(n8 (hV z v|||(1<<<v)) g 1 0).testBit r=(decide (r<g.length)&&my g z v r):=by have y:=se (hV z v|||(1<<<v)) g 0 0 r;simp only[Nat.shiftLeft_zero,eB,fE,go,true_and,fS,Nat.sub_zero] at y;rw[y];rfl
def mH (g:aN)(z:Nat):Y Nat->Y Nat->Nat->GDL
|w::v,[],y=>let x:=n8 y g 1 0;.cons y w x (land x (xor z y)) (mH g z v [] (shiftLeft y 1))
|w::v,u::t,y=>let x:=n8 (lor u y) g 1 0;.cons y w x (land x (xor z y)) (mH g z v t (shiftLeft y 1))
|[],_,_=>.nil
def j5 (g z:aN)(n:Nat):Nat->GDL->Prop
|k,.nil=>k=n
|k,.cons bv gv dm dpv rest=>k<n/\bv=1<<<k/\gv=hV g k/\ dm=n8 (hV z k|||(1<<<k)) g 1 0/\ dpv=(dm&&&j6 n k)/\j5 g z n (k+1) rest
lemma v6 (g z:aN):∀(k:Nat),k≤g.length->j5 g z g.length k (mH g (iZ g.length) (g.drop k) (z.drop k) (1<<<k)):=by
 have w:∀d k,k+d=g.length->j5 g z g.length k (mH g (iZ g.length) (g.drop k) (z.drop k) (1<<<k)):=by
  intro d;induction d with
  |zero=>intro k t;rw[Qh (by omega)];exact t
  |succ d p=>
   intro k t;have y:k<g.length:=by omega
   rw[da y];have u:shiftLeft (1<<<k) 1=1<<<(k+1):=(by simp[Nat.shiftLeft_eq,Nat.pow_succ]);have s:g[k]=hV g k:=by unfold hV;rw[dB _ _ y]
   cases v:z.drop k with|nil=>have r:hV z k=0:=(by unfold hV;rw[dG _ _ (List.drop_eq_nil_iff.mp v)]);unfold mH;dsimp only;refine⟨y,rfl,s,by rw[r,gt],rfl,?_⟩;rw[u,<- show z.drop (k+1)=[] by rw[<- List.drop_drop,v];rfl];exact p (k+1) (by omega);|cons n m=>{have x:k<z.length:=(by by_contra q;rw[Qh (eT q)] at v;cases v);rw[da x] at v;injection v with h1 h2;unfold mH;dsimp only;refine⟨y,rfl,s,by rw[<- h1];unfold hV;rw[dB _ _ x];rfl,rfl,?_⟩;rw[u,<- h2];exact p (k+1) (by omega)}
 intro k o;exact w (g.length-k) k (Nat.add_sub_cancel' o)
lemma j8 {n k:Nat}(z:k<n):(List.range n).drop k=k::(List.range n).drop (k+1):=by have y:k<(List.range n).length:=(by simp[z]);rw[da y];simp
def sl (y:Nat)(x:GDL)(z:Nat):Nat:=GDL.rec (motive:=λ_=>Nat->Nat) (λz=>z) (λbu _ dmu _ _ ih z=>ih (Bool.rec (land z dmu) z (beq (land y bu) 0))) x z
lemma y9 (g z:aN)(v q:Nat):∀(k:Nat)(s:GDL)(y:Nat),j5 g z g.length k s->(sl v s y).testBit q=(y.testBit q&&((List.range g.length).drop k).all λu=> !v.testBit u||(decide (q<g.length)&&my g z u q)):=by
 intro k s;induction s generalizing k with
 |nil=>intro y w;change k=g.length at w;rw[Qh (by simp[w])];simp[sl]
 |cons o n t p x r=>intro y ⟨hlt,hbu,_,hdmu,_,hrest⟩;rw[j8 hlt,fN];change (sl v x (Bool.rec (motive:=λ_=>Nat) (land y t) y (beq (land v o) 0))).testBit q=_;rw[r (k+1) _ hrest,hbu,nW];cases v.testBit k;{change (y.testBit q&&_)=_;simp};{change ((y&&&t).testBit q&&_)=_;rw[f0,hdmu,kJ];simp[Bool.and_assoc]}
def lB (z:Nat)(y:GDL):GDL->Y (Nat×Nat)
| .nil=>[]
| .cons v w _ _ x=>(v,land w (xor z (sl w y z)))::lB z y x
lemma lW (g z:aN)(y:GDL)(o:j5 g z g.length 0 y):∀(k:Nat)(n:GDL),j5 g z g.length k n->lB (iZ g.length) y n=((List.range g.length).drop k).map λp=>(1<<<p,rx ((List.range g.length).filter λq=>iH g z p q)):=by
 intro k n;induction n generalizing k with
 |nil=>intro t;change k=g.length at t;rw[Qh (by simp[t])];rfl
 |cons a l b c j f=>
  intro ⟨hlt,hbp,hgp,_,_,hrest⟩;rw[j8 hlt,fB];unfold lB;congr 1
  . rw[hbp];congr 1;apply dy;intro q;rw[AZ];change (l&&&(iZ g.length^^^sl l y (iZ g.length))).testBit q=_;rw[f0,f7,jx,y9 g z l q 0 y (iZ g.length) o,jx,Qu,hgp];apply uS;by_cases i:q<g.length
    . simp only[i,decide_true,fF,fL,eA,ed,e9,f4,fk,true_and,iH,pG];constructor<;>rintro⟨r,w⟩<;>refine⟨r,tP λv=>?_⟩
      . have m:(List.range g.length).all (λu=> !(hV g k).testBit u||my g z u q)=true:=wR λx e=>by by_cases s:(hV g k).testBit x=true;{exact dI.mpr (L (uL v x (t6.mpr ⟨Q4 e,s⟩)))};{simp[tP s]}
        rw[m] at w;cases w
      . have m:(hW g.length (hV g k)).all (λu=>my g z u q)=true:=wR λu d=>by have ⟨hu1,hu2⟩:=t6.mp d;have h:=uL v u (vA hu1);simp[hu2] at h;exact h
        exact dS (w.symm.trans m)
    . simp[i]
  . exact f (k+1) hrest
def uA (v w:Nat):Y (Nat×Nat)->Nat->Nat
|[],z=>z
|(u,x)::y,z=>uA v w y (Bool.rec (lor z u) z (beq (land x v) 0))
lemma tF (p w r:Nat):∀(u:Y (Nat×Nat)) (z:Nat),(uA (1<<<p) w u z).testBit r=(z.testBit r||u.any λx=>x.2.testBit p&&x.1.testBit r)
|[],z=>by simp[uA]
|(t,v)::y,z=>by unfold uA;rw[tF p w r y,nW,fH];cases v.testBit p;{change (z.testBit r||_)=_;simp};{change ((z|||t).testBit r||_)=_;rw[fj];simp[fJ]}
def o3 (z:Y (Nat×Nat)):GDL->Y (Nat×Nat)->GFL
| .cons bp gp _ _ gr,(_,pcp)::pr=>.cons bp gp (uA bp pcp z pcp) (o3 z gr pr)
|_,_=>.nil
def sT (g z:aN)(n:Nat):Nat->GFL->Prop
|k,.nil=>k=n
|k,.cons bp gp fp rest=>k<n/\bp=1<<<k/\gp=hV g k/\fp=hV z k/\sT g z n (k+1) rest
lemma sf (g z:aN)(y:GDL)(u:j5 g z g.length 0 y):let x:=lB (iZ g.length) y y
 ∀(k:Nat)(q:GDL),j5 g z g.length k q->
 sT g (pX g z) g.length k (o3 x q (lB (iZ g.length) y q)):=by
 intro x k q;induction q generalizing k with
 |nil=>intro s;change k=g.length at s;exact s
 |cons l m o p w j=>intro ⟨hlt,hbp,hgp,hdmp,hdpp,hrest⟩;have v:=lW g z y u 0 y u;rw[Qu] at v;have t:lB (iZ g.length) y (.cons l m o p w)=(1<<<k,rx ((List.range g.length).filter λr=>iH g z k r))::lB (iZ g.length) y w:=(by have n:=lW g z y u k (.cons l m o p w) ⟨hlt,hbp,hgp,hdmp,hdpp,hrest⟩;rw[j8 hlt,fB] at n;rw[n,lW g z y u (k+1) w hrest]);rw[t];unfold o3;refine⟨hlt,hbp,hgp,?_,j (k+1) hrest⟩;rw[hbp];apply dy;intro r;rw[tF];dsimp only[x];rw[v,List.any_map,AZ];unfold hV pX;rw[dB _ _ (by simp[hlt])];simp only[eE,dW,AZ];apply uS;simp only[f3,e9,f4,fk,eC,Qm,eA,AZ,AB];exact⟨λh=>h.elim (λ⟨hr,h⟩=>⟨hr,E h⟩) (λ⟨_,hq,⟨_,h⟩,rfl⟩=>⟨hq,L h⟩),λ⟨hr,h⟩=>h.elim (λh=>E ⟨hr,h⟩) (λh=>L ⟨r,hr,⟨hlt,h⟩,rfl⟩)⟩
def oT (y z:Nat)(x:GDL):Bool:=GDL.rec (motive:=λ_=>Bool) false (λbw _ _ dpw _ ih=>Bool.rec (Bool.rec ih true (beq (land z dpw) 0)) ih (beq (land y bw) 0)) x
lemma w7 (g z:aN)(x u:Nat):∀(k:Nat)(n:GDL),j5 g z g.length k n->oT (x&&&(iZ g.length^^^u)) (x&&&u) n=((List.range g.length).drop k).any λw=>(x&&&(iZ g.length^^^u)).testBit w&&(hW g.length (x&&&u)).all λj=> !my g z w j:=by
 intro k n;induction n generalizing k with
 |nil=>intro r;change k=g.length at r;rw[Qh (by simp[r])];rfl
 |cons a b c o i h=>intro ⟨hlt,hbw,_,hdmw,hdpw,hrest⟩;rw[j8 hlt,fH];unfold oT at h ⊢;dsimp only;rw[h (k+1) hrest,hbw,nW];cases v:(x&&&(iZ g.length^^^u)).testBit k;{simp};{have m:u.testBit k=false:=(by rw[f0,f7,jx] at v;simp only[hlt,decide_true,fL,eA,ed] at v;exact v.2);have t:beq (land (x&&&u) o) 0=(hW g.length (x&&&u)).all (λj=> !my g z k j):=(by change beq ((x&&&u)&&&o) 0=_;apply uS;simp only[gC,ez,t6,ed];constructor;{intro d j ⟨s,y⟩;have:=gK (·.testBit j) d;rw[f0,eB,y,fF,hdpw,f0,hdmw,kJ] at this;have l:j≠k:=(by intro f;subst f;rw[f0,m,fu] at y;cases y);have q:(j6 g.length k).testBit j=true:=(by unfold j6;rw[f7,jx,AB];simp[s,l]);rw[q,fG] at this;simpa[s] using this};{intro p;apply dy;intro j;rw[f0,eB,hdpw,f0,f0,hdmw,kJ];by_cases s:j<g.length;{by_cases y:(x&&&u).testBit j=true;{have e:=p j ⟨s,y⟩;rw[f0] at y;simp[s,y,e]};{rw[f0] at y;simp[tP y]}};{simp[s]}});rw[t];cases (hW g.length (x&&&u)).all (λj=> !my g z k j)<;>simp}
def rS (w:GDL)(z u b:Nat)(t:GDL):Bool:=
 GDL.rec (motive:=λ_=>Bool) true
  (λbv gv _ dpv _ ih=>
   Bool.rec
    (let y:=land gv u
     Bool.rec
      (let x:=tq y
       Bool.rec
        (let v:=add z (tq (land b dpv))
         Bool.rec
          (Bool.rec (Bool.rec ih false (oT (land gv b) y w))
           false (ble (add v 1) x))
          ih (ble (add x 1) v))
        ih (ble (add x 1) z))
      ih (beq y 0))
    ih (beq (land b bv) 0)) t
lemma AD (z x w:Nat)(u y:Bool):Bool.rec (motive:=λ_=>Bool) (Bool.rec (motive:=λ_=>Bool) (Bool.rec (motive:=λ_=>Bool) (Bool.rec (motive:=λ_=>Bool) y false u) false (ble (z+w+1) x)) y (ble (x+1) (z+w))) y (ble (x+1) z)=(decide (x+(if u=true then 1 else 0)≤z+w)&&y):=by
 cases l:ble (x+1) z
 . cases p:ble (x+1) (z+w)
   . cases q:ble (z+w+1) x
     . have n:¬(x+1≤z+w):=λh=>by rw[gF.mpr h] at p;cases p
       have o:¬(z+w+1≤x):=λh=>by rw[gF.mpr h] at q;cases q
       have r:x=z+w:=(by omega);cases u<;>simp[r]
     . have m:=gF.mp q;have s:¬(x+(if u=true then 1 else 0)≤z+w):=(by cases u<;>simp<;>omega);simp[s]
   . have t:=gF.mp p;have v:x+(if u=true then 1 else 0)≤z+w:=(by cases u<;>simp<;>omega);simp[v]
 . have t:=gF.mp l;have v:x+(if u=true then 1 else 0)≤z+w:=(by cases u<;>simp<;>omega);simp[v]
lemma y8 (g z:aN)(N:g.length≤11)(y u:Nat)(c:u<2^g.length)(Q:2≤y)(x:GDL)(i:j5 g z g.length 0 x):let b:=iZ g.length^^^u
 ∀(k:Nat)(h:GDL),j5 g z g.length k h->
 rS x y u b h=
  ((List.range g.length).drop k).all λv=>
   !b.testBit v ||
   decide (((hW g.length (hV g v&&&u)).length +
    if (hW g.length (hV g v&&&b)).any (λw=>(hW g.length (hV g v&&&u)).all (λj=> !my g z w j))
    then 1 else 0)≤y+((hW g.length (b&&&j6 g.length v)).filter (my g z v)).length):=by
 intro b k h;induction h generalizing k with
 |nil=>intro l;change k=g.length at l;rw[Qh (by simp[l])];rfl
 |cons bv q V m e d=>intro ⟨hlt,hbv,hgv,hdmv,hdpv,hrest⟩;rw[j8 hlt,fN];unfold rS at d ⊢;dsimp only;rw[d (k+1) hrest,hbv,nW];cases b.testBit k;{simp};{simp only[fD,fE];have s:tq (q&&&u)=(hW g.length (hV g k&&&u)).length:=(by rw[hgv,Aw (n:=g.length) (by omega) (e5 eX c),kX]);have t:tq (b&&&m)=((hW g.length (b&&&j6 g.length k)).filter (my g z k)).length:=(by rw[Aw (n:=g.length) (by omega) (e5 Nat.and_le_left (BU (B9 g.length) c)),<- kX];unfold hW;rw[List.filter_filter];congr 1;apply List.filter_congr;intro r a;rw[fk] at a;rw[hdpv,f0,f0,f0,hdmv,kJ];simp only[a,decide_true,fF];cases b.testBit r<;>cases (j6 g.length k).testBit r<;>cases my g z k r<;>rfl);have p:oT (q&&&b) (q&&&u) x=(hW g.length (hV g k&&&b)).any (λw=>(hW g.length (hV g k&&&u)).all (λj=> !my g z w j)):=(by rw[w7 g z q u 0 x i,Qu,hgv];unfold hW;apply uS;simp only[eC,f4,fk,eA];exact⟨λ⟨w,hw,hb1,hall⟩=>⟨w,⟨hw,hb1⟩,hall⟩,λ⟨w,⟨hw,hb1⟩,hall⟩=>⟨w,hw,hb1,hall⟩⟩);cases Z:beq (land q u) 0;{dsimp only;change Bool.rec (motive:=λ_=>Bool) (Bool.rec (motive:=λ_=>Bool) (Bool.rec (motive:=λ_=>Bool) (Bool.rec (motive:=λ_=>Bool) _ false (oT (q&&&b) (q&&&u) x)) false (ble (y+tq (b&&&m)+1) (tq (q&&&u)))) _ (ble (tq (q&&&u)+1) (y+tq (b&&&m)))) _ (ble (tq (q&&&u)+1) y)=_;rw[s,t,p];exact AD y _ _ _ _};{have o:q&&&u=0:=Q0 Z;have f:(hW g.length (hV g k&&&u)).length=0:=(by rw[<- hgv,o];unfold hW;simp);dsimp only;rw[f];cases (hW g.length (hV g k&&&b)).any _;{simp};{simp;omega}}}
lemma zV (g z:aN)(o:g.length≤11)(t skip u:Nat)(p:u<2^g.length)(n:hO g.length (iZ g.length^^^u)+skip=t)(y:GDL)(s:j5 g z g.length 0 y):rS y (add 2 skip) u (xor (iZ g.length) u) y=tY g z u t:=by have q:=y8 g z o (2+skip) u p (by omega) y s 0 y s;rw[Qu] at q;change rS y (2+skip) u (iZ g.length^^^u) y=_;rw[q];unfold tY;dsimp only;simp only[show hO g.length (iZ g.length^^^u)≤t by omega,decide_true,fF,show t-hO g.length (iZ g.length^^^u)=skip by omega];apply uS;simp only[ez,t6,fk,f3,ed];constructor;{intro x v ⟨r,w⟩;have:=x v r;simp only[w,Bool.true_eq_false,false_or] at this;exact this};{intro x v r;by_cases w:(iZ g.length^^^u).testBit v=true;{exact L (x v ⟨r,w⟩)};{exact E (tP w)}}
def vn (o p q r s t u v w x y z:Nat):Nat:=Bool.rec (Bool.rec y (Bool.rec x w (beq z 256)) (ble z 512)) (Bool.rec (Bool.rec (Bool.rec v u (beq z 64)) (Bool.rec t s (beq z 16)) (ble z 32)) (Bool.rec (Bool.rec r q (beq z 4)) (Bool.rec p o (beq z 1)) (ble z 2)) (ble z 8)) (ble z 128)
lemma x6 (g:aN){q:Nat}(z:q<11):vn (g.getD 0 0) (g.getD 1 0) (g.getD 2 0) (g.getD 3 0) (g.getD 4 0) (g.getD 5 0) (g.getD 6 0) (g.getD 7 0) (g.getD 8 0) (g.getD 9 0) (g.getD 10 0) (2^q)=hV g q:=by unfold hV vn;interval_cases q<;>rfl
lemma u7 {z:Nat}(v:z≠0)(w:z&&&(z-1)=0):z=2^z.log2:=by
 have t:2^z.log2≤z:=Nat.log2_self_le v;have u:z<2^(z.log2+1):=Nat.lt_log2_self;by_contra r;have s:2^(z.log2+1)=2*2^z.log2:=(by rw[fZ];omega);have x:0<2^z.log2:=fh _;have y:∀m,2^z.log2≤m->m<2^(z.log2+1)->m.testBit z.log2=true:=λm n o=>by rw[testBit,Nat.shiftRight_eq_div_pow];have p:=(Nat.le_div_iff_mul_le x).mpr (by omega:1*2^z.log2≤m);have q:=(Nat.div_lt_iff_lt_mul x).mpr (by omega:m<2*2^z.log2);rw[show m/2^z.log2=1 by omega];rfl
 have:=gK (·.testBit z.log2) w;rw[f0,y z t u,y (z-1) (by omega) (by omega),eB] at this;cases this
def l3 (w:Nat->Nat)(x:Nat)(u:GDL)(t:GFL):Nat->Nat->Y Nat->Y Nat:=
 GFL.rec (motive:=λ_=>Nat->Nat->Y Nat->Y Nat)
  (λskip X z=>Bool.rec z (X::z) (rS u (add 2 skip) X (xor x X) u))
  (λbp gp fp _ ih skip X z=>
   let y:=Nat.rec (motive:=λ_=>Y Nat) z (λs _=>ih s X z) skip
   Bool.rec y (ih skip (lor X bp) y)
    (Bool.rec false
     (let v:=land gp X
      Bool.rec (Bool.rec false (beq (land (w v) X) 0) (beq (land v (sub v 1)) 0))
       true (beq v 0))
     (beq (land fp X) 0))) t
lemma AE {p X:Nat}(z:X<2^p):hO (p+1) (iZ (p+1)^^^X)=hO p (iZ p^^^X)+1:=by unfold hO;rw[Qo,Ql,eP,Qp];rw[show (iZ (p+1)^^^X).testBit p=true by rw[f7,jx,dh z];simp];congr 1;apply Qr;intro i y;rw[fk] at y;rw[f7,f7,jx,jx];simp[y,show i<p+1 by omega]
lemma wN {p X:Nat}:hO (p+1) (iZ (p+1)^^^(X|||(1<<<p)))=hO p (iZ p^^^X):=by unfold hO;rw[Qo,Ql,eP,Qp];rw[show (iZ (p+1)^^^(X|||(1<<<p))).testBit p=false by rw[f7,jx,fj,AB];simp];simp only[dR,↓reduceIte,fV];apply Qr;intro i z;rw[fk] at z;rw[f7,f7,fj,AB,jx,jx,fq z,fq (by omega:i<p+1),decide_eq_false (by omega:i≠p),fK]
lemma t5 (g z:aN)(hn:g.length≤11)(q:Nat)(w:GDL)(V:j5 g z g.length 0 w):∀(p:Nat)(c:GFL),sT g (pX g z) g.length p c->∀(skip X:Nat)(y:Y Nat),X<2^p->hO p (iZ p^^^X)+skip=q->l3 (vn (g.getD 0 0) (g.getD 1 0) (g.getD 2 0) (g.getD 3 0) (g.getD 4 0) (g.getD 5 0) (g.getD 6 0) (g.getD 7 0) (g.getD 8 0) (g.getD 9 0) (g.getD 10 0)) (iZ g.length) w c skip X y=(t7 g (pX g z) (g.length-p) p skip X).filter (λu=>tY g z u q)++y:=by
 intro p c;let t:=vn (g.getD 0 0) (g.getD 1 0) (g.getD 2 0) (g.getD 3 0) (g.getD 4 0) (g.getD 5 0) (g.getD 6 0) (g.getD 7 0) (g.getD 8 0) (g.getD 9 0) (g.getD 10 0);change sT g (pX g z) g.length p c->∀(skip X:Nat)(y:Y Nat),X<2^p->hO p (iZ p^^^X)+skip=q->l3 t (iZ g.length) w c skip X y=(t7 g (pX g z) (g.length-p) p skip X).filter (λu=>tY g z u q)++y;induction c generalizing p with
 |nil=>intro b skip X y r i;change p=g.length at b;subst b;simp only[ga,t7,eM,List.filter_nil];unfold l3;dsimp only;rw[zV g z hn q skip X r i w V];cases tY g z X q<;>rfl
 |cons bp gp fp f Q=>
  intro ⟨hlt,hbp,hgp,hfp,hrest⟩ skip X y r i;rw[show g.length-p=(g.length-(p+1))+1 by omega];unfold t7
  have zs:(Bool.rec (motive:=λ_=>Bool) false
   (let j:=land gp X
    Bool.rec (motive:=λ_=>Bool)
     (Bool.rec (motive:=λ_=>Bool) false (beq (land (t j) X) 0) (beq (land j (sub j 1)) 0))
     true (beq j 0))
   (beq (land fp X) 0))=mG g (pX g z) p X:=by
   unfold mG;rw[hgp,hfp];have v:∀x:Nat,beq x 0=(x==0):=λx=>uS (by simp[Nat.beq_eq])
   change Bool.rec (motive:=λ_=>Bool) false
    (let j:=hV g p&&&X
     Bool.rec (motive:=λ_=>Bool)
      (Bool.rec (motive:=λ_=>Bool) false (beq (t j&&&X) 0) (beq (j&&&(j-1)) 0))
      true (beq j 0))
    (beq (hV (pX g z) p&&&X) 0)=_
   cases a:beq (hV (pX g z) p&&&X) 0;{dsimp only;rw[<- v,a];rfl}
   . dsimp only;rw[<- v,a,fF]
     cases n:beq (hV g p&&&X) 0
     . dsimp only;cases d:beq ((hV g p&&&X)&&&((hV g p&&&X)-1)) 0;{dsimp only;rw[<- v,n,<- v,d];rfl}
       . dsimp only
         have N:(hV g p&&&X)≠0:=λh=>by rw[Q3 h] at n;cases n
         have o:=u7 N (Q0 d);have m:(hV g p&&&X).log2<11:=(by have h2:=(Nat.pow_lt_pow_iff_right (by decide:1<2)).mp (o▸e5 eX r);omega);rw[<- v,n,<- v,d,<- v,fE,fF,o];dsimp only[t];rw[x6 g m,<- o]
     . dsimp only;rw[<- v,n];rfl
  have e:X|||(1<<<p)<2^(p+1):=(by apply Nat.lt_pow_two_of_testBit;intro k hk;rw[fj,AB,dh (dY r (dF (by decide:0<2) (by omega)))];simp[show k≠p by omega]);have Z:X<2^(p+1):=dY r (dF (by decide) (Nat.le_succ p));unfold l3 at Q ⊢;dsimp only;rw[zs,hbp];cases skip with|zero=>simp only[↓reduceIte,fc];cases mG g (pX g z) p X;{rfl};{simpa using Q (p+1) hrest 0 (X|||(1<<<p)) y e (by rw[wN];exact i)}|succ s=>simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel];have l:=Q (p+1) hrest s X y Z (by rw[AE r];omega);cases mG g (pX g z) p X;{simpa using l};{change GFL.rec (motive:=λ_=>Nat->Nat->Y Nat->Y Nat) _ _ f (s+1) (X|||(1<<<p)) (GFL.rec (motive:=λ_=>Nat->Nat->Y Nat->Y Nat) _ _ f s X y)=_;rw[Q (p+1) hrest (s+1) (X|||(1<<<p)) _ e (by rw[wN];exact i),l];simp[List.filter_append,List.append_assoc]}
def CD (g z:aN)(w:Nat):Y Nat:=
 Bool.rec (xY g z w)
  (let n:=g.length
   let y:=sub (shiftLeft 1 n) 1;let v:=mH g y g z 1;let u:=lB y v v;let t:=o3 u v u
   let x:=vn (g.getD 0 0) (g.getD 1 0) (g.getD 2 0) (g.getD 3 0)
    (g.getD 4 0) (g.getD 5 0) (g.getD 6 0) (g.getD 7 0) (g.getD 8 0) (g.getD 9 0) (g.getD 10 0)
   l3 x y v t w 0 [])
  (ble g.length 11)
lemma CC (g z:aN)(y:Nat):CD g z y=xY g z y:=by unfold CD;cases w:ble g.length 11;{rfl};{have x:=v6 g z 0 (go _);have v:=sf g z _ x 0 _ x;simpa[xY,iZ] using t5 g z (gF.mp w) y _ x 0 _ v y 0 [] (by decide) (by simp[hO])}
def o1 (j:Y Bool)(p X:Nat):Nat:=match j with|[]=>X|use::rest=>o1 rest (p+1) (if use then X|||(1<<<p) else X)
def jO (g y:aN)(j:Y Bool)(p X:Nat):Prop:=match j with|[]=>True|x::z=>if x then mG g y p X=true/\jO g y z (p+1) (X|||(1<<<p)) else jO g y z (p+1) X
lemma z1 (g w:aN)(j:Y Bool)(p X skip:Nat)(z:j.count false≤skip)(y:jO g w j p X):o1 j p X∈t7 g w j.length p skip X:=by
 induction j generalizing p X skip with
 |nil=>simp[o1,t7]
 |cons x u v=>
  cases x;{have t:skip≠0:=(by simp at z;omega);simp only[List.count_cons_self,eG] at z ⊢;simp only[o1,t7,dR,↓reduceIte,fR t];apply dq;apply v;{omega};{simpa[jO] using y}}
  . have h:mG g w p X=true/\
     jO g w u (p+1) (X|||(1<<<p)):=by
     simpa[jO] using y
    simp only[List.count_cons,beq_false,eG] at z ⊢;simp only[o1,t7,↓reduceIte,gl h.1];apply dC;apply v;{simpa using z};{exact h.2}
lemma pZ {m:Nat}{l:Y Nat}(h:∀i∈l,m.testBit i=false):m&&&rx l=0:=by apply dy;intro i;rw[f0,AZ];by_cases p:i∈l;{simp[p,h i p]};{simp[p]}
lemma xq {m:Nat}{l:Y Nat}{q:Nat}(x:q∈l)(y:m.testBit q=true)(z:∀i∈l,m.testBit i=true->i=q):m&&&rx l=1<<<q:=by apply dy;intro i;apply uS;rw[f0,AZ,AB];simp only[eA,e9];exact⟨λ⟨h₁,h₂⟩=>z i h₂ h₁,λe=>e.symm▸⟨y,x⟩⟩
lemma uk (g y:aN)(p:Nat)(z:Y Nat)(w:∀q∈z,(hV y p).testBit q=false)(v:∀q∈z,∀r∈z,pG g p q=true->pG g p r=true->q=r)(x:∀q∈z,pG g p q=true->∀r∈z,pG g q r=false):mG g y p (rx z)=true:=by have t:=pZ w;unfold mG;dsimp;rw[t];by_cases h:∃q∈z,pG g p q=true;{obtain⟨q,s,n⟩:=h;have m:=xq s n (λr i j=>v _ i _ s j n);have l:(1<<<q:Nat)&&&((1<<<q)-1)=0:=(by simp[Nat.shiftLeft_eq]);have k:(1<<<q:Nat).log2=q:=(by simp[Nat.shiftLeft_eq,Nat.log2_two_pow]);have u:=pZ (x q s n);simp[m,l,k,u]};{have zero:hV g p&&&rx z=0:=(by apply pZ;intro q s;apply tP;intro o;exact h ⟨q,s,o⟩);simp[zero]}
def tN:Nat->Y Bool->Y Nat
|_,[]=>[]
|p,b::z=>if b then p::tN (p+1) z else tN (p+1) z
lemma yZ (a b:Y Nat):rx (a++b)=rx a|||rx b:=by apply dy;intro i;apply uS;simp[AZ]
lemma w9 (p:Nat):rx [p]=1<<<p:=by simp[rx]
lemma oC (l:Y Nat)(p:Nat):rx (l++[p])=rx l|||(1<<<p):=by rw[yZ,w9]
lemma wr (j:Y Bool)(p:Nat)(z:Y Nat):o1 j p (rx z)=rx (z++tN p j):=by induction j generalizing p z with|nil=>simp[o1,tN];|cons b y x=>cases b;{simp[o1,tN,x]};{simp only[o1,tN,gJ,<- oC,x];rw[e8];rfl}
lemma rC (g w:aN)(j:Y Bool)(p:Nat)(z:Y Nat)(R:Nat->Prop)(x:∀q∈z,q<p/\R q)(y:∀q∈tN p j,R q)(s:∀r,R r->∀known:Y Nat,(∀q∈known,q<r/\R q)->mG g w r (rx known)=true):jO g w j p (rx z):=by induction j generalizing p z with|nil=>trivial;|cons b v o=>cases b;{change jO g w v (p+1) (rx z);apply o;{intro q u;obtain⟨m,t⟩:=x q u;exact⟨by omega,t⟩};{exact y}};{change mG g w p (rx z)=true/\ jO g w v (p+1) (rx z|||(1<<<p));have n:R p:=y p (by simp[tN]);refine⟨s p n z x,?_⟩;rw[<- oC];apply o;{intro q u;rcases f6.mp u with h|h;{obtain⟨k,l⟩:=x q h;exact⟨by omega,l⟩};{obtain rfl:=dT.mp h;exact⟨eU _,n⟩}};{exact λq u=>y q (by simp[tN,u])}}
lemma wl (g x:aN)(j:Y Bool)(v:Nat)(R:Nat->Prop)(y:j.count false≤v)(z:∀q∈tN 0 j,R q)(t:∀p,R p->∀prior:Y Nat,(∀q∈prior,q<p/\R q)->mG g x p (rx prior)=true):rx (tN 0 j)∈t7 g x j.length 0 v 0:=by have w:=rC g x j 0 [] R (by simp) z t;have u:=z1 g x j 0 (rx []) v y w;rw[wr] at u;simpa[rx] using u
lemma qz (p z:Nat)(f:Nat->Bool):tN p ((List.range' p z).map f)=(List.range' p z).filter f:=by induction z generalizing p with|zero=>rfl;|succ k y=>rw[List.range',fB,eM];by_cases h:f p=true<;>simp[tN,h,y]
lemma um (n u:Nat):((List.range n).map u.testBit).count false=hO n (iZ n^^^u):=by simp only[List.count_eq_countP,List.countP_map,hO];apply Qr;intro j x;have y:=Q4 x;have z:(iZ n).testBit j=true:=(by simp[iZ,Nat.shiftLeft_eq,y]);rw[f7,z,fL];change (u.testBit j==false)=true<->(!u.testBit j)=true;cases u.testBit j<;>decide
lemma yc {n u:Nat}(z:∀i,n≤ i->u.testBit i=false):rx (hW n u)=u:=by apply dy;intro i;apply uS;rw[AZ,e9,t6];constructor;{exact And.right};{intro h;by_cases y:i<n;{exact⟨y,h⟩};{rw[z i (eT y)] at h;contradiction}}
lemma tZ {g z:aN}{u t:Nat}(v:∀i,g.length≤ i->u.testBit i=false)(s:hO g.length (iZ g.length^^^u)≤t)(l:∀p,p<g.length->u.testBit p=true->∀x:Y Nat,(∀q∈x,q<p/\q<g.length/\u.testBit q=true)->mG g (pX g z) p (rx x)=true)(mO:tY g z u t=true):u∈xY g z t:=by let n:=g.length;let o:=(List.range n).map u.testBit;have y:tN 0 o=hW n u:=(by simp only[o,hW,List.range_eq_range'];exact qz 0 n u.testBit);have r:o.count false≤t:=(by exact (um n u).trans_le s);have w:∀q∈tN 0 o,q<n/\u.testBit q=true:=(by intro q k;rw[y] at k;exact t6.mp k);have h:=wl g (pX g z) o t (λq=>q<n/\u.testBit q=true) r w (λp j x m=>l p j.1 j.2 x m);have length:o.length=g.length:=(by simp[o,n]);rw[y,yc v,length] at h;exact Q8 ⟨h,mO⟩
lemma u4 {g z:aN}{p q:Nat}(x:∀j,g.length≤j->pG g q j=false)(y:pG g p q=true->∀a b,a<g.length->b<g.length->pG g p a=true->pG g q b=true->pG z a b=false/\a≠b):iH g z p q=false:=by
 by_cases w:pG g p q=true
 . have all :
    (hW g.length (hV g p)).all
     (λu=>(hV g q&&&(hV z u|||(1<<<u)))==0)=true:=by
    apply wR;intro a l;obtain⟨m,t⟩:=t6.mp l;apply gE.mpr;apply dy;intro b;simp only[f0,fj,AB];by_cases o:b<g.length;{by_cases v:pG g q b=true;{obtain⟨s,n⟩:=y w a b m o t v;have r:b≠a:=λe=>n e.symm;simp[show (hV z a).testBit b=false from s,r]};{have no:(hV g q).testBit b=false:=tP v;simp[no]}};{have no:(hV g q).testBit b=false:=x b (eT o);simp[no]}
   unfold iH;rw[w,all];rfl
 . have no:=tP w;simp[iH,no]
lemma qp {g z:aN}{p q:Nat}(y:p<g.length)(w:iH g z p q=false)(x:iH g z q p=false):(hV (pX g z) p).testBit q=false:=by unfold hV;rw[dB _ _ (by simp[pX,y])];simp[pX,AZ,w,x]
lemma lA {g z G Z:aN}(x:∀a b,pG g a b=true->pG G a b=true)(y:∀a b,pG z a b=true->pG Z a b=true){v r:Nat}(w:my G Z v r=true):my g z v r=true:=by have s:hV G r&&&(hV Z v|||(1<<<v))=0:=gE.mp w;apply gE.mpr;apply dy;intro u;simp only[f0,fj,eB];apply tP;intro q;obtain⟨left,right⟩:=vB q;have L:=x r u left;unfold pG at L;have R:((hV Z v).testBit u||(1<<<v).testBit u)=true:=(by apply dI.mpr;exact (dI.mp right).imp (y v u) id);have t:=Q2 ⟨L,R⟩;rw[<- fj,<- f0,s,eB] at t;contradiction
lemma pP (n z:Nat):(hW n z).Nodup:=(eN (n:=n)).filter _
lemma xU {g z G Z:aN}(zv:g.length=G.length)(y:∀a b,pG g a b=true->pG G a b=true)(s:∀a b,pG z a b=true->pG Z a b=true){u c:Nat}(o:tY G Z u c=true):tY g z u c=true:=by
 let n:=G.length;let b:=iZ n^^^u;let m:=hO n b;simp only[tY,eA,e9,zv] at o ⊢;refine⟨o.1,wR ?_⟩;intro v vb;have bv:=eh (uL o.2 v vb);let d:=hW n (hV g v&&&u);let D:=hW n (hV G v&&&u);let p:=(hW n (b&&&j6 n v)).filter (my g z v);let P:=(hW n (b&&&j6 n v)).filter (my G Z v)
 let x (g z:aN)(l:Y Nat):=
  (hW n (hV g v&&&b)).any λw=>
   l.all λj=> !my g z w j
 have r (V:Nat) :
  hW n (hV g v&&&V) ⊆
   hW n (hV G v&&&V):=by
  intro a Q;rw[t6,f0,eA] at Q ⊢;exact⟨Q.1,y v a Q.2.1,Q.2.2⟩
 have ds:d⊆D:=r u;have nd:d.Nodup:=pP _ _;have k:D.Nodup:=pP _ _;have f:P.Nodup:=(pP _ _).filter _;have t:P⊆p:=(by intro a Q;obtain⟨y2,ys⟩:=Q5 Q;exact Q8 ⟨y2,lA y s ys⟩);have xT:=f.length_le_of_subset t;have zs:=nd.length_le_of_subset ds
 have i :
  d.length+(if x g z d then 1 else 0) ≤
   D.length+(if x G Z D then 1 else 0):=by
  by_cases eq:d.length=D.length
  . have N:∀a∈D,a∈d:=by
     have yb:d.toFinset⊆D.toFinset:=λa h=>
      e7.mpr (ds (e7.mp h))
     have card:D.toFinset.card≤d.toFinset.card:=(by rw[d7 nd,d7 k,eq]);have yp:=d5 yb card;intro a Q;rw[<- e7,yp];exact e7.mpr Q
    by_cases q:x g z d=true
    . obtain⟨w,hw,zz⟩:=eC.mp q
      have y1:x G Z D=true:=wB ⟨w,r b hw,by
       apply wR;intro j hj;have no:=uL zz j (N j hj);cases e:my G Z w j;{rfl}
       . have:=lA y s e
         simp[this] at no⟩
      simp[eq,q,y1]
    . simp[eq,q]
  . have lt:d.length<D.length:=(by omega);split_ifs<;>omega
 change (D.length+(if x G Z D then 1 else 0)≤2+(c-m)+P.length) at bv;apply fq;change (d.length+(if x g z d then 1 else 0)≤2+(c-m)+p.length);omega
end G4.a9
namespace G4.a8
open Finset au
open G4.a9
structure aB {N:Nat}{D:au N}(S:D.aA)(n:Nat) where
 c:Fin n->Fin N
 K:∀q,c q∈D.c
 V:dV (D.T ∘ c)
namespace aB
variable {N n:Nat} {D:au N} {S:D.aA} (K:aB S n)
abbrev Q (_K:aB S n):=Fin n
def AU:O (Fin N):=Finset.univ.image K.c
lemma ww:K.AU⊆D.c:=by intro w z;obtain⟨q,_,rfl⟩:=Qb z;exact K.K q
lemma kz {v w:Fin N}(y:v∈K.AU)(z:w∈K.AU)(x:D.T v=D.T w):v=w:=by obtain⟨p,_,rfl⟩:=Qb y;obtain⟨q,_,rfl⟩:=Qb z;exact gK K.c (K.V x)
abbrev y (v w:K.Q):Prop:=S.p (K.c v) (K.c w)
def jF (v:K.Q):Y Nat:=((List.finRange n).filter λw=>decide (K.y v w)).map Fin.val
lemma zT (v w:K.Q):w.val∈K.jF v<->K.y v w:=by unfold jF;rw[fO];constructor;{rintro⟨c,z,e⟩;have h:=Q5 z;exact (gM e:c=w)▸eh h.2};{intro h;exact⟨w,Q8 ⟨by simp,fq h⟩,rfl⟩}
def sW:aN:=List.ofFn λv:K.Q=>rx (K.jF v)
lemma kK:K.sW.length=n:=by simp[sW]
lemma Bg (v w:K.Q):(hV K.sW v.val).testBit w.val=true<->K.y v w:=by unfold hV;rw[dB _ _ (by rw[K.kK];exact v.isLt)];simp only[sW,eu,AZ,e9];exact K.zT v w
lemma sG (v w:K.Q):K.y v w<->K.y w v:=⟨S.z,S.z⟩
lemma rX (v:K.Q):¬K.y v v:=S.os (K.K v)
def W:Nat:=rx (((List.finRange n).filter λw=>decide (¬S.iM (K.c w))).map Fin.val)
lemma D9 (u:K.Q):K.W.testBit u.val=true<->¬S.iM (K.c u):=by simp only[W,AZ,e9];rw[fO];constructor;{rintro⟨v,z,e⟩;exact (gM e:v=u)▸eh (Q5 z).2};{intro h;exact⟨u,Q8 ⟨by simp,fq h⟩,rfl⟩}
lemma kT:dV K.c:=λ_ _ eq=>K.V (gK D.T eq)
lemma kj (t:Nat)(y:Fin N->Prop)[DecidablePred y](s:∀v:K.Q,t.testBit v.val=true<->y (K.c v)):hO n t=(K.AU.filter y).card:=by
 let X:O (Fin n):=univ.filter λv=>y (K.c v);let z:=hW n t;have x:z.toFinset=X.image Fin.val:=(by ext w;rw[e7,gX];constructor;{intro o;obtain⟨m,p⟩:=t6.mp o;let v:Fin n:=⟨w,m⟩;exact⟨v,Q6 ⟨h8 _,(s v).mp p⟩,rfl⟩};{rintro⟨v,q,rfl⟩;exact t6.mpr ⟨v.isLt,(s v).mpr (vR q).2⟩});have u:X.image K.c=K.AU.filter y:=(by ext w;change w∈X.image K.c<->w∈(univ.image K.c).filter y;simp only[gX,ei,h8,true_and];constructor;{rintro⟨v,q,rfl⟩;exact⟨⟨v,rfl⟩,(vR q).2⟩};{rintro⟨⟨v,rfl⟩,h⟩;exact⟨v,Q6 ⟨h8 _,h⟩,rfl⟩});have r:z.Nodup:=(eN (n:=n)).filter _
 calc
  hO n t=z.length:=(kX _ _).symm
  _=z.toFinset.card:=(d7 r).symm
  _=(X.image Fin.val).card:=by rw[x]
  _=X.card:=h9 _ eo
  _=(X.image K.c).card:=(h9 _ K.kT).symm
  _=(K.AU.filter y).card:=by rw[u]
lemma ny (v:K.Q):((iZ n)^^^K.W).testBit v.val=true<->S.iM (K.c v):=by
 have z:(iZ n).testBit v.val=true:=(by simp[iZ,Nat.shiftLeft_eq,v.isLt]);rw[f7,z,fL]
 calc
  _<->¬K.W.testBit v.val=true:=by cases K.W.testBit v.val<;>decide
  _<->_:=by simp[K.D9]
lemma pC:hO n (iZ n^^^K.W)=(S.jB K.AU).card:=K.kj _ S.iM K.ny
lemma AJ {n j:Nat}(h:j<n):(iZ n).testBit j=true:=by simp[iZ,Nat.shiftLeft_eq,h]
lemma Fm (v w:K.Q):(hV (iO K.sW) v.val).testBit w.val=true<->¬K.y v w:=by have y:v.val<K.sW.length:=(by rw[K.kK];exact v.isLt);unfold hV;rw[dB _ _ (by simpa[iO] using y)];simp only[iO,eE];rw[f7,AJ (by rw[K.kK];exact w.isLt),fL];have z:=K.Bg v w;unfold hV at z;rw[dB _ _ y] at z;cases e:K.sW[v.val].testBit w.val<;>simp[e] at z ⊢;{exact z};{simp[z]}
lemma xd (v:K.Q)(w:Nat)(h:n≤w):(hV K.sW v.val).testBit w=false:=by unfold hV;rw[dB _ _ (by rw[K.kK];exact v.isLt)];simp only[sW,eu,AZ,de];intro z;obtain⟨y,_,u⟩:=wA z;have x:=y.isLt;rw[u] at x;omega
lemma nJ (v r:K.Q):my K.sW (iO K.sW) v.val r.val=true<->S.kg K.AU (K.c v) (K.c r):=by unfold my;rw[gE];constructor;{intro e q k m;obtain⟨w,_,rfl⟩:=Qb k;have p:=(K.Bg r w).mpr m;have s:=gK (λx:Nat=>x.testBit w.val) e;rw[f0,fj,p,fF,eB] at s;have u:=(dE.mp s).1;by_contra l;exact dS (u.symm.trans ((K.Fm v w).mpr l))};{intro y;apply dy;intro w;simp only[f0,fj,AB,eB];by_cases z:w<n;{let q:K.Q:=⟨w,z⟩;by_cases t:K.y r q;{have h:=y _ (mem_image_of_mem _ (h8 q)) t;have no:(hV (iO K.sW) v.val).testBit w=false:=tP (λj=>(K.Fm v q).mp j h);have o:w≠v.val:=(by intro e;have E:q=v:=gM e;rw[E] at h;exact K.rX v h);simp[no,o]};{have u:(hV K.sW r.val).testBit w=false:=tP (λh=>t ((K.Bg r q).mp h));simp[u]}};{simp[K.xd r w (eT z)]}}
lemma yB (l:Y Nat)(y:l.Nodup){n:Nat}(z:∀w∈l,w<n):hO n (rx l)=l.length:=by let p:=hW n (rx l);have v:∀w,w∈p<->w∈l:=(by intro w;change w∈hW n (rx l)<->w∈l;rw[t6,AZ,e9];exact⟨And.right,λh=>⟨z w h,h⟩⟩);have u:p.Nodup:=(eN (n:=n)).filter _;have x:p.length=l.length:=Nat.le_antisymm (u.length_le_of_subset λw h=>(v w).mp h) (y.length_le_of_subset λw h=>(v w).mpr h);exact (kX n (rx l)).symm.trans x
lemma A6 (v:K.Q):(hW n (hV K.sW v.val&&&K.W)).length=(S.kB K.AU (K.c v)).card:=by
 rw[kX]
 have e:=K.kj (hV K.sW v.val&&&K.W)
  (λw=>¬S.iM w/\S.p (K.c v) w) (λa=>by
   rw[f0,eA,K.Bg,K.D9]
   exact⟨λ⟨h₁,h₂⟩=>⟨h₂,h₁⟩,λ⟨h₁,h₂⟩=>⟨h₂,h₁⟩⟩)
 rw[e];simp[aA.kB,aA.uy,Finset.filter_filter]
lemma BS (v w:K.Q):(j6 n v.val).testBit w.val=true<->w≠v:=by have z:=AJ w.isLt;unfold j6;rw[f7,z,fL,AB];by_cases h:w=v;{simp[h]};{have y:w.val≠v.val:=λe=>h (gM e);simp[h,y]}
lemma xT (v:K.Q)(b:Nat)(x:∀w:K.Q,b.testBit w.val=true<->S.iM (K.c w)):((hW n (b&&&j6 n v.val)).filter (my K.sW (iO K.sW) v.val)).length=(S.mF K.AU (K.c v)).card:=by
 let y:=(hW n (b&&&j6 n v.val)).filter
  (my K.sW (iO K.sW) v.val)
 have r:y.Nodup:=((eN (n:=n)).filter _).filter _;have u:∀w∈y,w<n:=λw h=>(t6.mp (Q5 h).1).1;have t:=yB y r u;have z (w:K.Q):(rx y).testBit w.val=true<->(S.iM (K.c w)/\K.c w≠K.c v)/\S.kg K.AU (K.c v) (K.c w):=(by rw[AZ,e9,f4,t6,f0,eA,x,K.BS,K.nJ];have s:w≠v<->K.c w≠K.c v:=⟨λh e=>h (K.kT e),λh e=>h (gK K.c e)⟩;rw[s];exact⟨λ⟨⟨_,p⟩,d⟩=>⟨p,d⟩,λ⟨p,d⟩=>⟨⟨w.isLt,p⟩,d⟩⟩);change y.length=_;rw[<-t,K.kj _ (λw=>(S.iM w/\w≠K.c v)/\S.kg K.AU (K.c v) w) z];congr 1;ext w;simp only[aA.mF,aA.jB,ei,Finset.mem_erase];exact⟨λ⟨inBank,⟨isBranch,other⟩,dom⟩=>⟨⟨other,inBank,isBranch⟩,dom⟩,λ⟨⟨other,inBank,isBranch⟩,dom⟩=>⟨inBank,⟨isBranch,other⟩,dom⟩⟩
lemma AV {g:Nat}(f:S.bQ≤g):tY K.sW (iO K.sW) K.W g=true:=by
 classical
 let b:=iZ n^^^K.W;have t:hO n b=(S.jB K.AU).card:=K.pC;have x (w:K.Q):K.c w∈K.AU:=mem_image_of_mem _ (h8 w);have p:=S.m7 K.kz;simp only[tY,K.kK,eA,e9];refine⟨t.trans_le (p.trans f),wR ?_⟩;intro l hi;let v:K.Q:=⟨l,(t6.mp hi).1⟩;let yu:=hW n (hV K.sW v.val&&&K.W)
 let q:=((hW n (b&&&j6 n v.val)).filter
  (my K.sW (iO K.sW) v.val)).length
 let y:=(hW n (hV K.sW v.val&&&b)).any (λw=>
  yu.all λj=> !my K.sW (iO K.sW) w j)
 apply fq;change yu.length+(if y then 1 else 0)≤2+(g-hO n b)+q;have Z:=S.r5 K.ww K.kz (x v);have z (zs:y=true):S.jp K.AU (K.c v):=(by obtain⟨j,hj,V⟩:=eC.mp zs;obtain⟨Q,i⟩:=t6.mp hj;rw[f0,eA] at i;let w:K.Q:=⟨j,Q⟩;refine⟨K.c w,Q6 ⟨x w,(K.ny w).mp i.2⟩,(K.Bg v w).mp i.1,?_⟩;intro u d zv;obtain⟨d,k⟩:=vR d;obtain⟨d,s⟩:=vR d;obtain⟨a,_,rfl⟩:=Qb d;have c:a.val∈yu:=(by apply t6.mpr;refine⟨a.isLt,?_⟩;rw[f0,eA];exact⟨(K.Bg v a).mpr k,(K.D9 a).mpr s⟩);have m:=uL V a.val c;have r:=(K.nJ w a).mpr zv;change (!my K.sW (iO K.sW) w.val a.val)=true at m;simp[r] at m)
 have e:(if y then (1:Nat) else 0) ≤
  (if S.jp K.AU (K.c v) then 1 else 0):=by
  by_cases h:y=true;{simp[h,z h]};{simp[h]}
 have o:q=(S.mF K.AU (K.c v)).card:=K.xT v b K.ny;rw[t,K.A6 v,o];omega
lemma vQ (i:Nat)(x:n≤ i):K.W.testBit i=false:=by unfold W;rw[AZ,de];intro h;obtain⟨v,_,y⟩:=wA h;have z:=v.isLt;rw[y] at z;omega
lemma mm {v w r:K.Q}(q:¬S.iM (K.c v))(s:¬S.iM (K.c w))(p:¬S.iM (K.c r))(z:K.y v w)(y:K.y v r):w=r:=by obtain⟨_,u⟩:=S.yk (K.K v) q (K.K w) z;obtain⟨_,x⟩:=S.yk (K.K w) s (K.K v) (S.z z);obtain⟨_,t⟩:=S.yk (K.K r) p (K.K v) (S.z y);apply K.V;exact S.nM (K.K v) (K.K w) (K.K r) z y u x t
lemma sF {v w:K.Q}(r:¬S.iM (K.c v))(s:¬S.iM (K.c w))(z:K.y v w){a b:K.Q}(x:K.y v a)(y:K.y w b):K.y a b:=by obtain⟨_,t⟩:=S.yk (K.K v) r (K.K w) z;obtain⟨_,u⟩:=S.yk (K.K w) s (K.K v) (S.z z);exact S.pJ (K.K v) (K.K w) z t u (K.K a) (K.K b) x y
lemma x4 {g z:aN}(cN:g.length=n)(e:∀(v:K.Q) j,g.length≤j->pG g v.val j=false)(c:∀v w:K.Q,pG g v.val w.val=true->K.y v w)(y1:∀v w:K.Q,pG z v.val w.val=true->¬K.y v w){Q:Nat}(zs:S.bQ≤Q)(mO:tY g z K.W Q=true):K.W∈xY g z Q:=by
 apply tZ _ _ _ mO;{intro i h;rw[cN] at h;exact K.vQ i h};{rw[cN,K.pC];exact (S.m7 K.kz).trans zs}
 . intro p hp zv s l;let v:K.Q:=⟨p,cN▸hp⟩;have d:=(K.D9 v).mp zv;have y2 (q:Nat)(m:q∈s):q<n:=cN▸(l q m).2.1;let u (q:Nat)(m:q∈s):K.Q:=⟨q,y2 q m⟩;have t (q:Nat)(m:q∈s):¬S.iM (K.c (u q m)):=(K.D9 (u q m)).mp (l q m).2.2
   have o (a b:K.Q)(xa:¬S.iM (K.c a))
    (x0:¬S.iM (K.c b)):iH g z a.val b.val=false:=by
    apply u4 (e b);intro yz i j hi hj yy ys;let x:K.Q:=⟨i,cN▸hi⟩;let y:K.Q:=⟨j,cN▸hj⟩;have Z:=K.sF xa x0 (c a b yz) (c a x yy) (c b y ys);refine⟨tP (λzz=>y1 x y zz Z),?_⟩;intro eq;have f:y=x:=gM eq.symm;rw[f] at Z;exact K.rX x Z
   apply uk;{intro q m;exact qp hp (o v (u q m) d (t q m)) (o (u q m) v (t q m) d)};{intro q m r hr V yp;exact gK (λw:K.Q=>w.val) (K.mm d (t q m) (t r hr) (c v (u q m) V) (c v (u r hr) yp))};{intro q m V r hr;apply tP;intro yb;have eq:=K.mm (t q m) d (t r hr) ((K.sG v (u q m)).mp (c v (u q m) V)) (c (u q m) (u r hr) yb);have k:p=r:=gK (λw:K.Q=>w.val) eq;have cP:=(l r hr).1;omega}
end aB
end G4.a8
namespace Target
open G4.a8
open G4.a9 (aM aN iC oS hV r8
 pG xY pX xU iO)
open Finset
def jl:Nat:=16402689717
def wY (r c:Nat):Bool:=jl.testBit (6*r+c)
def Cs:Y Nat:=List.range 6
def AT:Y Nat:=List.range 6
def uJ:Y Nat:=List.range 12
def lY (m:aM)(r c:Nat):Bool:= !wY r c&&m.all (λ(p,q)=>c !=q&&(wY p c==wY r q))
def zU:Nat->Nat->aM->Y aM
|0,_,m=>[m]
|k+1,r,m=>zU k (r+1) m++AT.flatMap (λc=>if lY m r c then zU k (r+1) (m++[(r,c)]) else [])
def k:Y aM:=zU 6 0 []
def J (m:aM):Y Nat:=let z:=m.map (λ(i,j)=>(1<<< i)|||(1<<<(6+j)));let i6:=z.foldl (·|||·) 0;z++((uJ.filter (λr=> !i6.testBit r)).map (λr=>1<<<r))
def oH (m:aM)(i1:Bool):Y (Nat×Nat):=let z:=J m;Cs.flatMap (λr=>AT.filterMap (λc=>if wY r c==i1 then some (iC z r,iC z (6+c)) else none))
def ro (m:aM)(i1:Bool):aN:=oS (J m).length (oH m i1)
def lM (z:Nat):Y aM:=k.filter λm=> !(xY (ro m true) (ro m false) z).isEmpty
def sA (left right:Nat×Nat):Prop:=right.2≠left.2/\wY left.1 right.2=wY right.1 left.2
def zf (w y:Nat)(x z:aM):Prop:=(∀a∈z,w≤a.1/\a.1<w+y/\a.2<6/\wY a.1 a.2=false)/\z.Pairwise (λa b=>a.1<b.1/\sA a b)/\∀a∈x,∀b∈z,sA a b
lemma qL (s q:Nat)(x w:aM)(z:zf q s x w):x++w∈zU s q x:=by
 induction s generalizing q x w with
 |zero=>cases w with|nil=>simp[zU];|cons a r=>have i:=z.1 a (by simp);omega
 |succ s g=>
  rcases w with _|⟨y,r⟩;{rw[zU];apply dC;exact g (q+1) x [] (by simp[zf])}
  . have u:=z.1 y (by simp);have split:=Qw.mp z.2.1;by_cases t:y.1=q;{rw[zU];apply dq;apply eD.mpr;refine⟨y.2,vA u.2.2.1,?_⟩;have v:=λa m=>z.2.2 a m y (by simp);have k:lY x q y.2=true:=(by simp only[lY,eA];refine⟨by simpa[<- t] using u.2.2.2,?_⟩;apply wR;intro a m;obtain⟨d,V⟩:=v a m;simpa[eA,<- t] using And.intro d V);rw[gl k];have n:(q,y.2)=y:=(by exact gL t.symm rfl);rw[n];change (x++([y]++r))∈zU s (q+1) (x++[y]);rw[<- e8];apply g (q+1) (x++[y]) r;refine⟨?_,split.2,?_⟩;{intro b e;have h:=z.1 b (dz _ e);have p:=(split.1 b e).1;exact⟨by omega,by omega,h.2.2⟩};{intro a c b l;rcases f6.mp c with j|f;{exact z.2.2 a j b (dz _ l)};{obtain rfl:=dT.mp f;exact (split.1 b l).2}}};{rw[zU];apply dC;apply g (q+1) x (y::r);refine⟨?_,z.2⟩;intro b l;have h:=z.1 b l;have o:q+1≤b.1:=(by rcases tR l with rfl|Z;{omega};{have p:=(split.1 b Z).1;omega});exact⟨o,by omega,h.2.2⟩}
lemma Ad {z:aM}(y:zf 0 6 [] z):z∈k:=by simpa[k] using qL 6 0 [] z y
def Cv (m:aM)(q:Nat):Nat:=(uJ.find? (λx=>iC (J m) x==q)).getD 0
def sk (m:aM)(v w:Nat):Bool:=v==w||m.any λp=>(v==p.1&&w==6+p.2)||(w==p.1&&v==6+p.2)
def yF (m:aM):Bool:=(uJ.all λv=>decide (iC (J m) v<(J m).length)) && (uJ.all λv=>uJ.all λw=>(iC (J m) v==iC (J m) w)==sk m v w) && ((List.range (J m).length).all λq=>
 decide (Cv m q<12) &&
  (iC (J m) (Cv m q)==q))
set_option maxRecDepth 12000 in
lemma vE:k.all yF=true:=by decide +kernel
lemma r4 {m:aM}(z:m∈k):yF m=true:=uL vE m z
lemma oR {m:aM}(y:m∈k){v:Nat}(z:v<12):iC (J m) v<(J m).length:=by have h:=(vB (vB (r4 y)).1).1;exact eh (uL h v (vA z))
lemma yE {m:aM}(x:m∈k){v w:Nat}(y:v<12)(z:w<12):iC (J m) v=iC (J m) w<->v=w\/∃p∈m,(v=p.1/\w=6+p.2)\/(w=p.1/\v=6+p.2):=by
 have h₁:=(vB (vB (r4 x)).1).2;have h₂:=uL (uL h₁ v (vA y)) w (vA z);have h:=gE.mp h₂
 calc
  _<->((iC (J m) v==iC (J m) w)=true):=gE.symm
  _<->_:=by rw[h];simp[sk,Bool.and_eq_true]
lemma kN {m:aM}(y:m∈k){q:Nat}(z:q<(J m).length):Cv m q<12/\iC (J m) (Cv m q)=q:=by have h₁:=(vB (r4 y)).2;have h₂:=vB (uL h₁ q (vA z));exact⟨eh h₂.1,gE.mp h₂.2⟩
lemma so {m:aM}{i1:Bool}{a b:Nat}:(a,b)∈oH m i1<->∃r<6,∃c<6,wY r c=i1/\iC (J m) r=a/\iC (J m) (6+c)=b:=by unfold oH;rw[eD];constructor;{rintro⟨r,z,s⟩;obtain⟨c,w,v⟩:=dU.mp s;have t:=Q4 z;have q:=Q4 w;by_cases h:wY r c=i1;{have u:iC (J m) r=a/\iC (J m) (6+c)=b:=(by simpa[h] using v);exact⟨r,t,c,q,h,u.1,u.2⟩};{simp[h] at v}};{rintro⟨r,z,c,w,h,x,y⟩;refine⟨r,vA z,?_⟩;exact dU.mpr ⟨c,vA w,by simp[h,x,y]⟩}
lemma oG (m:aM)(i1:Bool):(ro m i1).length=(J m).length:=by simp[ro,oS]
lemma nI {m:aM}(w:m∈k){i1 i j}(u:i<(J m).length)(o:(J m).length≤j):(hV (ro m i1) i).testBit j=false:=by apply tP;intro v;obtain⟨⟨a,b⟩,t,y⟩:=(r8 (oH m i1) u).mp v;obtain⟨r,p,c,n,_,q,s⟩:=so.mp t;rcases y with⟨_,x⟩|⟨_,x⟩;{change b=j at x;have z:iC (J m) (6+c)<(J m).length:=oR w (by omega);rw[s,x] at z;omega};{change a=j at x;have z:iC (J m) r<(J m).length:=oR w (by omega);rw[q,x] at z;omega}
lemma pn {m:aM}(x:m∈k){i1 i j}(z:(hV (ro m i1) i).testBit j=true):i<(J m).length/\j<(J m).length:=by have y:i<(J m).length:=(by by_contra! h;unfold hV at z;have o:=dG (ro m i1) 0 (n:=i) (by simpa[oG] using h);rw[o,eB] at z;contradiction);refine⟨y,?_⟩;by_contra! hj;rw[nI x y hj] at z;contradiction
section aT
variable {α:Type}
def mA (left:Fin 6->α)(right:Fin 6->α)(r:Fin 6):Ga (Fin 6):=by
 classical
 exact if h:∃c,left r=right c then some (Classical.choose h) else none
private def entryFromEnds (left:Fin 6->α)(right:Fin 6->α)(r:Fin 6):Ga (Nat×Nat):=(mA left right r).map λc=>(r.val,c.val)
def Ep (left:Fin 6->α)(right:Fin 6->α):aM:=(List.finRange 6).filterMap (entryFromEnds left right)
lemma Ba {left:Fin 6->α}{right:Fin 6->α}{r c}(h:mA left right r=some c):left r=right c:=by
 unfold mA at h;split_ifs at h with has
 . have z:=Option.some.inj h;rw[<-z];exact dv has
lemma yY {left:Fin 6->α}{right:Fin 6->α}{r c}(y:dV right)(x:left r=right c):mA left right r=some c:=by have z:∃c',left r=right c':=⟨c,x⟩;unfold mA;rw[fY z];exact gK some (y ((dv z).symm.trans x))
lemma pz {left:Fin 6->α}{right:Fin 6->α}{r p}(h:entryFromEnds left right r=some p):∃c:Fin 6,p=(r.val,c.val)/\left r=right c:=by cases z:mA left right r with|none=>simp[entryFromEnds,z] at h;|some c=>have y:(r.val,c.val)=p:=(by simpa[entryFromEnds,z] using h);exact⟨c,y.symm,Ba z⟩
lemma w8 {left:Fin 6->α}{right:Fin 6->α}(y:dV right)(r:Fin 6)(c:Fin 6):(r.val,c.val)∈Ep left right<->left r=right c:=by constructor;{intro h;obtain⟨w,_,v⟩:=dU.mp h;obtain⟨s,z,u⟩:=pz v;have x:r=w:=gM (gK Prod.fst z);have t:c=s:=gM (gK Prod.snd z);simpa[x,t] using u};{intro h;apply dU.mpr;refine⟨r,by simp,?_⟩;simp[entryFromEnds,yY y h]}
lemma matching_ready {left:Fin 6->α}{right:Fin 6->α}(y:dV left)(zero:∀r c,left r=right c->wY r.val c.val=false)(x:∀r s c t,left r=right c->left s=right t->wY r.val t.val=wY s.val c.val):zf 0 6 [] (Ep left right):=by refine⟨?_,?_,by simp⟩;{intro p o;obtain⟨r,_,m⟩:=dU.mp o;obtain⟨c,rfl,u⟩:=pz m;exact⟨go _,by simp,c.isLt,zero _ _ u⟩};{unfold Ep;refine List.Pairwise.filterMap _ ?_ (List.pairwise_lt_finRange 6);intro r s z p o k q;obtain⟨c,rfl,u⟩:=pz o;obtain⟨t,rfl,v⟩:=pz q;refine⟨z,?_,x _ _ _ _ u v⟩;intro w;have l:t=c:=gM w;have n:=y (u.trans ((gK right l.symm).trans v.symm));exact (ne_of_lt z) n}
variable {N:Nat} {D:au N} (S:D.aA)
variable {left:Fin 6->Fin N} {right:Fin 6->Fin N}
variable (cM:∀r,left r∈D.c) (cL:∀c,right c∈D.c)
variable (cK:∀r c,S.p (left r) (right c)<->wY r.val c.val=true)
lemma yT:∀r r':Fin 6,r≠r'->∃c:Fin 6,wY r.val c.val≠wY r'.val c.val:=by decide +kernel
lemma z5:∀c c':Fin 6,c≠c'->∃r:Fin 6,wY r.val c.val≠wY r.val c'.val:=by decide +kernel
include cM cK in
lemma oO:dV (D.T ∘ left):=by
 intro r y z
 by_contra w
 obtain⟨c,x⟩:=yT r y w;apply x;apply f5.mpr;rw[<- cK r c,<- cK y c];exact S.DY (cM r) (cM y) z (right c)
include cL cK in
lemma oP:dV (D.T ∘ right):=by
 intro c y z
 by_contra v
 obtain⟨r,x⟩:=z5 c y v;apply x;apply f5.mpr;rw[<- cK r c,<- cK r y];have w:=S.DY (cL c) (cL y) z (left r)
 exact⟨λh=>S.z (w.mp (S.z h)),
  λh=>S.z (w.mpr (S.z h))⟩
include cM cL cK in
lemma yo (r:Fin 6)(c:Fin 6)(y:D.T (left r)=D.T (right c)):wY r.val c.val=false:=by apply e6.mpr;intro z;exact S.jo (cM r) (cL c) ((cK r c).mpr z) y
include cM cL cK in
lemma xi (r y:Fin 6)(c z:Fin 6)(w:D.T (left r)=D.T (right c))(x:D.T (left y)=D.T (right z)):wY r.val z.val=wY y.val c.val:=by
 apply f5.mpr;rw[<- cK r z,<- cK y c];have a:=S.DY (cM r) (cL c) w (right z);have b:=S.DY (cM y) (cL z) x (right c)
 exact⟨λh=>b.mpr (S.z (a.mp h)),
  λh=>a.mpr (S.z (b.mp h))⟩
include cM cL cK in
lemma Bl:zf 0 6 [] (Ep (D.T ∘ left) (D.T ∘ right)):=matching_ready (oO S cM cK) (yo S cM cL cK) (xi S cM cL cK)
include cL cK in
lemma wq (r:Fin 6)(c:Fin 6):(r.val,c.val)∈Ep (D.T ∘ left) (D.T ∘ right)<->D.T (left r)=D.T (right c):=w8 (oP S cL cK) r c
end aT
structure aD {N:Nat}{D:au N}(S:D.aA) where
 n:Fin 12->Fin N
 K:∀v,n v∈D.c
 V:∀(r:Fin 6)(c:Fin 6),
   S.p (n (gn 6 r)) (n (gG 6 c))<->wY r.val c.val=true
namespace aD
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
abbrev re (r:Fin 6):Fin N:=K.n (gn 6 r)
abbrev sC (c:Fin 6):Fin N:=K.n (gG 6 c)
def bi:aM:=Ep (D.T ∘ K.re) (D.T ∘ K.sC)
lemma matching_ready:zf 0 6 [] K.bi:=Bl S (λ_=>K.K _) (λ_=>K.K _) K.V
lemma qM (r:Fin 6)(c:Fin 6):(r.val,c.val)∈K.bi<->D.T (K.re r)=D.T (K.sC c):=wq S (λ_=>K.K _) K.V r c
lemma pU:dV (D.T ∘ K.re):=oO S (λ_=>K.K _) K.V
lemma pV:dV (D.T ∘ K.sC):=oP S (λ_=>K.K _) K.V
lemma AG:K.bi∈k:=Ad K.matching_ready
lemma qA (v:Fin 12)(z:v.val<6):v=gn 6 (⟨v.val,z⟩:Fin 6):=gM rfl
lemma r0 (v:Fin 12)(z:¬v.val<6):v=gG 6 (⟨v.val-6,by have:=v.isLt;omega⟩:Fin 6):=by apply gM;simp;omega
lemma qW (v w:Fin 12):D.T (K.n v)=D.T (K.n w)<->v=w\/∃p∈K.bi,(v.val=p.1/\w.val=6+p.2)\/(w.val=p.1/\v.val=6+p.2):=by constructor;{intro y;by_cases o:v.val<6<;>by_cases s:w.val<6;{left;rw[qA v o,qA w s] at y;apply gM;exact gK (λq:Fin 6=>q.val) (K.pU y)};{right;rw[qA v o,r0 w s] at y;have j:=w.isLt;have x:=(K.qM ⟨v.val,o⟩ ⟨w.val-6,by omega⟩).mpr y;exact⟨(v.val,w.val-6),x,E ⟨rfl,by omega⟩⟩};{right;rw[r0 v o,qA w s] at y;have i:=v.isLt;have x:=(K.qM ⟨w.val,s⟩ ⟨v.val-6,by omega⟩).mpr y.symm;exact⟨(w.val,v.val-6),x,L ⟨rfl,by omega⟩⟩};{left;rw[r0 v o,r0 w s] at y;have h:v.val-6=w.val-6:=gK Fin.val (K.pV y);exact gM (by omega)}};{rintro (rfl|⟨p,hp,hpair⟩);{rfl};{obtain⟨_,l,k,_⟩:=K.matching_ready.1 p hp;let r:Fin 6:=⟨p.1,by simpa using l⟩;let c:Fin 6:=⟨p.2,k⟩;have z:=(K.qM r c).mp hp;rcases hpair with⟨m,n⟩|⟨n,m⟩;{have t:v=gn 6 r:=gM m;have u:w=gG 6 c:=gM (by simpa[c,fQ] using n);simpa only [t,u] using z};{have t:w=gn 6 r:=gM n;have u:v=gG 6 c:=gM (by simpa[c,fQ] using m);simpa only [t,u] using z.symm}}}
lemma oN (v w:Fin 12):D.T (K.n v)=D.T (K.n w)<->iC (J K.bi) v.val=iC (J K.bi) w.val:=by rw[K.qW,yE K.AG v.isLt w.isLt];simp only[Fin.ext_iff]
abbrev Q:=Fin (J K.bi).length
def w (v:Fin 12):K.Q:=⟨iC (J K.bi) v.val,oR K.AG v.isLt⟩
def nn (q:K.Q):Fin 12:=⟨Cv K.bi q.val,(kN K.AG q.isLt).1⟩
lemma m6 (q:K.Q):K.w (K.nn q)=q:=gM (kN K.AG q.isLt).2
lemma r3 (v:Fin 12):D.T (K.n (K.nn (K.w v)))=D.T (K.n v):=by apply (K.oN _ _).mpr;exact gK Fin.val (K.m6 (K.w v))
def P:aB S (J K.bi).length where
 c q:=K.n (K.nn q)
 K q:=K.K (K.nn q)
 V:=by intro p q t;have z:=(K.oN _ _).mp t;have u:K.w (K.nn p)=K.w (K.nn q):=gM z;rwa[K.m6,K.m6] at u
lemma kk (v w:Fin 12):K.P.y (K.w v) (K.w w)<->S.p (K.n v) (K.n w):=by have first:=S.DY (K.P.K _) (K.K v) (K.r3 v) (K.P.c (K.w w));have z:=S.DY (K.P.K _) (K.K w) (K.r3 w) (K.n v);exact first.trans ⟨λh=>S.z (z.mp (S.z h)),λh=>S.z (z.mpr (S.z h))⟩
lemma wm (r:Fin 6)(c:Fin 6):(hV K.P.sW (K.w (gn 6 r)).val).testBit (K.w (gG 6 c)).val=wY r.val c.val:=by apply uS;rw[K.P.Bg];exact (K.kk _ _).trans (K.V r c)
lemma Es {i1:Bool}{v w:K.Q}(h:(hV (ro K.bi i1) v.val).testBit w.val=true):(hV K.P.sW v.val).testBit w.val=i1:=by obtain⟨e,l,t⟩:=(r8 (oH K.bi i1) v.isLt).mp h;rcases e with⟨a,b⟩;obtain⟨r,m,c,k,u,i,j⟩:=so.mp l;let o:Fin 6:=⟨r,m⟩;let n:Fin 6:=⟨c,k⟩;have q:(K.w (gn 6 o)).val=a:=i;have s:(K.w (gG 6 n)).val=b:=j;have z:=K.wm o n;rw[q,s] at z;have p:(hV K.P.sW a).testBit b=i1:=z.trans u;rcases t with⟨x,y⟩|⟨x,y⟩;{change a=v.val at x;change b=w.val at y;rwa[x,y] at p};{change b=v.val at x;change a=w.val at y;rw[x,y] at p;apply uS;rw[<- p,K.P.Bg,K.P.Bg];exact K.P.sG _ _}
lemma yh {u:Nat}(x:S.bQ≤u):K.P.W∈xY (ro K.bi true) (ro K.bi false) u:=by have q:=oG K.bi true;have y:∀a b,pG (ro K.bi true) a b=true->pG K.P.sW a b=true:=(by intro a b h;obtain⟨r,s⟩:=pn K.AG h;exact K.Es (v:=⟨a,r⟩) (w:=⟨b,s⟩) h);have z:∀a b,pG (ro K.bi false) a b=true->pG (iO K.P.sW) a b=true:=(by intro a b h;obtain⟨r,s⟩:=pn K.AG h;let v:K.Q:=⟨a,r⟩;let w:K.Q:=⟨b,s⟩;apply (K.P.Fm v w).mpr;intro p;have no:=K.Es (v:=v) (w:=w) h;have t:=(K.P.Bg v w).mpr p;rw[no] at t;contradiction);have mO:=xU (q.trans K.P.kK.symm) y z (K.P.AV x);apply K.P.x4 q _ _ _ x mO;{intro v j o;rw[q] at o;exact nI K.AG v.isLt o};{intro v w h;exact (K.P.Bg v w).mp (y _ _ h)};{intro v w h;exact (K.P.Fm v w).mp (z _ _ h)}
end aD
end Target
namespace Target
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open G4.a8
open G4.a9 (aM aN xY t7 pX tY)
structure aE where
 bi:aM
 cC:aN
 cD:aN
 cE:aN
 cF:Y Nat
def aE.check (re:aE):Bool:=decide (ro re.bi true=re.cC/\ ro re.bi false=re.cD/\ pX re.cC re.cD=re.cE/\ (t7 re.cC re.cE re.cC.length 0 6 0).filter (λu=>tY re.cC re.cD u 6)=re.cF)
def aE.cases (re:aE):Y (aM×Nat):=re.cF.map λu=>(re.bi,u)
lemma aE.mask_mem {N:Nat}{D:au N}{S:D.aA}(K:aD S)(w:S.bQ≤6){re:aE}(y:re.bi=K.bi)(r4:re.check=true):K.P.W∈re.cF:=by obtain⟨u,v,z,mO⟩:=eh (show decide _=true from r4);rw[y] at u v;have x:=K.yh w;unfold xY at x;rwa[u,v,z,mO] at x
def Fi:Y (aM×Y Nat):=[([GM,r,A],[449]),([GM,e,r],[449]),([M,r,A],[464]),([M,d,A],[402]),([M,e,r],[464]),([M,e,d],[404,148]),([M,e,(4,5)],[404]),([M,f,d,A],[134,6,34,130,136]),([F,(3,2),o],[58,50,52,176]),([F,GM,A],[450,480]),([F,GM,e],[450]),([F,f,A],[58,50,418,290,450]),([F,f,d,A],[134,6,50,34,194,130,136]),([F,GN,e],[450]),([F,GN,e,d],[138,34,194,130,132,136,208,144]),([F,M,A],[120,56,488,360,424,296,456,112,480,352]),([F,M,o],[44,120,56,232,104,168,200,224,448]),([F,M,d],[448]),([F,M,d,A],[212,84,148,20,196,68,136,112,48,208,144,96,192]),([F,M,e],[312,56,472,216,344,88,456,200]),([F,M,e,d],[82,68,216,88,152,24,200,72,176,48,208,80,160,192]),([F,M,f,A],[52,20,228,100,164,36,196,68,132,24,136,48,224,160]),([F,M,f,d],[6,140,12,20,132,224,160,192]),([F,M,f,d,A],[9,1,6,2,76,12,36,68,4,72,8,48,80,16,32,64]),([F,s,A],[58,56,424,296]),([F,s,o],[58,44,56,168]),([F,s,GM,A],[50,196,224,160]),([l,(3,2),o],[58,50,52]),([l,M,A],[184,56,424,296]),([l,M,o],[44,184,56,168]),([l,M,r,A],[196,112,208,144]),([l,M,e],[312,56,408,152]),([l,M,e,r],[82,200,176,208,80]),([l,s,A],[58,56,296]),([l,s,o],[58,44,56])]
def Fh (bi:aM):Y Nat:=(Fi.lookup bi).getD []
def E4 (bi:aM):aE:=let y:=ro bi true;let z:=ro bi false;⟨bi,y,z,pX y z,Fh bi⟩
def xM:Y aE:=k.map E4
lemma Ct:k=xM.map aE.bi:=by simp[xM,List.map_map,Qm,E4]
def E3 (bi:aM):Bool:=G4.a9.ui (G4.a9.CD (ro bi true) (ro bi false) 6) (Fh bi)
def Dn (z:Nat):Y aM:=(k.drop z).take 15
lemma Fv:(Dn 0).all E3=true:=by decide +kernel
lemma EU:(Dn 15).all E3=true:=by decide +kernel
lemma ET:(Dn 30).all E3=true:=by decide +kernel
lemma ES:(Dn 45).all E3=true:=by decide +kernel
lemma ER:(k.drop 60).all E3=true:=by decide +kernel
lemma Fw:k=Dn 0++Dn 15++Dn 30++Dn 45++k.drop 60:=by unfold Dn;rw[show k.drop 0=k from rfl,e8,e8,e8];rw[show k.drop 60=(k.drop 45).drop 15 by simp[List.drop_drop],dt];rw[show k.drop 45=(k.drop 30).drop 15 by simp[List.drop_drop],dt];rw[show k.drop 30=(k.drop 15).drop 15 by simp[List.drop_drop],dt];rw[dt]
lemma qD:k.all E3=true:=by rw[Fw];simp only[List.all_append,Qv,Fv,EU,ET,ES,ER]
lemma xK:xM.all aE.check=true:=by rw[xM,List.all_map];apply wR;intro bi y;have z:=uL qD bi y;simp only[E3,G4.a9.ym,G4.a9.CC] at z;simpa[E4,aE.check,xY] using z
def E7:Y (aM×Nat):=xM.flatMap aE.cases
lemma uo {N:Nat}{D:au N}{S:D.aA}(K:aD S)(v:S.bQ≤6):(K.bi,K.P.W)∈E7:=by have y:=K.AG;rw[Ct] at y;obtain⟨re,z,x⟩:=wA y;have w:=re.mask_mem K v x (uL xK re z);apply eD.mpr;refine⟨re,z,Q7 ?_⟩;exact⟨_,w,by rw[x]⟩
end Target
namespace G4.a8.au.aA
open Finset
variable {N:Nat} {D:au N} (S:D.aA)
def x (_:D.aA)(gate y z:Fin N):Prop:=D.bT gate=false/\z∈D.aW gate/\D.n {y} z=true/\∀other∈D.aW gate,other≠z->D.n {y} other=false
lemma Am {g v a b:Fin N}(w:S.x g v a)(y:S.x g v b):a=b:=by by_contra x;have z:=w.2.2.2 b y.2.1 (Ne.symm x);exact dS (z.symm.trans y.2.2.1)
lemma nu {g v a b:Fin N}(s:D.bT g=false)(u:a∈D.aW g)(r:b∈D.aW g)(y:a≠b)(z:D.n {v} a=true)(no:D.n {v} b=false):S.x g v a:=by refine⟨s,u,z,?_⟩;intro w x t;rw[CA u r y,eg,dD] at x;exact (x.resolve_left t)▸no
lemma zQ {v w:Fin N}(o:v∈D.c)(p:w∈D.c)(h:S.p v w):∃g a b,a≠b/\S.x g v a/\S.x g w b:=by obtain⟨g,y,_,_,a,u,b,x,z,q,s,r,t⟩:=S.yi o p h;exact⟨g,a,b,z,S.nu y u x z q r,S.nu y x u z.symm t s⟩
lemma uM {u g:Fin N}(v:u∈D.c)(z:D.v u g):S.x g u (D.T u):=by refine⟨z.2,D.xj z,S.qJ v,?_⟩;intro w t x;apply tP;intro y;exact D.lm z t x ((D.EA v z w).mp y)
lemma t3 {u v g:Fin N}(q:u∈D.c)(r:v∈D.c)(x:S.p u v)(y:D.v u g):∃parent,parent≠D.T u/\S.x g v parent:=by
 obtain⟨z,s,t⟩:=D.nS y;have zero:D.n {v} (D.T u)=false:=by apply tP;intro w;exact (S.ld q r w) x
 exact⟨z,t,S.nu y.2 s (D.xj y) t (S.oL q r x y s t) zero⟩
lemma qG {u v g:Fin N}(z:u∈D.c)(h:S.x g v (D.T u)):∀w,S.p u w->S.p v w:=S.yS z h.2.2.1
lemma ri {g v a:Fin N}(x:S.x g v a):g∈ic D.aW (S.U v):=by
 rcases x with⟨p,r,U,z⟩;have t:g∉D.c:=by intro t;simp[D.bV _ t] at r
 have o:∃b∈D.aW g,b≠a:=by
  have card:=D.V _ t
  obtain⟨b,u⟩:=hF.mp (show 0<((D.aW g).erase a).card by
   rw[hG r,card]
   decide)
  exact⟨b,gQ u,gR u⟩
 obtain⟨b,u,q⟩:=o;have s:g∉S.U v:=(by intro w;have y:=S.t.mp w;rw[D.S _ _ t,fR (by simp[p]),e9] at y;exact dS ((z b u q).symm.trans (y b u)));simp only[ic,ei,h8,true_and];exact⟨s,a,S.t.mpr U,r⟩
lemma Bp {v:Fin N}(t:v∈D.c)(z:O (Fin N))(y:∀w∈z,2≤D.R w)(x:O (Fin N))(u:∀g∈x,∃parent,S.x g v parent):x.card≤1+(S.U v∩z).card+(S.bQ-z.card):=by apply Nat.le_trans _ (S.kP t z y);apply dO;intro g r;obtain⟨p,s⟩:=u g r;exact S.ri s
end G4.a8.au.aA
namespace G4.ad
structure H where
 c:Nat
 n:Nat
 D:Nat
 K:Nat
 S:Nat
 N:Nat
deriving DecidableEq
abbrev I (a b:Nat):H:=⟨a,b,0,0,0,0⟩
abbrev B (a b c:Nat):H:=⟨a,b,c,0,0,0⟩
abbrev Z (a b d:Nat):H:=⟨a,b,0,d,0,0⟩
def pT (c:H):H:=⟨c.n,c.c,c.K,c.D,c.N,c.S⟩
def iz (v:Nat)(c:H):H:=if c.c.testBit v then c else pT c
def i4 (v:Nat)(c:H):Bool:=(c.c|||c.n).testBit v
def lS (a b:H):Ga H:=
 let r:H:=⟨a.c|||b.c,a.n|||b.n,a.D|||b.D,
  a.K|||b.K,a.S|||b.S,a.N|||b.N⟩
 if (r.c&&&r.n) !=0||(r.c&&&r.D) !=0||(r.n&&&r.K) !=0 ||
  (a.S !=0&&b.S !=0)||(a.N !=0&&b.N !=0)
 then none else some r
def ll {α:Type}:Y α->Y (α×Y α)
|[]=>[]
|h::t=>(h,t)::(ll t).map λ(x,z)=>(x,h::z)
def jN {α:Type}:Y α->Y (α×α×Y α)
|[]=>[]
|a::z=>(ll z).map (λ(b,j6)=>(a,b,j6)) ++ (jN z).map (λ(b,c,j6)=>(b,c,a::j6))
def next (v:Nat)(y:Y H):Y (Y H):=let i6:=y.filter (i4 v);let x:=y.filter (λc=> !i4 v c);(jN i6).filterMap λ(a,b,w)=>(lS (iz v a) (iz v b)).map λz=>z::(w++x)
def CZ (v:Nat):Y H->Nat
|[]=>0
|c::z=>(if i4 v c then 1 else 0)+CZ v z
lemma BB (v:Nat):∀cuts,CZ v cuts=(cuts.filter (i4 v)).length
|[]=>rfl
|c::z=>by simp only[CZ,eM,BB v z];cases i4 v c<;>simp[fQ]
def Ay (v:Nat):Y H->Y H×Y H
|[]=>([],[])
|c::z=>let r:=Ay v z;if i4 v c then (c::r.1,r.2) else (r.1,c::r.2)
lemma Ax (v:Nat):∀cuts,Ay v cuts=(cuts.filter (i4 v),cuts.filter (λc=> !i4 v c))
|[]=>rfl
|c::z=>by simp only[Ay,Ax v z,eM];cases i4 v c<;>rfl
lemma u (x v:Nat):beq (land x (shiftLeft 1 v)) 0= !x.testBit v:=by apply uS;rw[gC,ed];constructor;{intro h;have y:=gK (·.testBit v) h;change (x&&&(1<<<v)).testBit v=(0:Nat).testBit v at y;rw[f0,eB,eK,gq,Nat.testBit_two_pow_self,fG] at y;exact y};{intro h;change x&&&(1<<<v)=0;apply dy;intro k;rw[f0,eB,eK,gq,dK];by_cases z:v=k;{subst z;simp[h]};{simp[z]}}
def l6 (z:Nat)(c:H):H:=match beq (land c.c z) 0 with|true=>pT c|false=>c
lemma wZ (v:Nat)(c:H):l6 (shiftLeft 1 v) c=iz v c:=by unfold l6 iz;rw[u];cases c.c.testBit v<;>rfl
def zP (z:Nat):Y H->Y H×Y H
|[]=>([],[])
|c::y=>let r:=zP z y;match beq (land (lor c.c c.n) z) 0 with|true=>(r.1,c::r.2)|false=>(c::r.1,r.2)
lemma zh (v:Nat):∀cuts,zP (shiftLeft 1 v) cuts=Ay v cuts
|[]=>rfl
|c::z=>by unfold zP Ay i4;rw[u,zh v z];cases (c.c|||c.n).testBit v<;>rfl
def w6 (a b:H):Ga H:=let y:=lor a.c b.c;let z:=lor a.n b.n;match beq (land y z) 0 with|false=>none|true=>let w:=lor a.D b.D;match beq (land y w) 0 with|false=>none|true=>let x:=lor a.K b.K;match beq (land z x) 0 with|false=>none|true=>match beq a.S 0 with|false=>(match beq b.S 0 with|false=>none|true=>match beq a.N 0 with|false=>(match beq b.N 0 with|false=>none|true=>some ⟨y,z,w,x,lor a.S b.S,lor a.N b.N⟩)|true=>some ⟨y,z,w,x,lor a.S b.S,lor a.N b.N⟩)|true=>match beq a.N 0 with|false=>(match beq b.N 0 with|false=>none|true=>some ⟨y,z,w,x,lor a.S b.S,lor a.N b.N⟩)|true=>some ⟨y,z,w,x,lor a.S b.S,lor a.N b.N⟩
lemma BT (a b:H):w6 a b=lS a b:=by have y:∀x:Nat,beq x 0=(x==0):=λx=>uS (by simp[Nat.beq_eq]);have z:∀x:Nat,(x !=0)= !(x==0):=λx=>rfl;let v:=a.c|||b.c;let w:=a.n|||b.n;let t:=a.D|||b.D;let u:=a.K|||b.K;unfold w6 lS;dsimp only;change (match beq (v&&&w) 0 with|false=>none|true=>match beq (v&&&t) 0 with|false=>none|true=>match beq (w&&&u) 0 with|false=>none|true=>match beq a.S 0 with|false=>(match beq b.S 0 with|false=>none|true=>match beq a.N 0 with|false=>(match beq b.N 0 with|false=>none|true=>some _)|true=>some _)|true=>match beq a.N 0 with|false=>(match beq b.N 0 with|false=>none|true=>some _)|true=>some _)=_;rw[y,y,y,y,y,y,y,z,z,z,z,z,z,z];cases (v&&&w==0);{rfl};{cases (v&&&t==0);{rfl};{cases (w&&&u==0);{rfl};{cases (a.S==0)<;>cases (b.S==0)<;>cases (a.N==0)<;>cases (b.N==0)<;>rfl}}}
lemma q1 {α:Type}:∀{s:Y α}{x:α}{z:Y α},(x,z)∈ll s->∃v w,s=v++x::w/\z=v++w
|[],_,_,h=>by cases h
|h::t,x,z,r=>by simp only[ll,fA,fO] at r;rcases r with y|⟨⟨o,n⟩,u,y⟩;{cases y;exact⟨[],t,rfl,rfl⟩};{cases y;obtain⟨v,w,q,p⟩:=q1 u;exact⟨h::v,w,by simp[q],by simp[p]⟩}
lemma lJ {α:Type}:∀{q:Y α}{a b:α}{z:Y α},(a,b,z)∈jN q->∃u v w,q=u++a::(v++b::w)/\z=u++v++w
|[],_,_,_,h=>by cases h
|h::t,a,b,z,p=>by simp only[jN,f6,fO] at p;rcases p with⟨⟨n,o⟩,y,x⟩|⟨⟨m,n,o⟩,y,x⟩;{cases x;obtain⟨v,w,s,r⟩:=q1 y;exact⟨[],v,w,by simp[s],by simp[r]⟩};{cases x;obtain⟨u,v,w,s,r⟩:=lJ y;exact⟨h::u,v,w,by simp[s],by simp[r]⟩}
def ou (u:Nat)(s:H)(y:Y H):Y H->Y H->Y (Y H)->Y (Y H)
|[],_,x=>x
|b::t,z,x=>let v:=match w6 s (l6 u b) with|none=>x|some w=>(w::z.reverseAux (t++y))::x;ou u s y t (b::z) v
lemma mz (u:Nat)(s:H)(y:Y H):∀t z w x,x∈w->x∈ou u s y t z w
|[],_,_,_,v=>v
|b::t,z,w,x,v=>by unfold ou;dsimp only;apply mz;cases w6 s (l6 u b);{exact v};{exact dz _ v}
lemma qc (v:Nat)(u b:H)(y:Y H):∀left right z x w,w6 u (l6 v b)=some w->(w::((z.reverse++left)++right++y))∈ou v u y (left++b::right) z x
|[],right,z,x,w,t=>by simp only[f8,fc,ou,t];rw[e8,<- dX];exact mz v u y right (b::z) _ _ dQ
|c::s,right,z,x,w,t=>by simp only[eF,ou];simpa[ef,e8] using qc v u b y s right (c::z) _ w t
def w5 (w:Nat)(y:Y H):Y H->Y H->Y (Y H)->Y (Y H)
|[],_,x=>x
|a::as,z,x=>w5 w y as (a::z) (ou w (l6 w a) y as z x)
lemma rZ (v:Nat)(x:Y H):∀xs z w y,y∈w->y∈w5 v x xs z w
|[],_,_,_,u=>u
|a::as,z,w,y,u=>rZ v x as (a::z) _ y (mz v (l6 v a) x as z w y u)
lemma s0 (v:Nat)(a b:H)(y:Y H):∀p1 t u z x w,w6 (l6 v a) (l6 v b)=some w->(w::((z.reverse++p1)++t++u++y))∈w5 v y (p1++a::(t++b::u)) z x
|[],t,u,z,x,w,s=>by simp only[f8,fc,w5];apply rZ;have h:=qc v (l6 v a) b y t u z x w s;simpa[e8] using h
|c::r,t,u,z,x,w,s=>by simp only[eF,w5];simpa[ef,e8] using s0 v a b y r t u (c::z) _ w s
def CF (v:Nat)(z:Y H):Y (Y H):=let y:=shiftLeft 1 v;let p:=zP y z;w5 y p.2 p.1 [] []
lemma uW (v:Nat)(z:Y H){x:Y H}(s:x∈next v z):x∈CF v z:=by unfold next at s;simp only[dU,Option.map_eq_some_iff] at s;obtain⟨⟨a,b,q⟩,t,w,r,rfl⟩:=s;obtain⟨n,o,p,y,u⟩:=lJ t;unfold CF;dsimp only;rw[zh,Ax];dsimp only;rw[y,u];have h:=s0 (shiftLeft 1 v) a b (z.filter (λc=> !i4 v c)) n o p [] [] w (by rw[wZ,wZ,BT];exact r);simpa[e8] using h
def sy (y:Y Nat)(z:Y H)(v:Nat):Nat:=((z.filter (i4 v)).length-y.getD v 0)
lemma sZ {α:Type}(z y:Y α)(X:α):(X,z++y)∈ll (z++X::y):=by induction z with|nil=>simp[ll];|cons a x w=>rw[eF,eF,ll];apply dz;exact Q7 ⟨(X,x++y),w,rfl⟩
lemma rK {α:Type}(w z y:Y α)(a b:α):(a,b,w++z++y)∈jN (w++a::(z++b::y)):=by induction w with|nil=>apply dC;exact Q7 ⟨(b,z++y),sZ z y b,rfl⟩;|cons x v u=>rw[eF,eF,eF,jN];apply dq;exact Q7 ⟨(a,b,v++z++y),u,rfl⟩
def uV (a b:H):Bool:=match beq a.c b.c with|false=>blt a.c b.c|true=>match beq a.n b.n with|false=>blt a.n b.n|true=>match beq a.D b.D with|false=>blt a.D b.D|true=>ble a.K b.K
def insert (x:H):Y H->Y H
|[]=>[x]
|y::z=>match uV x y with|true=>x::y::z|false=>y::insert x z
def Db (y:Y H):Y H:=y.foldr (λc z=>let d:=pT c;insert (match uV c d with|true=>c|false=>d) z) []
structure aG (cap:Y Nat) where
 side:Nat->Nat->Bool->Bool
 c:∀gate v,side gate v false=true->side gate v true=false
 cV:∀(v:Nat)(gates:Y Nat),gates.Nodup ->
   (∀g∈gates,∃b,side g v b=true)->gates.length≤cap.getD v 0
structure aH {cap:Y Nat}(M:aG cap)(c:H)(g:Nat)(o:Bool):Prop where
 left:∀v,c.c.testBit v=true->M.side g v o=true
 right:∀v,c.n.testBit v=true->M.side g v (!o)=true
 D:∀v,c.D.testBit v=true->M.side g v o=false
 n:∀v,c.K.testBit v=true->M.side g v (!o)=false
def m9 (c:H):Prop:=c.S=0/\c.N=0
def rq {y:Y Nat}(M:aG y)(z:Y H):Prop:=∀c∈z,m9 c/\∃code:Nat×Bool,aH M c code.1 code.2
lemma noDouble {z:Y Nat}(M:aG z){g v:Nat}{o:Bool}(a:M.side g v o=true)(b:M.side g v (!o)=true):False:=by cases o;{exact dS ((M.c g v a).symm.trans b)};{exact dS ((M.c g v b).symm.trans a)}
lemma paintedFlip {z:Y Nat}{M:aG z}{g:Nat}{o:Bool}{c:H}(h:aH M c g o):aH M (pT c) g (!o):=by refine⟨h.right,?_,h.n,?_⟩;{simpa[pT] using h.left};{simpa[pT] using h.D}
lemma qI {x:Y Nat}{M:aG x}{g v:Nat}{o:Bool}{c:H}(h:aH M c g o)(ze:i4 v c=true):∃color:Bool,aH M (iz v c) g color/\M.side g v color=true:=by rw[i4,fj,f3] at ze;by_cases z:c.c.testBit v=true;{exact⟨o,by simpa[iz,z] using h,h.left _ z⟩};{have y:=ze.resolve_left z;exact⟨!o,by simpa[iz,z] using paintedFlip h,h.right _ y⟩}
lemma qv {c:H}(z:m9 c)(v:Nat):m9 (iz v c):=by rcases z with⟨a,b⟩;by_cases y:c.c.testBit v=true<;>simp[iz,y,m9,pT,a,b]
lemma noOverlap {p q:Nat}(z:∀v,p.testBit v=true->q.testBit v=true->False):p&&&q=0:=by
 apply dy;intro v;simp only[f0,eB];cases x:p.testBit v<;>cases y:q.testBit v<;>first
 | rfl
 | exact Qc (z v x y)
lemma paintedMerge {p:Y Nat}{M:aG p}{g:Nat}{o:Bool}{a b:H}(q:aH M a g o)(s:aH M b g o)(t:m9 a)(n:m9 b):∃r,lS a b=some r/\m9 r/\aH M r g o:=by
 let r:H:=⟨a.c|||b.c,a.n|||b.n,a.D|||b.D,
  a.K|||b.K,a.S|||b.S,a.N|||b.N⟩
 have all:aH M r g o:=(by constructor;{intro v h;simp only[r,fj,f3] at h;exact h.elim (q.left v) (s.left v)};{intro v h;simp only[r,fj,f3] at h;exact h.elim (q.right v) (s.right v)};{intro v h;simp only[r,fj,f3] at h;exact h.elim (q.D v) (s.D v)};{intro v h;simp only[r,fj,f3] at h;exact h.elim (q.n v) (s.n v)});have u:r.c&&&r.n=0:=noOverlap (λv x y=>noDouble M (all.left v x) (all.right v y));have w:r.c&&&r.D=0:=noOverlap (λv x y=>dS ((all.D v y).symm.trans (all.left v x)));have z:r.n&&&r.K=0:=noOverlap (λv x y=>dS ((all.n v y).symm.trans (all.right v x)));refine⟨r,?_,?_,all⟩;{change (if (r.c&&&r.n) !=0||(r.c&&&r.D) !=0||(r.n&&&r.K) !=0 || (a.S !=0&&b.S !=0)||(a.N !=0&&b.N !=0) then none else some r)=some r;simp[u,w,z,t.1,t.2]};{simp[r,m9,t.1,t.2,n.1,n.2]}
lemma Be {x a:H}{z:Y H}(h:x∈insert a z):x=a\/x∈z:=by
 induction z with
 |nil=>simpa[insert] using h
 |cons y q s=>
  unfold insert at h;cases r:uV a y<;>rw[r] at h
  . rcases tR h with v|w;{exact L (v▸dQ)}
    . rcases s w with t|u;{exact E t};{exact L (dz _ u)}
  . exact tR h
lemma oJ {p:Y Nat}{M:aG p}{z:Y H}(h:rq M z):rq M (Db z):=by induction z with|nil=>intro x n;cases n;|cons a v o=>{have u:rq M v:=λc t=>h c (dz _ t);intro c t;change c∈insert (match uV a (pT a) with|true=>a|false=>pT a) (Db v) at t;rcases Be t with q|r;{obtain⟨w,s,y⟩:=h a dQ;rw[q];cases uV a (pT a);{exact⟨⟨w.2,w.1⟩,⟨s.1, !s.2⟩,paintedFlip y⟩};{exact h a dQ}};{exact o u c r}}
lemma collision {α β:Type}[DecidableEq β](f:α->β)(l:Y α)(z:¬(l.map f).Nodup):∃v x y a b,l=v++a::(x++b::y)/\f a=f b:=by induction l with|nil=>exact Qc (z fz);|cons a t n=>by_cases p:f a∈t.map f;{obtain⟨b,r,q⟩:=wA p;obtain⟨x,y,w⟩:=Qx r;exact⟨[],x,y,a,b,by simp[w],q.symm⟩};{have u:¬List.Nodup (t.map f):=(by intro s;exact z (fg.mpr ⟨p,s⟩));obtain⟨v,x,y,b,c,w,q⟩:=n u;exact⟨a::v,x,y,b,c,by simp[w],q⟩}
lemma xG {zv:Y Nat}(M:aG zv){z:Y H}{v:Nat}(lM:rq M z)(y2:0<sy zv z v):∃child∈next v z,rq M child:=by
 classical
 let i6:=z.filter (i4 v);let y (c:H):Nat×Bool:=if h:c∈z then Classical.choose (lM c h).2 else (0,false);have r (c:H)(V:c∈z):aH M c (y c).1 (y c).2:=(by have X:=dv (lM c V).2;simpa[y,V] using X);have yp (c:H)(V:c∈i6):∃o,M.side (y c).1 v o=true:=(by have Z:=Q5 V;obtain⟨m,_,cC⟩:=qI (r c Z.1) Z.2;exact⟨m,cC⟩);let u:=i6.map (λc=>(y c).1)
 have n:¬u.Nodup:=by
  intro no
  have ys:=M.cV v u no (by
   intro g hg;obtain⟨c,V,rfl⟩:=wA hg
   exact yp c V)
  have hf:u.length=i6.length:=(by simp[u]);change 0< i6.length-zv.getD v 0 at y2;omega
 obtain⟨Q,N,i,a,b,x,zz⟩:=collision (λc=>(y c).1) i6 n;have ha:a∈i6:=(by simp[x]);have hb:b∈i6:=(by simp[x]);have k:=Q5 ha;have l:=Q5 hb;obtain⟨oa,pa,ta⟩:=qI (r a k.1) k.2;obtain⟨ob,pb,tb⟩:=qI (r b l.1) l.2;rw[<- zz] at pb tb;have m:oa=ob:=(by cases oa<;>cases ob;{rfl};{exact Qc (noDouble M (o:=false) ta tb)};{exact Qc (noDouble M (o:=true) ta tb)};{rfl});rw[<- m] at pb;obtain⟨yb,w,f,s⟩:=paintedMerge pa pb (qv (lM a k.1).1 v) (qv (lM b l.1).1 v);let q:=z.filter (λc=> !i4 v c);let t:=Q++N++i;refine⟨yb::(t++q),?_,?_⟩;{apply dU.mpr;refine⟨(a,b,t),?_,?_⟩;{change (a,b,t)∈jN i6;rw[x];exact rK Q N i a b};{change ((lS (iz v a) (iz v b)).map (λc=>c::(t++q)))= some (yb::(t++q));rw[w];rfl}}
 . intro c V;rcases tR V with rfl|y1;{exact⟨f,⟨(y a).1,oa⟩,s⟩}
   . apply lM;rcases f6.mp y1 with j|p
     . have d:c∈i6:=by
        change c∈(Q++N)++i at j;rw[x];rcases f6.mp j with cP|zs;{rcases f6.mp cP with first|e;{exact dC _ first};{exact dq _ (dz _ (dC _ e))}}
        . exact dq _ (dz _ (dq _ (dz _ zs)))
       exact (Q5 d).1
     . exact (Q5 p).1
open Finset
open G4.a9
open G4.a8
open au
def tS (n:Nat)(p:Nat->Bool):Nat:=rx ((List.range n).filter p)
lemma zg {n v:Nat}{p:Nat->Bool}:(tS n p).testBit v=true<->v<n/\p v=true:=by simp[tS,AZ]
def qB (z:aN)(a b:Nat):Bool:=(hV z a).testBit b
def r6 (z:aN)(u:Nat)(a b:Nat):Bool:=decide (a<b)&&(!u.testBit a&&(!u.testBit b&&qB z a b))
def xu (a b:Nat):H:=⟨1<<<a,1<<<b,0,0,0,0⟩
def mB (z:aN)(a b:Nat):Bool:=(a==b)||qB z a b
def xS (n:Nat)(x y:aN)(u a b:Nat):Bool:=(u.testBit b&&decide (b≠a)) || (List.range n).any (λz=>qB x a z&&mB y b z)
def w1 (n:Nat)(z:aN)(u a:Nat):Bool:=(List.range n).any λb=>u.testBit b&&qB z a b
def Cz (n:Nat)(z y:aN)(u a:Nat):H:=⟨1<<<a,tS n (qB z a),tS n (xS n z y u a),
   if w1 n z u a then tS n (mB y a) else 0,0,0⟩
def BP (n:Nat)(z y:aN)(u:Nat):Y H:=((List.range n).flatMap λa=>(List.range n).filterMap λb=>
 if r6 z u a b then some (xu a b) else none) ++
 ((List.range n).filterMap λa=>
  if u.testBit a then some (Cz n z y u a) else none)
lemma xO {n u:Nat}{y x:aN}{c:H}(w:c∈BP n y x u):(∃a b:Fin n,r6 y u a.val b.val=true/\c=xu a.val b.val)\/(∃a:Fin n,u.testBit a.val=true/\c=Cz n y x u a.val):=by rcases f6.mp w with t|s;{obtain⟨a,q,r⟩:=eD.mp t;obtain⟨b,o,z⟩:=dU.mp r;have v:a<n:=Q4 q;have p:b<n:=Q4 o;by_cases h:r6 y u a b=true;{exact E ⟨⟨a,v⟩,⟨b,p⟩,h,by simpa[h,eq_comm] using z⟩};{simp[h] at z}};{obtain⟨a,q,z⟩:=dU.mp s;have v:a<n:=Q4 q;by_cases h:u.testBit a=true;{exact L ⟨⟨a,v⟩,h,by simpa[h,eq_comm] using z⟩};{simp[h] at z}}
def jY (n u:Nat):Nat:=(List.range n).countP (λw=> !u.testBit w)
def jn (n:Nat)(x y:aN)(u v w:Nat):Bool:= !u.testBit w&&(List.range n).all (λz=> !qB x w z|| !mB y v z)
def xr (n z:Nat)(x y:aN)(u v:Nat):Nat:=if u.testBit v then 1 else 1+(z-jY n u)+(List.range n).countP (jn n x y u v)
def rL (n z:Nat)(x y:aN)(u:Nat):Y Nat:=(List.range n).map (xr n z x y u)
lemma zL {n v:Nat}(z:Nat)(x y:aN)(u:Nat)(h:v<n):(rL n z x y u).getD v 0=xr n z x y u v:=by rw[dB _ _ (by simpa[rL] using h)];simp[rL]
lemma qo (n:Nat)(p:Nat->Bool):(List.range n).countP p=((univ:O (Fin n)).filter (λv=>p v.val=true)).card:=by
 let z:=(List.range n).filter p;let y:=(univ:O (Fin n)).filter (λv=>p v.val=true)
 have t:z.toFinset=y.image Fin.val:=by
  ext j;rw[e7,gX];constructor
  . intro h;obtain⟨u,w⟩:j<n/\p j=true:=by simpa[z] using h
    exact⟨⟨j,u⟩,by simp[y,w],rfl⟩
  . rintro⟨j,h,rfl⟩;have k:p j.val=true:=(vR h).2;simp[z,j.isLt,k]
 have x:z.Nodup:=(eN (n:=n)).filter _
 calc
  (List.range n).countP p=z.length:=by simp[z,d6]
  _=z.toFinset.card:=(d7 x).symm
  _=(y.image Fin.val).card:=by rw[t]
  _=y.card:=h9 _ eo
section Actual
variable {N n:Nat} {D:au N} (S:D.aA)
def zc (D:au N)(g p:Fin N):Bool:=by
 classical
 exact decide (∃a∈D.aW g,a<p)
lemma l9 {g p q:Fin N}(v:p∈D.aW g)(w:q∈D.aW g)(x:p≠q):zc D g q= !zc D g p:=by
 classical
 unfold zc;rw[CA v w x];by_cases z:p<q;{have y:¬q<p:=not_lt_of_ge (le_of_lt z);simp[z,y]};{have reverse:q<p:=lt_of_le_of_ne (le_of_not_gt z) x.symm;simp[z,reverse]}
def Ae (z:Fin n->Fin N)(g v:Nat)(b:Bool):Bool:=by
 classical
 exact if hg:g<N then
  if hv:v<n then decide (∃p,S.x ⟨g,hg⟩ (z ⟨v,hv⟩) p/\zc D ⟨g,hg⟩ p=b) else false
 else false
lemma vK (z:Fin n->Fin N)(g:Fin N)(v:Fin n)(b:Bool):Ae S z g.val v.val b=true<->∃p,S.x g (z v) p/\zc D g p=b:=by simp[Ae,g.isLt,v.isLt]
lemma jw (w:Fin n->Fin N){g v:Nat}{b:Bool}(h:Ae S w g v b=true):g<N/\v<n:=by by_cases z:g<N;{by_cases y:v<n;{exact⟨z,y⟩};{simp[Ae,z,y] at h}};{simp[Ae,z] at h}
lemma nK (z:Fin n->Fin N)(g v:Nat)(h:Ae S z g v false=true):Ae S z g v true=false:=by obtain⟨r,s⟩:=jw S z h;let p:Fin N:=⟨g,r⟩;let q:Fin n:=⟨v,s⟩;obtain⟨a,u,x⟩:=(vK S z p q false).mp h;apply tP;intro t;obtain⟨b,w,y⟩:=(vK S z p q true).mp t;have e:=S.Am u w;rw[<- e,x] at y;contradiction
lemma rE {v u g p:Fin N}(t:v∈D.c)(y:D.v v u)(w:S.x g v p):g=u:=by have x:=(D.EA t y p).mp w.2.2.1;rcases D.Da (D.A5 v) p x with last|⟨next,z⟩;{rw[last] at w;exact D.uz y.1 w.2.1};{have r:=D.uz z.1 w.2.1;have s:=w.1;rw[r,z.2] at s;contradiction}
lemma yU (s:Fin n->Fin N)(bO:∀v,s v∈D.c)(d:dV (λv=>D.T (s v)))(jF:∀a:Fin n,∃b:Fin n,S.p (s a) (s b))(q t:aN)(u r:Nat)(c:∀a b:Fin n,qB q a.val b.val=true->S.p (s a) (s b))(V:∀a b:Fin n,qB t a.val b.val=true->¬S.p (s a) (s b))(x:∀a:Fin n,u.testBit a.val=true<->¬S.iM (s a))(k:S.bQ≤r)(v:Fin n)(l:O (Fin N))(i:∀g∈l,∃p,S.x g (s v) p):l.card≤(rL n r q t u).getD v.val 0:=by
 classical
 rw[zL _ _ _ _ v.isLt];by_cases m:u.testBit v.val=true;{obtain⟨w,xs⟩:=jF v;obtain⟨ex,xa⟩:=S.yk (bO v) ((x v).mp m) (bO w) xs;have yy:l⊆{ex}:=(by intro g hg;obtain⟨p,hp⟩:=i g hg;exact dD.mpr (rE S (bO v) xa hp));have zv:=dO yy;simpa[xr,m] using zv}
 . let e:=(univ:O (Fin n)).filter (λw=> !u.testBit w.val=true);let o (w:Fin n):=D.T (s w);let y:=e.image o;have h:y.card=jY n u:=(by rw[h9 e d];exact (qo n (λw=> !u.testBit w)).symm);have yp:∀w∈y,2≤D.R w:=(by intro w hw;obtain⟨j,hj,rfl⟩:=Qb hw;have Q:!u.testBit j.val=true:=(vR hj).2;have y1:S.iM (s j):=(by by_contra no;rw[(x j).mpr no] at Q;contradiction);exact y1);let Z:=(univ:O (Fin n)).filter (λw=>jn n q t u v.val w.val=true)
   have f:S.U (s v)∩y⊆Z.image o:=by
    intro w hw;obtain⟨j,hj,rfl⟩:=Qb (Q9 hw).2;have x0:=S.t.mp (Q9 hw).1;have kg (z:Fin n)(yb:qB q j.val z.val=true):(!mB t v.val z.val)=true:=(by cases Q:mB t v.val z.val;{rfl};exfalso;have on:=S.yS (bO j) x0 (s z) (c j z yb);rcases dI.mp Q with y2|zs;{have eq:v=z:=gM (gE.mp y2);exact S.os (bO z) (eq▸on)};{exact V v z zs on})
    exact gX.mpr ⟨j,Q6 ⟨h8 _,by
     unfold jn;rw[eA];refine⟨(vR hj).2,wR ?_⟩;intro z hz;let z':Fin n:=⟨z,Q4 hz⟩;by_cases ys:qB q j.val z=true;{exact dI.mpr (L (kg z' ys))}
     . simp[tP ys]⟩,rfl⟩
   have zz:(S.U (s v)∩y).card≤(List.range n).countP (jn n q t u v.val):=(by exact (dO f).trans ((card_image_le).trans ((qo n (jn n q t u v.val)).symm.le)));have yz:=S.Bp (bO v) y yp l i;have xp:S.bQ-y.card≤r-jY n u:=(by rw[h];exact Nat.sub_le_sub_right k _);simp only[xr,m,dR,gI];omega
end Actual
end G4.ad
namespace G4.ad
open Finset
open G4.a9
open G4.a8
open au
section Actual
variable {N n:Nat} {D:au N} (S:D.aA)
lemma nL (x:Fin n->Fin N)(l:Y Nat)(q:∀v:Fin n,∀z:O (Fin N),(∀g∈z,∃p,S.x g (x v) p)->z.card≤l.getD v.val 0)(v:Nat)(z:Y Nat)(u:z.Nodup)(s:∀g∈z,∃b,Ae S x g v b=true):z.length≤l.getD v 0:=by
 classical
 by_cases o:v<n
 . let j:Fin n:=⟨v,o⟩;have w (g:Nat)(m:g∈z):g<N:=(by obtain⟨b,e⟩:=s g m;exact (jw S x e).1);let y:=(univ:O (Fin N)).filter λg=>g.val∈z;have t:y.image Fin.val=z.toFinset:=(by ext k;rw[gX,e7];constructor;{rintro⟨g,m,rfl⟩;exact (vR m).2};{intro h;let g:Fin N:=⟨k,w k h⟩;exact⟨g,Q6 ⟨h8 _,h⟩,rfl⟩});have r:y.card=z.length:=(by rw[<- d7 u,<- t,h9 y eo])
   have i6:=q j y (by
    intro g m;obtain⟨b,i⟩:=s g.val (vR m).2;obtain⟨p,f,_⟩:=(vK S x g j b).mp i
    exact⟨p,f⟩)
   simpa[r,j] using i6
 . cases z with|nil=>exact go _;|cons g z=>obtain⟨b,i⟩:=s g dQ;exact (o (jw S x i).2).elim
def uU (y:Fin n->Fin N)(bO:∀v,y v∈D.c)(r:dV (λv=>D.T (y v)))(jF:∀a:Fin n,∃b:Fin n,S.p (y a) (y b))(s t:aN)(u z:Nat)(q:∀a b:Fin n,qB s a.val b.val=true->S.p (y a) (y b))(p:∀a b:Fin n,qB t a.val b.val=true->¬S.p (y a) (y b))(x:∀a:Fin n,u.testBit a.val=true<->¬S.iM (y a))
 (w:S.bQ≤z):aG (rL n z s t u) where
 side:=Ae S y
 c:=nK S y
 cV:=nL S y _
  (yU S y bO r jF s t u z q p x w)
lemma u5 {a v:Nat}(h:(1<<<a).testBit v=true):v=a:=by rw[AB] at h;exact eh h
lemma uH (s:Fin n->Fin N)(bO:∀v,s v∈D.c)(f:dV (λv=>D.T (s v)))(jF:∀a:Fin n,∃b:Fin n,S.p (s a) (s b))(l e:aN)(u h:Nat)(q:∀a b:Fin n,qB l a.val b.val=true->S.p (s a) (s b))(V:∀a b:Fin n,qB e a.val b.val=true->¬S.p (s a) (s b))(t:∀a:Fin n,u.testBit a.val=true<->¬S.iM (s a))(Q:S.bQ≤h):rq (uU S s bO f jF l e u h q V t Q) (BP n l e u):=by
 intro vh w0;rcases xO w0 with⟨a,b,ws,rfl⟩|⟨a,zv,rfl⟩;{have on:qB l a.val b.val=true:=(by simp only[r6,eA] at ws;exact ws.2.2.2);obtain⟨g,x,y,ne,hx,hy⟩:=S.zQ (bO a) (bO b) (q a b on);refine⟨⟨rfl,rfl⟩,⟨g.val,zc D g x⟩,⟨?_,?_,?_,?_⟩⟩;{intro v m;have k:v=a.val:=u5 m;subst v;exact (vK S s g a _).mpr ⟨x,hx,rfl⟩};{intro v m;have k:v=b.val:=u5 m;subst v;exact (vK S s g b _).mpr ⟨y,hy,l9 hx.2.1 hy.2.1 ne⟩};{intro v r;simp[xu] at r};{intro v r;simp[xu] at r}}
 . obtain⟨w,wa⟩:=jF a;obtain⟨g,yp⟩:=S.yk (bO a) ((t a).mp zv) (bO w) wa;let z:=D.T (s a);have wf:S.x g (s a) z:=S.uM (bO a) yp;refine⟨⟨rfl,rfl⟩,⟨g.val,zc D g z⟩,⟨?_,?_,?_,?_⟩⟩;{intro v m;have k:v=a.val:=u5 m;subst v;exact (vK S s g a _).mpr ⟨z,wf,rfl⟩};{intro v m;obtain⟨xa,yz⟩:=zg.mp m;let b:Fin n:=⟨v,xa⟩;obtain⟨p,wg,on⟩:=S.t3 (bO a) (bO b) (q a b yz) yp;exact (vK S s g b _).mpr ⟨p,on,l9 wf.2.1 on.2.1 wg.symm⟩}
   . intro v m;obtain⟨xa,o⟩:=zg.mp m;let b:Fin n:=⟨v,xa⟩;apply tP;intro vb;obtain⟨p,U,zs⟩:=(vK S s g b (zc D g z)).mp vb;have x0:p=z:=(by by_contra xs;have reverse:z≠p:=λk=>xs k.symm;have vc:=l9 wf.2.1 U.2.1 reverse;have y2:zc D g z= !zc D g z:=zs.symm.trans vc;cases v2:zc D g z<;>simp[v2] at y2);have xp:S.x g (s b) (D.T (s a)):=(by rw[x0] at U;exact U);unfold xS at o;rw[f3] at o;rcases o with xy|xy;{rw[eA] at xy;have yy:u.testBit b.val=true:=xy.1;have wi:b.val≠a.val:=eh xy.2;obtain⟨w',va⟩:=jF b;obtain⟨gb,wj⟩:=S.yk (bO b) ((t b).mp yy) (bO w') va;have v0:=(D.EA (bO b) wj (D.T (s a))).mp xp.2.2.1;have xv:=D.lO (D.A5 (s a)).1 v0;exact wi (gK Fin.val (f xv).symm)}
     . obtain⟨w,wv,collision⟩:=eC.mp xy;let c:Fin n:=⟨w,Q4 wv⟩;rw[eA] at collision;obtain⟨wo,xx⟩:=collision;have y1:=S.qG (bO a) xp (s c) (q a c wo);rcases dI.mp xx with k|yb;{have eq:b=c:=gM (gE.mp k);exact S.os (bO c) (eq▸y1)};{exact V b c yb y1}
   . intro v r;change (if w1 n l u a.val then tS n (mB e a.val) else 0).testBit v=true at r;by_cases d:w1 n l u a.val=true;{rw[gl d] at r;obtain⟨xa,vd⟩:=zg.mp r;let c:Fin n:=⟨v,xa⟩;obtain⟨j,vg,v1⟩:=eC.mp d;let b:Fin n:=⟨j,Q4 vg⟩;have ys:=q a b (vB v1).2;obtain⟨gb,i⟩:=S.yk (bO b) ((t b).mp (vB v1).1) (bO a) (S.z ys);have wp:=S.lX (bO a) (bO b) ys yp i;subst gb;have xv:=S.jo (bO a) (bO b) ys;apply tP;intro on;obtain⟨p,U,zs⟩:=(vK S s g c _).mp on;have Z:p≠z:=(by intro eq;rw[eq] at zs;cases val:zc D g z<;>simp[val] at zs);have wb:=U.2.1;rw[aA.uP (D:=D) yp i xv,eg,dD] at wb;have zz:=wb.resolve_left Z;have xz:D.n {s c} (D.T (s b))=true:=zz▸U.2.2.1;have wa:=S.yS (bO b) xz (s a) (S.z ys);rcases dI.mp vd with k|yb;{have eq:a=c:=gM (gE.mp k);exact S.os (bO c) (eq▸wa)};{exact V a c yb (S.z wa)}};{simp[d] at r}
end Actual
end G4.ad
namespace G4.a8.au.aA
open Finset
open scoped BigOperators
variable {N:Nat} {D:au N} (S:D.aA)
def za (x:Fin N):Nat:=∑ w∈S.U x,(D.R w-1)
def Dd (x:Fin N):Prop:=(ic D.aW (S.U x)).card=1+S.za x
lemma yt (A:O (Fin N))(i6:∀w∈A,1≤D.R w):(∑ g:Fin N,(D.aW g∩A).card)=(∑ w∈A,(D.R w-1))+A.card:=by rw[<- mZ D.aW A];change (∑ w∈A,D.R w)=_;rw[gT A,<- hD];exact sum_congr rfl λw z=>(e4 (i6 w z)).symm
def bJ (_shape:D.aA)(x:Fin N):Prop:=x∈D.c
lemma mV {x:Fin N}(z:S.bJ x):x∈D.c:=z
lemma sO {x:Fin N}(y:S.bJ x){w:Fin N}(v:w∈S.U x):1≤D.R w:=by have u:w≠S.output:=(by intro t;have z:=S.t.mp v;rw[t,S.c x (S.mV y)] at z;contradiction);exact S.cA w u
lemma m3 {A:O (Fin N)}{g:Fin N}(h:g∈ic D.aW A):g∉A/\∃p∈A,p∈D.aW g:=by simpa only [ic,ei,h8,true_and] using h
lemma oi {x g:Fin N}(o:S.bJ x)(t:S.Dd x)(e:g∈S.U x):(D.aW g∩S.U x).card≤1:=by
 classical
 by_cases b:g=x;{subst g;simp[D.bV _ (S.mV o)]};let A:=S.U x;let B:=ic D.aW A;let f (w:Fin N):=(D.aW w∩A).card;have r:x∈A:=S.t.mpr (by simp[D.K _ _ (S.mV o)]);have y (w:Fin N)(u:w∈A.erase x):1≤f w:=Qa (S.kh (S.mV o) w (gQ u) (gR u));have z (w:Fin N)(u:w∈B):1≤f w:=(by obtain⟨_,p,h,v⟩:=m3 (D:=D) u;exact Qa ⟨p,gY.mpr ⟨v,h⟩⟩);have j:Disjoint (A.erase x) B:=(by rw[dH];intro w c d;exact (m3 (D:=D) d).1 (gQ c));by_contra! failure;have q:A.card-1 < ∑ w∈A.erase x,f w:=(by have t7:=Finset.sum_lt_sum (s:=A.erase x) (f:=λ_=>1) (g:=f) y ⟨g,h7.mpr ⟨b,e⟩,failure⟩;simpa[hG r] using t7);have m:B.card≤∑ w∈B,f w:=(by simpa using ek (s:=B) (f:=λ_=>1) (g:=f) z);have k:=Finset.sum_le_sum_of_subset (f:=f) (gS (A.erase x∪B));rw[sum_union j] at k;have l:∑ w:Fin N,f w=S.za x+A.card:=yt A (λw u=>S.sO o u);have n:B.card=1+S.za x:=t;have i:0<A.card:=Qa ⟨x,r⟩;omega
lemma oF {g p:Fin N}(z:p∈D.aW g):g∉D.c:=by intro h;simp[D.bV _ h] at z
lemma uq {x g:Fin N}(v:S.bJ x)(t:S.Dd x)(z:g∉D.c)(w:g∈S.U x):D.bT g=true:=by by_contra! hop;have no:D.bT g=false:=tP hop;have all:D.aW g⊆S.U x:=(by have bP:=S.t.mp w;rw[D.S _ _ z] at bP;intro p u;exact S.t.mpr ((by simpa[no] using bP:∀q∈D.aW g,D.n {x} q=true) p u));have y:=S.oi v t w;rw[inter_eq_left.mpr all,D.V _ z] at y;omega
lemma zB {x g p:Fin N}(m:S.bJ x)(t:S.Dd x)(o:D.bT g=false)(z:p∈D.aW g)(U:p∈S.U x):S.x g x p:=by
 refine⟨o,z,S.t.mp U,?_⟩;intro q l u;apply tP;intro s;have v:=CA z l u.symm;have y:=oF z
 have n:D.n {x} g=true:=D.qi y ⟨p,z,S.t.mp U⟩ (by
  intro _;rw[v];intro w r;rcases eg.mp r with rfl|r;{exact S.t.mp U}
  . have k:w=q:=dD.mp r;subst w
    exact s)
 exact dS (o.symm.trans (S.uq m t y (S.t.mpr n)))
def oExc (D:au N)(T:O (Fin N))(w:Fin N):Nat:=D.R w-1-(if w∈T then 1 else 0)
lemma spEx (A T:O (Fin N))(x:∀w∈T,2≤D.R w):(∑ w∈A,(D.R w-1))=(A∩T).card+∑ w∈A,oExc D T w:=by have split (w:Fin N):(D.R w-1)=(if w∈T then 1 else 0)+oExc D T w:=(by by_cases z:w∈T;{have y:=x w z;simp only[oExc,z,gJ];omega};{simp[oExc,z]});simp_rw[split];rw[hD];simp
lemma oX {x:Fin N}(y:x∈D.c):(ic D.aW (S.U x)).card≤1+S.za x:=by have z:x∈S.U x:=S.t.mpr (by simp[D.K _ _ y]);exact ye D.aW (S.U x) z (S.kh y)
set_option maxHeartbeats 0 in lemma tK (T allowed:O (Fin N)){s:Nat}(q:S.bQ≤s)(m:∀w∈T,2≤D.R w){v:Fin N}(bO:v∈D.c)(y:S.U v∩T⊆allowed)(p:1+allowed.card+(s-T.card)≤(ic D.aW (S.U v)).card):S.Dd v/\allowed⊆S.U v/\∑ w∈S.U v,oExc D T w=s-T.card:=by have z:=spEx univ T m;rw[gV] at z;change S.bQ=_ at z;have u:S.za v=(S.U v∩T).card + ∑ w∈S.U v,oExc D T w:=spEx (S.U v) T m;have l:=gP (f:=oExc D T) (gS (S.U v));have o:=dO y;have r:=S.oX bO;have x:(S.U v∩T).card=allowed.card:=(by omega);have t:S.U v∩T=allowed:=d5 y x.ge;refine⟨by unfold Dd;omega,?_,by omega⟩;intro w n;rw[<- t] at n;exact (gY.mp n).1
lemma qZ (T X:O (Fin N)){cap:Nat}(q:T.card<cap)(r:S.bQ≤cap)(l:∀w∈T,2≤D.R w)(y:X.Nonempty)(x:∀v∈X,S.Dd v/\∑ w∈S.U v,oExc D T w=cap-T.card):∃p,2≤D.R p/\∀v∈X,p∈S.U v/\S.Dd v:=by obtain⟨a,m⟩:=y;have z:=spEx univ T l;rw[gV] at z;change S.bQ=_ at z;have s:∃p∈S.U a,0<oExc D T p:=(by by_contra! none;have zero:∑ w∈S.U a,oExc D T w=0:=sum_eq_zero λw n=>dk (none w n);have:=(x a m).2;omega);obtain⟨p,_,k⟩:=s;refine⟨p,by unfold oExc at k;omega,?_⟩;intro v o;refine⟨?_,(x v o).1⟩;by_contra u;have t:=gP (f:=oExc D T) (gS (insert p (S.U v)));rw[sum_insert u,(x v o).2] at t;omega
lemma qx (X:O (Fin N))(p:Fin N)(l:X.Nonempty)(bO:∀x∈X,S.bJ x)(yz:2≤D.R p)(d:∀x∈X,p∈S.U x/\S.Dd x):∃g h,g≠h/\(∃a,∀x∈X,S.x g x a)/\(∃a,∀x∈X,S.x h x a):=by
 classical
 obtain⟨r,u⟩:=l;let A:O (Fin N):=univ.filter λw=>∀x∈X,w∈S.U x;let B:=ic D.aW A;let f (w:Fin N):=(D.aW w∩A).card;have q {w:Fin N}(Q:w∈A)(x:Fin N)(V:x∈X):w∈S.U x:=(vR Q).2 x V;have y2:p∈A:=Q6 ⟨h8 _,λx V=>(d x V).1⟩
 have k (g:Fin N):f g≤1:=by
  by_contra! big;obtain⟨a,ha⟩:=hF.mp (show 0<f g by omega);have j6:0<((D.aW g∩A).erase a).card:=(by rw[hG ha];exact Nat.sub_pos_of_lt big);obtain⟨b,hb⟩:=hF.mp j6;have hA:=Q9 ha;have hB:=Q9 (gQ hb);have ys:=CA hA.1 hB.1 (gR hb).symm;have zs:=oF hA.1
  have xp:g∈S.U r:=S.t.mpr (D.qi zs
   ⟨a,hA.1,S.t.mp (q hA.2 r u)⟩ (by
    intro _;rw[ys];intro w Q;rcases eg.mp Q with rfl|Q;{exact S.t.mp (q hA.2 r u)}
    . have eq:w=b:=dD.mp Q;subst w
      exact S.t.mp (q hB.2 r u)))
  have n1:=S.oi (bO r u) (d r u).2 xp;have j:D.aW g∩A⊆D.aW g∩S.U r:=(by intro z hz;exact gY.mpr ⟨(Q9 hz).1,q (Q9 hz).2 r u⟩);exact (not_lt_of_ge ((dO j).trans n1)) big
 let t:=A.min' ⟨p,y2⟩;have e:t∈A:=A.min'_mem _;have zero:f t=0:=(by apply card_eq_zero.mpr;apply gU;intro w Q;have zv:=Q9 Q;have le:t≤w:=A.min'_le _ zv.2;exact (not_lt_of_ge le) (D.D zv.1));have xs:Disjoint (A.erase t) B:=(by rw[dH];intro w wa wb;exact (m3 (D:=D) wb).1 (gQ wa));have x0:=gS (A.erase t∪B)
 have Z:(∑ w∈A.erase t∪B,f w)=∑ w:Fin N,f w:=by
  apply sum_subset x0;intro w _ hn;by_cases yp:w∈A;{have eq:w=t:=(by by_contra o;exact hn (mem_union_left _ (h7.mpr ⟨o,yp⟩)));simpa[eq] using zero}
  . apply card_eq_zero.mpr;apply gU;intro v hv;have zz:=Q9 hv;apply hn
    exact mem_union_right _ (by
     simpa only [B,ic,ei,h8,true_and] using
      (show w∉A/\∃y∈A,y∈D.aW w from ⟨yp,v,zz.2,zz.1⟩))
 have upper:=ek (s:=A.erase t∪B) (f:=f) (g:=λ_=>1) (λw _=>k w);rw[Z,<- gT,card_union_of_disjoint xs,hG e] at upper;have yy:1≤∑ w∈A,(D.R w-1):=(by have xv:=single_le_sum (s:=A) (f:=λv=>D.R v-1) (λ_ _=>go _) y2;omega);have y1:=yt A (λw Q=>S.sO (bO r u) (q Q r u));change (∑ g:Fin N,f g)=_ at y1;have cC:0<A.card:=Qa ⟨p,y2⟩;have xx:2≤B.card:=(by omega);obtain⟨g,hg⟩:=hF.mp (show 0<B.card by omega);obtain⟨h,hh⟩:=hF.mp (show 0<(B.erase g).card by rw[hG hg];omega);have n (v:Fin N)(hv:v∈B):∃a,∀x∈X,S.x v x a:=(by obtain⟨xa,a,m,i⟩:=m3 (D:=D) hv;have c:=oF i;have yb:D.bT v=false:=(by apply tP;intro bT;apply xa;refine Q6 ⟨h8 _,?_⟩;intro x V;apply S.t.mpr;apply D.qi c ⟨a,i,S.t.mp (q m x V)⟩;intro cE;rw[bT] at cE;contradiction);exact⟨a,λx V=>S.zB (bO x V) (d x V).2 yb i (q m x V)⟩);exact⟨g,h,(gR hh).symm,n g hg,n h (gQ hh)⟩
end G4.a8.au.aA
namespace Target.a7
open G4 G4.a8 G4.ad G4.a9
abbrev aQ:=Nat×Nat
def CY (z:Y H):Y (Y H):=(jN z).flatMap λ(a,b,y)=>[b,ad.pT b].filterMap (λv=>(lS a v).map λw=>Db (w::y))
def BC:Nat->Y H->Y (Y H)
|0,b=>[b]
|n+1,b=>b::(CY b).flatMap (BC n)
def B8 (y:Y Nat)(b:Y H):Ga Nat:=((List.range y.length).filter λv=>sy y b v !=0).foldl (λz v=>
 match z with
 |none=>some v
 |some w=>if (ad.next v b).length<(ad.next w b).length then some v else z) none
def F9 (z:Y Nat)(b:Y H):Y Nat->Ga (Y (Y H)×Nat)->Y (Y H)
|[],none=>[b]
|[],some (w,_)=>w.map Db
|v::u,x=>if sy z b v=0 then F9 z b u x else match ad.next v b with|[]=>[]|h::t=>let y:=h::t;let l:=y.length;match x with|none=>F9 z b u (some (y,l))|some (_,s)=>if l<s then F9 z b u (some (y,l)) else F9 z b u x
def BY (z:Y Nat)(b:Y H):Y (Y H):=F9 z b (List.range z.length) none
def AL (z:Y Nat):Nat->Y (Y H)->Y (Y H)
|0,y=>y
|_+1,[]=>[]
|k+1,y=>let next:=(y.flatMap (BY z)).eraseDups;if next==y then y else AL z k next
def lz (z:Y Nat)(b:Y H):Y (Y H):=((AL z b.length [Db b]).flatMap λq=>BC q.length q).eraseDups
structure aI where
 K:Nat
 D:Nat
 n:Nat
 c:Nat
 S:Nat
 N:Nat
deriving DecidableEq
def aI.empty:aI:=⟨0,0,0,0,0,0⟩
def iP (c:aI)(v x:Nat):Bool:=(!c.K.testBit v||x.testBit 0)&&(!c.D.testBit v||x.testBit 1) && (!c.n.testBit v||x==1)&&(!c.c.testBit v||x==2) && (!c.S.testBit v||x !=1)&&(!c.N.testBit v||x !=2)
def iB (v:Nat):Y aI->Nat->Y (Y Nat)
|[],_=>[[]]
 | c::z,k=>(List.range 4).flatMap λx=>if iP c v x&&(x==0||k>0) then (iB v z (if x==0 then k else k-1)).map (x::·) else []
def i6:Y Nat->Nat
|[]=>0
|x::z=>(if x==0 then 0 else 1)+i6 z
def vM (y:Y aI):Y (Nat×Nat)->Y (Y (Y Nat))
|[]=>[[]]
|z::j6=>(iB z.1 y z.2).flatMap λc=>
  (vM y j6).map (c::·)
def yJ (y:Y (Nat×Nat))(z:Y (Y Nat)):Bool:=y.all λ(i,j)=>(z.getD j []).zip (z.getD i []) |>.all λ(a,b)=>a&&&b==a
def Eo (m:Nat)(z:Y (Y Nat)):Bool:=(List.range m).all λw=>z.any λsC=>sC.getD w 0 !=0
def wt (v:Y (Nat×Nat))(u:Y (Nat×Nat))(x:Y aI)(z:Nat):Y (Y (Y Nat)):=(List.range (z+1)).flatMap λy=>
   let t:=x++fm y aI.empty;(vM t v).filter (λw=>yJ u w&&Eo t.length w)
abbrev aO:=Y (Nat×Nat)
def Bf (n:Nat)(z:aO)(j:Nat):Nat:=j|||tS n (λv=>z.any λy=>y.1==v&&j.testBit y.2)
def pK (n:Nat)(arcs:aO)(c:H):aI:=⟨Bf n arcs c.c,Bf n arcs c.n,c.c,c.n,c.D,c.K⟩
def bM (n u:Nat):=6-jY n u
def iR (n u:Nat)(arcs:aO)(v:Nat):=(if u.testBit v then 1 else 2+bM n u)+arcs.countP (λz=>z.1==v)
def yu (z:Y aI)(v:Nat):=z.countP (λc=>(c.K|||c.D).testBit v)
def AS (z:Y (Y Nat))(j:Nat):aQ:=(tS z.length (λv=>((z.getD v []).getD j 0).testBit 0),tS z.length (λv=>((z.getD v []).getD j 0).testBit 1))
def BX (m:a9.aM)(z:Nat):Nat:=tS 36 λi=>z.testBit (a9.iC (J m) (i/6)) || z.testBit (a9.iC (J m) (6+(i % 6)))
def z6 (p:aQ):aQ:=(min p.1 p.2,max p.1 p.2)
def CR (x:aQ):Y aQ->Y aQ
|[]=>[x]
|y::z=>if x.1<y.1||(x.1==y.1&&x.2≤y.2) then x::y::z else y::CR x z
def zK (z:Y aQ):Y aQ:=z.foldr CR []
def phys (m:a9.aM)(z:Y (Y Nat)):Y aQ:=
 let w:=(z.head?.getD []).length
 zK ((List.range w).map λj=>
  let (a,b):=AS z j
  z6 (BX m a,BX m b))
def E6 (z:Y Nat):Nat:=z.countP (λx=>x==1||x==2)
def yx (n u:Nat)(y:aO)(z:Y (Y Nat))(v:Nat):Bool:= !u.testBit v&&decide (iR n u y v≤E6 (z.getD v []))
def zD (n u:Nat)(a:aO)(v s:Nat):Bool:=if s==n then decide (0<bM n u) else s==v||a.contains (v,s)
def FN (n u:Nat)(z:aO)(y:Y (Y Nat))(s:Nat):Y Nat:=(List.range n).filter λv=>yx n u z y v&&zD n u z v s
def E2 (x:Y Nat)(y:Y (Y Nat))(j:Nat):Bool:=[1,2].any λz=>x.all λv=>(y.getD v []).getD j 0==z
def EO (n u:Nat)(y:aO)(z:Y (Y Nat)):Bool:=let w:=(z.head?.getD []).length;(List.range (n+1)).all λs=>let x:=FN n u y z s;x.isEmpty||decide (∃i:Fin w,∃j:Fin w,i≠j/\ E2 x z i.val=true/\E2 x z j.val=true)
def Br (n u:Nat)(z:aO)(y:Y (Y Nat))(s:Nat):Y Nat:=(List.range n).filter λv=>(!u.testBit v &&
   decide (iR n u z v≤ i6 (y.getD v [])))&&zD n u z v s
def Bt (x:Y Nat)(z:Y (Y Nat))(j:Nat)(y:Bool):Bool:=x.all λv=>((z.getD v []).getD j 0).testBit (if y then 1 else 0)
def Di (n u:Nat)(y:aO)(z:Y (Y Nat)):Bool:=let w:=(z.head?.getD []).length;(List.range (n+1)).all λs=>let x:=Br n u y z s;x.isEmpty||decide (∃i:Fin w,∃a:Bool,∃j:Fin w,∃b:Bool,(i≠j\/a≠b)/\Bt x z i.val a=true/\Bt x z j.val b=true)
def ke (n:Nat):=(List.range n).map (λi=>2^i)
def nk (z:Y (Y Nat)):=(List.range (z.head?.getD []).length).map (AS z)
def xA (n:Nat)(z:Y (Nat×Nat)):=0::(ke n++(z.filter (λp=>(p.1&&&p.2) !=p.1&&(p.1&&&p.2) !=p.2)).map (λp=>p.1&&&p.2))
def qg (n:Nat)(z:Y (Nat×Nat)):=((z.flatMap (λp=>[p.1,p.2])).filter (λw=> !(xA n z).contains w)).dedup
lemma tm (k:Nat):(2^k)&&&(2^k-1)=0:=by apply dy;intro j;rw[f0,eB,dK,d8];by_cases z:k=j;{subst z;simp};{simp[z]}
lemma td:∀w:Nat,0<w->w&&&(w-1)=0->∃k,w=2^k:=by
 intro w;induction w using Nat.strongRecOn with
 | ind w o=>
  intro l y;by_cases n:w=1;{exact⟨0,n⟩}
  . have p:2≤w:=(by omega);by_cases q:w % 2=1
    . exfalso;have r:0<w/2:=by omega
      obtain⟨k,v⟩:∃k,(w/2).testBit k=true:=by
       by_contra z;push Not at z;have m:w/2=0:=dy λi=>by simpa using z i
       omega
      have t:w.testBit (k+1)=true:=(by rw[eO];exact v);have u:(w-1).testBit (k+1)=true:=(by rw[eO,show (w-1)/2=w/2 by omega];exact v);have:=gK (·.testBit (k+1)) y;rw[f0,t,u,eB] at this;cases this
    . have s:w=2*(w/2):=(by omega);have r:0<w/2:=(by omega);have x:(w/2)&&&(w/2-1)=0:=(by apply dy;intro j;have:=gK (·.testBit (j+1)) y;rw[f0,eO,eO,eB,show (w-1)/2=w/2-1 by omega] at this;rw[f0,eB];exact this);obtain⟨k,v⟩:=o (w/2) (by omega) r x;exact⟨k+1,by rw[fZ,Nat.mul_comm,<- v,<- s]⟩
def kY (w:Nat):Y Nat->Bool
|[]=>false
|x::z=>match beq x w with|true=>true|false=>kY w z
lemma ow (w:Nat):∀z,kY w z=true<->w∈z
|[]=>by simp[kY]
|x::z=>by
  unfold kY;rw[fA]
  cases v:beq x w with
  |true=>have:=Q0 v;subst this;simp
  |false=>
   have y:w≠x:=λh=>by subst h;rw[fU] at v;cases v
   simp[y,ow w z]
def i2 (z w:Nat):Bool:=match beq w 0 with|true=>true|false=>match blt w z with|false=>false|true=>beq (land w (sub w 1)) 0
lemma vl (z w:Nat):i2 z w=(beq w 0||(blt w z&&beq (w&&&(w-1)) 0)):=by unfold i2;change (match beq w 0 with|true=>true|false=>match blt w z with|false=>false|true=>beq (w&&&(w-1)) 0)=_;cases beq w 0<;>cases blt w z<;>rfl
lemma l0 (n w:Nat):i2 (1<<<n) w=true<->w=0\/w∈ke n:=by rw[vl];simp only[ke,fO,fk,f3,eA,gC,gD,eK,gq];constructor;{rintro (rfl|⟨hlt,hand⟩);{exact E rfl};{by_cases z:w=0;{exact E z};{obtain⟨k,rfl⟩:=td w (by omega) hand;have y:k<n:=(by by_contra x;have:=dF (show 1≤2 by decide) (eT x);omega);exact L ⟨k,y,rfl⟩}}};{rintro (rfl|⟨k,hk,rfl⟩);{exact E rfl};{exact L ⟨Nat.pow_lt_pow_right (by decide) hk,tm k⟩}}
def jy (z:Nat):Y (Nat×Nat)->Y Nat
|[]=>[]
|(a,b)::t=>let y:=land a b;match i2 z y with|true=>jy z t|false=>match beq y a with|true=>jy z t|false=>match beq y b with|true=>jy z t|false=>y::jy z t
lemma oD (z:Nat):∀(q:Y (Nat×Nat)) (w:Nat),w∈jy z q<->i2 z w=false/\w∈(q.filter (λp=>(p.1&&&p.2) !=p.1&&(p.1&&&p.2) !=p.2)).map (λp=>p.1&&&p.2)
|[],_=>by simp[jy]
|(a,b)::t,w=>by
  have x:jy z ((a,b)::t)=(if !i2 z (a&&&b)&& !beq (a&&&b) a&& !beq (a&&&b) b then (a&&&b)::jy z t else jy z t):=by
   conv_lhs=>{unfold jy;dsimp only}
   change (match i2 z (a&&&b) with|true=>jy z t|false=>match beq (a&&&b) a with|true=>jy z t|false=>match beq (a&&&b) b with|true=>jy z t|false=>(a&&&b)::jy z t)=_;cases i2 z (a&&&b)<;>cases beq (a&&&b) a<;>cases beq (a&&&b) b<;>rfl
  rw[x];have u:(!beq (a&&&b) a&& !beq (a&&&b) b)=(((a&&&b) !=a)&&((a&&&b) !=b)):=by apply uS;simp[e6,Nat.beq_eq]
  cases s:i2 z (a&&&b) with|true=>simp only[fD,Bool.false_and,dR,gI,oD z t w];simp only[eM];split;{simp only[fB,fA];constructor;{rintro⟨y,v⟩;exact⟨y,L v⟩};{rintro⟨y,rfl|v⟩;{rw[s] at y;cases y};{exact⟨y,v⟩}}};{rfl}|false=>{simp only[fo,fF,u];cases r:(((a&&&b) !=a)&&((a&&&b) !=b)) with|true=>simp only[eM,r,gJ,fB,fA,oD z t w];constructor;{rintro (rfl|⟨y,v⟩);{exact⟨s,E rfl⟩};{exact⟨y,L v⟩}};{rintro⟨y,rfl|v⟩;{exact E rfl};{exact L ⟨y,v⟩}}|false=>simp only[eM,r,dR,gI,oD z t w]}
def nY (z:Nat)(y:Y Nat)(w:Nat):Bool:=i2 z w||kY w y
lemma wT (n:Nat)(z:Y (Nat×Nat))(w:Nat):nY (1<<<n) (jy (1<<<n) z) w=true<->w∈xA n z:=by simp only[nY,f3,l0,ow,oD,xA,fA,f6];constructor;{rintro ((rfl|hms)|⟨_,hex⟩);{exact E rfl};{exact L (E hms)};{exact L (L hex)}};{rintro (rfl|hms|hex);{exact E (E rfl)};{exact E (L hms)};{cases y:i2 (1<<<n) w with|true=>exact E ((l0 n w).mp y);|false=>exact L ⟨rfl,hex⟩}}
def pR (x:Nat)(v:Y Nat):Y (Nat×Nat)->Y Nat->Y Nat
|[],y=>y
|(a,b)::t,y=>let z:=if nY x v a||kY a y then y else a::y;let w:=if nY x v b||kY b z then z else b::z;pR x v t w
lemma si (z:Nat)(q:Y Nat):∀(c:Y (Nat×Nat)) (y:Y Nat),y.Nodup->(pR z q c y).Nodup/\(∀w,w∈pR z q c y<->w∈y\/(∃p∈c,(w=p.1\/w=p.2)/\nY z q w=false))
|[],y,o=>⟨o,λw=>by simp[pR]⟩
|(a,b)::t,y,o=>by
  unfold pR;dsimp only
  have s:∀(x:Nat)(v:Y Nat),v.Nodup->(if nY z q x||kY x v then v else x::v).Nodup/\(∀w,w∈(if nY z q x||kY x v then v else x::v)<->w∈v\/(w=x/\nY z q w=false)):=by
   intro x v r;cases k:nY z q x<;>cases d:kY x v
   . simp only[fE,dR,gI,fg,fA];have i:x∉v:=λh=>by rw[(ow x v).mpr h] at d;cases d
     exact⟨⟨i,r⟩,λw=>⟨λh=>h.elim (λu=>L ⟨u,u▸k⟩) E,λh=>h.elim L (λ⟨u,_⟩=>E u)⟩⟩
   . simp only[Bool.or_true,gJ];have Z:x∈v:=(ow x v).mp d;exact⟨r,λw=>⟨E,λh=>h.elim id (λ⟨u,_⟩=>u▸Z)⟩⟩
   . simp only[fT,gJ];exact⟨r,λw=>⟨E,λh=>h.elim id (λ⟨u,hf⟩=>by rw[u,k] at hf;cases hf)⟩⟩
   . simp only[fT,gJ];exact⟨r,λw=>⟨E,λh=>h.elim id (λ⟨u,hf⟩=>by rw[u,k] at hf;cases hf)⟩⟩
  obtain⟨l,e⟩:=s a y o;obtain⟨m,f⟩:=s b _ l;obtain⟨n,g⟩:=si z q t _ m;refine⟨n,λw=>?_⟩;rw[g,f,e];constructor;{rintro (((hw|⟨u,hf⟩)|⟨u,hf⟩)|⟨p,hp,hpe,hf⟩);{exact E hw};{exact L ⟨(a,b),dQ,E u,hf⟩};{exact L ⟨(a,b),dQ,L u,hf⟩};{exact L ⟨p,dz _ hp,hpe,hf⟩}};{rintro (hw|⟨p,hp,hpe,hf⟩);{exact E (E (E hw))};{rcases tR hp with rfl|j;{rcases hpe with rfl|rfl;{exact E (E (L ⟨rfl,hf⟩))};{exact E (L ⟨rfl,hf⟩)}};{exact L ⟨p,j,hpe,hf⟩}}}
def ms7:Y Nat:=[1,2,4,8,16,32,64]
def ms8:Y Nat:=[1,2,4,8,16,32,64,128]
def ms9:Y Nat:=[1,2,4,8,16,32,64,128,256]
def FF:Y Nat:=[1,2,4,8,16,32,64,128,256,512]
def FE:Y Nat:=[1,2,4,8,16,32,64,128,256,512,1024]
def FD:Y Nat:=[1,2,4,8,16,32,64,128,256,512,1024,2048]
def hZ:Nat->Y Nat
|7=>ms7
|8=>ms8
|9=>ms9
|10=>FF
|11=>FE
|12=>FD
|n=>ke n
lemma mU:∀n,hZ n=ke n
|0=>rfl|1=>rfl|2=>rfl|3=>rfl|4=>rfl|5=>rfl|6=>rfl
|7=>rfl|8=>rfl|9=>rfl|10=>rfl|11=>rfl|12=>rfl|_+13=>rfl
lemma lh {n:Nat}{u:Y (Nat×Nat)}{x:Nat}(v:0<x)(w:x∈xA n u):x∈hZ n++jy (1<<<n) u:=by
 rw[mU,f6,oD];simp only[xA,fA,f6] at w;rcases w with rfl|z|y;{omega};{exact E z}
 . cases t:i2 (1<<<n) x with|true=>{rcases (l0 n x).mp t with rfl|z;{omega};{exact E z}}|false=>exact L ⟨rfl,y⟩
def vO (p:Nat×Nat):Bool:=p.1 !=0&&p.2 !=0&&(p.1&&&p.2)==0
def we (z w:Nat):Bool:=match blt w z with|false=>false|true=>let u:=land w (sub w 1);match beq u 0 with|true=>false|false=>beq (land u (sub u 1)) 0
lemma ki:∀{a b:Nat},a&&&b=0->a|||b=a+b:=by intro a;induction a using Nat.strong_induction_on with|_ a s=>intro b h;by_cases t:a=0;{subst t;simp};have v:a/2<a:=Nat.div_lt_self (e0 t) (by decide);have q:(a/2)&&&(b/2)=0:=(by apply dy;intro k;have r:=gK (·.testBit (k+1)) h;simpa[f0,Nat.testBit_div_two] using r);have w:=s (a/2) v q;have p:(a % 2)&&&(b % 2)=0:=(by have u:=gK (·.testBit 0) h;rw[f0,eB,eV,eV] at u;have y:a % 2=0\/a % 2=1:=d9 a;have z:b % 2=0\/b % 2=1:=d9 b;rcases y with y|y<;>rcases z with z|z<;>simp_all);have n:(a|||b)/2=a/2+b/2:=(by rw[<- w];apply dy;intro k;simp[Nat.testBit_div_two,Nat.testBit_or]);have o:(a|||b) % 2=a % 2+b % 2:=(by have u:(a|||b).testBit 0=(a.testBit 0||b.testBit 0):=fj a b 0;rw[eV,eV,eV] at u;have y:a % 2=0\/a % 2=1:=d9 a;have z:b % 2=0\/b % 2=1:=d9 b;have x:(a|||b) % 2=0\/(a|||b) % 2=1:=d9 (a|||b);rcases y with y|y<;>rcases z with z|z<;>rcases x with x|x<;>simp_all);omega
lemma ry {n i j:Nat}(f:i<n)(g:j<n)(q:i≠j):we (1<<<n) ((1<<< i)|||(1<<<j))=true:=by
 wlog hlt:i<j generalizing i j
 . have p:j< i:=(by omega);have x:((1<<< i)|||(1<<<j))=((1<<<j)|||(1<<< i)):=dy λk=>by simp[Nat.testBit_or,gg]
   rw[x];exact this g f q.symm p
 have s:(1<<< i)|||(1<<<j)=2^i+2^j:=by
  simp only[eK,gq];have y:2^i&&&2^j=0:=dy λk=>by rw[f0,dK,dK,eB];by_cases w:i=k<;>by_cases t:j=k<;>simp_all
  exact ki y
 have z:2^i+2^j<2^n:=by have w:2^i<2^j:=Nat.pow_lt_pow_right (by decide) hlt;have t:2^(j+1)≤2^n:=dF (by decide) (by omega);rw[fZ] at t;omega
 have l:(2^i+2^j)&&&(2^i+2^j-1)=2^j:=by
  have v:2^i+2^j-1=2^j+(2^i-1):=(by rw[fQ (2^i) (2^j),Nat.add_sub_assoc Nat.one_le_two_pow]);rw[v]
  have m:2^j&&&(2^i-1)=0:=dy λk=>by
   rw[f0,dK,d8,eB];by_cases w:j=k
   . subst w;have:¬(j< i):=by omega
     simp[this]
   . simp[w]
  have o:2^i&&&2^j=0:=dy λk=>by rw[f0,dK,dK,eB];by_cases w:i=k<;>by_cases t:j=k<;>simp_all
  rw[<- ki o,<- ki m];apply dy;intro k;rw[f0,fj,fj,dK,dK,d8];by_cases w:i=k<;>by_cases t:j=k<;>by_cases e:k< i<;>simp_all
 unfold we;rw[s];have u:blt (2^i+2^j) (1<<<n)=true:=(by rw[gD,eK,gq];exact z);rw[u];dsimp only;change (match beq ((2^i+2^j)&&&(2^i+2^j-1)) 0 with|true=>false|false=>beq (((2^i+2^j)&&&(2^i+2^j-1))&&&(((2^i+2^j)&&&(2^i+2^j-1))-1)) 0)=true;rw[l];have r:beq (2^j) 0=false:=tP λh=>by have:=Q0 h;have:=fh j;omega
 rw[r];exact Q3 (tm j)
def kG (w a:Nat):Y Nat->Bool
|[]=>false
|b::z=>match blt 0 b with|false=>kG w a z|true=>match blt b w with|false=>kG w a z|true=>match beq (lor a b) w with|true=>true|false=>kG w a z
lemma rf (w a:Nat):∀z,kG w a z=z.any (λb=>blt 0 b&&blt b w&&beq (a|||b) w)
|[]=>rfl
|b::z=>by unfold kG;rw[fH,rf w a z];change (match blt 0 b with|false=>_|true=>match blt b w with|false=>_|true=>match beq (a|||b) w with|true=>true|false=>_)=_;cases blt 0 b<;>cases blt b w<;>cases beq (a|||b) w<;>rfl
def iN (y w:Nat):Y Nat->Bool
|[]=>false
|a::z=>match blt 0 a with|false=>iN y w z|true=>match blt a w with|false=>iN y w z|true=>match beq (lor a w) w with|false=>iN y w z|true=>match i2 y (xor w a) with|true=>true|false=>match kG w a z with|true=>true|false=>iN y w z
lemma p6 (y w a:Nat)(z:Y Nat):iN y w (a::z)=(if blt 0 a&&blt a w&&beq (a|||w) w then i2 y (w^^^a)||z.any (λb=>blt 0 b&&blt b w&&beq (a|||b) w)||iN y w z else iN y w z):=by
 conv_lhs=>unfold iN
 rw[rf];change (match blt 0 a with|false=>iN y w z|true=>match blt a w with|false=>iN y w z|true=>match beq (a|||w) w with|false=>iN y w z|true=>match i2 y (w^^^a) with|true=>true|false=>match z.any (λb=>blt 0 b&&blt b w&&beq (a|||b) w) with|true=>true|false=>iN y w z)=_
 cases blt 0 a<;>cases blt a w<;>cases beq (a|||w) w <;>
  cases i2 y (w^^^a)<;>cases z.any (λb=>blt 0 b&&blt b w&&beq (a|||b) w)<;>rfl
lemma iQ {k j:Nat}(z:k≠j):(1<<<k).testBit j=false:=by rw[eK,gq,dK];exact decide_eq_false z
lemma p5 {n w a:Nat}{u:Y Nat}(i:a∈u)(s:0<a)(r:a<w)(p:a|||w=w){k:Nat}(h:k<n)(v:a|||(1<<<k)=w):iN (1<<<n) w u=true:=by
 induction u with
 |nil=>cases i
 |cons x m l=>
  rw[p6];rcases tR i with rfl|z
  . have f:(blt 0 a&&blt a w&&beq (a|||w) w)=true:=(by simp[Nat.blt_eq,s,r,p]);simp only[f,gJ,f3];left;left;have t:w^^^a=1<<<k:=(by have q:a.testBit k=false:=(by by_contra e;have o:a.testBit k=true:=Bool.eq_true_of_not_eq_false e;have g:a=w:=(by rw[<- v];apply dy;intro j;rw[fj];by_cases y:k=j;{subst y;simp[o]};{rw[iQ y,fK]});omega);apply dy;intro j;rw[<- v,f7,fj];by_cases y:k=j;{subst y;rw[q,fE,Bool.xor_false]};{rw[iQ y,fK,Bool.xor_self]});rw[t,l0];right;unfold ke;exact Q7 ⟨k,vA h,by rw[eK,gq]⟩
  . split;{simp only[f3];right;exact l z};{exact l z}
lemma lL {o w a b:Nat}:∀{p:Y Nat},a∈p->b∈p->a≠b->0<a->a<w->0<b->b<w->a|||b=w->iN o w p=true
|[],j,_,_,_,_,_,_,_=>by cases j
|x::h,j,g,r,v,t,y,u,z=>by
  rw[p6];have k:a|||w=w:=(by rw[<- z,<- fX,gA]);have m:b|||w=w:=(by rw[<- z,Nat.or_left_comm b a b,gA]);rcases tR j with rfl|q
  . rcases tR g with rfl|s;{exact absurd rfl r}
    . have n:(blt 0 a&&blt a w&&beq (a|||w) w)=true:=(by simp[Nat.blt_eq,v,t,k]);simp only[n,gJ,f3];left;right;exact wB ⟨b,s,by simp[Nat.blt_eq,y,u,z]⟩
  . rcases tR g with rfl|s
    . have n:(blt 0 b&&blt b w&&beq (b|||w) w)=true:=(by simp[Nat.blt_eq,y,u,m]);simp only[n,gJ,f3];left;right;have l:b|||a=w:=(by rw[<- z];exact dy λi=>by simp[Nat.testBit_or,gg]);exact wB ⟨a,q,by simp[Nat.blt_eq,v,t,l]⟩
    . split;{simp only[f3];right;exact lL q s r v t y u z};{exact lL q s r v t y u z}
def n2 (y:Nat)(z:Y Nat)(w:Nat):Bool:=we y w||iN y w z
lemma vX {n w a b:Nat}{y:Y Nat}(V:a∈hZ n++y)(Z:b∈hZ n++y)(s:a≠b)(t:0<a)(q:a<w)(u:0<b)(r:b<w)(z:a|||b=w):n2 (1<<<n) y w=true:=by
 unfold n2;rw[f3];rw[mU,f6] at V Z;have d:a|||w=w:=(by rw[<- z,<- fX,gA]);have f:b|||w=w:=(by rw[<- z,Nat.or_left_comm b a b,gA]);rcases V with v|l<;>rcases Z with x|m
 . unfold ke at v x;obtain⟨i,o,rfl⟩:=wA v;obtain⟨j,p,rfl⟩:=wA x;rw[fk] at o p;have g:i≠j:=λh=>s (by rw[h]);left;rw[<- z];have:=ry o p g;simpa[eK] using this
 . unfold ke at v;obtain⟨i,o,rfl⟩:=wA v;rw[fk] at o;have e:b|||(1<<< i)=w:=(by rw[<- z,eK,gq];exact dy λk=>by simp[Nat.testBit_or,gg]);right;exact p5 m u r f o e
 . unfold ke at x;obtain⟨j,p,rfl⟩:=wA x;rw[fk] at p;have c:a|||(1<<<j)=w:=(by rw[<- z,eK,gq]);right;exact p5 l t q d p c
 . right;exact lL l m s t q u r z
def BH:Nat->Nat->Y Nat
|0,w=>(List.range (add w 1)).filter (λa=>beq (lor a w) w)
|_+1,0=>[0]
|k+1,w+1=>let y:=BH k (Nat.div (add w 1) 2);let z:=y.map (mul 2);match beq (land (add w 1) 1) 0 with|true=>z|false=>z++y.map (λx=>add (mul 2 x) 1)
lemma Al (k w:Nat):BH (k+1) (w+1)=let y:=BH k ((w+1)/2);let z:=y.map (2*·)
 if (w+1).testBit 0 then z++y.map (λx=>2*x+1) else z:=by
 conv_lhs=>unfold BH;dsimp only
 rw[show (1:Nat)=shiftLeft 1 0 from rfl,G4.ad.u];cases (w+1).testBit 0<;>rfl
def Fp (w:Nat):Y Nat:=(BH 12 w).filter (λa=>blt 0 a&&blt a w)
def sR:Nat->Nat->Nat
|0,_=>0
|k+1,x=>match beq x 0 with|true=>0|false=>match beq (land x 1) 0 with|true=>sR k (shiftRight x 1)|false=>add 1 (sR k (shiftRight x 1))
lemma pD {a b w:Nat}(h:a|||b=w):(w^^^a)|||(b&&&a)=b:=by apply dy;intro i;have z:=gK (·.testBit i) h;rw[fj] at z;rw[fj,f7,f0,<- z];cases a.testBit i<;>cases b.testBit i<;>rfl
lemma vI (b a:Nat):(b&&&a)|||a=a:=by apply dy;intro i;rw[fj,f0];cases a.testBit i<;>cases b.testBit i<;>rfl
def iE (y:Nat)(z:Y Nat):Y Nat->Ga (Nat×Nat)->Ga Nat
|[],none=>none
|[],some (w,_)=>some w
|x::u,v=>match n2 y z x with|true=>iE y z u v|false=>let p:=sR 12 x;match v with|none=>iE y z u (some (x,p))|some (_,t)=>match blt p t with|true=>iE y z u (some (x,p))|false=>iE y z u v
lemma iT (y:Nat)(z:Y Nat):∀(u:Y Nat)(v:Ga (Nat×Nat)) (w:Nat),iE y z u v=some w->(∃s,v=some (w,s))\/w∈u
|[],none,_,h=>by cases h
|[],some (a,s),w,h=>by simp only[iE,Option.some.injEq] at h;subst h;exact E ⟨s,rfl⟩
|x::u,v,w,h=>by unfold iE at h;cases o:n2 y z x with|true=>rw[o] at h;exact (iT y z u v w h).elim E (λt=>L (dz _ t));|false=>{rw[o] at h;cases v with|none=>{rcases iT y z u (some (x,sR 12 x)) w h with⟨_,q⟩|t;{cases q;exact L dQ};{exact L (dz _ t)}}|some p=>dsimp only at h;cases r:blt (sR 12 x) p.2<;>rw[r] at h;{exact (iT y z u (some p) w h).elim E (λt=>L (dz _ t))};{rcases iT y z u (some (x,sR 12 x)) w h with⟨_,q⟩|t;{cases q;exact L dQ};{exact L (dz _ t)}}}
def m4 (y:Nat)(x z:Y Nat)(a b:Nat):Y Nat:=let k1:=if i2 y b||kY b x||kY b z then z else b::z;if i2 y a||kY a x||kY a k1 then k1 else a::k1
def q4 (_n w:Nat)(f:Nat->Bool):Nat->Bool
|0=>false
|i+1=>let m:=shiftLeft 1 i;match beq (land w m) 0 with|true=>q4 _n w f i|false=>match f m with|true=>true|false=>q4 _n w f i
lemma tn {n w:Nat}{f:Nat->Bool}:∀k i,i<k->w.testBit i=true->f (1<<< i)=true->q4 n w f k=true
|0,_,x,_,_=>by cases x
|k+1,i,x,z,v=>by unfold q4;dsimp only;rw[ad.u];by_cases u:i=k;{subst u;rw[z];change (match f (1<<< i) with|true=>true|false=>_)=true;rw[v]};{have y:=@tn n w f k i (by omega) z v;cases w.testBit k;{exact y};{cases f (shiftLeft 1 k)<;>[exact y;rfl]}}
def Bi (n x:Nat)(s:Y Nat)(y:Nat):Nat->Y Nat->Bool
|0,z=>ble z.length y
|u+1,z=>
  ble z.length y &&
   let v:=s++z
   if beq z.length y then
    z.all (n2 x v)
   else
    match iE x v z none with
    |none=>true
    |some w=>
     if beq (add z.length 1) y then
      q4 n w (λa=>
       let b:=xor w a
       blt 0 b&&blt b w&&Bi n x s y u (m4 x s z a b)) n ||
      v.any (λa=>
       blt 0 a&&blt a w&&beq (lor a w) w &&
       let t:=xor w a
       (BH 12 a).any λc=>
        let b:=lor t c
        blt 0 b&&blt b w&&Bi n x s y u (m4 x s z a b))
     else
      (Fp w).any λa=>
       let t:=xor w a
       (BH 12 a).any λc=>
        let b:=lor t c;blt a b&&blt b w&&Bi n x s y u (m4 x s z a b)
def n6 (n:Nat)(g z:a9.aN)(u:Nat):aO:=(List.range n).flatMap λv=>(List.range n).filterMap λw=>
   if v !=w&& !u.testBit v&&jn n g z u v w then some (v,w) else none
def Bq (z:aO):Bool:=z.all λ(v,w)=> !(z.contains (w,v))&&z.all (λ(x,y)=>x !=w||z.contains (v,y))
def Dp (m:a9.aM)(u:Nat):Y aO:=(n6 (J m).length (ro m true) (ro m false) u).sublists.filter Bq
end Target.a7
namespace ag
abbrev aQ:=Nat×Nat
inductive aU (history:Y Nat):Nat->Prop where
|zero:aU history 0
|prev {v}:v∈history -> aU history v
|join {a b}:aU history a -> aU history b -> aU history (a|||b)
|meet {a b}:aU history a -> aU history b -> aU history (a&&&b)
lemma aU.zeroAt {v:Y Nat}{w p:Nat}(g:aU v w)(empty:∀a∈v,a.testBit p=false):w.testBit p=false:=by induction g with|zero=>simp;|prev z=>exact empty _ z;|join _ _ x y=>simp[Nat.testBit_or,x,y];|meet _ _ x y=>simp[Nat.testBit_and,x,y]
lemma aU.monoAt {u:Y Nat}{w p n:Nat}(g:aU u w)(v:∀a∈u,a.testBit p=true->a.testBit n=true):w.testBit p=true->w.testBit n=true:=by induction g with|zero=>simp;|prev z=>exact v _ z;|join _ _ x y=>simp only[fj,f3];exact Or.imp x y;|meet _ _ x y=>simp only[f0,eA];exact And.imp x y
inductive aV:Y aQ->Y Nat->Prop where
|nil:aV [] []
|gate {old s a b u v}:aV old s -> aU s u -> aU s v ->
   aV ((a,b)::old) (((a|||u)&&&(b|||v))::s)
def qy (p n:Nat):Y aQ->Bool×Bool
|[]=>(false,true)
|(a,b)::z=>let (was,good):=qy p n z;let lM:=was||(a.testBit p&&b.testBit p);let CM:=(!a.testBit p||a.testBit n)&&(!b.testBit p||b.testBit n);(lM,good&&(!lM||CM))
lemma uB {V:Y aQ}{s:Y Nat}(g:aV V s)(p n:Nat):((qy p n V).1=false->∀w∈s,w.testBit p=false)/\((qy p n V).2=true->∀w∈s,w.testBit p=true->w.testBit n=true):=by
 induction g with
 |nil=>simp
 | @gate old h a b u v g lu rv i=>
  rcases e:qy p n old with⟨m,l⟩;simp only[e] at i;let z:=(a|||u)&&&(b|||v);have zero (r:m=false) (no:(a.testBit p&&b.testBit p)=false):z.testBit p=false:=by have x:=lu.zeroAt (i.1 r);have y:=rv.zeroAt (i.1 r);simpa[z,f0,fj,x,y] using no
  have d (hg:l=true) (j:a.testBit p=true->a.testBit n=true)
   (k:b.testBit p=true->b.testBit n=true) :
   z.testBit p=true->z.testBit n=true:=by
   have x:=lu.monoAt (i.2 hg);have y:=rv.monoAt (i.2 hg);simp only[z,f0,fj,eA,f3];exact And.imp (Or.imp j x) (Or.imp k y)
  simp only[qy,e];constructor;{intro t w hw;have f:m=false/\(a.testBit p&&b.testBit p)=false:=(by simpa using t);rcases tR hw with rfl|q;{exact zero f.1 f.2};{exact i.1 f.1 _ q}};{intro Q w hw;simp only[eA] at Q;have o:l=true:=Q.1;rcases tR hw with rfl|q;{by_cases Z:(m||(a.testBit p&&b.testBit p))=true;{have c:=Q.2;simp only[Z,fD,fE,eA] at c;apply d o;{cases aa:a.testBit p<;>simp_all};{cases bb:b.testBit p<;>simp_all}};{have f:m=false/\(a.testBit p&&b.testBit p)=false:=(by simpa using Z);intro on;have N:=zero f.1 f.2;change z.testBit p=true at on;rw[N] at on;contradiction}};{exact i.2 o _ q}}
end ag
namespace aj
open G4.a8
open Target ag Finset
def j (f:Nat->Bool):Nat->Nat
|0=>0
|n+1=>j f n|||(if f n then 2^n else 0)
lemma sU (f:Nat->Bool)(n i:Nat):(j f n).testBit i=(decide (i<n)&&f i):=by induction n with|zero=>simp[j];|succ n x=>{rw[j,fj,x];rcases Nat.lt_trichotomy i n with h|h|h;{have y:i<n+1:=(by omega);have z:n≠i:=(by omega);cases f n<;>simp[h,y,z]};{subst i;cases f n<;>simp};{have y:¬i<n+1:=(by omega);have w:¬i<n:=(by omega);have z:n≠i:=(by omega);cases f n<;>simp[y,w,z]}}
def q (f:Fin 6->Fin 6->Bool):Nat:=j (λk=>f ⟨k/6 % 6,gH _ (by decide)⟩ ⟨k % 6,gH _ (by decide)⟩) 36
lemma w2 (f g:Fin 6->Fin 6->Bool):q (λr c=>f r c||g r c)=q f|||q g:=by apply dy;intro i;simp only[q,fj,sU];cases decide (i<36)<;>simp
lemma B7 (f g:Fin 6->Fin 6->Bool):q (λr c=>f r c&&g r c)=q f&&&q g:=by apply dy;intro i;simp only[q,f0,sU];cases decide (i<36)<;>simp
lemma wI:q (λ_ _=>false)=0:=by decide +kernel
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
def hI (w:Fin N):Nat:=q (λr c=>D.n {K.re r,K.sC c} w)
def raw (w:Fin N):Nat:=q (λr c=>D.n {K.re r} w||D.n {K.sC c} w)
lemma n3 (w:Fin N):raw K w|||hI K w=hI K w:=by rw[raw,hI,<-w2];congr 1;funext r c;have a:D.n {K.re r} w=true->D.n {K.re r,K.sC c} w=true:=D.Cb (by simp) w;have b:D.n {K.sC c} w=true->D.n {K.re r,K.sC c} w=true:=D.Cb (by simp) w;cases h:D.n {K.re r} w<;>cases j:D.n {K.sC c} w<;>simp_all
lemma vZ {w:Fin N}(z:w∈D.c):raw K w=hI K w:=by unfold raw hI;congr 1;funext r c;simp[D.K _ _ z]
lemma y0:raw K S.output=0:=by unfold raw;convert wI using 2;funext r c;simp[S.c _ (K.K _)]
lemma rU:hI K S.output=16402689717:=by have z:(λr c=>D.n {K.re r,K.sC c} S.output)=(λr c=>wY r.val c.val):=(by funext r c;exact f5.mpr (K.V r c));rw[hI,z];decide +kernel
def Ah (w:Fin N):Fin N×Fin N:=if h:w∉D.c then let z:=Finset.card_eq_two.mp (D.V w h);(z.choose,z.choose_spec.choose) else (w,w)
lemma og {w:Fin N}(z:w∉D.c):D.aW w={(Ah (D:=D) w).1,(Ah (D:=D) w).2}:=by simpa[Ah,z] using ((Finset.card_eq_two.mp (D.V w z)).choose_spec.choose_spec).2
def i9 (w:Fin N):Fin N×Fin N:=let p:=Ah (D:=D) w;if raw K p.1≤raw K p.2 then p else (p.2,p.1)
lemma i0 {w:Fin N}(z:w∉D.c):D.aW w={(i9 K w).1,(i9 K w).2}:=by by_cases h:raw K (Ah (D:=D) w).1≤raw K (Ah (D:=D) w).2;{simpa[i9,h] using og (D:=D) z};{simpa[i9,h,eW] using og (D:=D) z}
lemma zH (w:Fin N):raw K (i9 K w).1≤raw K (i9 K w).2:=by by_cases h:raw K (Ah (D:=D) w).1≤raw K (Ah (D:=D) w).2;{simp[i9,h]};{simpa[i9,h] using le_of_not_ge h}
def kW (w:Fin N):aQ:=(raw K (i9 K w).1,raw K (i9 K w).2)
lemma y4 {w:Fin N}(z:w∉D.c)(P:O (Fin N)):D.n P w=if D.bT w then D.n P (i9 K w).1||D.n P (i9 K w).2 else D.n P (i9 K w).1&&D.n P (i9 K w).2:=by rw[D.S P w z,i0 K z];cases D.bT w<;>simp
lemma jQ {w:Fin N}(y:w∉D.c):hI K w=if D.bT w then hI K (i9 K w).1|||hI K (i9 K w).2 else hI K (i9 K w).1&&&hI K (i9 K w).2:=by cases z:D.bT w;{change hI K w=hI K _&&&hI K _;simp only[hI,<-B7];apply gK q;funext r c;simpa only [z,dR,gI] using y4 K y {K.re r,K.sC c}};{change hI K w=hI K _|||hI K _;simp only[hI,<-w2];apply gK q;funext r c;simpa only [z,gJ] using y4 K y {K.re r,K.sC c}}
lemma B4 {w:Fin N}(z:w∉D.c)(bT:D.bT w=true):raw K w=raw K (i9 K w).1|||raw K (i9 K w).2:=by simp only[raw,<-w2];congr 1;funext r c;simp only[y4 K z,bT,gJ];ac_rfl
end aj
namespace ao
open G4.a8
open Finset
open scoped BigOperators
variable {N:Nat} {D:au N} (S:D.aA)
def oExc (D:au N)(T:O (Fin N))(w:Fin N):Nat:=D.R w-1-(if w∈T then 1 else 0)
lemma spEx (A T:O (Fin N))(x:∀w∈T,2≤D.R w):(∑ w∈A,(D.R w-1))=(A∩T).card+∑ w∈A,oExc D T w:=by have split (w:Fin N):(D.R w-1)=(if w∈T then 1 else 0)+oExc D T w:=(by by_cases z:w∈T;{have y:=x w z;simp only[oExc,z,gJ];omega};{simp[oExc,z]});simp_rw[split];rw[hD];simp
lemma wd (T:O (Fin N)){y:Nat}(e:S.bQ≤T.card+y)(t:∀w∈T,2≤D.R w){x:Fin N}(V:x∈D.c)(J:O (Fin N))(r:∀w∈J,w∈(S.U x).erase x/\2≤(D.aW w∩S.U x).card):(ic D.aW (S.U x)).card+J.card≤1+(S.U x∩T).card+y:=by
 classical
 let A:=S.U x;let L:=ic D.aW A;have n (v:Fin N):v∈L<->v∉A/\∃q∈A,q∈D.aW v:=(by simp[L,ic]);have p:x∈A:=(by simp[A,au.aA.U,D.K _ _ V])
 have u:=ek (s:=(univ:O (Fin N)))
  (f:=λv=>(if v∈A.erase x then 1 else 0)+(if v∈J then 1 else 0) +
   (if v∈L then 1 else 0)) (g:=λv=>(D.aW v∩A).card) (by
   intro v _;by_cases k:v∈A.erase x;{have b:=gQ k;have o:v∉L:=λh=>((n v).mp h).1 b;by_cases j:v∈J;{simpa[k,j,o] using (r v j).2};{have l:=Finset.card_pos.mpr (S.kh V v b (gR k));simpa[k,j,o] using l}}
   . have Z:v∉J:=λj=>k (r v j).1;by_cases c:v∈L;{obtain⟨a,ha,hp⟩:=((n v).mp c).2;have l:0<(D.aW v∩A).card:=Qa ⟨a,gY.mpr ⟨hp,ha⟩⟩;simpa[k,Z,c] using l}
     . simp[k,Z,c])
 simp only[hD,sum_boole,gW,gV,gB,hG p] at u;rw[<- mZ D.aW A] at u;change _≤∑ w∈A,D.R w at u;have z:=spEx (D:=D) univ T t;rw[gV] at z;change S.bQ=_ at z;have m:=spEx (D:=D) A T t;have Q:=gP (f:=oExc D T) (gS A);have d:(∑ w∈A,D.R w)≤A.card+(A∩T).card+y:=(by have le:(∑ w∈A,D.R w)≤∑ w∈A,(1+(D.R w-1)):=(by exact ek (λw _=>by omega));simp only[hD,sum_const,smul_eq_mul,mul_one] at le;omega);have i:0<A.card:=Qa ⟨x,p⟩;change L.card+J.card≤1+(A∩T).card+y;omega
lemma jm {x y a h:Fin N}(w:D.n {y} (D.T x)=true)(u:a∈D.aW h)(s:D.bT h=false)(U:D.n {x} a=true):D.n {y} a=true:=by
 classical
 by_cases t:D.bU x a;{rcases D.Da (D.A5 x) a t with n|⟨b,m⟩;{rwa[n]};{have o:=D.uz m.1 u;have v:=m.2;rw[<- o,s] at v;contradiction}};{have p:({x}:O (Fin N))⊆{x,y}:=(by simp);have r:({y}:O (Fin N))⊆{x,y}:=(by simp);have n:D.n {x,y} (D.T x)=D.n {y} (D.T x):=(by rw[D.Cb r _ w,w]);have q:=D.ol (P:={x,y}) (Q:={y}) (D.A5 x) (λz _ ne=>by simp[ne]) n t;exact q▸D.Cb p _ U}
end ao
namespace aj
open G4.a8
open G4.a9
open Target ao
def phys (m:aM)(b:Nat):Nat:=q (λr c=>b.testBit (iC (J m) r.val)||b.testBit (iC (J m) (6+c.val)))
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
lemma jS {h w:Fin N}(z:w∈D.aW h)(v:D.bT h=false)(i:Fin 12):D.n {K.n i} w=D.n {K.P.c (K.w i)} w:=by apply uS;have u:=K.r3 i;change D.T (K.P.c (K.w i))=D.T (K.n i) at u;constructor;{apply jm (D:=D) (x:=K.n i) (y:=K.P.c (K.w i)) _ z v;rw[<-u];exact S.qJ (K.P.K _)};{apply jm (D:=D) (x:=K.P.c (K.w i)) (y:=K.n i) _ z v;rw[u];exact S.qJ (K.K i)}
lemma Ap {h w:Fin N}(z:w∈D.aW h)(u:D.bT h=false)(b:Nat)(t:∀v:K.Q,b.testBit v.val=D.n {K.P.c v} w):raw K w=phys K.bi b:=by unfold raw phys;apply gK q;funext r c;have x:=(jS K z u (gn 6 r)).trans (t (K.w (gn 6 r))).symm;have y:=(jS K z u (gG 6 c)).trans (t (K.w (gG 6 c))).symm;exact congrArg₂ (·||·) x y
end aj
namespace ag
inductive Shape where
|zero|left|right|both|cg
 deriving DecidableEq
def n1:Y Nat->Y Nat
|[]=>[0]
|[a]=>[0,a]
|a::b::_=>[0,a,b,a&&&b,a|||b]
lemma aV.length_eq {y:Y aQ}{z:Y Nat}(g:aV y z):z.length=y.length:=by induction g<;>simp_all
end ag
namespace aj
open G4.a8
open Target ag Finset
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
def cT:O (Fin N):=univ.filter λw=>w∉D.c/\D.bT w=false/\ (raw K (i9 K w).1≠0\/raw K (i9 K w).2≠0)
def lH:Y (Fin N):=(cT K).sort (·≥·)
def A9:Y aQ:=((lH K).map (kW K)).reverse
lemma j3 {w:Fin N}(z:w∉D.c):(i9 K w).1<w/\(i9 K w).2<w:=by constructor<;>apply D.D<;>rw[i0 K z]<;>simp
lemma vz (w:Fin N)(u:Y (Fin N))(z:∀i∈cT K,i≤w->i∈u):∃x,aU (u.map (hI K)) x/\hI K w=raw K w|||x:=by induction w using (measure (λv:Fin N=>v.val)).wf.induction with|h w p=>by_cases bO:w∈D.c;{exact⟨0,.zero,by simp[vZ K bO]⟩};by_cases i6:w∈cT K;{exact⟨_,.prev (Q7 ⟨_,z w i6 le_rfl,rfl⟩),(n3 K w).symm⟩};let a:=(i9 K w).1;let b:=(i9 K w).2;have n:a<w:=(j3 K bO).1;have o:b<w:=(j3 K bO).2;obtain⟨x,l,k⟩:=p a n (λi q t=>z i q (t.trans n.le));obtain⟨y,m,s⟩:=p b o (λi q t=>z i q (t.trans o.le));cases r:D.bT w;{have empty:raw K a=0/\raw K b=0:=(by simpa[cT,bO,r,a,b] using i6);have val:hI K w=x&&&y:=(by rw[jQ K bO];simp only[r,dR,gI];change hI K a&&&hI K b=_;rw[k,s,empty.1,empty.2,gt,gt]);refine⟨_,.meet l m,?_⟩;rw[<-val];exact (n3 K w).symm};{refine⟨_,.join l m,?_⟩;rw[jQ K bO,B4 K bO r];simp only[r,gJ];change hI K a|||hI K b=(raw K a|||raw K b)|||(x|||y);rw[k,s];ac_rfl}
lemma z2 (r:Y (Fin N))(all:∀w∈r,w∈cT K)(s:r.Pairwise (. > ·))(t:∀w∈r,∀j∈cT K,j<w->j∈r):aV (r.map (kW K)) (r.map (hI K)):=by
 induction r with
 |nil=>exact .nil
 |cons w u c=>
  have p:=all w (by simp);have z:w∉D.c/\D.bT w=false/\(raw K (i9 K w).1≠0\/raw K (i9 K w).2≠0):=(by simpa[cT] using p);obtain⟨m,l⟩:=Qw.mp s;have g (j:Fin N)(n:j∈cT K)(e:j<w):j∈u:=by rcases tR (t w (by simp) j n e) with b|k;{exact (e.ne b).elim};{exact k}
  have q:=c (λv i=>all v (by simp[i])) l (λv i j n h=>g j n (h.trans (m v i)));have left:=(j3 K z.1).1;have right:=(j3 K z.1).2;obtain⟨x,Z,V⟩:=vz K (i9 K w).1 u (λj n o=>g j n (lt_of_le_of_lt o left));obtain⟨y,a,f⟩:=vz K (i9 K w).2 u (λj n o=>g j n (lt_of_le_of_lt o right));have d:=jQ K z.1;simp only[z.2.1,dR,gI,V,f] at d;simp only[fB,kW,d];exact aV.gate q Z a
lemma qh:aV (A9 K).reverse ((lH K).map (hI K)):=by rw[A9,List.reverse_reverse];apply z2;{intro w z;simpa[lH] using z};{exact (cT K).sortedGT_sort.pairwise};{intro w z j y x;simpa[lH] using y}
lemma qj:aU ((lH K).map (hI K)) 16402689717:=by obtain⟨x,y,z⟩:=vz K S.output (lH K) (λj hj _=>by simpa[lH] using hj);rw[y0,rU,gt] at z;exact z▸y
end aj
namespace ap
open G4.a8
open Finset
variable {N:Nat} (D:au N)
end ap
namespace Target.a7
open G4
open ad
lemma noDouble {z:Y Nat}(M:aG z){g v:Nat}{o:Bool}(a:M.side g v o=true)(b:M.side g v (!o)=true):False:=by cases o;{exact dS ((M.c g v a).symm.trans b)};{exact dS ((M.c g v b).symm.trans a)}
lemma paintedFlip {z:Y Nat}{M:aG z}{g:Nat}{o:Bool}{c:H}(h:aH M c g o):aH M (ad.pT c) g (!o):=by refine⟨h.right,?_,h.n,?_⟩;{simpa[ad.pT] using h.left};{simpa[ad.pT] using h.D}
lemma noOverlap {p q:Nat}(z:∀v,p.testBit v=true->q.testBit v=true->False):p&&&q=0:=by
 apply dy;intro v;simp only[f0,eB];cases x:p.testBit v<;>cases y:q.testBit v<;>first
 | rfl
 | exact Qc (z v x y)
lemma paintedMerge {p:Y Nat}{M:aG p}{g:Nat}{o:Bool}{a b:H}(q:aH M a g o)(s:aH M b g o)(t:m9 a)(n:m9 b):∃r,lS a b=some r/\m9 r/\aH M r g o:=by
 let r:H:=⟨a.c|||b.c,a.n|||b.n,a.D|||b.D,
  a.K|||b.K,a.S|||b.S,a.N|||b.N⟩
 have all:aH M r g o:=(by constructor;{intro v h;simp only[r,fj,f3] at h;exact h.elim (q.left v) (s.left v)};{intro v h;simp only[r,fj,f3] at h;exact h.elim (q.right v) (s.right v)};{intro v h;simp only[r,fj,f3] at h;exact h.elim (q.D v) (s.D v)};{intro v h;simp only[r,fj,f3] at h;exact h.elim (q.n v) (s.n v)});have u:r.c&&&r.n=0:=noOverlap (λv x y=>noDouble M (all.left v x) (all.right v y));have w:r.c&&&r.D=0:=noOverlap (λv x y=>dS ((all.D v y).symm.trans (all.left v x)));have z:r.n&&&r.K=0:=noOverlap (λv x y=>dS ((all.n v y).symm.trans (all.right v x)));refine⟨r,?_,?_,all⟩;{change (if (r.c&&&r.n) !=0||(r.c&&&r.D) !=0||(r.n&&&r.K) !=0 || (a.S !=0&&b.S !=0)||(a.N !=0&&b.N !=0) then none else some r)=some r;simp[u,w,z,t.1,t.2]};{simp[r,m9,t.1,t.2,n.1,n.2]}
lemma collision {α β:Type}[DecidableEq β](f:α->β)(l:Y α)(z:¬(l.map f).Nodup):∃v x y a b,l=v++a::(x++b::y)/\f a=f b:=by induction l with|nil=>exact Qc (z fz);|cons a t n=>by_cases p:f a∈t.map f;{obtain⟨b,r,q⟩:=wA p;obtain⟨x,y,w⟩:=Qx r;exact⟨[],x,y,a,b,by simp[w],q.symm⟩};{have u:¬List.Nodup (t.map f):=(by intro s;exact z (fg.mpr ⟨p,s⟩));obtain⟨v,x,y,b,c,w,q⟩:=n u;exact⟨a::v,x,y,b,c,by simp[w],q⟩}
def lw {y:Y Nat}(M:aG y)(z:Y H):Prop:=∃code:H->Nat×Bool,(z.map (λc=>(code c).1)).Nodup/\∀c∈z,m9 c/\aH M c (code c).1 (code c).2
def Eb (z:Y Nat):Nat->Y H->Y (Y H)
|0,b=>[b]
|n+1,b=>match B8 z b with|none=>[b]|some v=>if sy z b v=0 then [b] else (ad.next v b).flatMap (λc=>Eb z n (Db c))
def od (z:Nat)(c:H):H:=Bool.rec c (pT c) (beq (land c.c z) 0)
def iL (a b:H):Bool:=let y:=lor a.c b.c;let z:=lor a.n b.n;Bool.rec false (Bool.rec false (beq (land z (lor a.K b.K)) 0) (beq (land y (lor a.D b.D)) 0)) (beq (land y z) 0)
def kc (a b:H):Ga H:=
 let y:=lor a.c b.c;let z:=lor a.n b.n
 Bool.rec none (let w:=lor a.D b.D
  Bool.rec none (let x:=lor a.K b.K
   Bool.rec none (some ⟨y,z,w,x,0,0⟩) (beq (land z x) 0))
   (beq (land y w) 0)) (beq (land y z) 0)
def j4 (a b:H):Ga H:=
 let y:=lor a.c b.n;let z:=lor a.n b.c
 Bool.rec none (let w:=lor a.D b.K
  Bool.rec none (let x:=lor a.K b.D
   Bool.rec none (some ⟨y,z,w,x,0,0⟩) (beq (land z x) 0))
   (beq (land y w) 0)) (beq (land y z) 0)
def rY (a b:H):Bool:=Bool.rec (blt a.c b.c) (Bool.rec (blt a.n b.n) (Bool.rec (blt a.D b.D) (ble a.K b.K) (beq a.D b.D)) (beq a.n b.n)) (beq a.c b.c)
def qP (x:H):Y H->Y H
|[]=>[x]|y::ys=>Bool.rec (y::qP x ys) (x::y::ys) (rY x y)
def y3 (c:H):H:=let d:=pT c;Bool.rec d c (rY c d)
def i7 (c:H)(z:Y H):Y H:=qP (y3 c) z
def C5:Y H->Y H|[]=>[]|c::cs=>i7 c (C5 cs)
lemma rm (v:Nat)(c:H):od (shiftLeft 1 v) c=iz v c:=by unfold od iz;rw[ad.u];cases c.c.testBit v<;>rfl
lemma jZ {a b:H}(v:m9 a)(w:m9 b):kc a b=lS a b:=by have y:∀x:Nat,beq x 0=(x==0):=λx=>uS (by simp[Nat.beq_eq]);have z:∀x:Nat,(x !=0)= !(x==0):=λ_=>rfl;unfold kc lS;dsimp only;rw[v.1,v.2,w.1,w.2];change Bool.rec (motive:=λ_=>Ga H) none (Bool.rec (motive:=λ_=>Ga H) none (Bool.rec (motive:=λ_=>Ga H) none (some ⟨a.c|||b.c,a.n|||b.n,a.D|||b.D,a.K|||b.K,0,0⟩) (beq ((a.n|||b.n)&&&(a.K|||b.K)) 0)) (beq ((a.c|||b.c)&&&(a.D|||b.D)) 0)) (beq ((a.c|||b.c)&&&(a.n|||b.n)) 0)=_;rw[y,y,y,z,z,z];cases ((a.c|||b.c)&&&(a.n|||b.n)==0);{rfl};{cases ((a.c|||b.c)&&&(a.D|||b.D)==0);{rfl};{cases ((a.n|||b.n)&&&(a.K|||b.K)==0)<;>rfl}}
lemma nG (a b:H):j4 a b=kc a (pT b):=rfl
lemma sc (a b:H):iL a b=iL b a:=by unfold iL;change Bool.rec (motive:=λ_=>Bool) false (Bool.rec (motive:=λ_=>Bool) false (beq ((a.n|||b.n)&&&(a.K|||b.K)) 0) (beq ((a.c|||b.c)&&&(a.D|||b.D)) 0)) (beq ((a.c|||b.c)&&&(a.n|||b.n)) 0)= Bool.rec (motive:=λ_=>Bool) false (Bool.rec (motive:=λ_=>Bool) false (beq ((b.n|||a.n)&&&(b.K|||a.K)) 0) (beq ((b.c|||a.c)&&&(b.D|||a.D)) 0)) (beq ((b.c|||a.c)&&&(b.n|||a.n)) 0);rw[Qq a.c,Qq a.n,Qq a.D,Qq a.K]
lemma qf {a b w:H}(u:m9 a)(v:m9 b)(z:lS a b=some w):iL a b=true:=by rw[<- jZ u v] at z;unfold kc at z;unfold iL;dsimp only at z ⊢;cases x:beq (land (lor a.c b.c) (lor a.n b.n)) 0;{rw[x] at z;cases z};{rw[x] at z;dsimp only at z ⊢;cases y:beq (land (lor a.c b.c) (lor a.D b.D)) 0;{rw[y] at z;cases z};{rw[y] at z;dsimp only at z ⊢;cases t:beq (land (lor a.n b.n) (lor a.K b.K)) 0;{rw[t] at z;cases z};{rfl}}}
lemma s5 {x:H}:∀{z:Y H}{c:H},c∈qP x z->c=x\/c∈z
|[],_,h=>by simpa[qP] using h
|y::s,_,h=>by unfold qP at h;cases v:rY x y<;>rw[v] at h;{exact (tR h).elim (λt=>L (t▸dQ)) (λw=>(s5 w).elim E (λu=>L (dz _ u)))};{exact tR h}
lemma ox (x:H):∀xs:Y H,(qP x xs).length=xs.length+1
  | []=>rfl|y::ys=>by unfold qP;cases rY x y<;>simp[ox]
lemma lU {y:Y Nat}{M:aG y}{w:H}{z:Y H}(x:m9 w/\∃code:Nat×Bool,aH M w code.1 code.2)(u:rq M z):rq M (i7 w z):=λc r=>(s5 r).elim (λs=>by
 subst s;unfold y3;dsimp only;cases rY w (pT w);{obtain⟨v,⟨g,o⟩,t⟩:=x;exact⟨⟨v.2,v.1⟩,⟨g, !o⟩,paintedFlip t⟩}
 . exact x) (u c)
lemma wM {y:Y Nat}{M:aG y}:∀{b:Y H},rq M b->rq M (C5 b)
|[],_=>λ_ z=>by cases z
|a::as,h=>lU (h a dQ) (wM λc z=>h c (dz _ z))
inductive CP2 (α:Type)|mk:α->α->CP2 α
abbrev Ez:=CP2 (Y (Y H))
abbrev Ey:=CP2 Ez
abbrev Ex:=CP2 Ey
abbrev Ew:=CP2 Ex
abbrev Ev:=CP2 Ew
abbrev pH:=CP2 Ev
def Eg:Ez:=.mk [] []
def Ef:Ey:=.mk Eg Eg
def Ee:Ex:=.mk Ef Ef
def Ed:Ew:=.mk Ee Ee
def Ec:Ev:=.mk Ed Ed
def Bm:pH:=.mk Ec Ec
def A4 (a b:H):Bool:=Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false (beq a.N b.N) (beq a.S b.S)) (beq a.K b.K)) (beq a.D b.D)) (beq a.c b.c)) (beq a.n b.n)
def yn:Y H->Y H->Bool
|[],[]=>true|a::as,b::bs=>Bool.rec false (yn as bs) (A4 a b)|_,_=>false
def nZ (q:Y H):Y (Y H)->Bool
|[]=>false|x::xs=>Bool.rec (nZ q xs) true (yn q x)
lemma tE (a b:H):A4 a b=true<->a=b:=by have z:∀(x y:Nat)(r:Bool),Bool.rec (motive:=λ_=>Bool) false r (beq x y)=true<->x=y/\r=true:=(by intro x y r;cases h:beq x y;{exact⟨λu=>(by cases u),λ⟨v,_⟩=>by rw[v,fU] at h;cases h⟩};{exact⟨λw=>⟨Q0 h,w⟩,λ⟨_,w⟩=>w⟩});rcases a with⟨n,o,p,q,s,t⟩;rcases b with⟨b1,b2,b3,b4,b5,b6⟩;unfold A4;dsimp only;rw[z,z,z,z,z,gC];exact⟨λ⟨h2,h1,h3,h4,h5,h6⟩=>by subst h1 h2 h3 h4 h5 h6;rfl,λv=>by cases v;exact⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
lemma pQ:∀(a b:Y H),yn a b=true<->a=b
|[],[]=>⟨λ_=>rfl,λ_=>rfl⟩
|[],_::_=>⟨λh=>(by cases h),λh=>(by cases h)⟩
|_::_,[]=>⟨λh=>(by cases h),λh=>(by cases h)⟩
|a::as,b::w=>by unfold yn;cases h:A4 a b;{exact⟨λx=>(by cases x),λz=>by cases z;rw[(tE a a).mpr rfl] at h;cases h⟩};{rw[pQ,(tE a b).mp h];exact⟨λy=>by rw[y],λz=>by cases z;rfl⟩}
lemma s7 (q:Y H):∀z:Y (Y H),nZ q z=true<->q∈z
|[]=>⟨λh=>(by cases h),λh=>(by cases h)⟩
|x::z=>by unfold nZ;cases h:yn q x;{rw[s7,fA];exact⟨L,λy=>y.elim (λw=>absurd ((pQ q x).mpr w) (by rw[h];decide)) id⟩};{rw[fA];exact⟨λ_=>E ((pQ q x).mp h),λ_=>rfl⟩}
def CS:Y H->Nat->Nat
|[],h=>h|c::cs,h=>CS cs (add (mul h 17) (add c.n (mul c.c 3)))
def Ea (q:Y H):Nat:=CS q 0
def By (h:Nat)(q:Y H)(t:Ez)(z:Y (Y H)):Ez×Y (Y H):=CP2.rec (λl r=>Bool.rec (Bool.rec (.mk l (q::r),q::z) (.mk l r,z) (nZ q r)) (Bool.rec (.mk (q::l) r,q::z) (.mk l r,z) (nZ q l)) (beq (land h 1) 0)) t
def CQ (h:Nat)(q:Y H)(t:Ey)(z:Y (Y H)):Ey×Y (Y H):=CP2.rec (λl r=>Bool.rec (let p:=By h q r z;(.mk l p.1,p.2)) (let p:=By h q l z;(.mk p.1 r,p.2)) (beq (land h 2) 0)) t
def CP (h:Nat)(q:Y H)(t:Ex)(z:Y (Y H)):Ex×Y (Y H):=CP2.rec (λl r=>Bool.rec (let p:=CQ h q r z;(.mk l p.1,p.2)) (let p:=CQ h q l z;(.mk p.1 r,p.2)) (beq (land h 4) 0)) t
def CO (h:Nat)(q:Y H)(t:Ew)(z:Y (Y H)):Ew×Y (Y H):=CP2.rec (λl r=>Bool.rec (let p:=CP h q r z;(.mk l p.1,p.2)) (let p:=CP h q l z;(.mk p.1 r,p.2)) (beq (land h 8) 0)) t
def CN (h:Nat)(q:Y H)(t:Ev)(z:Y (Y H)):Ev×Y (Y H):=CP2.rec (λl r=>Bool.rec (let p:=CO h q r z;(.mk l p.1,p.2)) (let p:=CO h q l z;(.mk p.1 r,p.2)) (beq (land h 16) 0)) t
def oE (q:Y H)(z:pH×Y (Y H)):pH×Y (Y H):=let h:=Ea q;CP2.rec (λl r=>Bool.rec (let p:=CN h q r z.2;(.mk l p.1,p.2)) (let p:=CN h q l z.2;(.mk p.1 r,p.2)) (beq (land h 32) 0)) z.1
def DH (q:Y H):Ez->Prop|.mk l r=>q∈l\/q∈r
def DG (q:Y H):Ey->Prop|.mk l r=>DH q l\/DH q r
def DF (q:Y H):Ex->Prop|.mk l r=>DG q l\/DG q r
def DE (q:Y H):Ew->Prop|.mk l r=>DF q l\/DF q r
def DD (q:Y H):Ev->Prop|.mk l r=>DE q l\/DE q r
def jX (q:Y H):pH->Prop|.mk l r=>DD q l\/DD q r
lemma s4 (q:Y H):¬jX q Bm:=by simp[jX,DD,DE,DF,DG,DH,Bm,Ec,Ed,Ee,Ef,Eg]
def mX {T:Type}(InT:Y H->T->Prop)(q:Y H)(t:T)(y:Y (Y H))(z:T×Y (Y H)):Prop:=InT q z.1/\(∀x,InT x t->InT x z.1)/\(∀x,x∈y->x∈z.2)/\(q∈z.2\/InT q t)/\(∀x,x∈z.2->x∈y\/x=q)/\(∀x,InT x z.1->InT x t\/x=q)
lemma wL (q:Y H)(y z:Y (Y H)):mX (λx l=>x∈l) q y z (Bool.rec (q::y,q::z) (y,z) (nZ q y)):=by cases h:nZ q y;{exact⟨dQ,λ_=>dz _,λ_=>dz _,E dQ,λ_ hm=>(tR hm).elim L E,λ_ hm=>(tR hm).elim L E⟩};{have w:=(s7 q y).mp h;exact⟨w,λ_=>id,λ_=>id,L w,λ_=>E,λ_=>E⟩}
lemma kI {T:Type}{InT:Y H->T->Prop}{q:Y H}{l r:T}{y:Y (Y H)}{b:Bool}{t u:T×Y (Y H)}(v:mX InT q l y t)(w:mX InT q r y u):mX (λx (p:CP2 T)=>match p with|.mk a c=>InT x a\/InT x c) q (.mk l r) y (Bool.rec (CP2.mk l u.1,u.2) (CP2.mk t.1 r,t.2) b):=by cases b;{exact⟨L w.1,λx z=>z.elim E (λh=>L (w.2.1 x h)),w.2.2.1,w.2.2.2.1.elim E (λh=>L (L h)),w.2.2.2.2.1,λx z=>z.elim (λh=>E (E h)) (λh=>(w.2.2.2.2.2 x h).elim (λs=>E (L s)) L)⟩};{exact⟨E v.1,λx z=>z.elim (λh=>E (v.2.1 x h)) L,v.2.2.1,v.2.2.2.1.elim E (λh=>L (E h)),v.2.2.2.2.1,λx z=>z.elim (λh=>(v.2.2.2.2.2 x h).elim (λs=>E (E s)) L) (λh=>E (L h))⟩}
lemma tD (h:Nat)(q:Y H)(t:Ez)(z:Y (Y H)):mX DH q t z (By h q t z):=by
 cases t with|mk l r=>
  have y:=kI (b:=beq (land h 1) 0) (wL q l z) (wL q r z);unfold By;dsimp only;cases v:beq (land h 1) 0<;>cases w:nZ q r<;>cases x:nZ q l<;>(rw[v,w,x] at y;exact y)
lemma tC (h:Nat)(q:Y H)(t:Ey)(z:Y (Y H)):mX DG q t z (CQ h q t z):=by cases t with|mk l r=>exact kI (tD h q l z) (tD h q r z)
lemma tB (h:Nat)(q:Y H)(t:Ex)(z:Y (Y H)):mX DF q t z (CP h q t z):=by cases t with|mk l r=>exact kI (tC h q l z) (tC h q r z)
lemma tA (h:Nat)(q:Y H)(t:Ew)(z:Y (Y H)):mX DE q t z (CO h q t z):=by cases t with|mk l r=>exact kI (tB h q l z) (tB h q r z)
lemma tz (h:Nat)(q:Y H)(t:Ev)(z:Y (Y H)):mX DD q t z (CN h q t z):=by cases t with|mk l r=>exact kI (tA h q l z) (tA h q r z)
lemma iU (q:Y H)(y:pH×Y (Y H)):mX jX q y.1 y.2 (oE q y):=by rcases y with⟨⟨l,r⟩,z⟩;exact kI (tz (Ea q) q l z) (tz (Ea q) q r z)
def sD (z:Nat):Y H->Nat->Nat
|[],k=>k|c::cs,k=>Bool.rec (sD z cs (add k 1)) (sD z cs k) (beq (land (lor c.c c.n) z) 0)
def iK (z:Nat):Y H->Y H->Y H
|[],y=>y|c::cs,y=>Bool.rec (iK z cs (od z c::y)) (iK z cs y) (beq (land (lor c.c c.n) z) 0)
def lk (bl:Nat)(a:H):Y H->Nat->Nat
|[],y=>y
|b::x,y=>Bool.rec (lk bl a x y) (let z:=add y 1;Bool.rec (lk bl a x z) z (ble bl z)) (iL a b)
def sE (bl:Nat):Y H->Nat->Nat
|[],y=>y|a::as,y=>let z:=lk bl a as y;Bool.rec (sE bl as z) z (ble bl z)
def mx (b:Y H):Nat->Y Nat->Nat->Nat->Ga Nat
|_,[],z,_=>some z
|v,c::u,z,y=>
  let x:=shiftLeft v 1
  Bool.rec
   (let w:=sE y (iK v b []) 0
    Bool.rec (Bool.rec (mx b x u z y) (mx b x u v w) (blt w y)) (some 0) (beq w 0))
   (mx b x u z y) (ble (sD v b 0) c)
def qH (b:Y H):Nat->Y Nat->Nat->Ga Nat
|_,[],z=>Bool.rec (some z) none (beq z 0)
|v,c::u,z=>
  let w:=shiftLeft v 1
  Bool.rec
   (Bool.rec
    (let y:=sE 1000000 (iK z b []) 0
     Bool.rec
      (let x:=sE y (iK v b []) 0
       Bool.rec (Bool.rec (mx b w u z y) (mx b w u v x) (blt x y)) (some 0) (beq x 0))
      (some 0) (beq y 0))
    (qH b w u v) (beq z 0))
   (qH b w u z) (ble (sD v b 0) c)
def iI (x:Nat)(v:H):Y H->Y H->pH×Y (Y H)->pH×Y (Y H)
|[],_,y=>y
|b::t,z,y=>
  Bool.rec
   (let s:=Bool.rec (kc v b) (j4 v b) (beq (land b.c x) 0)
    let u:=Option.rec (motive:=λ_=>pH×Y (Y H)) y (λw=>oE (i7 w (z.reverseAux t)) y) s
    iI x v t (b::z) u)
   (iI x v t (b::z) y) (beq (land (lor b.c b.n) x) 0)
def j7 (y:Nat):Y H->Y H->pH×Y (Y H)->pH×Y (Y H)
|[],_,x=>x
|a::as,z,x=>Bool.rec (j7 y as (a::z) (iI y (od y a) as z x)) (j7 y as (a::z) x) (beq (land (lor a.c a.n) y) 0)
def q0 (y:Y Nat):Y (Y H)->Y (Y H)->pH×Y (Y H)->Y (Y H)×Y (Y H)
|[],done,z=>(done,z.2)
|b::x,done,z=>Option.rec (motive:=λ_=>Y (Y H)×Y (Y H)) (q0 y x (b::done) z) (λw=>Bool.rec (q0 y x done (j7 w b [] z)) (q0 y x done z) (beq w 0)) (qH b 1 y 0)
def mC (z:Y Nat):Nat->Y (Y H)->Y (Y H)->Y (Y H)
|_,done,[]=>done|0,done,U=>U++done
|k+1,done,U=>let r:=q0 z U done (Bm,[]);mC z k r.1 r.2
lemma lg (c:H)(v:Nat):beq (land (lor c.c c.n) (shiftLeft 1 v)) 0= !i4 v c:=ad.u (c.c|||c.n) v
lemma nV (v:Nat):∀(b:Y H)(k:Nat),sD (shiftLeft 1 v) b k=k+(b.filter (i4 v)).length
|[],_=>by simp[sD]
|c::z,k=>by unfold sD;rw[lg,eM];cases i4 v c;{exact nV v z k};{simp only[fD,↓reduceIte,eG];change sD (shiftLeft 1 v) z (k+1)=_;rw[nV v z (k+1)];omega}
lemma kw (v:Nat):∀(b z:Y H),iK (shiftLeft 1 v) b z=((b.filter (i4 v)).map (iz v)).reverseAux z
|[],_=>rfl
|c::y,z=>by unfold iK;rw[lg,eM];cases i4 v c;{exact kw v y z};{simp only[fD,↓reduceIte,fB,List.reverseAux_cons,rm];exact kw v y (iz v c::z)}
lemma mT (bl:Nat)(a:H):∀(y:Y H)(z:Nat),z≤lk bl a y z
|[],_=>gm _
|x::y,z=>by unfold lk;dsimp only;cases iL a x;{exact mT bl a y z};{dsimp only;cases ble bl (add z 1);{exact Nat.le_trans (Nat.le_succ _) (mT bl a y _)};{exact Nat.le_succ _}}
lemma s9 (y:Nat):∀(w:Y H)(z:Nat),z≤sE y w z
|[],_=>gm _
|a::as,z=>by unfold sE;dsimp only;have x:=mT y a as z;cases ble y (lk y a as z);{exact Nat.le_trans x (s9 y as _)};{exact x}
lemma oA {bl:Nat}{a b:H}(x:iL a b=true):∀(v y:Y H)(z:Nat),z+1≤lk bl a (v++b::y) z
|[],y,z=>by simp only[f8];unfold lk;dsimp only;rw[x];dsimp only;cases ble bl (add z 1);exact mT bl a y (z+1);exact gm _
|c::w,y,z=>by simp only[eF];unfold lk;dsimp only;cases iL a c;{exact oA x w y z};{dsimp only;cases ble bl (add z 1);{exact Nat.le_trans (Nat.le_succ _) (oA x w y (z+1))};{exact gm _}}
lemma v5 {bl:Nat}(w:0<bl){a b:H}(t:iL a b=true):∀(s y z:Y H),0<sE bl (s++a::(y++b::z)) 0
|[],y,z=>by have h:=oA (bl:=bl) t y z 0;simp only[f8];unfold sE;dsimp only;cases ble bl (lk bl a (y++b::z) 0);{dsimp only;exact dY (by omega) (s9 bl _ _)};{dsimp only;omega}
|c::v,y,z=>by simp only[eF];unfold sE;dsimp only;cases x:ble bl (lk bl c (v++a::(y++b::z)) 0);{dsimp only;by_cases u:lk bl c (v++a::(y++b::z)) 0=0;{rw[u];exact v5 w t v y z};{exact dY (e0 u) (s9 bl _ _)}};{dsimp only;have:=gF.mp x;omega}
lemma mS {α:Type}(p:α->Bool):∀(v y z:Y α)(a:α),v.filter p=y++a::z->∃t u,v=t++a::u/\u.filter p=z/\p a=true
|[],y,_,_,h=>by cases y<;>simp at h
|x::v,y,z,a,h=>by rw[eM] at h;cases r:p x<;>simp only[r,dR,↓reduceIte] at h;{obtain⟨t,u,rfl,w,s⟩:=mS p v y z a h;exact⟨x::t,u,rfl,w,s⟩};{cases y with|nil=>simp only[f8,List.cons.injEq] at h;exact⟨[],v,by rw[h.1];rfl,h.2,h.1▸r⟩;|cons _ us=>simp only[eF,List.cons.injEq] at h;obtain⟨t,u,rfl,w,s⟩:=mS p v us z a h.2;exact⟨x::t,u,rfl,w,s⟩}
lemma v3 {r:Y Nat}(M:aG r){b:Y H}{v:Nat}(d:rq M b)(g:0<sy r b v):∃n o p a c w,b=n++a::(o++c::p)/\i4 v a=true/\i4 v c=true/\lS (iz v a) (iz v c)=some w/\(m9 w/\∃code:Nat×Bool,aH M w code.1 code.2)/\(∃q t u,b.filter (i4 v)=q++a::(t++c::u)):=by obtain⟨f,x,h⟩:=xG M d g;unfold next at x;simp only[dU,Option.map_eq_some_iff] at x;obtain⟨⟨a,c,_⟩,y,w,i,rfl⟩:=x;obtain⟨q,t,u,z,_⟩:=lJ y;obtain⟨n,e,j,s,l⟩:=mS (i4 v) b q (t++c::u) a z;obtain⟨o,p,k,_,m⟩:=mS (i4 v) e t u c s;exact⟨n,o,p,a,c,w,by rw[j,k],l,m,i,h w dQ,q,t,u,z⟩
lemma lV {x:Y Nat}(M:aG x){b:Y H}{v q:Nat}(r:rq M b)(u:0<sy x b v)(s:0<q):sE q (iK (shiftLeft 1 v) b []) 0≠0:=by obtain⟨k,l,m,a,c,_,z,_,_,w,_,n,o,p,y⟩:=v3 M r u;have t:iL (iz v c) (iz v a)=true:=(by rw[sc];exact qf (qv (r a (by rw[z];simp)).1 v) (qv (r c (by rw[z];simp)).1 v) w);rw[kw,y,dX,fc];simp only[ff,fB,List.reverse_append,ef,e8,eF,f8];simpa[e8] using Nat.ne_of_gt (v5 s t (p.map (iz v)).reverse (o.map (iz v)).reverse (n.map (iz v)).reverse)
lemma v4 (v:Nat):shiftLeft (shiftLeft 1 v) 1=shiftLeft 1 (v+1):=by change (1<<<v)<<<1=1<<<(v+1);simp[Nat.shiftLeft_eq,Nat.pow_succ]
lemma jr {t:Y Nat}(M:aG t){b:Y H}(l:rq M b):∀(v:Nat)(s:Y Nat)(y z:Nat),(∀i (n:i<s.length),s[i]'n=t.getD (v+i) 0)->(∃u,y=shiftLeft 1 u/\0<sy t b u)->0<z->match mx b (shiftLeft 1 v) s y z with
      |none=>True|some vm=>∃u,vm=shiftLeft 1 u/\0<sy t b u
  | _,[],_,_,_,x,_=>x
  | v,c::s,y,z,r,x,q=>by
    unfold mx;dsimp only;rw[v4,nV,fS];have w:∀i (n:i<s.length),s[i]'n=t.getD (v+1+i) 0:=λi n=>by simpa[fI,fQ 1 i] using r (i+1) (eS n)
    cases o:ble (b.filter (i4 v)).length c
    . dsimp only
      have m:0<sy t b v:=by
        have j:c=t.getD v 0:=(by simpa using r 0 (eR _));have k:¬(b.filter (i4 v)).length≤c:=λh=>by rw[gF.mpr h] at o;cases o
        unfold sy;omega
      have p:=lV M l m q;rw[tP λg=>p (Q0 g)];dsimp only;cases blt (sE z (iK (shiftLeft 1 v) b []) 0) z;{exact jr M l (v+1) s y z w x q};{exact jr M l (v+1) s (shiftLeft 1 v) _ w ⟨v,rfl,m⟩ (e0 p)}
    . exact jr M l (v+1) s y z w x q
lemma nv {x:Y Nat}(M:aG x){b:Y H}(o:rq M b):∀(v:Nat)(t:Y Nat)(z:Nat),(∀i (l:i<t.length),t[i]'l=x.getD (v+i) 0)->(z=0\/∃u,z=shiftLeft 1 u/\0<sy x b u)->match qH b (shiftLeft 1 v) t z with
      |none=>True|some vm=>∃u,vm=shiftLeft 1 u/\0<sy x b u
  | _,[],z,_,j=>by unfold qH;cases n:beq z 0;{exact j.elim (λg=>by rw[g] at n;cases n) id};{trivial}
  | v,c::t,z,q,j=>by
    unfold qH;dsimp only;rw[v4,nV,fS];have y:∀i (l:i<t.length),t[i]'l=x.getD (v+1+i) 0:=λi l=>by simpa[fI,fQ 1 i] using q (i+1) (eS l)
    cases m:ble (b.filter (i4 v)).length c
    . dsimp only
      have p:0<sy x b v:=by
        have e:c=x.getD v 0:=(by simpa using q 0 (eR _));have f:¬(b.filter (i4 v)).length≤c:=λh=>by rw[gF.mpr h] at m;cases m
        unfold sy;omega
      cases k:beq z 0
      . dsimp only;rcases j with g|⟨u,rfl,r⟩;{rw[g] at k;cases k}
        . have w:=lV M o r (by decide:0<1000000);rw[tP λn=>w (Q0 n)];dsimp only;have s:=lV M o p (e0 w);rw[tP λn=>s (Q0 n)];dsimp only;cases blt _ _;{exact jr M o (v+1) t (shiftLeft 1 u) _ y ⟨u,rfl,r⟩ (e0 w)};{exact jr M o (v+1) t (shiftLeft 1 v) _ y ⟨v,rfl,p⟩ (e0 s)}
      . exact nv M o (v+1) t (shiftLeft 1 v) y (L ⟨v,rfl,p⟩)
    . exact nv M o (v+1) t z y j
def rd (z:pH×Y (Y H)):Prop:=∀x,jX x z.1->x∈z.2
lemma s6 {q:Y H}{y:pH×Y (Y H)}(w:rd y):rd (oE q y):=by have h:=iU q y;intro x v;rcases h.2.2.2.2.2 x v with z|rfl;{exact h.2.2.1 x (w x z)};{exact h.2.2.2.1.elim id (λu=>h.2.2.1 x (w x u))}
lemma iY (u:Nat)(t:H):∀(v z:Y H)(y:pH×Y (Y H)),(∀x,jX x y.1->jX x (iI u t v z y).1)/\(∀x,x∈y.2->x∈(iI u t v z y).2)/\(rd y->rd (iI u t v z y))
|[],_,_=>⟨λ_=>id,λ_=>id,id⟩
|b::v,z,y=>by unfold iI;dsimp only;cases beq (land (lor b.c b.n) u) 0;{dsimp only;cases Bool.rec (motive:=λ_=>Ga H) (kc t b) (j4 t b) (beq (land b.c u) 0) with|none=>exact iY u t v (b::z) y;|some w=>have q:=iU (i7 w (z.reverseAux v)) y;have s:=iY u t v (b::z) (oE (i7 w (z.reverseAux v)) y);exact⟨λx r=>s.1 x (q.2.1 x r),λx r=>s.2.1 x (q.2.2.1 x r),λp=>s.2.2 (s6 p)⟩};{exact iY u t v (b::z) y}
lemma nF (v:Nat)(t c:H)(s:i4 v c=true)(u:m9 t)(y:m9 c):∀(left right z:Y H)(r:pH×Y (Y H)) (w:H),lS t (iz v c)=some w->jX (i7 w ((z.reverse++left)++right)) (iI (shiftLeft 1 v) t (left++c::right) z r).1
|[],right,z,r,w,q=>by simp only[f8,fc];unfold iI;dsimp only;rw[lg,s];have p:Bool.rec (motive:=λ_=>Ga H) (kc t c) (j4 t c) (beq (land c.c (shiftLeft 1 v)) 0)=some w:=(by rw[ad.u,nG];cases o:c.c.testBit v;{simp only[fo];rw[jZ u ⟨y.2,y.1⟩];simpa[iz,o] using q};{simp only[fD];rw[jZ u y];simpa[iz,o] using q});rw[p,<- dX];exact (iY _ t right (c::z) _).1 _ (iU _ r).1
|x::n,right,z,r,w,q=>by
  simp only[eF];unfold iI;dsimp only
  cases beq (land (lor x.c x.n) (shiftLeft 1 v)) 0 <;>
   simpa[ef,e8] using nF v t c s u y n right (x::z) _ w q
lemma kn (y:Nat):∀(v z:Y H)(w:pH×Y (Y H)),(∀x,jX x w.1->jX x (j7 y v z w).1)/\(∀x,x∈w.2->x∈(j7 y v z w).2)/\(rd w->rd (j7 y v z w))
|[],_,_=>⟨λ_=>id,λ_=>id,id⟩
|a::as,z,w=>by unfold j7;cases beq (land (lor a.c a.n) y) 0;{have s:=iY y (od y a) as z w;have t:=kn y as (a::z) (iI y (od y a) as z w);exact⟨λx u=>t.1 x (s.1 x u),λx u=>t.2.1 x (s.2.1 x u),λr=>t.2.2 (s.2.2 r)⟩};{exact kn y as (a::z) w}
lemma pi (v:Nat)(a c:H)(s:i4 v a=true)(t:i4 v c=true)(q:m9 a)(r:m9 c):∀(n u y z:Y H)(p:pH×Y (Y H)) (w:H),lS (iz v a) (iz v c)=some w->jX (i7 w ((z.reverse++n)++u++y)) (j7 (shiftLeft 1 v) (n++a::(u++c::y)) z p).1
|[],u,y,z,p,w,o=>by simp only[f8,fc];unfold j7;rw[lg,s,rm];simpa[e8] using (kn _ (u++c::y) (a::z) _).1 _ (nF v (iz v a) c t (qv q v) r u y z p w o)
|x::m,u,y,z,p,w,o=>by
  simp only[eF,j7]
  cases beq (land (lor x.c x.n) (shiftLeft 1 v)) 0 <;>
   simpa[ef,e8] using pi v a c s t q r m u y (x::z) _ w o
lemma kl {s:Y Nat}(M:aG s):∀(j done:Y (Y H)) (v:pH×Y (Y H)),rd v->((∃b∈j,rq M b)\/(∃b∈done,rq M b)\/(∃b∈v.2,rq M b))->let r:=q0 s j done v;(∃b∈r.1,rq M b)\/(∃b∈r.2,rq M b)
 | [],_,_,_,h=>h.elim (λ⟨_,hb,_⟩=>by cases hb) id
 | b::j,done,v,t,h=>by
  unfold q0;have k:∀i (hi:i<s.length),s[i]'hi=s.getD (0+i) 0:=λi hi=>by rw[fS,dB _ 0 hi]
  cases hp:qH b 1 s 0 with
  |none=>apply kl M j (b::done) v t;rcases h with⟨x,m,z⟩|⟨x,m,z⟩|Q;{exact (tR m).elim (λhe=>L (E ⟨x,he▸dQ,z⟩)) (λo=>E ⟨x,o,z⟩)};{exact L (E ⟨x,dz _ m,z⟩)};{exact L (L Q)}
  |some f=>
   dsimp only;have p:rq M b->∃u,f=shiftLeft 1 u/\0<sy s b u:=λzv=>by have V:=nv M zv 0 s 0 k (E rfl);rwa[show shiftLeft 1 0=1 from rfl,hp] at V
   cases e:beq f 0
   . dsimp only;have n:=kn f b [] v;apply kl M j done (j7 f b [] v) (n.2.2 t);rcases h with⟨x,m,z⟩|hd|⟨x,m,z⟩
     . rcases tR m with rfl|o
       . obtain⟨u,rfl,g⟩:=p z;obtain⟨p1,p2,p3,a,c,w,y,Z,d,N,zs,_⟩:=v3 M z g;have l:=pi u a c Z d (z a (by rw[y];simp)).1 (z c (by rw[y];simp)).1 p1 p2 p3 [] v w N;rw[<- y] at l;simp only[List.reverse_nil,f8] at l;exact L (L ⟨i7 w (p1++p2++p3),n.2.2 t _ (by simpa[e8] using l),lU zs (λq hq=>z q (by rw[y];simp at hq ⊢;tauto))⟩)
       . exact E ⟨x,o,z⟩
     . exact L (E hd)
     . exact L (L ⟨x,n.2.1 x m,z⟩)
   . dsimp only;apply kl M j done v t;rcases h with⟨x,m,z⟩|hd|Q
     . rcases tR m with rfl|o
       . obtain⟨u,hu,_⟩:=p z;rw[Q0 e] at hu;have:0<1<<<u:=by rw[eK,gq];exact fh u
         change 0=1<<<u at hu;omega
       . exact E ⟨x,o,z⟩
     . exact L (E hd)
     . exact L (L Q)
lemma oy {z:Y Nat}(M:aG z):∀(k:Nat)(done U:Y (Y H)),((∃b∈done,rq M b)\/(∃b∈U,rq M b))->∃c∈mC z k done U,rq M c
|_,_,[],h=>by unfold mC;exact h.elim id (λ⟨_,hb,_⟩=>nomatch hb)
|0,_,_::_,h=>by unfold mC;exact h.elim (λ⟨c,hc,hf⟩=>⟨c,dq _ hc,hf⟩) (λ⟨c,hc,hf⟩=>⟨c,dC _ hc,hf⟩)
|k+1,done,a::as,h=>by unfold mC;dsimp only;exact oy M k _ _ (kl M (a::as) done (Bm,[]) (λx y=>Qc (s4 x y)) (h.elim (λw=>L (E w)) E))
def lG:Y (Y H)->pH×Y (Y H)->pH×Y (Y H)
|[],z=>z|x::xs,z=>lG xs (oE x z)
def ji (a:H):Y H->Y H->pH×Y (Y H)->pH×Y (Y H)
|[],_,x=>x
|b::u,z,x=>let y:=Option.rec (motive:=λ_=>pH×Y (Y H)) x (λw=>oE (i7 w (z.reverseAux u)) x) (kc a b);let v:=Option.rec (motive:=λ_=>pH×Y (Y H)) y (λw=>oE (i7 w (z.reverseAux u)) y) (j4 a b);ji a u (b::z) v
def ko:Y H->Y H->pH×Y (Y H)->pH×Y (Y H)
|[],_,z=>z|a::as,rpref,z=>ko as (a::rpref) (ji a as rpref z)
def j2:Y (Y H)->pH×Y (Y H)->pH×Y (Y H)
|[],z=>z|b::bs,z=>j2 bs (ko b [] z)
def lD:Nat->pH->Y (Y H)->Y (Y H)->Y (Y H)
|_,_,z,[]=>z|0,_,z,y=>y.reverseAux z
|k+1,x,z,y=>let w:=j2 y (x,[]);lD k w.1 (y.reverseAux z) w.2
def pj:Y (Y H)->Nat
|[]=>0|q::qs=>let m:=pj qs;let z:=q.length;Bool.rec m z (blt m z)
def zJ (y:Y Nat)(b:Y H):Y (Y H):=let x:=mC y b.length [] [C5 b];let z:=lG x (Bm,[]);lD (pj z.2) z.1 [] z.2
lemma tv:∀(x:Y (Y H)) (q:Y H),q∈x->q.length≤pj x
|[],_,h=>by cases h
|a::as,q,h=>by
  unfold pj;dsimp only;rcases tR h with rfl|y
  . cases z:blt (pj as) q.length
    . dsimp only;have:¬pj as<q.length:=λv=>by rw[Q1 v] at z;cases z
      omega
    . exact gm _
  . have w:=tv as q y;cases z:blt (pj as) a.length;{exact w};{dsimp only;have:=gD.mp z;omega}
lemma nH:∀(w:Y (Y H)) (z:pH×Y (Y H)),(∀y∈w,jX y (lG w z).1)/\(∀y,jX y z.1->jX y (lG w z).1)/\(rd z->rd (lG w z))
|[],_=>⟨λ_ h=>(by cases h),λ_=>id,id⟩
|x::w,z=>by have t:=iU x z;have v:=nH w (oE x z);exact⟨λy u=>(tR u).elim (λr=>r▸v.2.1 x t.1) (v.1 y),λy u=>v.2.1 y (t.2.1 y u),λs=>v.2.2 (s6 s)⟩
lemma y6 (f:H->Y H)(n:Nat)(t:∀w,(f w).length=n)(o:Ga H)(y:pH×Y (Y H)):let z:=Option.rec (motive:=λ_=>pH×Y (Y H)) y (λw=>oE (f w) y) o
 (∀x,jX x y.1->jX x z.1)/\(∀x,x∈z.2->x∈y.2\/x.length=n)/\
 (∀x,jX x z.1->jX x y.1\/x∈z.2)/\(∀x,x∈y.2->x∈z.2):=by cases o with|none=>exact⟨λ_=>id,λ_=>E,λ_=>E,λ_=>id⟩;|some w=>have v:=iU (f w) y;exact⟨v.2.1,λx u=>(v.2.2.2.2.1 x u).elim E (λh=>L (h▸t w)),λx u=>(v.2.2.2.2.2 x u).elim E (λh=>h▸v.2.2.2.1.elim L E),v.2.2.1⟩
lemma jG (a:H):∀(y z:Y H)(v:pH×Y (Y H)),(∀x,jX x v.1->jX x (ji a y z v).1)/\(∀x,x∈(ji a y z v).2->x∈v.2\/x.length=z.length+y.length)/\(∀x,jX x (ji a y z v).1->jX x v.1\/x∈(ji a y z v).2)/\(∀x,x∈v.2->x∈(ji a y z v).2)
|[],_,_=>⟨λ_=>id,λ_=>E,λ_=>E,λ_=>id⟩
|b::y,z,v=>by
  unfold ji;dsimp only;have n:∀w,(i7 w (z.reverseAux y)).length=z.length+(b::y).length:=λw=>by unfold i7;rw[ox,dX];simp;omega
  have q:=y6 (λw=>i7 w (z.reverseAux y)) _ n (kc a b) v;let u:=Option.rec (motive:=λ_=>pH×Y (Y H)) v (λw=>oE (i7 w (z.reverseAux y)) v) (kc a b);have r:=y6 (λw=>i7 w (z.reverseAux y)) _ n (j4 a b) u;let p:=Option.rec (motive:=λ_=>pH×Y (Y H)) u (λw=>oE (i7 w (z.reverseAux y)) u) (j4 a b);have s:=jG a y (b::z) p;have m:(b::z).length+y.length=z.length+(b::y).length:=(by simp;omega);exact⟨λx t=>s.1 x (r.1 x (q.1 x t)),λx t=>(s.2.1 x t).elim (λh=>(r.2.1 x h).elim (q.2.1 x) L) (λh=>L (m▸h)),λx t=>(s.2.2.1 x t).elim (λh=>(r.2.2.1 x h).elim (λl=>(q.2.2.1 x l).elim E (λo=>L (s.2.2.2 x (r.2.2.2 x o)))) (λo=>L (s.2.2.2 x o))) L,λx t=>s.2.2.2 x (r.2.2.2 x (q.2.2.2 x t))⟩
lemma qe (a b:H)(v:m9 a)(y:m9 b):∀(left right z:Y H)(t:pH×Y (Y H)) (w:H),(lS a b=some w\/lS a (pT b)=some w)->jX (i7 w ((z.reverse++left)++right)) (ji a (left++b::right) z t).1
|[],right,z,t,w,s=>by
  simp only[f8,fc];unfold ji;dsimp only;rw[<- dX];rcases s with q|r
  . rw[<- jZ v y] at q;rw[q];dsimp only;have u:=(iU (i7 w (z.reverseAux right)) t).1;cases j4 a b with|none=>exact (jG a right (b::z) _).1 _ u;|some _=>exact (jG a right (b::z) _).1 _ ((iU _ _).2.1 _ u)
  . rw[<- jZ v ⟨y.2,y.1⟩,<- nG] at r;rw[r];dsimp only;exact (jG a right (b::z) _).1 _ (iU (i7 w (z.reverseAux right)) _).1
|x::p,right,z,t,w,s=>by simp only[eF,ji];simpa[ef,e8] using qe a b v y p right (x::z) _ w s
lemma oz:∀(v z:Y H)(y:pH×Y (Y H)),(∀x,jX x y.1->jX x (ko v z y).1)/\(∀x,x∈(ko v z y).2->x∈y.2\/x.length+1=z.length+v.length)/\(∀x,jX x (ko v z y).1->jX x y.1\/x∈(ko v z y).2)/\(∀x,x∈y.2->x∈(ko v z y).2)
|[],_,_=>⟨λ_=>id,λ_=>E,λ_=>E,λ_=>id⟩
|a::as,z,y=>by
  unfold ko;have t:=jG a as z y;have u:=oz as (a::z) (ji a as z y);have q:z.length+as.length+1=z.length+(a::as).length:=(by simp;omega);have s:(a::z).length+as.length=z.length+(a::as).length:=by simp;omega
  exact⟨λx w=>u.1 x (t.1 x w),λx w=>(u.2.1 x w).elim (λh=>(t.2.1 x h).elim E (λr=>L (by omega))) (λr=>L (s▸r)),λx w=>(u.2.2.1 x w).elim (λh=>(t.2.2.1 x h).elim E (λp=>L (u.2.2.2 x p))) L,λx w=>u.2.2.2 x (t.2.2.2 x w)⟩
lemma s8 (a b:H)(t:m9 a)(u:m9 b):∀(q v y z:Y H)(s:pH×Y (Y H)) (w:H),(lS a b=some w\/lS a (pT b)=some w)->jX (i7 w ((z.reverse++q)++v++y)) (ko (q++a::(v++b::y)) z s).1
|[],v,y,z,s,w,r=>by simp only[f8,fc,ko];exact (oz (v++b::y) (a::z) _).1 _ (by simpa[e8] using qe a b t u v y z s w r)
|x::p,v,y,z,s,w,r=>by simp only[eF,ko];simpa[ef,e8] using s8 a b t u p v y (x::z) _ w r
def qw {y:Y Nat}(M:aG y)(z:pH)(r:Y H):Prop:=lw M r\/∃child,child.length<r.length/\rq M child/\jX child z
lemma qd {z:Y Nat}{M:aG z}{w y:pH}{r:Y H}(v:∀x,jX x w->jX x y)(u:qw M w r):qw M y r:=u.elim E (λ⟨c,hl,hf,hi⟩=>L ⟨c,hl,hf,v c hi⟩)
lemma u6 {Q:Y Nat}(M:aG Q){z:Y H}(o:rq M z)(Z:pH×Y (Y H)):qw M (ko z [] Z).1 z:=by
 classical
 let y (c:H):Nat×Bool:=if V:c∈z then (o c V).2.choose else (0,false);have v (c:H)(g:c∈z):aH M c (y c).1 (y c).2:=(by simpa[y,g] using (o c g).2.choose_spec);by_cases h:(z.map (λc=>(y c).1)).Nodup;{exact E ⟨y,h,λc m=>⟨(o c m).1,v c m⟩⟩};right;obtain⟨k,j,s,a,b,x,n⟩:=collision _ _ h;let u:=k++j++s;have d:a∈z:=(by rw[x];simp);have t:b∈z:=(by rw[x];simp);have i:rq M u:=λc V=>o c (by rw[x];simp[u] at V ⊢;tauto);have f:(k++j++s).length+1<z.length:=by rw[x];simp;omega
 have l:∀w,(lS a b=some w\/lS a (pT b)=some w)->m9 w->aH M w (y a).1 (y a).2->∃child,child.length<z.length/\rq M child/\jX child (ko z [] Z).1:=λw q p r=>⟨i7 w u,by unfold i7;rw[ox];exact f,lU ⟨p,y a,r⟩ i,by rw[x];simpa[u,e8] using s8 a b (o a d).1 (o b t).1 k j s [] Z w q⟩;by_cases e:(y a).2=(y b).2;{obtain⟨w,q,p,r⟩:=paintedMerge (v a d) (n.symm▸e.symm▸v b t) (o a d).1 (o b t).1;exact l w (E q) p r};{have N:(!(y b).2)=(y a).2:=(by cases zv:(y a).2<;>cases zs:(y b).2<;>simp_all);obtain⟨w,q,p,r⟩:=paintedMerge (v a d) (n.symm▸N▸paintedFlip (v b t)) (o a d).1 ⟨(o b t).1.2,(o b t).1.1⟩;exact l w (L q) p r}
lemma n9 {m:Y Nat}(M:aG m):∀(y:Y (Y H)) (z:pH×Y (Y H)) (k:Nat),(∀r∈y,r.length≤k+1)->(∀x∈z.2,x.length≤k)->(∀x,jX x z.1->jX x (j2 y z).1)/\(∀x∈(j2 y z).2,x.length≤k)/\(∀x,jX x (j2 y z).1->jX x z.1\/x∈(j2 y z).2)/\(∀r∈y,rq M r->qw M (j2 y z).1 r)/\(∀x,x∈z.2->x∈(j2 y z).2)
|[],_,_,_,t=>⟨λ_=>id,t,λ_=>E,λ_ s=>(by cases s),λ_=>id⟩
|b::y,z,k,w,t=>by unfold j2;have p:=oz b [] z;have n:=w b dQ;have v:=n9 M y (ko b [] z) k (λr s=>w r (dz _ s)) (λx u=>(p.2.1 x u).elim (t x) (λl=>by simp at l;omega));exact⟨λx u=>v.1 x (p.1 x u),v.2.1,λx u=>(v.2.2.1 x u).elim (λh=>(p.2.2.1 x h).elim E (λo=>L (v.2.2.2.2 x o))) L,λr s q=>(tR s).elim (λj=>by subst j;exact qd v.1 (u6 M q z)) (λo=>v.2.2.2.1 r o q),λx u=>v.2.2.2.2 x (p.2.2.2 x u)⟩
lemma kR {p:Y Nat}(M:aG p){y:pH}{w:Y (Y H)}(z:∀x,jX x y->x∈w/\(rq M x->qw M y x)):∀(n:Nat)(q:Y H),q.length≤n->jX q y->rq M q->∃r∈w,lw M r
|0,q,v,u,_=>by have:q=[]:=List.length_eq_zero_iff.mp (by omega);subst this;exact⟨[],(z [] u).1,λ_=>(0,false),by simp,by simp⟩
|n+1,q,v,u,s=>((z q u).2 s).elim (λt=>⟨q,(z q u).1,t⟩) (λ⟨c,hlt,hfc,hci⟩=>kR M z n c (by omega) hci hfc)
lemma nf {h:Y Nat}(M:aG h):∀(k:Nat)(z:pH)(u o:Y (Y H)),(∀x,jX x z->x∈o\/(x∈u/\(rq M x->qw M z x)))->(∀x∈o,x.length≤k)->(∃q,jX q z/\rq M q)->∃r∈lD k z u o,lw M r
|_,_,_,[],y,_,⟨q,m,v⟩=>by unfold lD;exact kR M (λx t=>(y x t).elim (λp=>nomatch p) id) q.length q (gm _) m v
|0,_,_,a::as,y,w,⟨q,m,v⟩=>by
  unfold lD
  exact kR M (λx t=>by
   rw[dX,f6,eH];rcases y x t with p|⟨i,s⟩;{have g:x=[]:=List.length_eq_zero_iff.mp (Nat.le_zero.mp (w x p));exact⟨E p,λ_=>E (g▸⟨λ_=>(0,false),by simp,by simp⟩)⟩}
   . exact⟨L i,s⟩) q.length q (gm _) m v
|k+1,z,u,a::as,y,w,⟨q,m,v⟩=>by unfold lD;dsimp only;have n:=n9 M (a::as) (z,[]) k w (λ_ t=>by cases t);exact nf M k _ ((a::as).reverseAux u) _ (λx t=>(n.2.2.1 x t).elim (λl=>(y x l).elim (λp=>L ⟨by rw[dX,f6,eH];exact E p,n.2.2.2.1 x p⟩) (λ⟨i,s⟩=>L ⟨by rw[dX,f6];exact L i,λj=>qd n.1 (s j)⟩)) E) n.2.1 ⟨q,n.1 q m,v⟩
lemma uG {w:Y Nat}(M:aG w){b:Y H}(p:rq M b):∃q∈zJ w b,lw M q:=by unfold zJ;dsimp only;obtain⟨u,v,s⟩:=oy M b.length [] [C5 b] (L ⟨C5 b,dQ,wM p⟩);have z:=nH (mC w b.length [] [C5 b]) (Bm,[]);exact nf M (pj (lG _ (Bm,[])).2) _ [] _ (λx t=>E (z.2.2 (λy r=>Qc (s4 y r)) x t)) (λx t=>tv _ x t) ⟨u,z.1 u v,s⟩
open Finset
lemma xn {v k:Nat}{p:Y aI}{y:Y Nat}(s:fP (λc x=>x<4/\iP c v x=true) p y)(z:i6 y≤k):y∈iB v p k:=by induction s generalizing k with|nil=>simp[iB];|@cons c x m y q r o=>simp only[i6] at z;have t:x=0\/k>0:=(by by_cases n:x=0<;>simp_all;omega);have w:i6 y≤(if x==0 then k else k-1):=(by by_cases n:x=0<;>simp_all;omega);apply eD.mpr;refine⟨x,vA q.1,?_⟩;have u:(iP c v x&&(x==0||decide (k>0)))=true:=(by simpa[q.2] using t);simp only[u,gJ];exact Q7 ⟨y,o w,rfl⟩
lemma wu {v:Y aI}{z:Y (Nat×Nat)}{w:Y (Y Nat)}(y:fP (λx c=>c∈iB x.1 v x.2) z w):w∈vM v z:=by induction y with|nil=>simp[vM];|cons u _ t=>exact eD.mpr ⟨_,u,Q7 ⟨_,t,rfl⟩⟩
lemma xm {caps arcs seed slack extra cs}(x:extra≤slack)(Eb:fP (λy c=>c∈iB y.1 (seed++fm extra aI.empty) y.2) caps cs)(z:yJ arcs cs=true)(j:Eo (seed.length+extra) cs=true):cs∈wt caps arcs seed slack:=by apply eD.mpr;refine⟨extra,vA (by omega),Q8 ⟨wu Eb,?_⟩⟩;simpa[z] using j
open Target
open ag
lemma xb (x:aQ)(z:Y aQ):(CR x z).Perm (x::z):=by induction z with|nil=>exact .refl _;|cons y v w=>unfold CR;split;{exact .refl _};{exact (ft y w).trans (fv _ _ _)}
lemma uE (y:Y aQ):(zK y).Perm y:=by induction y with|nil=>exact .refl _;|cons x z w=>exact (xb x (zK z)).trans (ft x w)
open Finset
lemma uY:∀(r w a:Nat),a≤w->a|||w=w->a∈BH r w
|0,w,a,v,y=>by unfold BH;exact Q8 ⟨vA (Nat.lt_succ_of_le v),Q3 y⟩
|_+1,0,a,v,_=>by have s:a=0:=(by omega);subst s;simp[BH]
|k+1,w+1,a,v,y=>by
  have t:(a/2)|||((w+1)/2)=(w+1)/2:=(by apply dy;intro i;have u:=gK (λx=>x.testBit (i+1)) y;rw[fj,eO,eO] at u;rw[fj];exact u);have z:a/2∈BH k ((w+1)/2):=uY k ((w+1)/2) (a/2) (by omega) t;rw[Al];dsimp only;rcases (show a % 2=0\/a % 2=1 by omega) with n|o
  . have s:a=2*(a/2):=(by omega);rw[s];cases p:(w+1).testBit 0 with|true=>simp only[gJ,f6,fO];exact E ⟨a/2,z,rfl⟩;|false=>simp only[dR,gI,fO];exact⟨a/2,z,rfl⟩
  . have q:a.testBit 0=true:=(by simp[Nat.testBit_zero,o]);have p:(w+1).testBit 0=true:=(by have u:=gK (λx=>x.testBit 0) y;rw[fj,q,fT] at u;exact u.symm);have s:a=2*(a/2)+1:=(by omega);rw[s];simp only[p,gJ,f6,fO];exact L ⟨a/2,z,rfl⟩
lemma find?_pred {α:Type}{p:α->Bool}:∀{w:Y α}{x:α},w.find? p=some x->p x=true
|[],_,h=>by cases h
|y::v,x,h=>by simp only[List.find?] at h;cases z:p y with|true=>simp[z] at h;subst h;exact z;|false=>simp[z] at h;exact find?_pred h
lemma qn (n:Nat)(o:Y Nat)(U:O Nat)(s:Nat)(Z:U.card≤s)(Q:∀w∈U,∃a∈(hZ n++o).toFinset∪U,∃b∈(hZ n++o).toFinset∪U,a<w/\b<w/\a|||b=w):∀e v,v.Nodup->v.toFinset⊆U->Bi n (1<<<n) o s e v=true:=by
 intro e
 induction e with
 |zero=>intro v nd k;apply gF.mpr;rw[<- d7 nd];exact (dO k).trans Z
 |succ e ih=>
  intro v nd k;unfold Bi;apply Q2;constructor;{apply gF.mpr;rw[<- d7 nd];exact (dO k).trans Z}
  . dsimp only;have m:∀x,(i2 (1<<<n) x||kY x o)=false->x∉(hZ n++o).toFinset:=by intro x hf hx;have ⟨hp,hme⟩:=dE.mp hf;rw[e7,mU,f6] at hx;rcases hx with hs|he;{have h1:=(l0 n x).mpr (L hs);rw[h1] at hp;cases hp};{have h1:=(ow x o).mpr he;rw[h1] at hme;cases hme}
    cases x0:beq v.length s with
    |true=>
     simp only[gJ,ez];intro w hw;have xz:v.length=s:=Q0 x0;have xs:U.card≤v.toFinset.card:=(by rw[d7 nd,xz];exact Z);have ys:v.toFinset=U:=d5 k xs;obtain⟨a,ma,b,mb,la,lb,val⟩:=Q w (k (e7.mpr hw));have yp:a≠b:=(by intro h;subst h;rw[gA] at val;omega);have p:0<a:=by by_contra h;have h0:a=0:=(by omega);rw[h0,gt] at val;omega
     have q:0<b:=by
      by_contra h;have h0:b=0:=by omega
      have hz:a|||0=a:=dy λi=>by simp
      rw[h0,hz] at val;omega
     have y2:a∈hZ n++(o++v):=(by rw[<- ys] at ma;rw[<- e8,f6];rcases eL.mp ma with h1|h2;{exact E (e7.mp h1)};{exact L (e7.mp h2)});have y1:b∈hZ n++(o++v):=(by rw[<- ys] at mb;rw[<- e8,f6];rcases eL.mp mb with h1|h2;{exact E (e7.mp h1)};{exact L (e7.mp h2)});exact vX y2 y1 yp p la q lb val
    |false=>
     simp only[dR,gI]
     cases eq:iE (1<<<n) (o++v) v none with
     |none=>rfl
     |some w=>
      have hw:w∈v:=(iT (1<<<n) (o++v) v none w eq).resolve_left (λ⟨_,he⟩=>by cases he);obtain⟨a,ma,b,mb,la,lb,val⟩:=Q w (k (e7.mpr hw));have yp:a≠b:=(by intro h;subst h;rw[gA] at val;omega);have p:0<a:=by by_contra h;have h0:a=0:=(by omega);rw[h0,gt] at val;omega
      have q:0<b:=by
       by_contra h;have h0:b=0:=by omega
       have hz:a|||0=a:=dy λi=>by simp
       rw[h0,hz] at val;omega
      have l:b|||a=w:=(by rw[<- val];exact dy λi=>by simp[Nat.testBit_or,gg]);have aw:a|||w=w:=(by rw[<- val,<- fX,gA]);have bw:b|||w=w:=(by rw[<- val,Nat.or_left_comm b a b,gA]);have sa:a∈Fp w:=Q8 ⟨uY 12 w a (by omega) aw,Q2 ⟨Q1 p,Q1 la⟩⟩;have sb:b∈Fp w:=Q8 ⟨uY 12 w b (by omega) bw,Q2 ⟨Q1 q,Q1 lb⟩⟩;have r:∀x y,(m4 (1<<<n) o v x y).Nodup:=(by intro x y;unfold m4;dsimp only;have w0:(if i2 (1<<<n) y||kY y o||kY y v then v else y::v).Nodup:=(by cases hy:(i2 (1<<<n) y||kY y o||kY y v);{simp only[dR,gI,fg];have N:kY y v=false:=(dE.mp hy).2;exact⟨(λh=>by rw[(ow y v).mpr h] at N;cases N),nd⟩};{simp only[gJ];exact nd});cases hx:(i2 (1<<<n) x||kY x o||kY x (if i2 (1<<<n) y||kY y o||kY y v then v else y::v));{simp only[dR,gI,fg];have N:=(dE.mp hx).2;exact⟨(λh=>by rw[(ow x _).mpr h] at N;cases N),w0⟩};{simp only[gJ];exact w0});have t:∀x y,x∈(hZ n++o).toFinset∪U->y∈(hZ n++o).toFinset∪U->(m4 (1<<<n) o v x y).toFinset⊆U:=(by intro x y hx hy z hz;have V:z∈m4 (1<<<n) o v x y:=e7.mp hz;unfold m4 at V;dsimp only at V;have f:∀u,u∈(if i2 (1<<<n) y||kY y o||kY y v then v else y::v)->u∈U:=(by intro u hu;cases xa:(i2 (1<<<n) y||kY y o||kY y v);{simp only[xa,dR,gI,fA] at hu;rcases hu with rfl|hk;{exact (eL.mp hy).resolve_left (m u (dE.mp xa).1)};{exact k (e7.mpr hk)}};{simp only[xa,gJ] at hu;exact k (e7.mpr hu)});cases xp:(i2 (1<<<n) x||kY x o||kY x (if i2 (1<<<n) y||kY y o||kY y v then v else y::v));{simp only[xp,dR,gI,fA] at V;rcases V with rfl|hk;{exact (eL.mp hx).resolve_left (m z (dE.mp xp).1)};{exact f z hk}};{simp only[xp,gJ] at V;exact f z V});have zv:b&&&a∈BH 12 a:=uY 12 a (b&&&a) eX (vI b a);have zz:a&&&b∈BH 12 b:=uY 12 b (a&&&b) eX (vI a b)
      cases xy:beq (v.length+1) s with
      |true=>
       simp only[gJ,f3];have ws:v.length+1=s:=Q0 xy;have wi:a∈hZ n++(o++v)\/b∈hZ n++(o++v):=(by by_cases c:a∈hZ n++(o++v);{exact E c};by_cases d:b∈hZ n++(o++v);{exact L d};exfalso;have vd:a∈U:=(eL.mp ma).resolve_left (λhs=>c (by rw[<- e8];exact dC _ (e7.mp hs)));have v1:b∈U:=(eL.mp mb).resolve_left (λhs=>d (by rw[<- e8];exact dC _ (e7.mp hs)));have vi:a∉v.toFinset:=λhk=>c (by rw[<- e8];exact dq _ (e7.mp hk));have vb:b∉v.toFinset:=λhk=>d (by rw[<- e8];exact dq _ (e7.mp hk));have wj:a∉insert b v.toFinset:=(by intro hm;rcases eg.mp hm with rfl|hk;{exact yp rfl};{exact vi hk});have wv:=dO (insert_subset vd (insert_subset v1 k));rw[hC wj,hC vb,d7 nd] at wv;omega)
       have g:∀{x y:Nat},x∈hZ n->y∈(hZ n++o).toFinset∪U->x∈(hZ n++o).toFinset∪U->0<y->y<w->x<w->x|||y=w->
        q4 n w (λa=>
         let b:=w^^^a
         blt 0 b&&blt b w&&Bi n (1<<<n) o s e (m4 (1<<<n) o v a b)) n=true:=by
        intro x y yz wa xx wg wo wp yb;rw[mU] at yz;unfold ke at yz;obtain⟨i,hi,rfl⟩:=wA yz;rw[fk] at hi;have vk:2^i=1<<< i:=(by rw[eK,gq]);rw[vk] at yb wp xx;have wf:w.testBit i=true:=by rw[<- yb,fj,du];simp
        have wb:w^^^(1<<< i)=y\/y.testBit i=true:=(by cases yy:y.testBit i;{left;apply dy;intro j;rw[<- yb,f7,fj];by_cases zs:i=j;{subst zs;rw[yy,fK,Bool.xor_self]};{rw[iQ zs,fE,Bool.xor_false]}};{exact L rfl});rcases wb with xv|yy
        . refine tn n i hi wf ?_;dsimp only;rw[xv]
          exact Q2 ⟨Q2 ⟨Q1 wg,Q1 wo⟩,ih _ (r (1<<< i) y) (t (1<<< i) y xx wa)⟩
        . exfalso
          have:y=w:=by rw[<- yb];apply dy;intro j;rw[fj];by_cases zs:i=j;{subst zs;simp[yy]};{rw[iQ zs,fE]}
          omega
       rcases wi with y2|y1
       . rcases f6.mp y2 with vg|vh;{exact E (g vg mb ma q lb la val)}
         . right;refine wB ⟨a,vh,Q2 ⟨Q2 ⟨Q2 ⟨Q1 p,Q1 la⟩,Q3 aw⟩,wB ⟨b&&&a,zv,?_⟩⟩⟩;rw[show lor (xor w a) (b&&&a)=b from pD val];exact Q2 ⟨Q2 ⟨Q1 q,Q1 lb⟩,ih _ (r a b) (t a b ma mb)⟩
       . rcases f6.mp y1 with v2|va;{exact E (g v2 ma mb p la lb l)}
         . right;refine wB ⟨b,va,Q2 ⟨Q2 ⟨Q2 ⟨Q1 q,Q1 lb⟩,Q3 bw⟩,wB ⟨a&&&b,zz,?_⟩⟩⟩;rw[show lor (xor w b) (a&&&b)=a from pD l];exact Q2 ⟨Q2 ⟨Q1 p,Q1 la⟩,ih _ (r b a) (t b a mb ma)⟩
      |false=>
       simp only[dR,gI];rcases Nat.lt_or_gt_of_ne yp with vc|v0
       . refine wB ⟨a,sa,wB ⟨b&&&a,zv,?_⟩⟩;rw[show lor (xor w a) (b&&&a)=b from pD val];exact Q2 ⟨Q2 ⟨Q1 vc,Q1 lb⟩,ih _ (r a b) (t a b ma mb)⟩
       . refine wB ⟨b,sb,wB ⟨a&&&b,zz,?_⟩⟩;rw[show lor (xor w b) (a&&&b)=a from pD l];exact Q2 ⟨Q2 ⟨Q1 v0,Q1 la⟩,ih _ (r b a) (t b a mb ma)⟩
open a8 ao
variable {N:Nat} {D:au N} (S:D.aA)
def yL (x g:Fin N):Prop:=D.bT g=false/\∃p∈D.aW g,D.n {x} p=true
lemma uI {x g:Fin N}(w:yL (D:=D) x g):g∉D.c:=by intro y;obtain⟨_,p,z,_⟩:=w;simp[D.bV g y] at z
lemma C4 (T:O (Fin N)){v:Nat}(Z:S.bQ≤T.card+v)(q:∀t∈T,2≤D.R t){x:Fin N}(n:x∈D.c)(y:O (Fin N))(m:∀g∈y,yL (D:=D) x g):y.card≤1+(S.U x∩T).card+v:=by
 classical
 let A:=S.U x;let J:=y∩A;let L:=ic D.aW A;have r (g:Fin N)(f:g∈J):g∈(S.U x).erase x/\2≤(D.aW g∩S.U x).card:=(by obtain⟨i,w⟩:=Q9 f;have h:=m g i;have z:=uI h;have j:g≠x:=λc=>z (c▸n);have o:=S.t.mp w;rw[D.S _ _ z] at o;have all:D.aW g⊆S.U x:=(by simp[h.1] at o;intro p mp;exact S.t.mpr (o p mp));exact⟨h7.mpr ⟨j,w⟩,by rw[Finset.inter_eq_left.mpr all,D.V _ z]⟩);have s:=wd S T Z q n J r;have u:y \ A⊆L:=(by intro g i;obtain⟨e,k⟩:=gZ.mp i;obtain⟨_,p,mp,o⟩:=m g e;simpa[L,ic] using (show g∉A/\∃p∈A,p∈D.aW g from ⟨k,p,S.t.mpr o,mp⟩));have d:=dO u;have l:=Finset.card_sdiff_add_card_inter y A;change L.card+(y∩A).card≤_ at s;omega
lemma Ai {x g w:Fin N}(v:x∈D.c)(z:D.v x w)(u:yL (D:=D) x g):g=w:=by obtain⟨s,p,mp,r⟩:=u;have y:=(D.EA v z p).mp r;rcases D.Da (D.A5 x) p y with last|⟨q,t⟩;{rw[last] at mp;exact D.uz z.1 mp};{have o:=D.uz t.1 mp;rw[o,t.2] at s;contradiction}
lemma yA {x w:Fin N}(u:x∈D.c)(z:D.v x w)(t:O (Fin N))(h:∀g∈t,yL (D:=D) x g):t.card≤1:=by have y:t⊆{w}:=(by intro g v;simpa using Ai u z (h g v));simpa using dO y
end Target.a7
namespace Target.a7
open G4
open a8 Finset ao
variable {N:Nat} {D:au N} (S:D.aA)
def sX (x y:Fin N):Prop:=D.n {x} (D.T y)=true
lemma AW {x:Fin N}(t:x∈D.c)(w:Fin N)(o:w∈S.U x):D.bU x w\/D.T x≤w:=by induction w using (measure (λy:Fin N=>y.val)).wf.induction with|h w n=>{by_cases q:w=x;{exact E (q▸.refl)};obtain⟨p,u⟩:=S.kh t w o q;obtain⟨mp,s⟩:=Q9 u;rcases n p (D.D mp) s with z|le;{rcases D.Da (D.A5 x) p z with v|⟨g,r⟩;{exact L (v▸(D.D mp).le)};{exact E (z.tail ((D.uz r.1 mp)▸r))}};{exact L (le.trans (D.D mp).le)}}
include S in
lemma zy {x y:Fin N}(w:x∈D.c)(v:sX (D:=D) x y):D.T x≤D.T y:=by rcases AW S w _ (S.t.mpr v) with z|u;{exact le_of_eq (D.lO z (D.A5 y).1)};{exact u}
lemma zx {x y z:Fin N}(t:sX (D:=D) x y)(r:sX (D:=D) y z):sX (D:=D) x z:=by by_cases w:D.bU y (D.T z);{have s:=D.lO w (D.A5 z).1;simpa[sX,<-s] using t};{have p:({x}:O (Fin N))⊆{x,y}:=(by simp);have q:({y}:O (Fin N))⊆{x,y}:=(by simp);have u:D.n {x,y} (D.T y)=D.n {x} (D.T y):=(D.Cb p _ t).trans t.symm;have s:=D.ol (P:={x,y}) (Q:={x}) (D.A5 y) (λv _ ne=>by simp[ne]) u w;exact s.symm.trans (D.Cb q _ r)}
end Target.a7
namespace Target.a7
open G4
open a8 Finset ad Target
lemma D4 {n g z u v w}:(v,w)∈n6 n g z u<->v<n/\w<n/\v≠w/\u.testBit v=false/\jn n g z u v w=true:=by
 simp only[n6,eD,dU,fk];constructor
 . rintro⟨a,s,b,t,x⟩;split at x
   next hit=>
    obtain⟨rfl,rfl⟩:a=v/\b=w:=by simpa using x
    have y:=hit;simp only[eA,bne_iff_ne,ed] at y;exact⟨s,t,y.1.1,y.1.2,y.2⟩
   next=>contradiction
 . rintro⟨s,t,q,r,yr⟩;exact⟨v,s,w,t,by simp[q,r,yr]⟩
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
abbrev zb (a:K.Q):=S.iM (K.P.c a)
abbrev nt (a b:K.Q):=sX (D:=D) (K.P.c a) (K.P.c b)
lemma jL {v:K.Q}:K.P.W.testBit v.val=false<->zb K v:=by
 classical
 have z:=K.P.D9 v;cases h:K.P.W.testBit v.val<;>simp_all [zb]
lemma yr {a b:K.Q}(y:zb K b)(p:nt K a b):jn (J K.bi).length (ro K.bi true) (ro K.bi false) K.P.W a.val b.val=true:=by have o:(!K.P.W.testBit b.val)=true:=(by simp[(jL K).mpr y]);apply Q2 ⟨o,wR ?_⟩;intro j q;let t:K.Q:=⟨j,Q4 q⟩;by_cases s:qB (ro K.bi true) b.val j=true;{have x:=(K.P.Bg b t).mp (K.Es (w:=t) s);have u:K.P.y a t:=S.yS (K.P.K b) p _ x;have n:a.val≠j:=(by intro h;have m:a=t:=gM h;exact S.os (K.P.K a) (m▸u));have r:qB (ro K.bi false) a.val j=false:=(by apply tP;intro z;have h:=K.Es (i1:=false) (v:=a) (w:=t) z;rw[(K.P.Bg a t).mpr u] at h;contradiction);simp[s,mB,n,r]};{simp[s]}
def im:aO:=by
 classical
 let n:=(J K.bi).length
 exact (n6 n (ro K.bi true) (ro K.bi false) K.P.W).filter λ(v,w)=>
  if vi:v<n then if wi:w<n then decide (nt K ⟨v,vi⟩ ⟨w,wi⟩) else false else false
lemma jC {a b:K.Q}:(a.val,b.val)∈im K<->a≠b/\zb K a/\zb K b/\nt K a b:=by
 classical
 simp only[im,f4,D4,fY a.isLt,fY b.isLt,e9];have q:=K.P.D9 a;have r:=K.P.D9 b;constructor;{rintro⟨⟨_,_,x,v,u⟩,U⟩;have z:=(vB u).1;exact⟨λw=>x (gK Fin.val w),(jL K).mp v,(jL K).mp (by simpa using z),U⟩};{rintro⟨x,s,t,y⟩;exact⟨⟨a.isLt,b.isLt,λw=>x (gM w),(jL K).mpr s,yr K t y⟩,y⟩}
lemma l7 {v w:Nat}(h:(v,w)∈im K):v<(J K.bi).length/\w<(J K.bi).length:=by obtain⟨y,_⟩:=Q5 h;have z:=D4.mp y;exact⟨z.1,z.2.1⟩
lemma Ff:im K∈Dp K.bi K.P.W:=by
 classical
 apply Q8;constructor;{exact List.mem_sublists.mpr (dN ..)};{apply wR;rintro⟨v,w⟩ edge;obtain⟨i,j⟩:=l7 K edge;let a:K.Q:=⟨v,i⟩;let b:K.Q:=⟨w,j⟩;obtain⟨n,f,d,p⟩:=(jC K (a:=a) (b:=b)).mp edge;have r {x y:K.Q}(h:nt K x y)(s:x≠y):D.T (K.P.c x)<D.T (K.P.c y):=lt_of_le_of_ne (zy S (K.P.K x) h) (λl=>s (K.P.V l));apply Q2;constructor;{simp only[ed,e6];intro m;obtain⟨_,_,_,q⟩:=(jC K (a:=b) (b:=a)).mp (dp.mp m);exact (not_lt_of_ge (r p n).le) (r q n.symm)};{apply wR;rintro⟨x,y⟩ elem;by_cases l:x=w;{subst x;obtain⟨_,k⟩:=l7 K elem;let c:K.Q:=⟨y,k⟩;obtain⟨s,_,g,u⟩:=(jC K (a:=b) (b:=c)).mp elem;have o:a≠c:=(by intro e;exact (ne_of_lt ((r p n).trans (r u s))) (gK (λt:K.Q=>D.T (K.P.c t)) e));have z:=(jC K (a:=a) (b:=c)).mpr ⟨o,f,g,zx p u⟩;simpa using (dp.mpr z)};{simp[l]}}}
end Target.a7
namespace Target.a7
open G4
open a8 Finset ad Target
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
def pk:O K.Q:=by classical exact univ.filter (zb K)
def lC:O (Fin N):=(pk K).image (D.T ∘ K.P.c)
lemma sJ {t:Fin N}(m:t∈lC K):2≤D.R t:=by
 classical
 obtain⟨v,z,rfl⟩:=Qb m;exact (vR z).2
lemma oK (_bound:S.bQ≤6):6≤(lC K).card+bM (J K.bi).length K.P.W:=by
 classical
 let n:=(J K.bi).length;let p (i:Nat):= !K.P.W.testBit i;let y:=(List.range n).filter p;have v:y.toFinset=(pk K).image Fin.val:=(by ext i;constructor;{intro h;have w:=Q5 (e7.mp h:i∈y);let q:K.Q:=⟨i,Q4 w.1⟩;apply gX.mpr;refine⟨q,Q6 ⟨h8 _,(jL K).mp ?_⟩,rfl⟩;simpa[p,q] using w.2};{intro h;obtain⟨q,m,rfl⟩:=Qb h;apply e7.mpr;apply Q8;exact⟨vA q.isLt,by simp[p,(jL K).mpr (mem_filter.mp m).2]⟩});have x:y.Nodup:=(eN (n:=n)).filter _;have z:6≤jY n K.P.W+bM n K.P.W:=(by unfold bM;omega);change 6≤(List.range n).countP p+bM (J K.bi).length K.P.W at z;rw[d6] at z;change 6≤y.length+bM (J K.bi).length K.P.W at z;rw[<-d7 x,v,h9 _ eo] at z;simpa only [lC,h9 _ K.P.V] using z
lemma u9:∀r:Fin 6,∃c:Fin 6,wY r.val c.val=true:=by decide +kernel
lemma uc:∀c:Fin 6,∃r:Fin 6,wY r.val c.val=true:=by decide +kernel
lemma z3 {N:Nat}{D:au N}{S:D.aA}(K:aD S)(a:K.Q):∃b:K.Q,K.P.y a b:=by let v:=K.nn a;have x:K.w v=a:=K.m6 a;by_cases y:v.val<6;{let r:Fin 6:=⟨v.val,y⟩;have w:v=gn 6 r:=gM rfl;obtain⟨c,z⟩:=u9 r;refine⟨K.w (gG 6 c),?_⟩;rw[<- x,w];exact (K.kk _ _).mpr ((K.V r c).mpr z)};{let c:Fin 6:=⟨v.val-6,by have:=v.isLt;omega⟩;have u:v=gG 6 c:=(by apply gM;simp[c];omega);obtain⟨r,z⟩:=uc c;refine⟨K.w (gn 6 r),?_⟩;rw[<- x,u];exact (K.kk _ _).mpr (S.z ((K.V r c).mpr z))}
lemma wU (_cap:S.bQ≤6)(a:K.Q):∃b:K.Q,K.P.y a b:=z3 K a
lemma wF (t:S.bQ≤6)(a:K.Q)(z:O (Fin N))(r:∀g∈z,yL (D:=D) (K.P.c a) g):z.card≤ iR (J K.bi).length K.P.W (im K) a.val:=by
 classical
 by_cases o:zb K a;{let W:O K.Q:=(pk K).filter λb=>nt K a b;have s:S.U (K.P.c a)∩lC K=W.image (D.T ∘ K.P.c):=(by ext w;constructor;{intro m;obtain⟨v,V,rfl⟩:=Qb (Q9 m).2;exact gX.mpr ⟨v,Q6 ⟨V,S.t.mp (Q9 m).1⟩,rfl⟩};{intro m;obtain⟨v,Q,rfl⟩:=Qb m;obtain⟨f,c⟩:=vR Q;exact gY.mpr ⟨S.t.mpr c,gX.mpr ⟨v,f,rfl⟩⟩});have x:=C4 S (lC K) (t.trans (oK K t)) (λ_ h=>sJ K h) (K.P.K a) z r;rw[s,h9 _ K.P.V] at x;let l:=(im K).filter λd=>d.1==a.val;have n:(W.erase a).image (λb=>(a.val,b.val))⊆l.toFinset:=(by intro p h;obtain⟨b,hb,rfl⟩:=Qb h;obtain⟨Z,k⟩:=h7.mp hb;obtain⟨br,U⟩:=vR k;have pG:=(jC K (a:=a) (b:=b)).mpr ⟨Z.symm,o,(vR br).2,U⟩;exact e7.mpr (Q8 ⟨pG,by simp⟩));have u:dV (λb:K.Q=>(a.val,b.val)):=λ_ _ h=>gM (gK Prod.snd h);have i:=(dO n).trans l.toFinset_card_le;rw[h9 _ u] at i;have q:W.card≤(W.erase a).card+1:=(by by_cases ha:a∈W<;>simp[ha,Finset.card_erase_of_mem];omega);unfold iR;rw[(jL K).mpr o,d6];change z.card≤2+bM (J K.bi).length K.P.W+l.length;omega};{have no:K.P.W.testBit a.val=true:=(K.P.D9 a).mpr o;have y:=wU K t a;obtain⟨b,j⟩:=y;obtain⟨e,ex⟩:=S.yk (K.P.K a) o (K.P.K b) j;have i:=yA (K.P.K a) ex z r;simp[iR,no];omega}
def vF:=(List.range (J K.bi).length).map (iR (J K.bi).length K.P.W (im K))
lemma Fa (a:K.Q):(vF K).getD a.val 0=iR (J K.bi).length K.P.W (im K) a.val:=by rw[dB _ _ (by simp[vF])];simp[vF]
def jV (z:S.bQ≤6):aG (vF K) where
 side:=Ae S K.P.c
 c:=nK S K.P.c
 cV:=nL S K.P.c (vF K) (by
  intro v u x;rw[Fa];apply wF K z v u;intro g y;obtain⟨p,h⟩:=x g y
  exact⟨h.1,p,h.2.1,h.2.2.1⟩)
end Target.a7
namespace Target.a7
open G4
open Target
open aj (q j raw kW i9 i0)
open a8
lemma uN (m:a9.aM)(b:Nat):aj.phys m b=BX m b:=by apply dy;intro i;apply uS;rw[BX,ad.zg];simp only[aj.phys,q,aj.sU,eA,e9];by_cases z:i<36;{have y:i/6<6:=(by omega);simp[z,Nat.mod_eq_of_lt y]};{simp[z]}
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
lemma sQ {g p:Fin N}(z:p∈D.aW g)(y:D.bT g=false)(b:Nat)(x:∀q:K.Q,b.testBit q.val=D.n {K.P.c q} p):raw K p=BX K.bi b:=(aj.Ap K z y b x).trans (uN _ _)
lemma xV (f:Fin 6->Fin 6->Bool):q f≠0<->∃r c,f r c=true:=by constructor;{contrapose!;intro none;have v:f=λ_ _=>false:=(by funext r c;simpa using none r c);rw[v];exact aj.wI};{rintro⟨r,c,y⟩ no;let k:=6*r.val+c.val;have x:=gK (λn:Nat=>n.testBit k) no;have z:k<36:=(by dsimp[k];omega);have w:(⟨k/6 % 6,gH _ (by decide)⟩:Fin 6)=r:=(by ext;dsimp[k];omega);have u:(⟨k % 6,gH _ (by decide)⟩:Fin 6)=c:=(by ext;dsimp[k];omega);simp only[q,aj.sU,eB,z,decide_true,fF,w,u,y] at x;contradiction}
lemma rO {g p:Fin N}(z:p∈D.aW g)(x:D.bT g=false):raw K p≠0<->∃q:K.Q,D.n {K.P.c q} p=true:=by rw[raw,xV];constructor;{rintro⟨r,c,y⟩;simp only[f3] at y;rcases y with a|b;{exact⟨_,(aj.jS K z x (gn 6 r)).symm.trans a⟩};{exact⟨_,(aj.jS K z x (gG 6 c)).symm.trans b⟩}};{rintro⟨q,y⟩;let j:=K.nn q;have val:D.n {K.n j} p=true:=y;by_cases w:j.val<6;{let r:=(⟨j.val,w⟩:Fin 6);have e:gn 6 r=j:=gM rfl;exact⟨r,0,dI.mpr (E (by simpa[aD.re,e] using val))⟩};{let c:=(⟨j.val-6,by have:=j.isLt;omega⟩:Fin 6);have e:gG 6 c=j:=(by apply gM;simp[c];omega);refine⟨0,c,dI.mpr (L ?_)⟩;change D.n {K.n (gG 6 c)} p=true;rw[e];exact val}}
lemma En (g:Fin N):g∈aj.cT K<->∃q:K.Q,yL (D:=D) (K.P.c q) g:=by simp only[aj.cT,ei,Finset.mem_univ,true_and];constructor;{rintro⟨gate,y,h⟩;have w:=i0 K gate;rcases h with h|h;{have z:(i9 K g).1∈D.aW g:=(by rw[w];simp);obtain⟨q,x⟩:=(rO K z y).mp h;exact⟨q,y,_,z,x⟩};{have z:(i9 K g).2∈D.aW g:=(by rw[w];simp);obtain⟨q,x⟩:=(rO K z y).mp h;exact⟨q,y,_,z,x⟩}};{rintro⟨q,h⟩;have gate:=uI h;obtain⟨y,p,z,x⟩:=h;have v:=(rO K z y).mpr ⟨q,x⟩;refine⟨gate,y,?_⟩;rw[i0 K gate] at z;simp only[eg,dD] at z;rcases z with rfl|rfl;{exact E v};{exact L v}}
end Target.a7
namespace Target.a7
open G4
open a8 Finset ad Target aj
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
def X (g:Fin N)(o:Bool):Fin N:=let z:=i9 K g;if zc D g z.1=o then z.1 else z.2
lemma o2 {g:Fin N}(v:g∉D.c)(o:Bool):X K g o∈D.aW g/\zc D g (X K g o)=o/\X K g (!o)≠X K g o/\D.aW g={X K g o,X K g (!o)}:=by
 classical
 let a:=(i9 K g).1;let b:=(i9 K g).2;have z:D.aW g={a,b}:=i0 K v;have y:a≠b:=(by intro q;have w:=D.V g v;simp[z,q] at w);have r:a∈D.aW g:=(by rw[z];simp);have t:b∈D.aW g:=(by rw[z];simp);have u:=l9 (D:=D) r t y;change (if zc D g a=o then a else b)∈D.aW g/\_
 cases x:zc D g a<;>cases o <;>
  simp[X,<-show (i9 K g).1=a from rfl,<-show (i9 K g).2=b from rfl] at *
 all_goals simp_all [eW]
 all_goals exact λe=>y e.symm
lemma xt {g:Fin N}(y:g∉D.c)(t:D.bT g=false)(v:K.Q)(o:Bool):Ae S K.P.c g.val v.val o=true<->D.n {K.P.c v} (X K g o)=true/\D.n {K.P.c v} (X K g (!o))=false:=by rw[vK];have ⟨pa,ca,ne,aW⟩:=o2 K y o;have ⟨pb,cb,_,_⟩:=o2 K y (!o);constructor;{rintro⟨p,h,w⟩;have z:=h.2.1;rw[aW,eg,dD] at z;have s:p=X K g o:=z.resolve_right (by intro e;rw[e,cb] at w;cases o<;>contradiction);subst p;exact⟨h.2.2.1,h.2.2.2 _ pb ne⟩};{rintro⟨u,no⟩;refine⟨_,⟨t,pa,u,?_⟩,ca⟩;intro p z x;rw[aW,eg,dD] at z;exact (z.resolve_left x)▸no}
def lF (a b:Bool):Nat:=(if a then 1 else 0)+(if b then 2 else 0)
def i1 (g:Fin N×Bool)(v:K.Q):Nat:=lF (D.n {K.P.c v} (X K g.1 g.2)) (D.n {K.P.c v} (X K g.1 (!g.2)))
lemma vf (g:Fin N×Bool)(v:K.Q):(i1 K g v).testBit 0=D.n {K.P.c v} (X K g.1 g.2)/\(i1 K g v).testBit 1=D.n {K.P.c v} (X K g.1 (!g.2))/\i1 K g v<4:=by
 unfold i1
 cases D.n {K.P.c v} (X K g.1 g.2) <;>
  cases D.n {K.P.c v} (X K g.1 (!g.2))<;>decide
lemma mu {g:Fin N}(z:g∉D.c)(y:D.bT g=false)(v:K.Q)(o:Bool):(Ae S K.P.c g.val v.val o=true<->i1 K (g,o) v=1)/\(Ae S K.P.c g.val v.val (!o)=true<->i1 K (g,o) v=2):=by
 rw[xt K z y v o,xt K z y v (!o)];simp only[Bool.not_not,i1]
 cases D.n {K.P.c v} (X K g o) <;>
  cases D.n {K.P.c v} (X K g (!o))<;>decide
lemma ud {g:Fin N×Bool}(z:g.1∉D.c)(x:D.bT g.1=false)(v:K.Q):i1 K g v≠0<->yL (D:=D) (K.P.c v) g.1:=by obtain⟨t,_,_,y⟩:=o2 K z g.2;unfold yL i1;simp only[x,true_and,y,eg,dD];constructor;{intro h;by_cases l:D.n {K.P.c v} (X K g.1 g.2)=true;{exact⟨_,E rfl,l⟩};{refine⟨_,L rfl,?_⟩;cases r:D.n {K.P.c v} (X K g.1 (!g.2))<;>simp_all [lF]}};{rintro⟨p,u,w⟩;rcases u with rfl|rfl<;>simp[lF,w]}
lemma wh {b:Nat}{v:K.Q}{g:Fin N}{p:Fin N}(q:p∈D.aW g)(m:D.bT g=false)(u:∀a:K.Q,b.testBit a.val=true->D.n {K.P.c a} p=true)(s:(Bf (J K.bi).length (im K) b).testBit v.val=true):D.n {K.P.c v} p=true:=by rcases dI.mp (by simpa only [Bf,fj] using s) with o|t;{exact u v o};{obtain⟨_,x⟩:=zg.mp t;obtain⟨⟨i,j⟩,pG,n⟩:=eC.mp x;obtain⟨r,y⟩:=vB n;have l:i=v.val:=gE.mp r;subst i;let w:K.Q:=⟨j,(l7 K pG).2⟩;have z:=((jC K (a:=v) (b:=w)).mp pG).2.2.2;exact ao.jm z q m (u w y)}
lemma BN {g:Fin N}(z:g∉D.c)(t:D.bT g=false){u:Bool}{x:S.bQ≤6}{c:H}(h:aH (jV K x) c g.val u)(v:K.Q):iP (pK (J K.bi).length (im K) c) v.val (i1 K (g,u) v)=true:=by let n:=(J K.bi).length;have o (w:K.Q)(p:c.c.testBit w.val=true):i1 K (g,u) w=1:=(mu K z t w u).1.mp (h.left _ p);have q (w:K.Q)(p:c.n.testBit w.val=true):i1 K (g,u) w=2:=(mu K z t w u).2.mp (h.right _ p);have left (p:(Bf n (im K) c.c).testBit v.val=true):(i1 K (g,u) v).testBit 0=true:=(by rw[(vf K (g,u) v).1];apply wh K (o2 K z u).1 t _ p;intro w s;rw[<-(vf K (g,u) w).1,o w s];decide);have right (p:(Bf n (im K) c.n).testBit v.val=true):(i1 K (g,u) v).testBit 1=true:=(by rw[(vf K (g,u) v).2.1];apply wh K (o2 K z (!u)).1 t _ p;intro w s;rw[<-(vf K (g,u) w).2.1,q w s];decide);have l (p:c.D.testBit v.val=true):i1 K (g,u) v≠1:=(by intro r;have y:=(mu K z t v u).1.mpr r;exact dS ((h.D _ p).symm.trans y));have m (p:c.K.testBit v.val=true):i1 K (g,u) v≠2:=(by intro r;exact dS ((h.n _ p).symm.trans ((mu K z t v u).2.mpr r)));simp only[iP,pK,eA,f3,ed,gE,bne_iff_ne];simp only[n] at left right;grind
open a8 Finset ad Target aj ag
def kA (z:Y (Fin N×Bool)):Y (Y Nat):=List.ofFn (λv:K.Q=>z.map λg=>i1 K g v)
lemma oQ (z:Y (Fin N×Bool))(v:K.Q):(kA K z).getD v.val []=z.map (λg=>i1 K g v):=by rw[dB _ _ (by simp[kA])];simp[kA]
lemma mE (z:Y (Fin N×Bool))(v:K.Q)(j:Fin z.length):((kA K z).getD v.val []).getD j.val 0=i1 K z[j.val] v:=by rw[oQ,dB _ _ (by simp)];simp
lemma o0 (z:Y (Fin N×Bool)):((kA K z).head?.getD []).length=z.length:=by have y:=(K.w 0).isLt;have x:0<(J K.bi).length:=(by omega);have e:=oQ K z ⟨0,x⟩;simpa[List.getD_eq_getElem?_getD,List.head?_eq_getElem?] using gK List.length e
lemma yq (w:Y (Fin N×Bool))(s:∀g∈w,g.1∈cT K):(Target.a7.phys K.bi (kA K w)).Perm (w.map (λg=>kW K g.1)):=by let z:=kA K w;have r (j:Fin w.length):(let (a,b):=AS z j.val;z6 (BX K.bi a,BX K.bi b))=kW K w[j.val].1:=(by let g:=w[j.val].1;let o:=w[j.val].2;have t:=s w[j.val] (eI j.isLt);obtain⟨q,i,_⟩:=(vR t).2;let e:=(AS z j.val).1;let f:=(AS z j.val).2;have k:z.length=(J K.bi).length:=(by simp[z,kA]);have c:raw K (X K g o)=BX K.bi e:=(by apply sQ K (o2 K q o).1 i;intro v;apply uS;change (tS z.length _).testBit v.val=true<->_;rw[zg,k,mE];simp[v.isLt,(vf K w[j.val] v).1,o]);have d:raw K (X K g (!o))=BX K.bi f:=(by apply sQ K (o2 K q (!o)).1 i;intro v;apply uS;change (tS z.length _).testBit v.val=true<->_;rw[zg,k,mE];simp[v.isLt,(vf K w[j.val] v).2.1,o]);change z6 (BX K.bi e,BX K.bi f)=kW K g;rw[<-c,<-d];have u:=zH K g;by_cases h:zc D g (i9 K g).1=o;{have Z:zc D g (i9 K g).1≠ !o:=(by rw[h];cases o<;>decide);simp[z6,kW,X,h,min_eq_left u,max_eq_right u]};{have p:zc D g (i9 K g).1= !o:=(by have l (x y:Bool):x≠y->x= !y:=(by cases x<;>cases y<;>decide);exact l _ _ h);simp[z6,kW,X,p,min_eq_right u,max_eq_left u]});unfold Target.a7.phys;rw[o0];apply (uE _).trans;apply List.Perm.of_eq;apply Qf;{simp};{intro j V m;have n:j<w.length:=(by simpa using m);simpa[eE,z] using r ⟨j,n⟩}
end Target.a7
namespace Target.a7
open G4
open a8 ad Target aj ao
lemma AH (a b c d:Bool)(y:a=true->c=true)(z:b=true->d=true):lF a b&&&lF c d=lF a b:=by revert a b c d;decide +kernel
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
lemma yX (y:Y (Fin N×Bool))(z:∀g∈y,g.1∈cT K):yJ (im K) (kA K y)=true:=by apply wR;rintro⟨i,j⟩ pG;let a:K.Q:=⟨i,(l7 K pG).1⟩;let b:K.Q:=⟨j,(l7 K pG).2⟩;have v:=((jC K (a:=a) (b:=b)).mp pG).2.2.2;change (((kA K y).getD b.val []).zip ((kA K y).getD a.val [])).all _=true;rw[oQ,oQ];induction y with|nil=>simp;|cons gate j6 q=>have s:=z gate (by simp);obtain⟨w,r,_⟩:=(vR s).2;have t:=jm v (o2 K w gate.2).1 r;have u:=jm v (o2 K w (!gate.2)).1 r;have step:i1 K gate b&&&i1 K gate a=i1 K gate b:=AH _ _ _ _ t u;have x:=q (λg p=>z g (by simp[p]));simp[step,x]
lemma v7 (w:Y (Fin N×Bool))(y:∀g∈w,g.1∈cT K):Eo w.length (kA K w)=true:=by apply wR;intro j m;have x:=Q4 m;let gate:=w[j]'x;have r:gate.1∈cT K:=y gate (eI x);obtain⟨q,n⟩:=(En K gate.1).mp r;have o:=uI n;obtain⟨_,p,v,z⟩:=n;have u:=(o2 K o gate.2).2.2.2;rw[u,eg,dD] at v;let sC:=w.map λg=>i1 K g q;have t:sC∈kA K w:=List.mem_ofFn.mpr ⟨q,rfl⟩;apply wB;refine⟨sC,t,?_⟩;have s:sC.getD j 0=i1 K gate q:=(by rw[dB _ _ (by simpa[sC] using x)];simp[sC,gate]);rw[s];apply bne_iff_ne.mpr;intro zero;rcases v with left|right;{rw[left] at z;have e:=(vf K gate q).1;rw[z,zero] at e;contradiction};{rw[right] at z;have e:=(vf K gate q).2.1;rw[z,zero] at e;contradiction}
end Target.a7
namespace Target.a7
open G4
open a8 Finset ad Target aj
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
lemma wy {A:Type}(f:A->Nat)(z:Y A):i6 (z.map f)=(z.filter (λa=>f a !=0)).length:=by induction z with|nil=>rfl;|cons a z y=>by_cases zero:f a=0<;>simp[i6,zero,y,fQ]
lemma oY (z y:Y Nat):i6 (z++y)=i6 z+i6 y:=by induction z with|nil=>simp[i6];|cons a z x=>simp[i6,x,Nat.add_assoc]
lemma zp (x:S.bQ≤6)(t:Y (Fin N×Bool))(m:(t.map Prod.fst).Nodup)(y:∀g∈t,g.1∈cT K)(v:K.Q):i6 (t.map (λg=>i1 K g v))≤ iR (J K.bi).length K.P.W (im K) v.val:=by
 classical
 let w:=(t.filter (λg=>i1 K g v !=0)).map Prod.fst;have z:w.Nodup:=m.sublist (dN.map Prod.fst);have u (g:Fin N)(s:g∈w.toFinset):yL (D:=D) (K.P.c v) g:=(by obtain⟨p,r,rfl⟩:=wA (e7.mp s:g∈w);obtain⟨l,o⟩:=Q5 r;obtain⟨n,q,_⟩:=(vR (y p l)).2;exact (ud K n q v).mp (bne_iff_ne.mp o));have h:=wF K x v w.toFinset u;rw[d7 z] at h;simpa[wy,w] using h
def mt (c:aI)(v:Nat):Bool:=(c.K|||c.D).testBit v
lemma mO (v:Nat){r:Y aI}{u:Y Nat}(o:fP (λt x=>iP t v x=true) r u):yu r v≤ i6 u:=by induction o with|nil=>simp[yu,i6];|@cons a x as u y q p=>have z:mt a v=true->x≠0:=(by intro s zero;subst x;simp[iP] at y;simp[mt,Nat.testBit_or,y] at s);change (a::as).countP (λc=>mt c v)≤_;simp only[eP,i6];change as.countP (λc=>mt c v)≤_ at p;by_cases empty:x=0;{have no:mt a v=false:=tP (λh=>z h empty);simp[no,empty,p]};{cases w:mt a v<;>simp[empty]<;>omega}
lemma C0 (w:Y (Fin N×Bool))(z:∀g∈w,g.1∈cT K):w.length≤((List.ofFn λv:K.Q=>i6 (w.map (λg=>i1 K g v))):Y Nat).sum:=by
 induction w with
 |nil=>simp[i6]
 |cons g w o=>
  have r:=z g dQ;obtain⟨v,s⟩:=(En K _).mp r;obtain⟨p,q,_⟩:=(vR r).2;have y:=(ud K p q v).mpr s;have u:=o (λx h=>z x (dz _ h));simp only[eG,fB,i6,List.sum_ofFn] at u ⊢;rw[Finset.sum_add_distrib]
  have t:(1:Nat)≤∑ i:K.Q,if i1 K g i==0 then 0 else 1:=by
   exact le_trans (by simp[y]:1≤(if i1 K g v==0 then 0 else 1))
    (Finset.single_le_sum (f:=λi=>if i1 K g i==0 then 0 else 1) (λ_ _=>go _) (h8 v))
  simpa[fQ] using Nat.add_le_add t u
structure aJ (cuts:Y H) where
 n:Y (Fin N×Bool)
 D:Y (Fin N×Bool)
 V:((n++D).map Prod.fst).Nodup
 S:((n++D).map Prod.fst).Perm (lH K)
 cT:∀g∈n++D,g.1∈aj.cT K
 cU:∀v:K.Q,
   fP (λc g=>iP (pK (J K.bi).length (im K) c) v.val (i1 K g v)=true) cuts n
lemma E1 {y2:S.bQ≤6}{w:Y H}(yp:lw (jV K y2) w)(Z:∀c∈w,∃v:K.Q,i4 v.val c=true):Nonempty (aJ K w):=by
 classical
 obtain⟨t,e,a⟩:=yp;have j (c:H)(mc:c∈w):∃g:Fin N,g.val=(t c).1/\g∈cT K:=(by obtain⟨v,zz⟩:=Z c mc;have pa:=(a c mc).2;have U:∃o,Ae S K.P.c (t c).1 v.val o=true:=(by rcases dI.mp (by simpa only [i4,fj] using zz) with l|r;{exact⟨_,pa.left _ l⟩};{exact⟨_,pa.right _ r⟩});obtain⟨o,h⟩:=U;let g:Fin N:=⟨(t c).1,(jw S K.P.c h).1⟩;obtain⟨p,b,_⟩:=(vK S K.P.c g v o).mp h;exact⟨g,rfl,(En K _).mpr ⟨v,b.1,p,b.2.1,b.2.2.1⟩⟩);let f (c:H):Fin N×Bool:=(if h:c∈w then (j c h).choose else K.n 0,(t c).2);have q (c:H)(h:c∈w):(f c).1.val=(t c).1/\(f c).1∈cT K:=(by simpa[f,h] using (j c h).choose_spec);let u:=w.map f;let V:=u.map Prod.fst
 have d:V.Nodup:=by
  apply List.Nodup.of_map Fin.val
  rw[show V.map Fin.val=w.map (λc=>(t c).1) by
   simp only[V,u,fW];exact dM λc h=>(q c h).1]
  exact e
 have y1 {g:Fin N}(yb:g∈V):g∈cT K:=(by obtain⟨p,zv,rfl⟩:=wA yb;obtain⟨c,mc,rfl⟩:=wA zv;exact (q c mc).2);let z:=((cT K) \ V.toFinset).sort (·≤·);let s:=z.map (λg=>(g,false));have n:(u++s).map Prod.fst=V++z:=(by simp[V,s,Qm]);have k (g:Fin N):g∈z<->g∈cT K/\g∉V:=(by simp[z]);have nd:(V++z).Nodup:=(by apply List.nodup_append.mpr;exact⟨d,Finset.sort_nodup _ _,λx hx y hy eq=>((k _).mp hy).2 (eq▸hx)⟩);have Q:(V++z).Perm (lH K):=(by apply (List.perm_ext_iff_of_nodup nd (Finset.sort_nodup _ _)).mpr;intro x;simp only[f6,Finset.mem_sort,k];tauto);refine⟨⟨u,s,n▸nd,n▸Q,?_,?_⟩⟩;{intro g m;have zv:=(Q.mem_iff).mp (show g.1∈V++z by rw[<-n];exact Q7 ⟨_,m,rfl⟩);simpa[lH] using zv};{intro v;apply List.forall₂_iff_get.mpr;refine⟨by simp[u],?_⟩;intro i hi hr;let c:=w[i];have cm:c∈w:=eI hi;have p:=(a c cm).2;have zs:=q c cm;obtain⟨gate,op,_⟩:=(vR zs.2).2;have p':aH (jV K y2) c (f c).1.val (f c).2:=zs.1▸p;simpa[u,c] using BN K gate op p' v}
lemma zS {a b:Nat}(h:∀i,a.testBit i=true->b.testBit i=true->False):a&&&b=0:=by apply dy;intro i;simp only[f0,eB];cases l:a.testBit i<;>cases r:b.testBit i<;>first|rfl|exact (h _ l r).elim
lemma EQ {w:Y H}(y:S.bQ≤6)(r:aJ K w)(v:K.Q):yu (w.map (pK (J K.bi).length (im K))) v.val≤ iR (J K.bi).length K.P.W (im K) v.val:=by have z:=r.cU v;have s:=mO v.val (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr z):fP (λt x=>iP t v.val x=true) (w.map (pK _ _)) (r.n.map λg=>i1 K g v));have u:=zp K y _ r.V r.cT v;rw[ff,oY] at u;omega
lemma yD {y1:S.bQ≤6}{qs:Y H}(zv:lw (jV K y1) qs):((qs.map (pK (J K.bi).length (im K))).any (λt=>t.K&&&t.c !=0||t.D&&&t.n !=0))=false:=by
 classical
 obtain⟨u,_,j⟩:=zv;apply tP;intro y2;obtain⟨t,zs,k⟩:=eC.mp y2;obtain⟨c,hc,rfl⟩:=wA zs;have h:=(j c hc).2;let n:=(J K.bi).length
 have no (f m:Nat)(o:Bool)(b:Bool)
  (d:∀i,f.testBit i=true->Ae S K.P.c (u c).1 i o=true)
  (s:∀i,m.testBit i=true->Ae S K.P.c (u c).1 i b=true)
  (cG:b= !o):Bf n (im K) f&&&m=0:=by
  apply zS;intro i y V;have w:=s i V;obtain⟨gi,vi⟩:=jw S K.P.c w;let g:Fin N:=⟨(u c).1,gi⟩;let v:K.Q:=⟨i,vi⟩;obtain⟨q,z,_⟩:=(vK S K.P.c g v b).mp w;have Q:=uI (D:=D) (x:=K.P.c v) ⟨z.1,q,z.2.1,z.2.2.1⟩;have e:=(xt K Q z.1 v b).mp w;have p:D.n {K.P.c v} (X K g o)=false:=(by simpa[cG] using e.2);have Z:D.n {K.P.c v} (X K g o)=true:=(by apply wh K (o2 K Q o).1 z.1 _ y;intro a zz;exact ((xt K Q z.1 a o).mp (d a.val zz)).1);exact dS (p.symm.trans Z)
 have l:=no c.c c.n _ _ h.left h.right rfl;have r:=no c.n c.c _ _ h.right h.left (by simp);simp[pK,n,l,r] at k
lemma xe {t:Y H}(x:S.bQ≤6)(r:aJ K t):(((List.range (J K.bi).length).map (λv=>(v,iR (J K.bi).length K.P.W (im K) v))).any (λ(v,c)=>yu (t.map (pK (J K.bi).length (im K))) v>c))=false:=by apply tP;intro y;obtain⟨_,u,z⟩:=eC.mp y;obtain⟨v,w,rfl⟩:=wA u;exact Nat.not_lt_of_ge (EQ K x r ⟨v,Q4 w⟩) (eh z)
end Target.a7
namespace Target.a7
open G4
open a8 Finset ad Target aj
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S) {qs:Y H}
def mM {N:Nat}{D:au N}{S:D.aA}(K:aD S):=(List.range (J K.bi).length).map (λv=>(v,iR (J K.bi).length K.P.W (im K) v))
def Aq {N:Nat}{D:au N}{S:D.aA}(K:aD S)(qs:Y H):=qs.map (pK (J K.bi).length (im K))
def clear {N:Nat}{D:au N}{S:D.aA}(K:aD S)(qs:Y H):=((Aq K qs).any (λt=>t.K&&&t.c !=0||t.D&&&t.n !=0) || (mM K).any (λ(v,c)=>yu (Aq K qs) v>c))=false
lemma zn (R:aJ K qs)(v:K.Q):fP (λt x=>x<4/\iP t v.val x=true) (Aq K qs) (R.n.map (λg=>i1 K g v)):=by have p:=R.cU v;apply List.forall₂_iff_get.mpr;refine⟨by simpa[Aq] using p.length_eq,?_⟩;intro i a b;have w:i<qs.length:=(by simpa[Aq] using a);have y:i<R.n.length:=(by simpa using b);have z:=p.get w y;simpa[Aq] using And.intro (vf K R.n[i] v).2.2 z
lemma CV (v:K.Q)(z:Y (Fin N×Bool)):fP (λt x=>x<4/\iP t v.val x=true) (fm z.length aI.empty) (z.map (λg=>i1 K g v)):=by induction z with|nil=>exact .nil;|cons g z y=>simp only[eG,List.replicate_succ,fB];apply List.Forall₂.cons _ y;exact⟨(vf K g v).2.2,by simp[iP,aI.empty]⟩
lemma vW (R:aJ K qs)(u:S.bQ≤6):kA K (R.n++R.D)∈wt (mM K) (im K) (Aq K qs) (((mM K).map (λ(v,c)=>c-yu (Aq K qs) v)).sum):=by
 let w:=R.n++R.D;have y:qs.length=R.n.length:=(R.cU (K.w 0)).length_eq;have t (v:K.Q):=zp K u w R.V R.cT v;have s (v:K.Q):yu (Aq K qs) v.val≤ i6 (R.n.map (λg=>i1 K g v)):=mO v.val ((zn K R v).imp λ_ _ ⟨_,h⟩=>h)
 have bM (v:K.Q):i6 (R.D.map (λg=>i1 K g v)) ≤
  iR (J K.bi).length K.P.W (im K) v.val-yu (Aq K qs) v.val:=by
  have x:=t v;rw[show w=R.n++R.D from rfl,ff,oY] at x;have r:=s v;omega
 have z:((mM K).map (λ(v,c)=>c-yu (Aq K qs) v))=List.ofFn (λv:K.Q=>iR (J K.bi).length K.P.W (im K) v.val-yu (Aq K qs) v.val):=(by apply Qf<;>simp[mM]);have extra:=C0 K R.D (λg p=>R.cT g (by simp[p]));apply xm (extra:=R.D.length);{rw[z,List.sum_ofFn];rw[List.sum_ofFn] at extra;exact extra.trans (ek (λi _=>bM i))};{apply List.forall₂_iff_get.mpr;refine⟨by simp[kA,mM],?_⟩;intro i h₁ h₂;have q:i<(J K.bi).length:=(by simpa[mM] using h₁);let v:K.Q:=⟨i,q⟩;have f:=List.rel_append (zn K R v) (CV K v R.D);have o:=xn f (k:=iR (J K.bi).length K.P.W (im K) v.val) (by simpa[w] using t v);simpa[mM,kA,w,v] using o};{exact yX K w R.cT};{simpa[Aq,y,w] using v7 K w R.cT}
open au
lemma yV (R:aJ K qs)(v:K.Q):E6 ((kA K (R.n++R.D)).getD v.val [])≤(ic D.aW (S.U (K.P.c v))).card:=by
 classical
 let m:=R.n++R.D;let x (p:Fin N×Bool):=i1 K p v==1||i1 K p v==2;let s:=(m.filter x).map Prod.fst;have y:s.Nodup:=R.V.sublist (dN.map Prod.fst);have t:s.toFinset⊆ic D.aW (S.U (K.P.c v)):=(by intro g e;obtain⟨p,h,rfl⟩:=wA (e7.mp e:g∈s);obtain⟨l,r⟩:=Q5 h;obtain⟨i,j,_⟩:=(vR (R.cT p l)).2;have u:=mu K i j v p.2;have w:∃o,Ae S K.P.c p.1.val v.val o=true:=(by rcases dI.mp r with n|q;{exact⟨p.2,u.1.mpr (gE.mp n)⟩};{exact⟨!p.2,u.2.mpr (gE.mp q)⟩});obtain⟨o,f⟩:=w;obtain⟨a,k,_⟩:=(vK S K.P.c p.1 v o).mp f;exact S.ri k);have z:=dO t;rw[d7 y] at z;rw[oQ,E6,List.countP_map,d6];simpa only [s,m,x,Qm,fe] using z
lemma sP (v:K.Q)(Z:zb K v):(S.U (K.P.c v)∩lC K).card≤1+(im K).countP (λu=>u.1==v.val):=by
 classical
 let W:=(pk K).filter (nt K v);have z:S.U (K.P.c v)∩lC K=W.image (D.T ∘ K.P.c):=(by ext w;constructor;{intro m;obtain⟨i,k,rfl⟩:=Qb (Q9 m).2;exact gX.mpr ⟨i,Q6 ⟨k,S.t.mp (Q9 m).1⟩,rfl⟩};{intro m;obtain⟨i,g,rfl⟩:=Qb m;obtain⟨f,n⟩:=vR g;exact gY.mpr ⟨S.t.mpr n,gX.mpr ⟨i,f,rfl⟩⟩});let s:=(im K).filter λu=>u.1==v.val;have t:(W.erase v).image (λb=>(v.val,b.val))⊆s.toFinset:=(by intro p h;obtain⟨b,d,rfl⟩:=Qb h;obtain⟨l,q⟩:=h7.mp d;obtain⟨c,o⟩:=vR q;have y:=(jC K (a:=v) (b:=b)).mpr ⟨l.symm,Z,(vR c).2,o⟩;exact e7.mpr (Q8 ⟨y,by simp⟩));have r:dV (λb:K.Q=>(v.val,b.val)):=λ_ _ e=>gM (gK Prod.snd e);have j:=(dO t).trans s.toFinset_card_le;rw[h9 _ r] at j;have x:W.card≤(W.erase v).card+1:=(by by_cases h:v∈W<;>simp[h,Finset.card_erase_of_mem];omega);rw[z,h9 _ K.P.V,d6];change W.card≤1+s.length;omega
lemma uj (R:aJ K qs)(cap:S.bQ≤6)(v:K.Q)(s:yx (J K.bi).length K.P.W (im K) (kA K (R.n++R.D)) v.val=true):S.Dd (K.P.c v)/\∑ w∈S.U (K.P.c v),(D.R w-1-(if w∈lC K then 1 else 0))=(lC K).card+bM (J K.bi).length K.P.W-(lC K).card:=by
 classical
 obtain⟨u,z⟩:=vB s;have x:K.P.W.testBit v.val=false:=(by simpa using u);have y:=(eh z).trans (yV K R v);have r:=sP K v ((jL K).mp x);simp only[iR,x,dR,gI] at y;have t:=S.tK (lC K) (S.U (K.P.c v)∩lC K) (cap.trans (oK K cap)) (λ_ h=>sJ K h) (K.P.K v) (Finset.Subset.rfl) (by omega);exact⟨t.1,t.2.2⟩
lemma sj (R:aJ K qs){vs:Y Nat}(t:∀v∈vs,v<(J K.bi).length){g p:Fin N}(y:vs≠[])(s:∀(v:K.Q),v.val∈vs->S.x g (K.P.c v) p):∃i:Fin (R.n++R.D).length,((R.n++R.D)[i.val]).1=g/\E2 vs (kA K (R.n++R.D)) i.val=true:=by
 classical
 let k:=R.n++R.D;obtain⟨v,l⟩:=dc vs y;let a:K.Q:=⟨v,t v l⟩;have u:=s a l;have r:=(En K g).mpr ⟨a,u.1,p,u.2.1,u.2.2.1⟩;have q:g∈k.map Prod.fst:=R.S.mem_iff.mpr (by simpa[lH] using r);obtain⟨w,Q,e⟩:=wA q;obtain⟨i,j⟩:=List.mem_iff_get.mp Q;change k[i.val]=w at j;refine⟨i,(gK Prod.fst j).trans e,?_⟩;obtain⟨Z,d,_⟩:=(vR r).2;let z:=zc D g p;have n (v:K.Q)(q:v.val∈vs):Ae S K.P.c g.val v.val z=true:=(vK S K.P.c g v z).mpr ⟨p,s v q,rfl⟩;have o (v:Nat)(l:v∈vs):((kA K k).getD v []).getD i.val 0=(if z=w.2 then 1 else 2):=(by let x:K.Q:=⟨v,t v l⟩;change ((kA K k).getD x.val []).getD i.val 0=_;rw[mE,j];have h:(g,w.2)=w:=gL e.symm rfl;rw[<-h];have f:=mu K Z d x w.2;have m:=n x l;by_cases c:z=w.2;{simp[c,f.1.mp (c▸m)]};{have co:z= !w.2:=(show ∀a b:Bool,a≠b->a= !b by decide) z w.2 c;simpa only [fR c] using f.2.mp (co▸m)});unfold E2;apply wB;refine⟨if z=w.2 then 1 else 2,by split<;>simp,?_⟩;exact wR (λx V=>gE.mpr (o x V))
lemma uF (R:aJ K qs)(cap:S.bQ≤6):EO (J K.bi).length K.P.W (im K) (kA K (R.n++R.D))=true:=by
 classical
 let n:=(J K.bi).length;let u:=K.P.W;let rs:=R.n++R.D;let y:=kA K rs;apply wR;intro s hs;let vs:=FN n u (im K) y s;apply dI.mpr;by_cases empty:vs=[];{left;change vs.isEmpty=true;simp[empty]};right;change decide (∃i:Fin (y.head?.getD []).length,∃j:Fin (y.head?.getD []).length,i≠j/\E2 vs y i.val=true/\E2 vs y j.val=true)=true;apply fq;have z (v:Nat)(h:v∈vs):v<n/\yx n u (im K) y v=true/\zD n u (im K) v s=true:=(by obtain⟨vr,p⟩:=Q5 h;exact⟨Q4 vr,vB p⟩);let r:O K.Q:=univ.filter (λa=>a.val∈vs);let X:=r.image K.P.c;have f (a:K.Q)(h:a.val∈vs):K.P.c a∈X:=mem_image_of_mem _ (Q6 ⟨h8 _,h⟩);obtain⟨v0,Q⟩:=dc vs empty;let a0:K.Q:=⟨v0,(z v0 Q).1⟩;have t:X.Nonempty:=⟨_,f a0 Q⟩;have bO:∀x∈X,x∈D.c:=(by intro x h;obtain⟨a,_,rfl⟩:=Qb h;exact K.P.K a);have l (a:K.Q)(h:a∈r):=uj K R cap a (z _ (vR h).2).2.1
 have m:∃p,2≤D.R p/\∀x∈X,p∈S.U x/\S.Dd x:=by
  by_cases o:s=n
  . have sp:0<bM n u:=(by simpa[zD,o] using (z _ Q).2.2)
    apply S.qZ (lC K) X (cap:=(lC K).card+bM n u) (by omega)
     (cap.trans (oK K cap)) (λ_ h=>sJ K h) t
    intro x hx;obtain⟨a,k,rfl⟩:=Qb hx;exact l a k
  . have sb:s<n:=(by have:=Q4 hs;change s<n+1 at this;omega);let j:K.Q:=⟨s,sb⟩;have w (a:K.Q)(h:a.val∈vs):zb K j/\nt K a j:=(by have d:=(z _ h).2.2;simp only[zD,gE,o,gI,f3,dp] at d;rcases d with c|pG;{have e:j=a:=gM c;subst a;have ua:=vB (z _ h).2.1;exact⟨(jL K).mp (by simpa using ua.1),S.qJ (K.P.K j)⟩};{have b:=(jC K (a:=a) (b:=j)).mp pG;exact⟨b.2.2.1,b.2.2.2⟩});refine⟨D.T (K.P.c j),(w a0 Q).1,?_⟩;intro x hx;obtain⟨a,k,rfl⟩:=Qb hx;exact⟨S.t.mpr (w a (vR k).2).2,(l a k).1⟩
 obtain⟨p,zz,Z⟩:=m;obtain⟨g,h,V,⟨pg,zv⟩,⟨ph,zs⟩⟩:=S.qx X p t bO zz Z;obtain⟨i,gi,ci⟩:=sj K R (vs:=vs) (λv hv=>(z v hv).1) empty (λa k=>zv _ (f a k));obtain⟨j,hj,cj⟩:=sj K R (vs:=vs) (λv hv=>(z v hv).1) empty (λa k=>zs _ (f a k));have q:=o0 K rs;let ii:Fin (y.head?.getD []).length:=⟨i.val,q.symm▸i.isLt⟩;let jj:Fin (y.head?.getD []).length:=⟨j.val,q.symm▸j.isLt⟩;refine⟨ii,jj,?_,ci,cj⟩;intro eq;have ij:i=j:=gM (show ii.val=jj.val from gK Fin.val eq);exact V (gi.symm.trans (ij▸hj))
def x2 {N:Nat}(D:au N)(T:O (Fin N))(w:Fin N):Nat:=D.R w-1-(if w∈T then 1 else 0)
lemma rM {N:Nat}{D:au N}(A T:O (Fin N))(x:∀w∈T,2≤D.R w):(∑ w∈A,(D.R w-1))=(A∩T).card+∑ w∈A,x2 D T w:=by have split (w:Fin N):(D.R w-1)=(if w∈T then 1 else 0)+x2 D T w:=(by by_cases z:w∈T;{have y:=x w z;simp only[x2,z,gJ];omega};{simp[x2,z]});simp_rw[split];rw[hD];simp
lemma yC {N:Nat}{D:au N}(A:O (Fin N))(i6:∀w∈A,1≤D.R w):(∑ g:Fin N,(D.aW g∩A).card)=(∑ w∈A,(D.R w-1))+A.card:=by rw[<- mZ D.aW A];change (∑ w∈A,D.R w)=_;rw[gT A,<- hD];exact sum_congr rfl λw z=>(e4 (i6 w z)).symm
lemma Bb {N:Nat}{D:au N}(S:D.aA){x:Fin N}(d:x∈D.c)(J:O (Fin N))(y:∀w∈J,w∈(S.U x).erase x/\2≤(D.aW w∩S.U x).card):(ic D.aW (S.U x)).card+J.card≤1+S.za x:=by
 classical
 let A:=S.U x;let L:=ic D.aW A;have r (v:Fin N):v∈L<->v∉A/\∃q∈A,q∈D.aW v:=(by simp[L,ic]);have u:x∈A:=(by simp[A,au.aA.U,D.K _ _ d])
 have z:=ek (s:=(univ:O (Fin N)))
  (f:=λv=>(if v∈A.erase x then 1 else 0)+(if v∈J then 1 else 0) +
   (if v∈L then 1 else 0)) (g:=λv=>(D.aW v∩A).card) (by
   intro v _;by_cases o:v∈A.erase x;{have k:=gQ o;have t:v∉L:=λh=>((r v).mp h).1 k;by_cases j:v∈J;{simpa[o,j,t] using (y v j).2};{have p:=Finset.card_pos.mpr (S.kh d v k (gR o));simpa[o,j,t] using p}}
   . have i:v∉J:=λj=>o (y v j).1;by_cases l:v∈L;{obtain⟨a,b,c⟩:=((r v).mp l).2;have p:0<(D.aW v∩A).card:=Qa ⟨a,gY.mpr ⟨c,b⟩⟩;simpa[o,i,l] using p}
     . simp[o,i,l])
 simp only[hD,sum_boole,gW,gV,gB,hG u] at z;rw[<- mZ D.aW A] at z;change _≤∑ w∈A,D.R w at z;have m:(∑ w∈A,D.R w)≤A.card+S.za x:=(by have e:(∑ w∈A,D.R w)≤∑ w∈A,(1+(D.R w-1)):=(by exact ek (λw _=>by omega));simp only[hD,sum_const,smul_eq_mul,mul_one] at e;exact e);have n:0<A.card:=Qa ⟨x,u⟩;change L.card+J.card≤1+S.za x;omega
lemma wz {N:Nat}{D:au N}(S:D.aA){x:Fin N}(o:x∈D.c)(gates H:O (Fin N))(s:∀g∈gates,yL (D:=D) x g)(r:∀g∈H,D.bT g=true/\g∈(S.U x).erase x/\2≤(D.aW g∩S.U x).card):gates.card+H.card≤1+S.za x:=by
 classical
 let A:=S.U x;let J:=gates∩A;let L:=ic D.aW A;have t (g:Fin N)(j:g∈J):g∈(S.U x).erase x/\2≤(D.aW g∩S.U x).card:=(by obtain⟨k,y⟩:=Q9 j;have h:=s g k;have z:=uI h;have l:g≠x:=λV=>z (V▸o);have q:=S.t.mp y;rw[D.S _ _ z] at q;have all:D.aW g⊆S.U x:=(by simp[h.1] at q;intro p mp;exact S.t.mpr (q p mp));exact⟨h7.mpr ⟨l,y⟩,by rw[Finset.inter_eq_left.mpr all,D.V _ z]⟩);have i:Disjoint J H:=(by rw[dH];intro g c Z;have a:=(s g (Q9 c).1).1;have b:=(r g Z).1;rw[a] at b;contradiction);have v:=Bb S o (J∪H) (λw h=>(eL.mp h).elim (t w) (λe=>(r w e).2));rw[card_union_of_disjoint i] at v;have u:gates \ A⊆L:=(by intro g k;obtain⟨f,m⟩:=gZ.mp k;obtain⟨_,p,mp,q⟩:=s g f;simpa[L,ic] using (show g∉A/\∃p∈A,p∈D.aW g from ⟨m,p,S.t.mpr q,mp⟩));have d:=dO u;have n:=Finset.card_sdiff_add_card_inter gates A;change L.card+((gates∩A).card+H.card)≤_ at v;omega
lemma Aj {N:Nat}{D:au N}(S:D.aA){P:Fin N->Prop}(T X:O (Fin N)){cap:Nat}(q:T.card<cap)(r:S.bQ≤cap)(l:∀w∈T,2≤D.R w)(y:X.Nonempty)(x:∀v∈X,P v/\∑ w∈S.U v,x2 D T w=cap-T.card):∃p,2≤D.R p/\∀v∈X,p∈S.U v/\P v:=by obtain⟨a,m⟩:=y;have z:=rM univ T l;rw[gV] at z;change S.bQ=_ at z;have s:∃p∈S.U a,0<x2 D T p:=(by by_contra! none;have zero:∑ w∈S.U a,x2 D T w=0:=sum_eq_zero λw n=>dk (none w n);have:=(x a m).2;omega);obtain⟨p,_,k⟩:=s;refine⟨p,by unfold x2 at k;omega,?_⟩;intro v o;refine⟨?_,(x v o).1⟩;by_contra u;have t:=gP (f:=x2 D T) (gS (insert p (S.U v)));rw[sum_insert u,(x v o).2] at t;omega
def tI {N:Nat}{D:au N}(S:D.aA)(x:Fin N):Prop:=∀g:Fin N,D.bT g=true->(D.aW g∩S.U x).card≤1
lemma xI (R:aJ K qs)(cap:S.bQ≤6)(v:K.Q)(r:K.P.W.testBit v.val=false)(y:iR (J K.bi).length K.P.W (im K) v.val≤ i6 ((kA K (R.n++R.D)).getD v.val [])):tI S (K.P.c v)/\∑ w∈S.U (K.P.c v),x2 D (lC K) w=(lC K).card+bM (J K.bi).length K.P.W-(lC K).card:=by
 classical
 let a:=R.n++R.D;let q:=(a.filter (λg=>i1 K g v !=0)).map Prod.fst;have u:q.Nodup:=R.V.sublist (dN.map Prod.fst);let x:=K.P.c v;let A:=S.U x;let T:=lC K;have s (g:Fin N)(d:g∈q.toFinset):yL (D:=D) x g:=(by obtain⟨p,b,rfl⟩:=wA (e7.mp d:g∈q);obtain⟨mr,i⟩:=Q5 b;obtain⟨j,Q,_⟩:=(vR (R.cT p mr)).2;exact (ud K j Q v).mp (bne_iff_ne.mp i));have m:iR (J K.bi).length K.P.W (im K) v.val≤q.toFinset.card:=(by rw[d7 u];rw[oQ,wy] at y;simpa only [q,fe,a] using y);simp only[iR,r,dR,gI] at m;have l:=sP K v ((jL K).mp r);change (A∩T).card≤_ at l;have V (w:Fin N)(h:w∈T):=sJ K h;have z:=rM (D:=D) univ T V;rw[gV] at z;change S.bQ=_ at z;have c:=rM (D:=D) A T V;change S.za x=_ at c;have Z:=gP (f:=x2 D T) (gS A);have k:=cap.trans (oK K cap);change S.bQ≤T.card+bM (J K.bi).length K.P.W at k;have o:x∈D.c:=K.P.K v;have raw:=wz S o q.toFinset ∅ s (by simp);simp only[card_empty,fV] at raw;constructor
 . intro g bT;by_contra! big;change 1<(D.aW g∩A).card at big;obtain⟨p,hp⟩:=hF.mp (show 0<(D.aW g∩A).card by omega);obtain⟨t,U⟩:=Q9 hp;have j:g∉D.c:=(by intro ig;simp[D.bV g ig] at t);have i:g∈A:=S.t.mpr (D.qi j ⟨p,t,S.t.mp U⟩ (by simp[bT]))
   have n:=wz S o q.toFinset {g} s (by
    intro h mh;obtain rfl:=dD.mp mh
    exact⟨bT,h7.mpr ⟨λe=>j (e▸o),i⟩,big⟩)
   simp only[card_singleton] at n;omega
 . change (∑ w∈A,x2 D T w)=T.card+bM (J K.bi).length K.P.W-T.card;omega
lemma yR (X:O (Fin N))(p:Fin N)(r:X.Nonempty)(m:∀x∈X,x∈D.c)(a:2≤D.R p)(k:∀x∈X,p∈S.U x/\tI S x):∃(e f:Fin N×Fin N),e≠f/\(D.bT e.1=false/\e.2∈D.aW e.1/\∀x∈X,e.2∈S.U x)/\(D.bT f.1=false/\f.2∈D.aW f.1/\∀x∈X,f.2∈S.U x):=by
 classical
 obtain⟨t,z⟩:=r;let A:O (Fin N):=univ.filter λw=>∀x∈X,w∈S.U x;have u {w:Fin N}(o:w∈A):∀x∈X,w∈S.U x:=(vR o).2;have i:p∈A:=Q6 ⟨h8 _,λx hx=>(k x hx).1⟩;let F (w:Fin N):=(D.aW w∩A).card;let first:=A.min' ⟨p,i⟩;have q:first∈A:=A.min'_mem _;have zero:F first=0:=by apply card_eq_zero.mpr;apply gU;intro w o;have e:=Q9 o;exact (not_lt_of_ge (A.min'_le _ e.2)) (D.D e.1)
 have V (g:Fin N):(if D.bT g then F g else 0)≤ if g∈A.erase first then 1 else 0:=by
  split
  next bT=>
   by_cases c:0<F g
   . obtain⟨w,o⟩:=hF.mp c;obtain⟨l,wa⟩:=Q9 o;have ni:g∉D.c:=by intro ig;simp[D.bV g ig] at l
     have n:g∈A:=Q6 ⟨h8 _,λx hx=>S.t.mpr (D.qi ni ⟨w,l,S.t.mp (u wa x hx)⟩ (by simp[bT]))⟩;have zs:g≠first:=(by intro e;rw[e,zero] at c;omega);rw[gl (h7.mpr ⟨zs,n⟩)];have Z:D.aW g∩A⊆D.aW g∩S.U t:=(by intro w o;exact gY.mpr ⟨(Q9 o).1,u (Q9 o).2 t z⟩);exact (dO Z).trans ((k t z).2 g bT)
   . have:F g=0:=by omega
     simp[this]
  next=>exact go _
 have d:=ek (s:=(univ:O (Fin N))) (λw _=>V w);simp only[sum_boole,gW,gV,gB,hG q] at d;have b:1≤∑ w∈A,(D.R w-1):=(by have zv:=single_le_sum (s:=A) (f:=λv=>D.R v-1) (λ_ _=>go _) i;omega);have j:=yC (D:=D) A (λw o=>S.sO (m t z) (u o t z));change (∑ g:Fin N,F g)=_ at j
 have split:(∑ g:Fin N,F g)=(∑ g:Fin N,if D.bT g then F g else 0) +
  (∑ g:Fin N,if D.bT g then 0 else F g):=by
  rw[<-hD];apply sum_congr rfl;intro w _;cases h:D.bT w<;>simp
 let E:=(univ:O (Fin N×Fin N)).filter λe=>D.bT e.1=false/\e.2∈D.aW e.1∩A
 have card:E.card=∑ g:Fin N,if D.bT g then 0 else F g:=by
  calc
   E.card=∑ e:Fin N×Fin N,if D.bT e.1=false/\e.2∈D.aW e.1∩A then 1 else 0:=by simp[E]
   _=_:=by
    rw[Fintype.sum_prod_type];apply sum_congr rfl;intro g _;cases h:D.bT g<;>simp[h,F];congr 1;ext w
    simp
 have cC:0<A.card:=Qa ⟨p,i⟩;obtain⟨e,he,f,hf,ne⟩:=Finset.one_lt_card.mp (show 1<E.card by omega);have y (v:Fin N×Fin N)(h:v∈E):=(vR h).2;obtain⟨oe,me⟩:=y e he;obtain⟨Q,mf⟩:=y f hf;exact⟨e,f,ne,⟨oe,(Q9 me).1,u (Q9 me).2⟩,⟨Q,(Q9 mf).1,u (Q9 mf).2⟩⟩
def sn (z:Fin N×Bool)(y:Bool):Fin N×Fin N:=(z.1,X K z.1 (if y then !z.2 else z.2))
lemma wO (R:aJ K qs){vs:Y Nat}(z:∀v∈vs,v<(J K.bi).length){g p:Fin N}(t:vs≠[])(k:D.bT g=false)(s:p∈D.aW g)(y:∀(v:K.Q),v.val∈vs->p∈S.U (K.P.c v)):∃i:Fin (R.n++R.D).length,∃bit:Bool,sn K ((R.n++R.D)[i.val]) bit=(g,p)/\Bt vs (kA K (R.n++R.D)) i.val bit=true:=by
 classical
 let o:=R.n++R.D;obtain⟨v,q⟩:=dc vs t;let a:K.Q:=⟨v,z v q⟩;have r:=(En K g).mpr ⟨a,k,p,s,S.t.mp (y a q)⟩;have l:g∈o.map Prod.fst:=R.S.mem_iff.mpr (by simpa[lH] using r);obtain⟨w,h,f⟩:=wA l;obtain⟨i,m⟩:=List.mem_iff_get.mp h;change o[i.val]=w at m;obtain⟨j,_,_⟩:=(vR r).2;obtain⟨_,_,_,n⟩:=o2 K j w.2;rw[n,eg,dD] at s;have u:(g,w.2)=w:=gL f.symm rfl;rcases s with left|right;{refine⟨i,false,?_,?_⟩;{change sn K (o[i.val]) false=_;rw[m,<-u];exact gL rfl left.symm};{apply wR;intro v q;let x:K.Q:=⟨v,z v q⟩;change (((kA K o).getD x.val []).getD i.val 0).testBit 0=true;rw[mE,m,<-u,(vf K (g,w.2) x).1,<-left];exact S.t.mp (y x q)}};{refine⟨i,true,?_,?_⟩;{change sn K (o[i.val]) true=_;rw[m,<-u];exact gL rfl right.symm};{apply wR;intro v q;let x:K.Q:=⟨v,z v q⟩;change (((kA K o).getD x.val []).getD i.val 0).testBit 1=true;rw[mE,m,<-u,(vf K (g,w.2) x).2.1,<-right];exact S.t.mp (y x q)}}
lemma vS (R:aJ K qs)(cap:S.bQ≤6):Di (J K.bi).length K.P.W (im K) (kA K (R.n++R.D))=true:=by
 classical
 let n:=(J K.bi).length;let u:=K.P.W;let rs:=R.n++R.D;let y:=kA K rs;apply wR;intro s hs;let vs:=Br n u (im K) y s;apply dI.mpr;by_cases empty:vs=[];{left;change vs.isEmpty=true;simp[empty]};right;change decide (∃i:Fin (y.head?.getD []).length,∃a:Bool,∃j:Fin (y.head?.getD []).length,∃b:Bool,(i≠j\/a≠b)/\Bt vs y i.val a=true/\Bt vs y j.val b=true)=true;apply fq;have z (v:Nat)(h:v∈vs):v<n/\(!u.testBit v&&decide (iR n u (im K) v≤ i6 (y.getD v [])))=true/\zD n u (im K) v s=true:=(by obtain⟨vr,p⟩:=Q5 h;exact⟨Q4 vr,vB p⟩);let r:O K.Q:=univ.filter (λa=>a.val∈vs);let X:=r.image K.P.c;have d (a:K.Q)(h:a.val∈vs):K.P.c a∈X:=mem_image_of_mem _ (Q6 ⟨h8 _,h⟩);obtain⟨v0,V⟩:=dc vs empty;let a0:K.Q:=⟨v0,(z v0 V).1⟩;have t:X.Nonempty:=⟨_,d a0 V⟩;have bO:∀x∈X,x∈D.c:=by intro x h;obtain⟨a,_,rfl⟩:=Qb h;exact K.P.K a
 have g (a:K.Q)(h:a∈r):=xI K R cap a (by simpa using (vB (z _ (vR h).2).2.1).1) (eh (vB (z _ (vR h).2).2.1).2)
 have k:∃p,2≤D.R p/\∀x∈X,p∈S.U x/\tI S x:=by
  by_cases l:s=n
  . have sp:0<bM n u:=(by simpa[zD,l] using (z _ V).2.2)
    apply Aj S (lC K) X (cap:=(lC K).card+bM n u) (by omega)
     (cap.trans (oK K cap)) (λ_ h=>sJ K h) t
    intro x hx;obtain⟨a,Q,rfl⟩:=Qb hx;exact g a Q
  . have sb:s<n:=(by have:=Q4 hs;change s<n+1 at this;omega);let j:K.Q:=⟨s,sb⟩;have w (a:K.Q)(h:a.val∈vs):zb K j/\nt K a j:=(by have c:=(z _ h).2.2;simp only[zD,gE,l,gI,f3,dp] at c;rcases c with m|pG;{have e:j=a:=gM m;subst a;have ua:=vB (z _ h).2.1;exact⟨(jL K).mp (by simpa using ua.1),S.qJ (K.P.K j)⟩};{have b:=(jC K (a:=a) (b:=j)).mp pG;exact⟨b.2.2.1,b.2.2.2⟩});refine⟨D.T (K.P.c j),(w a0 V).1,?_⟩;intro x hx;obtain⟨a,Q,rfl⟩:=Qb hx;exact⟨S.t.mpr (w a (vR Q).2).2,(g a Q).1⟩
 obtain⟨p,zv,Z⟩:=k;obtain⟨e,f,ne,⟨oe,me,ae⟩,⟨zs,mf,af⟩⟩:=yR X p t bO zv Z;obtain⟨i,a,ie,ci⟩:=wO K R (vs:=vs) (λv hv=>(z v hv).1) empty oe me (λq hq=>ae _ (d q hq));obtain⟨j,b,jf,cj⟩:=wO K R (vs:=vs) (λv hv=>(z v hv).1) empty zs mf (λq hq=>af _ (d q hq));have o:=o0 K rs;let ii:Fin (y.head?.getD []).length:=⟨i.val,o.symm▸i.isLt⟩;let jj:Fin (y.head?.getD []).length:=⟨j.val,o.symm▸j.isLt⟩;refine⟨ii,a,jj,b,?_,ci,cj⟩;by_contra! m;obtain⟨ij,ab⟩:=m;have eq:i=j:=gM (show ii.val=jj.val from gK Fin.val ij);subst j;subst b;exact ne (ie.symm.trans jf)
def fpt (w:Fin N):Nat:=tS (J K.bi).length λi=>if h:i<(J K.bi).length then D.n {K.P.c ⟨i,h⟩} w else false
lemma CU (w:Fin N)(v:K.Q):(fpt K w).testBit v.val=D.n {K.P.c v} w:=by apply uS;simp[fpt,zg,v.isLt]
lemma iJ (w:Fin N){i:Nat}(y:¬i<(J K.bi).length):(fpt K w).testBit i=false:=by apply tP;intro z;exact y (zg.mp z).1
lemma j0 (w:Fin N):fpt K w≠0<->∃v:K.Q,D.n {K.P.c v} w=true:=by constructor;{intro z;by_contra! no;apply z;apply dy;intro i;by_cases h:i<(J K.bi).length;{let v:K.Q:=⟨i,h⟩;simpa using (CU K w v).trans (tP (no v))};{simpa using iJ K w h}};{rintro⟨v,y⟩ zero;have e:=(CU K w v).trans y;simp[zero] at e}
def m8 (g:Fin N×Bool):Nat×Nat:=(fpt K (X K g.1 g.2),fpt K (X K g.1 (!g.2)))
lemma Dt {g:Fin N}(w:g∉D.c)(o:Bool):fpt K g=if D.bT g then (m8 K (g,o)).1|||(m8 K (g,o)).2 else (m8 K (g,o)).1&&&(m8 K (g,o)).2:=by
 obtain⟨_,_,_,y⟩:=o2 K w o;apply dy;intro i;by_cases z:i<(J K.bi).length
 . let v:K.Q:=⟨i,z⟩;cases x:D.bT g<;>simp only[dR,gJ,gI,m8,fj,f0]
   all_goals
    change (fpt K g).testBit v.val=_;rw[CU];simp only[show i=v.val from rfl,CU,D.S _ _ w,x,y]
   all_goals cases l:D.n {K.P.c v} (X K g o) <;>
    cases r:D.n {K.P.c v} (X K g (!o))<;>simp[l,r]
 . cases x:D.bT g<;>simp[m8,iJ K _ z,Nat.testBit_or,Nat.testBit_and]
lemma li {w:Fin N}(u:w∈D.c)(raw:fpt K w≠0):∃v:K.Q,w=K.P.c v/\fpt K w=2^v.val:=by obtain⟨v,q⟩:=(j0 K w).mp raw;have e:w=K.P.c v:=(by simpa[D.K _ _ u] using q);refine⟨v,e,?_⟩;apply dy;intro i;by_cases h:i<(J K.bi).length;{let j:K.Q:=⟨i,h⟩;change (fpt K w).testBit j.val=_;rw[CU,D.K _ _ u];by_cases z:j=v;{subst v;simp[e,j]};{have y:w≠K.P.c j:=(by intro t;exact z (K.P.kT (t.symm.trans e)));have x:v.val≠i:=λr=>z (gM r.symm);simp[y,x]}};{have p:v.val≠i:=(by have:=v.isLt;omega);simp[iJ K w h,p]}
lemma yv (y:Y (Fin N×Bool))(j:Fin y.length):AS (kA K y) j.val=m8 K y[j.val]:=by
 have x:(kA K y).length=(J K.bi).length:=(by simp[kA]);apply gL;all_goals apply dy;intro i;apply uS
 all_goals simp only[AS,m8,zg,x]
 . by_cases z:i<(J K.bi).length;{let v:K.Q:=⟨i,z⟩;change (_/\(((kA K y).getD v.val []).getD j.val 0).testBit 0=true)<-> (fpt K _).testBit v.val=true;rw[mE,CU,(vf K y[j.val] v).1];simp[z]};{simp[z,iJ K _ z]}
 . by_cases z:i<(J K.bi).length;{let v:K.Q:=⟨i,z⟩;change (_/\(((kA K y).getD v.val []).getD j.val 0).testBit 1=true)<-> (fpt K _).testBit v.val=true;rw[mE,CU,(vf K y[j.val] v).2.1];simp[z]};{simp[z,iJ K _ z]}
lemma jP (z:Y (Fin N×Bool)):nk (kA K z)=z.map (m8 K):=by unfold nk;rw[o0];apply Qf;{simp};{intro i y x;have h:i<z.length:=(by simpa using y);simpa using yv K z ⟨i,h⟩}
lemma je {w:Fin N}(t:w∉D.c)(o:Bool):w∈cT K<->D.bT w=false/\((m8 K (w,o)).1≠0\/(m8 K (w,o)).2≠0):=by obtain⟨l,_,_,u⟩:=o2 K t o;have r:X K w (!o)∈D.aW w:=(by simp[u]);rw[En];constructor;{rintro⟨v,y,p,z,h⟩;refine⟨y,?_⟩;rw[u,eg,dD] at z;rcases z with rfl|rfl;{exact E ((j0 K _).mpr ⟨v,h⟩)};{exact L ((j0 K _).mpr ⟨v,h⟩)}};{rintro⟨y,h⟩;rcases h with left|right;{obtain⟨v,x⟩:=(j0 K _).mp left;exact⟨v,y,_,l,x⟩};{obtain⟨v,x⟩:=(j0 K _).mp right;exact⟨v,y,_,r,x⟩}}
def rB:O (Fin N):=by
 classical
 exact univ.filter λw=>w∉D.c/\D.bT w=true/\(m8 K (w,false)).1≠fpt K w/\(m8 K (w,false)).2≠fpt K w
def AQ:O (Fin N):=by classical exact (cT K).filter (λw=>vO (m8 K (w,false)))
lemma v8:(rB K).card+(cT K).card+(AQ K).card≤S.bQ+(J K.bi).length:=by
 classical
 let A:=univ.filter λw=>fpt K w=0;let I:=D.c;let F (w:Fin N):=(D.aW w∩A).card
 have z (w:Fin N):(if w∈rB K then 1 else 0)+(if w∈cT K then 1 else 0) +
  (if w∈AQ K then 1 else 0)+F w ≤
  (if w∈(univ \ I) then 1 else 0)+(if w∈(A \ I) then 1 else 0):=by
  by_cases u:w∈I
  . have x:w∉cT K:=(by intro p;exact (vR p).2.1 u);simp[F,AQ,rB,I,show w∈D.c from u,x,D.bV _ u]
  have m:w∉D.c:=u;obtain⟨_,_,o,r⟩:=o2 K m false;let a:=(m8 K (w,false)).1;let b:=(m8 K (w,false)).2
  have t:F w=(if a=0 then 1 else 0)+(if b=0 then 1 else 0):=by
   have d:X K w false≠X K w true:=o.symm;change ((D.aW w)∩A).card=_;rw[r];by_cases h:a=0<;>by_cases k:b=0
   all_goals
    simp only[a,b,m8,fo] at h k
    simp[A,h,k,Finset.insert_inter_of_mem,Finset.insert_inter_of_notMem,Finset.singleton_inter_of_notMem,d,a,b,m8]
  have p:=je K m false;change w∈cT K<->D.bT w=false/\(a≠0\/b≠0) at p;have bP:=Dt K m false;change fpt K w=if D.bT w then a|||b else a&&&b at bP;have Z:w∈rB K<->D.bT w=true/\a≠fpt K w/\b≠fpt K w:=(by simp[rB,m,a,b]);have ej:w∈AQ K<->w∈cT K/\a≠0/\b≠0/\a&&&b=0:=by simp[AQ,vO,a,b,and_assoc]
  simp only[gZ,h8,true_and,u,not_false_eq_true,and_true,gJ,ei,A,t,Z,ej,p]
  cases op:D.bT w<;>by_cases az:a=0<;>by_cases bz:b=0
  all_goals simp_all
  split_ifs<;>omega
 have all:=ek (s:=(univ:O (Fin N))) (λw _=>z w);simp only[hD,sum_boole,gW,gV,gB] at all;have Ag:A.card≤(∑ w:Fin N,F w)+1:=(by have V:=ek (s:=A.erase S.output) (f:=λ_=>1) (g:=D.R) (λw h=>S.cA w (gR h));have n:=gP (f:=D.R) (erase_subset S.output A);have c:(∑ w∈A,D.R w)=∑ w:Fin N,F w:=mZ D.aW A;have erase:A.card-1≤(A.erase S.output).card:=Finset.pred_card_le_card_erase;simp only[<-gT] at V;omega);have l:(I \ A).card≤(J K.bi).length:=(by have i:I \ A⊆(univ:O K.Q).image K.P.c:=(by intro w Q;obtain⟨u,x⟩:=gZ.mp Q;have raw:fpt K w≠0:=λh=>x (Q6 ⟨h8 _,h⟩);obtain⟨v,e,_⟩:=li K u raw;exact gX.mpr ⟨v,h8 _,e.symm⟩);exact (dO i).trans (by simpa using (card_image_le (s:=(univ:O K.Q)) (f:=K.P.c))));have y:=S.bX (Nat.zero_lt_of_lt S.output.isLt);change S.bQ+(N-1)=2*(N-I.card) at y;have ia:=card_sdiff_add_card_inter I A;have ai:=card_sdiff_add_card_inter A I;rw[inter_comm A I] at ai;rw[Finset.card_sdiff_of_subset (gS I),card_univ,Fintype.card_fin] at all;have j:I.card≤N:=(by simpa using dO (gS I));have q:=S.output.isLt;omega
lemma tG (R:aJ K qs):(nk (kA K (R.n++R.D))).countP vO=(AQ K).card:=by
 classical
 let u:=R.n++R.D;let x:=(u.filter (λp=>vO (m8 K p))).map Prod.fst;have y:x.Nodup:=R.V.sublist (dN.map Prod.fst);have z (p:Fin N×Bool):vO (m8 K p)=vO (m8 K (p.1,false)):=(by rcases p with⟨g,o⟩;cases o<;>simp[m8,vO,gk,Bool.and_comm,Bool.and_assoc]);have s:x.toFinset=AQ K:=(by ext g;simp only[x,e7,fO,AQ,ei];constructor;{rintro⟨p,h,rfl⟩;obtain⟨w,v⟩:=Q5 h;exact⟨R.cT p w,(z p)▸v⟩};{rintro⟨w,v⟩;have m:=R.S.mem_iff.mpr (by simpa[lH] using w);obtain⟨p,t,rfl⟩:=wA m;exact⟨p,Q8 ⟨t,(z p).symm▸v⟩,rfl⟩});rw[<-s,d7 y,jP,List.countP_map,d6];simp only[x,u,Qm,fe]
lemma rQ (R:aJ K qs):(nk (kA K (R.n++R.D))).length=(cT K).card:=by have h:=R.S.length_eq;simpa[jP,lH] using h
set_option maxHeartbeats 0 in lemma sN (R:aJ K qs)(xa:S.bQ≤6):let n:=(J K.bi).length;let t:=nk (kA K (R.n++R.D));let lz:=(xA n t).toFinset
 ∃U:O Nat,U.card≤(rB K).card/\(qg n t).toFinset⊆U/\
  t.length+t.countP vO+U.card≤6+n/\
  ∀w∈U,∃a∈lz∪U,∃b∈lz∪U,a<w/\b<w/\a|||b=w:=by
 classical
 let n:=(J K.bi).length;let rs:=R.n++R.D;let t:=nk (kA K rs);let lz:=(xA n t).toFinset;let V:=(univ:O (Fin N)).image (fpt K);let U:=V \ lz;have o (w:Fin N):fpt K w∈lz∪U:=by by_cases Q:fpt K w∈lz;{exact mem_union_left _ Q};{exact mem_union_right _ (gZ.mpr ⟨mem_image_of_mem _ (h8 w),Q⟩)}
 have m {g:Fin N}(p:g∈cT K)
  (c:∀q∈D.aW g,fpt K q≠fpt K g):fpt K g∈lz:=by
  have yy:=R.S.mem_iff.mpr (by simpa[lH] using p);obtain⟨z,Z,hg⟩:=fO.mp yy;have gw:m8 K z∈t:=(by simpa[t,rs,jP] using List.mem_map_of_mem (f:=m8 K) Z);obtain⟨ni,op,_⟩:=(ei.mp p).2;have i:=Dt K ni z.2;have y1:(g,z.2)=z:=gL hg.symm rfl;simp only[op,dR,gI,y1] at i;have cs:=o2 K ni z.2;have d1:(m8 K z).1≠fpt K g:=(by rw[<- y1];exact c (X K g z.2) cs.1);have d2:(m8 K z).2≠fpt K g:=(by rw[<- y1];exact c (X K g (!z.2)) (by simp[cs.2.2.2]));have x0:m8 K z∈t.filter (λp=>(p.1&&&p.2) !=p.1&&(p.1&&&p.2) !=p.2):=(by refine f4.mpr ⟨gw,?_⟩;simp only[eA,bne_iff_ne,ne_eq,<- i];exact⟨d1.symm,d2.symm⟩);apply e7.mpr;simp only[xA,fA,f6];right;right;exact fO.mpr ⟨_,x0,i.symm⟩
 have x (w:Nat)(Z:w∈U):∃g∈rB K,fpt K g=w/\∃a∈lz∪U,∃b∈lz∪U,a<w/\b<w/\a|||b=w:=by
  obtain⟨zv,zs⟩:=gZ.mp Z;obtain⟨v,_,xv⟩:=gX.mp zv;let y:=(univ:O (Fin N)).filter λg=>fpt K g=w;have j:y.Nonempty:=⟨v,ei.mpr ⟨h8 _,xv⟩⟩;let g:=y.min' j;have k:=(ei.mp (y.min'_mem j)).2;change fpt K g=w at k;have nz:w≠0:=by intro e;exact zs (by simp[lz,xA,e])
  have ni:g∉D.c:=(by intro yz;obtain⟨v,_,h⟩:=li K yz (k▸nz);apply zs;apply e7.mpr;simp only[xA,fA,f6];right;left;exact fO.mpr ⟨v.val,fk.mpr v.isLt,h.symm.trans k⟩);have u {p:Fin N}(y2:p∈D.aW g):fpt K p≠w:=(by intro h;have s:=y.min'_le p (ei.mpr ⟨h8 _,h⟩);exact (not_lt_of_ge s) (D.D y2));have d:g∉cT K:=λp=>zs (k▸m p (λq hq=>k▸u hq));have a:=(o2 K ni false);let l:=X K g false;let r:=X K g true;have left:l∈D.aW g:=a.1;have right:r∈D.aW g:=(by simp[a.2.2.2,r]);have val:=Dt K ni false;change fpt K g=if D.bT g then fpt K l|||fpt K r else fpt K l&&&fpt K r at val;have op:D.bT g=true:=(by cases h:D.bT g;{have ns:=(je K ni false).not.mp d;simp only[h,true_and,not_or,ne_eq,not_not] at ns;change fpt K l=0/\fpt K r=0 at ns;simp[h,ns.1,ns.2,k,nz] at val};{rfl});rw[op,gl rfl,k] at val;have yb:g∈rB K:=ei.mpr ⟨h8 _,ni,op,(by change fpt K l≠fpt K g;rw[k];exact u left),(by change fpt K r≠fpt K g;rw[k];exact u right)⟩;refine⟨g,yb,k,_,o l,_,o r,?_,?_,val.symm⟩;{rw[val];exact lt_of_le_of_ne Nat.left_le_or (λe=>u left (e.trans val.symm))};{rw[val];exact lt_of_le_of_ne Nat.right_le_or (λe=>u right (e.trans val.symm))}
 have ys:U⊆(rB K).image (fpt K):=(by intro w Z;obtain⟨g,mg,k,_⟩:=x w Z;exact gX.mpr ⟨g,mg,k⟩);have s:=(dO ys).trans card_image_le;have ac:=v8 K;have sz:=rQ K R;have yp:=tG K R;change t.length=_ at sz;change t.countP vO=_ at yp;refine⟨U,s,?_,by change t.length+t.countP vO+U.card≤6+n;dsimp[n];omega,?_⟩;{intro w Z;obtain⟨mw,zz⟩:=f4.mp (fw.mp (e7.mp Z));obtain⟨p,pr,h⟩:=eD.mp mw;obtain⟨z,mr,rfl⟩:=fO.mp (show p∈rs.map (m8 K) by simpa only [t,jP] using pr);have av:w∈V:=(by rcases fA.mp h with e|h;{exact gX.mpr ⟨X K z.1 z.2,h8 _,e.symm⟩};{have e:=dT.mp h;exact gX.mpr ⟨X K z.1 (!z.2),h8 _,e.symm⟩});refine gZ.mpr ⟨av,?_⟩;intro Q;have j:=dp.mpr (e7.mp Q);change (!(xA n t).contains w)=true at zz;change (xA n t).contains w=true at j;rw[j] at zz;cases zz};{intro w Z;obtain⟨_,_,_,i⟩:=x w Z;exact i}
lemma up (R:aJ K qs)(Q:S.bQ≤6):let v:=nk (kA K (R.n++R.D));let n:=(J K.bi).length;let y:=1<<<n;let s:=jy y v;let z:=pR y s v []
 ∃U:O Nat,U.card≤(rB K).card/\z.Nodup/\z.toFinset⊆U/\
  v.length+v.countP vO+U.card≤6+n/\
  (∀w∈U,∃a∈(hZ n++s).toFinset∪U,
   ∃b∈(hZ n++s).toFinset∪U,a<w/\b<w/\a|||b=w):=by
 classical
 obtain⟨U,m,l,q,r⟩:=sN K R Q;let v:=nk (kA K (R.n++R.D));let n:=(J K.bi).length;let y:=1<<<n;let s:=jy y v;let z:=pR y s v [];obtain⟨d,t⟩:=si y s v [] fz
 have u:z.toFinset⊆U:=by
  intro w k;rcases (t w).mp (e7.mp k) with o|⟨p,hp,j,hf⟩;{cases o}
  . apply l;apply e7.mpr;unfold qg;rw[fw,f4];refine⟨eD.mpr ⟨p,hp,by rcases j with rfl|rfl<;>simp⟩,?_⟩;have e:w∉xA n v:=λhm=>by rw[(wT n v w).mpr hm] at hf;cases hf
    rw[tP λhc=>e (dp.mp hc)];rfl
 have x:∀w∈U,∃a∈(hZ n++s).toFinset∪U,
  ∃b∈(hZ n++s).toFinset∪U,a<w/\b<w/\a|||b=w:=by
  intro w k;obtain⟨a,ma,b,mb,la,lb,val⟩:=r w k
  have f:0<a:=by
   by_contra h;have V:a=0:=by omega
   rw[V,gt] at val;omega
  have g:0<b:=by
   by_contra h;have V:b=0:=by omega
   have hz:a|||0=a:=dy λi=>by simp
   rw[V,hz] at val;omega
  refine⟨a,?_,b,?_,la,lb,val⟩;{rcases eL.mp ma with Z|c;{exact eL.mpr (E (e7.mpr (lh f (e7.mp Z))))};{exact eL.mpr (L c)}};{rcases eL.mp mb with Z|c;{exact eL.mpr (E (e7.mpr (lh g (e7.mp Z))))};{exact eL.mpr (L c)}}
 exact⟨U,m,d,u,q,x⟩
end Target.a7
open G4.a8 G4.ad G4.a9
open Target ag
namespace ag
def xH (p:Nat)(a:aQ):=a.1.testBit p&&a.2.testBit p
def jz (p n:Nat)(a:aQ):=(a.1.testBit p&& !a.1.testBit n)||(a.2.testBit p&& !a.2.testBit n)
lemma DB {y:Y aQ}(p n:Nat)(z:∀a∈y,xH p a=false):(qy p n y).1=false:=by induction y with|nil=>rfl;|cons a y x=>rw[qy];have h:=z a (by simp);exact dE.mpr ⟨x (λb w=>z b (by simp[w])),h⟩
lemma CM {w:Y aQ}(p n:Nat)(x:∀a∈w,jz p n a=false):(qy p n w).2=true:=by induction w with|nil=>rfl;|cons a w u=>rw[qy];have h:=x a (by simp);have v:=u (λb t=>x b (by simp[t]));simp only[jz,dE,Bool.and_eq_false_imp,Bool.not_eq_false'] at h;have y:(!a.1.testBit p||a.1.testBit n)=true:=(by cases e:a.1.testBit p<;>simp[e,h.1]);have z:(!a.2.testBit p||a.2.testBit n)=true:=(by cases e:a.2.testBit p<;>simp[e,h.2]);simp[y,z,v]
def kH (z:Y aQ):Bool:=(List.range 36).all λp=> !jl.testBit p||(z.any (xH p) && (List.range 36).all λn=>jl.testBit n||z.any (jz p n))
lemma qE {N:Nat}{D:au N}{S:D.aA}(K:aD S){w:Y aQ}(v:(aj.A9 K).Perm w):kH w=true:=by let r:=(aj.lH K).map (aj.hI K);have qh:=aj.qh K;have y:aU r jl:=aj.qj K;have phys (a:aQ)(h:a∈(aj.A9 K).reverse):a∈w:=v.mem_iff.mp (eH.mp h);apply wR;intro p _;by_cases x:jl.testBit p=true;{simp only[x,fD,fE,eA];constructor;{by_contra! no;have z (a:aQ)(s:a∈(aj.A9 K).reverse):xH p a=false:=(by apply tP;intro u;exact no (wB ⟨a,phys a s,u⟩));have zero:=(uB qh p 0).1 (DB p 0 z);exact dS ((y.zeroAt zero).symm.trans x)};{apply wR;intro n _;by_cases t:jl.testBit n=true;{simp[t]};{simp only[tP t,fE];by_contra! no;have z (a:aQ)(s:a∈(aj.A9 K).reverse):jz p n a=false:=(by apply tP;intro u;exact no (wB ⟨a,phys a s,u⟩));exact t (y.monoAt ((uB qh p n).2 (CM p n z)) x)}}};{simp[tP x]}
def qF:Y Nat:=[0,2,4,5,7,9,10,11,13,16,18,19,21,23,24,28,30,31,32,33]
lemma tW:qF.all (λp=>decide (p<36)&&jl.testBit p)=true:=by decide +kernel
lemma Cd:jl<2^36:=by decide
def nT:Nat:=(2^36-1)^^^(jl&&&(2^36-1))
lemma CJ (n:Nat):nT.testBit n=(decide (n<36)&& !jl.testBit n):=by simp only[nT,f7,f0,d8];cases decide (n<36)<;>cases jl.testBit n<;>rfl
def sM:Y aQ->Nat|[]=>0|a::rs=>(a.1&&&a.2)|||sM rs
lemma DX (p:Nat)(z:Y aQ):(sM z).testBit p=z.any (xH p):=by induction z with|nil=>simp[sM];|cons a z y=>simp[sM,xH,Nat.testBit_or,Nat.testBit_and,y]
def pM (p:Nat):Y aQ->Nat
|[]=>nT
|a::z=>let m:=pM p z;let m:=if a.1.testBit p then m&&&a.1 else m;if a.2.testBit p then m&&&a.2 else m
lemma E5 (p n:Nat)(z:Y aQ):(pM p z).testBit n=(nT.testBit n&& !(z.any (jz p n))):=by
 induction z with
 |nil=>simp[pM]
 |cons a z y=>
  simp only[pM,fH,Bool.not_or,jz]
  cases w:a.1.testBit p<;>cases x:a.2.testBit p <;>
   simp[Nat.testBit_and,y] <;>
   cases nT.testBit n<;>cases a.1.testBit n<;>cases a.2.testBit n<;>cases z.any (jz p n)<;>rfl
def rh (m a:Nat)(z:Bool):Nat:=if z then m&&&a else m
lemma BR (m a b:Nat)(y z:Bool):rh (rh m a y) b z=rh (rh m b z) a y:=by unfold rh;cases y<;>cases z;{rfl};{rfl};{rfl};{apply dy;intro k;simp only[gJ,f0];cases m.testBit k<;>cases a.testBit k<;>cases b.testBit k<;>rfl}
lemma Fd (m x a:Nat)(z:Bool):m&&&rh x a z=rh m a z&&&x:=by unfold rh;cases z;{rfl};{apply dy;intro k;simp only[gJ,f0];cases m.testBit k<;>cases x.testBit k<;>cases a.testBit k<;>rfl}
lemma EW (m a x:Nat)(z:Bool):rh m a z&&&x=rh (m&&&x) a z:=by unfold rh;cases z;{rfl};{apply dy;intro k;simp only[gJ,f0];cases m.testBit k<;>cases a.testBit k<;>cases x.testBit k<;>rfl}
def rT (p m:Nat):Y aQ->Bool
|[]=>m==0
|a::y=>let z:=rh (rh m a.1 (a.1.testBit p)) a.2 (a.2.testBit p);if z==0 then true else rT p z y
lemma FA (p m:Nat)(y:Y aQ)(z:m&&&nT=m)(h:m&&&pM p y=0):rT p m y=true:=by induction y generalizing m with|nil=>simp only[pM] at h;rw[z] at h;simp[rT,h];|cons a y x=>unfold rT;dsimp only;split;{rfl};{apply x;{rw[EW,EW,z]};{change m&&&rh (rh (pM p y) a.1 (a.1.testBit p)) a.2 (a.2.testBit p)=0 at h;rw[Fd,Fd,BR] at h;exact h}}
lemma Fz {p:Nat}{z:Y aQ}(h:pM p z=0):rT p nT z=true:=FA p nT z (by apply dy;intro k;simp) (by rw[h];apply dy;intro k;simp)
lemma Fq {w:Y aQ}(h:kH w=true):(sM w&&&jl)=jl:=by apply dy;intro p;rw[f0];cases y:jl.testBit p;{simp};{simp only[fG];have v:p<36:=(by by_contra u;have x:jl<2^p:=dY Cd (dF (by omega) (by omega));rw[dh x] at y;cases y);have z:=uL h p (vA v);simp only[y,fD,fE,eA] at z;rw[DX];exact z.1}
lemma Fx {x:Y aQ}(h:kH x=true){p:Nat}(v:p∈qF):pM p x=0:=by have z:=uL tW p v;simp only[eA,e9] at z;have y:=uL h p (vA z.1);simp only[z.2,fD,fE,eA] at y;apply dy;intro n;rw[E5,CJ,eB];by_cases w:n<36;{have u:=uL y.2 n (vA w);cases t:jl.testBit n<;>simp_all};{simp[w]}
def EZ (z:Y aQ):Bool:=(sM z&&&jl)==jl&&qF.all (λp=>rT p nT z)
def Fg:Y aQ->Nat
|[]=>0
|a::z=>lor (land a.1 a.2) (Fg z)
lemma Cj:∀z,Fg z=sM z
|[]=>rfl
|a::z=>by unfold Fg sM;rw[Cj z];rfl
def wJ (z m:Nat):Y aQ->Bool
|[]=>beq m 0
|a::w=>let x:=match beq (land a.1 z) 0 with|true=>m|false=>land m a.1;let y:=match beq (land a.2 z) 0 with|true=>x|false=>land x a.2;match beq y 0 with|true=>true|false=>wJ z y w
lemma xX (p:Nat):∀(m:Nat)(z:Y aQ),wJ (shiftLeft 1 p) m z=rT p m z
|m,[]=>by unfold wJ rT;apply uS;simp[Nat.beq_eq]
|m,a::z=>by
  unfold wJ rT rh;dsimp only;rw[G4.ad.u,G4.ad.u];have u:(match !a.1.testBit p with|true=>m|false=>land m a.1)=(if a.1.testBit p then m&&&a.1 else m):=(by cases a.1.testBit p<;>rfl);rw[u];have v:(match !a.2.testBit p with|true=>(if a.1.testBit p then m&&&a.1 else m)|false=>land (if a.1.testBit p then m&&&a.1 else m) a.2)=(if a.2.testBit p then (if a.1.testBit p then m&&&a.1 else m)&&&a.2 else (if a.1.testBit p then m&&&a.1 else m)):=(by cases a.2.testBit p<;>rfl);rw[v];generalize w:(if a.2.testBit p then (if a.1.testBit p then m&&&a.1 else m)&&&a.2 else (if a.1.testBit p then m&&&a.1 else m))=m';rw[xX p m' z];cases x:beq m' 0
  . have y:(m'==0)=false:=dJ.mpr λh=>by rw[h] at x;cases x
    rw[y];rfl
  . rw[Q0 x];rfl
def Au:Y Nat:=[1,4,16,32,128,512,2048,8192,524288,2097152,16777216,268435456,2147483648,8589934592]
def As:Y Nat:=[0,2,4,5,7,9,11,13,19,21,24,28,31,33]
lemma At:Au=As.map (shiftLeft 1):=rfl
lemma zO:As.all (λp=>qF.contains p)=true:=by decide
def xw (z:Y aQ):Bool:=match beq (land (Fg z) jl) jl with|false=>false|true=>Au.all (λy=>wJ y nT z)
lemma xZ {z:Y aQ}(h:EZ z=true):xw z=true:=by unfold EZ at h;rw[eA,gE,ez] at h;unfold xw;rw[Cj];change (match beq (sM z&&&jl) jl with|false=>false|true=>_)=true;rw[Q3 h.1];dsimp only;rw[At,ez];intro w y;obtain⟨p,x,rfl⟩:=wA y;rw[xX];exact h.2 p (dp.mp (uL zO p x))
def lI:Y Nat:=[0,128,136,160,168,170,192,200,204,224,232,234,236,238,240,248,250,252,254]
def wk (a b c:Bool):Nat:=a.toNat+2*b.toNat+4*c.toNat
def kE (k a b c:Nat):Nat:=
 let all:=a|||b|||c;let x:=all^^^a;let y:=all^^^b;let z:=all^^^c
 (if k.testBit 1 then a&&&y&&&z else 0) |||
 (if k.testBit 2 then x&&&b&&&z else 0) |||
 (if k.testBit 3 then a&&&b&&&z else 0) |||
 (if k.testBit 4 then x&&&y&&&c else 0) |||
 (if k.testBit 5 then a&&&y&&&c else 0) |||
 (if k.testBit 6 then x&&&b&&&c else 0) |||
 (if k.testBit 7 then a&&&b&&&c else 0)
lemma iS (k a b c p:Nat)(z:k.testBit 0=false):(kE k a b c).testBit p=k.testBit (wk (a.testBit p) (b.testBit p) (c.testBit p)):=by have I (i v:Nat):(if k.testBit i then v else 0).testBit p=(k.testBit i&&v.testBit p):=(by cases k.testBit i<;>simp);unfold kE;simp only[fj,I,f0,f7];cases a.testBit p<;>cases b.testBit p<;>cases c.testBit p<;>simp[wk,z]
lemma Dg:lI.all (λk=> !k.testBit 0)=true:=by decide
lemma zd:lI.all (λi=>lI.all (λj=>lI.contains (i|||j)&&lI.contains (i&&&j)))=true:=by decide +kernel
lemma ng {k:Nat}(h:k∈lI):k.testBit 0=false:=by simpa using uL Dg k h
lemma EE (a b c:Bool):testBit 170 (wk a b c)=a:=by cases a<;>cases b<;>cases c<;>decide
lemma ED (a b c:Bool):testBit 204 (wk a b c)=b:=by cases a<;>cases b<;>cases c<;>decide
lemma EC (a b c:Bool):testBit 240 (wk a b c)=c:=by cases a<;>cases b<;>cases c<;>decide
lemma BE {w a b c:Nat}(h:aU [a,b,c] w):∃k∈lI,kE k a b c=w:=by induction h with|zero=>refine⟨0,by decide,?_⟩;simp[kE];|prev z=>{simp only[fA,eJ,or_false] at z;rcases z with rfl|rfl|rfl;{refine⟨170,by decide,dy λp=>?_⟩;rw[iS _ _ _ _ _ (by decide)];exact EE _ _ _};{refine⟨204,by decide,dy λp=>?_⟩;rw[iS _ _ _ _ _ (by decide)];exact ED _ _ _};{refine⟨240,by decide,dy λp=>?_⟩;rw[iS _ _ _ _ _ (by decide)];exact EC _ _ _}}|join _ _ x y=>obtain⟨i,u,rfl⟩:=x;obtain⟨j,v,rfl⟩:=y;have z:=dp.mp (vB (uL (uL zd i u) j v)).1;refine⟨i|||j,z,dy λp=>?_⟩;simp only[fj,iS _ _ _ _ _ (ng z),iS _ _ _ _ _ (ng u),iS _ _ _ _ _ (ng v)];|meet _ _ x y=>obtain⟨i,u,rfl⟩:=x;obtain⟨j,v,rfl⟩:=y;have z:=dp.mp (vB (uL (uL zd i u) j v)).2;refine⟨i&&&j,z,dy λp=>?_⟩;simp only[f0,iS _ _ _ _ _ (ng z),iS _ _ _ _ _ (ng u),iS _ _ _ _ _ (ng v)]
end ag
namespace Target.a7
open G4 G4.a9 G4.ad G4.a8 Target
def zA (m:aM)(z:Y H):Bool:=z.all λc=>(List.range (J m).length).any λv=>G4.ad.i4 v c
set_option maxHeartbeats 1000000 in lemma lN {N:Nat}{D:au N}{S:D.aA}(K:aD S)(z:S.bQ≤6):rq (jV K z) (BP (J K.bi).length (ro K.bi true) (ro K.bi false) K.P.W):=by let u:=K.P.c;let x (v:K.Q):=wU K z v;let G:=ro K.bi true;let Z:=ro K.bi false;have n (a b:K.Q)(h:qB G a.val b.val=true):S.p (u a) (u b):=(K.P.Bg a b).mp (K.Es (i1:=true) (v:=a) (w:=b) h);have q (a b:K.Q)(h:qB Z a.val b.val=true):¬S.p (u a) (u b):=(by intro e;have y:=(K.P.Bg a b).mpr e;rw[K.Es (i1:=false) (v:=a) (w:=b) h] at y;contradiction);have t:=uH S u K.P.K K.P.V x G Z K.P.W 6 n q K.P.D9 z;intro c o;obtain⟨r,s,p⟩:=t c o;exact⟨r,s,⟨p.left,p.right,p.D,p.n⟩⟩
end Target.a7
namespace ag
lemma jE (a b p:Nat):(land a b).testBit p=(a.testBit p&&b.testBit p):=f0 a b p
lemma qN (a b p:Nat):(lor a b).testBit p=(a.testBit p||b.testBit p):=fj a b p
lemma ka {a b:Nat}(h:a≠b):beq a b=false:=by cases z:beq a b;{rfl};{exact absurd (Qe z) h}
lemma aU.mono {u v:Y Nat}{w:Nat}(h:aU u w)(z:∀a∈u,a∈v):aU v w:=by induction h with|zero=>exact .zero;|prev m=>exact .prev (z _ m);|join _ _ x y=>exact .join x y;|meet _ _ x y=>exact .meet x y
lemma rV (b x y:Nat):b|||(x&&&y)=(b|||x)&&&(b|||y):=dy λp=>by simp only[fj,f0];cases b.testBit p<;>cases x.testBit p<;>cases y.testBit p<;>rfl
lemma tr (b x y:Nat):b|||(x|||y)=(b|||x)|||(b|||y):=dy λp=>by simp only[fj];cases b.testBit p<;>cases x.testBit p<;>cases y.testBit p<;>rfl
lemma aU.shift_or {p o:Y Nat}{b u:Nat}(h:aU p u)(x:∀w∈p,b|||w=b\/b|||w∈o):∃v,aU o v/\b|||v=b|||u:=by induction h with|zero=>exact⟨0,.zero,rfl⟩;|prev m=>{rcases x _ m with l|n;{exact⟨0,.zero,by simp[l]⟩};{exact⟨b|||_,.prev n,by rw[<- fX,gA]⟩}}|join _ _ ih1 ih2=>obtain⟨s,y,q⟩:=ih1;obtain⟨t,z,r⟩:=ih2;exact⟨s|||t,.join y z,by rw[tr,q,r,<- tr]⟩;|meet _ _ ih1 ih2=>obtain⟨s,y,q⟩:=ih1;obtain⟨t,z,r⟩:=ih2;exact⟨s&&&t,.meet y z,by rw[rV,q,r,<- rV]⟩
lemma aU.nil_eq {v:Nat}(h:aU [] v):v=0:=by induction h with|zero=>rfl;|prev m=>cases m;|join _ _ a b=>rw[a,b];rfl;|meet _ _ a b=>rw[a,b];rfl
lemma aU.singleton_eq {x v:Nat}(h:aU [x] v):v=0\/v=x:=by
 induction h with
 |zero=>exact E rfl
 | prev m=>exact L (dT.mp m)
 | join _ _ a b=>
  rcases a with rfl|rfl<;>rcases b with rfl|rfl <;>
   first|exact E rfl|exact L (gt _)|exact L (Nat.or_zero _)|exact L (gA _)
 | meet _ _ a b=>
  rcases a with rfl|rfl<;>rcases b with rfl|rfl <;>
   first|exact E rfl|exact E (Nat.zero_and _)|exact E (Nat.and_zero _)|exact L (Nat.and_self _)
def lp (x:Nat):Y Nat->Bool
|[]=>false
|y::z=>match beq x y with|true=>true|false=>lp x z
lemma ov (x:Nat):∀xs,lp x xs=true<->x∈xs
|[]=>by simp[lp]
|y::z=>by simp only[lp];cases h:beq x y;{simp[Qd h,ov x z]};{simp[Qe h]}
def m (y x:Nat)(z:Y Nat):Y Nat:=match beq (land x y) y with|false=>z|true=>match lp x z with|true=>z|false=>x::z
lemma lf {z x:Nat}{y:Y Nat}(w:land x z=z):x∈m z x y:=by simp only[m,w,fU];cases v:lp x y;{exact dQ};{exact (ov x y).mp v}
lemma lT {z x y:Nat}{w:Y Nat}(v:y∈w):y∈m z x w:=by unfold m;cases beq (land x z) z;{exact v};{cases lp x w;{exact dz x v};{exact v}}
def Bx (z b:Nat):Y Nat:=match beq (land b z) z with|true=>[b]|false=>[]
def Bw (z b x:Nat):Y Nat:=m z b (m z x [])
def A2 (z b x y:Nat):Y Nat:=m z b (m z (land x y) (m z x (m z y (m z (lor x y) []))))
def zm (w b x y z t s u v:Nat):Y Nat:=m w b (m w (land t z) (m w t (m w s (m w u (m w v (m w (lor t u) (m w (lor s u) (m w (lor v u) (m w x (m w y (m w z (m w (lor x u) (m w (lor y s) (m w (lor z t) (m w (lor x y) (m w (lor x z) (m w (lor y z) (m w (lor (lor x y) z) []))))))))))))))))))
def A1 (w b x y z:Nat):Y Nat:=let u:=land x y;let v:=land x z;zm w b x y z u v (land y z) (lor u v)
def o4 (b:Nat):Y Nat->Y Nat
|[]=>[]
|w::y=>let z:=o4 b y;let x:=lor b w;match beq x b with|true=>z|false=>match lp x z with|true=>z|false=>x::z
def nm (w b:Nat)(v:Y Nat):Y Nat:=match o4 b v with|[]=>Bx w b|[x]=>Bw w b x|[x,y]=>A2 w b x y|[x,y,z]=>A1 w b x y z|_=>[]
lemma vJ (b:Nat):∀x:Y Nat,(o4 b x).length≤x.length/\(∀w∈x,b|||w=b\/b|||w∈o4 b x)/\(∀g∈o4 b x,b|||g=g)
|[]=>⟨gm 0,λ_ h=>Qc (eJ h),λ_ h=>Qc (eJ h)⟩
|w::x=>by obtain⟨y,z,v⟩:=vJ b x;simp only[o4];cases q:beq (lor b w) b;{cases s:lp (lor b w) (o4 b x);{refine⟨Nat.succ_le_succ y,λu t=>(tR t).elim (λe=>by subst e;exact L dQ) (λm=>(z u m).imp_right (dz _)),λg r=>(tR r).elim (λe=>by subst e;change b|||(b|||w)=b|||w;rw[<- fX,gA]) (v g)⟩};{exact⟨Nat.le_succ_of_le y,λu t=>(tR t).elim (λe=>by subst e;exact L ((ov _ _).mp s)) (z u),v⟩}};{exact⟨Nat.le_succ_of_le y,λu t=>(tR t).elim (λe=>by subst e;exact E (Qe q)) (z u),v⟩}
def Bv (i:Nat)(x y z:Bool):Bool:=match i with|0=>false|1=>(x&&y)&&z|2=>x&&y|3=>x&&z|4=>y&&z|5=>(x&&y)||(x&&z)|6=>(x&&y)||(y&&z)|7=>(x&&z)||(y&&z)|8=>((x&&y)||(x&&z))||(y&&z)|9=>x|10=>y|11=>z|12=>x||(y&&z)|13=>y||(x&&z)|14=>z||(x&&y)|15=>x||y|16=>x||z|17=>y||z|_=>x||y||z
def mW (i b x y z:Nat):Nat:=match i with|0=>b|1=>land (land x y) z|2=>land x y|3=>land x z|4=>land y z|5=>lor (land x y) (land x z)|6=>lor (land x y) (land y z)|7=>lor (land x z) (land y z)|8=>lor (lor (land x y) (land x z)) (land y z)|9=>x|10=>y|11=>z|12=>lor x (land y z)|13=>lor y (land x z)|14=>lor z (land x y)|15=>lor x y|16=>lor x z|17=>lor y z|_=>lor (lor x y) z
lemma oZ:∀k∈lI,∃i<19,∀x y z:Bool,k.testBit (wk x y z)=Bv i x y z:=by decide
lemma wS {i b x y z p:Nat}(q:b|||x=x)(r:b|||y=y)(s:b|||z=z):(mW i b x y z).testBit p=(b.testBit p||Bv i (x.testBit p) (y.testBit p) (z.testBit p)):=by
 have t:b.testBit p=true->x.testBit p=true:=λh=>by rw[<- q,fj,h];rfl
 have u:b.testBit p=true->y.testBit p=true:=λh=>by rw[<- r,fj,h];rfl
 have v:b.testBit p=true->z.testBit p=true:=λh=>by rw[<- s,fj,h];rfl
 match i with
 | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|_+18=>cases w:b.testBit p;{dsimp only[mW,Bv];simp only[qN,jE,w,fE]};{dsimp only[mW,Bv];simp only[qN,jE,w,t w,u w,v w,fT,Qv,Bool.or_self]}
lemma t4 {w b x y z k:Nat}(s:k∈lI)(o:b|||x=x)(q:b|||y=y)(r:b|||z=z)(u:land (b|||kE k x y z) w=w):b|||kE k x y z∈A1 w b x y z:=by
 obtain⟨i,n,v⟩:=oZ k s;have t:b|||kE k x y z=mW i b x y z:=dy λp=>by rw[fj,iS k x y z p (ng s),v,wS o q r]
 rw[t] at u ⊢;unfold A1 zm
 match i with
  | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18=>dsimp only[mW] at u ⊢;repeat (first|exact lf u|apply lT)
  | _+19=>omega
lemma AC {z b x y v:Nat}(n:aU [x,y] v)(t:b|||x=x)(o:b|||y=y)(s:land (b|||v) z=z):b|||v∈A2 z b x y:=by
 have j:aU [x,y,x] v:=n.mono λa m=>by simp only[fA,eJ,or_false] at m ⊢;tauto
 obtain⟨k,r,rfl⟩:=BE j;obtain⟨i,q,w⟩:=oZ k r
 have l:b|||kE k x y x=b\/b|||kE k x y x=land x y\/b|||kE k x y x=x\/b|||kE k x y x=y\/b|||kE k x y x=lor x y:=by
  have u:b|||kE k x y x=mW i b x y x:=dy λp=>by rw[fj,iS k x y x p (ng r),w,wS t o t]
  rw[u]
  match i,q with
  | 0,_=>exact E rfl
  | 2,_=>exact L (E rfl)
  | 1,_|4,_|6,_=>exact L (E (dy λp=>by dsimp only[mW];simp only[qN,jE];cases x.testBit p<;>cases y.testBit p<;>rfl))
  | 9,_|11,_=>exact L (L (E rfl))
  | 3,_|16,_=>exact L (L (E (dy λp=>by dsimp only[mW];simp only[qN,jE];cases x.testBit p<;>rfl)))
  | 5,_|7,_|8,_|12,_|14,_=>exact L (L (E (dy λp=>by dsimp only[mW];simp only[qN,jE];cases x.testBit p<;>cases y.testBit p<;>rfl)))
  | 10,_=>exact L (L (L (E rfl)))
  | 15,_=>exact L (L (L (L rfl)))
  | 13,_|17,_|18,_=>exact L (L (L (L (dy λp=>by dsimp only[mW];simp only[qN,jE];cases x.testBit p<;>cases y.testBit p<;>rfl))))
  | _+19,q=>omega
 unfold A2
 rcases l with e|e|e|e|e<;>rw[e] at s ⊢ <;>
  repeat (first|exact lf s|apply lT)
lemma ve {r b:Nat}{q:Y Nat}(n:q.length≤3){u:Nat}(j:aU q u)(t:land (b|||u) r=r):b|||u∈nm r b q:=by
 obtain⟨m,o,w⟩:=vJ b q;obtain⟨v,p,h⟩:=j.shift_or o;have s:(o4 b q).length≤3:=m.trans n;rw[<- h] at t ⊢;unfold nm;generalize l:o4 b q=gs at p w s;rcases gs with _|⟨x,_|⟨y,_|⟨z,_|⟨_,_⟩⟩⟩⟩;{rw[p.nil_eq,Nat.or_zero] at t ⊢;simp only[Bx,t,fU];exact dQ};{unfold Bw;rcases p.singleton_eq with rfl|rfl;{rw[Nat.or_zero] at t ⊢;exact lf t};{rw[w v dQ] at t ⊢;exact lT (lf t)}};{exact AC p (w x dQ) (w y (dz _ dQ)) t}
 . obtain⟨k,i,rfl⟩:=BE p;exact t4 i (w x dQ) (w y (dz _ dQ)) (w z (dz _ (dz _ dQ))) t
 . simp only[eG] at s;omega
lemma nX (w p:Nat):beq (land w (1<<<p)) 0= !w.testBit p:=by
 cases h:beq (land w (1<<<p)) 0
 . have x:land w (1<<<p)≠0:=Qd h;suffices w.testBit p=true by simp[this]
   by_contra u;have y:w.testBit p=false:=tP u;apply x;apply dy;intro k;rw[jE,eB,du];by_cases v:k=p;{subst v;simp[y]}
   . by_cases z:p≤k
     . have r:(1:Nat).testBit (k-p)=false:=tP λh=>by rw[Qj] at h;omega
       simp[z,r]
     . simp[z]
 . have u:land w (1<<<p)=0:=Qe h;suffices w.testBit p=false by simp[this]
   cases s:w.testBit p;{rfl};{have t:=gK (·.testBit p) u;rw[jE,eB,s,du] at t;simp at t}
def lj (z:Nat):Nat->Y Nat->Nat
|c,[]=>c
|c,w::y=>match beq (land w z) 0 with|true=>lj z c y|false=>let x:=land c w;match beq x 0 with|true=>0|false=>lj z x y
lemma m5 (p k:Nat):∀(c:Nat)(u:Y Nat),(lj (1<<<p) c u).testBit k=true->c.testBit k=true/\∀w∈u,w.testBit p=true->w.testBit k=true
|c,[],h=>⟨h,λ_ hm=>Qc (eJ hm)⟩
|c,w::u,h=>by simp only[lj,nX] at h;cases y:w.testBit p;{simp only[y,fo] at h;obtain⟨q,z⟩:=m5 p k c u h;exact⟨q,λx s=>(tR s).elim (λe=>by rw[e,y];intro r;cases r) (z x)⟩};{simp only[y,fD] at h;cases t:beq (land c w) 0;{simp only[t] at h;obtain⟨v,z⟩:=m5 p k (land c w) u h;rw[jE,eA] at v;exact⟨v.1,λx s=>(tR s).elim (λe _=>e▸v.2) (z x)⟩};{simp only[t] at h;rw[eB] at h;cases h}}
def kv:Nat->Y Nat->Nat
|z,[]=>z
|z,w::y=>kv (lor z w) y
lemma zj (p:Nat):∀(z:Nat)(y:Y Nat),(kv z y).testBit p=true<->z.testBit p=true\/∃w∈y,w.testBit p=true
|z,[]=>by simp[kv]
|z,w::y=>by simp only[kv,zj p,qN,f3,fA,exists_eq_or_imp];tauto
lemma nU {a u p:Nat}{y:Y Nat}(s:aU y u)(v:(kv a y).testBit p=false):(a|||u).testBit p=false:=by
 have z:¬(a.testBit p=true\/∃w∈y,w.testBit p=true):=λh=>by rw[(zj p a y).mpr h] at v;cases v
 have r:a.testBit p=false:=tP λh=>z (E h);have x:u.testBit p=false:=s.zeroAt λw t=>tP λh=>z (L ⟨w,t,h⟩);simp[Nat.testBit_or,r,x]
def sr {α:Type}(f:α->aQ)(x:Nat):Nat->Y α->Nat
|z,[]=>z
|z,w::v=>let y:=f w;let i:=match beq (land y.1 x) 0 with|true=>z|false=>land z y.1;let g:=match beq (land y.2 x) 0 with|true=>i|false=>land i y.2;match beq g 0 with|true=>0|false=>sr f x g v
lemma vq {α:Type}(f:α->aQ)(p k:Nat):∀(c0:Nat)(y:Y α),(sr f (1<<<p) c0 y).testBit k=true->c0.testBit k=true/\∀z∈y,((f z).1.testBit p=true->(f z).1.testBit k=true)/\((f z).2.testBit p=true->(f z).2.testBit k=true)
|c0,[],h=>⟨h,λ_ hm=>Qc (eJ hm)⟩
|c0,z::l,h=>by
  simp only[sr,nX] at h;set i:=match !(f z).1.testBit p with|true=>c0|false=>land c0 (f z).1
  set g:=match !(f z).2.testBit p with|true=>i|false=>land i (f z).2
  cases n:beq g 0;{simp only[n] at h;obtain⟨s,w⟩:=vq f p k g l h;have u:i.testBit k=true/\((f z).2.testBit p=true->(f z).2.testBit k=true):=(by cases q:(f z).2.testBit p;{exact⟨by simpa[g,q] using s,λt=>Qc (dS t)⟩};{have v:(land i (f z).2).testBit k=true:=(by simpa[g,q] using s);rw[jE,eA] at v;exact⟨v.1,λ_=>v.2⟩});have r:c0.testBit k=true/\((f z).1.testBit p=true->(f z).1.testBit k=true):=(by cases o:(f z).1.testBit p;{exact⟨by simpa[i,o] using u.1,λt=>Qc (dS t)⟩};{have v:(land c0 (f z).1).testBit k=true:=(by simpa[i,o] using u.1);rw[jE,eA] at v;exact⟨v.1,λ_=>v.2⟩});exact⟨r.1,λx m=>(tR m).elim (λe=>e▸⟨r.2,u.2⟩) (w x)⟩};{simp only[n] at h;rw[eB] at h;cases h}
def iA {α:Type}(f:α->aQ)(y:Nat)(z:Y α):Y Nat->Y (Nat×Nat)
|[]=>[]
|w::x=>let c:=sr f w y z;match beq c 0 with|true=>iA f y z x|false=>(w,c)::iA f y z x
lemma lK {α:Type}{f:α->aQ}{w t:Nat}{z:Y α}:∀{s:Y Nat},(∀u∈s,∃p,u=1<<<p/\t.testBit p=true)->∀{u c:Nat},(u,c)∈iA f w z s->∃p,u=1<<<p/\t.testBit p=true/\c≠0/\∀k,c.testBit k=true->w.testBit k=true/\∀it∈z,((f it).1.testBit p=true->(f it).1.testBit k=true)/\((f it).2.testBit p=true->(f it).2.testBit k=true)
|[],_,_,_,v=>by cases v
|o::l,r,u,c,v=>by
  simp only[iA] at v;have y:=λx j=>r x (dz _ j);cases m:beq (sr f o w z) 0
  . simp only[m] at v;rcases tR v with g|i
    . injection g with h1 h2;subst h1;subst h2
      obtain⟨p,q,n⟩:=r u dQ;exact⟨p,q,n,Qd m,λk h=>vq f p k w z (q▸h)⟩
    . exact lK y i
  . simp only[m] at v;exact lK y v
def ik (x:Y Nat):Y (Nat×Nat)->Nat->Y (Nat×Nat)->Nat×Y (Nat×Nat)
|[],z,y=>(z,y)
|(w,c)::u,z,y=>let v:=lj w c x;match beq v 0 with|true=>ik x u z y|false=>ik x u (lor z w) ((w,v)::y)
lemma jK (u:Y Nat):∀(n z:Y (Nat×Nat)) (y:Nat),(∀k,y.testBit k=true<->∃x∈z,x.1.testBit k=true)->let t:=ik u n y z
 (∀k,t.1.testBit k=true<->∃x∈t.2,x.1.testBit k=true)/\
 (∀x∈t.2,x∈z\/∃c,(x.1,c)∈n/\x.2=lj x.1 c u/\x.2≠0)
 | [],z,y,w=>⟨w,λ_ v=>E v⟩
 | (s,c)::m,z,y,w=>by
  simp only[ik];cases j:beq (lj s c u) 0
  . have r:∀k,(lor y s).testBit k=true<->∃x∈(s,lj s c u)::z,x.1.testBit k=true:=λk=>by rw[qN,f3,w k];exact⟨λh=>h.elim (λ⟨x,v,q⟩=>⟨x,dz _ v,q⟩) (λq=>⟨_,dQ,q⟩),λ⟨x,v,q⟩=>(tR v).elim (λe=>L (by subst e;exact q)) (λp=>E ⟨x,p,q⟩)⟩
    obtain⟨o,p⟩:=jK u m ((s,lj s c u)::z) (lor y s) r;refine⟨o,λx v=>(p x v).elim (λl=>(tR l).elim (λe=>by subst e;exact L ⟨c,dQ,rfl,Qd j⟩) E) (λ⟨c0,h2,h3,h4⟩=>L ⟨c0,dz _ h2,h3,h4⟩)⟩
  . obtain⟨o,p⟩:=jK u m z y w;exact⟨o,λx v=>(p x v).imp_right λ⟨c0,h2,h3,h4⟩=>⟨c0,dz _ h2,h3,h4⟩⟩
def pY (z:Nat):Y (Nat×Nat)->Bool
|[]=>false
|(_,c)::y=>match beq (land c z) 0 with|false=>true|true=>pY z y
lemma sI (z:Nat):∀rws,pY z rws=true->∃x y,(x,y)∈rws/\land y z≠0
|[],h=>by cases h
|(x,y)::t,h=>by simp only[pY] at h;cases v:beq (land y z) 0;{exact⟨x,y,dQ,Qd v⟩};{simp only[v] at h;obtain⟨a,b,u,w⟩:=sI z t h;exact⟨a,b,dz _ u,w⟩}
def mJ (z:Nat)(x:Y Nat):Y Nat->Bool
|[]=>false
|w::y=>match beq (lj w z x) 0 with|false=>true|true=>mJ z x y
lemma rp (z:Nat)(y:Y Nat):∀psM,mJ z y psM=true->∃x∈psM,lj x z y≠0
|[],h=>by cases h
|x::w,h=>by simp only[mJ] at h;cases u:beq (lj x z y) 0;{exact⟨x,dQ,Qd u⟩};{simp only[u] at h;obtain⟨a,t,v⟩:=rp z y w h;exact⟨a,dz _ t,v⟩}
lemma rj {w z:Nat}{y:Y (Nat×Nat)}(u:∀k,z.testBit k=true<->∃x∈y,x.1.testBit k=true)(h:land w z≠z):∃x∈y,∃p,x.1.testBit p=true/\w.testBit p=false:=by have q:∃p,(land w z).testBit p≠z.testBit p:=(by by_contra! hall;exact h (dy hall));obtain⟨p,t⟩:=q;rw[jE] at t;have v:z.testBit p=true:=(by cases o:z.testBit p<;>[rw[o,fu] at t;rfl];exact absurd rfl t);have r:w.testBit p=false:=(by cases o:w.testBit p<;>[rfl;rw[o,v] at t];exact absurd rfl t);obtain⟨x,n,s⟩:=(u p).mp v;exact⟨x,n,p,s,r⟩
lemma oj {p q:Nat}(h:(1<<<p).testBit q=true):q=p:=by rw[du] at h;simp only[eA,e9,Qj] at h;omega
lemma iD {c:Nat}(h:c≠0):∃k,c.testBit k=true:=by by_contra! no;exact h (dy λi=>by simpa using no i)
def B2 {α:Type}:Y α->Y (α×Y α)
|[]=>[]
|x::z=>(x,z)::(B2 z).map λ(y,w)=>(y,x::w)
lemma rH {α:Type}:∀{s:Y α}{x:α}{w:Y α},(x::w).Perm s->∃rem',(x,rem')∈B2 s/\w.Perm rem'
|[],_,_,r=>by have:=r.length_eq;simp at this
|y::p,x,w,r=>by
  have q:x∈y::p:=r.mem_iff.mp dQ;rcases tR q with rfl|n;{exact⟨p,dQ,r.cons_inv⟩}
  . obtain⟨t,z⟩:∃t,p.Perm (x::t):=by obtain⟨l,m,rfl⟩:=Qx n;exact⟨l++m,List.perm_middle⟩
    obtain⟨o,v,u⟩:=rH z.symm;exact⟨y::o,dz _ (Q7 ⟨(x,o),v,rfl⟩),((r.trans (ft y (z.trans (ft x u)))).trans (fv x y o)).cons_inv⟩
def rR:Y Nat:=qF.map (1<<<·)
def xR:Y (Nat×Nat):=qF.map λp=>(1<<<p,nT)
lemma wH:∀z∈rR,∃p,z=1<<<p/\jl.testBit p=true:=by intro z x;obtain⟨p,y,rfl⟩:=wA x;exact⟨p,rfl,(vB (uL tW p y)).2⟩
lemma yW:∀x∈xR,∃p,x.1=1<<<p/\jl.testBit p=true/\x.2=nT:=by intro x y;obtain⟨p,z,rfl⟩:=wA y;exact⟨p,rfl,(vB (uL tW p z)).2,rfl⟩
lemma CH:∀k,nT.testBit k=true->jl.testBit k=false:=by intro k z;rw[CJ] at z;simpa using (vB z).2
def uZ (z:Nat):Y Nat->Nat->Nat
|[],m=>m
|w::y,m=>match beq (land w z) 0 with|true=>uZ z y m|false=>uZ z y (land m w)
lemma s3 (t k:Nat):∀(u:Y Nat)(z:Nat),(uZ t u z).testBit k=true->z.testBit k=true/\∀w∈u,beq (land w t) 0=false->w.testBit k=true
|[],z,h=>⟨h,λ_ hm=>Qc (eJ hm)⟩
|w::u,z,h=>by simp only[uZ] at h;cases q:beq (land w t) 0<;>simp only[q] at h;{obtain⟨s,y⟩:=s3 t k u (land z w) h;rw[jE,eA] at s;exact⟨s.1,λx r v=>(tR r).elim (λe=>e▸s.2) (λm=>y x m v)⟩};{obtain⟨s,y⟩:=s3 t k u z h;exact⟨s,λx r v=>(tR r).elim (λe=>by rw[e,q] at v;cases v) (λm=>y x m v)⟩}
def o8 (a z:Nat)(x:Y Nat):Y (Nat×Nat)->Nat->Nat
|[],y=>y
|(w,_)::v,y=>match beq (land a w) 0 with|false=>o8 a z x v y|true=>o8 a z x v (lor y (uZ w x z))
lemma mR {a u:Nat}{l:Y Nat}(e:aU l u)(t:Nat):∀(q:Y (Nat×Nat)) (r:Nat),(∀x∈q,∃p,x.1=1<<<p/\(a|||u).testBit p=true)->(∀k,r.testBit k=true->(a|||u).testBit k=true)->∀k,(o8 a t l q r).testBit k=true->(a|||u).testBit k=true
|[],r,_,v,k,n=>v k n
|(c,c0)::d,r,z,v,k,n=>by simp only[o8] at n;cases o:beq (land a c) 0<;>simp only[o] at n;{exact mR e t d r (λy i=>z y (dz _ i)) v k n};{refine mR e t d _ (λy i=>z y (dz _ i)) (λj b=>?_) k n;rw[qN,f3] at b;rcases b with Q|V;{exact v j Q};{obtain⟨p,m,s⟩:=z (c,c0) dQ;dsimp only at m;subst m;rw[nX,ed] at o;have g:u.testBit p=true:=(by rw[fj,o,fE] at s;exact s);have f:u.testBit j=true:=e.monoAt (λw Z h=>(s3 (1<<<p) j l t V).2 w Z (by rw[nX,h];rfl)) g;simp[Nat.testBit_or,f]}}
def A0 (a b:Nat)(w x:Y Nat)(z:Y (Nat×Nat))(y:Nat):Bool:=match beq (land (kv a w) y) y with|false=>true|true=>match beq (land (kv b x) y) y with|false=>true|true=>let u:=o8 a (kv 0 w) w z a;let v:=o8 b (kv 0 x) x z b;pY (land u v) z
lemma zZ {r:Y (Nat×Nat)}{zv t a b u v:Nat}{sa sb y:Y Nat}(wf:∀x∈r,∃p,x.1=1<<<p/\t.testBit p=true/\x.2=zv)(yb:∀k,zv.testBit k=true->t.testBit k=false)(lu:aU sa u)(rv:aU sb v)(g:(let p:=ik y r 0 [];match p.2 with|[]=>false|b0::bs=>A0 a b sa sb (b0::bs) p.1)=true)
    (xv:aU (((a|||u)&&&(b|||v))::y) t):False:=by obtain⟨f,n⟩:=jK y r [] 0 (λ_=>by simp);dsimp only at g f n;have z:∀{pm c0},(pm,c0)∈(ik y r 0 []).2->∃p,pm=1<<<p/\t.testBit p=true/\c0≠0/\∀k,c0.testBit k=true->zv.testBit k=true/\∀w∈y,w.testBit p=true->w.testBit k=true:=(by intro pm c0 hm;rcases n (pm,c0) hm with xs|⟨c,wg,xx,ys⟩;{cases xs};{obtain⟨p,Q,V,wi⟩:=wf (pm,c) wg;exact⟨p,Q,V,ys,λk hk=>m5 p k zv y (Q▸wi▸xx▸hk)⟩});let s:=(ik y r 0 []).1;have q:∀(x0:Nat),land x0 s≠s->(∀p,x0.testBit p=false->((a|||u)&&&(b|||v)).testBit p=false)->False:=(by intro x0 N yp;obtain⟨⟨pm,c0⟩,hm,p,wa,o⟩:=rj f N;obtain⟨p',xp,V,y2,i⟩:=z hm;have xa:p=p':=oj (xp▸wa);rw[xa] at o;obtain⟨k,hk⟩:=iD y2;obtain⟨l,m⟩:=i k hk;have zs:∀w∈((a|||u)&&&(b|||v))::y,w.testBit p'=true->w.testBit k=true:=λw hw=>(tR hw).elim (λe hz=>by rw[e,yp p' o] at hz;cases hz) (m w);exact dS ((yb k l).symm.trans (xv.monoAt zs V)));generalize w0:(ik y r 0 []).2=base at g f z q;cases base with|nil=>cases g;|cons bh bt=>change A0 a b sa sb (bh::bt) s=true at g;unfold A0 at g;cases Z:beq (land (kv a sa) s) s;{exact q (kv a sa) (Qd Z) λp o=>by simp[Nat.testBit_and,nU lu o]};{simp only[Z] at g;cases d:beq (land (kv b sb) s) s;{exact q (kv b sb) (Qd d) λp o=>by simp[Nat.testBit_and,nU rv o]};{simp only[d] at g;have h:∀(w:Nat),land w s=s->∀x∈bh::bt,∃p,x.1=1<<<p/\w.testBit p=true:=(by intro w hw x hx;obtain⟨p,Q,_,_,_⟩:=z hx;have wb:s.testBit p=true:=(f p).mpr ⟨x,hx,by rw[Q,du];simp⟩;have yz:=gK (·.testBit p) hw;rw[jE,wb,fG] at yz;exact⟨p,Q,yz⟩);have y1:land (a|||u) s=s:=(by by_contra N;exact q (a|||u) N λp o=>by simp[Nat.testBit_and,o]);have zz:land (b|||v) s=s:=(by by_contra N;exact q (b|||v) N λp o=>by simp[Nat.testBit_and,o]);obtain⟨pm,c0,yy,ys⟩:=sI _ (bh::bt) g;obtain⟨k,hk⟩:=iD ys;simp only[jE,eA] at hk;have xz:=mR lu (kv 0 sa) (bh::bt) a (h (a|||u) y1) (λj hj=>by simp[Nat.testBit_or,hj]) k hk.2.1;have xy:=mR rv (kv 0 sb) (bh::bt) b (h (b|||v) zz) (λj hj=>by simp[Nat.testBit_or,hj]) k hk.2.2;obtain⟨p,_,V,_,i⟩:=z yy;obtain⟨l,m⟩:=i k hk.1;have zs:∀w∈((a|||u)&&&(b|||v))::y,w.testBit p=true->w.testBit k=true:=λw hw=>(tR hw).elim (λe _=>by rw[e];simp[Nat.testBit_and,xz,xy]) (m w);exact dS ((yb k l).symm.trans (xv.monoAt zs V))}}
def mL (x:Nat)(t:Y Nat)(u:Y (Nat×Nat)):Y Nat->Y Nat->Y (Y Nat)->Y Nat×Y (Y Nat)
|[],w,v=>(w,v)
|y::s,w,v=>let z:=land x y;match lp z w with|true=>mL x t u s w v|false=>match pY z u with|true=>mL x t u s (z::w) v|false=>mL x t u s (z::w) ((z::t)::v)
def uD (u:Y Nat)(v:Y Nat)(w:Y (Nat×Nat)):Y Nat->Y Nat->Y (Y Nat)->Y (Y Nat)
|[],_,z=>z
|x::t,y,z=>let p:=mL x v w u y z;uD u v w t p.1 p.2
def vT (a b:Nat)(u v w:Y Nat)(x:Y (Nat×Nat))(z:Nat)(y:Y (Y Nat)):Y (Y Nat):=match beq (land (kv a v) z) z with|false=>y|true=>match beq (land (kv b w) z) z with|false=>y|true=>match nm z a v with|[]=>y|s::us'=>match nm z b w with|[]=>y|t::vs'=>uD (t::vs') u x (s::us') [] y
lemma ly (x:Nat)(s:Y Nat)(w:Y (Nat×Nat)):∀(u z:Y Nat)(v:Y (Y Nat)) {h:Y Nat},h∈v->h∈(mL x s w u z v).2
|[],_,_,_,t=>t
|y::u,z,v,_,t=>by simp only[mL];cases lp (land x y) z;{cases pY (land x y) w;{exact ly x s w u _ _ (dz _ t)};{exact ly x s w u _ _ t}};{exact ly x s w u _ _ t}
lemma rG (t u:Y Nat)(w:Y (Nat×Nat)):∀(v z:Y Nat)(y:Y (Y Nat)) {h:Y Nat},h∈y->h∈uD t u w v z y
|[],_,_,_,s=>s
|x::v,z,y,_,s=>rG t u w v _ _ (ly x u w t z y s)
lemma B1 (a b:Nat)(t u v:Y Nat)(x:Y (Nat×Nat))(z:Nat){y:Y (Y Nat)}{h:Y Nat}(w:h∈y):h∈vT a b t u v x z y:=by unfold vT;cases beq (land (kv a u) z) z<;>[exact w;cases beq (land (kv b v) z) z];{exact w};{cases nm z a u<;>[exact w;cases nm z b v];{exact w};{exact rG _ t x _ [] y w}}
lemma p0 (x z:Nat)(s:Y Nat)(u:Y (Nat×Nat))(p:pY z u=false):∀(n w:Y Nat)(v:Y (Y Nat)),(z∈w->(z::s)∈v)->(z∈(mL x s u n w v).1->(z::s)∈(mL x s u n w v).2)/\(∀y∈n,land x y=z->(z::s)∈(mL x s u n w v).2)
|[],w,v,t=>⟨t,λ_ j=>Qc (eJ j)⟩
|y::n,w,v,t=>by simp only[mL];cases j:lp (land x y) w;{cases i:pY (land x y) u;{obtain⟨k,l⟩:=p0 x z s u p n (land x y::w) ((land x y::s)::v) (λh=>(tR h).elim (λe=>by subst e;exact dQ) (λr=>dz _ (t r)));exact⟨k,λm q o=>(tR q).elim (λe=>by rw[e] at o;rw[<- o];exact ly x s u n (land x y::w) ((land x y::s)::v) dQ) (λr=>l m r o)⟩};{obtain⟨k,l⟩:=p0 x z s u p n (land x y::w) v (λh=>(tR h).elim (λe=>by rw[<- e,p] at i;cases i) t);exact⟨k,λm q o=>(tR q).elim (λe=>by rw[e] at o;rw[o,p] at i;cases i) (λr=>l m r o)⟩}};{obtain⟨k,l⟩:=p0 x z s u p n w v t;exact⟨k,λm q o=>(tR q).elim (λe=>by rw[e] at o;rw[o] at j;exact ly x s u n w v (t ((ov _ _).mp j))) (λr=>l m r o)⟩}
lemma wD (r t:Y Nat)(w:Y (Nat×Nat)){x y:Nat}(m:y∈r)(p:pY (land x y) w=false):∀(s z:Y Nat)(v:Y (Y Nat)),x∈s->(land x y∈z->(land x y::t)∈v)->(land x y::t)∈uD r t w s z v
|[],_,_,n,_=>Qc (eJ n)
|l::s,z,v,n,o=>by simp only[uD];obtain⟨k,q⟩:=p0 l (land x y) t w p r z v o;rcases tR n with rfl|u;{exact rG r t w s _ _ (q y m rfl)};{exact wD r t w m p s _ _ u k}
lemma zF {a b u v y:Nat}{V d e:Y Nat}{s:Y (Nat×Nat)}{acc:Y (Y Nat)}(c:∀k,y.testBit k=true<->∃x∈s,x.1.testBit k=true)(zz:d.length≤3)(zv:e.length≤3)(lu:aU d u)(rv:aU e v):((a|||u)&&&(b|||v))::V∈vT a b V d e s y acc\/(∃m g,(m,g)∈s/\land g ((a|||u)&&&(b|||v))≠0)\/(∃m g p,(m,g)∈s/\m.testBit p=true/\((a|||u)&&&(b|||v)).testBit p=false):=by
 let z:=(a|||u)&&&(b|||v);have t:∀(Z:Nat),land Z y≠y->(∀p,Z.testBit p=false->z.testBit p=false)->∃m g p,(m,g)∈s/\m.testBit p=true/\z.testBit p=false:=λZ y1 f=>by obtain⟨⟨m,g⟩,hm,p,zs,w⟩:=rj c y1;exact⟨m,g,p,hm,zs,f p w⟩
 unfold vT;cases j:beq (land (kv a d) y) y;{exact L (L (t (kv a d) (Qd j) λp w=>by simp[z,Nat.testBit_and,nU lu w]))};{cases l:beq (land (kv b e) y) y;{exact L (L (t (kv b e) (Qd l) λp w=>by simp[z,Nat.testBit_and,nU rv w]))};{by_cases q:land (a|||u) y=y;{by_cases r:land (b|||v) y=y;{have n:=ve zz lu q;have o:=ve zv rv r;cases i:pY z s;{left;dsimp only;generalize yb:nm y a d=us at n;cases us with|nil=>cases n;|cons u0 N=>{generalize y2:nm y b e=vs at o;cases vs with|nil=>cases o;|cons v0 Q=>exact wD (v0::Q) V s o i (u0::N) [] acc n (λh=>Qc (eJ h))}};{exact L (E (sI z s i))}};{exact L (L (t (b|||v) r λp w=>by simp[z,Nat.testBit_and,w]))}};{exact L (L (t (a|||u) q λp w=>by simp[z,Nat.testBit_and,w]))}}}
lemma sv {α:Type}{f:α->aQ}{j:Y Nat}{m t z:Nat}{s bN:Y α}{b wf:Y Nat}(yz:∀n∈j,∃p,n=1<<<p/\t.testBit p=true)(c:∀k,m.testBit k=true->t.testBit k=false)(q:∀x∈bN,x∈s)(h:∀p k,(∀w∈z::b,w.testBit p=true->w.testBit k=true)->(∀x∈bN,((f x).1.testBit p=true->(f x).1.testBit k=true)/\((f x).2.testBit p=true->(f x).2.testBit k=true))->∀w∈wf,w.testBit p=true->w.testBit k=true)(yp:(∃n l,(n,l)∈(ik b (iA f m s j) 0 []).2/\land l z≠0)\/(∃n l p,(n,l)∈(ik b (iA f m s j) 0 []).2/\n.testBit p=true/\z.testBit p=false)):¬aU wf t:=by
 have g:=(jK b (iA f m s j) [] 0 (λ_=>by simp)).2
 have o:∀{n l},(n,l)∈(ik b (iA f m s j) 0 []).2->∃p,n=1<<<p/\t.testBit p=true/\l≠0/\
  ∀k,l.testBit k=true->m.testBit k=true/\
   (∀w∈b,w.testBit p=true->w.testBit k=true)/\
   (∀it∈s,((f it).1.testBit p=true->(f it).1.testBit k=true)/\
    ((f it).2.testBit p=true->(f it).2.testBit k=true)):=by
  intro n l hm;rcases g (n,l) hm with zz|⟨c0,yy,yb,a⟩;{cases zz};{obtain⟨p,zv,i,_,V⟩:=lK yz yy;refine⟨p,zv,i,a,λk Z=>?_⟩;obtain⟨y1,u⟩:=m5 p k c0 b (zv▸yb▸Z);obtain⟨v,y⟩:=V k y1;exact⟨v,u,y⟩}
 intro y2;rcases yp with⟨n,l,hm,a⟩|⟨n,l,p,hm,ys,Q⟩;{obtain⟨k,Z⟩:=iD a;rw[jE,eA] at Z;obtain⟨p,_,i,_,r⟩:=o hm;obtain⟨v,u,y⟩:=r k Z.1;exact dS ((c k v).symm.trans (y2.monoAt (h p k (λw hw=>(tR hw).elim (λe _=>e▸Z.2) (u w)) (λx hx=>y x (q x hx))) i))};{obtain⟨p',zs,i,d,r⟩:=o hm;have N:p=p':=oj (zs▸ys);rw[N] at Q;obtain⟨k,Z⟩:=iD d;obtain⟨v,u,y⟩:=r k Z;exact dS ((c k v).symm.trans (y2.monoAt (h p' k (λw hw=>(tR hw).elim (λe hz=>by rw[e,Q] at hz;cases hz) (u w)) (λx hx=>y x (q x hx))) i))}
abbrev hQ:=aQ×aQ
def b (n:Nat)(z:Y Nat)(y:Nat):Y (Ga Nat)->Y Nat->Y Nat
|[],_=>[]
|_,[]=>[]
|some c::v,w::x=>if c==n then (if z.contains y then w::b n z y v x else b n z y v x) else (if y.testBit c then w::b n z y v x else b n z y v x)
|none::v,_::x=>b n z y v x
def jt (n:Nat)(y:Y Nat)(z:Nat)(x:Y (Ga Nat))(w:Y Nat):Y Nat:=if z==0 then w else b n y z x w
def jg:Y (Ga Nat)->Y Nat->Y Nat
|[],_=>[]
|_,[]=>[]
|none::y,w::z=>w::jg y z
|some _::y,_::z=>jg y z
def j1 (n:Nat)(z:Y Nat)(y:Nat):Y (Ga Nat)->Y Nat->Y Nat
|[],_=>[]
|_,[]=>[]
|some c::v,w::x=>match blt n c with|true=>w::j1 n z y v x|false=>match beq c n with|true=>(match lp y z with|true=>w::j1 n z y v x|false=>j1 n z y v x)|false=>(match y.testBit c with|true=>w::j1 n z y v x|false=>j1 n z y v x)
|none::v,_::x=>j1 n z y v x
def i5 (n:Nat)(allow:Y Nat)(z:Nat)(y:Y (Ga Nat))(x:Y Nat):Y Nat:=match beq z 0 with|true=>x|false=>j1 n allow z y x
def i8 (n:Nat):Y (Ga Nat)->Y Nat->Y Nat
|[],_=>[]
|_,[]=>[]
|none::y,w::z=>w::i8 n y z
|some c::y,w::z=>match beq c (n+1) with|true=>w::i8 n y z|false=>i8 n y z
def ib (p:Ga Nat->Bool):Y (Ga Nat)->Y Nat->Y Nat
|[],_=>[]
|_,[]=>[]
|t::y,w::z=>match p t with|true=>w::ib p y z|false=>ib p y z
def zR (n:Nat)(y:Y Nat)(z:Nat)(t:Ga Nat):Bool:=match t with|none=>false|some c=>if c==n then y.contains z else z.testBit c
def mP (n:Nat)(y:Y Nat)(z:Nat)(t:Ga Nat):Bool:=match t with|none=>false|some c=>match blt n c with|true=>true|false=>match beq c n with|true=>lp z y|false=>z.testBit c
def EV:Ga Nat->Bool|none=>true|some _=>false
def Az (n:Nat):Ga Nat->Bool|none=>true|some c=>beq c (n+1)
lemma jU (n:Nat)(z:Y Nat)(y:Nat):∀w x,b n z y w x=ib (zR n z y) w x
|[],_=>rfl
|_::_,[]=>rfl
|none::w,_::x=>jU n z y w x
|some c::w,_::x=>by simp only[b,ib,zR];cases (c==n)<;>simp only[gJ,dR,gI];{cases y.testBit c<;>simp[jU n z y w x]};{cases z.contains y<;>simp[jU n z y w x]}
lemma il (n:Nat)(z:Y Nat)(y:Nat):∀w x,j1 n z y w x=ib (mP n z y) w x
|[],_=>rfl
|_::_,[]=>rfl
|none::w,_::x=>il n z y w x
|some c::w,_::x=>by simp only[j1,ib,mP];cases blt n c;{cases beq c n;{cases y.testBit c<;>simp[il n z y w x]};{cases lp y z<;>simp[il n z y w x]}};{simp[il n z y w x]}
lemma nx:∀y z,jg y z=ib EV y z
|[],_=>rfl
|_::_,[]=>rfl
|none::y,_::z=>by simp only[jg,ib,EV];rw[nx y z]
|some _::y,_::z=>nx y z
lemma jJ (n:Nat):∀y z,i8 n y z=ib (Az n) y z
|[],_=>rfl
|_::_,[]=>rfl
|none::y,_::z=>by simp only[i8,ib,Az];rw[jJ n y z]
|some c::y,_::z=>by simp only[i8,ib,Az];cases beq c (n+1)<;>simp[jJ n y z]
lemma mK {p:Ga Nat->Bool}:∀x y {a:Nat},a∈ib p x y->a∈y
|[],_,_,z=>by cases z
|_::_,[],_,z=>by cases z
|t::x,w::y,_,z=>by simp only[ib] at z;cases v:p t<;>simp only[v] at z;{exact dz w (mK x y z)};{exact (tR z).elim (λe=>e▸dQ) (λr=>dz w (mK x y r))}
lemma kQ {p:Ga Nat->Bool}:∀y z,(ib p y z).length≤z.length
|[],_=>go _
|_::_,[]=>go _
|t::y,_::z=>by simp only[ib,eG];cases p t;{exact Nat.le_succ_of_le (kQ y z)};{exact Nat.succ_le_succ (kQ y z)}
lemma kr {p q:Ga Nat->Bool}(z:∀t,p t=true->q t=true):∀v x {a:Nat},a∈ib p v x->a∈ib q v x
|[],_,_,y=>by cases y
|_::_,[],_,y=>by cases y
|t::v,w::x,_,y=>by simp only[ib] at y ⊢;cases u:p t<;>simp only[u] at y;{cases q t;{exact kr z v x y};{exact dz w (kr z v x y)}};{rw[z t u];exact (tR y).elim (λe=>e▸dQ) (λr=>dz w (kr z v x r))}
lemma j9 {p:Ga Nat->Bool}{t u:Ga Nat}(x:p t=true->p u=true){suf_t:Y (Ga Nat)}{suf_w:Y Nat}{w0:Nat}:∀{pre_t:Y (Ga Nat)}{pre_w:Y Nat},pre_t.length=pre_w.length->∀{a:Nat},a∈ib p (pre_t++t::suf_t) (pre_w++w0::suf_w)->a∈ib p (pre_t++u::suf_t) (pre_w++w0::suf_w)
|[],[],_,_,y=>by simp only[f8,ib] at y ⊢;cases s:p t<;>simp only[s] at y;{cases p u;{exact y};{exact dz w0 y}};{rw[x s];exact y}
|[],_::_,z,_,_=>by simp at z
|_::_,[],z,_,_=>by simp at z
|n::v,o::w,z,_,y=>by have q:∀{b},b∈ib p (v++t::suf_t) (w++w0::suf_w)->b∈ib p (v++u::suf_t) (w++w0::suf_w):=λh=>j9 x (suf_t:=suf_t) (suf_w:=suf_w) (w0:=w0) (by simp at z;omega) h;simp only[eF,ib] at y ⊢;cases s:p n<;>simp only[s] at y ⊢;{exact q y};{exact (tR y).elim (λe=>e▸dQ) (λr=>dz o (q r))}
lemma po (n:Nat)(y:Y Nat)(z:Nat)(x:Y (Ga Nat))(q:Y Nat){a:Nat}(v:a∈jt n y z x q):a∈i5 n y z x q:=by
 unfold jt at v;unfold i5;cases m:beq z 0
 . have o:(z==0)=false:=m;simp only[o,dR,gI] at v;rw[jU] at v;rw[il]
   exact kr (λt w=>by
    cases t with
    |none=>cases w
    |some c=>
     simp only[zR] at w;simp only[mP]
     cases blt n c with
     |true=>rfl
     |false=>
      cases r:beq c n with
      |false=>have s:(c==n)=false:=r;simp only[s,dR,gI] at w;exact w
      | true =>have u:(c==n)=true:=r;simp only[u,gJ] at w;exact (ov z y).mpr (dp.mp w)) x q v
 . have p:(z==0)=true:=m;simp only[p,gJ] at v;exact v
lemma md (n:Nat)(x:Y Nat)(y:Nat)(z:Y (Ga Nat))(w:Y Nat):(i5 n x y z w).length≤w.length:=by unfold i5;cases beq y 0;{rw[il];exact kQ z w};{exact gm _}
lemma rn (n:Nat)(x:Y Nat)(y:Nat)(z:Y (Ga Nat))(v:Y Nat){a:Nat}(w:a∈i5 n x y z v):a∈v:=by unfold i5 at w;cases u:beq y 0<;>simp only[u] at w;{rw[il] at w;exact mK z v w};{exact w}
lemma su (n:Nat)(z:Y (Ga Nat))(y:Y Nat){a:Nat}(x:a∈i8 n z y):a∈y:=by rw[jJ] at x;exact mK z y x
lemma l4 (n:Nat)(z:Y (Ga Nat))(y:Y Nat){a:Nat}(x:a∈jg z y):a∈i8 n z y:=by rw[nx] at x;rw[jJ];exact kr (λt w=>by cases t<;>[rfl;cases w]) z y x
inductive ExitGenerated (n:Nat)(allow:Y Nat):Y hQ->Y (Ga Nat)->Y Nat->Prop where
  | nil:ExitGenerated n allow [] [] []
  | gate {old tags s a b ma mb t u v} :
      ExitGenerated n allow old tags s ->
      aU (jt n allow ma tags s) u ->
      aU (jt n allow mb tags s) v ->
      ExitGenerated n allow (((a,b),(ma,mb))::old) (t::tags) (((a|||u)&&&(b|||v))::s)
inductive ExitChron (n:Nat)(allow:Y Nat) :
    Y hQ->Y (Ga Nat)->Y (Ga Nat)->Y Nat->Y (Ga Nat)->Y Nat->Prop where
  | nil {tp wp}:ExitChron n allow [] [] tp wp tp wp
  | cons {a b ma mb rest t ts tp wp tf wf u v} :
      aU (i5 n allow ma tp wp) u ->
      aU (i5 n allow mb tp wp) v ->
      ExitChron n allow rest ts (t::tp) (((a|||u)&&&(b|||v))::wp) tf wf ->
      ExitChron n allow (((a,b),(ma,mb))::rest) (t::ts) tp wp tf wf
lemma ExitGenerated.toChron {n:Nat}{z:Y Nat}{x:Y hQ}{t:Y (Ga Nat)}{s:Y Nat}(g:ExitGenerated n z x t s):∀{y u v w},ExitChron n z y u t s v w->ExitChron n z (x.reverse++y) (t.reverse++u) [] [] v w:=by induction g with|nil=>intro y u v w h;simpa using h;|gate _ lu rv ih=>intro y u v w h;simp only[ef,e8,dx];exact ih (ExitChron.cons (lu.mono λ_ ha=>po _ _ _ _ _ ha) (rv.mono λ_ ha=>po _ _ _ _ _ ha) h)
def iF (n:Nat)(z:Y hQ):Ga Nat->Ga Nat->Bool
|none,none=>true
|none,some g=>beq g (n+1)
|some i,none=>blt i n&&z.all λy=> !y.2.1.testBit i&& !y.2.2.testBit i
|some i,some g=>match blt n g with|true=> !beq i (n+1)||beq g (n+1)|false=>match beq i n with|true=>beq g n|false=>blt i n&&blt g n&&z.all λy=>(!y.2.1.testBit i||y.2.1.testBit g)&&(!y.2.2.testBit i||y.2.2.testBit g)
lemma A3 {n:Nat}{u v:Y hQ}(s:u.Perm v)(w y:Ga Nat):iF n u w y=iF n v w y:=by have z:∀(p:hQ->Bool),u.all p=v.all p:=λp=>uS ⟨λh=>wR λx t=>uL h x (s.mem_iff.mpr t),λh=>wR λx t=>uL h x (s.mem_iff.mp t)⟩;cases w<;>cases y<;>simp only[iF,z]
lemma ug {n:Nat}{x:hQ}{z:Y hQ}{w y:Ga Nat}(h:iF n (x::z) w y=true):iF n z w y=true:=by cases w with|none=>cases y<;>exact h;|some i=>{cases y with|none=>simp only[iF,fN,eA] at h ⊢;exact⟨h.1,h.2.2⟩;|some g=>simp only[iF] at h ⊢;cases v:blt n g<;>simp only[v] at h ⊢;{cases u:beq i n<;>simp only[u] at h ⊢;{simp only[fN,eA] at h ⊢;exact⟨h.1,h.2.2⟩};{exact h}};{exact h}}
lemma w3 {n:Nat}{allow:Y Nat}{x:hQ}{w:Y hQ}(j:x∈w){q r:Ga Nat}(z:iF n w q r=true):(mP n allow x.2.1 q=true->mP n allow x.2.1 r=true)/\(mP n allow x.2.2 q=true->mP n allow x.2.2 r=true):=by
 cases q with
 |none=>exact⟨λh=>Qc (dS h),λh=>Qc (dS h)⟩
 |some i=>
  cases r with
  |none=>
   simp only[iF,eA,gD] at z;have p:blt n i=false:=tP λh=>by rw[gD] at h;omega
   have o:=ka (a:=i) (b:=n) (by omega);have y:=uL z.2 x j;simp only[eA,ed] at y;simp only[mP,p,o,y.1,y.2];exact⟨λh=>Qc (dS h),λh=>Qc (dS h)⟩
  |some g=>
   simp only[iF] at z;cases v:blt n g<;>simp only[v] at z
   . cases u:beq i n<;>simp only[u] at z
     . simp only[eA,gD] at z;have t:blt n i=false:=tP λh=>by rw[gD] at h;omega
       have s:=ka (a:=g) (b:=n) (by omega);have y:=uL z.2 x j;simp only[eA,f3,ed] at y;simp only[mP,t,v,u,s];exact⟨λh=>y.1.elim (λm=>absurd h (by rw[m];decide)) id,λh=>y.2.elim (λm=>absurd h (by rw[m];decide)) id⟩
     . have k:=Qe u;have l:=Qe z;subst k;subst l;exact⟨id,id⟩
   . simp only[mP,v];exact⟨λ_=>trivial,λ_=>trivial⟩
lemma xW {n:Nat}{y:Y hQ}{v w:Ga Nat}(z:iF n y v w=true)(s:Az n v=true):Az n w=true:=by cases v with|none=>cases w<;>exact z;|some i=>{have t:=Qe s;subst t;cases w with|none=>simp only[iF,eA,gD] at z;omega;|some g=>simp only[iF] at z;cases x:blt n g<;>simp only[x] at z;{have u:=ka (a:=n+1) (b:=n) (by omega);simp only[u,eA,gD] at z;omega};{simp only[fU,fD,fE] at z;exact z}}
lemma qk {n:Nat}{allow:Y Nat}{x:hQ}{w:Y hQ}(o:x∈w){q r:Ga Nat}(t:iF n w q r=true){pre_t y:Y (Ga Nat)}{pre_w z:Y Nat}{s:Nat}(u:pre_t.length=pre_w.length):(∀a∈i5 n allow x.2.1 (pre_t++q::y) (pre_w++s::z),a∈i5 n allow x.2.1 (pre_t++r::y) (pre_w++s::z))/\(∀a∈i5 n allow x.2.2 (pre_t++q::y) (pre_w++s::z),a∈i5 n allow x.2.2 (pre_t++r::y) (pre_w++s::z)):=by obtain⟨l,m⟩:=w3 (allow:=allow) o t;constructor;{intro a v;unfold i5 at v ⊢;cases p:beq x.2.1 0<;>simp only[p] at v ⊢;{rw[il] at v ⊢;exact j9 l u v};{exact v}};{intro a v;unfold i5 at v ⊢;cases p:beq x.2.2 0<;>simp only[p] at v ⊢;{rw[il] at v ⊢;exact j9 m u v};{exact v}}
lemma ExitChron.replace_mid {n:Nat}{allow:Y Nat}{m r:Ga Nat}{z:Y (Ga Nat)}{x:Y Nat}{q:Nat}:∀{y:Y hQ}{o pre_t p:Y (Ga Nat)}{pre_w s:Y Nat},pre_t.length=pre_w.length->iF n y m r=true->ExitChron n allow y o (pre_t++m::z) (pre_w++q::x) p s->∃w,ExitChron n allow y o (pre_t++r::z) (pre_w++q::x) w s/\∀a∈i8 n p s,a∈i8 n w s
|[],[],pre_t,_,pre_w,_,hlen,hdom,.nil=>
  ⟨pre_t++r::z,.nil,λ_ ha=>by rw[jJ] at ha ⊢;exact j9 (xW hdom) hlen ha⟩
|((a,b),(_,_))::_,t::_,pre_t,_,pre_w,_,hlen,hdom,.cons lu rv hrest=>by obtain⟨k,l⟩:=qk (allow:=allow) dQ hdom hlen;obtain⟨w,v,u⟩:=ExitChron.replace_mid (pre_t:=t::pre_t) (pre_w:=((a|||_)&&&(b|||_))::pre_w) (by simp[hlen]) (ug hdom) hrest;exact⟨w,.cons (lu.mono k) (rv.mono l) v,u⟩
lemma ExitChron.monoAt_all {n:Nat}{t:Y Nat}{p k:Nat}:∀{y:Y hQ}{f i g:Y (Ga Nat)}{o j:Y Nat},ExitChron n t y f i o g j->(∀w∈o,w.testBit p=true->w.testBit k=true)->(∀s∈y,(s.1.1.testBit p=true->s.1.1.testBit k=true)/\(s.1.2.testBit p=true->s.1.2.testBit k=true))->∀w∈j,w.testBit p=true->w.testBit k=true
|_,_,_,_,_,_,.nil,hwp,_=>hwp
|((a,b),(ma,mb))::_,_::_,_,_,o,_,.cons (u :=u) (v :=v) lu rv hrest,hwp,hmore=>by
  have q:=hmore ((a,b),(ma,mb)) dQ
  have r:∀w∈((a|||u)&&&(b|||v))::o,w.testBit p=true->w.testBit k=true:=λw d=>
   (tR d).elim (λe z=>by
    subst e;simp only[f0,fj,eA,f3] at z ⊢
    exact⟨z.1.elim (λh=>E (q.1 h)) (λh=>L (lu.monoAt (λx m=>hwp x (rn _ _ _ _ _ m)) h)),
     z.2.elim (λh=>E (q.2 h)) (λh=>L (rv.monoAt (λx m=>hwp x (rn _ _ _ _ _ m)) h))⟩) (hwp w)
  exact ExitChron.monoAt_all hrest r (λs l=>hmore s (dz _ l))
def BV (n:Nat)(v:Bool)(z:Y hQ)(u:hQ):Y (Ga Nat):=let s:=land u.2.1 u.2.2;match beq s 0 with|false=>(if v then [some n] else ((List.range n).filterMap λc=>if s.testBit c then some (some c) else none).foldl (λw x=>if w.any (λy=>iF n z x y) then w else x::w.filter (λy=> !iF n z y x)) [])|true=>none::((List.range n).filterMap λc=>if z.any λt=>t.2.1.testBit c||t.2.2.testBit c then some (some c) else none).foldl (λw x=>if w.any (λy=>iF n z x y) then w else x::w.filter (λy=> !iF n z y x)) []
def jM (n:Nat)(z:Bool)(y:hQ)(t:Ga Nat):Prop:=if y.2.1&&&y.2.2≠0 then if z then t=some n else ∃c<n,t=some c/\(y.2.1&&&y.2.2).testBit c=true else t∈none::(List.range n).map some
lemma uw {n:Nat}{z:Bool}{a b v w:Nat}{s:Ga Nat}(t:beq (land v w) 0=false)(y:jM n z ((a,b),(v,w)) s):∃c≤n,s=some c:=by unfold jM at y;have u:v&&&w≠0:=Qd t;simp only[u,ne_eq,not_false_eq_true,gJ] at y;cases z;{simp only[dR,gI] at y;obtain⟨c,x,rfl,_⟩:=y;exact⟨c,Nat.le_of_lt x,rfl⟩};{simp only[gJ] at y;exact⟨n,gm _,y⟩}
def pI (n:Nat)(z:Bool)(y:hQ):Y (Ga Nat):=let x:=land y.2.1 y.2.2;match beq x 0 with|false=>(if z then [some n] else (List.range n).filterMap λc=>if x.testBit c then some (some c) else none)|true=>none::(List.range n).map some
lemma uX {n:Nat}{z:Bool}{y:hQ}{t:Ga Nat}(x:jM n z y t):t∈pI n z y:=by unfold jM at x;unfold pI;dsimp only;cases u:beq (land y.2.1 y.2.2) 0;{have w:y.2.1&&&y.2.2≠0:=Qd u;simp only[w,ne_eq,not_false_eq_true,gJ] at x;cases z;{simp only[dR,gI] at x ⊢;obtain⟨c,v,rfl,r⟩:=x;exact dU.mpr ⟨c,vA v,by simp[r]⟩};{simp only[gJ] at x ⊢;exact dT.mpr x}};{have s:y.2.1&&&y.2.2=0:=Qe u;simp only[s,ne_eq,not_true_eq_false,gI] at x;exact x}
def ya (n:Nat)(z:Bool)(y:Y hQ)(x:hQ)(w:Y (Ga Nat)):Bool:=(pI n z x).all λt=>w.any λc=>iF n y t c
def kf (n:Nat)(z:Y Nat)(v:Y (Nat×Nat))(a b t u:Nat)(y:Y (Ga Nat)):Y (Y Nat)->Y (Y Nat)->Y (Y Nat)
|[],acc=>acc
|x::w,acc=>let p:=ik x v 0 [];kf n z v a b t u y w (vT a b x (i5 n z t y x) (i5 n z u y x) p.2 p.1 acc)
lemma pq (n:Nat)(z:Y Nat)(u:Y (Nat×Nat))(a b s t:Nat)(y:Y (Ga Nat)):∀(x w:Y (Y Nat)) {h:Y Nat},h∈w->h∈kf n z u a b s t y x w
|[],_,_,v=>v
|r::x,_,_,v=>pq n z u a b s t y x _ (B1 a b r _ _ _ _ v)
lemma mj (n:Nat)(z:Y Nat)(t:Y (Nat×Nat))(a b q s:Nat)(y:Y (Ga Nat)){v h:Y Nat}:∀(u acc:Y (Y Nat)),v∈u->(∀acc0,h∈vT a b v (i5 n z q y v) (i5 n z s y v) (ik v t 0 []).2 (ik v t 0 []).1 acc0)->h∈kf n z t a b q s y u acc
|[],_,w,_=>Qc (eJ w)
|_::p,acc,w,x=>
  (tR w).elim (λe=>e▸pq n z t a b q s y p _ (x acc)) (λr=>mj n z t a b q s y p _ r x)
def n5 (n:Nat)(w:Y Nat)(x:Bool)(t:Y Nat)(u:Y (Nat×Nat))(s:Nat):Nat->Y hQ->Y (Ga Nat)->Y (Y Nat)->Bool
|_,[],z,y=>y.all λk=>mJ s (i8 n z k) t
|_,[((a,b),(l,m))],z,y=>match beq (land l m) 0 with|false=>y.all (λk=>mJ s (i8 n z k) t)|true=>y.all (λj=>let p:=ik (i8 n z j) u 0 [];match p.2 with|[]=>false|b0::bs=>A0 a b (i5 n w l z j) (i5 n w m z j) (b0::bs) p.1)
|0,_::_::_,_,_=>false
|q+1,h::i::o,z,y=>(B2 (h::i::o)).all λ(g,v)=>let ((a,b),(l,m)):=g;let c:=iA Prod.fst s v t;match kf n w c a b l m z y [] with|[]=>true|f::ns=>let r:=match beq (land l m) 0 with|false=>some (n+2)|true=>some (n+1);(ble v.length 3&&n5 n w x t u s q v (r::z) (f::ns))||(let e:=BV n x v g;ya n x v g e&&e.all λd=>n5 n w x t u s q v (d::z) (f::ns))
lemma oM {n:Nat}{u:Y Nat}{x t:Nat}{z:Y (Ga Nat)}{r:Y Nat}{y:Y (Y Nat)}(j:∀m∈u,∃p,m=1<<<p/\t.testBit p=true)(q:∀k,x.testBit k=true->t.testBit k=false)(o:r∈y)(h:y.all (λe=>mJ x (i8 n z e) u)=true):¬aU (i8 n z r) t:=by obtain⟨m,s,g⟩:=rp x (i8 n z r) u (uL h r o);obtain⟨p,i,l⟩:=j m s;obtain⟨k,d⟩:=iD g;obtain⟨v,w⟩:=m5 p k x (i8 n z r) (i▸d);intro f;exact dS ((q k v).symm.trans (f.monoAt w l))
lemma yl {n:Nat}{z:Bool}{a b v w:Nat}{q:Y hQ}{x:Ga Nat}(r:jM n z ((a,b),(v,w)) x):iF n q x (match beq (land v w) 0 with|false=>some (n+2)|true=>some (n+1))=true:=by cases t:beq (land v w) 0;{obtain⟨c,s,rfl⟩:=uw t r;have y:blt n (n+2)=true:=Q1 (by omega);have u:=ka (a:=c) (b:=n+1) (by omega);simp[iF,y,u]};{cases x with|none=>simp[iF];|some _=>have y:blt n (n+1)=true:=Q1 (by omega);simp[iF,y]}
lemma uO {n:Nat}{q:Y Nat}{y1:Bool}{zz:Y Nat}{ys:Y (Nat×Nat)}{Z t:Nat}(xp:∀pm∈zz,∃p,pm=1<<<p/\t.testBit p=true)(vb:∀x∈ys,∃p,x.1=1<<<p/\t.testBit p=true/\x.2=Z)(N:∀k,Z.testBit k=true->t.testBit k=false):∀(zv:Nat)(d y:Y hQ)(tc tp:Y (Ga Nat)) (wp:Y Nat)(r:Y (Y Nat)) (tf:Y (Ga Nat)) (wf:Y Nat),y.Perm d->d.length≤zv->wp∈r->d.length+wp.length≤5->ExitChron n q y tc tp wp tf wf->fP (jM n y1) y tc->n5 n q y1 zz ys Z zv d tp r=true->¬aU (i8 n tf wf) t:=by
 intro zv
 induction zv with
 |zero=>intro d y _ _ _ r _ _ s w0 f _ x0 _ Q;cases d with|nil=>{have xa:y=[]:=List.Perm.eq_nil s;subst xa;cases x0 with|nil=>exact oM xp N f Q}|cons _ _=>simp at w0
 |succ zv ih=>
  intro d y tc tp wp r tf wf s w0 f y2 x0 xs Q
  cases d with
  |nil=>have xa:y=[]:=List.Perm.eq_nil s;subst xa;cases x0 with|nil=>exact oM xp N f Q
  |cons va wa=>
   cases wa with
   |nil=>
    rcases va with⟨⟨a,b⟩,⟨ma,mb⟩⟩;have xa:y=[((a,b),(ma,mb))]:=List.Perm.eq_singleton s;subst xa
    cases x0 with
    |cons lu rv g=>
     rename_i tw _ u v
     cases g with
     |nil=>
      cases xs with
      |cons o _=>
       unfold n5 at Q;cases ws:beq (land ma mb) 0<;>simp only[ws] at Q;{obtain⟨c,vg,rfl⟩:=uw ws o;have vc:=ka (a:=c) (b:=n+1) (by omega);intro zs;simp only[i8,vc] at zs;exact oM xp N f Q zs}
       . have yp:∀w∈i8 n (tw::tp) (((a|||u)&&&(b|||v))::wp),
          w∈((a|||u)&&&(b|||v))::i8 n tp wp:=λ_ hw=>by
          cases tw with
          |none=>exact hw
          |some c=>simp only[i8] at hw;cases hc:beq c (n+1)<;>simp only[hc] at hw;exact dz _ hw;exact hw
         intro zs;exact zZ vb N lu rv (uL Q wp f) (zs.mono yp)
   |cons vh vd=>
    cases x0 with
    |nil=>have:=s.length_eq;simp at this
    |cons lu rv g=>
     rename_i a b ma mb bN tw ts u v
     cases xs with
     |cons o V=>
      obtain⟨l,yy,z⟩:=rH s;have i:=uL Q (((a,b),(ma,mb)),l) yy;dsimp only at i;have xv:wp.length≤3:=(by simp only[eG] at y2;omega);have wj:=(jK wp (iA Prod.fst Z l zz) [] 0 (λ_=>by simp)).1;by_cases xx:(∃pm cw,(pm,cw)∈(ik wp (iA Prod.fst Z l zz) 0 []).2/\land cw ((a|||u)&&&(b|||v))≠0)\/ (∃pm cw p,(pm,cw)∈(ik wp (iA Prod.fst Z l zz) 0 []).2/\pm.testBit p=true/\((a|||u)&&&(b|||v)).testBit p=false);{exact sv xp N (λx hx=>z.mem_iff.mp hx) (λ_ _ hw hm w hwm=>ExitChron.monoAt_all g hw hm w (su n tf wf hwm)) xx}
      . have j:((a|||u)&&&(b|||v))::wp∈kf n q (iA Prod.fst Z l zz) a b ma mb tp r []:=mj n q _ a b ma mb tp r [] f λv2=>(zF (acc:=v2) wj ((md n q ma tp wp).trans xv) ((md n q mb tp wp).trans xv) lu rv).elim id (λh=>Qc (xx h));generalize wo:kf n q (iA Prod.fst Z l zz) a b ma mb tp r []=nh at i j
        cases nh with
        |nil=>cases j
        |cons wg wb=>
         dsimp only at i;have h1:=s.length_eq;have h2:=z.length_eq;simp only[eG] at h1 h2 w0 y2;rcases dI.mp i with wi|yz
         . obtain⟨xz,e,m⟩:=ExitChron.replace_mid (pre_t:=[]) (pre_w:=[]) rfl (yl o) g;intro zs;exact ih l bN ts _ (((a|||u)&&&(b|||v))::wp) (wg::wb) xz wf z (by omega) j (by simp only[eG];omega) e V (vB wi).2 (zs.mono m)
         . obtain⟨v0,v1⟩:=vB yz;obtain⟨xy,yb,wv⟩:=eC.mp (uL v0 tw (uX o));obtain⟨xz,e,m⟩:=ExitChron.replace_mid (pre_t:=[]) (pre_w:=[]) rfl ((A3 z tw xy).trans wv) g;intro zs;exact ih l bN ts (xy::tp) (((a|||u)&&&(b|||v))::wp) (wg::wb) xz wf z (by omega) j (by simp only[eG];omega) e V (uL v1 xy yb) (zs.mono m)
def kV (n:Nat)(x:Y Nat)(z:Bool)(y:Y hQ):Bool:=decide (y.length≤5)&&match iA Prod.fst nT y rR with|_::_=>true|[]=>n5 n x z rR xR nT y.length y [] [[]]
lemma DS {α β:Type}{R:α->β->Prop}:∀{w x:Y α}{y z:Y β},fP R w y->fP R x z->fP R (w++x) (y++z)
|[],_,[],_,.nil,h2=>h2
|_::_,_,_::_,_,.cons h h1,h2=>.cons h (DS h1 h2)
lemma DR {α β:Type}{R:α->β->Prop}:∀{y:Y α}{z:Y β},fP R y z->fP R y.reverse z.reverse
|[],[],.nil=>.nil
|_::_,_::_,.cons h hr=>by simp only[ef];exact DS (DR hr) (.cons h .nil)
lemma nE {n:Nat}{v:Y Nat}{u:Bool}{t s:Y hQ}{z:Y (Ga Nat)}{j:Y Nat}(q:s.reverse.Perm t)(e:kV n v u t=true)(m:fP (jM n u) s z)(g:ExitGenerated n v s z j):¬aU (jg z j) jl:=by unfold kV at e;obtain⟨c,o⟩:=vB e;have a:ExitChron n v s.reverse z.reverse [] [] z j:=(by simpa using g.toChron .nil);intro b;cases d:iA Prod.fst nT t rR with|cons x xs=>obtain⟨p,_,Z,f,i⟩:=lK wH (d▸dQ:x∈iA Prod.fst nT t rR);obtain⟨k,N⟩:=iD f;obtain⟨l,r⟩:=i k N;exact dS ((CH k l).symm.trans (b.monoAt (λw Q=>ExitChron.monoAt_all a (λ_ h=>Qc (eJ h)) (λy V=>r y (q.mem_iff.mp V)) w (su n z j (l4 n z j Q))) Z));|nil=>rw[d] at o;exact uO wH yW CH t.length t s.reverse z.reverse [] [] [[]] z j q (gm _) dQ (by simpa using eh c) a (DR m) o (b.mono (λ_ ha=>l4 n z j ha))
def jR (z:Y aQ):Bool:=kV 0 [] false (z.map λp=>(p,(0,0)))
lemma vo:∀{z:Y aQ}{y:Y Nat},aV z y->ExitGenerated 0 [] (z.map λp=>(p,(0,0))) (fm z.length none) y
|[],[],.nil=>.nil
|(_,_)::_,_::_,.gate g lu rv=>
  ExitGenerated.gate (vo g) (by simpa[jt] using lu) (by simpa[jt] using rv)
lemma oI:∀{n:Nat}{z:Y Nat},z.length=n->jg (fm n none) z=z
|0,[],_=>rfl
 | _+1,w::_,h=>gK (w::·) (oI (by simp at h;exact h))
lemma Bz:∀{z:Y aQ}{y:Y Nat},aV z y->y.length=z.length
|[],[],.nil=>rfl
 | _::_,_::_,.gate g _ _=>gK (·+1) (Bz g)
lemma rD:∀rev:Y aQ,fP (jM 0 false) (rev.map λp=>(p,(0,0))) (fm rev.length none)
|[]=>.nil
|_::z=>.cons (by simp[jM]) (rD z)
lemma tX {x z:Y aQ}{v:Y Nat}(y:z.reverse.Perm x)(w:jR x=true)(g:aV z v):¬aU v jl:=by have u:=nE (by rw[<- List.map_reverse];exact y.map _) w (rD z) (vo g);rwa[oI (Bz g)] at u
end ag
namespace Target.a7
open G4 G4.a9 G4.ad G4.a8 Target
def F3:Y (Y ag.aQ):=[[(Gu,Gq),(2181570751,Gh),(5469372357,Gr),(17167286271,67918431248)],[(1091043265,Gl),(16361783295,Gy),(Gt,Gr)],[(16361783295,67645734912),(Gl,Gs),(Gt,Gr)]]
def F2:Y (Y ag.aQ):=[[(Gu,51535413247),(3272359935,Gh),(Gk,Gi),(17167286271,67918431248)],[(5453930437,Gy),(Gi,68014661589),(Gl,Gs)],[(17167089663,67645734912),(Gl,Gs),(Gt,Gr)]]
def F1:Y (Y ag.aQ):=[[(Gu,51535413247),(3272359935,Gh),(Gk,Gi),(51535413247,67918431248)],[(5453930437,68713884351),(Gi,Gj),(Gl,Gs)]]
def F0:Y (Y ag.aQ):=[[(1091043265,Gl),(Gi,Gt),(16374366207,Gy)],[(Gi,Gt),(16361783295,Gy),(Gl,Gs)]]
def lR:Y (Y ag.aQ):=F3++F2++F1++F0
def BZ (z:Y ag.aQ):Bool:=lR.contains z
lemma wc {N:Nat}{D:au N}{S:D.aA}(K:aD S){z:Y ag.aQ}(y:(aj.A9 K).Perm z)(v:BZ z=true)(r4:lR.all ag.jR=true):False:=by have u:z∈lR:=dp.mp v;have w:=uL r4 z u;have x:(aj.A9 K).reverse.reverse.Perm z:=(by simpa using y);exact ag.tX x w (aj.qh K) (aj.qj K)
lemma D3:F3.all ag.jR=true:=by decide +kernel
lemma D2:F2.all ag.jR=true:=by decide +kernel
lemma D1:F1.all ag.jR=true:=by decide +kernel
lemma D0:F0.all ag.jR=true:=by decide +kernel
lemma aOC:lR.all ag.jR=true:=by simp only[lR,List.all_append,Qv,D3,D2,D1,D0]
lemma B0 (a k:Nat):(1<<<a).testBit k=decide (a=k):=by rw[G4.a9.AB];exact decide_eq_decide.mpr eq_comm
lemma BW {α: Type}{p: α->Bool}{z: Y α}{a: α}(y: a∈z)(u: p a=true): 1≤z.countP p:=by induction z with|nil=>cases y;|cons x z w=>{rw[eP];rcases tR y with rfl|v;{simp[u]};{have t:=w v;split<;>omega}}
lemma DW {α: Type}{p: α->Bool}{y: Y α}(u: y.Nodup){a b: α}(q: a∈y)(r: b∈y)(s: a≠b)(v: p a=true)(w: p b=true):2≤y.countP p:=by induction y with|nil=>cases q;|cons x y n=>{rw[fg] at u;rw[eP];rcases tR q with rfl|t;{rcases tR r with rfl|z;{exact absurd rfl s};{have o:=BW z w;simp only[v,gJ];omega}};{rcases tR r with rfl|z;{have o:=BW t v;simp only[w,gJ];omega};{have o:=n u.2 t z;split<;>omega}}}
def Dk (n u: Nat)(y: aO)(z: Y (Y Nat)): Bool:=
 let w:=(z.head?.getD []).length
 (List.range (n+1)).all λs=>
  let x:=FN n u y z s;x.isEmpty||ble 2 ((List.range w).countP (E2 x z))
lemma EN {n u: Nat}{y: aO}{z: Y (Y Nat)}(h: EO n u y z=true): Dk n u y z=true:=by
 unfold EO at h;unfold Dk;dsimp only at h ⊢;apply wR;intro s t;have v:=uL h s t;simp only[f3,e9] at v ⊢;rcases v with x|⟨i,j,w,q,r⟩;{exact E x}
 . right;rw[gF];exact DW eN (vA i.isLt) (vA j.isLt) (eY w) q r
def Dh (n u: Nat)(y: aO)(z: Y (Y Nat)): Bool:=let w:=(z.head?.getD []).length;(List.range (n+1)).all λs=>let x:=Br n u y z s;x.isEmpty||ble 2 ((List.range w).countP (λj=>Bt x z j false)+(List.range w).countP (λj=>Bt x z j true))
lemma EG {n u: Nat}{y: aO}{z: Y (Y Nat)}(h: Di n u y z=true): Dh n u y z=true:=by
 unfold Di at h;unfold Dh;dsimp only at h ⊢;apply wR;intro s o;have q:=uL h s o;simp only[f3,e9] at q ⊢;rcases q with v|⟨i,a,j,b,w,r,t⟩;{exact E v}
 . right;rw[gF];cases a<;>cases b;{have x: i≠j:=w.resolve_right (by decide);have:=DW (p:=λk=>Bt (Br n u y z s) z k false) eN (vA i.isLt) (vA j.isLt) (eY x) r t;omega};{have q:=BW (p:=λk=>Bt (Br n u y z s) z k false) (vA i.isLt) r;have m:=BW (p:=λk=>Bt (Br n u y z s) z k true) (vA j.isLt) t;omega};{have q:=BW (p:=λk=>Bt (Br n u y z s) z k true) (vA i.isLt) r;have m:=BW (p:=λk=>Bt (Br n u y z s) z k false) (vA j.isLt) t;omega};{have x: i≠j:=w.resolve_right (by decide);have:=DW (p:=λk=>Bt (Br n u y z s) z k true) eN (vA i.isLt) (vA j.isLt) (eY x) r t;omega}
def Fl (k:Nat):Bool:=match beq k 0 with|true=>false|false=>match beq (land k (sub k 1)) 0 with|true=>false|false=>true
def BG (a b:Nat):Bool:=match beq a 0 with|true=>Fl b|false=>match beq b 0 with|true=>Fl a|false=>true
lemma rt {m i j: Nat}(u: i<j)(r: m.testBit i=true)(s: m.testBit j=true): (m-1).testBit j=true:=by have z: (m % 2^j).testBit i=true:=(by rw[Nat.testBit_mod_two_pow];simp[u,r]);have y: 0<m % 2^j:=(by by_contra p;have t: m % 2^j=0:=(by omega);rw[t,eB] at z;cases z);have w: m % 2^j<2^j:=gH m (fh j);have x: m-1=2^j*(m/2^j)+(m % 2^j-1):=(by have q:=Nat.div_add_mod m (2^j);omega);have v: (m-1)/2^j=m/2^j:=(by rw[x,Nat.mul_add_div (fh j),Nat.div_eq_of_lt (show m % 2^j-1<2^j by omega),fV]);rw[Nat.testBit_eq_decide_div_mod_eq,v,<- Nat.testBit_eq_decide_div_mod_eq];exact s
lemma yg {m i j: Nat}(r: i≠j)(u: m.testBit i=true)(q: m.testBit j=true): Fl m=true:=by
 cases m with
 |zero=>rw[eB] at u;cases u
 |succ k=>
  have x: ∀{a b: Nat},a<b->(k+1).testBit a=true->(k+1).testBit b=true->(k+1)&&&k≠0:=(by intro a b z o p n;have y: ((k+1)&&&k).testBit b=true:=(by have w: k=(k+1)-1:=(by omega);rw[f0,p,w,rt z o p];rfl);rw[n,eB] at y;cases y);have s: (k+1)&&&k≠0:=(by rcases Nat.lt_or_gt_of_ne r with z|z;{exact x z u q};{exact x z q u});unfold Fl;have t:beq (k+1) 0=false:=tP λh=>by have:=Q0 h;omega
  have v:beq (land (k+1) (sub (k+1) 1)) 0=false:=tP λh=>s (by simpa using Q0 h);rw[t,v]
lemma wC {a b i j: Nat}(w: a.testBit i=true)(x: b.testBit j=true):BG a b=true:=by
 cases a with
 |zero=>rw[eB] at w;cases w
 |succ u=>
  cases b with
  |zero=>rw[eB] at x;cases x
  |succ v=>
   unfold BG;have y:beq (u+1) 0=false:=tP λh=>by have:=Q0 h;omega
   have z:beq (v+1) 0=false:=tP λh=>by have:=Q0 h;omega
   rw[y,z]
lemma Ak {a b i j: Nat}(z: i≠j)(y: a.testBit i=true)(v: a.testBit j=true):BG a b=true:=by
 cases a with
 |zero=>rw[eB] at y;cases y
 |succ t=>
  unfold BG;have w:beq (t+1) 0=false:=tP λh=>by have:=Q0 h;omega
  rw[w]
  cases b with
  |zero=>exact yg z y v
  |succ u=>
   have x:beq (u+1) 0=false:=tP λh=>by have:=Q0 h;omega
   rw[x]
lemma zC {a b i j: Nat}(z: i≠j)(y: b.testBit i=true)(v: b.testBit j=true):BG a b=true:=by
 cases a with
 |zero=>exact yg z y v
 |succ t=>
  cases b with
  |zero=>rw[eB] at y;cases y
  |succ u=>
   unfold BG;have w:beq (t+1) 0=false:=tP λh=>by have:=Q0 h;omega
   have x:beq (u+1) 0=false:=tP λh=>by have:=Q0 h;omega
   rw[w,x]
def pF (p: Nat->Bool): Y Nat->Nat
|[]=>0
|x::z=>(if p x then 1 else 0)+2*pF p z
lemma th (p: Nat->Bool)(z: Y Nat)(j: Nat):(pF p z).testBit j=(if j<z.length then p (z.getD j 0) else false):=by induction z generalizing j with|nil=>simp[pF];|cons x z w=>{cases j with|zero=>simp only[pF,eV,eG,eR,gJ,List.getD_cons_zero];cases p x<;>simp;|succ k=>have y: ((if p x then 1 else 0)+2*pF p z)/2=pF p z:=(by cases p x<;>simp;omega);simp only[pF,eO,y,w,eG,Nat.succ_lt_succ_iff,List.getD_cons_succ]}
lemma F5 {a b: Nat}(h: ∀j,a.testBit j=true->b.testBit j=true):a&&&b=a:=by apply dy;intro j;rw[f0];cases z: a.testBit j;{rfl};{simp[h j z]}
lemma Dr {a R: Nat}(h: ∀j<R,a.testBit j=true):a&&&((1<<<R)-1)=(1<<<R)-1:=by have y: (1<<<R)-1=2^R-1:=(by simp[Nat.shiftLeft_eq]);rw[y];apply dy;intro j;rw[f0,d8];by_cases z: j<R;{simp[z,h j z]};{simp[z]}
lemma CW {R j: Nat}(y: j<R): ((1<<<R)-1).testBit j=true:=by have z: (1<<<R)-1=2^R-1:=(by simp[Nat.shiftLeft_eq]);rw[z,d8];simp[y]
structure G where
 D: Nat
 n :Nat
 c :Nat
 K :Bool
def A7 (d: Y G): Nat:=d.foldl (λz y=>lor z y.D) 0
lemma Bh (d: Y G)(z j: Nat):(d.foldl (λx y=>lor x y.D) z).testBit j=(z.testBit j||d.any (λy=>y.D.testBit j)):=by induction d generalizing z with|nil=>simp;|cons y w v=>simp only[f9,v,fH];rw[show (lor z y.D).testBit j=(z.testBit j||y.D.testBit j) from fj z y.D j,fJ]
def AA (z:Nat):Nat->Nat->Nat
|0,_=>0
|k+1,m=>(if m.testBit (z+k) then 1 else 0)+AA z k m
def AY (lo:Nat):Nat->Nat->Nat
|0,_=>0
|k+1,m=>match beq (land m (shiftLeft 1 (add lo k))) 0 with|true=>add 1 (AY lo k m)|false=>AY lo k m
lemma p8 (z k m:Nat):AY z (k+1) m=(if m.testBit (z+k) then 0 else 1)+AY z k m:=by
 conv_lhs=>unfold AY
 rw[G4.ad.u];cases m.testBit (z+k)<;>simp
lemma DN (z:Nat):∀k a b,AY z k a≤AY z k (a|||b)+AA z k b
|0,_,_=>gm 0
|k+1,a,b=>by rw[p8,p8];simp only[AA,fj];have y:=DN z k a b;cases a.testBit (z+k)<;>cases b.testBit (z+k)<;>simp<;>omega
lemma CB (z:Nat):∀k m,(∀j,j<k->m.testBit (z+j)=true)->AY z k m=0
|0,_,_=>rfl
|k+1,m,h=>by rw[p8];simp only[h k (eU k),gJ,fS];exact CB z k m (λj y=>h j (en y))
lemma EX (z:Nat):∀k,AY z k 0=k
|0=>rfl
|k+1=>by rw[p8];simp only[eB,dR,gI];rw[EX z k];omega
def xl (d:Y G):Nat:=d.foldl (λz y=>lor z y.n) 0
def xk (d:Y G):Nat:=d.foldl (λz y=>lor z y.c) 0
lemma F8 (d:Y G)(z j:Nat):(d.foldl (λx y=>lor x y.n) z).testBit j=(z.testBit j||d.any (λy=>y.n.testBit j)):=by induction d generalizing z with|nil=>simp;|cons y w v=>simp only[f9,v,fH];rw[show (lor z y.n).testBit j=(z.testBit j||y.n.testBit j) from fj z y.n j,fJ]
lemma F7 (d:Y G)(z j:Nat):(d.foldl (λx y=>lor x y.c) z).testBit j=(z.testBit j||d.any (λy=>y.c.testBit j)):=by induction d generalizing z with|nil=>simp;|cons y w v=>simp only[f9,v,fH];rw[show (lor z y.c).testBit j=(z.testBit j||y.c.testBit j) from fj z y.c j,fJ]
def qT (z:aO):Nat->Y (Y G)->Y Nat×Y Nat
|_,[]=>([],[])
|x,d::y=>let r:=qT z (add x 1) y;match z.any (λp=>beq p.1 x) with|true=>(xl d::r.1,xk d::r.2)|false=>(0::r.1,0::r.2)
lemma AN (z:aO):∀y ds,(qT z y ds).1.length=ds.length/\(qT z y ds).2.length=ds.length
|_,[]=>⟨rfl,rfl⟩
|y,d::x=>by unfold qT;dsimp only;have w:=AN z (y+1) x;cases z.any (λp=>beq p.1 y)<;>simp[w.1,w.2]
lemma AO (z:aO):∀y ds k (v:k<ds.length),z.any (λp=>beq p.1 (y+k))=true->(qT z y ds).1.getD k 0=xl (ds[k]'v)/\(qT z y ds).2.getD k 0=xk (ds[k]'v)
|_,[],_,v,_=>by cases v
|y,d::w,0,_,x=>by unfold qT;dsimp only;simp only[fV] at x;rw[x];exact⟨rfl,rfl⟩
|y,d::w,k+1,v,x=>by unfold qT;dsimp only;have u:=AO z (y+1) w k (df v) (by simpa[fI,fQ 1 k] using x);cases z.any (λp=>beq p.1 y)<;>exact u
def qU (w x:Nat):Y G->Y G
|[]=>[]
|y::z=>match beq (land y.n w) y.n with|false=>qU w x z|true=>match beq (land y.c x) y.c with|false=>qU w x z|true=>y::qU w x z
lemma wV {w y:Nat}{z:G}:∀{d:Y G},z∈d->(z.n&&&w=z.n)->(z.c&&&y=z.c)->z∈qU w y d
|[],h,_,_=>by cases h
|x::r,h,s,t=>by
  unfold qU;rcases tR h with rfl|u;{change z∈(match beq (z.n&&&w) z.n with|false=>_|true=>match beq (z.c&&&y) z.c with|false=>_|true=>z::_);rw[Q3 s,Q3 t];exact dQ}
  . have v:=wV u s t;cases beq (land x.n w) x.n;{exact v};{cases beq (land x.c y) x.c;{exact v};{exact dz _ v}}
def Du (z:aO)(n x:Nat)(u v:Y Nat):Nat->Y (Y G)->Y (Y G)
|_,[]=>[]
|b,d::t=>
  let y:=z.filter (λp=>match beq p.2 b with|false=>false|true=>blt p.1 n)
  let q:=match y with
   | []=>d
   | _::_=>
    let r:=y.foldl (λw p=>land w (u.getD p.1 x)) x;let s:=y.foldl (λw p=>land w (v.getD p.1 x)) x
    match beq r x with
    |true=>match beq s x with|true=>d|false=>qU r s d
    |false=>qU r s d
  q::Du z n x u v (add b 1) t
def G5 (x:Nat)(y:aO)(z:Y (Y G)):Y (Y G):=let u:=qT y 0 z;Du y z.length x u.1 u.2 0 z
lemma De {u t: Y Nat}{R: Nat}(n: u.length=R)(m: t.length=R)(s: (u.zip t).all (λ(x,y)=>x&&&y==x)=true)(w: Nat):pF (λx=>x.testBit w) u&&&pF (λx=>x.testBit w) t=pF (λx=>x.testBit w) u:=by apply F5;intro j p;rw[th] at p ⊢;split at p;{rename_i v;have z: j<t.length:=(by omega);rw[gl z];have q: (u[j]'v,t[j]'z)∈u.zip t:=(by rw[List.mem_iff_getElem];exact⟨j,by simp[v,z],by simp⟩);have o:=gE.mp (uL s _ q);rw[dB _ _ v] at p;rw[dB _ _ z];have r: (u[j]'v&&&t[j]'z).testBit w=(u[j]'v).testBit w:=gK (·.testBit w) o;rw[f0,p,fF] at r;exact r};{cases p}
lemma Fb {v: Nat}{u: Y aI}{k: Nat}{c: Y Nat}(y: c∈iB v u k): c.length=u.length:=by induction u generalizing k c with|nil=>simp[iB] at y;subst y;rfl;|cons r q t=>simp only[iB,eD] at y;obtain⟨x,_,z⟩:=y;split at z;{simp only[fO] at z;obtain⟨s,w,rfl⟩:=z;simp[t w]};{cases z}
def qY (R b0 b1:Nat):Y Nat:=(List.range R).map λj=>(if b0.testBit j then 1 else 0)+(if b1.testBit j then 2 else 0)
lemma Bn (R b0 b1:Nat):(qY R b0 b1).length=R:=by simp[qY]
lemma Dw {v:Nat}{p:Y aI}:∀{k:Nat}{q:Y Nat},q∈iB v p k->∀x∈q,x<4:=by induction p with|nil=>intro k q z x s;simp only[iB,dT] at z;subst z;cases s;|cons c m o=>intro k q z x s;simp only[iB,eD] at z;obtain⟨y,n,w⟩:=z;have u:y<4:=Q4 n;split at w;{simp only[fO] at w;obtain⟨l,r,rfl⟩:=w;rcases tR s with rfl|t;{exact u};{exact o r x t}};{cases w}
lemma Bo {q:Y Nat}(y:∀x∈q,x<4):qY q.length (pF (λx=>x.testBit 0) q) (pF (λx=>x.testBit 1) q)=q:=by apply Qf;{simp[qY]};{intro j v z;simp only[qY,eE,dW];simp only[th,gl z,dB _ _ z];have w:q[j]'z<4:=y _ (eI z);have u:∀n<4,(if n.testBit 0 then 1 else 0)+(if n.testBit 1 then 2 else 0)=n:=(by decide);exact u (q[j]'z) w}
def C (R:Nat)(z:G):Y Nat:=qY R z.n z.c
def jD (v:Nat)(c:aI):Nat:=let z:=shiftLeft 1 v;let y:=lor c.n c.c;let b0:=match beq (land (lor (lor c.K c.D) y) z) 0 with|true=>1|false=>0;let b1:=match beq (land (lor (lor c.D c.c) c.S) z) 0 with|true=>2|false=>0;let b2:=match beq (land (lor (lor c.K c.n) c.N) z) 0 with|true=>4|false=>0;let b3:=match beq (land y z) 0 with|true=>8|false=>0;lor (lor b0 b1) (lor b2 b3)
lemma kM (v:Nat)(c:aI):jD v c=((if (c.K|||c.D|||c.n|||c.c).testBit v then 0 else 1)|||(if (c.D|||c.c|||c.S).testBit v then 0 else 2)|||(if (c.K|||c.n|||c.N).testBit v then 0 else 4)|||(if (c.n|||c.c).testBit v then 0 else 8)):=by
 unfold jD;dsimp only;rw[G4.ad.u,G4.ad.u,G4.ad.u,G4.ad.u];have z:(c.K|||c.D|||(c.n|||c.c))=(c.K|||c.D|||c.n|||c.c):=(by apply dy;intro k;simp[Nat.testBit_or,fJ]);change (lor (lor (match !(c.K|||c.D|||(c.n|||c.c)).testBit v with|true=>1|false=>0) (match !(c.D|||c.c|||c.S).testBit v with|true=>2|false=>0)) (lor (match !(c.K|||c.n|||c.N).testBit v with|true=>4|false=>0) (match !(c.n|||c.c).testBit v with|true=>8|false=>0)))=_;rw[z]
 cases (c.K|||c.D|||c.n|||c.c).testBit v <;>
  cases (c.D|||c.c|||c.S).testBit v <;>
  cases (c.K|||c.n|||c.N).testBit v <;>
  cases (c.n|||c.c).testBit v<;>rfl
lemma zr (v:Nat)(c:aI):jD v c<16:=by
 rw[kM]
 cases (c.K|||c.D|||c.n|||c.c).testBit v <;>
  cases (c.D|||c.c|||c.S).testBit v <;>
  cases (c.K|||c.n|||c.N).testBit v <;>
  cases (c.n|||c.c).testBit v<;>decide
lemma zt (v:Nat)(c:aI):(jD v c).testBit 0=iP c v 0:=by
 rw[kM];unfold iP;simp only[fj]
 cases c.K.testBit v<;>cases c.D.testBit v<;>cases c.n.testBit v<;>cases c.c.testBit v <;>
  cases c.S.testBit v<;>cases c.N.testBit v<;>decide
lemma C9 (v:Nat)(c:aI):(jD v c).testBit 1=iP c v 1:=by
 rw[kM];unfold iP;simp only[fj]
 cases c.K.testBit v<;>cases c.D.testBit v<;>cases c.n.testBit v<;>cases c.c.testBit v <;>
  cases c.S.testBit v<;>cases c.N.testBit v<;>decide
lemma C8 (v:Nat)(c:aI):(jD v c).testBit 2=iP c v 2:=by
 rw[kM];unfold iP;simp only[fj]
 cases c.K.testBit v<;>cases c.D.testBit v<;>cases c.n.testBit v<;>cases c.c.testBit v <;>
  cases c.S.testBit v<;>cases c.N.testBit v<;>decide
lemma C7 (v:Nat)(c:aI):(jD v c).testBit 3=iP c v 3:=by
 rw[kM];unfold iP;simp only[fj]
 cases c.K.testBit v<;>cases c.D.testBit v<;>cases c.n.testBit v<;>cases c.c.testBit v <;>
  cases c.S.testBit v<;>cases c.N.testBit v<;>decide
lemma yI (v:Nat):jD v aI.empty=15:=by rw[kM];unfold aI.empty;simp
def p7:Y G->Y G->Y G
|[],y=>y
|z::x,y=>⟨2*z.D,2*z.n,2*z.c,z.K⟩::p7 x y
def nO:Y G->Y G->Y G
|[],y=>y
|z::x,y=>⟨1+2*z.D,1+2*z.n,2*z.c,z.K⟩::nO x y
def nN:Y G->Y G->Y G
|[],y=>y
|z::x,y=>⟨1+2*z.D,2*z.n,1+2*z.c,z.K⟩::nN x y
def qC:Y G->Y G->Y G
|[],y=>y
|z::x,y=>⟨1+2*z.D,1+2*z.n,1+2*z.c,z.K⟩::qC x y
lemma pf:∀y z (c:G),c∈z->c∈p7 y z
|[],_,_,h=>h
|_::y,z,c,h=>dz _ (pf y z c h)
lemma qb:∀w y (z:G),z∈w->⟨2*z.D,2*z.n,2*z.c,z.K⟩∈p7 w y
|[],_,_,h=>by cases h
|x::w,y,z,h=>by rcases tR h with rfl|v;{exact dQ};{exact dz _ (qb w y z v)}
lemma pd:∀y z (c:G),c∈z->c∈nO y z
|[],_,_,h=>h
|_::y,z,c,h=>dz _ (pd y z c h)
lemma qa:∀w y (z:G),z∈w->⟨1+2*z.D,1+2*z.n,2*z.c,z.K⟩∈nO w y
|[],_,_,h=>by cases h
|x::w,y,z,h=>by rcases tR h with rfl|v;{exact dQ};{exact dz _ (qa w y z v)}
lemma p9:∀y z (c:G),c∈z->c∈nN y z
|[],_,_,h=>h
|_::y,z,c,h=>dz _ (p9 y z c h)
lemma q9:∀w y (z:G),z∈w->⟨1+2*z.D,2*z.n,1+2*z.c,z.K⟩∈nN w y
|[],_,_,h=>by cases h
|x::w,y,z,h=>by rcases tR h with rfl|v;{exact dQ};{exact dz _ (q9 w y z v)}
lemma q8:∀w y (z:G),z∈w->⟨1+2*z.D,1+2*z.n,1+2*z.c,z.K⟩∈qC w y
|[],_,_,h=>by cases h
|x::w,y,z,h=>by rcases tR h with rfl|v;{exact dQ};{exact dz _ (q8 w y z v)}
def io (x:Bool):Y Nat->Nat->Y G
|[],0=>[⟨0,0,0,x⟩]
|[],_+1=>[⟨0,0,0,false⟩]
|m::y,0=>if m.testBit 0 then io x y 0 else []
|m::y,k+1=>
  let a:=if beq (m>>>1) 0 then []
   else let z:=io x y k;let w:=if m.testBit 3 then qC z [] else [];let v:=if m.testBit 2 then nN z w else w;if m.testBit 1 then nO z v else v
  if m.testBit 0 then p7 (io x y (k+1)) a else a
lemma q3 (v:Bool):∀(y:Y Nat)(k:Nat),y.length<k->io v y k=io false y y.length
|[],0,x=>by cases x
|[],_+1,_=>rfl
|m::y,0,x=>by cases x
|m::y,k+1,x=>by
  simp only[eG] at x
  cases y with
  |nil=>
   have u:1≤k:=by omega
   cases k with
   |zero=>omega
   |succ t=>
    conv_lhs=>{unfold io}
    conv_rhs=>{unfold io}
    rfl
  |cons w z=>
   rw[eG (a:=m)];conv_lhs=>{unfold io}
   conv_rhs=>{unfold io}
   rw[q3 v (w::z) k (by simp at x ⊢;omega),q3 v (w::z) (k+1) (by simp at x ⊢;omega),q3 false (w::z) ((w::z).length+1) (by simp)]
lemma wG (z:Bool):∀ex,io z (fm ex 15) 0=[⟨0,0,0,z⟩]
|0=>rfl
|e+1=>by simp only[List.replicate_succ,io];exact wG z e
def Cr:Y G:=[⟨0,0,0,false⟩,⟨1,1,0,false⟩,⟨1,0,1,false⟩,⟨1,1,1,false⟩]
def DK:Y G:=[⟨0,0,0,false⟩,⟨1,1,0,true⟩,⟨1,0,1,true⟩,⟨1,1,1,true⟩]
def DL:Y G:=[⟨0,0,0,false⟩,⟨2,2,0,false⟩,⟨2,0,2,false⟩,⟨2,2,2,false⟩,⟨1,1,0,false⟩,⟨1,0,1,false⟩,⟨1,1,1,false⟩]
def DJ:Y G:=[⟨0,0,0,false⟩,⟨2,2,0,true⟩,⟨2,0,2,true⟩,⟨2,2,2,true⟩,⟨1,1,0,true⟩,⟨1,0,1,true⟩,⟨1,1,1,true⟩]
def Cp:Y G:=[⟨0,0,0,false⟩,⟨2,2,0,false⟩,⟨2,0,2,false⟩,⟨2,2,2,false⟩,⟨1,1,0,false⟩,⟨3,3,0,false⟩,⟨3,1,2,false⟩,⟨3,3,2,false⟩,⟨1,0,1,false⟩,⟨3,2,1,false⟩,⟨3,0,3,false⟩,⟨3,2,3,false⟩,⟨1,1,1,false⟩,⟨3,3,1,false⟩,⟨3,1,3,false⟩,⟨3,3,3,false⟩]
def DI:Y G:=[⟨0,0,0,false⟩,⟨2,2,0,false⟩,⟨2,0,2,false⟩,⟨2,2,2,false⟩,⟨1,1,0,false⟩,⟨3,3,0,true⟩,⟨3,1,2,true⟩,⟨3,3,2,true⟩,⟨1,0,1,false⟩,⟨3,2,1,true⟩,⟨3,0,3,true⟩,⟨3,2,3,true⟩,⟨1,1,1,false⟩,⟨3,3,1,true⟩,⟨3,1,3,true⟩,⟨3,3,3,true⟩]
lemma Ao:Cr=io false [15] 1:=rfl
lemma Co:DK=io true [15] 1:=rfl
lemma Cq:DL=io false [15,15] 1:=rfl
lemma Cn:DJ=io true [15,15] 1:=rfl
lemma An:Cp=io false [15,15] 2:=rfl
lemma Cm:DI=io true [15,15] 2:=rfl
def uK (z:Bool)(y k:Nat):Y G:=match y,k with|_,0=>[⟨0,0,0,z⟩]|0,_+1=>[⟨0,0,0,false⟩]|1,1=>(match z with|true=>DK|false=>Cr)|1,_+2=>Cr|2,1=>(match z with|true=>DJ|false=>DL)|2,2=>(match z with|true=>DI|false=>Cp)|2,_+3=>Cp|e,k=>io z (fm e 15) k
lemma B5 (z:Bool):∀ex k,uK z ex k=io z (fm ex 15) k
|e,0=>(wG z e).symm
|0,_+1=>rfl
|1,1=>by cases z<;>[exact Ao;exact Co]
|1,k+2=>by rw[uK,Ao];exact (q3 z [15] (k+2) (by simp)).symm
|2,1=>by cases z<;>[exact Cq;exact Cn]
|2,2=>by cases z<;>[exact An;exact Cm]
|2,k+3=>by rw[uK,An];exact (q3 z [15,15] (k+3) (by simp)).symm
|_+3,_+1=>rfl
def Em:Y G->Y G->Y G
|[],y=>y
|z::x,y=>⟨add z.D z.D,add z.n z.n,add z.c z.c,z.K⟩::Em x y
def DM:Y G->Y G->Y G
|[],y=>y
|z::x,y=>⟨Nat.succ (add z.D z.D),Nat.succ (add z.n z.n),add z.c z.c,z.K⟩::DM x y
def Dm:Y G->Y G->Y G
|[],y=>y
|z::x,y=>⟨Nat.succ (add z.D z.D),add z.n z.n,Nat.succ (add z.c z.c),z.K⟩::Dm x y
def Dl:Y G->Y G->Y G
|[],y=>y
|z::x,y=>⟨Nat.succ (add z.D z.D),Nat.succ (add z.n z.n),Nat.succ (add z.c z.c),z.K⟩::Dl x y
lemma Ar (x:Nat):add x x=2*x:=by change x+x=2*x;omega
lemma xP (x:Nat):Nat.succ (add x x)=1+2*x:=by change x+x+1=1+2*x;omega
lemma B6:∀x y,Em x y=p7 x y
|[],_=>rfl
|z::x,y=>by unfold Em p7;rw[B6 x y];congr 1;cases z;simp only[G.mk.injEq,and_true];exact⟨Ar _,Ar _,Ar _⟩
lemma Cy:∀x y,DM x y=nO x y
|[],_=>rfl
|z::x,y=>by unfold DM nO;rw[Cy x y];congr 1;cases z;simp only[G.mk.injEq,and_true];exact⟨xP _,xP _,Ar _⟩
lemma Cx:∀x y,Dm x y=nN x y
|[],_=>rfl
|z::x,y=>by unfold Dm nN;rw[Cx x y];congr 1;cases z;simp only[G.mk.injEq,and_true];exact⟨xP _,Ar _,xP _⟩
lemma Cw:∀x y,Dl x y=qC x y
|[],_=>rfl
|z::x,y=>by unfold Dl qC;rw[Cw x y];congr 1;cases z;simp only[G.mk.injEq,and_true];exact⟨xP _,xP _,xP _⟩
def hJ:Y Nat->Nat
|[]=>0
|m::z=>match beq (land m 1) 0 with|true=>add 1 (hJ z)|false=>hJ z
lemma kp (m:Nat)(z:Y Nat):hJ (m::z)=(if m.testBit 0 then 0 else 1)+hJ z:=by
 conv_lhs=>unfold hJ
 rw[show (1:Nat)=shiftLeft 1 0 from rfl,G4.ad.u];cases m.testBit 0<;>simp
lemma nD (y:Bool):∀z,p7 (io y z 0) []=io y z 0
|[]=>rfl
|m::z=>by unfold io;cases m.testBit 0;{rfl};{exact nD y z}
lemma i3 (t:Bool)(u:Nat):∀(y:Y Nat)(k:Nat),k<hJ y->io t (y++fm u 15) k=[]
|[],_,z=>by cases z
|m::y,0,z=>by rw[kp] at z;simp only[eF,io];cases s:m.testBit 0;{rfl};{simp only[s,gJ,fS] at z ⊢;exact i3 t u y 0 z}
|m::y,k+1,z=>by rw[kp] at z;simp only[eF,io];cases s:m.testBit 0;{simp only[s,dR,gI] at z ⊢;have v:=i3 t u y k (by omega);rw[v];cases beq (m>>>1) 0<;>cases m.testBit 3<;>cases m.testBit 2<;>cases m.testBit 1<;>rfl};{simp only[s,gJ,fS] at z ⊢;have w:=i3 t u y (k+1) z;have x:=i3 t u y k (by omega);rw[w,x];cases beq (m>>>1) 0<;>cases m.testBit 3<;>cases m.testBit 2<;>cases m.testBit 1<;>rfl}
lemma yf {m:Nat}(z:m<16):beq (land m 14) 0=beq (m>>>1) 0:=by have h:∀x:Fin 16,beq (land x.val 14) 0=beq (x.val>>>1) 0:=(by decide);exact h ⟨m,z⟩
def n4 (u:Bool)(v:Nat):Y Nat->Nat->Y G
|[],s=>uK u v s
|m::w,0=>match beq (land m 1) 0 with|false=>Em (n4 u v w 0) []|true=>match beq (land m 14) 0 with|true=>[]|false=>let z:=n4 u v w 0;let y:=match beq (land m 8) 0 with|true=>[]|false=>Dl z [];let x:=match beq (land m 4) 0 with|true=>y|false=>Dm z y;match beq (land m 2) 0 with|true=>x|false=>DM z x
|m::w,s+1=>
  let t:=add s 1
  match beq (land m 1) 0 with
  |true=>
   match beq (land m 14) 0 with
   |true=>[]
   |false=>let z:=n4 u v w t;let y:=match beq (land m 8) 0 with|true=>[]|false=>Dl z [];let x:=match beq (land m 4) 0 with|true=>y|false=>Dm z y;match beq (land m 2) 0 with|true=>x|false=>DM z x
  |false=>
   let a:=match beq (land m 14) 0 with
    |true=>[]
    |false=>let z:=n4 u v w s;let y:=match beq (land m 8) 0 with|true=>[]|false=>Dl z [];let x:=match beq (land m 4) 0 with|true=>y|false=>Dm z y;match beq (land m 2) 0 with|true=>x|false=>DM z x
   Em (n4 u v w t) a
lemma oo (q:Bool)(ex:Nat):∀(z:Y Nat)(k:Nat),(∀m∈z,m<16)->hJ z≤k->n4 q ex z (k-hJ z)=io q (z++fm ex 15) k
|[],k,_,_=>by simp only[hJ,Nat.sub_zero,f8];exact B5 q ex k
|m::z,k,a,zz=>by
  have c:m<16:=a m dQ;have y:∀x∈z,x<16:=λx hx=>a x (dz _ hx);have b:beq (land m 1) 0= !m.testBit 0:=(by rw[show (1:Nat)=shiftLeft 1 0 from rfl];exact G4.ad.u m 0);have Q:beq (land m 2) 0= !m.testBit 1:=(by rw[show (2:Nat)=shiftLeft 1 1 from rfl];exact G4.ad.u m 1);have V:beq (land m 4) 0= !m.testBit 2:=(by rw[show (4:Nat)=shiftLeft 1 2 from rfl];exact G4.ad.u m 2);have Z:beq (land m 8) 0= !m.testBit 3:=(by rw[show (8:Nat)=shiftLeft 1 3 from rfl];exact G4.ad.u m 3);have zs:beq (land m 14) 0=beq (m>>>1) 0:=yf c;have p:hJ (m::z)=(if m.testBit 0 then 0 else 1)+hJ z:=kp m z
  have e:∀(t:Y G),
   (match beq (land m 14) 0 with|true=>[]|false=>let j:=match beq (land m 8) 0 with|true=>[]|false=>Dl t [];let i:=match beq (land m 4) 0 with|true=>j|false=>Dm t j;match beq (land m 2) 0 with|true=>i|false=>DM t i)=
   (if beq (m>>>1) 0 then [] else let j:=if m.testBit 3 then qC t [] else [];let i:=if m.testBit 2 then nN t j else j;if m.testBit 1 then nO t i else i):=by
   intro t;dsimp only;rw[zs,Q,V,Z,Cy,Cx,Cw];cases beq (m>>>1) 0<;>cases m.testBit 3<;>cases m.testBit 2<;>cases m.testBit 1<;>rfl
  cases zv:k-hJ (m::z) with
  |zero=>
   unfold n4;dsimp only;rw[b];cases w:m.testBit 0;{simp only[w,dR,gI] at p;have f:k=hJ z+1:=(by omega);subst f;simp only[eF,io,w,dR,gI,fo];rw[e];have v:=oo q ex z (hJ z) y (gm _);rw[ga] at v;rw[v]}
   . simp only[w,gJ,fS] at p;have f:k=hJ z:=(by omega);subst f;simp only[fD,B6];have v:=oo q ex z (hJ z) y (gm _);rw[ga] at v;rw[v]
     cases y1:hJ z with
     |zero=>simp only[eF,io,w,gJ];exact nD q (z++fm ex 15)
     |succ c'=>
      simp only[eF,io,w,gJ];have d:io q (z++fm ex 15) c'=[]:=i3 q ex z c' (by omega);rw[d]
      have N:(if beq (m>>>1) 0 then [] else let j:=if m.testBit 3 then qC [] [] else [];let i:=if m.testBit 2 then nN [] j else j
       if m.testBit 1 then nO [] i else i)=[]:=by
       cases beq (m>>>1) 0<;>cases m.testBit 3<;>cases m.testBit 2<;>cases m.testBit 1<;>rfl
      rw[N]
  |succ s=>unfold n4;dsimp only;rw[b];cases w:m.testBit 0;{simp only[w,dR,gI] at p;have f:k=(hJ z+s+1)+1:=(by omega);subst f;simp only[eF,io,w,dR,gI,fo];rw[e];have v:=oo q ex z (hJ z+s+1) y (by omega);have r:hJ z+s+1-hJ z=add s 1:=(by change _=s+1;omega);rw[r] at v;rw[v]};{simp only[w,gJ,fS] at p;have f:k=(hJ z+s)+1:=(by omega);subst f;simp only[eF,io,w,gJ,fD,B6];rw[e];have o:=oo q ex z (hJ z+s+1) y (by omega);have h:hJ z+s+1-hJ z=add s 1:=(by change _=s+1;omega);rw[h] at o;have l:=oo q ex z (hJ z+s) y (by omega);have g:hJ z+s-hJ z=s:=(by omega);rw[g] at l;rw[o,l]}
def jq (n u:Nat)(z:aO)(v:Nat)(sC:Y Nat):G:=
 let w:= !u.testBit v;let y:=iR n u z v
 { D:=pF (. !=0) sC,n:=pF (λx=>x.testBit 0) sC,c:=pF (λx=>x.testBit 1) sC,
    K:=w&&ble y (i6 sC) }
def jc (z:Bool)(k:Nat)(sC:Y Nat):G:=⟨pF (. !=0) sC,pF (λx=>x.testBit 0) sC,pF (λx=>x.testBit 1) sC,z&&ble k (i6 sC)⟩
def Aa (u v ex:Nat)(y:Y Nat)(z:Nat):Y G:=n4 (beq (land u (shiftLeft 1 v)) 0) ex y z
def Dc (_n u:Nat)(_arcs:aO)(v:Nat)(z:Y aI)(k:Nat):Y G:=io (!u.testBit v) (z.map (jD v)) k
lemma sB {v:Nat}{n:Y aI}(l:Bool):∀{q:Y Nat},q∈iB v n 0->jc l 0 q=⟨0,0,0,l⟩:=by
 induction n with
 |nil=>intro q w;simp only[iB,dT] at w;subst w;simp[jc,pF,i6]
 |cons c m k=>
  intro q w;simp only[iB,eD] at w;obtain⟨x,j,y⟩:=w;have t:x=0\/x=1\/x=2\/x=3:=(by simp only[fk] at j;omega);rcases t with rfl|rfl|rfl|rfl
  . simp only[eQ,fT,fG] at y;split at y;{simp only[fO] at y;obtain⟨u,s,rfl⟩:=y;have z:=k s;have i:pF (. !=0) u=0:=gK G.D z;have o:pF (λx=>x.testBit 0) u=0:=gK G.n z;have p:pF (λx=>x.testBit 1) u=0:=gK G.c z;have r:ble 0 (i6 (0::u))=true:=gF.mpr (go _);unfold jc;rw[r];simp only[pF,i,o,p,fG];rfl};{cases y}
  all_goals simp at y
lemma Cu {v:Nat}{rs:Y aI}(s:Bool):∀{k:Nat}{q:Y Nat},q∈iB v rs k->jc s k q∈io s (rs.map (jD v)) k:=by
 induction rs with
 |nil=>intro k q b;simp only[iB,dT] at b;subst b;cases k with|zero=>simp[io,jc,pF,i6];|succ k'=>simp[io,jc,pF,i6,show ble (k'+1) 0=false from rfl]
 |cons c m a=>
  intro k q b;have yb:=b;simp only[iB,eD] at b;obtain⟨x,hx,r⟩:=b;have Z:x=0\/x=1\/x=2\/x=3:=(by simp only[fk] at hx;omega);have zv:=zt v c;have N:=C9 v c;have Q:=C8 v c;have V:=C7 v c;have o:∀(t:Bool)(i w:Y G)(z:G),z∈w->z∈(if t then p7 i w else w):=λt i w z l=>by split;{exact pf i w z l};{exact l}
  have j:∀(t:Bool)(i w:Y G)(z:G),z∈w->z∈(if t then nO i w else w):=λt i w z l=>by split;{exact pd i w z l};{exact l}
  have e:∀(t:Bool)(i w:Y G)(z:G),z∈w->z∈(if t then nN i w else w):=λt i w z l=>by split;{exact p9 i w z l};{exact l}
  cases k with
  |zero=>
   rcases Z with rfl|rfl|rfl|rfl
   . simp only[eQ,fT,fG] at r;split at r;{rename_i h0;simp only[fB,io,zv,h0,gJ,fO] at r ⊢;obtain⟨y,p,rfl⟩:=r;rw[sB s yb,<- sB s p];exact a p};{cases r}
   all_goals simp at r
  |succ k1=>
   simp only[fB,io];rcases Z with rfl|rfl|rfl|rfl;{simp only[eQ,fT,fG] at r;split at r;{rename_i h0;simp only[fO] at r;obtain⟨y,p,rfl⟩:=r;simp only[zv,h0,gJ];have n:jc s (k1+1) (0::y)=⟨2*(jc s (k1+1) y).D,2*(jc s (k1+1) y).n,2*(jc s (k1+1) y).c,(jc s (k1+1) y).K⟩:=(by simp[jc,pF,i6]);rw[n];exact qb _ _ _ (a p)};{cases r}}
   . split at r
     . rename_i ha;have h1:iP c v 1=true:=(vB ha).1;simp only[fO] at r;obtain⟨y,p,rfl⟩:=r;have f:beq (jD v c>>>1) 0=false:=tP λl=>by have d:=gK (·.testBit 0) (Q0 l);rw[dg,eB,N,h1] at d;cases d
       apply o;simp only[f,dR,gI,N,h1,gJ];have u:ble (k1+1) (1+i6 y)=ble k1 (i6 y):=uS (by simp[Nat.ble_eq];omega);have y2:i6 (1::y)=1+i6 y:=by simp[i6]
       have n:jc s (k1+1) (1::y)=⟨1+2*(jc s k1 y).D,1+2*(jc s k1 y).n,2*(jc s k1 y).c,(jc s k1 y).K⟩:=(by unfold jc;rw[y2,u];have g:(1:Nat).testBit 0=true:=rfl;have h:(1:Nat).testBit 1=false:=rfl;simp[pF,g,h]);rw[n];exact qa _ _ _ (a p)
     . cases r
   . split at r
     . rename_i ha;have h2:iP c v 2=true:=(vB ha).1;simp only[fO] at r;obtain⟨y,p,rfl⟩:=r;have f:beq (jD v c>>>1) 0=false:=tP λl=>by have d:=gK (·.testBit 1) (Q0 l);rw[dg,eB,Q,h2] at d;cases d
       apply o;simp only[f,dR,gI];apply j;simp only[Q,h2,gJ];have u:ble (k1+1) (1+i6 y)=ble k1 (i6 y):=uS (by simp[Nat.ble_eq];omega);have y1:i6 (2::y)=1+i6 y:=by simp[i6]
       have n:jc s (k1+1) (2::y)=⟨1+2*(jc s k1 y).D,2*(jc s k1 y).n,1+2*(jc s k1 y).c,(jc s k1 y).K⟩:=(by unfold jc;rw[y1,u];have g:(2:Nat).testBit 0=false:=rfl;have h:(2:Nat).testBit 1=true:=rfl;simp[pF,g,h]);rw[n];exact q9 _ _ _ (a p)
     . cases r
   . split at r
     . rename_i ha;have h3:iP c v 3=true:=(vB ha).1;simp only[fO] at r;obtain⟨y,p,rfl⟩:=r;have f:beq (jD v c>>>1) 0=false:=tP λl=>by have d:=gK (·.testBit 2) (Q0 l);rw[dg,eB,V,h3] at d;cases d
       apply o;simp only[f,dR,gI];apply j;apply e;simp only[V,h3,gJ];have u:ble (k1+1) (1+i6 y)=ble k1 (i6 y):=uS (by simp[Nat.ble_eq];omega);have zz:i6 (3::y)=1+i6 y:=by simp[i6]
       have n:jc s (k1+1) (3::y)=⟨1+2*(jc s k1 y).D,1+2*(jc s k1 y).n,1+2*(jc s k1 y).c,(jc s k1 y).K⟩:=(by unfold jc;rw[zz,u];have g:(3:Nat).testBit 0=true:=rfl;have h:(3:Nat).testBit 1=true:=rfl;simp[pF,g,h]);rw[n];exact q8 _ _ _ (a p)
     . cases r
lemma Fc {n u v:Nat}{z:aO}{y:Y aI}{q:Y Nat}(h:q∈iB v y (iR n u z v)):jq n u z v q∈Dc n u z v y (iR n u z v):=Cu (!u.testBit v) h
def BD (n u: Nat)(arcs: aO)(x: Y aI)(z: Y (Nat×Nat)): Y (Y G):=z.map λy=>Dc n u arcs y.1 x y.2
lemma DU {n u:Nat}{arcs:aO}{p:Y aI}{z:Y (Nat×Nat)}{r:Y (Y Nat)}(h:r∈vM p z)(s:∀o∈z,o.2=iR n u arcs o.1):∃y:Y G,∃w:y.length=z.length,y.map (C p.length)=r/\(∀i (l:i<z.length),y[i]'(w▸l)=jq n u arcs (z[i]'l).1 (C p.length (y[i]'(w▸l))))/\(∀a∈y,(C p.length a).length=p.length)/\fP (·∈·) y (BD n u arcs p z):=by induction z generalizing r with|nil=>simp only[vM,dT] at h;subst h;exact⟨[],rfl,rfl,(λ_ l=>by cases l),(λ_ hc=>by cases hc),List.Forall₂.nil⟩;|cons o k Z=>simp only[vM,eD,fO] at h;obtain⟨sC,v,cs,c,rfl⟩:=h;obtain⟨y,w,g,d,hR,f⟩:=Z c (λx V=>s x (dz _ V));let q:=jq n u arcs o.1 sC;have m:sC.length=p.length:=Fb v;have t:C p.length q=sC:=(by unfold C q jq;dsimp only;rw[<- m];exact Bo (Dw v));refine⟨q::y,by simp[w],?_,?_,?_,?_⟩;{simp[t,g]};{intro i l;cases i with|zero=>simp[t,q];|succ j=>have N:j<k.length:=df l;simpa using d j N};{intro a b;rcases tR b with rfl|Q;{exact Bn _ _ _};{exact hR a Q}};{have e:o.2=iR n u arcs o.1:=s o dQ;unfold BD;simp only[fB];rw[e] at v ⊢;exact List.Forall₂.cons (Fc v) f}
lemma pS {α:Type}(f:α->Nat)(x:Nat):∀(u:Y α)(z:Nat),(∀j,x.testBit j=true->z.testBit j=true)->(∀a∈u,∀j,x.testBit j=true->(f a).testBit j=true)->x&&&u.foldl (λv a=>v&&&f a) z=x
|[],z,y,_=>F5 y
|a::as,z,y,w=>by simp only[f9];apply pS f x as (z&&&f a);{intro j t;rw[f0,y j t,w a dQ j t];rfl};{intro b s;exact w b (dz _ s)}
lemma FJ {n u R:Nat}{x:aO}{w:Y G}{z:Y (Y G)}(y:w.length=n)(g:∀v (hv:v<n),w[v]'(y▸hv)=jq n u x v (C R (w[v]'(y▸hv))))(hR:∀r∈w,(C R r).length=R)(y1:yJ x (w.map (C R))=true)(zs:fP (·∈·) w z):fP (·∈·) w (G5 ((1<<<R)-1) x z):=by
 have xy:z.length=n:=(by have vb:w.length=z.length:=(by clear y g hR y1;induction zs with|nil=>rfl;|cons _ _ ih=>simp[ih]);omega)
 have yb:∀{Z:Y G}{ds:Y (Y G)}(hf:fP (·∈·) Z ds),
  ∀i (Q:i<Z.length),
   Z[i]'Q∈ds[i]'(by
    have:Z.length=ds.length:=by clear Q;induction hf with|nil=>rfl|cons _ _ ih=>simp[ih]
    omega):=by
  intro Z ds h
  induction h with
  |nil=>intro i Q;cases Q
  |cons hx _ ih=>
   intro i Q
   cases i with
   |zero=>exact hx
   |succ j=>exact ih j (df Q)
 have ys:∀(r:G)(v:Nat)(hv:v<n),r=w[v]'(y▸hv)->∀j,r.n.testBit j=true->((1<<<R)-1).testBit j=true:=(by intro r v hv q j f;have k:=g v hv;rw[<- q] at k;have xv:(C R r).length=R:=hR r (q▸eI _);rw[gK G.n k,jq] at f;dsimp only at f;rw[th] at f;split at f;{rename_i wo;exact CW (by omega)};{cases f});have yp:∀(r:G)(v:Nat)(hv:v<n),r=w[v]'(y▸hv)->∀j,r.c.testBit j=true->((1<<<R)-1).testBit j=true:=by intro r v hv q j f;have k:=g v hv;rw[<- q] at k;have xv:(C R r).length=R:=hR r (q▸eI _);rw[gK G.c k,jq] at f;dsimp only at f;rw[th] at f;split at f;{rename_i wo;exact CW (by omega)};{cases f}
 suffices ∀(b:Nat)(Z:Y G)(ds:Y (Y G)),
  fP (·∈·) Z ds->
  (∀i (Q:i<Z.length),∃hbi:b+i<n,Z[i]'Q=w[b+i]'(y▸hbi))->
  fP (·∈·) Z (Du x z.length ((1<<<R)-1) (qT x 0 z).1 (qT x 0 z).2 b ds) by
  exact this 0 w z zs (λi Q=>⟨by omega,by simp⟩)
 intro b Z ds wb yz
 induction wb generalizing b with
 |nil=>exact List.Forall₂.nil
 | @cons r d va vc V _ ih=>
  simp only[Du];obtain⟨s,q⟩:=yz 0 (eR _);simp only[fV,di] at s q;refine List.Forall₂.cons ?_ (ih (b+1) λi Q=>?_)
  . cases ws:x.filter (λp=>match beq p.2 b with|false=>false|true=>blt p.1 z.length) with
    |nil=>exact V
    |cons e es=>
     have m:∀p∈e::es,
      (∀j,r.n.testBit j=true->((qT x 0 z).1.getD p.1 ((1<<<R)-1)).testBit j=true)/\
      (∀j,r.c.testBit j=true->((qT x 0 z).2.getD p.1 ((1<<<R)-1)).testBit j=true):=by
      rintro⟨a,b'⟩ hp;rw[<- ws] at hp;obtain⟨w0,c⟩:=Q5 hp;have yy:(beq b' b&&blt a z.length)=true:=(by cases v2:beq b' b<;>rw[v2] at c<;>[cases c;exact c]);obtain⟨xz,wj⟩:=vB yy;have v1:b'=b:=Q0 xz;rw[v1] at w0;have o:a<z.length:=gD.mp wj;have t:a<n:=xy▸o;have l:=uL y1 (a,b) w0;dsimp only at l;have zz:(w.map (C R)).getD a []=C R (w[a]'(y▸t)):=(by rw[dB _ _ (by simp[y,t]),eE]);have zv:(w.map (C R)).getD b []=C R (w[b]'(y▸s)):=(by rw[dB _ _ (by simp[y,s]),eE]);rw[zz,zv] at l;have wf:(C R (w[b]'(y▸s))).length=R:=hR _ (eI _);have wg:(C R (w[a]'(y▸t))).length=R:=hR _ (eI _);have xp:r.n&&&(w[a]'(y▸t)).n=r.n:=(by rw[q,gK G.n (g b s),gK G.n (g a t),jq,jq];dsimp only;exact De wf wg l 0);have xa:r.c&&&(w[a]'(y▸t)).c=r.c:=(by rw[q,gK G.c (g b s),gK G.c (g a t),jq,jq];dsimp only;exact De wf wg l 1);have y2:w[a]'(y▸t)∈z[a]'o:=yb zs a (y▸t);have wi:x.any (λp=>beq p.1 (0+a))=true:=wB ⟨(a,b),w0,by simp[Nat.beq_refl]⟩;have x0:=AO x 0 z a o wi;have wp:=AN x 0 z
      have v0:(qT x 0 z).1.getD a ((1<<<R)-1)=xl (z[a]'o):=by
       rw[dB _ _ (by omega)]
       have:=x0.1;rwa[dB _ _ (by omega)] at this
      have wv:(qT x 0 z).2.getD a ((1<<<R)-1)=xk (z[a]'o):=by
       rw[dB _ _ (by omega)]
       have:=x0.2;rwa[dB _ _ (by omega)] at this
      rw[v0,wv];refine⟨λj f=>?_,λj f=>?_⟩
      . have xx:(w[a]'(y▸t)).n.testBit j=true:=by
         have:=gK (·.testBit j) xp;rw[f0,f,fF] at this;exact this
        rw[xl,F8,f3];exact L (wB ⟨_,y2,xx⟩)
      . have xx:(w[a]'(y▸t)).c.testBit j=true:=by
         have:=gK (·.testBit j) xa;rw[f0,f,fF] at this;exact this
        rw[xk,F7,f3];exact L (wB ⟨_,y2,xx⟩)
     have h0:=pS (λp=>(qT x 0 z).1.getD p.1 ((1<<<R)-1)) r.n _ _ (ys r b s q) (λp hp=>(m p hp).1);have h1:=pS (λp=>(qT x 0 z).2.getD p.1 ((1<<<R)-1)) r.c _ _ (yp r b s q) (λp hp=>(m p hp).2);have N:=wV V h0 h1;cases beq ((e::es).foldl (λwa p=>land wa ((qT x 0 z).1.getD p.1 ((1<<<R)-1))) ((1<<<R)-1)) ((1<<<R)-1);{exact N};{cases beq ((e::es).foldl (λwa p=>land wa ((qT x 0 z).2.getD p.1 ((1<<<R)-1))) ((1<<<R)-1)) ((1<<<R)-1);{exact N};{exact V}}
  . obtain⟨h1,h2⟩:=yz (i+1) (eS Q);exact⟨by omega,by simpa[fI,fQ 1 i] using h2⟩
def jv (m:a9.aM):Y Nat:=let z:=J m;(List.range z.length).map λv=>tS 36 λi=>decide (a9.iC z (i/6)=v)||decide (a9.iC z (6+(i % 6))=v)
def CE:Y Nat->Nat->Nat
|[],_=>0
|w::y,z=>(if z.testBit 0 then w else 0)|||CE y (z>>>1)
lemma F4 (x:Y Nat)(z i:Nat):(CE x z).testBit i=true<->∃v,∃u:v<x.length,z.testBit v=true/\(x[v]'u).testBit i=true:=by induction x generalizing z with|nil=>simp[CE];|cons w x r=>simp only[CE,fj,f3,r];constructor;{rintro (h0|⟨v,u,t,s⟩);{cases y:z.testBit 0;{simp[y] at h0};{simp only[y,gJ] at h0;exact⟨0,eR _,y,h0⟩}};{exact⟨v+1,eS u,by rw[dg,fQ] at t;exact t,s⟩}};{rintro⟨v,u,t,s⟩;cases v with|zero=>left;simp[t];exact s;|succ v=>right;exact⟨v,df u,by rw[dg,fQ];exact t,s⟩}
lemma Fj (m:a9.aM)(z:Nat)(x:∀v,z.testBit v=true->v<(J m).length):CE (jv m) z=BX m z:=by
 apply dy;intro i;apply uS;rw[F4,BX,zg];constructor
 . rintro⟨v,o,s,q⟩;have p:v<(J m).length:=by simpa[jv] using o
   have y:(tS 36 λj=>
    decide (a9.iC (J m) (j/6)=v) ||
    decide (a9.iC (J m) (6+(j % 6))=v)).testBit i=true:=by
    simpa[jv] using q
   rw[zg] at y;refine⟨y.1,?_⟩;simp only[f3,e9] at y ⊢;rcases y.2 with t|u;{left;rw[t];exact s};{right;rw[u];exact s}
 . rintro⟨r,w⟩;simp only[f3] at w;rcases w with t|u;{refine⟨a9.iC (J m) (i/6),by simpa[jv] using x _ t,t,?_⟩;simp only[jv,eE,dW];rw[zg];exact⟨r,by simp⟩};{refine⟨a9.iC (J m) (6+(i % 6)),by simpa[jv] using x _ u,u,?_⟩;simp only[jv,eE,dW];rw[zg];exact⟨r,by simp⟩}
def yM (y:Y Nat)(z:Y (Y Nat)):Y ag.aQ:=let x:=(z.head?.getD []).length;(List.range x).map λj=>let (a,b):=AS z j;(CE y a,CE y b)
lemma Fs (x:ag.aQ)(z:Y ag.aQ):ag.sM (CR x z)=(x.1&&&x.2)|||ag.sM z:=by induction z with|nil=>rfl;|cons y w v=>unfold CR;split;{rfl};{simp only[ag.sM,v];apply dy;intro k;simp only[fj,f0];cases x.1.testBit k<;>cases x.2.testBit k<;>cases y.1.testBit k<;>cases y.2.testBit k<;>cases (ag.sM w).testBit k<;>rfl}
lemma Fr (z:Y ag.aQ):ag.sM (zK z)=ag.sM z:=by induction z with|nil=>rfl|cons x xs ih=>change ag.sM (CR x (zK xs))=_;rw[Fs,ih];rfl
lemma Ft (z:Y ag.aQ):ag.sM (z.map z6)=ag.sM z:=by induction z with|nil=>rfl;|cons x w y=>simp only[fB,ag.sM,z6,y];congr 1;by_cases h:x.1≤x.2;{rw[fi h,Nat.max_eq_right h]};{rw[Nat.min_eq_right (by omega),Nat.max_eq_left (by omega)];apply dy;intro k;simp only[f0,Bool.and_comm]}
lemma FB (p:Nat)(x:ag.aQ)(z:Y ag.aQ):ag.pM p (CR x z)=ag.rh (ag.rh (ag.pM p z) x.1 (x.1.testBit p)) x.2 (x.2.testBit p):=by induction z with|nil=>rfl;|cons y w v=>unfold CR;split;{rfl};{change ag.rh (ag.rh (ag.pM p (CR x w)) y.1 (y.1.testBit p)) y.2 (y.2.testBit p)= ag.rh (ag.rh (ag.rh (ag.rh (ag.pM p w) y.1 (y.1.testBit p)) y.2 (y.2.testBit p)) x.1 (x.1.testBit p)) x.2 (x.2.testBit p);rw[v,ag.BR _ x.2 y.1,ag.BR _ x.1 y.1,ag.BR _ x.2 y.2,ag.BR _ x.1 y.2]}
lemma Fy (p:Nat)(z:Y ag.aQ):ag.pM p (zK z)=ag.pM p z:=by induction z with|nil=>rfl|cons x xs ih=>change ag.pM p (CR x (zK xs))=_;rw[FB,ih];rfl
lemma FC (p:Nat)(z:Y ag.aQ):ag.pM p (z.map z6)=ag.pM p z:=by induction z with|nil=>rfl;|cons x y w=>change ag.rh (ag.rh (ag.pM p (y.map z6)) (min x.1 x.2) ((min x.1 x.2).testBit p)) (max x.1 x.2) ((max x.1 x.2).testBit p)= ag.rh (ag.rh (ag.pM p y) x.1 (x.1.testBit p)) x.2 (x.2.testBit p);rw[w];by_cases h:x.1≤x.2;{rw[fi h,Nat.max_eq_right h]};{rw[Nat.min_eq_right (by omega),Nat.max_eq_left (by omega)];exact ag.BR _ _ _ _ _}
lemma EY {m:a9.aM}{z:Y (Y Nat)}(t:z.length=(J m).length)(w:ag.kH (phys m z)=true):ag.EZ (yM (jv m) z)=true:=by have u:phys m z=zK ((yM (jv m) z).map z6):=(by unfold phys yM;dsimp only;congr 1;rw[fW];apply dM;intro j _;simp only[Function.comp_apply];have x:∀v,(AS z j).1.testBit v=true->v<(J m).length:=(by intro v s;dsimp only[AS] at s;rw[zg] at s;exact t▸s.1);have y:∀v,(AS z j).2.testBit v=true->v<(J m).length:=(by intro v s;dsimp only[AS] at s;rw[zg] at s;exact t▸s.1);rcases hdec:AS z j with⟨a,b⟩;rw[hdec] at x y;dsimp only;rw[Fj m a x,Fj m b y]);have r:=ag.Fq w;rw[u,Fr,Ft] at r;unfold ag.EZ;simp only[eA,gE,ez];refine⟨r,λp q=>ag.Fz ?_⟩;rw[<- FC,<- Fy,<- u];exact ag.Fx w q
def zI {α:Type}:Nat->Y α->Y (Nat×α)
|_,[]=>[]
|k,x::z=>(k,x)::zI (k+1) z
lemma DV {α:Type}:∀{k:Nat}{z:Y α}{v:Nat}{x:α},(v,x)∈zI k z->∃j,∃w:j<z.length,v=k+j/\z[j]'w=x
|_,[],_,_,y=>by cases y
|k,a::as,v,x,y=>by rcases tR y with s|t;{cases s;exact⟨0,eR _,(fV k).symm,rfl⟩};{obtain⟨j,w,r,u⟩:=DV t;exact⟨j+1,eS w,by omega,u⟩}
lemma E9 {α:Type}:∀{k:Nat}{y:Y α}(j:Nat)(z:j<y.length),(k+j,y[j]'z)∈zI k y
|_,[],_,z=>by cases z
|k,a::as,0,_=>by simp[zI]
|k,a::as,j+1,z=>by have h:=E9 (k:=k+1) j (df z);have x:k+1+j=k+(j+1):=(by omega);rw[x] at h;exact dz _ h
lemma Fo {α β:Type}{R:α->β->Prop}{x:Y α}{y:Y β}(h:fP R x y)(k:Nat):fP (λp q=>p.1=q.1/\R p.2 q.2) (zI k x) (zI k y):=by induction h generalizing k with|nil=>exact List.Forall₂.nil;|cons z _ w=>exact List.Forall₂.cons ⟨rfl,z⟩ (w (k+1))
lemma FL {α β:Type}{R:α->β->Prop}{t:Y α}{k v:Y β}(h:fP R t k)(g:v.Perm k):∃x,x.Perm t/\fP R x v:=by induction g generalizing t with|nil=>cases h;exact⟨[],fy _,List.Forall₂.nil⟩;|cons y _ i=>{cases h with|cons s z=>obtain⟨x,r,o⟩:=i z;exact⟨_::x,r.cons _,List.Forall₂.cons s o⟩}|swap c d l=>{cases h with|cons e z=>{cases z with|cons f w=>exact⟨_::_::_,fv _ _ _,List.Forall₂.cons f (List.Forall₂.cons e w)⟩}}|trans _ _ ih1 ih2=>obtain⟨j,p,m⟩:=ih2 h;obtain⟨u,q,n⟩:=ih1 m;exact⟨u,q.trans p,n⟩
def Fk (p:Nat×Y G×Nat):Y (Nat×Y G×Nat)->Y (Nat×Y G×Nat)
|[]=>[p]
|q::z=>if ble p.2.2 q.2.2 then p::q::z else q::Fk p z
def DZ:Y (Nat×Y G×Nat)->Y (Nat×Y G×Nat)
|[]=>[]
|p::z=>Fk p (DZ z)
lemma FH (p:Nat×Y G×Nat)(z:Y (Nat×Y G×Nat)):(Fk p z).Perm (p::z):=by induction z with|nil=>exact fy _;|cons q z y=>unfold Fk;split;{exact fy _};{exact (y.cons q).trans (fv p q z)}
lemma EP (z:Y (Nat×Y G×Nat)):(DZ z).Perm z:=by induction z with|nil=>exact fy _;|cons p z y=>exact (FH p _).trans (y.cons p)
def El (z:Y (Nat×Y G)):Y (Nat×Y G):=(DZ (z.map λp=>(p.1,p.2,p.2.length))).map λq=>(q.1,q.2.1)
lemma sDp (z:Y (Nat×Y G)):(El z).Perm z:=by unfold El;have x:=(EP (z.map λp=>(p.1,p.2,p.2.length))).map (λq=>(q.1,q.2.1));have y:(z.map λp=>(p.1,p.2,p.2.length)).map (λq=>(q.1,q.2.1))=z:=(by apply Qf<;>simp);rwa[y] at x
def fC (v:Nat):Y (Nat×G)->Ga G
|[]=>none
|(k,y)::z=>match beq k v with|true=>some y|false=>fC v z
lemma G3 {v:Nat}{y:Y (Nat×G)}{w:G}(h:fC v y=some w):(v,w)∈y:=by induction y with|nil=>cases h;|cons p x u=>rcases p with⟨k,c⟩;simp only[fC] at h;cases z:beq k v<;>rw[z] at h;{exact dz _ (u h)};{cases h;rw[Q0 z];exact dQ}
lemma fCm {v:Nat}{c:G}{x:Y (Nat×G)}(s:(v,c)∈x)(z:∀w,(v,w)∈x->w=c):fC v x=some c:=by induction x with|nil=>cases s;|cons p t r=>rcases p with⟨k,c0⟩;simp only[fC];cases y:beq k v;{rcases tR s with n|o;{cases n;rw[fU] at y;cases y};{exact r o (λw u=>z w (dz _ u))}};{have q:k=v:=Q0 y;subst q;exact gK some (z c0 dQ)}
def EB (n R:Nat)(z:Y (Nat×G)):Y (Y Nat):=(List.range n).map λv=>match fC v z with|some ci=>C R ci|none=>[]
lemma pE (v:Nat):∀(z:Y aI)(k:Nat)(q:Y Nat),q∈iB v z k->hJ (z.map (jD v))≤ i6 q
|[],_,q,w=>by simp[iB] at w;subst w;simp[hJ,i6]
|c::m,k,q,w=>by simp only[iB,eD] at w;obtain⟨x,l,u⟩:=w;split at u;{rename_i n;simp only[fO] at u;obtain⟨o,t,rfl⟩:=u;have r:=pE v m _ o t;simp only[fB,kp,i6,zt];by_cases y:x=0;{subst y;have p:iP c v 0=true:=(vB n).1;simp[p];exact r};{have s:(x==0)=false:=dJ.mpr y;simp only[s,dR,gI];cases iP c v 0<;>simp<;>omega}};{cases u}
lemma wW (v:Nat):∀(n:Y aI)(k:Nat)(q:Y Nat),q∈iB v n k->i6 q≤k
|[],k,q,w=>by simp[iB] at w;subst w;simp[i6]
|c::l,k,q,w=>by simp only[iB,eD] at w;obtain⟨x,j,t⟩:=w;split at t;{rename_i m;simp only[fO] at t;obtain⟨o,s,rfl⟩:=t;have z:=wW v l _ o s;have u:=(vB m).2;simp only[i6];by_cases y:x=0;{subst y;simp at z ⊢;exact z};{have r:(x==0)=false:=dJ.mpr y;simp only[r,dR,gI] at z u ⊢;have p:0<k:=eh (by simpa using u);omega}};{cases t}
lemma qq (v:Nat):∀(a b:Y aI)(k:Nat)(q:Y Nat),q∈iB v (a++b) k->q.take a.length∈iB v a k
|[],_,_,_,_=>by simp[iB]
|c::t,b,k,q,u=>by simp only[eF,iB,eD] at u;obtain⟨x,s,z⟩:=u;split at z;{rename_i r;simp only[fO] at z;obtain⟨w,y,rfl⟩:=z;simp only[eG,List.take_succ_cons,iB,eD];exact⟨x,s,by rw[gl r];exact Q7 ⟨w.take t.length,qq v t b _ w y,rfl⟩⟩};{cases z}
lemma zi (z:Nat):∀ex m,AA z ex m≤ex
|0,_=>gm 0
|k+1,m=>by simp only[AA];have:=zi z k m;split<;>omega
lemma q5 (z:Nat):∀(l:Nat)(q:Y Nat),z+l=q.length->AA z l (pF (. !=0) q)≤ i6 (q.drop z)
|0,q,_=>go _
|k+1,q,n=>by
  simp only[AA];have y:z+k<q.length:=by omega
  have r:(pF (. !=0) q).testBit (z+k)=(q[z+k]'y !=0):=(by rw[th,gl y,dB _ 0 y]);rw[r];have v:q.drop z=(q.take (z+k)).drop z++q[z+k]'y::q.drop (z+k+1):=(by rw[<- da y,<- List.drop_append_of_le_length (by simp;omega),dt]);have p:=q5 z k (q.take (z+k)) (by simp;omega);have w:∀j<k,(pF (. !=0) (q.take (z+k))).testBit (z+j)=(pF (. !=0) q).testBit (z+j):=by intro j g;rw[th,th,gl (by simp;omega),gl (by omega)];rw[dB _ 0 (by simp;omega),dB _ 0 (by omega),List.getElem_take]
  have x:∀m,(∀j<m,(pF (. !=0) (q.take (z+k))).testBit (z+j)=(pF (. !=0) q).testBit (z+j))->AA z m (pF (. !=0) (q.take (z+k)))=AA z m (pF (. !=0) q):=by
   intro m;induction m with
   |zero=>intro _;rfl
   |succ j i=>intro o;simp only[AA];rw[o j (eU j),i (λt h=>o t (en h))]
  rw[x k w] at p;rw[v,oY,i6];cases s:(q[z+k]'y==0) with|true=>have u:(q[z+k]'y != 0)=false:=(by simp[bne,s]);simp only[u,dR,gI,gJ,fS];omega;|false=>have u:(q[z+k]'y != 0)=true:=(by simp[bne,s]);simp only[u,dR,gI,gJ];omega
lemma BQ {v y x:Nat}{z:Y aI}{q:Y Nat}(t:q∈iB v (z++fm x aI.empty) y):AA z.length x (pF (. !=0) q)≤(if blt x (y-hJ (z.map (jD v))) then x else y-hJ (z.map (jD v))):=by have u:q.length=z.length+x:=(by simpa[e3,dw] using Fb t);have r:AA z.length x (pF (. !=0) q)≤x:=zi z.length x _;have w:=qq v z (fm x aI.empty) y q t;have o:hJ (z.map (jD v))≤ i6 (q.take z.length):=pE v z y _ w;have n:AA z.length x (pF (. !=0) q)≤ i6 (q.drop z.length):=q5 z.length x q u.symm;have p:i6 q≤y:=wW v _ y q t;have s:i6 (q.take z.length)+i6 (q.drop z.length)=i6 q:=(by rw[<- oY,dt]);split;{exact r};{omega}
def AX (y:aO)(v:Nat)(x:G)(z:Y (Nat×G)):Bool:=match y with|[]=>true|_=>y.all λ(a,b)=>if beq a v then match fC b z with|none=>true|some pb=>beq (pb.n&&&x.n) pb.n&&beq (pb.c&&&x.c) pb.c else if beq b v then match fC a z with|none=>true|some pa=>beq (x.n&&&pa.n) x.n&&beq (x.c&&&pa.c) x.c else true
def ZChF:Y Nat:=[18,23,32,16,10,30]
lemma DC:ZChF.all (λp=>ag.qF.contains p)=true:=by decide +kernel
def iX (z b0 b1:Nat):Y (Nat×Nat)->Y (Nat×Nat)
|[]=>[]
|(a,b)::t=>
  (match beq (land b0 1) 0 with|true=>a|false=>lor a z,
   match beq (land b1 1) 0 with|true=>b|false=>lor b z) ::
  iX z (shiftRight b0 1) (shiftRight b1 1) t
lemma nC (z b0 b1 a b:Nat)(t:Y (Nat×Nat)):iX z b0 b1 ((a,b)::t)=(if b0.testBit 0 then a|||z else a,if b1.testBit 0 then b|||z else b)::iX z (b0>>>1) (b1>>>1) t:=by
 conv_lhs=>unfold iX
 rw[show (1:Nat)=shiftLeft 1 0 from rfl,G4.ad.u,G4.ad.u];cases b0.testBit 0<;>cases b1.testBit 0<;>rfl
lemma nq (y b0 b1:Nat)(z:Y (Nat×Nat)):(iX y b0 b1 z).length=z.length:=by induction z generalizing b0 b1 with|nil=>rfl;|cons h t x=>simp[iX,x]
lemma sL (x b0 b1:Nat)(z:Y (Nat×Nat))(j:Nat)(y:j<z.length):(iX x b0 b1 z)[j]'(by rw[nq];exact y)=(if b0.testBit j then (z[j]'y).1|||x else (z[j]'y).1,if b1.testBit j then (z[j]'y).2|||x else (z[j]'y).2):=by induction z generalizing b0 b1 j with|nil=>cases y;|cons h t w=>{rcases h with⟨a,b⟩;cases j with|zero=>simp only[nC,di];|succ j=>simp only[nC,List.getElem_cons_succ];rw[w (b0>>>1) (b1>>>1) j (df y)];simp only[dg,fQ 1 j]}
inductive aK where
|leaf (W:Nat)(xs:Y G)
|node (W:Nat)(bit:Nat)(t1 t0:aK)
def oh:aK->Nat
| .leaf u _=>u
| .node u _ _ _=>u
def FG:Y G->Bool
|_::_::_::_::_::_=>false
|_=>true
def ks (w:Nat):Y G->Y G->Y G->Y G×Y G
|[],z,y=>(z,y)
|x::v,z,y=>match beq (land x.D w) 0 with|true=>ks w v z (x::y)|false=>ks w v (x::z) y
lemma nR (b:Nat):∀(y w v:Y G)(z:G),(z∈(ks (shiftLeft 1 b) y w v).1<->(z∈y/\z.D.testBit b=true)\/z∈w)/\(z∈(ks (shiftLeft 1 b) y w v).2<->(z∈y/\z.D.testBit b=false)\/z∈v)
|[],w,v,z=>by simp[ks]
|x::y,w,v,z=>by unfold ks;rw[G4.ad.u];cases t:x.D.testBit b;{have u:=nR b y w (x::v) z;simp only[fo];constructor;{rw[u.1];simp only[fA];constructor;{rintro (⟨h1,h2⟩|h);exact E ⟨L h1,h2⟩;exact L h};{rintro (⟨rfl|h1,h2⟩|h);rw[t] at h2;cases h2;exact E ⟨h1,h2⟩;exact L h}};{rw[u.2];simp only[fA];constructor;{rintro (⟨h1,h2⟩|rfl|h);exact E ⟨L h1,h2⟩;exact E ⟨E rfl,t⟩;exact L h};{rintro (⟨rfl|h1,h2⟩|h);exact L (E rfl);exact E ⟨h1,h2⟩;exact L (L h)}}};{have u:=nR b y (x::w) v z;simp only[fD];constructor;{rw[u.1];simp only[fA];constructor;{rintro (⟨h1,h2⟩|rfl|h);exact E ⟨L h1,h2⟩;exact E ⟨E rfl,t⟩;exact L h};{rintro (⟨rfl|h1,h2⟩|h);exact L (E rfl);exact E ⟨h1,h2⟩;exact L (L h)}};{rw[u.2];simp only[fA];constructor;{rintro (⟨h1,h2⟩|h);exact E ⟨L h1,h2⟩;exact L h};{rintro (⟨rfl|h1,h2⟩|h);rw[t] at h2;cases h2;exact E ⟨h1,h2⟩;exact L h}}}
def iy:Nat->Y G->aK
|_,[]=>.leaf 0 []
|0,z=>.leaf (A7 z) z
|b+1,z=>match FG z with|true=>.leaf (A7 z) z|false=>let p:=ks (shiftLeft 1 b) z [] [];match p.1 with|[]=>iy b z|_::_=>match p.2 with|[]=>iy b z|_::_=>let y:=iy b p.1;let x:=iy b p.2;.node (lor (oh y) (oh x)) b y x
def kC (z:Nat)(f:G->Bool):aK->Bool
| .leaf u w=>match beq (land u z) z with|false=>true|true=>w.all λx=>match beq (land x.D z) z with|false=>true|true=>f x
| .node u b y v=>match beq (land u z) z with|false=>true|true=>match beq (land z (shiftLeft 1 b)) 0 with|false=>kC z f y|true=>match kC z f y with|false=>false|true=>kC z f v
lemma mn:∀(k:Nat)(y:Y G)(z:G),z∈y->∀j,z.D.testBit j=true->(oh (iy k y)).testBit j=true
|_,[],_,h,_,_=>by cases h
|0,x::y,z,h,j,w=>by simp only[iy,oh,A7,Bh,f3];exact L (wB ⟨z,h,w⟩)
|b+1,x::y,z,h,j,w=>by unfold iy;dsimp only;cases FG (x::y);{cases r:(ks (shiftLeft 1 b) (x::y) [] []).1 with|nil=>exact mn b (x::y) z h j w;|cons o t=>{cases s:(ks (shiftLeft 1 b) (x::y) [] []).2 with|nil=>exact mn b (x::y) z h j w;|cons p u=>{change (oh (iy b (o::t))|||oh (iy b (p::u))).testBit j=true;rw[fj,f3];have q:=nR b (x::y) [] [] z;cases v:z.D.testBit b with|true=>left;exact mn b _ z (r▸q.1.mpr (E ⟨h,v⟩)) j w;|false=>right;exact mn b _ z (s▸q.2.mpr (E ⟨h,v⟩)) j w}}};{simp only[oh,A7,Bh,f3];exact L (wB ⟨z,h,w⟩)}
lemma sS {r z u:Nat}(y:(r&&&z)=z)(x:∀j,r.testBit j=true->u.testBit j=true):(u&&&z)=z:=by apply dy;intro j;rw[f0];cases v:z.testBit j with|false=>simp;|true=>have w:r.testBit j=true:=(by have:=gK (·.testBit j) y;rw[f0,v,fG] at this;exact this);rw[x j w];rfl
lemma jk {z:Nat}{f:G->Bool}:∀(k:Nat)(s:Y G),kC z f (iy k s)=true->∀v∈s,(v.D&&&z)=z->f v=true
|_,[],_,_,u,_=>by cases u
|0,x::s,w,v,u,y=>by
  unfold iy kC at w
  have g:(A7 (x::s)&&&z)=z:=sS y (λj i=>by
   simp only[A7,Bh,f3];exact L (wB ⟨v,u,i⟩))
  change (match beq (A7 (x::s)&&&z) z with|false=>true|true=>_)=true at w;rw[Q3 g] at w;dsimp only at w;have l:=uL w v u;change (match beq (v.D&&&z) z with|false=>true|true=>f v)=true at l;rw[Q3 y] at l;exact l
|b+1,x::s,w,v,u,y=>by
  unfold iy at w;dsimp only at w;cases Z:FG (x::s)<;>rw[Z] at w
  . cases o:(ks (shiftLeft 1 b) (x::s) [] []).1 with
    |nil=>rw[o] at w;exact jk b (x::s) w v u y
    |cons h r=>
     rw[o] at w
     cases p:(ks (shiftLeft 1 b) (x::s) [] []).2 with
     |nil=>rw[p] at w;exact jk b (x::s) w v u y
     |cons c q=>
      rw[p] at w;unfold kC at w;have Q:=nR b (x::s) [] [] v;have m:v.D.testBit b=true->v∈h::r:=λV=>o▸Q.1.mpr (E ⟨u,V⟩);have e:v.D.testBit b=false->v∈c::q:=λV=>p▸Q.2.mpr (E ⟨u,V⟩)
      have g:((oh (iy b (h::r))|||oh (iy b (c::q)))&&&z)=z:=
       sS y (λj i=>by
        rw[fj,f3]
        cases t:v.D.testBit b with
        |true=>left;exact mn b _ v (m t) j i
        |false=>right;exact mn b _ v (e t) j i)
      change (match beq ((oh (iy b (h::r))|||oh (iy b (c::q)))&&&z) z with|false=>true|true=>_)=true at w;rw[Q3 g] at w;dsimp only at w;rw[G4.ad.u] at w
      cases n:z.testBit b with
      |true=>rw[n] at w;have t:v.D.testBit b=true:=(by have:=gK (·.testBit b) y;rw[f0,n,fG] at this;exact this);exact jk b _ w v (m t) y
      |false=>
       rw[n] at w;have d:kC z f (iy b (h::r))=true/\kC z f (iy b (c::q))=true:=by cases a:kC z f (iy b (h::r))<;>rw[a] at w;{cases w};{exact⟨rfl,w⟩}
       cases t:v.D.testBit b with|true=>exact jk b _ d.1 v (m t) y;|false=>exact jk b _ d.2 v (e t) y
  . unfold kC at w
    have g:(A7 (x::s)&&&z)=z:=sS y (λj i=>by
     simp only[A7,Bh,f3];exact L (wB ⟨v,u,i⟩))
    change (match beq (A7 (x::s)&&&z) z with|false=>true|true=>_)=true at w;rw[Q3 g] at w;dsimp only at w;have l:=uL w v u;change (match beq (v.D&&&z) z with|false=>true|true=>f v)=true at l;rw[Q3 y] at l;exact l
def ZChFM:Y Nat:=[262144,8388608,4294967296,65536,1024,1073741824]
lemma yK:ZChFM=ZChF.map (shiftLeft 1):=rfl
inductive aL where
|empty
|last (v wv:Nat)(zms:Y (Nat × Bool)) (tL:aK)
|step (v wv:Nat)(dom:Y G)(rA rP:Nat)(rPlt:Bool)(remOpt:Ga (Y (Nat × Nat))) (next:aL)
def kL (R:Nat)(z:Y G):aK:=if ble z.length 24 then .leaf (A7 z) z else iy R z
lemma ul (R:Nat)(v:Y G){z:Nat}{f:G->Bool}(h:kC z f (kL R v)=true)(w:G)(x:w∈v)(y:(w.D&&&z)=z):f w=true:=by
 unfold kL at h;split at h
 . unfold kC at h;have t:(A7 v&&&z)=z:=sS y λj s=>by rw[A7,Bh,f3];exact L (wB ⟨w,x,s⟩)
   change (match beq (A7 v&&&z) z with|false=>true|true=>_)=true at h;rw[Q3 t] at h;dsimp only at h;have u:=uL h w x;change (match beq (w.D&&&z) z with|false=>true|true=>f w)=true at u;rw[Q3 y] at u;exact u
 . exact jk R v h w x y
def hU (cw:Y Nat)(R ex:Nat)(mps:Y Nat):Y (Nat×Y G)->aL×Nat×Nat
|[]=>(.empty,0,0)
|[(v,d)]=>let k:=cw.getD v 0;let s:=ZChFM.map λu=>(u, !beq (land k u) 0);let t:=kL R d;(.last v k s t,oh t,mps.getD v 0)
|[(o,l),(p,m)]=>let q:=cw.getD o 0;let y:=cw.getD p 0;let x:=ZChFM.map λu=>(u, !beq (land y u) 0);let i:=kL R m;let j:=oh i;let n:=mps.getD p 0;let z:=if ble l.length 2 then none else some (iX y (xl m) (xk m) (fm R (0,0)));(.step o q l j n (blt n ex) z (.last p y x i),lor (A7 l) j,add (mps.getD o 0) n)
|(v,d)::h::w=>let r:=hU cw R ex mps (h::w);(.step v (cw.getD v 0) d r.2.1 r.2.2 (blt r.2.2 ex) none r.1,lor (A7 d) r.2.1,add (mps.getD v 0) r.2.2)
lemma yP (R:Nat)(y:Y G)(z:G)(h:z∈y)(j:Nat)(x:z.D.testBit j=true):(oh (kL R y)).testBit j=true:=by unfold kL;split;{simp only[oh,A7,Bh,f3];exact L (wB ⟨z,h,x⟩)};{exact mn R y z h j x}
lemma DP (y:Y (Nat×G))(z j:Nat):(y.foldl (λx p=>x|||p.2.D) z).testBit j=(z.testBit j||y.any (λp=>p.2.D.testBit j)):=by induction y generalizing z with|nil=>simp;|cons p w v=>simp only[f9,v,fj,fH,fJ]
lemma D6 {cw:Y Nat}{R ex:Nat}{mps:Y Nat}{l:Y (Nat×G)}{w:Y (Nat×Y G)}(n:fP (λp d=>p.1=d.1/\p.2∈d.2) l w){p:Nat×G}(o:p∈l)(j:Nat)(y:p.2.D.testBit j=true):(hU cw R ex mps w).2.1.testBit j=true:=by induction n with|nil=>cases o;|@cons x d e f i q k=>{rcases d with⟨v,z⟩;have r:x.2∈z:=i.2;cases f with|nil=>{cases q;rcases tR o with rfl|h;{exact yP R z p.2 r j y};{cases h}}|cons m s=>{have u:(hU cw R ex mps ((v,z)::m::s)).2.1=A7 z|||(hU cw R ex mps (m::s)).2.1:=(by cases s with|nil=>rcases m with⟨c,b⟩;rfl;|cons a g=>rfl);rw[u,fj,f3];rcases tR o with rfl|t;{left;simp only[A7,Bh,f3];exact L (wB ⟨p.2,r,y⟩)};{right;exact k t}}}
lemma D5 {cw:Y Nat}{R lo ex:Nat}{mps:Y Nat}{t:Y (Nat×G)}{y:Y (Nat×Y G)}(u:∀p∈t,AA lo ex p.2.D≤mps.getD p.1 0)(s:fP (λp d=>p.1=d.1/\p.2∈d.2) t y):∀z,AY lo ex z≤AY lo ex (t.foldl (λa p=>a|||p.2.D) z)+(hU cw R ex mps y).2.2:=by induction s with|nil=>intro z;exact gm _;|@cons x d g o k m l=>intro z;rcases d with⟨v,n⟩;have b:=DN lo ex z x.2.D;have c:AA lo ex x.2.D≤mps.getD v 0:=(by have:=u x dQ;rwa[k.1] at this);have e:=l (λq j=>u q (dz _ j)) (z|||x.2.D);have w:(hU cw R ex mps ((v,n)::o)).2.2=mps.getD v 0+(hU cw R ex mps o).2.2:=(by cases o with|nil=>simp[hU];|cons h r=>{cases r with|nil=>rcases h with⟨f,Z⟩;rfl;|cons V i=>rfl});rw[f9,w];omega
def q6 (u x b0 b1:Nat)(z:Bool)(m:Nat):Y (Nat×Nat)->Bool
|[]=>beq m 0
|(v,w)::s=>
  let y:=match beq (land v u) 0 with
   |false=>
    match beq (land b0 1) 0 with|true=>land m v|false=>land m (lor v x)
   |true=>
    match z with
    |false=>m
    |true=>
     match beq (land b0 1) 0 with|true=>m|false=>land m (lor v x)
  match beq y 0 with
  |true=>true
  |false=>
   let t:=match beq (land w u) 0 with
    |false=>
     match beq (land b1 1) 0 with|true=>land y w|false=>land y (lor w x)
    |true=>
     match z with
     |false=>y
     |true=>
      match beq (land b1 1) 0 with|true=>y|false=>land y (lor w x)
   match beq t 0 with|true=>true|false=>q6 u x (shiftRight b0 1) (shiftRight b1 1) z t s
lemma wK (p z:Nat):∀(b0 b1 m:Nat)(t:Y (Nat×Nat)),q6 (shiftLeft 1 p) z b0 b1 (!beq (land z (shiftLeft 1 p)) 0) m t=ag.rT p m (iX z b0 b1 t)
|_,_,m,[]=>by unfold q6 iX ag.rT;apply uS;simp[Nat.beq_eq]
|b0,b1,m,(s,w)::e=>by
  have r:(!beq (land z (shiftLeft 1 p)) 0)=z.testBit p:=by rw[G4.ad.u,Bool.not_not]
  have y:∀(x v k:Nat),
   (match beq (land x (shiftLeft 1 p)) 0 with|false=>(match beq (land v 1) 0 with|true=>land k x|false=>land k (lor x z))|true=>(match (!beq (land z (shiftLeft 1 p)) 0) with|false=>k|true=>match beq (land v 1) 0 with|true=>k|false=>land k (lor x z)))=
   ag.rh k (if v.testBit 0 then x|||z else x) ((if v.testBit 0 then x|||z else x).testBit p):=by
   intro x v k;have o:beq (land v 1) 0= !v.testBit 0:=G4.ad.u v 0;rw[r,G4.ad.u,o];unfold ag.rh;cases l:x.testBit p<;>cases d:v.testBit 0<;>cases j:z.testBit p<;>simp[Nat.testBit_or,l,j]
  rw[nC];conv_lhs=>unfold q6;dsimp only
  conv_rhs=>{unfold ag.rT;dsimp only}
  rw[y s b0 m];generalize g:ag.rh m (if b0.testBit 0 then s|||z else s) ((if b0.testBit 0 then s|||z else s).testBit p)=m1;cases n:beq m1 0
  . dsimp only;rw[y w b1 m1];generalize i:ag.rh m1 (if b1.testBit 0 then w|||z else w) ((if b1.testBit 0 then w|||z else w).testBit p)=m2;rw[wK p z (shiftRight b0 1) (shiftRight b1 1) m2 e];cases u:beq m2 0
    . have q:(m2==0)=false:=dJ.mpr λh=>by rw[h] at u;cases u
      rw[q];rfl
    . rw[Q0 u];rfl
  . rw[Q0 n];have f:ag.rh 0 (if b1.testBit 0 then w|||z else w) ((if b1.testBit 0 then w|||z else w).testBit p)=0:=(by unfold ag.rh;split<;>simp);rw[f];rfl
def o6 (z m:Nat):Y (Nat×Nat)->Y (Nat×Nat)->Bool
|[],_=>!beq m 0
|_,[]=>!beq m 0
|(w,x)::r,(u,v)::s=>
  let y:=match beq (land w z) 0 with
   |false=>land m w
   |true=>match beq (land u z) 0 with|true=>m|false=>land m (lor w u)
  match beq y 0 with
  |true=>false
  |false=>
   let t:=match beq (land x z) 0 with
    |false=>land y x
    |true=>match beq (land v z) 0 with|true=>y|false=>land y (lor x v)
   match beq t 0 with|true=>false|false=>o6 z t r s
def vj (y z:Y (Nat×Nat)):Bool:=ZChFM.any λx=>o6 x ag.nT y z
lemma qK (a b k:Nat):(land a b).testBit k=(a.testBit k&&b.testBit k):=f0 a b k
lemma q7 (a b k:Nat):(lor a b).testBit k=(a.testBit k||b.testBit k):=fj a b k
def kb (z x r m:Nat):Nat:=match beq (land x z) 0 with|false=>land m x|true=>match beq (land r z) 0 with|true=>m|false=>land m (lor x r)
lemma tu (p x r s m q:Nat)(v:s=x\/s=lor x r)(y:∀k,m.testBit k=true->q.testBit k=true):∀k,(kb (shiftLeft 1 p) x r m).testBit k=true->(ag.rh q s (s.testBit p)).testBit k=true:=by intro k z;unfold kb at z;unfold ag.rh;rw[G4.ad.u,G4.ad.u] at z;rcases v with v|v;{rw[v];cases u:x.testBit p<;>rw[u] at z<;>simp only[fo,fD] at z;{simp only[dR,gI];cases t:r.testBit p<;>rw[t] at z<;>simp only[fo,fD] at z;{exact y k z};{rw[qK,eA] at z;exact y k z.1}};{rw[qK,eA] at z;simp only[gJ,f0,eA];exact⟨y k z.1,z.2⟩}};{rw[v];cases u:x.testBit p<;>rw[u] at z<;>simp only[fo,fD] at z;{cases t:r.testBit p<;>rw[t] at z<;>simp only[fo,fD] at z;{have w:(lor x r).testBit p=false:=(by rw[q7,u,t];rfl);rw[w];simp only[dR,gI];exact y k z};{have w:(lor x r).testBit p=true:=(by rw[q7,u,t];rfl);rw[w];rw[qK,eA] at z;simp only[gJ,f0,eA];exact⟨y k z.1,z.2⟩}};{have w:(lor x r).testBit p=true:=(by rw[q7,u];rfl);rw[w];rw[qK,eA] at z;simp only[gJ,f0,eA];exact⟨y k z.1,by rw[q7,z.2];rfl⟩}}
lemma y5 {u v:Nat}(y:∀k,u.testBit k=true->v.testBit k=true)(z:v=0):u=0:=by apply dy;intro k;simp only[eB];cases x:u.testBit k;{rfl};{have:=y k x;rw[z,eB] at this;cases this}
lemma oq (p:Nat):∀(m h:Nat)(w t y:Y (Nat×Nat)) (x:w.length=y.length) (s:t.length=y.length),(∀j (u:j<y.length),((y[j]'u).1=(w[j]'(by omega)).1\/(y[j]'u).1=lor (w[j]'(by omega)).1 (t[j]'(by omega)).1)/\((y[j]'u).2=(w[j]'(by omega)).2\/(y[j]'u).2=lor (w[j]'(by omega)).2 (t[j]'(by omega)).2))->(∀k,m.testBit k=true->h.testBit k=true)->ag.rT p h y=true->o6 (shiftLeft 1 p) m w t=false
|m,h,[],_,[],_,_,_,v,z=>by unfold o6;unfold ag.rT at z;have hz:=y5 v (gE.mp z);rw[hz];rfl
|_,_,[],_,_::_,x,_,_,_,_=>by simp at x
|_,_,_::_,_,[],x,_,_,_,_=>by simp at x
|_,_,_::_,[],_::_,_,s,_,_,_=>by simp at s
|m,h,(g,Z)::l,(i,a)::f,(fa,N)::o,x,s,r,v,z=>by
  have Q:=r 0 (eR _);simp only[di] at Q;have b:l.length=o.length:=(by simp at x;omega);have c:f.length=o.length:=(by simp at s;omega);have n:∀j (u:j<o.length),((o[j]'u).1=(l[j]'(by omega)).1\/(o[j]'u).1=lor (l[j]'(by omega)).1 (f[j]'(by omega)).1)/\ ((o[j]'u).2=(l[j]'(by omega)).2\/(o[j]'u).2=lor (l[j]'(by omega)).2 (f[j]'(by omega)).2):=λj u=>by simpa using r (j+1) (eS u)
  unfold ag.rT at z;dsimp only at z;have V:=tu p g i fa m h Q.1 v;have e:=tu p Z a N _ _ Q.2 V;unfold o6;change (match beq (kb (shiftLeft 1 p) g i m) 0 with|true=>false|false=>match beq (kb (shiftLeft 1 p) Z a (kb (shiftLeft 1 p) g i m)) 0 with|true=>false|false=>o6 (shiftLeft 1 p) (kb (shiftLeft 1 p) Z a (kb (shiftLeft 1 p) g i m)) l f)=false;cases zs:beq (kb (shiftLeft 1 p) g i m) 0;{dsimp only;cases d:beq (kb (shiftLeft 1 p) Z a (kb (shiftLeft 1 p) g i m)) 0;{dsimp only;cases q:(ag.rh (ag.rh h fa (fa.testBit p)) N (N.testBit p)==0);{rw[q] at z;simp only[dR,gI] at z;exact oq p _ _ l f o b c n e z};{rw[y5 e (gE.mp q)] at d;cases d}};{rfl}};{rfl}
lemma uR {y x z:Y (Nat×Nat)}(r:y.length=z.length)(s:x.length=z.length)(v:∀j (u:j<z.length),((z[j]'u).1=(y[j]'(by omega)).1\/(z[j]'u).1=lor (y[j]'(by omega)).1 (x[j]'(by omega)).1)/\((z[j]'u).2=(y[j]'(by omega)).2\/(z[j]'u).2=lor (y[j]'(by omega)).2 (x[j]'(by omega)).2))(w:ZChF.all (λp=>ag.rT p ag.nT z)=true):vj y x=false:=by unfold vj;rw[yK,List.any_eq_false];intro o t;obtain⟨p,q,rfl⟩:=wA t;exact e6.mp (oq p ag.nT ag.nT y x z r s v (λ_ h=>h) (uL w p q))
def jA (b0 b1 j:Nat):Nat:=(if b0.testBit j then 1 else 0)+(if b1.testBit j then 2 else 0)
def lZ:Y Nat->Y Nat->Bool
|[],_=>true
|_::_,[]=>false
|a::as,b::z=>if a==b then lZ as z else blt a b
lemma wQ:∀xs ys:Y Nat,lZ xs ys=true\/lZ ys xs=true
|[],_=>E rfl
|_::_,[]=>L rfl
|a::as,b::x=>by by_cases h:a=b;{subst h;simp only[lZ,eQ,gJ];exact wQ as x};{have y:(a==b)=false:=dJ.mpr h;have z:(b==a)=false:=dJ.mpr (Ne.symm h);simp only[lZ,y,z,dR,gI,gD];omega}
lemma wP:∀xs ys zs:Y Nat,lZ xs ys=true->lZ ys zs=true->lZ xs zs=true
|[],_,_,_,_=>rfl
|_::_,[],_,h,_=>by cases h
|_::_,_::_,[],_,h=>by cases h
|a::as,b::q,c::r,t,x=>by simp only[lZ] at t x ⊢;by_cases u:a=b;{subst u;simp only[eQ,gJ] at t;by_cases z:a=c;{subst z;simp only[eQ,gJ] at x ⊢;exact wP as q r t x};{have s:(a==c)=false:=dJ.mpr z;simp only[s,dR,gI] at x ⊢;exact x}};{have y:(a==b)=false:=dJ.mpr u;simp only[y,dR,gI,gD] at t;by_cases z:b=c;{subst z;simp only[y,dR,gI,gD];exact t};{have v:(b==c)=false:=dJ.mpr z;simp only[v,dR,gI,gD] at x;have w:(a==c)=false:=dJ.mpr (by omega);simp only[w,dR,gI,gD];omega}}
def kD (lo b0 b1:Nat):Nat->Nat->Ga Nat
|0,z=>some z
|k+1,z=>
  let u:=shiftLeft 1 k
  match beq (land z u) 0 with
  |true=>kD lo b0 b1 k z
  |false=>
   let y:=shiftLeft 1 (add lo k);let v:=mul 2 y
   let w:=add (match beq (land b0 y) 0 with|true=>0|false=>1)
    (match beq (land b1 y) 0 with|true=>0|false=>2)
   let x:=add (match beq (land b0 v) 0 with|true=>0|false=>1)
    (match beq (land b1 v) 0 with|true=>0|false=>2)
   match blt x w with
   |true=>none
   |false=>
    match blt w x with|true=>kD lo b0 b1 k (xor z u)|false=>kD lo b0 b1 k z
lemma x1 (z b0 b1 k y:Nat):kD z b0 b1 (k+1) y=if y.testBit k then let t:=jA b0 b1 (z+k);let u:=jA b0 b1 (z+k+1)
 if blt u t then none
 else if blt t u then kD z b0 b1 k (y^^^(1<<<k))
 else kD z b0 b1 k y
 else kD z b0 b1 k y:=by
 conv_lhs=>{unfold kD;dsimp only}
 have x:mul 2 (shiftLeft 1 (add z k))=shiftLeft 1 (z+k+1):=(by change 2*(1<<<(z+k))=1<<<(z+k+1);rw[eK,eK,gq,gq,fZ,Nat.mul_comm]);rw[x,G4.ad.u,G4.ad.u,G4.ad.u,G4.ad.u,G4.ad.u]
 have v:add (match !b0.testBit (add z k) with|true=>0|false=>1)
  (match !b1.testBit (add z k) with|true=>0|false=>2)=jA b0 b1 (z+k):=by
  unfold jA;cases b0.testBit (z+k)<;>cases b1.testBit (z+k)<;>rfl
 have w:add (match !b0.testBit (z+k+1) with|true=>0|false=>1)
  (match !b1.testBit (z+k+1) with|true=>0|false=>2)=jA b0 b1 (z+k+1):=by
  unfold jA;cases b0.testBit (z+k+1)<;>cases b1.testBit (z+k+1)<;>rfl
 rw[v,w];cases y.testBit k;{rfl};{dsimp only;cases blt (jA b0 b1 (z+k+1)) (jA b0 b1 (z+k));{dsimp only;cases blt (jA b0 b1 (z+k)) (jA b0 b1 (z+k+1))<;>rfl};{rfl}}
lemma zG {lo b0 b1:Nat}{xs:Y (Nat×G)}:∀m y,(∀k<m,y.testBit k=true->lZ (jA b0 b1 (lo+k)::xs.map λp=>jA p.2.n p.2.c (lo+k)) (jA b0 b1 (lo+k+1)::xs.map λp=>jA p.2.n p.2.c (lo+k+1))=true)->∃z,kD lo b0 b1 m y=some z/\(∀k<m,z.testBit k=true->lZ (xs.map λp=>jA p.2.n p.2.c (lo+k)) (xs.map λp=>jA p.2.n p.2.c (lo+k+1))=true)/\(∀k,m≤k->z.testBit k=y.testBit k):=by
 intro m;induction m with
 |zero=>intro y _;exact⟨y,rfl,(λ_ h=>by cases h),(λ_ _=>rfl)⟩
 |succ m a=>
  intro y u;rw[x1];dsimp only
  cases o:y.testBit m with
  |false=>obtain⟨z,i,d,v⟩:=a y (λk q=>u k (en q));refine⟨z,i,λk q x=>?_,λk q=>v k (by omega)⟩;by_cases s:k<m;{exact d k s x};{have r:k=m:=(by omega);subst r;rw[v k (gm _),o] at x;cases x}
  |true=>
   have n:=u m (eU m) o;simp only[lZ] at n;by_cases Z:jA b0 b1 (lo+m+1)<jA b0 b1 (lo+m);{exfalso;have t:(jA b0 b1 (lo+m)==jA b0 b1 (lo+m+1))=false:=dJ.mpr (by omega);simp only[t,dR,gI,gD] at n;omega}
   . have c:blt (jA b0 b1 (lo+m+1)) (jA b0 b1 (lo+m))=false:=tP (λQ=>Z (gD.mp Q));simp only[c,dR,gI];by_cases e:jA b0 b1 (lo+m)<jA b0 b1 (lo+m+1)
     . have g:blt (jA b0 b1 (lo+m)) (jA b0 b1 (lo+m+1))=true:=Q1 e;simp only[g,gJ];let w:=y^^^(1<<<m)
       have j:∀k<m,w.testBit k=true->
        lZ (jA b0 b1 (lo+k)::xs.map λp=>jA p.2.n p.2.c (lo+k))
         (jA b0 b1 (lo+k+1)::xs.map λp=>jA p.2.n p.2.c (lo+k+1))=true:=by
        intro k q b;have t:m≠k:=by omega
        have l:w.testBit k=y.testBit k:=(by simp only[w,f7,B0,decide_eq_false t,Bool.bne_false]);rw[l] at b;exact u k (en q) b
       obtain⟨z,i,d,v⟩:=a w j;refine⟨z,i,λk q x=>?_,λk q=>?_⟩;{by_cases s:k<m;{exact d k s x};{have r:k=m:=(by omega);subst r;rw[v k (gm _)] at x;simp only[w,f7,B0,decide_true,o,bne_self_eq_false] at x;cases x}};{rw[v k (by omega)];have t:m≠k:=(by omega);simp only[w,f7,B0,decide_eq_false t,Bool.bne_false]}
     . have f:blt (jA b0 b1 (lo+m)) (jA b0 b1 (lo+m+1))=false:=tP (λQ=>e (gD.mp Q));simp only[f,dR,gI];have V:jA b0 b1 (lo+m)=jA b0 b1 (lo+m+1):=(by omega);simp only[V,eQ,gJ] at n;obtain⟨z,i,d,v⟩:=a y (λk q=>u k (en q));refine⟨z,i,λk q x=>?_,λk q=>v k (by omega)⟩;by_cases s:k<m;{exact d k s x};{have r:k=m:=(by omega);subst r;exact n}
lemma CG {y z r:Nat}(h:((z|||r)&&&y)=y):(r&&&(y^^^(z&&&y)))=(y^^^(z&&&y)):=by apply dy;intro j;rw[f0,f7,f0];have x:=gK (·.testBit j) h;rw[f0,fj] at x;cases v:y.testBit j<;>cases u:z.testBit j<;>cases w:r.testBit j<;>simp_all
def DQ (w:Bool)(u:aO)(j:Bool)(fM lo ex Dv:Nat)(n:Y (Nat×G)->Y (Nat×Nat)->Bool):aL->Y (Nat×G)->Y (Nat×Nat)->Nat->Nat->Nat->Nat->Bool
| .empty,past,cur,cov,_,_,_=>match beq (land cov fM) fM with|false=>true|true=>match ZChFM.all (λh=>ag.wJ h ag.nT cur) with|false=>true|true=>n past cur
| .last v wv zms tL,past,cur,cov,tb0,tb1,eqm=>
  let k:=xor fM (land cov fM);let m:=beq eqm 0
  kC k (λz=>
   match (match w with|false=>true|true=>AX u v z past) with
   |false=>true
   |true=>
    let o:=match j with
     |false=>true
     |true=>match z.K with|false=>true|true=>BG (land tb0 z.n) (land tb1 z.c)
    match o with
    |false=>true
    |true=>
     match (match m with|true=>some 0|false=>kD lo z.n z.c Dv eqm) with
     |none=>true
     |some _=>
      match zms.all (λi=>q6 i.1 wv z.n z.c i.2 ag.nT cur) with
      |false=>true
      |true=>n ((v,z)::past) (iX wv z.n z.c cur)) tL
| .step v wv dom rA rP rPlt remOpt next,past,cur,cov,tb0,tb1,eqm=>let m:=beq eqm 0;dom.all λz=>match (match w with|false=>true|true=>AX u v z past) with|false=>true|true=>let x:=lor cov z.D;match beq (land (lor x rA) fM) fM with|false=>true|true=>let t:=match rPlt with|false=>false|true=>blt rP (AY lo ex x);match t with|true=>true|false=>let y:=match j with|false=>false|true=>z.K;let r:=match y with|false=>tb0|true=>land tb0 z.n;let s:=match y with|false=>tb1|true=>land tb1 z.c;match (match y with|false=>true|true=>BG r s) with|false=>true|true=>match (match m with|true=>some 0|false=>kD lo z.n z.c Dv eqm) with|none=>true|some l=>let q:=iX wv z.n z.c cur;let p:=match remOpt with|none=>false|some rem=>vj q rem;match p with|true=>true|false=>DQ w u j fM lo ex Dv n next ((v,z)::past) q x r s l
lemma vD {n R k:Nat}{z:Y G}(x:z.length=n)(y:k<n):(z.map (C R)).getD k []=C R (z[k]'(x▸y)):=by rw[dB _ _ (by simp[x,y]),eE]
lemma A8 {n R v:Nat}{y:Y G}(x:y.length=n)(u:∀ci∈y,(C R ci).length=R)(w:v<n):((y.map (C R)).head?.getD []).length=R:=by cases z:y with|nil=>rw[z] at x;simp at x;omega;|cons c0 t=>simp[u c0 (z▸dQ)]
lemma vN {n u R v:Nat}{w:aO}{l:Y G}{x:G}{y:Y (Nat×G)}(p:l.length=n)(hM:∀k (hk:k<n),l[k]'(p▸hk)=jq n u w k (C R (l[k]'(p▸hk))))(hR:∀ci∈l,(C R ci).length=R)(f:yJ w (l.map (C R))=true)(g:v<n)(d:l[v]'(p▸g)=x)(t:∀q∈y,∃hv:q.1<n,l[q.1]'(p▸hv)=q.2):AX w v x y=true:=by
 unfold AX;cases w with
 |nil=>rfl
 |cons e es=>have j:∀{a b:Nat}{i o:G},(a,b)∈e::es->(∃ha:a<n,l[a]'(p▸ha)=i)->(∃hb:b<n,l[b]'(p▸hb)=o)->(beq (o.n&&&i.n) o.n&&beq (o.c&&&i.c) o.c)=true:=(by intro a b i o m ⟨han,hpa⟩ ⟨hbn,hpb⟩;have z:=uL f (a,b) m;dsimp only at z;rw[vD p han,hpa,vD p hbn,hpb] at z;have Z:=hR i (hpa▸eI (p▸han));have c:=hR o (hpb▸eI (p▸hbn));have r:=hM a han;rw[hpa] at r;have s:=hM b hbn;rw[hpb] at s;rw[eA,gC,gC,gK G.n s,gK G.n r,gK G.c s,gK G.c r,jq,jq];exact⟨De c Z z 0,De c Z z 1⟩);apply wR;rintro⟨a,b⟩ m;dsimp only;by_cases zs:a=v;{subst zs;simp only[fU,gJ];cases zv:fC b y with|none=>rfl;|some o=>exact j m ⟨g,d⟩ (t (b,o) (G3 zv))};{have N:beq a v=false:=tP λh=>zs (Q0 h);simp only[N,dR,gI];by_cases Q:b=v;{subst Q;simp only[fU,gJ];cases zz:fC a y with|none=>rfl;|some i=>exact j m (t (a,i) (G3 zz)) ⟨g,d⟩};{have V:beq b v=false:=tP λh=>Q (Q0 h);simp only[V,dR,gI]}}
lemma wE {n u R B v tb0 tb1:Nat}{w:aO}{g:Y G}{x:G}{o:Y (Nat×G)}(V:g.length=n)(hM:∀k (t:k<n),g[k]'(V▸t)=jq n u w k (C R (g[k]'(V▸t))))(hR:∀ci∈g,(C R ci).length=R)(xa:Di n u w (g.map (C R))=true)(y2:v<n)(xz:g[v]'(V▸y2)=x)(yy:∀q∈o,∃hv:q.1<n,g[q.1]'(V▸hv)=q.2)(yp:∀j<B,(∀q∈((v,x)::o),(decide (0<bM n u)&&q.2.K)=true->q.2.n.testBit j=true)->(if decide (0<bM n u)&&x.K then tb0&&&x.n else tb0).testBit j=true)(yb:∀j<B,(∀q∈((v,x)::o),(decide (0<bM n u)&&q.2.K)=true->q.2.c.testBit j=true)->(if decide (0<bM n u)&&x.K then tb1&&&x.c else tb1).testBit j=true)(xv:∀j<R,(x.n.testBit j=true\/x.c.testBit j=true)->j<B):(if decide (0<bM n u)&&x.K then BG (tb0&&&x.n) (tb1&&&x.c) else true)=true:=by
 have xx:=A8 V hR y2;have mI:∀q∈((v,x)::o),∃k,∃t:k<n,g[k]'(V▸t)=q.2:=by intro q hq;rcases tR hq with rfl|wa;{exact⟨v,y2,xz⟩};{obtain⟨t,s⟩:=yy q wa;exact⟨q.1,t,s⟩}
 by_cases l:(decide (0<bM n u)&&x.K)=true
 . simp only[l,gJ];have w0:decide (0<bM n u)=true:=(vB l).1;have d:=uL xa n (vA (eU n));simp only[f3,e9] at d;have xy:∀q∈((v,x)::o),(decide (0<bM n u)&&q.2.K)=true->∃k,∃t:k<n,g[k]'(V▸t)=q.2/\k∈Br n u w (g.map (C R)) n:=(by intro q ys x0;obtain⟨k,t,s⟩:=mI q ys;have xs:=hM k t;rw[s] at xs;have h:=(vB x0).2;rw[gK G.K xs,jq] at h;dsimp only at h;rw[eA,gF] at h;refine⟨k,t,s,?_⟩;simp only[Br,f4,fk,eA];refine⟨t,?_,by simp[zD,w0]⟩;rw[vD V t,s];simp[h.1,h.2]);have wb:(Br n u w (g.map (C R)) n).isEmpty=false:=(by obtain⟨k,_,_,yz⟩:=xy (v,x) dQ l;exact List.isEmpty_eq_false_iff_exists_mem.mpr ⟨k,yz⟩);rcases d with y1|⟨i,a,j,b,c,hi,hj⟩;{rw[wb] at y1;cases y1}
   . have zz:i.val<R:=Nat.lt_of_lt_of_eq i.isLt xx;have zv:j.val<R:=Nat.lt_of_lt_of_eq j.isLt xx
     have m:∀(e:Bool) r (hr:r<R),
      Bt (Br n u w (g.map (C R)) n) (g.map (C R)) r e=true->
      (if e then tb1&&&x.c else tb0&&&x.n).testBit r=true:=by
      intro e r hr hp
      have Q:∀(f:G->Nat)(p:Nat->Bool)(xp:∀k (t:k<n),f (jq n u w k (C R (g[k]'(V▸t))))=pF p (C R (g[k]'(V▸t))))
       (Z:∀k∈Br n u w (g.map (C R)) n,p (((g.map (C R)).getD k []).getD r 0)=true),
       ∀q∈((v,x)::o),(decide (0<bM n u)&&q.2.K)=true->(f q.2).testBit r=true:=by
       intro f p xp Z q ys x0;obtain⟨k,t,s,yz⟩:=xy q ys x0;have wf:=hR q.2 (s▸eI (V▸t));rw[<- s,gK f (hM k t),xp k t,s,th,gl (by omega)]
       have:=Z k yz;rwa[vD V t,s] at this
      cases e;{have zs:=Q G.n (λx=>x.testBit 0) (λ_ _=>rfl) (uL hp);simpa[l] using yp r (xv r hr (E (zs (v,x) dQ l))) zs};{have N:=Q G.c (λx=>x.testBit 1) (λ_ _=>rfl) (uL hp);simpa[l] using yb r (xv r hr (L (N (v,x) dQ l))) N}
     have y:=m false;have z:=m true;cases a<;>cases b;{exact Ak (eY (c.resolve_right (by decide))) (y i.val zz hi) (y j.val zv hj)};{exact wC (y i.val zz hi) (z j.val zv hj)};{exact wC (y j.val zv hj) (z i.val zz hi)};{exact zC (eY (c.resolve_right (by decide))) (z i.val zz hi) (z j.val zv hj)}
 . simp[l]
lemma FI {m:aM}{n u R lo ex:Nat}{g:aO}{mps:Y Nat}{sd:Y (Nat×G)->Y (Nat×Nat)->Bool}{w:Y G}{aP:Y (Nat×G)}(hn:n=(J m).length)(s2:0<R)(pr:lo+ex=R)(hL:w.length=n)(hP:aP.Perm (zI 0 w))(hM:∀v (hv:v<n),w[v]'(hL▸hv)=jq n u g v (C R (w[v]'(hL▸hv))))(hR:∀ci∈w,(C R ci).length=R)(ux:∀p∈aP,AA lo ex p.2.D≤mps.getD p.1 0)(s1:yJ g (w.map (C R))=true)(us:Eo R (w.map (C R))=true)(sm:Di n u g (w.map (C R))=true)(sx:ag.kH (phys m (w.map (C R)))=true):∀{past tail:Y (Nat×G)}{un:Y (Nat×Y G)}{cur:Y (Nat×Nat)}{i vb va zs:Nat},past.reverse++tail=aP->fP (λp d=>p.1=d.1/\p.2∈d.2) tail un->∀(N:cur.length=R),(∀j (s:j<R) k,(cur[j]'(by omega)).1.testBit k=true<->∃p∈past,p.2.n.testBit j=true/\((jv m).getD p.1 0).testBit k=true)->(∀j (s:j<R) k,(cur[j]'(by omega)).2.testBit k=true<->∃p∈past,p.2.c.testBit j=true/\((jv m).getD p.1 0).testBit k=true)->(∀p∈past,∀j,p.2.D.testBit j=true->i.testBit j=true)-> (∀j<R,(∀p∈past,(decide (0<bM n u)&&p.2.K)=true->p.2.n.testBit j=true)->vb.testBit j=true)-> (∀j<R,(∀p∈past,(decide (0<bM n u)&&p.2.K)=true->p.2.c.testBit j=true)->va.testBit j=true)-> (∀k<ex-1,zs.testBit k=true-> lZ (tail.map λp=>jA p.2.n p.2.c (lo+k)) (tail.map λp=>jA p.2.n p.2.c (lo+k+1))=true)-> DQ (!g.isEmpty) g (decide (0<bM n u)) ((1<<<R)-1) lo ex (sub ex 1) sd (hU (jv m) R ex mps un).1 past cur i vb va zs=true-> ∃res:Y (Nat×G),res.Perm (zI 0 w)/\sd res (yM (jv m) (w.map (C R)))=true:=by
 have sa:∀p∈aP,∃hv:p.1<n,w[p.1]'(hL▸hv)=p.2:=(by intro ⟨k,c⟩ hm;obtain⟨j,s,hk,hc⟩:=DV (hP.mem_iff.mp hm);have pc:k=j:=(by omega);subst pc;exact⟨hL▸s,hc⟩);have vh:(w.map (C R)).length=(J m).length:=(by simp[hL,hn]);have pl:((w.map (C R)).head?.getD []).length=R:=(by cases rr:w with|nil=>exfalso;have:=uL us 0 (vA s2);simp[rr] at this;|cons c0 cs=>simp[hR c0 (rr▸dQ)]);have xz:(yM (jv m) (w.map (C R))).length=R:=(by unfold yM;simp only[fe,List.length_range];exact pl);have N:(w.map (C R)).length=n:=(by simp[hL]);have vm:(jv m).length=n:=(by simp[jv,hn]);have ua:∀v (z:v<n),(w.map (C R)).getD v []=C R (w[v]'(hL▸z)):=λv z=>by rw[dB _ _ (by simp[hL,z]),eE]
 have yy:∀(yp:Bool) j (s:j<R) k,
  (if yp then ((yM (jv m) (w.map (C R)))[j]'(by omega)).2 else ((yM (jv m) (w.map (C R)))[j]'(by omega)).1).testBit k=true<->
  ∃p∈aP,(if yp then p.2.c else p.2.n).testBit j=true/\((jv m).getD p.1 0).testBit k=true:=by
  intro yp j s k;have h1:∀(v:Nat)(z:v<n),(if yp then (w[v]'(hL▸z)).c else (w[v]'(hL▸z)).n).testBit j=(if yp then (((w.map (C R)).getD v []).getD j 0).testBit 1 else (((w.map (C R)).getD v []).getD j 0).testBit 0):=by intro v z;have r2:=hM v z;rw[ua v z];cases yp;{simp only[dR,gI];rw[gK G.n r2,jq];dsimp only;rw[th,gl (by rw[hR _ (eI (hL▸z))];exact s)]};{simp only[gJ];rw[gK G.c r2,jq];dsimp only;rw[th,gl (by rw[hR _ (eI (hL▸z))];exact s)]}
  cases yp<;>(
   simp only[gJ,dR,gI,yM,eE,dW];rw[F4];constructor
   . rintro⟨v,hv,ph,rl⟩;have z:v<n:=vm▸hv;simp only[AS,zg,N,z,true_and] at ph;have ra:(v,w[v]'(hL▸z))∈aP:=hP.mem_iff.mpr (by simpa using E9 (k:=0) v (hL▸z));refine⟨(v,w[v]'(hL▸z)),ra,?_,by rwa[dB _ _ hv]⟩
     have:=h1 v z;simp only[gJ,dR,gI] at this;rwa[this]
   . rintro⟨⟨v,ci⟩,hm,r,rl⟩;obtain⟨z,t1⟩:=sa (v,ci) hm;have hv:v<(jv m).length:=vm▸z;refine⟨v,hv,?_,by rwa[dB _ _ hv] at rl⟩;simp only[AS,zg,N,z,true_and]
     have:=h1 v z;simp only[gJ,dR,gI,t1] at this;rwa[<- this])
 have v0:∀j (s:j<R) k,((yM (jv m) (w.map (C R)))[j]'(by omega)).1.testBit k=true<->∃p∈aP,p.2.n.testBit j=true/\((jv m).getD p.1 0).testBit k=true:=λj s k=>by simpa using yy false j s k
 have wv:∀j (s:j<R) k,((yM (jv m) (w.map (C R)))[j]'(by omega)).2.testBit k=true<->∃p∈aP,p.2.c.testBit j=true/\((jv m).getD p.1 0).testBit k=true:=λj s k=>by simpa using yy true j s k
 have e:ZChF.all (λp=>ag.rT p ag.nT (yM (jv m) (w.map (C R))))=true:=by have ta:=EY vh sx;unfold ag.EZ at ta;have sz:=(vB ta).2;exact wR λp hp=>uL sz p (dp.mp (uL DC p hp))
 have v1:∀{ps:Y (Nat×G)}{cr:Y (Nat×Nat)},ps.reverse=aP->∀(ty:cr.length=R),
  (∀j (s:j<R) k,(cr[j]'(by omega)).1.testBit k=true<->∃p∈ps,p.2.n.testBit j=true/\((jv m).getD p.1 0).testBit k=true)->
  (∀j (s:j<R) k,(cr[j]'(by omega)).2.testBit k=true<->∃p∈ps,p.2.c.testBit j=true/\((jv m).getD p.1 0).testBit k=true)->
  cr=yM (jv m) (w.map (C R)):=λ{ps cr} hrv ty h1 h2=>by
  apply Qf;. rw[ty,xz]
  . intro j pg px;have zv:j<R:=by rw[<- ty];exact pg
    have ux:∀p,p∈ps<->p∈aP:=λp=>by rw[<- hrv,eH]
    apply gL;{apply dy;intro k;apply uS;rw[h1 j zv k,v0 j zv k];simp only[ux]};{apply dy;intro k;apply uS;rw[h2 j zv k,wv j zv k];simp only[ux]}
 intro past tail un cur i vb va zs hS xy N rv rs tg sq sp rb ok;have yb:∀j<R,∃k ci,(k,ci)∈aP/\ci.D.testBit j=true:=(by intro j s;obtain⟨c,hc,pa⟩:=eC.mp (uL us j (vA s));rw[fO] at hc;obtain⟨ci,t1,rfl⟩:=hc;obtain⟨k,hk,rc⟩:=dP t1;have pt:(C R ci).length=R:=hR ci t1;have p2:ci.D=pF (. !=0) (C R ci):=(by have:=hM k (hL▸hk);rw[rc] at this;exact gK G.D this);exact⟨k,ci,hP.mem_iff.mpr (by simpa[rc] using E9 (k:=0) k hk),by rw[p2,th,gl (by omega)];exact pa⟩)
 induction xy generalizing past cur i vb va zs with
 |nil=>have ys:past.reverse=aP:=(by simpa using hS);have sb:(i&&&((1<<<R)-1))=(1<<<R)-1:=(by apply Dr;intro j s;obtain⟨k,ci,wf,r⟩:=yb j s;exact tg (k,ci) (eH.mp (ys.symm▸wf)) j r);have u3:=v1 ys N rv rs;have tp:ZChFM.all (λpm=>ag.wJ pm ag.nT (yM (jv m) (w.map (C R))))=true:=(by rw[yK,ez];intro pm tt;obtain⟨p,hp,rfl⟩:=wA tt;rw[ag.xX];exact uL e p hp);simp only[hU,DQ] at ok;change (match beq (i&&&((1<<<R)-1)) ((1<<<R)-1) with|false=>true|true=>match ZChFM.all (λpm=>ag.wJ pm ag.nT cur) with|false=>true|true=>sd past cur)=true at ok;rw[Q3 sb,u3,tp] at ok;exact⟨past,(et past).symm.trans (ys▸hP),ok⟩
 | @cons p d xs ds hx xy ih=>
  rcases p with⟨v,x⟩;rcases d with⟨vd,dd⟩;have pu:vd=v:=hx.1.symm;subst vd;have u2:(v,x)∈aP:=(by rw[<- hS];exact dq _ dQ);obtain⟨z,sg⟩:=sa (v,x) u2;have wi:∀q∈past,∃hv:q.1<n,w[q.1]'(hL▸hv)=q.2:=λq Z=>sa q (hS▸dC _ (eH.mpr Z));have ql:AX g v x past=true:=vN hL hM hR s1 z sg wi;have Q:∀q∈((v,x)::past),∀j,q.2.D.testBit j=true->(i|||x.D).testBit j=true:=(by intro q Z j ss;rw[fj,f3];rcases tR Z with rfl|vw;{exact L ss};{exact E (tg q vw j ss)});have zz:((v,x)::past).reverse++xs=aP:=by simp only[ef,e8,dx];exact hS
  have vc:∃xa,(if zs==0 then some 0 else kD lo x.n x.c (ex-1) zs)=some xa/\
   (∀k<ex-1,xa.testBit k=true->
    lZ (xs.map λp=>jA p.2.n p.2.c (lo+k))
     (xs.map λp=>jA p.2.n p.2.c (lo+k+1))=true):=by
   by_cases t0:zs=0;{subst t0;exact⟨0,by simp,λk _ h=>by simp at h⟩}
   . have rg:(zs==0)=false:=dJ.mpr t0
     obtain⟨xa,hs,hl,_⟩:=zG (lo:=lo) (b0:=x.n) (b1:=x.c) (xs:=xs) (ex-1) zs
      (λk hk pe=>by simpa using rb k hk pe)
     exact⟨xa,by simp[rg,hs],hl⟩
  obtain⟨xa,ws,vg⟩:=vc
  have x0:∀{fl:G->Bool}{fd:G->Nat}{t2:Nat},
   (∀j<R,(∀q∈past,(decide (0<bM n u)&&fl q.2)=true->(fd q.2).testBit j=true)->t2.testBit j=true)->
   ∀j<R,(∀q∈((v,x)::past),(decide (0<bM n u)&&fl q.2)=true->(fd q.2).testBit j=true)->
   (if decide (0<bM n u)&&fl x then t2&&&fd x else t2).testBit j=true:=by
   intro fl fd t2 tl j s ub;by_cases tx:(decide (0<bM n u)&&fl x)=true;{simp only[tx,gJ,f0,eA];exact⟨tl j s (λq Z hc=>ub q (dz _ Z) hc),ub (v,x) dQ tx⟩};{simp only[tx,dR,gI];exact tl j s (λq Z hc=>ub q (dz _ Z) hc)}
  have wa:=x0 (fl:=G.K) (fd:=G.n) sq;have w0:=x0 (fl:=G.K) (fd:=G.c) sp;have tb:=wE hL hM hR sm z sg wi wa w0 (λ_ hr _=>hr);let o:=iX ((jv m).getD v 0) x.n x.c cur;have y1:o.length=R:=by simp[o,nq,N]
  have wj:∀{c:Nat}{f:G->Nat}{j k:Nat},
   (c.testBit k=true<->∃q∈past,(f q.2).testBit j=true/\((jv m).getD q.1 0).testBit k=true)->
   ((if (f x).testBit j then c|||(jv m).getD v 0 else c).testBit k=true<->
    ∃q∈((v,x)::past),(f q.2).testBit j=true/\((jv m).getD q.1 0).testBit k=true):=by
   intro c f j k u0
   cases vs:(f x).testBit j
   . simp only[dR,gI,u0]
     exact⟨λ⟨q,Z,r,hw⟩=>⟨q,dz _ Z,r,hw⟩,λ⟨q,Z,r,hw⟩=>(tR Z).elim (λh0=>by subst h0;rw[vs] at r;cases r) (λvw=>⟨q,vw,r,hw⟩)⟩
   . simp only[gJ,fj,f3,u0]
     exact⟨λh=>h.elim (λ⟨q,Z,r,hw⟩=>⟨q,dz _ Z,r,hw⟩) (λhw=>⟨(v,x),dQ,vs,hw⟩),λ⟨q,Z,r,hw⟩=>(tR Z).elim (λh0=>by subst h0;exact L hw) (λvw=>E ⟨q,vw,r,hw⟩)⟩
  have wp:∀j (s:j<R) k,(o[j]'(by omega)).1.testBit k=true<->∃q∈((v,x)::past),q.2.n.testBit j=true/\((jv m).getD q.1 0).testBit k=true:=λj s k=>by simp only[o];rw[sL _ _ _ _ j (by omega)];exact wj (f:=G.n) (rv j s k)
  have wo:∀j (s:j<R) k,(o[j]'(by omega)).2.testBit k=true<->∃q∈((v,x)::past),q.2.c.testBit j=true/\((jv m).getD q.1 0).testBit k=true:=λj s k=>by simp only[o];rw[sL _ _ _ _ j (by omega)];exact wj (f:=G.c) (rs j s k)
  have vi:(match (!g.isEmpty) with|false=>true|true=>AX g v x past)=true:=by cases r:g.isEmpty<;>simp only[fD,fo,ql]
  have V:(match beq zs 0 with|true=>some 0|false=>kD lo x.n x.c (sub ex 1) zs)=some xa:=by
   cases r:beq zs 0
   . have us:(zs==0)=false:=dJ.mpr λh=>by rw[h] at r;cases r
     simpa[us] using ws
   . have t0:=Q0 r;simpa[t0] using ws
  cases ds with
  |nil=>
   cases xy;have ys:((v,x)::past).reverse=aP:=by simpa using zz
   have sb:((i|||x.D)&&&((1<<<R)-1))=(1<<<R)-1:=(by apply Dr;intro j s;obtain⟨k,ci,wf,r⟩:=yb j s;exact Q (k,ci) (eH.mp (ys.symm▸wf)) j r);have xx:=v1 ys y1 wp wo;simp only[hU,DQ] at ok;have y:=ul R dd ok x hx.2 (CG sb);have wb:(match decide (0<bM n u) with|false=>true|true=>match x.K with|false=>true|true=>BG (land vb x.n) (land va x.c))=true:=by cases hu:decide (0<bM n u)<;>cases ts:x.K<;>first|rfl|simpa[hu,ts] using tb
   have vr:(ZChFM.map λpm=>(pm, !beq (land ((jv m).getD v 0) pm) 0)).all
    (λpw=>q6 pw.1 ((jv m).getD v 0) x.n x.c pw.2 ag.nT cur)=true:=by
    rw[yK,ez];intro pw p3;obtain⟨pm,tt,rfl⟩:=wA p3;obtain⟨p,hp,rfl⟩:=wA tt;dsimp only;rw[wK,show iX ((jv m).getD v 0) x.n x.c cur=yM (jv m) (w.map (C R)) from xx];exact uL e p hp
   rw[vi,wb,V,vr] at y;dsimp only at y;rw[show iX ((jv m).getD v 0) x.n x.c cur=yM (jv m) (w.map (C R)) from xx] at y;exact⟨(v,x)::past,(et _).symm.trans (ys▸hP),y⟩
  |cons d2 v2=>
   have vt:(((i|||x.D)|||(hU (jv m) R ex mps (d2::v2)).2.1)&&&((1<<<R)-1))=(1<<<R)-1:=by apply Dr;intro j s;obtain⟨k,ci,wf,r⟩:=yb j s;rw[<- zz] at wf;rw[fj,f3];rcases f6.mp wf with l|t;{left;exact Q (k,ci) (eH.mp l) j r};{right;exact D6 xy t j r}
   have u1:(blt (hU (jv m) R ex mps (d2::v2)).2.2 ex &&
    blt (hU (jv m) R ex mps (d2::v2)).2.2 (AY lo ex (i|||x.D)))=false:=by
    rw[Bool.and_eq_false_iff];right;apply tP;intro tw;have qs:=gD.mp tw
    have pb:=D5 (cw:=jv m) (R:=R) (lo:=lo) (ex:=ex) (mps:=mps)
     (λq Z=>ux q (zz▸dq _ Z)) xy (i|||x.D)
    have hz:AY lo ex (xs.foldl (λa p=>a|||p.2.D) (i|||x.D))=0:=by
     apply CB;intro j s;have zv:lo+j<R:=by omega
     obtain⟨k,ci,wf,r⟩:=yb (lo+j) zv;rw[<- zz] at wf;rw[DP,f3];rcases f6.mp wf with l|t;{left;exact Q (k,ci) (eH.mp l) (lo+j) r};{right;exact wB ⟨(k,ci),t,r⟩}
    rw[hz,fS] at pb;omega
   have yz:beq (land (lor (lor i x.D) (hU (jv m) R ex mps (d2::v2)).2.1) ((1<<<R)-1)) ((1<<<R)-1)=true:=Q3 vt;have xv:(match blt (hU (jv m) R ex mps (d2::v2)).2.2 ex with|false=>false|true=>blt (hU (jv m) R ex mps (d2::v2)).2.2 (AY lo ex (lor i x.D)))=false:=(by cases h1:blt (hU (jv m) R ex mps (d2::v2)).2.2 ex<;>first|rfl|simpa[h1] using u1);have y2:∀(a b:Bool)(u v:Nat),(match (match a with|false=>false|true=>b) with|false=>u|true=>land u v)=(if a&&b then u&&&v else u):=(by intro a b u v;cases a<;>cases b<;>rfl);have wb:(match (match decide (0<bM n u) with|false=>false|true=>x.K) with|false=>true|true=>BG (if decide (0<bM n u)&&x.K then vb&&&x.n else vb) (if decide (0<bM n u)&&x.K then va&&&x.c else va))=true:=by cases hu:decide (0<bM n u)<;>cases ts:x.K<;>first|rfl|simpa[hu,ts] using tb
   cases v2 with
   |nil=>
    rcases d2 with⟨vL,dL⟩;have wg:(hU (jv m) R ex mps [(v,dd),(vL,dL)]).1= aL.step v ((jv m).getD v 0) dd (hU (jv m) R ex mps [(vL,dL)]).2.1 (hU (jv m) R ex mps [(vL,dL)]).2.2 (blt (hU (jv m) R ex mps [(vL,dL)]).2.2 ex) (if ble dd.length 2 then none else some (iX ((jv m).getD vL 0) (xl dL) (xk dL) (fm R (0,0)))) (hU (jv m) R ex mps [(vL,dL)]).1:=rfl;rw[wg] at ok;unfold DQ at ok;have y:=uL ok x hx.2;dsimp only at y;rw[y2,y2] at y;rw[vi,yz,xv,wb,V] at y;dsimp only at y
    cases tc:ble dd.length 2 with
    |true=>simp only[tc,gJ] at y;exact ih zz y1 wp wo Q wa w0 vg y
    |false=>
     simp only[tc,dR,gI] at y
     cases xy with
     |cons vk r1=>
      cases r1;rename_i pL;rcases pL with⟨p1,xL⟩;have sh:vL=p1:=vk.1.symm;subst sh
      have st:∀j (s:j<(yM (jv m) (w.map (C R))).length),
       (((yM (jv m) (w.map (C R)))[j]'s).1=(o[j]'(by omega)).1\/ ((yM (jv m) (w.map (C R)))[j]'s).1=lor (o[j]'(by omega)).1 ((iX ((jv m).getD vL 0) (xl dL) (xk dL) (fm R (0,0)))[j]'(by simp[nq];omega)).1)/\
       (((yM (jv m) (w.map (C R)))[j]'s).2=(o[j]'(by omega)).2\/
        ((yM (jv m) (w.map (C R)))[j]'s).2=lor (o[j]'(by omega)).2 ((iX ((jv m).getD vL 0) (xl dL) (xk dL) (fm R (0,0)))[j]'(by simp[nq];omega)).2):=by
       intro j s;have zv:j<R:=(by omega);have tf:=sL ((jv m).getD vL 0) (xl dL) (xk dL) (fm R (0,0)) j (by simp[zv]);simp only[dj] at tf
       have xp:∀{b:G->Nat}{u:Nat}{a1 a2:Nat},
        (∀k,a1.testBit k=true<->∃q∈((v,x)::past),(b q.2).testBit j=true/\((jv m).getD q.1 0).testBit k=true)->
        (∀k,a2.testBit k=true<->∃q∈aP,(b q.2).testBit j=true/\((jv m).getD q.1 0).testBit k=true)->
        ((b xL).testBit j=true->u.testBit j=true)->
        a2=a1\/a2=lor a1 (if u.testBit j then 0|||(jv m).getD vL 0 else 0):=by
        intro b u a1 a2 h1 h2 hu
        cases vs:(b xL).testBit j
        . left;apply dy;intro k;apply uS;rw[h2 k,h1 k];constructor
          . rintro⟨q,Z,r,hw⟩;rw[<- zz] at Z;rcases f6.mp Z with l|t;{exact⟨q,eH.mp l,r,hw⟩}
            . rcases tR t with rfl|h';{rw[vs] at r;cases r};{cases h'}
          . rintro⟨q,Z,r,hw⟩;exact⟨q,zz▸dC _ (eH.mpr Z),r,hw⟩
        . right;rw[gl (hu vs),gt];apply dy;intro k;apply uS;rw[h2 k,q7,f3,h1 k];constructor
          . rintro⟨q,Z,r,hw⟩;rw[<- zz] at Z;rcases f6.mp Z with l|t;{left;exact⟨q,eH.mp l,r,hw⟩}
            . rcases tR t with rfl|h';{right;exact hw};{cases h'}
          . rintro (⟨q,Z,r,hw⟩|hw);{exact⟨q,zz▸dC _ (eH.mpr Z),r,hw⟩};{exact⟨(vL,xL),zz▸dq _ dQ,vs,hw⟩}
       have h0:=xp (u:=xl dL) (wp j zv) (v0 j zv) (λr=>by rw[xl,F8,f3];exact L (wB ⟨xL,vk.2,r⟩))
       have h1:=xp (u:=xk dL) (wo j zv) (wv j zv) (λr=>by rw[xk,F7,f3];exact L (wB ⟨xL,vk.2,r⟩))
       rw[tf];exact⟨h0,h1⟩
      have vu:vj o (iX ((jv m).getD vL 0) (xl dL) (xk dL) (fm R (0,0)))=false:=uR (by omega) (by simp[nq,xz]) st e;rw[show iX ((jv m).getD v 0) x.n x.c cur=o from rfl,vu] at y;exact ih zz y1 wp wo Q wa w0 vg y
   |cons d3 uh=>have wg:(hU (jv m) R ex mps ((v,dd)::d2::d3::uh)).1= aL.step v ((jv m).getD v 0) dd (hU (jv m) R ex mps (d2::d3::uh)).2.1 (hU (jv m) R ex mps (d2::d3::uh)).2.2 (blt (hU (jv m) R ex mps (d2::d3::uh)).2.2 ex) none (hU (jv m) R ex mps (d2::d3::uh)).1:=rfl;rw[wg] at ok;unfold DQ at ok;have y:=uL ok x hx.2;dsimp only at y;rw[y2,y2] at y;rw[vi,yz,xv,wb,V] at y;dsimp only at y;exact ih zz y1 wp wo Q wa w0 vg y
def xC (u:Nat)(ex:Nat):Y (Nat×Nat×Nat×Y Nat)->Ga (Y (Y G))
|[]=>some []
|(v,_,y,x)::z=>match Aa u v ex x y with|[]=>none|c::w=>match xC u ex z with|none=>none|some tl=>some ((c::w)::tl)
lemma FM {α:Type}{y:Y α}{z:Y (Y α)}(h:fP (·∈·) y z):z.any List.isEmpty=false:=by induction h with|nil=>rfl;|@cons x d _ _ v _ w=>{cases d with|nil=>cases v|cons _ _=>simpa using w}
lemma vG {n u:Nat}{arcs:aO}{tags:Y aI}{ex:Nat}:∀{w:Y (Nat×Nat)}{q:Y G},(∀z∈w,z.2=iR n u arcs z.1)->fP (·∈·) q (BD n u arcs (tags++fm ex aI.empty) w)->xC u ex (w.map λz=>let i:=tags.map (jD z.1);(z.1,z.2,z.2-hJ i,i))=
 some (BD n u arcs (tags++fm ex aI.empty) w)
 | [],[],_,_=>rfl
 | [],_::_,_,y=>by cases y
 | _::_,[],_,y=>by cases y
 | z::j,b::q,r,y=>by
  cases y with|cons hci hrest=>
  dsimp only at hci;have s:(tags++fm ex aI.empty).map (jD z.1)=tags.map (jD z.1)++fm ex 15:=(by rw[ff,List.map_replicate,yI]);have k:∀m∈tags.map (jD z.1),m<16:=λm f=>by obtain⟨t,_,rfl⟩:=wA f;exact zr z.1 t
  have o:hJ (tags.map (jD z.1))≤z.2:=(by by_contra p;have v:=i3 (!u.testBit z.1) ex (tags.map (jD z.1)) z.2 (Nat.lt_of_not_ge p);unfold Dc at hci;rw[s,v] at hci;cases hci);have l:Aa u z.1 ex (tags.map (jD z.1)) (z.2-hJ (tags.map (jD z.1)))=Dc n u arcs z.1 (tags++fm ex aI.empty) z.2:=(by unfold Aa Dc;rw[G4.ad.u,oo (!u.testBit z.1) ex _ z.2 k o,<- s]);simp only[fB,xC,BD,l];cases e:Dc n u arcs z.1 (tags++fm ex aI.empty) z.2 with|nil=>rw[e] at hci;cases hci;|cons c d=>have h:=vG (n:=n) (u:=u) (arcs:=arcs) (tags:=tags) (ex:=ex) (λx g=>r x (dz _ g)) hrest;simp only[BD] at h;rw[h]
def Er (x:Nat)(z:aO)(y:Y (Y G)):Y (Y G):=match z with|[]=>y|_=>G5 x z y
lemma FK {n u R:Nat}{y:aO}{z:Y G}{t:Y (Y G)}(x:z.length=n)(r:∀v (q:v<n),z[v]'(x▸q)=jq n u y v (C R (z[v]'(x▸q))))(p:∀c∈z,(C R c).length=R)(s:yJ y (z.map (C R))=true)(w:fP (·∈·) z t):fP (·∈·) z (Er ((1<<<R)-1) y t):=by cases y with|nil=>exact w;|cons _ _=>exact FJ x r p s w
def EF (n:Nat)(z:Y H):Bool:=z.all λc=>(List.range n).any λv=>G4.ad.i4 v c
def sV:Y (Nat×Nat)->Nat
|[]=>0
|(a,b)::t=>let r:=sV t;match beq a 0 with|true=>add 1 r|false=>match beq b 0 with|true=>add 1 r|false=>match beq (land a b) 0 with|true=>add 2 r|false=>add 1 r
lemma r7:∀bS,sV bS=bS.length+bS.countP vO
|[]=>rfl
|(a,b)::t=>by
  have z:∀x:Nat,beq x 0=(x==0):=λx=>uS (by simp[Nat.beq_eq]);have y:∀x:Nat,(x !=0)= !(x==0):=λx=>rfl;unfold sV;rw[eG,eP,r7 t];change (match beq a 0 with|true=>1+_|false=>match beq b 0 with|true=>1+_|false=>match beq (a&&&b) 0 with|true=>2+_|false=>1+_)=_;unfold vO;dsimp only;rw[z,z,z,y,y]
  cases (a==0)<;>cases (b==0)<;>cases (a&&&b==0) <;>
   simp only[fo,fD,fG,fu,gJ,gI,dR]<;>omega
def kZ (v n:Nat)(u:Y (Nat×Nat)):Bool:=let x:=add v n;let y:=sV u;match blt x y with|true=>false|false=>let w:=shiftLeft 1 n;let t:=jy w u;let z:=pR w t u [];let s:=add y z.length;match blt x s with|true=>false|false=>match blt x (add s 4) with|true=>Bi n w t (sub x y) 4 z|false=>true
lemma zW {N:Nat}{D:au N}{S:D.aA}{m:Y H}(K:aD S)(R:aJ K m)(p:S.bQ≤6):kZ 6 (J K.bi).length (nk (kA K (R.n++R.D)))=true:=by let x:=nk (kA K (R.n++R.D));let n:=(J K.bi).length;let v:=1<<<n;let o:=jy v x;let z:=pR v o x [];obtain⟨U,_,t,y,u,w⟩:=up K R p;have s:z.length≤U.card:=(by rw[<- d7 t];exact dO y);change x.length+x.countP vO+U.card≤6+n at u;unfold kZ;dsimp only;rw[show add 6 n=6+n from rfl,r7];have q:blt (6+n) (x.length+x.countP vO)=false:=tP (λh=>by have:=gD.mp h;omega);rw[q];dsimp only;rw[show shiftLeft 1 n=v from rfl];have r:blt (6+n) (add (x.length+x.countP vO) z.length)=false:=tP (λh=>by have l:6+n<(x.length+x.countP vO)+z.length:=gD.mp h;omega);rw[r];dsimp only;cases blt (6+n) (add (add (x.length+x.countP vO) z.length) 4);{rfl};{exact qn n o U (sub (6+n) (x.length+x.countP vO)) (by change _≤6+n-_;omega) w 4 z t y}
def lq (z b0 b1:Nat):Y (Nat×Nat)->Y (Nat×Nat)
|[]=>[]
|(a,b)::t=>
  (match beq (land b0 1) 0 with|true=>a|false=>lor a z,
   match beq (land b1 1) 0 with|true=>b|false=>lor b z) ::
  lq z (shiftRight b0 1) (shiftRight b1 1) t
lemma sK (z b0 b1 a b:Nat)(t:Y (Nat×Nat)):lq z b0 b1 ((a,b)::t)=(if b0.testBit 0 then a|||z else a,if b1.testBit 0 then b|||z else b)::lq z (b0>>>1) (b1>>>1) t:=by
 conv_lhs=>unfold lq
 rw[show (1:Nat)=shiftLeft 1 0 from rfl,G4.ad.u,G4.ad.u];cases b0.testBit 0<;>cases b1.testBit 0<;>rfl
lemma r9 (y b0 b1:Nat)(z:Y (Nat×Nat)):(lq y b0 b1 z).length=z.length:=by induction z generalizing b0 b1 with|nil=>rfl;|cons h t x=>simp[lq,x]
lemma yH (x b0 b1:Nat)(z:Y (Nat×Nat))(j:Nat)(y:j<z.length):(lq x b0 b1 z)[j]'(by rw[r9];exact y)=(if b0.testBit j then (z[j]'y).1|||x else (z[j]'y).1,if b1.testBit j then (z[j]'y).2|||x else (z[j]'y).2):=by induction z generalizing b0 b1 j with|nil=>cases y;|cons h t w=>{rcases h with⟨a,b⟩;cases j with|zero=>simp only[sK,di];|succ j=>simp only[sK,List.getElem_cons_succ];rw[w (b0>>>1) (b1>>>1) j (df y)];simp only[dg,fQ 1 j]}
def yd (R:Nat)(z:Y (Nat×G)):Y (Nat×Nat):=z.foldl (λy p=>lq (shiftLeft 1 p.1) p.2.n p.2.c y) (fm R (0,0))
lemma jH (y:Y (Nat×G))(z:Y (Nat×Nat)):(y.foldl (λx p=>lq (shiftLeft 1 p.1) p.2.n p.2.c x) z).length=z.length:=by induction y generalizing z with|nil=>rfl;|cons p t w=>simp only[f9,w,r9]
lemma x9 (x:Y (Nat×G))(y:Y (Nat×Nat))(j v:Nat)(u:j<y.length):((x.foldl (λq p=>lq (shiftLeft 1 p.1) p.2.n p.2.c q) y)[j]'(by rw[jH];exact u)).1.testBit v=((y[j]'u).1.testBit v||x.any λp=>p.1==v&&p.2.n.testBit j):=by induction x generalizing y with|nil=>simp;|cons p t o=>simp only[f9,fH];rw[o (lq (shiftLeft 1 p.1) p.2.n p.2.c y) (by rw[r9];exact u)];rw[yH _ _ _ _ _ u];dsimp only;cases n:p.2.n.testBit j;{simp};{by_cases s:p.1=v;{subst s;rw[gl rfl,fj,show ∀z,(shiftLeft 1 p.1).testBit z=decide (p.1=z) from B0 p.1];simp};{have r:(p.1==v)=false:=dJ.mpr s;have w:decide (p.1=v)=false:=decide_eq_false s;rw[gl rfl,fj,show ∀z,(shiftLeft 1 p.1).testBit z=decide (p.1=z) from B0 p.1];simp[r,w]}}
lemma x8 (x:Y (Nat×G))(y:Y (Nat×Nat))(j v:Nat)(u:j<y.length):((x.foldl (λq p=>lq (shiftLeft 1 p.1) p.2.n p.2.c q) y)[j]'(by rw[jH];exact u)).2.testBit v=((y[j]'u).2.testBit v||x.any λp=>p.1==v&&p.2.c.testBit j):=by induction x generalizing y with|nil=>simp;|cons p t o=>simp only[f9,fH];rw[o (lq (shiftLeft 1 p.1) p.2.n p.2.c y) (by rw[r9];exact u)];rw[yH _ _ _ _ _ u];dsimp only;cases n:p.2.c.testBit j;{simp};{by_cases s:p.1=v;{subst s;rw[gl rfl,fj,show ∀z,(shiftLeft 1 p.1).testBit z=decide (p.1=z) from B0 p.1];simp};{have r:(p.1==v)=false:=dJ.mpr s;have w:decide (p.1=v)=false:=decide_eq_false s;rw[gl rfl,fj,show ∀z,(shiftLeft 1 p.1).testBit z=decide (p.1=z) from B0 p.1];simp[r,w]}}
lemma CL {n u R:Nat}{zv:aO}{z:Y G}{x:Y (Nat×G)}{Z:Y (Y Nat)}(hn:0<n)(l:z.length=n)(zs:z.map (C R)=Z)(r:x.Perm (zI 0 z))(hM:∀v (hv:v<n),z[v]'(l▸hv)=jq n u zv v (C R (z[v]'(l▸hv))))(hR:∀b∈z,(C R b).length=R):yd R x=nk Z:=by
 subst zs;have e:(z.map (C R)).length=n:=by simp[l]
 have y1:((z.map (C R)).head?.getD []).length=R:=(by cases hc:z with|nil=>rw[hc] at l;simp at l;omega;|cons c0 cs=>simp[hR c0 (hc▸dQ)]);apply Qf;{simp only[yd,jH,dw,nk,fe,List.length_range,y1]};{intro j a y2;have o:j<R:=(by rw[yd,jH,dw] at a;exact a);simp only[nk,eE,dW];apply gL;{apply dy;intro v;have c:=x9 x (fm R (0,0)) j v (by simp[o]);simp only[dj,eB,fE] at c;rw[show (yd R x)[j]'a=(x.foldl (λrs p=>lq (shiftLeft 1 p.1) p.2.n p.2.c rs) (fm R (0,0)))[j]'(by rw[jH];simp[o]) from rfl,c];apply uS;simp only[AS,zg,e,eC,eA,gE];constructor;{rintro⟨⟨k,b⟩,V,Q,g⟩;subst Q;obtain⟨i,m,zz,N⟩:=DV (r.mem_iff.mp V);have f:k=i:=(by omega);have w:k<n:=l▸(f▸m);refine⟨w,?_⟩;have s:z[k]'(l▸w)=b:=(by simpa[f] using N);have q:=hM k w;rw[s] at q;have y:(C R b).length=R:=hR b (s▸eI (l▸w));rw[gK G.n q,jq] at g;dsimp only at g;rw[th,gl (by rw[y];exact o)] at g;have t:(z.map (C R)).getD k []=C R b:=(by rw[dB _ _ (by simp[l,w]),eE,s]);rw[t];exact g};{rintro⟨h,g⟩;have m:v<z.length:=l▸h;have V:(v,z[v]'m)∈x:=r.mem_iff.mpr (by simpa using E9 (k:=0) v m);refine⟨(v,z[v]'m),V,rfl,?_⟩;have q:=hM v h;have y:(C R (z[v]'m)).length=R:=hR _ (eI m);rw[gK G.n q,jq];dsimp only;rw[th,gl (by rw[y];exact o)];have t:(z.map (C R)).getD v []=C R (z[v]'m):=(by rw[dB _ _ (by simp[l,h]),eE]);rwa[t] at g}};{apply dy;intro v;have d:=x8 x (fm R (0,0)) j v (by simp[o]);simp only[dj,eB,fE] at d;rw[show (yd R x)[j]'a=(x.foldl (λrs p=>lq (shiftLeft 1 p.1) p.2.n p.2.c rs) (fm R (0,0)))[j]'(by rw[jH];simp[o]) from rfl,d];apply uS;simp only[AS,zg,e,eC,eA,gE];constructor;{rintro⟨⟨k,b⟩,V,Q,g⟩;subst Q;obtain⟨i,m,zz,N⟩:=DV (r.mem_iff.mp V);have f:k=i:=(by omega);have w:k<n:=l▸(f▸m);refine⟨w,?_⟩;have s:z[k]'(l▸w)=b:=(by simpa[f] using N);have q:=hM k w;rw[s] at q;have y:(C R b).length=R:=hR b (s▸eI (l▸w));rw[gK G.c q,jq] at g;dsimp only at g;rw[th,gl (by rw[y];exact o)] at g;have t:(z.map (C R)).getD k []=C R b:=(by rw[dB _ _ (by simp[l,w]),eE,s]);rw[t];exact g};{rintro⟨h,g⟩;have m:v<z.length:=l▸h;have V:(v,z[v]'m)∈x:=r.mem_iff.mpr (by simpa using E9 (k:=0) v m);refine⟨(v,z[v]'m),V,rfl,?_⟩;have q:=hM v h;have y:(C R (z[v]'m)).length=R:=hR _ (eI m);rw[gK G.c q,jq];dsimp only;rw[th,gl (by rw[y];exact o)];have t:(z.map (C R)).getD v []=C R (z[v]'m):=(by rw[dB _ _ (by simp[l,h]),eE]);rwa[t] at g}}}
end Target.a7
namespace Target.a7
open G4 G4.a9 G4.ad G4.a8 Target ag Finset
open aj (cT lH)
open scoped BigOperators
lemma u8 {y n:Nat}{x:Y (Nat×Nat)}{U:O Nat}(q:(qg n x).toFinset⊆U)(k:x.length+x.countP vO+U.card≤y+n)(r:∀w∈U,∃a∈(xA n x).toFinset∪U,∃b∈(xA n x).toFinset∪U,a<w/\b<w/\a|||b=w):kZ y n x=true:=by
 let t:=1<<<n;let l:=jy t x;let z:=pR t l x [];obtain⟨m,s⟩:=si t l x [] fz
 have v:z.toFinset⊆U:=by
  intro w j;rcases (s w).mp (e7.mp j) with o|⟨p,hp,g,hf⟩;{cases o}
  . apply q;apply e7.mpr;unfold qg;rw[fw,f4];refine⟨eD.mpr ⟨p,hp,by rcases g with rfl|rfl<;>simp⟩,?_⟩;have d:w∉xA n x:=λhm=>by rw[(wT n x w).mpr hm] at hf;cases hf
    rw[tP λhc=>d (dp.mp hc)];rfl
 have u:∀w∈U,∃a∈(hZ n++l).toFinset∪U,
  ∃b∈(hZ n++l).toFinset∪U,a<w/\b<w/\a|||b=w:=by
  intro w j;obtain⟨a,ma,b,mb,la,lb,val⟩:=r w j
  have e:0<a:=by
   by_contra h;have h0:a=0:=by omega
   rw[h0,gt] at val;omega
  have f:0<b:=by
   by_contra h;have h0:b=0:=by omega
   have hz:a|||0=a:=dy λi=>by simp
   rw[h0,hz] at val;omega
  refine⟨a,?_,b,?_,la,lb,val⟩;{rcases eL.mp ma with N|Q;{exact eL.mpr (E (e7.mpr (lh e (e7.mp N))))};{exact eL.mpr (L Q)}};{rcases eL.mp mb with N|Q;{exact eL.mpr (E (e7.mpr (lh f (e7.mp N))))};{exact eL.mpr (L Q)}}
 have c:z.length≤U.card:=(by rw[<- d7 m];exact dO v);unfold kZ;dsimp only;rw[show add y n=y+n from rfl,r7];have V:blt (y+n) (x.length+x.countP vO)=false:=tP (λh=>by have:=gD.mp h;omega);rw[V];dsimp only;rw[show shiftLeft 1 n=t from rfl];have Z:blt (y+n) (add (x.length+x.countP vO) z.length)=false:=tP (λh=>by have h':y+n<(x.length+x.countP vO)+z.length:=gD.mp h;omega);rw[Z];dsimp only;cases blt (y+n) (add (add (x.length+x.countP vO) z.length) 4);{rfl};{exact qn n l U (sub (y+n) (x.length+x.countP vO)) (by change _≤y+n-_;omega) u 4 z m v}
lemma mD {N:Nat}{D:au N}{S:D.aA}(K:aD S):fpt K S.output=0:=by apply dy;intro i;rw[eB];by_cases z:i<(J K.bi).length;{let v:K.Q:=⟨i,z⟩;change (fpt K S.output).testBit v.val=false;rw[CU];exact S.c _ (K.P.K v)};{exact iJ K S.output z}
lemma lP {N:Nat}{D:au N}{S:D.aA}(K:aD S){w a b:Fin N}(z:w∉D.c)(t:D.aW w={a,b})(s:Bool):(a=X K w s/\b=X K w (!s))\/(a=X K w (!s)/\b=X K w s):=by have y:=(o2 K z s).2.2.2;have p:a∈({X K w s,X K w (!s)}:O (Fin N)):=y▸t▸Qt _ _;have q:b∈({X K w s,X K w (!s)}:O (Fin N)):=y▸t▸Qs (Qk _);have x:a≠b:=(by intro e;have r:=D.V w z;rw[t,e] at r;simp at r);simp only[eg,dD] at p q;rcases p with u|u<;>rcases q with v|v;{exact absurd (u.trans v.symm) x};{exact E ⟨u,v⟩};{exact L ⟨u,v⟩};{exact absurd (u.trans v.symm) x}
lemma z4 {N:Nat}{D:au N}{S:D.aA}(K:aD S){w:Fin N}(z:w∉D.c)(u:D.bT w=false):fpt K w=fpt K (aj.i9 K w).1&&&fpt K (aj.i9 K w).2:=by have y:=Dt K z false;simp only[u,dR,gI,m8,fo] at y;rcases lP K z (aj.i0 K z) false with⟨v,x⟩|⟨v,x⟩;{rw[v,x];exact y};{rw[v,x,gk];exact y}
lemma vp {N:Nat}{D:au N}{S:D.aA}(K:aD S){w:Fin N}(z:w∉D.c)(u:D.bT w=true):fpt K w=fpt K (aj.i9 K w).1|||fpt K (aj.i9 K w).2:=by have y:=Dt K z false;simp only[u,gJ,m8,fo] at y;rcases lP K z (aj.i0 K z) false with⟨v,x⟩|⟨v,x⟩;{rw[v,x];exact y};{rw[v,x,Qq];exact y}
lemma oB {N:Nat}{D:au N}{S:D.aA}(K:aD S)(yy:(¬ ∀w:Fin N,fpt K w=0->(w≠S.output->D.R w=1)/\(w=S.output->D.R w=0))\/(∃w:Fin N,w∉D.c/\D.bT w=true/\(m8 K (w,false)).1≠0/\(m8 K (w,false)).2≠0/\w∉rB K)):(rB K).card+(cT K).card+(AQ K).card+1≤S.bQ+(J K.bi).length:=by
 classical
 let A:=univ.filter λw=>fpt K w=0;let I:=D.c;let F (w:Fin N):=(D.aW w∩A).card
 let o (w:Fin N):=(if w∈rB K then 1 else 0)+(if w∈cT K then 1 else 0) +
  (if w∈AQ K then 1 else 0)+F w
 let q (w:Fin N):=(if w∈(univ \ I) then 1 else 0)+(if w∈(A \ I) then 1 else 0)
 have r (w:Fin N):o w≤q w:=by
  dsimp only[o,q];by_cases iw:w∈I;{have yb:w∉cT K:=(by intro p;exact (vR p).2.1 iw);simp[F,AQ,rB,I,show w∈D.c from iw,yb,D.bV _ iw]};have ni:w∉D.c:=iw;obtain⟨_,_,y1,j⟩:=o2 K ni false;let a:=(m8 K (w,false)).1;let b:=(m8 K (w,false)).2
  have xa:F w=(if a=0 then 1 else 0)+(if b=0 then 1 else 0):=by
   have wj:X K w false≠X K w true:=y1.symm;change ((D.aW w)∩A).card=_;rw[j];by_cases h:a=0<;>by_cases k:b=0
   all_goals
    simp only[a,b,m8,fo] at h k;simp[A,h,k,Finset.insert_inter_of_mem,Finset.insert_inter_of_notMem,Finset.singleton_inter_of_notMem,wj,a,b,m8]
  have p:=je K ni false;change w∈cT K<->D.bT w=false/\(a≠0\/b≠0) at p;have bP:=Dt K ni false;change fpt K w=if D.bT w then a|||b else a&&&b at bP;have st:w∈rB K<->D.bT w=true/\a≠fpt K w/\b≠fpt K w:=(by simp[rB,ni,a,b]);have ej:w∈AQ K<->w∈cT K/\a≠0/\b≠0/\a&&&b=0:=(by simp[AQ,vO,a,b,and_assoc]);simp only[gZ,h8,true_and,iw,not_false_eq_true,and_true,gJ,ei,A,xa,st,ej,p];cases op:D.bT w<;>by_cases az:a=0<;>by_cases bz:b=0;all_goals simp_all
  split_ifs<;>omega
 have zs:S.output∈A:=Q6 ⟨h8 _,mD K⟩;have Z:(∑ w∈A,D.R w)=∑ w:Fin N,F w:=mZ D.aW A;have wb:(I \ A).card≤(J K.bi).length:=(by have wi:I \ A⊆(univ:O K.Q).image K.P.c:=(by intro w hw;obtain⟨iw,yb⟩:=gZ.mp hw;have raw:fpt K w≠0:=λh=>yb (Q6 ⟨h8 _,h⟩);obtain⟨v,e,_⟩:=li K iw raw;exact gX.mpr ⟨v,h8 _,e.symm⟩);exact (dO wi).trans (by simpa using (card_image_le (s:=(univ:O K.Q)) (f:=K.P.c))));have y2:=S.bX (Nat.zero_lt_of_lt S.output.isLt);change S.bQ+(N-1)=2*(N-I.card) at y2;have ia:=card_sdiff_add_card_inter I A;have ai:=card_sdiff_add_card_inter A I;rw[inter_comm A I] at ai;have wf:I.card≤N:=(by simpa using dO (gS I));have xp:=S.output.isLt;have y:∑ w:Fin N,o w=(rB K).card+(cT K).card+(AQ K).card+∑ w:Fin N,F w:=(by simp only[o,hD,sum_boole,gW,gV,gB]);have z:∑ w:Fin N,q w=(N-I.card)+(A \ I).card:=(by simp only[q,hD,sum_boole,gW,gV,gB,Finset.card_sdiff_of_subset (gS I),card_univ,Fintype.card_fin]);rcases yy with m|⟨c,zz,xv,v0,wv,yp⟩
 . have all:=ek (s:=(univ:O (Fin N))) (λw _=>r w);rw[y,z] at all;have Ag:A.card≤∑ w:Fin N,F w:=(by rw[<- Z];have ws:∃u:Fin N,fpt K u=0/\¬((u≠S.output->D.R u=1)/\(u=S.output->D.R u=0)):=(by by_contra xz;apply m;intro w hw;by_contra xy;exact xz ⟨w,hw,xy⟩);obtain⟨u,wp,l⟩:=ws;have wo:u∈A:=Q6 ⟨h8 _,wp⟩;have Q:=Qn A D.R zs;have yz:(A.erase S.output).card+1=A.card:=(by have:=Finset.card_erase_add_one zs;omega);have d:∀w∈A.erase S.output,1≤D.R w:=λw hw=>S.cA w (gR hw);by_cases t:u=S.output;{have vb:1≤D.R S.output:=(by by_contra h0;have hz:D.R u=0:=(by rw[t];omega);exact l ⟨λh=>absurd t h,λ_=>hz⟩);have i:(A.erase S.output).card≤∑ w∈A.erase S.output,D.R w:=(by rw[Finset.card_eq_sum_ones];exact ek (s:=A.erase S.output) (f:=λ_=>1) (g:=D.R) d);omega};{have n:u∈A.erase S.output:=h7.mpr ⟨t,wo⟩;have wg:2≤D.R u:=(by have h1:=d u n;by_contra vc;exact l ⟨λ_=>by omega,λh=>absurd h t⟩);have x0:=Qn (A.erase S.output) D.R n;have i:((A.erase S.output).erase u).card≤∑ w∈(A.erase S.output).erase u,D.R w:=(by rw[Finset.card_eq_sum_ones];exact ek (s:=(A.erase S.output).erase u) (f:=λ_=>1) (g:=D.R) (λw hw=>d w (gQ hw)));have xx:((A.erase S.output).erase u).card+1=(A.erase S.output).card:=Finset.card_erase_add_one n;omega});omega
 . have V:o c+1≤q c:=(by have zv:c∉cT K:=(by intro hp;have:=(vR hp).2.2.1;rw[xv] at this;cases this);have ys:c∉AQ K:=λhe=>zv (vR he).1;obtain⟨_,_,y1,j⟩:=o2 K zz false;have v1:F c=0:=(by change ((D.aW c)∩A).card=0;rw[j,Finset.card_eq_zero];ext x;simp only[A,gY,eg,dD,ei,h8,true_and,notMem_empty,iff_false,not_and];rintro (rfl|rfl);{exact v0};{exact wv});have xs:1≤q c:=(by simp[q,I,zz]);simp[o,yp,zv,ys,v1];omega);have i:=ek (s:=univ.erase c) (λw _=>r w);have va:=Qn univ o (h8 c);have v2:=Qn univ q (h8 c);have all:(rB K).card+(cT K).card+(AQ K).card+(∑ w:Fin N,F w)+1≤(N-I.card)+(A \ I).card:=(by rw[<- y,<- z];omega);have Ag:A.card≤(∑ w:Fin N,F w)+1:=(by have lt:=ek (s:=A.erase S.output) (f:=λ_=>1) (g:=D.R) (λw h=>S.cA w (gR h));have wa:=gP (f:=D.R) (erase_subset S.output A);have erase:A.card-1≤(A.erase S.output).card:=Finset.pred_card_le_card_erase;simp only[<- gT] at lt;omega);omega
structure TightP123 {N:Nat}{D:au N}{S:D.aA}(K:aD S)(bS:Y (Nat×Nat)) where
  c:∀w:Fin N,fpt K w=0->(w≠S.output->D.R w=1)/\(w=S.output->D.R w=0)
  cX:∀w:Fin N,w∉D.c->D.bT w=true ->
    fpt K (aj.i9 K w).1≠0->fpt K (aj.i9 K w).2≠0->w∈rB K
  cY:((univ:O (Fin N)).image (fpt K)) \ (xA (J K.bi).length bS).toFinset=(rB K).image (fpt K)
  cZ:Set.InjOn (fpt K) (rB K)
  d0:∀u∈rB K,∀v:Fin N,v<u->fpt K v≠fpt K u
  d4:(((univ:O (Fin N)).image (fpt K)) \ (xA (J K.bi).length bS).toFinset).card=(rB K).card
lemma x7 {N:Nat}{D:au N}{S:D.aA}(K:aD S){qs:Y H}(R:aJ K qs)(vd:S.bQ≤6)(zz:kZ 5 (J K.bi).length (nk (kA K (R.n++R.D)))=false):TightP123 K (nk (kA K (R.n++R.D))):=by
 classical
 let n:=(J K.bi).length;let rs:=R.n++R.D;let c:=nk (kA K rs);let lz:=(xA n c).toFinset;let V:O Nat:=(univ:O (Fin N)).image (fpt K);let U:O Nat:=V \ lz
 have zv:∀w∈U,∃g∈rB K,fpt K g=w/\(∀v:Fin N,fpt K v=w->g≤v)/\∃a∈lz∪U,∃b∈lz∪U,a<w/\b<w/\a|||b=w:=by
  intro w hw;obtain⟨yy,ys⟩:=gZ.mp hw;obtain⟨v0,_,xv⟩:=Qb yy;let y:=(univ:O (Fin N)).filter λg=>fpt K g=w;have Z:y.Nonempty:=⟨v0,Q6 ⟨h8 _,xv⟩⟩;let g:=y.min' Z;have d:fpt K g=w:=(vR (y.min'_mem Z)).2;have yp:∀v:Fin N,fpt K v=w->g≤v:=λv hv=>y.min'_le v (Q6 ⟨h8 _,hv⟩);have nz:w≠0:=by intro e;exact ys (by simp[lz,xA,e])
  have ni:g∉D.c:=(by intro wo;obtain⟨v,_,h⟩:=li K wo (d▸nz);apply ys;apply e7.mpr;simp only[xA,fA,f6];right;left;exact Q7 ⟨v.val,vA v.isLt,h.symm.trans d⟩);have m {p:Fin N}(xy:p∈D.aW g):fpt K p≠w:=λh=>(not_lt_of_ge (yp p h)) (D.D xy)
  have zs:g∉cT K:=by
   intro p;have wj:=R.S.mem_iff.mpr (by simpa[lH] using p);obtain⟨z,wa,hg⟩:=wA wj;have gw:m8 K z∈c:=(by simpa[c,rs,jP] using List.mem_map_of_mem (f:=m8 K) wa);obtain⟨xz,wi,_⟩:=(vR p).2;have Q:=Dt K xz z.2;have xx:(g,z.2)=z:=gL hg.symm rfl;simp only[wi,dR,gI,xx] at Q;have cs:=o2 K xz z.2;have d1:(m8 K z).1≠fpt K g:=(by rw[<- xx];exact d▸m cs.1);have d2:(m8 K z).2≠fpt K g:=by rw[<- xx];exact d▸m (p:=X K g (!z.2)) (by simp[cs.2.2.2])
   have vb:m8 K z∈c.filter (λp=>(p.1&&&p.2) !=p.1&&(p.1&&&p.2) !=p.2):=(by refine Q8 ⟨gw,?_⟩;simp only[eA,bne_iff_ne,ne_eq,<- Q];exact⟨d1.symm,d2.symm⟩);apply ys;apply e7.mpr;simp only[xA,fA,f6];right;right;exact Q7 ⟨_,vb,Q.symm.trans d⟩
  have a:=o2 K ni false;let l:=X K g false;let r:=X K g true;have left:l∈D.aW g:=a.1;have right:r∈D.aW g:=(by simp[a.2.2.2,r]);have val:=Dt K ni false;change fpt K g=if D.bT g then fpt K l|||fpt K r else fpt K l&&&fpt K r at val;have op:D.bT g=true:=(by cases h:D.bT g;{have ns:=(je K ni false).not.mp zs;simp only[h,true_and,not_or,ne_eq,not_not] at ns;change fpt K l=0/\fpt K r=0 at ns;simp[h,ns.1,ns.2,d,nz] at val};{rfl});rw[op,gl rfl,d] at val;have w0:g∈rB K:=Q6 ⟨h8 _,ni,op,(by change fpt K l≠fpt K g;rw[d];exact m left),(by change fpt K r≠fpt K g;rw[d];exact m right)⟩;have j (x:Fin N):fpt K x∈lz∪U:=(by by_cases h:fpt K x∈lz;{exact mem_union_left _ h};{exact mem_union_right _ (gZ.mpr ⟨mem_image_of_mem _ (h8 x),h⟩)});refine⟨g,w0,d,yp,_,j l,_,j r,?_,?_,val.symm⟩;{rw[val];exact lt_of_le_of_ne Nat.left_le_or (λe=>m left (e.trans val.symm))};{rw[val];exact lt_of_le_of_ne Nat.right_le_or (λe=>m right (e.trans val.symm))}
 have o:U⊆(rB K).image (fpt K):=λw hw=>by obtain⟨g,mg,d,_⟩:=zv w hw;exact gX.mpr ⟨g,mg,d⟩
 have xs:U.card≤(rB K).card:=(dO o).trans card_image_le;have k:(qg n c).toFinset⊆U:=(by intro w hw;obtain⟨mw,yz⟩:=Q5 (fw.mp (e7.mp hw));obtain⟨p,pr,h⟩:=eD.mp mw;obtain⟨z,_,rfl⟩:=wA (show p∈rs.map (m8 K) by simpa only [c,jP] using pr);have av:w∈V:=(by rcases tR h with e|h;{exact gX.mpr ⟨X K z.1 z.2,h8 _,e.symm⟩};{have e:=dT.mp h;exact gX.mpr ⟨X K z.1 (!z.2),h8 _,e.symm⟩});refine gZ.mpr ⟨av,λwv=>?_⟩;have Z:=dp.mpr (e7.mp wv);change (!(xA n c).contains w)=true at yz;change (xA n c).contains w=true at Z;rw[Z] at yz;cases yz);have y2:∀w∈U,∃a∈lz∪U,∃b∈lz∪U,a<w/\b<w/\a|||b=w:=λw hw=>let ⟨_,_,_,_,Q⟩:=zv w hw;Q;have ws:=rQ K R;change c.length=(cT K).card at ws;have wb:=tG K R;change c.countP vO=(AQ K).card at wb;have q:¬(c.length+c.countP vO+U.card≤5+n):=λhb=>by have ht:=u8 k hb y2;rw[zz] at ht;cases ht
 have cW:∀w:Fin N,fpt K w=0->(w≠S.output->D.R w=1)/\(w=S.output->D.R w=0):=(by by_contra hf;have va:=oB K (E hf);exact q (by omega));have t:∀w:Fin N,w∉D.c->D.bT w=true->(m8 K (w,false)).1≠0->(m8 K (w,false)).2≠0->w∈rB K:=(by intro w i y1 ha hb;by_contra wf;have va:=oB K (L ⟨w,i,y1,ha,hb,wf⟩);exact q (by omega));have cX:∀w:Fin N,w∉D.c->D.bT w=true->fpt K (aj.i9 K w).1≠0->fpt K (aj.i9 K w).2≠0->w∈rB K:=(by intro w i y1 h1 h2;rcases lP K i (aj.i0 K i) false with⟨e1,e2⟩|⟨e1,e2⟩;{simp only[fo] at e1 e2;exact t w i y1 (by simpa[m8,<- e1] using h1) (by simpa[m8,<- e2] using h2)};{simp only[fo] at e1 e2;exact t w i y1 (by simpa[m8,<- e2] using h2) (by simpa[m8,<- e1] using h1)});have vc:=v8 K;have d4:U.card=(rB K).card:=by omega
 have cY:U=(rB K).image (fpt K):=d5 o (by
  have:=card_image_le (s:=rB K) (f:=fpt K);omega)
 have cZ:Set.InjOn (fpt K) (rB K):=(by apply Finset.card_image_iff.mp;rw[<- cY];exact d4);have d0:∀u∈rB K,∀v:Fin N,v<u->fpt K v≠fpt K u:=(by intro u hu v wp v2;have xp:fpt K u∈U:=cY▸mem_image_of_mem _ hu;obtain⟨g,x0,xa,yb,_⟩:=zv (fpt K u) xp;have v1:g=u:=cZ x0 hu xa;have wg:g≤v:=yb v v2;rw[v1] at wg;exact not_lt_of_ge wg wp);exact⟨cW,cX,cY,cZ,d0,d4⟩
def Bd (y z a b:Nat):Bool:=y<z||(y==z&&a≤b)
def o9 (y z a b:Nat):hQ:=if Bd y z a b then ((y,z),(a,b)) else ((z,y),(b,a))
def Bk (x y:hQ):Bool:=x.1.1<y.1.1||(x.1.1==y.1.1&&(x.1.2<y.1.2||(x.1.2==y.1.2 && (x.2.1<y.2.1||(x.2.1==y.2.1&&x.2.2≤y.2.2)))))
def qO (x:hQ):Y hQ->Y hQ
|[]=>[x]
|y::z=>if Bk x y then x::y::z else y::qO x z
lemma xc (x:hQ)(z:Y hQ):(qO x z).Perm (x::z):=by induction z with|nil=>exact .refl _;|cons y z w=>simp only[qO];split;{exact .refl _};{exact (ft y w).trans (fv x y z)}
def rI (z:Y hQ):Y hQ:=z.foldr qO []
lemma vU (y:Y hQ):(rI y).Perm y:=by induction y with|nil=>exact .refl _;|cons x z w=>exact (xc x (rI z)).trans (ft x w)
def mN (m:a9.aM)(z:Y (Nat×Nat)):Y hQ:=let y:=jv m;rI (z.map λ(a,b)=>o9 (CE y a) (CE y b) a b)
def hY {N:Nat}{D:au N}{S:D.aA}(K:aD S)(w:Fin N):Fin N×Fin N:=let p:=aj.i9 K w;if Bd (aj.raw K p.1) (aj.raw K p.2) (fpt K p.1) (fpt K p.2) then p else (p.2,p.1)
lemma vx {N:Nat}{D:au N}{S:D.aA}(K:aD S){w:Fin N}(z:w∉D.c):D.aW w={(hY K w).1,(hY K w).2}:=by unfold hY;dsimp only;split;{exact aj.i0 K z};{rw[eW];exact aj.i0 K z}
lemma pv {N:Nat}{D:au N}{S:D.aA}(K:aD S){w:Fin N}(z:w∉D.c):(hY K w).1<w/\(hY K w).2<w:=by constructor<;>apply D.D<;>rw[vx K z]<;>simp
lemma rz {N:Nat}{D:au N}{S:D.aA}(K:aD S){w:Fin N}(x:w∉D.c)(y:D.bT w=false):aj.hI K w=aj.hI K (hY K w).1&&&aj.hI K (hY K w).2:=by have z:=aj.jQ K x;simp only[y,dR,gI] at z;unfold hY;dsimp only;split;{exact z};{rw[gk];exact z}
lemma vy {N:Nat}{D:au N}{S:D.aA}(K:aD S){w:Fin N}(x:w∉D.c)(y:D.bT w=false):fpt K w=fpt K (hY K w).1&&&fpt K (hY K w).2:=by have z:=z4 K x y;unfold hY;dsimp only;split;{exact z};{rw[gk];exact z}
def kt {N:Nat}{D:au N}{S:D.aA}(K:aD S)(w:Fin N):hQ:=((aj.raw K (hY K w).1,aj.raw K (hY K w).2),(fpt K (hY K w).1,fpt K (hY K w).2))
lemma yG (w x y z:Nat):o9 w x y z=o9 x w z y:=by unfold o9 Bd;by_cases r:w<x;{have s:¬x<w:=(by omega);have t:¬x=w:=(by omega);simp[r,s,t]};{by_cases s:x<w;{have t:¬w=x:=(by omega);simp[r,s,t]};{have v:w=x:=(by omega);subst v;by_cases p:y<z;{simp[show y≤z by omega,show ¬z≤y by omega]};{by_cases q:z<y;{simp[show z≤y by omega,show ¬y≤z by omega]};{have u:y=z:=(by omega);subst u;simp}}}}
lemma uQ {N:Nat}{D:au N}{S:D.aA}(K:aD S){w:Fin N}(_:w∉D.c):kt K w=o9 (aj.raw K (aj.i9 K w).1) (aj.raw K (aj.i9 K w).2) (fpt K (aj.i9 K w).1) (fpt K (aj.i9 K w).2):=by unfold kt hY o9;dsimp only;split<;>rfl
lemma te {N:Nat}{D:au N}{S:D.aA}(K:aD S)(l:Y (Fin N×Bool))(p:∀g∈l,g.1∈cT K):(mN K.bi (nk (kA K l))).Perm (l.map λg=>kt K g.1):=by
 rw[jP,mN];apply (vU _).trans;rw[fW];apply List.Perm.of_eq;apply dM;intro z n;have y:=p z n;obtain⟨t,c,_⟩:=(vR y).2;have r:∀x:Fin N,∀v,(fpt K x).testBit v=true->v<(J K.bi).length:=λx v a=>by by_contra f;have:=iJ K x f;rw[this] at a;cases a
 have m:=o2 K t z.2;have i:CE (jv K.bi) (fpt K (X K z.1 z.2))=aj.raw K (X K z.1 z.2):=(by rw[Fj K.bi _ (r _)];exact (sQ K m.1 c (fpt K (X K z.1 z.2)) (λq=>CU K _ q)).symm);have j:CE (jv K.bi) (fpt K (X K z.1 (!z.2)))=aj.raw K (X K z.1 (!z.2)):=(by rw[Fj K.bi _ (r _)];exact (sQ K (by simp[m.2.2.2]) c (fpt K (X K z.1 (!z.2))) (λq=>CU K _ q)).symm);simp only[Function.comp_apply,m8,i,j,uQ K t];rcases lP K t (aj.i0 K t) z.2 with⟨d,e⟩|⟨d,e⟩;{rw[d,e]};{rw[d,e];exact yG _ _ _ _}
private def exitDest {N:Nat}{D:au N}{S:D.aA}(K:aD S)
    (Q:∀w:Fin N,fpt K w=0->(w≠S.output->D.R w=1)/\(w=S.output->D.R w=0)) :
    Fin N->Ga (Fin N):=
  WellFounded.fix (measure (λv:Fin N=>N-v.val)).wf λw k=>
    if hw:fpt K w=0 then
      if ho:w=S.output then none
      else
        let Z:(D.mY w).card=1:=(Q w hw).1 ho;let u:Fin N:=(Finset.card_eq_one.mp Z).choose;have s:u∈D.mY w:=(by have o:=(Finset.card_eq_one.mp Z).choose_spec;rw[o];exact Finset.mem_singleton_self u);have h:N-u.val<N-w.val:=by have b:w<u:=D.D (D.kd.mp s);have V:u.val<N:=u.isLt;omega
        if fpt K u=0 then k u h else some u
    else some w
lemma xg {N:Nat}{D:au N}{S:D.aA}(K:aD S)(z:∀w:Fin N,fpt K w=0->(w≠S.output->D.R w=1)/\(w=S.output->D.R w=0)):exitDest K z S.output=none:=by rw[exitDest,WellFounded.fix_eq];simp[mD K]
lemma l5 {N:Nat}{D:au N}{S:D.aA}(K:aD S)(s:∀w:Fin N,fpt K w=0->(w≠S.output->D.R w=1)/\(w=S.output->D.R w=0)){l v:Fin N}(r:fpt K l=0)(p:l∈D.aW v):exitDest K s l=if fpt K v=0 then exitDest K s v else some v:=by have u:l≠S.output:=(by intro q;subst q;have o:(D.mY S.output).card=0:=(s S.output r).2 rfl;have z:v∈D.mY S.output:=D.kd.mpr p;exact absurd (Finset.card_pos.mpr ⟨v,z⟩) (by omega));rw[exitDest,WellFounded.fix_eq];simp only[r,dite_true,u,dite_false];have t:(D.mY l).card=1:=(s l r).1 u;have y:(Qi.mp t).choose=v:=(by have x:=(Qi.mp t).choose_spec;have z:v∈D.mY l:=D.kd.mpr p;rw[x,dD] at z;exact z.symm);change (if fpt K ((Qi.mp t).choose)=0 then exitDest K s ((Qi.mp t).choose) else some ((Qi.mp t).choose))=_;rw[y,exitDest]
lemma ja {N:Nat}{D:au N}{S:D.aA}(K:aD S)(q:∀w:Fin N,fpt K w=0->(w≠S.output->D.R w=1)/\(w=S.output->D.R w=0))(w:Fin N):∀u,exitDest K q w=some u->fpt K u≠0:=by induction w using (measure (λv:Fin N=>N-v.val)).wf.induction with|h w k=>intro u z;rw[exitDest,WellFounded.fix_eq] at z;by_cases p:fpt K w=0;{simp only[p,dite_true] at z;by_cases o:w=S.output;{simp[o] at z};{simp only[o,dite_false] at z;have l:(D.mY w).card=1:=(q w p).1 o;let t:Fin N:=(Qi.mp l).choose;have y:t∈D.mY w:=(by have s:=(Qi.mp l).choose_spec;rw[s];exact Qk t);have n:N-t.val<N-w.val:=(by have m:w<t:=D.D (D.kd.mp y);have j:t.val<N:=t.isLt;omega);split at z;{exact k t n u z};{rename_i r;injection z with e;subst e;exact r}}};{simp only[p,dite_false] at z;injection z with e;subst e;exact p}
private def exitTag {N:Nat}{D:au N}{S:D.aA}(K:aD S)
    (q:∀w:Fin N,fpt K w=0->(w≠S.output->D.R w=1)/\(w=S.output->D.R w=0))
    (w:Fin N):Ga Nat:=
  match h:exitDest K q w with
  |none=>none
  |some u=>
    have r:fpt K u≠0:=ja K q w u h
    some ((j0 K u).mp r).choose.val
private def exitTag2 {N:Nat}{D:au N}{S:D.aA}(K:aD S)
    (q:∀w:Fin N,fpt K w=0->(w≠S.output->D.R w=1)/\(w=S.output->D.R w=0))
    (x:Bool)(w:Fin N):Ga Nat:=
  if x&&decide (fpt K w≠0) then some (J K.bi).length else exitTag K q w
lemma t9 {N:Nat}{D:au N}{S:D.aA}(K:aD S)(z:∀w:Fin N,fpt K w=0->(w≠S.output->D.R w=1)/\(w=S.output->D.R w=0))(w:Fin N):exitTag K z w=none<->exitDest K z w=none:=by unfold exitTag;split<;>simp_all
lemma ju {N:Nat}{D:au N}{S:D.aA}(K:aD S)(y:∀w:Fin N,fpt K w=0->(w≠S.output->D.R w=1)/\(w=S.output->D.R w=0))(z:Bool)(w:Fin N):exitTag2 K y z w=none<->exitDest K y w=none:=by unfold exitTag2;split;{rename_i h;simp only[eA,e9] at h;have x:exitDest K y w=some w:=(by rw[exitDest,WellFounded.fix_eq];simp[h.2]);simp[x]};{exact t9 K y w}
lemma pp {N:Nat}{D:au N}{S:D.aA}(K:aD S)(z:∀w:Fin N,fpt K w=0->(w≠S.output->D.R w=1)/\(w=S.output->D.R w=0))(w:Fin N):exitTag K z w∈none::(List.range (J K.bi).length).map some:=by unfold exitTag;split;{exact dQ};{rename_i u y;apply dz;apply Q7;let c:=((j0 K u).mp (ja K z w u y)).choose;exact⟨c.val,vA c.isLt,rfl⟩}
lemma kS {N:Nat}{D:au N}{S:D.aA}(K:aD S)(y:∀w:Fin N,fpt K w=0->(w≠S.output->D.R w=1)/\(w=S.output->D.R w=0)){w u:Fin N}(h:exitDest K y w=some u):∃c<(J K.bi).length,exitTag K y w=some c/\(fpt K u).testBit c=true:=by unfold exitTag;split;{rename_i x;rw[h] at x;cases x};{rename_i t v;rw[h] at v;injection v with e;subst e;let c:=((j0 K u).mp (ja K y w u h)).choose;have z:=((j0 K u).mp (ja K y w u h)).choose_spec;exact⟨c.val,c.isLt,rfl,by rw[CU K u c];exact z⟩}
lemma uu {z c x y:Nat}(q:z=2^c)(w:z|||y=x)(r:y≠x):y=x^^^z:=by apply dy;intro j;rw[f7,q,dK];have v:=gK (·.testBit j) w;rw[fj,q,dK] at v;by_cases t:c=j;{subst t;simp only[decide_true,fT] at v;simp only[decide_true,<- v,Bool.xor_self];by_contra p;simp only[Bool.not_eq_false] at p;apply r;apply dy;intro k;have s:=gK (·.testBit k) w;rw[fj,q,dK] at s;by_cases u:c=k;{subst u;simp[p,<- s]};{simp[u] at s;exact s}};{simp[t] at v ⊢;exact v}
def tQ {N:Nat}{D:au N}{S:D.aA}(K:aD S)(z w:Fin N):Prop:=fpt K w=fpt K z\/∃u∈rB K,z<u/\fpt K u≠fpt K z/\(fpt K u&&&fpt K z)=fpt K z/\(fpt K u&&&fpt K w)=fpt K u/\∃t:Fin N,fpt K t=fpt K u^^^fpt K z
lemma ml {N:Nat}{D:au N}{S:D.aA}(K:aD S){wv:Y (Nat×Nat)}(j:TightP123 K wv)(l:Bool)(x0:l=true->∀p∈cT K,fpt K p≠0->∃c<(J K.bi).length,fpt K p=2^c)(w:Fin N):(fpt K w=0->∀z:Y (Fin N),(∀p∈cT K,p≤w->exitDest K j.c p=exitDest K j.c w->p∈z)->∃x,aU (z.map (aj.hI K)) x/\aj.hI K w=aj.raw K w|||x)/\(fpt K w≠0->∀z:Y (Fin N),(∀p∈cT K,p≤w->((l=false\/fpt K p=0)/\∃c,exitTag K j.c p=some c/\(fpt K w).testBit c=true)\/(l=true/\fpt K p≠0/\tQ K p w)->p∈z)->∃x,aU (z.map (aj.hI K)) x/\aj.hI K w=aj.raw K w|||x):=by
 induction w using (measure (λv:Fin N=>v.val)).wf.induction with
 | h w ih=>
  constructor;{intro yp z r;by_cases bO:w∈D.c;{exact⟨0,.zero,by simp[aj.vZ K bO]⟩};by_cases i6:w∈cT K;{exact⟨_,.prev (Q7 ⟨_,r w i6 le_rfl rfl,rfl⟩),(aj.n3 K w).symm⟩};let a:=(aj.i9 K w).1;let b:=(aj.i9 K w).2;have ea:a<w:=(aj.j3 K bO).1;have eb:b<w:=(aj.j3 K bO).2;have n:a∈D.aW w:=(by rw[aj.i0 K bO];exact Qt _ _);have o:b∈D.aW w:=(by rw[aj.i0 K bO];exact Qs (Qk _));cases op:D.bT w;{have empty:aj.raw K a=0/\aj.raw K b=0:=(by simpa[aj.cT,bO,op,a,b] using i6);have Q:=(je K bO false).not.mp i6;simp only[op,true_and,not_or,not_not,m8,fo] at Q;have vb:=(o2 K bO false).2.2.2;simp only[fo] at vb;have f:fpt K a=0:=(by have zz:a∈({X K w false,X K w true}:O (Fin N)):=vb▸n;simp only[eg,dD] at zz;rcases zz with h1|h2;{rw[h1];exact Q.1};{rw[h2];exact Q.2});have g:fpt K b=0:=(by have zz:b∈({X K w false,X K w true}:O (Fin N)):=vb▸o;simp only[eg,dD] at zz;rcases zz with h1|h2;{rw[h1];exact Q.1};{rw[h2];exact Q.2});have xy:exitDest K j.c a=exitDest K j.c w:=(by rw[l5 K j.c f n,gl yp]);have xx:exitDest K j.c b=exitDest K j.c w:=(by rw[l5 K j.c g o,gl yp]);obtain⟨x,cx,ax⟩:=(ih a ea).1 f z (λp hp m e=>r p hp (m.trans ea.le) (e.trans xy));obtain⟨y,cy,xz⟩:=(ih b eb).1 g z (λp hp m e=>r p hp (m.trans eb.le) (e.trans xx));have val:aj.hI K w=x&&&y:=(by rw[aj.jQ K bO];simp only[op,dR,gI];change aj.hI K a&&&aj.hI K b=_;rw[ax,xz,empty.1,empty.2,gt,gt]);exact⟨_,.meet cx cy,by rw[<- val];exact (aj.n3 K w).symm⟩};{have xp:fpt K w=fpt K a|||fpt K b:=vp K bO op;have f:fpt K a=0:=(by apply dy;intro i;rw[eB];have:=gK (·.testBit i) (yp.symm.trans xp);simp only[eB,fj] at this;cases ha:(fpt K a).testBit i;{rfl};{rw[ha,fT] at this;cases this});have g:fpt K b=0:=(by apply dy;intro i;rw[eB];have:=gK (·.testBit i) (yp.symm.trans xp);simp only[eB,fj] at this;cases hb:(fpt K b).testBit i;{rfl};{rw[hb,Bool.or_true] at this;cases this});have xy:exitDest K j.c a=exitDest K j.c w:=(by rw[l5 K j.c f n,gl yp]);have xx:exitDest K j.c b=exitDest K j.c w:=(by rw[l5 K j.c g o,gl yp]);obtain⟨x,cx,ax⟩:=(ih a ea).1 f z (λp hp m e=>r p hp (m.trans ea.le) (e.trans xy));obtain⟨y,cy,xz⟩:=(ih b eb).1 g z (λp hp m e=>r p hp (m.trans eb.le) (e.trans xx));refine⟨_,.join cx cy,?_⟩;rw[aj.jQ K bO,aj.B4 K bO op];simp only[op,gJ];change aj.hI K a|||aj.hI K b=(aj.raw K a|||aj.raw K b)|||(x|||y);rw[ax,xz];ac_rfl}}
  . intro y1 z r;by_cases bO:w∈D.c;{exact⟨0,.zero,by simp[aj.vZ K bO]⟩};by_cases i6:w∈cT K;{have wo:w∈z:=(by apply r w i6 le_rfl;cases v0:l;{left;refine⟨E rfl,?_⟩;have e:exitDest K j.c w=some w:=(by rw[exitDest,WellFounded.fix_eq];simp[y1]);obtain⟨c,_,xs,xv⟩:=kS K j.c e;exact⟨c,xs,xv⟩};{right;exact⟨rfl,y1,E rfl⟩});exact⟨_,.prev (Q7 ⟨_,wo,rfl⟩),(aj.n3 K w).symm⟩};let a:=(aj.i9 K w).1;let b:=(aj.i9 K w).2;have ea:a<w:=(aj.j3 K bO).1;have eb:b<w:=(aj.j3 K bO).2;have n:a∈D.aW w:=(by rw[aj.i0 K bO];exact Qt _ _);have o:b∈D.aW w:=(by rw[aj.i0 K bO];exact Qs (Qk _));cases op:D.bT w;{exfalso;have vc:=Dt K bO false;rw[op,fR dS] at vc;have Q:=(je K bO false).not.mp i6;simp only[op,true_and,not_or,not_not] at Q;rw[Q.1,Q.2] at vc;exact y1 vc}
    . have xp:fpt K w=fpt K a|||fpt K b:=vp K bO op
      have zv:∀(s t:Fin N)(es:s<w)(ws:s∈D.aW w)(q:fpt K w=fpt K s|||fpt K t)
       (Z:(s=a/\t=b)\/(s=b/\t=a)),
       ∃x,aU (z.map (aj.hI K)) x/\aj.hI K s=aj.raw K s|||x:=by
       intro s t es ws q Z;have wp:∀c,(fpt K s).testBit c=true->(fpt K w).testBit c=true:=λc hc=>by rw[q,fj,hc,fT]
       by_cases xa:fpt K s=0
       . have e:exitDest K j.c s=some w:=by rw[l5 K j.c xa ws,fR y1]
         exact (ih s es).1 xa z (λp hp m vu=>by
          have va:exitDest K j.c p=some w:=vu.trans e
          have u0:fpt K p=0:=by
           by_contra yb
           have vt:exitDest K j.c p=some p:=(by rw[exitDest,WellFounded.fix_eq];simp[yb]);rw[vt] at va;injection va with ep;exact absurd ep (ne_of_lt (lt_of_le_of_lt m es))
          obtain⟨c,_,xs,xv⟩:=kS K j.c va
          exact r p hp (m.trans es.le) (E ⟨L u0,c,xs,xv⟩))
       . exact (ih s es).2 xa z (λp hp m vd=>by
          apply r p hp (m.trans es.le);rcases vd with⟨u1,c,xs,xv⟩|⟨v0,yb,vr⟩;{exact E ⟨u1,c,xs,wp c xv⟩}
          . right;refine⟨v0,yb,?_⟩;rcases vr with zs|⟨u,v1,wj,w0,ys,yy,tt,vs⟩
            . by_cases v2:fpt K t=0;{left;rw[q,v2,zs];apply dy;intro k;simp}
              . right;have yz:w∈rB K:=(by rcases Z with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact j.cX w bO op xa v2};{exact j.cX w bO op v2 xa});have wi:p<w:=lt_of_le_of_lt m es;have y2:fpt K s≠fpt K w/\fpt K t≠fpt K w:=(by obtain⟨_,_,V,d⟩:=(vR yz).2;rcases lP K bO (aj.i0 K bO) false with⟨vk,vg⟩|⟨vi,vh⟩;{simp only[fo] at vk vg;rcases Z with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact⟨by simpa[m8,<- vk] using V,by simpa[m8,<- vg] using d⟩};{exact⟨by simpa[m8,<- vg] using d,by simpa[m8,<- vk] using V⟩}};{simp only[fo] at vi vh;rcases Z with⟨rfl,rfl⟩|⟨rfl,rfl⟩;{exact⟨by simpa[m8,<- vi] using d,by simpa[m8,<- vh] using V⟩};{exact⟨by simpa[m8,<- vh] using V,by simpa[m8,<- vi] using d⟩}});obtain⟨c,_,vw⟩:=x0 v0 p hp yb;have wb:(fpt K w&&&fpt K p)=fpt K p:=(by apply dy;intro k;rw[f0,q,fj,zs];cases (fpt K p).testBit k<;>cases (fpt K t).testBit k<;>rfl);have wa:fpt K t=fpt K w^^^fpt K p:=uu vw (zs▸q.symm) y2.2;exact⟨w,yz,wi,Ne.symm (zs▸y2.1),wb,Nat.and_self _,t,wa⟩
            . right
              have wg:(fpt K u&&&fpt K w)=fpt K u:=by apply dy;intro k;rw[f0];have hk:=gK (·.testBit k) yy;rw[f0] at hk;cases vm:(fpt K u).testBit k;{rfl};{rw[vm,fF] at hk;rw[wp k hk];rfl}
              exact⟨u,v1,wj,w0,ys,wg,tt,vs⟩)
      obtain⟨x,cx,ax⟩:=zv a b ea n xp (E ⟨rfl,rfl⟩);obtain⟨y,cy,xz⟩:=zv b a eb o (xp.trans (Qq _ _)) (L ⟨rfl,rfl⟩);refine⟨_,.join cx cy,?_⟩;rw[aj.jQ K bO,aj.B4 K bO op];simp only[op,gJ];change aj.hI K a|||aj.hI K b=(aj.raw K a|||aj.raw K b)|||(x|||y);rw[ax,xz];ac_rfl
lemma oV {N:Nat}{D:au N}{S:D.aA}(K:aD S)(r:∀w:Fin N,fpt K w=0->(w≠S.output->D.R w=1)/\(w=S.output->D.R w=0))(z:Bool)(y:Y Nat)(v:Nat)(j:Y (Fin N))(a:Nat):a∈b (J K.bi).length y v (j.map (exitTag2 K r z)) (j.map (aj.hI K))<->∃p∈j,(∃c,exitTag2 K r z p=some c/\(if c==(J K.bi).length then y.contains v else v.testBit c)=true)/\aj.hI K p=a:=by
 induction j with
 |nil=>simp[b]
 |cons w x i=>
  cases k:exitTag2 K r z w with
  |none=>simp only[fB,k,b];rw[i];constructor;{rintro⟨p,n,s,q⟩;exact⟨p,dz w n,s,q⟩};{rintro⟨p,n,⟨c,s,l⟩,q⟩;rcases tR n with rfl|o;{rw[k] at s;cases s};{exact⟨p,o,⟨c,s,l⟩,q⟩}}
  |some c0=>
   simp only[fB,k,b];by_cases u:(if c0==(J K.bi).length then y.contains v else v.testBit c0)=true
   . have t:(if c0==(J K.bi).length then if y.contains v then aj.hI K w::b (J K.bi).length y v (x.map (exitTag2 K r z)) (x.map (aj.hI K)) else b (J K.bi).length y v (x.map (exitTag2 K r z)) (x.map (aj.hI K)) else if v.testBit c0 then aj.hI K w::b (J K.bi).length y v (x.map (exitTag2 K r z)) (x.map (aj.hI K)) else b (J K.bi).length y v (x.map (exitTag2 K r z)) (x.map (aj.hI K)))=
      aj.hI K w::b (J K.bi).length y v (x.map (exitTag2 K r z)) (x.map (aj.hI K)):=by
      cases m:(c0==(J K.bi).length)<;>simp only[m,gJ,dR,gI] at u ⊢<;>simp only[u,gJ]
     rw[t,fA,i];constructor;{rintro (rfl|⟨p,n,s,q⟩);{exact⟨w,dQ,⟨c0,k,u⟩,rfl⟩};{exact⟨p,dz w n,s,q⟩}};{rintro⟨p,n,⟨c,s,l⟩,q⟩;rcases tR n with rfl|o;{left;exact q.symm};{right;exact⟨p,o,⟨c,s,l⟩,q⟩}}
   . have t:(if c0==(J K.bi).length then if y.contains v then aj.hI K w::b (J K.bi).length y v (x.map (exitTag2 K r z)) (x.map (aj.hI K)) else b (J K.bi).length y v (x.map (exitTag2 K r z)) (x.map (aj.hI K)) else if v.testBit c0 then aj.hI K w::b (J K.bi).length y v (x.map (exitTag2 K r z)) (x.map (aj.hI K)) else b (J K.bi).length y v (x.map (exitTag2 K r z)) (x.map (aj.hI K)))=
      b (J K.bi).length y v (x.map (exitTag2 K r z)) (x.map (aj.hI K)):=by
      cases m:(c0==(J K.bi).length)<;>simp only[m,gJ,dR,gI] at u ⊢<;>simp only[tP u,dR,gI]
     rw[t,i];constructor;{rintro⟨p,n,s,q⟩;exact⟨p,dz w n,s,q⟩};{rintro⟨p,n,⟨c,s,l⟩,q⟩;rcases tR n with rfl|o;{rw[k] at s;injection s with e;subst e;exact absurd l u};{exact⟨p,o,⟨c,s,l⟩,q⟩}}
lemma qm {N:Nat}{D:au N}{S:D.aA}(K:aD S)(t:∀w:Fin N,fpt K w=0->(w≠S.output->D.R w=1)/\(w=S.output->D.R w=0))(z:Bool)(s:Y (Fin N))(a:Nat):a∈jg (s.map (exitTag2 K t z)) (s.map (aj.hI K))<->∃p∈s,exitDest K t p=none/\aj.hI K p=a:=by induction s with|nil=>simp[jg];|cons w q o=>{cases r:exitTag2 K t z w with|none=>simp only[fB,r,jg];have n:=(ju K t z w).mp r;rw[fA,o];constructor;{rintro (rfl|⟨p,u,y,x⟩);{exact⟨w,dQ,n,rfl⟩};{exact⟨p,dz w u,y,x⟩}};{rintro⟨p,u,y,x⟩;rcases tR u with rfl|v;{left;exact x.symm};{right;exact⟨p,v,y,x⟩}}|some _=>simp only[fB,r,jg];rw[o];constructor;{rintro⟨p,u,y,x⟩;exact⟨p,dz w u,y,x⟩};{rintro⟨p,u,y,x⟩;rcases tR u with rfl|v;{have:=(ju K t z p).mpr y;rw[r] at this;cases this};{exact⟨p,v,y,x⟩}}}
lemma uf {N:Nat}{D:au N}{S:D.aA}(K:aD S){Z:Y (Nat×Nat)}(f:TightP123 K Z)(z:Bool)(u:Y Nat)(k:z=true->∀p∈cT K,fpt K p≠0->∃c<(J K.bi).length,fpt K p=2^c)(q:z=true->∀w∈cT K,∀s∈[(hY K w).1,(hY K w).2],∀p∈cT K,fpt K p≠0->tQ K p s->u.contains (fpt K s)=true)(d:Y (Fin N))(all:∀w∈d,w∈cT K)(g:d.Pairwise (. > ·))(m:∀w∈d,∀j∈cT K,j<w->j∈d):ExitGenerated (J K.bi).length u (d.map (kt K)) (d.map (exitTag2 K f.c z)) (d.map (aj.hI K)):=by
 induction d with
 |nil=>exact .nil
 |cons w t ih=>
  have n:=all w dQ;have o:w∉D.c/\D.bT w=false/\(aj.raw K (aj.i9 K w).1≠0\/aj.raw K (aj.i9 K w).2≠0):=(by simpa[aj.cT] using n);obtain⟨y1,yy⟩:=Qw.mp g;have cP (j:Fin N)(hj:j∈cT K)(lt:j<w):j∈t:=by rcases tR (m w dQ j hj lt) with eq|yz;{exact (lt.ne eq).elim};{exact yz}
  have V:=ih (λv hv=>all v (dz w hv)) yy (λv hv j hj xa=>cP j hj (xa.trans (y1 v hv)));have left:=(pv K o.1).1;have right:=(pv K o.1).2
  have r:∀s (es:s<w)(yb:s∈[(hY K w).1,(hY K w).2]),
   ∃x,aU (jt (J K.bi).length u (fpt K s) (t.map (exitTag2 K f.c z)) (t.map (aj.hI K))) x/\
    aj.hI K s=aj.raw K s|||x:=by
   intro s es yb;by_cases Q:fpt K s=0;{have h:(fpt K s==0)=true:=gE.mpr Q;obtain⟨x,cx,sx⟩:=aj.vz K s t (λp hp zs=>cP p hp (lt_of_le_of_lt zs es));exact⟨x,by simpa[jt,h] using cx,sx⟩}
   . have h:(fpt K s==0)=false:=dJ.mpr Q;let zv:=t.filter λp=>match exitTag2 K f.c z p with|some c=>if c==(J K.bi).length then u.contains (fpt K s) else (fpt K s).testBit c|none=>false
     obtain⟨x,cx,sx⟩:=(ml K f z k s).2 Q zv (λp hp zs zz=>by
      apply Q8;refine⟨cP p hp (lt_of_le_of_lt zs es),?_⟩;rcases zz with⟨xp,c,xv,xy⟩|⟨y2,b,yp⟩
      . have l:exitTag2 K f.c z p=some c:=by
         unfold exitTag2;rcases xp with rfl|wf<;>simp[*]
        have xx:c≠(J K.bi).length:=by
         have ys:=pp K f.c p;rw[xv] at ys;rcases tR ys with h0|hm;{cases h0}
         . obtain⟨c',xz,xs⟩:=wA hm
           injection xs with e;subst e;exact ne_of_lt (Q4 xz)
        simp[l,dJ.mpr xx,xy]
      . have l:exitTag2 K f.c z p=some (J K.bi).length:=by
         unfold exitTag2;simp[y2,b]
        simp only[l,eQ,gJ]
        exact q y2 w n s yb p hp b yp)
     refine⟨x,?_,sx⟩;simp only[jt,h,dR,gI]
     exact cx.mono (λa ha=>by
      obtain⟨p,hp,rfl⟩:=wA ha;obtain⟨x0,i⟩:=Q5 hp
      cases ht:exitTag2 K f.c z p with
      |none=>simp[ht] at i
      |some c=>
       simp only[ht] at i
       exact (oV K f.c z u _ t _).mpr ⟨p,x0,⟨c,ht,i⟩,rfl⟩)
  obtain⟨x,wa,ax⟩:=r (hY K w).1 left (by simp);obtain⟨y,w0,wb⟩:=r (hY K w).2 right (by simp);have bP:=rz K o.1 o.2.1;rw[ax,wb] at bP;simp only[fB,kt,bP];exact ExitGenerated.gate V wa w0
lemma vP {N:Nat}{D:au N}{S:D.aA}(K:aD S)(r:∀w:Fin N,fpt K w=0->(w≠S.output->D.R w=1)/\(w=S.output->D.R w=0))(z:Bool)(s:Y (Fin N))(all:∀w∈s,w∈cT K):fP (jM (J K.bi).length z) (s.map (kt K)) (s.map (exitTag2 K r z)):=by induction s with|nil=>exact .nil;|cons w k i=>have t:=all w dQ;obtain⟨q,j,_⟩:=(vR t).2;have y:fpt K w=fpt K (hY K w).1&&&fpt K (hY K w).2:=vy K q j;refine List.Forall₂.cons ?_ (i λv h=>all v (dz w h));unfold jM kt;dsimp only;by_cases x:fpt K (hY K w).1&&&fpt K (hY K w).2=0;{have p:fpt K w=0:=y.trans x;simp only[x,ne_eq,not_true_eq_false,gI];unfold exitTag2;simp[p,pp K r w]};{have u:fpt K w≠0:=y.symm▸x;simp only[x,ne_eq,not_false_eq_true,gJ];cases z;{simp only[dR,gI];have o:exitDest K r w=some w:=(by rw[exitDest,WellFounded.fix_eq];simp[u]);obtain⟨c,m,n,l⟩:=kS K r o;exact⟨c,m,by simp[exitTag2,n],y▸l⟩};{simp[exitTag2,u]}}
lemma t8 {N:Nat}{D:au N}{S:D.aA}(K:aD S){u:Y (Nat×Nat)}(v:TightP123 K u)(z:Bool)(y:z=true->∀p∈cT K,fpt K p≠0->∃c<(J K.bi).length,fpt K p=2^c):aU (jg ((aj.lH K).map (exitTag2 K v.c z)) ((aj.lH K).map (aj.hI K))) jl:=by
 let w:=(aj.lH K).filter λp=>(exitTag2 K v.c z p).isNone
 obtain⟨x,l,n⟩:=(ml K v z y S.output).1 (mD K) w (λp o _ hdest=>by
  have t:exitDest K v.c p=none:=hdest.trans (xg K v.c);have r:exitTag2 K v.c z p=none:=(ju K v.c z p).mpr t
  exact Q8 ⟨by simpa[aj.lH] using o,by simp[r]⟩)
 rw[aj.y0,aj.rU,gt] at n;rw[show jl=16402689717 from rfl,n]
 exact l.mono (λa m=>by
  obtain⟨p,o,rfl⟩:=wA m;obtain⟨q,s⟩:=Q5 o;have r:exitTag2 K v.c z p=none:=Option.isNone_iff_eq_none.mp s
  exact (qm K v.c z _ _).mpr ⟨p,q,(ju K v.c z p).mp r,rfl⟩)
def ky (e:Nat×Y hQ):Bool:=ag.kV e.1 [] false e.2
lemma xf {N:Nat}{D:au N}{S:D.aA}(K:aD S){r:Y (Nat×Nat)}(k:TightP123 K r){t:Y Nat}{z:Bool}{x:Y hQ}(q:x.Perm ((aj.lH K).map (kt K)))(y:z=true->∀p∈cT K,fpt K p≠0->∃c<(J K.bi).length,fpt K p=2^c)(u:z=true->∀w∈cT K,∀s∈[(hY K w).1,(hY K w).2],∀p∈cT K,fpt K p≠0->tQ K p s->t.contains (fpt K s)=true)(l:ag.kV (J K.bi).length t z x=true):False:=by have n:=uf K k z t y u (aj.lH K) (λw m=>by simpa[aj.lH] using m) (cT K).sortedGT_sort.pairwise (λ_ _ j hj _=>by simpa[aj.lH] using hj);have o:=vP K k.c z (aj.lH K) (λw m=>by simpa[aj.lH] using m);have v:((aj.lH K).map (kt K)).reverse.Perm x:=(et _).trans q.symm;exact ag.nE v l o n (t8 K k z y)
open G4 G4.a9 G4.ad G4.a8 Target ag
def G8:Y (Nat×Y hQ):=[(7,[((Gu,Gh),(32,64)),((Gq,68719455935),(2,121)),Gz,((Gi,Gx),(9,112))])]
def Dv:Y (Nat×Y hQ):=[(7,[((Gu,47239315455),(32,75)),((Gq,Gi),(2,9)),Gz,((Go,68463823920),(11,80))])]
def G7:Y (Nat×Y hQ):=[(7,[((Gu,Gh),(32,64)),((Gq,Gx),(2,112)),Gz,((Gi,68484538353),(9,114))]),(8,[((Gv,Gh),(113,128)),((Gk,Gw),(82,13)),((12871054079,Gj),(69,40))]),(9,[((Gv,Gh),(19,256)),((Gk,68705362623),(74,37)),((12871270399,Gj),(15,176))]),(8,[((Gk,68705362623),(82,41)),((12871270399,Gj),(27,36)),((20736458751,Gh),(7,128))]),(7,[((1107042241,Gr),(34,73)),Gz,((Go,Gx),(11,112))]),(7,[((Gv,Gh),(35,64)),((Gk,Gw),(6,25)),((Go,Gj),(11,48))])]
def G6:Y (Nat×Y hQ):=[(7,[((Gq,Gi),(2,9)),Gz,((Go,Gj),(11,48)),((12884688895,Gh),(43,64))]),(7,[((Gu,Gh),(32,64)),((Gq,Gi),(2,9)),Gz,((Go,Gx),(11,112))]),(8,[((Gv,Gh),(35,128)),((Gk,Gw),(82,13)),((Go,Gj),(7,40))]),(8,[((Gv,Gh),(35,128)),((Gk,Gw),(82,13)),((12871270399,Gj),(23,40))])]
def sw:Y (Nat×Y hQ):=G8++Dv++G7++G6
lemma DA:G8.all ky=true:=by decide +kernel
lemma Dz:Dv.all ky=true:=by decide +kernel
lemma Dy:G7.all ky=true:=by decide +kernel
lemma Dx:G6.all ky=true:=by decide +kernel
lemma Ek:sw.all ky=true:=by simp only[sw,List.all_append,Qv,DA,Dz,Dy,Dx]
def lx (m:aM)(n:Nat)(z:Y (Nat×Nat)):Bool:= !kZ 5 n z&&sw.contains (n,mN m z)
lemma sY {N:Nat}{D:au N}{S:D.aA}(K:aD S)(w:S.bQ≤6){q:Y H}(R:aJ K q)(v:lx K.bi (J K.bi).length (nk (kA K (R.n++R.D)))=true):False:=by unfold lx at v;obtain⟨y,t⟩:=vB v;have x:kZ 5 (J K.bi).length (nk (kA K (R.n++R.D)))=false:=(by simpa using y);have o:=x7 K R w x;let s:=R.n++R.D;have z:(mN K.bi (nk (kA K s))).Perm ((aj.lH K).map (kt K)):=(by have n:=te K s R.cT;have r:=R.S.map (kt K);simp only[fW] at r;exact n.trans r);have p:=dp.mp t;have u:=uL Ek _ p;exact xf K o z (λh=>by cases h) (λh=>by cases h) u
def Bc (m:aM)(u:Nat)(y:aO)(n R:Nat)(z:Y (Nat×G))(v:Y (Nat×Nat)):Bool:=let w:=yd R z;match kZ 6 n w with|false=>true|true=>match ag.xw v with|false=>true|true=>let x:=EB n R z;match Dk n u y x with|false=>true|true=>match Dh n u y x with|false=>true|true=>match BZ (phys m x) with|true=>true|false=>lx m n w
def Cl (m:aM)(u:Nat)(z:aO)(n o:Nat)(k s:Bool)(g:Y Nat)(v:Y (Nat×Nat×Nat×Y Nat))(y:Nat):Bool:=
 let R:=o+y;let w:=(1<<<R)-1
 match xC u y v with
 |none=>true
 |some p=>
  let l:=Er w z p
  if l.any List.isEmpty then true
  else let x:=El (zI 0 l);let r:=v.map λt=>if blt y t.2.2.1 then y else t.2.2.1
   match hU g R y r x with
   | (h,j,i)=>
    if (j&&&w) !=w then true
    else if blt i y then true
    else let Dv:=sub y 1;let q:=if ble 2 y then (1<<<Dv)-1 else 0
     DQ s z k w o y Dv (Bc m u z n R)
      h [] (fm R (0,0)) 0 w w q
def xo (y:G)(z:Nat):Prop:=∀j,(y.n.testBit j=true\/y.c.testBit j=true)->j<z
lemma tk (y:Bool)(x:Nat):∀z,n4 y x z 0=n4 y 0 z 0
|[]=>rfl
|m::z=>by unfold n4;rw[tk y x z]
lemma tj (V:Bool):∀(s:Y Nat)(l:G),l∈n4 V 0 s 0->xo l s.length
|[],l,y,j,t=>by simp only[n4,uK,dT] at y;subst y;rcases t with h|h<;>simp at h
|m::s,l,y,j,t=>by
  have Z:∀(x k:Nat),(add x x).testBit (k+1)=x.testBit k:=λx k=>by rw[show add x x=2*x by change x+x=2*x;omega,eO,Nat.mul_div_right _ (by decide)]
  have n:∀(x k:Nat),(Nat.succ (add x x)).testBit (k+1)=x.testBit k:=λx k=>by rw[show Nat.succ (add x x)=2*x+1 by change x+x+1=2*x+1;omega,eO];congr 1;omega
  have v:∀{f:Y G->Y G->Y G}{a i:Y G},
   (∀z∈a,xo z s.length)->(∀z∈i,xo z (s.length+1))->
   (f=Em\/f=DM\/f=Dm\/f=Dl)->∀z∈f a i,xo z (s.length+1):=by
   intro f a i e d hf
   have y:∀{w:G}{z:G},xo w s.length->(∀k,z.n.testBit (k+1)=w.n.testBit k)->(∀k,z.c.testBit (k+1)=w.c.testBit k)->xo z (s.length+1):=λg zv N k hk=>by
    cases k with
    |zero=>omega
    |succ k'=>rw[zv,N] at hk;exact eS (g k' hk)
   induction a with
   |nil=>rcases hf with rfl|rfl|rfl|rfl<;>exact d
   |cons w ws q=>
    intro z hz;have p:=λu hu=>e u (dz _ hu);have g:=e w dQ
    rcases hf with rfl|rfl|rfl|rfl <;>
     rcases tR hz with rfl|o
    . exact y g (Z _) (Z _)
    . exact q p z o
    . exact y g (n _) (Z _)
    . exact q p z o
    . exact y g (Z _) (n _)
    . exact q p z o
    . exact y g (n _) (n _)
    . exact q p z o
  have q:=tj V s;have r:∀z∈([]:Y G),xo z (s.length+1):=λ_ h=>by cases h
  unfold n4 at y;dsimp only at y;cases h0:beq (land m 1) 0<;>rw[h0] at y;{exact v q r (E rfl) l y j t};{cases y1:beq (land m 14) 0<;>rw[y1] at y;{let Q:=match beq (land m 8) 0 with|true=>[]|false=>Dl (n4 V 0 s 0) [];have c:∀z∈Q,xo z (s.length+1):=(by dsimp only[Q];cases beq (land m 8) 0;{exact v q r (L (L (L rfl)))};{exact r});let a2:=match beq (land m 4) 0 with|true=>Q|false=>Dm (n4 V 0 s 0) Q;have b:∀z∈a2,xo z (s.length+1):=(by dsimp only[a2];cases beq (land m 4) 0;{exact v q c (L (L (E rfl)))};{exact c});cases zz:beq (land m 2) 0<;>rw[zz] at y;{exact v q b (L (E rfl)) l y j t};{exact b l y j t}};{cases y}}
def nP (u:Bool)(t:aO)(n:Bool):Y (Nat×Y G)->Y (Nat×G)->Nat->Nat->Bool
|[],_,_,_=>false
|(v,o)::q,y,r,s=>o.all λp=>match (match u with|false=>true|true=>AX t v p y) with|false=>true|true=>let z:=n&&p.K;let w:=match z with|false=>r|true=>land r p.n;let x:=match z with|false=>s|true=>land s p.c;match (match z with|false=>true|true=>BG w x) with|false=>true|true=>nP u t n q ((v,p)::y) w x
def nQ (u:Nat)(w:aO)(r:Nat)(s y:Bool)(v:Y (Nat×Nat×Nat×Y Nat)):Bool:=let z:=v.filterMap λt=>match beq t.2.2.1 0 with|false=>none|true=>some (t.1,Aa u t.1 0 t.2.2.2 0);match z.any (λp=>p.2.isEmpty) with|true=>true|false=>let x:=sub (shiftLeft 1 r) 1;nP y w s z [] x x
lemma tU {n u R lo:Nat}{s:aO}{t:Y G}(c:t.length=n)(hM:∀v (i:v<n),t[v]'(c▸i)=jq n u s v (C R (t[v]'(c▸i))))(hR:∀ci∈t,(C R ci).length=R)(y2:yJ s (t.map (C R))=true)(xs:Di n u s (t.map (C R))=true):∀(o:Y (Nat×Y G)) (w:Y (Nat×G)) (k l:Nat),(∀p∈o,∃i:p.1<n,t[p.1]'(c▸i)∈p.2/\xo (t[p.1]'(c▸i)) lo)->(∀q∈w,∃i:q.1<n,t[q.1]'(c▸i)=q.2)->(∀j<lo,(∀q∈w,(decide (0<bM n u)&&q.2.K)=true->q.2.n.testBit j=true)->k.testBit j=true)->(∀j<lo,(∀q∈w,(decide (0<bM n u)&&q.2.K)=true->q.2.c.testBit j=true)->l.testBit j=true)->nP (!s.isEmpty) s (decide (0<bM n u)) o w k l=true->False:=by
 have xa:∀(b:Bool)(y z:Nat),
  (match b with|false=>y|true=>land y z)=(if b then y&&&z else y):=λb y z=>by cases b<;>rfl
 intro o
 induction o with
 |nil=>intro _ _ _ _ _ _ _ h;cases h
 |cons sd yp ih=>
  rcases sd with⟨v,xx⟩;intro w k l yz m yy ys ok;obtain⟨Z,a,zs⟩:=yz (v,xx) dQ;let x:=t[v]'(c▸Z);have zv:∀p∈yp,∃i:p.1<n,t[p.1]'(c▸i)∈p.2/\xo (t[p.1]'(c▸i)) lo:=λp hp=>yz p (dz _ hp);have V:∀q∈((v,x)::w),∃i:q.1<n,t[q.1]'(c▸i)=q.2:=(by intro q hq;rcases tR hq with rfl|xv;exact⟨Z,rfl⟩;exact m q xv);have xp:=vN c hM hR y2 Z rfl m;have yb:(match (!s.isEmpty) with|false=>true|true=>AX s v x w)=true:=by cases s.isEmpty;{exact xp};{rfl}
  have r:∀{fl:G->Bool}{fd:G->Nat}{Q:Nat},
   (∀j<lo,(∀q∈w,(decide (0<bM n u)&&fl q.2)=true->(fd q.2).testBit j=true)->Q.testBit j=true)->
   ∀j<lo,(∀q∈((v,x)::w),(decide (0<bM n u)&&fl q.2)=true->(fd q.2).testBit j=true)->
   (if decide (0<bM n u)&&fl x then Q&&&fd x else Q).testBit j=true:=by
   intro fl fd Q N j hj d;by_cases y1:(decide (0<bM n u)&&fl x)=true;{simp only[y1,gJ,f0,eA];exact⟨N j hj (λq hq hc=>d q (dz _ hq) hc),d (v,x) dQ y1⟩};{simp only[y1,dR,gI];exact N j hj (λq hq hc=>d q (dz _ hq) hc)}
  have e:=r (fl:=G.K) (fd:=G.n) yy;have f:=r (fl:=G.K) (fd:=G.c) ys;have zz:=wE c hM hR xs Z rfl m e f (λj _ h=>zs j h)
  have x0:(match decide (0<bM n u)&&x.K with
   |false=>true
   |true=>BG (match decide (0<bM n u)&&x.K with|false=>k|true=>land k x.n)
    (match decide (0<bM n u)&&x.K with|false=>l|true=>land l x.c))=true:=by
   cases hs:decide (0<bM n u)&&x.K;{rfl};{dsimp only[x] at hs;simpa[hs] using zz}
  unfold nP at ok;have g:=uL ok x a;dsimp only at g;rw[yb,x0] at g;dsimp only at g;rw[xa _ k x.n,xa _ l x.c] at g;exact ih ((v,x)::w) _ _ zv V e f g
lemma tV {n u ex R:Nat}{y:aO}{z:Y aI}{w:Y G}(N:R=(z++fm ex aI.empty).length)(e:w.length=n)(hM:∀v (hv:v<n),w[v]'(e▸hv)=jq n u y v (C R (w[v]'(e▸hv))))(hR:∀ci∈w,(C R ci).length=R)(Q:yJ y (w.map (C R))=true)(ys:Di n u y (w.map (C R))=true)(V:fP (·∈·) w (BD n u y (z++fm ex aI.empty) ((List.range n).map λv=>(v,iR n u y v)))):nQ u y z.length (decide (0<bM n u)) (!y.isEmpty)
 (((List.range n).map λv=>(v,iR n u y v)).map λ(v,c)=>let ms:=z.map (jD v);(v,c,c-hJ ms,ms))=false:=by
 subst N;let l:=(List.range n).map λv=>(v,iR n u y v)
 let q:=(l.map λ(v,c)=>let ms:=z.map (jD v);(v,c,c-hJ ms,ms)).filterMap λt=>
  match beq t.2.2.1 0 with|false=>none|true=>some (t.1,Aa u t.1 0 t.2.2.2 0)
 have zs:∀p∈q,∃hv:p.1<n,w[p.1]'(e▸hv)∈p.2/\xo (w[p.1]'(e▸hv)) z.length:=by
  intro p hp;obtain⟨t,f,o⟩:=dU.mp hp;obtain⟨⟨v,c⟩,i,rfl⟩:=wA f;obtain⟨v',yp,d⟩:=wA i;have k:v<n:=(by cases d;exact Q4 yp);have hc:c=iR n u y v:=(by cases d;rfl);dsimp only at o;cases hz:beq (c-hJ (z.map (jD v))) 0<;>rw[hz] at o;{cases o}
  . cases o;have s:w[v]'(e▸k)∈Dc n u y v (z++fm ex aI.empty) (iR n u y v):=(by have yb:v<w.length:=e▸k;have y2:v<(BD n u y (z++fm ex aI.empty) l).length:=(by simp[BD,l,k]);have y1:=List.forall₂_iff_get.mp V |>.2 v yb y2;simpa[BD,l] using y1);have zz:(z++fm ex aI.empty).map (jD v)=z.map (jD v)++fm ex 15:=(by rw[ff,List.map_replicate,yI]);have xp:∀m∈z.map (jD v),m<16:=λm hm=>by obtain⟨tg,_,rfl⟩:=wA hm;exact zr v tg
    have x0:hJ (z.map (jD v))≤ iR n u y v:=(by by_contra yz;have zv:=i3 (!u.testBit v) ex (z.map (jD v)) (iR n u y v) (Nat.lt_of_not_ge yz);unfold Dc at s;rw[zz,zv] at s;cases s);have a:iR n u y v-hJ (z.map (jD v))=0:=hc▸Q0 hz;have g:Aa u v 0 (z.map (jD v)) 0=Dc n u y v (z++fm ex aI.empty) (iR n u y v):=(by unfold Aa Dc;rw[G4.ad.u,<- tk (!u.testBit v) ex,<- a,oo (!u.testBit v) ex _ (iR n u y v) xp x0,<- zz]);have r:w[v]'(e▸k)∈Aa u v 0 (z.map (jD v)) 0:=g.symm▸s;refine⟨k,r,λj Z=>?_⟩;have xa:=tj (!u.testBit v) (z.map (jD v)) (w[v]'(e▸k)) (by unfold Aa at r;rwa[G4.ad.u] at r) j Z;simpa using xa
 have yy:q.any (λp=>p.2.isEmpty)=false:=(by rw[List.any_eq_false];intro p hp;obtain⟨hv,r,_⟩:=zs p hp;cases hd:p.2 with|nil=>rw[hd] at r;cases r|cons _ _=>simp);apply tP;intro x;unfold nQ at x;dsimp only at x;change (match q.any (λp=>p.2.isEmpty) with|true=>true|false=>_)=true at x;rw[yy] at x;dsimp only at x;have b:∀j<z.length,(sub (shiftLeft 1 z.length) 1).testBit j=true:=λj Z=>CW Z;exact tU e hM hR Q ys q [] _ _ zs (λ_ h=>by cases h) (λj Z _=>b j Z) (λj Z _=>b j Z) x
def D7 (m:aM)(u:Nat)(arcs:aO)(n:Nat)(y:Y (Nat×Nat))(s:Bool)(l:Y Nat)(o:Y H):Bool:=
 let z:=o.map (pK n arcs)
 if z.any (λt=>t.K&&&t.c !=0||t.D&&&t.n !=0) ||
  y.any (λ(v,c)=>yu z v>c) then true
 else
  let p:=(y.map (λ(v,c)=>c-yu z v)).sum;let q:=z.length;let x:= !arcs.isEmpty;let w:=y.map λ(v,c)=>let r:=z.map (jD v);(v,c,c-hJ r,r);match nQ u arcs q s x w with|true=>true|false=>(List.range (p+1)).all (Cl m u arcs n q s x l w)
def Et (m:aM)(u:Nat)(arcs:aO)(z:Y H):Bool:=let n:=(J m).length;D7 m u arcs n ((List.range n).map (λv=>(v,iR n u arcs v))) (decide (0<bM n u)) (jv m) z
lemma Bj {x:Y (Nat×G)}{u:Y (Nat×Y G)}(h:fP (λp d=>p.1=d.1/\p.2∈d.2) x u):∀z (y:z<x.length)(v:z<u.length),(x[z]'y).1=(u[z]'v).1:=by induction h with|nil=>intro _ y _;cases y;|cons w _ t=>{intro z y v;cases z with|zero=>exact w.1;|succ j=>exact t j (df y) (df v)}
lemma z8 {m:aM}{u:Nat}{arcs:aO}{qs:Y H}(ok:Et m u arcs qs=true){ex:Nat}{z:Y (Y Nat)}(q:(let s:=qs.map (pK (J m).length arcs);
 s.any (λt=>t.K&&&t.c !=0||t.D&&&t.n !=0) ||
 ((List.range (J m).length).map λv=>(v,iR (J m).length u arcs v)).any (λ(v,c)=>yu s v>c))=false)
 (s2:ex<(((List.range (J m).length).map λv=>(v,iR (J m).length u arcs v)).map (λ(v,c)=>c-yu (qs.map (pK (J m).length arcs)) v)).sum+1)
 (wg:z∈vM (qs.map (pK (J m).length arcs)++fm ex aI.empty) ((List.range (J m).length).map λv=>(v,iR (J m).length u arcs v)))
 (va:yJ arcs z=true)
 (tf:Eo (qs.map (pK (J m).length arcs)++fm ex aI.empty).length z=true)
 (vm:EO (J m).length u arcs z=true)
 (vi:Di (J m).length u arcs z=true)
 (u1:kZ 6 (J m).length (nk z)=true)
 (vu:ag.kH (phys m z)=true)
 (vc:0<(qs.map (pK (J m).length arcs)).length+ex)
 (u3:∀k<ex-1,
  let n:=(J m).length;let s:=qs.map (pK n arcs);let y:=s++fm ex aI.empty;let x:=(List.range n).map λv=>(v,iR n u arcs v);let vs:=(El (zI 0 (Er ((1<<<y.length)-1) arcs (BD n u arcs y x)))).map Prod.fst
  lZ (vs.map λv=>(z.getD v []).getD (s.length+k) 0)
   (vs.map λv=>(z.getD v []).getD (s.length+k+1) 0)=true) :
 (BZ (phys m z)||lx m (J m).length (nk z))=true:=by
 unfold Et D7 at ok;dsimp only at ok q;simp only[q,dR,gI] at ok;let n:=(J m).length;let s:=qs.map (pK n arcs);let lo:=s.length;let y:=s++fm ex aI.empty;let x:=(List.range n).map (λv=>(v,iR n u arcs v));have wj:lo+ex=y.length:=(by simp[y,lo]);obtain⟨h,ua,r,tp,hR,zv⟩:=DU (n:=n) (u:=u) (arcs:=arcs) wg (by intro vk xv;simp only[fO,fk] at xv;obtain⟨v,_,rfl⟩:=xv;rfl);have Z:h.length=n:=by simpa[x] using ua
 have hM:∀v (hv:v<n),h[v]'(Z▸hv)=jq n u arcs v (C y.length (h[v]'(Z▸hv))):=by
  intro v hv;have vh:v<x.length:=by simpa[x] using hv
  have:=tp v vh;have uh:(x[v]'vh).1=v:=(by simp[x]);rw[uh] at this;exact this
 have vb:yJ arcs (h.map (C y.length))=true:=r.symm▸va;have wf:Eo y.length (h.map (C y.length))=true:=r.symm▸tf;have sm:EO n u arcs (h.map (C y.length))=true:=r.symm▸vm;have wb:Di n u arcs (h.map (C y.length))=true:=r.symm▸vi;have ys:ag.kH (phys m (h.map (C y.length)))=true:=r.symm▸vu;have vt:=tV rfl Z hM hR vb wb zv;rw[vt] at ok;dsimp only at ok;have g:=uL ok ex (vA s2);unfold Cl at g;dsimp only at g;have wp:=FK Z hM hR vb zv;have xp:∀vk∈x,vk.2=iR n u arcs vk.1:=(by intro vk xv;obtain⟨v,_,rfl⟩:=wA xv;rfl);have u0:=vG xp zv;rw[u0] at g;dsimp only at g;rw[wj] at g;rw[FM wp] at g;simp only[dR,gI] at g;let w:=El (zI 0 (Er ((1<<<y.length)-1) arcs (BD n u arcs y x)));let ws:=x.map λ(v,c)=>let ms:=s.map (jD v);(v,c,c-hJ ms,ms);let mps:=ws.map λt=>if blt ex t.2.2.1 then ex else t.2.2.1;obtain⟨N,hP,o⟩:=FL (Fo wp 0) (sDp (zI 0 (Er ((1<<<y.length)-1) arcs (BD n u arcs y x))))
 have e:∀(cs:Y (Nat×Nat)) (xs:Y (Y Nat)),xs∈vM y cs->xs.length=cs.length:=by
  intro cs;induction cs with
  |nil=>intro xs hx;simp only[vM,dT] at hx;subst hx;rfl
  |cons c tl ih=>intro xs hx;simp only[vM,eD,fO] at hx;obtain⟨_,_,_,h2,rfl⟩:=hx;simp[ih _ h2]
 have zz:∀v (hv:v<n),z[v]'(by rw[<- r];simp[Z,hv])∈iB v y (iR n u arcs v):=by
  suffices ∀(cs:Y (Nat×Nat)) (xs:Y (Y Nat)) (hx:xs∈vM y cs)(i:Nat)(hi:i<xs.length),
   xs[i]'hi∈iB (cs[i]'(e cs xs hx▸hi)).1 y (cs[i]'(e cs xs hx▸hi)).2 by
   intro v hv
   have:=this x z wg v (by rw[<- r];simp[Z,hv])
   simpa[x] using this
  intro cs;induction cs with
  |nil=>intro xs hx i hi;simp only[vM,dT] at hx;subst hx;cases hi
  |cons c tl ih=>intro xs hx i hi;simp only[vM,eD,fO] at hx;obtain⟨sC,un,vg,v1,rfl⟩:=hx;cases i with|zero=>exact un;|succ j=>exact ih vg v1 j (df hi)
 have y2:∀p∈N,AA lo ex p.2.D≤mps.getD p.1 0:=by
  intro ⟨v,ci⟩ hp;obtain⟨j,hj,us,y1⟩:=DV (hP.mem_iff.mp hp);have hv:v=j:=(by omega);subst hv;have d:v<n:=Z▸hj
  have xa:C y.length ci=z[v]'(by rw[<- r];simp[Z,d]):=by
   have:(h.map (C y.length))[v]'(by simp[Z,d])=z[v]'(by rw[<- r];simp[Z,d]):=by congr 1
   rw[eE,y1] at this;exact this
  have yb:C y.length ci∈iB v y (iR n u arcs v):=(by rw[xa];exact zz v d);have v0:ci.D=pF (. !=0) (C y.length ci):=(by have:=hM v d;rw[y1] at this;exact gK G.D this);have xy:mps.getD v 0=(if blt ex (iR n u arcs v-hJ (s.map (jD v))) then ex else iR n u arcs v-hJ (s.map (jD v))):=(by rw[dB _ 0 (by simp[mps,ws,x,d])];simp[mps,ws,x]);rw[v0,xy];exact BQ yb
 have V:∀j<y.length,∃k ci,(k,ci)∈N/\ci.D.testBit j=true:=(by intro j hj;obtain⟨c,hc,tc⟩:=eC.mp (uL wf j (vA hj));rw[fO] at hc;obtain⟨ci,y1,rfl⟩:=hc;obtain⟨k,ub,w0⟩:=dP y1;have hl:(C y.length ci).length=y.length:=hR ci y1;have v0:ci.D=pF (. !=0) (C y.length ci):=(by have:=hM k (Z▸ub);rw[w0] at this;exact gK G.D this);exact⟨k,ci,hP.mem_iff.mpr (by simpa[w0] using E9 (k:=0) k ub),by rw[v0,th,gl (by omega)];exact tc⟩);have wv:((hU (jv m) y.length ex mps w).2.1&&&((1<<<y.length)-1))=(1<<<y.length)-1:=(by apply Dr;intro j hj;obtain⟨k,ci,v2,hb⟩:=V j hj;exact D6 o v2 j hb);have t2:ex≤(hU (jv m) y.length ex mps w).2.2:=(by have hb:=D5 (cw:=jv m) (R:=y.length) (lo:=lo) (ex:=ex) (mps:=mps) y2 o 0;rw[EX] at hb;have hz:AY lo ex (N.foldl (λa p=>a|||p.2.D) 0)=0:=(by apply CB;intro j hj;obtain⟨k,ci,v2,sb⟩:=V (lo+j) (by omega);rw[DP,f3];exact L (wB ⟨(k,ci),v2,sb⟩));rw[hz,fS] at hb;exact hb);have yp:blt (hU (jv m) y.length ex mps w).2.2 ex=false:=tP (λh'=>Nat.not_lt.mpr t2 (gD.mp h'));rcases hdn:hU (jv m) y.length ex mps w with⟨sp,sg,sh⟩;rw[hdn] at wv yp g;dsimp only at wv yp g;simp only[wv,bne_self_eq_false,dR,gI,yp] at g;have vd:DQ (!arcs.isEmpty) arcs (decide (0<bM n u)) ((1<<<y.length)-1) lo ex (sub ex 1) (Bc m u arcs n y.length) (hU (jv m) y.length ex mps w).1 [] (fm y.length (0,0)) 0 ((1<<<y.length)-1) ((1<<<y.length)-1) (if ble 2 ex then (1<<<(ex-1))-1 else 0)=true:=(by rw[hdn];exact g);have Q:∀j<y.length,(N.map λp=>jA p.2.n p.2.c j)=(w.map Prod.fst).map λv=>(z.getD v []).getD j 0:=by intro j hj;have yz:N.length=w.length:=o.length_eq;apply Qf;{simp[yz]};{intro f ty tx;simp only[eE];have l:f<N.length:=(by simpa using ty);have wo:f<w.length:=(by simpa using tx);have xz:(N[f]'l).1=(w[f]'wo).1:=Bj o f l wo;rw[<- xz];have tb:N[f]'l∈N:=eI _;obtain⟨k,hk,tt,y1⟩:=DV (hP.mem_iff.mp tb);have tw:(N[f]'l).1=k:=(by simpa using tt);have ts:k<n:=Z▸hk;rw[tw,<- r,dB _ [] (by simp[Z,ts]),eE,y1];change jA (N[f]'l).2.n (N[f]'l).2.c j=(qY y.length (N[f]'l).2.n (N[f]'l).2.c).getD j 0;rw[dB _ 0 (by simp[qY,hj])];simp only[qY,eE,dW,jA]}
 have yy:∀k<ex-1,(if ble 2 ex then (1<<<(ex-1))-1 else 0).testBit k=true->
  lZ (N.map λp=>jA p.2.n p.2.c (lo+k))
   (N.map λp=>jA p.2.n p.2.c (lo+k+1))=true:=by
  intro k hk _;rw[Q (lo+k) (by omega),Q (lo+k+1) (by omega)];exact u3 k hk
 have wa:0<y.length:=by change 0<lo+ex at vc;omega
 obtain⟨past,zs,b⟩:=FI (m:=m) (n:=n) (u:=u) (R:=y.length) (lo:=lo) (ex:=ex) (mps:=mps)
  rfl wa wj Z hP hM hR y2 vb wf wb ys
  (past:=[]) (tail:=N) (cur:=fm y.length (0,0)) rfl o (by simp)
  (λj _ k=>by simp) (λj _ k=>by simp)
  (λ_ hc=>by cases hc)
  (λj hj _=>CW hj) (λj hj _=>CW hj) yy vd
 have u2:EB n y.length past=z:=by
  rw[<- r];apply Qf;{simp[EB,Z]}
  . intro v t0 sq;have d:v<n:=(by simpa[EB] using t0);have ux:(v,h[v]'(Z▸d))∈past:=zs.mem_iff.mpr (by simpa using E9 (k:=0) v (Z▸d))
    have s1:fC v past=some (h[v]'(Z▸d)):=
     fCm ux (λc' sa=>by
      obtain⟨j,hj,us,hc⟩:=DV (zs.mem_iff.mp sa);have w0:j=v:=by omega
      subst w0;exact hc.symm)
    simp only[EB,eE,dW,s1];rfl
 have xx:0<n:=by
  by_contra h0;have x0:(J m).length=0:=by omega
  cases wi:m with|nil=>rw[wi] at x0;have sd:(J []).length=12:=(by decide);rw[sd] at x0;cases x0;|cons hd tl=>rw[wi] at x0;simp[J] at x0
 have vr:yd y.length past=nk z:=CL xx Z r zs hM hR;have ta:Dk n u arcs z=true:=EN vm;have t1:Dh n u arcs z=true:=EG vi;have tg:kZ 6 n (nk z)=true:=u1;have vw:ag.xw (yM (jv m) (h.map (C y.length)))=true:=ag.xZ (EY (by simp[Z,n]) ys);unfold Bc at b;dsimp only at b;rw[vr,tg,vw,u2,ta,t1] at b;dsimp only at b;cases hf:BZ (phys m z);{rw[hf] at b;exact dI.mpr (L b)};{exact dI.mpr (E rfl)}
def xN {N:Nat}{D:au N}{S:D.aA}(K:aD S)(z:Y Nat)(g:Fin N×Bool):Y Nat:=z.map λv=>if h:v<(J K.bi).length then i1 K g ⟨v,h⟩ else 0
lemma zl {N:Nat}{D:au N}{S:D.aA}(K:aD S)(s:S.bQ≤6){Q:Y H}(xp:lw (jV K s) Q)(ht:zA K.bi Q=true)(ha:Et K.bi K.P.W (im K) Q=true):False:=by
 obtain⟨R0⟩:=E1 K xp (λvi yy=>by
  obtain⟨v,hv,wo⟩:=eC.mp (ez.mp ht vi yy)
  exact⟨⟨v,fk.mp hv⟩,wo⟩)
 let n:=(J K.bi).length;let y:=Q.map (pK n (im K));let ex:=R0.D.length;let bS:=y++fm ex aI.empty;let y2:=(List.range n).map λv=>(v,iR n K.P.W (im K) v);let vs:=(El (zI 0 (Er ((1<<<bS.length)-1) (im K) (BD n K.P.W (im K) bS y2)))).map Prod.fst;let zz:(Fin N×Bool)->(Fin N×Bool)->Bool:=λa b=>lZ (xN K vs a) (xN K vs b);let z:=R0.D.insertionSort (λa b=>zz a b=true);have o:z.Perm R0.D:=List.perm_insertionSort _ _;have w:(R0.n++z).Perm (R0.n++R0.D):=o.append_left R0.n
 let R:aJ K Q:=
  { n:=R0.n
    D:=z
    V:=(w.map Prod.fst).nodup_iff.mpr R0.V
    S:=(w.map Prod.fst).trans R0.S
    cT:=λg hg=>R0.cT g (w.mem_iff.mp hg)
    cU:=R0.cU }
 have l:R.D.length=ex:=o.length_eq;have x:R.n.length=y.length:=(by have h1:=(R.cU (K.w 0)).length_eq;simp[y,h1]);have yz:clear K Q:=(by unfold clear Aq mM;rw[yD K xp,xe K s R];rfl);have p:(y.any (λt=>t.K&&&t.c !=0||t.D&&&t.n !=0) || y2.any (λ(v,c)=>yu y v>c))=false:=yz;have Z:=vW K R s;simp only[wt,eD,fk,f4,eA] at Z;obtain⟨ys,wb,e,zv,xx⟩:=Z;have m:∀c∈kA K (R.n++R.D),c.length=y.length+ex:=by intro c hc;simp only[kA,List.mem_ofFn] at hc;obtain⟨v,rfl⟩:=hc;simp[x,l]
 have i:ys=ex:=by
  have V:0<(J K.bi).length:=by
   by_contra h0;have d:(J K.bi).length=0:=by omega
   cases hm:K.bi with|nil=>rw[hm] at d;have vh:(J []).length=12:=(by decide);rw[vh] at d;cases d;|cons _ _=>rw[hm] at d;simp[J] at d
  have wj:(kA K (R.n++R.D))[0]'(by simp[kA,V])∈kA K (R.n++R.D):=eI _;have vw:=m _ wj;obtain⟨vm,vu,v2,_,vg,_⟩:=DU (n:=(J K.bi).length) (u:=K.P.W) (arcs:=im K) e (by intro vk xs;simp only[mM,fO,fk] at xs;obtain⟨v,_,rfl⟩:=xs;rfl);have va:((kA K (R.n++R.D))[0]'(by simp[kA,V])).length=(Aq K Q++fm ys aI.empty).length:=(by have wi:(kA K (R.n++R.D))[0]'(by simp[kA,V])∈vm.map (C (Aq K Q++fm ys aI.empty).length):=(by rw[v2];exact wj);obtain⟨ci,vc,wf⟩:=fO.mp wi;rw[<- wf];exact vg ci vc);rw[e3,dw] at va;have vr:(Aq K Q).length=y.length:=rfl;omega
 subst i;let rs:=R.n++R.D;let r:=kA K rs;have h:(aj.A9 K).Perm (phys K.bi r):=(by have pr:=yq K rs R.cT;have pg:=R.S.map (aj.kW K);simp only[fW] at pg;exact ((et _).trans pg.symm).trans pr.symm);have q:ag.kH (phys K.bi r)=true:=ag.qE K h;have yp:0<y.length+ex:=(by by_contra h0;have u0:y.length=0/\ex=0:=(by omega);have wv:R.n=[]:=List.eq_nil_of_length_eq_zero (by omega);have ws:R.D=[]:=List.eq_nil_of_length_eq_zero (by omega);have wp:rs=[]:=(by simp[rs,wv,ws]);have yb:phys K.bi r=[]:=(by unfold phys;rw[show r=kA K [] from by simp[r,wp]];have vb:((kA K []).head?.getD []).length=0:=(by cases hc:kA K [] with|nil=>rfl;|cons c cs=>have hm:c∈kA K []:=hc▸dQ;simp only[kA,List.mem_ofFn,List.map_nil] at hm;obtain⟨_,rfl⟩:=hm;rfl);simp[vb,zK]);rw[yb] at q;have v1:ag.kH []=false:=(by decide +kernel);rw[v1] at q;cases q);have v0:List.Pairwise (λa b=>zz a b=true) z:=(by have:Std.Total (λa b=>zz a b=true):=⟨λa b=>wQ (xN K vs a) (xN K vs b)⟩;have:IsTrans (Fin N×Bool) (λa b=>zz a b=true):=⟨λa b c h1 h2=>wP _ _ _ h1 h2⟩;exact List.pairwise_insertionSort _ _)
 have xy:∀k<ex-1,
  lZ (vs.map λv=>((kA K (R.n++R.D)).getD v []).getD (y.length+k) 0)
   (vs.map λv=>((kA K (R.n++R.D)).getD v []).getD (y.length+k+1) 0)=true:=by
  intro k hk;have vt:z.length=ex:=l;have wa:k<z.length:=(by omega);have w0:k+1<z.length:=(by omega);have wg:=List.pairwise_iff_getElem.mp v0 k (k+1) wa w0 (eU k)
  have y1:∀(j:Nat)(hj:j<z.length),
   (vs.map λv=>((kA K (R.n++R.D)).getD v []).getD (y.length+j) 0)=
   xN K vs (z[j]'hj):=by
   intro j hj;apply dM;intro v _;by_cases hv:v<(J K.bi).length;{simp only[fY hv];have vd:=oQ K (R.n++R.D) ⟨v,hv⟩;have xz:((R.n++R.D).map λg=>i1 K g ⟨v,hv⟩).length=y.length+z.length:=(by simp[R,x]);rw[vd,dB _ _ (by omega),eE,List.getElem_append_right (by omega)];simp[R,x]};{simp only[dite_eq_right hv];have xv:(kA K (R.n++R.D)).getD v []=[]:=dG _ _ (by simp[kA];omega);rw[xv];rfl}
  simp only[fI];rw[y1 k wa,y1 (k+1) w0];exact wg
 have x0:=z8 ha p wb e zv xx (uF K R s) (vS K R s) (zW K R s) q yp xy;by_cases f:BZ (phys K.bi r)=true;{exact wc K h f aOC};have xa:lx K.bi n (nk r)=true:=(by have zs:(BZ (phys K.bi r)||lx K.bi n (nk r))=true:=x0;simpa[f] using zs);exact sY K s R xa
def Ej (n6:aO):aO->aO->Y aO
|[],z=>if Bq z then [z.reverse] else []
|(v,w)::y,z=>
  let no:=Ej n6 y z
  if z.contains (w,v)||z.any (λp=>(p.2==v&& !(n6.contains (p.1,w)))||(p.1==w&& !(n6.contains (v,p.2))))
  then no
  else Ej n6 y ((v,w)::z)++no
lemma FO {a b:aO}(h:∀e,e∈a<->e∈b)(u:Bq a=true):Bq b=true:=by unfold Bq at u ⊢;rw[ez] at u ⊢;rintro⟨v,w⟩ hp;have z:=u (v,w) ((h (v,w)).mpr hp);simp only[eA,ed,e6,dp,ez,f3] at z ⊢;refine⟨λt=>z.1 (dp.mpr ((h _).mpr (dp.mp t))),?_⟩;rintro⟨x,y⟩ hq;rcases z.2 (x,y) ((h (x,y)).mpr hq) with t|s;{left;exact t};{right;exact (h _).mp s}
lemma FP {n6:aO}:∀(j t u:aO),u.Sublist j->Bq (t.reverse++u)=true->(∀e∈t.reverse++u,e∈n6)->t.reverse++u∈Ej n6 j t:=by
 intro j
 induction j with
 |nil=>intro t u m q _;cases m;simp only[fc] at q ⊢;have zz:Bq t=true:=FO (λe=>eH) q;simp[Ej,zz]
 |cons e y1 ih=>
  rcases e with⟨v,w⟩;intro t u m q r;unfold Ej;dsimp only
  cases m with
  |cons _ hsub'=>have o:=ih t u hsub' q r;split;{exact o};{exact dq _ o}
  | cons_cons _ hsub'=>
   rename_i z;have i:(v,w)∈t.reverse++(v,w)::z:=dq _ dQ
   have zs:(t.contains (w,v)||t.any (λp=>(p.2==v&& !(n6.contains (p.1,w)))||(p.1==w&& !(n6.contains (v,p.2)))))=false:=by
    rw[e6];intro b;have s:=uL q;rcases dI.mp b with h1|h2
    . have V:(w,v)∈t.reverse++(v,w)::z:=dC _ (eH.mpr (dp.mp h1));have n:=vB (s (v,w) i);simp only[ed,e6] at n;exact n.1 (dp.mpr V)
    . obtain⟨⟨x,y⟩,hp,Q⟩:=eC.mp h2;have d:(x,y)∈t.reverse++(v,w)::z:=dC _ (eH.mpr hp);rcases dI.mp Q with N|c;{obtain⟨hy,l⟩:=vB N;have a:y=v:=gE.mp hy;have n:=vB (s (x,y) d);have f:=uL n.2 (v,w) i;rcases dI.mp f with h|o;{simp[a] at h};{have k:(x,w)∈n6:=r _ (dp.mp o);have g:n6.contains (x,w)=true:=dp.mpr k;rw[g] at l;cases l}};{obtain⟨hx,l⟩:=vB c;have Z:x=w:=gE.mp hx;have n:=vB (s (v,w) i);have f:=uL n.2 (x,y) d;rcases dI.mp f with h|o;{simp[Z] at h};{have k:(v,y)∈n6:=r _ (dp.mp o);have g:n6.contains (v,y)=true:=dp.mpr k;rw[g] at l;cases l}}
   simp only[zs,dR,gI];have zv:((v,w)::t).reverse++z=t.reverse++(v,w)::z:=(by simp only[ef,e8,dx]);rw[<- zv] at q r ⊢;exact dC _ (ih ((v,w)::t) z hsub' q r)
def DO (m:aM)(u:Nat):Y aO:=let n6:=n6 (J m).length (ro m true) (ro m false) u;Ej n6 n6 []
lemma Fe {N:Nat}{D:au N}{S:D.aA}(K:aD S):im K∈DO K.bi K.P.W:=by have w:=Ff K;unfold Dp at w;obtain⟨y,x⟩:=Q5 w;have z:=List.mem_sublists.mp y;unfold DO;dsimp only;simpa using FP _ [] (im K) z (by simpa using x) (λe v=>z.subset (by simpa using v))
def Df (n w:Nat):Y Nat:=(List.range n).map λi=>(w>>>(4*i))&&&15
def Dq (n:Nat)(y:Y Nat)(z:Nat):Bool:=(List.range n).all λi=>ble (y.getD i 0) ((z>>>(4*i))&&&15)
def vV:Nat->Y H->Y H
|_,[]=>[]
|z,c::y=>if z.testBit 0 then c::vV (z>>>1) y else vV (z>>>1) y
lemma tM:∀z (y:Y H) c,c∈vV z y->c∈y
|_,[],_,h=>by cases h
|z,a::as,c,h=>by unfold vV at h;split at h;{rcases tR h with rfl|x;{exact dQ};{exact dz _ (tM _ as c x)}};{exact dz _ (tM _ as c h)}
def uT (z:Y Nat):Nat->Nat->Y (Y H)->Bool
|_,_,[]=>true
|0,_,_::_=>false
|f+1,w,b::y=>
  let v:=w&&&15
  if ble (ad.CZ v b) (z.getD v 0) then false
  else uT z f (w>>>4) ((ad.CF v b).reverse.map Db++y)
lemma xF {z:Y Nat}(M:aG z):∀f w q,uT z f w q=true->∀b∈q,¬rq M b
|_,_,[],_,_,r=>by cases r
|0,_,_::_,h,_,_=>by cases h
|f+1,w,b0::q,h,b,r=>by
  unfold uT at h;dsimp only at h;split at h;{cases h}
  . rename_i u;rcases tR r with rfl|y
    . intro p;have x:0<sy z b (w&&&15):=(by have v:¬(ad.CZ (w&&&15) b≤z.getD (w&&&15) 0):=λt=>u (gF.mpr t);rw[ad.BB] at v;unfold sy;omega);obtain⟨c,o,s⟩:=xG M p x;exact xF M f (w>>>4) _ h (Db c) (dC _ (Q7 ⟨c,eH.mpr (ad.uW (w&&&15) b o),rfl⟩)) (oJ s)
    . exact xF M f (w>>>4) _ h b (dq _ y)
def Bu {i g:Y Nat}(M:aG i)(y:∀v,i.getD v 0≤g.getD v 0):aG g where
 side:=M.side
 c:=M.c
 cV:=λv w z x=>Nat.le_trans (M.cV v w z x) (y v)
lemma AK {i g:Y Nat}{M:aG i}{z:∀v,i.getD v 0≤g.getD v 0}{b:Y H}(h:rq M b):rq (Bu M z) b:=λc y=>let ⟨hb,cd,hp⟩:=h c y;⟨hb,cd,⟨hp.1,hp.2,hp.3,hp.4⟩⟩
abbrev o5:=Nat×Nat×Nat×Nat
def Eh (c:aM×Nat)(x:Y o5):Bool:=
 let n:=(J c.1).length;let r:=decide (0<bM n c.2);let p:=jv c.1;let g:=ro c.1 true;let z:=ro c.1 false;let y:=BP n g z c.2;let w:=Db y
 (x.all λu=>uT (Df n u.1) u.2.2.1 u.2.2.2 [vV u.2.1 w]) &&
 (let n6:=n6 n g z c.2
  (Ej n6 n6 []).all λa=>
   let s:=(List.range n).map (iR n c.2 a)
   x.any (λu=>Dq n s u.1) ||
   (let t:=(List.range n).map (λv=>(v,iR n c.2 a v))
    (zJ s y).all λq=>EF n q&&D7 c.1 c.2 a n t r p q))
lemma Fu {N:Nat}{D:au N}{S:D.aA}(K:aD S)(z:S.bQ≤6){o:Y o5}(h:Eh (K.bi,K.P.W) o=true):False:=by unfold Eh at h;dsimp only at h;obtain⟨u,t⟩:=vB h;have d:=uL t (im K) (Fe K);rcases dI.mp d with r|w;{obtain⟨s,k,l⟩:=eC.mp r;have m:=uL u s k;have y:∀v,((List.range (J K.bi).length).map (iR (J K.bi).length K.P.W (im K))).getD v 0≤(Df (J K.bi).length s.1).getD v 0:=(by intro v;by_cases j:v<(J K.bi).length;{have i:=uL l v (vA j);simp only[gF] at i;have b:(Df (J K.bi).length s.1).getD v 0=(s.1>>>(4*v))&&&15:=(by rw[Df,dB _ _ (by simp[j]),eE,dW]);rw[b];exact i};{rw[dG _ _ (by simp;omega)];exact go _});let g:=Bu (jV K z) y;have p:rq g (vV s.2.1 (Db (BP (J K.bi).length (ro K.bi true) (ro K.bi false) K.P.W))):=λc e=>AK (oJ (lN K z)) c (tM _ _ c e);exact xF g s.2.2.1 s.2.2.2 _ m _ dQ p};{obtain⟨q,f,n⟩:=uG (jV K z) (lN K z);have x:=vB (uL w q f);exact zl K z n x.1 x.2}
def h:Y (aM×Nat)->Y (Y o5)->Bool
|[],[]=>true
|c::y,v::z=>Eh c v&&h y z
|_,_=>false
lemma a {N:Nat}{D:au N}{S:D.aA}(K:aD S)(x:S.bQ≤6){w:Y (aM×Nat)}{y:Y (Y o5)}(q:h w y=true)(s:(K.bi,K.P.W)∈w):False:=by induction w generalizing y with|nil=>cases s;|cons c n p=>{cases y with|nil=>cases q;|cons v o=>{obtain⟨r,z⟩:=vB q;rcases tR s with t|u;{rw[<- t] at r;exact Fu K x r};{exact p z u}}}
def FQ (m:aM)(u:Nat)(a:aO)(y:Y H):Nat:=let n:=(J m).length;let z:=y.map (pK n a);let x:=(List.range n).map (λv=>(v,iR n u a v));(x.map (λ(v,c)=>c-yu z v)).sum
def G9 (m:aM)(u:Nat)(a:aO)(t:Y H)(e:Nat):Bool:=let n:=(J m).length;let r:=jv m;let x:=t.map (pK n a);let s:=x.length;let z:=(List.range n).map λv=>(v,iR n u a v);let y:=z.map λ(v,c)=>let w:=x.map (jD v);(v,c,c-hJ w,w);Cl m u a n s (decide (0<bM n u)) (!a.isEmpty) r y e
lemma C6 {m:aM}{u:Nat}{a:aO}{z:Y H}{v:Nat}(y:FQ m u a z=v)(w:∀e∈List.range (v+1),G9 m u a z e=true):Et m u a z=true:=by unfold Et D7;dsimp only;split;{rfl};{cases nQ u a (z.map (pK (J m).length a)).length (decide (0<bM (J m).length u)) (!a.isEmpty) _;{rw[ez];intro e x;change e∈List.range (FQ m u a z+1) at x;rw[y] at x;exact w e x};{rfl}}
abbrev Fn:=Y (Y Nat)
def Eu (m:aM)(u:Nat)(q:Y H)(z:Fn)(k:Nat):Bool:=(z.getD k []).all λe=>G9 m u [] q e
def vC (m:aM)(u:Nat)(x:Y (Y H)):Bool:=let n:=(J m).length;let y:=decide (0<bM n u);let w:=jv m;let z:=(List.range n).map (λv=>(v,iR n u [] v));x.all λq=>EF n q&&D7 m u [] n z y w q
def Ei (m:aM)(u:Nat)(z:aO):Y (Y H):=let n:=(J m).length;zJ ((List.range n).map (iR n u z)) (BP n (ro m true) (ro m false) u)
lemma E0 {N:Nat}{D:au N}{S:D.aA}(K:aD S)(z:S.bQ≤6){m:aM}{u:Nat}(e:K.bi=m)(g:K.P.W=u)(s:Dp m u=[[]]){x:Y (Y H)}(t:(Ei m u []).all (λq=>x.contains q)=true){y:Y (Nat×Nat)}(r:x=(y.map λp=>(x.drop p.1).take p.2).flatten)(n:∀p∈y,vC m u ((x.drop p.1).take p.2)=true):False:=by subst e;subst g;have i:im K=[]:=(by have h:=Ff K;rw[s] at h;exact dT.mp h);obtain⟨q,l,k⟩:=uG (jV K z) (lN K z);change q∈Ei K.bi K.P.W (im K) at l;rw[i] at l;have v:q∈x:=dp.mp (uL t q l);rw[r] at v;obtain⟨d,o,j⟩:=List.mem_flatten.mp v;obtain⟨p,f,rfl⟩:=wA o;have w:=vB (uL (n p f) q j);rw[<- i] at w;exact zl K z k w.1 w.2
lemma C3 {m:aM}{u i:Nat}{z:Y (Y H)}{q:Y H}(x:(z.drop i).take 1=[q])(y:zA m q=true)(w:Et m u [] q=true):vC m u ((z.drop i).take 1)=true:=by unfold vC;rw[x];simp only[fN,List.all_nil,fG,eA];exact⟨y,w⟩
def D8 (m:aM)(u i:Nat)(z:Y (Y H))(q:Y H)(y:Fn):Bool:=decide ((z.drop i).take 1=[q]) && zA m q && (List.range (FQ m u [] q+1)).all (λe=>y.any (λb=>b.contains e))
lemma CX {m:aM}{u i:Nat}{x:Y (Y H)}{q:Y H}{w:Fn}(y:D8 m u i x q w=true)(s:∀k<w.length,Eu m u q w k=true):vC m u ((x.drop i).take 1)=true:=by unfold D8 at y;simp only[eA] at y;obtain⟨⟨o,p⟩,v⟩:=y;apply C3 (eh o) p;apply C6 rfl;intro e n;obtain⟨b,l,t⟩:=eC.mp (uL v e n);obtain⟨k,r,rfl⟩:=dP l;have z:=s k r;unfold Eu at z;rw[dB w [] r] at z;exact uL z e (dp.mp t)
abbrev v9:aM:=[(0,1),(1,0),(2,2),(4,3),(5,4)]
def pO:Y (Y H):=[[B 6 49 121,B 9 50 118,Z 35 64 63],[I 2 48,B 4 17 121,B 9 50 118,Z 35 64 63],[I 2 32,B 6 17 121,B 9 50 118,Z 35 64 63],[I 2 16,I 2 32,B 4 17 121,B 9 50 118,Z 35 64 63],[I 1 48,B 6 49 121,B 8 50 118,Z 35 64 63],[I 1 16,B 6 49 121,B 9 50 118,Z 35 64 63],[I 2 16,B 6 49 121,B 9 50 118,Z 35 64 63],[I 3 48,B 6 17 121,B 8 50 118,Z 35 64 63],[I 2 48,B 6 17 121,B 9 50 118,Z 35 64 63],[I 3 48,B 4 17 121,B 9 50 118,Z 35 64 63],[I 2 49,B 4 17 121,B 9 50 118,Z 35 64 63],[I 1 32,B 6 49 121,B 9 50 118,Z 35 64 63],[I 1 2,B 6 49 121,B 9 50 118,Z 35 64 63],[I 3 32,B 6 17 121,B 9 50 118,Z 35 64 63],[I 2 33,B 6 17 121,B 9 50 118,Z 35 64 63],[I 1 48,I 2 32,B 6 17 121,B 8 50 118,Z 35 64 63],[I 1 16,I 1 32,B 6 49 121,B 8 50 118,Z 35 64 63],[I 1 16,I 2 48,B 4 17 121,B 9 50 118,Z 35 64 63],[I 1 32,I 2 48,B 4 17 121,B 9 50 118,Z 35 64 63],[I 1 16,I 2 32,B 6 17 121,B 9 50 118,Z 35 64 63],[I 1 16,I 3 32,B 6 17 121,B 8 50 118,Z 35 64 63],[I 2 16,I 3 32,B 4 17 121,B 9 50 118,Z 35 64 63],[I 1 2,I 3 48,B 4 17 121,B 8 50 118,Z 35 64 63],[I 2 16,I 2 33,B 4 17 121,B 9 50 118,Z 35 64 63],[I 1 2,I 2 48,B 4 17 121,B 9 50 118,Z 35 64 63],[I 2 32,I 3 16,B 4 17 121,B 9 50 118,Z 35 64 63],[I 2 17,I 2 32,B 4 17 121,B 9 50 118,Z 35 64 63],[I 1 32,I 2 32,B 6 17 121,B 9 50 118,Z 35 64 63],[I 3 48,B 6 49 121,B 8 50 118,Z 35 64 63],[I 1 48,B 6 49 121,B 9 50 118,Z 35 64 63],[I 2 17,B 6 49 121,B 9 50 118,Z 35 64 63],[I 1 50,B 6 49 121,B 8 50 118,Z 35 64 63],[I 1 18,B 6 49 121,B 9 50 118,Z 35 64 63],[I 3 16,B 6 49 121,B 9 50 118,Z 35 64 63],[B 6 17 121,B 9 50 118,I 18 33,Z 35 64 63],[I 3 48,B 6 17 121,B 9 50 118,Z 35 64 63],[I 1 34,B 6 49 121,B 9 50 118,Z 35 64 63],[I 1 32,I 2 16,I 2 32,B 4 17 121,B 9 50 118,Z 35 64 63],[I 1 16,I 2 16,I 2 32,B 4 17 121,B 9 50 118,Z 35 64 63],[I 1 16,I 1 32,I 2 32,B 6 17 121,B 8 50 118,Z 35 64 63],[I 1 48,I 2 49,B 4 17 121,B 8 50 118,Z 35 64 63],[I 1 48,I 2 48,B 6 17 121,B 8 50 118,Z 35 64 63],[I 1 50,I 2 48,B 4 17 121,B 8 50 118,Z 35 64 63],[I 1 48,I 2 48,B 4 17 121,B 9 50 118,Z 35 64 63],[I 1 16,I 2 16,B 6 49 121,B 9 50 118,Z 35 64 63],[I 1 48,I 2 16,B 6 49 121,B 8 50 118,Z 35 64 63],[I 1 16,I 2 48,B 6 17 121,B 9 50 118,Z 35 64 63],[I 1 34,I 3 48,B 4 17 121,B 8 50 118,Z 35 64 63],[I 2 17,I 3 48,B 4 17 121,B 8 50 118,Z 35 64 63],[I 2 16,B 4 17 121,B 9 50 118,I 18 33,Z 35 64 63],[I 1 48,I 2 33,B 6 17 121,B 8 50 118,Z 35 64 63],[I 1 32,I 2 48,B 6 17 121,B 9 50 118,Z 35 64 63],[I 1 32,I 3 16,B 6 49 121,B 8 50 118,Z 35 64 63],[I 2 16,I 3 48,B 4 17 121,B 9 50 118,Z 35 64 63],[I 1 16,I 1 34,B 6 49 121,B 8 50 118,Z 35 64 63],[I 1 48,I 2 32,B 6 17 121,B 9 50 118,Z 35 64 63],[I 1 16,I 3 48,B 6 17 121,B 8 50 118,Z 35 64 63],[I 1 32,I 2 16,B 6 49 121,B 9 50 118,Z 35 64 63],[I 1 2,I 1 48,B 6 49 121,B 8 50 118,Z 35 64 63],[I 1 32,B 6 17 121,B 8 50 118,I 18 33,Z 35 64 63],[I 2 32,B 4 17 121,B 9 50 118,I 17 34,Z 35 64 63],[I 1 32,I 3 48,B 6 17 121,B 8 50 118,Z 35 64 63],[I 2 33,I 3 48,B 4 17 121,B 8 50 118,Z 35 64 63],[I 1 34,I 2 48,B 4 17 121,B 9 50 118,Z 35 64 63],[I 1 18,I 1 32,B 6 49 121,B 8 50 118,Z 35 64 63],[I 1 18,I 3 48,B 4 17 121,B 8 50 118,Z 35 64 63],[I 1 18,I 2 48,B 4 17 121,B 9 50 118,Z 35 64 63],[I 2 32,I 3 48,B 4 17 121,B 9 50 118,Z 35 64 63],[B 6 49 121,B 9 50 118,I 17 34,Z 35 64 63],[I 3 48,B 6 49 121,B 9 50 118,Z 35 64 63],[I 3 48,B 4 17 121,B 8 50 118,I 18 33,Z 35 64 63],[I 1 48,I 2 16,I 2 33,B 4 17 121,B 8 50 118,Z 35 64 63],[I 1 2,I 1 48,I 2 48,B 4 17 121,B 8 50 118,Z 35 64 63],[I 1 16,I 2 32,B 4 17 121,B 8 50 118,I 17 34,Z 35 64 63],[I 1 48,I 2 17,I 2 32,B 4 17 121,B 8 50 118,Z 35 64 63],[I 1 16,I 1 32,I 2 16,B 6 49 121,B 8 50 118,Z 35 64 63],[I 1 16,B 6 49 121,B 8 50 118,I 17 34,Z 35 64 63],[I 1 32,I 2 16,B 4 17 121,B 8 50 118,I 18 33,Z 35 64 63],[I 1 48,I 2 17,B 6 49 121,B 8 50 118,Z 35 64 63],[I 1 18,I 1 32,I 2 48,B 4 17 121,B 8 50 118,Z 35 64 63],[B 4 17 121,B 8 50 118,I 17 34,I 18 33,Z 35 64 63],[I 1 48,I 2 16,B 6 49 121,B 9 50 118,Z 35 64 63],[I 1 48,I 2 16,I 2 32,B 4 17 121,B 9 50 118,Z 35 64 63],[I 1 16,I 1 32,I 2 48,B 6 17 121,B 8 50 118,Z 35 64 63],[I 3 48,B 4 17 121,B 8 50 118,I 17 34,Z 35 64 63],[I 1 16,I 3 48,B 6 49 121,B 8 50 118,Z 35 64 63],[I 1 16,I 1 34,I 2 48,B 4 17 121,B 8 50 118,Z 35 64 63]]
lemma BJ:(Ei v9 76 []).all (λq=>pO.contains q)=true:=by decide +kernel
lemma BI:Dp v9 76=[[]]:=by decide +kernel
def DT:Y (Nat×Nat):=[F,(1,1),(2,1),(3,6),(9,78)]
lemma BK:pO=(DT.map λp=>(pO.drop p.1).take p.2).flatten:=by decide +kernel
def xQ:=pO.getD 0 []
def yw:Fn:=[[3],[4],[0,1,2],[5]]
lemma Dj:D8 v9 76 0 pO xQ yw=true:=by decide +kernel
lemma Ch:Eu v9 76 xQ yw 0=true:=by decide +kernel
lemma Cg:Eu v9 76 xQ yw 1=true:=by decide +kernel
lemma Cf:Eu v9 76 xQ yw 2=true:=by decide +kernel
lemma Ce:Eu v9 76 xQ yw 3=true:=by decide +kernel
lemma EM:vC v9 76 ((pO.drop 0).take 1)=true:=by apply CX Dj;intro k z;change k<4 at z;match k,z with|0,_=>exact Ch|1,_=>exact Cg|2,_=>exact Cf|3,_=>exact Ce|_+4,z=>omega
lemma EL:vC v9 76 ((pO.drop 1).take 1)=true:=by decide +kernel
lemma EK:vC v9 76 ((pO.drop 2).take 1)=true:=by decide +kernel
lemma EJ:vC v9 76 ((pO.drop 3).take 6)=true:=by decide +kernel
lemma EI:vC v9 76 ((pO.drop 9).take 78)=true:=by decide +kernel
lemma EH {N:Nat}{D:au N}{S:D.aA}(K:aD S)(z:S.bQ≤6)(w:K.bi=v9)(x:K.P.W=76):False:=by apply E0 K z w x BI BJ BK;intro p y;simp only[DT,fA,eJ,or_false] at y;rcases y with rfl|rfl|rfl|rfl|rfl;{exact EM};{exact EL};{exact EK};{exact EJ};{exact EI}
def k0:Y (aM×Nat):=[([F,M,f,d,A],12)]
def c0:Y (Y o5):=[[]]
lemma b0:h k0 c0=true:=by decide +kernel
def k1:Y (aM×Nat):=[([F,M,f,d,A],68)]
def i:Y (Y o5):=[[]]
lemma b1:h k1 i=true:=by decide +kernel
def k2:Y (aM×Nat):=[([F,M,f,d,A],72)]
def g:Y (Y o5):=[[]]
lemma b2:h k2 g=true:=by decide +kernel
def k3:Y (aM×Nat):=[([F,M,f,d,A],36)]
def c3:Y (Y o5):=[[]]
lemma b3:h k3 c3=true:=by decide +kernel
def k4:Y (aM×Nat):=[([F,M,e,d],88)]
def c4:Y (Y o5):=[[]]
lemma b4:h k4 c4=true:=by decide +kernel
def k5:Y (aM×Nat):=[([F,M,e,d],216)]
def c5:Y (Y o5):=[[]]
lemma b5:h k5 c5=true:=by decide +kernel
def k6:Y (aM×Nat):=[([F,M,d,A],212)]
def c6:Y (Y o5):=[[]]
lemma b6:h k6 c6=true:=by decide +kernel
def k7:Y (aM×Nat):=[([F,M,f,A],164)]
def c7:Y (Y o5):=[[]]
lemma b7:h k7 c7=true:=by decide +kernel
def k8:Y (aM×Nat):=[([F,M,d,A],148)]
def c8:Y (Y o5):=[[]]
lemma b8:h k8 c8=true:=by decide +kernel
def k9:Y (aM×Nat):=[([F,M,d,A],196)]
def c9:Y (Y o5):=[[]]
lemma b9:h k9 c9=true:=by decide +kernel
def G2:Y (aM×Nat):=[([F,M,f,A],196)]
def c10:Y (Y o5):=[[]]
lemma b10:h G2 c10=true:=by decide +kernel
def G1:Y (aM×Nat):=[([F,M,e,d],200)]
def c11:Y (Y o5):=[[]]
lemma b11:h G1 c11=true:=by decide +kernel
def G0:Y (aM×Nat):=[([F,M,f,A],228)]
def c12:Y (Y o5):=[[]]
lemma b12:h G0 c12=true:=by decide +kernel
def FZ:Y (aM×Nat):=[([F,f,d,A],134),([M,d,A],402),([F,M,e],216),([F,s,A],424),([F,M,o],44),([F,M,e],456),([GM,r,A],449),([l,M,e],408),([F,M,o],232),([F,s,A],58),([F,GN,e],450),([F,M,e,d],192),([l,s,o],58),([l,s,o],56)]
def c13:Y (Y o5):=[[],[],[],[],[(9161543987,688,2,116),(9161675043,688,2,113),(9161675058,386,1,0)],[(4583527219,898,1,0)],[(4583535409,337,1,3)],[],[],[(Gm,201,1,0)],[(4583535379,329,1,0)],[(287449635,531,2,33),(287449650,531,2,32)],[(Gm,232,1,7)],[(9446691362,1043,2,32)]]
lemma b13:h FZ c13=true:=by decide +kernel
def FY:Y (aM×Nat):=[([F,M,f,d],140),([l,M,r,A],208),([M,r,A],464),([F,M,e,d],176),([F,M,A],488),([M,e,r],464),([l,M,A],184),([F,GM,A],450),([F,f,A],450),([F,M,e,d],68),([F,M,e,d],48),([F,GN,e,d],130),([l,(3,2),o],58),([l,(3,2),o],50),([l,M,e,r],82)]
def c14:Y (Y o5):=[[],[],[],[(319894339,450,1,0)],[],[],[],[(4583535379,201,1,0)],[(4583535379,329,1,0)],[(555884851,988,4,30000),(824320291,432,2,49),(824320306,644,1,0)],[(571548195,1200,2,49),(571548210,1371,10,141768532224)],[(304226835,83,2,66),(304292370,83,2,32)],[(Gm,232,1,7)],[(9446695442,51,2,32)],[(825307923,429,2,32)]]
lemma b14:h FY c14=true:=by decide +kernel
def FX:Y (aM×Nat):=[([M,f,d,A],134),([F,M,d,A],112),([F,f,d,A],194),([F,M,A],360),([F,M,f,d,A],64),([M,e,d],404),([F,M,A],480),([F,f,d,A],130),([F,M,d,A],192),([F,M,o],120),([l,s,A],58),([l,M,e],152),([F,M,f,A],160),([F,f,d,A],6),([F,s,o],168),([F,(3,2),o],52),([F,f,A],50),([F,M,A],56),([F,M,d,A],68),([F,s,A],56),([F,M,A],352),([M,e,d],148),([M,f,d,A],34),([F,(3,2),o],50),([F,GN,e,d],34),([F,M,o],168),([F,M,d,A],136),([F,M,f,A],68),([F,M,f,d],6),([F,M,f,d],160),([l,(3,2),o],52),([l,M,e,r],80)]
def c15:Y (Y o5):=[[],[(823210803,898,1,0)],[(288568083,777,1,0)],[(5118300979,2434,1,0)],[(19014179,1097,2,81),(19014194,1097,2,80)],[],[(4581438259,1808,1,1)],[(321069586,4113,1,0)],[(287449635,2121,2,81),(287449650,2121,2,80)],[(13708104499,898,1,0)],[(Gm,232,1,7)],[(13205836322,9791,107,92401169023572719007121408715904688215392795365597414425896641707114470403712389894754093633479876955776344248683549010948002069)],[(303178275,2089,2,65),(303178290,2089,2,64)],[(572727570,3424,3,1619),(589439250,2801,8,1932997440)],[(8909885986,2801,9,4581300226)],[(9178259747,1001,4,29456)],[(9178264083,1945,4,34592)],[(9161478707,2922,4,34592)],[(555884850,3538,4,30000)],[(9178255907,1898,4,34592)],[(4849803827,5673,3,260)],[(8910876962,401,2,16)],[(605299218,1091,2,32)],[(9178259987,432,2,114)],[(588522003,1107,2,32)],[(8893239858,6496,2,33)],[(321065539,496,2,82)],[(555884835,3232,2,65)],[(608313619,537,2,116)],[(319955507,3109,2,16)],[(9446695202,85,2,16)],[(555819554,6666,2,32)]]
lemma b15:h FX c15=true:=by decide +kernel
def FW:Y (aM×Nat):=[([F,M,f,d,A],80),([F,M,f,d,A],6),([F,M,f,A],224),([F,M,A],456),([F,M,e,d],152),([F,s,GM,A],50),([F,M,e],344),([l,M,o],44),([l,M,r,A],112),([l,M,e],56),([F,f,A],58),([F,GM,e],450),([F,M,d],448),([F,s,o],58),([F,M,f,d],12),([F,M,f,d],192),([l,M,A],56),([l,s,A],56)]
def c16:Y (Y o5):=[[(20001587,213,2,16)],[],[(286470963,912,1,1)],[(4583527219,898,1,0)],[],[],[(5120267059,2690,1,0)],[(9161675058,896,1,6),(9178321202,147,2,64),(9178452258,147,2,16)],[],[(9161478706,3200,1,6),(9178255906,2067,2,16)],[(Gm,201,1,0)],[(4583535379,201,1,0)],[(4582416931,1061,2,65),(4582416946,1061,2,64)],[(Gm,201,1,0)],[(608309538,3360,2,65)],[(287449651,3109,2,16)],[(9178255922,2121,2,128)],[(9446691362,1097,2,128)]]
lemma b16:h FW c16=true:=by decide +kernel
def FV:Y (aM×Nat):=[([F,GN,e,d],138),([F,M,e,d],208),([F,M,d,A],84),([F,GN,e,d],194),([l,M,A],424),([F,M,f,d,A],8),([F,M,A],424),([F,M,A],120),([l,M,e],312),([l,M,o],184),([F,M,f,d,A],32),([l,M,e,r],200),([F,(3,2),o],58),([F,M,f,A],36),([F,GN,e,d],136),([F,f,d,A],34),([F,M,A],112),([F,M,d,A],48),([F,s,GM,A],160),([F,M,o],104),([M,f,d,A],6),([M,f,d,A],130),([F,(3,2),o],176),([F,GN,e,d],208),([F,M,o],200),([F,M,e],200),([F,M,f,A],132),([F,M,f,d],20),([F,M,f,d,A],1),([l,M,A],296),([l,s,A],296)]
def c17:Y (Y o5):=[[],[(288437043,1410,1,0)],[],[(288568083,777,1,0)],[],[(35787298,1728,2,81)],[(4614984499,1808,1,1)],[(13708104499,1410,1,0)],[(5168501555,651,2,16)],[],[(34742819,816,2,49),(34742834,585,2,96)],[(288559923,203,2,33)],[(Gm,201,1,0)],[(571613475,5564,11,7977701949715)],[(304288290,2787,8,572662288)],[(588456467,3193,4,29472)],[(9144705587,2922,4,34592)],[(571548211,1754,4,29472)],[(303178275,2777,4,17185)],[(9144832547,11410,3,641)],[(589504786,2132,2,80)],[(337912338,2185,2,80)],[(8909824546,1376,2,33)],[(288437044,459,2,32)],[(8877445667,2352,2,33)],[(17467314723,4752,2,33)],[(322052388,2069,2,65)],[(591470883,2185,2,113)],[(35791409,281,2,101)],[(4883354162,4133,2,64)],[(5151789602,2067,2,16)]]
lemma b17:h FV c17=true:=by decide +kernel
def FU:Y (aM×Nat):=[([F,M,d,A],208),([F,M,f,d,A],48),([l,M,e,r],208),([F,s,GM,A],224),([F,M,f,A],100),([F,GM,A],480),([F,s,GM,A],196),([F,M,f,d,A],16),([F,M,e],312),([F,M,e],472),([F,M,e],56),([F,M,e,d],72),([l,M,e,r],176),([F,M,e,d],24),([F,s,A],296),([F,s,o],44),([F,GN,e,d],132),([F,M,d,A],20),([F,M,d,A],96),([F,f,A],290),([F,M,A],296),([F,M,e],88),([M,f,d,A],136),([F,f,d,A],136),([F,GN,e,d],144),([F,M,o],224),([F,M,e,d],160),([F,M,f,A],24),([F,M,f,d],132),([F,M,f,d,A],2),([l,M,o],56),([l,s,o],44)]
def c18:Y (Y o5):=[[(288437043,1794,1,0)],[(51458867,117,2,16)],[],[],[],[],[],[(35725859,432,2,49),(35725874,877,10,347977306368)],[(5151724340,904,1,1),(5151724355,834,1,0)],[],[(9161478691,2224,2,113),(9161478706,2562,1,0)],[(555881010,3762,8,572662384),(824316450,1696,2,33)],[(319894323,331,2,16)],[(572592674,1440,2,33)],[(4883354147,6743,9,9162596417)],[(9178321187,761,8,286332935)],[(304292131,1269,4,21264)],[(572596530,3538,4,30000)],[(554836531,1754,4,29472)],[(4883362323,6677,3,1056)],[(4866576947,5669,3,260)],[(13440717347,11316,3,1313)],[(337908259,709,2,32)],[(337908259,992,2,82)],[(304161315,531,2,33)],[(8876401202,6496,2,33)],[(303243843,787,2,32)],[(590418484,229,2,113)],[(338829603,4131,2,65)],[(35791379,284,2,101)],[(9178255922,1043,2,32)],[(9446756642,105,2,16)]]
lemma b18:h FU c18=true:=by decide +kernel
def FT:Y (aM×Nat):=[([F,M,f,A],52),([F,M,f,d,A],4),([F,f,A],418),([F,M,e,d],82),([F,f,d,A],50),([M,e,(4,5)],404),([F,M,e,d],80),([F,M,d,A],144),([F,M,f,d,A],9),([GM,e,r],449),([l,M,r,A],196),([F,M,f,A],48),([l,M,o],168),([F,M,o],56),([F,M,o],448),([F,M,f,A],20),([F,M,f,A],136),([F,M,f,d],224),([F,s,o],56),([l,M,r,A],144)]
def c19:Y (Y o5):=[[],[],[],[(825307923,329,1,0)],[(856765203,393,1,0)],[],[(555819554,5122,1,0)],[(304161315,2117,2,81),(304161330,2117,2,80)],[(53678897,109,2,81)],[(4583535409,197,1,3)],[(288567603,309,2,81)],[(571548195,1097,2,113),(571548210,1097,2,112)],[(8909951522,9527,53,877401514275920013503343802209078917056207165838385207419469841)],[(9161478707,1328,2,114)],[(4582416947,688,2,66)],[(590422308,1093,2,113)],[(322048564,333,2,65)],[(286470980,469,2,16)],[(9178255907,1328,2,114)],[(304161330,2117,2,80)]]
lemma b19:h FT c19=true:=by decide +kernel
def FR:Y (aM×Nat):=[(v9,76)]
def F6:Y (aM×Nat):=[k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,G2,G1,G0,FZ,FY,FX,FW,FV,FU,FT,FR].flatten
lemma Do:Fi.all (λe=>e.2.all λu=>F6.contains (e.1,u))=true:=by decide +kernel
lemma x5 {c:aM×Nat}(h:c∈E7):c∈F6:=by obtain⟨r,n,w⟩:=eD.mp h;obtain⟨m,_,rfl⟩:=wA n;obtain⟨u,z,rfl⟩:=wA w;change u∈Fh m at z;unfold Fh at z;have t:(m,u)∈Fi.flatMap (λe=>e.2.map λx=>(e.1,x)):=(by generalize Fi=tbl at z ⊢;induction tbl with|nil=>simp at z;|cons q k p=>simp only[List.lookup] at z;cases y:(m==q.1)<;>rw[y] at z;{exact dq _ (p z)};{have l:m=q.1:=gE.mp y;exact dC _ (Q7 ⟨u,by simpa using z,by rw[l]⟩)});obtain⟨e,y,v⟩:=eD.mp t;obtain⟨x,o,s⟩:=wA v;change (m,u)∈F6;rw[<- s];exact dp.mp (uL (uL Do e y) x o)
lemma noSmall {N:Nat}{D:au N}{S:D.aA}(K:aD S)(u:S.bQ≤6)(h:(K.bi,K.P.W)∈E7):False:=by have y:(K.bi,K.P.W)∈F6:=x5 h;simp only[F6,List.mem_flatten,fA,eJ,or_false] at y;obtain⟨w,x,z⟩:=y;rcases x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl;{exact a K u b0 z};{exact a K u b1 z};{exact a K u b2 z};{exact a K u b3 z};{exact a K u b4 z};{exact a K u b5 z};{exact a K u b6 z};{exact a K u b7 z};{exact a K u b8 z};{exact a K u b9 z};{exact a K u b10 z};{exact a K u b11 z};{exact a K u b12 z};{exact a K u b13 z};{exact a K u b14 z};{exact a K u b15 z};{exact a K u b16 z};{exact a K u b17 z};{exact a K u b18 z};{exact a K u b19 z};{simp only[FR,fA,eJ,or_false] at z;have ⟨h1,h2⟩:=Prod.mk.inj z;exact EH K u h1 h2}
end Target.a7
namespace Target
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open G4.a8 ak Finset
abbrev Table (i j:Fin 6):Bool:=testBit 16402689717 (6*i.val+j.val)
lemma raw_iff {C:Gc}{y:Monotone2 C}{z:oW 12 C}{w:kU 12 C}:w∈(iV 12 C y z).c<->w.val<12:=by change w∈univ.filter (λx:kU 12 C=>x.val<12)<->_;simp
lemma zY {C:Gc}{y:Monotone2 C}{z:oW 12 C}(v:Fin 12):jI C v∈(iV 12 C y z).c:=raw_iff.mpr v.isLt
lemma vY {C:Gc}{y:Monotone2 C}{z:oW 12 C}:(iV 12 C y z).c.card=12:=by have e:(iV 12 C y z).c=(univ:O (Fin 12)).image (jI C):=(by ext w;rw[raw_iff,gX];simp only[h8,true_and];exact⟨λh=>⟨⟨w.val,h⟩,gM rfl⟩,λ⟨v,eq⟩=>eq▸v.isLt⟩);rw[e,h9];{simp};{exact λ_ _ eq=>gM (gK (λw:kU 12 C=>w.val) eq)}
def tJ:Gb 36:=16402689717
def ip:Y (Gb 36):=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def vH (p:Fin 36)(i:Fin 12):Bool:=decide (i.val=p.val/6\/i.val=6+p.val % 6)
def sample (r c:Fin 6):Fin 36:=⟨6*r.val+c.val,by omega⟩
lemma Bs:∀(r c:Fin 6),G4.ar.iW (sample r c).val tJ=Table r c:=by decide +kernel
lemma yj:∀(r c:Fin 6),List.ofFn (vH (sample r c))=oneEach r c:=by decide +kernel
lemma BO:∀p:Fin 36,ip.map (G4.ar.iW p.val)=List.ofFn (vH p):=by decide +kernel
lemma B3 (p:Fin 36):∃(r c:Fin 6),sample r c=p:=by let r:Fin 6:=⟨p.val/6,by omega⟩;let c:Fin 6:=⟨p.val % 6,by omega⟩;refine⟨r,c,gM ?_⟩;change 6*(p.val/6)+p.val % 6=p.val;omega
lemma qV {C:Gc}:G4.ar.om vH tJ C<->Represents Table C:=by constructor;{intro z r c;have y:=z (sample r c);rwa[yj,Bs] at y};{intro z p;obtain⟨r,c,rfl⟩:=B3 p;rw[yj,Bs];exact z r c}
lemma E8 {C:Gc}(h:Monotone2 C)(z:Represents Table C):∃D:Gc,Monotone2 D/\Represents Table D/\D.size≤C.size/\oW 12 D/\D.output+1=12+D.size/\∀E:Gc,Monotone2 E->Represents Table E->D.size≤E.size:=by obtain⟨D,v,w,y,x,last,u⟩:=G4.ar.w4 vH ip (by decide +kernel) BO tJ (by decide +kernel) h (qV.mpr z);exact⟨D,v,qV.mp w,y,x,last,λE hm hr=>u E hm (qV.mpr hr)⟩
set_option maxHeartbeats 800000 in
lemma lower {C:Gc}(s:Monotone2 C)(q:Represents Table C):18≤C.size:=by
 obtain⟨D,x,y,size,z,last,v⟩:=E8 s q
 have i6:∀w<12+D.size,w≠D.output->∃j<D.gates.length,w∈(gateAt D j).inputs:=by
  refine al.ti x z last (P:=Represents Table) ?_ ?_ ?_
  . exact al.AP x z (by omega) y
     (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  . intro E t r c;exact (t _ (by simp[oneEach])).symm.trans (y r c)
  . intro E o _ _ n;exact v E o n
 let S:=Cc x z last i6 y (by decide +kernel) (by decide +kernel)
 let K:aD S:={
  n:=jI D
  K:=zY
  V:=by intro r c;change (iV 12 D x z).n {tT D r,jb D c} ⟨D.output,by omega⟩=true<->wY r.val c.val=true;rw[ku x z,y r c];rfl
 }
 have p:¬S.bQ≤6:=λh=>a7.noSmall K h (uo K h);have u:=S.bX (by omega:0<12+D.size);rw[vY] at u;omega
end Target
namespace Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def upperCircuit:Gc:=⟨[⟨.or,[1,6]⟩,⟨.or,[3,10]⟩,⟨.or,[3,8]⟩,⟨.or,[0,7]⟩,⟨.or,[9,15]⟩,⟨.or,[2,12]⟩,⟨.or,[4,15]⟩,⟨.and,[10,18]⟩,⟨.or,[13,18]⟩,⟨.or,[5,11]⟩,⟨.or,[12,14]⟩,⟨.or,[16,21]⟩,⟨.and,[22,23]⟩,⟨.and,[16,21]⟩,⟨.and,[17,20]⟩,⟨.or,[25,26]⟩,⟨.or,[19,24]⟩,⟨.or,[27,28]⟩],29⟩
lemma upper:∃C:Gc,Monotone2 C/\NestedCover.ReadsBack 12 C/\C.size≤18/\PEqualNP.Represents.Represents (λ(i:Fin 6)(j:Fin 6)=>testBit 16402689717 (6*i.val+j.val)) C:=by refine⟨upperCircuit,?_,by decide +kernel,by decide,by decide +kernel⟩;intro g z;simp only[upperCircuit,fA,eJ,or_false] at z;rcases z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp
end Witness
end
end PEqualNP.Outside.V_meta_124506__k18
theorem PEqualNP.Outside.V_meta_124506__k18 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16402689717 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16402689717 (6 * i.val + j.val)) C →
  18 ≤ C.size) := by
  exact ⟨PEqualNP.Outside.V_meta_124506__k18.Witness.upper, (fun _ mono _ rep => PEqualNP.Outside.V_meta_124506__k18.Target.lower mono rep)⟩
