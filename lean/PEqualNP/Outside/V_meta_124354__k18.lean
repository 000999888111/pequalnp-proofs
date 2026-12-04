import PEqualNP.Defs

/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP V_meta_124399__k18, V_meta_124525__k18 (PR #146742 by
ChihweiLHBird; Group4.Fanout OrderedCircuit, 5x6 Producer Coverage, bitmask
fastWalk, and acyclic seed elimination), and V_meta_124141__k17 (packed
bitset-BFS saturation), Apache-2.0; constructive 18-gate monotone witness
for L-meta-124354 verified on all 36 inputs.
-/
namespace PEqualNP.Outside.V_meta_124354__k18
noncomputable section
open Nat (beq land lor ble shiftLeft shiftRight)
abbrev Y:=List
abbrev O:=Finset
abbrev GX:=Option
abbrev GY:=BitVec
abbrev GZ:=PEqualNP.CircuitLowerBounds.Circuit
abbrev cR:=@List.isEmpty_eq_false_iff_exists_mem
abbrev cS:=@Finset.eq_of_subset_of_card_le
abbrev cT:=@List.countP_eq_length_filter
abbrev cU:=@List.toFinset_card_of_nodup
abbrev cV:=@Nat.testBit_two_pow_sub_one
abbrev cW:=@Nat.mod_two_eq_zero_or_one
abbrev cX:=@List.exists_mem_of_ne_nil
abbrev cY:=@decide_eq_false_iff_not
abbrev cZ:=@Nat.testBit_shiftRight
abbrev d0 {m n:Nat}:=@Nat.lt_of_succ_lt_succ m n
abbrev d4 {x i:Nat}:=@Nat.testBit_lt_two_pow x i
abbrev d5:=@List.getElem_cons_zero
abbrev d6:=@Nat.eq_zero_of_le_zero
abbrev d7:=@List.getElem_replicate
abbrev d8:=@List.contains_iff_mem
theorem d9 {α:Type _} {a:α} (l₁:Y α) {l₂:Y α} (h:a∈l₂):a∈l₁++l₂:=List.mem_append_right l₁ h
abbrev da:=@List.take_append_drop
abbrev dc:=@Classical.choose_spec
abbrev de:=@List.length_replicate
abbrev df:=@Nat.testBit_shiftLeft
abbrev dg {x y:Nat}:=@Nat.eq_of_testBit_eq x y
abbrev dh:=@Bool.and_eq_true_iff
theorem di {α:Type _} (y:α) {a:α} {l:Y α} (h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
theorem dj {α:Type _} (l:Y α) (d:α) {n:Nat} (h:n < l.length):l.getD n d=l[n]'h:=List.getD_eq_getElem l d h
theorem dk {α:Type _} {a:α} {l₁:Y α} (l₂:Y α) (h:a∈l₁):a∈l₁++l₂:=List.mem_append_left l₂ h
abbrev dp:=@Finset.mem_singleton
abbrev dq:=@Bool.or_eq_false_iff
abbrev dt:=@Nat.pow_le_pow_right
abbrev du:=@Finset.disjoint_left
theorem dv {α:Type _} (l:Y α) (d:α) {n:Nat} (h:l.length ≤ n):l.getD n d=d:=List.getD_eq_default l d h
abbrev dw:=@Bool.or_eq_true_iff
abbrev dx:=@beq_eq_false_iff_ne
abbrev dy:=@Nat.testBit_two_pow
abbrev dz:=@List.map_congr_left
abbrev dA:=@List.filter_sublist
abbrev dB:=@Function.comp_apply
abbrev dC {α:Type _} {x:α} {l:Y α}:=@List.getElem_of_mem α x l
abbrev dD:=@Bool.false_eq_true
abbrev dE {α:Type _}:=@List.mem_cons_self α
abbrev dF:=Bool.false_ne_true
abbrev dG:=@List.mem_singleton
abbrev dH {α β:Sort _}:=@Function.Injective α β
abbrev dI:=@List.mem_filterMap
abbrev dJ:=@List.getElem_range
abbrev dK:=@Nat.lt_of_lt_of_le
abbrev dM {n m k:Nat}:=@Nat.lt_of_lt_of_le n m k
abbrev dN:=@List.length_append
abbrev dO:=@Nat.lt_or_gt_of_ne
abbrev dP:=@Nat.lt_of_lt_of_eq
abbrev dQ:=@Nat.sub_add_cancel
abbrev dR:=@Nat.lt_of_le_of_lt
abbrev dS:=@Bool.eq_false_iff
abbrev dT:=@List.mem_toFinset
abbrev dU:=@decide_eq_true_eq
abbrev dV:=@List.append_assoc
theorem dW {p:Prop} [Decidable p] (h:decide p=true):p:=of_decide_eq_true h
abbrev dX:=@Bool.not_eq_true'
abbrev dY:=@Finset.mem_insert
abbrev dZ:=@Finset.mem_filter
abbrev e0:=@List.flatten_cons
abbrev e1:=@Finset.sum_le_sum
abbrev e2 {m n:Nat}:=@Nat.lt_succ_of_lt m n
abbrev e3:=@List.reverse_cons
abbrev e4:=@Fin.val_injective
abbrev e5:=@List.length_range
abbrev e6:=@List.getElem_ofFn
abbrev e7:=@List.reverseRecOn
abbrev e8:=@List.all_eq_true
abbrev e9:=@Bool.and_eq_true
abbrev ed:=@List.any_eq_true
abbrev ef:=@List.mem_flatMap
abbrev eg:=@Nat.zero_testBit
abbrev eh:=@List.getElem_map
abbrev ei:=@List.cons_append
theorem ek {α:Type _} {l:Y α} {n:Nat} (h:n < l.length):l[n]'h∈l:=List.getElem_mem h
abbrev en:=@List.mem_reverse
abbrev eo:=@Nat.shiftLeft_eq
abbrev ep:=@List.length_cons
abbrev et {m n:Nat}:=@Nat.le_of_not_lt m n
abbrev eu:=Nat.lt_succ_self
abbrev ew:=@Nat.testBit_succ
abbrev ez:=@List.nodup_range
abbrev eA:=@beq_self_eq_true
abbrev eB:=@Nat.testBit_zero
abbrev eC:=Nat.zero_lt_succ
abbrev eD:=@List.filter_cons
abbrev eE:=@Finset.mem_union
abbrev eF:=@Nat.succ_lt_succ
abbrev eG:=@List.not_mem_nil
abbrev eH:=@List.mem_flatten
abbrev eI:=@List.countP_cons
abbrev eJ {n:Nat} {i j:Fin n}:=@Fin.val_ne_of_ne n i j
abbrev eK:=@Finset.pair_comm
abbrev eL:=@List.length_take
abbrev eM:=@Nat.testBit_and
abbrev eN:=@Bool.or_eq_true
abbrev eO:=@List.mem_filter
abbrev eP:=@Bool.eq_iff_iff
abbrev eQ:=@List.mem_append
abbrev eR:=@List.foldl_cons
abbrev eS:=@Nat.testBit_xor
abbrev eT:=@List.append_nil
abbrev eU:=@List.length_map
abbrev eV:=@List.nil_append
abbrev eW:=@List.nodup_cons
abbrev eX:=@Nat.two_pow_pos
abbrev eY:=@List.map_append
abbrev eZ:=@Nat.min_eq_left
abbrev f0:=@Nat.testBit_or
abbrev f1:=@List.mem_range
abbrev f2 {α:Type _}:=@List.replicate α
abbrev f3:=@List.mem_dedup
abbrev f4:=@Bool.not_false
abbrev f5:=@decide_eq_true
abbrev f6:=@List.Perm.refl
abbrev f7:=@List.mem_cons
abbrev f8:=@List.map_cons
abbrev f9:=@Bool.not_true
abbrev fc:=@Bool.false_or
abbrev fe:=@Bool.and_true
abbrev ff:=@List.any_cons
abbrev fg:=@Bool.true_and
abbrev fh:=@Bool.or_assoc
abbrev fi:=List.finRange
abbrev fj:=@Bool.or_false
abbrev fk:=@List.all_cons
abbrev fm:=@Nat.add_assoc
abbrev fo:=@Bool.true_xor
abbrev fp:=@List.mem_map
abbrev fq {α β:Type _}:=@List.Forall₂ α β
abbrev ft:=Nat.add_comm
theorem fu {α:Sort _} {c:Prop} [Decidable c] {a b:α} (h:¬c):(if c then a else b)=b:=ite_eq_right h
abbrev fv:=@Nat.zero_add
abbrev fx:=@Nat.or_assoc
abbrev fy:=Nat.add_zero
abbrev fA:=@Bool.true_or
abbrev fB:=@List.map_map
abbrev fD:=@Bool.not_not
abbrev fE:=@dite_eq_left
abbrev fF:=@Nat.beq_refl
abbrev fG:=@Bool.or_comm
abbrev fH:=@Nat.and_comm
theorem fI {α:Sort _} {c:Prop} [Decidable c] {a b:α} (h:c):(if c then a else b)=a:=ite_eq_left h
abbrev fJ {n:Nat}:=@Fin.castAdd n
abbrev fK:=@Nat.one_mul
abbrev fL:=Nat.zero_le
abbrev fN:=Nat.le_refl
abbrev fO:=@Nat.or_self
abbrev fP:=@Nat.zero_or
abbrev fQ:=@Nat.cast_id
abbrev fR:=@Nat.beq_eq
abbrev fS:=@Nat.blt_eq
abbrev fT:=@beq_iff_eq
abbrev fU {m:Nat}:=@Fin.natAdd m
abbrev fV:=@Nat.ble_eq
abbrev fW:=@Nat.mod_lt
abbrev fX:=@ite_false
abbrev fY:=@ite_true
abbrev fZ {α β:Sort _} (f:α->β) {x y:α}:=@congrArg α β x y f
abbrev g0 {α β:Type _}:=@Prod.ext α β
abbrev g1 {n:Nat}:=@Fin.ext n
abbrev g2 {p q:Prop}:=@Or.inr p q
abbrev g3 {p q:Prop}:=@Or.inl p q
abbrev g4:=@Finset.sum_le_sum_of_subset
abbrev g5:=@Finset.mem_of_mem_erase
abbrev g6:=@Finset.ne_of_mem_erase
abbrev g7:=@Finset.subset_univ
abbrev g8:=@Finset.card_eq_sum_ones
abbrev g9:=@Finset.eq_empty_of_forall_notMem
abbrev ga:=@Finset.univ_inter
abbrev gd:=@Finset.filter_mem_eq_inter
abbrev gf:=@Finset.mem_image
abbrev gg:=@Finset.mem_inter
abbrev gk:=@Finset.mem_sdiff
abbrev gl:=@Finset.mem_erase
abbrev gm:=@Finset.mem_univ
abbrev gn:=@Finset.card_le_card
abbrev gp:=@Finset.card_image_of_injective
abbrev gq:=@Finset.card_insert_of_notMem
abbrev gr:=@Finset.sum_add_distrib
abbrev gu:=@Finset.card_union_of_disjoint
abbrev gv:=@Finset.card_pos
abbrev gA:=@Finset.card_erase_of_mem
namespace G4.a8
open Finset
open Relation
open scoped BigOperators
structure au (N:Nat) where
 bS:O (Fin N)
 b8:Fin N->O (Fin N)
 bX:Fin N->Bool
 bZ:∀w∈bS,b8 w=∅
 cz:∀w∉bS,(b8 w).card=2
 earlier:∀{w v},v∈b8 w->v<w
 bT:O (Fin N)->Fin N->Bool
 ce:∀P w,w∈bS->bT P w=decide (w∈P)
 cl:∀P w,w∉bS->bT P w =
   if bX w then decide (∃v∈b8 w,bT P v=true)
   else decide (∀v∈b8 w,bT P v=true)
namespace au
variable {N:Nat} (D:au N)
def r3 (x:Fin N):O (Fin N):=univ.filter λw=>x∈D.b8 w
def bf (x:Fin N):Nat:=(D.r3 x).card
lemma lp {v w:Fin N}:w∈D.r3 v<->v∈D.b8 w:=by simp[r3]
def p5 (v w:Fin N):Prop:=D.r3 v={w}/\D.bX w=true
abbrev bY:=ReflTransGen D.p5
def wJ (v w:Fin N):Prop:=D.bY v w/\¬ ∃z,D.p5 w z
lemma r6 {v w z:Fin N}(x:D.r3 v={w})(y:v∈D.b8 z):z=w:=by have h:=(D.lp).mpr y;rwa[x,dp] at h
lemma kj {v w:Fin N}(h:D.p5 v w):v∈D.b8 w:=(D.lp).mp (by rw[h.1];exact mem_singleton_self _)
lemma wT {v w:Fin N}(h:D.p5 v w):v<w:=D.earlier (D.kj h)
lemma r7 {v w z:Fin N}(x:D.p5 v w)(y:D.p5 v z):z=w:=D.r6 x.1 (D.kj y)
lemma yk (v:Fin N):∃w,D.wJ v w:=by
 induction v using (measure (λw:Fin N=>N-w.val)).wf.induction with
 | h v t=>by_cases next:∃z,D.p5 v z;{obtain⟨z,x⟩:=next;have u:=D.wT x;have y:N-z.val<N-v.val:=(by have s:=z.isLt;change v.val<z.val at u;omega);obtain⟨w,r,q⟩:=t z y;exact⟨w,r.head x,q⟩};{exact⟨v,.refl,next⟩}
lemma B9 {v w:Fin N}(h:D.wJ v w):∀a,D.bY v a->a=w\/∃b,D.p5 a b:=by
 obtain⟨p,z⟩:=h
 induction p using ReflTransGen.head_induction_on with
 | refl=>intro a x;rcases x.cases_head with h|⟨b,t,_⟩;{exact g3 h.symm};{exact False.elim (z ⟨b,t⟩)}
 | head y _ s=>intro a x;rcases x.cases_head with rfl|⟨b,r,u⟩;{exact g2 ⟨_,y⟩};{rw[D.r7 y r] at u;exact s a u}
lemma vx {v w:Fin N}(h:D.wJ v w):∀a,D.bY v a->D.bY a w:=by
 obtain⟨p,y⟩:=h
 induction p using ReflTransGen.head_induction_on with
 | refl=>intro a u;rcases u.cases_head with h|⟨b,s,_⟩;{subst a;exact .refl};{exact False.elim (y ⟨b,s⟩)}
 | head x z r=>intro a u;rcases u.cases_head with rfl|⟨b,q,t⟩;{exact z.head x};{rw[D.r7 x q] at t;exact r a t}
lemma og {P Q:O (Fin N)}{w:Fin N}(y:w∉D.bS)(h:∀v∈D.b8 w,D.bT P v=D.bT Q v):D.bT P w=D.bT Q w:=by rw[D.cl P w y,D.cl Q w y];split_ifs;{congr 1;apply propext;exact exists_congr (λx=>and_congr_right λz=>by rw[h x z])};{congr 1;apply propext;exact forall_congr' (λx=>imp_congr_right λz=>by rw[h x z])}
lemma nC {P:O (Fin N)}{w:Fin N}(x:w∉D.bS)(u:∃v∈D.b8 w,D.bT P v=true)(y:D.bX w=false->∀v∈D.b8 w,D.bT P v=true):D.bT P w=true:=by rw[D.cl P w x];cases z:D.bX w;{simpa[z] using y z};{simpa[z] using u}
lemma zn {P Q:O (Fin N)}(h:P⊆Q)(w:Fin N):D.bT P w=true->D.bT Q w=true:=by
 induction w using (measure (λv:Fin N=>v.val)).wf.induction with
 | h w r=>
  intro z;by_cases t:w∈D.bS;{simp only[D.ce _ _ t,dU] at z ⊢;exact h z}
  . rw[D.cl P w t] at z;rw[D.cl Q w t];cases y:D.bX w;{simp[y] at z ⊢;exact λv u=>r v (D.earlier u) (z v u)};{simp[y] at z ⊢;obtain⟨v,u,s⟩:=z;exact⟨v,u,r v (D.earlier u) s⟩}
lemma qp (w:Fin N):D.bT ∅ w=false:=by
 induction w using (measure (λv:Fin N=>v.val)).wf.induction with
 | h w y=>
  by_cases z:w∈D.bS;{simp[D.ce _ _ z]}
  . rw[D.cl ∅ w z];obtain⟨a,u⟩:=gv.mp (by rw[D.cz w z];decide:0<(D.b8 w).card);cases x:D.bX w;{simp only[dD,fX,cY];exact λh=>dF ((y _ (D.earlier u)).symm.trans (h _ u))};{simp only[fY,cY];exact λ⟨v,hv,ht⟩=>dF ((y _ (D.earlier hv)).symm.trans ht)}
lemma o9 {P:O (Fin N)}{v w:Fin N}(h:D.bY v w)(y:D.bT P v=true):D.bT P w=true:=by
 induction h with
 | refl=>exact y
 | @tail j k r x s=>
  have u:=D.kj x;have t:k∉D.bS:=λz=>by simp[D.bZ _ z] at u
  rw[D.cl P _ t,fI x.2];exact f5 ⟨_,u,s⟩
lemma c8 {P Q:O (Fin N)}{x e:Fin N}(h:D.wJ x e)(t:∀z∈D.bS,z≠x->(z∈P<->z∈Q))(s:D.bT P e=D.bT Q e):∀w,¬D.bY x w->D.bT P w=D.bT Q w:=by
 intro w
 induction w using (measure (λv:Fin N=>v.val)).wf.induction with
 | h w o=>
  intro q
  by_cases y:w∈D.bS
  . rw[D.ce P _ y,D.ce Q _ y,
     decide_eq_decide]
    refine t w y ?_;rintro rfl;exact q .refl
  . apply D.og y;intro a p;by_cases u:D.bY x a;{rcases D.B9 h a u with rfl|⟨b,r⟩;{exact s};{have n:=D.r6 r.1 p;exact False.elim (q (u.tail (n▸r)))}};{exact o a (D.earlier p) u}
lemma lA {P Q:O (Fin N)}{x e w:Fin N}(h:D.wJ x e)(y:∀z∈D.bS,z≠x->(z∈P<->z∈Q))(v:D.bT P e=D.bT Q e)(u:¬D.bY x w):D.bT P w=D.bT Q w:=D.c8 h y v w u
end au
namespace au
variable {N:Nat} (D:au N)
def bH (x:Fin N):Fin N:=Classical.choose (D.yk x)
lemma xj (x:Fin N):D.wJ x (D.bH x):=dc (D.yk x)
lemma jW {x y w:Fin N}(t:D.bY x w)(u:D.bY y w):D.bH x=D.bH y:=by have z:=u.trans (D.vx (D.xj x) w t);rcases D.B9 (D.xj y) _ z with v|next;{exact v};{exact False.elim ((D.xj x).2 next)}
structure aA where
 output:Fin N
 cA:D.r3 output=∅
 cB:∀w,w≠output->0<D.bf w
 c5:∀x∈D.bS,D.bT {x} output=false
namespace aA
variable {D} (S:D.aA)
def c9 (x y:Fin N):Prop:=D.bT {x,y} S.output=true
lemma gX {x y}(h:S.c9 x y):S.c9 y x:=by simpa[c9,eK] using h
lemma lE {x}(z:x∈D.bS):¬S.c9 x x:=by simp[c9,S.c5 _ z]
lemma o6 (_S:D.aA){x}(z:x∈D.bS):D.bT {x} (D.bH x)=true:=D.o9 (D.xj x).1 (by rw[D.ce _ _ z];simp)
lemma lF {x}(y:x∈D.bS):¬D.bY x S.output:=by intro w;have z:=D.o9 (P:={x}) w (by rw[D.ce _ _ y];simp);rw[S.c5 _ y] at z;contradiction
lemma vD {x y}(s:x∈D.bS)(u:D.bT {y} (D.bH x)=true):∀z,S.c9 x z->S.c9 y z:=by
 intro z h;let P:O (Fin N):={y,z};let Q:O (Fin N):=insert x P
 have t:D.bT P (D.bH x)=D.bT Q (D.bH x):=
  (D.zn (P:={y}) (Q:=P) (by simp[P]) _ u).trans
   (D.zn (P:={y}) (Q:=Q) (by simp[P,Q]) _ u).symm
 have e:=D.lA (D.xj x)
  (P:=P) (Q:=Q) (λv _ hv=>by simp[P,Q,hv]) t (S.lF s)
 have r:D.bT Q S.output=true:=D.zn (P:={x,z}) (Q:=Q) (by simp[P,Q,insert_subset_iff]) _ h;exact e.trans r
lemma jE {x y}(u:x∈D.bS)(v:y∈D.bS)(z:D.bT {y} (D.bH x)=true):¬S.c9 x y:=λw=>S.lE v (S.vD u z _ w)
lemma CE {x y}(v:x∈D.bS)(w:y∈D.bS)(u:D.bH x=D.bH y):∀z,S.c9 x z<->S.c9 y z:=by intro z;constructor;{apply S.vD v;rw[u];exact S.o6 w};{apply S.vD w;rw[<- u];exact S.o6 v}
lemma i7 {x y}(w:x∈D.bS)(z:y∈D.bS)(h:S.c9 x y):D.bH x≠D.bH y:=λv=>S.lE z ((S.CE w z v y).mp h)
def h8 (_S:D.aA)(x:Fin N):Prop:=2≤D.bf (D.bH x)
end aA
def qZ (x g:Fin N):Prop:=D.r3 (D.bH x)={g}/\D.bX g=false
lemma tE {x g}(h:D.qZ x g):D.bH x∈D.b8 g:=(D.lp).mp (by rw[h.1];exact mem_singleton_self _)
lemma j5 {x g}(h:D.qZ x g):g∉D.bS:=by intro y;have z:=D.tE h;simp[D.bZ _ y] at z
lemma l9 {x g}(h:D.qZ x g):∃z∈D.b8 g,z≠D.bH x:=by have H:=gA (D.tE h);rw[D.cz _ (D.j5 h)] at H;obtain⟨z,y⟩:=gv.mp (by omega:0<((D.b8 g).erase (D.bH x)).card);exact⟨z,g5 y,g6 y⟩
lemma jH {x g z}(h:D.qZ x g)(t:z∈D.b8 g)(v:z≠D.bH x):¬D.bY x z:=by intro y;rcases D.B9 (D.xj x) z y with r|⟨w,u⟩;{exact v r};{have s:=D.r6 u.1 t;have q:D.bX g=true:=s.symm▸u.2;rw[h.2] at q;contradiction}
lemma mU {x g:Fin N}(h:D.qZ x g){P Q:O (Fin N)}(r:∀a∈D.bS,a≠x->(a∈P<->a∈Q))(z:Fin N->Prop)(y:∀{w v},z w->v∈D.b8 w->z v)(t:z g->D.bT P g=D.bT Q g):∀w,z w->¬D.bY x w->D.bT P w=D.bT Q w:=by
 intro w
 induction w using (measure (λv:Fin N=>v.val)).wf.induction with
 | h w m=>
  intro o s;by_cases q:w∈D.bS;{rw[D.ce P _ q,D.ce Q _ q,decide_eq_decide];exact r w q (λe=>s (e▸.refl))}
  . by_cases l:w=g;{subst w;exact t o}
    . apply D.og q;intro a p;by_cases u:D.bY x a;{rcases D.B9 (D.xj x) a u with e|⟨b,n⟩;{subst a;exact False.elim (l (D.r6 h.1 p))};{have k:=D.r6 n.1 p;exact False.elim (s (u.tail (k▸n)))}};{exact m a (D.earlier p) (y o p) u}
lemma mj {x g z}(h:D.qZ x g){P Q:O (Fin N)}(v:∀a∈D.bS,a≠x->(a∈P<->a∈Q))(earlier:z<g)(w:¬D.bY x z):D.bT P z=D.bT Q z:=D.mU h v (. < g) (λu t=>(D.earlier t).trans u) (λy=>(lt_irrefl g y).elim) z earlier w
lemma Da {x g}(o:x∈D.bS)(h:D.qZ x g)(w:Fin N):D.bT {x} w=true<->D.bY x w:=by
 constructor
 . intro n
   by_contra m
   obtain⟨z,q,p⟩:=D.l9 h;have y:∀a∈D.bS,a≠x->(a∈({x}:O (Fin N))<->a∈(∅:O (Fin N))):=by intro a _ l;simp[l]
   have v:D.bT {x} z=false:=(D.mj h y (D.earlier q)
    (D.jH h q p)).trans (D.qp z)
   have t:D.bT {x} g=false:=by rw[D.cl {x} g (D.j5 h),fu (by simp[h.2])];exact cY.mpr (λr=>dF (v.symm.trans (r z q)))
   have u:D.bT {x} w=D.bT ∅ w:=
    D.mU h y (λ_=>True) (λ_ _=>trivial)
     (λ_=>t.trans (D.qp g).symm) w trivial m
   rw[D.qp,n] at u;contradiction
 . intro s;exact D.o9 s (by rw[D.ce _ _ o];simp)
namespace aA
variable {D} (S:D.aA)
lemma uH {x y}(f:x∈D.bS)(d:¬S.h8 x)(i:y∈D.bS)(n:S.c9 x y):∃g,D.qZ x g:=by
 have r:0<D.bf (D.bH x):=by
  by_contra! dead;have empty:D.r3 (D.bH x)=∅:=Finset.card_eq_zero.mp (d6 dead)
  have z (w:Fin N):¬D.bY x w->D.bT {x,y} w=D.bT {y} w:=by
   induction w using (measure (λv:Fin N=>v.val)).wf.induction with
   | h w j=>
    intro t;by_cases m:w∈D.bS;{have k:w≠x:=λe=>t (e▸.refl);simp[D.ce _ _ m,k]}
    . apply D.og m;intro a o;apply j a (D.earlier o);intro u;rcases D.B9 (D.xj x) a u with c|⟨b,step⟩;{have s:=D.lp.mpr o;rw[c,empty] at s;exact Finset.notMem_empty _ s};{exact t (u.tail ((D.r6 step.1 o)▸step))}
  exact dF (((S.c5 _ i).symm.trans (z _ (S.lF f)).symm).trans n)
 have q:(D.r3 (D.bH x)).card=1:=(by unfold h8 bf at d;unfold bf at r;omega);obtain⟨g,l⟩:=card_eq_one.mp q;have p:D.bX g=false:=(by cases e:D.bX g;{rfl};{exact False.elim ((D.xj x).2 ⟨g,l,e⟩)});exact⟨g,l,p⟩
lemma lT {x y g z}(l:x∈D.bS)(m:y∈D.bS)(n:S.c9 x y)(t:D.qZ x g)(q:z∈D.b8 g)(p:z≠D.bH x):D.bT {y} z=true:=by
 by_contra! no;let P:O (Fin N):={y};let Q:O (Fin N):={x,y};have w:∀a∈D.bS,a≠x->(a∈P<->a∈Q):=(by intro a _ k;simp[P,Q,k]);have u:D.bT P z=false:=dS.mpr no;have r:D.bT Q z=false:=(D.mj t w (D.earlier q) (D.jH t q p)).symm.trans u;have v (R:O (Fin N)) (o:D.bT R z=false):D.bT R g=false:=(by rw[D.cl R g (D.j5 t),fu (by simp[t.2])];exact cY.mpr (λs=>dF (o.symm.trans (s z q))))
 have e:=D.mU t w (λ_=>True) (λ_ _=>trivial)
  (λ_=>(v P u).trans (v Q r).symm) S.output trivial (S.lF l)
 change D.bT {y} S.output=D.bT {x,y} S.output at e;rw[S.c5 _ m,n] at e;contradiction
lemma jZ {x y g h}(o:x∈D.bS)(q:y∈D.bS)(r:S.c9 x y)(s:D.qZ x g)(p:D.qZ y h):g=h:=by obtain⟨z,u,t⟩:=D.l9 s;have n:=S.lT o q r s u t;have v:=(D.Da q p z).mp n;rcases D.B9 (D.xj y) z v with w|⟨b,step⟩;{subst z;exact D.r6 p.1 u};{have w:=D.r6 step.1 u;have e:D.bX g=true:=w▸step.2;rw[s.2] at e;contradiction}
lemma ro {x y g:Fin N}(v:D.qZ x g)(u:D.qZ y g)(z:D.bH x≠D.bH y):D.b8 g={D.bH x,D.bH y}:=by
 symm
 apply cS;{intro a w;simp only[dY,dp] at w;rcases w with rfl|rfl;{exact D.tE v};{exact D.tE u}};{rw[D.cz g (D.j5 v)];simp[z]}
lemma l0 {x y z gx gy gz}(u:x∈D.bS)(o:y∈D.bS)(q:z∈D.bS)(v:S.c9 x y)(w:S.c9 x z)(t:D.qZ x gx)(r:D.qZ y gy)(s:D.qZ z gz):D.bH y=D.bH z:=by have l:=S.jZ u o v t r;have m:=S.jZ u q w t s;subst gy;subst gz;have p:=ro (D:=D) t s (S.i7 u q w);have n:=D.tE r;rw[p,dY,dp] at n;exact n.resolve_left (S.i7 u o v).symm
lemma mR {x y l n:Fin N}(r:x∈D.bS)(t:y∈D.bS)(w:S.c9 x y)(p:D.qZ x l)(q:D.qZ y n):∀{a b},a∈D.bS->b∈D.bS->S.c9 x a->S.c9 y b->S.c9 a b:=by intro a b m _ s u;have o:=S.jZ r t w p q;subst n;have z:=D.tE q;have v:=S.lT r m s p z (S.i7 r t w).symm;exact S.vD t v b u
lemma oQ {x y g}(r:x∈D.bS)(s:y∈D.bS)(v:S.c9 x y)(w:D.qZ x g):D.bT {y} g=false/\∃z∈D.b8 g,D.bT {y} z=true:=by
 obtain⟨z,t,q⟩:=D.l9 w;have no:D.bT {y} (D.bH x)=false:=(by cases e:D.bT {y} (D.bH x);{rfl};{exact False.elim (S.jE r s e v)});refine⟨?_,z,t,S.lT r s v w t q⟩;rw[D.cl _ _ (D.j5 w),fu (by simp[w.2])]
 exact cY.mpr (λu=>
  dF (no.symm.trans (u _ (D.tE w))))
lemma oK {a x y g}(t:a∈D.bS)(p:x∈D.bS)(q:y∈D.bS)(u:S.c9 a x)(v:S.c9 a y)(s:D.qZ x g)(o:D.qZ y g):D.bH x=D.bH y:=by
 by_contra z
 have m:=D.tE s;have r:=D.tE o;have w:=S.lT p t (S.gX u) s r (λn=>z n.symm);exact S.jE q t w (S.gX v)
lemma uF {x y:Fin N}(hx:x∈D.bS)(hy:y∈D.bS)(h:S.c9 x y):∃g,D.bX g=false/\D.bT {x} g=false/\D.bT {y} g=false/\∃a∈D.b8 g,∃b∈D.b8 g,a≠b/\D.bT {x} a=true/\D.bT {y} a=false/\D.bT {x} b=false/\D.bT {y} b=true:=by
 classical
 let z:=univ.filter λw=>
  D.bT {x,y} w=true/\D.bT {x} w=false/\D.bT {y} w=false
 have o:∀(w:Fin N),w∈z<->D.bT {x,y} w=true/\D.bT {x} w=false/\D.bT {y} w=false:=(by simp[z]);have s:z.Nonempty:=⟨S.output,(o _).mpr ⟨h,S.c5 _ hx,S.c5 _ hy⟩⟩;let g:=z.min' s;obtain⟨r,l,m⟩:=(o g).mp (Finset.min'_mem _ s);have bS:g∉D.bS:=(by intro hg;rw[D.ce _ _ hg,dU,dY,dp] at r;rcases r with ex|ey;{rw[ex,D.ce _ _ hx] at l;simp at l};{rw[ey,D.ce _ _ hy] at m;simp at m});have u:∀a∈D.b8 g,D.bT {x,y} a=true->D.bT {x} a=true\/D.bT {y} a=true:=by intro a k n;by_contra! hn;have e:=(o a).mpr ⟨n,dS.mpr hn.1,dS.mpr hn.2⟩;exact (not_lt_of_ge (Finset.min'_le z a e)) (D.earlier k)
 have q:D.bX g=false:=by
  cases f:D.bX g;{rfl}
  . change D.bT {x,y} g=true at r;rw[D.cl _ _ bS,fI f,dU] at r;obtain⟨a,k,hp⟩:=r;rcases u a k hp with tx|ty;{rw[D.cl _ _ bS,fI f,cY] at l;exact False.elim (l ⟨a,k,tx⟩)};{rw[D.cl _ _ bS,fI f,cY] at m;exact False.elim (m ⟨a,k,ty⟩)}
 have i:¬D.bX g=true:=(by simp[q]);rw[D.cl _ _ bS,fu i,dU] at r
 have t (P:O (Fin N)) (p:D.bT P g=false) : ∃a∈D.b8 g,D.bT P a=false:=by
  rw[D.cl _ _ bS,fu i,cY] at p;by_contra! no
  exact p (λv hv=>by
   by_contra! hn
   exact no v hv (dS.mpr hn))
 obtain⟨a,ah,ay⟩:=t {y} m;obtain⟨b,bh,d⟩:=t {x} l;have j:=(u a ah (r a ah)).resolve_right (by simp[ay]);have c:=(u b bh (r b bh)).resolve_left (by simp[d]);have ab:a≠b:=(by rintro rfl;rw[j] at d;contradiction);exact⟨g,q,l,m,a,ah,b,bh,ab,j,ay,d,c⟩
end aA
end au
end G4.a8
namespace G4.a8.ak
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover Finset
def ll (z:Y Gate)(x:Y Bool):Y Bool:=z.foldl (λw g=>w++[g.op.eval (g.inputs.map λi=>w.getD i false)]) x
lemma run_snoc (z:Y Gate)(g:Gate)(x:Y Bool):ll (z++[g]) x=ll z x++[g.op.eval (g.inputs.map λi=>(ll z x).getD i false)]:=by simp[ll,List.foldl_append]
lemma qw (z:Y Gate)(x:Y Bool):(ll z x).length=x.length+z.length:=by
 induction z using e7 with
 |nil=>simp[ll]
 | append_singleton z g y=>rw[run_snoc];simp[y];omega
lemma AX {α:Type}(z:α)(l:Y α)(b:α)(t:ℕ)(h:t<l.length):(l++[b]).getD t z=l.getD t z:=by simp[List.getD_eq_getElem?_getD,List.getElem?_append_left h]
lemma yg {α:Type}(z:α)(l:Y α)(b:α):(l++[b]).getD l.length z=b:=by simp[List.getD_eq_getElem?_getD]
lemma u8 (y z:Y Gate)(x:Y Bool)(i:ℕ)(v:i<x.length+y.length):(ll (y++z) x).getD i false=(ll y x).getD i false:=by
 induction z using e7 with
 |nil=>simp
 | append_singleton z g w=>
  rw[<- dV,run_snoc,AX false _ _ _ (by
   rw[qw,dN];omega),w]
lemma zA (z:Y Gate)(x:Y Bool)(i:ℕ)(y:i<x.length):(ll z x).getD i false=x.getD i false:=by
 have:=u8 [] z x i (by simpa using y)
 simpa[ll] using this
lemma As (z:Y Gate)(x:Y Bool):∀(j:ℕ) (v:j<z.length),(ll z x).getD (x.length+j) false=z[j].op.eval (z[j].inputs.map λi=> if i<x.length+j then (ll z x).getD i false else false):=by
 induction z using e7 with
 |nil=>intro j v;simp at v
 | append_singleton z g t=>
  intro j v;have w:(ll z x).length=x.length+z.length:=qw z x
  have y:∀(k:ℕ),k≤z.length->∀l:Y ℕ,
   (l.map λi=>if i<x.length+k then (ll (z++[g]) x).getD i false else false)=
   l.map λi=>if i<x.length+k then (ll z x).getD i false else false:=by
   intro k r l;refine dz λi _=>?_;split_ifs with h;{exact u8 z [g] x i (by omega)};{rfl}
  rcases Nat.lt_or_ge j z.length with h|h;{rw[List.getElem_append_left h,y j (by omega),u8 z [g] x _ (by omega)];exact t j h}
  . have u:j=z.length:=(by simp at v;omega);subst u;have s:(z++[g])[z.length]=g:=(by simp);rw[s,y _ le_rfl,run_snoc,<- w,yg];congr 1;refine dz λi _=>?_;split_ifs with h;{rfl};{exact dv _ _ (by omega)}
abbrev jt (n:Nat)(C:GZ):=Fin (n+C.size)
abbrev m7 (n:Nat)(C:GZ):=∀j<C.gates.length,∃a b,(gateAt C j).inputs=[a,b]/\a<n+j/\b<n+j/\a≠b
def raw (n:Nat)(C:GZ):O (jt n C):=univ.filter λw=>w.val<n
def Af (n:Nat)(C:GZ)(w:jt n C):Gate:=gateAt C (w.val-n)
def b8 (n:Nat)(C:GZ)(w:jt n C):O (jt n C):=
 if w.val<n then ∅ else univ.filter λv=>v.val∈(Af n C w).inputs
def bX (n:Nat)(C:GZ)(w:jt n C):Bool:=match (Af n C w).op with | .or=>true | _=>false
def rB (n:Nat)(C:GZ)(P:O (jt n C)):Y Bool:=List.ofFn λi:Fin n=>decide (fJ C.size i∈P)
def iL (n:Nat)(C:GZ)(P:O (jt n C))(w:jt n C):Bool:=(C.wires (rB n C P)).getD w.val false
lemma raw_iff {n C}{w:jt n C}:w∈raw n C<->w.val<n:=by simp[raw]
lemma od {n C}(w:jt n C)(z:n≤w.val):w.val-n<C.gates.length:=by have y:w.val<n+C.gates.length:=w.isLt;omega
lemma oP {n C}(q:m7 n C){w:jt n C}(r:n≤w.val):∃a b:jt n C,(Af n C w).inputs=[a.val,b.val]/\a<w/\b<w/\a≠b/\b8 n C w={a,b}:=by obtain⟨x,y,u,o,p,s⟩:=q (w.val-n) (od w r);have t:x<w.val:=(by omega);have z:y<w.val:=(by omega);let a:jt n C:=⟨x,t.trans w.isLt⟩;let b:jt n C:=⟨y,z.trans w.isLt⟩;refine⟨a,b,u,t,z,(λe=>s (fZ Fin.val e)),?_⟩;ext v;simp[b8,Af,Nat.not_lt_of_ge r,u,a,b,Fin.ext_iff]
lemma tW {n C}(P:O (jt n C))(w:jt n C)(y:w∈raw n C):iL n C P w=decide (w∈P):=by have jn:=raw_iff.mp y;have z:(rB n C P).length=n:=(by simp[rB]);unfold iL;change (ll C.gates (rB n C P)).getD w.val false=_;rw[zA _ _ _ (by simpa[z] using jn)];rw[dj _ _ (by simpa[z] using jn)];simp only[rB,e6];change decide (fJ C.size ⟨w.val,jn⟩∈P)=_;have x:fJ C.size ⟨w.val,jn⟩=w:=g1 rfl;rw[x]
lemma vo {n C}(P:O (jt n C)){w a b:jt n C}(t:n≤w.val)(q:a<w)(r:b<w)(y:(Af n C w).inputs=[a.val,b.val]):iL n C P w=(Af n C w).op.eval [iL n C P a,iL n C P b]:=by
 let j:=w.val-n;have v:j<C.gates.length:=od w t;have x:w.val=n+j:=(by dsimp[j];omega);have z:(rB n C P).length=n:=(by simp[rB]);have s:C.gates[j]'v=Af n C w:=(by unfold Af gateAt;exact (dj _ _ v).symm);unfold iL
 change (ll C.gates (rB n C P)).getD w.val false=
  (Af n C w).op.eval
   [(ll C.gates (rB n C P)).getD a.val false,
    (ll C.gates (rB n C P)).getD b.val false]
 have u:w.val=(rB n C P).length+j:=x.trans (fZ (·+j) z.symm);rw[u,As _ _ j v,s,y];simp[<- u,show a.val<w.val from q,show b.val<w.val from r]
def hK (n:Nat)(C:GZ)(u:Monotone2 C)(q:m7 n C):au (n+C.size) where
 bS:=raw n C
 b8:=b8 n C
 bX:=bX n C
 bZ:=by intro w t;simp[b8,raw_iff.mp t]
 cz:=by intro w t;have z:n≤w.val:=et (λp=>t (raw_iff.mpr p));obtain⟨a,b,_,_,_,s,r⟩:=oP q z;simp[r,s]
 earlier:=by intro w v m;by_cases x:w.val<n;{simp[b8,x] at m};{obtain⟨a,b,_,j,k,_,r⟩:=oP q (et x);rw[r,dY,dp] at m;exact m.elim (λe=>e▸j) (λe=>e▸k)}
 bT:=iL n C
 ce:=tW
 cl:=by intro P w t;have z:n≤w.val:=et (λp=>t (raw_iff.mpr p));obtain⟨a,b,o,j,k,s,r⟩:=oP q z;have l:Af n C w∈C.gates:=(by unfold Af gateAt;rw[dj _ _ (od w z)];exact ek (od w z));have y:=(u (Af n C w) l).1;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at y;rw[vo P z j k o,r];rcases y with y|y<;>simp[bX,y,GateOp.eval]
def iE {n:Nat}(C:GZ)(i:Fin n):jt n C:=fJ C.size i
def qx (C:GZ)(r:Fin 6):jt 12 C:=iE C (fJ 6 r)
def hW (C:GZ)(r:Fin 6):jt 12 C:=iE C (fU 6 r)
lemma zx (C:GZ)(i j:Fin 6):rB 12 C {qx C i,hW C j}=oneEach i j:=by
 unfold rB oneEach;rw[List.ofFn_add (n:=6) (m:=6)];congr 1
 . congr 1
   funext a
   have z:(a:Nat)≠j.val+6:=(by omega);simp[qx,hW,iE,Fin.ext_iff,z]
 . congr 1
   funext a
   have z:(a.val+6)≠i.val:=(by omega);simp[qx,hW,iE,Fin.ext_iff,z]
lemma j2 {C:GZ}(x:Monotone2 C)(z:m7 12 C)(y:C.output<12+C.size)(r c:Fin 6):(hK 12 C x z).bT {qx C r,hW C c} ⟨C.output,y⟩=C.eval (oneEach r c):=by change (C.wires (rB 12 C {qx C r,hW C c})).getD C.output false=_;rw[zx,Circuit.eval]
lemma jX {A:Fin 6->Fin 6->Bool}{C:GZ}(hm:Monotone2 C)(hs:m7 12 C)(u:C.output<12+C.size)(w:Represents A C)(y:∀r,∃c,A r c=false)(x:∀c,∃r,A r c=false):∀v∈(hK 12 C hm hs).bS,(hK 12 C hm hs).bT {v} ⟨C.output,u⟩=false:=by
 let D:=hK 12 C hm hs;intro v o;have p:=raw_iff.mp o
 by_contra s
 have q:D.bT {v} ⟨C.output,u⟩=true:=by cases e:D.bT {v} ⟨C.output,u⟩;{exact False.elim (s e)};{rfl}
 by_cases h:v.val<6
 . let r:Fin 6:=⟨v.val,h⟩;obtain⟨c,m⟩:=y r;have t:v=qx C r:=g1 rfl
   have z:=D.zn (P:={v}) (Q:={qx C r,hW C c})
    (singleton_subset_iff.mpr (by simp[t])) _ q
   have e:=j2 hm hs u r c;rw[w,m] at e;exact dF (e.symm.trans z)
 . let c:Fin 6:=⟨v.val-6,by omega⟩;obtain⟨r,n⟩:=x c;have t:v=hW C c:=g1 (by simp[c,hW,iE];omega)
   have z:=D.zn (P:={v}) (Q:={qx C r,hW C c})
    (singleton_subset_iff.mpr (by simp[t])) _ q
   have e:=j2 hm hs u r c;rw[w,n] at e;exact dF (e.symm.trans z)
def Ai {A:Fin 6->Fin 6->Bool}{C:GZ}(n:Monotone2 C)(s:m7 12 C)(last:C.output+1=12+C.size)(gL:∀w<12+C.size,w≠C.output->∃j<C.gates.length,w∈(gateAt C j).inputs)(u:Represents A C)(z:∀r,∃c,A r c=false)(y:∀c,∃r,A r c=false):(hK 12 C n s).aA where
 output:=⟨C.output,by omega⟩
 cA:=by apply g9;intro v m;have p:=(au.lp _).mp m;have q:=(hK 12 C n s).earlier p;change C.output<v.val at q;have w:=v.isLt;omega
 cB:=by intro v h;have o:v.val≠C.output:=λl=>h (g1 l);obtain⟨j,k,x⟩:=gL v.val v.isLt o;let t:jt 12 C:=⟨12+j,by simp[Circuit.size];omega⟩;apply gv.mpr;refine⟨t,(au.lp _).mpr ?_⟩;change v∈b8 12 C t;simp[b8,Af,t,x]
 c5:=jX n s (by omega) u z y
end G4.a8.ak
namespace G4.ar
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open G4.a8.ak
variable {cQ:Nat}
def kD:(GY cQ):=BitVec.allOnes cQ
def ib (p:Y (GY cQ))(g:Gate):(GY cQ):=
 let z:=g.inputs.map (λw=>p.getD w 0)
 match g.op,z with
 | .and,[]=>kD
 | .and,[a]=>a
 | .and,a::b::_=>a&&&b
 | .or,[]=>0
 | .or,[a]=>a
 | .or,a::b::_=>a|||b
 | .not,_=>0
 | .mod _,_=>0
 | .maj,_=>0
def jC (z:Y Gate)(p:Y (GY cQ)):Y (GY cQ):=z.foldl (λy g=>y++[ib y g]) p
def hN (k:Nat)(w:(GY cQ)):Bool:=w.getLsbD k
lemma nf (k:Nat)(p:Y (GY cQ))(w:Nat):hN k (p.getD w 0)=(p.map (hN k)).getD w false:=by
 by_cases z:w<p.length;{simp[z]}
 . rw[dv _ _ (by omega),
    dv _ _ (by simpa using Nat.le_of_not_gt z)]
   simp[hN]
lemma BJ {g:Gate}(k:Fin cQ)(z:Y (GY cQ))(y:g.op∈({GateOp.and,GateOp.or}:Set GateOp)/\g.inputs.length≤2):hN k.val (ib z g)=g.op.eval (g.inputs.map λw=>(z.map (hN k.val)).getD w false):=by
 obtain⟨op,l⟩:=g;have h₁:=y.1;have h₂:=y.2;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at h₁;obtain rfl|rfl:=h₁
 all_goals
  rcases l with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩;{simp[ib,GateOp.eval,hN,kD,k.isLt]};{simpa[ib,GateOp.eval] using (nf k.val z a)};{simp only[ib,GateOp.eval,f8,List.map_nil];simp only[hN,BitVec.getLsbD_and,BitVec.getLsbD_or];rw[<- nf,<- nf];simp[hN]};{simp at h₂}
lemma tU (x:Y Gate)(k:Fin cQ)(gS:Y (GY cQ))(y:Monotone2 ⟨x,0⟩):(jC x gS).map (hN k.val)=ll x (gS.map (hN k.val)):=by
 induction x generalizing gS with
 |nil=>rfl
 |cons g x v=>
  have step:=BJ k gS (y g (by simp));have z:Monotone2 ⟨x,0⟩:=λt u=>y t (di _ u)
  change (jC x (gS++[ib gS g])).map (hN k.val)=
   ll x (gS.map (hN k.val)++[g.op.eval (g.inputs.map
    (λw=>(gS.map (hN k.val)).getD w false))])
  rw[v _ z];simp only[eY,List.map_singleton,step]
def xG (z:Y (GY cQ))(x:(GY cQ)):Prop:=x=0\/x=kD\/x∈z
inductive aT (ws:Y (GY cQ)):(GY cQ)->Prop
 | conj {a b} : a∈ws → b∈ws → aT ws (a&&&b)
 | disj {a b} : a∈ws → b∈ws → aT ws (a|||b)
inductive aU (gS:Y (GY cQ)):Nat->Y (GY cQ)->Prop
 | base : aU gS 0 gS
 | add {n ws w} : aU gS n ws → aT ws w → ¬xG ws w →
     aU gS (n+1) (ws++[w])
lemma pH {p z:Y (GY cQ)}(h:∀w∈p,xG z w)(i:Nat):xG z (p.getD i 0):=by by_cases y:i<p.length;{rw[dj _ _ y];exact h _ (ek _)};{rw[dv _ _ (Nat.le_of_not_gt y)];exact g3 rfl}
lemma w0 {z:Y (GY cQ)}{a b:(GY cQ)}(x:xG z a)(y:xG z b):xG z (a&&&b)\/aT z (a&&&b):=by
 rcases x with rfl|rfl|x;{rw[show (0:(GY cQ))&&&b=0 from BitVec.zero_and];exact g3 (g3 rfl)};{rw[show kD&&&b=b from BitVec.allOnes_and];exact g3 y}
 . rcases y with rfl|rfl|y;{rw[show a&&&(0:(GY cQ))=0 from BitVec.and_zero];exact g3 (g3 rfl)};{rw[show a&&&kD=a from BitVec.and_allOnes];exact g3 (g2 (g2 x))};{exact g2 (.conj x y)}
lemma xA {z:Y (GY cQ)}{a b:(GY cQ)}(x:xG z a)(y:xG z b):xG z (a|||b)\/aT z (a|||b):=by
 rcases x with rfl|rfl|x;{rw[show (0:(GY cQ))|||b=b from BitVec.zero_or];exact g3 y};{rw[show kD|||b=kD from BitVec.allOnes_or];exact g3 (g2 (g3 rfl))}
 . rcases y with rfl|rfl|y;{rw[show a|||(0:(GY cQ))=a from BitVec.or_zero];exact g3 (g2 (g2 x))};{rw[show a|||kD=kD from BitVec.or_allOnes];exact g3 (g2 (g3 rfl))};{exact g2 (.disj x y)}
lemma qM {p y:Y (GY cQ)}(h:∀w∈p,xG y w)(g:Gate):xG y (ib p g)\/aT y (ib p g):=by have z (i:Nat):=pH h i;obtain⟨o,l⟩:=g;cases o;{rcases l with _|⟨a,_|⟨b,l⟩⟩;{exact g3 (g2 (g3 rfl))};{exact g3 (z a)};{exact w0 (z a) (z b)}};{rcases l with _|⟨a,_|⟨b,l⟩⟩;{exact g3 (g3 rfl)};{exact g3 (z a)};{exact xA (z a) (z b)}};{exact g3 (g3 rfl)};{exact g3 (g3 rfl)};{exact g3 (g3 rfl)}
lemma sJ {z:Y (GY cQ)}{x w:(GY cQ)}(h:xG z x):xG (z++[w]) x:=by rcases h with h|h|h;{exact g3 h};{exact g2 (g3 h)};{exact g2 (g2 (dk _ h))}
lemma r0 (u:Y Gate)(p x:Y (GY cQ))(n:Nat)(r:aU gS n x)(h:∀w∈p,xG x w):∃(k:Nat) (ys:Y (GY cQ)),k≤n+u.length/\aU gS k ys/\∀w∈jC u p,xG ys w:=by
 induction u generalizing p x n with
 |nil=>exact⟨n,x,by simp,r,h⟩
 |cons g u m=>
  have z {k:Nat} {ys:Y (GY cQ)} (e:k≤n+1) (j:aU gS k ys)
   (q:∀w∈p++[ib p g],xG ys w) :
   ∃(t:Nat) (s:Y (GY cQ)),t≤n+(g::u).length/\aU gS t s/\
    ∀w∈jC (g::u) p,xG s w:=by
   obtain⟨t,s,f,l,v⟩:=m _ _ _ j q;exact⟨t,s,by simp[List.length_cons] at *;omega,l,v⟩
  by_cases o:xG x (ib p g);{apply z (k:=n) (ys:=x) (by omega) r;intro w y;rcases eQ.mp y with y|y;{exact h w y};{simpa only [dG.mp y] using o}};{have i:=(qM h g).resolve_left o;apply z (k:=n+1) (ys:=x++[ib p g]) (by omega) (.add r i o);intro w y;rcases eQ.mp y with y|y;{exact sJ (h w y)};{exact g2 (g2 (d9 _ y))}}
lemma run_snoc (z:Y Gate)(g:Gate)(gS:Y (GY cQ)):jC (z++[g]) gS=jC z gS++[ib (jC z gS) g]:=by simp[jC,List.foldl_append]
lemma tc {k:Nat}{z:Y (GY cQ)}(b:aU gS k z):z.length=gS.length+k:=by
 induction b with
 | base=>rfl
 | add _ _ _ ih=>simp[ih,Nat.add_assoc]
lemma Ak {z:Y (GY cQ)}{w:(GY cQ)}(step:aT z w):∃(a b:(GY cQ)) (bX:Bool),a∈z/\b∈z/\w=if bX then a|||b else a&&&b:=by
 cases step with
 | conj x y=>exact⟨_,_,false,x,y,rfl⟩
 | disj x y=>exact⟨_,_,true,x,y,rfl⟩
lemma xC {n:Nat}{C:GZ}(v:m7 n C){a b:Nat}{u:GateOp}(w:a<n+C.gates.length)(x:b<n+C.gates.length)(t:a≠b):m7 n ⟨C.gates++[⟨u,[a,b]⟩],0⟩:=by
 intro i s
 by_cases z:i<C.gates.length
 . have y:gateAt ⟨C.gates++[⟨u,[a,b]⟩],0⟩ i=gateAt C i:=by
    unfold gateAt;simp only[List.getD_eq_getElem?_getD];rw[List.getElem?_append_left z]
   rw[y];exact v i z
 . have r:i=C.gates.length:=(by simp only[dN,List.length_singleton] at s;omega);subst i;exact⟨a,b,by simp[gateAt,List.getD_eq_getElem?_getD],w,x,t⟩
lemma x3 {k:Nat}{p:Y (GY cQ)}(f:aU gS k p):∃C:GZ,C.gates.length=k/\jC C.gates gS=p/\Monotone2 C/\m7 gS.length C:=by
 induction f with
 | base=>refine⟨⟨[],0⟩,rfl,rfl,?_,?_⟩;{simp[Monotone2]};{intro i h;simp at h}
 | @add k p w o step l ih=>
  obtain⟨C,length,s,c,r⟩:=ih;obtain⟨a,b,v,am,bm,z⟩:=Ak step;obtain⟨i,hi,d⟩:=dC am;obtain⟨j,hj,e⟩:=dC bm;have n:=tc o;have x:i≠j:=(by intro y0;subst j;have swap:a=b:=d.symm.trans e;have zz:w=a:=(by rw[<- swap] at z;cases v<;>simpa using z);exact l (g2 (g2 (zz.symm▸am))));let op:GateOp:=if v then .or else .and;let g:Gate:=⟨op,[i,j]⟩;let t:GZ:=⟨C.gates++[g],0⟩
  have y:ib p g=w:=by
   have zs:p.getD i 0=a:=(by rw[dj _ _ hi];exact d);have z0:p.getD j 0=b:=(by rw[dj _ _ hj];exact e);rw[z]
   cases v<;>simp only[g,op,ib,f8,List.map_nil,dD,
    fX,fY,zs,z0]
  refine⟨t,by simp[t,length],?_,?_,?_⟩;{change jC (C.gates++[g]) gS=p++[w];rw[run_snoc,s,y]};{intro q hq;rcases eQ.mp hq with m|u;{exact c q m};{obtain rfl:=dG.mp u;cases v<;>simp[g,op]}};{exact xC r (by omega) (by omega) x}
lemma vO {k:Nat}{q:Y (GY cQ)}(v:aU gS k q){z:(GY cQ)}(t:z∈q)(r:z∉gS)(u:∀j<k,¬∃ys,aU gS j ys/\z∈ys):0<k/\q.getD (gS.length+k-1) 0=z:=by
 cases v with
 | base=>exact False.elim (r t)
 | @add k y w ll _ _=>have o:=tc ll;have x:z=w:=(by rcases eQ.mp t with s|p;{exact False.elim (u k (by omega) ⟨y,ll,s⟩)};{exact dG.mp p});refine⟨by omega,?_⟩;have n:gS.length+(k+1)-1=y.length:=(by omega);rw[n,yg];exact x.symm
def lC {n:Nat}(y:Fin cQ->Fin n->Bool)(z:(GY cQ))(C:GZ):Prop:=∀p:Fin cQ,C.eval (List.ofFn (y p))=hN p.val z
lemma sf {n:Nat}(bS:Fin cQ->Fin n->Bool)(gS:Y (GY cQ))(length:gS.length=n)(z0:∀p:Fin cQ,gS.map (hN p.val)=List.ofFn (bS p))(z:(GY cQ))(x:z≠0/\z≠kD/\z∉gS){C:GZ}(v:Monotone2 C)(l:lC bS z C):∃D:GZ,Monotone2 D/\lC bS z D/\D.size≤C.size/\m7 n D/\D.output+1=n+D.size/\∀E:GZ,Monotone2 E->lC bS z E->D.size≤E.size:=by
 classical
 have w (F:GZ)(ok:Monotone2 F)(r:lC bS z F) : ∃k≤F.size,∃t,aU gS k t/\z∈t:=by
  have output:(jC F.gates gS).getD F.output 0=z:=by apply BitVec.eq_of_getLsbD_eq;intro p hp;let i:Fin cQ:=⟨p,hp⟩;change hN p ((jC F.gates gS).getD F.output 0)=hN p z;rw[nf,tU F.gates i gS ok,z0 i];exact r i
  obtain⟨k,t,upper,ll,h⟩:=r0 F.gates gS gS 0
   (aU.base:aU gS 0 gS) (λ_ mem=>g2 (g2 mem))
  have g:=pH h F.output;rw[output] at g
  exact⟨k,by simpa[Circuit.size] using upper,t,ll,
   (g.resolve_left x.1).resolve_left x.2.1⟩
 obtain⟨k,yz,t,ll,e⟩:=w C v l;let m (k:Nat):=∃t,aU gS k t/\z∈t;have y:∃k,m k:=⟨k,t,ll,e⟩;let k₀:=Nat.find y;have y2:k₀≤C.size:=(Nat.find_min' y (show m k from ⟨t,ll,e⟩)).trans yz;obtain⟨t,ll,e⟩:=Nat.find_spec y;have last:=vO ll e x.2.2 (λ_ jn=>Nat.find_min y jn);obtain⟨A,yy,yp,v,d⟩:=x3 ll;let D:GZ:=⟨A.gates,n+k₀-1⟩;have zs:D.size=k₀:=yy;have x0:0<k₀:=last.1;have yb:D.output+1=n+D.size:=(by change n+k₀-1+1=_;omega);have y1 (i:Fin cQ):D.eval (List.ofFn (bS i))=hN i.val z:=(by have eq:=tU A.gates i gS v;rw[yp,z0 i] at eq;have bT:=fZ (λls:Y Bool=>ls.getD (n+k₀-1) false) eq;have o:t.getD (n+k₀-1) 0=z:=(by simpa only [length] using last.2);rw[<- nf,o] at bT;exact bT.symm);refine⟨D,v,y1,?_,?_,yb,?_⟩
 . rw[zs];exact y2
 . intro j hj;obtain⟨a,b,f,ha,hb,u⟩:=d j hj;exact⟨a,b,f,by simpa only [length] using ha,by simpa only [length] using hb,u⟩
 . intro E hH c;obtain⟨q,upper,zz,trace,y0⟩:=w E hH c;have s:k₀≤q:=Nat.find_min' y (show m q from ⟨zz,trace,y0⟩);rw[zs];exact s.trans upper
end G4.ar
namespace aq
open PEqualNP.CircuitLowerBounds
def n3 (n m p i:ℕ):ℕ:=if i=n+m then p else if n+m< i then i-1 else i
def zi (n:ℕ)(C:GZ)(m p:ℕ):GZ:=
 if m<C.gates.length then
   { gates:=C.gates.take m ++
       (C.gates.drop (m+1)).map (λg=>⟨g.op,g.inputs.map (n3 n m p)⟩)
     output:=n3 n m p C.output }
 else C
end aq
namespace G4.a8.al
open PEqualNP.CircuitLowerBounds aq
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open ak Finset
def je (n m:ℕ)(g:Gate):Gate:=⟨g.op,g.inputs.map (n3 n m 0)⟩
lemma om (n m:ℕ)(C:GZ)(z:m<C.gates.length):(zi n C m 0).gates=C.gates.take m++(C.gates.drop (m+1)).map (je n m):=by unfold zi;rw[fI z];rfl
lemma wC (n m:ℕ)(C:GZ)(z:m<C.gates.length):(zi n C m 0).size+1=C.size:=by
 simp only[Circuit.size,om n m C z,dN,eL,
  eU,List.length_drop]
 omega
lemma zS (n m:ℕ)(C:GZ)(w:m<C.gates.length)(y:Monotone2 C):Monotone2 (zi n C m 0):=by intro g z;rw[om n m C w,eQ,fp] at z;rcases z with l|⟨u,x,rfl⟩;{exact y g (List.mem_of_mem_take l)};{have h:=y u (List.mem_of_mem_drop x);exact⟨h.1,by simpa[je] using h.2⟩}
lemma oV (w:Y Bool)(b:Bool)(i:ℕ):(w++[b]).getD i false=if i<w.length then w.getD i false else if i=w.length then b else false:=by
 simp only[List.getD_eq_getElem?_getD,List.getElem?_append];split_ifs with h1 h2;{rfl}
 . subst h2
   simp
 . have:1≤ i-w.length:=by omega
   rw[List.getElem?_eq_none (by simpa using this)];rfl
lemma vp (n m:ℕ)(t:Y Gate)(no:∀g∈t,n+m∉g.inputs)(z y:Y Bool)(v:z.length=y.length+1)(p:n+m≤y.length)(w:∀i,i≠n+m->z.getD i false=y.getD (n3 n m 0 i) false):∀i,i≠n+m->(ll t z).getD i false=(ll (t.map (je n m)) y).getD (n3 n m 0 i) false:=by
 induction t generalizing z y with
 |nil=>exact w
 |cons g t o=>
  let b:=g.op.eval (g.inputs.map λj=>z.getD j false);let c:=(je n m g).op.eval ((je n m g).inputs.map λj=>y.getD j false)
  change ∀i,i≠n+m->(ll t (z++[b])).getD i false=
   (ll (t.map (je n m)) (y++[c])).getD (n3 n m 0 i) false
  apply o (λg k=>no g (di _ k)) _ _ (by simp[v])
   (by simp;omega)
  have e:b=c:=by
   simp only[b,c,je,fB];congr 1
   exact dz λj l=>
    w j (λh=>no g dE (h▸l))
  intro i q;have f:=w i q;have r:n3 n m 0 i=(if n+m< i then i-1 else i):=(by simp[n3,q]);rw[oV,oV]
  by_cases x:i<z.length
  . have s:n3 n m 0 i<y.length:=by
     rw[r];split_ifs<;>omega
    simpa only [fI x,fI s] using f
  . by_cases u:i=z.length
    . have s:n3 n m 0 i=y.length:=by
       rw[r];split_ifs<;>omega
      rw[fu x,fI u,fu (by omega),fI s];exact e
    . have s:y.length<n3 n m 0 i:=by
       rw[r];split_ifs<;>omega
      rw[fu x,fu u,fu (by omega),fu (by omega)]
lemma sA {C:GZ}{j:ℕ}(z:j<C.gates.length):gateAt C j=C.gates[j]:=dj _ _ z
lemma zT (n m:ℕ)(C:GZ)(f:m<C.gates.length)(c:C.output≠n+m)(no:∀j<C.gates.length,n+m∉(gateAt C j).inputs)(w:Y Bool)(k:w.length=n):C.eval w=(zi n C m 0).eval w:=by
 let x:=C.gates.take m;let v:=C.gates.drop (m+1);let a:=ll x w;let b:=C.gates[m].op.eval (C.gates[m].inputs.map λi=>a.getD i false);have u:a.length=n+m:=(by simp[a,x,qw,k,eZ f.le]);have gc:C.gates=(x++[C.gates[m]])++v:=(by simp[x,v]);have p:ll C.gates w=ll v (a++[b]):=(by rw[gc];have s (l r:Y Gate):ll (l++r) w=ll r (ll l w):=(by simp[ll,List.foldl_append]);rw[s,run_snoc]);have o:ll (zi n C m 0).gates w=ll (v.map (je n m)) a:=(by simp[om n m C f,ll,List.foldl_append,v,a,x]);have q:(zi n C m 0).output=n3 n m 0 C.output:=(by simp[zi,f]);have y:∀g∈v,n+m∉g.inputs:=(by intro g hg;obtain⟨j,d,rfl⟩:=List.mem_iff_getElem.mp hg;have jn:m+1+j<C.gates.length:=(by change j<(C.gates.drop (m+1)).length at d;rw[List.length_drop] at d;omega);have t:=no (m+1+j) jn;rw[sA jn] at t;simpa only [v,List.getElem_drop] using t);have z:∀i,i≠n+m->(a++[b]).getD i false=a.getD (n3 n m 0 i) false:=by intro i e;rw[oV,u];by_cases h:i<n+m;{simp[h,e,n3,show ¬n+m< i by omega]};{rw[fu h,fu e,n3,fu e,fI (by omega)];exact (dv _ _ (by omega)).symm}
 change (ll C.gates w).getD C.output false=
  (ll (zi n C m 0).gates w).getD (zi n C m 0).output false
 rw[p,o,q];exact vp n m v y _ _ (by simp) u.ge z _ c
lemma yr (n m:ℕ)(C:GZ)(w:m<C.gates.length)(y:m7 n C)(no:∀j<C.gates.length,n+m∉(gateAt C j).inputs):m7 n (zi n C m 0):=by
 let D:=zi n C m 0;have r:D.gates.length+1=C.gates.length:=wC n m C w;have v:D.gates=C.gates.take m++(C.gates.drop (m+1)).map (je n m):=om n m C w;intro j q;change j<D.gates.length at q
 by_cases u:j<m
 . have z:j<C.gates.length:=by omega
   have s:gateAt D j=gateAt C j:=by
    have all:j<(C.gates.take m++(C.gates.drop (m+1)).map (je n m)).length:=(by rwa[<- v]);change D.gates.getD j ⟨.or,[]⟩=gateAt C j
    rw[v,dj _ _ all,
     List.getElem_append_left (by simpa[eL,eZ w.le] using u),
     List.getElem_take,sA z]
   rw[s];exact y j z
 . have z:j+1<C.gates.length:=by omega
   have s:gateAt D j=je n m (gateAt C (j+1)):=by
    have x:(C.gates.take m).length≤j:=(by simp[List.length_take];omega);have all:j<(C.gates.take m++(C.gates.drop (m+1)).map (je n m)).length:=(by rwa[<- v]);change D.gates.getD j ⟨.or,[]⟩=je n m (gateAt C (j+1))
    rw[v,dj _ _ all,List.getElem_append_right x,
     eh,List.getElem_drop,sA z]
    congr 2;simp only[eL,eZ w.le];omega
   obtain⟨a,b,t,l,o,p⟩:=y (j+1) z;have i:a≠n+m:=λe=>no _ z (by simp[t,<- e]);have k:b≠n+m:=λe=>no _ z (by simp[t,<- e]);refine⟨n3 n m 0 a,n3 n m 0 b,?_ ,?_ ,?_ ,?_⟩;{change (gateAt D j).inputs=_;rw[s];change ((gateAt C (j+1)).inputs.map _)=_;rw[t];rfl};{unfold n3;split_ifs<;>omega};{unfold n3;split_ifs<;>omega};{unfold n3;split_ifs<;>omega}
lemma tB {n:ℕ}{C:GZ}(t:Monotone2 C)(u:m7 n C)(last:C.output+1=n+C.size)(m:ℕ)(z:m<C.gates.length)(y:C.output≠n+m)(x:∀j<C.gates.length,n+m∉(gateAt C j).inputs):∃D:GZ,D.size+1=C.size/\Monotone2 D/\m7 n D/\D.output+1=n+D.size/\∀xs:Y Bool,xs.length=n->C.eval xs=D.eval xs:=by
 let D:=zi n C m 0;have w:D.size+1=C.size:=wC n m C z;have v:n+m<C.output:=(by change m<C.size at z;omega);refine⟨D,w,zS n m C z t,yr n m C z u x,?_,?_⟩
 . have output:D.output=C.output-1:=by
    simp[D,zi,z,n3,y,v]
   omega
 . exact zT n m C z y x
lemma qd {n:ℕ}{C:GZ}{P:GZ->Prop}(s:Monotone2 C)(t:m7 n C)(last:C.output+1=n+C.size)(x:∀w<n,w≠C.output->∃j<C.gates.length,w∈(gateAt C j).inputs)(z:∀D:GZ,(∀xs:Y Bool,xs.length=n->C.eval xs=D.eval xs)->P D)(y:∀D:GZ,Monotone2 D->m7 n D->D.output+1=n+D.size->P D->C.size≤D.size):∀w<n+C.size,w≠C.output->∃j<C.gates.length,w∈(gateAt C j).inputs:=by intro w k u;by_cases h:w<n;{exact x w h u};{by_contra! no;let m:=w-n;have r:n+m=w:=(by dsimp[m];omega);have jn:m<C.gates.length:=(by change m<C.size;omega);obtain⟨D,i,q,o,p,v⟩:=tB s t last m jn (by omega) (by simpa[r] using no);have l:=y D q o p (z D v);omega}
lemma wL {N:ℕ}(D:au N){v:Fin N}(no:∀t,v∉D.b8 t){P Q:O (Fin N)}(z:∀w,w≠v->(w∈P<->w∈Q)):∀w,w≠v->D.bT P w=D.bT Q w:=by
 intro w
 induction w using (measure (λv:Fin N=>v.val)).wf.induction with
 | h w s=>intro x;by_cases h:w∈D.bS;{rw[D.ce _ _ h,D.ce _ _ h,decide_eq_decide];exact z w x};{apply D.og h;intro u y;exact s u (D.earlier y) (λe=>no w (e▸y))}
lemma x4 {C:GZ}{hm:Monotone2 C}{hs:m7 12 C}(w:jt 12 C)(jn:w.val<12):w∈(hK 12 C hm hs).bS:=by change w∈Finset.univ.filter (λt:jt 12 C=>t.val<12);simp[jn]
lemma tk {C:GZ}{hm:Monotone2 C}{hs:m7 12 C}{w t:jt 12 C}(h:w∈(hK 12 C hm hs).b8 t):w.val∈(gateAt C (t.val-12)).inputs:=by
 change w∈(if t.val<12 then ∅
  else Finset.univ.filter (λv:jt 12 C=>v.val∈(gateAt C (t.val-12)).inputs)) at h
 split at h;{simp at h};{simpa using h}
lemma yq {A:Fin 6->Fin 6->Bool}{C:GZ}(hm:Monotone2 C)(hs:m7 12 C)(ho:C.output<12+C.size)(m:Represents A C)(s:∀r,∃c,A r c=false)(q:∀c,∃r,A r c=false)(n:∀r,∃c,A r c=true)(k:∀c,∃r,A r c=true)(w:ℕ)(jn:w<12)(wo:w≠C.output):∃j<C.gates.length,w∈(gateAt C j).inputs:=by
 let D:=hK 12 C hm hs;let v:jt 12 C:=⟨w,by omega⟩;let o:jt 12 C:=⟨C.output,ho⟩;have ne:o≠v:=λe=>wo (fZ Fin.val e).symm;have f:=jX hm hs ho m s q;by_contra! hn;have no:∀t,v∉D.b8 t:=(by intro t l;have ht:¬t.val<12:=(by intro h;rw[D.bZ _ (x4 t h)] at l;simp at l);have d:=tk (hm:=hm) (hs:=hs) l;have z0:=t.isLt;change t.val<12+C.gates.length at z0;exact hn _ (by omega) d);have z (a b:jt 12 C) (h1:v=a) : D.bT {a,b} o=D.bT {b} o:=(by apply wL D no _ o ne;intro u hu;have ux:u≠a:=λeq=>hu (eq.trans h1.symm);simp[ux]);by_cases r:w<6;{let i:Fin 6:=⟨w,r⟩;obtain⟨j,p⟩:=n i;have val:=j2 hm hs ho i j;rw[m,p] at val;have x:=f (hW C j) (x4 _ (by simp[hW,iE];omega));have y:=z (qx C i) (hW C j) (g1 rfl);exact dF ((x.symm.trans y.symm).trans val)}
 . let j:Fin 6:=⟨w-6,by omega⟩;obtain⟨i,p⟩:=k j;have val:=j2 hm hs ho i j;rw[m,p] at val;have x:=f (qx C i) (x4 _ (by simp[qx,iE];omega));have e:v=hW C j:=g1 (by simp[v,hW,iE,j];omega);have y:=z (hW C j) (qx C i) e;have g:({hW C j,qx C i}:O (jt 12 C))={qx C i,hW C j}:=(by rw[eK]);rw[g] at y;exact dF ((x.symm.trans y.symm).trans val)
end G4.a8.al
namespace G4.a8
open Finset
open scoped BigOperators
variable {V:Type} [Fintype V] [DecidableEq V]
def zo (z:V->O V)(v:V):O V:=univ.filter λw=>v∈z w
def gP (y:V->O V)(z:O V):O V:=univ.filter λw=>w∉z/\∃v∈z,v∈y w
lemma kG (y:V->O V)(z:O V):(∑ v∈z,(zo y v).card)=∑ w:V,(y w ∩ z).card:=by
 classical
 calc
  _=∑ v∈z,∑ w:V,if v∈y w then 1 else 0:=by simp[zo,sum_boole]
  _=∑ w:V,∑ v∈z,if v∈y w then 1 else 0:=Finset.sum_comm
  _=_:=by apply sum_congr rfl;intro w _;rw[sum_boole];apply fZ Finset.card;ext v;simp[and_comm]
lemma uz (x:V->O V)(z:O V){source:V}(j:source∈z)(u:∀v∈z,v≠source->(x v ∩ z).Nonempty):(gP x z).card≤1+∑ v∈z,((zo x v).card-1):=by
 classical
 let y:=gP x z;have m:Disjoint z y:=by rw[du];intro w i e;exact (dZ.mp e).2.1 i
 have t:y.card≤∑ v∈y,(x v ∩ z).card:=by
  have h:=e1 (s:=y) (f:=λ_=>1) (g:=λv=>(x v ∩ z).card)
   (λa d=>by
    obtain⟨c,n,q⟩:=(dZ.mp d).2.2
    exact gv.mpr ⟨c,gg.mpr ⟨q,n⟩⟩)
  simpa using h
 have r:z.card-1≤∑ v∈z,(x v ∩ z).card:=by
  have h:=e1 (s:=z.erase source) (f:=λ_=>1)
   (g:=λv=>(x v ∩ z).card)
   (λv l=>gv.mpr (u v (g5 l) (g6 l)))
  have k:=g4 (f:=λv=>(x v ∩ z).card) (erase_subset source z);simpa[gA j] using h.trans k
 have p:=g4 (f:=λv=>(x v ∩ z).card)
  (g7 (z∪y))
 rw[sum_union m,<- kG x z] at p
 have o:(∑ v∈z,(zo x v).card) ≤
  (∑ v∈z,((zo x v).card-1))+z.card:=by
  rw[g8 z,<- gr];exact e1 (λw _=>by omega)
 have:(gP x z).card=y.card:=rfl
 have b:0<z.card:=gv.mpr ⟨source,j⟩;omega
end G4.a8
namespace G4.a8
open Finset
open scoped BigOperators
lemma oE {V:Type}[Fintype V][DecidableEq V]{z:V->O V}{A:O V}{w:V}:w∈gP z A<->w∉A/\∃v∈A,v∈z w:=by simp[gP]
namespace au
variable {N:Nat} {D:au N}
lemma AI {g a b:Fin N}(w:a∈D.b8 g)(u:b∈D.b8 g)(z:a≠b):D.b8 g={a,b}:=by
 have y:g∉D.bS:=λh=>by simp[D.bZ _ h] at w
 symm
 apply cS;{intro v x;simp only[dY,dp] at x;rcases x with rfl|rfl;{exact w};{exact u}};{rw[D.cz _ y];simp[z]}
namespace aA
variable (S:D.aA)
def bU (_S:D.aA):Nat:=∑ w:Fin N,(D.bf w-1)
lemma c7 (_hn:0<N):S.bU+(N-1)=2*(N-D.bS.card):=by
 classical
 have u:=kG D.b8 (univ:O (Fin N));change (∑ w:Fin N,D.bf w)=_ at u;simp only[inter_univ] at u;have r:∀w,(D.b8 w).card=if w∈D.bS then 0 else 2:=by intro w;by_cases q:w∈D.bS;{simp[q,D.bZ _ q]};{simp[q,D.cz _ q]}
 have y:(∑ w:Fin N,D.bf w)=2*(N-D.bS.card):=by
  rw[u]
  simp_rw[r]
  rw[sum_ite];simp[filter_notMem_eq_sdiff,card_sdiff_of_subset (g7 _),Nat.mul_comm]
 let z:O (Fin N):=univ.erase S.output;have v:D.bf S.output=0:=(by simp[bf,S.cA])
 have s:=sum_erase_add univ (λw:Fin N=>D.bf w-1)
  (gm S.output)
 have t:=sum_erase_add univ D.bf (gm S.output);simp only[v,Nat.zero_sub,fy] at s t;have n:(∑ x∈z,(D.bf x-1))+z.card=∑ x∈z,D.bf x:=(by rw[g8 z,<- gr];apply sum_congr rfl;intro w q;have o:=S.cB w (g6 q);simpa using dQ (show 1≤D.bf w by omega));have p:z.card=N-1:=(by simp[z]);unfold bU;rw[<-s,<-p,n,t,y]
def be (_S:D.aA)(x:Fin N):O (Fin N):=univ.filter λw=>D.bT {x} w=true
lemma m5 {x w}:w∈S.be x<->D.bT {x} w=true:=by simp[be]
lemma iR {x}(_hx:x∈D.bS):∀w∈S.be x,w≠x->(D.b8 w ∩ S.be x).Nonempty:=by intro w r t;have val:=S.m5.mp r;have z:w∉D.bS:=(by intro q;simp[D.ce _ _ q,t] at val);rw[D.cl _ _ z] at val;cases p:D.bX w;{simp[p] at val;obtain⟨v,y⟩:=gv.mp (by rw[D.cz _ z];decide:0<(D.b8 w).card);exact⟨v,gg.mpr ⟨y,S.m5.mpr (val _ y)⟩⟩};{simp[p] at val;obtain⟨v,y,u⟩:=val;exact⟨v,gg.mpr ⟨y,S.m5.mpr u⟩⟩}
lemma jp {x}(o:x∈D.bS)(T:O (Fin N))(m:∀w∈T,2≤D.bf w):(gP D.b8 (S.be x)).card≤1+(S.be x ∩ T).card+(S.bU-T.card):=by
 classical
 have s:x∈S.be x:=by simp[be,D.ce _ _ o]
 have y:=uz D.b8 (S.be x)
  (source:=x) s (S.iR o)
 change (gP D.b8 (S.be x)).card ≤
  1+∑ w∈S.be x,(D.bf w-1) at y
 let u (w:Fin N):Nat:=if w∈T then 1 else 0;let z (w:Fin N):Nat:=D.bf w-1-u w
 have split (A:O (Fin N)) : (∑ w∈A,(D.bf w-1))=(A ∩ T).card+∑ w∈A,z w:=by
  have t (w:Fin N):D.bf w-1=u w+z w:=by by_cases p:w∈T;{have n:=m w p;simp only[u,p,fY,z];omega};{simp[u,p,z]}
  simp_rw[t]
  rw[gr]
  have r:A.filter (λw=>w∈T)=A ∩ T:=by
   ext w
   simp
  congr 1;simp only[u,sum_boole,r,fQ]
 have q:=g4 (f:=z) (g7 (S.be x));have v:=split univ;change S.bU=_ at v;rw[ga] at v;rw[split] at y;omega
instance decidableAdj (v w) : Decidable (S.c9 v w) := by
 unfold c9
 infer_instance
noncomputable instance decidableBranch (w) : Decidable (S.h8 w) := by
 unfold h8
 infer_instance
def iy (R:O (Fin N)):O (Fin N):=R.filter S.h8
def r5 (R:O (Fin N)):O (Fin N):=R.filter λw=>¬S.h8 w
def iQ (R:O (Fin N))(v w:Fin N):Prop:=∀z∈R,S.c9 w z->S.c9 v z
instance decidableDominates (R) (v w) : Decidable (S.iQ R v w) := by
 unfold iQ
 infer_instance
def kw (R:O (Fin N))(v:Fin N):O (Fin N):=((S.iy R).erase v).filter (S.iQ R v)
def jb (R:O (Fin N))(v:Fin N):O (Fin N):=(S.r5 R).filter (S.c9 v)
def jP (R:O (Fin N)):O (Fin N):=(S.iy R).image D.bH
lemma ke {R:O (Fin N)}(z:∀{v w},v∈R->w∈R->D.bH v=D.bH w->v=w):(S.iy R).card≤S.bU:=by
 classical
 let T:=S.jP R;have y:T.card=(S.iy R).card:=(by apply card_image_of_injOn;intro a p b q u;exact z ((dZ.mp p).1) ((dZ.mp q).1) u);have x:T.card≤∑ w∈T,(D.bf w-1):=(by rw[g8 T];apply e1;intro w s;obtain⟨v,r,rfl⟩:=gf.mp s;have t:2≤D.bf (D.bH v):=(dZ.mp r).2;omega);rw[<-y];exact x.trans (g4 (f:=λw=>D.bf w-1) (g7 T))
lemma qV {R:O (Fin N)}(y:R⊆D.bS){x:Fin N}:(S.be x ∩ S.jP R).card≤1+(S.kw R x).card:=by
 classical
 have t:S.be x ∩ S.jP R⊆(insert x (S.kw R x)).image D.bH:=(by intro w r;obtain⟨v,q,rfl⟩:=gf.mp (gg.mp r).2;have p:v∈D.bS:=y ((dZ.mp q).1);have u:=S.m5.mp (gg.mp r).1;have s:S.iQ R x v:=λz _ hvz=>S.vD p u z hvz;apply gf.mpr;refine⟨v,?_,rfl⟩;by_cases e:v=x;{simp[e]};{exact mem_insert_of_mem (dZ.mpr ⟨gl.mpr ⟨e,q⟩,s⟩)});exact (gn t).trans (card_image_le.trans ((card_insert_le _ _).trans (by omega)))
lemma nM {R:O (Fin N)}(z:R⊆D.bS){v:Fin N}(t:v∈R):(gP D.b8 (S.be v)).card≤2+(S.kw R v).card+(S.bU-(S.jP R).card):=by have s:∀w∈S.jP R,2≤D.bf w:=(by intro w u;obtain⟨x,y,rfl⟩:=gf.mp u;exact (dZ.mp y).2);have r:=S.jp (z t) _ s;have q:=S.qV z (x:=v);omega
def i9 (R:O (Fin N))(v:Fin N):Prop:=∃p∈S.iy R,S.c9 v p/\∀u∈S.jb R v,¬S.iQ R p u
noncomputable instance decidableNeedsNewExit (R) (v) :
   Decidable (S.i9 R v) :=by
 unfold i9
 infer_instance
lemma nL {R:O (Fin N)}(x:R⊆D.bS)(s:∀{v w},v∈R->w∈R->D.bH v=D.bH w->v=w){v:Fin N}(hv:v∈R):(S.jb R v).card+(if S.i9 R v then 1 else 0)≤(gP D.b8 (S.be v)).card:=by
 classical
 let U:=S.jb R v;let L:=gP D.b8 (S.be v);have q:=x hv;have y (u:Fin N) (t:u∈U):u∈R/\¬S.h8 u/\S.c9 v u:=(by obtain⟨h₁,h₂⟩:=dZ.mp t;obtain⟨t,hn⟩:=dZ.mp h₁;exact⟨t,hn,h₂⟩);have n (u:Fin N) (t:u∈U):∃g,D.qZ u g:=S.uH (x (y u t).1) (y u t).2.1 q (S.gX (y u t).2.2);let e (u:Fin N):Fin N:=if h:u∈U then Classical.choose (n u h) else v;have hx (u:Fin N) (t:u∈U):D.qZ u (e u):=(by simp only[e,fE t];exact dc (n u t));have k:U.image e⊆L:=(by intro w hw;obtain⟨u,t,rfl⟩:=gf.mp hw;have hi:=y u t;obtain⟨i,z,hz,on⟩:=S.oQ (x hi.1) q (S.gX hi.2.2) (hx u t);apply oE.mpr;refine⟨?_,z,S.m5.mpr on,hz⟩;intro j;exact dF (i.symm.trans (S.m5.mp j)));have o:(U.image e).card=U.card:=(by apply card_image_of_injOn;intro a ha b hb y2;have hA:=y a ha;have hB:=y b hb;apply s hA.1 hB.1;have yb:D.qZ b (e a):=y2.symm▸hx b hb;exact S.oK q (x hA.1) (x hB.1) hA.2.2 hB.2.2 (hx a ha) yb);change U.card+(if S.i9 R v then 1 else 0)≤L.card;by_cases r:S.i9 R v;{rw[fI r];obtain⟨p,hp,y0,hn⟩:=r;have y1:p∈D.bS:=x ((dZ.mp hp).1);obtain⟨g,_,i,_,a,ha,b,hb,zs,c,_,_,zz⟩:=S.uF q y1 y0;have hg:g∈L:=(by apply oE.mpr;refine⟨?_,a,S.m5.mpr c,ha⟩;intro j;exact dF (i.symm.trans (S.m5.mp j)));have f:g∉U.image e:=(by intro d;obtain⟨u,t,eq⟩:=gf.mp d;have z0:D.qZ u g:=eq▸hx u t;have m:=D.tE z0;rw[AI ha hb zs,dY,dp] at m;have uh:=y u t;rcases m with ea|eb;{have vu:D.bT {v} (D.bH u)=true:=ea.symm▸c;exact S.jE (x uh.1) q vu (S.gX uh.2.2)};{have pu:D.bT {p} (D.bH u)=true:=eb.symm▸zz;apply (hn _ t);exact λz _ huz=>S.vD (x uh.1) pu z huz});have ct:=gn (insert_subset hg k);rw[gq f,o] at ct;exact ct};{have l:=gn k;rw[o] at l;simpa[r] using l}
lemma ov {R:O (Fin N)}(y:R⊆D.bS)(z:∀{v w},v∈R->w∈R->D.bH v=D.bH w->v=w){v:Fin N}(u:v∈R):(S.jb R v).card+(if S.i9 R v then 1 else 0)≤2+(S.kw R v).card+(S.bU-(S.iy R).card):=by have s:=S.nL y z u;have t:=S.nM y u;have p:(S.jP R).card=(S.iy R).card:=(by apply card_image_of_injOn;intro a q b r x;exact z ((dZ.mp q).1) ((dZ.mp r).1) x);rw[p] at t;exact s.trans t
end aA
end au
end G4.a8
namespace G4.a9
abbrev aN:=Y (Nat×Nat)
abbrev aO:=Y Nat
def p7 (y:Y Nat):Nat:=y.foldl (λz i=>z|||(1<<< i)) 0
def hV (n w:Nat):Nat:=(List.range n).countP w.testBit
def gU (n w:Nat):Y Nat:=(List.range n).filter w.testBit
def gV (bI:Y Nat)(v:Nat):Nat:=(bI.findIdx? (λs=>s.testBit v)).getD 0
def qN (n:Nat):Nat:=(1<<<n)-1
def gM (z:aO)(v:Nat):Nat:=z.getD v 0
def j3 (n v:Nat):Nat:=qN n^^^(1<<<v)
def qE (g z:aO)(b r:Nat):Bool:=(gM g r&&&(gM z b|||(1<<<b)))==0
def ul (g z:aO)(u t:Nat):Bool:=
 let n:=g.length;let b:=qN n^^^u;let x:=hV n b
 x≤t&&(gU n b).all λv=>
  let s:=((gU n (b&&&j3 n v)).filter (qE g z v)).length;let uO:=gU n (gM g v&&&u)
  let y:=(gU n (gM g v&&&b)).any (λw=>
   uO.all (λj=> !qE g z w j))
  uO.length+(if y then 1 else 0)≤2+(t-x)+s
def m3 (n:Nat)(z:Y (Nat×Nat)):aO:=(List.range n).map (λi=>z.foldl (λacc (a,b)=>if a==i then acc|||(1<<<b) else if b==i then acc|||(1<<<a) else acc) 0)
def hG (g:aO):aO:=g.map (λz=>qN g.length^^^z)
lemma Cc (p q:Nat):(1<<<p).testBit q=decide (q=p):=by
 apply eP.mpr
 simp only[df,e9,dU,
  Nat.testBit_one_eq_true_iff_self_eq_zero]
 omega
lemma tt {n m q:Nat}:q∈gU n m<->q<n/\m.testBit q=true:=by simp[gU]
lemma mW (n m:Nat):(gU n m).length=hV n m:=by simp[gU,hV,cT]
lemma xf (l:Y Nat)(i z:Nat):(l.foldl (λz a=>z|||(1<<<a)) z).testBit i=(z.testBit i||decide (i∈l)):=by
 induction l generalizing z with
 |nil=>simp
 |cons a l y=>rw[eR,y,f0,Cc];simp[fh]
lemma zL (l:Y Nat)(i:Nat):(p7 l).testBit i=decide (i∈l):=by simp[p7,xf]
def wd (i z:Nat)(e:Nat×Nat):Nat:=if e.1=i then z|||(1<<<e.2) else if e.2=i then z|||(1<<<e.1) else z
def i2 (i j:Nat)(e:Nat×Nat):Prop:=(e.1=i/\e.2=j)\/(e.2=i/\e.1=j)
private instance endpointDecidable (i j : Nat) (e : Nat × Nat) :
   Decidable (i2 i j e) :=by
 unfold i2
 infer_instance
lemma zp (i j z:Nat)(e:Nat×Nat):(wd i z e).testBit j=(z.testBit j||decide (i2 i j e)):=by
 rcases e with⟨a,b⟩
 change ((if a=i then z|||(1<<<b) else if b=i then z|||(1<<<a) else z).testBit j)=
  (z.testBit j||decide (i2 i j (a,b)))
 by_cases h₁:a=i
 . have x:(j=b)<->i2 i j (a,b):=by
    unfold i2;dsimp;omega
   rw[fI h₁,f0,Cc,decide_eq_decide.mpr x]
 . by_cases h₂:b=i
   . have x:(j=a)<->i2 i j (a,b):=by
      unfold i2;dsimp;omega
     rw[fu h₁,fI h₂,f0,Cc,decide_eq_decide.mpr x]
   . have y:¬i2 i j (a,b):=by
      unfold i2;dsimp;omega
     simp[h₁,h₂,y]
lemma w4 (l:Y (Nat×Nat))(i j z:Nat):(l.foldl (wd i) z).testBit j=(z.testBit j||l.any (λe=>decide (i2 i j e))):=by
 induction l generalizing z with
 |nil=>simp
 |cons e t y=>rw[eR,y,zp,fh,ff]
lemma ox {n i j:Nat}(l:Y (Nat×Nat))(h:i<n):(gM (m3 n l) i).testBit j=true<->∃e∈l,(e.1=i/\e.2=j)\/(e.2=i/\e.1=j):=by have g:gM (m3 n l) i=l.foldl (wd i) 0:=(by unfold gM;rw[dj _ _ (by simp[m3,h])];simp[m3];congr 1);simp[g,w4,i2]
def n4 (g:aO)(p q:Nat):Bool:=(gM g p).testBit q
def i8 (g z:aO)(p q:Nat):Bool:=n4 g p q&& !(gU g.length (gM g p)).all (λu=> (gM g q&&&(gM z u|||(1<<<u)))==0)
def v4 (g z:aO):aO:=(List.range g.length).map λp=> p7 ((List.range g.length).filter λq=>i8 g z p q||i8 g z q p)
def kx (g z:aO)(p gG:Nat):Bool:=
 let y:=gM g p&&&gG
 (gM z p&&&gG)==0 &&
  (y==0 ||
   ((y&&&(y-1))==0&&(gM g y.log2&&&gG)==0))
def rz (g z:aO):Nat->Nat->Nat->Nat->Y Nat
 | 0,_,_,gG=>[gG]
 | y+1,p,skip,gG=>
  (if kx g z p gG then  rz g z y (p+1) skip (gG|||(1<<<p)) else []) ++
  (if skip=0 then [] else rz g z y (p+1) (skip-1) gG)
def xr (g z:aO)(p gG:Nat):Bool:=
 match beq (land (gM z p) gG) 0 with
 |false=>false
 |true=>
  let y:=land (gM g p) gG
  match beq y 0 with
  |true=>true
  |false=>
   match beq (land y (Nat.sub y 1)) 0 with | false=>false | true=>beq (land (gM g y.log2) gG) 0
lemma z6 (g z:aO)(p gG:Nat):xr g z p gG=kx g z p gG:=by have y:∀x:Nat,beq x 0=(x==0):=λx=>eP.mpr (by simp[Nat.beq_eq]);let f:=gM z p&&&gG;let w:=gM g p&&&gG;unfold xr kx;dsimp only;change (match beq f 0 with|false=>false|true=>match beq w 0 with|true=>true|false=>match beq (w&&&(w-1)) 0 with|false=>false|true=>beq (gM g w.log2&&&gG) 0)=_;rw[y,y,y,y];cases (f==0)<;>cases (w==0)<;>cases (w&&&(w-1)==0)<;>cases (gM g w.log2&&&gG==0)<;>rfl
def lh (g z:aO):Nat->Nat->Nat->Nat->Y Nat->Y Nat
 | 0,_,_,gG,y=>gG::y
 | w + 1,p,skip,gG,y=>let v:=Nat.add p 1;let x:=match skip with | 0=>y | s + 1=>lh g z w v s gG y;match xr g z p gG with | true=>lh g z w v skip (lor gG (shiftLeft 1 p)) x | false=>x
lemma lM (g z:aO):∀y p skip gG x,lh g z y p skip gG x=rz g z y p skip gG++x
 | 0,_,_,_,_=>rfl
 | y + 1,p,skip,gG,x=>by
  unfold lh rz;rw[z6]
  cases skip with
  |zero=>simp only[↓reduceIte,eT];cases w:kx g z p gG;{rfl};{change lh g z y (p+1) 0 (gG|||(1<<<p)) x=_;rw[lM];rfl}
  |succ s=>simp only[Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel];cases w:kx g z p gG;{change lh g z y (p+1) s gG x=_;rw[lM];rfl};{change lh g z y (p+1) (s+1) (gG|||(1<<<p)) (lh g z y (p+1) s gG x)=_;rw[lM,lM,dV];rfl}
def vJ (g z:aO)(y:Nat):Y Nat:=(rz g (v4 g z) g.length 0 y 0).filter (λu=>ul g z u y)
def pq:Y Nat->Y Nat->Bool
 | [],[]=>true
 | a :: as,b :: z=>beq a b&&pq as z
 | _,_=>false
lemma qO:∀(y z:Y Nat),pq y z=true<->y=z
 | [],[]=>by simp[pq]
 | [],_ :: _=>by simp[pq]
 | _ :: _,[]=>by simp[pq]
 | a :: as,b :: x=>by simp only[pq,e9,fR,qO,List.cons.injEq]
def AL (g z:aO)(y:Nat):Y Nat:=(lh g (v4 g z) g.length 0 y 0 []).filter (λu=>ul g z u y)
lemma AK (g z:aO)(y:Nat):AL g z y=vJ g z y:=by unfold AL vJ;rw[lM,eT]
def lj (j0:Y Bool)(p gG:Nat):Nat:=match j0 with | []=>gG | use::rest=>lj rest (p+1) (if use then gG|||(1<<<p) else gG)
def iI (g y:aO)(j0:Y Bool)(p gG:Nat):Prop:=
 match j0 with
 | []=>True
 | x::z=>
  if x then  kx g y p gG=true/\iI g y z (p+1) (gG|||(1<<<p)) else iI g y z (p+1) gG
lemma vQ (g w:aO)(j0:Y Bool)(p gG skip:Nat)(z:j0.count false≤skip)(y:iI g w j0 p gG):lj j0 p gG∈rz g w j0.length p skip gG:=by
 induction j0 generalizing p gG skip with
 |nil=>simp[lj,rz]
 |cons x u v=>
  cases x;{have t:skip≠0:=(by simp at z;omega);simp only[List.count_cons_self,ep] at z ⊢;simp only[lj,rz,dD,↓reduceIte,fu t];apply d9;apply v;{omega};{simpa[iI] using y}}
  . have h:kx g w p gG=true/\
     iI g w u (p+1) (gG|||(1<<<p)):=by
     simpa[iI] using y
    simp only[List.count_cons,beq_false,ep] at z ⊢;simp only[lj,rz,↓reduceIte,fI h.1];apply dk;apply v;{simpa using z};{exact h.2}
lemma n5 {m:Nat}{l:Y Nat}(h:∀i∈l,m.testBit i=false):m&&&p7 l=0:=by apply dg;intro i;rw[eM,zL];by_cases p:i∈l;{simp[p,h i p]};{simp[p]}
lemma tI {m:Nat}{l:Y Nat}{q:Nat}(x:q∈l)(y:m.testBit q=true)(z:∀i∈l,m.testBit i=true->i=q):m&&&p7 l=1<<<q:=by apply dg;intro i;apply eP.mpr;rw[eM,zL,Cc];simp only[e9,dU];exact⟨λ⟨h₁,h₂⟩=>z i h₂ h₁,λe=>e.symm▸⟨y,x⟩⟩
lemma qQ (g y:aO)(p:Nat)(z:Y Nat)(w:∀q∈z,(gM y p).testBit q=false)(v:∀q∈z,∀r∈z,n4 g p q=true->n4 g p r=true->q=r)(x:∀q∈z,n4 g p q=true->∀r∈z,n4 g q r=false):kx g y p (p7 z)=true:=by
 have t:=n5 w;unfold kx;dsimp;rw[t];by_cases h:∃q∈z,n4 g p q=true;{obtain⟨q,s,n⟩:=h;have m:=tI s n (λr i j=>v _ i _ s j n);have l:(1<<<q:Nat)&&&((1<<<q)-1)=0:=(by simp[Nat.shiftLeft_eq]);have k:(1<<<q:Nat).log2=q:=(by simp[Nat.shiftLeft_eq,Nat.log2_two_pow]);have u:=n5 (x q s n);simp[m,l,k,u]}
 . have zero:gM g p&&&p7 z=0:=by
    apply n5;intro q s;apply dS.mpr;intro o;exact h ⟨q,s,o⟩
   simp[zero]
def qv:Nat->Y Bool->Y Nat
 | _,[]=>[]
 | p,b::z=>if b then p::qv (p+1) z else qv (p+1) z
lemma vN (a b:Y Nat):p7 (a++b)=p7 a|||p7 b:=by apply dg;intro i;apply eP.mpr;simp[zL]
lemma sn (p:Nat):p7 [p]=1<<<p:=by simp[p7]
lemma lK (l:Y Nat)(p:Nat):p7 (l++[p])=p7 l|||(1<<<p):=by rw[vN,sn]
lemma sD (j0:Y Bool)(p:Nat)(z:Y Nat):lj j0 p (p7 z)=p7 (z++qv p j0):=by
 induction j0 generalizing p z with
 |nil=>simp[lj,qv]
 |cons b y x=>cases b;{simp[lj,qv,x]};{simp only[lj,qv,fY,<- lK,x];rw[dV];rfl}
lemma oN (g w:aO)(j0:Y Bool)(p:Nat)(z:Y Nat)(R:Nat->Prop)(x:∀q∈z,q<p/\R q)(y:∀q∈qv p j0,R q)(s:∀r,R r->∀known:Y Nat,(∀q∈known,q<r/\R q)->kx g w r (p7 known)=true):iI g w j0 p (p7 z):=by
 induction j0 generalizing p z with
 |nil=>trivial
 |cons b v o=>
  cases b;{change iI g w v (p+1) (p7 z);apply o;{intro q u;obtain⟨m,t⟩:=x q u;exact⟨by omega,t⟩};{exact y}}
  . change kx g w p (p7 z)=true/\
     iI g w v (p+1) (p7 z|||(1<<<p))
    have n:R p:=y p (by simp[qv]);refine⟨s p n z x,?_⟩;rw[<- lK];apply o;{intro q u;rcases eQ.mp u with h|h;{obtain⟨k,l⟩:=x q h;exact⟨by omega,l⟩};{obtain rfl:=dG.mp h;exact⟨eu _,n⟩}};{exact λq u=>y q (by simp[qv,u])}
lemma sx (g x:aO)(j0:Y Bool)(v:Nat)(R:Nat->Prop)(y:j0.count false≤v)(z:∀q∈qv 0 j0,R q)(t:∀p,R p->∀prior:Y Nat,(∀q∈prior,q<p/\R q)->kx g x p (p7 prior)=true):p7 (qv 0 j0)∈rz g x j0.length 0 v 0:=by have w:=oN g x j0 0 [] R (by simp) z t;have u:=vQ g x j0 0 (p7 []) v y w;rw[sD] at u;simpa[p7] using u
lemma nS (p z:Nat)(f:Nat->Bool):qv p ((List.range' p z).map f)=(List.range' p z).filter f:=by
 induction z generalizing p with
 |zero=>rfl
 |succ k y=>rw[List.range',f8,eD];by_cases h:f p=true<;>simp[qv,h,y]
lemma qS (n u:Nat):((List.range n).map u.testBit).count false=hV n (qN n^^^u):=by simp only[List.count_eq_countP,List.countP_map,hV];apply List.countP_congr;intro j x;have y:=f1.mp x;have z:(qN n).testBit j=true:=(by simp[qN,Nat.shiftLeft_eq,y]);rw[eS,z,fo];change (u.testBit j==false)=true<->(!u.testBit j)=true;cases u.testBit j<;>decide
lemma uv {n u:Nat}(z:∀i,n≤ i->u.testBit i=false):p7 (gU n u)=u:=by
 apply dg;intro i;apply eP.mpr;rw[zL,dU,tt];constructor;{exact And.right}
 . intro h;by_cases y:i<n;{exact⟨y,h⟩};{rw[z i (et y)] at h;contradiction}
lemma qC {g z:aO}{u t:Nat}(v:∀i,g.length≤ i->u.testBit i=false)(s:hV g.length (qN g.length^^^u)≤t)(l:∀p,p<g.length->u.testBit p=true->∀x:Y Nat,(∀q∈x,q<p/\q<g.length/\u.testBit q=true)->kx g (v4 g z) p (p7 x)=true)(kC:ul g z u t=true):u∈vJ g z t:=by
 let n:=g.length;let o:=(List.range n).map u.testBit;have y:qv 0 o=gU n u:=(by simp only[o,gU,List.range_eq_range'];exact nS 0 n u.testBit);have r:o.count false≤t:=(by exact (qS n u).trans_le s);have w:∀q∈qv 0 o,q<n/\u.testBit q=true:=(by intro q k;rw[y] at k;exact tt.mp k)
 have h:=sx g (v4 g z) o t
  (λq=>q<n/\u.testBit q=true) r w
  (λp j x m=>l p j.1 j.2 x m)
 have length:o.length=g.length:=(by simp[o,n]);rw[y,uv v,length] at h;exact eO.mpr ⟨h,kC⟩
lemma qD {g z:aO}{p q:Nat}(x:∀j,g.length≤j->n4 g q j=false)(y:n4 g p q=true->∀a b,a<g.length->b<g.length->n4 g p a=true->n4 g q b=true->n4 z a b=false/\a≠b):i8 g z p q=false:=by
 by_cases w:n4 g p q=true
 . have all :
    (gU g.length (gM g p)).all
     (λu=>(gM g q&&&(gM z u|||(1<<<u)))==0)=true:=by
    apply e8.mpr;intro a l;obtain⟨m,t⟩:=tt.mp l;apply fT.mpr;apply dg;intro b;simp only[eM,f0,Cc];by_cases o:b<g.length;{by_cases v:n4 g q b=true;{obtain⟨s,n⟩:=y w a b m o t v;have r:b≠a:=λe=>n e.symm;simp[show (gM z a).testBit b=false from s,r]};{have no:(gM g q).testBit b=false:=dS.mpr v;simp[no]}};{have no:(gM g q).testBit b=false:=x b (et o);simp[no]}
   unfold i8;rw[w,all];rfl
 . have no:=dS.mpr w;simp[i8,no]
lemma nF {g z:aO}{p q:Nat}(y:p<g.length)(w:i8 g z p q=false)(x:i8 g z q p=false):(gM (v4 g z) p).testBit q=false:=by unfold gM;rw[dj _ _ (by simp[v4,y])];simp[v4,zL,w,x]
lemma jK {g z G Z:aO}(x:∀a b,n4 g a b=true->n4 G a b=true)(y:∀a b,n4 z a b=true->n4 Z a b=true){v r:Nat}(w:qE G Z v r=true):qE g z v r=true:=by have s:gM G r&&&(gM Z v|||(1<<<v))=0:=fT.mp w;apply fT.mpr;apply dg;intro u;simp only[eM,f0,eg];apply dS.mpr;intro q;obtain⟨left,right⟩:=dh.mp q;have L:=x r u left;unfold n4 at L;have R:((gM Z v).testBit u||(1<<<v).testBit u)=true:=(by apply dw.mpr;exact (dw.mp right).imp (y v u) id);have t:=dh.mpr ⟨L,R⟩;rw[<- f0,<- eM,s,eg] at t;contradiction
lemma mV (n z:Nat):(gU n z).Nodup:=(ez (n:=n)).filter _
lemma uk {g z G Z:aO}(y0:g.length=G.length)(y:∀a b,n4 g a b=true->n4 G a b=true)(s:∀a b,n4 z a b=true->n4 Z a b=true){u c:Nat}(o:ul G Z u c=true):ul g z u c=true:=by
 let n:=G.length;let b:=qN n^^^u;let m:=hV n b;simp only[ul,e9,dU,y0] at o ⊢;refine⟨o.1,e8.mpr ?_⟩;intro v vb;have bv:=dW (e8.mp o.2 v vb);let d:=gU n (gM g v&&&u);let D:=gU n (gM G v&&&u);let p:=(gU n (b&&&j3 n v)).filter (qE g z v);let P:=(gU n (b&&&j3 n v)).filter (qE G Z v)
 let x (g z:aO)(l:Y Nat):=
  (gU n (gM g v&&&b)).any λw=>
   l.all λj=> !qE g z w j
 have r (z0:Nat) :
  gU n (gM g v&&&z0) ⊆
   gU n (gM G v&&&z0):=by
  intro a ha;rw[tt,eM,e9] at ha ⊢;exact⟨ha.1,y v a ha.2.1,ha.2.2⟩
 have ds:d⊆D:=r u;have nd:d.Nodup:=mV _ _;have k:D.Nodup:=mV _ _;have f:P.Nodup:=(mV _ _).filter _;have t:P⊆p:=(by intro a ha;obtain⟨yb,yy⟩:=eO.mp ha;exact eO.mpr ⟨yb,jK y s yy⟩);have uj:=f.length_le_of_subset t;have zz:=nd.length_le_of_subset ds
 have i :
  d.length+(if x g z d then 1 else 0) ≤
   D.length+(if x G Z D then 1 else 0):=by
  by_cases eq:d.length=D.length
  . have zs:∀a∈D,a∈d:=by
     have yp:d.toFinset⊆D.toFinset:=λa h=>
      dT.mpr (ds (dT.mp h))
     have card:D.toFinset.card≤d.toFinset.card:=(by rw[cU nd,cU k,eq]);have ys:=cS yp card;intro a ha;rw[<- dT,ys];exact dT.mpr ha
    by_cases q:x g z d=true
    . obtain⟨w,hw,y1⟩:=ed.mp q
      have y2:x G Z D=true:=ed.mpr ⟨w,r b hw,by
       apply e8.mpr;intro j hj;have no:=e8.mp y1 j (zs j hj);cases e:qE G Z w j;{rfl}
       . have:=jK y s e
         simp[this] at no⟩
      simp[eq,q,y2]
    . simp[eq,q]
  . have lt:d.length<D.length:=(by omega);split_ifs<;>omega
 change (D.length+(if x G Z D then 1 else 0)≤2+(c-m)+P.length) at bv;apply f5;change (d.length+(if x g z d then 1 else 0)≤2+(c-m)+p.length);omega
end G4.a9
namespace G4.a8
open Finset au
open G4.a9
structure aB {N:Nat} {D:au N} (S:D.aA) (n:Nat) where
 bj:Fin n->Fin N
 cWrR:∀q,bj q∈D.bS
 cC:dH (D.bH ∘ bj)
namespace aB
variable {N n:Nat} {D:au N} {S:D.aA} (K:aB S n)
abbrev bJ (_K:aB S n):=Fin n
def yx:O (Fin N):=Finset.univ.image K.bj
lemma sH:K.yx⊆D.bS:=by intro w z;obtain⟨q,_,rfl⟩:=gf.mp z;exact K.cWrR q
lemma j8 {v w:Fin N}(y:v∈K.yx)(z:w∈K.yx)(x:D.bH v=D.bH w):v=w:=by obtain⟨p,_,rfl⟩:=gf.mp y;obtain⟨q,_,rfl⟩:=gf.mp z;exact fZ K.bj (K.cC x)
abbrev nK (v w:K.bJ):Prop:=S.c9 (K.bj v) (K.bj w)
def iC (v:K.bJ):Y Nat:=((fi n).filter λw=>decide (K.nK v w)).map Fin.val
lemma xb (v w:K.bJ):w.val∈K.iC v<->K.nK v w:=by unfold iC;rw[fp];constructor;{rintro⟨c,z,e⟩;have h:=eO.mp z;exact (g1 e:c=w)▸dW h.2};{intro h;exact⟨w,eO.mpr ⟨by simp,f5 h⟩,rfl⟩}
def q4:aO:=List.ofFn λv:K.bJ=>p7 (K.iC v)
lemma jk:K.q4.length=n:=by simp[q4]
lemma yV (v w:K.bJ):(gM K.q4 v.val).testBit w.val=true<->K.nK v w:=by unfold gM;rw[dj _ _ (by rw[K.jk];exact v.isLt)];simp only[q4,e6,zL,dU];exact K.xb v w
lemma pE (v w:K.bJ):K.nK v w<->K.nK w v:=⟨S.gX,S.gX⟩
lemma p6 (v:K.bJ):¬K.nK v v:=S.lE (K.cWrR v)
def bi:Nat:=
 p7 (((fi n).filter
  λw=>decide (¬S.h8 (K.bj w))).map Fin.val)
lemma Ag (u:K.bJ):K.bi.testBit u.val=true<->¬S.h8 (K.bj u):=by simp only[bi,zL,dU];rw[fp];constructor;{rintro⟨v,z,e⟩;exact (g1 e:v=u)▸dW (eO.mp z).2};{intro h;exact⟨u,eO.mpr ⟨by simp,f5 h⟩,rfl⟩}
lemma jr:dH K.bj:=λ_ _ eq=>K.cC (fZ D.bH eq)
lemma iU (t:Nat)(y:Fin N->Prop)[DecidablePred y](s:∀v:K.bJ,t.testBit v.val=true<->y (K.bj v)):hV n t=(K.yx.filter y).card:=by
 let gG:O (Fin n):=univ.filter λv=>y (K.bj v);let z:=gU n t;have x:z.toFinset=gG.image Fin.val:=(by ext w;rw[dT,gf];constructor;{intro o;obtain⟨m,p⟩:=tt.mp o;let v:Fin n:=⟨w,m⟩;exact⟨v,dZ.mpr ⟨gm _,(s v).mp p⟩,rfl⟩};{rintro⟨v,q,rfl⟩;exact tt.mpr ⟨v.isLt,(s v).mpr (dZ.mp q).2⟩});have u:gG.image K.bj=K.yx.filter y:=(by ext w;change w∈gG.image K.bj<->w∈(univ.image K.bj).filter y;simp only[gf,dZ,gm,true_and];constructor;{rintro⟨v,q,rfl⟩;exact⟨⟨v,rfl⟩,(dZ.mp q).2⟩};{rintro⟨⟨v,rfl⟩,h⟩;exact⟨v,dZ.mpr ⟨gm _,h⟩,rfl⟩});have r:z.Nodup:=(ez (n:=n)).filter _
 calc
  hV n t=z.length:=(mW _ _).symm
  _=z.toFinset.card:=(cU r).symm
  _=(gG.image Fin.val).card:=by rw[x]
  _=gG.card:=gp _ e4
  _=(gG.image K.bj).card:=(gp _ K.jr).symm
  _=(K.yx.filter y).card:=by rw[u]
lemma kR (v:K.bJ):((qN n)^^^K.bi).testBit v.val=true<->S.h8 (K.bj v):=by
 have z:(qN n).testBit v.val=true:=(by simp[qN,Nat.shiftLeft_eq,v.isLt]);rw[eS,z,fo]
 calc
  _<->¬K.bi.testBit v.val=true:=by cases K.bi.testBit v.val<;>decide
  _<->_:=by simp[K.Ag]
lemma mO:hV n (qN n^^^K.bi)=(S.iy K.yx).card:=K.iU _ S.h8 K.kR
lemma yh {n j:Nat}(h:j<n):(qN n).testBit j=true:=by simp[qN,Nat.shiftLeft_eq,h]
lemma F0 (v w:K.bJ):(gM (hG K.q4) v.val).testBit w.val=true<->¬K.nK v w:=by have y:v.val<K.q4.length:=(by rw[K.jk];exact v.isLt);unfold gM;rw[dj _ _ (by simpa[hG] using y)];simp only[hG,eh];rw[eS,yh (by rw[K.jk];exact w.isLt),fo];have z:=K.yV v w;unfold gM at z;rw[dj _ _ y] at z;cases e:K.q4[v.val].testBit w.val<;>simp[e] at z ⊢;{exact z};{simp[z]}
lemma tv (v:K.bJ)(w:Nat)(h:n≤w):(gM K.q4 v.val).testBit w=false:=by unfold gM;rw[dj _ _ (by rw[K.jk];exact v.isLt)];simp only[q4,e6,zL,cY];intro z;obtain⟨y,_,u⟩:=fp.mp z;have x:=y.isLt;rw[u] at x;omega
lemma kX (v r:K.bJ):qE K.q4 (hG K.q4) v.val r.val=true<->S.iQ K.yx (K.bj v) (K.bj r):=by
 unfold qE;rw[fT];constructor
 . intro e q k m;obtain⟨w,_,rfl⟩:=gf.mp k;have p:=(K.yV r w).mpr m;have s:=fZ (λx:Nat=>x.testBit w.val) e;rw[eM,f0,p,fg,eg] at s;have u:=(dq.mp s).1
   by_contra l
   exact dF (u.symm.trans ((K.F0 v w).mpr l))
 . intro y;apply dg;intro w;simp only[eM,f0,Cc,eg]
   by_cases z:w<n
   . let q:K.bJ:=⟨w,z⟩;by_cases t:K.nK r q;{have h:=y _ (mem_image_of_mem _ (gm q)) t;have no:(gM (hG K.q4) v.val).testBit w=false:=dS.mpr (λj=>(K.F0 v q).mp j h);have o:w≠v.val:=(by intro e;have E:q=v:=g1 e;rw[E] at h;exact K.p6 v h);simp[no,o]}
     . have u:(gM K.q4 r.val).testBit w=false:=
        dS.mpr (λh=>t ((K.yV r q).mp h))
       simp[u]
   . simp[K.tv r w (et z)]
lemma uU (l:Y Nat)(y:l.Nodup){n:Nat}(z:∀w∈l,w<n):hV n (p7 l)=l.length:=by
 let p:=gU n (p7 l);have v:∀w,w∈p<->w∈l:=(by intro w;change w∈gU n (p7 l)<->w∈l;rw[tt,zL,dU];exact⟨And.right,λh=>⟨z w h,h⟩⟩);have u:p.Nodup:=(ez (n:=n)).filter _
 have x:p.length=l.length:=Nat.le_antisymm
  (u.length_le_of_subset λw h=>(v w).mp h)
  (y.length_le_of_subset λw h=>(v w).mpr h)
 exact (mW n (p7 l)).symm.trans x
lemma xk (v:K.bJ):(gU n (gM K.q4 v.val&&&K.bi)).length=(S.jb K.yx (K.bj v)).card:=by
 rw[mW]
 have e:=K.iU (gM K.q4 v.val&&&K.bi)
  (λw=>¬S.h8 w/\S.c9 (K.bj v) w) (λa=>by
   rw[eM,e9,K.yV,K.Ag]
   exact⟨λ⟨h₁,h₂⟩=>⟨h₂,h₁⟩,λ⟨h₁,h₂⟩=>⟨h₂,h₁⟩⟩)
 rw[e];simp[aA.jb,aA.r5,Finset.filter_filter]
lemma zJ (v w:K.bJ):(j3 n v.val).testBit w.val=true<->w≠v:=by have z:=yh w.isLt;unfold j3;rw[eS,z,fo,Cc];by_cases h:w=v;{simp[h]};{have y:w.val≠v.val:=λe=>h (g1 e);simp[h,y]}
lemma uj (v:K.bJ)(b:Nat)(x:∀w:K.bJ,b.testBit w.val=true<->S.h8 (K.bj w)):((gU n (b&&&j3 n v.val)).filter (qE K.q4 (hG K.q4) v.val)).length=(S.kw K.yx (K.bj v)).card:=by
 let y:=(gU n (b&&&j3 n v.val)).filter
  (qE K.q4 (hG K.q4) v.val)
 have r:y.Nodup:=((ez (n:=n)).filter _).filter _;have u:∀w∈y,w<n:=λw h=>(tt.mp (eO.mp h).1).1;have t:=uU y r u
 have z (w:K.bJ):(p7 y).testBit w.val=true<->(S.h8 (K.bj w)/\K.bj w≠K.bj v)/\S.iQ K.yx (K.bj v) (K.bj w):=by
  rw[zL,dU,eO,tt,
   eM,e9,x,K.zJ,K.kX]
  have s:w≠v<->K.bj w≠K.bj v:=⟨λh e=>h (K.jr e),λh e=>h (fZ K.bj e)⟩;rw[s];exact⟨λ⟨⟨_,p⟩,d⟩=>⟨p,d⟩,λ⟨p,d⟩=>⟨⟨w.isLt,p⟩,d⟩⟩
 change y.length=_
 rw[<-t,K.iU _ (λw=>
  (S.h8 w/\w≠K.bj v)/\S.iQ K.yx (K.bj v) w) z]
 congr 1;ext w;simp only[aA.kw,aA.iy,dZ,Finset.mem_erase]
 exact⟨λ⟨inBank,⟨isBranch,other⟩,dom⟩=>⟨⟨other,inBank,isBranch⟩,dom⟩,
  λ⟨⟨other,inBank,isBranch⟩,dom⟩=>⟨inBank,⟨isBranch,other⟩,dom⟩⟩
lemma yA {g:Nat}(f:S.bU≤g):ul K.q4 (hG K.q4) K.bi g=true:=by
 classical
 let b:=qN n^^^K.bi;have t:hV n b=(S.iy K.yx).card:=K.mO;have x (w:K.bJ):K.bj w∈K.yx:=mem_image_of_mem _ (gm w);have p:=S.ke K.j8;simp only[ul,K.jk,e9,dU];refine⟨t.trans_le (p.trans f),e8.mpr ?_⟩;intro l hi;let v:K.bJ:=⟨l,(tt.mp hi).1⟩;let uO:=gU n (gM K.q4 v.val&&&K.bi)
 let q:=((gU n (b&&&j3 n v.val)).filter
  (qE K.q4 (hG K.q4) v.val)).length
 let y:=(gU n (gM K.q4 v.val&&&b)).any (λw=>
  uO.all λj=> !qE K.q4 (hG K.q4) w j)
 apply f5;change uO.length+(if y then 1 else 0)≤2+(g-hV n b)+q;have z0:=S.ov K.sH K.j8 (x v)
 have z (y0:y=true):S.i9 K.yx (K.bj v):=by
  obtain⟨j,hj,zs⟩:=ed.mp y0;obtain⟨zz,i⟩:=tt.mp hj;rw[eM,e9] at i;let w:K.bJ:=⟨j,zz⟩
  refine⟨K.bj w,dZ.mpr ⟨x w,(K.kR w).mp i.2⟩,
   (K.yV v w).mp i.1,?_⟩
  intro u d y1;obtain⟨d,k⟩:=dZ.mp d;obtain⟨d,s⟩:=dZ.mp d;obtain⟨a,_,rfl⟩:=gf.mp d;have c:a.val∈uO:=(by apply tt.mpr;refine⟨a.isLt,?_⟩;rw[eM,e9];exact⟨(K.yV v a).mpr k,(K.Ag a).mpr s⟩);have m:=e8.mp zs a.val c;have r:=(K.kX w a).mpr y1;change (!qE K.q4 (hG K.q4) w.val a.val)=true at m;simp[r] at m
 have e:(if y then (1:Nat) else 0) ≤
  (if S.i9 K.yx (K.bj v) then 1 else 0):=by
  by_cases h:y=true;{simp[h,z h]};{simp[h]}
 have o:q=(S.kw K.yx (K.bj v)).card:=K.uj v b K.kR;rw[t,K.xk v,o];omega
lemma rW (i:Nat)(x:n≤ i):K.bi.testBit i=false:=by unfold bi;rw[zL,cY];intro h;obtain⟨v,_,y⟩:=fp.mp h;have z:=v.isLt;rw[y] at z;omega
lemma kg {v w r:K.bJ}(q:¬S.h8 (K.bj v))(s:¬S.h8 (K.bj w))(p:¬S.h8 (K.bj r))(z:K.nK v w)(y:K.nK v r):w=r:=by
 obtain⟨_,u⟩:=S.uH (K.cWrR v) q (K.cWrR w) z;obtain⟨_,x⟩:=S.uH (K.cWrR w) s (K.cWrR v) (S.gX z);obtain⟨_,t⟩:=S.uH (K.cWrR r) p (K.cWrR v) (S.gX y);apply K.cC
 exact S.l0
  (K.cWrR v) (K.cWrR w) (K.cWrR r) z y u x t
lemma pD {v w:K.bJ}(r:¬S.h8 (K.bj v))(s:¬S.h8 (K.bj w))(z:K.nK v w){a b:K.bJ}(x:K.nK v a)(y:K.nK w b):K.nK a b:=by
 obtain⟨_,t⟩:=S.uH (K.cWrR v) r (K.cWrR w) z;obtain⟨_,u⟩:=S.uH (K.cWrR w) s (K.cWrR v) (S.gX z)
 exact S.mR (K.cWrR v) (K.cWrR w)
  z t u (K.cWrR a) (K.cWrR b) x y
lemma tn {g z:aO}(cQ:g.length=n)(e:∀(v:K.bJ) j,g.length≤j->n4 g v.val j=false)(c:∀v w:K.bJ,n4 g v.val w.val=true->K.nK v w)(yp:∀v w:K.bJ,n4 z v.val w.val=true->¬K.nK v w){zz:Nat}(y0:S.bU≤zz)(kC:ul g z K.bi zz=true):K.bi∈vJ g z zz:=by
 apply qC _ _ _ kC;{intro i h;rw[cQ] at h;exact K.rW i h};{rw[cQ,K.mO];exact (S.ke K.j8).trans y0}
 . intro p hp y1 s l;let v:K.bJ:=⟨p,cQ▸hp⟩;have d:=(K.Ag v).mp y1;have ys (q:Nat) (m:q∈s):q<n:=cQ▸(l q m).2.1;let u (q:Nat) (m:q∈s):K.bJ:=⟨q,ys q m⟩;have t (q:Nat) (m:q∈s):¬S.h8 (K.bj (u q m)):=(K.Ag (u q m)).mp (l q m).2.2
   have o (a b:K.bJ) (xs:¬S.h8 (K.bj a))
    (xp:¬S.h8 (K.bj b)):i8 g z a.val b.val=false:=by
    apply qD (e b);intro x2 i j hi hj x1 x0;let x:K.bJ:=⟨i,cQ▸hi⟩;let y:K.bJ:=⟨j,cQ▸hj⟩;have z0:=K.pD xs xp (c a b x2) (c a x x1) (c b y x0);refine⟨dS.mpr (λyb=>yp x y yb z0),?_⟩;intro eq;have f:y=x:=g1 eq.symm;rw[f] at z0;exact K.p6 x z0
   apply qQ
   . intro q m
     exact nF hp
      (o v (u q m) d (t q m))
      (o (u q m) v (t q m) d)
   . intro q m r hr zs yz
     exact fZ (λw:K.bJ=>w.val) (K.kg d (t q m) (t r hr)
      (c v (u q m) zs) (c v (u r hr) yz))
   . intro q m zs r hr;apply dS.mpr;intro yy
     have eq:=K.kg (t q m) d (t r hr)
      ((K.pE v (u q m)).mp (c v (u q m) zs))
      (c (u q m) (u r hr) yy)
     have k:p=r:=fZ (λw:K.bJ=>w.val) eq;have y2:=(l r hr).1;omega
end aB
end G4.a8
namespace Target
open G4.a8
open G4.a9 (aN aO gV m3 gM ox
 n4 vJ v4 uk hG)
open Finset
def iB:Nat:=164450796
def qX (r c:Nat):Bool:=iB.testBit (6*r+c)
def AB:Y Nat:=List.range 5
def yu:Y Nat:=List.range 6
def rj:Y Nat:=List.range 11
def k8 (m:aN)(r c:Nat):Bool:= !qX r c&&m.all (λ(p,q)=>c !=q&&(qX p c==qX r q))
def xc:Nat->Nat->aN->Y aN
 | 0,_,m=>[m]
 | k+1,r,m=>
  xc k (r+1) m++yu.flatMap (λc=>
   if k8 m r c then xc k (r+1) (m++[(r,c)]) else [])
def kJ:Y aN:=xc 5 0 []
def bI (m:aN):Y Nat:=let z:=m.map (λ(i,j)=>(1<<< i)|||(1<<<(5+j)));let gL:=z.foldl (·|||·) 0;z++((rj.filter (λr=> !gL.testBit r)).map (λr=>1<<<r))
def lP (m:aN)(gH:Bool):Y (Nat×Nat):=
 let z:=bI m
 AB.flatMap (λr=>yu.filterMap (λc=>
  if qX r c==gH then some (gV z r,gV z (5+c)) else none))
def kW (m:aN)(gH:Bool):aO:=m3 (bI m).length (lP m gH)
def gO (z:Nat):Y aN:=kJ.filter λm=> !(vJ (kW m true) (kW m false) z).isEmpty
def pv (left right:Nat×Nat):Prop:=right.2≠left.2/\qX left.1 right.2=qX right.1 left.2
def we (w y:Nat)(x z:aN):Prop:=(∀a∈z,w≤a.1/\a.1<w+y/\a.2<6/\qX a.1 a.2=false)/\z.Pairwise (λa b=>a.1<b.1/\pv a b)/\∀a∈x,∀b∈z,pv a b
lemma o8 (s q:Nat)(x w:aN)(z:we q s x w):x++w∈xc s q x:=by
 induction s generalizing q x w with
 |zero=>
  cases w with
  |nil=>simp[xc]
  |cons a r=>have i:=z.1 a (by simp);omega
 |succ s g=>
  rcases w with _|⟨y,r⟩;{rw[xc];apply dk;exact g (q+1) x [] (by simp[we])}
  . have u:=z.1 y (by simp);have split:=List.pairwise_cons.mp z.2.1
    by_cases t:y.1=q
    . rw[xc];apply d9;apply ef.mpr;refine⟨y.2,f1.mpr u.2.2.1,?_⟩;have v:=λa m=>z.2.2 a m y (by simp);have k:k8 x q y.2=true:=(by simp only[k8,e9];refine⟨by simpa[<- t] using u.2.2.2,?_⟩;apply e8.mpr;intro a m;obtain⟨d,eq⟩:=v a m;simpa[e9,<- t] using And.intro d eq);rw[fI k];have n:(q,y.2)=y:=(by exact g0 t.symm rfl);rw[n];change (x++([y]++r))∈xc s (q+1) (x++[y]);rw[<- dV];apply g (q+1) (x++[y]) r;refine⟨?_,split.2,?_⟩;{intro b e;have h:=z.1 b (di _ e);have p:=(split.1 b e).1;exact⟨by omega,by omega,h.2.2⟩}
      . intro a c b l;rcases eQ.mp c with j|f;{exact z.2.2 a j b (di _ l)};{obtain rfl:=dG.mp f;exact (split.1 b l).2}
    . rw[xc];apply dk;apply g (q+1) x (y::r);refine⟨?_,z.2⟩;intro b l;have h:=z.1 b l;have o:q+1≤b.1:=(by rcases f7.mp l with rfl|ht;{omega};{have p:=(split.1 b ht).1;omega});exact⟨o,by omega,h.2.2⟩
lemma xD {z:aN}(y:we 0 5 [] z):z∈kJ:=by simpa[kJ] using o8 5 0 [] z y
def xX (m:aN)(q:Nat):Nat:=(rj.find? (λx=>gV (bI m) x==q)).getD 0
def pn (m:aN)(v w:Nat):Bool:=v==w||m.any λp=>(v==p.1&&w==5+p.2)||(w==p.1&&v==5+p.2)
def uZ (m:aN):Bool:=(rj.all λv=>decide (gV (bI m) v<(bI m).length)) && (rj.all λv=>rj.all λw=> (gV (bI m) v==gV (bI m) w)==pn m v w) && ((List.range (bI m).length).all λq=>
 decide (xX m q<11) &&
  (gV (bI m) (xX m q)==q))
set_option maxRecDepth 12000 in
lemma rI:kJ.all uZ=true:=by decide +kernel
lemma ou {m:aN}(z:m∈kJ):uZ m=true:=e8.mp rI m z
lemma lZ {m:aN}(y:m∈kJ){v:Nat}(z:v<11):gV (bI m) v<(bI m).length:=by have h:=(dh.mp (dh.mp (ou y)).1).1;exact dW (e8.mp h v (f1.mpr z))
lemma uY {m:aN}(x:m∈kJ){v w:Nat}(y:v<11)(z:w<11):gV (bI m) v=gV (bI m) w<->v=w\/∃p∈m,(v=p.1/\w=5+p.2)\/(w=p.1/\v=5+p.2):=by
 have h₁:=(dh.mp (dh.mp (ou x)).1).2
 have h₂:=e8.mp (e8.mp h₁ v (f1.mpr y)) w
  (f1.mpr z)
 have h:=fT.mp h₂
 calc
  _<->((gV (bI m) v==gV (bI m) w)=true):=fT.symm
  _<->_:=by rw[h];simp[pn,Bool.and_eq_true]
lemma jo {m:aN}(y:m∈kJ){q:Nat}(z:q<(bI m).length):xX m q<11/\gV (bI m) (xX m q)=q:=by have h₁:=(dh.mp (ou y)).2;have h₂:=dh.mp (e8.mp h₁ q (f1.mpr z));exact⟨dW h₂.1,fT.mp h₂.2⟩
lemma pp {m:aN}{gH:Bool}{a b:Nat}:(a,b)∈lP m gH<->∃r<5,∃c<6,qX r c=gH/\gV (bI m) r=a/\gV (bI m) (5+c)=b:=by
 unfold lP;rw[ef];constructor
 . rintro⟨r,z,s⟩;obtain⟨c,w,v⟩:=dI.mp s;have t:=f1.mp z;have q:=f1.mp w
   by_cases h:qX r c=gH
   . have u:gV (bI m) r=a/\gV (bI m) (5+c)=b:=by
      simpa[h] using v
     exact⟨r,t,c,q,h,u.1,u.2⟩
   . simp[h] at v
 . rintro⟨r,z,c,w,h,x,y⟩;refine⟨r,f1.mpr z,?_⟩;exact dI.mpr ⟨c,f1.mpr w,by simp[h,x,y]⟩
lemma lO (m:aN)(gH:Bool):(kW m gH).length=(bI m).length:=by simp[kW,m3]
lemma kV {m:aN}(w:m∈kJ){gH i j}(u:i<(bI m).length)(o:(bI m).length≤j):(gM (kW m gH) i).testBit j=false:=by apply dS.mpr;intro v;obtain⟨⟨a,b⟩,t,y⟩:=(ox (lP m gH) u).mp v;obtain⟨r,p,c,n,_,q,s⟩:=pp.mp t;rcases y with⟨_,x⟩|⟨_,x⟩;{change b=j at x;have z:gV (bI m) (5+c)<(bI m).length:=lZ w (by omega);rw[s,x] at z;omega};{change a=j at x;have z:gV (bI m) r<(bI m).length:=lZ w (by omega);rw[q,x] at z;omega}
lemma mM {m:aN}(x:m∈kJ){gH i j}(z:(gM (kW m gH) i).testBit j=true):i<(bI m).length/\j<(bI m).length:=by
 have y:i<(bI m).length:=by
  by_contra! h;unfold gM at z
  have o:=dv (kW m gH) 0 (n:=i)
   (by simpa[lO] using h)
  rw[o,eg] at z;contradiction
 refine⟨y,?_⟩;by_contra! hj;rw[kV x y hj] at z;contradiction
section aW
variable {α:Type}
def jI (left:Fin 5->α)(right:Fin 6->α)(r:Fin 5):GX (Fin 6):=by
 classical
 exact if h:∃c,left r=right c then some (Classical.choose h) else none
private def entryFromEnds (left:Fin 5->α)(right:Fin 6->α)(r:Fin 5):GX (Nat×Nat):=(jI left right r).map λc=>(r.val,c.val)
def Cd (left:Fin 5->α)(right:Fin 6->α):aN:=(fi 5).filterMap (entryFromEnds left right)
lemma yR {left:Fin 5->α}{right:Fin 6->α}{r c}(h:jI left right r=some c):left r=right c:=by
 unfold jI at h;split_ifs at h with has
 . have z:=Option.some.inj h;rw[<-z];exact dc has
lemma qk {left:Fin 5->α}{right:Fin 6->α}{r c}(y:dH right)(x:left r=right c):jI left right r=some c:=by have z:∃c',left r=right c':=⟨c,x⟩;unfold jI;rw[fE z];exact fZ some (y ((dc z).symm.trans x))
lemma mN {left:Fin 5->α}{right:Fin 6->α}{r p}(h:entryFromEnds left right r=some p):∃c:Fin 6,p=(r.val,c.val)/\left r=right c:=by
 cases z:jI left right r with
 |none=>simp[entryFromEnds,z] at h
 |some c=>have y:(r.val,c.val)=p:=(by simpa[entryFromEnds,z] using h);exact⟨c,y.symm,yR z⟩
lemma sk {left:Fin 5->α}{right:Fin 6->α}(y:dH right)(r:Fin 5)(c:Fin 6):(r.val,c.val)∈Cd left right<->left r=right c:=by constructor;{intro h;obtain⟨w,_,v⟩:=dI.mp h;obtain⟨s,z,u⟩:=mN v;have x:r=w:=g1 (fZ Prod.fst z);have t:c=s:=g1 (fZ Prod.snd z);simpa[x,t] using u};{intro h;apply dI.mpr;refine⟨r,by simp,?_⟩;simp[entryFromEnds,qk y h]}
lemma matching_ready {left:Fin 5->α}{right:Fin 6->α}(y:dH left)(zero:∀r c,left r=right c->qX r.val c.val=false)(x:∀r s c t,left r=right c->left s=right t->qX r.val t.val=qX s.val c.val):we 0 5 [] (Cd left right):=by refine⟨?_,?_,by simp⟩;{intro p o;obtain⟨r,_,m⟩:=dI.mp o;obtain⟨c,rfl,u⟩:=mN m;exact⟨fL _,by simp,c.isLt,zero _ _ u⟩};{unfold Cd;refine List.Pairwise.filterMap _ ?_ (List.pairwise_lt_finRange 5);intro r s z p o k q;obtain⟨c,rfl,u⟩:=mN o;obtain⟨t,rfl,v⟩:=mN q;refine⟨z,?_,x _ _ _ _ u v⟩;intro w;have l:t=c:=g1 w;have n:=y (u.trans ((fZ right l.symm).trans v.symm));exact (ne_of_lt z) n}
variable {N:Nat} {D:au N} (S:D.aA)
variable {left:Fin 5->Fin N} {right:Fin 6->Fin N}
variable (cP:∀r,left r∈D.bS) (cO:∀c,right c∈D.bS)
variable (cM:∀r c,S.c9 (left r) (right c)<->qX r.val c.val=true)
lemma vE:∀r r':Fin 5,r≠r'->∃c:Fin 6,qX r.val c.val≠qX r'.val c.val:=by decide +kernel
lemma vZ:∀c c':Fin 6,c≠c'->∃r:Fin 5,qX r.val c.val≠qX r.val c'.val:=by decide +kernel
include cP cM in
lemma lV:dH (D.bH ∘ left):=by
 intro r y z
 by_contra w
 obtain⟨c,x⟩:=vE r y w;apply x;apply eP.mpr;rw[<- cM r c,<- cM y c];exact S.CE (cP r) (cP y) z (right c)
include cO cM in
lemma lW:dH (D.bH ∘ right):=by
 intro c y z
 by_contra v
 obtain⟨r,x⟩:=vZ c y v;apply x;apply eP.mpr;rw[<- cM r c,<- cM r y];have w:=S.CE (cO c) (cO y) z (left r)
 exact⟨λh=>S.gX (w.mp (S.gX h)),
  λh=>S.gX (w.mpr (S.gX h))⟩
include cP cO cM in
lemma uJ (r:Fin 5)(c:Fin 6)(y:D.bH (left r)=D.bH (right c)):qX r.val c.val=false:=by apply dS.mpr;intro z;exact S.i7 (cP r) (cO c) ((cM r c).mpr z) y
include cP cO cM in
lemma tD (r y:Fin 5)(c z:Fin 6)(w:D.bH (left r)=D.bH (right c))(x:D.bH (left y)=D.bH (right z)):qX r.val z.val=qX y.val c.val:=by
 apply eP.mpr;rw[<- cM r z,<- cM y c];have a:=S.CE (cP r) (cO c) w (right z);have b:=S.CE (cP y) (cO z) x (right c)
 exact⟨λh=>b.mpr (S.gX (a.mp h)),
  λh=>a.mpr (S.gX (b.mp h))⟩
include cP cO cM in
lemma yZ:we 0 5 [] (Cd (D.bH ∘ left) (D.bH ∘ right)):=matching_ready (lV S cP cM) (uJ S cP cO cM) (tD S cP cO cM)
include cO cM in
lemma sB (r:Fin 5)(c:Fin 6):(r.val,c.val)∈Cd (D.bH ∘ left) (D.bH ∘ right)<->D.bH (left r)=D.bH (right c):=sk (lW S cO cM) r c
end aW
structure aD {N:Nat} {D:au N} (S:D.aA) where
 bV:Fin 11->Fin N
 bL:∀v,bV v∈D.bS
 bM:∀(r:Fin 5) (c:Fin 6),
   S.c9 (bV (fJ 6 r)) (bV (fU 5 c))<->qX r.val c.val=true
namespace aD
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
abbrev mn (r:Fin 5):Fin N:=K.bV (fJ 6 r)
abbrev col (c:Fin 6):Fin N:=K.bV (fU 5 c)
def bq:aN:=Cd (D.bH ∘ K.mn) (D.bH ∘ K.col)
lemma matching_ready:we 0 5 [] K.bq:=yZ S (λ_=>K.bL _) (λ_=>K.bL _) K.bM
lemma jY (r:Fin 5)(c:Fin 6):(r.val,c.val)∈K.bq<->D.bH (K.mn r)=D.bH (K.col c):=sB S (λ_=>K.bL _) K.bM r c
lemma n2:dH (D.bH ∘ K.mn):=lV S (λ_=>K.bL _) K.bM
lemma jy:dH (D.bH ∘ K.col):=lW S (λ_=>K.bL _) K.bM
lemma y9:K.bq∈kJ:=xD K.matching_ready
lemma nW (v:Fin 11)(z:v.val<5):v=fJ 6 (⟨v.val,z⟩:Fin 5):=g1 rfl
lemma ot (v:Fin 11)(z:¬v.val<5):v=fU 5 (⟨v.val-5,by have:=v.isLt;omega⟩:Fin 6):=by
 apply g1
 simp
 omega
lemma ol (v w:Fin 11):D.bH (K.bV v)=D.bH (K.bV w)<->v=w\/∃p∈K.bq,(v.val=p.1/\w.val=5+p.2)\/(w.val=p.1/\v.val=5+p.2):=by
 constructor;{intro y;by_cases o:v.val<5<;>by_cases s:w.val<5;{left;rw[nW v o,nW w s] at y;apply g1;exact fZ (λq:Fin 5=>q.val) (K.n2 y)};{right;rw[nW v o,ot w s] at y;have j:=w.isLt;have x:=(K.jY ⟨v.val,o⟩ ⟨w.val-5,by omega⟩).mpr y;exact⟨(v.val,w.val-5),x,g3 ⟨rfl,by omega⟩⟩};{right;rw[ot v o,nW w s] at y;have i:=v.isLt;have x:=(K.jY ⟨w.val,s⟩ ⟨v.val-5,by omega⟩).mpr y.symm;exact⟨(w.val,v.val-5),x,g2 ⟨rfl,by omega⟩⟩};{left;rw[ot v o,ot w s] at y;have h:v.val-5=w.val-5:=fZ Fin.val (K.jy y);exact g1 (by omega)}}
 . rintro (rfl|⟨p,hp,hpair⟩);{rfl}
   . obtain⟨_,l,k,_⟩:=K.matching_ready.1 p hp;let r:Fin 5:=⟨p.1,by simpa using l⟩;let c:Fin 6:=⟨p.2,k⟩;have z:=(K.jY r c).mp hp;rcases hpair with⟨m,n⟩|⟨n,m⟩;{have t:v=fJ 6 r:=g1 m;have u:w=fU 5 c:=g1 (by simpa[c,ft] using n);simpa only [t,u] using z};{have t:w=fJ 6 r:=g1 n;have u:v=fU 5 c:=g1 (by simpa[c,ft] using m);simpa only [t,u] using z.symm}
lemma lU (v w:Fin 11):D.bH (K.bV v)=D.bH (K.bV w)<->gV (bI K.bq) v.val=gV (bI K.bq) w.val:=by rw[K.ol,uY K.y9 v.isLt w.isLt];simp only[Fin.ext_iff]
abbrev bJ:=Fin (bI K.bq).length
def qm (v:Fin 11):K.bJ:=⟨gV (bI K.bq) v.val,lZ K.y9 v.isLt⟩
def j7 (q:K.bJ):Fin 11:=
 ⟨xX K.bq q.val,
  (jo K.y9 q.isLt).1⟩
lemma kd (q:K.bJ):K.qm (K.j7 q)=q:=g1 (jo K.y9 q.isLt).2
lemma lk (v:Fin 11):D.bH (K.bV (K.j7 (K.qm v)))=D.bH (K.bV v):=by apply (K.lU _ _).mpr;exact fZ Fin.val (K.kd (K.qm v))
def bo:aB S (bI K.bq).length where
 bj q:=K.bV (K.j7 q)
 cWrR q:=K.bL (K.j7 q)
 cC:=by intro p q t;have z:=(K.lU _ _).mp t;have u:K.qm (K.j7 p)=K.qm (K.j7 q):=g1 z;rwa[K.kd,K.kd] at u
lemma hX (v w:Fin 11):K.bo.nK (K.qm v) (K.qm w)<->S.c9 (K.bV v) (K.bV w):=by
 have first:=S.CE (K.bo.cWrR _) (K.bL v) (K.lk v)
  (K.bo.bj (K.qm w))
 have z:=S.CE (K.bo.cWrR _) (K.bL w) (K.lk w)
  (K.bV v)
 exact first.trans ⟨λh=>S.gX (z.mp (S.gX h)),
  λh=>S.gX (z.mpr (S.gX h))⟩
lemma sy (r:Fin 5)(c:Fin 6):(gM K.bo.q4 (K.qm (fJ 6 r)).val).testBit (K.qm (fU 5 c)).val=qX r.val c.val:=by apply eP.mpr;rw[K.bo.yV];exact (K.hX _ _).trans (K.bM r c)
lemma D8 {gH:Bool}{v w:K.bJ}(h:(gM (kW K.bq gH) v.val).testBit w.val=true):(gM K.bo.q4 v.val).testBit w.val=gH:=by obtain⟨e,l,t⟩:=(ox (lP K.bq gH) v.isLt).mp h;rcases e with⟨a,b⟩;obtain⟨r,m,c,k,u,i,j⟩:=pp.mp l;let o:Fin 5:=⟨r,m⟩;let n:Fin 6:=⟨c,k⟩;have q:(K.qm (fJ 6 o)).val=a:=i;have s:(K.qm (fU 5 n)).val=b:=j;have z:=K.sy o n;rw[q,s] at z;have p:(gM K.bo.q4 a).testBit b=gH:=z.trans u;rcases t with⟨x,y⟩|⟨x,y⟩;{change a=v.val at x;change b=w.val at y;rwa[x,y] at p};{change b=v.val at x;change a=w.val at y;rw[x,y] at p;apply eP.mpr;rw[<- p,K.bo.yV,K.bo.yV];exact K.bo.pE _ _}
lemma uE {u:Nat}(x:S.bU≤u):K.bo.bi∈vJ (kW K.bq true) (kW K.bq false) u:=by
 have q:=lO K.bq true;have y:∀a b,n4 (kW K.bq true) a b=true->n4 K.bo.q4 a b=true:=(by intro a b h;obtain⟨r,s⟩:=mM K.y9 h;exact K.D8 (v:=⟨a,r⟩) (w:=⟨b,s⟩) h);have z:∀a b,n4 (kW K.bq false) a b=true->n4 (hG K.bo.q4) a b=true:=(by intro a b h;obtain⟨r,s⟩:=mM K.y9 h;let v:K.bJ:=⟨a,r⟩;let w:K.bJ:=⟨b,s⟩;apply (K.bo.F0 v w).mpr;intro p;have no:=K.D8 (v:=v) (w:=w) h;have t:=(K.bo.yV v w).mpr p;rw[no] at t;contradiction)
 have kC:=uk (q.trans K.bo.jk.symm) y z
  (K.bo.yA x)
 apply K.bo.tn q _ _ _ x kC;{intro v j o;rw[q] at o;exact kV K.y9 v.isLt o};{intro v w h;exact (K.bo.yV v w).mp (y _ _ h)};{intro v w h;exact (K.bo.F0 v w).mp (z _ _ h)}
end aD
end Target
namespace Target
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open G4.a8
open G4.a9 (aN aO vJ rz v4 ul)
structure aE where
 bq:aN
 cD:aO
 cE:aO
 cF:aO
 cG:Y Nat
def aE.check (mn:aE):Bool:=
 decide (kW mn.bq true=mn.cD/\
  kW mn.bq false=mn.cE/\
  v4 mn.cD mn.cE=mn.cF/\
  (rz mn.cD mn.cF mn.cD.length 0 6 0).filter
   (λu=>ul mn.cD mn.cE u 6)=mn.cG)
def aE.cases (mn:aE):Y (aN×Nat):=mn.cG.map λu=>(mn.bq,u)
lemma aE.mask_mem {N:Nat}{D:au N}{S:D.aA}(K:aD S)(w:S.bU≤6){mn:aE}(y:mn.bq=K.bq)(ou:mn.check=true):K.bo.bi∈mn.cG:=by obtain⟨u,v,z,kC⟩:=dW (show decide _=true from ou);rw[y] at u v;have x:=K.uE w;unfold vJ at x;rwa[u,v,z,kC] at x
def pMM:Y (aN×Y Nat):=[([],[1744]),([(4,5)],[705]),([(3,3),(4,1)],[450]),([(3,3),(4,4)],[450]),([(3,3),(4,5)],[450]),([(2,1),(4,5)],[480]),([(2,3)],[976]),([(2,3),(4,2)],[450]),([(2,3),(4,4)],[450]),([(2,5)],[720]),([(2,5),(4,1)],[322,480]),([(1,3)],[976]),([(1,3),(4,1)],[450]),([(1,3),(4,2)],[450]),([(1,3),(2,5)],[340,464]),([(1,3),(2,5),(4,1)],[129,140,196]),([(1,4),(4,5)],[480]),([(1,4),(2,1)],[273,274,480]),([(1,4),(2,1),(4,5)],[5,129,6,130,208,224]),([(1,4),(2,1),(3,2)],[25,145,17,193,65,26,146,18,194,66,20,24,144,224,96]),([(1,5)],[720]),([(1,5),(4,4)],[194,480]),([(1,5),(2,3)],[340,464]),([(1,5),(2,3),(4,4)],[66,76,196]),([(0,0)],[992]),([(0,0),(4,2)],[418,452,360,480]),([(0,0),(4,5)],[262,42,354,98,290,322,156,388,168,480,224,352,416,448]),([(0,0),(3,2)],[432,480]),([(0,0),(3,3)],[284,496,240,480]),([(0,0),(3,3),(4,5)],[26,10,18,66,28,140,12,52,20,228,100,164,196,68,136,48,224,96,192]),([(0,0),(2,3)],[14,262,28,404,148,276,496,240,368,432,464,480]),([(0,0),(2,3),(4,2)],[26,138,18,162,34,130,20,228,100,164,36,196,68,132,24,200,72,136,224]),([(0,0),(2,5)],[22,134,50,162,28,140,276,388,368,112,304,336,480,224,352,416,448]),([(0,0),(2,5),(3,2)],[26,74,50,18,98,66,20,68,152,24,200,72,176,48,144,224,96,192]),([(0,0),(1,3)],[14,262,28,308,52,276,496,240,368,432,464,480]),([(0,0),(1,3),(4,2)],[26,138,18,194,66,130,20,228,100,164,36,196,68,132,24,168,40,136,224]),([(0,0),(1,3),(2,5)],[6,10,130,52,20,88,24,240,112,176,48,208,144,224,96]),([(0,0),(1,5)],[22,134,274,386,28,140,52,164,368,112,304,336,480,224,352,416,448]),([(0,0),(1,5),(3,2)],[26,74,146,18,194,66,20,68,56,24,104,72,176,48,144,224,96,192]),([(0,0),(1,5),(2,3)],[6,146,18,12,36,88,24,240,112,176,48,208,144,224,192]),([(0,1),(4,4)],[480]),([(0,1),(3,3)],[284]),([(0,1),(3,3),(4,4)],[26,140,12,196,152,144,224]),([(0,1),(1,3)],[21,28,276,464]),([(0,1),(1,5)],[21,273,22,274,28,336,480]),([(0,1),(1,5),(4,4)],[5,6,138,224]),([(0,1),(1,5),(3,2)],[25,145,17,26,74,146,18,194,20,24,72,144,224,96,192]),([(0,4),(4,1)],[480]),([(0,4),(3,3)],[284]),([(0,4),(3,3),(4,1)],[26,148,20,196,152,136,224]),([(0,4),(2,3)],[21,28,276,464]),([(0,4),(2,5)],[21,81,22,82,28,208,480]),([(0,4),(2,5),(4,1)],[5,6,138,224]),([(0,4),(2,5),(3,2)],[25,81,17,26,138,82,18,194,20,24,136,80,224,160,192])]
def GD (bq:aN):Y Nat:=(pMM.lookup bq).getD []
def CK (bq:aN):aE:=let y:=kW bq true;let z:=kW bq false;⟨bq,y,z,v4 y z,GD bq⟩
def rZ:Y aE:=kJ.map CK
lemma AC:kJ=rZ.map aE.bq:=by simp[rZ,List.map_map,Function.comp_def,CK]
def CJ (bq:aN):Bool:=G4.a9.pq (G4.a9.AL (kW bq true) (kW bq false) 6) (GD bq)
def BD (z:Nat):Y aN:=(kJ.drop z).take 15
lemma Fk:(BD 0).all CJ=true:=by decide +kernel
lemma DS:(BD 15).all CJ=true:=by decide +kernel
lemma DR:(BD 30).all CJ=true:=by decide +kernel
lemma DQ:(BD 45).all CJ=true:=by decide +kernel
lemma DP:(kJ.drop 60).all CJ=true:=by decide +kernel
lemma Fl:kJ=BD 0++BD 15++BD 30++BD 45++kJ.drop 60:=by unfold BD;rw[show kJ.drop 0=kJ from rfl,dV,dV,dV];rw[show kJ.drop 60=(kJ.drop 45).drop 15 by simp[List.drop_drop],da];rw[show kJ.drop 45=(kJ.drop 30).drop 15 by simp[List.drop_drop],da];rw[show kJ.drop 30=(kJ.drop 15).drop 15 by simp[List.drop_drop],da];rw[da]
lemma o0:kJ.all CJ=true:=by rw[Fl];simp only[List.all_append,Bool.and_self,Fk,DS,DR,DQ,DP]
lemma u9:rZ.all aE.check=true:=by rw[rZ,List.all_map];apply e8.mpr;intro bq y;have z:=e8.mp o0 bq y;simp only[CJ,G4.a9.qO,G4.a9.AK] at z;simpa[CK,aE.check,vJ] using z
def DY:Y (aN×Nat):=rZ.flatMap aE.cases
lemma qT {N:Nat}{D:au N}{S:D.aA}(K:aD S)(v:S.bU≤6):(K.bq,K.bo.bi)∈DY:=by have y:=K.y9;rw[AC] at y;obtain⟨mn,z,x⟩:=fp.mp y;have w:=mn.mask_mem K v x (e8.mp u9 mn z);apply ef.mpr;refine⟨mn,z,fp.mpr ?_⟩;exact⟨_,w,by rw[x]⟩
end Target
namespace G4.a8.au.aA
open Finset
variable {N:Nat} {D:au N} (S:D.aA)
def hZ (_:D.aA)(x y z:Fin N):Prop:=D.bX x=false/\z∈D.b8 x/\D.bT {y} z=true/\∀other∈D.b8 x,other≠z->D.bT {y} other=false
lemma xR {g v a b:Fin N}(w:S.hZ g v a)(y:S.hZ g v b):a=b:=by
 by_contra x
 have z:=w.2.2.2 b y.2.1 (Ne.symm x);exact dF (z.symm.trans y.2.2.1)
lemma kN {g v a b:Fin N}(s:D.bX g=false)(u:a∈D.b8 g)(r:b∈D.b8 g)(y:a≠b)(z:D.bT {v} a=true)(no:D.bT {v} b=false):S.hZ g v a:=by refine⟨s,u,z,?_⟩;intro w x t;rw[AI u r y,dY,dp] at x;exact (x.resolve_left t)▸no
lemma x8 {v w:Fin N}(o:v∈D.bS)(p:w∈D.bS)(h:S.c9 v w):∃g a b,a≠b/\S.hZ g v a/\S.hZ g w b:=by
 obtain⟨g,y,_,_,a,u,b,x,z,q,s,r,t⟩:=S.uF o p h
 exact⟨g,a,b,z,S.kN y u x z q r,
  S.kN y x u z.symm t s⟩
lemma rn {u g:Fin N}(v:u∈D.bS)(z:D.qZ u g):S.hZ g u (D.bH u):=by refine⟨z.2,D.tE z,S.o6 v,?_⟩;intro w t x;apply dS.mpr;intro y;exact D.jH z t x ((D.Da v z w).mp y)
lemma qa {u v g:Fin N}(q:u∈D.bS)(r:v∈D.bS)(x:S.c9 u v)(y:D.qZ u g):∃parent,parent≠D.bH u/\S.hZ g v parent:=by
 obtain⟨z,s,t⟩:=D.l9 y;have zero:D.bT {v} (D.bH u)=false:=by apply dS.mpr;intro w;exact (S.jE q r w) x
 exact⟨z,t,S.kN y.2 s (D.tE y) t
  (S.lT q r x y s t) zero⟩
lemma o4 {u v g:Fin N}(z:u∈D.bS)(h:S.hZ g v (D.bH u)):∀w,S.c9 u w->S.c9 v w:=S.vD z h.2.2.1
lemma oC {g v a:Fin N}(x:S.hZ g v a):g∈gP D.b8 (S.be v):=by
 rcases x with⟨p,r,be,z⟩;have t:g∉D.bS:=by intro t;simp[D.bZ _ t] at r
 have o:∃b∈D.b8 g,b≠a:=by
  have card:=D.cz _ t
  obtain⟨b,u⟩:=gv.mp (show 0<((D.b8 g).erase a).card by
   rw[gA r,card]
   decide)
  exact⟨b,g5 u,g6 u⟩
 obtain⟨b,u,q⟩:=o;have s:g∉S.be v:=(by intro w;have y:=S.m5.mp w;rw[D.cl _ _ t,fu (by simp[p]),dU] at y;exact dF ((z b u q).symm.trans (y b u)));simp only[gP,dZ,gm,true_and];exact⟨s,a,S.m5.mpr be,r⟩
lemma z3 {v:Fin N}(t:v∈D.bS)(z:O (Fin N))(y:∀w∈z,2≤D.bf w)(x:O (Fin N))(u:∀g∈x,∃parent,S.hZ g v parent):x.card≤1+(S.be v ∩ z).card+(S.bU-z.card):=by apply Nat.le_trans _ (S.jp t z y);apply gn;intro g r;obtain⟨p,s⟩:=u g r;exact S.oC s
end G4.a8.au.aA
namespace G4.ad
structure aF where
 bt:Nat
 bu:Nat
 bA:Nat
 bB:Nat
 bC:Nat
 bD:Nat
deriving DecidableEq
abbrev H0 (a b c d:Nat):aF:=⟨a,b,c,d,0,0⟩
abbrev H1 (a b:Nat):aF:=⟨a,b,0,0,0,0⟩
abbrev H2 (a b c:Nat):aF:=⟨a,b,c,0,0,0⟩
abbrev H3 (a b d:Nat):aF:=⟨a,b,0,d,0,0⟩
def lQ (c:aF):aF:=⟨c.bu,c.bt,c.bB,c.bA,c.bD,c.bC⟩
def kf (v:Nat)(c:aF):aF:=if c.bt.testBit v then c else lQ c
def hD (v:Nat)(c:aF):Bool:=(c.bt|||c.bu).testBit v
def uu (a b:aF):GX aF:=
 let r:aF:=⟨a.bt|||b.bt,a.bu|||b.bu,a.bA|||b.bA,
  a.bB|||b.bB,a.bC|||b.bC,a.bD|||b.bD⟩
 if (r.bt&&&r.bu) !=0||(r.bt&&&r.bA) !=0||(r.bu&&&r.bB) !=0 ||
  (a.bC !=0&&b.bC !=0)||(a.bD !=0&&b.bD !=0)
 then none else some r
def jF {α:Type}:Y α->Y (α×Y α)
 | []=>[]
 | h::t=>(h,t)::(jF t).map λ(x,z)=>(x,h::z)
def iH {α:Type}:Y α->Y (α×α×Y α)
 | []=>[]
 | a::z=>
  (jF z).map (λ(b,j3)=>(a,b,j3)) ++
  (iH z).map (λ(b,c,j3)=>(b,c,a::j3))
def next (v:Nat)(y:Y aF):Y (Y aF):=
 let gL:=y.filter (hD v);let x:=y.filter (λc=> !hD v c)
 (iH gL).filterMap λ(a,b,w)=>
  (uu (kf v a) (kf v b)).map λz=>z::(w++x)
def xq (v:Nat):Y aF->Nat
 | []=>0
 | c :: z=>(if hD v c then 1 else 0)+xq v z
lemma xo (v:Nat):∀cuts,xq v cuts=(cuts.filter (hD v)).length
 | []=>rfl
 | c :: z=>by simp only[xq,eD,xo v z];cases hD v c<;>simp[ft]
def y5 (v:Nat):Y aF->Y aF×Y aF
 | []=>([],[])
 | c :: z=>let r:=y5 v z;if hD v c then (c::r.1,r.2) else (r.1,c::r.2)
lemma y4 (v:Nat):∀cuts,y5 v cuts=(cuts.filter (hD v),cuts.filter (λc=> !hD v c))
 | []=>rfl
 | c :: z=>by simp only[y5,y4 v z,eD];cases hD v c<;>rfl
lemma gB (x v:Nat):beq (land x (shiftLeft 1 v)) 0= !x.testBit v:=by
 apply eP.mpr;rw[fR,dX];constructor;{intro h;have y:=fZ (·.testBit v) h;change (x&&&(1<<<v)).testBit v=(0:Nat).testBit v at y;rw[eM,eg,eo,fK,Nat.testBit_two_pow_self,fe] at y;exact y}
 . intro h;change x&&&(1<<<v)=0;apply dg;intro k;rw[eM,eg,eo,fK,dy];by_cases z:v=k;{subst z;simp[h]};{simp[z]}
def jA (z:Nat)(c:aF):aF:=match beq (land c.bt z) 0 with | true=>lQ c | false=>c
lemma td (v:Nat)(c:aF):jA (shiftLeft 1 v) c=kf v c:=by unfold jA kf;rw[gB];cases c.bt.testBit v<;>rfl
def yw (z:Nat):Y aF->Nat
 | []=>0
 | c :: y=>
  match beq (land (lor c.bt c.bu) z) 0 with | true=>yw z y | false=>Nat.add 1 (yw z y)
lemma yv (v:Nat):∀cuts,yw (shiftLeft 1 v) cuts=xq v cuts
 | []=>rfl
 | c :: z=>by unfold yw xq hD;rw[gB,yv v z];cases (c.bt|||c.bu).testBit v<;>simp
def x7 (z:Nat):Y aF->Y aF×Y aF
 | []=>([],[])
 | c :: y=>let r:=x7 z y;match beq (land (lor c.bt c.bu) z) 0 with | true=>(r.1,c::r.2) | false=>(c::r.1,r.2)
lemma wm (v:Nat):∀cuts,x7 (shiftLeft 1 v) cuts=y5 v cuts
 | []=>rfl
 | c :: z=>by unfold x7 y5 hD;rw[gB,wm v z];cases (c.bt|||c.bu).testBit v<;>rfl
def jq (a b:aF):GX aF:=
 let y:=lor a.bt b.bt;let z:=lor a.bu b.bu
 match beq (land y z) 0 with
 |false=>none
 |true=>
  let w:=lor a.bA b.bA
  match beq (land y w) 0 with
  |false=>none
  |true=>
   let x:=lor a.bB b.bB
   match beq (land z x) 0 with
   |false=>none
   |true=>
    match beq a.bC 0 with
    |false=>
     match beq b.bC 0 with
     |false=>none
     |true=>
      match beq a.bD 0 with
      |false=>
       match beq b.bD 0 with | false=>none | true=>some ⟨y,z,w,x,lor a.bC b.bC,lor a.bD b.bD⟩
      |true=>some ⟨y,z,w,x,lor a.bC b.bC,lor a.bD b.bD⟩
    |true=>
     match beq a.bD 0 with
     |false=>
      match beq b.bD 0 with | false=>none | true=>some ⟨y,z,w,x,lor a.bC b.bC,lor a.bD b.bD⟩
     |true=>some ⟨y,z,w,x,lor a.bC b.bC,lor a.bD b.bD⟩
lemma sj (a b:aF):jq a b=uu a b:=by
 have y:∀x:Nat,beq x 0=(x==0):=λx=>eP.mpr (by simp[Nat.beq_eq]);have z:∀x:Nat,(x !=0)= !(x==0):=λx=>rfl;let v:=a.bt|||b.bt;let w:=a.bu|||b.bu;let t:=a.bA|||b.bA;let u:=a.bB|||b.bB;unfold jq uu;dsimp only;change (match beq (v&&&w) 0 with|false=>none|true=>match beq (v&&&t) 0 with|false=>none|true=>match beq (w&&&u) 0 with|false=>none|true=>match beq a.bC 0 with|false=>(match beq b.bC 0 with|false=>none|true=>match beq a.bD 0 with|false=>(match beq b.bD 0 with|false=>none|true=>some _)|true=>some _)|true=>match beq a.bD 0 with|false=>(match beq b.bD 0 with|false=>none|true=>some _)|true=>some _)=_;rw[y,y,y,y,y,y,y,z,z,z,z,z,z,z];cases (v&&&w==0);{rfl}
 . cases (v&&&t==0);{rfl}
   . cases (w&&&u==0);{rfl};{cases (a.bC==0)<;>cases (b.bC==0)<;>cases (a.bD==0)<;>cases (b.bD==0)<;>rfl}
lemma n9 {α:Type}:∀{s:Y α} {x:α} {z:Y α},(x,z)∈jF s->∃v w,s=v++x::w/\z=v++w
 | [],_,_,h=>by cases h
 | h :: t,x,z,r=>by simp only[jF,f7,fp] at r;rcases r with y|⟨⟨o,n⟩,u,y⟩;{cases y;exact⟨[],t,rfl,rfl⟩};{cases y;obtain⟨v,w,q,p⟩:=n9 u;exact⟨h::v,w,by simp[q],by simp[p]⟩}
lemma ml {α:Type}:∀{q:Y α} {a b:α} {z:Y α},(a,b,z)∈iH q->∃u v w,q=u++a::(v++b::w)/\z=u++v++w
 | [],_,_,_,h=>by cases h
 | h :: t,a,b,z,p=>by simp only[iH,eQ,fp] at p;rcases p with⟨⟨n,o⟩,y,x⟩|⟨⟨m,n,o⟩,y,x⟩;{cases x;obtain⟨v,w,s,r⟩:=n9 y;exact⟨[],v,w,by simp[s],by simp[r]⟩};{cases x;obtain⟨u,v,w,s,r⟩:=ml y;exact⟨h::u,v,w,by simp[s],by simp[r]⟩}
def lG (u:Nat)(s:aF)(y:Y aF):Y aF->Y aF->Y (Y aF)->Y (Y aF)
 | [],_,x=>x
 | b :: t,z,x=>let v:=match jq s (jA u b) with | none=>x | some w=>(w::z.reverseAux (t++y))::x;lG u s y t (b::z) v
lemma kp (u:Nat)(s:aF)(y:Y aF):∀t z w x,x∈w->x∈lG u s y t z w
 | [],_,_,_,v=>v
 | b :: t,z,w,x,v=>by unfold lG;dsimp only;apply kp;cases jq s (jA u b);{exact v};{exact di _ v}
lemma nx (v:Nat)(u b:aF)(y:Y aF):∀left right z x w,jq u (jA v b)=some w->(w::((z.reverse++left)++right++y))∈lG v u y (left++b::right) z x
 | [],right,z,x,w,t=>by simp only[eV,eT,lG,t];rw[dV,<- List.reverseAux_eq];exact kp v u y right (b::z) _ _ dE
 | c :: s,right,z,x,w,t=>by simp only[ei,lG];simpa[e3,dV] using nx v u b y s right (c::z) _ w t
def si (w:Nat)(y:Y aF):Y aF->Y aF->Y (Y aF)->Y (Y aF)
 | [],_,x=>x
 | a :: as,z,x=>si w y as (a::z) (lG w (jA w a) y as z x)
lemma p8 (v:Nat)(x:Y aF):∀xs z w y,y∈w->y∈si v x xs z w
 | [],_,_,_,u=>u
 | a :: as,z,w,y,u=>p8 v x as (a::z) _ y (kp v (jA v a) x as z w y u)
lemma p9 (v:Nat)(a b:aF)(y:Y aF):∀p1 t u z x w,jq (jA v a) (jA v b)=some w->(w::((z.reverse++p1)++t++u++y))∈si v y (p1++a::(t++b::u)) z x
 | [],t,u,z,x,w,s=>by simp only[eV,eT,si];apply p8;have h:=nx v (jA v a) b y t u z x w s;simpa[dV] using h
 | c :: r,t,u,z,x,w,s=>by simp only[ei,si];simpa[e3,dV] using p9 v a b y r t u (c::z) _ w s
def wt (v:Nat)(z:Y aF):Y (Y aF):=let y:=shiftLeft 1 v;let p:=x7 y z;si y p.2 p.1 [] []
lemma mD (v:Nat)(z:Y aF){x:Y aF}(s:x∈next v z):x∈wt v z:=by
 unfold next at s;simp only[dI,Option.map_eq_some_iff] at s;obtain⟨⟨a,b,q⟩,t,w,r,rfl⟩:=s;obtain⟨n,o,p,y,u⟩:=ml t;unfold wt;dsimp only;rw[wm,y4];dsimp only;rw[y,u]
 have h:=p9 (shiftLeft 1 v) a b (z.filter (λc=> !hD v c)) n o p [] [] w
  (by rw[td,td,sj];exact r)
 simpa[dV] using h
def yo (y:Y Nat)(z:Y aF)(v:Nat):Nat:=((z.filter (hD v)).length-y.getD v 0)
lemma q7 {α:Type}(z y:Y α)(gG:α):(gG,z++y)∈jF (z++gG::y):=by
 induction z with
 |nil=>simp[jF]
 |cons a x w=>rw[ei,ei,jF];apply di;exact fp.mpr ⟨(gG,x++y),w,rfl⟩
lemma oR {α:Type}(w z y:Y α)(a b:α):(a,b,w++z++y)∈iH (w++a::(z++b::y)):=by
 induction w with
 |nil=>apply dk;exact fp.mpr ⟨(b,z++y),q7 z y b,rfl⟩
 |cons x v u=>rw[ei,ei,ei,iH];apply d9;exact fp.mpr ⟨(a,b,v++z++y),u,rfl⟩
def mC (a b:aF):Bool:=
 match beq a.bt b.bt with
 |false=>Nat.blt a.bt b.bt
 |true=>
  match beq a.bu b.bu with
  |false=>Nat.blt a.bu b.bu
  |true=>
   match beq a.bA b.bA with | false=>Nat.blt a.bA b.bA | true=>ble a.bB b.bB
def insert (x:aF):Y aF->Y aF
 | []=>[x]
 | y::z=>match mC x y with|true=>x::y::z|false=>y::insert x z
def yF (y:Y aF):Y aF:=y.foldr (λc z=>let d:=lQ c;insert (match mC c d with|true=>c|false=>d) z) []
structure aG (cap:Y Nat) where
 side:Nat->Nat->Bool->Bool
 cH:∀gate v,side gate v false=true->side gate v true=false
 capacity:∀(v:Nat) (gates:Y Nat),gates.Nodup ->
   (∀g∈gates,∃b,side g v b=true)->gates.length≤cap.getD v 0
structure aH {cap:Y Nat} (M:aG cap) (c:aF) (g:Nat) (o:Bool):Prop where
 left:∀v,c.bt.testBit v=true->M.side g v o=true
 right:∀v,c.bu.testBit v=true->M.side g v (!o)=true
 forbidsLeft:∀v,c.bA.testBit v=true->M.side g v o=false
 forbidsRight:∀v,c.bB.testBit v=true->M.side g v (!o)=false
def qW (c:aF):Prop:=c.bC=0/\c.bD=0
def qY {y:Y Nat}(M:aG y)(z:Y aF):Prop:=∀c∈z,qW c/\∃code:Nat×Bool,aH M c code.1 code.2
lemma noDouble {z:Y Nat}(M:aG z){g v:Nat}{o:Bool}(a:M.side g v o=true)(b:M.side g v (!o)=true):False:=by cases o;{exact dF ((M.cH g v a).symm.trans b)};{exact dF ((M.cH g v b).symm.trans a)}
lemma paintedFlip {z:Y Nat}{M:aG z}{g:Nat}{o:Bool}{c:aF}(h:aH M c g o):aH M (lQ c) g (!o):=by refine⟨h.right,?_,h.forbidsRight,?_⟩;{simpa[lQ] using h.left};{simpa[lQ] using h.forbidsLeft}
lemma o5 {x:Y Nat}{M:aG x}{g v:Nat}{o:Bool}{c:aF}(h:aH M c g o)(wd:hD v c=true):∃color:Bool,aH M (kf v c) g color/\M.side g v color=true:=by rw[hD,f0,eN] at wd;by_cases z:c.bt.testBit v=true;{exact⟨o,by simpa[kf,z] using h,h.left _ z⟩};{have y:=wd.resolve_left z;exact⟨!o,by simpa[kf,z] using paintedFlip h,h.right _ y⟩}
lemma wF {c:aF}(z:qW c)(v:Nat):qW (kf v c):=by rcases z with⟨a,b⟩;by_cases y:c.bt.testBit v=true<;>simp[kf,y,qW,lQ,a,b]
lemma noOverlap {p q:Nat}(z:∀v,p.testBit v=true->q.testBit v=true->False):p&&&q=0:=by
 apply dg;intro v;simp only[eM,eg];cases x:p.testBit v<;>cases y:q.testBit v<;>first
 | rfl
 | exact False.elim (z v x y)
lemma paintedMerge {p:Y Nat}{M:aG p}{g:Nat}{o:Bool}{a b:aF}(q:aH M a g o)(s:aH M b g o)(t:qW a)(n:qW b):∃r,uu a b=some r/\qW r/\aH M r g o:=by
 let r:aF:=⟨a.bt|||b.bt,a.bu|||b.bu,a.bA|||b.bA,
  a.bB|||b.bB,a.bC|||b.bC,a.bD|||b.bD⟩
 have all:aH M r g o:=by constructor;{intro v h;simp only[r,f0,eN] at h;exact h.elim (q.left v) (s.left v)};{intro v h;simp only[r,f0,eN] at h;exact h.elim (q.right v) (s.right v)};{intro v h;simp only[r,f0,eN] at h;exact h.elim (q.forbidsLeft v) (s.forbidsLeft v)};{intro v h;simp only[r,f0,eN] at h;exact h.elim (q.forbidsRight v) (s.forbidsRight v)}
 have u:r.bt&&&r.bu=0:=noOverlap
  (λv x y=>noDouble M (all.left v x) (all.right v y))
 have w:r.bt&&&r.bA=0:=noOverlap
  (λv x y=>dF ((all.forbidsLeft v y).symm.trans (all.left v x)))
 have z:r.bu&&&r.bB=0:=noOverlap
  (λv x y=>dF ((all.forbidsRight v y).symm.trans (all.right v x)))
 refine⟨r,?_,?_,all⟩
 . change
    (if (r.bt&&&r.bu) !=0||(r.bt&&&r.bA) !=0||(r.bu&&&r.bB) !=0 ||
     (a.bC !=0&&b.bC !=0)||(a.bD !=0&&b.bD !=0)
    then none else some r)=some r
   simp[u,w,z,t.1,t.2]
 . simp[r,qW,t.1,t.2,n.1,n.2]
lemma uB {x a:aF}{z:Y aF}(h:x∈insert a z):x=a\/x∈z:=by
 induction z with
 |nil=>simpa[insert] using h
 |cons y q s=>
  unfold insert at h;cases r:mC a y<;>rw[r] at h
  . rcases f7.mp h with v|w;{exact g2 (v▸dE)}
    . rcases s w with t|u;{exact g3 t};{exact g2 (di _ u)}
  . exact f7.mp h
lemma iK {p:Y Nat}{M:aG p}{z:Y aF}(h:qY M z):qY M (yF z):=by
 induction z with
 |nil=>intro x n;cases n
 |cons a v o=>have u:qY M v:=λc t=>h c (di _ t);intro c t;change c∈insert (match mC a (lQ a) with|true=>a|false=>lQ a) (yF v) at t;rcases uB t with q|r;{obtain⟨w,s,y⟩:=h a dE;rw[q];cases mC a (lQ a);{exact⟨⟨w.2,w.1⟩,⟨s.1, !s.2⟩,paintedFlip y⟩};{exact h a dE}};{exact o u c r}
lemma collision {α β:Type}[DecidableEq β](f:α->β)(l:Y α)(z:¬(l.map f).Nodup):∃v x y a b,l=v++a::(x++b::y)/\f a=f b:=by
 induction l with
 |nil=>exact False.elim (z List.nodup_nil)
 |cons a t n=>
  by_cases p:f a∈t.map f;{obtain⟨b,r,q⟩:=fp.mp p;obtain⟨x,y,w⟩:=List.append_of_mem r;exact⟨[],x,y,a,b,by simp[w],q.symm⟩}
  . have u:¬List.Nodup (t.map f):=by
     intro s;exact z (eW.mpr ⟨p,s⟩)
    obtain⟨v,x,y,b,c,w,q⟩:=n u;exact⟨a::v,x,y,b,c,by simp[w],q⟩
lemma u5 {y2:Y Nat}(M:aG y2){z:Y aF}{v:Nat}(gO:qY M z)(ys:0<yo y2 z v):∃child∈next v z,qY M child:=by
 classical
 let gL:=z.filter (hD v);let y (c:aF):Nat×Bool:=if h:c∈z then Classical.choose (gO c h).2 else (0,false);have r (c:aF) (hc:c∈z):aH M c (y c).1 (y c).2:=(by have gG:=dc (gO c hc).2;simpa[y,hc] using gG);have yz (c:aF) (hc:c∈gL):∃o,M.side (y c).1 v o=true:=(by have zs:=eO.mp hc;obtain⟨m,_,cD⟩:=o5 (r c zs.1) zs.2;exact⟨m,cD⟩);let u:=gL.map (λc=>(y c).1)
 have n:¬u.Nodup:=by
  intro no
  have x0:=M.capacity v u no (by
   intro g hg;obtain⟨c,hc,rfl⟩:=fp.mp hg
   exact yz c hc)
  have hf:u.length=gL.length:=(by simp[u]);change 0<gL.length-y2.getD v 0 at ys;omega
 obtain⟨zz,y0,i,a,b,x,yb⟩:=collision (λc=>(y c).1) gL n;have ha:a∈gL:=(by simp[x]);have hb:b∈gL:=(by simp[x]);have k:=eO.mp ha;have l:=eO.mp hb;obtain⟨oa,pa,ta⟩:=o5 (r a k.1) k.2;obtain⟨ob,pb,tb⟩:=o5 (r b l.1) l.2;rw[<- yb] at pb tb;have m:oa=ob:=(by cases oa<;>cases ob;{rfl};{exact False.elim (noDouble M (o:=false) ta tb)};{exact False.elim (noDouble M (o:=true) ta tb)};{rfl});rw[<- m] at pb
 obtain⟨yy,w,f,s⟩:=paintedMerge pa pb
  (wF (gO a k.1).1 v) (wF (gO b l.1).1 v)
 let q:=z.filter (λc=> !hD v c);let t:=zz++y0++i;refine⟨yy::(t++q),?_,?_⟩
 . apply dI.mpr;refine⟨(a,b,t),?_,?_⟩;{change (a,b,t)∈iH gL;rw[x];exact oR zz y0 i a b}
   . change ((uu (kf v a) (kf v b)).map (λc=>c::(t++q)))=
      some (yy::(t++q))
     rw[w];rfl
 . intro c hc;rcases f7.mp hc with rfl|yp;{exact⟨f,⟨(y a).1,oa⟩,s⟩}
   . apply gO;rcases eQ.mp yp with j|p
     . have z0:c∈gL:=by
        change c∈(zz++y0)++i at j;rw[x];rcases eQ.mp j with e|y1;{rcases eQ.mp e with first|d;{exact dk _ first};{exact d9 _ (di _ (dk _ d))}}
        . exact d9 _ (di _
           (d9 _ (di _ y1)))
       exact (eO.mp z0).1
     . exact (eO.mp p).1
open Finset
open G4.a9
open G4.a8
open au
def q8 (n:Nat)(p:Nat->Bool):Nat:=p7 ((List.range n).filter p)
lemma ug {n v:Nat}{p:Nat->Bool}:(q8 n p).testBit v=true<->v<n/\p v=true:=by simp[q8,zL]
def nY (z:aO)(a b:Nat):Bool:=(gM z a).testBit b
def ow (z:aO)(u:Nat)(a b:Nat):Bool:=decide (a<b)&&(!u.testBit a&&(!u.testBit b&&nY z a b))
def tM (a b:Nat):aF:=⟨1<<<a,1<<<b,0,0,0,0⟩
def kr (z:aO)(a b:Nat):Bool:=(a==b)||nY z a b
def ui (n:Nat)(x y:aO)(u a b:Nat):Bool:=(u.testBit b&&decide (b≠a)) || (List.range n).any (λz=>nY x a z&&kr y b z)
def s8 (n:Nat)(z:aO)(u a:Nat):Bool:=(List.range n).any λb=>u.testBit b&&nY z a b
def AH (n:Nat)(z y:aO)(u a:Nat):aF:=⟨1<<<a,q8 n (nY z a),q8 n (ui n z y u a),
   if s8 n z u a then q8 n (kr y a) else 0,0,0⟩
def tj (n:Nat)(z y:aO)(u:Nat):Y aF:=((List.range n).flatMap λa=> (List.range n).filterMap λb=>
 if ow z u a b then some (tM a b) else none) ++
 ((List.range n).filterMap λa=>
  if u.testBit a then some (AH n z y u a) else none)
lemma ue {n u:Nat}{y x:aO}{c:aF}(w:c∈tj n y x u):(∃a b:Fin n,ow y u a.val b.val=true/\c=tM a.val b.val)\/(∃a:Fin n,u.testBit a.val=true/\c=AH n y x u a.val):=by rcases eQ.mp w with t|s;{obtain⟨a,q,r⟩:=ef.mp t;obtain⟨b,o,z⟩:=dI.mp r;have v:a<n:=f1.mp q;have p:b<n:=f1.mp o;by_cases h:ow y u a b=true;{exact g3 ⟨⟨a,v⟩,⟨b,p⟩,h,by simpa[h,eq_comm] using z⟩};{simp[h] at z}};{obtain⟨a,q,z⟩:=dI.mp s;have v:a<n:=f1.mp q;by_cases h:u.testBit a=true;{exact g2 ⟨⟨a,v⟩,h,by simpa[h,eq_comm] using z⟩};{simp[h] at z}}
def iM (n u:Nat):Nat:=(List.range n).countP (λw=> !u.testBit w)
def i5 (n:Nat)(x y:aO)(u v w:Nat):Bool:= !u.testBit w&&(List.range n).all (λz=> !nY x w z|| !kr y v z)
def tJ (n z:Nat)(x y:aO)(u v:Nat):Nat:=
 if u.testBit v then 1 else 1+(z-iM n u)+(List.range n).countP (i5 n x y u v)
def oT (n z:Nat)(x y:aO)(u:Nat):Y Nat:=(List.range n).map (tJ n z x y u)
lemma wY {n v:Nat}(z:Nat)(x y:aO)(u:Nat)(h:v<n):(oT n z x y u).getD v 0=tJ n z x y u v:=by rw[dj _ _ (by simpa[oT] using h)];simp[oT]
lemma nE (n:Nat)(p:Nat->Bool):(List.range n).countP p=((univ:O (Fin n)).filter (λv=>p v.val=true)).card:=by
 let z:=(List.range n).filter p;let y:=(univ:O (Fin n)).filter (λv=>p v.val=true)
 have t:z.toFinset=y.image Fin.val:=by
  ext j;rw[dT,gf];constructor
  . intro h
    obtain⟨u,w⟩:j<n/\p j=true:=by simpa[z] using h
    exact⟨⟨j,u⟩,by simp[y,w],rfl⟩
  . rintro⟨j,h,rfl⟩;have k:p j.val=true:=(dZ.mp h).2;simp[z,j.isLt,k]
 have x:z.Nodup:=(ez (n:=n)).filter _
 calc
  (List.range n).countP p=z.length:=by simp[z,cT]
  _=z.toFinset.card:=(cU x).symm
  _=(y.image Fin.val).card:=by rw[t]
  _=y.card:=gp _ e4
section Actual
variable {N n:Nat} {D:au N} (S:D.aA)
def w9 (D:au N)(g p:Fin N):Bool:=by
 classical
 exact decide (∃a∈D.b8 g,a<p)
lemma jD {g p q:Fin N}(v:p∈D.b8 g)(w:q∈D.b8 g)(x:p≠q):w9 D g q= !w9 D g p:=by
 classical
 unfold w9;rw[AI v w x];by_cases z:p<q;{have y:¬q<p:=not_lt_of_ge (le_of_lt z);simp[z,y]};{have reverse:q<p:=lt_of_le_of_ne (le_of_not_gt z) x.symm;simp[z,reverse]}
def xF (z:Fin n->Fin N)(g v:Nat)(b:Bool):Bool:=by
 classical
 exact if hg:g<N then
  if hv:v<n then  decide (∃p,S.hZ ⟨g,hg⟩ (z ⟨v,hv⟩) p/\w9 D ⟨g,hg⟩ p=b) else false
 else false
lemma rR (z:Fin n->Fin N)(g:Fin N)(v:Fin n)(b:Bool):xF S z g.val v.val b=true<->∃p,S.hZ g (z v) p/\w9 D g p=b:=by simp[xF,g.isLt,v.isLt]
lemma io (w:Fin n->Fin N){g v:Nat}{b:Bool}(h:xF S w g v b=true):g<N/\v<n:=by by_cases z:g<N;{by_cases y:v<n;{exact⟨z,y⟩};{simp[xF,z,y] at h}};{simp[xF,z] at h}
lemma kY (z:Fin n->Fin N)(g v:Nat)(h:xF S z g v false=true):xF S z g v true=false:=by obtain⟨r,s⟩:=io S z h;let p:Fin N:=⟨g,r⟩;let q:Fin n:=⟨v,s⟩;obtain⟨a,u,x⟩:=(rR S z p q false).mp h;apply dS.mpr;intro t;obtain⟨b,w,y⟩:=(rR S z p q true).mp t;have e:=S.xR u w;rw[<- e,x] at y;contradiction
lemma oO {v u g p:Fin N}(t:v∈D.bS)(y:D.qZ v u)(w:S.hZ g v p):g=u:=by have x:=(D.Da t y p).mp w.2.2.1;rcases D.B9 (D.xj v) p x with last|⟨next,z⟩;{rw[last] at w;exact D.r6 y.1 w.2.1};{have r:=D.r6 z.1 w.2.1;have s:=w.1;rw[r,z.2] at s;contradiction}
lemma vF (s:Fin n->Fin N)(bS:∀v,s v∈D.bS)(d:dH (λv=>D.bH (s v)))(iC:∀a:Fin n,∃b:Fin n,S.c9 (s a) (s b))(q t:aO)(u r:Nat)(c:∀a b:Fin n,nY q a.val b.val=true->S.c9 (s a) (s b))(zs:∀a b:Fin n,nY t a.val b.val=true->¬S.c9 (s a) (s b))(x:∀a:Fin n,u.testBit a.val=true<->¬S.h8 (s a))(k:S.bU≤r)(v:Fin n)(l:O (Fin N))(i:∀g∈l,∃p,S.hZ g (s v) p) : l.card≤(oT n r q t u).getD v.val 0:=by
 classical
 rw[wY _ _ _ _ v.isLt];by_cases m:u.testBit v.val=true;{obtain⟨w,xv⟩:=iC v;obtain⟨ex,xp⟩:=S.uH (bS v) ((x v).mp m) (bS w) xv;have x0:l⊆{ex}:=(by intro g hg;obtain⟨p,hp⟩:=i g hg;exact dp.mpr (oO S (bS v) xp hp));have y1:=gn x0;simpa[tJ,m] using y1}
 . let e:=(univ:O (Fin n)).filter (λw=> !u.testBit w.val=true);let o (w:Fin n):=D.bH (s w);let y:=e.image o
   have h:y.card=iM n u:=by rw[gp e d];exact (nE n (λw=> !u.testBit w)).symm
   have yy:∀w∈y,2≤D.bf w:=by
    intro w hw;obtain⟨j,hj,rfl⟩:=gf.mp hw;have zz:!u.testBit j.val=true:=(dZ.mp hj).2
    have yb:S.h8 (s j):=by
     by_contra no
     rw[(x j).mpr no] at zz;contradiction
    exact yb
   let z0:=(univ:O (Fin n)).filter (λw=>i5 n q t u v.val w.val=true)
   have f:S.be (s v) ∩ y⊆z0.image o:=by
    intro w hw;obtain⟨j,hj,rfl⟩:=gf.mp (gg.mp hw).2;have x2:=S.m5.mp (gg.mp hw).1
    have iQ (z:Fin n)(ys:nY q j.val z.val=true) : (!kr t v.val z.val)=true:=by
     cases zz:kr t v.val z.val
     . rfl
     exfalso;have on:=S.vD (bS j) x2 (s z) (c j z ys);rcases dw.mp zz with yp|y0;{have eq:v=z:=g1 (fT.mp yp);exact S.lE (bS z) (eq▸on)};{exact zs v z y0 on}
    exact gf.mpr ⟨j,dZ.mpr ⟨gm _,by
     unfold i5;rw[e9];refine⟨(dZ.mp hj).2,e8.mpr ?_⟩;intro z hz;let z':Fin n:=⟨z,f1.mp hz⟩;by_cases yz:nY q j.val z=true;{exact dw.mpr (g2 (iQ z' yz))}
     . simp[dS.mpr yz]⟩,rfl⟩
   have y2:(S.be (s v) ∩ y).card≤(List.range n).countP (i5 n q t u v.val):=by
    exact (gn f).trans ((card_image_le).trans
     ((nE n (i5 n q t u v.val)).symm.le))
   have x1:=S.z3 (bS v) y yy l i;have xs:S.bU-y.card≤r-iM n u:=(by rw[h];exact Nat.sub_le_sub_right k _);simp only[tJ,m,dD,fX];omega
end Actual
end G4.ad
namespace G4.ad
open Finset
open G4.a9
open G4.a8
open au
section Actual
variable {N n:Nat} {D:au N} (S:D.aA)
lemma kZ (x:Fin n->Fin N)(l:Y Nat)(q:∀v:Fin n,∀z:O (Fin N),(∀g∈z,∃p,S.hZ g (x v) p)->z.card≤l.getD v.val 0)(v:Nat)(z:Y Nat)(u:z.Nodup)(s:∀g∈z,∃b,xF S x g v b=true):z.length≤l.getD v 0:=by
 classical
 by_cases o:v<n
 . let j:Fin n:=⟨v,o⟩;have w (g:Nat) (m:g∈z):g<N:=(by obtain⟨b,e⟩:=s g m;exact (io S x e).1);let y:=(univ:O (Fin N)).filter λg=>g.val∈z
   have t:y.image Fin.val=z.toFinset:=by ext k;rw[gf,dT];constructor;{rintro⟨g,m,rfl⟩;exact (dZ.mp m).2};{intro h;let g:Fin N:=⟨k,w k h⟩;exact⟨g,dZ.mpr ⟨gm _,h⟩,rfl⟩}
   have r:y.card=z.length:=by
    rw[<- cU u,<- t,
     gp y e4]
   have gL:=q j y (by
    intro g m;obtain⟨b,i⟩:=s g.val (dZ.mp m).2;obtain⟨p,f,_⟩:=(rR S x g j b).mp i
    exact⟨p,f⟩)
   simpa[r,j] using gL
 . cases z with
   |nil=>exact fL _
   |cons g z=>obtain⟨b,i⟩:=s g dE;exact (o (io S x i).2).elim
def rq (y:Fin n->Fin N)(bS:∀v,y v∈D.bS)(r:dH (λv=>D.bH (y v)))(iC:∀a:Fin n,∃b:Fin n,S.c9 (y a) (y b))(s t:aO)(u z:Nat)(q:∀a b:Fin n,nY s a.val b.val=true->S.c9 (y a) (y b))(p:∀a b:Fin n,nY t a.val b.val=true->¬S.c9 (y a) (y b))(x:∀a:Fin n,u.testBit a.val=true<->¬S.h8 (y a))
 (w:S.bU≤z):aG (oT n z s t u) where
 side:=xF S y
 cH:=kY S y
 capacity:=kZ S y _
  (vF S y bS r iC s t u z q p x w)
lemma qF {a v:Nat}(h:(1<<<a).testBit v=true):v=a:=by rw[Cc] at h;exact dW h
lemma rh (s:Fin n->Fin N)(bS:∀v,s v∈D.bS)(f:dH (λv=>D.bH (s v)))(iC:∀a:Fin n,∃b:Fin n,S.c9 (s a) (s b))(l e:aO)(u h:Nat)(q:∀a b:Fin n,nY l a.val b.val=true->S.c9 (s a) (s b))(zs:∀a b:Fin n,nY e a.val b.val=true->¬S.c9 (s a) (s b))(t:∀a:Fin n,u.testBit a.val=true<->¬S.h8 (s a))(zz:S.bU≤h) : qY (rq S s bS f iC l e u h q zs t zz) (tj n l e u):=by
 intro vi wa;rcases ue wa with⟨a,b,ws,rfl⟩|⟨a,y1,rfl⟩
 . have on:nY l a.val b.val=true:=by
    simp only[ow,e9] at ws;exact ws.2.2.2
   obtain⟨g,x,y,ne,hx,hy⟩:=S.x8 (bS a) (bS b) (q a b on);refine⟨⟨rfl,rfl⟩,⟨g.val,w9 D g x⟩,⟨?_,?_,?_,?_⟩⟩;{intro v m;have k:v=a.val:=qF m;subst v;exact (rR S s g a _).mpr ⟨x,hx,rfl⟩};{intro v m;have k:v=b.val:=qF m;subst v;exact (rR S s g b _).mpr ⟨y,hy,jD hx.2.1 hy.2.1 ne⟩};{intro v r;simp[tM] at r};{intro v r;simp[tM] at r}
 . obtain⟨w,wb⟩:=iC a;obtain⟨g,yy⟩:=S.uH (bS a) ((t a).mp y1) (bS w) wb;let z:=D.bH (s a);have wg:S.hZ g (s a) z:=S.rn (bS a) yy;refine⟨⟨rfl,rfl⟩,⟨g.val,w9 D g z⟩,⟨?_,?_,?_,?_⟩⟩;{intro v m;have k:v=a.val:=qF m;subst v;exact (rR S s g a _).mpr ⟨z,wg,rfl⟩}
   . intro v m;obtain⟨xp,x1⟩:=ug.mp m;let b:Fin n:=⟨v,xp⟩
     obtain⟨p,wi,on⟩:=S.qa (bS a) (bS b)
      (q a b x1) yy
     exact (rR S s g b _).mpr ⟨p,on,jD wg.2.1 on.2.1 wi.symm⟩
   . intro v m;obtain⟨xp,o⟩:=ug.mp m;let b:Fin n:=⟨v,xp⟩;apply dS.mpr;intro vc;obtain⟨p,be,y0⟩:=(rR S s g b (w9 D g z)).mp vc
     have x2:p=z:=by
      by_contra xv
      have reverse:z≠p:=λk=>xv k.symm;have vd:=jD wg.2.1 be.2.1 reverse;have yp:w9 D g z= !w9 D g z:=y0.symm.trans vd;cases va:w9 D g z<;>simp[va] at yp
     have xs:S.hZ g (s b) (D.bH (s a)):=(by rw[x2] at be;exact be);unfold ui at o;rw[eN] at o;rcases o with w1|w1;{rw[e9] at w1;have x0:u.testBit b.val=true:=w1.1;have wj:b.val≠a.val:=dW w1.2;obtain⟨w',vb⟩:=iC b;obtain⟨gb,wl⟩:=S.uH (bS b) ((t b).mp x0) (bS w') vb;have v0:=(D.Da (bS b) wl (D.bH (s a))).mp xs.2.2.1;have xx:=D.jW (D.xj (s a)).1 v0;exact wj (fZ Fin.val (f xx).symm)}
     . obtain⟨w,wv,collision⟩:=ed.mp w1;let c:Fin n:=⟨w,f1.mp wv⟩;rw[e9] at collision;obtain⟨wo,xy⟩:=collision;have yb:=S.o4 (bS a) xs (s c) (q a c wo);rcases dw.mp xy with k|ys;{have eq:b=c:=g1 (fT.mp k);exact S.lE (bS c) (eq▸yb)};{exact zs b c ys yb}
   . intro v r
     change (if s8 n l u a.val then q8 n (kr e a.val)
      else 0).testBit v=true at r
     by_cases d:s8 n l u a.val=true
     . rw[fI d] at r;obtain⟨xp,vg⟩:=ug.mp r;let c:Fin n:=⟨v,xp⟩;obtain⟨j,vh,v1⟩:=ed.mp d;let b:Fin n:=⟨j,f1.mp vh⟩;have yz:=q a b (dh.mp v1).2
       obtain⟨gb,i⟩:=S.uH (bS b)
        ((t b).mp (dh.mp v1).1) (bS a) (S.gX yz)
       have wr:=S.jZ (bS a) (bS b) yz yy i;subst gb;have xx:=S.i7 (bS a) (bS b) yz;apply dS.mpr;intro on;obtain⟨p,be,y0⟩:=(rR S s g c _).mp on;have z0:p≠z:=(by intro eq;rw[eq] at y0;cases val:w9 D g z<;>simp[val] at y0);have wf:=be.2.1;rw[aA.ro (D:=D) yy i xx,dY,dp] at wf;have y2:=wf.resolve_left z0;have w2:D.bT {s c} (D.bH (s b))=true:=y2▸be.2.2.1;have wb:=S.vD (bS b) w2 (s a) (S.gX yz);rcases dw.mp vg with k|ys;{have eq:a=c:=g1 (fT.mp k);exact S.lE (bS c) (eq▸wb)};{exact zs a c ys (S.gX wb)}
     . simp[d] at r
end Actual
end G4.ad
namespace G4.a8.au.aA
open Finset
open scoped BigOperators
variable {N:Nat} {D:au N} (S:D.aA)
def w7 (x:Fin N):Nat:=∑ w∈S.be x,(D.bf w-1)
def Bc (x:Fin N):Prop:=(gP D.b8 (S.be x)).card=1+S.w7 x
lemma uN (A:O (Fin N))(gL:∀w∈A,1≤D.bf w):(∑ g:Fin N,(D.b8 g ∩ A).card)=(∑ w∈A,(D.bf w-1))+A.card:=by rw[<- kG D.b8 A];change (∑ w∈A,D.bf w)=_;rw[g8 A,<- gr];exact sum_congr rfl λw z=>(dQ (gL w z)).symm
def bK (_shape:D.aA)(x:Fin N):Prop:=x∈D.bS
lemma kF {x:Fin N}(z:S.bK x):x∈D.bS:=z
lemma pQ {x:Fin N}(y:S.bK x){w:Fin N}(v:w∈S.be x):1≤D.bf w:=by have u:w≠S.output:=(by intro t;have z:=S.m5.mp v;rw[t,S.c5 x (S.kF y)] at z;contradiction);exact S.cB w u
lemma kb {A:O (Fin N)}{g:Fin N}(h:g∈gP D.b8 A):g∉A/\∃p∈A,p∈D.b8 g:=by simpa only [gP,dZ,gm,true_and] using h
lemma ly {x g:Fin N}(o:S.bK x)(t:S.Bc x)(e:g∈S.be x):(D.b8 g ∩ S.be x).card≤1:=by
 classical
 by_cases b:g=x
 . subst g;simp[D.bZ _ (S.kF o)]
 let A:=S.be x;let B:=gP D.b8 A;let f (w:Fin N):=(D.b8 w ∩ A).card;have r:x∈A:=S.m5.mpr (by simp[D.ce _ _ (S.kF o)]);have y (w:Fin N) (u:w∈A.erase x):1≤f w:=gv.mpr (S.iR (S.kF o) w (g5 u) (g6 u));have z (w:Fin N) (u:w∈B):1≤f w:=(by obtain⟨_,p,h,v⟩:=kb (D:=D) u;exact gv.mpr ⟨p,gg.mpr ⟨v,h⟩⟩);have j:Disjoint (A.erase x) B:=(by rw[du];intro w c d;exact (kb (D:=D) d).1 (g5 c));by_contra! failure
 have q:A.card-1 < ∑ w∈A.erase x,f w:=by
  have rz:=Finset.sum_lt_sum (s:=A.erase x) (f:=λ_=>1) (g:=f)
   y ⟨g,gl.mpr ⟨b,e⟩,failure⟩
  simpa[gA r] using rz
 have m:B.card≤∑ w∈B,f w:=(by simpa using e1 (s:=B) (f:=λ_=>1) (g:=f) z);have k:=Finset.sum_le_sum_of_subset (f:=f) (g7 (A.erase x∪B));rw[sum_union j] at k;have l:∑ w:Fin N,f w=S.w7 x+A.card:=uN A (λw u=>S.pQ o u);have n:B.card=1+S.w7 x:=t;have i:0<A.card:=gv.mpr ⟨x,r⟩;omega
lemma lN {g p:Fin N}(z:p∈D.b8 g):g∉D.bS:=by intro h;simp[D.bZ _ h] at z
lemma qU {x g:Fin N}(v:S.bK x)(t:S.Bc x)(z:g∉D.bS)(w:g∈S.be x):D.bX g=true:=by by_contra! hop;have no:D.bX g=false:=dS.mpr hop;have all:D.b8 g⊆S.be x:=(by have bT:=S.m5.mp w;rw[D.cl _ _ z] at bT;intro p u;exact S.m5.mpr ((by simpa[no] using bT : ∀q∈D.b8 g,D.bT {x} q=true) p u));have y:=S.ly v t w;rw[inter_eq_left.mpr all,D.cz _ z] at y;omega
lemma wP {x g p:Fin N}(m:S.bK x)(t:S.Bc x)(o:D.bX g=false)(z:p∈D.b8 g)(be:p∈S.be x):S.hZ g x p:=by
 refine⟨o,z,S.m5.mp be,?_⟩;intro q l u;apply dS.mpr;intro s;have v:=AI z l u.symm;have y:=lN z
 have n:D.bT {x} g=true:=D.nC y ⟨p,z,S.m5.mp be⟩ (by
  intro _;rw[v];intro w r;rcases dY.mp r with rfl|r;{exact S.m5.mp be}
  . have k:w=q:=dp.mp r;subst w
    exact s)
 exact dF (o.symm.trans (S.qU m t y (S.m5.mpr n)))
end G4.a8.au.aA
namespace G4.a8.au.aA
open Finset
open scoped BigOperators
variable {N:Nat} {D:au N} (S:D.aA)
def oExc (D:au N)(T:O (Fin N))(w:Fin N):Nat:=D.bf w-1-(if w∈T then 1 else 0)
lemma spEx (A T:O (Fin N))(x:∀w∈T,2≤D.bf w):(∑ w∈A,(D.bf w-1))=(A ∩ T).card+∑ w∈A,oExc D T w:=by
 have split (w:Fin N):(D.bf w-1)=(if w∈T then 1 else 0)+oExc D T w:=by by_cases z:w∈T;{have y:=x w z;simp only[oExc,z,fY];omega};{simp[oExc,z]}
 simp_rw[split]
 rw[gr]
 simp
lemma m8 {x:Fin N}(y:x∈D.bS):(gP D.b8 (S.be x)).card≤1+S.w7 x:=by have z:x∈S.be x:=S.m5.mpr (by simp[D.ce _ _ y]);exact uz D.b8 (S.be x) z (S.iR y)
set_option maxHeartbeats 0 in lemma qt (T allowed:O (Fin N)){s:Nat}(q:S.bU≤s)(m:∀w∈T,2≤D.bf w){v:Fin N}(bS:v∈D.bS)(y:S.be v ∩ T⊆allowed)(p:1+allowed.card+(s-T.card)≤(gP D.b8 (S.be v)).card):S.Bc v/\allowed⊆S.be v/\∑ w∈S.be v,oExc D T w=s-T.card:=by
 have z:=spEx univ T m;rw[ga] at z;change S.bU=_ at z
 have u:S.w7 v=(S.be v ∩ T).card +
  ∑ w∈S.be v,oExc D T w:=spEx (S.be v) T m
 have l:=g4 (f:=oExc D T) (g7 (S.be v));have o:=gn y;have r:=S.m8 bS;have x:(S.be v ∩ T).card=allowed.card:=(by omega);have t:S.be v ∩ T=allowed:=cS y x.ge;refine⟨by unfold Bc;omega,?_,by omega⟩;intro w n;rw[<- t] at n;exact (gg.mp n).1
lemma oq (T X:O (Fin N)){cap:Nat}(q:T.card<cap)(r:S.bU≤cap)(l:∀w∈T,2≤D.bf w)(y:X.Nonempty)(x:∀v∈X,S.Bc v/\∑ w∈S.be v,oExc D T w=cap-T.card):∃p,2≤D.bf p/\∀v∈X,p∈S.be v/\S.Bc v:=by
 obtain⟨a,m⟩:=y;have z:=spEx univ T l;rw[ga] at z;change S.bU=_ at z
 have s:∃p∈S.be a,0<oExc D T p:=by
  by_contra! none;have zero:∑ w∈S.be a,oExc D T w=0:=sum_eq_zero λw n=>d6 (none w n)
  have:=(x a m).2
  omega
 obtain⟨p,_,k⟩:=s;refine⟨p,by unfold oExc at k;omega,?_⟩;intro v o;refine⟨?_,(x v o).1⟩
 by_contra u
 have t:=g4 (f:=oExc D T)
  (g7 (insert p (S.be v)))
 rw[sum_insert u,(x v o).2] at t;omega
end G4.a8.au.aA
namespace G4.a8.au.aA
open Finset
open scoped BigOperators
variable {N:Nat} {D:au N} (S:D.aA)
lemma nQ (X:O (Fin N))(p:Fin N)(l:X.Nonempty)(bS:∀x∈X,S.bK x)(yz:2≤D.bf p)(d:∀x∈X,p∈S.be x/\S.Bc x):∃g h,g≠h/\(∃a,∀x∈X,S.hZ g x a)/\(∃a,∀x∈X,S.hZ h x a):=by
 classical
 obtain⟨r,u⟩:=l;let A:O (Fin N):=univ.filter λw=>∀x∈X,w∈S.be x;let B:=gP D.b8 A;let f (w:Fin N):=(D.b8 w ∩ A).card;have q {w:Fin N} (hw:w∈A) (x:Fin N) (hx:x∈X) : w∈S.be x:=(dZ.mp hw).2 x hx;have y2:p∈A:=dZ.mpr ⟨gm _,λx hx=>(d x hx).1⟩
 have k (g:Fin N):f g≤1:=by
  by_contra! big;obtain⟨a,ha⟩:=gv.mp (show 0<f g by omega);have j3:0<((D.b8 g ∩ A).erase a).card:=(by rw[gA ha];exact Nat.sub_pos_of_lt big);obtain⟨b,hb⟩:=gv.mp j3;have hA:=gg.mp ha;have hB:=gg.mp (g5 hb);have ys:=AI hA.1 hB.1 (g6 hb).symm;have zs:=lN hA.1
  have x2:g∈S.be r:=S.m5.mpr (D.nC zs
   ⟨a,hA.1,S.m5.mp (q hA.2 r u)⟩ (by
    intro _;rw[ys];intro w hw;rcases dY.mp hw with rfl|hw;{exact S.m5.mp (q hA.2 r u)}
    . have eq:w=b:=dp.mp hw;subst w
      exact S.m5.mp (q hB.2 r u)))
  have jn:=S.ly (bS r u) (d r u).2 x2;have j:D.b8 g ∩ A⊆D.b8 g ∩ S.be r:=(by intro z hz;exact gg.mpr ⟨(gg.mp hz).1,q (gg.mp hz).2 r u⟩);exact (not_lt_of_ge ((gn j).trans jn)) big
 let t:=A.min' ⟨p,y2⟩;have e:t∈A:=A.min'_mem _;have zero:f t=0:=(by apply card_eq_zero.mpr;apply g9;intro w hw;have zz:=gg.mp hw;have le:t≤w:=A.min'_le _ zz.2;exact (not_lt_of_ge le) (D.earlier zz.1));have xp:Disjoint (A.erase t) B:=(by rw[du];intro w wa wb;exact (kb (D:=D) wb).1 (g5 wa));have x0:=g7 (A.erase t∪B)
 have z0:(∑ w∈A.erase t∪B,f w)=∑ w:Fin N,f w:=by
  apply sum_subset x0;intro w _ hn
  by_cases yp:w∈A
  . have eq:w=t:=by
     by_contra o
     exact hn (mem_union_left _ (gl.mpr ⟨o,yp⟩))
    simpa[eq] using zero
  . apply card_eq_zero.mpr;apply g9;intro v hv;have y0:=gg.mp hv;apply hn
    exact mem_union_right _ (by
     simpa only [B,gP,dZ,gm,true_and] using
      (show w∉A/\∃y∈A,y∈D.b8 w from ⟨yp,v,y0.2,y0.1⟩))
 have upper:=e1 (s:=A.erase t∪B) (f:=f) (g:=λ_=>1)
  (λw _=>k w)
 rw[z0,<- g8,gu xp,gA e] at upper;have yy:1≤∑ w∈A,(D.bf w-1):=(by have xs:=single_le_sum (s:=A) (f:=λv=>D.bf v-1) (λ_ _=>fL _) y2;omega);have y1:=uN A (λw hw=>S.pQ (bS r u) (q hw r u));change (∑ g:Fin N,f g)=_ at y1;have cD:0<A.card:=gv.mpr ⟨p,y2⟩;have xv:2≤B.card:=(by omega);obtain⟨g,hg⟩:=gv.mp (show 0<B.card by omega);obtain⟨h,hh⟩:=gv.mp (show 0<(B.erase g).card by rw[gA hg];omega);have n (v:Fin N) (hv:v∈B) : ∃a,∀x∈X,S.hZ v x a:=(by obtain⟨x1,a,m,i⟩:=kb (D:=D) hv;have c:=lN i;have yb:D.bX v=false:=(by apply dS.mpr;intro bX;apply x1;refine dZ.mpr ⟨gm _,?_⟩;intro x hx;apply S.m5.mpr;apply D.nC c ⟨a,i,S.m5.mp (q m x hx)⟩;intro cF;rw[bX] at cF;contradiction);exact⟨a,λx hx=>S.wP (bS x hx) (d x hx).2 yb i (q m x hx)⟩);exact⟨g,h,(g6 hh).symm,n g hg,n h (g5 hh)⟩
end G4.a8.au.aA
namespace Target.a7
open G4 G4.a8 G4.ad G4.a9
abbrev aS:=Nat×Nat
def B0 (z:Y aF):Y (Y aF):=(iH z).flatMap λ(a,b,y)=> [b,ad.lQ b].filterMap (λv=>(uu a v).map λw=>yF (w::y))
def zk:Nat->Y aF->Y (Y aF)
 | 0,b=>[b]
 | n+1,b=>b::(B0 b).flatMap (zk n)
def yP (y:Y Nat)(b:Y aF):GX Nat:=((List.range y.length).filter λv=>yo y b v !=0).foldl (λz v=>
 match z with
 |none=>some v
 |some w=>if (ad.next v b).length<(ad.next w b).length then some v else z) none
def Ex (z:Y Nat)(b:Y aF):Y Nat->GX (Y (Y aF)×Nat)->Y (Y aF)
 | [],none=>[b]
 | [],some (w,_)=>w.map yF
 | v::u,x=>
  if yo z b v=0 then Ex z b u x
  else
   match ad.next v b with
   | []=>[]
   | h::t=>
    let y:=h::t;let l:=y.length
    match x with
    |none=>Ex z b u (some (y,l))
    | some (_,s)=>
     if l<s then Ex z b u (some (y,l))
     else Ex z b u x
def zP (z:Y Nat)(b:Y aF):Y (Y aF):=Ex z b (List.range z.length) none
def yj (z:Y Nat):Nat->Y (Y aF)->Y (Y aF)
 | 0,y=>y
 | _+1,[]=>[]
 | k+1,y=>let next:=(y.flatMap (zP z)).eraseDups;if next==y then y else yj z k next
def oS (z:Y Nat)(b:Y aF):Y (Y aF):=((yj z b.length [yF b]).flatMap λq=>zk q.length q).eraseDups
structure aI where
 cq:Nat
 cu:Nat
 cn:Nat
 cp:Nat
 cI:Nat
 cJ:Nat
deriving DecidableEq
def aI.empty:aI:=⟨0,0,0,0,0,0⟩
def hH (c:aI)(v x:Nat):Bool:=(!c.cq.testBit v||x.testBit 0)&&(!c.cu.testBit v||x.testBit 1) && (!c.cn.testBit v||x==1)&&(!c.cp.testBit v||x==2) && (!c.cI.testBit v||x !=1)&&(!c.cJ.testBit v||x !=2)
def gW (v:Nat):Y aI->Nat->Y (Y Nat)
 | [],_=>[[]]
 | c::z,k=>
  (List.range 4).flatMap λx=>
   if hH c v x&&(x==0||k>0) then  (gW v z (if x==0 then k else k-1)).map (x::·) else []
def gL:Y Nat->Nat
 | []=>0
 | x::z=>(if x==0 then 0 else 1)+gL z
def rS (y:Y aI):Y (Nat×Nat)->Y (Y (Y Nat))
 | []=>[[]]
 | z::j3=>(gW z.1 y z.2).flatMap λc=>
  (rS y j3).map (c::·)
def ve (y:Y (Nat×Nat))(z:Y (Y Nat)):Bool:=y.all λ(i,j)=>(z.getD j []).zip (z.getD i []) |>.all λ(a,b)=> a&&&b==a
def D6 (m:Nat)(z:Y (Y Nat)):Bool:=(List.range m).all λw=>z.any λcol=>col.getD w 0 !=0
def sE (v:Y (Nat×Nat))(u:Y (Nat×Nat))(x:Y aI)(z:Nat):Y (Y (Y Nat)):=(List.range (z+1)).flatMap λy=>
   let t:=x++f2 y aI.empty;(rS t v).filter (λw=>ve u w&&D6 t.length w)
abbrev aQ:=Y (Nat×Nat)
def yU (n:Nat)(z:aQ)(j0:Nat):Nat:=j0|||q8 n (λv=>z.any λy=>y.1==v&&j0.testBit y.2)
def mS (n:Nat)(arcs:aQ)(c:aF):aI:=⟨yU n arcs c.bt,yU n arcs c.bu,c.bt,c.bu,c.bA,c.bB⟩
def bQ (n u:Nat):=6-iM n u
def hC (n u:Nat)(arcs:aQ)(v:Nat):=(if u.testBit v then 1 else 2+bQ n u)+arcs.countP (λz=>z.1==v)
def uO (z:Y aI)(v:Nat):=z.countP (λc=>(c.cq|||c.cu).testBit v)
def vl (z:Y (Y Nat))(j:Nat):aS:=(q8 z.length (λv=>((z.getD v []).getD j 0).testBit 0), q8 z.length (λv=>((z.getD v []).getD j 0).testBit 1))
def rV (m:a9.aN)(z:Nat):Nat:=q8 30 λi=>z.testBit (a9.gV (bI m) (i/6)) || z.testBit (a9.gV (bI m) (5+(i % 6)))
def v3 (p:aS):aS:=(min p.1 p.2,max p.1 p.2)
def AV (x:aS):Y aS->Y aS
 | []=>[x]
 | y::z=>if x.1<y.1||(x.1==y.1&&x.2≤y.2) then x::y::z
  else y::AV x z
def vC (z:Y aS):Y aS:=z.foldr AV []
def phys (m:a9.aN)(z:Y (Y Nat)):Y aS:=
 let w:=(z.head?.getD []).length
 vC ((List.range w).map λj=>
  let (a,b):=vl z j
  v3 (rV m a,rV m b))
def ko (z:Y Nat):Nat:=z.countP (λx=>x==1||x==2)
def rC (n u:Nat)(y:aQ)(z:Y (Y Nat))(v:Nat):Bool:= !u.testBit v&&decide (hC n u y v≤ko (z.getD v []))
def vv (n u:Nat)(a:aQ)(v s:Nat):Bool:=if s==n then decide (0<bQ n u) else s==v||a.contains (v,s)
def Ck (n u:Nat)(z:aQ)(y:Y (Y Nat))(s:Nat):Y Nat:=(List.range n).filter λv=>rC n u z y v&&vv n u z v s
def BC (x:Y Nat)(y:Y (Y Nat))(j:Nat):Bool:=[1,2].any λz=>x.all λv=>(y.getD v []).getD j 0==z
def Bx (n u:Nat)(y:aQ)(z:Y (Y Nat)):Bool:=
 let w:=(z.head?.getD []).length
 (List.range (n+1)).all λs=>
  let x:=Ck n u y z s
  x.isEmpty||decide (∃i:Fin w,∃j:Fin w,i≠j/\
   BC x z i.val=true/\BC x z j.val=true)
def z9 (n u:Nat)(z:aQ)(y:Y (Y Nat))(s:Nat):Y Nat:=(List.range n).filter λv=>(!u.testBit v &&
   decide (hC n u z v≤gL (y.getD v [])))&&vv n u z v s
def ze (x:Y Nat)(z:Y (Y Nat))(j:Nat)(y:Bool):Bool:=x.all λv=>((z.getD v []).getD j 0).testBit (if y then 1 else 0)
def Bj (n u:Nat)(y:aQ)(z:Y (Y Nat)):Bool:=
 let w:=(z.head?.getD []).length
 (List.range (n+1)).all λs=>
  let x:=z9 n u y z s
  x.isEmpty||decide (∃i:Fin w,∃a:Bool,∃j:Fin w,∃b:Bool,
   (i≠j\/a≠b)/\ze x z i.val a=true/\ze x z j.val b=true)
def iP (n:Nat):=(List.range n).map (λi=>2^i)
def kq (z:Y (Y Nat)):=(List.range (z.head?.getD []).length).map (vl z)
def zK (n:Nat)(z:Y (Nat×Nat)):=0::(iP n++(z.filter (λp=>(p.1&&&p.2) !=p.1&&(p.1&&&p.2) !=p.2)).map (λp=>p.1&&&p.2))
def wu (n:Nat)(z:Y (Nat×Nat)):=((z.flatMap (λp=>[p.1,p.2])).filter (λw=> !(zK n z).contains w)).dedup
lemma qh (k:Nat):(2^k)&&&(2^k-1)=0:=by apply dg;intro j;rw[eM,eg,dy,cV];by_cases z:k=j;{subst z;simp};{simp[z]}
lemma qb:∀w:Nat,0<w->w&&&(w-1)=0->∃k,w=2^k:=by
 intro w;induction w using Nat.strongRecOn with
 | ind w o=>
  intro l y;by_cases n:w=1;{exact⟨0,n⟩}
  . have p:2≤w:=by omega
    by_cases q:w % 2=1
    . exfalso
      have r:0<w/2:=by omega
      obtain⟨k,v⟩:∃k,(w/2).testBit k=true:=by
       by_contra z;push Not at z
       have m:w/2=0:=dg λi=>by simpa using z i
       omega
      have t:w.testBit (k+1)=true:=(by rw[ew];exact v);have u:(w-1).testBit (k+1)=true:=by rw[ew,show (w-1)/2=w/2 by omega];exact v
      have:=fZ (·.testBit (k+1)) y
      rw[eM,t,u,eg] at this;cases this
    . have s:w=2*(w/2):=by omega
      have r:0<w/2:=by omega
      have x:(w/2)&&&(w/2-1)=0:=by
       apply dg;intro j
       have:=fZ (·.testBit (j+1)) y
       rw[eM,ew,ew,eg,
        show (w-1)/2=w/2-1 by omega] at this
       rw[eM,eg];exact this
      obtain⟨k,v⟩:=o (w/2) (by omega) r x;exact⟨k+1,by rw[Nat.pow_succ,Nat.mul_comm,<- v,<- s]⟩
def jw (w:Nat):Y Nat->Bool
 | []=>false
 | x :: z=>match beq x w with|true=>true|false=>jw w z
lemma lJ (w:Nat):∀z,jw w z=true<->w∈z
 | []=>by simp[jw]
 | x :: z=>by
  unfold jw;rw[f7]
  cases v:beq x w with
  |true=>have:=fR.mp v;subst this;simp
  |false=>
   have y:w≠x:=λh=>by subst h;rw[fF] at v;cases v
   simp[y,lJ w z]
def gI (z w:Nat):Bool:=
 match beq w 0 with
 |true=>true
 |false=>
  match Nat.blt w z with | false=>false | true=>beq (land w (Nat.sub w 1)) 0
lemma ry (z w:Nat):gI z w=(beq w 0||(Nat.blt w z&&beq (w&&&(w-1)) 0)):=by unfold gI;change (match beq w 0 with|true=>true|false=>match Nat.blt w z with|false=>false|true=>beq (w&&&(w-1)) 0)=_;cases beq w 0<;>cases Nat.blt w z<;>rfl
lemma jx (n w:Nat):gI (1<<<n) w=true<->w=0\/w∈iP n:=by
 rw[ry]
 simp only[iP,fp,f1,eN,e9,
  fR,fS,eo,fK]
 constructor
 . rintro (rfl|⟨hlt,hand⟩);{exact g3 rfl}
   . by_cases z:w=0;{exact g3 z}
     . obtain⟨k,rfl⟩:=qb w (by omega) hand
       have y:k<n:=by
        by_contra x
        have:=dt (show 1≤2 by decide) (et x)
        omega
       exact g2 ⟨k,y,rfl⟩
 . rintro (rfl|⟨k,hk,rfl⟩);{exact g3 rfl};{exact g2 ⟨Nat.pow_lt_pow_right (by decide) hk,qh k⟩}
def hQ (z:Nat):Y (Nat×Nat)->Y Nat
 | []=>[]
 | (a,b) :: t=>
  let y:=land a b
  match gI z y with
  |true=>hQ z t
  |false=>
   match beq y a with
   |true=>hQ z t
   |false=>
    match beq y b with | true=>hQ z t | false=>y::hQ z t
lemma lL (z:Nat):∀(q:Y (Nat×Nat)) (w:Nat),w∈hQ z q<->gI z w=false/\w∈(q.filter (λp=>(p.1&&&p.2) !=p.1&&(p.1&&&p.2) !=p.2)).map (λp=>p.1&&&p.2)
 | [],_=>by simp[hQ]
 | (a,b) :: t,w=>by
  have x:hQ z ((a,b)::t)=(if !gI z (a&&&b)&& !beq (a&&&b) a&& !beq (a&&&b) b then (a&&&b)::hQ z t else hQ z t):=by
   conv_lhs=>unfold hQ;dsimp only
   change (match gI z (a&&&b) with|true=>hQ z t|false=>match beq (a&&&b) a with|true=>hQ z t|false=>match beq (a&&&b) b with|true=>hQ z t|false=>(a&&&b)::hQ z t)=_;cases gI z (a&&&b)<;>cases beq (a&&&b) a<;>cases beq (a&&&b) b<;>rfl
  rw[x];have u:(!beq (a&&&b) a&& !beq (a&&&b) b)=(((a&&&b) !=a)&&((a&&&b) !=b)):=by apply eP.mpr;simp[dS,Nat.beq_eq]
  cases s:gI z (a&&&b) with
  |true=>
   simp only[f9,Bool.false_and,dD,fX,lL z t w];simp only[eD];split
   . simp only[f8,f7];constructor;{rintro⟨y,v⟩;exact⟨y,g2 v⟩}
     . rintro⟨y,rfl|v⟩;{rw[s] at y;cases y};{exact⟨y,v⟩}
   . rfl
  |false=>
   simp only[f4,fg,u]
   cases r:(((a&&&b) !=a)&&((a&&&b) !=b)) with
   |true=>simp only[eD,r,fY,f8,f7,lL z t w];constructor;{rintro (rfl|⟨y,v⟩);{exact⟨s,g3 rfl⟩};{exact⟨y,g2 v⟩}};{rintro⟨y,rfl|v⟩;{exact g3 rfl};{exact g2 ⟨y,v⟩}}
   |false=>simp only[eD,r,dD,fX,lL z t w]
def lg (z:Nat)(y:Y Nat)(w:Nat):Bool:=gI z w||jw w y
lemma yd (n:Nat)(z:Y (Nat×Nat))(w:Nat):lg (1<<<n) (hQ (1<<<n) z) w=true<->w∈zK n z:=by
 simp only[lg,eN,jx,lJ,lL,zK,f7,eQ];constructor;{rintro ((rfl|hms)|⟨_,hex⟩);{exact g3 rfl};{exact g2 (g3 hms)};{exact g2 (g2 hex)}}
 . rintro (rfl|hms|hex);{exact g3 (g3 rfl)};{exact g3 (g2 hms)}
   . cases y:gI (1<<<n) w with
     |true=>exact g3 ((jx n w).mp y)
     |false=>exact g2 ⟨rfl,hex⟩
def kO (x:Nat)(v:Y Nat):Y (Nat×Nat)->Y Nat->Y Nat
 | [],y=>y
 | (a,b) :: t,y=>let z:=if lg x v a||jw a y then y else a::y;let w:=if lg x v b||jw b z then z else b::z;kO x v t w
lemma sZ (z:Nat)(q:Y Nat):∀(c:Y (Nat×Nat)) (y:Y Nat),y.Nodup->(kO z q c y).Nodup/\(∀w,w∈kO z q c y<->w∈y\/(∃p∈c,(w=p.1\/w=p.2)/\lg z q w=false))
 | [],y,o=>⟨o,λw=>by simp[kO]⟩
 | (a,b) :: t,y,o=>by
  unfold kO;dsimp only
  have s:∀(x:Nat)(v:Y Nat),v.Nodup->(if lg z q x||jw x v then v else x::v).Nodup/\(∀w,w∈(if lg z q x||jw x v then v else x::v)<->w∈v\/(w=x/\lg z q w=false)):=by
   intro x v r;cases k:lg z q x<;>cases d:jw x v
   . simp only[fc,dD,fX,eW,f7]
     have i:x∉v:=λh=>by rw[(lJ x v).mpr h] at d;cases d
     exact⟨⟨i,r⟩,λw=>⟨λh=>h.elim (λu=>g2 ⟨u,u▸k⟩) g3,λh=>h.elim g2 (λ⟨u,_⟩=>g3 u)⟩⟩
   . simp only[Bool.or_true,fY];have hx:x∈v:=(lJ x v).mp d;exact⟨r,λw=>⟨g3,λh=>h.elim id (λ⟨u,_⟩=>u▸hx)⟩⟩
   . simp only[fA,fY];exact⟨r,λw=>⟨g3,λh=>h.elim id (λ⟨u,hf⟩=>by rw[u,k] at hf;cases hf)⟩⟩
   . simp only[fA,fY];exact⟨r,λw=>⟨g3,λh=>h.elim id (λ⟨u,hf⟩=>by rw[u,k] at hf;cases hf)⟩⟩
  obtain⟨l,e⟩:=s a y o;obtain⟨m,f⟩:=s b _ l;obtain⟨n,g⟩:=sZ z q t _ m;refine⟨n,λw=>?_⟩;rw[g,f,e];constructor;{rintro (((hw|⟨u,hf⟩)|⟨u,hf⟩)|⟨p,hp,hpe,hf⟩);{exact g3 hw};{exact g2 ⟨(a,b),dE,g3 u,hf⟩};{exact g2 ⟨(a,b),dE,g2 u,hf⟩};{exact g2 ⟨p,di _ hp,hpe,hf⟩}}
  . rintro (hw|⟨p,hp,hpe,hf⟩);{exact g3 (g3 (g3 hw))}
    . rcases f7.mp hp with rfl|j;{rcases hpe with rfl|rfl;{exact g3 (g3 (g2 ⟨rfl,hf⟩))};{exact g3 (g2 ⟨rfl,hf⟩)}};{exact g2 ⟨p,j,hpe,hf⟩}
def ms7:Y Nat:=[1,2,4,8,16,32,64]
def ms8:Y Nat:=[1,2,4,8,16,32,64,128]
def ms9:Y Nat:=[1,2,4,8,16,32,64,128,256]
def Fq:Y Nat:=[1,2,4,8,16,32,64,128,256,512]
def Fp:Y Nat:=[1,2,4,8,16,32,64,128,256,512,1024]
def gN:Nat->Y Nat
 | 7=>ms7
 | 8=>ms8
 | 9=>ms9
 | 10=>Fq
 | 11=>Fp
 | n=>iP n
lemma kE:∀n,gN n=iP n
 | 0=>rfl|1=>rfl|2=>rfl|3=>rfl|4=>rfl|5=>rfl|6=>rfl
 | 7=>rfl|8=>rfl|9=>rfl|10=>rfl|11=>rfl|_+12=>rfl
lemma oF {n:Nat}{u:Y (Nat×Nat)}{x:Nat}(v:0<x)(w:x∈zK n u):x∈gN n++hQ (1<<<n) u:=by
 rw[kE,eQ,lL];simp only[zK,f7,eQ] at w;rcases w with rfl|z|y;{omega};{exact g3 z}
 . cases t:gI (1<<<n) x with
   |true=>rcases (jx n x).mp t with rfl|z;{omega};{exact g3 z}
   |false=>exact g2 ⟨rfl,y⟩
def sQ (p:Nat×Nat):Bool:=p.1 !=0&&p.2 !=0&&(p.1&&&p.2)==0
def sv (z w:Nat):Bool:=
 match Nat.blt w z with
 |false=>false
 |true=>let u:=land w (Nat.sub w 1);match beq u 0 with | true=>false | false=>beq (land u (Nat.sub u 1)) 0
lemma iT:∀{a b:Nat},a&&&b=0->a|||b=a+b:=by
 intro a
 induction a using Nat.strong_induction_on with
 | _ a s=>
  intro b h
  by_cases t:a=0
  . subst t;simp
  have v:a/2<a:=Nat.div_lt_self (Nat.pos_of_ne_zero t) (by decide);have q:(a/2)&&&(b/2)=0:=(by apply dg;intro k;have r:=fZ (·.testBit (k+1)) h;simpa[eM,Nat.testBit_div_two] using r);have w:=s (a/2) v q;have p:(a % 2)&&&(b % 2)=0:=(by have u:=fZ (·.testBit 0) h;rw[eM,eg,eB,eB] at u;have y:a % 2=0\/a % 2=1:=cW a;have z:b % 2=0\/b % 2=1:=cW b;rcases y with y|y<;>rcases z with z|z<;>simp_all);have n:(a|||b)/2=a/2+b/2:=(by rw[<- w];apply dg;intro k;simp[Nat.testBit_div_two,Nat.testBit_or]);have o:(a|||b) % 2=a % 2+b % 2:=(by have u:(a|||b).testBit 0=(a.testBit 0||b.testBit 0):=f0 a b 0;rw[eB,eB,eB] at u;have y:a % 2=0\/a % 2=1:=cW a;have z:b % 2=0\/b % 2=1:=cW b;have x:(a|||b) % 2=0\/(a|||b) % 2=1:=cW (a|||b);rcases y with y|y<;>rcases z with z|z<;>rcases x with x|x<;>simp_all);omega
lemma oL {n i j:Nat}(f:i<n)(g:j<n)(q:i≠j):sv (1<<<n) ((1<<< i)|||(1<<<j))=true:=by
 wlog hlt:i<j generalizing i j
 . have p:j< i:=by omega
   have x:((1<<< i)|||(1<<<j))=((1<<<j)|||(1<<< i)):=dg λk=>by simp[Nat.testBit_or,fG]
   rw[x];exact this g f q.symm p
 have s:(1<<< i)|||(1<<<j)=2^i+2^j:=by
  simp only[eo,fK];have y:2^i&&&2^j=0:=dg λk=>by rw[eM,dy,dy,eg];by_cases w:i=k<;>by_cases t:j=k<;>simp_all
  exact iT y
 have z:2^i+2^j<2^n:=by have w:2^i<2^j:=Nat.pow_lt_pow_right (by decide) hlt;have t:2^(j+1)≤2^n:=dt (by decide) (by omega);rw[Nat.pow_succ] at t;omega
 have l:(2^i+2^j)&&&(2^i+2^j-1)=2^j:=by
  have v:2^i+2^j-1=2^j+(2^i-1):=(by rw[ft (2^i) (2^j),Nat.add_sub_assoc Nat.one_le_two_pow]);rw[v]
  have m:2^j&&&(2^i-1)=0:=dg λk=>by
   rw[eM,dy,cV,eg]
   by_cases w:j=k
   . subst w;have:¬(j< i):=by omega
     simp[this]
   . simp[w]
  have o:2^i&&&2^j=0:=dg λk=>by rw[eM,dy,dy,eg];by_cases w:i=k<;>by_cases t:j=k<;>simp_all
  rw[<- iT o,<- iT m];apply dg;intro k;rw[eM,f0,f0,dy,dy,cV];by_cases w:i=k<;>by_cases t:j=k<;>by_cases e:k< i<;>simp_all
 unfold sv;rw[s];have u:Nat.blt (2^i+2^j) (1<<<n)=true:=(by rw[fS,eo,fK];exact z);rw[u];dsimp only;change (match beq ((2^i+2^j)&&&(2^i+2^j-1)) 0 with|true=>false|false=>beq (((2^i+2^j)&&&(2^i+2^j-1))&&&(((2^i+2^j)&&&(2^i+2^j-1))-1)) 0)=true;rw[l]
 have r:beq (2^j) 0=false:=dS.mpr λh=>by
  have:=fR.mp h;have:=eX j;omega
 rw[r];exact fR.mpr (qh j)
def jg (w a:Nat):Y Nat->Bool
 | []=>false
 | b :: z=>
  match Nat.blt 0 b with
  |false=>jg w a z
  |true=>
   match Nat.blt b w with
   |false=>jg w a z
   |true=>
    match beq (lor a b) w with | true=>true | false=>jg w a z
lemma oB (w a:Nat):∀z,jg w a z=z.any (λb=>Nat.blt 0 b&&Nat.blt b w&&beq (a|||b) w)
 | []=>rfl
 | b :: z=>by unfold jg;rw[ff,oB w a z];change (match Nat.blt 0 b with|false=>_|true=>match Nat.blt b w with|false=>_|true=>match beq (a|||b) w with|true=>true|false=>_)=_;cases Nat.blt 0 b<;>cases Nat.blt b w<;>cases beq (a|||b) w<;>rfl
def hF (y w:Nat):Y Nat->Bool
 | []=>false
 | a :: z=>
  match Nat.blt 0 a with
  |false=>hF y w z
  |true=>
   match Nat.blt a w with
   |false=>hF y w z
   |true=>
    match beq (lor a w) w with
    |false=>hF y w z
    |true=>
     match gI y (Nat.xor w a) with
     |true=>true
     |false=>
      match jg w a z with | true=>true | false=>hF y w z
lemma mz (y w a:Nat)(z:Y Nat):hF y w (a::z)=(if Nat.blt 0 a&&Nat.blt a w&&beq (a|||w) w then gI y (w^^^a)||z.any (λb=>Nat.blt 0 b&&Nat.blt b w&&beq (a|||b) w)||hF y w z else hF y w z):=by
 conv_lhs=>unfold hF
 rw[oB];change (match Nat.blt 0 a with|false=>hF y w z|true=>match Nat.blt a w with|false=>hF y w z|true=>match beq (a|||w) w with|false=>hF y w z|true=>match gI y (w^^^a) with|true=>true|false=>match z.any (λb=>Nat.blt 0 b&&Nat.blt b w&&beq (a|||b) w) with|true=>true|false=>hF y w z)=_
 cases Nat.blt 0 a<;>cases Nat.blt a w<;>cases beq (a|||w) w <;>
  cases gI y (w^^^a)<;>cases z.any (λb=>Nat.blt 0 b&&Nat.blt b w&&beq (a|||b) w)<;>rfl
lemma hI {k j:Nat}(z:k≠j):(1<<<k).testBit j=false:=by rw[eo,fK,dy];exact decide_eq_false z
lemma mo {n w a:Nat}{u:Y Nat}(i:a∈u)(s:0<a)(r:a<w)(p:a|||w=w){k:Nat}(h:k<n)(v:a|||(1<<<k)=w):hF (1<<<n) w u=true:=by
 induction u with
 |nil=>cases i
 |cons x m l=>
  rw[mz];rcases f7.mp i with rfl|z
  . have f:(Nat.blt 0 a&&Nat.blt a w&&beq (a|||w) w)=true:=by
     simp[Nat.blt_eq,s,r,p]
    simp only[f,fY,eN];left;left
    have t:w^^^a=1<<<k:=by
     have q:a.testBit k=false:=by
      by_contra e
      have o:a.testBit k=true:=Bool.eq_true_of_not_eq_false e;have g:a=w:=(by rw[<- v];apply dg;intro j;rw[f0];by_cases y:k=j;{subst y;simp[o]};{rw[hI y,fj]});omega
     apply dg;intro j;rw[<- v,eS,f0];by_cases y:k=j;{subst y;rw[q,fc,Bool.xor_false]};{rw[hI y,fj,Bool.xor_self]}
    rw[t,jx];right;unfold iP;exact fp.mpr ⟨k,f1.mpr h,by rw[eo,fK]⟩
  . split;{simp only[eN];right;exact l z};{exact l z}
lemma jU {o w a b:Nat}:∀{p:Y Nat},a∈p->b∈p->a≠b->0<a->a<w->0<b->b<w->a|||b=w->hF o w p=true
 | [],j,_,_,_,_,_,_,_=>by cases j
 | x :: h,j,g,r,v,t,y,u,z=>by
  rw[mz];have k:a|||w=w:=(by rw[<- z,<- fx,fO]);have m:b|||w=w:=(by rw[<- z,Nat.or_left_comm b a b,fO]);rcases f7.mp j with rfl|q
  . rcases f7.mp g with rfl|s;{exact absurd rfl r}
    . have n:(Nat.blt 0 a&&Nat.blt a w&&beq (a|||w) w)=true:=by
       simp[Nat.blt_eq,v,t,k]
      simp only[n,fY,eN];left;right;exact ed.mpr ⟨b,s,by simp[Nat.blt_eq,y,u,z]⟩
  . rcases f7.mp g with rfl|s
    . have n:(Nat.blt 0 b&&Nat.blt b w&&beq (b|||w) w)=true:=by
       simp[Nat.blt_eq,y,u,m]
      simp only[n,fY,eN];left;right;have l:b|||a=w:=(by rw[<- z];exact dg λi=>by simp[Nat.testBit_or,fG]);exact ed.mpr ⟨a,q,by simp[Nat.blt_eq,v,t,l]⟩
    . split;{simp only[eN];right;exact jU q s r v t y u z};{exact jU q s r v t y u z}
def kH (y:Nat)(z:Y Nat)(w:Nat):Bool:=sv y w||hF y w z
lemma s5 {n w a b:Nat}{y:Y Nat}(ha:a∈gN n++y)(hb:b∈gN n++y)(s:a≠b)(t:0<a)(q:a<w)(u:0<b)(r:b<w)(z:a|||b=w):kH (1<<<n) y w=true:=by
 unfold kH;rw[eN];rw[kE,eQ] at ha hb;have d:a|||w=w:=(by rw[<- z,<- fx,fO]);have f:b|||w=w:=(by rw[<- z,Nat.or_left_comm b a b,fO]);rcases ha with v|l<;>rcases hb with x|m
 . unfold iP at v x;obtain⟨i,o,rfl⟩:=fp.mp v;obtain⟨j,p,rfl⟩:=fp.mp x;rw[f1] at o p;have g:i≠j:=λh=>s (by rw[h]);left;rw[<- z]
   have:=oL o p g
   simpa[eo] using this
 . unfold iP at v;obtain⟨i,o,rfl⟩:=fp.mp v;rw[f1] at o;have e:b|||(1<<< i)=w:=(by rw[<- z,eo,fK];exact dg λk=>by simp[Nat.testBit_or,fG]);right;exact mo m u r f o e
 . unfold iP at x;obtain⟨j,p,rfl⟩:=fp.mp x;rw[f1] at p;have c:a|||(1<<<j)=w:=(by rw[<- z,eo,fK]);right;exact mo l t q d p c
 . right;exact jU l m s t q u r z
def zr:Nat->Nat->Y Nat
 | 0,w=>(List.range (Nat.add w 1)).filter (λa=>beq (lor a w) w)
 | _ + 1,0=>[0]
 | k + 1,w + 1=>let y:=zr k (Nat.div (Nat.add w 1) 2);let z:=y.map (Nat.mul 2);match beq (land (Nat.add w 1) 1) 0 with | true=>z | false=>z++y.map (λx=>Nat.add (Nat.mul 2 x) 1)
lemma xP (k w:Nat):zr (k+1) (w+1)=let y:=zr k ((w+1)/2);let z:=y.map (2*·)
 if (w+1).testBit 0 then z++y.map (λx=>2*x+1) else z:=by
 conv_lhs=>unfold zr;dsimp only
 rw[show (1:Nat)=shiftLeft 1 0 from rfl,G4.ad.gB];cases (w+1).testBit 0<;>rfl
def F9 (w:Nat):Y Nat:=(zr 11 w).filter (λa=>Nat.blt 0 a&&Nat.blt a w)
def pW:Nat->Nat->Nat
 | 0,_=>0
 | k + 1,x=>
  match beq x 0 with
  |true=>0
  |false=>
   match beq (land x 1) 0 with | true=>pW k (shiftRight x 1) | false=>Nat.add 1 (pW k (shiftRight x 1))
lemma mP {a b w:Nat}(h:a|||b=w):(w^^^a)|||(b&&&a)=b:=by apply dg;intro i;have z:=fZ (·.testBit i) h;rw[f0] at z;rw[f0,eS,eM,<- z];cases a.testBit i<;>cases b.testBit i<;>rfl
lemma rQ (b a:Nat):(b&&&a)|||a=a:=by apply dg;intro i;rw[f0,eM];cases a.testBit i<;>cases b.testBit i<;>rfl
def gZ (y:Nat)(z:Y Nat):Y Nat->GX (Nat×Nat)->GX Nat
 | [],none=>none
 | [],some (w,_)=>some w
 | x :: u,v=>
  match kH y z x with
  |true=>gZ y z u v
  |false=>
   let p:=pW 11 x
   match v with
   |none=>gZ y z u (some (x,p))
   | some (_,t)=>
    match Nat.blt p t with | true=>gZ y z u (some (x,p)) | false=>gZ y z u v
lemma hJ (y:Nat)(z:Y Nat):∀(u:Y Nat) (v:GX (Nat×Nat)) (w:Nat),gZ y z u v=some w->(∃s,v=some (w,s))\/w∈u
 | [],none,_,h=>by cases h
 | [],some (a,s),w,h=>by simp only[gZ,Option.some.injEq] at h;subst h;exact g3 ⟨s,rfl⟩
 | x :: u,v,w,h=>by
  unfold gZ at h
  cases o:kH y z x with
  |true=>rw[o] at h;exact (hJ y z u v w h).elim g3 (λt=>g2 (di _ t))
  |false=>
   rw[o] at h
   cases v with
   |none=>rcases hJ y z u (some (x,pW 11 x)) w h with⟨_,q⟩|t;{cases q;exact g2 dE};{exact g2 (di _ t)}
   |some p=>
    dsimp only at h;cases r:Nat.blt (pW 11 x) p.2<;>rw[r] at h;{exact (hJ y z u (some p) w h).elim g3 (λt=>g2 (di _ t))}
    . rcases hJ y z u (some (x,pW 11 x)) w h with⟨_,q⟩|t;{cases q;exact g2 dE};{exact g2 (di _ t)}
def kc (y:Nat)(x z:Y Nat)(a b:Nat):Y Nat:=let k1:=if gI y b||jw b x||jw b z then z else b::z;if gI y a||jw a x||jw a k1 then k1 else a::k1
def nh (_n w:Nat)(f:Nat->Bool):Nat->Bool
 | 0=>false
 | i + 1=>
  let m:=shiftLeft 1 i
  match beq (land w m) 0 with
  |true=>nh _n w f i
  |false=>
   match f m with | true=>true | false=>nh _n w f i
lemma qi {n w:Nat}{f:Nat->Bool}:∀k i,i<k->w.testBit i=true->f (1<<< i)=true->nh n w f k=true
 | 0,_,x,_,_=>by cases x
 | k + 1,i,x,z,v=>by
  unfold nh;dsimp only;rw[ad.gB];by_cases u:i=k;{subst u;rw[z];change (match f (1<<< i) with|true=>true|false=>_)=true;rw[v]}
  . have y:=@qi n w f k i (by omega) z v;cases w.testBit k;{exact y};{cases f (shiftLeft 1 k)<;>[exact y;rfl]}
def vV (n x:Nat)(s:Y Nat)(y:Nat):Nat->Y Nat->Bool
 | 0,z=>ble z.length y
 | u + 1,z=>
  ble z.length y &&
   let v:=s++z
   if beq z.length y then
    z.all (kH x v)
   else
    match gZ x v z none with
    |none=>true
    |some w=>
     if beq (Nat.add z.length 1) y then
      nh n w (λa=>
       let b:=Nat.xor w a
       Nat.blt 0 b&&Nat.blt b w&&vV n x s y u (kc x s z a b)) n ||
      v.any (λa=>
       Nat.blt 0 a&&Nat.blt a w&&beq (lor a w) w &&
       let t:=Nat.xor w a
       (zr 11 a).any λc=>
        let b:=lor t c
        Nat.blt 0 b&&Nat.blt b w&&vV n x s y u (kc x s z a b))
     else
      (F9 w).any λa=>
       let t:=Nat.xor w a
       (zr 11 a).any λc=>
        let b:=lor t c;Nat.blt a b&&Nat.blt b w&&vV n x s y u (kc x s z a b)
def jR (n:Nat)(g z:a9.aO)(u:Nat):aQ:=(List.range n).flatMap λv=>(List.range n).filterMap λw=>
   if v !=w&& !u.testBit v&&i5 n g z u v w then some (v,w) else none
def z5 (z:aQ):Bool:=z.all λ(v,w)=> !(z.contains (w,v))&&z.all (λ(x,y)=>x !=w||z.contains (v,y))
def us (m:a9.aN)(u:Nat):Y aQ:=(jR (bI m).length (kW m true) (kW m false) u).sublists.filter z5
end Target.a7
namespace ag
abbrev aS:=Nat×Nat
inductive aY (history:Y Nat):Nat->Prop where
 | zero : aY history 0
 | prev {v} : v∈history → aY history v
 | join {a b} : aY history a → aY history b → aY history (a|||b)
 | meet {a b} : aY history a → aY history b → aY history (a&&&b)
lemma aY.zeroAt {v:Y Nat}{w p:Nat}(g:aY v w)(empty:∀a∈v,a.testBit p=false):w.testBit p=false:=by
 induction g with
 |zero=>simp
 | prev z=>exact empty _ z
 | join _ _ x y=>simp[Nat.testBit_or,x,y]
 | meet _ _ x y=>simp[Nat.testBit_and,x,y]
lemma aY.monoAt {u:Y Nat}{w p n:Nat}(g:aY u w)(v:∀a∈u,a.testBit p=true->a.testBit n=true):w.testBit p=true->w.testBit n=true:=by
 induction g with
 |zero=>simp
 | prev z=>exact v _ z
 | join _ _ x y=>simp only[f0,eN];exact Or.imp x y
 | meet _ _ x y=>simp only[eM,e9];exact And.imp x y
inductive aZ:Y aS->Y Nat->Prop where
 | nil : aZ [] []
 | gate {old s a b u v} : aZ old s → aY s u → aY s v →
   aZ ((a,b)::old) (((a|||u)&&&(b|||v))::s)
def kM (p n:Nat):Y aS->Bool×Bool
 | []=>(false,true)
 | (a,b)::z=>let (was,good):=kM p n z;let gO:=was||(a.testBit p&&b.testBit p);let yc:=(!a.testBit p||a.testBit n)&&(!b.testBit p||b.testBit n);(gO,good&&(!gO||yc))
lemma nR {ss:Y aS}{s:Y Nat}(g:aZ ss s)(p n:Nat):((kM p n ss).1=false->∀w∈s,w.testBit p=false)/\((kM p n ss).2=true->∀w∈s,w.testBit p=true->w.testBit n=true):=by
 induction g with
 |nil=>simp
 | @gate old h a b u v g lu rv i=>
  rcases e:kM p n old with⟨m,l⟩;simp only[e] at i;let z:=(a|||u)&&&(b|||v);have zero (r:m=false) (no:(a.testBit p&&b.testBit p)=false) : z.testBit p=false:=by have x:=lu.zeroAt (i.1 r);have y:=rv.zeroAt (i.1 r);simpa[z,eM,f0,x,y] using no
  have d (hg:l=true) (j:a.testBit p=true->a.testBit n=true)
   (k:b.testBit p=true->b.testBit n=true) :
   z.testBit p=true->z.testBit n=true:=by
   have x:=lu.monoAt (i.2 hg);have y:=rv.monoAt (i.2 hg);simp only[z,eM,f0,e9,eN];exact And.imp (Or.imp j x) (Or.imp k y)
  simp only[kM,e];constructor;{intro t w hw;have f:m=false/\(a.testBit p&&b.testBit p)=false:=(by simpa using t);rcases f7.mp hw with rfl|q;{exact zero f.1 f.2};{exact i.1 f.1 _ q}}
  . intro ok w hw;simp only[e9] at ok;have o:l=true:=ok.1;rcases f7.mp hw with rfl|q;{by_cases z0:(m||(a.testBit p&&b.testBit p))=true;{have c:=ok.2;simp only[z0,f9,fc,e9] at c;apply d o;{cases aa:a.testBit p<;>simp_all};{cases bb:b.testBit p<;>simp_all}};{have f:m=false/\(a.testBit p&&b.testBit p)=false:=(by simpa using z0);intro on;have zs:=zero f.1 f.2;change z.testBit p=true at on;rw[zs] at on;contradiction}};{exact i.2 o _ q}
def tY (y:Y aS)(z:Nat):Bool:=let p:=z/30;let n:=z % 30;Nat.testBit 164450796 p&& !Nat.testBit 164450796 n&&(kM p n y).2
end ag
namespace aj
open G4.a8
open Target ag Finset
def j0 (f:Nat->Bool):Nat->Nat
 | 0=>0
 | n+1=>j0 f n|||(if f n then 2^n else 0)
lemma q2 (f:Nat->Bool)(n i:Nat):(j0 f n).testBit i=(decide (i<n)&&f i):=by
 induction n with
 |zero=>simp[j0]
 |succ n x=>rw[j0,f0,x];rcases Nat.lt_trichotomy i n with h|h|h;{have y:i<n+1:=(by omega);have z:n≠i:=(by omega);cases f n<;>simp[h,y,z]};{subst i;cases f n<;>simp};{have y:¬i<n+1:=(by omega);have w:¬i<n:=(by omega);have z:n≠i:=(by omega);cases f n<;>simp[y,w,z]}
def hO (f:Fin 5->Fin 6->Bool):Nat:=j0 (λk=>f ⟨k/6 % 5,fW _ (by decide)⟩ ⟨k % 6,fW _ (by decide)⟩) 30
lemma nk (f g:Fin 5->Fin 6->Bool):hO (λr c=>f r c||g r c)=hO f|||hO g:=by apply dg;intro i;simp only[hO,f0,q2];cases decide (i<30)<;>simp
lemma um (f g:Fin 5->Fin 6->Bool):hO (λr c=>f r c&&g r c)=hO f&&&hO g:=by apply dg;intro i;simp only[hO,eM,q2];cases decide (i<30)<;>simp
lemma oZ:hO (λ_ _=>false)=0:=by decide +kernel
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
def gR (w:Fin N):Nat:=hO (λr c=>D.bT {K.mn r,K.col c} w)
def raw (w:Fin N):Nat:=hO (λr c=>D.bT {K.mn r} w||D.bT {K.col c} w)
lemma sU (w:Fin N):raw K w|||gR K w=gR K w:=by
 rw[raw,gR,<-nk];congr 1
 funext r c
 have a:D.bT {K.mn r} w=true->D.bT {K.mn r,K.col c} w=true:=D.zn (by simp) w;have b:D.bT {K.col c} w=true->D.bT {K.mn r,K.col c} w=true:=D.zn (by simp) w;cases h:D.bT {K.mn r} w<;>cases j:D.bT {K.col c} w<;>simp_all
lemma zE {w:Fin N}(z:w∈D.bS):raw K w=gR K w:=by
 unfold raw gR;congr 1
 funext r c
 simp[D.ce _ _ z]
lemma yQ:raw K S.output=0:=by
 unfold raw
 convert oZ using 2
 funext r c
 simp[S.c5 _ (K.bL _)]
lemma ur:gR K S.output=164450796:=by
 have z:(λr c=>D.bT {K.mn r,K.col c} S.output)=(λr c=>qX r.val c.val):=by
  funext r c
  exact eP.mpr (K.bM r c)
 rw[gR,z];decide +kernel
def xI (w:Fin N):Fin N×Fin N:=
 if h:w∉D.bS then  let z:=Finset.card_eq_two.mp (D.cz w h);(z.choose,z.choose_spec.choose) else (w,w)
lemma lw {w:Fin N}(z:w∉D.bS):D.b8 w={(xI (D:=D) w).1,(xI (D:=D) w).2}:=by simpa[xI,z] using ((Finset.card_eq_two.mp (D.cz w z)).choose_spec.choose_spec).2
def gC (w:Fin N):Fin N×Fin N:=let p:=xI (D:=D) w;if raw K p.1≤raw K p.2 then p else (p.2,p.1)
lemma iO {w:Fin N}(z:w∉D.bS):D.b8 w={(gC K w).1,(gC K w).2}:=by by_cases h:raw K (xI (D:=D) w).1≤raw K (xI (D:=D) w).2;{simpa[gC,h] using lw (D:=D) z};{simpa[gC,h,eK] using lw (D:=D) z}
lemma wW (w:Fin N):raw K (gC K w).1≤raw K (gC K w).2:=by by_cases h:raw K (xI (D:=D) w).1≤raw K (xI (D:=D) w).2;{simp[gC,h]};{simpa[gC,h] using le_of_not_ge h}
def jv (w:Fin N):aS:=(raw K (gC K w).1,raw K (gC K w).2)
lemma ut {w:Fin N}(z:w∉D.bS)(P:O (Fin N)):D.bT P w=if D.bX w then D.bT P (gC K w).1||D.bT P (gC K w).2 else D.bT P (gC K w).1&&D.bT P (gC K w).2:=by rw[D.cl P w z,iO K z];cases D.bX w<;>simp
lemma nX {w:Fin N}(y:w∉D.bS):gR K w=if D.bX w then gR K (gC K w).1|||gR K (gC K w).2 else gR K (gC K w).1&&&gR K (gC K w).2:=by
 cases z:D.bX w
 . change gR K w=gR K _&&&gR K _;simp only[gR,<-um];apply fZ hO
   funext r c
   simpa only [z,dD,fX] using ut K y {K.mn r,K.col c}
 . change gR K w=gR K _|||gR K _;simp only[gR,<-nk];apply fZ hO
   funext r c
   simpa only [z,fY] using ut K y {K.mn r,K.col c}
lemma CH {w:Fin N}(z:w∉D.bS)(bX:D.bX w=true):raw K w=raw K (gC K w).1|||raw K (gC K w).2:=by
 simp only[raw,<-nk];congr 1
 funext r c
 simp only[ut K z,bX,fY]
 ac_rfl
end aj
namespace ao
open G4.a8
open Finset
open scoped BigOperators
variable {N:Nat} {D:au N} (S:D.aA)
def oExc (D:au N)(T:O (Fin N))(w:Fin N):Nat:=D.bf w-1-(if w∈T then 1 else 0)
lemma spEx (A T:O (Fin N))(x:∀w∈T,2≤D.bf w):(∑ w∈A,(D.bf w-1))=(A ∩ T).card+∑ w∈A,oExc D T w:=by
 have split (w:Fin N):(D.bf w-1)=(if w∈T then 1 else 0)+oExc D T w:=by by_cases z:w∈T;{have y:=x w z;simp only[oExc,z,fY];omega};{simp[oExc,z]}
 simp_rw[split]
 rw[gr]
 simp
lemma su (T:O (Fin N)){y:Nat}(e:S.bU≤T.card+y)(t:∀w∈T,2≤D.bf w){x:Fin N}(hx:x∈D.bS)(J:O (Fin N))(r:∀w∈J,w∈(S.be x).erase x/\2≤(D.b8 w ∩ S.be x).card):(gP D.b8 (S.be x)).card+J.card≤1+(S.be x ∩ T).card+y:=by
 classical
 let A:=S.be x;let L:=gP D.b8 A;have n (v:Fin N):v∈L<->v∉A/\∃q∈A,q∈D.b8 v:=(by simp[L,gP]);have p:x∈A:=(by simp[A,au.aA.be,D.ce _ _ hx])
 have u:=e1 (s:=(univ:O (Fin N)))
  (f:=λv=>(if v∈A.erase x then 1 else 0)+(if v∈J then 1 else 0) +
   (if v∈L then 1 else 0)) (g:=λv=>(D.b8 v ∩ A).card) (by
   intro v _;by_cases k:v∈A.erase x;{have b:=g5 k;have o:v∉L:=λh=>((n v).mp h).1 b;by_cases j:v∈J;{simpa[k,j,o] using (r v j).2};{have l:=Finset.card_pos.mpr (S.iR hx v b (g6 k));simpa[k,j,o] using l}}
   . have nj:v∉J:=λj=>k (r v j).1;by_cases c:v∈L;{obtain⟨a,ha,hp⟩:=((n v).mp c).2;have l:0<(D.b8 v ∩ A).card:=gv.mpr ⟨a,gg.mpr ⟨hp,ha⟩⟩;simpa[k,nj,c] using l}
     . simp[k,nj,c])
 simp only[gr,sum_boole,gd,ga,fQ,gA p] at u;rw[<- kG D.b8 A] at u;change _≤∑ w∈A,D.bf w at u;have z:=spEx (D:=D) univ T t;rw[ga] at z;change S.bU=_ at z;have m:=spEx (D:=D) A T t;have z0:=g4 (f:=oExc D T) (g7 A);have d:(∑ w∈A,D.bf w)≤A.card+(A ∩ T).card+y:=(by have le:(∑ w∈A,D.bf w)≤∑ w∈A,(1+(D.bf w-1)):=(by exact e1 (λw _=>by omega));simp only[gr,sum_const,smul_eq_mul,mul_one] at le;omega);have i:0<A.card:=gv.mpr ⟨x,p⟩;change L.card+J.card≤1+(A ∩ T).card+y;omega
lemma i4 {x y a h:Fin N}(w:D.bT {y} (D.bH x)=true)(u:a∈D.b8 h)(s:D.bX h=false)(be:D.bT {x} a=true):D.bT {y} a=true:=by
 classical
 by_cases t:D.bY x a;{rcases D.B9 (D.xj x) a t with n|⟨b,m⟩;{rwa[n]};{have o:=D.r6 m.1 u;have v:=m.2;rw[<- o,s] at v;contradiction}}
 . have p:({x}:O (Fin N))⊆{x,y}:=(by simp);have r:({y}:O (Fin N))⊆{x,y}:=(by simp);have n:D.bT {x,y} (D.bH x)=D.bT {y} (D.bH x):=(by rw[D.zn r _ w,w])
   have q:=D.lA (P:={x,y}) (Q:={y}) (D.xj x)
    (λz _ ne=>by simp[ne]) n t
   exact q▸D.zn p _ be
end ao
namespace aj
open G4.a8
open G4.a9
open Target ao
def phys (m:aN)(b:Nat):Nat:=hO (λr c=> b.testBit (gV (bI m) r.val)||b.testBit (gV (bI m) (5+c.val)))
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
lemma iJ {h w:Fin N}(z:w∈D.b8 h)(v:D.bX h=false)(i:Fin 11):D.bT {K.bV i} w=D.bT {K.bo.bj (K.qm i)} w:=by apply eP.mpr;have u:=K.lk i;change D.bH (K.bo.bj (K.qm i))=D.bH (K.bV i) at u;constructor;{apply i4 (D:=D) (x:=K.bV i) (y:=K.bo.bj (K.qm i)) _ z v;rw[<-u];exact S.o6 (K.bo.cWrR _)};{apply i4 (D:=D) (x:=K.bo.bj (K.qm i)) (y:=K.bV i) _ z v;rw[u];exact S.o6 (K.bL i)}
lemma xV {h w:Fin N}(z:w∈D.b8 h)(u:D.bX h=false)(b:Nat)(t:∀v:K.bJ,b.testBit v.val=D.bT {K.bo.bj v} w):raw K w=phys K.bq b:=by
 unfold raw phys;apply fZ hO
 funext r c
 have x:=(iJ K z u (fJ 6 r)).trans (t (K.qm (fJ 6 r))).symm;have y:=(iJ K z u (fU 5 c)).trans (t (K.qm (fU 5 c))).symm;exact congrArg₂ (·||·) x y
end aj
namespace ag
inductive aX where
 | zero | left | right | both | ck
 deriving DecidableEq
def aX.word (a b:Nat):aX->Nat
 | .zero=>0
 | .left=>a
 | .right=>b
 | .both=>a&&&b
 | .ck=>a|||b
def combine:Bool->aX->aX->aX
 | false,.zero,.zero=>.zero
 | false,.zero,.left=>.zero
 | false,.zero,.right=>.zero
 | false,.zero,.both=>.zero
 | false,.zero,.ck=>.zero
 | false,.left,.zero=>.zero
 | false,.left,.left=>.left
 | false,.left,.right=>.both
 | false,.left,.both=>.both
 | false,.left,.ck=>.left
 | false,.right,.zero=>.zero
 | false,.right,.left=>.both
 | false,.right,.right=>.right
 | false,.right,.both=>.both
 | false,.right,.ck=>.right
 | false,.both,.zero=>.zero
 | false,.both,.left=>.both
 | false,.both,.right=>.both
 | false,.both,.both=>.both
 | false,.both,.ck=>.both
 | false,.ck,.zero=>.zero
 | false,.ck,.left=>.left
 | false,.ck,.right=>.right
 | false,.ck,.both=>.both
 | false,.ck,.ck=>.ck
 | true,.zero,.zero=>.zero
 | true,.zero,.left=>.left
 | true,.zero,.right=>.right
 | true,.zero,.both=>.both
 | true,.zero,.ck=>.ck
 | true,.left,.zero=>.left
 | true,.left,.left=>.left
 | true,.left,.right=>.ck
 | true,.left,.both=>.left
 | true,.left,.ck=>.ck
 | true,.right,.zero=>.right
 | true,.right,.left=>.ck
 | true,.right,.right=>.right
 | true,.right,.both=>.right
 | true,.right,.ck=>.ck
 | true,.both,.zero=>.both
 | true,.both,.left=>.left
 | true,.both,.right=>.right
 | true,.both,.both=>.both
 | true,.both,.ck=>.ck
 | true,.ck,.zero=>.ck
 | true,.ck,.left=>.ck
 | true,.ck,.right=>.ck
 | true,.ck,.both=>.ck
 | true,.ck,.ck=>.ck
lemma rE (z:Bool)(a b:Nat)(x y:aX):(combine z x y).word a b=if z then x.word a b|||y.word a b else x.word a b&&&y.word a b:=by
 apply dg;intro i
 cases z<;>cases x<;>cases y <;>
  simp only[combine,aX.word,eM,f0,fY,fX,dD,eg]
 all_goals cases a.testBit i<;>cases b.testBit i<;>decide
lemma xB {z:Y Nat}{a b w:Nat}(raw:∀v∈z,v=a\/v=b)(h:aY z w):∃k:aX,w=k.word a b:=by
 induction h with
 |zero=>exact⟨.zero,rfl⟩
 | prev m => rcases raw _ m with rfl|rfl
             . exact⟨.left,rfl⟩
             . exact⟨.right,rfl⟩
 | join _ _ u v=>obtain⟨x,rfl⟩:=u;obtain⟨y,rfl⟩:=v;exact⟨combine true x y,(rE true a b x y).symm⟩
 | meet _ _ u v=>obtain⟨x,rfl⟩:=u;obtain⟨y,rfl⟩:=v;exact⟨combine false x y,(rE false a b x y).symm⟩
def jn:Y Nat->Y Nat
 | []=>[0]
 | [a]=>[0,a]
 | a::b::_=>[0,a,b,a&&&b,a|||b]
lemma uD {y:Y Nat}(x:y.length≤2){w:Nat}(h:aY y w):w∈jn y:=by rcases y with _|⟨a,_|⟨b,z⟩⟩;{obtain⟨k,v⟩:=xB (a:=0) (b:=0) (by simp) h;cases k<;>simpa[jn,aX.word] using v};{obtain⟨k,v⟩:=xB (a:=a) (b:=a) (by simp) h;cases k<;>simp_all [jn,aX.word]};{have u:z=[]:=(by simpa using x);subst z;obtain⟨k,rfl⟩:=xB (a:=a) (b:=b) (by simp) h;cases k<;>simp[jn,aX.word]}
lemma aZ.length_eq {y:Y aS}{z:Y Nat}(g:aZ y z):z.length=y.length:=by induction g<;>simp_all
end ag
namespace aj
open G4.a8
open Target ag Finset
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
def prds:O (Fin N):=
 univ.filter λw=>w∉D.bS/\D.bX w=false/\
  (raw K (gC K w).1≠0\/raw K (gC K w).2≠0)
def oX:Y (Fin N):=(prds K).sort (·≥·)
def v2:Y aS:=((oX K).map (jv K)).reverse
lemma kz {w:Fin N}(z:w∉D.bS):(gC K w).1<w/\(gC K w).2<w:=by constructor<;>apply D.earlier<;>rw[iO K z]<;>simp
lemma uI (w:Fin N)(u:Y (Fin N))(z:∀i∈prds K,i≤w->i∈u):∃x,aY (u.map (gR K)) x/\gR K w=raw K w|||x:=by
 induction w using (measure (λv:Fin N=>v.val)).wf.induction with
 | h w p=>
  by_cases bS:w∈D.bS
  . exact⟨0,.zero,by simp[zE K bS]⟩
  by_cases gL:w∈prds K
  . exact⟨_,.prev (fp.mpr ⟨_,z w gL le_rfl,rfl⟩),(sU K w).symm⟩
  let a:=(gC K w).1;let b:=(gC K w).2;have n:a<w:=(kz K bS).1;have o:b<w:=(kz K bS).2;obtain⟨x,l,k⟩:=p a n (λi q t=>z i q (t.trans n.le));obtain⟨y,m,s⟩:=p b o (λi q t=>z i q (t.trans o.le))
  cases r:D.bX w
  . have empty:raw K a=0/\raw K b=0:=by
     simpa[prds,bS,r,a,b] using gL
    have val:gR K w=x&&&y:=(by rw[nX K bS];simp only[r,dD,fX];change gR K a&&&gR K b=_;rw[k,s,empty.1,empty.2,fP,fP]);refine⟨_,.meet l m,?_⟩;rw[<-val];exact (sU K w).symm
  . refine⟨_,.join l m,?_⟩;rw[nX K bS,CH K bS r];simp only[r,fY];change gR K a|||gR K b=(raw K a|||raw K b)|||(x|||y);rw[k,s]
    ac_rfl
lemma vS (q:Y (Fin N))(all:∀w∈q,w∈prds K)(r:q.Pairwise (. > ·))(s:∀w∈q,∀j∈prds K,j<w->j∈q):aZ (q.map (jv K)) (q.map (gR K)):=by
 induction q with
 |nil=>exact .nil
 |cons w t c=>
  have o:=all w (by simp);have u:w∉D.bS/\D.bX w=false/\(raw K (gC K w).1≠0\/raw K (gC K w).2≠0):=(by simpa[prds] using o);obtain⟨l,k⟩:=List.pairwise_cons.mp r;have z (j:Fin N) (m:j∈prds K) (e:j<w):j∈t:=by rcases f7.mp (s w (by simp) j m e) with b|i;{exact (e.ne b).elim};{exact i}
  have p:=c (λv h=>all v (by simp[h])) k (λv h j m g=>
   z j m (g.trans (l v h)))
  have left:=(kz K u.1).1;have right:=(kz K u.1).2;obtain⟨x,cx,ax⟩:=uI K (gC K w).1 t (λj m n=>z j m (lt_of_le_of_lt n left));obtain⟨y,a,f⟩:=uI K (gC K w).2 t (λj m n=>z j m (lt_of_le_of_lt n right));have d:=nX K u.1;simp only[u.2.1,dD,fX,ax,f] at d;simp only[f8,jv,d];exact aZ.gate p cx a
lemma jM:aZ (v2 K).reverse ((oX K).map (gR K)):=by rw[v2,List.reverse_reverse];apply vS;{intro w z;simpa[oX] using z};{exact (prds K).sortedGT_sort.pairwise};{intro w z j y x;simpa[oX] using y}
lemma ku:aY ((oX K).map (gR K)) 164450796:=by
 obtain⟨x,y,z⟩:=uI K S.output (oX K)
  (λj hj _=>by simpa[oX] using hj)
 rw[yQ,ur,fP] at z;exact z▸y
end aj
namespace ap
open G4.a8
open Finset
variable {N:Nat} (D:au N)
end ap
namespace Target.a7
open G4
open ad
lemma noDouble {z:Y Nat}(M:aG z){g v:Nat}{o:Bool}(a:M.side g v o=true)(b:M.side g v (!o)=true):False:=by cases o;{exact dF ((M.cH g v a).symm.trans b)};{exact dF ((M.cH g v b).symm.trans a)}
lemma paintedFlip {z:Y Nat}{M:aG z}{g:Nat}{o:Bool}{c:aF}(h:aH M c g o):aH M (ad.lQ c) g (!o):=by refine⟨h.right,?_,h.forbidsRight,?_⟩;{simpa[ad.lQ] using h.left};{simpa[ad.lQ] using h.forbidsLeft}
lemma noOverlap {p q:Nat}(z:∀v,p.testBit v=true->q.testBit v=true->False):p&&&q=0:=by
 apply dg;intro v;simp only[eM,eg];cases x:p.testBit v<;>cases y:q.testBit v<;>first
 | rfl
 | exact False.elim (z v x y)
lemma paintedMerge {p:Y Nat}{M:aG p}{g:Nat}{o:Bool}{a b:aF}(q:aH M a g o)(s:aH M b g o)(t:qW a)(n:qW b):∃r,uu a b=some r/\qW r/\aH M r g o:=by
 let r:aF:=⟨a.bt|||b.bt,a.bu|||b.bu,a.bA|||b.bA,
  a.bB|||b.bB,a.bC|||b.bC,a.bD|||b.bD⟩
 have all:aH M r g o:=by constructor;{intro v h;simp only[r,f0,eN] at h;exact h.elim (q.left v) (s.left v)};{intro v h;simp only[r,f0,eN] at h;exact h.elim (q.right v) (s.right v)};{intro v h;simp only[r,f0,eN] at h;exact h.elim (q.forbidsLeft v) (s.forbidsLeft v)};{intro v h;simp only[r,f0,eN] at h;exact h.elim (q.forbidsRight v) (s.forbidsRight v)}
 have u:r.bt&&&r.bu=0:=noOverlap
  (λv x y=>noDouble M (all.left v x) (all.right v y))
 have w:r.bt&&&r.bA=0:=noOverlap
  (λv x y=>dF ((all.forbidsLeft v y).symm.trans (all.left v x)))
 have z:r.bu&&&r.bB=0:=noOverlap
  (λv x y=>dF ((all.forbidsRight v y).symm.trans (all.right v x)))
 refine⟨r,?_,?_,all⟩
 . change
    (if (r.bt&&&r.bu) !=0||(r.bt&&&r.bA) !=0||(r.bu&&&r.bB) !=0 ||
     (a.bC !=0&&b.bC !=0)||(a.bD !=0&&b.bD !=0)
    then none else some r)=some r
   simp[u,w,z,t.1,t.2]
 . simp[r,qW,t.1,t.2,n.1,n.2]
lemma collision {α β:Type}[DecidableEq β](f:α->β)(l:Y α)(z:¬(l.map f).Nodup):∃v x y a b,l=v++a::(x++b::y)/\f a=f b:=by
 induction l with
 |nil=>exact False.elim (z List.nodup_nil)
 |cons a t n=>
  by_cases p:f a∈t.map f;{obtain⟨b,r,q⟩:=fp.mp p;obtain⟨x,y,w⟩:=List.append_of_mem r;exact⟨[],x,y,a,b,by simp[w],q.symm⟩}
  . have u:¬List.Nodup (t.map f):=by
     intro s;exact z (eW.mpr ⟨p,s⟩)
    obtain⟨v,x,y,b,c,w,q⟩:=n u;exact⟨a::v,x,y,b,c,by simp[w],q⟩
def ky {y:Y Nat}(M:aG y)(z:Y aF):Prop:=∃code:aF->Nat×Bool,(z.map (λc=>(code c).1)).Nodup/\∀c∈z,qW c/\aH M c (code c).1 (code c).2
def vU (z:Y Nat):Nat->Y aF->Y (Y aF)
 | 0,b=>[b]
 | n+1,b=>
  match yP z b with
  |none=>[b]
  |some v=>
   if yo z b v=0 then [b] else (ad.next v b).flatMap (λc=>vU z n (yF c))
def xm (a b:aF):Ordering:=
 match beq a.bt b.bt with
 |false=>match Nat.blt a.bt b.bt with|true=>.lt|false=>.gt
 |true=>
  match beq a.bu b.bu with
  |false=>match Nat.blt a.bu b.bu with|true=>.lt|false=>.gt
  |true=>
   match beq a.bA b.bA with
   |false=>match Nat.blt a.bA b.bA with|true=>.lt|false=>.gt
   |true=>
    match beq a.bB b.bB with
    |false=>match Nat.blt a.bB b.bB with|true=>.lt|false=>.gt
    |true=>
     match beq a.bC b.bC with
     |false=>match Nat.blt a.bC b.bC with|true=>.lt|false=>.gt
     |true=>
      match beq a.bD b.bD with
      |false=>match Nat.blt a.bD b.bD with|true=>.lt|false=>.gt
      |true=>.eq
lemma zU {a b:aF}(h:xm a b=.eq):a=b:=by
 cases a with|mk a1 a2 a3 a4 a5 a6=>
 cases b with|mk b1 b2 b3 b4 b5 b6=>
 unfold xm at h;dsimp only at h;cases t:beq a1 b1<;>rw[t] at h<;>dsimp only at h
 . cases z:Nat.blt a1 b1<;>rw[z] at h<;>cases h
 cases u:beq a2 b2<;>rw[u] at h<;>dsimp only at h
 . cases z:Nat.blt a2 b2<;>rw[z] at h<;>cases h
 cases v:beq a3 b3<;>rw[v] at h<;>dsimp only at h
 . cases z:Nat.blt a3 b3<;>rw[z] at h<;>cases h
 cases w:beq a4 b4<;>rw[w] at h<;>dsimp only at h
 . cases z:Nat.blt a4 b4<;>rw[z] at h<;>cases h
 cases x:beq a5 b5<;>rw[x] at h<;>dsimp only at h
 . cases z:Nat.blt a5 b5<;>rw[z] at h<;>cases h
 cases y:beq a6 b6<;>rw[y] at h<;>dsimp only at h
 . cases z:Nat.blt a6 b6<;>rw[z] at h<;>cases h
 rw[fR.mp t,fR.mp u,fR.mp v,fR.mp w,fR.mp x,fR.mp y]
def v5:Y aF->Y aF->Ordering
 | [],[]=>.eq
 | [],_ :: _=>.lt
 | _ :: _,[]=>.gt
 | a :: as,b :: z=>match xm a b with|.eq=>v5 as z|c=>c
lemma wE:∀{x y:Y aF},v5 x y=.eq->x=y
 | [],[],_=>rfl
 | [],_ :: _,h=>by cases h
 | _ :: _,[],h=>by cases h
 | a :: as,b :: w,h=>by
  unfold v5 at h
  cases z:xm a b with
  | lt=>rw[z] at h;cases h
  | gt=>rw[z] at h;cases h
  | eq=>rw[z] at h;rw[zU z,wE h]
def o7:Nat->Y (Y aF)->Y (Y aF)->Y (Y aF)
 | _,[],z=>z
 | _,w,[]=>w
 | 0,w,z=>w++z
 | n + 1,x :: w,y :: z=>
  match v5 x y with | .lt=>x::o7 n w (y::z) | .eq=>x::o7 n w z | .gt=>y::o7 n (x::w) z
lemma j4:∀(n:Nat) (w z:Y (Y aF)) {b:Y aF},(b∈w\/b∈z)->b∈o7 n w z
 | _,[],z,_,h=>by unfold o7;exact h.elim (λh=>by cases h) id
 | _,x :: w,[],_,h=>by unfold o7;exact h.elim id (λh=>by cases h)
 | 0,x :: w,y :: z,_,h=>by unfold o7;exact eQ.mpr h
 | n + 1,x :: w,y :: z,b,h=>by
  unfold o7
  cases q:v5 x y with
  | lt=>rcases h with s|t;{rcases f7.mp s with rfl|u;{exact dE};{exact di _ (j4 n w (y::z) (g3 u))}};{exact di _ (j4 n w (y::z) (g2 t))}
  | eq=>have r:x=y:=wE q;rcases h with s|t;{rcases f7.mp s with rfl|u;{exact dE};{exact di _ (j4 n w z (g3 u))}};{rcases f7.mp t with rfl|v;{rw[r];exact dE};{exact di _ (j4 n w z (g2 v))}}
  | gt=>
   rcases h with s|t;{exact di _ (j4 n (x::w) z (g3 s))}
   . rcases f7.mp t with rfl|v;{exact dE};{exact di _ (j4 n (x::w) z (g2 v))}
def jL:GX (Y (Y aF))->Y (Y (Y aF))->Y (Y (Y aF))
 | none,[]=>[]
 | some a,[]=>[a]
 | none,a :: z=>jL (some a) z
 | some a,b :: z=>o7 (a.length+b.length) a b::jL none z
lemma mY:∀(t:GX (Y (Y aF))) (w:Y (Y (Y aF))) {x:Y aF},((∃a,t=some a/\x∈a)\/x∈w.flatten)->x∈(jL t w).flatten
 | none,[],_,h=>by rcases h with⟨_,u,_⟩|y;{cases u};{exact y}
 | some a,[],_,h=>by simp only[jL,e0,List.flatten_nil,eT];rcases h with⟨_,u,r⟩|y;{cases u;exact r};{cases y}
 | none,a :: z,x,h=>by unfold jL;apply mY (some a) z;rcases h with⟨_,u,_⟩|y;{cases u};{simp only[e0,eQ] at y;exact y.elim (λs=>g3 ⟨a,rfl,s⟩) g2}
 | some a,b :: z,x,h=>by
  simp only[jL,e0,eQ];rcases h with⟨_,u,s⟩|y;{cases u;exact g3 (j4 _ a b (g3 s))}
  . simp only[e0,eQ] at y;rcases y with q|v;{exact g3 (j4 _ a b (g2 q))};{exact g2 (mY none z (g2 v))}
def q0:Nat->Y (Y (Y aF))->Y (Y aF)
 | _,[]=>[]
 | _,[a]=>a
 | 0,z=>z.flatten
 | k + 1,z=>q0 k (jL none z)
lemma qj:∀(k:Nat) (z:Y (Y (Y aF))) {x:Y aF},x∈z.flatten->x∈q0 k z
 | _,[],_,h=>by cases h
 | _,[a],_,h=>by simpa[q0] using h
 | 0,_ :: _ :: _,_,h=>h
 | k + 1,a :: b :: y,x,h=>qj k (jL none (a::b::y)) (mY none (a::b::y) (g2 h))
def n8 (z:Y (Y aF)):Y (Y aF):=q0 16 (z.map λx=>[x])
lemma mX {z:Y (Y aF)}{x:Y aF}(h:x∈z):x∈n8 z:=by unfold n8;apply qj;exact eH.mpr ⟨[x],fp.mpr ⟨x,h,rfl⟩,dE⟩
def yl (b:Y aF):Nat->Y Nat->GX (Y (Y aF)×Nat)->GX (Y (Y aF))
 | _,[],none=>none
 | _,[],some (x,_)=>some (x.map yF)
 | v,c :: u,y=>
  let w:=Nat.add v 1
  match ble (ad.yw (shiftLeft 1 v) b) c with
  |true=>yl b w u y
  |false=>
   match ad.wt v b with
   | []=>some []
   | h :: t=>
    let z:=h::t;let l:=z.length
    match y with
    |none=>yl b w u (some (z,l))
    | some (_,s)=>
     match Nat.blt l s with | true=>yl b w u (some (z,l)) | false=>yl b w u y
lemma lR {s:Y Nat}(M:aG s){b:Y aF}(gO:qY M b):∀(v:Nat) (q:Y Nat) (r:GX (Y (Y aF)×Nat)),(∀i (m:i<q.length),q[i]'m=s.getD (v+i) 0)->(∀u d,r=some (u,d)->∃c∈u,qY M c)->match yl b v q r with
     |none=>True
     |some n=>∃c∈n,qY M c
 | _,[],none,_,_=>trivial
 | _,[],some (u,d),_,w=>by obtain⟨c,e,hf⟩:=w u d rfl;exact⟨yF c,fp.mpr ⟨c,e,rfl⟩,iK hf⟩
 | v,c :: q,r,o,w=>by
   unfold yl;dsimp only;have f:c=s.getD v 0:=by simpa using o 0 (eC _)
   have z:∀i (m:i<q.length),q[i]'m=s.getD (v+1+i) 0:=λi m=>by
     have:=o (i+1) (eF m)
     simpa[fm,ft 1 i] using this
   rw[ad.yv]
   cases k:ble (ad.xq v b) c with
   |true=>exact lR M gO (v+1) q r z w
   |false=>
     have zz:s.getD v 0<(b.filter (hD v)).length:=by
       rw[<- ad.xo,<- f]
       have:=(dS.mp k)
       have z0:¬(ad.xq v b≤c):=λh=>this (fV.mpr h);omega
     have g:0<yo s b v:=(by unfold yo;omega);have y:∃x∈ad.wt v b,qY M x:=by obtain⟨x,a,j⟩:=u5 M gO g;exact⟨x,ad.mD v b a,j⟩
     cases l:ad.wt v b with
     |nil=>rw[l] at y;obtain⟨_,e,_⟩:=y;cases e
     |cons h t=>
       dsimp only
       cases r with
       |none=>
         exact lR M gO (v+1) q (some (h::t,(h::t).length)) z
           (λ_ _ he=>by cases he;rw[<- l];exact y)
       |some p=>
         dsimp only
         cases zs:Nat.blt (h::t).length p.2 with
         |true=>
           exact lR M gO (v+1) q (some (h::t,(h::t).length)) z
             (λ_ _ he=>by cases he;rw[<- l];exact y)
         |false=>exact lR M gO (v+1) q (some p) z w
def r9 (y:Y Nat):Y (Y aF)->Y (Y aF)->Y (Y aF)->Y (Y aF)×Y (Y aF)
 | [],done,z=>(done,z)
 | b :: x,done,z=>
  match yl b 0 y none with | none=>r9 y x (b::done) z | some kids=>r9 y x done (kids++z)
lemma mT {y:Y Nat}(M:aG y):∀(q done w:Y (Y aF)),((∃b∈q,qY M b)\/(∃b∈done,qY M b)\/(∃b∈w,qY M b))->let r:=r9 y q done w
 (∃b∈r.1,qY M b)\/(∃b∈r.2,qY M b)
 | [],done,w,h=>by rcases h with⟨_,f,_⟩|m;{cases f};{exact m}
 | b :: q,done,w,h=>by
  unfold r9;have t:∀i (o:i<y.length),y[i]'o=y.getD (0+i) 0:=λi o=>by rw[fv,dj _ 0 o]
  cases g:yl b 0 y none with
  |none=>apply mT M q (b::done) w;rcases h with⟨x,u,z⟩|l|p;{rcases f7.mp u with rfl|v;{exact g2 (g3 ⟨x,dE,z⟩)};{exact g3 ⟨x,v,z⟩}};{obtain⟨x,u,z⟩:=l;exact g2 (g3 ⟨x,di _ u,z⟩)};{exact g2 (g2 p)}
  |some s=>
   apply mT M q done (s++w);rcases h with⟨x,u,z⟩|l|p
   . rcases f7.mp u with rfl|v
     . have j:=lR M z 0 y none t (λ_ _ h=>by cases h)
       rw[g] at j;obtain⟨c,k,n⟩:=j;exact g2 (g2 ⟨c,dk _ k,n⟩)
     . exact g3 ⟨x,v,z⟩
   . exact g2 (g3 l)
   . obtain⟨x,u,z⟩:=p;exact g2 (g2 ⟨x,d9 _ u,z⟩)
def kt (z:Y Nat):Nat->Y (Y aF)->Y (Y aF)->Y (Y aF)
 | _,done,[]=>done
 | 0,done,be=>be++done
 | k + 1,done,be=>let r:=r9 z be done [];kt z k r.1 (n8 r.2)
lemma oI {x:Y Nat}(M:aG x):∀(k:Nat) (done be:Y (Y aF)),((∃b∈done,qY M b)\/(∃b∈be,qY M b))->∃c∈kt x k done be,qY M c
 | _,done,[],h=>by unfold kt;exact h.elim id (λ⟨_,hb,_⟩=>by cases hb)
 | 0,done,a :: as,h=>by unfold kt;rcases h with⟨c,y,z⟩|⟨c,y,z⟩;{exact⟨c,d9 _ y,z⟩};{exact⟨c,dk _ y,z⟩}
 | k + 1,done,a :: as,h=>by unfold kt;dsimp only;have w:=mT M (a::as) done [] (h.elim (λv=>g2 (g3 v)) g3);apply oI M k;rcases w with v|⟨c,y,z⟩;{exact g3 v};{exact g2 ⟨c,mX y,z⟩}
def pf:Y (Y aF)->Nat
 | []=>0
 | q :: z=>let m:=pf z;if Nat.blt m q.length then q.length else m
lemma ww:∀(w:Y (Y aF)) (q:Y aF),q∈w->q.length≤pf w
 | [],_,h=>by cases h
 | a :: as,q,h=>by
  unfold pf;dsimp only;rcases f7.mp h with rfl|z
  . cases y:Nat.blt (pf as) q.length<;>simp only[fY,dD,fX]
    . have x:=dS.mp y
      have:¬pf as<q.length:=λu=>x (fS.mpr u)
      omega
    . exact fN _
  . have v:=ww as q z;cases y:Nat.blt (pf as) a.length<;>simp only[fY,dD,fX];{exact v};{have:=fS.mp y;omega}
def wp (c:aF):aF:=let d:=lQ c;match mC c d with|true=>c|false=>d
def i1 (c:aF)(z:Y aF):Y aF:=ad.insert (wp c) z
lemma qK (a:aF):∀(z:Y aF),(ad.insert a z).length=z.length+1
 | []=>rfl
 | y :: x=>by unfold ad.insert;cases mC a y<;>simp[qK]
lemma ql {x:Y Nat}{M:aG x}{w:aF}{z:Y aF}(v:qW w/\∃code:Nat×Bool,aH M w code.1 code.2)(s:qY M z):qY M (i1 w z):=by intro c u;unfold i1 at u;rcases uB u with rfl|y;{unfold wp;dsimp only;cases mC w (lQ w);{obtain⟨t,⟨g,o⟩,r⟩:=v;exact⟨⟨t.2,t.1⟩,⟨g, !o⟩,paintedFlip r⟩};{exact v}};{exact s c y}
def jz (a:aF):Y aF->Y aF->Y (Y aF)->Y (Y aF)
 | [],_,y=>y
 | b :: u,z,y=>let x:=match ad.jq a b with | none=>y | some w=>i1 w (z++u)::y;let v:=match ad.jq a (lQ b) with | none=>x | some w=>i1 w (z++u)::x;jz a u (z++[b]) v
lemma ji (a:aF):∀u z y x,x∈y->x∈jz a u z y
 | [],_,_,_,v=>v
 | b :: u,z,y,x,v=>by unfold jz;dsimp only;apply ji;have t:x∈(match ad.jq a b with|none=>y|some w=>i1 w (z++u)::y):=(by cases ad.jq a b;{exact v};{exact di _ v});cases ad.jq a (lQ b);{exact t};{exact di _ t}
lemma mJ (a b:aF):∀left right z y w,ad.jq a b=some w->i1 w ((z++left)++right)∈jz a (left++b::right) z y
 | [],right,z,y,w,x=>by simp only[eV,eT,jz,x];apply ji;cases ad.jq a (lQ b);{exact dE};{exact di _ dE}
 | c :: v,right,z,y,w,x=>by simp only[ei,jz];simpa[dV] using mJ a b v right (z++[c]) _ w x
lemma mH (a b:aF):∀left right z y w,ad.jq a (lQ b)=some w->i1 w ((z++left)++right)∈jz a (left++b::right) z y
 | [],right,z,y,w,x=>by simp only[eV,eT,jz,x];apply ji;exact dE
 | c :: v,right,z,y,w,x=>by simp only[ei,jz];simpa[dV] using mH a b v right (z++[c]) _ w x
def sG:Y aF->Y aF->Y (Y aF)->Y (Y aF)
 | [],_,y=>y
 | a :: as,z,y=>sG as (z++[a]) (jz a as z y)
lemma pd:∀xs z x y,y∈x->y∈sG xs z x
 | [],_,_,_,w=>w
 | a :: as,z,x,y,w=>pd as (z++[a]) _ y (ji a as z x y w)
lemma lI (a b:aF):∀p1 v x z y w,(ad.jq a b=some w\/ad.jq a (lQ b)=some w)->i1 w ((z++p1)++v++x)∈sG (p1++a::(v++b::x)) z y
 | [],v,x,z,y,w,u=>by simp only[eV,eT,sG];apply pd;rcases u with s|t;{simpa[dV] using mJ a b v x z y w s};{simpa[dV] using mH a b v x z y w t}
 | c :: r,v,x,z,y,w,u=>by simp only[ei,sG];simpa[dV] using lI a b r v x (z++[c]) _ w u
def zj (z:Y aF):Y (Y aF):=sG z [] []
lemma rH {z0:Y Nat}{M:aG z0}{y:Y aF}(gO:qY M y):ky M y\/∃child∈zj y,child.length<y.length/\qY M child:=by
 classical
 let z (c:aF):Nat×Bool:=if hc:c∈y then (gO c hc).2.choose else (0,false);have v (c:aF) (g:c∈y):aH M c (z c).1 (z c).2:=by simpa[z,g] using (gO c g).2.choose_spec
 by_cases i:(y.map (λc=>(z c).1)).Nodup
 . exact g3 ⟨z,i,λc m=>⟨(gO c m).1,v c m⟩⟩
 right;obtain⟨q,p,t,a,b,x,o⟩:=collision _ _ i;let u:=q++p++t;have ha:a∈y:=(by rw[x];simp);have d:b∈y:=(by rw[x];simp);have s:qY M u:=λc hc=>gO c (by rw[x];simp[u] at hc ⊢;tauto);have n:(q++p++t).length+1<y.length:=by rw[x];simp;omega
 by_cases f:(z a).2=(z b).2;{have pb:aH M b (z a).1 (z a).2:=o.symm▸f.symm▸v b d;obtain⟨w,k,j,l⟩:=paintedMerge (v a ha) pb (gO a ha).1 (gO b d).1;refine⟨i1 w u,?_,?_,ql ⟨j,(z a),l⟩ s⟩;{unfold zj;rw[x];have h:=lI a b q p t [] [] w (g3 (by rw[ad.sj];exact k));simpa[u,dV] using h};{unfold i1;rw[qK];exact n}};{have r:(!(z b).2)=(z a).2:=(by cases zz:(z a).2<;>cases zs:(z b).2<;>simp_all);have pb:aH M (lQ b) (z a).1 (z a).2:=o.symm▸r▸paintedFlip (v b d);have e:qW (lQ b):=⟨(gO b d).1.2,(gO b d).1.1⟩;obtain⟨w,k,j,l⟩:=paintedMerge (v a ha) pb (gO a ha).1 e;refine⟨i1 w u,?_,?_,ql ⟨j,(z a),l⟩ s⟩;{unfold zj;rw[x];have h:=lI a b q p t [] [] w (g2 (by rw[ad.sj];exact k));simpa[u,dV] using h};{unfold i1;rw[qK];exact n}}
def lY:Nat->Y (Y aF)->Y (Y aF)->Y (Y aF)
 | _,z,[]=>z
 | 0,z,y=>y++z
 | k + 1,z,y=>lY k (y++z) (n8 (y.flatMap zj))
lemma pC:∀(k:Nat) (z w:Y (Y aF)) {x:Y aF},x∈z->x∈lY k z w
 | 0,_,[],_,y=>y
 | _ + 1,_,[],_,y=>y
 | 0,_,_ :: _,_,y=>d9 _ y
 | k + 1,z,a :: as,_,y=>pC k ((a::as)++z) _ (d9 _ y)
lemma nI {o:Y Nat}(M:aG o):∀(k:Nat) (z u:Y (Y aF)) (q:Y aF),q∈u->qY M q->q.length≤k->∃r∈lY k z u,ky M r
 | _,_,[],_,w,_,_=>by cases w
 | 0,z,a :: as,q,w,_,v=>by have n:q=[]:=List.length_eq_zero_iff.mp (by omega);subst n;exact⟨[],dk _ w,λ_=>(0,false),by simp,by simp⟩
 | k + 1,z,a :: as,q,w,s,v=>by
  unfold lY;rcases rH s with y|⟨x,t,m,p⟩;{exact⟨q,pC k ((a::as)++z) _ (dk _ w),y⟩}
  . exact nI M k ((a::as)++z) _ x
     (mX (ef.mpr ⟨q,w,t⟩)) p (by omega)
def nV (z:Y Nat)(b:Y aF):Y (Y aF):=let y:=kt z b.length [] [yF b];n8 (lY (pf y) [] y)
lemma nU {y:Y Nat}(M:aG y){b:Y aF}(p:qY M b):∃q∈nV y b,ky M q:=by
 obtain⟨x,first,gO⟩:=oI M b.length [] [yF b]
  (g2 ⟨yF b,dE,iK p⟩)
 obtain⟨q,last,z⟩:=nI M (pf (kt y b.length [] [yF b])) [] _ x first gO (ww _ _ first);exact⟨q,mX last,z⟩
open Finset
lemma tG {v k:Nat}{p:Y aI}{y:Y Nat}(s:fq (λc x=>x<4/\hH c v x=true) p y)(z:gL y≤k):y∈gW v p k:=by
 induction s generalizing k with
 |nil=>simp[gW]
 | @cons c x m y q r o=>simp only[gL] at z;have t:x=0\/k>0:=(by by_cases n:x=0<;>simp_all;omega);have w:gL y≤(if x==0 then k else k-1):=(by by_cases n:x=0<;>simp_all;omega);apply ef.mpr;refine⟨x,f1.mpr q.1,?_⟩;have u:(hH c v x&&(x==0||decide (k>0)))=true:=(by simpa[q.2] using t);simp only[u,fY];exact fp.mpr ⟨y,o w,rfl⟩
lemma sF {v:Y aI}{z:Y (Nat×Nat)}{w:Y (Y Nat)}(y:fq (λx c=>c∈gW x.1 v x.2) z w):w∈rS v z:=by
 induction y with
 |nil=>simp[rS]
 |cons u _ t=>exact ef.mpr ⟨_,u,fp.mpr ⟨_,t,rfl⟩⟩
lemma tF {caps arcs seed slack extra cs}(x:extra≤slack)(vU:fq (λy c=>c∈gW y.1 (seed++f2 extra aI.empty) y.2) caps cs)(z:ve arcs cs=true)(j0:D6 (seed.length+extra) cs=true):cs∈sE caps arcs seed slack:=by apply ef.mpr;refine⟨extra,f1.mpr (by omega),eO.mpr ⟨sF vU,?_⟩⟩;simpa[z] using j0
open Target
open ag
lemma tu (x:aS)(z:Y aS):(AV x z).Perm (x::z):=by
 induction z with
 |nil=>exact .refl _
 |cons y v w=>unfold AV;split;{exact .refl _};{exact (List.Perm.cons y w).trans (List.Perm.swap _ _ _)}
lemma rd (y:Y aS):(vC y).Perm y:=by
 induction y with
 |nil=>exact .refl _
 |cons x z w=>exact (tu x (vC z)).trans (List.Perm.cons x w)
open Finset
lemma rt:∀(r w a:Nat),a≤w->a|||w=w->a∈zr r w
 | 0,w,a,v,y=>by unfold zr;exact eO.mpr ⟨f1.mpr (Nat.lt_succ_of_le v),fR.mpr y⟩
 | _ + 1,0,a,v,_=>by have s:a=0:=(by omega);subst s;simp[zr]
 | k + 1,w + 1,a,v,y=>by
  have t:(a/2)|||((w+1)/2)=(w+1)/2:=(by apply dg;intro i;have u:=fZ (λx=>x.testBit (i+1)) y;rw[f0,ew,ew] at u;rw[f0];exact u);have z:a/2∈zr k ((w+1)/2):=rt k ((w+1)/2) (a/2) (by omega) t;rw[xP];dsimp only;rcases (show a % 2=0\/a % 2=1 by omega) with n|o
  . have s:a=2*(a/2):=(by omega);rw[s]
    cases p:(w+1).testBit 0 with
    |true=>simp only[fY,eQ,fp];exact g3 ⟨a/2,z,rfl⟩
    | false => simp only[dD,fX,fp];exact⟨a/2,z,rfl⟩
  . have q:a.testBit 0=true:=(by simp[Nat.testBit_zero,o]);have p:(w+1).testBit 0=true:=(by have u:=fZ (λx=>x.testBit 0) y;rw[f0,q,fA] at u;exact u.symm);have s:a=2*(a/2)+1:=(by omega);rw[s];simp only[p,fY,eQ,fp];exact g2 ⟨a/2,z,rfl⟩
lemma find?_pred {α:Type}{p:α->Bool}:∀{w:Y α} {x:α},w.find? p=some x->p x=true
 | [],_,h=>by cases h
 | y::v,x,h=>by
  simp only[List.find?] at h
  cases z:p y with
  |true=>simp[z] at h;subst h;exact z
  |false=>simp[z] at h;exact find?_pred h
lemma nD (n:Nat)(o:Y Nat)(U:O Nat)(s:Nat)(z0:U.card≤s)(zz:∀w∈U,∃a∈(gN n++o).toFinset∪U,∃b∈(gN n++o).toFinset∪U,a<w/\b<w/\a|||b=w):∀e v,v.Nodup->v.toFinset⊆U->vV n (1<<<n) o s e v=true:=by
 intro e
 induction e with
 |zero=>intro v nd k;apply fV.mpr;rw[<- cU nd];exact (gn k).trans z0
 |succ e ih=>
  intro v nd k;unfold vV;apply dh.mpr;constructor;{apply fV.mpr;rw[<- cU nd];exact (gn k).trans z0}
  . dsimp only
    have m:∀x,(gI (1<<<n) x||jw x o)=false->x∉(gN n++o).toFinset:=by intro x hf hx;have ⟨hp,hme⟩:=dq.mp hf;rw[dT,kE,eQ] at hx;rcases hx with hs|he;{have h1:=(jx n x).mpr (g2 hs);rw[h1] at hp;cases hp};{have h1:=(lJ x o).mpr he;rw[h1] at hme;cases hme}
    cases xp:beq v.length s with
    |true=>
     simp only[fY,e8];intro w hw;have wa:v.length=s:=fR.mp xp;have xx:U.card≤v.toFinset.card:=(by rw[cU nd,wa];exact z0);have x0:v.toFinset=U:=cS k xx;obtain⟨a,ma,b,mb,la,lb,val⟩:=zz w (k (dT.mpr hw));have yz:a≠b:=(by intro h;subst h;rw[fO] at val;omega);have p:0<a:=by by_contra h;have h0:a=0:=(by omega);rw[h0,fP] at val;omega
     have q:0<b:=by
      by_contra h;have h0:b=0:=by omega
      have hz:a|||0=a:=dg λi=>by simp
      rw[h0,hz] at val;omega
     have ys:a∈gN n++(o++v):=(by rw[<- x0] at ma;rw[<- dV,eQ];rcases eE.mp ma with h1|h2;{exact g3 (dT.mp h1)};{exact g2 (dT.mp h2)});have yp:b∈gN n++(o++v):=(by rw[<- x0] at mb;rw[<- dV,eQ];rcases eE.mp mb with h1|h2;{exact g3 (dT.mp h1)};{exact g2 (dT.mp h2)});exact s5 ys yp yz p la q lb val
    |false=>
     simp only[dD,fX]
     cases eq:gZ (1<<<n) (o++v) v none with
     |none=>rfl
     |some w=>
      have hw:w∈v:=(hJ (1<<<n) (o++v) v none w eq).resolve_left (λ⟨_,he⟩=>by cases he)
      obtain⟨a,ma,b,mb,la,lb,val⟩:=zz w (k (dT.mpr hw));have yz:a≠b:=(by intro h;subst h;rw[fO] at val;omega);have p:0<a:=by by_contra h;have h0:a=0:=(by omega);rw[h0,fP] at val;omega
      have q:0<b:=by
       by_contra h;have h0:b=0:=by omega
       have hz:a|||0=a:=dg λi=>by simp
       rw[h0,hz] at val;omega
      have l:b|||a=w:=(by rw[<- val];exact dg λi=>by simp[Nat.testBit_or,fG]);have aw:a|||w=w:=(by rw[<- val,<- fx,fO]);have bw:b|||w=w:=(by rw[<- val,Nat.or_left_comm b a b,fO]);have sa:a∈F9 w:=eO.mpr ⟨rt 11 w a (by omega) aw,dh.mpr ⟨fS.mpr p,fS.mpr la⟩⟩;have sb:b∈F9 w:=eO.mpr ⟨rt 11 w b (by omega) bw,dh.mpr ⟨fS.mpr q,fS.mpr lb⟩⟩
      have r:∀x y,(kc (1<<<n) o v x y).Nodup:=(by intro x y;unfold kc;dsimp only;have wb:(if gI (1<<<n) y||jw y o||jw y v then v else y::v).Nodup:=(by cases hy:(gI (1<<<n) y||jw y o||jw y v);{simp only[dD,fX,eW];have y0:jw y v=false:=(dq.mp hy).2;exact⟨(λh=>by rw[(lJ y v).mpr h] at y0;cases y0),nd⟩};{simp only[fY];exact nd});cases hx:(gI (1<<<n) x||jw x o||jw x (if gI (1<<<n) y||jw y o||jw y v then v else y::v));{simp only[dD,fX,eW];have y0:=(dq.mp hx).2;exact⟨(λh=>by rw[(lJ x _).mpr h] at y0;cases y0),wb⟩};{simp only[fY];exact wb});have t:∀x y,x∈(gN n++o).toFinset∪U->y∈(gN n++o).toFinset∪U->(kc (1<<<n) o v x y).toFinset⊆U:=(by intro x y hx hy z hz;have zs:z∈kc (1<<<n) o v x y:=dT.mp hz;unfold kc at zs;dsimp only at zs;have f:∀u,u∈(if gI (1<<<n) y||jw y o||jw y v then v else y::v)->u∈U:=(by intro u hu;cases xs:(gI (1<<<n) y||jw y o||jw y v);{simp only[xs,dD,fX,f7] at hu;rcases hu with rfl|hk;{exact (eE.mp hy).resolve_left (m u (dq.mp xs).1)};{exact k (dT.mpr hk)}};{simp only[xs,fY] at hu;exact k (dT.mpr hu)});cases xv:(gI (1<<<n) x||jw x o||jw x (if gI (1<<<n) y||jw y o||jw y v then v else y::v));{simp only[xv,dD,fX,f7] at zs;rcases zs with rfl|hk;{exact (eE.mp hx).resolve_left (m z (dq.mp xv).1)};{exact f z hk}};{simp only[xv,fY] at zs;exact f z zs})
      have y2:b&&&a∈zr 11 a:=rt 11 a (b&&&a) Nat.and_le_right (rQ b a);have yb:a&&&b∈zr 11 b:=rt 11 b (a&&&b) Nat.and_le_right (rQ a b)
      cases w2:beq (v.length+1) s with
      |true=>
       simp only[fY,eN];have wv:v.length+1=s:=fR.mp w2
       have wl:a∈gN n++(o++v)\/b∈gN n++(o++v):=by
        by_cases c:a∈gN n++(o++v)
        . exact g3 c
        by_cases d:b∈gN n++(o++v)
        . exact g2 d
        exfalso;have vh:a∈U:=(eE.mp ma).resolve_left (λhs=>c (by rw[<- dV];exact dk _ (dT.mp hs)));have va:b∈U:=(eE.mp mb).resolve_left (λhs=>d (by rw[<- dV];exact dk _ (dT.mp hs)));have vm:a∉v.toFinset:=λhk=>c (by rw[<- dV];exact d9 _ (dT.mp hk));have vd:b∉v.toFinset:=λhk=>d (by rw[<- dV];exact d9 _ (dT.mp hk));have wo:a∉insert b v.toFinset:=(by intro hm;rcases dY.mp hm with rfl|hk;{exact yz rfl};{exact vm hk});have v0:=gn (insert_subset vh (insert_subset va k));rw[gq wo,gq vd,cU nd] at v0;omega
       have g:∀{x y:Nat},x∈gN n->y∈(gN n++o).toFinset∪U->x∈(gN n++o).toFinset∪U->0<y->y<w->x<w->x|||y=w->
        nh n w (λa=>
         let b:=w^^^a
         Nat.blt 0 b&&Nat.blt b w&&vV n (1<<<n) o s e (kc (1<<<n) o v a b)) n=true:=by
        intro x y x2 wf w1 wj wr ws yy;rw[kE] at x2;unfold iP at x2;obtain⟨i,hi,rfl⟩:=fp.mp x2;rw[f1] at hi;have vr:2^i=1<<< i:=(by rw[eo,fK]);rw[vr] at yy ws w1;have wi:w.testBit i=true:=by rw[<- yy,f0,df];simp
        have wg:w^^^(1<<< i)=y\/y.testBit i=true:=(by cases x1:y.testBit i;{left;apply dg;intro j;rw[<- yy,eS,f0];by_cases y1:i=j;{subst y1;rw[x1,fj,Bool.xor_self]};{rw[hI y1,fc,Bool.xor_false]}};{exact g2 rfl});rcases wg with xy|x1
        . refine qi n i hi wi ?_;dsimp only;rw[xy]
          exact dh.mpr ⟨dh.mpr ⟨fS.mpr wj,fS.mpr wr⟩,
           ih _ (r (1<<< i) y) (t (1<<< i) y w1 wf)⟩
        . exfalso
          have:y=w:=by rw[<- yy];apply dg;intro j;rw[f0];by_cases y1:i=j;{subst y1;simp[x1]};{rw[hI y1,fc]}
          omega
       rcases wl with ys|yp
       . rcases eQ.mp ys with vi|vk;{exact g3 (g vi mb ma q lb la val)}
         . right;refine ed.mpr ⟨a,vk,dh.mpr
            ⟨dh.mpr ⟨dh.mpr ⟨fS.mpr p,fS.mpr la⟩,fR.mpr aw⟩,
             ed.mpr ⟨b&&&a,y2,?_⟩⟩⟩
           rw[show lor (Nat.xor w a) (b&&&a)=b from mP val]
           exact dh.mpr ⟨dh.mpr ⟨fS.mpr q,fS.mpr lb⟩,
            ih _ (r a b) (t a b ma mb)⟩
       . rcases eQ.mp yp with vb|vc;{exact g3 (g vb ma mb p la lb l)}
         . right;refine ed.mpr ⟨b,vc,dh.mpr
            ⟨dh.mpr ⟨dh.mpr ⟨fS.mpr q,fS.mpr lb⟩,fR.mpr bw⟩,
             ed.mpr ⟨a&&&b,yb,?_⟩⟩⟩
           rw[show lor (Nat.xor w b) (a&&&b)=a from mP l]
           exact dh.mpr ⟨dh.mpr ⟨fS.mpr p,fS.mpr la⟩,
            ih _ (r b a) (t b a mb ma)⟩
      |false=>
       simp only[dD,fX];rcases dO yz with vg|v1
       . refine ed.mpr ⟨a,sa,ed.mpr ⟨b&&&a,y2,?_⟩⟩;rw[show lor (Nat.xor w a) (b&&&a)=b from mP val]
         exact dh.mpr ⟨dh.mpr ⟨fS.mpr vg,fS.mpr lb⟩,
          ih _ (r a b) (t a b ma mb)⟩
       . refine ed.mpr ⟨b,sb,ed.mpr ⟨a&&&b,yb,?_⟩⟩;rw[show lor (Nat.xor w b) (a&&&b)=a from mP l]
         exact dh.mpr ⟨dh.mpr ⟨fS.mpr v1,fS.mpr la⟩,
          ih _ (r b a) (t b a mb ma)⟩
open a8 ao
variable {N:Nat} {D:au N} (S:D.aA)
def vj (x g:Fin N):Prop:=D.bX g=false/\∃p∈D.b8 g,D.bT {x} p=true
lemma ri {x g:Fin N}(w:vj (D:=D) x g):g∉D.bS:=by intro y;obtain⟨_,p,z,_⟩:=w;simp[D.bZ g y] at z
lemma zW (T:O (Fin N)){v:Nat}(bG:S.bU≤T.card+v)(q:∀t∈T,2≤D.bf t){x:Fin N}(n:x∈D.bS)(y:O (Fin N))(m:∀g∈y,vj (D:=D) x g) : y.card≤1+(S.be x ∩ T).card+v:=by
 classical
 let A:=S.be x;let J:=y ∩ A;let L:=gP D.b8 A;have r (g:Fin N) (f:g∈J) : g∈(S.be x).erase x/\2≤(D.b8 g ∩ S.be x).card:=(by obtain⟨i,w⟩:=gg.mp f;have h:=m g i;have z:=ri h;have j:g≠x:=λc=>z (c▸n);have o:=S.m5.mp w;rw[D.cl _ _ z] at o;have all:D.b8 g⊆S.be x:=(by simp[h.1] at o;intro p mp;exact S.m5.mpr (o p mp));exact⟨gl.mpr ⟨j,w⟩,by rw[Finset.inter_eq_left.mpr all,D.cz _ z]⟩);have s:=su S T bG q n J r;have u:y \ A⊆L:=(by intro g i;obtain⟨e,k⟩:=gk.mp i;obtain⟨_,p,mp,o⟩:=m g e;simpa[L,gP] using (show g∉A/\∃p∈A,p∈D.b8 g from ⟨k,p,S.m5.mpr o,mp⟩));have d:=gn u;have l:=Finset.card_sdiff_add_card_inter y A;change L.card+(y ∩ A).card≤_ at s;omega
lemma xJ {x g w:Fin N}(v:x∈D.bS)(z:D.qZ x w)(u:vj (D:=D) x g):g=w:=by obtain⟨s,p,mp,r⟩:=u;have y:=(D.Da v z p).mp r;rcases D.B9 (D.xj x) p y with last|⟨q,t⟩;{rw[last] at mp;exact D.r6 z.1 mp};{have o:=D.r6 t.1 mp;rw[o,t.2] at s;contradiction}
lemma uR {x w:Fin N}(u:x∈D.bS)(z:D.qZ x w)(t:O (Fin N))(h:∀g∈t,vj (D:=D) x g):t.card≤1:=by have y:t⊆{w}:=(by intro g v;simpa using xJ u z (h g v));simpa using Finset.card_le_card y
end Target.a7
namespace Target.a7
open G4
open a8 Finset ao
variable {N:Nat} {D:au N} (S:D.aA)
def q6 (x y:Fin N):Prop:=D.bT {x} (D.bH y)=true
lemma yB {x:Fin N}(t:x∈D.bS)(w:Fin N)(o:w∈S.be x):D.bY x w\/D.bH x≤w:=by
 induction w using (measure (λy:Fin N=>y.val)).wf.induction with
 | h w n=>
  by_cases q:w=x
  . exact g3 (q▸.refl)
  obtain⟨p,u⟩:=S.iR t w o q;obtain⟨mp,s⟩:=gg.mp u;rcases n p (D.earlier mp) s with z|le;{rcases D.B9 (D.xj x) p z with v|⟨g,r⟩;{exact g2 (v▸(D.earlier mp).le)};{exact g3 (z.tail ((D.r6 r.1 mp)▸r))}};{exact g2 (le.trans (D.earlier mp).le)}
include S in
lemma wN {x y:Fin N}(w:x∈D.bS)(v:q6 (D:=D) x y):D.bH x≤D.bH y:=by rcases yB S w _ (S.m5.mpr v) with z|u;{exact le_of_eq (D.jW z (D.xj y).1)};{exact u}
lemma wM {x y z:Fin N}(t:q6 (D:=D) x y)(r:q6 (D:=D) y z) : q6 (D:=D) x z:=by
 by_cases w:D.bY y (D.bH z);{have s:=D.jW w (D.xj z).1;simpa[q6,<-s] using t}
 . have p:({x}:O (Fin N))⊆{x,y}:=(by simp);have q:({y}:O (Fin N))⊆{x,y}:=(by simp);have u:D.bT {x,y} (D.bH y)=D.bT {x} (D.bH y):=(D.zn p _ t).trans t.symm
   have s:=D.lA (P:={x,y}) (Q:={x}) (D.xj y)
    (λv _ ne=>by simp[ne]) u w
   exact s.symm.trans (D.zn q _ r)
end Target.a7
namespace Target.a7
open G4
open a8 Finset ad Target
lemma B3 {n g z u v w}:(v,w)∈jR n g z u<->v<n/\w<n/\v≠w/\u.testBit v=false/\i5 n g z u v w=true:=by
 simp only[jR,ef,dI,f1];constructor
 . rintro⟨a,s,b,t,x⟩;split at x
   next hit=>
    obtain⟨rfl,rfl⟩:a=v/\b=w:=by simpa using x
    have y:=hit;simp only[e9,bne_iff_ne,dX] at y;exact⟨s,t,y.1.1,y.1.2,y.2⟩
   next=>contradiction
 . rintro⟨s,t,q,r,uM⟩;exact⟨v,s,w,t,by simp[q,r,uM]⟩
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
abbrev w8 (a:K.bJ):=S.h8 (K.bo.bj a)
abbrev kL (a b:K.bJ):=q6 (D:=D) (K.bo.bj a) (K.bo.bj b)
lemma iF {v:K.bJ}:K.bo.bi.testBit v.val=false<->w8 K v:=by
 classical
 have z:=K.bo.Ag v;cases h:K.bo.bi.testBit v.val<;>simp_all [w8]
lemma uM {a b:K.bJ}(y:w8 K b)(p:kL K a b):i5 (bI K.bq).length (kW K.bq true) (kW K.bq false) K.bo.bi a.val b.val=true:=by have o:(!K.bo.bi.testBit b.val)=true:=(by simp[(iF K).mpr y]);apply dh.mpr ⟨o,e8.mpr ?_⟩;intro j q;let t:K.bJ:=⟨j,f1.mp q⟩;by_cases s:nY (kW K.bq true) b.val j=true;{have x:=(K.bo.yV b t).mp (K.D8 (w:=t) s);have u:K.bo.nK a t:=S.vD (K.bo.cWrR b) p _ x;have n:a.val≠j:=(by intro h;have m:a=t:=g1 h;exact S.lE (K.bo.cWrR a) (m▸u));have r:nY (kW K.bq false) a.val j=false:=(by apply dS.mpr;intro z;have h:=K.D8 (gH:=false) (v:=a) (w:=t) z;rw[(K.bo.yV a t).mpr u] at h;contradiction);simp[s,kr,n,r]};{simp[s]}
def gQ:aQ:=by
 classical
 let n:=(bI K.bq).length
 exact (jR n (kW K.bq true) (kW K.bq false) K.bo.bi).filter λ(v,w)=>
  if vi:v<n then if wi:w<n then decide (kL K ⟨v,vi⟩ ⟨w,wi⟩) else false else false
lemma iz {a b:K.bJ}:(a.val,b.val)∈gQ K<->a≠b/\w8 K a/\w8 K b/\kL K a b:=by
 classical
 simp only[gQ,eO,B3,fE a.isLt,fE b.isLt,dU];have q:=K.bo.Ag a;have r:=K.bo.Ag b;constructor;{rintro⟨⟨_,_,x,v,u⟩,be⟩;have z:=(dh.mp u).1;exact⟨λw=>x (fZ Fin.val w),(iF K).mp v,(iF K).mp (by simpa using z),be⟩};{rintro⟨x,s,t,y⟩;exact⟨⟨a.isLt,b.isLt,λw=>x (g1 w),(iF K).mpr s,uM K t y⟩,y⟩}
lemma jB {v w:Nat}(h:(v,w)∈gQ K):v<(bI K.bq).length/\w<(bI K.bq).length:=by obtain⟨y,_⟩:=eO.mp h;have z:=B3.mp y;exact⟨z.1,z.2.1⟩
lemma EL:gQ K∈us K.bq K.bo.bi:=by
 classical
 apply eO.mpr;constructor;{exact List.mem_sublists.mpr (dA ..)}
 . apply e8.mpr;rintro⟨v,w⟩ edge;obtain⟨i,j⟩:=jB K edge;let a:K.bJ:=⟨v,i⟩;let b:K.bJ:=⟨w,j⟩;obtain⟨n,f,d,p⟩:=(iz K (a:=a) (b:=b)).mp edge
   have r {x y:K.bJ}(h:kL K x y)(s:x≠y) : D.bH (K.bo.bj x)<D.bH (K.bo.bj y):=
    lt_of_le_of_ne (wN S (K.bo.cWrR x) h)
     (λl=>s (K.bo.cC l))
   apply dh.mpr;constructor;{simp only[dX,dS];intro m;obtain⟨_,_,_,q⟩:=(iz K (a:=b) (b:=a)).mp (d8.mp m);exact (not_lt_of_ge (r p n).le) (r q n.symm)}
   . apply e8.mpr;rintro⟨x,y⟩ elem;by_cases l:x=w;{subst x;obtain⟨_,k⟩:=jB K elem;let c:K.bJ:=⟨y,k⟩;obtain⟨s,_,g,u⟩:=(iz K (a:=b) (b:=c)).mp elem;have o:a≠c:=(by intro e;exact (ne_of_lt ((r p n).trans (r u s))) (fZ (λt:K.bJ=>D.bH (K.bo.bj t)) e));have z:=(iz K (a:=a) (b:=c)).mpr ⟨o,f,g,wM p u⟩;simpa using (d8.mpr z)};{simp[l]}
end Target.a7
namespace Target.a7
open G4
open a8 Finset ad Target
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
def mL:O K.bJ:=by classical exact univ.filter (w8 K)
def jN:O (Fin N):=(mL K).image (D.bH ∘ K.bo.bj)
lemma pJ {t:Fin N}(m:t∈jN K):2≤D.bf t:=by
 classical
 obtain⟨v,z,rfl⟩:=gf.mp m;exact (dZ.mp z).2
lemma lS (_bound:S.bU≤6):6≤(jN K).card+bQ (bI K.bq).length K.bo.bi:=by
 classical
 let n:=(bI K.bq).length;let p (i:Nat):= !K.bo.bi.testBit i;let y:=(List.range n).filter p;have v:y.toFinset=(mL K).image Fin.val:=(by ext i;constructor;{intro h;have w:=eO.mp (dT.mp h:i∈y);let q:K.bJ:=⟨i,f1.mp w.1⟩;apply gf.mpr;refine⟨q,dZ.mpr ⟨gm _,(iF K).mp ?_⟩,rfl⟩;simpa[p,q] using w.2};{intro h;obtain⟨q,m,rfl⟩:=gf.mp h;apply dT.mpr;apply eO.mpr;exact⟨f1.mpr q.isLt,by simp[p,(iF K).mpr (mem_filter.mp m).2]⟩});have x:y.Nodup:=(ez (n:=n)).filter _;have z:6≤ iM n K.bo.bi+bQ n K.bo.bi:=(by unfold bQ;omega);change 6≤(List.range n).countP p+bQ (bI K.bq).length K.bo.bi at z;rw[cT] at z;change 6≤y.length+bQ (bI K.bq).length K.bo.bi at z;rw[<-cU x,v,gp _ e4] at z;simpa only [jN,gp _ K.bo.cC] using z
lemma qH:∀r:Fin 5,∃c:Fin 6,qX r.val c.val=true:=by decide +kernel
lemma qI:∀c:Fin 6,∃r:Fin 5,qX r.val c.val=true:=by decide +kernel
lemma vT {N:Nat}{D:au N}{S:D.aA}(K:aD S)(a:K.bJ):∃b:K.bJ,K.bo.nK a b:=by let v:=K.j7 a;have x:K.qm v=a:=K.kd a;by_cases y:v.val<5;{let r:Fin 5:=⟨v.val,y⟩;have w:v=fJ 6 r:=g1 rfl;obtain⟨c,z⟩:=qH r;refine⟨K.qm (fU 5 c),?_⟩;rw[<- x,w];exact (K.hX _ _).mpr ((K.bM r c).mpr z)};{let c:Fin 6:=⟨v.val-5,by have:=v.isLt;omega⟩;have u:v=fU 5 c:=(by apply g1;simp[c];omega);obtain⟨r,z⟩:=qI c;refine⟨K.qm (fJ 6 r),?_⟩;rw[<- x,u];exact (K.hX _ _).mpr (S.gX ((K.bM r c).mpr z))}
lemma t5 (_cap:S.bU≤6)(a:K.bJ):∃b:K.bJ,K.bo.nK a b:=vT K a
lemma sT (t:S.bU≤6)(a:K.bJ)(z:O (Fin N))(r:∀g∈z,vj (D:=D) (K.bo.bj a) g) : z.card≤hC (bI K.bq).length K.bo.bi (gQ K) a.val:=by
 classical
 by_cases o:w8 K a
 . let W:O K.bJ:=(mL K).filter λb=>kL K a b
   have s:S.be (K.bo.bj a) ∩ jN K=W.image (D.bH ∘ K.bo.bj):=by ext w;constructor;{intro m;obtain⟨v,mv,rfl⟩:=gf.mp (gg.mp m).2;exact gf.mpr ⟨v,dZ.mpr ⟨mv,S.m5.mp (gg.mp m).1⟩,rfl⟩};{intro m;obtain⟨v,hv,rfl⟩:=gf.mp m;obtain⟨f,c⟩:=dZ.mp hv;exact gg.mpr ⟨S.m5.mpr c,gf.mpr ⟨v,f,rfl⟩⟩}
   have x:=zW S (jN K) (t.trans (lS K t)) (λ_ h=>pJ K h)
    (K.bo.cWrR a) z r
   rw[s,gp _ K.bo.cC] at x;let l:=(gQ K).filter λd=>d.1==a.val;have n:(W.erase a).image (λb=>(a.val,b.val))⊆l.toFinset:=(by intro p h;obtain⟨b,hb,rfl⟩:=gf.mp h;obtain⟨ne,k⟩:=gl.mp hb;obtain⟨br,be⟩:=dZ.mp k;have n4:=(iz K (a:=a) (b:=b)).mpr ⟨ne.symm,o,(dZ.mp br).2,be⟩;exact dT.mpr (eO.mpr ⟨n4,by simp⟩));have u:dH (λb:K.bJ=>(a.val,b.val)):=λ_ _ h=>g1 (fZ Prod.snd h);have i:=(gn n).trans l.toFinset_card_le;rw[gp _ u] at i;have q:W.card≤(W.erase a).card+1:=(by by_cases ha:a∈W<;>simp[ha,Finset.card_erase_of_mem];omega);unfold hC;rw[(iF K).mpr o,cT];change z.card≤2+bQ (bI K.bq).length K.bo.bi+l.length;omega
 . have no:K.bo.bi.testBit a.val=true:=(K.bo.Ag a).mpr o;have y:=t5 K t a;obtain⟨b,j⟩:=y;obtain⟨e,ex⟩:=S.uH (K.bo.cWrR a) o (K.bo.cWrR b) j;have i:=uR (K.bo.cWrR a) ex z r;simp[hC,no];omega
end Target.a7
namespace Target.a7
open G4
open a8 Finset ad Target
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
def rK:=(List.range (bI K.bq).length).map (hC (bI K.bq).length K.bo.bi (gQ K))
lemma EE (a:K.bJ):(rK K).getD a.val 0=hC (bI K.bq).length K.bo.bi (gQ K) a.val:=by rw[dj _ _ (by simp[rK])];simp[rK]
def ip (z:S.bU≤6):aG (rK K) where
 side:=xF S K.bo.bj
 cH:=kY S K.bo.bj
 capacity:=kZ S K.bo.bj (rK K) (by
  intro v u x;rw[EE];apply sT K z v u;intro g y;obtain⟨p,h⟩:=x g y
  exact⟨h.1,p,h.2.1,h.2.2.1⟩)
end Target.a7
namespace Target.a7
open G4
open Target
open aj (hO j0 raw jv gC iO)
open a8
lemma iX (m:a9.aN)(b:Nat):aj.phys m b=rV m b:=by
 apply dg;intro i;apply eP.mpr;rw[rV,ad.ug]
 simp only[aj.phys,hO,aj.q2,
  e9,dU]
 by_cases z:i<30;{have y:i/6<5:=(by omega);simp[z,Nat.mod_eq_of_lt y]};{simp[z]}
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
lemma wh {g p:Fin N}(z:p∈D.b8 g)(y:D.bX g=false)(b:Nat)(x:∀q:K.bJ,b.testBit q.val=D.bT {K.bo.bj q} p):raw K p=rV K.bq b:=(aj.xV K z y b x).trans (iX _ _)
lemma p4 (f:Fin 5->Fin 6->Bool):hO f≠0<->∃r c,f r c=true:=by
 constructor
 . contrapose!
   intro none;have v:f=λ_ _=>false:=(by funext r c;simpa using none r c);rw[v];exact aj.oZ
 . rintro⟨r,c,y⟩ no
   let k:=6*r.val+c.val;have x:=fZ (λn:Nat=>n.testBit k) no;have z:k<30:=(by dsimp[k];omega);have w:(⟨k/6 % 5,fW _ (by decide)⟩:Fin 5)=r:=(by ext;dsimp[k];omega);have u:(⟨k % 6,fW _ (by decide)⟩:Fin 6)=c:=by ext;dsimp[k];omega
   simp only[hO,aj.q2,eg,z,
    decide_true,fg,w,u,y] at x
   contradiction
lemma oW {g p:Fin N}(z:p∈D.b8 g)(x:D.bX g=false):raw K p≠0<->∃q:K.bJ,D.bT {K.bo.bj q} p=true:=by rw[raw,p4];constructor;{rintro⟨r,c,y⟩;simp only[eN] at y;rcases y with a|b;{exact⟨_,(aj.iJ K z x (fJ 6 r)).symm.trans a⟩};{exact⟨_,(aj.iJ K z x (fU 5 c)).symm.trans b⟩}};{rintro⟨q,y⟩;let j:=K.j7 q;have val:D.bT {K.bV j} p=true:=y;by_cases w:j.val<5;{let r:=(⟨j.val,w⟩:Fin 5);have e:fJ 6 r=j:=g1 rfl;exact⟨r,0,dw.mpr (g3 (by simpa[aD.mn,e] using val))⟩};{let c:=(⟨j.val-5,by have:=j.isLt;omega⟩:Fin 6);have e:fU 5 c=j:=(by apply g1;simp[c];omega);refine⟨0,c,dw.mpr (g2 ?_)⟩;change D.bT {K.bV (fU 5 c)} p=true;rw[e];exact val}}
lemma D5 (g:Fin N):g∈aj.prds K<->∃q:K.bJ,vj (D:=D) (K.bo.bj q) g:=by simp only[aj.prds,dZ,Finset.mem_univ,true_and];constructor;{rintro⟨z,x,h⟩;have v:=iO K z;rcases h with h|h;{have y:(gC K g).1∈D.b8 g:=(by rw[v];simp);obtain⟨q,w⟩:=(oW K y x).mp h;exact⟨q,x,_,y,w⟩};{have y:(gC K g).2∈D.b8 g:=(by rw[v];simp);obtain⟨q,w⟩:=(oW K y x).mp h;exact⟨q,x,_,y,w⟩}};{rintro⟨q,h⟩;have z:=ri h;obtain⟨x,p,y,w⟩:=h;have u:=(oW K y x).mpr ⟨q,w⟩;refine⟨z,x,?_⟩;rw[iO K z] at y;simp only[dY,dp] at y;rcases y with rfl|rfl;{exact g3 u};{exact g2 u}}
end Target.a7
namespace Target.a7
open G4
open a8 Finset ad Target aj
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
def gG (g:Fin N)(o:Bool):Fin N:=let z:=gC K g;if w9 D g z.1=o then z.1 else z.2
lemma nJ {g:Fin N}(v:g∉D.bS)(o:Bool):gG K g o∈D.b8 g/\w9 D g (gG K g o)=o/\gG K g (!o)≠gG K g o/\D.b8 g={gG K g o,gG K g (!o)}:=by
 classical
 let a:=(gC K g).1;let b:=(gC K g).2;have z:D.b8 g={a,b}:=iO K v;have y:a≠b:=(by intro r;have w:=D.cz g v;simp[z,r] at w);have s:a∈D.b8 g:=(by rw[z];simp);have t:b∈D.b8 g:=(by rw[z];simp);have u:=jD (D:=D) s t y;change (if w9 D g a=o then a else b)∈D.b8 g/\_
 cases x:w9 D g a<;>cases o <;>
  simp[gG,<-show (gC K g).1=a from rfl,<-show (gC K g).2=b from rfl] at *
 all_goals simp_all [eK]
 all_goals exact λe=>y e.symm
lemma tK {g:Fin N}(y:g∉D.bS)(t:D.bX g=false)(v:K.bJ)(o:Bool):xF S K.bo.bj g.val v.val o=true<->D.bT {K.bo.bj v} (gG K g o)=true/\D.bT {K.bo.bj v} (gG K g (!o))=false:=by rw[rR];have ⟨pa,ca,ne,b8⟩:=nJ K y o;have ⟨pb,cb,_,_⟩:=nJ K y (!o);constructor;{rintro⟨p,h,w⟩;have z:=h.2.1;rw[b8,dY,dp] at z;have s:p=gG K g o:=z.resolve_right (by intro e;rw[e,cb] at w;cases o<;>contradiction);subst p;exact⟨h.2.2.1,h.2.2.2 _ pb ne⟩};{rintro⟨u,no⟩;refine⟨_,⟨t,pa,u,?_⟩,ca⟩;intro p z x;rw[b8,dY,dp] at z;exact (z.resolve_left x)▸no}
def jQ (a b:Bool):Nat:=(if a then 1 else 0)+(if b then 2 else 0)
def gH (g:Fin N×Bool)(v:K.bJ):Nat:=
 jQ (D.bT {K.bo.bj v} (gG K g.1 g.2))
  (D.bT {K.bo.bj v} (gG K g.1 (!g.2)))
lemma rx (g:Fin N×Bool)(v:K.bJ):(gH K g v).testBit 0=D.bT {K.bo.bj v} (gG K g.1 g.2)/\(gH K g v).testBit 1=D.bT {K.bo.bj v} (gG K g.1 (!g.2))/\gH K g v<4:=by
 unfold gH
 cases D.bT {K.bo.bj v} (gG K g.1 g.2) <;>
  cases D.bT {K.bo.bj v} (gG K g.1 (!g.2))<;>decide
lemma kn {g:Fin N}(z:g∉D.bS)(y:D.bX g=false)(v:K.bJ)(o:Bool):(xF S K.bo.bj g.val v.val o=true<->gH K (g,o) v=1)/\(xF S K.bo.bj g.val v.val (!o)=true<->gH K (g,o) v=2):=by
 rw[tK K z y v o,tK K z y v (!o)];simp only[fD,gH]
 cases D.bT {K.bo.bj v} (gG K g o) <;>
  cases D.bT {K.bo.bj v} (gG K g (!o))<;>decide
lemma qJ {g:Fin N×Bool}(z:g.1∉D.bS)(x:D.bX g.1=false)(v:K.bJ):gH K g v≠0<->vj (D:=D) (K.bo.bj v) g.1:=by obtain⟨t,_,_,y⟩:=nJ K z g.2;unfold vj gH;simp only[x,true_and,y,dY,dp];constructor;{intro h;by_cases l:D.bT {K.bo.bj v} (gG K g.1 g.2)=true;{exact⟨_,g3 rfl,l⟩};{refine⟨_,g2 rfl,?_⟩;cases r:D.bT {K.bo.bj v} (gG K g.1 (!g.2))<;>simp_all [jQ]}};{rintro⟨p,u,w⟩;rcases u with rfl|rfl<;>simp[jQ,w]}
lemma sw {b:Nat}{v:K.bJ}{g:Fin N}{p:Fin N}(q:p∈D.b8 g)(m:D.bX g=false)(u:∀a:K.bJ,b.testBit a.val=true->D.bT {K.bo.bj a} p=true)(s:(yU (bI K.bq).length (gQ K) b).testBit v.val=true):D.bT {K.bo.bj v} p=true:=by rcases dw.mp (by simpa only [yU,f0] using s) with o|t;{exact u v o};{obtain⟨_,x⟩:=ug.mp t;obtain⟨⟨i,j⟩,n4,n⟩:=ed.mp x;obtain⟨r,y⟩:=dh.mp n;have l:i=v.val:=fT.mp r;subst i;let w:K.bJ:=⟨j,(jB K n4).2⟩;have z:=((iz K (a:=v) (b:=w)).mp n4).2.2.2;exact ao.i4 z q m (u w y)}
lemma zB {g:Fin N}(z:g∉D.bS)(t:D.bX g=false){u:Bool}{x:S.bU≤6}{c:aF}(h:aH (ip K x) c g.val u)(v:K.bJ):hH (mS (bI K.bq).length (gQ K) c) v.val (gH K (g,u) v)=true:=by
 let n:=(bI K.bq).length;have o (w:K.bJ) (p:c.bt.testBit w.val=true):gH K (g,u) w=1:=(kn K z t w u).1.mp (h.left _ p);have q (w:K.bJ) (p:c.bu.testBit w.val=true):gH K (g,u) w=2:=(kn K z t w u).2.mp (h.right _ p);have left (p:(yU n (gQ K) c.bt).testBit v.val=true) : (gH K (g,u) v).testBit 0=true:=(by rw[(rx K (g,u) v).1];apply sw K (nJ K z u).1 t _ p;intro w s;rw[<-(rx K (g,u) w).1,o w s];decide);have right (p:(yU n (gQ K) c.bu).testBit v.val=true) : (gH K (g,u) v).testBit 1=true:=(by rw[(rx K (g,u) v).2.1];apply sw K (nJ K z (!u)).1 t _ p;intro w s;rw[<-(rx K (g,u) w).2.1,q w s];decide);have l (p:c.bA.testBit v.val=true):gH K (g,u) v≠1:=(by intro r;have y:=(kn K z t v u).1.mpr r;exact dF ((h.forbidsLeft _ p).symm.trans y));have m (p:c.bB.testBit v.val=true):gH K (g,u) v≠2:=(by intro r;exact dF ((h.forbidsRight _ p).symm.trans ((kn K z t v u).2.mpr r)));simp only[hH,mS,e9,eN,dX,fT,bne_iff_ne];simp only[n] at left right
 grind
end Target.a7
namespace Target.a7
open G4
open a8 Finset ad Target aj ag
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
def j6 (z:Y (Fin N×Bool)):Y (Y Nat):=List.ofFn (λv:K.bJ=>z.map λg=>gH K g v)
lemma lX (z:Y (Fin N×Bool))(v:K.bJ):(j6 K z).getD v.val []=z.map (λg=>gH K g v):=by rw[dj _ _ (by simp[j6])];simp[j6]
lemma kv (z:Y (Fin N×Bool))(v:K.bJ)(j:Fin z.length):((j6 K z).getD v.val []).getD j.val 0=gH K z[j.val] v:=by
 rw[lX,dj _ _ (by simp)]
 simp
lemma li (z:Y (Fin N×Bool)):((j6 K z).head?.getD []).length=z.length:=by have y:=(K.qm 0).isLt;have x:0<(bI K.bq).length:=(by omega);have e:=lX K z ⟨0,x⟩;simpa[List.getD_eq_getElem?_getD,List.head?_eq_getElem?] using fZ List.length e
lemma uK (w:Y (Fin N×Bool))(s:∀g∈w,g.1∈prds K):(Target.a7.phys K.bq (j6 K w)).Perm (w.map (λg=>jv K g.1)):=by
 let z:=j6 K w
 have r (j:Fin w.length) : (let (a,b):=vl z j.val;v3 (rV K.bq a,rV K.bq b))=jv K w[j.val].1:=by
  let g:=w[j.val].1;let o:=w[j.val].2;have t:=s w[j.val] (ek j.isLt);obtain⟨q,i,_⟩:=(dZ.mp t).2;let e:=(vl z j.val).1;let f:=(vl z j.val).2;have k:z.length=(bI K.bq).length:=(by simp[z,j6]);have c:raw K (gG K g o)=rV K.bq e:=(by apply wh K (nJ K q o).1 i;intro v;apply eP.mpr;change (q8 z.length _).testBit v.val=true<->_;rw[ug,k,kv];simp[v.isLt,(rx K w[j.val] v).1,o]);have d:raw K (gG K g (!o))=rV K.bq f:=(by apply wh K (nJ K q (!o)).1 i;intro v;apply eP.mpr;change (q8 z.length _).testBit v.val=true<->_;rw[ug,k,kv];simp[v.isLt,(rx K w[j.val] v).2.1,o]);change v3 (rV K.bq e,rV K.bq f)=jv K g;rw[<-c,<-d];have u:=wW K g;by_cases h:w9 D g (gC K g).1=o;{have ne:w9 D g (gC K g).1≠ !o:=(by rw[h];cases o<;>decide);simp[v3,jv,gG,h,min_eq_left u,max_eq_right u]}
  . have p:w9 D g (gC K g).1= !o:=by
     have l (x y:Bool):x≠y->x= !y:=(by cases x<;>cases y<;>decide);exact l _ _ h
    simp[v3,jv,gG,p,min_eq_right u,max_eq_left u]
 unfold Target.a7.phys;rw[li];apply (rd _).trans;apply List.Perm.of_eq;apply List.ext_getElem;{simp};{intro j hj m;have n:j<w.length:=(by simpa using m);simpa[eh,z] using r ⟨j,n⟩}
end Target.a7
namespace Target.a7
open G4
open a8 ad Target aj ao
lemma ya (a b c d:Bool)(y:a=true->c=true)(z:b=true->d=true):jQ a b&&&jQ c d=jQ a b:=by revert a b c d;decide +kernel
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
lemma vM (x:Y (Fin N×Bool))(y:∀g∈x,g.1∈prds K):ve (gQ K) (j6 K x)=true:=by
 apply e8.mpr;rintro⟨i,j⟩ n4;let a:K.bJ:=⟨i,(jB K n4).1⟩;let b:K.bJ:=⟨j,(jB K n4).2⟩;have u:=((iz K (a:=a) (b:=b)).mp n4).2.2.2;change (((j6 K x).getD b.val []).zip ((j6 K x).getD a.val [])).all _=true;rw[lX,lX]
 induction x with
 |nil=>simp
 |cons z j3 p=>have r:=y z (by simp);obtain⟨v,q,_⟩:=(dZ.mp r).2;have s:=i4 u (nJ K v z.2).1 q;have t:=i4 u (nJ K v (!z.2)).1 q;have step:gH K z b&&&gH K z a=gH K z b:=ya _ _ _ _ s t;have w:=p (λg o=>y g (by simp[o]));simp[step,w]
lemma ru (v:Y (Fin N×Bool))(x:∀g∈v,g.1∈prds K):D6 v.length (j6 K v)=true:=by apply e8.mpr;intro j l;have w:=f1.mp l;let z:=v[j]'w;have o:z.1∈prds K:=x z (ek w);obtain⟨q,m⟩:=(D5 K z.1).mp o;have n:=ri m;obtain⟨_,p,u,y⟩:=m;have t:=(nJ K n z.2).2.2.2;rw[t,dY,dp] at u;let col:=v.map λg=>gH K g q;have s:col∈j6 K v:=List.mem_ofFn.mpr ⟨q,rfl⟩;apply ed.mpr;refine⟨col,s,?_⟩;have r:col.getD j 0=gH K z q:=(by rw[dj _ _ (by simpa[col] using w)];simp[col,z]);rw[r];apply bne_iff_ne.mpr;intro zero;rcases u with left|right;{rw[left] at y;have e:=(rx K z q).1;rw[y,zero] at e;contradiction};{rw[right] at y;have e:=(rx K z q).2.1;rw[y,zero] at e;contradiction}
end Target.a7
namespace Target.a7
open G4
open a8 Finset ad Target aj
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
lemma sL {A:Type}(f:A->Nat)(z:Y A):gL (z.map f)=(z.filter (λa=>f a !=0)).length:=by
 induction z with
 |nil=>rfl
 |cons a z y=>by_cases zero:f a=0<;>simp[gL,zero,y,ft]
lemma md (z y:Y Nat):gL (z++y)=gL z+gL y:=by
 induction z with
 |nil=>simp[gL]
 |cons a z x=>simp[gL,x,Nat.add_assoc]
lemma wD (x:S.bU≤6)(t:Y (Fin N×Bool))(m:(t.map Prod.fst).Nodup)(y:∀g∈t,g.1∈prds K)(v:K.bJ):gL (t.map (λg=>gH K g v))≤hC (bI K.bq).length K.bo.bi (gQ K) v.val:=by
 classical
 let w:=(t.filter (λg=>gH K g v !=0)).map Prod.fst;have z:w.Nodup:=m.sublist (dA.map Prod.fst);have u (g:Fin N) (s:g∈w.toFinset):vj (D:=D) (K.bo.bj v) g:=(by obtain⟨p,r,rfl⟩:=fp.mp (dT.mp s:g∈w);obtain⟨l,o⟩:=eO.mp r;obtain⟨n,q,_⟩:=(dZ.mp (y p l)).2;exact (qJ K n q v).mp (bne_iff_ne.mp o));have h:=sT K x v w.toFinset u;rw[cU z] at h;simpa[sL,w] using h
def kk (c:aI)(v:Nat):Bool:=(c.cq|||c.cu).testBit v
lemma kC (v:Nat){r:Y aI}{u:Y Nat}(o:fq (λt x=>hH t v x=true) r u):uO r v≤gL u:=by
 induction o with
 |nil=>simp[uO,gL]
 | @cons a x as u y q p=>have z:kk a v=true->x≠0:=(by intro s zero;subst x;simp[hH] at y;simp[kk,Nat.testBit_or,y] at s);change (a::as).countP (λc=>kk c v)≤_;simp only[eI,gL];change as.countP (λc=>kk c v)≤_ at p;by_cases empty:x=0;{have no:kk a v=false:=dS.mpr (λh=>z h empty);simp[no,empty,p]};{cases w:kk a v<;>simp[empty]<;>omega}
lemma zR (w:Y (Fin N×Bool))(z:∀g∈w,g.1∈prds K):w.length≤((List.ofFn λv:K.bJ=>gL (w.map (λg=>gH K g v))):Y Nat).sum:=by
 induction w with
 |nil=>simp[gL]
 |cons g w o=>
  have r:=z g dE;obtain⟨v,s⟩:=(D5 K _).mp r;obtain⟨p,q,_⟩:=(dZ.mp r).2;have y:=(qJ K p q v).mpr s;have u:=o (λx h=>z x (di _ h));simp only[ep,f8,gL,List.sum_ofFn] at u ⊢;rw[Finset.sum_add_distrib]
  have t:(1:Nat)≤∑ i:K.bJ,if gH K g i==0 then 0 else 1:=by
   exact le_trans (by simp[y]:1≤(if gH K g v==0 then 0 else 1))
    (Finset.single_le_sum (f:=λi=>if gH K g i==0 then 0 else 1) (λ_ _=>fL _) (gm v))
  simpa[ft] using Nat.add_le_add t u
end Target.a7
namespace Target.a7
open G4
open a8 Finset ad Target aj
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
structure aJ (cuts:Y aF) where
 first:Y (Fin N×Bool)
 bR:Y (Fin N×Bool)
 cK:((first++bR).map Prod.fst).Nodup
 sameGates:((first++bR).map Prod.fst).Perm (oX K)
 prds:∀g∈first++bR,g.1∈aj.prds K
 painted:∀v:K.bJ,
   fq (λc g=>hH (mS (bI K.bq).length (gQ K) c) v.val (gH K g v)=true) cuts first
lemma CG {yp:S.bU≤6}{w:Y aF}(yy:ky (ip K yp) w)(z0:∀c∈w,∃v:K.bJ,hD v.val c=true):Nonempty (aJ K w):=by
 classical
 obtain⟨t,e,a⟩:=yy;have j (c:aF) (mc:c∈w) : ∃g:Fin N,g.val=(t c).1/\g∈prds K:=(by obtain⟨v,y1⟩:=z0 c mc;have pa:=(a c mc).2;have be:∃o,xF S K.bo.bj (t c).1 v.val o=true:=(by rcases dw.mp (by simpa only [hD,f0] using y1) with l|r;{exact⟨_,pa.left _ l⟩};{exact⟨_,pa.right _ r⟩});obtain⟨o,h⟩:=be;let g:Fin N:=⟨(t c).1,(io S K.bo.bj h).1⟩;obtain⟨p,b,_⟩:=(rR S K.bo.bj g v o).mp h;exact⟨g,rfl,(D5 K _).mpr ⟨v,b.1,p,b.2.1,b.2.2.1⟩⟩);let f (c:aF):Fin N×Bool:=(if h:c∈w then (j c h).choose else K.bV 0,(t c).2);have q (c:aF) (h:c∈w):(f c).1.val=(t c).1/\(f c).1∈prds K:=(by simpa[f,h] using (j c h).choose_spec);let u:=w.map f;let gs:=u.map Prod.fst
 have d:gs.Nodup:=by
  apply List.Nodup.of_map Fin.val
  rw[show gs.map Fin.val=w.map (λc=>(t c).1) by
   simp only[gs,u,fB];exact dz λc h=>(q c h).1]
  exact e
 have y2 {g:Fin N}(ys:g∈gs):g∈prds K:=(by obtain⟨p,y0,rfl⟩:=fp.mp ys;obtain⟨c,mc,rfl⟩:=fp.mp y0;exact (q c mc).2);let z:=((prds K) \ gs.toFinset).sort (·≤·);let s:=z.map (λg=>(g,false));have n:(u++s).map Prod.fst=gs++z:=(by simp[gs,s,Function.comp_def]);have k (g:Fin N):g∈z<->g∈prds K/\g∉gs:=(by simp[z]);have nd:(gs++z).Nodup:=(by apply List.nodup_append.mpr;exact⟨d,Finset.sort_nodup _ _,λx hx y hy eq=>((k _).mp hy).2 (eq▸hx)⟩);have zs:(gs++z).Perm (oX K):=(by apply (List.perm_ext_iff_of_nodup nd (Finset.sort_nodup _ _)).mpr;intro x;simp only[eQ,Finset.mem_sort,k];tauto);refine⟨⟨u,s,n▸nd,n▸zs,?_,?_⟩⟩
 . intro g m;have y0:=(zs.mem_iff).mp (show g.1∈gs++z by rw[<-n];exact fp.mpr ⟨_,m,rfl⟩);simpa[oX] using y0
 . intro v;apply List.forall₂_iff_get.mpr;refine⟨by simp[u],?_⟩;intro i hi hr;let c:=w[i];have cm:c∈w:=ek hi;have p:=(a c cm).2;have zz:=q c cm;obtain⟨yb,op,_⟩:=(dZ.mp zz.2).2;have p':aH (ip K yp) c (f c).1.val (f c).2:=zz.1▸p;simpa[u,c] using zB K yb op p' v
end Target.a7
namespace Target.a7
open G4
open a8 Finset ad Target aj
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
lemma xa {a b:Nat}(h:∀i,a.testBit i=true->b.testBit i=true->False):a&&&b=0:=by apply dg;intro i;simp only[eM,eg];cases l:a.testBit i<;>cases r:b.testBit i<;>first|rfl|exact (h _ l r).elim
lemma DO {w:Y aF}(y:S.bU≤6)(r:aJ K w)(v:K.bJ):uO (w.map (mS (bI K.bq).length (gQ K))) v.val≤hC (bI K.bq).length K.bo.bi (gQ K) v.val:=by have z:=r.painted v;have s:=kC v.val (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr z) : fq (λt x=>hH t v.val x=true) (w.map (mS _ _)) (r.first.map λg=>gH K g v));have u:=wD K y _ r.cK r.prds v;rw[eY,md] at u;omega
lemma uW {y2:S.bU≤6}{qs:Y aF}(y0:ky (ip K y2) qs):((qs.map (mS (bI K.bq).length (gQ K))).any (λt=> t.cq&&&t.cp !=0||t.cu&&&t.cn !=0))=false:=by
 classical
 obtain⟨u,_,j⟩:=y0;apply dS.mpr;intro yb;obtain⟨t,zz,k⟩:=ed.mp yb;obtain⟨c,hc,rfl⟩:=fp.mp zz;have h:=(j c hc).2;let n:=(bI K.bq).length
 have no (f m:Nat) (o:Bool) (b:Bool)
  (d:∀i,f.testBit i=true->xF S K.bo.bj (u c).1 i o=true)
  (s:∀i,m.testBit i=true->xF S K.bo.bj (u c).1 i b=true)
  (cH:b= !o):yU n (gQ K) f&&&m=0:=by
  apply xa;intro i y zs;have w:=s i zs;obtain⟨gi,vi⟩:=io S K.bo.bj w;let g:Fin N:=⟨(u c).1,gi⟩;let v:K.bJ:=⟨i,vi⟩;obtain⟨q,z,_⟩:=(rR S K.bo.bj g v b).mp w;have ni:=ri (D:=D) (x:=K.bo.bj v) ⟨z.1,q,z.2.1,z.2.2.1⟩;have e:=(tK K ni z.1 v b).mp w;have p:D.bT {K.bo.bj v} (gG K g o)=false:=(by simpa[cH] using e.2);have z0:D.bT {K.bo.bj v} (gG K g o)=true:=(by apply sw K (nJ K ni o).1 z.1 _ y;intro a y1;exact ((tK K ni z.1 a o).mp (d a.val y1)).1);exact dF (p.symm.trans z0)
 have l:=no c.bt c.bu _ _ h.left h.right rfl;have r:=no c.bu c.bt _ _ h.right h.left (by simp);simp[mS,n,l,r] at k
lemma tz {t:Y aF}(x:S.bU≤6)(r:aJ K t):(((List.range (bI K.bq).length).map (λv=>(v,hC (bI K.bq).length K.bo.bi (gQ K) v))).any (λ(v,c)=>uO (t.map (mS (bI K.bq).length (gQ K))) v>c))=false:=by apply dS.mpr;intro y;obtain⟨_,u,z⟩:=ed.mp y;obtain⟨v,w,rfl⟩:=fp.mp u;exact Nat.not_lt_of_ge (DO K x r ⟨v,f1.mp w⟩) (dW z)
end Target.a7
namespace Target.a7
open G4
open a8 Finset ad Target aj
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S) {qs:Y aF}
def kB {N:Nat}{D:au N}{S:D.aA}(K:aD S):=(List.range (bI K.bq).length).map (λv=>(v,hC (bI K.bq).length K.bo.bi (gQ K) v))
def xW {N:Nat}{D:au N}{S:D.aA}(K:aD S)(qs:Y aF):=qs.map (mS (bI K.bq).length (gQ K))
def clear {N:Nat}{D:au N}{S:D.aA}(K:aD S)(qs:Y aF):=((xW K qs).any (λt=>t.cq&&&t.cp !=0||t.cu&&&t.cn !=0) || (kB K).any (λ(v,c)=>uO (xW K qs) v>c))=false
lemma wy (R:aJ K qs)(v:K.bJ):fq (λt x=>x<4/\hH t v.val x=true) (xW K qs) (R.first.map (λg=>gH K g v)):=by have p:=R.painted v;apply List.forall₂_iff_get.mpr;refine⟨by simpa[xW] using p.length_eq,?_⟩;intro i a b;have w:i<qs.length:=(by simpa[xW] using a);have y:i<R.first.length:=(by simpa using b);have z:=p.get w y;simpa[xW] using And.intro (rx K R.first[i] v).2.2 z
lemma AY (v:K.bJ)(z:Y (Fin N×Bool)):fq (λt x=>x<4/\hH t v.val x=true) (f2 z.length aI.empty) (z.map (λg=>gH K g v)):=by
 induction z with
 |nil=>exact .nil
 |cons g z y=>simp only[ep,List.replicate_succ,f8];apply List.Forall₂.cons _ y;exact⟨(rx K g v).2.2,by simp[hH,aI.empty]⟩
lemma s4 (R:aJ K qs)(u:S.bU≤6):j6 K (R.first++R.bR)∈sE (kB K) (gQ K) (xW K qs) (((kB K).map (λ(v,c)=>c-uO (xW K qs) v)).sum):=by
 let w:=R.first++R.bR;have y:qs.length=R.first.length:=(R.painted (K.qm 0)).length_eq;have t (v:K.bJ):=wD K u w R.cK R.prds v;have s (v:K.bJ):uO (xW K qs) v.val≤gL (R.first.map (λg=>gH K g v)):=kC v.val ((wy K R v).imp λ_ _ ⟨_,h⟩=>h)
 have bQ (v:K.bJ):gL (R.bR.map (λg=>gH K g v)) ≤
  hC (bI K.bq).length K.bo.bi (gQ K) v.val-uO (xW K qs) v.val:=by
  have x:=t v;rw[show w=R.first++R.bR from rfl,eY,md] at x;have r:=s v;omega
 have z:((kB K).map (λ(v,c)=>c-uO (xW K qs) v))=List.ofFn (λv:K.bJ=>hC (bI K.bq).length K.bo.bi (gQ K) v.val-uO (xW K qs) v.val):=(by apply List.ext_getElem<;>simp[kB]);have extra:=zR K R.bR (λg p=>R.prds g (by simp[p]));apply tF (extra:=R.bR.length);{rw[z,List.sum_ofFn];rw[List.sum_ofFn] at extra;exact extra.trans (e1 (λi _=>bQ i))}
 . apply List.forall₂_iff_get.mpr;refine⟨by simp[j6,kB],?_⟩;intro i h₁ h₂;have q:i<(bI K.bq).length:=(by simpa[kB] using h₁);let v:K.bJ:=⟨i,q⟩;have f:=List.rel_append (wy K R v) (AY K v R.bR)
   have o:=tG f (k:=hC (bI K.bq).length K.bo.bi (gQ K) v.val)
    (by simpa[w] using t v)
   simpa[kB,j6,w,v] using o
 . exact vM K w R.prds
 . simpa[xW,y,w] using ru K w R.prds
open au
lemma vG (R:aJ K qs)(v:K.bJ):ko ((j6 K (R.first++R.bR)).getD v.val [])≤(gP D.b8 (S.be (K.bo.bj v))).card:=by
 classical
 let m:=R.first++R.bR;let x (p:Fin N×Bool):=gH K p v==1||gH K p v==2;let s:=(m.filter x).map Prod.fst;have y:s.Nodup:=R.cK.sublist (dA.map Prod.fst);have t:s.toFinset⊆gP D.b8 (S.be (K.bo.bj v)):=(by intro g e;obtain⟨p,h,rfl⟩:=fp.mp (dT.mp e:g∈s);obtain⟨l,r⟩:=eO.mp h;obtain⟨i,j,_⟩:=(dZ.mp (R.prds p l)).2;have u:=kn K i j v p.2;have w:∃o,xF S K.bo.bj p.1.val v.val o=true:=(by rcases dw.mp r with n|q;{exact⟨p.2,u.1.mpr (fT.mp n)⟩};{exact⟨!p.2,u.2.mpr (fT.mp q)⟩});obtain⟨o,f⟩:=w;obtain⟨a,k,_⟩:=(rR S K.bo.bj p.1 v o).mp f;exact S.oC k);have z:=gn t;rw[cU y] at z;rw[lX,ko,List.countP_map,cT];simpa only [s,m,x,Function.comp_def,eU] using z
lemma pR (v:K.bJ)(ba:w8 K v):(S.be (K.bo.bj v) ∩ jN K).card≤1+(gQ K).countP (λu=>u.1==v.val):=by
 classical
 let W:=(mL K).filter (kL K v);have z:S.be (K.bo.bj v) ∩ jN K=W.image (D.bH ∘ K.bo.bj):=(by ext w;constructor;{intro m;obtain⟨i,k,rfl⟩:=gf.mp (gg.mp m).2;exact gf.mpr ⟨i,dZ.mpr ⟨k,S.m5.mp (gg.mp m).1⟩,rfl⟩};{intro m;obtain⟨i,g,rfl⟩:=gf.mp m;obtain⟨f,n⟩:=dZ.mp g;exact gg.mpr ⟨S.m5.mpr n,gf.mpr ⟨i,f,rfl⟩⟩});let s:=(gQ K).filter λu=>u.1==v.val;have t:(W.erase v).image (λb=>(v.val,b.val))⊆s.toFinset:=(by intro p h;obtain⟨b,d,rfl⟩:=gf.mp h;obtain⟨l,q⟩:=gl.mp d;obtain⟨c,o⟩:=dZ.mp q;have y:=(iz K (a:=v) (b:=b)).mpr ⟨l.symm,ba,(dZ.mp c).2,o⟩;exact dT.mpr (eO.mpr ⟨y,by simp⟩));have r:dH (λb:K.bJ=>(v.val,b.val)):=λ_ _ e=>g1 (fZ Prod.snd e);have j:=(gn t).trans s.toFinset_card_le;rw[gp _ r] at j;have x:W.card≤(W.erase v).card+1:=(by by_cases h:v∈W<;>simp[h,Finset.card_erase_of_mem];omega);rw[z,gp _ K.bo.cC,cT];change W.card≤1+s.length;omega
lemma qP (R:aJ K qs)(cap:S.bU≤6)(v:K.bJ)(s:rC (bI K.bq).length K.bo.bi (gQ K) (j6 K (R.first++R.bR)) v.val=true):S.Bc (K.bo.bj v)/\∑ w∈S.be (K.bo.bj v),(D.bf w-1-(if w∈jN K then 1 else 0))=(jN K).card+bQ (bI K.bq).length K.bo.bi-(jN K).card:=by
 classical
 obtain⟨u,z⟩:=dh.mp s;have x:K.bo.bi.testBit v.val=false:=(by simpa using u);have y:=(dW z).trans (vG K R v);have r:=pR K v ((iF K).mp x);simp only[hC,x,dD,fX] at y
 have t:=S.qt (jN K) (S.be (K.bo.bj v) ∩ jN K)
  (cap.trans (lS K cap)) (λ_ h=>pJ K h) (K.bo.cWrR v)
  (Finset.Subset.rfl) (by omega)
 exact⟨t.1,t.2.2⟩
lemma pk (R:aJ K qs){vs:Y Nat}(t:∀v∈vs,v<(bI K.bq).length){g p:Fin N}(y:vs≠[])(s:∀(v:K.bJ),v.val∈vs->S.hZ g (K.bo.bj v) p):∃i:Fin (R.first++R.bR).length,((R.first++R.bR)[i.val]).1=g/\BC vs (j6 K (R.first++R.bR)) i.val=true:=by
 classical
 let k:=R.first++R.bR;obtain⟨v,l⟩:=cX vs y;let a:K.bJ:=⟨v,t v l⟩;have u:=s a l;have r:=(D5 K g).mpr ⟨a,u.1,p,u.2.1,u.2.2.1⟩;have q:g∈k.map Prod.fst:=R.sameGates.mem_iff.mpr (by simpa[oX] using r);obtain⟨w,hw,e⟩:=fp.mp q;obtain⟨i,j⟩:=List.mem_iff_get.mp hw;change k[i.val]=w at j;refine⟨i,(fZ Prod.fst j).trans e,?_⟩;obtain⟨ni,d,_⟩:=(dZ.mp r).2;let z:=w9 D g p;have n (v:K.bJ) (q:v.val∈vs):xF S K.bo.bj g.val v.val z=true:=(rR S K.bo.bj g v z).mpr ⟨p,s v q,rfl⟩;have o (v:Nat) (l:v∈vs):((j6 K k).getD v []).getD i.val 0=(if z=w.2 then 1 else 2):=(by let x:K.bJ:=⟨v,t v l⟩;change ((j6 K k).getD x.val []).getD i.val 0=_;rw[kv,j];have h:(g,w.2)=w:=g0 e.symm rfl;rw[<-h];have f:=kn K ni d x w.2;have m:=n x l;by_cases c:z=w.2;{simp[c,f.1.mp (c▸m)]};{have co:z= !w.2:=(show ∀a b:Bool,a≠b->a= !b by decide) z w.2 c;simpa only [fu c] using f.2.mp (co▸m)});unfold BC;apply ed.mpr;refine⟨if z=w.2 then 1 else 2,by split<;>simp,?_⟩;exact e8.mpr (λx hx=>fT.mpr (o x hx))
lemma re (R:aJ K qs)(cap:S.bU≤6):Bx (bI K.bq).length K.bo.bi (gQ K) (j6 K (R.first++R.bR))=true:=by
 classical
 let n:=(bI K.bq).length;let u:=K.bo.bi;let rs:=R.first++R.bR;let y:=j6 K rs;apply e8.mpr;intro s hs;let vs:=Ck n u (gQ K) y s;apply dw.mpr
 by_cases empty:vs=[]
 . left;change vs.isEmpty=true;simp[empty]
 right;change decide (∃i:Fin (y.head?.getD []).length,∃j:Fin (y.head?.getD []).length,i≠j/\BC vs y i.val=true/\BC vs y j.val=true)=true;apply f5;have z (v:Nat) (h:v∈vs):v<n/\rC n u (gQ K) y v=true/\vv n u (gQ K) v s=true:=(by obtain⟨vr,p⟩:=eO.mp h;exact⟨f1.mp vr,dh.mp p⟩);let r:O K.bJ:=univ.filter (λa=>a.val∈vs);let X:=r.image K.bo.bj;have f (a:K.bJ) (h:a.val∈vs):K.bo.bj a∈X:=mem_image_of_mem _ (dZ.mpr ⟨gm _,h⟩);obtain⟨v0,vh⟩:=cX vs empty;let a0:K.bJ:=⟨v0,(z v0 vh).1⟩;have t:X.Nonempty:=⟨_,f a0 vh⟩;have bS:∀x∈X,x∈D.bS:=(by intro x h;obtain⟨a,_,rfl⟩:=gf.mp h;exact K.bo.cWrR a);have l (a:K.bJ) (h:a∈r):=qP K R cap a (z _ (dZ.mp h).2).2.1
 have m:∃p,2≤D.bf p/\∀x∈X,p∈S.be x/\S.Bc x:=by
  by_cases o:s=n
  . have sp:0<bQ n u:=by
     simpa[vv,o] using (z _ vh).2.2
    apply S.oq (jN K) X (cap:=(jN K).card+bQ n u) (by omega)
     (cap.trans (lS K cap)) (λ_ h=>pJ K h) t
    intro x hx;obtain⟨a,k,rfl⟩:=gf.mp hx;exact l a k
  . have sb:s<n:=(by have:=f1.mp hs;change s<n+1 at this;omega);let j:K.bJ:=⟨s,sb⟩;have w (a:K.bJ) (h:a.val∈vs) : w8 K j/\kL K a j:=(by have d:=(z _ h).2.2;simp only[vv,fT,o,fX,eN,d8] at d;rcases d with c|n4;{have e:j=a:=g1 c;subst a;have ua:=dh.mp (z _ h).2.1;exact⟨(iF K).mp (by simpa using ua.1),S.o6 (K.bo.cWrR j)⟩};{have b:=(iz K (a:=a) (b:=j)).mp n4;exact⟨b.2.2.1,b.2.2.2⟩});refine⟨D.bH (K.bo.bj j),(w a0 vh).1,?_⟩;intro x hx;obtain⟨a,k,rfl⟩:=gf.mp hx;exact⟨S.m5.mpr (w a (dZ.mp k).2).2,(l a k).1⟩
 obtain⟨p,y1,z0⟩:=m;obtain⟨g,h,zs,⟨pg,y0⟩,⟨ph,zz⟩⟩:=S.nQ X p t bS y1 z0
 obtain⟨i,gi,ci⟩:=pk K R (vs:=vs) (λv hv=>(z v hv).1) empty
  (λa k=>y0 _ (f a k))
 obtain⟨j,hj,cj⟩:=pk K R (vs:=vs) (λv hv=>(z v hv).1) empty
  (λa k=>zz _ (f a k))
 have q:=li K rs;let ii:Fin (y.head?.getD []).length:=⟨i.val,q.symm▸i.isLt⟩;let jj:Fin (y.head?.getD []).length:=⟨j.val,q.symm▸j.isLt⟩;refine⟨ii,jj,?_,ci,cj⟩;intro eq;have ij:i=j:=g1 (show ii.val=jj.val from fZ Fin.val eq);exact zs (gi.symm.trans (ij▸hj))
def ti {N:Nat}(D:au N)(T:O (Fin N))(w:Fin N):Nat:=D.bf w-1-(if w∈T then 1 else 0)
lemma oU {N:Nat}{D:au N}(A T:O (Fin N))(x:∀w∈T,2≤D.bf w):(∑ w∈A,(D.bf w-1))=(A ∩ T).card+∑ w∈A,ti D T w:=by
 have split (w:Fin N):(D.bf w-1)=(if w∈T then 1 else 0)+ti D T w:=by by_cases z:w∈T;{have y:=x w z;simp only[ti,z,fY];omega};{simp[ti,z]}
 simp_rw[split]
 rw[gr]
 simp
lemma uV {N:Nat}{D:au N}(A:O (Fin N))(gL:∀w∈A,1≤D.bf w):(∑ g:Fin N,(D.b8 g ∩ A).card)=(∑ w∈A,(D.bf w-1))+A.card:=by rw[<- kG D.b8 A];change (∑ w∈A,D.bf w)=_;rw[g8 A,<- gr];exact sum_congr rfl λw z=>(dQ (gL w z)).symm
lemma yS {N:Nat}{D:au N}(S:D.aA){x:Fin N}(d:x∈D.bS)(J:O (Fin N))(y:∀w∈J,w∈(S.be x).erase x/\2≤(D.b8 w ∩ S.be x).card):(gP D.b8 (S.be x)).card+J.card≤1+S.w7 x:=by
 classical
 let A:=S.be x;let L:=gP D.b8 A;have r (v:Fin N):v∈L<->v∉A/\∃q∈A,q∈D.b8 v:=(by simp[L,gP]);have u:x∈A:=(by simp[A,au.aA.be,D.ce _ _ d])
 have z:=e1 (s:=(univ:O (Fin N)))
  (f:=λv=>(if v∈A.erase x then 1 else 0)+(if v∈J then 1 else 0) +
   (if v∈L then 1 else 0)) (g:=λv=>(D.b8 v ∩ A).card) (by
   intro v _;by_cases o:v∈A.erase x;{have k:=g5 o;have t:v∉L:=λh=>((r v).mp h).1 k;by_cases j:v∈J;{simpa[o,j,t] using (y v j).2};{have p:=Finset.card_pos.mpr (S.iR d v k (g6 o));simpa[o,j,t] using p}}
   . have i:v∉J:=λj=>o (y v j).1;by_cases l:v∈L;{obtain⟨a,b,c⟩:=((r v).mp l).2;have p:0<(D.b8 v ∩ A).card:=gv.mpr ⟨a,gg.mpr ⟨c,b⟩⟩;simpa[o,i,l] using p}
     . simp[o,i,l])
 simp only[gr,sum_boole,gd,ga,fQ,gA u] at z;rw[<- kG D.b8 A] at z;change _≤∑ w∈A,D.bf w at z;have m:(∑ w∈A,D.bf w)≤A.card+S.w7 x:=(by have e:(∑ w∈A,D.bf w)≤∑ w∈A,(1+(D.bf w-1)):=(by exact e1 (λw _=>by omega));simp only[gr,sum_const,smul_eq_mul,mul_one] at e;exact e);have n:0<A.card:=gv.mpr ⟨x,u⟩;change L.card+J.card≤1+S.w7 x;omega
lemma sO {N:Nat}{D:au N}(S:D.aA){x:Fin N}(o:x∈D.bS)(gates H:O (Fin N))(s:∀g∈gates,vj (D:=D) x g)(r:∀g∈H,D.bX g=true/\g∈(S.be x).erase x/\2≤(D.b8 g ∩ S.be x).card) : gates.card+H.card≤1+S.w7 x:=by
 classical
 let A:=S.be x;let J:=gates ∩ A;let L:=gP D.b8 A;have t (g:Fin N) (j:g∈J) : g∈(S.be x).erase x/\2≤(D.b8 g ∩ S.be x).card:=(by obtain⟨k,y⟩:=gg.mp j;have h:=s g k;have z:=ri h;have l:g≠x:=λeq=>z (eq▸o);have q:=S.m5.mp y;rw[D.cl _ _ z] at q;have all:D.b8 g⊆S.be x:=(by simp[h.1] at q;intro p mp;exact S.m5.mpr (q p mp));exact⟨gl.mpr ⟨l,y⟩,by rw[Finset.inter_eq_left.mpr all,D.cz _ z]⟩);have i:Disjoint J H:=by rw[du];intro g c gh;have a:=(s g (gg.mp c).1).1;have b:=(r g gh).1;rw[a] at b;contradiction
 have v:=yS S o (J∪H) (λw h=>(eE.mp h).elim
  (t w) (λe=>(r w e).2))
 rw[gu i] at v;have u:gates \ A⊆L:=(by intro g k;obtain⟨f,m⟩:=gk.mp k;obtain⟨_,p,mp,q⟩:=s g f;simpa[L,gP] using (show g∉A/\∃p∈A,p∈D.b8 g from ⟨m,p,S.m5.mpr q,mp⟩));have d:=gn u;have n:=Finset.card_sdiff_add_card_inter gates A;change L.card+((gates ∩ A).card+H.card)≤_ at v;omega
lemma xK {N:Nat}{D:au N}(S:D.aA){P:Fin N->Prop}(T X:O (Fin N)){cap:Nat}(q:T.card<cap)(r:S.bU≤cap)(l:∀w∈T,2≤D.bf w)(y:X.Nonempty)(x:∀v∈X,P v/\∑ w∈S.be v,ti D T w=cap-T.card):∃p,2≤D.bf p/\∀v∈X,p∈S.be v/\P v:=by
 obtain⟨a,m⟩:=y;have z:=oU univ T l;rw[ga] at z;change S.bU=_ at z
 have s:∃p∈S.be a,0<ti D T p:=by
  by_contra! none;have zero:∑ w∈S.be a,ti D T w=0:=sum_eq_zero λw n=>d6 (none w n)
  have:=(x a m).2
  omega
 obtain⟨p,_,k⟩:=s;refine⟨p,by unfold ti at k;omega,?_⟩;intro v o;refine⟨?_,(x v o).1⟩
 by_contra u
 have t:=g4 (f:=ti D T)
  (g7 (insert p (S.be v)))
 rw[sum_insert u,(x v o).2] at t;omega
def qq {N:Nat}{D:au N}(S:D.aA)(x:Fin N):Prop:=∀g:Fin N,D.bX g=true->(D.b8 g ∩ S.be x).card≤1
lemma u7 (R:aJ K qs)(cap:S.bU≤6)(v:K.bJ)(r:K.bo.bi.testBit v.val=false)(y:hC (bI K.bq).length K.bo.bi (gQ K) v.val≤gL ((j6 K (R.first++R.bR)).getD v.val [])):qq S (K.bo.bj v)/\∑ w∈S.be (K.bo.bj v),ti D (jN K) w=(jN K).card+bQ (bI K.bq).length K.bo.bi-(jN K).card:=by
 classical
 let a:=R.first++R.bR;let q:=(a.filter (λg=>gH K g v !=0)).map Prod.fst;have u:q.Nodup:=R.cK.sublist (dA.map Prod.fst);let x:=K.bo.bj v;let A:=S.be x;let T:=jN K;have s (g:Fin N) (d:g∈q.toFinset):vj (D:=D) x g:=(by obtain⟨p,b,rfl⟩:=fp.mp (dT.mp d:g∈q);obtain⟨mr,i⟩:=eO.mp b;obtain⟨j,op,_⟩:=(dZ.mp (R.prds p mr)).2;exact (qJ K j op v).mp (bne_iff_ne.mp i));have m:hC (bI K.bq).length K.bo.bi (gQ K) v.val≤q.toFinset.card:=(by rw[cU u];rw[lX,sL] at y;simpa only [q,eU,a] using y);simp only[hC,r,dD,fX] at m;have l:=pR K v ((iF K).mp r);change (A ∩ T).card≤_ at l;have br (w:Fin N) (h:w∈T):=pJ K h;have z:=oU (D:=D) univ T br;rw[ga] at z;change S.bU=_ at z;have c:=oU (D:=D) A T br;change S.w7 x=_ at c;have z0:=g4 (f:=ti D T) (g7 A);have k:=cap.trans (lS K cap);change S.bU≤T.card+bQ (bI K.bq).length K.bo.bi at k;have o:x∈D.bS:=K.bo.cWrR v;have raw:=sO S o q.toFinset ∅ s (by simp);simp only[card_empty,fy] at raw;constructor
 . intro g bX;by_contra! big;change 1<(D.b8 g ∩ A).card at big;obtain⟨p,hp⟩:=gv.mp (show 0<(D.b8 g ∩ A).card by omega);obtain⟨t,be⟩:=gg.mp hp;have j:g∉D.bS:=(by intro ig;simp[D.bZ g ig] at t);have i:g∈A:=S.m5.mpr (D.nC j ⟨p,t,S.m5.mp be⟩ (by simp[bX]))
   have n:=sO S o q.toFinset {g} s (by
    intro h mh;obtain rfl:=dp.mp mh
    exact⟨bX,gl.mpr ⟨λe=>j (e▸o),i⟩,big⟩)
   simp only[card_singleton] at n;omega
 . change (∑ w∈A,ti D T w)=T.card+bQ (bI K.bq).length K.bo.bi-T.card;omega
lemma vy (X:O (Fin N))(p:Fin N)(r:X.Nonempty)(m:∀x∈X,x∈D.bS)(a:2≤D.bf p)(k:∀x∈X,p∈S.be x/\qq S x):∃(e f:Fin N×Fin N),e≠f/\(D.bX e.1=false/\e.2∈D.b8 e.1/\∀x∈X,e.2∈S.be x)/\(D.bX f.1=false/\f.2∈D.b8 f.1/\∀x∈X,f.2∈S.be x):=by
 classical
 obtain⟨t,z⟩:=r;let A:O (Fin N):=univ.filter λw=>∀x∈X,w∈S.be x;have u {w:Fin N} (o:w∈A):∀x∈X,w∈S.be x:=(dZ.mp o).2;have i:p∈A:=dZ.mpr ⟨gm _,λx hx=>(k x hx).1⟩;let F (w:Fin N):=(D.b8 w ∩ A).card;let first:=A.min' ⟨p,i⟩;have q:first∈A:=A.min'_mem _;have zero:F first=0:=by apply card_eq_zero.mpr;apply g9;intro w o;have e:=gg.mp o;exact (not_lt_of_ge (A.min'_le _ e.2)) (D.earlier e.1)
 have zs (g:Fin N):(if D.bX g then F g else 0)≤ if g∈A.erase first then 1 else 0:=by
  split
  next bX=>
   by_cases c:0<F g
   . obtain⟨w,o⟩:=gv.mp c
     obtain⟨l,wa⟩:=gg.mp o;have ni:g∉D.bS:=by intro ig;simp[D.bZ g ig] at l
     have n:g∈A:=dZ.mpr ⟨gm _,λx hx=>S.m5.mpr
      (D.nC ni ⟨w,l,S.m5.mp (u wa x hx)⟩ (by simp[bX]))⟩
     have y0:g≠first:=(by intro e;rw[e,zero] at c;omega);rw[fI (gl.mpr ⟨y0,n⟩)];have z0:D.b8 g ∩ A⊆D.b8 g ∩ S.be t:=(by intro w o;exact gg.mpr ⟨(gg.mp o).1,u (gg.mp o).2 t z⟩);exact (gn z0).trans ((k t z).2 g bX)
   . have:F g=0:=by omega
     simp[this]
  next=>exact fL _
 have d:=e1 (s:=(univ:O (Fin N))) (λw _=>zs w);simp only[sum_boole,gd,ga,fQ,gA q] at d
 have b:1≤∑ w∈A,(D.bf w-1):=by
  have y1:=single_le_sum (s:=A) (f:=λv=>D.bf v-1)
   (λ_ _=>fL _) i
  omega
 have j:=uV (D:=D) A (λw o=>S.pQ (m t z) (u o t z));change (∑ g:Fin N,F g)=_ at j
 have split:(∑ g:Fin N,F g)=(∑ g:Fin N,if D.bX g then F g else 0) +
  (∑ g:Fin N,if D.bX g then 0 else F g):=by
  rw[<-gr];apply sum_congr rfl;intro w _;cases h:D.bX w<;>simp
 let E:=(univ:O (Fin N×Fin N)).filter λe=>D.bX e.1=false/\e.2∈D.b8 e.1 ∩ A
 have card:E.card=∑ g:Fin N,if D.bX g then 0 else F g:=by
  calc
   E.card=∑ e:Fin N×Fin N,if D.bX e.1=false/\e.2∈D.b8 e.1 ∩ A then 1 else 0:=by simp[E]
   _=_:=by
    rw[Fintype.sum_prod_type];apply sum_congr rfl;intro g _;cases h:D.bX g<;>simp[h,F];congr 1;ext w
    simp
 have cD:0<A.card:=gv.mpr ⟨p,i⟩;obtain⟨e,he,f,hf,ne⟩:=Finset.one_lt_card.mp (show 1<E.card by omega);have y (v:Fin N×Fin N) (h:v∈E):=(dZ.mp h).2;obtain⟨oe,me⟩:=y e he;obtain⟨zz,mf⟩:=y f hf
 exact⟨e,f,ne,⟨oe,(gg.mp me).1,u (gg.mp me).2⟩,
  ⟨zz,(gg.mp mf).1,u (gg.mp mf).2⟩⟩
def po (z:Fin N×Bool)(y:Bool):Fin N×Fin N:=(z.1,gG K z.1 (if y then !z.2 else z.2))
lemma t2 (R:aJ K qs){vs:Y Nat}(z:∀v∈vs,v<(bI K.bq).length){g p:Fin N}(t:vs≠[])(k:D.bX g=false)(s:p∈D.b8 g)(y:∀(v:K.bJ),v.val∈vs->p∈S.be (K.bo.bj v)):∃i:Fin (R.first++R.bR).length,∃bit:Bool,po K ((R.first++R.bR)[i.val]) bit=(g,p)/\ze vs (j6 K (R.first++R.bR)) i.val bit=true:=by
 classical
 let o:=R.first++R.bR;obtain⟨v,q⟩:=cX vs t;let a:K.bJ:=⟨v,z v q⟩;have r:=(D5 K g).mpr ⟨a,k,p,s,S.m5.mp (y a q)⟩;have l:g∈o.map Prod.fst:=R.sameGates.mem_iff.mpr (by simpa[oX] using r);obtain⟨w,h,f⟩:=fp.mp l;obtain⟨i,m⟩:=List.mem_iff_get.mp h;change o[i.val]=w at m;obtain⟨j,_,_⟩:=(dZ.mp r).2;obtain⟨_,_,_,n⟩:=nJ K j w.2;rw[n,dY,dp] at s;have u:(g,w.2)=w:=g0 f.symm rfl;rcases s with left|right;{refine⟨i,false,?_,?_⟩;{change po K (o[i.val]) false=_;rw[m,<-u];exact g0 rfl left.symm};{apply e8.mpr;intro v q;let x:K.bJ:=⟨v,z v q⟩;change (((j6 K o).getD x.val []).getD i.val 0).testBit 0=true;rw[kv,m,<-u,(rx K (g,w.2) x).1,<-left];exact S.m5.mp (y x q)}};{refine⟨i,true,?_,?_⟩;{change po K (o[i.val]) true=_;rw[m,<-u];exact g0 rfl right.symm};{apply e8.mpr;intro v q;let x:K.bJ:=⟨v,z v q⟩;change (((j6 K o).getD x.val []).getD i.val 0).testBit 1=true;rw[kv,m,<-u,(rx K (g,w.2) x).2.1,<-right];exact S.m5.mp (y x q)}}
lemma rX (R:aJ K qs)(cap:S.bU≤6):Bj (bI K.bq).length K.bo.bi (gQ K) (j6 K (R.first++R.bR))=true:=by
 classical
 let n:=(bI K.bq).length;let u:=K.bo.bi;let rs:=R.first++R.bR;let y:=j6 K rs;apply e8.mpr;intro s hs;let vs:=z9 n u (gQ K) y s;apply dw.mpr
 by_cases empty:vs=[]
 . left;change vs.isEmpty=true;simp[empty]
 right;change decide (∃i:Fin (y.head?.getD []).length,∃a:Bool,∃j:Fin (y.head?.getD []).length,∃b:Bool,(i≠j\/a≠b)/\ze vs y i.val a=true/\ze vs y j.val b=true)=true;apply f5;have z (v:Nat) (h:v∈vs):v<n/\(!u.testBit v&&decide (hC n u (gQ K) v≤gL (y.getD v [])))=true/\vv n u (gQ K) v s=true:=(by obtain⟨vr,p⟩:=eO.mp h;exact⟨f1.mp vr,dh.mp p⟩);let r:O K.bJ:=univ.filter (λa=>a.val∈vs);let X:=r.image K.bo.bj;have d (a:K.bJ) (h:a.val∈vs):K.bo.bj a∈X:=mem_image_of_mem _ (dZ.mpr ⟨gm _,h⟩);obtain⟨v0,vh⟩:=cX vs empty;let a0:K.bJ:=⟨v0,(z v0 vh).1⟩;have t:X.Nonempty:=⟨_,d a0 vh⟩;have bS:∀x∈X,x∈D.bS:=by intro x h;obtain⟨a,_,rfl⟩:=gf.mp h;exact K.bo.cWrR a
 have g (a:K.bJ)(h:a∈r):=
  u7 K R cap a
   (by simpa using (dh.mp (z _ (dZ.mp h).2).2.1).1)
   (dW (dh.mp (z _ (dZ.mp h).2).2.1).2)
 have k:∃p,2≤D.bf p/\∀x∈X,p∈S.be x/\qq S x:=by
  by_cases l:s=n
  . have sp:0<bQ n u:=by
     simpa[vv,l] using (z _ vh).2.2
    apply xK S (jN K) X (cap:=(jN K).card+bQ n u) (by omega)
     (cap.trans (lS K cap)) (λ_ h=>pJ K h) t
    intro x hx;obtain⟨a,ha,rfl⟩:=gf.mp hx;exact g a ha
  . have sb:s<n:=(by have:=f1.mp hs;change s<n+1 at this;omega);let j:K.bJ:=⟨s,sb⟩;have w (a:K.bJ) (h:a.val∈vs) : w8 K j/\kL K a j:=(by have c:=(z _ h).2.2;simp only[vv,fT,l,fX,eN,d8] at c;rcases c with m|n4;{have e:j=a:=g1 m;subst a;have ua:=dh.mp (z _ h).2.1;exact⟨(iF K).mp (by simpa using ua.1),S.o6 (K.bo.cWrR j)⟩};{have b:=(iz K (a:=a) (b:=j)).mp n4;exact⟨b.2.2.1,b.2.2.2⟩});refine⟨D.bH (K.bo.bj j),(w a0 vh).1,?_⟩;intro x hx;obtain⟨a,ha,rfl⟩:=gf.mp hx;exact⟨S.m5.mpr (w a (dZ.mp ha).2).2,(g a ha).1⟩
 obtain⟨p,zz,z0⟩:=k;obtain⟨e,f,ne,⟨oe,me,ae⟩,⟨zs,mf,af⟩⟩:=vy X p t bS zz z0
 obtain⟨i,a,ie,ci⟩:=t2 K R (vs:=vs) (λv hv=>(z v hv).1) empty oe me
  (λq hq=>ae _ (d q hq))
 obtain⟨j,b,jf,cj⟩:=t2 K R (vs:=vs) (λv hv=>(z v hv).1) empty zs mf
  (λq hq=>af _ (d q hq))
 have o:=li K rs;let ii:Fin (y.head?.getD []).length:=⟨i.val,o.symm▸i.isLt⟩;let jj:Fin (y.head?.getD []).length:=⟨j.val,o.symm▸j.isLt⟩;refine⟨ii,a,jj,b,?_,ci,cj⟩;by_contra! m;obtain⟨ij,ab⟩:=m;have eq:i=j:=g1 (show ii.val=jj.val from fZ Fin.val ij);subst j;subst b;exact ne (ie.symm.trans jf)
def ju (w:Fin N):Nat:=
 q8 (bI K.bq).length λi=>if h:i<(bI K.bq).length then
  D.bT {K.bo.bj ⟨i,h⟩} w else false
lemma B8 (w:Fin N)(v:K.bJ):(ju K w).testBit v.val=D.bT {K.bo.bj v} w:=by apply eP.mpr;simp[ju,ug,v.isLt]
lemma ic (w:Fin N){i:Nat}(y:¬i<(bI K.bq).length):(ju K w).testBit i=false:=by apply dS.mpr;intro z;exact y (ug.mp z).1
lemma ik (w:Fin N):ju K w≠0<->∃v:K.bJ,D.bT {K.bo.bj v} w=true:=by constructor;{intro z;by_contra! no;apply z;apply dg;intro i;by_cases h:i<(bI K.bq).length;{let v:K.bJ:=⟨i,h⟩;simpa using (B8 K w v).trans (dS.mpr (no v))};{simpa using ic K w h}};{rintro⟨v,y⟩ zero;have e:=(B8 K w v).trans y;simp[zero] at e}
def oA (g:Fin N×Bool):Nat×Nat:=(ju K (gG K g.1 g.2),ju K (gG K g.1 (!g.2)))
lemma CY {g:Fin N}(w:g∉D.bS)(o:Bool):ju K g=if D.bX g then (oA K (g,o)).1|||(oA K (g,o)).2 else (oA K (g,o)).1&&&(oA K (g,o)).2:=by
 obtain⟨_,_,_,y⟩:=nJ K w o;apply dg;intro i
 by_cases z:i<(bI K.bq).length
 . let v:K.bJ:=⟨i,z⟩
   cases x:D.bX g<;>simp only[dD,fY,fX,
    oA,f0,eM]
   all_goals
    change (ju K g).testBit v.val=_;rw[B8];simp only[show i=v.val from rfl,B8,D.cl _ _ w,x,y]
   all_goals cases l:D.bT {K.bo.bj v} (gG K g o) <;>
    cases r:D.bT {K.bo.bj v} (gG K g (!o))<;>simp[l,r]
 . cases x:D.bX g<;>simp[oA,ic K _ z,Nat.testBit_or,Nat.testBit_and]
lemma oH {w:Fin N}(u:w∈D.bS)(raw:ju K w≠0):∃v:K.bJ,w=K.bo.bj v/\ju K w=2^v.val:=by
 obtain⟨v,q⟩:=(ik K w).mp raw;have e:w=K.bo.bj v:=(by simpa[D.ce _ _ u] using q);refine⟨v,e,?_⟩;apply dg;intro i
 by_cases h:i<(bI K.bq).length
 . let j:K.bJ:=⟨i,h⟩;change (ju K w).testBit j.val=_;rw[B8,D.ce _ _ u];by_cases z:j=v;{subst v;simp[e,j]}
   . have y:w≠K.bo.bj j:=by
      intro t;exact z (K.bo.jr (t.symm.trans e))
     have x:v.val≠i:=λr=>z (g1 r.symm);simp[y,x]
 . have p:v.val≠i:=(by have:=v.isLt;omega);simp[ic K w h,p]
lemma uP (y:Y (Fin N×Bool))(j:Fin y.length):vl (j6 K y) j.val=oA K y[j.val]:=by
 have x:(j6 K y).length=(bI K.bq).length:=(by simp[j6]);apply g0
 all_goals apply dg;intro i;apply eP.mpr
 all_goals simp only[vl,oA,ug,x]
 . by_cases z:i<(bI K.bq).length
   . let v:K.bJ:=⟨i,z⟩
     change (_/\(((j6 K y).getD v.val []).getD j.val 0).testBit 0=true)<->
      (ju K _).testBit v.val=true
     rw[kv,B8,(rx K y[j.val] v).1];simp[z]
   . simp[z,ic K _ z]
 . by_cases z:i<(bI K.bq).length
   . let v:K.bJ:=⟨i,z⟩
     change (_/\(((j6 K y).getD v.val []).getD j.val 0).testBit 1=true)<->
      (ju K _).testBit v.val=true
     rw[kv,B8,(rx K y[j.val] v).2.1];simp[z]
   . simp[z,ic K _ z]
lemma jT (z:Y (Fin N×Bool)):kq (j6 K z)=z.map (oA K):=by unfold kq;rw[li];apply List.ext_getElem;{simp};{intro i y x;have h:i<z.length:=(by simpa using y);simpa using uP K z ⟨i,h⟩}
lemma kP {w:Fin N}(t:w∉D.bS)(o:Bool):w∈prds K<->D.bX w=false/\((oA K (w,o)).1≠0\/(oA K (w,o)).2≠0):=by obtain⟨l,_,_,u⟩:=nJ K t o;have r:gG K w (!o)∈D.b8 w:=(by simp[u]);rw[D5];constructor;{rintro⟨v,y,p,z,h⟩;refine⟨y,?_⟩;rw[u,dY,dp] at z;rcases z with rfl|rfl;{exact g3 ((ik K _).mpr ⟨v,h⟩)};{exact g2 ((ik K _).mpr ⟨v,h⟩)}};{rintro⟨y,h⟩;rcases h with left|right;{obtain⟨v,x⟩:=(ik K _).mp left;exact⟨v,y,_,l,x⟩};{obtain⟨v,x⟩:=(ik K _).mp right;exact⟨v,y,_,r,x⟩}}
def xO:O (Fin N):=by
 classical
 exact univ.filter λw=>w∉D.bS/\D.bX w=true/\(oA K (w,false)).1≠ju K w/\(oA K (w,false)).2≠ju K w
def Cj:O (Fin N):=by classical exact (prds K).filter (λw=>sQ (oA K (w,false)))
lemma xe:(xO K).card+(prds K).card+(Cj K).card≤S.bU+(bI K.bq).length:=by
 classical
 let A:=univ.filter λw=>ju K w=0;let I:=D.bS;let F (w:Fin N):=(D.b8 w ∩ A).card
 have z (w:Fin N) : (if w∈xO K then 1 else 0)+(if w∈prds K then 1 else 0) +
  (if w∈Cj K then 1 else 0)+F w ≤
  (if w∈(univ \ I) then 1 else 0)+(if w∈(A \ I) then 1 else 0):=by
  by_cases u:w∈I
  . have x:w∉prds K:=(by intro p;exact (dZ.mp p).2.1 u);simp[F,Cj,xO,I,show w∈D.bS from u,x,D.bZ _ u]
  have m:w∉D.bS:=u;obtain⟨_,_,o,r⟩:=nJ K m false;let a:=(oA K (w,false)).1;let b:=(oA K (w,false)).2
  have t:F w=(if a=0 then 1 else 0)+(if b=0 then 1 else 0):=by
   have d:gG K w false≠gG K w true:=o.symm;change ((D.b8 w) ∩ A).card=_;rw[r];by_cases h:a=0<;>by_cases k:b=0
   all_goals
    simp only[a,b,oA,f4] at h k
    simp[A,h,k,Finset.insert_inter_of_mem,Finset.insert_inter_of_notMem,
     Finset.singleton_inter_of_notMem,d,a,b,oA]
  have p:=kP K m false;change w∈prds K<->D.bX w=false/\(a≠0\/b≠0) at p;have bT:=CY K m false;change ju K w=if D.bX w then a|||b else a&&&b at bT;have st:w∈xO K<->D.bX w=true/\a≠ju K w/\b≠ju K w:=(by simp[xO,m,a,b]);have ej:w∈Cj K<->w∈prds K/\a≠0/\b≠0/\a&&&b=0:=by simp[Cj,sQ,a,b,and_assoc]
  simp only[gk,gm,true_and,u,not_false_eq_true,and_true,fY,dZ,
   A,t,st,ej,p]
  cases op:D.bX w<;>by_cases az:a=0<;>by_cases bz:b=0
  all_goals simp_all
  split_ifs<;>omega
 have all:=e1 (s:=(univ:O (Fin N))) (λw _=>z w);simp only[gr,sum_boole,gd,ga,fQ] at all
 have zo:A.card≤(∑ w:Fin N,F w)+1:=by
  have lt:=e1 (s:=A.erase S.output) (f:=λ_=>1) (g:=D.bf)
   (λw h=>S.cB w (g6 h))
  have n:=g4 (f:=D.bf) (erase_subset S.output A);have c:(∑ w∈A,D.bf w)=∑ w:Fin N,F w:=kG D.b8 A;have erase:A.card-1≤(A.erase S.output).card:=Finset.pred_card_le_card_erase;simp only[<-g8] at lt;omega
 have l:(I \ A).card≤(bI K.bq).length:=(by have i:I \ A⊆(univ:O K.bJ).image K.bo.bj:=(by intro w hw;obtain⟨u,x⟩:=gk.mp hw;have raw:ju K w≠0:=λh=>x (dZ.mpr ⟨gm _,h⟩);obtain⟨v,e,_⟩:=oH K u raw;exact gf.mpr ⟨v,gm _,e.symm⟩);exact (gn i).trans (by simpa using (card_image_le (s:=(univ:O K.bJ)) (f:=K.bo.bj))));have y:=S.c7 (Nat.zero_lt_of_lt S.output.isLt);change S.bU+(N-1)=2*(N-I.card) at y;have ia:=card_sdiff_add_card_inter I A;have ai:=card_sdiff_add_card_inter A I;rw[inter_comm A I] at ai;rw[Finset.card_sdiff_of_subset (g7 I),card_univ,Fintype.card_fin] at all;have j:I.card≤N:=(by simpa using gn (g7 I));have q:=S.output.isLt;omega
lemma vY (R:aJ K qs):(kq (j6 K (R.first++R.bR))).countP sQ=(Cj K).card:=by
 classical
 let u:=R.first++R.bR;let x:=(u.filter (λp=>sQ (oA K p))).map Prod.fst;have y:x.Nodup:=R.cK.sublist (dA.map Prod.fst);have z (p:Fin N×Bool):sQ (oA K p)=sQ (oA K (p.1,false)):=(by rcases p with⟨g,o⟩;cases o<;>simp[oA,sQ,fH,Bool.and_comm,Bool.and_assoc]);have s:x.toFinset=Cj K:=(by ext g;simp only[x,dT,fp,Cj,dZ];constructor;{rintro⟨p,h,rfl⟩;obtain⟨w,v⟩:=eO.mp h;exact⟨R.prds p w,(z p)▸v⟩};{rintro⟨w,v⟩;have m:=R.sameGates.mem_iff.mpr (by simpa[oX] using w);obtain⟨p,t,rfl⟩:=fp.mp m;exact⟨p,eO.mpr ⟨t,(z p).symm▸v⟩,rfl⟩});rw[<-s,cU y,jT,List.countP_map,cT];simp only[x,u,Function.comp_def,eU]
lemma oY (R:aJ K qs):(kq (j6 K (R.first++R.bR))).length=(prds K).card:=by have h:=R.sameGates.length_eq;simpa[jT,oX] using h
set_option maxHeartbeats 0 in lemma pP (R:aJ K qs)(x1:S.bU≤6):let n:=(bI K.bq).length;let t:=kq (j6 K (R.first++R.bR));let oS:=(zK n t).toFinset
 ∃U:O Nat,U.card≤(xO K).card/\(wu n t).toFinset⊆U/\
  t.length+t.countP sQ+U.card≤6+n/\
  ∀w∈U,∃a∈oS∪U,∃b∈oS∪U,a<w/\b<w/\a|||b=w:=by
 classical
 let n:=(bI K.bq).length;let rs:=R.first++R.bR;let t:=kq (j6 K rs);let oS:=(zK n t).toFinset;let V:=(univ:O (Fin N)).image (ju K);let U:=V \ oS;have o (w:Fin N):ju K w∈oS∪U:=by by_cases z0:ju K w∈oS;{exact mem_union_left _ z0};{exact mem_union_right _ (gk.mpr ⟨mem_image_of_mem _ (gm w),z0⟩)}
 have m {g:Fin N} (p:g∈prds K)
  (c:∀q∈D.b8 g,ju K q≠ju K g):ju K g∈oS:=by
  have yy:=R.sameGates.mem_iff.mpr (by simpa[oX] using p);obtain⟨z,hw,hg⟩:=fp.mp yy;have gw:oA K z∈t:=(by simpa[t,rs,jT] using List.mem_map_of_mem (f:=oA K) hw);obtain⟨ni,op,_⟩:=(dZ.mp p).2;have i:=CY K ni z.2;have y1:(g,z.2)=z:=g0 hg.symm rfl;simp only[op,dD,fX,y1] at i;have cs:=nJ K ni z.2;have d1:(oA K z).1≠ju K g:=(by rw[<- y1];exact c (gG K g z.2) cs.1);have d2:(oA K z).2≠ju K g:=(by rw[<- y1];exact c (gG K g (!z.2)) (by simp[cs.2.2.2]));have x0:oA K z∈t.filter (λp=>(p.1&&&p.2) !=p.1&&(p.1&&&p.2) !=p.2):=(by refine eO.mpr ⟨gw,?_⟩;simp only[e9,bne_iff_ne,ne_eq,<- i];exact⟨d1.symm,d2.symm⟩);apply dT.mpr;simp only[zK,f7,eQ];right;right;exact fp.mpr ⟨_,x0,i.symm⟩
 have x (w:Nat)(hw:w∈U) : ∃g∈xO K,ju K g=w/\∃a∈oS∪U,∃b∈oS∪U,a<w/\b<w/\a|||b=w:=by
  obtain⟨zz,zs⟩:=gk.mp hw;obtain⟨v,_,xv⟩:=gf.mp zz;let y:=(univ:O (Fin N)).filter λg=>ju K g=w;have j:y.Nonempty:=⟨v,dZ.mpr ⟨gm _,xv⟩⟩;let g:=y.min' j;have k:=(dZ.mp (y.min'_mem j)).2;change ju K g=w at k;have nz:w≠0:=by intro e;exact zs (by simp[oS,zK,e])
  have ni:g∉D.bS:=(by intro yz;obtain⟨v,_,h⟩:=oH K yz (k▸nz);apply zs;apply dT.mpr;simp only[zK,f7,eQ];right;left;exact fp.mpr ⟨v.val,f1.mpr v.isLt,h.symm.trans k⟩);have u {p:Fin N} (y2:p∈D.b8 g):ju K p≠w:=(by intro h;have s:=y.min'_le p (dZ.mpr ⟨gm _,h⟩);exact (not_lt_of_ge s) (D.earlier y2));have d:g∉prds K:=λp=>zs (k▸m p (λq hq=>k▸u hq));have a:=(nJ K ni false);let l:=gG K g false;let r:=gG K g true;have left:l∈D.b8 g:=a.1;have right:r∈D.b8 g:=(by simp[a.2.2.2,r]);have val:=CY K ni false;change ju K g=if D.bX g then ju K l|||ju K r else ju K l&&&ju K r at val;have op:D.bX g=true:=(by cases h:D.bX g;{have ns:=(kP K ni false).not.mp d;simp only[h,true_and,not_or,ne_eq,not_not] at ns;change ju K l=0/\ju K r=0 at ns;simp[h,ns.1,ns.2,k,nz] at val};{rfl});rw[op,fI rfl,k] at val
  have yb:g∈xO K:=dZ.mpr ⟨gm _,ni,op,
   (by change ju K l≠ju K g;rw[k];exact u left),
   (by change ju K r≠ju K g;rw[k];exact u right)⟩
  refine⟨g,yb,k,_,o l,_,o r,?_,?_,val.symm⟩;{rw[val];exact lt_of_le_of_ne Nat.left_le_or (λe=>u left (e.trans val.symm))};{rw[val];exact lt_of_le_of_ne Nat.right_le_or (λe=>u right (e.trans val.symm))}
 have ys:U⊆(xO K).image (ju K):=(by intro w hw;obtain⟨g,mg,k,_⟩:=x w hw;exact gf.mpr ⟨g,mg,k⟩);have s:=(gn ys).trans card_image_le;have ac:=xe K;have sz:=oY K R;have yp:=vY K R;change t.length=_ at sz;change t.countP sQ=_ at yp;refine⟨U,s,?_,by change t.length+t.countP sQ+U.card≤6+n;dsimp[n];omega,?_⟩;{intro w hw;obtain⟨mw,y0⟩:=eO.mp (f3.mp (dT.mp hw));obtain⟨p,pr,h⟩:=ef.mp mw;obtain⟨z,mr,rfl⟩:=fp.mp (show p∈rs.map (oA K) by simpa only [t,jT] using pr);have av:w∈V:=(by rcases f7.mp h with e|h;{exact gf.mpr ⟨gG K z.1 z.2,gm _,e.symm⟩};{have e:=dG.mp h;exact gf.mpr ⟨gG K z.1 (!z.2),gm _,e.symm⟩});refine gk.mpr ⟨av,?_⟩;intro z0;have j:=d8.mpr (dT.mp z0);change (!(zK n t).contains w)=true at y0;change (zK n t).contains w=true at j;rw[j] at y0;cases y0};{intro w hw;obtain⟨_,_,_,i⟩:=x w hw;exact i}
lemma m4 (R:aJ K qs)(z0:S.bU≤6):let v:=kq (j6 K (R.first++R.bR));let n:=(bI K.bq).length;let y:=1<<<n;let s:=hQ y v;let z:=kO y s v []
 ∃U:O Nat,U.card≤(xO K).card/\z.Nodup/\z.toFinset⊆U/\
  v.length+v.countP sQ+U.card≤6+n/\
  (∀w∈U,∃a∈(gN n++s).toFinset∪U,
   ∃b∈(gN n++s).toFinset∪U,a<w/\b<w/\a|||b=w):=by
 classical
 obtain⟨U,m,l,q,r⟩:=pP K R z0;let v:=kq (j6 K (R.first++R.bR));let n:=(bI K.bq).length;let y:=1<<<n;let s:=hQ y v;let z:=kO y s v [];obtain⟨d,t⟩:=sZ y s v [] List.nodup_nil
 have u:z.toFinset⊆U:=by
  intro w k;rcases (t w).mp (dT.mp k) with o|⟨p,hp,j,hf⟩;{cases o}
  . apply l;apply dT.mpr;unfold wu
    rw[f3,eO];refine⟨ef.mpr ⟨p,hp,by rcases j with rfl|rfl<;>simp⟩,?_⟩;have e:w∉zK n v:=λhm=>by rw[(yd n v w).mpr hm] at hf;cases hf
    rw[dS.mpr λhc=>e (d8.mp hc)];rfl
 have x:∀w∈U,∃a∈(gN n++s).toFinset∪U,
  ∃b∈(gN n++s).toFinset∪U,a<w/\b<w/\a|||b=w:=by
  intro w k;obtain⟨a,ma,b,mb,la,lb,val⟩:=r w k
  have f:0<a:=by
   by_contra h;have h0:a=0:=by omega
   rw[h0,fP] at val;omega
  have g:0<b:=by
   by_contra h;have h0:b=0:=by omega
   have hz:a|||0=a:=dg λi=>by simp
   rw[h0,hz] at val;omega
  refine⟨a,?_,b,?_,la,lb,val⟩;{rcases eE.mp ma with h1|c;{exact eE.mpr (g3 (dT.mpr (oF f (dT.mp h1))))};{exact eE.mpr (g2 c)}};{rcases eE.mp mb with h1|c;{exact eE.mpr (g3 (dT.mpr (oF g (dT.mp h1))))};{exact eE.mpr (g2 c)}}
 exact⟨U,m,d,u,q,x⟩
lemma wU (R:aJ K qs)(q:S.bU≤6)(z u:Nat)(w:let o:=kq (j6 K (R.first++R.bR))
 let n:=(bI K.bq).length;let t:=1<<<n;let p:=hQ t o
 vV n t p z u (kO t p o [])=false) :
 z<(xO K).card:=by
 by_contra! low;obtain⟨U,s,r,v,_,y⟩:=m4 K R q;have x:=nD _ _ U z (s.trans low) y u _ r v;rw[w] at x;contradiction
end Target.a7
open G4.a8 G4.ad G4.a9
open Target ag
namespace ag
def u6 (p:Nat)(a:aS):=a.1.testBit p&&a.2.testBit p
def it (p n:Nat)(a:aS):=(a.1.testBit p&& !a.1.testBit n)||(a.2.testBit p&& !a.2.testBit n)
lemma BP {y:Y aS}(p n:Nat)(z:∀a∈y,u6 p a=false):(kM p n y).1=false:=by
 induction y with
 |nil=>rfl
 |cons a y x=>rw[kM];have h:=z a (by simp);exact dq.mpr ⟨x (λb w=>z b (by simp[w])),h⟩
lemma yc {w:Y aS}(p n:Nat)(x:∀a∈w,it p n a=false):(kM p n w).2=true:=by
 induction w with
 |nil=>rfl
 |cons a w u=>rw[kM];have h:=x a (by simp);have v:=u (λb t=>x b (by simp[t]));simp only[it,dq,Bool.and_eq_false_imp,Bool.not_eq_false'] at h;have y:(!a.1.testBit p||a.1.testBit n)=true:=(by cases e:a.1.testBit p<;>simp[e,h.1]);have z:(!a.2.testBit p||a.2.testBit n)=true:=(by cases e:a.2.testBit p<;>simp[e,h.2]);simp[y,z,v]
def jh (z:Y aS):Bool:=(List.range 30).all λp=> !iB.testBit p||(z.any (u6 p) && (List.range 30).all λn=>iB.testBit n||z.any (it p n))
lemma o3 {N:Nat}{D:au N}{S:D.aA}(K:aD S){w:Y aS}(v:(aj.v2 K).Perm w):jh w=true:=by
 let r:=(aj.oX K).map (aj.gR K);have jM:=aj.jM K;have y:aY r iB:=aj.ku K;have phys (a:aS) (h:a∈(aj.v2 K).reverse):a∈w:=v.mem_iff.mp (en.mp h);apply e8.mpr;intro p _
 by_cases x:iB.testBit p=true
 . simp only[x,f9,fc,e9];constructor;{by_contra! no;have z (a:aS) (s:a∈(aj.v2 K).reverse):u6 p a=false:=(by apply dS.mpr;intro u;exact no (ed.mpr ⟨a,phys a s,u⟩));have zero:=(nR jM p 0).1 (BP p 0 z);exact dF ((y.zeroAt zero).symm.trans x)}
   . apply e8.mpr;intro n _;by_cases t:iB.testBit n=true;{simp[t]}
     . simp only[dS.mpr t,fc];by_contra! no;have z (a:aS) (s:a∈(aj.v2 K).reverse) : it p n a=false:=(by apply dS.mpr;intro u;exact no (ed.mpr ⟨a,phys a s,u⟩));exact t (y.monoAt ((nR jM p n).2 (yc p n z)) x)
 . simp[dS.mpr x]
def pV:Y Nat:=[2,3,5,6,7,8,12,14,16,18,19,22,23,24,27]
lemma yN:pV.all (λp=>decide (p<30)&&iB.testBit p)=true:=by decide +kernel
lemma Aj:iB<2^30:=by decide
def nT:Nat:=(2^30-1)^^^(iB&&&(2^30-1))
lemma CP (n:Nat):nT.testBit n=(decide (n<30)&& !iB.testBit n):=by simp only[nT,eS,eM,cV];cases decide (n<30)<;>cases iB.testBit n<;>rfl
def sM:Y aS->Nat|[]=>0|a::rs=>(a.1&&&a.2)|||sM rs
lemma CD (p:Nat)(z:Y aS):(sM z).testBit p=z.any (u6 p):=by
 induction z with
 |nil=>simp[sM]
 |cons a z y=>simp[sM,u6,Nat.testBit_or,Nat.testBit_and,y]
def pM (p:Nat):Y aS->Nat
 | []=>nT
 | a::z=>let m:=pM p z;let m:=if a.1.testBit p then m&&&a.1 else m;if a.2.testBit p then m&&&a.2 else m
lemma CL (p n:Nat)(z:Y aS):(pM p z).testBit n=(nT.testBit n&& !(z.any (it p n))):=by
 induction z with
 |nil=>simp[pM]
 |cons a z y=>
  simp only[pM,ff,Bool.not_or,it]
  cases w:a.1.testBit p<;>cases x:a.2.testBit p <;>
   simp[Nat.testBit_and,y] <;>
   cases nT.testBit n<;>cases a.1.testBit n<;>cases a.2.testBit n<;>cases z.any (it p n)<;>rfl
def nN (m a:Nat)(z:Bool):Nat:=if z then m&&&a else m
lemma zG (m a b:Nat)(y z:Bool):nN (nN m a y) b z=nN (nN m b z) a y:=by unfold nN;cases y<;>cases z;{rfl};{rfl};{rfl};{apply dg;intro k;simp only[fY,eM];cases m.testBit k<;>cases a.testBit k<;>cases b.testBit k<;>rfl}
lemma EK (m x a:Nat)(z:Bool):m&&&nN x a z=nN m a z&&&x:=by unfold nN;cases z;{rfl};{apply dg;intro k;simp only[fY,eM];cases m.testBit k<;>cases x.testBit k<;>cases a.testBit k<;>rfl}
lemma DU (m a x:Nat)(z:Bool):nN m a z&&&x=nN (m&&&x) a z:=by unfold nN;cases z;{rfl};{apply dg;intro k;simp only[fY,eM];cases m.testBit k<;>cases a.testBit k<;>cases x.testBit k<;>rfl}
def s9 (p m:Nat):Y aS->Bool
 | []=>m==0
 | a::y=>let z:=nN (nN m a.1 (a.1.testBit p)) a.2 (a.2.testBit p);if z==0 then true else s9 p z y
lemma Fn (p m:Nat)(y:Y aS)(z:m&&&nT=m)(h:m&&&pM p y=0):s9 p m y=true:=by
 induction y generalizing m with
 |nil=>simp only[pM] at h;rw[z] at h;simp[s9,h]
 |cons a y x=>
  unfold s9;dsimp only;split;{rfl}
  . apply x;{rw[DU,DU,z]};{change m&&&nN (nN (pM p y) a.1 (a.1.testBit p)) a.2 (a.2.testBit p)=0 at h;rw[EK,EK,zG] at h;exact h}
lemma Fm {p:Nat}{z:Y aS}(h:pM p z=0):s9 p nT z=true:=Fn p nT z (by apply dg;intro k;simp) (by rw[h];apply dg;intro k;simp)
lemma Fc {w:Y aS}(h:jh w=true):(sM w&&&iB)=iB:=by
 apply dg;intro p;rw[eM];cases y:iB.testBit p;{simp}
 . simp only[fe]
   have v:p<30:=by
    by_contra u
    have x:iB<2^p:=dK Aj (dt (by omega) (by omega));rw[d4 x] at y;cases y
   have z:=e8.mp h p (f1.mpr v);simp only[y,f9,fc,e9] at z;rw[CD];exact z.1
lemma DT {x:Y aS}(h:jh x=true){p:Nat}(v:p∈pV):pM p x=0:=by have z:=e8.mp yN p v;simp only[e9,dU] at z;have y:=e8.mp h p (f1.mpr z.1);simp only[z.2,f9,fc,e9] at y;apply dg;intro n;rw[CL,CP,eg];by_cases w:n<30;{have u:=e8.mp y.2 n (f1.mpr w);cases t:iB.testBit n<;>simp_all};{simp[w]}
def E0 (z:Y aS):Bool:=(sM z&&&iB)==iB&&pV.all (λp=>s9 p nT z)
def EM:Y aS->Nat
 | []=>0
 | a :: z=>lor (land a.1 a.2) (EM z)
lemma Aq:∀z,EM z=sM z
 | []=>rfl
 | a :: z=>by unfold EM sM;rw[Aq z];rfl
def sX (z m:Nat):Y aS->Bool
 | []=>beq m 0
 | a :: w=>let x:=match beq (land a.1 z) 0 with|true=>m|false=>land m a.1;let y:=match beq (land a.2 z) 0 with|true=>x|false=>land x a.2;match beq y 0 with|true=>true|false=>sX z y w
lemma uo (p:Nat):∀(m:Nat) (z:Y aS),sX (shiftLeft 1 p) m z=s9 p m z
 | m,[]=>by unfold sX s9;apply eP.mpr;simp[Nat.beq_eq]
 | m,a :: z=>by
  unfold sX s9 nN;dsimp only;rw[G4.ad.gB,G4.ad.gB];have u:(match !a.1.testBit p with|true=>m|false=>land m a.1)=(if a.1.testBit p then m&&&a.1 else m):=(by cases a.1.testBit p<;>rfl);rw[u];have v:(match !a.2.testBit p with|true=>(if a.1.testBit p then m&&&a.1 else m)|false=>land (if a.1.testBit p then m&&&a.1 else m) a.2)=(if a.2.testBit p then (if a.1.testBit p then m&&&a.1 else m)&&&a.2 else (if a.1.testBit p then m&&&a.1 else m)):=(by cases a.2.testBit p<;>rfl);rw[v];generalize w:(if a.2.testBit p then (if a.1.testBit p then m&&&a.1 else m)&&&a.2 else (if a.1.testBit p then m&&&a.1 else m))=m';rw[uo p m' z]
  cases x:beq m' 0
  . have y:(m'==0)=false:=dx.mpr λh=>by rw[h] at x;cases x
    rw[y];rfl
  . rw[fR.mp x];rfl
def y3:Y Nat:=[4,8,32,64,256,4096,262144,16777216,134217728]
def xY:Y Nat:=[2,3,5,6,8,12,18,24,27]
lemma xZ:y3=xY.map (shiftLeft 1):=rfl
lemma x6:xY.all (λp=>pV.contains p)=true:=by decide
def tN (z:Y aS):Bool:=match beq (land (EM z) iB) iB with | false=>false | true=>y3.all (λy=>sX y nT z)
lemma uq {z:Y aS}(h:E0 z=true):tN z=true:=by unfold E0 at h;rw[e9,fT,e8] at h;unfold tN;rw[Aq];change (match beq (sM z&&&iB) iB with|false=>false|true=>_)=true;rw[fR.mpr h.1];dsimp only;rw[xZ,e8];intro w y;obtain⟨p,x,rfl⟩:=fp.mp y;rw[uo];exact h.2 p (d8.mp (e8.mp x6 p x))
def jS:Y Nat:=[0,128,136,160,168,170,192,200,204,224,232,234,236,238,240,248,250,252,254]
def uC (a b c:Bool):Nat:=a.toNat+2*b.toNat+4*c.toNat
def pT (k a b c:Nat):Nat:=
 let all:=a|||b|||c;let x:=all^^^a;let y:=all^^^b;let z:=all^^^c
 (if k.testBit 1 then a&&&y&&&z else 0) |||
 (if k.testBit 2 then x&&&b&&&z else 0) |||
 (if k.testBit 3 then a&&&b&&&z else 0) |||
 (if k.testBit 4 then x&&&y&&&c else 0) |||
 (if k.testBit 5 then a&&&y&&&c else 0) |||
 (if k.testBit 6 then x&&&b&&&c else 0) |||
 (if k.testBit 7 then a&&&b&&&c else 0)
lemma i6 (k a b c p:Nat)(z:k.testBit 0=false):(pT k a b c).testBit p=k.testBit (uC (a.testBit p) (b.testBit p) (c.testBit p)):=by have I (i v:Nat):(if k.testBit i then v else 0).testBit p=(k.testBit i&&v.testBit p):=(by cases k.testBit i<;>simp);unfold pT;simp only[f0,I,eM,eS];cases a.testBit p<;>cases b.testBit p<;>cases c.testBit p<;>simp[uC,z]
lemma Bg:jS.all (λk=> !k.testBit 0)=true:=by decide
lemma wc:jS.all (λi=>jS.all (λj=> jS.contains (i|||j)&&jS.contains (i&&&j)))=true:=by decide +kernel
lemma ny {k:Nat}(h:k∈jS):k.testBit 0=false:=by simpa using e8.mp Bg k h
lemma De (a b c:Bool):Nat.testBit 170 (uC a b c)=a:=by cases a<;>cases b<;>cases c<;>decide
lemma Dd (a b c:Bool):Nat.testBit 204 (uC a b c)=b:=by cases a<;>cases b<;>cases c<;>decide
lemma Dc (a b c:Bool):Nat.testBit 240 (uC a b c)=c:=by cases a<;>cases b<;>cases c<;>decide
lemma BO {w a b c:Nat}(h:aY [a,b,c] w):∃k∈jS,pT k a b c=w:=by
 induction h with
 |zero=>refine⟨0,by decide,?_⟩;simp[pT]
 | prev z=>simp only[f7,eG,or_false] at z;rcases z with rfl|rfl|rfl;{refine⟨170,by decide,dg λp=>?_⟩;rw[i6 _ _ _ _ _ (by decide)];exact De _ _ _};{refine⟨204,by decide,dg λp=>?_⟩;rw[i6 _ _ _ _ _ (by decide)];exact Dd _ _ _};{refine⟨240,by decide,dg λp=>?_⟩;rw[i6 _ _ _ _ _ (by decide)];exact Dc _ _ _}
 | join _ _ x y=>obtain⟨i,u,rfl⟩:=x;obtain⟨j,v,rfl⟩:=y;have z:=d8.mp (dh.mp (e8.mp (e8.mp wc i u) j v)).1;refine⟨i|||j,z,dg λp=>?_⟩;simp only[f0,i6 _ _ _ _ _ (ny z),i6 _ _ _ _ _ (ny u),i6 _ _ _ _ _ (ny v)]
 | meet _ _ x y=>obtain⟨i,u,rfl⟩:=x;obtain⟨j,v,rfl⟩:=y;have z:=d8.mp (dh.mp (e8.mp (e8.mp wc i u) j v)).2;refine⟨i&&&j,z,dg λp=>?_⟩;simp only[eM,i6 _ _ _ _ _ (ny z),i6 _ _ _ _ _ (ny u),i6 _ _ _ _ _ (ny v)]
def xM:Y Nat->Y Nat
 | a::b::c::_=>(jS.map (λk=>pT k a b c)).eraseDups
 | xs=>jn xs
lemma tS {z:Y Nat}(y:z.length≤3){w:Nat}(h:aY z w):w∈xM z:=by rcases z with _|⟨a,_|⟨b,_|⟨c,s⟩⟩⟩;{exact uD (by decide) h};{exact uD (by simp) h};{exact uD (by simp) h};{have empty:s=[]:=List.length_eq_zero_iff.mp (by simp only[ep] at y;omega);subst s;obtain⟨k,x,v⟩:=BO h;simpa[xM] using (fp.mpr ⟨k,x,v⟩:w∈jS.map (λk=>pT k a b c))}
def kQ (p z:Nat):Y Nat->Nat
 | []=>z
 | w::y=>if w.testBit p then w&&&kQ p z y else kQ p z y
lemma t8 {p n z:Nat}{y:Y Nat}(h:(kQ p z y).testBit n=true):z.testBit n=true/\∀w∈y,w.testBit p=true->w.testBit n=true:=by
 induction y with
 |nil=>exact⟨h,by simp⟩
 |cons w y t=>cases v:w.testBit p;{simp[kQ,v] at h;obtain⟨u,x⟩:=t h;exact⟨u,by simpa[v] using x⟩};{simp[kQ,v] at h;obtain⟨u,x⟩:=t h.2;exact⟨u,by simpa[v,h.1] using x⟩}
def CZ (z:Y Nat)(y:Nat)(x:Y Nat):Bool:=z.any λp=>kQ p y x !=0
lemma qn {s:Y Nat}{z t:Nat}(v:∀p∈s,t.testBit p=true)(u:∀n,z.testBit n=true->t.testBit n=false){x:Y Nat}(w:CZ s z x=true):¬aY x t:=by
 intro y;obtain⟨p,q,h⟩:=ed.mp w;have r:kQ p z x≠0:=by simpa using h
 obtain⟨n,o⟩:∃n,(kQ p z x).testBit n=true:=by by_contra! no;exact r (dg λi=>by simpa using no i)
 obtain⟨m,all⟩:=t8 o;exact dF ((u n m).symm.trans (y.monoAt all (v p q)))
def BK:Y aS->Y (Y Nat)
 | []=>[[]]
 | (a,b)::x=>(BK x).flatMap λy=>let us:=xM y;let z:=us.flatMap λu=>us.map λv=>(a|||u)&&&(b|||v);z.eraseDups.map (·::y)
lemma CU {t:Y aS}{r:Y Nat}(g:aZ t r)(w:t.length≤4):r∈BK t:=by
 induction g with
 |nil=>simp[BK]
 | @gate old s a b u v z o p n=>
  have q:s.length≤3:=(by rw[z.length_eq];simp only[ep] at w;omega);refine ef.mpr ⟨s,n (by simp only[ep] at w;omega),?_⟩;apply fp.mpr;refine⟨(a|||u)&&&(b|||v),?_,rfl⟩
  simpa using (ef.mpr ⟨u,tS q o,fp.mpr ⟨v,tS q p,rfl⟩⟩ :
   (a|||u)&&&(b|||v)∈(xM s).flatMap (λx=>(xM s).map (λy=>(a|||x)&&&(b|||y))))
def DI (a b:Nat)(x:Y Nat)(z:Nat)(y:Y Nat):Bool:=x.any λp=>
   let c:=kQ p z y;let c1:=if a.testBit p then c&&&a else c;(if b.testBit p then c1&&&b else c1) !=0
lemma yJ {a b:Nat}{d:Y Nat}{y t:Nat}(j:∀p∈d,t.testBit p=true)(g:∀n,y.testBit n=true->t.testBit n=false){s:Y Nat}{u v:Nat}(lu:aY s u)(rv:aY s v)(k:DI a b d y s=true):¬aY (((a|||u)&&&(b|||v))::s) t:=by
 intro r;obtain⟨p,hp,h⟩:=ed.mp k;have ne:(let c:=kQ p y s;let c1:=if a.testBit p then c&&&a else c;if b.testBit p then c1&&&b else c1)≠0:=by simpa using h
 obtain⟨n,z⟩:∃n,(let c:=kQ p y s;let c1:=if a.testBit p then c&&&a else c;if b.testBit p then c1&&&b else c1).testBit n=true:=by by_contra! no;exact ne (dg λi=>by simpa using no i)
 have f:(kQ p y s).testBit n=true:=(by dsimp only at z;by_cases o:a.testBit p=true<;>by_cases q:b.testBit p=true<;>simp[o,q,Nat.testBit_and] at z;{exact z.1.1};{exact z.1};{exact z.1};{exact z});obtain⟨cE,all⟩:=t8 f;have l:∀w∈((a|||u)&&&(b|||v))::s,w.testBit p=true->w.testBit n=true:=(by intro w hw x;rcases f7.mp hw with rfl|m;{simp only[eM,f0,e9,eN] at x ⊢;constructor;{by_cases o:a.testBit p=true;{left;dsimp only at z;by_cases q:b.testBit p=true<;>simp[o,q,Nat.testBit_and] at z;{exact z.1.2};{exact z.2}};{right;exact lu.monoAt all (x.1.elim (λe=>absurd e o) id)}};{by_cases q:b.testBit p=true;{left;dsimp only at z;by_cases o:a.testBit p=true<;>simp[o,q,Nat.testBit_and] at z;{exact z.2};{exact z.2}};{right;exact rv.monoAt all (x.2.elim (λe=>absurd e q) id)}}};{exact all w m x});exact dF ((g n cE).symm.trans (r.monoAt l (j p hp)))
def Fb (a b:Nat)(v:Y Nat)(z:Nat)(w:Y Nat):Bool:=DI a b v z w ||
 (let us:=xM w;let s:=(us.map (a|||·)).eraseDups;let u:=(us.map (b|||·)).eraseDups
  s.all λx=>u.all λy=>CZ v z ((x&&&y)::w))
lemma zy {a b:Nat}{l:Y Nat}{o t:Nat}(r:∀p∈l,t.testBit p=true)(q:∀n,o.testBit n=true->t.testBit n=false){x:Y Nat}(y:x.length≤3){u v:Nat}(k:aY x u)(m:aY x v)(s:Fb a b l o x=true):¬aY (((a|||u)&&&(b|||v))::x) t:=by unfold Fb at s;rcases dw.mp s with w|z;{exact yJ r q k m w};{dsimp only at z;have i:(a|||u)∈((xM x).map (a|||·)).eraseDups:=(by simpa using fp.mpr ⟨u,tS y k,rfl⟩);have j:(b|||v)∈((xM x).map (b|||·)).eraseDups:=(by simpa using fp.mpr ⟨v,tS y m,rfl⟩);exact qn r q (e8.mp (e8.mp z _ i) _ j)}
def q1 (t w:Nat)(y:Y aS):Bool:=let all:=2^w-1;let z:=all&&&(all^^^t);let x:=(List.range w).filter λp=>t.testBit p;match y with | []=>CZ x z [] | (a,b)::bR=>decide (bR.length≤3)&&(BK bR).all (Fb a b x z)
lemma tA {t q:Nat}{r:Y aS}(y:q1 t q r=true){l:Y Nat}(jM:aZ r l):¬aY l t:=by
 have w:∀n,((2^q-1)&&&((2^q-1)^^^t)).testBit n=true->t.testBit n=false:=by intro n h;generalize i:2^q-1=m at h;simp only[eM,eS] at h;revert h;cases m.testBit n<;>cases t.testBit n<;>decide
 cases jM with
 |nil=>exact qn (t:=t) (λp o=>(eO.mp o).2) w y
 | @gate old s a b u v x j k=>unfold q1 at y;dsimp only at y;have z:=dh.mp y;exact zy (λp o=>(eO.mp o).2) w (by rw[x.length_eq];exact dW z.1) j k (e8.mp z.2 s (CU x (by have:=dW z.1;omega)))
end ag
namespace Target.a7
open G4 G4.a9 G4.ad G4.a8 Target
def wO (m:aN)(z:Y aF):Bool:=z.all λc=>(List.range (bI m).length).any λv=>G4.ad.hD v c
set_option maxHeartbeats 1000000 in
lemma iW {N:Nat}{D:au N}{S:D.aA}(K:aD S)(z:S.bU≤6):qY (ip K z) (tj (bI K.bq).length (kW K.bq true) (kW K.bq false) K.bo.bi):=by
 let u:=K.bo.bj;let x (v:K.bJ):=t5 K z v;let G:=kW K.bq true;let Z:=kW K.bq false;have n (a b:K.bJ) (h:nY G a.val b.val=true):S.c9 (u a) (u b):=(K.bo.yV a b).mp (K.D8 (gH:=true) (v:=a) (w:=b) h);have q (a b:K.bJ) (h:nY Z a.val b.val=true):¬S.c9 (u a) (u b):=(by intro e;have y:=(K.bo.yV a b).mpr e;rw[K.D8 (gH:=false) (v:=a) (w:=b) h] at y;contradiction)
 have t:=rh S u K.bo.cWrR K.bo.cC
  x G Z K.bo.bi 6 n q K.bo.Ag z
 intro c o;obtain⟨r,s,p⟩:=t c o;exact⟨r,s,⟨p.left,p.right,p.forbidsLeft,p.forbidsRight⟩⟩
def C3:Y (Y ag.aS×Y Nat):=[([(16519104,34087042),(150994888,289739903),(153616383,1058029828),(167768703,545392672)],[190,167]),([(16773120,272696336),(51130623,150994888),(153616383,1058029828),(167550975,545392672)],[193,161]),([(17301503,68174084),(34087042,150769608),(150994888,289739903),(167768703,1065486368)],[827,190,737]),([(17301503,68174084),(51130623,150994888),(150991368,272696336),(167550975,1065486368)],[821,193,731])]
def C2:Y (Y ag.aS×Y Nat):=[([(33300479,545392672),(51130623,150994888),(150991368,272696336),(153616383,1058029828)],[193,161]),([(33550463,545392672),(34087042,150769608),(150994888,289739903),(153616383,1058029828)],[190,167]),([(51130623,1073631204),(100422015,835133439),(136573448,1062557055)],[240,595]),([(51130623,1073631204),(100422015,835190783),(136573448,1061491839)],[595,240])]
def C1:Y (Y ag.aS×Y Nat):=[([(100422015,596637951),(136351688,1058828799),(289739903,1073740068)],[508,694]),([(100422015,596639743),(136351688,1057763583),(289739903,1073740068)],[694,508])]
def C7:Y (Y ag.aS×Y Nat):=[([(51130623,1073614816),(83640580,835133439),(136573448,1062557055)],[595,1296]),([(51130623,1073614816),(83640580,835190783),(136573448,1061491839)],[595,1296])]
def C6:Y (Y ag.aS×Y Nat):=[([(51130623,1073631204),(83640580,835133439),(136573448,1062557055)],[595,1296]),([(51130623,1073631204),(83640580,835190783),(136573448,1061491839)],[595,1296])]
def C5:Y (Y ag.aS×Y Nat):=[([(83640580,596637951),(136351688,1058828799),(289739903,1073739808)],[388,1296]),([(83640580,596637951),(136351688,1058828799),(289739903,1073740068)],[388,1296])]
def C4:Y (Y ag.aS×Y Nat):=[([(83640580,596639743),(136351688,1057763583),(289739903,1073739808)],[388,1296]),([(83640580,596639743),(136351688,1057763583),(289739903,1073740068)],[388,1296])]
def Cb:Y ag.aS×Y Nat:=([(34087042,687865832),(83640580,545394656),(153612927,1058029828),(289739903,687865832)],[190,223,670,1296])
def Ca:Y ag.aS×Y Nat:=([(34087042,754974700),(83640580,545394656),(153612927,1058029828),(289739903,754974700)],[190,223,670,1296])
def C9:Y ag.aS×Y Nat:=([(51130623,687865832),(83640580,545519648),(153395199,1058029828),(272696336,687865832)],[163,490,583,1296])
def C8:Y ag.aS×Y Nat:=([(51130623,754974700),(83640580,545519648),(153395199,1058029828),(272696336,754974700)],[163,490,583,1296])
def ld:Y (Y ag.aS×Y Nat):=C3++C2++C1++C7++C6++C5++C4++[Cb,Ca,C9,C8]
def zQ (z:Y ag.aS):Bool:=ld.any (λe=>e.1==z)
def sc (z:Y ag.aS)(y:Nat):Bool:=
 if y==1296 then ag.q1 iB 30 z.reverse
 else ag.tY z.reverse y
def se (e:Y ag.aS×Y Nat):Bool:=e.1.permutations'.all λz=>e.2.any (sc z)
lemma so {N:Nat}{D:au N}{S:D.aA}(K:aD S){v:Y ag.aS}(s:(aj.v2 K).Perm v)(o:zQ v=true)(ou:ld.all se=true):False:=by
 obtain⟨e,l,k⟩:=ed.mp o;have u:e.1=v:=fT.mp k;have y:aj.v2 K∈e.1.permutations':=List.mem_permutations'.mpr (by simpa only [u] using s);have r:=e8.mp (e8.mp ou e l) _ y;obtain⟨w,_,n⟩:=ed.mp r
 by_cases z:w=1296
 . have x:ag.q1 iB 30 (aj.v2 K).reverse=true:=by
    simpa[sc,z] using n
   exact ag.tA x (aj.jM K) (aj.ku K)
 have t:ag.tY (aj.v2 K).reverse w=true:=(by simpa[sc,z] using n);simp only[ag.tY,e9,dX] at t;obtain⟨⟨q,p⟩,kM⟩:=t
 have m:=(aj.ku K).monoAt
  ((ag.nR (aj.jM K) (w/30) (w % 30)).2 kM) q
 exact dF (p.symm.trans m)
lemma zZ:C3.all se=true:=by decide +kernel
lemma zY:C2.all se=true:=by decide +kernel
lemma zX:C1.all se=true:=by decide +kernel
lemma A3:C7.all se=true:=by decide +kernel
lemma A2:C6.all se=true:=by decide +kernel
lemma A1:C5.all se=true:=by decide +kernel
lemma A0:C4.all se=true:=by decide +kernel
lemma A7:se Cb=true:=by decide +kernel
lemma A6:se Ca=true:=by decide +kernel
lemma A5:se C9=true:=by decide +kernel
lemma A4:se C8=true:=by decide +kernel
lemma aOC:ld.all se=true:=by simp only[ld,List.all_append,fk,List.all_nil,Bool.and_self,zZ,zY,zX,A3,A2,A1,A0,A7,A6,A5,A4]
end Target.a7
namespace EB
abbrev iV:=Nat×Nat
abbrev kh:=Nat×Nat
def kK (x:Y kh)(z:Nat):Y Nat:=match x with | []=>[0] | (i,v)::rest=>let y:=kK rest z;if z.testBit i then y++y.map (·|||v) else y
lemma wG (z:Y kh)(f:Nat):0∈kK z f:=by
 induction z with
 |nil=>simp[kK]
 |cons e x y=>rcases e with⟨i,v⟩;simp only[kK];split;{exact dk _ y};{exact y}
lemma sK (e:kh){z:Y kh}{f w:Nat}(h:w∈kK z f):w∈kK (e::z) f:=by rcases e with⟨i,v⟩;simp only[kK];split;{exact dk _ h};{exact h}
lemma EJ {es:Y kh}{i v f w:Nat}(z:f.testBit i=true)(h:w∈kK es f):w|||v∈kK ((i,v)::es) f:=by simp only[kK,z,fY,eQ,fp];exact g2 ⟨w,h,rfl⟩
lemma GV (p:Y kh){f g x y:Nat}(a:x∈kK p f)(j:y∈kK p g):x|||y∈kK p (f|||g):=by
 induction p generalizing x y with
 |nil=>simp_all [kK]
 |cons e p o=>rcases e with⟨i,v⟩;have z {s w:Nat} (h:w∈kK ((i,v)::p) s) : w∈kK p s\/∃q∈kK p s,s.testBit i=true/\w=q|||v:=(by simp only[kK] at h;split at h;{rename_i b;rcases eQ.mp h with r|l;{exact g3 r};{obtain⟨q,m,rfl⟩:=fp.mp l;exact g2 ⟨q,m,b,rfl⟩}};{exact g3 h});rcases z a with r|⟨u,k,c,rfl⟩;{rcases z j with t|⟨w,n,d,rfl⟩;{exact sK _ (o r t)};{rw[<- fx];exact EJ (by simp[Nat.testBit_or,d]) (o r n)}};{rcases z j with t|⟨w,n,d,rfl⟩;{have e:(u|||v)|||y=(u|||y)|||v:=(by ac_rfl);rw[e];exact EJ (by simp[Nat.testBit_or,c]) (o k t)};{have e:(u|||v)|||(w|||v)=(u|||w)|||(v|||v):=(by ac_rfl);rw[e,fO];exact EJ (by simp[Nat.testBit_or,c]) (o k n)}}
lemma z8 {x:Y kh}{i v f:Nat}(y:(i,v)∈x)(t:f.testBit i=true):v∈kK x f:=by
 induction x with
 |nil=>simp at y
 |cons e z u=>rcases f7.mp y with s|w;{subst e;simpa using EJ (es:=z) (v:=v) t (wG z f)};{exact sK _ (u w)}
lemma w6 {z:Y kh}{i v f w:Nat}(y:(i,v)∈z)(u:f.testBit i=true)(x:w∈kK z f):w|||v∈kK z f:=by simpa using GV z x (z8 y u)
def qo (y:Nat->Nat)(z:Y kh)(f:Nat):Y Nat:=((kK z f).map (λx=>y f|||x)).dedup
def jG (w:Nat->Nat)(u:Y iV)(z:Y kh)(v:Y Nat):Y Nat:=(0::v++u.flatMap (λ(a,b)=> (qo w z a).flatMap λx=>(qo w z b).map λy=>x&&&y)).dedup
lemma pX (p bW os bs):0∈jG p bW os bs:=by simp[jG]
lemma qB {p bW os bs v}(h:v∈bs):v∈jG p bW os bs:=by simp[jG,h]
lemma l7 {p bW os bs a b x y}(h:(a,b)∈bW)(w:x∈qo p os a)(z:y∈qo p os b):x&&&y∈jG p bW os bs:=by apply f3.mpr;apply di;apply d9;exact ef.mpr ⟨(a,b),h,ef.mpr ⟨x,w,fp.mpr ⟨y,z,rfl⟩⟩⟩
structure aR where
 cg:Y kh
 cL:Y Nat
def rU (p:Nat->Nat)(bW:Y iV)(s:aR)(y z:Nat):Prop:=if y=0 then z∈jG p bW s.cg s.cL else z∈qo p s.cg y
inductive Step (p:Nat->Nat) (n:Nat) (bW:Y iV):aR->aR->Prop where
 | combine {s x y} (op : Bool) : x∈jG p bW s.cg s.cL →
   y∈jG p bW s.cg s.cL ->
   (if op then x|||y else x&&&y)∉jG p bW s.cg s.cL ->
   Step p n bW s ⟨s.cg,(if op then x|||y else x&&&y)::s.cL⟩
 | inject {s i v} : v∈jG p bW s.cg s.cL → v≠0 → i < n →
   (i,v)∉s.cg->Step p n bW s ⟨(i,v)::s.cg,s.cL⟩
inductive Path (p:Nat->Nat) (n:Nat) (bW:Y iV):aR->Nat->Prop where
 | start : Path p n bW ⟨[],[]⟩ 0
 | advance {a b cost} : Path p n bW a cost → Step p n bW a b →
   Path p n bW b (cost+1)
lemma tV {p es f x}(e:kh)(h:x∈qo p es f):x∈qo p (e::es) f:=by obtain⟨q,m,rfl⟩:=fp.mp (f3.mp h);exact f3.mpr (fp.mpr ⟨q,sK _ m,rfl⟩)
lemma s7 {p bW}{t u:Y kh}{b1 b2:Y Nat}{v:Nat}(q:∀x∈b1,x∈b2)(w:∀f x,x∈qo p t f->x∈qo p u f)(h:v∈jG p bW t b1):v∈jG p bW u b2:=by
 rcases f7.mp (f3.mp h) with rfl|h
 . exact pX _ _ _ _
 rcases eQ.mp h with z|h
 . exact qB (q _ z)
 obtain⟨⟨a,b⟩,m,h⟩:=ef.mp h;obtain⟨x,r,h⟩:=ef.mp h;obtain⟨y,s,rfl⟩:=fp.mp h;exact l7 m (w _ _ r) (w _ _ s)
lemma Step.yc {p n bW s s' f v}(h:Step p n bW s s'):rU p bW s f v->rU p bW s' f v:=by
 cases h with
 | combine x u w y=>by_cases z:f=0<;>simp only[rU,z,fY,fX];{exact s7 (λ_ m=>di _ m) (λ_ _ m=>m)};{exact id}
 | inject t r q y=>by_cases z:f=0<;>simp only[rU,z,fY,fX];{exact s7 (λ_ m=>m) (λ_ _ m=>tV _ m)};{exact tV _}
def Update (p:Nat->Nat)(n:Nat)(bW:Y iV)(s y:aR)(z:Prop):Prop:=y=s\/z/\Step p n bW s y
lemma AU {p:Nat->Nat}{s:aR}{a b x y}(z:p (a|||b)=p a|||p b)(q:x∈qo p s.cg a)(r:y∈qo p s.cg b):x|||y∈qo p s.cg (a|||b):=by
 obtain⟨u,t,rfl⟩:=fp.mp (f3.mp q);obtain⟨v,w,rfl⟩:=fp.mp (f3.mp r);apply f3.mpr;refine fp.mpr ⟨u|||v,GV _ t w,?_⟩;rw[z]
 ac_rfl
lemma xH {p n bW}{s:aR}{x y:Nat}(u:Bool)(r:x∈jG p bW s.cg s.cL)(t:y∈jG p bW s.cg s.cL):let z:=if u then x|||y else x&&&y
 ∃s',Update p n bW s s' (x≠0/\y≠0)/\z∈jG p bW s'.cg s'.cL:=by
 dsimp only
 by_cases v:(if u then x|||y else x&&&y)∈jG p bW s.cg s.cL
 . exact⟨s,g3 rfl,v⟩
 have w:x≠0/\y≠0:=(by have o:=pX p bW s.cg s.cL;constructor;{intro q;subst x;cases u<;>simp_all};{intro q;subst y;cases u<;>simp_all});exact⟨_,g2 ⟨w,.combine u r t v⟩,qB (dE ..)⟩
lemma GF {p n bW}{s:aR}{f x y i:Nat}(r:i<n)(t:f.testBit i=true)(u:x∈qo p s.cg f)(o:y∈jG p bW s.cg s.cL):∃s',Update p n bW s s' (y≠0)/\x|||y∈qo p s'.cg f:=by
 by_cases z:y=0
 . exact⟨s,g3 rfl,by simpa[z] using u⟩
 obtain⟨q,v,rfl⟩:=fp.mp (f3.mp u);by_cases w:(i,y)∈s.cg;{refine⟨s,g3 rfl,f3.mpr (fp.mpr ⟨q|||y,w6 w t v,?_⟩)⟩;exact (fx ..).symm}
 . refine⟨_,g2 ⟨z,.inject o z r w⟩,f3.mpr (fp.mpr
    ⟨q|||y,EJ t v,?_⟩)⟩
   exact (fx ..).symm
open Finset
lemma Ah {N:Nat}(p:Nat->Nat)(n:Nat)(bW:Y iV)(u v:Fin N->Nat)(x:O (Fin N))(advance:∀w (s:aR),(∀j<w,rU p bW s (u j) (v j))->∃g,Update p n bW s g (w∈x)/\rU p bW g (u w) (v w)):∃s k,Path p n bW s k/\k≤x.card/\∀w,rU p bW s (u w) (v w):=by
 classical
 have l (t:Nat) (ht:t≤N) :
  ∃(s:aR) (z:O (Fin N)),Path p n bW s z.card/\z⊆x/\
   (∀j∈z,j.val<t)/\∀w:Fin N,w.val<t->rU p bW s (u w) (v w):=by
  induction t with
  |zero=>
   exact⟨⟨[],[]⟩,∅,by simpa using (Path.start (p:=p) (n:=n) (bW:=bW)),
    empty_subset _,by simp,by simp⟩
  |succ t ih=>
   let w:Fin N:=⟨t,by omega⟩;obtain⟨s,z,o,y,r,q⟩:=ih (by omega);obtain⟨g,h,a⟩:=advance w s (λj lt=>q j lt);have m (f:∀j:Fin N,j.val<t->rU p bW g (u j) (v j)) : ∀j:Fin N,j.val<t+1->rU p bW g (u j) (v j):=(by intro j lt;by_cases e:j=w;{simpa[e] using a};{apply f j;have ne:j.val≠t:=λeq=>e (g1 eq);omega});rcases h with rfl|⟨d,step⟩;{exact⟨_,z,o,y,λj c=>(r j c).trans (eu _),m q⟩}
   . have i:w∉z:=λa=>Nat.lt_irrefl t (r w a)
     refine⟨g,insert w z,by rw[gq i];exact .advance o step,
      insert_subset d y,?_,m (λj c=>step.yc (q j c))⟩
     intro j c;rcases dY.mp c with rfl|b;{exact eu _};{exact (r j b).trans (eu _)}
 obtain⟨s,z,o,y,_,done⟩:=l N le_rfl;exact⟨s,z.card,o,gn y,λw=>done w w.isLt⟩
def nO (z:Y Nat)(w:Nat):Nat:=match z with | []=>0 | b::bs=>(if w.testBit b then 1 else 0)+2*nO bs w
lemma y7 (z:Y Nat):nO z 0=0:=by
 induction z with
 |nil=>rfl
 |cons b x y=>simp[nO,y]
lemma Aa (x y i:Nat)(v:x≤1):(x+2*y).testBit i=match i with|0=>decide (x=1)|k+1=>y.testBit k:=by
 cases i with
 |zero=>have z:(x+2*y) % 2=x:=(by omega);rw[eB,z]
 |succ k=>rw[ew];have w:(x+2*y)/2=y:=(by omega);rw[w]
lemma AM (z:Y Nat)(a b:Nat):nO z (a|||b)=nO z a|||nO z b:=by
 induction z with
 |nil=>simp[nO]
 |cons c x y=>
  apply dg;intro i;simp only[nO,f0,y]
  rw[Aa _ _ _ (by split<;>omega),
   Aa _ _ _ (by split<;>omega),
   Aa _ _ _ (by split<;>omega)]
  cases i with
  |zero=>cases a.testBit c<;>cases b.testBit c<;>rfl
  |succ k=>simp[Nat.testBit_or]
lemma zg (z:Y Nat)(a b:Nat):nO z (a&&&b)=nO z a&&&nO z b:=by
 induction z with
 |nil=>simp[nO]
 |cons c x y=>
  apply dg;intro i;simp only[nO,eM,y]
  rw[Aa _ _ _ (by split<;>omega),
   Aa _ _ _ (by split<;>omega),
   Aa _ _ _ (by split<;>omega)]
  cases i with
  |zero=>cases a.testBit c<;>cases b.testBit c<;>rfl
  |succ k=>simp[Nat.testBit_and]
lemma te (a z:Nat):(1<<<a).testBit z=decide (a=z):=by rw[eo,fK,dy]
lemma Dg {k x i:Nat}(z:x<2^k)(y:k≤ i):x.testBit i=false:=by exact d4 (dK z (dt (by omega) y))
def oM (bW:Y iV):Y Nat:=(bW.flatMap λr=>[r.1,r.2]).dedup
lemma lf {z:Y iV}{a b:Nat}(h:(a,b)∈z):a∈oM z:=f3.mpr (ef.mpr ⟨(a,b),h,by simp⟩)
lemma BF {z:Y iV}{a b:Nat}(h:(a,b)∈z):b∈oM z:=f3.mpr (ef.mpr ⟨(a,b),h,by simp⟩)
def Dh (y:Y Nat)(z:Nat):Nat:=y.foldl (λm x=>m|||(1<<<x)) z
lemma F7 {w:Y Nat}{y z:Nat}:(Dh w y).testBit z=true<->z∈w\/y.testBit z=true:=by
 induction w generalizing y with
 |nil=>simp[Dh]
 |cons h t u=>
  simp only[Dh,eR];rw[show t.foldl (λm x=>m|||(1<<<x)) (y|||(1<<<h))=Dh t (y|||(1<<<h)) from rfl];rw[u,f0,eN,te,dU];constructor;{rintro (v|(ha|rfl));{exact g3 (di _ v)};{exact g2 ha};{exact g3 (dE ..)}}
  . rintro (hm|ha);{rcases f7.mp hm with rfl|v;{exact g2 (g2 rfl)};{exact g3 v}};{exact g2 (g3 ha)}
def nP (z:Y Nat):Nat:=Dh z 0
lemma m6 {y:Y Nat}{z:Nat}:(nP y).testBit z=true<->z∈y:=by simp[nP,F7]
abbrev aM:=Nat×Y Nat
def js (p:Nat->Nat)(z:Y iV)(s:aR):aM:=(nP (jG p z s.cg s.cL), (oM z).map λf=>nP (qo p s.cg f))
def mZ:Y Nat->Y Nat->Nat->Nat
 | f::y,w::z,k=>match beq f k with|true=>w|false=>mZ y z k
 | _,_,_=>0
lemma tO (z:Y Nat)(g:Nat->Nat){k:Nat}(w:k∈z):mZ z (z.map g) k=g k:=by
 induction z with
 |nil=>simp at w
 |cons f x v=>
  simp only[f8,mZ];by_cases e:f=k;{subst e;simp}
  . have u:beq f k=false:=dS.mpr λh=>e (fR.mp h);rw[u];rcases f7.mp w with rfl|y;{exact absurd rfl e};{exact v y}
def il (a:aM)(v:Nat):aM:=(a.1|||(1<<<v),a.2)
def oz:Nat->Nat->Nat->Y Nat
 | 0,_,_=>[]
 | k + 1,i,m=>
  match beq m 0 with
  |true=>[]
  |false=>let r:=oz k (Nat.add i 1) (shiftRight m 1);match beq (land m 1) 0 with | true=>r | false=>i::r
lemma qG:∀(k i m x:Nat),x∈oz k i m<->i≤x/\x< i+k/\m.testBit (x-i)=true
 | 0,i,_,x=>by simp[oz];omega
 | k + 1,i,m,x=>by
  unfold oz;dsimp only
  cases v:beq m 0
  . have u:beq (land m 1) 0= !m.testBit 0:=G4.ad.gB m 0;rw[u];cases r:m.testBit 0;{simp only[f4];rw[show oz k (Nat.add i 1) (shiftRight m 1)=oz k (i+1) (m>>>1) from rfl,qG k (i+1) (m>>>1) x];constructor;{rintro⟨s,t,y⟩;rw[cZ] at y;have z:1+(x-(i+1))=x-i:=(by omega);rw[z] at y;exact⟨by omega,by omega,y⟩};{rintro⟨s,t,y⟩;have q:x≠i:=(by intro h;subst h;simp[r] at y);refine⟨by omega,by omega,?_⟩;rw[cZ];have z:1+(x-(i+1))=x-i:=(by omega);rwa[z]}}
    . simp only[f9];rw[f7,show oz k (Nat.add i 1) (shiftRight m 1)=oz k (i+1) (m>>>1) from rfl,qG k (i+1) (m>>>1) x];constructor;{rintro (rfl|⟨s,t,y⟩);{exact⟨fN _,by omega,by simpa using r⟩};{rw[cZ] at y;have z:1+(x-(i+1))=x-i:=(by omega);rw[z] at y;exact⟨by omega,by omega,y⟩}};{rintro⟨s,t,y⟩;by_cases w:x=i;{exact g3 w};{right;refine⟨by omega,by omega,?_⟩;rw[cZ];have z:1+(x-(i+1))=x-i:=(by omega);rwa[z]}}
  . rw[fR.mp v];simp[Nat.zero_testBit]
def q5 (z m:Nat):Y Nat:=oz z 0 m
lemma iY {z m x:Nat}:x∈q5 z m<->x<z/\m.testBit x=true:=by unfold q5;rw[qG];simp
def E1 (y:Y Nat)(v z:Nat):Nat:=y.foldl (λa x=>a|||(1<<<(x|||v))) z
lemma Cr {w:Y Nat}{v y z:Nat}:(E1 w v y).testBit z=true<->(∃x∈w,x|||v=z)\/y.testBit z=true:=by
 induction w generalizing y with
 |nil=>simp[E1]
 |cons h t s=>
  simp only[E1,eR]
  rw[show t.foldl (λa x=>a|||(1<<<(x|||v))) (y|||(1<<<(h|||v)))=
   E1 t v (y|||(1<<<(h|||v))) from rfl]
  rw[s,f0,eN,te,dU];constructor;{rintro (⟨x,hx,rfl⟩|(hz|heq));{exact g3 ⟨x,di _ hx,rfl⟩};{exact g2 hz};{exact g3 ⟨h,dE ..,heq⟩}}
  . rintro (⟨x,hx,rfl⟩|hz);{rcases f7.mp hx with rfl|u;{exact g2 (g2 rfl)};{exact g3 ⟨x,u,rfl⟩}};{exact g2 (g3 hz)}
def B6 (z m v:Nat):Nat:=E1 (q5 z m) v m
def vz (k m0 m1 s:Nat)(b:Bool):Nat:=match b with | true=>lor (shiftLeft (land s m0) (shiftLeft 1 k)) (land s m1) | false=>s
lemma yG (k y z s:Nat)(b:Bool):vz k y z s b=if b then ((s&&&y)<<<(1<<<k))|||(s&&&z) else s:=by cases b<;>rfl
lemma CC:∀(k:Fin 4) (z x:Fin 16),(x.val|||(1<<<k.val)=z.val)<->(z.val.testBit k.val=true/\((x.val=z.val/\x.val.testBit k.val=true)\/(1<<<k.val≤z.val/\x.val=z.val-(1<<<k.val)/\x.val.testBit k.val=false))):=by decide
lemma By {k m0 m1 s z:Nat}{b:Bool}(i:k<4)(l:∀j:Fin 16,m0.testBit j.val= !j.val.testBit k)(zz:∀j:Fin 16,m1.testBit j.val=j.val.testBit k)(q:m1<65536)(v:∀x,s.testBit x=true->x<16):(vz k m0 m1 s b).testBit z=true<->∃x<16,s.testBit x=true/\(if b then x|||(1<<<k) else x)=z:=by
 rw[yG]
 cases b with
 |false=>simp only[dD,fX];constructor;{intro h;exact⟨z,v z h,h,rfl⟩};{rintro⟨x,_,f,rfl⟩;exact f}
 |true=>
  simp only[fY,f0,df,eM,
   eN,e9,dU]
  by_cases r:z<16;{have p:m1.testBit z=z.testBit k:=zz ⟨z,r⟩;constructor;{rintro (⟨t,hs1,hm01⟩|⟨hs2,hm12⟩);{have y:z-(1<<<k)<16:=dR (Nat.sub_le z (1<<<k)) r;have u:m0.testBit (z-(1<<<k))= !(z-(1<<<k)).testBit k:=l ⟨z-(1<<<k),y⟩;rw[u,dX] at hm01;have zs:z.testBit k=true:=(by have n:∀(k0:Fin 4) (z0:Fin 16),1<<<k0.val≤z0.val->(z0.val-(1<<<k0.val)).testBit k0.val=false->z0.val.testBit k0.val=true:=(by decide);exact n ⟨k,i⟩ ⟨z,r⟩ t hm01);exact⟨z-(1<<<k),y,hs1,(CC ⟨k,i⟩ ⟨z,r⟩ ⟨z-(1<<<k),y⟩).mpr ⟨zs,g2 ⟨t,rfl,hm01⟩⟩⟩};{rw[p] at hm12;exact⟨z,r,hs2,(CC ⟨k,i⟩ ⟨z,r⟩ ⟨z,r⟩).mpr ⟨hm12,g3 ⟨rfl,hm12⟩⟩⟩}};{rintro⟨x,f,e,g⟩;have m:=(CC ⟨k,i⟩ ⟨z,r⟩ ⟨x,f⟩).mp g;rcases m.2 with⟨rfl,o⟩|⟨t,rfl,o⟩;{right;exact⟨e,by rw[p];exact o⟩};{left;have y:z-(1<<<k)<16:=dR (Nat.sub_le z (1<<<k)) r;refine⟨t,e,?_⟩;rw[l ⟨z-(1<<<k),y⟩,o];rfl}}}
  . have d:m1.testBit z=false:=
     d4 (dK (show m1<2^16 from q) (dt (by decide) (et r)))
    constructor;{rintro (⟨t,hs1,hm01⟩|⟨_,hm12⟩);{exfalso;have c:=v _ hs1;have u:m0.testBit (z-(1<<<k))= !(z-(1<<<k)).testBit k:=l ⟨z-(1<<<k),c⟩;rw[u,dX] at hm01;have w:∀(k0:Fin 4) (a:Fin 16),a.val.testBit k0.val=false->a.val+(1<<<k0.val)<16:=(by decide);have h:=w ⟨k,i⟩ ⟨z-(1<<<k),c⟩ hm01;dsimp at h;omega};{rw[d] at hm12;cases hm12}};{rintro⟨x,f,_,g⟩;exfalso;have w:∀(k0:Fin 4) (a:Fin 16),(a.val|||(1<<<k0.val))<16:=(by decide);have h:=w ⟨k,i⟩ ⟨x,f⟩;dsimp at h;omega}
def tp (z m v:Nat):Nat:=
 if beq z 16&&Nat.blt v 16&&Nat.blt m 65536 then
  let u:=vz 0 0x5555 0xAAAA m (!beq (land v 1) 0);let w:=vz 1 0x3333 0xCCCC u (!beq (land v 2) 0);let x:=vz 2 0x0F0F 0xF0F0 w (!beq (land v 4) 0);let y:=vz 3 0x00FF 0xFF00 x (!beq (land v 8) 0);lor m y
 else B6 z m v
lemma AN (cQ m v:Nat):tp cQ m v=B6 cQ m v:=by
 unfold tp;split
 . rename_i w;simp only[e9,fR,fS] at w;obtain⟨⟨rfl,hv⟩,hm⟩:=w
   have l:∀x,m.testBit x=true->x<16:=(by intro x t;by_contra zz;rw[d4 (dK (show m<2^16 from hm) (dt (by decide) (et zz)))] at t;cases t);have r:∀(k:Fin 4) (x:Fin 16),(x.val|||(1<<<k.val))<16:=(by decide);have q:∀k,(!beq (land v (shiftLeft 1 k)) 0)=v.testBit k:=λk=>by rw[G4.ad.gB,fD]
   simp only[show (!beq (land v 1) 0)=v.testBit 0 from q 0,show (!beq (land v 2) 0)=v.testBit 1 from q 1,show (!beq (land v 4) 0)=v.testBit 2 from q 2,show (!beq (land v 8) 0)=v.testBit 3 from q 3]
   have j:∀{k:Nat} (hk:k<4) {s m0:Nat},
    (∀z,s.testBit z=true<->∃x<16,m0.testBit x=true/\(if v.testBit k then x|||(1<<<k) else x)=z)->
    ∀x,s.testBit x=true->x<16:=by
    intro k hk s m0 hs x t;obtain⟨y,hy,_,rfl⟩:=(hs x).mp t;cases v.testBit k;{exact hy};{exact r ⟨k,hk⟩ ⟨y,hy⟩}
   let s0:=vz 0 0x5555 0xAAAA m (v.testBit 0);have h0:∀z,s0.testBit z=true<->∃x<16,m.testBit x=true/\(if v.testBit 0 then x|||1 else x)=z:=λz=>By (k:=0) (m0:=0x5555) (m1:=0xAAAA) (by decide) (by decide) (by decide) (by decide) l;have d:=j (k:=0) (by decide) h0;let s1:=vz 1 0x3333 0xCCCC s0 (v.testBit 1);have h1:∀z,s1.testBit z=true<->∃x<16,s0.testBit x=true/\(if v.testBit 1 then x|||2 else x)=z:=λz=>By (k:=1) (m0:=0x3333) (m1:=0xCCCC) (by decide) (by decide) (by decide) (by decide) d;have e:=j (k:=1) (by decide) h1;let s2:=vz 2 0x0F0F 0xF0F0 s1 (v.testBit 2);have h2:∀z,s2.testBit z=true<->∃x<16,s1.testBit x=true/\(if v.testBit 2 then x|||4 else x)=z:=λz=>By (k:=2) (m0:=0x0F0F) (m1:=0xF0F0) (by decide) (by decide) (by decide) (by decide) e;have f:=j (k:=2) (by decide) h2;let s3:=vz 3 0x00FF 0xFF00 s2 (v.testBit 3);have h3:∀z,s3.testBit z=true<->∃x<16,s2.testBit x=true/\(if v.testBit 3 then x|||8 else x)=z:=λz=>By (k:=3) (m0:=0x00FF) (m1:=0xFF00) (by decide) (by decide) (by decide) (by decide) f
   have u:∀(g h:Fin 16),
    (let o:=if g.val.testBit 0 then h.val|||1 else h.val
     let p:=if g.val.testBit 1 then o|||2 else o;let i:=if g.val.testBit 2 then p|||4 else p
     if g.val.testBit 3 then i|||8 else i)=h.val|||g.val:=by
    decide
   apply dg;intro z;apply eP.mpr;change (m|||s3).testBit z=true<->_;rw[f0,eN,B6,Cr];simp only[iY];rw[h3];constructor;{rintro (hmz|⟨x2,_,hx2,rfl⟩);{exact g2 hmz};{obtain⟨x1,_,z0,rfl⟩:=(h2 x2).mp hx2;obtain⟨h,_,zs,rfl⟩:=(h1 x1).mp z0;obtain⟨x,t,n,rfl⟩:=(h0 h).mp zs;exact g3 ⟨x,⟨t,n⟩,(u ⟨v,hv⟩ ⟨x,t⟩).symm⟩}};{rintro (⟨x,⟨t,n⟩,rfl⟩|hmz);{right;let o:=if v.testBit 0 then x|||1 else x;let p:=if v.testBit 1 then o|||2 else o;let i:=if v.testBit 2 then p|||4 else p;have a:s0.testBit o=true:=(h0 o).mpr ⟨x,t,n,rfl⟩;have b:s1.testBit p=true:=(h1 p).mpr ⟨o,d o a,a,rfl⟩;have c:s2.testBit i=true:=(h2 i).mpr ⟨p,e p b,b,rfl⟩;exact⟨i,f i c,c,u ⟨v,hv⟩ ⟨x,t⟩⟩};{exact g3 hmz}}
 . rfl
def BZ (w:Y Nat)(x z:Nat):Nat:=w.foldl (λa y=>a|||(1<<<(x&&&y))) z
lemma F8 {v:Y Nat}{x w z:Nat}:(BZ v x w).testBit z=true<->(∃y∈v,x&&&y=z)\/w.testBit z=true:=by
 induction v generalizing w with
 |nil=>simp[BZ]
 |cons h t s=>
  simp only[BZ,eR]
  rw[show t.foldl (λa y=>a|||(1<<<(x&&&y))) (w|||(1<<<(x&&&h)))=
   BZ t x (w|||(1<<<(x&&&h))) from rfl]
  rw[s,f0,eN,te,dU];constructor;{rintro (⟨y,hy,rfl⟩|(hz|heq));{exact g3 ⟨y,di _ hy,rfl⟩};{exact g2 hz};{exact g3 ⟨h,dE ..,heq⟩}}
  . rintro (⟨y,hy,rfl⟩|hz);{rcases f7.mp hy with rfl|u;{exact g2 (g2 rfl)};{exact g3 ⟨y,u,rfl⟩}};{exact g2 (g3 hz)}
def BY (w y:Y Nat)(z:Nat):Nat:=w.foldl (λa x=>BZ y x a) z
lemma DD {u v:Y Nat}{w z:Nat}:(BY u v w).testBit z=true<->(∃x∈u,∃y∈v,x&&&y=z)\/w.testBit z=true:=by
 induction u generalizing w with
 |nil=>simp[BY]
 |cons h t r=>
  simp only[BY,eR]
  rw[show t.foldl (λa x=>BZ v x a) (BZ v h w)=
   BY t v (BZ v h w) from rfl]
  rw[r,F8];constructor;{rintro (⟨x,hx,hy⟩|(⟨y,hy,rfl⟩|hz));{exact g3 ⟨x,di _ hx,hy⟩};{exact g3 ⟨h,dE ..,y,hy,rfl⟩};{exact g2 hz}}
  . rintro (⟨x,hx,y,hy,rfl⟩|hz);{rcases f7.mp hx with rfl|s;{exact g2 (g3 ⟨y,hy,rfl⟩)};{exact g3 ⟨x,s,y,hy,rfl⟩}};{exact g2 (g2 hz)}
def qe (k m0 m1 s:Nat)(b:Bool):Nat:=match b with | true=>s | false=>lor (shiftRight (land s m1) (shiftLeft 1 k)) (land s m0)
lemma xS (k y z s:Nat)(b:Bool):qe k y z s b=if b then s else ((s&&&z)>>>(1<<<k))|||(s&&&y):=by cases b<;>rfl
lemma lB:∀(k:Fin 4) (z y:Fin 16),(y.val&&&(15^^^(1<<<k.val))=z.val)<->(z.val.testBit k.val=false/\((y.val=z.val/\y.val.testBit k.val=false)\/(y.val=z.val+(1<<<k.val)/\y.val.testBit k.val=true))):=by decide
lemma kA {k m0 m1 s z:Nat}{b:Bool}(c:k<4)(zz:∀j:Fin 16,m0.testBit j.val= !j.val.testBit k)(e:∀j:Fin 16,m1.testBit j.val=j.val.testBit k)(v:m0<65536)(x:∀y,s.testBit y=true->y<16):(qe k m0 m1 s b).testBit z=true<->∃y<16,s.testBit y=true/\(if b then y else y&&&(15^^^(1<<<k)))=z:=by
 rw[xS]
 cases b with
 |true=>simp only[fY];constructor;{intro h;exact⟨z,x z h,h,rfl⟩};{rintro⟨y,_,l,rfl⟩;exact l}
 |false=>
  simp only[dD,fX,f0,cZ,eM,
   eN,e9]
  by_cases t:z<16
  . have u:m0.testBit z= !z.testBit k:=zz ⟨z,t⟩;have q:∀(k0:Fin 4) (a:Fin 16),a.val+(1<<<k0.val)<16->(a.val+(1<<<k0.val)).testBit k0.val=true->a.val.testBit k0.val=false:=(by decide);constructor
    . rintro (⟨hs1,hm11⟩|⟨hs2,hm02⟩)
      . have m:(1<<<k)+z<16:=x _ hs1
        have w:z+(1<<<k)<16:=(by omega);have f:m1.testBit ((1<<<k)+z)=((1<<<k)+z).testBit k:=e ⟨(1<<<k)+z,m⟩;rw[f] at hm11;have zs:z.testBit k=false:=q ⟨k,c⟩ ⟨z,t⟩ w (by rw[ft];exact hm11);have o:(z+(1<<<k)).testBit k=true:=by rwa[ft]
        exact⟨z+(1<<<k),w,by rw[ft];exact hs1,
         (lB ⟨k,c⟩ ⟨z,t⟩ ⟨z+(1<<<k),w⟩).mpr ⟨zs,g2 ⟨rfl,o⟩⟩⟩
      . rw[u,dX] at hm02;exact⟨z,t,hs2,(lB ⟨k,c⟩ ⟨z,t⟩ ⟨z,t⟩).mpr ⟨hm02,g3 ⟨rfl,hm02⟩⟩⟩
    . rintro⟨y,l,g,i⟩;have p:=(lB ⟨k,c⟩ ⟨z,t⟩ ⟨y,l⟩).mp i;rcases p.2 with⟨rfl,r⟩|⟨rfl,r⟩;{right;exact⟨g,by rw[u,r];rfl⟩};{left;have m:(1<<<k)+z<16:=(by rw[ft];exact l);refine⟨by rw[ft];exact g,?_⟩;have h1:=e ⟨(1<<<k)+z,m⟩;dsimp only at h1;rw[h1,ft];exact r}
  . have d:m0.testBit z=false:=
     d4 (dK (show m0<2^16 from v) (dt (by decide) (et t)))
    constructor;{rintro (⟨hs1,_⟩|⟨_,hm02⟩);{exfalso;have h1:=x _ hs1;have h2:z≤(1<<<k)+z:=Nat.le_add_left z _;omega};{rw[d] at hm02;cases hm02}};{rintro⟨y,l,_,i⟩;exfalso;have n:∀(k0:Fin 4) (y0:Fin 16),(y0.val&&&(15^^^(1<<<k0.val)))<16:=(by decide);have h:=n ⟨k,c⟩ ⟨y,l⟩;dsimp at h;omega}
def ja (z x:Nat):Nat:=let v:=qe 0 0x5555 0xAAAA z (!beq (land x 1) 0);let w:=qe 1 0x3333 0xCCCC v (!beq (land x 2) 0);let y:=qe 2 0x0F0F 0xF0F0 w (!beq (land x 4) 0);qe 3 0x00FF 0xFF00 y (!beq (land x 8) 0)
lemma v6 {q x z:Nat}(yy:q<65536)(hx:x<16):(ja q x).testBit z=true<->∃y<16,q.testBit y=true/\(x&&&y)=z:=by
 have p:∀y,q.testBit y=true->y<16:=(by intro y r;by_contra yz;rw[d4 (dK (show q<2^16 from yy) (dt (by decide) (et yz)))] at r;cases r);have l:∀(k:Fin 4) (y:Fin 16),(y.val&&&(15^^^(1<<<k.val)))<16:=(by decide);let d:=qe 0 0x5555 0xAAAA q (x.testBit 0);have h0:∀z,d.testBit z=true<->∃y<16,q.testBit y=true/\(if x.testBit 0 then y else y&&&(15^^^1))=z:=λz=>kA (k:=0) (m0:=0x5555) (m1:=0xAAAA) (by decide) (by decide) (by decide) (by decide) p
 have j:∀{k:Nat} (hk:k<4) {s m0:Nat},
  (∀z,s.testBit z=true<->∃y<16,m0.testBit y=true/\(if x.testBit k then y else y&&&(15^^^(1<<<k)))=z)->
  ∀y,s.testBit y=true->y<16:=by
  intro k hk s m0 hs y r;obtain⟨u,hu,_,rfl⟩:=(hs y).mp r;cases x.testBit k;{exact l ⟨k,hk⟩ ⟨u,hu⟩};{exact hu}
 have a:=j (k:=0) (by decide) h0;let e:=qe 1 0x3333 0xCCCC d (x.testBit 1);have h1:∀z,e.testBit z=true<->∃y<16,d.testBit y=true/\(if x.testBit 1 then y else y&&&(15^^^2))=z:=λz=>kA (k:=1) (m0:=0x3333) (m1:=0xCCCC) (by decide) (by decide) (by decide) (by decide) a;have b:=j (k:=1) (by decide) h1;let f:=qe 2 0x0F0F 0xF0F0 e (x.testBit 2);have h2:∀z,f.testBit z=true<->∃y<16,e.testBit y=true/\(if x.testBit 2 then y else y&&&(15^^^4))=z:=λz=>kA (k:=2) (m0:=0x0F0F) (m1:=0xF0F0) (by decide) (by decide) (by decide) (by decide) b;have c:=j (k:=2) (by decide) h2;have o:∀k,(!beq (land x (shiftLeft 1 k)) 0)=x.testBit k:=λk=>by rw[G4.ad.gB,fD]
 have t:ja q x=qe 3 0x00FF 0xFF00 f (x.testBit 3):=(by unfold ja;dsimp only[f,e,d];rw[show (!beq (land x 1) 0)=x.testBit 0 from o 0,show (!beq (land x 2) 0)=x.testBit 1 from o 1,show (!beq (land x 4) 0)=x.testBit 2 from o 2,show (!beq (land x 8) 0)=x.testBit 3 from o 3]);have h3:(ja q x).testBit z=true<->∃y<16,f.testBit y=true/\(if x.testBit 3 then y else y&&&(15^^^8))=z:=by rw[t];exact kA (k:=3) (m0:=0x00FF) (m1:=0xFF00) (by decide) (by decide) (by decide) (by decide) c
 have v:∀(g h:Fin 16),
  (let m:=if g.val.testBit 0 then h.val else h.val&&&(15^^^1)
   let n:=if g.val.testBit 1 then m else m&&&(15^^^2);let i:=if g.val.testBit 2 then n else n&&&(15^^^4)
   if g.val.testBit 3 then i else i&&&(15^^^8))=g.val&&&h.val:=by decide
 rw[h3];constructor;{rintro⟨y2,_,yb,rfl⟩;obtain⟨y1,_,yp,rfl⟩:=(h2 y2).mp yb;obtain⟨h,_,ys,rfl⟩:=(h1 y1).mp yp;obtain⟨y,r,w,rfl⟩:=(h0 h).mp ys;exact⟨y,r,w,(v ⟨x,hx⟩ ⟨y,r⟩).symm⟩};{rintro⟨y,r,w,rfl⟩;let m:=if x.testBit 0 then y else y&&&(15^^^1);let n:=if x.testBit 1 then m else m&&&(15^^^2);let i:=if x.testBit 2 then n else n&&&(15^^^4);have zz:d.testBit m=true:=(h0 m).mpr ⟨y,r,w,rfl⟩;have zs:e.testBit n=true:=(h1 n).mpr ⟨m,a m zz,zz,rfl⟩;have z0:f.testBit i=true:=(h2 i).mpr ⟨n,b n zs,zs,rfl⟩;exact⟨i,c i z0,z0,v ⟨x,hx⟩ ⟨y,r⟩⟩}
def zH (w v y z:Nat):Nat:=
 if beq w 16&&Nat.blt y 65536 then  (q5 16 v).foldl (λa x=>lor a (ja y x)) z else BY (q5 w v) (q5 w y) z
lemma x9 {s:Y Nat}{r w z:Nat}(q:r<65536)(v:∀x∈s,x<16):(s.foldl (λa x=>lor a (ja r x)) w).testBit z=true<->(∃x∈s,∃y<16,r.testBit y=true/\(x&&&y)=z)\/w.testBit z=true:=by
 induction s generalizing w with
 |nil=>simp
 |cons h t p=>simp only[eR,f7];rw[p (λx u=>v x (di _ u))];change _\/(w|||ja r h).testBit z=true<->_;rw[f0,eN,v6 q (v h dE)];constructor;{rintro (⟨x,u,y,hy,hwry,hxy⟩|(hz|⟨y,hy,hwry,hxy⟩));{exact g3 ⟨x,g2 u,y,hy,hwry,hxy⟩};{exact g2 hz};{exact g3 ⟨h,g3 rfl,y,hy,hwry,hxy⟩}};{rintro (⟨x,rfl|u,y,hy,hwry,hxy⟩|hz);{exact g2 (g2 ⟨y,hy,hwry,hxy⟩)};{exact g3 ⟨x,u,y,hy,hwry,hxy⟩};{exact g2 (g3 hz)}}
lemma zf (v t u y:Nat):zH v t u y=BY (q5 v t) (q5 v u) y:=by unfold zH;split;{rename_i s;simp only[e9,fR,fS] at s;obtain⟨rfl,w⟩:=s;apply dg;intro z;apply eP.mpr;rw[x9 w (λx r=>(iY.mp r).1),DD];simp only[iY,and_assoc]};{rfl}
def uf (w x:Nat)(gC z:Y Nat):Y iV->Nat->Nat
 | [],y=>y
 | r :: v,y=>let u:=match beq (land (lor r.1 r.2) x) 0 with | true=>y | false=>zH w (mZ gC z r.1) (mZ gC z r.2) y;uf w x gC z v u
def BW (w i:Nat)(gC:Y Nat)(z:Y Nat)(x:Y iV)(y:Nat):Nat:=uf w (shiftLeft 1 i) gC z x y
lemma jV (x i:Nat)(gC z:Y Nat):∀(w:Y iV) (y:Nat),BW x i gC z w y=w.foldl (λa r=>if r.1.testBit i||r.2.testBit i then zH x (mZ gC z r.1) (mZ gC z r.2) a else a) y
 | [],_=>rfl
 | r :: w,y=>by unfold BW uf;dsimp only;rw[eR,G4.ad.gB];have v:(r.1.lor r.2).testBit i=(r.1.testBit i||r.2.testBit i):=f0 r.1 r.2 i;rw[v];have u:(match !(r.1.testBit i||r.2.testBit i) with|true=>y|false=>zH x (mZ gC z r.1) (mZ gC z r.2) y) = (if r.1.testBit i||r.2.testBit i then zH x (mZ gC z r.1) (mZ gC z r.2) y else y):=(by cases (r.1.testBit i||r.2.testBit i)<;>rfl);rw[u];exact jV x i gC z w _
lemma DC {p i:Nat}{gC w:Y Nat}{n:Y iV}{v z:Nat}:(BW p i gC w n v).testBit z=true<->(∃r∈n,(r.1.testBit i=true\/r.2.testBit i=true)/\∃x<p,(mZ gC w r.1).testBit x=true/\∃y<p,(mZ gC w r.2).testBit y=true/\x&&&y=z)\/v.testBit z=true:=by
 induction n generalizing v with
 |nil=>simp[BW,uf]
 |cons h t m=>
  rw[jV];simp only[eR,zf]
  let s:=if h.1.testBit i||h.2.testBit i then
   BY (q5 p (mZ gC w h.1))
    (q5 p (mZ gC w h.2)) v else v
  rw[show t.foldl (λa r=>
   if r.1.testBit i||r.2.testBit i then
    BY (q5 p (mZ gC w r.1))
     (q5 p (mZ gC w r.2)) a
   else a) s=BW p i gC w t s from by rw[jV];simp only[zf]]
  rw[m]
  by_cases u:(h.1.testBit i||h.2.testBit i)=true
  . have q:s.testBit z=true<->
     (∃x<p,(mZ gC w h.1).testBit x=true/\
      ∃y<p,(mZ gC w h.2).testBit y=true/\x&&&y=z)\/
     v.testBit z=true:=by
     simp only[s,u,fY,DD,iY];constructor;{rintro (⟨x,⟨hx,hmx⟩,y,⟨hy,hmy⟩,rfl⟩|hz);{exact g3 ⟨x,hx,hmx,y,hy,hmy,rfl⟩};{exact g2 hz}};{rintro (⟨x,hx,hmx,y,hy,hmy,rfl⟩|hz);{exact g3 ⟨x,⟨hx,hmx⟩,y,⟨hy,hmy⟩,rfl⟩};{exact g2 hz}}
    rw[q];have o:h.1.testBit i=true\/h.2.testBit i=true:=dw.mp u;simp only[f7];constructor;{rintro (⟨r,hr,hrest⟩|(⟨x,hx,hmx,y,hy,hmy,rfl⟩|hz));{exact g3 ⟨r,g2 hr,hrest⟩};{exact g3 ⟨h,g3 rfl,o,x,hx,hmx,y,hy,hmy,rfl⟩};{exact g2 hz}};{rintro (⟨r,rfl|hr,_,x,hx,hmx,y,hy,hmy,rfl⟩|hz);{exact g2 (g3 ⟨x,hx,hmx,y,hy,hmy,rfl⟩)};{exact g3 ⟨r,hr,‹_›,x,hx,hmx,y,hy,hmy,rfl⟩};{exact g2 (g2 hz)}}
  . have q:s=v:=(by simp[s,u]);rw[q];simp only[f7];constructor;{rintro (⟨r,hr,hrest⟩|hz);{exact g3 ⟨r,g2 hr,hrest⟩};{exact g2 hz}};{rintro (⟨r,rfl|hr,hbi,hrest⟩|hz);{exact absurd (dw.mpr hbi) u};{exact g3 ⟨r,hr,hbi,hrest⟩};{exact g2 hz}}
def r4 (y z v:Nat):Y Nat->Y Nat->Y Nat
 | f :: u,w :: x=>
  (match beq (land f z) 0 with|true=>w|false=>tp y w v)::r4 y z v u x
 | _,_=>[]
lemma sN (u i v:Nat):∀(y z:Y Nat),r4 u (shiftLeft 1 i) v y z=(y.zip z).map λx=>if x.1.testBit i then tp u x.2 v else x.2
 | [],_=>rfl
 | _ :: _,[]=>rfl
 | f :: y,w :: z=>by unfold r4;rw[List.zip_cons_cons,f8,G4.ad.gB,sN u i v y z];cases f.testBit i<;>rfl
def A9 (x:Nat)(gC:Y Nat)(w:Y iV)(a:aM)(i v:Nat):aM:=let y:=shiftLeft 1 i;let z:=r4 x y v gC a.2;(uf x y gC z w a.1,z)
lemma pG (x:Nat)(gC:Y Nat)(w:Y iV)(a:aM)(i v:Nat):A9 x gC w a i v=(let z:=(gC.zip a.2).map λy=>if y.1.testBit i then tp x y.2 v else y.2
 (BW x i gC z w a.1,z)):=by
 unfold A9 BW;dsimp only;rw[sN]
lemma Cq {p:Nat->Nat}{u:Y kh}{i v f z:Nat}:z∈qo p ((i,v)::u) f<->z∈qo p u f\/(f.testBit i=true/\∃x∈qo p u f,z=x|||v):=by simp only[qo,f3,fp,kK];split;{rename_i y;constructor;{rintro⟨q,w,rfl⟩;rcases eQ.mp w with o|r;{exact g3 ⟨q,o,rfl⟩};{rcases fp.mp r with⟨s,t,rfl⟩;exact g2 ⟨y,p f|||s,⟨s,t,rfl⟩,(fx ..).symm⟩}};{rintro (⟨q,w,rfl⟩|⟨_,x,⟨q,w,rfl⟩,rfl⟩);{exact⟨q,dk _ w,rfl⟩};{exact⟨q|||v,d9 _ (fp.mpr ⟨q,w,rfl⟩),(fx ..).symm⟩}}};{rename_i y;simp[y]}
lemma rN {p:Nat->Nat}{y:Y iV}{s:aR}{v:Nat}:js p y ⟨s.cg,v::s.cL⟩=il (js p y s) v:=by unfold js il;congr 1;apply dg;intro z;apply eP.mpr;rw[m6,f0,eN,m6,te,dU];simp only[jG,f3,f7,eQ,eq_comm];tauto
lemma wK {α β γ:Type}(z:Y α)(f:α->β)(g:α×β->γ):(z.zip (z.map f)).map g=z.map (λx=>g (x,f x)):=by
 induction z with
 |nil=>rfl
 |cons x y w=>simp[w]
lemma lH {k x y:Nat}(v:x<2^k)(w:y<2^k):x|||y<2^k:=by apply Nat.lt_pow_two_of_testBit;intro i z;rw[f0,Dg v z,Dg w z];rfl
lemma oD {k x y:Nat}(z:x<2^k):x&&&y<2^k:=dR Nat.and_le_left z
lemma GU {p:Nat->Nat}{q:Y iV}{s:aR}{i v j:Nat}(k:∀f∈oM q,∀x∈qo p s.cg f,x<j)(t:∀f∈oM q,∀x∈qo p ((i,v)::s.cg) f,x<j):js p q ⟨(i,v)::s.cg,s.cL⟩=A9 j (oM q) q (js p q s) i v:=by
 have hw:∀f∈oM q,nP (qo p ((i,v)::s.cg) f)=if f.testBit i then B6 j (nP (qo p s.cg f)) v
  else nP (qo p s.cg f):=by
  intro f hf;apply dg;intro z;apply eP.mpr;rw[m6,Cq];split;{rename_i r;rw[B6,Cr,m6];simp only[iY,m6,r,true_and];constructor;{rintro (h1|⟨x,u,rfl⟩);{exact g2 h1};{exact g3 ⟨x,⟨k f hf x u,u⟩,rfl⟩}};{rintro (⟨x,⟨_,u⟩,rfl⟩|h1);{exact g2 ⟨x,u,rfl⟩};{exact g3 h1}}};{rename_i r;rw[m6];simp[r]}
 rw[pG];unfold js;dsimp only;simp only[AN]
 have h2:(oM q).map (λf=>nP (qo p ((i,v)::s.cg) f))=
  ((oM q).zip ((oM q).map λf=>nP (qo p s.cg f))).map λfw=>
   if fw.1.testBit i then B6 j fw.2 v else fw.2:=by
  rw[wK];exact dz hw
 refine g0 ?_ h2;rw[<- h2];apply dg;intro z;apply eP.mpr;rw[m6,DC,m6];constructor
 . intro g;simp only[jG,f3,f7,eQ,ef,fp] at g;rcases g with (rfl|hbuilt)|⟨⟨a,b⟩,w,x,u,y,o,rfl⟩;{exact g2 (pX _ _ _ _)};{exact g2 (qB hbuilt)}
   . by_cases n:a.testBit i=true\/b.testBit i=true
     . left
       refine⟨(a,b),w,n,x,t a (lf w) x u,?_,
        y,t b (BF w) y o,?_,rfl⟩
       . rw[tO _ _ (lf w),m6];exact u
       . rw[tO _ _ (BF w),m6];exact o
     . right;have z0:a.testBit i=false:=(by cases h:a.testBit i<;>simp_all);have c:b.testBit i=false:=(by cases h:b.testBit i<;>simp_all);have d:x∈qo p s.cg a:=(by simpa[Cq,z0] using u);have e:y∈qo p s.cg b:=(by simpa[Cq,c] using o);exact l7 w d e
 . intro g;rcases g with⟨⟨a,b⟩,w,_,x,_,u,y,_,o,rfl⟩|l;{rw[tO _ _ (lf w),m6] at u;rw[tO _ _ (BF w),m6] at o;exact l7 w u o};{exact s7 (λ_ m=>m) (λ_ _ m=>tV _ m) l}
def wx (a:aM):Nat:=Nat.mod (a.2.foldl (λh x=>Nat.add (Nat.mul h 17) x) a.1) 31
def Bb (z:Y (Y aM))(a:aM):Bool:=(z.getD (wx a) []).contains a
lemma AQ {z:Y (Y aM)}{a:aM}(h:Bb z a=true):a∈z.flatten:=by have x:a∈z.getD (wx a) []:=d8.mp h;by_cases y:wx a<z.length;{rw[dj _ _ y] at x;exact eH.mpr ⟨z[wx a],ek y,x⟩};{rw[dv _ _ (et y)] at x;simp at x}
def BR (u n:Nat)(gC:Y Nat)(s:Y iV)(a:aM)(z:Y (Y aM)):Bool:=
 let w:=q5 u a.1
 (w.all λx=>w.all λy=>
  !(x<y) ||
  ((a.1.testBit (x|||y)||Bb z (il a (x|||y))) &&
   (a.1.testBit (x&&&y)||Bb z (il a (x&&&y))))) &&
 (w.all λv=>
  v==0 ||
  (List.range n).all λi=>
   let t:=A9 u gC s a i v
   t==a||Bb z t)
def t7 (a b:aM):Bool:=beq a.1 b.1&&G4.a9.pq a.2 b.2
lemma wz (a b:aM):t7 a b=true<->a=b:=by rcases a with⟨y,z⟩;rcases b with⟨b1,b2⟩;simp[t7,Nat.beq_eq,G4.a9.qO]
def qc (z:Y (Y aM))(a:aM):Bool:=(z.getD (wx a) []).any (t7 a)
lemma xw (z:Y (Y aM))(a:aM):qc z a=Bb z a:=by apply eP.mpr;simp only[qc,Bb,ed,d8,wz];exact⟨λ⟨x,hx,he⟩=>he▸hx,λy=>⟨a,y,rfl⟩⟩
def Ar (s:Nat)(w gC:Y Nat)(p:Y iV)(a:aM)(z:Y (Y aM)):Bool:=
 let t:=q5 s a.1
 ble a.2.length gC.length &&
 (t.all λx=>t.all λy=>
  match ble y x with
  |true=>true
  |false=>
   let u:=lor x y;let q:=match beq (land a.1 (shiftLeft 1 u)) 0 with|false=>true|true=>qc z (il a u)
   match q with
   |false=>false
   |true=>
    let d:=land x y
    match beq (land a.1 (shiftLeft 1 d)) 0 with|false=>true|true=>qc z (il a d)) &&
 (t.all λv=>
  match beq v 0 with
  |true=>true
  |false=>
   w.all λi=>
    let r:=A9 s gC p a i v
    match t7 r a with|true=>true|false=>qc z r)
lemma xz (o i v:Nat)(gC:Y Nat)(l:Y iV)(a:aM)(q:a.2.length≤gC.length)(u:∀f∈gC,f.testBit i=false)(t:∀r∈l,r.1.testBit i=false/\r.2.testBit i=false):A9 o gC l a i v=a:=by
 rw[pG];dsimp only;have g:(gC.zip a.2).map (λy=>if y.1.testBit i then tp o y.2 v else y.2)=a.2:=by have d:(gC.zip a.2).map (λy=>if y.1.testBit i then tp o y.2 v else y.2)=(gC.zip a.2).map Prod.snd:=(by apply dz;intro y n;have m:y.1∈gC:=(List.of_mem_zip n).1;simp[u y.1 m]);rw[d,List.map_snd_zip q]
 have e:∀(p:Y iV)(z:Nat),(∀r∈p,r.1.testBit i=false/\r.2.testBit i=false)->BW o i gC a.2 p z=z:=by
  intro p;induction p with
  |nil=>intro z _;rfl
  |cons r k j=>intro z w;have s:=w r dE;rw[jV];simp only[eR,s.1,s.2,fc,dD,fX];rw[<- jV];exact j z (λx h=>w x (di _ h))
 rw[g,e l a.1 t]
lemma Bz (x:Y iV):∀f∈oM x,∃r∈x,f=r.1\/f=r.2:=by intro f y;unfold oM at y;rw[f3,ef] at y;obtain⟨r,w,z⟩:=y;simp at z;exact⟨r,w,z⟩
lemma rf {u n:Nat}{bW:Y iV}{a:aM}{z:Y (Y aM)}(h:Ar u ((List.range n).filter λi=>bW.any λr=>r.1.testBit i||r.2.testBit i) (oM bW) bW a z=true):BR u n (oM bW) bW a z=true:=by
 have w:Ar u ((List.range n).filter λi=>bW.any λr=>r.1.testBit i||r.2.testBit i) (oM bW) bW a z=
  (ble a.2.length (oM bW).length &&
   ((q5 u a.1).all λx=>(q5 u a.1).all λy=>
    ble y x ||
    ((a.1.testBit (x|||y)||qc z (il a (x|||y))) &&
     (a.1.testBit (x&&&y)||qc z (il a (x&&&y))))) &&
   ((q5 u a.1).all λv=>
    beq v 0 ||
    ((List.range n).filter λi=>bW.any λr=>r.1.testBit i||r.2.testBit i).all λi=>
     let c:=A9 u (oM bW) bW a i v
     t7 c a||qc z c)):=by
  unfold Ar;dsimp only;congr 1
  . congr 1;congr 1;funext x;congr 1;funext y;rw[G4.ad.gB,G4.ad.gB];change (match ble y x with|true=>true|false=>match (match !a.1.testBit (x|||y) with|false=>true|true=>qc z (il a (x|||y))) with|false=>false|true=>match !a.1.testBit (x&&&y) with|false=>true|true=>qc z (il a (x&&&y)))=_
    cases ble y x<;>cases a.1.testBit (x|||y)<;>cases a.1.testBit (x&&&y) <;>
     cases qc z (il a (x|||y))<;>cases qc z (il a (x&&&y))<;>rfl
  . congr 1;funext v
    have h2:((List.range n).filter λi=>bW.any λr=>r.1.testBit i||r.2.testBit i).all
     (λi=>match t7 (A9 u (oM bW) bW a i v) a with|true=>true|false=>qc z (A9 u (oM bW) bW a i v))=
     ((List.range n).filter λi=>bW.any λr=>r.1.testBit i||r.2.testBit i).all
     (λi=>t7 (A9 u (oM bW) bW a i v) a||qc z (A9 u (oM bW) bW a i v)):=by
     congr 1;funext i;cases t7 (A9 u (oM bW) bW a i v) a<;>rfl
    rw[h2];cases beq v 0<;>rfl
 rw[w] at h;unfold BR;dsimp only at h ⊢;simp only[e9,fV,e8,eN,xw,wz,fR] at h ⊢;obtain⟨⟨l,o⟩,q⟩:=h;refine⟨?_,?_⟩;{intro x hx y b;rcases o x hx y b with z0|e;{left;simp only[dX,cY];omega};{exact g2 e}}
 . intro v hv;rcases q v hv with g|k;{left;simp[g]}
   . right;intro i hi;by_cases s:bW.any (λr=>r.1.testBit i||r.2.testBit i)=true;{rcases k i (eO.mpr ⟨hi,s⟩) with d|m;{left;simp[d]};{exact g2 m}}
     . have t:∀r∈bW,r.1.testBit i=false/\r.2.testBit i=false:=by
        intro r j;have h1:(r.1.testBit i||r.2.testBit i)=false:=dS.mpr λht=>s (ed.mpr ⟨r,j,ht⟩);exact dq.mp h1
       have p:∀f∈oM bW,f.testBit i=false:=(by intro f hf;obtain⟨r,j,rfl|rfl⟩:=Bz bW f hf;{exact (t r j).1};{exact (t r j).2});left;rw[xz u i v (oM bW) bW a l p t];simp
def D3 (z:Y Nat)(t v w:Nat):Bool:=z.any λx=>v.testBit x&&z.any λy=>w.testBit y&&(x&&&y)==t
lemma Fi {p t n o:Nat}:D3 ((List.range p).filter λx=>(x&&&t)==t) t n o=true<->∃x<p,n.testBit x=true/\∃y<p,o.testBit y=true/\x&&&y=t:=by unfold D3;simp only[ed,eO,f1,e9,fT];constructor;{rintro⟨x,⟨s,_⟩,q,y,⟨v,_⟩,r,z⟩;exact⟨x,s,q,y,v,r,z⟩};{rintro⟨x,s,q,y,v,r,z⟩;have u:x&&&t=t:=(by apply dg;intro j;rw[<- z,eM,eM];cases x.testBit j<;>cases y.testBit j<;>rfl);have w:y&&&t=t:=(by apply dg;intro j;rw[<- z,eM,eM];cases x.testBit j<;>cases y.testBit j<;>rfl);exact⟨x,⟨s,u⟩,q,y,⟨v,w⟩,r,z⟩}
def Eu (y:Y Nat)(u t:Nat)(gC:Y Nat)(w:Y iV)(a:aM)(i v:Nat):Bool:=
 if !w.any (λr=>r.1.testBit i||r.2.testBit i) then false
 else
  let z:=(gC.zip a.2).map λx=>
   if x.1.testBit i then tp u x.2 v else x.2
  w.any λr=>(r.1.testBit i||r.2.testBit i) &&
   D3 y t (mZ gC z r.1) (mZ gC z r.2)
lemma Fx {q t:Nat}{gC:Y Nat}{z:Y iV}{a:aM}{i v:Nat}(p:a.1.testBit t=false):Eu ((List.range q).filter λx=>(x&&&t)==t) q t gC z a i v=(A9 q gC z a i v).1.testBit t:=by
 apply eP.mpr;rw[pG];unfold Eu;dsimp only;rw[DC]
 by_cases u:z.any (λr=>r.1.testBit i||r.2.testBit i)=true
 . simp only[u,f9,dD,fX,ed,
    e9,eN,Fi,p,or_false]
 . have w:z.any (λr=>r.1.testBit i||r.2.testBit i)=false:=dS.mpr u;simp only[w,f4,eq_self,fY,dD,p,or_false,false_iff];rintro⟨r,y,s,_⟩;exact u (ed.mpr ⟨r,y,dw.mpr s⟩)
def B7 (u n t:Nat)(z gC:Y Nat)(s:Y iV)(a:aM):Bool:=
 let w:=q5 u a.1
 a.1.testBit t ||
 (w.any λx=>w.any λy=>x<y&&((x|||y)==t||(x&&&y)==t)) ||
 (w.any λv=>v !=0&&(List.range n).any λi=>
  Eu z u t gC s a i v)
def Et:Nat->Nat
 | 0=>128|1=>192|2=>160|3=>240
 | 4=>136|5=>204|6=>170|7=>255
 | _=>128
def CW:Nat->Nat
 | 0=>8192|1=>12288|4=>8704|5=>13056
 | 8=>8224|9=>12336|12=>8738|13=>13107
 | _=>8192
def CV:Nat->Nat
 | 0=>32768|1=>49152|2=>40960|3=>61440
 | 4=>34816|5=>52224|6=>43520|7=>65280
 | 8=>32896|9=>49344|10=>41120|11=>61680
 | 12=>34952|13=>52428|14=>43690|15=>65535
 | _=>32768
def yf (z v:Nat):Nat:=match beq z 7 with|true=>Et v|false=>match beq z 13 with|true=>CW v|false=>CV v
lemma ye:∀(z:Fin 16),(z.val=7\/z.val=13\/z.val=15)->∀(v x:Fin 16),(yf z.val v.val).testBit x.val=(decide (x.val=z.val)||decide ((x.val|||v.val)=z.val)):=by decide
lemma CM (w m v z:Nat):(B6 w m v).testBit z=true<->m.testBit z=true\/∃x<w,m.testBit x=true/\(x|||v)=z:=by rw[B6,Cr];simp only[iY,and_assoc];exact or_comm
lemma BE {m v z:Nat}(f:m<65536)(g:v<16)(j:z=7\/z=13\/z=15):(B6 16 m v).testBit z=((m&&&yf z v) !=0):=by have w:z<16:=(by omega);have r:∀x,m.testBit x=true->x<16:=(by intro x y;by_contra n;rw[d4 (dK (show m<2^16 from f) (dt (by decide) (et n)))] at y;cases y);apply eP.mpr;rw[CM];constructor;{intro h;have l:∃x<16,m.testBit x=true/\(x=z\/(x|||v)=z):=(by rcases h with e|⟨x,y,s,u⟩;{exact⟨z,w,e,g3 rfl⟩};{exact⟨x,y,s,g2 u⟩});obtain⟨x,y,s,q⟩:=l;have p:(m&&&yf z v).testBit x=true:=(by rw[eM,s,ye ⟨z,w⟩ j ⟨v,g⟩ ⟨x,y⟩];rcases q with rfl|u;{simp};{simp[u]});simp only[bne_iff_ne,ne_eq];intro k;rw[k,eg] at p;cases p};{intro h;have o:m&&&yf z v≠0:=(by simpa using h);obtain⟨x,y⟩:∃x,(m&&&yf z v).testBit x=true:=(by by_contra! k;exact o (dg λi=>by simpa using k i));rw[eM,e9] at y;have t:x<16:=r x y.1;rw[ye ⟨z,w⟩ j ⟨v,g⟩ ⟨x,t⟩,eN,dU,dU] at y;rcases y.2 with rfl|u;{exact g3 y.1};{exact g2 ⟨x,t,y.1,u⟩}}
lemma wq (v:Nat):tp 16 0 v=0:=by have z:q5 16 0=[]:=(by decide);rw[AN];unfold B6;rw[z];rfl
lemma mK (gC z:Y Nat)(i v k:Nat):mZ gC ((gC.zip z).map λu=>if u.1.testBit i then tp 16 u.2 v else u.2) k=if k.testBit i then tp 16 (mZ gC z k) v else mZ gC z k:=by
 induction gC generalizing z with
 |nil=>simp[mZ,wq]
 |cons f r s=>
  cases z with
  |nil=>simp[mZ,wq]
  |cons w t=>simp only[List.zip_cons_cons,f8,mZ];by_cases y:f=k;{subst y;simp[Nat.beq_refl]};{have x:beq f k=false:=dS.mpr λh=>y (fR.mp h);rw[x];exact s t}
lemma CR {gC z:Y Nat}{k:Nat}(y:z.all (λw=>decide (w<65536))=true):mZ gC z k<65536:=by
 induction gC generalizing z with
 |nil=>simp[mZ]
 |cons f u x=>
  cases z with
  |nil=>simp[mZ]
  |cons w v=>simp only[fk,e9,dU] at y;simp only[mZ];cases beq f k;{exact x y.2};{exact y.1}
lemma zd {t y z:Nat}(v:t=7\/t=13):D3 ((List.range 16).filter λx=>(x&&&t)==t) t y z=((y.testBit t&&(z.testBit t||z.testBit 15))||(y.testBit 15&&z.testBit t)):=by rcases v with rfl|rfl;{have w:(List.range 16).filter (λx=>(x&&&7)==7)=[7,15]:=(by decide);rw[w];simp only[D3,ff,List.any_nil,fj];cases y.testBit 7<;>cases y.testBit 15<;>cases z.testBit 7<;>cases z.testBit 15<;>rfl};{have w:(List.range 16).filter (λx=>(x&&&13)==13)=[13,15]:=(by decide);rw[w];simp only[D3,ff,List.any_nil,fj];cases y.testBit 13<;>cases y.testBit 15<;>cases z.testBit 13<;>cases z.testBit 15<;>rfl}
def CX (t:Nat)(u gC:Y Nat)(f:Y iV)(a:aM):Bool:=
 let s:=q5 16 a.1;let n:=shiftLeft 1 t
 let m:=f.map λr=>
  let o:=mZ gC a.2 r.1;let p:=mZ gC a.2 r.2
  (r.1,r.2,o,p, !beq (land o n) 0, !beq (land o 32768) 0,
   !beq (land p n) 0, !beq (land p 32768) 0)
 (!beq (land a.1 n) 0) ||
 (s.any λx=>s.any λy=>Nat.blt x y&&(beq (lor x y) t||beq (land x y) t)) ||
 (s.any λv=> !beq v 0 &&
  let k:=yf t v;let z:=yf 15 v
  u.any λi=>
   let g:=shiftLeft 1 i
   m.any λq=>
    let b1:= !beq (land q.1 g) 0;let b2:= !beq (land q.2.1 g) 0
    match b1 with
    |false=>
     match b2 with | false=>false | true=>let w:= !beq (land q.2.2.2.1 k) 0;let l:= !beq (land q.2.2.2.1 z) 0;(q.2.2.2.2.1&&(w||l))||(q.2.2.2.2.2.1&&w)
    |true=>
     let h:= !beq (land q.2.2.1 k) 0;let j:= !beq (land q.2.2.1 z) 0
     match b2 with
     |false=>(h&&(q.2.2.2.2.2.2.1||q.2.2.2.2.2.2.2))||(j&&q.2.2.2.2.2.2.1)
     |true=>
      let w:= !beq (land q.2.2.2.1 k) 0;let l:= !beq (land q.2.2.2.1 z) 0
      (h&&(w||l))||(j&&w))
lemma BI {n t:Nat}{gC:Y Nat}{bW:Y iV}{a:aM}(ht:t=7\/t=13)(y2:a.2.all (λw=>decide (w<65536))=true):CX t ((List.range n).filter λi=>bW.any λr=>r.1.testBit i||r.2.testBit i) gC bW a=B7 16 n t ((List.range 16).filter λx=>(x&&&t)==t) gC bW a:=by
 have zz:∀x k:Nat,(!beq (land x (shiftLeft 1 k)) 0)=x.testBit k:=λx k=>by rw[G4.ad.gB,fD]
 have z0:∀x:Nat,(!beq (land x 32768) 0)=x.testBit 15:=λx=>zz x 15
 have y1:∀x:Nat,(!beq x 0)=(x !=0):=λx=>
  eP.mpr (by simp[dS,Nat.beq_eq])
 have zs:((q5 16 a.1).any λx=>(q5 16 a.1).any λy=>Nat.blt x y&&(beq (lor x y) t||beq (land x y) t))=((q5 16 a.1).any λx=>(q5 16 a.1).any λy=>decide (x<y)&&((x|||y)==t||(x&&&y)==t)):=by apply eP.mpr;change ((q5 16 a.1).any λx=>(q5 16 a.1).any λy=>Nat.blt x y&&(beq (x|||y) t||beq (x&&&y) t))=true<->_;simp only[ed,e9,eN,fS,fR,dU,fT]
 have g:∀(mt j:Nat) (b1 b2:Bool) (q:Nat×Nat×Nat×Nat×Bool×Bool×Bool×Bool),
  (match b1 with
   |false=>(match b2 with|false=>false|true=>let d:= !beq (land q.2.2.2.1 mt) 0;let r2:= !beq (land q.2.2.2.1 j) 0;(q.2.2.2.2.1&&(d||r2))||(q.2.2.2.2.2.1&&d))
   |true=>
    let l1:= !beq (land q.2.2.1 mt) 0;let l2:= !beq (land q.2.2.1 j) 0
    (match b2 with|false=>(l1&&(q.2.2.2.2.2.2.1||q.2.2.2.2.2.2.2))||(l2&&q.2.2.2.2.2.2.1)|true=>let d:= !beq (land q.2.2.2.1 mt) 0;let r2:= !beq (land q.2.2.2.1 j) 0;(l1&&(d||r2))||(l2&&d)))=
  ((b1||b2) &&
   (let l1:=if b1 then !beq (q.2.2.1&&&mt) 0 else q.2.2.2.2.1
    let l2:=if b1 then !beq (q.2.2.1&&&j) 0 else q.2.2.2.2.2.1;let d:=if b2 then !beq (q.2.2.2.1&&&mt) 0 else q.2.2.2.2.2.2.1;let r2:=if b2 then !beq (q.2.2.2.1&&&j) 0 else q.2.2.2.2.2.2.2
    (l1&&(d||r2))||(l2&&d))):=by
  intro mt j b1 b2 q;cases b1<;>cases b2<;>rfl
 unfold CX B7;dsimp only;simp only[zz,z0,g];rw[zs];congr 1;apply eP.mpr;simp only[ed,eO,fp,e9,y1];have f:t=7\/t=13\/t=15:=ht.elim g3 (λh=>g2 (g3 h));have e:(15:Nat)=7\/(15:Nat)=13\/(15:Nat)=15:=g2 (g2 rfl);have o:∀{b:Bool} {s k v:Nat},v<16->(k=7\/k=13\/k=15)->(if b then tp 16 (mZ gC a.2 s) v else mZ gC a.2 s).testBit k=(if b then (mZ gC a.2 s&&&yf k v) !=0 else (mZ gC a.2 s).testBit k):=(by intro b s k v hv hk;cases b;{rfl};{simp only[fY];rw[AN,BE (CR y2) hv hk]});constructor;{rintro⟨v,hv,c,i,⟨hi,_⟩,q,⟨r,hr,rfl⟩,p,u⟩;refine⟨v,hv,c,i,hi,?_⟩;unfold Eu;have l:bW.any (λr=>r.1.testBit i||r.2.testBit i)=true:=ed.mpr ⟨r,hr,p⟩;simp only[l,f9,dD,fX,ed,e9];refine⟨r,hr,p,?_⟩;have z:v<16:=(iY.mp hv).1;rw[zd ht,mK,mK,o z f,o z e,o z f,o z e];exact u}
 . rintro⟨v,hv,c,i,hi,m⟩;unfold Eu at m;by_cases l:bW.any (λr=>r.1.testBit i||r.2.testBit i)=true;{simp only[l,f9,dD,fX,ed,e9] at m;obtain⟨r,hr,p,u⟩:=m;refine⟨v,hv,c,i,⟨hi,⟨r,hr,p⟩⟩,(r.1,r.2,mZ gC a.2 r.1,mZ gC a.2 r.2,(mZ gC a.2 r.1).testBit t,(mZ gC a.2 r.1).testBit 15,(mZ gC a.2 r.2).testBit t,(mZ gC a.2 r.2).testBit 15),⟨r,hr,rfl⟩,p,?_⟩;have z:v<16:=(iY.mp hv).1;rw[zd ht,mK,mK,o z f,o z e,o z f,o z e] at u;exact u};{have y0:bW.any (λr=>r.1.testBit i||r.2.testBit i)=false:=dS.mpr l;simp[y0] at m}
lemma EN {k n:Nat}{p:Nat->Nat}{bW:Y iV}(hp:∀f,p f<2^k):∀{s:aR} {c:Nat},Path p n bW s c->(∀x∈jG p bW s.cg s.cL,x<2^k)/\(∀f,∀x∈qo p s.cg f,x<2^k):=by
 have d:∀{j:Y kh},(∀e∈j,e.2<2^k)->∀f q,q∈kK j f->q<2^k:=by
  intro j
  induction j with
  |nil=>intro _ f q g;simp only[kK,dG] at g;subst g;exact eX k
  |cons e zs ih=>rcases e with⟨i,v⟩;intro t f q g;have hv:v<2^k:=t (i,v) (dE ..);have l:∀e'∈zs,e'.2<2^k:=λe' z0=>t e' (di _ z0);simp only[kK] at g;split at g;{rcases eQ.mp g with h1|h2;{exact ih l f q h1};{rcases fp.mp h2 with⟨q',ys,rfl⟩;exact lH (ih l f q' ys) hv}};{exact ih l f q g}
 have w:∀{j:Y kh},(∀e∈j,e.2<2^k)->∀f,∀x∈qo p j f,x<2^k:=by intro j t f x hx;rcases fp.mp (f3.mp hx) with⟨q,g,rfl⟩;exact lH (hp f) (d t f q g)
 have o:∀{j:Y kh} {bs:Y Nat},
  (∀e∈j,e.2<2^k)->(∀b∈bs,b<2^k)->
  ∀x∈jG p bW j bs,x<2^k:=by
  intro j bs t m x hx;simp only[jG,f3,f7,eQ,ef,fp] at hx;rcases hx with (rfl|hb)|⟨⟨a,b⟩,_,u,hu,_,_,rfl⟩;{exact eX k};{exact m x hb};{exact oD (w t a u hu)}
 have y1:∀{s:aR}{c:Nat},Path p n bW s c->(∀e∈s.cg,e.2<2^k)/\(∀b∈s.cL,b<2^k):=by
  intro s c h
  induction h with
  | start=>simp
  | @advance a b r y0 step ih=>
   rcases ih with⟨t,m⟩
   cases step with
   | @combine x y op hx hy _=>have zz:=o t m x hx;have yb:=o t m y hy;refine⟨t,λz hz=>?_⟩;rcases f7.mp hz with rfl|y2;{cases op;{exact oD zz};{exact lH zz yb}};{exact m z y2}
   | @inject i v hv _ _ _=>have yp:=o t m v hv;refine⟨λe he=>?_,m⟩;rcases f7.mp he with rfl|z0;{exact yp};{exact t e z0}
 intro s c h;obtain⟨t,m⟩:=y1 h;exact⟨o t m,w t⟩
lemma GC {k n:Nat}{p:Nat->Nat}{t:Y iV}(hp:∀f,p f<2^k){a b:aR}{c:Nat}(pa:Path p n t a c)(z0:Step p n t a b){z:Y (Y aM)}(ha:js p t a∈z.flatten)(yy:BR (2^k) n (oM t) t (js p t a) z=true):js p t b∈z.flatten:=by
 have pb:Path p n t b (c+1):=.advance pa z0;obtain⟨l,yb⟩:=EN hp pa;obtain⟨_,y2⟩:=EN hp pb;obtain⟨h,zz⟩:=dh.mp yy
 cases z0 with
 | @combine x y o hx hy g=>
  rw[rN]
  by_cases y0:x=y
  . subst y0;cases o<;>simp_all
  have d:x∈q5 (2^k) (js p t a).1:=iY.mpr ⟨l x hx,m6.mpr hx⟩;have e:y∈q5 (2^k) (js p t a).1:=iY.mpr ⟨l y hy,m6.mpr hy⟩
  have q (u w:Nat) (ys:u∈q5 (2^k) (js p t a).1)
   (y1:w∈q5 (2^k) (js p t a).1) (j:u<w)
   (s:(if o then u|||w else u&&&w)=(if o then x|||y else x&&&y)) :
   il (js p t a) (if o then x|||y else x&&&y)∈z.flatten:=by
   have h1:=e8.mp h u ys;have h2:=e8.mp h1 w y1;simp only[j,decide_true,f9,fc,e9] at h2;have r:(js p t a).1.testBit (if o then x|||y else x&&&y)=false:=(by cases hc:(js p t a).1.testBit (if o then x|||y else x&&&y);{rfl};{exact absurd (m6.mp hc) g});cases o;{simp only[dD,fX] at s r ⊢;rw[<- s] at r ⊢;exact AQ (by simpa[r] using h2.2)};{simp only[fY] at s r ⊢;rw[<- s] at r ⊢;exact AQ (by simpa[r] using h2.1)}
  rcases dO y0 with j|x1;{exact q x y d e j rfl};{exact q y x e d x1 (by cases o<;>simp[Nat.or_comm,fH])}
 | @inject i v hv yz hi _=>rw[GU (λf _=>yb f) (λf _=>y2 f)];have yp:v∈q5 (2^k) (js p t a).1:=iY.mpr ⟨l v hv,m6.mpr hv⟩;have h1:=e8.mp zz v yp;have x0:(v==0)=false:=dx.mpr yz;simp only[x0,fc] at h1;have h2:=e8.mp h1 i (f1.mpr hi);rcases dw.mp h2 with m|zs;{rw[fT.mp m];exact ha};{exact AQ zs}
lemma Fg {k n t:Nat}{p:Nat->Nat}{z:Y iV}(hp:∀f,p f<2^k){a b:aR}{c:Nat}(pa:Path p n z a c)(q:Step p n z a b)(zz:t∈jG p z b.cg b.cL):B7 (2^k) n t ((List.range (2^k)).filter λx=>(x&&&t)==t) (oM z) z (js p z a)=true:=by
 have pb:Path p n z b (c+1):=.advance pa q;obtain⟨w,e⟩:=EN hp pa;obtain⟨_,g⟩:=EN hp pb;have r:(js p z b).1.testBit t=true:=m6.mpr zz;unfold B7;dsimp only
 cases q with
 | @combine x y j h hy _=>
  rw[rN] at r;simp only[il,f0,eN,te,dU] at r;rcases r with o|m;{simp[o]}
  . subst m
    by_cases l:x=y
    . subst l
      have:(if j then x|||x else x&&&x)=x:=by cases j<;>simp
      rw[this];simp only[eN];left;left;exact m6.mpr h
    simp only[eN];left;right;have s:x∈q5 (2^k) (js p z a).1:=iY.mpr ⟨w x h,m6.mpr h⟩;have u:y∈q5 (2^k) (js p z a).1:=iY.mpr ⟨w y hy,m6.mpr hy⟩;rcases dO l with zs|y0;{refine ed.mpr ⟨x,s,ed.mpr ⟨y,u,?_⟩⟩;cases j<;>simp[zs]};{refine ed.mpr ⟨y,u,ed.mpr ⟨x,s,?_⟩⟩;cases j<;>simp[y0,Nat.or_comm,fH]}
 | @inject i v hv z0 hi _=>rw[GU (λf _=>e f) (λf _=>g f)] at r;by_cases h0:(js p z a).1.testBit t=true;{simp[h0]};{have y1:(js p z a).1.testBit t=false:=dS.mpr h0;simp only[eN];right;have d:v∈q5 (2^k) (js p z a).1:=iY.mpr ⟨w v hv,m6.mpr hv⟩;refine ed.mpr ⟨v,d,dh.mpr ⟨by simpa using z0,?_⟩⟩;exact ed.mpr ⟨i,f1.mpr hi,by rw[Fx y1];exact r⟩}
lemma sI {k n t:Nat}{p:Nat->Nat}{y:Y iV}(hp:∀f,p f<2^k){B1 B2:Y (Y aM)}(y2:Bb B1 (js p y ⟨[],[]⟩)=true)(h0:BR (2^k) n (oM y) y (js p y ⟨[],[]⟩) B1=true)(h1:B1.all (λb=>b.all λa=>Bb B2 a&&BR (2^k) n (oM y) y a B2)=true)(zz:B2.all (λb=>b.all λa=> !B7 (2^k) n t ((List.range (2^k)).filter λx=>(x&&&t)==t) (oM y) y a)=true){s:aR}{c:Nat}(z0:Path p n y s c)(yb:c≤3)(zs:t∈jG p y s.cg s.cL):False:=by
 let e:=js p y ⟨[],[]⟩;have i:e∈B1.flatten:=AQ y2;have v:∀a∈B1.flatten,a∈B2.flatten/\BR (2^k) n (oM y) y a B2=true:=by intro a ha;rcases eH.mp ha with⟨b,hb,g⟩;have y1:=e8.mp (e8.mp h1 b hb) a g;obtain⟨h,l⟩:=dh.mp y1;exact⟨AQ h,l⟩
 have z:∀{u:aR},Path p n y u 1->js p y u∈B1.flatten:=by
  intro u pu
  cases pu with
  | advance p0 d=>cases p0;exact GC hp .start d i h0
 have w:∀{u:aR},Path p n y u 2->js p y u∈B2.flatten:=by
  intro u pu
  cases pu with
  | advance p1 d=>have y0:=z p1;obtain⟨h,l⟩:=v _ y0;exact GC hp p1 d h l
 have m (a:aM)(ha:a∈B2.flatten):B7 (2^k) n t ((List.range (2^k)).filter λx=>(x&&&t)==t) (oM y) y a=false:=by rcases eH.mp ha with⟨b,hb,g⟩;simpa using e8.mp (e8.mp zz b hb) a g
 cases z0 with
 | start=>have o:=m e (v e i).1;have j:B7 (2^k) n t ((List.range (2^k)).filter λx=>(x&&&t)==t) (oM y) y e=true:=(by simp[B7,e,js,m6.mpr zs]);rw[j] at o;exact dF o.symm
 | @advance u s r q d=>have hr:r=0\/r=1\/r=2:=(by omega);have hu:js p y u∈B2.flatten:=(by rcases hr with rfl|rfl|rfl;{cases q;exact (v e i).1};{exact (v _ (z q)).1};{exact w q});have j:=Fg hp q d zs;have o:=m _ hu;rw[j] at o;exact dF o.symm
lemma qA {p q:Nat->Nat}{x:Y iV}(z:∀r∈x,p r.1=q r.1/\p r.2=q r.2)(w:Y kh)(y:Y Nat):jG p x w y=jG q x w y:=by unfold jG;apply fZ (λxs:Y Nat=>(0::y++xs).dedup);apply List.flatMap_congr;rintro⟨a,b⟩ m;obtain⟨u,v⟩:=z (a,b) m;simp only[qo,u,v]
lemma yO {p q:Nat->Nat}{n:Nat}{o:Y iV}(w:∀r∈o,p r.1=q r.1/\p r.2=q r.2){s:aR}{c:Nat}(h:Path p n o s c):Path q n o s c:=by
 induction h with
 | start=>exact .start
 | @advance a b r u step g=>
  apply Path.advance g
  cases step with
  | @combine x y j l m z=>rw[qA w] at l m z;exact .combine j l m z
  | @inject i v k t f z=>rw[qA w] at k;exact .inject k t f z
inductive aV {N:Nat} (p:Nat->Nat) (bW:Y iV) (f v:Fin N->Nat)
   (paid:O (Fin N)) (w:Fin N):Prop where
 | bS : v w=p (f w) → aV p bW f v paid w
 | join {a b} : a < w → b < w → f w=f a|||f b → v w=v a|||v b →
   ((f a≠0\/v a≠0)->(f b≠0\/v b≠0)->(f a=0\/f b=0)->w∈paid) ->
   aV p bW f v paid w
 | dark {a b} : a < w → b < w → f a=0 → f b=0 → f w=0 → v w=v a&&&v b →
   (v a≠0->v b≠0->w∈paid)->aV p bW f v paid w
 | product {a b} : a < w → b < w → f a≠0 → f b≠0 → f w=0 → v w=v a&&&v b →
   (f a,f b)∈bW->aV p bW f v paid w
lemma Update.imp {p n bW s s' a b}(h:Update p n bW s s' a)(z:a->b):Update p n bW s s' b:=h.imp_right (λ⟨m,k⟩=>⟨z m,k⟩)
lemma Fz {N n t fuel:Nat}{p:Nat->Nat}{bW:Y iV}{f v:Fin N->Nat}{k:O (Fin N)}(z0:∀w,aV p bW f v k w)(zs:p 0=0)(y0:∀a b,p (a|||b)=p a|||p b)(ys:∀w,f w≠0->∃i<n,(f w).testBit i=true)(y2:k.card≤fuel){zz:Fin N}(fz:f zz=0)(vt:v zz=t):∃s c,Path p n bW s c/\c≤fuel/\t∈jG p bW s.cg s.cL:=by
 have yz:∀w (s:aR),(∀j<w,rU p bW s (f j) (v j))->∃d,Update p n bW s d (w∈k)/\rU p bW d (f w) (v w):=by
  intro w s r
  cases z0 w with
  | bS hv=>refine⟨s,g3 rfl,?_⟩;by_cases z:f w=0;{simpa[rU,z,hv,zs] using pX p bW s.cg s.cL};{simp only[rU,z,fX,hv];exact f3.mpr (fp.mpr ⟨0,wG _ _,by simp⟩)}
  | @product a b la lb fa fb fw val mn=>have l:=r a la;have o:=r b lb;simp only[rU,fa,fb,fX] at l o;exact⟨s,g3 rfl,by simpa[rU,fw,val] using l7 (bs:=s.cL) mn l o⟩
  | @dark a b la lb h g fw val e=>have l:=r a la;have o:=r b lb;simp only[rU,h,g,fY] at l o;obtain⟨d,up,q⟩:=xH (n:=n) false l o;exact⟨d,up.imp (λ⟨x,y⟩=>e x y),by simpa[rU,fw,val] using q⟩
  | @join a b la lb fw val e=>have l:=r a la;have o:=r b lb;by_cases h:f a=0;{by_cases g:f b=0;{simp only[rU,h,g,fY] at l o;obtain⟨d,up,q⟩:=xH (n:=n) true l o;refine⟨d,up.imp (λ⟨x,y⟩=>e (.inr x) (.inr y) (.inl h)),?_⟩;simpa[rU,fw,val,h,g] using q};{obtain⟨i,y1,hf⟩:=ys b g;simp only[rU,h,fY] at l;simp only[rU,g,fX] at o;obtain⟨d,up,q⟩:=GF y1 hf o l;refine⟨d,up.imp (λx=>e (.inr x) (.inl g) (.inl h)),?_⟩;simpa[rU,fw,val,h,g,Nat.or_comm] using q}};{by_cases g:f b=0;{obtain⟨i,y1,hf⟩:=ys a h;simp only[rU,g,fY] at o;simp only[rU,h,fX] at l;obtain⟨d,up,q⟩:=GF y1 hf l o;refine⟨d,up.imp (λy=>e (.inl h) (.inr y) (.inr g)),?_⟩;simpa[rU,fw,val,h,g] using q};{simp only[rU,h,g,fX] at l o;have yy:f a|||f b≠0:=(by intro z;have u:=Nat.left_le_or (n:=f a) (m:=f b);rw[z] at u;exact h (d6 u));refine⟨s,g3 rfl,?_⟩;simpa[rU,fw,val,yy] using AU (s:=s) (y0 _ _) l o}}
 obtain⟨s,c,yb,yp,all⟩:=Ah p n bW f v k yz;exact⟨s,c,yb,yp.trans y2,by simpa[rU,fz,vt] using all zz⟩
end EB
namespace G4.a8.au.aA
open Finset
open scoped BigOperators
variable {N:Nat} {D:au N} (S:D.aA)
def Cg (P:O (Fin N)):O (Fin N):=univ.filter λw=>D.bT P w=true/\((D.b8 w).filter λv=>D.bT P v=true).card=2
lemma lBC (P:O (Fin N))(j:D.bT P S.output=true):(Cg (D:=D) P).card+1≤S.bU+P.card:=by
 classical
 let A:=univ.filter λw=>D.bT P w=true;let B:=Cg (D:=D) P;let I:=D.bS ∩ A;let F:=λw=>(D.b8 w ∩ A).card;have u {w}:w∈A<->D.bT P w=true:=(by simp[A]);have m:S.output∈A:=u.mpr j;have n:I⊆P:=(by intro w a;obtain⟨o,t⟩:=gg.mp a;simpa[D.ce P w o] using u.mp t);have y {w}:w∈B<->w∈A/\F w=2:=(by have e:(D.b8 w).filter (λv=>D.bT P v=true)=D.b8 w ∩ A:=(by ext v;simp[A]);simp[B,Cg,e,u,F]);have k (w) (t:w∈A) (d:w∉D.bS):0<F w:=by have h:=u.mp t;rw[D.cl P w d] at h;obtain⟨p,l,v⟩:∃p∈D.b8 w,D.bT P p=true:=(by split at h;{exact dW h};{obtain⟨p,l⟩:=gv.mp (by rw[D.cz w d];decide);exact⟨p,l,dW h p l⟩});exact gv.mpr ⟨p,gg.mpr ⟨l,u.mpr v⟩⟩
 have lower (w:Fin N):(if w∈A then 1 else 0)+(if w∈B then 1 else 0) ≤
  F w+(if w∈I then 1 else 0):=by
  by_cases t:w∈A;{by_cases o:w∈D.bS;{have z:F w=0:=(by simp[F,D.bZ w o]);simp[y,t,I,o,z]};{have h:=k w t o;by_cases b:F w=2<;>simp[y,t,I,o,b];omega}};{simp[t,y]}
 have r:=e1 (s:=(univ:O (Fin N))) (λw _=>lower w);simp only[gr,sum_boole,gd,ga,fQ] at r;have x:=kG D.b8 A;change (∑ v∈A,D.bf v)=∑ w:Fin N,F w at x;have zero:D.bf S.output=0:=(by simp[bf,S.cA]);have e:=sum_erase_add A D.bf m;rw[zero,fy] at e
 have c:=e1 (s:=A.erase S.output) (f:=D.bf)
  (g:=λw=>D.bf w-1+1) (λw _=>by omega)
 rw[gr] at c;simp only[sum_const_nat,mul_one] at c
 have q:=g4 (f:=λw=>D.bf w-1)
  (g7 (A.erase S.output))
 change _≤S.bU at q;have i:=card_erase_add_one m;have gS:=gn n;change B.card+1≤S.bU+P.card;omega
end G4.a8.au.aA
namespace Target.a7
open G4 G4.a8 G4.a9 G4.ad Target Finset aj
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
def q9:O (Fin N):=univ.image K.bo.bj
def pS (r:Fin 5)(c:Fin 6):O (Fin N):={K.bo.bj (K.qm (fJ 6 r)),K.bo.bj (K.qm (fU 5 c))}
def th (w:Fin N):Nat:=hO (λr c=>D.bT (pS K r c) w)
lemma yK (r:Fin 5)(c:Fin 6):pS K r c⊆q9 K:=by simp[pS,q9,insert_subset_iff]
lemma kl {w:Fin N}(y:ju K w≠0\/th K w≠0):D.bT (q9 K) w=true:=by rcases y with z|x;{obtain⟨j,v⟩:=(ik K w).mp z;exact D.zn (by simp[q9]:{K.bo.bj j}⊆q9 K) w v};{obtain⟨r,c,v⟩:=(p4 _).mp x;exact D.zn (yK K r c) w v}
lemma zc:th K S.output=164450796:=by
 have z:(λr c=>D.bT (pS K r c) S.output)=(λr c=>qX r.val c.val):=by
  funext r c
  apply eP.mpr;exact (K.hX (fJ 6 r) (fU 5 c)).trans (K.bM r c)
 rw[th,z];decide +kernel
lemma wZ:ju K S.output=0:=by
 by_contra y
 obtain⟨j,z⟩:=(ik K _).mp y;rw[S.c5 _ (K.bo.cWrR j)] at z;contradiction
lemma xi (m:aN)(a b:Nat):rV m (a|||b)=rV m a|||rV m b:=by
 simp only[<- iX,aj.phys,<-nk];apply fZ hO
 funext r c
 simp only[f0]
 ac_rfl
lemma x5 (m:aN):rV m 0=0:=by rw[<-iX,aj.phys];simpa using aj.oZ
lemma zD (w:Fin N)(z:w∈D.bS):th K w=rV K.bq (ju K w):=by
 rw[<-iX,aj.phys,th];apply fZ hO
 funext r c
 let i:=K.qm (fJ 6 r);let j:=K.qm (fU 5 c);change D.bT (pS K r c) w=((ju K w).testBit i.val||(ju K w).testBit j.val);rw[B8,B8];simp[D.ce _ _ z,pS,i,j]
lemma Fj {w:Fin N}(y:w∉D.bS)(o:Bool):th K w=if D.bX w then th K (gG K w o)|||th K (gG K w (!o)) else th K (gG K w o)&&&th K (gG K w (!o)):=by
 have z:=(nJ K y o).2.2.2
 cases x:D.bX w
 . simp only[dD,fX,th,<-um];apply fZ hO
   funext r c
   simp[D.cl _ _ y,z,x]
 . simp only[fY,th,<-nk];apply fZ hO
   funext r c
   simp[D.cl _ _ y,z,x]
end Target.a7
namespace Target.a7
open G4 G4.a8 G4.a9 G4.ad Target Finset aj
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
def pY:O (Fin N):=au.aA.Cg (D:=D) (q9 K) \ (xO K∪prds K)
lemma EZ {w:Fin N}(u:w∉D.bS)(o:Bool)(s:D.bT (q9 K) (gG K w o)=true)(t:D.bT (q9 K) (gG K w (!o))=true):w∈au.aA.Cg (D:=D) (q9 K):=by have e:=nJ K u o;have b8:=e.2.2.2;have y:=e.2.2.1.symm;have r:D.bT (q9 K) w=true:=(by rw[D.cl _ _ u,b8];cases D.bX w<;>simp[s,t]);have z:({gG K w o,gG K w (!o)}:O (Fin N)).filter (λv=>D.bT (q9 K) v=true)={gG K w o,gG K w (!o)}:=(by apply Finset.filter_true_of_mem;intro v x;rcases dY.mp x with rfl|x;{exact s};{rw[dp.mp x];exact t});simp only[au.aA.Cg,dZ,gm,true_and,r,b8,z,Finset.card_pair y]
lemma u2:xO K⊆au.aA.Cg (D:=D) (q9 K):=by intro w h;obtain⟨v,u,left,right⟩:=(dZ.mp h).2;have val:=CY K v false;simp only[u,fY] at val;have x:(oA K (w,false)).1≠0:=(by intro z;exact right (by simpa[z] using val.symm));have y:(oA K (w,false)).2≠0:=(by intro z;exact left (by simpa[z] using val.symm));exact EZ K v false (kl K (.inl x)) (kl K (.inl y))
lemma oG (R:aJ K qs){w:Fin N}(z:w∈prds K):∃o,oA K (w,o)∈kq (j6 K (R.first++R.bR)):=by have m:=R.sameGates.mem_iff.mpr (by simpa[oX] using z);obtain⟨⟨g,o⟩,y,x⟩:=fp.mp m;change g=w at x;subst g;exact⟨o,by rw[jT];exact List.mem_map_of_mem y⟩
lemma pCt (R:aJ K qs)(z u q:Nat)(j:S.bU≤q)(s:(kq (j6 K (R.first++R.bR))).all sQ=true)(r:z≤(xO K).card)(n:q+(bI K.bq).length<2+u+z+(kq (j6 K (R.first++R.bR))).length)(y:th K S.output≠0):(pY K).card≤u:=by
 classical
 let L:=au.aA.Cg (D:=D) (q9 K);let A:=xO K;let B:=prds K;have l:B⊆L:=(by intro w i;obtain⟨o,x⟩:=oG K R i;have h:=e8.mp s _ x;have gC:(oA K (w,o)).1≠0/\(oA K (w,o)).2≠0:=(by have p:=(dh.mp h).1;simpa[e9] using p);exact EZ K (dZ.mp i).2.1 o (kl K (.inl gC.1)) (kl K (.inl gC.2)));have k:A∪B⊆L:=union_subset (u2 K) l
 have e:Disjoint A B:=du.mpr (λw f l=>by
  have m:=(dZ.mp f).2.2.1;have no:=(dZ.mp l).2.2.1;rw[m] at no
  contradiction)
 have v:=card_sdiff_add_card_eq_card k;rw[gu e] at v;have t:=S.lBC (q9 K) (kl K (.inr y));have gS:(q9 K).card≤(bI K.bq).length:=(Finset.card_image_le.trans (by simp));have g:=oY K R;change (pY K).card+(A.card+B.card)=L.card at v;change L.card+1≤_ at t;change z≤A.card at r;change _=B.card at g;omega
end Target.a7
namespace Target.a7
open G4 G4.a8 G4.a9 G4.ad Target Finset aj
variable {N:Nat} {D:au N} {S:D.aA} (K:aD S)
lemma rRB (R:aJ K qs)(t:Y Nat)(bW:Y (Nat×Nat))(n:∀r∈kq (j6 K (R.first++R.bR)),sQ r=true/\(r∈bW\/r.swap∈bW))(w:Fin N):EB.aV (λf=>EB.nO t (rV K.bq f)) bW (ju K) (λv=>EB.nO t (th K v)) (pY K) w:=by
 classical
 by_cases q:w∈D.bS
 . exact .bS (fZ (EB.nO t) (zD K w q))
 have earlier (o:Bool):gG K w o<w:=D.earlier (nJ K q o).1;have x {j:Fin N} (h:ju K j≠0\/EB.nO t (th K j)≠0) : D.bT (q9 K) j=true:=by apply kl K;exact h.imp_right (λnz z=>nz (by simp[z,EB.y7]))
 by_cases k:w∈prds K
 . obtain⟨o,l⟩:=oG K R k;obtain⟨tw,d⟩:=n _ l;let a:=gG K w o;let b:=gG K w (!o);have gC:(ju K a≠0/\ju K b≠0)/\ju K a&&&ju K b=0:=(by simpa[sQ,oA,a,b,e9] using tw);have p:=(dZ.mp k).2.2.1;have s:ju K w=0:=(by simpa[p,oA,a,b,gC.2] using CY K q o);have m:EB.nO t (th K w)=EB.nO t (th K a)&&&EB.nO t (th K b):=(by rw[Fj K q o];simp[p,a,b,EB.zg]);rcases d with ab|ba;{exact .product (earlier o) (earlier (!o)) gC.1.1 gC.1.2 s m ab}
   . exact .product (earlier (!o)) (earlier o) gC.1.2 gC.1.1 s
      (m.trans (fH ..)) ba
 let a:=gG K w false;let b:=gG K w true
 cases p:D.bX w
 . have u:ju K a=0/\ju K b=0:=by
    simpa[p,oA,a,b] using (kP K q false).not.mp k
   have s:ju K w=0:=(by simpa[p,oA,a,b,u.1,u.2] using CY K q false);have m:EB.nO t (th K w)=EB.nO t (th K a)&&&EB.nO t (th K b):=(by rw[Fj K q false];simp[p,a,b,EB.zg]);apply EB.aV.dark (earlier false) (earlier true) u.1 u.2 s m;intro g i
   exact gk.mpr ⟨EZ K q false (x (.inr g)) (x (.inr i)),
    by simp[xO,p,k]⟩
 . have s:ju K w=ju K a|||ju K b:=by
    simpa[p,oA,a,b] using CY K q false
   have m:EB.nO t (th K w)=EB.nO t (th K a)|||EB.nO t (th K b):=(by rw[Fj K q false];simp[p,a,b,EB.AM]);apply EB.aV.join (earlier false) (earlier true) s m;intro ha hb z;refine gk.mpr ⟨EZ K q false (x ha) (x hb),?_⟩;have y:w∉xO K:=(by intro c;have e:=(dZ.mp c).2.2.2;change ju K a≠ju K w/\ju K b≠ju K w at e;rcases z with az|bz;{exact e.2 (by dsimp only[a,b] at s ⊢;rw[az,fP] at s;exact s.symm)};{exact e.1 (by dsimp only[a,b] at s ⊢;rw[bz,Nat.or_zero] at s;exact s.symm)});simp[y,k]
lemma vRB (R:aJ K qs)(u:Y Nat)(y:Nat)(v:Y (Nat×Nat))(z:∀r∈kq (j6 K (R.first++R.bR)),sQ r=true/\(r∈v\/r.swap∈v))(x:(pY K).card≤y):∃s c,EB.Path (λf=>EB.nO u (rV K.bq f)) (bI K.bq).length v s c/\c≤y/\EB.nO u 164450796∈EB.jG (λf=>EB.nO u (rV K.bq f)) v s.cg s.cL:=by
 apply EB.Fz (rRB K R u v z)
  (by simp[x5,EB.y7])
  (λa b=>by rw[xi,EB.AM]) _ x (wZ K)
  (fZ (EB.nO u) (zc K))
 intro w p;obtain⟨q,t⟩:=(ik K w).mp p;exact⟨q.val,q.isLt,(B8 K w q).trans t⟩
end Target.a7
namespace Target.a7
open G4 G4.a9 G4.ad G4.a8 Target EB
structure ER where
 bq:aN
 bW:Y (Nat×Nat)
 bO:Y (Nat×Nat)
 bP:Y Nat
 bE:Nat
 bQ:Nat
 B1:Y (Y EB.aM)
 B2:Y (Y EB.aM)
def ER.bN (e:ER)(f:Nat):Nat:=((e.bO.find? (λx=>x.1==f)).map Prod.snd).getD 0
def ER.Valid (e:ER):Prop:=
 let n:=(bI e.bq).length;let k:=e.bP.length;let t:=EB.nO e.bP iB;let z:=(List.range (2^k)).filter λx=>(x&&&t)==t;let gC:=EB.oM e.bW;let y:=EB.js e.bN e.bW ⟨[],[]⟩
 e.bQ≤3/\
 e.bO.all (λx=>decide (x.2<2^k))=true/\
 (gC.all λf=>EB.nO e.bP (rV e.bq f)==e.bN f)=true/\
 EB.Bb e.B1 y=true/\
 EB.BR (2^k) n gC e.bW y e.B1=true/\
 e.B1.all (λb=>b.all λa=>EB.Bb e.B2 a&&EB.BR (2^k) n gC e.bW a e.B2)=true/\
 e.B2.all (λb=>b.all λa=> !EB.B7 (2^k) n t z gC e.bW a)=true
def AZ (y x:Y Nat)(k:Nat)(z:Nat):aM:=(y.getD (z&&&63) 0, (List.range k).map λi=>x.getD ((z>>>(6*(i+1)))&&&63) 0)
def zO (a:aM)(z:Y (Y aM)):Y (Y aM):=let h:=wx a;z.mapIdx λi b=>if i==h then a::b else b
def yt (z x:Y Nat)(k:Nat)(y:Y Nat):Y (Y aM):=y.foldl (λw c=>zO (AZ z x k c) w) (f2 31 [])
def A8 (e:ER):Bool:=
 let n:=(bI e.bq).length;let w:=2^e.bP.length;let t:=EB.nO e.bP iB;let gC:=EB.oM e.bW;let v:=EB.js e.bN e.bW ⟨[],[]⟩;let b1:=e.B1;let b2:=e.B2;let z:=(List.range n).filter λi=>e.bW.any λr=>r.1.testBit i||r.2.testBit i
 ble e.bQ 3 &&
 e.bO.all (λx=>Nat.blt x.2 w) &&
 (gC.all λf=>beq (EB.nO e.bP (rV e.bq f)) (e.bN f)) &&
 EB.qc b1 v &&
 EB.Ar w z gC e.bW v b1 &&
 b1.all (λb=>b.all λa=>EB.qc b2 a&&EB.Ar w z gC e.bW a b2) &&
 (if beq w 16&&(beq t 7||beq t 13) then
  b2.all (λb=>b.all λa=>a.2.all (λx=>Nat.blt x 65536)&& !EB.CX t z gC e.bW a)
  else let y:=(List.range w).filter λx=>(x&&&t)==t
   b2.all (λb=>b.all λa=> !EB.B7 w n t y gC e.bW a))
lemma Be (e:ER)(h:A8 e=true):e.Valid:=by
 unfold A8 at h;dsimp only at h;simp only[e9] at h;refine⟨fV.mp h.1.1.1.1.1.1,?_,?_,?_,?_,?_,?_⟩;{exact e8.mpr λx v=>f5 (fS.mp (e8.mp h.1.1.1.1.1.2 x v))};{exact e8.mpr λf l=>fT.mpr (fR.mp (e8.mp h.1.1.1.1.2 f l))};{rw[<- EB.xw];exact h.1.1.1.2};{exact EB.rf h.1.1.2};{refine e8.mpr λb s=>e8.mpr λa r=>?_;have q:=dh.mp (e8.mp (e8.mp h.1.2 b s) a r);exact dh.mpr ⟨(EB.xw e.B2 a)▸q.1,EB.rf q.2⟩}
 . have w:=h.2;split at w;{rename_i p;simp only[eN,fR] at p;obtain⟨o,m⟩:=p;rw[e8] at w ⊢;intro b s;have z:=w b s;rw[e8] at z ⊢;intro a r;have y:=dh.mp (z a r);have t:a.2.all (λx=>decide (x<65536))=true:=e8.mpr λx v=>f5 (fS.mp (e8.mp y.1 x v));have u:=EB.BI (n:=(bI e.bq).length) (gC:=EB.oM e.bW) (bW:=e.bW) m t;rw[o];rw[<- u];exact y.2};{exact w}
def ER.vU (e:ER)(m:aN)(y:Y (Nat×Nat)):Bool:=
 match e.bq==m with
 |false=>false
 |true=>
  match y.all sQ with
  |false=>false
  |true=>
   match y.all (λr=>e.bW.contains r||e.bW.contains r.swap) with
   |false=>false
   |true=>let n:=(bI m).length;match Nat.blt (Nat.add 6 n) (Nat.add (Nat.add (Nat.add 2 e.bQ) (Nat.add e.bE 1)) y.length) with | false=>false | true=>let z:=shiftLeft 1 n;let x:=hQ z y;!(vV n z x e.bE 4 (kO z x y []))
lemma tC {N:Nat}{D:au N}{S:D.aA}(K:aD S)(w:S.bU≤6)(R:aJ K qs)(e:ER)(z:e.vU K.bq (kq (j6 K (R.first++R.bR)))=true)(m:e.Valid):False:=by
 let v:=kq (j6 K (R.first++R.bR));let n:=(bI K.bq).length
 obtain⟨⟨hm,o⟩,k,j,d⟩:=(show
  ((e.bq=K.bq)/\v.all sQ=true)/\
  ((v.all λr=>e.bW.contains r||e.bW.contains r.swap)=true)/\
  (6+n<2+e.bQ+(e.bE+1)+v.length)/\
  vV n (1<<<n) (hQ (1<<<n) v) e.bE 4 (kO (1<<<n) (hQ (1<<<n) v) v [])=false from by
  unfold ER.vU at z;dsimp only at z;cases b:(e.bq==K.bq)<;>rw[b] at z;{cases z}
  . cases h2:v.all sQ<;>rw[h2] at z;{cases z}
    . cases h3:v.all (λr=>e.bW.contains r||e.bW.contains r.swap)<;>rw[h3] at z;{cases z}
      . cases h4:Nat.blt (Nat.add 6 n) (Nat.add (Nat.add (Nat.add 2 e.bQ) (Nat.add e.bE 1)) v.length)<;>rw[h4] at z;{cases z}
        . exact⟨⟨fT.mp b,rfl⟩,rfl,fS.mp h4,by simpa using z⟩)
 have lb:=wU K R w e.bE 4 d;have nz:th K S.output≠0:=(by rw[zc];decide);have gL:=pCt K R (e.bE+1) e.bQ 6 w o lb j nz
 obtain⟨s,c,i,y0,y1⟩:=vRB K R e.bP e.bQ e.bW
  (λr h=>⟨e8.mp o r h,
   by exact (dw.mp (e8.mp k r h)).imp d8.mp d8.mp⟩)
  gL
 obtain⟨z0,zz,u,y2,h0,b,zs⟩:=m
 have hp:∀f,e.bN f<2^e.bP.length:=by
  intro f;unfold ER.bN
  cases l:e.bO.find? (λx=>x.1==f) with
  |none=>exact eX _
  |some x=>exact dW (e8.mp zz x (List.mem_of_find?_eq_some l))
 have eq:∀f∈EB.oM e.bW,
  EB.nO e.bP (rV K.bq f)=e.bN f:=by
  intro f hf;have a:=e8.mp u f hf;simpa[hm] using a
 have t:∀r∈e.bW,
  EB.nO e.bP (rV K.bq r.1)=e.bN r.1/\
  EB.nO e.bP (rV K.bq r.2)=e.bN r.2:=
  λr h=>⟨eq r.1 (EB.lf h),eq r.2 (EB.BF h)⟩
 have y:=EB.yO
  (p:=λf=>EB.nO e.bP (rV K.bq f)) (q:=e.bN) t i
 have g:EB.nO e.bP iB∈EB.jG e.bN e.bW s.cg s.cL:=(by rw[<- EB.qA (p:=λf=>EB.nO e.bP (rV K.bq f)) (q:=e.bN) t];exact y1);rw[<- hm] at y;exact EB.sI hp y2 h0 b zs y (Nat.le_trans y0 z0) g
def bt0:Y (Y aM):=yt [2065,2067,2069,2577,18449,34833] [1,2,4,16,17,34,68,512,2048,2049,2050,2052,2560,8704,16384,32768,32784,34816,49152] 8 [0x483ce0c7080,0x40483ce0c7080,0x1483ce0c7080,0x2883ce0c7080,0x483d20c7080,0x90483ce0c7081,0x483ce0cc082,0x2883ce0cc082,0x483d20c72c3,0x483ce407084,0x483ce0c7085,0x513ce0c7085,0x513ce0cd085,0x1513ce0cd085,0x513ce0c7185]
def bt1:Y (Y aM):=yt [2065,2067,2069,2071,2099,2133,2577,2579,2581,10769,14865,18449,18451,18453,19473,34833,34835,34837,34867,34901,35345,43537,51217,51221,51473,51729] [1,2,4,5,10,12,16,17,34,48,68,80,512,513,514,2048,2049,2050,2051,2052,2058,2560,8208,8704,16384,16385,16388,32768,32769,32770,32772,32784,32802,32836,33280,34816,34833,34850,34884,41472,43520,49152,49168] 8 [0x4f6d818c080,0x704f6d818c080,0x20f6d818c080,0x720f6d818c080,0x44f6d818c080,0x744f6d818c080,0x94f6d818c080,0x4f6e918c080,0x704f6e918c080,0x20f6e918c080,0x44f6e918c080,0x1004f6d818c081,0x1204f6d818c081,0x2404f6d818c081,0x1020f6d818c081,0x1044f6d818c081,0x1004f6e918c081,0x1004f6d824c081,0x1004f6e918c141,0x4f6d8195082,0x304f6d8195082,0x704f6d8195082,0x10f6d8195082,0x20f6d8195082,0x44f6d8195082,0x344f6d8195082,0x744f6d8195082,0x50f6d8195082,0x94f6d8195082,0x4f6e9195082,0x44f6e9195082,0x1004f6d8195083,0x1044f6d8195083,0x1004f6d818c084,0x4f6d8195085,0x44f6d8195085,0x4f6d82d5085,0x44f6d82d5085,0x4f6e918c4c6,0x704f6e918c4c6,0x20f6e918c4c6,0x38f6e918c4c6,0x44f6e918c4c6,0xd04f6e918c4c7,0x1004f6e918c4c7,0x4f6e91954c8,0x44f6e91954c8,0x4f6e918c4c9,0x4f6e958c4ca,0x4f6d87cc08b,0x704f6d87cc08b,0x1904f6d87cc08b,0x20f6d87cc08b,0x44f6d87cc08b,0x74f6d87cc08b,0x4f6d8a8c08b,0x1004f6d87cc08c,0x4f6d87d508d,0x44f6d87d508d,0x4f6d87cc08e,0x4f6d818c08f,0x704f6d818c08f,0x20f6d818c08f,0x44f6d818c08f,0x74f6d818c08f,0x636d818c08f,0x70636d818c08f,0x2236d818c08f,0x4636d818c08f,0x7636d818c08f,0x4f6e918c08f,0x636e918c08f,0x636d819708f,0x70636d819708f,0x2236d819708f,0x72236d819708f,0x4636d819708f,0x7636d819708f,0x8236d819708f,0x9636d819708f,0x636e919708f,0x2236e919708f,0x636d818c28f,0x70636d818c28f,0x2236d818c28f,0x4636d818c28f,0x7636d818c28f,0x636e918c28f,0x636d819728f,0x2236d819728f,0x1004f6d818c090,0x1c04f6d818c090,0x100636d818c090,0x1c0636d818c090,0x100636d8197090,0x1c0636d8197090,0x102236d8197090,0x100636d818c290,0x1c0636d818c290,0x4f6d8195091,0x44f6d8195091,0x636d8195091,0x4636d8195091,0x636d81a2091,0x7636d81a2091,0x636d81a7091,0x2236d81a7091,0x7636d81a7091,0x8236d81a7091,0x636d81a8091,0x2236d81a8091,0x4636d81a8091,0x9636d81a8091,0x636d8195291,0x4636d8195291,0x1c2236d8197092,0x636d81a2293,0x7636d81a2293,0x4f6e918c4d4,0x636e918c4d4,0x636e91974d4,0x2236e91974d4,0x636e918c794,0x636e918c854,0x636e918c994,0x636e9197795,0x2236e9197795,0x4f6d87cc096,0x636d87cc096,0x4f6e97cc096,0x636d87d7096,0x2236d87d7096,0x636d87cc296,0x636d87e2097,0x7636d87e2097,0x636d87cc698,0x4f6e97cc4d9]
def F5:ER:=⟨[(0,0),(2,3),(4,2)],[(1,136),(2,69),(20,201),(24,32)],[(1,2),(2,4),(20,15),(24,1),(32,0),(69,14),(136,9),(201,11)],[23,24,27,29],5,3,bt0,bt1⟩
lemma u0:A8 F5=true:=by decide +kernel
lemma bv0:F5.Valid:=Be F5 u0
def bt2:Y (Y aM):=yt [385,387,393,401,33153] [1,2,8,128,129,130,136,256,257,514,2056,4096,32768,32896,33024,36864] 8 [0xc0c10073022c0,0xc0c50073022c0,0xc0c90073022c0,0xc0c12073022c0,0xc0c100730a2c0,0xc0c900730a2c0,0xc0c11073022c1,0xc0c10073023c2,0xc0c10073062c3,0xc0c50073062c3,0xc0c10073022c4,0xc3410073022c4,0xc3490073022c4,0xc0c100e3022c4]
def bt3:Y (Y aM):=yt [385,387,393,395,401,403,409,899,2441,4497,33153,33155,33161,33169,33667,37249] [1,2,8,9,10,17,34,128,129,130,131,136,162,256,257,514,768,2056,2304,4096,4352,12288,32768,32769,32770,32776,32896,33024,33153,33282,33410,34952,36864] 8 [0x161c100d5824c0,0x161c900d5824c0,0x161cf00d5824c0,0x161de00d5824c0,0x161c138d5824c0,0x161c938d5824c0,0x161cf38d5824c0,0x161c100d5914c0,0x161c900d5914c0,0x161cf00d5914c0,0x161de00d5914c0,0x161c138d5914c0,0x161cf38d5914c0,0x161c120d5824c1,0x161c920d5824c1,0x161cf20d5824c1,0x161c128d5824c1,0x161c170d5824c1,0x161c120d5914c1,0x161cf20d5914c1,0x161c120d582541,0x161c100d582802,0x161c400d582802,0x161c900d582802,0x161cf00d582802,0x161c138d582802,0x161c10cd582803,0x161c120d582803,0x161c100d58b4c4,0x161c600d58b4c4,0x161c900d58b4c4,0x161cc00d58b4c4,0x161cf00d58b4c4,0x161de00d58b4c4,0x161c114d58b4c4,0x161c914d58b4c4,0x161c138d58b4c4,0x161c938d58b4c4,0x161c120d58b4c5,0x161c920d58b4c5,0x161c100d58b806,0x161c900d58b806,0x161c120d5824c7,0x161c12105824c7,0x161c100d582808,0x161c1012582808,0x161c100d591808,0x161cf00d591808,0x161c100d58b4c9,0x161c900d58b4c9,0x161c101458b4c9,0x161c901458b4c9,0x161c100d59f4c9,0x161c900d59f4c9,0x161cf00d59f4c9,0x161de00d59f4c9,0x161c100d5824ca,0x1668100d5824ca,0x161c900d5824ca,0x1668900d5824ca,0x161cf00d5824ca,0x1668f00d5824ca,0x161d800d5824ca,0x1669800d5824ca,0x1669d00d5824ca,0x1669e00d5824ca,0x161c138d5824ca,0x1668138d5824ca,0x1668f38d5824ca,0x161c101b5824ca,0x1668101b5824ca,0x161c901b5824ca,0x161cf01b5824ca,0x1668f01b5824ca,0x161d801b5824ca,0x1669801b5824ca,0x161c139b5824ca,0x161c100d5914ca,0x1668100d5914ca,0x161cf00d5914ca,0x1668f00d5914ca,0x161c101b5914ca,0x161cf01b5914ca,0x161c120d5824cb,0x1668120d5824cb,0x1668f20d5824cb,0x161c15cd5824cb,0x166815cd5824cb,0x161c121b5824cb,0x161c15db5824cb,0x161c100d58280c,0x1668100d58280c,0x1668f00d58280c,0x161c101b58280c,0x161c100d58b4cd,0x1668100d58b4cd,0x161c900d58b4cd,0x1668900d58b4cd,0x1668f00d58b4cd,0x1669e00d58b4cd,0x161c101b58b4cd,0x161c901b58b4cd,0x1668f5cd5824ce,0x161c100d5994cf,0x1668100d5994cf,0x1668f00d5994cf,0x161d800d5994cf,0x1669800d5994cf,0x1669d00d5994cf,0x161c101b5994cf,0x161d801b5994cf]
def F4:ER:=⟨[(0,0),(2,5),(3,2)],[(4,10),(6,128),(16,73),(33,78)],[(4,12),(6,15),(10,3),(16,0),(33,7),(73,1),(78,15),(128,8)],[12,13,19,22],5,3,bt2,bt3⟩
lemma u1:A8 F4=true:=by decide +kernel
lemma bv1:F4.Valid:=Be F4 u1
def bt4:Y (Y aM):=yt [385,387,393,395,401,33153] [1,2,8,128,129,130,136,256,257,514,2056,4096,32768,32896,33024,36864] 8 [0x330730b080040,0x330730b280040,0x330730b088040,0x330730b080140,0x330730b080240,0x330730b084041,0x330730f080042,0x330730f084043,0x330730b180044,0x330730b080045,0xd30730b080045,0x330e30b080045,0xd30730b080245]
def bt5:Y (Y aM):=yt [385,387,393,395,401,403,409,411,899,907,2441,2443,4497,33153,33155,33161,33163,33169,33667,33675,37249] [1,2,8,9,10,17,34,128,129,130,131,136,137,256,257,514,768,2056,2304,4096,4352,12288,32768,32769,32770,32776,32896,33024,33153,33282,33410,34952,36864,45056] 8 [0x758d593080040,0x758d593440040,0x758d59308e040,0x758d59344e040,0x758d593080240,0x758d593440240,0x758d59308e240,0x758d5930803c0,0x758d5934403c0,0x758d59308e3c0,0x758d593080780,0x758d593088041,0x758d595088041,0x758d593448041,0x758d59308a041,0x758d59508a041,0x758d59309c041,0x758d593088241,0x758d5930883c1,0x758d5a0080042,0x758d5a008e042,0x758d5a0080102,0x758d5a0080242,0x758d5a00803c2,0x758d5a0083043,0x758d5a0088043,0x758d5a1088043,0x758d5a008a043,0x758d5a108a043,0x758d5a008c043,0x758d5a009c043,0x758d5a0088103,0x758d5a0088243,0x758d5a00883c3,0x758d5932c0044,0x758d5932c5044,0x758d5932ce044,0x758d5932c0184,0x758d5932c0244,0x758d5932c03c4,0x758d5932c8045,0x758d5a02c0046,0x758d5a02c8047,0x758d593088048,0x7590593088048,0x758d5a0088049,0x75905a0088049,0x758d5a008004a,0x75925a008004a,0x758d5a044004a,0x758d5a008804b,0x75925a008804b,0x758d5a044804b,0x758d5932c004c,0x75945932c004c,0x758d5937c004c,0x758d59308004d,0x1a58d59308004d,0x759b59308004d,0x1a59b59308004d,0x758d59344004d,0x1a58d59344004d,0x759b59344004d,0x758d59308e04d,0x1a58d59308e04d,0x759b59308e04d,0x758d59308024d,0x1a58d59308024d,0x759b59308024d,0x758d5930803cd,0x1a58d5930803cd,0x759b5930803cd,0x1a59b5930803cd,0x1a58d5934403cd,0x1a58d59308e3cd,0x758d59308060d,0x1a58d59308060d,0x759b59308060d,0x1a59b59308060d,0x1a58d59308074d,0x1a58d59308078d,0x758d59308804e,0x1a58d59308804e,0x759b59308804e,0x758d59309704e,0x1a58d59309704e,0x759b59309704e,0x1a58d5930883ce,0x758d5a008004f,0x1a58d5a008004f,0x759b5a008004f,0x1a58d5a00803cf,0x758d5a0088050,0x1a58d5a0088050,0x759b5a0088050,0x758d5a0097050,0x1a58d5a0097050,0x759b5a0097050,0x1a58d5a00883d0,0x758d5932c0051,0x1a58d5932c0051,0x759b5932c0051,0x1a58d5932c03d1,0x1a58d5930973d2,0x1a58d5a00973d3,0x758d593640054,0x1a58d593640054,0x759b593640054,0x1a58d5936403d4]
def F3:ER:=⟨[(0,0),(1,3),(2,5)],[(3,80),(4,72),(12,128),(14,33)],[(3,1),(4,3),(12,15),(14,15),(33,7),(72,12),(80,0),(128,8)],[12,13,19,22],5,3,bt4,bt5⟩
lemma u3:A8 F3=true:=by decide +kernel
lemma bv3:F3.Valid:=Be F3 u3
def bt6:Y (Y aM):=yt [385,387,393,395,401,33153] [1,2,8,128,129,130,136,256,257,514,2056,4096,32768,32896,33024,36864] 8 [0x730c0cb080040,0x730c0cb280040,0x730c0cb088040,0x730c0cb080140,0x730c0cb080240,0x730c0cb084041,0x730c0cf080042,0x730c0cf084043,0x730c0cb180044,0x730c0cb080045,0xe30c0cb080045,0x730c34b080045,0x730c34b080245]
def bt7:Y (Y aM):=yt [385,387,393,395,401,403,409,411,899,907,2441,2443,4497,33153,33155,33161,33163,33169,33667,33675,37249] [1,2,8,9,10,17,34,128,129,130,131,136,137,256,257,514,768,2056,2304,4096,4352,12288,32768,32769,32770,32776,32896,33024,33153,33282,33410,34952,36864,45056] 8 [0xd5961d3080040,0xd5961d3440040,0xd5961d308e040,0xd5961d344e040,0xd5961d3080240,0xd5961d3440240,0xd5961d308e240,0xd5961d30803c0,0xd5961d34403c0,0xd5961d308e3c0,0xd5961d3080780,0xd5961d3088041,0xd5961d5088041,0xd5961d3448041,0xd5961d308a041,0xd5961d508a041,0xd5961d309c041,0xd5961d3088241,0xd5961d30883c1,0xd5961e0080042,0xd5961e008e042,0xd5961e0080102,0xd5961e0080242,0xd5961e00803c2,0xd5961e0083043,0xd5961e0088043,0xd5961e1088043,0xd5961e008a043,0xd5961e108a043,0xd5961e008c043,0xd5961e009c043,0xd5961e0088103,0xd5961e0088243,0xd5961e00883c3,0xd5961d32c0044,0xd5961d32c5044,0xd5961d32ce044,0xd5961d32c0184,0xd5961d32c0244,0xd5961d32c03c4,0xd5961d32c8045,0xd5961e02c0046,0xd5961e02c8047,0xd5961d3088048,0x105961d3088048,0xd5961e0088049,0x105961e0088049,0xd5961e008004a,0x125961e008004a,0xd5961e044004a,0xd5961e008804b,0x125961e008804b,0xd5961e044804b,0xd5961d32c004c,0x145961d32c004c,0xd5961d37c004c,0xd5961d308004d,0x1b5961d308004d,0xd59669308004d,0x1b59669308004d,0xd5961d344004d,0x1b5961d344004d,0xd59669344004d,0xd5961d308e04d,0x1b5961d308e04d,0xd59669308e04d,0xd5961d308024d,0x1b5961d308024d,0xd59669308024d,0xd5961d30803cd,0x1b5961d30803cd,0xd5966930803cd,0x1b5966930803cd,0xd5966934403cd,0xd59669308e3cd,0xd5961d308060d,0x1b5961d308060d,0xd59669308060d,0x1b59669308060d,0xd59669308074d,0xd59669308078d,0xd5961d308804e,0x1b5961d308804e,0xd59669308804e,0xd5961d309704e,0x1b5961d309704e,0xd59669309704e,0xd5966930883ce,0xd5961e008004f,0x1b5961e008004f,0xd5966a008004f,0xd5966a00803cf,0xd5961e0088050,0x1b5961e0088050,0xd5966a0088050,0xd5961e0097050,0x1b5961e0097050,0xd5966a0097050,0xd5966a00883d0,0xd5961d32c0051,0x1b5961d32c0051,0xd5966932c0051,0xd5966932c03d1,0xd5966930973d2,0xd5966a00973d3,0xd5961d3640054,0x1b5961d3640054,0xd596693640054,0xd5966936403d4]
def F2:ER:=⟨[(0,0),(1,3),(2,5)],[(3,80),(4,72),(33,78),(76,128)],[(3,1),(4,3),(33,7),(72,12),(76,15),(78,15),(80,0),(128,8)],[12,13,19,22],5,3,bt6,bt7⟩
lemma u4:A8 F2=true:=by decide +kernel
lemma bv4:F2.Valid:=Be F2 u4
def pU:Y ER:=[F5,F4,F3,F2]
lemma xu:∀e∈pU,e.Valid:=by intro e z;simp only[pU,f7,eG,or_false] at z;rcases z with rfl|rfl|rfl|rfl;{exact bv0};{exact bv1};{exact bv3};{exact bv4}
lemma zM {α: Type}{p: α->Bool}{z: Y α}{a: α}(y: a∈z)(u: p a=true): 1≤z.countP p:=by
 induction z with
 |nil=>cases y
 |cons x z w=>rw[eI];rcases f7.mp y with rfl|v;{simp[u]};{have t:=w v;split<;>omega}
lemma Cs {α: Type}{p: α->Bool}{y: Y α}(u: y.Nodup){a b: α}(q: a∈y)(r: b∈y)(s: a≠b)(v: p a=true)(w: p b=true):2≤y.countP p:=by
 induction y with
 |nil=>cases q
 |cons x y n=>rw[eW] at u;rw[eI];rcases f7.mp q with rfl|t;{rcases f7.mp r with rfl|z;{exact absurd rfl s};{have o:=zM z w;simp only[v,fY];omega}};{rcases f7.mp r with rfl|z;{have o:=zM t v;simp only[w,fY];omega};{have o:=n u.2 t z;split<;>omega}}
def Bw (n u: Nat)(y: aQ)(z: Y (Y Nat)): Bool:=
 let w:=(z.head?.getD []).length
 (List.range (n+1)).all λs=>
  let x:=Ck n u y z s;x.isEmpty||ble 2 ((List.range w).countP (BC x z))
lemma DF {n u: Nat}{y: aQ}{z: Y (Y Nat)}(h: Bx n u y z=true): Bw n u y z=true:=by
 unfold Bx at h;unfold Bw;dsimp only at h ⊢;apply e8.mpr;intro s t;have v:=e8.mp h s t;simp only[eN,dU] at v ⊢;rcases v with x|⟨i,j,w,q,r⟩;{exact g3 x}
 . right;rw[fV]
   exact Cs ez (f1.mpr i.isLt)
    (f1.mpr j.isLt) (eJ w) q r
def Bi (n u: Nat)(y: aQ)(z: Y (Y Nat)): Bool:=
 let w:=(z.head?.getD []).length
 (List.range (n+1)).all λs=>
  let x:=z9 n u y z s
  x.isEmpty||ble 2 (
   (List.range w).countP (λj=>ze x z j false) +
   (List.range w).countP (λj=>ze x z j true))
lemma Df {n u: Nat}{y: aQ}{z: Y (Y Nat)}(h: Bj n u y z=true): Bi n u y z=true:=by
 unfold Bj at h;unfold Bi;dsimp only at h ⊢;apply e8.mpr;intro s o;have q:=e8.mp h s o;simp only[eN,dU] at q ⊢;rcases q with v|⟨i,a,j,b,w,r,t⟩;{exact g3 v}
 . right;rw[fV];cases a<;>cases b
   . have x: i≠j:=w.resolve_right (by decide)
     have:=Cs (p:=λk=>ze (z9 n u y z s) z k false)
      ez (f1.mpr i.isLt) (f1.mpr j.isLt)
      (eJ x) r t
     omega
   . have q:=zM (p:=λk=>ze (z9 n u y z s) z k false)
      (f1.mpr i.isLt) r
     have m:=zM (p:=λk=>ze (z9 n u y z s) z k true)
      (f1.mpr j.isLt) t
     omega
   . have q:=zM (p:=λk=>ze (z9 n u y z s) z k true)
      (f1.mpr i.isLt) r
     have m:=zM (p:=λk=>ze (z9 n u y z s) z k false)
      (f1.mpr j.isLt) t
     omega
   . have x: i≠j:=w.resolve_right (by decide)
     have:=Cs (p:=λk=>ze (z9 n u y z s) z k true)
      ez (f1.mpr i.isLt) (f1.mpr j.isLt)
      (eJ x) r t
     omega
def AW (k:Nat):Bool:=
 match beq k 0 with
 |true=>false
 |false=>match beq (land k (Nat.sub k 1)) 0 with|true=>false|false=>true
def zq (a b:Nat):Bool:=
 match beq a 0 with
 |true=>AW b
 |false=>match beq b 0 with|true=>AW a|false=>true
lemma oJ {m i j: Nat}(u: i<j)(r: m.testBit i=true)(s: m.testBit j=true): (m-1).testBit j=true:=by
 have z: (m % 2^j).testBit i=true:=by rw[Nat.testBit_mod_two_pow];simp[u,r]
 have y: 0<m % 2^j:=by
  by_contra p
  have t: m % 2^j=0:=(by omega);rw[t,eg] at z;cases z
 have w: m % 2^j<2^j:=fW m (eX j);have x: m-1=2^j*(m/2^j)+(m % 2^j-1):=(by have q:=Nat.div_add_mod m (2^j);omega);have v: (m-1)/2^j=m/2^j:=(by rw[x,Nat.mul_add_div (eX j),Nat.div_eq_of_lt (show m % 2^j-1<2^j by omega),fy]);rw[Nat.testBit_eq_decide_div_mod_eq,v,<- Nat.testBit_eq_decide_div_mod_eq];exact s
lemma qL {m i j: Nat}(r: i≠j)(u: m.testBit i=true)(q: m.testBit j=true): AW m=true:=by
 cases m with
 |zero=>rw[eg] at u;cases u
 |succ k=>
  have x: ∀{a b: Nat},a<b->(k+1).testBit a=true->(k+1).testBit b=true->(k+1)&&&k≠0:=(by intro a b z o p n;have y: ((k+1)&&&k).testBit b=true:=(by have w: k=(k+1)-1:=(by omega);rw[eM,p,w,oJ z o p];rfl);rw[n,eg] at y;cases y);have s: (k+1)&&&k≠0:=(by rcases dO r with z|z;{exact x z u q};{exact x z q u});unfold AW;have t:beq (k+1) 0=false:=dS.mpr λh=>by have:=fR.mp h;omega
  have v:beq (land (k+1) (Nat.sub (k+1) 1)) 0=false:=dS.mpr λh=>s (by simpa using fR.mp h);rw[t,v]
lemma sP {a b i j: Nat}(w: a.testBit i=true)(x: b.testBit j=true):zq a b=true:=by
 cases a with
 |zero=>rw[eg] at w;cases w
 |succ u=>
  cases b with
  |zero=>rw[eg] at x;cases x
  |succ v=>
   unfold zq;have y:beq (u+1) 0=false:=dS.mpr λh=>by have:=fR.mp h;omega
   have z:beq (v+1) 0=false:=dS.mpr λh=>by have:=fR.mp h;omega
   rw[y,z]
lemma xN {a b i j: Nat}(z: i≠j)(y: a.testBit i=true)(v: a.testBit j=true):zq a b=true:=by
 cases a with
 |zero=>rw[eg] at y;cases y
 |succ t=>
  unfold zq;have w:beq (t+1) 0=false:=dS.mpr λh=>by have:=fR.mp h;omega
  rw[w]
  cases b with
  |zero=>exact qL z y v
  |succ u=>
   have x:beq (u+1) 0=false:=dS.mpr λh=>by have:=fR.mp h;omega
   rw[x]
lemma wQ {a b i j: Nat}(z: i≠j)(y: b.testBit i=true)(v: b.testBit j=true):zq a b=true:=by
 cases a with
 |zero=>exact qL z y v
 |succ t=>
  cases b with
  |zero=>rw[eg] at y;cases y
  |succ u=>
   unfold zq;have w:beq (t+1) 0=false:=dS.mpr λh=>by have:=fR.mp h;omega
   have x:beq (u+1) 0=false:=dS.mpr λh=>by have:=fR.mp h;omega
   rw[w,x]
def kS (p: Nat->Bool): Y Nat->Nat
 | []=>0
 | x::z=>(if p x then 1 else 0)+2*kS p z
lemma pF (p: Nat->Bool)(z: Y Nat)(j: Nat):(kS p z).testBit j=(if j<z.length then p (z.getD j 0) else false):=by
 induction z generalizing j with
 |nil=>simp[kS]
 |cons x z w=>
  cases j with
  |zero=>simp only[kS,eB,ep,eC,fY,List.getD_cons_zero];cases p x<;>simp
  |succ k=>have y: ((if p x then 1 else 0)+2*kS p z)/2=kS p z:=(by cases p x<;>simp;omega);simp only[kS,ew,y,w,ep,Nat.succ_lt_succ_iff,List.getD_cons_succ]
lemma CS {a b: Nat}(h: ∀j,a.testBit j=true->b.testBit j=true):a&&&b=a:=by apply dg;intro j;rw[eM];cases z: a.testBit j;{rfl};{simp[h j z]}
lemma BH {a R: Nat}(h: ∀j<R,a.testBit j=true):a&&&((1<<<R)-1)=(1<<<R)-1:=by have y: (1<<<R)-1=2^R-1:=(by simp[Nat.shiftLeft_eq]);rw[y];apply dg;intro j;rw[eM,cV];by_cases z: j<R;{simp[z,h j z]};{simp[z]}
lemma yX {R j: Nat}(y: j<R): ((1<<<R)-1).testBit j=true:=by have z: (1<<<R)-1=2^R-1:=(by simp[Nat.shiftLeft_eq]);rw[z,cV];simp[y]
structure CI where
 col :Y Nat
 bg: Nat
 p1  :Nat
 p2  :Nat
 b0  :Nat
 b1  :Nat
 bF:Bool
 bG :Bool
def xl (d: Y CI): Nat:=d.foldl (λz y=>lor z y.bg) 0
lemma yW (d: Y CI)(z j: Nat):(d.foldl (λx y=>lor x y.bg) z).testBit j=(z.testBit j||d.any (λy=>y.bg.testBit j)):=by
 induction d generalizing z with
 |nil=>simp
 |cons y w v=>simp only[eR,v,ff];rw[show (lor z y.bg).testBit j=(z.testBit j||y.bg.testBit j) from f0 z y.bg j,fh]
def y6 (z:Nat):Nat->Nat->Nat
 | 0,_=>0
 | k + 1,m=>(if m.testBit (z+k) then 1 else 0)+y6 z k m
def yD (lo:Nat):Nat->Nat->Nat
 | 0,_=>0
 | k + 1,m=>
  match beq (land m (shiftLeft 1 (Nat.add lo k))) 0 with | true=>Nat.add 1 (yD lo k m) | false=>yD lo k m
lemma mB (z k m:Nat):yD z (k+1) m=(if m.testBit (z+k) then 0 else 1)+yD z k m:=by
 conv_lhs=>unfold yD
 rw[G4.ad.gB];cases m.testBit (z+k)<;>simp
lemma C0 (z:Nat):∀k a b,yD z k a≤yD z k (a|||b)+y6 z k b
 | 0,_,_=>fN 0
 | k + 1,a,b=>by rw[mB,mB];simp only[y6,f0];have y:=C0 z k a b;cases a.testBit (z+k)<;>cases b.testBit (z+k)<;>simp<;>omega
lemma AJ (z:Nat):∀k m,(∀j,j<k->m.testBit (z+j)=true)->yD z k m=0
 | 0,_,_=>rfl
 | k + 1,m,h=>by rw[mB];simp only[h k (eu k),fY,fv];exact AJ z k m (λj y=>h j (e2 y))
lemma DW (z:Nat):∀k,yD z k 0=k
 | 0=>rfl
 | k + 1=>by rw[mB];simp only[eg,dD,fX];rw[DW z k];omega
def vX (d:Y CI):Nat:=d.foldl (λz y=>lor z y.b0) 0
def vW (d:Y CI):Nat:=d.foldl (λz y=>lor z y.b1) 0
lemma Ew (d:Y CI)(z j:Nat):(d.foldl (λx y=>lor x y.b0) z).testBit j=(z.testBit j||d.any (λy=>y.b0.testBit j)):=by
 induction d generalizing z with
 |nil=>simp
 |cons y w v=>simp only[eR,v,ff];rw[show (lor z y.b0).testBit j=(z.testBit j||y.b0.testBit j) from f0 z y.b0 j,fh]
lemma Ev (d:Y CI)(z j:Nat):(d.foldl (λx y=>lor x y.b1) z).testBit j=(z.testBit j||d.any (λy=>y.b1.testBit j)):=by
 induction d generalizing z with
 |nil=>simp
 |cons y w v=>simp only[eR,v,ff];rw[show (lor z y.b1).testBit j=(z.testBit j||y.b1.testBit j) from f0 z y.b1 j,fh]
def oh (z:aQ):Nat->Y (Y CI)->Y Nat×Y Nat
 | _,[]=>([],[])
 | x,d :: y=>let r:=oh z (Nat.add x 1) y;match z.any (λp=>beq p.1 x) with | true=>(vX d::r.1,vW d::r.2) | false=>(0::r.1,0::r.2)
lemma ym (z:aQ):∀y ds,(oh z y ds).1.length=ds.length/\(oh z y ds).2.length=ds.length
 | _,[]=>⟨rfl,rfl⟩
 | y,d :: x=>by unfold oh;dsimp only;have w:=ym z (y+1) x;cases z.any (λp=>beq p.1 y)<;>simp[w.1,w.2]
lemma yn (z:aQ):∀y ds k (v:k<ds.length),z.any (λp=>beq p.1 (y+k))=true->(oh z y ds).1.getD k 0=vX (ds[k]'v)/\(oh z y ds).2.getD k 0=vW (ds[k]'v)
 | _,[],_,v,_=>by cases v
 | y,d :: w,0,_,x=>by unfold oh;dsimp only;simp only[fy] at x;rw[x];exact⟨rfl,rfl⟩
 | y,d :: w,k + 1,v,x=>by unfold oh;dsimp only;have u:=yn z (y+1) w k (d0 v) (by simpa[fm,ft 1 k] using x);cases z.any (λp=>beq p.1 y)<;>exact u
def oi (w x:Nat):Y CI->Y CI
 | []=>[]
 | y :: z=>
  match beq (land y.b0 w) y.b0 with
  |false=>oi w x z
  |true=>
   match beq (land y.b1 x) y.b1 with | false=>oi w x z | true=>y::oi w x z
lemma t6 {w y:Nat}{z:CI}:∀{d:Y CI},z∈d->(z.b0&&&w=z.b0)->(z.b1&&&y=z.b1)->z∈oi w y d
 | [],h,_,_=>by cases h
 | x :: r,h,s,t=>by
  unfold oi;rcases f7.mp h with rfl|u;{change z∈(match beq (z.b0&&&w) z.b0 with|false=>_|true=>match beq (z.b1&&&y) z.b1 with|false=>_|true=>z::_);rw[fR.mpr s,fR.mpr t];exact dE}
  . have v:=t6 u s t;cases beq (land x.b0 w) x.b0;{exact v}
    . cases beq (land x.b1 y) x.b1;{exact v};{exact di _ v}
def BL (z:aQ)(n x:Nat)(u v:Y Nat):Nat->Y (Y CI)->Y (Y CI)
 | _,[]=>[]
 | b,d :: t=>
  let y:=z.filter (λp=>match beq p.2 b with|false=>false|true=>Nat.blt p.1 n)
  let q:=match y with
   | []=>d
   | _ :: _=>
    let r:=y.foldl (λw p=>land w (u.getD p.1 x)) x;let s:=y.foldl (λw p=>land w (v.getD p.1 x)) x
    match beq r x with
    |true=>match beq s x with|true=>d|false=>oi r s d
    |false=>oi r s d
  q::BL z n x u v (Nat.add b 1) t
def GT (x:Nat)(y:aQ)(z:Y (Y CI)):Y (Y CI):=let u:=oh y 0 z;BL y z.length x u.1 u.2 0 z
lemma Bd {u t: Y Nat}{R: Nat}(n: u.length=R)(m: t.length=R)(s: (u.zip t).all (λ(x,y)=>x&&&y==x)=true)(w: Nat):kS (λx=>x.testBit w) u&&&kS (λx=>x.testBit w) t=kS (λx=>x.testBit w) u:=by apply CS;intro j p;rw[pF] at p ⊢;split at p;{rename_i v;have z: j<t.length:=(by omega);rw[fI z];have q: (u[j]'v,t[j]'z)∈u.zip t:=(by rw[List.mem_iff_getElem];exact⟨j,by simp[v,z],by simp⟩);have o:=fT.mp (e8.mp s _ q);rw[dj _ _ v] at p;rw[dj _ _ z];have r: (u[j]'v&&&t[j]'z).testBit w=(u[j]'v).testBit w:=fZ (·.testBit w) o;rw[eM,p,fg] at r;exact r};{cases p}
lemma EF {v: Nat}{u: Y aI}{k: Nat}{c: Y Nat}(y: c∈gW v u k): c.length=u.length:=by
 induction u generalizing k c with
 |nil=>simp[gW] at y;subst y;rfl
 |cons r q t=>simp only[gW,ef] at y;obtain⟨x,_,z⟩:=y;split at z;{simp only[fp] at z;obtain⟨s,w,rfl⟩:=z;simp[t w]};{cases z}
def oo (R b0 b1:Nat):Y Nat:=(List.range R).map λj=>(if b0.testBit j then 1 else 0)+(if b1.testBit j then 2 else 0)
lemma z1 (R b0 b1:Nat):(oo R b0 b1).length=R:=by simp[oo]
lemma BM {v:Nat}{p:Y aI}:∀{k:Nat} {q:Y Nat},q∈gW v p k->∀x∈q,x<4:=by
 induction p with
 |nil=>intro k q z x s;simp only[gW,dG] at z;subst z;cases s
 |cons c m o=>intro k q z x s;simp only[gW,ef] at z;obtain⟨y,n,w⟩:=z;have u:y<4:=f1.mp n;split at w;{simp only[fp] at w;obtain⟨l,r,rfl⟩:=w;rcases f7.mp s with rfl|t;{exact u};{exact o r x t}};{cases w}
lemma z2 {q:Y Nat}(y:∀x∈q,x<4):oo q.length (kS (λx=>x.testBit 0) q) (kS (λx=>x.testBit 1) q)=q:=by apply List.ext_getElem;{simp[oo]};{intro j v z;simp only[oo,eh,dJ];simp only[pF,fI z,dj _ _ z];have w:q[j]'z<4:=y _ (ek z);have u:∀n<4,(if n.testBit 0 then 1 else 0)+(if n.testBit 1 then 2 else 0)=n:=(by decide);exact u (q[j]'z) w}
def gD (R:Nat)(z:CI):Y Nat:=oo R z.b0 z.b1
def iA (v:Nat)(c:aI):Nat:=let z:=shiftLeft 1 v;let u0:=lor c.cn c.cp;let b0:=match beq (land (lor (lor c.cq c.cu) u0) z) 0 with|true=>1|false=>0;let b1:=match beq (land (lor (lor c.cu c.cp) c.cI) z) 0 with|true=>2|false=>0;let b2:=match beq (land (lor (lor c.cq c.cn) c.cJ) z) 0 with|true=>4|false=>0;let b3:=match beq (land u0 z) 0 with|true=>8|false=>0;lor (lor b0 b1) (lor b2 b3)
lemma jm (v:Nat)(c:aI):iA v c=((if (c.cq|||c.cu|||c.cn|||c.cp).testBit v then 0 else 1)|||(if (c.cu|||c.cp|||c.cI).testBit v then 0 else 2)|||(if (c.cq|||c.cn|||c.cJ).testBit v then 0 else 4)|||(if (c.cn|||c.cp).testBit v then 0 else 8)):=by
 unfold iA;dsimp only
 rw[G4.ad.gB,G4.ad.gB,
  G4.ad.gB,G4.ad.gB]
 have z:(c.cq|||c.cu|||(c.cn|||c.cp))=(c.cq|||c.cu|||c.cn|||c.cp):=by apply dg;intro k;simp[Nat.testBit_or,fh]
 change (lor (lor
  (match !(c.cq|||c.cu|||(c.cn|||c.cp)).testBit v with|true=>1|false=>0)
  (match !(c.cu|||c.cp|||c.cI).testBit v with|true=>2|false=>0))
  (lor
  (match !(c.cq|||c.cn|||c.cJ).testBit v with|true=>4|false=>0)
  (match !(c.cn|||c.cp).testBit v with|true=>8|false=>0)))=_
 rw[z]
 cases (c.cq|||c.cu|||c.cn|||c.cp).testBit v <;>
  cases (c.cu|||c.cp|||c.cI).testBit v <;>
  cases (c.cq|||c.cn|||c.cJ).testBit v <;>
  cases (c.cn|||c.cp).testBit v<;>rfl
lemma wH (v:Nat)(c:aI):iA v c<16:=by
 rw[jm]
 cases (c.cq|||c.cu|||c.cn|||c.cp).testBit v <;>
  cases (c.cu|||c.cp|||c.cI).testBit v <;>
  cases (c.cq|||c.cn|||c.cJ).testBit v <;>
  cases (c.cn|||c.cp).testBit v<;>decide
lemma wI (v:Nat)(c:aI):(iA v c).testBit 0=hH c v 0:=by
 rw[jm];unfold hH;simp only[f0]
 cases c.cq.testBit v<;>cases c.cu.testBit v<;>cases c.cn.testBit v<;>cases c.cp.testBit v <;>
  cases c.cI.testBit v<;>cases c.cJ.testBit v<;>decide
lemma Ae (v:Nat)(c:aI):(iA v c).testBit 1=hH c v 1:=by
 rw[jm];unfold hH;simp only[f0]
 cases c.cq.testBit v<;>cases c.cu.testBit v<;>cases c.cn.testBit v<;>cases c.cp.testBit v <;>
  cases c.cI.testBit v<;>cases c.cJ.testBit v<;>decide
lemma Ad (v:Nat)(c:aI):(iA v c).testBit 2=hH c v 2:=by
 rw[jm];unfold hH;simp only[f0]
 cases c.cq.testBit v<;>cases c.cu.testBit v<;>cases c.cn.testBit v<;>cases c.cp.testBit v <;>
  cases c.cI.testBit v<;>cases c.cJ.testBit v<;>decide
lemma Ac (v:Nat)(c:aI):(iA v c).testBit 3=hH c v 3:=by
 rw[jm];unfold hH;simp only[f0]
 cases c.cq.testBit v<;>cases c.cu.testBit v<;>cases c.cn.testBit v<;>cases c.cp.testBit v <;>
  cases c.cI.testBit v<;>cases c.cJ.testBit v<;>decide
lemma v8 (v:Nat):iA v aI.empty=15:=by rw[jm];unfold aI.empty;simp
def mA:Y CI->Y CI->Y CI
 | [],y=>y
 | z :: x,y=>⟨[],2*z.bg,2*z.p1,2*z.p2,2*z.b0,2*z.b1,z.bF,z.bG⟩::mA x y
def l4:Y CI->Y CI->Y CI
 | [],y=>y
 | z :: x,y=>⟨[],1+2*z.bg,1+2*z.p1,2*z.p2,1+2*z.b0,2*z.b1,z.bF,z.bG⟩::l4 x y
def l3:Y CI->Y CI->Y CI
 | [],y=>y
 | z :: x,y=>⟨[],1+2*z.bg,2*z.p1,1+2*z.p2,2*z.b0,1+2*z.b1,z.bF,z.bG⟩::l3 x y
def nZ:Y CI->Y CI->Y CI
 | [],y=>y
 | z :: x,y=>⟨[],1+2*z.bg,2*z.p1,2*z.p2,1+2*z.b0,1+2*z.b1,false,z.bG⟩::nZ x y
lemma mG:∀y z (c:CI),c∈z->c∈mA y z
 | [],_,_,h=>h
 | _ :: y,z,c,h=>di _ (mG y z c h)
lemma nv:∀w y (z:CI),z∈w->⟨[],2*z.bg,2*z.p1,2*z.p2,2*z.b0,2*z.b1,z.bF,z.bG⟩∈mA w y
 | [],_,_,h=>by cases h
 | x :: w,y,z,h=>by rcases f7.mp h with rfl|v;{exact dE};{exact di _ (nv w y z v)}
lemma mF:∀y z (c:CI),c∈z->c∈l4 y z
 | [],_,_,h=>h
 | _ :: y,z,c,h=>di _ (mF y z c h)
lemma nu:∀w y (z:CI),z∈w->⟨[],1+2*z.bg,1+2*z.p1,2*z.p2,1+2*z.b0,2*z.b1,z.bF,z.bG⟩∈l4 w y
 | [],_,_,h=>by cases h
 | x :: w,y,z,h=>by rcases f7.mp h with rfl|v;{exact dE};{exact di _ (nu w y z v)}
lemma mE:∀y z (c:CI),c∈z->c∈l3 y z
 | [],_,_,h=>h
 | _ :: y,z,c,h=>di _ (mE y z c h)
lemma nt:∀w y (z:CI),z∈w->⟨[],1+2*z.bg,2*z.p1,1+2*z.p2,2*z.b0,1+2*z.b1,z.bF,z.bG⟩∈l3 w y
 | [],_,_,h=>by cases h
 | x :: w,y,z,h=>by rcases f7.mp h with rfl|v;{exact dE};{exact di _ (nt w y z v)}
lemma nq:∀w y (z:CI),z∈w->⟨[],1+2*z.bg,2*z.p1,2*z.p2,1+2*z.b0,1+2*z.b1,false,z.bG⟩∈nZ w y
 | [],_,_,h=>by cases h
 | x :: w,y,z,h=>by rcases f7.mp h with rfl|v;{exact dE};{exact di _ (nq w y z v)}
def gT (y:Bool):Y Nat->Nat->Y CI
 | [],0=>[⟨[],0,0,0,0,0,y,y⟩]
 | [],_ + 1=>[⟨[],0,0,0,0,0,false,false⟩]
 | m :: x,0=>if m.testBit 0 then gT y x 0 else []
 | m :: x,k + 1=>
  let a:=if beq (m>>>1) 0 then []
   else let z:=gT y x k;let w:=if m.testBit 3 then nZ z [] else [];let v:=if m.testBit 2 then l3 z w else w;if m.testBit 1 then l4 z v else v
  if m.testBit 0 then mA (gT y x (k+1)) a else a
lemma ng (v:Bool):∀(y:Y Nat) (k:Nat),y.length<k->gT v y k=gT false y y.length
 | [],0,x=>by cases x
 | [],_ + 1,_=>rfl
 | m :: y,0,x=>by cases x
 | m :: y,k + 1,x=>by
  simp only[ep] at x
  cases y with
  |nil=>
   have u:1≤k:=by omega
   cases k with
   |zero=>omega
   |succ t=>
    conv_lhs=>unfold gT
    conv_rhs=>unfold gT
    rfl
  |cons w z=>
   rw[ep (a:=m)]
   conv_lhs=>unfold gT
   conv_rhs=>unfold gT
   rw[ng v (w::z) k (by simp at x ⊢;omega),
    ng v (w::z) (k+1) (by simp at x ⊢;omega),
    ng false (w::z) ((w::z).length+1) (by simp)]
lemma sV (z:Bool):∀ex,gT z (f2 ex 15) 0=[⟨[],0,0,0,0,0,z,z⟩]
 | 0=>rfl
 | e + 1=>by simp only[List.replicate_succ,gT];exact sV z e
def Az:Y CI:=[⟨[],0,0,0,0,0,false,false⟩,⟨[],1,1,0,1,0,false,false⟩,⟨[],1,0,1,0,1,false,false⟩,⟨[],1,0,0,1,1,false,false⟩]
def BU:Y CI:=[⟨[],0,0,0,0,0,false,false⟩,⟨[],1,1,0,1,0,true,true⟩,⟨[],1,0,1,0,1,true,true⟩,⟨[],1,0,0,1,1,false,true⟩]
def BV:Y CI:=[⟨[],0,0,0,0,0,false,false⟩,⟨[],2,2,0,2,0,false,false⟩,⟨[],2,0,2,0,2,false,false⟩,⟨[],2,0,0,2,2,false,false⟩,⟨[],1,1,0,1,0,false,false⟩,⟨[],1,0,1,0,1,false,false⟩,⟨[],1,0,0,1,1,false,false⟩]
def BT:Y CI:=[⟨[],0,0,0,0,0,false,false⟩,⟨[],2,2,0,2,0,true,true⟩,⟨[],2,0,2,0,2,true,true⟩,⟨[],2,0,0,2,2,false,true⟩,⟨[],1,1,0,1,0,true,true⟩,⟨[],1,0,1,0,1,true,true⟩,⟨[],1,0,0,1,1,false,true⟩]
def Ax:Y CI:=[⟨[],0,0,0,0,0,false,false⟩,⟨[],2,2,0,2,0,false,false⟩,⟨[],2,0,2,0,2,false,false⟩,⟨[],2,0,0,2,2,false,false⟩,⟨[],1,1,0,1,0,false,false⟩,⟨[],3,3,0,3,0,false,false⟩,⟨[],3,1,2,1,2,false,false⟩,⟨[],3,1,0,3,2,false,false⟩,⟨[],1,0,1,0,1,false,false⟩,⟨[],3,2,1,2,1,false,false⟩,⟨[],3,0,3,0,3,false,false⟩,⟨[],3,0,1,2,3,false,false⟩,⟨[],1,0,0,1,1,false,false⟩,⟨[],3,2,0,3,1,false,false⟩,⟨[],3,0,2,1,3,false,false⟩,⟨[],3,0,0,3,3,false,false⟩]
def BS:Y CI:=[⟨[],0,0,0,0,0,false,false⟩,⟨[],2,2,0,2,0,false,false⟩,⟨[],2,0,2,0,2,false,false⟩,⟨[],2,0,0,2,2,false,false⟩,⟨[],1,1,0,1,0,false,false⟩,⟨[],3,3,0,3,0,true,true⟩,⟨[],3,1,2,1,2,true,true⟩,⟨[],3,1,0,3,2,false,true⟩,⟨[],1,0,1,0,1,false,false⟩,⟨[],3,2,1,2,1,true,true⟩,⟨[],3,0,3,0,3,true,true⟩,⟨[],3,0,1,2,3,false,true⟩,⟨[],1,0,0,1,1,false,false⟩,⟨[],3,2,0,3,1,false,true⟩,⟨[],3,0,2,1,3,false,true⟩,⟨[],3,0,0,3,3,false,true⟩]
lemma xU:Az=gT false [15] 1:=rfl
lemma Aw:BU=gT true  [15] 1:=rfl
lemma Ay:BV=gT false [15,15] 1:=rfl
lemma Av:BT=gT true  [15,15] 1:=rfl
lemma xT:Ax=gT false [15,15] 2:=rfl
lemma Au:BS=gT true  [15,15] 2:=rfl
def rk (z:Bool)(y k:Nat):Y CI:=
 match y,k with
 | _,0=>[⟨[],0,0,0,0,0,z,z⟩]
 | 0,_ + 1=>[⟨[],0,0,0,0,0,false,false⟩]
 | 1,1=>match z with|true=>BU|false=>Az
 | 1,_ + 2=>Az
 | 2,1=>match z with|true=>BT|false=>BV
 | 2,2=>match z with|true=>BS|false=>Ax
 | 2,_ + 3=>Ax
 | e,k=>gT z (f2 e 15) k
lemma yL (z:Bool):∀ex k,rk z ex k=gT z (f2 ex 15) k
 | e,0=>(sV z e).symm
 | 0,_ + 1=>rfl
 | 1,1=>by cases z<;>[exact xU;exact Aw]
 | 1,k + 2=>by rw[rk,xU];exact (ng z [15] (k+2) (by simp)).symm
 | 2,1=>by cases z<;>[exact Ay;exact Av]
 | 2,2=>by cases z<;>[exact xT;exact Au]
 | 2,k + 3=>by rw[rk,xT];exact (ng z [15,15] (k+3) (by simp)).symm
 | _ + 3,_ + 1=>rfl
def D4:Y CI->Y CI->Y CI
 | [],y=>y
 | z :: x,y=>⟨[],Nat.add z.bg z.bg,Nat.add z.p1 z.p1,Nat.add z.p2 z.p2,Nat.add z.b0 z.b0,Nat.add z.b1 z.b1,z.bF,z.bG⟩::D4 x y
def BX:Y CI->Y CI->Y CI
 | [],y=>y
 | z :: x,y=>⟨[],Nat.succ (Nat.add z.bg z.bg),Nat.succ (Nat.add z.p1 z.p1),Nat.add z.p2 z.p2,Nat.succ (Nat.add z.b0 z.b0),Nat.add z.b1 z.b1,z.bF,z.bG⟩::BX x y
def BB:Y CI->Y CI->Y CI
 | [],y=>y
 | z :: x,y=>⟨[],Nat.succ (Nat.add z.bg z.bg),Nat.add z.p1 z.p1,Nat.succ (Nat.add z.p2 z.p2),Nat.add z.b0 z.b0,Nat.succ (Nat.add z.b1 z.b1),z.bF,z.bG⟩::BB x y
def BA:Y CI->Y CI->Y CI
 | [],y=>y
 | z :: x,y=>⟨[],Nat.succ (Nat.add z.bg z.bg),Nat.add z.p1 z.p1,Nat.add z.p2 z.p2,Nat.succ (Nat.add z.b0 z.b0),Nat.succ (Nat.add z.b1 z.b1),false,z.bG⟩::BA x y
lemma yM:∀x y,D4 x y=mA x y
 | [],_=>rfl
 | z :: x,y=>by unfold D4 mA;rw[yM x y];congr 1;congr 1<;>(change _+_=2*_;omega)
lemma wk (x:Nat):Nat.add x x=2*x:=by change x+x=2*x;omega
lemma rl (x:Nat):Nat.succ (Nat.add x x)=1+2*x:=by change x+x+1=1+2*x;omega
lemma AG:∀x y,BX x y=l4 x y
 | [],_=>rfl
 | z :: x,y=>by unfold BX l4;rw[AG x y];congr 1;cases z;simp only[CI.mk.injEq,true_and,and_true];exact⟨rl _,rl _,wk _,rl _,wk _⟩
lemma AF:∀x y,BB x y=l3 x y
 | [],_=>rfl
 | z :: x,y=>by unfold BB l3;rw[AF x y];congr 1;cases z;simp only[CI.mk.injEq,true_and,and_true];exact⟨rl _,wk _,rl _,wk _,rl _⟩
lemma AE:∀x y,BA x y=nZ x y
 | [],_=>rfl
 | z :: x,y=>by unfold BA nZ;rw[AE x y];congr 1;cases z;simp only[CI.mk.injEq,true_and,and_true];exact⟨rl _,wk _,wk _,rl _,rl _⟩
def gE:Y Nat->Nat
 | []=>0
 | m :: z=>match beq (land m 1) 0 with|true=>Nat.add 1 (gE z)|false=>gE z
lemma iZ (m:Nat)(z:Y Nat):gE (m::z)=(if m.testBit 0 then 0 else 1)+gE z:=by
 conv_lhs=>unfold gE
 rw[show (1:Nat)=shiftLeft 1 0 from rfl,G4.ad.gB];cases m.testBit 0<;>simp
lemma kU (y:Bool):∀z,mA (gT y z 0) []=gT y z 0
 | []=>rfl
 | m :: z=>by unfold gT;cases m.testBit 0;{rfl};{exact kU y z}
lemma gJ (t:Bool)(u:Nat):∀(y:Y Nat) (k:Nat),k<gE y->gT t (y++f2 u 15) k=[]
 | [],_,z=>by cases z
 | m :: y,0,z=>by rw[iZ] at z;simp only[ei,gT];cases s:m.testBit 0;{rfl};{simp only[s,fY,fv] at z ⊢;exact gJ t u y 0 z}
 | m :: y,k + 1,z=>by rw[iZ] at z;simp only[ei,gT];cases s:m.testBit 0;{simp only[s,dD,fX] at z ⊢;have v:=gJ t u y k (by omega);rw[v];cases beq (m>>>1) 0<;>cases m.testBit 3<;>cases m.testBit 2<;>cases m.testBit 1<;>rfl};{simp only[s,fY,fv] at z ⊢;have w:=gJ t u y (k+1) z;have x:=gJ t u y k (by omega);rw[w,x];cases beq (m>>>1) 0<;>cases m.testBit 3<;>cases m.testBit 2<;>cases m.testBit 1<;>rfl}
lemma uA {m:Nat}(z:m<16):beq (land m 14) 0=beq (m>>>1) 0:=by have h:∀x:Fin 16,beq (land x.val 14) 0=beq (x.val>>>1) 0:=(by decide);exact h ⟨m,z⟩
def kI (u:Bool)(v:Nat):Y Nat->Nat->Y CI
 | [],s=>rk u v s
 | m :: w,0=>
  match beq (land m 1) 0 with
  |false=>D4 (kI u v w 0) []
  |true=>
   match beq (land m 14) 0 with
   |true=>[]
   |false=>let z:=kI u v w 0;let y:=match beq (land m 8) 0 with|true=>[]|false=>BA z [];let x:=match beq (land m 4) 0 with|true=>y|false=>BB z y;match beq (land m 2) 0 with|true=>x|false=>BX z x
 | m :: w,s + 1=>
  let t:=Nat.add s 1
  match beq (land m 1) 0 with
  |true=>
   match beq (land m 14) 0 with
   |true=>[]
   |false=>let z:=kI u v w t;let y:=match beq (land m 8) 0 with|true=>[]|false=>BA z [];let x:=match beq (land m 4) 0 with|true=>y|false=>BB z y;match beq (land m 2) 0 with|true=>x|false=>BX z x
  |false=>
   let a:=match beq (land m 14) 0 with
    |true=>[]
    |false=>let z:=kI u v w s;let y:=match beq (land m 8) 0 with|true=>[]|false=>BA z [];let x:=match beq (land m 4) 0 with|true=>y|false=>BB z y;match beq (land m 2) 0 with|true=>x|false=>BX z x
   D4 (kI u v w t) a
lemma lD (q:Bool)(ex:Nat):∀(z:Y Nat) (k:Nat),(∀m∈z,m<16)->gE z≤k->kI q ex z (k-gE z)=gT q (z++f2 ex 15) k
 | [],k,_,_=>by simp only[gE,Nat.sub_zero,eV];exact yL q ex k
 | m :: z,k,a,yb=>by
  have c:m<16:=a m dE;have y:∀x∈z,x<16:=λx hx=>a x (di _ hx);have b:beq (land m 1) 0= !m.testBit 0:=(by rw[show (1:Nat)=shiftLeft 1 0 from rfl];exact G4.ad.gB m 0);have zz:beq (land m 2) 0= !m.testBit 1:=(by rw[show (2:Nat)=shiftLeft 1 1 from rfl];exact G4.ad.gB m 1);have zs:beq (land m 4) 0= !m.testBit 2:=(by rw[show (4:Nat)=shiftLeft 1 2 from rfl];exact G4.ad.gB m 2);have z0:beq (land m 8) 0= !m.testBit 3:=(by rw[show (8:Nat)=shiftLeft 1 3 from rfl];exact G4.ad.gB m 3);have y1:beq (land m 14) 0=beq (m>>>1) 0:=uA c;have p:gE (m::z)=(if m.testBit 0 then 0 else 1)+gE z:=iZ m z
  have e:∀(t:Y CI),
   (match beq (land m 14) 0 with|true=>[]|false=>let j:=match beq (land m 8) 0 with|true=>[]|false=>BA t [];let i:=match beq (land m 4) 0 with|true=>j|false=>BB t j;match beq (land m 2) 0 with|true=>i|false=>BX t i)=
   (if beq (m>>>1) 0 then [] else let j:=if m.testBit 3 then nZ t [] else [];let i:=if m.testBit 2 then l3 t j else j;if m.testBit 1 then l4 t i else i):=by
   intro t;dsimp only;rw[y1,zz,zs,z0,AG,AF,AE];cases beq (m>>>1) 0<;>cases m.testBit 3<;>cases m.testBit 2<;>cases m.testBit 1<;>rfl
  cases y2:k-gE (m::z) with
  |zero=>
   unfold kI;dsimp only;rw[b];cases w:m.testBit 0;{simp only[w,dD,fX] at p;have f:k=gE z+1:=(by omega);subst f;simp only[ei,gT,w,dD,fX,f4];rw[e];have v:=lD q ex z (gE z) y (fN _);rw[Nat.sub_self] at v;rw[v]}
   . simp only[w,fY,fv] at p;have f:k=gE z:=(by omega);subst f;simp only[f9,yM];have v:=lD q ex z (gE z) y (fN _);rw[Nat.sub_self] at v;rw[v]
     cases yp:gE z with
     |zero=>simp only[ei,gT,w,fY];exact kU q (z++f2 ex 15)
     |succ c'=>
      simp only[ei,gT,w,fY];have d:gT q (z++f2 ex 15) c'=[]:=gJ q ex z c' (by omega);rw[d]
      have y0:(if beq (m>>>1) 0 then [] else let j:=if m.testBit 3 then nZ [] [] else [];let i:=if m.testBit 2 then l3 [] j else j
       if m.testBit 1 then l4 [] i else i)=[]:=by
       cases beq (m>>>1) 0<;>cases m.testBit 3<;>cases m.testBit 2<;>cases m.testBit 1<;>rfl
      rw[y0]
  |succ s=>unfold kI;dsimp only;rw[b];cases w:m.testBit 0;{simp only[w,dD,fX] at p;have f:k=(gE z+s+1)+1:=(by omega);subst f;simp only[ei,gT,w,dD,fX,f4];rw[e];have v:=lD q ex z (gE z+s+1) y (by omega);have r:gE z+s+1-gE z=Nat.add s 1:=(by change _=s+1;omega);rw[r] at v;rw[v]};{simp only[w,fY,fv] at p;have f:k=(gE z+s)+1:=(by omega);subst f;simp only[ei,gT,w,fY,f9,yM];rw[e];have o:=lD q ex z (gE z+s+1) y (by omega);have h:gE z+s+1-gE z=Nat.add s 1:=(by change _=s+1;omega);rw[h] at o;have l:=lD q ex z (gE z+s) y (by omega);have g:gE z+s-gE z=s:=(by omega);rw[g] at l;rw[o,l]}
def hU (n u:Nat)(y:aQ)(v:Nat)(col:Y Nat):CI:=
 let w:= !u.testBit v;let z:=hC n u y v
 { col:=[],bg:=kS (. !=0) col,p1:=kS (·==1) col,p2:=kS (·==2) col,
    b0:=kS (λx=>x.testBit 0) col,b1:=kS (λx=>x.testBit 1) col,
    bF:=w&&ble z (ko col),bG:=w&&ble z (gL col) }
def h9 (z:Bool)(k:Nat)(col:Y Nat):CI:=⟨[],kS (. !=0) col,kS (·==1) col,kS (·==2) col, kS (λx=>x.testBit 0) col,kS (λx=>x.testBit 1) col, z&&ble k (ko col),z&&ble k (gL col)⟩
def xt (u v ex:Nat)(y:Y Nat)(z:Nat):Y CI:=kI (beq (land u (shiftLeft 1 v)) 0) ex y z
def Ba (_n u:Nat)(_arcs:aQ)(v:Nat)(z:Y aI)(k:Nat):Y CI:=gT (!u.testBit v) (z.map (iA v)) k
lemma pz {v:Nat}{i:Y aI}(j:Bool):∀{q:Y Nat},q∈gW v i 0->h9 j 0 q=⟨[],0,0,0,0,0,j,j⟩:=by
 induction i with
 |nil=>intro q u;simp only[gW,dG] at u;subst u;simp[h9,kS,ko,gL]
 |cons c m h=>
  intro q u;simp only[gW,ef] at u;obtain⟨x,g,w⟩:=u;have t:x=0\/x=1\/x=2\/x=3:=(by simp only[f1] at g;omega);rcases t with rfl|rfl|rfl|rfl
  . simp only[eA,fA,fe] at w;split at w;{simp only[fp] at w;obtain⟨y,s,rfl⟩:=w;have z:=h s;have f:kS (. !=0) y=0:=fZ CI.bg z;have p:kS (·==1) y=0:=fZ CI.p1 z;have r:kS (·==2) y=0:=fZ CI.p2 z;have k:kS (λx=>x.testBit 0) y=0:=fZ CI.b0 z;have l:kS (λx=>x.testBit 1) y=0:=fZ CI.b1 z;have n:ble 0 (ko (0::y))=true:=fV.mpr (fL _);have o:ble 0 (gL (0::y))=true:=fV.mpr (fL _);unfold h9;rw[n,o];simp only[kS,f,p,r,k,l,fe];rfl};{cases w}
  all_goals simp at w
lemma rp:∀(q:Y Nat),ko q≤gL q
 | []=>fN 0
 | x :: z=>by have y:=rp z;simp only[ko,gL] at y ⊢;simp only[eI];by_cases u:x=0<;>by_cases v:x=1<;>by_cases w:x=2<;>simp[u,v,w]<;>omega
lemma rF (v:Nat):∀(n:Y aI) (k:Nat) (q:Y Nat),q∈gW v n k->gL q≤k
 | [],_,q,w=>by simp[gW] at w;subst w;simp[gL]
 | c :: l,k,q,w=>by simp only[gW,ef] at w;obtain⟨x,j,t⟩:=w;split at t;{rename_i m;simp only[fp] at t;obtain⟨o,s,rfl⟩:=t;have z:=rF v l _ o s;have u:=(dh.mp m).2;simp only[gL];by_cases y:x=0;{subst y;simp at z ⊢;exact z};{have r:(x==0)=false:=dx.mpr y;simp only[r,dD,fX] at z u ⊢;have p:0<k:=dW (by simpa using u);omega}};{cases t}
lemma AD {v:Nat}{rs:Y aI}(w:Bool):∀{k:Nat} {q:Y Nat},q∈gW v rs k->h9 w k q∈gT w (rs.map (iA v)) k:=by
 induction rs with
 |nil=>
  intro k q hq;simp only[gW,dG] at hq;subst hq
  cases k with
  |zero=>simp[gT,h9,kS,ko,gL]
  |succ k'=>simp[gT,h9,kS,ko,gL,show ble (k'+1) 0=false from rfl]
 |cons c m ih=>
  intro k q hq;have yy:=hq;simp only[gW,ef] at hq;obtain⟨x,hx,o⟩:=hq;have z0:x=0\/x=1\/x=2\/x=3:=(by simp only[f1] at hx;omega);have y2:=wI v c;have y1:=Ae v c;have y0:=Ad v c;have zz:=Ac v c;have n:∀(r:Bool) (g u:Y CI) (z:CI),z∈u->z∈(if r then mA g u else u):=λr g u z j=>by split;{exact mG g u z j};{exact j}
  have i:∀(r:Bool)(g u:Y CI)(z:CI),z∈u->z∈(if r then l4 g u else u):=λr g u z j=>by split;{exact mF g u z j};{exact j}
  have b:∀(r:Bool)(g u:Y CI)(z:CI),z∈u->z∈(if r then l3 g u else u):=λr g u z j=>by split;{exact mE g u z j};{exact j}
  cases k with
  |zero=>
   rcases z0 with rfl|rfl|rfl|rfl
   . simp only[eA,fA,fe] at o;split at o;{rename_i h0;simp only[f8,gT,y2,h0,fY,fp] at o ⊢;obtain⟨y,p,rfl⟩:=o;rw[pz w yy,<- pz w p];exact ih p};{cases o}
   all_goals simp at o
  |succ k1=>
   simp only[f8,gT];rcases z0 with rfl|rfl|rfl|rfl
   . simp only[eA,fA,fe] at o;split at o
     . rename_i h0;simp only[fp] at o;obtain⟨y,p,rfl⟩:=o;simp only[y2,h0,fY]
       have l:h9 w (k1+1) (0::y)=
        ⟨[],2*(h9 w (k1+1) y).bg,2*(h9 w (k1+1) y).p1,2*(h9 w (k1+1) y).p2,
         2*(h9 w (k1+1) y).b0,2*(h9 w (k1+1) y).b1,(h9 w (k1+1) y).bF,(h9 w (k1+1) y).bG⟩:=by
        simp[h9,kS,ko,gL]
       rw[l];exact nv _ _ _ (ih p)
     . cases o
   . split at o
     . rename_i ha;have h1:hH c v 1=true:=(dh.mp ha).1;simp only[fp] at o;obtain⟨y,p,rfl⟩:=o
       have d:beq (iA v c>>>1) 0=false:=dS.mpr λj=>by have a:=fZ (·.testBit 0) (fR.mp j);rw[cZ,eg,y1,h1] at a;cases a
       apply n;simp only[d,dD,fX,y1,h1,fY];have s:ble (k1+1) (1+ko y)=ble k1 (ko y):=eP.mpr (by simp[Nat.ble_eq];omega);have t:ble (k1+1) (1+gL y)=ble k1 (gL y):=eP.mpr (by simp[Nat.ble_eq];omega);have x1:ko (1::y)=1+ko y:=(by simp[ko,ft]);have ys:gL (1::y)=1+gL y:=by simp[gL]
       have l:h9 w (k1+1) (1::y)=
        ⟨[],1+2*(h9 w k1 y).bg,1+2*(h9 w k1 y).p1,2*(h9 w k1 y).p2,
         1+2*(h9 w k1 y).b0,2*(h9 w k1 y).b1,(h9 w k1 y).bF,(h9 w k1 y).bG⟩:=by
        unfold h9;rw[x1,ys,s,t];have e:(1:Nat).testBit 0=true:=rfl;have f:(1:Nat).testBit 1=false:=rfl;simp[kS,e,f]
       rw[l];exact nu _ _ _ (ih p)
     . cases o
   . split at o
     . rename_i ha;have h2:hH c v 2=true:=(dh.mp ha).1;simp only[fp] at o;obtain⟨y,p,rfl⟩:=o
       have d:beq (iA v c>>>1) 0=false:=dS.mpr λj=>by have a:=fZ (·.testBit 1) (fR.mp j);rw[cZ,eg,y0,h2] at a;cases a
       apply n;simp only[d,dD,fX];apply i;simp only[y0,h2,fY];have s:ble (k1+1) (1+ko y)=ble k1 (ko y):=eP.mpr (by simp[Nat.ble_eq];omega);have t:ble (k1+1) (1+gL y)=ble k1 (gL y):=eP.mpr (by simp[Nat.ble_eq];omega);have x0:ko (2::y)=1+ko y:=(by simp[ko,ft]);have yp:gL (2::y)=1+gL y:=by simp[gL]
       have l:h9 w (k1+1) (2::y)=
        ⟨[],1+2*(h9 w k1 y).bg,2*(h9 w k1 y).p1,1+2*(h9 w k1 y).p2,
         2*(h9 w k1 y).b0,1+2*(h9 w k1 y).b1,(h9 w k1 y).bF,(h9 w k1 y).bG⟩:=by
        unfold h9;rw[x0,yp,s,t];have e:(2:Nat).testBit 0=false:=rfl;have f:(2:Nat).testBit 1=true:=rfl;simp[kS,e,f]
       rw[l];exact nt _ _ _ (ih p)
     . cases o
   . split at o
     . rename_i ha;have h3:hH c v 3=true:=(dh.mp ha).1;simp only[fp] at o;obtain⟨y,p,rfl⟩:=o
       have d:beq (iA v c>>>1) 0=false:=dS.mpr λj=>by have a:=fZ (·.testBit 2) (fR.mp j);rw[cZ,eg,zz,h3] at a;cases a
       apply n;simp only[d,dD,fX];apply i;apply b;simp only[zz,h3,fY];have x2:ko y≤k1:=(rp y).trans (rF v m k1 y p);have s:ble (k1+1) (ko y)=false:=dS.mpr λh=>by have:=fV.mp h;omega
       have t:ble (k1+1) (1+gL y)=ble k1 (gL y):=eP.mpr (by simp[Nat.ble_eq];omega);have yz:ko (3::y)=ko y:=(by simp[ko]);have yb:gL (3::y)=1+gL y:=by simp[gL]
       have l:h9 w (k1+1) (3::y)=
        ⟨[],1+2*(h9 w k1 y).bg,2*(h9 w k1 y).p1,2*(h9 w k1 y).p2,
         1+2*(h9 w k1 y).b0,1+2*(h9 w k1 y).b1,false,(h9 w k1 y).bG⟩:=by
        unfold h9;rw[yz,yb,s,t];have e:(3:Nat).testBit 0=true:=rfl;have f:(3:Nat).testBit 1=true:=rfl;simp[kS,e,f]
       rw[l];exact nq _ _ _ (ih p)
     . cases o
lemma EG {n u v:Nat}{z:aQ}{y:Y aI}{q:Y Nat}(h:q∈gW v y (hC n u z v)):hU n u z v q∈Ba n u z v y (hC n u z v):=AD (!u.testBit v) h
def zl (n u: Nat)(arcs: aQ)(x: Y aI)(z: Y (Nat×Nat)): Y (Y CI):=z.map λy=>Ba n u arcs y.1 x y.2
lemma Cn {n u:Nat}{arcs:aQ}{p:Y aI}{z:Y (Nat×Nat)}{r:Y (Y Nat)}(h:r∈rS p z)(s:∀o∈z,o.2=hC n u arcs o.1):∃y:Y CI,∃w:y.length=z.length,y.map (gD p.length)=r/\(∀i (l:i<z.length),y[i]'(w▸l)=hU n u arcs (z[i]'l).1 (gD p.length (y[i]'(w▸l))))/\(∀a∈y,(gD p.length a).length=p.length)/\fq (·∈·) y (zl n u arcs p z):=by
 induction z generalizing r with
 |nil=>simp only[rS,dG] at h;subst h;exact⟨[],rfl,rfl,(λ_ l=>by cases l),(λ_ hc=>by cases hc),List.Forall₂.nil⟩
 |cons o k ih=>
  simp only[rS,ef,fp] at h;obtain⟨col,v,cs,c,rfl⟩:=h;obtain⟨y,w,g,d,hR,f⟩:=ih c (λx hx=>s x (di _ hx));let q:=hU n u arcs o.1 col;have m:col.length=p.length:=EF v;have t:gD p.length q=col:=(by unfold gD q hU;dsimp only;rw[<- m];exact z2 (BM v));refine⟨q::y,by simp[w],?_,?_,?_,?_⟩;{simp[t,g]}
  . intro i l
    cases i with
    |zero=>simp[t,q]
    | succ j=>have hj:j<k.length:=d0 l;simpa using d j hj
  . intro a b;rcases f7.mp b with rfl|hr;{exact z1 _ _ _};{exact hR a hr}
  . have e:o.2=hC n u arcs o.1:=s o dE;unfold zl;simp only[f8];rw[e] at v ⊢;exact List.Forall₂.cons (EG v) f
lemma n1 {α:Type}(f:α->Nat)(x:Nat):∀(u:Y α) (z:Nat),(∀j,x.testBit j=true->z.testBit j=true)->(∀a∈u,∀j,x.testBit j=true->(f a).testBit j=true)->x&&&u.foldl (λv a=>v&&&f a) z=x
 | [],z,y,_=>CS y
 | a :: as,z,y,w=>by simp only[eR];apply n1 f x as (z&&&f a);{intro j t;rw[eM,y j t,w a dE j t];rfl};{intro b s;exact w b (di _ s)}
lemma FA {n u R:Nat}{x:aQ}{w:Y CI}{z:Y (Y CI)}(y:w.length=n)(g:∀v (hv:v<n),w[v]'(y▸hv)=hU n u x v (gD R (w[v]'(y▸hv))))(hR:∀r∈w,(gD R r).length=R)(y2:ve x (w.map (gD R))=true)(zz:fq (·∈·) w z):fq (·∈·) w (GT ((1<<<R)-1) x z):=by
 have xy:z.length=n:=by
  have vb:w.length=z.length:=by
   clear y g hR y2
   induction zz with
   |nil=>rfl
   |cons _ _ ih=>simp[ih]
  omega
 have yp:∀{xs:Y CI} {ds:Y (Y CI)} (hf:fq (·∈·) xs ds),
  ∀i (hi:i<xs.length),
   xs[i]'hi∈ds[i]'(by
    have:xs.length=ds.length:=by clear hi;induction hf with|nil=>rfl|cons _ _ ih=>simp[ih]
    omega):=by
  intro xs ds h
  induction h with
  |nil=>intro i hi;cases hi
  |cons hx _ ih=>
   intro i hi
   cases i with
   |zero=>exact hx
   |succ j=>exact ih j (d0 hi)
 have yy:∀(r:CI)(v:Nat)(hv:v<n),r=w[v]'(y▸hv)->∀j,r.b0.testBit j=true->((1<<<R)-1).testBit j=true:=(by intro r v hv q j f;have k:=g v hv;rw[<- q] at k;have xv:(gD R r).length=R:=hR r (q▸ek _);rw[fZ CI.b0 k,hU] at f;dsimp only at f;rw[pF] at f;split at f;{rename_i wl;exact yX (by omega)};{cases f});have ys:∀(r:CI) (v:Nat) (hv:v<n),r=w[v]'(y▸hv)->∀j,r.b1.testBit j=true->((1<<<R)-1).testBit j=true:=by intro r v hv q j f;have k:=g v hv;rw[<- q] at k;have xv:(gD R r).length=R:=hR r (q▸ek _);rw[fZ CI.b1 k,hU] at f;dsimp only at f;rw[pF] at f;split at f;{rename_i wl;exact yX (by omega)};{cases f}
 suffices ∀(b:Nat) (xs:Y CI) (ds:Y (Y CI)),
  fq (·∈·) xs ds->
  (∀i (hi:i<xs.length),∃hbi:b+i<n,xs[i]'hi=w[b+i]'(y▸hbi))->
  fq (·∈·) xs (BL x z.length ((1<<<R)-1) (oh x 0 z).1 (oh x 0 z).2 b ds) by
  exact this 0 w z zz (λi hi=>⟨by omega,by simp⟩)
 intro b xs ds wb x0
 induction wb generalizing b with
 |nil=>exact List.Forall₂.nil
 | @cons r d va vc z0 _ ih=>
  simp only[BL];obtain⟨s,q⟩:=x0 0 (eC _);simp only[fy,d5] at s q;refine List.Forall₂.cons ?_ (ih (b+1) λi hi=>?_)
  . cases wr:x.filter (λp=>match beq p.2 b with|false=>false|true=>Nat.blt p.1 z.length) with
    |nil=>exact z0
    |cons e es=>
     have m:∀p∈e::es,
      (∀j,r.b0.testBit j=true->((oh x 0 z).1.getD p.1 ((1<<<R)-1)).testBit j=true)/\
      (∀j,r.b1.testBit j=true->((oh x 0 z).2.getD p.1 ((1<<<R)-1)).testBit j=true):=by
      rintro⟨a,b'⟩ hp;rw[<- wr] at hp;obtain⟨w2,c⟩:=eO.mp hp;have yz:(beq b' b&&Nat.blt a z.length)=true:=(by cases v1:beq b' b<;>rw[v1] at c<;>[cases c;exact c]);obtain⟨w1,wj⟩:=dh.mp yz;have v0:b'=b:=fR.mp w1;rw[v0] at w2;have o:a<z.length:=fS.mp wj;have t:a<n:=xy▸o;have l:=e8.mp y2 (a,b) w2;dsimp only at l;have y1:(w.map (gD R)).getD a []=gD R (w[a]'(y▸t)):=(by rw[dj _ _ (by simp[y,t]),eh]);have y0:(w.map (gD R)).getD b []=gD R (w[b]'(y▸s)):=(by rw[dj _ _ (by simp[y,s]),eh]);rw[y1,y0] at l;have wf:(gD R (w[b]'(y▸s))).length=R:=hR _ (ek _);have wg:(gD R (w[a]'(y▸t))).length=R:=hR _ (ek _);have xp:r.b0&&&(w[a]'(y▸t)).b0=r.b0:=(by rw[q,fZ CI.b0 (g b s),fZ CI.b0 (g a t),hU,hU];dsimp only;exact Bd wf wg l 0);have x2:r.b1&&&(w[a]'(y▸t)).b1=r.b1:=(by rw[q,fZ CI.b1 (g b s),fZ CI.b1 (g a t),hU,hU];dsimp only;exact Bd wf wg l 1);have yb:w[a]'(y▸t)∈z[a]'o:=yp zz a (y▸t);have wi:x.any (λp=>beq p.1 (0+a))=true:=ed.mpr ⟨(a,b),w2,by simp[Nat.beq_refl]⟩;have x1:=yn x 0 z a o wi;have wo:=ym x 0 z
      have wv:(oh x 0 z).1.getD a ((1<<<R)-1)=vX (z[a]'o):=by
       rw[dj _ _ (by omega)]
       have:=x1.1;rwa[dj _ _ (by omega)] at this
      have ws:(oh x 0 z).2.getD a ((1<<<R)-1)=vW (z[a]'o):=by
       rw[dj _ _ (by omega)]
       have:=x1.2;rwa[dj _ _ (by omega)] at this
      rw[wv,ws];refine⟨λj f=>?_,λj f=>?_⟩
      . have xx:(w[a]'(y▸t)).b0.testBit j=true:=by
         have:=fZ (·.testBit j) xp;rw[eM,f,fg] at this;exact this
        rw[vX,Ew,eN];exact g2 (ed.mpr ⟨_,yb,xx⟩)
      . have xx:(w[a]'(y▸t)).b1.testBit j=true:=by
         have:=fZ (·.testBit j) x2;rw[eM,f,fg] at this;exact this
        rw[vW,Ev,eN];exact g2 (ed.mpr ⟨_,yb,xx⟩)
     have h0:=n1 (λp=>(oh x 0 z).1.getD p.1 ((1<<<R)-1)) r.b0 _ _
      (yy r b s q) (λp hp=>(m p hp).1)
     have h1:=n1 (λp=>(oh x 0 z).2.getD p.1 ((1<<<R)-1)) r.b1 _ _
      (ys r b s q) (λp hp=>(m p hp).2)
     have zs:=t6 z0 h0 h1;cases beq ((e::es).foldl (λwa p=>land wa ((oh x 0 z).1.getD p.1 ((1<<<R)-1))) ((1<<<R)-1)) ((1<<<R)-1);{exact zs}
     . cases beq ((e::es).foldl (λwa p=>land wa ((oh x 0 z).2.getD p.1 ((1<<<R)-1))) ((1<<<R)-1)) ((1<<<R)-1);{exact zs};{exact z0}
  . obtain⟨h1,h2⟩:=x0 (i+1) (eF hi);exact⟨by omega,by simpa[fm,ft 1 i] using h2⟩
def iG (m:a9.aN):Y Nat:=
 let z:=bI m
 (List.range z.length).map λv=>q8 30 λi=>
  decide (a9.gV z (i/6)=v)||decide (a9.gV z (5+(i % 6))=v)
def CN:Y Nat->Nat->Nat
 | [],_=>0
 | w::y,z=>(if z.testBit 0 then w else 0)|||CN y (z>>>1)
lemma E2 (x:Y Nat)(z i:Nat):(CN x z).testBit i=true<->∃v,∃u:v<x.length,z.testBit v=true/\(x[v]'u).testBit i=true:=by
 induction x generalizing z with
 |nil=>simp[CN]
 |cons w x r=>
  simp only[CN,f0,eN,r];constructor;{rintro (h0|⟨v,u,t,s⟩);{cases y:z.testBit 0;{simp[y] at h0};{simp only[y,fY] at h0;exact⟨0,eC _,y,h0⟩}};{exact⟨v+1,eF u,by rw[cZ,ft] at t;exact t,s⟩}}
  . rintro⟨v,u,t,s⟩
    cases v with
    |zero=>left;simp[t];exact s
    |succ v=>right;exact⟨v,d0 u,by rw[cZ,ft];exact t,s⟩
lemma ES (m:a9.aN)(z:Nat)(x:∀v,z.testBit v=true->v<(bI m).length):CN (iG m) z=rV m z:=by
 apply dg;intro i;apply eP.mpr;rw[E2,rV,ug];constructor
 . rintro⟨v,o,s,q⟩
   have p:v<(bI m).length:=by simpa[iG] using o
   have y:(q8 30 λj=>
    decide (a9.gV (bI m) (j/6)=v) ||
    decide (a9.gV (bI m) (5+(j % 6))=v)).testBit i=true:=by
    simpa[iG] using q
   rw[ug] at y;refine⟨y.1,?_⟩;simp only[eN,dU] at y ⊢;rcases y.2 with t|u;{left;rw[t];exact s};{right;rw[u];exact s}
 . rintro⟨r,w⟩;simp only[eN] at w;rcases w with t|u;{refine⟨a9.gV (bI m) (i/6),by simpa[iG] using x _ t,t,?_⟩;simp only[iG,eh,dJ];rw[ug];exact⟨r,by simp⟩};{refine⟨a9.gV (bI m) (5+(i % 6)),by simpa[iG] using x _ u,u,?_⟩;simp only[iG,eh,dJ];rw[ug];exact⟨r,by simp⟩}
def vK (y:Y Nat)(z:Y (Y Nat)):Y ag.aS:=let x:=(z.head?.getD []).length;(List.range x).map λj=>let (a,b):=vl z j;(CN y a,CN y b)
lemma Fe (x:ag.aS)(z:Y ag.aS):ag.sM (AV x z)=(x.1&&&x.2)|||ag.sM z:=by
 induction z with
 |nil=>rfl
 |cons y w v=>unfold AV;split;{rfl};{simp only[ag.sM,v];apply dg;intro k;simp only[f0,eM];cases x.1.testBit k<;>cases x.2.testBit k<;>cases y.1.testBit k<;>cases y.2.testBit k<;>cases (ag.sM w).testBit k<;>rfl}
lemma Fd (z:Y ag.aS):ag.sM (vC z)=ag.sM z:=by induction z with|nil=>rfl|cons x xs ih=>change ag.sM (AV x (vC xs))=_;rw[Fe,ih];rfl
lemma Ff (z:Y ag.aS):ag.sM (z.map v3)=ag.sM z:=by
 induction z with
 |nil=>rfl
 |cons x w y=>simp only[f8,ag.sM,v3,y];congr 1;by_cases h:x.1≤x.2;{rw[eZ h,Nat.max_eq_right h]};{rw[Nat.min_eq_right (by omega),Nat.max_eq_left (by omega)];apply dg;intro k;simp only[eM,Bool.and_comm]}
lemma Fo (p:Nat)(x:ag.aS)(z:Y ag.aS):ag.pM p (AV x z)=ag.nN (ag.nN (ag.pM p z) x.1 (x.1.testBit p)) x.2 (x.2.testBit p):=by
 induction z with
 |nil=>rfl
 |cons y w v=>
  unfold AV;split;{rfl}
  . change ag.nN (ag.nN (ag.pM p (AV x w)) y.1 (y.1.testBit p)) y.2 (y.2.testBit p)=
     ag.nN (ag.nN (ag.nN (ag.nN (ag.pM p w) y.1 (y.1.testBit p)) y.2 (y.2.testBit p)) x.1 (x.1.testBit p)) x.2 (x.2.testBit p)
    rw[v,ag.zG _ x.2 y.1,ag.zG _ x.1 y.1,ag.zG _ x.2 y.2,ag.zG _ x.1 y.2]
lemma DV (p:Nat)(z:Y ag.aS):ag.pM p (vC z)=ag.pM p z:=by induction z with|nil=>rfl|cons x xs ih=>change ag.pM p (AV x (vC xs))=_;rw[Fo,ih];rfl
lemma DX (p:Nat)(z:Y ag.aS):ag.pM p (z.map v3)=ag.pM p z:=by
 induction z with
 |nil=>rfl
 |cons x y w=>
  change ag.nN (ag.nN (ag.pM p (y.map v3)) (min x.1 x.2) ((min x.1 x.2).testBit p)) (max x.1 x.2) ((max x.1 x.2).testBit p)=
   ag.nN (ag.nN (ag.pM p y) x.1 (x.1.testBit p)) x.2 (x.2.testBit p)
  rw[w];by_cases h:x.1≤x.2;{rw[eZ h,Nat.max_eq_right h]};{rw[Nat.min_eq_right (by omega),Nat.max_eq_left (by omega)];exact ag.zG _ _ _ _ _}
lemma DZ {m:a9.aN}{z:Y (Y Nat)}(t:z.length=(bI m).length)(w:ag.jh (phys m z)=true):ag.E0 (vK (iG m) z)=true:=by have u:phys m z=vC ((vK (iG m) z).map v3):=(by unfold phys vK;dsimp only;congr 1;rw[fB];apply dz;intro j _;simp only[dB];have x:∀v,(vl z j).1.testBit v=true->v<(bI m).length:=(by intro v s;dsimp only[vl] at s;rw[ug] at s;exact t▸s.1);have y:∀v,(vl z j).2.testBit v=true->v<(bI m).length:=(by intro v s;dsimp only[vl] at s;rw[ug] at s;exact t▸s.1);rcases hdec:vl z j with⟨a,b⟩;rw[hdec] at x y;dsimp only;rw[ES m a x,ES m b y]);have r:=ag.Fc w;rw[u,Fd,Ff] at r;unfold ag.E0;simp only[e9,fT,e8];refine⟨r,λp q=>ag.Fm ?_⟩;rw[<- DX,<- DV,<- u];exact ag.DT w q
def zI {α:Type}:Nat->Y α->Y (Nat×α)
 | _,[]=>[]
 | k,x::z=>(k,x)::zI (k+1) z
lemma Cp {α:Type}:∀{k:Nat} {z:Y α} {v:Nat} {x:α},(v,x)∈zI k z->∃j,∃w:j<z.length,v=k+j/\z[j]'w=x
 | _,[],_,_,y=>by cases y
 | k,a::as,v,x,y=>by rcases f7.mp y with s|t;{cases s;exact⟨0,eC _,(fy k).symm,rfl⟩};{obtain⟨j,w,r,u⟩:=Cp t;exact⟨j+1,eF w,by omega,u⟩}
lemma CQ {α:Type}:∀{k:Nat} {y:Y α} (j:Nat) (z:j<y.length),(k+j,y[j]'z)∈zI k y
 | _,[],_,z=>by cases z
 | k,a::as,0,_=>by simp[zI]
 | k,a::as,j + 1,z=>by have h:=CQ (k:=k+1) j (d0 z);have x:k+1+j=k+(j+1):=(by omega);rw[x] at h;exact di _ h
lemma F6 {α β:Type}{R:α->β->Prop}{x:Y α}{y:Y β}(h:fq R x y)(k:Nat):fq (λp q=>p.1=q.1/\R p.2 q.2) (zI k x) (zI k y):=by
 induction h generalizing k with
 |nil=>exact List.Forall₂.nil
 |cons z _ w=>exact List.Forall₂.cons ⟨rfl,z⟩ (w (k+1))
lemma FC {α β:Type}{R:α->β->Prop}{t:Y α}{k v:Y β}(h:fq R t k)(g:v.Perm k):∃x,x.Perm t/\fq R x v:=by
 induction g generalizing t with
 |nil=>cases h;exact⟨[],f6 _,List.Forall₂.nil⟩
 |cons y _ i=>
  cases h with
  |cons s z=>obtain⟨x,r,o⟩:=i z;exact⟨_::x,r.cons _,List.Forall₂.cons s o⟩
 | swap c d l=>
  cases h with
  |cons e z=>
   cases z with
   |cons f w=>exact⟨_::_::_,List.Perm.swap _ _ _,List.Forall₂.cons f (List.Forall₂.cons e w)⟩
 | trans _ _ ih1 ih2=>obtain⟨j,p,m⟩:=ih2 h;obtain⟨u,q,n⟩:=ih1 m;exact⟨u,q.trans p,n⟩
def EY (p:Nat×Y CI×Nat):Y (Nat×Y CI×Nat)->Y (Nat×Y CI×Nat)
 | []=>[p]
 | q :: z=>if ble p.2.2 q.2.2 then p::q::z else q::EY p z
def CF:Y (Nat×Y CI×Nat)->Y (Nat×Y CI×Nat)
 | []=>[]
 | p :: z=>EY p (CF z)
lemma Fw (p:Nat×Y CI×Nat)(z:Y (Nat×Y CI×Nat)):(EY p z).Perm (p::z):=by
 induction z with
 |nil=>exact f6 _
 |cons q z y=>unfold EY;split;{exact f6 _};{exact (y.cons q).trans (List.Perm.swap p q z)}
lemma DH (z:Y (Nat×Y CI×Nat)):(CF z).Perm z:=by
 induction z with
 |nil=>exact f6 _
 |cons p z y=>exact (Fw p _).trans (y.cons p)
def D2 (z:Y (Nat×Y CI)):Y (Nat×Y CI):=(CF (z.map λp=>(p.1,p.2,p.2.length))).map λq=>(q.1,q.2.1)
lemma sDp (z:Y (Nat×Y CI)):(D2 z).Perm z:=by unfold D2;have x:=(DH (z.map λp=>(p.1,p.2,p.2.length))).map (λq=>(q.1,q.2.1));have y:(z.map λp=>(p.1,p.2,p.2.length)).map (λq=>(q.1,q.2.1))=z:=(by apply List.ext_getElem<;>simp);rwa[y] at x
def fC (v:Nat):Y (Nat×CI)->GX CI
 | []=>none
 | (k,y)::z=>match beq k v with|true=>some y|false=>fC v z
lemma GS {v:Nat}{y:Y (Nat×CI)}{w:CI}(h:fC v y=some w):(v,w)∈y:=by
 induction y with
 |nil=>cases h
 |cons p x u=>rcases p with⟨k,c⟩;simp only[fC] at h;cases z:beq k v<;>rw[z] at h;{exact di _ (u h)};{cases h;rw[fR.mp z];exact dE}
lemma fCm {v:Nat}{c:CI}{x:Y (Nat×CI)}(s:(v,c)∈x)(z:∀w,(v,w)∈x->w=c):fC v x=some c:=by
 induction x with
 |nil=>cases s
 |cons p t r=>rcases p with⟨k,c0⟩;simp only[fC];cases y:beq k v;{rcases f7.mp s with n|o;{cases n;rw[fF] at y;cases y};{exact r o (λw u=>z w (di _ u))}};{have q:k=v:=fR.mp y;subst q;exact fZ some (z c0 dE)}
def Db (n R:Nat)(z:Y (Nat×CI)):Y (Y Nat):=(List.range n).map λv=>match fC v z with|some ci=>gD R ci|none=>[]
lemma mQ (v:Nat):∀(z:Y aI) (k:Nat) (q:Y Nat),q∈gW v z k->gE (z.map (iA v))≤gL q
 | [],_,q,w=>by simp[gW] at w;subst w;simp[gE,gL]
 | c :: m,k,q,w=>by simp only[gW,ef] at w;obtain⟨x,l,u⟩:=w;split at u;{rename_i n;simp only[fp] at u;obtain⟨o,t,rfl⟩:=u;have r:=mQ v m _ o t;simp only[f8,iZ,gL,wI];by_cases y:x=0;{subst y;have p:hH c v 0=true:=(dh.mp n).1;simp[p];exact r};{have s:(x==0)=false:=dx.mpr y;simp only[s,dD,fX];cases hH c v 0<;>simp<;>omega}};{cases u}
lemma t9 (v:Nat):∀(n:Y aI) (k:Nat) (q:Y Nat),q∈gW v n k->gL q≤k
 | [],k,q,w=>by simp[gW] at w;subst w;simp[gL]
 | c :: l,k,q,w=>by simp only[gW,ef] at w;obtain⟨x,j,t⟩:=w;split at t;{rename_i m;simp only[fp] at t;obtain⟨o,s,rfl⟩:=t;have z:=t9 v l _ o s;have u:=(dh.mp m).2;simp only[gL];by_cases y:x=0;{subst y;simp at z ⊢;exact z};{have r:(x==0)=false:=dx.mpr y;simp only[r,dD,fX] at z u ⊢;have p:0<k:=dW (by simpa using u);omega}};{cases t}
lemma nH (v:Nat):∀(a b:Y aI) (k:Nat) (q:Y Nat),q∈gW v (a++b) k->q.take a.length∈gW v a k
 | [],_,_,_,_=>by simp[gW]
 | c :: t,b,k,q,u=>by simp only[ei,gW,ef] at u;obtain⟨x,s,z⟩:=u;split at z;{rename_i r;simp only[fp] at z;obtain⟨w,y,rfl⟩:=z;simp only[ep,List.take_succ_cons,gW,ef];exact⟨x,s,by rw[fI r];exact fp.mpr ⟨w.take t.length,nH v t b _ w y,rfl⟩⟩};{cases z}
lemma wn (z:Nat):∀ex m,y6 z ex m≤ex
 | 0,_=>fN 0
 | k + 1,m=>by simp only[y6];have:=wn z k m;split<;>omega
lemma nm (z:Nat):∀(l:Nat) (q:Y Nat),z+l=q.length->y6 z l (kS (. !=0) q)≤gL (q.drop z)
 | 0,q,_=>fL _
 | k + 1,q,n=>by
  simp only[y6];have y:z+k<q.length:=by omega
  have r:(kS (. !=0) q).testBit (z+k)=(q[z+k]'y !=0):=(by rw[pF,fI y,dj _ 0 y]);rw[r];have v:q.drop z=(q.take (z+k)).drop z++q[z+k]'y::q.drop (z+k+1):=(by rw[<- List.drop_eq_getElem_cons y,<- List.drop_append_of_le_length (by simp;omega),da]);have p:=nm z k (q.take (z+k)) (by simp;omega);have w:∀j<k,(kS (. !=0) (q.take (z+k))).testBit (z+j)=(kS (. !=0) q).testBit (z+j):=by intro j g;rw[pF,pF,fI (by simp;omega),fI (by omega)];rw[dj _ 0 (by simp;omega),dj _ 0 (by omega),List.getElem_take]
  have x:∀m,(∀j<m,(kS (. !=0) (q.take (z+k))).testBit (z+j)=(kS (. !=0) q).testBit (z+j))->y6 z m (kS (. !=0) (q.take (z+k)))=y6 z m (kS (. !=0) q):=by
   intro m;induction m with
   |zero=>intro _;rfl
   |succ j i=>intro o;simp only[y6];rw[o j (eu j),i (λt h=>o t (e2 h))]
  rw[x k w] at p;rw[v,md,gL]
  cases s:(q[z+k]'y==0) with
  |true=>have u:(q[z+k]'y != 0)=false:=(by simp[bne,s]);simp only[u,dD,fX,fY,fv];omega
  |false=>have u:(q[z+k]'y != 0)=true:=(by simp[bne,s]);simp only[u,dD,fX,fY];omega
lemma zF {v y x:Nat}{z:Y aI}{q:Y Nat}(t:q∈gW v (z++f2 x aI.empty) y):y6 z.length x (kS (. !=0) q)≤(if Nat.blt x (y-gE (z.map (iA v))) then x else y-gE (z.map (iA v))):=by have u:q.length=z.length+x:=(by simpa[dN,de] using EF t);have r:y6 z.length x (kS (. !=0) q)≤x:=wn z.length x _;have w:=nH v z (f2 x aI.empty) y q t;have o:gE (z.map (iA v))≤gL (q.take z.length):=mQ v z y _ w;have n:y6 z.length x (kS (. !=0) q)≤gL (q.drop z.length):=nm z.length x q u.symm;have p:gL q≤y:=t9 v _ y q t;have s:gL (q.take z.length)+gL (q.drop z.length)=gL q:=(by rw[<- md,da]);split;{exact r};{omega}
def yC (y:aQ)(v:Nat)(x:CI)(z:Y (Nat×CI)):Bool:=
 match y with
 | []=>true
 | _=>y.all λ(a,b)=>
  if beq a v then  match fC b z with | none=>true | some pb=>beq (pb.b0&&&x.b0) pb.b0&&beq (pb.b1&&&x.b1) pb.b1 else if beq b v then
   match fC a z with | none=>true | some pa=>beq (x.b0&&&pa.b0) x.b0&&beq (x.b1&&&pa.b1) x.b1
  else true
def ZChF:Y Nat:=[7,23,16,14,19,22]
lemma zm:ZChF.all (λp=>ag.pV.contains p)=true:=by decide +kernel
def hY (z b0 b1:Nat):Y (Nat×Nat)->Y (Nat×Nat)
 | []=>[]
 | (a,b) :: t=>
  (match beq (land b0 1) 0 with|true=>a|false=>lor a z,
   match beq (land b1 1) 0 with|true=>b|false=>lor b z) ::
  hY z (shiftRight b0 1) (shiftRight b1 1) t
lemma kT (z b0 b1 a b:Nat)(t:Y (Nat×Nat)):hY z b0 b1 ((a,b)::t)=(if b0.testBit 0 then a|||z else a,if b1.testBit 0 then b|||z else b)::hY z (b0>>>1) (b1>>>1) t:=by
 conv_lhs=>unfold hY
 rw[show (1:Nat)=shiftLeft 1 0 from rfl,G4.ad.gB,G4.ad.gB];cases b0.testBit 0<;>cases b1.testBit 0<;>rfl
lemma pN (y b0 b1:Nat)(z:Y (Nat×Nat)):(hY y b0 b1 z).length=z.length:=by
 induction z generalizing b0 b1 with
 |nil=>rfl
 |cons h t x=>simp[hY,x]
lemma pO (x b0 b1:Nat)(z:Y (Nat×Nat))(j:Nat)(y:j<z.length):(hY x b0 b1 z)[j]'(by rw[pN];exact y)=(if b0.testBit j then (z[j]'y).1|||x else (z[j]'y).1,if b1.testBit j then (z[j]'y).2|||x else (z[j]'y).2):=by
 induction z generalizing b0 b1 j with
 |nil=>cases y
 |cons h t w=>
  rcases h with⟨a,b⟩
  cases j with
  |zero=>simp only[kT,d5]
  |succ j=>simp only[kT,List.getElem_cons_succ];rw[w (b0>>>1) (b1>>>1) j (d0 y)];simp only[cZ,ft 1 j]
inductive aK where
 | leaf (bi : Nat) (xs : Y CI)
 | node (bi : Nat) (bit : Nat) (t1 t0 : aK)
def lx:aK->Nat
 | .leaf u _=>u
 | .node u _ _ _=>u
def Fu:Y CI->Bool
 | _ :: _ :: _ :: _ :: _ :: _=>false
 | _=>true
def j1 (w:Nat):Y CI->Y CI->Y CI->Y CI×Y CI
 | [],z,y=>(z,y)
 | x :: v,z,y=>
  match beq (land x.bg w) 0 with | true=>j1 w v z (x::y) | false=>j1 w v (x::z) y
lemma l8 (b:Nat):∀(y w v:Y CI) (z:CI),(z∈(j1 (shiftLeft 1 b) y w v).1<->(z∈y/\z.bg.testBit b=true)\/z∈w)/\(z∈(j1 (shiftLeft 1 b) y w v).2<->(z∈y/\z.bg.testBit b=false)\/z∈v)
 | [],w,v,z=>by simp[j1]
 | x :: y,w,v,z=>by unfold j1;rw[G4.ad.gB];cases t:x.bg.testBit b;{have u:=l8 b y w (x::v) z;simp only[f4];constructor;{rw[u.1];simp only[f7];constructor;{rintro (⟨h1,h2⟩|h);exact g3 ⟨g2 h1,h2⟩;exact g2 h};{rintro (⟨rfl|h1,h2⟩|h);rw[t] at h2;cases h2;exact g3 ⟨h1,h2⟩;exact g2 h}};{rw[u.2];simp only[f7];constructor;{rintro (⟨h1,h2⟩|rfl|h);exact g3 ⟨g2 h1,h2⟩;exact g3 ⟨g3 rfl,t⟩;exact g2 h};{rintro (⟨rfl|h1,h2⟩|h);exact g2 (g3 rfl);exact g3 ⟨h1,h2⟩;exact g2 (g2 h)}}};{have u:=l8 b y (x::w) v z;simp only[f9];constructor;{rw[u.1];simp only[f7];constructor;{rintro (⟨h1,h2⟩|rfl|h);exact g3 ⟨g2 h1,h2⟩;exact g3 ⟨g3 rfl,t⟩;exact g2 h};{rintro (⟨rfl|h1,h2⟩|h);exact g2 (g3 rfl);exact g3 ⟨h1,h2⟩;exact g2 (g2 h)}};{rw[u.2];simp only[f7];constructor;{rintro (⟨h1,h2⟩|h);exact g3 ⟨g2 h1,h2⟩;exact g2 h};{rintro (⟨rfl|h1,h2⟩|h);rw[t] at h2;cases h2;exact g3 ⟨h1,h2⟩;exact g2 h}}}
def gY:Nat->Y CI->aK
 | _,[]=>.leaf 0 []
 | 0,z=>.leaf (xl z) z
 | b + 1,z=>
  match Fu z with
  |true=>.leaf (xl z) z
  |false=>
   let p:=j1 (shiftLeft 1 b) z [] []
   match p.1 with
   | []=>gY b z
   | _ :: _=>
    match p.2 with | []=>gY b z | _ :: _=>let y:=gY b p.1;let x:=gY b p.2;.node (lor (lx y) (lx x)) b y x
def jc (z:Nat)(f:CI->Bool):aK->Bool
 | .leaf u w=>
  match beq (land u z) z with
  |false=>true
  |true=>w.all λx=>match beq (land x.bg z) z with|false=>true|true=>f x
 | .node u b y v=>
  match beq (land u z) z with
  |false=>true
  |true=>
   match beq (land z (shiftLeft 1 b)) 0 with
   |false=>jc z f y
   |true=>match jc z f y with|false=>false|true=>jc z f v
lemma ki:∀(k:Nat) (y:Y CI) (z:CI),z∈y->∀j,z.bg.testBit j=true->(lx (gY k y)).testBit j=true
 | _,[],_,h,_,_=>by cases h
 | 0,x :: y,z,h,j,w=>by simp only[gY,lx,xl,yW,eN];exact g2 (ed.mpr ⟨z,h,w⟩)
 | b + 1,x :: y,z,h,j,w=>by
  unfold gY;dsimp only
  cases Fu (x::y)
  . cases r:(j1 (shiftLeft 1 b) (x::y) [] []).1 with
    |nil=>exact ki b (x::y) z h j w
    |cons o t=>
     cases s:(j1 (shiftLeft 1 b) (x::y) [] []).2 with
     |nil=>exact ki b (x::y) z h j w
     |cons p u=>
      change (lx (gY b (o::t))|||lx (gY b (p::u))).testBit j=true;rw[f0,eN];have q:=l8 b (x::y) [] [] z
      cases v:z.bg.testBit b with
      |true=>left;exact ki b _ z (r▸q.1.mpr (g3 ⟨h,v⟩)) j w
      | false => right;exact ki b _ z (s▸q.2.mpr (g3 ⟨h,v⟩)) j w
  . simp only[lx,xl,yW,eN];exact g2 (ed.mpr ⟨z,h,w⟩)
lemma pZ {r z u:Nat}(y:(r&&&z)=z)(x:∀j,r.testBit j=true->u.testBit j=true):(u&&&z)=z:=by
 apply dg;intro j;rw[eM]
 cases v:z.testBit j with
 |false=>simp
 |true=>
  have w:r.testBit j=true:=by have:=fZ (·.testBit j) y;rw[eM,v,fe] at this;exact this
  rw[x j w];rfl
lemma i3 {z:Nat}{f:CI->Bool}:∀(k:Nat) (s:Y CI),jc z f (gY k s)=true->∀v∈s,(v.bg&&&z)=z->f v=true
 | _,[],_,_,u,_=>by cases u
 | 0,x :: s,w,v,u,y=>by
  unfold gY jc at w
  have g:(xl (x::s)&&&z)=z:=pZ y (λj i=>by
   simp only[xl,yW,eN];exact g2 (ed.mpr ⟨v,u,i⟩))
  change (match beq (xl (x::s)&&&z) z with|false=>true|true=>_)=true at w;rw[fR.mpr g] at w;dsimp only at w;have l:=e8.mp w v u;change (match beq (v.bg&&&z) z with|false=>true|true=>f v)=true at l;rw[fR.mpr y] at l;exact l
 | b + 1,x :: s,w,v,u,y=>by
  unfold gY at w;dsimp only at w;cases z0:Fu (x::s)<;>rw[z0] at w
  . cases o:(j1 (shiftLeft 1 b) (x::s) [] []).1 with
    |nil=>rw[o] at w;exact i3 b (x::s) w v u y
    |cons h r=>
     rw[o] at w
     cases p:(j1 (shiftLeft 1 b) (x::s) [] []).2 with
     |nil=>rw[p] at w;exact i3 b (x::s) w v u y
     |cons c q=>
      rw[p] at w;unfold jc at w;have hm:=l8 b (x::s) [] [] v;have m:v.bg.testBit b=true->v∈h::r:=λhb=>o▸hm.1.mpr (g3 ⟨u,hb⟩);have e:v.bg.testBit b=false->v∈c::q:=λhb=>p▸hm.2.mpr (g3 ⟨u,hb⟩)
      have g:((lx (gY b (h::r))|||lx (gY b (c::q)))&&&z)=z:=
       pZ y (λj i=>by
        rw[f0,eN]
        cases t:v.bg.testBit b with
        |true=>left;exact ki b _ v (m t) j i
        |false=>right;exact ki b _ v (e t) j i)
      change (match beq ((lx (gY b (h::r))|||lx (gY b (c::q)))&&&z) z with|false=>true|true=>_)=true at w;rw[fR.mpr g] at w;dsimp only at w;rw[G4.ad.gB] at w
      cases n:z.testBit b with
      |true=>
       rw[n] at w
       have t:v.bg.testBit b=true:=by
        have:=fZ (·.testBit b) y
        rw[eM,n,fe] at this;exact this
       exact i3 b _ w v (m t) y
      |false=>
       rw[n] at w;have d:jc z f (gY b (h::r))=true/\jc z f (gY b (c::q))=true:=by cases a:jc z f (gY b (h::r))<;>rw[a] at w;{cases w};{exact⟨rfl,w⟩}
       cases t:v.bg.testBit b with
       |true=>exact i3 b _ d.1 v (m t) y
       | false => exact i3 b _ d.2 v (e t) y
  . unfold jc at w
    have g:(xl (x::s)&&&z)=z:=pZ y (λj i=>by
     simp only[xl,yW,eN];exact g2 (ed.mpr ⟨v,u,i⟩))
    change (match beq (xl (x::s)&&&z) z with|false=>true|true=>_)=true at w;rw[fR.mpr g] at w;dsimp only at w;have l:=e8.mp w v u;change (match beq (v.bg&&&z) z with|false=>true|true=>f v)=true at l;rw[fR.mpr y] at l;exact l
inductive aL where
 | empty
 | last (v : Nat) (tL : aK)
 | step (v : Nat) (dom : Y CI) (rA rP : Nat) (remOpt : GX (Y (Nat × Nat))) (next : aL)
def jl (R:Nat)(z:Y CI):aK:=if ble z.length 24 then .leaf (xl z) z else gY R z
lemma qR (R:Nat)(v:Y CI){z:Nat}{f:CI->Bool}(h:jc z f (jl R v)=true)(w:CI)(x:w∈v)(y:(w.bg&&&z)=z):f w=true:=by
 unfold jl at h;split at h
 . unfold jc at h
   have t:(xl v&&&z)=z:=pZ y λj s=>by rw[xl,yW,eN];exact g2 (ed.mpr ⟨w,x,s⟩)
   change (match beq (xl v&&&z) z with|false=>true|true=>_)=true at h;rw[fR.mpr t] at h;dsimp only at h;have u:=e8.mp h w x;change (match beq (w.bg&&&z) z with|false=>true|true=>f w)=true at u;rw[fR.mpr y] at u;exact u
 . exact i3 R v h w x y
def gF (cw:Y Nat)(R:Nat)(mps:Y Nat):Y (Nat×Y CI)->aL×Nat×Nat
 | []=>(.empty,0,0)
 | [(v,d)]=>let t:=jl R d;(.last v t,lx t,mps.getD v 0)
 | [(s,u),(x,w)]=>let p:=jl R w;let q:=lx p;let o:=mps.getD x 0;let z:=if ble u.length 2 then none else some (hY (cw.getD x 0) (vX w) (vW w) (f2 R (0,0)));(.step s u q o z (.last x p),lor (xl u) q,Nat.add (mps.getD s 0) o)
 | (v,d) :: n :: y=>let r:=gF cw R mps (n::y);(.step v d r.2.1 r.2.2 none r.1,lor (xl d) r.2.1,Nat.add (mps.getD v 0) r.2.2)
lemma vq (R:Nat)(y:Y CI)(z:CI)(h:z∈y)(j:Nat)(x:z.bg.testBit j=true):(lx (jl R y)).testBit j=true:=by unfold jl;split;{simp only[lx,xl,yW,eN];exact g2 (ed.mpr ⟨z,h,x⟩)};{exact ki R y z h j x}
lemma Ch (y:Y (Nat×CI))(z j:Nat):(y.foldl (λx p=>x|||p.2.bg) z).testBit j=(z.testBit j||y.any (λp=>p.2.bg.testBit j)):=by
 induction y generalizing z with
 |nil=>simp
 |cons p w v=>simp only[eR,v,f0,ff,fh]
lemma B5 {cw:Y Nat}{R:Nat}{mps:Y Nat}{l:Y (Nat×CI)}{w:Y (Nat×Y CI)}(n:fq (λp d=>p.1=d.1/\p.2∈d.2) l w){p:Nat×CI}(o:p∈l)(j:Nat)(y:p.2.bg.testBit j=true):(gF cw R mps w).2.1.testBit j=true:=by
 induction n with
 |nil=>cases o
 | @cons x d e f i q k=>
  rcases d with⟨v,z⟩;have r:x.2∈z:=i.2
  cases f with
  |nil=>cases q;rcases f7.mp o with rfl|h;{exact vq R z p.2 r j y};{cases h}
  |cons m s=>
   have u:(gF cw R mps ((v,z)::m::s)).2.1=xl z|||(gF cw R mps (m::s)).2.1:=by
    cases s with
    |nil=>rcases m with⟨c,b⟩;rfl
    |cons a g=>rfl
   rw[u,f0,eN];rcases f7.mp o with rfl|t;{left;simp only[xl,yW,eN];exact g2 (ed.mpr ⟨p.2,r,y⟩)};{right;exact k t}
lemma B4 {cw:Y Nat}{R lo ex:Nat}{mps:Y Nat}{t:Y (Nat×CI)}{y:Y (Nat×Y CI)}(u:∀p∈t,y6 lo ex p.2.bg≤mps.getD p.1 0)(s:fq (λp d=>p.1=d.1/\p.2∈d.2) t y):∀z,yD lo ex z≤yD lo ex (t.foldl (λa p=>a|||p.2.bg) z)+(gF cw R mps y).2.2:=by
 induction s with
 |nil=>intro z;exact fN _
 | @cons x d g o k m l=>
  intro z;rcases d with⟨v,n⟩;have b:=C0 lo ex z x.2.bg
  have c:y6 lo ex x.2.bg≤mps.getD v 0:=by have:=u x dE;rwa[k.1] at this
  have e:=l (λq j=>u q (di _ j)) (z|||x.2.bg)
  have w:(gF cw R mps ((v,n)::o)).2.2=mps.getD v 0+(gF cw R mps o).2.2:=by
   cases o with
   |nil=>simp[gF]
   |cons h r=>
    cases r with
    |nil=>rcases h with⟨f,dL⟩;rfl
    |cons d3 i=>rfl
  rw[eR,w];omega
def lz (p:Nat):Nat->Y (Nat×Nat)->Y (Nat×Nat)->Bool
 | 0,_,_=>false
 | _,[],_=>true
 | _,_,[]=>true
 | m,(w,x) :: s,(t,u) :: v=>
  let z:=if (w|||t).testBit p then m&&&w else m
  match z with
  | 0=>false
  | _=>let y:=if (x|||u).testBit p then z&&&x else z;match y with | 0=>false | _=>lz p y s v
def n7 (z m:Nat):Y (Nat×Nat)->Y (Nat×Nat)->Bool
 | [],_=>match beq m 0 with|true=>false|false=>true
 | _,[]=>match beq m 0 with|true=>false|false=>true
 | (v,w) :: r,(s,t) :: u=>
  let y:=match beq (land (lor v s) z) 0 with|true=>m|false=>land m v
  match beq y 0 with
  |true=>false
  |false=>let x:=match beq (land (lor w t) z) 0 with|true=>y|false=>land y w;match beq x 0 with | true=>false | false=>n7 z x r u
lemma r8 (p:Nat):∀(m:Nat) (r v:Y (Nat×Nat)),n7 (shiftLeft 1 p) m r v=lz p m r v
 | 0,[],_=>rfl
 | _ + 1,[],_=>rfl
 | 0,_ :: _,[]=>rfl
 | _ + 1,_ :: _,[]=>rfl
 | 0,(z,y) :: n,(x,w) :: q=>by
  conv_lhs=>unfold n7;dsimp only
  conv_rhs=>unfold lz
  have l:(match beq (land (lor z x) (shiftLeft 1 p)) 0 with|true=>(0:Nat)|false=>land 0 z)=0:=(by cases beq (land (lor z x) (shiftLeft 1 p)) 0;{exact Nat.zero_and z};{rfl});rw[l];rfl
 | m + 1,(z,y) :: n,(x,w) :: q=>by
  conv_lhs=>unfold n7;dsimp only
  have k:lz p (m+1) ((z,y)::n) ((x,w)::q)=let u:=if (z|||x).testBit p then (m+1)&&&z else m+1
   match u with
   | 0=>false
   | _=>
    let o:=if (y|||w).testBit p then u&&&y else u
    match o with | 0=>false | _=>lz p o n q:=rfl
  rw[k];dsimp only;rw[G4.ad.gB,G4.ad.gB];have l:(match !(lor z x).testBit p with|true=>m+1|false=>land (m+1) z)=(if (z|||x).testBit p then (m+1)&&&z else m+1):=(by cases (z|||x).testBit p<;>rfl);rw[l];generalize i:(if (z|||x).testBit p then (m+1)&&&z else m+1)=u
  cases u with
  |zero=>rfl
  |succ k1=>
   have s:beq (k1+1) 0=false:=dS.mpr λh=>by have:=fR.mp h;omega
   rw[s];dsimp only;have g:(match !(lor y w).testBit p with|true=>k1+1|false=>land (k1+1) y)=(if (y|||w).testBit p then (k1+1)&&&y else k1+1):=(by cases (y|||w).testBit p<;>rfl);rw[g];generalize j:(if (y|||w).testBit p then (k1+1)&&&y else k1+1)=o
   cases o with
   |zero=>rfl
   |succ k2=>
    have t:beq (k2+1) 0=false:=dS.mpr λh=>by have:=fR.mp h;omega
    rw[t];dsimp only;exact r8 p (k2+1) n q
def ZChFM:Y Nat:=[128,8388608,65536,16384,524288,4194304]
lemma vf:ZChFM=ZChF.map (shiftLeft 1):=rfl
def nn (u x b0 b1:Nat)(z:Bool)(m:Nat):Y (Nat×Nat)->Bool
 | []=>beq m 0
 | (v,w) :: s=>
  let y:=match beq (land v u) 0 with
   |false=>
    match beq (land b0 1) 0 with | true=>land m v | false=>land m (lor v x)
   |true=>
    match z with
    |false=>m
    |true=>
     match beq (land b0 1) 0 with | true=>m | false=>land m (lor v x)
  match beq y 0 with
  |true=>true
  |false=>
   let t:=match beq (land w u) 0 with
    |false=>
     match beq (land b1 1) 0 with | true=>land y w | false=>land y (lor w x)
    |true=>
     match z with
     |false=>y
     |true=>
      match beq (land b1 1) 0 with | true=>y | false=>land y (lor w x)
   match beq t 0 with | true=>true | false=>nn u x (shiftRight b0 1) (shiftRight b1 1) z t s
lemma sY (p z:Nat):∀(b0 b1 m:Nat) (t:Y (Nat×Nat)),nn (shiftLeft 1 p) z b0 b1 (!beq (land z (shiftLeft 1 p)) 0) m t=ag.s9 p m (hY z b0 b1 t)
 | _,_,m,[]=>by unfold nn hY ag.s9;apply eP.mpr;simp[Nat.beq_eq]
 | b0,b1,m,(s,w) :: e=>by
  have r:(!beq (land z (shiftLeft 1 p)) 0)=z.testBit p:=by rw[G4.ad.gB,fD]
  have y:∀(x v k:Nat),
   (match beq (land x (shiftLeft 1 p)) 0 with|false=>(match beq (land v 1) 0 with|true=>land k x|false=>land k (lor x z))|true=>(match (!beq (land z (shiftLeft 1 p)) 0) with|false=>k|true=>match beq (land v 1) 0 with|true=>k|false=>land k (lor x z)))=
   ag.nN k (if v.testBit 0 then x|||z else x) ((if v.testBit 0 then x|||z else x).testBit p):=by
   intro x v k;have o:beq (land v 1) 0= !v.testBit 0:=G4.ad.gB v 0;rw[r,G4.ad.gB,o];unfold ag.nN;cases l:x.testBit p<;>cases d:v.testBit 0<;>cases j:z.testBit p<;>simp[Nat.testBit_or,l,j]
  rw[kT];conv_lhs=>unfold nn;dsimp only
  conv_rhs=>unfold ag.s9;dsimp only
  rw[y s b0 m];generalize g:ag.nN m (if b0.testBit 0 then s|||z else s) ((if b0.testBit 0 then s|||z else s).testBit p)=m1
  cases n:beq m1 0
  . dsimp only;rw[y w b1 m1];generalize i:ag.nN m1 (if b1.testBit 0 then w|||z else w) ((if b1.testBit 0 then w|||z else w).testBit p)=m2;rw[sY p z (shiftRight b0 1) (shiftRight b1 1) m2 e]
    cases u:beq m2 0
    . have q:(m2==0)=false:=dx.mpr λh=>by rw[h] at u;cases u
      rw[q];rfl
    . rw[fR.mp u];rfl
  . rw[fR.mp n];have f:ag.nN 0 (if b1.testBit 0 then w|||z else w) ((if b1.testBit 0 then w|||z else w).testBit p)=0:=(by unfold ag.nN;split<;>simp);rw[f];rfl
def tQ (y z:Y (Nat×Nat)):Bool:=ZChFM.any λx=>n7 x ag.nT y z
lemma tZ {p:Nat}:∀(m:Nat) (y o z:Y (Nat×Nat)) (a:y.length=z.length) (y0:o.length=z.length),(∀j (hj:j<z.length),(∀k,(y[j]'(by omega)).1.testBit k=true->(z[j]'hj).1.testBit k=true)/\(∀k,(z[j]'hj).1.testBit k=true->((y[j]'(by omega)).1|||(o[j]'(by omega)).1).testBit k=true)/\(∀k,(y[j]'(by omega)).2.testBit k=true->(z[j]'hj).2.testBit k=true)/\(∀k,(z[j]'hj).2.testBit k=true->((y[j]'(by omega)).2|||(o[j]'(by omega)).2).testBit k=true))->m&&&ag.nT=m->m&&&ag.pM p z=0->lz p m y o=false:=by
 intro m y o z a y0 z0 y2 w
 induction z generalizing m y o with
 |nil=>
  cases y with
  |nil=>simp only[ag.pM] at w;rw[y2] at w;subst w;rfl
  |cons _ _=>simp at a
 |cons f fs ih=>
  cases y with
  |nil=>simp at a
  |cons c cs=>
   cases o with
   |nil=>simp at y0
   |cons r rs=>
    cases yp:m with
    |zero=>rfl
    |succ m'=>
     subst yp;rcases c with⟨ca,cb⟩;rcases r with⟨ra,rb⟩;simp only[lz];have h0:=z0 0 (eC _);simp only[d5] at h0;generalize s:(if (ca|||ra).testBit p then (m'+1)&&&ca else (m'+1))=m1
     cases m1 with
     |zero=>rfl
     |succ k1=>
      generalize u:(if (cb|||rb).testBit p then (k1+1)&&&cb else (k1+1))=h
      cases h with
      |zero=>rfl
      |succ k2=>
       let m1:=k1+1;let h:=k2+1;have t:∀q,m1.testBit q=true->(m'+1).testBit q=true:=(by intro q n;dsimp only[m1] at n;rw[<- s] at n;split at n;{exact (dh.mp (by rwa[eM] at n)).1};{exact n});have v:∀q,h.testBit q=true->m1.testBit q=true:=by intro q n;dsimp only[h] at n;rw[<- u] at n;split at n;{exact (dh.mp (by rwa[eM] at n)).1};{exact n}
       have b:h&&&ag.nT=h:=by
        apply CS;intro q n;have h1:=t q (v q n)
        have:=fZ (·.testBit q) y2;rw[eM,h1,fg] at this;exact this
       have zz:h&&&ag.pM p fs=0:=by
        apply dg;intro q;rw[eM,eg]
        cases l:h.testBit q with
        |false=>rfl
        |true=>have i:m1.testBit q=true:=v q l;have yb:(m'+1).testBit q=true:=t q i;have g:=fZ (·.testBit q) w;simp only[ag.pM,eM,eg,yb,fg] at g;have d:∀x,(ag.nN x f.1 (f.1.testBit p)).testBit q=x.testBit q:=(by intro x;unfold ag.nN;cases y1:f.1.testBit p;{rfl};{have zs:(ca|||ra).testBit p=true:=h0.2.1 p y1;have yy:ca.testBit q=true:=(by dsimp only[m1] at i;rw[<- s] at i;simp only[zs,fY,eM,e9] at i;exact i.2);simp only[fY,eM,h0.1 q yy,fe]});have e:∀x,(ag.nN x f.2 (f.2.testBit p)).testBit q=x.testBit q:=(by intro x;unfold ag.nN;cases y1:f.2.testBit p;{rfl};{have zs:(cb|||rb).testBit p=true:=h0.2.2.2 p y1;have ys:cb.testBit q=true:=(by dsimp only[h] at l;rw[<- u] at l;simp only[zs,fY,eM,e9] at l;exact l.2);simp only[fY,eM,h0.2.2.1 q ys,fe]});change (ag.nN (ag.nN (ag.pM p fs) f.1 (f.1.testBit p)) f.2 (f.2.testBit p)).testBit q=false at g;rw[e,d] at g;simpa using g
       exact ih h cs rs (by simp at a;omega) (by simp at y0;omega)
        (λj hj=>by simpa using z0 (j+1) (eF hj)) b zz
lemma vP {z y fin:Y (Nat×Nat)}(r:z.length=fin.length)(s:y.length=fin.length)(x:∀j (u:j<fin.length),(∀k,(z[j]'(by omega)).1.testBit k=true->(fin[j]'u).1.testBit k=true)/\(∀k,(fin[j]'u).1.testBit k=true->((z[j]'(by omega)).1|||(y[j]'(by omega)).1).testBit k=true)/\(∀k,(z[j]'(by omega)).2.testBit k=true->(fin[j]'u).2.testBit k=true)/\(∀k,(fin[j]'u).2.testBit k=true->((z[j]'(by omega)).2|||(y[j]'(by omega)).2).testBit k=true))(w:∀p∈ZChF,ag.pM p fin=0) : tQ z y=false:=by
 unfold tQ;rw[vf,List.any_eq_false];intro o t;obtain⟨p,q,rfl⟩:=fp.mp t;rw[r8];have v:=w p q
 rw[tZ ag.nT z y fin r s x
  (by apply dg;intro k;simp) (by rw[v];simp)]
 simp
def iu (b0 b1 j:Nat):Nat:=(if b0.testBit j then 1 else 0)+(if b1.testBit j then 2 else 0)
def ka:Y Nat->Y Nat->Bool
 | [],_=>true
 | _ :: _,[]=>false
 | a :: as,b :: z=>if a==b then ka as z else Nat.blt a b
lemma t4:∀xs ys:Y Nat,ka xs ys=true\/ka ys xs=true
 | [],_=>g3 rfl
 | _ :: _,[]=>g2 rfl
 | a :: as,b :: x=>by by_cases h:a=b;{subst h;simp only[ka,eA,fY];exact t4 as x};{have y:(a==b)=false:=dx.mpr h;have z:(b==a)=false:=dx.mpr (Ne.symm h);simp only[ka,y,z,dD,fX,fS];omega}
lemma t3:∀xs ys zs:Y Nat,ka xs ys=true->ka ys zs=true->ka xs zs=true
 | [],_,_,_,_=>rfl
 | _ :: _,[],_,h,_=>by cases h
 | _ :: _,_ :: _,[],_,h=>by cases h
 | a :: as,b :: q,c :: r,t,x=>by simp only[ka] at t x ⊢;by_cases u:a=b;{subst u;simp only[eA,fY] at t;by_cases z:a=c;{subst z;simp only[eA,fY] at x ⊢;exact t3 as q r t x};{have s:(a==c)=false:=dx.mpr z;simp only[s,dD,fX] at x ⊢;exact x}};{have y:(a==b)=false:=dx.mpr u;simp only[y,dD,fX,fS] at t;by_cases z:b=c;{subst z;simp only[y,dD,fX,fS];exact t};{have v:(b==c)=false:=dx.mpr z;simp only[v,dD,fX,fS] at x;have w:(a==c)=false:=dx.mpr (by omega);simp only[w,dD,fX,fS];omega}}
def jd (lo b0 b1:Nat):Nat->Nat->GX Nat
 | 0,z=>some z
 | k + 1,z=>
  let u:=shiftLeft 1 k
  match beq (land z u) 0 with
  |true=>jd lo b0 b1 k z
  |false=>
   let y:=shiftLeft 1 (Nat.add lo k);let v:=Nat.mul 2 y
   let w:=Nat.add (match beq (land b0 y) 0 with|true=>0|false=>1)
    (match beq (land b1 y) 0 with|true=>0|false=>2)
   let x:=Nat.add (match beq (land b0 v) 0 with|true=>0|false=>1)
    (match beq (land b1 v) 0 with|true=>0|false=>2)
   match Nat.blt x w with
   |true=>none
   |false=>
    match Nat.blt w x with | true=>jd lo b0 b1 k (Nat.xor z u) | false=>jd lo b0 b1 k z
lemma tf (z b0 b1 k y:Nat):jd z b0 b1 (k+1) y=if y.testBit k then let t:=iu b0 b1 (z+k);let u:=iu b0 b1 (z+k+1)
 if Nat.blt u t then none
 else if Nat.blt t u then jd z b0 b1 k (y^^^(1<<<k))
 else jd z b0 b1 k y
 else jd z b0 b1 k y:=by
 conv_lhs=>unfold jd;dsimp only
 have x:Nat.mul 2 (shiftLeft 1 (Nat.add z k))=shiftLeft 1 (z+k+1):=by change 2*(1<<<(z+k))=1<<<(z+k+1);rw[eo,eo,fK,fK,Nat.pow_succ,Nat.mul_comm]
 rw[x,G4.ad.gB,G4.ad.gB,
  G4.ad.gB,G4.ad.gB,G4.ad.gB]
 have v:Nat.add (match !b0.testBit (Nat.add z k) with|true=>0|false=>1)
  (match !b1.testBit (Nat.add z k) with|true=>0|false=>2)=iu b0 b1 (z+k):=by
  unfold iu;cases b0.testBit (z+k)<;>cases b1.testBit (z+k)<;>rfl
 have w:Nat.add (match !b0.testBit (z+k+1) with|true=>0|false=>1)
  (match !b1.testBit (z+k+1) with|true=>0|false=>2)=iu b0 b1 (z+k+1):=by
  unfold iu;cases b0.testBit (z+k+1)<;>cases b1.testBit (z+k+1)<;>rfl
 rw[v,w];cases y.testBit k;{rfl}
 . dsimp only;cases Nat.blt (iu b0 b1 (z+k+1)) (iu b0 b1 (z+k));{dsimp only;cases Nat.blt (iu b0 b1 (z+k)) (iu b0 b1 (z+k+1))<;>rfl};{rfl}
lemma wV {lo b0 b1:Nat}{xs:Y (Nat×CI)}:∀m y,(∀k<m,y.testBit k=true->ka (iu b0 b1 (lo+k)::xs.map λp=>iu p.2.b0 p.2.b1 (lo+k)) (iu b0 b1 (lo+k+1)::xs.map λp=>iu p.2.b0 p.2.b1 (lo+k+1))=true)->∃z,jd lo b0 b1 m y=some z/\(∀k<m,z.testBit k=true->ka (xs.map λp=>iu p.2.b0 p.2.b1 (lo+k)) (xs.map λp=>iu p.2.b0 p.2.b1 (lo+k+1))=true)/\(∀k,m≤k->z.testBit k=y.testBit k):=by
 intro m;induction m with
 |zero=>intro y _;exact⟨y,rfl,(λ_ h=>by cases h),(λ_ _=>rfl)⟩
 |succ m a=>
  intro y u;rw[tf];dsimp only
  cases o:y.testBit m with
  |false=>obtain⟨z,i,d,v⟩:=a y (λk q=>u k (e2 q));refine⟨z,i,λk q x=>?_,λk q=>v k (by omega)⟩;by_cases s:k<m;{exact d k s x};{have r:k=m:=(by omega);subst r;rw[v k (fN _),o] at x;cases x}
  |true=>
   have n:=u m (eu m) o;simp only[ka] at n;by_cases z0:iu b0 b1 (lo+m+1)< iu b0 b1 (lo+m);{exfalso;have t:(iu b0 b1 (lo+m)==iu b0 b1 (lo+m+1))=false:=dx.mpr (by omega);simp only[t,dD,fX,fS] at n;omega}
   . have c:Nat.blt (iu b0 b1 (lo+m+1)) (iu b0 b1 (lo+m))=false:=
      dS.mpr (λh'=>z0 (fS.mp h'))
     simp only[c,dD,fX]
     by_cases e:iu b0 b1 (lo+m)< iu b0 b1 (lo+m+1)
     . have g:Nat.blt (iu b0 b1 (lo+m)) (iu b0 b1 (lo+m+1))=true:=fS.mpr e;simp only[g,fY];let w:=y^^^(1<<<m)
       have j:∀k<m,w.testBit k=true->
        ka (iu b0 b1 (lo+k)::xs.map λp=>iu p.2.b0 p.2.b1 (lo+k))
         (iu b0 b1 (lo+k+1)::xs.map λp=>iu p.2.b0 p.2.b1 (lo+k+1))=true:=by
        intro k q b;have t:m≠k:=by omega
        have l:w.testBit k=y.testBit k:=(by simp only[w,eS,EB.te,decide_eq_false t,Bool.bne_false]);rw[l] at b;exact u k (e2 q) b
       obtain⟨z,i,d,v⟩:=a w j;refine⟨z,i,λk q x=>?_,λk q=>?_⟩;{by_cases s:k<m;{exact d k s x};{have r:k=m:=(by omega);subst r;rw[v k (fN _)] at x;simp only[w,eS,EB.te,decide_true,o,bne_self_eq_false] at x;cases x}};{rw[v k (by omega)];have t:m≠k:=(by omega);simp only[w,eS,EB.te,decide_eq_false t,Bool.bne_false]}
     . have f:Nat.blt (iu b0 b1 (lo+m)) (iu b0 b1 (lo+m+1))=false:=
        dS.mpr (λh'=>e (fS.mp h'))
       simp only[f,dD,fX];have zs:iu b0 b1 (lo+m)=iu b0 b1 (lo+m+1):=(by omega);simp only[zs,eA,fY] at n;obtain⟨z,i,d,v⟩:=a y (λk q=>u k (e2 q));refine⟨z,i,λk q x=>?_,λk q=>v k (by omega)⟩;by_cases s:k<m;{exact d k s x};{have r:k=m:=(by omega);subst r;exact n}
lemma AO {y z r:Nat}(h:((z|||r)&&&y)=y):(r&&&(y^^^(z&&&y)))=(y^^^(z&&&y)):=by apply dg;intro j;rw[eM,eS,eM];have x:=fZ (·.testBit j) h;rw[eM,f0] at x;cases v:y.testBit j<;>cases u:z.testBit j<;>cases w:r.testBit j<;>simp_all
def Ci (u:Bool)(t:aQ)(f:Bool)(i lo b:Nat)(cw:Y Nat)(j:Y (Nat×CI)->Y (Nat×Nat)->Bool):aL->Y (Nat×CI)->Y (Nat×Nat)->Nat->Nat->Nat->Nat->Nat->Nat->Bool
 | .empty,past,cur,cov,_,_,_,_,_=>
  match beq (land cov i) i with
  |false=>true
  |true=>
   match ZChFM.all (λa=>ag.sX a ag.nT cur) with | false=>true | true=>j past cur
 | .last v tL,past,cur,cov,cp1,cp2,tb0,tb1,eqm=>
  let g:=cw.getD v 0;let c:=Nat.xor i (land cov i);let z0:=ZChFM.map λa=>(a, !beq (land g a) 0);let h:=Nat.sub b 1
  jc c (λz=>
   match (match u with|false=>true|true=>yC t v z past) with
   |false=>true
   |true=>
    let r:=match f with
     |false=>true
     |true=>match z.bF with|false=>true|true=>AW (lor (land cp1 z.p1) (land cp2 z.p2))
    match r with
    |false=>true
    |true=>
     let k:=match f with
      |false=>true
      |true=>match z.bG with|false=>true|true=>zq (land tb0 z.b0) (land tb1 z.b1)
     match k with
     |false=>true
     |true=>
      match (match beq eqm 0 with|true=>some 0|false=>jd lo z.b0 z.b1 h eqm) with
      |none=>true
      |some _=>
       match z0.all (λpw=>nn pw.1 g z.b0 z.b1 pw.2 ag.nT cur) with
       |false=>true
       |true=>j ((v,z)::past) (hY g z.b0 z.b1 cur)) tL
 | .step v dom rA rP remOpt next,past,cur,cov,cp1,cp2,tb0,tb1,eqm=>
  let g:=cw.getD v 0;let e:=Nat.blt rP b;let h:=Nat.sub b 1
  dom.all λz=>
   match (match u with|false=>true|true=>yC t v z past) with
   |false=>true
   |true=>
    let w:=lor cov z.bg
    match beq (land (lor w rA) i) i with
    |false=>true
    |true=>
     let s:=match e with|false=>false|true=>Nat.blt rP (yD lo b w)
     match s with
     |true=>true
     |false=>
      let y:=match f with|false=>false|true=>z.bF;let m:=match y with|false=>cp1|true=>land cp1 z.p1;let n:=match y with|false=>cp2|true=>land cp2 z.p2
      match (match y with|false=>true|true=>AW (lor m n)) with
      |false=>true
      |true=>
       let x:=match f with|false=>false|true=>z.bG;let p:=match x with|false=>tb0|true=>land tb0 z.b0;let q:=match x with|false=>tb1|true=>land tb1 z.b1
       match (match x with|false=>true|true=>zq p q) with
       |false=>true
       |true=>
        match (match beq eqm 0 with|true=>some 0|false=>jd lo z.b0 z.b1 h eqm) with
        |none=>true
        |some d=>
         let o:=hY g z.b0 z.b1 cur;let l:=match remOpt with|none=>false|some rem=>tQ o rem
         match l with
         |true=>true
         |false=>
          Ci u t f i lo b cw j next ((v,z)::past) o w m n p q d
lemma nG {n R k:Nat}{z:Y CI}(x:z.length=n)(y:k<n):(z.map (gD R)).getD k []=gD R (z[k]'(x▸y)):=by rw[dj _ _ (by simp[x,y]),eh]
lemma rG {n R v:Nat}{y:Y CI}(x:y.length=n)(u:∀ci∈y,(gD R ci).length=R)(w:v<n):((y.map (gD R)).head?.getD []).length=R:=by
 cases z:y with
 |nil=>rw[z] at x;simp at x;omega
 |cons c0 t=>simp[u c0 (z▸dE)]
lemma rT {n u R v:Nat}{w:aQ}{l:Y CI}{x:CI}{y:Y (Nat×CI)}(p:l.length=n)(hM:∀k (hk:k<n),l[k]'(p▸hk)=hU n u w k (gD R (l[k]'(p▸hk))))(hR:∀ci∈l,(gD R ci).length=R)(f:ve w (l.map (gD R))=true)(g:v<n)(d:l[v]'(p▸g)=x)(t:∀q∈y,∃hv:q.1<n,l[q.1]'(p▸hv)=q.2):yC w v x y=true:=by
 unfold yC;cases w with
 |nil=>rfl
 |cons e es=>
  have j:∀{a b:Nat}{i o:CI},(a,b)∈e::es->(∃ha:a<n,l[a]'(p▸ha)=i)->(∃hb:b<n,l[b]'(p▸hb)=o)->(beq (o.b0&&&i.b0) o.b0&&beq (o.b1&&&i.b1) o.b1)=true:=by
   intro a b i o m ⟨han,hpa⟩ ⟨hbn,hpb⟩;have z:=e8.mp f (a,b) m;dsimp only at z;rw[nG p han,hpa,nG p hbn,hpb] at z;have z0:=hR i (hpa▸ek (p▸han));have c:=hR o (hpb▸ek (p▸hbn));have r:=hM a han;rw[hpa] at r;have s:=hM b hbn;rw[hpb] at s
   rw[e9,fR,fR,fZ CI.b0 s,fZ CI.b0 r,
    fZ CI.b1 s,fZ CI.b1 r,hU,hU]
   exact⟨Bd c z0 z 0,Bd c z0 z 1⟩
  apply e8.mpr;rintro⟨a,b⟩ m;dsimp only
  by_cases y1:a=v
  . subst y1;simp only[fF,fY]
    cases y2:fC b y with
    |none=>rfl
    | some o => exact j m ⟨g,d⟩ (t (b,o) (GS y2))
  . have y0:beq a v=false:=dS.mpr λh=>y1 (fR.mp h);simp only[y0,dD,fX]
    by_cases zz:b=v
    . subst zz;simp only[fF,fY]
      cases yb:fC a y with
      |none=>rfl
      | some i => exact j m (t (a,i) (GS yb)) ⟨g,d⟩
    . have zs:beq b v=false:=dS.mpr λh=>zz (fR.mp h);simp only[zs,dD,fX]
lemma rD {n u R B v cp1 cp2:Nat}{z:aQ}{m:Y CI}{x:CI}{t:Y (Nat×CI)}(h:m.length=n)(hM:∀k (y:k<n),m[k]'(h▸y)=hU n u z k (gD R (m[k]'(h▸y))))(hR:∀ci∈m,(gD R ci).length=R)(xp:Bx n u z (m.map (gD R))=true)(z0:v<n)(x1:m[v]'(h▸z0)=x)(zz:∀q∈t,∃hv:q.1<n,m[q.1]'(h▸hv)=q.2)(y2:∀j<B,(∀q∈((v,x)::t),(decide (0<bQ n u)&&q.2.bF)=true->q.2.p1.testBit j=true)->(if decide (0<bQ n u)&&x.bF then cp1&&&x.p1 else cp1).testBit j=true)(y1:∀j<B,(∀q∈((v,x)::t),(decide (0<bQ n u)&&q.2.bF)=true->q.2.p2.testBit j=true)->(if decide (0<bQ n u)&&x.bF then cp2&&&x.p2 else cp2).testBit j=true)(yy:∀j<R,(x.p1.testBit j=true\/x.p2.testBit j=true)->j<B) : (if decide (0<bQ n u)&&x.bF then AW ((cp1&&&x.p1)|||(cp2&&&x.p2)) else true)=true:=by
 have yz:=rG h hR z0;have mI:∀q∈((v,x)::t),∃k,∃y:k<n,m[k]'(h▸y)=q.2:=by intro q hq;rcases f7.mp hq with rfl|xs;{exact⟨v,z0,x1⟩};{obtain⟨y,w⟩:=zz q xs;exact⟨q.1,y,w⟩}
 by_cases s:(decide (0<bQ n u)&&x.bF)=true
 . simp only[s,fY];have x2:decide (0<bQ n u)=true:=(dh.mp s).1;have g:=e8.mp xp n (f1.mpr (eu n));simp only[eN,dU] at g;have x0:∀q∈((v,x)::t),(decide (0<bQ n u)&&q.2.bF)=true->∃k,∃y:k<n,m[k]'(h▸y)=q.2/\k∈Ck n u z (m.map (gD R)) n:=(by intro q zs yb;obtain⟨k,y,w⟩:=mI q zs;have ys:=hM k y;rw[w] at ys;have o:=(dh.mp yb).2;rw[fZ CI.bF ys,hU] at o;dsimp only at o;rw[e9,fV] at o;refine⟨k,y,w,?_⟩;simp only[Ck,eO,f1,e9];refine⟨y,?_,by simp[vv,x2]⟩;rw[rC,nG h y,w];simp[o.1,o.2]);have xy:(Ck n u z (m.map (gD R)) n).isEmpty=false:=(by obtain⟨k,_,_,y0⟩:=x0 (v,x) dE s;exact cR.mpr ⟨k,y0⟩);rcases g with a|⟨i,j,b,hi,hj⟩;{rw[xy] at a;cases a}
   . have xx:i.val<R:=dP i.isLt yz;have xv:j.val<R:=dP j.isLt yz
     have pI:∀r (hr:r<R),
      BC (Ck n u z (m.map (gD R)) n) (m.map (gD R)) r=true->
      ((cp1&&&x.p1)|||(cp2&&&x.p2)).testBit r=true:=by
      intro r hr hp;simp only[BC,ff,List.any_nil,fj,eN,e8] at hp;rw[f0,eN]
      have e:∀(f:CI->Nat) (p:Nat->Bool) (yp:∀k (y:k<n),f (hU n u z k (gD R (m[k]'(h▸y))))=kS p (gD R (m[k]'(h▸y))))
       (l:∀k∈Ck n u z (m.map (gD R)) n,p (((m.map (gD R)).getD k []).getD r 0)=true),
       ∀q∈((v,x)::t),(decide (0<bQ n u)&&q.2.bF)=true->(f q.2).testBit r=true:=by
       intro f p yp l q zs yb;obtain⟨k,y,w,y0⟩:=x0 q zs yb;have w1:=hR q.2 (w▸ek (h▸y));rw[<- w,fZ f (hM k y),yp k y,w,pF,fI (by omega)]
       have:=l k y0;rwa[nG h y,w] at this
      rcases hp with h1|h2;{have c:=e CI.p1 (·==1) (λ_ _=>rfl) h1;left;simpa[s] using y2 r (yy r hr (g3 (c (v,x) dE s))) c};{have d:=e CI.p2 (·==2) (λ_ _=>rfl) h2;right;simpa[s] using y1 r (yy r hr (g2 (d (v,x) dE s))) d}
     exact qL (eJ b) (pI i.val xx hi) (pI j.val xv hj)
 . simp[s]
lemma sS {n u R B v tb0 tb1:Nat}{w:aQ}{g:Y CI}{x:CI}{o:Y (Nat×CI)}(hL:g.length=n)(hM:∀k (t:k<n),g[k]'(hL▸t)=hU n u w k (gD R (g[k]'(hL▸t))))(hR:∀ci∈g,(gD R ci).length=R)(xp:Bj n u w (g.map (gD R))=true)(yp:v<n)(w2:g[v]'(hL▸yp)=x)(x0:∀q∈o,∃hv:q.1<n,g[q.1]'(hL▸hv)=q.2)(yy:∀j<B,(∀q∈((v,x)::o),(decide (0<bQ n u)&&q.2.bG)=true->q.2.b0.testBit j=true)->(if decide (0<bQ n u)&&x.bG then tb0&&&x.b0 else tb0).testBit j=true)(ys:∀j<B,(∀q∈((v,x)::o),(decide (0<bQ n u)&&q.2.bG)=true->q.2.b1.testBit j=true)->(if decide (0<bQ n u)&&x.bG then tb1&&&x.b1 else tb1).testBit j=true)(xx:∀j<R,(x.b0.testBit j=true\/x.b1.testBit j=true)->j<B) : (if decide (0<bQ n u)&&x.bG then zq (tb0&&&x.b0) (tb1&&&x.b1) else true)=true:=by
 have xy:=rG hL hR yp;have mI:∀q∈((v,x)::o),∃k,∃t:k<n,g[k]'(hL▸t)=q.2:=by intro q hq;rcases f7.mp hq with rfl|wb;{exact⟨v,yp,w2⟩};{obtain⟨t,s⟩:=x0 q wb;exact⟨q.1,t,s⟩}
 by_cases l:(decide (0<bQ n u)&&x.bG)=true
 . simp only[l,fY];have wa:decide (0<bQ n u)=true:=(dh.mp l).1;have d:=e8.mp xp n (f1.mpr (eu n));simp only[eN,dU] at d;have w1:∀q∈((v,x)::o),(decide (0<bQ n u)&&q.2.bG)=true->∃k,∃t:k<n,g[k]'(hL▸t)=q.2/\k∈z9 n u w (g.map (gD R)) n:=(by intro q yz x2;obtain⟨k,t,s⟩:=mI q yz;have xv:=hM k t;rw[s] at xv;have h:=(dh.mp x2).2;rw[fZ CI.bG xv,hU] at h;dsimp only at h;rw[e9,fV] at h;refine⟨k,t,s,?_⟩;simp only[z9,eO,f1,e9];refine⟨t,?_,by simp[vv,wa]⟩;rw[nG hL t,s];simp[h.1,h.2]);have wf:(z9 n u w (g.map (gD R)) n).isEmpty=false:=(by obtain⟨k,_,_,x1⟩:=w1 (v,x) dE l;exact cR.mpr ⟨k,x1⟩);rcases d with yb|⟨i,a,j,b,c,hi,hj⟩;{rw[wf] at yb;cases yb}
   . have y2:i.val<R:=dP i.isLt xy;have y1:j.val<R:=dP j.isLt xy
     have m:∀(e:Bool) r (hr:r<R),
      ze (z9 n u w (g.map (gD R)) n) (g.map (gD R)) r e=true->
      (if e then tb1&&&x.b1 else tb0&&&x.b0).testBit r=true:=by
      intro e r hr hp
      have zs:∀(f:CI->Nat) (p:Nat->Bool) (xs:∀k (t:k<n),f (hU n u w k (gD R (g[k]'(hL▸t))))=kS p (gD R (g[k]'(hL▸t))))
       (z0:∀k∈z9 n u w (g.map (gD R)) n,p (((g.map (gD R)).getD k []).getD r 0)=true),
       ∀q∈((v,x)::o),(decide (0<bQ n u)&&q.2.bG)=true->(f q.2).testBit r=true:=by
       intro f p xs z0 q yz x2;obtain⟨k,t,s,x1⟩:=w1 q yz x2;have wg:=hR q.2 (s▸ek (hL▸t));rw[<- s,fZ f (hM k t),xs k t,s,pF,fI (by omega)]
       have:=z0 k x1;rwa[nG hL t,s] at this
      cases e;{have y0:=zs CI.b0 (λx=>x.testBit 0) (λ_ _=>rfl) (e8.mp hp);simpa[l] using yy r (xx r hr (g3 (y0 (v,x) dE l))) y0};{have zz:=zs CI.b1 (λx=>x.testBit 1) (λ_ _=>rfl) (e8.mp hp);simpa[l] using ys r (xx r hr (g2 (zz (v,x) dE l))) zz}
     have y:=m false;have z:=m true;cases a<;>cases b;{exact xN (eJ (c.resolve_right (by decide))) (y i.val y2 hi) (y j.val y1 hj)};{exact sP (y i.val y2 hi) (z j.val y1 hj)};{exact sP (y j.val y1 hj) (z i.val y2 hi)};{exact wQ (eJ (c.resolve_right (by decide))) (z i.val y2 hi) (z j.val y1 hj)}
 . simp[l]
lemma Fy {m:aN}{n u R lo ex:Nat}{l:aQ}{mps:Y Nat}{fin:Y (Nat×CI)->Y (Nat×Nat)->Bool}{w:Y CI}{aP:Y (Nat×CI)}(hn:n=(bI m).length)(qs:0<R)(nr:lo+ex=R)(hL:w.length=n)(hP:aP.Perm (zI 0 w))(hM:∀v (hv:v<n),w[v]'(hL▸hv)=hU n u l v (gD R (w[v]'(hL▸hv))))(hR:∀ci∈w,(gD R ci).length=R)(s1:∀p∈aP,y6 lo ex p.2.bg≤mps.getD p.1 0)(rv:ve l (w.map (gD R))=true)(s0:D6 R (w.map (gD R))=true)(os:Bx n u l (w.map (gD R))=true)(pb:Bj n u l (w.map (gD R))=true)(sh:ag.jh (phys m (w.map (gD R)))=true) : ∀{past tail:Y (Nat×CI)} {ty:Y (Nat×Y CI)} {cur:Y (Nat×Nat)} {e ua vw vk vi y0:Nat}, past.reverse++tail=aP->fq (λp d=>p.1=d.1/\p.2∈d.2) tail ty->∀(zz:cur.length=R), (∀j (r:j<R) k,(cur[j]'(by omega)).1.testBit k=true<->∃p∈past,p.2.b0.testBit j=true/\((iG m).getD p.1 0).testBit k=true)->(∀j (r:j<R) k,(cur[j]'(by omega)).2.testBit k=true<->∃p∈past,p.2.b1.testBit j=true/\((iG m).getD p.1 0).testBit k=true)->
 (∀p∈past,∀j,p.2.bg.testBit j=true->e.testBit j=true)->
 (∀j<R,(∀p∈past,(decide (0<bQ n u)&&p.2.bF)=true->p.2.p1.testBit j=true)->ua.testBit j=true)->
 (∀j<R,(∀p∈past,(decide (0<bQ n u)&&p.2.bF)=true->p.2.p2.testBit j=true)->vw.testBit j=true)->
 (∀j<R,(∀p∈past,(decide (0<bQ n u)&&p.2.bG)=true->p.2.b0.testBit j=true)->vk.testBit j=true)->
 (∀j<R,(∀p∈past,(decide (0<bQ n u)&&p.2.bG)=true->p.2.b1.testBit j=true)->vi.testBit j=true)->
 (∀k<ex-1,y0.testBit k=true->
  ka (tail.map λp=>iu p.2.b0 p.2.b1 (lo+k))
   (tail.map λp=>iu p.2.b0 p.2.b1 (lo+k+1))=true)->
 Ci (!l.isEmpty) l (decide (0<bQ n u)) ((1<<<R)-1) lo ex (iG m) fin (gF (iG m) R mps ty).1 past cur e ua vw vk vi y0=true->
 ∃res:Y (Nat×CI),res.Perm (zI 0 w)/\fin res (vK (iG m) (w.map (gD R)))=true:=by
 have sb:∀p∈aP,∃hv:p.1<n,w[p.1]'(hL▸hv)=p.2:=(by intro ⟨k,c⟩ hm;obtain⟨j,r,hk,hc⟩:=Cp (hP.mem_iff.mp hm);have ne:k=j:=(by omega);subst ne;exact⟨hL▸r,hc⟩);have i:(w.map (gD R)).length=(bI m).length:=by simp[hL,hn]
 have np:((w.map (gD R)).head?.getD []).length=R:=by
  cases oa:w with
  |nil=>exfalso;have:=e8.mp s0 0 (f1.mpr qs);simp[oa] at this
  |cons c0 cs=>simp[hR c0 (oa▸dE)]
 have wa:(vK (iG m) (w.map (gD R))).length=R:=(by unfold vK;simp only[eU,e5];exact np);have zz:(w.map (gD R)).length=n:=(by simp[hL]);have ub:(iG m).length=n:=(by simp[iG,hn]);have tw:∀v (z:v<n),(w.map (gD R)).getD v []=gD R (w[v]'(hL▸z)):=λv z=>by rw[dj _ _ (by simp[hL,z]),eh]
 have x1:∀(ys:Bool) j (r:j<R) k,
  (if ys then ((vK (iG m) (w.map (gD R)))[j]'(by omega)).2 else ((vK (iG m) (w.map (gD R)))[j]'(by omega)).1).testBit k=true<->
  ∃p∈aP,(if ys then p.2.b1 else p.2.b0).testBit j=true/\((iG m).getD p.1 0).testBit k=true:=by
  intro ys j r k;have h1:∀(v:Nat) (z:v<n),(if ys then (w[v]'(hL▸z)).b1 else (w[v]'(hL▸z)).b0).testBit j=(if ys then (((w.map (gD R)).getD v []).getD j 0).testBit 1 else (((w.map (gD R)).getD v []).getD j 0).testBit 0):=by intro v z;have pl:=hM v z;rw[tw v z];cases ys;{simp only[dD,fX];rw[fZ CI.b0 pl,hU];dsimp only;rw[pF,fI (by rw[hR _ (ek (hL▸z))];exact r)]};{simp only[fY];rw[fZ CI.b1 pl,hU];dsimp only;rw[pF,fI (by rw[hR _ (ek (hL▸z))];exact r)]}
  cases ys<;>(
   simp only[fY,dD,fX,vK,eh,dJ];rw[E2];constructor
   . rintro⟨v,hv,nl,py⟩;have z:v<n:=ub▸hv;simp only[vl,ug,zz,z,true_and] at nl;have pr:(v,w[v]'(hL▸z))∈aP:=hP.mem_iff.mpr (by simpa using CQ (k:=0) v (hL▸z));refine⟨(v,w[v]'(hL▸z)),pr,?_,by rwa[dj _ _ hv]⟩
     have:=h1 v z;simp only[fY,dD,fX] at this;rwa[this]
   . rintro⟨⟨v,ci⟩,hm,o,py⟩;obtain⟨z,sa⟩:=sb (v,ci) hm;have hv:v<(iG m).length:=ub▸z;refine⟨v,hv,?_,by rwa[dj _ _ hv] at py⟩;simp only[vl,ug,zz,z,true_and]
     have:=h1 v z;simp only[fY,dD,fX,sa] at this;rwa[<- this])
 have vc:∀j (r:j<R) k,((vK (iG m) (w.map (gD R)))[j]'(by omega)).1.testBit k=true<->∃p∈aP,p.2.b0.testBit j=true/\((iG m).getD p.1 0).testBit k=true:=λj r k=>by simpa using x1 false j r k
 have vb:∀j (r:j<R) k,((vK (iG m) (w.map (gD R)))[j]'(by omega)).2.testBit k=true<->∃p∈aP,p.2.b1.testBit j=true/\((iG m).getD p.1 0).testBit k=true:=λj r k=>by simpa using x1 true j r k
 have xx:ZChF.all (λp=>ag.s9 p ag.nT (vK (iG m) (w.map (gD R))))=true:=(by have sl:=DZ i sh;unfold ag.E0 at sl;have t1:=(dh.mp sl).2;exact e8.mpr λp hp=>e8.mp t1 p (d8.mp (e8.mp zm p hp)));have vm:phys m (w.map (gD R))=vC ((vK (iG m) (w.map (gD R))).map v3):=(by unfold phys vK;dsimp only;congr 1;rw[fB];apply dz;intro j _;simp only[dB];have tm:∀v,(vl (w.map (gD R)) j).1.testBit v=true->v<(bI m).length:=(by intro v hv;dsimp only[vl] at hv;rw[ug] at hv;exact i▸hv.1);have tl:∀v,(vl (w.map (gD R)) j).2.testBit v=true->v<(bI m).length:=(by intro v hv;dsimp only[vl] at hv;rw[ug] at hv;exact i▸hv.1);rcases hdec:vl (w.map (gD R)) j with⟨a,b⟩;rw[hdec] at tm tl;dsimp only;rw[ES m a tm,ES m b tl]);have tb:∀p∈ZChF,ag.pM p (vK (iG m) (w.map (gD R)))=0:=by intro p hp;have t1:p∈ag.pV:=d8.mp (e8.mp zm p hp);rw[<- DX,<- DV,<- vm];exact ag.DT sh t1
 have vg:∀{ps:Y (Nat×CI)} {cr:Y (Nat×Nat)},ps.reverse=aP->∀(rs:cr.length=R),
  (∀j (r:j<R) k,(cr[j]'(by omega)).1.testBit k=true<->∃p∈ps,p.2.b0.testBit j=true/\((iG m).getD p.1 0).testBit k=true)->
  (∀j (r:j<R) k,(cr[j]'(by omega)).2.testBit k=true<->∃p∈ps,p.2.b1.testBit j=true/\((iG m).getD p.1 0).testBit k=true)->
  cr=vK (iG m) (w.map (gD R)):=λ{ps cr} hrv rs h1 h2=>by
  apply List.ext_getElem;. rw[rs,wa]
  . intro j nj nz;have y2:j<R:=by rw[<- rs];exact nj
    have s1:∀p,p∈ps<->p∈aP:=λp=>by rw[<- hrv,en]
    apply g0;{apply dg;intro k;apply eP.mpr;rw[h1 j y2 k,vc j y2 k];simp only[s1]};{apply dg;intro k;apply eP.mpr;rw[h2 j y2 k,vb j y2 k];simp only[s1]}
 intro past tail ty cur e ua vw vk vi y0 hS w2 zz oc ob st o2 o1 pe pc pu ok
 have yp:∀j<R,∃k ci,(k,ci)∈aP/\ci.bg.testBit j=true:=by
  intro j r;obtain⟨c,hc,nc⟩:=ed.mp (e8.mp s0 j (f1.mpr r));rw[fp] at hc;obtain⟨ci,sa,rfl⟩:=hc;obtain⟨k,hk,s2⟩:=dC sa;have ns:(gD R ci).length=R:=hR ci sa
  have n0:ci.bg=kS (. !=0) (gD R ci):=by have:=hM k (hL▸hk);rw[s2] at this;exact fZ CI.bg this
  exact⟨k,ci,hP.mem_iff.mpr (by simpa[s2] using CQ (k:=0) k hk),by rw[n0,pF,fI (by omega)];exact nc⟩
 induction w2 generalizing past cur e ua vw vk vi y0 with
 |nil=>have yy:past.reverse=aP:=(by simpa using hS);have p0:(e&&&((1<<<R)-1))=(1<<<R)-1:=(by apply BH;intro j r;obtain⟨k,ci,wj,o⟩:=yp j r;exact st (k,ci) (en.mp (yy.symm▸wj)) j o);have ts:=vg yy zz oc ob;have r1:ZChFM.all (λpm=>ag.sX pm ag.nT (vK (iG m) (w.map (gD R))))=true:=(by rw[vf,e8];intro pm rc;obtain⟨p,hp,rfl⟩:=fp.mp rc;rw[ag.uo];exact e8.mp xx p hp);simp only[gF,Ci] at ok;change (match beq (e&&&((1<<<R)-1)) ((1<<<R)-1) with|false=>true|true=>match ZChFM.all (λpm=>ag.sX pm ag.nT cur) with|false=>true|true=>fin past cur)=true at ok;rw[fR.mpr p0,ts,r1] at ok;exact⟨past,(List.reverse_perm past).symm.trans (yy▸hP),ok⟩
 | @cons p d xs ds hx w2 ih=>
  rcases p with⟨v,x⟩;rcases d with⟨vd,dd⟩;have nw:vd=v:=hx.1.symm;subst vd;have tg:(v,x)∈aP:=(by rw[<- hS];exact d9 _ dE);obtain⟨z,rb⟩:=sb (v,x) tg;have yz:∀q∈past,∃hv:q.1<n,w[q.1]'(hL▸hv)=q.2:=λq hq=>sb q (hS▸dk _ (en.mpr hq));have oe:yC l v x past=true:=rT hL hM hR rv z rb yz;have zs:∀q∈((v,x)::past),∀j,q.2.bg.testBit j=true->(e|||x.bg).testBit j=true:=(by intro q hq j pg;rw[f0,eN];rcases f7.mp hq with rfl|ux;{exact g2 pg};{exact g3 (st q ux j pg)});have xp:((v,x)::past).reverse++xs=aP:=by simp only[e3,dV,List.singleton_append];exact hS
  have vr:∃xv,(if y0==0 then some 0 else jd lo x.b0 x.b1 (ex-1) y0)=some xv/\
   (∀k<ex-1,xv.testBit k=true->
    ka (xs.map λp=>iu p.2.b0 p.2.b1 (lo+k))
     (xs.map λp=>iu p.2.b0 p.2.b1 (lo+k+1))=true):=by
   by_cases s3:y0=0;{subst s3;exact⟨0,by simp,λk _ h=>by simp at h⟩}
   . have px:(y0==0)=false:=dx.mpr s3
     obtain⟨xv,hs,hl,_⟩:=wV (lo:=lo) (b0:=x.b0) (b1:=x.b1) (xs:=xs) (ex-1) y0
      (λk hk ni=>by simpa using pu k hk ni)
     exact⟨xv,by simp[px,hs],hl⟩
  obtain⟨xv,va,vs⟩:=vr;have mI:∀q∈((v,x)::past),∃k,∃hk:k<n,w[k]'(hL▸hk)=q.2:=by intro q hq;have na:q∈aP:=(by rw[<- xp];exact dk _ (en.mpr hq));obtain⟨hk,s2⟩:=sb q na;exact⟨q.1,hk,s2⟩
  have s:∀{fl:CI->Bool} {fd:CI->Nat} {sg:Nat},
   (∀j<R,(∀q∈past,(decide (0<bQ n u)&&fl q.2)=true->(fd q.2).testBit j=true)->sg.testBit j=true)->
   ∀j<R,(∀q∈((v,x)::past),(decide (0<bQ n u)&&fl q.2)=true->(fd q.2).testBit j=true)->
   (if decide (0<bQ n u)&&fl x then sg&&&fd x else sg).testBit j=true:=by
   intro fl fd sg sz j r tx;by_cases rr:(decide (0<bQ n u)&&fl x)=true;{simp only[rr,fY,eM,e9];exact⟨sz j r (λq hq hc=>tx q (di _ hq) hc),tx (v,x) dE rr⟩};{simp only[rr,dD,fX];exact sz j r (λq hq hc=>tx q (di _ hq) hc)}
  have wr:=s (fl:=CI.bF) (fd:=CI.p1) o2;have wo:=s (fl:=CI.bF) (fd:=CI.p2) o1;have sp:=rD hL hM hR os z rb yz wr wo (λ_ hr _=>hr);have wf:=s (fl:=CI.bG) (fd:=CI.b0) pe;have wb:=s (fl:=CI.bG) (fd:=CI.b1) pc;have sm:=sS hL hM hR pb z rb yz wf wb (λ_ hr _=>hr);let y1:=hY ((iG m).getD v 0) x.b0 x.b1 cur;have yb:y1.length=R:=by simp[y1,pN,zz]
  have wv:∀{c:Nat} {f:CI->Nat} {j k:Nat},
   (c.testBit k=true<->∃q∈past,(f q.2).testBit j=true/\((iG m).getD q.1 0).testBit k=true)->
   ((if (f x).testBit j then c|||(iG m).getD v 0 else c).testBit k=true<->
    ∃q∈((v,x)::past),(f q.2).testBit j=true/\((iG m).getD q.1 0).testBit k=true):=by
   intro c f j k t0
   cases p3:(f x).testBit j
   . simp only[dD,fX,t0]
     exact⟨λ⟨q,hq,o,hw⟩=>⟨q,di _ hq,o,hw⟩,λ⟨q,hq,o,hw⟩=>
      (f7.mp hq).elim (λh0=>by subst h0;rw[p3] at o;cases o) (λux=>⟨q,ux,o,hw⟩)⟩
   . simp only[fY,f0,eN,t0]
     exact⟨λh=>h.elim (λ⟨q,hq,o,hw⟩=>⟨q,di _ hq,o,hw⟩) (λhw=>⟨(v,x),dE,p3,hw⟩),
      λ⟨q,hq,o,hw⟩=>(f7.mp hq).elim (λh0=>by subst h0;exact g2 hw) (λux=>g3 ⟨q,ux,o,hw⟩)⟩
  have v1:∀j (r:j<R) k,(y1[j]'(by omega)).1.testBit k=true<->∃q∈((v,x)::past),q.2.b0.testBit j=true/\((iG m).getD q.1 0).testBit k=true:=λj r k=>by simp only[y1];rw[pO _ _ _ _ j (by omega)];exact wv (f:=CI.b0) (oc j r k)
  have v0:∀j (r:j<R) k,(y1[j]'(by omega)).2.testBit k=true<->∃q∈((v,x)::past),q.2.b1.testBit j=true/\((iG m).getD q.1 0).testBit k=true:=λj r k=>by simp only[y1];rw[pO _ _ _ _ j (by omega)];exact wv (f:=CI.b1) (ob j r k)
  have vt:(match (!l.isEmpty) with|false=>true|true=>yC l v x past)=true:=by cases o:l.isEmpty<;>simp only[f9,f4,oe]
  have z0:(match beq y0 0 with|true=>some 0|false=>jd lo x.b0 x.b1 (Nat.sub ex 1) y0)=some xv:=by
   cases o:beq y0 0
   . have s0:(y0==0)=false:=dx.mpr λh=>by rw[h] at o;cases o
     simpa[s0] using va
   . have s3:=fR.mp o;simpa[s3] using va
  cases ds with
  |nil=>
   cases w2;have yy:((v,x)::past).reverse=aP:=by simpa using xp
   have p0:((e|||x.bg)&&&((1<<<R)-1))=(1<<<R)-1:=(by apply BH;intro j r;obtain⟨k,ci,wj,o⟩:=yp j r;exact zs (k,ci) (en.mp (yy.symm▸wj)) j o);have w1:=vg yy yb v1 v0;simp only[gF,Ci] at ok;have t:=qR R dd ok x hx.2 (AO p0);have wi:(match decide (0<bQ n u) with|false=>true|true=>match x.bF with|false=>true|true=>AW (lor (land ua x.p1) (land vw x.p2)))=true:=(by cases hu:decide (0<bQ n u)<;>cases ra:x.bF<;>first|rfl|simpa[hu,ra] using sp);have wg:(match decide (0<bQ n u) with|false=>true|true=>match x.bG with|false=>true|true=>zq (land vk x.b0) (land vi x.b1))=true:=by cases hu:decide (0<bQ n u)<;>cases r2:x.bG<;>first|rfl|simpa[hu,r2] using sm
   have uh:(ZChFM.map λpm=>(pm, !beq (land ((iG m).getD v 0) pm) 0)).all
    (λpw=>nn pw.1 ((iG m).getD v 0) x.b0 x.b1 pw.2 ag.nT cur)=true:=by
    rw[vf,e8];intro pw nb;obtain⟨pm,rc,rfl⟩:=fp.mp nb;obtain⟨p,hp,rfl⟩:=fp.mp rc;dsimp only;rw[sY,show hY ((iG m).getD v 0) x.b0 x.b1 cur=vK (iG m) (w.map (gD R)) from w1];exact e8.mp xx p hp
   rw[vt,wi,wg,z0,uh] at t;dsimp only at t;rw[show hY ((iG m).getD v 0) x.b0 x.b1 cur=vK (iG m) (w.map (gD R)) from w1] at t;exact⟨(v,x)::past,(List.reverse_perm _).symm.trans (yy▸hP),t⟩
  |cons d2 vh=>
   have un:(((e|||x.bg)|||(gF (iG m) R mps (d2::vh)).2.1)&&&((1<<<R)-1))=(1<<<R)-1:=by apply BH;intro j r;obtain⟨k,ci,wj,o⟩:=yp j r;rw[<- xp] at wj;rw[f0,eN];rcases eQ.mp wj with x0|g;{left;exact zs (k,ci) (en.mp x0) j o};{right;exact B5 w2 g j o}
   have ta:(Nat.blt (gF (iG m) R mps (d2::vh)).2.2 ex &&
    Nat.blt (gF (iG m) R mps (d2::vh)).2.2 (yD lo ex (e|||x.bg)))=false:=by
    rw[Bool.and_eq_false_iff];right;apply dS.mpr;intro rg;have on:=fS.mp rg
    have nd:=B4 (cw:=iG m) (R:=R) (lo:=lo) (ex:=ex) (mps:=mps)
     (λq hq=>s1 q (xp▸d9 _ hq)) w2 (e|||x.bg)
    have hz:yD lo ex (xs.foldl (λa p=>a|||p.2.bg) (e|||x.bg))=0:=by
     apply AJ;intro j r;have y2:lo+j<R:=by omega
     obtain⟨k,ci,wj,o⟩:=yp (lo+j) y2;rw[<- xp] at wj;rw[Ch,eN];rcases eQ.mp wj with x0|g;{left;exact zs (k,ci) (en.mp x0) (lo+j) o};{right;exact ed.mpr ⟨(k,ci),g,o⟩}
    rw[hz,fv] at nd;omega
   have x2:beq (land (lor (lor e x.bg) (gF (iG m) R mps (d2::vh)).2.1) ((1<<<R)-1)) ((1<<<R)-1)=true:=fR.mpr un;have xy:(match Nat.blt (gF (iG m) R mps (d2::vh)).2.2 ex with|false=>false|true=>Nat.blt (gF (iG m) R mps (d2::vh)).2.2 (yD lo ex (lor e x.bg)))=false:=(by cases h1:Nat.blt (gF (iG m) R mps (d2::vh)).2.2 ex<;>first|rfl|simpa[h1] using ta);have y:∀(a b:Bool) (u v:Nat),(match (match a with|false=>false|true=>b) with|false=>u|true=>land u v)=(if a&&b then u&&&v else u):=(by intro a b u v;cases a<;>cases b<;>rfl);have wi:(match (match decide (0<bQ n u) with|false=>false|true=>x.bF) with|false=>true|true=>AW (lor (if decide (0<bQ n u)&&x.bF then ua&&&x.p1 else ua) (if decide (0<bQ n u)&&x.bF then vw&&&x.p2 else vw)))=true:=(by cases hu:decide (0<bQ n u)<;>cases ra:x.bF<;>first|rfl|simpa[hu,ra] using sp);have wg:(match (match decide (0<bQ n u) with|false=>false|true=>x.bG) with|false=>true|true=>zq (if decide (0<bQ n u)&&x.bG then vk&&&x.b0 else vk) (if decide (0<bQ n u)&&x.bG then vi&&&x.b1 else vi))=true:=by cases hu:decide (0<bQ n u)<;>cases r2:x.bG<;>first|rfl|simpa[hu,r2] using sm
   cases vh with
   |nil=>
    rcases d2 with⟨vL,dL⟩
    have wl:(gF (iG m) R mps [(v,dd),(vL,dL)]).1=
     aL.step v dd (gF (iG m) R mps [(vL,dL)]).2.1 (gF (iG m) R mps [(vL,dL)]).2.2
      (if ble dd.length 2 then none else some (hY ((iG m).getD vL 0) (vX dL) (vW dL) (f2 R (0,0))))
      (gF (iG m) R mps [(vL,dL)]).1:=rfl
    rw[wl] at ok;unfold Ci at ok;have t:=e8.mp ok x hx.2;dsimp only at t;rw[y,y,y,y] at t;rw[vt,x2,xy,wi,wg,z0] at t;dsimp only at t
    cases sq:ble dd.length 2 with
    |true=>simp only[sq,fY] at t;exact ih xp yb v1 v0 zs wr wo wf wb vs t
    |false=>
     simp only[sq,dD,fX] at t
     cases w2 with
     |cons vu ph=>
      cases ph;rename_i pL;rcases pL with⟨op,xL⟩;have pa:vL=op:=vu.1.symm;subst pa
      have up:tQ y1 (hY ((iG m).getD vL 0) (vX dL) (vW dL) (f2 R (0,0)))=false:=by
       apply vP (fin:=vK (iG m) (w.map (gD R))) (by omega) (by simp[pN,wa]) _ tb;intro j r;have y2:j<R:=by omega
       have ws:∀{b:CI->Nat} {u:Nat} {a1 a2 c1:Nat},
        (∀k,a1.testBit k=true<->∃q∈((v,x)::past),(b q.2).testBit j=true/\((iG m).getD q.1 0).testBit k=true)->
        (∀k,a2.testBit k=true<->∃q∈aP,(b q.2).testBit j=true/\((iG m).getD q.1 0).testBit k=true)->
        ((b xL).testBit j=true->u.testBit j=true)->
        (∀k,a1.testBit k=true->a2.testBit k=true)/\
        (∀k,a2.testBit k=true->(a1|||(if u.testBit j then c1|||(iG m).getD vL 0 else c1)).testBit k=true):=by
        intro b u a1 a2 c1 h1 h2 hu
        refine⟨λk hk=>(h2 k).mpr (let ⟨q,hq,o,hw⟩:=(h1 k).mp hk;⟨q,xp▸dk _ (en.mpr hq),o,hw⟩),
         λk hk=>?_⟩
        rw[f0,eN];obtain⟨q,hq,o,hw⟩:=(h2 k).mp hk;rw[<- xp] at hq;rcases eQ.mp hq with x0|g;{left;exact (h1 k).mpr ⟨q,en.mp x0,o,hw⟩}
        . rcases f7.mp g with rfl|h';{right;rw[fI (hu o),f0,hw,Bool.or_true]};{cases h'}
       have h0:=ws (u:=vX dL) (v1 j y2) (vc j y2) (c1:=0) (λo=>by rw[vX,Ew,eN];exact g2 (ed.mpr ⟨xL,vu.2,o⟩))
       have h1:=ws (u:=vW dL) (v0 j y2) (vb j y2) (c1:=0) (λo=>by rw[vW,Ev,eN];exact g2 (ed.mpr ⟨xL,vu.2,o⟩))
       have ss:=pO ((iG m).getD vL 0) (vX dL) (vW dL) (f2 R (0,0)) j (by simp[y2]);simp only[d7] at ss;rw[ss];exact⟨h0.1,h0.2,h1.1,h1.2⟩
      rw[show hY ((iG m).getD v 0) x.b0 x.b1 cur=y1 from rfl,up] at t;exact ih xp yb v1 v0 zs wr wo wf wb vs t
   |cons d3 sd=>
    have wl:(gF (iG m) R mps ((v,dd)::d2::d3::sd)).1=
     aL.step v dd (gF (iG m) R mps (d2::d3::sd)).2.1 (gF (iG m) R mps (d2::d3::sd)).2.2
      none (gF (iG m) R mps (d2::d3::sd)).1:=rfl
    rw[wl] at ok;unfold Ci at ok;have t:=e8.mp ok x hx.2;dsimp only at t;rw[y,y,y,y] at t;rw[vt,x2,xy,wi,wg,z0] at t;dsimp only at t;exact ih xp yb v1 v0 zs wr wo wf wb vs t
def tT (u:Nat)(ex:Nat):Y (Nat×Nat×Nat×Y Nat)->GX (Y (Y CI))
 | []=>some []
 | (v,_,y,x) :: z=>
  match xt u v ex x y with
  | []=>none
  | c :: w=>
   match tT u ex z with | none=>none | some tl=>some ((c::w)::tl)
lemma FD {α:Type}{y:Y α}{z:Y (Y α)}(h:fq (·∈·) y z):z.any List.isEmpty=false:=by
 induction h with
 |nil=>rfl
 | @cons x d _ _ v _ w=>cases d with|nil=>cases v|cons _ _=>simpa using w
lemma rL {n u:Nat}{arcs:aQ}{tags:Y aI}{ex:Nat}:∀{w:Y (Nat×Nat)} {q:Y CI},(∀z∈w,z.2=hC n u arcs z.1)->fq (·∈·) q (zl n u arcs (tags++f2 ex aI.empty) w)->tT u ex (w.map λz=>let i:=tags.map (iA z.1);(z.1,z.2,z.2-gE i,i))=
 some (zl n u arcs (tags++f2 ex aI.empty) w)
 | [],[],_,_=>rfl
 | [],_ :: _,_,y=>by cases y
 | _ :: _,[],_,y=>by cases y
 | z :: j,b :: q,r,y=>by
  cases y with|cons hci hrest=>
  dsimp only at hci;have s:(tags++f2 ex aI.empty).map (iA z.1)=tags.map (iA z.1)++f2 ex 15:=(by rw[eY,List.map_replicate,v8]);have k:∀m∈tags.map (iA z.1),m<16:=λm f=>by obtain⟨t,_,rfl⟩:=fp.mp f;exact wH z.1 t
  have o:gE (tags.map (iA z.1))≤z.2:=by
   by_contra p
   have v:=gJ (!u.testBit z.1) ex (tags.map (iA z.1)) z.2 (Nat.lt_of_not_ge p);unfold Ba at hci;rw[s,v] at hci;cases hci
  have l:xt u z.1 ex (tags.map (iA z.1)) (z.2-gE (tags.map (iA z.1)))=Ba n u arcs z.1 (tags++f2 ex aI.empty) z.2:=(by unfold xt Ba;rw[G4.ad.gB,lD (!u.testBit z.1) ex _ z.2 k o,<- s]);simp only[f8,tT,zl,l]
  cases e:Ba n u arcs z.1 (tags++f2 ex aI.empty) z.2 with
  |nil=>rw[e] at hci;cases hci
  |cons c d=>have h:=rL (n:=n) (u:=u) (arcs:=arcs) (tags:=tags) (ex:=ex) (λx g=>r x (di _ g)) hrest;simp only[zl] at h;rw[h]
def D7 (x:Nat)(z:aQ)(y:Y (Y CI)):Y (Y CI):=match z with | []=>y | _=>GT x z y
lemma FB {n u R:Nat}{y:aQ}{z:Y CI}{t:Y (Y CI)}(x:z.length=n)(r:∀v (q:v<n),z[v]'(x▸q)=hU n u y v (gD R (z[v]'(x▸q))))(p:∀c∈z,(gD R c).length=R)(s:ve y (z.map (gD R))=true)(w:fq (·∈·) z t):fq (·∈·) z (D7 ((1<<<R)-1) y t):=by
 cases y with
 |nil=>exact w
 |cons _ _=>exact FA x r p s w
def Bh (n:Nat)(z:Y aF):Bool:=z.all λc=>(List.range n).any λv=>G4.ad.hD v c
def q3:Y (Nat×Nat)->Nat
 | []=>0
 | (a,b) :: t=>
  let r:=q3 t
  match beq a 0 with
  |true=>Nat.add 1 r
  |false=>
   match beq b 0 with
   |true=>Nat.add 1 r
   |false=>
    match beq (land a b) 0 with | true=>Nat.add 2 r | false=>Nat.add 1 r
lemma rM:∀bW,q3 bW=bW.length+bW.countP sQ
 | []=>rfl
 | (a,b) :: t=>by
  have z:∀x:Nat,beq x 0=(x==0):=λx=>eP.mpr (by simp[Nat.beq_eq]);have y:∀x:Nat,(x !=0)= !(x==0):=λx=>rfl;unfold q3;rw[ep,eI,rM t];change (match beq a 0 with|true=>1+_|false=>match beq b 0 with|true=>1+_|false=>match beq (a&&&b) 0 with|true=>2+_|false=>1+_)=_;unfold sQ;dsimp only;rw[z,z,z,y,y]
  cases (a==0)<;>cases (b==0)<;>cases (a&&&b==0) <;>
   simp only[f4,f9,fe,Bool.and_false,fY,fX,dD]<;>omega
def pi (v n:Nat)(u:Y (Nat×Nat)):Bool:=
 let x:=Nat.add v n;let y:=q3 u
 match Nat.blt x y with
 |true=>false
 |false=>
  let w:=shiftLeft 1 n;let t:=hQ w u;let z:=kO w t u [];let s:=Nat.add y z.length
  match Nat.blt x s with
  |true=>false
  |false=>
   match Nat.blt x (Nat.add s 4) with | true=>vV n w t (Nat.sub x y) 4 z | false=>true
lemma xd {N:Nat}{D:au N}{S:D.aA}{m:Y aF}(K:aD S)(R:aJ K m)(p:S.bU≤6):pi 6 (bI K.bq).length (kq (j6 K (R.first++R.bR)))=true:=by
 let x:=kq (j6 K (R.first++R.bR));let n:=(bI K.bq).length;let v:=1<<<n;let o:=hQ v x;let z:=kO v o x [];obtain⟨U,_,t,y,u,w⟩:=m4 K R p;have s:z.length≤U.card:=(by rw[<- cU t];exact Finset.card_le_card y);change x.length+x.countP sQ+U.card≤6+n at u;unfold pi;dsimp only;rw[show Nat.add 6 n=6+n from rfl,rM];have q:Nat.blt (6+n) (x.length+x.countP sQ)=false:=dS.mpr (λh=>by have:=fS.mp h;omega)
 rw[q];dsimp only;rw[show shiftLeft 1 n=v from rfl];have r:Nat.blt (6+n) (Nat.add (x.length+x.countP sQ) z.length)=false:=dS.mpr (λh=>by have l:6+n<(x.length+x.countP sQ)+z.length:=fS.mp h;omega)
 rw[r];dsimp only;cases Nat.blt (6+n) (Nat.add (Nat.add (x.length+x.countP sQ) z.length) 4);{rfl};{exact nD n o U (Nat.sub (6+n) (x.length+x.countP sQ)) (by change _≤6+n-_;omega) w 4 z t y}
def jJ (z b0 b1:Nat):Y (Nat×Nat)->Y (Nat×Nat)
 | []=>[]
 | (a,b) :: t=>
  (match beq (land b0 1) 0 with|true=>a|false=>lor a z,
   match beq (land b1 1) 0 with|true=>b|false=>lor b z) ::
  jJ z (shiftRight b0 1) (shiftRight b1 1) t
lemma pK (z b0 b1 a b:Nat)(t:Y (Nat×Nat)):jJ z b0 b1 ((a,b)::t)=(if b0.testBit 0 then a|||z else a,if b1.testBit 0 then b|||z else b)::jJ z (b0>>>1) (b1>>>1) t:=by
 conv_lhs=>unfold jJ
 rw[show (1:Nat)=shiftLeft 1 0 from rfl,G4.ad.gB,G4.ad.gB];cases b0.testBit 0<;>cases b1.testBit 0<;>rfl
lemma oy (y b0 b1:Nat)(z:Y (Nat×Nat)):(jJ y b0 b1 z).length=z.length:=by
 induction z generalizing b0 b1 with
 |nil=>rfl
 |cons h t x=>simp[jJ,x]
lemma v7 (x b0 b1:Nat)(z:Y (Nat×Nat))(j:Nat)(y:j<z.length):(jJ x b0 b1 z)[j]'(by rw[oy];exact y)=(if b0.testBit j then (z[j]'y).1|||x else (z[j]'y).1,if b1.testBit j then (z[j]'y).2|||x else (z[j]'y).2):=by
 induction z generalizing b0 b1 j with
 |nil=>cases y
 |cons h t w=>
  rcases h with⟨a,b⟩
  cases j with
  |zero=>simp only[pK,d5]
  |succ j=>simp only[pK,List.getElem_cons_succ];rw[w (b0>>>1) (b1>>>1) j (d0 y)];simp only[cZ,ft 1 j]
def uw (R:Nat)(z:Y (Nat×CI)):Y (Nat×Nat):=z.foldl (λy p=>jJ (shiftLeft 1 p.1) p.2.b0 p.2.b1 y) (f2 R (0,0))
lemma iD (y:Y (Nat×CI))(z:Y (Nat×Nat)):(y.foldl (λx p=>jJ (shiftLeft 1 p.1) p.2.b0 p.2.b1 x) z).length=z.length:=by
 induction y generalizing z with
 |nil=>rfl
 |cons p t w=>simp only[eR,w,oy]
lemma tr (x:Y (Nat×CI))(y:Y (Nat×Nat))(j v:Nat)(u:j<y.length):((x.foldl (λq p=>jJ (shiftLeft 1 p.1) p.2.b0 p.2.b1 q) y)[j]'(by rw[iD];exact u)).1.testBit v=((y[j]'u).1.testBit v||x.any λp=>p.1==v&&p.2.b0.testBit j):=by
 induction x generalizing y with
 |nil=>simp
 |cons p t o=>
  simp only[eR,ff];rw[o (jJ (shiftLeft 1 p.1) p.2.b0 p.2.b1 y) (by rw[oy];exact u)];rw[v7 _ _ _ _ _ u];dsimp only;cases n:p.2.b0.testBit j;{simp}
  . by_cases s:p.1=v;{subst s;rw[fI rfl,f0,show ∀z,(shiftLeft 1 p.1).testBit z=decide (p.1=z) from EB.te p.1];simp};{have r:(p.1==v)=false:=dx.mpr s;have w:decide (p.1=v)=false:=decide_eq_false s;rw[fI rfl,f0,show ∀z,(shiftLeft 1 p.1).testBit z=decide (p.1=z) from EB.te p.1];simp[r,w]}
lemma tq (x:Y (Nat×CI))(y:Y (Nat×Nat))(j v:Nat)(u:j<y.length):((x.foldl (λq p=>jJ (shiftLeft 1 p.1) p.2.b0 p.2.b1 q) y)[j]'(by rw[iD];exact u)).2.testBit v=((y[j]'u).2.testBit v||x.any λp=>p.1==v&&p.2.b1.testBit j):=by
 induction x generalizing y with
 |nil=>simp
 |cons p t o=>
  simp only[eR,ff];rw[o (jJ (shiftLeft 1 p.1) p.2.b0 p.2.b1 y) (by rw[oy];exact u)];rw[v7 _ _ _ _ _ u];dsimp only;cases n:p.2.b1.testBit j;{simp}
  . by_cases s:p.1=v;{subst s;rw[fI rfl,f0,show ∀z,(shiftLeft 1 p.1).testBit z=decide (p.1=z) from EB.te p.1];simp};{have r:(p.1==v)=false:=dx.mpr s;have w:decide (p.1=v)=false:=decide_eq_false s;rw[fI rfl,f0,show ∀z,(shiftLeft 1 p.1).testBit z=decide (p.1=z) from EB.te p.1];simp[r,w]}
lemma AP {n u R:Nat}{y1:aQ}{z:Y CI}{x:Y (Nat×CI)}{z0:Y (Y Nat)}(hn:0<n)(l:z.length=n)(y0:z.map (gD R)=z0)(r:x.Perm (zI 0 z))(hM:∀v (hv:v<n),z[v]'(l▸hv)=hU n u y1 v (gD R (z[v]'(l▸hv))))(hR:∀b∈z,(gD R b).length=R):uw R x=kq z0:=by
 subst y0;have e:(z.map (gD R)).length=n:=by simp[l]
 have yb:((z.map (gD R)).head?.getD []).length=R:=by
  cases hc:z with
  |nil=>rw[hc] at l;simp at l;omega
  |cons c0 cs=>simp[hR c0 (hc▸dE)]
 apply List.ext_getElem;{simp only[uw,iD,de,kq,eU,e5,yb]}
 . intro j a yp;have o:j<R:=(by rw[uw,iD,de] at a;exact a);simp only[kq,eh,dJ];apply g0
   . apply dg;intro v;have c:=tr x (f2 R (0,0)) j v (by simp[o]);simp only[d7,eg,fc] at c;rw[show (uw R x)[j]'a=(x.foldl (λrs p=>jJ (shiftLeft 1 p.1) p.2.b0 p.2.b1 rs) (f2 R (0,0)))[j]'(by rw[iD];simp[o]) from rfl,c];apply eP.mpr;simp only[vl,ug,e,ed,e9,fT];constructor
     . rintro⟨⟨k,b⟩,hm,zs,g⟩;subst zs;obtain⟨i,m,y2,zz⟩:=Cp (r.mem_iff.mp hm);have f:k=i:=(by omega);have w:k<n:=l▸(f▸m);refine⟨w,?_⟩;have s:z[k]'(l▸w)=b:=(by simpa[f] using zz);have q:=hM k w;rw[s] at q;have y:(gD R b).length=R:=hR b (s▸ek (l▸w));rw[fZ CI.b0 q,hU] at g;dsimp only at g;rw[pF,fI (by rw[y];exact o)] at g;have t:(z.map (gD R)).getD k []=gD R b:=(by rw[dj _ _ (by simp[l,w]),eh,s]);rw[t];exact g
     . rintro⟨h,g⟩;have m:v<z.length:=l▸h;have hm:(v,z[v]'m)∈x:=r.mem_iff.mpr (by simpa using CQ (k:=0) v m);refine⟨(v,z[v]'m),hm,rfl,?_⟩;have q:=hM v h;have y:(gD R (z[v]'m)).length=R:=hR _ (ek m);rw[fZ CI.b0 q,hU];dsimp only;rw[pF,fI (by rw[y];exact o)];have t:(z.map (gD R)).getD v []=gD R (z[v]'m):=(by rw[dj _ _ (by simp[l,h]),eh]);rwa[t] at g
   . apply dg;intro v;have d:=tq x (f2 R (0,0)) j v (by simp[o]);simp only[d7,eg,fc] at d;rw[show (uw R x)[j]'a=(x.foldl (λrs p=>jJ (shiftLeft 1 p.1) p.2.b0 p.2.b1 rs) (f2 R (0,0)))[j]'(by rw[iD];simp[o]) from rfl,d];apply eP.mpr;simp only[vl,ug,e,ed,e9,fT];constructor
     . rintro⟨⟨k,b⟩,hm,zs,g⟩;subst zs;obtain⟨i,m,y2,zz⟩:=Cp (r.mem_iff.mp hm);have f:k=i:=(by omega);have w:k<n:=l▸(f▸m);refine⟨w,?_⟩;have s:z[k]'(l▸w)=b:=(by simpa[f] using zz);have q:=hM k w;rw[s] at q;have y:(gD R b).length=R:=hR b (s▸ek (l▸w));rw[fZ CI.b1 q,hU] at g;dsimp only at g;rw[pF,fI (by rw[y];exact o)] at g;have t:(z.map (gD R)).getD k []=gD R b:=(by rw[dj _ _ (by simp[l,w]),eh,s]);rw[t];exact g
     . rintro⟨h,g⟩;have m:v<z.length:=l▸h;have hm:(v,z[v]'m)∈x:=r.mem_iff.mpr (by simpa using CQ (k:=0) v m);refine⟨(v,z[v]'m),hm,rfl,?_⟩;have q:=hM v h;have y:(gD R (z[v]'m)).length=R:=hR _ (ek m);rw[fZ CI.b1 q,hU];dsimp only;rw[pF,fI (by rw[y];exact o)];have t:(z.map (gD R)).getD v []=gD R (z[v]'m):=(by rw[dj _ _ (by simp[l,h]),eh]);rwa[t] at g
def yT (m:aN)(u:Nat)(y:aQ)(n R:Nat)(z:Y (Nat×CI))(v:Y (Nat×Nat)):Bool:=
 match ag.tN v with
 |false=>true
 |true=>
  let w:=uw R z
  match pi 6 n w with
  |false=>true
  |true=>
   let x:=Db n R z
   match Bw n u y x with
   |false=>true
   |true=>
    match Bi n u y x with
    |false=>true
    |true=>
     match zQ (phys m x) with | true=>true | false=>pU.any (λe=>e.vU m w)
def At (m:aN)(u:Nat)(z:aQ)(n o:Nat)(j s:Bool)(k:Y Nat)(v:Y (Nat×Nat×Nat×Y Nat))(x:Nat):Bool:=
 let R:=o+x;let y:=(1<<<R)-1
 match tT u x v with
 |none=>true
 |some p=>
  let l:=D7 y z p
  if l.any List.isEmpty then true
  else let w:=D2 (zI 0 l);let r:=v.map λt=>if Nat.blt x t.2.2.1 then x else t.2.2.1
   match gF k R r w with
   | (g,i,h)=>
    if (i&&&y) !=y then true
    else if Nat.blt h x then true
    else let q:=if ble 2 x then (1<<<(x-1))-1 else 0
     Ci s z j y o x k (yT m u z n R)
      g [] (f2 R (0,0)) 0 y y y y q
def tH (z:CI)(y:Nat):Prop:=∀j,(z.p1.testBit j=true\/z.p2.testBit j=true\/z.b0.testBit j=true\/z.b1.testBit j=true)->j<y
lemma qg (y:Bool)(x:Nat):∀z,kI y x z 0=kI y 0 z 0
 | []=>rfl
 | m :: z=>by unfold kI;rw[qg y x z]
lemma qf (br:Bool):∀(s:Y Nat) (i:CI),i∈kI br 0 s 0->tH i s.length
 | [],i,y,j,t=>by simp only[kI,rk,dG] at y;subst y;rcases t with h|h|h|h<;>simp at h
 | m :: s,i,y,j,t=>by
  have p:∀(x k:Nat),(Nat.add x x).testBit (k+1)=x.testBit k:=λx k=>by rw[show Nat.add x x=2*x by change x+x=2*x;omega,ew,Nat.mul_div_right _ (by decide)]
  have r:∀(x k:Nat),(Nat.succ (Nat.add x x)).testBit (k+1)=x.testBit k:=λx k=>by rw[show Nat.succ (Nat.add x x)=2*x+1 by change x+x+1=2*x+1;omega,ew];congr 1;omega
  have v:∀{f:Y CI->Y CI->Y CI} {zs g:Y CI},
   (∀z∈zs,tH z s.length)->(∀z∈g,tH z (s.length+1))->
   (f=D4\/f=BX\/f=BB\/f=BA)->∀z∈f zs g,tH z (s.length+1):=by
   intro f zs g d c hf
   have y:∀{w:CI}{z:CI},tH w s.length->(∀k,z.p1.testBit (k+1)=w.p1.testBit k)->(∀k,z.p2.testBit (k+1)=w.p2.testBit k)->(∀k,z.b0.testBit (k+1)=w.b0.testBit k)->(∀k,z.b1.testBit (k+1)=w.b1.testBit k)->tH z (s.length+1):=λe zz z0 y1 y0 k hk=>by
    cases k with
    |zero=>omega
    |succ k'=>rw[zz,z0,y1,y0] at hk;exact eF (e k' hk)
   induction zs with
   |nil=>rcases hf with rfl|rfl|rfl|rfl<;>exact c
   |cons w ws o=>
    intro z hz;have n:=λu hu=>d u (di _ hu);have e:=d w dE
    rcases hf with rfl|rfl|rfl|rfl <;>
     rcases f7.mp hz with rfl|l
    . exact y e (p _) (p _) (p _) (p _)
    . exact o n z l
    . exact y e (r _) (p _) (r _) (p _)
    . exact o n z l
    . exact y e (p _) (r _) (p _) (r _)
    . exact o n z l
    . exact y e (p _) (p _) (r _) (r _)
    . exact o n z l
  have o:=qf br s;have q:∀z∈([]:Y CI),tH z (s.length+1):=λ_ h=>by cases h
  unfold kI at y;dsimp only at y;cases h0:beq (land m 1) 0<;>rw[h0] at y;{exact v o q (g3 rfl) i y j t}
  . cases yb:beq (land m 14) 0<;>rw[yb] at y;{let a3:=match beq (land m 8) 0 with|true=>[]|false=>BA (kI br 0 s 0) [];have b:∀z∈a3,tH z (s.length+1):=(by dsimp only[a3];cases beq (land m 8) 0;{exact v o q (g2 (g2 (g2 rfl)))};{exact q});let a2:=match beq (land m 4) 0 with|true=>a3|false=>BB (kI br 0 s 0) a3;have a:∀z∈a2,tH z (s.length+1):=(by dsimp only[a2];cases beq (land m 4) 0;{exact v o b (g2 (g2 (g3 rfl)))};{exact b});cases y2:beq (land m 2) 0<;>rw[y2] at y;{exact v o a (g2 (g3 rfl)) i y j t};{exact a i y j t}};{cases y}
def l5 (r:Bool)(p:aQ)(j:Bool):Y (Nat×Y CI)->Y (Nat×CI)->Nat->Nat->Nat->Nat->Bool
 | [],_,_,_,_,_=>false
 | (v,i) :: m,x,k,l,n,o=>
  i.all λq=>
   match (match r with|false=>true|true=>yC p v q x) with
   |false=>true
   |true=>
    let z:=j&&q.bF;let s:=match z with|false=>k|true=>land k q.p1;let t:=match z with|false=>l|true=>land l q.p2
    match (match z with|false=>true|true=>AW (lor s t)) with
    |false=>true
    |true=>let y:=j&&q.bG;let u:=match y with|false=>n|true=>land n q.b0;let w:=match y with|false=>o|true=>land o q.b1;match (match y with|false=>true|true=>zq u w) with | false=>true | true=>l5 r p j m ((v,q)::x) s t u w
def l6 (u:Nat)(w:aQ)(r:Nat)(s x:Bool)(v:Y (Nat×Nat×Nat×Y Nat)):Bool:=
 let z:=v.filterMap λt=>
  match beq t.2.2.1 0 with | false=>none | true=>some (t.1,xt u t.1 0 t.2.2.2 0)
 match z.any (λp=>p.2.isEmpty) with | true=>true | false=>let y:=Nat.sub (shiftLeft 1 r) 1;l5 x w s z [] y y y y
lemma qy {n u R lo:Nat}{r:aQ}{s:Y CI}(e:s.length=n)(hM:∀v (f:v<n),s[v]'(e▸f)=hU n u r v (gD R (s[v]'(e▸f))))(hR:∀ci∈s,(gD R ci).length=R)(xp:ve r (s.map (gD R))=true)(wj:Bx n u r (s.map (gD R))=true)(wi:Bj n u r (s.map (gD R))=true):∀(o:Y (Nat×Y CI)) (t:Y (Nat×CI)) (g i k l:Nat),(∀p∈o,∃f:p.1<n,s[p.1]'(e▸f)∈p.2/\tH (s[p.1]'(e▸f)) lo)->(∀q∈t,∃f:q.1<n,s[q.1]'(e▸f)=q.2)->(∀j<lo,(∀q∈t,(decide (0<bQ n u)&&q.2.bF)=true->q.2.p1.testBit j=true)->g.testBit j=true)->(∀j<lo,(∀q∈t,(decide (0<bQ n u)&&q.2.bF)=true->q.2.p2.testBit j=true)->i.testBit j=true)->(∀j<lo,(∀q∈t,(decide (0<bQ n u)&&q.2.bG)=true->q.2.b0.testBit j=true)->k.testBit j=true)->(∀j<lo,(∀q∈t,(decide (0<bQ n u)&&q.2.bG)=true->q.2.b1.testBit j=true)->l.testBit j=true)->l5 (!r.isEmpty) r (decide (0<bQ n u)) o t g i k l=true->False:=by
 have yp:∀(b:Bool) (y z:Nat),
  (match b with|false=>y|true=>land y z)=(if b then y&&&z else y):=λb y z=>by cases b<;>rfl
 intro o
 induction o with
 |nil=>intro _ _ _ _ _ _ _ _ _ _ _ h;cases h
 |cons sd xv ih=>
  rcases sd with⟨v,wo⟩;intro t g i k l w1 m wf wb xy xx ok;obtain⟨a,y2,c⟩:=w1 (v,wo) dE;let x:=s[v]'(e▸a);have yz:∀p∈xv,∃f:p.1<n,s[p.1]'(e▸f)∈p.2/\tH (s[p.1]'(e▸f)) lo:=λp hp=>w1 p (di _ hp);have yb:∀q∈((v,x)::t),∃f:q.1<n,s[q.1]'(e▸f)=q.2:=(by intro q hq;rcases f7.mp hq with rfl|wl;exact⟨a,rfl⟩;exact m q wl);have wg:=rT e hM hR xp a rfl m;have xs:(match (!r.isEmpty) with|false=>true|true=>yC r v x t)=true:=by cases r.isEmpty;{exact wg};{rfl}
  have w:∀{fl:CI->Bool} {fd:CI->Nat} {ys:Nat},
   (∀j<lo,(∀q∈t,(decide (0<bQ n u)&&fl q.2)=true->(fd q.2).testBit j=true)->ys.testBit j=true)->
   ∀j<lo,(∀q∈((v,x)::t),(decide (0<bQ n u)&&fl q.2)=true->(fd q.2).testBit j=true)->
   (if decide (0<bQ n u)&&fl x then ys&&&fd x else ys).testBit j=true:=by
   intro fl fd ys yy j hj y1;by_cases x2:(decide (0<bQ n u)&&fl x)=true;{simp only[x2,fY,eM,e9];exact⟨yy j hj (λq hq hc=>y1 q (di _ hq) hc),y1 (v,x) dE x2⟩};{simp only[x2,dD,fX];exact yy j hj (λq hq hc=>y1 q (di _ hq) hc)}
  have y0:=w (fl:=CI.bF) (fd:=CI.p1) wf;have zz:=w (fl:=CI.bF) (fd:=CI.p2) wb;have zs:=w (fl:=CI.bG) (fd:=CI.b0) xy;have z0:=w (fl:=CI.bG) (fd:=CI.b1) xx
  have x1:=rD e hM hR wj a rfl m y0 zz
   (λj _ h=>c j (h.elim g3 (λh2=>g2 (g3 h2))))
  have x0:=sS e hM hR wi a rfl m zs z0
   (λj _ h=>c j (h.elim (λh0=>g2 (g2 (g3 h0))) (λh1=>g2 (g2 (g2 h1)))))
  have wa:(match decide (0<bQ n u)&&x.bF with
   |false=>true
   |true=>AW (lor (match decide (0<bQ n u)&&x.bF with|false=>g|true=>land g x.p1)
    (match decide (0<bQ n u)&&x.bF with|false=>i|true=>land i x.p2)))=true:=by
   cases hc:decide (0<bQ n u)&&x.bF;{rfl};{dsimp only[x] at hc;simpa[hc] using x1}
  have w2:(match decide (0<bQ n u)&&x.bG with
   |false=>true
   |true=>zq (match decide (0<bQ n u)&&x.bG with|false=>k|true=>land k x.b0)
    (match decide (0<bQ n u)&&x.bG with|false=>l|true=>land l x.b1))=true:=by
   cases hs:decide (0<bQ n u)&&x.bG;{rfl};{dsimp only[x] at hs;simpa[hs] using x0}
  unfold l5 at ok;have d:=e8.mp ok x y2;dsimp only at d;rw[xs,wa,w2] at d;dsimp only at d;rw[yp _ g x.p1,yp _ i x.p2,yp _ k x.b0,yp _ l x.b1] at d;exact ih ((v,x)::t) _ _ _ _ yz yb y0 zz zs z0 d
lemma qz {n u ex R:Nat}{y:aQ}{z:Y aI}{x:Y CI}(y0:R=(z++f2 ex aI.empty).length)(b:x.length=n)(hM:∀v (hv:v<n),x[v]'(b▸hv)=hU n u y v (gD R (x[v]'(b▸hv))))(hR:∀ci∈x,(gD R ci).length=R)(zz:ve y (x.map (gD R))=true)(x1:Bx n u y (x.map (gD R))=true)(x0:Bj n u y (x.map (gD R))=true)(zs:fq (·∈·) x (zl n u y (z++f2 ex aI.empty) ((List.range n).map λv=>(v,hC n u y v)))) : l6 u y z.length (decide (0<bQ n u)) (!y.isEmpty)
 (((List.range n).map λv=>(v,hC n u y v)).map λ(v,c)=>let ms:=z.map (iA v);(v,c,c-gE ms,ms))=false:=by
 subst y0;let k:=(List.range n).map λv=>(v,hC n u y v)
 let q:=(k.map λ(v,c)=>let ms:=z.map (iA v);(v,c,c-gE ms,ms)).filterMap λt=>
  match beq t.2.2.1 0 with|false=>none|true=>some (t.1,xt u t.1 0 t.2.2.2 0)
 have y1:∀p∈q,∃hv:p.1<n,x[p.1]'(b▸hv)∈p.2/\tH (x[p.1]'(b▸hv)) z.length:=by
  intro p hp;obtain⟨t,d,o⟩:=dI.mp hp;obtain⟨⟨v,c⟩,g,rfl⟩:=fp.mp d;obtain⟨v',yz,a⟩:=fp.mp g;have i:v<n:=(by cases a;exact f1.mp yz);have hc:c=hC n u y v:=(by cases a;rfl);dsimp only at o;cases hz:beq (c-gE (z.map (iA v))) 0<;>rw[hz] at o;{cases o}
  . cases o
    have s:x[v]'(b▸i)∈Ba n u y v (z++f2 ex aI.empty) (hC n u y v):=(by have yy:v<x.length:=b▸i;have ys:v<(zl n u y (z++f2 ex aI.empty) k).length:=(by simp[zl,k,i]);have yp:=List.forall₂_iff_get.mp zs |>.2 v yy ys;simpa[zl,k] using yp);have yb:(z++f2 ex aI.empty).map (iA v)=z.map (iA v)++f2 ex 15:=(by rw[eY,List.map_replicate,v8]);have xx:∀m∈z.map (iA v),m<16:=λm hm=>by obtain⟨tg,_,rfl⟩:=fp.mp hm;exact wH v tg
    have xs:gE (z.map (iA v))≤hC n u y v:=by
     by_contra xp
     have y2:=gJ (!u.testBit v) ex (z.map (iA v)) (hC n u y v) (Nat.lt_of_not_ge xp);unfold Ba at s;rw[yb,y2] at s;cases s
    have z0:hC n u y v-gE (z.map (iA v))=0:=hc▸fR.mp hz
    have e:xt u v 0 (z.map (iA v)) 0=Ba n u y v (z++f2 ex aI.empty) (hC n u y v):=by
     unfold xt Ba;rw[G4.ad.gB,<- qg (!u.testBit v) ex,<- z0,
      lD (!u.testBit v) ex _ (hC n u y v) xx xs,<- yb]
    have r:x[v]'(b▸i)∈xt u v 0 (z.map (iA v)) 0:=e.symm▸s;refine⟨i,r,λj f=>?_⟩
    have xv:=qf (!u.testBit v) (z.map (iA v)) (x[v]'(b▸i))
     (by unfold xt at r;rwa[G4.ad.gB] at r) j f
    simpa using xv
 have x2:q.any (λp=>p.2.isEmpty)=false:=by
  rw[List.any_eq_false];intro p hp;obtain⟨hv,r,_⟩:=y1 p hp
  cases hd:p.2 with|nil=>rw[hd] at r;cases r|cons _ _=>simp
 apply dS.mpr;intro w;unfold l6 at w;dsimp only at w;change (match q.any (λp=>p.2.isEmpty) with|true=>true|false=>_)=true at w;rw[x2] at w;dsimp only at w;have l:∀j<z.length,(Nat.sub (shiftLeft 1 z.length) 1).testBit j=true:=λj f=>yX f
 exact qy b hM hR zz x1 x0 q [] _ _ _ _ y1 (λ_ h=>by cases h)
  (λj f _=>l j f) (λj f _=>l j f) (λj f _=>l j f) (λj f _=>l j f) w
def z7 (m:aN)(u:Nat)(arcs:aQ)(n:Nat)(y:Y (Nat×Nat))(s:Bool)(l:Y Nat)(o:Y aF):Bool:=
 let z:=o.map (mS n arcs)
 if z.any (λt=>t.cq&&&t.cp !=0||t.cu&&&t.cn !=0) ||
  y.any (λ(v,c)=>uO z v>c) then true
 else
  let p:=(y.map (λ(v,c)=>c-uO z v)).sum;let q:=z.length;let x:= !arcs.isEmpty;let w:=y.map λ(v,c)=>let r:=z.map (iA v);(v,c,c-gE r,r);match l6 u arcs q s x w with | true=>true | false=>(List.range (p+1)).all (At m u arcs n q s x l w)
def D9 (m:aN)(u:Nat)(arcs:aQ)(z:Y aF):Bool:=let n:=(bI m).length;z7 m u arcs n ((List.range n).map (λv=>(v,hC n u arcs v))) (decide (0<bQ n u)) (iG m) z
lemma yY {x:Y (Nat×CI)}{u:Y (Nat×Y CI)}(h:fq (λp d=>p.1=d.1/\p.2∈d.2) x u):∀z (y:z<x.length) (v:z<u.length),(x[z]'y).1=(u[z]'v).1:=by
 induction h with
 |nil=>intro _ y _;cases y
 |cons w _ t=>
  intro z y v
  cases z with
  |zero=>exact w.1
  |succ j=>exact t j (d0 y) (d0 v)
lemma w3 {m:aN}{u:Nat}{arcs:aQ}{qs:Y aF}(ok:D9 m u arcs qs=true){ex:Nat}{z:Y (Y Nat)}(o:(let s:=qs.map (mS (bI m).length arcs);
 s.any (λt=>t.cq&&&t.cp !=0||t.cu&&&t.cn !=0) ||
 ((List.range (bI m).length).map λv=>(v,hC (bI m).length u arcs v)).any (λ(v,c)=>uO s v>c))=false)
 (sp:ex<(((List.range (bI m).length).map λv=>(v,hC (bI m).length u arcs v)).map (λ(v,c)=>c-uO (qs.map (mS (bI m).length arcs)) v)).sum+1)
 (wj:z∈rS (qs.map (mS (bI m).length arcs)++f2 ex aI.empty) ((List.range (bI m).length).map λv=>(v,hC (bI m).length u arcs v)))
 (vc:ve arcs z=true)
 (s2:D6 (qs.map (mS (bI m).length arcs)++f2 ex aI.empty).length z=true)
 (vt:Bx (bI m).length u arcs z=true)
 (vr:Bj (bI m).length u arcs z=true)
 (un:pi 6 (bI m).length (kq z)=true)
 (ua:ag.jh (phys m z)=true)
 (vg:0<(qs.map (mS (bI m).length arcs)).length+ex)
 (ux:∀k<ex-1,
  let n:=(bI m).length;let s:=qs.map (mS n arcs);let y:=s++f2 ex aI.empty;let x:=(List.range n).map λv=>(v,hC n u arcs v);let vs:=(D2 (zI 0 (D7 ((1<<<y.length)-1) arcs (zl n u arcs y x)))).map Prod.fst
  ka (vs.map λv=>(z.getD v []).getD (s.length+k) 0)
   (vs.map λv=>(z.getD v []).getD (s.length+k+1) 0)=true) :
 (zQ (phys m z)||pU.any (λe=>e.vU m (kq z)))=true:=by
 unfold D9 z7 at ok;dsimp only at ok o;simp only[o,dD,fX] at ok;let n:=(bI m).length;let s:=qs.map (mS n arcs);let lo:=s.length;let y:=s++f2 ex aI.empty;let x:=(List.range n).map (λv=>(v,hC n u arcs v));have wo:lo+ex=y.length:=(by simp[y,lo]);obtain⟨g,t0,r,sa,hR,y1⟩:=Cn (n:=n) (u:=u) (arcs:=arcs) wj (by intro vk xx;simp only[fp,f1] at xx;obtain⟨v,_,rfl⟩:=xx;rfl);have hL:g.length=n:=by simpa[x] using t0
 have hM:∀v (hv:v<n),g[v]'(hL▸hv)=hU n u arcs v (gD y.length (g[v]'(hL▸hv))):=by
  intro v hv;have vm:v<x.length:=by simpa[x] using hv
  have:=sa v vm
  have ta:(x[v]'vm).1=v:=(by simp[x]);rw[ta] at this;exact this
 have vd:ve arcs (g.map (gD y.length))=true:=r.symm▸vc;have wi:D6 y.length (g.map (gD y.length))=true:=r.symm▸s2;have wg:Bx n u arcs (g.map (gD y.length))=true:=r.symm▸vt;have wf:Bj n u arcs (g.map (gD y.length))=true:=r.symm▸vr;have yz:ag.jh (phys m (g.map (gD y.length)))=true:=r.symm▸ua;have vw:=qz rfl hL hM hR vd wg wf y1;rw[vw] at ok;dsimp only at ok;have f:=e8.mp ok ex (f1.mpr sp);unfold At at f;dsimp only at f;have ws:=FB hL hM hR vd y1;have xv:∀vk∈x,vk.2=hC n u arcs vk.1:=(by intro vk xx;obtain⟨v,_,rfl⟩:=fp.mp xx;rfl);have uh:=rL xv y1;rw[uh] at f;dsimp only at f;rw[wo] at f;rw[FD ws] at f;simp only[dD,fX] at f;let w:=D2 (zI 0 (D7 ((1<<<y.length)-1) arcs (zl n u arcs y x)));let wv:=x.map λ(v,c)=>let ms:=s.map (iA v);(v,c,c-gE ms,ms);let mps:=wv.map λt=>if Nat.blt ex t.2.2.1 then ex else t.2.2.1;obtain⟨aP,hP,l⟩:=FC (F6 ws 0) (sDp (zI 0 (D7 ((1<<<y.length)-1) arcs (zl n u arcs y x))))
 have b:∀(cs:Y (Nat×Nat)) (xs:Y (Y Nat)),xs∈rS y cs->xs.length=cs.length:=by
  intro cs;induction cs with
  |nil=>intro xs hx;simp only[rS,dG] at hx;subst hx;rfl
  |cons c tl ih=>intro xs hx;simp only[rS,ef,fp] at hx;obtain⟨_,_,_,h2,rfl⟩:=hx;simp[ih _ h2]
 have y2:∀v (hv:v<n),z[v]'(by rw[<- r];simp[hL,hv])∈gW v y (hC n u arcs v):=by
  suffices ∀(cs:Y (Nat×Nat)) (xs:Y (Y Nat)) (hx:xs∈rS y cs) (i:Nat) (hi:i<xs.length),
   xs[i]'hi∈gW (cs[i]'(b cs xs hx▸hi)).1 y (cs[i]'(b cs xs hx▸hi)).2 by
   intro v hv
   have:=this x z wj v (by rw[<- r];simp[hL,hv])
   simpa[x] using this
  intro cs;induction cs with
  |nil=>intro xs hx i hi;simp only[rS,dG] at hx;subst hx;cases hi
  |cons c tl ih=>
   intro xs hx i hi;simp only[rS,ef,fp] at hx;obtain⟨col,tb,vi,va,rfl⟩:=hx
   cases i with
   |zero=>exact tb
   |succ j=>exact ih vi va j (d0 hi)
 have yp:∀p∈aP,y6 lo ex p.2.bg≤mps.getD p.1 0:=by
  intro ⟨v,ci⟩ hp;obtain⟨j,hj,tg,yb⟩:=Cp (hP.mem_iff.mp hp);have hv:v=j:=(by omega);subst hv;have z0:v<n:=hL▸hj
  have xp:gD y.length ci=z[v]'(by rw[<- r];simp[hL,z0]):=by
   have:(g.map (gD y.length))[v]'(by simp[hL,z0])=z[v]'(by rw[<- r];simp[hL,z0]):=by congr 1
   rw[eh,yb] at this;exact this
  have ys:gD y.length ci∈gW v y (hC n u arcs v):=by rw[xp];exact y2 v z0
  have v1:ci.bg=kS (. !=0) (gD y.length ci):=by have:=hM v z0;rw[yb] at this;exact fZ CI.bg this
  have w1:mps.getD v 0=(if Nat.blt ex (hC n u arcs v-gE (s.map (iA v))) then ex else hC n u arcs v-gE (s.map (iA v))):=(by rw[dj _ 0 (by simp[mps,wv,x,z0])];simp[mps,wv,x]);rw[v1,w1];exact zF ys
 have zs:∀j<y.length,∃k ci,(k,ci)∈aP/\ci.bg.testBit j=true:=by
  intro j hj;obtain⟨c,hc,s1⟩:=ed.mp (e8.mp wi j (f1.mpr hj));rw[fp] at hc;obtain⟨ci,yb,rfl⟩:=hc;obtain⟨k,t1,wa⟩:=dC yb;have hl:(gD y.length ci).length=y.length:=hR ci yb
  have v1:ci.bg=kS (. !=0) (gD y.length ci):=by have:=hM k (hL▸t1);rw[wa] at this;exact fZ CI.bg this
  exact⟨k,ci,hP.mem_iff.mpr (by simpa[wa] using CQ (k:=0) k t1),by rw[v1,pF,fI (by omega)];exact s1⟩
 have v0:((gF (iG m) y.length mps w).2.1&&&((1<<<y.length)-1))=(1<<<y.length)-1:=(by apply BH;intro j hj;obtain⟨k,ci,vb,hb⟩:=zs j hj;exact B5 l vb j hb);have tx:ex≤(gF (iG m) y.length mps w).2.2:=(by have hb:=B4 (cw:=iG m) (R:=y.length) (lo:=lo) (ex:=ex) (mps:=mps) yp l 0;rw[DW] at hb;have hz:yD lo ex (aP.foldl (λa p=>a|||p.2.bg) 0)=0:=(by apply AJ;intro j hj;obtain⟨k,ci,vb,ss⟩:=zs (lo+j) (by omega);rw[Ch,eN];exact g2 (ed.mpr ⟨(k,ci),vb,ss⟩));rw[hz,fv] at hb;exact hb);have yy:Nat.blt (gF (iG m) y.length mps w).2.2 ex=false:=dS.mpr (λh'=>Nat.not_lt.mpr tx (fS.mp h'));rcases hdn:gF (iG m) y.length mps w with⟨r2,sz,r1⟩;rw[hdn] at v0 yy f;dsimp only at v0 yy f;simp only[v0,bne_self_eq_false,dD,fX,yy] at f;have vh:Ci (!arcs.isEmpty) arcs (decide (0<bQ n u)) ((1<<<y.length)-1) lo ex (iG m) (yT m u arcs n y.length) (gF (iG m) y.length mps w).1 [] (f2 y.length (0,0)) 0 ((1<<<y.length)-1) ((1<<<y.length)-1) ((1<<<y.length)-1) ((1<<<y.length)-1) (if ble 2 ex then (1<<<(ex-1))-1 else 0)=true:=by rw[hdn];exact f
 have zz:∀j<y.length,(aP.map λp=>iu p.2.b0 p.2.b1 j)=(w.map Prod.fst).map λv=>(z.getD v []).getD j 0:=by intro j hj;have x1:aP.length=w.length:=l.length_eq;apply List.ext_getElem;{simp[x1]};{intro d sl sh;simp only[eh];have h:d<aP.length:=(by simpa using sl);have wr:d<w.length:=(by simpa using sh);have w2:(aP[d]'h).1=(w[d]'wr).1:=yY l d h wr;rw[<- w2];have s0:aP[d]'h∈aP:=ek _;obtain⟨k,hk,sd,yb⟩:=Cp (hP.mem_iff.mp s0);have sg:(aP[d]'h).1=k:=(by simpa using sd);have sb:k<n:=hL▸hk;rw[sg,<- r,dj _ [] (by simp[hL,sb]),eh,yb];change iu (aP[d]'h).2.b0 (aP[d]'h).2.b1 j=(oo y.length (aP[d]'h).2.b0 (aP[d]'h).2.b1).getD j 0;rw[dj _ 0 (by simp[oo,hj])];simp only[oo,eh,dJ,iu]}
 have x0:∀k<ex-1,(if ble 2 ex then (1<<<(ex-1))-1 else 0).testBit k=true->
  ka (aP.map λp=>iu p.2.b0 p.2.b1 (lo+k))
   (aP.map λp=>iu p.2.b0 p.2.b1 (lo+k+1))=true:=by
  intro k hk _;rw[zz (lo+k) (by omega),zz (lo+k+1) (by omega)];exact ux k hk
 have wb:0<y.length:=by change 0<lo+ex at vg;omega
 obtain⟨past,y0,q⟩:=Fy (m:=m) (n:=n) (u:=u) (R:=y.length) (lo:=lo) (ex:=ex) (mps:=mps)
  rfl wb wo hL hP hM hR yp vd wi wg wf yz
  (past:=[]) (tail:=aP) (cur:=f2 y.length (0,0)) rfl l (by simp)
  (λj _ k=>by simp) (λj _ k=>by simp)
  (λ_ hc=>by cases hc)
  (λj hj _=>yX hj) (λj hj _=>yX hj)
  (λj hj _=>yX hj) (λj hj _=>yX hj) x0 vh
 have up:Db n y.length past=z:=by
  rw[<- r];apply List.ext_getElem;{simp[Db,hL]}
  . intro v ts ra;have z0:v<n:=(by simpa[Db] using ts);have tm:(v,g[v]'(hL▸z0))∈past:=y0.mem_iff.mpr (by simpa using CQ (k:=0) v (hL▸z0))
    have sm:fC v past=some (g[v]'(hL▸z0)):=
     fCm tm (λc' sq=>by
      obtain⟨j,hj,tg,hc⟩:=Cp (y0.mem_iff.mp sq);have wa:j=v:=by omega
      subst wa;exact hc.symm)
    simp only[Db,eh,dJ,sm];rfl
 have xy:0<n:=by
  by_contra h0;have x2:(bI m).length=0:=by omega
  cases wl:m with
  |nil=>rw[wl] at x2;have st:(bI []).length=11:=(by decide);rw[st] at x2;cases x2
  |cons hd tl=>rw[wl] at x2;simp[bI] at x2
 have vu:uw y.length past=kq z:=AP xy hL r y0 hM hR;have ty:Bw n u arcs z=true:=DF vt;have tw:Bi n u arcs z=true:=Df vr;have s3:pi 6 n (kq z)=true:=un;have ub:ag.tN (vK (iG m) (g.map (gD y.length)))=true:=ag.uq (DZ (by simp[hL,n]) yz);unfold yT at q;dsimp only at q;rw[ub] at q;dsimp only at q;rw[vu,s3] at q;dsimp only at q;rw[up,ty,tw] at q;dsimp only at q;cases hf:zQ (phys m z);{rw[hf] at q;exact dw.mpr (g2 q)};{exact dw.mpr (g3 rfl)}
def ud {N:Nat}{D:au N}{S:D.aA}(K:aD S)(z:Y Nat)(g:Fin N×Bool):Y Nat:=z.map λv=>if h:v<(bI K.bq).length then gH K g ⟨v,h⟩ else 0
lemma sr {N:Nat}{D:au N}{S:D.aA}(K:aD S)(s:S.bU≤6){qs:Y aF}(xx:ky (ip K s) qs)(ht:wO K.bq qs=true)(ha:D9 K.bq K.bo.bi (gQ K) qs=true):False:=by
 obtain⟨R0⟩:=CG K xx (λvt x1=>by
   obtain⟨v,hv,ws⟩:=ed.mp (e8.mp ht vt x1)
   exact⟨⟨v,f1.mp hv⟩,ws⟩)
 let n:=(bI K.bq).length;let y:=qs.map (mS n (gQ K));let ex:=R0.bR.length;let bW:=y++f2 ex aI.empty;let ys:=(List.range n).map λv=>(v,hC n K.bo.bi (gQ K) v);let vs:=(D2 (zI 0 (D7 ((1<<<bW.length)-1) (gQ K) (zl n K.bo.bi (gQ K) bW ys)))).map Prod.fst;let yb:(Fin N×Bool)->(Fin N×Bool)->Bool:=λa b=>ka (ud K vs a) (ud K vs b);let z:=R0.bR.insertionSort (λa b=>yb a b=true);have o:z.Perm R0.bR:=List.perm_insertionSort _ _;have w:(R0.first++z).Perm (R0.first++R0.bR):=o.append_left R0.first
 let R:aJ K qs:=
   { first:=R0.first
     bR:=z
     cK:=(w.map Prod.fst).nodup_iff.mpr R0.cK
     sameGates:=(w.map Prod.fst).trans R0.sameGates
     prds:=λg hg=>R0.prds g (w.mem_iff.mp hg)
     painted:=R0.painted }
 have l:R.bR.length=ex:=o.length_eq;have x:R.first.length=y.length:=(by have h1:=(R.painted (K.qm 0)).length_eq;simp[y,h1]);have x2:clear K qs:=by unfold clear xW kB;rw[uW K xx,tz K s R];rfl
 have p:(y.any (λt=>t.cq&&&t.cp !=0||t.cu&&&t.cn !=0) ||
     ys.any (λ(v,c)=>uO y v>c))=false:=x2
 have zs:=s4 K R s;simp only[sE,ef,f1,eO,e9] at zs;obtain⟨x0,wi,d,y2,w2⟩:=zs;have m:∀c∈j6 K (R.first++R.bR),c.length=y.length+ex:=by intro c hc;simp only[j6,List.mem_ofFn] at hc;obtain⟨v,rfl⟩:=hc;simp[x,l]
 have i:x0=ex:=by
   have zz:0<(bI K.bq).length:=by
     by_contra h0;have z0:(bI K.bq).length=0:=by omega
     cases hm:K.bq with
     |nil=>rw[hm] at z0;have vr:(bI []).length=11:=(by decide);rw[vr] at z0;cases z0
     |cons _ _=>rw[hm] at z0;simp[bI] at z0
   have wr:(j6 K (R.first++R.bR))[0]'(by simp[j6,zz])∈j6 K (R.first++R.bR):=ek _;have uh:=m _ wr;obtain⟨vu,ub,vc,_,vm,_⟩:=Cn (n:=(bI K.bq).length) (u:=K.bo.bi) (arcs:=gQ K) d (by intro vk xy;simp only[kB,fp,f1] at xy;obtain⟨v,_,rfl⟩:=xy;rfl);have vd:((j6 K (R.first++R.bR))[0]'(by simp[j6,zz])).length=(xW K qs++f2 x0 aI.empty).length:=(by have wo:(j6 K (R.first++R.bR))[0]'(by simp[j6,zz])∈vu.map (gD (xW K qs++f2 x0 aI.empty).length):=(by rw[vc];exact wr);obtain⟨ci,vh,wj⟩:=fp.mp wo;rw[<- wj];exact vm ci vh);rw[dN,de] at vd;have vw:(xW K qs).length=y.length:=rfl;omega
 subst i;let rs:=R.first++R.bR;let r:=j6 K rs;have h:(aj.v2 K).Perm (phys K.bq r):=(by have pr:=uK K rs R.prds;have pg:=R.sameGates.map (aj.jv K);simp only[fB] at pg;exact ((List.reverse_perm _).trans pg.symm).trans pr.symm);have q:ag.jh (phys K.bq r)=true:=ag.o3 K h
 have yz:0<y.length+ex:=by
   by_contra h0
   have un:y.length=0/\ex=0:=(by omega);have v1:R.first=[]:=List.eq_nil_of_length_eq_zero (by omega);have v0:R.bR=[]:=List.eq_nil_of_length_eq_zero (by omega);have wv:rs=[]:=by simp[rs,v1,v0]
   have yy:phys K.bq r=[]:=by
     unfold phys;rw[show r=j6 K [] from by simp[r,wv]]
     have vg:((j6 K []).head?.getD []).length=0:=by
       cases hc:j6 K [] with
       |nil=>rfl
       |cons c cs=>have hm:c∈j6 K []:=hc▸dE;simp only[j6,List.mem_ofFn,List.map_nil] at hm;obtain⟨_,rfl⟩:=hm;rfl
     simp[vg,vC]
   rw[yy] at q;have vb:ag.jh []=false:=(by decide +kernel);rw[vb] at q;cases q
 have va:List.Pairwise (λa b=>yb a b=true) z:=by
   have:Std.Total (λa b=>yb a b=true):=⟨λa b=>t4 (ud K vs a) (ud K vs b)⟩
   have:IsTrans (Fin N×Bool) (λa b=>yb a b=true):=⟨λa b c h1 h2=>t3 _ _ _ h1 h2⟩
   exact List.pairwise_insertionSort _ _
 have wa:∀k<ex-1,
     ka (vs.map λv=>((j6 K (R.first++R.bR)).getD v []).getD (y.length+k) 0)
           (vs.map λv=>((j6 K (R.first++R.bR)).getD v []).getD (y.length+k+1) 0)=true:=by
   intro k hk;have ua:z.length=ex:=l;have wg:k<z.length:=(by omega);have wf:k+1<z.length:=(by omega);have wl:=List.pairwise_iff_getElem.mp va k (k+1) wg wf (eu k)
   have yp:∀(j:Nat) (hj:j<z.length),
       (vs.map λv=>((j6 K (R.first++R.bR)).getD v []).getD (y.length+j) 0)=
       ud K vs (z[j]'hj):=by
     intro j hj;apply dz;intro v _;by_cases hv:v<(bI K.bq).length;{simp only[fE hv];have vi:=lX K (R.first++R.bR) ⟨v,hv⟩;have wb:((R.first++R.bR).map λg=>gH K g ⟨v,hv⟩).length=y.length+z.length:=(by simp[R,x]);rw[vi,dj _ _ (by omega),eh,List.getElem_append_right (by omega)];simp[R,x]};{simp only[dite_eq_right hv];have w1:(j6 K (R.first++R.bR)).getD v []=[]:=dv _ _ (by simp[j6];omega);rw[w1];rfl}
   simp only[fm];rw[yp k wg,yp (k+1) wf];exact wl
 have xp:=w3 ha p wi d y2 w2
   (re K R s) (rX K R s) (xd K R s)
   q yz wa
 by_cases f:zQ (phys K.bq r)=true
 . exact so K h f aOC
 have xv:pU.any (λe=>e.vU K.bq (kq r))=true:=(by have y1:(zQ (phys K.bq r)||pU.any (λe=>e.vU K.bq (kq r)))=true:=xp;simpa[f] using y1);obtain⟨e,y0,xs⟩:=ed.mp xv;exact tC K s R e xs (xu e y0)
def Cl (jR:aQ):aQ->aQ->Y aQ
 | [],z=>if z5 z then [z.reverse] else []
 | (v,w)::y,z=>
  let no:=Cl jR y z
  if z.contains (w,v)||z.any (λp=>(p.2==v&& !(jR.contains (p.1,w)))||(p.1==w&& !(jR.contains (v,p.2))))
  then no
  else Cl jR y ((v,w)::z)++no
lemma FE {a b:aQ}(h:∀e,e∈a<->e∈b)(u:z5 a=true):z5 b=true:=by unfold z5 at u ⊢;rw[e8] at u ⊢;rintro⟨v,w⟩ hp;have z:=u (v,w) ((h (v,w)).mpr hp);simp only[e9,dX,dS,d8,e8,eN] at z ⊢;refine⟨λt=>z.1 (d8.mpr ((h _).mpr (d8.mp t))),?_⟩;rintro⟨x,y⟩ hq;rcases z.2 (x,y) ((h (x,y)).mpr hq) with t|s;{left;exact t};{right;exact (h _).mp s}
lemma Gz {jR:aQ}:∀(j t u:aQ),u.Sublist j->z5 (t.reverse++u)=true->(∀e∈t.reverse++u,e∈jR)->t.reverse++u∈Cl jR j t:=by
 intro j
 induction j with
 |nil=>intro t u m q _;cases m;simp only[eT] at q ⊢;have yb:z5 t=true:=FE (λe=>en) q;simp[Cl,yb]
 |cons e yp ih=>
  rcases e with⟨v,w⟩;intro t u m q r;unfold Cl;dsimp only
  cases m with
  |cons _ hsub'=>have o:=ih t u hsub' q r;split;{exact o};{exact d9 _ o}
  | cons_cons _ hsub'=>
   rename_i z;have i:(v,w)∈t.reverse++(v,w)::z:=d9 _ dE
   have y1:(t.contains (w,v)||t.any (λp=>(p.2==v&& !(jR.contains (p.1,w)))||(p.1==w&& !(jR.contains (v,p.2)))))=false:=by
    rw[dS];intro b;have s:=e8.mp q;rcases dw.mp b with h1|h2
    . have zs:(w,v)∈t.reverse++(v,w)::z:=
       dk _ (en.mpr (d8.mp h1))
      have n:=dh.mp (s (v,w) i);simp only[dX,dS] at n;exact n.1 (d8.mpr zs)
    . obtain⟨⟨x,y⟩,hp,zz⟩:=ed.mp h2;have d:(x,y)∈t.reverse++(v,w)::z:=dk _ (en.mpr hp);rcases dw.mp zz with y0|c;{obtain⟨hy,l⟩:=dh.mp y0;have a:y=v:=fT.mp hy;have n:=dh.mp (s (x,y) d);have f:=e8.mp n.2 (v,w) i;rcases dw.mp f with h|o;{simp[a] at h};{have k:(x,w)∈jR:=r _ (d8.mp o);have g:jR.contains (x,w)=true:=d8.mpr k;rw[g] at l;cases l}};{obtain⟨hx,l⟩:=dh.mp c;have z0:x=w:=fT.mp hx;have n:=dh.mp (s (v,w) i);have f:=e8.mp n.2 (x,y) d;rcases dw.mp f with h|o;{simp[z0] at h};{have k:(v,y)∈jR:=r _ (d8.mp o);have g:jR.contains (v,y)=true:=d8.mpr k;rw[g] at l;cases l}}
   simp only[y1,dD,fX];have y2:((v,w)::t).reverse++z=t.reverse++(v,w)::z:=(by simp only[e3,dV,List.singleton_append]);rw[<- y2] at q r ⊢;exact dk _ (ih ((v,w)::t) z hsub' q r)
def y8 (m:aN)(u:Nat):Y aQ:=let jR:=jR (bI m).length (kW m true) (kW m false) u;Cl jR jR []
lemma Cm {N:Nat}{D:au N}{S:D.aA}(K:aD S):gQ K∈y8 K.bq K.bo.bi:=by have w:=EL K;unfold us at w;obtain⟨y,x⟩:=eO.mp w;have z:=List.mem_sublists.mp y;unfold y8;dsimp only;simpa using Gz _ [] (gQ K) z (by simpa using x) (λe v=>z.subset (by simpa using v))
def Bf (n w:Nat):Y Nat:=(List.range n).map λi=>(w>>>(4*i))&&&15
def BG (n:Nat)(y:Y Nat)(z:Nat):Bool:=(List.range n).all λi=>ble (y.getD i 0) ((z>>>(4*i))&&&15)
def rY:Nat->Y aF->Y aF
 | _,[]=>[]
 | z,c :: y=>if z.testBit 0 then c::rY (z>>>1) y else rY (z>>>1) y
lemma qu:∀z (y:Y aF) c,c∈rY z y->c∈y
 | _,[],_,h=>by cases h
 | z,a :: as,c,h=>by unfold rY at h;split at h;{rcases f7.mp h with rfl|x;{exact dE};{exact di _ (qu _ as c x)}};{exact di _ (qu _ as c h)}
def uT (z:Y Nat):Nat->Nat->Y (Y aF)->Bool
 | _,_,[]=>true
 | 0,_,_ :: _=>false
 | f + 1,w,b :: y=>
  let v:=w&&&15
  if ble (ad.xq v b) (z.getD v 0) then false
  else uT z f (w>>>4) ((ad.wt v b).reverse.map yF++y)
lemma tX {z:Y Nat}(M:aG z):∀f w q,uT z f w q=true->∀b∈q,¬qY M b
 | _,_,[],_,_,r=>by cases r
 | 0,_,_ :: _,h,_,_=>by cases h
 | f + 1,w,b0 :: q,h,b,r=>by
  unfold uT at h;dsimp only at h;split at h;{cases h}
  . rename_i u;rcases f7.mp r with rfl|y
    . intro p;have x:0<yo z b (w&&&15):=(by have v:¬(ad.xq (w&&&15) b≤z.getD (w&&&15) 0):=λt=>u (fV.mpr t);rw[ad.xo] at v;unfold yo;omega);obtain⟨c,o,s⟩:=u5 M p x
      exact tX M f (w>>>4) _ h (yF c)
       (dk _ (fp.mpr ⟨c,en.mpr (ad.mD (w&&&15) b o),rfl⟩)) (iK s)
    . exact tX M f (w>>>4) _ h b (d9 _ y)
def zh {c1 c2:Y Nat}(M:aG c1)(y:∀v,c1.getD v 0≤c2.getD v 0):aG c2 where
 side:=M.side
 cH:=M.cH
 capacity:=λv w z x=>Nat.le_trans (M.capacity v w z x) (y v)
lemma yi {c1 c2:Y Nat}{M:aG c1}{z:∀v,c1.getD v 0≤c2.getD v 0}{b:Y aF}(h:qY M b):qY (zh M z) b:=λc y=>let ⟨hb,cd,hp⟩:=h c y;⟨hb,cd,⟨hp.1,hp.2,hp.3,hp.4⟩⟩
def z4 (c:aN×Nat):Bool:=
 let n:=(bI c.1).length;let w:=decide (0<bQ n c.2);let u:=iG c.1;let g:=kW c.1 true;let z:=kW c.1 false;let y:=tj n g z c.2;let jR:=jR n g z c.2
 (Cl jR jR []).all λa=>
  let x:=(List.range n).map (λv=>(v,hC n c.2 a v));(nV ((List.range n).map (hC n c.2 a)) y).all λq=>Bh n q&&z7 c.1 c.2 a n x w u q
lemma rpc {N:Nat}{D:au N}{S:D.aA}(K:aD S)(z:S.bU≤6)(h:z4 (K.bq,K.bo.bi)=true):False:=by have v:=e8.mp h (gQ K) (Cm K);obtain⟨q,w,x⟩:=nU (ip K z) (iW K z);have y:=dh.mp (e8.mp v q w);exact sr K z x y.1 y.2
abbrev i0:=Nat×Nat×Nat×Nat
def D0 (c:aN×Nat)(x:Y i0):Bool:=
 let n:=(bI c.1).length;let r:=decide (0<bQ n c.2);let p:=iG c.1;let g:=kW c.1 true;let z:=kW c.1 false;let y:=tj n g z c.2;let w:=yF y
 (x.all λu=>uT (Bf n u.1) u.2.2.1 u.2.2.2 [rY u.2.1 w]) &&
 (let jR:=jR n g z c.2
  (Cl jR jR []).all λa=>
   let s:=(List.range n).map (hC n c.2 a)
   x.any (λu=>BG n s u.1) ||
   (let t:=(List.range n).map (λv=>(v,hC n c.2 a v))
    (nV s y).all λq=>Bh n q&&z7 c.1 c.2 a n t r p q))
lemma Fh {N:Nat}{D:au N}{S:D.aA}(K:aD S)(z:S.bU≤6){o:Y i0}(h:D0 (K.bq,K.bo.bi) o=true):False:=by unfold D0 at h;dsimp only at h;obtain⟨u,t⟩:=dh.mp h;have d:=e8.mp t (gQ K) (Cm K);rcases dw.mp d with r|w;{obtain⟨s,k,l⟩:=ed.mp r;have m:=e8.mp u s k;have y:∀v,((List.range (bI K.bq).length).map (hC (bI K.bq).length K.bo.bi (gQ K))).getD v 0≤(Bf (bI K.bq).length s.1).getD v 0:=(by intro v;by_cases j:v<(bI K.bq).length;{have i:=e8.mp l v (f1.mpr j);simp only[fV] at i;have b:(Bf (bI K.bq).length s.1).getD v 0=(s.1>>>(4*v))&&&15:=(by rw[Bf,dj _ _ (by simp[j]),eh,dJ]);rw[b];exact i};{rw[dv _ _ (by simp;omega)];exact fL _});let g:=zh (ip K z) y;have p:qY g (rY s.2.1 (yF (tj (bI K.bq).length (kW K.bq true) (kW K.bq false) K.bo.bi))):=λc e=>yi (iK (iW K z)) c (qu _ _ c e);exact tX g s.2.2.1 s.2.2.2 _ m _ dE p};{obtain⟨q,f,n⟩:=nU (ip K z) (iW K z);have x:=dh.mp (e8.mp w q f);exact sr K z n x.1 x.2}
def gK:Y (aN×Nat)->Y (Y i0)->Bool
 | [],[]=>true
 | c :: y,v :: z=>D0 c v&&gK y z
 | _,_=>false
lemma rJ:∀(a b:Y (aN×Nat)) (y z:Y (Y i0)),a.length=y.length->gK (a++b) (y++z)=(gK a y&&gK b z)
 | [],_,[],_,_=>by simp[gK]
 | [],_,_ :: _,_,h=>by simp at h
 | _ :: _,_,[],_,h=>by simp at h
 | x :: w,b,c :: v,z,h=>by simp only[ei,gK,rJ w b v z (by simp at h;omega),Bool.and_assoc]
lemma j9 {z:Y (aN×Nat)}{y:Y (Y i0)}(m:Nat)(x:z.length=y.length)(v:gK (z.take m) (y.take m)=true)(w:gK (z.drop m) (y.drop m)=true):gK z y=true:=by
 rw[<- da m z,<- da m y,
  rJ _ _ _ _ (by simp[x]),v,w];rfl
lemma w5 {z:Y (aN×Nat)}(m:Nat)(x:(z.take m).all z4=true)(y:(z.drop m).all z4=true):z.all z4=true:=by rw[<- da m z,List.all_append,x,y];rfl
def uQ (m:aN)(u:Nat)(a:aQ)(x:Y (Y aF)):Bool:=let n:=(bI m).length;let y:=decide (0<bQ n u);let w:=iG m;let z:=(List.range n).map (λv=>(v,hC n u a v));x.all λq=>Bh n q&&z7 m u a n z y w q
lemma xn {m:aN}{u:Nat}{x y:aQ}(z:y8 m u=[x,y])(v:uQ m u x (nV ((List.range (bI m).length).map (hC (bI m).length u x)) (tj (bI m).length (kW m true) (kW m false) u))=true)(w:uQ m u y (nV ((List.range (bI m).length).map (hC (bI m).length u y)) (tj (bI m).length (kW m true) (kW m false) u))=true):[(m,u)].all z4=true:=by simp only[fk,List.all_nil,fe];unfold z4;dsimp only;change (y8 m u).all (λa=>uQ m u a (nV ((List.range (bI m).length).map (hC (bI m).length u a)) (tj (bI m).length (kW m true) (kW m false) u)))=true;rw[z];simp[v,w]
lemma cNC {N:Nat}{D:au N}{S:D.aA}(K:aD S)(x:S.bU≤6){w:Y (aN×Nat)}{y:Y (Y i0)}(q:gK w y=true)(s:(K.bq,K.bo.bi)∈w):False:=by
 induction w generalizing y with
 |nil=>cases s
 |cons c n p=>
  cases y with
  |nil=>cases q
  |cons v o=>obtain⟨r,z⟩:=dh.mp q;rcases f7.mp s with t|u;{rw[<- t] at r;exact Fh K x r};{exact p z u}
def GA (m:aN)(u:Nat)(a:aQ)(y:Y aF):Nat:=let n:=(bI m).length;let z:=y.map (mS n a);let x:=(List.range n).map (λv=>(v,hC n u a v));(x.map (λ(v,c)=>c-uO z v)).sum
def GW (m:aN)(u:Nat)(a:aQ)(t:Y aF)(e:Nat):Bool:=let n:=(bI m).length;let r:=iG m;let x:=t.map (mS n a);let s:=x.length;let z:=(List.range n).map λv=>(v,hC n u a v);let y:=z.map λ(v,c)=>let w:=x.map (iA v);(v,c,c-gE w,w);At m u a n s (decide (0<bQ n u)) (!a.isEmpty) r y e
lemma Ab {m:aN}{u:Nat}{a:aQ}{z:Y aF}{v:Nat}(y:GA m u a z=v)(w:∀e∈List.range (v+1),GW m u a z e=true):D9 m u a z=true:=by
 unfold D9 z7;dsimp only;split;{rfl}
 . cases l6 u a (z.map (mS (bI m).length a)).length (decide (0<bQ (bI m).length u)) (!a.isEmpty) _;{rw[e8];intro e x;change e∈List.range (GA m u a z+1) at x;rw[y] at x;exact w e x};{rfl}
abbrev Co:=Y (Y Nat)
def vn (m:aN)(u:Nat)(q:Y aF)(z:Co)(k:Nat):Bool:=(z.getD k []).all λe=>GW m u [] q e
def jO (m:aN)(u:Nat)(x:Y (Y aF)):Bool:=let n:=(bI m).length;let y:=decide (0<bQ n u);let w:=iG m;let z:=(List.range n).map (λv=>(v,hC n u [] v));x.all λq=>Bh n q&&z7 m u [] n z y w q
def BN (m:aN)(u:Nat)(z:aQ):Y (Y aF):=let n:=(bI m).length;nV ((List.range n).map (hC n u z)) (tj n (kW m true) (kW m false) u)
lemma AA {N:Nat}{D:au N}{S:D.aA}(K:aD S)(z:S.bU≤6){m:aN}{u:Nat}(e:K.bq=m)(g:K.bo.bi=u)(s:us m u=[[]]){x:Y (Y aF)}(t:(BN m u []).all (λq=>x.contains q)=true){y:Y (Nat×Nat)}(r:x=(y.map λp=>(x.drop p.1).take p.2).flatten)(n:∀p∈y,jO m u ((x.drop p.1).take p.2)=true):False:=by subst e;subst g;have i:gQ K=[]:=(by have h:=EL K;rw[s] at h;exact dG.mp h);obtain⟨q,l,k⟩:=nU (ip K z) (iW K z);change q∈BN K.bq K.bo.bi (gQ K) at l;rw[i] at l;have v:q∈x:=d8.mp (e8.mp t q l);rw[r] at v;obtain⟨d,o,j⟩:=eH.mp v;obtain⟨p,f,rfl⟩:=fp.mp o;have w:=dh.mp (e8.mp (n p f) q j);rw[<- i] at w;exact sr K z k w.1 w.2
lemma zV {m:aN}{u i:Nat}{z:Y (Y aF)}{q:Y aF}(x:(z.drop i).take 1=[q])(y:wO m q=true)(w:D9 m u [] q=true):jO m u ((z.drop i).take 1)=true:=by unfold jO;rw[x];simp only[fk,List.all_nil,fe,e9];exact⟨y,w⟩
def v9 (m:aN)(u i:Nat)(z:Y (Y aF))(q:Y aF)(y:Co):Bool:=
 decide ((z.drop i).take 1=[q]) &&
 wO m q &&
 (List.range (GA m u [] q+1)).all (λe=>y.any (λb=>b.contains e))
lemma pt {m:aN}{u i:Nat}{x:Y (Y aF)}{q:Y aF}{w:Co}(y:v9 m u i x q w=true)(s:∀k<w.length,vn m u q w k=true):jO m u ((x.drop i).take 1)=true:=by unfold v9 at y;simp only[e9] at y;obtain⟨⟨o,p⟩,v⟩:=y;apply zV (dW o) p;apply Ab rfl;intro e n;obtain⟨b,l,t⟩:=ed.mp (e8.mp v e n);obtain⟨k,r,rfl⟩:=dC l;have z:=s k r;unfold vn at z;rw[dj w [] r] at z;exact e8.mp z e (d8.mp t)
lemma cN {N:Nat}{D:au N}{S:D.aA}(K:aD S)(z:S.bU≤6){y:Y (aN×Nat)}(w:y.all z4=true)(x:(K.bq,K.bo.bi)∈y):False:=rpc K z (e8.mp w _ x)
lemma iN {N:Nat}{D:au N}{S:D.aA}(K:aD S)(u:S.bU≤6){x:Y (aN×Nat)}{z:Y (Y i0)}{y:Y (Y (aN×Nat))}(v:gK x z=true)(w:(K.bq,K.bo.bi)∈y.flatten->False)(h:(K.bq,K.bo.bi)∈(x::y).flatten):False:=by rcases eQ.mp h with a|b;{exact cNC K u v a};{exact w b}
abbrev m9:=[(2,5),(4,1)]
abbrev Ft:=[(1,3),(2,5)]
abbrev EP:=[(1,3),(2,5),(4,1)]
abbrev Fs:=[(1,4),(2,1)]
abbrev E8:=[(1,4),(2,1),(4,5)]
abbrev AS:=[(1,4),(2,1),(3,2)]
abbrev EO:=[(0,0),(4,2)]
abbrev AR:=[(0,0),(4,5)]
abbrev Fr:=[(0,0),(3,2)]
abbrev E7:=[(0,0),(3,3)]
abbrev pj:=[(0,0),(3,3),(4,5)]
abbrev zN:=[(0,0),(2,3)]
abbrev lq:=[(0,0),(2,3),(4,2)]
abbrev xE:=[(0,0),(2,5)]
abbrev xg:=[(0,0),(2,5),(3,2)]
abbrev uy:=[(0,0),(1,3),(2,5)]
abbrev Cf:=[(0,1),(3,3),(4,4)]
abbrev E6:=[(0,1),(1,3)]
abbrev Ce:=[(0,1),(1,5)]
abbrev E5:=[(0,1),(1,5),(4,4)]
abbrev yE:=[(0,1),(1,5),(3,2)]
def k0:=[([],1744),([(4,5)],705),([(3,3),(4,1)],450),([(3,3),(4,5)],450),([(2,1),(4,5)],480),([(2,3)],976)]
def c0:Y (Y i0):=[[(0x11511312333,224,1,3),(0x11211213223,462,3,0x521),(0x11211313332,511,1,0)],[(0x1511232231,221,3,0x532),(0x1511332221,255,1,1)],[],[],[(0x111133333,254,3,0x140)],[]]
lemma b0:gK k0 c0=true:=by decide +kernel
def k1:=[([(2,3),(4,2)],450),([(2,3),(4,4)],450),([(2,5)],720),(m9,322),(m9,480),(Ft,340),(Ft,464),(EP,129)]
def c1:Y (Y i0):=[[],[],[(0x1311312332,386,1,3),(0x1211213232,948,3,0x520)],[(0x131323212,266,1,4),(0x121332212,511,1,3)],[],[],[],[(0x12322221,147,2,0x63)]]
lemma b1:gK k1 c1=true:=by decide +kernel
def k2:=[(EP,140),(EP,196),(Fs,273),(Fs,480),(E8,5),(E8,129),(E8,208),(E8,224)]
def c2:Y (Y i0):=[[],[],[(0x123314221,327,2,0x51)],[],[(0x22342121,151,2,0x51)],[(0x12332221,989,4,0x6321)],[(0x11413333,167,2,0x10)],[]]
lemma b2:gK k2 c2=true:=by decide +kernel
def k3:=[(AS,25),(AS,145),(AS,17),(AS,193),(AS,65),(AS,20),(AS,24),(AS,144)]
def c3:Y (Y i0):=[[],[(0x13313331,215,2,0x52)],[(0x22312221,279,2,0x21)],[],[(0x31322221,23,2,0x21)],[(0x22312122,15,2,0x10)],[(0x22211222,431,8,0x22222205)],[(0x12312222,351,17,0x22222222212222210)]]
lemma b3:gK k3 c3=true:=by decide +kernel
def k4:=[(AS,224),(AS,96),([(0,0)],992)]
def c4:Y (Y i0):=[[],[(0x31122222,71,2,0x10)],[]]
lemma b4:gK k4 c4=true:=by decide +kernel
def k5:=[(EO,418)]
lemma b5:k5.all z4=true:=by decide +kernel
def k6:=[(EO,452),(EO,480),(AR,262)]
def c6:Y (Y i0):=[[(0x111334133,180,1,0)],[],[(0x142243113,117,2,0x60)]]
lemma b6:gK k6 c6=true:=by decide +kernel
def k7:=[(AR,354)]
lemma b7:k7.all z4=true:=by decide +kernel
def GI:=[(AR,98),(AR,290),(AR,156),(AR,388)]
def c8a:Y (Y i0):=[[(0x251122313,400,1,4),(0x221132213,371,3,0x320),(0x221132312,88,1,0)],[(0x152142212,1003,10,0x30002)],[(0x313311134,63,2,0)],[(0x112233123,234,2,0x60)]]
lemma b8a:gK GI c8a=true:=by decide +kernel
def GH:=[(AR,480),(AR,224),(AR,352),(AR,416)]
def c8b:Y (Y i0):=[[],[(0x211122223,742,3,0x320),(0x211122322,164,1,0)],[(0x151132222,902,3,0x320)],[(0x112132222,2006,10,0x30002)]]
lemma b8b:gK GH c8b=true:=by decide +kernel
def k9:=[(Fr,432),(Fr,480)]
lemma b9a:(k9.take 1).all z4=true:=by decide +kernel
lemma b9b:(k9.drop 1).all z4=true:=by decide +kernel
lemma b9:k9.all z4=true:=w5 1 b9a b9b
def GR:=[(E7,284),(E7,496),(E7,240),(E7,480),(pj,26),(pj,10),(pj,66)]
def c10:Y (Y i0):=[[(0x133311134,255,2,0)],[],[],[],[(0x33311313,31,2,0)],[(0x22221213,62,2,0x60)],[(0x21222212,76,1,0)]]
lemma b10:gK GR c10=true:=by decide +kernel
def GQ:=[(pj,28),(pj,140),(pj,12),(pj,100)]
def c11:Y (Y i0):=[[(0x33311133,127,2,0)],[],[(0x22221123,230,2,0x60)],[]]
lemma b11:gK GQ c11=true:=by decide +kernel
def Es:=[(pj,164),(pj,68),(pj,136),(pj,224)]
def G2:Y (Y i0):=[[],[(0x21222122,292,1,0)],[(0x12221222,204,2,0x60)],[]]
lemma Gy:gK Es G2=true:=by decide +kernel
def Er:=[(pj,96),(zN,14),(zN,262),(zN,28)]
def G1:Y (Y i0):=[[(0x21122222,460,3,0x430)],[(0x222261114,63,1,6),(0x223221113,57,1,0)],[(0x122252114,255,1,6),(0x124242113,156,1,0)],[(0x222211123,225,1,0)]]
lemma Gx:gK Er G1=true:=by decide +kernel
def Eq:=[(zN,404),(zN,148),(zN,276),(zN,496)]
def G0:Y (Y i0):=[[(0x114313133,178,1,0)],[(0x213212122,98,1,0)],[(0x123212123,610,1,0)],[]]
lemma Gw:gK Eq G0=true:=by decide +kernel
def Ep:=[(zN,240),(zN,368),(zN,432),(zN,464)]
def FZ:Y (Y i0):=[[],[(0x131113333,180,1,0)],[],[(0x111313333,172,1,0)]]
lemma Gv:gK Ep FZ=true:=by decide +kernel
def EX:=[(zN,480),(lq,26),(lq,138),(lq,18),(lq,162),(lq,34)]
def FY:Y (Y i0):=[[],[(0x33311313,31,2,0)],[(0x13331313,127,2,0)],[(0x22213213,91,2,0x20)],[],[(0x22123212,445,8,0x42)]]
lemma Gu:gK (EX.take 3) (FY.take 3)=true:=by decide +kernel
lemma Gt:gK (EX.drop 3) (FY.drop 3)=true:=by decide +kernel
lemma b14:gK EX FY=true:=j9 3 rfl Gu Gt
def EW:=[(lq,130),(lq,20),(lq,100)]
def FX:Y (Y i0):=[[(0x12222212,268,1,0)],[(0x22213122,84,1,0)],[]]
lemma Gs:gK (EW.take 2) (FX.take 2)=true:=by decide +kernel
lemma Gr:gK (EW.drop 2) (FX.drop 2)=true:=by decide +kernel
lemma b15:gK EW FX=true:=j9 2 rfl Gs Gr
def EV:=[(lq,164),(lq,36),(lq,196)]
def FW:Y (Y i0):=[[],[(0x22123122,445,8,0x41)],[]]
lemma Gq:gK (EV.take 2) (FW.take 2)=true:=by decide +kernel
lemma Gp:gK (EV.drop 2) (FW.drop 2)=true:=by decide +kernel
lemma b16:gK EV FW=true:=j9 2 rfl Gq Gp
def GP:=[(lq,68),(lq,132),(lq,24),(lq,200),(lq,72),(lq,136)]
def c17:Y (Y i0):=[[(0x21222122,446,8,0x43)],[(0x12222122,276,1,0)],[(0x22211223,107,2,0x20)],[],[(0x21221222,446,8,0x42)],[(0x12221223,299,2,0x20)]]
lemma b17:gK GP c17=true:=by decide +kernel
def EU:=[(lq,224),(xE,22),(xE,134),(xE,50)]
def FV:Y (Y i0):=[[],[(0x222214114,255,1,6),(0x223212113,153,1,0)],[(0x212233114,255,1,6),(0x214232113,156,1,0)],[(0x233112313,208,1,3),(0x232114312,280,1,0)]]
lemma Go:gK (EU.take 1) (FV.take 1)=true:=by decide +kernel
lemma Gn:gK (EU.drop 1) (FV.drop 1)=true:=by decide +kernel
lemma b18:gK EU FV=true:=j9 1 rfl Go Gn
def Eo:=[(xE,162),(xE,28),(xE,140),(xE,276)]
def FU:Y (Y i0):=[[(0x214122213,208,1,3),(0x212123212,280,1,0)],[(0x222211123,225,1,0)],[(0x213231123,226,1,0)],[(0x122214123,885,5,0x11106),(0x123212122,578,1,0)]]
lemma Gm:gK Eo FU=true:=by decide +kernel
def En:=[(xE,388),(xE,368),(xE,112),(xE,304)]
def FT:Y (Y i0):=[[(0x112233123,617,2,0x60),(0x114232122,584,1,0)],[],[(0x231113223,867,3,0x210),(0x221113322,584,1,0)],[(0x133112322,800,1,3),(0x132114222,1959,11,0x20001)]]
lemma Gl:gK En FT=true:=by decide +kernel
def Em:=[(xE,336),(xE,480),(xE,224),(xE,352)]
def FR:Y (Y i0):=[[(0x131213223,867,3,0x210),(0x121213322,584,1,0)],[],[(0x211122222,584,1,0)],[(0x131122322,416,1,3),(0x121123222,451,3,0x210)]]
lemma Gk:gK Em FR=true:=by decide +kernel
def El:=[(xE,416),(xE,448),(xg,26),(xg,74)]
def FQ:Y (Y i0):=[[(0x114122222,800,1,3)],[(0x111232222,584,1,0)],[(0x33311313,127,2,0)],[(0x31331313,127,2,0)]]
lemma Gj:gK El FQ=true:=by decide +kernel
def Ek:=[(xg,50),(xg,18),(xg,98),(xg,66)]
def FP:Y (Y i0):=[[],[(0x22213213,283,2,0x20)],[],[(0x21222212,268,1,0)]]
lemma Gi:gK Ek FP=true:=by decide +kernel
def Ej:=[(xg,20),(xg,68),(xg,152),(xg,24)]
def FO:Y (Y i0):=[[(0x22213122,84,1,0)],[(0x21222122,84,1,0)],[],[(0x22211223,395,2,0x20)]]
lemma Gh:gK Ej FO=true:=by decide +kernel
def ET:=[(xg,200),(xg,72),(xg,176),(xg,48),(xg,144)]
def FN:Y (Y i0):=[[],[(0x21221223,395,2,0x20)],[],[(0x22113222,947,8,0x22222210)],[(0x12212222,998,8,0x22222230)]]
lemma Gg:gK (ET.take 2) (FN.take 2)=true:=by decide +kernel
lemma Gf:gK (ET.drop 2) (FN.drop 2)=true:=by decide +kernel
lemma b22:gK ET FN=true:=j9 2 rfl Gg Gf
def Ei:=[(xg,224),(xg,96),(xg,192),(uy,6),(uy,10),(uy,130)]
def F1:Y (Y i0):=[[],[(0x21122222,947,8,0x22222210)],[],[(0x22232114,127,1,6),(0x24232112,28,1,0)],[(0x23231212,74,1,0)],[(0x12232212,89,2,0x60)]]
lemma Ge:gK (Ei.take 3) (F1.take 3)=true:=by decide +kernel
lemma Gd:gK ((Ei.drop 3).take 2) ((F1.drop 3).take 2)=true:=by decide +kernel
lemma Gc:gK ((Ei.drop 3).drop 2) ((F1.drop 3).drop 2)=true:=by decide +kernel
lemma b23:gK Ei F1=true:=j9 3 rfl Ge (j9 2 rfl Gd Gc)
def GO:=[(uy,52),(uy,20),(uy,88),(uy,24)]
def c24:Y (Y i0):=[[],[(0x23212122,98,1,0)],[(0x31311333,127,2,0)],[(0x22211222,290,1,0)]]
lemma b24:gK GO c24=true:=by decide +kernel
def GN:=[(uy,240),(uy,112)]
lemma b25:GN.all z4=true:=by decide +kernel
def GM:=[(uy,176)]
lemma D1:y8 uy 176=[[(6,3)],[]]:=by decide +kernel
lemma EI:uQ uy 176 [(6,3)] (nV ((List.range 8).map (hC 8 176 [(6,3)])) (tj 8 (kW uy true) (kW uy false) 176))=true:=by decide +kernel
lemma EH:uQ uy 176 [] (nV ((List.range 8).map (hC 8 176 [])) (tj 8 (kW uy true) (kW uy false) 176))=true:=by decide +kernel
lemma b26:GM.all z4=true:=xn D1 EI EH
def Eh:=[(uy,48),(uy,208),(uy,144),(uy,224)]
def FM:Y (Y i0):=[[(0x23112222,1894,8,0x33333320)],[(0x11313333,383,8,0x21)],[(0x13212222,1747,4,0x3210)],[]]
lemma Gb:gK Eh FM=true:=by decide +kernel
def Eg:=[(uy,96),([(0,1),(4,4)],480),([(0,1),(3,3)],284),(Cf,26)]
def FL:Y (Y i0):=[[(0x21122223,992,2,0x32)],[],[(0x133311133,255,1,5)],[(0x33311313,63,1,5)]]
lemma Ga:gK Eg FL=true:=by decide +kernel
def Ef:=[(Cf,140),(Cf,12),(Cf,196),(Cf,152)]
def FK:Y (Y i0):=[[],[(0x22321122,491,4,0x5410)],[],[]]
lemma G9:gK Ef FK=true:=by decide +kernel
def Ee:=[(Cf,144),(Cf,224),(E6,21),(E6,28)]
def FJ:Y (Y i0):=[[(0x12312222,632,2,0x21)],[],[(0x222312121,255,1,6),(0x223212121,255,2,0x55)],[(0x222411122,243,3,0x106)]]
lemma G8:gK Ee FJ=true:=by decide +kernel
def Ed:=[(E6,276),(E6,464),(Ce,21),(Ce,273)]
def FI:Y (Y i0):=[[(0x122412122,894,4,0x1630),(0x123212122,1023,2,0x55)],[],[(0x222314121,255,1,6),(0x223212121,255,2,0x55)],[(0x133214221,503,14,0x55555255555521)]]
lemma G7:gK Ed FI=true:=by decide +kernel
def Ec:=[(Ce,22),(Ce,274),(Ce,28),(Ce,336)]
def FH:Y (Y i0):=[[(0x222414112,255,1,6),(0x223312112,255,1,5)],[(0x133214212,511,2,0x55),(0x133312212,137,1,3)],[(0x222311122,255,1,5)],[(0x131213222,881,3,0x521)]]
lemma G6:gK Ec FH=true:=by decide +kernel
def GK:=[(Ce,480),(E5,5),(E5,6),(E5,138),(E5,224),(yE,25),(yE,145),(yE,17)]
def c30:Y (Y i0):=[[],[(0x32242121,247,8,0x55555513)],[(0x32342112,251,4,0x6530)],[],[],[],[],[(0x22212221,505,8,0x22222235)]]
lemma b30:gK GK c30=true:=by decide +kernel
def Eb:=[(yE,26),(yE,74),(yE,146),(yE,18)]
def FG:Y (Y i0):=[[(0x33311313,127,1,5)],[],[],[(0x22312212,348,2,0x52)]]
lemma G5:gK Eb FG=true:=by decide +kernel
def Ea:=[(yE,194),(yE,20),(yE,24),(yE,72)]
def FF:Y (Y i0):=[[],[(0x22212122,88,1,5)],[(0x22311222,440,2,0x52)],[(0x31421222,327,2,0x20)]]
lemma G3:gK Ea FF=true:=by decide +kernel
def GJ:=[(yE,144),(yE,224),(yE,96),(yE,192)]
def c32:Y (Y i0):=[[(0x12212222,859,8,0x22222215)],[],[(0x31122222,167,2,0x21)],[(0x11322222,647,2,0x20)]]
lemma b32:gK GJ c32=true:=by decide +kernel
def mm:Y (Y aF):=[[H1 1 10,H1 1 16,H3 3 4 251,H3 10 32 222,H3 18 128 126,H3 25 64 191],[H1 1 26,H3 3 4 251,H3 10 32 222,H3 18 128 126,H3 25 64 191],[H3 3 4 251,H3 18 128 126,H3 25 64 191,H3 26 33 222],[H3 3 4 251,H3 10 32 222,H3 25 64 191,H3 26 129 126],[H1 1 16,H3 3 4 251,H3 10 33 222,H3 18 128 126,H3 25 64 191],[H3 3 4 251,H3 10 33 222,H3 18 129 126,H3 25 64 191],[H1 1 16,H3 3 4 251,H3 10 32 222,H3 25 64 191,H3 26 129 126],[H3 3 4 251,H3 25 64 191,H3 26 33 222,H3 26 129 126],[H1 1 10,H3 3 4 251,H3 18 128 126,H3 25 64 191,H3 26 33 222],[H1 1 10,H3 3 4 251,H3 10 32 222,H3 18 129 126,H3 25 64 191],[H1 1 8,H1 1 18,H3 3 4 251,H3 10 32 222,H3 18 128 126,H3 25 64 191],[H1 1 18,H3 3 4 251,H3 10 33 222,H3 18 128 126,H3 25 64 191],[H1 1 18,H3 3 4 251,H3 10 32 222,H3 25 64 191,H3 26 129 126],[H1 1 8,H3 3 4 251,H3 18 128 126,H3 25 64 191,H3 26 33 222],[H1 1 8,H3 3 4 251,H3 10 32 222,H3 18 129 126,H3 25 64 191],[H1 1 2,H1 1 24,H3 3 4 251,H3 10 32 222,H3 18 128 126,H3 25 64 191],[H1 1 24,H3 3 4 251,H3 10 33 222,H3 18 128 126,H3 25 64 191],[H3 3 4 251,H3 10 33 222,H3 25 64 191,H3 26 129 126],[H1 1 24,H3 3 4 251,H3 10 32 222,H3 18 129 126,H3 25 64 191],[H3 3 4 251,H3 18 129 126,H3 25 64 191,H3 26 33 222],[H1 1 2,H3 3 4 251,H3 18 128 126,H3 25 64 191,H3 26 33 222],[H1 1 2,H3 3 4 251,H3 10 32 222,H3 25 64 191,H3 26 129 126]]
lemma Ap:(BN pj 228 []).all (λq=>mm.contains q)=true:=by decide +kernel
def za:Y (Nat×Nat):=[(0,2),(2,1),(3,1),(4,1),(5,1),(6,8),(14,8)]
lemma Bk:us pj 228=[[]]:=by decide +kernel
lemma Bl:mm=(za.map λp=>(mm.drop p.1).take p.2).flatten:=by decide +kernel
lemma CA:jO pj 228 ((mm.drop 0).take 2)=true:=by decide +kernel
def DN:=mm.getD 2 []
def ED:Co:=[[0,4,5],[1],[2],[3]]
lemma Am:v9 pj 228 2 mm DN ED=true:=by decide +kernel
lemma DB:vn pj 228 DN ED 0=true:=by decide +kernel
lemma DA:vn pj 228 DN ED 1=true:=by decide +kernel
lemma Dz:vn pj 228 DN ED 2=true:=by decide +kernel
lemma Dy:vn pj 228 DN ED 3=true:=by decide +kernel
lemma Cz:jO pj 228 ((mm.drop 2).take 1)=true:=by
 apply pt Am;intro k z;change k<4 at z
 match k,z with | 0,_=>exact DB | 1,_=>exact DA | 2,_=>exact Dz | 3,_=>exact Dy | _ + 4,z=>omega
def DM:=mm.getD 3 []
def EC:Co:=[[0,4,5],[1],[2],[3]]
lemma Al:v9 pj 228 3 mm DM EC=true:=by decide +kernel
lemma Dx:vn pj 228 DM EC 0=true:=by decide +kernel
lemma Dw:vn pj 228 DM EC 1=true:=by decide +kernel
lemma Dv:vn pj 228 DM EC 2=true:=by decide +kernel
lemma Du:vn pj 228 DM EC 3=true:=by decide +kernel
lemma Cy:jO pj 228 ((mm.drop 3).take 1)=true:=by
 apply pt Al;intro k z;change k<4 at z
 match k,z with | 0,_=>exact Dx | 1,_=>exact Dw | 2,_=>exact Dv | 3,_=>exact Du | _ + 4,z=>omega
lemma Cx:jO pj 228 ((mm.drop 4).take 1)=true:=by decide +kernel
lemma Cw:jO pj 228 ((mm.drop 5).take 1)=true:=by decide +kernel
lemma Cv:jO pj 228 ((mm.drop 6).take 8)=true:=by decide +kernel
lemma Cu:jO pj 228 ((mm.drop 14).take 8)=true:=by decide +kernel
lemma Ct {N:Nat}{D:au N}{S:D.aA}(K:aD S)(z:S.bU≤6)(w:K.bq=pj)(x:K.bo.bi=228):False:=by apply AA K z w x Bk Ap Bl;intro p y;simp only[za,f7,eG,or_false] at y;rcases y with rfl|rfl|rfl|rfl|rfl|rfl|rfl;{exact CA};{exact Cz};{exact Cy};{exact Cx};{exact Cw};{exact Cv};{exact Cu}
def CT:=[(pj,228)]
def iS:Y (Y aF):=[[H1 1 10,H1 1 16,H2 4 11 251,H3 17 128 119,H3 18 64 190,H3 24 32 222],[H1 1 26,H2 4 11 251,H3 17 128 119,H3 18 64 190,H3 24 32 222],[H2 4 11 251,H3 17 128 119,H3 24 32 222,H3 26 65 190],[H2 4 11 251,H3 17 128 119,H3 18 64 190,H3 26 33 222],[H1 1 16,H2 4 11 251,H3 17 128 119,H3 24 32 222,H3 26 65 190],[H2 4 11 251,H3 17 128 119,H3 24 33 222,H3 26 65 190],[H1 1 16,H2 4 11 251,H3 17 128 119,H3 18 64 190,H3 26 33 222],[H2 4 11 251,H3 17 128 119,H3 18 65 190,H3 26 33 222],[H1 1 10,H2 4 11 251,H3 17 128 119,H3 18 65 190,H3 24 32 222],[H1 1 10,H2 4 11 251,H3 17 128 119,H3 18 64 190,H3 24 33 222],[H1 1 8,H1 1 18,H2 4 11 251,H3 17 128 119,H3 18 64 190,H3 24 32 222],[H1 1 18,H2 4 11 251,H3 17 136 119,H3 18 64 190,H3 24 32 222],[H2 4 11 251,H3 17 136 119,H3 18 65 190,H3 24 32 222],[H2 4 11 251,H3 17 136 119,H3 18 64 190,H3 26 33 222],[H1 1 18,H2 4 11 251,H3 17 128 119,H3 24 32 222,H3 26 65 190],[H2 4 11 251,H3 17 128 119,H3 26 33 222,H3 26 65 190],[H1 1 18,H2 4 11 251,H3 17 128 119,H3 18 64 190,H3 24 33 222],[H2 4 11 251,H3 17 128 119,H3 18 65 190,H3 24 33 222],[H1 1 8,H2 4 11 251,H3 17 128 119,H3 18 65 190,H3 24 32 222],[H1 1 8,H2 4 11 251,H3 17 128 119,H3 18 64 190,H3 26 33 222],[H1 1 2,H1 1 24,H2 4 11 251,H3 17 128 119,H3 18 64 190,H3 24 32 222],[H1 1 24,H2 4 11 251,H3 17 128 119,H3 18 65 190,H3 24 32 222],[H1 1 24,H2 4 11 251,H3 17 128 119,H3 18 64 190,H3 26 33 222],[H1 1 2,H2 4 11 251,H3 17 128 119,H3 24 32 222,H3 26 65 190],[H1 1 2,H2 4 11 251,H3 17 128 119,H3 18 64 190,H3 24 33 222],[H1 1 2,H1 1 16,H2 4 11 251,H3 17 136 119,H3 18 64 190,H3 24 32 222],[H1 1 16,H2 4 11 251,H3 17 136 119,H3 18 65 190,H3 24 32 222],[H2 4 11 251,H3 17 136 119,H3 18 65 190,H3 24 33 222],[H1 1 16,H2 4 11 251,H3 17 136 119,H3 18 64 190,H3 26 33 222],[H2 4 11 251,H3 17 136 119,H3 18 65 190,H3 26 33 222],[H1 1 2,H2 4 11 251,H3 17 136 119,H3 18 65 190,H3 24 32 222],[H1 1 2,H2 4 11 251,H3 17 136 119,H3 18 64 190,H3 24 33 222]]
lemma zw:(BN lq 228 []).all (λq=>iS.contains q)=true:=by decide +kernel
def xQ:Y (Nat×Nat):=[(0,2),(2,1),(3,1),(4,8),(12,1),(13,4),(17,1),(18,7),(25,7)]
lemma An:us lq 228=[[]]:=by decide +kernel
lemma Ao:iS=(xQ.map λp=>(iS.drop p.1).take p.2).flatten:=by decide +kernel
lemma Bv:jO lq 228 ((iS.drop 0).take 2)=true:=by decide +kernel
def DL:=iS.getD 2 []
def EA:Co:=[[0,4,5],[1],[2],[3]]
lemma zv:v9 lq 228 2 iS DL EA=true:=by decide +kernel
lemma Dt:vn lq 228 DL EA 0=true:=by decide +kernel
lemma Ds:vn lq 228 DL EA 1=true:=by decide +kernel
lemma Dr:vn lq 228 DL EA 2=true:=by decide +kernel
lemma Dq:vn lq 228 DL EA 3=true:=by decide +kernel
lemma Bu:jO lq 228 ((iS.drop 2).take 1)=true:=by
 apply pt zv;intro k z;change k<4 at z
 match k,z with | 0,_=>exact Dt | 1,_=>exact Ds | 2,_=>exact Dr | 3,_=>exact Dq | _ + 4,z=>omega
def DK:=iS.getD 3 []
def Ez:Co:=[[0,4,5],[1],[2],[3]]
lemma zu:v9 lq 228 3 iS DK Ez=true:=by decide +kernel
lemma Dp:vn lq 228 DK Ez 0=true:=by decide +kernel
lemma Do:vn lq 228 DK Ez 1=true:=by decide +kernel
lemma Dn:vn lq 228 DK Ez 2=true:=by decide +kernel
lemma Dm:vn lq 228 DK Ez 3=true:=by decide +kernel
lemma Bt:jO lq 228 ((iS.drop 3).take 1)=true:=by
 apply pt zu;intro k z;change k<4 at z
 match k,z with | 0,_=>exact Dp | 1,_=>exact Do | 2,_=>exact Dn | 3,_=>exact Dm | _ + 4,z=>omega
lemma Bs:jO lq 228 ((iS.drop 4).take 8)=true:=by decide +kernel
def DJ:=iS.getD 12 []
def Ey:Co:=[[0,4,5],[1],[2],[3]]
lemma zt:v9 lq 228 12 iS DJ Ey=true:=by decide +kernel
lemma Dl:vn lq 228 DJ Ey 0=true:=by decide +kernel
lemma Dk:vn lq 228 DJ Ey 1=true:=by decide +kernel
lemma Dj:vn lq 228 DJ Ey 2=true:=by decide +kernel
lemma Di:vn lq 228 DJ Ey 3=true:=by decide +kernel
lemma Br:jO lq 228 ((iS.drop 12).take 1)=true:=by
 apply pt zt;intro k z;change k<4 at z
 match k,z with | 0,_=>exact Dl | 1,_=>exact Dk | 2,_=>exact Dj | 3,_=>exact Di | _ + 4,z=>omega
lemma Bq:jO lq 228 ((iS.drop 13).take 4)=true:=by decide +kernel
lemma Bp:jO lq 228 ((iS.drop 17).take 1)=true:=by decide +kernel
lemma Bo:jO lq 228 ((iS.drop 18).take 7)=true:=by decide +kernel
lemma Bn:jO lq 228 ((iS.drop 25).take 7)=true:=by decide +kernel
lemma Bm {N:Nat}{D:au N}{S:D.aA}(K:aD S)(z:S.bU≤6)(w:K.bq=lq)(x:K.bo.bi=228):False:=by apply AA K z w x An zw Ao;intro p y;simp only[xQ,f7,eG,or_false] at y;rcases y with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl;{exact Bv};{exact Bu};{exact Bt};{exact Bs};{exact Br};{exact Bq};{exact Bp};{exact Bo};{exact Bn}
def AT:=[(lq,228)]
def sR (r:Fin 5):Fin 5:=match r.val with|1=>⟨2,by decide⟩|2=>⟨1,by decide⟩|_=>r
def sC (c:Fin 6):Fin 6:=match c.val with|1=>⟨4,by decide⟩|4=>⟨1,by decide⟩|_=>c
def sW (v:Fin 11):Fin 11:=if h:v.val<5 then fJ 6 (sR ⟨v.val,h⟩) else fU 5 (sC ⟨v.val-5,by omega⟩)
def DG (v:Nat):Nat:=if v==1 then 2 else if v==2 then 1 else if v==6 then 9 else if v==9 then 6 else v
lemma wX (r:Fin 5):sW (fJ 6 r)=fJ 6 (sR r):=by revert r;decide
lemma yI (c:Fin 6):sW (fU 5 c)=fU 5 (sC c):=by revert c;decide
lemma CB (v:Fin 11):(sW v).val=DG v.val:=by revert v;decide
def n6 {N:Nat}{D:au N}{S:D.aA}(K:aD S):aD S where
 bV v:=K.bV (sW v)
 bL v:=K.bL (sW v)
 bM r c:=by rw[wX,yI];have z:∀r c,qX (sR r).val (sC c).val=qX r.val c.val:=(by decide);have y:=K.bM (sR r) (sC c);rwa[z r c] at y
def wS (m:aN):aN:=(fi 5).filterMap λr=> ((fi 6).find? λc=>m.contains ((sR r).val,(sC c).val)).map λc=>(r.val,c.val)
def BQ (m:aN):Y Nat:=let z:=wS m;let y:=bI m;(List.range (bI z).length).map λq=>gV y (DG (xX z q))
def Fa (z:Y Nat)(u:Nat):Nat:=q8 z.length λq=>u.testBit (z.getD q 0)
def DE (m:aN)(u:Nat):Nat:=Fa (BQ m) u
lemma fSt {α:Type}{p:α->Bool}{l:Y α}{a:α}(h:l.find? p=some a):p a=true:=by
 induction l with
 |nil=>cases h
 |cons x w y=>
  cases z:p x with
  |true=>simp[List.find?,z] at h;subst h;exact z
  |false=>simp[List.find?,z] at h;exact y h
lemma fNf {α:Type}{p:α->Bool}{l:Y α}(h:l.find? p=none){a:α}(w:a∈l):p a=false:=by
 induction l with
 |nil=>cases w
 |cons x v u=>
  cases y:p x with
  |true=>simp[List.find?,y] at h
  |false=>simp[List.find?,y] at h;rcases f7.mp w with rfl|z;{exact y};{exact h a z}
lemma GB {N:Nat}{D:au N}{S:D.aA}(K:aD S):(n6 K).bq=wS K.bq:=by
 change Cd (D.bH ∘ (n6 K).mn) (D.bH ∘ (n6 K).col)=wS K.bq;unfold Cd wS;congr 1;funext r;unfold entryFromEnds;congr 1
 cases v:(fi 6).find? (λc=>K.bq.contains ((sR r).val,(sC c).val)) with
 |some c=>have y:((sR r).val,(sC c).val)∈K.bq:=d8.mp (fSt (p:=λc=>K.bq.contains ((sR r).val,(sC c).val)) v);have x:(D.bH ∘ (n6 K).mn) r=(D.bH ∘ (n6 K).col) c:=(by simp only[dB,aD.mn,aD.col,n6,wX,yI];exact (K.jY (sR r) (sC c)).mp y);exact qk (n6 K).jy x
 |none=>unfold jI;rw[dite_eq_right];rintro⟨c,u⟩;have y:((sR r).val,(sC c).val)∈K.bq:=(by apply (K.jY (sR r) (sC c)).mpr;simp only[dB,aD.mn,aD.col,n6,wX,yI] at u ⊢;exact u);have w:K.bq.contains ((sR r).val,(sC c).val)=true:=d8.mpr y;have z:=fNf v (List.mem_finRange c);rw[w] at z;cases z
lemma sKu {N:Nat}{D:au N}{S:D.aA}(K:aD S):(n6 K).bo.bi=DE K.bq K.bo.bi:=by apply dg;intro q;apply eP.mpr;unfold DE Fa;rw[ug];have u:(n6 K).bq=wS K.bq:=GB K;have x:(BQ K.bq).length=(bI (wS K.bq)).length:=(by simp only[BQ,eU,e5]);rw[x];by_cases s:q<(bI (wS K.bq)).length;{have o:q<(bI (n6 K).bq).length:=u▸s;let t:(n6 K).bo.bJ:=⟨q,o⟩;rw[show (n6 K).bo.bi.testBit q=(n6 K).bo.bi.testBit t.val from rfl];rw[(n6 K).bo.Ag t];let y:Fin 11:=sW ((n6 K).j7 t);have n:S.h8 ((n6 K).bo.bj t)<->S.h8 (K.bo.bj (K.qm y)):=(by unfold au.aA.h8;change 2≤D.bf (D.bH (K.bV y))<->2≤D.bf (D.bH (K.bV (K.j7 (K.qm y))));rw[K.lk y]);rw[n,<- K.bo.Ag (K.qm y)];have p:(BQ K.bq).getD q 0=gV (bI K.bq) (DG (xX (wS K.bq) q)):=(by have v:q<(BQ K.bq).length:=x.symm▸s;rw[dj _ _ v];simp only[BQ,eh,dJ]);have r:(K.qm y).val=(BQ K.bq).getD q 0:=(by rw[p];change gV (bI K.bq) y.val=_;rw[show y.val=DG ((n6 K).j7 t).val from CB _];change gV (bI K.bq) (DG (xX (n6 K).bq q))=_;rw[u]);rw[r];simp[s]};{constructor;{intro z;unfold aB.bi at z;rw[zL,dU] at z;simp only[fp,eO,List.mem_finRange,true_and] at z;obtain⟨w,_,m⟩:=z;exact absurd (by rw[<- m,<- u];exact w.isLt) s};{intro h;exact absurd h.1 s}}
def EQ (z:Y (aN×Y Nat))(m:aN):Y Nat:=(z.filter (λe=>e.1==m)).flatMap Prod.snd
lemma E4 {z:Y (aN×Y Nat)}{m:aN}{u:Nat}(h:u∈EQ z m):(m,u)∈z.flatMap (λe=>e.2.map (λx=>(e.1,x))):=by unfold EQ at h;obtain⟨e,s,t⟩:=ef.mp h;obtain⟨v,w⟩:=eO.mp s;have y:e.1=m:=fT.mp w;exact ef.mpr ⟨e,v,fp.mpr ⟨u,t,by rw[y]⟩⟩
def GG:Y (aN×Nat):=[k0,k1,k2,k3,k4,k5,k6,k7,GI,GH,k9,GR,GQ,Es,Er,Eq,Ep,EX,EW,EV,GP,EU,Eo,En,Em,El,Ek,Ej,ET,Ei,GO,GN,GM,Eh,Eg,Ef,Ee,Ed,Ec,GK,Eb,Ea,GJ,CT,AT].flatten
def Fv:Y (aN×Y Nat):=[([],[1744]),([(4,5)],[705]),([(3,3),(4,1)],[450]),([(3,3),(4,5)],[450]),([(2,1),(4,5)],[480]),([(2,3)],[976]),([(2,3),(4,2)],[450]),([(2,3),(4,4)],[450]),([(2,5)],[720]),(m9,[322,480]),(Ft,[340,464]),(EP,[129,140,196]),(Fs,[273,480]),(E8,[5,129,208,224]),(AS,[25,145,17,193,65,20,24,144,224,96]),([(0,0)],[992]),(EO,[418,452,480]),(AR,[262,354,98,290,156,388,480,224,352,416]),(Fr,[432,480]),(E7,[284,496,240,480]),(pj,[26,10,66,28,140,12,100,164,68,136,224,96]),(zN,[14,262,28,404,148,276,496,240,368,432,464,480]),(lq,[26,138,18,162,34,130,20,100,164,36,196,68,132,24,200,72,136,224]),(xE,[22,134,50,162,28,140,276,388,368,112,304,336,480,224,352,416,448]),(xg,[26,74,50,18,98,66,20,68,152,24,200,72,176,48,144,224,96,192]),(uy,[6,10,130,52,20,88,24,240,112,176,48,208,144,224,96]),([(0,1),(4,4)],[480]),([(0,1),(3,3)],[284]),(Cf,[26,140,12,196,152,144,224]),(E6,[21,28,276,464]),(Ce,[21,273,22,274,28,336,480]),(E5,[5,6,138,224]),(yE,[25,145,17,26,74,146,18,194,20,24,72,144,224,96,192]),(pj,[228]),(lq,[228])]
lemma E9:Fv.flatMap (λe=>e.2.map (λx=>(e.1,x)))=GG:=by decide +kernel
lemma rSC:rZ.all (λr=> r.cG.isEmpty||(let x:=EQ Fv r.bq;let y:=EQ Fv (wS r.bq);let z:=BQ r.bq;r.cG.all λu=>x.contains u||y.contains (Fa z u)))=true:=by decide +kernel
lemma nkT {N:Nat}{D:au N}{S:D.aA}(K:aD S)(u:S.bU≤6)(h:(K.bq,K.bo.bi)∈[CT,AT].flatten):False:=by rcases eQ.mp h with a|b;{simp only[CT,dG,Prod.mk.injEq] at a;exact Ct K u a.1 a.2};{simp only[e0,List.flatten_nil,eT,AT,dG,Prod.mk.injEq] at b;exact Bm K u b.1 b.2}
lemma E3 {N:Nat}{D:au N}{S:D.aA}(K:aD S)(u:S.bU≤6){y:Y (aN×Nat)}{z:Y (Y (aN×Nat))}(w:y.all z4=true)(x:(K.bq,K.bo.bi)∈z.flatten->False)(h:(K.bq,K.bo.bi)∈(y::z).flatten):False:=by
 rcases eQ.mp h with a|b;. exact cN K u w a
 . exact x b
lemma GE {N:Nat}{D:au N}{S:D.aA}(K:aD S)(u:S.bU≤6)(z:(K.bq,K.bo.bi)∈GG):False:=(iN K u b0 (iN K u b1 (iN K u b2 (iN K u b3 (iN K u b4 (E3 K u b5 (iN K u b6 (E3 K u b7 (iN K u b8a (iN K u b8b (E3 K u b9 (iN K u b10 (iN K u b11 (iN K u Gy (iN K u Gx (iN K u Gw (iN K u Gv (iN K u b14 (iN K u b15 (iN K u b16 (iN K u b17 (iN K u b18 (iN K u Gm (iN K u Gl (iN K u Gk (iN K u Gj (iN K u Gi (iN K u Gh (iN K u b22 (iN K u b23 (iN K u b24 (E3 K u b25 (E3 K u b26 (iN K u Gb (iN K u Ga (iN K u G9 (iN K u G8 (iN K u G7 (iN K u G6 (iN K u b30 (iN K u G5 (iN K u G3 (iN K u b32 (nkT K u)))))))))))))))))))))))))))))))))))))))))))) z
lemma noSmall {N:Nat}{D:au N}{S:D.aA}(K:aD S)(y:S.bU≤6)(n:(K.bq,K.bo.bi)∈DY):False:=by
 obtain⟨r,j,l⟩:=ef.mp n;obtain⟨u,m,z⟩:=fp.mp l;have t:r.bq=K.bq:=fZ Prod.fst z;have v:u=K.bo.bi:=fZ Prod.snd z;have x:=e8.mp rSC r j;have k:r.cG.isEmpty=false:=(by cases i:r.cG with|nil=>rw[i] at m;cases m|cons _ _=>rfl);rw[eN,k] at x;rcases x with o|w;{cases o}
 . dsimp only at w;have p:=e8.mp w u m;rcases dw.mp p with g|h;{have q:=E4 (d8.mp g);rw[E9,t,v] at q;exact GE K y q};{have s:=E4 (d8.mp h);rw[E9,t,v] at s;exact GE (n6 K) y (by rw[sKu,GB];exact s)}
end Target.a7
namespace Target
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open G4.a8 ak Finset
abbrev Table (i j:Fin 6):Bool:=Nat.testBit 10415329772 (6*i.val+j.val)
lemma raw_iff {C:GZ}{y:Monotone2 C}{z:m7 12 C}{w:jt 12 C}:w∈(hK 12 C y z).bS<->w.val<12:=by
 change w∈univ.filter (λx:jt 12 C=>x.val<12)<->_
 simp
lemma xh {C:GZ}{y:Monotone2 C}{z:m7 12 C}(v:Fin 12):iE C v∈(hK 12 C y z).bS:=raw_iff.mpr v.isLt
lemma s6 {C:GZ}{y:Monotone2 C}{z:m7 12 C}:(hK 12 C y z).bS.card=12:=by have e:(hK 12 C y z).bS=(univ:O (Fin 12)).image (iE C):=(by ext w;rw[raw_iff,gf];simp only[gm,true_and];exact⟨λh=>⟨⟨w.val,h⟩,g1 rfl⟩,λ⟨v,eq⟩=>eq▸v.isLt⟩);rw[e,gp];{simp};{exact λ_ _ eq=>g1 (fZ (λw:jt 12 C=>w.val) eq)}
def qr:GY 36:=10415329772
def gS:Y (GY 36):=[63,4032,258048,16515072,1056964608,67645734912, 1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def rO (p:Fin 36)(i:Fin 12):Bool:=decide (i.val=p.val/6\/i.val=6+p.val % 6)
def sample (r c:Fin 6):Fin 36:=⟨6*r.val+c.val,by omega⟩
lemma zb:∀(r c:Fin 6),G4.ar.hN (sample r c).val qr=Table r c:=by decide +kernel
lemma uG:∀(r c:Fin 6),List.ofFn (rO (sample r c))=oneEach r c:=by decide +kernel
lemma zC:∀p:Fin 36,gS.map (G4.ar.hN p.val)=List.ofFn (rO p):=by decide +kernel
lemma yH (p:Fin 36):∃(r c:Fin 6),sample r c=p:=by let r:Fin 6:=⟨p.val/6,by omega⟩;let c:Fin 6:=⟨p.val % 6,by omega⟩;refine⟨r,c,g1 ?_⟩;change 6*(p.val/6)+p.val % 6=p.val;omega
lemma oj {C:GZ}:G4.ar.lC rO qr C<->Represents Table C:=by constructor;{intro z r c;have y:=z (sample r c);rwa[uG,zb] at y};{intro z p;obtain⟨r,c,rfl⟩:=yH p;rw[uG,zb];exact z r c}
lemma CO {C:GZ}(h:Monotone2 C)(z:Represents Table C):∃D:GZ,Monotone2 D/\Represents Table D/\D.size≤C.size/\m7 12 D/\D.output+1=12+D.size/\∀E:GZ,Monotone2 E->Represents Table E->D.size≤E.size:=by
 obtain⟨D,v,w,y,x,last,u⟩:=
  G4.ar.sf rO gS (by decide +kernel) zC qr
   (by decide +kernel) h (oj.mpr z)
 exact⟨D,v,oj.mp w,y,x,last,
  λE hm hr=>u E hm (oj.mpr hr)⟩
def uc (i:Fin 5):Fin 6:=([0,1,2,3,5]:Y (Fin 6)).getD i.val 0
def uX (i:Fin 6):Fin 6:=([0,1,2,3,4,5]:Y (Fin 6)).getD i.val 0
def lm (v:Fin 11):Fin 12:=
 if h:v.val<5 then fJ 6 (uc ⟨v.val,h⟩)
 else fU 6 (uX ⟨v.val-5,by have:=v.isLt;omega⟩)
lemma vH (r:Fin 5):lm (fJ 6 r)=fJ 6 (uc r):=by simp[lm,r.isLt]
lemma vI (c:Fin 6):lm (fU 5 c)=fU 6 (uX c):=by simp[lm]
lemma rm:∀(r:Fin 5) (c:Fin 6),Table (uc r) (uX c)=qX r.val c.val:=by decide +kernel
set_option maxHeartbeats 800000 in
lemma lower {C:GZ}(p:Monotone2 C)(o:Represents Table C):18≤C.size:=by
 obtain⟨D,x,y,size,z,last,u⟩:=CO p o
 have gL:∀w<12+D.size,w≠D.output->∃j<D.gates.length,w∈(gateAt D j).inputs:=by
  refine al.qd x z last (P:=Represents Table) ?_ ?_ ?_
  . exact al.yq x z (by omega) y
     (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  . intro E q r c;exact (q _ (by simp[oneEach])).symm.trans (y r c)
  . intro E m _ _ l;exact u E m l
 let S:=Ai x z last gL y (by decide +kernel) (by decide +kernel)
 let K:aD S:={
  bV:=λv=>iE D (lm v)
  bL:=λv=>xh (lm v)
  bM:=by
   intro r c;simp only[vH,vI]
   change (hK 12 D x z).bT {qx D (uc r),hW D (uX c)}
    ⟨D.output,by omega⟩=true<->qX r.val c.val=true
   rw[j2 x z,y (uc r) (uX c),rm]
 }
 have n:¬S.bU≤6:=λh=>a7.noSmall K h (qT K h);have t:=S.c7 (by omega:0<12+D.size);rw[s6] at t;omega
end Target
namespace Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def upperCircuit:GZ:=⟨[⟨.or,[2,11]⟩,⟨.or,[1,12]⟩,⟨.or,[4,6]⟩,⟨.or,[9,12]⟩,⟨.or,[0,14]⟩,⟨.or,[9,14]⟩,⟨.or,[3,8]⟩,⟨.or,[10,16]⟩,⟨.or,[6,7]⟩,⟨.or,[1,3]⟩,⟨.and,[5,17]⟩,⟨.and,[20,21]⟩,⟨.or,[15,18]⟩,⟨.and,[13,18]⟩,⟨.and,[19,24]⟩,⟨.or,[22,23]⟩,⟨.or,[26,27]⟩,⟨.or,[25,28]⟩],29⟩
lemma upper:∃C:GZ,Monotone2 C/\NestedCover.ReadsBack 12 C/\C.size≤18/\PEqualNP.Represents.Represents (λ(i:Fin 6) (j:Fin 6)=>Nat.testBit 10415329772 (6*i.val+j.val)) C:=by refine⟨upperCircuit,?_,by decide +kernel,by decide,by decide +kernel⟩;intro g z;simp only[upperCircuit,f7,eG,or_false] at z;rcases z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp
end Witness
end
end PEqualNP.Outside.V_meta_124354__k18
theorem PEqualNP.Outside.V_meta_124354__k18 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10415329772 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10415329772 (6 * i.val + j.val)) C →
  18 ≤ C.size) := by
  exact ⟨PEqualNP.Outside.V_meta_124354__k18.Witness.upper, (fun _ mono _ rep => PEqualNP.Outside.V_meta_124354__k18.Target.lower mono rep)⟩
