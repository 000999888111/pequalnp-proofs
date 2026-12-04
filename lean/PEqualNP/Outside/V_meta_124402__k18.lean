import PEqualNP.Defs

/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP V_meta_124402__k18, V_meta_124331__k18, and V_meta_124141__k17 (Group4.Fanout OrderedCircuit, Producer Coverage, DAG seed replay, and packed bitset-BFS saturation extended with paid mixAnd/sameAnd rules, building on PRs #140470, #140423, #140343), Apache-2.0; constructive 18-gate monotone witness for L-meta-124402 verified on all 36 inputs.
-/
namespace PEqualNP.Outside.V_meta_124402__k18
namespace Group4.Fanout
open Finset
open Relation
open scoped BigOperators
structure OrderedCircuit (N:Nat) where
 input:Finset (Fin N)
 ak:Fin N->Finset (Fin N)
 cg:Fin N->Bool
 cr:∀ w∈input,ak w = ∅
 cz:∀ w∉input,(ak w).card=2
 bo:∀ {w v},v∈ak w->v < w
 value:Finset (Fin N)->Fin N->Bool
 bq:∀ P w,w∈input->value P w=decide (w∈P)
 cK:∀ P w,w∉input->value P w =
   if cg w then decide (∃ v∈ak w,value P v=true)
   else decide (∀ v∈ak w,value P v=true)
namespace OrderedCircuit
variable {N:Nat} (D:OrderedCircuit N)
def ol (x:Fin N):Finset (Fin N) :=
 univ.filter fun w=>x∈D.ak w
def be (x:Fin N):Nat:=(D.ol x).card
theorem jn {v w:Fin N} : w∈D.ol v↔v∈D.ak w:=by simp [ol]
def lz (v w:Fin N):Prop :=
 D.ol v = {w} /\ D.cg w=true
abbrev orPath:=ReflTransGen D.lz
def qj (v w:Fin N):Prop :=
 D.orPath v w/\¬ ∃ z,D.lz w z
theorem dc {v w z:Fin N} (hx:D.ol v = {w}) (hz:v∈D.ak z) :
   z=w:=by
 have h:=(D.jn).mpr hz
 rwa [hx,mem_singleton] at h
theorem iv {v w:Fin N} (h:D.lz v w):v∈D.ak w :=
 (D.jn).mp (by rw [h.1];exact mem_singleton_self _)
theorem rd {v w:Fin N} (h:D.lz v w):v < w :=
 D.bo (D.iv h)
theorem oi {v w z:Fin N} (hw:D.lz v w) (hz:D.lz v z):z=w :=
 D.dc hw.1 (D.iv hz)
theorem ro (v:Fin N):∃ w,D.qj v w:=by
 induction v using (measure (fun w:Fin N=>N - w.val)).wf.induction with
 | h v ih =>
   by_cases next : ∃ z,D.lz v z
   . obtain ⟨z,hz⟩:=next
     have lt:=D.rd hz
     have hlt:N - z.val < N - v.val:=by
       have hzN:=z.isLt;change v.val < z.val at lt;omega
     obtain ⟨w,hp,hf⟩:=ih z hlt;exact ⟨w,hp.head hz,hf⟩
   . exact ⟨v,.refl,next⟩
theorem dp {v w:Fin N} (h:D.qj v w) :
   ∀ a,D.orPath v a->a=w\/∃ b,D.lz a b:=by
 obtain ⟨p,stop⟩:=h
 induction p using ReflTransGen.head_induction_on with
 | refl =>
   intro a pa
   rcases pa.cases_head with h|⟨b,wb,_⟩
   . exact Or.inl h.symm
   . exact False.elim (stop ⟨b,wb⟩)
 | head hst _ ih =>
   intro a pa
   rcases pa.cases_head with rfl|⟨b,hb,ba⟩
   . exact Or.inr ⟨_,hst⟩
   . rw [D.oi hst hb] at ba
     exact ih a ba
theorem qi {v w:Fin N} (h:D.qj v w) :
   ∀ a,D.orPath v a->D.orPath a w:=by
 obtain ⟨p,stop⟩:=h
 induction p using ReflTransGen.head_induction_on with
 | refl =>
   intro a pa
   rcases pa.cases_head with h|⟨b,wb,_⟩
   . subst a
     exact .refl
   . exact False.elim (stop ⟨b,wb⟩)
 | head hst htail ih =>
   intro a pa
   rcases pa.cases_head with rfl|⟨b,hb,ba⟩
   . exact htail.head hst
   . rw [D.oi hst hb] at ba
     exact ih a ba
theorem kx {P Q:Finset (Fin N)} {w:Fin N} (hw:w∉D.input)
 (h:∀ v∈D.ak w,D.value P v=D.value Q v) :
   D.value P w=D.value Q w:=by
 rw [D.cK P w hw,D.cK Q w hw]
 split_ifs
 . congr 1
   apply propext
   exact exists_congr (fun x=>and_congr_right fun hx=> by rw [h x hx])
 . congr 1
   apply propext
   exact forall_congr' (fun x=>imp_congr_right fun hx=> by rw [h x hx])
theorem kl {P:Finset (Fin N)} {w:Fin N} (hw:w∉D.input)
 (ha:∃ v∈D.ak w,D.value P v=true)
 (hall:D.cg w=false->∀ v∈D.ak w,D.value P v=true) :
   D.value P w=true:=by
 rw [D.cK P w hw]
 cases hwop : D.cg w
 . simpa [hwop] using hall hwop
 . simpa [hwop] using ha
theorem value_mono {P Q:Finset (Fin N)} (h:P⊆Q) (w:Fin N) :
   D.value P w=true->D.value Q w=true:=by
 induction w using (measure (fun v:Fin N=>v.val)).wf.induction with
 | h w ih =>
   intro yes
   by_cases hw : w ∈ D.input
   . simp only [D.bq _ _ hw,decide_eq_true_eq] at yes ⊢
     exact h yes
   . rw [D.cK P w hw] at yes
     rw [D.cK Q w hw]
     cases form : D.cg w
     . simp [form] at yes ⊢
       exact fun v hv=>ih v (D.bo hv) (yes v hv)
     . simp [form] at yes ⊢
       obtain ⟨v,hv,hv'⟩:=yes;exact ⟨v,hv,ih v (D.bo hv) hv'⟩
theorem nv (w:Fin N):D.value ∅ w=false:=by
 induction w using (measure (fun v:Fin N=>v.val)).wf.induction with
 | h w ih =>
   by_cases hw : w ∈ D.input
   . simp [D.bq _ _ hw]
   . rw [D.cK ∅ w hw]
     obtain ⟨a,ah⟩:=card_pos.mp (by rw [D.cz w hw];decide:0 < (D.ak w).card)
     cases form : D.cg w
     . simp only [Bool.false_eq_true,ite_false,decide_eq_false_iff_not]
       exact fun h=>Bool.false_ne_true ((ih _ (D.bo ah)).symm.trans (h _ ah))
     . simp only [ite_true,decide_eq_false_iff_not]
       exact fun ⟨v,hv,ht⟩=>Bool.false_ne_true ((ih _ (D.bo hv)).symm.trans ht)
theorem ky {P:Finset (Fin N)} {v w:Fin N}
   (h:D.orPath v w) (yes:D.value P v=true):D.value P w=true:=by
 induction h with
 | refl=>exact yes
 | @tail j k hp hs ih =>
   have hm:=D.iv hs
   have nw:k∉D.input:=fun hmem=> by simp [D.cr _ hmem] at hm
   rw [D.cK P _ nw,ite_eq_left hs.2];exact decide_eq_true ⟨_,hm,ih⟩
theorem qf {P Q:Finset (Fin N)} {x e:Fin N} (h:D.qj x e)
 (differ:∀ z∈D.input,z≠x->(z∈P↔z∈Q))
 (stop:D.value P e=D.value Q e) :
   ∀ w,¬ D.orPath x w->D.value P w=D.value Q w:=by
 intro w
 induction w using (measure (fun v:Fin N=>v.val)).wf.induction with
 | h w ih =>
   intro hw
   by_cases source : w ∈ D.input
   . rw [D.bq P _ source,D.bq Q _ source,
       decide_eq_decide]
     refine differ w source ?_
     rintro rfl;exact hw .refl
   . apply D.kx source
     intro a ha
     by_cases reach : D.orPath x a
     . rcases D.dp h a reach with rfl|⟨b,hab⟩
       . exact stop
       . have hb:=D.dc hab.1 ha
         exact False.elim (hw (reach.tail (hb ▸ hab)))
     . exact ih a (D.bo ha) reach
theorem jw {P Q:Finset (Fin N)} {x e w:Fin N} (h:D.qj x e)
 (differ:∀ z∈D.input,z≠x->(z∈P↔z∈Q))
 (stop:D.value P e=D.value Q e) (hw:¬ D.orPath x w) :
 D.value P w=D.value Q w:=D.qf h differ stop w hw
end OrderedCircuit
namespace OrderedCircuit
variable {N:Nat} (D:OrderedCircuit N)
noncomputable def ap (x:Fin N):Fin N :=
 Classical.choose (D.ro x)
theorem end_spec (x:Fin N):D.qj x (D.ap x) :=
 Classical.choose_spec (D.ro x)
theorem ib {x y w:Fin N}
 (hx:D.orPath x w) (hy:D.orPath y w) :
   D.ap x=D.ap y:=by
 have hyToX:=hy.trans (D.qi (D.end_spec x) w hx)
 rcases D.dp (D.end_spec y) _ hyToX with endEq|next
 . exact endEq
 . exact False.elim ((D.end_spec x).2 next)
structure X4 where
 output:Fin N
 outputNoUsers:D.ol output = ∅
 everyWireUsed:∀ w,w≠output->0 < D.be w
 df:∀ x∈D.input,D.value {x} output=false
namespace X4
variable {D} (S:D.X4)
def Adj (x y:Fin N):Prop:=D.value {x,y} S.output=true
theorem cu {x y} (h:S.Adj x y):S.Adj y x:=by simpa [Adj,Finset.pair_comm] using h
theorem ju {x} (hx:x∈D.input):¬ S.Adj x x:=by simp [Adj,S.df _ hx]
theorem kz (_S:D.X4) {x} (hx:x∈D.input):D.value {x} (D.ap x)=true :=
 D.ky (D.end_spec x).1 (by rw [D.bq _ _ hx];simp)
theorem jt {x} (hx:x∈D.input):¬ D.orPath x S.output:=by
 intro ht;have yes:=D.ky (P := {x}) ht (by rw [D.bq _ _ hx];simp);rw [S.df _ hx] at yes
 cases yes
theorem cn {x y} (hx:x∈D.input)
 (signal:D.value {y} (D.ap x)=true) :
   ∀ z,S.Adj x z->S.Adj y z:=by
 intro z h
 let P:Finset (Fin N) := {y,z}
 let Q:Finset (Fin N):=insert x P
 have hboth:D.value P (D.ap x)=D.value Q (D.ap x) :=
   (D.value_mono (P := {y}) (Q:=P) (by simp [P]) _ signal).trans
     (D.value_mono (P := {y}) (Q:=Q) (by simp [P,Q]) _ signal).symm
 have e:=D.jw (D.end_spec x)
   (P:=P) (Q:=Q) (fun v _ hv=> by simp [P,Q,hv]) hboth (S.jt hx)
 have cv:D.value Q S.output=true :=
   D.value_mono (P := {x,z}) (Q:=Q) (by simp [P,Q,insert_subset_iff]) _ h
 exact e.trans cv
theorem gl {x y} (hx:x∈D.input) (hy:y∈D.input)
 (signal:D.value {y} (D.ap x)=true):¬ S.Adj x y :=
 fun edge=>S.ju hy (S.cn hx signal _ edge)
theorem ef {x y} (hx:x∈D.input) (hy:y∈D.input)
   (eq:D.ap x=D.ap y):∀ z,S.Adj x z↔S.Adj y z:=by
 intro z
 constructor
 . apply S.cn hx
   rw [eq];exact S.kz hy
 . apply S.cn hy
   rw [<- eq];exact S.kz hx
theorem eo {x y} (hx:x∈D.input) (hy:y∈D.input) (h:S.Adj x y) :
 D.ap x≠D.ap y :=
 fun eq=>S.ju hy ((S.ef hx hy eq y).mp h)
def Branch (_S:D.X4) (x:Fin N):Prop:=2<=D.be (D.ap x)
end X4
def cq (x g:Fin N):Prop :=
 D.ol (D.ap x) = {g} /\ D.cg g=false
theorem dv {x g} (h:D.cq x g):D.ap x∈D.ak g :=
 (D.jn).mp (by rw [h.1];exact mem_singleton_self _)
theorem fr {x g} (h:D.cq x g):g∉D.input:=by intro hn;have hp:=D.dv h;simp [D.cr _ hn] at hp
theorem ji {x g} (h:D.cq x g) :
   ∃ z∈D.ak g,z≠D.ap x:=by
 have H:=card_erase_of_mem (D.dv h);rw [D.cz _ (D.fr h)] at H;obtain ⟨z,hz⟩:=card_pos.mp (by omega:0 < ((D.ak g).erase (D.ap x)).card);exact ⟨z,mem_of_mem_erase hz,ne_of_mem_erase hz⟩
theorem gm {x g z} (h:D.cq x g)
   (hz:z∈D.ak g) (hne:z≠D.ap x):¬ D.orPath x z:=by
 intro path
 rcases D.dp (D.end_spec x) z path with he|⟨w,hw⟩
 . exact hne he
 . have hg:=D.dc hw.1 hz
   have eq:D.cg g=true:=hg.symm ▸ hw.2;rw [h.2] at eq
   contradiction
theorem kf {x g:Fin N} (h:D.cq x g)
 {P Q:Finset (Fin N)} (diff:∀ a∈D.input,a≠x->(a∈P↔a∈Q))
 (region:Fin N->Prop)
 (earlierRegion:∀ {w v},region w->v∈D.ak w->region v)
 (gateEqual:region g->D.value P g=D.value Q g) :
   ∀ w,region w->¬ D.orPath x w->D.value P w=D.value Q w:=by
 intro w
 induction w using (measure (fun v:Fin N=>v.val)).wf.induction with
 | h w ih =>
   intro hw hpath
   by_cases wi : w ∈ D.input
   . rw [D.bq P _ wi,D.bq Q _ wi,decide_eq_decide]
     exact diff w wi (fun e=>hpath (e ▸ .refl))
   . by_cases he : w = g
     . subst w
       exact gateEqual hw
     . apply D.kx wi
       intro a ha
       by_cases reach : D.orPath x a
       . rcases D.dp (D.end_spec x) a reach with e|⟨b,hb⟩
         . subst a
           exact False.elim (he (D.dc h.1 ha))
         . have eb:=D.dc hb.1 ha
           exact False.elim (hpath (reach.tail (eb ▸ hb)))
       . exact ih a (D.bo ha) (earlierRegion hw ha) reach
theorem kc {x g z} (h:D.cq x g)
 {P Q:Finset (Fin N)} (diff:∀ a∈D.input,a≠x->(a∈P↔a∈Q))
 (bo:z < g) (hpath:¬ D.orPath x z) :
 D.value P z=D.value Q z :=
 D.kf h diff (· < g) (fun hr hp=>(D.bo hp).trans hr)
   (fun impossible=>(lt_irrefl g impossible).elim) z bo hpath
theorem eg {x g} (hx:x∈D.input) (h:D.cq x g) (w:Fin N) :
   D.value {x} w=true↔D.orPath x w:=by
 constructor
 . intro ht
   by_contra hn
   obtain ⟨z,hz,hne⟩:=D.ji h
   have diff:∀ a∈D.input,a≠x->(a∈({x} : Finset (Fin N)) ↔
       a∈(∅ : Finset (Fin N))):=by
     intro a _ ha;simp [ha]
   have hzoff:D.value {x} z=false:=(D.kc h diff (D.bo hz)
     (D.gm h hz hne)).trans (D.nv z)
   have hgoff:D.value {x} g=false:=by
     rw [D.cK {x} g (D.fr h),ite_eq_right (by simp [h.2])]
     exact decide_eq_false_iff_not.mpr (fun yes=>Bool.false_ne_true (hzoff.symm.trans (yes z hz)))
   have hsame:D.value {x} w=D.value ∅ w :=
     D.kf h diff (fun _=>True) (fun _ _=>trivial)
       (fun _=>hgoff.trans (D.nv g).symm) w trivial hn
   rw [D.nv,ht] at hsame
   contradiction
 . intro path
   exact D.ky path (by rw [D.bq _ _ hx];simp)
namespace X4
variable {D} (S:D.X4)
theorem dg {x y} (hx:x∈D.input) (hb:¬ S.Branch x)
 (hy:y∈D.input) (adj:S.Adj x y) :
   ∃ g,D.cq x g:=by
 have pos:0 < D.be (D.ap x):=by
   by_contra! dead
   have empty:D.ol (D.ap x) = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero dead)
   have stable (w:Fin N):¬ D.orPath x w->D.value {x,y} w=D.value {y} w:=by
     induction w using (measure (fun v:Fin N=>v.val)).wf.induction with
     | h w ih =>
       intro off
       by_cases hw : w ∈ D.input
       . have ne:w≠x:=fun e=>off (e ▸ .refl)
         simp [D.bq _ _ hw,ne]
       . apply D.kx hw
         intro a ha;apply ih a (D.bo ha);intro path
         rcases D.dp (D.end_spec x) a path with eq|⟨b,step⟩
         . have mem:=D.jn.mpr ha
           rw [eq,empty] at mem;exact Finset.notMem_empty _ mem
         . exact off (path.tail ((D.dc step.1 ha) ▸ step))
   exact Bool.false_ne_true (((S.df _ hy).symm.trans (stable _ (S.jt hx)).symm).trans adj)
 have one:(D.ol (D.ap x)).card=1:=by
   unfold Branch be at hb;unfold be at pos;omega
 obtain ⟨g,hg⟩:=card_eq_one.mp one
 have hop:D.cg g=false:=by
   cases e : D.cg g
   . rfl
   . exact False.elim ((D.end_spec x).2 ⟨g,hg,e⟩)
 exact ⟨g,hg,hop⟩
theorem js {x y g z} (hx:x∈D.input) (hy:y∈D.input)
 (adj:S.Adj x y) (he:D.cq x g) (hz:z∈D.ak g) (hne:z≠D.ap x) :
   D.value {y} z=true:=by
 by_contra! no
 let P:Finset (Fin N) := {y}
 let Q:Finset (Fin N) := {x,y}
 have diff:∀ a∈D.input,a≠x->(a∈P↔a∈Q):=by
   intro a _ ha;simp [P,Q,ha]
 have hzP:D.value P z=false:=Bool.eq_false_iff.mpr no
 have hzQ:D.value Q z=false :=
   (D.kc he diff (D.bo hz) (D.gm he hz hne)).symm.trans hzP
 have off (R:Finset (Fin N)) (bad:D.value R z=false):D.value R g=false:=by
   rw [D.cK R g (D.fr he),ite_eq_right (by simp [he.2])]
   exact decide_eq_false_iff_not.mpr (fun yes=>Bool.false_ne_true (bad.symm.trans (yes z hz)))
 have e:=D.kf he diff (fun _=>True) (fun _ _=>trivial)
     (fun _=>(off P hzP).trans (off Q hzQ).symm) S.output trivial (S.jt hx)
 change D.value {y} S.output=D.value {x,y} S.output at e;rw [S.df _ hy,adj] at e
 contradiction
theorem gu {x y g h} (hx:x∈D.input) (hy:y∈D.input)
   (adj:S.Adj x y) (ex:D.cq x g) (ey:D.cq y h):g=h:=by
 obtain ⟨z,hz,hne⟩:=D.ji ex;have ht:=S.js hx hy adj ex hz hne;have walk:=(D.eg hy ey z).mp ht
 rcases D.dp (D.end_spec y) z walk with same|⟨b,step⟩
 . subst z
   exact D.dc ey.1 hz
 . have same:=D.dc step.1 hz
   have e:D.cg g=true:=same ▸ step.2;rw [ex.2] at e
   contradiction
theorem od {x y g:Fin N} (ex:D.cq x g) (ey:D.cq y g)
 (diff:D.ap x≠D.ap y) :
   D.ak g = {D.ap x,D.ap y} :=by
 symm
 apply Finset.eq_of_subset_of_card_le
 . intro a ha
   simp only [mem_insert,mem_singleton] at ha
   rcases ha with rfl|rfl
   . exact D.dv ex
   . exact D.dv ey
 . rw [D.cz g (D.fr ex)]
   simp [diff]
theorem jk {x y z gx gy gz}
 (hx:x∈D.input) (hy:y∈D.input) (hz:z∈D.input)
 (hxy:S.Adj x y) (hxz:S.Adj x z)
 (xx:D.cq x gx) (yy:D.cq y gy) (zz:D.cq z gz) :
   D.ap y=D.ap z:=by
 have gxy:=S.gu hx hy hxy xx yy;have gxz:=S.gu hx hz hxz xx zz;subst gy;subst gz;have p:=od (D:=D) xx zz (S.eo hx hz hxz);have em:=D.dv yy;rw [p,mem_insert,mem_singleton] at em;exact em.resolve_left (S.eo hx hy hxy).symm
theorem kg {x y gx gy:Fin N}
 (hx:x∈D.input) (hy:y∈D.input)
 (hxy:S.Adj x y) (xx:D.cq x gx) (yy:D.cq y gy) :
   ∀ {a b},a∈D.input->b∈D.input->S.Adj x a->S.Adj y b->S.Adj a b:=by intro a b ha _ hxa hyb;have same:=S.gu hx hy hxy xx yy;subst gy;have hyPartner:=D.dv yy;have yes:=S.js hx ha hxa xx hyPartner (S.eo hx hy hxy).symm;exact S.cn hy yes b hyb
theorem mn {x y g} (hx:x∈D.input) (hy:y∈D.input)
 (adj:S.Adj x y) (ex:D.cq x g) :
   D.value {y} g=false/\∃ z∈D.ak g,D.value {y} z=true:=by
 obtain ⟨z,hz,hd⟩:=D.ji ex
 have no:D.value {y} (D.ap x)=false:=by
   cases e : D.value {y} (D.ap x)
   . rfl
   . exact False.elim (S.gl hx hy e adj)
 refine ⟨?_,z,hz,S.js hx hy adj ex hz hd⟩
 rw [D.cK _ _ (D.fr ex),ite_eq_right (by simp [ex.2])]
 exact decide_eq_false_iff_not.mpr (fun yes =>
   Bool.false_ne_true (no.symm.trans (yes _ (D.dv ex))))
theorem ll {a x y g} (ha:a∈D.input) (hx:x∈D.input)
 (hy:y∈D.input) (hax:S.Adj a x) (hay:S.Adj a y)
   (ex:D.cq x g) (ey:D.cq y g):D.ap x=D.ap y:=by
 by_contra distinct
 have px:=D.dv ex;have py:=D.dv ey
 have yes:=S.js hx ha (S.cu hax) ex py (fun eq=>distinct eq.symm)
 exact S.gl hy ha yes (S.cu hay)
theorem qc {x y:Fin N} (hx:x∈D.input) (hy:y∈D.input)
 (h:S.Adj x y) :
 ∃ g,D.cg g=false/\D.value {x} g=false/\D.value {y} g=false ∧
 ∃ a∈D.ak g,∃ b∈D.ak g,a≠b ∧
 D.value {x} a=true/\D.value {y} a=false ∧
       D.value {x} b=false/\D.value {y} b=true:=by
 classical
 let interesting:=univ.filter fun w =>
   D.value {x,y} w=true/\D.value {x} w=false/\D.value {y} w=false
 have hmem:∀ (w:Fin N),w∈interesting ↔
     D.value {x,y} w=true/\D.value {x} w=false/\D.value {y} w=false:=by
   simp [interesting]
 have nonempty:interesting.Nonempty :=
   ⟨S.output,(hmem _).mpr ⟨h,S.df _ hx,S.df _ hy⟩⟩
 let g:=interesting.min' nonempty
 obtain ⟨gxy,gx,gy⟩:=(hmem g).mp (Finset.min'_mem _ nonempty)
 have input:g∉D.input:=by
   intro hg;rw [D.bq _ _ hg,decide_eq_true_eq,mem_insert,mem_singleton] at gxy
   rcases gxy with ex|ey
   . rw [ex,D.bq _ _ hx] at gx
     simp at gx
   . rw [ey,D.bq _ _ hy] at gy
     simp at gy
 have parent_on:∀ a∈D.ak g,D.value {x,y} a=true →
     D.value {x} a=true\/D.value {y} a=true:=by
   intro a ha hpair
   by_contra! hn
   have amem:=(hmem a).mpr ⟨hpair,Bool.eq_false_iff.mpr hn.1,Bool.eq_false_iff.mpr hn.2⟩;exact (not_lt_of_ge (Finset.min'_le interesting a amem)) (D.bo ha)
 have andGate:D.cg g=false:=by
   cases f : D.cg g
   . rfl
   . change D.value {x,y} g=true at gxy
     rw [D.cK _ _ input,ite_eq_left f,decide_eq_true_eq] at gxy;obtain ⟨a,ha,hp⟩:=gxy
     rcases parent_on a ha hp with tx|ty
     . rw [D.cK _ _ input,ite_eq_left f,decide_eq_false_iff_not] at gx
       exact False.elim (gx ⟨a,ha,tx⟩)
     . rw [D.cK _ _ input,ite_eq_left f,decide_eq_false_iff_not] at gy
       exact False.elim (gy ⟨a,ha,ty⟩)
 have aop:¬ D.cg g=true:=by simp [andGate]
 rw [D.cK _ _ input,ite_eq_right aop,decide_eq_true_eq] at gxy
 have some_fails (P:Finset (Fin N)) (hfalse:D.value P g=false) :
     ∃ a∈D.ak g,D.value P a=false:=by
   rw [D.cK _ _ input,ite_eq_right aop,decide_eq_false_iff_not] at hfalse
   by_contra! no
   exact hfalse (fun v hv=> by
     by_contra! hn
     exact no v hv (Bool.eq_false_iff.mpr hn))
 obtain ⟨a,ah,ay⟩:=some_fails {y} gy;obtain ⟨b,bh,bx⟩:=some_fails {x} gx;have atx:=(parent_on a ah (gxy a ah)).resolve_right (by simp [ay]);have bty:=(parent_on b bh (gxy b bh)).resolve_left (by simp [bx])
 have ab:a≠b:=by
   rintro rfl;rw [atx] at bx
   contradiction
 exact ⟨g,andGate,gx,gy,a,ah,b,bh,ab,atx,ay,bx,bty⟩
end X4
end OrderedCircuit
end Group4.Fanout
namespace Group4.Fanout.OrderedBridge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover Finset
def run (gs:List Gate) (x:List Bool):List Bool :=
 gs.foldl (fun w g=>w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]) x
theorem ko (gs:List Gate) (g:Gate) (x:List Bool) :
  run (gs++[g]) x=run gs x++[g.op.eval (g.inputs.map fun i=>(run gs x).getD i false)]:=by simp [run,List.foldl_append]
theorem lX (gs:List Gate) (x:List Bool):(run gs x).length=x.length+gs.length:=by
 induction gs using List.reverseRecOn with
 | nil=>simp [run]
 | append_singleton gs g ih=>rw [ko];simp [ih];omega
theorem sI {α : Type} (z : α) (l:List α) (b : α) (t : ℕ) (h:t < l.length) :
   (l++[b]).getD t z=l.getD t z:=by simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
theorem tA' {α : Type} (z : α) (l:List α) (b : α):(l++[b]).getD l.length z=b:=by simp [List.getD_eq_getElem?_getD]
theorem nX (gs hs:List Gate) (x:List Bool) (i : ℕ) (hi:i < x.length+gs.length) :
   (run (gs++hs) x).getD i false=(run gs x).getD i false:=by
 induction hs using List.reverseRecOn with
 | nil=>simp
 | append_singleton hs g ih =>
   rw [<- List.append_assoc,ko,sI false _ _ _ (by
     rw [lX,List.length_append];omega),ih]
theorem rT (gs:List Gate) (x:List Bool) (i : ℕ) (hi:i < x.length) :
  (run gs x).getD i false=x.getD i false:=by
 have:=nX [] gs x i (by simpa using hi);simpa [run] using this
theorem sF (gs:List Gate) (x:List Bool):∀ (j : ℕ) (hj:j < gs.length),
 (run gs x).getD (x.length+j) false=gs[j].op.eval (gs[j].inputs.map fun i =>
     if i < x.length+j then (run gs x).getD i false else false):=by
 induction gs using List.reverseRecOn with
 | nil=>intro j hj;simp at hj
 | append_singleton gs g ih =>
   intro j hj;have hlen:(run gs x).length=x.length+gs.length:=lX gs x
   have same:∀ (k : ℕ),k ≤ gs.length->∀ l:List ℕ,
       (l.map fun i=>if i < x.length+k then (run (gs++[g]) x).getD i false else false) =
       l.map fun i=>if i < x.length+k then (run gs x).getD i false else false:=by
     intro k hk l
     refine List.map_congr_left fun i _ => ?_
     split_ifs with h
     . exact nX gs [g] x i (by omega)
     . rfl
   rcases Nat.lt_or_ge j gs.length with h|h
   . rw [List.getElem_append_left h,same j (by omega),nX gs [g] x _ (by omega)]
     exact ih j h
   . have hjj:j=gs.length:=by simp at hj;omega
     subst hjj
     have hg:(gs++[g])[gs.length]=g:=by simp
     rw [hg,same _ le_rfl,ko,← hlen,tA']
     congr 1
     refine List.map_congr_left fun i _ => ?_
     split_ifs with h
     . rfl
     . exact List.getD_eq_default _ _ (by omega)
abbrev iG (n:Nat) (C:Circuit):=Fin (n+C.size)
abbrev fG (n:Nat) (C:Circuit) :=
 ∀ j < C.gates.length,∃ a b,(gateAt C j).inputs=[a,b] ∧
  a < n+j/\b < n+j/\a≠b
private def raw (n:Nat) (C:Circuit):Finset (iG n C) :=
 univ.filter fun w=>w.val < n
def gH (n:Nat) (C:Circuit) (w:iG n C):Gate :=
 gateAt C (w.val - n)
def ak (n:Nat) (C:Circuit) (w:iG n C):Finset (iG n C) :=
 if w.val < n then ∅ else
  univ.filter fun v=>v.val∈(gH n C w).inputs
def cg (n:Nat) (C:Circuit) (w:iG n C):Bool :=
 match (gH n C w).op with
 | .or=>true
 | _=>false
def gA (n:Nat) (C:Circuit) (P:Finset (iG n C)):List Bool :=
 List.ofFn fun i:Fin n=>decide (Fin.castAdd C.size i∈P)
def i3 (n:Nat) (C:Circuit) (P:Finset (iG n C)) (w:iG n C) :
 Bool :=
 (C.wires (gA n C P)).getD w.val false
private theorem kb {n C} {w:iG n C} : w∈raw n C↔w.val < n:=by simp [raw]
theorem kK {n C} (w:iG n C) (hw':n<=w.val) :
   w.val - n < C.gates.length:=by
 have hw:w.val < n+C.gates.length:=w.isLt;omega
theorem kU {n C} (sh:fG n C) {w:iG n C} (hw:n<=w.val) :
 ∃ a b:iG n C,(gH n C w).inputs=[a.val,b.val] ∧
     a < w/\b < w/\a≠b/\ak n C w = {a,b} :=by
 obtain ⟨x,y,hxy,hx,hy,hne⟩:=sh (w.val-n) (kK w hw)
 have hxw:x < w.val:=by omega
 have hyw:y < w.val:=by omega
 let a:iG n C:=⟨x,hxw.trans w.isLt⟩
 let b:iG n C:=⟨y,hyw.trans w.isLt⟩
 refine ⟨a,b,hxy,hxw,hyw,(fun e=>hne (congrArg Fin.val e)),?_⟩
 ext v
 simp [ak,gH,Nat.not_lt_of_ge hw,hxy,a,b,Fin.ext_iff]
theorem nV {n C} (P:Finset (iG n C)) (w:iG n C)
   (hw:w∈raw n C):i3 n C P w=decide (w∈P):=by
 have fe:=kb.mp hw
 have xlen:(gA n C P).length=n:=by simp [gA]
 unfold i3;change (run C.gates (gA n C P)).getD w.val false=_;rw [rT _ _ _ (by simpa [xlen] using fe)];rw [List.getD_eq_getElem _ _ (by simpa [xlen] using fe)];simp only [gA,List.getElem_ofFn];change decide (Fin.castAdd C.size ⟨w.val,fe⟩∈P)=_;have eq:Fin.castAdd C.size ⟨w.val,fe⟩=w:=Fin.ext rfl
 rw [eq]
theorem oP {n C} (P:Finset (iG n C)) {w a b:iG n C}
 (hw:n<=w.val) (ha:a < w) (hb:b < w) (inp:(gH n C w).inputs=[a.val,b.val]) :
 i3 n C P w =
     (gH n C w).op.eval [i3 n C P a,i3 n C P b]:=by
 let j:=w.val - n
 have hj:j < C.gates.length:=kK w hw
 have hwj:w.val=n+j:=by dsimp [j];omega
 have hlen:(gA n C P).length=n:=by simp [gA]
 have hg:C.gates[j]'hj=gH n C w:=by
   unfold gH gateAt;exact (List.getD_eq_getElem _ _ hj).symm
 unfold i3
 change (run C.gates (gA n C P)).getD w.val false =
   (gH n C w).op.eval
     [(run C.gates (gA n C P)).getD a.val false,
       (run C.gates (gA n C P)).getD b.val false]
 have ix:w.val=(gA n C P).length+j :=
   hwj.trans (congrArg (· + j) hlen.symm)
 rw [ix,sF _ _ j hj,hg,inp];simp [<- ix,show a.val < w.val from ha,show b.val < w.val from hb]
def gM (n:Nat) (C:Circuit) (hmono:Monotone2 C) (sh:fG n C) :
   OrderedCircuit (n+C.size) where
 input:=raw n C
 ak:=ak n C
 cg:=cg n C
 cr:=by
   intro w hw;simp [ak,kb.mp hw]
 cz:=by
   intro w hw
   have after:n<=w.val:=Nat.le_of_not_lt (fun lt=>hw (kb.mpr lt))
   obtain ⟨a,b,_,_,_,hne,he⟩:=kU sh after;simp [he,hne]
 bo:=by
   intro w v hv
   by_cases less : w.val < n
   . simp [ak,less] at hv
   . obtain ⟨a,b,_,ha,hb,_,he⟩:=kU sh (Nat.le_of_not_lt less)
     rw [he,mem_insert,mem_singleton] at hv
     exact hv.elim (fun e=>e ▸ ha) (fun e=>e ▸ hb)
 value:=i3 n C
 bq:=nV
 cK:=by
   intro P w hw
   have after:n<=w.val:=Nat.le_of_not_lt (fun lt=>hw (kb.mpr lt))
   obtain ⟨a,b,inp,ha,hb,hne,he⟩:=kU sh after
   have hgc:gH n C w∈C.gates:=by
     unfold gH gateAt;rw [List.getD_eq_getElem _ _ (kK w after)];exact List.getElem_mem (kK w after)
   have hop:=(hmono (gH n C w) hgc).1;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop;rw [oP P after ha hb inp,he]
   rcases hop with hop|hop <;> simp [cg,hop,GateOp.eval]
def hV {n:Nat} (C:Circuit) (i:Fin n):iG n C:=Fin.castAdd C.size i
def i1 (C:Circuit) (r:Fin 6):iG 12 C:=hV C (Fin.castAdd 6 r)
def gY (C:Circuit) (r:Fin 6):iG 12 C:=hV C (Fin.natAdd 6 r)
theorem rS (C:Circuit) (i j:Fin 6) :
   gA 12 C {i1 C i,gY C j} = oneEach i j:=by
 unfold gA oneEach;rw [List.ofFn_add (n:=6) (m:=6)]
 congr 1
 . congr 1
   funext a
   have hn:(a:Nat)≠j.val+6:=by omega
   simp [i1,gY,hV,Fin.ext_iff,hn]
 . congr 1
   funext a
   have hn:(a.val+6)≠i.val:=by omega
   simp [i1,gY,hV,Fin.ext_iff,hn]
theorem i9 {C:Circuit} (hm:Monotone2 C) (hs:fG 12 C)
 (ho:C.output < 12+C.size) (r c:Fin 6) :
 (gM 12 C hm hs).value {i1 C r,gY C c} ⟨C.output,ho⟩ =
     C.eval (oneEach r c):=by change (C.wires (gA 12 C {i1 C r,gY C c})).getD C.output false=_;rw [rS,Circuit.eval]
theorem iT {A:Fin 6->Fin 6->Bool} {C:Circuit}
 (hm:Monotone2 C) (hs:fG 12 C) (ho:C.output < 12+C.size)
 (rep:Represents A C) (nfullRow:∀ r,∃ c,A r c=false)
 (nfullCol:∀ c,∃ r,A r c=false) :
 ∀ v∈(gM 12 C hm hs).input,
     (gM 12 C hm hs).value {v} ⟨C.output,ho⟩=false:=by
 let D:=gM 12 C hm hs
 intro v hv;have hv12:=kb.mp hv
 by_contra bad
 have on:D.value {v} ⟨C.output,ho⟩=true:=by
   cases e : D.value {v} ⟨C.output,ho⟩
   . exact False.elim (bad e)
   . rfl
 by_cases h : v.val < 6
 . let r:Fin 6:=⟨v.val,h⟩
   obtain ⟨c,hc⟩:=nfullRow r;have eq:v=i1 C r:=Fin.ext rfl
   have onPair:=D.value_mono (P := {v}) (Q := {i1 C r,gY C c})
     (singleton_subset_iff.mpr (by simp [eq])) _ on
   have e:=i9 hm hs ho r c;rw [rep,hc] at e;exact Bool.false_ne_true (e.symm.trans onPair)
 . let c:Fin 6:=⟨v.val-6,by omega⟩
   obtain ⟨r,hr⟩:=nfullCol c;have eq:v=gY C c:=Fin.ext (by simp [c,gY,hV];omega)
   have onPair:=D.value_mono (P := {v}) (Q := {i1 C r,gY C c})
     (singleton_subset_iff.mpr (by simp [eq])) _ on
   have e:=i9 hm hs ho r c;rw [rep,hr] at e;exact Bool.false_ne_true (e.symm.trans onPair)
def sD {A:Fin 6->Fin 6->Bool} {C:Circuit} (hm:Monotone2 C)
 (hs:fG 12 C) (last:C.output+1=12+C.size)
 (used:∀ w < 12+C.size,w≠C.output →
 ∃ j < C.gates.length,w∈(gateAt C j).inputs)
 (rep:Represents A C) (nfullRow:∀ r,∃ c,A r c=false)
 (nfullCol:∀ c,∃ r,A r c=false) :
   (gM 12 C hm hs).X4 where
 output:=⟨C.output,by omega⟩
 outputNoUsers:=by
   apply eq_empty_of_forall_notMem;intro v hp;have p:=(OrderedCircuit.jn _).mp hp;have q:=(gM 12 C hm hs).bo p;change C.output < v.val at q;have w:=v.isLt;omega
 everyWireUsed:=by
   intro v h
   have hne:v.val≠C.output:=fun eq=>h (Fin.ext eq)
   obtain ⟨j,hj,hread⟩:=used v.val v.isLt hne
   let t:iG 12 C:=⟨12+j,by simp [Circuit.size];omega⟩
   apply card_pos.mpr
   refine ⟨t,(OrderedCircuit.jn _).mpr ?_⟩
   change v∈ak 12 C t;simp [ak,gH,t,hread]
 df:=iT hm hs (by omega) rep nfullRow nfullCol
end Group4.Fanout.OrderedBridge
namespace Group4.Sized
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout.OrderedBridge
variable {width:Nat}
def j8 : (BitVec width):=BitVec.allOnes width
def hI (p:List (BitVec width)) (g:Gate):(BitVec width) :=
 let values:=g.inputs.map (fun w=>p.getD w 0)
 match g.op,values with
 | .and,[]=>j8
 | .and,[a]=>a
 | .and,a::b::_=>a&&&b
 | .or,[]=>0
 | .or,[a]=>a
 | .or,a::b::_=>a|||b
 | .not,_=>0
 | .mod _,_=>0
 | .maj,_=>0
def iJ (gates:List Gate) (p:List (BitVec width)):List (BitVec width) :=
 gates.foldl (fun ws g=>ws++[hI ws g]) p
def readBit (k:Nat) (w:(BitVec width)):Bool:=w.getLsbD k
theorem k6 (k:Nat) (p:List (BitVec width)) (w:Nat) :
   readBit k (p.getD w 0)=(p.map (readBit k)).getD w false:=by
 by_cases inside : w < p.length
 . simp [inside]
 . rw [List.getD_eq_default _ _ (by omega),
       List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt inside)]
   simp [readBit]
theorem sM {g:Gate} (k:Fin width) (ws:List (BitVec width))
 (hg:g.op∈({GateOp.and,GateOp.or} : Set GateOp)/\g.inputs.length<=2) :
 readBit k.val (hI ws g) =
     g.op.eval (g.inputs.map fun w=>(ws.map (readBit k.val)).getD w false):=by
 obtain ⟨op,l⟩:=g;have h₁ := hg.1;have h₂ := hg.2;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h₁
 obtain rfl | rfl:=h₁
 all_goals
   rcases l with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩
   . simp [hI,GateOp.eval,readBit,j8,k.isLt]
   . simpa [hI,GateOp.eval] using (k6 k.val ws a)
   . simp only [hI,GateOp.eval,List.map_cons,List.map_nil]
     simp only [readBit,BitVec.getLsbD_and,BitVec.getLsbD_or];rw [<- k6,← k6];simp [readBit]
   . simp at h₂
theorem nU (gs:List Gate) (k:Fin width) (roots:List (BitVec width))
 (valid:Monotone2 ⟨gs,0⟩) :
   (iJ gs roots).map (readBit k.val)=run gs (roots.map (readBit k.val)):=by
 induction gs generalizing roots with
 | nil=>rfl
 | cons g gs ih =>
   have step:=sM k roots (valid g (by simp))
   have remainder:Monotone2 ⟨gs,0⟩:=fun g' hg=>valid g' (List.mem_cons_of_mem _ hg)
   change (iJ gs (roots++[hI roots g])).map (readBit k.val) =
     run gs (roots.map (readBit k.val)++[g.op.eval (g.inputs.map
       (fun w=>(roots.map (readBit k.val)).getD w false))])
   rw [ih _ remainder];simp only [List.map_append,List.map_singleton,step]
def g3 (ws:List (BitVec width)) (x:(BitVec width)):Prop :=
 x=0\/x=j8\/x∈ws
inductive Y1 (ws:List (BitVec width)):(BitVec width)->Prop
 | conj {a b} : a∈ws->b∈ws->Y1 ws (a&&&b)
 | disj {a b} : a∈ws->b∈ws->Y1 ws (a|||b)
inductive Y3 (roots:List (BitVec width)):Nat->List (BitVec width)->Prop
 | base:Y3 roots 0 roots
 | add {n ws w} : Y3 roots n ws->Y1 ws w->¬g3 ws w →
     Y3 roots (n+1) (ws++[w])
theorem lI {p ws:List (BitVec width)} (h:∀ w∈p,g3 ws w) (i:Nat) :
   g3 ws (p.getD i 0):=by
 by_cases hi : i < p.length
 . rw [List.getD_eq_getElem _ _ hi]
   exact h _ (List.getElem_mem _)
 . rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
   exact Or.inl rfl
theorem p6 {ws:List (BitVec width)} {a b:(BitVec width)}
 (ha:g3 ws a) (hb:g3 ws b) :
   g3 ws (a&&&b)\/Y1 ws (a&&&b):=by
 rcases ha with rfl|rfl|ha
 . rw [show (0 : (BitVec width))&&&b=0 from BitVec.zero_and]
   exact Or.inl (Or.inl rfl)
 . rw [show j8&&&b=b from BitVec.allOnes_and]
   exact Or.inl hb
 . rcases hb with rfl|rfl|hb
   . rw [show a&&&(0 : (BitVec width))=0 from BitVec.and_zero]
     exact Or.inl (Or.inl rfl)
   . rw [show a&&&j8=a from BitVec.and_allOnes]
     exact Or.inl (Or.inr (Or.inr ha))
   . exact Or.inr (.conj ha hb)
theorem pS {ws:List (BitVec width)} {a b:(BitVec width)}
 (ha:g3 ws a) (hb:g3 ws b) :
   g3 ws (a|||b)\/Y1 ws (a|||b):=by
 rcases ha with rfl|rfl|ha
 . rw [show (0 : (BitVec width))|||b=b from BitVec.zero_or]
   exact Or.inl hb
 . rw [show j8|||b=j8 from BitVec.allOnes_or]
   exact Or.inl (Or.inr (Or.inl rfl))
 . rcases hb with rfl|rfl|hb
   . rw [show a|||(0 : (BitVec width))=a from BitVec.or_zero]
     exact Or.inl (Or.inr (Or.inr ha))
   . rw [show a|||j8=j8 from BitVec.or_allOnes]
     exact Or.inl (Or.inr (Or.inl rfl))
   . exact Or.inr (.disj ha hb)
theorem m6 {p ws:List (BitVec width)} (h:∀ w∈p,g3 ws w)
 (g:Gate) :
   g3 ws (hI p g)\/Y1 ws (hI p g):=by
 have hi (i:Nat):=lI h i;obtain ⟨o,l⟩:=g
 cases o
 . rcases l with _|⟨a,_|⟨b,l⟩⟩
   . exact Or.inl (Or.inr (Or.inl rfl))
   . exact Or.inl (hi a)
   . exact p6 (hi a) (hi b)
 . rcases l with _|⟨a,_|⟨b,l⟩⟩
   . exact Or.inl (Or.inl rfl)
   . exact Or.inl (hi a)
   . exact pS (hi a) (hi b)
 . exact Or.inl (Or.inl rfl)
 . exact Or.inl (Or.inl rfl)
 . exact Or.inl (Or.inl rfl)
theorem n7 {ws:List (BitVec width)} {x w:(BitVec width)} (h:g3 ws x) :
   g3 (ws++[w]) x:=by
 rcases h with h|h|h
 . exact Or.inl h
 . exact Or.inr (Or.inl h)
 . exact Or.inr (Or.inr (List.mem_append_left _ h))
theorem mD (gs:List Gate) (p ws:List (BitVec width)) (n:Nat)
 (hb:Y3 roots n ws) (h:∀ w∈p,g3 ws w) :
 ∃ (k:Nat) (ys:List (BitVec width)),k ≤ n+gs.length/\Y3 roots k ys ∧
     ∀ w∈iJ gs p,g3 ys w:=by
 induction gs generalizing p ws n with
 | nil=>exact ⟨n,ws,by simp,hb,h⟩
 | cons g gs ih =>
   have finish {k:Nat} {ys:List (BitVec width)} (hn:k<=n+1) (hy:Y3 roots k ys)
       (hay:∀ w∈p++[hI p g],g3 ys w) :
       ∃ (t:Nat) (zs:List (BitVec width)),t ≤ n+(g::gs).length/\Y3 roots t zs ∧
         ∀ w∈iJ (g::gs) p,g3 zs w:=by
     obtain ⟨t,zs,ht,hz,hzmem⟩:=ih _ _ _ hy hay;exact ⟨t,zs,by simp [List.length_cons] at *;omega,hz,hzmem⟩
   by_cases ha : g3 ws (hI p g)
   . apply finish (k:=n) (ys:=ws) (by omega) hb
     intro w hw
     rcases List.mem_append.mp hw with hw|hw
     . exact h w hw
     . simpa only [List.mem_singleton.mp hw] using ha
   . have hs:=(m6 h g).resolve_left ha
     apply finish (k:=n+1) (ys:=ws++[hI p g]) (by omega) (.add hb hs ha);intro w hw
     rcases List.mem_append.mp hw with hw|hw
     . exact n7 (h w hw)
     . exact Or.inr (Or.inr (List.mem_append_right _ hw))
private theorem ko (gs:List Gate) (g:Gate) (roots:List (BitVec width)) :
  iJ (gs++[g]) roots=iJ gs roots++[hI (iJ gs roots) g]:=by simp [iJ,List.foldl_append]
theorem nG {k:Nat} {ws:List (BitVec width)} (b:Y3 roots k ws):ws.length=roots.length+k:=by
 induction b with
 | base=>rfl
 | add _ _ _ ih=>simp [ih,Nat.add_assoc]
theorem sE {ws:List (BitVec width)} {w:(BitVec width)} (step:Y1 ws w) :
 ∃ (a b:(BitVec width)) (cg:Bool),a∈ws/\b∈ws ∧
     w=if cg then a|||b else a&&&b:=by
 cases step with
 | conj ha hb=>exact ⟨_,_,false,ha,hb,rfl⟩
 | disj ha hb=>exact ⟨_,_,true,ha,hb,rfl⟩
theorem pU {n:Nat} {C:Circuit} (old:fG n C)
 {a b:Nat} {op:GateOp}
 (aOld:a < n+C.gates.length) (bOld:b < n+C.gates.length) (ne:a≠b) :
   fG n ⟨C.gates++[⟨op,[a,b]⟩],0⟩:=by
 intro i hi
 by_cases before : i < C.gates.length
 . have same:gateAt ⟨C.gates++[⟨op,[a,b]⟩],0⟩ i=gateAt C i:=by
     unfold gateAt
     simp only [List.getD_eq_getElem?_getD]
     rw [List.getElem?_append_left before]
   rw [same];exact old i before
 . have eq:i=C.gates.length:=by simp only [List.length_append,List.length_singleton] at hi;omega
   subst i
   exact ⟨a,b,by simp [gateAt,List.getD_eq_getElem?_getD],aOld,bOld,ne⟩
theorem pM {k:Nat} {ws:List (BitVec width)} (build:Y3 roots k ws) :
 ∃ C:Circuit,C.gates.length=k/\iJ C.gates roots=ws ∧
     Monotone2 C/\fG roots.length C:=by
 induction build with
 | base =>
   refine ⟨⟨[],0⟩,rfl,rfl,?_,?_⟩
   . simp [Monotone2]
   . intro i h
     simp at h
 | @add k ws w prior step fresh ih =>
   obtain ⟨C,length,encoded,mono,binary⟩:=ih;obtain ⟨a,b,mode,am,bm,equation⟩:=sE step;obtain ⟨i,hi,v_i⟩:=List.getElem_of_mem am;obtain ⟨j,hj,v_j⟩:=List.getElem_of_mem bm;have oldLength:=nG prior
   have different:i≠j:=by
     intro same;subst j;have swap:a=b:=v_i.symm.trans v_j
     have eqW:w=a:=by
       rw [<- swap] at equation
       cases mode <;> simpa using equation
     exact fresh (Or.inr (Or.inr (eqW.symm ▸ am)))
   let op:GateOp:=if mode then .or else .and
   let g:Gate:=⟨op,[i,j]⟩
   let grown:Circuit:=⟨C.gates++[g],0⟩
   have evaluated:hI ws g=w:=by
     have argI:ws.getD i 0=a:=by
       rw [List.getD_eq_getElem _ _ hi];exact v_i
     have argJ:ws.getD j 0=b:=by
       rw [List.getD_eq_getElem _ _ hj];exact v_j
     rw [equation]
     cases mode <;> simp only [g,op,hI,List.map_cons,List.map_nil,Bool.false_eq_true,
       ite_false,ite_true,argI,argJ]
   refine ⟨grown,by simp [grown,length],?_,?_,?_⟩
   . change iJ (C.gates++[g]) roots=ws++[w]
     rw [ko,encoded,evaluated]
   . intro q hq
     rcases List.mem_append.mp hq with inner|appended
     . exact mono q inner
     . obtain rfl:=List.mem_singleton.mp appended
       cases mode <;> simp [g,op]
   . exact pU binary (by omega) (by omega) different
theorem oY {k:Nat} {ws:List (BitVec width)}
 (program:Y3 roots k ws) {target:(BitVec width)} (hits:target∈ws) (fresh:target∉roots)
 (minimal:∀ j < k,¬∃ ys,Y3 roots j ys/\target∈ys) :
   0 < k/\ws.getD (roots.length+k-1) 0=target:=by
 cases program with
 | base=>exact False.elim (fresh hits)
 | @add k starting w run _ _ =>
   have hlen:=nG run
   have onlyLast:target=w:=by
     rcases List.mem_append.mp hits with older|new
     . exact False.elim (minimal k (by omega) ⟨starting,run,older⟩)
     . exact List.mem_singleton.mp new
   refine ⟨by omega,?_⟩
   have ix:roots.length+(k+1)-1=starting.length:=by omega
   rw [ix,tA'];exact onlyLast.symm
def jv {n:Nat} (input:Fin width->Fin n->Bool) (target:(BitVec width)) (C:Circuit):Prop :=
 ∀ p:Fin width,C.eval (List.ofFn (input p))=readBit p.val target
theorem ox {n:Nat} (input:Fin width->Fin n->Bool)
 (roots:List (BitVec width)) (length:roots.length=n)
 (real:∀ p:Fin width,roots.map (readBit p.val)=List.ofFn (input p))
 (target:(BitVec width)) (proper:target≠0/\target≠j8/\target∉roots)
 {C:Circuit} (mono:Monotone2 C) (correct:jv input target C) :
 ∃ D:Circuit,Monotone2 D/\jv input target D/\D.size ≤ C.size ∧
 fG n D/\D.output+1=n+D.size ∧
     ∀ E:Circuit,Monotone2 E->jv input target E->D.size ≤ E.size:=by
 classical
 have reaches (F:Circuit) (ok:Monotone2 F) (samples:jv input target F) :
     ∃ k ≤ F.size,∃ ys,Y3 roots k ys/\target∈ys:=by
   have output:(iJ F.gates roots).getD F.output 0=target:=by
     apply BitVec.eq_of_getLsbD_eq;intro p hp
     let i:Fin width:=⟨p,hp⟩
     change readBit p ((iJ F.gates roots).getD F.output 0)=readBit p target;rw [k6,nU F.gates i roots ok,real i];exact samples i
   obtain ⟨k,ys,upper,run,h⟩:=mD F.gates roots roots 0
     (Y3.base:Y3 roots 0 roots) (fun _ mem=>Or.inr (Or.inr mem))
   have avail:=lI h F.output;rw [output] at avail
   exact ⟨k,by simpa [Circuit.size] using upper,ys,run,
     (avail.resolve_left proper.1).resolve_left proper.2.1⟩
 obtain ⟨k,cap,ys,run,hit⟩:=reaches C mono correct
 let good (k:Nat):=∃ ys,Y3 roots k ys/\target∈ys
 have goodSome:∃ k,good k:=⟨k,ys,run,hit⟩
 let k₀ := Nat.find goodSome
 have kCap:k₀ <= C.size:=(Nat.find_min' goodSome (show good k from ⟨ys,run,hit⟩)).trans cap;obtain ⟨ys,run,hit⟩:=Nat.find_spec goodSome
 have last:=oY run hit proper.2.2 (fun _ fe=>Nat.find_min goodSome fe)
 obtain ⟨A,len,tab,mono,binary⟩:=pM run
 let D:Circuit:=⟨A.gates,n+k₀-1⟩
 have dlen:D.size=k₀ := len;have kpos:0 < k₀ := last.1
 have dOut:D.output+1=n+D.size:=by
   change n+k₀-1+1=_;omega
 have same (i:Fin width):D.eval (List.ofFn (input i))=readBit i.val target:=by
   have eq:=nU A.gates i roots mono;rw [tab,real i] at eq
   have value:=congrArg (fun ls:List Bool=>ls.getD (n+k₀-1) false) eq
   have hitLast:ys.getD (n+k₀-1) 0=target:=by simpa only [length] using last.2
   rw [<- k6,hitLast] at value;exact value.symm
 refine ⟨D,mono,same,?_,?_,dOut,?_⟩
 . rw [dlen];exact kCap
 . intro j hj
   obtain ⟨a,b,inputs,ha,hb,distinct⟩:=binary j hj;exact ⟨a,b,inputs,by simpa only [length] using ha,by simpa only [length] using hb,distinct⟩
 . intro E dh answer
   obtain ⟨q,upper,words,trace,found⟩:=reaches E dh answer;have smaller:k₀ <= q:=Nat.find_min' goodSome (show good q from ⟨words,trace,found⟩);rw [dlen];exact smaller.trans upper
end Group4.Sized
namespace CMoves
open PEqualNP.CircuitLowerBounds
def fH (n m p i : ℕ) : ℕ :=
 if i=n+m then p else if n+m < i then i - 1 else i
def gN (n : ℕ) (C:Circuit) (m p : ℕ):Circuit :=
 if m < C.gates.length then
   { gates:=C.gates.take m ++
       (C.gates.drop (m+1)).map (fun g=>⟨g.op,g.inputs.map (fH n m p)⟩)
     output:=fH n m p C.output }
 else C
end CMoves
namespace Group4.Fanout.NoDeadWire
open PEqualNP.CircuitLowerBounds CMoves
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open OrderedBridge Finset
def iD (n m : ℕ) (g:Gate):Gate :=
 ⟨g.op,g.inputs.map (fH n m 0)⟩
theorem kL (n m : ℕ) (C:Circuit) (hm:m < C.gates.length) :
 (gN n C m 0).gates =
  C.gates.take m++(C.gates.drop (m+1)).map (iD n m):=by unfold gN;rw [ite_eq_left hm];rfl
theorem pC (n m : ℕ) (C:Circuit) (hm:m < C.gates.length) :
  (gN n C m 0).size+1=C.size:=by
 simp only [Circuit.size,kL n m C hm,List.length_append,List.length_take,
  List.length_map,List.length_drop]
 omega
theorem rZ (n m : ℕ) (C:Circuit) (hm:m < C.gates.length)
   (hc:Monotone2 C):Monotone2 (gN n C m 0):=by
 intro g hg;rw [kL n m C hm,List.mem_append,List.mem_map] at hg
 rcases hg with l|⟨u,hu,rfl⟩
 . exact hc g (List.mem_of_mem_take l)
 . have h:=hc u (List.mem_of_mem_drop hu)
   exact ⟨h.1,by simpa [iD] using h.2⟩
theorem kX (w:List Bool) (b:Bool) (i : ℕ) :
 (w++[b]).getD i false =
     if i < w.length then w.getD i false else if i=w.length then b else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_append]
 split_ifs with h1 h2
 . rfl
 . subst h2
   simp
 . have:1<=i - w.length:=by omega
   rw [List.getElem?_eq_none (by simpa using this)]
   rfl
theorem oQ (n m : ℕ) (gs:List Gate)
 (no:∀ g∈gs,n+m∉g.inputs) (before after:List Bool)
 (lengths:before.length=after.length+1) (loc:n+m<=after.length)
 (agree:∀ i,i≠n+m->before.getD i false =
 after.getD (fH n m 0 i) false) :
 ∀ i,i≠n+m->(run gs before).getD i false =
     (run (gs.map (iD n m)) after).getD (fH n m 0 i) false:=by
 induction gs generalizing before after with
 | nil=>exact agree
 | cons g gs ih =>
   let b:=g.op.eval (g.inputs.map fun j=>before.getD j false)
   let c:=(iD n m g).op.eval ((iD n m g).inputs.map fun j=>after.getD j false)
   change ∀ i,i≠n+m->(run gs (before++[b])).getD i false =
     (run (gs.map (iD n m)) (after++[c])).getD (fH n m 0 i) false
   apply ih (fun g hg=>no g (List.mem_cons_of_mem _ hg)) _ _ (by simp [lengths])
     (by simp;omega)
   have bc:b=c:=by
     simp only [b,c,iD,List.map_map]
     congr 1
     exact List.map_congr_left fun j hj =>
       agree j (fun h=>no g List.mem_cons_self (h ▸ hj))
   intro i hi;have he:=agree i hi
   have er:fH n m 0 i=(if n+m < i then i - 1 else i):=by
     simp [fH,hi]
   rw [kX,kX]
   by_cases early : i < before.length
   . have ee:fH n m 0 i < after.length:=by
       rw [er]
       split_ifs <;> omega
     simpa only [ite_eq_left early,ite_eq_left ee] using he
   . by_cases here : i = before.length
     . have ee:fH n m 0 i=after.length:=by
         rw [er]
         split_ifs <;> omega
       rw [ite_eq_right early,ite_eq_left here,ite_eq_right (by omega),ite_eq_left ee];exact bc
     . have ee:after.length < fH n m 0 i:=by
         rw [er]
         split_ifs <;> omega
       rw [ite_eq_right early,ite_eq_right here,ite_eq_right (by omega),ite_eq_right (by omega)]
theorem n3 {C:Circuit} {j : ℕ} (hj:j < C.gates.length) :
 gateAt C j=C.gates[j] :=
 List.getD_eq_getElem _ _ hj
theorem sA (n m : ℕ) (C:Circuit) (hm:m < C.gates.length)
 (ho:C.output≠n+m)
 (no:∀ j < C.gates.length,n+m∉(gateAt C j).inputs)
 (xs:List Bool) (len:xs.length=n) :
   C.eval xs=(gN n C m 0).eval xs:=by
 let pre:=C.gates.take m
 let gs:=C.gates.drop (m+1)
 let a:=run pre xs
 let b:=C.gates[m].op.eval (C.gates[m].inputs.map fun i=>a.getD i false)
 have alen:a.length=n+m:=by
   simp [a,pre,lX,len,Nat.min_eq_left hm.le]
 have gc:C.gates=(pre++[C.gates[m]])++gs:=by
   simp [pre,gs]
 have old:run C.gates xs=run gs (a++[b]):=by
   rw [gc]
   have happ (l r:List Gate):run (l++r) xs=run r (run l xs):=by
     simp [run,List.foldl_append]
   rw [happ,ko]
 have new:run (gN n C m 0).gates xs=run (gs.map (iD n m)) a:=by
   simp [kL n m C hm,run,List.foldl_append,gs,a,pre]
 have out:(gN n C m 0).output=fH n m 0 C.output:=by
   simp [gN,hm]
 have noSuffix:∀ g∈gs,n+m∉g.inputs:=by
   intro g hg;obtain ⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp hg
   have fe:m+1+j < C.gates.length:=by
     change j < (C.gates.drop (m+1)).length at hj;rw [List.length_drop] at hj;omega
   have no':=no (m+1+j) fe;rw [n3 fe] at no';simpa only [gs,List.getElem_drop] using no'
 have inputAgree:∀ i,i≠n+m->(a++[b]).getD i false =
     a.getD (fH n m 0 i) false:=by
   intro i hi;rw [kX,alen]
   by_cases h : i < n + m
   . simp [h,hi,fH,show ¬n+m < i by omega]
   . rw [ite_eq_right h,ite_eq_right hi,fH,ite_eq_right hi,ite_eq_left (by omega)]
     exact (List.getD_eq_default _ _ (by omega)).symm
 change (run C.gates xs).getD C.output false =
   (run (gN n C m 0).gates xs).getD (gN n C m 0).output false
 rw [old,new,out];exact oQ n m gs noSuffix _ _ (by simp) alen.ge inputAgree _ ho
theorem r7 (n m : ℕ) (C:Circuit) (hm:m < C.gates.length)
 (shape:fG n C)
 (no:∀ j < C.gates.length,n+m∉(gateAt C j).inputs) :
   fG n (gN n C m 0):=by
 let D:=gN n C m 0
 have len:D.gates.length+1=C.gates.length:=pC n m C hm
 have gs:D.gates=C.gates.take m++(C.gates.drop (m+1)).map (iD n m) :=
   kL n m C hm
 intro j hj;change j < D.gates.length at hj
 by_cases pre : j < m
 . have old:j < C.gates.length:=by omega
   have eq:gateAt D j=gateAt C j:=by
     have all:j < (C.gates.take m++(C.gates.drop (m+1)).map (iD n m)).length:=by
       rwa [<- gs]
     change D.gates.getD j ⟨.or,[]⟩=gateAt C j
     rw [gs,List.getD_eq_getElem _ _ all,
       List.getElem_append_left (by simpa [List.length_take,Nat.min_eq_left hm.le] using pre),
       List.getElem_take,n3 old]
   rw [eq];exact shape j old
 . have old:j+1 < C.gates.length:=by omega
   have eq:gateAt D j=iD n m (gateAt C (j+1)):=by
     have after:(C.gates.take m).length<=j:=by simp [List.length_take];omega
     have all:j < (C.gates.take m++(C.gates.drop (m+1)).map (iD n m)).length:=by
       rwa [<- gs]
     change D.gates.getD j ⟨.or,[]⟩=iD n m (gateAt C (j+1))
     rw [gs,List.getD_eq_getElem _ _ all,List.getElem_append_right after,
       List.getElem_map,List.getElem_drop,n3 old]
     congr 2
     simp only [List.length_take,Nat.min_eq_left hm.le];omega
   obtain ⟨a,b,hp,ha,hb,hab⟩:=shape (j+1) old
   have an:a≠n+m:=fun e=>no _ old (by simp [hp,← e])
   have bn:b≠n+m:=fun e=>no _ old (by simp [hp,← e])
   refine ⟨fH n m 0 a,fH n m 0 b,?_ ,?_ ,?_ ,?_⟩
   . change (gateAt D j).inputs=_
     rw [eq];change ((gateAt C (j+1)).inputs.map _)=_;rw [hp];rfl
   . unfold fH
     split_ifs <;> omega
   . unfold fH
     split_ifs <;> omega
   . unfold fH
     split_ifs <;> omega
theorem nK {n : ℕ} {C:Circuit} (hm:Monotone2 C) (hs:fG n C)
 (last:C.output+1=n+C.size) (m : ℕ) (bound:m < C.gates.length)
 (notOutput:C.output≠n+m)
 (unused:∀ j < C.gates.length,n+m∉(gateAt C j).inputs) :
 ∃ D:Circuit,D.size+1=C.size/\Monotone2 D/\fG n D ∧
     D.output+1=n+D.size/\∀ xs:List Bool,xs.length=n->C.eval xs=D.eval xs:=by
 let D:=gN n C m 0
 have sizes:D.size+1=C.size:=pC n m C bound
 have above:n+m < C.output:=by
   change m < C.size at bound;omega
 refine ⟨D,sizes,rZ n m C bound hm,r7 n m C bound hs unused,?_,?_⟩
 . have output:D.output=C.output - 1:=by
     simp [D,gN,bound,fH,notOutput,above]
   omega
 . exact sA n m C bound notOutput unused
theorem ms {n : ℕ} {C:Circuit} {P:Circuit->Prop}
 (hm:Monotone2 C) (hs:fG n C)
 (last:C.output+1=n+C.size)
 (inUse:∀ w < n,w≠C.output->∃ j < C.gates.length,w∈(gateAt C j).inputs)
 (preserve:∀ D:Circuit,(∀ xs:List Bool,xs.length=n->C.eval xs=D.eval xs)->P D)
 (minimal:∀ D:Circuit,Monotone2 D->fG n D →
 D.output+1=n+D.size->P D->C.size<=D.size) :
   ∀ w < n+C.size,w≠C.output->∃ j < C.gates.length,w∈(gateAt C j).inputs:=by
 intro w hw hne
 by_cases h : w < n
 . exact inUse w h hne
 . by_contra! no
   let m:=w-n
   have eq:n+m=w:=by dsimp [m];omega
   have fe:m < C.gates.length:=by change m < C.size;omega
   obtain ⟨D,ds,dm,db,dl,same⟩ :=
     nK hm hs last m fe (by omega) (by simpa [eq] using no)
   have mc:=minimal D dm db dl (preserve D same);omega
end Group4.Fanout.NoDeadWire
namespace Group4.Fanout
open Finset
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]
def rQ (pred:V->Finset V) (v:V):Finset V :=
 univ.filter fun w=>v∈pred w
def fU (pred:V->Finset V) (wires:Finset V):Finset V :=
 univ.filter fun w=>w∉wires/\∃ v∈wires,v∈pred w
theorem jA (pred:V->Finset V) (wires:Finset V) :
 (∑ v∈wires,(rQ pred v).card) =
   ∑ w:V,(pred w ∩ wires).card:=by
 classical
 calc
  _ = ∑ v∈wires,∑ w:V,if v∈pred w then 1 else 0:=by
   simp [rQ,sum_boole]
  _ = ∑ w:V,∑ v∈wires,if v∈pred w then 1 else 0:=Finset.sum_comm
  _=_:=by
   apply sum_congr rfl;intro w _;rw [sum_boole];apply congrArg Finset.card
   ext v
   simp [and_comm]
theorem o9 (pred:V->Finset V) (wires:Finset V) {source:V}
 (hs:source∈wires)
 (reachable:∀ v∈wires,v≠source->(pred v ∩ wires).Nonempty)
 :
   (fU pred wires).card<=1 + ∑ v∈wires,((rQ pred v).card - 1):=by
 classical
 let boundary:=fU pred wires
 have dis:Disjoint wires boundary:=by
   rw [Finset.disjoint_left];intro w hw hb;exact (Finset.mem_filter.mp hb).2.1 hw
 have boundaryCard:boundary.card <= ∑ v∈boundary,(pred v ∩ wires).card:=by
   have h:=sum_le_sum (s:=boundary) (f:=fun _=>1) (g:=fun v=>(pred v ∩ wires).card)
     (fun a ha=> by
       obtain ⟨a',ha',hpred⟩:=(Finset.mem_filter.mp ha).2.2
       exact card_pos.mpr ⟨a',mem_inter.mpr ⟨hpred,ha'⟩⟩)
   simpa using h
 have wiresCard:wires.card - 1 <= ∑ v∈wires,(pred v ∩ wires).card:=by
   have h:=sum_le_sum (s:=wires.erase source) (f:=fun _=>1)
     (g:=fun v=>(pred v ∩ wires).card)
     (fun v hv=>card_pos.mpr (reachable v (mem_of_mem_erase hv) (ne_of_mem_erase hv)))
   have k:=sum_le_sum_of_subset (f:=fun v=>(pred v ∩ wires).card) (erase_subset source wires)
   simpa [card_erase_of_mem hs] using h.trans k
 have both:=sum_le_sum_of_subset (f:=fun v=>(pred v ∩ wires).card)
   (subset_univ (wires ∪ boundary))
 rw [sum_union dis,← jA pred wires] at both
 have outSum:(∑ v∈wires,(rQ pred v).card) ≤
     (∑ v∈wires,((rQ pred v).card - 1))+wires.card:=by
   rw [card_eq_sum_ones wires,← sum_add_distrib]
   exact sum_le_sum (fun w _=> by omega)
 have:(fU pred wires).card=boundary.card:=rfl;have cv:0 < wires.card:=card_pos.mpr ⟨source,hs⟩;omega
end Group4.Fanout
namespace Group4.Fanout
open Finset
open scoped BigOperators
theorem lj {V : Type} [Fintype V] [DecidableEq V]
 {pred:V->Finset V} {A:Finset V} {w:V} :
   w∈fU pred A↔w∉A/\∃ v∈A,v∈pred w:=by simp [fU]
namespace OrderedCircuit
variable {N:Nat} {D:OrderedCircuit N}
theorem gR {g a b:Fin N} (ha:a∈D.ak g)
 (hb:b∈D.ak g) (hne:a≠b) :
   D.ak g = {a,b} :=by
 have hgi:g∉D.input:=fun h=> by simp [D.cr _ h] at ha
 symm
 apply Finset.eq_of_subset_of_card_le
 . intro v hv
   simp only [mem_insert,mem_singleton] at hv
   rcases hv with rfl|rfl
   . exact ha
   . exact hb
 . rw [D.cz _ hgi]
   simp [hne]
namespace X4
variable (S:D.X4)
noncomputable def bl (_S:D.X4):Nat :=
 ∑ w:Fin N,(D.be w - 1)
theorem oc (_hn:0 < N) :
   S.bl+(N - 1)=2*(N - D.input.card):=by
 classical
 have hsum:=jA D.ak (univ:Finset (Fin N));change (∑ w:Fin N,D.be w)=_ at hsum;simp only [inter_univ] at hsum
 have gateDec:∀ w,(D.ak w).card=if w∈D.input then 0 else 2:=by
   intro w
   by_cases hw : w ∈ D.input
   . simp [hw,D.cr _ hw]
   . simp [hw,D.cz _ hw]
 have totalOut:(∑ w:Fin N,D.be w)=2*(N - D.input.card):=by
   rw [hsum]
   simp_rw [gateDec]
   rw [sum_ite];simp [filter_notMem_eq_sdiff,card_sdiff_of_subset (subset_univ _),Nat.mul_comm]
 let nonoutput:Finset (Fin N):=univ.erase S.output
 have output0 : D.be S.output=0:=by simp [be,S.outputNoUsers]
 have hrem1:=sum_erase_add univ (fun w:Fin N=>D.be w - 1)
   (mem_univ S.output)
 have hrem2:=sum_erase_add univ D.be (mem_univ S.output);simp only [output0,Nat.zero_sub,Nat.add_zero] at hrem1 hrem2
 have hs:(∑ x∈nonoutput,(D.be x - 1))+nonoutput.card =
     ∑ x∈nonoutput,D.be x:=by
   rw [card_eq_sum_ones nonoutput,← sum_add_distrib];apply sum_congr rfl;intro w hw;have pos:=S.everyWireUsed w (ne_of_mem_erase hw)
   simpa using Nat.sub_add_cancel (show 1<=D.be w by omega)
 have hnon:nonoutput.card=N - 1:=by simp [nonoutput]
 unfold bl;rw [←hrem1,←hnon,hs,hrem2,totalOut]
def ar (_S:D.X4) (x:Fin N):Finset (Fin N) :=
 univ.filter fun w=>D.value {x} w=true
theorem bf {x w} : w∈S.ar x↔D.value {x} w=true:=by simp [ar]
theorem fj {x} (_hx:x∈D.input) :
   ∀ w∈S.ar x,w≠x->(D.ak w ∩ S.ar x).Nonempty:=by
 intro w hw hne;have val:=S.bf.mp hw
 have hin:w∉D.input:=by
   intro q;simp [D.bq _ _ q,hne] at val
 rw [D.cK _ _ hin] at val
 cases p : D.cg w
 . simp [p] at val
   obtain ⟨v,hv⟩:=card_pos.mp (by rw [D.cz _ hin];decide:0 < (D.ak w).card);exact ⟨v,mem_inter.mpr ⟨hv,S.bf.mpr (val _ hv)⟩⟩
 . simp [p] at val
   obtain ⟨v,hv,yes⟩:=val;exact ⟨v,mem_inter.mpr ⟨hv,S.bf.mpr yes⟩⟩
theorem fy {x} (hx:x∈D.input) (T:Finset (Fin N))
 (ht:∀ w∈T,2 ≤ D.be w) :
 (fU D.ak (S.ar x)).card ≤
     1+(S.ar x ∩ T).card+(S.bl - T.card):=by
 classical
 have hxact:x∈S.ar x:=by
   simp [ar,D.bq _ _ hx]
 have general:=o9 D.ak (S.ar x)
   (source:=x) hxact (S.fj hx)
 change (fU D.ak (S.ar x)).card ≤
   1 + ∑ w∈S.ar x,(D.be w - 1) at general
 let fee (w:Fin N):Nat:=if w∈T then 1 else 0
 let remainder (w:Fin N):Nat:=D.be w - 1 - fee w
 have split (A:Finset (Fin N)) :
     (∑ w∈A,(D.be w - 1))=(A ∩ T).card + ∑ w∈A,remainder w:=by
   have pieces (w:Fin N):D.be w - 1=fee w+remainder w:=by
     by_cases hT : w ∈ T
     . have pos:=ht w hT
       simp only [fee,hT,ite_true,remainder];omega
     . simp [fee,hT,remainder]
   simp_rw [pieces]
   rw [sum_add_distrib]
   have check:A.filter (fun w=>w∈T)=A ∩ T:=by
     ext w
     simp
   congr 1
   simp only [fee,sum_boole,check,Nat.cast_id]
 have limits:=sum_le_sum_of_subset (f:=remainder) (subset_univ (S.ar x));have total:=split univ;change S.bl=_ at total;rw [univ_inter] at total;rw [split] at general;omega
instance decidableAdj (v w) : Decidable (S.Adj v w) :=by
 unfold Adj
 infer_instance
noncomputable instance decidableBranch (w) : Decidable (S.Branch w) :=by
 unfold Branch
 infer_instance
noncomputable def eu (R:Finset (Fin N)):Finset (Fin N) :=
 R.filter S.Branch
noncomputable def oj (R:Finset (Fin N)):Finset (Fin N) :=
 R.filter fun w=>¬ S.Branch w
def fk (R:Finset (Fin N)) (v w:Fin N):Prop :=
 ∀ z∈R,S.Adj w z->S.Adj v z
instance decidableDominates (R) (v w) : Decidable (S.fk R v w) :=by
 unfold fk
 infer_instance
noncomputable def io (R:Finset (Fin N)) (v:Fin N):Finset (Fin N) :=
 ((S.eu R).erase v).filter (S.fk R v)
noncomputable def fx (R:Finset (Fin N)) (v:Fin N):Finset (Fin N) :=
 (S.oj R).filter (S.Adj v)
noncomputable def gn (R:Finset (Fin N)):Finset (Fin N) :=
 (S.eu R).image D.ap
theorem gq {R:Finset (Fin N)}
 (separate:∀ {v w},v∈R->w∈R->D.ap v=D.ap w->v=w) :
   (S.eu R).card<=S.bl:=by
 classical
 let T:=S.gn R
 have same:T.card=(S.eu R).card:=by
   apply card_image_of_injOn;intro a ha b hb hab;exact separate ((mem_filter.mp ha).1) ((mem_filter.mp hb).1) hab
 have paid:T.card <= ∑ w∈T,(D.be w - 1):=by
   rw [card_eq_sum_ones T];apply sum_le_sum;intro w hw;obtain ⟨v,hv,rfl⟩:=mem_image.mp hw;have take:2<=D.be (D.ap v):=(mem_filter.mp hv).2;omega
 rw [←same]
 exact paid.trans (sum_le_sum_of_subset (f:=fun w=>D.be w - 1) (subset_univ T))
theorem nh {R:Finset (Fin N)} (sub:R⊆D.input) {x:Fin N} :
   (S.ar x ∩ S.gn R).card<=1+(S.io R x).card:=by
 classical
 have inc:S.ar x ∩ S.gn R⊆(insert x (S.io R x)).image D.ap:=by
   intro w hw;obtain ⟨v,hv,rfl⟩:=mem_image.mp (mem_inter.mp hw).2;have vi:v∈D.input:=sub ((mem_filter.mp hv).1);have sig:=S.bf.mp (mem_inter.mp hw).1
   have dom:S.fk R x v:=fun z _ hvz=>S.cn vi sig z hvz
   apply mem_image.mpr
   refine ⟨v,?_,rfl⟩
   by_cases e : v = x
   . simp [e]
   . exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨e,hv⟩,dom⟩)
 exact (card_le_card inc).trans (card_image_le.trans ((card_insert_le _ _).trans (by omega)))
theorem kj {R:Finset (Fin N)} (sub:R⊆D.input)
 {v:Fin N} (hv:v∈R) :
 (fU D.ak (S.ar v)).card ≤
     2+(S.io R v).card+(S.bl - (S.gn R).card):=by
 have hT:∀ w∈S.gn R,2 ≤ D.be w:=by
   intro w hw;obtain ⟨x,hx,rfl⟩:=mem_image.mp hw;exact (mem_filter.mp hx).2
 have hi:=S.fy (sub hv) _ hT;have hc:=S.nh sub (x:=v);omega
def en (R:Finset (Fin N)) (v:Fin N):Prop :=
 ∃ p∈S.eu R,S.Adj v p/\∀ u∈S.fx R v,¬ S.fk R p u
noncomputable instance decidableNeedsNewExit (R) (v) :
  Decidable (S.en R v) :=by
 unfold en
 infer_instance
theorem kk {R:Finset (Fin N)} (sub:R⊆D.input)
 (separate:∀ {v w},v∈R->w∈R->D.ap v=D.ap w->v=w)
 {v:Fin N} (hv:v∈R) :
 (S.fx R v).card+(if S.en R v then 1 else 0) ≤
     (fU D.ak (S.ar v)).card:=by
 classical
 let U:=S.fx R v
 let L:=fU D.ak (S.ar v)
 have hvI:=sub hv
 have parts (u:Fin N) (hu:u∈U):u∈R/\¬S.Branch u/\S.Adj v u:=by
   obtain ⟨h₁,h₂⟩:=mem_filter.mp hu;obtain ⟨hu,hn⟩:=mem_filter.mp h₁;exact ⟨hu,hn,h₂⟩
 have found (u:Fin N) (hu:u∈U):∃ g,D.cq u g :=
   S.dg (sub (parts u hu).1) (parts u hu).2.1 hvI (S.cu (parts u hu).2.2)
 let ex (u:Fin N):Fin N:=if h:u∈U then Classical.choose (found u h) else v
 have hx (u:Fin N) (hu:u∈U):D.cq u (ex u):=by
   simp only [ex,dite_eq_left hu];exact Classical.choose_spec (found u hu)
 have hsub:U.image ex⊆L:=by
   intro w hw;obtain ⟨u,hu,rfl⟩:=mem_image.mp hw;have hi:=parts u hu;obtain ⟨off,z,hz,on⟩:=S.mn (sub hi.1) hvI (S.cu hi.2.2) (hx u hu);apply lj.mpr
   refine ⟨?_,z,S.bf.mpr on,hz⟩
   intro yes;exact Bool.false_ne_true (off.symm.trans (S.bf.mp yes))
 have hsame:(U.image ex).card=U.card:=by
   apply card_image_of_injOn;intro a ha b hb hab;have hA:=parts a ha;have hB:=parts b hb;apply separate hA.1 hB.1;have exB:D.cq b (ex a):=hab.symm ▸ hx b hb;exact S.ll hvI (sub hA.1) (sub hB.1) hA.2.2 hB.2.2 (hx a ha) exB
 change U.card+(if S.en R v then 1 else 0)<=L.card
 by_cases need : S.en R v
 . rw [ite_eq_left need]
   obtain ⟨p,hp,hvp,hn⟩:=need;have hpI:p∈D.input:=sub ((mem_filter.mp hp).1);obtain ⟨g,_,off,_,a,ha,b,hb,diff,ona,_,_,onb⟩:=S.qc hvI hpI hvp
   have hg:g∈L:=by
     apply lj.mpr
     refine ⟨?_,a,S.bf.mpr ona,ha⟩
     intro yes;exact Bool.false_ne_true (off.symm.trans (S.bf.mp yes))
   have fresh:g∉U.image ex:=by
     intro same;obtain ⟨u,hu,eq⟩:=mem_image.mp same;have exit:D.cq u g:=eq ▸ hx u hu;have m:=D.dv exit;rw [gR ha hb diff,mem_insert,mem_singleton] at m;have uh:=parts u hu
     rcases m with ea|eb
     . have vu:D.value {v} (D.ap u)=true:=ea.symm ▸ ona
       exact S.gl (sub uh.1) hvI vu (S.cu uh.2.2)
     . have pu:D.value {p} (D.ap u)=true:=eb.symm ▸ onb
       apply (hn _ hu)
       exact fun z _ huz=>S.cn (sub uh.1) pu z huz
   have ct:=card_le_card (insert_subset hg hsub);rw [card_insert_of_notMem fresh,hsame] at ct;exact ct
 . have facts:=card_le_card hsub
   rw [hsame] at facts;simpa [need] using facts
theorem kt {R:Finset (Fin N)} (sub:R⊆D.input)
 (separate:∀ {v w},v∈R->w∈R->D.ap v=D.ap w->v=w)
 {v:Fin N} (hv:v∈R) :
 (S.fx R v).card+(if S.en R v then 1 else 0) ≤
     2+(S.io R v).card+(S.bl - (S.eu R).card):=by
 have hi:=S.kk sub separate hv;have hc:=S.kj sub hv
 have eq:(S.gn R).card=(S.eu R).card:=by
   apply card_image_of_injOn;intro a ha b hb hab;exact separate ((mem_filter.mp ha).1) ((mem_filter.mp hb).1) hab
 rw [eq] at hc;exact hi.trans hc
end X4
end OrderedCircuit
end Group4.Fanout
namespace Group4.Finite
abbrev Q2:=List (Nat×Nat)
abbrev Graph:=List Nat
def g1 (xs:List Nat):Nat:=xs.foldl (fun acc i=>acc|||(1<<<i)) 0
def gV (n w:Nat):Nat:=(List.range n).countP w.testBit
def fW (n w:Nat):List Nat:=(List.range n).filter w.testBit
def bu (ao:List Nat) (v:Nat):Nat:=(ao.findIdx? (fun s=>s.testBit v)).getD 0
def m7 (n:Nat):Nat:=(1<<<n)-1
def aq (graph:Graph) (v:Nat):Nat:=graph.getD v 0
def iA (n v:Nat):Nat:=m7 n ^^^ (1<<<v)
def fI (g z:Graph) (b r:Nat):Bool :=
 (aq g r&&&(aq z b|||(1<<<b)))==0
def qh (g z:Graph) (u limit:Nat):Bool :=
 let n:=g.length
 let b:=m7 n ^^^ u
 let bCount:=gV n b
 bCount<=limit&&(fW n b).all fun v =>
  let peers:=((fW n (b&&&iA n v)).filter (fI g z v)).length
  let et:=fW n (aq g v&&&u)
  let branchEdge:=(fW n (aq g v&&&b)).any (fun w =>
   et.all (fun j=>!fI g z w j))
  et.length+(if branchEdge then 1 else 0)<=2+(limit-bCount)+peers
def jq (n:Nat) (arcs:List (Nat×Nat)):Graph :=
 (List.range n).map (fun i=>arcs.foldl
   (fun acc (a,b)=>if a==i then acc|||(1<<<b)
     else if b==i then acc|||(1<<<a) else acc) 0)
def gG (g:Graph):Graph :=
 g.map (fun mask=>m7 g.length ^^^ mask)
end Group4.Finite
namespace Group4.Finite
theorem gK (p q:Nat):(1<<<p).testBit q=decide (q=p):=by
 apply Bool.eq_iff_iff.mpr
 simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
  Nat.testBit_one_eq_true_iff_self_eq_zero]
 omega
theorem dw {n m q:Nat} : q∈fW n m↔q < n/\m.testBit q=true:=by simp [fW]
theorem k3 (n m:Nat):(fW n m).length=gV n m:=by simp [fW,gV,List.countP_eq_length_filter]
theorem pQ (l:List Nat) (i acc:Nat) :
   (l.foldl (fun acc a=>acc|||(1<<<a)) acc).testBit i =
     (acc.testBit i||decide (i∈l)):=by
 induction l generalizing acc with
 | nil=>simp
 | cons a l ih =>
   rw [List.foldl_cons,ih,Nat.testBit_or,gK];simp [Bool.or_assoc]
theorem gE (l:List Nat) (i:Nat):(g1 l).testBit i=decide (i∈l):=by simp [g1,pQ]
def qv (i acc:Nat) (e:Nat×Nat):Nat :=
 if e.1=i then acc|||(1<<<e.2) else if e.2=i then acc|||(1<<<e.1) else acc
def hC (i j:Nat) (e:Nat×Nat):Prop :=
 (e.1=i/\e.2=j)\/(e.2=i/\e.1=j)
private instance endpointDecidable (i j : Nat) (e : Nat × Nat) :
  Decidable (hC i j e) :=by
 unfold hC
 infer_instance
theorem rR (i j acc:Nat) (e:Nat×Nat) :
   (qv i acc e).testBit j=(acc.testBit j||decide (hC i j e)):=by
 rcases e with ⟨a,b⟩
 change ((if a=i then acc|||(1<<<b) else if b=i then acc|||(1<<<a) else acc).testBit j) =
   (acc.testBit j||decide (hC i j (a,b)))
 by_cases h₁ : a = i
 . have eq:(j=b)↔hC i j (a,b):=by
     unfold hC
     dsimp
     omega
   rw [ite_eq_left h₁,Nat.testBit_or,gK,decide_eq_decide.mpr eq]
 . by_cases h₂ : b = i
   . have eq:(j=a)↔hC i j (a,b):=by
       unfold hC
       dsimp
       omega
     rw [ite_eq_right h₁,ite_eq_left h₂,Nat.testBit_or,gK,decide_eq_decide.mpr eq]
   . have neq:¬ hC i j (a,b):=by
       unfold hC
       dsimp
       omega
     simp [h₁,h₂,neq]
theorem p7 (l:List (Nat×Nat)) (i j acc:Nat) :
 (l.foldl (qv i) acc).testBit j =
     (acc.testBit j||l.any (fun e=>decide (hC i j e))):=by
 induction l generalizing acc with
 | nil=>simp
 | cons e t ih =>
   rw [List.foldl_cons,ih,rR,Bool.or_assoc,List.any_cons]
theorem kr {n i j:Nat} (l:List (Nat×Nat)) (h:i < n) :
 (aq (jq n l) i).testBit j=true ↔
     ∃ e∈l,(e.1=i/\e.2=j)\/(e.2=i/\e.1=j):=by
 have g:aq (jq n l) i=l.foldl (qv i) 0:=by
   unfold aq;rw [List.getD_eq_getElem _ _ (by simp [jq,h])];simp [jq];congr 1
 simp [g,p7,hC]
end Group4.Finite
namespace Group4.Finite
def arc (g:Graph) (p q:Nat):Bool:=(aq g p).testBit q
def hH (g z:Graph) (p q:Nat):Bool :=
 arc g p q&&!(fW g.length (aq g p)).all (fun u =>
   (aq g q&&&(aq z u|||(1<<<u)))==0)
def dk (g z:Graph):Graph :=
 (List.range g.length).map fun p =>
   g1 ((List.range g.length).filter fun q=>hH g z p q||hH g z q p)
def kO (g forbidden:Graph) (p bB:Nat):Bool :=
 let ns:=aq g p&&&bB
 (aq forbidden p&&&bB)==0 &&
  (ns==0 ||
   ((ns&&&(ns - 1))==0&&(aq g ns.log2&&&bB)==0))
def pk (g forbidden:Graph):Nat->Nat->Nat->Nat->List Nat
 | 0,_,_,bB=>[bB]
 | rem+1,p,skip,bB =>
   (if kO g forbidden p bB then
     pk g forbidden rem (p+1) skip (bB|||(1<<<p))
   else []) ++
   (if skip=0 then [] else pk g forbidden rem (p+1) (skip-1) bB)
def ei (g z:Graph) (cap:Nat):List Nat :=
 (pk g (dk g z) g.length 0 cap 0).filter (fun u=>qh g z u cap)
def jJ (bits:List Bool) (p bB:Nat):Nat :=
 match bits with
 | []=>bB
 | use::rest=>jJ rest (p+1) (if use then bB|||(1<<<p) else bB)
def hZ (g bad:Graph) (bits:List Bool) (p bB:Nat):Prop :=
 match bits with
 | []=>True
 | use::rest =>
   if use then
     kO g bad p bB=true/\hZ g bad rest (p+1) (bB|||(1<<<p))
   else hZ g bad rest (p+1) bB
theorem oZ (g bad:Graph) (bits:List Bool) (p bB skip:Nat)
 (budget:bits.count false<=skip)
 (follows:hZ g bad bits p bB) :
   jJ bits p bB∈pk g bad bits.length p skip bB:=by
 induction bits generalizing p bB skip with
 | nil=>simp [jJ,pk]
 | cons x xs ih =>
   cases x
   . have cv:skip≠0:=by simp at budget;omega
     simp only [List.count_cons_self,List.length_cons] at budget ⊢;simp only [jJ,pk,Bool.false_eq_true,↓reduceIte,ite_eq_right cv];apply List.mem_append_right;apply ih
     . omega
     . simpa [hZ] using follows
   . have h:kO g bad p bB=true ∧
         hZ g bad xs (p+1) (bB|||(1<<<p)):=by
       simpa [hZ] using follows
     simp only [List.count_cons,beq_false,List.length_cons] at budget ⊢;simp only [jJ,pk,↓reduceIte,ite_eq_left h.1];apply List.mem_append_left;apply ih
     . simpa using budget
     . exact h.2
end Group4.Finite
namespace Group4.Finite
theorem k5 {m:Nat} {l:List Nat}
   (h:∀ i∈l,m.testBit i=false):m&&&g1 l=0:=by
 apply Nat.eq_of_testBit_eq;intro i;rw [Nat.testBit_and,gE]
 by_cases p : i ∈ l
 . simp [p,h i p]
 . simp [p]
theorem nO {m:Nat} {l:List Nat} {q:Nat}
 (hq:q∈l) (on:m.testBit q=true)
 (unique:∀ i∈l,m.testBit i=true->i=q) :
   m&&&g1 l=1<<<q:=by
 apply Nat.eq_of_testBit_eq;intro i;apply Bool.eq_iff_iff.mpr;rw [Nat.testBit_and,gE,gK];simp only [Bool.and_eq_true,decide_eq_true_eq]
 exact ⟨fun ⟨h₁,h₂⟩=>unique i h₂ h₁,fun e=>e.symm ▸ ⟨on,hq⟩⟩
theorem mA (g forbidden:Graph) (p:Nat) (selected:List Nat)
 (compatible:∀ q∈selected,(aq forbidden p).testBit q=false)
 (oneNbr:∀ q∈selected,∀ r∈selected,arc g p q=true->arc g p r=true->q=r)
 (disconnected:∀ q∈selected,arc g p q=true->∀ r∈selected,arc g q r=false) :
   kO g forbidden p (g1 selected)=true:=by
 have noBad:=k5 compatible;unfold kO
 dsimp
 rw [noBad]
 by_cases h : ∃ q ∈ selected,arc g p q = true
 . obtain ⟨q,hq,hx⟩:=h
   have sq:=nO hq hx (fun r hr hy=>oneNbr _ hr _ hq hy hx)
   have sg:(1<<<q:Nat)&&&((1<<<q) - 1)=0:=by
     simp [Nat.shiftLeft_eq]
   have ln:(1<<<q:Nat).log2=q:=by simp [Nat.shiftLeft_eq,Nat.log2_two_pow]
   have qnone:=k5 (disconnected q hq hx);simp [sq,sg,ln,qnone]
 . have zero:aq g p&&&g1 selected=0:=by
     apply k5;intro q hq;apply Bool.eq_false_iff.mpr;intro yes;exact h ⟨q,hq,yes⟩
   simp [zero]
def fK:Nat->List Bool->List Nat
 | _,[]=>[]
 | p,b::bs=>if b then p::fK (p+1) bs else fK (p+1) bs
theorem oX (a b:List Nat):g1 (a++b)=g1 a|||g1 b:=by apply Nat.eq_of_testBit_eq;intro i;apply Bool.eq_iff_iff.mpr;simp [gE]
theorem mY (p:Nat):g1 [p]=1<<<p:=by simp [g1]
theorem jO (l:List Nat) (p:Nat):g1 (l++[p])=g1 l|||(1<<<p):=by rw [oX,mY]
theorem n5 (bits:List Bool) (p:Nat) (prior:List Nat) :
   jJ bits p (g1 prior)=g1 (prior++fK p bits):=by
 induction bits generalizing p prior with
 | nil=>simp [jJ,fK]
 | cons b tail ih =>
   cases b
   . simp [jJ,fK,ih]
   . simp only [jJ,fK,ite_true,← jO,ih]
     rw [List.append_assoc];rfl
theorem kS (g bad:Graph) (bits:List Bool) (p:Nat) (prior:List Nat)
 (R:Nat->Prop) (prev:∀ q∈prior,q < p/\R q)
 (future:∀ q∈fK p bits,R q)
 (can:∀ r,R r->∀ known:List Nat,(∀ q∈known,q < r/\R q) →
 kO g bad r (g1 known)=true) :
   hZ g bad bits p (g1 prior):=by
 induction bits generalizing p prior with
 | nil=>trivial
 | cons b tail ih =>
   cases b
   . change hZ g bad tail (p+1) (g1 prior)
     apply ih
     . intro q hq
       obtain ⟨hq',hRq⟩:=prev q hq;exact ⟨by omega,hRq⟩
     . exact future
   . change kO g bad p (g1 prior)=true ∧
       hZ g bad tail (p+1) (g1 prior|||(1<<<p))
     have hp:R p:=future p (by simp [fK])
     refine ⟨can p hp prior prev,?_⟩
     rw [<- jO];apply ih
     . intro q hq
       rcases List.mem_append.mp hq with h|h
       . obtain ⟨h0,hR⟩:=prev q h
         exact ⟨by omega,hR⟩
       . obtain rfl:=List.mem_singleton.mp h
         exact ⟨Nat.lt_succ_self _,hp⟩
     . exact fun q hq=>future q (by simp [fK,hq])
theorem n2 (g bad:Graph) (bits:List Bool) (cap:Nat)
 (R:Nat->Prop) (budget:bits.count false<=cap)
 (future:∀ q∈fK 0 bits,R q)
 (can:∀ p,R p->∀ prior:List Nat,(∀ q∈prior,q < p/\R q) →
 kO g bad p (g1 prior)=true) :
  g1 (fK 0 bits)∈pk g bad bits.length 0 cap 0:=by
 have steps:=kS g bad bits 0 [] R (by simp) future can;have yes:=oZ g bad bits 0 (g1 []) cap budget steps;rw [n5] at yes;simpa [g1] using yes
theorem kC (p count:Nat) (f:Nat->Bool) :
   fK p ((List.range' p count).map f)=(List.range' p count).filter f:=by
 induction count generalizing p with
 | zero=>rfl
 | succ k ih =>
   rw [List.range',List.map_cons,List.filter_cons]
   by_cases h : f p = true <;> simp [fK,h,ih]
theorem mB (n u:Nat) :
   ((List.range n).map u.testBit).count false=gV n (m7 n ^^^ u):=by
 simp only [List.count_eq_countP,List.countP_map,gV];apply List.countP_congr;intro j hj;have lt:=List.mem_range.mp hj
 have fullBit:(m7 n).testBit j=true:=by simp [m7,Nat.shiftLeft_eq,lt]
 rw [Nat.testBit_xor,fullBit,Bool.true_xor];change (u.testBit j==false)=true↔(!u.testBit j)=true
 cases u.testBit j <;> decide
theorem o8 {n u:Nat} (outside:∀ i,n ≤ i->u.testBit i=false) :
   g1 (fW n u)=u:=by
 apply Nat.eq_of_testBit_eq;intro i;apply Bool.eq_iff_iff.mpr;rw [gE,decide_eq_true_eq,dw]
 constructor
 . exact And.right
 . intro h
   by_cases ih : i<n
   . exact ⟨ih,h⟩
   . rw [outside i (Nat.le_of_not_lt ih)] at h
     contradiction
theorem nn {g z:Graph} {u cap:Nat}
 (outside:∀ i,g.length ≤ i->u.testBit i=false)
 (budget:gV g.length (m7 g.length ^^^ u)<=cap)
 (can:∀ p,p < g.length->u.testBit p=true →
 ∀ known:List Nat,(∀ q∈known,q < p/\q < g.length/\u.testBit q=true) →
 kO g (dk g z) p (g1 known)=true)
 (iz:qh g z u cap=true) :
   u∈ei g z cap:=by
 let n:=g.length
 let bs:=(List.range n).map u.testBit
 have hselected:fK 0 bs=fW n u:=by
   simp only [bs,fW,List.range_eq_range'];exact kC 0 n u.testBit
 have hfuel:bs.count false<=cap:=by
   exact (mB n u).trans_le budget
 have selection:∀ q∈fK 0 bs,q<n/\u.testBit q=true:=by
   intro q hq;rw [hselected] at hq;exact dw.mp hq
 have h:=n2 g (dk g z) bs cap
   (fun q=>q<n/\u.testBit q=true) hfuel selection
   (fun p hp known prev=>can p hp.1 hp.2 known prev)
 have length:bs.length=g.length:=by simp [bs,n]
 rw [hselected,o8 outside,length] at h;exact List.mem_filter.mpr ⟨h,iz⟩
end Group4.Finite
namespace Group4.Finite
theorem lY {g z:Graph} {p q:Nat}
 (rowBound:∀ j,g.length ≤ j->arc g q j=false)
 (compatible:arc g p q=true →
 ∀ a b,a < g.length->b < g.length →
 arc g p a=true->arc g q b=true->arc z a b=false/\a≠b) :
   hH g z p q=false:=by
 by_cases hit : arc g p q = true
 . have all :
       (fW g.length (aq g p)).all
         (fun u=>(aq g q&&&(aq z u|||(1<<<u)))==0)=true:=by
     apply List.all_eq_true.mpr;intro a ha;obtain ⟨hr,onA⟩:=dw.mp ha;apply beq_iff_eq.mpr;apply Nat.eq_of_testBit_eq;intro b;simp only [Nat.testBit_and,Nat.testBit_or,gK]
     by_cases hb : b < g.length
     . by_cases onB : arc g q b = true
       . obtain ⟨off,ne⟩:=compatible hit a b hr hb onA onB
         have bne:b≠a:=fun e=>ne e.symm
         simp [show (aq z a).testBit b=false from off,bne]
       . have no:(aq g q).testBit b=false:=Bool.eq_false_iff.mpr onB
         simp [no]
     . have no:(aq g q).testBit b=false:=rowBound b (Nat.le_of_not_lt hb)
       simp [no]
   unfold hH;rw [hit,all];rfl
 . have no:=Bool.eq_false_iff.mpr hit
   simp [hH,no]
theorem kB {g z:Graph} {p q:Nat} (hp:p < g.length)
 (h1 : hH g z p q=false) (h2 : hH g z q p=false) :
   (aq (dk g z) p).testBit q=false:=by unfold aq;rw [List.getD_eq_getElem _ _ (by simp [dk,hp])];simp [dk,gE,h1,h2]
end Group4.Finite
namespace Group4.Finite
theorem iN {g z G Z:Graph}
 (keptTrue:∀ a b,arc g a b=true->arc G a b=true)
 (keptFalse:∀ a b,arc z a b=true->arc Z a b=true)
 {v r:Nat} (strong:fI G Z v r=true) :
   fI g z v r=true:=by
 have final:aq G r&&&(aq Z v|||(1<<<v))=0 :=
   beq_iff_eq.mp strong
 apply beq_iff_eq.mpr;apply Nat.eq_of_testBit_eq;intro bit;simp only [Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit];apply Bool.eq_false_iff.mpr;intro bad;obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp bad;have L:=keptTrue r bit left;unfold arc at L
 have R:((aq Z v).testBit bit||(1<<<v).testBit bit)=true:=by
   apply Bool.or_eq_true_iff.mpr;exact (Bool.or_eq_true_iff.mp right).imp (keptFalse v bit) id
 have truth:=Bool.and_eq_true_iff.mpr ⟨L,R⟩;rw [<- Nat.testBit_or,← Nat.testBit_and,final,Nat.zero_testBit] at truth
 contradiction
theorem k2 (n mask:Nat):(fW n mask).Nodup :=
 (List.nodup_range (n:=n)).filter _
theorem o4 {g z G Z:Graph} (same:g.length=G.length)
 (keptTrue:∀ a b,arc g a b=true->arc G a b=true)
 (keptFalse:∀ a b,arc z a b=true->arc Z a b=true)
   {u cap:Nat} (bound:qh G Z u cap=true):qh g z u cap=true:=by
 let n:=G.length
 let b:=m7 n ^^^ u
 let bCount:=gV n b
 simp only [qh,Bool.and_eq_true,decide_eq_true_eq,same] at bound ⊢
 refine ⟨bound.1,List.all_eq_true.mpr ?_⟩
 intro v vb;have bv:=of_decide_eq_true (List.all_eq_true.mp bound.2 v vb)
 let d:=fW n (aq g v&&&u)
 let D:=fW n (aq G v&&&u)
 let p:=(fW n (b&&&iA n v)).filter (fI g z v)
 let P:=(fW n (b&&&iA n v)).filter (fI G Z v)
 let extra (g z:Graph) (l:List Nat) :=
   (fW n (aq g v&&&b)).any fun w =>
     l.all fun j=>!fI g z w j
 have adjSubset (mask:Nat) :
     fW n (aq g v&&&mask) ⊆
       fW n (aq G v&&&mask):=by
   intro a ha;rw [dw,Nat.testBit_and,Bool.and_eq_true] at ha ⊢;exact ⟨ha.1,keptTrue v a ha.2.1,ha.2.2⟩
 have ds:d⊆D:=adjSubset u;have nd:d.Nodup:=k2 _ _;have bigNodup:D.Nodup:=k2 _ _;have pNodup:P.Nodup:=(k2 _ _).filter _
 have peer_included:P⊆p:=by
   intro a ha;obtain ⟨mem,dom⟩:=List.mem_filter.mp ha;exact List.mem_filter.mpr ⟨mem,iN keptTrue keptFalse dom⟩
 have qd:=pNodup.length_le_of_subset peer_included;have deg_count:=nd.length_le_of_subset ds
 have strictCount :
     d.length+(if extra g z d then 1 else 0) ≤
       D.length+(if extra G Z D then 1 else 0):=by
   by_cases eq : d.length = D.length
   . have memEq:∀ a∈D,a∈d:=by
       have inc:d.toFinset⊆D.toFinset:=fun a h =>
         List.mem_toFinset.mpr (ds (List.mem_toFinset.mp h))
       have card:D.toFinset.card<=d.toFinset.card:=by
         rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup bigNodup,eq]
       have eqF:=Finset.eq_of_subset_of_card_le inc card;intro a ha;rw [<- List.mem_toFinset,eqF];exact List.mem_toFinset.mpr ha
     by_cases fresh : extra g z d = true
     . obtain ⟨w,hw,yes⟩:=List.any_eq_true.mp fresh
       have new:extra G Z D=true:=List.any_eq_true.mpr ⟨w,adjSubset b hw,by
         apply List.all_eq_true.mpr;intro j hj;have no:=List.all_eq_true.mp yes j (memEq j hj)
         cases e : fI G Z w j
         . rfl
         . have:=iN keptTrue keptFalse e
           simp [this] at no⟩
       simp [eq,fresh,new]
     . simp [eq,fresh]
   . have lt:d.length < D.length:=by omega
     split_ifs <;> omega
 change (D.length+(if extra G Z D then 1 else 0)<=2+(cap-bCount)+P.length) at bv
 apply decide_eq_true
 change (d.length+(if extra g z d then 1 else 0)<=2+(cap-bCount)+p.length)
 omega
end Group4.Finite
namespace Group4.Fanout
open Finset OrderedCircuit
open Group4.Finite
structure X7 {N:Nat} {D:OrderedCircuit N} (S:D.X4) (n:Nat) where
 aj:Fin n->Fin N
 au:∀ q,aj q∈D.input
 bt:Function.Injective (D.ap ∘ aj)
namespace X7
variable {N n:Nat} {D:OrderedCircuit N} {S:D.X4} (K:X7 S n)
set_option maxHeartbeats 1500000 in
abbrev Class (_K:X7 S n):=Fin n
set_option maxHeartbeats 1500000 in
noncomputable def dj:Finset (Fin N):=Finset.univ.image K.aj
set_option maxHeartbeats 1500000 in
theorem ov:K.dj⊆D.input:=by intro w hw;obtain ⟨q,_,rfl⟩:=mem_image.mp hw;exact K.au q
set_option maxHeartbeats 1500000 in
theorem fq {v w:Fin N} (hv:v∈K.dj) (hw:w∈K.dj)
   (eq:D.ap v=D.ap w):v=w:=by obtain ⟨p,_,rfl⟩:=mem_image.mp hv;obtain ⟨q,_,rfl⟩:=mem_image.mp hw;exact congrArg K.aj (K.bt eq)
set_option maxHeartbeats 1500000 in
abbrev di (v w:K.Class):Prop :=
 S.Adj (K.aj v) (K.aj w)
set_option maxHeartbeats 1500000 in
noncomputable def fd (v:K.Class):List Nat :=
 ((List.finRange n).filter fun w=>decide (K.di v w)).map Fin.val
set_option maxHeartbeats 1500000 in
theorem qy (v w:K.Class):w.val∈K.fd v↔K.di v w:=by
 unfold fd;rw [List.mem_map]
 constructor
 . rintro ⟨c,hc,e⟩
   have h:=List.mem_filter.mp hc;exact (Fin.ext e:c=w) ▸ of_decide_eq_true h.2
 . intro h
   exact ⟨w,List.mem_filter.mpr ⟨by simp,decide_eq_true h⟩,rfl⟩
set_option maxHeartbeats 1500000 in
noncomputable def bj:Graph :=
 List.ofFn fun v:K.Class=>g1 (K.fd v)
set_option maxHeartbeats 1500000 in
theorem fu:K.bj.length=n:=by simp [bj]
set_option maxHeartbeats 1500000 in
theorem graph_bit (v w:K.Class) :
  (aq K.bj v.val).testBit w.val=true↔K.di v w:=by unfold aq;rw [List.getD_eq_getElem _ _ (by rw [K.fu];exact v.isLt)];simp only [bj,List.getElem_ofFn,gE,decide_eq_true_eq];exact K.qy v w
set_option maxHeartbeats 1500000 in
theorem lp (v w:K.Class):K.di v w↔K.di w v :=
 ⟨S.cu,S.cu⟩
set_option maxHeartbeats 1500000 in
theorem ly (v:K.Class):¬ K.di v v :=
 S.ju (K.au v)
set_option maxHeartbeats 1500000 in
noncomputable def al:Nat :=
 g1 (((List.finRange n).filter
  fun w=>decide (¬ S.Branch (K.aj w))).map Fin.val)
set_option maxHeartbeats 1500000 in
theorem cL (u:K.Class) :
   K.al.testBit u.val=true↔¬ S.Branch (K.aj u):=by
 simp only [al,gE,decide_eq_true_eq];rw [List.mem_map]
 constructor
 . rintro ⟨v,hv,e⟩
   exact (Fin.ext e:v=u) ▸ of_decide_eq_true (List.mem_filter.mp hv).2
 . intro h
   exact ⟨u,List.mem_filter.mpr ⟨by simp,decide_eq_true h⟩,rfl⟩
set_option maxHeartbeats 1500000 in
theorem ga:Function.Injective K.aj :=
 fun _ _ eq=>K.bt (congrArg D.ap eq)
set_option maxHeartbeats 1500000 in
theorem fm (mask : Nat) (pred : Fin N -> Prop) [DecidablePred pred]
 (spec:∀ v:K.Class,mask.testBit v.val=true↔pred (K.aj v)) :
   gV n mask=(K.dj.filter pred).card:=by
 let bB:Finset (Fin n):=univ.filter fun v=>pred (K.aj v)
 let integers:=fW n mask
 have equalFirst:integers.toFinset=bB.image Fin.val:=by
   ext w
   rw [List.mem_toFinset,mem_image]
   constructor
   . intro hw
     obtain ⟨hi,hit⟩:=dw.mp hw
     let v:Fin n:=⟨w,hi⟩
     exact ⟨v,mem_filter.mpr ⟨mem_univ _,(spec v).mp hit⟩,rfl⟩
   . rintro ⟨v,hv,rfl⟩
     exact dw.mpr ⟨v.isLt,(spec v).mpr (mem_filter.mp hv).2⟩
 have equalLast:bB.image K.aj=K.dj.filter pred:=by
   ext w
   change w∈bB.image K.aj↔w∈(univ.image K.aj).filter pred;simp only [mem_image,mem_filter,mem_univ,true_and]
   constructor
   . rintro ⟨v,hv,rfl⟩
     exact ⟨⟨v,rfl⟩,(mem_filter.mp hv).2⟩
   . rintro ⟨⟨v,rfl⟩,h⟩
     exact ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
 have norm:integers.Nodup:=(List.nodup_range (n:=n)).filter _
 calc
   gV n mask=integers.length:=(k3 _ _).symm
   _=integers.toFinset.card:=(List.toFinset_card_of_nodup norm).symm
   _=(bB.image Fin.val).card:=by rw [equalFirst]
   _=bB.card:=card_image_of_injective _ Fin.val_injective
   _=(bB.image K.aj).card:=(card_image_of_injective _ K.ga).symm
   _=(K.dj.filter pred).card:=by rw [equalLast]
set_option maxHeartbeats 1500000 in
theorem ja (v:K.Class) :
 ((m7 n) ^^^ K.al).testBit v.val=true ↔
     S.Branch (K.aj v):=by
 have hi:(m7 n).testBit v.val=true:=by
   simp [m7,Nat.shiftLeft_eq,v.isLt]
 rw [Nat.testBit_xor,hi,Bool.true_xor]
 calc
   _↔¬ K.al.testBit v.val=true:=by
     cases K.al.testBit v.val <;> decide
   _↔_:=by simp [K.cL]
set_option maxHeartbeats 1500000 in
theorem jz :
 gV n
 (m7 n ^^^ K.al) =
 (S.eu K.dj).card :=
 K.fm _ S.Branch K.ja
set_option maxHeartbeats 1500000 in
theorem r6 {n j:Nat} (h:j<n):(m7 n).testBit j=true:=by simp [m7,Nat.shiftLeft_eq,h]
set_option maxHeartbeats 1500000 in
theorem ek (v w:K.Class) :
   (aq (gG K.bj) v.val).testBit w.val=true↔¬ K.di v w:=by
 have hv:v.val < K.bj.length:=by rw [K.fu];exact v.isLt
 unfold aq;rw [List.getD_eq_getElem _ _ (by simpa [gG] using hv)];simp only [gG,List.getElem_map];rw [Nat.testBit_xor,r6 (by rw [K.fu];exact w.isLt),Bool.true_xor];have hx:=K.graph_bit v w;unfold aq at hx;rw [List.getD_eq_getElem _ _ hv] at hx
 cases e : K.bj[v.val].testBit w.val <;> simp [e] at hx ⊢
 . exact hx
 . simp [hx]
set_option maxHeartbeats 1500000 in
theorem pj (v:K.Class) (w:Nat) (h:n<=w) :
  (aq K.bj v.val).testBit w=false:=by unfold aq;rw [List.getD_eq_getElem _ _ (by rw [K.fu];exact v.isLt)];simp only [bj,List.getElem_ofFn,gE,decide_eq_false_iff_not];intro hit;obtain ⟨w',_,eq⟩:=List.mem_map.mp hit;have lt:=w'.isLt;rw [eq] at lt;omega
set_option maxHeartbeats 1500000 in
theorem jc (v r:K.Class) :
 fI K.bj (gG K.bj) v.val r.val=true ↔
     S.fk K.dj (K.aj v) (K.aj r):=by
 unfold fI;rw [beq_iff_eq]
 constructor
 . intro e q hq hrq
   obtain ⟨w,_,rfl⟩:=mem_image.mp hq;have yes:=(K.graph_bit r w).mpr hrq
   have bad:=congrArg (fun x:Nat=>x.testBit w.val) e
   rw [Nat.testBit_and,Nat.testBit_or,yes,Bool.true_and,Nat.zero_testBit] at bad;have off:=(Bool.or_eq_false_iff.mp bad).1
   by_contra ne
   exact Bool.false_ne_true (off.symm.trans ((K.ek v w).mpr ne))
 . intro condition
   apply Nat.eq_of_testBit_eq;intro w;simp only [Nat.testBit_and,Nat.testBit_or,gK,Nat.zero_testBit]
   by_cases inScope : w < n
   . let q:K.Class:=⟨w,inScope⟩
     by_cases hit : K.di r q
     . have h:=condition _ (mem_image_of_mem _ (mem_univ q)) hit
       have no:(aq (gG K.bj) v.val).testBit w=false :=
         Bool.eq_false_iff.mpr (fun h'=>(K.ek v q).mp h' h)
       have neq:w≠v.val:=by
         intro e;have E:q=v:=Fin.ext e;rw [E] at h;exact K.ly v h
       simp [no,neq]
     . have off:(aq K.bj r.val).testBit w=false :=
         Bool.eq_false_iff.mpr (fun h=>hit ((K.graph_bit r q).mp h))
       simp [off]
   . simp [K.pj r w (Nat.le_of_not_lt inScope)]
set_option maxHeartbeats 1500000 in
theorem oK (l:List Nat) (nodup:l.Nodup)
   {n:Nat} (scope:∀ w∈l,w<n):gV n (g1 l)=l.length:=by
 let p:=fW n (g1 l)
 have eq:∀ w,w∈p↔w∈l:=by
   intro w;change w∈fW n (g1 l)↔w∈l;rw [dw,gE,decide_eq_true_eq]
   exact ⟨And.right,fun h=>⟨scope w h,h⟩⟩
 have np:p.Nodup:=(List.nodup_range (n:=n)).filter _
 have len:p.length=l.length:=Nat.le_antisymm
   (np.length_le_of_subset fun w h=>(eq w).mp h)
   (nodup.length_le_of_subset fun w h=>(eq w).mpr h)
 exact (k3 n (g1 l)).symm.trans len
set_option maxHeartbeats 1500000 in
theorem qx (v:K.Class) :
 (fW n
 (aq K.bj v.val&&&K.al)).length =
   (S.fx K.dj (K.aj v)).card:=by
 rw [k3]
 have e:=K.fm (aq K.bj v.val&&&K.al)
  (fun w=>¬ S.Branch w/\S.Adj (K.aj v) w) (fun a=> by
   rw [Nat.testBit_and,Bool.and_eq_true,K.graph_bit,K.cL]
   exact ⟨fun ⟨h₁,h₂⟩=>⟨h₂,h₁⟩,fun ⟨h₁,h₂⟩=>⟨h₂,h₁⟩⟩)
 rw [e];simp [X4.fx,X4.oj,Finset.filter_filter]
set_option maxHeartbeats 1500000 in
theorem tE (v w:K.Class) :
   (iA n v.val).testBit w.val=true↔w≠v:=by
 have hi:=r6 w.isLt;unfold iA;rw [Nat.testBit_xor,hi,Bool.true_xor,gK]
 by_cases h : w = v
 . simp [h]
 . have h':w.val≠v.val:=fun e=>h (Fin.ext e)
   simp [h,h']
set_option maxHeartbeats 1500000 in
theorem qd (v:K.Class) (b:Nat)
 (branch:∀ w:K.Class,b.testBit w.val=true↔S.Branch (K.aj w)) :
 ((fW n (b&&&iA n v.val)).filter
 (fI K.bj (gG K.bj) v.val)).length =
   (S.io K.dj (K.aj v)).card:=by
 let list:=(fW n (b&&&iA n v.val)).filter
  (fI K.bj (gG K.bj) v.val)
 have nd:list.Nodup:=((List.nodup_range (n:=n)).filter _).filter _
 have scope:∀ w∈list,w<n:=fun w h=>(dw.mp (List.mem_filter.mp h).1).1
 have count:=oK list nd scope
 have matchesBit (w:K.Class):(g1 list).testBit w.val=true ↔
   (S.Branch (K.aj w)/\K.aj w≠K.aj v) ∧
   S.fk K.dj (K.aj v) (K.aj w):=by
  rw [gE,decide_eq_true_eq,List.mem_filter,dw,
   Nat.testBit_and,Bool.and_eq_true,branch,K.tE,K.jc]
  have one:w≠v↔K.aj w≠K.aj v :=
   ⟨fun h e=>h (K.ga e),fun h e=>h (congrArg K.aj e)⟩
  rw [one]
  exact ⟨fun ⟨⟨_,p⟩,d⟩=>⟨p,d⟩,fun ⟨p,d⟩=>⟨⟨w.isLt,p⟩,d⟩⟩
 change list.length=_
 rw [←count,K.fm _ (fun w =>
  (S.Branch w/\w≠K.aj v)/\S.fk K.dj (K.aj v) w) matchesBit]
 congr 1
 ext w
 simp only [X4.io,X4.eu,Finset.mem_filter,Finset.mem_erase]
 exact ⟨fun ⟨inBank,⟨isBranch,other⟩,dom⟩=>⟨⟨other,inBank,isBranch⟩,dom⟩,
  fun ⟨⟨other,inBank,isBranch⟩,dom⟩=>⟨inBank,⟨isBranch,other⟩,dom⟩⟩
set_option maxHeartbeats 1500000 in
theorem rh {cap:Nat} (bound:S.bl<=cap) :
   qh K.bj (gG K.bj) K.al cap=true:=by
 classical
 let b:=m7 n ^^^ K.al
 have bcount:gV n b=(S.eu K.dj).card:=K.jz
 have hclass (w:K.Class):K.aj w∈K.dj :=
   mem_image_of_mem _ (mem_univ w)
 have hbranch:=S.gq K.fq;simp only [qh,K.fu,Bool.and_eq_true,decide_eq_true_eq]
 refine ⟨bcount.trans_le (hbranch.trans bound),List.all_eq_true.mpr ?_⟩
 intro index hi
 let v:K.Class:=⟨index,(dw.mp hi).1⟩
 let et:=fW n (aq K.bj v.val&&&K.al)
 let peers:=((fW n (b&&&iA n v.val)).filter
   (fI K.bj (gG K.bj) v.val)).length
 let extra:=(fW n (aq K.bj v.val&&&b)).any (fun w =>
   et.all fun j=>!fI K.bj (gG K.bj) w j)
 apply decide_eq_true
 change et.length+(if extra then 1 else 0)<=2+(cap-gV n b)+peers
 have needed:=S.kt K.ov K.fq (hclass v)
 have extra_necessary (hex:extra=true):S.en K.dj (K.aj v):=by
   obtain ⟨j,hj,yes⟩:=List.any_eq_true.mp hex;obtain ⟨hj',hit⟩:=dw.mp hj;rw [Nat.testBit_and,Bool.and_eq_true] at hit
   let w:K.Class:=⟨j,hj'⟩
   refine ⟨K.aj w,mem_filter.mpr ⟨hclass w,(K.ja w).mp hit.2⟩,
     (K.graph_bit v w).mp hit.1,?_⟩
   intro u hu dom;obtain ⟨hu,huAdj⟩:=mem_filter.mp hu;obtain ⟨hu,huBranch⟩:=mem_filter.mp hu;obtain ⟨a,_,rfl⟩:=mem_image.mp hu
   have amem:a.val∈et:=by
     apply dw.mpr
     refine ⟨a.isLt,?_⟩
     rw [Nat.testBit_and,Bool.and_eq_true];exact ⟨(K.graph_bit v a).mpr huAdj,(K.cL a).mpr huBranch⟩
   have fail:=List.all_eq_true.mp yes a.val amem;have success:=(K.jc w a).mpr dom;change (!fI K.bj (gG K.bj) w.val a.val)=true at fail;simp [success] at fail
 have extra_le:(if extra then (1 : Nat) else 0) ≤
     (if S.en K.dj (K.aj v) then 1 else 0):=by
   by_cases h : extra = true
   . simp [h,extra_necessary h]
   . simp [h]
 have peerEq:peers=(S.io K.dj (K.aj v)).card :=
   K.qd v b K.ja
 rw [bcount,K.qx v,peerEq];omega
set_option maxHeartbeats 1500000 in
theorem oz (i:Nat) (hi:n<=i) :
  K.al.testBit i=false:=by unfold al;rw [gE,decide_eq_false_iff_not];intro h;obtain ⟨v,_,eq⟩:=List.mem_map.mp h;have lt:=v.isLt;rw [eq] at lt;omega
set_option maxHeartbeats 1500000 in
theorem ik {v w r:K.Class}
 (hv:¬ S.Branch (K.aj v))
 (hw:¬ S.Branch (K.aj w))
 (hr:¬ S.Branch (K.aj r))
   (hvw:K.di v w) (hvr:K.di v r):w=r:=by
 obtain ⟨_,vg⟩:=S.dg (K.au v) hv (K.au w) hvw;obtain ⟨_,wg⟩:=S.dg (K.au w) hw (K.au v) (S.cu hvw);obtain ⟨_,rg⟩:=S.dg (K.au r) hr (K.au v) (S.cu hvr);apply K.bt
 exact S.jk
   (K.au v) (K.au w) (K.au r) hvw hvr vg wg rg
set_option maxHeartbeats 1500000 in
theorem lq {v w:K.Class}
 (hv:¬ S.Branch (K.aj v))
 (hw:¬ S.Branch (K.aj w))
 (hvw:K.di v w) {a b:K.Class}
   (hva:K.di v a) (hwb:K.di w b):K.di a b:=by
 obtain ⟨_,vg⟩:=S.dg (K.au v) hv (K.au w) hvw;obtain ⟨_,wg⟩:=S.dg (K.au w) hw (K.au v) (S.cu hvw)
 exact S.kg (K.au v) (K.au w)
   hvw vg wg (K.au a) (K.au b) hva hwb
set_option maxHeartbeats 1500000 in
theorem pn {g z:Graph} (width:g.length=n)
 (outside:∀ (v:K.Class) j,g.length ≤ j->arc g v.val j=false)
 (on:∀ v w:K.Class,arc g v.val w.val=true->K.di v w)
 (off:∀ v w:K.Class,arc z v.val w.val=true->¬ K.di v w)
 {cap:Nat} (bound:S.bl<=cap) (iz:qh g z K.al cap=true) :
   K.al∈ei g z cap:=by
 apply nn _ _ _ iz
 . intro i h
   rw [width] at h;exact K.oz i h
 . rw [width,K.jz]
   exact (S.gq K.fq).trans bound
 . intro p hp useP selected prior
   let v:K.Class:=⟨p,width ▸ hp⟩
   have vUn:=(K.cL v).mp useP
   have idx (q:Nat) (hq:q∈selected):q < n :=
     width ▸ (prior q hq).2.1
   let point (q:Nat) (hq:q∈selected):K.Class:=⟨q,idx q hq⟩
   have pointUn (q:Nat) (hq:q∈selected):¬ S.Branch (K.aj (point q hq)) :=
     (K.cL (point q hq)).mp (prior q hq).2.2
   have noConflict (a b:K.Class) (aUn:¬ S.Branch (K.aj a))
       (bUn:¬ S.Branch (K.aj b)):hH g z a.val b.val=false:=by
     apply lY (outside b);intro hab i j hi hj hai hbj
     let x:K.Class:=⟨i,width ▸ hi⟩
     let y:K.Class:=⟨j,width ▸ hj⟩
     have hxy:=K.lq aUn bUn (on a b hab) (on a x hai) (on b y hbj)
     refine ⟨Bool.eq_false_iff.mpr (fun yes=>off x y yes hxy),?_⟩
     intro eq;have coincide:y=x:=Fin.ext eq.symm;rw [coincide] at hxy;exact K.ly x hxy
   apply mA
   . intro q hq
     exact kB hp
       (noConflict v (point q hq) vUn (pointUn q hq))
       (noConflict (point q hq) v (pointUn q hq) vUn)
   . intro q hq r hr hpq hpr
     exact congrArg (fun w:K.Class=>w.val) (K.ik vUn (pointUn q hq) (pointUn r hr)
       (on v (point q hq) hpq) (on v (point r hr) hpr))
   . intro q hq hpq r hr
     apply Bool.eq_false_iff.mpr;intro hqr
     have eq:=K.ik (pointUn q hq) vUn (pointUn r hr)
       ((K.lp v (point q hq)).mp (on v (point q hq) hpq))
       (on (point q hq) (point r hr) hqr)
     have contradictionEq:p=r:=congrArg (fun w:K.Class=>w.val) eq
     have bo:=(prior r hr).1;omega
end X7
end Group4.Fanout
namespace X5
open Group4.Fanout
open Group4.Finite (Q2 Graph bu jq aq kr
 arc ei dk o4 gG)
open Finset
def table:Nat:=12398057740
def fZ (r c:Nat):Bool:=table.testBit (6*r+c)
def tJ:List Nat:=List.range 6
def rn:List Nat:=List.range 6
def oh : List Nat:=List.range 12
def iV (m:Q2) (r c:Nat):Bool :=
 !fZ r c&&m.all (fun (p,q)=>c != q&&(fZ p c==fZ r q))
def gJ:Nat->Nat->Q2->List Q2
 | 0,_,m=>[m]
 | k+1,r,m =>
   gJ k (r+1) m++rn.flatMap (fun c =>
     if iV m r c then gJ k (r+1) (m++[(r,c)]) else [])
def cV:List Q2:=gJ 6 0 []
def ao (m:Q2):List Nat :=
 let paired:=m.map (fun (i,j)=>(1<<<i)|||(1<<<(6+j)))
 let used:=paired.foldl (· ||| ·) 0
 paired++((oh.filter (fun r=>!used.testBit r)).map (fun r=>1<<<r))
def jR (m:Q2) (label:Bool):List (Nat×Nat) :=
 let reps:=ao m
 tJ.flatMap (fun r=>rn.filterMap (fun c =>
  if fZ r c==label then some (bu reps r,bu reps (6+c)) else none))
def fF (m:Q2) (label:Bool):Graph :=
 jq (ao m).length (jR m label)
def dx (cap:Nat):List Q2 :=
 cV.filter fun m=>!(ei (fF m true) (fF m false) cap).isEmpty
def lG (left right:Nat×Nat):Prop :=
 right.2≠left.2/\fZ left.1 right.2=fZ right.1 left.2
def p9 (lo span:Nat) (past future:Q2):Prop :=
 (∀ a∈future,lo ≤ a.1/\a.1 < lo+span/\a.2 < 6/\fZ a.1 a.2=false) ∧
 future.Pairwise (fun a b=>a.1 < b.1/\lG a b) ∧
 ∀ a∈past,∀ b∈future,lG a b
theorem kI (span lo:Nat) (past future:Q2)
   (valid:p9 lo span past future):past++future∈gJ span lo past:=by
 induction span generalizing lo past future with
 | zero =>
   cases future with
   | nil=>simp [gJ]
   | cons a tail =>
     have needs:=valid.1 a (by simp);omega
 | succ span ih =>
   rcases future with _|⟨head,tail⟩
   . rw [gJ]
     apply List.mem_append_left;exact ih (lo+1) past [] (by simp [p9])
   . have headSpec:=valid.1 head (by simp)
     have split:=List.pairwise_cons.mp valid.2.1
     by_cases atHead : head.1 = lo
     . rw [gJ]
       apply List.mem_append_right;apply List.mem_flatMap.mpr
       refine ⟨head.2,List.mem_range.mpr headSpec.2.2.1,?_⟩
       have oldCompatible:=fun a m=>valid.2.2 a m head (by simp)
       have good:iV past lo head.2=true:=by
         simp only [iV,Bool.and_eq_true]
         refine ⟨by simpa [<- atHead] using headSpec.2.2.2,?_⟩
         apply List.all_eq_true.mpr;intro a m;obtain ⟨ne,eq⟩:=oldCompatible a m;simpa [Bool.and_eq_true,← atHead] using And.intro ne eq
       rw [ite_eq_left good]
       have entry:(lo,head.2)=head:=by exact Prod.ext atHead.symm rfl
       rw [entry];change (past++([head]++tail))∈gJ span (lo+1) (past++[head]);rw [<- List.append_assoc];apply ih (lo+1) (past++[head]) tail
       refine ⟨?_,split.2,?_⟩
       . intro b hb
         have h:=valid.1 b (List.mem_cons_of_mem _ hb);have strict:=(split.1 b hb).1;exact ⟨by omega,by omega,h.2.2⟩
       . intro a ma b mb
         rcases List.mem_append.mp ma with old|hit
         . exact valid.2.2 a old b (List.mem_cons_of_mem _ mb)
         . obtain rfl:=List.mem_singleton.mp hit
           exact (split.1 b mb).2
     . rw [gJ]
       apply List.mem_append_left;apply ih (lo+1) past (head::tail)
       refine ⟨?_,valid.2⟩
       intro b mb;have h:=valid.1 b mb
       have bottom:lo+1<=b.1:=by
         rcases List.mem_cons.mp mb with rfl|ht
         . omega
         . have strict:=(split.1 b ht).1
           omega
       exact ⟨bottom,by omega,h.2.2⟩
theorem pV {pairs:Q2} (valid:p9 0 6 [] pairs):pairs∈cV:=by simpa [cV] using kI 6 0 [] pairs valid
def fX (m:Q2) (q:Nat):Nat :=
 (oh.find? (fun x=>bu (ao m) x==q)).getD 0
def lB (m:Q2) (v w:Nat):Bool :=
 v==w||m.any fun p=>(v==p.1&&w==6+p.2)||(w==p.1&&v==6+p.2)
def oO (m:Q2):Bool :=
 (oh.all fun v=>decide (bu (ao m) v < (ao m).length)) &&
 (oh.all fun v=>oh.all fun w =>
  (bu (ao m) v==bu (ao m) w)==lB m v w) &&
 ((List.range (ao m).length).all fun q =>
  decide (fX m q < 12) &&
   (bu (ao m) (fX m q)==q))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem mO:cV.all oO=true:=by decide +kernel
theorem kN {m:Q2} (hm:m∈cV):oO m=true :=
 List.all_eq_true.mp mO m hm
theorem jV {m:Q2} (hm:m∈cV) {v:Nat} (hv:v < 12) :
   bu (ao m) v < (ao m).length:=by
 have h:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (kN hm)).1).1;exact of_decide_eq_true (List.all_eq_true.mp h v (List.mem_range.mpr hv))
theorem oN {m:Q2} (hm:m∈cV) {v w:Nat}
 (hv:v < 12) (hw:w < 12) :
 bu (ao m) v=bu (ao m) w ↔
     v=w\/∃ p∈m,(v=p.1/\w=6+p.2)\/(w=p.1/\v=6+p.2):=by
 have h₁ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (kN hm)).1).2
 have h₂ := List.all_eq_true.mp (List.all_eq_true.mp h₁ v (List.mem_range.mpr hv)) w
   (List.mem_range.mpr hw)
 have h:=beq_iff_eq.mp h₂
 calc
   _↔((bu (ao m) v==bu (ao m) w)=true):=beq_iff_eq.symm
   _↔_:=by rw [h];simp [lB,Bool.and_eq_true]
theorem iF {m:Q2} (hm:m∈cV) {q:Nat}
 (hq:q < (ao m).length) :
   fX m q < 12/\bu (ao m) (fX m q)=q:=by
 have h₁ := (Bool.and_eq_true_iff.mp (kN hm)).2;have h₂ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₁ q (List.mem_range.mpr hq));exact ⟨of_decide_eq_true h₂.1,beq_iff_eq.mp h₂.2⟩
theorem lw {m:Q2} {label:Bool} {a b:Nat} :
 (a,b)∈jR m label↔∃ r < 6,∃ c < 6,fZ r c=label ∧
     bu (ao m) r=a/\bu (ao m) (6+c)=b:=by
 unfold jR;rw [List.mem_flatMap]
 constructor
 . rintro ⟨r,hr,hm⟩
   obtain ⟨c,hc,he⟩:=List.mem_filterMap.mp hm;have rr:=List.mem_range.mp hr;have cc:=List.mem_range.mp hc
   by_cases h : fZ r c = label
   . have ec:bu (ao m) r=a/\bu (ao m) (6+c)=b:=by
       simpa [h] using he
     exact ⟨r,rr,c,cc,h,ec.1,ec.2⟩
   . simp [h] at he
 . rintro ⟨r,hr,c,hc,h,hea,heb⟩
   refine ⟨r,List.mem_range.mpr hr,?_⟩
   exact List.mem_filterMap.mpr ⟨c,List.mem_range.mpr hc,by simp [h,hea,heb]⟩
theorem jQ (m:Q2) (label:Bool) :
  (fF m label).length=(ao m).length:=by simp [fF,jq]
theorem jF {m:Q2} (hm:m∈cV) {label i j}
 (hi:i < (ao m).length) (hj:(ao m).length<=j) :
   (aq (fF m label) i).testBit j=false:=by
 apply Bool.eq_false_iff.mpr;intro on;obtain ⟨⟨a,b⟩,he,side⟩:=(kr (jR m label) hi).mp on;obtain ⟨r,hr,c,hc,_,ea,eb⟩:=lw.mp he
 rcases side with ⟨_,x⟩|⟨_,x⟩
 . change b=j at x
   have idx:bu (ao m) (6+c) < (ao m).length :=
     jV hm (by omega)
   rw [eb,x] at idx;omega
 . change a=j at x
   have idx:bu (ao m) r < (ao m).length :=
     jV hm (by omega)
   rw [ea,x] at idx;omega
theorem jX {m:Q2} (hm:m∈cV) {label i j}
 (on:(aq (fF m label) i).testBit j=true) :
   i < (ao m).length/\j < (ao m).length:=by
 have hi:i < (ao m).length:=by
   by_contra! h
   unfold aq at on
   have o:=List.getD_eq_default (fF m label) 0 (n:=i)
     (by simpa [jQ] using h)
   rw [o,Nat.zero_testBit] at on
   contradiction
 refine ⟨hi,?_⟩
 by_contra! hj
 rw [jF hm hi hj] at on
 contradiction
section EndMatching
variable {α : Type}
noncomputable def hO (left:Fin 6 -> α) (right:Fin 6 -> α) (r:Fin 6):Option (Fin 6):=by
 classical
 exact if h:∃ c,left r=right c then some (Classical.choose h) else none
private noncomputable def fi (left:Fin 6 -> α) (right:Fin 6 -> α) (r:Fin 6):Option (Nat×Nat) :=
 (hO left right r).map fun c=>(r.val,c.val)
noncomputable def g5 (left:Fin 6 -> α) (right:Fin 6 -> α):Q2 :=
 (List.finRange 6).filterMap (fi left right)
theorem rE {left:Fin 6 -> α} {right:Fin 6 -> α} {r c}
   (h:hO left right r=some c):left r=right c:=by
 unfold hO at h
 split_ifs at h with has
 . have eq:=Option.some.inj h
   rw [←eq];exact Classical.choose_spec has
theorem oW {left:Fin 6 -> α} {right:Fin 6 -> α} {r c}
 (inj:Function.Injective right) (eq:left r=right c) :
   hO left right r=some c:=by
 have has:∃ c',left r=right c':=⟨c,eq⟩;unfold hO;rw [dite_eq_left has];exact congrArg some (inj ((Classical.choose_spec has).symm.trans eq))
theorem jY {left:Fin 6 -> α} {right:Fin 6 -> α} {r p}
 (h:fi left right r=some p) :
   ∃ c:Fin 6,p=(r.val,c.val)/\left r=right c:=by
 cases eq : hO left right r with
 | none=>simp [fi,eq] at h
 | some c =>
   have pe:(r.val,c.val)=p:=by simpa [fi,eq] using h
   exact ⟨c,pe.symm,rE eq⟩
theorem mX {left:Fin 6 -> α} {right:Fin 6 -> α} (inj:Function.Injective right)
   (r:Fin 6) (c:Fin 6):(r.val,c.val)∈g5 left right↔left r=right c:=by
 constructor
 . intro h
   obtain ⟨r',_,hr⟩:=List.mem_filterMap.mp h;obtain ⟨c',indices,eq⟩:=jY hr;have rr:r=r':=Fin.ext (congrArg Prod.fst indices);have cc:c=c':=Fin.ext (congrArg Prod.snd indices);simpa [rr,cc] using eq
 . intro h
   apply List.mem_filterMap.mpr
   refine ⟨r,by simp,?_⟩
   simp [fi,oW inj h]
theorem gv {left:Fin 6 -> α} {right:Fin 6 -> α}
 (rowInj:Function.Injective left)
 (zero:∀ r c,left r=right c->fZ r.val c.val=false)
 (cross:∀ r r' c c',left r=right c->left r'=right c' →
 fZ r.val c'.val=fZ r'.val c.val) :
   p9 0 6 [] (g5 left right):=by
 refine ⟨?_,?_,by simp⟩
 . intro p hp
   obtain ⟨r,_,ok⟩:=List.mem_filterMap.mp hp;obtain ⟨c,rfl,eq⟩:=jY ok;exact ⟨Nat.zero_le _,by simp,c.isLt,zero _ _ eq⟩
 . unfold g5
   refine List.Pairwise.filterMap _ ?_ (List.pairwise_lt_finRange 6)
   intro r r' strict p hp p' hp';obtain ⟨c,rfl,eq⟩:=jY hp;obtain ⟨c',rfl,eq'⟩:=jY hp'
   refine ⟨strict,?_,cross _ _ _ _ eq eq'⟩
   intro same;have hh:c'=c:=Fin.ext same;have rr:=rowInj (eq.trans ((congrArg right hh.symm).trans eq'.symm));exact (ne_of_lt strict) rr
variable {N:Nat} {D:OrderedCircuit N} (S:D.X4)
variable {left:Fin 6->Fin N} {right:Fin 6->Fin N}
variable (leftInput:∀ r,left r∈D.input) (rightInput:∀ c,right c∈D.input)
variable (agreesPairs:∀ r c,S.Adj (left r) (right c)↔fZ r.val c.val=true)
theorem oS :
  ∀ r r':Fin 6,r≠r'->∃ c:Fin 6,fZ r.val c.val≠fZ r'.val c.val:=by decide +kernel
theorem p5 :
  ∀ c c':Fin 6,c≠c'->∃ r:Fin 6,fZ r.val c.val≠fZ r.val c'.val:=by decide +kernel
include leftInput agreesPairs in
theorem jT:Function.Injective (D.ap ∘ left):=by
 intro r r' same
 by_contra ne
 obtain ⟨c,bad⟩:=oS r r' ne;apply bad;apply Bool.eq_iff_iff.mpr;rw [<- agreesPairs r c,← agreesPairs r' c];exact S.ef (leftInput r) (leftInput r') same (right c)
include rightInput agreesPairs in
theorem jU:Function.Injective (D.ap ∘ right):=by
 intro c c' same
 by_contra ne
 obtain ⟨r,bad⟩:=p5 c c' ne;apply bad;apply Bool.eq_iff_iff.mpr;rw [<- agreesPairs r c,← agreesPairs r c'];have eq:=S.ef (rightInput c) (rightInput c') same (left r)
 exact ⟨fun h=>S.cu (eq.mp (S.cu h)),
  fun h=>S.cu (eq.mpr (S.cu h))⟩
include leftInput rightInput agreesPairs in
theorem oF (r:Fin 6) (c:Fin 6) (eq:D.ap (left r)=D.ap (right c)) :
  fZ r.val c.val=false:=by apply Bool.eq_false_iff.mpr;intro yes;exact S.eo (leftInput r) (rightInput c) ((agreesPairs r c).mpr yes) eq
include leftInput rightInput agreesPairs in
theorem nL (r r':Fin 6) (c c':Fin 6)
 (eq:D.ap (left r)=D.ap (right c))
 (eq':D.ap (left r')=D.ap (right c')) :
  fZ r.val c'.val=fZ r'.val c.val:=by
 apply Bool.eq_iff_iff.mpr;rw [<- agreesPairs r c',← agreesPairs r' c];have a:=S.ef (leftInput r) (rightInput c) eq (right c');have b:=S.ef (leftInput r') (rightInput c') eq' (right c)
 exact ⟨fun h=>b.mpr (S.cu (a.mp h)),
  fun h=>a.mpr (S.cu (b.mp h))⟩
include leftInput rightInput agreesPairs in
theorem rH:p9 0 6 [] (g5 (D.ap ∘ left) (D.ap ∘ right)) :=
 gv (jT S leftInput agreesPairs)
  (oF S leftInput rightInput agreesPairs)
  (nL S leftInput rightInput agreesPairs)
include rightInput agreesPairs in
theorem n4 (r:Fin 6) (c:Fin 6) :
 (r.val,c.val)∈g5 (D.ap ∘ left) (D.ap ∘ right) ↔
 D.ap (left r)=D.ap (right c) :=
 mX (jU S rightInput agreesPairs) r c
end EndMatching
structure Q4 {N:Nat} {D:OrderedCircuit N} (S:D.X4) where
 wire:Fin 12->Fin N
 wire_input:∀ v,wire v∈D.input
 cl:∀ (r:Fin 6) (c:Fin 6),
   S.Adj (wire (Fin.castAdd 6 r)) (wire (Fin.natAdd 6 c))↔fZ r.val c.val=true
namespace Q4
variable {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S)
abbrev row (r:Fin 6):Fin N:=K.wire (Fin.castAdd 6 r)
abbrev col (c:Fin 6):Fin N:=K.wire (Fin.natAdd 6 c)
noncomputable def ag:Q2 :=
 g5 (D.ap ∘ K.row) (D.ap ∘ K.col)
theorem gv:p9 0 6 [] K.ag :=
 rH S (fun _=>K.wire_input _) (fun _=>K.wire_input _) K.cl
theorem jg (r:Fin 6) (c:Fin 6) :
 (r.val,c.val)∈K.ag↔D.ap (K.row r)=D.ap (K.col c) :=
 n4 S (fun _=>K.wire_input _) K.cl r c
theorem kd:Function.Injective (D.ap ∘ K.row) :=
 jT S (fun _=>K.wire_input _) K.cl
theorem gd:Function.Injective (D.ap ∘ K.col) :=
 jU S (fun _=>K.wire_input _) K.cl
theorem du:K.ag∈cV:=pV K.gv
theorem kD (v:Fin 12) (hv:v.val < 6) :
 v=Fin.castAdd 6 (⟨v.val,hv⟩:Fin 6):=Fin.ext rfl
theorem kM (v:Fin 12) (hv:¬ v.val < 6) :
  v=Fin.natAdd 6 (⟨v.val-6,by have:=v.isLt;omega⟩:Fin 6):=by apply Fin.ext;simp;omega
theorem kv (v w:Fin 12) :
 D.ap (K.wire v)=D.ap (K.wire w) ↔
 v=w\/∃ p∈K.ag,
       (v.val=p.1/\w.val=6+p.2)\/(w.val=p.1/\v.val=6+p.2):=by
 constructor
 . intro eq
   by_cases vR : v.val < 6 <;> by_cases wR : w.val < 6
   . left
     rw [kD v vR,kD w wR] at eq;apply Fin.ext
     exact congrArg (fun q:Fin 6=>q.val) (K.kd eq)
   . right
     rw [kD v vR,kM w wR] at eq;have hw:=w.isLt;have yes:=(K.jg ⟨v.val,vR⟩ ⟨w.val-6,by omega⟩).mpr eq;exact ⟨(v.val,w.val-6),yes,Or.inl ⟨rfl,by omega⟩⟩
   . right
     rw [kM v vR,kD w wR] at eq;have hv:=v.isLt;have yes:=(K.jg ⟨w.val,wR⟩ ⟨v.val-6,by omega⟩).mpr eq.symm;exact ⟨(w.val,v.val-6),yes,Or.inr ⟨rfl,by omega⟩⟩
   . left
     rw [kM v vR,kM w wR] at eq;have h:v.val - 6=w.val - 6:=congrArg Fin.val (K.gd eq);exact Fin.ext (by omega)
 . rintro (rfl|⟨p,hp,hpair⟩)
   . rfl
   . obtain ⟨_,pr,pc,_⟩:=K.gv.1 p hp
     let r:Fin 6:=⟨p.1,by simpa using pr⟩
     let c:Fin 6:=⟨p.2,pc⟩
     have same:=(K.jg r c).mp hp
     rcases hpair with ⟨rv,wv⟩|⟨wv,rv⟩
     . have eq1 : v=Fin.castAdd 6 r:=Fin.ext rv
       have eq2 : w=Fin.natAdd 6 c:=Fin.ext (by simpa [c,Nat.add_comm] using wv);simpa only [eq1,eq2] using same
     . have eq1 : w=Fin.castAdd 6 r:=Fin.ext wv
       have eq2 : v=Fin.natAdd 6 c:=Fin.ext (by simpa [c,Nat.add_comm] using rv);simpa only [eq1,eq2] using same.symm
theorem jr (v w:Fin 12) :
 D.ap (K.wire v)=D.ap (K.wire w) ↔
  bu (ao K.ag) v.val=bu (ao K.ag) w.val:=by rw [K.kv,oN K.du v.isLt w.isLt];simp only [Fin.ext_iff]
abbrev Class:=Fin (ao K.ag).length
noncomputable def bk (v:Fin 12):K.Class :=
 ⟨bu (ao K.ag) v.val,jV K.du v.isLt⟩
noncomputable def fp (q:K.Class):Fin 12 :=
 ⟨fX K.ag q.val,
  (iF K.du q.isLt).1⟩
theorem gr (q:K.Class):K.bk (K.fp q)=q :=
 Fin.ext (iF K.du q.isLt).2
theorem je (v:Fin 12) :
  D.ap (K.wire (K.fp (K.bk v)))=D.ap (K.wire v):=by apply (K.jr _ _).mpr;exact congrArg Fin.val (K.gr (K.bk v))
noncomputable def ad:X7 S (ao K.ag).length where
 aj q:=K.wire (K.fp q)
 au q:=K.wire_input (K.fp q)
 bt:=by
   intro p q eq;have same:=(K.jr _ _).mp eq;have idx:K.bk (K.fp p)=K.bk (K.fp q):=Fin.ext same
   rwa [K.gr,K.gr] at idx
theorem eh (v w:Fin 12) :
 K.ad.di (K.bk v) (K.bk w) ↔
   S.Adj (K.wire v) (K.wire w):=by
 have first:=S.ef (K.ad.au _) (K.wire_input v) (K.je v)
  (K.ad.aj (K.bk w))
 have second:=S.ef (K.ad.au _) (K.wire_input w) (K.je w)
  (K.wire v)
 exact first.trans ⟨fun h=>S.cu (second.mp (S.cu h)),
  fun h=>S.cu (second.mpr (S.cu h))⟩
theorem ow (r:Fin 6) (c:Fin 6) :
 (aq K.ad.bj (K.bk (Fin.castAdd 6 r)).val).testBit
  (K.bk (Fin.natAdd 6 c)).val=fZ r.val c.val:=by apply Bool.eq_iff_iff.mpr;rw [K.ad.graph_bit];exact (K.eh _ _).trans (K.cl r c)
theorem dy {label:Bool} {v w:K.Class}
 (h:(aq (fF K.ag label) v.val).testBit w.val=true) :
   (aq K.ad.bj v.val).testBit w.val=label:=by
 obtain ⟨e,he,side⟩:=(kr (jR K.ag label) v.isLt).mp h
 rcases e with ⟨a,b⟩
 obtain ⟨r,hr,c,hc,entry,ea,eb⟩:=lw.mp he
 let rr:Fin 6:=⟨r,hr⟩
 let cc:Fin 6:=⟨c,hc⟩
 have aidx:(K.bk (Fin.castAdd 6 rr)).val=a:=ea;have bidx:(K.bk (Fin.natAdd 6 cc)).val=b:=eb;have direct:=K.ow rr cc;rw [aidx,bidx] at direct;have ev:(aq K.ad.bj a).testBit b=label:=direct.trans entry
 rcases side with ⟨x,y⟩|⟨x,y⟩
 . change a=v.val at x
   change b=w.val at y
   rwa [x,y] at ev
 . change b=v.val at x
   change a=w.val at y;rw [x,y] at ev;apply Bool.eq_iff_iff.mpr;rw [<- ev,K.ad.graph_bit,K.ad.graph_bit];exact K.ad.lp _ _
theorem po {cap:Nat} (bound:S.bl<=cap) :
   K.ad.al∈ei (fF K.ag true) (fF K.ag false) cap:=by
 have width:=jQ K.ag true
 have htrue:∀ a b,arc (fF K.ag true) a b=true →
     arc K.ad.bj a b=true:=by
   intro a b h;obtain ⟨ha,hb⟩:=jX K.du h;exact K.dy (v:=⟨a,ha⟩) (w:=⟨b,hb⟩) h
 have hfalse:∀ a b,arc (fF K.ag false) a b=true →
     arc (gG K.ad.bj) a b=true:=by
   intro a b h;obtain ⟨ha,hb⟩:=jX K.du h
   let v:K.Class:=⟨a,ha⟩
   let w:K.Class:=⟨b,hb⟩
   apply (K.ad.ek v w).mpr;intro adj;have no:=K.dy (v:=v) (w:=w) h;have yes:=(K.ad.graph_bit v w).mpr adj;rw [no] at yes
   contradiction
 have iz:=o4 (width.trans K.ad.fu.symm) htrue hfalse
   (K.ad.rh bound)
 apply K.ad.pn width _ _ _ bound iz
 . intro v j hj
   rw [width] at hj;exact jF K.du v.isLt hj
 . intro v w h
   exact (K.ad.graph_bit v w).mp (htrue _ _ h)
 . intro v w h
   exact (K.ad.ek v w).mp (hfalse _ _ h)
end Q4
end X5
namespace X5
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout
open Group4.Finite (Q2 Graph ei pk dk qh)
structure Q9 where
 ag:Q2
 cv:Graph
 fc:Graph
 conflict:Graph
 masks:List Nat
def Q9.check (row:Q9):Bool :=
 decide (fF row.ag true=row.cv ∧
  fF row.ag false=row.fc ∧
  dk row.cv row.fc=row.conflict ∧
  (pk row.cv row.conflict row.cv.length 0 6 0).filter
   (fun u=>qh row.cv row.fc u 6)=row.masks)
def Q9.cases (row : Q9) : List (Q2 × Nat) :=
 row.masks.map fun u=>(row.ag,u)
theorem Q9.mask_mem {N:Nat} {D:OrderedCircuit N} {S:D.X4}
 (K:Q4 S) (cap:S.bl<=6) {row:Q9}
 (same:row.ag=K.ag) (kN:row.check=true) :
   K.ad.al∈row.masks:=by
 obtain ⟨cv,fc,incompat,iz⟩ :=
   of_decide_eq_true (show decide _=true from kN)
 rw [same] at cv fc;have hit:=K.po cap;unfold ei at hit
 rwa [cv,fc,incompat,iz] at hit
def tD (k raw cur sh:Nat) (acc:List Nat):Nat×Nat×List Nat :=
 match k with
 | 0=>(cur,sh,acc)
 | j+1 =>
   let d:=raw&&&31
   let cur':=cur|||((d&&&15)<<<sh)
   if d < 16 then tD j (raw>>>5) 0 0 (cur'::acc)
   else tD j (raw>>>5) cur' (sh+4) acc
def rL:Nat->List Nat->Nat->Nat->List Nat->List Nat
 | _,[],_,_,acc=>acc
 | lastK,[w],cur,sh,acc=>(tD lastK w cur sh acc).2.2
 | lastK,w::ws,cur,sh,acc =>
   let r:=tD 100 w cur sh acc
   rL lastK ws r.1 r.2.1 r.2.2
def t9 (lastK:Nat) (ws:List Nat):List Nat :=
 (rL lastK ws 0 0 []).reverse
def ny:Nat->List Nat->List (Nat×Nat)×List Nat
 | 0,r=>([],r)
 | k+1,a::b::r =>
   let q:=ny k r
   ((a,b)::q.1,q.2)
 | _+1,_=>([],[])
def rN:Nat->List Nat->List (Q2×List Nat)
 | 0,_=>[]
 | k+1,nm::r =>
   let p:=ny nm r
   match p.2 with
   | np::r2=>(p.1,r2.take np)::rN k (r2.drop np)
   | []=>[]
 | _+1,[]=>[]
def t0 (k lastK:Nat) (ws:List Nat):List (Q2×List Nat) :=
 rN k (t9 lastK ws)
def om:List (Q2×List Nat):=t0 48 1 [0xe34187860204421538297056e0ca508842f04850884197036e0845088429707c17465280621f05e17464280620cb83e0ba31140310fc100c228742528082,0xa063c1f033e180308841d17421148408865c1f01e0c85110221869c088811083c806380c381a49920f2418c9320e6418685a0e831d0f41cbca50102218792,0xc061c1687a0e5e52806110c3c83a0b80f06a0e818705c0f07c1687a0e5a42806110c3c83a0b81e0f80718561381e1785505a1e839708a0184430f601ce033,0xd0f438bc4500c6218e940ce81a7031e0f819f0c018c4214b82b704528c421782428c420db0197036e0c4518841e403683a01f403382e01dc032c06381e033,0xc06580c705c06b81e033c061c1687a1c5c52806310c3c806982e078550740c382e0783e0b43d0e2d2140318861e41700e301a603cc2b09c170dc0f0bc2a82,0x2942218461e6158761d1208a110c230f201a60389061a214a020c230fa0196036c0699214a310423741587606228c4108c34c84a519001187900ea019c034,0xa863518c4000961114840006195422280026c0342d095208a420443091304e114650344d0740c9112a2a3614a0204430911c454402044308c34c06580db03,0x24591144d11c4649b04518821000898a2621882100061e41d00e22a8904508400187905615416838886910f22a88e28c932cc8b2ac8f2f1146200063a4434,0xc1f02e0c85188a018ab408c450083cc0485110a018f9408885009d0144d124c8528c4109004164d9114a311003584a5010801ba41114010806681b02a1246,6]
def ng (ag:Q2):List Nat :=
 (om.lookup ag).getD []
def hU (ag:Q2):Q9 :=
 let cv:=fF ag true
 let fc:=fF ag false
 ⟨ag,cv,fc,dk cv fc,ng ag⟩
def qe : List Q9:=cV.map hU
theorem sG:cV=qe.map Q9.ag:=by simp [qe,List.map_map,Function.comp_def,hU]
def fQ (ag:Q2):Bool :=
 decide (ei (fF ag true) (fF ag false) 6 =
  ng ag)
def fE (start:Nat):List Q2 :=
 (cV.drop start).take 15
theorem pM0 : (fE 0).all fQ=true:=by decide +kernel
theorem t8 : (fE 15).all fQ=true:=by decide +kernel
theorem t7 : (fE 30).all fQ=true:=by decide +kernel
theorem t6 : (fE 45).all fQ=true:=by decide +kernel
theorem t5 : (fE 60).all fQ=true:=by decide +kernel
theorem t4 : (fE 75).all fQ=true:=by decide +kernel
theorem t3 : (fE 90).all fQ=true:=by decide +kernel
theorem sZ:(fE 105).all fQ=true:=by decide +kernel
theorem kF:cV=fE 0++fE 15++fE 30++fE 45++fE 60++fE 75++fE 90++fE 105:=by
 have hlen:cV.length<=120:=by decide +kernel
 have hdrop:cV.drop 120=[]:=List.drop_eq_nil_iff.mpr hlen
 have s:∀ (k k':Nat),k+15=k'->(cV.drop k).take 15++cV.drop k'=cV.drop k:=fun k k' hk=> by
   subst hk;have hd:(cV.drop k).drop 15=cV.drop (k+15):=by simp [List.drop_drop]
   rw [<- hd,List.take_append_drop]
 have hLast:(cV.drop 105).take 15=cV.drop 105:=by
   have h:=s 105 120 rfl;rw [hdrop,List.append_nil] at h;exact h
 unfold fE;symm;simp only [List.append_assoc,hLast,s 90 105 rfl,s 75 90 rfl,s 60 75 rfl,s 45 60 rfl,s 30 45 rfl,s 15 30 rfl,List.drop_zero,List.take_append_drop]
theorem kG:cV.all fQ=true:=by rw [kF];simp only [List.all_append,Bool.and_self,pM0,t8,t7,t6,t5,t4,t3,sZ]
theorem nY:qe.all Q9.check=true:=by rw [qe,List.all_map];apply List.all_eq_true.mpr;intro ag member;have result:=List.all_eq_true.mp kG ag member;simp only [fQ,decide_eq_true_eq] at result;simpa [hU,Q9.check,ei] using result
def gg : List (Q2×Nat):=qe.flatMap Q9.cases
theorem mC {N:Nat} {D:OrderedCircuit N} {S:D.X4}
 (K:Q4 S) (cap:S.bl<=6) :
   (K.ag,K.ad.al)∈gg:=by
 have listed:=K.du;rw [sG] at listed;obtain ⟨row,member,same⟩:=List.mem_map.mp listed;have mask:=row.mask_mem K cap same (List.all_eq_true.mp nY row member);apply List.mem_flatMap.mpr
 refine ⟨row,member,List.mem_map.mpr ?_⟩
 exact ⟨_,mask,by rw [same]⟩
end X5
namespace Group4.Fanout.NoDeadWire
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open OrderedBridge Finset
theorem kR {N : ℕ} (D:OrderedCircuit N) {v:Fin N}
 (no:∀ t,v∉D.ak t) {P Q:Finset (Fin N)}
 (same:∀ w,w≠v->(w∈P↔w∈Q)) :
   ∀ w,w≠v->D.value P w=D.value Q w:=by
 intro w
 induction w using (measure (fun v:Fin N=>v.val)).wf.induction with
 | h w ih =>
   intro ne
   by_cases h : w ∈ D.input
   . rw [D.bq _ _ h,D.bq _ _ h,decide_eq_decide]
     exact same w ne
   . apply D.kx h
     intro u hu
     exact ih u (D.bo hu) (fun e=>no w (e ▸ hu))
theorem iZ {C:Circuit} {hm:Monotone2 C} {hs:fG 12 C}
   (w:iG 12 C) (fe:w.val < 12):w∈(gM 12 C hm hs).input:=by
 change w∈Finset.univ.filter (fun t:iG 12 C=>t.val < 12)
 simp [fe]
theorem k0 {C:Circuit} {hm:Monotone2 C} {hs:fG 12 C}
 {w t:iG 12 C} (h:w∈(gM 12 C hm hs).ak t) :
   w.val∈(gateAt C (t.val - 12)).inputs:=by
 change w∈(if t.val < 12 then ∅
   else Finset.univ.filter (fun v:iG 12 C=>v.val∈(gateAt C (t.val - 12)).inputs)) at h
 split at h
 . simp at h
 . simpa using h
theorem mj {A:Fin 6->Fin 6->Bool} {C:Circuit}
 (hm:Monotone2 C) (hs:fG 12 C)
 (ho:C.output < 12+C.size)
 (rep:Represents A C)
 (rowOff:∀ r,∃ c,A r c=false) (colOff:∀ c,∃ r,A r c=false)
 (rowOn:∀ r,∃ c,A r c=true) (colOn:∀ c,∃ r,A r c=true)
 (w : ℕ) (fe:w < 12) (wo:w≠C.output) :
   ∃ j < C.gates.length,w∈(gateAt C j).inputs:=by
 let D:=gM 12 C hm hs
 let v:iG 12 C:=⟨w,by omega⟩
 let o:iG 12 C:=⟨C.output,ho⟩
 have ne:o≠v:=fun e=>wo (congrArg Fin.val e).symm
 have one:=iT hm hs ho rep rowOff colOff
 by_contra! hn
 have no:∀ t,v∉D.ak t:=by
   intro t hit
   have ht:¬ t.val < 12:=by
     intro h;rw [D.cr _ (iZ t h)] at hit
     simp at hit
   have hit':=k0 (hm:=hm) (hs:=hs) hit;have lim:=t.isLt;change t.val < 12+C.gates.length at lim;exact hn _ (by omega) hit'
 have compare (a b:iG 12 C) (h1 : v=a) :
     D.value {a,b} o=D.value {b} o:=by
   apply kR D no _ o ne;intro u hu
   have ux:u≠a:=fun eq=>hu (eq.trans h1.symm)
   simp [ux]
 by_cases r : w < 6
 . let i:Fin 6:=⟨w,r⟩
   obtain ⟨j,yes⟩:=rowOn i;have val:=i9 hm hs ho i j;rw [rep,yes] at val;have sing:=one (gY C j) (iZ _ (by simp [gY,hV];omega));have same:=compare (i1 C i) (gY C j) (Fin.ext rfl);exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)
 . let j:Fin 6:=⟨w-6,by omega⟩
   obtain ⟨i,yes⟩:=colOn j;have val:=i9 hm hs ho i j;rw [rep,yes] at val;have sing:=one (i1 C i) (iZ _ (by simp [i1,hV];omega));have e:v=gY C j:=Fin.ext (by simp [v,gY,hV,j];omega);have same:=compare (gY C j) (i1 C i) e
   have perm:({gY C j,i1 C i} : Finset (iG 12 C)) =
       {i1 C i,gY C j} :=by rw [Finset.pair_comm]
   rw [perm] at same;exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)
end Group4.Fanout.NoDeadWire
namespace X5
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout OrderedBridge Finset
abbrev gP (i j:Fin 6):Bool:=Nat.testBit 12398057740 (6*i.val+j.val)
private theorem kb {C:Circuit} {mono:Monotone2 C} {binary:fG 12 C}
   {w:iG 12 C} : w∈(gM 12 C mono binary).input↔w.val < 12:=by
 change w∈univ.filter (fun x:iG 12 C=>x.val < 12)↔_
 simp
theorem pR {C:Circuit} {mono:Monotone2 C} {binary:fG 12 C}
 (v:Fin 12):hV C v∈(gM 12 C mono binary).input :=
 kb.mpr v.isLt
theorem mV {C:Circuit} {mono:Monotone2 C} {binary:fG 12 C} :
   (gM 12 C mono binary).input.card=12:=by
 have e:(gM 12 C mono binary).input=(univ:Finset (Fin 12)).image (hV C):=by
   ext w
   rw [kb,mem_image];simp only [mem_univ,true_and]
   exact ⟨fun h=>⟨⟨w.val,h⟩,Fin.ext rfl⟩,fun ⟨v,eq⟩=>eq ▸ v.isLt⟩
 rw [e,card_image_of_injective]
 . simp
 . exact fun _ _ eq=>Fin.ext (congrArg (fun w:iG 12 C=>w.val) eq)
def lU:BitVec 36:=12398057740
def roots:List (BitVec 36) :=
 [63,4032,258048,16515072,1056964608,67645734912,
  1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def mQ (p:Fin 36) (i:Fin 12):Bool :=
 decide (i.val=p.val / 6\/i.val=6+p.val % 6)
def pK (r c:Fin 6):Fin 36 :=
 ⟨6*r.val+c.val,by omega⟩
theorem rK:∀ (r c:Fin 6),
   Group4.Sized.readBit (pK r c).val lU=gP r c:=by decide +kernel
theorem oC:∀ (r c:Fin 6),List.ofFn (mQ (pK r c))=oneEach r c:=by decide +kernel
theorem rV:∀ p:Fin 36,
   roots.map (Group4.Sized.readBit p.val)=List.ofFn (mQ p):=by decide +kernel
theorem rB (p:Fin 36):∃ (r c:Fin 6),pK r c=p:=by
 let r:Fin 6:=⟨p.val / 6,by omega⟩
 let c:Fin 6:=⟨p.val % 6,by omega⟩
 refine ⟨r,c,Fin.ext ?_⟩
 change 6*(p.val/6)+p.val % 6=p.val;omega
theorem kw {C:Circuit} :
   Group4.Sized.jv mQ lU C↔Represents gP C:=by
 constructor
 . intro good r c
   have value:=good (pK r c)
   rwa [oC,rK] at value
 . intro good p
   obtain ⟨r,c,rfl⟩:=rB p;rw [oC,rK];exact good r c
theorem sS {C:Circuit} (h:Monotone2 C) (correct:Represents gP C) :
 ∃ D:Circuit,Monotone2 D/\Represents gP D/\D.size ≤ C.size ∧
 fG 12 D/\D.output+1=12+D.size ∧
     ∀ E:Circuit,Monotone2 E->Represents gP E->D.size ≤ E.size:=by
 obtain ⟨D,legal,answer,budget,binary,last,best⟩ :=
   Group4.Sized.ox mQ roots (by decide +kernel) rV lU
     (by decide +kernel) h (kw.mpr correct)
 exact ⟨D,legal,kw.mp answer,budget,binary,last,
   fun E hm hr=>best E hm (kw.mpr hr)⟩
set_option maxHeartbeats 800000 in
theorem kh
 (reject:∀ {N:Nat} {D:OrderedCircuit N} {S:D.X4}
 (K:Q4 S),S.bl<=6 →
 (K.ag,K.ad.al)∈gg->False)
 (C:Circuit) (mono:Monotone2 C) (_reads:ReadsBack 12 C)
   (rep:Represents gP C):18<=C.size:=by
 by_contra! fe
 obtain ⟨D,legal,answer,size,binary,last,minimal⟩:=sS mono rep
 have used:∀ w < 12+D.size,w≠D.output →
     ∃ j < D.gates.length,w∈(gateAt D j).inputs:=by
   refine NoDeadWire.ms legal binary last (P:=Represents gP) ?_ ?_ ?_
   . exact NoDeadWire.mj legal binary (by omega) answer
       (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
   . intro E same r c
     exact (same _ (by simp [oneEach])).symm.trans (answer r c)
   . intro E hm _ _ hE
     exact minimal E hm hE
 let S:=sD legal binary last used answer (by decide +kernel) (by decide +kernel)
 let K:Q4 S := {
   wire:=hV D
   wire_input:=fun v=>pR v
   cl:=by
     intro r c
     change (gM 12 D legal binary).value {i1 D r,gY D c}
       ⟨D.output,by omega⟩=true↔fZ r.val c.val=true
     rw [i9 legal binary,answer r c];rfl
 }
 have count:=S.oc (by omega:0 < 12+D.size);rw [mV] at count
 have cap:S.bl<=6:=by omega
 exact reject K cap (mC K cap)
end X5
namespace Group4.Fanout.OrderedCircuit.X4
open Finset
variable {N:Nat} {D:OrderedCircuit N} (S:D.X4)
def OnSide (_:D.X4) (gate vertex parent:Fin N):Prop :=
 D.cg gate=false/\parent∈D.ak gate/\D.value {vertex} parent=true ∧
   ∀ other∈D.ak gate,other≠parent->D.value {vertex} other=false
theorem sc {g v a b:Fin N} (ha:S.OnSide g v a) (hb:S.OnSide g v b):a=b:=by
 by_contra ne
 have notB:=ha.2.2.2 b hb.2.1 (Ne.symm ne);exact Bool.false_ne_true (notB.symm.trans hb.2.2.1)
theorem jb {g v a b:Fin N} (hg:D.cg g=false)
 (ha:a∈D.ak g) (hb:b∈D.ak g) (neq:a≠b)
 (yes:D.value {v} a=true) (no:D.value {v} b=false) :
   S.OnSide g v a:=by
 refine ⟨hg,ha,yes,?_⟩
 intro w hw hn;rw [gR ha hb neq,mem_insert,mem_singleton] at hw;exact (hw.resolve_left hn) ▸ no
theorem qz {v w:Fin N} (hv:v∈D.input) (hw:w∈D.input) (h:S.Adj v w) :
   ∃ g a b,a≠b/\S.OnSide g v a/\S.OnSide g w b:=by
 obtain ⟨g,op,_,_,a,ha,b,hb,ne,vA,wA,vB,wB⟩:=S.qc hv hw h
 exact ⟨g,a,b,ne,S.jb op ha hb ne vA vB,
   S.jb op hb ha ne.symm wB wA⟩
theorem og {u g:Fin N} (hu:u∈D.input) (exit:D.cq u g) :
   S.OnSide g u (D.ap u):=by
 refine ⟨exit.2,D.dv exit,S.kz hu,?_⟩
 intro w hw hne;apply Bool.eq_false_iff.mpr;intro yes;exact D.gm exit hw hne ((D.eg hu exit w).mp yes)
theorem nf {u v g:Fin N} (hu:u∈D.input) (hv:v∈D.input)
 (edge:S.Adj u v) (exit:D.cq u g) :
   ∃ parent,parent≠D.ap u/\S.OnSide g v parent:=by
 obtain ⟨z,hz,ne⟩:=D.ji exit
 have zero:D.value {v} (D.ap u)=false:=by
   apply Bool.eq_false_iff.mpr;intro yes;exact (S.gl hu hv yes) edge
 exact ⟨z,ne,S.jb exit.2 hz (D.dv exit) ne
   (S.js hu hv edge exit hz ne) zero⟩
theorem lg {u v g:Fin N} (hu:u∈D.input)
 (h:S.OnSide g v (D.ap u)) :
 ∀ w,S.Adj u w->S.Adj v w:=S.cn hu h.2.2.1
theorem lk {g v a:Fin N} (side:S.OnSide g v a) :
   g∈fU D.ak (S.ar v):=by
 rcases side with ⟨op,ha,ar,other⟩
 have gi:g∉D.input:=by
   intro gi;simp [D.cr _ gi] at ha
 have ne:∃ b∈D.ak g,b≠a:=by
   have card:=D.cz _ gi
   obtain ⟨b,hb⟩:=card_pos.mp (show 0 < ((D.ak g).erase a).card by
     rw [card_erase_of_mem ha,card]
     decide)
   exact ⟨b,mem_of_mem_erase hb,ne_of_mem_erase hb⟩
 obtain ⟨b,hb,bne⟩:=ne
 have off:g∉S.ar v:=by
   intro live;have yes:=S.bf.mp live;rw [D.cK _ _ gi,ite_eq_right (by simp [op]),decide_eq_true_eq] at yes;exact Bool.false_ne_true ((other b hb bne).symm.trans (yes b hb))
 simp only [fU,mem_filter,mem_univ,true_and];exact ⟨off,a,S.bf.mpr ar,ha⟩
theorem sf {v:Fin N} (hv:v∈D.input) (branch:Finset (Fin N))
 (eachBranch:∀ w∈branch,2 ≤ D.be w) (gates:Finset (Fin N))
 (counted:∀ g∈gates,∃ parent,S.OnSide g v parent) :
   gates.card<=1+(S.ar v ∩ branch).card+(S.bl - branch.card):=by apply Nat.le_trans _ (S.fy hv branch eachBranch);apply card_le_card;intro g hg;obtain ⟨p,hp⟩:=counted g hg;exact S.lk hp
end Group4.Fanout.OrderedCircuit.X4
namespace Group4.CutCheck
structure Cut where
 posA:Nat
 posB:Nat
 negA:Nat
 negB:Nat
 pinA:Nat
 pinB:Nat
deriving DecidableEq
def flip (c:Cut):Cut :=
 ⟨c.posB,c.posA,c.negB,c.negA,c.pinB,c.pinA⟩
def jK (v:Nat) (c:Cut):Cut :=
 if c.posA.testBit v then c else flip c
def touches (v:Nat) (c:Cut):Bool:=(c.posA|||c.posB).testBit v
def pY (a b:Cut):Option Cut :=
 let r:Cut:=⟨a.posA|||b.posA,a.posB|||b.posB,a.negA|||b.negA,
   a.negB|||b.negB,a.pinA|||b.pinA,a.pinB|||b.pinB⟩
 if (r.posA&&&r.posB) != 0||(r.posA&&&r.negA) != 0||(r.posB&&&r.negB) != 0 ||
     (a.pinA != 0&&b.pinA != 0)||(a.pinB != 0&&b.pinB != 0)
 then none else some r
def jM {α : Type} : List α -> List (α × List α)
 | []=>[]
 | h::t=>(h,t)::(jM t).map fun (x,rest)=>(x,h::rest)
def iM {α : Type} : List α -> List (α × α × List α)
 | []=>[]
 | a::rest =>
   (jM rest).map (fun (b,iA)=>(a,b,iA)) ++
   (iM rest).map (fun (b,c,iA)=>(b,c,a::iA))
def next (v:Nat) (cuts:List Cut):List (List Cut) :=
 let used:=cuts.filter (touches v)
 let other:=cuts.filter (fun c=>!touches v c)
 (iM used).filterMap fun (a,b,rest) =>
  (pY (jK v a) (jK v b)).map fun output=>output::(rest++other)
def oD (cap:List Nat) (cuts:List Cut) (v:Nat):Nat :=
 ((cuts.filter (touches v)).length - cap.getD v 0)
theorem lP {α : Type} (prior after:List α) (bB : α) :
   (bB,prior++after)∈jM (prior++bB::after):=by
 induction prior with
 | nil=>simp [jM]
 | cons a rest ih =>
   rw [List.cons_append,List.cons_append,jM];apply List.mem_cons_of_mem;exact List.mem_map.mpr ⟨(bB,rest++after),ih,rfl⟩
theorem jB {α : Type} (prior between after:List α) (a b : α) :
 (a,b,prior++between++after) ∈
     iM (prior++a::(between++b::after)):=by
 induction prior with
 | nil =>
   apply List.mem_append_left;exact List.mem_map.mpr ⟨(b,between++after),lP between after b,rfl⟩
 | cons x rest ih =>
   rw [List.cons_append,List.cons_append,List.cons_append,iM];apply List.mem_append_right;exact List.mem_map.mpr ⟨(a,b,rest++between++after),ih,rfl⟩
end Group4.CutCheck
namespace Group4.CutCheck
def nS (a b:Cut):Bool :=
 if !Nat.beq a.posA b.posA then Nat.blt a.posA b.posA
 else if !Nat.beq a.posB b.posB then Nat.blt a.posB b.posB
 else if !Nat.beq a.negA b.negA then Nat.blt a.negA b.negA
 else Nat.ble a.negB b.negB
def insert (x:Cut):List Cut->List Cut
 | []=>[x]
 | y::ys=>if nS x y then x::y::ys else y::insert x ys
def hD (cuts:List Cut):List Cut :=
 cuts.foldr (fun c rest=>let d:=flip c;insert (if nS c d then c else d) rest) []
end Group4.CutCheck
namespace Group4.CutCheck
structure Model (cap:List Nat) where
 side:Nat->Nat->Bool->Bool
 opposite:∀ gate v,side gate v false=true->side gate v true=false
 capacity:∀ (v:Nat) (gates:List Nat),gates.Nodup →
   (∀ g∈gates,∃ b,side g v b=true)->gates.length ≤ cap.getD v 0
structure X9 {cap:List Nat} (M:Model cap) (c:Cut) (g:Nat) (o:Bool):Prop where
 left:∀ v,c.posA.testBit v=true->M.side g v o=true
 right:∀ v,c.posB.testBit v=true->M.side g v (!o)=true
 ed:∀ v,c.negA.testBit v=true->M.side g v o=false
 dt:∀ v,c.negB.testBit v=true->M.side g v (!o)=false
def mR (c:Cut):Prop:=c.pinA=0/\c.pinB=0
def hX {cap:List Nat} (M:Model cap) (board:List Cut):Prop :=
 ∀ c∈board,mR c/\∃ code:Nat×Bool,X9 M c code.1 code.2
private theorem lx {cap:List Nat} (M:Model cap)
 {g v:Nat} {o:Bool} (a:M.side g v o=true)
   (b:M.side g v (!o)=true):False:=by
 cases o
 . exact Bool.false_ne_true ((M.opposite g v a).symm.trans b)
 . exact Bool.false_ne_true ((M.opposite g v b).symm.trans a)
private theorem ka {cap:List Nat} {M:Model cap} {g:Nat} {o:Bool}
   {c:Cut} (h:X9 M c g o):X9 M (flip c) g (!o):=by
 refine ⟨h.right,?_,h.dt,?_⟩
 . simpa [flip] using h.left
 . simpa [flip] using h.ed
theorem kH {cap:List Nat} {M:Model cap} {g v:Nat} {o:Bool}
 {c:Cut} (h:X9 M c g o) (qv:touches v c=true) :
   ∃ color:Bool,X9 M (jK v c) g color/\M.side g v color=true:=by
 rw [touches,Nat.testBit_or,Bool.or_eq_true] at qv
 by_cases yes : c.posA.testBit v = true
 . exact ⟨o,by simpa [jK,yes] using h,h.left _ yes⟩
 . have other:=qv.resolve_left yes
   exact ⟨!o,by simpa [jK,yes] using ka h,h.right _ other⟩
theorem pE {c:Cut} (base:mR c) (v:Nat):mR (jK v c):=by
 rcases base with ⟨a,b⟩
 by_cases has : c.posA.testBit v = true <;> simp [jK,has,mR,flip,a,b]
private theorem iu {p q:Nat}
 (separate:∀ v,p.testBit v=true->q.testBit v=true->False) :
   p&&&q=0:=by
 apply Nat.eq_of_testBit_eq;intro v;simp only [Nat.testBit_and,Nat.zero_testBit]
 cases hp : p.testBit v <;> cases hq : q.testBit v <;> first
 | rfl
 | exact False.elim (separate v hp hq)
private theorem ld {cap:List Nat} {M:Model cap} {g:Nat} {o:Bool}
 {a b:Cut} (ha:X9 M a g o) (hb:X9 M b g o)
   (pa:mR a) (pb:mR b):∃ r,pY a b=some r/\mR r/\X9 M r g o:=by
 let r:Cut:=⟨a.posA|||b.posA,a.posB|||b.posB,a.negA|||b.negA,
   a.negB|||b.negB,a.pinA|||b.pinA,a.pinB|||b.pinB⟩
 have all:X9 M r g o:=by
   constructor
   . intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h;exact h.elim (ha.left v) (hb.left v)
   . intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h;exact h.elim (ha.right v) (hb.right v)
   . intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h;exact h.elim (ha.ed v) (hb.ed v)
   . intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h;exact h.elim (ha.dt v) (hb.dt v)
 have cross:r.posA&&&r.posB=0:=iu
   (fun v x y=>lx M (all.left v x) (all.right v y))
 have absentA:r.posA&&&r.negA=0:=iu
   (fun v x y=>Bool.false_ne_true ((all.ed v y).symm.trans (all.left v x)))
 have absentB:r.posB&&&r.negB=0:=iu
   (fun v x y=>Bool.false_ne_true ((all.dt v y).symm.trans (all.right v x)))
 refine ⟨r,?_,?_,all⟩
 . change
     (if (r.posA&&&r.posB) != 0||(r.posA&&&r.negA) != 0||(r.posB&&&r.negB) != 0 ||
       (a.pinA != 0&&b.pinA != 0)||(a.pinB != 0&&b.pinB != 0)
     then none else some r)=some r
   simp [cross,absentA,absentB,pa.1,pa.2]
 . simp [r,mR,pa.1,pa.2,pb.1,pb.2]
theorem rG {x a:Cut} {board:List Cut}
   (h:x∈insert a board):x=a\/x∈board:=by
 induction board with
 | nil=>simpa [insert] using h
 | cons y ys ih =>
   unfold insert at h
   split at h
   . exact List.mem_cons.mp h
   . rcases List.mem_cons.mp h with same|later
     . exact Or.inr (same ▸ List.mem_cons_self)
     . rcases ih later with head|rest
       . exact Or.inl head
       . exact Or.inr (List.mem_cons_of_mem _ rest)
theorem i2 {cap:List Nat} {M:Model cap} {board:List Cut}
   (h:hX M board):hX M (hD board):=by
 induction board with
 | nil => intro x hx;cases hx
 | cons a list ih =>
   have tail:hX M list:=fun c hc=>h c (List.mem_cons_of_mem _ hc)
   intro c hc
   change c∈insert (if nS a (flip a) then a else flip a) (hD list) at hc
   rcases rG hc with new|old
   . obtain ⟨pins,s,actual⟩:=h a List.mem_cons_self
     rw [new]
     by_cases bo : nS a (flip a) = true
     . simpa [bo] using h a List.mem_cons_self
     . simp only [bo]
       exact ⟨⟨pins.2,pins.1⟩,⟨s.1,!s.2⟩,ka actual⟩
   . exact ih tail c old
private theorem jm {α β : Type} [DecidableEq β] (f : α -> β) (l : List α)
 (duplicated:¬(l.map f).Nodup) :
   ∃ pre mid post a b,l=pre++a::(mid++b::post)/\f a=f b:=by
 induction l with
 | nil=>exact False.elim (duplicated List.nodup_nil)
 | cons a old ih =>
   by_cases ha : f a ∈ old.map f
   . obtain ⟨b,inB,eq⟩:=List.mem_map.mp ha
     obtain ⟨mid,post,form⟩:=List.append_of_mem inB;exact ⟨[],mid,post,a,b,by simp [form],eq.symm⟩
   . have rest:¬List.Nodup (old.map f):=by
       intro yes;exact duplicated (List.nodup_cons.mpr ⟨ha,yes⟩)
     obtain ⟨pre,mid,post,b,c,form,eq⟩:=ih rest;exact ⟨a::pre,mid,post,b,c,by simp [form],eq⟩
theorem rA {cap:List Nat} (M:Model cap) {board:List Cut} {v:Nat}
 (dx:hX M board) (over:0 < oD cap board v) :
   ∃ child∈next v board,hX M child:=by
 classical
 let used:=board.filter (touches v)
 let code (c:Cut):Nat×Bool :=
   if h:c∈board then Classical.choose (dx c h).2 else (0,false)
 have paint (c:Cut) (hc:c∈board):X9 M c (code c).1 (code c).2:=by
   have bB:=Classical.choose_spec (dx c hc).2;simpa [code,hc] using bB
 have isOn (c:Cut) (hc:c∈used):∃ o,M.side (code c).1 v o=true:=by
   have test:=List.mem_filter.mp hc;obtain ⟨color,_,cv⟩:=kH (paint c test.1) test.2;exact ⟨color,cv⟩
 let batch:=used.map (fun c=>(code c).1)
 have duplicate:¬batch.Nodup:=by
   intro no
   have less:=M.capacity v batch no (by
     intro g hg;obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hg
     exact isOn c hc)
   have hf:batch.length=used.length:=by simp [batch]
   change 0 < used.length - cap.getD v 0 at over;omega
 obtain ⟨pre,mid,post,a,b,shape,same⟩:=jm (fun c=>(code c).1) used duplicate
 have ha:a∈used:=by simp [shape]
 have hb:b∈used:=by simp [shape]
 have aTest:=List.mem_filter.mp ha;have bTest:=List.mem_filter.mp hb;obtain ⟨oa,pa,ta⟩:=kH (paint a aTest.1) aTest.2;obtain ⟨ob,pb,tb⟩:=kH (paint b bTest.1) bTest.2;rw [<- same] at pb tb
 have color:oa=ob:=by
   cases oa <;> cases ob
   . rfl
   . exact False.elim (lx M (o:=false) ta tb)
   . exact False.elim (lx M (o:=true) ta tb)
   . rfl
 rw [<- color] at pb
 obtain ⟨out,existsMerge,outZero,outPainted⟩:=ld pa pb
   (pE (dx a aTest.1).1 v) (pE (dx b bTest.1).1 v)
 let other:=board.filter (fun c=>!touches v c)
 let tail:=pre++mid++post
 refine ⟨out::(tail++other),?_,?_⟩
 . apply List.mem_filterMap.mpr
   refine ⟨(a,b,tail),?_,?_⟩
   . change (a,b,tail)∈iM used
     rw [shape];exact jB pre mid post a b
   . change ((pY (jK v a) (jK v b)).map (fun c=>c::(tail++other))) =
       some (out::(tail++other))
     rw [existsMerge];rfl
 . intro c hc
   rcases List.mem_cons.mp hc with rfl|rest
   . exact ⟨outZero,⟨(code a).1,oa⟩,outPainted⟩
   . apply dx
     rcases List.mem_append.mp rest with before|elsewhere
     . have enters:c∈used:=by
         change c∈(pre++mid)++post at before;rw [shape]
         rcases List.mem_append.mp before with bo|later
         . rcases List.mem_append.mp bo with first|middle
           . exact List.mem_append_left _ first
           . exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ middle))
         . exact List.mem_append_right _ (List.mem_cons_of_mem _
             (List.mem_append_right _ (List.mem_cons_of_mem _ later)))
       exact (List.mem_filter.mp enters).1
     . exact (List.mem_filter.mp elsewhere).1
end Group4.CutCheck
namespace Group4.CutCheck
open Finset
open Group4.Finite
open Group4.Fanout
open OrderedCircuit
def gQ (n:Nat) (p:Nat->Bool):Nat :=
 g1 ((List.range n).filter p)
theorem cd {n v:Nat} {p:Nat->Bool} :
   (gQ n p).testBit v=true↔v < n/\p v=true:=by simp [gQ,gE]
def g8 (graph:Graph) (a b:Nat):Bool :=
 (aq graph a).testBit b
def kP (graph:Graph) (u:Nat) (a b:Nat):Bool :=
 decide (a < b)&&(!u.testBit a&&(!u.testBit b&&g8 graph a b))
def nR (a b:Nat):Cut:=⟨1<<<a,1<<<b,0,0,0,0⟩
def j1 (zeros:Graph) (a b:Nat):Bool :=
 (a==b)||g8 zeros a b
def o3 (n:Nat) (graph zeros:Graph) (u a b:Nat):Bool :=
 (u.testBit b&&decide (b≠a)) ||
  (List.range n).any (fun z=>g8 graph a z&&j1 zeros b z)
def mW (n:Nat) (graph:Graph) (u a:Nat):Bool :=
 (List.range n).any fun b=>u.testBit b&&g8 graph a b
def sH (n:Nat) (graph zeros:Graph) (u a:Nat):Cut :=
 ⟨1<<<a,gQ n (g8 graph a),gQ n (o3 n graph zeros u a),
  if mW n graph u a then gQ n (j1 zeros a) else 0,0,0⟩
def mJ (n:Nat) (graph zeros:Graph) (u:Nat):List Cut :=
 ((List.range n).flatMap fun a =>
  (List.range n).filterMap fun b =>
   if kP graph u a b then some (nR a b) else none) ++
  ((List.range n).filterMap fun a =>
   if u.testBit a then some (sH n graph zeros u a) else none)
theorem nZ {n u:Nat} {graph zeros:Graph} {c:Cut}
 (member:c∈mJ n graph zeros u) :
 (∃ a b:Fin n,kP graph u a.val b.val=true/\c=nR a.val b.val) ∨
     (∃ a:Fin n,u.testBit a.val=true/\c=sH n graph zeros u a.val):=by
 rcases List.mem_append.mp member with edge|pin
 . obtain ⟨a,ha,hit⟩:=List.mem_flatMap.mp edge
   obtain ⟨b,hb,found⟩:=List.mem_filterMap.mp hit;have aLt:a < n:=List.mem_range.mp ha;have bLt:b < n:=List.mem_range.mp hb
   by_cases h : kP graph u a b = true
   . exact Or.inl ⟨⟨a,aLt⟩,⟨b,bLt⟩,h,by simpa [h,eq_comm] using found⟩
   . simp [h] at found
 . obtain ⟨a,ha,found⟩:=List.mem_filterMap.mp pin
   have aLt:a < n:=List.mem_range.mp ha
   by_cases h : u.testBit a = true
   . exact Or.inr ⟨⟨a,aLt⟩,h,by simpa [h,eq_comm] using found⟩
   . simp [h] at found
def i4 (n u:Nat):Nat :=
 (List.range n).countP (fun w=>!u.testBit w)
def hF (n:Nat) (graph zeros:Graph) (u v w:Nat):Bool :=
 !u.testBit w&&(List.range n).all (fun z=>!g8 graph w z||!j1 zeros v z)
def nP (n maxExcess:Nat) (graph zeros:Graph) (u v:Nat):Nat :=
 if u.testBit v then 1 else
  1+(maxExcess - i4 n u)+(List.range n).countP (hF n graph zeros u v)
def kV (n maxExcess:Nat) (graph zeros:Graph) (u:Nat):List Nat :=
 (List.range n).map (nP n maxExcess graph zeros u)
theorem pL {n v:Nat} (maxExcess:Nat) (graph zeros:Graph) (u:Nat) (h:v < n) :
   (kV n maxExcess graph zeros u).getD v 0=nP n maxExcess graph zeros u v:=by rw [List.getD_eq_getElem _ _ (by simpa [kV] using h)];simp [kV]
theorem kA (n:Nat) (p:Nat->Bool) :
   (List.range n).countP p=((univ:Finset (Fin n)).filter (fun v=>p v.val=true)).card:=by
 let marks:=(List.range n).filter p
 let indices:=(univ:Finset (Fin n)).filter (fun v=>p v.val=true)
 have eq:marks.toFinset=indices.image Fin.val:=by
   ext j
   rw [List.mem_toFinset,mem_image]
   constructor
   . intro h
     obtain ⟨h1,h2⟩:j < n/\p j=true:=by simpa [marks] using h
     exact ⟨⟨j,h1⟩,by simp [indices,h2],rfl⟩
   . rintro ⟨j,h,rfl⟩
     have k:p j.val=true:=(mem_filter.mp h).2;simp [marks,j.isLt,k]
 have unique:marks.Nodup:=(List.nodup_range (n:=n)).filter _
 calc
   (List.range n).countP p=marks.length:=by simp [marks,List.countP_eq_length_filter]
   _=marks.toFinset.card:=(List.toFinset_card_of_nodup unique).symm
   _=(indices.image Fin.val).card:=by rw [eq]
   _=indices.card:=card_image_of_injective _ Fin.val_injective
section Actual
variable {N n:Nat} {D:OrderedCircuit N} (S:D.X4)
noncomputable def g0 (D:OrderedCircuit N) (g p:Fin N):Bool:=by
 classical
 exact decide (∃ a∈D.ak g,a < p)
theorem iK {g p q:Fin N} (hp:p∈D.ak g)
   (hq:q∈D.ak g) (ne:p≠q):g0 D g q=!g0 D g p:=by
 classical
 unfold g0;rw [gR hp hq ne]
 by_cases less : p < q
 . have notLess:¬ q < p:=not_lt_of_ge (le_of_lt less)
   simp [less,notLess]
 . have reverse:q < p:=lt_of_le_of_ne (le_of_not_gt less) ne.symm
   simp [less,reverse]
noncomputable def fY (rep:Fin n->Fin N) (g v:Nat) (b:Bool):Bool:=by
 classical
 exact if hg:g < N then
  if hv:v < n then
   decide (∃ p,S.OnSide ⟨g,hg⟩ (rep ⟨v,hv⟩) p/\g0 D ⟨g,hg⟩ p=b)
  else false
 else false
theorem fP (rep:Fin n->Fin N) (g:Fin N) (v:Fin n) (b:Bool) :
 fY S rep g.val v.val b=true ↔
  ∃ p,S.OnSide g (rep v) p/\g0 D g p=b:=by simp [fY,g.isLt,v.isLt]
theorem hN (rep:Fin n->Fin N) {g v:Nat} {b:Bool}
   (h:fY S rep g v b=true):g < N/\v < n:=by
 by_cases gOk : g < N
 . by_cases vOk : v < n
   . exact ⟨gOk,vOk⟩
   . simp [fY,gOk,vOk] at h
 . simp [fY,gOk] at h
theorem jG (rep:Fin n->Fin N) (g v:Nat)
  (h:fY S rep g v false=true):fY S rep g v true=false:=by
 obtain ⟨gOk,vOk⟩:=hN S rep h
 let g':Fin N:=⟨g,gOk⟩
 let v':Fin n:=⟨v,vOk⟩
 obtain ⟨a,sideA,colorA⟩:=(fP S rep g' v' false).mp h;apply Bool.eq_false_iff.mpr;intro both;obtain ⟨b,sideB,colorB⟩:=(fP S rep g' v' true).mp both;have e:=S.sc sideA sideB;rw [<- e,colorA] at colorB
 contradiction
theorem kT {v ex g p:Fin N} (vi:v∈D.input)
   (exit:D.cq v ex) (on:S.OnSide g v p):g=ex:=by
 have path:=(D.eg vi exit p).mp on.2.2.1
 rcases D.dp (D.end_spec v) p path with last|⟨next,hnext⟩
 . rw [last] at on
   exact D.dc exit.1 on.2.1
 . have eq:=D.dc hnext.1 on.2.1
   have op:=on.1;rw [eq,hnext.2] at op
   contradiction
theorem oT (rep:Fin n->Fin N) (input:∀ v,rep v∈D.input)
 (separate:Function.Injective (fun v=>D.ap (rep v)))
 (fd:∀ a:Fin n,∃ b:Fin n,S.Adj (rep a) (rep b))
 (graph zeros:Graph) (u maxExcess:Nat)
 (edgeSpec:∀ a b:Fin n,g8 graph a.val b.val=true->S.Adj (rep a) (rep b))
 (noEdge:∀ a b:Fin n,g8 zeros a.val b.val=true->¬ S.Adj (rep a) (rep b))
 (unbranchSpec:∀ a:Fin n,u.testBit a.val=true↔¬ S.Branch (rep a))
 (excessBound:S.bl<=maxExcess) (v:Fin n) (gates:Finset (Fin N))
 (counted:∀ g∈gates,∃ p,S.OnSide g (rep v) p) :
   gates.card<=(kV n maxExcess graph zeros u).getD v.val 0:=by
 classical
 rw [pL _ _ _ _ v.isLt]
 by_cases noFork : u.testBit v.val = true
 . obtain ⟨w,adj⟩:=fd v
   obtain ⟨ex,hex⟩:=S.dg (input v) ((unbranchSpec v).mp noFork) (input w) adj
   have sub:gates ⊆ {ex} :=by
     intro g hg;obtain ⟨p,hp⟩:=counted g hg;exact Finset.mem_singleton.mpr (kT S (input v) hex hp)
   have count:=card_le_card sub;simpa [nP,noFork] using count
 . let forked:=(univ:Finset (Fin n)).filter (fun w=>!u.testBit w.val=true)
   let terminal (w:Fin n):=D.ap (rep w)
   let branch:=forked.image terminal
   have cardBranch:branch.card=i4 n u:=by
     rw [card_image_of_injective forked separate]
     exact (kA n (fun w=>!u.testBit w)).symm
   have each:∀ w∈branch,2 ≤ D.be w:=by
     intro w hw;obtain ⟨j,hj,rfl⟩:=mem_image.mp hw;have off : !u.testBit j.val=true:=(mem_filter.mp hj).2
     have warm:S.Branch (rep j):=by
       by_contra no
       rw [(unbranchSpec j).mpr no] at off
       contradiction
     exact warm
   let sources:=(univ:Finset (Fin n)).filter (fun w=>hF n graph zeros u v.val w.val=true)
   have inclusion:S.ar (rep v) ∩ branch⊆sources.image terminal:=by
     intro w hw;obtain ⟨j,hj,rfl⟩:=mem_image.mp (mem_inter.mp hw).2;have sig:=S.bf.mp (mem_inter.mp hw).1
     have fk (z:Fin n) (edge:g8 graph j.val z.val=true) :
         (!j1 zeros v.val z.val)=true:=by
       cases off : j1 zeros v.val z.val
       . rfl
       exfalso
       have on:=S.cn (input j) sig (rep z) (edgeSpec j z edge)
       rcases Bool.or_eq_true_iff.mp off with same|known
       . have eq:v=z:=Fin.ext (beq_iff_eq.mp same)
         exact S.ju (input z) (eq ▸ on)
       . exact noEdge v z known on
     exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by
       unfold hF;rw [Bool.and_eq_true]
       refine ⟨(mem_filter.mp hj).2,List.all_eq_true.mpr ?_⟩
       intro z hz
       let z':Fin n:=⟨z,List.mem_range.mp hz⟩
       by_cases alt : g8 graph j.val z = true
       . exact Bool.or_eq_true_iff.mpr (Or.inr (fk z' alt))
       . simp [Bool.eq_false_iff.mpr alt]⟩,rfl⟩
   have sigCount:(S.ar (rep v) ∩ branch).card<=(List.range n).countP (hF n graph zeros u v.val):=by
     exact (card_le_card inclusion).trans ((card_image_le).trans
       ((kA n (hF n graph zeros u v.val)).symm.le))
   have spend:=S.sf (input v) branch each gates counted
   have extra:S.bl - branch.card<=maxExcess - i4 n u:=by
     rw [cardBranch];exact Nat.sub_le_sub_right excessBound _
   simp only [nP,noFork,Bool.false_eq_true,ite_false];omega
end Actual
end Group4.CutCheck
namespace Group4.CutCheck
open Finset
open Group4.Finite
open Group4.Fanout
open OrderedCircuit
section Actual
variable {N n:Nat} {D:OrderedCircuit N} (S:D.X4)
theorem jH (rep:Fin n->Fin N) (cap:List Nat)
 (bound:∀ v:Fin n,∀ gates:Finset (Fin N),
 (∀ g∈gates,∃ p,S.OnSide g (rep v) p)->gates.card ≤ cap.getD v.val 0)
 (v:Nat) (gates:List Nat) (unique:gates.Nodup)
 (hit:∀ g∈gates,∃ b,fY S rep g v b=true) :
   gates.length<=cap.getD v 0:=by
 classical
 by_cases vOk : v < n
 . let j:Fin n:=⟨v,vOk⟩
   have bounded (g:Nat) (hg:g∈gates):g < N:=by
     obtain ⟨b,hb⟩:=hit g hg;exact (hN S rep hb).1
   let actual:=(univ:Finset (Fin N)).filter fun g=>g.val∈gates
   have mapEq:actual.image Fin.val=gates.toFinset:=by
     ext k
     rw [mem_image,List.mem_toFinset]
     constructor
     . rintro ⟨g,hg,rfl⟩
       exact (mem_filter.mp hg).2
     . intro hk
       let g:Fin N:=⟨k,bounded k hk⟩
       exact ⟨g,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩
   have count:actual.card=gates.length:=by
     rw [<- List.toFinset_card_of_nodup unique,← mapEq,
       card_image_of_injective actual Fin.val_injective]
   have used:=bound j actual (by
     intro g hg;obtain ⟨b,ok⟩:=hit g.val (mem_filter.mp hg).2;obtain ⟨p,on,_⟩:=(fP S rep g j b).mp ok
     exact ⟨p,on⟩)
   simpa [count,j] using used
 . cases gates with
   | nil=>exact Nat.zero_le _
   | cons g gates =>
     obtain ⟨b,ok⟩:=hit g List.mem_cons_self;exact (vOk (hN S rep ok).2).elim
noncomputable def mL (rep:Fin n->Fin N) (input:∀ v,rep v∈D.input)
 (separate:Function.Injective (fun v=>D.ap (rep v)))
 (fd:∀ a:Fin n,∃ b:Fin n,S.Adj (rep a) (rep b))
 (graph zeros:Graph) (u maxExcess:Nat)
 (edgeSpec:∀ a b:Fin n,g8 graph a.val b.val=true->S.Adj (rep a) (rep b))
 (noEdge:∀ a b:Fin n,g8 zeros a.val b.val=true->¬ S.Adj (rep a) (rep b))
 (unbranchSpec:∀ a:Fin n,u.testBit a.val=true↔¬ S.Branch (rep a))
   (excessBound:S.bl<=maxExcess):Model (kV n maxExcess graph zeros u) where
 side:=fY S rep
 opposite:=jG S rep
 capacity:=jH S rep _
   (oT S rep input separate fd graph zeros u maxExcess edgeSpec noEdge unbranchSpec excessBound)
theorem lZ {a v:Nat} (h:(1<<<a).testBit v=true):v=a:=by rw [gK] at h;exact of_decide_eq_true h
theorem mH (rep:Fin n->Fin N) (input:∀ v,rep v∈D.input)
 (separate:Function.Injective (fun v=>D.ap (rep v)))
 (fd:∀ a:Fin n,∃ b:Fin n,S.Adj (rep a) (rep b))
 (graph zeros:Graph) (u maxExcess:Nat)
 (edgeSpec:∀ a b:Fin n,g8 graph a.val b.val=true->S.Adj (rep a) (rep b))
 (noEdge:∀ a b:Fin n,g8 zeros a.val b.val=true->¬ S.Adj (rep a) (rep b))
 (unbranchSpec:∀ a:Fin n,u.testBit a.val=true↔¬ S.Branch (rep a))
 (excessBound:S.bl<=maxExcess) :
 hX (mL S rep input separate fd graph zeros u maxExcess edgeSpec noEdge unbranchSpec
     excessBound) (mJ n graph zeros u):=by
 intro cut member
 rcases nZ member with ⟨a,b,yes,rfl⟩|⟨a,unbranched,rfl⟩
 . have on:g8 graph a.val b.val=true:=by
     simp only [kP,Bool.and_eq_true] at yes;exact yes.2.2.2
   obtain ⟨g,x,y,ne,hx,hy⟩:=S.qz (input a) (input b) (edgeSpec a b on)
   refine ⟨⟨rfl,rfl⟩,⟨g.val,g0 D g x⟩,⟨?_,?_,?_,?_⟩⟩
   . intro v vbit
     have same:v=a.val:=lZ vbit;subst v;exact (fP S rep g a _).mpr ⟨x,hx,rfl⟩
   . intro v vbit
     have same:v=b.val:=lZ vbit;subst v;exact (fP S rep g b _).mpr ⟨y,hy,iK hx.2.1 hy.2.1 ne⟩
   . intro v absent
     simp [nR] at absent
   . intro v absent
     simp [nR] at absent
 . obtain ⟨w,adj⟩:=fd a
   obtain ⟨g,exit⟩:=S.dg (input a) ((unbranchSpec a).mp unbranched) (input w) adj
   let endParent:=D.ap (rep a)
   have own:S.OnSide g (rep a) endParent:=S.og (input a) exit
   refine ⟨⟨rfl,rfl⟩,⟨g.val,g0 D g endParent⟩,⟨?_,?_,?_,?_⟩⟩
   . intro v vbit
     have same:v=a.val:=lZ vbit;subst v;exact (fP S rep g a _).mpr ⟨endParent,own,rfl⟩
   . intro v vbit
     obtain ⟨vlt,neighbor⟩:=cd.mp vbit
     let b:Fin n:=⟨v,vlt⟩
     obtain ⟨p,other,on⟩:=S.nf (input a) (input b)
       (edgeSpec a b neighbor) exit
     exact (fP S rep g b _).mpr ⟨p,on,iK own.2.1 on.2.1 other.symm⟩
   . intro v vbit
     obtain ⟨vlt,forbidden⟩:=cd.mp vbit
     let b:Fin n:=⟨v,vlt⟩
     apply Bool.eq_false_iff.mpr;intro pos;obtain ⟨p,ar,color⟩:=(fP S rep g b (g0 D g endParent)).mp pos
     have equality:p=endParent:=by
       by_contra nonsame
       have reverse:endParent≠p:=fun same=>nonsame same.symm
       have oth:=iK own.2.1 ar.2.1 reverse
       have impossible:g0 D g endParent=!g0 D g endParent :=
         color.symm.trans oth
       cases eval : g0 D g endParent <;> simp [eval] at impossible
     have onEnd:S.OnSide g (rep b) (D.ap (rep a)):=by
       rw [equality] at ar;exact ar
     unfold o3 at forbidden;rw [Bool.or_eq_true] at forbidden
     rcases forbidden with alt|alt
     . rw [Bool.and_eq_true] at alt
       have noBranch:u.testBit b.val=true:=alt.1;have neVal:b.val≠a.val:=of_decide_eq_true alt.2;obtain ⟨w',adj'⟩:=fd b;obtain ⟨gb,exitb⟩:=S.dg (input b) ((unbranchSpec b).mp noBranch) (input w') adj'
       have path:=(D.eg (input b) exitb (D.ap (rep a))).mp onEnd.2.2.1;have ends:=D.ib (D.end_spec (rep a)).1 path;exact neVal (congrArg Fin.val (separate ends).symm)
     . obtain ⟨w,wmem,jm⟩:=List.any_eq_true.mp alt
       let c:Fin n:=⟨w,List.mem_range.mp wmem⟩
       rw [Bool.and_eq_true] at jm;obtain ⟨aEdge,bAbsent⟩:=jm;have reached:=S.lg (input a) onEnd (rep c) (edgeSpec a c aEdge)
       rcases Bool.or_eq_true_iff.mp bAbsent with same|known
       . have eq:b=c:=Fin.ext (beq_iff_eq.mp same)
         exact S.ju (input c) (eq ▸ reached)
       . exact noEdge b c known reached
   . intro v absent
     change (if mW n graph u a.val then gQ n (j1 zeros a.val)
       else 0).testBit v=true at absent
     by_cases paired : mW n graph u a.val = true
     . rw [ite_eq_left paired] at absent
       obtain ⟨vlt,off⟩:=cd.mp absent
       let c:Fin n:=⟨v,vlt⟩
       obtain ⟨j,mem,hit⟩:=List.any_eq_true.mp paired
       let b:Fin n:=⟨j,List.mem_range.mp mem⟩
       have edge:=edgeSpec a b (Bool.and_eq_true_iff.mp hit).2
       obtain ⟨gb,otherExit⟩:=S.dg (input b)
         ((unbranchSpec b).mp (Bool.and_eq_true_iff.mp hit).1) (input a) (S.cu edge)
       have sameGate:=S.gu (input a) (input b) edge exit otherExit;subst gb;have ends:=S.eo (input a) (input b) edge;apply Bool.eq_false_iff.mpr;intro on;obtain ⟨p,ar,color⟩:=(fP S rep g c _).mp on
       have otherParent:p≠endParent:=by
         intro eq;rw [eq] at color
         cases val : g0 D g endParent <;> simp [val] at color
       have memP:=ar.2.1;rw [X4.od (D:=D) exit otherExit ends,mem_insert,mem_singleton] at memP;have sameParent:=memP.resolve_left otherParent;have signal:D.value {rep c} (D.ap (rep b))=true:=sameParent ▸ ar.2.2.1
       have adj:=S.cn (input b) signal (rep a) (S.cu edge)
       rcases Bool.or_eq_true_iff.mp off with same|known
       . have eq:a=c:=Fin.ext (beq_iff_eq.mp same)
         exact S.ju (input c) (eq ▸ adj)
       . exact noEdge a c known (S.cu adj)
     . simp [paired] at absent
end Actual
end Group4.CutCheck
namespace Group4.Fanout.OrderedCircuit.X4
open Finset
open scoped BigOperators
variable {N:Nat} {D:OrderedCircuit N} (S:D.X4)
def dz (x:Fin N):Nat :=
 ∑ w∈S.ar x,(D.be w - 1)
def dq (x:Fin N):Prop :=
 (fU D.ak (S.ar x)).card=1+S.dz x
theorem oH (A:Finset (Fin N)) (used:∀ w∈A,1 ≤ D.be w) :
 (∑ g:Fin N,(D.ak g ∩ A).card) =
  (∑ w∈A,(D.be w - 1))+A.card:=by
 rw [<- jA D.ak A];change (∑ w∈A,D.be w)=_;rw [card_eq_sum_ones A,← sum_add_distrib]
 exact sum_congr rfl fun w hw=>(Nat.sub_add_cancel (used w hw)).symm
def jl (_shape:D.X4) (x:Fin N):Prop :=
 x∈D.input
theorem iy {x:Fin N} (hx:S.jl x):x∈D.input :=
 hx
theorem lm {x:Fin N} (hx:S.jl x) {w:Fin N}
   (hw:w∈S.ar x):1<=D.be w:=by
 have hn:w≠S.output:=by
   intro eq;have on:=S.bf.mp hw;rw [eq,S.df x (S.iy hx)] at on
   contradiction
 exact S.everyWireUsed w hn
theorem iW {A:Finset (Fin N)} {g:Fin N}
   (h:g∈fU D.ak A):g∉A/\∃ p∈A,p∈D.ak g:=by simpa only [fU,mem_filter,mem_univ,true_and] using h
theorem jx {x g:Fin N} (hx:S.jl x)
 (t:S.dq x) (hg:g∈S.ar x) :
   (D.ak g ∩ S.ar x).card<=1:=by
 classical
 by_cases eq : g = x
 . subst g
   simp [D.cr _ (S.iy hx)]
 let A:=S.ar x
 let B:=fU D.ak A
 let f (w:Fin N):=(D.ak w ∩ A).card
 have xIn:x∈A:=S.bf.mpr (by simp [D.bq _ _ (S.iy hx)])
 have takeA (w:Fin N) (hw:w∈A.erase x):1<=f w :=
   card_pos.mpr (S.fj (S.iy hx) w (mem_of_mem_erase hw) (ne_of_mem_erase hw))
 have takeB (w:Fin N) (hw:w∈B):1<=f w:=by
   obtain ⟨_,p,hp,hread⟩:=iW (D:=D) hw;exact card_pos.mpr ⟨p,mem_inter.mpr ⟨hread,hp⟩⟩
 have dis:Disjoint (A.erase x) B:=by
   rw [Finset.disjoint_left];intro w ha hb;exact (iW (D:=D) hb).1 (mem_of_mem_erase ha)
 by_contra! failure
 have strict:A.card - 1 < ∑ w∈A.erase x,f w:=by
   have pk:=Finset.sum_lt_sum (s:=A.erase x) (f:=fun _=>1) (g:=f)
     takeA ⟨g,mem_erase.mpr ⟨eq,hg⟩,failure⟩
   simpa [card_erase_of_mem xIn] using pk
 have bCount:B.card <= ∑ w∈B,f w:=by
   simpa using Finset.sum_le_sum (s:=B) (f:=fun _=>1) (g:=f) takeB
 have fit:=Finset.sum_le_sum_of_subset (f:=f) (subset_univ (A.erase x ∪ B));rw [sum_union dis] at fit
 have total : ∑ w:Fin N,f w=S.dz x+A.card :=
   oH A (fun w hw=>S.lm hx hw)
 have budget:B.card=1+S.dz x:=t;have Apos:0 < A.card:=card_pos.mpr ⟨x,xIn⟩;omega
theorem jP {g p:Fin N} (read:p∈D.ak g):g∉D.input:=by intro h;simp [D.cr _ h] at read
theorem nk {x g:Fin N} (hx:S.jl x) (t:S.dq x)
   (gInput:g∉D.input) (on:g∈S.ar x):D.cg g=true:=by
 by_contra! hop
 have no:D.cg g=false:=Bool.eq_false_iff.mpr hop
 have all:D.ak g⊆S.ar x:=by
   have value:=S.bf.mp on;rw [D.cK _ _ gInput] at value;intro p hp
   exact S.bf.mpr ((by simpa [no] using value :
     ∀ q∈D.ak g,D.value {x} q=true) p hp)
 have one:=S.jx hx t on;rw [inter_eq_left.mpr all,D.cz _ gInput] at one;omega
theorem qw {x g p:Fin N} (hx:S.jl x) (t:S.dq x)
 (op:D.cg g=false) (read:p∈D.ak g) (ar:p∈S.ar x) :
   S.OnSide g x p:=by
 refine ⟨op,read,S.bf.mp ar,?_⟩
 intro q hq diff;apply Bool.eq_false_iff.mpr;intro qon;have inputs:=gR read hq diff.symm;have gInput:=jP read
 have on:D.value {x} g=true:=D.kl gInput ⟨p,read,S.bf.mp ar⟩ (by
   intro _;rw [inputs];intro w hw
   rcases mem_insert.mp hw with rfl|hw
   . exact S.bf.mp ar
   . have eq:w=q:=mem_singleton.mp hw
     subst w
     exact qon)
 exact Bool.false_ne_true (op.symm.trans (S.nk hx t gInput (S.bf.mpr on)))
end Group4.Fanout.OrderedCircuit.X4
namespace Group4.Fanout.OrderedCircuit.X4
open Finset
open scoped BigOperators
variable {N:Nat} {D:OrderedCircuit N} (S:D.X4)
private def ck (D:OrderedCircuit N) (T:Finset (Fin N)) (w:Fin N):Nat :=
 D.be w - 1 - (if w∈T then 1 else 0)
private theorem fv (A T:Finset (Fin N)) (hT:∀ w∈T,2 ≤ D.be w) :
   (∑ w∈A,(D.be w - 1))=(A ∩ T).card + ∑ w∈A,ck D T w:=by
 have split (w:Fin N):(D.be w - 1) =
     (if w∈T then 1 else 0)+ck D T w:=by
   by_cases hit : w ∈ T
   . have pos:=hT w hit
     simp only [ck,hit,ite_true];omega
   . simp [ck,hit]
 simp_rw [split]
 rw [sum_add_distrib];simp
theorem jy {x:Fin N} (hx:x∈D.input) :
   (fU D.ak (S.ar x)).card<=1+S.dz x:=by
 have xIn:x∈S.ar x:=S.bf.mpr (by simp [D.bq _ _ hx]);exact o9 D.ak (S.ar x) xIn (S.fj hx)
set_option maxHeartbeats 1500000 in
theorem nu (T allowed:Finset (Fin N)) {cap:Nat}
 (within:S.bl ≤ cap) (hT:∀ w∈T,2 ≤ D.be w)
 {v:Fin N} (input:v∈D.input)
 (limited:S.ar v ∩ T⊆allowed)
 (enough:1+allowed.card+(cap - T.card)<=(fU D.ak (S.ar v)).card) :
 S.dq v/\allowed⊆S.ar v ∧
     ∑ w∈S.ar v,ck D T w=cap - T.card:=by
 have globalSplit:=fv univ T hT;rw [univ_inter] at globalSplit;change S.bl=_ at globalSplit
 have localSplit:S.dz v=(S.ar v ∩ T).card +
     ∑ w∈S.ar v,ck D T w:=fv (S.ar v) T hT
 have fees:=sum_le_sum_of_subset (f:=ck D T) (subset_univ (S.ar v));have counts:=card_le_card limited;have boundary:=S.jy input
 have exactCount:(S.ar v ∩ T).card=allowed.card:=by omega
 have equal:S.ar v ∩ T=allowed:=eq_of_subset_of_card_le limited exactCount.ge
 refine ⟨by unfold dq;omega,?_,by omega⟩
 intro w hw;rw [<- equal] at hw;exact (mem_inter.mp hw).1
theorem ku (T X:Finset (Fin N)) {cap:Nat} (count:T.card < cap)
 (within:S.bl ≤ cap) (hT:∀ w∈T,2 ≤ D.be w)
 (nonempty:X.Nonempty)
 (each:∀ v∈X,S.dq v ∧
 ∑ w∈S.ar v,ck D T w=cap - T.card) :
   ∃ p,2 ≤ D.be p/\∀ v∈X,p∈S.ar v/\S.dq v:=by
 obtain ⟨a,ha⟩:=nonempty;have globalSplit:=fv univ T hT;rw [univ_inter] at globalSplit;change S.bl=_ at globalSplit
 have paid:∃ p∈S.ar a,0 < ck D T p:=by
   by_contra! none
   have zero : ∑ w∈S.ar a,ck D T w=0 :=
     sum_eq_zero fun w hw=>Nat.eq_zero_of_le_zero (none w hw)
   have:=(each a ha).2;omega
 obtain ⟨p,_,cv⟩:=paid
 refine ⟨p,by unfold ck at cv;omega,?_⟩
 intro v hv
 refine ⟨?_,(each v hv).1⟩
 by_contra absent
 have spent:=sum_le_sum_of_subset (f:=ck D T)
   (subset_univ (insert p (S.ar v)))
 rw [sum_insert absent,(each v hv).2] at spent;omega
end Group4.Fanout.OrderedCircuit.X4
namespace Group4.Fanout.OrderedCircuit.X4
open Finset
open scoped BigOperators
variable {N:Nat} {D:OrderedCircuit N} (S:D.X4)
theorem li (X:Finset (Fin N)) (p:Fin N)
 (nonempty:X.Nonempty) (input:∀ x∈X,S.jl x)
 (branch:2<=D.be p)
 (each:∀ x∈X,p∈S.ar x/\S.dq x) :
 ∃ g h,g≠h ∧
 (∃ a,∀ x∈X,S.OnSide g x a) ∧
     (∃ a,∀ x∈X,S.OnSide h x a):=by
 classical
 obtain ⟨seed,seedIn⟩:=nonempty
 let A:Finset (Fin N):=univ.filter fun w=>∀ x∈X,w∈S.ar x
 let B:=fU D.ak A
 let f (w:Fin N):=(D.ak w ∩ A).card
 have parts {w:Fin N} (hw:w∈A) (x:Fin N) (hx:x∈X) :
     w∈S.ar x:=(mem_filter.mp hw).2 x hx
 have pIn:p∈A:=mem_filter.mpr ⟨mem_univ _,fun x hx=>(each x hx).1⟩
 have f_le_one (g:Fin N):f g<=1:=by
   by_contra! big
   obtain ⟨a,ha⟩:=card_pos.mp (show 0 < f g by omega)
   have iA:0 < ((D.ak g ∩ A).erase a).card:=by
     rw [card_erase_of_mem ha];exact Nat.sub_pos_of_lt big
   obtain ⟨b,hb⟩:=card_pos.mp iA;have hA:=mem_inter.mp ha;have hB:=mem_inter.mp (mem_of_mem_erase hb);have pair:=gR hA.1 hB.1 (ne_of_mem_erase hb).symm;have gInput:=jP hA.1
   have gOn:g∈S.ar seed:=S.bf.mpr (D.kl gInput
     ⟨a,hA.1,S.bf.mp (parts hA.2 seed seedIn)⟩ (by
       intro _;rw [pair];intro w hw
       rcases mem_insert.mp hw with rfl|hw
       . exact S.bf.mp (parts hA.2 seed seedIn)
       . have eq:w=b:=mem_singleton.mp hw
         subst w
         exact S.bf.mp (parts hB.2 seed seedIn)))
   have fe:=S.jx (input seed seedIn) (each seed seedIn).2 gOn
   have subsets:D.ak g ∩ A⊆D.ak g ∩ S.ar seed:=by
     intro z hz;exact mem_inter.mpr ⟨(mem_inter.mp hz).1,parts (mem_inter.mp hz).2 seed seedIn⟩
   exact (not_lt_of_ge ((card_le_card subsets).trans fe)) big
 let least:=A.min' ⟨p,pIn⟩
 have leastIn:least∈A:=A.min'_mem _
 have zero:f least=0:=by
   apply card_eq_zero.mpr;apply eq_empty_of_forall_notMem;intro w hw;have fine:=mem_inter.mp hw;have le:least<=w:=A.min'_le _ fine.2;exact (not_lt_of_ge le) (D.bo fine.1)
 have dis:Disjoint (A.erase least) B:=by
   rw [Finset.disjoint_left];intro w wa wb;exact (iW (D:=D) wb).1 (mem_of_mem_erase wa)
 have sub:=subset_univ (A.erase least ∪ B)
 have sumSub:(∑ w∈A.erase least ∪ B,f w) = ∑ w:Fin N,f w:=by
   apply sum_subset sub;intro w _ hn
   by_cases wIn : w ∈ A
   . have eq:w=least:=by
       by_contra different
       exact hn (mem_union_left _ (mem_erase.mpr ⟨different,wIn⟩))
     simpa [eq] using zero
   . apply card_eq_zero.mpr
     apply eq_empty_of_forall_notMem;intro v hv;have edge:=mem_inter.mp hv;apply hn
     exact mem_union_right _ (by
       simpa only [B,fU,mem_filter,mem_univ,true_and] using
         (show w∉A/\∃ y∈A,y∈D.ak w from ⟨wIn,v,edge.2,edge.1⟩))
 have upper:=Finset.sum_le_sum (s:=A.erase least ∪ B) (f:=f) (g:=fun _=>1)
   (fun w _=>f_le_one w)
 rw [sumSub,← card_eq_sum_ones,card_union_of_disjoint dis,card_erase_of_mem leastIn] at upper
 have expense:1 <= ∑ w∈A,(D.be w - 1):=by
   have paid:=single_le_sum (s:=A) (f:=fun v=>D.be v - 1) (fun _ _=>Nat.zero_le _) pIn
   omega
 have total:=oH A (fun w hw=>S.lm (input seed seedIn) (parts hw seed seedIn))
 change (∑ g:Fin N,f g)=_ at total;have cv:0 < A.card:=card_pos.mpr ⟨p,pIn⟩
 have many:2<=B.card:=by omega
 obtain ⟨g,hg⟩:=card_pos.mp (show 0 < B.card by omega)
 obtain ⟨h,hh⟩:=card_pos.mp (show 0 < (B.erase g).card by rw [card_erase_of_mem hg];omega)
 have onSide (v:Fin N) (hv:v∈B) :
     ∃ a,∀ x∈X,S.OnSide v x a:=by
   obtain ⟨out,a,inside,read⟩:=iW (D:=D) hv;have vInput:=jP read
   have isAnd:D.cg v=false:=by
     apply Bool.eq_false_iff.mpr;intro cg;apply out
     refine mem_filter.mpr ⟨mem_univ _,?_⟩
     intro x hx;apply S.bf.mpr;apply D.kl vInput ⟨a,read,S.bf.mp (parts inside x hx)⟩;intro conflict;rw [cg] at conflict
     contradiction
   exact ⟨a,fun x hx=>S.qw (input x hx) (each x hx).2 isAnd read (parts inside x hx)⟩
 exact ⟨g,h,(ne_of_mem_erase hh).symm,onSide g hg,onSide h (mem_of_mem_erase hh)⟩
end Group4.Fanout.OrderedCircuit.X4
namespace X5.Producer
open Group4 Group4.Fanout Group4.CutCheck Group4.Finite
abbrev Pair:=Nat×Nat
def r8 (board:List Cut):List (List Cut) :=
 (iM board).flatMap fun (a,b,tail) =>
  [b,CutCheck.flip b].filterMap (fun v=>(pY a v).map fun w=>hD (w::tail))
def lN:Nat->List Cut->List (List Cut)
 | 0,b=>[b]
 | n+1,b=>b::(r8 b).flatMap (lN n)
structure Q7 where
 posL:Nat
 posR:Nat
 pureL:Nat
 pureR:Nat
 negL:Nat
 negR:Nat
deriving DecidableEq
def Q7.empty:Q7:=⟨0,0,0,0,0,0⟩
def dh (c:Q7) (v x:Nat):Bool :=
 (!c.posL.testBit v||x.testBit 0)&&(!c.posR.testBit v||x.testBit 1) &&
 (!c.pureL.testBit v||x==1)&&(!c.pureR.testBit v||x==2) &&
 (!c.negL.testBit v||x != 1)&&(!c.negR.testBit v||x != 2)
def j3 (v:Nat):List Q7->Nat->List (List Nat)
 | [],_=>[[]]
 | c::more,k =>
   (List.range 4).flatMap fun x =>
     if dh c v x&&(x==0||k>0) then
       (j3 v more (if x==0 then k else k-1)).map (x :: ·)
     else []
def used:List Nat->Nat
 | []=>0
 | x::xs=>(if x==0 then 0 else 1)+used xs
def iL (rows:List Q7):List (Nat×Nat)->List (List (List Nat))
 | []=>[[]]
 | vk::iA=>(j3 vk.1 rows vk.2).flatMap fun c =>
   (iL rows iA).map (c :: ·)
def iQ (arcs:List (Nat×Nat)) (cols:List (List Nat)):Bool :=
 arcs.all fun (i,j)=>(cols.getD j []).zip (cols.getD i []) |>.all fun (a,b) =>
  a&&&b==a
def iU (m:Nat) (cols:List (List Nat)):Bool :=
 (List.range m).all fun w=>cols.any fun col=>col.getD w 0 != 0
def lM (caps:List (Nat×Nat)) (arcs:List (Nat×Nat)) (seed:List Q7)
 (slack:Nat):List (List (List Nat)) :=
 (List.range (slack+1)).flatMap fun extra =>
  let rows:=seed++List.replicate extra Q7.empty
  (iL rows caps).filter (fun mat=>iQ arcs mat&&iU rows.length mat)
abbrev Arcs:=List (Nat×Nat)
def arM (bits:Nat):Arcs->Nat
 | []=>0
 | (i,w)::xs=>if bits.testBit w then (1<<<i)|||arM bits xs else arM bits xs
theorem tM {bits j:Nat} {xs:Arcs} (h:(arM bits xs).testBit j=true):∃ w,(j,w)∈xs∧bits.testBit w=true:=by
 induction xs with
 | nil=>simp [arM] at h
 | cons x xs ih=>
   obtain ⟨i,w⟩:=x;simp only [arM] at h;split at h
   . rename_i hw;simp only [Nat.testBit_or,Bool.or_eq_true,gK,decide_eq_true_eq] at h
     rcases h with rfl|ht
     . exact ⟨w,List.mem_cons_self,hw⟩
     . obtain ⟨y,hy,hb⟩:=ih ht;exact ⟨y,List.mem_cons_of_mem _ hy,hb⟩
   . obtain ⟨y,hy,hb⟩:=ih h;exact ⟨y,List.mem_cons_of_mem _ hy,hb⟩
def iB (_n:Nat) (arcs:Arcs) (bits:Nat):Nat :=
 match arcs with | []=>bits | _=>bits|||arM bits arcs
def nH (n:Nat) (arcs:Arcs) (c:Cut):Q7 :=
 ⟨iB n arcs c.posA,iB n arcs c.posB,c.posA,c.posB,c.negA,c.negB⟩
def spare (n u:Nat):=6 - i4 n u
def fN (n u:Nat) (arcs:Arcs) (v:Nat) :=
 (if u.testBit v then 1 else 2+spare n u)+arcs.countP (fun vw=>vw.1==v)
def et (qs:List Q7) (v:Nat):=qs.countP (fun c=>(c.posL|||c.posR).testBit v)
def gU (cols:List (List Nat)) (j:Nat):Pair :=
 (gQ cols.length (fun v=>((cols.getD v []).getD j 0).testBit 0),
  gQ cols.length (fun v=>((cols.getD v []).getD j 0).testBit 1))
def fT (m:Finite.Q2) (mask:Nat):Nat :=
 gQ 36 fun i=>mask.testBit (Finite.bu (ao m) (i/6)) ||
  mask.testBit (Finite.bu (ao m) (6+(i % 6)))
def g2 (p:Pair):Pair:=(min p.1 p.2,max p.1 p.2)
def gX (x:Pair):List Pair->List Pair
 | []=>[x]
 | y::ys=>if x.1 < y.1||(x.1==y.1&&x.2<=y.2) then x::y::ys
     else y::gX x ys
def gI (ps:List Pair):List Pair:=ps.foldr gX []
def da (m:Finite.Q2) (cols:List (List Nat)):List Pair :=
 let rows:=(cols.head?.getD []).length
 gI ((List.range rows).map fun j =>
  let (a,b):=gU cols j
  g2 (fT m a,fT m b))
def iE (xs:List Nat):Nat:=xs.countP (fun x=>x==1||x==2)
def lF (n u:Nat) (arcs:Arcs) (cols:List (List Nat)) (v:Nat):Bool :=
 !u.testBit v&&decide (fN n u arcs v<=iE (cols.getD v []))
def fS (n u:Nat) (a:Arcs) (v s:Nat):Bool :=
 if s==n then decide (0 < spare n u) else s==v||a.contains (v,s)
def gS (n u:Nat) (arcs:Arcs) (cols:List (List Nat)) (s:Nat):List Nat :=
 (List.range n).filter fun v=>lF n u arcs cols v&&fS n u arcs v s
def hY (vs:List Nat) (cols:List (List Nat)) (j:Nat):Bool :=
 [1,2].any fun color=>vs.all fun v=>(cols.getD v []).getD j 0==color
def iH (n u:Nat) (arcs:Arcs) (cols:List (List Nat)):Bool :=
 let rows:=(cols.head?.getD []).length
 (List.range (n+1)).all fun s =>
   let vs:=gS n u arcs cols s
   vs.isEmpty||decide (∃ i:Fin rows,∃ j:Fin rows,i≠j ∧
     hY vs cols i.val=true/\hY vs cols j.val=true)
def i0 (n u:Nat) (arcs:Arcs) (cols:List (List Nat)) (s:Nat):List Nat :=
 (List.range n).filter fun v=>(!u.testBit v &&
  decide (fN n u arcs v<=used (cols.getD v [])))&&fS n u arcs v s
def i8 (vs:List Nat) (cols:List (List Nat)) (j:Nat) (bit:Bool):Bool :=
 vs.all fun v=>((cols.getD v []).getD j 0).testBit (if bit then 1 else 0)
def iR (n u:Nat) (arcs:Arcs) (cols:List (List Nat)):Bool :=
 let rows:=(cols.head?.getD []).length
 (List.range (n+1)).all fun s =>
   let vs:=i0 n u arcs cols s
   vs.isEmpty||decide (∃ i:Fin rows,∃ a:Bool,∃ j:Fin rows,∃ b:Bool,
     (i≠j\/a≠b)/\i8 vs cols i.val a=true/\i8 vs cols j.val b=true)
def rX (n:Nat):=(List.range n).map (fun i=>2^i)
def gC (cols:List (List Nat)):=(List.range (cols.head?.getD []).length).map (gU cols)
def gZ (n:Nat) (rows:List (Nat×Nat)):=0::(rX n++rows.map (fun p=>p.1&&&p.2))
def il (n:Nat) (rows:List (Nat×Nat)) :=
 ((rows.flatMap (fun p=>[p.1,p.2])).filter (fun w=>!(gZ n rows).contains w)).dedup
def g6 (p:Nat×Nat):Bool:=p.1 != 0&&p.2 != 0&&(p.1&&&p.2)==0
def jN (pool:List Nat) (w:Nat):Bool :=
 pool.any fun a=>decide (a < w)&&(pool.any fun b=>decide (b < w)&&(a|||b)==w)
def fg:Nat->Nat->List Nat
 | 0,w=>(List.range (w+1)).filter (fun a=>(a|||w)==w)
 | _+1,0=>[0]
 | k+1,w+1 =>
   let rest:=fg k ((w+1) / 2)
   let evens:=rest.map (2 * ·)
   if (w+1).testBit 0 then evens++rest.map (fun x=>2*x+1) else evens
def lW (w:Nat):List Nat :=
 (fg 16 w).filter (fun a=>decide (0 < a)&&decide (a < w))
def k4 (seeds known:List Nat) (a b:Nat):List Nat :=
 ((a::b::known).filter (fun x=>!seeds.contains x)).dedup
def gL (seeds:List Nat) (budget:Nat):Nat->List Nat->Bool
 | 0,known=>decide (known.length<=budget)
 | fuel+1,known =>
   decide (known.length<=budget) &&
     match known.find? (fun w=>!jN (seeds++known) w) with
     | none=>true
     | some w =>
       if known.length==budget then false
       else
         let sw:=lW w
         if known.length+1==budget then
           let pool:=(seeds++known).filter (fun a=>decide (0 < a)&&decide (a < w)&&((a|||w)==w))
           pool.any fun a=>sw.any fun b =>
             (a|||b)==w&&gL seeds budget fuel (k4 seeds known a b)
         else
           sw.any fun a=>sw.any fun b =>
             decide (a < b)&&(a|||b)==w&&gL seeds budget fuel (k4 seeds known a b)
def kJ (cap n:Nat) (cols:List (List Nat)):Bool :=
 let rows:=gC cols
 let base:=rows.length+rows.countP g6
 let known:=il n rows
 decide (base+known.length<=cap+n) &&
  (if cap+n < base+known.length+4 then
   gL (gZ n rows) (cap+n-base) 4 known else true)
def j7 (n:Nat) (g z:Finite.Graph) (u:Nat):Arcs :=
 (List.range n).flatMap fun v=>(List.range n).filterMap fun w =>
  if v != w&&!u.testBit v&&hF n g z u v w then some (v,w) else none
def rI (arcs:Arcs):Bool :=
 arcs.all fun (v,w)=>!(arcs.contains (w,v))&&arcs.all (fun (x,y)=>x != w||arcs.contains (v,y))
def pN (m:Finite.Q2) (u:Nat):List Arcs :=
 (j7 (ao m).length (fF m true) (fF m false) u).sublists.filter rI
end X5.Producer
namespace Q1
abbrev Pair:=Nat×Nat
inductive X6 (history:List Nat):Nat->Prop where
 | zero:X6 history 0
 | prev {v} : v∈history->X6 history v
 | join {a b} : X6 history a->X6 history b->X6 history (a|||b)
 | meet {a b} : X6 history a->X6 history b->X6 history (a&&&b)
theorem X6.zeroAt {ws:List Nat} {w p:Nat} (g:X6 ws w)
   (empty:∀ a∈ws,a.testBit p=false):w.testBit p=false:=by
 induction g with
 | zero=>simp
 | prev mem=>exact empty _ mem
 | join _ _ x y=>simp [Nat.testBit_or,x,y]
 | meet _ _ x y=>simp [Nat.testBit_and,x,y]
theorem X6.monoAt {ws:List Nat} {w p n:Nat} (g:X6 ws w)
 (inc:∀ a∈ws,a.testBit p=true->a.testBit n=true) :
   w.testBit p=true->w.testBit n=true:=by
 induction g with
 | zero=>simp
 | prev mem=>exact inc _ mem
 | join _ _ x y=>simp only [Nat.testBit_or,Bool.or_eq_true];exact Or.imp x y
 | meet _ _ x y=>simp only [Nat.testBit_and,Bool.and_eq_true];exact And.imp x y
inductive Y0 : List Pair->List Nat->Prop where
 | nil:Y0 [] []
 | gate {old s a b u v} : Y0 old s->X6 s u->X6 s v →
   Y0 ((a,b)::old) (((a|||u)&&&(b|||v))::s)
def jZ (p n:Nat):List Pair->Bool×Bool
 | []=>(false,true)
 | (a,b)::more =>
   let (was,good):=jZ p n more
   let dx:=was||(a.testBit p&&b.testBit p)
   let keeps:=(!a.testBit p||a.testBit n)&&(!b.testBit p||b.testBit n)
   (dx,good&&(!dx||keeps))
theorem lh {ss:List Pair} {words:List Nat} (g:Y0 ss words) (p n:Nat) :
 ((jZ p n ss).1=false->∀ w∈words,w.testBit p=false) ∧
   ((jZ p n ss).2=true->∀ w∈words,w.testBit p=true->w.testBit n=true):=by
 induction g with
 | nil=>simp
 | @gate old h a b u v g lu rv ih =>
   rcases e : jZ p n old with ⟨was,good⟩
   simp only [e] at ih
   let z:=(a|||u)&&&(b|||v)
   have zero (notWas:was=false) (no:(a.testBit p&&b.testBit p)=false) :
       z.testBit p=false:=by
     have x:=lu.zeroAt (ih.1 notWas);have y:=rv.zeroAt (ih.1 notWas);simpa [z,Nat.testBit_and,Nat.testBit_or,x,y] using no
   have mono (hg:good=true) (keepA:a.testBit p=true->a.testBit n=true)
       (keepB:b.testBit p=true->b.testBit n=true) :
       z.testBit p=true->z.testBit n=true:=by
     have x:=lu.monoAt (ih.2 hg);have y:=rv.monoAt (ih.2 hg);simp only [z,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true];exact And.imp (Or.imp keepA x) (Or.imp keepB y)
   simp only [jZ,e]
   constructor
   . intro impossible w hw
     have h0 : was=false/\(a.testBit p&&b.testBit p)=false:=by simpa using impossible
     rcases List.mem_cons.mp hw with rfl|rest
     . exact zero h0.1 h0.2
     . exact ih.1 h0.1 _ rest
   . intro ok w hw
     simp only [Bool.and_eq_true] at ok;have good0 : good=true:=ok.1
     rcases List.mem_cons.mp hw with rfl|rest
     . by_cases can : (was || (a.testBit p && b.testBit p)) = true
       . have keep:=ok.2
         simp only [can,Bool.not_true,Bool.false_or,Bool.and_eq_true] at keep;apply mono good0
         . cases aa : a.testBit p <;> simp_all
         . cases bb : b.testBit p <;> simp_all
       . have h0 : was=false/\(a.testBit p&&b.testBit p)=false:=by simpa using can
         intro on;have off:=zero h0.1 h0.2;change z.testBit p=true at on;rw [off] at on
         contradiction
     . exact ih.2 good0 _ rest
def pp (rev:List Pair) (tag:Nat):Bool :=
 let p:=tag / 36
 let n:=tag % 36
 Nat.testBit 12398057740 p&&!Nat.testBit 12398057740 n&&(jZ p n rev).2
end Q1
namespace Q3
open Group4.Fanout
open X5 Q1 Finset
def bits (f:Nat->Bool):Nat->Nat
 | 0=>0
 | n+1=>bits f n|||(if f n then 2^n else 0)
theorem mo (f:Nat->Bool) (n i:Nat) :
   (bits f n).testBit i=(decide (i < n)&&f i):=by
 induction n with
 | zero=>simp [bits]
 | succ n ih =>
   rw [bits,Nat.testBit_or,ih]
   rcases Nat.lt_trichotomy i n with h|h|h
   . have h1 : i < n+1:=by omega
     have h2 : n≠i:=by omega
     cases f n <;> simp [h,h1,h2]
   . subst i
     cases f n <;> simp
   . have h1 : ¬ i < n+1:=by omega
     have h0 : ¬ i < n:=by omega
     have h2 : n≠i:=by omega
     cases f n <;> simp [h1,h0,h2]
def packed (f:Fin 6->Fin 6->Bool):Nat :=
 bits (fun k=>f ⟨k / 6 % 6,Nat.mod_lt _ (by decide)⟩ ⟨k % 6,Nat.mod_lt _ (by decide)⟩) 36
theorem k7 (f g:Fin 6->Fin 6->Bool) :
   packed (fun r c=>f r c||g r c)=packed f|||packed g:=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [packed,Nat.testBit_or,mo]
 cases decide (i < 36) <;> simp
theorem o5 (f g:Fin 6->Fin 6->Bool) :
  packed (fun r c=>f r c&&g r c)=packed f&&&packed g:=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [packed,Nat.testBit_and,mo]
 cases decide (i < 36) <;> simp
theorem md:packed (fun _ _=>false)=0:=by decide +kernel
variable {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S)
def cp (w:Fin N):Nat:=packed (fun r c=>D.value {K.row r,K.col c} w)
def raw (w:Fin N):Nat:=packed (fun r c=>D.value {K.row r} w||D.value {K.col c} w)
theorem nC (w:Fin N):raw K w|||cp K w=cp K w:=by
 rw [raw,cp,←k7]
 congr 1
 funext r c
 have a:D.value {K.row r} w=true->D.value {K.row r,K.col c} w=true :=
   D.value_mono (by simp) w
 have b:D.value {K.col c} w=true->D.value {K.row r,K.col c} w=true :=
   D.value_mono (by simp) w
 cases h : D.value {K.row r} w <;> cases j : D.value {K.col c} w <;> simp_all
theorem rW {w:Fin N} (hw:w∈D.input):raw K w=cp K w:=by
 unfold raw cp
 congr 1
 funext r c
 simp [D.bq _ _ hw]
theorem rD:raw K S.output=0:=by
 unfold raw
 convert md using 2
 funext r c
 simp [S.df _ (K.wire_input _)]
theorem o6 : cp K S.output=12398057740:=by
 have eqn:(fun r c=>D.value {K.row r,K.col c} S.output) =
     (fun r c=>fZ r.val c.val):=by
   funext r c
   exact Bool.eq_iff_iff.mpr (K.cl r c)
 rw [cp,eqn]
 decide +kernel
noncomputable def i6 (w:Fin N):Fin N×Fin N :=
 if h:w∉D.input then
  let ex:=Finset.card_eq_two.mp (D.cz w h)
  (ex.choose,ex.choose_spec.choose)
 else (w,w)
theorem jL {w:Fin N} (hw:w∉D.input) :
   D.ak w = {(i6 (D:=D) w).1,(i6 (D:=D) w).2} :=by simpa [i6,hw] using ((Finset.card_eq_two.mp (D.cz w hw)).choose_spec.choose_spec).2
noncomputable def sides (w:Fin N):Fin N×Fin N :=
 let p:=i6 (D:=D) w
 if raw K p.1<=raw K p.2 then p else (p.2,p.1)
theorem fl {w:Fin N} (hw:w∉D.input) :
   D.ak w = {(sides K w).1,(sides K w).2} :=by
 by_cases h : raw K (i6 (D:=D) w).1 <= raw K (i6 (D:=D) w).2
 . simpa [sides,h] using jL (D:=D) hw
 . simpa [sides,h,Finset.pair_comm] using jL (D:=D) hw
theorem pJ (w:Fin N):raw K (sides K w).1<=raw K (sides K w).2:=by
 by_cases h : raw K (i6 (D:=D) w).1 <= raw K (i6 (D:=D) w).2
 . simp [sides,h]
 . simpa [sides,h] using le_of_not_ge h
noncomputable def gf (w:Fin N):Pair:=(raw K (sides K w).1,raw K (sides K w).2)
theorem o7 {w:Fin N} (hw:w∉D.input) (P:Finset (Fin N)) :
   D.value P w=if D.cg w then D.value P (sides K w).1||D.value P (sides K w).2
     else D.value P (sides K w).1&&D.value P (sides K w).2:=by
 rw [D.cK P w hw,fl K hw]
 cases D.cg w <;> simp
theorem kE {w:Fin N} (hw:w∉D.input) :
   cp K w=if D.cg w then cp K (sides K w).1|||cp K (sides K w).2
     else cp K (sides K w).1&&&cp K (sides K w).2:=by
 cases form : D.cg w
 . change cp K w=cp K _&&&cp K _
   simp only [cp,←o5];apply congrArg packed
   funext r c
   simpa only [form,Bool.false_eq_true,ite_false] using o7 K hw {K.row r,K.col c}
 . change cp K w=cp K _|||cp K _
   simp only [cp,←k7];apply congrArg packed
   funext r c
   simpa only [form,ite_true] using o7 K hw {K.row r,K.col c}
theorem sQ {w:Fin N} (hw:w∉D.input) (cg:D.cg w=true) :
   raw K w=raw K (sides K w).1|||raw K (sides K w).2:=by
 simp only [raw,←k7]
 congr 1
 funext r c
 simp only [o7 K hw,cg,ite_true]
 ac_rfl
end Q3
namespace ProducerEnd
open Group4.Fanout
open Finset
open scoped BigOperators
variable {N:Nat} {D:OrderedCircuit N} (S:D.X4)
private def ck (D:OrderedCircuit N) (T:Finset (Fin N)) (w:Fin N):Nat :=
 D.be w - 1 - (if w∈T then 1 else 0)
private theorem fv (A T:Finset (Fin N)) (hT:∀ w∈T,2 ≤ D.be w) :
   (∑ w∈A,(D.be w - 1))=(A ∩ T).card + ∑ w∈A,ck D T w:=by
 have split (w:Fin N):(D.be w - 1) =
     (if w∈T then 1 else 0)+ck D T w:=by
   by_cases hit : w ∈ T
   . have pos:=hT w hit
     simp only [ck,hit,ite_true];omega
   . simp [ck,hit]
 simp_rw [split]
 rw [sum_add_distrib];simp
theorem mZ (T:Finset (Fin N)) {slack:Nat} (spends:S.bl<=T.card+slack)
 (branch:∀ w∈T,2 ≤ D.be w) {x:Fin N} (hx:x∈D.input)
 (J:Finset (Fin N)) (joins:∀ w∈J,w∈(S.ar x).erase x ∧
 2<=(D.ak w ∩ S.ar x).card) :
   (fU D.ak (S.ar x)).card+J.card<=1+(S.ar x ∩ T).card+slack:=by
 classical
 let A:=S.ar x
 let L:=fU D.ak A
 have memL (v:Fin N):v∈L↔v∉A/\∃ q∈A,q∈D.ak v:=by simp [L,fU]
 have root:x∈A:=by simp [A,OrderedCircuit.X4.ar,D.bq _ _ hx]
 have tally:=sum_le_sum (s:=(univ:Finset (Fin N)))
   (f:=fun v=>(if v∈A.erase x then 1 else 0)+(if v∈J then 1 else 0) +
       (if v∈L then 1 else 0)) (g:=fun v=>(D.ak v ∩ A).card) (by
     intro v _
     by_cases hv : v ∈ A.erase x
     . have va:=mem_of_mem_erase hv
       have notL:v∉L:=fun h=>((memL v).mp h).1 va
       by_cases j : v ∈ J
       . simpa [hv,j,notL] using (joins v j).2
       . have pos:=Finset.card_pos.mpr (S.fj hx v va (ne_of_mem_erase hv))
         simpa [hv,j,notL] using pos
     . have nj:v∉J:=fun j=>hv (joins v j).1
       by_cases lv : v ∈ L
       . obtain ⟨a,ha,hp⟩:=((memL v).mp lv).2
         have pos:0 < (D.ak v ∩ A).card:=card_pos.mpr ⟨a,mem_inter.mpr ⟨hp,ha⟩⟩;simpa [hv,nj,lv] using pos
       . simp [hv,nj,lv])
 simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id,card_erase_of_mem root] at tally;rw [<- jA D.ak A] at tally;change _ <= ∑ w∈A,D.be w at tally;have globalSplit:=fv (D:=D) univ T branch;rw [univ_inter] at globalSplit;change S.bl=_ at globalSplit
 have localSplit:=fv (D:=D) A T branch;have fees:=sum_le_sum_of_subset (f:=ck D T) (subset_univ A)
 have total:(∑ w∈A,D.be w)<=A.card+(A ∩ T).card+slack:=by
   have le:(∑ w∈A,D.be w) <= ∑ w∈A,(1+(D.be w - 1)):=by
     exact sum_le_sum (fun w _=> by omega)
   simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at le;omega
 have nonempty:0 < A.card:=card_pos.mpr ⟨x,root⟩;change L.card+J.card<=1+(A ∩ T).card+slack;omega
theorem ep {x y a h:Fin N} (trigger:D.value {y} (D.ap x)=true)
 (parent:a∈D.ak h) (isAnd:D.cg h=false)
   (ar:D.value {x} a=true):D.value {y} a=true:=by
 classical
 by_cases path : D.orPath x a
 . rcases D.dp (D.end_spec x) a path with eq|⟨b,hb⟩
   . rwa [eq]
   . have hb':=D.dc hb.1 parent
     have impossible:=hb.2;rw [<- hb',isAnd] at impossible
     contradiction
 . have sup:({x} : Finset (Fin N)) ⊆ {x,y} :=by simp
   have sup':({y} : Finset (Fin N)) ⊆ {x,y} :=by simp
   have eq:D.value {x,y} (D.ap x)=D.value {y} (D.ap x):=by
     rw [D.value_mono sup' _ trigger,trigger]
   have same:=D.jw (P := {x,y}) (Q := {y}) (D.end_spec x)
     (fun z _ ne=> by simp [ne]) eq path
   exact same ▸ D.value_mono sup _ ar
end ProducerEnd
namespace Q3
open Group4.Fanout
open Group4.Finite
open X5 ProducerEnd
def da (m:Q2) (b:Nat):Nat:=packed (fun r c =>
 b.testBit (bu (ao m) r.val)||b.testBit (bu (ao m) (6+c.val)))
variable {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S)
theorem fh {h w:Fin N} (parent:w∈D.ak h) (isAnd:D.cg h=false)
 (i:Fin 12) :
   D.value {K.wire i} w=D.value {K.ad.aj (K.bk i)} w:=by
 apply Bool.eq_iff_iff.mpr;have ends:=K.je i;change D.ap (K.ad.aj (K.bk i))=D.ap (K.wire i) at ends
 constructor
 . apply ep (D:=D) (x:=K.wire i) (y:=K.ad.aj (K.bk i)) _ parent isAnd
   rw [←ends];exact S.kz (K.ad.au _)
 . apply ep (D:=D) (x:=K.ad.aj (K.bk i)) (y:=K.wire i) _ parent isAnd
   rw [ends];exact S.kz (K.wire_input i)
theorem rz {h w:Fin N} (parent:w∈D.ak h) (isAnd:D.cg h=false)
 (b:Nat) (spec:∀ v:K.Class,b.testBit v.val=D.value {K.ad.aj v} w) :
   raw K w=da K.ag b:=by
 unfold raw da;apply congrArg packed
 funext r c
 have x:=(fh K parent isAnd (Fin.castAdd 6 r)).trans (spec (K.bk (Fin.castAdd 6 r))).symm;have y:=(fh K parent isAnd (Fin.natAdd 6 c)).trans (spec (K.bk (Fin.natAdd 6 c))).symm
 exact congrArg₂ (· || ·) x y
end Q3
namespace Q1
inductive Y2 where
 | zero | left | right | both | either
 deriving DecidableEq
def Y2.word (a b:Nat):Y2->Nat
 | .zero=>0
 | .left=>a
 | .right=>b
 | .both=>a&&&b
 | .either=>a|||b
def gk:Bool->Y2->Y2->Y2
 | false,.zero,.zero => .zero
 | false,.zero,.left => .zero
 | false,.zero,.right => .zero
 | false,.zero,.both => .zero
 | false,.zero,.either => .zero
 | false,.left,.zero => .zero
 | false,.left,.left => .left
 | false,.left,.right => .both
 | false,.left,.both => .both
 | false,.left,.either => .left
 | false,.right,.zero => .zero
 | false,.right,.left => .both
 | false,.right,.right => .right
 | false,.right,.both => .both
 | false,.right,.either => .right
 | false,.both,.zero => .zero
 | false,.both,.left => .both
 | false,.both,.right => .both
 | false,.both,.both => .both
 | false,.both,.either => .both
 | false,.either,.zero => .zero
 | false,.either,.left => .left
 | false,.either,.right => .right
 | false,.either,.both => .both
 | false,.either,.either => .either
 | true,.zero,.zero => .zero
 | true,.zero,.left => .left
 | true,.zero,.right => .right
 | true,.zero,.both => .both
 | true,.zero,.either => .either
 | true,.left,.zero => .left
 | true,.left,.left => .left
 | true,.left,.right => .either
 | true,.left,.both => .left
 | true,.left,.either => .either
 | true,.right,.zero => .right
 | true,.right,.left => .either
 | true,.right,.right => .right
 | true,.right,.both => .right
 | true,.right,.either => .either
 | true,.both,.zero => .both
 | true,.both,.left => .left
 | true,.both,.right => .right
 | true,.both,.both => .both
 | true,.both,.either => .either
 | true,.either,.zero => .either
 | true,.either,.left => .either
 | true,.either,.right => .either
 | true,.either,.both => .either
 | true,.either,.either => .either
theorem mN (op:Bool) (a b:Nat) (x y:Y2) :
   (gk op x y).word a b=if op then x.word a b|||y.word a b
     else x.word a b&&&y.word a b:=by
 apply Nat.eq_of_testBit_eq;intro i
 cases op <;> cases x <;> cases y <;>
   simp only [gk,Y2.word,Nat.testBit_and,Nat.testBit_or,ite_true,ite_false,Bool.false_eq_true,Nat.zero_testBit]
 all_goals cases a.testBit i <;> cases b.testBit i <;> decide
theorem pT {ws:List Nat} {a b w:Nat} (raw:∀ v∈ws,v=a\/v=b)
   (h:X6 ws w):∃ k:Y2,w=k.word a b:=by
 induction h with
 | zero=>exact ⟨.zero,rfl⟩
 | prev m => rcases raw _ m with rfl | rfl
             . exact ⟨.left,rfl⟩
             . exact ⟨.right,rfl⟩
 | join _ _ u v =>
   obtain ⟨x,rfl⟩:=u;obtain ⟨y,rfl⟩:=v;exact ⟨gk true x y,(mN true a b x y).symm⟩
 | meet _ _ u v =>
   obtain ⟨x,rfl⟩:=u;obtain ⟨y,rfl⟩:=v;exact ⟨gk false x y,(mN false a b x y).symm⟩
def fe:List Nat->List Nat
 | []=>[0]
 | [a]=>[0,a]
 | a::b::_=>[0,a,b,a&&&b,a|||b]
theorem oB {ws:List Nat} (len:ws.length<=2) {w:Nat} (h:X6 ws w) :
   w∈fe ws:=by
 rcases ws with _|⟨a,_|⟨b,tail⟩⟩
 . obtain ⟨k,hk⟩:=pT (a:=0) (b:=0) (by simp) h
   cases k <;> simpa [fe,Y2.word] using hk
 . obtain ⟨k,hk⟩:=pT (a:=a) (b:=a) (by simp) h
   cases k <;> simp_all [fe,Y2.word]
 . have tl:tail=[]:=by simpa using len
   subst tail;obtain ⟨k,rfl⟩:=pT (a:=a) (b:=b) (by simp) h
   cases k <;> simp [fe,Y2.word]
theorem Y0.length_eq {rs:List Pair} {ws:List Nat} (g:Y0 rs ws) :
   ws.length=rs.length:=by induction g <;> simp_all
end Q1
namespace Q3
open Group4.Fanout
open X5 Q1 Finset
variable {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S)
noncomputable def bi:Finset (Fin N) :=
 univ.filter fun w=>w∉D.input/\D.cg w=false ∧
  (raw K (sides K w).1≠0\/raw K (sides K w).2≠0)
noncomputable def ce:List (Fin N):=(bi K).sort (· >= ·)
noncomputable def dn:List Pair:=((ce K).map (gf K)).reverse
theorem j5 {w:Fin N} (hw:w∉D.input) :
   (sides K w).1 < w/\(sides K w).2 < w:=by
 constructor <;> apply D.bo <;> rw [fl K hw] <;> simp
theorem oE (w:Fin N) (history:List (Fin N))
 (covers:∀ i∈bi K,i ≤ w->i∈history) :
   ∃ x,X6 (history.map (cp K)) x/\cp K w=raw K w|||x:=by
 induction w using (measure (fun v:Fin N=>v.val)).wf.induction with
 | h w ih =>
   by_cases input : w ∈ D.input
   . exact ⟨0,.zero,by simp [rW K input]⟩
   by_cases used : w ∈ bi K
   . exact ⟨_,.prev (List.mem_map.mpr ⟨_,covers w used le_rfl,rfl⟩),(nC K w).symm⟩
   let a:=(sides K w).1
   let b:=(sides K w).2
   have ea:a < w:=(j5 K input).1;have eb:b < w:=(j5 K input).2
   obtain ⟨x,cx,ax⟩:=ih a ea (fun i hi hle=>covers i hi (hle.trans ea.le))
   obtain ⟨y,cy,byy⟩:=ih b eb (fun i hi hle=>covers i hi (hle.trans eb.le))
   cases op : D.cg w
   . have empty:raw K a=0/\raw K b=0:=by
       simpa [bi,input,op,a,b] using used
     have val:cp K w=x&&&y:=by
       rw [kE K input];simp only [op,Bool.false_eq_true,ite_false];change cp K a&&&cp K b=_;rw [ax,byy,empty.1,empty.2,Nat.zero_or,Nat.zero_or]
     refine ⟨_,.meet cx cy,?_⟩
     rw [←val];exact (nC K w).symm
   . refine ⟨_,.join cx cy,?_⟩
     rw [kE K input,sQ K input op];simp only [op,ite_true]
     change cp K a|||cp K b=(raw K a|||raw K b)|||(x|||y)
     rw [ax,byy]
     ac_rfl
theorem p3 (ws:List (Fin N))
   (all:∀ w∈ws,w∈bi K) (sorted:ws.Pairwise (· > ·))
   (initial:∀ w∈ws,∀ j∈bi K,j < w->j∈ws) :
   Y0 (ws.map (gf K)) (ws.map (cp K)):=by
 induction ws with
 | nil=>exact .nil
 | cons w rest ih =>
   have known:=all w (by simp)
   have spec:w∉D.input/\D.cg w=false ∧
       (raw K (sides K w).1≠0\/raw K (sides K w).2≠0):=by
     simpa [bi] using known
   obtain ⟨below,ord⟩:=List.pairwise_cons.mp sorted
   have bo (j:Fin N) (hj:j∈bi K) (lt:j < w):j∈rest:=by
     rcases List.mem_cons.mp (initial w (by simp) j hj lt) with eq|mem
     . exact (lt.ne eq).elim
     . exact mem
   have prior:=ih (fun v hv=>all v (by simp [hv])) ord (fun v hv j hj hlt =>
     bo j hj (hlt.trans (below v hv)))
   have left:=(j5 K spec.1).1;have right:=(j5 K spec.1).2
   obtain ⟨x,cx,ax⟩:=oE K (sides K w).1 rest (fun j hj hle=>bo j hj (lt_of_le_of_lt hle left))
   obtain ⟨y,cy,byy⟩:=oE K (sides K w).2 rest (fun j hj hle=>bo j hj (lt_of_le_of_lt hle right))
   have value:=kE K spec.1;simp only [spec.2.1,Bool.false_eq_true,ite_false,ax,byy] at value;simp only [List.map_cons,gf,value];exact Y0.gate prior cx cy
theorem gp:Y0 (dn K).reverse ((ce K).map (cp K)):=by
 rw [dn,List.reverse_reverse];apply p3
 . intro w hw
   simpa [ce] using hw
 . exact (bi K).sortedGT_sort.pairwise
 . intro w hw j hj lt
   simpa [ce] using hj
theorem ip:X6 ((ce K).map (cp K)) 12398057740:=by
 obtain ⟨x,cx,eq⟩:=oE K S.output (ce K)
   (fun j hj _=> by simpa [ce] using hj)
 rw [rD,o6,Nat.zero_or] at eq;exact eq ▸ cx
end Q3
namespace ProducerNormal
open Group4.Fanout
open Finset
variable {N:Nat} (D:OrderedCircuit N)
end ProducerNormal
namespace X5.Producer
open Group4
open CutCheck
private theorem lx {cap:List Nat} (M:Model cap)
 {g v:Nat} {o:Bool} (a:M.side g v o=true)
   (b:M.side g v (!o)=true):False:=by
 cases o
 . exact Bool.false_ne_true ((M.opposite g v a).symm.trans b)
 . exact Bool.false_ne_true ((M.opposite g v b).symm.trans a)
private theorem ka {cap:List Nat} {M:Model cap} {g:Nat} {o:Bool}
   {c:Cut} (h:X9 M c g o):X9 M (CutCheck.flip c) g (!o):=by
 refine ⟨h.right,?_,h.dt,?_⟩
 . simpa [CutCheck.flip] using h.left
 . simpa [CutCheck.flip] using h.ed
private theorem iu {p q:Nat}
 (separate:∀ v,p.testBit v=true->q.testBit v=true->False) :
   p&&&q=0:=by
 apply Nat.eq_of_testBit_eq;intro v;simp only [Nat.testBit_and,Nat.zero_testBit]
 cases hp : p.testBit v <;> cases hq : q.testBit v <;> first
 | rfl
 | exact False.elim (separate v hp hq)
private theorem ld {cap:List Nat} {M:Model cap} {g:Nat} {o:Bool}
 {a b:Cut} (ha:X9 M a g o) (hb:X9 M b g o)
   (pa:mR a) (pb:mR b):∃ r,pY a b=some r/\mR r/\X9 M r g o:=by
 let r:Cut:=⟨a.posA|||b.posA,a.posB|||b.posB,a.negA|||b.negA,
   a.negB|||b.negB,a.pinA|||b.pinA,a.pinB|||b.pinB⟩
 have all:X9 M r g o:=by
   constructor
   . intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h;exact h.elim (ha.left v) (hb.left v)
   . intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h;exact h.elim (ha.right v) (hb.right v)
   . intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h;exact h.elim (ha.ed v) (hb.ed v)
   . intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h;exact h.elim (ha.dt v) (hb.dt v)
 have cross:r.posA&&&r.posB=0:=iu
   (fun v x y=>lx M (all.left v x) (all.right v y))
 have absentA:r.posA&&&r.negA=0:=iu
   (fun v x y=>Bool.false_ne_true ((all.ed v y).symm.trans (all.left v x)))
 have absentB:r.posB&&&r.negB=0:=iu
   (fun v x y=>Bool.false_ne_true ((all.dt v y).symm.trans (all.right v x)))
 refine ⟨r,?_,?_,all⟩
 . change
     (if (r.posA&&&r.posB) != 0||(r.posA&&&r.negA) != 0||(r.posB&&&r.negB) != 0 ||
       (a.pinA != 0&&b.pinA != 0)||(a.pinB != 0&&b.pinB != 0)
     then none else some r)=some r
   simp [cross,absentA,absentB,pa.1,pa.2]
 . simp [r,mR,pa.1,pa.2,pb.1,pb.2]
private theorem jm {α β : Type} [DecidableEq β] (f : α -> β) (l : List α)
 (duplicated:¬(l.map f).Nodup) :
   ∃ pre mid post a b,l=pre++a::(mid++b::post)/\f a=f b:=by
 induction l with
 | nil=>exact False.elim (duplicated List.nodup_nil)
 | cons a old ih =>
   by_cases ha : f a ∈ old.map f
   . obtain ⟨b,inB,eq⟩:=List.mem_map.mp ha
     obtain ⟨mid,post,form⟩:=List.append_of_mem inB;exact ⟨[],mid,post,a,b,by simp [form],eq.symm⟩
   . have rest:¬List.Nodup (old.map f):=by
       intro yes;exact duplicated (List.nodup_cons.mpr ⟨ha,yes⟩)
     obtain ⟨pre,mid,post,b,c,form,eq⟩:=ih rest;exact ⟨a::pre,mid,post,b,c,by simp [form],eq⟩
def j4 {cap:List Nat} (M:Model cap) (board:List Cut):Prop :=
 ∃ code:Cut->Nat×Bool,(board.map (fun c=>(code c).1)).Nodup ∧
   ∀ c∈board,mR c/\X9 M c (code c).1 (code c).2
theorem lH {cap:List Nat} {M:Model cap} {board:List Cut}
 (dx:hX M board):j4 M board ∨
   ∃ child∈r8 board,child.length < board.length/\hX M child:=by
 classical
 let code (c:Cut):Nat×Bool :=
   if hc:c∈board then (dx c hc).2.choose else (0,false)
 have paint (c:Cut) (mem:c∈board):X9 M c (code c).1 (code c).2:=by
   simpa [code,mem] using (dx c mem).2.choose_spec
 by_cases sep : (board.map (fun c => (code c).1)).Nodup
 . exact Or.inl ⟨code,sep,fun c m=>⟨(dx c m).1,paint c m⟩⟩
 right
 obtain ⟨pre,mid,post,a,b,shape,same⟩:=jm _ _ sep
 let tail:=pre++mid++post
 have ma:a∈board:=by simp [shape]
 have mb:b∈board:=by simp [shape]
 have rest {v:Cut} (h:v∈tail):v∈board:=by simp [tail] at h;simp [shape];tauto
 have gt:∃ z∈[b,CutCheck.flip b],mR z/\X9 M z (code a).1 (code a).2:=by
   by_cases eq : (code a).2 = (code b).2
   . exact ⟨b,by simp,(dx b mb).1,same.symm ▸ eq.symm ▸ paint b mb⟩
   . have opp : (!(code b).2) = (code a).2 :=by cases A : (code a).2 <;> cases B : (code b).2 <;> simp_all
     exact ⟨CutCheck.flip b,by simp,⟨(dx b mb).1.2,(dx b mb).1.1⟩,
       same.symm ▸ opp ▸ ka (paint b mb)⟩
 obtain ⟨z,mz,bare,pz⟩:=gt;obtain ⟨w,mer,bw,pw⟩:=ld (paint a ma) pz (dx a ma).1 bare
 refine ⟨hD (w::tail),List.mem_flatMap.mpr ⟨(a,b,tail),?_,?_⟩,?_,?_⟩
 . rw [shape]
   exact jB pre mid post a b
 . apply List.mem_filterMap.mpr
   exact ⟨z,mz,by simp [mer]⟩
 . have ins (x:Cut) (l:List Cut):(CutCheck.insert x l).length=l.length+1:=by
     induction l with
     | nil=>rfl
     | cons a l ih =>
       unfold CutCheck.insert;split <;> simp [ih]
   have can (l:List Cut):(hD l).length=l.length:=by
     induction l with
     | nil=>rfl
     | cons a l ih=>simpa [hD,ins] using ih
   simp [can,shape,tail,List.length_append];omega
 . apply i2
   intro c mc
   rcases List.mem_cons.mp mc with rfl|h
   . exact ⟨bw,code a,pw⟩
   . exact dx c (rest h)
theorem m9 {cap:List Nat} {M:Model cap} {board:List Cut} (p:hX M board)
   {fuel:Nat} (room:board.length ≤ fuel):∃ b∈lN fuel board,j4 M b:=by
 induction fuel generalizing board with
 | zero =>
   have z:board=[]:=List.length_eq_zero_iff.mp (by omega);subst board
   exact ⟨[],by simp [lN],fun c=>(0,false),by simp,by simp⟩
 | succ n ih =>
   rcases lH p with distinct|⟨child,mc,smaller,g⟩
   . exact ⟨board,List.mem_cons_self,distinct⟩
   . obtain ⟨r,mr,codes⟩:=ih g (by omega)
     exact ⟨r,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,mc,mr⟩),codes⟩
end X5.Producer
namespace X5.Producer
open Group4
open CutCheck
end X5.Producer
namespace X5.Producer
open Finset
open Group4
theorem nN {v k:Nat} {rows:List Q7} {xs:List Nat}
 (fit:List.Forall₂ (fun c x=>x < 4/\dh c v x=true) rows xs)
   (budget:used xs<=k):xs∈j3 v rows k:=by
 induction fit generalizing k with
 | nil=>simp [j3]
 | @cons c x cs xs ok tail ih =>
   simp only [used] at budget
   have has : x=0 \/ k>0 :=by by_cases eq : x = 0 <;> simp_all;omega
   have rest : used xs <= (if x==0 then k else k-1) :=by by_cases eq : x = 0 <;> simp_all;omega
   apply List.mem_flatMap.mpr
   refine ⟨x,List.mem_range.mpr ok.1,?_⟩
   have yes:(dh c v x&&(x==0||decide (k>0)))=true:=by simpa [ok.2] using has
   simp only [yes,ite_true];exact List.mem_map.mpr ⟨xs,ih rest,rfl⟩
theorem n6 {rows:List Q7} {caps:List (Nat×Nat)} {cs:List (List Nat)}
 (fit:List.Forall₂ (fun vk c=>c∈j3 vk.1 rows vk.2) caps cs) :
   cs∈iL rows caps:=by
 induction fit with
 | nil=>simp [iL]
 | cons ok _ ih =>
   exact List.mem_flatMap.mpr ⟨_,ok,List.mem_map.mpr ⟨_,ih,rfl⟩⟩
theorem nM {caps arcs seed slack extra cs}
 (size:extra<=slack)
 (fits:List.Forall₂ (fun vk c=>c∈j3 vk.1 (seed++List.replicate extra Q7.empty) vk.2) caps cs)
 (arcsOk:iQ arcs cs=true) (bits:iU (seed.length+extra) cs=true) :
   cs∈lM caps arcs seed slack:=by
 apply List.mem_flatMap.mpr
 refine ⟨extra,List.mem_range.mpr (by omega),List.mem_filter.mpr ⟨n6 fits,?_⟩⟩
 simpa [arcsOk] using bits
end X5.Producer
namespace X5.Producer
open Group4
open CutCheck
open X5
open Q1
theorem nI (x:Pair) (ps:List Pair):(gX x ps).Perm (x::ps):=by
 induction ps with
 | nil=>exact .refl _
 | cons y ys ih =>
   unfold gX
   split
   . exact .refl _
   . exact (List.Perm.cons y ih).trans (List.Perm.swap _ _ _)
theorem mF (ps:List Pair):(gI ps).Perm ps:=by
 induction ps with
 | nil=>exact .refl _
 | cons x tail ih=>exact (nI x (gI tail)).trans (List.Perm.cons x ih)
open Finset
theorem j0 : ∀ (fuel w a:Nat),a ≤ w->a|||w=w->a∈fg fuel w
 | 0,w,a,hle,hor =>
   List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),beq_iff_eq.mpr hor⟩
 | _+1,0,a,hle,_=> by
   have ha:a=0:=by omega
   subst ha;simp [fg]
 | k+1,w+1,a,hle,hor=> by
   have hdiv:(a / 2)|||((w+1) / 2)=(w+1) / 2:=by
     apply Nat.eq_of_testBit_eq;intro i
     have hi:=congrArg (fun x=>x.testBit (i+1)) hor
     rw [Nat.testBit_or,Nat.testBit_succ,Nat.testBit_succ] at hi;rw [Nat.testBit_or];exact hi
   have hrec:a / 2∈fg k ((w+1) / 2) :=
     j0 k ((w+1) / 2) (a / 2) (by omega) hdiv
   rcases (show a % 2 = 0 \/ a % 2 = 1 by omega) with h0|h1
   . have ha:a=2*(a / 2):=by omega
     rw [ha]
     change 2*(a / 2)∈(let rest:=fg k ((w+1) / 2);let evens:=rest.map (2 * ·);if (w+1).testBit 0 then evens++rest.map (fun x=>2*x+1) else evens)
     dsimp only
     cases hw : (w + 1).testBit 0 with
     | true=>simp only [ite_true,List.mem_append,List.mem_map];exact Or.inl ⟨a / 2,hrec,rfl⟩
     | false=>simp only [Bool.false_eq_true,ite_false,List.mem_map];exact ⟨a / 2,hrec,rfl⟩
   . have ha0 : a.testBit 0=true:=by simp [Nat.testBit_zero,h1]
     have hw:(w+1).testBit 0=true:=by
       have hi:=congrArg (fun x=>x.testBit 0) hor
       rw [Nat.testBit_or,ha0,Bool.true_or] at hi;exact hi.symm
     have ha:a=2*(a / 2)+1:=by omega
     rw [ha]
     change 2*(a / 2)+1∈(let rest:=fg k ((w+1) / 2);let evens:=rest.map (2 * ·);if (w+1).testBit 0 then evens++rest.map (fun x=>2*x+1) else evens)
     dsimp only;simp only [hw,ite_true,List.mem_append,List.mem_map];exact Or.inr ⟨a / 2,hrec,rfl⟩
private theorem find?_pred {α : Type} {p : α -> Bool} : ∀ {xs:List α} {x : α},xs.find? p=some x->p x=true
 | [],_,h => by cases h
 | y::ys,x,h=> by
   simp only [List.find?] at h
   cases hp : p y with
   | true=>simp [hp] at h;subst h;exact hp
   | false=>simp [hp] at h;exact find?_pred h
theorem lE (seeds:List Nat) (U:Finset Nat) (budget:Nat) (bound:U.card<=budget)
   (joins:∀ w∈U,∃ a∈seeds.toFinset ∪ U,∃ b∈seeds.toFinset ∪ U,a<w/\b<w/\a|||b=w) :
   ∀ fuel known,known.Nodup->known.toFinset⊆U->gL seeds budget fuel known=true:=by
 intro fuel
 induction fuel with
 | zero =>
   intro known nd sub;apply decide_eq_true;rw [<- List.toFinset_card_of_nodup nd];exact (card_le_card sub).trans bound
 | succ fuel ih =>
   intro known nd sub;unfold gL;apply Bool.and_eq_true_iff.mpr
   constructor
   . apply decide_eq_true
     rw [<- List.toFinset_card_of_nodup nd];exact (card_le_card sub).trans bound
   . split
     next=>rfl
     next w eq =>
       have hw:w∈known:=List.mem_of_find?_eq_some eq
       have hnot:jN (seeds++known) w=false:=by
         have hp:=find?_pred eq
         cases hr : jN (seeds ++ known) w <;> simp [hr] at hp ⊢
       obtain ⟨a,ma,b,mb,la,lb,val⟩:=joins w (sub (List.mem_toFinset.mpr hw))
       have hne:a≠b:=by intro h;subst h;rw [Nat.or_self] at val;omega
       have hpos_a:0 < a:=by
         by_contra h
         have h0 : a=0:=by omega
         rw [h0,Nat.zero_or] at val;omega
       have hpos_b:0 < b:=by
         by_contra h
         have h0 : b=0:=by omega
         have hz:a|||0=a:=Nat.eq_of_testBit_eq fun i=> by simp
         rw [h0,hz] at val;omega
       have hba_val:b|||a=w:=by
         rw [<- val];exact Nat.eq_of_testBit_eq fun i=> by simp [Nat.testBit_or,Bool.or_comm]
       have aw:a|||w=w:=by rw [<- val,← Nat.or_assoc,Nat.or_self]
       have bw:b|||w=w:=by rw [<- val,Nat.or_left_comm b a b,Nat.or_self]
       have sa:a∈lW w :=
         List.mem_filter.mpr ⟨j0 16 w a (by omega) aw,Bool.and_eq_true_iff.mpr ⟨decide_eq_true hpos_a,decide_eq_true la⟩⟩
       have sb:b∈lW w :=
         List.mem_filter.mpr ⟨j0 16 w b (by omega) bw,Bool.and_eq_true_iff.mpr ⟨decide_eq_true hpos_b,decide_eq_true lb⟩⟩
       have hsub_ins:∀ x y,x∈seeds.toFinset ∪ U->y∈seeds.toFinset ∪ U->(k4 seeds known x y).toFinset⊆U:=by
         intro x y hx hy z hz;obtain ⟨mem,off⟩:=List.mem_filter.mp (List.mem_dedup.mp (List.mem_toFinset.mp hz))
         have notSeed:z∉seeds.toFinset:=by
           intro on;have yes:=List.contains_iff_mem.mpr (List.mem_toFinset.mp on);change (!seeds.contains z)=true at off;rw [yes] at off;contradiction
         rcases List.mem_cons.mp mem with e|rest
         . exact e ▸ (mem_union.mp hx).resolve_left (e ▸ notSeed)
         rcases List.mem_cons.mp rest with e|rem
         . exact e ▸ (mem_union.mp hy).resolve_left (e ▸ notSeed)
         . exact sub (List.mem_toFinset.mpr rem)
       cases hfull : (known.length == budget) with
       | true =>
         have hlen:known.length=budget:=beq_iff_eq.mp hfull
         have hcard:U.card<=known.toFinset.card:=by rw [List.toFinset_card_of_nodup nd,hlen];exact bound
         have heqU:known.toFinset=U:=Finset.eq_of_subset_of_card_le sub hcard
         have ha_p:a∈seeds++known:=by
           rw [<- heqU] at ma
           rcases mem_union.mp ma with h1|h2
           . exact List.mem_append_left _ (List.mem_toFinset.mp h1)
           . exact List.mem_append_right _ (List.mem_toFinset.mp h2)
         have hb_p:b∈seeds++known:=by
           rw [<- heqU] at mb
           rcases mem_union.mp mb with h1|h2
           . exact List.mem_append_left _ (List.mem_toFinset.mp h1)
           . exact List.mem_append_right _ (List.mem_toFinset.mp h2)
         have hru:jN (seeds++known) w=true:=by
           unfold jN
           exact List.any_eq_true.mpr ⟨a,ha_p,Bool.and_eq_true_iff.mpr ⟨decide_eq_true la,
             List.any_eq_true.mpr ⟨b,hb_p,Bool.and_eq_true_iff.mpr ⟨decide_eq_true lb,beq_iff_eq.mpr val⟩⟩⟩⟩
         rw [hru] at hnot;contradiction
       | false =>
         simp only [Bool.false_eq_true,ite_false]
         cases hone : (known.length + 1 == budget) with
         | true =>
           simp only [ite_true];have hlen1 : known.length+1=budget:=beq_iff_eq.mp hone
           have hor:a∈seeds++known\/b∈seeds++known:=by
             by_cases ha_in : a ∈ seeds ++ known
             . exact Or.inl ha_in
             by_cases hb_in : b ∈ seeds ++ known
             . exact Or.inr hb_in
             exfalso
             have haU:a∈U:=(mem_union.mp ma).resolve_left (fun hs=>ha_in (List.mem_append_left _ (List.mem_toFinset.mp hs)))
             have hbU:b∈U:=(mem_union.mp mb).resolve_left (fun hs=>hb_in (List.mem_append_left _ (List.mem_toFinset.mp hs)))
             have haK:a∉known.toFinset:=fun hk=>ha_in (List.mem_append_right _ (List.mem_toFinset.mp hk))
             have hbK:b∉known.toFinset:=fun hk=>hb_in (List.mem_append_right _ (List.mem_toFinset.mp hk))
             have hna:a∉insert b known.toFinset:=by
               intro hm;rcases Finset.mem_insert.mp hm with rfl | hk
               . exact hne rfl
               . exact haK hk
             have hct:=card_le_card (insert_subset haU (insert_subset hbU sub));rw [card_insert_of_notMem hna,card_insert_of_notMem hbK,List.toFinset_card_of_nodup nd] at hct;omega
           rcases hor with ha_p|hb_p
           . exact List.any_eq_true.mpr ⟨a,
               List.mem_filter.mpr ⟨ha_p,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hpos_a,decide_eq_true la⟩,beq_iff_eq.mpr aw⟩⟩,
               List.any_eq_true.mpr ⟨b,sb,Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr val,ih _ (List.nodup_dedup _) (hsub_ins a b ma mb)⟩⟩⟩
           . exact List.any_eq_true.mpr ⟨b,
               List.mem_filter.mpr ⟨hb_p,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hpos_b,decide_eq_true lb⟩,beq_iff_eq.mpr bw⟩⟩,
               List.any_eq_true.mpr ⟨a,sa,Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hba_val,ih _ (List.nodup_dedup _) (hsub_ins b a mb ma)⟩⟩⟩
         | false =>
           simp only [Bool.false_eq_true,ite_false]
           rcases Nat.lt_or_gt_of_ne hne with hab|hba
           . exact List.any_eq_true.mpr ⟨a,sa,List.any_eq_true.mpr ⟨b,sb,
               Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hab,beq_iff_eq.mpr val⟩,
                 ih _ (List.nodup_dedup _) (hsub_ins a b ma mb)⟩⟩⟩
           . exact List.any_eq_true.mpr ⟨b,sb,List.any_eq_true.mpr ⟨a,sa,
               Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hba,beq_iff_eq.mpr hba_val⟩,
                 ih _ (List.nodup_dedup _) (hsub_ins b a mb ma)⟩⟩⟩
end X5.Producer
namespace X5.Producer
open Group4
open Fanout Finset ProducerEnd
variable {N:Nat} {D:OrderedCircuit N} (S:D.X4)
def iC (x g:Fin N):Prop :=
 D.cg g=false/\∃ p∈D.ak g,D.value {x} p=true
theorem mK {x g:Fin N} (hit:iC (D:=D) x g):g∉D.input:=by intro inp;obtain ⟨_,p,mem,_⟩:=hit;simp [D.cr g inp] at mem
theorem sB (T:Finset (Fin N)) {slack:Nat} (sat:S.bl<=T.card+slack)
 (forks:∀ t∈T,2 ≤ D.be t) {x:Fin N} (inp:x∈D.input) (gates:Finset (Fin N))
 (hit:∀ g∈gates,iC (D:=D) x g) :
   gates.card<=1+(S.ar x ∩ T).card+slack:=by
 classical
 let A:=S.ar x
 let J:=gates ∩ A
 let L:=fU D.ak A
 have meets (g:Fin N) (mem:g∈J) :
     g∈(S.ar x).erase x/\2<=(D.ak g ∩ S.ar x).card:=by
   obtain ⟨mg,inside⟩:=mem_inter.mp mem;have h:=hit g mg;have notInput:=mK h
   have neq:g≠x:=fun eq=>notInput (eq ▸ inp)
   have on:=S.bf.mp inside;rw [D.cK _ _ notInput] at on
   have all:D.ak g⊆S.ar x:=by
     simp [h.1] at on;intro p mp;exact S.bf.mpr (on p mp)
   exact ⟨mem_erase.mpr ⟨neq,inside⟩,by rw [Finset.inter_eq_left.mpr all,D.cz _ notInput]⟩
 have budget:=mZ S T sat forks inp J meets
 have leaves:gates \ A⊆L:=by
   intro g mg;obtain ⟨atG,off⟩:=mem_sdiff.mp mg;obtain ⟨_,p,mp,on⟩:=hit g atG;simpa [L,fU] using (show g∉A/\∃ p∈A,p∈D.ak g from ⟨off,p,S.bf.mpr on,mp⟩)
 have less:=card_le_card leaves;have total:=Finset.card_sdiff_add_card_inter gates A;change L.card+(gates ∩ A).card<=_ at budget;omega
theorem pW {x g w:Fin N} (inp:x∈D.input) (exit:D.cq x w)
   (hit:iC (D:=D) x g):g=w:=by
 obtain ⟨op,p,mp,on⟩:=hit;have path:=(D.eg inp exit p).mp on
 rcases D.dp (D.end_spec x) p path with last|⟨q,mq⟩
 . rw [last] at mp
   exact D.dc exit.1 mp
 . have eq:=D.dc mq.1 mp
   rw [eq,mq.2] at op
   contradiction
theorem oJ {x w:Fin N} (inp:x∈D.input) (exit:D.cq x w)
   (gs:Finset (Fin N)) (h:∀ g∈gs,iC (D:=D) x g):gs.card ≤ 1:=by
 have sub:gs ⊆ {w} :=by intro g mem;simpa using pW inp exit (h g mem)
 simpa using Finset.card_le_card sub
end X5.Producer
namespace X5.Producer
open Group4
open Fanout Finset ProducerEnd
variable {N:Nat} {D:OrderedCircuit N} (S:D.X4)
def lO (x y:Fin N):Prop:=D.value {x} (D.ap y)=true
theorem r9 {x:Fin N} (inp:x∈D.input) (w:Fin N) (on:w∈S.ar x) :
   D.orPath x w\/D.ap x<=w:=by
 induction w using (measure (fun y:Fin N=>y.val)).wf.induction with
 | h w ih =>
   by_cases eq : w=x
   . exact Or.inl (eq ▸ .refl)
   obtain ⟨p,mem⟩:=S.fj inp w on eq;obtain ⟨mp,act⟩:=mem_inter.mp mem
   rcases ih p (D.bo mp) act with path|le
   . rcases D.dp (D.end_spec x) p path with eqEnd|⟨g,hg⟩
     . exact Or.inr (eqEnd ▸ (D.bo mp).le)
     . exact Or.inl (path.tail ((D.dc hg.1 mp) ▸ hg))
   . exact Or.inr (le.trans (D.bo mp).le)
include S in
theorem pG {x y:Fin N} (inp:x∈D.input)
   (on:lO (D:=D) x y):D.ap x<=D.ap y:=by
 rcases r9 S inp _ (S.bf.mpr on) with path|le
 . exact le_of_eq (D.ib path (D.end_spec y).1)
 . exact le
theorem pF {x y z:Fin N} (xy:lO (D:=D) x y) (yz:lO (D:=D) y z) :
   lO (D:=D) x z:=by
 by_cases path : D.orPath y (D.ap z)
 . have eq:=D.ib path (D.end_spec z).1
   simpa [lO,←eq] using xy
 . have xp:({x} : Finset (Fin N)) ⊆ {x,y} :=by simp
   have yp:({y} : Finset (Fin N)) ⊆ {x,y} :=by simp
   have agree:D.value {x,y} (D.ap y)=D.value {x} (D.ap y) :=
     (D.value_mono xp _ xy).trans xy.symm
   have eq:=D.jw (P:={x,y}) (Q:={x}) (D.end_spec y)
     (fun v _ ne=> by simp [ne]) agree path
   exact eq.symm.trans (D.value_mono yp _ yz)
end X5.Producer
namespace X5.Producer
open Group4
open Fanout Finset CutCheck X5
theorem tH {n g z u v w} :
 (v,w)∈j7 n g z u↔v<n/\w<n/\v≠w/\u.testBit v=false ∧
     hF n g z u v w=true:=by
 simp only [j7,List.mem_flatMap,List.mem_filterMap,List.mem_range]
 constructor
 . rintro ⟨a,ha,b,hb,entry⟩
   split at entry
   next hit =>
     obtain ⟨rfl,rfl⟩:a=v/\b=w:=by simpa using entry
     have good:=hit;simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at good;exact ⟨ha,hb,good.1.1,good.1.2,good.2⟩
   next=>contradiction
 . rintro ⟨ha,hb,ne,un,qb⟩
   exact ⟨v,ha,w,hb,by simp [ne,un,qb]⟩
variable {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S)
abbrev gT (a:K.Class):=S.Branch (K.ad.aj a)
abbrev jD (a b:K.Class):=lO (D:=D) (K.ad.aj a) (K.ad.aj b)
theorem hW {v:K.Class} : K.ad.al.testBit v.val=false↔gT K v:=by
 classical
 have bit:=K.ad.cL v
 cases h : K.ad.al.testBit v.val <;> simp_all [gT]
theorem qb {a b:K.Class} (branch:gT K b) (act:jD K a b) :
 hF (ao K.ag).length (fF K.ag true) (fF K.ag false)
     K.ad.al a.val b.val=true:=by
 have un:(!K.ad.al.testBit b.val)=true:=by
   simp [(hW K).mpr branch]
 apply Bool.and_eq_true_iff.mpr ⟨un,List.all_eq_true.mpr ?_⟩
 intro j mem
 let t:K.Class:=⟨j,List.mem_range.mp mem⟩
 by_cases on : g8 (fF K.ag true) b.val j=true
 . have edge:=(K.ad.graph_bit b t).mp (K.dy (w:=t) on)
   have dom:K.ad.di a t :=
     S.cn (K.ad.au b) act _ edge
   have ne:a.val≠j:=by
     intro h;have eq:a=t:=Fin.ext h;exact S.ju (K.ad.au a) (eq ▸ dom)
   have off:g8 (fF K.ag false) a.val j=false:=by
     apply Bool.eq_false_iff.mpr;intro z;have h:=K.dy (label:=false) (v:=a) (w:=t) z;rw [(K.ad.graph_bit a t).mpr dom] at h
     contradiction
   simp [on,j1,ne,off]
 . simp [on]
noncomputable def fD:Arcs:=by
 classical
 let n:=(ao K.ag).length
 exact (j7 n (fF K.ag true) (fF K.ag false) K.ad.al).filter fun (v,w) =>
  if vi:v<n then if wi:w<n then decide (jD K ⟨v,vi⟩ ⟨w,wi⟩) else false else false
theorem hQ {a b:K.Class} : (a.val,b.val)∈fD K ↔
   a≠b/\gT K a/\gT K b/\jD K a b:=by
 classical
 simp only [fD,List.mem_filter,tH,dite_eq_left a.isLt,dite_eq_left b.isLt,decide_eq_true_eq];have ua:=K.ad.cL a;have ub:=K.ad.cL b
 constructor
 . rintro ⟨⟨_,_,ne,un,el⟩,ar⟩
   have notB:=(Bool.and_eq_true_iff.mp el).1
   exact ⟨fun eq=>ne (congrArg Fin.val eq),(hW K).mp un,(hW K).mp (by simpa using notB),ar⟩
 . rintro ⟨ne,ba,bb,act⟩
   exact ⟨⟨a.isLt,b.isLt,fun eq=>ne (Fin.ext eq),(hW K).mpr ba,qb K bb act⟩,act⟩
theorem iI {v w:Nat} (h:(v,w)∈fD K) :
   v < (ao K.ag).length/\w < (ao K.ag).length:=by obtain ⟨ch,_⟩:=List.mem_filter.mp h;have bounds:=tH.mp ch;exact ⟨bounds.1,bounds.2.1⟩
theorem lS:fD K∈pN K.ag K.ad.al:=by
 classical
 apply List.mem_filter.mpr
 constructor
 . exact List.mem_sublists.mpr (List.filter_sublist ..)
 . apply List.all_eq_true.mpr
   rintro ⟨v,w⟩ edge;obtain ⟨vb,wb⟩:=iI K edge
   let a:K.Class:=⟨v,vb⟩
   let b:K.Class:=⟨w,wb⟩
   obtain ⟨ne,ba,bb,act⟩:=(hQ K (a:=a) (b:=b)).mp edge
   have slt {x y:K.Class} (h:jD K x y) (diff:x≠y) :
       D.ap (K.ad.aj x) < D.ap (K.ad.aj y) :=
     lt_of_le_of_ne (pG S (K.ad.au x) h)
       (fun eq=>diff (K.ad.bt eq))
   apply Bool.and_eq_true_iff.mpr
   constructor
   . simp only [Bool.not_eq_true',Bool.eq_false_iff]
     intro mem;obtain ⟨_,_,_,other⟩:=(hQ K (a:=b) (b:=a)).mp (List.contains_iff_mem.mp mem);exact (not_lt_of_ge (slt act ne).le) (slt other ne.symm)
   . apply List.all_eq_true.mpr
     rintro ⟨x,y⟩ elem
     by_cases eq : x=w
     . subst x
       obtain ⟨_,yb⟩:=iI K elem
       let c:K.Class:=⟨y,yb⟩
       obtain ⟨diff,_,bc,second⟩:=(hQ K (a:=b) (b:=c)).mp elem
       have neq:a≠c:=by
         intro e
         exact (ne_of_lt ((slt act ne).trans (slt second diff))) (congrArg (fun t:K.Class=>D.ap (K.ad.aj t)) e)
       have secondHit:=(hQ K (a:=a) (b:=c)).mpr ⟨neq,ba,bc,pF act second⟩;simpa using (List.contains_iff_mem.mpr secondHit)
     . simp [eq]
end X5.Producer
namespace X5.Producer
open Group4
open Fanout Finset CutCheck X5
variable {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S)
noncomputable def jW:Finset K.Class:=by classical exact univ.filter (gT K)
noncomputable def iO:Finset (Fin N):=(jW K).image (D.ap ∘ K.ad.aj)
theorem lJ {t:Fin N} (m:t∈iO K):2<=D.be t:=by
 classical
 obtain ⟨v,vt,rfl⟩:=mem_image.mp m;exact (mem_filter.mp vt).2
theorem jS (_bound:S.bl<=6):6<=(iO K).card+spare (ao K.ag).length K.ad.al:=by
 classical
 let n:=(ao K.ag).length
 let p (i:Nat):=!K.ad.al.testBit i
 let marks:=(List.range n).filter p
 have eq:marks.toFinset=(jW K).image Fin.val:=by
   ext i
   constructor
   . intro h
     have inR:=List.mem_filter.mp (List.mem_toFinset.mp h:i∈marks)
     let q:K.Class:=⟨i,List.mem_range.mp inR.1⟩
     apply mem_image.mpr
     refine ⟨q,mem_filter.mpr ⟨mem_univ _,(hW K).mp ?_⟩,rfl⟩
     simpa [p,q] using inR.2
   . intro h
     obtain ⟨q,m,rfl⟩:=mem_image.mp h;apply List.mem_toFinset.mpr;apply List.mem_filter.mpr;exact ⟨List.mem_range.mpr q.isLt,by simp [p,(hW K).mpr (mem_filter.mp m).2]⟩
 have nodup:marks.Nodup:=(List.nodup_range (n:=n)).filter _
 have count:6<=i4 n K.ad.al+spare n K.ad.al:=by
   unfold spare;omega
 change 6<=(List.range n).countP p+spare (ao K.ag).length K.ad.al at count;rw [List.countP_eq_length_filter] at count;change 6<=marks.length+spare (ao K.ag).length K.ad.al at count
 rw [←List.toFinset_card_of_nodup nodup,eq,card_image_of_injective _ Fin.val_injective] at count;simpa only [iO,card_image_of_injective _ K.ad.bt] using count
theorem m3 : ∀ r:Fin 6,∃ c:Fin 6,
   fZ r.val c.val=true:=by decide +kernel
theorem m4 : ∀ c:Fin 6,∃ r:Fin 6,
   fZ r.val c.val=true:=by decide +kernel
theorem p4 {N:Nat} {D:OrderedCircuit N} {S:D.X4}
   (K:Q4 S) (a:K.Class):∃ b:K.Class,K.ad.di a b:=by
 let v:=K.fp a
 have eq:K.bk v=a:=K.gr a
 by_cases isRow : v.val < 6
 . let r:Fin 6:=⟨v.val,isRow⟩
   have vr:v=Fin.castAdd 6 r:=Fin.ext rfl;obtain ⟨c,edge⟩:=m3 r
   refine ⟨K.bk (Fin.natAdd 6 c),?_⟩
   rw [<- eq,vr];exact (K.eh _ _).mpr ((K.cl r c).mpr edge)
 . let c:Fin 6:=⟨v.val-6,by have:=v.isLt;omega⟩
   have vc:v=Fin.natAdd 6 c:=by
     apply Fin.ext;simp [c];omega
   obtain ⟨r,edge⟩:=m4 c
   refine ⟨K.bk (Fin.castAdd 6 r),?_⟩
   rw [<- eq,vc];exact (K.eh _ _).mpr (S.cu ((K.cl r c).mpr edge))
theorem nE (_cap:S.bl ≤ 6) (a:K.Class):∃ b:K.Class,K.ad.di a b :=
 p4 K a
theorem nB (cap:S.bl<=6) (a:K.Class) (gates:Finset (Fin N))
 (hit:∀ g∈gates,iC (D:=D) (K.ad.aj a) g) :
   gates.card<=fN (ao K.ag).length K.ad.al (fD K) a.val:=by
 classical
 by_cases ba : gT K a
 . let W:Finset K.Class:=(jW K).filter fun b=>jD K a b
   have same:S.ar (K.ad.aj a) ∩ iO K=W.image (D.ap ∘ K.ad.aj):=by
     ext w
     constructor
     . intro m
       obtain ⟨v,mv,rfl⟩:=mem_image.mp (mem_inter.mp m).2;exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mv,S.bf.mp (mem_inter.mp m).1⟩,rfl⟩
     . intro m
       obtain ⟨v,hv,rfl⟩:=mem_image.mp m;obtain ⟨f,on⟩:=mem_filter.mp hv;exact mem_inter.mpr ⟨S.bf.mpr on,mem_image.mpr ⟨v,f,rfl⟩⟩
   have within:=sB S (iO K) (cap.trans (jS K cap)) (fun _ h=>lJ K h)
     (K.ad.au a) gates hit
   rw [same,card_image_of_injective _ K.ad.bt] at within
   let ls:=(fD K).filter fun vw=>vw.1==a.val
   have sub:(W.erase a).image (fun b=>(a.val,b.val))⊆ls.toFinset:=by
     intro p h;obtain ⟨b,hb,rfl⟩:=mem_image.mp h;obtain ⟨ne,inW⟩:=mem_erase.mp hb;obtain ⟨br,ar⟩:=mem_filter.mp inW;have arc:=(hQ K (a:=a) (b:=b)).mpr ⟨ne.symm,ba,(mem_filter.mp br).2,ar⟩;exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨arc,by simp⟩)
   have inject:Function.Injective (fun b:K.Class=>(a.val,b.val)):=fun _ _ h=>Fin.ext (congrArg Prod.snd h)
   have le:=(card_le_card sub).trans ls.toFinset_card_le;rw [card_image_of_injective _ inject] at le
   have compare:W.card<=(W.erase a).card+1:=by
     by_cases ha : a ∈ W <;> simp [ha,Finset.card_erase_of_mem];omega
   unfold fN;rw [(hW K).mpr ba,List.countP_eq_length_filter];change gates.card<=2+spare (ao K.ag).length K.ad.al+ls.length;omega
 . have no:K.ad.al.testBit a.val=true:=(K.ad.cL a).mpr ba
   have someNeighbor:=nE K cap a;obtain ⟨b,adj⟩:=someNeighbor;obtain ⟨e,ex⟩:=S.dg (K.ad.au a) ba (K.ad.au b) adj;have le:=oJ (K.ad.au a) ex gates hit;simp [fN,no];omega
end X5.Producer
namespace X5.Producer
open Group4
open Fanout Finset CutCheck X5
variable {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S)
noncomputable def mP:=(List.range (ao K.ag).length).map (fN (ao K.ag).length K.ad.al (fD K))
theorem t2 (a:K.Class):(mP K).getD a.val 0 =
  fN (ao K.ag).length K.ad.al (fD K) a.val:=by rw [List.getD_eq_getElem _ _ (by simp [mP])];simp [mP]
noncomputable def gF (bound:S.bl<=6):Model (mP K) where
 side:=fY S K.ad.aj
 opposite:=jG S K.ad.aj
 capacity:=jH S K.ad.aj (mP K) (by
   intro v gs hit
   rw [t2]
   apply nB K bound v gs
   intro g mem
   obtain ⟨p,h⟩:=hit g mem
   exact ⟨h.1,p,h.2.1,h.2.2.1⟩)
end X5.Producer
namespace X5.Producer
open Group4
open X5
open Q3 (packed bits raw gf sides fl)
open Fanout
theorem i5 (m:Finite.Q2) (b:Nat) :
   Q3.da m b=fT m b:=by
 apply Nat.eq_of_testBit_eq;intro i;apply Bool.eq_iff_iff.mpr;rw [fT,CutCheck.cd]
 simp only [Q3.da,packed,Q3.mo,
   Bool.and_eq_true,decide_eq_true_eq]
 by_cases lt : i < 36
 . have sm:i / 6 < 6:=by omega
   simp [lt,Nat.mod_eq_of_lt sm]
 . simp [lt]
variable {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S)
theorem pA {g p:Fin N} (par:p∈D.ak g) (op:D.cg g=false)
 (b:Nat) (bs:∀ q:K.Class,b.testBit q.val=D.value {K.ad.aj q} p) :
 raw K p=fT K.ag b :=
 (Q3.rz K par op b bs).trans (i5 _ _)
theorem kZ (f:Fin 6->Fin 6->Bool) :
   packed f≠0↔∃ r c,f r c=true:=by
 constructor
 . contrapose!
   intro none
   have eq:f=fun _ _=>false:=by funext r c;simpa using none r c
   rw [eq];exact Q3.md
 . rintro ⟨r,c,yes⟩ no
   let k:=6*r.val+c.val
   have bit:=congrArg (fun n:Nat=>n.testBit k) no
   have bound:k < 36:=by dsimp [k];omega
   have rr:(⟨k/6 % 6,Nat.mod_lt _ (by decide)⟩:Fin 6)=r:=by ext;dsimp [k];omega
   have cc:(⟨k % 6,Nat.mod_lt _ (by decide)⟩:Fin 6)=c:=by ext;dsimp [k];omega
   simp only [packed,Q3.mo,Nat.zero_testBit,bound,
     decide_true,Bool.true_and,rr,cc,yes] at bit
   contradiction
theorem kY {g p:Fin N} (par:p∈D.ak g) (op:D.cg g=false) :
   raw K p≠0↔∃ q:K.Class,D.value {K.ad.aj q} p=true:=by
 rw [raw,kZ]
 constructor
 . rintro ⟨r,c,on⟩
   simp only [Bool.or_eq_true] at on
   rcases on with a|b
   . exact ⟨_,(Q3.fh K par op (Fin.castAdd 6 r)).symm.trans a⟩
   . exact ⟨_,(Q3.fh K par op (Fin.natAdd 6 c)).symm.trans b⟩
 . rintro ⟨q,on⟩
   let j:=K.fp q
   have val:D.value {K.wire j} p=true:=on
   by_cases lt : j.val < 6
   . let r:=(⟨j.val,lt⟩:Fin 6)
     have e:Fin.castAdd 6 r=j:=Fin.ext rfl;exact ⟨r,0,Bool.or_eq_true_iff.mpr (Or.inl (by simpa [Q4.row,e] using val))⟩
   . let c:=(⟨j.val-6,by have:=j.isLt;omega⟩:Fin 6)
     have e:Fin.natAdd 6 c=j:=by apply Fin.ext;simp [c];omega
     refine ⟨0,c,Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
     change D.value {K.wire (Fin.natAdd 6 c)} p=true;rw [e];exact val
theorem gD (g:Fin N) :
   g∈Q3.bi K↔∃ q:K.Class,iC (D:=D) (K.ad.aj q) g:=by
 simp only [Q3.bi,Finset.mem_filter,Finset.mem_univ,true_and]
 constructor
 . rintro ⟨gate,op,h⟩
   have pr:=fl K gate
   rcases h with h|h
   . have hp:(sides K g).1∈D.ak g:=by rw [pr];simp
     obtain ⟨q,on⟩:=(kY K hp op).mp h;exact ⟨q,op,_,hp,on⟩
   . have hp:(sides K g).2∈D.ak g:=by rw [pr];simp
     obtain ⟨q,on⟩:=(kY K hp op).mp h;exact ⟨q,op,_,hp,on⟩
 . rintro ⟨q,h⟩
   have gate:=mK h;obtain ⟨op,p,hp,on⟩:=h;have nz:=(kY K hp op).mpr ⟨q,on⟩
   refine ⟨gate,op,?_⟩
   rw [fl K gate] at hp;simp only [Finset.mem_insert,Finset.mem_singleton] at hp
   rcases hp with rfl|rfl
   . exact Or.inl nz
   . exact Or.inr nz
end X5.Producer
namespace X5.Producer
open Group4
open Fanout Finset CutCheck X5 Q3
variable {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S)
noncomputable def bB (g:Fin N) (o:Bool):Fin N :=
 let lr:=sides K g
 if g0 D g lr.1=o then lr.1 else lr.2
theorem fO {g:Fin N} (inp:g∉D.input) (o:Bool) :
 bB K g o∈D.ak g/\g0 D g (bB K g o)=o ∧
   bB K g (!o)≠bB K g o/\D.ak g = {bB K g o,bB K g (!o)} :=by
 classical
 let a:=(sides K g).1
 let b:=(sides K g).2
 have pars:D.ak g={a,b} := fl K inp
 have diff:a≠b:=by
   intro eq;have count:=D.cz g inp;simp [pars,eq] at count
 have wa:a∈D.ak g:=by rw [pars];simp
 have wb:b∈D.ak g:=by rw [pars];simp
 have color:=iK (D:=D) wa wb diff
 change (if g0 D g a=o then a else b)∈D.ak g/\_
 cases x : g0 D g a <;> cases o <;>
   simp [bB,←show (sides K g).1=a from rfl,←show (sides K g).2=b from rfl] at *
 all_goals simp_all [Finset.pair_comm]
 all_goals exact fun e=>diff e.symm
theorem nQ {g:Fin N} (inp:g∉D.input) (op:D.cg g=false) (v:K.Class) (o:Bool) :
 fY S K.ad.aj g.val v.val o=true ↔
 D.value {K.ad.aj v} (bB K g o)=true ∧
     D.value {K.ad.aj v} (bB K g (!o))=false:=by
 rw [fP];have ⟨pa,ca,ne,ak⟩:=fO K inp o;have ⟨pb,cb,_,_⟩:=fO K inp (!o)
 constructor
 . rintro ⟨p,h,code⟩
   have mem:=h.2.1;rw [ak,Finset.mem_insert,Finset.mem_singleton] at mem
   have eq : p=bB K g o := mem.resolve_right (by intro e;rw [e,cb] at code;cases o <;> contradiction)
   subst p;exact ⟨h.2.2.1,h.2.2.2 _ pb ne⟩
 . rintro ⟨yes,no⟩
   refine ⟨_,⟨op,pa,yes,?_⟩,ca⟩
   intro p mem diff;rw [ak,Finset.mem_insert,Finset.mem_singleton] at mem;exact (mem.resolve_left diff) ▸ no
def iP (a b:Bool):Nat:=(if a then 1 else 0)+(if b then 2 else 0)
noncomputable def label (g:Fin N×Bool) (v:K.Class):Nat :=
 iP (D.value {K.ad.aj v} (bB K g.1 g.2))
   (D.value {K.ad.aj v} (bB K g.1 (!g.2)))
theorem g9 (g:Fin N×Bool) (v:K.Class) :
 (label K g v).testBit 0=D.value {K.ad.aj v} (bB K g.1 g.2) ∧
   (label K g v).testBit 1=D.value {K.ad.aj v} (bB K g.1 (!g.2))/\label K g v < 4:=by
 unfold label
 cases D.value {K.ad.aj v} (bB K g.1 g.2) <;>
   cases D.value {K.ad.aj v} (bB K g.1 (!g.2)) <;> decide
theorem iY {g:Fin N} (inp:g∉D.input) (op:D.cg g=false) (v:K.Class) (o:Bool) :
 (fY S K.ad.aj g.val v.val o=true↔label K (g,o) v=1) ∧
   (fY S K.ad.aj g.val v.val (!o)=true↔label K (g,o) v=2):=by
 rw [nQ K inp op v o,nQ K inp op v (!o)];simp only [Bool.not_not,label]
 cases D.value {K.ad.aj v} (bB K g o) <;>
   cases D.value {K.ad.aj v} (bB K g (!o)) <;> decide
theorem m5 {g:Fin N×Bool} (inp:g.1∉D.input) (op:D.cg g.1=false) (v:K.Class) :
   label K g v≠0↔iC (D:=D) (K.ad.aj v) g.1:=by
 obtain ⟨pl,_,_,ps⟩:=fO K inp g.2;unfold iC label;simp only [op,true_and,ps,Finset.mem_insert,Finset.mem_singleton]
 constructor
 . intro h
   by_cases l : D.value {K.ad.aj v} (bB K g.1 g.2)=true
   . exact ⟨_,Or.inl rfl,l⟩
   . refine ⟨_,Or.inr rfl,?_⟩
     cases r : D.value {K.ad.aj v} (bB K g.1 (!g.2)) <;> simp_all [iP]
 . rintro ⟨p,eq,on⟩
   rcases eq with rfl|rfl <;> simp [iP,on]
theorem n1 {b:Nat} {v:K.Class} {g:Fin N} {p:Fin N}
 (par:p∈D.ak g) (op:D.cg g=false)
 (base:∀ a:K.Class,b.testBit a.val=true->D.value {K.ad.aj a} p=true)
 (yes:(iB (ao K.ag).length (fD K) b).testBit v.val=true) :
   D.value {K.ad.aj v} p=true:=by
 cases ha:fD K with
 | nil=>rw [ha] at yes;simp only [iB] at yes;exact base v yes
 | cons a0 as0=>
   rw [ha] at yes;simp only [iB] at yes;rw [← ha] at yes
   rcases Bool.or_eq_true_iff.mp (by simpa only [Nat.testBit_or] using yes) with own|prev
   . exact base v own
   . obtain ⟨j,arc,hitTarget⟩:=tM prev
     let w:K.Class:=⟨j,(iI K arc).2⟩
     have activation:=((hQ K (a:=v) (b:=w)).mp arc).2.2.2;exact ProducerEnd.ep activation par op (base w hitTarget)
theorem rU {g:Fin N} (inp:g∉D.input) (op:D.cg g=false)
 {u:Bool} {bound:S.bl<=6} {c:Cut} (h:X9 (gF K bound) c g.val u) (v:K.Class) :
   dh (nH (ao K.ag).length (fD K) c) v.val (label K (g,u) v)=true:=by
 let n:=(ao K.ag).length
 have p1 (w:K.Class) (p:c.posA.testBit w.val=true):label K (g,u) w=1 :=
   (iY K inp op w u).1.mp (h.left _ p)
 have p2 (w:K.Class) (p:c.posB.testBit w.val=true):label K (g,u) w=2 :=
   (iY K inp op w u).2.mp (h.right _ p)
 have left (p:(iB n (fD K) c.posA).testBit v.val=true) :
     (label K (g,u) v).testBit 0=true:=by
   rw [(g9 K (g,u) v).1];apply n1 K (fO K inp u).1 op _ p;intro w hw;rw [←(g9 K (g,u) w).1,p1 w hw];decide
 have right (p:(iB n (fD K) c.posB).testBit v.val=true) :
     (label K (g,u) v).testBit 1=true:=by
   rw [(g9 K (g,u) v).2.1];apply n1 K (fO K inp (!u)).1 op _ p;intro w hw;rw [←(g9 K (g,u) w).2.1,p2 w hw];decide
 have nl (p:c.negA.testBit v.val=true):label K (g,u) v≠1:=by
   intro eq;have y:=(iY K inp op v u).1.mpr eq;exact Bool.false_ne_true ((h.ed _ p).symm.trans y)
 have nr (p:c.negB.testBit v.val=true):label K (g,u) v≠2:=by
   intro eq;exact Bool.false_ne_true ((h.dt _ p).symm.trans ((iY K inp op v u).2.mpr eq))
 simp only [dh,nH,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq];simp only [n] at left right
 grind
end X5.Producer
namespace X5.Producer
open Group4
open Fanout Finset CutCheck X5 Q3 Q1
variable {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S)
noncomputable def fL (rs:List (Fin N×Bool)):List (List Nat) :=
 List.ofFn (fun v:K.Class=>rs.map fun g=>label K g v)
theorem k9 (rs:List (Fin N×Bool)) (v:K.Class) :
  (fL K rs).getD v.val []=rs.map (fun g=>label K g v):=by rw [List.getD_eq_getElem _ _ (by simp [fL])];simp [fL]
theorem j2 (rs:List (Fin N×Bool)) (v:K.Class) (j:Fin rs.length) :
  ((fL K rs).getD v.val []).getD j.val 0=label K rs[j.val] v:=by rw [k9,List.getD_eq_getElem _ _ (by simp)];simp
theorem jI (rs:List (Fin N×Bool)):((fL K rs).head?.getD []).length=rs.length:=by
 have pos:=(K.bk 0).isLt
 have n0 : 0 < (ao K.ag).length:=by omega
 have e:=k9 K rs ⟨0,n0⟩
 simpa [List.getD_eq_getElem?_getD,List.head?_eq_getElem?] using congrArg List.length e
theorem oG (rs:List (Fin N×Bool))
 (valid:∀ g∈rs,g.1∈bi K) :
   (X5.Producer.da K.ag (fL K rs)).Perm (rs.map (fun g=>gf K g.1)):=by
 let cols:=fL K rs
 have same (j:Fin rs.length) :
     (let (a,b):=gU cols j.val;g2 (fT K.ag a,fT K.ag b)) =
     gf K rs[j.val].1:=by
   let g:=rs[j.val].1
   let o:=rs[j.val].2
   have isProd:=valid rs[j.val] (List.getElem_mem j.isLt);obtain ⟨inp,op,_⟩:=(Finset.mem_filter.mp isProd).2
   let dl:=(gU cols j.val).1
   let dr:=(gU cols j.val).2
   have sz:cols.length=(ao K.ag).length:=by simp [cols,fL]
   have lc:raw K (bB K g o)=fT K.ag dl:=by
     apply pA K (fO K inp o).1 op;intro v;apply Bool.eq_iff_iff.mpr;change (gQ cols.length _).testBit v.val=true↔_;rw [cd,sz,j2];simp [v.isLt,(g9 K rs[j.val] v).1,o]
   have rc:raw K (bB K g (!o))=fT K.ag dr:=by
     apply pA K (fO K inp (!o)).1 op;intro v;apply Bool.eq_iff_iff.mpr;change (gQ cols.length _).testBit v.val=true↔_;rw [cd,sz,j2];simp [v.isLt,(g9 K rs[j.val] v).2.1,o]
   change g2 (fT K.ag dl,fT K.ag dr)=gf K g;rw [←lc,←rc];have ord:=pJ K g
   by_cases h : g0 D g (sides K g).1=o
   . have ne : g0 D g (sides K g).1 ≠ !o :=by rw [h];cases o <;> decide
     simp [g2,gf,bB,h,min_eq_left ord,max_eq_right ord]
   . have yes:g0 D g (sides K g).1=!o:=by
       have gen (x y : Bool) : x ≠ y -> x = !y :=by cases x <;> cases y <;> decide
       exact gen _ _ h
     simp [g2,gf,bB,yes,min_eq_right ord,max_eq_left ord]
 unfold X5.Producer.da;rw [jI];apply (mF _).trans;apply List.Perm.of_eq;apply List.ext_getElem
 . simp
 . intro j hj hj'
   have inR:j<rs.length:=by simpa using hj'
   simpa [List.getElem_map,cols] using same ⟨j,inR⟩
end X5.Producer
namespace X5.Producer
open Group4
open Fanout CutCheck X5 Q3 ProducerEnd
theorem pZ (a b c d:Bool) (ac:a=true->c=true) (bd:b=true->d=true) :
  iP a b&&&iP c d=iP a b:=by
 revert a b c d
 decide +kernel
variable {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S)
theorem oV (rs:List (Fin N×Bool)) (valid:∀ g∈rs,g.1∈bi K) :
   iQ (fD K) (fL K rs)=true:=by
 apply List.all_eq_true.mpr;rintro ⟨i,j⟩ arc
 let a:K.Class:=⟨i,(iI K arc).1⟩
 let b:K.Class:=⟨j,(iI K arc).2⟩
 have act:=((hQ K (a:=a) (b:=b)).mp arc).2.2.2;change (((fL K rs).getD b.val []).zip ((fL K rs).getD a.val [])).all _=true;rw [k9,k9]
 induction rs with
 | nil=>simp
 | cons gate iA ih =>
   have mem:=valid gate (by simp);obtain ⟨inp,op,_⟩:=(Finset.mem_filter.mp mem).2;have one:=ep act (fO K inp gate.2).1 op;have two:=ep act (fO K inp (!gate.2)).1 op;have step:label K gate b&&&label K gate a=label K gate b:=pZ _ _ _ _ one two
   have rest:=ih (fun g hg=>valid g (by simp [hg]))
   simp [step,rest]
theorem mM (rs:List (Fin N×Bool)) (valid:∀ g∈rs,g.1∈bi K) :
   iU rs.length (fL K rs)=true:=by
 apply List.all_eq_true.mpr;intro j hj;have hj':=List.mem_range.mp hj
 let gate:=rs[j]'hj'
 have mem:gate.1∈bi K:=valid gate (List.getElem_mem hj');obtain ⟨q,hq⟩:=(gD K gate.1).mp mem;have inp:=mK hq;obtain ⟨_,p,par,yes⟩:=hq;have pair:=(fO K inp gate.2).2.2.2;rw [pair,Finset.mem_insert,Finset.mem_singleton] at par
 let col:=rs.map fun g=>label K g q
 have isin:col∈fL K rs:=List.mem_ofFn.mpr ⟨q,rfl⟩;apply List.any_eq_true.mpr
 refine ⟨col,isin,?_⟩
 have elem:col.getD j 0=label K gate q:=by
   rw [List.getD_eq_getElem _ _ (by simpa [col] using hj')];simp [col,gate]
 rw [elem];apply bne_iff_ne.mpr;intro zero
 rcases par with left|right
 . rw [left] at yes
   have e:=(g9 K gate q).1;rw [yes,zero] at e
   contradiction
 . rw [right] at yes
   have e:=(g9 K gate q).2.1;rw [yes,zero] at e
   contradiction
end X5.Producer
namespace X5.Producer
open Group4
open Fanout Finset CutCheck X5 Q3
variable {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S)
theorem n8 {A:Type} (f:A->Nat) (xs:List A):used (xs.map f)=(xs.filter (fun a=>f a != 0)).length:=by
 induction xs with
 | nil=>rfl
 | cons a xs ih =>
   by_cases zero : f a=0 <;> simp [used,zero,ih,Nat.add_comm]
theorem n9 (xs ys:List Nat):used (xs++ys)=used xs+used ys:=by
 induction xs with
 | nil=>simp [used]
 | cons a xs ih=>simp [used,ih,Nat.add_assoc]
theorem pD (bound:S.bl<=6) (rs:List (Fin N×Bool))
 (nd:(rs.map Prod.fst).Nodup) (prods:∀ g∈rs,g.1∈bi K) (v:K.Class) :
  used (rs.map (fun g=>label K g v))<=fN (ao K.ag).length K.ad.al (fD K) v.val:=by
 classical
 let ls:=(rs.filter (fun g=>label K g v != 0)).map Prod.fst
 have unique:ls.Nodup:=nd.sublist (List.filter_sublist.map Prod.fst)
 have good (g:Fin N) (mem:g∈ls.toFinset):iC (D:=D) (K.ad.aj v) g:=by
  obtain ⟨p,hit,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp mem:g∈ls);obtain ⟨mr,on⟩:=List.mem_filter.mp hit;obtain ⟨ni,op,_⟩:=(Finset.mem_filter.mp (prods p mr)).2;exact (m5 K ni op v).mp (bne_iff_ne.mp on)
 have h:=nB K bound v ls.toFinset good;rw [List.toFinset_card_of_nodup unique] at h;simpa [n8,ls] using h
def iX (c:Q7) (v:Nat):Bool:=(c.posL|||c.posR).testBit v
theorem iz (v:Nat) {ts:List Q7} {xs:List Nat}
 (ok:List.Forall₂ (fun t x=>dh t v x=true) ts xs) :
   et ts v<=used xs:=by
 induction ok with
 | nil=>simp [et,used]
 | @cons a x as xs hit rest ih =>
   have claim:iX a v=true->x≠0:=by
     intro att zero;subst x;simp [dh] at hit;simp [iX,Nat.testBit_or,hit] at att
   change (a::as).countP (fun c=>iX c v)<=_
   simp only [List.countP_cons,used]
   change as.countP (fun c=>iX c v)<=_ at ih
   by_cases empty : x=0
   . have no:iX a v=false:=Bool.eq_false_iff.mpr (fun h=>claim h empty)
     simp [no,empty,ih]
   . cases w : iX a v <;> simp [empty] <;> omega
theorem rY (rs:List (Fin N×Bool)) (prods:∀ g∈rs,g.1∈bi K) :
   rs.length<=((List.ofFn fun v:K.Class=>used (rs.map (fun g=>label K g v))):List Nat).sum:=by
 induction rs with
 | nil=>simp [used]
 | cons g rs ih =>
   have pg:=prods g List.mem_cons_self;obtain ⟨v,hit⟩:=(gD K _).mp pg;obtain ⟨ni,op,_⟩:=(Finset.mem_filter.mp pg).2;have nonzero:=(m5 K ni op v).mpr hit
   have old:=ih (fun x h=>prods x (List.mem_cons_of_mem _ h))
   simp only [List.length_cons,List.map_cons,used,List.sum_ofFn] at old ⊢;rw [Finset.sum_add_distrib]
   have cost:(1 : Nat) <= ∑ i:K.Class,if label K g i==0 then 0 else 1:=by
     exact le_trans (by simp [nonzero]:1<=(if label K g v==0 then 0 else 1))
       (Finset.single_le_sum (f:=fun i=>if label K g i==0 then 0 else 1) (fun _ _=>Nat.zero_le _) (mem_univ v))
   simpa [Nat.add_comm] using Nat.add_le_add cost old
end X5.Producer
namespace X5.Producer
open Group4
open Fanout Finset CutCheck X5 Q3
variable {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S)
structure X8 (cuts:List Cut) where
 first:List (Fin N×Bool)
 more:List (Fin N×Bool)
 nodups:((first++more).map Prod.fst).Nodup
 im:((first++more).map Prod.fst).Perm (ce K)
 bi:∀ g∈first++more,g.1∈Q3.bi K
 painted:∀ v:K.Class,
   List.Forall₂ (fun c g=>dh (nH (ao K.ag).length (fD K) c) v.val (label K g v)=true) cuts first
theorem sP {cap:S.bl<=6} {cuts:List Cut} (ids:j4 (gF K cap) cuts)
   (inScope:∀ c∈cuts,∃ v:K.Class,touches v.val c=true):Nonempty (X8 K cuts):=by
 classical
 obtain ⟨code,separate,paint⟩:=ids
 have inGate (c:Cut) (mc:c∈cuts) :
     ∃ g:Fin N,g.val=(code c).1/\g∈bi K:=by
   obtain ⟨v,took⟩:=inScope c mc;have pa:=(paint c mc).2
   have ar:∃ o,fY S K.ad.aj (code c).1 v.val o=true:=by
     rcases Bool.or_eq_true_iff.mp (by simpa only [touches,Nat.testBit_or] using took) with l|r
     . exact ⟨_,pa.left _ l⟩
     . exact ⟨_,pa.right _ r⟩
   obtain ⟨o,h⟩:=ar
   let g:Fin N:=⟨(code c).1,(hN S K.ad.aj h).1⟩
   obtain ⟨p,side,_⟩:=(fP S K.ad.aj g v o).mp h;exact ⟨g,rfl,(gD K _).mpr ⟨v,side.1,p,side.2.1,side.2.2.1⟩⟩
 let tag (c:Cut):Fin N×Bool :=
   (if h:c∈cuts then (inGate c h).choose else K.wire 0,(code c).2)
 have ident (c:Cut) (h:c∈cuts):(tag c).1.val=(code c).1/\(tag c).1∈bi K:=by
   simpa [tag,h] using (inGate c h).choose_spec
 let front:=cuts.map tag
 let gs:=front.map Prod.fst
 have distinct:gs.Nodup:=by
   apply List.Nodup.of_map Fin.val
   rw [show gs.map Fin.val=cuts.map (fun c=>(code c).1) by
     simp only [gs,front,List.map_map];exact List.map_congr_left fun c h=>(ident c h).1]
   exact separate
 have present {g:Fin N} (mem:g∈gs):g∈bi K:=by
   obtain ⟨p,hit,rfl⟩:=List.mem_map.mp mem;obtain ⟨c,mc,rfl⟩:=List.mem_map.mp hit;exact (ident c mc).2
 let extras:=((bi K) \ gs.toFinset).sort (· <= ·)
 let longer:=extras.map (fun g=>(g,false))
 have allgs:(front++longer).map Prod.fst=gs++extras:=by simp [gs,longer,Function.comp_def]
 have newMem (g:Fin N):g∈extras↔g∈bi K/\g∉gs:=by simp [extras]
 have nd:(gs++extras).Nodup:=by
   apply List.nodup_append.mpr
   exact ⟨distinct,Finset.sort_nodup _ _,fun x hx y hy eq=>((newMem _).mp hy).2 (eq ▸ hx)⟩
 have same:(gs++extras).Perm (ce K):=by
   apply (List.perm_ext_iff_of_nodup nd (Finset.sort_nodup _ _)).mpr;intro x;simp only [List.mem_append,Finset.mem_sort,newMem]
   tauto
 refine ⟨⟨front,longer,allgs ▸ nd,allgs ▸ same,?_,?_⟩⟩
 . intro g m
   have hit:=(same.mem_iff).mp (show g.1∈gs++extras by rw [←allgs];exact List.mem_map.mpr ⟨_,m,rfl⟩)
   simpa [ce] using hit
 . intro v
   apply List.forall₂_iff_get.mpr
   refine ⟨by simp [front],?_⟩
   intro i hi hr
   let c:=cuts[i]
   have cm:c∈cuts:=List.getElem_mem hi;have p:=(paint c cm).2;have real:=ident c cm;obtain ⟨gate,op,_⟩:=(mem_filter.mp real.2).2;have p':X9 (gF K cap) c (tag c).1.val (tag c).2:=real.1 ▸ p;simpa [front,c] using rU K gate op p' v
end X5.Producer
namespace X5.Producer
open Group4
open Fanout Finset CutCheck X5 Q3
variable {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S)
theorem pO {a b:Nat} (h:∀ i,a.testBit i=true->b.testBit i=true->False) :
   a&&&b=0:=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_and,Nat.zero_testBit]
 cases l : a.testBit i <;> cases r : b.testBit i <;> first | rfl | exact (h _ l r).elim
theorem sY {qs:List Cut} (bound:S.bl<=6) (r:X8 K qs) (v:K.Class) :
 et (qs.map (nH (ao K.ag).length (fD K))) v.val ≤
     fN (ao K.ag).length K.ad.al (fD K) v.val:=by
 have allowed:=r.painted v
 have hp:=iz v.val (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr allowed) :
   List.Forall₂ (fun t x=>dh t v.val x=true) (qs.map (nH _ _)) (r.first.map fun g=>label K g v))
 have cap:=pD K bound _ r.nodups r.bi v;rw [List.map_append,n9] at cap;omega
theorem oM {cap:S.bl<=6} {qs:List Cut} (ids:j4 (gF K cap) qs) :
 ((qs.map (nH (ao K.ag).length (fD K))).any (fun t =>
     t.posL&&&t.pureR != 0||t.posR&&&t.pureL != 0))=false:=by
 classical
 obtain ⟨code,_,paint⟩:=ids;apply Bool.eq_false_iff.mpr;intro bad;obtain ⟨t,mem,wrong⟩:=List.any_eq_true.mp bad;obtain ⟨c,hc,rfl⟩:=List.mem_map.mp mem;have h:=(paint c hc).2
 let n:=(ao K.ag).length
 have no (pos pure:Nat) (o:Bool) (co:Bool)
     (base:∀ i,pos.testBit i=true->fY S K.ad.aj (code c).1 i o=true)
     (single:∀ i,pure.testBit i=true->fY S K.ad.aj (code c).1 i co=true)
     (opposite:co=!o):iB n (fD K) pos&&&pure=0:=by
   apply pO;intro i inheritedI own;have real:=single i own;obtain ⟨gi,vi⟩:=hN S K.ad.aj real
   let g:Fin N:=⟨(code c).1,gi⟩
   let v:K.Class:=⟨i,vi⟩
   obtain ⟨q,pureSide,_⟩:=(fP S K.ad.aj g v co).mp real;have ni:=mK (D:=D) (x:=K.ad.aj v) ⟨pureSide.1,q,pureSide.2.1,pureSide.2.2.1⟩;have conj:=(nQ K ni pureSide.1 v co).mp real
   have refute:D.value {K.ad.aj v} (bB K g o)=false:=by
     simpa [opposite] using conj.2
   have yep:D.value {K.ad.aj v} (bB K g o)=true:=by
     apply n1 K (fO K ni o).1 pureSide.1 _ inheritedI;intro a hit;exact ((nQ K ni pureSide.1 a o).mp (base a.val hit)).1
   exact Bool.false_ne_true (refute.symm.trans yep)
 have l:=no c.posA c.posB _ _ h.left h.right rfl;have r:=no c.posB c.posA _ _ h.right h.left (by simp);simp [nH,n,l,r] at wrong
theorem nJ {qs:List Cut} (bound:S.bl<=6) (r:X8 K qs) :
 (((List.range (ao K.ag).length).map (fun v=>(v,fN (ao K.ag).length K.ad.al (fD K) v))).any
     (fun (v,c)=>et (qs.map (nH (ao K.ag).length (fD K))) v > c))=false:=by
 apply Bool.eq_false_iff.mpr;intro wrong;obtain ⟨_,inR,greater⟩:=List.any_eq_true.mp wrong;obtain ⟨v,mem,rfl⟩:=List.mem_map.mp inR;exact Nat.not_lt_of_ge (sY K bound r ⟨v,List.mem_range.mp mem⟩) (of_decide_eq_true greater)
end X5.Producer
namespace X5.Producer
open Group4
open Fanout Finset CutCheck X5 Q3
variable {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S) {qs:List Cut}
noncomputable def j6 {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S) :=
 (List.range (ao K.ag).length).map (fun v=>(v,fN (ao K.ag).length K.ad.al (fD K) v))
noncomputable def gW {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S) (qs:List Cut) :=
 qs.map (nH (ao K.ag).length (fD K))
def clear {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S) (qs:List Cut) :=
 ((gW K qs).any (fun t=>t.posL&&&t.pureR != 0||t.posR&&&t.pureL != 0) ||
  (j6 K).any (fun (v,c)=>et (gW K qs) v > c))=false
theorem pB (R:X8 K qs) (v:K.Class) :
 List.Forall₂ (fun t x=>x < 4/\dh t v.val x=true)
     (gW K qs) (R.first.map (fun g=>label K g v)):=by
 have p:=R.painted v;apply List.forall₂_iff_get.mpr
 refine ⟨by simpa [gW] using p.length_eq,?_⟩
 intro i a b
 have iq:i < qs.length:=by simpa [gW] using a
 have ir:i < R.first.length:=by simpa using b
 have good:=p.get iq ir;simpa [gW] using And.intro (g9 K R.first[i] v).2.2 good
theorem sJ (v:K.Class) (xs:List (Fin N×Bool)) :
 List.Forall₂ (fun t x=>x < 4/\dh t v.val x=true)
     (List.replicate xs.length Q7.empty) (xs.map (fun g=>label K g v)):=by
 induction xs with
 | nil=>exact .nil
 | cons g xs ih =>
   simp only [List.length_cons,List.replicate_succ,List.map_cons];apply List.Forall₂.cons _ ih;exact ⟨(g9 K g v).2.2,by simp [dh,Q7.empty]⟩
theorem mU (R:X8 K qs) (bound:S.bl<=6) :
 fL K (R.first++R.more)∈lM (j6 K) (fD K) (gW K qs)
     (((j6 K).map (fun (v,c)=>c - et (gW K qs) v)).sum):=by
 let rs:=R.first++R.more
 have lengths:qs.length=R.first.length:=(R.painted (K.bk 0)).length_eq;have cap (v:K.Class):=pD K bound rs R.nodups R.bi v
 have fee (v:K.Class):et (gW K qs) v.val<=used (R.first.map (fun g=>label K g v)) :=
   iz v.val ((pB K R v).imp fun _ _ ⟨_,h⟩=>h)
 have spare (v:K.Class):used (R.more.map (fun g=>label K g v)) ≤
     fN (ao K.ag).length K.ad.al (fD K) v.val - et (gW K qs) v.val:=by
   have total:=cap v;rw [show rs=R.first++R.more from rfl,List.map_append,n9] at total;have owed:=fee v;omega
 have slack_eq:((j6 K).map (fun (v,c)=>c - et (gW K qs) v)) =
     List.ofFn (fun v:K.Class=>fN (ao K.ag).length K.ad.al (fD K) v.val - et (gW K qs) v.val):=by
   apply List.ext_getElem <;> simp [j6]
 have extra:=rY K R.more (fun g hg=>R.bi g (by simp [hg]))
 apply nM (extra:=R.more.length)
 . rw [slack_eq,List.sum_ofFn]
   rw [List.sum_ofFn] at extra
   exact extra.trans (Finset.sum_le_sum (fun i _=>spare i))
 . apply List.forall₂_iff_get.mpr
   refine ⟨by simp [fL,j6],?_⟩
   intro i h₁ h₂
   have hi:i < (ao K.ag).length:=by simpa [j6] using h₁
   let v:K.Class:=⟨i,hi⟩
   have f:=List.rel_append (pB K R v) (sJ K v R.more)
   have cf:=nN f (k:=fN (ao K.ag).length K.ad.al (fD K) v.val)
     (by simpa [rs] using cap v)
   simpa [j6,fL,rs,v] using cf
 . exact oV K rs R.bi
 . simpa [gW,lengths,rs] using mM K rs R.bi
open OrderedCircuit
theorem oU (R:X8 K qs) (v:K.Class) :
 iE ((fL K (R.first++R.more)).getD v.val []) ≤
     (fU D.ak (S.ar (K.ad.aj v))).card:=by
 classical
 let rs:=R.first++R.more
 let keep (p:Fin N×Bool):=label K p v==1||label K p v==2
 let ls:=(rs.filter keep).map Prod.fst
 have unique:ls.Nodup:=R.nodups.sublist (List.filter_sublist.map Prod.fst)
 have incl:ls.toFinset⊆fU D.ak (S.ar (K.ad.aj v)):=by
   intro g hg;obtain ⟨p,hp,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hg:g∈ls);obtain ⟨pr,yes⟩:=List.mem_filter.mp hp;obtain ⟨ni,op,_⟩:=(mem_filter.mp (R.bi p pr)).2;have lab:=iY K ni op v p.2
   have side:∃ o,fY S K.ad.aj p.1.val v.val o=true:=by
     rcases Bool.or_eq_true_iff.mp yes with one|two
     . exact ⟨p.2,lab.1.mpr (beq_iff_eq.mp one)⟩
     . exact ⟨!p.2,lab.2.mpr (beq_iff_eq.mp two)⟩
   obtain ⟨o,ho⟩:=side;obtain ⟨a,pa,_⟩:=(fP S K.ad.aj p.1 v o).mp ho;exact S.lk pa
 have bound:=card_le_card incl;rw [List.toFinset_card_of_nodup unique] at bound;rw [k9,iE,List.countP_map,List.countP_eq_length_filter];simpa only [ls,rs,keep,Function.comp_def,List.length_map] using bound
theorem lK (v:K.Class) (ba:gT K v) :
 (S.ar (K.ad.aj v) ∩ iO K).card ≤
     1+(fD K).countP (fun vw=>vw.1==v.val):=by
 classical
 let W:=(jW K).filter (jD K v)
 have same:S.ar (K.ad.aj v) ∩ iO K=W.image (D.ap ∘ K.ad.aj):=by
   ext w
   constructor
   . intro m
     obtain ⟨i,mi,rfl⟩:=mem_image.mp (mem_inter.mp m).2;exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mi,S.bf.mp (mem_inter.mp m).1⟩,rfl⟩
   . intro m
     obtain ⟨i,hi,rfl⟩:=mem_image.mp m;obtain ⟨f,on⟩:=mem_filter.mp hi;exact mem_inter.mpr ⟨S.bf.mpr on,mem_image.mpr ⟨i,f,rfl⟩⟩
 let ls:=(fD K).filter fun vw=>vw.1==v.val
 have sub:(W.erase v).image (fun b=>(v.val,b.val))⊆ls.toFinset:=by
   intro p h;obtain ⟨b,hb,rfl⟩:=mem_image.mp h;obtain ⟨ne,inW⟩:=mem_erase.mp hb;obtain ⟨br,act⟩:=mem_filter.mp inW;have edge:=(hQ K (a:=v) (b:=b)).mpr ⟨ne.symm,ba,(mem_filter.mp br).2,act⟩;exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨edge,by simp⟩)
 have inj:Function.Injective (fun b:K.Class=>(v.val,b.val)):=fun _ _ e=>Fin.ext (congrArg Prod.snd e)
 have le:=(card_le_card sub).trans ls.toFinset_card_le;rw [card_image_of_injective _ inj] at le
 have compare:W.card<=(W.erase v).card+1:=by
   by_cases h : v ∈ W <;> simp [h,Finset.card_erase_of_mem];omega
 rw [same,card_image_of_injective _ K.ad.bt,List.countP_eq_length_filter];change W.card<=1+ls.length;omega
theorem m8 (R:X8 K qs) (cap:S.bl<=6) (v:K.Class)
 (crit:lF (ao K.ag).length K.ad.al (fD K) (fL K (R.first++R.more)) v.val=true) :
 S.dq (K.ad.aj v) ∧
 ∑ w∈S.ar (K.ad.aj v),(D.be w - 1 - (if w∈iO K then 1 else 0)) =
     (iO K).card+spare (ao K.ag).length K.ad.al - (iO K).card:=by
 classical
 obtain ⟨fork,enough⟩:=Bool.and_eq_true_iff.mp crit
 have off:K.ad.al.testBit v.val=false:=by simpa using fork
 have bound:=(of_decide_eq_true enough).trans (oU K R v);have ac:=lK K v ((hW K).mp off);simp only [fN,off,Bool.false_eq_true,ite_false] at bound
 have sat:=S.nu (iO K) (S.ar (K.ad.aj v) ∩ iO K)
   (cap.trans (jS K cap)) (fun _ h=>lJ K h) (K.ad.au v)
   (Finset.Subset.rfl) (by omega)
 exact ⟨sat.1,sat.2.2⟩
theorem lA (R:X8 K qs) {vs:List Nat} (scope:∀ v∈vs,v < (ao K.ag).length)
 {g p:Fin N} (nonempty:vs≠[])
 (paint:∀ (v:K.Class),v.val∈vs->S.OnSide g (K.ad.aj v) p) :
 ∃ i:Fin (R.first++R.more).length,((R.first++R.more)[i.val]).1=g ∧
     hY vs (fL K (R.first++R.more)) i.val=true:=by
 classical
 let rs:=R.first++R.more
 obtain ⟨v,hv⟩:=List.exists_mem_of_ne_nil vs nonempty
 let a:K.Class:=⟨v,scope v hv⟩
 have side:=paint a hv;have prod:=(gD K g).mpr ⟨a,side.1,p,side.2.1,side.2.2.1⟩;have mem:g∈rs.map Prod.fst:=R.im.mem_iff.mpr (by simpa [ce] using prod);obtain ⟨w,hw,eq⟩:=List.mem_map.mp mem;obtain ⟨i,hi⟩:=List.mem_iff_get.mp hw;change rs[i.val]=w at hi
 refine ⟨i,(congrArg Prod.fst hi).trans eq,?_⟩
 obtain ⟨ni,op,_⟩:=(mem_filter.mp prod).2
 let color:=g0 D g p
 have pure (v:K.Class) (mem:v.val∈vs):fY S K.ad.aj g.val v.val color=true :=
   (fP S K.ad.aj g v color).mpr ⟨p,paint v mem,rfl⟩
 have test (v:Nat) (hv:v∈vs):((fL K rs).getD v []).getD i.val 0 =
     (if color=w.2 then 1 else 2):=by
   let x:K.Class:=⟨v,scope v hv⟩
   change ((fL K rs).getD x.val []).getD i.val 0=_;rw [j2,hi];have eqw:(g,w.2)=w:=Prod.ext eq.symm rfl;rw [←eqw];have pl:=iY K ni op x w.2;have pos:=pure x hv
   by_cases c : color = w.2
   . simp [c,pl.1.mp (c ▸ pos)]
   . have co:color=!w.2:=(show ∀ a b:Bool,a≠b->a=!b by decide) color w.2 c
     simpa only [ite_eq_right c] using pl.2.mp (co ▸ pos)
 unfold hY;apply List.any_eq_true.mpr
 refine ⟨if color=w.2 then 1 else 2,by split <;> simp,?_⟩
 exact List.all_eq_true.mpr (fun x hx=>beq_iff_eq.mpr (test x hx))
theorem mG (R:X8 K qs) (cap:S.bl<=6) :
 iH (ao K.ag).length K.ad.al (fD K)
     (fL K (R.first++R.more))=true:=by
 classical
 let n:=(ao K.ag).length
 let u:=K.ad.al
 let rs:=R.first++R.more
 let cols:=fL K rs
 apply List.all_eq_true.mpr;intro s hs
 let vs:=gS n u (fD K) cols s
 apply Bool.or_eq_true_iff.mpr
 by_cases empty : vs = []
 . left;change vs.isEmpty=true;simp [empty]
 right
 change decide (∃ i:Fin (cols.head?.getD []).length,∃ j:Fin (cols.head?.getD []).length,i≠j/\hY vs cols i.val=true/\hY vs cols j.val=true)=true;apply decide_eq_true
 have detail (v:Nat) (h:v∈vs):v < n/\lF n u (fD K) cols v=true ∧
     fS n u (fD K) v s=true:=by
   obtain ⟨vr,p⟩:=List.mem_filter.mp h;exact ⟨List.mem_range.mp vr,Bool.and_eq_true_iff.mp p⟩
 let indices:Finset K.Class:=univ.filter (fun a=>a.val∈vs)
 let X:=indices.image K.ad.aj
 have inX (a:K.Class) (h:a.val∈vs):K.ad.aj a∈X :=
   mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)
 obtain ⟨v0,vh⟩:=List.exists_mem_of_ne_nil vs empty
 let a0 : K.Class:=⟨v0,(detail v0 vh).1⟩
 have nonempty:X.Nonempty:=⟨_,inX a0 vh⟩
 have input:∀ x∈X,x∈D.input:=by
   intro x h;obtain ⟨a,_,rfl⟩:=mem_image.mp h;exact K.ad.au a
 have info (a:K.Class) (h:a∈indices) :=
   m8 K R cap a (detail _ (mem_filter.mp h).2).2.1
 have origin:∃ p,2 ≤ D.be p/\∀ x∈X,p∈S.ar x/\S.dq x:=by
   by_cases extra : s = n
   . have sp:0 < spare n u:=by
       simpa [fS,extra] using (detail _ vh).2.2
     apply S.ku (iO K) X (cap:=(iO K).card+spare n u) (by omega)
       (cap.trans (jS K cap)) (fun _ h=>lJ K h) nonempty
     intro x hx;obtain ⟨a,ha,rfl⟩:=mem_image.mp hx;exact info a ha
   . have sb:s < n:=by have:=List.mem_range.mp hs;change s < n+1 at this;omega
     let j:K.Class:=⟨s,sb⟩
     have supported (a:K.Class) (h:a.val∈vs) :
         gT K j/\jD K a j:=by
       have src:=(detail _ h).2.2;simp only [fS,beq_iff_eq,extra,ite_false,Bool.or_eq_true,List.contains_iff_mem] at src
       rcases src with same|arc
       . have e:j=a:=Fin.ext same
         subst a;have ua:=Bool.and_eq_true_iff.mp (detail _ h).2.1;exact ⟨(hW K).mp (by simpa using ua.1),S.kz (K.ad.au j)⟩
       . have b:=(hQ K (a:=a) (b:=j)).mp arc
         exact ⟨b.2.2.1,b.2.2.2⟩
     refine ⟨D.ap (K.ad.aj j),(supported a0 vh).1,?_⟩
     intro x hx;obtain ⟨a,ha,rfl⟩:=mem_image.mp hx;exact ⟨S.bf.mpr (supported a (mem_filter.mp ha).2).2,(info a ha).1⟩
 obtain ⟨p,big,each⟩:=origin;obtain ⟨g,h,diff,⟨pg,onG⟩,⟨ph,onH⟩⟩:=S.li X p nonempty input big each
 obtain ⟨i,gi,ci⟩:=lA K R (vs:=vs) (fun v hv=>(detail v hv).1) empty
   (fun a ha=>onG _ (inX a ha))
 obtain ⟨j,hj,cj⟩:=lA K R (vs:=vs) (fun v hv=>(detail v hv).1) empty
   (fun a ha=>onH _ (inX a ha))
 have height:=jI K rs
 let ii:Fin (cols.head?.getD []).length:=⟨i.val,height.symm ▸ i.isLt⟩
 let jj:Fin (cols.head?.getD []).length:=⟨j.val,height.symm ▸ j.isLt⟩
 refine ⟨ii,jj,?_,ci,cj⟩
 intro eq;have ij:i=j:=Fin.ext (show ii.val=jj.val from congrArg Fin.val eq);exact diff (gi.symm.trans (ij ▸ hj))
def gB {N:Nat} (D:OrderedCircuit N) (T:Finset (Fin N)) (w:Fin N):Nat :=
 D.be w - 1 - (if w∈T then 1 else 0)
theorem kW {N:Nat} {D:OrderedCircuit N} (A T:Finset (Fin N)) (hT:∀ w∈T,2 ≤ D.be w) :
   (∑ w∈A,(D.be w - 1))=(A ∩ T).card + ∑ w∈A,gB D T w:=by
 have split (w:Fin N):(D.be w - 1) =
     (if w∈T then 1 else 0)+gB D T w:=by
   by_cases hit : w ∈ T
   . have pos:=hT w hit
     simp only [gB,hit,ite_true];omega
   . simp [gB,hit]
 simp_rw [split]
 rw [sum_add_distrib];simp
theorem oL {N:Nat} {D:OrderedCircuit N} (A:Finset (Fin N)) (used:∀ w∈A,1 ≤ D.be w) :
 (∑ g:Fin N,(D.ak g ∩ A).card) =
     (∑ w∈A,(D.be w - 1))+A.card:=by
 rw [<- jA D.ak A];change (∑ w∈A,D.be w)=_;rw [card_eq_sum_ones A,← sum_add_distrib]
 exact sum_congr rfl fun w hw=>(Nat.sub_add_cancel (used w hw)).symm
theorem rF {N:Nat} {D:OrderedCircuit N} (S:D.X4) {x:Fin N} (hx:x∈D.input)
 (J:Finset (Fin N)) (joins:∀ w∈J,w∈(S.ar x).erase x ∧
 2<=(D.ak w ∩ S.ar x).card) :
   (fU D.ak (S.ar x)).card+J.card<=1+S.dz x:=by
 classical
 let A:=S.ar x
 let L:=fU D.ak A
 have memL (v:Fin N):v∈L↔v∉A/\∃ q∈A,q∈D.ak v:=by simp [L,fU]
 have root:x∈A:=by simp [A,OrderedCircuit.X4.ar,D.bq _ _ hx]
 have tally:=sum_le_sum (s:=(univ:Finset (Fin N)))
   (f:=fun v=>(if v∈A.erase x then 1 else 0)+(if v∈J then 1 else 0) +
       (if v∈L then 1 else 0)) (g:=fun v=>(D.ak v ∩ A).card) (by
     intro v _
     by_cases hv : v ∈ A.erase x
     . have va:=mem_of_mem_erase hv
       have notL:v∉L:=fun h=>((memL v).mp h).1 va
       by_cases j : v ∈ J
       . simpa [hv,j,notL] using (joins v j).2
       . have pos:=Finset.card_pos.mpr (S.fj hx v va (ne_of_mem_erase hv))
         simpa [hv,j,notL] using pos
     . have nj:v∉J:=fun j=>hv (joins v j).1
       by_cases lv : v ∈ L
       . obtain ⟨a,ha,hp⟩:=((memL v).mp lv).2
         have pos:0 < (D.ak v ∩ A).card:=card_pos.mpr ⟨a,mem_inter.mpr ⟨hp,ha⟩⟩;simpa [hv,nj,lv] using pos
       . simp [hv,nj,lv])
 simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id,card_erase_of_mem root] at tally;rw [<- jA D.ak A] at tally;change _ <= ∑ w∈A,D.be w at tally
 have total:(∑ w∈A,D.be w)<=A.card+S.dz x:=by
   have le:(∑ w∈A,D.be w) <= ∑ w∈A,(1+(D.be w - 1)):=by
     exact sum_le_sum (fun w _=> by omega)
   simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at le;exact le
 have nonempty:0 < A.card:=card_pos.mpr ⟨x,root⟩;change L.card+J.card<=1+S.dz x;omega
theorem nA {N:Nat} {D:OrderedCircuit N} (S:D.X4) {x:Fin N}
 (inp:x∈D.input) (gates H:Finset (Fin N))
 (hit:∀ g∈gates,iC (D:=D) x g)
   (ors:∀ g∈H,D.cg g=true/\g∈(S.ar x).erase x ∧
       2<=(D.ak g ∩ S.ar x).card) :
   gates.card+H.card<=1+S.dz x:=by
 classical
 let A:=S.ar x
 let J:=gates ∩ A
 let L:=fU D.ak A
 have meets (g:Fin N) (mem:g∈J) :
     g∈(S.ar x).erase x/\2<=(D.ak g ∩ S.ar x).card:=by
   obtain ⟨mg,inside⟩:=mem_inter.mp mem;have h:=hit g mg;have notInput:=mK h
   have neq:g≠x:=fun eq=>notInput (eq ▸ inp)
   have on:=S.bf.mp inside;rw [D.cK _ _ notInput] at on
   have all:D.ak g⊆S.ar x:=by
     simp [h.1] at on;intro p mp;exact S.bf.mpr (on p mp)
   exact ⟨mem_erase.mpr ⟨neq,inside⟩,by rw [Finset.inter_eq_left.mpr all,D.cz _ notInput]⟩
 have dis:Disjoint J H:=by
   rw [Finset.disjoint_left];intro g gj gh;have a:=(hit g (mem_inter.mp gj).1).1;have b:=(ors g gh).1;rw [a] at b
   contradiction
 have budget:=rF S inp (J ∪ H) (fun w h=>(mem_union.mp h).elim
   (meets w) (fun e=>(ors w e).2))
 rw [card_union_of_disjoint dis] at budget
 have leaves:gates \ A⊆L:=by
   intro g mg;obtain ⟨atG,off⟩:=mem_sdiff.mp mg;obtain ⟨_,p,mp,on⟩:=hit g atG;simpa [L,fU] using (show g∉A/\∃ p∈A,p∈D.ak g from ⟨off,p,S.bf.mpr on,mp⟩)
 have less:=card_le_card leaves;have total:=Finset.card_sdiff_add_card_inter gates A;change L.card+((gates ∩ A).card+H.card)<=_ at budget;omega
theorem pX {N:Nat} {D:OrderedCircuit N} (S:D.X4) {P:Fin N->Prop} (T X:Finset (Fin N)) {cap:Nat} (count:T.card < cap)
 (within:S.bl ≤ cap) (hT:∀ w∈T,2 ≤ D.be w)
 (nonempty:X.Nonempty)
 (each:∀ v∈X,P v ∧
 ∑ w∈S.ar v,gB D T w=cap - T.card) :
   ∃ p,2 ≤ D.be p/\∀ v∈X,p∈S.ar v/\P v:=by
 obtain ⟨a,ha⟩:=nonempty;have globalSplit:=kW univ T hT;rw [univ_inter] at globalSplit;change S.bl=_ at globalSplit
 have paid:∃ p∈S.ar a,0 < gB D T p:=by
   by_contra! none
   have zero : ∑ w∈S.ar a,gB D T w=0 :=
     sum_eq_zero fun w hw=>Nat.eq_zero_of_le_zero (none w hw)
   have:=(each a ha).2;omega
 obtain ⟨p,_,cv⟩:=paid
 refine ⟨p,by unfold gB at cv;omega,?_⟩
 intro v hv
 refine ⟨?_,(each v hv).1⟩
 by_contra absent
 have spent:=sum_le_sum_of_subset (f:=gB D T)
   (subset_univ (insert p (S.ar v)))
 rw [sum_insert absent,(each v hv).2] at spent;omega
def lT {N:Nat} {D:OrderedCircuit N} (S:D.X4) (x:Fin N):Prop :=
 ∀ g:Fin N,D.cg g=true->(D.ak g ∩ S.ar x).card ≤ 1
theorem nW (R:X8 K qs) (cap:S.bl<=6) (v:K.Class)
 (fork:K.ad.al.testBit v.val=false)
 (enough:fN (ao K.ag).length K.ad.al (fD K) v.val ≤
 used ((fL K (R.first++R.more)).getD v.val [])) :
 lT S (K.ad.aj v) ∧
 ∑ w∈S.ar (K.ad.aj v),gB D (iO K) w =
       (iO K).card+spare (ao K.ag).length K.ad.al - (iO K).card:=by
 classical
 let rs:=R.first++R.more
 let ls:=(rs.filter (fun g=>label K g v != 0)).map Prod.fst
 have unique:ls.Nodup:=R.nodups.sublist (List.filter_sublist.map Prod.fst)
 let x:=K.ad.aj v
 let A:=S.ar x
 let T:=iO K
 have good (g:Fin N) (mem:g∈ls.toFinset):iC (D:=D) x g:=by
   obtain ⟨p,hit,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp mem:g∈ls);obtain ⟨mr,on⟩:=List.mem_filter.mp hit;obtain ⟨ni,op,_⟩:=(mem_filter.mp (R.bi p mr)).2;exact (m5 K ni op v).mp (bne_iff_ne.mp on)
 have size:fN (ao K.ag).length K.ad.al (fD K) v.val<=ls.toFinset.card:=by
   rw [List.toFinset_card_of_nodup unique];rw [k9,n8] at enough;simpa only [ls,List.length_map,rs] using enough
 simp only [fN,fork,Bool.false_eq_true,ite_false] at size;have paid:=lK K v ((hW K).mp fork);change (A ∩ T).card<=_ at paid;have br (w:Fin N) (h:w∈T):=lJ K h;have global:=kW (D:=D) univ T br;rw [univ_inter] at global;change S.bl=_ at global;have loc:=kW (D:=D) A T br
 change S.dz x=_ at loc;have fees:=sum_le_sum_of_subset (f:=gB D T) (subset_univ A);have high:=cap.trans (jS K cap);change S.bl<=T.card+spare (ao K.ag).length K.ad.al at high;have inp:x∈D.input:=K.ad.au v
 have raw:=nA S inp ls.toFinset ∅ good (by simp);simp only [card_empty,Nat.add_zero] at raw
 constructor
 . intro g cg
   by_contra! big
   change 1 < (D.ak g ∩ A).card at big
   obtain ⟨p,hp⟩:=card_pos.mp (show 0 < (D.ak g ∩ A).card by omega)
   obtain ⟨read,ar⟩:=mem_inter.mp hp
   have ni:g∉D.input:=by intro ig;simp [D.cr g ig] at read
   have on:g∈A:=S.bf.mpr (D.kl ni ⟨p,read,S.bf.mp ar⟩ (by simp [cg]))
   have extra:=nA S inp ls.toFinset {g} good (by
     intro h mh;obtain rfl:=mem_singleton.mp mh
     exact ⟨cg,mem_erase.mpr ⟨fun e=>ni (e ▸ inp),on⟩,big⟩)
   simp only [card_singleton] at extra;omega
 . change (∑ w∈A,gB D T w)=T.card+spare (ao K.ag).length K.ad.al - T.card
   omega
theorem oR (X:Finset (Fin N)) (p:Fin N) (nonempty:X.Nonempty)
 (inputs:∀ x∈X,x∈D.input) (branch:2 ≤ D.be p)
 (each:∀ x∈X,p∈S.ar x/\lT S x) :
 ∃ (e f:Fin N×Fin N),e≠f ∧
 (D.cg e.1=false/\e.2∈D.ak e.1/\∀ x∈X,e.2∈S.ar x) ∧
     (D.cg f.1=false/\f.2∈D.ak f.1/\∀ x∈X,f.2∈S.ar x):=by
 classical
 obtain ⟨seed,seedIn⟩:=nonempty
 let A:Finset (Fin N):=univ.filter fun w=>∀ x∈X,w∈S.ar x
 have parts {w:Fin N} (hw:w∈A):∀ x∈X,w∈S.ar x:=(mem_filter.mp hw).2
 have pIn:p∈A:=mem_filter.mpr ⟨mem_univ _,fun x hx=>(each x hx).1⟩
 let F (w:Fin N):=(D.ak w ∩ A).card
 let first:=A.min' ⟨p,pIn⟩
 have firstIn:first∈A:=A.min'_mem _
 have zero:F first=0:=by
   apply card_eq_zero.mpr;apply eq_empty_of_forall_notMem;intro w hw;have e:=mem_inter.mp hw;exact (not_lt_of_ge (A.min'_le _ e.2)) (D.bo e.1)
 have ors (g:Fin N):(if D.cg g then F g else 0)<=if g∈A.erase first then 1 else 0:=by
   split
   next cg =>
     by_cases pos : 0 < F g
     . obtain ⟨w,hw⟩:=card_pos.mp pos
       obtain ⟨read,wa⟩:=mem_inter.mp hw
       have ni:g∉D.input:=by intro ig;simp [D.cr g ig] at read
       have inside:g∈A:=mem_filter.mpr ⟨mem_univ _,fun x hx=>S.bf.mpr
         (D.kl ni ⟨w,read,S.bf.mp (parts wa x hx)⟩ (by simp [cg]))⟩
       have neq:g≠first:=by intro e;rw [e,zero] at pos;omega
       rw [ite_eq_left (mem_erase.mpr ⟨neq,inside⟩)]
       have sub:D.ak g ∩ A⊆D.ak g ∩ S.ar seed:=by
         intro w hw;exact mem_inter.mpr ⟨(mem_inter.mp hw).1,parts (mem_inter.mp hw).2 seed seedIn⟩
       exact (card_le_card sub).trans ((each seed seedIn).2 g cg)
     . have:F g=0:=by omega
       simp [this]
   next=>exact Nat.zero_le _
 have orSum:=Finset.sum_le_sum (s:=(univ:Finset (Fin N))) (fun w _=>ors w)
 simp only [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id,card_erase_of_mem firstIn] at orSum
 have expense:1 <= ∑ w∈A,(D.be w - 1):=by
   have bound:=single_le_sum (s:=A) (f:=fun v=>D.be v - 1)
     (fun _ _=>Nat.zero_le _) pIn
   omega
 have total:=oL (D:=D) A (fun w hw=>S.lm (inputs seed seedIn) (parts hw seed seedIn))
 change (∑ g:Fin N,F g)=_ at total
 have split:(∑ g:Fin N,F g) =
     (∑ g:Fin N,if D.cg g then F g else 0) +
     (∑ g:Fin N,if D.cg g then 0 else F g):=by
   rw [←sum_add_distrib];apply sum_congr rfl;intro w _
   cases h : D.cg w <;> simp
 let E:=(univ:Finset (Fin N×Fin N)).filter fun e=>D.cg e.1=false/\e.2∈D.ak e.1 ∩ A
 have card:E.card = ∑ g:Fin N,if D.cg g then 0 else F g:=by
   calc
     E.card = ∑ e:Fin N×Fin N,if D.cg e.1=false/\e.2∈D.ak e.1 ∩ A then 1 else 0:=by simp [E]
     _=_:=by
       rw [Fintype.sum_prod_type];apply sum_congr rfl;intro g _
       cases h : D.cg g <;> simp [h,F]
       congr 1
       ext w
       simp
 have cv:0 < A.card:=card_pos.mpr ⟨p,pIn⟩
 obtain ⟨e,he,f,hf,ne⟩:=Finset.one_lt_card.mp (show 1 < E.card by omega)
 have translate (v:Fin N×Fin N) (h:v∈E):=(mem_filter.mp h).2;obtain ⟨oe,me⟩:=translate e he;obtain ⟨of_,mf⟩:=translate f hf
 exact ⟨e,f,ne,⟨oe,(mem_inter.mp me).1,parts (mem_inter.mp me).2⟩,
   ⟨of_,(mem_inter.mp mf).1,parts (mem_inter.mp mf).2⟩⟩
noncomputable def lC (slot:Fin N×Bool) (other:Bool):Fin N×Fin N :=
 (slot.1,bB K slot.1 (if other then !slot.2 else slot.2))
theorem nD (R:X8 K qs) {vs:List Nat} (scope:∀ v∈vs,v < (ao K.ag).length)
 {g p:Fin N} (nonempty:vs≠[]) (op:D.cg g=false) (read:p∈D.ak g)
 (paint:∀ (v:K.Class),v.val∈vs->p∈S.ar (K.ad.aj v)) :
 ∃ i:Fin (R.first++R.more).length,∃ bit:Bool,
 lC K ((R.first++R.more)[i.val]) bit=(g,p) ∧
     i8 vs (fL K (R.first++R.more)) i.val bit=true:=by
 classical
 let rs:=R.first++R.more
 obtain ⟨v,hv⟩:=List.exists_mem_of_ne_nil vs nonempty
 let a:K.Class:=⟨v,scope v hv⟩
 have prod:=(gD K g).mpr ⟨a,op,p,read,S.bf.mp (paint a hv)⟩;have mem:g∈rs.map Prod.fst:=R.im.mem_iff.mpr (by simpa [ce] using prod);obtain ⟨w,hw,eq⟩:=List.mem_map.mp mem;obtain ⟨i,hi⟩:=List.mem_iff_get.mp hw;change rs[i.val]=w at hi;obtain ⟨ni,_,_⟩:=(mem_filter.mp prod).2
 obtain ⟨_,_,_,pars⟩:=fO K ni w.2;rw [pars,Finset.mem_insert,Finset.mem_singleton] at read;have same:(g,w.2)=w:=Prod.ext eq.symm rfl
 rcases read with left|right
 . refine ⟨i,false,?_,?_⟩
   . change lC K (rs[i.val]) false=_
     rw [hi,←same];exact Prod.ext rfl left.symm
   . apply List.all_eq_true.mpr
     intro v hv
     let x:K.Class:=⟨v,scope v hv⟩
     change (((fL K rs).getD x.val []).getD i.val 0).testBit 0=true;rw [j2,hi,←same,(g9 K (g,w.2) x).1,←left];exact S.bf.mp (paint x hv)
 . refine ⟨i,true,?_,?_⟩
   . change lC K (rs[i.val]) true=_
     rw [hi,←same];exact Prod.ext rfl right.symm
   . apply List.all_eq_true.mpr
     intro v hv
     let x:K.Class:=⟨v,scope v hv⟩
     change (((fL K rs).getD x.val []).getD i.val 0).testBit 1=true;rw [j2,hi,←same,(g9 K (g,w.2) x).2.1,←right];exact S.bf.mp (paint x hv)
theorem mS (R:X8 K qs) (cap:S.bl<=6) :
 iR (ao K.ag).length K.ad.al (fD K)
     (fL K (R.first++R.more))=true:=by
 classical
 let n:=(ao K.ag).length
 let u:=K.ad.al
 let rs:=R.first++R.more
 let cols:=fL K rs
 apply List.all_eq_true.mpr;intro s hs
 let vs:=i0 n u (fD K) cols s
 apply Bool.or_eq_true_iff.mpr
 by_cases empty : vs = []
 . left;change vs.isEmpty=true;simp [empty]
 right
 change decide (∃ i:Fin (cols.head?.getD []).length,∃ a:Bool,∃ j:Fin (cols.head?.getD []).length,∃ b:Bool,(i≠j\/a≠b)/\i8 vs cols i.val a=true/\i8 vs cols j.val b=true)=true;apply decide_eq_true
 have detail (v:Nat) (h:v∈vs):v < n/\(!u.testBit v&&decide (fN n u (fD K) v<=used (cols.getD v [])))=true ∧
     fS n u (fD K) v s=true:=by
   obtain ⟨vr,p⟩:=List.mem_filter.mp h;exact ⟨List.mem_range.mp vr,Bool.and_eq_true_iff.mp p⟩
 let indices:Finset K.Class:=univ.filter (fun a=>a.val∈vs)
 let X:=indices.image K.ad.aj
 have inX (a:K.Class) (h:a.val∈vs):K.ad.aj a∈X :=
   mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)
 obtain ⟨v0,vh⟩:=List.exists_mem_of_ne_nil vs empty
 let a0 : K.Class:=⟨v0,(detail v0 vh).1⟩
 have nonempty:X.Nonempty:=⟨_,inX a0 vh⟩
 have input:∀ x∈X,x∈D.input:=by
   intro x h;obtain ⟨a,_,rfl⟩:=mem_image.mp h;exact K.ad.au a
 have info (a:K.Class) (h:a∈indices) :=
   nW K R cap a
     (by simpa using (Bool.and_eq_true_iff.mp (detail _ (mem_filter.mp h).2).2.1).1)
     (of_decide_eq_true (Bool.and_eq_true_iff.mp (detail _ (mem_filter.mp h).2).2.1).2)
 have origin:∃ p,2 ≤ D.be p/\∀ x∈X,p∈S.ar x/\lT S x:=by
   by_cases extra : s = n
   . have sp:0 < spare n u:=by
       simpa [fS,extra] using (detail _ vh).2.2
     apply pX S (iO K) X (cap:=(iO K).card+spare n u) (by omega)
       (cap.trans (jS K cap)) (fun _ h=>lJ K h) nonempty
     intro x hx;obtain ⟨a,ha,rfl⟩:=mem_image.mp hx;exact info a ha
   . have sb:s < n:=by have:=List.mem_range.mp hs;change s < n+1 at this;omega
     let j:K.Class:=⟨s,sb⟩
     have supported (a:K.Class) (h:a.val∈vs) :
         gT K j/\jD K a j:=by
       have src:=(detail _ h).2.2;simp only [fS,beq_iff_eq,extra,ite_false,Bool.or_eq_true,List.contains_iff_mem] at src
       rcases src with same|arc
       . have e:j=a:=Fin.ext same
         subst a;have ua:=Bool.and_eq_true_iff.mp (detail _ h).2.1;exact ⟨(hW K).mp (by simpa using ua.1),S.kz (K.ad.au j)⟩
       . have b:=(hQ K (a:=a) (b:=j)).mp arc
         exact ⟨b.2.2.1,b.2.2.2⟩
     refine ⟨D.ap (K.ad.aj j),(supported a0 vh).1,?_⟩
     intro x hx;obtain ⟨a,ha,rfl⟩:=mem_image.mp hx;exact ⟨S.bf.mpr (supported a (mem_filter.mp ha).2).2,(info a ha).1⟩
 obtain ⟨p,big,each⟩:=origin;obtain ⟨e,f,ne,⟨oe,me,ae⟩,⟨of_,mf,af⟩⟩:=oR X p nonempty input big each
 obtain ⟨i,a,ie,ci⟩:=nD K R (vs:=vs) (fun v hv=>(detail v hv).1) empty oe me
   (fun q hq=>ae _ (inX q hq))
 obtain ⟨j,b,jf,cj⟩:=nD K R (vs:=vs) (fun v hv=>(detail v hv).1) empty of_ mf
   (fun q hq=>af _ (inX q hq))
 have height:=jI K rs
 let ii:Fin (cols.head?.getD []).length:=⟨i.val,height.symm ▸ i.isLt⟩
 let jj:Fin (cols.head?.getD []).length:=⟨j.val,height.symm ▸ j.isLt⟩
 refine ⟨ii,a,jj,b,?_,ci,cj⟩
 by_contra! same
 obtain ⟨ij,ab⟩:=same;have eq:i=j:=Fin.ext (show ii.val=jj.val from congrArg Fin.val ij);subst j;subst b;exact ne (ie.symm.trans jf)
noncomputable def fB (w:Fin N):Nat :=
 gQ (ao K.ag).length fun i=>if h:i < (ao K.ag).length then
   D.value {K.ad.aj ⟨i,h⟩} w else false
theorem g7 (w:Fin N) (v:K.Class) :
   (fB K w).testBit v.val=D.value {K.ad.aj v} w:=by apply Bool.eq_iff_iff.mpr;simp [fB,cd,v.isLt]
theorem hJ (w:Fin N) {i:Nat} (hi:¬ i < (ao K.ag).length) :
   (fB K w).testBit i=false:=by apply Bool.eq_false_iff.mpr;intro on;exact hi (cd.mp on).1
theorem hK (w:Fin N):fB K w≠0 ↔
   ∃ v:K.Class,D.value {K.ad.aj v} w=true:=by
 constructor
 . intro non
   by_contra! no
   apply non;apply Nat.eq_of_testBit_eq;intro i
   by_cases h : i < (ao K.ag).length
   . let v:K.Class:=⟨i,h⟩
     simpa using (g7 K w v).trans (Bool.eq_false_iff.mpr (no v))
   . simpa using hJ K w h
 . rintro ⟨v,on⟩ zero
   have e:=(g7 K w v).trans on;simp [zero] at e
noncomputable def fJ (g:Fin N×Bool):Nat×Nat :=
 (fB K (bB K g.1 g.2),fB K (bB K g.1 (!g.2)))
theorem g4 {g:Fin N} (ni:g∉D.input) (o:Bool) :
   fB K g=if D.cg g then (fJ K (g,o)).1|||(fJ K (g,o)).2
     else (fJ K (g,o)).1&&&(fJ K (g,o)).2:=by
 obtain ⟨_,_,_,pars⟩:=fO K ni o;apply Nat.eq_of_testBit_eq;intro i
 by_cases inside : i < (ao K.ag).length
 . let v:K.Class:=⟨i,inside⟩
   cases op : D.cg g <;> simp only [Bool.false_eq_true,ite_true,ite_false,
     fJ,Nat.testBit_or,Nat.testBit_and]
   all_goals
     change (fB K g).testBit v.val=_;rw [g7];simp only [show i=v.val from rfl,g7,D.cK _ _ ni,op,pars]
   all_goals cases l : D.value {K.ad.aj v} (bB K g o) <;>
     cases r : D.value {K.ad.aj v} (bB K g (!o)) <;> simp [l,r]
 . cases op : D.cg g <;> simp [fJ,hJ K _ inside,Nat.testBit_or,Nat.testBit_and]
theorem kQ {w:Fin N} (iw:w∈D.input) (raw:fB K w≠0) :
   ∃ v:K.Class,w=K.ad.aj v/\fB K w=2^v.val:=by
 obtain ⟨v,on⟩:=(hK K w).mp raw
 have e:w=K.ad.aj v:=by simpa [D.bq _ _ iw] using on
 refine ⟨v,e,?_⟩
 apply Nat.eq_of_testBit_eq;intro i
 by_cases h : i < (ao K.ag).length
 . let j:K.Class:=⟨i,h⟩
   change (fB K w).testBit j.val=_;rw [g7,D.bq _ _ iw]
   by_cases same : j = v
   . subst v
     simp [e,j]
   . have diff:w≠K.ad.aj j:=by
       intro wj;exact same (K.ad.ga (wj.symm.trans e))
     have neq:v.val≠i:=fun vi=>same (Fin.ext vi.symm)
     simp [diff,neq]
 . have ne:v.val≠i:=by have:=v.isLt;omega
   simp [hJ K w h,ne]
theorem oI (rs:List (Fin N×Bool)) (j:Fin rs.length) :
   gU (fL K rs) j.val=fJ K rs[j.val]:=by
 have size:(fL K rs).length=(ao K.ag).length:=by simp [fL]
 apply Prod.ext
 all_goals apply Nat.eq_of_testBit_eq;intro i;apply Bool.eq_iff_iff.mpr
 all_goals simp only [gU,fJ,cd,size]
 . by_cases hi : i < (ao K.ag).length
   . let v:K.Class:=⟨i,hi⟩
     change (_/\(((fL K rs).getD v.val []).getD j.val 0).testBit 0=true) ↔
       (fB K _).testBit v.val=true
     rw [j2,g7,(g9 K rs[j.val] v).1];simp [hi]
   . simp [hi,hJ K _ hi]
 . by_cases hi : i < (ao K.ag).length
   . let v:K.Class:=⟨i,hi⟩
     change (_/\(((fL K rs).getD v.val []).getD j.val 0).testBit 1=true) ↔
       (fB K _).testBit v.val=true
     rw [j2,g7,(g9 K rs[j.val] v).2.1];simp [hi]
   . simp [hi,hJ K _ hi]
theorem iS (rs:List (Fin N×Bool)):gC (fL K rs)=rs.map (fJ K):=by
 unfold gC;rw [jI];apply List.ext_getElem
 . simp
 . intro i h1 h2
   have h:i < rs.length:=by simpa using h1
   simpa using oI K rs ⟨i,h⟩
theorem jE {w:Fin N} (ni:w∉D.input) (o:Bool) :
   w∈bi K↔D.cg w=false/\((fJ K (w,o)).1≠0\/(fJ K (w,o)).2≠0):=by
 obtain ⟨l,_,_,ps⟩:=fO K ni o
 have r:bB K w (!o)∈D.ak w:=by simp [ps]
 rw [gD]
 constructor
 . rintro ⟨v,op,p,par,h⟩
   refine ⟨op,?_⟩
   rw [ps,Finset.mem_insert,Finset.mem_singleton] at par
   rcases par with rfl|rfl
   . exact Or.inl ((hK K _).mpr ⟨v,h⟩)
   . exact Or.inr ((hK K _).mpr ⟨v,h⟩)
 . rintro ⟨op,h⟩
   rcases h with left|right
   . obtain ⟨v,on⟩:=(hK K _).mp left
     exact ⟨v,op,_,l,on⟩
   . obtain ⟨v,on⟩:=(hK K _).mp right
     exact ⟨v,op,_,r,on⟩
noncomputable def fV:Finset (Fin N):=by
 classical
 exact univ.filter fun w=>w∉D.input/\D.cg w=true ∧
  (fJ K (w,false)).1≠fB K w/\(fJ K (w,false)).2≠fB K w
noncomputable def gO:Finset (Fin N):=by classical exact (bi K).filter (fun w=>g6 (fJ K (w,false)))
theorem pP :
   (fV K).card+(bi K).card+(gO K).card<=S.bl+(ao K.ag).length:=by
 classical
 let A:=univ.filter fun w=>fB K w=0
 let I:=D.input
 let F (w:Fin N):=(D.ak w ∩ A).card
 have zeroUse (w:Fin N) :
     (if w∈fV K then 1 else 0)+(if w∈bi K then 1 else 0) +
     (if w∈gO K then 1 else 0)+F w ≤
     (if w∈(univ \ I) then 1 else 0)+(if w∈(A \ I) then 1 else 0):=by
   by_cases iw : w ∈ I
   . have off:w∉bi K:=by intro p;exact (mem_filter.mp p).2.1 iw
     simp [F,gO,fV,I,show w∈D.input from iw,off,D.cr _ iw]
   have ni:w∉D.input:=iw;obtain ⟨_,_,diff,pars⟩:=fO K ni false
   let a:=(fJ K (w,false)).1
   let b:=(fJ K (w,false)).2
   have read:F w=(if a=0 then 1 else 0)+(if b=0 then 1 else 0):=by
     have neq:bB K w false≠bB K w true:=diff.symm;change ((D.ak w) ∩ A).card=_;rw [pars]
     by_cases h : a = 0 <;> by_cases k : b = 0
     all_goals
       simp only [a,b,fJ,Bool.not_false] at h k
       simp [A,h,k,Finset.insert_inter_of_mem,Finset.insert_inter_of_notMem,
         Finset.singleton_inter_of_notMem,neq,a,b,fJ]
   have p:=jE K ni false;change w∈bi K↔D.cg w=false/\(a≠0\/b≠0) at p;have value:=g4 K ni false
   change fB K w=if D.cg w then a|||b else a&&&b at value
   have st:w∈fV K↔D.cg w=true/\a≠fB K w/\b≠fB K w:=by
     simp [fV,ni,a,b]
   have ej:w∈gO K↔w∈bi K/\a≠0/\b≠0/\a&&&b=0:=by
     simp [gO,g6,a,b,and_assoc]
   simp only [mem_sdiff,mem_univ,true_and,iw,not_false_eq_true,and_true,ite_true,mem_filter,
     A,read,st,ej,p]
   cases op : D.cg w <;> by_cases az : a = 0 <;> by_cases bz : b = 0
   all_goals simp_all
   split_ifs <;> omega
 have all:=sum_le_sum (s:=(univ:Finset (Fin N))) (fun w _=>zeroUse w)
 simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id] at all
 have rQ:A.card<=(∑ w:Fin N,F w)+1:=by
   have lt:=Finset.sum_le_sum (s:=A.erase S.output) (f:=fun _=>1) (g:=D.be)
     (fun w h=>S.everyWireUsed w (ne_of_mem_erase h))
   have subset:=sum_le_sum_of_subset (f:=D.be) (erase_subset S.output A);have count:(∑ w∈A,D.be w) = ∑ w:Fin N,F w:=jA D.ak A;have erase:A.card - 1<=(A.erase S.output).card:=Finset.pred_card_le_card_erase;simp only [←card_eq_sum_ones] at lt;omega
 have inputs:(I \ A).card<=(ao K.ag).length:=by
   have sub:I \ A⊆(univ:Finset K.Class).image K.ad.aj:=by
     intro w hw;obtain ⟨iw,off⟩:=mem_sdiff.mp hw
     have raw:fB K w≠0:=fun h=>off (mem_filter.mpr ⟨mem_univ _,h⟩)
     obtain ⟨v,e,_⟩:=kQ K iw raw;exact mem_image.mpr ⟨v,mem_univ _,e.symm⟩
   exact (card_le_card sub).trans (by simpa using (card_image_le (s:=(univ:Finset K.Class)) (f:=K.ad.aj)))
 have total:=S.oc (Nat.zero_lt_of_lt S.output.isLt);change S.bl+(N-1)=2*(N - I.card) at total;have ia:=card_sdiff_add_card_inter I A;have ai:=card_sdiff_add_card_inter A I;rw [inter_comm A I] at ai;rw [Finset.card_sdiff_of_subset (subset_univ I),card_univ,Fintype.card_fin] at all
 have iBound:I.card<=N:=by simpa using card_le_card (subset_univ I)
 have nonzero:=S.output.isLt;omega
theorem lQ (R:X8 K qs) :
   (gC (fL K (R.first++R.more))).countP g6=(gO K).card:=by
 classical
 let rs:=R.first++R.more
 let ls:=(rs.filter (fun p=>g6 (fJ K p))).map Prod.fst
 have unique:ls.Nodup:=R.nodups.sublist (List.filter_sublist.map Prod.fst)
 have orient (p:Fin N×Bool):g6 (fJ K p)=g6 (fJ K (p.1,false)):=by
   rcases p with ⟨g,o⟩
   cases o <;> simp [fJ,g6,Nat.and_comm,Bool.and_comm,Bool.and_assoc]
 have eq:ls.toFinset=gO K:=by
   ext g
   simp only [ls,List.mem_toFinset,List.mem_map,gO,mem_filter]
   constructor
   . rintro ⟨p,h,rfl⟩
     obtain ⟨pr,on⟩:=List.mem_filter.mp h;exact ⟨R.bi p pr,(orient p) ▸ on⟩
   . rintro ⟨pr,on⟩
     have m:=R.im.mem_iff.mpr (by simpa [ce] using pr);obtain ⟨p,hp,rfl⟩:=List.mem_map.mp m;exact ⟨p,List.mem_filter.mpr ⟨hp,(orient p).symm ▸ on⟩,rfl⟩
 rw [←eq,List.toFinset_card_of_nodup unique,iS,List.countP_map,List.countP_eq_length_filter];simp only [ls,rs,Function.comp_def,List.length_map]
theorem o0 (R:X8 K qs) :
  (gC (fL K (R.first++R.more))).length=(bi K).card:=by
 have h:=R.im.length_eq;simpa [iS,ce] using h
set_option maxHeartbeats 1500000 in
theorem jC (R:X8 K qs) (cap:S.bl<=6) :
 let n:=(ao K.ag).length
   let rows:=gC (fL K (R.first++R.more))
   let seeds:=(gZ n rows).toFinset
   ∃ U:Finset Nat,U.card ≤ (fV K).card/\(il n rows).toFinset⊆U ∧
     rows.length+rows.countP g6+U.card<=6+n ∧
     ∀ w∈U,∃ a∈seeds ∪ U,∃ b∈seeds ∪ U,a<w/\b<w/\a|||b=w:=by
 classical
 let n:=(ao K.ag).length
 let rs:=R.first++R.more
 let rows:=gC (fL K rs)
 let seeds:=(gZ n rows).toFinset
 let V:=(univ:Finset (Fin N)).image (fB K)
 let U:=V \ seeds
 have before (w:Fin N):fB K w∈seeds ∪ U:=by
   by_cases hit : fB K w ∈ seeds
   . exact mem_union_left _ hit
   . exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ w),hit⟩)
 have prodSeed {g:Fin N} (p:g∈bi K):fB K g∈seeds:=by
   have mem:=R.im.mem_iff.mpr (by simpa [ce] using p);obtain ⟨slot,hw,hg⟩:=List.mem_map.mp mem
   have gw:fJ K slot∈rows:=by simpa [rows,rs,iS] using List.mem_map_of_mem (f:=fJ K) hw
   obtain ⟨ni,op,_⟩:=(mem_filter.mp p).2;have out:=g4 K ni slot.2;have eqw:(g,slot.2)=slot:=Prod.ext hg.symm rfl;simp only [op,Bool.false_eq_true,ite_false,eqw] at out;apply List.mem_toFinset.mpr;simp only [gZ,List.mem_cons,List.mem_append]
   right;right
   exact List.mem_map.mpr ⟨_,gw,out.symm⟩
 have generation (w:Nat) (hw:w∈U) :
     ∃ g∈fV K,fB K g=w ∧
     ∃ a∈seeds ∪ U,∃ b∈seeds ∪ U,a<w/\b<w/\a|||b=w:=by
   obtain ⟨known,off⟩:=mem_sdiff.mp hw;obtain ⟨v,_,xv⟩:=mem_image.mp known
   let occursAt:=(univ:Finset (Fin N)).filter fun g=>fB K g=w
   have yes:occursAt.Nonempty:=⟨v,mem_filter.mpr ⟨mem_univ _,xv⟩⟩
   let g:=occursAt.min' yes
   have eq:=(mem_filter.mp (occursAt.min'_mem yes)).2;change fB K g=w at eq
   have nz:w≠0:=by intro e;exact off (by simp [seeds,gZ,e])
   have ni:g∉D.input:=by
     intro inp;obtain ⟨v,_,h⟩:=kQ K inp (eq ▸ nz);apply off;apply List.mem_toFinset.mpr;simp only [gZ,List.mem_cons,List.mem_append]
     right;left
     exact List.mem_map.mpr ⟨v.val,List.mem_range.mpr v.isLt,h.symm.trans eq⟩
   have nonprod:g∉bi K:=fun p=>off (eq ▸ prodSeed p)
   have a:=(fO K ni false)
   let l:=bB K g false
   let r:=bB K g true
   have left:l∈D.ak g:=a.1
   have right:r∈D.ak g:=by simp [a.2.2.2,r]
   have diff {p:Fin N} (read:p∈D.ak g):fB K p≠w:=by
     intro h;have bound:=occursAt.min'_le p (mem_filter.mpr ⟨mem_univ _,h⟩);exact (not_lt_of_ge bound) (D.bo read)
   have val:=g4 K ni false
   change fB K g=if D.cg g then fB K l|||fB K r else fB K l&&&fB K r at val
   have op:D.cg g=true:=by
     cases h : D.cg g
     . have ns:=(jE K ni false).not.mp nonprod
       simp only [h,true_and,not_or,ne_eq,not_not] at ns;change fB K l=0/\fB K r=0 at ns;simp [h,ns.1,ns.2,eq,nz] at val
     . rfl
   rw [op,ite_eq_left rfl,eq] at val
   have live:g∈fV K:=mem_filter.mpr ⟨mem_univ _,ni,op,
     (by change fB K l≠fB K g;rw [eq];exact diff left),
     (by change fB K r≠fB K g;rw [eq];exact diff right)⟩
   refine ⟨g,live,eq,_,before l,_,before r,?_,?_,val.symm⟩
   . rw [val]
     exact lt_of_le_of_ne Nat.left_le_or (fun e=>diff left (e.trans val.symm))
   . rw [val]
     exact lt_of_le_of_ne Nat.right_le_or (fun e=>diff right (e.trans val.symm))
 have sub:U⊆(fV K).image (fB K):=by
   intro w hw;obtain ⟨g,mg,eq,_⟩:=generation w hw;exact mem_image.mpr ⟨g,mg,eq⟩
 have bound:=(card_le_card sub).trans card_image_le;have ac:=pP K;have sz:=o0 K R;have two:=lQ K R;change rows.length=_ at sz;change rows.countP g6=_ at two
 refine ⟨U,bound,?_,by change rows.length+rows.countP g6+U.card<=6+n;dsimp [n];omega,?_⟩
 . intro w hw
   obtain ⟨mw,hno⟩:=List.mem_filter.mp (List.mem_dedup.mp (List.mem_toFinset.mp hw));obtain ⟨p,pr,h⟩:=List.mem_flatMap.mp mw
   obtain ⟨slot,mr,rfl⟩:=List.mem_map.mp (show p∈rs.map (fJ K) by simpa only [rows,iS] using pr)
   have av:w∈V:=by
     rcases List.mem_cons.mp h with e|h
     . exact mem_image.mpr ⟨bB K slot.1 slot.2,mem_univ _,e.symm⟩
     . have e:=List.mem_singleton.mp h
       exact mem_image.mpr ⟨bB K slot.1 (!slot.2),mem_univ _,e.symm⟩
   refine mem_sdiff.mpr ⟨av,?_⟩
   intro hit;have yes:=List.contains_iff_mem.mpr (List.mem_toFinset.mp hit);change (!(gZ n rows).contains w)=true at hno;change (gZ n rows).contains w=true at yes;rw [yes] at hno
   cases hno
 . intro w hw
   obtain ⟨_,_,_,out⟩:=generation w hw;exact out
theorem sL (R:X8 K qs) (cap:S.bl<=6) :
   kJ 6 (ao K.ag).length (fL K (R.first++R.more))=true:=by
 classical
 obtain ⟨U,_,sub,bound,joins⟩:=jC K R cap
 let rows:=gC (fL K (R.first++R.more))
 let n:=(ao K.ag).length
 let need:=il n rows
 have nd:need.Nodup:=List.nodup_dedup _;have fe:=card_le_card sub;change need.toFinset.card<=U.card at fe;rw [List.toFinset_card_of_nodup nd] at fe;change rows.length+rows.countP g6+U.card<=6+n at bound;unfold kJ;apply Bool.and_eq_true_iff.mpr
 constructor
 . apply decide_eq_true
   change rows.length+rows.countP g6+need.length<=6+n;omega
 . split
   . apply lE _ U _ _ joins _ need nd sub
     change U.card<=6+n-(rows.length+rows.countP g6);omega
   . rfl
theorem pH (R:X8 K qs) (cap:S.bl<=6) (limit fuel:Nat)
 (reject:let rows:=gC (fL K (R.first++R.more))
   let n:=(ao K.ag).length
   gL (gZ n rows) limit fuel (il n rows)=false) :
  limit < (fV K).card:=by
 by_contra! low
 obtain ⟨U,cost,sub,_,joins⟩:=jC K R cap
 have accepted:=lE _ U limit (cost.trans low) joins fuel _
  (List.nodup_dedup _) sub
 dsimp only [il] at reject;rw [reject] at accepted
 cases accepted
end X5.Producer
namespace Q1
def ic:List Nat:=[0,128,136,160,168,170,192,200,204,224,232,234,236,238,240,248,250,252,254]
def oA (a b c:Bool):Nat:=a.toNat+2*b.toNat+4*c.toNat
def lL (k a b c:Nat):Nat :=
 let all:=a|||b|||c
 let na:=all ^^^ a
 let nb:=all ^^^ b
 let nc:=all ^^^ c
 (if k.testBit 1 then a&&&nb&&&nc else 0) |||
 (if k.testBit 2 then na&&&b&&&nc else 0) |||
 (if k.testBit 3 then a&&&b&&&nc else 0) |||
 (if k.testBit 4 then na&&&nb&&&c else 0) |||
 (if k.testBit 5 then a&&&nb&&&c else 0) |||
 (if k.testBit 6 then na&&&b&&&c else 0) |||
 (if k.testBit 7 then a&&&b&&&c else 0)
theorem hG (k a b c p:Nat) (hz:k.testBit 0=false) :
  (lL k a b c).testBit p=k.testBit (oA (a.testBit p) (b.testBit p) (c.testBit p)):=by
 have I (i v:Nat):(if k.testBit i then v else 0).testBit p=(k.testBit i&&v.testBit p):=by
  cases k.testBit i <;> simp
 unfold lL;simp only [Nat.testBit_or,I,Nat.testBit_and,Nat.testBit_xor]
 cases a.testBit p <;> cases b.testBit p <;> cases c.testBit p <;> simp [oA,hz]
theorem sK:ic.all (fun k=>!k.testBit 0)=true:=by decide
theorem p8 : ic.all (fun i=>ic.all (fun j =>
   ic.contains (i|||j)&&ic.contains (i&&&j)))=true:=by decide +kernel
theorem k8 {k:Nat} (h:k∈ic):k.testBit 0=false:=by simpa using List.all_eq_true.mp sK k h
theorem sX (a b c:Bool):Nat.testBit 170 (oA a b c)=a:=by
 cases a <;> cases b <;> cases c <;> decide
theorem sV (a b c:Bool):Nat.testBit 204 (oA a b c)=b:=by
 cases a <;> cases b <;> cases c <;> decide
theorem sU (a b c:Bool):Nat.testBit 240 (oA a b c)=c:=by
 cases a <;> cases b <;> cases c <;> decide
theorem sN {w a b c:Nat} (h:X6 [a,b,c] w) :
   ∃ k∈ic,lL k a b c=w:=by
 induction h with
 | zero=>refine ⟨0,by decide,?_⟩;simp [lL]
 | prev mem =>
   simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
   rcases mem with rfl|rfl|rfl
   . refine ⟨170,by decide,Nat.eq_of_testBit_eq fun p => ?_⟩
     rw [hG _ _ _ _ _ (by decide)];exact sX _ _ _
   . refine ⟨204,by decide,Nat.eq_of_testBit_eq fun p => ?_⟩
     rw [hG _ _ _ _ _ (by decide)];exact sV _ _ _
   . refine ⟨240,by decide,Nat.eq_of_testBit_eq fun p => ?_⟩
     rw [hG _ _ _ _ _ (by decide)];exact sU _ _ _
 | join _ _ x y =>
   obtain ⟨i,hi,rfl⟩:=x;obtain ⟨j,hj,rfl⟩:=y;have mem:=List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp p8 i hi) j hj)).1
   refine ⟨i|||j,mem,Nat.eq_of_testBit_eq fun p => ?_⟩
   simp only [Nat.testBit_or,hG _ _ _ _ _ (k8 mem),hG _ _ _ _ _ (k8 hi),hG _ _ _ _ _ (k8 hj)]
 | meet _ _ x y =>
   obtain ⟨i,hi,rfl⟩:=x;obtain ⟨j,hj,rfl⟩:=y;have mem:=List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp p8 i hi) j hj)).2
   refine ⟨i&&&j,mem,Nat.eq_of_testBit_eq fun p => ?_⟩
   simp only [Nat.testBit_and,hG _ _ _ _ _ (k8 mem),hG _ _ _ _ _ (k8 hi),hG _ _ _ _ _ (k8 hj)]
def i7 : List Nat->List Nat
 | a::b::c::_=>(ic.map (fun k=>lL k a b c)).eraseDups
 | xs=>fe xs
theorem nT {ws:List Nat} (len:ws.length<=3) {w:Nat} (h:X6 ws w):w∈i7 ws:=by
 rcases ws with _|⟨a,_|⟨b,_|⟨c,s⟩⟩⟩
 . exact oB (by decide) h
 . exact oB (by simp) h
 . exact oB (by simp) h
 . have empty:s=[]:=List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len;omega)
   subst s;obtain ⟨k,hk,eq⟩:=sN h
   simpa [i7] using (List.mem_map.mpr ⟨k,hk,eq⟩:w∈ic.map (fun k=>lL k a b c))
def gt (p neg:Nat):List Nat->Nat
 | []=>neg
 | w::ws=>if w.testBit p then w&&&gt p neg ws else gt p neg ws
theorem nF {p n neg:Nat} {ws:List Nat} (h:(gt p neg ws).testBit n=true) :
   neg.testBit n=true/\∀ w∈ws,w.testBit p=true->w.testBit n=true:=by
 induction ws with
 | nil=>exact ⟨h,by simp⟩
 | cons w ws ih =>
   cases v : w.testBit p
   . simp [gt,v] at h
     obtain ⟨hn,hw⟩:=ih h;exact ⟨hn,by simpa [v] using hw⟩
   . simp [gt,v] at h
     obtain ⟨hn,hw⟩:=ih h.2;exact ⟨hn,by simpa [v,h.1] using hw⟩
def lD (positives:List Nat) (neg:Nat) (ws:List Nat):Bool :=
 positives.any fun p=>gt p neg ws != 0
theorem lR {ps:List Nat} {neg t:Nat} (pos:∀ p∈ps,t.testBit p=true)
 (off:∀ n,neg.testBit n=true->t.testBit n=false) {ws:List Nat}
   (yes:lD ps neg ws=true):¬ X6 ws t:=by
 intro final;obtain ⟨p,hp,h⟩:=List.any_eq_true.mp yes
 have ne:gt p neg ws≠0:=by simpa using h
 obtain ⟨n,hn⟩:∃ n,(gt p neg ws).testBit n=true:=by
   by_contra! no
   exact ne (Nat.eq_of_testBit_eq fun i=> by simpa using no i)
 obtain ⟨fc,all⟩:=nF hn;exact Bool.false_ne_true ((off n fc).symm.trans (final.monoAt all (pos p hp)))
def j9 : List Pair->List (List Nat)
 | []=>[[]]
 | (a,b)::more=>(j9 more).flatMap fun ws =>
     let opts:=i7 ws
     let made:=opts.flatMap fun u=>opts.map fun v=>(a|||u)&&&(b|||v)
     made.eraseDups.map (· :: ws)
theorem sT {rs:List Pair} {ws:List Nat} (g:Y0 rs ws) (len:rs.length<=4) :
   ws∈j9 rs:=by
 induction g with
 | nil=>simp [j9]
 | @gate old s a b u v prev lu rv ih =>
   have sl:s.length<=3:=by rw [prev.length_eq];simp only [List.length_cons] at len;omega
   refine List.mem_flatMap.mpr ⟨s,ih (by simp only [List.length_cons] at len;omega),?_⟩
   apply List.mem_map.mpr
   refine ⟨(a|||u)&&&(b|||v),?_,rfl⟩
   simpa using (List.mem_flatMap.mpr ⟨u,nT sl lu,List.mem_map.mpr ⟨v,nT sl rv,rfl⟩⟩ :
     (a|||u)&&&(b|||v)∈(i7 s).flatMap (fun x=>(i7 s).map (fun y=>(a|||x)&&&(b|||y))))
def pf (a b:Nat) (ps:List Nat) (neg:Nat) (ws:List Nat):Bool :=
 ps.any fun p =>
  let c:=gt p neg ws
  let c1:=if a.testBit p then c&&&a else c
  (if b.testBit p then c1&&&b else c1) != 0
theorem mE {a b:Nat} {ps:List Nat} {neg t:Nat}
 (pos:∀ p∈ps,t.testBit p=true) (off:∀ n,neg.testBit n=true->t.testBit n=false)
 {ws:List Nat} {u v:Nat} (lu:X6 ws u) (rv:X6 ws v)
   (yes:pf a b ps neg ws=true):¬ X6 (((a|||u)&&&(b|||v))::ws) t:=by
 intro final;obtain ⟨p,hp,h⟩:=List.any_eq_true.mp yes
 have ne:(let c:=gt p neg ws;let c1:=if a.testBit p then c&&&a else c;if b.testBit p then c1&&&b else c1)≠0:=by simpa using h
 obtain ⟨n,hn⟩:∃ n,(let c:=gt p neg ws;let c1:=if a.testBit p then c&&&a else c;if b.testBit p then c1&&&b else c1).testBit n=true:=by
   by_contra! no;exact ne (Nat.eq_of_testBit_eq fun i=> by simpa using no i)
 have hcm:(gt p neg ws).testBit n=true:=by
   dsimp only at hn;by_cases ha : a.testBit p = true <;> by_cases hb : b.testBit p = true <;> simp [ha,hb,Nat.testBit_and] at hn
   . exact hn.1.1
   . exact hn.1
   . exact hn.1
   . exact hn
 obtain ⟨fc,all⟩:=nF hcm
 have hall:∀ w∈((a|||u)&&&(b|||v))::ws,w.testBit p=true->w.testBit n=true:=by
   intro w hw hwp;rcases List.mem_cons.mp hw with rfl | hmem
   . simp only [Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true] at hwp ⊢;constructor
     . by_cases ha : a.testBit p = true
       . left;dsimp only at hn;by_cases hb : b.testBit p = true <;> simp [ha,hb,Nat.testBit_and] at hn
         . exact hn.1.2
         . exact hn.2
       . right;exact lu.monoAt all (hwp.1.elim (fun h1=>absurd h1 ha) id)
     . by_cases hb : b.testBit p = true
       . left;dsimp only at hn;by_cases ha : a.testBit p = true <;> simp [ha,hb,Nat.testBit_and] at hn
         . exact hn.2
         . exact hn.2
       . right;exact rv.monoAt all (hwp.2.elim (fun h1=>absurd h1 hb) id)
   . exact all w hmem hwp
 exact Bool.false_ne_true ((off n fc).symm.trans (final.monoAt hall (pos p hp)))
def lV (a b:Nat) (ps:List Nat) (neg:Nat) (ws:List Nat):Bool :=
 pf a b ps neg ws ||
   (let opts:=i7 ws;let oa:=(opts.map (a ||| ·)).eraseDups;let ob:=(opts.map (b ||| ·)).eraseDups
    oa.all fun x=>ob.all fun y=>lD ps neg ((x&&&y)::ws))
theorem mT {a b:Nat} {ps:List Nat} {neg t:Nat}
 (pos:∀ p∈ps,t.testBit p=true) (off:∀ n,neg.testBit n=true->t.testBit n=false)
 {ws:List Nat} (hlen:ws.length<=3) {u v:Nat} (lu:X6 ws u) (rv:X6 ws v)
   (yes:lV a b ps neg ws=true):¬ X6 (((a|||u)&&&(b|||v))::ws) t:=by
 unfold lV at yes;rcases Bool.or_eq_true_iff.mp yes with hfast | hfull
 . exact mE pos off lu rv hfast
 . dsimp only at hfull
   have hu:(a|||u)∈((i7 ws).map (a ||| ·)).eraseDups:=by simpa using List.mem_map.mpr ⟨u,nT hlen lu,rfl⟩
   have hv:(b|||v)∈((i7 ws).map (b ||| ·)).eraseDups:=by simpa using List.mem_map.mpr ⟨v,nT hlen rv,rfl⟩
   exact lR pos off (List.all_eq_true.mp (List.all_eq_true.mp hfull _ hu) _ hv)
def ou (t width:Nat) (rev:List Pair):Bool :=
 let all:=2 ^ width - 1;let neg:=all&&&(all ^^^ t);let ps:=(List.range width).filter fun p=>t.testBit p
 match rev with
 | []=>lD ps neg []
 | (a,b)::more=>decide (more.length<=3)&&(j9 more).all (lV a b ps neg)
theorem pi {t width:Nat} {rev:List Pair}
   (yes:ou t width rev=true) {ws:List Nat} (gp:Y0 rev ws):¬ X6 ws t:=by
 have hoff:∀ n,((2 ^ width - 1)&&&((2 ^ width - 1) ^^^ t)).testBit n=true->t.testBit n=false:=by
   intro n h;generalize hm : 2 ^ width - 1 = m at h;simp only [Nat.testBit_and,Nat.testBit_xor] at h;revert h;cases m.testBit n <;> cases t.testBit n <;> decide
 cases gp with
 | nil=>exact lR (t:=t) (fun p hp=>(List.mem_filter.mp hp).2) hoff yes
 | @gate old s a b u v prev lu rv =>
   unfold ou at yes;dsimp only at yes;have both:=Bool.and_eq_true_iff.mp yes
   exact mT (fun p hp=>(List.mem_filter.mp hp).2) hoff (by rw [prev.length_eq];exact of_decide_eq_true both.1) lu rv (List.all_eq_true.mp both.2 s (sT prev (by have:=of_decide_eq_true both.1;omega)))
end Q1
open Group4.Fanout Group4.CutCheck Group4.Finite
open X5 Q1
namespace Q1
def qg (p:Nat) (a:Pair):=a.1.testBit p&&a.2.testBit p
def ew (p n:Nat) (a:Pair) :=
 (a.1.testBit p&&!a.1.testBit n)||(a.2.testBit p&&!a.2.testBit n)
theorem sO {rs:List Pair} (p n:Nat) (off:∀ a∈rs,qg p a=false) :
   (jZ p n rs).1=false:=by
 induction rs with
 | nil=>rfl
 | cons a rs ih =>
   rw [jZ];have h:=off a (by simp)
   exact Bool.or_eq_false_iff.mpr ⟨ih (fun b hb=>off b (by simp [hb])),h⟩
private theorem keeps {rs:List Pair} (p n:Nat) (off:∀ a∈rs,ew p n a=false) :
   (jZ p n rs).2=true:=by
 induction rs with
 | nil=>rfl
 | cons a rs ih =>
   rw [jZ];have h:=off a (by simp)
   have old:=ih (fun b hb=>off b (by simp [hb]))
   simp only [ew,Bool.or_eq_false_iff,Bool.and_eq_false_imp,Bool.not_eq_false'] at h
   have sideA:(!a.1.testBit p||a.1.testBit n)=true:=by
     cases e : a.1.testBit p <;> simp [e,h.1]
   have sideB:(!a.2.testBit p||a.2.testBit n)=true:=by
     cases e : a.2.testBit p <;> simp [e,h.2]
   simp [sideA,sideB,old]
def qt (rs:List Pair):Bool :=
 (List.range 36).all fun p=>!table.testBit p||(rs.any (qg p) &&
   (List.range 36).all fun n=>table.testBit n||rs.any (ew p n))
theorem kp {N:Nat} {D:OrderedCircuit N} {S:D.X4}
 (K:Q4 S) {fam:List Pair} (perm:(Q3.dn K).Perm fam) :
   qt fam=true:=by
 let ws:=(Q3.ce K).map (Q3.cp K)
 have gp:=Q3.gp K;have final:X6 ws table:=Q3.ip K
 have da (a:Pair) (h:a∈(Q3.dn K).reverse):a∈fam :=
   perm.mem_iff.mp (List.mem_reverse.mp h)
 apply List.all_eq_true.mpr;intro p _
 by_cases yes : table.testBit p = true
 . simp only [yes,Bool.not_true,Bool.false_or,Bool.and_eq_true]
   constructor
   . by_contra! no
     have allOff (a:Pair) (ha:a∈(Q3.dn K).reverse):qg p a=false:=by
       apply Bool.eq_false_iff.mpr;intro on;exact no (List.any_eq_true.mpr ⟨a,da a ha,on⟩)
     have zero:=(lh gp p 0).1 (sO p 0 allOff);exact Bool.false_ne_true ((final.zeroAt zero).symm.trans yes)
   . apply List.all_eq_true.mpr
     intro n _
     by_cases nz : table.testBit n = true
     . simp [nz]
     . simp only [Bool.eq_false_iff.mpr nz,Bool.false_or]
       by_contra! no
       have allOff (a:Pair) (ha:a∈(Q3.dn K).reverse) :
           ew p n a=false:=by
         apply Bool.eq_false_iff.mpr;intro on;exact no (List.any_eq_true.mpr ⟨a,da a ha,on⟩)
       exact nz (final.monoAt ((lh gp p n).2 (keeps p n allOff)) yes)
 . simp [Bool.eq_false_iff.mpr yes]
end Q1
namespace X5.Producer
open Group4 Group4.Finite Group4.CutCheck Group4.Fanout X5
def rJ (m:Q2) (qs:List Cut):Bool :=
 let mask:=(1<<<(ao m).length)-1
 qs.all fun c=>!Nat.beq ((c.posA|||c.posB)&&&mask) 0
theorem tQ {n x:Nat} (h:(!Nat.beq (x&&&((1<<<n)-1)) 0)=true):∃ v,v < n∧x.testBit v=true:=by
 by_contra hall;push Not at hall
 have hz:x&&&((1<<<n)-1)=0:=by
   apply Nat.eq_of_testBit_eq;intro j;rw [Nat.testBit_and,Nat.zero_testBit]
   have hm:(1<<<n)-1=2^n-1:=by simp [Nat.shiftLeft_eq]
   rw [hm,Nat.testBit_two_pow_sub_one]
   by_cases hj:j < n
   . simp [hj,Bool.eq_false_iff.mpr (hall j hj)]
   . simp [hj]
 simp [hz] at h
abbrev OE:=List Q1.Pair×List Nat
def ot (order:List Q1.Pair) (tag:Nat):Bool :=
 if tag==1296 then Q1.ou table 36 order.reverse
 else Q1.pp order.reverse tag
def kq (e:OE):Bool :=
 e.1.permutations'.all fun order=>e.2.any (ot order)
def oPs:List Q1.Pair:=(ny 17 (t9 77 [0x871fc8427f46a58d4b1bf8e7f9c39387070e4e1c9c383fbff4ece9d9d05cdffffff362c6a5bfcb1a247fc8c29146a58d4b1a90ff08421083f9c9c3938707f,0xe123fe4617fbfd2c6ff8d48ffff230a4470e4e1c9c38fe4213fbff4ece9d9d058d7fffff34fe7270e4e1c247fc8c2ff46a58dff1a91fffe46148bf9c9c393,0xfff3f3e7e7c247fc8c2ff7f29185230a0a1894312861ffa7674ece889437fff24fef2f1e5e3c247fc8c2ff1c39387270])).1
def rO:Nat->List Nat->List OE
 | 0,_=>[]
 | k+1,np::r =>
   let ps:=(r.take np).map fun i=>oPs.getD i (0,0)
   match r.drop np with
   | nt::r2=>(ps,r2.take nt)::rO k (r2.drop nt)
   | []=>[]
 | _+1,[]=>[]
def t1 (k lastK:Nat) (ws:List Nat):List OE:=rO k (t9 lastK ws)
def oe0 : List OE:=t1 14 17 [0x25ac34ad432c6019689490c6750cb18065a1534349d032c602a6832d0c6730cb18065a1ca4328c432c601cd832d0e5220c41210b1807360cb439488310404,0xcb44b58633b0658c071e065a27054d15ee386042c60780a9a0cb438f0af71da42c602a6832d0c6740cb180a9a0cb434ad832c60196854d0c6b50cb18065a,0x58c054d065a18d6c19630]
set_option maxHeartbeats 0 in
theorem oc0 : oe0.all kq=true:=by decide +kernel
def jh:List OE:=[oe0].flatten
def jd (fam:List Q1.Pair):Bool:=jh.any (fun e=>e.1==fam)
theorem oq {N:Nat} {D:OrderedCircuit N} {S:D.X4}
 (K:Q4 S) {fam:List Q1.Pair}
 (perm:(Q3.dn K).Perm fam) (hit:jd fam=true)
   (kN:jh.all kq=true):False:=by
 obtain ⟨e,he,eq⟩:=List.any_eq_true.mp hit;have same:e.1=fam:=beq_iff_eq.mp eq;have present:Q3.dn K∈e.1.permutations':=List.mem_permutations'.mpr (by simpa only [same] using perm);obtain ⟨tag,_,ok⟩:=List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp kN e he) _ present)
 by_cases ex : tag = 1296
 . exact Q1.pi (width:=36) (by simpa [ot,ex,table] using ok) (Q3.gp K) (Q3.ip K)
 have t:Q1.pp (Q3.dn K).reverse tag=true:=by simpa [ot,ex] using ok
 simp only [Q1.pp,Bool.and_eq_true,Bool.not_eq_true'] at t;obtain ⟨⟨pos,neg⟩,sv⟩:=t;exact Bool.false_ne_true (neg.symm.trans ((Q3.ip K).monoAt ((Q1.lh (Q3.gp K) (tag / 36) (tag % 36)).2 sv) pos))
theorem oo:jh.all kq=true:=by simpa [jh] using oc0
end X5.Producer
namespace Q8
abbrev w3:=Nat×Nat
abbrev wC:=Nat×Nat
def q9 (bg:List wC) (foot:Nat):List Nat :=
 match bg with
 | []=>[0]
 | (i,v)::rest =>
   let old:=q9 rest foot
   if foot.testBit i then old++old.map (· ||| v) else old
end Q8
namespace Q8
theorem w9 (entries:List wC) (f:Nat):0∈q9 entries f:=by
 induction entries with
 | nil=>simp [q9]
 | cons e es ih =>
   rcases e with ⟨i,v⟩
   simp only [q9]
   split
   . exact List.mem_append_left _ ih
   . exact ih
theorem y5 (e:wC) {es:List wC} {f w:Nat}
   (h:w∈q9 es f):w∈q9 (e::es) f:=by
 rcases e with ⟨i,v⟩
 simp only [q9]
 split
 . exact List.mem_append_left _ h
 . exact h
theorem v5 {es:List wC} {i v f w:Nat} (hf:f.testBit i=true)
   (h:w∈q9 es f):w|||v∈q9 ((i,v)::es) f:=by simp only [q9,hf,ite_true,List.mem_append,List.mem_map];exact Or.inr ⟨w,h,rfl⟩
theorem yZ (es:List wC) {f g x y:Nat} (hx:x∈q9 es f)
   (hy:y∈q9 es g):x|||y∈q9 es (f|||g):=by
 induction es generalizing x y with
 | nil=>simp_all [q9]
 | cons e es ih =>
   rcases e with ⟨i,v⟩
   have decomp {s w:Nat} (h:w∈q9 ((i,v)::es) s) :
       w∈q9 es s\/∃ q∈q9 es s,s.testBit i=true/\w=q|||v:=by
     simp only [q9] at h
     split at h
     . rename_i b
       rcases List.mem_append.mp h with keep|add
       . exact Or.inl keep
       . obtain ⟨q,m,rfl⟩:=List.mem_map.mp add
         exact Or.inr ⟨q,m,b,rfl⟩
     . exact Or.inl h
   rcases decomp hx with keep|⟨u,mu,hu,rfl⟩
   . rcases decomp hy with keepY|⟨w,mw,hw,rfl⟩
     . exact y5 _ (ih keep keepY)
     . rw [<- Nat.or_assoc]
       exact v5 (by simp [Nat.testBit_or,hw]) (ih keep mw)
   . rcases decomp hy with keepY|⟨w,mw,hw,rfl⟩
     . have e:(u|||v)|||y=(u|||y)|||v:=by ac_rfl
       rw [e];exact v5 (by simp [Nat.testBit_or,hu]) (ih mu keepY)
     . have e:(u|||v)|||(w|||v)=(u|||w)|||(v|||v):=by ac_rfl
       rw [e,Nat.or_self];exact v5 (by simp [Nat.testBit_or,hu]) (ih mu mw)
end Q8
namespace Q8
theorem aI {os:List wC} {i v f:Nat} (mem:(i,v)∈os)
   (hf:f.testBit i=true):v∈q9 os f:=by
 induction os with
 | nil=>simp at mem
 | cons e rest ih =>
   rcases List.mem_cons.mp mem with eq|old
   . subst e
     simpa using v5 (es:=rest) (v:=v) hf (w9 rest f)
   . exact y5 _ (ih old)
theorem y4 {os:List wC} {i v f w:Nat} (mem:(i,v)∈os)
   (hf:f.testBit i=true) (hw:w∈q9 os f):w|||v∈q9 os f:=by simpa using yZ os hw (aI mem hf)
end Q8
namespace Q8
def q4 (project:Nat->Nat) (bg:List wC) (f:Nat):List Nat :=
 ((q9 bg f).map (fun x=>project f|||x)).dedup
def pool (project:Nat->Nat) (rows:List w3) (bg:List wC) (built:List Nat):List Nat :=
 (0::built++rows.flatMap (fun (a,b) =>
  (q4 project bg a).flatMap fun x=>(q4 project bg b).map fun y=>x&&&y)).dedup
theorem yG (p rows os bs):0∈pool p rows os bs:=by simp [pool]
theorem yN {p rows os bs v} (h:v∈bs):v∈pool p rows os bs:=by simp [pool,h]
theorem wU {p rows os bs a b x y} (h:(a,b)∈rows)
   (ha:x∈q4 p os a) (hb:y∈q4 p os b):x&&&y∈pool p rows os bs:=by apply List.mem_dedup.mpr;apply List.mem_cons_of_mem;apply List.mem_append_right;exact List.mem_flatMap.mpr ⟨(a,b),h,List.mem_flatMap.mpr ⟨x,ha,List.mem_map.mpr ⟨y,hb,rfl⟩⟩⟩
end Q8
namespace Q8
structure fo where
 bg:List wC
 built:List Nat
def q6 (p:Nat->Nat) (rows:List w3) (s:fo) (foot word:Nat):Prop :=
 if foot=0 then word∈pool p rows s.bg s.built else word∈q4 p s.bg foot
inductive Step (p:Nat->Nat) (n:Nat) (rows:List w3) (ext:Option Nat):fo->fo->Prop where
 | gk {s x y} (op:Bool):x∈pool p rows s.bg s.built →
   y∈pool p rows s.bg s.built →
   (if op then x|||y else x&&&y)∉pool p rows s.bg s.built →
   Step p n rows ext s ⟨s.bg,(if op then x|||y else x&&&y)::s.built⟩
 | inject {s i v} : v∈pool p rows s.bg s.built->v≠0->i < n →
   (i,v)∉s.bg->Step p n rows ext s ⟨(i,v)::s.bg,s.built⟩
 | mixAnd {s w x bit} : ext=some bit->w∈pool p rows s.bg s.built->w≠0 →
   x∈q4 p s.bg (1<<<bit)->(w&&&x)∉pool p rows s.bg s.built →
   Step p n rows ext s ⟨s.bg,(w&&&x)::s.built⟩
 | sameAnd {s x y bit} : ext=some bit->bit < n →
   x∈q4 p s.bg (1<<<bit)->y∈q4 p s.bg (1<<<bit) →
   (bit,x&&&y)∉s.bg →
   Step p n rows ext s ⟨(bit,x&&&y)::s.bg,s.built⟩
inductive ki (p:Nat->Nat) (n:Nat) (rows:List w3) (ext:Option Nat):fo->Nat->Prop where
 | start:ki p n rows ext ⟨[],[]⟩ 0
 | advance {a b cost} : ki p n rows ext a cost->Step p n rows ext a b →
   ki p n rows ext b (cost+1)
theorem vP {p es f x} (e:wC) (h:x∈q4 p es f) :
   x∈q4 p (e::es) f:=by obtain ⟨q,m,rfl⟩:=List.mem_map.mp (List.mem_dedup.mp h);exact List.mem_dedup.mpr (List.mem_map.mpr ⟨q,y5 _ m,rfl⟩)
theorem yH {p rows} {o1 o2 : List wC} {b1 b2 : List Nat} {v:Nat}
 (bs:∀ x∈b1,x∈b2)
 (os:∀ f x,x∈q4 p o1 f->x∈q4 p o2 f)
   (h:v∈pool p rows o1 b1):v∈pool p rows o2 b2:=by
 rcases List.mem_cons.mp (List.mem_dedup.mp h) with rfl|h
 . exact yG _ _ _ _
 rcases List.mem_append.mp h with old|h
 . exact yN (bs _ old)
 obtain ⟨⟨a,b⟩,m,h⟩:=List.mem_flatMap.mp h;obtain ⟨x,mx,h⟩:=List.mem_flatMap.mp h;obtain ⟨y,my,rfl⟩:=List.mem_map.mp h;exact wU m (os _ _ mx) (os _ _ my)
theorem Step.keeps {p n rows ext s s' f v} (h:Step p n rows ext s s') :
   q6 p rows s f v->q6 p rows s' f v:=by
 cases h with
 | gk _ _ _ _ =>
   by_cases z : f = 0 <;> simp only [q6,z,ite_true,ite_false]
   . exact yH (fun _ m=>List.mem_cons_of_mem _ m) (fun _ _ m=>m)
   . exact id
 | inject _ _ _ _ =>
   by_cases z : f = 0 <;> simp only [q6,z,ite_true,ite_false]
   . exact yH (fun _ m=>m) (fun _ _ m=>vP _ m)
   . exact vP _
 | mixAnd _ _ _ _ _ =>
   by_cases z : f = 0 <;> simp only [q6,z,ite_true,ite_false]
   . exact yH (fun _ m=>List.mem_cons_of_mem _ m) (fun _ _ m=>m)
   . exact id
 | sameAnd _ _ _ _ _ =>
   by_cases z : f = 0 <;> simp only [q6,z,ite_true,ite_false]
   . exact yH (fun _ m=>m) (fun _ _ m=>vP _ m)
   . exact vP _
def Update (p:Nat->Nat) (n:Nat) (rows:List w3) (ext:Option Nat) (s s':fo) (charge:Prop):Prop :=
 s'=s\/charge/\Step p n rows ext s s'
theorem cU {p:Nat->Nat} {s:fo} {a b x y}
   (morph:p (a|||b)=p a|||p b)
   (hx:x∈q4 p s.bg a) (hy:y∈q4 p s.bg b) :
   x|||y∈q4 p s.bg (a|||b):=by
 obtain ⟨u,mu,rfl⟩:=List.mem_map.mp (List.mem_dedup.mp hx);obtain ⟨v,mv,rfl⟩:=List.mem_map.mp (List.mem_dedup.mp hy);apply List.mem_dedup.mpr
 refine List.mem_map.mpr ⟨u|||v,yZ _ mu mv,?_⟩
 rw [morph]
 ac_rfl
theorem bN {p n rows ext} {s:fo} {x y:Nat} (op:Bool)
 (hx:x∈pool p rows s.bg s.built) (hy:y∈pool p rows s.bg s.built) :
   let z:=if op then x|||y else x&&&y
   ∃ s',Update p n rows ext s s' (x≠0/\y≠0)/\z∈pool p rows s'.bg s'.built:=by
 dsimp only
 by_cases keep : (if op then x ||| y else x &&& y) ∈ pool p rows s.bg s.built
 . exact ⟨s,Or.inl rfl,keep⟩
 have charge:x≠0/\y≠0:=by
   have zz:=yG p rows s.bg s.built
   constructor
   . intro eq;subst x;cases op <;> simp_all
   . intro eq;subst y;cases op <;> simp_all
 exact ⟨_,Or.inr ⟨charge,.gk op hx hy keep⟩,yN (List.mem_cons_self ..)⟩
theorem aY {p n rows ext} {s:fo} {f x y i:Nat}
 (ix:i < n) (hf:f.testBit i=true)
 (hx:x∈q4 p s.bg f) (hy:y∈pool p rows s.bg s.built) :
   ∃ s',Update p n rows ext s s' (y≠0)/\x|||y∈q4 p s'.bg f:=by
 by_cases z : y = 0
 . exact ⟨s,Or.inl rfl,by simpa [z] using hx⟩
 obtain ⟨q,mq,rfl⟩:=List.mem_map.mp (List.mem_dedup.mp hx)
 by_cases old : (i,y) ∈ s.bg
 . refine ⟨s,Or.inl rfl,List.mem_dedup.mpr (List.mem_map.mpr ⟨q|||y,y4 old hf mq,?_⟩)⟩
   exact (Nat.or_assoc ..).symm
 . refine ⟨_,Or.inr ⟨z,.inject hy z ix old⟩,List.mem_dedup.mpr (List.mem_map.mpr
     ⟨q|||y,v5 hf mq,?_⟩)⟩
   exact (Nat.or_assoc ..).symm
theorem zT (a u v:Nat):a|||((a|||u)&&&(a|||v))=(a|||u)&&&(a|||v):=by
 apply Nat.eq_of_testBit_eq;intro i;simp only [Nat.testBit_or,Nat.testBit_and]
 cases a.testBit i <;> cases u.testBit i <;> cases v.testBit i <;> rfl
theorem zP (bit:Nat):(1<<<bit).testBit bit=true:=by simp [Nat.testBit_shiftLeft]
theorem bI {p n rows ext} {s:fo} {w x bit:Nat}
 (hext:ext=some bit) (hw:w∈pool p rows s.bg s.built)
 (hx:x∈q4 p s.bg (1<<<bit)) :
   ∃ s',Update p n rows ext s s' (w≠0)/\(w&&&x)∈pool p rows s'.bg s'.built:=by
 by_cases z : w = 0
 . exact ⟨s,Or.inl rfl,by simpa [z] using yG p rows s.bg s.built⟩
 by_cases keep : (w &&& x) ∈ pool p rows s.bg s.built
 . exact ⟨s,Or.inl rfl,keep⟩
 exact ⟨_,Or.inr ⟨z,.mixAnd hext hw z hx keep⟩,yN (List.mem_cons_self ..)⟩
theorem aV {p n rows ext} {s:fo} {x y bit:Nat}
 (hext:ext=some bit) (hbit:bit < n)
 (hx:x∈q4 p s.bg (1<<<bit)) (hy:y∈q4 p s.bg (1<<<bit)) :
   ∃ s',Update p n rows ext s s' True/\(x&&&y)∈q4 p s'.bg (1<<<bit):=by
 obtain ⟨u,_,rfl⟩:=List.mem_map.mp (List.mem_dedup.mp hx);obtain ⟨v,_,rfl⟩:=List.mem_map.mp (List.mem_dedup.mp hy)
 have heq:p (1<<<bit)|||(0|||((p (1<<<bit)|||u)&&&(p (1<<<bit)|||v))) =
     (p (1<<<bit)|||u)&&&(p (1<<<bit)|||v):=by
   rw [Nat.zero_or,zT]
 by_cases old : (bit,(p (1 <<< bit) ||| u) &&& (p (1 <<< bit) ||| v)) ∈ s.bg
 . refine ⟨s,Or.inl rfl,List.mem_dedup.mpr (List.mem_map.mpr
     ⟨0|||((p (1<<<bit)|||u)&&&(p (1<<<bit)|||v)),
      y4 old (zP bit) (w9 _ _),heq⟩)⟩
 . refine ⟨_,Or.inr ⟨trivial,.sameAnd hext hbit hx hy old⟩,List.mem_dedup.mpr (List.mem_map.mpr
     ⟨0|||((p (1<<<bit)|||u)&&&(p (1<<<bit)|||v)),
      v5 (zP bit) (w9 _ _),heq⟩)⟩
end Q8
namespace Q8
open Finset
theorem cR {N:Nat} (p:Nat->Nat) (n:Nat) (rows:List w3) (ext:Option Nat)
 (foot word:Fin N->Nat) (charged:Finset (Fin N))
 (advance:∀ w (s:fo),(∀ j < w,q6 p rows s (foot j) (word j)) →
 ∃ s',Update p n rows ext s s' (w∈charged)/\q6 p rows s' (foot w) (word w)) :
 ∃ s k,ki p n rows ext s k/\k ≤ charged.card ∧
     ∀ w,q6 p rows s (foot w) (word w):=by
 classical
 have through (t:Nat) (ht:t<=N) :
     ∃ (s:fo) (spent:Finset (Fin N)),ki p n rows ext s spent.card/\spent⊆charged ∧
       (∀ j∈spent,j.val < t)/\∀ w:Fin N,w.val < t->q6 p rows s (foot w) (word w):=by
   induction t with
   | zero =>
     exact ⟨⟨[],[]⟩,∅,by simpa using (ki.start (p:=p) (n:=n) (rows:=rows) (ext:=ext)),
       empty_subset _,by simp,by simp⟩
   | succ t ih =>
     let w:Fin N:=⟨t,by omega⟩
     obtain ⟨s,spent,path,subset,before,prior⟩:=ih (by omega)
     obtain ⟨s',update,hw⟩:=advance w s (fun j lt=>prior j lt)
     have extend (pres:∀ j:Fin N,j.val < t->q6 p rows s' (foot j) (word j)) :
         ∀ j:Fin N,j.val < t+1->q6 p rows s' (foot j) (word j):=by
       intro j lt
       by_cases e : j = w
       . simpa [e] using hw
       . apply pres j
         have ne:j.val≠t:=fun eq=>e (Fin.ext eq)
         omega
     rcases update with rfl|⟨paid,step⟩
     . exact ⟨_,spent,path,subset,fun j hj=>(before j hj).trans (Nat.lt_succ_self _),extend prior⟩
     . have newWire:w∉spent:=fun hw=>Nat.lt_irrefl t (before w hw)
       refine ⟨s',insert w spent,by rw [card_insert_of_notMem newWire];exact .advance path step,
         insert_subset paid subset,?_,extend (fun j hj=>step.keeps (prior j hj))⟩
       intro j hj
       rcases mem_insert.mp hj with rfl|old
       . exact Nat.lt_succ_self _
       . exact (before j old).trans (Nat.lt_succ_self _)
 obtain ⟨s,spent,path,subset,_,done⟩:=through N le_rfl
 exact ⟨s,spent.card,path,card_le_card subset,fun w=>done w w.isLt⟩
end Q8
namespace Q8
def q5 (cells:List Nat) (w:Nat):Nat :=
 match cells with
 | []=>0
 | b::bs=>(if w.testBit b then 1 else 0)+2*q5 bs w
theorem z4 (cells:List Nat):q5 cells 0=0:=by
 induction cells with
 | nil=>rfl
 | cons b bs ih=>simp [q5,ih]
theorem qP (x y i:Nat) (hx:x<=1) :
   (x+2*y).testBit i=match i with | 0=>decide (x=1) | k+1=>y.testBit k:=by
 cases i with
 | zero =>
   have hmod:(x+2*y) % 2=x:=by omega
   rw [Nat.testBit_zero,hmod]
 | succ k =>
   rw [Nat.testBit_succ]
   have hdiv:(x+2*y) / 2=y:=by omega
   rw [hdiv]
theorem a7 (cells:List Nat) (a b:Nat) :
   q5 cells (a|||b)=q5 cells a|||q5 cells b:=by
 induction cells with
 | nil=>simp [q5]
 | cons c cs ih =>
   apply Nat.eq_of_testBit_eq;intro i;simp only [q5,Nat.testBit_or,ih]
   rw [qP _ _ _ (by split <;> omega),
       qP _ _ _ (by split <;> omega),
       qP _ _ _ (by split <;> omega)]
   cases i with
   | zero => cases a.testBit c <;> cases b.testBit c <;> rfl
   | succ k=>simp [Nat.testBit_or]
theorem zL (cells:List Nat) (a b:Nat) :
   q5 cells (a&&&b)=q5 cells a&&&q5 cells b:=by
 induction cells with
 | nil=>simp [q5]
 | cons c cs ih =>
   apply Nat.eq_of_testBit_eq;intro i;simp only [q5,Nat.testBit_and,ih]
   rw [qP _ _ _ (by split <;> omega),
       qP _ _ _ (by split <;> omega),
       qP _ _ _ (by split <;> omega)]
   cases i with
   | zero => cases a.testBit c <;> cases b.testBit c <;> rfl
   | succ k=>simp [Nat.testBit_and]
theorem qW (a z:Nat):(1<<<a).testBit z=decide (a=z):=by rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
theorem vD {k x i:Nat} (hx:x < 2 ^ k) (hi:k<=i) :
   x.testBit i=false:=by exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi))
def zH (rows:List w3):List Nat :=
 (rows.flatMap fun r=>[r.1,r.2]).dedup
def q0 (rows:List w3) (ext:Option Nat):List Nat :=
 match ext with
 | none=>zH rows
 | some bit=>(1<<<bit)::zH rows
theorem qL {rows:List w3} {ext:Option Nat} {a b:Nat} (h:(a,b)∈rows) :
   a∈q0 rows ext:=by
 have hm:a∈zH rows:=List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨(a,b),h,by simp⟩)
 cases ext with
 | none=>exact hm
 | some bit=>exact List.mem_cons_of_mem _ hm
theorem qK {rows:List w3} {ext:Option Nat} {a b:Nat} (h:(a,b)∈rows) :
   b∈q0 rows ext:=by
 have hm:b∈zH rows:=List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨(a,b),h,by simp⟩)
 cases ext with
 | none=>exact hm
 | some bit=>exact List.mem_cons_of_mem _ hm
theorem qO {rows:List w3} {bit:Nat} :
 (1<<<bit)∈q0 rows (some bit):=List.mem_cons_self ..
def yF (xs:List Nat) (acc:Nat):Nat :=
 xs.foldl (fun m x=>m|||(1<<<x)) acc
theorem zB {xs:List Nat} {acc z:Nat} :
   (yF xs acc).testBit z=true↔z∈xs\/acc.testBit z=true:=by
 induction xs generalizing acc with
 | nil=>simp [yF]
 | cons h t ih =>
   simp only [yF,List.foldl_cons]
   rw [show t.foldl (fun m x=>m|||(1<<<x)) (acc|||(1<<<h))=yF t (acc|||(1<<<h)) from rfl]
   rw [ih,Nat.testBit_or,Bool.or_eq_true,qW,decide_eq_true_eq]
   constructor
   . rintro (ht|(ha|rfl))
     . exact Or.inl (List.mem_cons_of_mem _ ht)
     . exact Or.inr ha
     . exact Or.inl (List.mem_cons_self ..)
   . rintro (hm|ha)
     . rcases List.mem_cons.mp hm with rfl|ht
       . exact Or.inr (Or.inr rfl)
       . exact Or.inl ht
     . exact Or.inr (Or.inl ha)
def v4 (xs:List Nat):Nat:=yF xs 0
theorem bA {xs:List Nat} {z:Nat} :
   (v4 xs).testBit z=true↔z∈xs:=by simp [v4,zB]
abbrev X3:=Nat×List Nat
def qR (p:Nat->Nat) (rows:List w3) (ext:Option Nat) (s:fo):X3 :=
 (v4 (pool p rows s.bg s.built),
  (q0 rows ext).map fun f=>v4 (q4 p s.bg f))
def q1 : List Nat->List Nat->Nat->Nat
 | f::fs,w::ws,k=>if f==k then w else q1 fs ws k
 | _,_,_=>0
theorem qH (fs:List Nat) (g:Nat->Nat) {k:Nat} (hk:k∈fs) :
   q1 fs (fs.map g) k=g k:=by
 induction fs with
 | nil=>simp at hk
 | cons f rest ih =>
   simp only [List.map_cons,q1]
   by_cases e : f = k
   . subst e;simp
   . simp only [beq_eq_false_iff_ne.mpr e,Bool.false_eq_true,ite_false]
     rcases List.mem_cons.mp hk with rfl|hk'
     . exact absurd rfl e
     . exact ih hk'
def wN (a:X3) (v:Nat):X3 :=
 (a.1|||(1<<<v),a.2)
def q2 (width m:Nat):List Nat :=
 (List.range width).filter m.testBit
theorem bp {width m x:Nat} :
   x∈q2 width m↔x < width/\m.testBit x=true:=by simp [q2]
def w5 (xs:List Nat) (v acc:Nat):Nat :=
 xs.foldl (fun a x=>a|||(1<<<(x|||v))) acc
theorem wI {xs:List Nat} {v acc z:Nat} :
 (w5 xs v acc).testBit z=true ↔
     (∃ x∈xs,x|||v=z)\/acc.testBit z=true:=by
 induction xs generalizing acc with
 | nil=>simp [w5]
 | cons h t ih =>
   simp only [w5,List.foldl_cons]
   rw [show t.foldl (fun a x=>a|||(1<<<(x|||v))) (acc|||(1<<<(h|||v))) =
     w5 t v (acc|||(1<<<(h|||v))) from rfl]
   rw [ih,Nat.testBit_or,Bool.or_eq_true,qW,decide_eq_true_eq]
   constructor
   . rintro (⟨x,hx,rfl⟩|(hz|heq))
     . exact Or.inl ⟨x,List.mem_cons_of_mem _ hx,rfl⟩
     . exact Or.inr hz
     . exact Or.inl ⟨h,List.mem_cons_self ..,heq⟩
   . rintro (⟨x,hx,rfl⟩|hz)
     . rcases List.mem_cons.mp hx with rfl|hx'
       . exact Or.inr (Or.inr rfl)
       . exact Or.inl ⟨x,hx',rfl⟩
     . exact Or.inr (Or.inl hz)
def qX (width m v:Nat):Nat :=
 w5 (q2 width m) v m
def qU (ys:List Nat) (x acc:Nat):Nat :=
 ys.foldl (fun a y=>a|||(1<<<(x&&&y))) acc
theorem yR {ys:List Nat} {x acc z:Nat} :
 (qU ys x acc).testBit z=true ↔
     (∃ y∈ys,x&&&y=z)\/acc.testBit z=true:=by
 induction ys generalizing acc with
 | nil=>simp [qU]
 | cons h t ih =>
   simp only [qU,List.foldl_cons]
   rw [show t.foldl (fun a y=>a|||(1<<<(x&&&y))) (acc|||(1<<<(x&&&h))) =
     qU t x (acc|||(1<<<(x&&&h))) from rfl]
   rw [ih,Nat.testBit_or,Bool.or_eq_true,qW,decide_eq_true_eq]
   constructor
   . rintro (⟨y,hy,rfl⟩|(hz|heq))
     . exact Or.inl ⟨y,List.mem_cons_of_mem _ hy,rfl⟩
     . exact Or.inr hz
     . exact Or.inl ⟨h,List.mem_cons_self ..,heq⟩
   . rintro (⟨y,hy,rfl⟩|hz)
     . rcases List.mem_cons.mp hy with rfl|hy'
       . exact Or.inr (Or.inr rfl)
       . exact Or.inl ⟨y,hy',rfl⟩
     . exact Or.inr (Or.inl hz)
def qD (xs ys:List Nat) (acc:Nat):Nat :=
 xs.foldl (fun a x=>qU ys x a) acc
theorem fn {xs ys:List Nat} {acc z:Nat} :
 (qD xs ys acc).testBit z=true ↔
     (∃ x∈xs,∃ y∈ys,x&&&y=z)\/acc.testBit z=true:=by
 induction xs generalizing acc with
 | nil=>simp [qD]
 | cons h t ih =>
   simp only [qD,List.foldl_cons]
   rw [show t.foldl (fun a x=>qU ys x a) (qU ys h acc) =
     qD t ys (qU ys h acc) from rfl]
   rw [ih,yR]
   constructor
   . rintro (⟨x,hx,hy⟩|(⟨y,hy,rfl⟩|hz))
     . exact Or.inl ⟨x,List.mem_cons_of_mem _ hx,hy⟩
     . exact Or.inl ⟨h,List.mem_cons_self ..,y,hy,rfl⟩
     . exact Or.inr hz
   . rintro (⟨x,hx,y,hy,rfl⟩|hz)
     . rcases List.mem_cons.mp hx with rfl|hx'
       . exact Or.inr (Or.inl ⟨y,hy,rfl⟩)
       . exact Or.inl ⟨x,hx',y,hy,rfl⟩
     . exact Or.inr (Or.inr hz)
def wK (width i:Nat) (sides:List Nat) (wides:List Nat) (rs:List w3) (acc:Nat):Nat :=
 rs.foldl (fun a r =>
   if r.1.testBit i||r.2.testBit i then
     qD (q2 width (q1 sides wides r.1))
                   (q2 width (q1 sides wides r.2)) a
   else a) acc
theorem v3 {width i:Nat} {sides wides:List Nat} {rs:List w3} {acc z:Nat} :
 (wK width i sides wides rs acc).testBit z=true ↔
 (∃ r∈rs,(r.1.testBit i=true\/r.2.testBit i=true) ∧
 ∃ x < width,(q1 sides wides r.1).testBit x=true ∧
 ∃ y < width,(q1 sides wides r.2).testBit y=true/\x&&&y=z) ∨
     acc.testBit z=true:=by
 induction rs generalizing acc with
 | nil=>simp [wK]
 | cons h t ih =>
   simp only [wK,List.foldl_cons]
   let nxt:=if h.1.testBit i||h.2.testBit i then
     qD (q2 width (q1 sides wides h.1))
                   (q2 width (q1 sides wides h.2)) acc else acc
   rw [show t.foldl (fun a r =>
       if r.1.testBit i||r.2.testBit i then
         qD (q2 width (q1 sides wides r.1))
                       (q2 width (q1 sides wides r.2)) a
       else a) nxt=wK width i sides wides t nxt from rfl]
   rw [ih]
   by_cases htch : (h.1.testBit i || h.2.testBit i) = true
   . have hnxt:nxt.testBit z=true ↔
         (∃ x < width,(q1 sides wides h.1).testBit x=true ∧
          ∃ y < width,(q1 sides wides h.2).testBit y=true/\x&&&y=z) ∨
         acc.testBit z=true:=by
       simp only [nxt,htch,ite_true,fn,bp]
       constructor
       . rintro (⟨x,⟨hx,hmx⟩,y,⟨hy,hmy⟩,rfl⟩|hz)
         . exact Or.inl ⟨x,hx,hmx,y,hy,hmy,rfl⟩
         . exact Or.inr hz
       . rintro (⟨x,hx,hmx,y,hy,hmy,rfl⟩|hz)
         . exact Or.inl ⟨x,⟨hx,hmx⟩,y,⟨hy,hmy⟩,rfl⟩
         . exact Or.inr hz
     rw [hnxt];have htch':h.1.testBit i=true\/h.2.testBit i=true:=Bool.or_eq_true_iff.mp htch;simp only [List.mem_cons]
     constructor
     . rintro (⟨r,hr,hrest⟩|(⟨x,hx,hmx,y,hy,hmy,rfl⟩|hz))
       . exact Or.inl ⟨r,Or.inr hr,hrest⟩
       . exact Or.inl ⟨h,Or.inl rfl,htch',x,hx,hmx,y,hy,hmy,rfl⟩
       . exact Or.inr hz
     . rintro (⟨r,rfl|hr,_,x,hx,hmx,y,hy,hmy,rfl⟩|hz)
       . exact Or.inr (Or.inl ⟨x,hx,hmx,y,hy,hmy,rfl⟩)
       . exact Or.inl ⟨r,hr,‹_›,x,hx,hmx,y,hy,hmy,rfl⟩
       . exact Or.inr (Or.inr hz)
   . have hnxt:nxt=acc:=by simp [nxt,htch]
     rw [hnxt];simp only [List.mem_cons]
     constructor
     . rintro (⟨r,hr,hrest⟩|hz)
       . exact Or.inl ⟨r,Or.inr hr,hrest⟩
       . exact Or.inr hz
     . rintro (⟨r,rfl|hr,hbi,hrest⟩|hz)
       . exact absurd (Bool.or_eq_true_iff.mpr hbi) htch
       . exact Or.inl ⟨r,hr,hbi,hrest⟩
       . exact Or.inr hz
def vO (width:Nat) (sides:List Nat) (rows:List w3) (a:X3) (i v:Nat):X3 :=
 let wides':=(sides.zip a.2).map fun fw =>
  if fw.1.testBit i then qX width fw.2 v else fw.2
 (wK width i sides wides' rows a.1,wides')
theorem v9 {p:Nat->Nat} {os:List wC} {i v f z:Nat} :
 z∈q4 p ((i,v)::os) f ↔
     z∈q4 p os f\/(f.testBit i=true/\∃ x∈q4 p os f,z=x|||v):=by
 simp only [q4,List.mem_dedup,List.mem_map,q9]
 split
 . rename_i hbit
   constructor
   . rintro ⟨q,hq,rfl⟩
     rcases List.mem_append.mp hq with h1|h2
     . exact Or.inl ⟨q,h1,rfl⟩
     . rcases List.mem_map.mp h2 with ⟨q',hq',rfl⟩
       exact Or.inr ⟨hbit,p f|||q',⟨q',hq',rfl⟩,(Nat.or_assoc ..).symm⟩
   . rintro (⟨q,hq,rfl⟩|⟨_,x,⟨q,hq,rfl⟩,rfl⟩)
     . exact ⟨q,List.mem_append_left _ hq,rfl⟩
     . exact ⟨q|||v,List.mem_append_right _ (List.mem_map.mpr ⟨q,hq,rfl⟩),(Nat.or_assoc ..).symm⟩
 . rename_i hbit
   simp [hbit]
theorem wW {p:Nat->Nat} {rows:List w3} {ext:Option Nat} {s:fo} {v:Nat} :
   qR p rows ext ⟨s.bg,v::s.built⟩=wN (qR p rows ext s) v:=by
 unfold qR wN
 congr 1
 apply Nat.eq_of_testBit_eq;intro z;apply Bool.eq_iff_iff.mpr;rw [bA,Nat.testBit_or,Bool.or_eq_true,bA,qW,decide_eq_true_eq];simp only [pool,List.mem_dedup,List.mem_cons,List.mem_append,eq_comm]
 tauto
theorem yK {α β γ : Type} (xs:List α) (f : α -> β) (g : α × β -> γ) :
   (xs.zip (xs.map f)).map g=xs.map (fun x=>g (x,f x)):=by
 induction xs with
 | nil=>rfl
 | cons x rest ih=>simp [ih]
theorem y0 {k x y:Nat} (hx:x < 2 ^ k) (hy:y < 2 ^ k):x|||y < 2 ^ k:=by apply Nat.lt_pow_two_of_testBit;intro i hi;rw [Nat.testBit_or,vD hx hi,vD hy hi];rfl
theorem qJ {k x y:Nat} (hx:x < 2 ^ k):x&&&y < 2 ^ k :=
 Nat.lt_of_le_of_lt Nat.and_le_left hx
theorem yD {p:Nat->Nat} {rows:List w3} {ext:Option Nat} {s:fo} {i v width:Nat}
 (hbnd:∀ f∈q0 rows ext,∀ x∈q4 p s.bg f,x < width)
 (hbnd':∀ f∈q0 rows ext,∀ x∈q4 p ((i,v)::s.bg) f,x < width) :
   qR p rows ext ⟨(i,v)::s.bg,s.built⟩=vO width (q0 rows ext) rows (qR p rows ext s) i v:=by
 have hw:∀ f∈q0 rows ext,v4 (q4 p ((i,v)::s.bg) f) =
     if f.testBit i then qX width (v4 (q4 p s.bg f)) v
     else v4 (q4 p s.bg f):=by
   intro f hf;apply Nat.eq_of_testBit_eq;intro z;apply Bool.eq_iff_iff.mpr;rw [bA,v9]
   split
   . rename_i hbit
     rw [qX,wI,bA];simp only [bp,bA,hbit,true_and]
     constructor
     . rintro (h1|⟨x,hx,rfl⟩)
       . exact Or.inr h1
       . exact Or.inl ⟨x,⟨hbnd f hf x hx,hx⟩,rfl⟩
     . rintro (⟨x,⟨_,hx⟩,rfl⟩|h1)
       . exact Or.inr ⟨x,hx,rfl⟩
       . exact Or.inl h1
   . rename_i hbit
     rw [bA];simp [hbit]
 unfold qR vO;dsimp only
 have h2 : (q0 rows ext).map (fun f=>v4 (q4 p ((i,v)::s.bg) f)) =
     ((q0 rows ext).zip ((q0 rows ext).map fun f=>v4 (q4 p s.bg f))).map fun fw =>
       if fw.1.testBit i then qX width fw.2 v else fw.2:=by
   rw [yK];exact List.map_congr_left hw
 refine Prod.ext ?_ h2
 rw [<- h2];apply Nat.eq_of_testBit_eq;intro z;apply Bool.eq_iff_iff.mpr;rw [bA,v3,bA]
 constructor
 . intro hz
   simp only [pool,List.mem_dedup,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_map] at hz
   rcases hz with (rfl|hbuilt)|⟨⟨a,b⟩,hmem,x,hx,y,hy,rfl⟩
   . exact Or.inr (yG _ _ _ _)
   . exact Or.inr (yN hbuilt)
   . by_cases htch : a.testBit i = true \/ b.testBit i = true
     . left
       refine ⟨(a,b),hmem,htch,x,hbnd' a (qL hmem) x hx,?_,
               y,hbnd' b (qK hmem) y hy,?_,rfl⟩
       . rw [qH _ _ (qL hmem),bA];exact hx
       . rw [qH _ _ (qK hmem),bA];exact hy
     . right
       have ha0 : a.testBit i = false :=by cases h : a.testBit i <;> simp_all
       have hb0 : b.testBit i = false :=by cases h : b.testBit i <;> simp_all
       have hx':x∈q4 p s.bg a:=by simpa [v9,ha0] using hx
       have hy':y∈q4 p s.bg b:=by simpa [v9,hb0] using hy
       exact wU hmem hx' hy'
 . intro hz
   rcases hz with ⟨⟨a,b⟩,hmem,_,x,_,hx,y,_,hy,rfl⟩|hold
   . rw [qH _ _ (qL hmem),bA] at hx
     rw [qH _ _ (qK hmem),bA] at hy;exact wU hmem hx hy
   . exact yH (fun _ m=>m) (fun _ _ m=>vP _ m) hold
def bS (a:X3):Nat :=
 (a.2.foldl (fun h x=>h*17+x) a.1) % 31
def qY (buckets:List (List X3)) (a:X3):Bool :=
 (buckets.getD (bS a) []).contains a
theorem qB {buckets:List (List X3)} {a:X3}
   (h:qY buckets a=true):a∈buckets.flatten:=by
 have hm:a∈buckets.getD (bS a) []:=List.contains_iff_mem.mp h
 by_cases hlt : bS a < buckets.length
 . rw [List.getD_eq_getElem _ _ hlt] at hm
   exact List.mem_flatten.mpr ⟨buckets[bS a],List.getElem_mem hlt,hm⟩
 . rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hm
   simp at hm
def vJ (width:Nat) (aSIs sides:List Nat) (rows:List w3) (ext:Option Nat) (a:X3) (buckets:List (List X3)):Bool :=
 let ws:=q2 width a.1
 (ws.all fun x=>ws.all fun y =>
   !(x < y) ||
   ((a.1.testBit (x|||y)||qY buckets (wN a (x|||y))) &&
    (a.1.testBit (x&&&y)||qY buckets (wN a (x&&&y))))) &&
 (ws.all fun v =>
   v==0 ||
   aSIs.all fun i =>
     let a':=vO width sides rows a i v
     a'==a||qY buckets a') &&
 (match ext with
  | none=>true
  | some bit =>
    let xs:=q2 width (q1 sides a.2 (1<<<bit))
    (ws.all fun w=>w==0||xs.all fun x =>
      a.1.testBit (w&&&x)||qY buckets (wN a (w&&&x))) &&
    ((q2 width (qD xs xs 0)).all fun z =>
      (z != 0&&a.1.testBit z) ||
      let a':=vO width sides rows a bit z
      a'==a||qY buckets a'))
def cF (s v:Nat):Nat :=
 v4 ((List.range 16).filter fun y=>(y|||v)==s)
def aW (s:Nat):List Nat :=
 (List.range 16).map fun v=>cF s v
theorem aR {n v:Nat} {f:Nat->Nat} (hv:v < n) :
   ((List.range n).map f).getD v 0=f v:=by rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hv];rfl
theorem zV {a b:Nat} :
   (a&&&b)≠0↔∃ y,a.testBit y=true/\b.testBit y=true:=by
 constructor
 . intro hne;by_contra hno
   apply hne;apply Nat.eq_of_testBit_eq;intro y;rw [Nat.testBit_and,Nat.zero_testBit]
   cases ha : a.testBit y
   . rfl
   . cases hb : b.testBit y
     . rfl
     . exact absurd ⟨y,ha,hb⟩ hno
 . rintro ⟨y,ha,hb⟩ heq
   have h:=congrArg (fun n=>n.testBit y) heq
   rw [Nat.testBit_and,ha,hb,Nat.zero_testBit] at h;cases h
def z2 (m:Nat) (mt:List Nat) (v s:Nat):Bool :=
 m.testBit s||((m&&&mt.getD v 0) != 0)
theorem bH {m v s:Nat} (hv:v < 16) :
   z2 m (aW s) v s=(qX 16 m v).testBit s:=by
 apply Bool.eq_iff_iff.mpr;unfold z2 aW cF;rw [aR hv,Bool.or_eq_true,bne_iff_ne,zV,qX,wI];simp only [bA,List.mem_filter,List.mem_range,beq_iff_eq,bp]
 constructor
 . rintro (hm|⟨y,hmy,hy,hyv⟩)
   . exact Or.inr hm
   . exact Or.inl ⟨y,⟨hy,hmy⟩,hyv⟩
 . rintro (⟨y,⟨hy,hmy⟩,hyv⟩|hm)
   . exact Or.inr ⟨y,hmy,hy,hyv⟩
   . exact Or.inl hm
def y7 (sups:List Nat) (t wl wr:Nat):Bool :=
 sups.any fun x=>wl.testBit x&&sups.any fun y=>wr.testBit y&&(x&&&y)==t
theorem mm {width t wl wr:Nat} :
 y7 ((List.range width).filter fun x=>(x&&&t)==t) t wl wr=true ↔
     ∃ x < width,wl.testBit x=true/\∃ y < width,wr.testBit y=true/\x&&&y=t:=by
 unfold y7;simp only [List.any_eq_true,List.mem_filter,List.mem_range,Bool.and_eq_true,beq_iff_eq];constructor
 . rintro ⟨x,⟨hx,_⟩,hl,y,⟨hy,_⟩,hr,hxy⟩;exact ⟨x,hx,hl,y,hy,hr,hxy⟩
 . rintro ⟨x,hx,hl,y,hy,hr,hxy⟩
   have hxt:x&&&t=t:=by
     apply Nat.eq_of_testBit_eq;intro j;rw [<- hxy,Nat.testBit_and,Nat.testBit_and]
     cases x.testBit j <;> cases y.testBit j <;> rfl
   have hyt:y&&&t=t:=by
     apply Nat.eq_of_testBit_eq;intro j;rw [<- hxy,Nat.testBit_and,Nat.testBit_and]
     cases x.testBit j <;> cases y.testBit j <;> rfl
   exact ⟨x,⟨hx,hxt⟩,hl,y,⟨hy,hyt⟩,hr,hxy⟩
def vK (stabs:List (Nat×List Nat)) (t w1 w2 v:Nat) (bL bR:Bool):Bool :=
 stabs.any fun p1 =>
  (if bL then z2 w1 p1.2 v p1.1 else w1.testBit p1.1) &&
  stabs.any fun p2 =>
   (if bR then z2 w2 p2.2 v p2.1 else w2.testBit p2.1) &&
   (p1.1&&&p2.1)==t
theorem zI {sups:List Nat} {t w1 w2 v:Nat} {bL bR:Bool} (hv:v < 16) :
 vK (sups.map fun s=>(s,aW s)) t w1 w2 v bL bR =
 y7 sups t (if bL then qX 16 w1 v else w1)
                        (if bR then qX 16 w2 v else w2):=by
 unfold vK y7;simp only [List.any_map]
 congr 1;funext x
 cases bL <;> cases bR <;> simp [Function.comp_def,bH hv]
def wM (n:Nat) (rows:List w3):List (Nat×Nat×Bool×Bool×Bool) :=
 rows.map fun r =>
  (r.1,r.2,
   (List.range n).any fun i=>r.1.testBit i&&!r.2.testBit i,
   (List.range n).any fun i=>!r.1.testBit i&&r.2.testBit i,
   (List.range n).any fun i=>r.1.testBit i&&r.2.testBit i)
def wE (rows:List w3):Option Nat->List w3
 | none=>[]
 | some bit=>rows.filter fun r=>r.1.testBit bit||r.2.testBit bit
def vH (width n t:Nat) (sups:List Nat) (stabs:List (Nat×List Nat))
 (rInfos:List (Nat×Nat×Bool×Bool×Bool)) (sides:List Nat)
 (rows extRows:List w3) (ext:Option Nat) (a:X3):Bool :=
 let ws:=q2 width a.1
 a.1.testBit t ||
 (ws.any fun x=>ws.any fun y=>x < y&&((x|||y)==t||(x&&&y)==t)) ||
 (if width==16 then
   rInfos.any fun ri =>
     let w1:=q1 sides a.2 ri.1
     let w2:=q1 sides a.2 ri.2.1
     let hL:=ri.2.2.1&&sups.any fun s=>w2.testBit s
     let hR:=ri.2.2.2.1&&sups.any fun s=>w1.testBit s
     let hB:=ri.2.2.2.2
     (hL||hR||hB) &&
     ws.any fun v=>v != 0 &&
       ((hL&&vK stabs t w1 w2 v true false) ||
        (hR&&vK stabs t w1 w2 v false true) ||
        (hB&&vK stabs t w1 w2 v true true))
  else
   ws.any fun v=>v != 0&&(List.range n).any fun i =>
     (vO width sides rows a i v).1.testBit t) ||
 (match ext with
  | none=>false
  | some bit =>
    let xs:=q2 width (q1 sides a.2 (1<<<bit))
    (ws.any fun w=>w != 0&&xs.any fun x=>(w&&&x)==t) ||
    (if width==16 then
      let zs:=(q2 16 (qD xs xs 0)).filter fun z=>z==0||!a.1.testBit z
      !zs.isEmpty &&
      extRows.any fun r =>
        let bL:=r.1.testBit bit
        let bR:=r.2.testBit bit
        let w1:=q1 sides a.2 r.1
        let w2:=q1 sides a.2 r.2
        (bL||sups.any fun s=>w1.testBit s) &&
        (bR||sups.any fun s=>w2.testBit s) &&
        zs.any fun z=>vK stabs t w1 w2 z bL bR
     else
      (q2 width (qD xs xs 0)).any fun z =>
        (z==0||!a.1.testBit z)&&(vO width sides rows a bit z).1.testBit t))
theorem wV {k n:Nat} {p:Nat->Nat} {rows:List w3} {ext:Option Nat}
 (hp:∀ f,p f < 2 ^ k) :
 ∀ {s:fo} {c:Nat},ki p n rows ext s c →
 (∀ x∈pool p rows s.bg s.built,x < 2 ^ k) ∧
     (∀ f,∀ x∈q4 p s.bg f,x < 2 ^ k):=by
 have add_lt:∀ {os:List wC},(∀ e∈os,e.2 < 2 ^ k) →
     ∀ f q,q∈q9 os f->q < 2 ^ k:=by
   intro os
   induction os with
   | nil =>
     intro _ f q hq;simp only [q9,List.mem_singleton] at hq;subst hq;exact Nat.two_pow_pos k
   | cons e rest ih =>
     rcases e with ⟨i,v⟩
     intro hos f q hq;have hv:v < 2 ^ k:=hos (i,v) (List.mem_cons_self ..)
     have hrest:∀ e'∈rest,e'.2 < 2 ^ k:=fun e' he'=>hos e' (List.mem_cons_of_mem _ he')
     simp only [q9] at hq
     split at hq
     . rcases List.mem_append.mp hq with h1|h2
       . exact ih hrest f q h1
       . rcases List.mem_map.mp h2 with ⟨q',hq',rfl⟩;exact y0 (ih hrest f q' hq') hv
     . exact ih hrest f q hq
 have wide_of_offers:∀ {os:List wC},(∀ e∈os,e.2 < 2 ^ k) →
     ∀ f,∀ x∈q4 p os f,x < 2 ^ k:=by
   intro os hos f x hx
   rcases List.mem_map.mp (List.mem_dedup.mp hx) with ⟨q,hq,rfl⟩
   exact y0 (hp f) (add_lt hos f q hq)
 have pool_of:∀ {os:List wC} {bs:List Nat},
     (∀ e∈os,e.2 < 2 ^ k)->(∀ b∈bs,b < 2 ^ k) →
     ∀ x∈pool p rows os bs,x < 2 ^ k:=by
   intro os bs hos hbs x hx;simp only [pool,List.mem_dedup,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_map] at hx
   rcases hx with (rfl|hb)|⟨⟨a,b⟩,_,u,hu,_,_,rfl⟩
   . exact Nat.two_pow_pos k
   . exact hbs x hb
   . exact qJ (wide_of_offers hos a u hu)
 have inv:∀ {s:fo} {c:Nat},ki p n rows ext s c →
     (∀ e∈s.bg,e.2 < 2 ^ k)/\(∀ b∈s.built,b < 2 ^ k):=by
   intro s c path
   induction path with
   | start=>simp
   | @advance a b r prior step ih =>
     rcases ih with ⟨hos,hbs⟩
     cases step with
     | @gk x y op hx hy _ =>
       have hx':=pool_of hos hbs x hx;have hy':=pool_of hos hbs y hy
       refine ⟨hos,fun z hz => ?_⟩
       rcases List.mem_cons.mp hz with rfl|hz'
       . cases op
         . exact qJ hx'
         . exact y0 hx' hy'
       . exact hbs z hz'
     | @inject i v hv _ _ _ =>
       have hv':=pool_of hos hbs v hv
       refine ⟨fun e he => ?_,hbs⟩
       rcases List.mem_cons.mp he with rfl|he'
       . exact hv'
       . exact hos e he'
     | @mixAnd w x bit _ hw _ _ _ =>
       have hw':=pool_of hos hbs w hw
       refine ⟨hos,fun z hz => ?_⟩
       rcases List.mem_cons.mp hz with rfl|hz'
       . exact qJ hw'
       . exact hbs z hz'
     | @sameAnd x y bit _ _ hx _ _ =>
       have hx':=wide_of_offers hos (1<<<bit) x hx
       refine ⟨fun e he => ?_,hbs⟩
       rcases List.mem_cons.mp he with rfl|he'
       . exact qJ hx'
       . exact hos e he'
 intro s c path;obtain ⟨hos,hbs⟩:=inv path;exact ⟨pool_of hos hbs,wide_of_offers hos⟩
theorem yP {k n:Nat} {p:Nat->Nat} {rows:List w3} {ext:Option Nat}
 (hp:∀ f,p f < 2 ^ k) {a b:fo} {c:Nat} (pa:ki p n rows ext a c)
 (hst:Step p n rows ext a b) {buckets:List (List X3)}
 (ha:qR p rows ext a∈buckets.flatten)
 (hok:vJ (2 ^ k) ((List.range n).filter fun i=>(q0 rows ext).any fun f=>f.testBit i) (q0 rows ext) rows ext (qR p rows ext a) buckets=true) :
   qR p rows ext b∈buckets.flatten:=by
 have pb:ki p n rows ext b (c+1) := .advance pa hst;obtain ⟨hpa,hwa⟩:=wV hp pa;obtain ⟨_,hwb⟩:=wV hp pb;unfold vJ at hok;dsimp only at hok;obtain ⟨h12,hext_ok⟩:=Bool.and_eq_true_iff.mp hok;obtain ⟨hcomb,hinj⟩:=Bool.and_eq_true_iff.mp h12
 have hinj_ok:∀ (i v:Nat),v∈q2 (2 ^ k) (qR p rows ext a).1->v≠0->i < n →
     vO (2 ^ k) (q0 rows ext) rows (qR p rows ext a) i v∈buckets.flatten:=by
   intro i v hvm hnz hi
   by_cases hact : (q0 rows ext).any (fun f => f.testBit i) = true
   . have him:i∈(List.range n).filter (fun j=>(q0 rows ext).any fun f=>f.testBit j) :=
       List.mem_filter.mpr ⟨List.mem_range.mpr hi,hact⟩
     have h1:=List.all_eq_true.mp hinj v hvm;have hne:(v==0)=false:=beq_eq_false_iff_ne.mpr hnz;simp only [hne,Bool.false_or] at h1;have h2:=List.all_eq_true.mp h1 i him
     rcases Bool.or_eq_true_iff.mp h2 with hsame|hmem
     . rw [beq_iff_eq.mp hsame];exact ha
     . exact qB hmem
   . have hall_f:∀ f∈q0 rows ext,f.testBit i=false:=fun f hf =>
       Bool.eq_false_iff.mpr fun ht=>hact (List.any_eq_true.mpr ⟨f,hf,ht⟩)
     have heq_a:vO (2 ^ k) (q0 rows ext) rows (qR p rows ext a) i v=qR p rows ext a:=by
       unfold vO qR;dsimp only
       have hw':((q0 rows ext).zip ((q0 rows ext).map fun f=>v4 (q4 p a.bg f))).map
           (fun fw=>if fw.1.testBit i then qX (2 ^ k) fw.2 v else fw.2) =
           (q0 rows ext).map fun f=>v4 (q4 p a.bg f):=by
         rw [yK];apply List.map_congr_left;intro f hf;simp [hall_f f hf]
       refine Prod.ext ?_ hw'
       apply Nat.eq_of_testBit_eq;intro z;apply Bool.eq_iff_iff.mpr;rw [v3];constructor
       . rintro (⟨⟨ra,rb⟩,hrm,hrbi,_⟩|hz)
         . rcases hrbi with h1|h2
           . rw [hall_f ra (qL hrm)] at h1;cases h1
           . rw [hall_f rb (qK hrm)] at h2;cases h2
         . exact hz
       . exact Or.inr
     rw [heq_a];exact ha
 cases hst with
 | @gk x y op hx hy fresh =>
   rw [wW]
   by_cases heq : x = y
   . subst heq;cases op <;> simp_all
   have hxm:x∈q2 (2 ^ k) (qR p rows ext a).1:=bp.mpr ⟨hpa x hx,bA.mpr hx⟩;have hym:y∈q2 (2 ^ k) (qR p rows ext a).1:=bp.mpr ⟨hpa y hy,bA.mpr hy⟩
   have check (u w:Nat) (hum:u∈q2 (2 ^ k) (qR p rows ext a).1)
       (hwm:w∈q2 (2 ^ k) (qR p rows ext a).1) (hlt:u < w)
       (heqv:(if op then u|||w else u&&&w)=(if op then x|||y else x&&&y)) :
       wN (qR p rows ext a) (if op then x|||y else x&&&y)∈buckets.flatten:=by
     have h1:=List.all_eq_true.mp hcomb u hum;have h2:=List.all_eq_true.mp h1 w hwm;simp only [hlt,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h2
     have hnf:(qR p rows ext a).1.testBit (if op then x|||y else x&&&y)=false:=by
       cases hc : (qR p rows ext a).1.testBit (if op then x ||| y else x &&& y)
       . rfl
       . exact absurd (bA.mp hc) fresh
     cases op
     . simp only [Bool.false_eq_true,ite_false] at heqv hnf ⊢
       rw [<- heqv] at hnf ⊢;exact qB (by simpa [hnf] using h2.2)
     . simp only [ite_true] at heqv hnf ⊢
       rw [<- heqv] at hnf ⊢;exact qB (by simpa [hnf] using h2.1)
   rcases Nat.lt_or_gt_of_ne heq with hlt|hgt
   . exact check x y hxm hym hlt rfl
   . exact check y x hym hxm hgt (by cases op <;> simp [Nat.or_comm,Nat.and_comm])
 | @inject i v hv hnz hi _ =>
   rw [yD (fun f _=>hwa f) (fun f _=>hwb f)]
   exact hinj_ok i v (bp.mpr ⟨hpa v hv,bA.mpr hv⟩) hnz hi
 | @mixAnd w x bit hext hw hnz hx fresh =>
   subst hext;rw [wW];obtain ⟨hmix,_⟩:=Bool.and_eq_true_iff.mp hext_ok;have hwm:w∈q2 (2 ^ k) (qR p rows (some bit) a).1:=bp.mpr ⟨hpa w hw,bA.mpr hw⟩
   have hxm:x∈q2 (2 ^ k) (q1 (q0 rows (some bit)) (qR p rows (some bit) a).2 (1<<<bit)):=by
     apply bp.mpr
     refine ⟨hwa (1<<<bit) x hx,?_⟩
     change (q1 (q0 rows (some bit)) ((q0 rows (some bit)).map fun f=>v4 (q4 p a.bg f)) (1<<<bit)).testBit x=true
     rw [qH _ _ qO];exact bA.mpr hx
   have h1:=List.all_eq_true.mp hmix w hwm;have hne:(w==0)=false:=beq_eq_false_iff_ne.mpr hnz;simp only [hne,Bool.false_or] at h1;have h2:=List.all_eq_true.mp h1 x hxm
   have hnf:(qR p rows (some bit) a).1.testBit (w&&&x)=false:=by
     cases hc : (qR p rows (some bit) a).1.testBit (w &&& x)
     . rfl
     . exact absurd (bA.mp hc) fresh
   exact qB (by simpa [hnf] using h2)
 | @sameAnd x y bit hext hbit hx hy _ =>
   subst hext
   rw [yD (fun f _=>hwa f) (fun f _=>hwb f)]
   obtain ⟨_,hsame_ok⟩:=Bool.and_eq_true_iff.mp hext_ok
   have hmem_x:∀ z,z∈q4 p a.bg (1<<<bit) →
       z∈q2 (2 ^ k) (q1 (q0 rows (some bit)) (qR p rows (some bit) a).2 (1<<<bit)):=by
     intro z hz
     apply bp.mpr;refine ⟨hwa (1<<<bit) z hz,?_⟩
     change (q1 (q0 rows (some bit)) ((q0 rows (some bit)).map fun f=>v4 (q4 p a.bg f)) (1<<<bit)).testBit z=true
     rw [qH _ _ qO];exact bA.mpr hz
   have hzm:(x&&&y)∈q2 (2 ^ k) (qD (q2 (2 ^ k) (q1 (q0 rows (some bit)) (qR p rows (some bit) a).2 (1<<<bit))) (q2 (2 ^ k) (q1 (q0 rows (some bit)) (qR p rows (some bit) a).2 (1<<<bit))) 0) :=
     bp.mpr ⟨qJ (hwa (1<<<bit) x hx),fn.mpr (Or.inl ⟨x,hmem_x x hx,y,hmem_x y hy,rfl⟩)⟩
   have h2:=List.all_eq_true.mp hsame_ok (x&&&y) hzm
   rcases Bool.or_eq_true_iff.mp h2 with hskip|hrest
   . obtain ⟨hnz,htb⟩:=Bool.and_eq_true_iff.mp hskip
     have hnz':(x&&&y)≠0:=by simpa using hnz
     exact hinj_ok bit (x&&&y) (bp.mpr ⟨qJ (hwa (1<<<bit) x hx),htb⟩) hnz' hbit
   . rcases Bool.or_eq_true_iff.mp hrest with hsame|hmem
     . rw [beq_iff_eq.mp hsame];exact ha
     . exact qB hmem
theorem zD {k n t:Nat} {p:Nat->Nat} {rows:List w3} {ext:Option Nat}
 (hp:∀ f,p f < 2 ^ k) {a b:fo} {c:Nat} (pa:ki p n rows ext a c)
 (hst:Step p n rows ext a b) (hit:t∈pool p rows b.bg b.built) :
   vH (2 ^ k) n t ((List.range (2 ^ k)).filter fun x=>(x&&&t)==t) (((List.range (2 ^ k)).filter fun x=>(x&&&t)==t).map fun s=>(s,aW s)) (wM n rows) (q0 rows ext) rows (wE rows ext) ext (qR p rows ext a)=true:=by
 have pb:ki p n rows ext b (c+1) := .advance pa hst;obtain ⟨hpa,hwa⟩:=wV hp pa;obtain ⟨_,hwb⟩:=wV hp pb;have ht:(qR p rows ext b).1.testBit t=true:=bA.mpr hit
 let sides:=q0 rows ext
 let aB:=qR p rows ext a
 let sups:=(List.range (2 ^ k)).filter fun x=>(x&&&t)==t
 let stabs:=sups.map fun s=>(s,aW s)
 have hlk:∀ (i v:Nat) (f:Nat),f∈sides →
     q1 sides ((sides.zip aB.2).map fun fw=>if fw.1.testBit i then qX (2 ^ k) fw.2 v else fw.2) f =
     if f.testBit i then qX (2 ^ k) (q1 sides aB.2 f) v else q1 sides aB.2 f:=by
   intro i v f hf
   change q1 sides ((sides.zip (sides.map fun g=>v4 (q4 p a.bg g))).map _) f=_
   rw [yK,qH _ _ hf]
   change (if f.testBit i then qX (2 ^ k) (v4 (q4 p a.bg f)) v else v4 (q4 p a.bg f))=_
   rw [show q1 sides aB.2 f=v4 (q4 p a.bg f) from qH _ _ hf]
 have hsup:∀ {x y:Nat},x < 16->y < 16->x&&&y=t →
     x∈((List.range 16).filter fun z=>(z&&&t)==t)/\y∈((List.range 16).filter fun z=>(z&&&t)==t):=by
   intro x y hx hy hxy
   have hxt : x &&& t = t :=by apply Nat.eq_of_testBit_eq;intro j;rw [<- hxy,Nat.testBit_and,Nat.testBit_and];cases x.testBit j <;> cases y.testBit j <;> rfl
   have hyt : y &&& t = t :=by apply Nat.eq_of_testBit_eq;intro j;rw [<- hxy,Nat.testBit_and,Nat.testBit_and];cases x.testBit j <;> cases y.testBit j <;> rfl
   exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hx,beq_iff_eq.mpr hxt⟩,List.mem_filter.mpr ⟨List.mem_range.mpr hy,beq_iff_eq.mpr hyt⟩⟩
 have hhit_inj:∀ (i v:Nat),aB.1.testBit t=false->(vO (2 ^ k) sides rows aB i v).1.testBit t=true →
     i < n->v∈q2 (2 ^ k) aB.1->v≠0 →
     (if (2 ^ k==16) then
       (wM n rows).any fun ri =>
         let w1:=q1 sides aB.2 ri.1;let w2:=q1 sides aB.2 ri.2.1
         let hL:=ri.2.2.1&&sups.any fun s=>w2.testBit s
         let hR:=ri.2.2.2.1&&sups.any fun s=>w1.testBit s
         let hB:=ri.2.2.2.2
         (hL||hR||hB)&&(q2 (2 ^ k) aB.1).any fun v=>v != 0 &&
           ((hL&&vK stabs t w1 w2 v true false)||(hR&&vK stabs t w1 w2 v false true)||(hB&&vK stabs t w1 w2 v true true))
      else (q2 (2 ^ k) aB.1).any fun v=>v != 0&&(List.range n).any fun i=>(vO (2 ^ k) sides rows aB i v).1.testBit t)=true:=by
   intro i v ha0 ht' hi hvm hnz
   by_cases h16 : 2 ^ k = 16
   . simp only [h16,beq_self_eq_true,ite_true,sups,stabs]
     have hv16 : v < 16:=h16 ▸ (bp.mp hvm).1;unfold vO at ht';dsimp only at ht';rw [v3] at ht'
     rcases ht' with ⟨⟨ra,rb⟩,hrm,hrbi,x,hx,hxl,y,hy,hyr,hxy⟩|hz
     . rw [hlk i v ra (qL hrm)] at hxl;rw [hlk i v rb (qK hrm)] at hyr
       rw [h16] at hx hy hxl hyr;obtain ⟨hx_sup,hy_sup⟩:=hsup hx hy hxy;have hor:=(zI hv16).trans (mm.mpr ⟨x,hx,hxl,y,hy,hyr,hxy⟩);unfold wM
       refine List.any_eq_true.mpr ⟨(ra,rb,(List.range n).any fun j=>ra.testBit j&&!rb.testBit j,(List.range n).any fun j=>!ra.testBit j&&rb.testBit j,(List.range n).any fun j=>ra.testBit j&&rb.testBit j),List.mem_map.mpr ⟨(ra,rb),hrm,rfl⟩,?_⟩
       dsimp only;cases h1 : ra.testBit i <;> cases h2 : rb.testBit i
       . rw [h1,h2] at hrbi;rcases hrbi with hc | hc <;> cases hc
       . have hr_ok:((List.range n).any fun j=>!ra.testBit j&&rb.testBit j)=true:=List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,by simp [h1,h2]⟩
         have hw1 : (((List.range 16).filter fun z=>(z&&&t)==t).any fun s=>(q1 sides aB.2 ra).testBit s)=true:=List.any_eq_true.mpr ⟨x,hx_sup,by simpa [h1] using hxl⟩
         rw [hr_ok,hw1];simp only [Bool.and_self,Bool.or_true,Bool.true_or,Bool.true_and];exact List.any_eq_true.mpr ⟨v,h16 ▸ hvm,Bool.and_eq_true_iff.mpr ⟨by simpa using hnz,by simp only [h1,h2] at hor;simp only [Bool.or_eq_true];exact Or.inl (Or.inr hor)⟩⟩
       . have hl_ok:((List.range n).any fun j=>ra.testBit j&&!rb.testBit j)=true:=List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,by simp [h1,h2]⟩
         have hw2 : (((List.range 16).filter fun z=>(z&&&t)==t).any fun s=>(q1 sides aB.2 rb).testBit s)=true:=List.any_eq_true.mpr ⟨y,hy_sup,by simpa [h2] using hyr⟩
         rw [hl_ok,hw2];simp only [Bool.and_self,Bool.true_or,Bool.true_and];exact List.any_eq_true.mpr ⟨v,h16 ▸ hvm,Bool.and_eq_true_iff.mpr ⟨by simpa using hnz,by simp only [h1,h2] at hor;simp only [Bool.or_eq_true];exact Or.inl (Or.inl hor)⟩⟩
       . have hb_ok:((List.range n).any fun j=>ra.testBit j&&rb.testBit j)=true:=List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,by simp [h1,h2]⟩
         rw [hb_ok];simp only [Bool.or_true,Bool.true_and];exact List.any_eq_true.mpr ⟨v,h16 ▸ hvm,Bool.and_eq_true_iff.mpr ⟨by simpa using hnz,by simp only [h1,h2] at hor;simp only [Bool.or_eq_true];exact Or.inr hor⟩⟩
     . rw [ha0] at hz;cases hz
   . simp only [beq_eq_false_iff_ne.mpr h16,Bool.false_eq_true,ite_false]
     exact List.any_eq_true.mpr ⟨v,hvm,Bool.and_eq_true_iff.mpr ⟨by simpa using hnz,List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,ht'⟩⟩⟩
 unfold vH;dsimp only
 cases hst with
 | @gk x y op hx hy _ =>
   rw [wW] at ht;simp only [wN,Nat.testBit_or,Bool.or_eq_true,qW,decide_eq_true_eq] at ht
   rcases ht with hold|heqt
   . simp [hold]
   . subst heqt
     by_cases heq : x = y
     . subst heq
       have : (if op then x ||| x else x &&& x) = x :=by cases op <;> simp
       have htx:(qR p rows ext a).1.testBit x=true:=bA.mpr hx;rw [this];simp [htx]
     simp only [Bool.or_eq_true]
     left;left;right
     have hxm:x∈q2 (2 ^ k) (qR p rows ext a).1:=bp.mpr ⟨hpa x hx,bA.mpr hx⟩;have hym:y∈q2 (2 ^ k) (qR p rows ext a).1:=bp.mpr ⟨hpa y hy,bA.mpr hy⟩
     rcases Nat.lt_or_gt_of_ne heq with hlt|hgt
     . refine List.any_eq_true.mpr ⟨x,hxm,List.any_eq_true.mpr ⟨y,hym,?_⟩⟩
       cases op <;> simp [hlt]
     . refine List.any_eq_true.mpr ⟨y,hym,List.any_eq_true.mpr ⟨x,hxm,?_⟩⟩
       cases op <;> simp [hgt,Nat.or_comm,Nat.and_comm]
 | @inject i v hv hnz hi _ =>
   cases ha0 : (qR p rows ext a).1.testBit t
   . rw [yD (fun f _=>hwa f) (fun f _=>hwb f)] at ht
     simp only [Bool.or_eq_true];left;right;exact hhit_inj i v ha0 ht hi (bp.mpr ⟨hpa v hv,bA.mpr hv⟩) hnz
   . simp
 | @mixAnd w x bit hext hw hnz hx _ =>
   subst hext;rw [wW] at ht;simp only [wN,Nat.testBit_or,Bool.or_eq_true,qW,decide_eq_true_eq] at ht
   rcases ht with hold|heqt
   . simp [hold]
   . subst heqt
     simp only [Bool.or_eq_true];right;left;have hwm:w∈q2 (2 ^ k) (qR p rows (some bit) a).1:=bp.mpr ⟨hpa w hw,bA.mpr hw⟩
     have hxm:x∈q2 (2 ^ k) (q1 (q0 rows (some bit)) (qR p rows (some bit) a).2 (1<<<bit)):=by
       apply bp.mpr;refine ⟨hwa (1<<<bit) x hx,?_⟩
       change (q1 (q0 rows (some bit)) ((q0 rows (some bit)).map fun f=>v4 (q4 p a.bg f)) (1<<<bit)).testBit x=true
       rw [qH _ _ qO];exact bA.mpr hx
     exact List.any_eq_true.mpr ⟨w,hwm,Bool.and_eq_true_iff.mpr ⟨by simpa using hnz,List.any_eq_true.mpr ⟨x,hxm,by simp⟩⟩⟩
 | @sameAnd x y bit hext hbit hx hy _ =>
   subst hext
   cases ha0 : (qR p rows (some bit) a).1.testBit t
   . rw [yD (fun f _=>hwa f) (fun f _=>hwb f)] at ht
     by_cases hza : (x &&& y) ≠ 0 /\ (qR p rows (some bit) a).1.testBit (x &&& y) = true
     . simp only [Bool.or_eq_true];left;right
       exact hhit_inj bit (x&&&y) ha0 ht hbit
         (bp.mpr ⟨qJ (hwa (1<<<bit) x hx),hza.2⟩) hza.1
     . simp only [Bool.or_eq_true];right;right
       have hmem_x:∀ z,z∈q4 p a.bg (1<<<bit) →
           z∈q2 (2 ^ k) (q1 (q0 rows (some bit)) (qR p rows (some bit) a).2 (1<<<bit)):=by
         intro z hz
         apply bp.mpr;refine ⟨hwa (1<<<bit) z hz,?_⟩
         change (q1 (q0 rows (some bit)) ((q0 rows (some bit)).map fun f=>v4 (q4 p a.bg f)) (1<<<bit)).testBit z=true
         rw [qH _ _ qO];exact bA.mpr hz
       have hzm:(x&&&y)∈q2 (2 ^ k) (qD (q2 (2 ^ k) (q1 (q0 rows (some bit)) (qR p rows (some bit) a).2 (1<<<bit))) (q2 (2 ^ k) (q1 (q0 rows (some bit)) (qR p rows (some bit) a).2 (1<<<bit))) 0) :=
         bp.mpr ⟨qJ (hwa (1<<<bit) x hx),fn.mpr (Or.inl ⟨x,hmem_x x hx,y,hmem_x y hy,rfl⟩)⟩
       have hcond:((x&&&y)==0||!(qR p rows (some bit) a).1.testBit (x&&&y))=true:=by
         by_cases h0 : (x &&& y) = 0
         . simp [h0]
         . have hf:(qR p rows (some bit) a).1.testBit (x&&&y)=false :=
             Bool.eq_false_iff.mpr fun htb=>hza ⟨h0,htb⟩
           simp [hf]
       by_cases h16 : 2 ^ k = 16
       . simp only [h16,beq_self_eq_true,ite_true]
         have hz16 : (x&&&y) < 16:=h16 ▸ qJ (hwa (1<<<bit) x hx)
         let zs:=(q2 16 (qD (q2 16 (q1 sides aB.2 (1<<<bit))) (q2 16 (q1 sides aB.2 (1<<<bit))) 0)).filter (fun z=>z==0||!aB.1.testBit z)
         have hzm':(x&&&y)∈zs:=List.mem_filter.mpr ⟨h16 ▸ hzm,hcond⟩
         have hne : !zs.isEmpty = true :=by cases hzs : zs with | nil => rw [hzs] at hzm';cases hzm' | cons _ _ => rfl
         refine Bool.and_eq_true_iff.mpr ⟨hne,?_⟩
         unfold vO at ht;dsimp only at ht;rw [v3] at ht
         rcases ht with ⟨⟨ra,rb⟩,hrm,hrbi,x',hx',hxl,y',hy',hyr,hxy⟩|hz
         . rw [hlk bit (x&&&y) ra (qL hrm)] at hxl;rw [hlk bit (x&&&y) rb (qK hrm)] at hyr
           rw [h16] at hx' hy' hxl hyr;obtain ⟨hx_sup,hy_sup⟩:=hsup hx' hy' hxy;have hor:=(zI hz16).trans (mm.mpr ⟨x',hx',hxl,y',hy',hyr,hxy⟩);unfold wE
           refine List.any_eq_true.mpr ⟨(ra,rb),List.mem_filter.mpr ⟨hrm,Bool.or_eq_true_iff.mpr hrbi⟩,?_⟩
           dsimp only
           have hl_g:(ra.testBit bit||((List.range 16).filter fun z=>(z&&&t)==t).any fun s=>(q1 sides aB.2 ra).testBit s)=true:=by
             cases hb1 : ra.testBit bit
             . simp only [Bool.false_or];exact List.any_eq_true.mpr ⟨x',hx_sup,by simpa [hb1] using hxl⟩
             . rfl
           have hr_g:(rb.testBit bit||((List.range 16).filter fun z=>(z&&&t)==t).any fun s=>(q1 sides aB.2 rb).testBit s)=true:=by
             cases hb2 : rb.testBit bit
             . simp only [Bool.false_or];exact List.any_eq_true.mpr ⟨y',hy_sup,by simpa [hb2] using hyr⟩
             . rfl
           exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hl_g,hr_g⟩,List.any_eq_true.mpr ⟨x&&&y,hzm',hor⟩⟩
         . rw [ha0] at hz;cases hz
       . simp only [beq_eq_false_iff_ne.mpr h16,Bool.false_eq_true,ite_false]
         exact List.any_eq_true.mpr ⟨x&&&y,hzm,Bool.and_eq_true_iff.mpr ⟨hcond,ht⟩⟩
   . simp
theorem a4 {k n t:Nat} {p:Nat->Nat} {rows:List w3} {ext:Option Nat}
 (hp:∀ f,p f < 2 ^ k) {B1 B2 : List (List X3)}
 (ha0 : qY B1 (qR p rows ext ⟨[],[]⟩)=true)
 (h0 : vJ (2 ^ k) ((List.range n).filter fun i=>(q0 rows ext).any fun f=>f.testBit i) (q0 rows ext) rows ext (qR p rows ext ⟨[],[]⟩) B1=true)
 (h1 : B1.all (fun b=>b.all fun a=>qY B2 a&&vJ (2 ^ k) ((List.range n).filter fun i=>(q0 rows ext).any fun f=>f.testBit i) (q0 rows ext) rows ext a B2)=true)
 (hno:B2.all (fun b=>b.all fun a=>!vH (2 ^ k) n t ((List.range (2 ^ k)).filter fun x=>(x&&&t)==t) (((List.range (2 ^ k)).filter fun x=>(x&&&t)==t).map fun s=>(s,aW s)) (wM n rows) (q0 rows ext) rows (wE rows ext) ext a)=true)
 {s:fo} {c:Nat} (path:ki p n rows ext s c) (hle:c<=3)
   (hit:t∈pool p rows s.bg s.built):False:=by
 let a0:=qR p rows ext ⟨[],[]⟩
 have ma0 : a0∈B1.flatten:=qB ha0
 have sub12 : ∀ a∈B1.flatten,a∈B2.flatten/\vJ (2 ^ k) ((List.range n).filter fun i=>(q0 rows ext).any fun f=>f.testBit i) (q0 rows ext) rows ext a B2=true:=by
   intro a ha
   rcases List.mem_flatten.mp ha with ⟨b,hb,hab⟩
   have hba:=List.all_eq_true.mp (List.all_eq_true.mp h1 b hb) a hab;obtain ⟨hm2,hst2⟩:=Bool.and_eq_true_iff.mp hba;exact ⟨qB hm2,hst2⟩
 have in1_of_step1 : ∀ {u:fo},ki p n rows ext u 1->qR p rows ext u∈B1.flatten:=by
   intro u pu
   cases pu with
   | advance p0 st =>
     cases p0
     exact yP hp .start st ma0 h0
 have in2_of_step2 : ∀ {u:fo},ki p n rows ext u 2->qR p rows ext u∈B2.flatten:=by
   intro u pu
   cases pu with
   | advance p1 st =>
     have hm1:=in1_of_step1 p1;obtain ⟨hm2,hst2⟩:=sub12 _ hm1;exact yP hp p1 st hm2 hst2
 have noHit (a:X3) (ha:a∈B2.flatten):vH (2 ^ k) n t ((List.range (2 ^ k)).filter fun x=>(x&&&t)==t) (((List.range (2 ^ k)).filter fun x=>(x&&&t)==t).map fun s=>(s,aW s)) (wM n rows) (q0 rows ext) rows (wE rows ext) ext a=false:=by
   rcases List.mem_flatten.mp ha with ⟨b,hb,hab⟩
   simpa using List.all_eq_true.mp (List.all_eq_true.mp hno b hb) a hab
 cases path with
 | start =>
   have hbad:=noHit a0 (sub12 a0 ma0).1
   have hpos:vH (2 ^ k) n t ((List.range (2 ^ k)).filter fun x=>(x&&&t)==t) (((List.range (2 ^ k)).filter fun x=>(x&&&t)==t).map fun s=>(s,aW s)) (wM n rows) (q0 rows ext) rows (wE rows ext) ext a0=true:=by
     simp [vH,a0,qR,bA.mpr hit]
   rw [hpos] at hbad;exact Bool.false_ne_true hbad.symm
 | @advance u s r prior st =>
   have hr:r=0\/r=1\/r=2:=by omega
   have hu:qR p rows ext u∈B2.flatten:=by
     rcases hr with rfl|rfl|rfl
     . cases prior;exact (sub12 a0 ma0).1
     . exact (sub12 _ (in1_of_step1 prior)).1
     . exact in2_of_step2 prior
   have hpos:=zD hp prior st hit;have hbad:=noHit _ hu;rw [hpos] at hbad;exact Bool.false_ne_true hbad.symm
theorem yM {p q:Nat->Nat} {rows:List w3} {ext:Option Nat}
 (same:∀ f∈q0 rows ext,p f=q f) (os:List wC) (bs:List Nat) :
   pool p rows os bs=pool q rows os bs:=by
 unfold pool
 apply congrArg (fun xs:List Nat=>(0::bs++xs).dedup)
 apply List.flatMap_congr;rintro ⟨a,b⟩ m;have hl:=same a (qL m);have hr:=same b (qK m);simp only [q4,hl,hr]
theorem cC {p q:Nat->Nat} {n:Nat} {rows:List w3} {ext:Option Nat}
 (same:∀ f∈q0 rows ext,p f=q f) {s:fo} {c:Nat}
   (h:ki p n rows ext s c):ki q n rows ext s c:=by
 induction h with
 | start=>exact .start
 | @advance a b r prior step ih =>
   apply ki.advance ih
   cases step with
   | @gk x y op hx hy fresh =>
     rw [yM same] at hx hy fresh;exact .gk op hx hy fresh
   | @inject i v hv hnz hi fresh =>
     rw [yM same] at hv;exact .inject hv hnz hi fresh
   | @mixAnd w x bit hext hw hnz hx fresh =>
     subst hext;have hpf:p (1<<<bit)=q (1<<<bit):=same (1<<<bit) qO;rw [yM same] at hw fresh;simp only [q4,hpf] at hx;exact .mixAnd rfl hw hnz hx fresh
   | @sameAnd x y bit hext hbit hx hy fresh =>
     subst hext;have hpf:p (1<<<bit)=q (1<<<bit):=same (1<<<bit) qO;simp only [q4,hpf] at hx hy;exact .sameAnd rfl hbit hx hy fresh
end Q8
namespace Q8
inductive X2 {N:Nat} (p:Nat->Nat) (rows:List w3) (ext:Option Nat) (f v:Fin N->Nat)
   (paid:Finset (Fin N)) (w:Fin N):Prop where
 | input:v w=p (f w)->X2 p rows ext f v paid w
 | join {a b} : a < w->b < w->f w=f a|||f b->v w=v a|||v b →
   ((f a≠0\/v a≠0)->(f b≠0\/v b≠0)->(f a=0\/f b=0)->w∈paid) →
   X2 p rows ext f v paid w
 | dark {a b} : a < w->b < w->f a=0->f b=0->f w=0->v w=v a&&&v b →
   (v a≠0->v b≠0->w∈paid)->X2 p rows ext f v paid w
 | product {a b} : a < w->b < w->f a≠0->f b≠0->f w=0->v w=v a&&&v b →
   (f a,f b)∈rows->X2 p rows ext f v paid w
 | mixAnd {a b bit} : a < w->b < w->ext=some bit->f a=0->f b=1<<<bit →
   f w=0->v w=v a&&&v b->(v a≠0->w∈paid) →
   X2 p rows ext f v paid w
 | sameAnd {a b bit} : a < w->b < w->ext=some bit->f a=1<<<bit->f b=1<<<bit →
   f w=1<<<bit->v w=v a&&&v b->w∈paid →
   X2 p rows ext f v paid w
theorem Update.imp {p n rows ext s s' a b} (h:Update p n rows ext s s' a) (go:a->b) :
 Update p n rows ext s s' b:=h.imp_right (fun ⟨m,k⟩=>⟨go m,k⟩)
theorem cE {N n t fuel:Nat} {p:Nat->Nat} {rows:List w3} {ext:Option Nat}
 {f v:Fin N->Nat} {paid:Finset (Fin N)} (rules:∀ w,X2 p rows ext f v paid w)
   (pzero:p 0=0) (morph:∀ a b,p (a|||b)=p a|||p b)
   (bit:∀ w,f w≠0->∃ i < n,(f w).testBit i=true)
   (ext_lt:∀ b,ext=some b->b < n)
   (bound:paid.card<=fuel) {out:Fin N} (fz:f out=0) (vt:v out=t) :
   ∃ s c,ki p n rows ext s c/\c ≤ fuel/\t∈pool p rows s.bg s.built:=by
 have adv:∀ w (s:fo),(∀ j < w,q6 p rows s (f j) (v j)) →
     ∃ s',Update p n rows ext s s' (w∈paid)/\q6 p rows s' (f w) (v w):=by
   intro w s read
   cases rules w with
   | input hv =>
     refine ⟨s,Or.inl rfl,?_⟩
     by_cases z : f w = 0
     . simpa [q6,z,hv,pzero] using yG p rows s.bg s.built
     . simp only [q6,z,ite_false,hv]
       exact List.mem_dedup.mpr (List.mem_map.mpr ⟨0,w9 _ _,by simp⟩)
   | @product a b la lb fa fb fw val row =>
     have va:=read a la;have vb:=read b lb;simp only [q6,fa,fb,ite_false] at va vb;exact ⟨s,Or.inl rfl,by simpa [q6,fw,val] using wU (bs:=s.built) row va vb⟩
   | @dark a b la lb az bz fw val pay =>
     have va:=read a la;have vb:=read b lb;simp only [q6,az,bz,ite_true] at va vb;obtain ⟨s',up,mem⟩:=bN (n:=n) (ext:=ext) false va vb
     exact ⟨s',up.imp (fun ⟨x,y⟩=>pay x y),by simpa [q6,fw,val] using mem⟩
   | @mixAnd a b bidx la lb hext az fb fw val pay =>
     have va:=read a la;have vb:=read b lb
     have fbnz:(1<<<bidx)≠0:=by intro z;have:=congrArg (·.testBit bidx) z;simp at this
     simp only [q6,az,fb,ite_true,fbnz,ite_false] at va vb;obtain ⟨s',up,mem⟩:=bI (n:=n) hext va vb;exact ⟨s',up.imp pay,by simpa [q6,fw,val] using mem⟩
   | @sameAnd a b bidx la lb hext fa fb fw val pay =>
     have va:=read a la;have vb:=read b lb
     have fbnz:(1<<<bidx)≠0:=by intro z;have:=congrArg (·.testBit bidx) z;simp at this
     simp only [q6,fa,fb,fbnz,ite_false] at va vb;obtain ⟨s',up,mem⟩:=aV hext (ext_lt bidx hext) va vb
     exact ⟨s',up.imp (fun _=>pay),by simpa [q6,fw,fbnz,ite_false,val] using mem⟩
   | @join a b la lb fw val pay =>
     have va:=read a la;have vb:=read b lb
     by_cases az : f a = 0
     . by_cases bz : f b = 0
       . simp only [q6,az,bz,ite_true] at va vb
         obtain ⟨s',up,mem⟩:=bN (n:=n) (ext:=ext) true va vb
         refine ⟨s',up.imp (fun ⟨x,y⟩=>pay (.inr x) (.inr y) (.inl az)),?_⟩
         simpa [q6,fw,val,az,bz] using mem
       . obtain ⟨i,idx,hf⟩:=bit b bz
         simp only [q6,az,ite_true] at va;simp only [q6,bz,ite_false] at vb;obtain ⟨s',up,mem⟩:=aY (ext:=ext) idx hf vb va
         refine ⟨s',up.imp (fun x=>pay (.inr x) (.inl bz) (.inl az)),?_⟩
         simpa [q6,fw,val,az,bz,Nat.or_comm] using mem
     . by_cases bz : f b = 0
       . obtain ⟨i,idx,hf⟩:=bit a az
         simp only [q6,bz,ite_true] at vb;simp only [q6,az,ite_false] at va;obtain ⟨s',up,mem⟩:=aY (ext:=ext) idx hf va vb
         refine ⟨s',up.imp (fun y=>pay (.inl az) (.inr y) (.inr bz)),?_⟩
         simpa [q6,fw,val,az,bz] using mem
       . have non:f a|||f b≠0:=by
           intro z;have u:=Nat.left_le_or (n:=f a) (m:=f b);rw [z] at u;exact az (Nat.eq_zero_of_le_zero u)
         simp only [q6,az,bz,ite_false] at va vb
         refine ⟨s,Or.inl rfl,?_⟩
         simpa [q6,fw,val,non] using cU (s:=s) (morph _ _) va vb
 obtain ⟨s,k,path,cost,all⟩:=cR p n rows ext f v paid adv
 have here:t∈pool p rows s.bg s.built:=by simpa [q6,fz,vt] using all out
 exact ⟨s,k,path,cost.trans bound,here⟩
end Q8
namespace Group4.Fanout.OrderedCircuit.X4
open Finset
open scoped BigOperators
variable {N:Nat} {D:OrderedCircuit N} (S:D.X4)
def ft (P:Finset (Fin N)):Finset (Fin N) :=
 univ.filter fun w=>D.value P w=true ∧
  ((D.ak w).filter fun v=>D.value P v=true).card=2
theorem pm (P:Finset (Fin N)) (hit:D.value P S.output=true) :
   (ft (D:=D) P).card+1<=S.bl+P.card:=by
 classical
 let A:=univ.filter fun w=>D.value P w=true
 let B:=ft (D:=D) P
 let I:=D.input ∩ A
 let F:=fun w=>(D.ak w ∩ A).card
 have act {w} : w∈A↔D.value P w=true:=by simp [A]
 have out:S.output∈A:=act.mpr hit
 have subI:I⊆P:=by
   intro w hw;obtain ⟨wi,aw⟩:=mem_inter.mp hw;simpa [D.bq P w wi] using act.mp aw
 have countB {w} : w∈B↔w∈A/\F w=2:=by
   have e:(D.ak w).filter (fun v=>D.value P v=true)=D.ak w ∩ A:=by
     ext v
     simp [A]
   simp [B,ft,e,act,F]
 have one (w) (aw:w∈A) (ni:w∉D.input):0 < F w:=by
   have h:=act.mp aw;rw [D.cK P w ni] at h
   obtain ⟨p,hp,v⟩:∃ p∈D.ak w,D.value P p=true:=by
     split at h
     . exact of_decide_eq_true h
     . obtain ⟨p,hp⟩:=card_pos.mp (by rw [D.cz w ni];decide)
       exact ⟨p,hp,of_decide_eq_true h p hp⟩
   exact card_pos.mpr ⟨p,mem_inter.mpr ⟨hp,act.mpr v⟩⟩
 have lower (w:Fin N):(if w∈A then 1 else 0)+(if w∈B then 1 else 0) ≤
     F w+(if w∈I then 1 else 0):=by
   by_cases aw : w ∈ A
   . by_cases wi : w ∈ D.input
     . have z:F w=0:=by simp [F,D.cr w wi]
       simp [countB,aw,I,wi,z]
     . have h:=one w aw wi
       by_cases b : F w = 2 <;> simp [countB,aw,I,wi,b];omega
   . simp [aw,countB]
 have total:=sum_le_sum (s:=(univ:Finset (Fin N))) (fun w _=>lower w)
 simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id] at total;have incidence:=jA D.ak A;change (∑ v∈A,D.be v) = ∑ w:Fin N,F w at incidence
 have zero:D.be S.output=0:=by simp [be,S.outputNoUsers]
 have e:=sum_erase_add A D.be out;rw [zero,Nat.add_zero] at e
 have hi:=sum_le_sum (s:=A.erase S.output) (f:=D.be)
   (g:=fun w=>D.be w - 1+1) (fun w _=> by omega)
 rw [sum_add_distrib] at hi;simp only [sum_const_nat,mul_one] at hi
 have extra:=sum_le_sum_of_subset (f:=fun w=>D.be w - 1)
   (subset_univ (A.erase S.output))
 change _<=S.bl at extra;have size:=card_erase_add_one out;have roots:=card_le_card subI;change B.card+1<=S.bl+P.card;omega
end Group4.Fanout.OrderedCircuit.X4
namespace X5.Producer
open Group4 Group4.Fanout Group4.Finite Group4.CutCheck X5 Finset Q3 Q8
variable {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S)
noncomputable def qN:Finset (Fin N):=univ.image K.ad.aj
noncomputable def z0 (r:Fin 6) (c:Fin 6):Finset (Fin N) :=
 {K.ad.aj (K.bk (Fin.castAdd 6 r)),K.ad.aj (K.bk (Fin.natAdd 6 c))}
noncomputable def qI (w:Fin N):Nat :=
 packed (fun r c=>D.value (z0 K r c) w)
theorem c7 (r:Fin 6) (c:Fin 6):z0 K r c⊆qN K:=by simp [z0,qN,insert_subset_iff]
theorem wD {w:Fin N} (nonnull:fB K w≠0\/qI K w≠0) :
   D.value (qN K) w=true:=by
 rcases nonnull with singleton|pair
 . obtain ⟨j,on⟩:=(hK K w).mp singleton
   exact D.value_mono (by simp [qN] : {K.ad.aj j} ⊆ qN K) w on
 . obtain ⟨r,c,on⟩:=(kZ _).mp pair
   exact D.value_mono (c7 K r c) w on
theorem cH:qI K S.output=12398057740:=by
 have eq:(fun r c=>D.value (z0 K r c) S.output)=(fun r c=>fZ r.val c.val):=by
  funext r c
  apply Bool.eq_iff_iff.mpr;exact (K.eh (Fin.castAdd 6 r) (Fin.natAdd 6 c)).trans (K.cl r c)
 rw [qI,eq]
 decide +kernel
theorem bD:fB K S.output=0:=by
 by_contra nz
 obtain ⟨j,on⟩:=(hK K _).mp nz;rw [S.df _ (K.ad.au j)] at on
 cases on
theorem bJ (m:Q2) (a b:Nat) :
   fT m (a|||b)=fT m a|||fT m b:=by
 simp only [<- i5,Q3.da,←k7];apply congrArg packed
 funext r c
 simp only [Nat.testBit_or]
 ac_rfl
theorem bF (m:Q2):fT m 0=0:=by rw [←i5,Q3.da];simpa using Q3.md
theorem cN (w:Fin N) (wi:w∈D.input) :
   qI K w=fT K.ag (fB K w):=by
 rw [←i5,Q3.da,qI];apply congrArg packed
 funext r c
 let i:=K.bk (Fin.castAdd 6 r)
 let j:=K.bk (Fin.natAdd 6 c)
 change D.value (z0 K r c) w=((fB K w).testBit i.val||(fB K w).testBit j.val)
 rw [g7,g7];simp [D.bq _ _ wi,z0,i,j]
theorem aN {w:Fin N} (ni:w∉D.input) (o:Bool) :
   qI K w=if D.cg w then qI K (bB K w o)|||qI K (bB K w (!o))
     else qI K (bB K w o)&&&qI K (bB K w (!o)):=by
 have pars:=(fO K ni o).2.2.2
 cases op : D.cg w
 . simp only [Bool.false_eq_true,ite_false,qI,←o5]
   apply congrArg packed
   funext r c
   simp [D.cK _ _ ni,pars,op]
 . simp only [ite_true,qI,←k7]
   apply congrArg packed
   funext r c
   simp [D.cK _ _ ni,pars,op]
end X5.Producer
namespace X5.Producer
open Group4 Group4.Fanout Group4.Finite Group4.CutCheck X5 Finset Q3 Q8
variable {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S)
noncomputable def z1 : Finset (Fin N) :=
 OrderedCircuit.X4.ft (D:=D) (qN K) \ (fV K ∪ gO K)
theorem v7 {w:Fin N} (ni:w∉D.input) (o:Bool)
 (ha:D.value (qN K) (bB K w o)=true)
 (hb:D.value (qN K) (bB K w (!o))=true) :
   w∈OrderedCircuit.X4.ft (D:=D) (qN K):=by
 have e:=fO K ni o;have ak:=e.2.2.2;have diff:=e.2.2.1.symm
 have on:D.value (qN K) w=true:=by
   rw [D.cK _ _ ni,ak]
   cases D.cg w <;> simp [ha,hb]
 have filt:({bB K w o,bB K w (!o)} : Finset (Fin N)).filter (fun v=>D.value (qN K) v=true) = {bB K w o,bB K w (!o)} :=by
   apply Finset.filter_true_of_mem;intro v hv
   rcases Finset.mem_insert.mp hv with rfl|hv
   . exact ha
   . rw [Finset.mem_singleton.mp hv];exact hb
 simp only [OrderedCircuit.X4.ft,mem_filter,mem_univ,true_and,on,ak,filt,Finset.card_pair diff]
theorem aL:fV K⊆OrderedCircuit.X4.ft (D:=D) (qN K):=by
 intro w h;obtain ⟨ni,op,left,right⟩:=(mem_filter.mp h).2;have val:=g4 K ni false;simp only [op,ite_true] at val
 have x:(fJ K (w,false)).1≠0:=by intro z;exact right (by simpa [z] using val.symm)
 have y:(fJ K (w,false)).2≠0:=by intro z;exact left (by simpa [z] using val.symm)
 exact v7 K ni false (wD K (.inl x)) (wD K (.inl y))
theorem aE (R:X8 K qs) {w:Fin N} (hw:w∈bi K) :
   ∃ o,fJ K (w,o)∈gC (fL K (R.first++R.more)):=by
 have m:=R.im.mem_iff.mpr (by simpa [ce] using hw);obtain ⟨⟨g,o⟩,hg,eq⟩:=List.mem_map.mp m;change g=w at eq;subst g;exact ⟨o,by rw [iS];exact List.mem_map_of_mem hg⟩
theorem aK (w:Fin N) (o:Bool) :
  g6 (fJ K (w,o))=g6 (fJ K (w,false)):=by
 cases o <;> simp [fJ,g6,Nat.and_comm,Bool.and_comm,Bool.and_assoc]
theorem cD (R:X8 K qs) (limit fuel cap:Nat) (bound:S.bl<=cap)
 (floor:limit<=(fV K).card)
 (budget:cap+(ao K.ag).length <
 2+fuel+limit+(gC (fL K (R.first++R.more))).countP g6)
  (nonzero:qI K S.output≠0):(z1 K).card<=fuel:=by
 classical
 let L:=OrderedCircuit.X4.ft (D:=D) (qN K)
 let A:=fV K
 let B:=gO K
 have hb:B⊆L:=by
  intro w hw;obtain ⟨hpr,htw⟩:=mem_filter.mp hw
  have sides:(fJ K (w,false)).1≠0/\(fJ K (w,false)).2≠0:=by
   have both:=(Bool.and_eq_true_iff.mp htw).1;simpa [Bool.and_eq_true] using both
  exact v7 K (mem_filter.mp hpr).2.1 false (wD K (.inl sides.1)) (wD K (.inl sides.2))
 have hab:A ∪ B⊆L:=union_subset (aL K) hb
 have ds:Disjoint A B:=Finset.disjoint_left.mpr (fun w ha hb=> by
  have one:=(mem_filter.mp ha).2.2.1;have no:=(mem_filter.mp (mem_filter.mp hb).1).2.2.1
  rw [one] at no;contradiction)
 have plus:=card_sdiff_add_card_eq_card hab;rw [card_union_of_disjoint ds] at plus;have total:=S.pm (qN K) (wD K (.inr nonzero));have roots:(qN K).card<=(ao K.ag).length:=(Finset.card_image_le.trans (by simp));have sz:=lQ K R;change (z1 K).card+(A.card+B.card)=L.card at plus
 change L.card+1<=_ at total;change limit<=A.card at floor;change _=B.card at sz;omega
def vV (rows:List (Nat×Nat)) (ext:Option Nat) (r:Nat×Nat):Bool :=
 if g6 r then rows.contains r||rows.contains r.swap
 else match ext with
   | none=>false
   | some bit =>
     let b:=1<<<bit
     (r.1==0&&r.2==b)||(r.1==b&&r.2==0)||(r.1==b&&r.2==b)
theorem aM (R:X8 K qs) (cells:List Nat) (rows:List (Nat×Nat)) (ext:Option Nat)
 (covers:∀ r∈gC (fL K (R.first++R.more)),vV rows ext r=true) (w:Fin N) :
 X2 (fun f=>q5 cells (fT K.ag f)) rows ext
     (fB K) (fun v=>q5 cells (qI K v)) (z1 K) w:=by
 classical
 by_cases wi : w ∈ D.input
 . exact .input (congrArg (q5 cells) (cN K w wi))
 have bo (o:Bool):bB K w o < w:=D.bo (fO K wi o).1
 have live {j:Fin N} (h:fB K j≠0\/q5 cells (qI K j)≠0) :
     D.value (qN K) j=true:=by
   apply wD K
   exact h.imp_right (fun nz z=>nz (by simp [z,z4]))
 by_cases pr : w ∈ bi K
 . obtain ⟨o,slot⟩:=aE K R pr
   have allow:=covers _ slot
   let a:=bB K w o
   let b:=bB K w (!o)
   have op:=(mem_filter.mp pr).2.2.1
   have vw:q5 cells (qI K w) =
       q5 cells (qI K a)&&&q5 cells (qI K b):=by
     rw [aN K wi o];simp [op,a,b,zL]
   by_cases htw : g6 (fJ K (w,o)) = true
   . simp only [vV,htw,ite_true,Bool.or_eq_true,List.contains_eq_mem,decide_eq_true_eq] at allow
     have sides:(fB K a≠0/\fB K b≠0)/\fB K a&&&fB K b=0:=by
       simpa [g6,fJ,a,b,Bool.and_eq_true] using htw
     have fw:fB K w=0:=by simpa [op,fJ,a,b,sides.2] using g4 K wi o
     rcases allow with ab|ba
     . exact .product (bo o) (bo (!o)) sides.1.1 sides.1.2 fw vw ab
     . exact .product (bo (!o)) (bo o) sides.1.2 sides.1.1 fw (vw.trans (Nat.and_comm ..)) ba
   . have notEJ:w∉gO K:=by
       intro h;have h2:=(mem_filter.mp h).2;rw [<- aK K w o] at h2;exact htw h2
     have notSt:w∉fV K:=by intro h;have:=(mem_filter.mp h).2.2.1;rw [op] at this;contradiction
     have htwf:g6 (fJ K (w,o))=false:=Bool.eq_false_iff.mpr htw
     cases hext : ext with
     | none=>simp [vV,htwf,hext] at allow
     | some bit =>
       dsimp only [vV] at allow;simp only [htwf,Bool.false_eq_true,ite_false,hext,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at allow
       have bnz:(1<<<bit)≠0:=by intro z;have:=congrArg (·.testBit bit) z;simp at this
       rcases allow with (⟨ha0,hb1⟩|⟨ha1,hb0⟩)|⟨ha1,hb1⟩
       . change fB K a=0 at ha0;change fB K b=1<<<bit at hb1
         have fw:fB K w=0:=by simpa [op,fJ,a,b,ha0,hb1] using g4 K wi o
         apply X2.mixAnd (bo o) (bo (!o)) rfl ha0 hb1 fw vw;intro nza;exact mem_sdiff.mpr ⟨v7 K wi o (live (.inr nza)) (live (.inl (hb1 ▸ bnz))),by simp [notSt,notEJ]⟩
       . change fB K a=1<<<bit at ha1;change fB K b=0 at hb0
         have fw:fB K w=0:=by simpa [op,fJ,a,b,ha1,hb0] using g4 K wi o
         apply X2.mixAnd (bo (!o)) (bo o) rfl hb0 ha1 fw (vw.trans (Nat.and_comm ..));intro nzb;exact mem_sdiff.mpr ⟨v7 K wi o (live (.inl (ha1 ▸ bnz))) (live (.inr nzb)),by simp [notSt,notEJ]⟩
       . change fB K a=1<<<bit at ha1;change fB K b=1<<<bit at hb1
         have fw:fB K w=1<<<bit:=by simpa [op,fJ,a,b,ha1,hb1] using g4 K wi o
         apply X2.sameAnd (bo o) (bo (!o)) rfl ha1 hb1 fw vw;exact mem_sdiff.mpr ⟨v7 K wi o (live (.inl (ha1 ▸ bnz))) (live (.inl (hb1 ▸ bnz))),by simp [notSt,notEJ]⟩
 let a:=bB K w false
 let b:=bB K w true
 have notEJ:w∉gO K:=fun h=>pr (mem_filter.mp h).1
 cases op : D.cg w
 . have both:fB K a=0/\fB K b=0:=by
     simpa [op,fJ,a,b] using (jE K wi false).not.mp pr
   have fw:fB K w=0:=by simpa [op,fJ,a,b,both.1,both.2] using g4 K wi false
   have vw:q5 cells (qI K w) =
       q5 cells (qI K a)&&&q5 cells (qI K b):=by
     rw [aN K wi false];simp [op,a,b,zL]
   apply X2.dark (bo false) (bo true) both.1 both.2 fw vw;intro nzx nzy
   exact mem_sdiff.mpr ⟨v7 K wi false (live (.inr nzx)) (live (.inr nzy)),
     by simp [fV,op,notEJ]⟩
 . have fw:fB K w=fB K a|||fB K b:=by
     simpa [op,fJ,a,b] using g4 K wi false
   have vw:q5 cells (qI K w) =
       q5 cells (qI K a)|||q5 cells (qI K b):=by
     rw [aN K wi false];simp [op,a,b,a7]
   apply X2.join (bo false) (bo true) fw vw;intro ha hb z
   refine mem_sdiff.mpr ⟨v7 K wi false (live ha) (live hb),?_⟩
   have notStrict:w∉fV K:=by
     intro inc;have ne:=(mem_filter.mp inc).2.2.2;change fB K a≠fB K w/\fB K b≠fB K w at ne
     rcases z with az|bz
     . exact ne.2 (by dsimp only [a,b] at fw ⊢;rw [az,Nat.zero_or] at fw;exact fw.symm)
     . exact ne.1 (by dsimp only [a,b] at fw ⊢;rw [bz,Nat.or_zero] at fw;exact fw.symm)
   simp [notStrict,notEJ]
theorem yV (R:X8 K qs) (cells:List Nat) (fuel:Nat) (rows:List (Nat×Nat))
 (ext:Option Nat) (ext_lt:∀ b,ext=some b->b < (ao K.ag).length)
 (covers:∀ r∈gC (fL K (R.first++R.more)),vV rows ext r=true)
 (bound:(z1 K).card<=fuel) :
 ∃ s c,ki (fun f=>q5 cells (fT K.ag f))
 (ao K.ag).length rows ext s c/\c<=fuel ∧
 q5 cells 12398057740 ∈
       pool (fun f=>q5 cells (fT K.ag f)) rows s.bg s.built:=by
 apply cE (aM K R cells rows ext covers)
   (by simp [bF,z4])
   (fun a b=> by rw [bJ,a7]) _ ext_lt bound (bD K)
   (congrArg (q5 cells) (cH K))
 intro w nz;obtain ⟨q,yes⟩:=(hK K w).mp nz;exact ⟨q.val,q.isLt,(g7 K w q).trans yes⟩
end X5.Producer
namespace X5.Producer
open Group4 Group4.Finite Group4.CutCheck Group4.Fanout X5 Q8
def vE (m:Finite.Q2) (u:Nat) (arcs:Arcs) (qs:List Cut):List (List (List Nat)) :=
 let n:=(ao m).length
 let tags:=qs.map (nH n arcs)
 let caps:=(List.range n).map (fun v=>(v,fN n u arcs v))
 if tags.any (fun t=>t.posL&&&t.pureR != 0||t.posR&&&t.pureL != 0) ||
   caps.any (fun (v,c)=>et tags v > c) then []
 else
   let spare:=(caps.map (fun (v,c)=>c - et tags v)).sum
   ((lM caps arcs tags spare).filter (fun cols=>(iH n u arcs cols&&iR n u arcs cols)&&kJ 6 n cols))
structure Q5 where
 ag:Q2
 rows:List (Nat×Nat)
 ext:Option Nat
 cache:List (Nat×Nat)
 cells:List Nat
 strictPred:Nat
 spare:Nat
 B1 : List (List X3)
 B2 : List (List X3)
def Q5.project (e:Q5) (f:Nat):Nat :=
 ((e.cache.find? (fun x=>x.1==f)).map Prod.snd).getD 0
def Q5.Valid (e:Q5):Prop :=
 let n:=(ao e.ag).length
 let k:=e.cells.length
 let t:=q5 e.cells table
 let sides:=q0 e.rows e.ext
 let a0:=qR e.project e.rows e.ext ⟨[],[]⟩
 e.spare<=3 ∧
 (∀ b,e.ext=some b->b < n) ∧
 e.cache.all (fun x=>decide (x.2 < 2 ^ k))=true ∧
 (sides.all fun f=>q5 e.cells (fT e.ag f)==e.project f)=true ∧
 qY e.B1 a0=true ∧
 vJ (2 ^ k) ((List.range n).filter fun i=>sides.any fun f=>f.testBit i) sides e.rows e.ext a0 e.B1=true ∧
 e.B1.all (fun b=>b.all fun a=>qY e.B2 a&&vJ (2 ^ k) ((List.range n).filter fun i=>sides.any fun f=>f.testBit i) sides e.rows e.ext a e.B2)=true ∧
 e.B2.all (fun b=>b.all fun a=>!vH (2 ^ k) n t ((List.range (2 ^ k)).filter fun x=>(x&&&t)==t) (((List.range (2 ^ k)).filter fun x=>(x&&&t)==t).map fun s=>(s,aW s)) (wM n e.rows) sides e.rows (wE e.rows e.ext) e.ext a)=true
def Q5.fits (e:Q5) (m:Q2) (rs:List (Nat×Nat)):Bool :=
 let n:=(ao m).length
 (e.ag==m) &&
 (rs.all (vV e.rows e.ext)) &&
 (decide (6+n < 2+e.spare+(e.strictPred+1)+rs.countP g6) &&
  !(gL (gZ n rs) e.strictPred 4 (il n rs)))
theorem aH {N:Nat} {D:OrderedCircuit N} {S:D.X4}
 (K:Q4 S) (bound:S.bl<=6) (R:X8 K qs) (e:Q5)
 (fit:e.fits K.ag (gC (fL K (R.first++R.more)))=true)
   (valid:e.Valid):False:=by
 let rs:=gC (fL K (R.first++R.more))
 let n:=(ao K.ag).length
 obtain ⟨⟨hm,cover⟩,room,fail⟩:=(show
     ((e.ag=K.ag)/\rs.all (vV e.rows e.ext)=true) ∧
     (6+n < 2+e.spare+(e.strictPred+1)+rs.countP g6) ∧
     gL (gZ n rs) e.strictPred 4 (il n rs)=false from by
   simpa [Q5.fits,rs,n,Bool.and_eq_true] using fit)
 have lb:=pH K R bound e.strictPred 4 fail
 have nz:qI K S.output≠0:=by rw [cH];decide
 have used:=cD K R (e.strictPred+1) e.spare 6 bound lb room nz;obtain ⟨hsp,hext_lt,hlt,hcache,ha0,h0,h1,hno⟩:=valid
 have hext_lt':∀ b,e.ext=some b->b < (ao K.ag).length:=fun b hb=>hm ▸ hext_lt b hb
 obtain ⟨s,c,path,hle,hit⟩:=yV K R e.cells e.spare e.rows e.ext hext_lt'
   (fun r hr=>List.all_eq_true.mp cover r hr) used
 have hp:∀ f,e.project f < 2 ^ e.cells.length:=by
   intro f;unfold Q5.project
   cases hfind : e.cache.find? (fun x => x.1 == f) with
   | none=>exact Nat.two_pow_pos _
   | some x=>exact by simpa using List.all_eq_true.mp hlt x (List.mem_of_find?_eq_some hfind)
 have eq:∀ f∈q0 e.rows e.ext,
     q5 e.cells (fT K.ag f)=e.project f:=by
   intro f hf;have obs:=List.all_eq_true.mp hcache f hf;simpa [hm] using obs
 have path':=cC
   (p:=fun f=>q5 e.cells (fT K.ag f)) (q:=e.project) eq path
 have hit':q5 e.cells table∈pool e.project e.rows s.bg s.built:=by
   rw [<- yM (p:=fun f=>q5 e.cells (fT K.ag f)) (q:=e.project) eq]
   exact hit
 rw [<- hm] at path';exact a4 hp ha0 h0 h1 hno path' (Nat.le_trans hle hsp) hit'
def cZ (j v:Nat):List Nat->List Nat
 | []=>[]
 | x::xs=>match j with | 0=>v::xs | k+1=>x::cZ k v xs
def cX (wP:List Nat):Nat->Nat->List Nat->List Nat
 | 0,_,ws=>ws
 | k+1,rem,ws =>
   if rem==0 then ws
   else cX wP k (rem>>>10) (cZ ((rem&&&15) - 1) (wP.getD ((rem>>>4)&&&63) 0) ws)
def d0 (h:Nat) (a:X3):List (List X3)->List (List X3)
 | []=>[]
 | b::bs=>match h with | 0=>(a::b)::bs | k+1=>b::d0 k a bs
abbrev BS:=List (List X3)
def eB:BS:=List.replicate 31 []
def aZ:Nat->List Nat->Nat->Nat->List Nat->List Nat
 | _,[],_,_,acc=>acc
 | lastK,[w],cur,sh,acc=>(tD lastK w cur sh acc).2.2
 | lastK,w::ws,cur,sh,acc =>
   let r:=tD 12 w cur sh acc
   aZ lastK ws r.1 r.2.1 r.2.2
def cY (lastK:Nat) (ws:List Nat):List Nat :=
 (aZ lastK ws 0 0 []).reverse
def nx (init:BS) (lastK:Nat) (ws:List Nat):BS :=
 match cY lastK ws with
 | nb::r1 =>
   let base:=r1.take nb
   match r1.drop nb with
   | nws::r2 =>
     let wsP:=r2.take nws
     match r2.drop nws with
     | nw::r3 =>
       let wP:=r3.take nw
       ((r3.drop nw).foldl (fun st d =>
         let c:=st.1+d
         let a:X3:=(wsP.getD (c&&&31) 0,cX wP 6 (c>>>5) base)
         (c,d0 (bS a) a st.2)) (0,init)).2
     | []=>init
   | []=>init
 | []=>init
def mkR (m:Q2) (rs:List (Nat×Nat)) (ext:Option Nat) (cs:List Nat)
 (sp1 sp:Nat) (b1 b2 : BS):Q5 :=
 ⟨m,rs,ext,(q0 rs ext).map fun f=>(f,q5 cs (fT m f)),cs,sp1,sp,b1,b2⟩
def d1 (n:Nat):Option Nat->Bool
 | none=>true
 | some b=>decide (b < n)
theorem bT {n:Nat} {ext:Option Nat} (h:d1 n ext=true) :
   ∀ b,ext=some b->b < n:=by intro b hb;rw [hb] at h;exact of_decide_eq_true h
def vC (e:Q5):Bool :=
 let n:=(ao e.ag).length
 let w:=2 ^ e.cells.length
 let sides:=q0 e.rows e.ext
 let aSIs:=(List.range n).filter fun i=>sides.any fun f=>f.testBit i
 let a0:=qR e.project e.rows e.ext ⟨[],[]⟩
 decide (e.spare<=3)&&d1 n e.ext &&
 e.cache.all (fun x=>decide (x.2 < w)) &&
 (sides.all fun f=>q5 e.cells (fT e.ag f)==e.project f) &&
 qY e.B1 a0&&vJ w aSIs sides e.rows e.ext a0 e.B1 &&
 e.B1.all (fun b=>b.all fun a=>qY e.B2 a&&vJ w aSIs sides e.rows e.ext a e.B2)
def v2 (e:Q5) (bs:List (List X3)):Bool :=
 let n:=(ao e.ag).length
 let w:=2 ^ e.cells.length
 let t:=q5 e.cells table
 let sides:=q0 e.rows e.ext
 let sups:=(List.range w).filter fun x=>(x&&&t)==t
 let stabs:=sups.map fun s=>(s,aW s)
 let rInfos:=wM n e.rows
 let extRows:=wE e.rows e.ext
 bs.all (fun b=>b.all fun a=>!vH w n t sups stabs rInfos sides e.rows extRows e.ext a)
theorem yB (e:Q5) (xs ys:List (List X3))
  (hx:v2 e xs=true) (hy:v2 e ys=true):v2 e (xs++ys)=true:=by unfold v2 at hx hy ⊢;dsimp only at hx hy ⊢;rw [List.all_append,hx,hy];rfl
theorem v1 (e:Q5) (hh:vC e=true)
  (h1 : v2 e (e.B2.take 8)=true) (h2 : v2 e (e.B2.drop 8)=true):e.Valid:=by
 have hb:v2 e e.B2=true:=by
  rw [<- List.take_append_drop 8 e.B2];exact yB e _ _ h1 h2
 unfold vC at hh;unfold v2 at hb;dsimp only at hh hb;simp only [Bool.and_eq_true] at hh
 exact ⟨of_decide_eq_true hh.1.1.1.1.1.1,bT hh.1.1.1.1.1.2,
  hh.1.1.1.1.2,hh.1.1.1.2,hh.1.1.2,hh.1.2,hh.2,hb⟩
theorem tU (e:Q5) (hh:vC e=true)
 (h1 : v2 e (e.B2.take 4)=true)
 (h2 : v2 e ((e.B2.drop 4).take 4)=true)
 (h3 : v2 e ((e.B2.drop 8).take 4)=true)
  (h4 : v2 e (e.B2.drop 12)=true):e.Valid:=by
 have h8 : v2 e (e.B2.drop 8)=true:=by
  rw [<- List.take_append_drop 4 (e.B2.drop 8),List.drop_drop];exact yB e _ _ h3 h4
 have h4':v2 e (e.B2.drop 4)=true:=by
  rw [<- List.take_append_drop 4 (e.B2.drop 4),List.drop_drop];exact yB e _ _ h2 h8
 have hb:v2 e e.B2=true:=by
  rw [<- List.take_append_drop 4 e.B2];exact yB e _ _ h1 h4'
 unfold vC at hh;unfold v2 at hb;dsimp only at hh hb;simp only [Bool.and_eq_true] at hh
 exact ⟨of_decide_eq_true hh.1.1.1.1.1.1,bT hh.1.1.1.1.1.2,
  hh.1.1.1.1.2,hh.1.1.1.2,hh.1.1.2,hh.1.2,hh.2,hb⟩
def tI:Nat->List Nat->List Q2
 | 0,_=>[]
 | k+1,n::r=>let p:=ny n r;p.1::tI k p.2
 | _+1,_=>[]
def mLs:List Q2:=[[(2,1),(4,0),(5,5)],[(2,1),(3,0),(5,2)],[(2,1),(3,0),(5,5)],[(1,3),(2,1),(4,0),(5,5)],[(2,1),(3,0),(5,4)],[(4,0),(5,5)],[(3,0)],[(3,0),(5,2)],[(3,0),(5,4)],[(2,1),(5,2)],[(2,1),(5,4)],[(2,1),(5,5)],[(2,1),(4,0)],[(2,1),(4,2)],[(2,1),(4,2),(5,4)],[(2,1),(4,4),(5,2)],[(2,1),(3,0)],[(1,0),(4,3),(5,5)],[(1,1),(2,3),(5,2)],[(1,1),(2,3),(5,5)],[(1,3),(4,0),(5,5)],[(1,3),(2,1),(4,0)],[(1,3),(2,1),(4,4),(5,2)],[(0,0),(4,4),(5,2)],[(0,5),(4,2)],[(0,5),(4,2),(5,4)]]
def bt0 : BS:=nx eB 12 [0x82210806100c048,0x442104420884201,0x8a2334623144625,0x82211819198c531,0x149308231080630,0xdfcbe2442102212,0x8403c806ff16221,0xc6128f457b4a82]
def bt1 : BS:=nx bt0 4 [0x82210806100c048,0x442104420884201,0x44628cc628c462b,0x8c5318a7318a233,0x4c6689cd188cc39,0x841108c03046633,0x822121483184118,0x84911841308c130,0x80a124e6101c110,0x840708231290611,0xa40be1947909d31,0xffa30efa30df22,0x80a3b0fa4314fa3,0xe403bd1aa294c3c,0x80a107679215225,0x81236306da8fdd0,0xf87d1152028403c,0x2fd1f84a21e4051,0x152028403bc8f97,0x54204a403c81210,0x98a102f785f47d6,0x90a102f7a1bff12,0xc42d0a321047f12,0xeed90806feeffc1,0x8221014209cfaf9,0xffffd0c2da94cd0,0x842100c21084037,0xf51508123f14f99,0x44202840bde3bf1,0xff577eeffffc254,0x15fff]
def er0 : Q5:=mkR (mLs.getD 0 []) [(34,5),(34,5),(40,448),(40,452),(145,324)] (some 6) [8,10,22,33] 7 3 bt0 bt1
def bt2 : BS:=nx eB 1 [0x80a10806040c208,0x442104420884201,0x8a2354623144626,0x81d588d5588c531,0xc4204a2a1082211,0x6308261044288,0xf201ef0922fc41,0xa52a3f4035f8b51,0x8df5289f19dec57,1]
def bt3 : BS:=nx bt2 9 [0x80a10806040c208,0x442104420884201,0x8d5588c5188c431,0xaa2354c6288c558,0x8c4398c515aab15,0xc56a98d5188d519,0xd462acc6aacc628,0x822118068ad46aa,0x8c204a231082a10,0xa22158261044281,0x8223082a1182210,0x2c0b082314a0611,0x4e6101461014230,0x197c142214a1214,0xb8ad5207b111241,0x89051e103de1035,0xa0f9315a21eec92,0xda509b2110e764,0x121f694452807be,0x14a01f407c80a31,0x5ffe29443df9251,0x817be3da14a0790,0x3ff840f7a29403e,0xefc774d7d4bba13,0x84052807b71f321,0x2da3e9ba1044206,0xc6f8a4c3084210,0xca107fe3fe3a10,0xf67ff7ff10bafff,0x4e3dfbf7ee84037,0x7fa0684052807bc,0xa22105efe8b4290,0xff9d0807bfbdf10,0x96430842100def1,0x8fdfa8d855ee2fa,0x3debffaa101f202,0x93bf484110817d0,0x44202bf73ec6290,0xffa3fffb92a1a10,0xdf91784a09ff030,0x88403e87e1b]
def er1 : Q5:=mkR (mLs.getD 1 []) [(257,34),(257,34),(10,196),(10,452),(81,388)] (some 2) [10,17,22,33] 7 3 bt2 bt3
def er2 : Q5:=mkR (mLs.getD 2 []) [(34,5),(34,5),(10,448),(10,452),(145,324)] (some 6) [8,10,22,33] 7 3 bt0 bt1
def er3 : Q5:=mkR (mLs.getD 3 []) [(36,10),(36,10),(48,193),(48,201),(3,200)] (some 6) [8,10,22,33] 6 3 bt0 bt1
def bt4 : BS:=nx eB 2 [0x442100c2100882a,0x841108411084030,0xc46288c48884208,0x148313a63144668,0x926108231082211,0x2403f081108c110,0xf8b7e2443e907d0,0xbd71016221e4035,0x3c]
def bt5 : BS:=nx bt4 8 [0x442100c2100882a,0x841108411084030,0x8c5188c56884208,0x8a3119a63144668,0x987318a7118a331,0x88688c4e698cd13,0x8c0520c51884110,0x842288493084110,0xc4628c4a4884248,0x88e0884c6384208,0xc2300c22284930,0xde443e905444252,0xf204a403e81203,0x88a110f744907d4,0xe58948977b2543e,0x342029407fd06d1,0x577d0887d00d210,0xe409681203dec91,0xf744907d40f201,0x2773e9069080a10,0x9fa268405280fff,0x2453fe4263ffcf7,0x812900fa0480f7b,0xf483dd1241f503c,0xf40901efc489bdf,0x1ffe6fcfd134201,0xb1f1084058ff211,0xf0a1084fe18e210,0x7ffffd8e36f62bd,0xb2a1a1ff87be7d4,0x840bc812904ff11,0x7e210b1bf6]
def er4 : Q5:=mkR (mLs.getD 0 []) [(8,192),(2,5),(32,324),(32,453),(32,469),(145,324),(145,356)] none [8,10,23,31] 6 3 bt4 bt5
def bt6 : BS:=nx eB 9 [0xc0308061008829,0x2a2108221082210,0x442134423144211,0x8c2054661144611,0x8422884248c4208,0xf8ad14400884608,0xdf45689221f4835,0x3e405e84af7]
def bt7 : BS:=nx bt6 9 [0xc0308061008829,0x522108221082210,0x442134661144231,0x446314423344611,0x442114661346631,0x841188403644613,0x849108c11084511,0xc5318403184110,0x906114c20290e10,0x442488445092212,0x886118221098c70,0x88a929261182230,0xd5075befe2af894,0x15201be85689221,0xbc7d21fa0480f50,0xd1efbf447ea9226,0xb627e24a0df4091,0x65203f407a0eac9,0xd07d61fa0480750,0x84205f57d10fa03,0x862108221080a30,0xc710a44d884204,0xa417c836dfc623d,0x3ff5481f900fff2,0x817d1fff948af90,0x8493df7ed5f453c,0xeec911de3fe6210,0xb42a3f40902fa03,0x9413fe3efbefcf7,0xfea967e210823fa,0xfe33fd1790247b0,0x1ffed0817bf]
def er5 : Q5:=mkR (mLs.getD 0 []) [(8,192),(2,5),(32,129),(32,145),(177,324)] none [8,10,22,31] 6 3 bt6 bt7
def bt8 : BS:=nx eB 11 [0x840304404184028,0x84ca88420484201,0x84c908cd9084c90,0x8407082490c4c91,0x1c19084110c4091,0x842248460884243,0x4483882203f8404,0xe201dfc568877e,0x80bf08f47bf8a94,0xa5249bfa117c250,0xb7dbdfbbf87f0]
def bt9 : BS:=nx bt8 12 [0x840304404184028,0x986288420484201,0x99211992109b210,0x9b2309b21199230,0x992139b21899218,0x992709921999231,0x9b219992389921c,0x86201e32709b238,0x642101c2048c208,0x446102421144212,0x8327080c7024230,0x8a2118227081630,0x90a418863082210,0x8c111443124c050,0x84601845909c0b0,0x8220c842648c221,0xd5d100df044503c,0x1f782ce4c1de4a3,0x98a104445288710,0xe8a105efaca44b6,0xdf092b0a110f391,0xf4852817d1147a1,0x807deb44fff1bf5,0xc877f24b028403c,0xb07d064a01c40d7,0xb40fff17d7dec54,0x24ac1ffc3c807de,0x14a01c40d7f077d,0xff1140f208b727f,0x45051d877e1eae1,0x242029403880fbc,0xb8a102fad288fd5,0xe2102fa028e4be,0x31ef88ec31afa94,0xa8a100f207ffff6,0xbca513ffc1df492,0x7da549a23a84030,0xea3fea4c578673e,0xd411084201bff11,0xbc2563ffc7a7b19,0xd1053f42ffff438,0x1e2daa5c508063f,0x80a100ff97c4778,0xa9ffe77ebe90610,0xf071fe4fa185e52,0x1477fbf7ff4427b,0x242088411080a10,0xfecd0afa28f7214,0x842e1f623054607,0x88637bffa8841d8,0xe52a884f7b3df94,0xb17b9be37bf8aff,0xefa17aff21fe210,0x8403ba125c14201,0xeca3e5ef0195308,0x24a10842110ffff,0xfffff7a100ca10,0xdf7fffcfd10d210,0xcab9df42f0842c1,0xd071694b8e840ff,0x8df1884226bffff,0x94221ffffffff2e,0xfffd089ffe84210,0xc420194208bd23f,0xf721164209fffff,0x64210842100f7ff]
def er6 : Q5:=mkR (mLs.getD 0 []) [(128,44),(64,57),(1,34),(260,51)] none [8,10,16,29] 6 3 bt8 bt9
def eD:BS:=nx eB 6 [0x841100c21008829,0x442100c20184110,0x88713447110e224,0x8a6108223081c39,0x8620888a1244830,0xea01bfc3080408,0x887d214201f4090,0x1f203bd7bf14fc4,0x5f84a11]
def fA:BS:=nx eD 2 [0x841100c21008829,0x442100c20184110,0x887130e2288e22b,0xc4511cc511c4c39,0xe663c4c31cc531,0x445118403444f13,0x926108061144310,0x442124421144850,0x8063080e1044b12,0x942429223888e10,0x20a540c53144c68,0x80a502407bc887d,0xeec920fa828403c,0x15227dec953fa23,0x892101f203b523d,0x80a7b244dff4c50,0x8403c80a5024038,0xd16f3e4c920fa82,0xc210142049407f,0xdec91477908a7d0,0xfa83e405281203,0x9321014201ee892,0x8409280fff37a7e,0x80f7e24517afa22,0x37ebe88a101fa04,0x88fff3ff9088fff,0x84f68842c295f90,0x817ffded10850f8,0x6e310d4a21fe210,0x812101f208ff27d,0xf44def422c84050,0xf40901efc48a2f5,0x1ffeefd7d114203,0x8407c807b2c4abf,0x34201e41dfc5204,0xffffb1e7f6fea15,0xe1bf7f51188420f,0xe0617e47888687f,0xcea510c292c5efd,0xef238b77fd0ff57,0x76]
def er7 : Q5:=mkR (mLs.getD 1 []) [(8,68),(32,257),(388,83),(388,83),(2,65),(2,81)] none [8,10,11,12] 6 3 eD fA
def eC:BS:=nx eB 4 [0x442100c2012402a,0x841108411084030,0xc46288c48884208,0xc6103a631446a8,0x4c208c420884431,0x3fc204423044290,0xdf8910f24480750,0xe4058887900d7e2,0xf2f3]
def f9 : BS:=nx eC 9 [0x442100c2012402a,0x841108411084030,0x8c5188c56884208,0xaa3318a2354c628,0x8c515aa3158a311,0x88689cc6298d439,0xc6100c51884110,0x8a6104429044230,0x8a7308223082210,0x2c110a94b082311,0x8c0308921482611,0x20fa21553184030,0x80f9014a0480f78,0x84451e0fc1d5854,0x24fe5e447b0eac2,0x81a501ff21b4797,0xfabbe84c3e806d0,0xe204b40901ef83,0x80a3c1f83ab0a90,0xf13b9d4c3484050,0x1fd17afa469407f,0xfd7d42fa0480f7f,0x80a502407be0fe8,0x8f07e0eac2a407c,0xe4243ff8befea62,0x2fa0480f7f1fd1f,0xa1f1084057fd7d2,0xe8a10852218e210,0x1ef83f8e38b7ffb,0x8d8941fac5f4090,0x6a407c823f8]
def er8 : Q5:=mkR (mLs.getD 1 []) [(32,257),(8,68),(2,388),(2,453),(2,469),(81,388),(81,390)] none [10,11,23,33] 6 3 eC f9
def er9 : Q5:=mkR (mLs.getD 4 []) [(8,192),(32,257),(2,324),(2,453),(2,469),(145,324),(145,326)] none [8,10,23,31] 6 3 bt4 bt5
def si : Q5:=mkR (mLs.getD 4 []) [(8,192),(32,257),(2,129),(2,145),(147,324),(324,147)] none [8,10,22,31] 6 3 bt6 bt7
def sj : Q5:=mkR (mLs.getD 2 []) [(8,192),(32,5),(2,129),(2,145),(147,324)] none [8,10,22,31] 6 3 bt6 bt7
def sk : Q5:=mkR (mLs.getD 2 []) [(8,192),(32,5),(2,324),(2,453),(2,469),(145,324),(145,326)] none [8,10,23,31] 6 3 bt4 bt5
def sn : Q5:=mkR (mLs.getD 2 []) [(128,14),(64,27),(1,34),(260,51)] none [8,10,16,29] 6 3 bt8 bt9
set_option maxHeartbeats 0 in
theorem eN:vC er0=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem f7 : v2 er0 (er0.B2.take 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem eX:v2 er0 (er0.B2.drop 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem eM:vC er1=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem f6 : v2 er1 (er1.B2.take 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem eW:v2 er1 (er1.B2.drop 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem eL:vC er2=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem f5 : v2 er2 (er2.B2.take 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem eV:v2 er2 (er2.B2.drop 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem eK:vC er3=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem f4 : v2 er3 (er3.B2.take 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem eU:v2 er3 (er3.B2.drop 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem eJ:vC er4=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem f3 : v2 er4 (er4.B2.take 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem eT:v2 er4 (er4.B2.drop 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem eI:vC er5=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem f2 : v2 er5 (er5.B2.take 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem eS:v2 er5 (er5.B2.drop 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem eH:vC er6=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem f1 : v2 er6 (er6.B2.take 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem eR:v2 er6 (er6.B2.drop 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem eG:vC er7=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem f0 : v2 er7 (er7.B2.take 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem eQ:v2 er7 (er7.B2.drop 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem eF:vC er8=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem eZ:v2 er8 (er8.B2.take 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem eP:v2 er8 (er8.B2.drop 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem eE:vC er9=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem eY:v2 er9 (er9.B2.take 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem eO:v2 er9 (er9.B2.drop 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dE:vC si=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dM:v2 si (si.B2.take 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dI:v2 si (si.B2.drop 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dD:vC sj=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dL:v2 sj (sj.B2.take 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dH:v2 sj (sj.B2.drop 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dC:vC sk=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dK:v2 sk (sk.B2.take 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dG:v2 sk (sk.B2.drop 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dB:vC sn=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dJ:v2 sn (sn.B2.take 8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem dF:v2 sn (sn.B2.drop 8)=true:=by decide +kernel
def rs:List Q5:=[er0,er1,er2,er3,er4,er5,er6,er7,er8,er9,si,sj,sk,sn]
theorem bV:∀ e∈rs,e.Valid:=by
 intro e he;simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at he
 rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 . exact v1 er0 eN f7 eX
 . exact v1 er1 eM f6 eW
 . exact v1 er2 eL f5 eV
 . exact v1 er3 eK f4 eU
 . exact v1 er4 eJ f3 eT
 . exact v1 er5 eI f2 eS
 . exact v1 er6 eH f1 eR
 . exact v1 er7 eG f0 eQ
 . exact v1 er8 eF eZ eP
 . exact v1 er9 eE eY eO
 . exact v1 si dE dM dI
 . exact v1 sj dD dL dH
 . exact v1 sk dC dK dG
 . exact v1 sn dB dJ dF
def sMk:List Q1.Pair->Nat
 | []=>0
 | a::rs=>(a.1&&&a.2)|||sMk rs
def pMS (m a:Nat) (pa:Bool):Nat:=if pa then m&&&a else m
def rMk (p:Nat):List Q1.Pair->Nat
 | []=>56321418995
 | a::rs=>pMS (pMS (rMk p rs) a.1 (a.1.testBit p)) a.2 (a.2.testBit p)
def pBs:List Nat:=[16,21,8,25,22,3,19,2,29,33,11,17,12,23,31,14,20,30]
theorem d6 : ∀ p∈pBs,p < 36/\table.testBit p=true:=by
 intro p hp
 have h:pBs.all (fun x=>decide (x < 36)&&table.testBit x)=true:=by decide +kernel
 simpa [Bool.and_eq_true] using List.all_eq_true.mp h p hp
theorem d9 (rs:List Q1.Pair) (p:Nat) :
   (sMk rs).testBit p=rs.any (Q1.qg p):=by
 induction rs with
 | nil=>simp [sMk]
 | cons a rs ih=>simp [sMk,Q1.qg,Nat.testBit_or,Nat.testBit_and,ih]
theorem dA (p n:Nat) (rs:List Q1.Pair) :
   (rMk p rs).testBit n=((56321418995 : Nat).testBit n&&!rs.any (Q1.ew p n)):=by
 induction rs with
 | nil=>simp [rMk]
 | cons a rs ih =>
   simp only [rMk,pMS,List.any_cons,Bool.not_or,Q1.ew]
   cases h1 : a.1.testBit p <;> cases h2 : a.2.testBit p <;>
     simp [Nat.testBit_and,ih] <;>
     cases (56321418995 : Nat).testBit n <;> cases a.1.testBit n <;> cases a.2.testBit n <;>
     cases rs.any (Q1.ew p n) <;> rfl
theorem tLP:table < 2 ^ 36:=by decide +kernel
theorem nMT (n:Nat):(56321418995 : Nat).testBit n=(decide (n < 36)&&!table.testBit n):=by
 have heq:(56321418995 : Nat)=((1<<<36) - 1)&&&(((1<<<36) - 1) ^^^ table):=by decide +kernel
 rw [heq,Nat.testBit_and,Nat.testBit_xor]
 have hm:(1<<<36) - 1=2 ^ 36 - 1:=by simp [Nat.shiftLeft_eq]
 rw [hm,Nat.testBit_two_pow_sub_one]
 by_cases hn : n < 36
 . cases table.testBit n <;> simp [hn]
 . simp [hn]
def qT (rs:List Q1.Pair):Bool :=
 (table&&&sMk rs)==table&&pBs.all fun p=>rMk p rs==0
theorem y6 {rs:List Q1.Pair}
   (h:Q1.qt rs=true):qT rs=true:=by
 unfold qT;simp only [Bool.and_eq_true,beq_iff_eq];constructor
 . apply Nat.eq_of_testBit_eq;intro p;rw [Nat.testBit_and]
   cases hp : table.testBit p
   . rfl
   . have hlt:p < 36:=by
       by_contra hge
       have hf : table.testBit p = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le tLP (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)));rw [hf] at hp;cases hp
     have h1:=List.all_eq_true.mp h p (List.mem_range.mpr hlt);simp only [hp,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h1
     have hs:(sMk rs).testBit p=true:=by rw [d9];exact h1.1
     simp [hs]
 . apply List.all_eq_true.mpr;intro p hp;obtain ⟨hlt,htp⟩:=d6 p hp
   have h1:=List.all_eq_true.mp h p (List.mem_range.mpr hlt);simp only [htp,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h1;rw [beq_iff_eq];apply Nat.eq_of_testBit_eq;intro n;rw [dA,nMT,Nat.zero_testBit]
   by_cases hn : n < 36
   . cases htn : table.testBit n
     . have h2:=List.all_eq_true.mp h1.2 n (List.mem_range.mpr hn)
       simp only [htn,Bool.false_or] at h2;simp [hn,h2]
     . simp [hn]
   . simp [hn]
def zK (b0 b1 b2 b3 b4 b5 c0 c1 c2 c3 c4 c5 : Bool):Nat :=
 ((if b0 then 63 else 0)|||(if b1 then 4032 else 0)|||(if b2 then 258048 else 0) |||
  (if b3 then 16515072 else 0)|||(if b4 then 1056964608 else 0)|||(if b5 then 67645734912 else 0)) |||
 ((if c0 then 1090785345 else 0)|||(if c1 then 2181570690 else 0)|||(if c2 then 4363141380 else 0) |||
  (if c3 then 8726282760 else 0)|||(if c4 then 17452565520 else 0)|||(if c5 then 34905131040 else 0))
theorem a9 (b:Bool) (x i:Nat) :
  (if b then x else 0).testBit i=(b&&x.testBit i):=by
 cases b <;> simp
theorem vU {x i:Nat} (hx:x < 2 ^ 36) (hi:36<=i):x.testBit i=false :=
 Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))
theorem bE (f:Nat->Bool) (i:Nat) :
 (zK (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11)).testBit i =
   (decide (i < 36)&&(f (i / 6)||f (6+i % 6))):=by
 by_cases hi : i < 36
 . have hcheck:∀ (k:Fin 36),
     (63 : Nat).testBit k.val=(k.val / 6==0)/\(4032 : Nat).testBit k.val=(k.val / 6==1) ∧
     (258048 : Nat).testBit k.val=(k.val / 6==2)/\(16515072 : Nat).testBit k.val=(k.val / 6==3) ∧
     (1056964608 : Nat).testBit k.val=(k.val / 6==4)/\(67645734912 : Nat).testBit k.val=(k.val / 6==5) ∧
     (1090785345 : Nat).testBit k.val=(k.val % 6==0)/\(2181570690 : Nat).testBit k.val=(k.val % 6==1) ∧
     (4363141380 : Nat).testBit k.val=(k.val % 6==2)/\(8726282760 : Nat).testBit k.val=(k.val % 6==3) ∧
     (17452565520 : Nat).testBit k.val=(k.val % 6==4)/\(34905131040 : Nat).testBit k.val=(k.val % 6==5):=by
     decide +kernel
   obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩:=hcheck ⟨i,hi⟩
   have hrow:((f 0&&(i / 6==0))||(f 1&&(i / 6==1))||(f 2&&(i / 6==2)) ||
       (f 3&&(i / 6==3))||(f 4&&(i / 6==4))||(f 5&&(i / 6==5)))=f (i / 6):=by
     have hr6 : i / 6 < 6:=by omega
     generalize i / 6 = r at hr6 ⊢
     match r,hr6 with
     | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_=>simp
     | _+6,h=>omega
   have hcol:((f 6&&(i % 6==0))||(f 7&&(i % 6==1))||(f 8&&(i % 6==2)) ||
       (f 9&&(i % 6==3))||(f 10&&(i % 6==4))||(f 11&&(i % 6==5)))=f (6+i % 6):=by
     have hc6 : i % 6 < 6:=by omega
     generalize i % 6 = c at hc6 ⊢
     match c,hc6 with
     | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_=>simp
     | _+6,h=>omega
   simp only [zK,Nat.testBit_or,a9,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,
     hi,decide_true,Bool.true_and,hrow,hcol]
 . have hge:36<=i:=Nat.le_of_not_lt hi
   have h36 : (63:Nat)<2^36/\(4032:Nat)<2^36/\(258048:Nat)<2^36/\(16515072:Nat)<2^36 ∧
       (1056964608:Nat)<2^36/\(67645734912:Nat)<2^36/\(1090785345:Nat)<2^36/\(2181570690:Nat)<2^36 ∧
       (4363141380:Nat)<2^36/\(8726282760:Nat)<2^36/\(17452565520:Nat)<2^36/\(34905131040:Nat)<2^36:=by decide
   obtain ⟨l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11⟩:=h36
   simp only [zK,Nat.testBit_or,a9,hi,decide_false,Bool.false_and,
     vU l0 hge,vU l1 hge,vU l2 hge,vU l3 hge,vU l4 hge,vU l5 hge,
     vU l6 hge,vU l7 hge,vU l8 hge,vU l9 hge,vU l10 hge,vU l11 hge,
     Bool.and_false,Bool.or_self]
def qF (m:Finite.Q2):List Nat :=
 let cs:=ao m
 let r0:=Finite.bu cs 0;let r1:=Finite.bu cs 1;let r2:=Finite.bu cs 2
 let r3:=Finite.bu cs 3;let r4:=Finite.bu cs 4;let r5:=Finite.bu cs 5
 let c0:=Finite.bu cs 6;let c1:=Finite.bu cs 7;let c2:=Finite.bu cs 8
 let c3:=Finite.bu cs 9;let c4:=Finite.bu cs 10;let c5:=Finite.bu cs 11
 (List.range cs.length).map fun v =>
  zK (r0==v) (r1==v) (r2==v) (r3==v) (r4==v) (r5==v)
   (c0==v) (c1==v) (c2==v) (c3==v) (c4==v) (c5==v)
def aQ:List Nat->Nat->Nat
 | [],_=>0
 | w::ws,mask=>(if mask.testBit 0 then w else 0)|||aQ ws (mask>>>1)
theorem zU (ws:List Nat) (mask i:Nat) :
 (aQ ws mask).testBit i=true ↔
     ∃ v,∃ hv:v < ws.length,mask.testBit v=true/\(ws[v]'hv).testBit i=true:=by
 induction ws generalizing mask with
 | nil=>simp [aQ]
 | cons w ws ih =>
   simp only [aQ,Nat.testBit_or,Bool.or_eq_true,ih]
   constructor
   . rintro (h0 | ⟨v,hv,hm,hw⟩)
     . cases htb : mask.testBit 0
       . simp [htb] at h0
       . simp only [htb,ite_true] at h0;exact ⟨0,Nat.zero_lt_succ _,htb,h0⟩
     . exact ⟨v+1,Nat.succ_lt_succ hv,by rw [Nat.testBit_shiftRight,Nat.add_comm] at hm;exact hm,hw⟩
   . rintro ⟨v,hv,hm,hw⟩
     cases v with
     | zero=>left;simp only [List.getElem_cons_zero] at hw;simp [hm,hw]
     | succ v=>right;exact ⟨v,Nat.lt_of_succ_lt_succ hv,by rw [Nat.testBit_shiftRight,Nat.add_comm];exact hm,hw⟩
theorem yA (m:Finite.Q2) (mask:Nat)
 (hdom:∀ v,mask.testBit v=true->v < (ao m).length) :
   aQ (qF m) mask=fT m mask:=by
 apply Nat.eq_of_testBit_eq;intro i;apply Bool.eq_iff_iff.mpr;rw [zU,fT,cd]
 have hcw:∀ (v:Nat) (hv:v < (qF m).length),
     ((qF m)[v]'hv).testBit i =
     (decide (i < 36)&&(Finite.bu (ao m) (i / 6)==v||Finite.bu (ao m) (6+i % 6)==v)):=by
   intro v hv;simp only [qF,List.getElem_map,List.getElem_range]
   exact bE (fun k=>Finite.bu (ao m) k==v) i
 constructor
 . rintro ⟨v,hv,hm,hw⟩
   rw [hcw v hv,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at hw
   refine ⟨hw.1,?_⟩
   rcases hw.2 with h1 | h2
   . simp [h1,hm]
   . simp [h2,hm]
 . rintro ⟨hi,hor⟩;simp only [Bool.or_eq_true] at hor
   rcases hor with h1 | h2
   . have hlt:Finite.bu (ao m) (i / 6) < (qF m).length:=by simpa [qF] using hdom _ h1
     refine ⟨Finite.bu (ao m) (i / 6),hlt,h1,?_⟩
     rw [hcw _ hlt];simp [hi]
   . have hlt:Finite.bu (ao m) (6+i % 6) < (qF m).length:=by simpa [qF] using hdom _ h2
     refine ⟨Finite.bu (ao m) (6+i % 6),hlt,h2,?_⟩
     rw [hcw _ hlt];simp [hi]
def wZ (cw:List Nat) (cols:List (List Nat)):List Q1.Pair :=
 let rows:=(cols.head?.getD []).length
 (List.range rows).map fun j=>let (a,b):=gU cols j;(aQ cw a,aQ cw b)
theorem yI (m a b:Nat) (pa pb:Bool) :
   pMS (pMS m a pa) b pb=pMS (pMS m b pb) a pa:=by
 unfold pMS;cases pa <;> cases pb
 . rfl
 . rfl
 . rfl
 . apply Nat.eq_of_testBit_eq;intro k;simp only [ite_true,Nat.testBit_and]
   cases m.testBit k <;> cases a.testBit k <;> cases b.testBit k <;> rfl
theorem c6 (x:Q1.Pair) (rs:List Q1.Pair) :
   sMk (gX x rs)=(x.1&&&x.2)|||sMk rs:=by
 induction rs with
 | nil=>rfl
 | cons y ys ih =>
   unfold gX;split
   . rfl
   . simp only [sMk,ih];apply Nat.eq_of_testBit_eq;intro k;simp only [Nat.testBit_or,Nat.testBit_and]
     cases x.1.testBit k <;> cases x.2.testBit k <;> cases y.1.testBit k <;> cases y.2.testBit k <;> cases (sMk ys).testBit k <;> rfl
theorem bZ (ps:List Q1.Pair):sMk (gI ps)=sMk ps:=by
 induction ps with | nil=>rfl | cons x xs ih=>change sMk (gX x (gI xs))=_;rw [c6,ih];rfl
theorem cM (ps:List Q1.Pair):sMk (ps.map g2)=sMk ps:=by
 induction ps with
 | nil=>rfl
 | cons x xs ih =>
   simp only [List.map_cons,sMk,g2,ih];congr 1
   by_cases h : x.1 <= x.2
   . have h1 : min x.1 x.2=x.1:=by omega
     have h2 : max x.1 x.2=x.2:=by omega
     rw [h1,h2]
   . have h1 : min x.1 x.2=x.2:=by omega
     have h2 : max x.1 x.2=x.1:=by omega
     rw [h1,h2];apply Nat.eq_of_testBit_eq;intro k;simp only [Nat.testBit_and,Bool.and_comm]
theorem cA (p:Nat) (x:Q1.Pair) (rs:List Q1.Pair) :
   rMk p (gX x rs)=pMS (pMS (rMk p rs) x.1 (x.1.testBit p)) x.2 (x.2.testBit p):=by
 induction rs with
 | nil=>rfl
 | cons y ys ih =>
   unfold gX;split
   . rfl
   . change pMS (pMS (rMk p (gX x ys)) y.1 (y.1.testBit p)) y.2 (y.2.testBit p) =
       pMS (pMS (pMS (pMS (rMk p ys) y.1 (y.1.testBit p)) y.2 (y.2.testBit p)) x.1 (x.1.testBit p)) x.2 (x.2.testBit p)
     rw [ih,yI _ x.2 y.1,yI _ x.1 y.1,yI _ x.2 y.2,yI _ x.1 y.2]
theorem c9 (p:Nat) (ps:List Q1.Pair):rMk p (gI ps)=rMk p ps:=by
 induction ps with | nil=>rfl | cons x xs ih=>change rMk p (gX x (gI xs))=_;rw [cA,ih];rfl
theorem cO (p:Nat) (ps:List Q1.Pair):rMk p (ps.map g2)=rMk p ps:=by
 induction ps with
 | nil=>rfl
 | cons x xs ih =>
   change pMS (pMS (rMk p (xs.map g2)) (min x.1 x.2) ((min x.1 x.2).testBit p)) (max x.1 x.2) ((max x.1 x.2).testBit p) =
     pMS (pMS (rMk p xs) x.1 (x.1.testBit p)) x.2 (x.2.testBit p)
   rw [ih]
   by_cases h : x.1 <= x.2
   . have h1 : min x.1 x.2=x.1:=by omega
     have h2 : max x.1 x.2=x.2:=by omega
     rw [h1,h2]
   . have h1 : min x.1 x.2=x.2:=by omega
     have h2 : max x.1 x.2=x.1:=by omega
     rw [h1,h2];exact yI _ _ _ _ _
theorem wL {m:Finite.Q2} {cols:List (List Nat)}
 (hlen:cols.length=(ao m).length) :
   da m cols=gI ((wZ (qF m) cols).map g2):=by
 unfold da wZ;dsimp only;congr 1;rw [List.map_map];apply List.map_congr_left;intro j _;simp only [Function.comp_apply,gU]
 have ha:=yA m (gQ cols.length fun v=>((cols.getD v []).getD j 0).testBit 0)
   (fun v hv=> by rw [cd] at hv;omega)
 have hb:=yA m (gQ cols.length fun v=>((cols.getD v []).getD j 0).testBit 1)
   (fun v hv=> by rw [cd] at hv;omega)
 rw [ha,hb]
theorem yS {m:Finite.Q2} {cols:List (List Nat)}
 (hlen:cols.length=(ao m).length) :
   qT (wZ (qF m) cols)=qT (da m cols):=by rw [wL hlen];unfold qT;simp only [bZ,cM,c9,cO]
def cT (p m:Nat):List Q1.Pair->Bool
 | []=>m==0
 | a::rs =>
   let m':=pMS (pMS m a.1 (a.1.testBit p)) a.2 (a.2.testBit p)
   if m'==0 then true else cT p m' rs
theorem zM (m r a:Nat) (pa:Bool) :
   pMS m a pa&&&r=m&&&pMS r a pa:=by
 unfold pMS;cases pa
 . rfl
 . apply Nat.eq_of_testBit_eq;intro k;simp only [ite_true,Nat.testBit_and]
   cases m.testBit k <;> cases a.testBit k <;> cases r.testBit k <;> rfl
theorem cI (m a:Nat) (pa:Bool) (h:m&&&56321418995=m) :
   pMS m a pa&&&56321418995=pMS m a pa:=by
 unfold pMS;cases pa
 . exact h
 . apply Nat.eq_of_testBit_eq;intro k
   have hk:=congrArg (·.testBit k) h
   simp only [ite_true,Nat.testBit_and] at hk ⊢
   cases h1 : m.testBit k <;> cases h2 : a.testBit k <;> cases h3 : (56321418995 : Nat).testBit k <;> simp_all
theorem bG (p:Nat) (rs:List Q1.Pair) :
   ∀ m:Nat,m&&&56321418995=m->m&&&rMk p rs=0->cT p m rs=true:=by
 induction rs with
 | nil =>
   intro m hsub hm;dsimp only [rMk] at hm;rw [hsub] at hm;simp [cT,hm]
 | cons a rs ih =>
   intro m hsub hm;dsimp only [cT]
   cases hne : (pMS (pMS m a.1 (a.1.testBit p)) a.2 (a.2.testBit p) == 0)
   . simp only [Bool.false_eq_true,ite_false]
     apply ih _ (cI _ _ _ (cI _ _ _ hsub));rw [zM,zM,yI];exact hm
   . simp
def vL (rs:List Q1.Pair):Bool :=
 (pBs.all fun p=>cT p 56321418995 rs)&&(table&&&sMk rs)==table
theorem w4 {rs:List Q1.Pair}
   (h:qT rs=true):vL rs=true:=by
 unfold qT at h;unfold vL;simp only [Bool.and_eq_true,beq_iff_eq] at h ⊢
 refine ⟨List.all_eq_true.mpr fun p hp => ?_,h.1⟩
 have hr0 : rMk p rs=0:=beq_iff_eq.mp (List.all_eq_true.mp h.2 p hp);exact bG p rs 56321418995 (by decide) (by rw [hr0];decide)
def it:Nat→Bool
 | 0=>false
 | k+1=>((k+1)&&&k) != 0
def wT:Nat→Nat→Bool
 | 0,0=>false
 | 0,b+1=>((b+1)&&&b) != 0
 | a+1,0=>((a+1)&&&a) != 0
 | _+1,_+1=>true
theorem yQ {m i j:Nat} (hlt:i < j)
   (hi:m.testBit i=true) (hj:m.testBit j=true):(m - 1).testBit j=true:=by
 have hmod_bit:(m % 2 ^ j).testBit i=true:=by
   rw [Nat.testBit_mod_two_pow];simp [hlt,hi]
 have hmod_pos:0 < m % 2 ^ j:=by
   by_contra h0
   have hz:m % 2 ^ j=0:=by omega
   rw [hz,Nat.zero_testBit] at hmod_bit;cases hmod_bit
 have hmod_lt:m % 2 ^ j < 2 ^ j:=Nat.mod_lt m (Nat.two_pow_pos j)
 have hsub:m - 1=2 ^ j*(m / 2 ^ j)+(m % 2 ^ j - 1):=by
   have hdm:=Nat.div_add_mod m (2 ^ j);omega
 have hdiv:(m - 1) / 2 ^ j=m / 2 ^ j:=by
   rw [hsub,Nat.mul_add_div (Nat.two_pow_pos j),Nat.div_eq_of_lt (show m % 2 ^ j - 1 < 2 ^ j by omega),Nat.add_zero]
 rw [Nat.testBit_eq_decide_div_mod_eq,hdiv,← Nat.testBit_eq_decide_div_mod_eq];exact hj
theorem w6 {m i j:Nat} (hij:i≠j)
   (hi:m.testBit i=true) (hj:m.testBit j=true):it m=true:=by
 cases m with
 | zero=>rw [Nat.zero_testBit] at hi;cases hi
 | succ k =>
   have haux:∀ {a b:Nat},a < b→(k+1).testBit a=true→(k+1).testBit b=true→(k+1)&&&k≠0:=by
     intro a b hlt ha hb h0
     have hbit:((k+1)&&&k).testBit b=true:=by
       have hsub:k=(k+1) - 1:=by omega
       rw [Nat.testBit_and,hb,hsub,yQ hlt ha hb];rfl
     rw [h0,Nat.zero_testBit] at hbit;cases hbit
   have hne:(k+1)&&&k≠0:=by
     rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
     . exact haux hlt hi hj
     . exact haux hlt hj hi
   simp [it,hne]
theorem yO {a b i j:Nat} (ha:a.testBit i=true) (hb:b.testBit j=true) :
   wT a b=true:=by
 cases a with
 | zero=>rw [Nat.zero_testBit] at ha;cases ha
 | succ a' =>
   cases b with
   | zero=>rw [Nat.zero_testBit] at hb;cases hb
   | succ b'=>rfl
theorem aA {a b i j:Nat} (hij:i≠j) (hi:a.testBit i=true) (hj:a.testBit j=true) :
   wT a b=true:=by
 have h2:=w6 hij hi hj
 cases a with
 | zero=>rw [Nat.zero_testBit] at hi;cases hi
 | succ a' =>
   cases b with
   | zero=>simpa [wT,it] using h2
   | succ b'=>rfl
theorem zR {a b i j:Nat} (hij:i≠j) (hi:b.testBit i=true) (hj:b.testBit j=true) :
   wT a b=true:=by
 have h2:=w6 hij hi hj
 cases a with
 | zero =>
   cases b with
   | zero=>rw [Nat.zero_testBit] at hi;cases hi
   | succ b'=>simpa [wT,it] using h2
 | succ a' =>
   cases b with
   | zero=>rw [Nat.zero_testBit] at hi;cases hi
   | succ b'=>rfl
def qM (p:Nat→Bool):List Nat→Nat
 | []=>0
 | x::xs=>(if p x then 1 else 0)+2*qM p xs
theorem qC (p:Nat→Bool) (xs:List Nat) (j:Nat) :
   (qM p xs).testBit j=(if j < xs.length then p (xs.getD j 0) else false):=by
 induction xs generalizing j with
 | nil=>simp [qM]
 | cons x xs ih =>
   cases j with
   | zero =>
     simp only [qM,Nat.testBit_zero,List.length_cons,Nat.zero_lt_succ,ite_true,List.getD_cons_zero]
     cases p x <;> simp
   | succ k =>
     have hdiv:((if p x then 1 else 0)+2*qM p xs) / 2=qM p xs:=by
       cases p x <;> simp;omega
     simp only [qM,Nat.testBit_succ,hdiv,ih,List.length_cons,Nat.succ_lt_succ_iff,List.getD_cons_succ]
theorem y3 {a b:Nat} (h:∀ j,a.testBit j=true→b.testBit j=true) :
   a&&&b=a:=by
 apply Nat.eq_of_testBit_eq;intro j;rw [Nat.testBit_and]
 cases ha: a.testBit j
 . rfl
 . simp [h j ha]
theorem wF {a R:Nat} (h:∀ j < R,a.testBit j=true) :
   a&&&((1<<<R) - 1)=(1<<<R) - 1:=by
 have hm:(1<<<R) - 1=2 ^ R - 1:=by simp [Nat.shiftLeft_eq]
 rw [hm];apply Nat.eq_of_testBit_eq;intro j;rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one]
 by_cases hj: j < R
 . simp [hj,h j hj]
 . simp [hj]
theorem vM {R j:Nat} (hj:j < R):((1<<<R) - 1).testBit j=true:=by
 have hm:(1<<<R) - 1=2 ^ R - 1:=by simp [Nat.shiftLeft_eq]
 rw [hm,Nat.testBit_two_pow_sub_one];simp [hj]
structure Q0 where
 col  : List Nat
 rmask:Nat
 p1   : Nat
 p2   : Nat
 b0   : Nat
 b1   : Nat
 crit:Bool
 sat  : Bool
def q8 (n u:Nat) (arcs:Arcs) (v:Nat) (col:List Nat):Q0 :=
 let br:=!u.testBit v
 let cap:=fN n u arcs v
 { col:=col
   rmask:=qM (· != 0) col
   p1:=qM (·==1) col
   p2:=qM (·==2) col
   b0:=qM (fun x=>x.testBit 0) col
   b1:=qM (fun x=>x.testBit 1) col
   crit:=br&&Nat.ble cap (iE col)
   sat:=br&&Nat.ble cap (used col) }
def bU (d:List Q0):Nat:=d.foldl (fun acc ci=>acc|||ci.rmask) 0
theorem zN (d:List Q0) (init j:Nat) :
 (d.foldl (fun acc ci=>acc|||ci.rmask) init).testBit j =
   (init.testBit j||d.any (fun ci=>ci.rmask.testBit j)):=by
 induction d generalizing init with
 | nil=>simp
 | cons ci rest ih =>
   simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
def vG (lo:Nat):Nat->Nat->Nat
 | 0,_=>0
 | k+1,m=>(if m.testBit (lo+k) then 1 else 0)+vG lo k m
def q7 (lo:Nat):Nat->Nat->Nat
 | 0,_=>0
 | k+1,m=>(if m.testBit (lo+k) then 0 else 1)+q7 lo k m
theorem vQ (lo:Nat):∀ k a b,
   q7 lo k a<=q7 lo k (a|||b)+vG lo k b
 | 0,_,_=>Nat.le_refl 0
 | k+1,a,b=> by
   simp only [q7,vG,Nat.testBit_or]
   have ih:=vQ lo k a b
   cases a.testBit (lo + k) <;> cases b.testBit (lo + k) <;> simp <;> omega
theorem qV (lo:Nat):∀ k m,
 (∀ j,j < k->m.testBit (lo+j)=true)->q7 lo k m=0
 | 0,_,_=>rfl
 | k+1,m,h=> by
   simp only [q7,h k (Nat.lt_succ_self k),ite_true,Nat.zero_add]
   exact qV lo k m (fun j hj=>h j (Nat.lt_succ_of_lt hj))
theorem wS (lo:Nat):∀ k,q7 lo k 0=k
 | 0=>rfl
 | k+1=> by
   simp only [q7,Nat.zero_testBit,Bool.false_eq_true,ite_false]
   rw [wS lo k];omega
def zX (lo extra:Nat) (d:List Q0):Nat :=
 d.foldl (fun acc ci=>let v:=vG lo extra ci.rmask;if acc < v then v else acc) 0
theorem bM (lo extra:Nat) (d:List Q0) (init:Nat) :
   init<=d.foldl (fun acc ci=>let v:=vG lo extra ci.rmask;if acc < v then v else acc) init:=by
 induction d generalizing init with
 | nil=>exact Nat.le_refl _
 | cons ci rest ih =>
   simp only [List.foldl_cons]
   have h1 : init<=(let v:=vG lo extra ci.rmask;if init < v then v else init):=by
     dsimp only;split <;> omega
   exact Nat.le_trans h1 (ih _)
theorem aX {lo extra:Nat} {d:List Q0} {ci:Q0} (h:ci∈d) :
   vG lo extra ci.rmask<=zX lo extra d:=by
 unfold zX
 suffices ∀ init,vG lo extra ci.rmask ≤
     d.foldl (fun acc x=>let v:=vG lo extra x.rmask;if acc < v then v else acc) init from this 0
 induction d with
 | nil => cases h
 | cons x rest ih =>
   intro init;simp only [List.foldl_cons]
   rcases List.mem_cons.mp h with rfl | hr
   . have h1 : vG lo extra ci.rmask ≤
         (let v:=vG lo extra ci.rmask;if init < v then v else init):=by
       dsimp only;split <;> omega
     exact Nat.le_trans h1 (bM lo extra rest _)
   . exact ih hr _
def wH (d:List Q0):Nat:=d.foldl (fun acc ci=>acc|||ci.b0) 0
def wG (d:List Q0):Nat:=d.foldl (fun acc ci=>acc|||ci.b1) 0
theorem aG (d:List Q0) (init j:Nat) :
   (d.foldl (fun acc ci=>acc|||ci.b0) init).testBit j =
   (init.testBit j||d.any (fun ci=>ci.b0.testBit j)):=by
 induction d generalizing init with
 | nil=>simp
 | cons ci rest ih=>simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
theorem aF (d:List Q0) (init j:Nat) :
   (d.foldl (fun acc ci=>acc|||ci.b1) init).testBit j =
   (init.testBit j||d.any (fun ci=>ci.b1.testBit j)):=by
 induction d generalizing init with
 | nil=>simp
 | cons ci rest ih=>simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
def wQM (arcs:Arcs) (ub0 ub1:List Nat) (b:Nat):Option (Nat×Nat) :=
 arcs.foldl (fun acc ab =>
   if ab.2==b&&Nat.blt ab.1 ub0.length then
     let m0:=ub0.getD ab.1 0;let m1:=ub1.getD ab.1 0
     match acc with | none=>some (m0,m1) | some (a0,a1)=>some (a0&&&m0,a1&&&m1)
   else acc) none
theorem tS {arcs:Arcs} {ub0 ub1:List Nat} {b:Nat} {ci:Q0}
  (hall:∀ ab∈arcs,ab.2=b->ab.1 < ub0.length->ci.b0&&&ub0.getD ab.1 0=ci.b0∧ci.b1&&&ub1.getD ab.1 0=ci.b1):
  match wQM arcs ub0 ub1 b with
  | none=>True
  | some (m0,m1)=>ci.b0&&&m0=ci.b0∧ci.b1&&&m1=ci.b1:=by
  unfold wQM
  suffices ∀ (xs:Arcs) (acc:Option (Nat×Nat)),
    (match acc with | none=>True | some (a0,a1)=>ci.b0&&&a0=ci.b0∧ci.b1&&&a1=ci.b1) ->
    (∀ ab∈xs,ab.2=b->ab.1 < ub0.length->ci.b0&&&ub0.getD ab.1 0=ci.b0∧ci.b1&&&ub1.getD ab.1 0=ci.b1) ->
    match xs.foldl (fun acc ab =>
      if ab.2==b&&Nat.blt ab.1 ub0.length then
        let m0:=ub0.getD ab.1 0;let m1:=ub1.getD ab.1 0
        match acc with | none=>some (m0,m1) | some (a0,a1)=>some (a0&&&m0,a1&&&m1)
      else acc) acc with
    | none=>True
    | some (m0,m1)=>ci.b0&&&m0=ci.b0∧ci.b1&&&m1=ci.b1 from this arcs none trivial hall
  intro xs;induction xs with
  | nil=>intro acc hacc _;exact hacc
  | cons ab rest ih=>
    intro acc hacc hxs;simp only [List.foldl_cons]
    have hrest:=fun y hy=>hxs y (List.mem_cons_of_mem _ hy)
    by_cases hc:(ab.2==b&&Nat.blt ab.1 ub0.length)=true
    . rw [ite_eq_left hc]
      have ⟨hb,ha⟩:=Bool.and_eq_true_iff.mp hc
      have ⟨h0,h1⟩:=hxs ab List.mem_cons_self (beq_iff_eq.mp hb) (Nat.blt_eq.mp ha)
      cases acc with
      | none=>exact ih _ ⟨h0,h1⟩ hrest
      | some p=>
        rcases p with ⟨a0,a1⟩;dsimp only at hacc
        apply ih _ _ hrest
        refine ⟨y3 fun j hj=>?_,y3 fun j hj=>?_⟩
        . rw [Nat.testBit_and,Bool.and_eq_true]
          have t1:=congrArg (·.testBit j) hacc.1;rw [Nat.testBit_and,hj,Bool.true_and] at t1
          have t2:=congrArg (·.testBit j) h0;rw [Nat.testBit_and,hj,Bool.true_and] at t2
          exact ⟨t1,t2⟩
        . rw [Nat.testBit_and,Bool.and_eq_true]
          have t1:=congrArg (·.testBit j) hacc.2;rw [Nat.testBit_and,hj,Bool.true_and] at t1
          have t2:=congrArg (·.testBit j) h1;rw [Nat.testBit_and,hj,Bool.true_and] at t2
          exact ⟨t1,t2⟩
    . rw [ite_eq_right hc];exact ih acc hacc hrest
def wQ (arcs:Arcs) (ub0 ub1 : List Nat):Nat->List (List Q0)->List (List Q0)
 | _,[]=>[]
 | b,d::rest =>
   (match wQM arcs ub0 ub1 b with
    | none=>d
    | some (m0,m1)=>d.filter fun ci=>Nat.beq (ci.b0&&&m0) ci.b0&&Nat.beq (ci.b1&&&m1) ci.b1)::wQ arcs ub0 ub1 (b+1) rest
def qQ (arcs:Arcs) (doms:List (List Q0)):List (List Q0) :=
 wQ arcs (doms.map wH) (doms.map wG) 0 doms
def vF {α : Type} : Nat->List α -> List (Nat × α)
 | _,[]=>[]
 | k,x::xs=>(k,x)::vF (k+1) xs
theorem wX {α : Type} : ∀ {k:Nat} {xs:List α} {v:Nat} {x : α},
 (v,x)∈vF k xs->∃ j,∃ hj:j < xs.length,v=k+j/\xs[j]'hj=x
 | _,[],_,_,hm => by cases hm
 | k,a::as,v,x,hm=> by
   rcases List.mem_cons.mp hm with h0 | h1
   . cases h0;exact ⟨0,Nat.zero_lt_succ _,(Nat.add_zero k).symm,rfl⟩
   . obtain ⟨j,hj,hv,hx⟩:=wX h1
     exact ⟨j+1,Nat.succ_lt_succ hj,by omega,hx⟩
theorem v6 {α : Type} : ∀ {k:Nat} {xs:List α} (j:Nat) (hj:j < xs.length),
 (k+j,xs[j]'hj)∈vF k xs
 | _,[],_,hj => by cases hj
 | k,a::as,0,_=> by simp [vF]
 | k,a::as,j+1,hj=> by
   have h:=v6 (k:=k+1) j (Nat.lt_of_succ_lt_succ hj)
   have heq:k+1+j=k+(j+1):=by omega
   rw [heq] at h;exact List.mem_cons_of_mem _ h
theorem aJ {α β : Type} {R : α -> β -> Prop} {xs:List α} {ys:List β}
 (h:List.Forall₂ R xs ys) (k:Nat) :
   List.Forall₂ (fun p q=>p.1=q.1/\R p.2 q.2) (vF k xs) (vF k ys):=by
 induction h generalizing k with
 | nil=>exact List.Forall₂.nil
 | cons hxy _ ih=>exact List.Forall₂.cons ⟨rfl,hxy⟩ (ih (k+1))
theorem z7 {α β : Type} {R : α -> β -> Prop} {xs:List α} {ys ys':List β}
 (h:List.Forall₂ R xs ys) (hp:ys'.Perm ys) :
   ∃ xs',xs'.Perm xs/\List.Forall₂ R xs' ys':=by
 induction hp generalizing xs with
 | nil => cases h;exact ⟨[],List.Perm.refl _,List.Forall₂.nil⟩
 | cons y _ ih =>
   cases h with
   | cons hxy hrest =>
     obtain ⟨xs',hpx,hfx⟩:=ih hrest;exact ⟨_::xs',hpx.cons _,List.Forall₂.cons hxy hfx⟩
 | swap y1 y2 l =>
   cases h with
   | cons h1 hrest =>
     cases hrest with
     | cons h2 htail =>
       exact ⟨_::_::_,List.Perm.swap _ _ _,List.Forall₂.cons h2 (List.Forall₂.cons h1 htail)⟩
 | trans _ _ ih1 ih2 =>
   obtain ⟨xs1,hp1,hf1⟩:=ih2 h;obtain ⟨xs2,hp2,hf2⟩:=ih1 hf1;exact ⟨xs2,hp2.trans hp1,hf2⟩
def tW (arcs:Arcs) (useSp:Bool) (p:Nat×List Q0):(Nat×List Q0)×(Nat×Nat×Nat) :=
 (p,(p.2.length,if arcs.isEmpty then 0 else arcs.countP (fun ab=>ab.1==p.1||ab.2==p.1),if useSp then p.2.countP Q0.crit else 0))
def tT (a b:(Nat×List Q0)×(Nat×Nat×Nat)):Bool :=
 let (l1,d1,c1):=a.2;let (l2,d2,c2):=b.2
 if l1==1 then true
 else if l2==1 then false
 else if d1 != d2 then Nat.blt d2 d1
 else let x:=c1*l2;let y:=c2*l1;if x != y then Nat.blt y x else Nat.ble l1 l2
def bK (p:(Nat×List Q0)×(Nat×Nat×Nat)):List ((Nat×List Q0)×(Nat×Nat×Nat))->List ((Nat×List Q0)×(Nat×Nat×Nat))
 | []=>[p]
 | q::qs=>if tT p q then p::q::qs else q::bK p qs
def wJT:List ((Nat×List Q0)×(Nat×Nat×Nat))->List ((Nat×List Q0)×(Nat×Nat×Nat))
 | []=>[]
 | p::ps=>bK p (wJT ps)
def wJ (arcs:Arcs) (useSp:Bool) (ps:List (Nat×List Q0)):List (Nat×List Q0) :=
 (wJT (ps.map (tW arcs useSp))).map Prod.fst
theorem bQ (p:(Nat×List Q0)×(Nat×Nat×Nat)) (qs:List ((Nat×List Q0)×(Nat×Nat×Nat))) :
   (bK p qs).Perm (p::qs):=by
 induction qs with
 | nil=>exact List.Perm.refl _
 | cons q qs ih =>
   unfold bK;split
   . exact List.Perm.refl _
   . exact (ih.cons q).trans (List.Perm.swap p q qs)
theorem tK (xs:List ((Nat×List Q0)×(Nat×Nat×Nat))):(wJT xs).Perm xs:=by
 induction xs with | nil=>exact List.Perm.refl _ | cons p ps ih=>exact (bQ p _).trans (ih.cons p)
theorem aU (arcs:Arcs) (useSp:Bool) (ps:List (Nat×List Q0)):(wJ arcs useSp ps).Perm ps:=by
 unfold wJ;exact ((tK _).map Prod.fst).trans (by simp [List.map_map,Function.comp_def,tW])
def w7 (v:Nat):List (Nat×Q0)->Option Q0
 | []=>none
 | (k,ci)::rest=>if k==v then some ci else w7 v rest
theorem zO {v:Nat} {ps:List (Nat×Q0)} {ci:Q0}
   (h:w7 v ps=some ci):(v,ci)∈ps:=by
 induction ps with
 | nil => cases h
 | cons p rest ih =>
   rcases p with ⟨k,c⟩;simp only [w7] at h
   split at h
   . rename_i heq;cases h;rw [beq_iff_eq.mp heq];exact List.mem_cons_self
   . exact List.mem_cons_of_mem _ (ih h)
theorem aS {v:Nat} {c:Q0} {ps:List (Nat×Q0)}
 (hm:(v,c)∈ps) (huniq:∀ c',(v,c')∈ps->c'=c) :
   w7 v ps=some c:=by
 induction ps with
 | nil => cases hm
 | cons p rest ih =>
   rcases p with ⟨k,c0⟩;simp only [w7]
   split
   . rename_i heq
     have hk:k=v:=beq_iff_eq.mp heq;subst hk;congr 1;exact huniq c0 List.mem_cons_self
   . rename_i hne
     rcases List.mem_cons.mp hm with h0 | h1
     . cases h0;simp at hne
     . exact ih h1 (fun c' hc'=>huniq c' (List.mem_cons_of_mem _ hc'))
def vX (cw:List Nat) (j:Nat):List (Nat×Q0)->Q1.Pair->Q1.Pair
 | [],acc=>acc
 | (v,ci)::rest,(a,b) =>
   let w:=cw.getD v 0
   vX cw j rest (if ci.b0.testBit j then a|||w else a,if ci.b1.testBit j then b|||w else b)
def aO (cw:List Nat) (R:Nat) (ps:List (Nat×Q0)):List Q1.Pair :=
 (List.range R).map fun j=>vX cw j ps (0,0)
theorem wO (cw:List Nat) (j:Nat) :
 ∀ (ps:List (Nat×Q0)) (acc:Q1.Pair) (i:Nat),
 ((vX cw j ps acc).1.testBit i=true ↔
 acc.1.testBit i=true\/∃ p∈ps,p.2.b0.testBit j=true/\(cw.getD p.1 0).testBit i=true) ∧
 ((vX cw j ps acc).2.testBit i=true ↔
 acc.2.testBit i=true\/∃ p∈ps,p.2.b1.testBit j=true/\(cw.getD p.1 0).testBit i=true)
 | [],acc,_=> by simp [vX]
 | (v,ci)::rest,(a,b),i=> by
   have ⟨ih1,ih2⟩:=wO cw j rest
     (if ci.b0.testBit j then a|||cw.getD v 0 else a,if ci.b1.testBit j then b|||cw.getD v 0 else b) i
   simp only [vX,List.mem_cons,exists_eq_or_imp]
   constructor
   . rw [ih1];cases h0 : ci.b0.testBit j <;> simp [Nat.testBit_or,or_assoc]
   . rw [ih2];cases h1 : ci.b1.testBit j <;> simp [Nat.testBit_or,or_assoc]
def wY (n:Nat) (ps:List (Nat×Q0)):List (List Nat) :=
 (List.range n).map fun v=>match w7 v ps with | some ci=>ci.col | none=>[]
def q3 (lo extra:Nat) :
 List (Nat×List Q0)->List (Nat×List Q0×Nat×Nat)×Nat×Nat
 | []=>([],0,0)
 | (v,d)::ds =>
   let r:=q3 lo extra ds
   ((v,d,r.2.1,r.2.2)::r.1,bU d|||r.2.1,if extra==0 then 0 else zX lo extra d+r.2.2)
theorem vY (ps:List (Nat×Q0)) (init j:Nat) :
   (ps.foldl (fun acc p=>acc|||p.2.rmask) init).testBit j =
   (init.testBit j||ps.any (fun p=>p.2.rmask.testBit j)):=by
 induction ps generalizing init with
 | nil=>simp
 | cons p rest ih=>simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
theorem w8 {lo extra:Nat} {ps:List (Nat×Q0)} {doms:List (Nat×List Q0)}
 (fit:List.Forall₂ (fun p d=>p.1=d.1/\p.2∈d.2) ps doms) {p:Nat×Q0} (hp:p∈ps) (j:Nat)
   (hbit:p.2.rmask.testBit j=true):(q3 lo extra doms).2.1.testBit j=true:=by
 induction fit with
 | nil => cases hp
 | @cons x d xs ds hx _ ih =>
   rcases d with ⟨vd,dd⟩
   simp only [q3,Nat.testBit_or,Bool.or_eq_true]
   rcases List.mem_cons.mp hp with rfl | hr
   . left;rw [bU,zN,Bool.or_eq_true];exact Or.inr (List.any_eq_true.mpr ⟨p.2,hx.2,hbit⟩)
   . right;exact ih hr
theorem vT {lo extra:Nat} {xs:List (Nat×Q0)} {ds:List (Nat×List Q0)}
 (fit:List.Forall₂ (fun p d=>p.1=d.1/\p.2∈d.2) xs ds) (cov:Nat) :
 q7 lo extra cov ≤
     q7 lo extra (xs.foldl (fun acc p=>acc|||p.2.rmask) cov)+(q3 lo extra ds).2.2:=by
 induction fit generalizing cov with
 | nil=>simp [q3]
 | @cons x d xrest drest hx _ ih =>
   rcases d with ⟨vd,dd⟩
   simp only [List.foldl_cons,q3]
   cases extra with
   | zero=>simp [q7]
   | succ e=>
     simp only [Nat.succ_ne_zero,beq_iff_eq,ite_false]
     have h1:=vQ lo (e+1) cov x.2.rmask
     have h2:=ih (cov|||x.2.rmask)
     have h3:=aX (lo:=lo) (extra:=e+1) hx.2;dsimp only at h3;omega
def zA (arcs:Arcs) (v:Nat) (ci:Q0) (past:List (Nat×Q0)):Bool :=
 match arcs with
 | []=>true
 | _=>arcs.all fun (a,b) =>
   if a==v then
     match w7 b past with
     | none=>true
     | some pb=>(pb.b0&&&ci.b0)==pb.b0&&(pb.b1&&&ci.b1)==pb.b1
   else if b==v then
     match w7 a past with
     | none=>true
     | some pa=>(ci.b0&&&pa.b0)==ci.b0&&(ci.b1&&&pa.b1)==ci.b1
   else true
def qZ (arcs:Arcs) (useSp:Bool) (fM lo extra:Nat) (finish:List (Nat×Q0)->Bool) :
 List (Nat×List Q0×Nat×Nat)->List (Nat×Q0)->Nat->Nat->Nat->Nat->Nat->Bool
 | [],past,cov,_,_,_,_ =>
   if (cov&&&fM) != fM then true else finish past
 | (v,dom,rM,rP)::rest,past,cov,cp1,cp2,tb0,tb1 =>
   dom.all fun ci =>
     if !zA arcs v ci past then true
     else
       let ncov:=cov|||ci.rmask
       if ((ncov|||rM)&&&fM) != fM then true
       else if decide (rP < extra)&&decide (rP < q7 lo extra ncov) then true
       else if useSp&&ci.crit then
         let ncp1:=cp1&&&ci.p1;let ncp2:=cp2&&&ci.p2
         if !it (ncp1|||ncp2) then true
         else if useSp&&ci.sat then
           let ntb0:=tb0&&&ci.b0;let ntb1:=tb1&&&ci.b1
           if !wT ntb0 ntb1 then true
           else qZ arcs useSp fM lo extra finish rest ((v,ci)::past) ncov ncp1 ncp2 ntb0 ntb1
         else qZ arcs useSp fM lo extra finish rest ((v,ci)::past) ncov ncp1 ncp2 tb0 tb1
       else if useSp&&ci.sat then
         let ntb0:=tb0&&&ci.b0;let ntb1:=tb1&&&ci.b1
         if !wT ntb0 ntb1 then true
         else qZ arcs useSp fM lo extra finish rest ((v,ci)::past) ncov cp1 cp2 ntb0 ntb1
       else qZ arcs useSp fM lo extra finish rest ((v,ci)::past) ncov cp1 cp2 tb0 tb1
theorem qS {cb ca:List Nat} {R:Nat}
 (hlb:cb.length=R) (hla:ca.length=R)
 (hzip:(cb.zip ca).all (fun (x,y)=>x&&&y==x)=true) (bit:Nat) :
 qM (fun x=>x.testBit bit) cb&&&qM (fun x=>x.testBit bit) ca =
   qM (fun x=>x.testBit bit) cb:=by
 apply y3;intro j hj;rw [qC] at hj ⊢
 split at hj
 . rename_i hlt
   have hlt':j < ca.length:=by omega
   rw [ite_eq_left hlt']
   have hmem:(cb[j]'hlt,ca[j]'hlt')∈cb.zip ca:=by
     rw [List.mem_iff_getElem];exact ⟨j,by simp [hlt,hlt'],by simp⟩
   have heq:=beq_iff_eq.mp (List.all_eq_true.mp hzip _ hmem);rw [List.getD_eq_getElem _ _ hlt] at hj;rw [List.getD_eq_getElem _ _ hlt']
   have htb:(cb[j]'hlt&&&ca[j]'hlt').testBit bit=(cb[j]'hlt).testBit bit:=congrArg (·.testBit bit) heq
   rw [Nat.testBit_and,hj,Bool.true_and] at htb;exact htb
 . cases hj
theorem z8 {n u R lo extra:Nat} {arcs:Arcs} {finish:List (Nat×Q0)->Bool}
 {aC:List Q0} {aP:List (Nat×Q0)}
 (hloR:lo+extra=R) (hL:aC.length=n)
 (hP:aP.Perm (vF 0 aC))
 (hM:∀ v (hv:v < n),aC[v]'(hL ▸ hv)=q8 n u arcs v (aC[v]'(hL ▸ hv)).col)
 (hR:∀ ci∈aC,ci.col.length=R)
 (harcs:iQ arcs (aC.map Q0.col)=true)
 (hne:iU R (aC.map Q0.col)=true)
 (hsh:iH n u arcs (aC.map Q0.col)=true)
 (htch:iR n u arcs (aC.map Q0.col)=true) :
 ∀ {past tail:List (Nat×Q0)} {doms:List (Nat×List Q0)} {cov cp1 cp2 tb0 tb1 : Nat},
 past.reverse++tail=aP →
 List.Forall₂ (fun p d=>p.1=d.1/\p.2∈d.2) tail doms →
 (∀ p∈past,∀ j,p.2.rmask.testBit j=true->cov.testBit j=true) →
 (∀ j < R,(∀ p∈past,(decide (0 < spare n u)&&p.2.crit)=true->p.2.p1.testBit j=true)->cp1.testBit j=true) →
 (∀ j < R,(∀ p∈past,(decide (0 < spare n u)&&p.2.crit)=true->p.2.p2.testBit j=true)->cp2.testBit j=true) →
 (∀ j < R,(∀ p∈past,(decide (0 < spare n u)&&p.2.sat)=true->p.2.b0.testBit j=true)->tb0.testBit j=true) →
 (∀ j < R,(∀ p∈past,(decide (0 < spare n u)&&p.2.sat)=true->p.2.b1.testBit j=true)->tb1.testBit j=true) →
 qZ arcs (decide (0 < spare n u)) ((1<<<R) - 1) lo extra finish (q3 lo extra doms).1 past cov cp1 cp2 tb0 tb1=true →
     ∃ res:List (Nat×Q0),res.Perm (vF 0 aC)/\finish res=true:=by
 have hPm:∀ p∈aP,∃ hv:p.1 < n,aC[p.1]'(hL ▸ hv)=p.2:=by
   intro ⟨k,c⟩ hm;obtain ⟨j,hj,hk,hc⟩:=wX (hP.mem_iff.mp hm)
   have hkj:k=j:=by omega
   subst hkj;exact ⟨hL ▸ hj,hc⟩
 intro past tail doms cov cp1 cp2 tb0 tb1 hS hfit hcov hcp1 hcp2 htb0 htb1 ok
 induction hfit generalizing past cov cp1 cp2 tb0 tb1 with
 | nil =>
   have hrev:past.reverse=aP:=by simpa using hS
   have hCF:(cov&&&((1<<<R) - 1))=(1<<<R) - 1:=by
     apply wF;intro j hj;have hrow:=List.all_eq_true.mp hne j (List.mem_range.mpr hj);obtain ⟨c,hc,hnz⟩:=List.any_eq_true.mp hrow;rw [List.mem_map] at hc;obtain ⟨ci,hci,rfl⟩:=hc;obtain ⟨k,hk,heq⟩:=List.getElem_of_mem hci;have hlen:ci.col.length=R:=hR ci hci
     have hrm:ci.rmask=qM (· != 0) ci.col:=by
       have:=hM k (hL ▸ hk);rw [heq] at this;exact congrArg Q0.rmask this
     have hkp:(k,ci)∈past:=by
       have h1 : (0+k,aC[k]'hk)∈vF 0 aC:=v6 (k:=0) k hk;have h2 : (k,ci)∈aP:=hP.mem_iff.mpr (by simpa [heq] using h1);rw [<- hrev] at h2;exact List.mem_reverse.mp h2
     apply hcov (k,ci) hkp j;rw [hrm,qC,ite_eq_left (by omega)];exact hnz
   simp only [q3,qZ,hCF,bne_self_eq_false,Bool.false_eq_true,ite_false] at ok;exact ⟨past,(List.reverse_perm past).symm.trans (hrev ▸ hP),ok⟩
 | @cons p d xs ds hx hfit ih =>
   rcases p with ⟨v,x⟩;rcases d with ⟨vd,dd⟩
   have hvd:vd=v:=hx.1.symm;subst vd;simp only [q3,qZ] at ok;have hstep:=List.all_eq_true.mp ok x hx.2;have hvx_all:(v,x)∈aP:=hS ▸ List.mem_append_right _ List.mem_cons_self;obtain ⟨hv_lt,hx_eq⟩:=hPm (v,x) hvx_all
   have hAS:zA arcs v x past=true:=by
     unfold zA
     cases harcs_eq : arcs with
     | nil=>rfl
     | cons a0 as0 =>
       dsimp only;rw [<- harcs_eq];apply List.all_eq_true.mpr;intro ⟨a,b⟩ hab;dsimp only;have hpair:=List.all_eq_true.mp harcs (a,b) hab;dsimp only at hpair
       have get_col:∀ k (hk:k < n),(aC.map Q0.col).getD k []=(aC[k]'(hL ▸ hk)).col:=by
         intro k hk
         have hk2 : k < (aC.map Q0.col).length:=by simp [hL,hk]
         rw [List.getD_eq_getElem _ _ hk2,List.getElem_map]
       split
       . rename_i h1
         have ha_eq:a=v:=beq_iff_eq.mp h1;rw [ha_eq] at hpair
         cases hfc : w7 b past with
         | none=>rfl
         | some pb =>
           have hpb_all:(b,pb)∈aP:=hS ▸ List.mem_append_left _ (List.mem_reverse.mpr (zO hfc));obtain ⟨hb_lt,hpb_eq⟩:=hPm (b,pb) hpb_all;dsimp only at hpb_eq hx_eq ⊢;rw [<- hpb_eq,← hx_eq];rw [get_col b hb_lt,get_col v hv_lt] at hpair
           have hb0:=congrArg Q0.b0 (hM b hb_lt);have ha0:=congrArg Q0.b0 (hM v hv_lt);have hb1:=congrArg Q0.b1 (hM b hb_lt);have ha1:=congrArg Q0.b1 (hM v hv_lt);rw [hb0,ha0,hb1,ha1,q8,q8];dsimp only;have hlb:(aC[b]'(hL ▸ hb_lt)).col.length=R:=hR _ (List.getElem_mem _)
           have hla:(aC[v]'(hL ▸ hv_lt)).col.length=R:=hR _ (List.getElem_mem _);rw [qS hlb hla hpair 0,qS hlb hla hpair 1];simp
       . split
         . rename_i _ h2
           have hb_eq:b=v:=beq_iff_eq.mp h2;rw [hb_eq] at hpair
           cases hfc : w7 a past with
           | none=>rfl
           | some pa =>
             have hpa_all:(a,pa)∈aP:=hS ▸ List.mem_append_left _ (List.mem_reverse.mpr (zO hfc));obtain ⟨ha_lt,hpa_eq⟩:=hPm (a,pa) hpa_all;dsimp only at hpa_eq hx_eq ⊢;rw [<- hpa_eq,← hx_eq];rw [get_col v hv_lt,get_col a ha_lt] at hpair
             have hb0:=congrArg Q0.b0 (hM v hv_lt);have ha0:=congrArg Q0.b0 (hM a ha_lt);have hb1:=congrArg Q0.b1 (hM v hv_lt);have ha1:=congrArg Q0.b1 (hM a ha_lt);rw [hb0,ha0,hb1,ha1,q8,q8];dsimp only;have hlb:(aC[v]'(hL ▸ hv_lt)).col.length=R:=hR _ (List.getElem_mem _)
             have hla:(aC[a]'(hL ▸ ha_lt)).col.length=R:=hR _ (List.getElem_mem _);rw [qS hlb hla hpair 0,qS hlb hla hpair 1];simp
         . rfl
   simp only [hAS,Bool.not_true,Bool.false_eq_true,ite_false] at hstep
   have hncov:∀ p∈((v,x)::past),∀ j,p.2.rmask.testBit j=true->(cov|||x.rmask).testBit j=true:=by
     intro p hp j hbit;rw [Nat.testBit_or,Bool.or_eq_true]
     rcases List.mem_cons.mp hp with rfl | hpr
     . exact Or.inr hbit
     . exact Or.inl (hcov p hpr j hbit)
   have hS':((v,x)::past).reverse++xs=aP:=by
     simpa [List.reverse_cons,List.append_assoc] using hS
   have hfull1 : (((cov|||x.rmask)|||(q3 lo extra ds).2.1)&&&((1<<<R) - 1))=(1<<<R) - 1:=by
     apply wF;intro j hj;rw [Nat.testBit_or,Bool.or_eq_true];have hrow:=List.all_eq_true.mp hne j (List.mem_range.mpr hj);obtain ⟨c,hc,hnz⟩:=List.any_eq_true.mp hrow;rw [List.mem_map] at hc;obtain ⟨ci,hci,rfl⟩:=hc;obtain ⟨k,hk,heq⟩:=List.getElem_of_mem hci;have hlen:ci.col.length=R:=hR ci hci
     have hrm:ci.rmask=qM (· != 0) ci.col:=by
       have:=hM k (hL ▸ hk);rw [heq] at this;exact congrArg Q0.rmask this
     have hbit:ci.rmask.testBit j=true:=by rw [hrm,qC,ite_eq_left (by omega)];exact hnz
     have hkp:(k,ci)∈((v,x)::past).reverse++xs:=by
       rw [hS'];exact hP.mem_iff.mpr (by simpa [heq] using v6 (k:=0) k hk)
     rcases List.mem_append.mp hkp with hp' | ht
     . left;exact hncov (k,ci) (List.mem_reverse.mp hp') j hbit
     . right;exact w8 (lo:=lo) (extra:=extra) hfit ht j hbit
   simp only [hfull1,bne_self_eq_false,Bool.false_eq_true,ite_false] at hstep
   have hpop_ok:q7 lo extra (cov|||x.rmask)<=(q3 lo extra ds).2.2:=by
     have hb:=vT (lo:=lo) (extra:=extra) hfit (cov|||x.rmask)
     have hz:q7 lo extra (xs.foldl (fun acc p=>acc|||p.2.rmask) (cov|||x.rmask))=0:=by
       apply qV;intro j hj
       have hjR:lo+j < R:=by omega
       have hrow:=List.all_eq_true.mp hne (lo+j) (List.mem_range.mpr hjR);obtain ⟨c,hc,hnz⟩:=List.any_eq_true.mp hrow;rw [List.mem_map] at hc;obtain ⟨ci,hci,rfl⟩:=hc;obtain ⟨k,hk,heq⟩:=List.getElem_of_mem hci;have hlen:ci.col.length=R:=hR ci hci
       have hrm:ci.rmask=qM (· != 0) ci.col:=by
         have:=hM k (hL ▸ hk);rw [heq] at this;exact congrArg Q0.rmask this
       have hbit:ci.rmask.testBit (lo+j)=true:=by rw [hrm,qC,ite_eq_left (by omega)];exact hnz
       have hkp:(k,ci)∈((v,x)::past).reverse++xs:=by
         rw [hS'];exact hP.mem_iff.mpr (by simpa [heq] using v6 (k:=0) k hk)
       rw [vY,Bool.or_eq_true]
       rcases List.mem_append.mp hkp with hp' | ht
       . left;exact hncov (k,ci) (List.mem_reverse.mp hp') (lo+j) hbit
       . right;exact List.any_eq_true.mpr ⟨(k,ci),ht,hbit⟩
     omega
   have hnp:decide ((q3 lo extra ds).2.2 < q7 lo extra (cov|||x.rmask))=false:=decide_eq_false (by omega)
   simp only [hnp,Bool.and_false,Bool.false_eq_true,ite_false] at hstep
   have hRE:((aC.map Q0.col).head?.getD []).length=R:=by
     cases hc : aC with
     | nil=>rw [hc] at hL;simp at hL;omega
     | cons c0 cs=>simp [hR c0 (hc ▸ List.mem_cons_self)]
   have mI:∀ p∈((v,x)::past),∃ k,∃ hk:k < n,aC[k]'(hL ▸ hk)=p.2:=by
     intro p hp;have hmem:p∈aP:=hS' ▸ List.mem_append_left xs (List.mem_reverse.mpr hp);obtain ⟨hk,heq⟩:=hPm p hmem;exact ⟨p.1,hk,heq⟩
   have hSB:∀ {cp1' cp2':Nat},
       (∀ j < R,(∀ p∈((v,x)::past),(decide (0 < spare n u)&&p.2.crit)=true->p.2.p1.testBit j=true)->cp1'.testBit j=true) →
       (∀ j < R,(∀ p∈((v,x)::past),(decide (0 < spare n u)&&p.2.crit)=true->p.2.p2.testBit j=true)->cp2'.testBit j=true) →
       (if (decide (0 < spare n u)&&x.sat)=true then
         if !wT (tb0&&&x.b0) (tb1&&&x.b1) then true
         else qZ arcs (decide (0 < spare n u)) ((1<<<R) - 1) lo extra finish (q3 lo extra ds).1 ((v,x)::past)
                (cov|||x.rmask) cp1' cp2' (tb0&&&x.b0) (tb1&&&x.b1)
        else qZ arcs (decide (0 < spare n u)) ((1<<<R) - 1) lo extra finish (q3 lo extra ds).1 ((v,x)::past)
               (cov|||x.rmask) cp1' cp2' tb0 tb1)=true →
       ∃ res:List (Nat×Q0),res.Perm (vF 0 aC)/\finish res=true:=by
     intro cp1' cp2' hcp1' hcp2' hbr
     by_cases hxs : (decide (0 < spare n u) && x.sat) = true
     . rw [ite_eq_left hxs] at hbr
       have hntb0 : ∀ j < R,(∀ p∈((v,x)::past),(decide (0 < spare n u)&&p.2.sat)=true->p.2.b0.testBit j=true) →
           (tb0&&&x.b0).testBit j=true:=by
         intro j hj hall
         rw [Nat.testBit_and,htb0 j hj (fun p hp h=>hall p (List.mem_cons_of_mem _ hp) h),
             hall (v,x) List.mem_cons_self hxs];rfl
       have hntb1 : ∀ j < R,(∀ p∈((v,x)::past),(decide (0 < spare n u)&&p.2.sat)=true->p.2.b1.testBit j=true) →
           (tb1&&&x.b1).testBit j=true:=by
         intro j hj hall
         rw [Nat.testBit_and,htb1 j hj (fun p hp h=>hall p (List.mem_cons_of_mem _ hp) h),
             hall (v,x) List.mem_cons_self hxs];rfl
       have htok:wT (tb0&&&x.b0) (tb1&&&x.b1)=true:=by
         have hsp:decide (0 < spare n u)=true:=(Bool.and_eq_true _ _).mp hxs |>.1
         have hxsat:x.sat=true:=(Bool.and_eq_true _ _).mp hxs |>.2
         have htch_n:=List.all_eq_true.mp htch n (List.mem_range.mpr (Nat.lt_succ_self n));simp only [Bool.or_eq_true,decide_eq_true_eq] at htch_n
         have hXT:v∈i0 n u arcs (aC.map Q0.col) n:=by
           simp only [i0,List.mem_filter,List.mem_range,Bool.and_eq_true]
           refine ⟨hv_lt,?_,by simp [fS,hsp]⟩
           have hmk:=hM v hv_lt;rw [hx_eq] at hmk;have hst:=congrArg Q0.sat hmk;rw [hst,q8] at hxsat;dsimp only at hxsat;rw [Bool.and_eq_true,Nat.ble_eq] at hxsat
           have hcE:(aC.map Q0.col).getD v []=x.col:=by
             have h2 : v < (aC.map Q0.col).length:=by simp [hL,hv_lt]
             rw [List.getD_eq_getElem _ _ h2,List.getElem_map,hx_eq]
           rw [hcE];simp [hxsat.1,hxsat.2]
         have hNT:(i0 n u arcs (aC.map Q0.col) n).isEmpty=false :=
           List.isEmpty_eq_false_iff_exists_mem.mpr ⟨v,hXT⟩
         rcases htch_n with hemp | ⟨i,a,j,b,hne_ij,hi,hj⟩
         . rw [hNT] at hemp;cases hemp
         . have hiR:i.val < R:=hRE ▸ i.isLt
           have hjR:j.val < R:=hRE ▸ j.isLt
           have cTg:∀ p∈((v,x)::past),(decide (0 < spare n u)&&p.2.sat)=true →
               ∃ k,∃ hk:k < n,aC[k]'(hL ▸ hk)=p.2/\k∈i0 n u arcs (aC.map Q0.col) n:=by
             intro p hp hcs;obtain ⟨k,hk,heq⟩:=mI p hp;have hmk:=hM k hk;rw [heq] at hmk;have hst:=congrArg Q0.sat hmk;have hcs2:=((Bool.and_eq_true _ _).mp hcs).2;rw [hst,q8] at hcs2;dsimp only at hcs2;rw [Bool.and_eq_true,Nat.ble_eq] at hcs2
             have hcE:(aC.map Q0.col).getD k []=p.2.col:=by
               have h2 : k < (aC.map Q0.col).length:=by simp [hL,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             refine ⟨k,hk,heq,?_⟩
             simp only [i0,List.mem_filter,List.mem_range,Bool.and_eq_true]
             refine ⟨hk,?_,by simp [fS,hsp]⟩
             rw [hcE];simp [hcs2.1,hcs2.2]
           have touch0 : ∀ r (hr:r < R),
               i8 (i0 n u arcs (aC.map Q0.col) n) (aC.map Q0.col) r false=true →
               (tb0&&&x.b0).testBit r=true:=by
             intro r hr hp;apply hntb0 r hr;intro p hpm hcs;obtain ⟨k,hk,heq,hkg⟩:=cTg p hpm hcs;have hmk:=hM k hk;rw [heq] at hmk;have hb0:=congrArg Q0.b0 hmk;have hlen:=hR p.2 (heq ▸ List.getElem_mem (hL ▸ hk))
             have hcE:(aC.map Q0.col).getD k []=p.2.col:=by
               have h2 : k < (aC.map Q0.col).length:=by simp [hL,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             rw [hb0,q8];dsimp only;rw [qC,ite_eq_left (by omega)];have:=List.all_eq_true.mp hp k hkg;rw [hcE] at this;exact this
           have touch1 : ∀ r (hr:r < R),
               i8 (i0 n u arcs (aC.map Q0.col) n) (aC.map Q0.col) r true=true →
               (tb1&&&x.b1).testBit r=true:=by
             intro r hr hp;apply hntb1 r hr;intro p hpm hcs;obtain ⟨k,hk,heq,hkg⟩:=cTg p hpm hcs;have hmk:=hM k hk;rw [heq] at hmk;have hb1:=congrArg Q0.b1 hmk;have hlen:=hR p.2 (heq ▸ List.getElem_mem (hL ▸ hk))
             have hcE:(aC.map Q0.col).getD k []=p.2.col:=by
               have h2 : k < (aC.map Q0.col).length:=by simp [hL,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             rw [hb1,q8];dsimp only;rw [qC,ite_eq_left (by omega)];have:=List.all_eq_true.mp hp k hkg;rw [hcE] at this;exact this
           cases a <;> cases b
           . exact aA (Fin.val_ne_of_ne (hne_ij.resolve_right (by decide))) (touch0 i.val hiR hi) (touch0 j.val hjR hj)
           . exact yO (touch0 i.val hiR hi) (touch1 j.val hjR hj)
           . exact yO (touch0 j.val hjR hj) (touch1 i.val hiR hi)
           . exact zR (Fin.val_ne_of_ne (hne_ij.resolve_right (by decide))) (touch1 i.val hiR hi) (touch1 j.val hjR hj)
       simp only [htok,Bool.not_true,Bool.false_eq_true,ite_false] at hbr;exact ih hS' hncov hcp1' hcp2' hntb0 hntb1 hbr
     . rw [ite_eq_right hxs] at hbr
       exact ih hS' hncov hcp1' hcp2'
         (fun j hj hall=>htb0 j hj (fun p hp h=>hall p (List.mem_cons_of_mem _ hp) h))
         (fun j hj hall=>htb1 j hj (fun p hp h=>hall p (List.mem_cons_of_mem _ hp) h))
         hbr
   by_cases hxc : (decide (0 < spare n u) && x.crit) = true
   . rw [ite_eq_left hxc] at hstep
     have hncp1 : ∀ j < R,(∀ p∈((v,x)::past),(decide (0 < spare n u)&&p.2.crit)=true->p.2.p1.testBit j=true) →
         (cp1&&&x.p1).testBit j=true:=by
       intro j hj hall
       rw [Nat.testBit_and,hcp1 j hj (fun p hp h=>hall p (List.mem_cons_of_mem _ hp) h),
           hall (v,x) List.mem_cons_self hxc];rfl
     have hncp2 : ∀ j < R,(∀ p∈((v,x)::past),(decide (0 < spare n u)&&p.2.crit)=true->p.2.p2.testBit j=true) →
         (cp2&&&x.p2).testBit j=true:=by
       intro j hj hall
       rw [Nat.testBit_and,hcp2 j hj (fun p hp h=>hall p (List.mem_cons_of_mem _ hp) h),
           hall (v,x) List.mem_cons_self hxc];rfl
     have htwo:it ((cp1&&&x.p1)|||(cp2&&&x.p2))=true:=by
       have hsp:decide (0 < spare n u)=true:=(Bool.and_eq_true _ _).mp hxc |>.1
       have hxcrit:x.crit=true:=(Bool.and_eq_true _ _).mp hxc |>.2
       have hsh_n:=List.all_eq_true.mp hsh n (List.mem_range.mpr (Nat.lt_succ_self n));simp only [Bool.or_eq_true,decide_eq_true_eq] at hsh_n
       have hXC:v∈gS n u arcs (aC.map Q0.col) n:=by
         simp only [gS,List.mem_filter,List.mem_range,Bool.and_eq_true]
         refine ⟨hv_lt,?_,by simp [fS,hsp]⟩
         have hmk:=hM v hv_lt;rw [hx_eq] at hmk;have hcr:=congrArg Q0.crit hmk;rw [hcr,q8] at hxcrit;dsimp only at hxcrit;rw [Bool.and_eq_true,Nat.ble_eq] at hxcrit
         have hcE:(aC.map Q0.col).getD v []=x.col:=by
           have h2 : v < (aC.map Q0.col).length:=by simp [hL,hv_lt]
           rw [List.getD_eq_getElem _ _ h2,List.getElem_map,hx_eq]
         rw [lF,hcE];simp [hxcrit.1,hxcrit.2]
       have hNC:(gS n u arcs (aC.map Q0.col) n).isEmpty=false :=
         List.isEmpty_eq_false_iff_exists_mem.mpr ⟨v,hXC⟩
       rcases hsh_n with hemp | ⟨i,j,hne_ij,hi,hj⟩
       . rw [hNC] at hemp;cases hemp
       . have hiR:i.val < R:=hRE ▸ i.isLt
         have hjR:j.val < R:=hRE ▸ j.isLt
         have pI:∀ r (hr:r < R),
             hY (gS n u arcs (aC.map Q0.col) n) (aC.map Q0.col) r=true →
             ((cp1&&&x.p1)|||(cp2&&&x.p2)).testBit r=true:=by
           intro r hr hp;simp only [hY,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,List.all_eq_true] at hp;rw [Nat.testBit_or,Bool.or_eq_true]
           have cCg:∀ p∈((v,x)::past),(decide (0 < spare n u)&&p.2.crit)=true →
               ∃ k,∃ hk:k < n,aC[k]'(hL ▸ hk)=p.2/\k∈gS n u arcs (aC.map Q0.col) n:=by
             intro p hpm hcc;obtain ⟨k,hk,heq⟩:=mI p hpm;have hmk:=hM k hk;rw [heq] at hmk;have hcr:=congrArg Q0.crit hmk;have hcc2:=((Bool.and_eq_true _ _).mp hcc).2;rw [hcr,q8] at hcc2;dsimp only at hcc2;rw [Bool.and_eq_true,Nat.ble_eq] at hcc2
             have hcE:(aC.map Q0.col).getD k []=p.2.col:=by
               have h2 : k < (aC.map Q0.col).length:=by simp [hL,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             refine ⟨k,hk,heq,?_⟩
             simp only [gS,List.mem_filter,List.mem_range,Bool.and_eq_true]
             refine ⟨hk,?_,by simp [fS,hsp]⟩
             rw [lF,hcE];simp [hcc2.1,hcc2.2]
           rcases hp with h1 | h2
           . left;apply hncp1 r hr;intro p hpm hcc
             obtain ⟨k,hk,heq,hkg⟩:=cCg p hpm hcc;have hmk:=hM k hk;rw [heq] at hmk;have hp1:=congrArg Q0.p1 hmk;have hlen:=hR p.2 (heq ▸ List.getElem_mem (hL ▸ hk))
             have hcE:(aC.map Q0.col).getD k []=p.2.col:=by
               have h2 : k < (aC.map Q0.col).length:=by simp [hL,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             rw [hp1,q8];dsimp only;rw [qC,ite_eq_left (by omega)];have:=h1 k hkg;rwa [hcE] at this
           . right;apply hncp2 r hr;intro p hpm hcc
             obtain ⟨k,hk,heq,hkg⟩:=cCg p hpm hcc;have hmk:=hM k hk;rw [heq] at hmk;have hp2:=congrArg Q0.p2 hmk;have hlen:=hR p.2 (heq ▸ List.getElem_mem (hL ▸ hk))
             have hcE:(aC.map Q0.col).getD k []=p.2.col:=by
               have h2 : k < (aC.map Q0.col).length:=by simp [hL,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             rw [hp2,q8];dsimp only;rw [qC,ite_eq_left (by omega)];have:=h2 k hkg;rwa [hcE] at this
         exact w6 (Fin.val_ne_of_ne hne_ij) (pI i.val hiR hi) (pI j.val hjR hj)
     simp only [htwo,Bool.not_true,Bool.false_eq_true,ite_false] at hstep;exact hSB hncp1 hncp2 hstep
   . rw [ite_eq_right hxc] at hstep
     exact hSB
       (fun j hj hall=>hcp1 j hj (fun p hp h=>hall p (List.mem_cons_of_mem _ hp) h))
       (fun j hj hall=>hcp2 j hj (fun p hp h=>hall p (List.mem_cons_of_mem _ hp) h))
       hstep
theorem zY {v:Nat} {rows:List Q7} {k:Nat} {c:List Nat}
   (hc:c∈j3 v rows k):c.length=rows.length:=by
 induction rows generalizing k c with
 | nil=>simp [j3] at hc;subst hc;rfl
 | cons r more ih =>
   simp only [j3,List.mem_flatMap] at hc;obtain ⟨x,_,hx⟩:=hc
   split at hx
   . simp only [List.mem_map] at hx
     obtain ⟨c',hc',rfl⟩:=hx;simp [ih hc']
   . cases hx
private structure R0 where
 c:List Nat
 r:Nat
 p1 : Nat
 p2 : Nat
 b0 : Nat
 b1 : Nat
 pc:Nat
 us:Nat
def rC (x:Nat) (z:R0):R0:=match x with
 | 0=>⟨0::z.c,2*z.r,2*z.p1,2*z.p2,2*z.b0,2*z.b1,z.pc,z.us⟩
 | 1=>⟨1::z.c,1+2*z.r,1+2*z.p1,2*z.p2,1+2*z.b0,2*z.b1,1+z.pc,1+z.us⟩
 | 2=>⟨2::z.c,1+2*z.r,2*z.p1,1+2*z.p2,2*z.b0,1+2*z.b1,1+z.pc,1+z.us⟩
 | _=>⟨3::z.c,1+2*z.r,2*z.p1,2*z.p2,1+2*z.b0,1+2*z.b1,z.pc,1+z.us⟩
def mR0 (q:List Nat):R0 :=
 ⟨q,qM (· != 0) q,qM (· == 1) q,qM (· == 2) q,qM (fun x=>x.testBit 0) q,qM (fun x=>x.testBit 1) q,iE q,used q⟩
def tO (a1 a2 a3:Bool) (z:R0) (acc:List R0):List R0 :=
 let acc:=if a3 then rC 3 z::acc else acc
 let acc:=if a2 then rC 2 z::acc else acc
 if a1 then rC 1 z::acc else acc
def ke (a1 a2 a3:Bool):List R0->List R0->List R0
 | [],acc=>acc
 | z::zs,acc=>tO a1 a2 a3 z (ke a1 a2 a3 zs acc)
def qu:List R0->List R0->List R0
 | [],acc=>acc
 | z::zs,acc=>rC 0 z::qu zs acc
theorem ml {zs acc:List R0} {x:R0} (h:x∈acc):x∈qu zs acc:=by
 induction zs with | nil=>exact h | cons z zs ih=>exact List.mem_cons_of_mem _ ih
theorem pd {zs acc:List R0} {z:R0} (h:z∈zs):rC 0 z∈qu zs acc:=by
 induction zs with
 | nil=>cases h
 | cons w ws ih=>
   rcases List.mem_cons.mp h with rfl|ht
   . exact List.mem_cons_self
   . exact List.mem_cons_of_mem _ (ih ht)
theorem oy {a1 a2 a3:Bool} {z x:R0} {acc:List R0} (h:x∈acc):x∈tO a1 a2 a3 z acc:=by
 unfold tO;cases a1 <;> cases a2 <;> cases a3 <;> simp [h]
theorem nq {a1 a2 a3:Bool} {zs acc:List R0} {z:R0} (h:z∈zs):
  (a1=true->rC 1 z∈ke a1 a2 a3 zs acc)∧(a2=true->rC 2 z∈ke a1 a2 a3 zs acc)∧(a3=true->rC 3 z∈ke a1 a2 a3 zs acc):=by
 induction zs with
 | nil=>cases h
 | cons w ws ih=>
   rcases List.mem_cons.mp h with rfl|ht
   . unfold ke tO;cases a1 <;> cases a2 <;> cases a3 <;> simp
   . have ⟨h1,h2,h3⟩:=ih ht
     exact ⟨fun ha=>oy (h1 ha),fun ha=>oy (h2 ha),fun ha=>oy (h3 ha)⟩
def ry (a0 a1 a2 a3:Bool) (prev:List R0):List (List R0)->List (List R0)
 | []=>[]
 | cur::rest=>
   let tail:=if a1||a2||a3 then ke a1 a2 a3 prev [] else []
   (if a0 then qu cur tail else tail)::ry a0 a1 a2 a3 cur rest
theorem so (a0 a1 a2 a3:Bool) (prev:List R0) (rest:List (List R0)) (j:Nat) (hj:j<rest.length):
  (ry a0 a1 a2 a3 prev rest).getD j [] =
    let tail:=if a1||a2||a3 then ke a1 a2 a3 ((prev::rest).getD j []) [] else []
    if a0 then qu (rest.getD j []) tail else tail:=by
 induction rest generalizing prev j with
 | nil=>cases hj
 | cons cur rs ih=>
   cases j with
   | zero=>rfl
   | succ j'=>exact ih cur j' (Nat.lt_of_succ_lt_succ hj)
theorem tF (a0 a1 a2 a3:Bool) (prev:List R0) (rest:List (List R0)):
  (ry a0 a1 a2 a3 prev rest).length=rest.length:=by
 induction rest generalizing prev with
 | nil=>rfl
 | cons cur rs ih=>simp [ry,ih]
def rDP (v cap:Nat):List Q7->List (List R0)
 | []=>List.replicate (cap+1) [⟨[],0,0,0,0,0,0,0⟩]
 | c::m=>
   let pL:=c.posL.testBit v;let pR:=c.posR.testBit v
   let uL:=c.pureL.testBit v;let uR:=c.pureR.testBit v
   let nL:=c.negL.testBit v;let nR:=c.negR.testBit v
   let a0:=!pL&&!pR&&!uL&&!uR;let a1:=!pR&&!uR&&!nL;let a2:=!pL&&!uL&&!nR;let a3:=!uL&&!uR
   match rDP v cap m with
   | []=>[]
   | d0::rest=>(if a0 then qu d0 [] else [])::ry a0 a1 a2 a3 d0 rest
theorem tN (v cap:Nat) (rs:List Q7):(rDP v cap rs).length=cap+1:=by
 induction rs with
 | nil=>simp [rDP]
 | cons c m ih=>
   unfold rDP;dsimp only
   cases hd:rDP v cap m with
   | nil=>rw [hd] at ih;simp at ih
   | cons d0 rest=>rw [hd] at ih;simp [tF] at ih ⊢;exact ih
def cCF (n u:Nat) (arcs:Arcs) (v:Nat) (rs:List Q7) (k:Nat):List Q0 :=
 let br:=!u.testBit v;let cap:=fN n u arcs v
 ((rDP v k rs).getD k []).map fun z=>⟨z.c,z.r,z.p1,z.p2,z.b0,z.b1,br&&Nat.ble cap z.pc,br&&Nat.ble cap z.us⟩
theorem d5 {v cap:Nat} {rs:List Q7} : ∀ {k:Nat} {q:List Nat},k<=cap->q∈j3 v rs k->mR0 q∈(rDP v cap rs).getD k []:=by
 induction rs with
 | nil=>
   intro k q hk hq;simp only [j3,List.mem_singleton] at hq;subst hq
   have hlt:k<(List.replicate (cap+1) ([⟨[],0,0,0,0,0,0,0⟩]:List R0)).length:=by simp;omega
   simp only [rDP,List.getD_eq_getElem _ _ hlt,List.getElem_replicate]
   simp [mR0,qM,iE,used]
 | cons c m ih=>
   intro k q hk hq;simp only [j3,List.mem_flatMap] at hq;obtain ⟨x,hx,hs⟩:=hq
   have hx4:x=0∨x=1∨x=2∨x=3:=by simp only [List.mem_range] at hx;omega
   have hlen:=tN v cap m
   unfold rDP;dsimp only
   cases hdp:rDP v cap m with
   | nil=>rw [hdp] at hlen;simp at hlen
   | cons d0 rest=>
     rw [hdp] at hlen;simp only [List.length_cons,Nat.add_right_cancel_iff] at hlen
     have ha0:(!c.posL.testBit v&&!c.posR.testBit v&&!c.pureL.testBit v&&!c.pureR.testBit v)=dh c v 0:=by
       simp only [dh];cases c.posL.testBit v <;> cases c.posR.testBit v <;> cases c.pureL.testBit v <;> cases c.pureR.testBit v <;> cases c.negL.testBit v <;> cases c.negR.testBit v <;> rfl
     have ha1:(!c.posR.testBit v&&!c.pureR.testBit v&&!c.negL.testBit v)=dh c v 1:=by
       simp only [dh];cases c.posL.testBit v <;> cases c.posR.testBit v <;> cases c.pureL.testBit v <;> cases c.pureR.testBit v <;> cases c.negL.testBit v <;> cases c.negR.testBit v <;> rfl
     have ha2:(!c.posL.testBit v&&!c.pureL.testBit v&&!c.negR.testBit v)=dh c v 2:=by
       simp only [dh];cases c.posL.testBit v <;> cases c.posR.testBit v <;> cases c.pureL.testBit v <;> cases c.pureR.testBit v <;> cases c.negL.testBit v <;> cases c.negR.testBit v <;> rfl
     have ha3:(!c.pureL.testBit v&&!c.pureR.testBit v)=dh c v 3:=by
       simp only [dh];cases c.posL.testBit v <;> cases c.posR.testBit v <;> cases c.pureL.testBit v <;> cases c.pureR.testBit v <;> cases c.negL.testBit v <;> cases c.negR.testBit v <;> rfl
     rw [ha0,ha1,ha2,ha3]
     cases k with
     | zero=>
       rcases hx4 with rfl|rfl|rfl|rfl
       . simp only [beq_self_eq_true,Bool.true_or,Bool.and_true] at hs
         split at hs
         . rename_i h0;simp only [List.mem_map] at hs;obtain ⟨tl,htl,rfl⟩:=hs
           have hm:=ih (Nat.zero_le cap) htl;rw [hdp] at hm
           simp only [List.getD_cons_zero,h0,ite_true]
           have heq:mR0 (0::tl)=rC 0 (mR0 tl):=by simp [rC,mR0,qM,iE,used]
           rw [heq];exact pd hm
         . cases hs
       all_goals simp at hs
     | succ k1=>
       have hk1:k1<rest.length:=by omega
       simp only [List.getD_cons_succ,so _ _ _ _ _ _ k1 hk1]
       rcases hx4 with rfl|rfl|rfl|rfl
       . simp only [beq_self_eq_true,Bool.true_or,Bool.and_true] at hs
         split at hs
         . rename_i h0;simp only [List.mem_map] at hs;obtain ⟨tl,htl,rfl⟩:=hs
           have hm:=ih hk htl;rw [hdp,List.getD_cons_succ] at hm
           simp only [h0,ite_true]
           have heq:mR0 (0::tl)=rC 0 (mR0 tl):=by simp [rC,mR0,qM,iE,used]
           rw [heq];exact pd hm
         . cases hs
       . split at hs
         . rename_i hc;have ha:=(Bool.and_eq_true _ _ |>.mp hc).1
           simp only [List.mem_map] at hs;obtain ⟨tl,htl,rfl⟩:=hs
           have hm:=ih (Nat.le_of_succ_le hk) htl;rw [hdp] at hm
           have hmem:rC 1 (mR0 tl)∈ke (dh c v 1) (dh c v 2) (dh c v 3) ((d0::rest).getD k1 []) []:=(nq hm).1 ha
           have heq:mR0 (1::tl)=rC 1 (mR0 tl):=by simp [rC,mR0,qM,iE,used];repeat' (first|constructor|omega)
           rw [heq];simp only [ha,Bool.true_or,ite_true];rw [ha] at hmem
           split;exact ml hmem;exact hmem
         . cases hs
       . split at hs
         . rename_i hc;have ha:=(Bool.and_eq_true _ _ |>.mp hc).1
           simp only [List.mem_map] at hs;obtain ⟨tl,htl,rfl⟩:=hs
           have hm:=ih (Nat.le_of_succ_le hk) htl;rw [hdp] at hm
           have hmem:rC 2 (mR0 tl)∈ke (dh c v 1) (dh c v 2) (dh c v 3) ((d0::rest).getD k1 []) []:=(nq hm).2.1 ha
           have heq:mR0 (2::tl)=rC 2 (mR0 tl):=by simp [rC,mR0,qM,iE,used];repeat' (first|constructor|omega)
           rw [heq];simp only [ha,Bool.true_or,Bool.or_true,ite_true];rw [ha] at hmem
           split;exact ml hmem;exact hmem
         . cases hs
       . split at hs
         . rename_i hc;have ha:=(Bool.and_eq_true _ _ |>.mp hc).1
           simp only [List.mem_map] at hs;obtain ⟨tl,htl,rfl⟩:=hs
           have hm:=ih (Nat.le_of_succ_le hk) htl;rw [hdp] at hm
           have hmem:rC 3 (mR0 tl)∈ke (dh c v 1) (dh c v 2) (dh c v 3) ((d0::rest).getD k1 []) []:=(nq hm).2.2 ha
           have heq:mR0 (3::tl)=rC 3 (mR0 tl):=by simp [rC,mR0,qM,iE,used];decide
           rw [heq];simp only [ha,Bool.or_true,ite_true];rw [ha] at hmem
           split;exact ml hmem;exact hmem
         . cases hs
theorem eA {n u v k:Nat} {arcs:Arcs} {rs:List Q7} {q:List Nat} (h:q∈j3 v rs k):q8 n u arcs v q∈cCF n u arcs v rs k :=
 List.mem_map.mpr ⟨mR0 q,d5 (Nat.le_refl k) h,rfl⟩
def qE (n u:Nat) (arcs:Arcs) (rows:List Q7) (caps:List (Nat×Nat)):List (List Q0) :=
 caps.map fun vk=>cCF n u arcs vk.1 rows vk.2
theorem yT {n u:Nat} {arcs:Arcs} {rows:List Q7}
 {caps:List (Nat×Nat)} {cols:List (List Nat)} (h:cols∈iL rows caps) :
 ∃ cis:List Q0,∃ hlen:cis.length=caps.length,
 cis.map Q0.col=cols ∧
 (∀ i (hi:i < caps.length),cis[i]'(hlen▸hi)=q8 n u arcs (caps[i]'hi).1 (cis[i]'(hlen▸hi)).col) ∧
 (∀ ci∈cis,ci.col.length=rows.length) ∧
     List.Forall₂ (·∈·) cis (qE n u arcs rows caps):=by
 induction caps generalizing cols with
 | nil =>
   simp only [iL,List.mem_singleton] at h;subst h
   exact ⟨[],rfl,rfl,(fun _ hi=>by cases hi),(fun _ hc=>by cases hc),List.Forall₂.nil⟩
 | cons vk rest ih =>
   simp only [iL,List.mem_flatMap,List.mem_map] at h;obtain ⟨col,hcol,cs,hcs,rfl⟩:=h;obtain ⟨cis,hlen,hmap,hmk,hR,hfit⟩:=ih hcs
   let ci0:=q8 n u arcs vk.1 col
   refine ⟨ci0::cis,by simp [hlen],?_,?_,?_,?_⟩
   . simp [ci0,q8,hmap]
   . intro i hi
     cases i with
     | zero=>simp [ci0,q8]
     | succ j =>
       have hj:j < rest.length:=Nat.lt_of_succ_lt_succ hi;simpa using hmk j hj
   . intro ci hci
     rcases List.mem_cons.mp hci with rfl | hr
     . exact zY hcol
     . exact hR ci hr
   . exact List.Forall₂.cons (eA hcol) hfit
theorem yY {n u R:Nat} {arcs:Arcs} {cis:List Q0} {doms:List (List Q0)}
 (hlen:cis.length=n)
 (hmk:∀ v (hv:v < n),cis[v]'(hlen ▸ hv)=q8 n u arcs v (cis[v]'(hlen ▸ hv)).col)
 (hR:∀ ci∈cis,ci.col.length=R)
 (harcs:iQ arcs (cis.map Q0.col)=true)
   (hfit:List.Forall₂ (· ∈ ·) cis doms) :
   List.Forall₂ (· ∈ ·) cis (qQ arcs doms):=by
 have hdlen:doms.length=n:=by
   have hle:cis.length=doms.length:=by
     clear hlen hmk hR harcs
     induction hfit with
     | nil=>rfl
     | cons _ _ ih=>simp [ih]
   omega
 have get_mem:∀ {xs:List Q0} {ds:List (List Q0)},
     List.Forall₂ (· ∈ ·) xs ds->∀ k (hk1 : k < xs.length) (hk2 : k < ds.length),xs[k]'hk1∈ds[k]'hk2:=by
   intro xs ds hf
   induction hf with
   | nil=>intro k hk1 _;simp at hk1
   | cons hx _ ih =>
     intro k hk1 hk2
     cases k with
     | zero=>exact hx
     | succ k=>exact ih k (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)
 have haux:∀ (b:Nat) (xs:List Q0) (ds:List (List Q0)),
     List.Forall₂ (· ∈ ·) xs ds →
     (∀ i (hi:i < xs.length),∃ hbi:b+i < n,xs[i]'hi=cis[b+i]'(hlen ▸ hbi)) →
     List.Forall₂ (· ∈ ·) xs (wQ arcs (doms.map wH) (doms.map wG) b ds):=by
   intro b xs ds hf hidx
   induction hf generalizing b with
   | nil=>exact .nil
   | @cons ci d xrest drest hmem _ ih =>
     obtain ⟨hb0_lt,hci_eq⟩:=hidx 0 (Nat.zero_lt_succ _)
     have hb_n:b < n:=by omega
     have hci:ci=cis[b]'(hlen ▸ hb_n):=by simpa using hci_eq
     refine .cons ?_ (ih (b+1) fun i hi => ?_)
     . have hall:∀ ab∈arcs,ab.2=b->ab.1 < (doms.map wH).length->ci.b0&&&(doms.map wH).getD ab.1 0=ci.b0∧ci.b1&&&(doms.map wG).getD ab.1 0=ci.b1:=by
         intro ⟨a,b'⟩ hab hb_eq ha_len;dsimp only at hb_eq ha_len ⊢;rw [hb_eq] at hab
         have ha_d:a < doms.length:=by simpa using ha_len
         have ha_n:a < n:=hdlen ▸ ha_d;have hpair:=List.all_eq_true.mp harcs (a,b) hab;dsimp only at hpair
         have hca_col:(cis.map Q0.col).getD a []=(cis[a]'(hlen ▸ ha_n)).col:=by
           have h1 : a < (cis.map Q0.col).length:=by simp [hlen,ha_n]
           rw [List.getD_eq_getElem _ _ h1,List.getElem_map]
         have hcb_col:(cis.map Q0.col).getD b []=(cis[b]'(hlen ▸ hb_n)).col:=by
           have h1 : b < (cis.map Q0.col).length:=by simp [hlen,hb_n]
           rw [List.getD_eq_getElem _ _ h1,List.getElem_map]
         rw [hca_col,hcb_col] at hpair;have hlb:(cis[b]'(hlen ▸ hb_n)).col.length=R:=hR _ (List.getElem_mem _);have hla:(cis[a]'(hlen ▸ ha_n)).col.length=R:=hR _ (List.getElem_mem _);have hb0:=congrArg Q0.b0 (hmk b hb_n);have ha0:=congrArg Q0.b0 (hmk a ha_n);have hb1:=congrArg Q0.b1 (hmk b hb_n);have ha1:=congrArg Q0.b1 (hmk a ha_n)
         have hsub0:ci.b0&&&(cis[a]'(hlen ▸ ha_n)).b0=ci.b0:=by rw [hci,hb0,ha0,q8,q8];dsimp only;exact qS hlb hla hpair 0
         have hsub1:ci.b1&&&(cis[a]'(hlen ▸ ha_n)).b1=ci.b1:=by rw [hci,hb1,ha1,q8,q8];dsimp only;exact qS hlb hla hpair 1
         have hm0:(doms.map wH).getD a 0=wH (doms[a]'(hdlen ▸ ha_n)):=by
           have h1 : a < (doms.map wH).length:=by simp [hdlen,ha_n]
           rw [List.getD_eq_getElem _ _ h1,List.getElem_map]
         have hm1:(doms.map wG).getD a 0=wG (doms[a]'(hdlen ▸ ha_n)):=by
           have h1 : a < (doms.map wG).length:=by simp [hdlen,ha_n]
           rw [List.getD_eq_getElem _ _ h1,List.getElem_map]
         rw [hm0,hm1]
         refine ⟨y3 fun j hj=>?_,y3 fun j hj=>?_⟩
         . have hja:(cis[a]'(hlen ▸ ha_n)).b0.testBit j=true:=by have:=congrArg (·.testBit j) hsub0;rw [Nat.testBit_and,hj,Bool.true_and] at this;exact this
           rw [wH,aG,Bool.or_eq_true];exact Or.inr (List.any_eq_true.mpr ⟨_,get_mem hfit a (hlen ▸ ha_n) (hdlen ▸ ha_n),hja⟩)
         . have hja:(cis[a]'(hlen ▸ ha_n)).b1.testBit j=true:=by have:=congrArg (·.testBit j) hsub1;rw [Nat.testBit_and,hj,Bool.true_and] at this;exact this
           rw [wG,aF,Bool.or_eq_true];exact Or.inr (List.any_eq_true.mpr ⟨_,get_mem hfit a (hlen ▸ ha_n) (hdlen ▸ ha_n),hja⟩)
       have hwm:=tS (arcs:=arcs) (ub0:=doms.map wH) (ub1:=doms.map wG) (b:=b) (ci:=ci) hall
       cases hw:wQM arcs (doms.map wH) (doms.map wG) b with
       | none=>exact hmem
       | some p=>
         rcases p with ⟨m0,m1⟩;rw [hw] at hwm;dsimp only at hwm
         exact List.mem_filter.mpr ⟨hmem,by simp [hwm.1,hwm.2]⟩
     . obtain ⟨hbi,heq⟩:=hidx (i+1) (Nat.succ_lt_succ hi)
       have hsub_i:(b+1)+i=b+(i+1):=by omega
       exact ⟨by omega,by simpa [hsub_i] using heq⟩
 exact haux 0 cis doms hfit fun i hi=>⟨by omega,by simp⟩
def bY (n u:Nat) (arcs:Arcs) (rows:List Q7) :
 List (Nat×Nat)->Option (List (List Q0))
 | []=>some []
 | vk::rest =>
   let d:=cCF n u arcs vk.1 rows vk.2
   if d.isEmpty then none else
   match bY n u arcs rows rest with
   | none=>none
   | some ds=>some (d::ds)
theorem bX (n u:Nat) (arcs:Arcs) (rows:List Q7) :
 ∀ {cis:List Q0} {caps:List (Nat×Nat)},
     List.Forall₂ (· ∈ ·) cis (qE n u arcs rows caps) →
     bY n u arcs rows caps=some (qE n u arcs rows caps)
 | [],[],_=>rfl
 | [],_ :: _,h => by cases h
 | _ :: _,[],h => by cases h
 | ci::_,vk::caps,h=> by
   cases h with
   | cons hmem hrest =>
     have hne:(cCF n u arcs vk.1 rows vk.2).isEmpty=false :=
       List.isEmpty_eq_false_iff_exists_mem.mpr ⟨ci,hmem⟩
     have ih:=bX n u arcs rows hrest
     simp only [bY,hne,Bool.false_eq_true,ite_false,ih];rfl
theorem yJ {α : Type} : ∀ {xs:List α} {ds:List (List α)},
   List.Forall₂ (· ∈ ·) xs ds->ds.any List.isEmpty=false
 | [],[],_=>rfl
 | [],_ :: _,h => by cases h
 | _ :: _,[],h => by cases h
 | x::_,d::_,h=> by
   cases h with
   | cons hmem hrest =>
     have h1 : d.isEmpty=false:=List.isEmpty_eq_false_iff_exists_mem.mpr ⟨x,hmem⟩
     simp only [List.any_cons,h1,Bool.false_or]
     exact yJ hrest
def aSE (cw:List Nat) (m:Q2) (u:Nat) (arcs:Arcs) (qs:List Cut):Bool :=
 let n:=(ao m).length
 let tags:=qs.map (nH n arcs)
 let caps:=(List.range n).map (fun v=>(v,fN n u arcs v))
 if tags.any (fun t=>t.posL&&&t.pureR != 0||t.posR&&&t.pureL != 0) ||
   caps.any (fun (v,c)=>et tags v > c) then true
 else
   let sp:=(caps.map (fun (v,c)=>c - et tags v)).sum
   let useSp:=decide (0 < spare n u)
   let lo:=tags.length
   (List.range (sp+1)).all fun extra =>
     let rows:=tags++List.replicate extra Q7.empty
     let R:=rows.length
     let fM:=(1<<<R) - 1
     match bY n u arcs rows caps with
     | none=>true
     | some ds0 =>
       let ds:=if arcs.isEmpty then ds0 else qQ arcs ds0
       if ds.any List.isEmpty then true
       else
         let sdoms:=wJ arcs useSp (vF 0 ds)
         match q3 lo extra sdoms with
         | (pairs,tR,tP) =>
           if (tR&&&fM) != fM then true
           else if tP < extra then true
           else
             qZ arcs useSp fM lo extra (fun past =>
               let ph:=aO cw R past
               !vL ph ||
               jd (gI (ph.map g2)) ||
               let mat:=wY n past
               !(iH n u arcs mat&&iR n u arcs mat) ||
               rs.any (fun e=>e.fits m (gC mat)) ||
               !kJ 6 n mat)
               pairs [] 0 fM fM fM fM
theorem yU {arcs:Arcs} {useSp:Bool} {fM lo extra:Nat}
 {finish:List (Nat×Q0)->Bool} {doms:List (Nat×List Q0)}
   (ok:(match q3 lo extra doms with
     | (pairs,tR,tP) =>
       if (tR&&&fM) != fM then true
       else if tP < extra then true
       else qZ arcs useSp fM lo extra finish pairs [] 0 fM fM fM fM)=true)
   (ht:((q3 lo extra doms).2.1&&&fM)=fM)
   (hp:extra<=(q3 lo extra doms).2.2) :
   qZ arcs useSp fM lo extra finish (q3 lo extra doms).1 [] 0 fM fM fM fM=true:=by
 generalize hd : q3 lo extra doms = dr at ok ht hp ⊢
 rcases dr with ⟨pairs,tR,tP⟩;dsimp only at ok ht hp ⊢;rw [ht] at ok
 simp only [bne_self_eq_false,Bool.false_eq_true,ite_false] at ok;rw [ite_eq_right (by omega)] at ok;exact ok
theorem aT {n u:Nat} {arcs:Arcs} {rows:List Q7} {caps:List (Nat×Nat)}
 {useSp:Bool} {fM lo extra:Nat} {finish:List (Nat×Q0)->Bool}
 {cis:List Q0}
   (ok:(match bY n u arcs rows caps with
     | none=>true
     | some ds0 =>
       let ds:=if arcs.isEmpty then ds0 else qQ arcs ds0
       if ds.any List.isEmpty then true
       else
         let sdoms:=wJ arcs useSp (vF 0 ds)
         match q3 lo extra sdoms with
         | (pairs,tR,tP) =>
           if (tR&&&fM) != fM then true
           else if tP < extra then true
           else qZ arcs useSp fM lo extra finish pairs [] 0 fM fM fM fM)=true)
   (hfit0 : List.Forall₂ (· ∈ ·) cis (qE n u arcs rows caps))
   (hfit:List.Forall₂ (· ∈ ·) cis (if arcs.isEmpty then qE n u arcs rows caps else qQ arcs (qE n u arcs rows caps)))
   (ht:((q3 lo extra (wJ arcs useSp (vF 0 (if arcs.isEmpty then qE n u arcs rows caps else qQ arcs (qE n u arcs rows caps))))).2.1&&&fM)=fM)
   (hp:extra<=(q3 lo extra (wJ arcs useSp (vF 0 (if arcs.isEmpty then qE n u arcs rows caps else qQ arcs (qE n u arcs rows caps))))).2.2) :
   qZ arcs useSp fM lo extra finish (q3 lo extra (wJ arcs useSp (vF 0 (if arcs.isEmpty then qE n u arcs rows caps else qQ arcs (qE n u arcs rows caps))))).1 [] 0 fM fM fM fM=true:=by rw [bX n u arcs rows hfit0] at ok;dsimp only at ok;rw [yJ hfit] at ok;simp only [Bool.false_eq_true,ite_false] at ok;exact yU ok ht hp
theorem cQ {cw:List Nat} {m:Q2} {u:Nat} {arcs:Arcs} {qs:List Cut}
 (hcw:cw=qF m) (ok:aSE cw m u arcs qs=true) :
 (vE m u arcs qs).all (fun cols =>
     (!qT (da m cols)||jd (da m cols)) ||
     rs.any (fun e=>e.fits m (gC cols)))=true:=by
 subst hcw;unfold aSE at ok;unfold vE;dsimp only at ok ⊢
 split at ok
 . rename_i hbad;rw [ite_eq_left hbad];rfl
 . rename_i hgood;rw [ite_eq_right hgood];apply List.all_eq_true.mpr;intro cols hcols
   by_cases hpot : qT (da m cols) = true
   . obtain ⟨hcand,hkeep⟩:=List.mem_filter.mp hcols
     simp only [lM,List.mem_flatMap,List.mem_range,List.mem_filter,Bool.and_eq_true] at hcand;obtain ⟨extra,hex,hm,ha,hne⟩:=hcand;have wok:=List.all_eq_true.mp ok extra (List.mem_range.mpr hex)
     let n:=(ao m).length;let tags:=qs.map (nH n arcs);let lo:=tags.length
     let rows:=tags++List.replicate extra Q7.empty
     let caps:=(List.range n).map (fun v=>(v,fN n u arcs v))
     have hloR:lo+extra=rows.length:=by simp [rows,lo]
     obtain ⟨cis,hlen,hmap,hmk,hR,hfit0⟩:=yT (n:=n) (u:=u) (arcs:=arcs) hm
     have hlen_n:cis.length=n:=by simpa [caps] using hlen
     have hmk_n:∀ v (hv:v < n),cis[v]'(hlen_n ▸ hv)=q8 n u arcs v (cis[v]'(hlen_n ▸ hv)).col:=by
       intro v hv;have hv':v < caps.length:=by simpa [caps] using hv
       have:=hmk v hv';have hf:(caps[v]'hv').1=v:=by simp [caps]
       simpa [hf] using this
     have harcs':iQ arcs (cis.map Q0.col)=true:=hmap.symm ▸ ha
     have hfit:List.Forall₂ (· ∈ ·) cis (if arcs.isEmpty then qE n u arcs rows caps else qQ arcs (qE n u arcs rows caps)):=by
       split
       . exact hfit0
       . exact yY hlen_n hmk_n hR harcs' hfit0
     simp only [Bool.and_eq_true] at hkeep;have hne':iU rows.length (cis.map Q0.col)=true:=hmap.symm ▸ hne;have hsh':iH n u arcs (cis.map Q0.col)=true:=hmap.symm ▸ hkeep.1.1;have htch':iR n u arcs (cis.map Q0.col)=true:=hmap.symm ▸ hkeep.1.2
     let sdoms:=wJ arcs (decide (0 < spare n u)) (vF 0 ((if arcs.isEmpty then qE n u arcs rows caps else qQ arcs (qE n u arcs rows caps))))
     obtain ⟨aPs,hPm0,hFs⟩:=z7 (aJ hfit 0) (aU arcs (decide (0 < spare n u)) (vF 0 ((if arcs.isEmpty then qE n u arcs rows caps else qQ arcs (qE n u arcs rows caps)))))
     have htot:((q3 lo extra sdoms).2.1&&&((1<<<rows.length) - 1))=(1<<<rows.length) - 1:=by
       apply wF;intro j hj;obtain ⟨c,hcm,hnz⟩:=List.any_eq_true.mp (List.all_eq_true.mp hne' j (List.mem_range.mpr hj));rw [List.mem_map] at hcm;obtain ⟨ci,hci,rfl⟩:=hcm;obtain ⟨k,hk0,heq⟩:=List.getElem_of_mem hci;have hlc:ci.col.length=rows.length:=hR ci hci
       have hrm:ci.rmask=qM (· != 0) ci.col:=by
         have:=hmk_n k (hlen_n ▸ hk0);rw [heq] at this;exact congrArg Q0.rmask this
       have hb:ci.rmask.testBit j=true:=by rw [hrm,qC,ite_eq_left (by omega)];exact hnz
       have hkp:(k,ci)∈aPs:=hPm0.mem_iff.mpr (by simpa [heq] using v6 (k:=0) k hk0);exact w8 (lo:=lo) (extra:=extra) hFs hkp j hb
     have hTp:extra<=(q3 lo extra sdoms).2.2:=by
       have hb:=vT (lo:=lo) (extra:=extra) hFs 0;rw [wS] at hb
       have hz:q7 lo extra (aPs.foldl (fun acc p=>acc|||p.2.rmask) 0)=0:=by
         apply qV;intro j hj
         have hjR:lo+j < rows.length:=by omega
         obtain ⟨c,hcm,hnz⟩:=List.any_eq_true.mp (List.all_eq_true.mp hne' (lo+j) (List.mem_range.mpr hjR));rw [List.mem_map] at hcm;obtain ⟨ci,hci,rfl⟩:=hcm;obtain ⟨k,hk0,heq⟩:=List.getElem_of_mem hci;have hlc:ci.col.length=rows.length:=hR ci hci
         have hrm:ci.rmask=qM (· != 0) ci.col:=by
           have:=hmk_n k (hlen_n ▸ hk0);rw [heq] at this;exact congrArg Q0.rmask this
         have hb0 : ci.rmask.testBit (lo+j)=true:=by rw [hrm,qC,ite_eq_left (by omega)];exact hnz
         have hkp:(k,ci)∈aPs:=hPm0.mem_iff.mpr (by simpa [heq] using v6 (k:=0) k hk0);rw [vY,Bool.or_eq_true];exact Or.inr (List.any_eq_true.mpr ⟨(k,ci),hkp,hb0⟩)
       rw [hz,Nat.zero_add] at hb;exact hb
     obtain ⟨past,hpast,hfin⟩:=z8 hloR hlen_n hPm0 hmk_n hR harcs' hne' hsh' htch'
       (past := []) (tail := aPs) rfl hFs (fun _ h0 => by cases h0)
       (fun j hj _=>vM hj) (fun j hj _=>vM hj)
       (fun j hj _=>vM hj) (fun j hj _=>vM hj)
       (aT wok hfit0 hfit htot hTp)
     have hlen_c:cols.length=(ao m).length:=by rw [<- hmap,List.length_map,hlen_n]
     have hhead:(cols.head?.getD []).length=rows.length:=by
       cases hcs : cols with
       | nil =>
         cases hrl : rows.length with
         | zero=>rfl
         | succ r0 =>
           have hrow:=List.all_eq_true.mp hne 0 (List.mem_range.mpr (by rw [hrl];exact Nat.zero_lt_succ _));rw [hcs] at hrow;simp at hrow
       | cons c0 cs0 =>
         have hm0 : c0∈cols:=by rw [hcs];exact List.mem_cons_self
         rw [<- hmap,List.mem_map] at hm0;obtain ⟨ci,hci,rfl⟩:=hm0;exact hR ci hci
     have hcw_len:(qF m).length=n:=by simp [qF,n]
     have hph:aO (qF m) rows.length past=wZ (qF m) cols:=by
       unfold aO wZ;dsimp only;rw [hhead];apply List.map_congr_left;intro j hj;have hjR:j < rows.length:=List.mem_range.mp hj
       have hcol_at:∀ (v:Nat) (hv:v < n),cols.getD v []=(cis[v]'(hlen_n ▸ hv)).col:=by
         intro v hv;rw [<- hmap,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem (hlen_n ▸ hv)];rfl
       have hb0_at:∀ (v:Nat) (hv:v < n),(cis[v]'(hlen_n ▸ hv)).b0.testBit j=((cols.getD v []).getD j 0).testBit 0:=by
         intro v hv;have hm:=congrArg Q0.b0 (hmk_n v hv);dsimp only [q8] at hm;rw [hm,qC,ite_eq_left (by rw [hR _ (List.getElem_mem _)];exact hjR),hcol_at v hv]
       have hb1_at:∀ (v:Nat) (hv:v < n),(cis[v]'(hlen_n ▸ hv)).b1.testBit j=((cols.getD v []).getD j 0).testBit 1:=by
         intro v hv;have hm:=congrArg Q0.b1 (hmk_n v hv);dsimp only [q8] at hm;rw [hm,qC,ite_eq_left (by rw [hR _ (List.getElem_mem _)];exact hjR),hcol_at v hv]
       apply Prod.ext <;> (apply Nat.eq_of_testBit_eq;intro i;apply Bool.eq_iff_iff.mpr)
       . rw [(wO (qF m) j past (0,0) i).1,Nat.zero_testBit,Bool.false_eq_true,false_or,zU]
         constructor
         . rintro ⟨⟨v,ci⟩,hpm,hb0,hwi⟩
           obtain ⟨v0,hv0,hv_eq,rfl⟩:=wX (hpast.mem_iff.mp hpm)
           have hv0':v=v0:=by omega
           subst hv0';have hv:v < n:=hlen_n ▸ hv0;have hvc:v < (qF m).length:=hcw_len.symm ▸ hv
           refine ⟨v,hvc,?_,?_⟩
           . simp only [gU,cd,hlen_c];exact ⟨hv,by simpa [hb0_at v hv] using hb0⟩
           . simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hvc] using hwi
         . rintro ⟨v,hvc,hdec,hwi⟩
           have hv:v < n:=hcw_len ▸ hvc;simp only [gU,cd,hlen_c] at hdec
           refine ⟨(v,cis[v]'(hlen_n ▸ hv)),hpast.mem_iff.mpr (by simpa using v6 (k:=0) v (hlen_n ▸ hv)),(hb0_at v hv).trans hdec.2,?_⟩
           simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hvc] using hwi
       . rw [(wO (qF m) j past (0,0) i).2,Nat.zero_testBit,Bool.false_eq_true,false_or,zU]
         constructor
         . rintro ⟨⟨v,ci⟩,hpm,hb1,hwi⟩
           obtain ⟨v0,hv0,hv_eq,rfl⟩:=wX (hpast.mem_iff.mp hpm)
           have hv0':v=v0:=by omega
           subst hv0';have hv:v < n:=hlen_n ▸ hv0;have hvc:v < (qF m).length:=hcw_len.symm ▸ hv
           refine ⟨v,hvc,?_,?_⟩
           . simp only [gU,cd,hlen_c];exact ⟨hv,by simpa [hb1_at v hv] using hb1⟩
           . simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hvc] using hwi
         . rintro ⟨v,hvc,hdec,hwi⟩
           have hv:v < n:=hcw_len ▸ hvc;simp only [gU,cd,hlen_c] at hdec
           refine ⟨(v,cis[v]'(hlen_n ▸ hv)),hpast.mem_iff.mpr (by simpa using v6 (k:=0) v (hlen_n ▸ hv)),(hb1_at v hv).trans hdec.2,?_⟩
           simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hvc] using hwi
     have hmat:wY n past=cols:=by
       rw [<- hmap];apply List.ext_getElem
       . simp [wY,hlen_n]
       . intro v hv1 hv2
         have hvn:v < n:=by simpa [wY] using hv1
         have hvc:(v,cis[v]'(hlen_n ▸ hvn))∈past :=
           hpast.mem_iff.mpr (by simpa using v6 (k:=0) v (hlen_n ▸ hvn))
         have hfc:w7 v past=some (cis[v]'(hlen_n ▸ hvn)) :=
           aS hvc (fun c' hc'=> by
             obtain ⟨j,hj,hvj,hc⟩:=wX (hpast.mem_iff.mp hc')
             have heq:j=v:=by omega
             subst heq;exact hc.symm)
         simp only [wY,List.getElem_map,List.getElem_range,hfc]
     have hpf:vL (wZ (qF m) cols)=true :=
       w4 (by rw [yS hlen_c];exact hpot)
     have hphys:gI ((wZ (qF m) cols).map g2)=da m cols :=
       (wL hlen_c).symm
     rw [hph,hphys,hmat] at hfin;simpa [hpot,hpf,hkeep.1.1,hkeep.1.2,hkeep.2,Bool.or_assoc] using hfin
   . simp [hpot]
def ff {α : Type} : Nat->List α -> List α
 | _,[]=>[]
 | m,x::xs=>if m&&&1==1 then x::ff (m>>>1) xs else ff (m>>>1) xs
theorem yW {α : Type} {m:Nat} {xs:List α} {x : α} (h:x∈ff m xs):x∈xs:=by
 induction xs generalizing m with
 | nil=>simp [ff] at h
 | cons a rest ih =>
   simp only [ff] at h
   split at h
   . rcases List.mem_cons.mp h with rfl | hr
     . exact List.mem_cons_self
     . exact List.mem_cons_of_mem a (ih hr)
   . exact List.mem_cons_of_mem a (ih h)
inductive BMap (α : Type) where
 | empty
 | node (val:Option α) (l r:BMap α)
def BMap.get {α : Type} : BMap α -> Nat->Option α
 | .empty,_=>none
 | .node v l r,k =>
   if k==0 then v
   else if k&&&1==1 then l.get (k>>>1) else r.get (k>>>1)
def BMap.setAux {α : Type} : Nat->BMap α -> Nat -> α -> BMap α
 | 0,m,_,_=>m
 | fuel+1,.empty,k,x =>
   if k==0 then .node (some x) .empty .empty
   else if k&&&1==1 then .node none (BMap.setAux fuel .empty (k>>>1) x) .empty
   else .node none .empty (BMap.setAux fuel .empty (k>>>1) x)
 | fuel+1,.node v l r,k,x =>
   if k==0 then .node (some x) l r
   else if k&&&1==1 then .node v (BMap.setAux fuel l (k>>>1) x) r
   else .node v l (BMap.setAux fuel r (k>>>1) x)
def BMap.All {α : Type} (P : α -> Prop):BMap α -> Prop
 | .empty=>True
 | .node v l r=>(∀ x,v=some x->P x)/\l.All P/\r.All P
theorem BMap.get_mem {α : Type} {P : α -> Prop} {m:BMap α} (hm:m.All P) {k:Nat} {y : α}
   (h:m.get k=some y):P y:=by
 induction m generalizing k with
 | empty=>simp [BMap.get] at h
 | node v l r ihl ihr =>
   simp only [BMap.get] at h
   split at h
   . exact hm.1 y h
   . split at h
     . exact ihl hm.2.1 h
     . exact ihr hm.2.2 h
theorem BMap.setAux_all {α : Type} {P : α -> Prop} {fuel:Nat} {m:BMap α} {k:Nat} {x : α}
   (hm:m.All P) (hx:P x):(BMap.setAux fuel m k x).All P:=by
 induction fuel generalizing m k with
 | zero=>exact hm
 | succ fuel ih =>
   cases m with
   | empty =>
     simp only [BMap.setAux]
     split
     . exact ⟨fun _ h=> by injection h with e;exact e ▸ hx,trivial,trivial⟩
     . split
       . exact ⟨(fun _ h => by cases h),ih (m := .empty) trivial,trivial⟩
       . exact ⟨(fun _ h => by cases h),trivial,ih (m := .empty) trivial⟩
   | node v l r =>
     simp only [BMap.setAux]
     split
     . exact ⟨fun _ h=> by injection h with e;exact e ▸ hx,hm.2.1,hm.2.2⟩
     . split
       . exact ⟨hm.1,ih hm.2.1,hm.2.2⟩
       . exact ⟨hm.1,hm.2.1,ih hm.2.2⟩
abbrev Q6:=List Cut
abbrev qA:=List Nat×(Nat×BMap Q6)
def vW (step:Q6->qA->Option qA) :
 List Q6->qA->Option qA
 | [],input=>some input
 | b::more,input=>(step b input).bind (vW step more)
def v8 (cap:List Nat) (de:Q6->Bool) :
 Nat->Q6->qA->Option qA
 | 0,_,_=>none
 | _,_,([],_)=>none
 | fuel+1,board,(v::todo,(sz,known)) =>
   if v=15 then
     if (lN board.length board).eraseDups.all de then
       let sz':=sz+1
       some (todo,(sz',BMap.setAux 10 known sz' board))
     else none
   else if v < 15 then
     if oD cap board v=0 then none
     else (vW (v8 cap de fuel) ((CutCheck.next v board).map hD)
         (todo,(sz,known))).map (fun out =>
           let sz':=out.2.1+1
           (out.1,(sz',BMap.setAux 10 out.2.2 sz' board)))
   else
     if known.get (v - 15)==some board then some (todo,(sz,known)) else none
theorem zS
 {Good:Q6->Prop} {step:Q6->qA->Option qA}
 (step_sound:∀ {b before after},step b before=some after →
 before.2.2.All Good->Good b/\after.2.2.All Good)
 {boards:List Q6} {input out:qA}
 (ok:vW step boards input=some out)
 (jp:input.2.2.All Good) :
   (∀ b∈boards,Good b)/\out.2.2.All Good:=by
 induction boards generalizing input with
 | nil =>
   change some input=some out at ok;have same:=Option.some.inj ok;subst out;exact ⟨by simp,jp⟩
 | cons first tail ih =>
   simp only [vW] at ok
   cases h : step first input with
   | none=>simp [h] at ok
   | some mid =>
     rw [h] at ok;have head:=step_sound h jp;have rest:=ih ok head.2
     exact ⟨fun b hb=>(List.mem_cons.mp hb).elim (fun eq=>eq ▸ head.1) (rest.1 b),rest.2⟩
def vI {cap:List Nat} (model:Model cap) (de:Q6->Bool)
 (b:Q6):Prop:=hX model b->∃ q,de q=true/\j4 model q
theorem aD {cap:List Nat} (M:Model cap) {de:Q6->Bool}
 {fuel:Nat} {board:Q6} {input out:qA}
 (accept:v8 cap de fuel board input=some out)
 (jp:input.2.2.All (vI M de)) :
   vI M de board/\out.2.2.All (vI M de):=by
 induction fuel generalizing board input out with
 | zero=>simp [v8] at accept
 | succ fuel ih =>
   obtain ⟨todo,sz,known⟩:=input
   cases todo with
   | nil=>simp [v8] at accept
   | cons v stream =>
     simp only [v8] at accept
     split at accept
     . split at accept
       . rename_i leaf
         have jo:vI M de board:=by
           intro pq;obtain ⟨q,hq,good⟩:=m9 pq (le_refl board.length);exact ⟨q,List.all_eq_true.mp leaf q (List.mem_eraseDups.mpr hq),good⟩
         injection accept with e
         subst out;exact ⟨jo,BMap.setAux_all jp jo⟩
       . contradiction
     . split at accept
       . split at accept
         . contradiction
         . rename_i nonzero
           cases h : vW (v8 cap de fuel) ((CutCheck.next v board).map hD)
               (stream,(sz,known)) with
           | none=>simp [h] at accept
           | some mid =>
             rw [h] at accept
             have rf:=zS (fun ok old=>ih ok old) h jp
             have jo:vI M de board:=by
               intro pq;obtain ⟨child,hc,hr⟩:=rA M pq (Nat.pos_of_ne_zero nonzero);exact rf.1 _ (List.mem_map_of_mem hc) (i2 hr)
             injection accept with e
             subst out;exact ⟨jo,BMap.setAux_all rf.2 jo⟩
       . split at accept
         . rename_i present
           have heq:known.get (v - 15)=some board:=beq_iff_eq.mp present
           injection accept with e
           subst out;exact ⟨BMap.get_mem jp heq,jp⟩
         . contradiction
theorem y8 {N:Nat} {D:OrderedCircuit N} {S:D.X4}
 (K:Q4 S) (bound:S.bl<=6) :
 hX (gF K bound)
 (mJ (ao K.ag).length (fF K.ag true)
       (fF K.ag false) K.ad.al):=by
 let rep:=K.ad.aj
 let neighbor (v:K.Class):=nE K bound v
 let G:=fF K.ag true
 let Z:=fF K.ag false
 have on (a b:K.Class) (h:g8 G a.val b.val=true):S.Adj (rep a) (rep b) :=
   (K.ad.graph_bit a b).mp (K.dy (label:=true) (v:=a) (w:=b) h)
 have off (a b:K.Class) (h:g8 Z a.val b.val=true):¬ S.Adj (rep a) (rep b):=by
   intro e;have y:=(K.ad.graph_bit a b).mpr e;rw [K.dy (label:=false) (v:=a) (w:=b) h] at y
   contradiction
 have weak:=mH S rep K.ad.au K.ad.bt
   neighbor G Z K.ad.al 6 on off K.ad.cL bound
 intro c mem;obtain ⟨bare,code,p⟩:=weak c mem;exact ⟨bare,code,⟨p.left,p.right,p.ed,p.dt⟩⟩
def z5 (cap:List Nat) (de:Q6->Bool) (board:Q6) (trace:List Nat):Bool :=
 match v8 cap de (board.length+1) board (trace,(0,.empty)) with
 | some (rest,_)=>rest.isEmpty
 | none=>false
theorem zE {cap:List Nat} (M:Model cap) {de:Q6->Bool}
 {board:Q6} {trace:List Nat} (ok:z5 cap de board trace=true) :
   vI M de board:=by
 unfold z5 at ok
 generalize h : v8 cap de (board.length + 1) board (trace,(0,.empty)) = out at ok
 cases out with
 | none=>contradiction
 | some st=>exact (aD M h trivial).1
def uC (n mask:Nat):List Nat :=
 (List.range n).map fun v=>(mask>>>(3*v))&&&7
def uA (code:Nat):Arcs :=
 (List.range (code&&&15)).map fun i =>
  let b:=(code>>>(4+8*i))&&&255
  (b>>>4,b&&&15)
inductive X1 where
 | cover (sd:Nat) (re:Nat) (trace:List Nat)
 | dag (arcCode:Nat) (re:Nat) (trace:List Nat)
def cJ (m:Q2) (u:Nat) (a:Arcs):List Nat :=
 let n:=(ao m).length
 (List.range n).map (fN n u a)
def X1.covers (m:Q2) (u:Nat) (a:Arcs):X1->Bool
 | .cover hm _ _ =>
   let n:=(ao m).length
   let higher:=uC n hm
   (List.range n).all fun v =>
     decide ((cJ m u a).getD v 0<=higher.getD v 0)
 | .dag ac _ _=>decide (uA ac=a)
def cWk (f:Q6->qA->List Q6->Option (qA×List Q6)) :
 List Q6->qA->List Q6->Option (qA×List Q6)
 | [],st,acc=>some (st,acc)
 | b::bs,st,acc=>match f b st acc with | some (st',acc')=>cWk f bs st' acc' | none=>none
def frQ : Nat → List Q6 → List Q6
 | 0,bs=>bs
 | k+1,bs=>bs++frQ k (bs.flatMap r8).eraseDups
theorem tV {b q:Q6} : ∀ {k:Nat} {bs:List Q6},b∈bs→q∈lN k b→q∈frQ k bs:=by
 intro k
 induction k generalizing b with
 | zero=>intro bs hb h;have he:q=b:=List.mem_singleton.mp h;exact he ▸ hb
 | succ k ih=>
   intro bs hb h
   rcases List.mem_cons.mp h with h|h
   . exact List.mem_append_left _ (h ▸ hb)
   . obtain ⟨c,hc,hq⟩:=List.mem_flatMap.mp h
     exact List.mem_append_right _ (ih (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨b,hb,hc⟩)) hq)
def cLv (cap:List Nat) :
 Nat->Q6->qA->List Q6->Option (qA×List Q6)
 | 0,_,_,_=>none
 | _,_,([],_),_=>none
 | fuel+1,b,(v::t,(sz,kn)),acc =>
   if v=15 then some ((t,(sz+1,BMap.setAux 10 kn (sz+1) b)),frQ b.length [b]++acc)
   else if v < 15 then
     if oD cap b v=0 then none
     else match cWk (cLv cap fuel) ((CutCheck.next v b).map hD) (t,(sz,kn)) acc with
       | some (o,acc')=>some ((o.1,(o.2.1+1,BMap.setAux 10 o.2.2 (o.2.1+1) b)),acc')
       | none=>none
   else if kn.get (v - 15)==some b then some ((t,(sz,kn)),acc) else none
theorem bW {f:Q6->qA->List Q6->Option (qA×List Q6)}
 (hf:∀ b st acc o acc',f b st acc=some (o,acc')->∀ q∈acc,q∈acc')
 {bs:List Q6} {st o:qA} {acc acc':List Q6}
   (h:cWk f bs st acc=some (o,acc')):∀ q∈acc,q∈acc':=by
 induction bs generalizing st acc with
 | nil=>simp only [cWk] at h;injection h with he;injection he with _ h2;subst h2;exact fun _ hq=>hq
 | cons b bs ih =>
   simp only [cWk] at h;cases hs : f b st acc with
   | none=>simp [hs] at h | some p=>rw [hs] at h;exact fun q hq=>ih h q (hf b st acc p.1 p.2 hs q hq)
theorem cW {cap:List Nat} {fuel:Nat} :
   ∀ b st acc o acc',cLv cap fuel b st acc=some (o,acc')->∀ q∈acc,q∈acc':=by
 induction fuel with
 | zero=>intro _ _ _ _ _ h;simp [cLv] at h
 | succ fuel ih =>
   intro b ⟨td,sz,kn⟩ acc o acc' h;cases td with
   | nil=>simp [cLv] at h
   | cons v t =>
     simp only [cLv] at h;split at h
     . injection h with he;injection he with _ h2;subst h2;exact fun q hq=>List.mem_append_right _ hq
     . split at h
       . split at h
         . cases h
         . cases hcw : cWk (cLv cap fuel) ((CutCheck.next v b).map hD) (t,(sz,kn)) acc with
           | none=>simp [hcw] at h
           | some p=>rw [hcw] at h;injection h with he;injection he with _ h2;subst h2;exact bW ih hcw
       . split at h
         . injection h with he;injection he with _ h2;subst h2;exact fun _ hq=>hq
         . cases h
theorem c8 {lf:Q6->Bool}
 {fC:Q6->qA->List Q6->Option (qA×List Q6)}
 {fR:Q6->qA->Option qA}
 (hm:∀ b st acc o acc',fC b st acc=some (o,acc')->∀ q∈acc,q∈acc')
 (hs:∀ b st acc o acc',fC b st acc=some (o,acc')->(∀ q∈acc',lf q=true)->fR b st=some o)
 {bs:List Q6} {st o:qA} {acc acc':List Q6}
   (h:cWk fC bs st acc=some (o,acc')) (ha:∀ q∈acc',lf q=true):vW fR bs st=some o:=by
 induction bs generalizing st acc with
 | nil=>simp only [cWk] at h;injection h with he;injection he with h1 _;subst h1;rfl
 | cons b bs ih =>
   simp only [cWk] at h;cases h1 : fC b st acc with
   | none=>simp [h1] at h
   | some p =>
     rw [h1] at h;have hr:=hs b st acc p.1 p.2 h1 (fun q hq=>ha q (bW hm h q hq))
     simp only [vW,hr,Option.bind_some];exact ih h
theorem cB {cap:List Nat} {lf:Q6->Bool}
 {fuel:Nat} {b:Q6} {st o:qA} {acc acc':List Q6}
 (hc:cLv cap fuel b st acc=some (o,acc')) (ha:∀ q∈acc',lf q=true) :
   v8 cap lf fuel b st=some o:=by
 induction fuel generalizing b st o acc acc' with
 | zero=>simp [cLv] at hc
 | succ fuel ih =>
   obtain ⟨td,sz,kn⟩ := st;cases td with
   | nil=>simp [cLv] at hc
   | cons v t =>
     simp only [cLv] at hc;simp only [v8];split at hc
     . rename_i h1;simp only [h1,↓reduceIte];injection hc with he;injection he with h2 h3;subst h2;subst h3
       have hl:(lN b.length b).eraseDups.all lf=true:=List.all_eq_true.mpr fun q hq=>ha q (List.mem_append_left _ (tV List.mem_cons_self (List.mem_eraseDups.mp hq)))
       simp only [hl,↓reduceIte]
     . rename_i h1;simp only [h1,↓reduceIte];split at hc
       . rename_i h2;simp only [h2,↓reduceIte];split at hc
         . cases hc
         . rename_i h3;simp only [h3,↓reduceIte]
           cases hcw : cWk (cLv cap fuel) ((CutCheck.next v b).map hD) (t,(sz,kn)) acc with
           | none=>simp [hcw] at hc
           | some p =>
             rw [hcw] at hc;injection hc with he;injection he with h4 h5;subst h4;subst h5
             rw [c8 (cW (cap:=cap) (fuel:=fuel)) (fun _ _ _ _ _ h0 ha0=>ih h0 ha0) hcw ha];rfl
       . rename_i h2;simp only [h2,↓reduceIte];split at hc
         . rename_i h3;simp only [h3,↓reduceIte];injection hc with he;injection he with h4 _;subst h4;rfl
         . cases hc
structure P2 (α:Type) where
 l:α
 r:α
abbrev T1:=P2 (List Q6)
abbrev T2:=P2 T1
abbrev T3:=P2 T2
abbrev T4:=P2 T3
def eT1:T1:=⟨[],[]⟩
def eT2:T2:=⟨eT1,eT1⟩
def eT3:T3:=⟨eT2,eT2⟩
def eT4:T4:=⟨eT3,eT3⟩
def qH (q:Q6):Nat:=
 match q with
 | []=>0
 | c::rest=>
   let d:=match rest.getLast? with | none=>c | some x=>x
   (q.length*17+c.posA+c.posB+c.negA+c.negB+(d.posA+d.posB+d.negA+d.negB)*7)&&&15
def tB (q:Q6) (xs:List Q6):List Q6:=if xs.contains q then xs else q::xs
def ql (h:Nat) (q:Q6) (t:T1):T1:=if h.testBit 0 then ⟨t.l,tB q t.r⟩ else ⟨tB q t.l,t.r⟩
def qn (h:Nat) (q:Q6) (t:T2):T2:=if h.testBit 1 then ⟨t.l,ql h q t.r⟩ else ⟨ql h q t.l,t.r⟩
def qp (h:Nat) (q:Q6) (t:T3):T3:=if h.testBit 2 then ⟨t.l,qn h q t.r⟩ else ⟨qn h q t.l,t.r⟩
def qr (t:T4) (q:Q6):T4:=let h:=qH q;if h.testBit 3 then ⟨t.l,qp h q t.r⟩ else ⟨qp h q t.l,t.r⟩
def sr (p:Q6->Bool) (t:T1):Bool:=t.l.all p&&t.r.all p
def su (p:Q6->Bool) (t:T2):Bool:=sr p t.l&&sr p t.r
def sx (p:Q6->Bool) (t:T3):Bool:=su p t.l&&su p t.r
def sy (p:Q6->Bool) (t:T4):Bool:=sx p t.l&&sx p t.r
def rq (q:Q6) (t:T1):Prop:=q∈t.l∨q∈t.r
def rt (q:Q6) (t:T2):Prop:=rq q t.l∨rq q t.r
def ru (q:Q6) (t:T3):Prop:=rt q t.l∨rt q t.r
def rx (q:Q6) (t:T4):Prop:=ru q t.l∨ru q t.r
theorem qk (q:Q6) (xs:List Q6):q∈tB q xs:=by
 unfold tB;split;rename_i h;exact List.contains_iff_mem.mp h;exact List.mem_cons_self
theorem rj {x q:Q6} {xs:List Q6} (h:x∈xs):x∈tB q xs:=by
 unfold tB;split;exact h;exact List.mem_cons_of_mem _ h
theorem pt (h:Nat) (q:Q6) (t:T1):rq q (ql h q t):=by
 unfold ql rq;split;exact Or.inr (qk q t.r);exact Or.inl (qk q t.l)
theorem qm (h:Nat) {x q:Q6} {t:T1} (hx:rq x t):rq x (ql h q t):=by
 unfold rq at hx ⊢;unfold ql;split;exact hx.imp id rj;exact hx.imp rj id
theorem pv (h:Nat) (q:Q6) (t:T2):rt q (qn h q t):=by
 unfold qn rt;split;exact Or.inr (pt h q t.r);exact Or.inl (pt h q t.l)
theorem qo (h:Nat) {x q:Q6} {t:T2} (hx:rt x t):rt x (qn h q t):=by
 unfold rt at hx ⊢;unfold qn;split;exact hx.imp id (qm h);exact hx.imp (qm h) id
theorem qa (h:Nat) (q:Q6) (t:T3):ru q (qp h q t):=by
 unfold qp ru;split;exact Or.inr (pv h q t.r);exact Or.inl (pv h q t.l)
theorem qq (h:Nat) {x q:Q6} {t:T3} (hx:ru x t):ru x (qp h q t):=by
 unfold ru at hx ⊢;unfold qp;split;exact hx.imp id (qo h);exact hx.imp (qo h) id
theorem se (q:Q6) (t:T4):rx q (qr t q):=by
 unfold qr rx;dsimp only;split;exact Or.inr (qa _ q t.r);exact Or.inl (qa _ q t.l)
theorem tC {x q:Q6} {t:T4} (hx:rx x t):rx x (qr t q):=by
 unfold rx at hx ⊢;unfold qr;dsimp only;split;exact hx.imp id (qq _);exact hx.imp (qq _) id
theorem rp (qs:List Q6):∀ (t:T4) (q:Q6),(rx q t∨q∈qs)->rx q (qs.foldl qr t):=by
 induction qs with
 | nil=>intro t q h;exact h.elim id (fun hm=>nomatch hm)
 | cons x xs ih=>
   intro t q h;simp only [List.foldl_cons];apply ih
   rcases h with ht|hm
   . exact Or.inl (tC ht)
   . rcases List.mem_cons.mp hm with rfl|ht;exact Or.inl (se q t);exact Or.inr ht
theorem rk {p:Q6->Bool} {t:T1} (ha:sr p t=true) {q:Q6} (hq:rq q t):p q=true:=by
 simp only [sr,Bool.and_eq_true] at ha;exact hq.elim (List.all_eq_true.mp ha.1 q) (List.all_eq_true.mp ha.2 q)
theorem rl {p:Q6->Bool} {t:T2} (ha:su p t=true) {q:Q6} (hq:rt q t):p q=true:=by
 simp only [su,Bool.and_eq_true] at ha;exact hq.elim (rk ha.1) (rk ha.2)
theorem rm {p:Q6->Bool} {t:T3} (ha:sx p t=true) {q:Q6} (hq:ru q t):p q=true:=by
 simp only [sx,Bool.and_eq_true] at ha;exact hq.elim (rl ha.1) (rl ha.2)
theorem tG {p:Q6->Bool} {t:T4} (ha:sy p t=true) {q:Q6} (hq:rx q t):p q=true:=by
 simp only [sy,Bool.and_eq_true] at ha;exact hq.elim (rm ha.1) (rm ha.2)
def yL (cap:List Nat) (b:Q6) (tr:List Nat):Option T4 :=
 match cLv cap (b.length+1) b (tr,(0,.empty)) [] with
 | some ((rest,_),qs)=>if rest.isEmpty then some (qs.foldl qr eT4) else none
 | none=>none
theorem zF {cap:List Nat} {lf:Q6->Bool}
 {b:Q6} {tr:List Nat} {t:T4}
   (hc:yL cap b tr=some t) (ha:sy lf t=true):z5 cap lf b tr=true:=by
 unfold yL at hc;unfold z5
 cases h : cLv cap (b.length + 1) b (tr,(0,.empty)) [] with
 | none=>simp [h] at hc
 | some p =>
   rw [h] at hc;rcases p with ⟨⟨rest,_⟩,qs'⟩;dsimp only at hc;split at hc
   . rename_i hemp;injection hc with hqs;subst hqs
     rw [cB h (fun q hq=>tG ha (rp qs' eT4 q (Or.inr hq)))];exact hemp
   . cases hc
def yX (cap:List Nat) (lf:Q6->Bool) (b:Q6) (tr:List Nat):Bool :=
 match yL cap b tr with
 | some t=>sy lf t
 | none=>false
theorem zG {cap:List Nat} (M:Model cap) {lf:Q6->Bool}
 {b:Q6} {tr:List Nat}
   (h:yX cap lf b tr=true):vI M lf b:=by
 unfold yX at h
 cases hc : yL cap b tr with
 | none => rw [hc] at h;cases h
 | some t=>rw [hc] at h;exact zE M (zF hc h)
def X1.check (cw:List Nat) (m:Q2) (u:Nat) (root:Q6):X1->Bool
 | .cover hm km tr =>
   z5 (uC (ao m).length hm) (fun _=>false) (ff km root) tr
 | .dag ac km tr =>
   let a:=uA ac
   yX (cJ m u a) (fun q=>rJ m q&&aSE cw m u a q) (ff km root) tr
inductive X0 where
 | relaxed (sd:Nat) (re:Nat) (trace:List Nat)
 | perOpt (opts:List X1)
def cP (m:Q2) (u:Nat):Q6 :=
 hD (mJ (ao m).length (fF m true) (fF m false) u)
def X0.check (c:Q2×Nat):X0->Bool
 | .relaxed hm km tr =>
   let m:=c.1;let u:=c.2;let n:=(ao m).length;let higher:=uC n hm
   (pN m u).all (fun a=>(List.range n).all fun v =>
     decide ((cJ m u a).getD v 0<=higher.getD v 0)) &&
   z5 higher (fun _=>false) (ff km (cP m u)) tr
 | .perOpt os =>
   let m:=c.1;let u:=c.2
   let cw:=qF m
   (pN m u).all (fun a=>os.any fun s=>s.covers m u a) &&
   os.all (X1.check cw m u (cP m u))
theorem e9 {N:Nat} {D:OrderedCircuit N} {S:D.X4}
 (K:Q4 S) (bound:S.bl<=6) (hm km:Nat) (tr:List Nat)
 (hle:((List.range (ao K.ag).length).all fun v =>
 decide ((cJ K.ag K.ad.al (fD K)).getD v 0<=(uC (ao K.ag).length hm).getD v 0))=true)
 (hok:z5 (uC (ao K.ag).length hm) (fun _=>false) (ff km (cP K.ag K.ad.al)) tr=true) :
   False:=by
 let n:=(ao K.ag).length;let u:=K.ad.al;let higher:=uC n hm
 have hroot:hX (gF K bound) (cP K.ag u):=i2 (y8 K bound)
 let M':Model higher := {
   side:=(gF K bound).side,
   opposite:=(gF K bound).opposite,
   capacity:=fun v gates hnd hit=> by
     by_cases hv : v < n
     . exact ((gF K bound).capacity v gates hnd hit).trans
         (of_decide_eq_true (List.all_eq_true.mp hle v (List.mem_range.mpr hv)))
     . have c1:=(gF K bound).capacity v gates hnd hit
       have hcap:((List.range n).map (fN n u (fD K))).getD v 0=0:=by
         rw [List.getD_eq_default];simp;omega
       change gates.length<=((List.range n).map (fN n u (fD K))).getD v 0 at c1;rw [hcap] at c1;omega
 }
 obtain ⟨_,hf,_⟩:=zE M' hok fun c hc=> by
   obtain ⟨bare,code,p⟩:=hroot c (yW hc);exact ⟨bare,code,⟨p.left,p.right,p.ed,p.dt⟩⟩
 simp at hf
theorem f8 {N:Nat} {D:OrderedCircuit N} {S:D.X4}
 (K:Q4 S) (bound:S.bl<=6) {qs:Q6}
 (hq:(rJ K.ag qs&&aSE (qF K.ag) K.ag K.ad.al (fD K) qs)=true)
   (ids:j4 (gF K bound) qs):False:=by
 simp only [Bool.and_eq_true] at hq
 obtain ⟨R⟩:=sP K ids (fun cut cutIn=> by
   obtain ⟨v,hv,ht⟩:=tQ (List.all_eq_true.mp hq.1 cut cutIn)
   exact ⟨⟨v,hv⟩,ht⟩)
 let arcs:=fD K;let rw0:=R.first++R.more;let cols:=fL K rw0
 have clean:clear K qs:=by unfold clear gW j6;rw [oM K ids,nJ K bound R];rfl
 have included:cols∈vE K.ag K.ad.al arcs qs:=by
   unfold clear gW j6 at clean;unfold vE;dsimp only [arcs];simp only [clean,Bool.false_eq_true,ite_false]
   exact List.mem_filter.mpr ⟨mU K R bound,Bool.and_eq_true_iff.mpr
     ⟨Bool.and_eq_true_iff.mpr ⟨mG K R bound,mS K R bound⟩,sL K R bound⟩⟩
 have order:(Q3.dn K).Perm (da K.ag cols):=by
   have pr:=oG K rw0 R.bi;have pg:=R.im.map (Q3.gf K);simp only [List.map_map] at pg;exact ((List.reverse_perm _).trans pg.symm).trans pr.symm
 have check:=List.all_eq_true.mp (cQ rfl hq.2) cols included
 by_cases known : jd (da K.ag cols) = true
 . exact oq K order known oo
 have hpot:=y6 (Q1.kp K order)
 have keep:rs.any (fun e=>e.fits K.ag (gC cols))=true:=by
   simpa [hpot,known] using check
 obtain ⟨e,inside,pass⟩:=List.any_eq_true.mp keep;exact aH K bound R e pass (bV e inside)
theorem d7 {N:Nat} {D:OrderedCircuit N} {S:D.X4}
 (K:Q4 S) (bound:S.bl<=6) {s:X1}
 (hcov:s.covers K.ag K.ad.al (fD K)=true)
   (hsok:s.check (qF K.ag) K.ag K.ad.al (cP K.ag K.ad.al)=true):False:=by
 have hroot:hX (gF K bound) (cP K.ag K.ad.al):=i2 (y8 K bound)
 cases s with
 | cover hm km tr=>exact e9 K bound hm km tr hcov hsok
 | dag ac km tr =>
   have ha:uA ac=fD K:=of_decide_eq_true hcov;simp only [X1.check,ha] at hsok
   obtain ⟨qs,hq,ids⟩:=zG (gF K bound) hsok (fun c hc=>hroot c (yW hc))
   exact f8 K bound hq ids
theorem X0.excludes {N:Nat} {D:OrderedCircuit N} {S:D.X4}
 (K:Q4 S) (bound:S.bl<=6) {spec:X0}
   (ok:spec.check (K.ag,K.ad.al)=true):False:=by
 cases spec with
 | relaxed hm km tr =>
   simp only [X0.check,Bool.and_eq_true] at ok;exact e9 K bound hm km tr (List.all_eq_true.mp ok.1 (fD K) (lS K)) ok.2
 | perOpt os =>
   simp only [X0.check,Bool.and_eq_true] at ok;obtain ⟨s,hs,hcov⟩:=List.any_eq_true.mp (List.all_eq_true.mp ok.1 (fD K) (lS K));exact d7 K bound hcov (List.all_eq_true.mp ok.2 s hs)
def okP (p:(Q2×Nat)×X0):Bool:=p.2.check p.1
def CK (cs:List (Q2×Nat)) (ss:List X0):Bool :=
 cs.length==ss.length&&(cs.zip ss).all okP
theorem vS {N:Nat} {D:OrderedCircuit N} {S:D.X4}
 (K:Q4 S) (bound:S.bl<=6) {cs:List (Q2×Nat)} {ss:List X0}
   (hok:CK cs ss=true) (hm:(K.ag,K.ad.al)∈cs):False:=by
 obtain ⟨hl,ho⟩:=Bool.and_eq_true_iff.mp hok;have hlen:cs.length=ss.length:=beq_iff_eq.mp hl;obtain ⟨i,hi,heq⟩:=List.getElem_of_mem hm;have his:i < ss.length:=hlen ▸ hi
 have hmem:(cs[i]'hi,ss[i]'his)∈cs.zip ss:=by
   rw [List.mem_iff_getElem];exact ⟨i,by simp [hi,his],by simp⟩
 have h: (ss[i]'his).check (cs[i]'hi)=true:=List.all_eq_true.mp ho _ hmem
 rw [heq] at h
 exact X0.excludes K bound h
def cl9:List (Q2×Nat):=[([(2,1),(3,0),(5,2)],184)]
def s9:List X0:=[.perOpt [.dag 0 2007 [0,0,2,15,15,15,2,15,15,15,0,19,2,15,15,15,0,2,15,15,15,2,15,15,15,2,15,15,15,0,19,33,2,15,15,15,0,28,37,46,0,23,41,46]]]
set_option maxHeartbeats 0 in
theorem b9 : CK cl9 s9=true:= by decide +kernel
def cl4:List (Q2×Nat):=[([(2,1),(4,0),(5,5)],266),([(2,1),(4,0),(5,5)],402),([(2,1),(4,0),(5,5)],146)]
def s4:List X0:=[.perOpt [.cover 21574282 3274 [0,5,7],.dag 1857 3550 [2,5,6,0,0,15,0,0,16],.dag 1345 3546 [0,2,7,15,15],.dag 476482 3550 [2,6,0,0,15,0,0,16],.dag 65 3566 [6,7,2,5,5,5,2,5,5,5,5,5,5,0,15,5,25],.dag 475202 4062 [2,0,5,5,6,6,6,5,5,18,5,5,6,6,5,6,6,15,6,26,6,26,24,5,24,5,30,5,5,6,6,15,6,6,35,5,39,6,15,5,39,5,42],.dag 344130 3550 [2,6,7,0,15,15,15,0,15,15,15],.dag 121978947 3551 [6,2,2,0,0,15,15,15,0,15,15,0,21,15,0,16,21,15,0,17,23,25,0,18,20,25,2,29,2,29]],.perOpt [.dag 0 891 [2,2,5,15,2,5,15,17,2,20,2,17],.dag 1329 875 [2,0,15,15,15]],.perOpt [.cover 53318794 1168 [2],.cover 36246730 2010 [0,5,5,5,6,5,5,5,5,5,5],.dag 426626 1755 [2,5,0,0,15,0,16],.dag 340610 1747 [2,0,15,15],.dag 109392515 1755 [2,0,0,15,0,15,0,16,0,18,16]]]
set_option maxHeartbeats 0 in
theorem b4 : CK cl4 s4=true:= by decide +kernel
def dV:List (Q2×Nat):=[([(2,1),(3,0),(5,5)],280),([(2,1),(3,0),(5,5)],296),([(2,1),(3,0),(5,5)],432)]
def s23:List X0:=[.perOpt [.cover 21566098 4069 [0,2,6,1,1,1,7,1,1,1,1,6,1,1,1,7,1,1],.dag 337 4045 [0,6,0,2,7,15,15,7,15,15,2,7,15,15,7,15,0,6,22,0,31,0,6,28]],.perOpt [.cover 21537426 1889 [0,1,7],.dag 1857 4069 [1,2,6,0,0,15,0,0,16],.dag 321 4065 [0,2,7,15,15],.dag 475458 4069 [2,6,0,0,15,0,0,16],.dag 65 3949 [6,7,2,1,1,1,2,1,1,1,0,15,1,22,1,1,1],.dag 475202 4085 [2,0,1,1,6,6,6,1,1,18,1,1,6,6,1,6,6,15,6,26,6,26,1,24,1,30,24,1,1,6,6,15,6,6,35,1,39,6,15,1,39,1,42],.dag 81986 4069 [2,6,7,0,15,15,15,0,15,15,15],.dag 121716803 4071 [6,2,2,0,0,15,15,0,15,15,15,0,15,17,0,19,23,15,0,16,20,25,0,21,17,25,2,29,2,29]],.perOpt [.dag 0 1003 [2,1,2,15,1,2,15,2,16,1,2,19,2,1,16],.dag 305 995 [2,0,15,15,15]]]
set_option maxHeartbeats 0 in
theorem b23 : CK dV s23=true:= by decide +kernel
def dX:List (Q2×Nat):=[([(2,1),(3,0),(5,5)],312)]
def s21:List X0:=[.perOpt [.dag 0 2023 [0,0,2,15,15,15,2,15,15,15,0,19,2,15,15,15,0,2,15,15,15,2,15,15,15,2,15,15,15,0,19,33,2,15,15,15,0,28,37,46,0,23,41,46]]]
set_option maxHeartbeats 0 in
theorem b21 : CK dX s21=true:= by decide +kernel
def cl8:List (Q2×Nat):=[([(2,1),(3,0)],464),([(2,1),(3,0),(5,2)],25),([(2,1),(3,0),(5,2)],58),([(2,1),(3,0),(5,2)],42),([(2,1),(3,0),(5,2)],164)]
def s8:List X0:=[.perOpt [.cover 556111010 416 [0],.cover 556111003 673 [1],.dag 19996723 1005 [9,0,0,0,1,15,15,15,0,20],.dag 40016879668 1019 [5,0,0,1,15,15,1,15,15,0,18,0,21],.dag 39211573300 1018 [5,0,15,15],.dag 10278413606965 1019 [5,0,0,1,15,15,1,15,15,0,18,0,21],.dag 23910752308 1005 [9,0,0,0,1,15,15,15,0,20]],.perOpt [.cover 57217745 501 [1,2,6,8],.cover 57217689 193 [2],.cover 38343385 385 [8],.dag 141717843 493 [2,6,15,15]],.perOpt [.dag 0 255 [8,2,2,0,15,15,2,18,2,18],.dag 2161 255 [2,2,0,0,15,0,15,0,16,0,18,16,2,22,2,22],.dag 625 255 [0,0,8,15,8,0,16,15,0,17,0,8,19],.dag 553586 250 [15]],.perOpt [.cover 55354058 268 [0],.cover 55353995 104 [2],.cover 55091915 511 [6],.cover 38576843 511 [8,8],.dag 36343803972 510 [2,8,0,15,15]],.perOpt [.cover 36480098 304 [0],.cover 36480083 52 [1],.cover 36217947 373 [0,1,6],.dag 104939587 511 [0,0,0,1,1,8,15,1,18,18,1,18,21,0,22],.dag 104935491 511 [0,0,0,1,1,8,15,1,18,18,1,18,21,0,22],.dag 21049411 511 [6,0,0,0,1,8,15,8,8,8,18,0,22],.dag 26864595012 503 [8,0,0,0,15,0,17]]]
theorem b8 : CK cl8 s8=true:= by decide +kernel
def e3:List (Q2×Nat):=[([(2,1),(3,0),(5,4)],28),([(2,1),(3,0),(5,4)],44)]
def s15:List X0:=[.perOpt [.cover 38605394 419 [0,1,7],.dag 337 1955 [0,7,15],.dag 414034 1955 [0,7,15]],.perOpt [.cover 38314578 1233 [0,1,7],.dag 1857 2005 [1,8,0,0,0,15,0,17],.dag 321 2033 [0,7,8,1,15,15],.dag 475458 1493 [0,0,0,15,0,17],.dag 65 2035 [6,7,8,1,1,0,15,15,1,1,18,1,1,1],.dag 475202 2033 [1,1,8,15,15,8,15,1,18,1,18,1,20],.dag 81986 2005 [7,8,0,15,15,15],.dag 121716803 2007 [6,8,0,0,15,15,15,0,15,17,15,0,15,15,15,18,0,20,23,15,0,16,24,15,27,0,17,25,27,0,21,18,29]]]
theorem b15 : CK e3 s15=true:= by decide +kernel
def dQ:List (Q2×Nat):=[([(1,3),(2,1),(4,0),(5,5)],148)]
def s28:List X0:=[.perOpt [.dag 0 1911 [1,6,5,15,0,15,15,15,0,15,15,15,15,5,0,15,15,0,15,15,15,5,0,15,15,19,15,6,5,0,15,0,15,15,15,0,15,15,15,15,0,15,15,15,15,5,0,15,0,15,15,15,5,0,15,0,15,15,0,15,15,15,15,5,0,15,15,6,5,0,15,15,15,0,15,15,15,0,15,15,15,0,5,15,15,15,89,5,15,15,15,90,5,15,15,91,91,5,0,15,15,24,15,15,0,15,15,15,108,0,15,15,15,110]]]
set_option maxHeartbeats 0 in
theorem b28 : CK dQ s28=true:= by decide +kernel
def e7:List (Q2×Nat):=[([(2,1),(3,0),(5,2)],152),([(2,1),(3,0),(5,2)],168)]
def s11:List X0:=[.perOpt [.cover 36246162 949 [0,2,6,1,1,1,1,1,1],.dag 337 4021 [2,0,2,6,1,15,0,2,1,6,15,15,0,2,18,0,2,24,18]],.perOpt [.cover 36217490 2897 [0,1,6],.dag 1601 4053 [1,2,8,0,0,0,15,0,17],.dag 321 4049 [0,2,6,15,15],.dag 409922 4053 [2,8,0,0,0,15,0,17],.dag 65 3935 [8,6,2,2,2,1,1,1,2,19,2,2,1,1,0,15,1,24,2,27,1,0,24,0,23,0,23,2,27,2,32],.dag 409666 4061 [1,2,1,2,1,0,1,2,8,15,1,2,0,20,2,2,1,8,0,15,15,15,1,2,32,1,0,21,8,1,2,0,19,2,31,2,2,1,37,1,25,2,1,2,32,1,35,1,2,32],.dag 81986 4053 [2,8,6,0,15,15,15,0,15,15,15],.dag 104939587 4055 [8,2,2,0,0,15,15,0,15,17,0,15,15,15,0,19,21,15,0,16,22,25,0,23,17,25,2,29,2,29]]]
set_option maxHeartbeats 0 in
theorem b11 : CK e7 s11=true:= by decide +kernel
def e6:List (Q2×Nat):=[([(2,1),(3,0),(5,2)],392),([(2,1),(3,0),(5,2)],240),([(2,1),(3,0),(5,2)],112),([(2,1),(3,0),(5,2)],176),([(2,1),(3,0),(5,2)],224)]
def s12:List X0:=[.perOpt [.cover 19735202 548 [0],.cover 19735187 560 [1],.cover 19473051 957 [0,2,6,1,1,1,1,1,1],.dag 104943683 1013 [0,1,2,15],.dag 104939587 1013 [0,1,2,15],.dag 22102083 1013 [0,2,6,15,15],.dag 26865647684 1013 [0,2,15]],.perOpt [.dag 0 1001 [1,2,15,15,2,15,15],.dag 305 997 [0,15,15,15]],.perOpt [.cover 54826194 2009 [0,1,1,1,2,1,1,1,1,1,22],.cover 54826138 896 [2],.dag 160050 1961 [8,0,15,15],.dag 141717811 1963 [0,0,2,15,15,0,18,0,2,15,15,0,18,23]],.perOpt [.cover 36213906 4053 [1,8,2,6,0,0,0,0,0,0,0,6,0,0,22],.dag 305 4037 [8,2,0,0,0,15,0,17,0,0,15,0,0,21]],.perOpt [.cover 35955859 289 [1],.dag 321 2033 [0,2,1,8,15,15],.dag 305 2017 [0,2,15],.dag 82226 2021 [2,8,0,0,0,15,0,17],.dag 81986 2025 [2,2,1,15,15,2,18,2,18],.dag 77890 2033 [2,1,8,15,15,8,15],.dag 21049411 2029 [8,2,2,0,15,15,15,2,19,2,19]]]
theorem b12 : CK e6 s12=true:= by decide +kernel
def cl2:List (Q2×Nat):=[([(2,1),(4,0),(5,5)],282)]
def s2:List X0:=[.perOpt [.dag 0 1787 [2,0,2,5,15,15,5,15,15,15,5,15,15,15,2,15,15,15,0,2,18,15,5,15,15,15,5,15,15,15,15,2,5,15,15,5,15,15,15,5,15,15,15,2,5,16,15,15,5,15,15,15,15,29,5,15,15,15,62,0,2,5,15,15,15,22,42,2,5,15,15,5,15,15,54,2,5,21,15,15,5,15,15,62,30,67,0,5,2,15,45,76,2,44,75,15,2,5,24,15,15,58,84,2,33,73,15,0,2,80,5,15,15,2,5,15,15,62,29,87,5,2,70,16,15,2,17,71,15,0,2,50,104,2,63,108,30,2,37,22,5,112,110,0,2,54,5,90,92,104,2,97,28,108,67,2,26,42,99,118]]]
set_option maxHeartbeats 0 in
theorem b2 : CK cl2 s2=true:= by decide +kernel
def e4:List (Q2×Nat):=[([(2,1),(3,0),(5,4)],60)]
def s14:List X0:=[.perOpt [.dag 0 981 [0,15,15,15]]]
set_option maxHeartbeats 0 in
theorem b14 : CK e4 s14=true:= by decide +kernel
def dW:List (Q2×Nat):=[([(2,1),(3,0),(5,5)],56)]
def s22:List X0:=[.perOpt [.dag 0 4045 [0,0,2,6,1,7,15,15,0,21,0,2,6,7,1,15,15,1,15,2,6,0,29,19],.dag 1665 3977 [2,0,15,15],.dag 641 4045 [0,0,6,1,7,15,15,7,15,0,22,0,6,7,1,15,15,1,15,15,6,0,31,21],.dag 426626 3977 [0,15,15]]]
set_option maxHeartbeats 0 in
theorem b22 : CK dW s22=true:= by decide +kernel
def dP:List (Q2×Nat):=[([(1,3),(2,1),(4,0),(5,5)],20)]
def s29:List X0:=[.perOpt [.dag 0 3063 [6,3,0,0,0,1,1,1,5,5,5,5,1,21,0,24,0,0,1,1,5,15,1,29,31,1,29,29,0,33,1,1,5,5,5,1,37,1,5,15,15,1,37,42,0,33,0,45],.dag 1649 995 [1,0,3,15,3,15,15],.dag 881 3831 [6,6,1,1,1,0,0,0,5,5,5,5,0,21,1,24,1,1,5,5,0,15,5,29,30,5,29,29,1,33,1,0,0,5,5,5,0,38,5,15,15,0,38,0,42,1,33,46,6,27,6,27,6,49],.dag 422770 2781 [0,1,1,15,1,16,15,1,16,1,18]]]
set_option maxHeartbeats 0 in
theorem b29 : CK dP s29=true:= by decide +kernel
def cl3:List (Q2×Nat):=[([(2,1),(4,0),(5,5)],26),([(2,1),(4,0),(5,5)],42)]
def s3:List X0:=[.perOpt [.dag 0 3550 [0,0,2,6,5,7,15,15,0,21,0,2,6,7,5,15,15,5,15,2,6,0,29,19],.dag 1665 2522 [2,0,15,15],.dag 641 3550 [0,0,6,5,7,15,7,15,15,0,22,0,6,7,5,15,15,5,15,15,6,0,31,21],.dag 426626 3539 [0,7,2,5,15,15,15,5,15,16,5,2,15,15,2,15,15,15,7,5,2,15,15,15,2,15,15,5,2,15,15,15,2,15,15,15]],.perOpt [.cover 40678090 268 [0],.cover 40673931 296 [2],.cover 40411851 511 [6,6],.cover 38576843 511 [7],.dag 31247728708 510 [0,2,6,15]]]
theorem b3 : CK cl3 s3=true:= by decide +kernel
def cl6:List (Q2×Nat):=[([(2,1),(4,0),(5,5)],268),([(2,1),(4,0),(5,5)],280),([(2,1),(4,0),(5,5)],448),([(2,1),(4,2)],332),([(2,1),(4,2),(5,4)],28),([(2,1),(4,2),(5,4)],120),([(2,1),(4,2),(5,4)],88),([(2,1),(4,4),(5,2)],90),([(2,1),(4,4),(5,2)],26),([(2,1),(3,0)],316)]
def s6:List X0:=[.perOpt [.cover 23736914 266 [0],.cover 23667283 392 [5],.cover 21602899 411 [0,5,7],.dag 121978947 443 [0,5,15],.dag 121966659 443 [0,5,15],.dag 88412227 507 [0,7,6,5,15,15,15],.dag 31226925124 447 [6,0,0,15,15,0,16,0,16,0,17]],.perOpt [.cover 21566098 4053 [0,2,6,5,5,5,7,5,5,5,5,6,5,5,5,7,5,5],.dag 1297 3549 [0,6,0,2,7,15,15,7,15,15,2,7,15,15,7,15,0,6,22,0,31,0,6,28]],.perOpt [.cover 19309714 324 [0],.cover 19244179 452 [5],.dag 88420419 463 [2,0,0,15,0,0,16],.dag 88412227 495 [5,2,2,2,2,2,0,15,0,2,19,2,20],.dag 87363651 495 [5,2,2,2,2,2,0,15,0,2,19,2,20],.dag 22635941956 463 [2,0,0,15,0,0,16]],.relaxed 423961170 6341 [0,1,5],.relaxed 38376018 1403 [0,0,5,1,1,1,8,1,8,8,1,5,8,8,8,8,8,1,1,8,8,1,1,1,0,5,1,1,1,8,1,8,8,1,0,5,1,1,1,8,1,8,8,1,0,5,8,8,8,8,8,1,1,8,8,1,1,1],.relaxed 73700059 447 [2,1,0,0,0,0,0,0],.relaxed 54858386 1923 [0,1,2],.perOpt [.dag 0 1513 [2,2,15,2,16,2,16]],.relaxed 38376074 2074 [0,8],.perOpt [.dag 0 2001 [0,1,15]]]
theorem b6 : CK cl6 s6=true:= by decide +kernel
def cl1:List (Q2×Nat):=[([(2,1),(5,2)],300),([(2,1),(5,4)],46),([(2,1),(5,5)],620),([(2,1),(5,5)],556),([(2,1),(5,5)],588),([(2,1),(4,0)],270),([(2,1),(4,0)],394),([(2,1),(4,0)],450),([(2,1),(4,0),(5,5)],25),([(2,1),(4,0),(5,5)],58)]
def s1:List X0:=[.perOpt [.cover 290234962 6850 [0,4,7],.dag 1121 7148 [9,7,0,0,0,1,1,1,1,0,20,0,0,0,1,1,15,1,15,1,25,1,27,25,0,31]],.perOpt [.cover 307012170 1329 [0,4,8],.dag 1121 1406 [7,8,9,0,0,0,15,0,17]],.perOpt [.dag 0 3569 [0,1,1,15,1,16,1,16]],.perOpt [.cover 172794450 6594 [0,4,8],.dag 1121 7116 [0,0,0,1,7,8,15,0,20]],.perOpt [.cover 172368466 6594 [0,4,8],.dag 1105 7144 [1,1,0,1,7,8,15,0,1,19]],.relaxed 424288842 3377 [0,4,7],.perOpt [.cover 556348042 2047 [5],.cover 422191754 1537 [4],.dag 365602 1905 [0,4,9,15,15],.dag 353314 1905 [0,4,9,15,15],.dag 153445411 1777 [0,4,6,15,15,6],.dag 93676579 1905 [0,4,9,15,15]],.perOpt [.cover 556090507 511 [5],.cover 287687818 200 [0],.cover 287683723 449 [4],.dag 23961280564 505 [0,4,9,15,15]],.perOpt [.cover 38638225 35 [2],.cover 38605521 191 [5,7,2,2,2],.cover 38376145 49 [6],.dag 109384323 443 [2,7,15,15,7,15,15]],.perOpt [.dag 0 255 [6,0,0,2,15,0,17,0,17],.dag 1665 255 [0,0,2,2,15,2,16,2,16,0,20,0,20],.dag 641 255 [6,0,0,15,0,16,0,16],.dag 426626 254 [0,15]]]
theorem b1 : CK cl1 s1=true:= by decide +kernel
def cl5:List (Q2×Nat):=[([(2,1),(4,0),(5,5)],274),([(2,1),(4,0),(5,5)],450),([(2,1),(4,0),(5,5)],194),([(2,1),(4,0),(5,5)],322)]
def s5:List X0:=[.perOpt [.cover 21566602 3243 [2,5,0,0,7,0,0,16],.dag 1329 2539 [0,0,0,2,2,15,2,17,2,17,0,21]],.perOpt [.cover 19248844 226 [5],.dag 1345 255 [5,0,0,2,15,15,0,18,0,0,0,18,0,18],.dag 1329 239 [0,0,0,2,15,15,0,19],.dag 345394 239 [0,0,0,2,15,15,0,19],.dag 344130 254 [5,2,15,15,15,2,15,15],.dag 340034 239 [2,0,15,15,15,0,15,15,15],.dag 88420419 238 [15]],.perOpt [.cover 52831371 137 [2],.cover 36054218 268 [0],.cover 35988683 448 [5],.dag 88244291 511 [5,5,0,0,2,15,15,0,18,5,21,5,21],.dag 87195715 511 [5,5,0,0,2,15,15,0,18,5,21,5,21],.dag 22635774020 415 [0,0,2,15,15,0,18,2,15,15,0,18,0,22]],.perOpt [.cover 23475338 772 [0],.cover 23405707 896 [5],.cover 21341323 999 [2,5,0,0,7,0,0,16],.dag 121978947 1023 [0,0,0,5,5,2,2,15,2,17,2,17,5,21,22,5,21,21,0,25],.dag 121974851 1023 [0,0,0,5,5,2,2,15,2,17,2,17,5,21,22,5,21,21,0,25],.dag 88420419 1007 [0,0,0,2,2,7,15,2,18,2,18,0,22],.dag 31226933316 999 [2,0,0,15,0,0,16]]]
set_option maxHeartbeats 0 in
theorem b5 : CK cl5 s5=true:= by decide +kernel
def dS:List (Q2×Nat):=[([(1,1),(2,3),(5,5)],480),([(1,3),(4,0),(5,5)],266),([(1,3),(4,0),(5,5)],386),([(1,3),(4,0),(5,5)],328),([(1,3),(4,0),(5,5)],448),([(1,3),(2,1),(4,0)],133),([(1,3),(2,1),(4,0)],140),([(1,3),(2,1),(4,0),(5,5)],3),([(1,3),(2,1),(4,0),(5,5)],133),([(1,3),(2,1),(4,0),(5,5)],5)]
def s26:List X0:=[.perOpt [.cover 19183323 979 [1,4,0],.dag 1073 983 [2,0,1,1,1,1,1,1,15,1,20]],.perOpt [.cover 21578378 3790 [0,7,5,5,5,6,7,5,5,5,7,5,5,5,5],.dag 1601 2975 [2,5,7,4,4,0,15,4,17,4,17]],.relaxed 19776650 813 [0,2,5],.perOpt [.cover 21312146 3074 [5],.dag 1297 3543 [2,5,7,4,0,0,0,0,15],.dag 332802 3287 [2,5,0,0,0,15,0,17]],.relaxed 19281042 709 [0,2],.perOpt [.cover 69809233 1023 [5],.cover 36320337 49 [8],.cover 53060689 515 [4],.dag 137716787 699 [6,4,1,1,1,15,1,17]],.relaxed 53092946 4883 [1,4,0],.perOpt [.cover 5121161 127 [3,3],.cover 4859529 35 [6],.cover 5056137 67 [5],.dag 108348275 127 [3,6,5,5,15,5,16,5,16],.dag 108340083 127 [3,6,5,5,15,5,16,5,16],.dag 27737269108 127 [3,6,5,15,15,15]],.perOpt [.dag 0 375 [3,5,15,5,15],.dag 1345 343 [1,15,15,15]],.perOpt [.cover 5088337 35 [3],.cover 4793937 949 [6,1,5,5,5,5,5,5],.dag 422770 511 [3,5,5,5,5,5,6,1,1,15,1,19,1,19,5,24,5,24],.dag 344946 511 [3,5,6,6,6,6,6,1,1,1,15,1,20,6,23,6,23,6,6,5,1,1,20,21,1,20,6,32,6,32],.dag 108348275 695 [1,1,15,1,16,15,1,16,1,18]]]
theorem b26 : CK dS s26=true:= by decide +kernel
def e8:List (Q2×Nat):=[([(2,1),(3,0),(5,2)],56)]
def s10:List X0:=[.perOpt [.dag 0 4077 [2,6,8,8,1,1,0,0,0,1,18,0,0,0,1,18,1,22,8,1,1,0,0,0,0,15,1,30,0,0,1,0,15,15,32,1,30,39,1,35,32,26,8,43,8,26,8,8,8,1,1,0,15,1,50,52,1,50,50,8,54],.dag 2161 3943 [6,2,2,1,0,0,0,15,0,17,0,15,15,2,24,2,24,2,2,1,0,0,0,15,0,30,0,0,0,0,0,15,15,0,37,15,0,15,38,0,42,37,0,40,38,2,47,2,47],.dag 625 4068 [6,8,1,15,15,1,15,15,8,1,15,15,1,15,15],.dag 553586 3939 [0,6,1,2,15,15,15,2,16,15,1,2,15,15,2,15,15,15,6,1,2,15,15,2,15,15,15,1,2,15,15,15,2,15,15,15]]]
set_option maxHeartbeats 0 in
theorem b10 : CK e8 s10=true:= by decide +kernel
def dO:List (Q2×Nat):=[([(1,3),(2,1),(4,0),(5,5)],196),([(1,3),(2,1),(4,0),(5,5)],132),([(1,3),(2,1),(4,0),(5,5)],152),([(1,3),(2,1),(4,0),(5,5)],144),([(1,3),(2,1),(4,4),(5,2)],69),([(1,3),(2,1),(4,4),(5,2)],84),([(1,3),(2,1),(4,4),(5,2)],20),([(1,3),(2,1),(4,4),(5,2)],208),([(0,0),(4,4),(5,2)],11),([(0,5),(4,2)],964)]
def s30:List X0:=[.perOpt [.dag 0 510 [1,1,1,5,5,15,5,17,17,5,17,20,1,21],.dag 1345 447 [1,1,1,0,15,15,15,1,20]],.perOpt [.cover 2696274 2231 [3,5,0,1,1,1,1,16,1,1],.dag 1345 2751 [3,1,1,1,0,0,15,15,0,17,0,17,0,18,1,23]],.perOpt [.dag 0 367 [1,5,0,15],.dag 1313 367 [1,0,15,15]],.perOpt [.cover 2692242 3630 [1,0,6,5,5,6,5,5,5,5],.dag 1313 3823 [0,0,6,6,5,1,15,1,1,6,6,20,0,24,1,1,5,6,6,6,6,16,5,6,6,6,6,15,35,1,30,1,30,1,36,0,24,0,41]],.perOpt [.cover 6665817 285 [5,7],.dag 1345 511 [7,5,1,1,3,15,1,17,1,1,1,17,1,17]],.perOpt [.dag 0 1897 [1,3,15]],.relaxed 4822098 1704 [1,3],.perOpt [.dag 0 911 [1,3,0,15,15]],.relaxed 38355593 282 [5,6],.perOpt [.dag 0 957 [4,0,1,15,15,15]]]
theorem b30 : CK dO s30=true:= by decide +kernel
def dT:List (Q2×Nat):=[([(2,1),(3,0),(5,5)],352),([(2,1),(3,0),(5,5)],448),([(1,0),(4,3),(5,5)],329),([(1,1),(2,3),(5,2)],232),([(1,1),(2,3),(5,2)],168),([(1,1),(2,3),(5,2)],224),([(1,1),(2,3),(5,5)],329),([(1,1),(2,3),(5,5)],360),([(1,1),(2,3),(5,5)],296)]
def s25:List X0:=[.perOpt [.cover 23372962 656 [0],.cover 23372947 536 [1],.cover 21275803 987 [1,2,0,0,0,7,0,17],.dag 121716803 1023 [0,0,0,1,1,2,2,15,2,17,2,17,1,21,23,1,21,21,0,25],.dag 121712707 1023 [0,0,0,1,1,2,2,15,2,17,2,17,1,21,23,1,21,21,0,25],.dag 21049411 1019 [0,0,0,2,2,7,15,2,18,2,18,0,22],.dag 31159562308 1017 [0,2,15]],.perOpt [.cover 19211434 276 [0],.cover 19211419 401 [1],.dag 22102083 501 [0,2,15],.dag 22097987 501 [0,2,15],.dag 21049411 501 [0,2,15],.dag 5658193988 509 [0,2,2,15,2,16,2,16]],.perOpt [.dag 0 887 [1,2,5,2,5,5,15]],.perOpt [.dag 0 3499 [2,1,1,15,1,16,1,16]],.perOpt [.cover 36217490 6678 [1,4,0],.dag 1121 6759 [8,1,1,1,0,0,0,15,0,18,1,21]],.perOpt [.cover 35955858 6694 [1,4,0],.dag 1073 6743 [8,1,1,0,0,0,15,0,17,1,0,0,0,15,0,23,1,20,1,26,20]],.perOpt [.dag 0 1005 [4,7,1,15,7,1,15,16],.dag 1105 1003 [1,1,2,7,15,15,1,19,1,19]],.perOpt [.dag 0 2987 [2,1,1,15,1,16,1,16]],.perOpt [.cover 21537426 5654 [1,4,0],.dag 1121 5991 [2,7,1,1,1,0,0,0,15,0,18,1,21]]]
set_option maxHeartbeats 0 in
theorem b25 : CK dT s25=true:= by decide +kernel
def dU:List (Q2×Nat):=[([(2,1),(3,0),(5,5)],176),([(2,1),(3,0),(5,5)],304),([(2,1),(3,0),(5,5)],480),([(2,1),(3,0),(5,5)],224)]
def s24:List X0:=[.perOpt [.cover 53253274 1664 [2],.cover 36213970 2025 [0,1,1,1,6,1,1,1,1,1,1],.dag 426626 1995 [1,2,0,0,15,0,16],.dag 164146 1987 [2,0,15,15],.dag 109216051 1995 [2,0,0,15,0,15,0,16,0,18,16]],.perOpt [.cover 21533842 1507 [1,2,0,0,0,7,0,17],.dag 305 4035 [0,0,0,2,2,15,2,17,2,17,0,21]],.perOpt [.cover 19183324 201 [1],.dag 321 255 [1,0,0,2,15,0,17,0,0,0,17,0,17],.dag 305 255 [1,0,0,2,15,0,17,0,0,0,17,0,17],.dag 82226 255 [0,0,0,2,2,15,2,17,18,2,17,17,0,21],.dag 81986 251 [2,0,15,15,15],.dag 77890 253 [1,2,15,15,2,15],.dag 21049411 251 [2,0,15,15,15]],.perOpt [.cover 52733091 224 [2],.cover 35955938 324 [0],.cover 35955923 400 [1],.dag 42025027 511 [1,1,0,0,2,15,0,17,1,20,1,20],.dag 42020931 511 [1,1,0,0,2,15,0,17,1,20,1,20],.dag 10758467652 503 [2,0,0,15,0,16,0,15,0,19,16]]]
theorem b24 : CK dU s24=true:= by decide +kernel
def cl0:List (Q2×Nat):=[([(4,0),(5,5)],525),([(3,0)],62),([(3,0),(5,2)],45),([(3,0),(5,2)],60),([(3,0),(5,2)],300),([(3,0),(5,4)],45),([(3,0),(5,4)],46),([(3,0),(5,4)],60),([(2,1),(5,2)],364)]
def s0:List X0:=[.perOpt [.cover 172573265 3961 [6,7,5,5,5,8,5,5,5,5,7,5,5,5,1,1,1],.dag 1601 3579 [5,7,8,4,4,1,1,1,4,18,4,18,4,4,1,1,15,1,23,1,23,4,27,4,27]],.relaxed 3530068554 805 [0,6,8],.perOpt [.cover 443073113 511 [6],.cover 443327057 49 [1],.cover 441229913 511 [7],.cover 309109337 511 [9,9],.dag 40924234116 511 [9,4,4,1,1,15,1,15,1,16,1,18,16,4,22,4,22]],.perOpt [.cover 440963666 896 [1],.cover 306745946 1792 [9],.dag 622978 1994 [0,1,15,15,1,15,15]],.perOpt [.cover 289981010 7132 [6,7,9,0,1,0,1,0,0,9,0,0,0,7,9,0,0,0,9,0,0,0],.dag 1857 8014 [0,0,9,1,6,4,15,4,15,6,15,0,24,0,24],.dag 1601 8078 [0,0,1,9,4,15,7,15,0,21,0,21],.dag 476738 7118 [0,0,1,1,15,1,15,1,16,1,18,16,0,22,0,22]],.perOpt [.cover 459850321 511 [6],.cover 458007121 511 [7,7],.cover 443327057 511 [8],.cover 325886545 385 [9],.dag 39062017604 511 [7,9,4,1,1,15,1,16,1,16]],.perOpt [.cover 306758218 1130 [0,6,8],.dag 2113 2026 [0,6,7,9,15],.dag 1601 2026 [0,7,8,9,15],.dag 542274 1771 [0,0,9,4,15,15,0,19,0,19]],.perOpt [.cover 440963666 896 [7],.cover 308843090 1792 [9],.dag 595730 2038 [0,0,6,7,7,0,18,0,6,7,9,15,0,18,24]],.perOpt [.dag 0 3569 [0,1,1,15,1,16,1,16]]]
theorem b0 : CK cl0 s0=true:= by decide +kernel
def e5:List (Q2×Nat):=[([(2,1),(3,0),(5,2)],448),([(2,1),(3,0),(5,4)],25),([(2,1),(3,0),(5,4)],58),([(2,1),(3,0),(5,4)],42)]
def s13:List X0:=[.perOpt [.cover 19211434 276 [0],.cover 19211419 401 [1],.dag 22102083 447 [1,2,2,2,2,0,2,15,2,0,19,2,22],.dag 22097987 447 [1,2,2,2,2,0,2,15,2,0,19,2,22],.dag 21049411 447 [1,2,2,2,2,0,2,15,2,0,19,2,22],.dag 5658193988 509 [0,2,2,15,2,16,2,16]],.perOpt [.cover 55644817 43 [1,2],.cover 38867609 385 [8],.cover 55120537 193 [6],.dag 136728915 511 [2,7,6,1,8,15,15,8,8,1,16,1,1,1],.dag 136716627 511 [2,7,6,1,8,15,15,8,8,1,16,1,1,1],.dag 35002917204 495 [2,7,1,15,15]],.perOpt [.dag 0 255 [6,8,0,15],.dag 2081 255 [6,0,0,15,0,16,0,16],.dag 1569 253 [0,8,15],.dag 534050 253 [0,15]],.perOpt [.cover 57451146 268 [0],.cover 57189003 104 [6],.cover 55353995 511 [7],.cover 40673931 392 [8],.dag 35018645572 511 [2,6,8,0,0,15,0,15,16,0,16,0,18]]]
theorem b13 : CK e5 s13=true:= by decide +kernel
def dY:List (Q2×Nat):=[([(2,1),(3,0),(5,5)],58),([(2,1),(3,0),(5,5)],42),([(2,1),(3,0),(5,5)],268)]
def s20:List X0:=[.perOpt [.dag 0 255 [6,0,0,2,15,0,17,0,17],.dag 1665 255 [0,0,2,2,15,2,16,2,16,0,20,0,20],.dag 641 255 [6,0,0,15,0,16,0,16],.dag 426626 254 [0,15]],.perOpt [.cover 40673994 76 [0],.cover 40673931 104 [2],.cover 40411851 511 [6,6],.cover 38576843 511 [7],.dag 31247728708 510 [0,2,6,15]],.perOpt [.cover 23667298 98 [0],.cover 23667283 112 [1],.cover 21570139 243 [0,1,7],.dag 121720899 499 [0,1,15],.dag 121716803 499 [0,1,15],.dag 22102083 507 [0,7,6,15,1,15,15],.dag 31160614980 503 [6,0,0,15,15,0,16,0,16,0,17]]]
theorem b20 : CK dY s20=true:= by decide +kernel
def dN:List (Q2×Nat):=[([(0,5),(4,2),(5,4)],456)]
def s31:List X0:=[.relaxed 19247835 1957 [2,5,0]]
theorem b31 : CK dN s31=true:= by decide +kernel
def cl7:List (Q2×Nat):=[([(2,1),(3,0)],60),([(2,1),(3,0)],284),([(2,1),(3,0)],308),([(2,1),(3,0)],408)]
def s7:List X0:=[.relaxed 441225810 3361 [0,1,7],.relaxed 424546898 6977 [0,1,7],.perOpt [.cover 292066394 3136 [0],.cover 292066387 2128 [1],.cover 289969243 3281 [0,1,7],.dag 120664115 4049 [0,1,15]],.perOpt [.cover 556667538 2177 [1],.dag 289 3995 [5,1,9,0,0,0,15,0,17],.dag 610594 3987 [5,1,0,15],.dag 598306 3987 [5,1,0,15],.dag 156836131 4059 [5,1,1,0,0,15,0,16,1,0,0,0,16,0,16,1,24,1,19,24],.dag 413986 3995 [5,1,9,0,0,0,15,0,17],.dag 156651811 3995 [5,1,0,0,0,15,0,17],.dag 153506083 3995 [5,1,0,0,0,15,0,17],.dag 40150389028 4059 [5,1,1,0,0,15,0,16,1,0,0,0,16,0,16,1,24,1,19,24],.dag 364834 4033 [0,1,9,15,15],.dag 352546 4033 [0,1,9,15,15],.dag 153444643 4051 [0,0,0,1,1,15,15,1,17,15,1,15,18,1,17,22,1,20,18,0,26],.dag 93675811 4041 [1,0,0,9,15,0,17,0,0,0,17,0,17]]]
theorem b7 : CK cl7 s7=true:= by decide +kernel
def dZ:List (Q2×Nat):=[([(2,1),(3,0),(5,4)],176),([(2,1),(3,0),(5,4)],224),([(2,1),(3,0),(5,4)],448),([(2,1),(3,0),(5,5)],25)]
def s19:List X0:=[.perOpt [.cover 70030482 275 [1,2],.dag 305 2003 [2,0,1,8,15,15],.dag 536882 2003 [2,0,1,15,15],.dag 532786 2003 [2,0,1,15,15],.dag 137896243 2011 [2,1,0,0,15,0,16,0,0,0,16,0,16],.dag 401714 2003 [2,0,1,8,15,15],.dag 137765171 2003 [2,0,1,15,15],.dag 136716595 2003 [2,0,1,15,15],.dag 35301761332 2043 [2,0,0,0,1,1,15,15,1,17,17,1,18,18,1,17,18,22,0,23]],.perOpt [.cover 69510306 388 [0],.cover 69510299 171 [1,2],.dag 21049411 511 [2,1,0,0,8,15,0,17,0,0,0,17,0,17],.dag 35186094148 511 [2,1,0,0,15,0,16,0,0,0,16,0,16],.dag 34917658692 511 [2,1,0,0,15,0,16,0,0,0,16,0,16],.dag 9037169111109 511 [2,1,0,0,15,0,16,0,0,0,16,0,16]],.relaxed 19211435 123 [2,0],.perOpt [.cover 38605521 491 [1,7,2,2,2],.cover 38605465 289 [2],.cover 38343385 385 [6],.dag 109216083 505 [2,7,15,15,7,15,15]]]
theorem b19 : CK dZ s19=true:= by decide +kernel
def e2:List (Q2×Nat):=[([(2,1),(3,0),(5,4)],268),([(2,1),(3,0),(5,4)],52)]
def s16:List X0:=[.perOpt [.cover 23929442 290 [0],.cover 23929427 304 [1],.cover 21832283 371 [0,1,7],.dag 121720899 499 [0,1,15],.dag 31244505156 507 [0,1,1,15,1,15,16,1,16,1,18],.dag 121716803 499 [0,1,15],.dag 31244501060 507 [0,1,1,15,1,15,16,1,16,1,18],.dag 22102083 507 [0,7,6,15,1,15,15],.dag 31160614980 503 [6,0,0,15,15,0,16,0,16,0,17],.dag 27134083140 511 [7,0,0,1,6,15,15,15,1,6,15,15,15,24,0,20,0,20,0,25],.dag 7998593384517 499 [0,15]],.perOpt [.cover 55088210 1361 [0,1,7],.dag 305 2037 [7,0,0,0,1,8,8,8,15,20,0,21],.dag 536882 2005 [7,0,0,0,15,0,17]]]
theorem b16 : CK e2 s16=true:= by decide +kernel
def dR:List (Q2×Nat):=[([(1,3),(2,1),(4,0),(5,5)],129),([(1,3),(2,1),(4,0),(5,5)],18),([(1,3),(2,1),(4,0),(5,5)],52)]
def s27:List X0:=[.perOpt [.cover 2696337 521 [5],.dag 1345 1023 [3,3,6,6,5,5,1,15,5,17,5,17,6,21,6,21,3,25,3,25],.dag 1313 1023 [3,3,6,6,5,5,1,15,5,17,5,17,6,21,6,21,3,25,3,25],.dag 345378 1023 [3,3,6,6,5,1,1,15,1,1,16,1,1,16,19,1,1,16,19,6,25,6,25,3,29,3,29]],.perOpt [.cover 4822666 76 [6],.cover 5051530 254 [3,0,6,5,5,5,5,5],.dag 423202 111 [3,0,0,0,15,0,17],.dag 422770 479 [6,5,5,5,5,5,0,15,5,20,5,20],.dag 108340083 351 [0,0,15,0,16,15,0,16,0,18]],.perOpt [.dag 0 255 [0,3,6,1,15],.dag 1649 255 [0,3,1,1,15,1,16,1,16],.dag 881 255 [0,6,1,1,15,1,16,1,16],.dag 422770 251 [0,1,15]]]
theorem b27 : CK dR s27=true:= by decide +kernel
def e0:List (Q2×Nat):=[([(2,1),(3,0),(5,4)],56)]
def s18:List X0:=[.perOpt [.dag 0 3931 [0,0,8,1,2,7,15,7,15,0,22,0,8,7,1,2,15,1,2,15,2,15,8,0,21,33],.dag 2081 3927 [0,6,0,1,2,7,15,7,15,6,0,21,6,0,7,1,2,15,1,2,15,2,15,6,0,21,34,6],.dag 1569 4057 [0,7,8,8,1,1,15,1,16,8,8,19,8,8,1,1,1,8,8,26,7,1,1,8,15,1,8,8,8,33,1,37,1,33,8,8,1,1,1,1,8,45,1,15,15,8,45,8,49],.dag 534050 3923 [0,1,7,15,2,7,15,7,1,2,15,1,2,15,2,15]]]
theorem b18 : CK e0 s18=true:= by decide +kernel
def e1:List (Q2×Nat):=[([(2,1),(3,0),(5,4)],100)]
def s17:List X0:=[.perOpt [.cover 56927330 400 [0],.cover 56927315 148 [1],.cover 54830171 437 [0,1,7],.dag 121716803 511 [0,0,0,1,1,8,15,1,18,18,1,18,21,0,22],.dag 35286761540 511 [0,0,0,1,1,15,1,17,17,1,17,20,0,21],.dag 121712707 511 [0,0,0,1,1,8,15,1,18,18,1,18,21,0,22],.dag 35286757444 511 [0,0,0,1,1,15,1,17,17,1,17,20,0,21],.dag 21049411 511 [7,0,0,0,1,8,8,8,8,15,21,0,22],.dag 35186094148 511 [7,0,0,0,1,8,15,15,15,20,0,21],.dag 31159562308 503 [8,0,0,0,15,0,17],.dag 9033411014725 447 [0,0,0,1,15,15,15,19,0,20]]]
theorem b17 : CK e1 s17=true:= by decide +kernel
def sR (r:Fin 6):Fin 6 :=
 match r.val with | 0=>⟨4,by decide⟩ | 4=>⟨0,by decide⟩ | _=>r
def sC (c:Fin 6):Fin 6 :=
 match c.val with
 | 1=>⟨3,by decide⟩ | 3=>⟨1,by decide⟩
 | 2=>⟨5,by decide⟩ | 5=>⟨2,by decide⟩ | _=>c
def sW (v:Fin 12):Fin 12 :=
 if h:v.val < 6 then Fin.castAdd 6 (sR ⟨v.val,h⟩) else Fin.natAdd 6 (sC ⟨v.val - 6,by omega⟩)
def sWn (v:Nat):Nat :=
 if v==0 then 4 else if v==4 then 0
 else if v==7 then 9 else if v==9 then 7
 else if v==8 then 11 else if v==11 then 8 else v
theorem cG (r:Fin 6):sW (Fin.castAdd 6 r)=Fin.castAdd 6 (sR r):= by revert r;decide
theorem cS (c:Fin 6):sW (Fin.natAdd 6 c)=Fin.natAdd 6 (sC c):= by revert c;decide
theorem d4 (v:Fin 12):(sW v).val=sWn v.val:= by revert v;decide
def w0 {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S):Q4 S where
 wire v:=K.wire (sW v)
 wire_input v:=K.wire_input (sW v)
 cl r c:= by
   rw [cG,cS]
   have h2 : ∀ r c:Fin 6,fZ (sR r).val (sC c).val=fZ r.val c.val:= by decide
   have h1:=K.cl (sR r) (sC c)
   rwa [h2 r c] at h1
def bP (m:Q2):Q2 :=
 (List.finRange 6).filterMap fun r =>
  ((List.finRange 6).find? fun c=>m.contains ((sR r).val,(sC c).val)).map fun c=>(r.val,c.val)
def d3 (m:Q2) (u:Nat):Nat :=
 let m2:=bP m
 gQ (ao m2).length fun q =>
  u.testBit (bu (ao m) (sWn (fX m2 q)))
private theorem find?_spec {α : Type} (p : α -> Bool):∀ (xs:List α),
 (xs.find? p=none->∀ x∈xs,p x=false) ∧
 (∀ a,xs.find? p=some a->p a=true)
 | []=>⟨fun _ _ hx=>(nomatch hx),fun _ h=>(nomatch h)⟩
 | x::xs=> by
   have ⟨hn,hs⟩:=find?_spec p xs
   cases hp : p x
   . refine ⟨fun h y hy => ?_,fun a ha=>hs a (by simpa [List.find?,hp] using ha)⟩
     rcases List.mem_cons.mp hy with rfl | hy'
     . exact hp
     . exact hn (by simpa [List.find?,hp] using h) y hy'
   . exact ⟨fun h=> by simp [List.find?,hp] at h,fun a ha=> by
       simp only [List.find?,hp,Option.some.injEq] at ha;exact ha ▸ hp⟩
theorem z3 {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S) :
   (w0 K).ag=bP K.ag:= by
 change g5 (D.ap ∘ (w0 K).row) (D.ap ∘ (w0 K).col)=bP K.ag;unfold g5 bP
 congr 1;funext r
 have hiff:∀ c:Fin 6,
     (D.ap ∘ (w0 K).row) r=(D.ap ∘ (w0 K).col) c ↔
     K.ag.contains ((sR r).val,(sC c).val)=true:= by
   intro c;rw [List.contains_iff_mem,K.jg (sR r) (sC c)];simp only [Function.comp,Q4.row,Q4.col,w0,cG,cS]
 have hinj:Function.Injective (D.ap ∘ (w0 K).col):=(w0 K).gd
 have ⟨hfn,hfs⟩:=find?_spec (fun c:Fin 6=>K.ag.contains ((sR r).val,(sC c).val)) (List.finRange 6)
 unfold fi
 cases hfind : (List.finRange 6).find? fun c => K.ag.contains ((sR r).val,(sC c).val) with
 | none =>
   have hnone:∀ c:Fin 6,(D.ap ∘ (w0 K).row) r≠(D.ap ∘ (w0 K).col) c:= by
     intro c heq;have hc := hfn hfind c (List.mem_finRange c);rw [(hiff c).mp heq] at hc;cases hc
   have hm:hO (D.ap ∘ (w0 K).row) (D.ap ∘ (w0 K).col) r=none:= by
     unfold hO;rw [dite_eq_right (fun ⟨c,hc⟩=>hnone c hc)]
   rw [hm]
 | some c =>
   have hc:(D.ap ∘ (w0 K).row) r=(D.ap ∘ (w0 K).col) c :=
     (hiff c).mpr (hfs c hfind)
   have hex:∃ c',(D.ap ∘ (w0 K).row) r=(D.ap ∘ (w0 K).col) c':=⟨c,hc⟩
   have hm:hO (D.ap ∘ (w0 K).row) (D.ap ∘ (w0 K).col) r=some c:= by
     unfold hO;rw [dite_eq_left hex];exact congrArg some (hinj ((Classical.choose_spec hex).symm.trans hc))
   rw [hm]
theorem zC {N:Nat} {D:OrderedCircuit N} {S:D.X4} (K:Q4 S) :
   (w0 K).ad.al=d3 K.ag K.ad.al:= by
 apply Nat.eq_of_testBit_eq;intro q;apply Bool.eq_iff_iff.mpr;unfold d3;rw [cd];have hm':(w0 K).ag=bP K.ag:=z3 K
 by_cases hq : q < (ao (bP K.ag)).length
 . have hq':q < (ao (w0 K).ag).length:=hm' ▸ hq
   let q':(w0 K).ad.Class:=⟨q,hq'⟩
   rw [show (w0 K).ad.al.testBit q=(w0 K).ad.al.testBit q'.val from rfl];rw [(w0 K).ad.cL q']
   let v0 : Fin 12:=sW ((w0 K).fp q')
   have hbr:S.Branch ((w0 K).ad.aj q')↔S.Branch (K.ad.aj (K.bk v0)):= by
     unfold OrderedCircuit.X4.Branch;change 2<=D.be (D.ap (K.wire v0))↔2<=D.be (D.ap (K.wire (K.fp (K.bk v0))));rw [K.je v0]
   rw [hbr,← K.ad.cL (K.bk v0)]
   have hidx:(K.bk v0).val=bu (ao K.ag) (sWn (fX (bP K.ag) q)):= by
     change bu (ao K.ag) v0.val=_;rw [show v0.val=sWn ((w0 K).fp q').val from d4 _];change bu (ao K.ag) (sWn (fX (w0 K).ag q))=_;rw [hm']
   rw [hidx];simp [hq]
 . constructor
   . intro htb
     unfold X7.al at htb;rw [gE,decide_eq_true_eq] at htb;simp only [List.mem_map,List.mem_filter,List.mem_finRange,true_and] at htb;obtain ⟨w,_,hw⟩:=htb;exact absurd (by rw [<- hw,← hm'];exact w.isLt) hq
   . intro h;exact absurd h.1 hq
def bC (p:Q2×Nat):Q2×Nat:=(bP p.1,d3 p.1 p.2)
private inductive Tr (α : Type) where
 | emp:Tr α
 | lf (x : α):Tr α
 | nd (l r:Tr α):Tr α
def vN {α : Type} : Nat->List α -> Tr α × List α
 | 0,[]=>(.emp,[])
 | 0,x::xs=>(.lf x,xs)
 | d+1,xs =>
   let p1:=vN d xs
   let p2:=vN d p1.2
   (.nd p1.1 p2.1,p2.2)
def a6 {α : Type} : Tr α -> Nat->Option α
 | .lf x,_=>some x
 | .nd l r,idx=>if idx&&&1==0 then a6 l (idx>>>1) else a6 r (idx>>>1)
 | .emp,_=>none
theorem yE {α : Type} : ∀ (d:Nat) (xs:List α),
 (∀ idx x,a6 (vN d xs).1 idx=some x->x∈xs) ∧
 (∀ y,y∈(vN d xs).2->y∈xs)
 | 0,[]=>⟨fun _ _ h=>(nomatch h),fun _ h=>h⟩
 | 0,x::xs=>⟨fun _ y h=>(by
     simp only [vN,a6,Option.some.injEq] at h;exact h ▸ List.mem_cons_self),
     fun y hy=>List.mem_cons_of_mem x hy⟩
 | d+1,xs=> by
   have ⟨hlg,hls⟩:=yE d xs
   have ⟨hrg,hrs⟩:=yE d (vN d xs).2
   refine ⟨fun idx y hy => ?_,fun y hy=>hls y (hrs y hy)⟩
   simp only [vN,a6] at hy
   split at hy
   . exact hlg _ _ hy
   . exact hls y (hrg _ _ hy)
def vZ (t:Tr (Q2×Nat)):List (Q2×Nat)->List Nat->Bool
 | [],[]=>true
 | p::ps,c::cs =>
   (match a6 t (c>>>1) with
    | none=>false
    | some q=>if c&&&1==0 then decide (q=p) else decide (q=bC p)) &&
   vZ t ps cs
 | _,_=>false
def z9 (ks ps:List (Q2×Nat)) (cs:List Nat):Bool :=
 match vN 7 ks with
 | (t,_)=>vZ t ps cs
theorem yC {ks:List (Q2×Nat)} {t:Tr (Q2×Nat)}
 (ht:∀ idx x,a6 t idx=some x->x∈ks) :
 ∀ {ps:List (Q2×Nat)} {cs:List Nat},
 vZ t ps cs=true →
 ∀ p∈ps,p∈ks\/bC p∈ks
 | [],[],_,_,hp=>nomatch hp
 | [],_::_,h,_,_=> by simp [vZ] at h
 | _::_,[],h,_,_=> by simp [vZ] at h
 | p::ps,c::cs,h,x,hx=> by
   unfold vZ at h
   obtain ⟨h1,h2⟩:=Bool.and_eq_true_iff.mp h
   rcases List.mem_cons.mp hx with rfl | hmem
   . cases hg : a6 t (c >>> 1) with
     | none=>simp [hg] at h1
     | some q =>
       simp only [hg] at h1
       have hq:q∈ks:=ht (c>>>1) q hg
       split at h1
       . exact Or.inl (of_decide_eq_true h1 ▸ hq)
       . exact Or.inr (of_decide_eq_true h1 ▸ hq)
   . exact yC ht h2 x hmem
theorem zZ {ks ps:List (Q2×Nat)} {cs:List Nat}
 (h:z9 ks ps cs=true) :
   ∀ p∈ps,p∈ks\/bC p∈ks:= by
 unfold z9 at h
 cases hbt : vN 7 ks with
 | mk t _ =>
   rw [hbt] at h
   exact yC (fun idx x hx=>(yE 7 ks).1 idx x (by rw [hbt];exact hx)) h
def zW:List (Q2×Nat):=[cl0,cl1,cl2,cl3,cl4,cl5,cl6,cl7,cl8,cl9,e8,e7,e6,e5,e4,e3,e2,e1,e0,dZ,dY,dX,dW,dV,dU,dT,dS,dR,dQ,dP,dO,dN].flatten
set_option maxHeartbeats 0 in
theorem a5 :
  z9 zW gg (t9 48 [0x63e87a2e83a3685a2681a3a86a2a82a3284a22847e0f85e0786e0b84e038760d856058660984610f81e0b80e0d81609806028b2248ba0682a028320482200,0xcdd36d5352d435754d54c4312c5711c5b15685a6689a4694f91e4b90e4d916499064e91a4a90a4c91248909fc3f17c1f1bc2f13c0f1dc3715c1719c2711c,0x458cfd1f4bd0f4dd1749d074ed1b49e8ba4e87acebba6eaba8eb5f53d5751d4d354c5364c67e926fea26be8fade97aadae62db364d9e68dadf31cdb32cd33,0x55d9725d173bf67dbf27caf28c8f2dc9726cab29c872ec8b2cc93297c4f11782cf13c8f39f63d9761d9b62d9360d9d635956159962593b0eddb5ec7b6ecbb,0x65495454a6f2bccf93e8fbd551545f36df73dc3775c575dc776dcb74dcd7])=true:= by
 decide +kernel
theorem d8 {p : Q2 × Nat} (h : p ∈ ([] : List (List (Q2 × Nat))).flatten) : False := by cases h
theorem qG {p:Q2×Nat} {b:List (Q2×Nat)} {bs:List (List (Q2×Nat))}
   (hb:p∈b->False) (hbs:p∈bs.flatten->False) (h:p∈(b::bs).flatten):False:= by simp only [List.flatten_cons,List.mem_append] at h;exact h.elim hb hbs
theorem a8 {N:Nat} {D:OrderedCircuit N} {S:D.X4}
 (K:Q4 S) (bound:S.bl<=6)
   (mem:(K.ag,K.ad.al)∈zW):False:= by
 unfold zW at mem
 exact (qG (fun h=>vS K bound b0 h) (qG (fun h=>vS K bound b1 h) (qG (fun h=>vS K bound b2 h) (qG (fun h=>vS K bound b3 h) (qG (fun h=>vS K bound b4 h) (qG (fun h=>vS K bound b5 h) (qG (fun h=>vS K bound b6 h) (qG (fun h=>vS K bound b7 h) (qG (fun h=>vS K bound b8 h) (qG (fun h=>vS K bound b9 h) (qG (fun h=>vS K bound b10 h) (qG (fun h=>vS K bound b11 h) (qG (fun h=>vS K bound b12 h) (qG (fun h=>vS K bound b13 h) (qG (fun h=>vS K bound b14 h) (qG (fun h=>vS K bound b15 h) (qG (fun h=>vS K bound b16 h) (qG (fun h=>vS K bound b17 h) (qG (fun h=>vS K bound b18 h) (qG (fun h=>vS K bound b19 h) (qG (fun h=>vS K bound b20 h) (qG (fun h=>vS K bound b21 h) (qG (fun h=>vS K bound b22 h) (qG (fun h=>vS K bound b23 h) (qG (fun h=>vS K bound b24 h) (qG (fun h=>vS K bound b25 h) (qG (fun h=>vS K bound b26 h) (qG (fun h=>vS K bound b27 h) (qG (fun h=>vS K bound b28 h) (qG (fun h=>vS K bound b29 h) (qG (fun h=>vS K bound b30 h) (qG (fun h=>vS K bound b31 h) d8)))))))))))))))))))))))))))))))) mem
theorem tL {N:Nat} {D:OrderedCircuit N} {S:D.X4}
 (K:Q4 S) (bound:S.bl<=6)
   (mem:(K.ag,K.ad.al)∈gg):False:= by
 rcases zZ a5 _ mem with h1 | h2
 . exact a8 K bound h1
 . exact a8 (w0 K) bound (by rw [zC,z3];exact h2)
end X5.Producer
theorem lower (C:PEqualNP.CircuitLowerBounds.Circuit)
 (hm:PEqualNP.MetaComplexity.Monotone2 C)
 (hrb:PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C)
 (hr:PEqualNP.Represents.Represents (fun (i:Fin 6) (j:Fin 6)=>Nat.testBit 12398057740 (6*i.val+j.val)) C) :
 18<=C.size :=
 X5.kh X5.Producer.tL C hm hrb hr
namespace Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
def ez:Circuit:=⟨[⟨.or,[2,7]⟩,⟨.or,[9,12]⟩,⟨.or,[3,6]⟩,⟨.or,[3,11]⟩,⟨.or,[5,11]⟩,⟨.or,[13,14]⟩,⟨.or,[1,17]⟩,⟨.and,[13,14]⟩,⟨.or,[8,9]⟩,⟨.and,[0,20]⟩,⟨.or,[4,10]⟩,⟨.or,[12,15]⟩,⟨.and,[22,23]⟩,⟨.or,[8,16]⟩,⟨.or,[19,24]⟩,⟨.or,[21,26]⟩,⟨.and,[18,25]⟩,⟨.or,[27,28]⟩],29⟩
theorem bO:Monotone2 ez:= by
 have h:ez.gates.all (fun g=>(match g.op with | .and | .or=>true | _=>false)&&decide (g.inputs.length<=2))=true:= by decide
 intro g hg;have h1:=List.all_eq_true.mp h g hg;simp only [Bool.and_eq_true,decide_eq_true_eq] at h1
 refine ⟨?_,h1.2⟩
 cases hop : g.op with
 | and=>exact Set.mem_insert _ _
 | or=>exact Set.mem_insert_of_mem _ rfl
 | _ => rw [hop] at h1;cases h1.1
theorem zQ:ReadsBack 12 ez:= by
 have h:∀ j:Fin ez.gates.length,
   ∀ i∈(gateAt ez j.val).inputs,
    i < 12+j.val:= by
  decide +kernel
 intro j hj;exact h ⟨j,hj⟩
set_option maxHeartbeats 0 in
theorem upper:∃ C:Circuit,
 Monotone2 C ∧
 ReadsBack 12 C ∧
 C.size<=18 ∧
 Represents
  (fun (i:Fin 6) (j:Fin 6)=>Nat.testBit 12398057740 (6*i.val+j.val)) C:= by
 refine ⟨ez,bO,zQ,by decide,?_⟩
 decide +kernel
end Witness
end PEqualNP.Outside.V_meta_124402__k18
theorem PEqualNP.Outside.V_meta_124402__k18 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12398057740 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12398057740 (6 * i.val + j.val)) C →
  18 ≤ C.size) := by
  exact ⟨PEqualNP.Outside.V_meta_124402__k18.Witness.upper, PEqualNP.Outside.V_meta_124402__k18.lower⟩
